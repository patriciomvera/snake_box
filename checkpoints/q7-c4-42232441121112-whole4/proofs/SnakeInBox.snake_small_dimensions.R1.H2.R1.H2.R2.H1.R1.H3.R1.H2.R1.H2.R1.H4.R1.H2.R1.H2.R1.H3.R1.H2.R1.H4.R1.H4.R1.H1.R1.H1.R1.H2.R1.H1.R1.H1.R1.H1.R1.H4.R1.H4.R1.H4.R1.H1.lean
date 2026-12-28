import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12482723880) (lf 548871) (lf 548871)) (lf 3288703019) (lf 15906611405) (lf 69826438324271)) (node (node (lf 1695879) (lf 139654889193596) (lf 1695879) (lf 1695879)) (lf 32989107339284) (lf 16711950553) (lf 68726725247036)) (node (lf 50031738740763) (lf 1564735) (lf 140202833862863) (lf 3309885)) (node (lf 8264866511433774596240) (lf 113812943986883) (lf 136904835915977) (lf 10201653272))) (node (node (node (lf 172037) (lf 131953610063926) (lf 172037) (lf 172037)) (lf 15906218149) (lf 13893198023) (lf 140203773485263)) (node (lf 1812127763) (lf 104465886920854) (lf 122610379350219) (lf 17114710206)) (node (lf 4093878299) (lf 17114325151) (lf 436900847076114464) (lf 3342673)) (node (lf 3020234789) (lf 43985364631560) (lf 486447590205374506) (lf 15704580202))) (node (node (node (lf 79790579942186610048679940) (lf 128656283091016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 123709085573325) (lf 62129655382064)) (node (lf 86321931657363) (lf 1531963) (lf 6510321741) (lf 3195149)) (node (lf 14832607389) (lf 104466222612640) (lf 1013430876934635680) (lf 1187845)) (node (lf 100617059360931) (lf 58829979607107) (lf 8389533805) (lf 12483436602))) (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 1080961229026328720) (lf 6241804309) (lf 811059)) (node (lf 6715326495144419672198) (lf 4094124077) (lf 1135028616763637916) (lf 3244315)) (node (lf 12819095707) (lf 4899512387) (lf 7248314404) (lf 15435874309)) (node (lf 58827831861283) (lf 6241755211) (lf 1135039063399415980) (lf 16912621692)))) (node (node (node (node (lf 1204357) (lf 15435874344) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 5436465223) (lf 132507192090855)) (node (lf 927837191354318982) (lf 1499191) (lf 16711884953) (lf 16980353213)) (node (lf 102815008792731) (lf 69823216672815) (lf 14967070879) (lf 3162439)) (node (lf 2886000675) (lf 127007486189767) (lf 131957033582792) (lf 12214919222))) (node (node (node (lf 1220741) (lf 109963645616186) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 16040714439) (lf 9372026984762366017742)) (node (lf 10403094675) (lf 8120639543) (lf 122060556427466) (lf 140203706269886)) (node (lf 6241394717) (lf 140200551866527) (lf 123710025212113) (lf 3178861)) (node (lf 94569074278532) (lf 128107132035271) (lf 130307900137643) (lf 16644104312))) (node (node (node (lf 900799099506311300) (lf 139651399532616) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819226791) (lf 123709085556937) (lf 132507192074417)) (node (lf 30238247673875) (lf 279256166205636634) (lf 68725987057693) (lf 3326221)) (node (lf 6375612447) (lf 4765294659) (lf 811043) (lf 10201636888)) (node (lf 819750800901554310) (lf 129206509478091) (lf 68727060930605) (lf 14630920282))) (node (node (node (lf 253969) (lf 136354877866086) (lf 253969) (lf 253969)) (lf 417811) (lf 6174687252) (lf 2064632)) (node (lf 252219172996694024) (lf 68723570860061) (lf 53332690034719) (lf 3277089)) (node (lf 14966841503) (lf 5167980613) (lf 56631426072614) (lf 16107044869)) (node (lf 102816082665643) (lf 6241755205) (lf 1957999) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 16912449576) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 7449731147) (lf 140203907735783)) (node (lf 401425) (lf 252231819058266134) (lf 136903761928345) (lf 69826438225983)) (node (lf 102815008776339) (lf 12819325111) (lf 17114587295) (lf 3162443)) (node (lf 11476967587) (lf 15503777987) (lf 61030211084363) (lf 13422878792))) (node (node (node (lf 188423) (lf 128655343566906) (lf 188423) (lf 188423)) (lf 4228243499) (lf 53331750412361) (lf 9372026984762097385646)) (node (lf 1677893651) (lf 8120639529) (lf 122060489179290) (lf 3219847)) (node (lf 10805813403) (lf 12819341489) (lf 123709890961617) (lf 3309935)) (node (lf 56627600613411) (lf 128107668971721) (lf 129758144315562) (lf 17046757502))) (node (node (node (lf 368669) (lf 131956025983066) (lf 368669) (lf 368669)) (lf 1450033) (lf 8265082710607389065360) (lf 132506789224625)) (node (lf 10256632915856606773254) (lf 103916399583387) (lf 123709890977997) (lf 3260687)) (node (lf 4228112407) (lf 5033746499) (lf 7181459491) (lf 12214902838)) (node (lf 26940786663461) (lf 120410416439491) (lf 139104396091627) (lf 15436226662))) (node (node (node (lf 385055) (lf 136355146301546) (lf 385055) (lf 385055)) (lf 3959840803) (lf 14967054535) (lf 16711884985)) (node (lf 119309428007063) (lf 12685107373) (lf 69825364451359) (lf 3195179)) (node (lf 53328528777241) (lf 918844288368394372) (lf 131407143297191) (lf 16912449541)) (node (lf 129205167038635) (lf 13758980293) (lf 62129856929839) (lf 123155503644696)))) (node (node (node (node (lf 1597603) (lf 119858981978166) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 14027448523) (lf 140203907735727)) (node (lf 1450129) (lf 104465954168998) (lf 423388948615282762) (lf 69826371108926)) (node (lf 981871590655615122) (lf 12819292335) (lf 53332690051105) (lf 3293515)) (node (lf 2751766563) (lf 44535120453701) (lf 61030076801067) (lf 15033491552))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 62128917192781) (lf 62129789829200)) (node (lf 1946361877) (lf 16711622839) (lf 6241869901) (lf 3178761)) (node (lf 12684894365) (lf 12685090993) (lf 8302034753247350751392) (lf 1105925)) (node (lf 56628003266595) (lf 8560262138234951729288) (lf 68727060930667) (lf 1187880))) (node (node (node (lf 1679505) (lf 126458870415456) (lf 1679505) (lf 1679505)) (lf 11879702701) (lf 680003) (lf 1085498367919390896)) (node (lf 10671562903) (lf 855787295844155546) (lf 139103053766813) (lf 3227927)) (node (lf 10805829783) (lf 13624713411) (lf 7315431461) (lf 14630469637)) (node (lf 252224121671548936) (lf 981897982156300482) (lf 139104127639725) (lf 16107315312))) (node (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 3422855189) (lf 14497136790) (lf 68726792364093)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 123710025195679) (lf 3211569)) (node (lf 15100813471) (lf 1630279) (lf 1071984270166769830) (lf 139271)) (node (lf 129205167022243) (lf 14832771277) (lf 69826572574799) (lf 136349643374616))))) (node (node (node (node (node (lf 286739) (lf 13422362664) (lf 286739) (lf 286739)) (lf 3020251173) (lf 8707854109071898132676) (lf 69826438291535)) (node (lf 1433759) (lf 30789681315860) (lf 15101272217) (lf 68726725247036)) (node (lf 50031738707987) (lf 69823216705591) (lf 140202833862815) (lf 3277119)) (node (lf 2617548835) (lf 13490512067) (lf 136905372803273) (lf 327687))) (node (node (node (lf 303109) (lf 136351656640566) (lf 303109) (lf 303109)) (lf 15906349229) (lf 14966972619) (lf 140203773485231)) (node (lf 3422740499) (lf 1515577) (lf 122610379350171) (lf 17114579134)) (node (lf 6241361947) (lf 105015911309487) (lf 53332622835744) (lf 3342685)) (node (lf 335909) (lf 43985364615176) (lf 495454789460115498) (lf 16107044871))) (node (node (node (lf 79791760533807327459983364) (lf 131954818023496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 123709085573321) (lf 132507192107241)) (node (lf 85771907383428) (lf 34638710399019) (lf 8389402717) (lf 3244301)) (node (lf 8117414157133615939732) (lf 104466222547104) (lf 843875) (lf 1089553)) (node (lf 127005338427555) (lf 12175256455500821782594) (lf 7584194637) (lf 13422362641))) (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 450611) (lf 5570600981) (lf 679987)) (node (lf 1253401) (lf 4094124061) (lf 1135030266232406172) (lf 3277083)) (node (lf 14966579355) (lf 5167947843) (lf 1892455) (lf 15436128358)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 1080994218401956012) (lf 17046683665)))) (node (node (node (node (lf 1335429) (lf 15704342568) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 6376005711) (lf 140203907735787)) (node (lf 1187857) (lf 34638307680295) (lf 136904298930377) (lf 139104127525053)) (node (lf 120407194837147) (lf 69823216672799) (lf 140202699612367) (lf 3211591)) (node (lf 6644097059) (lf 15503794375) (lf 136355080093896) (lf 12482723847))) (node (node (node (lf 1351813) (lf 119859250413626) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 16040845519) (lf 9372026984762366017710)) (node (lf 10403111059) (lf 66524279136297) (lf 122060556427418) (lf 3162371)) (node (lf 4093878293) (lf 140200551833775) (lf 123710025212065) (lf 3309933)) (node (lf 11544076420) (lf 128107668906183) (lf 130857723322570) (lf 16912449543))) (node (node (node (lf 237585) (lf 123159932829786) (lf 237585) (lf 237585)) (lf 16040452263) (lf 132505178579145) (lf 132507191877809)) (node (lf 30238650343447) (lf 270248416591036442) (lf 8389369933) (lf 3162383)) (node (lf 2080595991) (lf 5033730115) (lf 7181492323) (lf 327685)) (node (lf 1035923583015338118) (lf 120410282221763) (lf 8389501005) (lf 15033171985))) (node (node (node (lf 385041) (lf 138553901154406) (lf 385041) (lf 385041)) (lf 3959873587) (lf 5503483924) (lf 2039929)) (node (lf 252219172996677640) (lf 8389107757) (lf 69825498701903) (lf 3211559)) (node (lf 8191210140627843104918) (lf 598085) (lf 131407277777095) (lf 16107217008)) (node (lf 129204361732267) (lf 7315497029) (lf 62129856929895) (lf 102264782405656)))) (node (node (node (node (lf 1597575) (lf 17046683688) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 6375989319) (lf 132507192058063)) (node (lf 663569) (lf 279253966913847318) (lf 1117015867454455960) (lf 8523726942)) (node (lf 120409073901723) (lf 12819325103) (lf 9371954918371161129118) (lf 3195211)) (node (lf 11476983971) (lf 15503843527) (lf 61030211084331) (lf 14630469639))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 7449468971) (lf 62128917192783) (lf 9372022478413690945710)) (node (lf 1677893651) (lf 8120639513) (lf 1810525) (lf 3227907)) (node (lf 10537361557) (lf 12819341473) (lf 123709890961569) (lf 3252619)) (node (lf 30239724216359) (lf 128107132035209) (lf 130857655943338) (lf 10200743953))) (node (node (node (lf 630829) (lf 136354072559706) (lf 630829) (lf 630829)) (lf 62125695688745) (lf 8855378520966094717072) (lf 1085498367919587536)) (node (lf 100615582834835) (lf 105015911211163) (lf 139103322218715) (lf 3293455)) (node (lf 6375596055) (lf 5570617411) (lf 7315677253) (lf 12482723845)) (node (lf 2066251531580122365960) (lf 129206509461699) (lf 132507057873101) (lf 15704342545))) (node (node (node (lf 647199) (lf 138554169589866) (lf 647199) (lf 647199)) (lf 3959840787) (lf 14966907031) (lf 136904835801273)) (node (lf 6789122479188201341064) (lf 12685107357) (lf 12913153249393756454942) (lf 3244331)) (node (lf 10625473221738958618640) (lf 109964384813188) (lf 130857454854342) (lf 16912523388)) (node (lf 102816082649251) (lf 14832738507) (lf 69826572574823) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 14027448519) (lf 140203773485287)) (node (lf 1712273) (lf 104465954168982) (lf 423388948615282714) (lf 69826371108926)) (node (lf 1286173) (lf 12819292319) (lf 53332689952801) (lf 3342667)) (node (lf 2751766563) (lf 44535120437257) (lf 495455339820105802) (lf 15435874311))) (node (node (node (lf 1368199) (lf 119860189937736) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 62128917192777) (lf 62129789829168)) (node (lf 1946361877) (lf 136901614297241) (lf 8389369947) (lf 3211529)) (node (lf 14832378013) (lf 12685025441) (lf 1013431976714764448) (lf 1089543)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 8389501035) (lf 12214255633))) (node (node (node (lf 1286277) (lf 128657893703776) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 679955) (lf 1085498367650955440)) (node (lf 12282175639) (lf 103366643761306) (lf 139103322218701) (lf 3277079)) (node (lf 12819112095) (lf 13624729795) (lf 7248560196) (lf 14630821978)) (node (lf 252227970163589128) (lf 1053955576194228418) (lf 139104396091597) (lf 16643981329))) (node (node (node (lf 1695889) (lf 139654083887216) (lf 1695889) (lf 1695889)) (lf 3825508373) (lf 122060287819926) (lf 8389492828)) (node (lf 7969822190145161560200) (lf 16980091053) (lf 15101321423) (lf 3309873)) (node (lf 10805813401) (lf 56629748359235) (lf 130857387475110) (lf 1187847)) (node (lf 837765199746654370) (lf 15906513101) (lf 69826572574767) (lf 138548666662936))))) (node (node (node (node (node (lf 548899) (lf 14630469672) (lf 548899) (lf 548899)) (lf 4094009387) (lf 1695823) (lf 69826438291503)) (node (lf 1695903) (lf 32988704571412) (lf 16711885001) (lf 16980484317)) (node (lf 10404224882845128286226) (lf 69823216705583) (lf 14967070927) (lf 3309887)) (node (lf 2885984291) (lf 127007083520195) (lf 1117024664621465800) (lf 1105960))) (node (node (node (lf 565253) (lf 138550679928886) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 16040714443) (lf 140203773452495)) (node (lf 5570224147) (lf 3825655849) (lf 121510733373595) (lf 140203706269886)) (node (lf 2214830101) (lf 140200551866551) (lf 53332488618016) (lf 3277151)) (node (lf 368677) (lf 128106595147973) (lf 131407546245323) (lf 16107233392))) (node (node (node (lf 79791760605864921497911300) (lf 136352864600136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226795) (lf 132505178595529) (lf 132507192107217)) (node (lf 85772108734596) (lf 34638576115755) (lf 6510321693) (lf 3260685)) (node (lf 1302559) (lf 104465954111648) (lf 876643) (lf 1187973)) (node (lf 127005875298467) (lf 12175328513094859710530) (lf 7584194605) (lf 13422960712))) (node (node (node (lf 1679533) (lf 128658296356966) (lf 1679533) (lf 1679533)) (lf 483379) (lf 6241689621) (lf 6577340466)) (node (lf 252219172996694036) (lf 8389107771) (lf 1826911) (lf 3178785)) (node (lf 12819095703) (lf 5167947843) (lf 60480052543558) (lf 15704342533)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 1135037413930401964) (lf 17046839422)))) (node (node (node (node (lf 1597573) (lf 16107044904) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 7449747535) (lf 132507192090831)) (node (lf 139273) (lf 279253966913945638) (lf 123709622395033) (lf 139104060407996)) (node (lf 102814874558611) (lf 11732412989545260630046) (lf 140202699612319) (lf 3227975)) (node (lf 6644129827) (lf 13893165251) (lf 136355549880520) (lf 12483354682))) (node (node (node (lf 1613957) (lf 123157785346106) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 8781650092566125297862) (lf 8855513644349823500462)) (node (lf 84672462880915) (lf 66524279136281) (lf 999920078253801626) (lf 3187075)) (node (lf 6241361941) (lf 140200551833759) (lf 123710025179345) (lf 3342701)) (node (lf 1368103) (lf 128107132035269) (lf 130857723322538) (lf 16912539772))) (node (node (node (lf 368657) (lf 126458467762266) (lf 368657) (lf 368657)) (lf 16040583343) (lf 132506252353741) (lf 132507057856689)) (node (lf 30238650327059) (lf 279255615845777434) (lf 8389369885) (lf 3211535)) (node (lf 4228112411) (lf 5570601027) (lf 6913024035) (lf 1089576)) (node (lf 1035927981061849222) (lf 129206375243971) (lf 8389500973) (lf 15033573472))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 3691405347) (lf 50583038361620) (lf 16712016089)) (node (lf 101715631349911) (lf 8389107741) (lf 69825498701855) (lf 3227943)) (node (lf 1318945) (lf 630853) (lf 131407277777063) (lf 16643981317)) (node (lf 102815948431523) (lf 7315628109) (lf 69826572574827) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 7449731143) (lf 132507192058031)) (node (lf 1187977) (lf 101717107859607) (lf 1794139) (lf 8523726910)) (node (lf 120409073868947) (lf 12819325087) (lf 1843297) (lf 3244363)) (node (lf 93469629776035) (lf 8486430125394151096454) (lf 59930565173291) (lf 14630838362))) (node (node (node (lf 581639) (lf 136351925076026) (lf 581639) (lf 581639)) (lf 4228243495) (lf 53331750395977) (lf 1974385)) (node (lf 1946329107) (lf 66524279021593) (lf 6510321755) (lf 3326211)) (node (lf 12684861595) (lf 12819308721) (lf 123709890896033) (lf 3187075)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 1941613) (lf 10201735192))) (node (node (node (lf 9887797121271134814212) (lf 138553095848026) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11215841098488869093392) (lf 8855446076609906966672) (lf 1085498367919587504)) (node (lf 10268893331) (lf 104466222637226) (lf 123709890977949) (lf 3326223)) (node (lf 6375858207) (lf 5570650179) (lf 7315677221) (lf 12483338298)) (node (lf 252227970163589156) (lf 129207314800843) (lf 132507057873069) (lf 15704662122))) (node (node (node (lf 9961593105864873607174) (lf 139653681234026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094058533) (lf 14899937478) (lf 136904768684216)) (node (lf 7969714099905612644488) (lf 16980091067) (lf 15101321435) (lf 3309867)) (node (lf 10625756950164884652048) (lf 112163408068740) (lf 130857454854310) (lf 17046683653)) (node (lf 129204361715875) (lf 15906480331) (lf 62129856897103) (lf 128653061865496)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 14966989007) (lf 131407411994831)) (node (lf 1543675923) (lf 101167352037526) (lf 423388948615217178) (lf 140203773386943)) (node (lf 2214830107) (lf 17114325175) (lf 53332622934096) (lf 3178833)) (node (lf 303139) (lf 43985364631620) (lf 495455339820105770) (lf 15436144742))) (node (node (node (lf 1630343) (lf 123158724870216) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 101553310987325458780586000) (lf 508967238280806448)) (node (lf 204821) (lf 16711622809) (lf 6241869853) (lf 3227913)) (node (lf 12684861589) (lf 855787295642878112) (lf 1013431976714698912) (lf 1106053)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 7315742797) (lf 12215001142))) (node (node (node (lf 1417349) (lf 131956428636256) (lf 1417349) (lf 1417349)) (lf 16174686383) (lf 6107586579) (lf 1085497268139327664)) (node (lf 12282159251) (lf 104466155389082) (lf 139103322218653) (lf 3162395)) (node (lf 14966595743) (lf 111063963566275) (lf 7248560164) (lf 15033171973)) (node (lf 252227970163572744) (lf 1679437) (lf 139104396091565) (lf 16644186232))) (node (node (node (lf 1302663) (lf 138555109113976) (lf 1302663) (lf 1302663)) (lf 4093943829) (lf 14899789974) (lf 8389492796)) (node (lf 1269787) (lf 16980091037) (lf 17114603743) (lf 3178813)) (node (lf 15100813469) (lf 56630151028807) (lf 136905372803303) (lf 1187975)) (node (lf 1053937981860438178) (lf 14832738501) (lf 69826438324327) (lf 139648178307096))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172008) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 5436465227) (lf 110620845065368920025317422)) (node (lf 1695919) (lf 32989107224596) (lf 14564270233) (lf 16980484285)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 17114587355) (lf 3350935)) (node (lf 3422855203) (lf 13893181639) (lf 136355549880550) (lf 12214255623))) (node (node (node (lf 1122437) (lf 139650191573046) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 14966972615) (lf 140203773452463)) (node (lf 10134659219) (lf 3825655833) (lf 122610245001371) (lf 140203706269886)) (node (lf 4093911069) (lf 140200551866543) (lf 123710025212121) (lf 3318163)) (node (lf 11074289796) (lf 119311039013063) (lf 131407546245291) (lf 16643981319))) (node (node (node (lf 684626317392527492) (lf 138551887888456) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452267) (lf 132506252353743) (lf 132507192107185)) (node (lf 1237015) (lf 279256166205636650) (lf 68725987057741) (lf 3293453)) (node (lf 4228128799) (lf 103366442483872) (lf 811075) (lf 10200743941)) (node (lf 127005875364007) (lf 120410416455883) (lf 68727060930637) (lf 14630469649))) (node (node (node (lf 918828892453732484) (lf 131956831289446) (lf 918828892453732484) (lf 918828892453732484)) (lf 417827) (lf 6174687300) (lf 2072825)) (node (lf 252215324504653832) (lf 68723570860077) (lf 69825498701915) (lf 3211553)) (node (lf 14966579351) (lf 565315) (lf 60480052543526) (lf 15704563818)) (node (lf 10994736881380318609451) (lf 7315529805) (lf 1135039063399170220) (lf 10200875032)))) (node (node (node (node (lf 1204359) (lf 16643981352) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 6375989323) (lf 132507192090799)) (node (lf 270353) (lf 279253966913945622) (lf 136904298930329) (lf 2089087)) (node (lf 120409073885339) (lf 11732696719070832476190) (lf 17114587343) (lf 3342663)) (node (lf 3615787041520735256611) (lf 127007486173379) (lf 1925227) (lf 13422362631))) (node (node (node (lf 73735) (lf 126456320278586) (lf 73735) (lf 73735)) (lf 3154468903) (lf 1712209) (lf 9372026984762365821102)) (node (lf 1220629) (lf 3825541145) (lf 120960977551514) (lf 3195139)) (node (lf 6241624093) (lf 9371806279240076607646) (lf 123710025113761) (lf 3285391)) (node (lf 30239321546787) (lf 128107668906181) (lf 1071986469458493610) (lf 17046683655))) (node (node (node (lf 630801) (lf 128657491050586) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 132506252353737) (lf 132507057660081)) (node (lf 10256524826167014998022) (lf 105016045559963) (lf 105181121531399715726917660) (lf 3244303)) (node (lf 6375596059) (lf 6644342851) (lf 7181459523) (lf 12214255621)) (node (lf 1035927981531652230) (lf 129207314784459) (lf 110016824881924623630434348) (lf 15435874321))) (node (node (node (lf 647175) (lf 131957099724906) (lf 647175) (lf 647175)) (lf 3691405331) (lf 6174572564) (lf 16712016057)) (node (lf 119307817394327) (lf 11658900734477227884572) (lf 69825364451407) (lf 3162411)) (node (lf 53328528793625) (lf 112713432342723) (lf 128108608413863) (lf 16644087928)) (node (lf 129204227498147) (lf 14027432139) (lf 62129856929871) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 7449862223) (lf 140203907735759)) (node (lf 1319057) (lf 105015642742935) (lf 52233044189211) (lf 8523595838)) (node (lf 837756402579759250) (lf 17114325179) (lf 53332690051153) (lf 3260747)) (node (lf 1351717) (lf 1646665) (lf 61030076801099) (lf 15033171975))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 62127843418185) (lf 62129856716849)) (node (lf 172051) (lf 12416639129) (lf 68725987057755) (lf 3350935)) (node (lf 14832345243) (lf 12819243169) (lf 1013431976714764496) (lf 3219847)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 7584194667) (lf 327697))) (node (node (node (lf 1286289) (lf 139652607492186) (lf 1286289) (lf 1286289)) (lf 11216124826914795126800) (lf 745555) (lf 8892402629997261095088)) (node (lf 100615985504407) (lf 104466222637210) (lf 139103053766861) (lf 3211543)) (node (lf 10805829787) (lf 13356277955) (lf 6644342821) (lf 13422862408)) (node (lf 216195324652584968) (lf 129207314768067) (lf 139104127639757) (lf 16107044881))) (node (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (lf 4094058517) (lf 14899937430) (lf 2072701)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 123710025195727) (lf 3178801)) (node (lf 10805829785) (lf 112163609419908) (lf 127558852591782) (lf 17046741118)) (node (lf 129205167055019) (lf 14027432133) (lf 62129856897071) (lf 131951596797976)))) (node (node (node (node (lf 73733) (lf 128655075131446) (lf 73733) (lf 73733)) (lf 12684992677) (lf 16040730831) (lf 131407411994799)) (node (lf 1812111379) (lf 855785096552431766) (lf 423388398255423514) (lf 17114710238)) (node (lf 1946378261) (lf 17114325167) (lf 53332622934048) (lf 3211601)) (node (lf 3020234789) (lf 40136872591368) (lf 495455339819909162) (lf 15704342535))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 101553901283135817486237712) (lf 62129789599792)) (node (lf 237589) (lf 136351858475160) (lf 68725718605853) (lf 3178765)) (node (lf 14832345237) (lf 104466222612656) (lf 1013431976446263456) (lf 139269)) (node (lf 88859811120685952352403462) (lf 1663051) (lf 7315742765) (lf 12482723857))) (node (node (node (lf 1679493) (lf 136354475212896) (lf 1679493) (lf 1679493)) (lf 16174686381) (lf 6241804357) (lf 811091)) (node (lf 12282224791) (lf 1548349) (lf 1008927827197264028) (lf 3195163)) (node (lf 10671579287) (lf 1613893) (lf 6577225764) (lf 15033475168)) (node (lf 1400875) (lf 5167996997) (lf 1135039063399416012) (lf 16912449553))) (node (node (node (lf 1433735) (lf 139654620758136) (lf 1433735) (lf 1433735)) (lf 32989107339300) (lf 15101272265) (lf 8389361724)) (node (lf 50031738724379) (lf 1135011022429847708) (lf 15101321375) (lf 3277117)) (node (lf 15100813465) (lf 12027628456416746422278) (lf 132506789404873) (lf 10200743943)) (node (lf 1417261) (lf 15906480325) (lf 69826438324303) (lf 12214255656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220e08b800900cd 0x16aa442c0db08f1 0x1b3403a488786b2 0x1abc39b86cc9113) (w 0x6f4445c00700ea 0xf441ae488d8376 0x11d2448c381111f 0xc0c34a48938716)) (q (w 0x17642eb8066912b 0x1b2c39a871c912f 0x1aac39a86be9133 0x2276003889b80aa) (w 0xf5c2d8489f817e 0x228e35580069143 0x1b02452c6ad016e 0x229e02a86c18d62))) (q (q (w 0x9240ca48a98d9a 0x88c1fa80669157 0x225a456c5ad0b66 0x135c03348af85f2) (w 0x1c0d2889a9163 0x22ce35780069137 0xb5a45ac1b70519 0x45425548b7862a)) (q (w 0x22ee05e87f09173 0xb6245ec6170d3d 0xfd425748bf83d2 0x230e2f588589183) (w 0x222462c5450b45 0x16ec2cd48c7849a 0x16dc2ce48c98a8a 0x7e42d948cb8a8a)))) (q (q (q (w 0x231e21488c6919b 0x1ac43578547000d 0x234622b8664919f 0x157a469c5430ab9) (w 0xa9414148d586d6 0xb9413f48d784c6 0x10241d148d984ca 0x236e012801f073e)) (q (w 0x1c3246ec54b0cc9 0x84141470d8e66 0x238613288df8046 0x157a376c7330dd9) (w 0x9401188e38a86 0x239e1be856491cb 0x11f2474c4b70cfd 0x17cc34a48eb8a0e))) (q (q (w 0x23be17d806691db 0x11f2478c3d70961 0x7c0ec48f38a12 0x139c34b48f58046) (w 0x23e6272869691ef 0x11ba47dc6110d41 0x8433387710986 0xf5425848fd804a)) (q (w 0xf5425648ff8a0a 0xbd416b490189ee 0x1b7e39b86de9207 0x1b3603a81070d9a) (w 0x241634b84170d29 0x11ea36ec7350db9 0x177403349078716 0x242e27a84769213))))) (q (q (q (q (w 0x1a4a486c4e50d25 0x13ac291840d881a 0x24461248088921f 0xa7414d8169084e) (w 0x1d0439c847708f2 0x244e1c585728e73 0x143c48ac6250d3d 0x2466188829a922f)) (q (w 0x246e2a185f30acd 0x159248ec5430ad1 0x24862f9891f8a86 0x1d82484c5db1211) (w 0x13ac34c492391ca 0x249630186928d33 0xb72493c2b90e71 0xde423e4929822a))) (q (q (w 0x24b62e0867a9257 0x1d3c497c26311bd 0x1d72493c0c7124e 0x11aa47ec48111fa) (w 0x23f449349318cc6 0x1ce4153874e924f 0x31c49388fd0546 0x23f621d85228e73)) (q (w 0x1b52493c2e50591 0x103235bc0750d6e 0xacc497440d8816 0x23d236ac7390eda) (w 0xc44150874b035a 0x1d3c15988e10ea6 0x31c39c876d0daa 0x1ce62e0867c8dab)))) (q (q (q (w 0xc34368872f0e05 0x182c34f470380ea 0x23d62dd876491c3 0x15ca499c1ad0af5) (w 0x5fc07c49358c26 0x19741208652926f 0x24be154892e9273 0x15d249dc5e90d25)) (q (w 0xe2c23c493d8afe 0x250632f88d4927f 0x14fa4a1c3890ae5 0xc743514945891a) (w 0xc7c30c86a6928f 0x22c626c88b08d4f 0x5660ac81650685 0xe9e23b83a708f9))) (q (q (w 0xabc4a4c03f01d5 0x1f34240853e9297 0xdd24a6c0970136 0xe4c49a494f87fa) (w 0x1a8c19088c6926b 0x137429d49518d3e 0x70c2ba495382fa 0xbf447749558c2a)) (q (w 0xd641f8837491df 0x1c4639a871092af 0x181c36987270e61 0xdac2ad495980ea) (w 0x25762dc867a92b7 0x257e2a285bb12b5 0xd124b0c0bd0501 0x25963de8963863a)))))) (q (q (q (q (q (w 0xd0a4b3c5bb0cf5 0x228a4b4c30105be 0xc0416a48a38d5a 0x25b613488a292d7) (w 0x1f5423f895f0f89 0x130c33d495f8fc2 0x257c4b8c7cd12df 0x257e3f087d50b76)) (q (w 0x1f124b9c0bd08d1 0xc5c1a1497592b6 0x26404b834292ef 0x1f1424382be92f3) (w 0x1f424bdc54512b6 0x16dc3ec86110aca 0x11f41bc897b0a8a 0x1a7c154828f018e))) (q (q (w 0x23441a387c90a0e 0xc743e087bd04ca 0x25c34a87e5062e 0xc042a287dd0132) (w 0x234428387c892f7 0xc5c34f87c104ca 0x16d42bf897492fb 0x1f443ec86590cb6)) (q (w 0x25f43f285fd0bda 0x17a42a2809b0132 0x257c4bc866712f6 0x23443e449798faa) (w 0x1ee24bdc69d0956 0xa8c13f897f8346 0x3f44bd8981868a 0x151404c80970592)))) (q (q (q (w 0xc044c0497b84ca 0x99404c809712f6 0x25ec4be86a092f7 0x1afc02a497b8a8a) (w 0x1aac2de86ad12fb 0x6740d280070ab6 0x116c22c8463017e 0x1514332828104fe)) (q (w 0x1a5c27284aa8d57 0xb2446880fd0f92 0x1f9413287d50a8a 0x1aac15183450602) (w 0xbd43e0826512f6 0x22c4bc82df0d12 0x1dec3a08099012e 0x11f2355c95f0faa))) (q (q (w 0xc74350495f818e 0x25ee05c828092f3 0x26404b82a912c9 0x2606131828e92cb) (w 0x1d24c1c2630521 0xd9c45948a99152 0x1cdc35746b18d62 0x22ce2db855a8d5f)) (q (w 0x2ec44e49858a8a 0x1dec3a0808b0166 0x26262dd867c930f 0x15142de836d0ab5) (w 0x116422d889c9317 0x263e23584c5131b 0x18e24c8c5fd0acd 0x9ac14749938876))))) (q (q (q (q (w 0x265e2fe8564932b 0x15724ccc3db0961 0x7142bb499b8a8a 0x267e0e2857a933b) (w 0x1a4a4d0c3010d2d 0x17a42b249a38bda 0x269e16f827e934b 0x19624d4c36b08cd)) (q (w 0x26c04c860b0ba2 0x26b62da855c9357 0x238a4d7c1a30505 0x68c14349b18346) (w 0x26d616f867e9367 0x15c27184f509c1 0x36c07c44e180b2 0x17a42d587d4936f))) (q (q (w 0x199434983bf0b2e 0x26e622b84e50932 0x25406d82b701f1 0x25cc3da49bb812e) (w 0xd0a4ddc4b31376 0x25c4dc868b1342 0x138427284b30132 0x1ef413184f50f92)) (q (w 0x1f2422b85271376 0x9fa293c7e509ea 0x98c332468b8346 0x26ee33387dc9373) (w 0x159a4dec43b0a39 0x2f414149bf836e 0x160424283ba9383 0x270e04d80950716)))) (q (q (q (w 0x16aa4e2c5b50ab5 0x17cc34949c78b6a 0x1a1449d85aa9393 0x128427289a30faa) (w 0x149c02c805709be 0x196a4e5c7e509c2 0x26432d49cd8afa 0x49402a49cf8136)) (q (w 0x23544ad846f041e 0x1f142a2898b06d6 0x1ab435f89cf0afe 0x147c0a380750d96) (w 0x8e42ff85fd0fa2 0x22c34986970bd2 0x1f94259877b0e82 0x68c2af420f8faa))) (q (q (w 0x1afe49d86588d5b 0x83c2e8809b0132 0x149c3e689cb0fb2 0x83e27084e50fca) (w 0x83c27e850709bd 0x234a107c05900ae 0x117433244e18346 0x149e1bc89a488bb)) (q (w 0x258e04c809712c5 0x19fa4e5c3110f81 0x12cc49649d185ca 0x18c42d549d38fc2) (w 0x275e2e087d893ab 0x1f524ecc5b50cf5 0x184430587d10a96 0x1f54305865893b7))))))) (q (q (q (q (q (q (w 0x26564ca87c093bb 0xc744efc2b90689 0x19fa4f0c099012e 0x4544cc49e38966) (w 0xc0c34b49e5802e 0x27a62fe869293cf 0x27ae02b805909bd 0x1d24b2c2a312c9)) (q (w 0x16dc4cd46cf8d9e 0x27be22b89a893db 0x12cc4f5847f0f8a 0x17a434a49eb8f92) (w 0x27ce01f81d893e3 0x16ec32b86090fa9 0x27d604d80990b6a 0x1f524fbc5430cc9))) (q (q (w 0x17a42fe86590ba2 0x1a7a4fcc09b0132 0x14fc26f49fb8c22 0x25c02b805913d6) (w 0x15924f5c20f0136 0xc043e8828f0cc2 0x1a7c35185e90c36 0x5c05584b107b6)) (q (w 0x251c3de80e1055a 0x1df403d80590f6a 0x27f6063837900ee 0x259418083171329) (w 0x36c3de89958d46 0x11d423b80c713fa 0xb5a4fec20f13d6 0x1dc3be80e10156)))) (q (q (q (w 0x27fe18086948efb 0x10ec500c36b0739 0x28161c587c51407 0x11d41bc89210fa2) (w 0x83c4f584d30f9a 0x11ba4fec9fd0fca 0x24b43f04a0786d6 0x256a4fec4b313fa)) (q (w 0x186c34f4a098b82 0xe44070847c9417 0x25fc1414a0d802e 0xacc05e89730cc6) (w 0x2802507c7b50966 0x11f421d8a0186f2 0x283c24380db0f8a 0x134c3e689fd041e))) (q (q (w 0x1a7a4fec9eb13a6 0x24843f28543134a 0x281410787d106f2 0x274c26987cd06f2) (w 0xc041a149a593d6 0xaa4131828f140b 0x269423e80c70d12 0x274c1078099012e)) (q (w 0x1df24d2c9fd0f7a 0x1f0417a833d01e2 0x1ef404c80970606 0x2ac4cc477d8602) (w 0xde44af4999802e 0xc743de8565132a 0x276c34f85e90d46 0x83c4fd869f0fa2))))) (q (q (q (q (w 0xd0a4afc9a50fb2 0x27fc04c80970d12 0x1f62344c95f0fca 0x257c3f289a513f2) (w 0x1aaa344c7d10d12 0x1a242bf89cf0c12 0x19ac10784750926 0x27ac26989a50fb2)) (q (w 0x15ac32e468981b6 0x26c04c86850cb2 0x273e4fc891e932b 0xde44ca87d10fca) (w 0x257c4d287d90d12 0x273e4e787d08d13 0x257c3f289a50fb2 0x182432c49d386f2))) (q (q (w 0x26c04c86850d56 0x1a2423e847713a6 0x1a264d287d9041e 0x1f641bc8995139d) (w 0x26564af87e5134a 0x1f443f289f90d29 0x265423a847d0efa 0x1f644af87e5041e)) (q (w 0x17a449949cf934a 0x273c15486950526 0x11d423e80c70efa 0x83c34487bd132a) (w 0x147a149c95f0fca 0x281434a4689824e 0x16d416f86590bd2 0x26404b867b0cfe)))) (q (q (q (w 0x26943ec84b30136 0xa4c4af87e50fc2 0x15c02c84e28527 0x16428a894c80b3) (w 0x199c14987dd041e 0x157202cc2930fba 0x99413f42938b8a 0x24ce2bf89f48efb)) (q (w 0x1b2a4a6c35907b5 0x151443246cb8e6a 0x59423e495f8a86 0x269628886a2932b) (w 0x98c40a49cf865a 0xc7c35049d384ca 0x1a824fcc61913b7 0x24424fec619064e))) (q (q (w 0xdac41d49118076 0x283e2a1895a940b 0xa6a508c3fb08a1 0x18e2509c31b01ae) (w 0x10ec2f58a158b72 0x136c26e8066942f 0x1324344867e9433 0x286e0e282a08d13)) (q (w 0x287613583030591 0x1782384c7350e11 0x22b22efc5df00ca 0x178616e82d5026a) (w 0x5aa50fc5430acd 0x6020b5c1790226 0x24b2510c1570262 0xe0c23c4a23896e)))))) (q (q (q (q (q (w 0x289e0fc82d4944b 0x1d2514c4e70d25 0xb5a44cc43f1132 0x186c3544a2b82be) (w 0x28be259851e945b 0xb52518c3790ae5 0x6440d44a338326 0x2a409980c28323)) (q (w 0x4ce0fb82d48153 0x95402a86c10df1 0x1abe35780068353 0x196a360c17d0685) (w 0x19f251ac65507f6 0x197c2ad4a378b72 0x15439386c69473 0x28ee09682808d8f))) (q (q (w 0x1a5a51ec2ed0cfe 0x29061858a3f89da 0x290e11c82370519 0x291626482ed0cfd) (w 0x1d2523c4fd0d45 0x7c416a46cb8d96 0x174c2ea80669493 0x2936226853c9497)) (q (w 0xd02527c16305ad 0xf542164a518262 0xf5430e85aa94a7 0x295e1f2863894ab) (w 0x15d452cc1ad0519 0x195420f865c94b7 0x297e1c9857a94bb 0x25324abc02d12ad)))) (q (q (q (w 0xa4054494d87e2 0x288604b8a208153 0xdda0d3c02b034d 0xb41b84377805a) (w 0xdd6016837486e3 0x7320e5c03b0395 0xac0d541cd8076 0x31601480c48357)) (q (w 0x73a0e4c03b0391 0xe407041cf8076 0x231e01e88c681c3 0x11a0c0c0970301) (w 0x2641304047806e 0x30e01480c284c3 0x1152229c09b08a5 0x26c22844558136))) (q (q (w 0xde01b804888a3 0xe52024c02d06e5 0xb44a74373807a 0x253e04d8a10872b) (w 0x1120c8c2150321 0x24c21f4045803e 0x10600f8040842b 0x10f2021c01f0085)) (q (w 0xd41bf443d8126 0x6fe01981be86ff 0x952068c03101a1 0x23c0ba42558122) (w 0x5ce047817282eb 0x33a12bc09104ad 0xadc50940cf8062 0x254601e8950887f))))) (q (q (q (q (w 0x2232506c0131419 0x1514468488d8066 0x1ace35980069423 0x152003c6b5000d) (w 0x1b0c02a46b58d8a 0x15636480548d87 0x1d2362c6d100e9 0x1cd437740758da6)) (q (w 0x1b4639b86f08d93 0x1af2369c7370e25 0x1ccc36c46bd8e66 0x1ace39986b28db3) (w 0x1ad2377c72f0e2d 0x1cbc36246b58e5e 0x1bc639387188d8b 0x1a03ac72700e9))) (q (q (w 0x1c1c02a40078e0e 0xe601c801a80ab 0x6a040c0810035 0xf400d403b8076) (w 0x1f603e801a807b 0x6a03fc07f0035 0x1e3400d47078f2a 0x1c5e3c2801a8e27)) (q (w 0x6a38cc79d0035 0x1e4400d47278f02 0x1cce3d0801a8e5f 0x6a39ac7b10035) (w 0x1e6400d47378f52 0x1e163d6801a8f03 0x6a3c4c7890035 0x3c044401b8f4a)))) (q (q (q (w 0x460088088801f 0x222009c0130111 0xbc02240898e7a 0x1060178040808b) (w 0x112021c02f0085 0x2340204045811a 0x10e04680428083 0xda023c027008d)) (q (w 0xac0c84037804e 0x2263a280888057 0x1c1a0c8c3111205 0x1d5438947078eb6) (w 0x1c5e3a687168e27 0x1c9a38cc7630e31 0x1d5c39747278e92 0x1cce3b387328e5f))) (q (q (w 0x1cda39ac7770e69 0x1d7c3c047378ede 0x1d6e3b987848e7b 0x6a3c0c7510f11) (w 0x684469401b8ed6 0x16ac10c85b28f0b 0x1e360d188d88f13 0x1e462d587890bcd)) (q (w 0x1e5601e803b0af5 0x16b23ccc063022d 0x98410e879d8426 0x1e9606e829a8f43) (w 0x1ea6407878d1069 0x216a3d6c095006d 0x20c28947b19186 0x17042dd886e9187)))))))) (q (q (q (q (q (q (q (w 0x284e2a2855a9207 0x16ec2ad4a618e66 0x284c43a4a6392be 0x299e0b1811694cb) (w 0x279c41089a3103d 0x29ae2dd887494d3 0x12dc4274a6594ca 0x152c4c84a6d90b6)) (q (w 0xf401c84789323 0x29c62bf857294df 0x108c2d9878903f5 0x292c2d54a73810e) (w 0x7e452585ac94eb 0x20d44f3887e94ef 0x70c2bd4a799046 0x91c125819494f7))) (q (q (w 0x29fe0ae818094fb 0x2a0615a803f03b9 0x1f9a541c5bb103d 0x1fa2542c2ad0556) (w 0x2a1654287ff056a 0x2a1e21c84331151 0xeea544c1f90bc1 0x4a545c41d084e)) (q (w 0xa32546c50f0a22 0xaa43ff4a8f84d6 0x13044544a918562 0x222a549c51f121e) (w 0x152428e809f080e 0x11a424d84990a8e 0xc1c18284b50cca 0x1e0c3a587b70d2e)))) (q (q (q (w 0x2a5636f8888880f 0x1ba40b9811d0935 0x147428f840d0d8a 0x26ba08ec457096a) (w 0xdb42334a97817a 0x25f454dc4c11533 0x2fc05b82e11146 0xa0c3be85470a92)) (q (w 0x1ba254ec2650cca 0x1bbe0b983c50dde 0x2a7e0b986b50dd1 0x412550c6d90d9d) (w 0x9943324a95952a 0x213430d884e9547 0x2a72552c5430a8a 0x214c553c1a30562))) (q (q (w 0x1d643c987c7100a 0x3c00887068f27 0x148a3e4c7c90026 0x2272554c093011e) (w 0xc1445441038206 0x16f44534aab860e 0xa3a556c55d1112 0x12d42344aaf8606)) (q (w 0x2ace0db89909563 0x7740ed8183037d 0xb840cf827e956b 0x2ae606d829a956f) (w 0x147255dc16d0685 0x6c44454abd886a 0x36c23b4abf836a 0x109c21f85129583))))) (q (q (q (q (w 0x2b1612f86589587 0x2b1e3e7879b1151 0x1cb2564c9e70ffd 0x229a396c5cf00aa) (w 0x2b2e2af888907d6 0x101a566c0bd0fcd 0x99440284e708ae 0x115c25a89a8880f)) (q (w 0x116422d88a2959f 0x2b4e22b897295a3 0xadc14d4ad5896a 0x2b543fc8ad781b6) (w 0xc04160866714f2 0x199c4294ad98d2e 0x225256ccad915b7 0x139c56d4add8be6))) (q (q (w 0xae455c4ad995b2 0xc0456a88250ff6 0x21f4273869713ce 0x1bba56ccad910aa) (w 0x1bc2cb83df017e 0x119c234851f0002 0x2b5408e86650932 0x1a4c1328457096a)) (q (w 0x1a5c18283071552 0x197c231855e8003 0x1e4c231c283023b 0xac433582650346) (w 0x620380010b2f 0xac4377c265156d 0x131426088a68f27 0x42738596956f)))) (q (q (q (w 0x21fa000c40715b2 0x215c22b8667154e 0x1ebc3f188131102 0x2182000c0010eea) (w 0x15ca203c0010cce 0x12e454c45978c12 0x2dc451897d1533 0xa0c2a38549017e)) (q (w 0x9940d186650f26 0x115c3e5875d0f2e 0x17a44864aa78562 0x101c553885e95b3) (w 0x600088071096 0x1b32203c4231299 0x68c2b046cd8466 0x2b7e0d1877c954f))) (q (q (w 0x2ab62a286011559 0x150c27086051595 0x16f42ce4acb8346 0x2b8e16f8ade95c3) (w 0xe8a572c3910af5 0x2ba621a8ae7807e 0xea290cabb0a41 0xd0a55dc013001e)) (q (w 0x2fc140415d82ba 0x2032575c26505c6 0x16b2576c80b0ba2 0x12141de41ef83de) (w 0x2bc61b5856095df 0x2adc579c40d0a39 0x2bd637286e70d96 0x2bde16486cd058d)))))) (q (q (q (q (q (w 0xa3c5218aa1019d 0x11641b184669543 0x116c05b846886c7 0x2a762318a9c95f3) (w 0x1aca57dc2650346 0x25f455b836315f2 0x2bf636586cf1112 0x1a5427684eb060a)) (q (w 0x203257fcaeb0d26 0x22c428e825f150e 0x1d2c3dc87b70966 0x11ba580c7830e9a) (w 0x22244be8ab706da 0x17fc5764b038d96 0x2c043468b030bf2 0x2f414082df0686))) (q (q (w 0x2a4c57a816d02e6 0x1a5c1808307060a 0x67457f8aeb04ca 0x1edc3a58783034a) (w 0x2b441b6897c95db 0x2bda580c46908de 0x99457c8b0104fa 0xb3213ec19d15d6)) (q (w 0x12ac44480fd0466 0x1a4413e84b3156e 0x2bb427284ed09d6 0x12540d2819d15fe) (w 0x1e0c3a587b704ca 0x1edc3a58783153a 0xd3c332427d84ca 0x8b411b81d4869f)))) (q (q (q (w 0xdac4a08466846f 0x2a7656088229283 0x772576c54510e1 0x76257bc08d0122) (w 0x2bec57fc02f0066 0x2c0e13288df15ee 0x624021825703a5 0x149416684350872)) (q (w 0x1b7c55b8173020e 0x1ae437286f712fa 0x8dc57e86cb1112 0x1a5434b84ed09d6) (w 0x2dc3778aeb11be 0x2c161328283017a 0x2a4e57a81731525 0x9f613e81a31605))) (q (q (w 0x2ae257ac36b08d5 0x1fe44118b038602 0x7141c98aba960f 0x21c41ea85b29613) (w 0x72c2fe80110326 0x1a5414e8b0910d2 0xc6c06d847d118e 0x1dbc2728ab90632)) (q (w 0x121c49f4b0b8fba 0x2c361bc891e927f 0x71423e85051575 0x2c2c34b4b0f9612) (w 0xabc58388230ff2 0xa8c33382a50562 0xa8c5814b0784fa 0x2352581c2b30fce))))) (q (q (q (q (w 0x119c237865f04f6 0x200c1b5839d0a2e 0x11f423b8379090e 0xacc3f384e501b6) (w 0x145e06d893e84f7 0x2a44581827b0d2d 0x199c13e8b07101e 0x1dd41588afa84f7)) (q (w 0x21fa13ec7e30f5e 0x9ec409827d0cce 0x6c402181d884f7 0x9ec000427d8d7a) (w 0xa7c0d6818e84f7 0x13ac15b80db15fa 0xc141618a93104a 0x2c1418083070606))) (q (q (w 0x1dc43ef87ab04ca 0x197c3778aeb01c6 0x119c1b480428587 0xcfc0c5825103a6) (w 0x99416f82c30cca 0xc0c41282b70602 0x1b2c4be86b915fa 0x2a4c2758889156e)) (q (w 0x2c14182830715d6 0x1bbc3d580e30346 0x68c3be87710fbe 0xc6400881ca8317) (w 0xa6c14e85050ade 0x10fc06d847708f2 0x12540c5881083a7 0x12240e986748317)))) (q (q (q (w 0x20943f081d3857a 0x62c158887d054a 0x64c0fd418b9022 0xabc13282828587) (w 0xd1249fc1a3017a 0x116c3574a9384a2 0x2adc4b98afb88b2 0x62c49f87fa9607)) (q (w 0x413d88111102 0x6b406d829e8317 0xadc19f825103aa 0x9ee18083031036) (w 0x2c1642e85ed10b5 0x6b4587891d10b1 0xa6c14e83790632 0x1f343af80db08fa))) (q (q (w 0xa3a583c43f056e 0x2c1c40d8aa102a6 0x1a5c34a84e5082e 0x2dc05e87f104f6) (w 0xac456f82df0506 0x1f2c3cb826510be 0x11aa13dc6670346 0x17f442d4b0787d2)) (q (w 0x218c13d88069617 0x6000818b10c2 0x233a0c5c45b01a1 0x9c4358427b8a92) (w 0x9c613d86650abe 0x244a358c38b0af5 0x1b4c44448cf8afe 0x25f41b186ae961f))))))) (q (q (q (q (q (q (w 0x11a21b1c0bb0166 0x222455b836315f6 0x2d435743638d96 0x119c1b6836712fa) (w 0x222455b8afb08d2 0x13ac57940b58d96 0x2c4626189d095e7 0x41c589c1e50595)) (q (w 0x199436e86c90a9e 0x11844be86c30d66 0xa041f68199016e 0x19f43c9877d15d6) (w 0xac413282e513a2 0x1e5c3ae87cb10be 0xc1418384951622 0x1b7458888068dbb))) (q (q (w 0x17342e5889c8dbb 0x2c5e3e681d2962b 0x1fc258cc5830ce9 0x9941728b1712c2) (w 0x2c6e0e987f0962f 0x201c40d8b17055e 0xc0c36e8b110f9a 0x2fc14246dd8002)) (q (w 0x16662cc81e4962f 0x217c58ec2b115bd 0x25f258fc80705ca 0x274426584cd0dde) (w 0x206a590c9050d96 0x2c8415282af1636 0x1f343e5875d0f2e 0xb1a3cbcb1f100e)))) (q (q (q (w 0x1a5413282e50466 0x53c16447978f2e 0x1e5c34b826505ca 0x1b7600086dd1622) (w 0x1b743cbcb1110c5 0x1b8c08346dd8002 0x1bbc14086b5013e 0x36c07b4b1b84ca)) (q (w 0x7c36a80e6963f 0x16540f246d58042 0x131c54f85228b2b 0x2a7e2758af3081a) (w 0xabc3fc82a31571 0xc0c41183010562 0x21a2590c78d0562 0x97c32e4b238bfa))) (q (q (w 0x229c54f8888964b 0x2c9e55c87e6953f 0x1d3a55ec4c71579 0x4439b474f925e) (w 0x2ca60088716925f 0x3a258dc14d1635 0x41a595c151028e 0x1a0a5c14b0142)) (q (w 0xf1438d80550ef2 0x1c6e25d89d0800f 0x2cb616484970d2d 0x212a597cb110001) (w 0x1b740008b2f0e36 0x1b761f784508003 0x2aba38dc5cd0cf9 0x17343c24aaf84d6))))) (q (q (q (q (w 0x103420a83a0965f 0xc1c18288889663 0x2cd60ef85ac9667 0x2cde05e8265135d) (w 0x25ee13282e312f5 0x2cca59cc1990505 0x222259dc3030f0e 0xb241028233156e)) (q (w 0xb8c51d4233859a 0x2cf617182809477 0x13ce362872509e5 0xb1c05b814f0d99) (w 0x53e13282810592 0xa62366c2651475 0x68c0ec47258382 0x15ea017c02f0066))) (q (q (w 0xfc5984a3b838e 0x148c1f2851e9663 0x58e0b184ae967f 0x252c07480b101a1) (w 0x58c2544b41807e 0xd5c1d2837082c7 0x2d1653384ae9687 0x11525a3c5b5154d)) (q (w 0x1bbc4534b498836 0x19925a5c2af12f6 0x1c2c1bf4b4d95f6 0x2d462c08912969f) (w 0x7925a9c2e50e71 0x2a1a5aac2cb0332 0x16b43e94a878126 0x17ec0f286f50d8e)))) (q (q (q (w 0x1e325abc1df0bd2 0x8c1424b59855e 0x2c6c5aa4b5b8042 0xabc4b048d991b2) (w 0xb9413288d89637 0x165246cc6c70dea 0xfac31c418d831a 0xb9458e44398872)) (q (w 0xd641f883708b2b 0x15340d8856686e3 0x2d762438ac096ab 0x274050823308d1) (w 0x9ac1478aa108b6 0x8ce261892c813b 0xb9c2e4c5c90cf9 0x1a2455e897c96bf))) (q (q (w 0x2d8e174867e96c3 0x171c33d4b658992 0x17ec34a4b67898e 0x1574058827a96d3) (w 0x2d2c0d185c30506 0x1dc43ef87ab04ca 0x11fc4494b4b8562 0x2db605e846a96d7)) (q (w 0x25ec5a0c1751681 0x120c4db4b6f8562 0x1fec4dbc17f056e 0x1b6c3748b6f16e3) (w 0xc1441285f90d8a 0x1a5c4f38693060e 0x1f7c3d587ad0a2a 0x1b6e423887910fa)))))) (q (q (q (q (q (w 0x10dc31c83eb15cd 0xe8221bc6911556 0x5d25b7c40d0826 0x252c0a486c50dd2) (w 0x10dc34a85fb017a 0x145401f897b16de 0x1bbc3b887df0f56 0xf3c22944378562)) (q (w 0x5e41a146c587aa 0x71416f87a11576 0xe2c2bd8adf038e 0x180c2ff886710de) (w 0xac43b587d9080a 0x17a418188210602 0x2bec58384688dd3 0x2aac05e82830332))) (q (q (w 0x1e8c13286e91666 0x25ec37787d70ed2 0x1502374c6930562 0xbec4778a190892) (w 0x5fc24682b70682 0xc0c41086e90fee 0x1a5c3b587d90602 0x2cca374c87710f2)) (q (w 0x47405b8aff04e2 0x17e40d18af70506 0xac446f86970d26 0x170c553476b84ca) (w 0x22944be4aff86da 0x9943778aeb0506 0x9941718b16960f 0x2dbe02a8720962f)))) (q (q (q (w 0xbf4456823b0f41 0x21c415b8341068a 0x268c53c83010bd2 0x1f743b786970d26) (w 0x134c27a853a96e7 0x1fe40bf8b7296eb 0x4160893f0ed6 0xadc5498ab48ed7)) (q (w 0x2d2c3fd804302fe 0x1b3c44486bd0dda 0xc1441285f30bf2 0x279c3498301060e) (w 0x1f7c43e82b10d2e 0x4374876b0f56 0x8a412b46e9872e 0x1be402181dd03b2))) (q (q (w 0x47405b82710d76 0x1e4c0d18283017a 0x1da43d1839704ca 0x1a523b5c8770562) (w 0x26c29f4a938bda 0x2ac4854b4b812e 0x2c1a5b9c179022e 0x151c2a481d90066)) (q (w 0x47435d86650086 0x2bdc14188a7017a 0xe5c57581a315fe 0xac43c9826511be) (w 0x2dd45b984aa96ef 0x21a24a9c95309a6 0x11d41bc838b1242 0x13943b58b7708fe))))) (q (q (q (q (w 0x2d02374c0010dd2 0x1b2c36786e50db2 0x26dc3fb897b1662 0x1a4c18383051042) (w 0x1eb428a869713ce 0xac442187d70f46 0x1524583476b90ee 0x235425c8b418a8e)) (q (w 0xb044a988511282 0x68c3eb87690f46 0x2f43fb44b98562 0x68c14184b90906) (w 0x210c158876b09ca 0x12e6132887710f2 0x25c04d820f0a81 0x26dc3bf420f9696))) (q (q (w 0x2bdc4538aab1676 0x2bac0d1893f15fe 0x1e4c158826511be 0x1a5c34985f90f5a) (w 0x2aae15789c08ed7 0xb0453c89b70ff2 0x29e63d682650002 0xa943fc89b71045)) (q (w 0x68c53c4b3b855e 0x1a323b5c0010ed6 0xb7c55384b30b6a 0x68c56f836b1282) (w 0x5fc15b834094f3 0x2bde0d18af69697 0x2da25b9c36b1309 0x16429e4b75860a)))) (q (q (q (w 0x18fa5bbc0970136 0x19925bcc0930122 0x2bfc141811d1682 0x99446f878f0346) (w 0x1e3c1588a788f1f 0x12a23c7c2b115ee 0x225c34646c58d8a 0x14f41e7817d11de)) (q (w 0x1b1626986c50952 0x1bbc5758aff114d 0x22245998b6894f3 0x1f6c3d3876d14f2) (w 0x1b1442984f109de 0x29e63ee876f09ca 0x29e4438854511a9 0x1e3c4228b3b0346))) (q (q (w 0x1dae3d680010ed6 0x114c063841b08f5 0x20941fc8303051e 0x120c4db853b0a7e) (w 0x139421b87fb02fe 0x21f442386db0562 0x99400084b90ed6 0x2aea21bc6e90f5a)) (q (w 0x11d425cc4ff09f6 0xe2c2bd81c7038a 0x1ee42f485f31012 0x2b24349847f0e9a) (w 0x202236dc80d0002 0x1ba61bc838b1242 0x11d221ec71d0879 0x1b6c272847f0dd2))))))))) (q (q (q (q (q (q (q (q (w 0x1b6e21b8001101a 0x2f4072818b08d5 0x1b9436c817506d6 0xc1c2fc86cb0d9e) (w 0x25ec34b869316ea 0xa244db87e70566 0x1e0c3db85151592 0x203c40688030f5a)) (q (w 0x11ac05b827a8317 0x13c422b88890cca 0x202c362880509de 0x13945ba836b130a) (w 0x436d88030316 0x1ee43db881104ca 0x20343c1874d0e96 0x199c43c418b886e))) (q (q (w 0x268c2f98864886f 0x68c4f646c58d26 0xbfc10b88ac8db3 0x1e841a2833f02fa) (w 0xae44358299038e 0x20942f485f310e6 0x279c34989a30602 0x1f843b982c10d2e)) (q (w 0x62c0008667086e 0x150420e84528db7 0x2f457a46e58a76 0xea420d84528dd3) (w 0x14ec29f867507f2 0x1fea3b5c17f057a 0x68c23a876b1556 0x139413286670902)))) (q (q (q (w 0x1e3e20c84528ee7 0x62c00087730db5 0x1b6c33388108db7 0x165443b418b8316) (w 0x62c59086968db7 0xb1c2c986948ee7 0x1b2424b8b12915b 0x1a445bc897d11b2)) (q (w 0x1b3413282e516b6 0xb1c5ab8694892f 0x171c2dc8199092e 0x9fc5ba86cd0b6a) (w 0x274433e8b5f16b6 0x125e17282650562 0x1b6c24b82c10f51 0xa9454e87f88b8f))) (q (q (w 0x125c27285c7055e 0x2c6c3fc45c78db6 0x99446cc4830f53 0x1b6c2e3849705ca) (w 0x125e0c580010ee6 0xd0411e821b04c1 0xabc3fb817f068a 0x208415c82990f1a)) (q (w 0x171e34b83010606 0x171a36dc5c10c81 0x1dac23a45c796a6 0x13943c682af0fee) (w 0x123c5ac87f68ed7 0x171e5a985c70ed6 0x1dae04980910db5 0x62c00085c7092d))))) (q (q (q (q (w 0x125c5a9880c892f 0x5d4072418b8316 0x34636b86e701a2 0x5d60df825703a9) (w 0x1fea0dfc4f512a5 0x126a2e3c8251696 0x97c1a1477388ae 0x15242a1817492a7)) (q (w 0x9c433286eb0df2 0xa0c01780b7023a 0xac413281a311be 0xc14181863505c2) (w 0x15020bac2b115be 0xac45714271889a 0x3ec22780368dd7 0xbfc0a0813d0a82))) (q (q (w 0x5fc15b83450436 0x1be61578a96806f 0x237e4118b4b0ff2 0x11342a0817f0f51) (w 0x237c16f88ef09b6 0x5d43b787dd10fa 0xc040c582650002 0x5d446f47a98606)) (q (w 0x5d6181830104ca 0x236246fc4ef0d25 0x5d416f82650dd6 0x5d60c580010f52) (w 0x19d42c1894b108d 0x5b424080bd0572 0xae418085c70682 0x171e3338303104a)))) (q (q (q (w 0x1eb434582af16e1 0x120415c86750b06 0x199c41285c705be 0x62c132800102ea) (w 0x5fc3fc41758606 0x2b7c15182b10682 0xb94180800116b2 0x18242ba45c782ea)) (q (w 0x1ea658e87f88dd7 0x249246cc2651635 0x5fc07d4a7989de 0xde01b87a8953b) (w 0x208c01b8b5902e9 0xc0c180820f163a 0x5d433b85c705ca 0xde0c580010582))) (q (q (w 0x171e00880130071 0xdc5ac84830f51 0xde0ba82e50002 0x5d605882690501) (w 0x1ea614782350521 0x104c555c1551111 0x2b8e0af80e09593 0x246a589c2e50501)) (q (w 0xe642ad4b21846a 0x17cc2a185c10c72 0x2cce4538ac88733 0x156c209834906fd) (w 0x17045bc86b70e1e 0x1a5459081550a86 0x1a4c2098399006a 0xd459943998be6)))))) (q (q (q (q (q (w 0x17cc1cc85649643 0x99c33243998a86 0xbac38d4b338a92 0x226e0ce889a8e37) (w 0x12c40a083f300cd 0x3c39e4b3b8956 0xb5239ec7cd0022 0x198413f4b41864a)) (q (w 0x8bc0c481e29697 0xb5c10b82dc845f 0x2d6e2c183bc96af 0x3ca5afc1a51335) (w 0xa4013817701ae 0x2dc62e0801a82ef 0x2de61b683671139 0x1a825bdc3170d45))) (q (q (w 0x2d241de4b7d8c36 0xb4013805f0772 0x2dfe2e885aa9693 0x1d8a5c0c48f1539) (w 0x152444e4b838b02 0x11aa5c3c547170b 0x9c58f4b898cbe 0xc7c0444b1f8052)) (q (w 0x2e2e35085110a1e 0x15f438c89b10e2d 0x2e36006800b0012 0x2e3e22d84591135) (w 0x2e462a385491145 0x7457f8b8711a9 0x2e4e0d187430e76 0x266a5cac1a30ab9)))) (q (q (q (w 0x5c42924b978346 0x15642374b99842a 0x154c2334b9b8506 0x182446745538cca) (w 0x2e7e2328282973b 0x19925d0caa70346 0xc844d2445f88be 0x2e960fb85ac9747)) (q (w 0x2e9e1848a430d29 0x2225d4c2e50cf9 0x12343c74bab8c4e 0x1e3e0bf853b0a7a) (w 0x1a4a5d6c5070e0d 0x3d25d7c5f909d6 0xa4013817f091a 0x2ec622b846881eb))) (q (q (w 0x2425984d30e0e 0x25825d9c00d0016 0xc1c51f4bb58566 0x9061208260860f) (w 0x2425884570e0d 0x9ac46e800d0016 0x16c18b87551106 0x109421587510e8a)) (q (w 0x2c3b380090e32 0x17c02e8625001a 0x10ac35180890c42 0xbd416a405d8112) (w 0x2eb23a2c31700bf 0x34005800908ae 0x237438c48838d46 0x98c00680090016))))) (q (q (q (q (w 0x189c31187671106 0x1763a8805d063e 0x1a32441c0bd1625 0x140c3514a3f85be) (w 0x2e8c02e4bad8642 0x19925dbc69f00bb 0x1745c54bb98a8a 0xd2c1e1405d976e)) (q (w 0x1d54588875e9717 0x1d245c0876e976f 0x9c15182a70552 0x9c54e4bbb8052) (w 0x1b340a740298052 0x1a544f38905165a 0x9ac3a1873b13a2 0x1ddc5dd82e50606))) (q (q (w 0x1d5402e8751176e 0x1b3615e8028829f 0x53c54ec6670eb5 0x53e004800b001a) (w 0x324444827b1699 0xa340c181531486 0x279c34a8905051e 0x1d0c39d801d0506)) (q (w 0x2f4156830304d6 0x2c00487370eee 0x241404e4b2d801a 0x1cec00e83070d2a) (w 0x158204ec3030e86 0x2c1c1b5894107da 0x199407a85470eae 0xa3408e80c7035e)))) (q (q (q (w 0x740d18283051e 0xc0c13587430e76 0x1cdc154809d0ebe 0x3459687490eee) (w 0x53c3a680090016 0x2763a8805d0eaa 0x1bfa07ac5570cc9 0xfa40a7c2ef0d6a)) (q (w 0x744b9846b025e 0xb5a596c0bd0e86 0x1a5c24d830101fa 0x12cc4b940fd89ce) (w 0x34005870708ae 0x11fc1de4b4d8012 0x2ede0168027089e 0x2eee18580cb051d))) (q (q (w 0x1d222e4c2eb0b91 0x19e45d04bbd8906 0xaa40d1826304fe 0xa0c08e8552977f) (w 0x2efc15482630cf6 0xfa433d4bbf8346 0x2f0e2e58aa71783 0xc2c14781530d2d)) (q (w 0x15242a388a4978b 0x1b1c1f5855f114b 0x7410882ef0e02 0x1c0609587430e76) (w 0x9fc38088a51729 0x98c39d801d0506 0x10a380c1a30552 0x2a9c1b586b9017a))))))) (q (q (q (q (q (q (w 0xbbc104821103ba 0x98c141827f0256 0x1c0437e81a30552 0x1b2a380c2c1177e) (w 0xb7c4f148a58bfe 0x24380871693c7 0x2743a8800d0016 0x1d9c2dd8a60813b)) (q (w 0x1c06006800b0012 0x235a3b3c1c90af5 0x1d345dfc0bd0346 0x2f262408674978f) (w 0x2e0a5e3cbc70ea1 0x2c6400d8b490732 0x2c00484910d9a 0x2c52366c2bd001a))) (q (q (w 0x15242a380bf016e 0x68c46a89af154e 0x1d0c39d801d054a 0x1d5c3a6836b04c6) (w 0x1d445e387490d9a 0x2743b7805d0eee 0x2404e876f153a 0x14ea02ec00d0016)) (q (w 0x13ca04ec0e502da 0x1aca366c697120a 0x7dc2d947518a8e 0x2c5612185ac953b) (w 0x15925a4c6251755 0x7dc16e4b838826 0x115c25d84689757 0x2f2e4858706978f)))) (q (q (q (w 0x256a5e6c4bb0cfd 0x19925c4c36b1712 0x19925e7c26f08b6 0x5fc19e4bd184d2) (w 0x92c0e54bd3856e 0x2f5e12481ca97ab 0x2f6606d84831215 0xadc5edc0db1231)) (q (w 0x51c0a4869697bb 0x12a421585aa97bf 0xa6246802897c3 0x1d225f1c2b10e99) (w 0x1a8a5f2c2af01b6 0x18342d54be78a1e 0x2f9438b4be987aa 0x34151805d0536))) (q (q (w 0x1c1a5f2c00b0012 0x12ec399875f1202 0x27444c484b30986 0x224333875b05ca) (w 0xc6418d8755022e 0x1dbc02e805b0622 0x2c004800d17c6 0x10ac044476f97ca)) (q (w 0x2c5a48bd49203 0x43aa49898d42 0x194a5a4c05d0622 0x2fc5c94bd5888e) (w 0x235432f846b016e 0x2a9c1b585c50346 0x99c4514be386d6 0xd842a3855e97cb))))) (q (q (q (q (w 0x245f1801a97d7 0x195a5f1c00d0016 0x7545f6c42f04a2 0x15d41bc81ad073a) (w 0x1d8c39986090b2e 0x157c47185b50a8a 0x340058009154e 0x17f434a439d8346)) (q (w 0x1dbc1b5839c8ec7 0xe763a6875717c6 0x68c4d7866111a9 0x2dc2e28b928e9b) (w 0x1d34553801b017e 0x340058009171a 0x24006871706d6 0xe743ab876f0016))) (q (q (w 0x2e3625d8466873b 0x1c0447f870708ae 0x1c06006800b0012 0x11ac3af80bd1779) (w 0x2d225c9c45709ce 0x2e4c38384ab09a6 0x1a5c27287010eb6 0xc7408b80890eee)) (q (w 0xc0418883190636 0x2c004805d00b6 0x16e3ab836b001a 0x235406881a5114d) (w 0x197c22d8bdf0252 0x11bc23580e507da 0x1d0c00e80bd1712 0xdac3b7805d0512)))) (q (q (q (w 0x1c061258b1481a3 0x14540688a470eed 0x31c06d87270926 0xe7402e805b0536) (w 0x1d5c006800b0012 0xe7618e8a4680b7 0xa6c14c80df1311 0x262602e8707863a)) (q (w 0x131432f8b8f11a9 0x2e24237846b07da 0x1d0c39d801d017a 0x115c5e5473b86d6) (w 0x2f4068846b018e 0xdac006800b0012 0x26243bb873b0ebe 0x17402d8b1f0e4e))) (q (q (w 0x1d5c006800b0012 0x34608b84aa80b7 0x1cee02e8b491571 0xa64350824b1201) (w 0x1d5e02e831d128e 0x5dc3ab80290e75 0xd12014c05b00ba 0xed4044852f047a)) (q (w 0xa6c14c847309f6 0x268402e802d004e 0x134c5a6402789ca 0xc6404484430a6e) (w 0x2ecc04e402d80ba 0xb414d80c7017a 0x16c3b7805d004e 0x34004800b0e4e)))))) (q (q (q (q (q (w 0xd02013c05b08fe 0xbd40af80271442 0x17418889190322 0x9e4c487770052) (w 0x9c3aa893f0e2d 0x243ad80290e4e 0x1d7a013c00d0016 0x1dbc3c64029976e)) (q (w 0x8ac34a402d804e 0x1b1c37d8257045a 0x2f0c38d8a4503aa 0x763a1801d0346) (w 0xc4414c81ad0052 0x2c004802d0e26 0x16c3b7805d001a 0x72a014c635004e))) (q (q (w 0x113c32c402d8e02 0x74125823d0ebe 0xc4414c81ad0396 0x1e345ca87130b6a) (w 0xa42bf87190a86 0x16c3b7805d0c6a 0x2c0048717004e 0x19845d0401d801a)) (q (w 0x17043b7892d172a 0x1c5c00e801b004e 0x76006800b0012 0x1dda013c3990035) (w 0x7602e801d0e0e 0x11f2014c0df0541 0x19e4596405b86e6 0x9942ae84690422)))) (q (q (q (w 0xa0c14386610cc6 0x2405e87170346 0x263b7800d0016 0x1d22005c61f1749) (w 0x17400e8009056e 0x3605e874c8013 0x760ce82670505 0x68402ec19b1139)) (q (w 0x6d411b85668113 0x75410588a6813b 0x1720bbcabf1112 0x5da02ec8d30f0a) (w 0x150c044805d013a 0xdb41b3889a80bb 0x5de30d857a8113 0x9fa116c40b1555))) (q (q (w 0x45a380c2a904c6 0x244574707826a 0x1d0e00488968e77 0x22c2033c00900cd) (w 0x2447747498012 0x1d5e00489088eab 0x17823afc0091495 0x2450c45e18012)) (q (w 0x1dde00487948edf 0x29ba01ec0090079 0x2401d47958012 0x20600480808077) (w 0x1f201cc0090071 0x2453a407d8012 0x1fe004807e912f 0x29da44dc0091511))))) (q (q (q (q (w 0x2455d489d8012 0x22c60048b08915f 0x12e22e3c0090b8d 0x2459d44b98012) (w 0x1f044bf877c8013 0x2d2a477c2df05ea 0x9b435949018aaa 0x113c2a04909979e)) (q (w 0x3c0098780927f 0x276a4c4c7bd0022 0xc843514a198c4e 0x5340918a949497) (w 0x2262091c49f0932 0x2bcc28e814d0472 0xdb41b587730d2e 0x127e2738a2908ce))) (q (q (w 0x2266200814100cd 0x29be13c85550cc9 0x178253ac22b16d1 0x22ae2d282211156) (w 0xa6a53bc1f90b61 0x166a544c29d17ae 0x19841414a958b6e 0x99c59c4aab8abe)) (q (w 0x2c2651981c89577 0x98c13289cb0f79 0x2c5627e8b769397 0x25de04c809712ed) (w 0x2642da85bb13b9 0x45425749dd8136 0x2cb625d867a963f 0x63a59ccb6f0429)))) (q (q (q (w 0x1b241338b3b83ce 0x1d04361897d0d66 0x157a5a4c77b0116 0x19ea537c55b14de) (w 0x16ec2ae4b4d8b96 0x2dbe08a82da96d3 0x147a5bbc12f0501 0x2f44984b8f82de)) (q (w 0x27aa498c2b312c2 0x13d429c496189a6 0x24c229cc09b012e 0x11fc3da87c506d6) (w 0x258434682df0906 0x16342b94961841e 0x25864b089ba93d7 0x2e225c9c04501d5))) (q (q (w 0x11fc3da87c5017a 0x25842da820f0906 0x2e861eb84a892c3 0x102e20584170c71) (w 0x1524265820d130d 0x19f433d85610a8e 0x2e961b5895b1712 0x151c2a4898708d5)) (q (w 0x170459649878cbe 0x14e43ec87c91767 0x1dc03d847f127e 0x1f8402c809700f2) (w 0x2b6432c453992c2 0x16d42e087d90a7a 0x25c29c87c5174a 0x25843f0809b0132)))))))) (q (q (q (q (q (q (q (w 0x1ed458a87e500b2 0x258605e82868a73 0x2c562fd83090d29 0x26c04c86111399) (w 0x3e405380c2939b 0x25c04a805701f6 0x3ee266867e80af 0x83e29c8483041d)) (q (w 0x25f229cc35b06e5 0x12dc4b34bb78b8a 0x1f642be89f4977b 0x6ac0ca49f58b82) (w 0x16d42c189749797 0x17cc3ec86590cb6 0x150c04d80990bd2 0x25c4ff834492eb))) (q (q (w 0x98c54b4bd78132 0xaf43de87b90f6a 0x25d45eb82a30572 0x28e651c846692eb) (w 0x199c3f089f512dd 0x83c3e689750fa2 0x27d62a1855a92eb 0x272c1318ad70f79)) (q (w 0x246400087c097af 0x83c34782b701b6 0x1ea4487888897c7 0x1b5c37380cf02e6) (w 0x2dc08e866504f6 0x1ee40d18283017e 0x2f8c3de82a91482 0x1f343bd808b0e82)))) (q (q (q (w 0x38c4ba87dd041e 0x8d450f40cf97ae 0x27020b9c6050d2a 0x1ed415986d78cc6) (w 0x68c4ba87dd019e 0x13b429146e78f72 0x180c565821502de 0x1c841a48beb0aca)) (q (w 0x25f402a82691146 0x1c6c1cc8b330cca 0x1dec0458741148a 0x33c3da820f0f9a) (w 0x68c47183eb0a86 0x1b9e37387b909c2 0x1643d4c2f50d19 0x13842da86e70fc2))) (q (q (w 0x1a3c00087c10f72 0x272c1a146e7841e 0x1f0417a8099012e 0x2704107868f0002) (w 0x68c06787b50566 0x25e4ba87dd0f72 0xa0c33280b10ea1 0x1b0c59981a30ef6)) (q (w 0x1c6c52287b91786 0x1ed415980970fc2 0x1f7410787cd019e 0x1d463a0808b12ea) (w 0x2fac3ec89330f89 0x9a45ca86b30b82 0x2ccc36187510cc2 0x1f84522871b1786))))) (q (q (q (q (w 0x1dec0458741012e 0x1ee40d1820f0f9a 0x68c36b86e70fa2 0x33c3da82b30f72) (w 0x24f204bc9750fba 0x186c35840cf8c22 0x33c3ec89ed0faa 0x1f7236bc0970fca)) (q (w 0x16dc31d46e79386 0x186c3dc87d503a2 0x1b5c1c5857b0bd2 0x1f940d680cf0fb2) (w 0xad43dc40cf812e 0x25c4bb87e483a3 0x1f844eb855c8daf 0xb7c17a8b4b11f6))) (q (q (w 0x74459b87c10dae 0x25c3f2831d0346 0x27843ee41d18f72 0x74604b87e503a2) (w 0x10ec36bc5b70c71 0x186c3ec87d50ea3 0x83c3e685e90c22 0x25c3f280cf0f8a)) (q (w 0x23ec500857a91f7 0x1f343ec843b035a 0x243e06787c5041e 0x80404f82cb061d) (w 0x2a04073828f0412 0x1c140d080c904de 0x222403a88a70d5e 0x22c3a0816f02e2)))) (q (q (q (w 0x1f3401f80970ef6 0x3244454201841e 0x1dec04587410196 0x32410080e88193) (w 0xe7c218843506c2 0x6bc0d9803f0742 0x243c2be87b90fba 0x23ec2bd857506f2)) (q (w 0x1f3406787c5035a 0x7443de82a7041e 0xdac57489868193 0xfc0ec81a112b6) (w 0x19642da87b9056a 0x1f34064809b0132 0x27343ee8611041e 0x2e92065c0970fca))) (q (q (w 0x1f8406587d90b82 0x16d4477868c819f 0x1f9402c8965035f 0x2a3c3e041d1812e) (w 0xc0418e83170f7a 0x74431c85e90d42 0x25c3f280cf12ca 0x32c3ec843b0192)) (q (w 0x1f02067c20f0f9a 0x1ef41538317166e 0x1ee404b87e513c2 0x1f52067c0cf0fba) (w 0x25c3f28b7d0db2 0x32c3ec80cf0f72 0x18442bf86568197 0x1b642ae87d90b6a)))))) (q (q (q (q (q (w 0x25c3f2809b0132 0x32c3e281a30a8a 0x2d22067c7d50f72 0x9a41298469098a) (w 0x824330866304ca 0xa1c4e081d506ce 0x1f640d18aff1556 0xacc489857f0f72)) (q (w 0x1f3406587c50192 0x186c2c780bd041e 0x1b9c04b87e5019e 0x2e4a064c0cb0f8a) (w 0x2c0c1b186bb02de 0x1d0427088d3034a 0x2f400e877b0116 0x3243e8820f0f9a))) (q (q (w 0x33e02c81ae8197 0x1f240b884b51601 0x1a7c022850701d6 0x234c0d28b030d76) (w 0x1ec1cb80cf09c2 0x22c03c80770e82 0x7404b87e50ef6 0x1f3406487d1017a)) (q (w 0x17144c74045841e 0x256c1b58a070b86 0x2f400e80450f8a 0x150c3bd808b0e82) (w 0x83c3e680c90fa2 0x24c42ac8286808b 0x1de02c8a3f017a 0x18ec21982290195)))) (q (q (q (w 0x287c2a1895b0c72 0x3243e8820f0f9a 0x1e42da807680f3 0x1f944b280450bd2) (w 0x25da022c9bb012e 0x1f3203bc7c105be 0x1143f0820f0466 0x1e627087b8808b)) (q (w 0x1f944ee820f12e1 0x1f8402287d9012e 0x1ee40d18960808b 0x1e42da868d05be) (w 0x1f4433387dd0566 0x11602c80450192 0x138203dc3170d41 0x27743ec40c98b82))) (q (q (w 0x32e04b87e50b82 0x1f542a2897f11a9 0x33e04b87e51356 0xed41af86ad0f71) (w 0x1e204ac09b012a 0x15942f486590b6a 0x264355809506f2 0x26ac3ea85450136)) (q (w 0x33c3e280970fca 0x1ee42da8b9680f3 0x1e43e886110cb2 0x26c04c89ab0faa) (w 0x30a03cc0970fca 0xadc4b14095802a 0x1143da80970fca 0xb841b38b848133))))) (q (q (q (q (w 0x16d43e085610aba 0x2dc05f868d12ee 0x98c380828305be 0x68c57f80990f7a) (w 0x1e43ec89650f72 0x1dec045874100b2 0x1663ee80970fca 0x1f943c680770cf9)) (q (w 0x1f843dc80cb012e 0x16404b87e512ca 0x7e42d640598fba 0x1ed4244805880ef) (w 0xaf402b4079808a 0x16403c80450f6a 0x15e2758924808b 0x139c02cc4b70a39))) (q (q (w 0x22e4ff829880f3 0x244204bc011115d 0x443bb4099808a 0x26e022800f0026) (w 0x4c38c40cb9286 0x33e0228011001e 0x14e20b7c0ab15c5 0x90c16141af8842)) (q (w 0x636103818c83a3 0x8b20ecc0351591 0x152c4cb42018126 0x83e2158a72840f) (w 0x2b1a116c5451529 0x99444142538ec2 0xb0e0198abe84df 0x222187c68f0001)))) (q (q (q (w 0x1a3c24b40898046 0xd8e330890886c3 0xed631480870c55 0x298a21ac5bf16bd) (w 0x1a3c0c544978b1e 0xec01c82a08317 0x2a34008800f1312 0x25a29cc0450a22)) (q (w 0x37c23b4097808a 0x18ae12580968c53 0x11d4355c165118d 0x120427e84770d3e) (w 0xdd2373ca47008a 0xee61dc83bb07ee 0x44009800f0eb5 0x1b644084741808a))) (q (q (w 0x1ed60bf853e8ef7 0x143c3dcc38708e9 0x1f06126862c8f7b 0x199c43c877b10e5) (w 0x1f1615e83408ef7 0x18843e6c3210e81 0x1f46351869f049a 0x1d023eac6230d41)) (q (w 0x199c3518be70a22 0x1886310869e8fb3 0x1f343ec47dd8a1e 0x188c4ed47e18cce) (w 0x1f863ee87e10fcb 0x18aa3eac32b0fa9 0x1f843bd488382ce 0xc7c28787408ef7))))))) (q (q (q (q (q (q (w 0x185c3e647e182d2 0x199c3f0869f049a 0x1a8430c87d88f9b 0x17823bdc77b0f9a) (w 0x138a2f0c04503ee 0x12c4254813707fa 0xfbc22a47cd92ae 0xfe427144558832)) (q (w 0x115425884a9026e 0x11640ce889e88ab 0x130c25d884a8fb3 0x11400785c68fc3) (w 0x1a8c355869e913f 0x2ac08b46ab808a 0x23be03084e2915f 0x12c42548137022d))) (q (q (w 0x24260d1880091f7 0x20cc40080c9105d 0x24461f983da921f 0x2d6c1dd83570729) (w 0x2c6429b82bd008e 0x1142c1844f0916 0x24de15e89369267 0x126411c841112b1)) (q (w 0x1fa49ec6970d26 0x43c08a80671156 0x22ae02283d7079e 0x23224a1c4c312cd) (w 0x120423a48c9877e 0x258e24281ae92c3 0x14bc0be875f0cb1 0x5a414d4965808a)))) (q (q (q (w 0x197c4d4497182ce 0x25de217863892eb 0x147236ec4190db9 0x261e32d897f885e) (w 0x1a324c4c1650159 0x97c226876f0eaa 0x263e02286550ca6 0xd1a4cbc54512b5)) (q (w 0x14ac1a149ab84be 0x25f24e1c6a31377 0x58425549cb8d92 0x275e0f885ac939b) (w 0x27324edc30111f1 0x57c45749cd82d2 0x115c2f9849e915f 0x1aa224fca29096a))) (q (q (w 0x37415049dd8c4e 0x641e981fc93c3 0x10841ad83d89403 0x29ce12281fa94c7) (w 0x4400780130e25 0x5a45274a95808a 0x2afe09b88ae949f 0x109425888eb0952)) (q (w 0x1140098b2891d7 0x1143a185ac958f 0x14fc1fc84529593 0x18ac1504acb8a76) (w 0x4c4974ae38d42 0x15145b4492f808a 0x234c108827e95d3 0x43c0334b01834a))))) (q (q (q (q (w 0x11416a82d703e2 0x116422d888c9607 0x1cee022873a911b 0x19a3a1c0450e85) (w 0x1144634067808a 0x11e0228046918f 0x1d523a4c0450e91 0x1144a84755808a)) (q (w 0x1d5e022875692a3 0x1dba3afc0450ebd 0x114546476f808a 0x4e0228012951b) (w 0x42007c045001d 0x11444b4011808a 0x226e022889a912f 0x22c244ec0451139))) (q (q (w 0x1140e948b1808a 0x171e02285c683a7 0x2225cc0450971 0x11444c4009808a) (w 0x22660f682d4808b 0x2ca634a890512b1 0x2d2617982f100cd 0x237a0fac1f50021)) (q (w 0xbdc52448df8bf2 0x43c1e7806696bf 0x2ac25b4c4ab0952 0xadc48c4ab188ae) (w 0x229630088a4970b 0x3e25c9c23d04c1 0x189c44f4ba58f5a 0xad44f94bd78c4a)))) (q (q (q (w 0xad401f80e693e7 0x71c458847c81cf 0x443128a5e97c7 0x3c01e4beb838a) (w 0x1a925f7c3910726 0x15c423e4bf18c22 0x187c30e889e97e7 0x2fde0088bee97eb)) (q (w 0x1cd25fcc89f0539 0x19625fdc00f0026 0x1d543464bfd847e 0x300618882d697ff) (w 0xe4c18d831917ed 0x37c18d82a097ef 0x301631585769807 0xe2014c32d0051))) (q (q (w 0xa844f08bd715ca 0xe4401e40298052 0x2f5e30c86a093c3 0x301e06d82b7053d) (w 0x1cca604c113019d 0x2fac563801b0db2 0x189c308861b151a 0x25e44a3850f0a22)) (q (w 0x3c1958ae2951b 0x143c2888a8d01ba 0x11cc53d4a8d928e 0xa60e382a10052) (w 0x2fae288850f012d 0x40a605c2490391 0x90c2d9410381fe 0x303e35d8040981b)))))) (q (q (q (q (q (w 0x2512608c2730cc9 0xadc0c04945889e 0xc44089833f0686 0xbec26c84d30322) (w 0x1f642334c138e92 0x1f6646a8af908de 0x157260ac3190689 0x445fd4c178b82)) (q (w 0x306627f84fb17f7 0x306e031806505fd 0x30760b2815f05b9 0x19c60fc3cf112d) (w 0x308e1fe835c9843 0x22d2612c2f900cd 0x26144394c2784c6 0x15142af4c2990f2))) (q (q (w 0x30b628284a89857 0x1b145324c2f92ae 0x21bc5cb880c9863 0x30d61d784749867) (w 0x30de43589b11021 0x30e64098a6b1729 0x2202356c6ad1025 0x2c8c4384c399872)) (q (w 0x30ee4af855e9647 0x30ea532ca651101 0x276c5324c3b832e 0x29960d1880a93b7) (w 0x159a61ec55f092e 0x9944934c3f8a96 0x31060008836924f 0x20bc621c3991065)))) (q (q (q (w 0x311662080011072 0x12b60b481610959 0x311e12682450b59 0x21d2624c3130021) (w 0x16dc43c4c4b9856 0x652626c90310e6 0x141c2544c4f83e6 0x31466238c2f129a)) (q (w 0x1394625c6971895 0x21d44c2887a98a7 0xc041af8c5298ab 0x30bc4a688fb18a2) (w 0x9140ca8197002a 0x4462380830492 0x3122628cc2f139a 0x27366288c2f139a))) (q (q (w 0x30be1d283570091 0xeb61d683f706ed 0x1241bb80170f31 0x21b45358a0e87ef) (w 0x19f2628c8491102 0x22cc43c4c539206 0xeb432c48b390e6 0x21ea62bc23f049a)) (q (w 0x15ec34b84e51862 0xc041af84e51852 0xc7c124824d185e 0x30c64ab84a918ae) (w 0x161a62bc69718a9 0x30c432c86670af6 0x30bc1268249047e 0x15145044c2f875a))))) (q (q (q (q (w 0x21d4424888110f6 0x3c3cc83749863 0x255c25747998026 0x3164616879898b3) (w 0x315a616c957095a 0x30bc6164c578602 0x19bc01c8a88985b 0x1e52544c4af022a)) (q (w 0x4a62cc049075e 0x45462c8c5b8a0a 0x30bc25689cd095e 0x30b661689570952) (w 0x30be43985fd10d5 0x20045cbc5bb172d 0x31660008831106e 0x312a62ecb131065))) (q (q (w 0xaa44134197832e 0x25341ac80809897 0x1b5636a874698bf 0x20d443f8361101d) (w 0x318e317809a98c3 0x11f423a848902dd 0x21b450b886298cb 0x21d4440884910f6)) (q (w 0x22e462f84a8942f 0x319e47c873498bf 0x12ba634c24d0b55 0x12a23ccc9570f32) (w 0x12b46348799041e 0x994140420f92ae 0x83a635c8390f33 0x1fa107cc2d139a)))) (q (w 0x18c2636c24d110e 0x319a637c5830b02 0x16ac34e842b0026 0x12b458f84a918da) (w 0x30b44e6830112ae 0x20f841e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047486523),(3,17613853160288775911932482322849480708),(4,999919526484476058),(5,1062978720179380399),(6,40135932846105),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,3758383124),(19,72542707243241762295095399),(20,77077802691065817855353007),(21,1400997),(22,1062978720112107682),(23,3758432263),(27,9372062951975256809513),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,145138219417609),(33,145140366901257),(34,130306960498860),(35,1245321),(36,13423386818),(42,15089778950057228369924),(43,69825901371471),(44,563003286044237904),(45,8486502186286791016598),(46,1148594558451811162241908863297452767048679428),(47,139100973129898),(51,13691617436),(58,14942214005766452543494),(59,1071986469458370723),(60,572025878663094352),(61,17114710203),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,2545817330752501710854),(69,828762947891224686),(74,10940022933),(75,113261375971486),(76,113262516822174),(77,1071983718733037726),(78,3800470662737129971748),(84,1269909),(90,1967586864104610942631370666590212),(97,10470203538),(98,10470228117),(100,68727060881449),(101,8781695141206379839646),(103,1035941175671111782),(104,67103500542394934978904210),(112,819742003801809042),(115,4464440851152175808532),(122,45084607660069),(125,8389099549),(126,56826413176181623748255826),(129,15121510078609214046209153087049875460),(142,5570330645),(145,127961291594075644193300841144209903845382),(153,1058450378654703791),(165,1270064574820999191),(167,307032101584110996091390001156),(172,103365905473687),(174,1004407183126167711),(177,120960977551519),(181,68010268694084402667577494),(183,100065961246871),(185,8523669551),(186,32989107134483),(187,1148547113099509926),(192,1008894837821505688),(197,16107167803),(198,1342132618984276011),(200,139100771770522),(203,9371999922473274998846),(211,1351842),(212,188181697009966716149051817988),(213,1409189),(215,126457461932231),(223,1139534415481471162),(228,100067236438178),(229,126455515504802),(230,126456052375714),(231,126456052433063),(232,102266125508775),(233,136903895998617),(236,14462675234789779685392),(247,1071986469458256035),(250,1058459173606678686),(256,14462675240287337824262),(259,69826169856070),(263,8707912662465063198911),(266,12396716465226540220488),(278,62129789821002),(279,1342104577746755623),(281,8389533793),(283,499930348118155300),(288,131957435801772),(297,569483248557709473859642834972),(298,1369121227842879528),(299,1369155862660497452),(304,131953275027628),(311,68723436617753),(312,8892344074404938490016),(317,1769969080590188548),(318,982955523689030385706866073624),(329,62128984006692),(353,2089281327771039405301756061679620),(387,69825498406943),(391,15033425979),(423,45084607799346),(432,131949918642217),(433,14647012062340782800900),(440,13624737989),(441,1035941177416278210),(442,13691822274),(443,13691846853),(447,1468216364308684866),(458,14832672962),(460,69827377897575),(462,17114603703),(467,122059818082454),(470,15638077637),(474,1144046262788374758),(476,8560262138234951712904),(507,900828239852978331),(515,128657827389637),(517,62129655504975),(518,8523489359),(538,876589),(539,136905304801392),(540,508967237542584389),(542,14315105791298295660616),(543,12282224793),(552,1008921229322191048),(553,1080978823360118984),(554,9298240000220385206481),(558,53882177077267),(559,53882311450674),(561,45633491058724),(587,126452226678852),(591,4685936918816266256390),(604,1013432523383169186),(624,7248601129),(633,237713202851774099552966148102),(651,127007083389081),(656,57430913200153467630092368),(659,131404995027042),(668,9408843893571224715318),(681,59929558401074),(714,68727597391913),(715,1085496718383702214),(716,90069069184355891866329122),(739,927837191354376338),(740,8389533741),(751,138554573168874),(752,1071985916682657967),(784,140203504943311),(788,122060287697055),(789,131405465313438),(836,68725987065885),(837,32989107339305),(844,572017632325787710),(851,140203907596463),(853,140202632339607),(854,139646433247300),(855,14499438098204019703812),(856,130857387499686),(857,14647012050793696116740),(858,14794631044877875544068),(859,15089787958356128956422),(862,3252489),(863,8892393607401084805214),(864,1013414382380908701),(865,14610163604140780027908),(866,1053968765165641822),(867,14942204997467551956996),(868,3186987),(869,14351918195407746891782),(870,314465787518850522659967598598),(871,14610172612439680614406),(872,3219755),(873,3219787),(874,10201006085),(875,62129789821008),(876,7584178217),(877,68727060693040),(878,123159329726664),(879,3219739),(882,72543851202621598749753504),(883,17114800353),(884,5503524889),(885,1085496718383702182),(886,3252519),(887,32439351484457),(888,3318091),(892,3355779097),(896,66524480462884),(897,193137688850243785514731831302),(899,851282594758877330),(900,3187015),(902,3252551),(904,3187019),(905,873800593164091450),(907,106663500726312),(908,1035934577795940454),(909,1024045),(914,855785096552505507),(915,873787398353469464),(918,2515296122368746694291070814126084),(919,900826588974825544),(921,1053948976305422442),(922,1144020968852832382),(923,1116999371088609400),(924,8389533756),(925,1139541013624758459),(926,8265069193209423577184),(928,1135020367473262716),(929,139104127639708),(930,140204712616106),(932,139103053766828),(934,40135932846100),(935,12214804485),(936,508967238213836873),(938,16980213949),(939,139104396091548),(941,1135013769598091388),(943,132507057873052),(945,69826169856062),(947,8781690619463535542434),(949,8389533713),(951,139103322218668),(953,51683221266458),(955,1071983717927633042),(957,17114800252),(958,32989308715044),(960,873798394140835894),(962,59380540481577),(964,130857655943341),(966,68723436617769),(967,72543851211630997027774617),(968,9298240007917838893258),(969,66524413272105),(970,118760276246674),(971,1144037459111157819),(972,32989308715028),(974,1071986469458288813),(976,1080994768224657582),(978,104465954168979),(980,139104060407995),(982,1638537),(984,8634112177563251892320),(986,1013431976446263449),(988,122060287893705),(990,140202229752009),(992,8855513644349823500479),(994,1121500773437669529),(996,981897980142665818),(998,1135030266299637957),(1000,1148556459216978044),(1002,140203504623791),(1004,1987903945097376315099092969635844),(1006,17114685647),(1008,123159933067357),(1010,17114685615),(1089,1076482920313839767),(1090,118760544854169),(1091,1071986469458452675),(1092,14462598659850004201478),(1093,1582191371073917402547305542893572),(1094,255040736181485135105280311300),(1095,986402131136774339),(1096,986402131338100931),(1097,127008492945609),(1098,69826370822199),(1099,1085498367852232860),(1100,855787295844180131),(1101,1071985916682657955),(1102,8892402629444485013660),(1103,113261375897751),(1104,1062978719374139562),(1105,14351864145614343290884),(1106,117572721930475793989894150),(1107,14499483139698522718212),(1108,1582216129875072045039775274549252),(1109,586854611093760847591421329563),(1110,38387416644891793995292722),(1111,102265051635863),(1112,8523292078996651827358),(1113,9298240005711365685316),(1114,3800308533151081578537),(1115,103366643671194),(1116,999920078253678739),(1117,123155503644693),(1118,140203907596495),(1119,7010609527555657932954),(1120,1067474072664383642),(1121,9371954918371161129135),(1122,60480320782378),(1123,131404995747998),(1124,111608819728491),(1125,62129789820970),(1126,1071985917487964323),(1127,132507124949193),(1128,6577414194),(1129,7248601124),(1130,6577266724),(1131,30239321522196),(1132,32989308592153),(1133,5302198277),(1134,58830784970802),(1135,69826572410959),(1136,140203907703006),(1137,6912770084),(1138,843781),(1139,495452590436900937),(1140,68725987041340),(1141,77077839544019370745839802),(1142,69826572509246),(1143,1135030266232406189),(1144,1058467972921188506),(1145,120409812099222),(1146,128651249950725),(1147,69825498669118),(1148,14966317118),(1149,8191340768108593004690),(1150,508960090515644448),(1151,129207314800794),(1152,59930027982904),(1153,131957099831405),(1154,8523472958),(1155,1040453574210429078),(1156,12482723877),(1157,123709756735638),(1158,14966317166),(1159,1080990366889386042),(1160,1053963822665654466),(1161,130857454854345),(1162,140203236507855),(1163,17114652879),(1164,102816686727318),(1165,69826572509222),(1166,6912786470),(1167,7382818886),(1168,69826572509254),(1169,1884165),(1170,69825901346895),(1171,68723637968922),(1172,986392784549527699),(1173,14899396679),(1174,8389533788),(1175,9150512897751291936888),(1176,66525017374745),(1177,1121528813467713737),(1178,132506722296015),(1179,9187491977381039751304),(1180,1085497268139327663),(1181,16040058974),(1182,172882053737965714429857608114666477846534),(1183,8892344074404938457248),(1184,6174613540),(1185,8389484641),(1186,8892344075503443116185),(1187,17114579127),(1188,2693476858882863341588),(1189,328785314934104084),(1190,128656686538949),(1191,1067476271016558792),(1192,17114579143),(1193,1085471976418812064),(1194,1085495069048692899),(1195,1663173),(1196,2271904730338006148787891343589382),(1197,7248560201),(1198,68727060914268),(1199,15705358435),(1200,136904298971334),(1201,1121522765616734407),(1202,72846562340430115979526305),(1203,8389484636),(1204,96767761178685),(1205,103366643761215),(1206,14351864154961265868804),(1207,8389492833),(1208,122607896027295),(1209,6174687257),(1210,6644531273),(1211,114906549305452),(1212,17114710199),(1213,32439351353369),(1214,14315015698961427202052),(1215,114905475432540),(1216,34088619008022),(1217,30790016876566),(1218,7584178244),(1219,72846562326892370606145628),(1220,860274950338150547),(1221,876621),(1222,205521017735412419855581757444),(1223,9335137999664952705249),(1224,69826169856038),(1225,508967238280945737),(1226,122059079803039),(1227,7248633929),(1228,70730351788226115544473747),(1229,7248633892),(1230,1044962120432017571),(1231,1071983718196240547),(1232,12818833502),(1233,69826572542046),(1234,17114316959),(1235,103907607330852),(1236,6174687305),(1237,1085470876638748832),(1238,15905603620),(1239,30789681356820),(1240,6912770089),(1241,32989107265556),(1242,12684599388),(1243,123707340300424),(1244,6577340471),(1245,8302039257394988941488),(1246,508960090515800137),(1247,495452590436704297),(1248,30789681315865),(1249,9408852909016816779440),(1250,15905603652),(1251,130857655943277),(1252,69826572509278),(1253,11031495253841127014404),(1255,17114259615),(1256,8389361723),(1257,12483739699),(1258,628946084214071732560241180846),(1259,1071986469458370733),(1260,15905824860),(1261,9372081025208376877124),(1262,1148544913472209071),(1263,1121500773102256288),(1264,127006948999314),(1265,14832607357),(1266,70730351788226115544768659),(1267,69825297080375),(1268,69826169856094),(1269,9150666055327894012102),(1270,7584178212),(1271,6174761033),(1272,16040058942),(1273,4464440851153048338457),(1274,7248601156),(1275,6912884786),(1276,17114734767),(1277,140203907670238),(1278,140203907309743),(1279,12818833518),(1280,7637866384454172639403),(1281,62128917127238),(1282,119860189937733),(1283,6174613524),(1284,68727060840521),(1285,140203505017054),(1286,8523395668385687912600),(1287,7248601161),(1288,7181393970),(1289,7248633924),(1290,563012083211133008),(1291,628949711139100025439022284926),(1292,17114652847),(1293,1040435979809480854),(1294,571990141984759834),(1295,7382818854),(1296,123156108107928),(1297,68727060832347),(1298,118760746279062),(1299,1058450378654703779),(1300,69826371133531),(1301,855787295844065431),(1302,1148547113099706558),(1303,121502545199136),(1304,130857454854215),(1305,855787295844130979),(1306,1085498367650930864),(1307,68727060914236),(1308,7248511044),(1309,1071983718196240559),(1310,68723235242013),(1311,139104060407869),(1312,69825498374175),(1313,499930348655099951),(1314,8389402653),(1315,17114603710),(1316,1058450378654703789),(1317,17114579103),(1318,8892344075504718553248),(1319,122608164495519),(1320,855787295642722459),(1321,71939757236704607144108230),(1322,1062978720179642575),(1323,508967238280912973),(1324,752135226389880882),(1325,71939646596686239668559922),(1326,1085497268139319472),(1327,130857387548838),(1328,8633950013894020661316),(1329,119860459299015),(1330,15704342565),(1331,1004404981955256466),(1332,8855491097757471195195),(1333,1144042956669296749),(1334,8634085152667758051421),(1335,53881573244949),(1336,1085498367583789254),(1337,860289794953273506),(1338,69826572066863),(1339,1062978718233223331),(1340,69825901322319),(1341,1071983718196175011),(1342,131403384914083),(1343,1008928922883293336),(1344,4464440855001540362265),(1345,1053942376752324662),(1346,100065759666233),(1347,2292152470062705267505270049783812),(1348,41376947739762074455277243593672548514),(1349,8560293671679284551816),(1350,17114652855),(1351,279255616248537126),(1352,12214804537),(1353,69826572542014),(1354,927843789497942074),(1355,30789681356825),(1356,6107578445),(1357,6510231629),(1358,1071985917487964335),(1359,1416267477408586064645015188729272055726391300),(1360,151098332143503642042877495923767377002502),(1361,6577340475),(1362,1148549311249539162),(1363,7248314409),(1364,6510329873),(1365,37387153735700),(1366,172881887604689214683500412041150859362308),(1367,571989592027619350),(1368,6510305300),(1369,572015983460802601),(1370,727939572774482331711354249224),(1371,14499577742229806120964),(1372,104465954168985),(1373,30789077327892),(1374,563003286044123209),(1375,121508518387863),(1376,122060287697049),(1377,76775054691296551500177561),(1378,1085498367919390893),(1379,927837191354335272),(1380,1139541563380416668),(1381,72543851211628798138712224),(1382,10200875029),(1383,6510305353),(1384,1751945887061426180),(1385,6174760985),(1386,6510305305),(1387,12752183449),(1388,16040845439),(1389,139102851629146),(1390,572019281995718711),(1391,32989308715049),(1392,495454789460140074),(1393,9408767323580996501654),(1394,130857387450534),(1395,360328106927792153),(1396,8389484580),(1397,3959881757),(1398,136355146301539),(1399,9187523498183606435976),(1400,7248355364),(1401,69825498677327),(1402,5503524884),(1403,3758432273),(1404,753683),(1405,1769960285570908164),(1406,16118471590744972842036195098447888388),(1407,7583932457),(1408,56628607336493),(1409,8670956115124821655739),(1410,8855491120847215517792),(1411,12629004745084392912778787161330728964),(1412,7010609527556127703207),(1413,8634085102639039438944),(1414,13355565159),(1415,12212095882857438904326),(1416,8389402683),(1417,562982392772837396),(1418,69826572116015),(1419,3959717917),(1420,1121528812863561912),(1421,32988704612377),(1422,66524480495657),(1423,990912328102273171),(1424,1927017100693637863179502787624964),(1425,9150639029325103300719),(1426,1085497268139327661),(1427,855785096551399448),(1428,2576143350272859703850055873200134),(1429,283757564930498568),(1430,8389492827),(1431,68726389317673),(1432,4685972937716472815641),(1433,671779),(1434,130857723322411),(1435,32439351451673),(1436,2271830445472209030954462866440196),(1437,49515893021059882311932294552961187875),(1438,265743167696117780),(1439,53332622811168),(1440,1148521271623344298),(1441,128106796474565),(1442,67405731997307390244651154),(1443,15905357865),(1444,13691756731),(1445,54429852565540),(1446,8389361741),(1447,1765453939715137602),(1448,136905171460297),(1449,8389533755),(1450,60480052076579),(1451,104466155413658),(1452,68723436494873),(1453,75264524574546076341141640),(1454,122059281064089),(1455,1139539911093215405),(1456,960679252996409779283183140868),(1457,68725651234845),(1458,68725986779165),(1459,68727060832333),(1460,8670969634721742938284),(1461,127008694321353),(1462,5503483929),(1463,986391685037899923),(1464,8855310942778535420013),(1465,7584178249),(1466,69826572148783),(1467,418865555026714644),(1468,170849024859902946555495235588),(1469,17114579131),(1470,140203505017022),(1471,1139543212849717450),(1472,9187491959788853690504),(1473,495452590437032015),(1474,102816619372694),(1475,245135098992517561557031370756),(1476,7248355348),(1477,12175256455500821782597),(1478,68725584314436),(1479,436900847075713049),(1480,1751954682080706564),(1481,131953275011239),(1482,7248560169),(1483,8389484585),(1484,6815166954715606865514731088879641),(1485,490942940676767764),(1486,132506923622601),(1487,418872702255120420),(1488,1058467972988494019),(1489,2089119),(1490,7969894260933808824470),(1491,571987942693027887),(1492,8389492795),(1493,1058450378587496602),(1494,17114603679),(1495,69826572460111),(1496,6174760980),(1497,8389533787),(1498,66524480421913),(1499,117269973957713831009583108),(1500,7181320242),(1501,4685725226541284319257),(1502,68726658179163),(1503,3691323417),(1504,68726725124165),(1505,8389238825),(1506,571987942693027871),(1507,8389353492),(1508,136904768757944),(1509,94569409855651),(1510,8389353532),(1511,6577119251),(1512,6577340435),(1513,8301890620464873996441),(1514,8892402629997261234383),(1515,140203907334319),(1516,123709756465305),(1517,102816686727321),(1518,12550856857),(1519,8523096095),(1520,8707921669664318021834),(1521,8523395661787611512982),(1522,14351864154960192126980),(1523,17114456254),(1524,1085497268340744399),(1525,140202699243687),(1526,8892402629997260054577),(1527,1040440927007817886),(1528,1148550411634589886),(1529,1076487319434092694),(1530,1076489519061254295),(1531,127006949236919),(1532,7600887321316763680926),(1533,1144027566728003710),(1534,8892402629995650343087),(1535,139104060408012),(1536,103366643867802),(1537,12282282143),(1538,8818588629354134683806),(1539,104465886920857),(1540,69521315229589801582944358),(1541,105015575634082),(1542,1071985917487866023),(1543,215506963595273),(1544,53881573171219),(1545,9335047917223756095664),(1546,828762948562706592),(1547,68727060840484),(1548,1144038015376932990),(1549,138552223965370),(1550,102815747006615),(1551,8892402629446632841372),(1552,8892402629446632571036),(1553,995408231148339395),(1554,1139522868595876012),(1555,463904850238169129),(1556,1135039063197188164),(1557,7181205540),(1559,9298212981914779746415),(1560,9372081028507650031742),(1561,131957099724908),(1562,1049460772458512581),(1563,138553901154372),(1564,1144052859521712226),(1565,128658296840260),(1566,1053968765031301188),(1567,60480321019942),(1568,1144052858851115132),(1569,8855274894738653503546),(1570,9372081028507381792954),(1571,129758144225455),(1572,927846539149467806),(1573,1144014369366941753),(1574,138554573144173),(1575,842269348727128227),(1576,9372081025208846712958),(1577,131957099831356),(1578,1144046262451945540),(1579,9372026982010700152900),(1580,1144052859522515130),(1581,1004423126514516126),(1582,72542411928684700266545172),(1583,70730351792736861527957666),(1584,1144050660901601400),(1585,76775645036653653402173598),(1586,1121518366294982811),(1588,1062978718233256111),(1589,9371783728248402673684),(1591,76775977100566077822804142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2178986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b609b8161022d 0x4a34ec67b1165 0x12c40b4850b063e 0x12c2459c017095a) (w 0x255c1ca8017095a 0xd7c45989db041e 0x22ce107839512ae 0xc043aa81970449)) (q (w 0x1d24272823f048a 0x10ac5628c56832f 0x13943a481970026 0x22cc258850702d2) (w 0xeb41ca8017095a 0x83c1fe835f12ae 0x5844a684b0832f 0x313434e44ad810a))) (q (q (w 0x22ce043832e8d3b 0xdda4e6c24d17f9 0xff45a18c3507fa 0x4c1ba4bfd841e) (w 0x5a4250850518d2 0x65c10783fd17fa 0x2ff62158012832f 0x42459c0851165)) (q (w 0x9342bd4c2d8a0a 0x5a428280990026 0x315e26a8066986b 0x227a633c0011071) (w 0xe541074c6982ca 0x31c6283847498db 0x10b2256c1690959 0xca4009850b0c2e)))) (q (q (q (w 0x18340094c73864e 0x5a44ed8c47110e 0xd5c1d68c7306be 0x276e0cb8c6d06b2) (w 0x2734324842d0025 0x228461d89cd844a 0x44c16982cf00ce 0x276c3e684b109aa)) (q (w 0xd641ab83ad06be 0xddc2bf819718da 0x2732167c20f07fa 0x10ac0d384b105a6) (w 0x12b41898ac50026 0x31b41ab83590032 0x83c3a482f7075a 0x16c24e6c2cf032e))) (q (q (w 0x1d244e689db83e2 0xd640cb820f059e 0x30d423a42cf98da 0x4c282842c939b) (w 0x273463883b50626 0xd5c1ac8197095a 0xebc1d682cf18da 0x83e10783fd06ee)) (q (w 0xb4c258816917f9 0xd642d88c47110e 0x65e0cb8c6d041e 0x83e122823f0449) (w 0x21ba167c4f70859 0x2192256c8670bfa 0x12b625685f30bda 0x1962443c00f022d))))) (q (q (q (q (w 0x22bc23c49cd84ba 0x30d630a89cc97fb 0x12bc03183a517f9 0x1241d7837512ae) (w 0x70444f43a5872a 0x70614d82990072 0xb2a0fac1f50b59 0x13d423a4bfd85ca)) (q (w 0x31b64e888329877 0x31c641082a90501 0x33c008802717f5 0x16c2013c00f0e82) (w 0x2162639c5ab048e 0x29c01c4c758986 0x26c53d8776814f 0x31de135882294f7))) (q (q (w 0x2942554caa90f95 0x8c40f24135826a 0x25320f2c2cb0592 0xb2e25584af0a16) (w 0x2f8212cc2590449 0x268c419494d87aa 0x20dc261882c94a3 0x31e6055803897c3)) (q (w 0x20ca63dc18b1061 0x22bc2554c7d8316 0x29444184c7f82fa 0x227c14f4a5194d2) (w 0x31d44354a69812e 0x21e4261885c98eb 0x320e2e08aa69903 0x2752642c5810091)))) (q (q (q (w 0x20924eacc73129a 0x20dc435887915ba 0x2b740c5890e95bb 0x2b760e38298921f) (w 0x1fc040807d004d 0x16ac6398630990f 0x313e62780109913 0xb72645c1731151)) (q (w 0x17b44404c8d83f2 0x1f46314c8f90f2 0x2042648c07f0102 0x29f43164c938346) (w 0x325635186a10a16 0x65264bc6d90ffd 0x70c0084c9983da 0x10ac2bd41c3989e))) (q (q (w 0x68c3804c9b884e 0x3276438880b103e 0xa8c154829f0f01 0x19a14fc0390076) (w 0x12a425583f1021e 0x327e30c89cc87e3 0x30b2650c4ad0d25 0x2202616c2d503e6)) (q (w 0x202a651c875092e 0xe92652c8090bfa 0x16c2653c6690f52 0x3232654c4af05a2) (w 0xb5a655ca77094e 0xd7c4d84cad894e 0x2c7c38b857d0e32 0x329c1d2858306e2)))))) (q (q (q (q (q (w 0xdc60cb83a5144e 0x32b458f8c85190d 0x65c1d28a27194e 0x2da21b8c50706e2) (w 0x65c33383711492 0x32a21b8cca7074a 0xdc61b883a512ae 0x2a24524cab30f01)) (q (w 0x1ccc39a87190e2e 0x202a544c57d163e 0x160c0244cad93d2 0x6c2dc8a608093) (w 0x2c7c1af87330eb6 0x124616875b880e 0xfc2530c40702c6 0x199c5308c5f1132))) (q (q (w 0xdc465383a5032e 0x101c544875a87e3 0x124653475b8a0e 0x1246508ca28093) (w 0xdc464284e506be 0x87c0d54049994e 0x27f46428c951133 0x1d6c024850b0022)) (q (w 0x101c0b18ca7032e 0x199c1d283f106e2 0x255c2544049994e 0x31cc00940498092) (w 0x8921b8c163129a 0x7a412c42259692 0x19a21d2c2f104b3 0xfc633482f50d1a)))) (q (q (q (w 0x101e12182470af5 0x4a3adc5ed1325 0x316427b834304ba 0x4c40b18707129b) (w 0xdc4257801714ce 0x65c02483f106b2 0x9045c9857a92af 0x1c1c1ab85870686)) (q (w 0x5c533813100c2 0xfc40b1819712ae 0x141c0248359095e 0x58c383868c92af) (w 0x5c1f88957095e 0x20c21f8c04906b2 0x151443949578b76 0xd641f884a894c3))) (q (q (w 0xfdc25743f18092 0x142c4fe801287ef 0x4c12e86be9513 0x31441d684e50a0a) (w 0xd641b881631512 0xfc42be85830092 0x299a35fc3f10cce 0x18c5a24a89826a)) (q (w 0xfc435f858306ee 0x1afe024801706b2 0x19a58fc25d0685 0xcfa12ccb4904b2) (w 0x1a725a2c2d50476 0x1a764378c810a8a 0x2182616c4c310b5 0x1d6e43988470eb6))))) (q (q (q (q (w 0x30c4626869d18a6 0x2d1416f8b4906de 0x65c62d835f0cde 0x58c35f837107e2) (w 0x141c27a804906b2 0x1a762c087ac86df 0x316640886f90ff5 0x4a62dc42b0c5d)) (q (w 0x150262fc5050a12 0x299c54481310ce6 0xfde04183f68ce7 0x5c1d68673095d) (w 0x1d6c43c43ad86b2 0x16046224673989a 0x65c62f83ad07ee 0x1afc024835907e2))) (q (q (w 0x90435043ad86de 0x1c1c03081310686 0xeb4165850d14ce 0xdc400b819706de) (w 0x12a435f804906b2 0x1241ac83f10cce 0x317a120c3950093 0x90402484a118e6)) (q (w 0xd665a482d88597 0xdbe626867b1851 0x141c28482d71299 0xb2c12084a3032e) (w 0x13d427181410276 0xd7c1b7804907fa 0x4ee16580490966 0x11e21b7c2f7117d)))) (q (q (q (w 0xd0c19f8a7f01da 0xff41bb83af0eaa 0x96c26984d906ae 0x4ec3a4824118be) (w 0x315212dc1970092 0x28ea1b8c4e51942 0x315452886930bd2 0xd5c1af837109ca)) (q (w 0x90462f836f04b6 0x124251813b0e92 0x4ee1658507032e 0x8920cbc6671889) (w 0x7c451381a704be 0xe423d42259692 0x2d0c23a4241807a 0xcfc0bf82be84b7))) (q (q (w 0x14d41a142cb8686 0xdc64a9806686df 0x4ec1bb83af04b5 0x2832024c04907fa) (w 0x12c209dc4750906 0xe3412dc0130226 0x4540f681e9007a 0x5fc29d43778962)) (q (w 0x98c4e043958906 0x19447743ad854a 0xfc61e88012875f 0x63e13381b1031d) (w 0x1bdc12b41998332 0xc4c58f43f78d96 0x4c44f805a88f7 0x1afe30785e080b7))))))) (q (q (q (q (q (q (w 0x1afa37bc1af08f9 0x120c3da4707988e 0x22fe2688c568eb7 0x1e02477cc470265) (w 0x3c497494d8542 0x22464488080925f 0xec629e83b10a75 0x32624a9c00905ad)) (q (w 0xec2506c2f11466 0x2d5c4a943b1917e 0x5041f984e292a7 0x2d5c16b84b1117e) (w 0xa62533c1151172 0xf2c0334a7f8546 0x2a2625584a9021e 0x18c258fc38306b9))) (q (q (w 0x6541ea85ad0496 0x32225a1ca7703f2 0xf5c1ae85ab0852 0x315630b86589853) (w 0xb5262bc50b1179 0x1a52642c2f10432 0x2d246004c89895a 0x5260a480e8992b)) (q (w 0x32661728265058d 0x11da0a4c1530291 0xe21d5c47d0756 0x17f441840d381a6) (w 0x26444374ca3905e 0xe0c01e4ca790ce 0x23242544caf81ba 0x2312464c9670966)))) (q (q (q (w 0x1b4c1a4822f0786 0x7642af85bd0da2 0x1a4c27288c88693 0x2e5c40448c58bfa) (w 0x2d427948c5918a 0x2d5434a841302aa 0x14da658c6930aca 0x11fc27a8ac5117e)) (q (w 0x79c0c74cb3889e 0x1b1c36186f50d66 0x63e2618a4515f2 0x125465985e91961) (w 0x2741b3818f10b6 0x17342e58c3d0f1a 0xac45ca81a30b6a 0x1e7c3b288651016))) (q (q (w 0x79e4af88c50fa6 0x104c0aa80370e05 0x79c2c548c58ec6 0x6dc462820683cf) (w 0x30bc3498a1f036a 0x1f7c43588731022 0xd220f3c1e70f56 0x2bdc01b8b950346)) (q (w 0x1d8c21a82350826 0xac43498a1f040e 0x2bec4dc43498bfa 0x2fc382801d061a) (w 0x2c8403a888915d6 0x262c3b18155046a 0x81c2098991086a 0xa8c0458a908ec7))))) (q (q (q (q (w 0x22c3b186928117 0x1d2c2fe8991035a 0x12541a487b70f06 0x2244067408b92be) (w 0x4543a481e903da 0x1a340f6c2d50226 0xdc41782f512a6 0x1a4c34a84e50602)) (q (w 0x2d405f8aba8693 0xac40d184ed155a 0x14f2300c5ff0c02 0x113c32c868d0676) (w 0x1394300885909a6 0x17a43b0879b0f9e 0x1a340f682d68c03 0xc0401b882f05ea))) (q (q (w 0x1241a486010d2e 0x20245ca85b50b7e 0x79c4af858b0116 0xb0c57d8bd0806f) (w 0x1a54209815503b2 0x2d542b285670d26 0xac42af8367013a 0x9a402e408b8346)) (q (w 0x1ca42e780511602 0xa0a0f6c2b10d96 0x1b1c05f8abb12da 0xac42e787290e56) (w 0x1d243d488308693 0xd9c1a481ff0f26 0x68c2da855f07d6 0x1e7c3b2880b172a)))) (q (q (q (w 0x79c33b80370fa6 0x251201bc95f0c6a 0xd4c1bf41e782fe 0x103c5c543538826) (w 0xdb42e5855a8b9f 0x6c41bf85688c03 0x13b405a4005800a 0xd7c4e28048816b)) (q (w 0x8545ef85228e53 0x15445387211112 0x1cae2638b4c8e43 0x32cc29b85d5117d) (w 0x123b1c44f08fe 0xbb407d47ab8e1a 0x12a41e7875481f7 0x22462e884d30d1a))) (q (q (w 0x2bda462c74916d1 0x104c27949458562 0x55450f85650066 0x1a462a181730d22) (w 0x145688bd10d65 0x25f436183670e16 0x68c07d855f114e 0x150c3008b2f11ca)) (q (w 0x17a42728762800b 0x125428a86910d2a 0xd401985688ec7 0x1d8e4a2876292db) (w 0x27162e58bc113e9 0x174c1e784d10805 0x19c0be83b0955b 0xec42ea8ac48763)))))) (q (q (q (q (q (w 0x2bde2f483b1889e 0x287a590c6910d2a 0xda5a6c1b50c0a 0x14923b1c58b0ec6) (w 0x24c04787cb0986 0x2d43d586ce9783 0x25b447284eb09da 0x1205acb4d0a86)) (q (w 0x125405a8691120a 0x2cbc2a1896d072e 0xd9c0f646919782 0x14c3c281a10abe) (w 0x218427584ed016a 0xe5c31a86910fbe 0x150c4b688e50b1e 0x8542924691969a))) (q (q (w 0x1eae38e81270a4b 0x130c3658a9f0cfe 0x162a5e0c4eb09da 0x1a463b180370d22) (w 0x12543948aad1641 0x14543db854309ca 0x1c745cc4763889e 0x22243658bc1114e)) (q (w 0x27144b781730b9a 0x201c27584ed0986 0x1e0c3db88110ec6 0xe5c31a86910e96) (w 0x2ab2348c0370b16 0x14f23b1c5d30092 0xc040bc834313c6 0x18343078695019e)))) (q (q (q (w 0x1d8c1d885e90c92 0x2ab627289e3889e 0x1f3c36587ab04a5 0x4ac4c647ab8f36) (w 0x66c2ac846f08ce 0x8ac11a81d48337 0x1fca11bc2370d2a 0xaac15a881d16ba)) (q (w 0x17343d5819b046e 0x13ac276867f0b96 0x2ab442c8c7512de 0x1e6c3b0880910d6) (w 0xe5c31a86910f9e 0xaae27280370b16 0x22c46285e913ad 0xe5c05a8001105a))) (q (q (w 0x239427288910ba2 0x20b2045c54312da 0x39205ac001118a 0x11a428c86650146) (w 0x116c35c80430166 0x13ac276805d0d96 0x238c0ee8367016a 0x7fc3c281a10416)) (q (w 0xe5c045805100a6 0x25b447284e51122 0xac44a28b4d0a86 0xb6c0898ac680a3) (w 0xbdc5b78be911de 0x1762e888c503e2 0x14402e80011001 0xb6a028c4e51122))))) (q (q (q (q (w 0xbdc5f488ef1812 0x1762e888c503e2 0x174045c001105d 0x1394155889100a2) (w 0x1a4a028c0370b16 0x113c3b1805115ee 0x17627a80370b16 0x162a1896d0009)) (q (w 0x7b45b48147145d 0x16d41f58367044a 0x310464984e111c6 0x163c31a800510c2) (w 0x180c34b8301006e 0x23944b686930c0a 0xe5c028805d0a86 0x18c60f40a38b16))) (q (q (w 0x17a401b80a30167 0x4ca051c0510d26 0x14243a08c411692 0xc041cb80050a0a) (w 0x180c05180b30d2e 0xdc2c586930bd2 0x174554805d00a2 0x13d41d8400580a2)) (q (w 0x113c3b186930bd2 0x24942e6872080bb 0x1a244e2896f02e6 0x1edc408805d100e) (w 0x18d4002874b0f06 0x14401b858b072e 0x1a343b18754800b 0x1762e884d3089e)))) (q (q (q (w 0x28e5818b5f1849 0x2c0c059c0011059 0xf9c2ad40b58eaa 0x1b2c38e821506da) (w 0x51e28f851d17be 0x2d40a384b317fd 0x24942a185d10c6a 0x100a05ac6970602)) (q (w 0x17441e7844b09ae 0x18144b680b4828f 0xe5c55485430d26 0x10242b240b5828e) (w 0x174402480b48343 0x3c563405d80ba 0x162c02e8004816b 0x2732002c051006e))) (q (q (w 0x13dc34980cf0bd2 0x17622789e309f2 0x1a5c33e896512d1 0x1742da864d0c86) (w 0x8e4390405d93c6 0x1a5c57985cb0b9a 0x31d4344896f0d26 0xe5c31a805d10b2)) (q (w 0x21ac3b0879b0f9e 0x33c383882e80bb 0x13e427b82df163a 0x174426988910d1a) (w 0x4051882e83db 0x51c0f686970602 0x202402e85d10092 0xdc2c58051000a)))))))) (q (q (q (q (q (q (q (w 0xde5a48b02800b 0x294a028c3d7163d 0x1763068445070e 0x28e1898315125d) (w 0x28c11241ed97d2 0x289c1e78b48844b 0x5e449742ab94ee 0x32cc02e853f0c1e)) (q (w 0x1422784f508fe 0x7dc007405d8b16 0x299c47f82dd0a12 0x14439b82b5822a) (w 0x441a81ed0556 0x14024858b00ba 0x21c42fe88c880bb 0x7b643e84e510d2))) (q (q (w 0x7b443489e910e1 0x20d202ec00500ba 0x1d24269830f044a 0x143aa868d17d2) (w 0x162c02e8049028e 0x304c5598822828f 0xbd4346874904be 0x21c402e880f10d2)) (q (w 0x6fa0a3c005028e 0x51c41a800108fe 0x176002858b00ba 0x21a20a3c8bf16d1) (w 0x1742da880f09c2 0x43c2584005800a 0x2fa4383825a80bb 0x262400741ed87ae)))) (q (q (q (w 0xe423e422594ce 0x100e1e78a768763 0xe8a204c17f068d 0x149c44b46438082) (w 0x7d2293c3d706ba 0x1a465f480110c1e 0x22fc29e81310955 0x117e13a845e8e0f)) (q (w 0x2632390c2e51061 0x1cde2378467017e 0x125a3b1c36b0fb1 0x17445ff449786d6) (w 0x1aec3214785879e 0x118e23186648c87 0x1eae5a483130685 0x1a3239ec0130e79))) (q (q (w 0x221a3e7c5dd05f6 0x58c6548c7305fa 0x2fa43c2868d095e 0x91416b41638ba2) (w 0x5760b4815c8f0b 0x7b40f78b6f0e69 0x44c16d41ef83e2 0x7c4306860f17f6)) (q (w 0x135445f875f03de 0x1356535867a83df 0x584087875f0d21 0x1cd40fc8a2705b6) (w 0x1352348c8b91742 0x7be259888103de 0x68c1b3809d031d 0x1f8c38d88130d5a))))) (q (q (q (q (w 0x150c30087af0eea 0x149c14f418f92ce 0x30045138137022a 0x21d40c78c4b0622) (w 0x7bc431872912ce 0x2204436854310fe 0x26d425980050582 0x7be25980051102)) (q (w 0x2d2439a85d30805 0x30e445c86911742 0x14436854303de 0x2b4460888a283df) (w 0x247420a837e853f 0xd9c14f81b116aa 0x204c1cb819b0abe 0x1c2433d87af0b16))) (q (q (w 0x1dd43f182e712fa 0x2d9443685430c02 0x12cc4e8419b90c6 0x140f788391102) (w 0xb945da87fc8363 0x21fc1ca883904ca 0x6c400281ef1102 0x7bc41c88810f2e)) (q (w 0x98c23141b1800a 0x68c4368543104e 0x84c60941ef9026 0xc4434682d50e92) (w 0x7840cc429f85ea 0x20e43778b070692 0xdb41b381ef053e 0xac4270855f0b6a)))) (q (q (q (w 0x1f8c31a88130346 0x150c0ccc7af0eea 0x21fc0d8867710da 0x183c32c41b1800a) (w 0x78612e85b514d6 0x7be40984e110d9 0x13e42278bfb03c2 0x162c44081b109ee)) (q (w 0xac40c741e1800a 0x14436887f0986 0x22040f088630582 0x19fa0c7c0051026) (w 0x218c41c84c30336 0x22040d8818f09ea 0x66443f418f800a 0x19dc002886d0a86))) (q (q (w 0x112429b4005831e 0x11fc23a418f89a2 0x66e15489808333 0x15602a8723099d) (w 0x11a20d8c39910b9 0x7c45b741e18cc6 0xb9e15987ea853f 0x150c46980890ab5)) (q (w 0xe5637886fa8693 0x1cda002c0050b0d 0x2dc04444038b86 0x133e2a184628893) (w 0xa0c568855908d5 0x13562e1897d003a 0x17dc50f82290c75 0x149e13288388453)))))) (q (q (q (q (q (w 0x1a4616f82f518d5 0x1a7a356c0d50071 0x5f429e46ef8a0e 0x12c41d586f68e13) (w 0x586283816502c2 0x1bde30c832b0d41 0x1a8c30c816100b5 0x1c8e28386ef18ae)) (q (w 0x315c351861918d1 0x21ca394c6ef0756 0x1ca43914797985a 0x1ca600287238a0e) (w 0x12c23d7c75f17d1 0x4c444347d987e6 0x1704636415782ae 0x445b847e38cf6))) (q (q (w 0xe5412a4887801e 0x231c475889e872b 0x224612681610756 0x1a8a462cc4d0cf5) (w 0x161400286ef1122 0xf543c445858e52 0x12c41f984aa8e53 0x23aa448c0ab1332)) (q (w 0x20c31648c98852 0xd7404048e5810a 0x1fa2214c429084a 0x45c25848eb92e6) (w 0x45e042801707a2 0x24ba1e8c42507b5 0x11224b2c31f0642 0x2afc2584449817e)))) (q (q (q (w 0x23243e049678952 0x21223e0c69f0d46 0x259a464c8410bfa 0x12044858475035e) (w 0x26062c2858312d3 0x260424b80011061 0x441444978e46 0x1c8c4c08583092e)) (q (w 0x26043918c410b0a 0x150c3008762892f 0x2f844148601965e 0x1d4c3df88010f16) (w 0x23842c187238002 0x1d8e4c08585092e 0x20dc24b88e10001 0x16142c189690ec6))) (q (q (w 0x160c4b480008ec7 0x161424b88e1105e 0x310c41c44978ec6 0x26061b588488ec7) (w 0x285c1cc8a0f1085 0xeac35584749313 0x125c2c483ab890a 0x93402d498d8b0a)) (q (w 0x1f0434f81610fba 0x288419e41618d46 0x12b42f58874867b 0x273624b8c449333) (w 0x243c44089d11071 0x2efc3fb49d78966 0x179a4f1c80d1042 0x17cc4404a0f8802))))) (q (q (q (q (w 0x26243394a2f90f2 0x1e324c4cc4d142e 0x243c4098827054a 0x12a40d78c64921f) (w 0xc640e04a538956 0xe0c06e80df0b8e 0xae40cc87b91216 0x125c2c489cd0916)) (q (w 0x243c3b141998b0a 0x704517891e8383 0x27340cc896106f2 0x5820ccc4970b0a) (w 0x125c2c281990756 0xa9415787e882c3 0x70605b8b868333 0x58441784970315))) (q (q (w 0x5864c6816110da 0xdac37c866308cd 0x440088290fd6 0x161433381608757) (w 0x10041fc865c82c3 0x216c559881a892f 0xeaa2c2c863100e 0x19d425984850912)) (q (w 0x1fac1d688148b13 0xaf400089091002 0x16260b085890572 0x109420c85e50ca5) (w 0x4d418c889f07aa 0x37c457806300c2 0x12a452981af08fa 0x58433a84850956)))) (q (q (q (w 0x130c1d545c78b12 0x12aa1d5c48518b2 0x274c1d5847702de 0x20b43c688068757) (w 0xae415e83ab10c2 0x31142c485c70546 0x16264ba8a088757 0x218442c81b110c5)) (q (w 0x18c1f980d08363 0x3c00988fb07a2 0x238462b86a30642 0x3461d5869f0c32) (w 0x130c2e084e1100d 0x3443f18c8118ea 0xf443e887c087a3 0x32068c3ab01a2))) (q (q (w 0x24cc4b4400d855e 0xaf433a43ab81a2 0x1aac4b043d1891e 0x12aa2e3c48108ee) (w 0x19d415c816f13ae 0x120423b85c707a2 0x34606881610756 0x58632e8a5d08a1)) (q (w 0x3421d5c58510b1 0x32bc23a40d18cce 0x178a2c2c48508ee 0x258c23e45c787ea) (w 0x1d4441f45e388ee 0x179642c886710ca 0x6e62fb81b90acd 0x2e2a022c2230089))))))) (q (q (q (q (q (q (w 0x21c50045f787be 0x1d4627e8c188df3 0x22c21efc3df0b9d 0xac455d45cf838e) (w 0x1f8e1328bfc8fa3 0x26622eec5dd1589 0x99458948b18ac6 0x221e009888691c3)) (q (w 0x14e20dcc54d0371 0x16a445545398a1e 0xa631380288b53 0x2d12013c013004d) (w 0xe4409d48ab8626 0xfde04883f68277 0x1352112c1150449 0xfd453144d58b8a))) (q (q (w 0x26c12285b3188e 0x1a7c28880990af6 0x186c3778b7d122e 0x1bbe31a88b08c37) (w 0xa2458c515061d 0x69446940298656 0x2fc23448d38b8a 0x2fc262846891f7)) (q (w 0x4c008872e921f 0x124458c472f801e 0x253c32a4917857a 0x1f9454a465b8cb6) (w 0x113c49c494f9062 0x262c1e149398b06 0x245c3fd4963845a 0xf5402e87ae92d3)))) (q (q (q (w 0xc042f4889a80bb 0x283a4bac6970d26 0xf5c12d498d875e 0x13140b8851e9333) (w 0x10c0cf81dc939b 0x7f20cfc6b912fa 0x283c46049d796ae 0x4e40c045e78bce)) (q (w 0xa7209cc345067e 0x88c2f348c18132 0x11d40d784a89403 0xf542d4805a9553) (w 0x263425584a90226 0x2d0c44c88ee8b53 0x2aee0b784b0955b 0x2afe23a847706b6))) (q (q (w 0x2b1e40f85b71041 0x30c44c484ad0bc9 0x12c448884aa8bcb 0x2aea4c4c16f1223) (w 0x2aee23a8477035e 0x11dc55f83871311 0x3194258498988ea 0x19f42dd879695ef)) (q (w 0x3845124b038cfe 0x37c44f4a258f2a 0x211c1b58c36960f 0x204400688469627) (w 0x183c54e4b218ff6 0xb6a54ec3d718be 0x454a47858f0a 0xaec4608ab8965f))))) (q (q (q (q (w 0x29dc01648c181b6 0x1941e78b690802 0x1c94008402d806e 0x100624285850f72) (w 0xd042c2c2df1605 0xa6401689531442 0x246406f84011642 0xc4433382b91572)) (q (w 0xb745108344805b 0x1414534823d0486 0x37c14c8ab9005a 0xb618882b91232) (w 0x12c42f183d70071 0x16a200c4e3021e 0x45418a831311fe 0x30a46438725856a))) (q (q (w 0x1f340168a53131a 0x7f41f9835894d3 0x20c089807d04b6 0x264c423425b810a) (w 0x16d42f4896f10f2 0xf5c45085b31687 0xc4c0fb82b5190e 0x27025a2c1b1004e)) (q (w 0xbcc0624b4d854e 0xc4c31840ad815a 0x29dc15585ad07aa 0xaae53485a903f2) (w 0xc4c2f08b431955 0x14140d88027168a 0x100452945a98a12 0x16a433382aa8803)))) (q (q (q (w 0x7b401e42ab8cce 0x10041e785d315ee 0x73c004878483db 0x6ac1b9819518ca) (w 0x7b400c81f900ba 0x17652983af0e4a 0x1c5c3c08bbf0e4d 0xad4189800e83db)) (q (w 0x7b2200c5090a0a 0x1afa0f6c7950912 0x7b42d4c0110626 0x14142848a9d0802) (w 0x199c01682ab00ba 0xad4189822480bb 0x29f2053c241014e 0x178464282418356))) (q (q (w 0x30740138313155a 0xe1c1c180a703f2 0xaae242847508ee 0x313c1ff80510f29) (w 0x1941e781ab0b62 0x7dc2f080370c56 0x142420080270626 0x121433382ab0a0a)) (q (w 0xc54070405180ba 0x5bc0538953002a 0x29e23b87b9157e 0x2a7420085a90f29) (w 0x245c05385050a12 0xb402e848500a2 0xf41d840518cce 0x199c02885e480bb)))))) (q (q (q (q (q (w 0x202c3008840814f 0x81c3b2879f0fa6 0x161445542ab98a2 0x4c12e84970cde) (w 0x43c63284e3071a 0x299c12d895300ba 0x2c4c0538a53075e 0x29e028802d0cce)) (q (w 0x2608a800916dd 0x1741f8838d15ed 0xc4c02d81fd0012 0xebc02880a7062a) (w 0x26333802d14a6 0x1d943cf87d31151 0xaac4a18864814f 0x254c63283790756))) (q (q (w 0x199c5898a530966 0x11d2155c051005a 0x178c0d780e10912 0x73c0ca82d30962) (w 0x5415583150626 0x294c1d781ab0012 0x285a004c667005a 0x292438c42ab9942)) (q (w 0xec639a87170e66 0x602200c69318a1 0x19bc23c834501aa 0xb74123865b0cda) (w 0x1e14189825d05e6 0xb5224bc115001e 0x4418981f30b0a 0x125c1d845a99626)))) (q (q (q (w 0x17a420043b186e6 0x12bc2398c228803 0x6041e580c301ee 0xd145a482f305a2) (w 0x196c336866f1156 0xc4c12e8401049e 0x7341d8801718be 0x141428482ab0b52)) (q (w 0xb43d6800909ca 0x2092004c0510cce 0x220440888731566 0xb7c33e80f790d6) (w 0x321c18981f305aa 0xe0c448889f189a 0x11dc48b80d9070e 0x144016898908ea))) (q (q (w 0x73600484850cce 0xeac626896f01ed 0x1e1423980ac81ef 0x5c08a800f0772) (w 0x28d2056c5090a0a 0xb545a482f10482 0x440f9831304ba 0x160c02380ad144a)) (q (w 0x141428480f7122e 0x1440048485039a 0x4e2004c02d0cce 0x118a016c25d0632) (w 0x25c5fc40518346 0xb615c88c1005a 0x2404587231881 0x183c4c340ad8cce))))) (q (q (q (q (w 0x200440a8ab31062 0x412e80b317c2 0xb40458b2f18ce 0x199c05681970b06) (w 0x34427285050a12 0x2dec06840098012 0x26004802d8a0e 0x22e04180851331)) (q (w 0x44c5338c8d00f9 0xe643fb40ad8116 0x22fc54440f78fe6 0x65e27c80ac8273) (w 0x110c1c083f1059d 0x3de07b87fa839b 0xe9464381cd004d 0x9e0158067141a))) (q (q (w 0x73603284d116d1 0xda120c8c9107d 0x177c0134037839a 0xb54089810f076a) (w 0x2d244a98a67006e 0x44c0b28952804f 0x5fc20d853e806f 0xc441898abb00b6)) (q (w 0x22fc5a4837705aa 0xdc55481af09a2 0x9a02dc4f508ee 0x24cc0c7889f0626) (w 0x11dc01b805b0f72 0x2427a848112c2 0x13d406840278cce 0x260168009004e)))) (q (q (q (w 0x9e21284210ae5 0xb62bb862b0ae5 0x1d9a01bcb0510c5 0x301453d405b8c5e) (w 0x226c30f801081a3 0x15cc125862e82cb 0xf4068424f8aee 0x2c068c0130022)) (q (w 0x1ff2155ca67015a 0xdde4248813001a 0xe06009801100b9 0xe0e53380ad0016) (w 0x1f341c3c38f111d 0x1721d5c0091922 0x12a45d085a51136 0x299c0048383131a))) (q (q (w 0x11d4336824e8707 0x199c533838313c2 0xbc40d5424f8012 0x70c0f983b185aa) (w 0x93c4a9811318c6 0x93e00486670706 0x7143e684290ae5 0x38415c82990cda)) (q (w 0xe4c23a847d0912 0x199c533824f010a 0x43c47840e18012 0xaac304875f0eee) (w 0xd6c01e424f94ce 0x12a42558113005a 0xec01e85768557 0x97430a865a8077))))))))) (q (q (q (q (q (q (q (q (w 0x96c0168013070a 0x93c01d82ab075e 0x199c53380090afa 0x96e0898952849f) (w 0x24d412789550022 0x38600480e10afa 0xb404c88c70ae9 0x4fc112805c849f)) (q (w 0xf5c4c684e3188e 0x38425884ab07e6 0x2634450413f8cce 0x454169805d1742) (w 0x318c33380e1027e 0x38400483150626 0x17418a8c4880bb 0x1f644f2405d81c2))) (q (q (w 0xf544c684a8827f 0xeaa1c1c00914aa 0x199c1c184b1022a 0x10843b3438380ba) (w 0x241888383084a 0xe0e02e808701c2 0x12c41d782d31795 0x187446642d38952)) (q (w 0x12c41c98c64870b 0x10b2013c009004e 0x24169856f0ada 0xb4c210847485a7) (w 0x17422a80270cda 0x38418886670706 0x1761ea8384804f 0x15f4169c315049d)))) (q (q (q (w 0x24d401380e10012 0x9e00480270afa 0x38608a813f1171 0xf5c009861f0f21) (w 0x4fe1278a670076 0x73409f8315032d 0x4fe01386670012 0x56c062848f0a7d)) (q (w 0x22c0cb807d044a 0x51c03086670106 0x1ddc1eb87908117 0x3c022800a818b) (w 0x25820cbc8b9053e 0x22c0cb80c50ad6 0x199c0e6814708a6 0x2409f8581004e))) (q (q (w 0x2b605681648117 0x24333808b05a6 0x70c110800a818b 0x19b4565815b0022) (w 0x160433380ad028e 0x9c004808b018a 0x210c2f688408117 0x7a410782d8815b)) (q (w 0x12ac1ad88bf00b6 0x69c33385df0962 0x44c64a80e11922 0x1941d282f118c6) (w 0x3840d38c910272 0x199c04580090bbe 0x93c1d8405b804e 0x44c00881f30386))))) (q (q (q (q (w 0x22aa062c0191222 0x19bc09fc1ab043e 0x44c00881c3018a 0x6404580091222) (w 0x17542d6405b80b6 0x22e304814703e2 0x20c0f4824f05a9 0x5640b540c58afa)) (q (w 0x97c0628013062a 0xaac09c84d11692 0x22c2be80e10076 0xee004802700b6) (w 0x255400881131221 0x15f4045803b0032 0xee013800900b6 0x2401d839312c1))) (q (q (w 0x344214027804e 0x15d201dc7f7101a 0xb7202dc243048e 0x2fbc016408b93ae) (w 0x3864f0802c818b 0x16cc2538a010f09 0x4e6005861f03ee 0x51e213842b0ae5)) (q (w 0x3820adc05b1251 0x93c631805b1252 0x3860048027028e 0x16c07083b10385) (w 0x9c0a3824f18c6 0xf2c1ac405b8012 0xc4c203835d094e 0x59627a802681c3)))) (q (q (q (w 0xe1c00989e101c1 0x16143c240e1802e 0x324408a850518c6 0x594618867301c2) (w 0x177c0248581004e 0x70a024c00900b6 0x19bc2828c63027e 0x2402d80270092)) (q (w 0x4e400840498cce 0xe4423882b50f2a 0x16e0a3824f005a 0xc4415c82d1067d) (w 0x7242d987a10bce 0x108c2158a550e52 0x38633381391936 0x17a444389930035))) (q (q (w 0x1d04009800f0e5e 0x1604070873d0136 0x199c27a805b0272 0x16e00480270092) (w 0x4e402d805d0021 0x12433380270012 0x16e10981fc8093 0x12601385090091)) (q (w 0x93c062815b03d9 0x11c433a82b90722 0x15f40138147005a 0x4202ec0090092) (w 0x51c02e80c592aa 0x2401380490afa 0x2dea013c0270a12 0x17601380498a0e)))))) (q (q (q (q (q (w 0x12c42548137022d 0x45e2868a4a81c3 0x4e618f85070d45 0x22ba09fc50b1229) (w 0x259c1ed891100c6 0x21c42dd887c82b7 0x5ae18f89dc82cb 0x65e311831f0d51)) (q (w 0x69e1f483e30a39 0x6ae43c82e51065 0x201a0e1c25f0ca9 0x20a20e6c85b0db2) (w 0x280c41441e996e6 0xdac42241ed905a 0x83e2f786d683e7 0x7220f4c1e91061))) (q (q (w 0x3c1c0421f8326 0x7b60f688328443 0x141c09c81170441 0x4e61af846e822f) (w 0x1f0209fc13f022d 0x45c28388bd0092 0x45c2838621027e 0x3c00887328093)) (q (w 0xc9435141178026 0x8741118342827f 0x17543ce8654843b 0x8962f6822c8447) (w 0x11aa116cba91055 0x364110424f8112 0x115c42b429f88ee 0x107c215853e8557)))) (q (q (q (w 0x9a40588282856b 0x12400240b18566 0xb462a88664800b 0x262169c26311a1) (w 0xa7414d84ff09f6 0x12d4430429d9582 0x222a178c7e110aa 0x22021adc37b06fa)) (q (w 0x170c5db435d8cce 0x20ba1c1cb910703 0x1a4a1c2c8331242 0x11da1c3c881145e) (w 0x211a1d2c4ff0902 0x16ec42743ab86d6 0x29ac44043af90aa 0xed654188248763))) (q (q (w 0xee644084e710a9 0xf8e33182b30501 0x11e2200c0bb08d1 0x11d40a3802d02ce) (w 0x121420fc38b0b02 0x11cc0b3802c8843 0x354062803882cf 0x130c440403981b2)) (q (w 0x10a623f890681ab 0x2d8454f8b310d95 0x2b22216cabd0d12 0x26a222ac06103e2) (w 0x129e22b84978976 0x4c00780110f29 0x34600780d08963 0x3440048acf0f91))))) (q (q (q (q (w 0x120439e84850e5e 0x346258866d0962 0x882258c3110541 0x58c4ea4221921a) (w 0x13461e785d709ae 0xb0c36786050acd 0x198413382690d66 0x12c625887808587)) (q (w 0x994271c54300a1 0x34449780b50562 0x138c131894c8a0f 0xac444f80970602) (w 0x2d400780130022 0x12c2271c0d1125e 0x227c04b84e3184e 0x34449780b50562))) (q (q (w 0x4c00785070e26 0x69c23344b18022 0x12c404d80ce834f 0x8440a744e38bd2) (w 0x141e141827f0256 0x26a110c4e30441 0x2fec25880cf0c22 0x1b6400d409b8442)) (q (w 0x2fec0bb81170136 0x12c406780970442 0x44009800f007a 0x2e8c068400f816a) (w 0x4e3f287dd0023 0x26f200dcb73103d 0xcb4007403d896a 0x26e2be818a812f)))) (q (q (q (w 0x2d634982390d2d 0x33e288850f0961 0x15da068c4fd0d49 0x84c130411794b2) (w 0x8861c48a7082ef 0x1e243d78743141d 0x12a409b861d14aa 0xe2647f83d50a0a)) (q (w 0x11f2271c7550681 0x184c00744b98972 0x2b0c23b450b8c2a 0x143624480db08f2) (w 0x15ae15e84890ce9 0xd0a26ac12f09a9 0x194a2b6cb49062a 0x3a2c2c5d3089a))) (q (q (w 0x1f603e808100fe 0x1fe42789ed10a1 0x124a040c1691329 0x169623e84770716) (w 0x9142d4c315001d 0x187c00745d594e6 0xb22f1c61d0bbf 0x17b43fa402d828e)) (q (w 0x59c23a45e58ffa 0x11d427d816788f2 0x12c2300c3910bcf 0x1a52258c321063e) (w 0xb6a182c605060a 0xe1c435460583f2 0x18861318b4c870f 0x1aca317c511001d))))))) (q (q (q (q (q (q (w 0x27bc42146319666 0xc8e1918baa8cb7 0x1a844fe8169001d 0xfd41ec466f8d3e) (w 0x297a339c5ad0b66 0x10942d846bf8c3a 0x18342d446d78b5a 0xd9445347138c1e)) (q (w 0x68431c43658d5e 0x4bc5bc41a18bea 0x742ac80b1050e 0x13522fac0bd0566) (w 0x17d423589310cc6 0x135605e82b30b8a 0x9f6361827d16f1 0x17d6306860f001d))) (q (q (w 0x98238bc503001d 0x9861a08347047e 0xeda280c5010e2d 0x273c00741398272) (w 0xb2238bc7dd0faa 0x12342a040ff81fe 0x14044a3471982fe 0x1c9612e8c148e47)) (q (w 0x136c22689710a79 0x138e0bf831b09c6 0x1502393c2fb1355 0x3c394c4470906) (w 0x1cbe0bf872509c6 0x2e92394c17f0e51 0xbfa399c17f127e 0x3cc09e82ff970a)))) (q (q (q (w 0x86c399848d0f5a 0xc6c06b8341068a 0x1c943978729001e 0x86c17f472982fe) (w 0xd041a2814105ff 0x5fc18d80d709c6 0xd1206bc7e70e52 0x5043f3817f05fe)) (q (w 0x204c4f8865885ff 0xbfc180831d0662 0x3c2238729008a 0x1f9c0bf872501ae) (w 0xc444e8880081af 0x12cc40880d70682 0x35e3f3817f0e52 0x35a17fc7270edd))) (q (q (w 0x5fc39482ff01b6 0x62c40040d78fce 0x138e18e83111026 0xd0410d8b930532) (w 0x5fc06b84e3068a 0xa8c54882b30fce 0x138e2dd880a81af 0xc4415182b3164d)) (q (w 0xc7456b47259522 0x2a4439288010002 0x35e06b82b30fce 0x1c963518321001d) (w 0x1bc403a84f107bd 0xf7e20781e30dea 0x19520b3c42b02cd 0xb5a378c24b047a))))) (q (q (q (q (w 0x14043514727826e 0x994400472997ae 0x20145df87ee8e5f 0x58612f81608e67) (w 0x205a39ac7331031 0x1cf63ff87e9001a 0x19403084df0f9d 0x1d0622b880489bf)) (q (w 0xbfa3b3c4db0ea9 0x1ba43f345338a66 0x1e065f58c5a8eef 0x20ac3cacad50fd5) (w 0x20641d688048f3b 0x16dc42e43ad8fde 0x143c45e47c190b6 0x3de07b87fc8f9b))) (q (q (w 0x2140bc84ff1595 0x97c10b815c8fb3 0x215c56a87fc82bb 0x139c01e421790c6) (w 0x21f627e869e807b 0xe0a443c9a91091 0x9240e74383816e 0xbe40558118839f)) (q (w 0x2b8c1238b4105ba 0x1a8421588e50c5a 0x3a055c325027e 0x24540b582498652) (w 0xe442b9416b8d46 0x21ec5b98848864b 0x2c2c431432990ea 0x12d432d462d90b2)))) (q (q (q (w 0x222e13189f68cb7 0x286a447c82110ce 0x2f8a448c9e108e6 0xc6c2bb802d052e) (w 0x5a4460402d97ee 0x122444283931582 0x226c3d288909137 0xaec2448ac1110a)) (q (w 0x16041c581168f4b 0x25f45688664822f 0x6741f68901025a 0x9fc33e867f0502) (w 0x1c6c3eb87a30ed2 0x19942e581c0910b 0x12ec22b8b2d08da 0x1da4013836b10a2))) (q (q (w 0x6ac38d87d70f46 0x98c421888505da 0x199c43c87a51042 0x1e94410880d054a) (w 0x21bc6268996804f 0x108401388430c36 0x2bc3a640278cce 0xa7462241ab9702)) (q (w 0xaf433380db1232 0x18aa0e0c0270922 0x1a8c350843f0856 0x124615e831d0532) (w 0x150c46841c18382 0x704410861b84c6 0x220e0c02710ce 0x7060e08851004e)))))) (q (q (q (q (q (w 0xa72315c0db0539 0x210a14ec0db057a 0x12ec22b81c11352 0x9c004885110f2) (w 0x5dc19f40278cce 0xc4402f82f51156 0x20cc13188210383 0x11fc1b9488584ca)) (q (w 0x218a1b9c47708fa 0x5f437240d581aa 0x224601387f68dcb 0x1c8a1c3c3b9070d) (w 0x5408c47238faa 0x46600b8118802b 0x1f200bc0170185 0x30403e40c3822a))) (q (q (w 0x37606e807c8183 0x1f2088c11100f9 0x124552407d821a 0x4563048896821b) (w 0x682268c04909a1 0x12405541a18a86 0x1f562418ac08157 0xd9244dc47f0bcd)) (q (w 0x9ec2ae855b033a 0x227e484870086cb 0x2bfc3a987bf0a0d 0x199c41a82b104c6) (w 0x67a450c8371212 0x22a65c88b790412 0x15745538af10a92 0x188409580b71142)))) (q (q (q (w 0x1e2c44f8aff0506 0xac448487530f7e 0x20dc1318667106a 0x20bc469827c913f) (w 0x25042338af9151a 0x20b425a890f15aa 0x12441584570e46 0x20543a987bf0f16)) (q (w 0xac436c883115fe 0x11e41bc838484fb 0xe1606d84870a2e 0x25cc33084d51729) (w 0x1c8e15881a31382 0x2bc43a6838311a9 0x1c8c3f583851052 0x1d4c3df878b121e))) (q (q (w 0xe0e15881a30c6a 0xe1632f866308c5 0xac413e88390706 0x199c41a88150346) (w 0x9a405b828284fb 0x3d607a846a8707 0x20dc416827d1001 0x1cb4108890084fb)) (q (w 0xac4553855f1856 0x19841088b948e9b 0x1f44141828716f2 0x2f940cf48a18562) (w 0x82e108820b04fe 0x1e2c1058b3316f1 0xe0c1c287530f7e 0x2d2a105c36706d6))))) (q (q (q (q (w 0x82c2ae85491152 0x1d341b588a1017a 0xe0c3a987bf0f16 0xe1454d890f0562) (w 0x9f440089090562 0x20b441b8667106a 0x9f633b86688417 0x2e3a105c20b0cd6)) (q (w 0x2f7c28f454989da 0x5a4289451f89da 0x2423c8ac1084e 0x1e9424480db1572) (w 0x19b423a42bb8576 0x20ac004802d17ee 0xc0434b84e509ce 0x14141f880e09153))) (q (q (w 0x71c0e28a9501ba 0xa643ce80df0012 0xaec15c88a90536 0x20d441688151072) (w 0x36c3ce40e18416 0x144457143f18092 0xfc414d867108ee 0x2054070831d17ce)) (q (w 0x3861058835105a 0x1a7c19686171529 0x205437b85010d46 0x2714645420b81c2) (w 0xfc65ec87ea865b 0xd12288c4b10d45 0x2cca338c17f056e 0x20da454c19d070a)))) (q (q (q (w 0x245c3b188b98cce 0x199c5c688368ec7 0x115c3b1882906d6 0x27bc41447639056) (w 0x20ac33388370976 0x245c41948c18012 0x1fac373882d1446 0x23043bd84bb12e6)) (q (w 0x2306004882b08ae 0x231e40a862b01c1 0x244608763105d 0x25cc25d88b88ec7) (w 0x20ac3b187eb08ae 0xe2c61d47638012 0x120463f853a9183 0x12ec415890b09ea))) (q (q (w 0x12cc2408667106e 0x199c5f048c9905a 0x281c464c8c90a2a 0x12243f58829017a) (w 0x2efc40a48cd890a 0x200415e82b90fd6 0x23343b1857d0cea 0x10842c48828919b)) (q (w 0x233441988c90ec6 0xae433a47639172 0x23262ab8b9e9173 0x23963b182a91069) (w 0x260a44dc38b1135 0x1a4c27285a5018e 0x1d8c41a87eb055a 0x6b42f4848701c2)))))))) (q (q (q (q (q (q (q (w 0x226c489838b0aee 0xe2c0b388928aef 0x1243ce41679226 0x59c24385771072) (w 0x1a8a2bbc89b105a 0x20b2067c4b1019e 0x20ac23f84870f2a 0x6e459d47958092)) (q (w 0x2de439686f50376 0x11241a48b010d8e 0x2be446e836d017e 0x115c25a846708d2) (w 0x19dc4e982a90a86 0x20d43a987bf0f16 0x384144882d0ec6 0x2ef44d2894e8893))) (q (q (w 0x20b422488370962 0x1e543de80491056 0x11d435584768893 0x11263ca844909fa) (w 0x9f2315c2b70c55 0x28fc143427d8ec6 0x9a41a4824f0b6a 0x25cc33284b3097a)) (q (w 0x6fc41580bd08ae 0x1fac2a1827d106e 0x20bc3df878b0c56 0x93e40a847f0aee) (w 0x93c15188c705cd 0x93e23f8763106a 0x20dc0df88d11055 0x20bc2a189d304fa)))) (q (q (q (w 0x93c144847f0aee 0x2bec5a78568837f 0x19944548459111a 0x274c2a18a4100ae) (w 0x20b4070828911ca 0x1e2c2248839037e 0x20bc1cb87530f7e 0x10541fb41bf8aee)) (q (w 0x287c48e809d03aa 0x18d448485431602 0x6dc4c181510f16 0xac440a89d3116a) (w 0x158c2c38763106a 0x161a127c1bf0ec6 0xb9e0df87630ac6 0x27a434b83c50245))) (q (q (w 0x1acc161871509e2 0x198c133826906ce 0x1efc3c5827d0a0e 0x20e453c809d0ea6) (w 0x20ac12782890416 0x157c1f58563000a 0xb9c27085431212 0x6fc3b188350562)) (q (w 0x145c40a409d9002 0x19dc391889f0fd6 0x24241588669070a 0x20d43a987bf0f16) (w 0x15fc41988010ec6 0x2760df809d105e 0x1824375822303a1 0x6fe15b84088247))))) (q (q (q (q (w 0x1a7c2d584230961 0x28f2105c60b0d42 0x239a127c2630552 0x98c5e2427d8c06) (w 0xf8c1f842c38552 0x11bc22b812f1056 0x2fc41a881508d6 0x1d8c04e882906d6)) (q (w 0x98c5bb846e85cf 0x3821f5c0bf0552 0x20a41b583eb05ce 0x3863b18835013a) (w 0x19a2173c4830c55 0x2f402043eb8ec6 0xfb41f3846f0746 0x67456886b912fa))) (q (q (w 0x157c4ad81a3034a 0x190a1f8c36b0cbe 0xfb41f28365154e 0x2e44537436580a6) (w 0x1d3440043e592fa 0x19dc0d285610b8a 0x2db423580b706ca 0xfac1b583f108ce)) (q (w 0x20a43b1883501c2 0x1e2c3df8753013a 0x11ac05b836507ca 0xdac1f8846716da) (w 0x1e2c04e882901c2 0x2e0a04ec7530f7e 0x15821b2c9250c06 0xf964be8381034a)))) (q (q (q (w 0x1ed41f5cc9f0a01 0x31e40af811887ef 0x10540af8014882b 0x1126308807a882b) (w 0x11162bf84450ca5 0x1844329841d13f5 0x15862dd87f488df 0x20442b4c2af0ff5)) (q (w 0x158415784e28aef 0xc6c00745778aee 0x1dec28645878632 0x245c3d689b703a6) (w 0xa9415883b502ca 0x17162bb8c4d1022 0x26dc0e984910a19 0x12462dd884083a7))) (q (q (w 0x245c0e9c7ad03a5 0xac40b282a5076a 0x17142bb8c4d09c6 0x1f4c19688648a1b) (w 0x24fa2bbc5bb0b9a 0x16ec42d45c5891a 0xf1c38380668c07 0x111c16784f7158a)) (q (w 0x16ec2e680a6859f 0xe441c980388c57 0x9b613682d08073 0xe4c06f80c501b9) (w 0x97432a42d18722 0x372321c50b001e 0x2fc2355c50b064a 0x2f5432147078642)))))) (q (q (q (q (q (w 0x16ec43247238a16 0x195452e86328f17 0x19dc25383ae8f2b 0x10bc05e8138894f) (w 0x11fc30184c30a3a 0x158423e847909ca 0x15fc1c58517008e 0x37c35541399206)) (q (w 0x15fc1c5899d0272 0x12e209cc4911206 0x158225cc579038e 0xeba2bcc4e3001a) (w 0x300c2b888f31452 0x37c30883b10bd2 0x1aae33b89030a16 0x17a42b889ff0541))) (q (q (w 0x18441d8850b01be 0x13fc23e86771206 0x142c06f86ab0c06 0x30d400745719206) (w 0x14b627f84fb0a5a 0x1584355c1a313e5 0xae415b81ad02ca 0x4e414d82a109c6)) (q (w 0x1aac0b2479d8cee 0x138c2b081ad0572 0x19dc21f8c030536 0x23dc1d746ab8272) (w 0x161c18e85050762 0x14b4301879d0602 0x16d433b847d08f2 0x2d4315452d9206)))) (q (q (q (w 0x9440b683448f3b 0xa5c01f81db01d2 0x138c28681ad052a 0x31c06d85610af6) (w 0x15c409c86770a5a 0xc9406e84b882db 0x13fc0074295933e 0x2fdc0b6429789f6)) (q (w 0x12e406f86aa8973 0x496092862a8a5b 0x1a5c07483e70292 0xfc07383a1120a) (w 0x15f42b0816509c6 0x31c16880db0546 0x3c1508299044e 0x240c33b852d0b9e))) (q (q (w 0x5b41c983790272 0x103409241498972 0xe840748b2b07ce 0x594271803f01ce) (w 0x36c151857d0ac2 0xa6411380c705a2 0x19dc2e7800f0542 0xe4c1bc81391206)) (q (w 0x39e0a484b902da 0xfc0ed8bed0741 0x49421f8560824b 0xa6c15189030b6a) (w 0x4e406f82a1035a 0x138c2b783790ae2 0x12e407380df0542 0xa429c40e782da))))) (q (q (q (q (w 0x39c1d886a90512 0xa62b886770972 0x2e433f81291295 0x173421640b985da) (w 0x1bc27588db0d26 0x1e7c594406f80da 0x34402c860281cf 0x327c1d784e5085e)) (q (w 0x19dc2da804917e2 0x22aa02cc9030c2a 0x1eac5a4817f057e 0x34612e8c35089a) (w 0x180c344806f0c55 0x279c185809d01a2 0xed42e585b50d2e 0x1244271866b0052))) (q (q (w 0x1641d882270afe 0x382092c6771206 0x12fc068867f05d2 0x139c278862b0c06) (w 0xa42e585b509de 0xec411389030cd6 0x386092867700b2 0xf6c23b85310951)) (q (w 0x1134068813b02b6 0x3460418087186a 0x1bc094c24f0c55 0xebc068860309da) (w 0xec409284e501c2 0xed42e585b500b2 0x19dc271866b0052 0x89c481857f0922)))) (q (q (q (w 0x12c2dd80e680b3 0x240c31a84ed0c56 0x1be48286970b96 0x12c17488ad01cd) (w 0x255c1358bc50c56 0xc4c18f83b1120a 0x18d411380590602 0xa41da85630b96)) (q (w 0x16633b89030a1a 0x127424d8355000d 0xba40c480cd02a6 0xb34547828f0cf2) (w 0x404039826b0592 0x5141978049075e 0xc0433b83b50b96 0x1e2e6876512ae))) (q (q (w 0x101405382e901fd 0x12419083af001e 0x173418085cb0cee 0x1cc59483b080e7) (w 0x1f4c0038a8f0366 0x255c13585bb0f3e 0xa41da85630c6a 0x138c33b850d00b2)) (q (w 0x2e9a003c3011206 0xe4c167407384c6 0x13c452083af0c06 0xa41da89030b6a) (w 0x1cc07340cd8cee 0xed42b186350fa6 0xc0434b80cd0052 0xec418a850b001e))))))) (q (q (q (q (w 0x143402c80070892 0x1e2dd89030cee 0x15fc068c4a70921 0x29043ce40e19206) (w 0x1e7c58740ff8b96 0xd542088591078a 0x19fc090849d0936 0xb5a092c04b097e)) (q (w 0x19ac0898c9d05be 0xed44f38957000e 0x19dc02483b10052 0x10144ac413981c2) (w 0x1e7c3e98139001e 0x1a4c03985630c6a 0x143402c86970616 0x38402483b11206))) (q (q (w 0x16ec33b8029076a 0xc0c12d89568273 0x158c31a814501ce 0x1241d88073000e) (w 0xed4481850d01c2 0x4e427286770052 0x4a2003c5bb0fa6 0x142c0078405019a)) (q (w 0xec40398139000e 0x143402c80e10092 0xa41da85cb1206 0x24d406240078cee) (w 0x16628583250186 0x112c36e83f9095d 0x16416b8b490ca6 0x240c00387230a16)))) (w 0x598b6a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17047486523),(2,136355080093915),(3,8634125692211230089325),(4,16711991515),(5,1062978720179380399),(6,4899282969),(7,13825851550),(8,140204444336302),(9,17114800363),(10,981874339568910491),(11,13087506581),(13,1053942375946723382),(14,3758383124),(19,136905305038960),(20,1053969318679650413),(21,1400997),(22,127558852534455),(23,3758432263),(27,9372026982012914884704),(28,8892375605648502759575),(29,131954818351216),(30,572019281593327689),(32,145138219417609),(33,145140366901257),(34,15906611389),(35,1245321),(36,2089179),(40,53879828267049),(42,2515256503451195987853398637674500),(43,69825901371471),(44,4746655841748339953799617267572845),(45,1053939631262097570),(46,16711901371),(47,139100973129898),(51,13691617436),(55,579394326392507699997461430318),(57,69822746910767),(58,14942214005766452543494),(59,1071986469458370723),(60,572025878663094352),(61,17114710203),(62,873801142919995547),(63,1080992568059838500),(64,13289119903),(68,2545817330752501710854),(69,8633932013241286017178),(74,10940022933),(75,1148531167496429742),(76,113262516822174),(77,1121524415823077435),(78,1523770),(81,1117005970104868984),(83,579387977797812130688010534940),(84,1269909),(85,77078356133926475786576055),(86,8855491107653075984456),(88,66522869604371),(89,139653010636896),(90,8523595823),(92,562990088347426841),(96,873787398689071253),(97,986394983572717723),(100,68727060881449),(101,8781695141206379839646),(103,140201558392935),(104,1053962172994920557),(105,873798943896707223),(106,1144052858850623581),(107,8120639528),(110,106664910143639),(122,45083332485140),(123,9372081028507381202968),(125,1024029),(126,56826413176181623748255826),(127,4746398321807423055859557706686492),(129,15121510078609214046209153087049875460),(134,140203772371034),(136,873801142920011931),(138,1085496718316355740),(139,75264155572030333658783794),(140,981891931754954907),(142,5570330645),(145,8892389116999288438955),(146,38882454452764881159576024800242679837),(153,1058450378654703791),(154,104465953955995),(159,140202632241335),(163,127558852796623),(165,1270064574820999191),(167,307032101584110996091390001156),(171,927843789497966747),(172,103365905473687),(174,1085490117354021023),(176,72846488539942471228522669),(177,1139543212648267995),(178,1135043461243666541),(179,127558852739273),(181,140203236507835),(183,100065961246871),(185,8523669551),(186,32989107134483),(187,131953275027627),(192,1008894837821505688),(197,16107167803),(198,1342132618984276011),(199,8302034752697594912969),(200,139100771770522),(203,140203504943279),(204,100065759141929),(205,66524614680598),(207,64469099436978589752428320864226902020),(208,62129655570511),(211,436900847076130893),(212,188181697009966716149051817988),(213,616562148430563644430633861161),(215,126457461932231),(216,9372081028507381792864),(220,62129319567395),(223,1013413282533736601),(224,1139542659670933687),(225,1085498367919587501),(228,100067236438178),(229,126455515504802),(230,128657893761120),(231,126456656478375),(232,102266125508775),(233,136902620930201),(236,14462675234789779685392),(240,6174433300),(242,737844302162181460226912567322),(243,1085491220154228889),(244,1053952276450648122),(246,8855446071660761366586),(247,139653412798572),(249,136352864600133),(250,8781713157804248031390),(256,14462675240287337824262),(259,69826169856070),(261,1148550411970240615),(263,62129588273231),(266,12396716465226540220488),(267,1144037465285394558),(270,130304879992992),(271,100067236470951),(272,1085498367583838409),(273,1085498367852478637),(274,69826572542026),(276,62129655570479),(278,981886981737644122),(279,1342104577746755623),(281,8389533793),(283,571987942156083236),(288,9371999958214516793416),(292,1148531167496462510),(297,569483248557709473859642834972),(298,1369121227842879528),(299,1369155862660497452),(300,8707782039930974535836),(304,1080967277011370144),(310,58829375463459),(311,68723436617753),(312,8892344074404938490016),(317,1769969080590188548),(318,572013784102199369),(329,62128984006692),(330,8781695141207990649015),(331,15101321390),(334,1121520016770392217),(335,999917878357901465),(341,139652607492179),(346,1076484020496883872),(349,1144051209583648921),(353,69827108986911),(357,9150598474942318559408),(361,6577414199),(371,15100993689),(376,138553499271261),(383,9335137992517120098464),(386,69825901060143),(387,69825498406943),(391,15033425979),(401,1058448729051619482),(404,1144046262452551806),(406,21104029989325219710870354255985819652),(414,67706856507945140240998552),(420,3984960606077253189638),(423,45084607799346),(425,1468225710895726663),(428,918838790138970266),(429,17115291237433247915540746219387142148),(430,139654687867004),(432,131949918642217),(433,14647012062340782800900),(434,69825901379663),(439,8302030243598664433840),(440,8892249482318209876124),(441,8486515705882168803478),(442,13691822274),(443,139651399745662),(447,1468216364308684866),(448,14315182367881767813124),(449,3758391315),(450,5570494500),(451,76776087785532471244718177),(452,129208120205519),(458,1490718417781882920),(460,69827377897575),(462,17114603703),(466,136904298455190),(467,122059818082454),(469,138551887888453),(470,981884784526180388),(471,1135035763588440154),(472,1144052859521712237),(474,1135035761172521014),(476,9372081016405639307359),(488,136904768757913),(495,172879228499638258845803380607088704225286),(497,544981188671119380),(498,117269973809090645259845636),(501,9408924974859541012688),(504,3062488294402820194308),(507,77077913394049359506178201),(512,50583038042137),(513,2292182183949005777313539297427460),(515,127006881996971),(516,1013413282600845465),(517,62129655504975),(518,8523489359),(522,119857237680279),(527,136904701575369),(528,16711999689),(532,1040455223880523926),(538,876589),(539,136905304801392),(540,508967237542584389),(542,14315105791298295660616),(543,12282224793),(546,8892402629997193978057),(548,140203907670203),(552,1008921229322191048),(553,1080978823360118984),(554,1139541563380555949),(558,53882177077267),(559,441403895404011557),(561,53879828267044),(567,9408924974860010840271),(573,1085470876840091808),(584,1053952272356974664),(587,68725584314441),(591,4685936918816266256390),(598,1080992568865448047),(600,140201558532199),(615,56628607336484),(616,1139539913777832141),(618,299615645683275196378770358276),(623,1139543211910054061),(624,7248601129),(625,128651249950760),(633,237713202851774099552966148102),(640,140202833862830),(643,2515288684753101992688961135443972),(645,132507192058014),(646,138554169466937),(648,140202632396903),(651,127007083389081),(655,69825498677279),(656,57430913200153467630092368),(658,831929559901807478700528697376),(659,139650460008499),(665,9335137992517120368824),(676,572010485164269593),(681,59929558401074),(688,1053925884077907992),(692,1134990677303042089),(693,16712007833),(694,918837140133249183),(699,38884584145392182098724916701253648388),(700,1053925884077908041),(706,8892402629447505420493),(707,13825990839),(708,68727060791369),(714,68727597391913),(715,1085496718383702214),(716,90069069184355891866329122),(722,9150625515234061910166),(724,113262516986030),(738,8892344074403931488409),(739,1080994218401947820),(740,8389533741),(743,1040440927611838622),(746,927846538142900386),(750,1139543212849496237),(751,1076489519061647518),(752,1071985916682657967),(753,131407411994782),(754,9371999915327724838936),(755,1044962122244227270),(762,132507192090782),(763,1486237360290619461),(768,1044962122244227267),(769,1053965466496508000),(770,1058449279075770522),(781,6912958519),(784,3691282457),(788,122060287697055),(789,579393721339162456438645964828),(790,9371999958216127406176),(791,140202699505838),(792,14647084125979920089092),(801,8892393620598915973278),(813,1080973869248684123),(823,1148550412104220859),(824,1013414382045364377),(825,8781708644858772078762),(836,68725987065885),(837,32989107339305),(840,9372085504062481956884),(844,572017632325787710),(846,136904835915913),(851,140203907596463),(854,106663500783767),(855,14499438098204019703812),(856,130857387499686),(857,14647012050793696116740),(858,14794631044877875544068),(859,15089787958356128956422),(862,3252489),(863,129208120107174),(864,1013414382380908701),(865,14610163604140780027908),(866,1053968765165641822),(867,14942204997467551956996),(868,3186987),(869,14351918195407746891782),(870,314465787518850522659967598598),(871,14610172612439680614406),(872,3219755),(873,3219787),(874,10201006085),(875,129758144356522),(876,7584178217),(877,68727060693040),(878,123159329726664),(879,3219739),(882,72543851202621598749753501),(883,17114800353),(884,5503524889),(885,1085496718383702182),(886,3252519),(887,1144042955796766823),(888,1085497268139057319),(891,140203907276975),(892,932356736383549611),(896,66524480462884),(897,193137688850243785514731831302),(899,1148550411634589855),(900,1013431976714698909),(902,3252551),(904,3187019),(905,1085498917607956667),(907,17114685623),(908,1013430876397707417),(909,1024045),(912,1053944575775555645),(913,8892393620598916128926),(914,140202632396974),(915,995399983871516829),(916,140203907621054),(917,8389402701),(918,2515296122368746694291070814126084),(919,12482666536),(921,119856968712247),(922,119858982486106),(923,227803939328038019636633059332),(924,8389533756),(925,1139541013624758459),(926,109963377836086),(928,14630412328),(929,139104127639708),(930,140204712616106),(932,139103053766828),(934,20605488383549778781570027985783881732),(935,12214804485),(936,123710024827006),(938,16980213949),(939,139104396091548),(941,123709957996697),(943,132507057873052),(945,16711630906),(947,139103322218685),(949,8389533713),(951,139103322218668),(953,51683221266458),(955,83568387235880),(957,17114800252),(958,32989308715044),(960,8855513644349353476263),(962,103366643802266),(964,130857655943341),(965,1053968765031391334),(966,68723436617769),(967,72543851211630997027774617),(968,9298240007917838893258),(969,66524413272105),(970,628946386445522133719029514414),(971,1135035763991068765),(972,32989308715028),(976,1080994768224657582),(978,136904701304985),(980,139104060407995),(981,918837140133372064),(982,1638537),(983,1085496717511090332),(984,8634112177563251892320),(988,122060287893705),(992,1080992568462647392),(994,1121500773437669529),(996,981897980142665818),(998,17114734799),(999,139104395952301),(1000,66523205230612),(1002,123709957791897),(1004,1080987620124197023),(1006,17114685647),(1008,123159933067357),(1009,68723436503066),(1010,17114685615),(1086,17114710241),(1089,1076482920313839767),(1090,1139542659469017139),(1091,1144024264971354194),(1092,14462598659850004201478),(1093,6912884791),(1094,255040736181485135105280311300),(1095,1080990366620844114),(1096,136905304703000),(1098,69826370822199),(1099,1085498367852232860),(1100,1548453),(1102,8892402629444485013660),(1104,20105973024031469129814798368340230148),(1105,14351864145614343290884),(1106,117572721930475793989894150),(1107,14499483139698522718212),(1108,458787),(1109,103366643876015),(1111,102265051635863),(1112,8523620411),(1113,1144028117624897718),(1114,3800308533151081578537),(1115,103366643671194),(1116,136904768684215),(1117,123155503644693),(1118,140203907596495),(1119,123709890977964),(1120,1040455223679320265),(1121,9371954918371161129135),(1122,1135039063197196380),(1124,445907495031341106),(1125,62129789820970),(1126,136905372418106),(1127,132507124949193),(1128,6577414194),(1129,7584145453),(1130,6577266724),(1131,30239321522196),(1132,32989308592153),(1134,58830784970802),(1135,69826572410959),(1136,68723436617748),(1137,6912770084),(1140,68725987041340),(1141,819738701239828534),(1142,69826572509246),(1143,1062978717293699247),(1146,128651249950725),(1147,69825498669118),(1148,14966317118),(1149,6174687261),(1150,508960090515644448),(1152,59930027982904),(1153,131957099831405),(1154,8523472958),(1156,12482723877),(1157,123709756735638),(1158,14966317166),(1159,6510231581),(1161,130857454854345),(1162,140203236507855),(1163,136905372541081),(1164,102816686727318),(1165,69826572509222),(1166,6912786470),(1167,7382818886),(1168,69826572509254),(1169,1884165),(1171,68723637968922),(1173,14899396679),(1174,8389533788),(1175,1117005968963780728),(1177,1121528813467713737),(1178,132506722296015),(1179,9187491977381039751304),(1180,9187564045975026213039),(1181,16040058974),(1182,172882053737965714429857608114666477846534),(1183,8892344074404938457248),(1184,6174613540),(1186,8120508433),(1187,17114579127),(1188,2693476858882863341588),(1192,17114579143),(1195,1053944575775580218),(1197,7248560201),(1198,68727060914268),(1199,15705358435),(1201,99740549577822354195202114),(1202,1148554258247311480),(1203,999919527357005975),(1204,9298280541961470312472),(1205,103366643761215),(1206,6913015815),(1207,8389492833),(1209,6174687257),(1210,1058448727709048926),(1211,114906549305452),(1212,17114710199),(1213,32439351353369),(1214,14315015698961427202052),(1215,114905475432540),(1216,139651399532613),(1217,30790016876566),(1218,7584178244),(1221,876621),(1223,9335137999664952705249),(1224,69826169856038),(1227,7248633929),(1229,7248633892),(1230,1044962120432017571),(1232,12818833502),(1233,69826572542046),(1235,103907607330852),(1236,6174687305),(1238,15905603620),(1239,30789681356820),(1240,6912770089),(1241,32989107265556),(1242,12684599388),(1243,123707340300424),(1244,6577340471),(1245,8302039257394988941488),(1246,508960090515800137),(1247,495452590436704297),(1248,30789681315865),(1249,9408852909016816779440),(1251,130857655943277),(1252,69826572509278),(1253,11031495253841127014404),(1254,53332622417945),(1256,8389361723),(1257,12483739699),(1260,15905824860),(1261,1062978718233223341),(1263,1121500773102256288),(1265,131953610391664),(1267,69825297080375),(1268,69826169856094),(1269,9150666055327894012102),(1270,7584178212),(1271,6174761033),(1274,7248601156),(1275,6912884786),(1276,17114734767),(1278,140203907309743),(1282,119860189937733),(1283,6174613524),(1284,68727060840521),(1285,140203505017054),(1286,855786745148768419),(1288,7181393970),(1289,7248633924),(1290,563012083211133008),(1292,17114652847),(1294,571990141984759834),(1296,123156108107928),(1297,68727060832347),(1299,1058450378654703779),(1300,69826371133531),(1301,855787295844065431),(1302,1148547113099706558),(1304,130857454854215),(1305,855787295844130979),(1307,68727060914236),(1308,7248511044),(1309,1071983718196240559),(1312,69825498374175),(1313,499930348655099951),(1314,8389402653),(1315,17114603710),(1317,17114579103),(1318,8892344075504718553248),(1319,122608164495519),(1320,8855491099960185708638),(1322,1062978720179642575),(1323,508967238280912973),(1324,752135226389880882),(1325,71939646596686239668559922),(1328,138554169589859),(1329,119860459299015),(1330,15704342565),(1334,8634085152667758051421),(1338,69826572066863),(1340,69825901322319),(1343,104465886920761),(1344,4464440855001540362265),(1346,100065759666233),(1347,2292152470062705267505270049783812),(1349,8560293671679284551816),(1351,279255616248537126),(1352,12214804537),(1353,69826572542014),(1355,30789681356825),(1356,6107578445),(1357,6510231629),(1360,151098332143503642042877495923767377002502),(1361,6577340475),(1363,7248314409),(1365,37387153735700),(1367,571989592027619350),(1368,6510305300),(1370,727939572774482331711354249224),(1371,14499577742229806120964),(1378,1085498367919390893),(1379,1080992565644075062),(1381,72543851211628798138712224),(1382,10200875029),(1384,1751945887061426180),(1385,6174760985),(1386,6510305305),(1387,12752183449),(1388,16040845439),(1389,139102851629146),(1390,1040435979876753583),(1391,32989308715049),(1392,495454789460140074),(1394,130857387450534),(1395,360328106927792153),(1396,8389484580),(1397,3959881757),(1398,136355146301539),(1399,9187523498183606435976),(1400,7248355364),(1401,69825498677327),(1402,5503524884),(1404,753683),(1405,1769960285570908164),(1406,16118471590744972842036195098447888388),(1407,7583932457),(1408,56628607336493),(1409,1135035763991224380),(1411,113261980008599),(1412,7010609527556127703207),(1414,13355565159),(1416,8389402683),(1418,69826572116015),(1419,3959717917),(1420,1121528812863561912),(1421,32988704612377),(1422,66524480495657),(1423,111064164892867),(1424,138551888117884),(1425,9150639029325103300719),(1426,1085497268139327661),(1428,2576143350272859703850055873200134),(1430,8389492827),(1433,671779),(1434,130857723322411),(1435,32439351451673),(1436,2271830445472209030954462866440196),(1438,265743167696117780),(1439,53332622811168),(1443,15905357865),(1444,13691756731),(1448,136905171460297),(1449,8389533755),(1452,68723436494873),(1453,75264524574546076341141640),(1455,1139539911093215405),(1457,68725651234845),(1458,68725986779165),(1459,68727060832333),(1461,127008694321353),(1462,5503483929),(1465,7584178249),(1466,69826572148783),(1468,170849024859902946555495235588),(1469,17114579131),(1471,1139543212849717450),(1472,9187491959788853690504),(1474,102816619372694),(1476,7248355348),(1480,1751954682080706564),(1482,7248560169),(1483,8389484585),(1485,490942940676767764),(1486,132506923622601),(1491,571987942693027887),(1492,8389492795),(1494,17114603679),(1495,69826572460111),(1496,6174760980),(1497,8389533787),(1498,66524480421913),(1500,7181320242),(1501,4685725226541284319257),(1503,3691323417),(1505,8389238825),(1506,571987942693027871),(1507,8389353492),(1508,136904768757944),(1510,8389353532),(1511,6577119251),(1513,8301890620464873996441),(1516,123709756465305),(1517,102816686727321),(1518,12550856857),(1519,8523096095),(1527,1040440927007817886),(1529,1076487319434092694),(1530,1076489519061254295),(1535,139104060408012),(1536,103366643867802),(1537,12282282143),(1539,104465886920857),(1541,105015575634082),(1542,1071985917487866023),(1543,215506963595273),(1547,68727060840484),(1549,138552223965370),(1552,8892402629446632571036),(1555,463904850238169129),(1557,7181205540),(1560,9372081028507650031742),(1561,131957099724908),(1567,60480321019942),(1571,129758144225455),(1574,138554573144173),(1575,7600900822769125843102),(1577,131957099831356),(1578,9408924974858400030896),(1582,72542411928684700266545172),(1584,1144050660901601400),(1587,139653010636926),(1588,113262516879511),(1591,76775977100566077822804142),(1592,72542264336717712349085716),(1595,1116992771199557683),(1597,1080992565912658026),(1598,131953878622320),(1600,1135039062526001245),(1601,68727060594729),(1604,1080992568865447998),(1606,1058450378587398298),(1607,9372081028500267327595),(1609,16912449573),(1611,100063142305846),(1612,68723637968938),(1613,127008559980710),(1615,1148550411970019503),(1616,1080992568865448030),(1617,8634112156673470488634),(1618,1053968765165625384),(1619,8855491124145750409254),(1622,1053912138706042920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2178986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1641898935001d 0x1ba02cc903000e 0x158c286806f974e 0x255c13583030c06) (w 0x31633b8029076a 0xc0c301856300dd 0xa41da895704d6 0x164062406f8cee)) (q (w 0x1c39180490762 0x16633b85b51206 0x1e2062c46f0c85 0x97432b80cd885e) (w 0x3141d88059075e 0x1c39186030cee 0x166481850b0b6a 0x3c48180071269))) (q (q (w 0x2bcc07f405980b2 0xed427384b70d12 0x1432062c6770052 0x44c16b40e18cee) (w 0x1bc16f80e7862a 0x145402c80e10cfe 0x130c33b80c5075e 0x139425b897e80df)) (q (w 0x12438383af0ca6 0x16d433b806f0762 0x1be02c80071206 0xb5a062c5030e0d) (w 0xc0c4ab8b490212 0xec40398b290602 0x19c3cf87d3018a 0x1434226825f0b76)))) (q (q (q (w 0x1bc30186530caa 0x158c48186350b6a 0x1c33b8029076a 0x15b2037c059028a) (w 0x3160bc864b089a 0x2f1c277812b0c55 0x97c33f88bf075e 0x31429e865d0966)) (q (w 0x1a544ab84e50612 0x16d433b88950d26 0x240c2f481450b96 0x1c01483b502f2) (w 0x1bc30883b100b2 0x18aa003c6771206 0x13ac18480c5948a 0x5142e586930d2a))) (q (q (w 0x17a402c8029076a 0x240c03786110762 0x1e00386030cee 0x27f402cc5010d3d) (w 0x1c373816480df 0x107433740e18cee 0x2c4446640ff82d6 0x194c070860301fe)) (q (w 0x1c0b2857d0b6a 0x9ba070c9030cee 0x19dc01483b5054e 0x3fc1e8856081ff) (w 0x5942be8b110c06 0x3fe4818677000e 0x240c094c57d07a1 0x4e633b800702ca))))) (q (q (q (q (w 0x4ee2b080bd178d 0x1d8c02e83af0272 0x19dc003816501fe 0x1e402e83ae8273) (w 0x180c33b800702ca 0x1d8c09c86770762 0x16d4329842f01fe 0x240c00381650afa)) (q (w 0x18aa03cc67701c2 0x1a54277830901f6 0x17a42e583af0d26 0x18441d8850b028a) (w 0xa41da890300f2 0x1743b140e18cee 0x1c0b2889501ff 0x1e430883b10bd2))) (q (q (w 0x19dc01483b51206 0x1f34008400781c2 0x2bc236401193f2 0xaf422b87ad1702) (w 0x3152014c36b122e 0x120c29d4079888e 0xed2070c0d1117e 0x9344ab8671112a)) (q (w 0x1e5432a87ab0bd2 0x14070806504be 0x79c06880490762 0x19ac00385b50cee) (w 0x1952032c17f1206 0xec4007825d1276 0x12400284f909ee 0x19ac00385b50cee)))) (q (q (q (w 0x18aa070c4e51206 0x12640a68411024a 0x1a4c34b80b50ee6 0x49622b84bb0b96) (w 0x113c24683f70762 0x19dc07083af01a2 0x19427289030b6a 0x386003878a80cb)) (q (w 0x1a540aa80b90c55 0x1e542f482270d26 0x240c2e585b50caa 0x19dc1d880e106ca) (w 0x1942b0800712be 0x10bc2ac8ae68173 0x1c0c139845c8273 0x18ac025835b09e6))) (q (q (w 0x1a4c34a856502aa 0x6d409c86530bd2 0x2a040ed8183036e 0xfc2c580b904a2) (w 0x23d42e585b5072e 0x158448185150cd6 0xd944b684e300ca 0x14344af83b101c2)) (q (w 0x63a05cc0070cee 0x2ec5e383af08fe 0x2ee33b811b00ce 0x3844b688f50aed) (w 0x194a08dc00712be 0xebc2f48139800a 0x55427886950293 0x5220a9c66b0b6a)))))) (q (q (q (q (q (w 0x54c092c693024a 0x19ac2da80bb0236 0x3841b280650ac2 0x1c33b895f0762) (w 0x240c05c8491089e 0x12fc5b187028177 0x54c0da811b0096 0x1a542b389bf075e)) (q (w 0x19742f480050d26 0x113c05d825f158a 0x25b41b280b90922 0x16d433b83b109c6) (w 0x19ac070800712be 0x19409d40bb9206 0x19dc05d8049075e 0x2ee16f8bcc80cb))) (q (q (w 0x19424884fd0171 0x19ac09283b08173 0x113c33b806509ca 0x16d448180070172) (w 0x19405c844f07d6 0x18ba032c9030b6a 0x16d464f80b98a1e 0xb7c290411b9206)) (q (w 0x12c405c825d0cfe 0x139408d842f083a 0xebc25b890301c2 0x19430186770092) (w 0x4ee28880e0824b 0x49648181250f9a 0x5263448b390a45 0x1b2c264871d0a49)))) (q (q (q (w 0x15c0a484ed065a 0x49c33f414982e6 0x5245ef832d0992 0x18d42dd85cd0fa6) (w 0xe5c47a85cb1206 0x4941d880e100ae 0x25b403286030cee 0x496070800712be)) (q (w 0x12420b8a6d0a39 0xdf421883b10aca 0x1c4af867704fa 0x1c82093c60301c2) (w 0x1474217811b16f6 0x180c0248a6d0cfe 0x6f4547411b80ca 0xc0418e83b5055a))) (q (q (w 0x4ec05386170d4a 0x13a45bd895716ca 0x1241d7811b09ca 0x49c2e685cb1206) (w 0x38430186770b76 0x4ee03281250922 0x4ac271850d1291 0x15dc26481710cfe)) (q (w 0x257c4b688f509da 0xec42dd8127000e 0x19430184910276 0x52607081250cee) (w 0x148c536842f0271 0x17a42bb8bdf0a92 0xec40a486930d12 0x16d42dd81270276))))) (q (q (q (q (w 0x25b433588f51206 0x19dc03286030922 0x1c4af80e1024a 0xc0456b83b4824f) (w 0x19430186971482 0x15dc09385610cee 0x1c4af896d11ea 0x19430186890762)) (q (w 0xec413e80e10cee 0x19dc248800712be 0x46a093c0e1024a 0x34208dc1270b76) (w 0x13b406240d18092 0xdf406883b102e6 0x180c24885cb0aca 0x384092867700ca))) (q (q (w 0x31608d800712be 0x132433f812b140d 0xec40b984ed0c56 0x19430184910b96) (w 0x105c07081250cee 0x12c2032c11b018a 0x17a403286a50f9a 0x240c08d84e5018a)) (q (w 0x440b2406581c2 0x31633b890300ca 0x24cc24880290af1 0xebc27384bb0c06) (w 0x139406283b10012 0x19dc0328165000e 0x2a2c31940c59206 0x24e424589330ca6)))) (q (q (q (w 0x342488583089e 0x240c2da8561008e 0x19dc0328165000e 0xa424840d189c6) (w 0xebc25d8903122e 0x1940b280070012 0x194a014c0d10cee 0x16d434985e9019a)) (q (w 0x241d780c51206 0x19dc0328165000e 0x160c4d48490818b 0x1a3c0148603018a) (w 0xebc22b84bb1206 0x1940b280070012 0x4448140078cee 0x1940b280070762))) (q (q (w 0x13fc31440078cee 0x19612486a28053 0x1fba062c3110531 0x2d6440540cd817a) (w 0x9bc3f340d18fea 0x46e1318a1081c3 0x1a8434f83270a01 0x49e1268c68824b)) (q (w 0x4e64408c8310f5 0x4ee4288ad51121 0x19207fc00101fd 0x1c50940658a02) (w 0x48c30485ac8293 0x199c4c0813882a7 0x21b42c080491026 0x4e6024887b0dde))))))) (q (q (q (q (q (q (w 0x21ac43c85eb10e5 0x213451187b082b7 0x17ac43680490dce 0x5ae2c0815b095a) (w 0x1ec40248a23109d 0x12b40b588750dce 0x25e20b5c58102b6 0x1384433416d8bd2)) (q (w 0x1604626816b101a 0x1d8c13588d082d7 0x21bc2a585e900f6 0x12b443d804910a2) (w 0x21ec0b6882110ce 0x17ac420416d895a 0x257c5044171907e 0x5ac0b6817102b6))) (q (q (w 0x5b6377886c82b7 0x5c640986d910f5 0x60e2f68b971019 0x286405c417182e2) (w 0x56c2f4869f031f 0x256c423415b82e2 0x31340b5815b14c2 0x213c5d9886e82b7)) (q (w 0x21d20adc15b10e6 0x1743b180490316 0x60c647416b82b6 0x4e40ad804902d6) (w 0x2e209cc66702b6 0x56e350869f063e 0x213a01dc0270075 0x11e20b5c8510bda)))) (q (q (q (w 0x1e5c2c440dd81ba 0x199c462887282e3 0xabc40541838bda 0x213c02e876311c2) (w 0x21cc05e81830976 0x17b434785e50cce 0x2b41e881708307 0x12b409c85e916a2)) (q (w 0x17b40c1866710e6 0x22c0af80ca815b 0x12b409c85e90076 0xa6456e81c5015a) (w 0xae425689190622 0x317201dc0ad18fa 0x22441538263017a 0x1745e3816a8117))) (q (q (w 0x2f401d88210116 0x2b421b80ad1122 0x21ec2f4815a8077 0x56c0b6408b8076) (w 0x2b6045803b0bd2 0x19d42b9847112a1 0x199c2f4803b1862 0x17a44898139015a)) (q (w 0x204a065c0ad0272 0x1b640684139977e 0x1ec590876301c2 0xec2f483290cce) (w 0xaf421082a30116 0xdd201dc0ad0196 0x122c1de83bb06ae 0x2e041d987ac8117))))) (q (q (q (q (w 0x19c0a0813d0a82 0xd141a08c1b0436 0x2b61e882bd02fe 0x21ec49c87511265) (w 0x204c27080c90b6a 0x326210886d06ba 0xe92065c1790ad9 0x125c42b40e181b2)) (q (w 0x324424805d0556 0x56c5d4876282b7 0x26c20adc35d0b82 0x21b406488131302) (w 0xf64606875082bf 0x1bac2c2890b08ee 0xddc43a80390c12 0x179c49a86010a8a))) (q (q (w 0x57c2be81a311aa 0x32442488130902 0x1d8a01cc15b10f6 0x215a064c05d13a2) (w 0x220442480c913de 0x32601c866701aa 0x245c10b40d58842 0x2442b8a2310f6)) (q (w 0xe4064835d10c6 0xe64426403981aa 0x3561cc88548193 0x183c2d681eb1841) (w 0x20141b0882a82b7 0x8245c8819e82bf 0x68c158814f0526 0x99c5bc8466829f)))) (q (q (q (w 0x100c51c416d8cc6 0x60e219820e82e3 0x6ce17684c90d05 0x19ec1c2816d0aa5) (w 0xac457c81a30e36 0x6d613b81e082db 0xe440982b110fd 0x76e005800e838b)) (q (w 0x2be4233890f16f1 0x83e1a6834e83d7 0x1de439f85470c61 0x1f8a10bc2650cca) (w 0x1b843798107031a 0x1ac034804b042e 0x85e13286651752 0x85c05b85550509))) (q (q (w 0xb9425d8ba90cca 0xaa43dd421784ca 0x85c230828117b2 0xb941328bb50f66) (w 0x12ec3e384c30f96 0xa140d187b6842f 0x22e210dc2e504ca 0xa943dd8b810d3a)) (q (w 0x123c3db878d0546 0x86c05780bd0f66 0x1f1c10b87db0012 0x274426184bb0f96) (w 0x85e36d87d6815f 0x2eb42fa87e500b1 0x68c08e82848437 0x9942a186650e82)))))) (q (q (q (q (q (w 0x2c5c4e5411d85ca 0x151c2aa810303ca 0xb941328aa31666 0x16ec2e585cd015e) (w 0x4745e6884c8207 0xbc44e8411d85ca 0x2c6c40242498cee 0x93e17282650fde)) (q (w 0xf442be8b5310a1 0x2d4c013424f849e 0x1a0212dc3d10afa 0x1da43d184bb0206) (w 0x298a081c2e508ae 0x165c09185b30b0a 0x19942a280d10c12 0x2d4c22b81030afa))) (q (q (w 0x93c12d82650582 0x1e3456640d1823a 0x40e17282650502 0x40a068c0d10491) (w 0x2032081c2a3057a 0x4762be88911636 0x9940818b531792 0x40e068800905ca)) (q (w 0x2ea458185b502a5 0x40c17286770582 0x3440048b53023a 0x2742068c26505ca) (w 0x2d4c06886771902 0x1c408340d18206 0x1ffc15387e680e3 0x23a442841038332)))) (q (q (q (w 0xb945d485c110ba 0xc0459a8c98823b 0x1c30585b50d42 0x12408e81539752) (w 0x54c3f28c52823b 0x54c629419985ca 0x2eb4007415385ca 0x54c127c7dd0493)) (q (w 0x93a08ec11d0332 0x6320a9c4fd032e 0x53464c892700e2 0x118405b8665020e) (w 0xb9433f8ba904ca 0x1bd40f284bb01f6 0x2ccc35a86c70dc6 0x8405782650e36))) (q (q (w 0x19fc0968ba907da 0x163c172828505ca 0x11841328ba9000e 0x99417282850cfe) (w 0x2be15880d680e3 0x155433284610501 0x1c4172867f1752 0x203c2ca80d704ca)) (q (w 0x1c603881a301a2 0x1962083c47f1181 0x4b60bc85350bea 0x2fd20c6ca7504a9) (w 0x1e943d940df81be 0x65e15282af0f76 0x17040ccc36b154d 0x199c3eb87c30fbe))))) (q (q (q (q (w 0x1f6a0f2c57d0b02 0x7960f2824f928a 0x1a3409b88b70245 0xfbc007875500ce) (w 0x194c111823b0832 0x17442d685ab0caa 0x199c3ed41238c12 0x7943754223928a)) (q (w 0x24404681d683cb 0x75e0f281ad0346 0x85a09ac1350829 0x1f7c048809303ae) (w 0x1c33d41d78446 0x1ecc05e80ea83cb 0x1f5c01d863c81d7 0xee0eb80910126))) (q (q (w 0xec2be856b01d5 0x23404785bb032e 0x1ac0258069014e 0x75c026806d009e) (w 0x12e33387de8077 0x1eca01dc24f0076 0x26a43e1891712e6 0x243e384570976)) (q (w 0x1dac3eb403b8076 0x1edc127804b0076 0x12e47c853c8077 0x192026c07d00cd) (w 0x13e03789fd0c2e 0x21c4032c57f0245 0x199c2a1854510d2 0x1ae26b816280d3)))) (q (q (q (w 0xbd4036caa31069 0x1d540358adb08ae 0x2a8a034c0690cce 0x2b6c22b88690a86) (w 0xbd441a875500d6 0x26a4422406b8cce 0x2c943a4406f8966 0x1ba046c667000a)) (q (w 0x1ac3468adb08ae 0x582037c6670ba2 0x1426b874909a6 0x1744035868d00de) (w 0x364079406b8cce 0x7ec00787f9012a 0x97419c833b001a 0xbf41e483ef0cb2))) (q (q (w 0x211417a875505f6 0x1eb4333880f0b5a 0x19430485d10b56 0x2b145c281d080df) (w 0x24bc1e9841901a6 0x90c3fc81c9087e 0x298c2bd800d0326 0x19440785ad108a)) (q (w 0x1bc34683f30cce 0x23e2e886090b56 0x1d2426984511589 0x1a341f9808f14aa) (w 0x19430485ab00de 0x5641d340658ba2 0x234250825f001e 0x1d2426c87af02b6)))))))) (q (q (q (q (q (q (q (w 0x19403580690d1a 0x2042fa406f8ba2 0x4b422786590686 0x1a4346825f09be) (w 0x2062e8806500d6 0x1dbc42f84e70931 0x2b6c53184570102 0x1a3425983bf00de)) (q (w 0x1ac034820b10fe 0x19433388690ba2 0x10fc4b987f880df 0x2044dc88228103) (w 0x150c56d84570966 0x16ac2fa88690d1a 0x194035806900de 0xe9a040c5d10cce))) (q (q (w 0x234073815d12ce 0x16c42fa80810e92 0x1a4346806f0b56 0x1be2e8806500d6) (w 0x28c16b8b1f0221 0x18342fa806d03f2 0x2b6c2d585b108ae 0x1bc26883f307fa)) (q (w 0x1ac2a180690d1a 0x1744333806510d2 0x4241e6806680cb 0x1a60fc81f10222) (w 0xd601980351239 0xa42035c6f70171 0x1e1c1318783054a 0x1e6c01980310f4a)))) (q (q (q (w 0xabc0174031806a 0xc63c180310efe 0xc43d382b1005d 0x1a9c007402f8f06) (w 0xce0bf85c48063 0x166201ac23b02ed 0x199450e82cd040a 0x1d405280a10dea)) (q (w 0x2e9c5e284171542 0x22544f38303155e 0x1b601d802f04d6 0x25aa018c7cd0061) (w 0x328434b800f03ee 0x1be27284ff09f6 0x722040c6bf0bbd 0x144c33980830032))) (q (q (w 0x87a00cc5b30846 0x20d200cc019080e 0xeac2af408398ee 0xec4be408d94c2) (w 0x24601d88a6811f 0x1b1a049c03b0d85 0xec35a40958076 0xbc01d80748143)) (q (w 0xbc01d86b680eb 0xec01786ca8147 0xbc01d86ce814b 0xbc01d8888814f) (w 0x39e01788a281a7 0x1aba075c02f0d65 0xec55040f3805e 0xbc5434123805e))))) (q (q (q (q (w 0xbc01d8afc82b7 0x586017827a82bb 0x2b420b1c03b156d 0xbc57d4177805e) (w 0x74601d81d8832f 0x2220ebc02f0401 0x127a044c02f0076 0x24f20ecc03b005e)) (q (w 0x22320fdc02f0076 0xec45242018076 0xbc5c84205805e 0xec01787368417) (w 0xec01784f2842f 0xec01783488447 0x15601d80548477 0x1cb20cfc03b033d))) (q (q (w 0xec0d4424f8076 0x95601d85068353 0x96e017803b16f1 0x1352137c03b0701) (w 0xf7a139c02f0076 0xcb213bc02f0076 0x1c0a13dc03b005e 0x228213ec02f0076)) (q (w 0x1d32142c03b005e 0xec366428f8076 0xec1f24291805e 0xbc01d83f0854f) (w 0xec017814e8557 0xec0178170829f 0xbc01d816c82e3 0xbc01d81ea82db)))) (q (q (q (w 0xbe01783628077 0x29a0f5c0e7011d 0xa9441142ad81d6 0x952164ca91101e) (w 0x17f43b242cf8b7a 0x2b2a168c7750ec2 0x18ea174c4750726 0x29421e430994ea)) (q (w 0x25e19580968617 0x23a190c6d301a5 0xc841e243258e22 0xc9e38680a68643) (w 0x2c64428841f0191 0x3441d82b9090a 0x199c42a82bb0fde 0x3628a8039100a))) (q (q (w 0x2154178892d10a1 0x15f42b587348193 0xaec267884c8577 0x98c0d182a50192) (w 0x14540068819100a 0x3263358ada801b 0x17e4069400d801a 0xcae36c88048653)) (q (w 0x2154196cb971009 0x20ea197c84f0192 0xe64426811715e2 0x170440c82a504c6) (w 0x20140d1803910a2 0x1f1208bc0c910aa 0x45c180873502fe 0x300208bc00d1096)))))) (q (q (q (q (q (w 0xae448c8311026a 0x3a08bc117026b 0x1964223844d0196 0x68c0db81d48197) (w 0x201409a8819054a 0xd0415d884c8683 0x3442580cb04a2 0xd0215dc117026a)) (q (w 0x5e4426834304a2 0xcbc2fa8609062a 0xd06006884b022e 0xd0415d83130265) (w 0xf443994133865e 0x16d4270884d0afa 0x45c09a88190266 0x45e006884b100a))) (q (q (w 0xc4c19885f50195 0x32e5a485d3062a 0x277c1a282bd0759 0x68c32c85f502f2) (w 0x4ce2e9844d100a 0x9fa15dc6491791 0xd060d18263054a 0x9740e580c51031)) (q (w 0x161444e857d0682 0x32c09983390576 0x212c16f832f100a 0x45c1798b49001a) (w 0x32c39c88508197 0x45c16f80c910aa 0x1fbc247829c8193 0xd0440c868b055e)))) (q (q (q (w 0x994402800d1096 0x19ac56d885505ca 0xcba006c0c90ec6 0x26da009c00d0026) (w 0xac44d740c98f5a 0x2dc05f81ea8197 0x4ce36880d2822f 0x220f5c243043d)) (q (w 0xee44de4107820e 0x204210fc86105e2 0x23440064243977e 0x1dec43580090a86) (w 0x90c3fd42bb84c6 0xaec4124243904a 0x1d8c04d86748577 0x90c3bd8881057a))) (q (q (w 0x6ac423409b8576 0x211c10f82bd0f5a 0x90c15288790ef6 0x26e04d805d104a) (w 0xaf404d857d0ce9 0x26e40882bb0486 0x26e04d84890485 0x22e20d5c77b01fd)) (q (w 0xa6210fc09b0902 0xe2423a85870b9e 0x2433684f50052 0x6ac10f809b0572) (w 0x1fea014cc93011a 0x3422b83ab16da 0x26c0e9877b0052 0x23605a80d28053))))) (q (q (q (q (w 0x4d204dc11105ad 0xa1c41b81ab85be 0x1dec00684571546 0xd9c08b829d0ad2) (w 0x2ccc47188d315fe 0x12143b8886b0a86 0x2044083800d08ae 0xa43bd8c9310f2)) (q (w 0xa20e9c0290842 0x27dc435421f8842 0x74c4128263043e 0xa4083800d08ae) (w 0x13ec3dc41078ef6 0x107c004838683a7 0x1dec242810710c2 0x25cc4b441078052))) (q (q (w 0x3422b81070052 0x36004877b05e2 0x204464988d71049 0x122c3fd80bd1172) (w 0x41c2c1800d122e 0x1bca006c21f0052 0x199c006402981d6 0x41e3bb8802801b)) (q (w 0x12ec22b89a91079 0x1740688762843f 0x87e10f80130487 0x31448c842b1105) (w 0x1ee03d82b9027e 0x87c2c184851171 0xa764dc881a827f 0x150c0098457027e)))) (q (q (q (w 0x160c0b3800910b2 0x87a09fc21f090a 0x1ec3b141678842 0x21742e0868105ca) (w 0x115c14e87e1027e 0x21640d880130a86 0x4fc33b81670012 0x130c4b980f680f7)) (q (w 0x9a07bc67708ae 0x2400980f71766 0x222c47540f7922e 0x2400984570986) (w 0x108407b807b0842 0x25cc3f9413f80f6 0x4c22b84c3027e 0x1ec21080f70012))) (q (q (w 0x4fe36f80d281ef 0x16ba0b3ca230cb5 0x1bc436e81c90326 0x16d430486eb0ca6) (w 0x59c2be867b03ca 0x3fc00980f70986 0x27bc120416780f6 0x19ec1df89c68327)) (q (w 0x115c26181930932 0x1ec27386930bd2 0x3fc00981670072 0x47c08240f781ee) (w 0x8cc09d40ff813e 0x1ec588876300ba 0x4c05d813480f7 0x3dc068876300ba))))))) (q (q (q (q (q (q (w 0x792008c07b0022 0x1ee02e80130976 0x105464683230395 0x4d414d829905e6) (w 0x56205dc2b90622 0x22ac637800f0f42 0x3441d2800e81a3 0x122c37386751156)) (q (w 0xe4037847681a3 0x1752037c0110dce 0x181416b82db03e2 0x34415e806f02de) (w 0x12ec03d80bb136a 0x122c0e9805d0026 0x44245841f0022 0x3c1ff893880bb))) (q (q (w 0x13fc5ad806f8116 0x160c0e98933008e 0x122c02e8917089e 0x62c01c405d8022) (w 0x1743b180110dce 0x13fc0378aee80bb 0x245c499804709f6 0x4402e8583089e)) (q (w 0x1be4dc873c80bb 0x27445e681ab0ec5 0x250203dc0130976 0x1564233408b8346) (w 0x82c03740bb9382 0x23c0d18283016e 0x98c05d87470fce 0x172c03d81030e7a)))) (q (q (q (w 0x12ec07d871b165a 0x174121801308ae 0x245d9801280df 0x2b2004c06f004e) (w 0x15ea013c48f05ba 0x101c01381270132 0x2a427d8473001e 0x1f645c082e901f2)) (q (w 0x19dc3d6848f02fe 0x44037800900ba 0x4a4004c06f057a 0x24da013c01100de) (w 0x1bc02e87ad091e 0x5c356407b8022 0x4f40e78245032a 0x97420483451132))) (q (q (w 0x1d6a00bc17f01b6 0x5c007844709f6 0x9c03d82bd1702 0x1743d6806f01c2) (w 0x1c52004c0110012 0x2f43fa401181d6 0x9e6568808802f 0x1600281c30e91)) (q (w 0x17643281d9109d 0xc3c65189a10e4d 0x17f442684e7008a 0x137431684d900ba) (w 0x11634784ad0eae 0x45c2a8854d10c9 0x119c234820f06d2 0x22d440f406f8cbe))))) (q (q (q (q (w 0x1bc468407b8bfa 0x1a3c168807b109a 0x1ee2ee876e80df 0x309a04cc44f127e) (w 0xadc1a1881f0602 0x1dbc17f875504be 0x5fc25685fd09b6 0x16d44af895a8153)) (q (w 0x904054827117fe 0x1a3c0bf84830132 0x2e52054c4ad0bd2 0x1d5434685b512be) (w 0x5fc2418270815b 0xbd465188b10c5a 0x12b434785db0d1a 0x18b2056cca5015a))) (q (q (w 0xbd426d8ca31162 0xea05dc68f0eaa 0x17421a88a9070a 0x329416882b10346) (w 0x199c591868f0c5a 0x17a402280050966 0xee2568667015a 0x2074180826300dd)) (q (w 0xadc12083430152 0x32940ff825f0546 0x120c3b782ff0132 0x1405d803b02fe) (w 0x199c05684b3008a 0x1625685e90d1e 0xa1201dc0750df5 0x68c262828f08ca)))) (q (q (q (w 0x267430080dc808b 0x77202ec38b0afe 0x17200fc01f0046 0x265c427405d88fe) (w 0x23a037c5b50ba2 0xa1c13380e705d6 0xacc05e89c10162 0x9d4464866480eb)) (q (w 0x2f4159846908d6 0x5d40c380e68133 0x172404780990502 0x11a426684cb0566) (w 0x1d642358367017a 0x2660098853017a 0x1d6404c836700e9 0x11ac23484cd0996))) (q (q (w 0x1d60098853017a 0x3204cc45711b9 0x189c12440098012 0x3a006c87d0c4a) (w 0x2bcc13e40a983ee 0xbc33240ad8a3e 0x25a017c3670aae 0x6a204bc6a3117a)) (q (w 0x212a05dc63b0872 0x6140f140d192de 0x1b2438885f70b42 0x15142f883e9011e) (w 0x17044ae8ae91426 0x13e027885681bb 0x2f6c070c0711055 0x1fbc15488190546)))))) (q (q (q (q (q (w 0x3ae00988530566 0x256a07bc17d0ebd 0x5b2003c545000e 0x14cc259885501f6) (w 0x214c3ac853f0a7a 0x201419b83350026 0x140434b885681f3 0x8fc18080f909ca)) (q (w 0x2a4c3d0884e81f3 0x21f442b40fb90a2 0xc0407c80fb0207 0x84c3b740f9847e) (w 0x5ac42a868d0b5a 0x190431f85b50b82 0x20aa07dc25110a2 0x263c18a88550b2a))) (q (q (w 0x19443278805001e 0x4c42980fb088e 0x3e42178331047e 0x3e611f805910ae) (w 0x213202cc31f00b1 0xdac2da89f513d6 0x20ec549884f0b56 0x110c20c841b10a2)) (q (w 0x15ea093c013088e 0xa340d685750752 0xc4c2d4412984c6 0x114c094884c826b) (w 0x2012094c63511da 0x1bc34684b30116 0x1a32037c44f1076 0x2142045c4db07f6)))) (q (q (q (w 0x1be045812900de 0x66c08f813f0295 0x28745e28b75120a 0x1d5422688510502) (w 0x4d4415806f05be 0x49c2c3881904c6 0x215c180801310a6 0x136c025406f80b2)) (q (w 0x12e18087550666 0x1a3429e817d0e85 0x1dbc22a815e824f 0x1a5c42784e5024e) (w 0xc0402586351526 0x12e037805910ae 0x1ec3ab88f90e11 0x1bc02588510cb2))) (q (q (w 0x16442b80f90602 0x2f1452182908097 0x1a54188881904c6 0x145432c85b5045a) (w 0x12c42a80f90602 0xa42037c05910ae 0x17ec40c8263178a 0x2d4c41586950622)) (q (w 0x214442a83010a2a 0x164025885700de 0x1064220879080df 0x20ac34a813502d6) (w 0x2154180863516a6 0x1bc02c88570096 0x111c09a80e080b3 0x2154037805910a2))))) (q (q (q (q (w 0xac4402404b8096 0x4c429804b00b3 0x5f45af80668097 0x3ec36c8343109e) (w 0x215c0af82f50116 0x18d4025880512f2 0x3ec165406f885e 0x4c025815f05ea)) (q (w 0x215c31a842f00de 0x494415406f90fa 0x22e0378855023a 0x22c42b806f01a9) (w 0x12c07d834281ab 0xb7c42b842f0c6a 0x1bc42a808b0cfa 0xf6408c82d881f3))) (q (q (w 0x19c3c481f10832 0x11041fd81da81f7 0x3e40be817901f6 0x12c2e0867d05be) (w 0x1bc42a8b531056 0x285206ac0d5109a 0x18d406a884f02d6 0x22c42b8855085e)) (q (w 0xc941e1406f80de 0x167c2a783e1081e 0x75c31c408b8b3a 0x8c452b80d58122) (w 0x2a4c4d182ed0116 0x5ac2e48a3712ba 0x1d6442785b90206 0xc2406a408b8c6a)))) (q (q (q (w 0x1d64349869514ae 0x1d43e8817681ab 0xd45e987ef019a 0xb0c40c82d5100a) (w 0x18d43ac808f014a 0x1d616f801310a6 0x1d407ccbc31009 0x19ec06a85f90bf6)) (q (w 0x1be402640758cfa 0x7c4034800f0792 0x170403a404d83ee 0x1a60258b531056) (w 0x1ce203ac1530115 0x1724034408b85da 0x1a603a88570116 0x11543b78297024d))) (q (q (w 0x1bc02582f50bc2 0x215c0af806910aa 0x213a034c63510fa 0x214a034c0690656) (w 0x1d5a037c01300b2 0x1d603d868d0e12 0x263c5ff865106dd 0x193c360408b889a)) (q (w 0x3ee03a808b0eae 0x176c29e833b0cb1 0x3ec3aa84db089a 0x20ac58e880481f7) (w 0x4c42982df05ea 0x15145ca88048207 0x1a342da85d1109e 0x40c034885100f6))))))))) (q (q (q (q (q (q (q (q (w 0x14bc32783428233 0x3ec08181190116 0x22e025806910a2 0x240414384650abd) (w 0x201433f867d0346 0xb7c045885501d6 0x11ec07b86588207 0xf2444b40f784ba)) (q (w 0x1d7c0078ac500ce 0x2144227817d02f2 0x1342d5411980d2 0x6dc40c8c01023b) (w 0x194c16a857f109a 0x19844644125944e 0x1574553867b0253 0x9440ea81250b6a))) (q (q (w 0x213c07b81190686 0x68c0388b971056 0x3ac025844f100a 0x1a4428808b10aa) (w 0x66440240698206 0x3de034883b0b6a 0x289c2d5804d05ad 0x40c07b811985aa)) (q (w 0x215402580711056 0x1c427404b8116 0x1a441d804b000f 0x88a025c08b10aa) (w 0x1a4c34a8155046a 0x30fc2b2837d009e 0x17a428a80711056 0x2134427854b0096)))) (q (q (q (w 0x1a602586110c16 0x150c0b983650445 0x1a045c69502aa 0x1a4c045884d0c12) (w 0x17a428a806910ae 0x29345ff40078096 0x22a44c5821680d3 0x12cc3b781ff06d6)) (q (w 0x2b7c402408b8eb2 0x1a3416f82f51056 0x213c00388550116 0x214c02c804b0c12) (w 0x68c46a40078026 0x1c4268543100a 0x1fbc0df8818800f 0x17a41c28973137e))) (q (q (w 0x4c42982b10096 0x15fc42685430346 0x1dbc17d825f0cba 0x20ec402844f0966) (w 0x23644154059800e 0x1c6416f82f50fde 0x201422780590d1a 0x14da02cc0071076)) (q (w 0x17a423f804f121a 0x1c41d844f0096 0x16442a80711056 0x25cc3318a96809f) (w 0x214c40282b10fde 0x1a4c42b40598026 0x79c24683f709ca 0x20ec227804b0bd2))))) (q (q (q (q (w 0x13c2598059000e 0x3a027c9d9000f 0x14f412681690856 0x1d5426e817d0686) (w 0x191432385db0eae 0x22e49d804a80b3 0x22c42b86190a01 0x27d2045c04b09ca)) (q (w 0x19f42ae884d08be 0x5e43af850b12be 0x12cc045853d0e12 0x191402c8855009e) (w 0x1e02580070b6a 0x172433e82ed01a9 0x214402585e90cf6 0xc04549404f800e))) (q (q (w 0x1dbc3a1821d109e 0x22e003885109ba 0x17a404589770a79 0x215400388510096) (w 0x632045c5b5009e 0x102c0aa822b0076 0x268c54984350c76 0x5f43a1884f0db2)) (q (w 0x214402585e90116 0x16d40278855000e 0x276c21281348077 0x1dbc36c884f16be) (w 0x20140af82f50d1a 0xec00388510096 0x21542e0804e8077 0xee00388510076)))) (q (q (q (w 0x3601d800d10ad 0x68411483950bed 0x16dc4c2859b0c76 0x213a027c8d30db2) (w 0x17a4086804f02a6 0x213401d88570096 0x360038851001a 0x2134427854b009d)) (q (w 0x17a428086270c46 0x3400388510096 0x12c56c800c800f 0x305a003c00710ae) (w 0x68c04780b10416 0x524427400d8e36 0x12e2e080d08077 0x2e2018ca4b0061))) (q (q (w 0x2252018c03113f2 0x2c3423e404f840a 0x12e003804a8117 0x346025803110a1) (w 0x1fbc074803f1009 0x544291821517ba 0x2f7c38f86971032 0x9ec04884ed1482)) (q (w 0x291402b872b0e36 0x1d6402580d110ae 0x38400380eb1096 0x15c1938352807f) (w 0x15944f48305060e 0x12e2fe854b0cca 0x60c0ce801112c5 0xc4428807f0bd6)))))) (q (q (q (q (q (w 0x116422d804b10ae 0x163c41582650eb2 0x99433280071096 0x33a008c5431056) (w 0x4025c7dd0fca 0x1c008884f1056 0x9cc0b18c0e8023 0x6940ce81710746)) (q (w 0x10ec46a89f50346 0x11aa03fc36b0a86 0x85c08b84c50556 0xe8c1cf83e706f6) (w 0x6740d2895b06d6 0xaaa067c54311aa 0xacc5b680d192f6 0x68c1b580cf0082))) (q (q (w 0x119a020c54311aa 0x1ae435d817702c6 0x23540d2819d0082 0x214c2a1882b0eb2) (w 0xdac003884b0026 0x293c49540118022 0x16ac2f485f5123e 0xb5409b804d082a)) (q (w 0x1744513868d05ae 0x215c17a89e9109e 0xfc42a80110062 0xf0c36981d08083) (w 0x81c61f823506a2 0x17f434a8ae10b46 0x1c42584eb109e 0x17a404540cf90ae)))) (q (q (q (w 0x13409b85ab082a 0x33c2e88a270d1a 0xb5c16a81df0a86 0xbd4018804109ca) (w 0x10601f88550022 0x146c0f08b9b0c71 0x33415980e50a32 0x11f424380c70fde)) (q (w 0x248441d837908ea 0x4c429875900fe 0x13942f980071096 0x215c4e4885710a2) (w 0x12e02088510096 0x2dec05c82470e89 0x804332408b8d42 0x13b411a827d04c6))) (q (q (w 0x215c4d18c8900ae 0x152c2f58c3f0116 0x104428804b109e 0x4416085630eb2) (w 0xfc42a80071096 0x243c580815c807f 0x6f44d084ed0402 0x98c154828d0376)) (q (w 0x4d442b8819080a 0xfc18083170622 0x1c42587590022 0x1afa008c01310a6) (w 0xfe180813514b2 0xb5408881f70f91 0x202020ca2705ae 0x260c0d6857b1456))))) (q (q (q (q (w 0x12e154847d018e 0x12c1c983910081 0x214c13182a9007e 0xbd4008884d0026) (w 0x26cc28c81b48097 0x33406380e50196 0x20143f782b10b4a 0x214c025881917ba)) (q (w 0x1c42584e50026 0x20aa040c011109a 0x282c42b8081061e 0x1394008884d000e) (w 0x286448a87248103 0x10d4487825a8117 0xe142af83831152 0x1d6440285450346))) (q (q (w 0x33e42780071096 0xd0a040c06f0102 0xc4402f82f5006a 0x20ac5ee81911442) (w 0x44426808b0002 0x2a6c02240d5800e 0x32c331826903c2 0x2f7406a8635019a)) (q (w 0x1d6440280011056 0x22c33b80071096 0x4c4298011109a 0x20ac02580ce808b) (w 0x1bc022881913ce 0x213404588570102 0xbd452740458022 0x215c31a815f0097)))) (q (q (q (w 0x444268045031e 0x644098834280df 0x16ac00c87430622 0x10ac2118c9b0f42) (w 0x213c03785130726 0x20140af82f50db2 0x63c42b80070c6a 0x66008884d008a)) (q (w 0x20ac18a82f50231 0x2dfc21180010f92 0x63c00386090ba2 0x2144008884d008a) (w 0x12c415406f8032 0x1140c780070002 0x157a025c011109a 0x2e542da8445140a))) (q (q (w 0x144c28588050346 0x1bc42785450096 0x63c003801910a2 0x66008884d008a) (w 0x63c00c80871185 0x444268007008a 0x2ec2f780dc8033 0x213c01d8b97086a)) (q (w 0x21442e081b30bc2 0x212c3ac882b0892 0x89c003801910aa 0x213405c8627063e) (w 0x6442a80710022 0x2e5c00686068077 0x20645ee88050fde 0x24439880d31482))))))) (q (q (q (q (q (q (w 0x1cac522882b012a 0x1a4c11c80710e36 0x214c42587590d2e 0x4c003801910aa) (w 0x144c20280458022 0x1394003803b10ae 0xb7c57280408097 0xc340ea8701035a)) (q (w 0x17e437d870504ae 0x1a4c02280950bd2 0x1a5c11b871b148a 0x213c01d88570e56) (w 0x20ac4028b970346 0x212c429875900e2 0x21540758011109a 0x139400980070032))) (q (q (w 0x12c0b48145010a 0x215c5d7808c8077 0x28b2020c0071096 0x131c28e4045862e) (w 0x1d64020815b0122 0x2d42e4884b148a 0x1c00c885510ae 0x2ad400680428083)) (q (w 0x18dc40286bd0dda 0x2cfc29188fd0126 0x2d40208a4117be 0x291442b87590d26) (w 0x3ac00885c91096 0x2154009800710a6 0x343f740418032 0x2c5440c8bdd100a)))) (q (q (q (w 0x20ac3ac809101a6 0x17245d78a4500e2 0x6442a801310a6 0x104425885709da) (w 0x1c4258b67000e 0x2152006c01910aa 0x2062009c01901f2 0x34c0268c0100e6)) (q (w 0x16ac2d6809103f2 0x2bcc2da821105be 0x1d6428f867b0cfe 0x18244258a4510ae) (w 0x20ac022800d10a2 0x215400380eb00e2 0x44426803b0032 0x6400382f10026))) (q (q (w 0x1c196884e800f 0x48a003c01910aa 0x2414135806d0006 0x9fc095826e8007) (w 0x360d18b950196 0x20d2008c03910fd 0x302c16c40138ec6 0x4cc0f1401983d6)) (q (w 0xee02480068073 0x16b2020c18f0115 0x242c54043823a 0x126004858c808b) (w 0x1fe2025c00910d1 0x24249406d8012 0x1c6004884480df 0x21da040c0090cd1))))) (q (q (q (q (w 0x2441140858012 0x22e00482be810f 0x1db2046c00910e1 0x2442f40938012) (w 0x2ee004880e812b 0x3182066c00913d5 0x244b240cf8012 0x376004816481ab)) (q (w 0x2bb2070c00903e5 0x242d240e58012 0x20e004808281d3 0x2c8a075c0090591) (w 0x12a400340098012 0x35e06b80ba81ef 0x13207cc74f0125 0x184c110404d83f2))) (q (q (w 0x43612587808207 0x96a088c6130889 0x8408b4119804a 0x4760a08726822f) (w 0x212031c0630dc9 0xaa4039412398e2 0x7e00f819e80e7 0x1a092c3cf000d)) (q (w 0xf1c003413187ae 0x4ee28280068267 0x1a09ec3d5000d 0x13d4003413f89a6) (w 0x51627b80068283 0x1a0a4c4f9000d 0x135c003414b8a12 0x5661e5800682a3)))) (q (q (q (w 0x1a089c113000d 0x128c003410f821e 0x42e085800682b7 0x1a0afc4a5000d) (w 0x30c003416389b2 0x59625580068187 0x52003c4af000d 0x1dc0214015892a)) (q (w 0x23446e804a8087 0x1ae035809682cf 0x1c3c07981b90145 0x21204bc37f0e16) (w 0xc4051c08d0b6e 0x5ae262840082d3 0x157a0b6cad500d9 0x4ec007417181c2))) (q (q (w 0x5a400041738296 0x60e0d180ba82eb 0x4d40c3c11305ad 0x5c446781110a16) (w 0x15142da82f50306 0x3740ba8013011a 0x53434d41118146 0x1dcc2c8809f020a)) (q (w 0x28437184570932 0x24c2348773023e 0x4427385bf0b7a 0x44404a84b508ae) (w 0x4160ba808d02d2 0x8044c8411182ce 0x13b434d411f8126 0x25434c8095023e)))))) (q (q (q (q (q (w 0x414004804b011a 0x2608881690022 0x58c0a88a2106e1 0x1ea45ee81910622) (w 0x28c004808705ea 0x4c082804b0132 0x16d404680dd02ea 0x604076847c8013)) (q (w 0x30c19f8343071a 0x964506825f001e 0xac089815b00ce 0x17c16b816302a2) (w 0xc04076c2f50f52 0x41402580990012 0x4c04680a30b6a 0x19a004c0dd02ea))) (q (q (w 0x28cc02d409982a2 0xb5406288ab067e 0x25cc036405b8622 0x98c043805b056e) (w 0x198c17a87a90966 0x3740ba80130012 0xefc07b40098b6a 0x2660b18098818b)) (q (w 0x301a01cc2310071 0x251c18e8979021a 0x4362c98894820b 0x43608680310021) (w 0x97c03c80d51385 0x4203cc68d0ede 0xb7c0478079009e 0xb3416381210202)))) (q (q (q (w 0x16f404985b5021a 0x1ca4008404f8b7e 0x13e02783010606 0x55c07d861506e5) (w 0xccc0ac8133115e 0x50403480f702ca 0x4fc3468bff05fa 0x21c04685b5009e)) (q (w 0x2405180830026 0x3944dc404f81ba 0x20e22b8079810e 0x16d406e813f0f51) (w 0x13e041804f0012 0x168c11781890051 0x116c22c80f7077e 0x5240b240298cbe))) (q (q (w 0x92c32c40838226 0x29fc3cc409384ba 0x1d54009844d0126 0x1b405e82df05ea) (w 0x24e18c825d0ce2 0x97404989bb0d19 0xd0a049c2970632 0x1ec12f842b0b0e)) (q (w 0x1a343b7852b0a52 0x16d404980dc81ab 0x372049c009009e 0x24223861300f6) (w 0x4063b380dc80f7 0x197423f850b0089 0xccc19d853701f6 0x1d54034844d02f2))))) (q (q (q (q (w 0x24c00485b501ba 0x2a8a022c0090202 0x1ec02580938a96 0xd0c18885870026) (w 0x115c0278045011a 0x3743b7825f027e 0x2b4c036404f8012 0x37409f804f02fe)) (q (w 0x372004c0090966 0x1142da80090d1a 0x116583829a8013 0x11f415081c7052d) (w 0x11656e8044809f 0x1ee2598bb1027d 0x1502004c0090145 0x13b404b40a38ede))) (q (q (w 0x272422c845b0826 0x25e2f985650cca 0x3da06ec9d30cc9 0x51407b4101824a) (w 0x4f42d5410d827a 0x30409880068223 0x58c08786050286 0x3842ad400782f6)) (q (w 0x38609f868c8183 0x19a08fc297053d 0x442090c5ab024a 0x17ec19441118c3a) (w 0x3c5a4809a8267 0x4f40988125026a 0x26e00580770b56 0x1bfa08fc483023d)))) (q (q (q (w 0x131426082ef0142 0x4d40c3800e8143 0xbd404d800b0c3a 0x4d40af83588137) (w 0x3da0a1c1f113b6 0x26e4043413d827a 0x2427080ba829b 0x1c20abc04b0b1e)) (q (w 0x329c43d4159932e 0xe601c88ca82b7 0x57e40b801b1041 0x17b420581550071) (w 0x3da01cc9a31526 0x296a0b3c141027e 0x1d0c09041698092 0x5c622b8a988243))) (q (q (w 0x594092810f00cd 0x5d63b7814102ce 0x7dc007838f0199 0xb54084807d0b4e) (w 0x1d0c39d8a2705ae 0xb5412681f480fb 0x7c4089800f0186 0x59409e813105ee)) (q (w 0x4fc0b381750282 0x2ccc21a80388187 0x5ee4548038827b 0xc2a0c1c547022d) (w 0x18e44c2840d06da 0x62614b8b6a830f 0x27d20a2c145001d 0x294048826f06da)))))))) (q (q (q (q (q (q (w 0x1764061409181a6 0x28ec0c440c382ea 0x37c21441758716 0x187c14b418982ea) (w 0x20a0bac1750312 0x5140b24083827e 0x1d5c343810f0f0a 0x45a041c083027e)) (q (w 0x1ec23381ff06ce 0x23ea0a2c4b30ede 0x23a0c4c457097a 0x62408c418d886a) (w 0x99c13484350abe 0x68c22b85451772 0x17602e80c0831f 0x2aaa060c1a5022d))) (q (q (w 0x8601280210046 0x594011c78502e5 0x4840b182f9021e 0x99413e402588aa) (w 0x1a5404b828b046a 0x246c2a184ed09d6 0x544080407f80fe 0x31c07180e8812f)) (q (w 0x632074caaf0006 0x3fc3b941019316 0x9e461540ff88d2 0x1994134811908d6) (w 0x10d42a288a902ee 0x115c07f418d8202 0x64e26081a681ff 0x22a4332819701a5)))) (q (q (q (w 0x19a02bc54300ae 0x65604b816502c6 0x2d453c834b0641 0x7ec0c984670932) (w 0x64e27384570a3e 0x8ec40e4199896a 0x19941318269158e 0x98c0c6881e8337)) (q (w 0x27b20cfc0f9033b 0x62c0d0cc7b1212 0x2ffc0858742834f 0x6a60a4809702ca) (w 0x1a3416b81090e85 0xa420d5c2f5062a 0x6b65ba8bc50606 0x1a320d8c9a70d19))) (q (q (w 0x203417a81a3135a 0x15145dc82651066 0x4f62db813c8367 0x1a3440585b51729) (w 0x99409e883105ea 0xadc00b41b58cc2 0x69c40581c10196 0x139406241a79772)) (q (w 0x1fda062c9a3044a 0x2ee444282b712e6 0x6ce43781b30966 0x23a0dcc6c10e85) (w 0x149c3c986650416 0x204a0ddc7751072 0x4fc08641bd8db2 0x4040978122821b))))) (q (q (q (q (w 0x10d40bb8217022e 0x210c1b588a91316 0x115c22c814116d6 0x21bc07582631772) (w 0x61a0dfc7691042 0x17b42db8b73162a 0x61a0e0c831102a 0x207c563801b0bda)) (q (w 0x17a421481688037 0x2abc44a826b018e 0x7045ba801b0606 0x6e52884e50a2a) (w 0x21045c4878f002d 0x3145b585b507ea 0x4fc0b3814101c2 0xbc1c140c785ea))) (q (q (w 0x2940538161054e 0xb0c58a866501a6 0x207c07580f9033e 0x237c0b8813d0312) (w 0xbe0df82c1018e 0x2ee440f82c30035 0x6fc075802f13a6 0xbe22b80c68037)) (q (w 0x2dac0af81ad03d1 0xbc52884e508ae 0x3ac28a801b0cc6 0x834177401b837e) (w 0x19dc05b83830502 0xa41718122814f 0x45c047813f0282 0x11644c580e702b6)))) (q (q (q (w 0x2f3c45481a508ae 0x3ac13184631772 0x257c3b4882110de 0x207a047c01b095a) (w 0x23c160813d1372 0x257c06e801b12be 0x8642e340c78036 0x115c0b380e105aa)) (q (w 0x31440f40dd85ea 0x115c0e0813f035a 0x3224180815501ba 0x3ac06386630d8a) (w 0x6e00d808f0a2a 0x21ec047c1bd10e9 0x15200dc01b018f 0x10d450383e3025e))) (q (q (w 0x1fdc42180bd1316 0x115c0a087d516d6 0x1da428a86770366 0x2cf4014405590de) (w 0x5dc0ad81170202 0x4fc0a0898b086a 0x198c22b84591152 0x15425680af0366)) (q (w 0xa600d876910de 0x8c410182c504ed 0x268c4658bb9030a 0x27b44c282251526) (w 0x2bd442040558bda 0x1f545b580e7802e 0x5140da41018282 0x4040b88b33034e)))))) (q (q (q (q (w 0xacc068410180aa 0x1d9441887f51082 0x50406287d516d6 0x40422b802f027e) (w 0x11a413984e0805f 0x2f7400b87f51016 0x1544328aa31062 0xacc4bd809080ab)) (q (w 0x274469830506ca 0x1f5406e88650fea 0x5041808155018a 0x115c6508c89027e) (w 0xbc4af892300aa 0x6e063801b0052 0x2dac2298755024d 0x59c0a0810d024a))) (q (q (w 0x2242ad4029827e 0xbd434685b50aba 0xbe33289d304d2 0x289c2f08bef0199) (w 0x1fa202ac5e305ea 0x15401f88170dd2 0x115c07580630906 0x1a343a181ab0052)) (q (w 0x8f43d5403f85ea 0xfc5b586b1052e 0x178c3a185d702fa 0xfe17a81ab0d1a) (w 0x15615380b70415 0x272031c36b15ea 0x198401f80898316 0x22a40c48145005e)))) (w 0xa4075845702e2 0x7f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047486523),(1,314470319957642904091991719960),(2,9335106470063943704687),(3,76473228907119483609620570),(4,15704457325),(5,1062978720179380399),(6,960678044660903980065777590276),(7,13825851550),(8,17046683768),(9,12483231802),(10,734173611150237787),(11,128653061865493),(12,6936818044911876325530),(13,9372085532107277607033),(14,3758383124),(15,960664442732611145860378755096),(16,458757),(17,1004406083547250778),(18,1139541563380555866),(19,1053968765165486120),(20,9335133494415722291290),(21,1400997),(22,127558852534455),(23,9335043393277190094876),(24,2089201),(25,1085491220020011161),(26,16107577515),(27,9372026982012914884704),(28,38387564223372722176360482),(29,2089050),(30,572019281593327689),(31,76473413586253597011001471),(32,2089191),(33,1071986469458370715),(34,1040444776372437175),(35,1245321),(36,16108036296),(37,15436021862),(38,1058457525413044379),(39,8523409180834374541462),(40,53879828267049),(42,34155807201750825631391748),(43,314467903397262245895289946116),(44,1139543212916842721),(45,1053945679448572087),(46,72846304040953991115145314),(47,139100973129898),(49,34155807228776824462082052),(50,139104396075128),(51,13691617436),(52,76473450484242045321576608),(53,17114734775),(54,10201530392),(55,123159866572952),(56,13422755912),(57,69827108986927),(58,76473450493249244576219324),(59,1071986469458370723),(60,128655075246162),(61,139103322218516),(62,626470204172394460707215098043),(63,314473344153989545605641003012),(64,252),(65,9335137999114458325082),(66,16107110512),(67,12214796342),(68,16107651199),(69,12416630936),(70,15704457322),(71,139653681234033),(73,58830784970811),(74,15033368672),(75,1139539913240846426),(76,139103053381722),(77,9335115480017212498010),(78,1523770),(80,37480279495272108411682820),(81,9335065929974407332000),(82,213860246470686),(83,95514474063296569903644691),(84,1058459174680486046),(85,77078356133926475786576055),(86,38386973855480580177051694),(87,991289),(88,66522869604371),(89,139653010636896),(90,8523595823),(92,17114587310),(93,983080),(96,342309858047180821),(97,1139539913442025562),(100,123708481396889),(101,66523809259540),(102,1080994767956410566),(103,139654084378744),(105,215509513912350),(106,76473450484242045388423351),(107,466984),(111,1076489519061459095),(112,1139540463197847642),(114,15704457315),(115,1053952274168889426),(116,38386002187724428737210439561160089630),(117,1491001),(118,76473450484241493418008666),(121,1769950939722170372),(122,45083332485140),(123,122060556288090),(124,1490949),(125,9335137999664214425790),(126,56826413176181623748255826),(127,10404387046520802197534),(129,132506654990537),(130,1148549862079783065),(131,109961363996712),(133,87421711769690),(134,1139539913442189402),(135,102814874558554),(136,1062978720179544154),(137,102815008776282),(138,1085496718316355740),(140,310772565826306066),(141,7181393975),(142,121508787085469),(143,123708883976345),(144,9335124487212507562074),(146,129206375243866),(147,76473229073771915504124092),(148,54432067264568),(150,72846488553453821007102113),(152,129206240960602),(153,1765480880501809182),(154,13825990843),(156,139646432895001),(157,14966972506),(159,139103322218586),(160,15101321306),(161,584378731088990583481997566042),(162,9335065932714729898018),(163,127558852796623),(164,123710024704090),(165,14966579290),(166,100063611994194),(167,1382810917751375450865148953783548316934619140),(168,139103053652058),(169,17114685665),(171,15436021867),(172,109959216726123),(174,240183943372144890457931087876),(176,216060678782980),(177,139103053258842),(178,122060555894874),(179,139103322062938),(181,53331817111577),(182,83570937569371),(183,100065961246871),(184,745549),(185,14966702170),(186,1058472921126215863),(189,38387564223372722176458796),(192,1008894837821505688),(193,445898147504603157),(196,745501),(197,16107167803),(198,58827630411780),(199,7181393961),(200,139100771770522),(201,4685977456161118191707),(202,9335110969266799853658),(203,216059605172228),(204,572018732441542747),(205,72544183289032222983208988),(206,8633895912417999945732),(208,8855491099956494606394),(212,9335110970919288561754),(213,1139539913106481311),(215,126457461932231),(216,9335115471759130116132),(220,76473302905785853870047408),(221,5152192591107766248408474653523986),(226,17046683705),(228,100067236438178),(229,126455515504802),(230,128657893761120),(240,6174433300),(245,12215214247),(246,8855446071660761366586),(247,139653412798572),(259,69826169856070),(267,3394543220520586067972),(269,140203907703009),(285,59380540342290),(295,307042983687591149205452980228),(297,569483248557709473859642834972),(298,307042075775525145591914201092),(304,1080967277011370144),(310,58829375463459),(311,1747458785141817348),(313,4464621032525229400068),(329,62128984006692),(330,8781695141207990649015),(331,15101321390),(342,23576488659887275137712132),(346,1076484020496883872),(353,69827108986911),(359,307042076919223278161906401284),(361,6577414199),(371,15100993689),(383,9335137992517120098464),(387,69825498406943),(414,67706856507945140240998552),(432,131949918642217),(441,8486515705882168803478),(443,139651399745662),(447,1468216364308684866),(449,3758391315),(450,5570494500),(462,17114603703),(518,8523489359),(538,876589),(554,1139541563380555949),(561,53879828267044),(573,1085470876840091808),(615,56628607336484),(624,7248601129),(645,132507192058014),(651,127007083389081),(655,69825498677279),(659,139650460008499),(681,59929558401074),(707,13825990839),(753,131407411994782),(762,132507192090782),(781,6912958519),(784,3691282457),(824,1013414382045364377),(840,9372085504062481956884),(856,130857387499686),(863,129208120107174),(874,10201006085),(875,129758144356522),(876,7584178217),(879,3219739),(896,66524480462884),(905,1085498917607956667),(907,17114685623),(914,140202632396974),(919,12482666536),(929,139104127639708),(939,139104396091548),(947,139103322218685),(951,139103322218668),(953,51683221266458),(958,32989308715044),(967,72543851211630997027774617),(969,66524413272105),(980,139104060407995),(992,1080992568462647392),(999,139104395952301),(1006,17114685647),(1010,17114685615),(1090,1139542659469017139),(1091,1144024264971354194),(1093,6912884791),(1095,1080990366620844114),(1098,69826370822199),(1108,458787),(1113,1144028117624897718),(1117,123155503644693),(1125,62129789820970),(1127,132507124949193),(1128,6577414194),(1135,69826572410959),(1143,1062978717293699247),(1147,69825498669118),(1156,12482723877),(1159,6510231581),(1165,69826572509222),(1169,1884165),(1178,132506722296015),(1199,15705358435),(1209,6174687257),(1210,1058448727709048926),(1221,876621),(1229,7248633892),(1241,32989107265556),(1246,508960090515800137),(1248,30789681315865),(1252,69826572509278),(1254,53332622417945),(1257,12483739699),(1265,131953610391664),(1267,69825297080375),(1275,6912884786),(1296,123156108107928),(1299,1058450378654703779),(1300,69826371133531),(1304,130857454854215),(1305,855787295844130979),(1308,7248511044),(1312,69825498374175),(1315,17114603710),(1330,15704342565),(1346,100065759666233),(1357,6510231629),(1361,6577340475),(1363,7248314409),(1365,37387153735700),(1368,6510305300),(1386,6510305305),(1397,3959881757),(1400,7248355364),(1401,69825498677327),(1404,753683),(1407,7583932457),(1408,56628607336493),(1412,7010609527556127703207),(1418,69826572116015),(1433,671779),(1435,32439351451673),(1443,15905357865),(1455,1139539911093215405),(1466,69826572148783),(1471,1139543212849717450),(1482,7248560169),(1486,132506923622601),(1495,69826572460111),(1501,4685725226541284319257),(1503,3691323417),(1506,571987942693027871),(1518,12550856857),(1529,1076487319434092694),(1535,139104060408012),(1537,12282282143),(1539,104465886920857),(1561,131957099724908),(1571,129758144225455),(1575,7600900822769125843102),(1587,139653010636926),(1598,131953878622320),(1611,100063142305846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2178986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13e14a80df009d 0x27417a807d0d19 0xa8c454818b028a 0x5c40278393008a) (w 0x5d4024802d08ae 0xb600d8029007e 0x4c43c7816f06e5 0x5040868165024a)) (q (w 0xe0a01fc13f02ce 0x34c1298161034a 0x150c40e8b150586 0x22a40c48145005e) (w 0x115c0b8888f11be 0xbe0758923007e 0x222022c1ab0151 0xd40dc404f8186))) (q (q (w 0xbd4188805f0d1a 0xd842a18808806b 0x51401a809d1546 0x115c02781711666) (w 0xb400d802f009e 0x9fc578814e805b 0x204c0d183830c42 0xb0417a868d0b6a)) (q (w 0x98c43d87750cee 0x3ac0c48171104e 0xbe016801b0052 0x204a027c05508d5) (w 0x13c0948af90376 0x2ccc3328145005e 0x98c22b887b0eea 0x3ac0c48171104e)))) (q (q (q (w 0xbe016801b0052 0xbc173817506ed 0x209a017c02d0036 0x150c00d803f05a6) (w 0x13e016802f10da 0x2bac4fb845b0475 0x1a3441c85270b6a 0x2f403d8691006a)) (q (w 0x13c17381c50ffa 0x6c016802f10da 0x20cc22b80928037 0x112016c86f10ce) (w 0x4d45af805f0ede 0x110c22a80a2805f 0x1fa2022c02f0c3a 0x4d2027c7f31116))) (q (q (w 0x178c01240558d7e 0x4440a1407b8356 0x58c0a8868500ce 0x8c0ca407b80f6) (w 0x8e17a8061021e 0x5cc23a81af01ed 0x1ec011874311de 0x1394074402385ea)) (q (w 0x1864f388950606 0x22ec13180f51381 0x1f6075881b0fe2 0x3fc34986df0265) (w 0x12d4273851f0326 0x1fa03ec45700fa 0x226419882f0be6 0x2084433807300ad))))) (q (q (q (q (w 0x5ea039c0eb01f2 0x32048c5b7086a 0xb0403e400d82c2 0x201a03ec01b0b1e) (w 0x24e40d87f1177e 0x26f43f68bbf1005 0x24c03780230966 0x8f419e80188047)) (q (w 0x18843f940199612 0x6435888090346 0x1a5c4e485e90602 0x8c04589750d26) (w 0x6600d807d05ea 0x2aac33082930231 0x2734065801d0162 0x1fa43ff80bd0346))) (q (q (w 0x6c0498019150a 0x1ec404401993c6 0x2a1436a826300ae 0x6c04984ed09ce) (w 0x7658a8bbf0032 0x68c03d8385009d 0x139c542801d0fce 0x6600c801b0126)) (q (w 0x198400ec2731729 0x2f4065802383c2 0x1b5400c87e90ffe 0x1fd200cc9e3150a) (w 0x244405804f977e 0x15e00c82c1150a 0x6402b8c97103d 0x22140d182ce80af)))) (q (q (q (w 0x1da4437880d1866 0x2a1433b808b00ae 0x3f200cc0190582 0x34a02bc457096a) (w 0x2ebc58a80a5001a 0x1fac4848bbb0162 0x20b43a988151002 0x6454289d30002)) (q (w 0x4419400d8036 0x3600c801b001a 0x1904553839b003d 0x824137805303ba) (w 0x1c0409586fd05de 0xb0c0d180cb014a 0x6658a867704c6 0x103431c85c304a9))) (q (q (w 0x98c0d180190bf2 0x19dc40d875d100e 0x58200cc2c101c6 0x65c4878665014e) (w 0x1a00fc2631152 0x1d0c04d400785ea 0x34c37e801e80a7 0x2ebc58a8a41014a)) (q (w 0x64160801f8042 0x2b203ec01b001a 0x139c47b80b5096a 0x17cc03f89c88127) (w 0x24c0038053103a 0x6c00c802100fa 0x6607582c1001a 0x232c4cd81850071)))))) (q (q (q (q (q (w 0x216c01b87c1086a 0x6c160801f006f 0x7c048881e803f 0x6600c82c101d6) (w 0x163c00d819910b9 0x68c2678866803f 0x7c003880d00a6 0x208400680eb04c6)) (q (w 0x14440640078032 0x151441080eb04c6 0x1e00c800710de 0x2f1418180031129) (w 0x53a001c81b105a 0x243c00cc66500c6 0x1c041c283831536 0x19dc00089091002))) (q (q (w 0x3ac4e980210006 0x6c00680e3000e 0xb840d2877c803f 0xc1c5d788a902ba) (w 0x7c40a8aeb16ea 0x3ac4e980210006 0x6c00680e3000e 0x36575818c8007)) (q (w 0x279c276806100e5 0x2084419826b10ba 0x6c003800301d6 0x198400e89728007) (w 0x2f40d180cb070a 0x2bc01087f1100e 0x270405e8022800f 0x2bc48488010fd6)))) (q (q (q (w 0x16ac2158096803b 0x43c007874300ce 0x13402b801f8226 0x6445af805f03ee) (w 0x74011c2f50622 0x2bc0008021000e 0x32003c01b0006 0x216c3f880370566)) (q (w 0x6343fa401d8eba 0x78414980a0806f 0x32c4d981a30cc2 0x19dc04880171016) (w 0x7400080af0042 0x7a003c01b000e 0x2d7c02f81f7009a 0x2ca00ec3110322))) (q (q (w 0x1c001801b17ba 0x12451881ec803f 0x2fcc60340218a2e 0x178c51485870296) (w 0x36c01085e90c3a 0x20bc04489c88043 0x7c5ee87530042 0x400d8003000e)) (q (w 0x2f740d0401f8036 0x400f80070006 0xc4402f40078036 0x8656a801c803f) (w 0x198c159816b0319 0x21bc61985bd04aa 0x31f400081a30042 0xc33b82b3101a))))) (q (q (q (q (w 0x1c3fb885d0ed2 0x2f7463e40218036 0xe00380030042 0xc41381390ff9) (w 0xe1405f8018800f 0x32c57f827f0706 0x38c40980010346 0x3ac3ba8677000e)) (q (w 0x21ec00d882704c6 0x7463340078006 0x218c3fe8ad5000e 0x21ec047801b0006) (w 0x2f7463340198006 0xc00d8019000e 0x2162003c0410007 0xc01d881b0c36))) (q (q (w 0x1f9405c87248033 0x243c0cd401b8fba 0x6c4af803b08ae 0x234200cc0030032) (w 0xec523831713a6 0xc00c815312be 0xc38b8019800e 0x25cc0c48036803b)) (q (w 0x248c0e68457096a 0xec082802d015e 0xc00380190156 0xc00c839d003a) (w 0x16cc1df84988007 0x11e2003c6b103d6 0xe2c00385e301b2 0x12d40b68071090e)))) (q (q (q (w 0x1ec273803d08ae 0x440678095010a 0x6dc48d40078006 0x21404380070096) (w 0x1e00180bb0022 0xc0088023019d 0x1e0018095000e 0x594034810b0ead)) (q (w 0x23200cc179027e 0xbd402d401d82ae 0xbf42fa81208043 0x4fc07087cf0352) (w 0x52400c40238ba2 0xbd404180e08033 0xde36c808c805b 0xc05d8085000e))) (q (q (w 0x24072855c8073 0x2ec01c81a30036 0x97c04c40398006 0x1d5c0c087a90686) (w 0x840878113056e 0x8617a83110322 0x1ac01ec0010139 0x66405940418072)) (q (w 0x462028c58f0c6a 0x28e40c48af90f26 0x12d422b8b330aa6 0x218c40988390a4e) (w 0x72c601405180a2 0x4dc5bf81150bea 0x1ea4513804d03ee 0xbd41888191003e))))))) (q (q (q (q (q (q (w 0x13601c85d10082 0x14e40384e110b1 0x24d4029805703dd 0x4743d485b50c9a) (w 0x28cc6018c4f002a 0x11ec1a1825f03fa 0x2f740108a210056 0xbd41888191003e)) (q (w 0xe4035804d0082 0x54445881a802b 0x15416b401f88ae 0xbd403b80430392) (w 0x174402886090016 0x7c42c818f10b6 0xc0188015100e 0x140c780168017))) (q (q (w 0x139c5148ab1004e 0x21d40c78812800b 0x662002c005002f 0x2c002858f0c6a) (w 0x93a00fc0030062 0x6240b884e11602 0x209c409886d04c6 0x18d433b8923003e)) (q (w 0xc400580050b1e 0x1600a80eb0006 0x9b404f83c10559 0x2b43b984990a3e) (w 0x23dc25a84571562 0x139c34985ff016a 0xc31a819901f2 0xc01880150002)))) (q (q (q (w 0x2e74443401f8016 0x7c00b84b508ae 0x1400580030062 0x98c2a28462800b) (w 0x201c40d885b0346 0xdfc103400b81d6 0x1c2c4048af306d6 0x3cc0d184c5042e)) (q (w 0xe140c6898b086a 0x299422c845b1152 0x67200bc66308c6 0x257c00b8665121e) (w 0x1d5a00bc0eb01f2 0xbd407682d7021e 0x193404c87a8803f 0x3bc078834704be))) (q (q (w 0x40c23a847d00de 0x4d409d8393126a 0x27417a8017003e 0xec00580030002) (w 0x1572000c015000a 0xe14551898b04aa 0x21d413181a30a8a 0x43ba88271026)) (q (w 0xec00a80eb0cee 0x1c4c00f4001800a 0xec000803d004a 0x2e52000c003000a) (w 0x405d800901ca 0x140328006800b 0x5403c40058002 0xec22b801b0002))))) (q (q (q (q (w 0x109c1db4001800a 0x11ec1a1800f0c9a 0x3ec0be810906be 0x1ea402c875708d6) (w 0x2f417a89730966 0x6440738005889e 0x207c3fa84570622 0x1fd2003c047031e)) (q (w 0x1c0c78831166e 0x41a003c0af0002 0x6443f38047000a 0x115c332872f0622) (w 0x1c40587ff0a8a 0xcc06440058002 0x207c003c2b705fe 0x4002817f031e))) (q (q (w 0x2c00387fe8017 0x16000800502fe 0xa0a003c18f009d 0x2a8c0b887930306) (w 0x20c40d184571152 0xa2407589d3031e 0xad403a400b800a 0x120c08f8297088e)) (q (w 0xbd423d801582fe 0x4003817f0016 0x46c4054007800a 0x382002c005000e) (w 0xe0c16f8119168e 0x2bac0d187930efa 0x4016809d1152 0x32003c005015e)))) (q (q (q (w 0x1c40580d70e96 0x4002802d013a 0x534004805c800b 0x1e22b8001003a) (w 0x23400488cf02b1 0x400c801d0a16 0x1600280e5000e 0x35429f84470b0d)) (q (w 0x1dbc3068454800f 0x262e887a9005e 0x9940d185d10361 0x1d2005c009013a) (w 0x35418d85310bea 0x17440968343000e 0x1e3b7825f0ece 0x1c459811f0115))) (q (q (w 0x4b41a38343188e 0x2c3b3876f04be 0x400485d10436 0xd0c6238014800f) (w 0x1c002400b825a 0x1e0028065015e 0x1df414085470181 0xb7c1ee88a91546)) (q (w 0x2742e8868d17fe 0x401184570012 0x97c00587e6801b 0x12cc3b3876f12e6) (w 0x1c3978457001a 0x8c0328009015e 0x1600080050ba2 0xc04280370175)))))) (q (q (q (w 0x62c0084007800a 0xc000800702a6 0x106c0934009800a 0xbd402480cd028e) (w 0x112005c02f0c3a 0x12c045800b091a 0x98c4fb817d04c2 0x1a3404387430bb2)) (q (w 0x2e17a8003006a 0x1dbc34281f10dad 0x24009802f0016 0x1c002800308ae) (w 0x270403640098002 0x4c13280bb0346 0x40868003005e 0x19c411e82988017))) (q (q (w 0x3c2c3800b056e 0x4086813f0352 0x2c014803e8017 0x1c00280010012) (w 0xabc173806c800f 0xc05d800701d6 0x408001000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h42 h44 h50 h52 h58 h59 h61 h64 h84 h96 h107 h114 h122 h123 h125 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4034 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1060 6),(R u70 Z1951 70),Z2821⟩,⟨⟨(R u71 Z310 71),Z4167,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u107 Z2255 107),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z596,Z1534,Z2416,Z3603⟩,⟨Z787,Z1773,Z2681,Z3944⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4073,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R u71 Z1997 71),Z2846⟩,⟨(R u1 Z379 1),(R (R Z1374 u89 89) u123 123),Z2304,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u96 Z1570 96),(R (R Z2459 u64 64) u176 176),Z3696⟩,⟨(R u50 Z858 50),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2725 u61 61) u181 181),Z3970⟩⟩,⟨⟨⟨Z162,Z4108,Z162,Z162⟩,(R u71 Z1146 71),Z2039,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z448,Z1428,(R u42 Z2340 42),Z3373⟩,⟨(R u70 Z679 70),(R (R u96 Z1636 96) u128 128),(R Z2487 u128 128),Z3900⟩,⟨Z935,Z1869,(R u50 Z2764 50),Z3988⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1212 u84 84),(R u42 Z2124 42),(R u57 Z2927 57)⟩,⟨Z521,(R u26 Z1486 26),(R Z2380 u106 106),Z3445⟩,⟨(R u71 Z726 71),(R u50 Z1696 50),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3927⟩,⟨Z1022,(R u6 Z1914 6),(R Z2801 u114 114),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1071 6),(R u7 Z1965 7),Z2833⟩,⟨(R u71 (R Z314 u69 69) 71),Z1322,(R u107 Z2259 107),(R u122 Z3203 122)⟩,⟨Z609,Z1552,(R u107 Z2421 107),Z3642⟩,⟨(R u1 Z804 1),Z1778,(R (R Z2696 u84 84) u114 114),Z3950⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4078,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R u71 Z2003 71),Z2853⟩,⟨(R u65 Z399 65),(R u26 Z1379 26),(R (R Z2323 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z648 6),Z1576,Z2463,Z3810⟩,⟨(R (R Z896 u90 90) u114 114),Z1831,Z2736,Z3974⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4112,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1153 71),Z2048,Z2892⟩,⟨Z477,(R (R Z1451 u61 61) u157 157),Z2345,Z3380⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R u57 (R u50 Z2497 50) 57),Z3904⟩,⟨(R Z945 u84 84),Z1881,Z2768,Z3998⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4155,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 (R u26 Z1226 26) 57),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨(R (R Z552 u44 44) u140 140),Z1491,Z2386,Z3472⟩,⟨(R u71 Z732 71),(R u42 Z1704 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3931⟩,⟨Z1032,(R u6 Z1923 6),Z2806,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4046 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),(R u7 Z1974 7),Z2837⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1346 u59 59) u155 155),Z2269,Z3231⟩,⟨Z618,(R u96 Z1561 96),(R u107 Z2427 107),Z3661⟩,⟨(R u65 Z824 65),(R u107 Z1786 107),Z2703,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1124 7),Z2016,Z2857⟩,⟨(R u26 Z424 26),(R u26 Z1390 26),(R (R Z2328 u105 105) u125 125),Z3320⟩,⟨(R u70 Z661 70),(R u96 Z1615 96),Z2472,Z3824⟩,⟨Z902,Z1842,(R (R Z2751 u113 113) u125 125),Z3978⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4136,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,Z2059,Z2904⟩,⟨(R Z500 u43 43),Z1462,Z2357,Z3386⟩,⟨(R u7 Z703 7),(R u1 Z1653 1),(R u57 Z2506 57),Z3910⟩,⟨Z952,Z1889,Z2781,Z4004⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4159,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1234 57),(R u107 Z2201 107),(R u122 Z3094 122)⟩,⟨Z563,(R u96 Z1509 96),Z2398,Z3519⟩,⟨Z752,(R Z1742 u114 114),Z2639,Z3935⟩,⟨Z1039,(R u70 Z1938 70),Z2810,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R u71 Z1988 71),Z2841⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1370 u89 89) u123 123),(R (R Z2297 u61 61) u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z628 u69 69),(R u96 Z1565 96),Z2439,Z3668⟩,⟨(R u26 Z847 26),Z1800,Z2713,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),Z2025,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u26 Z433 26),(R u96 Z1408 96),(R u42 Z2334 42),Z3351⟩,⟨(R u70 Z673 70),(R u96 Z1624 96),Z2483,Z3896⟩,⟨Z911,Z1849,Z2755,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4141,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1191 96),(R u57 (R u42 Z2072 42) 57),(R Z2909 u128 128)⟩,⟨(R u107 Z507 107),(R Z1478 u125 125),Z2365,Z3425⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),(R u50 Z2560 50),Z3921⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1900 u69 69),Z2788,Z4008⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4163,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1277 26),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3178⟩,⟨Z578,Z1517,Z2412,Z3546⟩,⟨(R u96 Z775 96),Z1746,(R Z2645 u123 123),Z3939⟩,⟨Z1048,(R u70 Z1946 70),Z2814,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4036 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),Z1952,Z2823⟩,⟨(R u71 Z311 71),(R (R (R u26 Z1293 26) u58 58) u154 154),(R u107 Z2256 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z599,Z1547,Z2418,Z3610⟩,⟨(R u1 Z795 1),(R u107 Z1774 107),Z2690,(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4074,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),(R u71 Z1999 71),Z2847⟩,⟨(R u1 Z382 1),Z1375,Z2306,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u6 Z642 6),Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3749⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2726 u61 61) u181 181),Z3971⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,(R u71 Z1148 71),Z2042,Z2886⟩,⟨(R (R Z472 u90 90) u106 106),Z1430,(R u42 Z2341 42),Z3375⟩,⟨Z682,(R (R u96 Z1637 96) u128 128),(R u57 (R u50 Z2490 50) 57),Z3901⟩,⟨Z937,(R Z1874 u5 5),(R u50 Z2765 50),Z3991⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u26 Z1220 26) 57),(R u42 Z2126 42),(R u57 Z2928 57)⟩,⟨Z527,(R u26 Z1487 26),(R Z2381 u106 106),Z3446⟩,⟨(R u71 Z727 71),(R u42 Z1698 42),Z2594,Z3928⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),(R Z2802 u114 114),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4043 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),(R u7 Z1967 7),Z2834⟩,⟨Z315,Z1333,Z2266,Z3204⟩,⟨Z610,Z1553,Z2422,Z3644⟩,⟨(R u1 Z808 1),(R u107 Z1780 107),(R (R Z2697 u84 84) u114 114),Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4081,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1118 7),(R u71 Z2004 71),Z2854⟩,⟨(R u65 Z405 65),Z1384,(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨(R u6 Z650 6),Z1578,Z2465,Z3816⟩,⟨(R (R (R Z897 u84 84) u90 90) u114 114),Z1833,(R (R Z2747 u113 113) u125 125),Z3975⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4132,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),Z2049,Z2895⟩,⟨Z480,(R (R Z1453 u61 61) u157 157),(R u42 Z2346 42),Z3382⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R u57 Z2499 57),(R Z3905 u84 84)⟩,⟨(R Z947 u84 84),Z1883,(R u50 Z2770 50),Z3999⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4156,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1229 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3052⟩,⟨(R (R Z553 u44 44) u140 140),(R u26 Z1499 26),Z2390,Z3500⟩,⟨Z735,(R u50 (R u42 Z1707 42) 50),Z2626,Z3932⟩,⟨Z1034,(R u6 Z1924 6),Z2807,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4047 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),(R u7 Z1976 7),Z2838⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1347 u59 59) u155 155),(R Z2275 u106 106),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z622,(R u96 Z1562 96),Z2432,Z3663⟩,⟨(R u65 Z830 65),(R u107 Z1789 107),Z2704,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1126 7),Z2019,Z2858⟩,⟨(R u42 Z425 42),(R u26 Z1391 26),Z2329,Z3321⟩,⟨(R u70 Z664 70),(R u96 Z1616 96),Z2474,Z3854⟩,⟨Z903,Z1844,(R (R Z2752 u113 113) u125 125),Z3979⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4137,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1170,Z2060,(R Z2906 u128 128)⟩,⟨Z503,Z1468,Z2358,Z3388⟩,⟨(R u7 Z704 7),(R u1 Z1655 1),(R u50 Z2547 50),Z3911⟩,⟨(R Z972 u148 148),Z1890,Z2782,Z4005⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4160,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u107 Z2214 107),Z3098⟩,⟨Z574,(R u96 Z1510 96),(R Z2404 u43 43),Z3521⟩,⟨(R Z760 u32 32),(R (R Z1743 u106 106) u114 114),(R (R Z2641 u113 113) u123 123),Z3936⟩,⟨Z1041,(R u70 Z1940 70),Z2811,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R u71 Z1991 71),Z2843⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1371 u89 89) u123 123),(R (R Z2299 u61 61) u173 173),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z633,(R u96 Z1566 96),Z2444,Z3670⟩,⟨(R u50 Z849 50),Z1812,(R (R Z2721 u61 61) u181 181),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),Z2028,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u42 Z434 42),Z1411,(R u42 Z2335 42),Z3352⟩,⟨(R u70 Z674 70),(R u96 Z1627 96),(R Z2484 u128 128),Z3897⟩,⟨Z913,Z1850,(R u50 Z2758 50),Z3985⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4142,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,(R u57 (R u42 Z2074 42) 57),(R Z2910 u128 128)⟩,⟨(R u107 Z510 107),(R (R Z1479 u89 89) u125 125),Z2369,Z3427⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3922⟩,⟨(R (R Z976 u52 52) u148 148),(R Z1901 u69 69),Z2793,Z4009⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4164,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u26 Z1283 26),(R (R u107 Z2221 107) u123 123),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z579,(R u96 Z1522 96),(R u107 Z2413 107),Z3550⟩,⟨(R u96 Z777 96),Z1749,(R (R Z2646 u113 113) u123 123),Z3940⟩,⟨(R Z1051 u69 69),(R u70 Z1947 70),Z2815,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4039 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1065 6),Z1958,Z2824⟩,⟨(R u71 Z312 71),(R (R (R u26 Z1294 26) u58 58) u154 154),(R u107 Z2257 107),(R u122 Z3201 122)⟩,⟨(R Z601 u5 5),Z1549,(R u107 Z2419 107),Z3611⟩,⟨(R u1 Z798 1),Z1775,(R Z2694 u114 114),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4075,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,(R u71 Z2000 71),Z2849⟩,⟨(R u1 Z383 1),(R u26 Z1377 26),Z2311,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u6 Z644 6),Z1573,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u50 (R u26 Z863 26) 50),Z1828,Z2729,Z3972⟩⟩,⟨⟨⟨Z164,Z4110,Z164,Z164⟩,(R u71 Z1150 71),Z2043,Z2888⟩,⟨(R (R Z473 u90 90) u106 106),Z1439,(R u42 Z2342 42),Z3376⟩,⟨Z686,(R (R u96 Z1638 96) u128 128),(R u57 (R u50 Z2493 50) 57),Z3902⟩,⟨Z939,(R Z1875 u5 5),(R u50 Z2766 50),Z3992⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4153,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u26 Z1223 26) 57),(R u42 Z2135 42),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z550 u44 44) u140 140),(R u26 Z1488 26),Z2382,Z3469⟩,⟨(R u71 Z729 71),(R u50 Z1699 50),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3929⟩,⟨(R Z1027 u5 5),(R u6 Z1920 6),(R Z2804 u114 114),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R u7 Z1968 7),Z2835⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1344 u59 59) u155 155),Z2267,(R (R Z3208 u125 125) u128 128)⟩,⟨Z612,(R Z1555 u32 32),Z2424,Z3645⟩,⟨(R u1 Z811 1),(R u107 Z1783 107),(R (R Z2699 u84 84) u114 114),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4082,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1120 7),Z2005,Z2855⟩,⟨(R (R Z417 u89 89) u105 105),Z1385,(R Z2326 u125 125),Z3318⟩,⟨(R u6 Z651 6),Z1579,Z2466,Z3817⟩,⟨Z898,Z1837,(R (R Z2748 u113 113) u125 125),Z3976⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4134,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),Z2051,Z2898⟩,⟨Z486,(R (R Z1454 u61 61) u157 157),(R u42 Z2348 42),Z3384⟩,⟨(R u7 Z700 7),(R u1 Z1649 1),(R u57 Z2503 57),(R Z3906 u84 84)⟩,⟨(R Z948 u84 84),Z1884,(R u50 Z2771 50),Z4000⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4157,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1231 57),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 Z3092 122)⟩,⟨Z559,(R u26 Z1500 26),Z2392,Z3501⟩,⟨Z739,(R u50 (R u42 Z1710 42) 50),Z2627,Z3933⟩,⟨Z1035,(R u6 Z1925 6),Z2808,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),(R u7 Z1977 7),Z2839⟩,⟨(R u71 (R u70 Z342 70) 71),Z1356,Z2276,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z625,(R u96 Z1563 96),Z2435,Z3665⟩,⟨(R (R Z840 u89 89) u113 113),Z1795,Z2707,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),Z2022,Z2859⟩,⟨(R u42 Z428 42),Z1395,(R u42 Z2330 42),Z3327⟩,⟨(R u70 Z667 70),(R u96 Z1618 96),Z2476,Z3866⟩,⟨Z905,Z1847,Z2753,Z3980⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4138,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1184 u32 32),Z2061,(R Z2907 u128 128)⟩,⟨(R u107 Z504 107),(R (R Z1476 u89 89) u125 125),Z2359,Z3390⟩,⟨(R u7 Z706 7),(R u1 Z1658 1),(R u50 Z2548 50),Z3912⟩,⟨(R (R Z973 u52 52) u148 148),Z1892,Z2783,Z4006⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4161,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u26 Z1274 26),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨Z575,(R u96 Z1511 96),(R u107 Z2409 107),Z3524⟩,⟨(R Z763 u32 32),(R (R Z1744 u106 106) u114 114),(R (R Z2642 u113 113) u123 123),Z3937⟩,⟨Z1043,(R u70 Z1941 70),Z2812,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u70 Z1099 70),(R u71 Z1993 71),Z2844⟩,⟨(R u1 Z370 1),(R (R Z1372 u89 89) u123 123),(R (R Z2300 u61 61) u173 173),Z3257⟩,⟨(R u6 Z635 6),(R u96 Z1567 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2722 u61 61) u181 181),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4105,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),Z2033,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u42 (R u26 Z437 26) 42),(R u96 Z1420 96),(R u42 Z2336 42),Z3353⟩,⟨(R u70 Z676 70),(R u96 Z1634 96),(R Z2485 u128 128),Z3898⟩,⟨Z916,Z1851,(R u50 Z2759 50),Z3986⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4143,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u96 Z1198 96),(R u57 Z2083 57),(R Z2911 u128 128)⟩,⟨(R u107 Z516 107),(R (R Z1480 u89 89) u125 125),Z2371,Z3441⟩,⟨(R u71 Z721 71),(R (R Z1687 u105 105) u113 113),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3923⟩,⟨(R (R Z977 u52 52) u148 148),Z1905,Z2794,Z4010⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4165,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u26 Z1286 26),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z580,(R u96 Z1523 96),(R u107 Z2414 107),Z3598⟩,⟨(R u96 Z781 96),Z1752,Z2678,Z3942⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),Z2817,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4040 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),(R u7 Z1962 7),Z2829⟩,⟨(R u71 Z313 71),(R (R (R u26 Z1295 26) u58 58) u154 154),(R u107 Z2258 107),(R u122 Z3202 122)⟩,⟨(R Z602 u5 5),Z1550,(R u107 Z2420 107),Z3613⟩,⟨(R u1 Z800 1),(R u107 Z1777 107),(R (R Z2695 u84 84) u114 114),Z3949⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4076,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,(R u71 Z2002 71),Z2850⟩,⟨(R u65 Z396 65),(R u26 Z1378 26),Z2317,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u6 Z647 6),Z1575,Z2462,Z3756⟩,⟨(R (R (R Z895 u84 84) u90 90) u114 114),Z1830,Z2730,Z3973⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4111,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1152 71),Z2045,Z2889⟩,⟨Z474,(R (R Z1450 u61 61) u157 157),Z2343,Z3378⟩,⟨(R u7 Z694 7),(R (R u96 Z1639 96) u128 128),(R u57 (R u50 Z2496 50) 57),Z3903⟩,⟨Z942,Z1880,Z2767,Z3997⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4154,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 (R u26 Z1225 26) 57),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R (R Z551 u44 44) u140 140),Z1490,Z2385,Z3470⟩,⟨(R u71 Z730 71),(R u50 (R u42 Z1701 42) 50),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3930⟩,⟨(R Z1028 u5 5),(R u6 Z1921 6),(R Z2805 u114 114),(R Z4015 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4045 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),(R u7 Z1973 7),Z2836⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1345 u59 59) u155 155),Z2268,Z3211⟩,⟨Z616,(R Z1558 u32 32),(R u107 Z2425 107),Z3651⟩,⟨(R Z814 u145 145),Z1784,Z2700,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1122 7),Z2011,Z2856⟩,⟨Z421,(R u26 Z1389 26),(R (R Z2327 u105 105) u125 125),Z3319⟩,⟨(R u6 Z653 6),Z1586,Z2470,Z3823⟩,⟨Z900,Z1839,(R Z2750 u125 125),Z3977⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4135,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,Z2054,Z2901⟩,⟨(R Z496 u43 43),Z1457,Z2353,Z3385⟩,⟨(R u7 Z701 7),(R u1 Z1650 1),(R u57 Z2505 57),Z3909⟩,⟨(R Z949 u84 84),Z1886,Z2777,Z4003⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4158,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1232 57),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u122 Z3093 122)⟩,⟨Z560,(R Z1505 u32 32),Z2396,Z3517⟩,⟨Z746,Z1720,Z2630,Z3934⟩,⟨Z1037,(R u70 Z1935 70),Z2809,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),(R u7 Z1978 7),Z2840⟩,⟨(R u71 (R u70 Z343 70) 71),Z1365,Z2280,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z627 u69 69),(R u96 Z1564 96),Z2437,Z3666⟩,⟨Z845,Z1799,Z2712,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),Z2023,Z2869⟩,⟨(R u42 (R u26 Z431 26) 42),(R u96 Z1407 96),Z2332,Z3328⟩,⟨(R u70 Z668 70),(R u96 Z1621 96),(R Z2482 u128 128),Z3868⟩,⟨Z907,Z1848,(R u50 Z2754 50),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4139,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1187 u32 32),(R u57 (R u42 Z2070 42) 57),Z2908⟩,⟨Z506,(R (R Z1477 u89 89) u125 125),Z2363,Z3424⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),(R u50 Z2551 50),Z3916⟩,⟨(R (R Z974 u52 52) u148 148),Z1895,Z2787,Z4007⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4162,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u26 Z1275 26),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3158⟩,⟨Z577,Z1516,Z2410,Z3545⟩,⟨(R u96 Z771 96),(R (R Z1745 u106 106) u114 114),(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z1045,(R u70 Z1944 70),Z2813,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4072,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R u71 Z1994 71),Z2845⟩,⟨(R u1 Z373 1),(R Z1373 u123 123),(R (R Z2302 u61 61) u173 173),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u6 Z638 6),(R u96 Z1569 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u26 Z856 26),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2724 u61 61) u181 181),Z3969⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,(R u71 Z1144 71),Z2034,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u42 (R u26 Z440 26) 42),(R (R Z1425 u84 84) u90 90),Z2339,Z3372⟩,⟨(R u70 Z677 70),(R (R u96 Z1635 96) u128 128),(R Z2486 u128 128),Z3899⟩,⟨Z924,Z1852,(R u50 Z2760 50),Z3987⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4144,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1204 96),(R u42 Z2122 42),(R u57 Z2926 57)⟩,⟨(R u107 Z519 107),Z1481,(R Z2377 u106 106),Z3443⟩,⟨(R u71 Z723 71),Z1693,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3924⟩,⟨Z1004,(R u6 Z1912 6),(R Z2800 u114 114),Z4011⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4166,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u107 Z2254 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z590,(R Z1532 u90 90),(R u107 Z2415 107),Z3602⟩,⟨(R u96 Z784 96),(R Z1768 u43 43),Z2679,Z3943⟩,⟨Z1057,(R u70 Z1950 70),Z2820,(R Z4033 u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
