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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107044881) (lf 155655) (lf 155655)) (lf 1384489) (lf 114912455614601) (lf 68727060930605)) (node (node (lf 385055) (lf 139652607492186) (lf 385055) (lf 385055)) (lf 11879702699) (lf 16040714439) (lf 2039929)) (node (lf 252219172996694036) (lf 3825541145) (lf 122060556427466) (lf 3244315)) (node (lf 12819095703) (lf 140200551866527) (lf 7315677253) (lf 13422862408))) (node (node (node (lf 73733) (lf 131951596797976) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 62129856929839)) (node (node (lf 270353) (lf 136355548954736) (lf 270353) (lf 270353)) (lf 11879702697) (lf 132506252353737) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 1531963) (lf 68725987057693) (lf 3178813)) (node (lf 1335331) (lf 6644342851) (lf 130857454854342) (lf 17046741118))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 7315529805) (lf 132507192058063)) (node (lf 10403094675) (lf 4094107699) (lf 50583038361620) (lf 2072817)) (node (lf 6241361947) (lf 8389107771) (lf 69825364451407) (lf 3211601)) (node (lf 3020234789) (lf 630853) (lf 1117024664621465800) (lf 15033171975))) (node (node (node (lf 9887797121271134814212) (lf 138550948364346) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218155) (lf 5436465223) (lf 62129856716849)) (node (lf 30238247673875) (lf 279253966913945622) (lf 136904298930377) (lf 3178765)) (node (lf 1302559) (lf 69823216705583) (lf 53332690051153) (lf 1105925)) (node (lf 88859811084653856798556166) (lf 13893165251) (lf 130857723322538) (lf 11274616849)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163589128) (lf 128107668906181) (lf 139104396091627)) (node (node (lf 1302673) (lf 136354475212896) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 53331750412361) (lf 16712016057)) (node (lf 88520954929301) (lf 11511308765289750265880) (lf 122060489179290) (lf 3277089)) (node (lf 1318945) (lf 12819243169) (lf 7248560196) (lf 15033475168))) (node (node (node (lf 1122437) (lf 100066832859176) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 129207314784459) (lf 69826572574799)) (node (node (lf 1319057) (lf 139654620758136) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 8855446076609772716176) (lf 69826371108926)) (node (lf 120407060603027) (lf 279255615845777434) (lf 123709890977997) (lf 3277119)) (node (lf 2886000675) (lf 13356277955) (lf 1071984270166769830) (lf 10200743943))) (node (node (node (lf 79791760533807327459983364) (lf 128655075131446) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 14027432139) (lf 131407411994831)) (node (lf 1677893651) (lf 4094107685) (lf 14966907031) (lf 2040033)) (node (lf 4093878293) (lf 8389107741) (lf 15101321423) (lf 3277151)) (node (lf 92370051022980) (lf 112163408068740) (lf 1117024664621220008) (lf 15704342535))) (node (node (node (lf 1286277) (lf 126457259802696) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 7449731147) (lf 62129789599792)) (node (lf 87421443301523) (lf 105015642742935) (lf 1117015867454455960) (lf 3293453)) (node (lf 2080595991) (lf 11732412989545260630046) (lf 53332622934048) (lf 1187845)) (node (lf 127004935774371) (lf 8486430125394151096454) (lf 1941613) (lf 12482723857)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 7969930299079227113608) (lf 139104127639725)) (node (node (lf 1433735) (lf 131956831289446) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 62128917192781) (lf 8389492796)) (node (lf 119307817394313) (lf 101717107875993) (lf 6241869901) (lf 3195179)) (node (lf 10625473221738958618640) (lf 1548465) (lf 1892455) (lf 15704563818))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 129207314768067) (lf 69826438324271)) (node (lf 1543675923) (lf 450611) (lf 6107586627) (lf 17114833137)) (node (lf 120409073901723) (lf 104466222637226) (lf 139103053766813) (lf 3211591)) (node (lf 11476967587) (lf 1613893) (lf 132506789404841) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 139650191573046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 14027432133) (lf 140203773452495)) (node (lf 1946361877) (lf 32989107339300) (lf 122060287819926) (lf 3187075)) (node (lf 10537361557) (lf 16980091067) (lf 17114587355) (lf 3309933)) (node (lf 30239321546787) (lf 56630151028807) (lf 495455339820105802) (lf 16643981319))) (node (node (node (lf 1679517) (lf 138551887888456) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 14027448523) (lf 16175145137)) (node (lf 12282175639) (lf 855785096552431766) (lf 51133398278171) (lf 3244303)) (node (lf 6375596055) (lf 17114325179) (lf 8302034753247350751392) (lf 10201636888)) (node (lf 100617059360931) (lf 44535120437257) (lf 7315742797) (lf 14630469649)))) (node (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 1695919) (lf 131957099724906) (lf 1695919) (lf 1695919)) (lf 11215841098488869093392) (lf 101553901350691461298487312) (lf 2072797)) (node (lf 7969822190145161576584) (lf 16711622825) (lf 6510321741) (lf 3211569)) (node (lf 10805813401) (lf 855787295642878112) (lf 56631426072614) (lf 16644087928))) (node (node (node (lf 581639) (lf 136350717116456) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 6241755211) (lf 132507192090855)) (node (lf 5570224147) (lf 3959873587) (lf 6241689621) (lf 2089201)) (node (lf 1286173) (lf 104466155389082) (lf 69825498701915) (lf 3195211)) (node (lf 2751766563) (lf 565315) (lf 136905372803273) (lf 13422362631))) (node (node (node (lf 630801) (lf 126456320278586) (lf 630801) (lf 630801)) (lf 7315365933) (lf 15906611405) (lf 9372026984762365821102)) (node (lf 86321931657363) (lf 32989107224596) (lf 15101272217) (lf 3350935)) (node (lf 12684861589) (lf 16980091037) (lf 17114587343) (lf 3309935)) (node (lf 56628003266595) (lf 127007083520195) (lf 495454789460115498) (lf 17046683655))) (node (node (node (lf 385041) (lf 128657491050586) (lf 385041) (lf 385041)) (lf 4228243495) (lf 13893198023) (lf 679987)) (node (lf 12282224791) (lf 3825655833) (lf 122610379350219) (lf 3211543)) (node (lf 14966595743) (lf 17114325167) (lf 811043) (lf 12214902838)) (node (lf 6715398561535624495238) (lf 43985364615176) (lf 8389533805) (lf 15435874321))))) (node (node (node (node (node (lf 286727) (lf 16107315312) (lf 286727) (lf 286727)) (lf 2066251531580122365960) (lf 128107668906183) (lf 8389501005)) (node (node (lf 647199) (lf 126458870415456) (lf 647199) (lf 647199)) (lf 11879702695) (lf 16040845519) (lf 2040041)) (node (lf 252215324504653832) (lf 8120639529) (lf 122060556427418) (lf 3277083)) (node (lf 14966579351) (lf 140200551833775) (lf 7315677221) (lf 14630469637))) (node (node (node (lf 172037) (lf 136349643374616) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 12175328519692063703115) (lf 69826572574823)) (node (node (lf 401425) (lf 138554572243056) (lf 401425) (lf 401425)) (lf 132503030849705) (lf 8265082710607389065360) (lf 8523726942)) (node (lf 102815008792731) (lf 279256166205636650) (lf 8389369933) (lf 3277117)) (node (lf 2617548835) (lf 5033746499) (lf 130857454854310) (lf 139271))) (node (node (node (lf 1122313) (lf 119858981978166) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 6241755205) (lf 132507192058031)) (node (lf 10403111059) (lf 4094058533) (lf 6174572564) (lf 2072801)) (node (lf 2214830101) (lf 68723570860077) (lf 12913153249393756454942) (lf 3342673)) (node (lf 335909) (lf 112713432342723) (lf 1117024664621465768) (lf 15033491552))) (node (node (node (lf 1286289) (lf 139650460008506) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 6376005711) (lf 62129789829200)) (node (lf 30238650343447) (lf 252231819058266134) (lf 123709622395033) (lf 3195149)) (node (lf 2214846487) (lf 69823216705567) (lf 53332690051105) (lf 1089543)) (node (lf 88859811120685952352403462) (lf 127007486173379) (lf 1071986469458493610) (lf 11275477032)))) (node (node (node (node (lf 1204357) (lf 16912621692) (lf 1204357) (lf 1204357)) (lf 252227970163572744) (lf 128106595131529) (lf 132507057873101)) (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 62128917192783) (lf 2072701)) (node (lf 88520954929289) (lf 12416639145) (lf 1810525) (lf 3227943)) (node (lf 53328528793629) (lf 1564849) (lf 7248560164) (lf 15435874309))) (node (node (node (lf 1220741) (lf 102265856147496) (lf 1220741) (lf 1220741)) (lf 10994736874783114616866) (lf 120410416439491) (lf 69826572574767)) (node (node (lf 1450129) (lf 139654889193596) (lf 1450129) (lf 1450129)) (lf 16174686381) (lf 745555) (lf 17114718431)) (node (lf 120409073885339) (lf 105016045559963) (lf 139103322218715) (lf 3309887)) (node (lf 6644129827) (lf 13624713411) (lf 130857387475110) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 131953610063926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009387) (lf 13758980293) (lf 131407411994799)) (node (lf 1677893651) (lf 4094107669) (lf 14899937478) (lf 1974497)) (node (lf 6241361941) (lf 11658900734477227884572) (lf 17114603743) (lf 3318163)) (node (lf 94569074278532) (lf 112163609419908) (lf 1925227) (lf 15704580202))) (node (node (node (lf 1417349) (lf 128656283091016) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 6375989319) (lf 62129655382064)) (node (lf 10268893331) (lf 104465954168998) (lf 1794139) (lf 3326221)) (node (lf 4228112411) (lf 12819325111) (lf 436900847076114464) (lf 1089553)) (node (lf 100617059377319) (lf 1646665) (lf 7584194667) (lf 12483436602)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 8560226109437932765320) (lf 1135039063399416012)) (node (node (lf 1695879) (lf 136354877866086) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 62128917192777) (lf 8389361724)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 8389369947) (lf 3244331)) (node (lf 10625756950164884652048) (lf 1548449) (lf 61029808365607) (lf 16107044869))) (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 1053955576194228418) (lf 69826438291535)) (node (lf 1812111379) (lf 483379) (lf 6107586579) (lf 2089213)) (node (lf 120409073868947) (lf 104466222637210) (lf 1135030266232406172) (lf 3227975)) (node (lf 11476983971) (lf 4899512387) (lf 136904835915977) (lf 12214919222))) (node (node (node (lf 7379454313395251101828) (lf 109963645616186) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 14832771277) (lf 140203773452463)) (node (lf 1946361877) (lf 32989107339284) (lf 14899789974) (lf 3195139)) (node (lf 12684861595) (lf 139100906021037) (lf 14967070879) (lf 3342701)) (node (lf 56627600613411) (lf 12027628456416746422278) (lf 495455339820105770) (lf 16644104312))) (node (node (node (lf 1679533) (lf 139651399532616) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 14027448519) (lf 8892402629997261095088)) (node (lf 100615985488019) (lf 104465886920854) (lf 423388948615282762) (lf 3260687)) (node (lf 6375858207) (lf 12819292335) (lf 843875) (lf 11274616837)) (node (lf 127005338427555) (lf 43985364631620) (lf 7315742765) (lf 14630920282)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 1663051) (lf 62129856929895)) (node (node (lf 927837191354318982) (lf 136355146301546) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795126800) (lf 132505178595529) (lf 2072765)) (node (lf 7969822190145161560200) (lf 16711622809) (lf 8389402717) (lf 3309873)) (node (lf 15100813469) (lf 4765294659) (lf 131407277777063) (lf 16912449541))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 7315497035) (lf 132507192090831)) (node (lf 5570256915) (lf 3691405347) (lf 6174687300) (lf 2089185)) (node (lf 2214830107) (lf 1548349) (lf 53332690034719) (lf 3244363)) (node (lf 2751766563) (lf 5167980613) (lf 136905372803241) (lf 13422878792))) (node (node (node (lf 368669) (lf 128655343566906) (lf 368669) (lf 368669)) (lf 11879686315) (lf 8707854109071898132676) (lf 9372026984762097385646)) (node (lf 85771907383428) (lf 1499191) (lf 16711885001) (lf 3178761)) (node (lf 14832345237) (lf 1564735) (lf 17114587295) (lf 3252619)) (node (lf 56628540137507) (lf 13893181639) (lf 131407546245323) (lf 17046757502))) (node (node (node (lf 647185) (lf 131956025983066) (lf 647185) (lf 647185)) (lf 7449468967) (lf 14966972619) (lf 6577340466)) (node (lf 6715326495144419672198) (lf 8120639543) (lf 122610379350171) (lf 3227927)) (node (lf 10671579287) (lf 17114325151) (lf 7181492323) (lf 12482723845)) (node (lf 8486285992611741450374) (lf 128106595147973) (lf 7584194637) (lf 15436226662))))) (node (node (node (node (node (lf 286739) (lf 16643981329) (lf 286739) (lf 286739)) (lf 252227970163589156) (lf 128106595147913) (lf 8389500973)) (node (node (lf 647215) (lf 128657893703776) (lf 647215) (lf 647215)) (lf 12819243183) (lf 8781650092566125297862) (lf 16712016089)) (node (lf 252219172996694024) (lf 8120639513) (lf 999920078253801626) (lf 3178785)) (node (lf 14966841503) (lf 140200551833759) (lf 6644342821) (lf 14630821978))) (node (node (node (lf 303109) (lf 138548666662936) (lf 303109) (lf 303109)) (lf 1400875) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 663569) (lf 139654083887216) (lf 663569) (lf 663569)) (lf 16174686383) (lf 8855446076609906966672) (lf 8523726910)) (node (lf 120407194837147) (lf 279256166205636634) (lf 8389369885) (lf 3309885)) (node (lf 2885984291) (lf 5570617411) (lf 1071984270166769830) (lf 1187847))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578930204834) (lf 7315497029) (lf 140203907735759)) (node (lf 84672462880915) (lf 4094058517) (lf 14967054535) (lf 16712081633)) (node (lf 4093911069) (lf 68723570860061) (lf 15101321435) (lf 3195229)) (node (lf 368677) (lf 918844288368394372) (lf 1080992019110232232) (lf 15435874311))) (node (node (node (lf 1417361) (lf 119860189937736) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 7449747535) (lf 62129789829168)) (node (lf 10256524826167014998022) (lf 279253416822489110) (lf 136904298930329) (lf 3244301)) (node (lf 4228128799) (lf 69823216672815) (lf 53332689952801) (lf 1106053)) (node (lf 96218610196643) (lf 15503777987) (lf 129758144315562) (lf 12214255633)))) (node (node (node (node (lf 1335429) (lf 17046683665) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 128107668971721) (lf 132507057873069)) (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 53331750395977) (lf 68726792364093)) (node (lf 119307817394327) (lf 12416639129) (lf 6510321755) (lf 3309863)) (node (lf 53328528793625) (lf 1564833) (lf 6577225764) (lf 15436128358))) (node (node (node (lf 1351813) (lf 109962437656616) (lf 1351813) (lf 1351813)) (lf 10994736881380318609451) (lf 129206509461699) (lf 69826438324327)) (node (lf 1712273) (lf 16174686377) (lf 680003) (lf 17114718399)) (node (lf 102815008776339) (lf 103916399583387) (lf 123709890977949) (lf 3350935)) (node (lf 3615787041520735256611) (lf 13624729795) (lf 136905372803303) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 7315234859) (lf 14832738507) (lf 140203773485263)) (node (lf 1946329107) (lf 3825508373) (lf 14899937430) (lf 1144052860462170336)) (node (lf 6241624093) (lf 12685107373) (lf 15101321375) (lf 3178861)) (node (lf 94569275629700) (lf 1630279) (lf 59930565173291) (lf 16107044871))) (node (node (node (lf 1679493) (lf 131954818023496) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 7449731143) (lf 16175177961)) (node (lf 100615985504407) (lf 104465954168982) (lf 52233044189259) (lf 3162383)) (node (lf 6375596059) (lf 12819325103) (lf 53332622835744) (lf 1187973)) (node (lf 127005338443943) (lf 44535120453701) (lf 68727060930667) (lf 13422362641)))) (node (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (lf 128105521160357) (lf 8560262138234951729288) (lf 1135039063399415980)) (node (node (lf 1433759) (lf 138553901154406) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 68726725247036)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 6241869853) (lf 3309867)) (node (lf 10805829789) (lf 1515697) (lf 60480052543558) (lf 16107217008))) (node (node (node (lf 188423) (lf 128654135607336) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 1679437) (lf 69826438291503)) (node (lf 1812127763) (lf 417827) (lf 6241804309) (lf 17114800369)) (node (lf 837756402579759250) (lf 855787295844155546) (lf 1826911) (lf 3342663)) (node (lf 93469629776035) (lf 5167947843) (lf 136904835915945) (lf 12482723847))) (node (node (node (lf 237585) (lf 119859250413626) (lf 237585) (lf 237585)) (lf 4094009381) (lf 14832738501) (lf 9372026984762366017742)) (node (lf 204821) (lf 30789681315860) (lf 15101272265) (lf 3219847)) (node (lf 14832345243) (lf 139100906021021) (lf 140202699612367) (lf 3162479)) (node (lf 56628003282983) (lf 12027736546106338197510) (lf 495455339819909162) (lf 16912449543))) (node (node (node (lf 918828892453732484) (lf 123159932829786) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 14966989007) (lf 811091)) (node (lf 10671546515) (lf 1515577) (lf 423388948615282714) (lf 3293455)) (node (lf 10805829787) (lf 12819292319) (lf 876643) (lf 11275378728)) (node (lf 127005875298467) (lf 40136872591368) (lf 68726792478797) (lf 15033171985)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 58829979623499) (lf 69826572574827)) (node (node (lf 1187857) (lf 138554169589866) (lf 1187857) (lf 1187857)) (lf 11216124826914660876304) (lf 132505178579145) (lf 16980484317)) (node (lf 1269787) (lf 136901614182553) (lf 6510321693) (lf 3326257)) (node (lf 15100813465) (lf 5033730115) (lf 128108608413863) (lf 16912523388))) (node (node (node (lf 1237127) (lf 139649252048936) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 5436448837) (lf 132507192090799)) (node (lf 3025491222364862709779) (lf 3691405331) (lf 6174687252) (lf 2072825)) (node (lf 1946378261) (lf 4094124077) (lf 69825498701903) (lf 3293515)) (node (lf 303139) (lf 5167980613) (lf 132506789159081) (lf 14630469639))) (node (node (node (lf 630813) (lf 131953878499386) (lf 630813) (lf 630813)) (lf 11611234469) (lf 1695823) (lf 1974385)) (node (lf 85772108734596) (lf 34638307680295) (lf 14564270233) (lf 3211529)) (node (lf 14832607389) (lf 34638576148511) (lf 9371954918371161129118) (lf 3187075)) (node (lf 56628540203047) (lf 127007486189767) (lf 130307900137643) (lf 10200743953))) (node (node (node (lf 253959) (lf 136354072559706) (lf 253959) (lf 253959)) (lf 7449600047) (lf 16040714443) (lf 2072825)) (node (lf 1253401) (lf 66524279136297) (lf 121510733373595) (lf 3277079)) (node (lf 12819095707) (lf 105015911309487) (lf 6913024035) (lf 12483338298)) (node (lf 8486322024707362447494) (lf 110514274869385) (lf 7584194605) (lf 15704342545))))) (node (node (node (node (node (lf 548899) (lf 16644186232) (lf 548899) (lf 548899)) (lf 252224121671548936) (lf 128107132035269) (lf 110016824881924623630434348)) (node (node (lf 9961593105864873607174) (lf 131956428636256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 1712209) (lf 16712016089)) (node (lf 252219172996677640) (lf 66524279021593) (lf 120960977551514) (lf 3211553)) (node (lf 8191210140627843104918) (lf 1564857) (lf 7315431461) (lf 15033171973))) (node (node (node (lf 565253) (lf 139648178307096) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 129206375243971) (lf 62129856897071)) (node (node (lf 1187977) (lf 138555109113976) (lf 1187977) (lf 1187977)) (lf 11879686313) (lf 8855446076609906933904) (lf 8523595838)) (node (lf 102814874558611) (lf 270248416591036442) (lf 105181121531399715726917660) (lf 3162431)) (node (lf 3422855203) (lf 3615931174303144902723) (lf 127558852591782) (lf 1105937))) (node (node (node (lf 79790579942186610048679940) (lf 126456051843126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 7315628109) (lf 140203773485287)) (node (lf 1220629) (lf 3422855189) (lf 14967054487) (lf 2040049)) (node (lf 6241394717) (lf 8389107757) (lf 123710025195727) (lf 3342685)) (node (lf 95119098552483) (lf 109964384813188) (lf 1117020816129196200) (lf 15436144742))) (node (node (node (lf 1679505) (lf 123158724870216) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 6375989323) (lf 508967238280806448)) (node (lf 10256632915856606773254) (lf 101717107859607) (lf 136903761928345) (lf 3260685)) (node (lf 6375612447) (lf 69823216672799) (lf 53332622934096) (lf 139269)) (node (lf 100616656707747) (lf 15503843527) (lf 130857655943338) (lf 12215001142)))) (node (node (node (node (lf 1597573) (lf 17046839422) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 128107668906121) (lf 139104127639757)) (node (node (lf 1302663) (lf 128658296356966) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 62127843418185) (lf 8389492828)) (node (lf 119307280507017) (lf 16711622839) (lf 68725987057755) (lf 3162411)) (node (lf 53328528777241) (lf 12685025441) (lf 7248314404) (lf 15704342533))) (node (node (node (lf 1613957) (lf 119858042454056) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 129207314800843) (lf 69826438324303)) (node (lf 1204243) (lf 8855234388183685070992) (lf 679955) (lf 140203706269886)) (node (lf 120407194820755) (lf 105015911211163) (lf 139103053766861) (lf 3162439)) (node (lf 11208532131) (lf 111063963566275) (lf 132506789404873) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 138550679928886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 15906480331) (lf 140203773485231)) (node (lf 172051) (lf 4093943829) (lf 14497136790) (lf 3162371)) (node (lf 10805813403) (lf 12685107357) (lf 14967070927) (lf 3244397)) (node (lf 1368103) (lf 56629748359235) (lf 61030076801067) (lf 16107233392))) (node (node (node (lf 1417373) (lf 136352864600136) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 7449862223) (lf 16175145169)) (node (lf 10671562903) (lf 101167352037526) (lf 52233044189211) (lf 3211535)) (node (lf 4228112407) (lf 12819325087) (lf 53332488618016) (lf 10200743941)) (node (lf 127005875314855) (lf 44535120453641) (lf 8389501035) (lf 13422960712)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 8560262142083443769480) (lf 1135039063399170220)) (node (node (lf 1695903) (lf 139653412798566) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 101553901283135817486237712) (lf 2072813)) (node (lf 7969822186296669536392) (lf 12416524441) (lf 68725718605853) (lf 3178801)) (node (lf 10805829785) (lf 1450145) (lf 60480052543526) (lf 16643981317))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 5167996997) (lf 110620845065368920025317422)) (node (lf 3422740499) (lf 417811) (lf 5570600981) (lf 2089209)) (node (lf 981871590655615122) (lf 103366643761306) (lf 53332690034767) (lf 3162443)) (node (lf 1351717) (lf 5167947843) (lf 128108608430249) (lf 12483354682))) (node (node (node (lf 368657) (lf 123157785346106) (lf 368657) (lf 368657)) (lf 7315234853) (lf 15906480325) (lf 9372026984762366017710)) (node (lf 237589) (lf 32988704571412) (lf 16711950553) (lf 3227907)) (node (lf 14832378013) (lf 16980091053) (lf 140202699612319) (lf 3285391)) (node (lf 56628540153895) (lf 13490512067) (lf 486447590205374506) (lf 16912539772))) (node (node (node (lf 253969) (lf 126458467762266) (lf 253969) (lf 253969)) (lf 7449468971) (lf 16040730831) (lf 811059)) (node (lf 12282159251) (lf 3825655849) (lf 423388398255423514) (lf 3326223)) (node (lf 12819112095) (lf 17114325175) (lf 811075) (lf 12214255621)) (node (lf 127005875364007) (lf 43985364631560) (lf 68726792478765) (lf 15033573472)))) (node (node (node (node (lf 1089541) (lf 128653061865496) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 62129856929871)) (node (node (lf 139273) (lf 139653681234026) (lf 139273) (lf 139273)) (lf 11879702701) (lf 132506252353741) (lf 2089087)) (node (lf 10404224882845128286226) (lf 1116994424628641944) (lf 68725987057741) (lf 3277113)) (node (lf 8264866511433774596240) (lf 5570601027) (lf 131407143297191) (lf 17046683653))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 6241787981) (lf 140203907735783)) (node (lf 10134659219) (lf 3959840787) (lf 5503483924) (lf 16980517089)) (node (lf 4093878299) (lf 4094124061) (lf 69825498701855) (lf 3178833)) (node (lf 3020234789) (lf 598085) (lf 136904835670185) (lf 14630838362))) (node (node (node (lf 630829) (lf 136351925076026) (lf 630829) (lf 630829)) (lf 12684992683) (lf 5436465227) (lf 62129856946257)) (node (lf 1237015) (lf 279253966913945638) (lf 16711884953) (lf 3227913)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 1843297) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 15503794375) (lf 130857723322570) (lf 10201735192))) (node (node (node (lf 647175) (lf 138553095848026) (lf 647175) (lf 647175)) (lf 4058562945784431853606) (lf 14966972615) (lf 2064632)) (node (lf 18143619768329) (lf 66524279136281) (lf 122610245001371) (lf 3195163)) (node (lf 14966579355) (lf 140200551866543) (lf 7181459523) (lf 13422362629)) (node (lf 8486322024707295297670) (lf 128107132035271) (lf 68727060930637) (lf 15704662122))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a456c0f1099d 0x1bbc04348af8756 0x1b4c3af86ee9163 0x774459c009010e) (w 0x10ac1d741db83b6 0x22de1df8866916b 0x1a9245cc3df0995 0x155428048bb86be)) (q (w 0x183c03a48bd885e 0x1d7439f48bf8c22 0x1d7437048c18dda 0x24461c0610d9e) (w 0x1792463c0d7118b 0x1b3c00448c98862 0x232e36880cf0d9f 0x1b8a466c61b0b2d))) (q (q (w 0x234603088cf8daa 0xa3c0da48d38dde 0x99c227807491ab 0x22fa46bc5e10bce) (w 0x14bc03a48d986aa 0x240e288c291b7 0x23760eb82de9187 0x206a46fc1330a05)) (q (w 0x8bc19a48e181aa 0x113e227850691c7 0x26a472c5750bb1 0x17bc2e848e78526) (w 0x16d42d348e98aea 0x17ac2e948eb83d2 0x120447348ed8aea 0x1b4c2bb800891cf)))) (q (q (q (w 0x12ac33d46d58daa 0x23c62b9858a91df 0xb52479c3bf0b19 0xb4247ac2b105ee) (w 0xfe247bc2b30682 0x9c01083f508c2 0x1cce3ad873291f3 0xb5247dc3df0b4d)) (q (w 0xacc47ec0250046 0x1c2e3ad870a91ff 0x94480c5730b19 0xf442ca4903804e) (w 0x241e2878692920b 0x1a92484c55109a5 0xd5c03a490b8c46 0x2436218850886af))) (q (q (w 0x81a487c55309a5 0x1a9a488c0250042 0x14d435349138a72 0x245e0f782ee922b) (w 0x19f43cd851b0985 0x142248cc0270046 0x141248dc54f085e 0xcca48ec547085e)) (q (w 0x1d7c37f491f86a2 0x21c09086ef0dff 0x1a9c23786a49243 0x24962a284cc9247) (w 0x1a8a493c5350d45 0x14f42b6892988ca 0x24b61e685949257 0x11fc497c28f0135))))) (q (q (q (q (w 0x133c17782ed030a 0x24c63b48761099a 0x168a499c3df0b41 0xdac176493583de) (w 0x15cc3118596926f 0x24ee2b985989273 0x188c49ec5730b29 0x2506481878a927f)) (q (w 0x1a8a4a1c53d0d51 0xc3c49849458c66 0x25260998338928f 0x124c4a5c5350ad9) (w 0x253e15882d4929b 0x23f24a8c5f90d1d 0x251c3bb89538562 0x24643c3494781be))) (q (q (w 0x19e425f491989ae 0x251e48c894692ab 0xbd449882f90eed 0x246606f89471232) (w 0xc92498c4930ad9 0x1b6437b49478682 0xa841cc46d9810e 0x24a623189288def)) (q (w 0x24643cb830512a5 0x1dcc0e7891092af 0x24dc1b5830b05e6 0x1ddc18288ff0ef6) (w 0x37c48c879712ae 0x24662fc86909223 0xda437987570e51 0x17bc3c74729810e)))) (q (q (q (w 0x25660e785aa92af 0x16824adc5b10ce5 0xbec4a9495d8c82 0x257e30c86a292a7) (w 0x23ca4b0c3df099d 0xf742d049638cea 0x236e29888da92cb 0xc044b3c045020d)) (q (w 0x25ae22a83c892d3 0xbaa4aec3e712b9 0x7cc2d1496d8616 0xd641ab496f8c86) (w 0xc2c0f7822086af 0xeac22583c892e3 0x1cde3ae873692e7 0x18dc37a874b0eb1))) (q (q (w 0xefc2c44975810e 0x25e62f6868e92ef 0xb4a4bdc5ef12ed 0x17bc347497d81aa) (w 0x1b3e36886ce92ff 0x12f2368c51b0d1d 0x1acc407498181aa 0x1b8637080609307)) (q (w 0x76a4c2c5b70b41 0x1da404e80e101c6 0x34416949878f4a 0x174c21d841e9313) (w 0xac4170443b8bb2 0x262e15882e28bb3 0x21a4c6c33b0731 0xbd44c548d391a6)))))) (q (q (q (q (q (w 0x1b4e3af86d2931f 0x26462ba85eb0b11 0x27406580d31189 0x1a424c9c7a50ed2) (w 0xf042c449958bde 0x23124cbc5750be2 0x14024ccc4ad095e 0xef42c4499b8a6a)) (q (w 0x26763168596877b 0x2ac05381ef0431 0x2686249866a933f 0x16524d1c4930cc5) (w 0x15d42c549a58c5a 0x26a60fa85a6934f 0x1a9a4d5c31305dd 0x187435149ad86b6))) (q (q (w 0x26c630c8594935f 0xb524d9c3bf0975 0x70c48049b58386 0x26e60e182d8936f) (w 0x4624ddc33b0d25 0xc3408c49bd81e2 0x2a405389bf81e2 0x270e158867a9383)) (q (w 0xb524e2c4930acd 0x17a42c449c781aa 0x272e31186a29393 0x23c24e6c1c30b19) (w 0xf344d849cf8386 0x186c2bd85949363 0x274e18a811893a3 0x1a4a4eac36b0fd5)))) (q (q (q (w 0x142c4a849d78682 0x177a4edc80b13b3 0x17a434749dd8cb6 0x27862fc858893bf) (w 0x1a9a4f1c0df05c1 0x18b435149e586be 0x1d5c384819093cf 0x21a4f4c0870de6)) (q (w 0x17ac4d346f18de2 0x27b625589b293d7 0x168a4f7c045040d 0x18e43ff49f183d2) (w 0x2ac2f485ef0ce6 0x15cc33d47ff815a 0x27d61ad86a493e7 0x124c4fbc3bf07e5))) (q (q (w 0x27ee18b839893f3 0x17824fec3bf0985 0x73c4b649ff8c32 0x280e2fc89769403) (w 0x3ec2694a058ae6 0x276a503c01907ca 0x1b0440149db8d32 0x2562505c9db1413)) (q (w 0x1b2c29949598c32 0x276c401806300ce 0x276e0a2856880cf 0x19a506c35b13c5) (w 0x15cc4f040679416 0x282e2fe858a93c3 0x1d52507c2b305a1 0x16bc3ff47558eba))))) (q (q (q (q (w 0x284e1d584329423 0x223a376c75d0dd9 0x20fa50ac5730aea 0x24ba50bc2b30562) (w 0x15cc4bb492f807e 0xdd407682ec9433 0x186c2f686629437 0x276c3494a1d8926)) (q (w 0x7d417949db8a42 0xae41af8324943f 0x288e0f7896c9443 0x1cba512c1ef05d5) (w 0x1cc30a472f8eba 0x54c46b46138c26 0x165a30ac3390662 0x89447648d78ae6))) (q (q (w 0x5d40a7819e944f 0x28ae1e6893e9453 0x1aba516c50f12a1 0x14d42654a2f8aa2) (w 0x28ce1eb84ce9463 0x1a8a51ac23f0661 0x23040434a378a72 0x5ec19948c1892e)) (q (w 0x28ee32386ae9473 0x1a3a51ec50b0ad1 0xf342d04a3f8a1e 0x290e0d983309483) (w 0x72a522c1890731 0x54406d41b18362 0x31c1694a478182 0x8f41984a498676)))) (q (q (q (w 0x9bc13682de9497 0x293e0f685a6949b 0xa6403088cf0e31 0x1b4e3698008919f) (w 0x16224c2c3df1309 0x1d2c3744a518cea 0x52c16946e980c2 0x29561a4869314a7)) (q (w 0x346068834905a5 0xd9c52bc53f0d4d 0x9f413d82de94b3 0xd1c28f806094b7) (w 0x2976348868f0692 0x297e29083490d25 0xcc2376c6ed010d 0x183403a4a61846e))) (q (q (w 0x5fc1994a638c16 0x17dc2fa806094cb 0x1bbc3af86e314ba 0x1b8e52f862f010e) (w 0x177a377c04d0235 0x299e2178a5d8c92 0xb7a534c43f0cc5 0xf9c2d54a6b839e)) (q (w 0x29be026811894db 0x284a4b9c02f12e5 0xac5234a138896 0x28a60548a28948f) (w 0x72a0e4c02d0391 0xbc1e541cb805a 0xf1601783c48797 0x7ea1e4c02f0791))))))) (q (q (q (q (q (q (w 0xfc0ff41fb807e 0x73601681cc83ff 0x7e206ec02b01b9 0xfc0fe41f9807e) (w 0x3ee01e80fa83fb 0x67a473c04111cd 0xec028419f8152 0x13e01d804e80a3)) (q (w 0x36a157c0ab055d 0x2b425240db8056 0x128e05684a2894b 0x14a254c0ad0951) (w 0xbc1e340538076 0xfa602083e8878f 0x25aa253c0ad094d 0x9740d8496b805e))) (q (q (w 0x12e010804a8363 0x126224bc0a5092d 0x840234499814a 0x1260108048808f) (w 0xf5224ac0a50929 0xe41e943d58072 0x78e01b81e287a7 0x7820efc03703bd)) (q (w 0xd407341e1806e 0xa66051829881cf 0x6420c9c0a10325 0x28c14e41918142) (w 0xa6e051829a853b 0x286a072c03501c9 0x545034a1b861a 0x76e01b81da940f)))) (q (q (q (w 0x182004c6d70011 0x1b9403046d78dce 0x18637580608dcb 0x21a373c6f3010d) (w 0x1d7438740878dea 0x1bce3ae87268dd7 0x1ce237ac75f0e21 0x1d7c3a2470f8ebe)) (q (w 0x1b7e3ad86de8e23 0x2237dc75b0df5 0x1d5c36b40098eb6 0x1b9e3ab86e68daf) (w 0x21a393c74b0e79 0x1cb438e40878e96 0x18639680608e3b 0x7201ec03d0039))) (q (q (w 0x1d8400e40938126 0xc6018801c8e5b 0x7201dc03b0039 0x10400e403f807e) (w 0x23e047801c8083 0x72048c0910039 0x1efc00e47398f4e 0x1d163db801c8e7b)) (q (w 0x723a5c7af0039 0x1eac00e47578f8e 0x1d763dd801c8eb7 0x723afc7cb0039) (w 0x1f4c00e47618fb6 0x1eae3e1801c8f4f 0x723d7c7d70039 0x1f3c00e47b38f66))))) (q (q (q (q (w 0x46008809a803b 0x26a009c0130135 0x1d9404d4015802a 0x12e019804a8137) (w 0x122023c033008d 0x27c02540498066 0x11e04f80468097 0x142024c09f0091)) (q (w 0xa402740518052 0x14e0148052809f 0x1cb20d8c02d0361 0x1d8c018472d803e) (w 0xee014803a8063 0x26a39cc76b0e71 0xdac48f409b8eda 0x1cf63c2873c8ecb))) (q (q (w 0x1d2a3a2c77d0e89 0x1e343ab474b8eea 0x1d6e3b8875a8eaf 0x1d7a3aec7810eb9) (w 0x1e843b0475f8f22 0x1db63cc87a68ec3 0x1eba3c2c7890f55 0x1de43d947a78f3a)) (q (w 0x763ca801c8f57 0x179a3d7c1c111e1 0xeba3d9c5df04c2 0x70c47b47b78862) (w 0x1efe0d982ea8f77 0x1f0e2ef87b30c2d 0x1f1e020803f0b55 0xbb23e5c0710269)))) (q (q (q (w 0x1eec42f47cf81ee 0x29c02947d39072 0x1f5e04a855c80a7 0x1f6e2fc85ef1131) (w 0x1d7c48fc5750b11 0x29ce2f7858894e3 0x247c44f4a75942a 0x29e60bf813494ef)) (q (w 0x279442589af1091 0x29f62f7889e94f7 0x143c43c4a7794ee 0x15ec4ce4a7f910a) (w 0x10401e84ce933b 0x11fc23d83ae9503 0x2a1653185de9507 0x213442f89e51151))) (q (q (w 0x2a260f985aa950f 0x2a2e14682910369 0x2042546c5ef1091 0x204a547c2ff05fa) (w 0x2a3e5478829060e 0x2a46248848b11a5 0x15a42b3818f031a 0x1f4440288a11046)) (q (w 0x1852549c7971112 0x11fc20b4a95847e 0x156c00a4a9788ea 0x143c43e4a998ab2) (w 0xae416f4a9b9112 0xc0c17d8828953b 0x24ac28c88d2953f 0x4ec27a4aa18ad2)))))) (q (q (q (q (q (w 0x24a437387090322 0x12ac28685670ad2 0x2a8e06a89b48277 0x1464552c3c10975) (w 0xcf436786e1154f 0x15dc2bc80d7019e 0xacc33d82d5141e 0x64436b87089553)) (q (w 0x1bee37d86f09557 0x1cf2556c2b30cf5 0x1fcc00a80110026 0x294050856c8fe7) (w 0x2ac624983f6955f 0x2ace1b1836111a5 0xb8255ac4730945 0x143425e4ab786be))) (q (q (w 0x2aee0eb899c9573 0x82c10481a303c5 0xcf40df82d083c7 0x2afe07882ec957b) (w 0x22ca560c48d0acd 0x15ba561c1d503a6 0x3c42664ac58322 0x1fe43e288d2958f)) (q (w 0x181c03087529593 0x22c422288d08ea7 0x11a44694acb8b1a 0x12ce2598008959b) (w 0x26ca4d0c5e91341 0x1b3a567c4ab0a1a 0x2602568c4ad095e 0xbb2569c50d0956)))) (q (q (q (w 0x208c56ac0f1061a 0x2b6631188ba95af 0x12de33a84b70b19 0xacc55e4adb85aa) (w 0x234256ec303157b 0x221a56fc51d0a32 0x1682570c8830c46 0x14445524ae38c72)) (q (w 0x33c36786e1154b 0xb542bb857901ae 0xacc0e1867b15ba 0x12ac3fa87870f82) (w 0x11ec5094ae58606 0x248613b892095cf 0x283a574c1c30b1d 0x18d45654aeb8386))) (q (q (w 0x2b2e0e18573139e 0x16aa576c33b15d5 0x1141fc4aef87ca 0x54008803e95e3) (w 0xcfc06b82d295e7 0x8d42f04af58566 0x2be606a89fc95ef 0x159a57dc3bf0b1d)) (q (w 0x1bb456f8afd9252 0xc8a57fc7050e0e 0x392580c3251242 0x1bee1708a5b0df6) (w 0xb4c06787d1100a 0xed425d4b038566 0x33c25e43b5895a 0x2b6c5544b05895e))))) (q (q (q (q (w 0x22554c2b30386 0x1b8456f83b5160a 0x2c1e37686f11162 0x1b8456f83c10985) (w 0x1b82584c6ed1162 0x12f42618ad10782 0x2c2c1678b009617 0x6f457a82b3160a)) (q (w 0xe861d0867a9603 0x2c2e138827b0409 0x258e1df89630975 0x226a586cac71099) (w 0x28c1054b0f8aea 0xa6c1014b11813e 0x123424881a90092 0x644090856f0652))) (q (q (w 0x1c5c37086ff15be 0x1bb445886db0e0a 0x14fc29e8b0b160e 0x2bd447e86a50d4e) (w 0xb5406a80cf157a 0x64455042038566 0xefc25f448d95fe 0x2a861ad8abe91fb)) (q (w 0x2bfe0fa83e715e5 0x3c44b0c4dd12c1 0x2aa61818aa89627 0x35418082b305a9) (w 0x12bc3694b158386 0x2b7c4c08b17895a 0x221c30e88849633 0x1b562bc86d49637)))) (q (q (q (w 0x134a58ec3df0b55 0x16bc4994b1f87be 0x1b841da86d29643 0x12f21dac0d30196) (w 0x22c456f83b5162e 0xefc1fa43b58dda 0x1b8406686d29647 0x12f425d83c10772)) (q (w 0x1bb44588adf162e 0x2c961e683f2819b 0x275a57ec53d15f9 0x8ac1934b278a36) (w 0x181430188c49653 0xb4c06781209657 0x2b1a596c2b315ea 0x173c1154b2f89be))) (q (q (w 0x2bae1818aea8b9f 0x2232598c6050dc1 0x6442b64b33964e 0x2cd638388b11252) (w 0x1b5c05987030241 0x2cde1598abd05a6 0x2344458853d1669 0x2cd61b08363157a)) (q (w 0x45a550c30d1541 0x24440814b3981e2 0x8aa488c0230042 0x2aac2b645cd8b9a) (w 0x14f457e89290a3e 0x208c17a8abe9677 0x15b259ec3030602 0xd6c59e44898912)))))))) (q (q (q (q (q (q (q (w 0x1eec181835f109a 0x234459d88b0967b 0x2cfe55f88109677 0x1dda560c51f1581) (w 0x4c3b6495392a6 0x2d0e009874a9683 0x41259bc16b166d 0x4825a2c16f02ca)) (q (w 0x1a9a0b4c169016a 0x2cba5a3c32509de 0x11242514b2f8a6a 0x2d2e30286909693) (w 0xae455b4b4d8686 0x2d3e30287ae956f 0x2d46494846d07ed 0x2d4e1b183611161))) (q (q (w 0x2d5641286c11041 0x6442b78a91157e 0x14f429f86ed0e0a 0x1ea25abc36106b6) (w 0x2d5e1ad8b57157e 0x2a445acc7051589 0x1ea45aa8b5b8dda 0x14f429f8b57061a)) (q (w 0x8c2614b5586c2 0x208a5aacb55004e 0x2d5456e8b579542 0x2d761818af496ab) (w 0x80a5aacb5516ae 0x1f32101c3030386 0x1f543dc86c11562 0x2d625afc2030066)))) (q (q (q (w 0x18ac2498b598dda 0x1f4443786c11142 0x13741e68b5f114e 0x13ac07884cd09a6) (w 0x2d8629e853f0a6a 0x2d8441187a90405 0x17842194b6189d6 0x1a7429783ad08f2)) (q (w 0x3c4281850909a6 0x229c4118225023a 0xcfc5ae8323064a 0x186429a82b316c2) (w 0x294050856e96c3 0x2d825aacb5516c7 0x2d565aa86a516c6 0x1c1c3e6849111a1))) (q (q (w 0x159c3ea81910d82 0x2d7447f848d0ad2 0xd841b1830315ba 0xd6c56b8b618d4e) (w 0x2b5e5aa8aaf0d4e 0x1bb436d804707ed 0x20da5aac4930c56 0x2a843528b550d82)) (q (w 0x134c26e83cd105a 0x14fc29e80f1099a 0x20443d687e10a6a 0x2d5455086a696ab) (w 0x2b5e56b883b1022 0xed401a80330205 0x2b7447f82d50372 0x2d5606a83010566))))) (q (q (q (q (w 0x2d9606a82b31369 0x2626159833f1311 0x1c5c22282990ccd 0x2d4c3768a9111a2) (w 0x14f429f83610d42 0x199c58086a48ccf 0xb5419e86c1106e 0x3542618af505a6)) (q (w 0x1dcc3d68839060a 0x14f458a883b0fc2 0x199e27582b30a7e 0x2c065b18afd16a9) (w 0x2a4a5aac1b905a9 0x229c3608abd01fa 0x1a9c1b083631602 0xcf45484a938602))) (q (q (w 0x20dc57a82d30ace 0x20e418280d50d82 0x20ec3f087730f5a 0x1a9c1b183611526) (w 0x199e1598ad70cce 0x212c38284911589 0x1ec436086ed166a 0x14fc1af8361109e)) (q (w 0x1c1618188ff0a7a 0xd401b82e50f61 0x2d7438282e58406 0x18ac5ad47058566) (w 0xcfc19e86c11142 0xd7c17b88bb1606 0x229c3cb87d1109a 0x14f429f84eb0e0a)))) (q (q (q (w 0x8ac194470596c6 0x1c1658a8704958b 0x22c416a81a3162d 0x2a7452d80d51302) (w 0xd7c45d8b050df6 0x1eb441c8829153e 0x14f438287e10ee6 0x2d82382c2b30a7e)) (q (w 0x2a1c41487e51526 0xc84333870513ca 0x1c1656a87a88ccf 0x2d7a549c35b16a6) (w 0x1ea407884cd09ba 0x2b7c54982030072 0x13ac1818add11fe 0x2afa549c53d0a6a))) (q (q (w 0xc340898ad7871a 0x2c0626e805301e2 0x3c428184cd148e 0xfdc3f64b5b9046) (w 0x13745b1c3cd16bf 0x1f7407884cd09a6 0x142c5ad8a93013e 0x2d4a549c5610a6a)) (q (w 0x2b7c172835f0f62 0xacc1818add11fe 0x18ac45042e58a7a 0xcf456f86c11162) (w 0xd7c17b88bb1606 0x229c3cb87d1109a 0xb9629e853f05ca 0x1fe44b08b6309a5)))))) (q (q (q (q (q (w 0xb8454e80df03ae 0x1f943ee830306be 0x2a4c172809f100a 0x158429a84eb0566) (w 0x3c458084cc85cb 0x2a4e55e8ade92c3 0x20a2172cb1505c9 0x22c2550c35f1542)) (q (w 0xc94125827715be 0x2c0635282778652 0x1f8429e853f1542 0x2c02550c7ad0ee6) (w 0xb4c19e8adf16a6 0x2a84408830501aa 0x1eb441c8503023a 0x14f417287e10ee6))) (q (q (w 0x142c15985350a7e 0x123438287b085cb 0xc0c56e88ff155e 0xd841b1835b13ca) (w 0x2d5c426448d8d4e 0x1a9c4f2851d091a 0x1c1619f8a52891b 0xc9a246cb150919)) (q (w 0xacc5078b2d0492 0x2b5440848ff867a 0x279441486a706b6 0x294c18288fe94a7) (w 0x18a445886ff15be 0x1eb441c86c1106e 0x123441d87e10ee6 0x1a9c351836306c2)))) (q (q (q (w 0xb96275866705ca 0x64443d8a910add 0x1b9c56f87090d82 0x2d74101836116a6) (w 0x21fc43e8b1515ba 0x1e0c3de87f1105e 0x80e29c853f0a7a 0x4ea246caaf16c1)) (q (w 0x123443e87d1100a 0x1236353836106c6 0x1fc443e83031669 0x147428c87830f7a) (w 0x2c54353848d0a1a 0x14344c0813a891b 0x1f843d6882f0956 0x1a9c1b18361091a))) (q (q (w 0x150a09dc2e50406 0x2112101c6e70e92 0x206c1ad835f15aa 0x1a74523850285cb) (w 0x89442285e112c2 0x5b40b8832905c2 0x187431588850406 0xb9435289230c32)) (q (w 0x1f0415986c1110e 0x14d441883030fea 0x2482172c4eb1036 0xc9419180cf02da) (w 0x21d2246c2b305a6 0x2a8c41882e515ca 0xb9641883030566 0x2a8c4228ad51035))))) (q (q (q (q (w 0xb944f286a706b6 0x222c41888890606 0x1c1209dc2b30276 0x1b0442542e58566) (w 0xcc55887b88a87 0x7c417546678072 0xdc0e182068e0b 0x7dc2d542078066)) (q (w 0x1ef60228b508e93 0x23fe2b6843f0ad1 0x39a490c17f0a0d 0x1144b481050192) (w 0x294e593813a92c3 0xd045298aeb1061 0x2c9c4444a538276 0x213a09dc13b14a6))) (q (q (w 0x1402529c30f0d7a 0x11e421949219242 0xea41fd83c49543 0x11ce23984a49547) (w 0xc044c48abd11a1 0x2b9626d88b89563 0x18a45a98a931389 0x19ea549c3010d46)) (q (w 0x137c4e94b01962e 0x1cc41e949d381e2 0x2bcc07982ec9607 0xf740fa81f70f4e) (w 0x16cc2d085a307b2 0x2092079c80b0f3a 0x3cc4388a93157e 0x294c30c8623112a)))) (q (q (q (w 0x2794351835b109e 0x1e6c40487d50d4e 0x24ca079c6c71146 0x2b7c5ac43d98b66) (w 0x2af457a88b11522 0x213c17b88bb0c56 0x14f458a8825165e 0x20243ea80f30a7e)) (q (w 0x3ce36388a30f36 0x3ca3cec1cf1271 0x20ea079c13b0d7a 0x3ce09d80f30d7a) (w 0x297c348851f1661 0x2462529c34113ae 0x6e41154a938682 0x2945484b2d864e))) (q (q (w 0x1ba42f087fc9523 0x1864315822b0e2a 0x9416b4b2f844a 0x2cdc5964b318046) (w 0xc044be48f791ee 0x3ce59380f2965b 0x23da59ac2990cd5 0x1ba438a83410566)) (q (w 0x6ae0d585cc91ef 0x1af44458a93110d 0x4ec36380f30276 0x1244222866281e7) (w 0x223455488a88277 0x20f440687d90f3e 0x3cc45586bd01e6 0x2aa61a08aea8b9b))))))) (q (q (q (q (q (q (w 0x22a436389191149 0x20f42e683411552 0x112c1e245cd81e6 0x74c2cb4aeb8756) (w 0x13745634b378afa 0x12f25acc53516af 0x12bc05880b504ee 0x2c615c82e10df6)) (q (w 0x1a4213bc51b12a1 0x2d761a18b5b8c02 0x2d864ed8ac10dc1 0xd1629083450d25) (w 0x2d8e28f85ff0d1d 0x1b525b3c62b0d49 0x17ec16a858b0192 0xacc5588b698386))) (q (q (w 0xc0c3cd88090faa 0xa5c57683989563 0x1240ce830d03c6 0x1b7c3858ab1104a) (w 0x188c3148b530de2 0x229c451884f0606 0xfac36187d51012 0xd841af836306b6)) (q (w 0x22e2558c6a70d46 0x2aca576c53509aa 0x24fa5b4cb5316d2 0x2bb444a8b6908d6) (w 0x20243ea82b31312 0x2b7656e83030f36 0x2b7441284e3158d 0x2b7629a835f109e)))) (q (q (q (w 0x2d92576c0d5097d 0x2a744274b658606 0x16ac26881cf01e2 0x2d9441284e307be) (w 0x1a9430c8623112a 0x229c451830315ba 0x173455885350d86 0x26240c989609563)) (q (w 0x13644de49618606 0x209456ec19d061a 0x1b9c37e870912c2 0xd8c1b0884f0c52) (w 0x157c35389e50d46 0x229c40487d500a6 0x2bc237ec8711146 0x2acc2478663088a))) (q (q (w 0x11ac1fb49618d42 0x1c240c94af19252 0x3544b481670dce 0x2bc44b086a50c56) (w 0x1f542af80451312 0xc0c55e879b1012 0x1c5405a8ac48e13 0x9ec30e80870df6)) (q (w 0x22ec0e8892302e2 0x213c1af82e1153a 0x20940ce84d9137e 0xc0c55e86fd0e12) (w 0x202445388a310e2 0x14c15986c30faa 0x2ba237ec5cd1562 0x1b82384c3c10bf6))))) (q (q (q (q (w 0x2af457a82d51196 0x1843a149618566 0x1a924dfc49512d3 0x70c5884ab18c3a) (w 0x2b161df8990957b 0x19a2578c36116cd 0x1732588c0a50146 0x1bf637e883b0d86)) (q (w 0x223a5b2c67d1145 0x2da635189af0c46 0x17325b5c1c313d5 0x1bf637e8b6d8d92) (w 0x1a9a554caa91141 0x2ca259ec6fd167a 0x1b8447b86eb09de 0xd0459886a11622))) (q (q (w 0x1a92277c2e50566 0x6e42778323165e 0xb942f485ff0bda 0x2d7459882d115e2) (w 0xacc18189d70d22 0xc843e941b98682 0x208a277caa90372 0x13bc18082f7161a)) (q (w 0x13be55481b90a6a 0xacc26c8b2d1045 0x2aa427781b90682 0x6e637e85cd167a) (w 0x29405185f90cd5 0x173436481b889df 0x1f4e54988368373 0x9260d282490455)))) (q (q (q (w 0x1bf637e81b90fa5 0x1c1c07381930201 0x12ac27a40e78df2 0x27c1fc87ec8327) (w 0x1b2c2e647d3814a 0x18e42d148f78dfa 0x2c362a089449553 0xf2594c19d0235)) (q (w 0x2332596c013002a 0xadc16948cd8af6 0xc4c10f4b2f8192 0x9e41714b3183de) (w 0x5cc4584b3d85c2 0x3ea5b7c46b16bb 0x19443574b7182f6 0xd041694b738ab2))) (q (q (w 0x2dde13c893896eb 0x17e433183ed0b11 0x2dba1f6c6230ae6 0xe6c1e94b7991a2) (w 0x1b6439a858908d6 0x5cc2b985f91622 0xfb401c86a516ee 0xfb631186a308d6)) (q (w 0x16525bbc03916f1 0xfb62b9862307da 0x2de62bc82b50cf5 0x230a5a5c3471695) (w 0x113403a48c3837a 0x2dee281850902ba 0x1fdc00980110f09 0x2dfe33b82d096fb)))))) (q (q (q (q (q (w 0x97e199825f0671 0x44a5c0c1c5134d 0xac014819701da 0x2e0e23d850681db) (w 0x23125c2c5f90039 0x10625c3c3c10772 0xa4036841508e6 0xfb43ab4473805e)) (q (w 0x2e2e2728b289713 0x23125c6c5b30f19 0x12fa5c7c5770af2 0x2e2400e4b918cea) (w 0xac0148b389727 0x1d5c4db874a9673 0x3400585ad0b76 0x12b446149b7801e))) (q (q (w 0x15e43674b95895e 0x2e3c4794b978aee 0x1dac3b1801f0e12 0xab41114b998386) (w 0x2e760e1858a9737 0x2e6e014802d1735 0x15ba5cfc1c3134d 0x130a5d0c497031e)) (q (w 0x12ea5d1c2d50b0e 0xb522c0c67b0b02 0x2ba40e18ba58972 0x2ea62c284be974f) (w 0x17825d5c5590135 0x296c3524bad847a 0x2ec64588baf86ca 0x177419a4bb391a2)))) (q (q (q (w 0x7ac1b982f0976b 0x2ee60148adc976f 0x1a8a5ddc3410d21 0x13325dec6290a7a) (w 0x138c08a4bbf89ba 0x4560158029033a 0x25f24a1c6291285 0xd8c52b4bc1860a)) (q (w 0x2f0e1a8833094af 0x1ae43d382770039 0x3c006800b0d66 0x107a5e2c6bb0f12) (w 0x2c9c3c44bc7873a 0x2e2c3cc4bc98efa 0xbd417c82fb0ee2 0x2ca25e5c02b0052))) (q (q (w 0x1232594c02b0052 0x27944918b4705ca 0x1dac3b189d70d4a 0x2f2c1a0835f0572) (w 0x13645944b478f42 0x1de45a38bc89797 0x2ca25a3c77d178a 0x19f43d34bc98636)) (q (w 0x340078b47179b 0x1b545804b478016 0x5c452d80e11162 0x248c17082df0346) (w 0x7c16a89e50d4a 0xd7c15c876b0ec6 0x1db43d080d505fe 0x386007800d0016))))) (q (q (q (q (w 0x295c35289230161 0xd7c3b58763003e 0x258c223858e9603 0x15dc3c08961077e) (w 0x37c0e8867b022a 0xb5417082df096e 0x1dac3b1801f0386 0x2c043c4835f0572)) (q (w 0x1dc43d0876d05f6 0x2c006800f01c2 0xc5c4f18112822b 0x1e240ce81150eea) (w 0x38417d87711602 0xae41af8b470eda 0x3c006800b0efa 0x2f143d0802b0052))) (q (q (w 0x1a6428040e18ef2 0x90c04d854f085e 0x8640bd8281026e 0xd6c0e783330662) (w 0xb406f82e105c6 0x1a4014800d0016 0x1de417d82b100d6 0x45618b80e106a2)) (q (w 0x1e04254894d0909 0x10bc2db86490b3a 0xa24121809b03fe 0xd6c1998331026e) (w 0x86411181cf05be 0x1a4014806d005a 0x3841a8877900d6 0x2c360801d0f12)))) (q (q (q (w 0x104a0e8c00f001a 0x121c249875d07ba 0x19242ef85e90cd6 0x34005821103fe) (w 0xa5c0178029001e 0x1e044d085de8953 0x17024a6c5b70c92 0x12a410f894d09ba)) (q (w 0x90c04d8137085e 0xe2415083330662 0x6240cb81d1052e 0xb408a8113022e) (w 0x1ac034802b0052 0x1de417d82b10d02 0x2f2c3c480e106a2 0x2c18b86c1003a))) (q (q (w 0x19ea015c00f001a 0x1b5c39141158b0a 0x53422181d18696 0x1dac00f8981097e) (w 0x1b0c3d3438981aa 0x12a6005800d001e 0xd945268a5b04fd 0x2b4437681a3034a)) (q (w 0x9fe3b58763003e 0x15bc08384930095 0x25340c7834a929b 0x2bf413f86db0e42) (w 0x74213fca5904aa 0xe2413f851d0a32 0x3544be82d504aa 0xbec158876b003e))))))))) (q (q (q (q (q (q (q (q (w 0xd6c08e833284ff 0x13d629c86a709ea 0xc84254827f0f11 0x9fc360879484ff) (w 0x2c3d3802b0eb6 0x2f143d0800f001a 0xae100877901c2 0x3400589510039)) (q (w 0x180c5d9427f801e 0x297c52c8afd068e 0x1d8c00f86930d1e 0x12a617d82b10ed6) (w 0x12a44a6c6cb0f11 0x2f143d0877904fe 0x135420c427f8056 0x12a601780290942))) (q (q (w 0x12a44b0c51b0f11 0xc5c59444a98b7a 0x10541ef8b8892c7 0xa4007800d0016) (w 0x16dc5c449a1805e 0x744b084d51342 0x3c006800b0952 0xd9c07182e08953)) (q (w 0x26861a38b5a81c7 0x1b840de8ad1097d 0x148c06a82d5077e 0x278e3b58763003e) (w 0x258c3ad80d11696 0xac4007800d0016 0x346254878105f6 0x278c4b1c4d90ee1)))) (q (q (q (w 0x1e041588b4b0a4a 0x1de406882fb0952 0x9fc5e287a10056 0xae015827f12c2) (w 0xac4168868d174d 0x1602068c2fb0386 0xac434782d5096e 0x3460e180d105f6)) (q (w 0x2ba413fc4430d1d 0x5c435344a98c06 0x232a2c0c36705c2 0x1634465c5790aee) (w 0xd2c39286e9088a 0x1dac3b1801f04b2 0x232c5ce49618292 0x7c16a82d112c2))) (q (q (w 0x70c17d82b10ec6 0x1b6c06a80489197 0x9641058ae9077e 0xb440a4834b04a2) (w 0x70c17d82b105aa 0xc8406888cb0e42 0x232e31786ec81a3 0x2c01580d10e95)) (q (w 0x3843bc800f001a 0x1e442f78a708057 0x346007800d0016 0x23d2070c1f90b55) (w 0x2e6a47ac0d50386 0x1dd418c89618b76 0x1e561f6879511ea 0x1a3c28d86c90f11))))) (q (q (q (q (w 0x16d45cd801d0bf2 0x3c006800b0632 0x278c47a874a93c7 0x2f143d087950f1a) (w 0x2c007802b0f32 0x2e323cac779001a 0x1b1c00e847307da 0x3400584e71792)) (q (w 0x33c59549e3801e 0x2ba42bc857701ae 0xbdc0e188f3136a 0xac43b58763003e) (w 0x13945e44a71877e 0x19d44d9851b0f12 0x258400e85f90b12 0x1e041df8a710eea))) (q (q (w 0x1e543b8831b13c6 0x1e645e287a10ef2 0x34005800f0056 0x2c0158799179a) (w 0x2dba015c00f001a 0x248c10147798da6 0x15dc00447958d4e 0x8f41bf833893c7)) (q (w 0x2c0611e85e694e3 0x1652595c2890bc1 0x13242084b4788d6 0x2e2649186fa96b7) (w 0x19a25c6c1ed0b51 0x144c25e4bb38926 0x249439e4bc58956 0xefc5c889769793)))) (q (q (q (w 0x126623084989723 0xaf45e5c4af0cf5 0x2f3e1bb87a0857b 0xe625e8c2b70cf5) (w 0x24925e9c30d033a 0x24da5eac0f109b2 0x2f661868bd781e2 0x2f6e0b281670d4d)) (q (w 0x177a5eecb6f0d45 0x2ca25efc5010906 0x2ee401544e389c6 0x2ca4182875a9653) (w 0x2ca6007800d0016 0x1d5a5dccabf0055 0xbbc3c881ef0c5a 0x14e439e80f11236))) (q (q (w 0x4d404d86a70d4a 0xddc1b583730f42 0x3c006800b06b6 0x3b601580ed00d2) (w 0xbd418187751772 0x2ca43c483050ee2 0xb42da8b308f23 0x2f32594c02b0052)) (q (w 0x743c08a05940a 0x2ca43ab85bb0b7e 0x2cc6007800b001a 0x2c00e8939179d) (w 0x73c015800f001a 0x2ee6014802d043e 0x2f3e18080f10ee1 0x2f86217863b0bbd)))))) (q (q (q (q (q (w 0x2f325f1c2f51735 0x1d5c5f1801d07da 0x340058a251662 0x1e443cc82f5001e) (w 0x2f3c3a54b318056 0xbd401582ed1662 0x2cc6006800b001e 0x1d7c3c4891d0e79)) (q (w 0x2654285851b0a26 0x19f43d3834113ae 0xdd43be81350136 0xac034836b06e6) (w 0x2c00787910f32 0x1e8248ecb31001a 0x1e443cc891d0d6e 0x1e2407685cc8f23))) (q (q (w 0x3b6015836b0efa 0x1e6635781831755 0x12fc06780d71731 0x17f40e188f30cea) (w 0x24761df8ae9077e 0xece1d985770b19 0x34005891d0039 0xa5c339491d801e)) (q (w 0xfcc1028b31890e 0x2b8c2d183cd039e 0x15d43c6875f0c72 0x2ba42c689010bd2) (w 0x70c007800d0016 0x1e3631686a487e7 0x24743c883bf07e5 0x156435743f38f02)))) (q (q (q (w 0xbb430c80f90136 0x15cc5dc87a10b2e 0x73c3ab801d1272 0x87c0f581ef1736) (w 0x2c01683f30eea 0xac014800f001a 0x1d5c502801c87e7 0x340058b2912c2)) (q (w 0x19dc4794775801e 0x2e6248ec1c3136a 0x7406b80cf0bfa 0x2c4db891d15d2) (w 0x1d2c1df800f001a 0x34005800f0eea 0xfce1f987810f22 0x1cf425585130975))) (q (q (w 0x3400580d11236 0x3544b140d1801e 0x12ac29c84bf0f12 0x14ac07684e88eeb) (w 0x1e9c3ba873d0a06 0x1e84353853501a2 0xdd41bb81350136 0x1a41ad836b06e6)) (q (w 0x3c006800b0056 0x2342068c781077e 0x51c47980e7038a 0x111c33a84af17b6) (w 0x2e4426184bf0202 0xb6c3b5801f01aa 0x39e1df87910056 0x1e823bac2911655))))) (q (q (q (q (w 0x13a42af80e70d76 0xbb406f80f10eb6 0x2c1f9802b01a2 0x3463c0800f001a) (w 0x1e9a1f9c51b15f1 0x1aec3c483f30d66 0x3c005800d0eb6 0x19d45ca88f287e7)) (q (w 0x130c25f84470a3a 0x1d8c00f80d51722 0x2f223b1c3bf0ed6 0x39c25f80df0956) (w 0x3c006800b01aa 0x1e843b18789077e 0x34459c875b07e6 0x3c006800b0056))) (q (q (w 0x9042f040d18f02 0xac0768abe81cf 0x3b606886b309c6 0xac1ba80f905d9) (w 0x25f4108898c87e7 0xaba271c2b30b9a 0xe6414486c10422 0x1d8e03583510662)) (q (w 0xbac3b184e30ef9 0x2c006875b0056 0x1a40cf86b3001e 0x74485875680d3) (w 0x1df42e685bd0b6e 0xfcc034835b06d6 0x1e4401580ed0d86 0x34005800f01a2)))) (q (q (q (w 0x1d5a034c6b30f42 0x740f783f39272 0x28a41cc86c1055e 0xbac14481cf0d86) (w 0xdac3b283510662 0x1e84076802b00d6 0x3c006800b0d66 0x73c1f9801c80d7)) (q (w 0xb410f8b9b03de 0xa4007800d0016 0x2c543a5402d8056 0x1d6c035877d005a) (w 0x1acc3d0806901da 0x3c006800b0f4e 0x9c413786a480d3 0x814374871b0536))) (q (q (w 0x70c2548b4b14be 0x7ea00fc76b003e 0x7c4a6406b8eea 0x1d141b582eb039e) (w 0x1e44015865d0f76 0x34005874b00d2 0x19dc5d3401f801e 0x17e43c88951173a)) (q (w 0x1d2c00f801d00d2 0x7e007800d0016 0x2e4a076c3ed0039 0x7c01685bd0b6e) (w 0x344007800d0016 0x7ac3cc401f80d2 0xbb42cb86190056 0x1d5c2b982eb039e))))))) (q (q (q (q (q (q (w 0x7c3d08377144a 0x3c005800d0056 0x60c5b9809a805b 0x170c0fb859b0d5e) (w 0x1adc17682eb0d72 0x7c3d08377005a 0x129420940698056 0x1abc2cf86510137)) (q (w 0xbc014806d098e 0xf3404d43f388e6 0x1d5c0fd893b0132 0x2c35c86bb07e6) (w 0xa4007800d00da 0x73c0158377005e 0xbb4175802d00d2 0x34400f87a106ee))) (q (q (w 0x3e4179401f8056 0xb61f484d28053 0xe22017c5530999 0x162c25e82590d1a) (w 0xb6433b86790566 0xc2c3a581c305aa 0x3c006800b01aa 0x2e00f87910056)) (q (w 0x177a006c5b11269 0x192c5d6400f8c72 0x2c186877080d3 0x2472005c02b003e) (w 0xc2c178401f81aa 0x6f415a82d48057 0xc2c1b58a2480db 0x3460dd88c48137)))) (q (q (q (w 0x2c2c2cb41fb8382 0x94c468438983aa 0xfce56188b1040a 0x34647887af01a1) (w 0x7ec068838907e5 0x18e42d240d18ae6 0xf041dc88c283f7 0x7860d481e087e7)) (q (w 0x1f1c3ab44738652 0x16aa271c6190c46 0x118c5ae45a58c8e 0xbec15882d08ec7) (w 0x138e00584e28ed7 0xcd20a9c1530269 0x12a3b8c15d02aa 0x2c46c47758dba))) (q (q (w 0x1e0600588be8efb 0x236a03ac00b00e9 0x2c1ab47898016 0x1e460058a6286af) (w 0x1f1a30ac00b0c29 0x2c02047998016 0x1e860058a808083 0x24a01fc00b007d)) (q (w 0x2c01e40938016 0x23e005808e807b 0x2423e3c00b1509 0x2c54a40918016) (w 0x230e0058af2917f 0x2cb2462c00b15fd 0x2c5bd48d98016 0x54008875a8017))))) (q (q (q (q (w 0x140a46dc7df0026 0x256416f494d9706 0x2dfa4acc35f1176 0xaec00449618b06) (w 0x942c742bb857a 0x543d542bd804e 0x258e3f380130022 0xd1c1b486f30dc1)) (q (w 0x180c1de498d8682 0x26de0f685a2877b 0x159c0b5827d1181 0xefc0c986a715fa) (w 0x14e451b84bb0782 0x12c625884b2940b 0xb1c259c5830cf5 0x2a061378b6694c7))) (q (q (w 0x176c13288d50c29 0x2a1611f85e491ab 0x1e0254ac5eb0ba1 0x19dc16a4af386b2) (w 0x18ac3544af98b1a 0xad45aa4aff86ca 0x2ca652181f8962b 0xac415989d50fcd)) (q (w 0x2cae099850693ab 0x1a3a596c51b12f1 0x25a424b4b398a26 0x1624531858c92d3) (w 0x2d56301868e94c7 0xcda5aec5ef0b15 0x84c1764b678266 0x5341694b7385e6)))) (q (q (q (w 0x2dfe0c6856896f7 0xc144be80d512a9 0x25f62a2857092ab 0x17225c1c0ad0152) (w 0x2e4e2d585a10426 0x271a5cac4310a01 0x11bc3314b999752 0x9544c94b9b88c6)) (q (w 0x163c2bb85790a46 0x25dc5c886910d1e 0x17e459c4993877e 0x2e0c40187f3174f) (w 0x22404684d50d96 0x1b0c40580670116 0x17e436588029753 0x202c5d487ef1326))) (q (q (w 0x1a924c9c7df0d86 0xd943524ba98c6a 0x12ea5d6c62b1757 0x1a4a1ddc5230776) (w 0x180c4054bb98a4a 0x202c291868f0d86 0xd245664bc98d86 0x268427986a315fe)) (q (w 0xbd415885810d26 0x46c3d2809d0ed2 0x1fcc28984bd018e 0x15c45c187e70a6a) (w 0x1b2c401806715ba 0x29c0458089011a 0x1b0c40580ad0152 0x2f2435d880f1326)))))) (q (q (q (q (q (w 0x25f2566c99309b2 0x12ac03387f309b2 0x2a40458089011a 0x2b65668993015a) (w 0x72a4bec3ad07d1 0x264e1118221035e 0x1ffa566c5fd0dc1 0x2b762fc88030b5a)) (q (w 0x12225c1c1cd0369 0x1b1c40144898a7a 0x19f44054bc987da 0x294425d4bc99792) (w 0x202c56e86d094a3 0x1fdc5e487fb0cfa 0x15cc2c44add815a 0xe6450681129793))) (q (q (w 0x1dac16a833b018e 0xac405580a9014e 0xac456a87e6941b 0x1b0440549d593aa) (w 0x267c111851b0b82 0xefc2e681cb0986 0x36c3f787eb002e 0x44c26e8937018e)) (q (w 0x18c18689c101e2 0x2ac05480a700ca 0x2b7405687f70d3e 0xe6452481129383) (w 0xb7c171835b01be 0x70c3f18219039e 0x2a40538a0d036e 0x201c17d89d50156)))) (q (q (q (w 0x24ac45842e395ba 0x1c1c0728191167a 0x12dc33d86d50df2 0x70c16a80d7019e) (w 0x296417183170fc6 0x1da44e087e705f6 0x2b43fb87a5013a 0x275407e8add100e)) (q (w 0xc2c1b5839885c7 0x2e8a25bc0ab0152 0x293433286690ac2 0x27061588aff0c56) (w 0xa6424586290cd1 0x2c6438c89c1076a 0x1fdc3d2809d0ed2 0x71403680e3015a))) (q (q (w 0xb8c3ef830505aa 0x27061588add100e 0x275624586290cc5 0x1b0440180d51381) (w 0x1f7c1a884b70fce 0x1b324e0c20105c6 0x2b74056869f0cba 0xac40718bb0941b)) (q (w 0x12dc46887e71493 0x1a44347833b0a3e 0xc143d2809d0ed2 0x293605687f714be) (w 0xc143d2809d1491 0x1a9413c88d69493 0x6f40ef4b198c6a 0xfc41f7858d0b32))))) (q (q (q (q (w 0x15b43538497168a 0x2c64458818d0a7e 0x289419d87fb12c2 0x1f9c185836b096e) (w 0x23443a1870d1492 0x293430180610dd2 0x1e9404e8769141a 0x202c5a58a5f0402)) (q (w 0xb8c3ef83051382 0x2b7440380ad0fee 0x2d4407f898e896f 0xe642d187ef039e) (w 0x1ffc348833b1266 0x200c39585b106d2 0x1fec30c86290dd2 0x2514351835b0a3e))) (q (q (w 0x14f4491892b15fa 0x2d2c25b8083010a 0x1fac4e0880b14be 0x2ac054809d0ed2) (w 0xb8c3ef80ad0fee 0x25c42d888028107 0x1a8c3fd87e70c52 0x29c29e894513ca)) (q (w 0x21605687f70156 0x68457880c91165 0x1fbc40182d50766 0x16dc2d881b70396) (w 0x1da41858971133e 0x2ac053809d00ca 0xb8c3ef83050f4a 0x20c0428a570566)))) (q (q (q (w 0x2b43fb8add100e 0x1c2c0b484728153 0x296c45886f10dfe 0x22ec1708a9d0a72) (w 0x2a43f3835f13ca 0x8043d2809d0ff6 0xc144c48a570566 0x20c04282e30fbe)) (q (w 0x2b43fb8add100e 0x5a412483288153 0xe7c37f86f50b1a 0x296c31689871162) (w 0x22ec1708a9d0a72 0x1e9404e835f13ca 0x1f7c182898914ae 0x2b43fb808505c6))) (q (q (w 0xacc05485730cf6 0x3fe56e88070106 0x134c111840312f9 0x5c07b81cb099a) (w 0x1fcc2818501026a 0x18c04685350a72 0x29c045808900ca 0x19c05687f70156)) (q (w 0x1a8c3118a0880c7 0x18e185859100c6 0x202c5298b190dd9 0x2a407f87e700c6) (w 0x20c1908a57010a 0x1fdc3d2809d0ed2 0x19e44e34063815a 0xb8c3ef830500cb)))))))) (q (q (q (q (q (q (q (w 0x1f8c0e18add100e 0x14fc2b6406780c6 0x18cc5658497031a 0x1d0c1cd83b30b2a) (w 0x1b8403082b70d9e 0x2d2c1f68b790cf6 0x1e9404e876914be 0xb8c3ef80ad0fee)) (q (w 0x70c48084450ae6 0x19c03187e3139e 0x2b7c5ee86a48107 0x2604311893f0bfa) (w 0x20c40586c11006 0x15cc4e7838900ce 0xc143d2809d0ed2 0x1f8c0e182e30fbe))) (q (q (w 0x201c05687f700c6 0x1474370406795ba 0xee44c085fd0d9e 0x163422286c11006) (w 0x19dc15b82b5173a 0x1f7c3d2809d0ed2 0x18c3f181c305c6 0xc144e380ad0fee)) (q (w 0x1f8c0e182e30fbe 0x20e56e880700c6 0xb5433d80c913c5 0x1b945bc81c30f4a) (w 0x297c03187e30952 0xc14041880b1696 0x2b43fb82e30fbe 0x1da404e8add100e)))) (q (q (q (w 0x200c50887ee810b 0x2e7400485f90766 0x1b940428677056e 0x297c5a584a916f2) (w 0x2743b480831016 0x70c05687f70f4a 0x19c3fd80630fc6 0x18c3f181c300ca)) (q (w 0x201c17187df060a 0x17ac331406395ba 0x68c2c540678926 0x1ae440740838af2) (w 0x18c4c1408580c6 0x22638e829880c7 0x202c05682770fed 0x214401406380c6))) (q (q (w 0x17e44e7406380c6 0x22e0f382ea810b 0x1042046c23f0bc1 0x14f44a2409d925a) (w 0x35417c82d2814f 0x14e428785668153 0x2b61af8a9c8157 0x24ba07fc0131185)) (q (w 0x4c3cc41a180c6 0xb8e0318011002a 0x543ab43b392ca 0x11ce03180130022) (w 0x25f225bc0c316e1 0x9340d5470d88f2 0x9361858bb68357 0x1d8a38ec03916dd))))) (q (q (q (q (w 0x15ec4d24763814a 0x1e962ba8a948ed3 0x27a23efc78b1591 0xdc56147e38142) (w 0x3ce34f80f28fcf 0x6e21f9c02507e5 0x80447b41b98d3e 0x1fbe1a4898c8fd7)) (q (w 0x195a15dc6770575 0x2e0232ac6550132 0x172c53a46578be6 0x1bf634f86fc8fef) (w 0x25620dcc2010371 0xf417947fb8572 0x4c0088963007e 0x1ffe031855b1532))) (q (q (w 0xa4407fc06301fd 0x201e02682209007 0x239a405c04d0445 0x443d3480f8302) (w 0x230e0318013002a 0x230a47bc3db0995 0x8f430a492b86f6 0x7ac175461580c6)) (q (w 0x55422a8532925b 0x24be4b985090a02 0x256623884490949 0x14040aa84530a65) (w 0x231a4b2c9590a12 0x116a463c4ad037a 0x46a1fec3fd0802 0x21d206dc0eb01b6)))) (q (q (q (w 0x23624b8c51b0a26 0x21a24bec0630022 0x4d24c1c89113f2 0x1bc29949878186) (w 0x14040aa8134931b 0x70c415498f8a12 0x20ac0428858933f 0x1134219408590ba)) (q (w 0x27062ba8a72934b 0x13cc13e846912e9 0x242234c6a70d46 0x4ac099807511aa) (w 0x235603184310852 0x132a4f1c41b11d1 0x4bc06249e989ae 0x136c3864a0981ea))) (q (q (w 0x28460f5896c941b 0x26ca074c0e9011d 0x11c45a44a498cea 0x293618e86ee88e3) (w 0x3124efc51b13bd 0x3d40474a538302 0x29d62ba897694e7 0x201a54ac17d0a05)) (q (w 0x8dc2f048078b7a 0x24561ad89149533 0x261a54ac1851529 0x188c502498782f6) (w 0x281651b850d0956 0x23ea561c0f705e5 0x49428148fb8b6e 0x6c21682429593)))))) (q (q (q (q (q (w 0x4400a87449597 0x90256ec0630026 0x2d262f285df051a 0x261a532c18514c9) (w 0x24242808b5182aa 0x203c2d149098a12 0x203e03182ef0b4e 0x2d0e03180151685)) (q (w 0x132c26984dd01f5 0x18c00a8b4096df 0x2dc61888abe9683 0x2d725c0c2630395) (w 0xc444de4b5d8aea 0x19041ee85a8937b 0x96416843dd8b5e 0x1d25d8c1c511e2))) (q (q (w 0xcc419982370256 0x12bc0ed4bb780c6 0x18c3be41db895a 0x1e0603187808efb) (w 0x239a03ac06300e9 0x18c02848e780c6 0x13e031804e80a3 0xd5a3c4c0630f11)) (q (w 0x18c3c8435780c6 0x5603180148f23 0x4a008c0630021 0x18c3e3401380c6) (w 0x22fe03188be8f8f 0x2362462c0631189 0x18c00548d980c6 0x18e0318af28017)))) (q (q (q (w 0x25d2119c2330661 0x1d2579c6a51246 0x1d25e6c35506a6 0x4a5e7c34f069a) (w 0xd4c530423b8476 0x2f76214807494c3 0x2f8e28185010256 0x9a255cc4ab1571)) (q (w 0x232a338c6710cda 0x194c4be48cb8c62 0xc1c4f746518ca2 0xc1c022810293df) (w 0xfd424c83f897cb 0x7dc46284d28933 0xf9c008804097cf 0x10c45a44be987ca))) (q (q (w 0x2fb62cf84d297d7 0x2fbe325864912f9 0x134a5f8c01317d1 0x543b04bf381ee) (w 0x203c5114bf58022 0x2fe61b5833297ef 0x2fc25fdc30b122d 0x2fc61f3837506e6)) (q (w 0x2ff607c837505e5 0xa25ffc8030b4d 0x2bbc01e4029870a 0xa41798ac30ca2) (w 0xe161f280408053 0xbc2328c1ef11f5 0x11ca561c0f1061a 0x13245444c018262))))) (q (q (q (q (w 0xa60fb82f30052 0x300e2ad855901fd 0x7e2602c9730825 0x1b740234c07851e) (w 0xafe15f867a9813 0x2c1426188c70975 0x16c411048c791e6 0x17e42c54c0b855a)) (q (w 0x2fd60098bf4981b 0xce2607c54d0a92 0x1f1a608c18102f6 0x11642ef4c138852) (w 0xd561aa8074982b 0x227246ec2b111b9 0x163260bc8a31322 0x153c2804c198aea))) (q (q (w 0x30764f5889c9837 0x9a260fc9731835 0x2e7c41b4c21854e 0x10242654c239132) (w 0x20f453e8b9c984b 0x27364e6883c984f 0x1632613cc271155 0x29dc4554c29942a)) (q (w 0x30a60db8c2894ef 0x20d248ac91514ed 0x30ae2c687f70386 0x251a616c6a714ed) (w 0x173443049478566 0x30c60a88134985f 0x2164619c3ed10b9 0x30d661785cd10c6)))) (q (q (q (w 0x30de0c2817d0a09 0x30e6149828b0bc1 0x30ee42f8bc11029 0x227a61ec36d0025) (w 0x17ac4514c3f9832 0x6d2620c7db113a 0x15442804c438472 0x311661c8c1f1426)) (q (w 0x30fe29a86a7187d 0x311e44f89911149 0x31141ad83b1187d 0x5c60f8a13131e) (w 0xa3c14581b5036e 0x2a540098c39012a 0x2a5461e498f983e 0xf1a4c7c98f183e))) (q (q (w 0xf2a54ac3fb0752 0x1f2a60fc40708a2 0x30fe1e383cb0032 0x1a42622c3ed1141) (w 0x30c408d4c498fb6 0x133c625c0c3096e 0x2a541b98387071a 0x25461f840b0812)) (q (w 0x2a560608c308817 0x141a618c1b70431 0x311a205c9730816 0x15d45014c4d8d4e) (w 0x227c43988ab114a 0x443e583c8989f 0x25cc28347cb802a 0x314460d87ca98a3))))))) (q (q (q (q (q (q (w 0x313260dc973186e 0x102c60d4c4d86b6 0x7260dc36d0817 0x16d40704c518022) (w 0xf1c20487a081c3 0x31562a7801498a7 0x263c283813318a6 0x25cc2808c1b186e)) (q (w 0x27043af440b8816 0x22743168894931f 0x2e7e2f78b9e9837 0x173442d88611056) (w 0x314e5ba885c986f 0x153c00a80110f41 0x316617d885098af 0x316e50983ab0125))) (q (q (w 0x17b642d85ed10b9 0xc92488c9110edd 0x20e262ec85f0566 0x317e42f88a90372) (w 0x12da630c65905c5 0x318e26984cb09be 0x229444b8a1d1119 0x287644f88ab10e6)) (q (w 0x3196008847b1655 0x316e46f8c5b0a01 0x224a633c2930bbd 0x311645488a7188a) (w 0x31a643182b305a5 0x31ae0aa817d0269 0x6142aa83790029 0x31b600c8c6b0a12)))) (q (q (q (w 0x25ac00c8c6b0a11 0x31b448a840b12e6 0x102c4b589730762 0x14d43608c4c98db) (w 0x31ac63685090aa2 0xec44b9896b0032 0x284c2844c4d8816 0x263a509c09702fa)) (q (w 0x230c00a80130022 0x13444c38508931f 0x31b622a83ca98d7 0x102c22a8aa3184a) (w 0x319c00a83c8984b 0x30940c284f90a9e 0x3096626840b08aa 0x242626c4830029))) (q (q (w 0x153c0094c67836a 0x275c2f6868e98df 0x5414985aa8bdb 0xa4e0c2854f0342) (w 0x218a638c52d00e9 0x10bc32d4c738b9a 0x30e411b85e10bca 0x31de4b5840a98eb)) (q (w 0x134263cc5510995 0x6145094c7b896e 0x155432284849427 0xdfe1bf8381002a) (w 0x30e4457863b0029 0xdfc1d88185122a 0x31dc1d583a9183e 0x30a4338437f984a))))) (q (q (q (q (w 0xcbc19580751192 0xdfc49785090a5a 0x309463b83ab0762 0x102c22a83cb0b5e) (w 0x8dc2f2432b8d82 0xa4e14984ca86ff 0xdb400a854f0909 0x284c1498c790caa)) (q (w 0x31dc1d483ab184a 0xf2c2048c1f0656 0x3132149c40b08aa 0x22bc1978509030a) (w 0xa4c1d585e51872 0x2262149cc2518ee 0x223a195c8910c5a 0xcae19586230c3a))) (q (q (w 0x263a1c0c1c31831 0x1402205c5550aae 0x155657583c508aa 0x19164248a8d123d) (w 0x19141af89c110b5 0x21841af884e8c8b 0x22be4c384ce8ce3 0x191661686450ce1)) (q (w 0x22ba48ac17f1529 0x25cc283807107f6 0x25ac1e384090792 0xf40f8897c931f) (w 0x23a0f8c2ed05d6 0x3c2e349c195ee 0x2454283400f95d6 0x270403a49158a02)))) (q (q (q (w 0x17824e0c125025e 0xd041934a138476 0x267c4808858952b 0xfb44254c1f8b9a) (w 0x30a6097808e984b 0x2172616c2310bc1 0x196c4e04c4d93ae 0x278400e4c77812a)) (q (w 0x4446184730026 0x212c17d82d293c3 0x4c0768bf498f3 0x3b600888c308e6) (w 0x211a63ec1990ddd 0x217263fc85913ca 0x31fc311884b13ca 0xbec18288129903))) (q (q (w 0x177c14685e49907 0x321e28d8882990b 0x1e6205fc0bf0079 0x12ea3ccc2e31512) (w 0x1fd2544c4bf0296 0x2441204c89955e 0xe62120c06f0252 0x9d41154c8b8422)) (q (w 0x198a646c327064a 0x482647c66904a6 0x319c32d4c9182d6 0x140a633c5e11006) (w 0x31de04b8c770aa6 0xae01e803f0055 0x9a2633c23b18cd 0x2f7a14fc231053e)))))) (q (q (q (q (q (w 0x26bc42e4bdf885e 0x320664086a29927 0x3256430851b10ad 0x217264bc6fd10b5) (w 0x261c2814c998dfa 0x15142b884d10336 0x66e20383fb0812 0x101e53d8c9310b5)) (q (w 0x29ee07f897d05e1 0x325c30e899b0d45 0x2252649cc731932 0x146c4434c87990e) (w 0x17e45744c9b9146 0x32145ef89dc993b 0x228c56c884e93bb 0x21264fc861112a))) (q (q (w 0xbaa042cc9f0dfa 0x23c0764c9f83ee 0x196a650c0910126 0x4a651c5df190a) (w 0x2c644694c439886 0x24c04789e0994b 0x8fc19c49e18122 0x8ce1a68232994f)) (q (w 0x32a6451861d1155 0x244049808f18c1 0x32b60e1883a9957 0xe063a583810ebd) (w 0x1d7a657cb6b1051 0x4a658c01d1322 0x153c659cc4303e6 0x14040e68cb1196b)))) (q (q (q (w 0x1cc2db8b2b1242 0xec41e483c712e6 0xec46584cb7931e 0x11fc24185aa9963) (w 0xe061d883809973 0x20d442481c30ed5 0x73465a4cbb9136 0x2cac1c083c500e6)) (q (w 0x155457589210b62 0xe064c78cb70b5e 0xf161498647145d 0x743b084e30d45) (w 0x15544b98b2a8aab 0x257c3b045558a6a 0x140422583c88c8f 0xe041e2898f0aaa))) (q (q (w 0x16bc2d8800e878b 0x4c0988338801f 0x1a400783c5047e 0x263c149838114ce) (w 0xbec17887aa801f 0xfe01e803f05ea 0x140c225812b00e9 0x2cac65842f18a02)) (q (w 0x102a1c0cc5b15ce 0xe0404883b10d62 0x263c62d8ae71656 0xe044f387608703) (w 0x2b9c59587570ebe 0x3c4c78c5b0a6a 0x8ce11982f08703 0x31ba178c32b0d45))))) (q (q (q (q (w 0xcec1e2c3310472 0xd441d88c171892 0xe041198ae71242 0x24841e2898f0526) (w 0xe04149823315ce 0x8ce33f86c1131e 0x8dc149834d0661 0xe06119898f17c6)) (q (w 0x155c0998a7118c9 0xf260c180c4878b 0x102e283832d0bc9 0x155659586470bbd) (w 0x1d5c00e89cb0ec1 0x155c1e48c648aaf 0x8dc11e807502b2 0x13fc65385350672))) (q (q (w 0x112c5db41598816 0xa4c35c85350aaa 0x28d41c08233131e 0xf26119898f0526) (w 0xce411b834f00e9 0x102c225840b09fe 0x2a1427f8ca6869f 0x8cc1a783808aab)) (q (w 0xd3e1e48293131e 0x263c1c084ff0665 0x1aac2ef43c98526 0xe045ef83c91946) (w 0xf26007834f0466 0x15540ac83c513c1 0xec4205844b179a 0xa4c1c0834f0792)))) (q (q (q (w 0x1a0c119800f131e 0x2f7c6428014801f 0x2f3c13441599242 0xd3e0e188388467) (w 0x19fa117c22f18a9 0x8bc19843818d82 0x2484149807506a6 0xeac283812b0cfe)) (q (w 0xa342d5422f801e 0xf1619882430512 0xf121e4c61d1345 0xf0c1c085c106a2) (w 0x6c149822f00e6 0xeac33f81590752 0x84c14a422f801e 0x29da1c0c2a10732))) (q (w 0xab41cc830b0c8a 0x16c461b43c58b8e 0x16f460f43c5878a 0x14d436583c50b5e) (w 0x24840a983b1078b 0x141c00c8a79029e 0x3c11783ab02b2 0x40b8526)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696116740),(5,999919526484476058),(6,1085498367583641769),(7,8707912662465063198914),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,40135932846105),(20,77077802691065817855353007),(21,7158192485145163088018),(22,8486502186286791016598),(23,120411020058774),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,7158192473598747156537),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(48,15089778950057228369924),(49,139104127639741),(50,45633490944025),(51,508967238213836873),(52,1062978720179380399),(53,8707921675158453280930),(54,3758383124),(58,13691617436),(65,7248076835),(66,76171182108807199683051647),(67,14942214005766452543494),(68,1841999188716781608),(69,855785096552456355),(70,1071986469458370723),(71,106663500832914),(72,106664373272722),(73,113812473921682),(77,127006143865001),(78,534852968530378137405884260450),(83,69825901371471),(84,32989040230425),(85,572025878663094352),(86,571989592027619366),(88,1237823401038045522871263944284517695588712452),(95,106663500767381),(102,1967586864104610942631370666590212),(104,1148594558451811162241908863297452767048679428),(109,65288783381670813104267400),(110,10470228117),(112,616566079247609626062098907298),(113,4685725226541284319257),(114,1252017190694215698),(115,71939794188721405495181474),(116,873787398823288983),(118,628949711139081997844359790750),(121,123156577640507),(125,819742003801809042),(127,113261375971486),(138,45084607660069),(157,508967237542584389),(169,851282594758877330),(172,8707921669664317980867),(180,1270064574820999191),(200,1297054836638056472),(201,51683221266458),(205,70428231018297646760108218),(207,1008894837821505688),(208,113262516822174),(213,1342132618984276011),(216,1400997),(220,131949918642217),(228,11275640994),(229,11544076450),(230,11544101029),(232,307032101584110996091390001156),(237,255040736181485135105280311300),(239,10846928735012546469922),(240,10847144907794861588519),(241,727939572774482331711354249224),(248,62266837902639098355761298),(252,819750800968704162),(253,8892389116999288537254),(254,1035927981531660455),(255,1035927981531652258),(257,237713202851774099552966148102),(259,3758432263),(279,614089594706093041497805463739),(281,71334150471115093757477028),(285,1058459173606678686),(288,66195846798365096429199515),(292,1342130966160039973),(294,100617059377302),(303,104466155413658),(315,8389533793),(319,68726725124165),(329,1062977619862528191),(332,1369121227842879528),(333,1369155862660497452),(334,1369155862660481064),(335,8707921652069178908836),(343,1080961229026328744),(349,14647012062340782800900),(350,884741),(351,53881573171219),(369,1071983718733037726),(370,51131250573341),(376,1080992568865448030),(405,1080992568865448047),(418,68725986779165),(423,136350717116453),(426,1139522868595876012),(427,16980213949),(447,1062978718233223341),(448,589329885639443083959662354592),(450,127006948999314),(452,3800470662737129971748),(464,45084607799346),(473,8781695141206379839646),(474,16118471590744972842036193449180446724),(477,68724980293705),(478,68726054035529),(482,2832537686050201954419445957474988262321029188),(483,13423386818),(484,4685981960860928319561),(485,13691846853),(489,1468216364308684866),(490,1468229558850871362),(492,136905171460297),(494,1085494517682479270),(500,1035941177416278210),(502,69827377897575),(505,2545817330752501710854),(510,71334740848004541286244489),(515,8855491099960185708638),(517,42208100647482305159735770743364608197),(541,817073675336435017756311044138),(551,1067474072664383642),(564,172882053737965714429857608114666477846534),(568,123159329726664),(569,1035941175671111782),(580,572010484292198432),(582,151101157320956625369071994945446367854598),(586,12396644407632502292552),(587,12396716465226540220488),(588,101553901350688712183808008),(593,1008921229322191048),(594,1080987069898670284),(595,1080987069898670280),(596,8389238825),(600,14647124667723489001476),(601,59928887050277),(603,100065961246871),(625,7158066364011812626543),(631,8389533713),(634,56826413176181623748255826),(673,139100435644470),(682,71335294331400890976002211),(704,571987942693027871),(722,1148547113099509926),(742,139653010489403),(743,90069069184355891866329122),(748,34088619008022),(758,1080992565912641628),(777,138554573168874),(778,1071985916682657967),(802,628949710917522897377604386884),(808,127007083389097),(810,1144046262788374758),(811,876589),(819,109958746873863),(824,9297996782744386895935),(871,14351864145614343290884),(872,8389492833),(873,14499438098204019703812),(874,1769969080590188548),(875,14794631044877875544068),(876,15089787958356128956422),(879,3252489),(880,14315015698961427202052),(881,21104030009141027007055575222650454020),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,3186987),(886,14351918195407746891782),(887,65289410679062857581273236),(888,14610172612439680614406),(889,3187007),(890,3219755),(891,7010609525906390458528),(893,151098332143503642042877495923767377002502),(894,131952670662715),(895,3219739),(898,855785096552505507),(900,7583932457),(901,3252519),(902,126457461932231),(903,3219787),(904,3219805),(910,14462675234789779685392),(915,3318091),(916,193137688850243785514731831302),(918,106663500726277),(919,3187015),(921,3252551),(923,3187019),(924,106663500726289),(926,981891382267494490),(930,873800593164091450),(932,1071983718196240559),(933,873790697559441448),(937,2515296122368746694291070814126084),(938,3187055),(939,1035934577795940454),(941,873787398353469464),(942,900826588974825544),(943,1053948976305422442),(944,1144020968852832382),(945,14462675240287337824262),(946,139100771770522),(948,69826169856070),(949,66524480462884),(950,1116999371088609400),(952,995399983804268701),(954,215509111209993),(956,15786022664454862723915522857144205316),(958,1139541013624758459),(960,139104127639708),(962,1008912980031717472),(964,139103053766828),(966,69826169856062),(968,132507057873052),(970,314465787518850522659967598598),(972,71939609590682877617750162),(974,91817744670823),(976,118760276246674),(978,62129789821002),(979,1135013769598091388),(981,873798394140835894),(983,59380540481577),(985,130857655943341),(987,1058466322244468931),(989,68723436617769),(990,4685972937716472815641),(991,855785096552472739),(993,9298240007917838893258),(995,1085498367852232860),(997,7600945869761186873499),(999,104465954168979),(1001,13422329873),(1003,9371954918371161129135),(1005,131957099831405),(1007,569483248557709473859642834972),(1009,23575750731575332442406918),(1011,2089281327771039405301756061679620),(1013,139646500036649),(1015,2535489386385262585722263803396100),(1017,981897980142665818),(1019,126452226678852),(1021,8523287544602980450359),(1023,9408843893571224715318),(1025,131405465313438),(1027,72845197051658138817970329),(1029,70125113957525223174865049),(1031,8560329686730864517286),(1110,118760544854169),(1111,972886383646703771),(1112,14462598659850004201478),(1113,1582191371073917402547305542893572),(1114,986402131136774339),(1115,123158724870213),(1116,127008492945609),(1117,69826370822199),(1118,1148547112361484495),(1119,1071985916682657955),(1120,2271830445472209030955562512285702),(1121,1135020367473262716),(1122,8523292078996651827358),(1123,1987903945097376315099092969635844),(1124,1062978719374139562),(1125,117572721930475793989894150),(1126,62129588461606),(1127,188181697009966716149051817988),(1128,14499483139698522718212),(1129,1582216129875072045039775274549252),(1130,586854611093760847591421329563),(1131,7382818854),(1132,927837191354376338),(1133,927837191354384408),(1134,463904850238169129),(1135,999920078253678739),(1136,123155503644693),(1137,7010609527555657932954),(1138,60480320782378),(1139,131404995747998),(1140,68726859587658),(1141,1121523314097201315),(1142,62129789820970),(1143,6577414194),(1144,7248601124),(1145,6577266724),(1146,3691323417),(1147,122060287893705),(1148,5302198277),(1149,127007083274406),(1150,5503524884),(1151,53332622811168),(1152,6912770084),(1153,843781),(1154,495452590436900937),(1155,68725987041340),(1156,9408839397119228428474),(1157,69826572509246),(1158,1058467972921188506),(1159,120409812099222),(1160,10201006085),(1161,69825498669118),(1162,990912328102264981),(1163,1040432681274646678),(1164,8389533756),(1165,129207314800794),(1166,40135932846100),(1167,7248633924),(1168,120960977551519),(1169,8523472958),(1170,123709756735638),(1171,14966317166),(1172,8523489359),(1173,9408974497960485568636),(1174,855785096552505513),(1175,1135030266299637957),(1176,508960090515644448),(1177,130857454854345),(1178,1071984270166646953),(1179,102816686727318),(1180,69826572509222),(1181,6912786470),(1182,7382818886),(1183,69826572509254),(1184,1884165),(1185,572019281593229374),(1186,69825901346895),(1187,68723637968922),(1188,986392784549527699),(1189,122602056712224),(1190,120960977592474),(1191,30790016860180),(1192,8389533788),(1193,12214804485),(1194,66525017374745),(1195,128651249950725),(1196,131956429430987),(1197,72846562344937013135147177),(1198,132506722296015),(1200,59930027982904),(1201,927841590474686518),(1202,9298240000220385206481),(1203,2693476858882863341588),(1204,2271830445472209030954462866440196),(1205,14832672962),(1206,104465886945446),(1207,1085495069048692899),(1208,123159933067357),(1209,1663173),(1210,2271904730338006148787891343589382),(1211,7248560201),(1212,68727060914268),(1213,68726658187337),(1214,113261375897751),(1215,8389484636),(1216,6174687257),(1217,8855473093252888666182),(1218,130857387499689),(1219,102265051635863),(1220,32439351353369),(1221,30790016876566),(1222,1135030266232406189),(1224,7584178244),(1225,8560118009301235474568),(1226,8389484604),(1227,876621),(1228,205521017735412419855581757444),(1229,120960977551455),(1230,69826169856038),(1231,102265856147493),(1232,8389533741),(1233,508967238280945737),(1234,1053963822665654466),(1235,7248633892),(1236,1044962120432017571),(1237,1121496923871953046),(1238,12818833502),(1239,69826572542046),(1240,131404995027042),(1241,6174687305),(1242,30789681356820),(1243,1071984270166581417),(1244,32989107265556),(1245,12684599388),(1246,7969817691493806317704),(1247,1947311891813782304171306845863940),(1248,589330793994154389098380648603),(1249,6577340471),(1250,508960090515800137),(1251,30789681315865),(1252,15905603652),(1253,69826572509278),(1254,1144006672785358916),(1255,7248601129),(1256,62129588461638),(1257,1121496923267866760),(1258,572019282331574351),(1259,8389361723),(1260,14832083057),(1261,68725987065885),(1262,628946084214071732561180844234),(1263,15905824865),(1265,111608819728491),(1266,69825297080375),(1267,69826169856094),(1268,136904298971334),(1269,7584178212),(1270,6174761033),(1271,4464440851153048338457),(1272,1071984270166532259),(1273,6912884786),(1274,12818833518),(1275,5369307206),(1276,62128917127238),(1277,7010609521507941220505),(1278,6174613524),(1279,129758144053359),(1280,104465886945319),(1281,68727060840521),(1282,4685936918816266256390),(1283,8523395668385687912600),(1284,120407194763411),(1285,62128984006692),(1286,1121522765616734407),(1287,32989308715044),(1288,104465886994601),(1289,8781713157804248031390),(1290,15705358435),(1291,12483739699),(1292,7248601161),(1293,12282224793),(1294,628949711139100025439022284926),(1295,1040435979809480854),(1296,571990141984759834),(1297,127006345191593),(1298,1040435979876753577),(1299,94015828377707),(1300,123156108107928),(1301,109409930715239),(1302,68727060832347),(1304,14497136735),(1305,118760746279062),(1306,1058450378654703779),(1307,69826371133531),(1308,855787295844065431),(1309,1148547113099706558),(1310,121502545199136),(1311,68726725288027),(1312,130857454854215),(1313,855787295844130979),(1314,855787295642877985),(1315,1269909),(1316,6644531273),(1317,1058450378654703791),(1318,75263602169766953224446100),(1319,1044962120431952041),(1320,7248511044),(1321,860274950338150547),(1322,68723235242013),(1323,69825498406943),(1324,69825498374175),(1325,499930348655099951),(1326,1062978720179544266),(1327,8389402653),(1328,1139539911093215405),(1329,53881573244949),(1330,122608164495519),(1331,1062978720179642575),(1332,508967238280912973),(1333,752135226389880882),(1334,130857387548838),(1335,65289410679062857581273238),(1337,106663500832919),(1338,7248633929),(1340,1004404981955256466),(1341,7600914343464887763102),(1342,1144042956669296749),(1343,8634085152667758051421),(1344,69826572066863),(1345,122609439637699),(1346,1062978718233223331),(1347,9372062984418836283486),(1348,5503483933),(1349,131403384914083),(1350,1053942376752324662),(1351,819747501359702073),(1352,2292152470062705267505270049783812),(1353,8389533755),(1354,562982392370118682),(1355,8560293671679284551816),(1356,1071986469458370733),(1357,9150593986731625611357),(1358,279255616248537126),(1359,100066833408057),(1360,1053954476615459010),(1361,128106796474565),(1362,6107578445),(1363,6510231629),(1364,1085496718383702182),(1365,188180185373013794954013704196),(1366,6577340475),(1367,6510329873),(1368,69826572542014),(1369,21103076649220553042591711637287256068),(1370,1008921229187940551),(1371,571989592027619350),(1372,6510305300),(1373,572015983460802601),(1374,3758432273),(1375,104465954168985),(1376,563003286044123209),(1377,104465886920857),(1378,7584178249),(1379,122060287697049),(1380,999920078253449373),(1381,7637866384454172639403),(1382,117269973957713831009583108),(1383,6510305353),(1384,1751945887061426180),(1385,6510305305),(1386,12752183449),(1387,101167351996569),(1388,572019281995718711),(1389,45633491058724),(1390,927843789497942074),(1391,14499577742229806120964),(1392,8855473106448706035808),(1393,1085496718383702214),(1394,136904701624521),(1396,7248314409),(1398,5503483929),(1399,130857387450534),(1400,69826572148783),(1401,2576143350272859703850055873200134),(1402,3959881757),(1403,1071986469458256035),(1404,37387153735700),(1405,7248355364),(1406,69825498677327),(1407,572019281391706159),(1408,1071985917487964335),(1409,1765453939715137602),(1410,753683),(1411,16118471590744972842036195098447888388),(1412,16118471590744972694453230911470223364),(1413,499930348118155300),(1414,69825901322319),(1415,136355146301539),(1416,7584202769),(1417,127007083389081),(1418,30789077327892),(1419,1769960285570908164),(1420,8523669551),(1421,8855491120847215517792),(1422,130857387499686),(1423,127008492822678),(1424,132507124949193),(1425,4899520520),(1426,109406776270916),(1427,8389402683),(1428,57430913249739798144680103),(1429,990912328102273171),(1430,68727060914273),(1431,32989107134483),(1432,8892402629997260054577),(1433,1144037459111157819),(1434,91882531741305218944827432),(1435,60480052076579),(1436,8389492827),(1437,1416267477408586064645015188729272055726391300),(1438,252231819058339862),(1439,7010591510957654343704),(1440,9150512897751291936888),(1441,7600842277073078861864),(1442,283757564930498568),(1443,495452590437032015),(1444,8707921659766498492578),(1445,1024045),(1446,8389091373),(1447,68726389317673),(1448,121508518387863),(1449,118479416146543790858043398),(1450,8389361741),(1451,122059281064089),(1452,110513200767071),(1453,67405584373814655582396552),(1454,8389484580),(1455,900763910636969992),(1456,960679252996409779283183140868),(1457,68727060832333),(1458,136905304801392),(1459,986391685037899923),(1460,1053968765165641822),(1461,7584178217),(1462,139654688211003),(1463,8191259701116008644754),(1464,104465886945433),(1465,1049443179064270998),(1466,562982392772837396),(1467,1927017100693637863179502787624964),(1468,671779),(1469,418865555026714644),(1470,8265069193209423577184),(1471,436900847075713049),(1472,12684927138),(1473,774712605671735459),(1474,8855310942778535420013),(1475,170849024859902946555495235588),(1476,172881886691926316482509199003524198957062),(1477,9187491959788853690504),(1478,8781695141206178521257),(1479,245135098992517561557031370756),(1480,7248355348),(1481,74962256325246107747139769),(1482,1058467972988494019),(1483,1751954682080706564),(1484,3652824652553616826388),(1485,62129655504975),(1486,7248560169),(1487,8389484585),(1488,6815166954715606865514731088879641),(1489,490942940676767764),(1490,418872702255120420),(1491,8389533787),(1492,69825901084719),(1493,69826370789423),(1494,69826572116015),(1495,571987942693027887),(1496,56628607336493),(1497,508967237542551600),(1498,71637525696216612669448346),(1499,8670956115124821655739),(1500,8389099549),(1501,8389492795),(1502,69826572460111),(1503,122059280818326),(1504,66524480421913),(1505,139100973129898),(1506,8389353492),(1507,12175256455500821782597),(1508,7248601156),(1509,6577078291),(1511,13691756731),(1512,6577340435),(1513,8301890620464873996441),(1514,123709756465305),(1515,102816686727321),(1516,12550856857),(1517,8523096095),(1518,1058466322579816604),(1519,1062978719441445071),(1520,1085497268340744399),(1521,8670969634721742938284),(1522,4464440851152175808532),(1523,8523395661787611512982),(1524,1040440927007817886),(1525,71335294313373298058428578),(1526,1076487319434092694),(1527,1076489519061254295),(1528,127006949236919),(1529,122059079737491),(1530,1144027566728003710),(1531,8560329682882506596518),(1532,103366643867802),(1533,127005875314838),(1534,12282282143),(1535,8818588629354134683806),(1536,69521315229589801582944358),(1537,140202699243687),(1538,8560226110537645736072),(1539,860287595661549730),(1540,215506963595273),(1541,8892371076208338976904),(1542,68727060840484),(1543,1144038015376932990),(1544,102815747006615),(1545,8892402629446632841372),(1546,1071985918763180234),(1547,1135039063197188164),(1548,7181205540),(1549,9298212981914779746415),(1550,1135035757280239652),(1552,8707709974640019710116),(1553,1080992564704575596),(1554,8855256880340144021558),(1555,9372081025204685357154),(1556,986394981894971547),(1557,8634112146777731514436),(1558,1071986469458272429),(1559,9372081019708335521916),(1560,6789194545579405934629),(1561,8855274894738653503546),(1562,76776087785532471647879336),(1564,129758144225455),(1565,9150422813657539231794),(1566,927846539149467806),(1567,900828239852978331),(1568,138554573144173),(1569,7600900822769125843102),(1570,9372081032906099441784),(1571,1144046262451945540),(1573,4381461043700678010813453266247816),(1574,1080966173539827804),(1575,9372081028507650031742),(1576,72543150109230114912059504),(1577,72542411928684700266545172),(1579,8228234263951788228766),(1580,1144014369366941753),(1582,9150422796065487421466),(1583,9372063014105919062136),(1584,76775645036653653402173598),(1585,1121518366294982811),(1586,67405731997299143102152851),(1587,345766766418777594156069624331283289325714),(1588,9371783728248402673684),(1589,67103463635404787455312028),(1590,14832697541),(1592,1013431426891743404),(1593,1144037463138041982),(1594,5152326321881675633140641840980141),(1595,42207857228854686786692656955240497311),(1596,72542264336717712349085716),(1597,8191327255110419177624),(1598,65289410679062857379946644),(1599,8486340043501166444638),(1600,8855473085561676226654),(1601,100065759666233),(1602,129758144315567),(1603,1135033564967780445),(1604,15033155601),(1605,70426939602078055414423712),(1606,737844302162181460226912567322),(1607,62129789599789),(1608,10404369016175146000402),(1609,5152326321276806849927710107975848),(1610,1135030263882686522),(1611,8855491099959246184554),(1612,1080966176425631856),(1613,1135039062526001245),(1614,68727060594729),(1615,1040435979876753583),(1616,76776087785532469634416786),(1617,76775645045663053291045066),(1618,21103583714416332946942206356913963012),(1619,1058450378587398298),(1620,9372081028500267327595),(1621,76775645036653652596768914),(1622,138549740404773),(1623,819747498742341686),(1625,8523323606392395554974),(1628,127008559980710),(1629,9150639002939575582780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2178986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe641858645188d 0x14d42a380150542 0x66c36645478d9a 0x54c1d885470b92) (w 0x102c00c8a79029e 0x8bc0ac89210526 0x154400783ab0a0e 0xe042a787ca8337)) (q (w 0x324a1c0c6550b86 0x1b0436183810b6e 0x1acc4908507187e 0x54c037814f048a) (w 0x141c490815914f2 0x64149822f0336 0x53e00783ab0036 0x15c20a9c5ef10b5))) (q (q (w 0x322c4b6419b8cde 0x15d444e422f8616 0xeac0a78500848b 0x146c442400f801e) (w 0x21c41e4888a8703 0x146c42243ab913a 0x3e341800e8793 0x52205c4830cb1)) (q (w 0x228a2a3c54f0aa6 0x3a1d5cc410756 0x32142a3455792d6 0x15c62ab800f09f2) (w 0x305a322cbcf0669 0xf12323cc410d1e 0xa4c1d885510666 0x5740ab857109f6)))) (q (q (q (w 0x3c22a85450a66 0x3c28583b10c8e 0xd4c47143c58ae2 0x19be36083c48c8f) (w 0x1aae29a82f1188d 0x101c35186190e91 0xec43558535188e 0x151c323866f0752)) (q (w 0x13ec1e287890aae 0x15c42a88293001e 0x11542dc83ca8753 0xe621e2c3a9001e) (w 0x31b400745578d12 0x1dc414085568ae3 0x55e299815702ba 0x55e0ab86470f11))) (q (q (w 0x25f40ab867d1869 0xfec2df85b3099e 0x153c2a985710812 0xa4c1e285450aa2) (w 0xea400784fb08aa 0x8ce155823282af 0x2f3c11b8a350392 0x10401e84d08393)) (q (w 0x102455184ca8527 0x3c22a81570796 0x132c26c8a06801f 0x54098850882af) (w 0x13640ce819a8753 0xf16039898c8337 0x6b21fdc42b0029 0xb20d6c2b503a6))))) (q (q (q (q (w 0x1852016c01512fa 0x1c3426944098c7a 0x155e61c84088aa3 0x132c26980ef09d1) (w 0xb409885090e1a 0x31c22b8cbe10aae 0x30e452546478a52 0x1a2617987aa8cdf)) (q (w 0xcca355c0111681 0x14ca358c25f0016 0x1424323815d089a 0x4cc46f825f0666) (w 0x1b3620d850082bb 0x196a3b8c3d7075d 0x6d421785e10522 0x328a3e5ca85047e))) (q (q (w 0x10c41d785df0902 0x30e40c286aa91c7 0xa54098801292bf 0x319446f42958672) (w 0x21c428d886692d7 0xd341308330931b 0x263e19586a484c3 0xc8a4f0c1670209)) (q (w 0x2782517c3410566 0x8944ff417182e2 0x140a112c3230d4a 0xbec42041298252) (w 0x2eec2f4822493c3 0x100c26642258682 0x22ec425440389a6 0x267444c49ff90ba)))) (q (q (q (w 0xf5c0204a719122 0x278c2804a7781ee 0x14d44f1c97f0a16 0x20ca53cc62d0d46) (w 0x6b253cca79173e 0x1b9438a8009045a 0x146c52f8b050dd2 0x6b43658884835b)) (q (w 0x30ac3dd83890772 0x2e740e186050c06 0x1e3c44788350606 0x285453c87fd0f92) (w 0x5cc3f58728845b 0x75c3b4878d08d6 0x306c35188d703aa 0x202444a889d1076))) (q (q (w 0x270a116c22d0faa 0x1cac0368369162e 0x21c4588af501ae 0x1e340b9827916ee) (w 0x11ac4ce8657132e 0x29e635187eb8ed2 0x2f42116c6c10459 0x5cc38e87e7162e)) (q (w 0x165c35186a508d6 0xee41c48b370b2a 0x1f9e0e183030b1a 0x16c5d882b701a1) (w 0xc0c376874d0c0e 0x11ac1d283d29547 0x110c0a68b76874b 0x1da458c878d04aa)))))) (q (q (q (q (q (w 0x2d743fb897f132a 0xf04301858895cf 0x74c1e9859895d7 0x14fc0664007800e) (w 0xec44e4800e819b 0x125c5ed856c9393 0x18446887431162 0x2d5628f8b549683)) (q (w 0x2ee25e6c733000d 0x10a422d4bb98692 0x30ae3c48be2983f 0x80a55ec3031579) (w 0x235c2ca803708d6 0x15cc58c86a102e6 0x2b445e880088407 0x1b941dc8731000e))) (q (q (w 0x2ee42c688d10dc2 0x2bac5a789030386 0xdc2cc40078ae6 0x9fc5e44c378072) (w 0x14a422d427f8c06 0x235a294c60b0852 0x15ba0eac1d50c6a 0x29405087f50a36)) (q (w 0x3345e686f0987f 0x30dc481853d0a7e 0x1a5e6c1d50ae6 0x13ac5e682031246) (w 0x2d3c2b98c3707d6 0xee45514c3f987e 0x17c3d781c10b1a 0x222c29e853f179a)))) (q (q (q (w 0xfac32e8c3f1012 0x15cc61b89030b96 0x125c2b74c3f83aa 0x315639f81451893) (w 0x146c3768b3b0d26 0x171a62dc53d0a7e 0x30fe365822d187e 0x316c468873f1741)) (q (w 0x2c6430288b10dda 0x14fc28d827f0da2 0x20ec36588310a7a 0x30fc3b987ad0fc2) (w 0x2e862e383eb0cba 0x30fe305800f0a51 0x1fe43768c550fbd 0x5244cc4c558f8a))) (q (q (w 0x6ec2c384c30976 0x9bc13c82048377 0x2072137cb0b0d4a 0xbf4183884716ae) (w 0x181462a81bb04de 0x14f429f86930c06 0x1b2c4418c870da2 0x1f143c58833112a)) (q (w 0xfac32e8ba10ff2 0x2a6217ec5350b8e 0x215c3f38c2b0c32 0x18241f58bcd0b9a) (w 0x30dc48185350d7e 0x30ac42b43078ae6 0x2dc08047e78b9a 0x32c25e85630cf6))))) (q (q (q (q (w 0x1bb425786db0092 0x1f9c29e853f01a2 0x94c480820b0772 0x17c12387af0382) (w 0x1afc1f5830700b6 0x15cc61b89030a6a 0x2de1818abd03aa 0x19bc19b81311685)) (q (w 0x8dc1a98b6717c2 0x20aa065c6091856 0x1afc05b80cb0b9a 0x300419b40b78a6a) (w 0x8dc1a98be10cde 0x2162065c6091856 0x1afc05b80cb0b9a 0x8b42e3853505fa))) (q (q (w 0x15cc61b8006816f 0x2f8c0b28a3c800f 0x11141dc81c91546 0x32b44e789010bd2) (w 0x1974003888b185e 0x1a9c1ad822d0b96 0x30dc35186350c66 0x2dc36585731206)) (q (w 0x304a065c5c707d6 0x8b406580d180e2 0x32e05b86a30c32 0x230c6178bcf1495) (w 0xfac003854f0aa6 0x32c06886a706b6 0x171c35186190c66 0x1e36580b7045a)))) (q (q (q (w 0x2aca065c73f092d 0x2acc35340d1868a 0x322400341c1928a 0x2d02003c0b70d96) (w 0x1b4458c89450c0a 0x1b2c41889db04fe 0x1dcc3d687e11076 0x171c1f5865d000e)) (q (w 0x29841aa4007816e 0x11042c441c9976e 0x1bb439f84970782 0x7562b4856717b6) (w 0x10a424e852f08b5 0x11842ca42538c12 0xc1e0088b4285fb 0x2d02003c6c1000d))) (q (q (w 0x2bf4301860504fa 0x276c36886a30d4e 0x19743658883190e 0x1e2c3e287f907d6) (w 0x72442c4353912a 0x1afc353835b0b9a 0xd4c304800f04a6 0x8b42e380b7000e)) (q (w 0x2de1ad8bb6800f 0x1dc2116cbcf176d 0xdbc35542538862 0xd565f0835386da) (w 0x2a1451a8429179d 0x2f3c05b86a6888b 0x154c11e8010816f 0x4cc0ae891b0672))))))) (q (q (q (q (q (q (w 0x1114129876d0c13 0x1b2c2e6885f06aa 0xd56003800f0b8e 0x224c44d862d13c5) (w 0x226a35fc8a70a6a 0xd5435f889313ce 0x2f8a1aac6c1000e 0x273c44946bf8c8e)) (q (w 0x1c1aa85e91072 0xd5624f8528800f 0x6dc0e388f30eb9 0x26ec294c26916ce) (w 0x11c22083f88ee3 0x23245e785288ee7 0x15cc1aa82370552 0x14d400385bd0d7e))) (q (q (w 0x19d43b84529801e 0x8dc464850b0976 0x1d5c0e382328ee3 0xaa4464877111be) (w 0x22541df8355046e 0x16f429486bf10d2 0x8ce0078535000e 0xea2294c12b0a11)) (q (w 0x155e2188be10aae 0x1afe0ae8a530021 0x1e123b8c03d09a5 0x8cc2b847858a36) (w 0x8ce29a80070b7a 0x2a122b8ca5f1949 0x286443847af8852 0x142c5f147e7912a)))) (q (q (q (w 0x18343f385e90d1e 0x1c2de82330bd2 0x11c1fc42338a6a 0x181c06a87729203) (w 0x29443a786db0986 0x12bc256800915a2 0xefc47984bb037a 0x1f5444a88710ae6)) (q (w 0x8d4134474f8f36 0x261c2a84235838e 0x1b2c1e285030a02 0x8cc29a80070b7a) (w 0x15c442c477380de 0x215a2b8c7b50fd2 0x1dec2b84a3d93ae 0x28f429e853f13ae))) (q (q (w 0x1f1a2b8c68f0c06 0x1f1e21883af1362 0x2faa4d8c63d1425 0x2a243744a138036) (w 0x2f844d88012947b 0x1bb2525cac91363 0x1b8410181611246 0x2d2c13f8b191362)) (q (w 0x1ed43f488590e8a 0x1d6a529c4eb0ef6 0xefc1a0819b12aa 0x294c52585350eba) (w 0x4a409c855f0a6a 0x14d41aa864700ea 0x15c2094ca13001e 0xd56349868f04b2))))) (q (q (q (q (w 0x1fd415982030449 0x325428d84eb1106 0x1c2de812906aa 0x181a094c2330ee6) (w 0x19ec56884470e9a 0x95c15981bd0e9e 0x15cc47987e70407 0x1f5444a887110c2)) (q (w 0x80432e81290f36 0x8cc2e580070b7a 0xb3c26141298cda 0x21ac47983bf044b) (w 0x1262167c97f0d26 0x234436e8741008e 0x21ac1df852512aa 0x180c34687fd0f1e))) (q (q (w 0x2c5c54443558bde 0x9e40d18b770e3a 0x1fb457388688933 0xaf62f782bd12ee) (w 0x21ac4bb8b4b06a9 0xaf616782bd0a36 0xefc4cb85f30931 0x26743b4878d11e6)) (q (w 0x225444e88710fce 0xaf43cd87d51012 0x1c2de82010cba 0x108a094c129142a) (w 0x1b3c1e783a708ce 0x2b4439b867b056e 0x15cc5dc81bd0dc2 0x8d43b642bd877e)))) (q (q (q (w 0x2662167c23716ce 0xd5626184bb01ae 0xaf224cc3bf118d 0x1e5c2e587d109d6) (w 0x1a4c291858d100a 0x217c1a083bf0ae6 0x16f443782331696 0x4a44538893000e)) (q (w 0x229c1df87f68467 0x4a443782331136 0x219a094c0070b7a 0x30fa0eac98d03aa) (w 0x2d340684233893e 0x19ec16384be81a3 0x2ee40de86e115a2 0x2de11980b6857b))) (q (q (w 0x25dc119c2570579 0x9fc2b983bf11e6 0x30dc4a28c8903aa 0x197405b89031632) (w 0x28f205bc5730b7a 0x181c3a6875115a2 0x7140de874f088e 0x21c43f383bf11e6)) (q (w 0x2dc3cd87d51012 0x16f4100865d0ae6 0x19d41dd40b78b96 0x11944fb41d5877a) (w 0x1b843aa863708da 0x1a8c353827d03aa 0x21a444a8b4b1772 0x7020eac7f90f16)))))) (q (q (q (q (q (w 0x214c13f8b4d1772 0x7063bf87b90fda 0x25dc3e98c370465 0xefc479802504fe) (w 0x23ca0e0c1c10ae6 0x21c43f388610406 0x15cc0e0879b0faa 0x75405b85cb03aa)) (q (w 0x1c2de82010cba 0xe9a05bc5cb0252 0x19ec15b8009079e 0x1b9439b8ad10846) (w 0x2d2c5dc81bd0dc2 0xefc2b988f315d6 0x75660d86a28383 0x1f243c781c110d5))) (q (q (w 0x1a8c4a2862d0ffa 0x25ec44741c189d6 0x75450a81c110d2 0x2dc09480070b7a) (w 0x1b7448040078d82 0x4a61df87d2816f 0x2df20e0cadb0cf5 0xa2c19941d5802a)) (q (w 0x2bdc5b387608407 0xcda119c2370aae 0x18ec31e8bf50262 0x191c3c88233046e) (w 0x29f434742338a5a 0x4ac3c889b08517 0x8fc51a833702fa 0xaf646f8b950ec2)))) (q (q (q (w 0xe9e2de897710e5 0x142c45582330515 0xee41c481ac8467 0x16f441e89cd0386) (w 0x20345a5849910e6 0x15cc57587d90f3e 0x1f1c01f41ad92fe 0x2fe451a81550266)) (q (w 0x227c0d68c5906d6 0x8cc44689c912fe 0x22ac44b85731152 0x26ec28580070642) (w 0xfe28580071156 0x22ac53e83a7184d 0x1d8430587ae8467 0x237c15e8b95179e))) (q (q (w 0x225c2b9803f0466 0xafc367403f800e 0x11b41e9423395a2 0x8cc0e98b371276) (w 0xfac0dd858d0772 0x1a3c3ec85c7107a 0x20341a186e10e5e 0x225c2b98aeb0f3e)) (q (w 0x275a0ddc88d068a 0xfc43188ab0a16 0x8cc37041d3800e 0xd045e088268467) (w 0x22a40cd88630566 0x74c003803f1156 0xfc43188ab1666 0x6b201fc6c1000e))))) (q (q (q (q (w 0x225c454851b0606 0x1b2c4468321000e 0x66e003883d1156 0x218c28d81bb0d25) (w 0xfc0cd8545111a 0xfa0cdc0071156 0x894349403f8a8a 0x223428d83bf11e6)) (q (w 0x66c2de8873007e 0x1c44b85731156 0x135426540078d82 0x22546438950807f) (w 0xbec2ec419b9122 0x6ee0d88218835b 0x32820e9c7470a4d 0xc2c112c7cf0116))) (q (q (w 0x221a145c4cb07ae 0x9dc45542bd87da 0x1b343d242bf914a 0xe2645d884c8687) (w 0x15cc31189c90139 0x188c3318487074f 0xef633c84bc8777 0x15bc1e0853f1181)) (q (w 0x31c0c484c30ad2 0x72211c1170232 0x3c211825301d6 0x142c3c4861115ee) (w 0x108e3e6880107d6 0x86400e82a10021 0x166463b81cf0476 0x10a40d88411079a)))) (q (q (q (w 0x27742f08bdf12b2 0x2d0211dc00f11c6 0x2c245e4853f0782 0x46c063858b038a) (w 0x17a43c081390332 0x1341f584230476 0x1e4c4008573062e 0x186436188870f9a)) (q (w 0x8ee26e86350c66 0x256425284770bc5 0xf3410c84110362 0xa9c46b8595039e) (w 0x108e2b9852f0f12 0x108c4ee89590139 0x129204ec573001e 0x16541e684111236))) (q (q (w 0x66408d81511392 0x13404e860f0f02 0x8ec3618573062e 0xbec425409d89ba) (w 0x14d43f58ac70477 0x1e4c400857313ce 0x19fc04e88990f9a 0x137400385c30b82)) (q (w 0x24a04ec0070b82 0x11d42848c6b0266 0xe9c1e68959094a 0x6c42f14423927e) (w 0x2564252821908ee 0xa9c49c83a7039e 0x13429787890c22 0x170433f86c3062e)))))))) (q (q (q (q (q (q (q (w 0x119604e80070b86 0x1042236c38d16e5 0x3c4ee89591456 0x19fc3618477809a) (w 0x27400385c30b82 0x25cc5ad446588ca 0x127e25285070a06 0x13423285e90775)) (q (w 0x27400385c30b82 0x196c0e480e688cb 0x72c10c82a10716 0x170426e846481cf) (w 0x17ac1dd41c9800e 0x2b7c38c4465910a 0x14d413682990ace 0xf3424384cb0cd2))) (q (q (w 0x2c4449c893f074e 0x8041dd85fd1206 0x13426e84650c46 0x170c2e0867f0d86) (w 0x2760e4809d000e 0x6dc42382fb0381 0x19e4239829f049a 0x65c25e891b0cea)) (q (w 0x45c08c80c70182 0xa9c11a875701d6 0x142c297878906ae 0x14f405840c1862e) (w 0x295c17d88bb06be 0x2afc42c884718fe 0x31dc2398c390cde 0x3f44ee8bdf0852)))) (q (q (q (w 0x2c63c587c50ff2 0x141c48a8987022d 0xd441ab83590852 0x94c06080b10393) (w 0x220c18b804d001e 0x246c24f40b18d86 0x66408d811902a2 0x30630787810a62)) (q (w 0x1b0c18b804d0162 0x289c13440b189ba 0xa9c4f58151836e 0xe9e297878906ae) (w 0x1e944d7841b1335 0xeea1d3c3a70777 0xcac44883a70d3a 0x19fc04e80b1111e))) (q (q (w 0x27600385c30b82 0x246c008824d0711 0x45c08c8a47032e 0xb3c3b6885f01d6) (w 0x1e241ab82a7046a 0x188c18b804d0a5e 0x2c612984dd1142 0x2c426e84771141)) (q (w 0x1b0c04e8893001e 0x1c2e185c10cfe 0xc5c02684dd0182 0x170c2e0867f0d86) (w 0x238c3b640b1800e 0xb3a060cb2b150a 0xd443c482a711c6 0xa240d981fe859f))))) (q (q (q (q (w 0x9a410c8ac70713 0x23c44f381b70a6a 0xa9c2f5804d09ba 0xc5c297878906ae) (w 0x224c2e185c10cfe 0x27445080b11136 0x14d41a14465800e 0x224c23bc62313ce)) (q (w 0x27445080b11136 0xd0a232c465000e 0xbc429a84650d3a 0x228431180b11136) (w 0x19fc003809d1126 0x262411b885c813b 0x130c0db83f304d2 0x3544c086790382))) (q (q (w 0x20043e68821060a 0x119611b8b668163 0x25f224fc3051029 0x31ac14f80f5085e) (w 0x108c202821709a2 0xa4c05780b108ca 0x14c42858573013a 0x170400782530a56)) (q (w 0x170c3c482a7046a 0x19fc2978357000e 0x153c27c8ca281eb 0x2c207ac00701ea) (w 0x1944c040b1960a 0x9a43ad81b7060a 0xa9c11a823708ca 0x1a940b986d880cb)))) (q (q (q (w 0x1cd458286d303b2 0x16341cd83d30e62 0x15cc61b890307d6 0x11ac3118b111272) (w 0x7740664217927e 0x2112202c857107e 0x101457888bb019a 0x6f410c830b0c46)) (q (w 0x240c2358217036e 0x2c4449f8573186e 0x1a8c49c81cf0c46 0x103c058862300ca) (w 0x94c1ab82a701ea 0x27400385c10b86 0x14bc2858573001e 0x19fc3c482470a56))) (q (q (w 0x8dc46480648163 0x25ac01d80e680cb 0xe1c0d08c750026 0x3361ab8bb70cde) (w 0xfcc37285190985 0x6f40e2833f0012 0x70416984ad095e 0xc1406a82b30cf6)) (q (w 0x1f34410888710ba 0x8ba073c8010f26 0x28a425b897d1872 0x3d65ef85030806) (w 0x39c3118217924e 0x31dc1ab8bdf019a 0x3c36182530ae6 0x8bc21489dc845f)))))) (q (q (q (q (q (w 0x19fc00385c10b86 0x332058c0b1013a 0x2f7c1ab8bb706de 0x12c0c78106819b) (w 0x2b441e086dd0dc2 0x260403684c3162e 0x14ac123888301aa 0x1f143fc850b0f12)) (q (w 0x8be40e83050f16 0x2f044e38255160d 0x295c5788989177a 0x332202c3050566) (w 0x2f7c65180cd8852 0x220c20288590847 0x94c06a806d0d86 0x1e2c3e287f9001e))) (q (q (w 0x2074182822f1122 0xfac33f809d0162 0x1c2e182010b82 0x2da439883a48163) (w 0x3544c0806d162e 0xc1453c43a5860a 0x1e4c3e688211132 0x9cc3bc452b9002)) (q (w 0x1e3458280830772 0x17ac4c888ed13ce 0x24fc49c83a5103e 0x20e4818b11186e) (w 0x223a139c32b0a56 0x142c1398891074e 0x19fc2e083eb0b86 0x2c41958a15013a)))) (q (q (q (w 0xcac29543a5800e 0x9e464783b4874f 0x263c5de85610a7e 0x1b41958b1116d2) (w 0x2214182808301aa 0x30dc1958903103e 0xe9c19583bb1272 0x223a041c3eb0d86)) (q (w 0xe9404188910776 0x17040588a150656 0x20e04e867f000e 0x184450a8273045d) (w 0x2c6100850b0f12 0x2c12117c461137d 0xf041f9806103a6 0x23c45e481d3838a))) (q (q (w 0x13ac40087930f9a 0x8ba1d2c55f0d16 0x198c49f81c5087a 0x240c4788bc91622) (w 0x157c1d2822f8c46 0x17a43c0813907d6 0x1c2e0867f0106 0x2cbc392834a874b)) (q (w 0xf041f983210dd2 0x1e0409c868b01ce 0xc143e687931002 0x17a4410858b038a) (w 0x20c2f485731792 0xe94003867f013a 0xe6c39a83d281cf 0x24fc0e2848b00c2))))) (q (q (q (q (w 0x2f2458886630276 0x188c117890311e2 0x1e0409c80e70737 0xfac33f80830bd2) (w 0xe9a073c0070b82 0x2243a143a58ae6 0x24e41368461092a 0x1743328663127e)) (q (w 0x9ca02ec22f00b6 0x8041cd805d0a3a 0x39c1d2832b0ae6 0xfac04e80830bd2) (w 0x17600385c30b82 0x2262c581d30b11 0x22433a86771731 0x13ac2af830501aa))) (q (q (w 0x1f143fc85e90d16 0x1e0409c881d0f16 0x271c12a83b48113 0xac457f80e31782) (w 0x2f8c29a8bf9108e 0x101442c877d0256 0x1f143fc80d500da 0x1e0418288910f16)) (q (w 0x220c4ea88830c22 0x20c05885e90112 0x170c2e083eb0cfe 0x27440e80071122) (w 0x1c3c3b1408980ba 0x10f44948a81178e 0x19943d289af0d4a 0xcac44785890cc6)))) (q (q (q (w 0x1f144488089142a 0x13ac04185e900ba 0x1b0c33f405d800e 0x100c27d80c48107) (w 0x2134129876d01ee 0xb3c11a885f1176 0x14c406e8357054e 0x17042e1852f0f12)) (q (w 0x1c45086230cfe 0x27402e800f1126 0x2c606680c08113 0x257c14f82150731) (w 0x67c07a86ab054e 0x2f7c2148c7700ea 0x3c12985c313ba 0x22ba060c0070b82))) (q (q (w 0x307c28383ff081a 0x170406083570852 0x306007867f000e 0x1c41ac8c77042d) (w 0x170c12980b10182 0x188c04e867f0b82 0x22400780831126 0x226003805d1142)) (q (w 0x27647883f30b11 0x246c28383531769 0x15cc04e40b18256 0x217c55684af013b) (w 0x15cc40287d10162 0x14c403181390bd2 0x224c33f80890f02 0x188c0a8408980ba))))))) (q (q (q (q (q (q (w 0x15cc2c5889b1126 0xa9c44d85eb1126 0x11dc297878906ae 0x226c449867f0b86) (w 0x1c02e88a10112 0x306393871a8163 0x226c058869d08ed 0x17444988a10112)) (q (w 0x108a02ec67f000e 0xadc5e5408991c6 0x17ec1aa40b1813a 0x39e06783f2819b) (w 0x8dc23288c90ec1 0xacc2b981c081eb 0x6f42c3835482a3 0x2bd404e85fb02a2))) (q (q (w 0x2c143ec879f101a 0x3c423689bc82a3 0x54462c804d09ba 0x8d407a88630a16) (w 0x1e241ab8247054e 0x3d645288970a5e 0xb545688587097d 0x8d45ee415180da)) (q (w 0x3ac4c387610a0e 0x46c08b8199072e 0x13412984dd0392 0x1b840a880c7062e) (w 0x1f643cf880d0bf6 0x2bd407a800f114a 0x218c15988971762 0xf041dc82328393)))) (q (q (q (w 0x7242c58bc9037a 0x1e7c4068af51762 0xacc44b85730fb2 0x30e450841c990c6) (w 0x31645ef8a1b17ea 0x3d404480f50392 0x19fc00385c10b86 0x3d6007805d1152)) (q (w 0xf0443189890dc1 0xd5c123806515a2 0x14bc3c489810986 0x1f643cf880d0a16) (w 0x209c18280d500da 0x17ec0a886e080cb 0x1d8463b8c6682a3 0x10a40a8809d015e))) (q (q (w 0x6dc4718bdf13ba 0xacc4c4833d138e 0x194044886318d2 0x3d441380d5060a) (w 0x1e7c406867f0b86 0x229445488970fb2 0x196007805d000e 0x189c46b826d0cc9)) (q (w 0x2c62b980b08113 0x1942f487810272 0x225c3ec880d0cfe 0x2b7c582406580ba) (w 0x68c38b87190d9e 0x23341dc824f0532 0x27ac0448c470cca 0x17ac3ec879f101a))))) (q (q (q (q (w 0x194452889f0c36 0x170c1008083111a 0x1e003805d112e 0xf202ec2b310c5) (w 0x10c40ac406581d6 0x3d620185508107 0x1a0acc3811139 0x1e445f041a38d72)) (q (w 0x74e1a08adc8393 0x10bc003864d0bbd 0x1f0c22c8500842b 0x1c326842f042a) (w 0x307445142158346 0x142c10c868f036e 0x12dc00b850303fe 0xe2c1bb838716de))) (q (q (w 0x11f426e840f0d5e 0x100c1ed89090996 0x25c2e085c3000e 0x68c10a8c410132) (w 0x15cc6188c0c842b 0x3fc009803b003a 0xe1c00a801108e6 0x85e1bc837b0716)) (q (w 0x24aa117c2a70731 0x1aba119c6af06f2 0x85e2e18007042e 0x3052127c1a3042a) (w 0x93c119426d8852 0x3132119c215000e 0x93e285868f0bf2 0x9ce00880131709)))) (q (q (q (w 0x4c13987850d1d 0x5ec20142738022 0x2e54139829f8a06 0x1c119864f049e) (w 0x93e0d185c1042a 0xbfc05880d51745 0x14cc41282b90272 0x25b421480ef109e)) (q (w 0x20243ea890909a6 0x73c1e6850b10c2 0x15cc46b8595053e 0x1ab412788951186) (w 0x1c11986190c9e 0x68c10a85c10b86 0x326c1a181588163 0x1864620868f0a16))) (q (q (w 0x68c0588215042e 0x30606082988273 0x199422f8bc7044e 0x265c2e885d30cc6) (w 0x227430d8089182e 0x4e4451889510c2 0x13ac0588a151882 0x2c60d185c30402)) (q (w 0x4e60bb81810231 0x2c600386bb0161 0x140a0bbc42f0f85 0xebc0494215878a) (w 0x1a10bc48108fa 0x2c605882278d66 0x6421581350a11 0xdec3554135812e)))))) (q (q (q (q (q (w 0x1abc136817706f2 0x5f41bc86aa82ef 0x1abc0bb88bd0a06 0x1acc05881a3000e) (w 0x35c0734177800e 0x226c30d89e281cf 0x224c119c8a71142 0x68c00381770d66)) (q (w 0x276445341778162 0x93e05881a31142 0x140c280817b01e9 0x193432786ab049e) (w 0x1acc00380b102ee 0x89c11940f5800e 0x2c444981a301ea 0x14045a885088163))) (q (q (w 0x5de265870d01eb 0x16e40d1c4d7124a 0x2bac24c42278162 0x32544298b4f0ae6) (w 0x1dec3f4882b0f6a 0x1ad42dd85b90b9a 0x5dc26642338162 0x89e113823282ef)) (q (w 0x218435a85bb0b99 0x16e40d182270162 0x68c2e642278162 0x1ad442c85bb0b72) (w 0x218a113c2270162 0xefc43942339866 0xfb450c886c849f 0x1adc058426d943a)))) (q (q (q (w 0x16fc343817684e7 0xb3e0098c50853f 0x227a1a1ca290731 0x30d21a9c32b0c36) (w 0x23d44104359844e 0x185a1bdc8371096 0x188c455438188b2 0xa3c0ff439b9146)) (q (w 0x68e2df81a2851f 0x310450e826d0755 0x214417b87ba84db 0x318a042c085107a) (w 0xe9628185010e1a 0x3e446c837303e1 0x23dc49283d701ee 0xd64270830f007e))) (q (q (w 0xfe05882270b8a 0x24f2042c0850465 0x27a41e680850736 0x89c0588359007e) (w 0xfb45018872807f 0xefc43640858ae6 0xa7c01f43598b12 0xfe05886b70162)) (q (w 0x216444a8c8713ad 0x33c5c7429f807e 0x2c40d186fc874f 0x225c01f8859044e) (w 0x19f4139829f007e 0x2aec422403f8162 0x2c64468831110a 0x13449789650831))))) (q (q (q (q (w 0xdcc07641a389ce 0xa2c07c83db07ae 0x89e26d84cd0996 0xfc26f81a302ed) (w 0x146c1f68c4c807f 0xbe442841778d8e 0x2141598b75044e 0x5dc41388a501aa)) (q (w 0x1b1c61a8233007e 0x2162858498807f 0x10bc63b83731185 0x2e542808c1f044a) (w 0x17a42fe85fb010a 0x21c44d1892f12ca 0x1f543cd82270756 0x1b1c45188ab1012))) (q (q (w 0x5de45d884e810b 0x22ac1cd8573010a 0x1b1c61a803f10c2 0x2165248a02807f) (w 0xfe01f86c70335 0x2232112c3191869 0x89e4458883057a 0x1b1c11286c7007e)) (q (w 0xc0400f403f8d6e 0xfe364803e803f 0x220a139c4e71499 0x19f401f40b18162) (w 0x133453b84ca807f 0x2834269428b89b6 0x19c434429f899a 0xaf64418891111e)))) (q (q (q (w 0x76631381d90b2d 0x2f1a180c3171015 0x26456543b5886e 0xfb62a58c0e8777) (w 0x2c521ffc1f71189 0xacc54a44038606 0x9060958240880b 0x7621a9c59106a5)) (q (w 0x15643ff41d98afa 0x103e2ee88d4881b 0x3b2014c6530051 0x5ec62540ed802a) (w 0x55e1f281568847 0x123221bc1330d7d 0x17f40a8445f88de 0xd4e32e835282a3))) (q (q (w 0x315a014c3830051 0x18c437143838aa6 0x17f40e288f088c3 0x11b606b84bc88cb) (w 0x2a9c23288d115be 0x35c28e84bc88ef 0x276582809c891b 0x4400a80130eb9)) (q (w 0x126630d8066892b 0x88c10f828303fd 0x14ae612884e89c3 0x14a621785290391) (w 0x1a8c1ad8619117d 0xf141c0452d8d4e 0x154621885e68a97 0x15a22b0c4310751))))))))) (q (q (q (q (q (q (q (q (w 0x82a2b8c51d031e 0x1b6c3708049037e 0x15f612f8242837f 0x113a2cbc2890435) (w 0xbba227c6170702 0x99c22745b98342 0x10bc207802c84cf 0x152c28185010262)) (q (w 0x113e13181cc881f 0x24b22ddc7cb0cde 0x4c1c1437d86fa 0x26aa1c1c54f0aa6) (w 0x153c2a984c701fe 0x9b419582bc898f 0x2694281426d989e 0x2b1444242bd8a12))) (q (q (w 0x12922e1c88710ce 0x105620b841508a2 0xe0c189837d098d 0x14221c1c31306fa) (w 0x17bc0ac445198c6 0x28ca252c6930d22 0x2c02263c7a101f6 0x151e21885470c7a)) (q (w 0x882101c203066d 0x2afa151c2a303d6 0x16e607883150b72 0x12143db86c70ca9) (w 0x19f4299845308aa 0xf8428485010256 0x22c07f802b0856 0x1f3c175838306fa)))) (q (q (q (w 0xc3c49b80f906d6 0x1164542806a86fb 0x8b4039842917c6 0x23dc382801280d7) (w 0x9b2145c4db0516 0xbac03583838d8e 0xc3c49b80f90516 0x1ae1be836b0cfa)) (q (w 0x13fc1d783c30705 0x18541988339179e 0x29ec40181f10512 0xbac035854f0992) (w 0xc3c49b80f90f9e 0xf2035c36b0cfa 0x4ac284829f0862 0x246c016428b8a66))) (q (q (w 0x1824099836f06da 0x152c4718ca1005b 0xa7e497806b074a 0x1b4445189a310e1) (w 0x179c1bec5e90c32 0x182465084311192 0x89c076836d047a 0xf0e17c89c6875f)) (q (w 0x213c158884f104a 0x10bc1b6865a8857 0x8fc54284450bc2 0x1b1c14fc29f081e) (w 0xdb4076440f8cfa 0x68c25b86b106de 0x16fc47b86c7099a 0x68e33e806b09b6))))) (q (q (q (q (w 0x19f40d1840f0705 0x18541be85548347 0x89c07683af06da 0x1b1c1bec5530a9e) (w 0x1a521d7c1a30cfa 0x6dc2f4842b0a36 0x291c10d82731946 0x200c19d83930852)) (q (w 0x1854198822d0672 0x3b41b682a1047a 0xebc2df86c7044e 0x153c33e831900d6) (w 0xcc2139c1a30aa6 0x8840d881af1702 0x165a1d7c04d0602 0x4cc12f83390396))) (q (q (w 0x79414a425f898e 0xa841d7825f0472 0x1b1c32a80ed06da 0x9cc1c184db0b7e) (w 0x1ac0d1854f0aa6 0xe920d1c67d0632 0x19f414f425f8516 0x102139c67d06fa)) (q (w 0x10a430584510aae 0x2c101425f84be 0xfa40da8c6303fa 0x6c11f8529039a) (w 0xe941e2802d04be 0x1eac47a875a8017 0xdb4008402d8e96 0x6d62a9854f0c12)))) (q (q (q (w 0xb63d084df0059 0xb4009836d0811 0x153c2a98547036a 0x68c03582730016) (w 0xdb421b400b8cfa 0xb614980bf0c12 0x185413081cd1515 0x3044076836d0b76)) (q (w 0xf6c1eb802d047e 0xb626d84cb099a 0x310c22b82530f41 0x1cc21481cd0bca) (w 0x8f430a822d1006 0x154c0da80ed06da 0x19f40d1802d0a9e 0x2e363800b09b6))) (q (q (w 0x234a016c0410ee1 0x2fe3c787c90ffa 0x20ec44e8abb109d 0x310436888951156) (w 0x19f400586c70162 0x242a005c06b0346 0x225445588a30ce2 0x66c4eb823280d7)) (q (w 0x1ae113806b0a36 0x1542058c1c30381 0xbac0f882890522 0x9b403583730f9e) (w 0x154c2a7822501da 0x1b1c33e800b007e 0x13c341841480d7 0xbb417584c903d6)))))) (q (q (q (q (q (w 0x66e26d85b906e6 0x66c1138c81057d 0x19f429a822501da 0x153c2a9806b0d8e) (w 0x2e35b800b007e 0xfe04a80970ac1 0x4c40ae8ca7011d 0x14ac423403f807e)) (q (w 0xac4054406b90a2 0x3b6364800a8153 0x66e2d184810b4d 0x68e23e84790b41) (w 0x6d62d388030b41 0x1e620f5cb1b1119 0x16d452741f197fe 0x1684148865883fb))) (q (q (w 0x1040f842258b4e 0x14020f8c0150026 0x8b604c809707f6 0x94e00a80130059) (w 0xfe0ae803f00d2 0x86a12fc3190441 0x98618c81ed0542 0x24bc136c3e31169)) (q (w 0xb2139c0ed1956 0x14045ca85db117e 0x574076803f0a96 0x132c3428224807f) (w 0x19f40ae803f070a 0x12941d5422581da 0xd340e688fb189e 0x8e40f983310676)))) (q (q (q (w 0x1ac40988c611966 0x3b433e803f044a 0x24bc10b85a0807f 0xc3c175868503ea) (w 0x132c26984df01f6 0x57401f809707ce 0x1ac201fc0ed0cfa 0x1b1c01f40fb8262)) (q (w 0x68447385a2807f 0x10dc016415d836a 0x152c2998c3902b6 0x1424281844d0862) (w 0x23220e6c67d007e 0xcbc0168b950a96 0x19f401f81cd0266 0x3b41b7836d18c2))) (q (q (w 0xdbc61e41cd807e 0x14020e6c03f039a 0x3b4533842f0a96 0x14240998272842f) (w 0x85e0e6867d042e 0x11f40d1847901c1 0xfc076836b042e 0x2e0a070c1cd0132)) (q (w 0x140428483c5065e 0x14241f38c62842f 0x1212112c0ed0346 0x16d410b859d0b36) (w 0x11e4265421781da 0x25941128685042e 0xdac33e80e1039a 0xdbc0ae40e1807e))))) (q (q (q (q (w 0x38401f80ed0b5a 0x3b407085ad12ba 0x21b430e886a807f 0xfe364803e81c3) (w 0x73611b860d0bc1 0x21b210bc3e713d1 0x7e4108837003e 0x896144828d0b45)) (q (w 0x8e614382830b45 0x6d2139c57d0671 0x99c101428b870a 0x192c11e85e709fe) (w 0x120c2d0426780d2 0x2524145428d88fe 0xa340ae8c61044a 0x116a145c0ed007e))) (q (q (w 0xff41e38545094e 0x184c22783190442 0xcc427d84ff179e 0x6c65981f30672) (w 0x89411c81b50516 0xfc146815d18c2 0x7ce33e868301da 0x18243d082670025)) (q (w 0x5740da83e5098a 0x7cc33e8683051a 0xfc2a980ed007e 0x25bc009403f8d8e) (w 0x25604a827283e7 0x4d2112c6b7007d 0x4d6284850102aa 0x8e60f7831317ed)))) (q (q (q (w 0x261a133c64b136d 0x3d421982bd00e2 0x226c2f788a681eb 0xa4e0cb89fa8517) (w 0x9a2136c26d0029 0x8361538399041a 0xaf2134c3e70b41 0x994339412f825e)) (q (w 0xc9a14ac2a90446 0x1e444e0429f9922 0x14042818429024a 0x10f42b342a9972a) (w 0x63454842bd8886 0x228c1a0885c857f 0xcbe18b8a6e8627 0x1b3a19cc5b71719))) (q (q (w 0x16d4133434d96f2 0xe0e4ac8c0486fb 0x214a1d2c3d716dd 0x27e442943af958a) (w 0x641d243c590ae 0xf5e1df886e874b 0x216a0cdc1e90335 0x77446b43af875e)) (q (w 0xc040d781fe83bb 0x6ce0d981f887c7 0x94a0eec62703b9 0x29d443641f98022) (w 0xf161e2885c84a7 0x130a1fec0ef177d 0x1acc33f44098762 0x4c3af440f8d6e))))))) (q (q (q (q (q (q (w 0x323220ac0150022 0x5416744338242 0x5940b182e0859f 0x10de30e87a482c7) (w 0x22aa21ec3f3097d 0xfc431867d1666 0x3bc0fc44458d92 0x12ac440444d899a)) (q (w 0xadc06482d4889f 0xa8411040c9860a 0x103c003445583da 0x1341f1822088b3) (w 0x7a40e543e3862e 0xab418b8c0b0602 0x137409c4479809a 0x99412e8263041a))) (q (q (w 0xc0407f819708f2 0xc5c22a82ad1816 0xa9c0e5420d809a 0x8e2110c221043e) (w 0x15240d042398b6a 0x2b1c17782ed0a9a 0x21fc286888a8343 0x2814443426392e2)) (q (w 0x224440087cd10f6 0x115656b89d284cb 0x2e5c23cc5fb1599 0x214c4e2885c890b) (w 0x24fc42c44a590ae 0xe6c35144c790ba 0xefc438439b9156 0x21fc2f7887889f7)))) (q (q (q (w 0x14a653e88aa89ff 0x21fa2a3ca8d109d 0x28da2a5c8ab0a72 0x211c42885518c46) (w 0x155e20788508aab 0xb4a2b0c40f1019 0x12f22bec679060a 0x60c26740d381a6)) (q (w 0x16cc265828d036a 0x166e26d859787be 0x60e26481830369 0x3bc07581f30079) (w 0x2cec3de86ec807b 0x3ae56089db16c2 0x4435385350059 0x26ca2ddc0150026))) (q (q (w 0x1e822e2c4ab0a26 0x171e00a80110026 0x1fca0f8c01103e1 0x12540f880ed159e) (w 0x171c26b81d509b6 0xbca0f8c5c70d0a 0x16c40fd45d986d6 0x12842de841683f7)) (q (w 0x105c4e5801c882f 0x14d41f688fb08e6 0x25f407f84d509a2 0x5400880410076) (w 0x4401643ed8026 0x249c0fc402d8026 0xefc2558aec83f3 0x12542e384d911b6))))) (q (q (q (q (w 0xb42a287f307da 0x1374197402d802a 0x2bf43f1856887db 0x14e4287841794be) (w 0x1b04271801c892b 0x2b4c24a87a70943 0xac4b182b10b02 0x244c351835b04fa)) (q (w 0x4c00880310a72 0x7542078bf5002a 0x18645d54495805a 0x17a41a385df1676) (w 0xc43c286d10d26 0x160452f87390e5a 0x74c51044d18562 0x5400980110e8a))) (q (q (w 0x10d421484d08a8b 0x2fd424a873d176e 0x258c01681d5081e 0x4c00a80110056) (w 0xa9c12e8218886b 0xcc421a824304bb 0x4c008803b01fe 0x10d646d8317002a)) (q (w 0xd7c16980b31711 0x1d140e985451176 0x258c1588581086a 0x4439c80310056) (w 0x103c5fa80150026 0x10d61ad85ba83a7 0x74e2078bf503a6 0x2e423985930cf5)))) (q (q (q (w 0x248c30c86fb05c6 0x4439c80310d4a 0xb7c17080150026 0x103c1ad8bf50562) (w 0x7542078bf514b2 0x5425042e1805a 0x103c5fa80130022 0x3c2538c1e8943)) (q (w 0x1e0411084590b6e 0x9743c4824300ea 0x1d1419883330482 0xb8436084a11176) (w 0x103c5fa803b01fe 0x125439e802d03e2 0x74c3d388db062e 0x3e00980150022))) (q (q (w 0x4c00884350055 0xae2078bf5002a 0x31c10c838f0225 0xcec16882d3036e) (w 0x3fc46d800f062e 0x4c00a803b12fa 0xac4b182b10022 0x5400884e2801f)) (q (w 0x44e2078bf50026 0xb441a3827f0dc1 0x87452f86ed036e 0x11cc00388c30c66) (w 0xb3c15681fb0d82 0x1cb401880ff0226 0x38c02087390076 0x4400984950e7a)))))) (q (q (q (q (q (w 0x258c1588a5b002a 0x7c42078bf50056 0x16a2003c02d03aa 0x187423982cf0b62) (w 0x186400384150c5a 0x54008804101fe 0x1e2078bf50026 0x1c20781f917e9)) (q (w 0xac3d54007801e 0x4c008800705f6 0x1e0f886ab002a 0x2c2007c5d90f55) (w 0xc0c159802b8ae6 0x7c43558007060e 0xac1588688805b 0xc0c4be80ff06b6))) (q (q (w 0xc1c00880150026 0xae0f886ab000e 0x3fc01588dd001d 0x1c183830312fa) (w 0xb43a281f10d56 0x3e00980150022 0x11ca015c2bd0975 0xb630c800f05c6)) (q (w 0xb440a4825903a1 0xb40fc403185aa 0xee2fa868e805b 0x44e2fb83470d21) (w 0x3c239863f05c5 0x720e9c02d17ea 0x169420a81d316d6 0x11cc07f802d17ea)))) (q (q (q (w 0x540088041001e 0x3e00383070026 0x2122008c5eb10d5 0x14344e24013958a) (w 0x761df8816802b 0xb6351827d0d4d 0xd401b898b0f61 0x1cc22b8b48806b)) (q (w 0x96c15740418036 0x7243c0838081ff 0x5543248a670f66 0x246c217854f0a02) (w 0x190c320800e82ab 0x7bc2d88aa88393 0x5460a6815083a7 0x182c33984490bbd))) (q (q (w 0x24400741d58c72 0x86a047c08f0126 0x2282048c5b1055a 0xf7c27440938c3a) (w 0x3a0f8c4d3099a 0x192c00741f986de 0x21ea10cc64903f7 0x6d2110c8a3178a)) (q (w 0x60c26541b5851a 0x132c2a48183899e 0x21144f288568483 0x18d41b086a484bb) (w 0xaf611f8336855f 0xf0a167c39b1129 0x2f3c19942e18562 0xc1e2ad800e85c7))))) (q (q (q (q (w 0x21b219bcb790011 0x280c432436193da 0x19d4255887b10fe 0xe3e3248a6c8703) (w 0xe6e2f0847d0bc9 0xede36983b711a1 0xbf631282fd0cc5 0x32416c814d170d)) (q (w 0x354182806d0b0e 0x255433c81508787 0xc142fe83c3097e 0x18f4007415181aa) (w 0x14e44d743c38c76 0x10262048412882b 0xafe2b482bf0acd 0x20aa209c2cd097d))) (q (q (w 0xddc1b5883d0dfa 0x2a7c18286cb167e 0x17bc41a443585ea 0x11ce1c886728893) (w 0xdac17a8305167d 0xddc56a447d953e 0x2a7c23e882b0b9a 0x10d621a83051022)) (q (w 0x2b9423ec4830305 0x125626d85b307be 0x102a062c0c5011d 0x2b4c40a440b9806) (w 0x25c50344a190aa 0x23ea205c40b0cb2 0x17ac44344d183d2 0x35400e44e3910a)))) (q (q (q (w 0x5200ec4bd0976 0x33c24240158a72 0x15161f285a0890b 0x227c4528ac510e5) (w 0xa1c028825e8b27 0x66c0f485a30cb2 0xf7c20780ed0b6a 0x66e076808f11d6)) (q (w 0x7f42d381ef0815 0x6c2da83850a8a 0x6e076819b081e 0x6600c8097025d) (w 0x62097c1a308a1 0xa3409740198aa6 0x5c00c800f17d2 0x141428585ec8033))) (q (q (w 0xfc1f381a318c6 0x19f462783ab01da 0x8e400c412f881e 0xa8400d80ed0b6a) (w 0x88c10a81ca8033 0x85c5f98c6300a2 0x19f42a783e715ca 0x6c00b80ed0b6a)) (q (w 0xe620cdc0190632 0x374504815d033e 0x16d45c081cb00de 0x5e18c801701da) (w 0x144007855315c9 0x66c00b822304c2 0x16d418c80190d92 0x5e363801b01da)))))))) (q (q (q (q (q (q (w 0x3d200cc4951265 0x132c266812f07ca 0x8e400c84070a6a 0x1b2426f84450d8e) (w 0x3b42da840f007e 0x3bc0174017802e 0x7242d4401b89be 0xbe2808921098a)) (q (w 0x2b4c43d803f1899 0x208433e88a31936 0xdf400740dd8abe 0x3b400d801702aa) (w 0x21ec28683608037 0xac44f940f58036 0x644258891025f 0x3d42df804d08aa))) (q (q (w 0xc7400d887b0956 0x6140ae40dd81ba 0xe142648a1e81eb 0x6d41748be682ab) (w 0x5765f883750b4e 0xf9c56381850b71 0x5520cdc4df115a 0x2b1c456819b0f9e)) (q (w 0x19ea0aac31509be 0x25840a586e115a2 0x1a4c16981bd088e 0x1f343c982d10d22) (w 0xe9a0cdcb4b1002 0x2ce4260867b0c06 0xefc43d85130956 0x20043e68793007e)))) (q (q (q (w 0x66c1a483131696 0x55442582b110da 0x221a01fc67d1146 0xfa0cdc0dd0d92) (w 0x212c0cd883705ee 0xfe2cd86b702aa 0x66e5c580c71239 0x1b2435b80dd110d)) (q (w 0x24dc0d08c3481bb 0x139c18d867d01e2 0x37635b803f01ba 0xac40cfc57311dd) (w 0xfc44880dd1096 0x21ec01f80ec81bb 0x3c40d040dd81ba 0x3744d9886c8343))) (q (q (w 0x21ec45185130956 0xfe33e803f01da 0x3761b28a5b0d51 0x20c2168a5d04c9) (w 0xf2c0a78a968347 0x28a4541810d0216 0x96c09b8399045a 0x68c121807300de)) (q (w 0x290c144800f011e 0x24dc17580c302f6 0x1d941a886990d2e 0x2294361836b1786) (w 0x2174158884b0d66 0x19241d940c38566 0x2082085c267001e 0x152c167410d807e))))) (q (q (q (q (w 0x2be057808e826f 0x23a099c133011d 0x3dc04740d981b2 0x4b6096808e81ef) (w 0x252047c127011d 0x103c2224095825a 0x53e2b982fc824f 0x9020d1caf508bd)) (q (w 0x5cc62e41fd89aa 0x6f41db416d82da 0x85636a858b0b12 0xc210bc99f0ed5) (w 0xac4384877b0fd2 0x267c33e885f0606 0x6fa116c8610402 0x15e45cb8b8704a2))) (q (q (w 0x8b42c58ae915f6 0xb541708149019e 0x1fa43da82170e12 0xc0c100899f0ef6) (w 0x2184158867d10be 0x133c1e684c6842f 0x8b607884dd1626 0x260433b81511739)) (q (w 0x90618181c3138e 0x2bec48e848511e5 0x90440a822d10a6 0x1dec3f487b5091a) (w 0x8b618181c30cba 0x70633a86790381 0xc0c2078863045a 0x19f442f883f0386)))) (q (q (q (w 0x203c2db8852845b 0xc4423c82eb15f6 0x33c40a81ef172e 0x15cc16a89c710b2) (w 0x1dec3f487b50cee 0xadc06782d484b7 0x11e41dc834d04bf 0x1ed412d858b0b1a)) (q (w 0x19ea12dc77b0fd2 0x1ed45cb843d058e 0x2a9c12d81c50dc2 0x9863f4848d0ef6) (w 0x33c08ac115097d 0x20ac12d8261056e 0x1e7442c425b891a 0x3c4130cbfb05de))) (q (q (w 0x19f442f849f05ea 0x994359886284cb 0x215c116882b107e 0xd2c0a2810084cb) (w 0x3c440a8c3b01aa 0x19f4185826101be 0x2b44431872110c2 0x7040e281bd081e)) (q (w 0x20ac132825b0cf2 0x20fc3bd87b5045a 0x2172116c86110ae 0x258212dc8610d82) (w 0x163460c875304b2 0x2e72130c30315d2 0xb645c3867704b2 0x996181840305aa)))))) (q (q (q (q (q (w 0x19fa116c22d04b5 0x8b4340825b8d16 0x99e29f8b7e845b 0xa1e29f8bdb0ad1) (w 0x15720c8cbdb0321 0x133c563847f030a 0x137c0788abf01da 0x132a0aac31502aa)) (q (w 0x3b40ae8bf10d0a 0x1a9c29a853910aa 0xfec09a415d86b6 0x7d456e80f70a9e) (w 0x128407c80ed03ee 0xc3c0ae82ed05d6 0x215c41f886302aa 0x4d6207822d10be))) (q (q (w 0x20520aec27f1949 0x7045bc41f797aa 0x19f4430422d837a 0x2164363823304ff) (w 0x1b2442b42338d6e 0x157c33e8c94851b 0x214429428d851a 0x217414682330b36)) (q (w 0x2e92119c27f0d8e 0xbec42f427f8b0a 0xf7c0fe428d8466 0x7c406f898a83fb) (w 0x205417f86a30a6a 0x137409a823310be 0xf7c2d381cf0c32 0x22e20fec1fd1266)))) (q (q (q (w 0xb3e49983df08fa 0xb3c0fe840f10c5 0x96e119825a83fb 0x96e12d86c310c1) (w 0x76c58b8b030b31 0x29c33d822d095a 0xa3450b857314b2 0x96c42b813505b6)) (q (w 0x1fa43da840f10c6 0x21640edc3eb0ef6 0x2c4c41f41fd83fa 0x1a2c1208217102a) (w 0x267c181867f0382 0x217c3bd87e90f6a 0x21742db882b0466 0x7f40ed88590b5e))) (q (q (w 0x20ac0e9883e83b7 0x19cc365847083a7 0x29520fec5b1055a 0x241210bc2b105f6) (w 0xac42c042418c66 0x15f40fb425b85f6 0x130c255814d10aa 0x35c42f883f097e)) (q (w 0x8cc0ed8853077e 0xac45bd84c2829b 0x4d20fbc0d705f6 0x214c1df81f7029a) (w 0x4d6119885f03b6 0x11a0a6c2330cfd 0x110426183f901aa 0x2b4436d86e1088e))))) (w 0x25dc0e181c5037a 0x7de1df86750b1a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,113261375987870),(4,14647012050793696116740),(5,136904634532059),(6,1085498367583641769),(7,13825851550),(8,1053952271551668296),(9,1053942375946723382),(10,572019281593327689),(11,136904902926505),(12,136904768807113),(13,136903895883929),(14,109961364078674),(15,1080973873007231088),(20,1148544913539260591),(21,436900847076130893),(22,8523595823),(23,596757225156477615376432709798),(24,2515288684753101992688961135443972),(26,12214272007),(29,68726658138189),(30,72846340961476385648615575),(31,136905305038960),(32,8670893063630996660410),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(46,139650460008499),(48,15089778950057228369924),(49,139104127639741),(50,106663500783767),(51,508967238213836873),(52,1062978720179380399),(53,9372081028507381448758),(54,3758383124),(58,13691617436),(65,1062978719441445059),(66,68727060791369),(67,14942214005766452543494),(68,62129655570479),(69,855785096552456355),(70,1071986469458370723),(71,873801142919995547),(72,8892371076208338976932),(73,9150665994297548857451),(74,8633950029289935356063),(77,127006143865001),(78,3984960641262296367110),(83,69825901371471),(84,4026982425),(85,572025878663094352),(86,571989592027619366),(87,13020446739),(88,53879828267049),(91,14462607681895216250904),(95,579387977797812130688010534940),(96,1490718417781882920),(97,9335169525958365282355),(98,873787398487720084),(100,66522869604371),(101,14315177848892333588552),(102,2292182183949005777313539297427460),(104,21104029974469940420186047504741089284),(105,50583038042137),(108,873787398689071253),(109,65288783381670813104267400),(110,4685896363877215911983),(112,8855491107653075984456),(113,4685725226541284319257),(114,1252017190694215698),(115,310768716663095302),(116,873787398823288983),(117,11602063193990439786260920118037930433401386483716),(118,16711991515),(121,123156577640507),(122,1044962122109927615),(123,106664910143639),(125,999919526551707807),(127,1080961229026320552),(133,8671014676764122488990),(134,136905304703000),(137,8389484589),(138,45083332485140),(147,16711901310),(148,13422370833),(150,873801142920011931),(151,6912884791),(153,986394983572717723),(154,12482723869),(155,76776087785532471244718177),(156,7969853728537095381128),(157,508967237542584389),(166,16912957498),(167,62129655570511),(168,299615645683275196378770358276),(169,1053944575775580218),(170,1144051209583648921),(171,8523409194028849610910),(172,1135035763991068765),(174,21104029989325219710870354255985819652),(177,252231819058225183),(180,1270064574820999191),(182,9150422796067702013983),(184,427872753006354440),(187,9297978738109106208827),(193,1044962121640165574),(200,1297106513885888536),(201,51683221266458),(205,616562148430563644430633861161),(207,6912958514),(208,1013428675763691673),(209,2251582701815918247153089135116294),(213,1342132618984276011),(214,66524614680598),(216,1400997),(217,819750801170038951),(218,1044962122109862046),(220,131949918642217),(221,6789194546679119134856),(223,64469099436978589752428320864226902020),(224,5570494500),(228,132507192058014),(229,11544076450),(230,1085498367852109997),(232,307032101584110996091390001156),(233,72846451641929823662030888),(234,8892389116999288594608),(236,62129319567395),(237,13490405434),(238,62129319632943),(239,10846928735012546469922),(240,10847144907794861588519),(241,727939572774482331711354249224),(245,9372026982012914884704),(248,9150625515234061910166),(249,8892375605648972603550),(251,3062488294402820194308),(252,113262516986030),(253,1076489519061647518),(254,72846562344937012799799465),(255,1035927981531652258),(257,103366643802266),(259,3758432263),(262,72846340961476386118508697),(266,973053513498878080231114063876),(267,68727597359133),(268,131407411994782),(272,1135039062123347988),(274,16711901371),(275,9372081028507381792864),(278,458787),(279,7010609525906256240800),(281,16711630906),(282,71335294173751263377039523),(284,136904701305001),(285,1080963974248136761),(288,572013784102199369),(290,138554169589859),(292,1342130966160039973),(294,100617059377302),(295,139651399532613),(297,1080973869248774251),(301,69827108986911),(302,8264979114616651776094),(303,3758391315),(304,20605488383549778781570027985783881732),(305,138553499271261),(306,20105973024031469129814798368340230148),(307,572010485164269593),(308,130857454854351),(310,8523382158137434161310),(311,571987942156083236),(313,8633932013241286017178),(315,8389533793),(319,445907495031341106),(323,69825498677279),(325,1135043461243666541),(327,1035932929870848162),(329,7010609521507941212313),(330,596759038582046463027678879880),(332,1369121227842879528),(333,1369155862660497452),(334,1369155862660481064),(335,5719862356479637961961729977188370),(337,72846340749794557503545480),(340,72846562340428466511110303),(343,69825901060143),(349,14647012062340782800900),(350,1058449279075770522),(351,18777313066954025293598654321611816964),(368,3691282457),(369,112162938249370),(370,51131250573341),(376,1080992568865448030),(384,8560194570494699405465),(387,140202699505838),(405,1080992568865448047),(407,7969898756287098986646),(411,14647084125979920089092),(412,8781690621113876734121),(417,67706856507945140240998552),(418,68725986779165),(423,136350717116453),(425,1144042955796766823),(426,227803939328038019636633059332),(427,16980213949),(428,1080973869248774242),(445,1080963977402581104),(446,1121525515335098537),(447,1062978718233223341),(448,1135039062124068947),(449,72544109475045882166034568),(452,126456052408487),(455,129208120107174),(461,129758144356522),(464,45084607799346),(466,999909631282561182),(468,67103463590368790980288686),(471,1053952276450648122),(473,8781695141206379839646),(474,1486237360290619461),(477,932356736383549611),(478,6174433300),(481,132507192090782),(482,8855446071660761366586),(483,13423386818),(484,1008906380478488630),(489,1468216364308684866),(490,1468229558850871362),(491,136352864600133),(492,136905171460297),(494,1085494517682479270),(497,574473698879455158262861996185),(500,1035941177416278210),(502,905316444572688534),(505,2545817330752501710854),(510,122059280867481),(511,1040440927611838622),(513,66523205230612),(514,68723436503066),(515,8855491099960185708638),(516,70125372288515541186609172),(518,1148540513278083126),(519,255),(521,45084540608549),(522,572019282264465499),(523,2576175533993503016807097075695622),(529,534846318811117921241675260040),(533,1135007171857055780),(537,3323194890705046176260710890452920916756365330),(538,92367097372712),(539,69826572542026),(541,817073675336435017756311044138),(548,1053934680170930216),(550,999917878357901465),(551,139652607492179),(556,136355080093915),(560,2576175538225223023313416739667972),(562,7584145453),(564,172882053737965714429857608114666477846534),(566,6174687261),(568,123159329726664),(569,8892402629997261095101),(571,118781131205222068209713156),(572,14315182367881767813124),(580,572010484292198432),(582,6510231581),(587,12396716465226540220488),(588,508965588677959753),(591,837753101695270969),(593,1008921229322191048),(594,72543814219044958725963834),(595,1080987069898670280),(596,8389238825),(600,14647124667723489001476),(601,59928887050277),(603,100065961246871),(616,127007083274403),(624,574473698252265855907775398024),(625,1080992568462647392),(631,8389533713),(634,56826413176181623748255826),(637,138551887888453),(639,1135035763588440154),(660,1144052859521712237),(661,9298239977124264730678),(662,1058448727709048926),(673,139100435644470),(674,130857454854339),(675,1135035761172521014),(677,9372081016405639307359),(680,572019281996030043),(682,76775275867520120086290486),(683,12214845494),(688,1032209),(696,53332622417945),(704,571987942693027871),(713,1144046262452551806),(715,136904701575369),(717,16711999689),(737,1080992568463392864),(738,8389353545),(742,139653010489403),(743,90069069184355891866329122),(778,1071985916682657967),(802,918838790138970266),(808,127007083389097),(811,876589),(819,109958746873863),(823,1062978717293699247),(871,14351864145614343290884),(872,8389492833),(873,14499438098204019703812),(874,1769969080590188548),(875,14794631044877875544068),(876,15089787958356128956422),(879,3252489),(880,14315015698961427202052),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,3186987),(886,14351918195407746891782),(887,65289410679062857581273236),(888,14610172612439680614406),(889,3187007),(890,3219755),(891,7010609525906390458528),(893,151098332143503642042877495923767377002502),(894,131952670662715),(895,3219739),(900,7583932457),(901,3252519),(902,126457461932231),(903,3219787),(904,3219805),(916,193137688850243785514731831302),(921,3252551),(923,3187019),(932,1071983718196240559),(945,14462675240287337824262),(946,139100771770522),(948,69826169856070),(949,66524480462884),(954,215509111209993),(960,139104127639708),(968,132507057873052),(970,314465787518850522659967598598),(991,855785096552472739),(1003,9371954918371161129135),(1005,131957099831405),(1007,569483248557709473859642834972),(1009,23575750731575332442406918),(1015,2535489386385262585722263803396100),(1017,981897980142665818),(1021,8523287544602980450359),(1027,72845197051658138817970329),(1110,118760544854169),(1112,14462598659850004201478),(1113,1582191371073917402547305542893572),(1115,123158724870213),(1117,69826370822199),(1119,1071985916682657955),(1125,117572721930475793989894150),(1127,188181697009966716149051817988),(1128,14499483139698522718212),(1131,7382818854),(1136,123155503644693),(1138,60480320782378),(1140,68726859587658),(1141,1121523314097201315),(1142,62129789820970),(1143,6577414194),(1145,6577266724),(1146,3691323417),(1148,5302198277),(1149,127007083274406),(1150,5503524884),(1151,53332622811168),(1155,68725987041340),(1157,69826572509246),(1158,1058467972921188506),(1159,120409812099222),(1160,10201006085),(1161,69825498669118),(1163,1040432681274646678),(1164,8389533756),(1167,7248633924),(1168,120960977551519),(1169,8523472958),(1172,8523489359),(1176,508960090515644448),(1177,130857454854345),(1178,1071984270166646953),(1179,102816686727318),(1180,69826572509222),(1181,6912786470),(1182,7382818886),(1183,69826572509254),(1184,1884165),(1185,572019281593229374),(1186,69825901346895),(1187,68723637968922),(1189,122602056712224),(1190,120960977592474),(1191,30790016860180),(1193,12214804485),(1194,66525017374745),(1195,128651249950725),(1196,131956429430987),(1197,72846562344937013135147177),(1198,132506722296015),(1203,2693476858882863341588),(1204,2271830445472209030954462866440196),(1208,123159933067357),(1209,1663173),(1210,2271904730338006148787891343589382),(1211,7248560201),(1212,68727060914268),(1215,8389484636),(1216,6174687257),(1217,8855473093252888666182),(1218,130857387499689),(1219,102265051635863),(1220,32439351353369),(1221,30790016876566),(1223,1080992568865447998),(1224,7584178244),(1225,8560118009301235474568),(1226,8389484604),(1227,876621),(1230,69826169856038),(1231,102265856147493),(1232,8389533741),(1233,508967238280945737),(1235,7248633892),(1236,1044962120432017571),(1238,12818833502),(1239,69826572542046),(1240,8892393622247377756318),(1241,6174687305),(1242,30789681356820),(1244,32989107265556),(1249,6577340471),(1250,508960090515800137),(1251,30789681315865),(1253,69826572509278),(1255,7248601129),(1256,62129588461638),(1259,8389361723),(1261,68725987065885),(1263,15905824865),(1264,900819989152989241),(1266,69825297080375),(1267,69826169856094),(1269,7584178212),(1271,4464440851153048338457),(1272,1071984270166532259),(1273,6912884786),(1274,12818833518),(1275,5369307206),(1276,62128917127238),(1278,6174613524),(1279,8855274924975357558894),(1280,104465886945319),(1281,68727060840521),(1282,4685936918816266256390),(1285,62128984006692),(1287,32989308715044),(1288,104465886994601),(1290,15705358435),(1291,12483739699),(1293,12282224793),(1296,571990141984759834),(1297,127006345191593),(1298,1040435979876753577),(1300,123156108107928),(1301,109409930715239),(1302,68727060832347),(1303,68723637968938),(1304,14497136735),(1306,1058450378654703779),(1307,69826371133531),(1308,855787295844065431),(1309,1148547113099706558),(1311,68726725288027),(1312,130857454854215),(1314,855787295642877985),(1315,1269909),(1320,7248511044),(1323,69825498406943),(1324,69825498374175),(1327,8389402653),(1328,1139539911093215405),(1329,53881573244949),(1330,122608164495519),(1331,1062978720179642575),(1332,508967238280912973),(1333,752135226389880882),(1336,8855491124145750409254),(1337,106663500832919),(1343,8634085152667758051421),(1344,69826572066863),(1347,9372062984418836283486),(1348,5503483933),(1351,819747501359702073),(1352,2292152470062705267505270049783812),(1353,8389533755),(1357,9150593986731625611357),(1358,279255616248537126),(1359,100066833408057),(1360,1053954476615459010),(1362,6107578445),(1363,6510231629),(1365,188180185373013794954013704196),(1366,6577340475),(1367,6510329873),(1368,69826572542014),(1370,1008921229187940551),(1371,571989592027619350),(1372,6510305300),(1374,8120508433),(1375,104465954168985),(1377,104465886920857),(1378,7584178249),(1379,122060287697049),(1383,6510305353),(1384,1751945887061426180),(1385,6510305305),(1386,12752183449),(1388,572019281995718711),(1391,14499577742229806120964),(1392,8855473106448706035808),(1393,1085496718383702214),(1396,7248314409),(1398,5503483929),(1399,130857387450534),(1400,69826572148783),(1401,2576143350272859703850055873200134),(1402,3959881757),(1404,37387153735700),(1405,7248355364),(1406,69825498677327),(1410,753683),(1411,16118471590744972842036195098447888388),(1412,16118471590744972694453230911470223364),(1414,69825901322319),(1415,136355146301539),(1416,7584202769),(1417,127007083389081),(1419,1769960285570908164),(1420,8523669551),(1422,130857387499686),(1423,127008492822678),(1424,132507124949193),(1425,4899520520),(1426,109406776270916),(1427,8389402683),(1428,57430913249739798144680103),(1430,68727060914273),(1431,32989107134483),(1432,8892402629997260054577),(1434,91882531741305218944827432),(1436,8389492827),(1437,1416267477408586064645015188729272055726391300),(1438,252231819058339862),(1442,283757564930498568),(1443,495452590437032015),(1445,1024045),(1449,118479416146543790858043398),(1450,8389402701),(1452,110513200767071),(1454,8389484580),(1455,900763910636969992),(1457,68727060832333),(1458,136905304801392),(1461,7584178217),(1462,139654688211003),(1464,104465886945433),(1468,671779),(1472,12684927138),(1475,170849024859902946555495235588),(1480,7248355348),(1481,74962256325246107747139769),(1483,1751954682080706564),(1485,62129655504975),(1486,7248560169),(1487,8389484585),(1489,490942940676767764),(1491,8389533787),(1492,69825901084719),(1494,69826572116015),(1495,571987942693027887),(1496,56628607336493),(1497,508967237542551600),(1499,8670956115124821655739),(1500,1024029),(1501,8389492795),(1502,69826572460111),(1504,66524480421913),(1505,139100973129898),(1506,8389353492),(1508,7248601156),(1511,13691756731),(1512,6577340435),(1513,8301890620464873996441),(1514,123709756465305),(1515,102816686727321),(1516,12550856857),(1517,8523096095),(1522,4464440851152175808532),(1524,1040440927007817886),(1526,1076487319434092694),(1527,1076489519061254295),(1528,127006949236919),(1531,8560329682882506596518),(1532,103366643867802),(1533,127005875314838),(1534,12282282143),(1537,140202699243687),(1539,860287595661549730),(1540,215506963595273),(1541,8892371076208338976904),(1542,68727060840484),(1548,7181205540),(1552,8707709974640019710116),(1553,1080992564704575596),(1556,986394981894971547),(1558,1071986469458272429),(1563,6913015815),(1564,129758144225455),(1568,138554573144173),(1570,9372081032906099441784),(1571,1144046262451945540),(1572,831929559901807478700528697376),(1575,9372081028507650031742),(1577,72542411928684700266545172),(1580,1144014369366941753),(1583,9372063014105919062136),(1593,1144037463138041982),(1596,72542264336717712349085716),(1597,8191327255110419177624),(1598,65289410679062857379946644),(1599,8486340043501166444638),(1600,8855473085561676226654),(1601,100065759666233),(1602,129758144315567),(1605,70426939602078055414423712),(1606,737844302162181460226912567322),(1607,62129789599789),(1611,8855491099959246184554),(1612,1080966176425631856),(1613,1135039062526001245),(1614,68727060594729),(1615,1040435979876753583),(1617,76775645045663053291045066),(1620,9372081028500267327595),(1623,819747498742341686),(1628,127008559980710),(1629,9150639002939575582780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2178986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc10a8ae9016d 0x298a05bc05f088e 0x74a10ac6e1172e 0x216442e82610ed6) (w 0x216c2b985fd04b2 0x71432b88f30b1e 0x12fc06780b70d16 0xefc0fb84bb15da)) (q (w 0x8cc42f8135029a 0x1fa43bd81db10a6 0x33c05b82150f6a 0x7dc25d8aed097e) (w 0x76c4298135077e 0x2de3bd87e90f6a 0x4d64a28633168d 0x1b8423c81c50b1d))) (q (q (w 0x74e1f384ca829b 0x3a0edc5ef103d 0xa2a10ac37306ea 0xb3e181828d8d8e) (w 0x21aa16acc411076 0xb3c22442ef8bde 0x223a167c2d51882 0x17bc30287fd02ba)) (q (w 0xbf62f7888485ab 0xc4e2f78605017d 0x19ca18ec0f1122d 0xf9c01e434d8392) (w 0x3bc0da403d87ca 0xc721b0c4cf0996 0x7cc07b43118622 0xc761f283e701f2)))) (q (q (q (w 0xdd60e4854501ed 0x3a1c2c5ef111d 0x14ca1d3c5530a9e 0x171427f415b82b6) (w 0x34442d43ab8d16 0x180c3e487fd0f1e 0x100433940d18bde 0x72414282a30672)) (q (w 0x289448b8181001e 0xc2c0f783dd0b5e 0x10220c0c5e90fb6 0x146c2b3848701aa) (w 0x133c29a84d505fa 0x2c4c02781db09a6 0x1f6c0c085af07be 0x13c07c8374809f))) (q (q (w 0x1f6c2d783df1352 0x28dc27f404f85de 0x18645fe859f121e 0x72407c863f0a52) (w 0xbca0c0c68b0fb6 0x3e430c859f13ea 0x1f6c31f85290392 0xbf42a684d30d16)) (q (w 0x1f6c0e480f90302 0xa160e189ee8303 0xc340e7828b03b6 0xbb41798449061e) (w 0xa8e345804f17f6 0x73c18782850515 0x2ff4176844903b6 0x13c3458bfb1436))))) (q (q (q (q (w 0x14a448984fe850b 0xd6c10a83770a9e 0x134c36582fd0546 0xc4a151c7db0d16) (w 0x111c2b1830d805a 0xbf42948693031a 0xe6436586b90676 0x41414b81890286)) (q (w 0x11422e82090206 0x73c17382e9001e 0x16ac3a48449059e 0x3e407881db001a) (w 0x1f6c34582a301be 0x3a006c181009e 0x320c6c5490a9a 0x3e414242a397e2))) (q (q (w 0x50c18942858546 0x41422081710287 0x2f941fb89230d4e 0x76c1458449008a) (w 0x3c417a85ad0b62 0xbac13580df063a 0xa141ff800f05e6 0xf3402787db0d16)) (q (w 0x5c6151800d07ce 0x2d1422089290285 0x1145f283f7020a 0x16c40ed828b0892) (w 0xc7407882f50b5a 0xbcc175826b01be 0x1f6c34583ff001e 0x341f383cd009e)))) (q (q (q (w 0xfda0a1c1710546 0x5c602282091662 0x17a40b88a1b03b5 0x73c17682f50fb6) (w 0x60402780f905e6 0x7bc224859d079a 0xa8c0a180f905e6 0xa4206400d801a)) (q (w 0x3429486af05b6 0x360c0868b0546 0x23e4351860501d5 0xa603d807f0a7a) (w 0x1f6a027c7c915e5 0xa4189407f8d72 0xd9c36582fd13b6 0x342a386030d4e))) (q (q (w 0x9ac2d782ef0892 0x1f6c2d8807f0a52 0x1b2c17e40eb8d16 0x5c610b83128287) (w 0x1b2c17e853f0052 0x180c03f852901d6 0x16c4224800d0a8e 0x1f6c2d782ef0d16)) (q (w 0x17bc027402984d6 0x197429f831300aa 0x248c35386030fb6 0x6061588bae81d7) (w 0x151c3ed8a590285 0x13a104c68b001a 0x164432e87fd0302 0xd6c104800d0a8e)))))) (q (q (q (q (q (w 0x1a2c16786b90a52 0x85e2f787db0b62 0x1f6c2d783ab05dd 0x180c52c830c850b) (w 0x32ec19d83328547 0x54c10b86810262 0x151c3ed85b113ca 0x1a2c2078529001a)) (q (w 0x11744ba42e7850a 0x1f243fe82e7001e 0x1a8c0c085910cba 0xb3c01486a706ce) (w 0x103c29487db0b62 0x17bc345800d0a8e 0xd7c07d815285cf 0x164432e8161009e))) (q (q (w 0x103c2948181042e 0x1f6c2d882cf050a 0x14d4345800d0a8e 0x13e2f787fd05ce) (w 0x3c22e820902e1 0x103c2948181009e 0x1f6c2d882cf0052 0x1a2c00685470c06)) (q (w 0x4cc4ae81f28053 0x141a027c1c90a8a 0x11cc24e847108a6 0x7240278333179e) (w 0x17a43ed80290d96 0xdb44ae800e809f 0x13e3ed8029009e 0x3ee3ed81c91641)))) (q (q (q (w 0xb3c075cbaf01d5 0xae41af82fd0b22 0x1a2c006854702a6 0xbf42c880ea82e3) (w 0x151c0a982b906be 0xba075c68b001a 0x128c26681ed08a6 0x16841f3803d001e)) (q (w 0x14d407582ff03b6 0xd7c3ed81c90d4e 0x5c4006854702a6 0x19cc345840f0a52) (w 0x3ec0b882ad03fa 0x7242078529009e 0x17a43ed80290d96 0x121c055402f8d16))) (q (q (w 0xbc27f82a50ce6 0xbf434586b90a52 0x7242f480290d96 0xa44ae402f8fb6) (w 0xbe017800f0fb6 0x143c4ed8afd0545 0x1a2c00685470a72 0x128c2298920809f)) (q (w 0x76c339820d08e2 0x17a416782ff055a 0x1a2c00685470fb6 0xa601780970052) (w 0xcec1b781310665 0xbc014869301d6 0x1a2c02784ff0abe 0x1ae429440298a36))))) (q (q (q (q (w 0x50c3ed868b0052 0x1b2c3ed40298fb6 0x2ae52f8312809f 0x1a8c352853d06ca) (w 0x342a381610c06 0x18fc2948619005e 0xbf434587db0052 0x1b1c3ed400d809e)) (q (w 0x36345800d0516 0xe12014c2250465 0x1564183402f801a 0x276c4b4856c81d7) (w 0x148439f8c4881f7 0x3ec29f815d0dda 0x1a4a07dcb19014e 0x2f6c0ae8521028a))) (q (q (w 0x17bc30287fd01f6 0x255c30187db0cba 0x14a401780a707d6 0x13c17e868b00fe) (w 0xbc0068a15186e 0x904207852881f7 0xbc0068a150d16 0x1ca417f81068287)) (q (w 0x30dc2ca86a507de 0x1124167896682a7 0x54c30c8673055a 0x1a4c2b78149090e) (w 0x1164290818f068a 0x14e429f84ff05aa 0x1a044ab87db0bd2 0x1ff40068a15186e)))) (q (q (q (w 0x14a458c85ef0286 0x13c17e82ef00fe 0x54e01780fb0d16 0xa941ca87bf0485) (w 0x11cc33983310556 0x15b453f848708b2 0x3445ed82670a8e 0x186416a82a306b6)) (q (w 0x54c35189db0d4e 0x17bc0a1807f0a52 0x1a044ab87db0bd2 0x13c17e82ef186e) (w 0x285401780fb0d16 0x2b542a340d1801a 0xbf43538a5906b6 0x3440ed868b009e))) (q (q (w 0x285461b895705aa 0xbf44ed8529001a 0x904017868b009e 0xbbc0068a150a52) (w 0x1fc01780fb0d16 0x2c6429f80aa80ff 0x16541e8840f0a52 0x13c17e82ef0c06)) (q (w 0x285401780fb0d16 0x27f2006c07f001a 0xc4c29086930292 0x180c2948b190a7e) (w 0x1a2c02782fd05de 0x34237802f01f6 0xa343ed86b900fe 0x1652006c68b0fb6))))))) (q (q (q (q (q (q (w 0x2062017c59904f6 0x3274452404f81aa 0x2b4c086407f9156 0x173401440ab90f6) (w 0x346006891e8053 0x326a07dc3b90b19 0x25c411282331526 0xaa400741438d16)) (q (w 0xdf431c895d074e 0x142c0a180170b6a 0x22ea005c9710016 0x50e422888d03d6) (w 0x20f433e824f00fd 0x225c2d9840f002e 0x1fe20788a506a6 0x2254451861b1139))) (q (q (w 0x186c207889682a7 0x227a0b8c5b30656 0x16cc1958171081e 0x20dc4e7889082e3) (w 0x16cc2df8c4102e2 0x76e35b88a482e3 0x186c43542098656 0x2854501421790d2)) (q (w 0x5c4104821702a6 0x8261a9889682a7 0x16d441e8b6b1149 0x2e7c41b421782a6) (w 0x16d410b82418c3a 0x21c210bc6b702a6 0x5c410b824512ee 0x2e9c44c41719882)))) (q (q (q (w 0x5c60b8889d10f2 0x8cc20786fd113d 0x54c0b885b5044a 0x32a42da8240842f) (w 0x1fc0a9840f042e 0x7a03fc67d02e2 0x187443c401f807e 0x564042403f90f6)) (q (w 0x18641ec80e10d92 0x187433e889d0656 0x9cc0bd83b281c3 0xcac03f8619003e) (w 0xbac64f81f501c2 0xcac04d893706d6 0x5c110401f861e 0x354345801f1932))) (q (q (w 0x314a00fc0e1021a 0x43417c82b101aa 0x8945e2803e82a7 0x35400f884b02a6) (w 0x3845b280e1021a 0x822070c1db003f 0x386070801f0d6e 0x313a086c3810039)) (q (w 0x24cc33e801f0d6e 0x7e070807f0c32 0x215203fc8f51079 0x41a070c82f0372) (w 0x6fa0a2c1450292 0x7445058251172e 0x29420a9c1c30606 0x29940c340cd819a))))) (q (q (q (q (w 0xd24290869482b3 0x10641ef845882e3 0x41a0dcc4dd0822 0x2b445e841d1860a) (w 0x6f40e286e107e6 0x162c406879f0fb2 0x76e2c483c10b12 0x21c38d8b9d0531)) (q (w 0x15bc2b3818b1736 0x9c402d880d0fb2 0x229428e86630cd6 0x62e0c781d080b7) (w 0x62c413804d0371 0x1b4c22786dd0096 0xee407384bd160a 0x1f640e181bd107a))) (q (q (w 0x22a4446880d0f3e 0x124c28e88730762 0x16240ed805b090e 0x12e452888d0b16) (w 0x16e2db81ef17ed 0x39e24585370acd 0xef20c5c5b108b1 0xe7c1d0418f858a)) (q (w 0x1d9c2bb83368373 0x746159867b0f46 0x1c4c09081ab0809 0x1dc02a81d10e02) (w 0xacc33d8bbb00f2 0x33c2c182d683a3 0x144c5dd867b03a2 0x1f920e8c2b30682)))) (q (q (q (w 0xb4c5ea81db85f6 0x2f043ee81d1096a 0x146c3fa83410566 0x20120e8c5130fe2) (w 0x146c3fa81d10d92 0x326c4eb41d193ae 0x1b2454986c70d16 0x826040812083eb)) (q (w 0x13c425881a50809 0x1f443cb88b2842f 0x9061248a2e8443 0x2eec15982170965) (w 0x6aa10bc3410d26 0x5ac51789470412 0x12d4067867b0242 0xd043498bbb0566))) (q (q (w 0x1c5464685131772 0x2de436b86e90e06 0x8c0e882b31696 0x1a4c0a58bbb088e) (w 0x172c1a082d70682 0x52e1598bbb001a 0x26c400380f70499 0x21f40b08083129a)) (q (w 0x142c08e84f10242 0x52a003c6d70e06 0xd0416b8693096a 0x1b2c42240f78566) (w 0x85c372414b85f6 0x62c1a741ab8a2e 0x940e881aa8317 0x95c1a08693088e)))))) (q (q (q (q (q (w 0xb4a0d5c0f71776 0x160c104c67b096a 0x3dc1a086931776 0x5b44f242498566) (w 0xc8451080bb0242 0x74436b870303ea 0xd04349844704ae 0x5b607b80251776)) (q (w 0x20c64680af000d 0x79c14581bd132a 0x5b4426830b0436 0x20e42c182ad0cf6) (w 0x297c37487150386 0x2a6c44484eb0316 0x940db81d10566 0x142c07b82570bd2))) (q (q (w 0x2eec1a08693088e 0x1e0fa868b0d96 0x161c28d89551035 0x1b2c3498bbb01ee) (w 0x2082003c0070682 0xacc00388a11782 0x1e54981f50682 0x9241668bd518f1)) (q (w 0x6ac43d8b27110e 0x3dc54982b30f9a 0x1b2c041c341000e 0x241c4ca8432815f) (w 0x403e80030f82 0x2040b582408003 0x265464680bb0242 0x1c5436b87030566)))) (q (q (q (w 0x111c0e880250dd2 0x2eec12b83410d26 0xd8c090400381ee 0x140d28323064e) (w 0x19ec00081ab0006 0x1c0c38a80af0b06 0x74415986d70dd2 0x111c07b8257004a)) (q (w 0x65dd83410d26 0xbd41ad8abf0295 0x14840a082e5064a 0xacc34980830002) (w 0x2222000c0070682 0x2a4c45085210d96 0xc24104407d83ea 0xacc1af81c30b06))) (q (q (w 0x1f436b871f01fa 0x95c0e880070002 0x2eec1a08693088e 0x19ea003c0f7004a) (w 0xacc2c182170006 0x74437281f50fa2 0x111c07b8257004a 0x6945dd83410d26)) (q (w 0x1a4c03e8007145e 0x600080f70682 0x251c0d284f10005 0xd0434980f7145e) (w 0xd14365888c800f 0x103c5498001114a 0x436588a480fb 0xa7a040c40f1526))))) (q (q (q (q (w 0x1c0018005034a 0x1b5c2c187030cf6 0x2eec3498257088e 0xd04159888d120e) (w 0x407b802503a2 0x6040807d081e 0x22044468a2d1155 0x19f436388a5024e)) (q (w 0x2a0414c40038d92 0x1f607c8bee800f 0x1fb2040cabd1009 0x115c53340838252) (w 0x4cc098826d001e 0xcc411e8a35176e 0x2ee006868e815f 0x202207bc0d5020d))) (q (q (w 0x13bc40040f98cfa 0xbc207cc0f90d8e 0x3e404041078a72 0xf342db8b5e8103) (w 0x1fe40f785ab126a 0x1f8404f80a50c46 0x2032093c6190102 0x200458881270d76)) (q (w 0x1fb2094c1db0d96 0x134c26e83cd13ee 0x29429a80f1158e 0xbec3f28aaf0283) (w 0x4a43fa83050fba 0x49e0938b108253 0x4a404f80a101ed 0x1f740a0856c813f)))) (q (q (q (w 0x28605080a5013e 0x3de05086bb0fe9 0x1fd436581271001 0x28607b880d0142) (w 0x201a07bc08f00e9 0x1f72093c2ad062e 0x2043f08127013e 0x19a43118560813f)) (q (w 0x28c052809f1002 0x27c47d87f8813f 0x20e04180810fc2 0x2842c883890bc1) (w 0x27e58886190106 0x5060418c030d5d 0xd6c54e83710fd1 0x2843f281290282))) (q (q (w 0x2043f081ed039e 0xac416f41418106 0x4a40c5c35b02db 0x20c0e780a10fca) (w 0x20c0e7816c8357 0x5b609480a10fca 0x2bc3f884ab09ed 0x5b43508333023a)) (q (w 0x18642ef841b0356 0x203405687e906a2 0x2843f28083039e 0x27c3fc81410252) (w 0x17ac2fc87fd1012 0x2c4433586190bd2 0x56204fc0a3014a 0x23c1b7819514e6)))))))) (q (q (q (q (q (q (q (w 0x2f3c03a854517d2 0x20c0f481ed039a 0xab40ea8ae30c72 0x23e04087e10b62) (w 0x2b4051c6b91019 0x4a404780a58fd2 0x20c0e780a10fca 0x7fa047c09f1002)) (q (w 0x186405088bf0c2a 0x73c04787df11ae 0x1e403d80550106 0x62c02b805900ee) (w 0x20c0e780a10fca 0x2843f280a50252 0x20040948083039e 0x2b42b0408f813e))) (q (q (w 0x2843f281290fd2 0x2002052c083039e 0x140a051c09f0146 0x1fc42a283a70266) (w 0x20c0f481ed1672 0x142c04087e10b62 0xea43f840af92fe 0x25429a841b09da)) (q (w 0x19040e486a311d2 0x344bf80af0c32 0x7b404f8801014a 0x28c4ce87f903d2) (w 0x1ec02a808f017e 0x15c02c807700f2 0x20c04087e1039e 0x343608808801b)))) (q (q (q (w 0x1f940c5809f1002 0x20c0e781290142 0x3407c8804801b 0x12dc4868a72801b) (w 0x43202ac90f0aa6 0x135c02a805784c6 0x1684324800f0306 0x8e41be88eb15c6)) (q (w 0x1562da80190cfa 0x15e364867d00ad 0x87c0db89d70855 0x29cc28181e90a16) (w 0x8cc1f28319096e 0x15c2a9867d044a 0xf9c1be800f0472 0x6402886c700aa))) (q (q (w 0x2c4eb40598b6a 0x19f411981770466 0x314214815a8017 0x7a461485090a06) (w 0x16400586190b46 0x15c11285530d92 0xf941f3800f0d8e 0x1adc001837d00aa)) (q (w 0x16d400c82390cfa 0x1a4c27d84ba8017 0x83c149833b0702 0x1a8c13186190b46) (w 0x133408c853501ea 0xf9c00780ef032e 0x137c36383610036 0x16d400c800b0d92))))) (q (q (q (q (w 0x19f435b800306fa 0x109c03a400b8632 0x8fc11b812d0246 0xdc01c893a8033) (w 0xde36387cc8037 0x165c36486670f81 0x15601b801b0f8a 0x1f5428d8085006d)) (q (w 0x1f0402a84db0f72 0xd8201bc6bd0d92 0x1562db83df09ba 0xce01980391645) (w 0xdc3e88303040d 0x15401987b88073 0xe43d6801b0f8a 0x1ec417f803480af))) (q (q (w 0x1f1401987b90ca2 0x1ea401c87ad0036 0x6e01b87d100ae 0xc8c194813f02d1) (w 0x6c01684168067 0xde14080fe806b 0x2884194824b0b9d 0x2e405a87150cf6)) (q (w 0x160423786fb010e 0x27941af8ab7175e 0x3400d82b91176 0x15e1c781fa8073) (w 0x12a02cc5b70215 0x225a025c8970ae6 0x6c230407798fe 0x343704079801a)))) (q (q (q (w 0x20600688d080f7 0x182041c00d0dc9 0x343744061801a 0x23e00686d6810b) (w 0x21e00d800d010d 0x27e00d800d0dcd 0x28600d800d0db1 0x28e006801b0dd9)) (q (w 0x29600d800d0de1 0x2be00d800d1161 0x2205ac01b0d9d 0x6c36940098036) (w 0x6c00686fa8173 0x31600d8a90817f 0x2cea07ac01b0fc5 0x2d4a07cc01b001a))) (q (q (w 0x2c2207fc01b001a 0x2c1a085c00d0036 0x68a086c01b001a 0x1b52091c00d0036) (w 0x3456f41298036 0x50600d8ad0827f 0x1d8a0acc01b162d 0x343f7415b8036)) (q (w 0x3400d8a0482d3 0x6c006846882db 0x6c00688ca82ef 0x62e00d8b968307) (w 0x656006801b15e5 0x68e006801b06a9 0x233a0d5c00d037d 0x3423b41b7801a)))))) (q (q (q (q (q (w 0xc60068030837f 0x73600d800d170d 0x2720e8c01b057d 0x11e204ec01b001a) (w 0x340a841db801a 0x6c0ae41518036 0x34394415d801a 0x6c13241e78036)) (q (w 0x3413041e9801a 0x6c006879483f7 0x536006814c83ff 0x7de00d800d03ed) (w 0x54e006801b02a5 0x336006801b0199 0x882103c00d1555 0x6c15d400d801a))) (q (q (w 0x82605a807a8037 0x2a7c41c82f71099 0x24e049889a841f 0x212210bc5f10061) (w 0x1bda10dc89b05f6 0x87e04c830b042a 0x199200fc01f0125 0x2e6c35140939502)) (q (w 0x1c3c05742218c46 0x90639b807a8473 0x308211cc2390841 0x1c2c0ef424986ae) (w 0xf8465141df814a 0x1b1c43d424b875a 0x19f443f868f0bf2 0x98636f80a484af)))) (q (q (q (w 0x19f412b86c904c5 0x99631480ae84af 0x462133cb9f105d 0x31f208cc17502f6) (w 0xc0c4da4175862e 0xfa424085de82f7 0x33c06b820884db 0x9c637a80ae8413)) (q (w 0x27120d9c2890365 0x9ce44582630a96 0x32e49480a30195 0x95a13dc8f51075) (w 0x3b42b9828191de 0x9141404285912a 0xa140058245802e 0xa1213dc27b0562))) (q (q (w 0x9ec41242818562 0xa04427427b909e 0x1adc5b682328503 0x66c43842858402) (w 0x9cc18d820100a6 0xbdc45186b710e2 0xa14112884f04f6 0xac412240538d8e)) (q (w 0xa04029883b0016 0x2c00b4053909e 0x5e13988a28017 0x1adc014800b01d9) (w 0x2bb4412400b8d92 0x2c12b84ab09f6 0x1adc36281548053 0x6820aac02900a6))))) (q (q (q (q (w 0x21c40aa801709ca 0xa418a86b70016 0xb4057400b80a6 0xa60968332802f) (w 0x222c2cb80ed026d 0x2c35b84db0d92 0x219a005c67d0d8e 0x14e28984ab1366)) (q (w 0x95c11281f50465 0x89a029c59b00a6 0x1b1c34580530d6e 0x2cc09e811e80a7) (w 0x89413b80aa8167 0x1b1c0298b270466 0x2439d40538d92 0x3b606a881e8157))) (q (q (w 0x13ca01dc51f0075 0x1c6a08fc41d0a22 0xac459e4137810e 0x7ec25c81e8827b) (w 0x82a0aac1c30a3a 0x1ea010c021004a 0xb6415a80b5068e 0xc1406a89c70192)) (q (w 0xb0c13f867a8337 0x35418284bd097e 0x2cbc0d380b48343 0x268403d81a105a6) (w 0x12f42928523060a 0x1e0c25f83b901aa 0x2d612b887d01aa 0x1e0c05a83b90335)))) (q (q (q (w 0x12fc25e85250a46 0x2d612b887d01aa 0x77a005c0530015 0xbe2b9893b005e) (w 0x79a01ac2870069 0x19ca029c28715fa 0x6c33d419b8c72 0x6da00dc3b90b0a)) (q (w 0x21d209dc6650276 0x69411441a18da2 0x1bac39b83b50bae 0x15d4310844300f6) (w 0x17e44bc8b5d123e 0x6de0008854834f 0xbec42182f517ae 0x95c43e83051032))) (q (q (w 0x7d61b681f883d3 0x7fa0fcc6cb10f5 0x18ac42182b10b02 0x2a4c42a86a506d6) (w 0x21ec43f835b0abe 0x1aec36188810d96 0x896361887e83f7 0x107a0fdc1fb03d2)) (q (w 0x15fc21c84670482 0x198a113c5d30baa 0x29a4049808102b6 0x24e3c186a30d4a) (w 0x13c05a84030281 0x20bc01b8bd31032 0x96c421809b0662 0x19743c1807b0146))))))) (q (q (q (q (q (q (w 0xde19d825710fa 0x2d604d84a9105d 0x21c38d84a91669 0x10fc05a884304b6) (w 0x18a43158877006e 0x1a4434780930c46 0x3da01bc25710fa 0x6400784250776)) (q (w 0xda00cc23d046e 0x7ec54988550bf2 0x24e1a48918806f 0x220404989a1006d) (w 0xde0fc82250d76 0x89a049c0190bbd 0x3041da40b584ea 0x1744332814f0112))) (q (q (w 0x11945b585eb1322 0x306596887a8113 0x1ec064818b1819 0x21e207bcb4b0386) (w 0x17e40d040d181a2 0x2d613e80b4829f 0x60e43c81830d45 0x53a0d0c35b05e5)) (q (w 0xd945d4414f806e 0x53c35c887a83f3 0x8961d2806483f7 0x11449d8a01105d) (w 0x2f6440c810507de 0xd6c0b7856d092e 0x2f6c3a086a71086 0x574040853f14b2)))) (q (q (q (w 0x297c0538b551696 0x1e0c0a781fb1102 0x6dc01b81e910ea 0x416360887a808b) (w 0xfe40a8813f1811 0x70c0e281bd019a 0x15cc24988f31792 0x7dc25f40cd877e)) (q (w 0xf3c0d182090a3a 0xefc1fc83f50882 0x23cc0de81c512ee 0x26240fb413f8ae6) (w 0x4fc023830515da 0x15cc47981c3077e 0x114360887e827f 0xef45d18662829f))) (q (q (w 0xc1408085630aca 0x137406f8819009e 0x21941e684cb09a6 0x21f43c180cd127e) (w 0x188c01b887504ae 0x272c440887b0a6a 0x11443f86b31102 0xe3a022c14f10f6)) (q (w 0x53e1ad81f514d6 0xcc4096823d0fe5 0x15a096ca350666 0x262c0e785ab1472) (w 0x15e17d84d301be 0x15c1f383e50259 0x21f415882fb029e 0xd44022887704ae))))) (q (q (q (q (w 0x26e42b1818e80af 0x13c06f810102f6 0x20bc40c830303e2 0x15c421809b17b2) (w 0x21d429a825710fa 0x4060228877006e 0x7bc1c782151445 0x6544fc8864831f)) (q (w 0x1fec5d783cd07be 0x15c29f885506be 0x14d401b88751102 0xac402288770b96) (w 0x21540c780f2832b 0x22040ca81011086 0x11443b80370d66 0x195c24681cc81e7))) (q (q (w 0x7042c6825f045a 0x2ab2080c5750386 0x21544328af503ee 0x404417809b0ca2) (w 0xdc43a87830aea 0x21920cac04510ee 0x1b4479804f00aa 0x19ec0578159037a)) (q (w 0x20bc42182b1175e 0x1e0c2ba8101032a 0x11443b803710ea 0x14fc07988790203) (w 0x1acc43a88810a7a 0x78401940f3806e 0x21ec01f80668067 0xc2c0f788791816)))) (q (q (q (w 0x21dc01b8875031e 0x2fc42694195808a 0x20640f780f11586 0xc0c1828843105e) (w 0x21dc12b887d05f6 0x14d407981b7808a 0x1440878ac681e7 0x219435381950342)) (q (w 0x11443b865103de 0x7c403e85de821f 0x21e451a80190d2e 0x2f0c1a8887b135e) (w 0x21545ec876506d6 0x3cc440810f0b9a 0x11443b82570d66 0x2a9c0aa407d806e))) (q (q (w 0x5ec33c82b7077a 0x2f6403e865d009e 0x43c41785cd10aa 0x1a2c01b88750f06) (w 0x21f4359888101e6 0x18bc080404f84ae 0x15c43c86a304b6 0x13c42189e510aa)) (q (w 0x3cc12b887d036e 0x15b2027c6b31102 0x322a02bc0c5040e 0xf942d585450426) (w 0x220407986a280fb 0x291449841018d66 0x32e44328b930422 0x15745f48059036a)))))) (q (q (q (q (q (w 0x197401b887504ae 0x4b2087c04510ee 0x43c04b817900fa 0x21541a8814f146a) (w 0x210c15882fb13ca 0x40430c803f031e 0x2204079825710fa 0x11443b804f0d66)) (q (w 0xd44532403f8cba 0x1acc440865d01c2 0x177a03ec03f009e 0x1574241847b0d2e) (w 0x20bc5b5887900fa 0x13c3598037007e 0x2643eb403f820a 0xdc02786b3007e))) (q (q (w 0x4ec30f81a6807f 0x21e40688b9f0cae 0x21ec2fc81710c2a 0x21d43c188550d72) (w 0x9ac01b803f10fe 0x21dc075865306f2 0xfc43f8001008a 0x2e7c07b8636809f)) (q (w 0x26c5ec882f1032 0x1d640578a591086 0x297c42a80850102 0x9f40008b4b16aa) (w 0x21d43c186a70d46 0xdc01f887f10fa 0x1f6022887704ae 0x13c440855d08ba)))) (q (q (q (w 0x4b2068c535006e 0x16c40ea8545179e 0x18a40c1887b055a 0x1a8c03e807b0c32) (w 0x1e0c5aa8b4b14be 0x14d4022887710ea 0x3440c28161012e 0x21fc01b800110aa)) (q (w 0x156c44040e1807e 0x386068882f01c2 0x73c19d8aef0259 0xa6c1b482050ed6) (w 0x1864314871b0e56 0x297c351807d010a 0x2d54353826f1696 0x70c43c804f1102))) (q (q (w 0x442a80e1173e 0x21dc43a887d0f06 0xfc43f81e9008a 0x25c29a8257006e) (w 0x13e068818502c2 0x5a03cc0790d45 0xdc43a8881177a 0x1f61b88a3a802f)) (q (w 0x314040851f0acd 0x21d452f8783002e 0x21fc440802d1342 0x12200bc037007e) (w 0x1b7c38581e301ee 0x26c0418661105e 0x210c47f856d1262 0xb400b8a5917b6))))) (q (q (q (q (w 0x442a87830d46 0x268443a8a5f1102 0x21f40f4804510ee 0xfc43f8257006e) (w 0x20bc07b8818802f 0x2eb4421809b17b2 0x21543c18081015e 0x26845de8a5f0002)) (q (w 0xfc43f825710fa 0x5c43a88810a7e 0x2d8c0228877006e 0xfc43f803710ea) (w 0xdc5aa8874802f 0x210a024c03f10fe 0x2bc00c8bf90302 0x177c2f08081047e))) (q (q (w 0x2bf42f482590676 0x1e0c143868f0d26 0x18e443a8a5f1102 0x215403e801710f6) (w 0x21fc01b81e90002 0x11443b804f007e 0xfc01b82630092 0x1e429e80ae802f)) (q (w 0x210c04d82668093 0x21540248a59009f 0xec08980810002 0x5c52f878310f2) (w 0xfc43f804510ee 0x13a01dc03710ea 0x442a803b0302 0x21e40f4804510ee)))) (q (q (q (w 0xee01f887f002e 0xec44086b90181 0xfc43f801710f2 0x2200bc03710ea) (w 0xf6c0074009856e 0xe400280be806f 0x76a002c9230572 0x2e740bd82d10292)) (q (w 0xc45440398386 0xee119885e8007 0xfe0d98c070669 0x21b2022c2710451) (w 0x24c2f040118022 0x13e12685cc8093 0x170203cc00b0b91 0x2c449407d8016))) (q (q (w 0x21600588228107 0x21ba049c00b09d1 0x2c45340bf8016 0x316005867e8183) (w 0x2132068c00b1141 0x2c18f40e18016 0x3ce005889a81d7 0x222207bc00b0f2d)) (q (w 0x2c41c41018016 0x43e0058c5e820b 0xa2a089c00b1889 0x2c1eb412d8016) (w 0x30e00580c28277 0x12a0a7c00b161d 0x2c543404b8016 0x36005800c82ab))))))))) (q (q (q (q (q (q (q (q (w 0x83a0b8c00b03e1 0x2c10d41798016 0xc49f80828017 0x1a5c61c418381a2) (w 0x6562848016830b 0x4120d0c501002d 0x316400141a7886a 0x7864f080be836f)) (q (w 0x3da0f1c49f0075 0x8fc00c41e992a6 0x10622580408033 0x7320f7c3731421) (w 0x16dc10641cd804e 0x7ee039824883e3 0x320208fc4ab023d 0xbec0c042058642))) (q (q (w 0x8601081aa8303 0x5a0d5c429002d 0x153c00b42078862 0x83621780168413) (w 0x5a107c553002d 0x4c400b42118a5e 0x4ae09580168263 0x5a092c125002d)) (q (w 0x14c400b421389fa 0x89e27c80168437 0x5a099c133002d 0x141c00b42298a06) (w 0x8ce275855c802f 0x92a024c08d0091 0x1c14e423f87ca 0x2e40ec80a0800f)))) (q (q (q (w 0x2861e987310e6a 0x2e607985eb01a1 0x2e2069c51d01a5 0x21205cc12d0d82) (w 0x824007412d95a6 0x4c419941d9841e 0x10ec1d187688413 0x2bc387857511ca)) (q (w 0x91620d81a08483 0x2b1c26683fd0449 0x11613a8044844b 0x2a82124c1d90451) (w 0xbe4042424b875a 0x9660a789c284af 0x155a0d3c303034d 0x28449f42639396))) (q (q (w 0x103c0db8afd04cf 0x46c06384bd095a 0x320c17a818902ce 0x104451581b682cf) (w 0x9be26183b1081e 0x1cd41dc83d31279 0x274030858d0cbe 0x124413780d7059a)) (q (w 0x59c2b7848708c6 0x1ddc2328b0504c6 0x13740bc804d07d6 0x14aa030c5731906) (w 0x211c35d81b70d86 0x320c365817900aa 0x19742a1409d81c2 0x126c1a683e282cf))))) (q (q (q (q (w 0x98e2de82ad0132 0x213c1988001107d 0xa5424d81f1051e 0xab42de8223035e) (w 0x59e0b38127009a 0xa441f1864103e1 0x9be09385bd055a 0x264c5c081b102cd)) (q (w 0x1341568223035e 0x9bc17a85bd024e 0x59e0bc80e11906 0x5c4b989590821) (w 0x46e26e811b148e 0x155449f821b079a 0x13417a884700d6 0x5e40b3823b036e))) (q (q (w 0x384641809d108a 0x320c0bc8055081e 0x36c19741af81c2 0x13417a84dd01b7) (w 0x6bc0708c8302f2 0x121c4a584ca835f 0x12fa0d8cc8309ba 0x6f40ed82238282)) (q (w 0x16345e4851d059a 0x8ec2b9877700c2 0x211c04e884502ce 0x384641817900aa) (w 0xf340d8841080c3 0x15cc03083b10b2a 0x15426e88470c46 0x5e402681af0312)))) (q (q (q (w 0x274422840f036e 0x3840b3823b1906 0x11ac29f80a080c3 0x19ec4e584ad095e) (w 0x61a04ec6230b2a 0x65c09c8119041e 0x246442740a181de 0x2c0ea8bce8233)) (q (w 0x213c0008995107e 0x4e61c8833b0d82 0x4e411d869b0231 0x178a09cc0e10676) (w 0x5c098832d0786 0x143c2f48bcf0356 0x1a4c348883f0a16 0xcec4ca800b0002))) (q (q (w 0x3840a58167909e 0x33442241af8d82 0x78407087770d86 0x8ec08c884700c2) (w 0xcec0708139035e 0x1b0c19d81188273 0xfdc0dc83d4835f 0x1b6c399804707f2)) (q (w 0x295c57880a3014a 0x20fc35981b7177a 0x124c08c8351142e 0x1f42c881af108a) (w 0xc140bc82010cba 0xcec03081e101c2 0x1b6c09f41af8272 0x29c52b82af0146)))))) (q (q (q (q (q (w 0x1840f088470eee 0xd4441f855701c2 0x212c2d8814b02ce 0x3840bc8139035e) (w 0x2fa42d885a08273 0x9ac046836f108e 0x186441f85e902ba 0x1a3c52f80bb01f2)) (q (w 0x1a940008b551696 0x1b044278923050e 0xc143bb839906b6 0x5e415686cb108a) (w 0x3e607082f50272 0x5741e1895b108d 0x1a3c52f80bb0bd2 0x121c360884f1696))) (q (q (w 0x12242b4856f0a7e 0x142c07c8189032e 0xab436588450eee 0x1840f08c8302f2) (w 0x7f4423413f81c2 0x14d429f81a102ba 0x6ac0d0414b8eee 0x8f403a81d902bb)) (q (w 0x279c0058331046e 0x121c33985b1108e 0x644244814b0ada 0x1ddc5a580810e0e) (w 0x20fc1828a5f16aa 0x4fc360884f0002 0x5e415686cb108a 0x38403081e10272)))) (q (q (q (w 0x5cc05a836882cf 0x1a94351800b0a8e 0x1bcc00086190786 0x1ddc5a58a5f00f6) (w 0x1b04427850f16aa 0x2d7205ac6cb108a 0x1e44348800b0592 0x52c4d641af8bd2)) (q (w 0x1c1c0c8848902ce 0x2d543bb8b4b0102 0x213c0d7830514be 0x1b2c422813f0d82) (w 0x38403081e102f2 0x14e42878034827f 0xf0c05a80ba806b 0xd40cb8199027e))) (q (q (w 0x1b2c42286c1109e 0xd607083051906 0x213c01a83c901f1 0x214201ac6cb0d82) (w 0x1a01ac0350d72 0x19a46478a81026e 0x2d629f853d0d42 0x17f42fd862b00ad)) (q (w 0xe6414b866b0cd2 0x24c40c4814702ca 0x2ee24980b5138a 0x1a94023862b04c1) (w 0x1a9c29f83bf07f2 0xc140bc82011286 0x2114249840f036e 0x1840f080350476))))) (q (q (q (q (w 0xd6c05d40f981c2 0xbd442280f90177 0xc143bb81790402 0x6dc09c806103c2) (w 0x38401a823b081e 0x2041a4869081f3 0x17e4003866b091e 0x248c0518717015e)) (q (w 0x5e410086a50c56 0x7844278b4b0eee 0x8ec20781b700c2 0x28d2003c0e1006a) (w 0x133403283e703ea 0x13640ab883f0996 0x2c00381611776 0x6dc09c8c831562))) (q (q (w 0x17e4207806b01f2 0x38401a823b109e 0x103c0db86a70a6a 0x62a003c0f90d86) (w 0x5ac0b78675017a 0xd240b4858b00f6 0xb416582c90582 0x1ddc335848f0232)) (q (w 0x1992035c84f0bf2 0x17e45a5806b0d42 0xe643618297109e 0x3e40ce800706b6) (w 0xd411d840f036e 0x38464182f50272 0x177a003c06103c2 0x3bc1f64035841a)))) (q (q (q (w 0x364103801680c3 0x5e09582bd02be 0x44a035c2fb000d 0x86c00b40bd80aa) (w 0x132411440d98332 0xfb408d842301f3 0x664026801709ba 0x27cc02a8082802f)) (q (w 0x46615881138956 0x18c08c821b002d 0x1ac05e82f50f02 0xed200bc179000e) (w 0x162c21b81bd0156 0x15404182211792 0x18e07b84af095a 0x53c4e184150bd2))) (q (q (w 0x5e408080170016 0x6dc03580d1000e 0x5c36180bc802f 0x5e207817900d6) (w 0xea055c41315f5 0x4ec05541198002 0x1ac00b80bf0bd2 0x4de09d85888157)) (q (w 0x1ac2f480ab0cea 0x15240e94017802e 0x1c64182568157 0xd8401e84cc8273) (w 0x4e43658016807b 0x1b044ef80c0827f 0x4fc0808139002e 0x2a00bc00705f6))))))) (q (q (q (q (q (q (w 0x634226413f935e 0x52e0d58074828f 0x25e0f8809704c5 0xd20abc0550271) (w 0x18a407a40358c92 0x3f45d68a590d46 0x3d20afc10101a2 0x57c29f853d175a)) (q (w 0x297c08080d101fa 0x1a8a07ac1010182 0x57e5d68a5904ca 0x4020b0c62b04c9) (w 0x2020b2c0d102be 0x15ac28f81651342 0x124c06080f714be 0x59606880bf0202))) (q (q (w 0x1243008bbb0075 0x148428f82290102 0xb8a0b3c0f70a16 0x275c01d804903ea) (w 0x177c10681ab02ce 0x34430c801f02c2 0x59e29f85390a6a 0x7d40078bcf0051)) (q (w 0x177c10682070356 0x61a014c069011a 0x297c040408d8262 0x3dc33185ff0c02) (w 0x59c06880bf0926 0x1c09c80f502ca 0x1ac06081b70202 0x2eb40574167802e)))) (q (q (q (w 0x59429f853d02ce 0x1c09c810101ea 0x3d60db806b01a2 0x1a920b2c9a10181) (w 0x2045d686a302b6 0x123c0b286910692 0x3042fc80bf01ee 0x34400385f90cc6)) (q (w 0x5960db806b0182 0x46426c8069028d 0x188c04184d90156 0x6dc07a8165003e) (w 0x30406880170272 0xea055c40f00d6 0x2b6400340f595b2 0x1c8a0a3c06b0106))) (q (q (w 0x147428c834b011e 0x271405a86a4811f 0x188c0bc82010a16 0x8340fa40b58926) (w 0x14e40c481a10732 0xa5c4e2856f0a6a 0x59624986231766 0x8a4106865b0091)) (q (w 0x59428681d90342 0x2d424c80f30cde 0x4040a3803b06a2 0x5c17a80830d86) (w 0x2ac03580bf01a2 0x3a024c40f036e 0x1a432481f50412 0x52a014c3510052))))) (q (q (q (q (w 0x4940be81a1045e 0x3c0cb824902fe 0x6ac0cc807480d3 0x6146168c850732) (w 0xd403482a10c96 0x116c02083c680d3 0x129c03483570356 0x1062af8029006a)) (q (w 0x1a6005801f00cd 0x6dc03580d1017e 0x5e417a8041081e 0x12405580170272) (w 0x4ec59284d28083 0x89c118800f01d2 0x18642ef85e1040e 0x8d401a84930272))) (q (q (w 0x86c03a8017054e 0x540bc821106ae 0x191205ac06b017e 0x8dc1bf81f50426) (w 0xec05a88ba81d3 0x86c03a803501d2 0x1c05f80150422 0x104034806b002e)) (q (w 0x12405580bf002a 0x103c0db806b01a2 0xd43618100806b 0x5e201ac06b0156) (w 0x27cc041404182ae 0xac410884ab0082 0x1060358035000e 0x12626e804d01b5)))) (q (q (q (w 0x42426783cd0305 0x2ae1c481ba80d3 0x2ac5e189e50075 0x134024838d072e) (w 0xd400382f500e2 0x1acc0db813902f2 0xf344e8407180d6 0x112c0d584110016)) (q (w 0x14e426e81a112b2 0x34404180710a6a 0xd43618101009a 0x6dc03581790272) (w 0x1a020c0410d66 0x102038c06b04b2 0x4e401a817900aa 0x1d404c80e88083))) (q (q (w 0xe6c07440998436 0x2641cd800e816b 0x1a7c035813f02aa 0x34426e80a1002e) (w 0xa9c02a80ab00d6 0xbd409c8035009a 0x5e4020821b00ea 0x26429a82248133)) (q (w 0x137405581fb038e 0x86c03a82a700aa 0x1c15882f50226 0x4e400b8035009a) (w 0x6dc020806b02f2 0x12ac0314099881e 0x2e40a7807101a2 0x4e401a806b0016)))))) (q (q (q (q (q (w 0x18e35981b702f2 0x179408b820700c9 0xa9c055823500d2 0x15402680750092) (w 0x291c07c404989ba 0x6640ba832f0236 0x67c26e804d0092 0x1acc03180550106)) (q (w 0x1b0c02083570132 0x1c158801705ea 0x4e40bc803500d6 0x4e405e81788083) (w 0x1ac020869f006a 0x1060cb8060806b 0x1ac01a840f0005 0x2e041988118806b))) (q (q (w 0x79414786c10182 0x49c1f183010712 0x5c09c80970b7a 0x5e401a82ad00d6) (w 0x15ec05c81368093 0x124035800b0106 0x1b0400080c08017 0x601a806b0076)) (q (w 0x2ad408880731325 0x72433985a1007a 0x4cc199403d8b62 0xf423a81f30466) (w 0x19cc2a28393071a 0x16c415681970392 0x7b4048403d8d96 0x7cc00783991702)))) (q (q (q (w 0x1862d882ad03ea 0x7d403089f10129 0xf42d8854504d2 0xd4024800b0002) (w 0xbd40bc8139002e 0xdbc0ec808c80c3 0x7243218a3f01de 0x1b04060803d00c2)) (q (w 0x2c36581010002 0x4e40bc82f50172 0x12401a806b002e 0x75455a819a8003) (w 0xab42d886cb15c6 0x2bc5a580808017 0x2d5452f81f914b2 0x3dc0038101014e))) (q (q (w 0x20c36080c1036e 0xd402480010016 0x1b2c0358179002e 0x601a86b9006a) (w 0x28a003c20d0341 0x76c52b8af1177a 0x2e15982d3067e 0x5e03e83890439)) (q (w 0x23b201aca711149 0xad4004403d808a 0x2104009884a8013 0x2e6c0b9803c8027) (w 0xf64d78ab10c3a 0xd6401e897710d5 0x1162c581c5037a 0x4447982c711f9))))) (q (q (q (q (w 0x22642ba80450cf6 0x2a2424785268093 0x1861df89b307f2 0xf2031c4ab1549) (w 0x14542364065845a 0x195c03d40698956 0x1c6034806300d7 0x2212039c14100f5)) (q (w 0xed421b407b80ca 0x9457c408d9322 0x762011c0270046 0xacc0f340258406) (w 0x1a9404e82dd04f2 0x24e42b9853f0a7a 0x8440ae4027819a 0x37c07e81708123))) (q (q (w 0x1aa04acab7000a 0xa1c065406b932e 0x2cc0c940978ace 0xb1c60c4099897a) (w 0x19ec15b81cd097e 0x195c2ba822d0282 0x12ac04c406b80d6 0xae28c802a8133)) (q (w 0x19ec050c159015d 0x2ce2b980a7045a 0x244114821b00e9 0x240e280fa817b) (w 0x8b405980a5021a 0x8e2004c573026a 0x13cc0168b0d073a 0xa1c0bb802b0976)))) (q (q (q (w 0x1434015c5390956 0x2bc072813c8183 0x58c2b440cb8df2 0x267c4f540db8a76) (w 0xd7c0ff40e5992e 0x912074caf10b02 0x3e64d784370a6a 0x4a40a6801b04bd)) (q (w 0x19ec05780a3014a 0xb4c12a834a8037 0x3ee34580cf04be 0x4260a680cf0315) (w 0x12fa088c3bf11fa 0x4bc40941098212 0x50c42b4113903a 0x2b4c45b8aec8233))) (q (q (w 0x5440b411b8956 0x46e08d88211036 0x238426181511721 0x221c40d8867116e) (w 0x49e34b8028824b 0x1e0403a82370169 0x2f205ac21b0422 0xd44037812b004a)) (q (w 0x132c38681a0804b 0x943c0866f03b2 0x5a012c351024e 0x2f0c0e584e1072a) (w 0x1f41a88a3514c2 0x7d4055839a802f 0xa400b83870716 0x1c3463d40178d2e)))))))) (q (q (q (q (q (q (w 0x214a037c1a10452 0x81403b885d019a 0x24c037853504ba 0x14d404a407783d2) (w 0x1f64f288bb06be 0x35447e8af503ed 0x295c03e88131082 0x403b80b7024a)) (q (w 0x46c028801703d2 0x81425240778d86 0x1c3425b8194812b 0x215a055c4cb099a) (w 0x2f6443884501d2 0x254055c5350155 0x142c02880170126 0x256361811b00ee))) (q (q (w 0x2bc41168af50219 0xa1c57e807d1096 0x91c04a80b7017a 0x142c10d821100ea) (w 0x285c0f4800100ee 0x1b0c028811b002e 0x21ac0768b90802f 0x14407c825280a3)) (q (w 0x27140a8881e80a3 0x15c40fb4077935e 0x4403b88210092 0x8a425b81708023) (w 0x170c02880110a6a 0x44022404983d2 0x92c0ca40458cea 0x14d40b884cb096e)))) (q (q (q (w 0x142c108801d008a 0x7a42e180930092 0x14d400840498d86 0x112008c06f00a2) (w 0x44285801d0156 0x170c04983210092 0x1b0c08d801703d2 0x1f41e683c48023)) (q (w 0x22ec1d7401d8996 0x4c00e832b13fe 0x4420385350a7e 0x5c2e180930002) (w 0x4544e340118d86 0x206c47082b10027 0x58200bc001108a 0xac04c86a30dfe))) (q (q (w 0x5c2868539050e 0x4c4007401d8956 0x764003c0070452 0xae05a86970cde) (w 0x1b0c1908351003a 0x18644c240458b96 0x5a024cc810d46 0x14e402440178956)) (q (w 0x1240084051802e 0x81c0ca4049808a 0x2c7c02c84b714e6 0x188c013405989a2) (w 0x8aa037c85d10b2 0x48c194833d045a 0x22ec42340778d42 0x21c38a8077004e))))) (q (q (q (q (w 0x1bc29e853f15e2 0x40f48a17017a 0x60405940778d86 0x40f4884b1122) (w 0x4842858b04810f 0x2bd408e87030452 0x21c5788077013e 0x14fc29e805900de)) (q (w 0x2f42e580490a6a 0x11450b801100a2 0x116361800103d2 0x26bc016811f012d) (w 0x7400b85390a1a 0x138c32b807a802f 0x742024c887110a 0x271c2b88255011e))) (q (q (w 0x207c15880dd1782 0x434589af1092 0x18bc085405183d2 0x271c2b886a304aa) (w 0x37406a8bc101c6 0x212c44c88210562 0x1460f4800100a2 0x10dc40f80ed0205)) (q (w 0x65420d83830086 0xf7c0b880df096e 0x223a021c0010b6e 0x195c0324077804e) (w 0xcac03b80658bd6 0xfac00b81e90086 0x12402885350022 0x1b0c00080450642)))) (q (q (q (w 0x60403680a0802f 0x15d415880d50cf6 0x442588991042 0x14fc29e801700f7) (w 0x7a4190804900a2 0x5e02286c30002 0x22ec03b8089108d 0x14e41958a1500de)) (q (w 0x14e403d8043080e 0x46429a853f0a7a 0x7a40228017080e 0xca008c0110d86) (w 0x2b455b82b906be 0x4a401c401795b2 0x172c190801c8067 0x23d4418401d8d86))) (q (q (w 0x20b201cc8451036 0x142c4e2881711ea 0x9601c8093004a 0x2ca41418343007d) (w 0x70c170881c807f 0xd6c01f8b1d1066 0x1a8c35389cb0c32 0xd4401280eb0a5a)) (q (w 0x763618011003a 0x2be433b8a0b0399 0x15c40bd806d0192 0x204c41480d50386) (w 0x4401c801d151e 0x76008837b0d86 0xac405981271065 0x14fc29c8a8f1222)))))) (q (q (w 0x7436180110072 0x44a012cbad11ea 0x20440e181270382 0xe429c8a8f004a) (w 0x7600e86c30022 0x19dc012c1511739 0x3540bd8039877a 0x244400e88131052)) (q (w 0x441bd8011151e 0x20d447a881e803b 0x741908a8f00ca 0x32bc424403f8022) (w 0xfe008801d007e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491001),(1,17046683768),(2,314470319957642904091991719960),(3,8670969634719595348058),(4,314467903397262243695192932356),(5,314470926154717792770451472388),(6,36270652577777240387076114),(7,13825851550),(8,628950013370320708375755612281),(9,369325959125606420),(10,572019281593327689),(11,48854848799074813553844842124479414312),(12,1058457525413044379),(13,153821256017437113770935099109386018324484),(14,5152358509531622678967290833133689),(15,1080992561953177711),(16,960664442732611145860378755096),(17,458757),(18,36574175448907084418195460),(19,314473344153989545605641003012),(20,9335115480017212498010),(21,1139539910958997594),(22,8523595823),(23,31132717862433863353253918),(24,307042075775525145591914201092),(25,7971947652279767191436852044382212),(26,9372026982013317546022),(27,110514274680990),(28,36574175237209313555677188),(29,12483231802),(30,38387564223372722176360482),(31,5152358509529851769001722227138673),(32,110512261292185),(35,145138219417609),(37,9372026979813891752044),(39,9371954896378042433595),(41,38386973855480580177051694),(42,127007083274393),(43,18777313066949189590320196904626094084),(44,581901642121471166356470825050),(45,1040442027190706345),(46,139650460008499),(48,861643748212429280540319358984),(49,745549),(50,572019282264145976),(51,508967238213836873),(52,745501),(53,58827630411780),(54,3758383124),(55,4868347813514208806737660357328900),(56,213312437182468),(57,3062501813999003467780),(58,13691617436),(60,131957033337000),(62,69823730796079448746024990),(63,1144006672785006617),(64,1769956437951479812),(65,15436021862),(66,10201530392),(67,4868347812305282987131277653983262),(69,855785096552456355),(70,12175423107930568474702),(71,37480279495272108411682820),(72,1139539913240846426),(73,123159866572952),(76,10404387046520802197534),(77,127006143865001),(78,314470925933361388377359138820),(81,213860246470686),(82,217708537167902),(83,69825901371471),(84,4026982425),(87,215509513912350),(88,53879828267049),(89,314467903397262245895289946116),(90,1139539913173590106),(92,15704457325),(93,31240590178783520632485323019139612676),(95,13422755912),(96,572018732441542747),(97,1139542659469017139),(98,252),(100,66522869604371),(101,118477608266540975527231506),(102,4464621029226963345412),(104,16107110512),(105,53331817111577),(108,76473228907119483609620570),(109,29319845736422676151812127),(112,12214796342),(113,4685725226541284319257),(114,72544183090866144743923770),(115,508960090381574223),(117,101717040758936),(118,128653061865493),(121,15704457322),(122,6862760818550911066167),(123,983045),(125,95514474063296569903644691),(127,1765480878152605755),(128,15033368672),(130,11275272232),(131,8855491124145750286427),(132,34155807228776824126537732),(133,240183943372144888258773549060),(134,240183943372144890457931087876),(135,1144046259231064184),(136,34155807228776824462082052),(146,72543814219026268840263684),(147,1139539913844678746),(148,216060678782980),(149,102814874558554),(150,83570937569371),(152,102815008776282),(154,69825901379663),(157,13422755909),(160,213860581916676),(162,274750365541539848),(166,14315182349742510407684),(167,15704457315),(168,4464621032525229400068),(169,1382810917751375450865148953783548316934619140),(172,216059605172228),(173,1765463286167887918),(175,14462819373069881819191),(176,1765480880501809182),(182,69825901371483),(184,1040454674124308630),(186,7969898756286897660052),(189,66523809259540),(199,129208119910569),(202,122059347935322),(207,6912958514),(209,3394543220520586067972),(211,11275280441),(214,66524614680598),(217,100067035119783),(218,1044962122109862046),(223,14499649805324959498244),(224,5570494500),(236,14966702170),(237,1747458785141817348),(238,62129319632943),(239,23576045938032805247467550),(241,102264782405689),(243,2877975834164675854366),(245,9372026982012914884704),(247,12282355881),(251,45634631729156),(252,69825901027375),(263,14966579290),(266,13825990839),(267,307042076919223278161906401284),(268,131407411994782),(271,846777347005030560),(272,572019282331623503),(273,1751937640724332548),(276,122060555894874),(278,458787),(279,7010609525906256240800),(287,9372026983113165430979),(288,2576138398814971036839143815856158),(294,100617059377302),(295,139651399532613),(301,69827108986911),(303,3758391315),(307,2576145825245358511231087121940484),(310,71335294362916743189946562),(343,69825901060143),(376,1080992568865448030),(392,127005875314841),(405,1080992568865448047),(478,6174433300),(482,8855446071660761366586),(539,69826572542026),(582,6510231581),(603,100065961246871),(625,1080992568462647392),(634,56826413176181623748255826),(680,572019281996030043),(682,76775275867520120086290486),(704,571987942693027871),(713,1144046262452551806),(742,139653010489403),(808,127007083389097),(811,876589),(823,1062978717293699247),(887,65289410679062857581273236),(895,3219739),(900,7583932457),(901,3252519),(902,126457461932231),(903,3219787),(904,3219805),(946,139100771770522),(949,66524480462884),(954,215509111209993),(960,139104127639708),(1110,118760544854169),(1115,123158724870213),(1117,69826370822199),(1131,7382818854),(1142,62129789820970),(1145,6577266724),(1157,69826572509246),(1161,69825498669118),(1172,8523489359),(1180,69826572509222),(1183,69826572509254),(1184,1884165),(1191,30790016860180),(1216,6174687257),(1217,8855473093252888666182),(1219,102265051635863),(1220,32439351353369),(1223,1080992568865447998),(1227,876621),(1231,102265856147493),(1233,508967238280945737),(1235,7248633892),(1239,69826572542046),(1241,6174687305),(1244,32989107265556),(1249,6577340471),(1251,30789681315865),(1253,69826572509278),(1266,69825297080375),(1273,6912884786),(1278,6174613524),(1285,62128984006692),(1287,32989308715044),(1291,12483739699),(1300,123156108107928),(1304,14497136735),(1307,69826371133531),(1312,130857454854215),(1323,69825498406943),(1324,69825498374175),(1328,1139539911093215405),(1348,5503483933),(1351,819747501359702073),(1363,6510231629),(1372,6510305300),(1377,104465886920857),(1378,7584178249),(1379,122060287697049),(1383,6510305353),(1385,6510305305),(1392,8855473106448706035808),(1396,7248314409),(1398,5503483929),(1400,69826572148783),(1402,3959881757),(1404,37387153735700),(1417,127007083389081),(1422,130857387499686),(1452,110513200767071),(1461,7584178217),(1464,104465886945433),(1480,7248355348),(1489,490942940676767764),(1494,69826572116015),(1496,56628607336493),(1502,69826572460111),(1504,66524480421913),(1505,139100973129898),(1516,12550856857),(1526,1076487319434092694),(1553,1080992564704575596),(1571,1144046262451945540),(1593,1144037463138041982),(1612,1080966176425631856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2178986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x308c06181c3042d 0xfc3c98899106e 0x44547868b01d6 0x13d200ec01d0642) (w 0x2ba01fc4ab0a1a 0x2ef45d680a30066 0x20544cf80e30192 0x215c3bd883f1056)) (q (w 0xce5478a170b9a 0x29640af86ff0131 0x7401940438a1a 0x2172019c6c30022) (w 0x4436180330b9a 0x14440304011803a 0x11c4d98a89029a 0x56436d8867116e))) (q (q (w 0x58405180550e22 0x80407e862915c2 0x12ac00d401d8f0e 0x2eb42a0806300d2) (w 0x1a00dc25b0562 0x6c05a86970cde 0x1a2c00e86a30a6a 0x96c5d6878706a2)) (q (w 0x1e00886c3045a 0xaa00dc5390085 0x6c003401d86a2 0x2102003c01d0642) (w 0x155448980bb00aa 0x3f40038777108a 0x4418b820106a2 0x1e00086c3003a)))) (q (q (q (w 0x19ac57483f10041 0x9440ed805f0416 0x1dac0a487210696 0x96c0e1817b0146) (w 0x865d6868b0562 0x24a433185fb0061 0xac40e180210c52 0x1a2c42287871062)) (q (w 0x4a2010c32101fa 0x564246867b01f6 0x362015c2b1045a 0x1e04014403386a2) (w 0x2bc390802a8053 0x2ef45d68a590146 0x8419080438046 0x1163618011000e))) (q (q (w 0x244c016850d00a5 0x9c4e5402d8a72 0xa442380278c46 0x8c022802d0066) (w 0xc8400886c30042 0xf2003c001000e 0x195c47689a7034a 0x8644281eb09c6)) (q (w 0xa636183210086 0x401480651091 0x221a003c0070642 0x742e586c30182) (w 0x14740d14029800e 0x8b432b8997077e 0xb63c9886d00d6 0xb402a80b1106d))))) (q (q (q (q (w 0x41588a59010e 0x1b0c443884b0022 0x1c01488990aea 0xd7c00288ba800f) (w 0x1642288570b02 0x6e29c89e50035 0x1bfc38580170055 0x28c05780a50e42)) (q (w 0x8c5de8bad0b02 0x285c002801b0402 0x1c000801101fa 0x4440a940178d86) (w 0x2a9c246801b8cf6 0x20ac3b581c104be 0x1a2c00b85cd133e 0x450b8023000a))) (q (q (w 0x1b0c00880fd000e 0xcf40e28a0e802f 0x295c5de822d021a 0x5c41f8af515e2) (w 0x450b8023000a 0x1b0c00880fd000e 0x4657a806a800b 0x279429f807d010d)) (q (w 0x212c42e82b9110e 0x1b0c00380050002 0x9e429f81e6800b 0x63c42c89391396) (w 0x77a003cbbd05b6 0x272c09a827902e6 0x2b842b9890b11ae 0x8b4092805b1106)))) (q (q (q (w 0xb6c3c3881b060a 0xfc00e40178402 0x2c5c8402986a2 0x1c40e886901aa) (w 0x2e0c786a71396 0x2072015c93f1305 0x63c4e5800b060a 0xac1e680931462)) (q (w 0xc2c00b818f1282 0x8b40ac80128017 0x3fc40e82b301aa 0x63c35389cb000e) (w 0xcf40854007977a 0xacc57a80d51782 0xacc059881d0027 0x1c29f806f15e2))) (q (q (w 0x2ef4014818f1282 0x1b0c002830b002e 0x20742b9809c800f 0x1c0f183050566) (w 0x2c1f5818f1282 0x1418580170052 0x944c040078d86 0x70c0bd81c10cee)) (q (w 0x8c40d883101aa 0x35401c400b834e 0x267c4158815138e 0x120c0484017834e) (w 0x3c3c080750bbe 0xfc007c1310256 0x29845e1823d0032 0x961a8836b0eca)))))) (q (q (q (q (q (w 0x1734011800b002e 0x1b0c0028007034e 0x841828010800f 0x2e3c388851036) (w 0x460f1806510b5 0x2bd4009806b103d 0x295c5de8af10046 0x207c038808c8027)) (q (w 0x1c3c00983050ede 0x2bc452b80af0146 0x4604d8bbd0022 0x87c117808b0485) (w 0xdac3b28a291786 0x1ba00bc30b06a2 0x5c17889410026 0x1c002800b0022))) (q (q (w 0xc1440f40138d86 0x78c07f870f011a 0x5c5de898f0026 0x2c0028011020e) (w 0x23a008c6c3000e 0x70c33b83bd1416 0x3b441a817b1372 0x69c011868b00ca)) (q (w 0x1c00580110b9a 0x6400740078d86 0x1d945308bc3047a 0xd6c561400b86d6) (w 0x2b8449c86a5039e 0x215c2e683111106 0x1c00286c317b2 0x4626e88ac801f)))) (q (q (q (w 0x1dec188802710b1 0x1e452083c48027 0x2fb456140199626 0x86451b8215041e) (w 0x3c400c86190c92 0x216403789ca8033 0x2f643bd80130032 0x1b0c0028007001e)) (q (w 0x1a9c1ad8b708027 0x13741e6802a8033 0x860788ac709a6 0xc4401085350031) (w 0x10412680368033 0x1732008c0f10022 0x1b0c00780130032 0x12009c007000a))) (q (q (w 0x1a8a00cc00717b2 0x17ac4d1885316b2 0xc44195801910b6 0x3c0098005000e) (w 0x645ec80e48033 0x660098007000a 0x28dc010c1d90041 0xc4419580f1049a)) (q (w 0x1436180190b9a 0x1e0078013000e 0x26241578a570011 0x63c448802910ba) (w 0x20841828793000a 0x263618007110e 0x221c00286510059 0x226441083050d86))))) (q (q (q (q (w 0x77a007c0070012 0x9e40b982410352 0x41c4c782f1014e 0x22641958891006a) (w 0x804004800f0027 0x1c443800505b6 0x2b4c00540098d86 0xc14069806a801f)) (q (w 0x308c2f880310cf2 0x17340e1800f1132 0xc1400488371932 0x221c3c980050d16) (w 0x2636180071042 0x21b401781bd11e5 0x13741e68a57014e 0x15cc0ec84cd09a6))) (q (q (w 0x224442e824d02da 0xb6c0c78bd901e2 0x2436188870402 0x4a007c007000a) (w 0x80444382db0622 0x1400486c3001e 0x2f6464c400f800e 0x1c0028009001e)) (q (w 0x1b0c569888c800b 0x2bb2003c005104e 0x1e7c127887303ee 0x3e10781b48013) (w 0x4e02c85b707be 0x6606a81511745 0x2400c80130095 0x1e7c00e88631312)))) (q (q (q (w 0x229442882b10002 0x1c3618005104e 0x14428882700fe 0x32c0df8896800f) (w 0x39c07e879f00aa 0x143443980cf01b6 0x223456784ab1572 0x1b0c42882b10002)) (q (w 0x54a011c005114a 0x524567806304be 0x17340e1817b05a2 0x1e7c3458023107a) (w 0x21441588001111a 0x3f400288a50d86 0x19ec55381108047 0x14d402b402783ee))) (q (q (w 0x261c0d6822906ba 0x3f408b817501be 0x88a014c04d062e 0xae4a7806d0b0e) (w 0x6b42b4815b0add 0xa40c480df0a16 0xac06386ef022e 0x7742fd81db0102)) (q (w 0x15444b804b1762 0x2294446879f09ba 0x218c57a83170562 0x2bd40138873009a) (w 0x22343cf801d10c6 0x229442882b10002 0x1b0c00280070046 0x70406b801a8047))))))) (q (q (q (q (q (w 0x5ec38482d104be 0x8c41e85cd0386 0x1e7c345800701fa 0x1b0c42882b10002) (w 0x1dd2003c005114a 0x1ac246814502b2 0x1e7c4138ac50152 0x2dac0008851111a)) (q (w 0x1b0c2f589a7037a 0x14003889f114a 0x164c02a804a8037 0x17ac5b5883d0036) (w 0x22943618007113e 0x16c0254007800a 0x262418580190012 0x2c4318c7300ba))) (q (q (w 0xc1400388a50f3e 0x14446882715a6 0x194441e40098d86 0x164c2f58b6b0096) (w 0x1b0c4528009113e 0x21ca004c007000a 0x63c44b40198022 0x2400c879f019a)) (q (w 0x2294361888d000e 0x2f646394019800a 0x1b0c00480070032 0x4441e4019800a) (w 0x227c6238b6b049e 0x229400380090032 0x1ca002c6b3000a 0x12fc57a81c50a32)))) (q (q (q (w 0xec1168af913fa 0x4c00e80bf0276 0x3dc04280d515a6 0x422003c0050202) (w 0x2633d8aa7091a 0x19d40a081db0b11 0xec116800915ea 0x2fc09d8015003a)) (q (w 0x34407b800700aa 0x38415880030202 0x3d2003c001000a 0x20c158819f003a) (w 0x1c00280d10006 0x342003c00501c2 0x9b2004c0050aa2 0x764265870d047e))) (q (q (w 0x24c4d185e903de 0x240688623017e 0xc003818f0106 0x99a009c0050202) (w 0x12bc25680a714ae 0x4c1f5801993e6 0xec15980d101ee 0x63c04180090016)) (q (w 0x1400381010006 0x3c402780208027 0x2c01d80d10026 0x4040c780830012) (w 0x1e0028003000e 0x6cc2f3841b09e5 0x3bc2674009963a 0x13741ef80090432))))) (q (q (q (w 0x12ac286812d017e 0x3440938539002a 0xc003810f0202 0x75c49c4009800a) (w 0x34407080090106 0x1400381050006 0xc012810e8013 0x140808009000a)) (q (w 0x106c21b4007800e 0x3c0b884b7032a 0x16dc1ef808515a6 0xc08080d100aa) (w 0x14fc0064009800a 0x12bc25689af045a 0x20c0fc82211386 0x2e400080e10012))) (q (q (w 0x40403380bf029e 0xc003801f01e6 0x62000c00501a2 0x20c00b803b0566) (w 0x3dc00086510022 0x3cc0808067017e 0x3440018007003e 0x1b0436186b3000a)) (q (w 0x1c5b580f28003 0x14000810501a2 0x31436186c10d66 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h26 h32 h42 h44 h50 h52 h58 h59 h61 h64 h96 h107 h114 h122 h123 h125 h128 h188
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,Z1832,Z2768⟩,⟨⟨(R u7 Z295 7),Z4139,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z3052⟩,⟨(R (R Z550 u44 44) u140 140),(R u26 Z1389 26),(R (R Z2323 u105 105) u125 125),Z3445⟩,⟨(R u71 Z729 71),Z1576,(R u50 Z2547 50),Z3916⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4028,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,(R Z1875 u5 5),Z2810⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4162,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1194 96),Z2054,Z3231⟩,⟨(R Z602 u5 5),Z1428,Z2345,Z3598⟩,⟨Z792,(R u1 Z1650 1),(R (R Z2641 u113 113) u123 123),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4065,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R u6 Z1921 6),Z2838⟩,⟨(R u65 Z399 65),(R u26 Z1270 26),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u6 Z642 6),(R u26 Z1488 26),Z2396,Z3690⟩,⟨(R u50 Z858 50),(R u50 (R u42 Z1710 42) 50),(R Z2694 u114 114),Z3963⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1093 70),(R u7 Z1965 7),Z2869⟩,⟨Z477,(R (R Z1345 u59 59) u155 155),Z2266,Z3372⟩,⟨Z686,Z1549,Z2437,Z3896⟩,⟨Z921,(R u107 Z1783 107),(R (R Z2748 u113 113) u125 125),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z976 u52 52) u148 148),Z1839,Z2781⟩,⟨⟨(R u71 Z301 71),Z4144,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),Z2016,(R u128 Z3096 128)⟩,⟨Z554,(R Z1400 u32 32),(R (R Z2328 u105 105) u125 125),Z3472⟩,⟨Z739,(R u96 Z1621 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4033,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),Z1886,Z2814⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4166,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,Z2063,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z613,(R (R Z1454 u61 61) u157 157),Z2357,Z3610⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),(R Z2645 u123 123),Z3943⟩⟩,⟨⟨⟨Z163,Z4072,Z163,Z163⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z2844⟩,⟨(R u26 Z424 26),(R u26 Z1280 26),(R u107 Z2214 107),(R u128 (R u96 Z3309 96) 128)⟩,⟨(R u6 Z650 6),(R u26 Z1500 26),(R u107 Z2413 107),Z3754⟩,⟨(R (R Z895 u90 90) u114 114),(R (R Z1744 u106 106) u114 114),(R Z2699 u114 114),Z3969⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4107,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u7 Z1974 7),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z501,Z1365,(R Z2275 u106 106),Z3378⟩,⟨(R u7 Z697 7),(R Z1555 u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨Z928,Z1795,Z2753,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,Z984,Z1847,Z2788⟩,⟨⟨(R u71 Z309 71),Z4154,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),Z2025,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z571,Z1409,(R u42 Z2334 42),Z3519⟩,⟨(R Z760 u32 32),(R u128 (R u96 Z1628 96) 128),Z2594,Z3930⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,Z1034,Z1895,Z2821⟩,⟨(R u1 Z370 1),(R u57 (R u26 Z1220 26) 57),(R u57 Z2081 57),(R u128 Z3292 128)⟩,⟨Z622,(R (R Z1476 u89 89) u125 125),Z2365,Z3644⟩,⟨(R u65 Z824 65),Z1693,Z2680,Z3949⟩⟩,⟨⟨⟨Z189,Z4076,Z189,Z189⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2849⟩,⟨(R u26 Z433 26),(R (R (R u26 Z1291 26) u58 58) u154 154),(R (R u107 Z2221 107) u123 123),Z3318⟩,⟨(R u70 Z664 70),(R u96 Z1511 96),(R u107 Z2420 107),Z3816⟩,⟨Z900,Z1752,(R (R Z2721 u61 61) u181 181),Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4111,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u71 Z1988 71),(R u128 Z2903 128)⟩,⟨(R u107 Z510 107),(R Z1373 u123 123),Z2283,Z3385⟩,⟨(R u7 Z704 7),(R u96 Z1564 96),Z2483,Z3904⟩,⟨Z935,Z1812,(R u50 Z2759 50),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1851,Z2806⟩,⟨⟨(R u71 Z313 71),Z4158,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1184 u32 32),Z2035,(R u128 (R u122 Z3196 122) 128)⟩,⟨Z578,(R u96 Z1419 96),(R u42 Z2340 42),Z3546⟩,⟨(R u96 Z777 96),(R u96 Z1634 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R u6 Z1914 6),Z2833⟩,⟨(R u1 Z383 1),(R u57 Z1229 57),(R u42 Z2135 42),(R u128 (R u96 Z3299 96) 128)⟩,⟨Z633,(R (R Z1480 u89 89) u125 125),Z2385,Z3663⟩,⟨(R u26 Z847 26),(R u50 (R u42 Z1701 42) 50),Z2690,Z3955⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4084,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1077 6),(R u70 Z1951 70),Z2856⟩,⟨Z448,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u107 Z2256 107),Z3328⟩,⟨(R u70 Z676 70),(R u96 Z1523 96),(R u107 Z2425 107),Z3824⟩,⟨Z911,Z1775,(R (R Z2726 u61 61) u181 181),Z3977⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4135,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u71 Z1997 71),(R u57 Z2928 57)⟩,⟨(R u107 Z519 107),(R u26 Z1378 26),Z2304,Z3424⟩,⟨(R u71 Z721 71),(R u96 Z1569 96),(R u57 (R u50 Z2497 50) 57),Z3910⟩,⟨Z945,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2764 50),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z972 u148 148),Z1833,(R u50 Z2770 50)⟩,⟨⟨(R u7 Z296 7),Z4141,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),(R u71 Z2004 71),(R u128 (R u122 Z3089 122) 128)⟩,⟨(R (R Z551 u44 44) u140 140),(R u26 Z1390 26),(R (R Z2325 u105 105) u125 125),Z3446⟩,⟨(R u71 Z730 71),Z1578,(R u50 Z2548 50),Z3921⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4029,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,(R Z1876 u5 5),Z2811⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4163,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1196,Z2059,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z609,(R (R Z1450 u61 61) u157 157),(R u42 Z2346 42),Z3602⟩,⟨(R u1 Z795 1),(R u1 Z1653 1),(R (R Z2642 u113 113) u123 123),Z3939⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R Z1053 u69 69),(R u6 Z1923 6),Z2839⟩,⟨(R u65 Z405 65),(R u26 Z1274 26),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u6 Z644 6),Z1490,(R Z2404 u43 43),Z3696⟩,⟨(R u50 (R u26 Z860 26) 50),Z1720,(R Z2695 u114 114),Z3964⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4089,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u7 Z1967 7),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z480,(R (R Z1346 u59 59) u155 155),Z2267,Z3373⟩,⟨(R u7 Z691 7),Z1550,Z2439,Z3897⟩,⟨Z924,Z1784,(R Z2750 u125 125),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z977 u52 52) u148 148),Z1841,Z2782⟩,⟨⟨(R u71 Z302 71),Z4145,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),Z2019,Z3158⟩,⟨Z558,(R u96 Z1406 96),Z2329,Z3501⟩,⟨Z743,(R u128 (R u96 Z1622 96) 128),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4034,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1027 u5 5),Z1889,Z2815⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4167,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1204 96),(R u57 (R u42 Z2070 42) 57),(R u128 Z3245 128)⟩,⟨Z616,Z1457,Z2358,Z3611⟩,⟨(R u1 Z811 1),(R u65 Z1673 65),(R (R Z2646 u113 113) u123 123),Z3944⟩⟩,⟨⟨⟨Z164,Z4073,Z164,Z164⟩,(R u6 Z1065 6),(R u70 Z1938 70),Z2845⟩,⟨(R u42 Z425 42),(R u26 Z1281 26),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R u6 Z651 6),(R Z1505 u32 32),(R u107 Z2414 107),Z3756⟩,⟨(R (R Z896 u90 90) u114 114),(R (R Z1745 u106 106) u114 114),Z2700,Z3970⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4108,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u7 Z1976 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u107 Z504 107),(R (R Z1370 u89 89) u123 123),Z2276,Z3380⟩,⟨(R u7 Z700 7),(R u96 Z1561 96),(R (R Z2459 u64 64) u176 176),Z3901⟩,⟨Z929,Z1799,(R u50 Z2754 50),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z986,Z1848,(R Z2800 u114 114)⟩,⟨⟨(R u71 Z310 71),Z4155,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),Z2028,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z574,Z1410,(R u42 Z2335 42),Z3521⟩,⟨(R Z763 u32 32),(R u128 (R u96 Z1629 96) 128),Z2607,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1035,(R Z1901 u69 69),Z2823⟩,⟨(R u1 Z373 1),(R u57 (R u26 Z1223 26) 57),(R u57 Z2083 57),(R u128 (R u96 Z3294 96) 128)⟩,⟨Z625,(R (R Z1477 u89 89) u125 125),(R Z2381 u106 106),Z3645⟩,⟨(R u65 Z830 65),(R u50 Z1696 50),Z2681,Z3950⟩⟩,⟨⟨⟨Z190,Z4078,Z190,Z190⟩,(R u6 Z1073 6),(R u70 Z1946 70),Z2850⟩,⟨(R u42 Z434 42),(R (R (R u26 Z1292 26) u58 58) u154 154),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3319⟩,⟨(R u70 Z667 70),Z1516,(R u107 Z2421 107),Z3817⟩,⟨Z902,(R Z1768 u43 43),(R (R Z2722 u61 61) u181 181),Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4112,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u71 Z1991 71),Z2908⟩,⟨Z512,(R (R Z1374 u89 89) u123 123),(R (R Z2297 u61 61) u173 173),Z3386⟩,⟨(R u7 Z706 7),(R u96 Z1565 96),(R u57 (R u50 Z2490 50) 57),Z3905⟩,⟨Z937,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2760 50),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4024,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1852,Z2807⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4159,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1187 u32 32),Z2043,(R u128 (R u122 Z3197 122) 128)⟩,⟨Z579,(R u96 Z1420 96),(R u42 Z2341 42),Z3550⟩,⟨(R u96 Z781 96),(R u1 Z1644 1),Z2627,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,(R u6 Z1915 6),Z2835⟩,⟨(R u1 Z386 1),(R u57 Z1231 57),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u6 Z635 6),Z1481,Z2386,Z3665⟩,⟨(R u50 Z849 50),(R u42 Z1704 42),Z2691,Z3956⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4085,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1952,Z2857⟩,⟨(R (R Z472 u90 90) u106 106),Z1322,(R u107 Z2257 107),Z3351⟩,⟨(R u70 Z677 70),Z1534,(R u107 Z2427 107),Z3854⟩,⟨Z913,(R u107 Z1777 107),Z2729,Z3978⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4136,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u71 Z1999 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z521,(R u26 Z1379 26),Z2306,Z3425⟩,⟨(R u71 Z723 71),(R u96 Z1570 96),(R u57 Z2499 57),Z3911⟩,⟨Z947,Z1828,(R u50 Z2765 50),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4009,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z973 u52 52) u148 148),Z1835,(R u50 Z2771 50)⟩,⟨⟨(R u7 Z297 7),Z4142,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1144 71),Z2005,(R u122 Z3092 122)⟩,⟨(R (R Z552 u44 44) u140 140),(R u26 Z1391 26),(R Z2326 u125 125),Z3469⟩,⟨(R u71 Z732 71),Z1579,(R u50 Z2551 50),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4030,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,Z1881,Z2812⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4164,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1198 96),Z2061,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z610,(R (R Z1451 u61 61) u157 157),(R u42 Z2348 42),Z3603⟩,⟨(R u1 Z798 1),(R u1 Z1655 1),(R Z2643 u113 113),Z3940⟩⟩,⟨⟨⟨Z161,Z4069,Z161,Z161⟩,(R Z1055 u69 69),(R u6 Z1924 6),Z2840⟩,⟨(R (R Z417 u89 89) u105 105),(R u26 Z1275 26),(R u107 Z2201 107),(R u128 Z3307 128)⟩,⟨(R u6 Z647 6),Z1491,(R u107 Z2409 107),Z3743⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1742 u114 114),(R Z2696 u114 114),Z3967⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4104,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u7 Z1968 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z496 u43 43),(R (R Z1348 u59 59) u155 155),Z2268,Z3375⟩,⟨(R u7 Z694 7),Z1552,Z2444,Z3898⟩,⟨Z925,(R u107 Z1786 107),(R (R Z2751 u113 113) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,Z1842,Z2783⟩,⟨⟨(R u71 Z303 71),Z4146,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),Z2022,Z3178⟩,⟨Z560,(R u96 Z1407 96),(R u42 Z2330 42),Z3505⟩,⟨Z746,(R u128 (R u96 Z1623 96) 128),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4036,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1028 u5 5),Z1890,Z2817⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1207 96),(R u57 (R u42 Z2072 42) 57),(R u128 Z3246 128)⟩,⟨Z618,Z1462,Z2359,Z3613⟩,⟨(R Z814 u145 145),(R u65 Z1679 65),Z2678,Z3945⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,(R u6 Z1067 6),(R u70 Z1940 70),Z2846⟩,⟨(R u42 Z428 42),(R u26 Z1283 26),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u128 Z3311 128)⟩,⟨(R u6 Z653 6),(R u96 Z1509 96),(R u107 Z2415 107),Z3810⟩,⟨(R (R Z897 u90 90) u114 114),Z1746,Z2707,Z3971⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4109,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),(R u7 Z1977 7),(R u128 Z2896 128)⟩,⟨Z506,(R (R Z1371 u89 89) u123 123),Z2278,Z3382⟩,⟨(R u7 Z701 7),(R u96 Z1562 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3902⟩,⟨Z931,Z1800,Z2755,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,Z1849,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z311 71),Z4156,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,Z2033,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z575,Z1411,(R u42 Z2336 42),Z3524⟩,⟨(R u96 Z768 96),(R u128 (R u96 Z1631 96) 128),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,Z1905,Z2824⟩,⟨(R u1 Z379 1),(R u57 (R u26 Z1225 26) 57),(R u42 Z2124 42),(R u128 Z3295 128)⟩,⟨(R Z627 u69 69),(R Z1478 u125 125),Z2382,Z3651⟩,⟨(R (R Z840 u89 89) u113 113),(R u42 Z1698 42),Z2682,Z3951⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4081,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),(R u70 Z1949 70),Z2853⟩,⟨(R u42 (R u26 Z437 26) 42),(R (R (R u26 Z1293 26) u58 58) u154 154),(R u107 Z2254 107),Z3320⟩,⟨(R u70 Z668 70),Z1517,Z2422,Z3818⟩,⟨Z905,(R Z1772 u43 43),(R (R Z2724 u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4132,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),(R u71 Z1993 71),(R u57 Z2926 57)⟩,⟨(R u107 Z513 107),Z1375,(R (R Z2299 u61 61) u173 173),Z3388⟩,⟨(R u71 Z714 71),(R u96 Z1566 96),(R u57 (R u50 Z2493 50) 57),Z3906⟩,⟨Z939,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2761,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,Z1860,Z2808⟩,⟨⟨Z315,Z4160,Z315,Z315⟩,(R Z1189 u32 32),Z2049,(R u128 Z3198 128)⟩,⟨Z580,Z1421,(R u42 Z2342 42),Z3551⟩,⟨(R u96 Z784 96),(R u1 Z1647 1),Z2630,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4047,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,(R u6 Z1918 6),Z2836⟩,⟨(R Z391 u137 137),(R u57 Z1232 57),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u6 Z638 6),(R u26 Z1486 26),Z2390,Z3668⟩,⟨(R u50 (R u26 Z854 26) 50),(R u50 Z1705 50),Z2692,Z3961⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4086,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1958,Z2859⟩,⟨(R (R Z473 u90 90) u106 106),Z1333,(R u107 Z2258 107),Z3352⟩,⟨(R u70 Z679 70),Z1546,Z2432,Z3866⟩,⟨Z916,Z1778,Z2736,Z3979⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4137,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1130 7),(R u71 Z2000 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z527,Z1384,Z2311,Z3427⟩,⟨(R u71 Z726 71),Z1571,(R u57 Z2503 57),Z3912⟩,⟨Z949,Z1829,(R u50 Z2766 50),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z975 u52 52) u148 148),Z1837,Z2777⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4143,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),Z2011,(R u128 Z3095 128)⟩,⟨(R (R Z553 u44 44) u140 140),Z1395,(R (R Z2327 u105 105) u125 125),Z3470⟩,⟨Z735,(R u128 (R u96 Z1620 96) 128),(R u50 Z2560 50),Z3923⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4031,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,Z1884,Z2813⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4165,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1200 96),Z2062,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z612,(R (R Z1453 u61 61) u157 157),Z2353,Z3606⟩,⟨(R u1 Z800 1),(R Z1661 u161 161),(R (R Z2644 u113 113) u123 123),Z3941⟩⟩,⟨⟨⟨Z162,Z4071,Z162,Z162⟩,Z1057,(R u6 Z1925 6),Z2843⟩,⟨Z421,(R u26 Z1277 26),(R u107 Z2203 107),(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u6 Z648 6),(R u26 Z1499 26),Z2410,Z3749⟩,⟨Z872,(R (R Z1743 u106 106) u114 114),(R Z2697 u114 114),Z3968⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4105,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u7 Z1973 7),(R (R Z2883 u64 64) u184 184)⟩,⟨(R Z500 u43 43),Z1356,Z2269,Z3376⟩,⟨(R u7 Z695 7),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3899⟩,⟨Z926,(R u107 Z1789 107),(R (R Z2752 u113 113) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,Z1845,Z2787⟩,⟨⟨(R u71 Z308 71),Z4153,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),Z2023,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z562,(R u96 Z1408 96),Z2332,Z3517⟩,⟨Z752,(R u96 Z1627 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4039,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,Z1892,Z2820⟩,⟨Z368,Z1212,(R u57 (R u42 Z2074 42) 57),(R (R Z3263 u123 123) u125 125)⟩,⟨Z619,Z1468,Z2363,Z3642⟩,⟨(R u65 Z821 65),(R (R Z1687 u105 105) u113 113),Z2679,Z3946⟩⟩,⟨⟨⟨Z188,Z4075,Z188,Z188⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2847⟩,⟨(R u42 (R u26 Z431 26) 42),(R u26 Z1286 26),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3317⟩,⟨(R u70 Z661 70),(R u96 Z1510 96),(R u107 Z2419 107),Z3813⟩,⟨Z898,Z1749,Z2713,Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4110,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u7 Z1978 7),(R u128 Z2902 128)⟩,⟨(R u107 Z507 107),(R (R Z1372 u89 89) u123 123),Z2280,Z3384⟩,⟨(R u7 Z703 7),(R u96 Z1563 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3903⟩,⟨Z933,Z1806,(R u50 Z2758 50),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,Z993,Z1850,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z312 71),Z4157,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z2034,(R u128 (R u122 Z3195 122) 128)⟩,⟨Z577,(R u96 Z1418 96),Z2339,Z3545⟩,⟨(R u96 Z771 96),(R u128 (R u96 Z1633 96) 128),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,(R u6 Z1912 6),Z2829⟩,⟨(R u1 Z382 1),(R u57 (R u26 Z1226 26) 57),(R u42 Z2126 42),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R Z628 u69 69),(R (R Z1479 u89 89) u125 125),Z2384,Z3661⟩,⟨Z845,(R u50 Z1699 50),Z2683,Z3952⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4082,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z2854⟩,⟨(R u42 (R u26 Z440 26) 42),(R (R (R u26 Z1294 26) u58 58) u154 154),(R u107 Z2255 107),Z3321⟩,⟨(R u70 Z674 70),(R u96 Z1522 96),Z2424,Z3823⟩,⟨Z907,(R u107 Z1774 107),(R (R Z2725 u61 61) u181 181),Z3976⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4134,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R u71 Z1994 71),(R u57 Z2927 57)⟩,⟨(R u107 Z516 107),(R u26 Z1377 26),(R (R Z2302 u61 61) u173 173),Z3390⟩,⟨(R u71 Z720 71),(R u96 Z1567 96),(R u57 (R u50 Z2496 50) 57),Z3909⟩,⟨Z942,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2762,Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,Z1001,(R Z1874 u5 5),Z2809⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4161,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1191 96),Z2051,Z3211⟩,⟨(R Z601 u5 5),(R Z1425 u90 90),Z2343,Z3585⟩,⟨Z787,(R u1 Z1649 1),Z2639,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,(R u6 Z1920 6),Z2837⟩,⟨(R u65 Z396 65),(R u57 Z1235 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u128 Z3304 128)⟩,⟨(R u6 Z641 6),(R u26 Z1487 26),Z2392,Z3689⟩,⟨(R u26 Z856 26),(R u50 (R u42 Z1707 42) 50),Z2693,Z3962⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4087,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),(R u7 Z1962 7),Z2862⟩,⟨Z474,(R (R Z1344 u59 59) u155 155),(R u107 Z2259 107),Z3353⟩,⟨Z682,Z1547,Z2435,Z3868⟩,⟨Z919,(R u107 Z1780 107),(R (R Z2747 u113 113) u125 125),Z3980⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4138,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1132 u151 151),(R u71 Z2002 71),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨Z532,Z1385,Z2317,Z3443⟩,⟨(R u71 Z727 71),Z1575,(R u57 Z2505 57),Z3915⟩,⟨Z950,Z1831,Z2767,Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
