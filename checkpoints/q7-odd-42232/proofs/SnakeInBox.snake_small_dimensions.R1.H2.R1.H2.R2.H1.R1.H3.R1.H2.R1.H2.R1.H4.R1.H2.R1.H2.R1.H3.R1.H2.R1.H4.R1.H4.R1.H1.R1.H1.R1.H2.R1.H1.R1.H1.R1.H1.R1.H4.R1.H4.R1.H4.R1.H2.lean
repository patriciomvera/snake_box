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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13422960712) (lf 155655) (lf 155655)) (lf 10994520702001000833058) (lf 129206509478091) (lf 7584194667)) (node (node (lf 1695889) (lf 131956428636256) (lf 1695889) (lf 1695889)) (lf 16174686381) (lf 132505178595529) (lf 9372022478413690945710)) (node (lf 119309428007063) (lf 8389107771) (lf 8389369947) (lf 3211529)) (node (lf 8191210140627843104918) (lf 1613893) (lf 1013431976714764448) (lf 1089543))) (node (node (node (lf 172037) (lf 17046839422) (lf 172037) (lf 172037)) (lf 4094009387) (lf 7315529805) (lf 132507057873101)) (node (node (lf 1712273) (lf 138555109113976) (lf 1712273) (lf 1712273)) (lf 32989107339284) (lf 6241804357) (lf 8892402629997261095088)) (node (lf 120407060603027) (lf 69823216705591) (lf 139103322218701) (lf 3195163)) (node (lf 2885984291) (lf 56630151028807) (lf 7248560164) (lf 15033171973))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 5436465223) (lf 69826572574823)) (node (lf 172051) (lf 1515577) (lf 16711950553) (lf 68726792364093)) (node (lf 6241361941) (lf 140200551866551) (lf 123710025195679) (lf 3178813)) (node (lf 56628540203047) (lf 44535120453641) (lf 130857387475110) (lf 1105937))) (node (node (node (lf 1417349) (lf 123158724870216) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 16040714439) (lf 132507192058063)) (node (lf 100615985504407) (lf 1531963) (lf 423388948615282714) (lf 69826371108926)) (node (lf 2080595991) (lf 104466222547104) (lf 53332690051105) (lf 3342673)) (node (lf 15637815463) (lf 128106595131529) (lf 61030076801099) (lf 15704580202)))) (node (node (node (node (lf 1204357) (lf 15033573472) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 120410416439491) (lf 7315742765)) (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (lf 483379) (lf 132506252353741) (lf 62129789829168)) (node (lf 7969822190145161576584) (lf 8389107741) (lf 8389402717) (lf 3244301)) (node (lf 53328528777241) (lf 565315) (lf 843875) (lf 1089553))) (node (node (node (lf 1220741) (lf 119856968712216) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 14027432139) (lf 139104396091597)) (node (lf 5570207763) (lf 1499191) (lf 6174687252) (lf 811091)) (node (lf 120409073901723) (lf 69823216672799) (lf 1135030266232406172) (lf 3277089)) (node (lf 11208532131) (lf 13490512067) (lf 61029808365607) (lf 15704342533))) (node (node (node (lf 7379382255801213173892) (lf 138550679928886) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 7449731147) (lf 69826572574767)) (node (lf 237589) (lf 8120639513) (lf 16711884953) (lf 68726725247036)) (node (lf 12684861595) (lf 140200551833759) (lf 140202833862863) (lf 3277119)) (node (lf 12282290339) (lf 43985364631560) (lf 136904835915977) (lf 12214255623))) (node (node (node (lf 1679533) (lf 136352864600136) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 53331750412361) (lf 140203773485287)) (node (lf 12282159251) (lf 270248416591036442) (lf 122610379350171) (lf 17114710206)) (node (lf 6375596055) (lf 4765294659) (lf 436900847076114464) (lf 3318163)) (node (lf 15637717129) (lf 7969930299079227113608) (lf 495455339819909162) (lf 16644104312)))) (node (node (node (node (lf 1335431) (lf 15704662122) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 981897982156300482) (lf 7584194637)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 8855446076609906966672) (lf 132507192107185)) (node (lf 50031738724379) (lf 16980091067) (lf 8389369933) (lf 3162383)) (node (lf 10805829785) (lf 630853) (lf 7181492323) (lf 12214255621))) (node (node (node (lf 73735) (lf 131951596797976) (lf 73735) (lf 73735)) (lf 11611234469) (lf 14027432133) (lf 1080994218401956012)) (node (lf 10134659219) (lf 252231819058266134) (lf 14967054487) (lf 2072825)) (node (lf 1286173) (lf 12819325087) (lf 53332690034719) (lf 3195179)) (node (lf 1351717) (lf 15503794375) (lf 131407277777095) (lf 16643981317))) (node (node (node (lf 368669) (lf 123157785346106) (lf 368669) (lf 368669)) (lf 4228243495) (lf 14027448523) (lf 69826438291535)) (node (lf 1237015) (lf 16711622839) (lf 136903761928345) (lf 16980353213)) (node (lf 12684861589) (lf 12819341473) (lf 14967070879) (lf 3227975)) (node (lf 15503646887) (lf 119311039013063) (lf 16712081641) (lf 13422362631))) (node (node (node (lf 647185) (lf 126458467762266) (lf 647185) (lf 647185)) (lf 1369121227842879504) (lf 62128917192781) (lf 140203773485231)) (node (lf 18143619768329) (lf 104466222637226) (lf 122060556427418) (lf 3162371)) (node (lf 12819112095) (lf 5033746499) (lf 123710025212065) (lf 3342701)) (node (lf 1044931881714614408) (lf 8560262142083443753096) (lf 130307900137643) (lf 17046757502)))) (node (node (node (node (lf 1597603) (lf 16644186232) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 6241755211) (lf 8389501005)) (node (node (lf 663569) (lf 139653681234026) (lf 663569) (lf 663569)) (lf 4094107685) (lf 680003) (lf 132507057660081)) (node (lf 10404368998033204142098) (lf 16980091037) (lf 139103322218715) (lf 3293455)) (node (lf 15100813465) (lf 112163408068740) (lf 7315677221) (lf 13422362629))) (node (node (node (lf 1122439) (lf 102266795671606) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 15906480325) (lf 62129856929895)) (node (lf 1220629) (lf 104465954168982) (lf 14497136790) (lf 16712016057)) (node (lf 2214830101) (lf 17114325175) (lf 69825364451359) (lf 3211569)) (node (lf 94569074278532) (lf 15503843527) (lf 130857454854310) (lf 17046683653))) (node (node (node (lf 1286289) (lf 136351925076026) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 13893198023) (lf 140203907735787)) (node (lf 10256632915856606773254) (lf 1515673) (lf 52233044189211) (lf 69826438225983)) (node (lf 1302559) (lf 12685025441) (lf 17114587295) (lf 3244363)) (node (lf 127005875364007) (lf 119310502125705) (lf 1925227) (lf 15033491552))) (node (node (node (lf 647215) (lf 138553095848026) (lf 647215) (lf 647215)) (lf 1450159) (lf 101553901350691461298487312) (lf 9372026984762366017710)) (node (lf 252219172996677640) (lf 104466155389082) (lf 1810525) (lf 3227907)) (node (lf 14966579355) (lf 13356277955) (lf 123709890896033) (lf 3252619)) (node (lf 1400875) (lf 12175256455500821782594) (lf 1071986469458493610) (lf 12215001142))))) (node (node (node (node (node (lf 286727) (lf 14630469649) (lf 286727) (lf 286727)) (lf 10994736874783114616866) (lf 120410282221763) (lf 68727060930667)) (node (node (lf 1302663) (lf 136354475212896) (lf 1302663) (lf 1302663)) (lf 16174686381) (lf 132506252353743) (lf 1974385)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 6241869853) (lf 3227913)) (node (lf 1318945) (lf 4899512387) (lf 1013431976714698912) (lf 1106053))) (node (node (node (lf 303109) (lf 100065759117336) (lf 303109) (lf 303109)) (lf 7315234859) (lf 6241755205) (lf 132507057873069)) (node (node (lf 1204243) (lf 139654620758136) (lf 1204243) (lf 1204243)) (lf 30789681315860) (lf 6241804309) (lf 1085498367919390896)) (node (lf 120409073885339) (lf 69823216705583) (lf 139103322218653) (lf 3244315)) (node (lf 2886000675) (lf 12027628456416746422278) (lf 6577225764) (lf 15033475168))) (node (node (node (lf 9739988966106397196292) (lf 128655075131446) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 6376005711) (lf 62129856897103)) (node (lf 1946361877) (lf 3825655833) (lf 15101272217) (lf 8389492828)) (node (lf 6241624093) (lf 140200551866543) (lf 15101321423) (lf 3277117)) (node (lf 10846928735012479320070) (lf 44535120437257) (lf 136905372803303) (lf 1187975))) (node (node (node (lf 1679493) (lf 126457259802696) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 16040845519) (lf 132507192058031)) (node (lf 10671562903) (lf 34638576115755) (lf 423388948615217178) (lf 69826371108926)) (node (lf 4228112411) (lf 104465954111648) (lf 53332689952801) (lf 3195229)) (node (lf 15637880999) (lf 128107668971721) (lf 61030076801067) (lf 16107044871)))) (node (node (node (node (lf 1335429) (lf 15435874321) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 1695903) (lf 131956831289446) (lf 1695903) (lf 1695903)) (lf 417827) (lf 132506252353737) (lf 62129789599792)) (node (lf 7969822190145161560200) (lf 11658900734477227884572) (lf 6510321693) (lf 3260685)) (node (lf 10625473221738958618640) (lf 5167980613) (lf 876643) (lf 1187973))) (node (node (node (lf 1351813) (lf 123155503644696) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 13758980293) (lf 139104396091565)) (node (lf 1812127763) (lf 34638307680295) (lf 5503483924) (lf 811059)) (node (lf 120409073868947) (lf 11732412989545260630046) (lf 1826911) (lf 3227943)) (node (lf 11476967587) (lf 127007083520195) (lf 60480052543558) (lf 15704563818))) (node (node (node (lf 237585) (lf 139650191573046) (lf 237585) (lf 237585)) (lf 3154468903) (lf 6375989319) (lf 69826438324327)) (node (lf 86321931657363) (lf 1405189058262908952) (lf 136904298930377) (lf 68726725247036)) (node (lf 14832345243) (lf 9371806279240076607646) (lf 140202833862815) (lf 3309887)) (node (lf 15503515811) (lf 43985364615176) (lf 16712016103) (lf 12214919222))) (node (node (node (lf 918828892453732484) (lf 138551887888456) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 62128917192783) (lf 131407411994831)) (node (lf 12282224791) (lf 279255615845777434) (lf 121510733373595) (lf 17114579134)) (node (lf 6375858207) (lf 5033730115) (lf 53332622835744) (lf 3178861)) (node (lf 15637881009) (lf 8560226109437932765320) (lf 486447590205374506) (lf 16912449543)))) (node (node (node (node (lf 1597575) (lf 16107044881) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 1053955576194228418) (lf 7584194605)) (node (node (lf 139273) (lf 131957099724906) (lf 139273) (lf 139273)) (lf 3691405331) (lf 8855446076609906933904) (lf 132507192074449)) (node (lf 50031738740763) (lf 139100906021037) (lf 8389369885) (lf 3211535)) (node (lf 15100813471) (lf 112713432342723) (lf 6913024067) (lf 12214902838))) (node (node (node (lf 188423) (lf 136349643374616) (lf 188423) (lf 188423)) (lf 12684992683) (lf 14832771277) (lf 1135037413930401964)) (node (lf 10403094675) (lf 279253966913847318) (lf 14966907031) (lf 2064632)) (node (lf 1946378261) (lf 17114325179) (lf 69825498701903) (lf 3244331)) (node (lf 303139) (lf 13893165251) (lf 128108608413863) (lf 16644087928))) (node (node (node (lf 630813) (lf 126456320278586) (lf 630813) (lf 630813)) (lf 7449468967) (lf 14027448519) (lf 69826438291503)) (node (lf 30238247673875) (lf 12416639129) (lf 1117015867454455960) (lf 139104127525053)) (node (lf 14832345237) (lf 12819243169) (lf 140202699612367) (lf 3342663)) (node (lf 100617059360931) (lf 128107132035271) (lf 16175145161) (lf 13422878792))) (node (node (node (lf 253959) (lf 128657491050586) (lf 253959) (lf 253959)) (lf 1369155862660481040) (lf 62128917192777) (lf 140203773452495)) (node (lf 252219172996694036) (lf 104466222637210) (lf 999920078253801626) (lf 3187075)) (node (lf 14966595743) (lf 5570617411) (lf 123710025113761) (lf 3162479)) (node (lf 1044936279761125512) (lf 1663051) (lf 131407411765419) (lf 10200743953)))) (node (node (node (node (lf 873787397950718084) (lf 16912449553) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 7315497035) (lf 8389500973)) (node (node (lf 1187977) (lf 136355548954736) (lf 1187977) (lf 1187977)) (lf 3825508373) (lf 679955) (lf 132506789224625)) (node (lf 102815008792731) (lf 1135011022429847708) (lf 123709890977949) (lf 3326223)) (node (lf 8264866511433774596240) (lf 112163609419908) (lf 6644342821) (lf 13422862408))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 15906611405) (lf 69826572574827)) (node (lf 1677893651) (lf 101167352037526) (lf 122060287819926) (lf 16711884985)) (node (lf 4093911069) (lf 17114325167) (lf 12913153249393756454942) (lf 3309873)) (node (lf 1368103) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 17046741118))) (node (node (node (lf 1417361) (lf 138550948364346) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 14966972619) (lf 132507192090831)) (node (lf 87421443301523) (lf 2039993) (lf 51133398278171) (lf 8523726942)) (node (lf 2214846487) (lf 855787295642878112) (lf 9371954918371161129118) (lf 3293515)) (node (lf 8486322024707295297670) (lf 128106595147913) (lf 61030211084363) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 139652607492186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 114912858317001) (lf 8855513644349823500462)) (node (lf 101715631349911) (lf 1548349) (lf 6510321755) (lf 3293443)) (node (lf 12819095703) (lf 13624713411) (lf 123709622460577) (lf 3187075)) (node (lf 58827831877675) (lf 12175328513094859710530) (lf 129758144315562) (lf 12482723857))))) (node (node (node (node (node (lf 286739) (lf 14630920282) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 129206375243971) (lf 8389501035)) (node (node (lf 1433735) (lf 138553498501216) (lf 1433735) (lf 1433735)) (lf 1974449) (lf 123709085556937) (lf 62129856946257)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 68725718605853) (lf 3178765)) (node (lf 53328528793629) (lf 5167947843) (lf 1013431976446263456) (lf 139269))) (node (node (node (lf 565253) (lf 102264782405656) (lf 565253) (lf 565253)) (lf 3288703013) (lf 7315497029) (lf 139104127639757)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 32988704571412) (lf 5570600981) (lf 1085498367650955440)) (node (lf 102815008776339) (lf 69823216705567) (lf 1008927827197264028) (lf 3277083)) (node (lf 6644129827) (lf 12027736546106338197510) (lf 7248314404) (lf 15435874309))) (node (node (node (lf 9740205138888510980100) (lf 131953610063926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719399) (lf 7449747535) (lf 62129856897071)) (node (lf 1946361877) (lf 8120639543) (lf 16711885001) (lf 8389492796)) (node (lf 10805813403) (lf 140200551866527) (lf 17114603743) (lf 3309885)) (node (lf 10847144907794593103878) (lf 43985364631620) (lf 132506789404873) (lf 10200743943))) (node (node (node (lf 1417373) (lf 128656283091016) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 8781650092566125297862) (lf 140203907735759)) (node (lf 12282175639) (lf 279256166205636650) (lf 423388398255423514) (lf 140203773386943)) (node (lf 6375596059) (lf 103366442483872) (lf 53332622934096) (lf 3342685)) (node (lf 15637815461) (lf 128107668906121) (lf 495455339820105802) (lf 16107233392)))) (node (node (node (node (lf 1597573) (lf 15436226662) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 1695919) (lf 136354877866086) (lf 1695919) (lf 1695919)) (lf 417811) (lf 8265082710607389065360) (lf 62129655382064)) (node (lf 1269787) (lf 12685107373) (lf 68725987057741) (lf 3293453)) (node (lf 10625756950164884652048) (lf 5167980613) (lf 811075) (lf 10200743941))) (node (node (node (lf 1613957) (lf 126454038577176) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 14832738507) (lf 1135039063399416012)) (node (lf 5570224147) (lf 279253966913945638) (lf 6174572564) (lf 679987)) (node (lf 837756402579759250) (lf 12819325111) (lf 53332690034767) (lf 3309863)) (node (lf 11476983971) (lf 13893181639) (lf 60480052543526) (lf 16107044869))) (node (node (node (lf 368657) (lf 109963645616186) (lf 368657) (lf 368657)) (lf 4228243499) (lf 7449731143) (lf 69826438324303)) (node (lf 85771907383428) (lf 1515703) (lf 123709622395033) (lf 16980484317)) (node (lf 12684894365) (lf 12819341497) (lf 14967070927) (lf 3350935)) (node (lf 12282355879) (lf 128106595147973) (lf 15638257865) (lf 12482723847))) (node (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 53331750395977) (lf 131407411994799)) (node (lf 6715326495144419672198) (lf 103916399583387) (lf 122610245001371) (lf 140203706269886)) (node (lf 10805829787) (lf 5570601027) (lf 53332488618016) (lf 3244397)) (node (lf 828759099600830600) (lf 8560262138234951729288) (lf 495454789460115498) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 16107315312) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1679437) (lf 68727060930637)) (node (node (lf 270353) (lf 136355146301546) (lf 270353) (lf 270353)) (lf 4094058533) (lf 8855446076609772716176) (lf 132507191877809)) (node (lf 50031738707987) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3244303)) (node (lf 10805813401) (lf 918844288368394372) (lf 6913024035) (lf 12482723845))) (node (node (node (lf 319495) (lf 138548666662936) (lf 319495) (lf 319495)) (lf 15906218155) (lf 15906513101) (lf 1135039063399170220)) (node (lf 10403111059) (lf 105015642742935) (lf 14899937478) (lf 2039929)) (node (lf 4093878299) (lf 12819292335) (lf 69825498701855) (lf 3309867)) (node (lf 368677) (lf 127007486173379) (lf 131407143297191) (lf 16912449541))) (node (node (node (lf 630829) (lf 128655343566906) (lf 630829) (lf 630829)) (lf 7449600047) (lf 14966989007) (lf 110620845065368920025317422)) (node (lf 30238650343447) (lf 16711622839) (lf 1794139) (lf 139104060407996)) (node (lf 14832607389) (lf 12685090993) (lf 140202699612319) (lf 3162443)) (node (lf 127005338427555) (lf 114912455614601) (lf 16712016073) (lf 14630838362))) (node (node (node (lf 385055) (lf 131956025983066) (lf 385055) (lf 385055)) (lf 11879702701) (lf 101553310987325458780586000) (lf 140203773452463)) (node (lf 252215324504653832) (lf 855787295844155546) (lf 120960977551514) (lf 3195139)) (node (lf 10671579287) (lf 5570650179) (lf 123709890961617) (lf 3285391)) (node (lf 1044936280432230536) (lf 58829979623499) (lf 130857723322570) (lf 10201735192)))) (node (node (node (node (lf 1089541) (lf 16912621692) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 1319057) (lf 138554572243056) (lf 1319057) (lf 1319057)) (lf 4093943829) (lf 6107586627) (lf 1085498367919587536)) (node (lf 120407194837147) (lf 1564735) (lf 139103053766861) (lf 3211543)) (node (lf 1335331) (lf 1630279) (lf 7315431461) (lf 14630469637))) (node (node (node (lf 1368199) (lf 119858981978166) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 8707854109071898132676) (lf 62129856929871)) (node (lf 1677893651) (lf 855785096552431766) (lf 14899789974) (lf 136904768684216)) (node (lf 6241394717) (lf 17114325151) (lf 15101321435) (lf 3326257)) (node (lf 56628003266595) (lf 1646665) (lf 127558852591782) (lf 139271))) (node (node (node (lf 1679505) (lf 139650460008506) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 16040714443) (lf 132507192090799)) (node (lf 100615582834835) (lf 16711622809) (lf 52232909905947) (lf 8523726910)) (node (lf 4228128799) (lf 104466222612656) (lf 1843297) (lf 3178833)) (node (lf 11879637157) (lf 128107132035269) (lf 61030211084331) (lf 15436144742))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 16174686383) (lf 123709085573325) (lf 9372026984762365821102)) (node (lf 119307817394327) (lf 4094124077) (lf 68725987057755) (lf 3350935)) (node (lf 14966579351) (lf 13624729795) (lf 1013431976714764496) (lf 3219847)) (node (lf 58827831894059) (lf 12175328519692063703115) (lf 130857655943338) (lf 12483436602))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171985) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 129207314784459) (lf 7315742797)) (node (node (lf 1695879) (lf 139653010145376) (lf 1695879) (lf 1695879)) (lf 450611) (lf 132505178579145) (lf 62129789829200)) (node (lf 7969822186296669536392) (lf 8389107757) (lf 6510321741) (lf 3195149)) (node (lf 53328528793625) (lf 5167947843) (lf 1013430876934635680) (lf 1187845))) (node (node (node (lf 1122437) (lf 109961363914776) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 7315628109) (lf 139104127639725)) (node (lf 1812111379) (lf 32989107224596) (lf 6174687300) (lf 1085497268139327664)) (node (lf 120407194820755) (lf 69823216672815) (lf 1135028616763637916) (lf 3211553)) (node (lf 3615787041520735256611) (lf 113812943986883) (lf 1892455) (lf 15436128358))) (node (node (node (lf 13490135177) (lf 136351656640566) (lf 13490135177) (lf 13490135177)) (lf 4228259887) (lf 6375989323) (lf 69826572574799)) (node (lf 204821) (lf 66524279136281) (lf 14564270233) (lf 8389361724)) (node (lf 10537361557) (lf 140200551833775) (lf 15101321375) (lf 3162431)) (node (lf 11745419427) (lf 40136872591368) (lf 16175145191) (lf 10201653272))) (node (node (node (lf 1679517) (lf 131954818023496) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 1712209) (lf 140203907735727)) (node (lf 10671546515) (lf 279256166205636634) (lf 122610379350219) (lf 17114710238)) (node (lf 4228112407) (lf 1597507) (lf 53332622934048) (lf 3277151)) (node (lf 15637880997) (lf 8560262142083443769540) (lf 495455339820105770) (lf 16643981319)))) (node (node (node (node (lf 1204359) (lf 15704342545) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 129207314768067) (lf 8389533805)) (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 8855378520966094717072) (lf 132507192107217)) (node (lf 32437539397651) (lf 12685107357) (lf 68725987057693) (lf 3326221)) (node (lf 10805829789) (lf 598085) (lf 811043) (lf 10201636888))) (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 15906480331) (lf 1135039063399415980)) (node (lf 5570256915) (lf 279253966913945622) (lf 14967054535) (lf 6577340466)) (node (lf 981871590655615122) (lf 12819325103) (lf 69825498701915) (lf 3162411)) (node (lf 93469629776035) (lf 127007486189767) (lf 56631426072614) (lf 16107217008))) (node (node (node (lf 630801) (lf 119859250413626) (lf 630801) (lf 630801)) (lf 7449468971) (lf 7449862223) (lf 69826438324271)) (node (lf 85772108734596) (lf 12416639129) (lf 136904298930329) (lf 16980484285)) (node (lf 14832378013) (lf 12819341489) (lf 17114587355) (lf 3211591)) (node (lf 15503581351) (lf 110514274869385) (lf 136905372803273) (lf 12483354682))) (node (node (node (lf 385041) (lf 123159932829786) (lf 385041) (lf 385041)) (lf 1450033) (lf 62127843418185) (lf 140203773485263)) (node (lf 1253401) (lf 105015911211163) (lf 122060556427466) (lf 140203706269886)) (node (lf 10805829783) (lf 6644342851) (lf 123710025212121) (lf 3309933)) (node (lf 1044936280432230564) (lf 8560262142083443769480) (lf 131407546245323) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 16643981329) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 5167996997) (lf 68727060930605)) (node (node (lf 401425) (lf 138554169589866) (lf 401425) (lf 401425)) (lf 3422855189) (lf 745555) (lf 132507057856721)) (node (lf 10404224882845128286226) (lf 16980091053) (lf 123709890977997) (lf 3260687)) (node (lf 15100813469) (lf 109964384813188) (lf 7181459523) (lf 12483338298))) (node (node (node (lf 581639) (lf 139648178307096) (lf 581639) (lf 581639)) (lf 12685025453) (lf 14832738501) (lf 1957999)) (node (lf 84672462880915) (lf 104465954168998) (lf 14899937430) (lf 16712016089)) (node (lf 6241361947) (lf 12819292319) (lf 69825364451407) (lf 3178801)) (node (lf 11611185315) (lf 15503777987) (lf 130857454854342) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 131953878499386) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4058562945784431853606) (lf 16040730831) (lf 132507192090855)) (node (lf 10256524826167014998022) (lf 136901614297241) (lf 52233044189259) (lf 2089087)) (node (lf 8117414157133615939732) (lf 12685090977) (lf 17114587343) (lf 3195211)) (node (lf 127005875298467) (lf 128107668906183) (lf 1117024664621465800) (lf 15033171975))) (node (node (node (lf 647199) (lf 136354072559706) (lf 647199) (lf 647199)) (lf 132503030849709) (lf 101553901283135817486237712) (lf 9372026984762366017742)) (node (lf 252219172996694024) (lf 103366643761306) (lf 122060489179290) (lf 3219847)) (node (lf 12819095707) (lf 3615931174303144902723) (lf 123709890961569) (lf 3309935)) (node (lf 1044936280432214152) (lf 58829979607107) (lf 130857723322538) (lf 12214255633)))) (node (node (node (node (lf 73733) (lf 17046683665) (lf 73733) (lf 73733)) (lf 3020251173) (lf 6241787981) (lf 139104396091627)) (node (node (lf 1450129) (lf 139654083887216) (lf 1450129) (lf 1450129)) (lf 32989107339300) (lf 6107586579) (lf 1085498367919587504)) (node (lf 102814874558611) (lf 34638576148511) (lf 139103053766813) (lf 3227927)) (node (lf 2617548835) (lf 56629748359235) (lf 7248560196) (lf 14630821978))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 1695823) (lf 62129856929839)) (node (lf 1946329107) (lf 104465886920854) (lf 15101272265) (lf 2072701)) (node (lf 4093878293) (lf 105015911309487) (lf 123710025195727) (lf 3277113)) (node (lf 56628540137507) (lf 44535120453701) (lf 1071984270166769830) (lf 1187847))) (node (node (node (lf 1286277) (lf 119860189937736) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 14966972615) (lf 140203907735783)) (node (lf 10268893331) (lf 16711622809) (lf 423388948615282762) (lf 8523595838)) (node (lf 6375612447) (lf 104466222612640) (lf 53332690051153) (lf 3211601)) (node (lf 12416508069) (lf 128107668906181) (lf 59930565173291) (lf 15704342535))) (node (node (node (lf 1433745) (lf 128657893703776) (lf 1433745) (lf 1433745)) (lf 1450157) (lf 123709085573321) (lf 9372026984762097385646)) (node (lf 119307280507017) (lf 4094124061) (lf 6241869901) (lf 3178761)) (node (lf 14966841503) (lf 111063963566275) (lf 8302034753247350751392) (lf 1105925)) (node (lf 58827831861283) (lf 120410416455883) (lf 1941613) (lf 13422362641))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229e096800900d5 0x17d2454c0e50971 0x1c4c03d48ab86f6 0x1bd43be8712915b) (w 0x704457c00700f6 0x10241bf48b1837e 0x22d61c788609167 0x1b7245bc3b10969)) (q (w 0x189403548b98642 0x1dec3ae48bb8c4e 0x1dec38248bd8e22 0x1c45fc0570de2) (w 0x17ea461c0c91183 0x1bc400348c5881e 0x232631c85ac918f 0x15c465c6f70e0d))) (q (q (w 0x6ba467c713119b 0x10bc03548d184ce 0x234e2fb85fd047e 0x1aa46ac3151175) (w 0x6d445f48d78a3a 0xcc417948bf800e 0x236e09584f091b3 0x1b9a46ec0c71055)) (q (w 0x81c17a48df8cca 0x238e21784f491c3 0x23a472c58b0bd9 0x18142f248e784d6) (w 0x172c2de48e98b16 0x18042f348eb8396 0x118447348ed8b16 0x1bd42c6800691cf)))) (q (q (q (w 0x125c35746f78dee 0x23c62c485a091df 0x1a92479c38f0b45 0x164435748f58cbe) (w 0x1d463bc875091ef 0x23e601180210545 0x168a395c7790e55 0x23ee01280230b12)) (q (w 0x1b1a47ec3a10b55 0x153c25e48ff89fa 0x240e32086dc9203 0x7d2482c31700d5) (w 0x13da483c2db050a 0xa141b24909881e 0x24362a884bc9217 0x1b7a487c52f0dbd))) (q (q (w 0x74415d49118a56 0x245632f86e89227 0x245e2a6840d09ed 0x246629f840d09e5) (w 0xbca48dc28506c5 0x1df4390491d8622 0x1ec08c87130e43 0x1b7c22786dc923f)) (q (w 0x248e1d884ba9243 0x12da492c62b00d5 0x14ac36d49278a7a 0x24ae22286da9253) (w 0x16aa496c5330ad6 0x99c047492f873a 0x24ce1d885b69263 0x155c49ac6730dcd))))) (q (q (q (q (w 0x24e60e885b8926f 0x16b249dc32d0571 0x16ba49ec5890c82 0x16242d5493f8b12) (w 0x24924a1c6411283 0x18a435349258c52 0x251e47d87a4928b 0x1b6a4a4c5330dc1)) (q (w 0x4ac17c494b8ca2 0x253e295856a929b 0x11cc1e5495188e6 0x25561ce84bc92a7) (w 0x1b0a4abc2870545 0xa1c47c49598c1e 0x256e35684aa91f3 0xb9a4aec4730ad5))) (q (q (w 0x1bf438d495f8602 0x9e41ad46fd80f6 0x24ae221892a8e37 0x1d224b0c60f0d89) (w 0x1ec19587170eea 0x258e30287a88e93 0x16da4b2c1bb0b81 0x66408449678cc2)) (q (w 0x23e616288f892d3 0x1b6a4b5c28506b9 0xebc2db496d8c6e 0x25c6266858492df) (w 0x1baa4b4c2d912d1 0x120435249738672 0x147c46b49758cca 0x5bc0bd836091af)))) (q (q (q (w 0x12dc1e884bc92ef 0x2d428f812c87a3 0x25e627b84ef097a 0x28440484c10b09) (w 0x198c352497b813a 0x25fe21b839892fb 0x10ec03585230c65 0x259e1dc89669303)) (q (w 0x1b9c375833d11cd 0x65c29185809307 0x261e16682b6930b 0x262633181d50b71) (w 0x7d2482c3191209 0x2636166898b83a2 0x263e1bd842b0731 0x23023aac77b0ea9))) (q (q (w 0x44408a83f707ea 0x7ec0ff84e109be 0x1c643b4877683f7 0x167a3bbc07b0caa) (w 0x180c3614991871e 0x265630289909327 0x31c15049978b16 0x266e19c83629333)) (q (w 0x1fe24cec6a71029 0x1814361499f9336 0x231e37988c69343 0x204425f89971001) (w 0x14243614997903a 0x265c4d2c8091347 0x265e40e88110c0a 0x20024d3c0c70951)))))) (q (q (q (q (q (w 0x2741b049a99322 0xf5c4bc49ab813e 0xa8c0dd81b103e2 0x1fd406382c3055a) (w 0x26441f98801098e 0x27c04d807d0bca 0x1ff414488ef100a 0x20324d6c7f90b16)) (q (w 0x180440a865f0b56 0x12f41ce89ad0b16 0x1b9c16282af01a2 0xa2447788050a9e) (w 0xccc19c87fd0ff2 0x162c40c86dd1042 0x153c40249ad863a 0x1b9c3fe828911de))) (q (q (w 0x17144d449af8666 0x205435186a50bfe 0x2084325863b101a 0x162c050809f135e) (w 0x26ac35889ad0c6e 0x20124d5c811132e 0x26b637284f111de 0xa8406382d90fe9)) (q (w 0x26b44d8c3630582 0x27c04e82e7021a 0x26c24d6c2890b16 0x27c04e89ad063a) (w 0x26bc37449ad8512 0x15a4d6c58b135a 0x181c37989af8e0a 0x6d4003859f0de2)))) (q (q (q (w 0x126425280c90366 0x1abc150829f0936 0x14ac27846f18b16 0x23bc08688050dbe) (w 0xa24408858b05ce 0xb041b1831d1042 0x1ff414489ad0de2 0x26ac17d86d10622)) (q (w 0x1e1c04f809d0122 0x1bc64cb88110f7e 0x23d24cbc5cd0b6d 0x22c247ac0a1013e) (w 0x1e1c04880d301aa 0x34425e49ab8f7e 0x26c619c86e8935b 0x267a4d9c0c30541))) (q (q (w 0x267e04f809d058a 0x17b42f3841b07f1 0x26d614382ae8837 0xd6a4dbc2870561) (w 0x233c03d49b985f6 0x26ee16089b6919f 0x167a37ac77d0de9 0x26fe2c589bd8c02)) (q (w 0x24405e80c51181 0x1b124e0c7bf0f0e 0x18044ce49c38c0a 0x2676050809f0bfe) (w 0x162c30383910b3d 0x126424d88c0938b 0x12ac4e4c50b138f 0x273630286c89397))))) (q (q (q (q (w 0x167a4e7c52b09dd 0x192c2d6438d871a 0x26c0e881ec93a3 0x11cc34649d3813e) (w 0x275e239868693ab 0x254a4ecc28f055d 0x192c2d54953871e 0x277620984f693b7)) (q (w 0x23b24efc58b0b41 0x75c2de41fb83f6 0x278e16a82ba93c3 0x1b6a4f2c31d0dbd) (w 0x18dc2d549e78c76 0x27ae1c784a693d3 0x27c32c861f0d45 0xbec36349ed8142))) (q (q (w 0x14a429e852693df 0x422293c05d00b2 0x17d440849f181ca 0x1b6c1f985e10c6e) (w 0x125c29584df0d5e 0x39416781088bc3 0x1fd24f9c09d0136 0x27d627c89f3134e)) (q (w 0x178436989e506c1 0x14ac27c809f013a 0xa1c29e88050a4e 0x125c2b789f50ff2) (w 0x15be410853d100a 0x20622f0c2870d5d 0x11cc2b249f58d62 0x27e606382a293ef)))) (q (q (q (w 0x17d24fdc5ff0b3d 0x190436d49fd8bfe 0x1b344b685f493ff 0x139c29589e71022) (w 0x15bc02e80590a4a 0x1a92500c8210a4e 0x15a501c0a1013e 0x2644256822b0272)) (q (w 0x162c4e2838f11e6 0x1c1450185c51002 0x57403d87110de6 0x1934325880d0ace) (w 0x1b6c36f863704aa 0x13e43df87870122 0x1a8a09cc8111042 0x28404f86f392da))) (q (q (w 0x280440a81390c3e 0x14ac410856f1012 0x153c29241398a4e 0x17402c81390a8a) (w 0x149e31b86e88273 0x15be04f809d1335 0xd8a382c32d0ff9 0xc04363499b863a)) (q (w 0x207427c89589403 0x281e33f85f4940b 0x1b0c31b85ff0d45 0x282e2ff86c29413) (w 0x196440685911021 0x19643514a0d8cbe 0x27643fe4a0f9022 0x284627c86c693b3))))))) (q (q (q (q (q (q (w 0x2772509c0d1055d 0x1b7a4eec0170256 0x192c36d4a158642 0x1dd4394818a942f) (w 0x149250cc07b0e2e 0x267a50dc05900ba 0x1c5403d499f8582 0x287630089de8e2b)) (q (w 0x200450fc49713d5 0x201427c8a1b097e 0x288631b86dc9437 0x181435086571021) (w 0x288e050809f0bfe 0x2042512c5890d5d 0x18dc32586a30c3e 0x1b9a513c0a1013e))) (q (q (w 0x16142924a298cbe 0x27402c805d1436 0x276250dc1390142 0x1bac4cf831d0666) (w 0x3b405a82f293b3 0x1b723e1c07d0f86 0xe3c1e24a2b863a 0x2004517c473145b)) (q (w 0xe3c2564a318762 0x28d631b85f69467 0x264251bc1bb130d 0x28ee2c48a398c1e) (w 0x12f251ec6690dcd 0x28fe00b83b701da 0xd92520c39d1459 0x27c04e86d1059a)))) (q (q (q (w 0x291606384ac9487 0x1b9a521ca431409 0x250c410858913d2 0x28c409c880d073a) (w 0x281428c8809073a 0xc741b04a319436 0xb1414382af148f 0x28c425e80d10da2)) (q (w 0x281409c809f013a 0x1f0a502ca430ff2 0x1ff4188835b0202 0x1fe404f809d0642) (w 0xe744d64101863a 0xce43fc85ab13b2 0x283437386370dd6 0x4e451486e7101a))) (q (q (w 0xd823e1ca05102a 0x28ac04f809d0da2 0x20524d6c7c31042 0x1f0c4108a05144e) (w 0x1bc24d6c80d135a 0x26b42e28a030cae 0x1ad409c84b509a6 0x286c28c8a05102a)) (q (w 0x16c435349ad81ca 0x28404f86cd0d46 0x280e513894093b3 0xe744ec880d1042) (w 0x1f0c5028815135a 0x280e501880c935b 0x1f0c4108a05102a 0x195c3514a0d873a))))) (q (q (q (q (w 0x28404f86cd0de2 0x26b425e84b7141a 0x26b650288150272 0x20541ce89d91405) (w 0x27663e18821140a 0x20344108a270db9 0x276425a84bd0202 0x20543e188210272)) (q (w 0x18dc4b24a03940a 0xb1436e82b312cb 0x12f406881011406 0x26b43fc89d9096a) (w 0x4063e188210272 0x284a159c13b0acd 0x291c36e49ad863a 0xbec351863713b3))) (q (q (w 0x27436186c70bfe 0x205427c80a1013e 0x1f0c410881d140a 0x17429441018202) (w 0x15744bd405d80b2 0x40440c813900ba 0x17608088190d62 0x1dca080c289053d)) (q (w 0xdec20947738ef6 0x1c463bd87108f87 0x25ee2c4858b1111 0x1baa501c17b0979) (w 0xd261a48a058ab2 0x283614482871071 0x199c518c33b0dd1 0x199c1a186e89487)))) (q (q (q (w 0x24c601e8930948f 0x1232524c5891321 0x38415c4a4b886a 0x180c3434a4d866e) (w 0x29462398639149f 0x294e290852300d5 0xace28782b30d8d 0xb9a52ac1d7057d)) (q (w 0x261a52bc28f0642 0x74415b4a5983a2 0x18b4034862e94b7 0xbc40a488d28c5b) (w 0x16242d6462f85f2 0x297624586a491a7 0x23b252fc5d50d79 0x4a40c04a6183f2))) (q (q (w 0x5140cd4a638326 0xe744a14a6582da 0x29a627e895894cf 0x12e2535c52b0969) (w 0x85c1784a6d8752 0x29c629786da94df 0x22f623b88bd00f5 0x29ce2ea84c50d79)) (q (w 0x1bba53ac17505e5 0x6b41784a778cd2 0x29ee0c1835a94f3 0x33253ec1ab0371) (w 0x1af253fc0b3028e 0xa82540c5d509a2 0xbc2541c2fb0172 0x9141564a85842a)))))) (q (q (q (q (q (w 0x73c2de4a87848e 0x15c46587389513 0x1bd400348cb84e2 0x265a545c7010deb) (w 0x65c1b049978762 0x1a7c21a86a4951b 0x15ee2bd86a6951f 0x167a548c6030d89)) (q (w 0x1da43864a938d52 0x504150470d80ae 0x2a5e18486c7152b 0x30e06183090541) (w 0xca454cc5350dbd 0x95412982ac9537 0xc1c2868056953b 0x2a7e36286c30612))) (q (q (w 0x2a8628783090d8d 0x1baa551c1830ad9 0x1c4403d4aa58a8a 0x2a9e10782f08e23) (w 0x2aa6310862300d5 0xbca555c4890b05 0x182c02b4aad82f2 0x1df43838a9f0c1a)) (q (w 0x2a84326807b0e26 0x1c4e0a2835e8e0f 0xf9a54fc0470215 0x17d21f3c3b1097e) (w 0x1a1a557c40d0cd6 0x6ec1564ab1883e 0x1a7c22b86a69567 0x118c22a86a4956b)))) (q (q (q (w 0x2ae60ca8364956f 0x170255dc19706c9 0x11c0844abd8772 0x263e016898e957f) (w 0x29fa3e1c42b0f85 0x2745324a7f8052 0x6e601581b894cb 0xe521cdc02d0735)) (q (w 0xb41cc4395805a 0x76e01e81da8733 0x3b2067c029019d 0xfc47340ed8076) (w 0x66e04e819a91cf 0x332024c0390091 0x28424740cd8052 0x12460508490891f))) (q (q (w 0x1252246c0a10919 0xb41cb44958142 0xeee01f83ba872f 0x25fa249c0a10925) (w 0x284525497f805a 0x29f61188a7c9497 0x11da022c01f0089 0x26423c44778132)) (q (w 0x7e00f804288f3 0xe92021c09908e9 0xdc1d143a5806e 0x70e01a81c28747) (w 0x3620e2c0350389 0x25c13840d98066 0x63604a818c84e3 0x9ca0c5c0950315))))) (q (q (q (q (w 0xcc06b4273812e 0x11d61678a4c81af 0x260a526c2df1501 0x4c51f4983807e) (w 0x22c601a88b0947f 0x1a540c58b11dd 0x1bec00346f98df2 0x1bee3858056800f)) (q (w 0x15a384c70900ad 0x1c5c03d40578e1e 0x1ee38c807a8e17 0x1d1a387c77b0e5d) (w 0x1df439847178ef6 0x1cbe3be87568e33 0x1c0a398c77d0ec5 0x1de438f47038ef2))) (q (q (w 0x1be63bc86f88e3f 0x1c2a37dc7750df5 0x1da43ad470b8eea 0x1e3b480068e8f) (w 0x1cf203dc76900f5 0x1d3402b473d8e9a 0xee01d801a80af 0x6a043c0870035)) (q (w 0xbc00d474d8efe 0xe601c801a805f 0x6a01ec03d0035 0x20c00d403f807e) (w 0x216042801a8107 0x6a3abc7c10035 0x1f3c00d475b8faa 0x1da63ee801a8ec7)))) (q (q (q (w 0x6a3bac7c70035 0x1f8400d47798fa6 0x1df63f8801a8ef7 0x6a3bfc7e90035) (w 0x1fb400d47c18fb2 0x1f2e3e5801a8f8f 0x23a00dc7e50035 0x44047400f801e)) (q (w 0x4e009808e8023 0x112047c783011d 0xc400f40458062 0x1160498044803f) (w 0x12200fc093003d 0xac53e4049804e 0x1d3600e874c8f07 0xe2017c781005d))) (q (q (w 0x1e243ab4039804e 0x23e3c5808e8eaf 0x1d6a3e7c32d1239 0x1e5c3b1475b8f3e) (w 0x1da63d387688ec7 0x1de23bac78f0ee9 0x1eac3bd47798f36 0x1df63dd877c8ef7)) (q (w 0x1f023bfc7b30efd 0x1edc3e3479f8f46 0x1f063c987ca8f6f 0x17f200dc7af0035) (w 0xdfa3e3c5f5046a 0x1f1c31a47cb881e 0xf42e047d38bea 0x19c09647d5807e)))))))) (q (q (q (q (q (q (q (w 0x1f7611785f68fb3 0x156a3f0c0e90571 0x181444947e58112 0x162c2cf47e98c1e) (w 0x167a3f8c77b0fdb 0x29f64bd891d8c0a 0x4b2560c7ed1131 0x18e42f24ac382f2)) (q (w 0x21144f38842958b 0x181444c4ac7942a 0x21ca560cac11593 0x2742565c87f09fa) (w 0xec25c49d18b22 0x1f1c10c4acd807e 0x2b3e046845b0bfa 0x228a568caa90be9))) (q (q (w 0x2b4e4238859142a 0x66a56ac1d50b81 0x18144214ad782e6 0x11c423588ce95b3) (w 0x2b7610b862e95b7 0x2b7e2ab85590025 0x2b8644184fd10ed 0x129a571c28f0559)) (q (w 0x2b9e2838ae58722 0x1ca60c586fb0e51 0x1aba38fc71f0e29 0x19a44394ae98512) (w 0x2bae2c4858b10e2 0x4c00780110eb5 0x2542b54805900a 0x4544604aed8132)))) (q (q (q (w 0xc9419188ce95df 0x2bce229848c95e3 0x12a257ac321055d 0x2be60638af789f6) (w 0xd8257dc0e50571 0x11b42b24afd8306 0x2c0624e86ae95ff 0x1a8a581c0e5096d)) (q (w 0x1f6c4674b058506 0x15c3b84b079016 0x127c37c4b098c3a 0x27562ff89d49617) (w 0x2c3624b84fb13d5 0x231a57fc50715fd 0x269a587c4990936 0x2c4e27d8b11892e))) (q (q (w 0x2c5607282cf0571 0x22e258bc6b110ed 0x12942d14b198c82 0x2332252c2a30d52) (w 0x1a2a58dc50b0a0e 0x19044404b1d84de 0x18ec45c4b1f90fa 0x2c8e32b85b69643)) (q (w 0x24a2572c4ff15c9 0x93c48f4b258c6e 0x2c9e30385e6923f 0xf257ecafd0ad1) (w 0xd82594c013001e 0x3241504b2b82e6 0x17da596c28905fe 0x31c5194b2f841a))))) (q (q (q (q (w 0x2cce1c785a49663 0x35a59ac92b0ac9 0x1c7e1578a9d0e3e 0xe1624c8385094d) (w 0x2cde24d80c10951 0x26bc58d83850df2 0x2ce63888715115a 0x26bc58d83910959)) (q (w 0xb9a59dc711115a 0x1b5427882fb021a 0x2c3c1c889ae967b 0x1aba59fc4a9095a) (w 0x162c44a436f86de 0x2d0e1c784aa9683 0x2d160eb83b91651 0x8625a3c39d1281))) (q (q (w 0x126c37a4b49835a 0x2c6c4d38b4b8932 0x220431d887e969b 0x2d46325887e969f) (w 0x170237bc58f0ded 0xec425e4b538762 0x2d5e2e2893296ab 0x1bd25acc72f1159)) (q (w 0x31405e89af070a 0x2f45a584a8817b 0x2f638888ad1636 0x1bd2062c38f078d) (w 0xe441c489af017e 0x2c6c5a584a9094e 0xf1205fc711115a 0x14cc59a4385873a)))) (q (q (q (w 0x2d6e2848a00966b 0x1af25aec1b31695 0x3241524b5f8b9e 0x178e2f1820296c3) (w 0x41a5b1cb5b110d 0x177c1014b6581ca 0x1434394856a8bbf 0x2d9e2998b351256)) (q (w 0x22325b4c4690ad5 0xa0c3534b6b8c96 0x23345b388ac96db 0x23e647c879096cf) (w 0x3da5b7c0110efd 0x4625b8c16702ba 0x1b7a0b0c1610156 0x123226cc2e709b2))) (q (q (w 0x186c3624b738852 0x2bd2181c30316eb 0x11341e44af5851e 0xc8c4564b779256) (w 0x2542b64b79864a 0x7e42fb4b7b8132 0xa2417f89b296fb 0x2dfe1e487fe9367)) (q (w 0x8841278b1b1159 0x2a525c0c2eb05ce 0xbfc1504a9585fe 0x1c2c3b3853a9707) (w 0x3040b2891e8a77 0xa2415082e705ca 0x247e1448a948ecf 0x13d254ac1d90b81)))))) (q (q (q (q (q (w 0x104a5c2c4ef02f2 0xf341ca4b8788b2 0x2b0c27a439586f2 0x2e2e26288b69713) (w 0xe8a5c6cb4b0d5d 0x6ec49e4b8f8e9e 0x2e4e18089609723 0x1a3256dc09915b5)) (q (w 0x6942ef4b9584e2 0x177e24b84a6834b 0x2e5e23884250d0d 0x2940558b810951) (w 0xa3c157871f0936 0x2e062848958814b 0x1b1a5ccc6170d89 0x1b72182c50f060a))) (q (q (w 0x12fc45b4b9b8c92 0x2e7e06384aa973b 0x66416784c313e1 0xa2417f8b6093e3) (w 0x2e8602b876096c3 0x14f42c04ba38086 0x18ec36e4ba58a32 0x2740508584974f)) (q (w 0x4b405a89269753 0x14645d284f10326 0x4e42c34bab930a 0x4e65d4809d0142) (w 0x2e6a5d4c38f137d 0x1742c14bad8646 0x1a2a5d7c09d0142 0x2ca25d8c099012e)))) (q (q (q (w 0x10a5d9c5470a86 0x30437b4bb58eba 0x2ee6358889c976f 0x1b6c4f386411111) (w 0x161c22a848e9777 0x31c5a14bbd8b02 0x2f06228848e977f 0x2f0e17285dd0db9)) (q (w 0x2f160d0821f0405 0x1c9c06c818d01e5 0x14f45d540d98e3a 0x2eae24b84e0831b) (w 0x161a5e3c28306c1 0x14dc36d4bc98912 0x24c1e587fe9797 0x195c2dc4bcd8132))) (q (q (w 0x2f4629b894a979f 0xea5e9c1990215 0x23225eac0110026 0xa3415048c98b22) (w 0xb540f94bd78176 0x9441584bd983a2 0x5ac4564bdb855e 0x3b25efc44b17bb)) (q (w 0xc041504be182ea 0x2f9606a88b097c7 0x167a5f3c2511279 0x16243078687077e) (w 0x23345ef43bf8c82 0x112c1b483a297d3 0x2ec437e87530b3e 0x2f9c0b585890c1e))))) (q (q (q (q (w 0x112c1df80370dba 0x2fa21dfc6410db6 0xefc2d54be7806e 0x1aba1dfc5890c82) (w 0x2dd25f4c58f0516 0x6cc45f4b75860e 0x554216806a917f 0x1e7a5f5c4f109ee)) (q (w 0x2fb64048011001e 0x8025f7c6ab053d 0xbe25f8c24b0346 0x277a5f9c2f30466) (w 0x3840814bf5836a 0x38601480270322 0x23025fbc45b09e9 0x1baa5fcc3910712))) (q (q (w 0x19a43744bfb8666 0x2ffe30f85f497fb 0x2f4a600c3bf0ed1 0x1aa42554c03899e) (w 0x301e600801a980b 0x2d96014802716c9 0x15642ab833b011d 0x126445f4c098dd2)) (q (w 0x163c4634c0b8936 0xa140fb4c0d8b1a 0xd8a607c0270056 0x16742564c118332) (w 0x166c2554c138546 0x305e25086ae982b 0x17da60cc33d1409 0x2f9c4a04c1b842a)))) (q (q (q (w 0x1b7436d8769064e 0x7400486370cae 0x30763c4800d0016 0x307e1938a9d0db9) (w 0x308e4668c21915a 0xaf2612c5f105e9 0x27c2613c1cd066a 0xc0436249f1804e)) (q (w 0x160c2668bc09853 0x9b25e0c1990b02 0xca44564c2b84f2 0x30be2a7875a985b) (w 0x30c632385330db5 0x2522619c4c7096d 0x125c2544c358c8e 0x13e428c875b186f))) (q (q (w 0x30e6006800b0012 0x2a6261dc2c91331 0x125c3ad4a99864a 0x34005800909ee) (w 0x1e5c453828f11ee 0x1e4c3c5805f0666 0x243b4845d08c6 0x19cc006800b0f56)) (q (w 0x23c337806300c2 0x1e2e04784630dd6 0xccc453c31105e1 0x2424b8c2e987b) (w 0x30be375800d0016 0x2400588f70ed1 0x1eac6178287001a 0x1e2c19d86750ce2))))))) (q (q (q (q (q (q (w 0x31c5f1478b8f26 0x30fe17d86d4985f 0x310619e854b0dd5 0x4a427b85f305f1) (w 0x1e2e60c878a8be7 0x162c3574c438dce 0x3022623c7ab188b 0xfe23c5cc430f16)) (q (w 0x2d6c3d14c0986d6 0x300c3d94c438f2e 0xb0416182c50f1e 0x2f4a601c029004e) (w 0x1d9a5e9c029004e 0x285449084d9123e 0x1e243c08a010dba 0x300c1808321051e))) (q (q (w 0x130c5e944d98f76 0x1e4c26c8c429807 0x1eda26cc7970f16 0x3426c8c438d62) (w 0x2e3226cc0090016 0x2a7406988ad0dee 0xabc156819f02d2 0xa8c50a86dd1242)) (q (w 0xa3c3c48781003a 0x1eec06382c70642 0x3400580090efe 0x1b7449080a4971b) (w 0x1e243c0801d1532 0x284c0814c498642 0x31243d1819905b2 0x1dfc5c682c50f1e)))) (q (q (q (w 0x1e5c147832109b2 0x9c006800b0012 0x1e4c3c587bb0052 0x284e188835e89b3) (w 0x11cc3bc83ad07d1 0x60c07e856d08ce 0x103427784f91426 0x86c047801b0a9a)) (q (w 0x5d412c8285025e 0x6ec17982f103da 0x34415782b1063a 0x3400580090056) (w 0x18402f802d004e 0xc443c982c5050e 0xb6460187a309b2 0x171c19781da81fb))) (q (q (w 0xa14607896b03da 0xc44013800b0056 0x25442324b8d89b2 0x19ac2d9879b092a) (w 0x23c0ed840d0b9a 0xbc409782610436 0x6ec156831d05e6 0x18c01581ed03ee)) (q (w 0x1e4c030805f004e 0x6c3d184d90622 0x340058009171a 0x1de41d783ea80c7) (w 0x17fc346846708e6 0x7840ed866b0bea 0x9c006800b0012 0x17d21d7c26f005a))))) (q (q (q (q (w 0x1734335879b13aa 0x125426385d6892b 0x4bc20683af03e6 0xbcc178821b011e) (w 0x18c137835304f2 0x40c08381830322 0xa4013802b01fa 0xa1c35a806100be)) (q (w 0x13641888793058a 0x2e3400d8c030f46 0x34005800905b2 0x1862cd86ae8053) (w 0x18e18586fb0e85 0x269c25581430846 0x3f60638789003a 0xebe022813b01f1))) (q (q (w 0x1be438083910e12 0x126c5a589910b3e 0x17fc07e86a90932 0x30e411481b30daa) (w 0x7406389990546 0x343db87890f02 0x95a24ac0090016 0x6841938a87153a)) (q (w 0x745878711033e 0x11212bc7890f02 0x16ce2b680f908e6 0x1d042d981890615) (w 0x8a459a82570dfe 0x141c03145b39536 0x8a407e85b30a16 0x7406389990546)))) (q (q (q (w 0x18e16282870f12 0x138418e810d05e5 0x1e8a07ec52f0dbe 0xa1c170849500c6) (w 0x343db8311058a 0x269a031c0090016 0x1d6c24b849589f2 0x16ce004800d0016)) (q (w 0x16cc36a861f188d 0x2c004875b092e 0xebc4d74951801a 0x6cc5a58b0f0e02) (w 0x2fd42d089c50542 0x1eac2c586af1322 0x7436a85ff0c3e 0xebe06387890f02))) (q (q (w 0x15b407c83c308ed 0x1d7418580530276 0x2cd411482570e82 0x12a425682a31536) (w 0x13e428c87a31332 0x1ebc0638951075e 0xc44014877500c6 0x3400580090f6e)) (q (w 0x1364170878b0f76 0xa63c982c5050e 0x69c156824d0409 0x168c1c188c7037e) (w 0x1e0400e80a9053a 0x18e2c4870f050e 0x2b41578bdb1859 0x741d0839f118e)))))) (q (q (q (q (q (w 0x16741e287890f02 0x1abc03182a30366 0x119c2e387690b12 0x1dec60e86a30d3e) (w 0x186430289af119a 0x1b0c5ba83090bfe 0x2c00e80090d8e 0xb141438789001a)) (q (w 0x244ac801a80c7 0x308a054c00d0016 0x2a6c59a83070c32 0x7436386c31542) (w 0xb1414387890f02 0x9a42da81da84af 0x122c0f88a5d07d6 0x1e8c03187790ba6))) (q (q (w 0xac054828504ae 0x9c006800b0012 0x1e2c3dd8793005a 0x18e01484d905c2) (w 0x9c24584bf07e1 0x14243d140a9805a 0x2a62e980a904af 0x30021d7c2d917a5)) (q (w 0x2c00483ed0762 0xf160168027001a 0x12fc1e285cd1801 0x24054801b04ae) (w 0xaba054c00d0016 0x2e6206ac32901aa 0x2c3c25543c5860e 0xa8c1c789af0366)))) (q (q (q (w 0x1e0400e8511018e 0x30c5ba83ed8f12 0x2c00483af0eea 0x1e6c1628287001a) (w 0x130c3c740c38152 0x2dd428983ed075f 0xb14054879b050e 0x1eec01487930186)) (q (w 0x18c12b80630f16 0x108c36140298052 0xabc0b486de80c7 0x193438840a98652) (w 0x1eac30287f08187 0x5a6006800b0012 0x303a12bcb4b1159 0x1ebc16d83ed8ba2))) (q (q (w 0x130435e44d9877e 0x1b0c28487a30f27 0x172c607801b0c1e 0x34005800905b6) (w 0x1e2c3dd84d90f4e 0x1ecc62180290f66 0x3400580090052 0x3cc0c185808053)) (q (w 0x1e2e13282f889b3 0x14ea3d3c6f517bd 0x17f23d7c6df1242 0x112c2d547f1842a) (w 0x275625983e892a3 0x16fa543c9210e3d 0x11cc3454b8d839e 0x125c28084a89733))))) (q (q (q (q (w 0x300e493875a9803 0x264260ec5010d8d 0x11e2602c38f180a 0x126c35744798882) (w 0x1eea149c2931847 0xa343574c2d8672 0x3942618926988f 0x312e072893a9893)) (q (w 0x57c36f4c4d859e 0x118c2fa4c4f82ba 0x13345e94c5189de 0x27c64f8802897a7) (w 0x244f882c90ee9 0xa24f8c00d0016 0x192c3b44c5395f6 0x245c15d87ab03a2))) (q (q (w 0x1b74297875b01ca 0x1eec096808f0dbe 0xc7419c832d066a 0x17c006800b0012) (w 0x314c070c02901c2 0x1e8c164878f0582 0x172c5ec478f93e2 0x1eae01480270056)) (q (w 0x1e6c4f8ca3b1885 0x1da42e885d50036 0x34004800b0f56 0x6c49e8c2c97b3) (w 0xa4006800b0012 0x9c01581f30376 0x314e2ab86ea985b 0x3156206865b0be9)))) (q (q (q (w 0x310a62bc2c1181d 0x1da462b801b077e 0x2c0048a5b17b2 0x1e3c3d982c1001a) (w 0x24643ad4bd98052 0x1424280877b0f46 0xc0450089c309f2 0x4b404786b10f6e)) (q (w 0xcb419a83370f2e 0x1e3c3d9802900be 0x2f640058009001a 0x1ba4231808e8f1f) (w 0xce415b81cd0dd6 0x246601482c10f67 0xae448c817d0dd5 0xa43c787bb0672))) (q (q (w 0x3843d1478f8582 0xe0c2c685a281c3 0x246632586dc8707 0x3ac04785570ddd) (w 0x1eec2d682b90c6e 0x6c49e8589185a 0x74460781bb0ed2 0x2401581f3039a)) (q (w 0xa4013800d0016 0x1da44f8801a97b3 0x2c00487ab07da 0x129a1f6c79b001a) (w 0x1d6c24b87ab8a02 0x2c0048169122e 0x31c1d74169801a 0x125c29784ab0f46))))))))) (q (q (q (q (q (q (q (q (w 0x146407084d2875f 0x1edc1d7875b09e2 0x1eec36f852b02d2 0xcdc19c812d011e) (w 0x17c18e832d066a 0x3400580090052 0x23320b4c79b071e 0x4f447980d9036a)) (q (w 0x109c354849b189e 0x301425684ab01e6 0xaa43c4801d018e 0x3661c7878f0052) (w 0x157406c8aa50f75 0x344072877509a6 0xfb401481690572 0x1e6c006800b0012))) (q (q (w 0xebe19c8aa482d3 0x7841b143ed8052 0x3ac1f6819b13e3 0x17c19c82b9056e) (w 0x302c47943ed8052 0x12ac213850b0d52 0x740638c05095a 0x761c787890f02)) (q (w 0x12ac06884971805 0x2c00480c701b2 0x743d1838f001a 0x2d943ba83ed0f76) (w 0x2c004802902d2 0x763cd8bd9001a 0x36601480e115f5 0x362070c7b30051)))) (q (q (q (w 0xd8a06cc01d17a6 0xfa4047857304b6 0xae415b84b30a86 0x2794014802d004e) (w 0x14642d9402d8a56 0xcd4047847f0afa 0x30e426c408f8052 0x23c15c80d1018e)) (q (w 0x743c78029005a 0x34004800b0eea 0xada016c01d097e 0xb419b819313e2) (w 0xae2016c0d90052 0xce44b980e102fa 0xae2070c029011f 0x5a6014833701d6))) (q (q (w 0xa244cc81e11371 0xa415b8a130f2e 0x34004800b0eea 0x1da202fc05f0336) (w 0x174c2e6801b1206 0xb40b4805f063a 0x3400e878f01b2 0x3843dd800b0012)) (q (w 0x6c49e8768805b 0x7cc60781d10376 0x3400580090056 0xb4013c029004e) (w 0x243db80e10f76 0x6a015c00d0016 0x1734603402d877e 0x2c00480270ba6))))) (q (q (q (q (w 0x26015801d001a 0xa4004808f0f75 0x2e29c86de8013 0xa2006c3bb0979) (w 0x24e2004c009059a 0x1a3c2c1401d8b8e 0xa63368c1a804f 0x2d7a015c5d10d79)) (q (w 0xb3415e405f8996 0xa2c151408f8672 0xcb452d40d98366 0x195c2dd40e1859a) (w 0xe441c488be82d3 0x13660d181c487db 0x1f543b445b385d6 0x2f722ddc6370c82))) (q (q (w 0xa1c14f47818886 0x53c0cd4789858a 0x16ee00485ba8f1f 0x4b23cbc2310431) (w 0x1c04022479b8292 0x1ece00488d48f47 0x1aa3ddc0091175 0x2446b406b8012)) (q (w 0x22fe00489049177 0x260246ac0091249 0x2455448d78012 0x18be004862e920b) (w 0x1f52492c00914a5 0x2401f47d58012 0x26060048acc807f 0x21a01ec0090079)))) (q (q (q (w 0x2401d40878012 0x20e00480828077 0x2124dcc00915a1 0x2456e40858012) (w 0x284e0048b2893e3 0x2f52529c0091689 0x245d94aa98012 0x260048bea959b)) (q (w 0xab40d881bb03d9 0x1ff43fc8a0d0202 0x26c188834d0672 0x2b4617d831d013e) (w 0x44009800f0ee9 0x2fdc2784add8fea 0x22e44b282ac9653 0x16645f749658642))) (q (q (w 0xa4c14886f8968b 0x9401185a48523 0x2ece245858696cb 0x1f025e9c2850d4d) (w 0x1fe4008800f0026 0x2f6633a8a3097ab 0xe325eec33d0dd5 0x73c2dc438d8c32)) (q (w 0x22f25f7c5c717d7 0x2cd42b2816304aa 0xe441c78bab0dbe 0x2fde2978a71094e) (w 0x12d42de86631599 0x25fc566c0190b6e 0xec425f848b07ce 0x1a82601c7f90b8a)))))) (q (q (q (q (q (w 0x301e33185bf04b6 0x302e330854308c9 0x151c2bf816f0975 0x10e46038c0b17aa) (w 0x300c5668399131e 0x1fe41d884bf07ce 0x4ba0b7c48b0b8a 0x127458543e7828a)) (q (w 0x10ec0aa806a959b 0xd2c045867c9617 0x16643574c0384d6 0x2e6a605c297180f) (w 0x23443174b9b848e 0x17ea468c5ef047a 0x18042f24c0f842e 0x30b618c87ba9837))) (q (q (w 0xa8a61cc2850d3d 0x1b82621c5a30d56 0x1fe262bc3270c92 0x1c1614382890e0a) (w 0x31661b183330635 0x283a5d7c545175d 0x28404f85ff0c0a 0x316e09584f4941f)) (q (w 0x1b0a62ec5091325 0x2e8423b4c5f8a02 0x69e10281a69743 0x8162cf8c0b0b45) (w 0x1682605c6190d85 0x4ac17b4c618c0a 0x319656886e898c7 0x2082633c1430541)))) (q (q (q (w 0x70405e456f8ade 0x31ae0c3856698d3 0x256e4cc80c712b5 0x146450d49998592) (w 0x27429e857e9437 0xe3c4cc4c6d8142 0x130c25f87f51002 0x4e450d86d505f6)) (q (w 0x17040f185b69437 0x286e50d89f498df 0x3012638c04501f1 0x1fd44008c73818e) (w 0x17fc09c84c3097e 0x103c2774a1b9436 0x31de60a89f898eb 0x31e6221844f0d0d))) (q (q (w 0x163c28882291381 0x1b1436185a50b1a 0x27061c78991180a 0x201463dc60f18bd) (w 0x12fc5d98c6d102a 0x27403f807d0102 0x2ece50d881d00ba 0x20542c18b250d45)) (q (w 0x20044e085ff0c1e 0x28404f809d1766 0x208402e8a1b103a 0x1b7250dc7f5175e) (w 0xc9c36e4baf8ca6 0x332636c6491767 0x16408581090162 0x129a058c09d0136))))) (q (q (q (q (w 0x1b1a1c5c5110716 0x130c09c4c7d8a26 0xdf41dd41399436 0x7d40d481b89437) (w 0x6a40fa4c7f83ee 0x320604f809b03ee 0x2682641c613135d 0x170c5114c8589fa)) (q (w 0x159a643c60f102a 0x14cc5b44c8989f6 0x17fc2e789a896d3 0x190440a86a30d4a) (w 0x1624050809f0c6e 0x27451583629353 0x26a64d482db013e 0x268a549ca93094d))) (q (q (w 0x2034358881d190e 0x26a609c88091352 0x40a643c5890b3d 0xbec05c835b135a) (w 0x27404d87890546 0x1fe24d6c287013e 0x322e3828287162a 0x175c36e8a271039)) (q (w 0x7dc18e8509101a 0x6e415c84ad13a6 0x3344008015071e 0x39408184c70172) (w 0x16c02c82cf13e6 0x202404f809d0136 0x40a4f9c9a90272 0xc74068835b1506)))) (q (q (q (w 0x7b40dd82ad0562 0x27404d89ad0362 0x20641628c8b013e 0x27cc3fc82d91352) (w 0xb34196835a8563 0x31a24d6c09f013a 0x173440a880d186a 0x30140f888010ba6)) (q (w 0x31c0d881b50366 0x1b540dd85ff13f2 0x2443c3831d055a 0x20243df809f0136) (w 0xb2406a805d0272 0x27ce14389a91032 0x289e23586470d0d 0x26b43fc89f306c1))) (q (q (w 0x1fd404f809d0622 0x31b445649f38562 0xd843fc870501aa 0x143417d88cd135a) (w 0x1e1c30789590d8a 0x1efc04f809d0122 0xb2440e8b751542 0x26a440c81391012)) (q (w 0xa1c06a8c208e0b 0x26b446687f91507 0x1b1436182fb0a1a 0xb243df80910f0e) (w 0x308609c88091542 0xb243df80911505 0x1b7412888d29507 0x6cc0e14c698ca6))))))) (q (q (q (q (q (q (w 0xf0c1e085a30b5e 0x15ac36f847716e2 0x31a445681870a6a 0x296c17d880d168a) (w 0x1fe4166832d135a 0x23343b0872d1506 0x308430c80570e1a 0x1efc04887870e0a)) (q (w 0x27cc40e8b751542 0x202415887f50592 0xf0e4d488190272 0x6ec5bb80f11375) (w 0x24cc1ad85b91002 0xcac51186c505f6 0x1c3440a874b0b8e 0x143440686370c8e))) (q (q (w 0x2cd44a586db063a 0x1e42998921125a 0x2a845ba83c300ee 0x1e1c3fe89f3103a) (w 0x202404f809d0122 0x1de15887f50272 0x191c4c685c71029 0x285436d880d0ff2)) (q (w 0x27c04d85331296 0x22ba03cc1391012 0xe0c0ce8bad0176 0x6e440088150546) (w 0x274c2e685c70362 0x16c3c382cd131a 0x1efc04f809b0122 0xa2415887f50592)))) (q (q (q (w 0x206403b80791532 0x3c609c88091352 0x1c8439581610b65 0x14bc54e88ad0e2a) (w 0x285445c82af15c6 0x203407887f90642 0x2a6414487bf0122 0xac43fa82c91366)) (q (w 0x26a440c807700f2 0xbaa078c1391012 0x1c642d18161178a 0x26ac456836d0e42) (w 0x2b8c2978a9d0c96 0xc8450a88b9055e 0x26cc54c87bf0122 0x1e415887f50592))) (q (q (w 0x162435781391012 0x206403b828901e2 0xf5c50d40799352 0x6e425b84bd03ee) (w 0x13bc096801501d2 0x14ac297880509e2 0x1f402d80590102 0x202404f809b00fe)) (q (w 0x1b7a158c05d0272 0x27c04e82b11336 0x1e43fc82cd0b4e 0x1de03b82e101e2) (w 0x1b5203cc6ad13f1 0x17342de40f18622 0xf0e0dd82b18762 0x261a2d9c38107e1))))) (q (q (q (q (w 0x180434347058672 0x20444c6c473125b 0x18dc32f8669102a 0xf0c40081391012) (w 0x16824d4c0771042 0x17024d5c58f033e 0x11cc0dd89a91482 0x200409c8809102a)) (q (w 0x26a42dc85c70786 0x171c35243c38376 0x208432f80a1013e 0x183c4e049a980ee) (w 0x26b640e89a9102a 0x1b544088ad117f9 0x1744cf85ff0c02 0x1ff24ddc0771042))) (q (q (w 0xce419987f915c6 0x1a1c31b86e9063a 0x20844d6899f1376 0x205423983c300ee) (w 0xf0e09c88091352 0xb6c64081b903ed 0x27c04d805b0b96 0x16ca1e1c3c31032)) (q (w 0x2054300859f0de2 0x20442c585cd11ea 0x1dc41080a10136 0x20022d9c3c31002) (w 0x16cc33483c3132e 0x31c21e1c0771042 0x2d3405e8701030e 0x2443c388f1036a)))) (q (q (q (w 0x202406380d90f7e 0x16ce1e1880d0272 0x1742ff8c650da9 0x2cfa3fec0771042) (w 0x3e4402818909f6 0x1c0437380450a9e 0x1ff447881b5169a 0x1f43c38081077a)) (q (w 0x20843df809100fe 0x203406380d900ee 0x1f609c88090786 0x28cc30886131395) (w 0x1f44008991071e 0x2443c380c701b2 0xf0c40685890f7e 0xa9a03ec1391012))) (q (q (w 0x30fc06389990b3a 0x9142d9408180ba 0x2644343868908d6 0x4e440488d30b12) (w 0x2022d9c3c3101a 0x1f431b85b30bfe 0x20639e827080fb 0x1dc410899f00f9)) (q (w 0x2e04404407d93ea 0x1f603e881d0272 0x208450781391349 0x207403e881500ee) (w 0x1b5417d895a8b67 0xb244c8838f0bfe 0x20342c486b11032 0x267239ec5b30786)))))) (q (q (q (q (q (w 0x20844f688110ba6 0x174c1f847fd80ee 0x1ff42cf86f10702 0x28404d873d1002) (w 0xf0c406858913da 0x205403b88210b66 0x1ba203ec05d00fa 0xb6405840a18666)) (q (w 0x27b403e87f50de2 0xfba1e1c0771042 0x30454543ef8ba6 0x30142c7858d003e) (w 0x1f43df87871322 0x1bc658d84a68b67 0x7c37f8701161e 0xbec5a288f30366))) (q (q (w 0x16cc2ff86130daa 0x1e1c1c7899f0796 0x1dc41087bf0122 0x2054239805d00fa) (w 0x206409c88090786 0x24603b856e80bb 0x27404d84c70215 0x33209cc07d0fea)) (q (w 0x17340ed83c3802a 0xa8c0d881f703da 0x26c02c87f9050e 0x1fe05c807f013e) (w 0x1fa04dc1c9056d 0x20844cf81390122 0x1f43fa82d900ee 0x17640c805d1002)))) (q (q (q (w 0x16c02c8c5906c9 0x1fd416c809f013a 0x17403b882100fa 0x16e10b85f680b3) (w 0x16202ec92f07d1 0x1de03e87f50992 0x1f43fa82dd0161 0x252a02cc05900ee)) (q (w 0xb0c15040778a66 0x13f42b2407d818e 0xc84571407f8a5e 0x2760088a128123) (w 0x1f5204fc0591261 0x16400780130022 0x1da209cc96f0163 0x164008800f0026))) (q (q (w 0x16ce05a8be08adf 0x286a0d5c1ab0f2d 0x9845a4473d88b2 0x69611181a48f0f) (w 0x2f7a111c2cd184d 0x2643c04797806e 0x1efe3318bee8f03 0x2b3a3fac59113b5)) (q (w 0x162c60d47f988c6 0x20063d28b068ffb 0x30ba404c0951431 0x8c1f6480d8512) (w 0xa46355829087db 0x19de33b808d0cf1 0x29f233cc60917e9 0xa3c4b248118bb2))))) (q (q (q (q (w 0xf401d82be902b 0x440078bd51033 0x207602c855915be 0x12da04ec0590139) (w 0x9a404e482181d6 0x24be02381f491eb 0x239a498c04703ed 0x1b9c25a895b82f6)) (q (w 0x1642608545096e 0x3c3db4965954a 0x25be02c80110026 0x26765d48a4d10d5) (w 0x12d24cfc1990b09 0x26a62ab89a5875a 0x216a4d6c26b0cf5 0x13ec24b834303f6))) (q (q (w 0x153c0bf887912de 0x26a44d686e70a56 0x1ed44eb886b098a 0x2594442881b0fd6) (w 0x225c300888f0c72 0x20d20fdc6b1113a 0x125c27d899d134e 0x7ec375854f10f2)) (q (w 0x22744b28885112e 0xcf44b741fb8d62 0x1b9c135866f133b 0x19c437449bb8dd6) (w 0x314c2ac896e9383 0x1b9a4e5c6b10dd6 0x276e2ab89d38cde 0x27b6358899d1395)))) (q (q (q (w 0x27b44f9c6711461 0xd1c4e049ed93b6 0x27d60be88f49383 0x25ba0fdc9ed03f5) (w 0x27b60bf833b0aae 0x1b9c13586651339 0x272a4cec6b113da 0x7ec4ce86e90cce)) (q (w 0x16410a862e83f7 0x26760e682b68c5f 0x13bc0a584370a51 0x12424e5c98f09ee) (w 0x14a24f6c4510852 0x13dc277814b0866 0x6cc4614a0f93da 0xf5421e48c38932))) (q (q (w 0x33408543cf879e 0x140443743d581be 0x3c5544a138a12 0x28bc4314a1980b2) (w 0x256c3734a1b9116 0x4b2511c0590dd6 0x1942944a31816a 0x13bc0a5812c9483)) (q (w 0x10b42094a5b89ee 0x132c16d8b5e94fb 0x24762c5891c9507 0x137c12a84490eed) (w 0x212545c6df0db6 0x48c095806b11a2 0x234602c840f080e 0x27a554c1a91855)))))))) (q (q (q (q (q (q (q (w 0x16e42db8acf88be 0x130425a4ad182fe 0x39c09380b695bf 0x2cfe0e68986960f) (w 0x27aa06dc0db0105 0x119c3434b458d52 0x2d362288b729693 0x2da5b8c5091415)) (q (w 0x39c0414b7382f6 0x249445f86d496ef 0x1a7c34e82830912 0x162c4c84bdf80b2) (w 0x2fbe0dd88d297c3 0xd825fac28306c9 0x306e37585718ae2 0x1a9a610c1f90481))) (q (q (w 0x1c3c4d74c278ba6 0x30be0bb84f09857 0x17da497c5d3125d 0x16436688bb041e) (w 0x319618e891098b3 0x28c2617c17f185d 0x19045fb4a3182ea 0x2fde53884fb092e)) (q (w 0x86a638c11d09e1 0x13c2640c0190816 0xdf42084c8b8a36 0xb6c0154c8d88b2) (w 0x3c00987628057 0x862647c0590022 0x32462fd85f504ca 0x28c2556c17f1559)))) (q (q (q (w 0x24042778c938296 0x16e2480c45d09ee 0x16415d85bd12b6 0x12f426380ec92b7) (w 0x1eec2fb4c95896a 0x10cc2474c9780b2 0xafa64cc5810b0a 0x2dba64dc6e911ea)) (q (w 0x6e25b7c0590026 0x162c6304c9d8476 0x4401f85be98c3 0x16404e800f0026) (w 0x23c4116829e993f 0x48c0354ca1836a 0x16417882f3041e 0x126424d88b09947))) (q (q (w 0x1ece02c87b29163 0x1aa3ddc0590f75 0x164473406b80b2 0x12602c804891cf) (w 0x22fa45dc0591175 0x1644c148bf80b2 0x235602c88d49307 0x241246bc05911ad)) (q (w 0x164492490580b2 0x4e02c8012924b 0x42007c059001d 0x1644dc401180b2) (w 0x27c602c89f09373 0x22529c05914a5 0x164585400980b2 0x16602c8c2c9617))))) (q (q (q (q (w 0x30b632d865d001d 0x1dde36e89210eed 0xc5618a831300d5 0xc3e187830d00d5) (w 0x233a109c2130021 0x191c5e54ca58a0a 0x2a9e1898aa69797 0x13bc091840700d5)) (q (w 0x125c57b4ca789e2 0x32a62e38bd295ef 0x1aa061c64f0185 0xd741af827f029e) (w 0x6640824cab85b6 0x11e41e54cad85b2 0x294c25e4479878e 0x3c01f4a5383b2))) (q (q (w 0x3242657c3b70772 0x197c3764cb1881e 0x32d60088cae9967 0x1df265bc0e90979) (w 0x1a8a65cc00f0026 0x256c52c4cbb84ba 0x32fe45f86d4997b 0x74416685c71979)) (q (w 0x330e19682f29983 0x15aa662c2cd1225 0xcd465a4cc78306 0xafa65ac3b9066e) (w 0x16f2664c0eb066e 0xedc01f4ccb91ea 0x333e0e882b0999b 0x1ba2668c1cd0579)))) (q (q (q (w 0xb3c15e4cd38cce 0x4a42b742bd81ca 0x15642ab809c99ab 0xfae4c783ea99af) (w 0x7a577c11115dd 0x122c4b84cd98e02 0x12b446184a692e3 0x2714461c8f3166e)) (q (w 0x22642c58cdb871e 0x123422b84510bea 0x13e43f787b9103e 0x1b54034886d043a) (w 0xa142e381f499bb 0x9e419a836299bf 0x10c421b858699c3 0x32e60088cb899c7))) (q (q (w 0xc6a672c5470a86 0x26e2673c06700d2 0x225a674c06b080e 0x168a675c89d137e) (w 0x15342774ced8b16 0x2b02678c98f19df 0x9fc1204cf39776 0x33de1ef84b499eb)) (q (w 0x22925b5cb6b1129 0x31966328ac19582 0x16b267cc6df1581 0xa244af4cfb8b22) (w 0x33f60a3812c92bf 0x13ca67fc3bf10ad 0x17da680c17f02ee 0x2092681c26b04c6)))))) (q (q (q (q (q (w 0x42682c8591876 0x33b444c4d07865e 0x225c300889c9a13 0x8440d74d0b8fd2) (w 0x1f0c2a784ee9a1b 0x3422687cd0319e2 0x34462958d098dbe 0x344e44c89bf113d)) (q (w 0x343c18e83811a21 0x5467887c314b6 0x99c13181af0362 0x30bc0088d030112) (w 0x30bc6834a5b99e2 0xe5a52dca5b19e2 0xe6a617c3cd06f2 0x1f621eec3dd0862))) (q (q (w 0x10c61cb839b002e 0x2922678c3bf1135 0x21b445288911592 0x34463f486c49a1f) (w 0x26f644b89bd1139 0x2d42d98cfd0215 0x9ac1ee86a29a2b 0x33cc44f4d1784ba)) (q (w 0x33ac2e086df0a56 0x2cc67e4cf38a56 0xc741c08cf299fb 0xcec133826b185e) (w 0x30be4c784ef1a2e 0x7b2679c6df1a25 0x30bc36a8c9d069a 0x97427a843107c2)))) (q (q (q (w 0x263c52d808904ce 0x227c2c58a3887c3 0x30be44c886d114a 0x4c00787d90731) (w 0x345e4c784f48fb3 0x340468b8cef0fb1 0xc746794cef931e 0xf861f08cee99e7)) (q (w 0x3c00d4cef865e 0xe5c1ef89809a2f 0x346e2a680129a33 0x296c27a812b1a32) (w 0x263c2778cef1a02 0x192c44743e187c2 0x3c4c04cef912e 0x342268cc54d0026))) (q (q (w 0xb144254d098362 0x347e32586e29a3b 0x348642c828905cd 0x16ca691c67d0161) (w 0x349625e84b50992 0x227c4488a51110d 0x294644c88a510da 0x17d2693c9110ef9)) (q (w 0x1f6427a4d2984d6 0x1fe427747d9931e 0x263c6808d290fb2 0x2284678888c8fb3) (w 0xa2415047f99146 0x1f62695c85d19e3 0x2123ecc3e114b6 0x349a696c26b1156))))) (q (q (q (q (w 0x17d437284630026 0x340462d84ef1a5a 0xf8452d831d131e 0x5dc09643e18fb2) (w 0x1b0c4de46e58296 0x154c19d80128fb3 0x5c37284f702fe 0x296e37284f6937b)) (q (w 0xf844c7897f002e 0x263c1c089bd18ca 0x9024dec3e112fe 0x98c18e88bf1a12) (w 0x319645d852b04ba 0x4c2318b0519e5 0x5fc29588bb18ca 0x1b944de84f70a9e))) (q (q (w 0x263c1ee897f002e 0x1b961f084370702 0x22c0bb87c309ed 0x1f6668587d88f87) (w 0x26f625d8a3109ed 0x32ea632c08d0695 0x10dc1cd4cbb84d6 0xf8421b839519ee)) (q (w 0x34a4009839899e7 0x33cc0bf84e70a9a 0x1b9637283e1086e 0x3192679c4630025) (w 0xa2461d4c658116 0x4c13585c099ef 0x34060bf854d013e 0x296a28dc51b00d5)))) (q (q (q (w 0x286252dc017081e 0x25fc1f04d0982f6 0x34a62a784b49a4f 0x1f0a696c5b30975) (w 0x174c1cd47c382fe 0x17ea697c3e1086e 0x340425a4d31841e 0x4c2a684649a03)) (q (w 0x34046948677065e 0xde41bd86e50f86 0xf7c1ee8d2f1a4e 0xf861f084370736) (w 0xbbc27b817f19e5 0xdec2fd8d031156 0xf863728d2707c2 0x224a372c53f08c9))) (q (q (w 0x22223e1c88b0c96 0x1f0e3e186410c76 0x1a8a455c00f0259 0x2b643f64cf384fa) (w 0x247442a4d019086 0x212248ecd010642 0x12e2680c85b0642 0x24746804d279462)) (q (w 0x5e467e491d99f2 0x19c1e68d2682f3 0xf7c1cc898f09ea 0x28621ccc97f072e) (w 0xae415b803b03a6 0xf36597808283a7 0x5e6277817909e9 0x47409383cd00d5))))))) (q (q (q (q (q (q (w 0x33e610685fa879b 0xba267ec2130bed 0xefc4224d298602 0x34ce09380829a5f) (w 0xf3269aca0110ad 0xa8269bc0890cfe 0x32e269cc845058a 0x25bc2b78011005a)) (q (w 0x65454f402d801e 0x214c50a88409a77 0x211450a88569a7b 0x208a69fcd3d0c82) (w 0x17ea6a0c2c50592 0x21f26a1c5f504ca 0x2b543ea4d458a12 0xa3c4234ad58162))) (q (q (w 0x12ac0a084a69a8f 0xd8416c8a649a93 0x2bb44034d4b86ba 0x48404282189a9b) (w 0x7841ad4d4f80ca 0x1c4e0a487129aa3 0xba4173824d0405 0x1a2c11386869aa7)) (q (w 0x35560b18118844f 0x355e206853f09dd 0x22c69b855109e1 0x8de11b831a9a6f) (w 0x82413ac2750481 0x31462068c509ab3 0x7ae1af81eb06c1 0x1b6a6adc9e710ad)))) (q (q (q (w 0x14244284d3f9a7e 0x2d401d4d5d90b6 0x65c51884f09abf 0x2b1c6ad88549ac3) (w 0x35166a2888e958f 0x356e44e85091101 0x281e6a18c51140d 0x21404380830059)) (q (w 0x17d46a1867e9ac7 0x343668680109acb 0xbe26b3cc69119d 0x82c0d74d69842e) (w 0x34340ea8010835f 0x117c23185c09a1b 0x35b609482f89ad7 0x1b6a6b7c66719e5))) (q (q (w 0x3c41cc4d718f86 0xbb42fd43998d66 0x13b46b44d7389ea 0x17541cb4d75981e) (w 0x350c00943998732 0x9026bbcb8518a2 0x118c3514d79861e 0x81c13a4d7b88aa)) (q (w 0x1aca6bec30d04eb 0x35fe35983110daa 0x2b026c0c63b13ad 0xa141ad82cd123a) (w 0x1e6c0f5491d8a56 0xf8400b8ac3028a 0xdec27a8d7f170a 0x181442a41eb8732))))) (q (q (q (q (w 0xb346a889869583 0x35fe2c588969587 0xe641bd81eb09dd 0x10c621884f483d7) (w 0x360e2a98a470025 0x1534009827d0de5 0x360c68783dd0a56 0xe641bd8d77170a)) (q (w 0x1ac40f585c30b9e 0x19c5c443dd83d6 0x7ac1ee85cf0736 0xf761cc801706f6) (w 0x9d6187827500d5 0x1bce178825906b9 0x224c6ad858b0fb1 0x2e26284887e8fb3))) (q (q (w 0x225c4358d811109 0x342c3ec8d111a1f 0xbec1878393185e 0x346c1c086b90de6) (w 0xf746bb81eb07c2 0x14f41cc837b170a 0x150400943938a9e 0x118c33e43dd8a7e)) (q (w 0x15342a880128d73 0x10c604484308fb3 0x343e6858d0f1139 0x7ac3ec85d50861) (w 0x13bc1c9839906f6 0xe641bd81eb0d62 0x1f621bdc97f03d7 0xdec0f584e71a86)))) (q (q (q (w 0xe6618782f48727 0x10c668586c319d5 0xe042a782f31239 0x53c1c984e907c2) (w 0x10dc29e852902aa 0x13e41c0843103d6 0x2382218c39303d6 0x3ec25c48e18626)) (q (w 0x22fc1b0835d15ae 0xde421b839b07be 0x1f6413b85190a3e 0x7ac21888bb06f6) (w 0x35c4689427787c2 0x18dc54a491d8a56 0x14ac6898ac70db6 0x9dc1bc8381123a))) (q (q (w 0x22ec1bd87d911c2 0xf840f584e90862 0x35e213bc3930a9e 0xec25d43798506) (w 0xe5425a437b807e 0xe562bc83608727 0xe4a1f0cbc700d5 0x10dc13b839b07be)) (q (w 0x130c51f41eb83d6 0x4a427b4277896a 0xfc1d983938026 0x13dc095820b040e) (w 0x130c0cc85808417 0x10c60348a408737 0x3248ec4090025 0x18ba006c0131432)))))) (q (q (q (q (q (w 0x2fcc6744a418cba 0x3409485f31916 0x1cf425e45f39482 0x18dc0bd85f5152b) (w 0xc7468186dd001a 0x29022f9cc550be6 0x38c2694a419a06 0x13dc39e84b5097a)) (q (w 0x3154520800d0252 0x2f1e261899e95af 0x2a1228dc5170a35 0x3c5b74a859a06) (w 0x2600482f296df 0x6be1868a79035d 0x14a2004cbf30011 0x13dc28d8155085a))) (q (q (w 0x4ac46d8bf305e6 0x322e16082b6861b 0x1aa675c3f309dd 0x13c427781230806) (w 0x35e61d4837e9a37 0xdfc2fa84611ac9 0x5fc5b74d81881e 0x4a40084d839a06)) (q (w 0x1a8a136c2f904da 0x154c46f4d858cca 0x21ac28488609b0f 0x362e3e186dc9b13) (w 0x3636180828905c9 0xb9436e81f91469 0x48609084f0946b 0x28d26c7c2c51075)))) (q (q (q (w 0x28d61808c290bfe 0xf5e25e83d7096d 0x364642b88b91089 0x364e429864b10a9) (w 0x365644589d11125 0x3641958b4b0bc1 0x22b459680c90e96 0x5ac1288be700f6)) (q (w 0x274433c89c51232 0x1b6c3a5c7f50896 0x122c25f857c9b2f 0x25c60cc89709b33) (w 0xdce22583730745 0x8a4211814317cd 0x270c3fa8c691232 0x366e63088111342))) (q (q (w 0x167a6cec4471811 0x2fa6cfc3910c32 0x27ec0f540bf8a6a 0x313c2b549fb8702) (w 0x23343b088ad08ee 0x14346054da180ae 0x31f61848c7c9817 0x22fa6d1c4070879)) (q (w 0x146436a84ef080e 0x22ec6534da58c3e 0xd4225853a9b4f 0x1b640b588d30b56) (w 0x16ba6d4c58918d2 0x321a6d5c037006a 0x10f2031c61900c6 0x36b631084070a2e))))) (q (q (q (q (w 0x15b26d7c0d101e5 0x7ac6d64db188ee 0x335417b4db38c42 0x83c1898c55150a) (w 0x11da66ac61f1b4e 0x2bc436f4db58eba 0x10842cf4db79296 0x1c443ae84770722)) (q (w 0x36e62b38565189e 0x328a6ddc4410b55 0xc3c6514dbd863a 0x37062078d789b7f) (w 0x370e197833116dd 0x303c5378407061d 0xc3c6de86de9b8b 0x154410a800e9b7b))) (q (q (w 0x4ac186891705f2 0x372628d8ca69b8f 0x36b26e5c12309e1 0x23cc3bc4dad8912) (w 0x90463181b1036e 0xf2a4f7c9ef1b9b 0x37326e7c01f0842 0x83c14088c5061e)) (q (w 0x174c6e485891b5a 0x27ba6e8c1eb0a56 0x231427c84a70d52 0x6dc1bc49ef841e) (w 0x23144f788db0ed2 0xe3c6d6820f0502 0x37446e48863111e 0xde60f5852b0ba6)))) (q (q (q (w 0xe4a4f7c63717dd 0x29062078c551482 0x2dce1868b73001d 0x1e7a5f7c03b0979) (w 0xde456b479f8a12 0x359a1bcc52b0ba6 0x101c6074ad79542 0x223c524886a9ba3)) (q (w 0x1b0c27c8ca69ba7 0x17fc3118dd30bfe 0xde629585d306f2 0xd926eaca010ec5) (w 0x376616c8dd78332 0x64c2bc8c2d0d45 0x1a8c2ba84ba985b 0x319431b89770776))) (q (q (w 0xb3436e8d590696 0xd841b2831d03ce 0x1b1c17d852b0ba6 0x426edc28109f2) (w 0x1a8c6ea865b0cba 0x376c0c98579185a 0x4a616c4f90502 0x31546a183610326)) (q (w 0xbec616840f14b6 0x13e4140852b0d8e 0x30b600f83ca94b7 0x12b430e80c71b9d) (w 0x2c3c549876d0dfe 0x6cc24d84990df2 0x16241c788f3094e 0x1ed43f5888f10d6)))))))))) (q (q (q (q (w 0x1a0c27c8a5b0edb 0x8741bc85d90ba6 0x6dc106824094b7 0x13bc5188a94841b) (w 0x14ac2e98dcf89e2 0x296e52d837900ca 0x174c52d84311b9d 0x296e03283790a56)) (q (w 0x1f343fd8ad710a5 0x373e500885095af 0x14d4500879515ad 0x1b0c30c8dcf0a66) (w 0x33f632e8cfc95af 0x1c32658c0191961 0x33f40084dcf9a92 0x31c66388cfd98aa))) (q (q (w 0x36a40ac89210e21 0x18c6348cfd135e 0x1fec429876316ea 0x375626a87950f9a) (w 0xc041cd89990ee9 0x31c42958779071e 0x4c42ae852b1baa 0x36b428d806b0242)) (q (w 0x48665881eb0a56 0x1b1c361822d15ad 0xa246d48a3495af 0x142426a887d100e) (w 0x174c0908ad71aba 0x1872090c37914b6 0x1abc58784270ed6 0x8ac14481b30eda)))) (q (q (w 0x16244798dd3146b 0x1fac447886b10b6 0x174c34181210f6a 0x13c2090c3790bb2) (w 0x146c52dc583028a 0x1b0c6148d5c95af 0x174c2958ad71ba6 0x188c34b85ff06f2)) (w 0x90c121120a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,999919526551707802),(5,69825095778335),(6,8486502186286790852766),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,132507124949175),(15,17716936713),(19,72846599242925462586622112),(20,1062978720179380399),(21,16712081624),(22,628949711139081997844359790750),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,12396644407632502292552),(34,17717329929),(36,13423018121),(43,15089778950057228369924),(44,139104127639741),(45,1071986469458370723),(46,534852968530378137405884260450),(47,1121528813467541688),(48,45084607660069),(49,8389451853),(53,13691617436),(59,69825901371471),(60,45633490944025),(61,14942214005766452543494),(62,32989040230425),(63,572025878663094352),(64,224853416591404),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,140200014823574),(72,571989592027619366),(77,104465954168995),(78,113261375971486),(79,113262516822174),(80,17114710203),(82,1237823401038045522871263944284517695588712452),(84,571987942693027871),(88,1071983718733037726),(94,16118471590744972842036193449180446724),(95,21103462062049276909382429322720100356),(97,117572721930475793989894150),(98,4899520520),(102,10470203538),(103,10470228117),(106,4685725226541284319257),(107,1252017190694215698),(108,3758383124),(109,873787398823288983),(112,15503679671),(118,819742003801809042),(120,139104060407995),(126,56826413176181623748255826),(128,32989308715044),(144,345768760504175043566324010550627037814879),(156,8781695141206379839646),(176,1270064574820999191),(180,8892389116999288537254),(183,8892371098750474960950),(188,990912328102264981),(197,1297054836638056472),(198,1139534415481471162),(205,1008894837821505688),(210,1342132618984276011),(211,49515893021059882311932294552961187875),(213,102266259726501),(215,855786745148768419),(220,11544076450),(225,1324087980348203042),(226,1324114368627269666),(233,62266837902639098355761298),(237,1035927981531652258),(245,129758010237125),(253,140204444532860),(258,53881573244949),(261,67103463572352742666379435),(262,8707921652069246017699),(265,1058459173606678686),(273,12282355862),(275,62129789599789),(283,1135011022429888668),(299,205521622272109204564518944772),(310,4827755765672994872631162500858019),(312,167129056133164),(313,167133284016172),(314,8707782039930974535836),(315,69823768117485986152628382),(328,14647012062340782800900),(329,6577119251),(344,15503794342),(345,68725987065885),(350,104465886920857),(385,8389091373),(386,68725986779165),(390,9298158932676165722259),(391,13691756731),(394,139101912670395),(420,17114259615),(439,45084607799346),(441,1468225710895726663),(444,5111781311226158146412280267890783),(445,999917877552496786),(449,4899495972),(450,109406776270916),(453,68724980293705),(454,68726054035529),(457,67103463590368790980288686),(458,8302030243598664433840),(459,13423386818),(460,918838790138970266),(461,123709958095001),(465,1468216364308684866),(466,1468229558850871362),(471,17114603703),(477,1035941177416278210),(479,69827377897575),(481,10940022933),(482,8389533741),(486,589330793994154389098380648603),(487,71334740848004541286244489),(488,122059818082454),(490,65288783381670813104267400),(491,128108004450454),(494,1013432526403297454),(496,8892249482318209876124),(499,981873240057274514),(501,8560226110537645736072),(502,2545817330752501710854),(503,8892303535410215698568),(525,817073675336435017756311044138),(536,138553499295917),(570,12282224793),(571,12396716465226540220488),(572,101553901350688712183808008),(582,1008921229322191048),(583,1080978823360118984),(584,1080987069898670284),(585,1080987069898670280),(586,14831730713),(594,45633491058724),(620,1324114368627302439),(653,123709890977964),(659,17114316911),(669,237713202851774099552966148102),(695,1035941175671111782),(696,8302039257394988941488),(701,72846488539943021856555169),(729,100065961246871),(733,7158066364011812626543),(751,6174761028),(752,6577340471),(753,90069069184355891866329122),(761,40047780603588392466238562318903894143),(790,138554573168874),(791,1071985916682657967),(827,1144046262788374758),(828,876589),(860,9372026984762365960366),(882,71939388288306286689861830),(888,118780540814820171860541444),(889,855787295844270255),(890,14499438098204019703812),(891,1769969080590188548),(892,14647012050793696116740),(893,14794631044877875544068),(894,15089787958356128956422),(897,3252489),(898,17114259622),(899,21104030009141027007055575222650454020),(900,14610163604140780027908),(901,14794640053176776130566),(902,14942204997467551956996),(903,3186987),(904,14351918195407746891782),(905,104465953955995),(906,14610172612439680614406),(907,3187007),(908,3219755),(909,855787295642869920),(911,151098332143503642042877495923767377002502),(912,3219739),(916,188180185373013794954013704196),(917,3252519),(919,3219787),(920,3219805),(926,126457461932231),(931,3318091),(932,193137688850243785514731831302),(933,2576130969965625060008029646274564),(934,106663500726277),(936,3252551),(938,3187019),(939,106663500726289),(941,981891382267494490),(945,873800593164091450),(947,151101157320956625369071994945446367854598),(948,1035934577795940454),(950,623991300413715637144084250668),(953,3187055),(954,873787398353469464),(955,2576143350272859703850055873200134),(956,900826588974825544),(957,1053948976305422442),(958,1144020968852832382),(959,1116999371088609400),(960,14462675240287337824262),(961,1400997),(963,102266125508775),(964,66524480462884),(965,1076464777096978586),(967,1008927823371681944),(969,136904768757944),(971,14462675234789779685392),(973,851282594758877330),(975,8265015132419829768285),(977,26307264521),(979,15786022664454862723915522857144205316),(981,68725584314436),(983,314465787518850522659967598598),(985,1139541013624758459),(987,1135013769598091388),(989,139104127639708),(991,16175128751),(992,873798394140835894),(993,1080992568865448047),(995,130857655943341),(997,1058466322244468931),(999,139100771770522),(1001,9298240007917838893258),(1002,1071983717927633042),(1004,122610244935854),(1006,1071986469458288813),(1008,104465954168979),(1010,9371954918371161129135),(1012,131957099831405),(1014,7248633924),(1016,1071985917487964335),(1018,69826169856070),(1020,9372081032906099441784),(1022,62129789821002),(1024,569483248557709473859642834972),(1026,981897980142665818),(1028,23575750731575332442406918),(1030,68723436617753),(1032,126452226678852),(1034,8523287544602980450359),(1036,873802793596764306),(1038,9408843893571224715318),(1040,122060287697055),(1107,139100973129898),(1108,118760544854169),(1109,7600896323567142273179),(1110,14462598659850004201478),(1111,1582191371073917402547305542893572),(1112,255040736181485135105280311300),(1113,986402131136774339),(1114,123158724870213),(1115,127008492945609),(1116,69826370822199),(1117,139103053766828),(1118,2271830445472209030955562512285702),(1119,16980213949),(1120,1541626551262151142884897198227460),(1121,1987903945097376315099092969635844),(1122,1062978719374139562),(1123,14351864145614343290884),(1124,62129588461606),(1125,22971398560786951849508868),(1126,14499483139698522718212),(1127,1582216129875072045039775274549252),(1128,586854611093760847591421329563),(1129,7382818854),(1130,139104396091548),(1131,1067481769648562348),(1132,103366643671194),(1133,999920078253678739),(1134,123155503644693),(1135,140203907596495),(1136,9334908288042316177562),(1137,1067474072664383642),(1138,60480320782378),(1139,131404995747998),(1140,68726859587658),(1141,136904701427875),(1142,62129789820970),(1143,6577414194),(1144,7248601124),(1145,6577266724),(1146,131405465313438),(1147,58830784970802),(1148,12214804485),(1149,843781),(1150,495452590436900937),(1151,68725987041340),(1152,77077839544019370745839802),(1153,69826572509246),(1154,132507057873052),(1155,1121528813937016968),(1156,1058467972921188506),(1157,132503769120928),(1158,120409812099222),(1159,69825498669118),(1160,14966317118),(1161,127005942538390),(1162,140203907670206),(1163,129207314800794),(1164,69826169856062),(1165,132503903338656),(1166,986399931912011934),(1167,51131250573341),(1168,8523472958),(1169,1040453574210429078),(1170,139103322218668),(1171,123709756735638),(1172,14966317166),(1173,8523489359),(1174,62129789821008),(1175,8892235968219987624089),(1176,8560194574893215678617),(1177,130857454854345),(1178,140203236507855),(1179,17114652879),(1180,130857454854327),(1181,102816686727318),(1182,69826572509222),(1183,6912786470),(1184,7382818886),(1185,69826572509254),(1186,9335137996364538552496),(1187,1884165),(1188,572017632325787710),(1189,69825901346895),(1190,986392784549527699),(1191,122602056712224),(1192,495452590437032015),(1193,62128917127176),(1194,14899396679),(1195,30790016860180),(1196,8389533788),(1197,8560329686730864517286),(1198,508960090515644448),(1199,68723637968922),(1200,8389533756),(1201,128651249950725),(1202,17114800353),(1203,132506722296015),(1204,1013428673683046536),(1205,132503903371448),(1206,16040058974),(1207,1135020367473262716),(1208,1085491220154228889),(1209,17114579127),(1210,9408924972659309617328),(1211,103365905473687),(1212,76472749431393404698706078),(1213,15705358435),(1214,8892375605649106927791),(1215,14832672962),(1216,118760276246674),(1217,17114579143),(1218,1139534415682797725),(1219,12752183462),(1220,1085495069048692899),(1221,8560329682882506653832),(1222,508967238213836873),(1223,1663173),(1224,7248560201),(1225,68727060914268),(1226,68726658187337),(1227,15973802185),(1228,66525017374745),(1229,101166882226239),(1230,104465954169007),(1231,1013431976446263449),(1232,8389484636),(1233,8389492833),(1234,122060287893705),(1235,6174687257),(1236,140202229752009),(1237,7248076835),(1238,8855513644349823500479),(1239,14315015698961427202052),(1240,17114710199),(1241,32439351353369),(1242,34088619008022),(1243,30790016876566),(1244,1085498367852232860),(1245,1148556459216978044),(1246,67103463635404787455312028),(1247,7584178244),(1248,140203504623791),(1249,8389484604),(1250,876621),(1251,205521017735412419855581757444),(1252,1967624013489533972133850214612996),(1253,1135030266299637957),(1254,68726658138172),(1255,120960977551455),(1256,69826169856038),(1257,140203504943311),(1258,67405584373814655582396552),(1259,508967238280945737),(1260,846773497707356270),(1261,17114685647),(1262,70730351788226115544768659),(1263,7248633892),(1264,1044962120432017571),(1265,136901479940246),(1266,12818833502),(1267,69826572542046),(1268,131398552535110),(1269,6174687305),(1270,131956429430987),(1271,16040386663),(1272,1071985916682657955),(1273,17114685615),(1274,1076482920313839767),(1275,508960090515800137),(1276,30789681315865),(1277,128107803091042),(1278,130857655943277),(1279,69826572509278),(1280,8389361723),(1281,122059079803039),(1282,17114316959),(1283,628946084214071732561180844234),(1284,8892267489015909703772),(1285,15905824860),(1286,12483739699),(1287,9298240000220385206481),(1288,14832083004),(1289,123159933067357),(1290,69825297080375),(1291,69826169856094),(1292,113261375897751),(1293,8855473093252888666182),(1294,7584178212),(1295,6174761033),(1296,16040058942),(1297,140202632339607),(1298,6912884786),(1299,572019282331574351),(1300,140203907670238),(1301,12818833518),(1302,5369307206),(1303,62128917127238),(1304,102265051635863),(1305,6174613524),(1306,2810206988025640969965152376381085793074069508),(1307,12752183335),(1308,68727060840521),(1309,68727060881481),(1310,140203505017054),(1311,8523395668385687912600),(1312,72846488553452171605598395),(1313,17114734767),(1314,6174572569),(1315,140203907309743),(1316,7248601161),(1317,1067476271016558792),(1318,16711753881),(1319,563012083211133008),(1320,628949711139100025439022284926),(1321,8523395661787611512982),(1322,1040435979809480854),(1323,571990141984759834),(1324,15503704247),(1325,8302034753247552077981),(1326,8892402627797768020144),(1327,136903694819512),(1328,94015828377707),(1329,68010268694084402667577494),(1330,123156108107928),(1331,109409930715239),(1332,68727060832347),(1333,14497136735),(1334,118760746279062),(1335,1058450378654703779),(1336,69826371133531),(1337,16711753912),(1338,855787295844065431),(1339,1148547113099706558),(1340,855787295844130979),(1341,855787295642877985),(1342,1053963822665654466),(1343,1269909),(1344,7181393970),(1345,136905372737737),(1346,1062978717293699247),(1347,172881886691926316482509199003524198957062),(1348,127558852591791),(1349,172882053737965714429857608114666477846534),(1350,1013414382380908701),(1351,1085498367650930864),(1352,68727060914236),(1353,7248511044),(1354,1035949973710635158),(1355,68723235242013),(1356,69825498406943),(1357,69825498374175),(1358,499930348655099951),(1359,7969898764533436194964),(1360,8389402653),(1361,88517196349520),(1362,17114603710),(1363,1139539911093215405),(1364,8781505959233624252579),(1365,8892344075504718553248),(1366,122608164495519),(1367,1062978720179642575),(1368,508967238280912973),(1369,752135226389880882),(1370,1085497268139319472),(1371,1085495068512084144),(1372,846777896827855001),(1373,1013413282600845469),(1374,130857387548838),(1375,7969898764533436194966),(1376,1053944575775580218),(1377,1049443179399930016),(1378,4169450608248899780682),(1379,8855491099960185708638),(1380,1144042956669296749),(1381,8634085152667758051421),(1382,14647124667723489001476),(1383,1004412131129745566),(1384,1071984270166974655),(1385,9372062984418836283486),(1386,71939609590682877617750162),(1388,1053942376752324662),(1389,2292152470062705267505270049783812),(1390,927837191354384408),(1391,136904298971334),(1392,9150593986731625611357),(1393,279255616248537126),(1394,6107578445),(1395,6510231629),(1396,6577340475),(1397,1148549311249539162),(1398,6510329873),(1399,15121510078609214046209153087049875460),(1400,21103076649220553042591711637287256068),(1401,1008921229187940551),(1402,571989592027619350),(1403,6510305300),(1404,53332421525529),(1405,104465954168985),(1406,57430913200153467630092368),(1407,53332622811209),(1408,53882177216562),(1409,122060287697049),(1410,1085498367919390893),(1411,120407194763411),(1412,2515296122368746694291070814126084),(1413,130306960498860),(1414,6510305353),(1415,1751945887061426180),(1416,6174760985),(1417,6510305305),(1418,12752183449),(1419,139102851629146),(1420,572019281995718711),(1421,14499577742229806120964),(1422,97314363261008),(1423,8855473106448706035808),(1424,572019282264154167),(1425,1085496718383702214),(1426,16040845439),(1427,495454789460140074),(1428,120960977592474),(1429,1004407183126167711),(1430,3959881757),(1431,1071986469458256035),(1432,6174613529),(1433,7248355364),(1434,69825498677327),(1435,753683),(1436,16118471590744972842036195098447888388),(1437,16118471590744972694453230911470223364),(1438,626468994693104963266011422770),(1439,12752183471),(1440,136355146301539),(1441,5503524884),(1442,6644531273),(1443,13355565159),(1444,114906549305452),(1445,1769960285570908164),(1446,123159329726664),(1447,8855491120847215517792),(1448,8634085102639039438944),(1449,130857387499686),(1450,127008492822678),(1451,132507124949193),(1452,12212095882857438904326),(1453,8389402683),(1454,1769960285772234756),(1455,1121528812863561912),(1456,3959717917),(1457,1144037459111157819),(1458,884741),(1459,1416267477408586064645015188729272055726391300),(1460,572010484292198432),(1461,9150639029325103300719),(1462,1085497268139327661),(1463,1117005968963780728),(1464,15905824865),(1465,5111716931693953180404876351537299),(1466,1024045),(1467,106663500832919),(1468,118479416146543790858043398),(1469,6510313489),(1470,130857723322411),(1471,900763910636969992),(1472,8389533793),(1473,265743167696117780),(1474,120960977551519),(1475,1053954476615459010),(1476,1053965466496483421),(1477,136904701624521),(1478,1071984270166769839),(1479,1765453939715137602),(1480,91817744670823),(1481,8389533755),(1482,11216129362952297234476),(1483,508967237542584389),(1484,508967237542551600),(1485,69826572066863),(1486,127008694321353),(1487,5503483929),(1488,2271830445472209030954462866440196),(1489,1947311891813782304171306845863940),(1490,1139534415481471136),(1491,69826572542014),(1492,7584178249),(1493,51683221266458),(1494,69826572148783),(1495,69825901084719),(1496,7584202769),(1497,69826370789423),(1498,14315105791298295660616),(1499,1769969080791515140),(1500,136905304801392),(1501,1053968765165641822),(1502,72543851202621598749753504),(1503,5503524889),(1504,72543851211630997027774617),(1505,38387416644891793995292722),(1506,1342130966160039973),(1507,123709957996697),(1508,8892344074404938490016),(1509,69826572410959),(1510,13422329873),(1511,1085496718383702182),(1512,69825901322319),(1513,132506990739664),(1514,927841590474686518),(1515,32989107134483),(1516,17114652847),(1517,252231819058339862),(1518,17114579103),(1519,9335137999664952705249),(1520,7248633929),(1521,562982392772837396),(1522,17115392637104586048578121610167451652),(1523,1927017100693637863179502787624964),(1524,671779),(1525,130857454854319),(1526,8265069193209423577184),(1527,999907981947846802),(1528,1342104577746755623),(1529,104466155413658),(1530,1085470876638748832),(1531,4685936918816266256390),(1532,170849024859902946555495235588),(1533,17114579131),(1534,140203505017022),(1535,1139543212849717450),(1536,8389353492),(1537,76775645059173299799933110),(1538,7248355348),(1539,59928887050277),(1540,12175256455500821782597),(1541,8389402701),(1542,1751954682080706564),(1543,1062978718233223331),(1544,1013414382112473241),(1545,490942940676767764),(1546,54431328804884),(1547,53882311450674),(1548,2089119),(1549,9408852909016816779440),(1550,8389353532),(1551,571987942693027887),(1552,8707709976289488437291),(1553,6577078291),(1554,71637525696216612669448346),(1555,1085497266528657584),(1556,8389492795),(1557,11031495253841127014404),(1558,1188994286990426136),(1559,9372081028507650031742),(1560,69826572460111),(1561,122059280818326),(1562,572019281593229374),(1563,6174760980),(1564,132507124990184),(1565,66524480421913),(1566,140204712616106),(1567,139104060407869),(1568,17114603679),(1569,37387153735700),(1570,7181320242),(1571,6577340435),(1572,123709756465305),(1573,102816686727321),(1574,12550856857),(1575,8523096095),(1576,1062978719441445071),(1577,17114456254),(1578,1085497268340744399),(1579,572019281391706159),(1580,9335124487215796412603),(1581,990912328102273171),(1582,68727060914273),(1583,8389492827),(1584,8389484580),(1585,986391685037899923),(1586,1144028117624897718),(1587,418865555026714644),(1588,8523669551),(1589,436900847075713049),(1590,69826572116015),(1591,130857387475129),(1593,7248355353),(1594,1058467972988494019),(1595,3652824652553616826388),(1596,62129655504975),(1597,8389533787),(1598,1024029),(1599,1044936280432279688),(1600,7637866384454172639403),(1601,117269973957713831009583108),(1602,68726658179163),(1603,7248601156),(1604,53332622925856),(1605,104465886920761),(1606,119860459299015),(1607,927843789497942074),(1608,8707921659766498492578),(1609,121508518387863),(1610,8191259701116008644754),(1611,1139541563380416668),(1612,72543851211628798138712224),(1613,9408767323580996501654),(1614,12684927138),(1615,8781695141206715383966),(1616,56628607336493),(1617,8670956115124821655739),(1618,170156637581812646928428209682656945815556),(1619,8670969634721742938284),(1620,132506990731472),(1621,1121517816941887676),(1622,1013428673683046548),(1623,1040440927007817886),(1625,1148550411634589886),(1626,127006949236919),(1627,122059079737491),(1628,1144027566728003710),(1629,1085497266528575663),(1630,1044962119492493478),(1631,139104060408012),(1632,16175128759),(1633,103366643867802),(1634,15503646870),(1635,88517196365904),(1636,12282282143),(1637,8818588629354134683806),(1638,127006948999314),(1639,15503794359),(1640,855785096552505494),(1641,140203907334319),(1642,626470506330039865125006434406),(1643,140202699243687),(1644,26306871305),(1645,264948790484181633768878030852),(1646,5152358508322291130072129871388798),(1647,1085494516138688648),(1648,101167352111264),(1649,1013428677173092512),(1650,1144038015376932990),(1651,138552223965370),(1652,8892402629446632571036),(1653,122060556427339),(1654,7181205540),(1655,9298212981914779746415),(1656,32989308715028),(1657,1085498367919390895),(1658,1062952877763674276),(1659,66524480495641),(1660,1062978718233108643),(1661,60480321019942),(1662,8892393622247377756318),(1663,8855274894738653503546),(1664,9297996782744386895935),(1665,129758144225455),(1666,9150422813657539231794),(1667,927846539149467806),(1668,113262516879511),(1669,138554573144173),(1670,8523323606392395554974),(1671,76171182126842490121085052),(1672,131957099831356),(1673,1144046262451945540),(1674,4381461043700678010813453266247816),(1675,72543150109230114912059504),(1676,8228234263951788228766),(1677,8191345281054673428652),(1678,1144014369366941753),(1679,572015983461122110),(1680,9150422796065487421466),(1681,76775645036653653402173598),(1682,1121518366294982811),(1683,972886383646703771),(1684,562982392370118682),(1685,9371783728248402673684),(1686,8191327255110419177624),(1687,8855256880340144021558),(1688,1062978718233223341),(1689,986394981894971547),(1690,1080966173539827804),(1691,42207857228854686786692656955240497311),(1692,72542264336717712349085716),(1693,7969898764533234868372),(1694,8486340043501166444638),(1695,8855473085561676226654),(1696,100065759666233),(1697,129758144315567),(1698,1135033564967780445),(1699,1116992771199557683),(1700,5503483933),(1701,1008910782753538203),(1702,15033155601),(1703,66195846798365096429199515),(1704,8597038525644293857440),(1705,737844302162181460226912567322),(1706,10404369016175146000402),(1707,1058469622255935695),(1708,8707921652069178908836),(1709,1135039062526001245),(1710,1135030263882686522),(1711,106663500800151),(1712,68010268698603945146458263),(1713,76776087785532469634416786),(1714,76775645045663053291045066),(1715,21103583714416332946942206356913963012),(1716,1058450378587398298),(1717,127008559980710),(1718,986392784549527711),(1719,1148550411970019503),(1720,1080992568865448030),(1721,71335294317890092899213499),(1722,71335294331400890976002211),(1723,8707921669664317980867),(1724,111064164892867),(1725,1085497267535339696),(1726,1062952328142102692),(1727,138554169589859),(1728,628946084214071732561113546947),(1729,74962108737778321544700024),(1730,9408924974858400030896),(1731,140203907571919),(1732,1135030264822210632),(1733,1080992568865447998),(1734,68723637968938),(1735,900819989152989241),(1736,8855274924975357558894),(1737,8634112156673470488634),(1738,8855491124145750409254),(1739,2576138398814971072855844193353732),(1740,1085491220154384585),(1741,569490806078215651148634914820),(1742,12175278980096028401733),(1743,8389410893),(1744,11601918220090338004628408678368454754802191089668),(1745,71335294317890093301997764),(1746,9335137998014946984155),(1747,9335110969269954240684),(1749,6913015815),(1751,680074332206211092),(1752,831929559901807478700528697376),(1753,72846451650958474199302349),(1754,14315177848892333588552),(1755,21103583754030414757539747759755673604),(1756,172882053575694058200251332368047836102662),(1757,495452590436917327),(1758,8670956115124619829342),(1759,1058466322647072955),(1760,1058466322445795523),(1761,1117005970104868984),(1762,8707921669112615887011),(1763,9298217479471321538707),(1764,8670983146620136677548),(1765,999920078253678749),(1766,39216668218592873519706613814668902498),(1767,122406764844320250333888516),(1768,8707921669113622519971),(1769,1135033563357347948),(1771,1013413282600845465),(1772,123707676033177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2178986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c56bc29d0959 0x2684363886511e6 0x1d7c00f847898e3 0x144c4cc88cd0e02) (w 0x203c3d48865071e 0x11e630286190d82 0x352214ac295182d 0x67c5f387971696)) (q (w 0x366c431451384a2 0x18145b289910ffe 0x26445ba84788d83 0x31c4360850910ca) (w 0x2714304851288f3 0x1fd448c88f3071e 0x225c4358dd313a2 0x1ed43f5881b111e))) (q (q (w 0x25ec2e9868308f2 0xc0442a41218242 0x182410f85a088f3 0x68c0e1832117e2) (w 0x1c64397872b0836 0x1e5c1cf816b0e2a 0x1fd448c82510896 0x111c1fe451393a2)) (q (w 0xa34463839f06ee 0x26bc58787550d5e 0xe3c2c48c7d0366 0x318c106877e8d83) (w 0x3244e34b65841e 0x230a5f3c4ad094e 0x135436048c3871e 0x205c3d885d90fce)))) (q (q (q (w 0x162436385110b46 0x2dd442c8301071e 0x22342e9886906f2 0x20421bcc1211142) (w 0xde444a88a1071e 0x4862e9812110d2 0xde66c48db910c1 0x12aa288c4891b65)) (q (w 0x26bc58786af052e 0x36f2360cc7d0366 0x8ac36045118a22 0xe3c47989910d83) (w 0x35341bc80630b12 0x23ec6348dab1296 0x16242e986830a22 0x1dbc5878dce86f3))) (q (q (w 0x1db4213861d0ed6 0xe3c47981b50366 0x1fac40d886b1ba6 0x1a0c2c483790f6a) (w 0xe2a1bcc5d90ba6 0x28b21c5c38d0d52 0x1dcc32a844d088a 0x1b7c12a838b135e)) (q (w 0x223c5ba8c7d0db6 0xe2e40587a510c6 0x18c1818c7d1b6d 0x1e643e887ff109a) (w 0x2f346d586c08607 0x23cc01180631322 0xc0e1818589071e 0x374c42d8a3511e5))))) (q (q (q (q (w 0xc0c3da87eb10d6 0xde42ec838b0b12 0x4842e986830716 0xe7c1bb43038bb2) (w 0xff4357828d0df2 0x26bc3848755161e 0x367c5ba8c7d0366 0xdde1c7858911e6)) (q (w 0x21921bcccef0db5 0x203c3ef87a906ee 0x135436d894b0c96 0x218c4ca888886ef) (w 0x174c1bc897b06ee 0x2192090c3030242 0x17cc5184303942e 0x13c41dd8149097a))) (q (q (w 0x14646ab86d518ea 0x83c6e641498c3e 0x29046d383130502 0x109430e43138c3e) (w 0x24fc0cf89ab0b46 0xa2435783731696 0x1bf445687530ee2 0x23ec35f86830ca6)) (q (w 0x14cc3ff85891b56 0x25aa1bbc21d0a6a 0x20ec1bcc8bf059a 0xddc36e88b9063a) (w 0xdde426851d1176 0xdca1c5c2891679 0xc8c2d586fd0ea6 0xa24357838b0db2)))) (q (q (q (w 0x2134299853506ee 0x187c2ec87ff10c2 0x14ac2c483131b56 0xbac17d8c2086ef) (w 0x129c0d886ad05ce 0x14ec1c788f302ca 0x129a1c5c851100e 0xe3c47983fd96ba)) (q (w 0x10962c48dab11f6 0x13e42c48dab115a 0x194c1c5853516f6 0x187c26a86d9089e) (w 0xa0427c85891b56 0x201c29d438b9176 0x129c0cf8256889b 0x112c1c788f3179a))) (q (q (w 0x16ac469816b04a2 0x23ec27c838b0dba 0x14ac2c483131b56 0x33cc5f6425786ee) (w 0x22b458d84248627 0x23cc4c88bcd0456 0xf341898535071e 0x23ec31b844f0ca6)) (q (w 0x31d41bb85891b56 0x1034246861f09e2 0xc4e29584ef080e 0x8ac4568b4b0de1) (w 0x23cc4c88bcd033e 0x944225844d071e 0x1b742d588d302d6 0x5241bb82570626)))))) (q (q (q (q (q (w 0x16246d588fb09aa 0xa7417242578a56 0x13e425384ad0d5a 0x10341e6856e853b) (w 0x31d427884ef080e 0x1ddc121824f053a 0x14ac2ec86370db2 0xff2127c7db1016)) (q (w 0x93c36e8b791636 0x1a0c47989910456 0x1e943ed880b0c3e 0xe3c2958cd510a6) (w 0x1d3a127c5350a66 0x157c51683a5176e 0x1aa42c684ab094e 0x52443e8533049e))) (q (q (w 0x1f6c3d28863071e 0x21420a4c52b04ae 0x174c0a4424f8512 0x2c1462a848c8293) (w 0x5260a4812084af 0xa763578b5d0b45 0x22ec28e861f04ad 0x211a12bc6370a32)) (q (w 0xc4e18e832106f2 0xdde203861f197d 0xa7212bc2570db5 0x10a445f4379871e) (w 0xa1436a86a30bea 0x174c12b86db0c6e 0x5260a481210c3e 0x352212bc2850d45)))) (q (q (q (w 0x1d4c1d183730712 0x94437e8711135e 0x27442998535138a 0x219443089190fea) (w 0x1c04616438b8ffe 0x31c14e846d07fb 0xe3c256887f1186 0x10943258512884b)) (q (w 0xe3c5e684a70d5a 0x36ac1c58dab11f6 0x336c444438b91f6 0x202c3ed87a510c6) (w 0x21fc57f88c2884b 0xe2c6a68a1710ca 0x25ec21288fb1b56 0x13e445d8519043a))) (q (q (w 0x2354078438b89aa 0xe3c5e644259b96 0x1092236c513089b 0x4842e981490716) (w 0x1dbc285870c884b 0x21fc57f861d1186 0x15ac23382568a23 0x144e2858801189e)) (q (w 0x6ec18e89871075 0x21344e889191172 0x10942e988650c96 0x1e5c2d5455f8292) (w 0x2cf414e86d90646 0x1ea43ef880f0512 0x1e6a2f9c5ff10aa 0x1f8427886d502da))))) (q (q (q (q (w 0xc7414282cd06c6 0x17cc50a86df1086 0x25ec1c789910bfe 0x174c090838b10aa) (w 0x17ce2af8149084a 0x192c6d5846d142d 0x25ec2af85f309aa 0x246a236c1490ba6)) (q (w 0xc742afc2d90332 0xa244cc8bc3105a 0x17fc42986d505f6 0x230c4e486ae8be7) (w 0x21f430ec2890366 0x27144c886090be6 0x202c4bd838f11e6 0x222443187a50fb6))) (q (q (w 0xe2c212846d10a6 0x11b62e981210292 0x1442181c30310c5 0x23cc4c8853d0456) (w 0x285c47d8dab101e 0x144629583030d7e 0xc5413d84890d45 0x14fc2a086d50ade)) (q (w 0x17cc289887c8be7 0x18dc327864d1186 0x264436d85ff0c12 0x1f6c3d28889138a) (w 0x1a0c18185111016 0x174c4bd838b0a56 0x203c1bc8b788717 0x285c47d8dab1296)))) (q (q (q (w 0x22b21bcc2890dbe 0x2224326838f053a 0xde440587db0f4a 0x364c12a83250512) (w 0x25ec18186df0db6 0x11b42e9838b0a56 0x2214ec1490242 0xa0428c831d1a96)) (q (w 0xa0628e83151176 0x15342a888e116dd 0xc4c42c828109d2 0x147445d8919063a) (w 0xae2140c895111a 0x19c16684f11462 0x22e418e8313108e 0x109442c864b1232))) (q (q (w 0xa741408895111a 0x285a090c1210292 0x225444681210a56 0x12f2090c149053a) (w 0x129435741499462 0xc3c19783608503 0xc0e0098bec853b 0x271459680d9138d)) (q (w 0xa2406382c90d5e 0x1b521bcc6790b12 0x22aa1c5c62b062e 0x2e146b98d430632) (w 0x31541bb86d509ea 0x146452d43778c3e 0x11b613182f2884b 0x1b5434b842511a9))))))) (q (q (q (q (q (q (w 0x372c46a44258a32 0x5fc59544a58daa 0x48c4828cfc8a23 0x85c53782f702ee) (w 0x144e46d8c750efa 0x17ce2e9899110d9 0x13ac0958cf90ef9 0x195410782f68cab)) (q (w 0x187c2898a411176 0x230c2e9886c8cab 0x1fbc3dc881f16ea 0x229444885891b3e) (w 0x17ca360c4f90242 0x37422f9c8a51592 0x31d4187877d0c42 0x1b042f988db0a26))) (q (q (w 0x144e09088910b12 0x217445284f91401 0x20da2f9c1210a26 0x217414483011876) (w 0x144c45288a30736 0x22945b185f30242 0xe6e090851310ba 0x160c0cc8379106d)) (q (w 0x22fc44c885d0912 0x14642128da50622 0x228c3f787b9103e 0x1096090839b1122) (w 0x13e445d821d19b5 0x16243f787b9103e 0xc4432a8899094a 0x239c22e8978894b)))) (q (q (q (w 0xd9465d81911972 0x20dc58282d912d6 0x1b443668a4519ba 0x144e14284f91176) (w 0x1b541b2819511a9 0x17cc18c81488be7 0x22641bc883705b2 0x13bc27883770e7a)) (q (w 0xe3c252885d0a26 0x10942e9828510da 0x1fbc3dc881f0736 0x52609088911146) (w 0x5221bcc65d0d45 0x2b5c363439b8a7a 0x221c284838f11e6 0x22942e9886d0736))) (q (q (w 0xe6e09088910b12 0xc441978d4b05e5 0x23cc0da861c884b 0x12341bc8898894b) (w 0x17fc2528415138a 0x1fbc3dc881f1322 0x109442e888710da 0x14f42a685511972)) (q (w 0x5241cd85d3050a 0x48609088910b12 0x52628b84850af9 0x12d21bcc4bf0969) (w 0x25621cdc57d07a6 0x1296445888f1a8a 0x7b2289c2c51369 0x1d9428a461d8f06))))) (q (q (q (q (w 0x358a360c0570cab 0xb34366c7e10136 0x2202368c4b50752 0x2e0445246f1877e) (w 0x12146d14765913e 0x1db667587fc8ed7 0x21643b7c8b9108d 0x19044fd805c8ee3)) (q (w 0x1a1c23387738b12 0x1ab425447998c82 0x6642668ba48f37 0xe4429a88bc9023) (w 0x60c25685670ada 0x22f608381090172 0x22f46e080df0035 0x22ec3138b2f03d6))) (q (q (w 0x1f8c40983bd09f2 0x6c13c800e917b 0x34dc0dd821303da 0x1e0c1f4839d0b5e) (w 0x17dc62889ed080e 0x84e0f58d81140e 0x321c29a83911b41 0x2e42d081b51676)) (q (w 0x1eec09881950216 0xef445e82130bfe 0x204c2c482d9008e 0x204444087e30f5a) (w 0x131c32986510c6e 0x124422b85f88427 0x7b41f4878313da 0x234c2d581bb073a)))) (q (q (q (w 0x162428e88bb04fe 0x281c4f6805c917b 0x1762c481eb117a 0xe741f489170921) (w 0x42c0a389fb0b56 0x17431287bb032a 0x20442c482d9008e 0x211202ec4c70426)) (q (w 0x1d2c5818213858a 0x204c2c48a170a56 0x17444987e30f5a 0x131c09085d70d66) (w 0x21a02ec1210bae 0x115427b89bd0256 0x1dcc1ce89ed0922 0x1e0c2fc474b9286))) (q (q (w 0x27b424881ed08ae 0x9fc49e87730376 0x11c28e88bb0c4e 0x175c359881105b2) (w 0xfa222bc05d0242 0x7ac50389ed14ce 0x1acc40888bd808e 0x115c02e81210bae)) (q (w 0x13c44c789d488af 0x1e62248c49109ea 0x175c02384570bfe 0x175c263805d0242) (w 0x18043cc44578242 0x2c6c39c48e190fe 0x14ac12282710aca 0xe7423384b50d16)))))) (q (q (q (q (q (w 0x2ec449e89430ee6 0x19043cc861311f6 0x204402384c711c2 0x17409085d70d66) (w 0xb14140405d88ae 0x356411181b11082 0x245c35486ad0ade 0x2e405981910952)) (q (w 0x1da406f81070212 0x22ec45f827f041a 0x2ce16c84f90a3a 0x22e419085330149) (w 0x210469e8a99058a 0x340c5428afb10a6 0x31442038d370ade 0x1f6c40580ef140e))) (q (q (w 0x28c408340a58f4a 0xc6420384f502f2 0x2cc0528311117e 0xb6402381eb1b82) (w 0x1242052c81110fa 0x42c0848147122e 0x18943dd851f032a 0xb6402380a50167)) (q (w 0x902052c4c71022 0x28740a3c1b114c2 0x147445d88bf04fe 0x279c1f989ce82f3) (w 0x5e60bc84578ffa 0x9fc1ae831d1b15 0x5e422b88bb0da6 0x22243e1888b05b2)))) (q (q (q (w 0x175c359805d014a 0x88c3b7405d8242 0x29fc0c88917001e 0x216406f81070212) (w 0x9fc1068b650efe 0x11c28e88bb117e 0x131c44d864105b2 0x22f444d40a59b82)) (q (w 0x22340f580a5098e 0x175c359881100ba 0x11c26380b30242 0x175c359881105b2) (w 0x36043bf40a58242 0x2d92059cc5b181e 0xc4445d827f1b02 0x9840d681da8923))) (q (q (w 0x285c295876c8ed3 0x9fc1ae476f8c82 0xc443b687739176 0x246445c831d10b2) (w 0x14ac2638b03108e 0x190405288951ae2 0xb6402e888d1136 0x17635981210bae)) (q (w 0x9044d9820f10ad 0xa0425681b107da 0xb2406389a70d5a 0x29640987e31062) (w 0x20923b6c20f18c5 0x103450c47998592 0x12ec4de8d5901ce 0x1db43a583db03d2))))) (q (q (q (q (w 0x1741bd80a3014a 0x146428f84f90b12 0x8342eb81eb1b82 0x22fc09088bb04fe) (w 0x3592073c6b30a3a 0x484073854d09ce 0x29659b80a481cf 0x6c41648079134d)) (q (w 0x83c3b682410eea 0x1bf203cc27f041a 0x1bd40de86dd02d6 0xe8c3a78753166e) (w 0x23ec1de85a306d2 0x2ec449e85891b56 0x7a64a1844b0c82 0x214441c81c1017d))) (q (q (w 0x22e405f883e86f7 0xb34320837b175a 0x7a40d881b303da 0x16246d588fb0896) (w 0x6ec3208bb11286 0x190403c86db127a 0x9fc07383e5014a 0x4842eb8dc1117e)) (q (w 0x13e42c481eb00ba 0x22ec10e85190a3a 0x231403c40a58d66 0xc540c64079841e) (w 0x2fe3b584bf0daa 0xfb438485070959 0x6cc0da82ff0df2 0xa0415084990936)))) (q (q (q (w 0xb2406382890d5e 0x1f8c418888110ae 0x2b0a073c8130f5a 0x29942d98a191a06) (w 0x7a662884f107ae 0x101c503437b9252 0x1acc09083db997e 0x62407c40a5814a)) (q (w 0xe4438089af008a 0x3642568b4b161e 0x87443e80c7134e 0x202c27c88bb0a32) (w 0x20b416487a50fb6 0x2fe0f580be87cb 0x30ec4fc82291671 0x2a645d689b31862))) (q (q (w 0x32fa3a5c2c90512 0xf941ed476b880e 0xef4359805d014a 0xdca052c1210bae) (w 0x3645a58bbb0e9e 0x1dd616480c7134e 0x20c444982c91b2d 0x204640987ad0fc6)) (q (w 0x26ac1c4824b0f4d 0x23b450b8919166e 0x1dd44178601137e 0x2ec46d58943127a) (w 0x92e3e1881111f6 0x92c44581791111 0x1acc2eb83bd09f2 0x2943e1897b00ba)))))))) (q (q (q (q (q (q (q (w 0x1f0c40841798242 0x20bc67b88548eeb 0x1b5417d831108ae 0x22223d3c7c30eea) (w 0x5e43d3888b08ae 0x484052897b0f86 0xf92052c05d0d66 0x22ec313897b0496)) (q (w 0x11045d1417989f2 0x15c32a8b3687cb 0x115e0da839107da 0x1eb43f188f1190e) (w 0x157435f84d51026 0x6d420e83e48cab 0x321c5d886871286 0xf9632088fb11e2))) (q (q (w 0x4c41de855d0caa 0x1acc05285ff0f76 0xc2a32ac1210bae 0xb843868bd70e8a) (w 0x1afc073839107da 0x1eb440987bb0262 0x16840da82c90fc6 0x162464385ff1062)) (q (w 0x1acc02e80a50bfe 0xe8a073c6550242 0x11ac02b83690ea6 0x1a1c5cb8943036a) (w 0x23ec4788c871762 0x39c1b4c64107ca 0x2942ff87bb0262 0x4842eb83bd0d66)))) (q (q (q (w 0x19562c4877481cf 0x110402180810ec1 0x1a1c4a1893d048a 0xf9402880530d12) (w 0x14e29e839a8087 0xda4021850b0495 0x39c32a87c30b12 0xef402e80a50bfe)) (q (w 0x167a021c1210bae 0x31da040c5a108ae 0x31c04086a90d56 0x1afc26a855d0592) (w 0x1e943ed880b0bfe 0x2063dd8131105a 0x30ec4fc82290179 0x21041438c5701aa))) (q (q (w 0x48c653852b1986 0x3643a588530f66 0x1e943ed880b018e 0x189c3dd82c91116) (w 0x20443e8a2710fa 0x1acc05281790bfe 0x48444585d7077a 0x206021805d105a)) (q (w 0x2e6c604872f0f01 0x279c36e841d1256 0x167c34386890ffa 0x2044bd87c31112) (w 0x17fc02187db1116 0x10e09084d5014a 0x146409080bf0bad 0x12fc4c240818d66))))) (q (q (q (q (w 0x175c04087bb0a7a 0x2da040c1210d66 0x1dfc07483d709d2 0x216445c88471b82) (w 0x22fc13f8491041a 0x147445d851f019e 0x226c32086b30bae 0x10c0f5888d0242)) (q (w 0x1dac05940a580ba 0x35640f3835a8167 0x7a45b7827f1b06 0x101c69b806b0336) (w 0x7ac6e08a0718a2 0x349a05ec1210bae 0x368c27a83d307c6 0x175c05e88bf080e))) (q (q (w 0x2f60f586b30242 0x19c18c8d3706f5 0x175c6e080b3017a 0x2234320805d0d66) (w 0x226c05281eb0102 0x167a02ec1210086 0x3092040c8f107da 0x48c48b84f51b86)) (q (w 0x2062c48080814b 0x29442c8ae90936 0x17fc2c488170fce 0x1eec28f80590262) (w 0x10c44686b300ba 0x2234320814680bb 0x22342c485a1112a 0x22fc13f88950c02)))) (q (q (q (w 0x1acc3b7851d1176 0x226c02e8895111a 0x14a052c1210086 0x4842eb8519097e) (w 0x1d1c39d40538d66 0xb3417a87708167 0x1b7418e87731a96 0x22ec11a82390da6)) (q (w 0x14c3b7888d0c82 0x226c02e8895014a 0x1acc0908043111a 0x2041468c228087) (w 0x2963088be680bb 0x1df205ec0c107d9 0x2fe107876d118a 0x3743e389ef0575))) (q (q (w 0x32e41a5877d081a 0xd740c88d031b02 0x9fc10680bf06ca 0x224428e88bb117e) (w 0x12aa05fc2d903d6 0x3641518b0f0b3a 0x39e1f1810a81bb 0x1acc09080bf07b5)) (q (w 0x26cc4d740bf8086 0x1e4587839110ba 0x269c25688bf043a 0x207c27c851d1176) (w 0x31c06c87ef0f72 0x26ba03cc8370592 0xf6a06ec61101ba 0x228c35980bf00f2)))))) (q (q (q (q (q (w 0x1a2203cc0430242 0x2fe32288d3048a 0x1eec098858900b9 0x207c35980790bfe) (w 0x17602188910fde 0x1ce44638b1b166d 0x894138819f0e6e 0x344c34488c90712)) (q (w 0x1ee440f8a1d017e 0x226431c86010fde 0x14c443805d113e 0x10e09080431122) (w 0x34aa029c28910b9 0xea02ec2fb0622 0x153c373403b81be 0x37e2078d7680f3))) (q (q (w 0x160a090c2d906c5 0xf5c54a4147832e 0x153c0bd817709ee 0x199c1a386e882f3) (w 0x199c0bc800c833f 0x153c03c8d870dd6 0x1bac3338d0883cf 0x7a603c83d71b0e)) (q (w 0x79a112cb89112d 0x79e021854f03d2 0x323a0f4c90518a9 0x10b427b42458602) (w 0x5b40a288aa8497 0xd1e13f835a828b 0x422059c0b304e1 0x28621b4c17102f6)))) (q (q (q (w 0x5e41eb88e71202 0x342c361417984d6 0x1e40bc86ea86f7 0x5e60f385d70086) (w 0x13c20f3c5911589 0x1184480439b8862 0x22c044867a87af 0x11741bf808687b7)) (q (w 0x269c411437f88c2 0x102409684f687c7 0x104a096c08b002e 0xcf45b743e588ba) (w 0x32405e44418676 0x13bc64984f6817b 0x1bac1eb89ac88af 0x192c43643d78dce))) (q (q (w 0x1cf422b449190ca 0x5c0764655896a 0x195632a84b68da7 0x323a39cc1a90079) (w 0x1b9c19d833d0cde 0x33fc42e466f8dd6 0x1d2e1c7886c8e8b 0x29441df8a4910cd)) (q (w 0x1dae0088d168ec3 0x1dbe3e186391131 0x22923b8c43b0c69 0x76a3b9c89d0c82) (w 0x1d84687426784ce 0x34923b0cd0b14a2 0x1dd627884ef0e7a 0x16241df8a3910d9))))) (q (q (q (q (w 0x1dfe35b86548efb 0x1e962cf838f10cd 0x5e60bc85d50efd 0xd923bfc4330d4d) (w 0x1dfa0aac155029e 0x554294477f8876 0xb6c14281558efe 0x18cc34e477f82f2)) (q (w 0x2864206845d08a2 0x19c0328713066a 0x1cf425e80eb1462 0x131427884ef0eea) (w 0xb6c3bf81790d7a 0x272c50783f08eff 0xb23d3c4d1008e 0x3ac1d683a9066a))) (q (q (w 0x131425b84b50da2 0x13243d386548da3 0xefc69a465582f2 0x212a3d9c77f0a12) (w 0xa245f186d10586 0x20dc44f80c70efa 0x1dfc3a286550f66 0x1df627c88c28cab)) (q (w 0x103469b833512dd 0x31d42778da30d9a 0x17fc30986110efa 0x21ac4eb89cb141e) (w 0x1fac3da86d11a1e 0x1dfc44e88a51036 0x1b4645c88488d9b 0x22943b985890d9a)))) (q (q (q (w 0x19563bf865510b6 0x1292366cb451471 0x221a32ac6550efe 0x1bc6442887d0de2) (w 0x195616d877f0caa 0x5dc0bd8a9509ed 0x13dc22e84c5001a 0xc74373895f021a)) (q (w 0x5e435e86eb0676 0x19bc1eb477d8caa 0xb6c32a877f0efa 0x19bc4dd83d68cdf) (w 0x15ea32ac6550efe 0x32740dc8365047a 0xa140fa81f70352 0x133c16e86bc8af7))) (q (q (w 0x1df616d86bc8cdf 0x5e632a81790982 0x6ae6a181ab0bf5 0x123232ac8f503e9) (w 0x5e23bfc6a7156a 0x10bc31841798d62 0x1ed64bd86ae8f67 0x222c444898d10c5)) (q (w 0x6f42d6481190fa 0xb6449841bd8c8a 0x22ae11f8b0a8b5b 0x30221f3c16d07cd) (w 0x23464048bd882e 0x23262a28ce49187 0x338220bc4171b39 0xa2469448e1859a))))))) (q (q (q (q (q (q (w 0x24063158b0491f7 0x1dba498c1231a9d 0x16540de476f8b4e 0x16562ab881c837b) (w 0xb22f8c5f111a1 0x5d468a402d8026 0x1bce19786f2903b 0x2aa213bc3b704ed)) (q (w 0x9e421248d18f06 0x25e60958b72884b 0x3723b3c44f0ecd 0x10bc64640dd8c26) (w 0x2c413185fd1a06 0x1b9c2ac809f0b82 0x19a403c8bfd126e 0x98e341876e80f3))) (q (q (w 0x6e23b7c5511a31 0x193c38348d191a2 0x184c0da88f08c9f 0x23c606484a88e0f) (w 0x2b9c38388cd1636 0x32428584a8926f 0x121e2438944932b 0x1de24a2cb370101)) (q (w 0x1de600780130022 0x2d7a4d5c6391319 0x1a7a268c2dd09a2 0x323a4d6c6a51496) (w 0xaa4dac85513e6 0x297a2bdc2db0af6 0xb4c66849bb85b6 0x1ff44e283f8937b)))) (q (q (q (w 0x27262688834938f 0x1dc24e7cd2f1091 0x103c2fe49d58862 0x27ee207839293df) (w 0x283e28581890acd 0xbd2513cbf30435 0x9840f74a3589d6 0x18d43b888e29483)) (q (w 0x1dc60a6819a8c6b 0x34c2471c36306ba 0x27c15d4a35946a 0x18d611f86349493) (w 0x292e25a873d09dd 0x4a420685f10019 0x17c64ea84f109de 0x2112528c5b309ed))) (q (q (w 0x267252dc8430c02 0x443b7433f867e 0x278a3b7c54d0aa2 0x15342a884b1013a) (w 0x1d843e188108963 0x29f42784761985e 0x2ea443f481189ee 0x29424cec88110c2)) (q (w 0x278e25a84b70e7a 0x1dbc16a833f0961 0x13da258c2d5067e 0x1814112476f9a4a) (w 0x29b2112c6c70d8a 0x1fc2528c98101da 0x1f6620787d90cba 0x7d2236c46d05ed))))) (q (q (q (q (w 0x2bea13dc27b039a 0x1fc607282d71492 0x19dc14285d10d4d 0x10dc21d84650f96) (w 0x48c35885290866 0x10241d984f709de 0xcfc04d809d1032 0xcb43f082b70962)) (q (w 0x1026168893b01d6 0xcc419789170019 0x36046b18dc70256 0x272c204877513aa) (w 0x86c216839888cb 0x22409480830726 0x17440aa44b18116 0x245e3b087cb850a))) (q (q (w 0x268c44e89d710d5 0x17f4524c5ff0c6e 0x371c6b1840f118a 0x1bc4016832f042a) (w 0x20d416189f894bf 0x298642482871092 0x17dc206832f0cfd 0x17c410b8c0f1b8a)) (q (w 0x10243ba87cb08ca 0xb2232c6b105b6 0x16cc0048331065e 0x26945af84b70f4e) (w 0xb6c20484c50baa 0x119448b45f18d62 0xb6c20485f10eea 0x29246ba44658d62)))) (q (q (q (w 0xb452f832f0c5e 0x17c62a8854d0de2 0x7dc04f8dc70e71 0x1f64264804903ea) (w 0x17c401582850ba2 0x15442a686b105b6 0x17c616d8a7308ca 0x71c33fcc9d05e1)) (q (w 0x7dc04f809d04c2 0x1744264804903ea 0xb6c3b0802b050a 0x1e0c0d4867e8e73) (w 0x19fe02385ad03ea 0x2fcc17c81b91481 0x9b23baca510256 0x19fc3ba8211038e))) (q (q (w 0x19dc016832f04f2 0x1ce426285d516be 0x11942a685510be2 0x71e35882db0812) (w 0x233a136c03f17dd 0x10263d487df101e 0x119613e833511c5 0x229444e8d011205)) (q (w 0x28043a245f1911e 0x1bc42f88509094a 0x98413489ee894b 0xcd43f082b703a6) (w 0xb6c0168761094a 0x71c0bc85510a9a 0x12432a41d38d62 0xa142e884c9135a)))))) (q (q (q (q (q (w 0x74c252c2db0056 0x71c0bc85510a9a 0xadc12d88e283a7 0x1d922f8c7f1066a) (w 0xb42f886f11a7e 0xac358852b05b6 0x15342a881d3098a 0x5e20e3c1c702f2)) (q (w 0x71c0e9c54f17f6 0x22404589fa838f 0xc346b480828be3 0x210232ac5f10252) (w 0x20c233fc84b139e 0x1f239cc82d077e 0x146c68d407d850e 0x1d9611e81b88ec3))) (q (q (w 0x17442bd866f0091 0x1dd62a086548af7 0x11fc1d3891d0dc9 0x1b9639c8834874f) (w 0x35f46b183a70059 0xb63c1806b035e 0xe9e0348517194d 0x218a39cc5d10cdd)) (q (w 0xe9c6df44918922 0x19dc316802c8f4f 0x1e9c17881290246 0xb61878009061a) (w 0x19de094817b0011 0x340cc84530b09 0xbc4196832f13c6 0x145c28d830f0416)))) (q (q (q (w 0x12dc33b8a4b0e7a 0xcbc016400d8a7a 0x269454181491432 0x2b7c25b8677001a) (w 0x1ac40e3853d0982 0x3429e8178801b 0x16f2006c1d3038e 0x16da016c5b908c2)) (q (w 0x16da0a4c45d08b2 0x28d20bcc5bd11ea 0x22ec28f87bb041e 0x327a0e9c51d062a) (w 0x16e40ea81ad1ada 0x82e5a78886835b 0x4218acccb15a9 0x2a2233bc9f10cda))) (q (q (w 0x9a433e47a78b96 0xc523e5c5bd0b6e 0xc560098011007e 0x1f6618686550052) (w 0x238e009801104d9 0x245e18686550052 0x7ba4f1c2db03e9 0x27be16d81cf04f2)) (q (w 0x9b21dac3b51165 0x13bc63a85ef13e2 0xc34006891713aa 0x12d435b87ca8bdf) (w 0x1ac418685ef199a 0x89468748b3801a 0xbc417d82b1185e 0x4a4691821103aa))))) (q (q (q (q (w 0x1ac42f788b30012 0xdfc2db4211801a 0xadc35b81d71396 0x12f426480ed05a2) (w 0x84404583b9096a 0x3b600686b1061a 0x24143ea81231211 0x84618687d90cae)) (q (w 0x4a40bc837d007d 0x16f21bfc4ef09e2 0x26b201ec03d007e 0x4c1d5827d0cc6) (w 0xdfc21884b102f2 0x342e18211007a 0x22108c6b1061a 0x8444c480110252))) (q (q (w 0x3407685c312ce 0x27c47385b88013 0x25e413640ed82f2 0x27542948d0302a6) (w 0x13dc278842d081e 0x2312108c6b10012 0xbbc1368c7513aa 0x1ac400482110256)) (q (w 0x34198832f1a46 0xcc468342118012 0x2772108c0090422 0xee4692424b8496) (w 0xbbe006814909ee 0x84417785cb0019 0x3b2108c009065a 0x342e182ef8662)))) (q (q (q (w 0x170c4b382110012 0x236a004c00d0422 0x1f4a108c12b0496 0xf420780130cda) (w 0x1dd2125c0ed061a 0x341d3824b0662 0x1612125c0090d62 0x25e40b880cf099e)) (q (w 0x2242f887750106 0xc366e480650d62 0xeae3ea840f0fa5 0x1db400788ab0051) (w 0x16c456f443191b6 0x123c18684310756 0x2435883a71b92 0x92e006824b0b92))) (q (q (w 0xbbc186c6550ced 0xbbe00686b10496 0x44686823d0051 0x372435b8c9902e2) (w 0xbbc2e486b1061a 0x92e004800d0496 0x224076830f1955 0xdfc1be85170726)) (q (w 0x343e58211007e 0x342e5824b0012 0x1af41ec804885df 0x97c33782db03ea) (w 0x7543e580ed035a 0x6440881290022 0x24125800d0b96 0x188c2fb41ad85de))))))))) (q (q (q (q (q (q (q (q (w 0x195c6e4824b841e 0x81c07682f085df 0x298a103c5c30112 0x81c009833112ee) (w 0x1d8428b830f0506 0x170c108803d06fe 0x3400481ad05de 0x440948810840f)) (q (w 0xbbc10380191312 0x2400681ad0b86 0x81e1dc8ade835b 0x26004800d035a) (w 0x6b613082650b71 0x84612f825b0b71 0x15041ee800f0079 0x98651382f8807b))) (q (q (w 0x11b2177cccd02f1 0x8542fe84ed0c6a 0x16da186c0290cda 0xbba1bfc45f08c6) (w 0x3b469181ad129a 0xbbe006800906fe 0xe5c29e84930879 0x18b416d81f5079e)) (q (w 0xbc427484ed061e 0xbbc00c81d505f2 0x348c0d6821102f2 0x34004837f01da) (w 0x6b6358800d0b96 0x371c4c0830d0021 0x3b40bc83b7095e 0x6b435885cb06fe)))) (q (q (q (w 0x86a0d6c00d0012 0x15440d641d5845e 0x15cc14e41ad8012 0x198c13e897d151e) (w 0x844008803c8423 0xec4252403d86fe 0x241bf8179007a 0xf600681ad0b86)) (q (w 0xf20d6c08904c1 0x2fea004c0090aa2 0x846004803d8a9e 0x13dc277814b0259) (w 0x74416a8cbc825b 0xb563368bea84c3 0x1baa177c55517b9 0x24d217cc33b0a9e))) (q (q (w 0x1814450430d8aa6 0xed400943a7912a 0xd6c0ef82408757 0x49c40841df84fe) (w 0xd7c11b8362824f 0x9066aa82e8846f 0xed6338833b0ddd 0x101c08e89050799)) (q (w 0xf3663a84ef09e2 0xf3e211841d0ac9 0x2afa0c3c18715b5 0x73438243d985b2) (w 0x10763c7836087bb 0x231a218c5cd1719 0x53418d446d97d2 0xd741b1830f047e))))) (q (q (q (q (w 0xc6e2e582d4829b 0x32521f5c9ed07d5 0x2ea442643a98752 0x2144517884c894b) (w 0xea600b83a88963 0xb2276c38f10d1 0x18f449645178396 0x129625288548aa7)) (q (w 0x76a2aac1c111a5 0x15522d8c5ad0352 0x3c47145558c8a 0x17c65f088668bdf) (w 0x30ca258c4b110ad 0xbbc2f745fd81c6 0xc34177c54f05f2 0x237c01e83d685f3))) (q (q (w 0x274c17c82ef0a9e 0x48201ec2ef0a9e 0x443bd41218322 0x1baa177c013001e) (w 0x4646a942f98682 0xd06009876a861b 0x8e611c823f06c1 0xf5e31187dd0d3d)) (q (w 0x56e0ae815b055d 0x213a2a7c63b0ff9 0xfb425546239852 0x12dc07185ee8c6b) (w 0x195624b887a8c8b 0xb2414680bb0545 0x73c13c81f48177 0x1c1601e80428cef)))) (q (q (q (w 0xb6402385b103e9 0x16b40e581b88b63 0x11c14282d919be 0x77c26383688ec3) (w 0x1d8411e82310476 0x337c2d6809d0322 0x11c16c8677050a 0x7cc13f81b883bf)) (q (w 0x52420945ad83ea 0x9862e582608ec3 0x27a3b5c28711dd 0xaec15c85470a86) (w 0x13ec442476d9606 0x320a3baca1310f2 0x27dc42b477b8c22 0x214a3c7c851109a))) (q (q (w 0x1b6a3e5c8571286 0x21aa3b9c8a50ee6 0x181443947d5871e 0x2b2445247d990f2) (w 0x204656c88488fbb 0x22ce452852f10f1 0x212c462c64114e1 0xf441e48db9082)) (q (w 0xf440f48e39096 0x132c4dd49179006 0x127c24e8be48997 0xa1c3578513055a) (w 0x1ab416482a0893b 0x5e40be84b8893f 0x17244a6c4b506fe 0x25f626289798762)))))) (q (q (q (q (q (w 0x2626259817d02f1 0x177e3ea85df10f1 0x248a4ddc5091149 0x14ac1364923897e) (w 0x4c008800f0dbe 0x1941078c969397 0x241e2e8890693a7 0x275624b850113d5)) (q (w 0x4c00780111301 0xc5600783149303 0xc540068b0d1009 0x130418184c50ef2) (w 0xc564c086b71302 0x29720b4c5c702d1 0xfba4eec2850ba6 0x27fc00d43ef8916))) (q (q (w 0x2324158856f07de 0x27425f84bb0a56 0x3c01f80391432 0x9b2464c0110026) (w 0x17ba136c011001e 0x125c5cf45ef9252 0x130c56e838f1253 0x201446487791302)) (q (w 0x9b6009826d0a7a 0x20141368b0d0605 0x14ac64448c9807a 0x4c007803f192a) (w 0xf440283030022 0x274047826d0306 0x23e46487791432 0x28644c0c4c707b1)))) (q (q (q (w 0x27ec5898adc93f7 0xf4402826d0606 0x23e04788c90ef2 0x2a8459a88090acd) (w 0x232629784fd0ef3 0x6e4b585bb0035 0xb6446487b70622 0x28543b18b1315ba)) (q (w 0x20645ea82870152 0x243c36d831d04aa 0x44007802f0a5e 0xc0c0478cb90026) (w 0x18dc5d948c984da 0x17fc18385f516ce 0xbc3cf89a30d8e 0x2a455087570e9a))) (q (q (w 0x91452b479f850e 0x4c008800f0ec6 0x1054203879e93f7 0x32e4464875b1946) (w 0x2f541368303011e 0x44009800f1032 0x9fc11881ec8f3f 0xbc43cf821b0463)) (q (w 0x440078039013a 0x1e7e56e82d90026 0xc8415080a7150d 0x1d8c12289fb1172) (w 0x2f5414380a90f3e 0x3c3ab802f1032 0x23c65c80130022 0x1e7e18e89ca848b))))) (q (q (q (q (w 0x9160478cb9048a 0x2b42b785a90d5d 0x248431b871f0162 0x3c3ab802f0dba) (w 0xab415780130022 0x23c18e8cb9050e 0xc0c0478cb91536 0xb6400d82af84da)) (q (w 0x44007801315ba 0x368a00dc08f1972 0x1c142e681eb0926 0x86c03587bb0b5a) (w 0xbcc49882311176 0x6c45c876305e2 0xe404e82af12d6 0x9b418a808f1972))) (q (q (w 0x2b7416c88c90eb6 0x4c00782450f6e 0x1e7c40c401b8022 0x32e40098011001e) (w 0xd6408141eb811e 0xa840d880b903da 0x6c16c82fb053e 0xe450c809d15ba)) (q (w 0xa1c00780110026 0x80a00dc1eb17aa 0x6fc1758a570442 0x1c642b781611232) (w 0x248445680b10e42 0x26cc5718637153a 0xbc45c8af50642 0x4c008800f0eae)))) (q (q (q (w 0xdda058c28701aa 0x3c2dd410398b2 0x23c65c80110026 0xc1c03189ae8463) (w 0x2a8438881b1053e 0x10c4b7865103e2 0xa140b481030ade 0xbc04e82310682)) (q (w 0xfc3ab80390e9a 0x2c43b1875b01aa 0x4c00780111192 0x2f541438a9d0c6e) (w 0xc540478cb903d6 0x16fa017c26d0606 0x18ec2b783410b8e 0x18dc01782ef0c96))) (q (q (w 0x4c007803f013a 0xbe0478cb90022 0xbc04785ef1971 0xddc503401b8036) (w 0xbe20386250a3a 0x6c16281eb0f81 0x2dbc0098011001e 0xf3c253400f862a)) (q (w 0x4e30586c28023 0x6e30683070d89 0xc5201cc60110c9 0x2ea4421403f9832) (w 0x23e27d89f68087 0x246a04ec38f104d 0x95436f40b185b2 0x26dc3e441038db6))))))) (q (q (q (q (q (q (w 0x3a019c033006a 0xfba0b4c5590aae 0x32420f5c4cd008e 0x8c600c80690872) (w 0x3a122c8bf06bd 0x1af2136c6630cc2 0x2f3a14fc2dd0992 0x372157c1d10b8e)) (q (w 0xcc41b040dd8286 0x10a42fa42dd861e 0x195c31086a105df 0x21c042800e8607) (w 0x287443a40838106 0x18ec44d408590e6 0xc1e0bf8a02810f 0x12f425b83b109a5))) (q (q (w 0x77460185b8862b 0x3b21a0c36506be 0x19f20b8c17118ca 0x9e40ee85b9005a) (w 0xb61a0817106ba 0x1ac292827f1bb1 0x7760f2836482e3 0x3a0f2c331001d)) (q (w 0xf3e33583418cda 0xfbe44e8c0110e9 0x12d20bcc37f02f1 0x150c2b7c4b91312) (w 0x16b61db85a9896a 0x16ee19e833b001d 0x21422c9c5931601 0x1b722dfc83f142a)))) (q (q (q (w 0xbda2f7c6530646 0x186c65242f7842e 0x18c36286c718d2 0x18363b9888e8c17) (w 0x1be2310c30f05e5 0x287c433465397d2 0x21e451c885e8e9b 0x1d5e354849710ea)) (q (w 0x2af23adc17f001d 0x11742fd47638cd6 0x196c0f247738bee 0xe1c466479f8cba) (w 0x163c0e243878dea 0x36ec343458f8b12 0x50c5fc46438c86 0x3642ce80bb054e))) (q (q (w 0x37205dc0c70592 0x2ec25589990d5a 0x2ee06382c90c26 0x37632d865d001d) (w 0x15262a4854b001d 0x3a3dbc52f13cd 0xd264ed89c10692 0x61e2b381870ac9)) (q (w 0x1f060cc84cd0b0d 0x35ea40cc29b0955 0x2fd2464c6d5069e 0x2884351491b862e) (w 0x246e48d89249263 0x25be13e833b06c5 0x3a232c08908c9 0x105a4c4c6eb067a))))) (q (q (q (q (w 0x1cd43a3807b0a72 0x15ba20bc4470402 0xec45c5874788c6 0x1a7a2e4c4c50b92) (w 0x347a4e0c26904b6 0x52c17949cb8642 0x334c2a486ea93f7 0x2de05b80829407)) (q (w 0x281e04580890d01 0xe2a50cc2830efd 0xe2e03480650a4a 0x22fa513c49710e1) (w 0x335c35c4a358a42 0x290658988248d73 0x22c51f4a49909e 0xac235cc6b90cfa))) (q (q (w 0x18044404a3f8396 0x31c04e4a4b90fe 0x2946254809d894e 0x20da2abc55711bd) (w 0x151c64c46e58dca 0x144246fc08b0326 0x23a119c2830466 0x1514373408f8a5e)) (q (w 0xd161a2800e94bb 0x21b252fc3b70b6d 0x298e44c889f1752 0x19f412f804913c5) (w 0x172c28b81cb0b72 0x23ac1d8803d001a 0x1ae212fc00d0106 0x297c3d385bd03a2)))) (q (q (q (w 0xf400c85cb199a 0xb212fc00d04be 0x22c093402d993a 0x5243b74127802e) (w 0x49e2a881268293 0x3c657837f0291 0x172c1308015024e 0x49e13c825f001a)) (q (w 0x1240fb839b0371 0x2e2c1038cb71a4a 0x172c358854d0772 0xb6c12f8015001a) (w 0xb40fb4149824e 0x172c265804904c2 0x66c1ad402d85b6 0x1940678b0701da))) (q (q (w 0x342e58c9d0372 0x2e2a032c2db002a 0x27bc024800f0aa2 0xb40a4806503ee) (w 0xf400482db024e 0x97c00a800d0b96 0x16d469284f0805b 0x3c4d689070aa2)) (q (w 0x13144b381550092 0xb6c01585cb0982 0x343df8261050a 0x24ca016c6b1005a) (w 0x172c14f40658b92 0xb4093c00d019f 0x6e4034877e805b 0x2d4444341498eca)))))) (q (q (q (q (q (w 0x2469a415590fa 0x22746ad8b1310ea 0x262ae88310d62 0x49c43a84fb0e99) (w 0x6e61438a24824f 0x49a103c8451116 0x2600482df14e6 0x49e66684b314a9)) (q (w 0x16f40bc82b514a5 0x1fc212fccb5066e 0x22a41dc8b0302fe 0x1f8409342b58992) (w 0x132458188a9056a 0x19bc440412785ae 0x2f82004c5cb0012 0x219c03c88931a16))) (q (q (w 0x26358897d0012 0x23ba03cc113119d 0xb7e14382b58b12 0x219a1bfc0e50ed9) (w 0x140424b8a4d13d6 0x240068875113a 0x2a7437040098d62 0x74c06f439b864e)) (q (w 0x20c10d83e70c4a 0x1ac49d809b016a 0xd741af8713045e 0x229c3e783110de6) (w 0xa1c42280b5865a 0x4e20e9c28910ae 0x15fa09cc00f0cd6 0xeea1f3c199099a)))) (q (q (q (w 0x145e25b84bd097e 0x221a09cc2d50271 0x65c5de42d59376 0x172600488308aff) (w 0x20d2306c8b30c19 0x4ba33ec829183a 0x5c0974015802a 0x5e00b80cc825f)) (q (w 0x20a051c0a30105 0x32c04140cd8256 0x3a607480828197 0x20a092c1250105) (w 0xf45754083823e 0x4ae09281ac823f 0xba0d6c6b10625 0x1624321402f807a))) (q (q (w 0x190e59687668627 0x2c0a24ec2c50939 0x12fc2d446b98986 0x5940b58d208b53) (w 0x167c0d9838682cb 0x7121c3c6f70b42 0x1ab414041c58e5a 0x173442646e18d52)) (q (w 0x1dec15b8b3312b6 0x20940e88c0d05a6 0xa8c4fc88530182 0x1fec3e686ab0b12) (w 0x304151472d8f2a 0xe2423682a3851a 0x1cb42d085a30ef6 0x11b63ca87fb0f9a))))) (q (q (q (q (w 0x303431a82970d5d 0x11b40da89af0f9a 0x1fec4ca879515ce 0x18603084aa8e5b) (w 0x11b4396828d0182 0x2e44429446d932a 0x39415dccc50576 0x1ac442c87990582)) (q (w 0xce42ca89728e5b 0x20e4396885d07ba 0xc2c09d80f287bb 0x3944128d05018e) (w 0x1ac416682bb01a2 0x2c3c42e874110b6 0x213c0da81b3007a 0x11b435684970dc2))) (q (q (w 0x20e43ca87cd07ba 0x2ad215dc85b10a2 0x246400788550c3e 0xf7618e8335066e) (w 0xd8c07583190335 0xf7458a82b906ba 0x214c5fb884f0e0a 0x1f3416682851982)) (q (w 0x1ac442888570ff6 0x5f400743dd90b6 0xce44b986650572 0x21740cf89b1059a) (w 0x20e415d885707ba 0xaee35f86b2833f 0x31aa0cfc19f0d6a 0x313c2b343dd8a6a)))) (q (q (q (w 0x313c0c5446d8a6a 0x117c0bf855a8317 0x2bec00684b91606 0xb5c09384c901ca) (w 0x32d435b84b4824f 0x14bc427800d04be 0x97e18e86df0a56 0x3a42a6891d0259)) (q (w 0x340ec81d7191e 0xae415b8a4901d6 0x217409382d104be 0x67c42c88511072) (w 0xf40728a48825b 0x12dc2ac8c9a83af 0x314c0eb82b90d76 0x214441c812d0672))) (q (q (w 0x359a096c19f10b2 0x9ac007406380c6 0x65c231851106c2 0x235446b819f828e) (w 0x2774353861f0c56 0x75e142848b0ba6 0x76619c82cd06b9 0x1baa12fcc491049)) (q (w 0xb3c1b145958b76 0x1b845f446b78332 0x1ac442d46bb8366 0x1cb626887450dc3) (w 0xe3c35887ab10b5 0x213c24b872d109a 0x140450f884c8e5b 0x3442786b110b6)))))))) (q (q (q (q (q (q (w 0x29a426888568e8b 0x269c412896510a2 0x125c3a281fb0a02 0x4b23a2c00d109e) (w 0x214a3a6c83906fe 0x1cb600687450e5a 0x125c4d385010dc1 0x34427872d104a)) (q (w 0x13046b085808e5b 0x140442789270a7a 0x13e426086b110b6 0x1ac46ae474590a2) (w 0x28cc3a2c7450aba 0x1324412884d018e 0x21323b3c02b098a 0x1d14396897d0d9a))) (q (q (w 0x1b86370876710ae 0x2162396c2d10d79 0x16a23a2c6e1058a 0x3444db45a98762) (w 0xb1c36d852b062a 0x4b43708859104a 0x16f40dd8637098e 0x16f62d489330762)) (q (w 0x24cc1d88747116d 0x217401e8a488e8f 0x21443a384c70b7a 0x5a437545a98b52) (w 0x290442845bd8b76 0xf442784bf098e 0x6fc0de81a68ecf 0x1c345fc8b090e6a)))) (q (q (q (w 0x32405e80811942 0x12a459b88f70722 0x162424b84fb094e 0x1f3435f8a0d058a) (w 0x1b8442c87950ff6 0x69e09682a910a2 0x16ec6428a051369 0x213c42881a710b6)) (q (w 0x1db63b389a9007a 0x151425a8a23096d 0xdfa3b3c7670eda 0x1b8415d476d859e) (w 0x17fc61f82a68577 0x140c14680810c6a 0x125c4d386af09f2 0x216c0c6884f018e))) (q (q (w 0x1db441285890576 0x16a442987fb0f9a 0x1e62153c839097e 0x216415382c10e9a) (w 0x213a153c4bf0dc2 0xaec42d818d11de 0x16a44298589141a 0x63615382a9097e)) (q (w 0x22c45a58b8f0b5d 0x1dc35786bb0932 0x1d1450685891536 0x634428812d0552) (w 0x1fec3e6876710ba 0x16a442983bd0f2a 0x75e36781d6831b 0x69a153c48b17a6))))) (q (q (q (q (w 0x1b6c42d852b06f2 0x1f2c3208cff073a 0x1b842d38705109e 0x69e0c685d310ae) (w 0x69e0d3876710b9 0x6340d385cd10a5 0x69e1578838831b 0x1e1a157c5c71871)) (q (w 0xaee32b8bcf07ae 0x1b9c2fa845b0b75 0x2a5a22dc6590dd2 0x23f22d4c287058a) (w 0xa1c05446358ca2 0x127c12f46cf858a 0x12b424b8143109e 0x32442c88390956))) (q (q (w 0x1b840c6884d071e 0xa1c63384ac84bf 0x4b23a2c0c9058a 0x21341c7874504be) (w 0x4b63708859031a 0x7a12fc4c30ed9 0x108425683cb018e 0x2c3c37f89af084e)) (q (w 0x168c4c881b50366 0xff23a2c38f0d52 0x154213841f070e 0x26bc606820480ab) (w 0x215c3c481a6840b 0x1624309822d10a6 0x19e447985a510aa 0x1b8442c838f036a)))) (q (q (q (w 0x154102818d109a 0x129c5cf84ab0182 0x2134096838f0e8a 0x1e543fd87cd031a) (w 0x4b65e8860a80ab 0x6364a5865112a1 0x26bc3bd81b50b49 0x267c6b78548834f)) (q (w 0xe1e1dc84b4840b 0xff66af8175025d 0x561fe81750029 0x1a721fec65f0141) (w 0x1bb22d2c5c50902 0x181441746518a92 0xcd419b800e8e9b 0x1db630288648ecf))) (q (q (w 0x186c40780631111 0x181443f476f8c0a 0x181430d84088f2b 0x1eae07289128f4f) (w 0x5e2246c4330919 0x1f2e25c84b501c6 0x32ca169c2d30f55 0x181444447ab867a)) (q (w 0x1a7c55a86808f9b 0x15442a6800e8d03 0x14a60a985288fc3 0x1fc635f89d50fb1) (w 0x16d44868a710fb1 0x197c3ee86371992 0x1afc3f4826d01d6 0x16d451582be904b)))))) (q (q (q (q (q (w 0x1f7413680eb0c6e 0x12f435f87e90cbe 0x3ac41287950a8e 0x1fa22dac7e904da) (w 0x3a00ec5b5003a 0x13ba2dac5430a8e 0x307a22cc45f08b2 0x1fc43b6445f850e)) (q (w 0xfec3ef8b588fe3 0x13841ba84490bb6 0x1414363813509c6 0x171c3f443758096) (w 0x1206240800e89c3 0x17fc3f4826d055d 0x1fe233807e89c7 0x1f7e198812905e5))) (q (q (w 0x30e22a5c54b0f55 0x1eae27087e90bfe 0x64c34a848905b9 0x14dc09f87a685bb) (w 0x1b1c28d87d91802 0x160c35384f90506 0x2b04295832705ba 0x1afc45c86db0dba)) (q (w 0x18dc0ac86190bfe 0x7440881930fd2 0x197c3ee84e309c2 0xb7635f87e90f56) (w 0xc9c270caa10f4d 0x186436d86dd0a66 0x138c00e881102b2 0x1eac32f87dd0c6e)))) (q (q (q (w 0xb743ca86bf0fd2 0xb762a486e6803b 0xb0c40644e3948e 0x1d340638c008d2b) (w 0x290c2ab803e8f57 0x20962418d84807f 0x146c42dc4c30b01 0x22e4408451b8fe2)) (q (w 0x18dc1358ac10d6e 0xa0c340869f053a 0x1f74382851b00d2 0x1afc4b887f1007a) (w 0x1fa435a801d0bfe 0x25b434f451b8332 0x14fc3ee800f04fa 0x1afc01e87050a82))) (q (q (w 0x1fa435a801d0bfe 0xdd43d348b78a56 0x2eac26f81630892 0x186436d86df0206) (w 0x8143ee84970a02 0x1f643f8848b099a 0x1fa42ff86bf116e 0x2042102c51b0a56)) (q (w 0x22243ec8767093a 0x18143828483101e 0x248431b8c390d46 0x25ec4b185ff0dba) (w 0x8143a686b5003a 0x1fa414286bf0fba 0xa1c61d4375863a 0x2044102874d05f6))))) (q (q (q (w 0xdd41b08363059a 0xdd63f482850d7e 0x1a9c38285d30fe1 0xa1435a801d0bfe) (w 0x743e644498fd2 0x2b04166833e893b 0x182c19483251022 0x1afc3ee849d12c6)) (q (w 0xb343c488108653 0x27040f881f50362 0x2a0f8c2850bfe 0x1c143ec860b0652) (w 0x1ad44b187e903e2 0x1f7424e818d1b56 0x2e00e897b0d7e 0x1dbc16686cf1021))) (q (q (w 0x2c17d830906ba 0x36ac0c68605101e 0x122c2418049001e 0x744bd89630892) (w 0x1afc3ee8205093a 0xdd40c987e9050a 0xcbc23c812c8017 0x120c3ec800f0a72)) (q (w 0x203c61c86a30e0a 0x1b7436f89190c6e 0x25ec4b185ff1b56 0x1f7435a849d003a) (w 0xc743f482850d7e 0x25b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(4,136905305038960),(5,76775423635169826816598125),(6,16711991515),(7,13825851550),(8,436900847076130893),(9,68726658138189),(10,119857237680279),(11,13087506581),(13,8389484589),(14,128658363621485),(15,17716936713),(19,72846599242925462586622112),(20,1062978720179380399),(21,16712081624),(22,16712024283),(23,1139539913777832141),(25,12214272007),(28,1053952271551668296),(29,106663500783767),(30,2089179),(31,17114800369),(33,1053942375946723382),(34,17717329929),(36,13423018121),(41,139650460008499),(42,1523770),(43,15089778950057228369924),(44,139104127639741),(45,1071986469458370723),(46,9372085504062481956884),(47,1121528813467541688),(48,45083332485140),(49,21104029989325219710870354255985819652),(50,136904768807113),(53,13691617436),(59,69825901371471),(60,123875743073789724336862161478786553528324),(61,14942214005766452543494),(62,4026982425),(63,941322149498200155),(64,3984960606077253189638),(65,873801142919995547),(66,1080992568059838500),(67,9150665994297548857451),(71,572019281593327689),(72,571989592027619366),(77,104465954168995),(78,900803494532497429),(79,113262516822174),(80,17114710203),(81,13020446739),(82,2292182183949005777313539297427460),(84,571987942693027871),(88,132503903142041),(89,181972463108140),(90,139100771778743),(91,873787398487720084),(93,299615645683275196378770358276),(94,310768716663095302),(95,62129655570479),(97,117572721930475793989894150),(98,4899520520),(101,873787398689071253),(102,986394983572717723),(103,16711999641),(106,4685725226541284319257),(107,1252017190694215698),(108,3758383124),(109,873787398823288983),(110,132507192090782),(111,1062978719441445059),(112,15503679671),(115,576943232097481940411245297800),(116,106664910143639),(118,1044962120968954014),(120,139104060407995),(126,56826413176181623748255826),(128,32989308715044),(129,8523595823),(143,140203772371034),(144,104465417101465),(146,873801142920011931),(147,1144051209583648921),(149,8633950029289935356063),(150,628944270419315743023409602669),(151,981891931754954907),(156,1058473471284682910),(162,927843789497966747),(163,1013431976714698909),(164,72846340929947888514277538),(166,9298226478424239046832),(170,9371999958216127406176),(173,252231819058225183),(176,1270064574820999191),(178,9150422796067702013983),(180,17114587310),(183,8892371098750474960950),(184,8154442777461192360089),(188,1044962122109862046),(195,18777313066954025293598654321611816964),(197,1297106513885888536),(198,69825901379663),(205,1008894837821505688),(207,72241619747713542335627421),(210,1342132618984276011),(211,117269973809090645259845636),(213,1062978718233215141),(214,76473450340072974329569339),(215,855786745148768419),(220,6912884791),(222,62129319567395),(225,1324087980348203042),(226,1819510327638024226),(227,136904634532059),(233,1139542659469017139),(234,1053939631262097570),(235,1139543212782526665),(236,140200350507184),(237,1035927981531652258),(238,1049442079619719328),(239,8892375605648972914841),(242,113262516986030),(243,508966138702258250),(244,1085496717511090332),(245,1085491218744918169),(253,140204444532860),(258,8634089620533257642093),(259,1080990366620844114),(261,9372026982012914884704),(262,8707921652069246017699),(264,16711901371),(265,1080963974248136761),(273,12282355862),(274,1135035763991224380),(275,62129789599789),(280,8670893063630996660410),(281,1085490117354021023),(283,9298014799345745133724),(284,130304879992992),(288,5719862356479637961961729977188370),(290,1139522868662960288),(293,1085498367852109997),(295,123157785346099),(299,132507124990160),(303,15100993689),(304,16711999671),(305,1144042955796766823),(307,1035932929870848162),(310,132507192058014),(312,167129056133164),(313,167133284016172),(314,8707782039930974535836),(315,8523409194028849610910),(317,8892375579808905945224),(320,53879828267044),(328,14647012062340782800900),(329,6577119251),(330,441403895404011557),(334,918837140133372064),(335,16712007833),(337,3758391315),(339,1139543212446982345),(343,132507124990183),(344,15503794342),(345,68725987065885),(346,6912958514),(349,8892389116999288438955),(350,104465886920857),(361,15503646873),(362,1144052858850623581),(366,140203706294446),(367,6912958519),(375,1071986469458550989),(379,1058449279075770522),(380,140202632241335),(385,8892389116999288594608),(386,68725986779165),(387,13289119903),(390,3323194890705046176260710890452920916756365330),(391,13691756731),(393,62129655570511),(394,9150625515234061910166),(397,136904970133679),(416,1076489519061647518),(418,1148531167496462510),(419,855787295642853536),(420,17114685623),(436,7969853728537095381128),(439,45084607799346),(441,1468225710895726663),(442,76775423635153334142181485),(443,1139543212648267995),(444,123709957939398),(445,1135039063197196380),(447,1013428675763691673),(449,4899495972),(450,109406776270916),(451,127008492945615),(453,1139543211910054061),(454,68726054035529),(457,67103463590368790980288686),(458,8302030243598664433840),(459,13423386818),(460,918838790138970266),(461,4685896363877215911983),(465,1468216364308684866),(466,1468229558850871362),(467,1135043461243666541),(468,999909631282561182),(469,8523382158137434161310),(471,17114603703),(474,140203504943279),(477,1035941177416278210),(479,69827377897575),(481,10940022933),(482,8389533741),(486,72846562340428466511110303),(487,131407411994782),(488,122059818082454),(490,65288783381670813104267400),(491,1085498367852478637),(492,972888031169290390),(493,1080995317913796767),(494,572010485164269593),(496,8892249482318209876124),(497,819738701239828534),(498,1076488967493869762),(499,8302034753246813823129),(501,72544109475045882166034568),(502,2545817330752501710854),(503,1135039062123347988),(510,140203907670203),(516,579387977797812130688010534940),(523,172879228499638258845803380607088704225286),(525,817073675336435017756311044138),(526,67708000215087108511219864),(530,139103254831279),(536,1071983718397690031),(544,1148554258247311480),(550,13422370833),(555,999919527357005975),(556,120960977592519),(557,140203907711211),(559,69822746910767),(562,8892339551011886981272),(566,69825498677279),(570,12282224793),(571,12396716465226540220488),(572,1053944575775555645),(576,1085482422651699358),(579,9335137996364337193136),(582,1008927826593300680),(583,1080978823360118984),(584,9371999958214516793416),(585,1080987069898670280),(586,14831730713),(590,128651249950822),(591,544981188671119380),(594,1053952276450648122),(600,8855446071660761366586),(613,16711950537),(616,136905372541081),(620,1324114368627302439),(624,579393721339248025933091029022),(625,1148550412104376507),(630,136352864600133),(648,122608164405407),(649,66524614680598),(651,8486515705882168803478),(659,17114316911),(660,1135030266232406165),(669,237713202851774099552966148102),(676,140202833862830),(677,1148550411634614431),(679,69826572542026),(681,62129588273231),(682,62129319632943),(683,17114734799),(687,132506252198041),(695,1044962121640165574),(696,8302039257394988941488),(701,136905372737736),(703,72543851202621598749753501),(711,161634853437479),(713,56630956286002),(714,17114579150),(722,8892402629997193978057),(724,68727597359133),(726,1044962122244227267),(728,70126183945245990998884505),(729,100065961246871),(730,15101321390),(733,17114448063),(734,17114448046),(735,8264979114616651776094),(740,136905304703000),(751,1135026966287581276),(752,6577340471),(753,90069069184355891866329122),(759,69825901060143),(760,1080973869248774251),(761,76473450412164107768037529),(766,122059280867481),(774,76776087785532471244718177),(782,828759099936391304),(784,112162938249370),(785,981886981737644122),(790,138554573168874),(791,1071985916682657967),(794,572013784102199369),(801,2251582701815918247153089135116294),(802,999917878357901465),(807,2576175538225223023313416739667972),(808,1148548761964232878),(809,14647084125979920089092),(810,139652607492179),(823,136904768757913),(827,1044962119492427912),(828,876589),(830,1135026963065831448),(831,9372081028507381448758),(832,628946386445522133719029514414),(842,68723436609561),(859,1013414382045364377),(860,123709957791897),(861,458787),(864,2515256503451195987853398637674500),(870,68727060791369),(871,69827108986911),(872,9297978738109106208827),(873,878301993499820183),(880,16711630906),(882,9372081028507381202968),(888,9372081028507381792864),(889,103366643876015),(890,14499438098204019703812),(891,1769969080590188548),(892,14647012050793696116740),(893,14794631044877875544068),(894,15089787958356128956422),(897,3252489),(898,136355080093915),(899,7584145453),(900,14610163604140780027908),(901,14794640053176776130566),(902,14942204997467551956996),(903,3186987),(904,14351918195407746891782),(905,104465953955995),(906,14610172612439680614406),(907,3187007),(908,3219755),(909,855787295642869920),(911,151098332143503642042877495923767377002502),(912,3219739),(916,188180185373013794954013704196),(917,3252519),(918,136904768684215),(919,3219787),(920,3219805),(924,136905372737689),(926,126457461932231),(930,3062488294402820194308),(931,127558852739273),(932,193137688850243785514731831302),(933,139651399532613),(934,1053925884077907992),(936,3252551),(938,3187019),(939,1135039062124068947),(941,122609372487854),(944,8634121188616904990914),(945,129208120107174),(946,15906152610),(947,13825990839),(948,126456052408487),(949,6577414199),(950,1053952272356974664),(951,38884584145392182098724916701253648388),(952,1008910231185637528),(953,129758144356522),(954,138553499271261),(955,2576143350272859703850055873200134),(956,2576175533993503016807097075695622),(957,14315182367881767813124),(958,16712007896),(959,72846488539942471228522672),(960,14462675240287337824262),(961,1400997),(963,102266125508775),(965,1076464777096978586),(967,72543814219044958725963834),(969,136904768757944),(970,1053965466496508000),(971,14462675234789779685392),(972,837753101695270969),(973,6174433300),(975,1085498917607956667),(977,26307264521),(978,1080973869248774242),(979,579393721339162456438645964828),(981,1053925884077908059),(983,314465787518850522659967598598),(985,1080994218401947820),(986,128658296160306),(987,572019282264465499),(989,139104127639708),(991,16175128751),(992,1013430876397707417),(993,1080992568865448047),(995,130857655943341),(997,1044962121640099993),(999,139100771770522),(1001,9298240007917838893258),(1002,138551887888453),(1004,1135035763588440154),(1006,1144052859521712237),(1007,120409141239967),(1008,14967070894),(1010,9371954918371161129135),(1012,131957099831405),(1014,7248633924),(1016,1053962172994920557),(1018,69826169856070),(1020,9372081032906099441784),(1022,62129789821002),(1024,569483248557709473859642834972),(1026,981897980142665818),(1028,23575750731575332442406918),(1030,68723436617753),(1032,1135035761172521014),(1034,8523287544602980450359),(1036,45084540608549),(1038,534846318811117921241675260040),(1040,122060287697055),(1042,9408924974859540881584),(1069,1013431976714305689),(1107,139100973129898),(1108,118760544854169),(1109,15906611389),(1110,14462598659850004201478),(1111,1582191371073917402547305542893572),(1112,255040736181485135105280311300),(1113,9372081016405639307359),(1114,123158724870213),(1116,69826370822199),(1117,139103053766828),(1118,1486237360290619461),(1119,16980213949),(1120,1541626551262151142884897198227460),(1121,932356736383549611),(1122,572019281996030043),(1123,14351864145614343290884),(1124,76473450484240945675624639),(1125,22971398560786951849508868),(1126,14499483139698522718212),(1128,1071961176664277157),(1129,7382818854),(1130,139104396091548),(1132,103366643671194),(1133,76775275867520120086290486),(1134,123155503644693),(1135,1080987620124197023),(1136,12282355872),(1137,100064014581814),(1138,60480320782378),(1139,131404995747998),(1140,68726859587658),(1141,136904701427875),(1142,62129789820970),(1143,6577414194),(1144,6174687261),(1145,6577266724),(1146,131405465313438),(1147,58830784970802),(1148,12214804485),(1149,68723436503066),(1151,68725987041340),(1152,1139543212849496237),(1153,69826572509246),(1154,132507057873052),(1155,136905372254344),(1156,1058467972921188506),(1157,132503769120928),(1158,120409812099222),(1159,69825498669118),(1160,14966317118),(1162,140203907670206),(1163,8456454161),(1164,69826169856062),(1165,9335137992517120098464),(1167,51131250573341),(1168,8523472958),(1169,1040455223880523926),(1170,139103322218668),(1172,6107463705),(1173,8523489359),(1174,62129789821008),(1175,8892235968219987624089),(1176,8892393607401084805182),(1177,130857454854345),(1178,140203236507855),(1179,118781131205222068209713156),(1180,130857454854327),(1181,102816686727318),(1182,69826572509222),(1183,6912786470),(1184,7382818886),(1185,69826572509254),(1186,3984960641262296367110),(1187,1884165),(1188,572017632325787710),(1190,127558852739270),(1191,122602056712224),(1193,62128917127176),(1194,14899396679),(1195,30790016860180),(1196,8389533788),(1198,508960090515644448),(1199,68723637968922),(1200,8389533756),(1201,128651249950725),(1202,17114800353),(1203,132506722296015),(1204,1013428673683046536),(1205,132503903371448),(1206,16040058974),(1207,1148550408480088224),(1208,1085491220154228889),(1209,17114579127),(1210,9408924972659309617328),(1211,103365905473687),(1212,136904701575369),(1213,15705358435),(1214,16711999689),(1215,14832672962),(1216,110511657263254),(1217,17114579143),(1218,1139534415682797725),(1219,12752183462),(1220,140202632396974),(1221,8560329682882506653832),(1222,508967238213836873),(1223,1663173),(1224,7248560201),(1225,68727060914268),(1226,6510231581),(1227,15973802185),(1228,66525017374745),(1229,101166882226239),(1230,1080992568463392864),(1231,1013431976446263449),(1232,8389484636),(1233,8389492833),(1234,122060287893705),(1235,6174687257),(1237,508965588677959753),(1239,14315015698961427202052),(1240,17114710199),(1241,32439351353369),(1243,30790016876566),(1244,1085498367852232860),(1246,855784546259640470),(1247,7584178244),(1249,8389484604),(1250,876621),(1251,99740549577822354195202114),(1252,9298280541961470312472),(1253,4685954936513512300599),(1254,68726658138172),(1255,9298239977124264730678),(1256,69826169856038),(1257,1139541563380555949),(1259,508967238280945737),(1260,846773497707356270),(1261,17114685647),(1262,132507124900041),(1263,7248633892),(1264,1044962120432017571),(1266,12818833502),(1267,69826572542046),(1268,131398552535110),(1269,6174687305),(1270,131956429430987),(1272,1071985916682657955),(1273,17114685615),(1274,1076482920313839767),(1275,508960090515800137),(1276,30789681315865),(1277,995399983871516829),(1278,130857655943277),(1279,69826572509278),(1280,8389361723),(1281,140203907621054),(1283,1144045712696983711),(1284,8892267489015909703772),(1285,15905824860),(1286,12483739699),(1287,53332622417945),(1288,14832083004),(1289,123159933067357),(1290,69825297080375),(1291,69826169856094),(1292,72846488539942471228522669),(1293,8855473093252888666182),(1294,7584178212),(1295,6174761033),(1296,16040058942),(1298,6912884786),(1299,126458467762259),(1300,140203907670238),(1302,5369307206),(1303,62128917127238),(1304,102265051635863),(1305,6174613524),(1306,139103322218685),(1307,12752183335),(1308,68727060840521),(1309,68727060881481),(1310,140203505017054),(1311,15503794339),(1313,17114734767),(1314,6174572569),(1315,140203907309743),(1317,1080992568462647392),(1319,563012083211133008),(1320,109961364078674),(1323,571990141984759834),(1324,15503704247),(1325,1080992565644075062),(1326,17114710241),(1327,130857454854339),(1328,1135007171857055780),(1329,1144046262452551806),(1330,123156108107928),(1331,109409930715239),(1332,68727060832347),(1333,14497136735),(1335,1058450378654703779),(1336,69826371133531),(1337,16711753912),(1338,855787295844065431),(1339,1148547113099706558),(1340,855787295844130979),(1341,855787295642877985),(1343,1269909),(1344,7181393970),(1345,136905372737737),(1346,1062978717293699247),(1349,172882053737965714429857608114666477846534),(1350,1013414382380908701),(1351,1085498367650930864),(1352,68727060914236),(1353,7248511044),(1356,69825498406943),(1357,69825498374175),(1358,499930348655099951),(1359,7969898764533436194964),(1360,8389402653),(1361,88517196349520),(1362,17114603710),(1363,1139539911093215405),(1365,8892344075504718553248),(1366,122608164495519),(1367,1062978720179642575),(1368,508967238280912973),(1369,752135226389880882),(1370,1085497268139319472),(1371,1085495068512084144),(1372,846777896827855001),(1373,1013413282600845469),(1376,1053944575775580218),(1379,8855491099960185708638),(1381,8634085152667758051421),(1382,14647124667723489001476),(1383,1004412131129745566),(1384,1071984270166974655),(1385,9372062984418836283486),(1389,2292152470062705267505270049783812),(1392,9150593986731625611357),(1393,279255616248537126),(1394,6107578445),(1395,6510231629),(1396,6577340475),(1398,6510329873),(1399,15121510078609214046209153087049875460),(1400,21103076649220553042591711637287256068),(1401,1008921229187940551),(1402,571989592027619350),(1403,6510305300),(1404,53332421525529),(1405,104465954168985),(1406,57430913200153467630092368),(1409,122060287697049),(1414,6510305353),(1415,1751945887061426180),(1416,6174760985),(1417,6510305305),(1418,12752183449),(1419,139102851629146),(1420,572019281995718711),(1421,14499577742229806120964),(1422,97314363261008),(1423,8855473106448706035808),(1424,572019282264154167),(1425,1085496718383702214),(1426,16040845439),(1427,495454789460140074),(1428,120960977592474),(1430,3959881757),(1432,6174613529),(1433,7248355364),(1434,69825498677327),(1435,753683),(1436,16118471590744972842036195098447888388),(1437,16118471590744972694453230911470223364),(1439,12752183471),(1440,136355146301539),(1441,5503524884),(1443,13355565159),(1444,114906549305452),(1445,1769960285570908164),(1446,123159329726664),(1449,130857387499686),(1450,127008492822678),(1451,132507124949193),(1453,8389402683),(1456,3959717917),(1460,572010484292198432),(1461,9150639029325103300719),(1462,1085497268139327661),(1464,15905824865),(1466,1024045),(1467,106663500832919),(1468,118479416146543790858043398),(1470,130857723322411),(1471,900763910636969992),(1472,8389533793),(1473,265743167696117780),(1475,1053954476615459010),(1481,8389533755),(1482,11216129362952297234476),(1483,508967237542584389),(1484,508967237542551600),(1485,69826572066863),(1486,127008694321353),(1487,5503483929),(1488,2271830445472209030954462866440196),(1491,69826572542014),(1492,7584178249),(1493,51683221266458),(1494,69826572148783),(1495,69825901084719),(1496,7584202769),(1498,14315105791298295660616),(1500,136905304801392),(1501,1053968765165641822),(1503,5503524889),(1504,72543851211630997027774617),(1506,1342130966160039973),(1507,123709957996697),(1508,8892344074404938490016),(1509,69826572410959),(1512,69825901322319),(1513,132506990739664),(1516,17114652847),(1517,252231819058339862),(1519,9335137999664952705249),(1520,7248633929),(1523,227803939328038019636633059332),(1524,671779),(1528,1342104577746755623),(1531,4685936918816266256390),(1532,170849024859902946555495235588),(1533,17114579131),(1535,1139543212849717450),(1538,7248355348),(1539,59928887050277),(1541,8389402701),(1542,1751954682080706564),(1544,1013414382112473241),(1545,490942940676767764),(1546,54431328804884),(1549,9408852909016816779440),(1550,8389353532),(1551,571987942693027887),(1555,1085497266528657584),(1556,8389492795),(1557,11031495253841127014404),(1559,9372081028507650031742),(1560,69826572460111),(1562,572019281593229374),(1563,6174760980),(1564,132507124990184),(1565,66524480421913),(1566,140204712616106),(1567,139104060407869),(1568,17114603679),(1569,37387153735700),(1570,7181320242),(1571,6577340435),(1572,123709756465305),(1573,102816686727321),(1574,12550856857),(1575,8523096095),(1582,68727060914273),(1583,8389492827),(1584,8389484580),(1586,1144028117624897718),(1588,8523669551),(1590,69826572116015),(1591,130857387475129),(1593,7248355353),(1596,62129655504975),(1597,8389533787),(1598,1024029),(1599,1044936280432279688),(1603,7248601156),(1605,104465886920761),(1606,119860459299015),(1608,8707921659766498492578),(1611,1139541563380416668),(1612,72543851211628798138712224),(1614,12684927138),(1616,56628607336493),(1617,8670956115124821655739),(1620,132506990731472),(1622,1013428673683046548),(1623,1040440927007817886),(1626,127006949236919),(1628,1144027566728003710),(1629,1085497266528575663),(1630,1044962119492493478),(1631,139104060408012),(1633,103366643867802),(1634,15503646870),(1635,88517196365904),(1639,15503794359),(1643,140202699243687),(1644,26306871305),(1647,1085494516138688648),(1649,1013428677173092512),(1651,138552223965370),(1652,8892402629446632571036),(1654,7181205540),(1656,32989308715028),(1657,1085498367919390895),(1658,1062952877763674276),(1659,66524480495641),(1661,60480321019942),(1662,8892393622247377756318),(1668,113262516879511),(1672,131957099831356),(1673,1144046262451945540),(1678,1144014369366941753),(1680,9150422796065487421466),(1686,8191327255110419177624),(1688,1062978718233223341),(1689,986394981894971547),(1692,72542264336717712349085716),(1693,7969898764533234868372),(1694,8486340043501166444638),(1695,8855473085561676226654),(1696,100065759666233),(1697,129758144315567),(1699,1116992771199557683),(1700,5503483933),(1702,15033155601),(1704,8597038525644293857440),(1705,737844302162181460226912567322),(1709,1135039062526001245),(1714,76775645045663053291045066),(1717,127008559980710),(1719,1148550411970019503),(1720,1080992568865448030),(1724,111064164892867),(1727,138554169589859),(1730,9408924974858400030896),(1733,1080992568865447998),(1734,68723637968938),(1735,900819989152989241),(1736,8855274924975357558894),(1737,8634112156673470488634),(1738,8855491124145750409254),(1740,1085491220154384585),(1749,6913015815),(1751,680074332206211092),(1752,831929559901807478700528697376),(1754,14315177848892333588552),(1761,1117005970104868984),(1771,1013413282600845465),(1772,123707676033177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2178986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0f8c48b184d 0x2e1ba8193025a 0x7c2096c7050d39 0x8143d541f1850a) (w 0x1afc005803d0fb2 0x81617d8c1c8017 0x1fa42ff8d6f02d1 0x1b1c17d8afc8653)) (q (w 0x11542dd816904fa 0x1fa4295832908ce 0x1afc01e87d909fa 0x165219fc00b0f2a) (w 0x1fa419f83758aae 0xacc5d0856a867f 0x143c3ae8db08893 0x112429a80630e22))) (q (q (w 0x1b1a224cc6900ee 0x313c031850f0276 0x181430d880f0892 0x258c30c87e90d06) (w 0x1f7424e8077077a 0x2c3ca86bf067e 0x127400e897b1b56 0x113c5658564867f)) (q (w 0x11a43ee85ab007a 0x25ec35f86350742 0x11263ca849d003a 0x119c1948bfb08f1) (w 0xf456586c70aca 0x2b8a194c00b0f2a 0xce440882c70382 0x102433286ed063a)))) (q (q (q (w 0x2fec56083050b2a 0x1f64194852b0a62 0x186c30c87e9007a 0x1e5435f86050892) (w 0x2c19f876d093a 0x1d2416380f888ab 0x36ac2d586dd0782 0x18dc14286a088d3)) (q (w 0x15b409f846708d2 0x143c0c483050d8e 0x14d43ec876f0e0a 0x258c3f485ff0a5e) (w 0x744bd8dab0d6a 0x31a43028449101e 0x1e543b684550fba 0x127419f86bf0016))) (q (q (w 0x2b2c233812c88d3 0x1dbc62783dd0ad6 0x11a436d82b30c6e 0x181422484550fba) (w 0x1ad44b187e90bfe 0x2c3ca876d1b56 0x25ec24e833f0d7e 0x2c54408412d803a)) (q (w 0x1e5436f8a9b063a 0x4b43a686bf0016 0x25ec6d589630ede 0x1e5415987dd003a) (w 0x18d424e86bf0016 0x1db400e897b0fba 0x4b624e833f0d7e 0x4b609686050651))))) (q (q (q (q (w 0x1382159c03d0fe1 0xacc3ee8c690a6a 0x1db430c85ab0742 0xcfc35f800b0f2a) (w 0x4b400e897b093a 0x1b1c09f8a328567 0x31a429a87a70a1e 0x1e543b686190fba)) (q (w 0x127419f86bf0016 0x2e09682b3089e 0x2c37685570b75 0x4b429582b30c6e) (w 0xfc1d3400b8fd2 0x4b635f87e90016 0x1e54159ca830af5 0x1f7400687d90a5e))) (q (q (w 0x2c1d3801d025a 0x1fa2096c7e90d7e 0x1afc00583a70566 0x18dc03f869c8567) (w 0x4b43f485ff0db6 0xe9c00e800d0fb2 0x1db203fc6bf0016 0x1e5403f85cf13d6)) (q (w 0x125c28087e90566 0xe9c00e800d0fb2 0x1fa200ec6bf0016 0xe9c00e87dd007e) (w 0x16aa005c6bf0016 0x208200ec5af04a6 0xd14375407f8a8e 0x94e19682b6825b)))) (q (q (q (w 0x2a02159c0c71051 0xd0c2a442b7850e 0x3422194c6e90dce 0x2c4c2e4433f84d6) (w 0x1524096434390ea 0xd1600587ec825b 0x17da1eec3890b45 0x356a224c2bb0cae)) (q (w 0x284c10886e11726 0xf3400744558d7e 0xc6c32b89670fc2 0x13e422a802d0b96) (w 0x13040e3ca13038e 0x221c10588b888ab 0x18e444b4469907e 0x26c223cc88f113a))) (q (q (w 0xa3c47744e18c6e 0x164431b80a10dc2 0x227c01e88751126 0x1384422888b0f86) (w 0x2192270c7c3113e 0x28e228dc8630c72 0x138428d847912f6 0x98c44844798baa)) (q (w 0x11e62e5847884c7 0x11e2270cbd902d1 0xcec0b444798d62 0x21ca28dc6e90dce) (w 0x12e229cc8750c76 0xdec44b455781d2 0x21ca1bdc63b0d62 0x225c1bd8501005a)))))) (q (q (q (q (q (w 0xfba1bdc63b0d62 0x172406386bf005a 0xdee1bd8bb906f6 0xdec44f86370a35) (w 0x165631b80a087df 0xdec31b851b04c5 0x1d5c52843ef87de 0x16dc25789828a37)) (q (w 0x18dc1bd8c2f0d7a 0x24cc23c83ef0d62 0xb6c1f784790c6e 0x1ba456886e686f7) (w 0x84450086e087df 0x16be1df887888f3 0x19742fb820919d1 0x8ec0a8806a8b93))) (q (q (w 0x4ec09f80f882a3 0x3c261807e8277 0x2960528a92827f 0x60211dc46b0aa5) (w 0x143c3654553955a 0xec438245d58612 0xfc626383e907e2 0x311a305c2c901f1)) (q (w 0x6d44d783ed161e 0x207c3dc87ef0366 0x167c1c8859f0b42 0x1ec39d82708c6b) (w 0x15b42b2818518f2 0x924028881f0fde 0x227c28586870d1a 0x6160c4860a80a3)))) (q (q (q (w 0x61441b804707e1 0x1bd432a8701008a 0xe2405e84a9166e 0x207c3dc87ef0366) (w 0x21b41c088a3110e 0x14423384730a16 0x221c2d0859f0c6a 0x74465e4045913e)) (q (w 0x14b42b240518b9a 0x171c382418588d6 0x926014800e8313 0xf435884791149) (w 0xdb41b743f189f2 0x1e142c6865286db 0xdbe14486af0f7a 0x1ccc08c81a511f5))) (q (q (w 0x1b4025836f0e46 0xa243578c2900de 0x3042cc82a486df 0x140461486af06de) (w 0x1fda1b7c2890602 0xa84624846b858a 0x30ec3f9836f0946 0x142440383010512)) (q (w 0x1fda1b7c5011006 0x11e6006869504c2 0x11e43f985cb0cdd 0x200c1b78817001a) (w 0x28042848501100e 0xa1419c86b686df 0xb1416487f70fe6 0x3744f982dc88f3))))) (q (q (q (q (w 0x1154500452d9882 0x1abc24b88750056 0x182e14483bf0b12 0x2bbc6a98b611855) (w 0x2ba45f4858d0b32 0x186c1b783010512 0x21c2302c6050c32 0x182e180860b183a)) (q (w 0x1afc30cc7751401 0x1a54130883c8c37 0x2e4c43a46359052 0x170e31a866f0b86) (w 0x1f8c28086050d91 0x181618084970f5a 0x2e4c302805f0af5 0x186c16d860b0b86))) (q (q (w 0xb6c2e5879280bf 0x181602f800d0b87 0x30a411285ff0891 0x181418086bf05c2) (w 0x17e02f800d0b96 0x17c35f8d5b1401 0x46202fc6051726 0x2e4c44f422580ea)) (q (w 0x32e425783cc8893 0xfc432b8b2308b2 0xf4016831b0b96 0x342e5877d0892) (w 0x18621e6c05f007a 0xfc61e686bf12ca 0xc041f88c1d10f5 0x21d202fc3cd00be)))) (q (q (q (w 0x30a4307888111fe 0x2df46c643cd8602 0x19642ff86e9063a 0xf341f8cc290016) (w 0x68447d43cd807a 0x1e2224c4db159a 0x36344af81fd0222 0x17c3d887e706de)) (q (w 0x1f9c3d888ae80f3 0xd74673814c8223 0xfc44f98d1088b3 0xfc468844af8602) (w 0x310400743f18602 0xfc4305c9db0c0b 0x182a1e6c3cd095e 0x36321dac545076a))) (q (q (w 0x112460343f1978a 0xc043638c290512 0x257c11281a48893 0x1abc08c81631b1a) (w 0x30a414484a30182 0x140463e83010d8e 0x1c3439287351aa6 0xa245ba8be90df6)) (q (w 0x30a4213802106de 0xa9418086c70282 0x30a400585d90602 0x3a411141418512) (w 0x37c5948cfd001e 0x136c08c887702b2 0x1bec39284f9021a 0x1b1c251814081d3))))))) (q (q (q (q (q (q (w 0x5061448301054a 0x35020d2c2850d6d 0xb1441f82258abe 0x2adc4558026895f) (w 0x9e2418ab50d4a 0x7c4007804904f5 0x1d9c1b184590326 0x9c6eb427b850a)) (q (w 0x196c00544598332 0x120c61485ff0d3a 0x1c14557800a8c17 0x30ec33e46198bfe) (w 0x186e18086bf0512 0x18d628284490e11 0x17c61486190c35 0x225406e82568c37))) (q (q (w 0x21dc2828af100f2 0x17fc213822b0c32 0xdbc1808c290d8e 0x10fc04581410046) (w 0x182c30d805f0fce 0x14144e640798906 0x2bbc39987091aa6 0x1624357838d159a)) (q (w 0x22340da81b30b26 0x21dc2e985c710d2 0xc0414487e70312 0x504011805f06de) (w 0x182e1808cf68a0b 0x109c011836f0c69 0x30a411583010d8e 0x62441446198282)))) (q (q (q (w 0x17c30587c50c32 0x128c15045058a0a 0x30a42cc84a38d5e 0xa240a083010d8e) (w 0xb0413d8d408c17 0x1e435f82e10c16 0x2034419461b8a0a 0x9ea31ac61b00be)) (q (w 0xb0c31a427b859a 0x1afc170827b108e 0x186c419850500f2 0x59450a407980be) (w 0xb8452b80af0232 0xdbc37d872500be 0xc0436384270456 0x5960a080231852))) (q (q (w 0x37c6a980a301d1 0x7241d381b31386 0x59442382cd03de 0x1cd42cc82850d5e) (w 0x13540c48aa10e1a 0xdbc1448ae11106 0x8ac2ff80230362 0x1b1c21384f90282)) (q (w 0x1afc03c8c290602 0x266441540a380be 0x30a40a0859d0a12 0x28c18080790d8e) (w 0x226c61d883080f3 0x17c180828900f2 0x312469c40799726 0x2d6c440860b0536))))) (q (q (q (q (w 0xa243f1861910ea 0xc0403c81411726 0x4640398b0e8147 0x257c0d080af09b6) (w 0x1abc058831d1b1a 0x1e414481990b32 0x1bec39289af0146 0x1b1c213822b06de)) (q (w 0x5040118c290602 0x23fc4e1830c81bf 0x403980030fae 0x1d40b183f08003) (w 0x270c6a980af0232 0x1cd437d87250512 0x109c1b780230e1a 0x30a411583010d8e))) (q (q (w 0xc9408c40038282 0x140d082e505d2 0x1abc00086190006 0x1c9439a80df0b32) (w 0xdbc14486fb0e1a 0x109c0a0822b0046 0x661483010d8e 0xb0418e8afb095d)) (q (w 0x143c09b891f05ce 0xa2436380a30002 0x8da000c0790602 0xb9c1608199063a) (w 0x143c09b891f1106 0x1afc14482e10262 0x128a039c05f0602 0xa2419085990596)))) (q (q (q (w 0x1cc37d873f01de 0x8ac1b780790002 0x30a418086c7084e 0x1aba03ac1410046) (w 0xa242cc84490006 0xdbc384805f0fce 0x109c0a0822b0046 0x68461483010d8e)) (q (w 0x1b1c03980751b1a 0x403c81410602 0x68426d80028003 0x1b1c0a08d8d12be) (w 0x69441b40738602 0xb9c1648d1d063a 0xc1409b891f110e 0x228c18082890d8e))) (q (q (w 0x2e4c000889f00be 0xe344604075879a 0x21b444885890b26 0x6242e985c710f6) (w 0x20da03cc7ef0046 0xb9c18e855f018e 0xf345c98001113e 0x28e18082890542)) (q (w 0x1d9c0dd82ad1095 0x157c22c81ef063a 0x1e4406883705b2 0x1d41b781b50366) (w 0xa8405180a7050a 0x17c5c9889f0512 0x418081410362 0x45403c40a3879a)))))) (q (q (q (q (q (w 0x6240d0821f10f6 0xc7422c8d8d12be 0x347441b81a50ece 0xa2405182c10592) (w 0x17c451814106de 0x444f828500ea 0x90203cc3cd1726 0x1cc00180050342)) (q (w 0x1bec2cc87250d5e 0x30a4363822b084e 0xc04144888711fe 0x40a0802306de) (w 0x603c8075079a 0x241c0fb81a90291 0xe16d82850ba2 0x21b400186cd113d))) (q (q (w 0x1ac402482d5114a 0xac039c4c50992 0x342e5877c80eb 0x221c53488a480f3) (w 0x227c039807910f6 0x2292039c6b100ea 0xac44f86b11476 0x21b403988910982)) (q (w 0x1cc26580730b86 0x1ce13f806a8057 0x64c2bc80dd0d45 0x1e65cd827080eb) (w 0xaea051c44d0ffd 0x1ac36a814b11b2 0x1144214800f117e 0x1a7c34e83d704b2)))) (q (q (q (w 0x195c30f85f70bea 0x37e3898014815f 0xeac0078439155d 0x29bc65180cd0252) (w 0x1b0a074c2f1042a 0x31c07c41158016 0x35c209bc7f301f3 0x137436f41418a5e)) (q (w 0x200c2c48ae905ce 0xa242e381891002 0xbec40f87fb08b2 0x11e418e832d0ece) (w 0x134142855f1bae 0x1bc036804f0096 0x52616086b500e2 0x24e41ce85cd16fd))) (q (q (w 0x190440581d10b82 0x59631b80930132 0x207c19c88e10ca1 0x204c5d8863702ca) (w 0x1fca0a4c1990292 0x36120a4c1490592 0x152400785830876 0x626244896f067a)) (q (w 0x11aa0e4c9110b05 0x28b43ff41498292 0x2c0c25e84c7073a 0x8ae04c852b01ca) (w 0x1fcc16287f715da 0x5260a488070592 0xf2a0b2c1651761 0x24c04c8237871e))))) (q (q (q (q (w 0x24c04a80f88483 0x8ac2b540f98292 0x25404c80f90fe6 0x3dc07287f28457) (w 0x440d425981a2 0x8ac1d7880684e3 0x2540d2813684f7 0x59440941378126)) (q (w 0x28a09bc149026e 0x22fc55d416583e2 0xa140b2862911aa 0xc7416689031026) (w 0xcb43fd80011036 0x202c12c8cc482cb 0x24c04a813702ca 0x207c11588070292))) (q (q (w 0x20c035409384f6 0x59616c892e826f 0x7c2115c629117d 0x246420441d783ae) (w 0x200c48b83770642 0x201c2b684f909f6 0x25404c85d3054e 0x1c402580930fee)) (q (w 0x134027806d00de 0x29742958d4c812b 0x18dc320881f0dce 0x26404a88130d16) (w 0x59204ac271012e 0x3e43f94165850a 0x28440f40f982ca 0x204c34586370c82)))) (q (q (q (w 0x26404a87fb01f2 0x19940964095812e 0x202a07cc4e3148e 0x25605180950562) (w 0x24c2d387690bed 0x4b65d88637012a 0x96604a8cd70ddd 0xc7457183330ff5)) (q (w 0x24c3fb814904b2 0x96604a81cf0376 0xc74138c2870559 0x24c3fb814904f7) (w 0x9c2158c0950376 0x24c3fb80950376 0x125c27242718292 0xbcc08680e91006))) (q (q (w 0xfcc15882710db2 0x1fec18886370bea 0x2540dd881f0122 0x9640a480930fee) (w 0x203c40d812d1016 0x18dc2ff86010c1e 0x25c04c8bb10d1a 0x63c5bb8552812f)) (q (w 0x297c65780830662 0x73c125830f00d6 0x2c8c32b80950396 0x2662e382850606) (w 0x2b8c40f831d1229 0x52404c87fb0122 0x2540dd80930fee 0x76a04cc0971026)))))))) (q (q (q (q (q (q (q (w 0x18dc04989f10c5e 0x6ec04c880111a6 0x1bc038804b012a 0x9ec026804f00da) (w 0x2540dd80930fee 0xc7437440e98292 0x1fec0488ae3103e 0x2004469863701d2)) (q (w 0x6ec04987f70132 0x1bc038804b012a 0x524026804f00da 0x1abc24b89168133) (w 0x5243fd828f0122 0x2540dd80930fee 0x1c402584090b16 0x134027806d00de))) (q (q (w 0x200429388d281d3 0x2540dd83fd0666 0x1b403780710096 0x3a440f804d009e) (w 0x4b604b88130132 0x297c3f080cd09e1 0x72c0e78c5f1006 0x268427c85c7012a)) (q (w 0x135c1c98802831f 0x23a4095852b07e6 0x18dc330826d0db6 0x3a400589a1031e) (w 0x72c0e780971026 0x102409689d11016 0x1bc038804b0132 0x6ec026804f00da)))) (q (q (q (w 0x8cc10d412b812a 0xbc41538315001e 0x26dc3ff80d112ce 0xc441ae82d90482) (w 0x1fdc35a812b1036 0x73c14280e90126 0x274440585c70396 0x12c04c8409025a)) (q (w 0x13c036806f00e2 0x2540dd8149009a 0x1fdc13d80971026 0x2540dd81490126) (w 0xb6c53980a28097 0xfba025c04b102e 0x2dda026c5cb0cd2 0x24342a885b31212))) (q (q (w 0x1b63ba851a809f 0x3c2b784c1009e 0x23ac59185b70cd6 0x19435882610636) (w 0x72c64e404f8b96 0x1b2037c1f503ee 0x130464c406d8d62 0x1b40c9854700e3)) (q (w 0xe2bd800280db 0x2982038c19300e1 0x13e40f981b11402 0x16cc5bb84f10396) (w 0x84437083b705b6 0x98403685510d62 0x13c1dc831b001e 0x172c03280490006))))) (q (q (q (q (w 0x1b840e38a008127 0x25635886e10da2 0x13c405b84070a51 0x16e40e58d3309ee) (w 0x1c404980950c6e 0xc03682110aa2 0x13c1db83b9001e 0x134015831b0092)) (q (w 0x172c03282610d62 0x2ba026c5cb053e 0x162c44688950b8a 0x30e2027c6b10b12) (w 0x14741bb40658ba6 0x1c6574885880db 0x1b458b84970622 0x13e02786b1117e))) (q (q (w 0x125c446858915d1 0x216445f806d162e 0x21a2036c6b10622 0x22ea049c4f913d6) (w 0x256358870516da 0x1b5458b84970125 0x24e358861f00da 0x147445d85191431)) (q (w 0x1b436a80930e0a 0xaba036c6b10c3e 0xf42049c6570c3e 0x139c141800f12ee) (w 0x147c0f485c9012a 0x1b402786d51176 0x37204bc61f0126 0x122c3518361060e)))) (q (q (q (w 0x1b54141838b00ea 0x187c049806d009e 0x220c29784de80eb 0x323424b8075124a) (w 0x13e41f98097162e 0x13c22d88a30daa 0x24c358861f00da 0x11d44d3883280eb)) (q (w 0x25c2f08846812f 0x162458b849709f2 0x17d406e888d0daa 0x24c036804f00ea) (w 0xf4204bc61f0d62 0x2543ef823308ae 0x17ec06e80971176 0x13c36a80750bea))) (q (q (w 0x1d630f809300da 0x370c1798d790249 0x196c06e8071042e 0x2c5c2fa85fb092e) (w 0x1d4017842d086e 0x1b42c4804f0daa 0x187c3588093111a 0x46c202806a805f)) (q (w 0x13e10b820f024a 0xd601a8037127d 0x1b601a80cf0fb5 0xdec26089d70fad) (w 0x1af43f187eb093a 0xb6c00186b1009a 0x1b402487d10b96 0xe01a87db12fa)))))) (q (q (q (q (q (w 0x17341d884c70f95 0xc401b80c480db 0x1f6c03687d10063 0xb1c0194037806a) (w 0xc43e88ccf0f92 0xdc3e280350fb6 0x1602001c0030fce 0x4d40b040318a8a)) (q (w 0x1de2019c2e505d6 0x178a01ac0030206 0x1abc52b82eb0442 0x1ec05680ab0e6a) (w 0x307c054844f0e3e 0x22e450a832115ea 0xde0258003051e 0x1c60c880e30209))) (q (q (w 0x4e203ac7630681 0x162402240958b9a 0x34f444840459122 0x2666a38858812f) (w 0x28e02580030c9d 0x2332055c04b135d 0x12c02b40ad8096 0x2be02586fa80af)) (q (w 0x1ee001804b00f5 0x2de001804b0e15 0x316001804b0df9 0x33e02580030e21) (w 0x3a6001804b0e29 0x4ae001804b1159 0x1be2096c003118d 0xc37a41398006)))) (q (q (q (w 0x1e00180068293 0x63e001804b0e3d 0x20220e3c00315b5 0xc57841cf8006) (w 0x12c5bc41e98096 0xc59d42218006 0x12c59c42338096 0xc32142418006)) (q (w 0xc37b424b8096 0x9860258b1a84b3 0x2d2a138c003161d 0x12c3cb427b8006) (w 0xa9e0018780853f 0xac6001804b07d9 0xaee025800317ed 0xb2e001804b1515))) (q (q (w 0x30a16ac04b1161 0x3032061c0030096 0xc3bb42e78006 0xc5f342e98096) (w 0xc29d43058096 0xc04043078096 0x12c36040818096 0x12c00180bc861b)) (q (w 0xc6e02588ca817b 0x2fe2192c04b126d 0x61a1a0c0030096 0x12c4a241878006) (w 0x12c3bd436f8006 0xc02580ba86ef 0xc02584168177 0x12c00180628717))))) (q (q (q (q (w 0xc025874880c7 0xc02587ae871b 0x69e02581a68727 0xeae001804b0e89) (w 0x29602580030149 0x4421ebc04b0e51 0xc148404b8096 0x44606780aa8007)) (q (w 0x2252148c12d0155 0xb144214087810e 0x1d9c38d43ed912a 0x21a1f7c08d059a) (w 0xee464c408786f6 0x2e6c344437b896a 0x190463c86da87e3 0x10266d784b6880b))) (q (q (w 0x4aa20bc0cf1769 0x1d5405544278e5e 0xfee21383fa886f 0x76a213c17f159d) (w 0x22c04483bb0032 0x76e3a880e88033 0x70a21cc8bf19e9 0x35920e1c0e90e56)) (q (w 0x21e221dc37d0766 0xd72224c6b10d8e 0x17441428c390f3e 0x4542ff860f10ea) (w 0x1b8416d88790d86 0x21e422482fb0602 0x1c0c07444498d62 0x21d41de857a889b)))) (q (q (q (w 0x25940158879077e 0x217a1dfc4490eea 0x11243ba83bf0996 0xb6c22a86bc877f) (w 0x21e41df88710b96 0x4aa16dc6b10892 0x37c66143bf8c8e 0x37e168893b065a)) (q (w 0x4260b681750211 0x17d20b6c2d91a75 0x4820bac3bb08c2 0x1c0e24121867a) (w 0x3040648290800f 0x112638c812a838b 0x259401e87750bbd 0x27da0fdc1fb12fa))) (q (q (w 0x113e44287751166 0x115649580cf1b69 0xb6a22bc0c30155 0x342c4845b91de) (w 0x35fc22d4461911e 0xa1c230445b805a 0xa1c22d44619092 0x116e4248461009a)) (q (w 0x2272016c04d0059 0xb4006444f889e 0x1f545cf8834805b 0x118601682db092e) (w 0x116c0fd8739024d 0x133c1bf412788c2 0xb44358127089e 0x116c23082d703f6))))))) (q (q (q (q (q (q (w 0xb5e09282f2824f 0x26921bfc97d024d 0x132c093444f8a86 0x25e4006860c88b7) (w 0x7ec262845b110a 0x269c4e441fb824e 0xb6c24b81fb024e 0x7ec541800d0eea)) (q (w 0x1cca093c37f024e 0x1ac409341fb8272 0x125c4f58860824f 0x17c370437f8a02) (w 0xdfe1bf82db0422 0x94c49d846313e9 0x28605082d105f2 0xdfc2e784c50e59))) (q (q (w 0xbe62f0883e85a3 0x162416d849705a2 0x173c3a3800d10fa 0xdfa168c37f098a) (w 0x284370437f92fa 0x220430786c90602 0x125c17c8a1305a2 0x21f437882db0b12)) (q (w 0xb4435f837f001a 0x14244d386e48143 0x22168c6bf092e 0x3416d82d118f6) (w 0x6e41f1400989a2 0x3416d84970a12 0x25f400480a112fa 0x269c41642d18142)))) (q (q (q (w 0xb6c24b850905a2 0x2844be8009001a 0x36390812a8013 0x284284804d0229) (w 0xb4650f8490809b 0x137c36183f313f9 0x18dc24b850905a2 0xac050852f0db6)) (q (w 0x2401682db009a 0x29c09981168013 0x8445c08342809b 0x2860508b5b0dc2) (w 0x84416d820501bd 0xfc004805f0dc2 0xfe26580098142 0x129c1c7857b10cd))) (q (q (w 0x140424b803f0012 0x317c307802d05b6 0x1d62004c02d05b6 0x31c417402d8272) (w 0x4e2868012807f 0x17e44482bb10e5 0x285442082cf1215 0x364c4f289fa8143)) (q (w 0x14bc0a788ab0142 0x147c02f864b10e2 0x1f0c46a852302aa 0x289c24a40a18dae) (w 0x55428f805f0c96 0x1b5c3e188d50a46 0x37c050882c81bf 0x148c0aa805f0c96))))) (q (q (q (q (w 0x1f0c36b88d50a3e 0x25ec51386ae80bf 0x364c1448c390e0a 0x1ad431b86d50622) (w 0xa146ec40a18f86 0x53e480892481bf 0x2a3c382890f10e5 0x2c42f9831d117e)) (q (w 0x55431b828505b2 0x8163e186b10dae 0x17cc45f86290141 0x1ac45b5828505b2) (w 0x37c10240a18f86 0x1f0c46a81950632 0x331a108c0a10c96 0x21cc0aa82050a5e))) (q (q (w 0x1a8c38284670912 0x1b5445f82851872 0x1b5c050864b0422 0x2863e186b10c6e) (w 0x18dc45f843304ad 0x2a8a102c05f0f86 0xb64351836508ce 0x18dc36b8155050a)) (q (w 0x81402f84f90f86 0x28410280df0142 0xb6455c405f8f86 0xfd427f84de8143) (w 0x81603d873a82ab 0x3612108c28717b5 0xcf4007834f1156 0x3541c942d18676)))) (q (q (q (w 0x213c1638321051e 0x16b42ab42c79052 0xbe61d885c513c2 0xc626181990061) (w 0x21ca17cc4bf05f1 0xcf62ff861f17c2 0x32fc27c8a3310bd 0x122c42f8489067a)) (q (w 0x125c47b433d8566 0x2600481268687 0x162449f801d0385 0x19cc33a8604803b) (w 0x11b401a412794ba 0xdfe10a800e806b 0x1aba1f1c6570d41 0xe1c4859b0006))) (q (q (w 0xc6e3448b970635 0x80222dc9a310dd 0x1d5445e85eb0342 0x18fc21180ab0e1e) (w 0x264c63087ed0b16 0x3e443d44238c1e 0x11861428dd681f3 0x312c235c001109d)) (q (w 0x20a4162883d0582 0x11e616d88770592 0x21d43208a5910e1 0x1b6c36f831d0abe) (w 0x122e295854910f6 0x12462d082990d89 0x21dc163828f183d 0x2642163c84f05b6)))))) (q (q (q (q (q (w 0x722005c58b0016 0x21ea24ac27f124a 0x125624a849d94ba 0x16a460f841f0221) (w 0x25641e286cf050e 0xccc222883d10f6 0x188c344868d065a 0x21d424a88790c1e)) (q (w 0xb6c43b879d050a 0x4461a9826f063a 0x1b542fb822f1249 0x17fc307853910f2) (w 0x9bc43a868d0d16 0x119c1a78285045f 0x97416e887b0222 0x97619d82dc8223))) (q (q (w 0x65c4388c6f06c9 0xe3c03585ff190e 0x2e9c43987c70bea 0x11f443a885f117e) (w 0x120c23f845108a6 0x16e41e985c085bb 0xd3e14382ad0376 0x21c20f2c32f03c9)) (q (w 0x1a0c481848f069e 0xcf606f833c865f 0xd3e29084350da9 0xd3c197833d10e9) (w 0x4cc0068160865f 0x2a45d689210a26 0x122443a82a114ae 0x213c19782fb117e)))) (q (q (q (w 0x1d9c41e828703ca 0xc7416d887705ba 0x3612e887b0222 0x22fc1a885210391) (w 0x2e9c4394161863a 0x19c29086d50f76 0x160c0cb87ba85bb 0x74441e432f8daa)) (q (w 0x213c64685c1102a 0xcbc49289d30f8e 0x2e9c36f88730a56 0xcf6481887105ba) (w 0x97443d831d02c2 0x24440a34161801a 0x21d4351814f11aa 0x44418e800d02c2))) (q (q (w 0xe4a006c25d10f6 0x20f414380a9153a 0x17fc31186dd065a 0x44418e855d0d46) (w 0x97443d800d10f2 0xa1c05483928223 0x1b741968649107a 0xc742ae8b93109e)) (q (w 0x21ec088887510f2 0x1f4a088c25d001a 0x79429c845108fa 0x1a0c5c9884f0dba) (w 0x21ec0068879063a 0x11aa0b0c11104ba 0x58443a848303ca 0x3600688790222))))) (q (q (q (q (w 0x120c351822b01bd 0x122c2c140df850a 0xc5c0b841118332 0x58629189250a42) (w 0xd942ff826f0d19 0x119c23e88bf197e 0x37c43a81610222 0x20a419a87670332)) (q (w 0xb141648879107a 0x21dc00682c108f2 0x9e409f400d85b6 0x66435b824508fa) (w 0x2c7206fc00d059e 0x64c2fa83630a72 0x11f421a8429001e 0x4fe2338683001a))) (q (q (w 0x9141ae819700e5 0x23440f64073917e 0x1cc0348279039a 0x4fc43d4171859a) (w 0x121402481710ca2 0x37c00682cd00e6 0x17d4590887281bf 0x10d42148311109e)) (q (w 0x66416c807306be 0x5c606f883d001a 0x9e445f8355027d 0x4fe3418467045e) (w 0x189c43985391259 0x65c2bc806b0daa 0x119c341834f06c2 0x73418882c6839b)))) (q (q (q (w 0x157443d8171027e 0xb6c43b82c5001a 0x37e52e80df107a 0x21e41e68329109d) (w 0x37c2d7413f81be 0xd820b8c13f10f6 0x119c341800d045e 0x4fc36282fb10f6)) (q (w 0xbd20e6c0df10f2 0x83c2288411025e 0x922097c06b0f8e 0x64c097847d086a) (w 0x1b1417d81cd032e 0x2e4c427800d0c1e 0x5c443880df10f2 0x21cc29c8a4e825f))) (q (q (w 0x21e42338683025e 0x37e06f813f10f6 0x21ea097c43505dd 0x10dc1fc413f8dd2) (w 0x17a42cb8419088e 0xa9c34341718bce 0x93455881cd815a 0x2e9c4f3830902e2)) (q (w 0x14e41e28a911326 0x1e744398603093a 0xfc40e6422b8d06 0x1e7436d86dd1562) (w 0x8be070883c839b 0x1e7405580cf0d9e 0x2e52124c2db10ee 0x20f4367807b0e76))))))))) (q (q (q (q (q (q (q (q (w 0x21c4124841f01c2 0x73432086470c92 0x92616d88770d86 0x3c20088c3026d) (w 0x13e10a820f009e 0x2e4c427860f0491 0x8ae1da822a826f 0x4da124c30912c1)) (q (w 0x4de43d8249078a 0x16d4197422b8456 0xc4431789d3124a 0x8ac43c80df001a) (w 0xb64163883c8493 0xb9212ec2c1059a 0xbec4c3883d0642 0x325c36a81f90f0e))) (q (q (w 0x19c03485210c4a 0x213c144825d00e6 0x157452e887b0492 0x9261158879001a) (w 0x26fc15080bd0b41 0x2f6439858b0c02 0xbfc22181e905b9 0x24b436d82fb05fa)) (q (w 0x105424e8539017a 0x1a0c006879d00e6 0x924439822b10f2 0x97205ec84f0512) (w 0x3409f80bd0aba 0x5844708110817b 0xb2441e88290332 0x37c16d8877058a)))) (q (q (q (w 0x2f4088c22b10f2 0x23b4126838a817b 0x6cc0da833d0ffa 0x4442d089bf0db6) (w 0x21ec2c586010a72 0x2f4170831114ba 0x8ac43c824910e6 0x235205ec68301be)) (q (w 0x37e0a786d5028e 0x2f7c65f869b0729 0x1a6454641118912 0x4fe06f811111aa) (w 0x18a42c183590d45 0x4fc45f85210912 0x12243148256827f 0x7a605e8875117e))) (q (q (w 0x8ae0cb828506c1 0x340a786d511aa 0x9260f480bd10ea 0x4442b9869906c1) (w 0x21d409f81e90492 0x21d2088c00d017a 0x21e20f4c0bd04ae 0x7a42ff81110d8a)) (q (w 0xc3c23541e985f6 0x2f443a81e90912 0x17d20f4c11110f2 0x277443a4249809e) (w 0x8ac4824257817a 0x3405e887503d2 0x17d402782f2817b 0x7a405e82f114de))))) (q (q (q (q (w 0x21e40068001109e 0x2c439400d8222 0x95c42f800d0017 0x5c2006c11110f2) (w 0x94418340bd849a 0x3e436d86dd02d6 0x213c67d85ab0742 0x3431b855d0002)) (q (w 0x196443888730b22 0xc1a07cc00d0cbe 0x5ac2c48c69031a 0x195c00541118dba) (w 0x21ec36d811110e2 0x3431b855d01f2 0x3e65558cbe8017 0xe3c35d89c50609))) (q (q (w 0x1e7427c8925043a 0x1d9c46480f88223 0x20a40d2819902c2 0x21dc16282c9107a) (w 0xd4407c417185b6 0x118c43981110daa 0x5c400687670cb6 0x21ca0d2c00b10f2)) (q (w 0xd4406e86d50222 0x2c43c81710326 0x2cc44144111801a 0xd2a0b0c4f902c2) (w 0x3e41a6818902fe 0x3413581a50222 0x1b541888cbf050a 0x446005887902c2)))) (q (q (q (w 0xa242af82b30541 0xbec188884f0222 0x21e40b881610daa 0x7c442f400b8016) (w 0x446505800b8016 0x235445f8523033d 0x58634786910c52 0x15220b8c96d0019)) (q (w 0x14ac0b8887b0cce 0xa546434171801a 0x25ec36285a110e2 0x51c0c9890504da) (w 0x44427c81710b06 0x17fc347816110f2 0x732005c00d0016 0x1b0c1e286c50612))) (q (q (w 0x2c43a800d0c6e 0x21cc18e8ba68223 0x148c49287bb0472 0x160a0b8c00b10ea) (w 0x3431b81711692 0x44443c800b10ea 0x81403c41718bfe 0x1a2463c816b048e)) (q (w 0x21cc4f38ba70cf2 0x18dc0b881970f76 0x21e40058875001a 0x266a0b8c5ff0222) (w 0x97434586dd04de 0x1b542c1831108ce 0x21d400686370aba 0x27620c4c1710016)))))) (q (q (q (q (q (w 0x624492831704fe 0x10220c4c00d0c6e 0xb240c185770566 0x21dc0c481991052) (w 0x33dc427419f85b6 0x67c36a82fb0622 0x21dc0c481991052 0x4420b8c17105b6)) (q (w 0x21d40b888790c1e 0x49c43d41118016 0x2cc45e41718222 0x17943448313017e) (w 0x2ce3838601137e 0x47c05983b510e5 0x44443d800d0c6e 0x2c43a817110e2))) (q (q (w 0x21cc2c880b2817f 0x152433a867110e2 0x2c43a800d0c6e 0x2c9405f400b817e) (w 0x2e005887b001a 0x21ca006cc5d10e9 0x285441e40bf868a 0x47e307845a8223)) (q (w 0x1b6a05ec2550179 0xafa0b8c8730186 0x290c0b44189863a 0x30c45c419f86ea) (w 0x6965a384bc8187 0x2eba08fc00b023d 0x67c43a41cd864e 0xea401d41e9823e)))) (q (q (q (w 0xf0451b893e83e3 0x11dc626882901ee 0x20f418e81670ad6 0x2a6c627875f0dbe) (w 0x2dd403180ad0a6a 0x21ec55080771816 0x21bc3ce811f03d2 0x3de235800b08f2)) (q (w 0x1dc08fc1db06e5 0x16ac50b85ef1532 0x59e32585910d5e 0x8ec0d9802d138d) (w 0x67c43a80850c72 0x126424d816710f6 0x176442782890f3a 0xa24357800b10de))) (q (q (w 0x250a042c589109e 0x17bc54c8077023e 0x27cc2de411f93fe 0x27a4032416793b6) (w 0x21d43a9861f0746 0x1dc08f8499018a 0x21ec57485ef1532 0x213c07b887902ce)) (q (w 0x214439885f0b12 0x3362042c00b10de 0x2941e580bb04c2 0x23cc64381b50366) (w 0x2961c7858908e6 0x71428583ab0955 0xf1c210839f060a 0x6d44c8838f0796))))) (q (q (q (q (w 0x47e2c488f30366 0x2e7c0edc9b30755 0xe3c08f801f0592 0x9c413084a6823f) (w 0x6cc08f86ff0e02 0x213c3ce88f3036a 0x21bc16d88770b12 0x216042838f0016)) (q (w 0x3744a08aad12a9 0x13c00a85f50c6e 0x1b5417982f10296 0x285c439861f14de) (w 0x2140cf887b0622 0xa7a0f4c0f710f2 0x9441b883f90e5e 0x2c9c2f687f519f6))) (q (q (w 0x14cc439864b0dba 0x8ae43d800b10de 0x17d400a86370349 0x29bc36a804f0296) (w 0x7e42c4822b0c3e 0x7a429582f305e2 0x21e40428311033e 0x304c343401581ee)) (q (w 0x3cc2b085630f36 0x34441482b30592 0xe7425a84bd098e 0x1e74052894310be) (w 0x2c43782db10ee 0x21ec43a852b0c82 0x21d40b3887b13fe 0x99461e40f3802a)))) (q (q (q (w 0x52e3748bfb02d2 0xe3414382d50d5d 0x362c03b853504a2 0x33ec0a5887b13ce) (w 0x3cc43985910c72 0x169c3ce801510ea 0x2c437808505c2 0x90200ac0f710f2)) (q (w 0x14d416a89951942 0xab40df81c113ca 0x20f421f8287058a 0xccc19681e510f6) (w 0x1e740428015063a 0xb6c43b800b10de 0x7945598762802b 0x8544024085863a))) (q (q (w 0x29bc17982f1024a 0x170453a807481e7 0x12f406889b70376 0xedc0794075858a) (w 0xb1404280750772 0x21c416d8877050e 0x296203ac311002a 0x3de0e887630ece)) (q (w 0xec41748a2f10bd 0xc8440a8c1f073a 0x21ec03a8535109e 0x1764295800b10de) (w 0x496143801510e2 0x28f409280f71079 0x496295801510e2 0x52e5ec89351311))))))) (q (q (q (q (q (q (w 0x217c59683ab15d1 0x162c0708ccf109e 0x69600a88710f3a 0x23cc159806d10bd) (w 0x4ac13d81b301b2 0x20f41438c1f0d5e 0x21c43ce858b034a 0x49443981a5802a)) (q (w 0x21bc43d85330a6a 0x21c4295800b0296 0x13640194125802a 0x21d429c898c8067) (w 0xb340e8887319be 0x21c4005886f01ee 0x32d425e41bf802a 0x20a40e880e5057a))) (q (q (w 0x21dc16282c9107a 0x70600a887105b6 0x2c0a092c52b024a 0x6fc0c4804901fe) (w 0x333c0e8885f0dbe 0x21ec092801510e2 0x3fe00a88710296 0x1b6c367864d0349)) (q (w 0x2854427807510e6 0x21dc0e080ff107a 0x52c43d812505b6 0x15aa03ac01510e2) (w 0x354207fc1c707ae 0xedc2e08a5f03c6 0x21ec09286da8313 0x54438807509c2)))) (q (q (q (w 0x78453d895c834b 0x5e46b5885f18de 0x21bc2ad8caf012a 0x6fe00a88710016) (w 0x22c0b9818901e5 0xc440428a6f037e 0xa1c1628a15109e 0x18dc29c80f7107a)) (q (w 0x49416d8877034a 0x21c403a84e110f6 0x213a0c4c683002a 0xd8c18882cd0222) (w 0x5fc0b982850a22 0x1d4270887b024a 0x2ada088c01510e2 0x4442ad82850b8e))) (q (q (w 0x1384005818910ea 0x44600a887100ea 0x1384088808d0fc9 0x54438800b00ea) (w 0xc6c31e842280eb 0x18bc43980bf0cf2 0xff443a860f0baa 0x21e4437879d109e)) (q (w 0xcec121800b00ea 0x5443881690cea 0x2fe03a88790002 0x4ac088ca9b045d) (w 0x302c550884f015a 0x1b6c12a800116ea 0x21e4437879d0dbe 0x54438800b00ea))))) (q (q (q (q (w 0x21ec2ad843f024b 0x2fe295800b017e 0xc0c52f830f01e5 0x5c443a82850b8e) (w 0x49405586370c8e 0x302c5ba8aa10db6 0x54438886f0f3a 0x5fc0ac808b0a56)) (q (w 0x2c000884f017e 0x21ea079c07510f2 0x2fe05f80f30ab2 0x29da051c0a30db5) (w 0x4dc43c40f38666 0x302c437412580ea 0x4de03a88790016 0x13c661845f1079))) (q (q (w 0x17dc05682170256 0x17fc11682fb0bea 0x11b436186c7166a 0x21bc550887b0f3a) (w 0x3cc09288750cae 0x2c23c8001109e 0x21c405f807510f2 0x2c3ba8137002a)) (q (w 0x14cc09540f380ea 0x442781110146 0x21cc009801b015a 0x21c40798aa10f3a) (w 0x21bc03a8879002a 0x117c11740138016 0x21c4000884f0026 0x1d443c8479002a)))) (q (q (q (w 0x21ec514800c8027 0x2fc07988730026 0x54438807510f2 0x4e2005c00b10de) (w 0xeb4007400d851a 0x563548c148027 0xa3c01b8005031d 0xfd414840059242)) (q (w 0xac451401b87ee 0x1d637088588057 0x2a051c4490401 0xe4433403d807a) (w 0x2fe46e8b428073 0x17da079c4e10295 0x242eb41118492 0x4de004888c824b))) (q (q (w 0x134a09cc0091065 0x2443441698012 0x5ce00488a082e3 0x226a0c4c0090d65) (w 0x24423418f8012 0x6fe0048894834b 0x220a0e0c0090f61 0x2469041c78012)) (q (w 0x78600487f883a3 0xe9a0f1c0090881 0x2427641e98012 0x8060048b4083f3) (w 0x2b4a022c0090089 0x24025422b8012 0x8b600483148097 0xfb204cc0090131)))))) (q (q (q (q (q (w 0x245b5422f8012 0x8e607289bc8013 0x63c0e38b9902e1 0x114c1e883ba8477) (w 0x13dc0054243897a 0x926279800a848f 0xaa12ac4ef0015 0x363c0b842579a3a)) (q (w 0x9863cc807484bb 0x13a132c8f90381 0x12fc227404f842e 0x5be17c816e842f) (w 0x1692118c42b0461 0xcd459f42918cc2 0xa7e0128340852b 0x7120efc5cd03bd))) (q (q (w 0x1a421c41c58042 0x55624b81548567 0x34fa15fc0670afd 0x34e40c742c785c2) (w 0xb76162845e85b7 0x2a174c4070015 0xffc00542ef881e 0xbe62a6800a85eb)) (q (w 0x2a183c40d0015 0x14f400543138a32 0xc6e29f800a862b 0x2a193c5410015) (w 0x147400543298aa2 0xd06201800a867b 0x2a094c1290015 0x13a400541238246)))) (q (q (q (w 0x47608e800a868b 0x2a1a6c4eb0015 0x139c005434f8a3e 0x336066800a86a7) (w 0x2a1aac4f10015 0x1354208400b89ea 0xdd626a852486e7 0x10ea088c05b0221)) (q (w 0x1e41394395876e 0x85e10b800e80f3 0x9ce0df88f7026d 0xe861608c111a81) (w 0x31219dc33b04f2 0x1d3c3a98149037a 0x18040c740c58746 0x6f60cf8149837e))) (q (q (w 0x66a1d3c0990d5d 0x19c58a82b901d6 0xa1418e81ad06c6 0xae637181ad859a) (w 0x6f401581490012 0x272c0d243a983d2 0x6f401581370752 0x18dc15743a9837e)) (q (w 0x17fc0d283210dc6 0xae401543bb8056 0x7e42d142b98776 0x18dc2ff82ae8777) (w 0xbe400742b98572 0xae41d442f98652 0xae60f48149037a 0x17b408683f3048d))))) (q (q (q (q (w 0x6b40d243a985d6 0x114448041ad8642 0xd9c035841307ca 0xd54123804b067a) (w 0xbfc0e8810d021e 0x7fc09580ad0262 0xb840df81c103fa 0xea417f8456821f)) (q (w 0x6fc0e0810f05ca 0x14bc29a8533035a 0x71c14482b90a56 0x7a430486070b16) (w 0x6fc0de802b0292 0x1b54330848c821f 0x6b618882af1952 0xabc5aa897704d9))) (q (q (w 0x6c413a82f9035a 0xcf403582830622 0xbca0e8c0f1069e 0x9b40f281fd8252) (w 0x7441dd8b570522 0x6fc2c585ff0622 0x5240f4810f00ea 0x45c0b186e283a3)) (q (w 0x137c5d585db014e 0x4cc0578725092e 0x181c0e084a91756 0x125c015852f0c12) (w 0x6f40e881c709f6 0x1fd2053c10f037e 0x162c472841b06e2 0x9ca08bc12b0e5e)))) (q (q (q (w 0xb544e84133814e 0x14d437141638382 0x1a020b1c1c702c6 0x58a0e8c285084a) (w 0x4dc0df81c71292 0x6f401580a70012 0x29941f040098266 0x1f3c196834f067a)) (q (w 0x69418880f1189a 0x4dc1a181490012 0x7a40878075014e 0x12f2004c5ff037e) (w 0xd841d9819b01f6 0xa0c00780cd06ba 0xd140358275035e 0xd3c19e87830252))) (q (q (w 0xc4407888a705e6 0xd0c004831d019b 0x5242ff80a7026e 0x7a40878075037e) (w 0x29e19e806a8013 0x1bcc1ae8a7903a9 0x3ee19682f104a6 0x3ec16789a70271)) (q (w 0x3c427c8287034a 0x1d400486ad0622 0x262ff81e9021e 0x7c2087c3f304a9) (w 0x4ce58184b70bfa 0x28a053c34f014d 0xbe41aa40a3849a 0xd54216876082c7)))))))) (q (q (q (q (q (q (w 0x177445c419b848e 0x6bc0cf802a835f 0x20940f18c1a835f 0x6f636a89250506) (w 0x2ac0de80c30055 0xb9409a811305f6 0x7042ff81af05d6 0xaa061c6090c0e)) (q (w 0x30c18e83211406 0x4fc33185168187 0xd0417a8a31028a 0x3e412a835506a2) (w 0x1b5465f8319062a 0x6fc2ff80c30626 0x52404c8075034a 0xdf45c340998012))) (q (q (w 0x44e16181388187 0x178204cc09903d1 0x4d624b81a50402 0x17fc0f4831301e1) (w 0x26609a80990012 0x17b45f881a303f5 0x126c24c825507e6 0xc542c041358d52)) (q (w 0x9a435141458986 0x117412a41af84fa 0x51e2418146837b 0x12240d78c8b19e1) (w 0xbec18888bf00ea 0x9f435b8139018e 0x15c436a41af866a 0x16d419a827d035e)))) (q (q (q (w 0x2404c85ff03d2 0x19840a781e8835f 0x7a20eac0090906 0x6f447a41e3946a) (w 0x2d0c64e849703da 0x31c0b880490136 0x15f409c813f097e 0x6641a8835706b2)) (q (w 0x22fc07c84890326 0x6bc00485ff03d2 0x6be00481e30132 0x75409b859115d1) (w 0xd84196876700ea 0x125c04c81af037e 0x7a449282830626 0x2c4409c40998012))) (q (q (w 0x7a418980990332 0x7a2004c00909f2 0x6bc2ff80090daa 0x13e461b83128013) (w 0x52600481488133 0x2a0d7c263113d 0x22fc05041bd8246 0x2f4c0eac62911aa)) (q (w 0x27fc47141e3850a 0x42c05c84a9092e 0x250a0f4c5670306 0x95c59a81f1818a) (w 0x12a424c8497007a 0x60c0af810b0172 0x95a0afcd410582 0xe0401e83e914ce))))) (q (q (q (q (w 0x7ee25484ad092e 0x1d4c1c483a31281 0xdbc02b85a30d0a 0x11c40fd80c90536) (w 0x57c2b684670886 0xb043838b3703d2 0x131c02383bd0f22 0x59202bc5891a82)) (q (w 0x8944b881eb084e 0xf4c2c2415f9a82 0x3c04f827903ea 0x25a40bd83ad0966) (w 0x11c26682c10332 0x54c00b897e83d3 0x133402383e707d2 0x7b40a881dc802f))) (q (q (w 0x9e404f81dd83ea 0xb04242847f001e 0x9e467181dc83d7 0x5c2a185b5013e) (w 0x5ec0f481eb07d2 0x11c0cc810b12d2 0x161a00bc4cd0582 0x9fc4e7809f924a)) (q (w 0x5ee266819906c6 0x350419d8549133d 0x5ec036884083bb 0x133416081dd04ae) (w 0x57e6a0815f002e 0x38c007827906c5 0x13344b481990582 0x57c23f8017008e)))) (q (q (q (w 0x131c54f4017834a 0x2bda0bdc2c102bf 0x20fc01e817b0172 0x52c420417b802e) (w 0x13ec2b3852b00ae 0x5c41f803d034a 0x35040bd81830426 0x1d9461c414b834a)) (q (w 0x25d40fb88f50352 0xa142e981650242 0x350402382c10296 0x6441364121834a) (w 0xd9403282670297 0x174c0fb81a912d6 0x5ee0b28047050a 0x77a0eec0011071))) (q (q (w 0xa1413485b10cc2 0x5ea0efc1650ba6 0x7dc0d48c9d0eca 0x174c0b28047050a) (w 0x5960d28d410582 0x2c4c789ed07d1 0x42e263810b14fe 0x236c4a1834f073a)) (q (w 0x11c16088410cfe 0x20fc0b2821304ae 0x4840d28d41002e 0x5ee0d28d4100da) (w 0x131c0d4c3d507b1 0x6946a080470582 0x253c25a417b82f6 0x7a66a084c708ce)))))) (q (q (q (q (w 0xddc0f5c2710955 0x321c285829b0366 0x16243c880570b46 0x5c41f81650426) (w 0x6946a0806d1082 0xe740f483e880af 0x162402b83810b56 0x1b426388410c82)) (q (w 0x95c023817b0306 0x350400b883f0242 0x5e0d281650426 0x126c22585350189) (w 0x16ac35789ff0932 0xca40c040578c82 0x38c0c883690212 0x4264b08848818b))) (q (q (w 0x35042da84c306f5 0x325a090c1a5002e 0x1a3452d868b0c6e 0x864090883f08e6) (w 0xc4418c801704ba 0xbec0d282130212 0x2ccc096837682cb 0xe0c15280c90182)) (q (w 0x6c400b825d0f22 0x5940ce81cb03e6 0x84c0848311141a 0x9bc142827f06b2) (w 0x694160867700de 0x130c25b406f85f6 0x22ac510869e8193 0x160c233823682cb)))) (w 0x152c0bf825702ca 0xa14013831d001e 0x9740d28121044a 0x4860378041002e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1024059),(1,14647084127631670812676),(2,314470319957642904091991719960),(3,30830043577577799233454084),(4,132506855604333),(5,120959836307546),(6,1787965339372634116),(7,13825851550),(8,436900847076130893),(9,110514274680990),(10,6644080660),(11,110513132871734),(12,8486403103245489987743),(13,264946674236677399775751061508),(14,3800380598441633660958),(15,17716936713),(19,72846340934455337304850592),(20,1062978720179380399),(21,17046683768),(22,1490727762825199620),(23,139104396075128),(24,140202833838233),(25,48854848737170859233095372834894831639),(26,4686035998008270356504),(27,4685738737890257813528),(28,1080992566852034632),(29,106663500783767),(30,2089050),(31,128653061865493),(33,1053942375946723382),(34,9372026979813891752044),(36,13423018121),(37,36270652577777240387076114),(38,1270046982769172501),(39,1058457525413044379),(40,127007083397303),(41,139650460008499),(42,1523770),(43,314470925933361388377359138820),(44,139104127639741),(45,1071986469458370723),(46,9372085504062481956884),(47,9335106470063943704687),(48,45083332485140),(49,314474552710730131132458958852),(50,132507124990153),(53,13691617436),(54,15503794329),(55,70126220784690940204228662),(56,972878685253345428),(57,1139534414474625208),(58,12483231802),(59,69825901371471),(60,167134290649132),(61,222656339492894),(62,4026982425),(63,123709555138719),(64,59380540342290),(65,873801142919995547),(66,71032915158411854750343218),(67,1080992561953177711),(71,572019281593327689),(72,571989592027619366),(73,139104396075239),(74,129208120058014),(75,9371981919625543467102),(76,139103322218516),(77,104465954168995),(78,900803494532497429),(79,9335065929974407332000),(80,103365905457305),(81,23576378033471526839533598),(82,4464621029226963345412),(83,139103053381722),(84,571987942693027871),(85,1747438439814627332),(86,1769956437951479812),(87,1805985234970443780),(88,132503903142041),(89,4169459615448154521690),(90,139100771778743),(91,220457316237342),(93,4464621032525229400068),(94,17946748396160673323162735914537680900),(95,1008889885857824841),(97,128656552321223),(98,7969822189595405647962),(100,123709957546134),(101,873787398689071253),(102,76473450484241493418008666),(103,213860246470686),(106,4685725226541284319257),(107,1252017190694215698),(108,3758383124),(109,873787398823288983),(110,132507192090782),(111,76473450493249244576219324),(112,15503679671),(115,576943232097481940411245297800),(116,217708537167902),(118,1044962120968954014),(120,139104060407995),(121,2089191),(123,15772475575),(124,76473450484242045321576608),(125,1053945679448572087),(126,56826413176181623748255826),(127,18777313066949189590320196904626094084),(128,32989308715044),(129,8523595823),(132,1135007169239285814),(133,39881383678053067275031535555959652442),(135,122060555370571),(136,1071986469458370715),(137,83570937241655),(138,15704498268),(139,2576138398814971036839143815856158),(142,87421711769690),(143,79793568670555456074637316),(144,4706091024354388426376319412412470),(145,102814874558554),(146,131957033582792),(147,17114652897),(148,102815008776282),(149,215509513912350),(150,1751936541212688388),(151,130857656000717),(153,999917878022258841),(154,36890539285523369569820030051874562052),(155,15436021862),(156,10201530392),(157,274750365541539848),(159,9335137999664214425790),(160,8855491124145750286427),(162,1013430873176088666),(163,8892344075504718569629),(164,15704457325),(165,1085498917339275417),(166,9298226478424239046832),(167,9335137999664214417616),(168,112162870960277),(170,58830181064781),(173,252231819058225183),(175,905324690909896852),(176,1139543212916842721),(177,120957957259354),(179,2089195),(180,123159866572952),(182,972888030967963796),(183,1085494518890438710),(184,13422755912),(185,16912449656),(186,71335294362916743189946562),(188,1044962122109862046),(194,508960090381574223),(195,2292152473993411290722491982618628),(196,252),(197,1297106513885888536),(198,69825901379663),(199,16107110512),(205,70730720777159580685910106),(207,2089201),(210,12214796342),(211,14315182349742510407684),(212,65289410679057909510512776),(213,1062978718233215141),(214,76473450484245343990513851),(215,9372026982013317660783),(220,6912884791),(222,990902981246558298),(223,15704457322),(224,983045),(225,2877935295169953021982),(226,342309858516942869),(227,15033368672),(228,8302025739447267483710),(230,69825901027375),(231,2877899259225504448536),(232,5152358509833891239055771058307259),(233,1139542659469017139),(234,1139543212782125209),(235,139104395993289),(236,140200350507184),(237,3062488311447934935044),(238,102266796220470),(239,1085498915326181529),(240,1144052859925217400),(241,1139543212446843033),(242,13825990843),(243,508966138702258250),(245,1751937640724332548),(248,2576145825245358511231087121940484),(252,13422755909),(254,855787295844065370),(256,15704457315),(258,167680758104094),(259,1080990366620844114),(261,9372026982012914884704),(262,8707921652069246017699),(264,30790016950294),(265,1080963974248136761),(267,123708548432030),(272,1765480878152605755),(273,12282355862),(275,62129789599789),(277,1144016572148285534),(278,1040454674124308630),(279,128655075131449),(280,1058458625595957434),(281,240183943372144888258773549060),(283,5369307144),(284,104465886994585),(285,8855446071656332509232),(288,240183943372144890457931087876),(289,1035949974113239190),(290,1139522868662960288),(291,122059347935322),(292,999920077112557658),(293,33551196781038019763724344),(295,123157785346099),(298,122060556288090),(299,139650191573049),(300,216060678782980),(302,109963377180729),(303,15100993689),(304,102264782405689),(306,1490949),(310,132507192058014),(312,213860581916676),(315,8523409194028849610910),(317,216059605172228),(320,53879828267044),(329,6577119251),(330,1499311),(334,918837140133372064),(335,310772565826306066),(337,3758391315),(339,1765463286167887918),(343,132507124990183),(344,37935634415634),(345,1139540459708039332),(346,6912958514),(347,7181393975),(349,69825901371483),(350,104465886920857),(351,8855450586257519345821),(355,8855473083358961713211),(357,2576143350272859847990536810676254),(360,9408924966612062691517),(361,15503646873),(363,7158192487895150117023),(365,8855256872089444302868),(366,69827108986927),(367,6912958519),(371,213861655527428),(372,129206375243866),(375,129206240960602),(379,1058449279075770522),(380,14966702170),(385,8892389116999288594608),(386,3394543220520586067972),(387,129206509461594),(390,307038147393944822736010575876),(391,13691756731),(393,139103322218586),(394,15101321306),(397,123710025097306),(402,14499649805324959498244),(403,123710024704090),(404,14966579290),(407,76473229073771915504124092),(413,9408852887575332855865),(414,139103053652058),(415,131405465510039),(417,58830785044530),(419,855787295642853536),(420,17114685623),(422,121509659238490),(423,139103053258842),(425,122610379219034),(426,122060555894874),(438,4631060530),(439,59380540866588),(441,927853687049044059),(442,1008927826257346651),(443,1747458785141817348),(444,123709957939398),(447,1058459174680486046),(450,109406776270916),(451,127008492945615),(453,2576101250941131395784070798860322),(454,2877975834164675854366),(457,4685905389768638054430),(458,9372026983113165430979),(459,13423386818),(460,918838790138970266),(461,4685896363877215911983),(464,8301890617165868900409),(466,1468229558850871362),(467,837769594302906450),(469,45634631729156),(471,17114603703),(474,17114685665),(479,14462819373070820950046),(481,10940022933),(482,8389533741),(487,131407411994782),(488,122059818082454),(493,1080995317913796767),(494,6577217572),(497,72846488553457669969150128),(501,72544109475045882166034568),(503,103366375366816),(509,32039412254177979615526942),(514,572019282331623503),(523,29017208394613598349279262),(526,67708000215087108511219864),(530,139103254831279),(536,1071983718397690031),(550,145690525548574),(554,38387527208270343327563806),(556,72846340934455336969306265),(560,1085491217872388249),(562,8892339551011886981272),(564,76775645036649803500224571),(566,69825498677279),(570,12282224793),(576,1085482422651699358),(579,9335137996364337193136),(582,1008927826593300680),(583,1080978823360118984),(584,68726725296185),(585,1080987069898670280),(591,544981188671119380),(594,1053952276450648122),(599,8892186427520883359801),(600,8855446071660761366586),(648,122608164405407),(649,66524614680598),(651,8486515705882168803478),(662,140203907703009),(676,140202833862830),(679,69826572542026),(682,62129319632943),(687,132506252198041),(711,161634853437479),(714,17114292335),(729,100065961246871),(730,15101321390),(733,17114448063),(735,8264979114616651776094),(752,6577340471),(759,69825901060143),(760,1080973869248774251),(761,76473450412164107768037529),(782,828759099936391304),(784,112162938249370),(790,138554573168874),(791,1071985916682657967),(802,999917878357901465),(828,876589),(831,9372081028507381448758),(832,628946386445522133719029514414),(860,123709957791897),(861,458787),(871,69827108986911),(873,878301993499820183),(899,7584145453),(903,3186987),(907,3187007),(912,3219739),(917,3252519),(919,3219787),(920,3219805),(926,126457461932231),(931,127558852739273),(933,139651399532613),(936,3252551),(941,122609372487854),(947,13825990839),(948,126456052408487),(949,6577414199),(952,1008910231185637528),(953,129758144356522),(959,72846488539942471228522672),(961,1400997),(965,1076464777096978586),(967,72543814219044958725963834),(977,26307264521),(978,1080973869248774242),(985,1080994218401947820),(986,128658296160306),(987,572019282264465499),(989,139104127639708),(991,16175128751),(992,1013430876397707417),(993,1080992568865448047),(999,139100771770522),(1022,62129789821002),(1024,569483248557709473859642834972),(1032,1135035761172521014),(1036,45084540608549),(1038,534846318811117921241675260040),(1069,1013431976714305689),(1107,139100973129898),(1108,118760544854169),(1109,15906611389),(1114,123158724870213),(1116,69826370822199),(1118,1486237360290619461),(1119,16980213949),(1122,572019281996030043),(1129,7382818854),(1130,139104396091548),(1133,76775275867520120086290486),(1134,123155503644693),(1135,1080987620124197023),(1136,12282355872),(1138,60480320782378),(1139,131404995747998),(1142,62129789820970),(1143,6577414194),(1144,6174687261),(1145,6577266724),(1153,69826572509246),(1154,132507057873052),(1157,132503769120928),(1159,69825498669118),(1165,9335137992517120098464),(1168,8523472958),(1169,1040455223880523926),(1170,139103322218668),(1172,6107463705),(1173,8523489359),(1176,8892393607401084805182),(1182,69826572509222),(1184,7382818886),(1185,69826572509254),(1187,1884165),(1190,127558852739270),(1193,62128917127176),(1195,30790016860180),(1198,508960090515644448),(1203,132506722296015),(1205,132503903371448),(1209,17114579127),(1211,103365905473687),(1213,15705358435),(1216,110511657263254),(1218,1139534415682797725),(1219,12752183462),(1221,8560329682882506653832),(1222,508967238213836873),(1224,7248560201),(1226,6510231581),(1227,15973802185),(1230,1080992568463392864),(1234,122060287893705),(1237,508965588677959753),(1241,32439351353369),(1244,1085498367852232860),(1247,7584178244),(1249,8389484604),(1250,876621),(1256,69826169856038),(1259,508967238280945737),(1263,7248633892),(1266,12818833502),(1267,69826572542046),(1269,6174687305),(1270,131956429430987),(1275,508960090515800137),(1276,30789681315865),(1279,69826572509278),(1280,8389361723),(1283,1144045712696983711),(1284,8892267489015909703772),(1286,12483739699),(1287,53332622417945),(1288,14832083004),(1290,69825297080375),(1291,69826169856094),(1293,8855473093252888666182),(1294,7584178212),(1295,6174761033),(1298,6912884786),(1304,102265051635863),(1305,6174613524),(1306,139103322218685),(1311,15503794339),(1314,6174572569),(1317,1080992568462647392),(1320,109961364078674),(1325,1080992565644075062),(1329,1144046262452551806),(1330,123156108107928),(1332,68727060832347),(1333,14497136735),(1335,1058450378654703779),(1336,69826371133531),(1344,7181393970),(1346,1062978717293699247),(1351,1085498367650930864),(1356,69825498406943),(1357,69825498374175),(1359,7969898764533436194964),(1360,8389402653),(1361,88517196349520),(1362,17114603710),(1363,1139539911093215405),(1379,8855491099960185708638),(1394,6107578445),(1395,6510231629),(1396,6577340475),(1401,1008921229187940551),(1402,571989592027619350),(1403,6510305300),(1404,53332421525529),(1409,122060287697049),(1414,6510305353),(1417,6510305305),(1418,12752183449),(1420,572019281995718711),(1423,8855473106448706035808),(1425,1085496718383702214),(1430,3959881757),(1433,7248355364),(1434,69825498677327),(1435,753683),(1441,5503524884),(1446,123159329726664),(1449,130857387499686),(1450,127008492822678),(1460,572010484292198432),(1464,15905824865),(1466,1024045),(1467,106663500832919),(1473,265743167696117780),(1485,69826572066863),(1486,127008694321353),(1487,5503483929),(1491,69826572542014),(1492,7584178249),(1493,51683221266458),(1494,69826572148783),(1501,1053968765165641822),(1503,5503524889),(1504,72543851211630997027774617),(1507,123709957996697),(1508,8892344074404938490016),(1509,69826572410959),(1512,69825901322319),(1513,132506990739664),(1524,671779),(1528,1342104577746755623),(1535,1139543212849717450),(1538,7248355348),(1541,8389402701),(1545,490942940676767764),(1556,8389492795),(1560,69826572460111),(1562,572019281593229374),(1564,132507124990184),(1565,66524480421913),(1567,139104060407869),(1569,37387153735700),(1570,7181320242),(1574,12550856857),(1584,8389484580),(1586,1144028117624897718),(1590,69826572116015),(1591,130857387475129),(1593,7248355353),(1596,62129655504975),(1599,1044936280432279688),(1603,7248601156),(1608,8707921659766498492578),(1611,1139541563380416668),(1616,56628607336493),(1622,1013428673683046548),(1623,1040440927007817886),(1629,1085497266528575663),(1631,139104060408012),(1639,15503794359),(1651,138552223965370),(1654,7181205540),(1657,1085498367919390895),(1673,1144046262451945540),(1686,8191327255110419177624),(1688,1062978718233223341),(1695,8855473085561676226654),(1696,100065759666233),(1697,129758144315567),(1700,5503483933),(1720,1080992568865448030),(1733,1080992568865447998),(1736,8855274924975357558894),(1738,8855491124145750409254),(1740,1085491220154384585),(1771,1013413282600845465),(1772,123707676033177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2178986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226044808d01d9 0x69409082790742 0x1044a9821281db 0x48600b825d034a) (w 0x18dc32f86dd04ad 0x21220b2c285151e 0x1dfc45f85ff0d8a 0xa1417d801702ca)) (q (w 0x20fc09080b1063a 0x1bc0d28d4101da 0x2a3c46a814c81db 0x20fc090826d055e) (w 0x6440ca835106b2 0xb0403780ed0332 0x17e2037c1a51a82 0x2c09482ed01ba))) (q (q (w 0x13f42ff830f05d2 0x1b1c362883909f2 0xbec4e1822f0002 0x7940ee40ed9092) (w 0x20fc2578199004e 0x6946a0884901da 0x10411b4027850a 0x78c18b846718fe)) (q (w 0x35041608285004e 0x9e00b825d034a 0x160412b852b13fd 0x35040cc84c30062) (w 0x29441f4121834a 0x6943c88121029b 0x486420801704ba 0x6940908a350299)))) (q (q (q (w 0x210400b825d0f22 0x1bc01382130212 0x422013c2fb034a 0x27941d0406f85f6) (w 0x11f4007852b04f2 0x130c04f88df0b02 0x6946a08199002e 0xc5c51a812704ae)) (q (w 0x1a0c092806f117e 0xe92037c027002e 0x7c1e583c906da 0x33c07486ff0ea2) (w 0x95c6188a99175a 0xc44506883901e6 0x1bc41f84730212 0xb2434181250b4e))) (q (q (w 0xbec00b825d034a 0x1bfc08f406f804e 0x1dc54c85ef019e 0x5c12e88410f22) (w 0x2c3401e411f834a 0x5c12e811f1096 0x3b607683111072 0x16ec24182d10b05)) (q (w 0x35040cc833b0a92 0x32ec3ad80f8823f 0x235451a848918ca 0x53645f83190622) (w 0x216a0b2ca0d0d5d 0x28440cc89e50a56 0x47c12b814d1092 0x3b441f84af0332))))) (q (q (q (q (w 0x9c03788450b8e 0x9e0d28d4105f6 0x1b72037c2c11216 0x24c2076c8491412) (w 0xa1418e80ed11aa 0x6946a0819509f2 0x60c2b6846712d6 0x375c41f84f900de)) (q (w 0x35041608027050a 0xabc42040ed834a 0x18e3c8853500c6 0xbe408fc2e904a9) (w 0xbc4107821500d6 0x171c4208a17045e 0x18c2b584670d42 0x2b4393818b16d2))) (q (q (w 0x2a84605879116ea 0x212400088390592 0x375c41f80ed0be6 0x35041608027050a) (w 0x5360d2801704ba 0x20440b580bd0655 0x37436e86db045e 0x2ac38b80010c6e)) (q (w 0x302c3c88b751542 0x3b42f9884909fa 0x9c1428dd7107e 0x2f60d28d410582) (w 0x1b14117829918c1 0x27920bdc5ff120a 0x62c5b4814d00c6 0x1e445ba80ad0e4e)))) (q (q (q (w 0x5ec1648aa11816 0x20fc07685f31092 0xb0401382851bae 0x69400b825d1a82) (w 0x14bc27e803480c7 0x37405e8114806b 0xd40c8819500c6 0x20fc07685f31092)) (q (w 0xb0401382851bae 0x1bc0d282c91a82 0xd40cf884a806b 0x4241808838806b) (w 0x20fc0cc835f0666 0x350416086bf14d2 0x69401a8213004e 0x24940904063807a))) (q (q (w 0x35040938dd904fe 0x69401a8213004e 0x20fa031c0631092 0x97401e8063161a) (w 0x81403c4063802e 0x1b6434582271736 0x3fa037c5350a66 0x1a2c30986110c92)) (q (w 0x5741ad826f0d1a 0x27dc4ae8183027a 0x1132037c47300de 0xf2c36e801f0c92) (w 0x30d436f8535071e 0x11cc03182570592 0x97401a8213107e 0x1ba05ec1a5002e)))))) (q (q (q (q (q (w 0x20fc05e806f863a 0x97416487910582 0x18c12b8027002e 0x2f60d280350426) (w 0x11bc05683090d89 0x4ac30780790d1a 0x192449080cf0e6e 0x21245ba87910dba)) (q (w 0x18c12b801704ba 0x5e0d280350426 0xec1dc81e514dd 0x9dc41c84b5096e) (w 0x5c0ac8c290986 0x9c6a08ba7045e 0x18c33f80bd04ae 0xd410988490c1e))) (q (q (w 0x95c36f852b034a 0x119c0e4401780c6 0x249436a85ff0d1a 0x5c6ec826f04fe) (w 0x84c0318257004e 0x350405e8199006a 0xc741af4017834a 0x9c05e8199002e)) (q (w 0x5e0d28d410582 0x9e183831b04a9 0x376201ac3070be9 0x260201dc27f047e) (w 0x10d4035406381c6 0x130c492809f057e 0x2a03cc1990076 0xbdc0ab80cb05de)))) (q (q (q (w 0x10d404f400b8246 0x5a05ec03b0c62 0x1b40f040cb858a 0x2074259835481c7) (w 0x2c26389810216 0x4da005c195008e 0x3b624b8a2500da 0xd3c0054109850e)) (q (w 0xb043dd80590212 0x2e00b80cb01c6 0x153c0d9802d1179 0x4dc2028c870b42) (w 0x70424d849900da 0x8042f087b70bfe 0x5c0e3800b045e 0x2e12b80cb031e))) (q (q (w 0xb60cc80bd0c59 0x2844c282790b69 0xb407187bb00b2 0x2e065800b099a) (w 0xa1c1a1402d82ce 0x3cc05ec13700b3 0x2c01e802d045e 0x2cca005c0cb002e)) (q (w 0x403a402d9032 0x17fc0fc802c8003 0xb6065800b02e2 0x1aa4084c1f90b3d) (w 0x2c06585ff005a 0xb62a183868017 0x42e00b8d410225 0x174c63f823d03ed))))) (q (q (q (q (w 0xa140ea4113808e 0x4861008490822b 0x2c142811303f1 0x4da089c2c10216) (w 0x14b41a58089190e 0x18cc187817f0d2e 0x17fc5e485810b0e 0xec2af8199022a)) (q (w 0x130c1428dd71156 0x42c160800b0226 0x4545b881728077 0xec0e3810b0016) (w 0x1b52005c017058a 0x4bc04f403b8626 0x44e4f3822e8113 0x1912093c1df00c9))) (q (q (w 0x9fc492412f8b6a 0x42a09ecdd90daa 0x19ac01a414d80da 0x1b6c32381ce806b) (w 0x63c0778c6d1536 0x31b40e74157838e 0x3bc0ab85350a66 0x5cc55081c7031e)) (q (w 0xefc36d4157838e 0xefa0accc6d1536 0x5640e3415d8c92 0xf14056417b831e) (w 0x2a842b4850d02f6 0x71c23981730382 0x1d20bdc18f02e2 0x2b408886171852)))) (q (q (q (w 0x13e4287850d06aa 0x79431041818382 0x60450080750222 0x5742fa830705d2) (w 0x14ac0c78637010e 0xb5a088c5350a5e 0xba40f2800f061e 0x16c2fa830705de)) (q (w 0x2a84056405b8052 0x70434386150c2e 0x4440c7817108e6 0x5c085815702f6) (w 0x32c0b98257038e 0x31b409541118016 0x5ec29a85330222 0x5c08581c702ae))) (q (q (w 0x44612b80cb031e 0x1b720abc3c502e5 0x2b463686db054e 0x11bc0ab86c50612) (w 0x5cc30781710382 0x63c00b860f0d0e 0x55e12b80cb02e6 0x4ba0bdc4c3025d)) (q (w 0xb400084c30052 0x21c32081370986 0x42c12b811102ae 0x32c0b9818f0016) (w 0x32c0008172805b 0x63c30781208223 0x275a090c0cb02e6 0x5c40c781c70b2a))))))) (q (q (q (q (q (q (w 0x4443078121076a 0xb40658173031e 0x4f451a8030805b 0x5c2088c00b0216) (w 0x4440e384fb143e 0x44601e80cb005a 0x48611782b7002d 0x71c2398aa306bd)) (q (w 0x8ea097c18f02e2 0x1da43c181ef04de 0x6fc09781e50ee6 0x190416081251356) (w 0x13e40888257026e 0xb409e81c70daa 0x63c0b8810b0016 0x2c6403a41258196))) (q (q (w 0x4dc00b8125025f 0x44412b80cb031e 0x1d458c818e824b 0xb400b81250622) (w 0x32c09b811104ae 0xc2c0578742824b 0x3a057c50b0a0e 0xa433581e503fa)) (q (w 0xe5a014c31100b6 0x22fc174843d0462 0x8bc043898c80b7 0x32c0c7817102af) (w 0x1b520c0c11104ae 0xa401a849300b6 0x494016800b0302 0xe1425e40298aba)))) (q (q (q (w 0x82400780db03f2 0x17d42fb82ef06a6 0xd4239810b0c6e 0x1ac005827f041a) (w 0x23c19e88bf069e 0xe6202dc0cb02e2 0x83c69881e5069a 0x1d402d88b881b7)) (q (w 0xd3c035803501b6 0x5c0b8808f067a 0xa40ab80cb0016 0x4940168171011e) (w 0x44412b80cb031e 0x28d40cc81448053 0xd6085800b027a 0x3c1e1817d0209))) (q (q (w 0x11f40908d431922 0xb042c0809f0852 0x22fc18883170632 0x2c0cc813d146a) (w 0x42c01a84c30216 0x32c0168029038e 0x1f0424288be8053 0xa2016c13d146a)) (q (w 0x7ca01ac10b00da 0x32443b483c301ce 0x19c02381ab0bf6 0x16e36a831100d2) (w 0x22e401580bd0079 0x18e436a831100ea 0x27e1178137031e 0x5c160803500b6))))) (q (q (q (q (w 0x2c01689ed0196 0x5a02dc0290216 0x350c065800b013e 0xd402d8191001e) (w 0xa401689ed08f6 0xaa01ac10b0016 0x13ec26f852f02ce 0xfcc0e382e9092e)) (q (w 0x8bc0a481e680b7 0xb40c7813700b6 0xfcc065810b0052 0x1b40058035087a) (w 0x167a01ac10b0052 0x16e2c480cb0292 0x7b41ef8359153d 0x32443b483c303e6))) (q (q (w 0x4dc02d81ab0bf6 0xd41c0842b029a 0xa402380cb0582 0xc4403480670216) (w 0x5a01ac00b0daa 0x125c06581370372 0xa40368035067a 0x11c0d440358216)) (q (w 0x1da430e405b898e 0x1ac04680da80cf 0x1dcc06d4069869e 0x1a43b9800e811b) (w 0x1b5c06581130456 0x63c26380c50016 0x9fc03680670196 0xb040858029008e)))) (q (q (q (w 0x1a601a834f00d6 0x6dc034852b0265 0x1b426380670566 0x3b41a7806b04fe) (w 0x11c00b82870582 0x32c085800b0052 0x54c0af4067806a 0xb401e8375032a)) (q (w 0xb40338256805b 0x42c00580290582 0xd445f86d5006a 0x38c085402d8016) (w 0x32c01686d70052 0xc40a9805a806b 0xc62668199153e 0x71a02dc19100c5))) (q (q (w 0xac01e803114d2 0xa40168173006a 0x32c08582c1031e 0x2c093810a8053) (w 0x123465d402d8052 0xd44632834b0daa 0x164400481088063 0x32c014822f026e)) (q (w 0x151c0644009805a 0x30e422c826d067e 0xd62e382850abe 0x5fc0bb8a810491) (w 0x2c41368b4d0866 0xa1c15786a70efe 0x171c117802d050a 0x2c0148009006a)))))) (q (q (q (q (q (w 0x52c00b82c10216 0x2c0148009055e 0x2bcc1f140098216 0x171c01a8b230606) (w 0x2dd40564035850a 0x2a840e68a9b0256 0x5c0e380771816 0xbc0b982570382)) (q (w 0xb40048035026e 0xb04085800b0052 0x1a4c0f740178196 0x2f1c67381510032) (w 0x151c19880710976 0xa1406e865b067e 0x66261855f08c2 0x1a8c244830f0001))) (q (q (w 0xd400b84610032 0xb04004802f02e6 0xa14065800b0216 0xa40cf802d0052) (w 0x5fc0bb82488003 0x1a9c3bf80b10866 0x952004c191050a 0x17c36d400b860e)) (q (w 0x6601f84aa802f 0x2a645d68c31019d 0xa2415082ff06ee 0x102c104800e8053) (w 0xb606e89b9192e 0x23b2017cd95113d 0xa2c00640358146 0x20ec0218844801b)))) (q (q (q (w 0x31e40b5803480c7 0xd64f38ba70c76 0x1e9401a899110c9 0x19e2d081b50366) (w 0xe447982971685 0x224c2c580670d5e 0xc54189825480d3 0x79c04fc3f300e3)) (q (w 0x163c35740a38686 0x11bc28a40b1855a 0xe3c4f583cb1a92 0x31624b8ae4817b) (w 0x3265f486790069 0x105a065c6bb0069 0x1a1c4df892b0722 0x10c42da8b9c81b7))) (q (q (w 0xe4464340e38762 0x4ac06780ad06ee 0x2d4c33685b481cf 0xc5425a40ed9246) (w 0x42612f882c820b 0x12ac2d1829711dd 0x210c1c7858b092e 0x16ca085c16f1076)) (q (w 0x1cf408284bd0986 0xc5403883551b32 0x4c415841058626 0x17fc46a85a10b3e) (w 0x8741c481c48223 0x13e44928099094e 0x125c28188f08227 0x49633c80aa8243))))) (q (q (q (q (w 0x2392099c121018a 0x274400d870f17e2 0x19e40908133051a 0x192c24b86af0d76) (w 0x51613880aa8037 0x153a0a5c0cb10fd 0x310a0a6c9bf117a 0x8601280210046)) (q (w 0xaac12882890719 0x14d429986dd00ae 0x8e052893d0b12 0x8b2012c33d023d) (w 0x2bd400280d101de 0x4964e28124823f 0x5462b2846d08a9 0x136254804d1755))) (q (q (w 0xa7c255829719d9 0x1aec13886af051a 0x54e09286790b16 0x42026c4970099) (w 0x9ec09540118a0e 0x1dc35d86af02af 0x6d41ee415f8b12 0x57c0748241001a)) (q (w 0x362c4818d0d76 0x40c5e8836b07f5 0xb2c00884a709be 0x46297849708da) (w 0x204420416f89f6 0x1abc143828d14b6 0xa1c0a9884282e7 0x1640d2417784ca)))) (q (q (q (w 0x35c1084059826e 0x159a06bc71d0256 0x1eea0adc53102b6 0x941aa8cbf023a) (w 0x46c3dd417d864e 0xc4419886d505e6 0x2a419083928237 0xb340e9417f975a)) (q (w 0x18040644181988a 0x153c295810e8193 0x604449410f93ce 0x2d616680b48303) (w 0x9a0c5cae910ba 0xa5400740278626 0x4940a182da832b 0x19e41388305038a))) (q (q (w 0x219c1c786bb138a 0x125c24c8315173a 0x224c0008287188a 0x36a0cec7ad108a) (w 0x18ec3008ba918da 0x36a0d4c8551072 0x210c52d80430c76 0x1cac14780b08087)) (q (w 0x2eb407480430642 0xfa021c55d0352 0x10bc4328c051782 0xec0878b9d0bfe) (w 0xc441898071062a 0x69c00182a28163 0x4ac06780e904b2 0x1b3c63680038d5e)))))))) (q (q (q (q (q (q (q (w 0x210c000826502ee 0x2f2c06280c90242 0x36e0ce82e10162 0x1b3c0bf8bcb0085) (w 0x2834622884310aa 0x674000855d01b6 0x2c624b80b08087 0x2e74031817f0949)) (q (w 0x2c4563852b092e 0x42ae80430d5a 0x8a41854043833a 0x1afc06082a30542) (w 0x4d417f82da81b7 0x7140558313062a 0x12644e2812d005e 0xa4c35d81b5092e))) (q (q (w 0x41438281188a 0x25ec3d688451126 0x210a096c0430f86 0x4b417080c90bc2) (w 0x25ec0b2804312f6 0x8d43d940c98086 0x125c038803b05e2 0x43c421403b8622)) (q (w 0x125c0d4831302fe 0x362c18e816b0076 0x406486ad1776 0x10e021812d0aba) (w 0x32625f85cd0e8d 0x10c689812d8e96 0x50e0a1830c82cb 0x2244051c2870145)))) (q (q (q (w 0x2264425860102ca 0x127a021c043113e 0x271433c8a330286 0x2e744188867018e) (w 0x60424b83150d72 0x224c3d6855d0d7e 0xb2412f883082cb 0x4945c1813482ef)) (q (w 0x19e4138802f038a 0x1aec1898315138a 0x60435684970932 0x224c0b287c302ee) (w 0xe2a09ac0430f5a 0x684126821f05c6 0x2e9c4f388ed188a 0x18ec50e89bf0a9e))) (q (q (w 0xfc5a1886482cb 0xe3c169801882ef 0x6466788648033 0xb240ed401982ca) (w 0x1ea442a882f10ca 0xc5408786b9173a 0x6424b80b10626 0x6ec19689868033)) (q (w 0x222457488d310aa 0x39a058c7c302ca 0x17bc0c682c91366 0x222441780550e0e) (w 0x5ac08786b90076 0x362c1898315063a 0x251c05884971ae2 0x10c09a801912f6))))) (q (q (q (q (w 0xc545ce874a8033 0x10c0c584971a26 0xee00c88990b16 0x2c6164825f106d) (w 0x62c24b809f0ff9 0x22642c5803b035e 0x660218019113e 0x2e7424788bf065d)) (q (w 0x1c418a802705d2 0x9dc041403b8626 0x29bc10a87bb0b6a 0xbc408d82f30daa) (w 0xc7419088570622 0x130c6564043908a 0x12ac05c80c71062 0x6ec0768867071e))) (q (q (w 0x10c28982ad01a2 0x435d80c50226 0xec24b8845050e 0x2bd406980368087) (w 0x1684158859e806f 0xa3418886d50bfe 0x31ba041c6af141a 0x29bc3178245195e)) (q (w 0x208a04fc3cf0622 0x27c042883b177e 0x125c00082bf0986 0x65c312811b0076) (w 0x21618886d50f76 0x2d4c2da825b0539 0x18940cb8085173a 0x46c36a83cf0f76)))) (q (q (q (w 0xdc00340858622 0x30417340078122 0xe3c5a18037834e 0x27c064883a813f) (w 0x21402a8bad000e 0x44c04186ab0b1a 0x125c06286bb0242 0x169c00080210086)) (q (w 0x1e00c80f70076 0xbbc5e085b30a2d 0xc54013835505d2 0xa8a021c31300e2) (w 0x4ac4008259036a 0x16244208c6d0d9e 0x1aec09081130106 0x125c06282071796))) (q (q (w 0x20e00089470086 0x652042c11b06fd 0x34e189817d004e 0x31c00a82c913f1) (w 0xa2457485890212 0x34c24b80b500aa 0x1e00380190106 0x4b400ac0370955)) (q (w 0x125c44f87b90d5e 0x484062884b050e 0x3dc00380190076 0x1dac42540378032) (w 0x22442c480190086 0x20200cc007006e 0x17fc5968a250936 0x2d436a885d00a6)))))) (q (q (q (q (q (w 0x20dc063809900ba 0x224400c825f0162 0x212003c007006e 0x79455388a7124a) (w 0x20b40dc88228033 0x12143b38072806f 0x16d2040c2cd08fe 0x26943b34083852a)) (q (w 0x2042be852100e6 0x85a039c083059a 0x11a4428407f80fe 0x2c4c45a8b9e8103) (w 0x23c4134085892e 0x21604288311056 0x237425680bb1809 0x22044158861116a))) (q (q (w 0x1ac107808c8163 0x2361a7833d0f76 0x46c0de8307001d 0x2d604687bb084a) (w 0xc44069c08d0daa 0xd5439e8d2c81cf 0x29442640ed84aa 0x16fc163809710ae)) (q (w 0x9940b480ed0a56 0x208c639883a812f 0xc84295811e8213 0xeaa08dca151172) (w 0x20ec0638b43165a 0x2c454c811b1046 0x994000809700aa 0x25e003808501ce)))) (q (q (q (w 0x91a08fc2c70f1d 0x12d425b873d0b66 0x20fc0bf8850825b 0x14ac09641359102) (w 0x39c0b4811f02cb 0x1c042809709f2 0x1aec5968240823f 0x2cd408d8845175a)) (q (w 0x47c02a813508da 0xd3c19e806b043a 0x994000809709f2 0x1c04280e7141a) (w 0x219401f8c04812f 0x47c08785f0823f 0x27dc05d882e821f 0x283c1d5411f93ce))) (q (q (w 0xe408f883100d2 0xd542d9822c8073 0x267408780390a56 0xe4033406984ca) (w 0x30c12340678d52 0x14ac11684b50b66 0x13e419e8a5100ce 0x9944ce816900d2)) (q (w 0x14ac01c4069800e 0x19a01cc0ed021e 0xe427c8a5102ca 0x26740b482e100d2) (w 0x1c042809704ca 0x46c1ce84b08073 0x22e42524067896a 0x18c03387c31b22))))) (q (q (q (q (w 0xe4563852b0a6a 0x25c4ce81690002 0x1844fc4039800e 0x20ac46e828700c3) (w 0x572031c001107e 0x4402686db0e42 0x18c27d852f08da 0x4a40074011892e)) (q (w 0x34a005c00b06aa 0x1c17083110022 0x18dc4cb40678bb2 0x18a034cd3f0db6) (w 0x14bc0344063892e 0x1a401c408580c6 0xbbc123406980ce 0x2d5404a85b316ee))) (q (q (w 0x19040114095947e 0x80a04bc85710a6 0x92c17582fd0d76 0x22e442040c38db2) (w 0x1ec39a80c30046 0x25c2998535175a 0x41328a0d026a 0xb740af407b800e)) (q (w 0x413288451116 0x46427c8b368187 0x2cb4086872506aa 0x30c5d6807b016e) (w 0x14d42998095012e 0x4d42ec80690a56 0x19c5068039010a 0x19e003800104ca)))) (q (q (q (w 0x279c081815502a1 0x44031852f09f6 0x292c33c814a8023 0x61a031c88110fe) (w 0x27e45078229015e 0x20bc143839b1876 0x435f89e71086 0x1934119406984ca)) (q (w 0x27e450786db0452 0xe6c0638c3b01aa 0x21144498831050e 0x1a6132800100d2) (w 0x153c417803f01e9 0x91c1f983eb0082 0xec411680d10b66 0x2222020c0010b9a))) (q (q (w 0x19e406540238046 0x1f0c011807b8c02 0xef400882650082 0x18c034852b0072) (w 0x1c000806705c2 0xb7406c81568023 0x162c14380c70d5e 0x442288931062)) (q (w 0x14d42998011010b 0x994170806300d2 0x4603380070002 0x22e401180b31081) (w 0x14bc3e1897b012e 0x14bc0428041158e 0x20429585350a66 0x9940338011158e))))))) (q (q (q (q (q (q (w 0xca008c039000e 0x24457a828f0642 0x13ec07e40239632 0x1c840264033892e) (w 0xe627d8a9b02b2 0x35240d384ff0179 0x218445a801f13d6 0x1b4398827b0dfe)) (q (w 0x191c58f815d019e 0xa00fc7a101de 0x14dc0628121092e 0xe367828718da) (w 0x23405a8a850015 0x7c36d852b0006 0x31b43d083110d7e 0x4400386bb0d9e))) (q (q (w 0x2e29780388007 0x1c07382e10006 0x1bc036883a8007 0x1e4441f88db121e) (w 0xb6418880ef0006 0x400380e70022 0x1abc06d82588007 0xa1c35d827b132a)) (q (w 0x33c0958741003f 0x846188c6d1536 0x277c0d080348073 0x82c525867911da) (w 0xb8401c803590fe 0x1ec4214039800e 0xc17080010072 0x1c0b788808007)))) (q (q (q (w 0xc00380e70bb2 0xe3c28583048073 0x54c35d8679138a 0x1b4020c7ad10ce) (w 0x41438a9b0186 0x1c44088450022 0xe00180391126 0x2a419080051171)) (q (w 0x2a002c83f10a2 0x7a005c52f142a 0x1d04390872b0046 0x2a4067812b01d2) (w 0x2c0108c3118da 0x440778a0d000a 0x2e00380030002 0x90417e81b50201))) (q (q (w 0x2eb454c8c310d76 0x140058839165a 0xc0008a0d0042 0x16003801101de) (w 0x30a005cb2d02a5 0x220450a85350236 0x44228857051e 0xe0038003000a)) (q (w 0x27fc12885350719 0xaa407b8853127a 0x5ac0e140059862 0x234c4ff818d04a2) (w 0x21f458f85891206 0xb2435d80b100a2 0x4615487a11056 0x7e188803301cd))))) (q (q (q (q (w 0x218c06380291809 0x1b7c4ff8005105a 0x250c50d402381ee 0x8c164882c8053) (w 0x5a453580f713fe 0x3dc4a38029073a 0x182011c2cd0022 0xa2406386bb04f6)) (q (w 0x27fc0028221105a 0x1661880f70dbe 0x31c61d82fd0465 0x20b4019c289165a) (w 0x25c5d6828902be 0x3dc4a380050a6a 0xb340088c31003e 0x15a002c0070006))) (q (q (w 0xb24144882d0b12 0x3dc4a3800504c2 0x4400f8023077a 0x160038003059a) (w 0x1ac2fa84630049 0x4a4091800f0f76 0xd4164800a8023 0x2e3d0887f1056)) (q (w 0x8e130807b10a9 0x2cb40198153105d 0x2a646188bad0042 0x20bc099814c8043) (w 0x1cbc01082c90f1a 0x2eb454c812b019e 0x8e0708c310046 0xfbc1a3809b0435)))) (q (q (q (w 0xcb43e78a65114e 0x25a019c2cd0622 0xcc6b889470042 0x14001800b0046) (w 0xb244174021800e 0x984110872f029a 0xcc6188d8b0042 0x2c00180230282)) (q (w 0x42002c007000a 0x2a9c4538215009e 0xaf2005c32d0f9e 0x24f436e81bb063a) (w 0x1c169887d163e 0x22a2008c0050006 0xc7458a4021898e 0xe7401440238dbe))) (q (q (w 0x39458184bd098e 0xa429580228053 0x88c009402385a6 0x4e072802100b6) (w 0x1400180230021 0x4617c8028800b 0x32010ca7110fd 0x215c4d985ef1532)) (q (w 0xc07b888b003e 0x220441882c90f5a 0x102006c007000a 0x1c4408003199e) (w 0x3444988310592 0x68c0e1401f800a 0x1dc128816b022e 0xbc0a08d8b1ae2)))))) (q (q (q (q (q (w 0x8e44987c31116 0xc154800d003e 0x3600380051102 0x219c00e81b311e5) (w 0x131c1ce8a9900ee 0x162417c84b7097a 0x222c42b82230576 0xaa407b8c4d01ca)) (q (w 0xc00680071102 0xb4c011401d800a 0x1c00e88810552 0xe0028003001a) (w 0x20dc0038b13110d 0xeac5cf40058006 0x363dc874b10da 0xec400ec32902f1))) (q (q (w 0x304a00fc0950b9a 0x112011c0c70176 0x26cc0068023003e 0x43dc80e710ba) (w 0x20dc44f884b050e 0x1600280070006 0x1b406b83251121 0x56c0c280ef0f72)) (q (w 0x2bdc27d886d0182 0x44438b0d092e 0x227c003884b050e 0x2b9c04f40298006) (w 0x3fa017c3ab0d5e 0x144c1aa831f0a56 0x41c0b680d11462 0xd602382d901de)))) (q (q (q (w 0x255c06c859d03d5 0x159c153856c8073 0x60c06884f90a26 0x2e454f8107006a) (w 0x18441bb80ad0072 0x22440228ca10aaa 0x221c3dc84c700da 0x2cb416c8287113e)) (q (w 0xbc436804710ba 0x1ee4073885d165a 0x212c1438001110e 0xc0028029113e) (w 0x9ec3d14005800e 0x1f40a989950276 0x221c3dc88371752 0x277c0d980011096))) (q (q (w 0x226444f80070c02 0x112014c003000a 0x18040148a6300da 0x227c00380051132) (w 0x14402240058006 0x26cc1668023001a 0x1ee4005885d00a6 0x2c4c1648005113e)) (q (w 0x1c0018887106e 0x18046678044801b 0x227c006889914c6 0x360028003000e) (w 0x2242011c01310d9 0x8c3dc80a501ee 0x1c4438005001a 0x1d2a003c003113e))))) (q (q (q (q (w 0x340038d130026 0x3cc001c003000a 0x20fc16f887c800b 0x36001803d000f) (w 0xf424b899502e5 0xc006816712f6 0x8e50688ee801b 0x25ec01e8aa50666)) (q (w 0x14001800d076a 0x23843b881d8800b 0xf6c33d823904f2 0x1ba423180f30692) (w 0xebc006c9730672 0x20b2001c003000a 0x512002c87d15f2 0x12ac59681b50a0e))) (q (q (w 0x1d435d8c431466 0x7c073817103f2 0x70409c80c71626 0x5200fc003038e) (w 0x563578ae7132a 0x1aa413883770b3d 0x1d435d8015165a 0x5c40fc808f01ce)) (q (w 0x63c0e0801f00da 0x694143802b038e 0x4ba00ac0010006 0x4dc14382b501ce) (w 0x54001818f0056 0x63a00ac003034a 0x5d200fc003118a 0xbe425a873d072a)))) (q (q (q (w 0x5a44eb85ff052a 0x7c0c7864102e2 0xac00a80f7026e 0x7c2014c003038e) (w 0x126c24c80771532 0xa41de802f944a 0x1d4144818f0382 0x3dc09b801f0016)) (q (w 0xc00a81c70056 0x39411180108017 0x4dc00f818f0016 0xac00a81c701ee) (w 0xfcc2a7400b8006 0x7411685b3048e 0x17341d881391626 0xac0e3818f00da))) (q (q (w 0x14d402540118006 0x126c24c89e70d76 0x4dc0e684050bc2 0x52400081a50022) (w 0x71c4c681710402 0xac0058087037e 0xba008c003031e 0x4dc01980750512)) (q (w 0x7040088ccf0026 0x6fc0e3898d02e2 0x63c015800b010e 0x1dac0d2400b8006) (w 0x6fc01e8591001a 0x2c079813702ce 0x1640df400b8006 0xf407983b5075e))))))))) (q (q (q (q (q (q (w 0x4618a8378801b 0x5240c780a30349 0xc09b800b037e 0x5c425f8072802b) (w 0x6fc0c780151752 0xe9a00ac0030016 0x150c2d9833f0f16 0x38c25c84970b6a)) (q (w 0x1b41d88011173a 0x2ea40b84011897e 0x8040c78011003b 0x54001800b037e) (w 0x44667801c8023 0x5400181bf031e 0x6943b580428023 0x4dc2c4800b0022))) (q (q (w 0x12fc03f40158006 0x5f4013800e803b 0x5c45a184970626 0xa5409c80c7003a) (w 0x44001801504be 0x2e7c09c40158016 0x32401d81f9092e 0xc0058011002a)) (q (w 0xc5c1e780888007 0x130c09e88df117e 0xc064819900f2 0xe0058011002a) (w 0xb3416980491315 0x462c581768017 0x125c008876b0215 0x3e408e88d4802b)))) (q (q (q (w 0x540c9831306aa 0x259c2da800f02f6 0x75c00580930f7e 0x5600182850b8e) (w 0xedc11685b30335 0x171c3df894d05f2 0x20fc5898822803b 0x4624b80110ed6)) (q (w 0x5a400880930039 0xa142e3800b0126 0x125c62280208023 0x226415b884a803b) (w 0x18dc1368009003a 0x6b41578b4d141a 0x3cc008811503c6 0xa142e3800b0126))) (q (q (w 0x8b2004c0150006 0x1202005c9770a22 0x2c13686a50862 0x1b41d88487117e) (w 0xc2e382850012 0x26461f4009802a 0x1aac01b80c70542 0x8a005c0010d52)) (q (w 0x12e2008c08b0032 0x1cf465f86d30aea 0x17d4244848306e6 0x2c00880dd0d46) (w 0xcdc1b1400b8c3e 0x120c35140118326 0xa5400880dd001e 0x5630f8285059a))))) (q (q (q (q (w 0x663a58929106d 0xa1400a800b0209 0x2e00181d70012 0x3c427c809d0131) (w 0x5624b86af141a 0x1abc2ff82870211 0x25ec0828497002a 0x2400181d70016)) (q (w 0x7624b87b4802b 0x44c00d80f110a5 0x31424b86bb15d2 0x251c24b81d702ee) (w 0xc4407d401b92f6 0x6c1448260803f 0x6e166801f02c2 0x53c06f83510b05))) (q (q (w 0x6c007813f0906 0xb34008801d052a 0x24001800b050a 0x3a00dc0150106) (w 0xa5400f8a31028e 0x1c41aa873d097a 0x20c008801b0626 0x241428015059a)) (q (w 0x46005800303ae 0x1b52006c00d0055 0x126c00ac11100ba 0x2e7c16480c70626) (w 0x343a588370032 0x67c005801112f6 0x2e00181d70012 0x130c48d8bc9197d)))) (q (q (q (w 0x2c0cc811505b2 0x2fc430400b8006 0x2c24b80050576 0x2d3467940058012) (w 0x3630f865d1a86 0x3ac39e80dd17fd 0xbe425b84b5025a 0x240018005001a)) (q (w 0x304a008c00b02d2 0x167c43f803f0a0e 0x6d415881250156 0xa04596849b04e2) (w 0x283402a86af0d76 0x409682f9084a 0x244a3897b0016 0x91c1a78a308033))) (q (q (w 0x12dc25a873d04aa 0xb34019846505f2 0xc00880050032 0x1600581690012) (w 0x162424d84f90029 0x2e7c52282c9018e 0xac3a588371122 0x24001819f000a)) (q (w 0x25dc28883d0800b 0x187c0328bd301ba 0xa142e98487117e 0x5614681108023) (w 0x25ec3578a0d03a2 0x93c3574019892e 0xcc4b5831d121e 0x67c24b8019059a)))))) (q (q (q (q (w 0x244bd800b0006 0xa142e98487117e 0x6600180050022 0x1b54503826b0839) (w 0x121c45f80650d02 0x58a00dc2850ba6 0xd5200ec123084a 0xa541b282f914ca)) (q (w 0x126c088401f859a 0x7c506897b0d5e 0x22fc00c80a7003a 0x18ac14285d3090e) (w 0x14008801b11aa 0xc0cf80090016 0x128457480ae8033 0x5464386790542))) (q (q (w 0x224416480c706de 0x221c01587b9106e 0x235409880191132 0x444bd801b0bfe) (w 0xc0cf86bf000a 0x1a002c00b0012 0x93c15a401582de 0x31340b7801990fa)) (q (w 0x90c3514015802a 0xc401680dd01ca 0xd944b580a70322 0x9445f85f30142) (w 0xa14073800d05f2 0x4416c8115033e 0x17643418014801b 0x240058005001a)))) (q (q (q (w 0x2c3443640158006 0x440068015110e 0x2c0048003033e 0x4c093400d800a) (w 0x1e53880068023 0x71418281430541 0x271435d8287073e 0x22d441f89410cf2)) (q (w 0x443e887f10c2 0x57c4204013928e 0x15450688b90646 0x1b7429a831d019a) (w 0x1c0008947002e 0x1afc003801300be 0x29c400c400180be 0x3c22986a2800f))) (q (q (w 0x12f423a8b1511ce 0x88c003800f85f2 0xa1400080e5189a 0x44004800d00be) (w 0x2c0018005022a 0x49413886ae8003 0x27140d983050a16 0x212c143867911e6)) (q (w 0x3a003c8990f72 0x1c0728223161a 0x4443886d0e96 0x454006897b0022) (w 0xc0cf8285000a 0xc4800b0012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z951 84)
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
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1025 u5 5),Z1881,(R u50 Z2754 50)⟩,⟨⟨(R u71 Z303 71),Z4143,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u84 Z1202 84),Z2043,Z2858⟩,⟨Z563,(R u26 Z1488 26),(R u42 Z2335 42),Z3352⟩,⟨Z735,Z1693,(R Z2484 u128 128),Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4014,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1065 6),(R u6 Z1921 6),Z2782⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4165,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u42 Z2122 42),Z2908⟩,⟨Z613,Z1547,Z2369,Z3443⟩,⟨(R u1 Z798 1),Z1752,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,Z1105,(R u7 Z1965 7),Z2811⟩,⟨(R u42 (R u26 Z431 26) 42),Z1375,(R u107 Z2255 107),Z3178⟩,⟨(R u6 Z651 6),Z1573,Z2412,Z3598⟩,⟨Z916,Z1806,(R (R Z2646 u113 113) u123 123),Z3941⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4105,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z2838⟩,⟨Z506,Z1428,(R (R Z2299 u61 61) u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z697 7),(R (R u96 Z1637 96) u128 128),Z2439,Z3696⟩,⟨(R u84 Z984 84),Z1841,Z2712,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z1889,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z311 71),Z4153,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u26 Z1223 26) 57),Z2051,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z578,(R u26 Z1500 26),(R u42 Z2341 42),Z3375⟩,⟨Z752,(R u50 (R u42 Z1701 42) 50),(R u57 (R u50 Z2490 50) 57),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4023,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),(R u70 Z1935 70),Z2793⟩,⟨(R u1 Z377 1),Z1322,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z622,Z1553,(R Z2381 u106 106),Z3472⟩,⟨(R u65 Z821 65),(R u107 Z1774 107),Z2607,Z3929⟩⟩,⟨⟨⟨Z189,Z4075,Z189,Z189⟩,(R u7 Z1120 7),(R u7 Z1974 7),Z2815⟩,⟨(R u42 (R u26 Z440 26) 42),(R u26 Z1391 26),(R u107 Z2259 107),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u70 Z667 70),Z1579,Z2416,Z3610⟩,⟨(R u84 Z926 84),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2681,Z3949⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4110,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),Z2016,Z2843⟩,⟨(R u107 Z516 107),(R (R Z1453 u61 61) u157 157),Z2306,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z704 7),(R u1 Z1644 1),(R (R Z2459 u64 64) u176 176),Z3756⟩,⟨(R u84 Z993 84),Z1847,(R (R Z2724 u61 61) u181 181),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R Z1900 u69 69),(R u50 Z2765 50)⟩,⟨⟨Z315,Z4157,Z315,Z315⟩,(R u57 Z1231 57),Z2061,Z2889⟩,⟨Z590,(R u96 Z1511 96),(R u42 Z2346 42),Z3382⟩,⟨(R u96 Z771 96),(R u50 (R u42 Z1710 42) 50),(R u57 Z2499 57),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R Z2802 u114 114)⟩,⟨(R u65 Z396 65),(R (R Z1346 u59 59) u155 155),(R u107 Z2203 107),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z633,(R u96 Z1563 96),Z2386,Z3519⟩,⟨Z845,(R u107 Z1780 107),Z2626,Z3933⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4082,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u71 Z1988 71),Z2823⟩,⟨Z474,(R u96 Z1408 96),Z2269,(R u122 Z3203 122)⟩,⟨(R u70 Z676 70),(R u96 Z1616 96),(R u107 Z2421 107),Z3645⟩,⟨(R u84 Z933 84),Z1830,(R u84 Z2691 84),Z3955⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4134,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1184 u20 20) u32 32),Z2025,Z2847⟩,⟨Z532,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),Z2465,Z3817⟩,⟨(R u84 Z1000 84),Z1851,Z2736,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R u6 Z1914 6),(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4161,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u26 Z1280 26),(R u57 (R u42 Z2072 42) 57),Z2901⟩,⟨(R Z602 u5 5),(R u96 Z1523 96),Z2358,Z3388⟩,⟨(R u96 Z784 96),(R (R Z1744 u106 106) u114 114),(R u50 Z2548 50),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u70 Z1950 70),Z2807⟩,⟨Z421,(R (R Z1371 u89 89) u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 Z3093 122)⟩,⟨(R u6 Z644 6),(R u96 Z1567 96),Z2398,Z3546⟩,⟨(R (R Z896 u90 90) u114 114),(R u107 Z1789 107),(R (R Z2642 u113 113) u123 123),Z3937⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4087,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R u71 Z1997 71),Z2834⟩,⟨(R Z500 u43 43),(R u96 (R u84 Z1418 84) 96),Z2280,Z3231⟩,⟨Z686,(R u96 Z1627 96),(R u107 Z2427 107),Z3665⟩,⟨Z942,Z1834,Z2700,Z3964⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4138,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 (R u84 Z1194 84) 96),Z2035,Z2854⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1480 u89 89) u125 125),Z2329,Z3321⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),Z2476,Z3854⟩,⟨Z1004,(R Z1874 u5 5),(R Z2750 u125 125),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1027 u5 5),Z1883,Z2755⟩,⟨⟨(R u71 Z308 71),Z4144,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1204 96),Z2045,Z2859⟩,⟨Z574,Z1490,(R u42 Z2336 42),Z3353⟩,⟨Z739,(R u50 Z1696 50),(R Z2485 u128 128),Z3898⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4017,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1067 6),(R u6 Z1923 6),Z2783⟩,⟨⟨Z368,Z4166,Z368,Z368⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u42 Z2124 42),(R Z2909 u128 128)⟩,⟨Z616,Z1549,Z2371,Z3445⟩,⟨(R u1 Z804 1),(R Z1768 u43 43),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4072,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1110,(R u7 Z1967 7),Z2812⟩,⟨(R u26 Z433 26),(R u26 Z1378 26),(R u107 Z2256 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z653 6),Z1575,(R u107 Z2413 107),Z3602⟩,⟨(R Z919 u20 20),Z1812,Z2678,Z3942⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4107,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2839⟩,⟨(R u107 Z507 107),Z1439,(R (R Z2300 u61 61) u173 173),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u7 Z700 7),(R (R u96 Z1638 96) u128 128),Z2444,Z3743⟩,⟨(R u84 Z986 84),Z1842,Z2713,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1890,Z2761⟩,⟨⟨(R u71 Z312 71),Z4154,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u26 Z1225 26) 57),Z2054,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z579,(R Z1505 u32 32),(R u42 Z2342 42),Z3376⟩,⟨(R Z760 u32 32),(R u42 Z1704 42),(R u57 (R u50 Z2493 50) 57),Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4024,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),(R u70 Z1938 70),Z2794⟩,⟨(R u1 Z379 1),Z1333,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z625,(R Z1555 u32 32),Z2382,Z3501⟩,⟨(R u65 Z824 65),Z1775,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4076,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),(R u7 Z1976 7),Z2817⟩,⟨Z448,(R (R Z1400 u20 20) u32 32),Z2266,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u70 Z668 70),Z1586,Z2418,Z3611⟩,⟨(R u84 Z928 84),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u84 Z2682 84),Z3950⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4111,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),Z2019,Z2844⟩,⟨(R u107 Z519 107),(R (R Z1454 u61 61) u157 157),Z2311,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u84 Z995 84),Z1848,(R (R Z2725 u61 61) u181 181),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R Z1901 u69 69),(R u50 Z2766 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4158,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1232 57),Z2062,Z2891⟩,⟨Z596,Z1516,(R u42 Z2348 42),Z3384⟩,⟨(R u96 Z775 96),Z1720,(R u57 Z2502 57),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4029,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R Z2804 u114 114)⟩,⟨(R u65 Z399 65),(R (R Z1347 u59 59) u155 155),(R u107 Z2214 107),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨(R u6 Z638 6),(R u96 Z1564 96),Z2390,Z3521⟩,⟨(R u50 (R u26 Z854 26) 50),(R u107 Z1783 107),Z2630,Z3934⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4084,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u71 Z1991 71),Z2824⟩,⟨Z477,(R u84 Z1409 84),(R Z2275 u106 106),Z3204⟩,⟨(R u70 Z677 70),(R u96 Z1621 96),Z2422,Z3651⟩,⟨Z935,Z1831,(R u84 Z2692 84),Z3956⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4135,(R u7 Z292 7),(R u7 Z292 7)⟩,(R (R Z1189 u20 20) u32 32),Z2028,Z2849⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3318⟩,⟨(R u71 Z721 71),(R u1 Z1655 1),Z2470,Z3818⟩,⟨(R u84 Z1001 84),Z1852,Z2742,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),(R u6 Z1915 6),(R u50 Z2771 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4162,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u26 Z1283 26),(R u57 (R u42 Z2074 42) 57),Z2904⟩,⟨Z609,(R Z1532 u90 90),Z2359,Z3390⟩,⟨Z787,(R (R Z1745 u106 106) u114 114),(R u50 Z2551 50),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u70 Z1951 70),Z2808⟩,⟨(R u26 Z424 26),(R (R Z1372 u89 89) u123 123),(R (R u107 Z2221 107) u123 123),(R u122 Z3094 122)⟩,⟨(R u6 Z647 6),(R u96 Z1569 96),(R Z2404 u43 43),Z3550⟩,⟨Z898,Z1795,(R Z2643 u113 113),Z3938⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4088,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u71 Z1999 71),Z2835⟩,⟨Z501,(R u96 (R u84 Z1419 84) 96),Z2283,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),(R u96 Z1634 96),Z2432,Z3668⟩,⟨Z950,Z1835,Z2703,Z3967⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4139,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u84 Z1196 84),Z2038,Z2855⟩,⟨Z559,Z1481,(R u42 Z2330 42),Z3325⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),Z2479,Z3866⟩,⟨Z1013,(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1028 u5 5),Z1884,(R u50 Z2758 50)⟩,⟨⟨(R u71 Z309 71),Z4145,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 (R u84 Z1207 84) 96),Z2048,Z2862⟩,⟨Z576,Z1491,Z2339,Z3372⟩,⟨Z743,(R u42 Z1698 42),(R Z2486 u128 128),Z3899⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4018,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u6 Z1924 6),Z2787⟩,⟨⟨(R u1 Z370 1),Z4167,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u42 Z2126 42),(R Z2910 u128 128)⟩,⟨Z618,Z1550,(R Z2377 u106 106),Z3446⟩,⟨(R u1 Z811 1),(R Z1772 u43 43),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3927⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4073,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1116 7),(R u7 Z1968 7),Z2813⟩,⟨(R u42 Z434 42),(R u26 Z1379 26),(R u107 Z2257 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z661 70),Z1576,(R u107 Z2414 107),Z3603⟩,⟨(R Z921 u20 20),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2679,Z3943⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4108,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),Z2005,Z2840⟩,⟨(R u107 Z510 107),(R (R Z1450 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3257⟩,⟨(R u7 Z701 7),(R (R u96 Z1639 96) u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3749⟩,⟨(R u84 Z990 84),Z1845,(R (R Z2721 u61 61) u181 181),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1892,Z2762⟩,⟨⟨(R u71 Z313 71),Z4155,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u26 Z1226 26) 57),Z2059,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z580,(R u96 Z1509 96),Z2343,Z3378⟩,⟨(R Z763 u32 32),(R u50 Z1705 50),(R u57 (R u50 Z2496 50) 57),Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4026,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u70 Z1940 70),(R Z2800 u114 114)⟩,⟨(R u1 Z383 1),(R (R Z1344 u59 59) u155 155),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R Z627 u69 69),(R u96 Z1561 96),Z2384,Z3505⟩,⟨(R u65 Z830 65),(R u107 Z1777 107),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3931⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4078,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),(R u7 Z1977 7),Z2820⟩,⟨(R (R Z472 u90 90) u106 106),(R u96 (R u84 Z1406 84) 96),Z2267,(R u122 Z3201 122)⟩,⟨(R u70 Z673 70),(R u96 Z1614 96),(R u107 Z2419 107),Z3613⟩,⟨(R u84 Z929 84),Z1828,(R u84 Z2683 84),Z3951⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4112,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,Z2022,Z2845⟩,⟨Z521,Z1462,Z2317,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u71 Z714 71),(R u1 Z1649 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u84 Z998 84),Z1849,(R (R Z2726 u61 61) u181 181),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1905,Z2767⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4159,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u26 Z1274 26),Z2063,Z2895⟩,⟨Z599,Z1517,Z2353,Z3385⟩,⟨(R u96 Z777 96),(R Z1742 u114 114),(R u57 Z2503 57),Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1947 70),(R Z2805 u114 114)⟩,⟨(R u65 Z405 65),Z1365,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3052⟩,⟨(R u6 Z641 6),(R u96 Z1565 96),Z2392,Z3524⟩,⟨(R u50 (R u26 Z863 26) 50),Z1784,Z2639,Z3935⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4085,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u71 Z1993 71),Z2829⟩,⟨Z480,(R u84 Z1410 84),Z2276,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u70 Z679 70),(R u96 Z1624 96),Z2424,Z3661⟩,⟨Z937,Z1832,(R u84 Z2693 84),Z3962⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4136,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1191 96),Z2033,Z2850⟩,⟨(R (R Z551 u44 44) u140 140),(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3319⟩,⟨(R u71 Z723 71),(R u1 Z1658 1),Z2472,Z3823⟩,⟨(R u84 Z1002 84),Z1860,(R (R Z2747 u113 113) u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,Z1057,(R u6 Z1918 6),Z2777⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4163,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u26 Z1286 26),(R u57 Z2081 57),(R Z2906 u128 128)⟩,⟨Z610,Z1534,Z2363,Z3424⟩,⟨Z792,Z1746,(R u50 Z2560 50),Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4068,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),Z1952,Z2809⟩,⟨(R u42 Z425 42),(R Z1373 u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u6 Z648 6),(R u96 Z1570 96),(R u107 Z2409 107),Z3551⟩,⟨Z911,Z1799,(R (R Z2644 u113 113) u123 123),Z3939⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4089,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u71 Z2000 71),Z2836⟩,⟨Z503,(R u96 Z1420 96),Z2289,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),(R (R u96 Z1635 96) u128 128),Z2435,Z3689⟩,⟨(R u84 Z978 84),Z1837,Z2704,Z3968⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4141,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 Z1198 96),Z2039,Z2856⟩,⟨Z560,(R u26 Z1486 26),Z2332,Z3328⟩,⟨(R u71 Z730 71),(R u65 Z1679 65),(R Z2482 u128 128),Z3868⟩,⟨Z1019,(R Z1876 u5 5),(R (R Z2752 u113 113) u125 125),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z1886,(R u50 Z2759 50)⟩,⟨⟨(R u71 Z310 71),Z4146,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 (R u26 Z1220 26) 57),Z2049,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z577,(R u26 Z1499 26),(R u42 Z2340 42),Z3373⟩,⟨Z746,(R u50 Z1699 50),(R Z2487 u128 128),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4020,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),(R u6 Z1925 6),Z2788⟩,⟨(R u1 Z373 1),(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z2911 u128 128)⟩,⟨Z619,Z1552,(R Z2380 u106 106),Z3470⟩,⟨(R Z814 u145 145),Z1773,Z2594,Z3928⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4074,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1118 7),(R u7 Z1973 7),Z2814⟩,⟨(R u42 (R u26 Z437 26) 42),Z1385,(R u107 Z2258 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z664 70),Z1578,(R u107 Z2415 107),Z3606⟩,⟨(R u84 Z925 84),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u84 Z2680 84),Z3944⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4109,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),Z2011,Z2841⟩,⟨(R u107 Z513 107),(R (R Z1451 u61 61) u157 157),Z2304,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z703 7),Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u84 Z992 84),Z1846,(R (R Z2722 u61 61) u181 181),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1895,(R u50 Z2764 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4156,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),Z2060,Z2888⟩,⟨Z586,(R u96 Z1510 96),Z2345,Z3380⟩,⟨(R u96 Z768 96),(R u50 (R u42 Z1707 42) 50),(R u57 (R u50 Z2497 50) 57),Z3904⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R Z2801 u114 114)⟩,⟨(R u1 Z386 1),(R (R Z1345 u59 59) u155 155),(R u107 Z2201 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z628 u69 69),(R u96 Z1562 96),Z2385,Z3517⟩,⟨(R (R Z840 u89 89) u113 113),Z1778,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4081,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1126 7),(R u7 Z1978 7),Z2821⟩,⟨(R (R Z473 u90 90) u106 106),(R u96 Z1407 96),Z2268,(R u122 Z3202 122)⟩,⟨(R u70 Z674 70),(R u96 Z1615 96),(R u107 Z2420 107),Z3644⟩,⟨(R u84 Z931 84),Z1829,Z2690,Z3952⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4132,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,Z2023,Z2846⟩,⟨Z527,Z1468,(R (R Z2323 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z717 71),(R u1 Z1650 1),Z2462,Z3816⟩,⟨(R u84 Z999 84),Z1850,Z2729,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u6 Z1912 6),Z2768⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4160,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u26 Z1277 26),(R u57 (R u42 Z2070 42) 57),Z2897⟩,⟨(R Z601 u5 5),(R u96 Z1522 96),Z2357,Z3386⟩,⟨(R u96 Z781 96),(R (R Z1743 u106 106) u114 114),(R u57 Z2505 57),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4031,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u70 Z1949 70),Z2806⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1370 u89 89) u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u122 Z3092 122)⟩,⟨(R u6 Z642 6),(R u96 Z1566 96),Z2396,Z3545⟩,⟨(R u84 Z872 84),(R u107 Z1786 107),(R (R Z2641 u113 113) u123 123),Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4086,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1132 u151 151),(R u71 Z1994 71),Z2833⟩,⟨(R Z496 u43 43),Z1411,Z2278,Z3211⟩,⟨Z682,(R u96 Z1625 96),(R u107 Z2425 107),Z3663⟩,⟨Z939,Z1833,(R Z2694 u114 114),Z3963⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4137,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1193,Z2034,Z2853⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3320⟩,⟨(R u71 Z726 71),(R Z1661 u161 161),Z2474,Z3824⟩,⟨(R u84 Z1003 84),Z1869,(R (R Z2748 u113 113) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4013,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u6 Z1920 6),Z2781⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4164,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u57 Z2083 57),(R Z2907 u128 128)⟩,⟨Z612,Z1546,Z2365,Z3425⟩,⟨(R u1 Z795 1),Z1749,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4069,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),Z1958,Z2810⟩,⟨(R u42 Z428 42),(R (R Z1374 u89 89) u123 123),(R u107 Z2254 107),Z3158⟩,⟨(R u6 Z650 6),Z1571,Z2410,Z3585⟩,⟨Z913,Z1800,(R Z2645 u123 123),Z3940⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4104,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),(R u71 Z2002 71),Z2837⟩,⟨(R u107 Z504 107),(R u84 Z1421 84),(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R (R u96 Z1636 96) u128 128),Z2437,Z3690⟩,⟨(R u84 Z979 84),Z1839,Z2707,Z3969⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4142,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 (R u84 Z1200 84) 96),Z2042,Z2857⟩,⟨Z562,(R u26 Z1487 26),(R u42 Z2334 42),Z3351⟩,⟨(R u71 Z732 71),(R (R Z1687 u105 105) u113 113),Z2483,Z3896⟩,⟨Z1022,Z1880,Z2753,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
