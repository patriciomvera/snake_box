import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2462923 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 17047175226) (lf 548899) (lf 548899)) (lf 7449485359) (lf 14295916691) (lf 3219847)) (node (lf 927837191354318982) (lf 855785096552530086) (lf 68725718605853) (lf 3391811)) (node (lf 50031738707987) (lf 1144019321196232862) (lf 61029808136231) (lf 3416479)) (node (lf 1368103) (lf 128107132035269) (lf 140203773452463) (lf 12215001142))) (node (node (node (lf 565253) (lf 119861129461846) (lf 565253) (lf 565253)) (lf 8781505959783715651750) (lf 121510330671253) (lf 3293453)) (node (lf 10403094675) (lf 1531963) (lf 16980353181) (lf 3424597)) (node (lf 6241624093) (lf 15235326147) (lf 128108608430249) (lf 12483338298)) (node (lf 127005875298467) (lf 981897982156300482) (lf 9445818464106941382832) (lf 16643981329))) (node (node (node (lf 79790579942186610048679940) (lf 138553901154406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959840787) (lf 14564384981) (lf 3522845)) (node (lf 7822122132367603810436) (lf 4094124061) (lf 17114554527) (lf 3391845)) (node (lf 12819095707) (lf 117111747289283) (lf 925803) (lf 16644087928)) (node (lf 97318121824393) (lf 1695823) (lf 141303956185273) (lf 136349643374616))) (node (node (lf 1679517) (lf 12416491669) (lf 16711884953) (lf 3408183)) (node (lf 7896026205551422750854) (lf 4228341791) (lf 876643) (lf 3359091)) (node (lf 6644097059) (lf 127007083520195) (lf 13503516619794991923246) (lf 14630838362)) (node (lf 837765199746654370) (lf 14027432137) (lf 17249067199) (lf 119858981978166)))) (node (node (node (node (lf 1597573) (lf 128656283091016) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 14698569923) (lf 3416479)) (node (lf 663569) (lf 855784546461073558) (lf 14832853205) (lf 3375433)) (node (lf 120409073901723) (lf 175926021685296) (lf 1612349146650951718) (lf 1105925)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 1974385) (lf 14227767313))) (node (node (node (lf 1613957) (lf 136353804124246) (lf 1613957) (lf 1613957)) (lf 3288703017) (lf 972894631594852500) (lf 3244303)) (node (lf 14161240211) (lf 105016045559979) (lf 1794255) (lf 3408215)) (node (lf 14832345243) (lf 15235375299) (lf 136904835670185) (lf 14228168788)) (node (lf 8486322021408760414342) (lf 630859) (lf 203416228479026) (lf 2080785))) (node (node (node (lf 6198790635083801870468) (lf 138554169589866) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466531) (lf 14564384969) (lf 3178789)) (node (lf 47830836387863) (lf 11658900734477227884572) (lf 1810649) (lf 3457383)) (node (lf 1564831) (lf 954875284410613892) (lf 1024113) (lf 2080901)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 140754200363192) (lf 102265856147496))) (node (node (lf 385041) (lf 101167016476820) (lf 1558296054712647754) (lf 3522871)) (node (lf 18143619768329) (lf 34638576148511) (lf 6913024067) (lf 3539315)) (node (lf 11476983971) (lf 127008023044291) (lf 132507192090799) (lf 15704580202)) (node (lf 401453) (lf 5839167571) (lf 141304359002353) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 17047289928) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 46734814781461) (lf 3547567)) (node (lf 1712273) (lf 101717107875993) (lf 121510733455565) (lf 3539273)) (node (lf 981886983952629915) (lf 1597507) (lf 1044962122311188646) (lf 1089553)) (node (lf 96218610196643) (lf 50033081278531) (lf 1657386792661942320) (lf 14630469649))) (node (node (node (lf 319495) (lf 128657491050586) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 47834326425623) (lf 3178773)) (node (lf 46731190542357) (lf 105015911276699) (lf 2089175) (lf 3359067)) (node (lf 1302559) (lf 46734412128323) (lf 1117020816129196200) (lf 14630821978)) (node (lf 22542605918217) (lf 630853) (lf 15168323762) (lf 102264782405656))) (node (node (node (lf 368657) (lf 17047617648) (lf 368657) (lf 368657)) (lf 12282388627) (lf 14564368585) (lf 3424553)) (node (lf 100615582834835) (lf 139100906021037) (lf 1777873) (lf 3211631)) (node (lf 10625473221738958618640) (lf 56629748359235) (lf 1024077) (lf 12214255623)) (node (lf 129204361732267) (lf 1695947) (lf 2072701) (lf 128654135607336))) (node (node (lf 1302673) (lf 30239992635415) (lf 14832853195) (lf 3277117)) (node (lf 1261025489527685128) (lf 140200551866551) (lf 15504007331) (lf 3424633)) (node (lf 1351717) (lf 8486466157489704943750) (lf 140203907735759) (lf 16912539772)) (node (lf 11611234469) (lf 6107619411) (lf 17249067249) (lf 116560715481146)))) (node (node (node (node (lf 1089541) (lf 128657088397396) (lf 1089541) (lf 1089541)) (lf 16040452267) (lf 12544200348022960848916) (lf 3178765)) (node (lf 3422724115) (lf 16711622825) (lf 14832804045) (lf 3211601)) (node (lf 4093911069) (lf 97322144410151951708749891) (lf 132506789404873) (lf 11274616837)) (node (lf 127005338443943) (lf 129206375243971) (lf 1153054011731804368) (lf 15704342545))) (node (node (node (lf 1368199) (lf 17047437402) (lf 1368199) (lf 1368199)) (lf 3959873587) (lf 188022327394326) (lf 3490073)) (node (lf 14295408787) (lf 846779546229620890) (lf 14698602703) (lf 3342685)) (node (lf 10551816850933027127318) (lf 5704884293) (lf 130857656139946) (lf 15704563818)) (node (lf 1333088032240467976) (lf 14832738507) (lf 3080313) (lf 119856968712216))) (node (node (lf 1286277) (lf 12416606357) (lf 119311307448473) (lf 3309867)) (node (lf 118209782210711) (lf 1135011022429847708) (lf 17248788641) (lf 3342703)) (node (lf 2617548835) (lf 56630151012419) (lf 62129856897103) (lf 14228185172)) (node (lf 102816082649251) (lf 1958095) (lf 17181941948) (lf 102266795671606))) (node (node (lf 1695879) (lf 1396146124410372118) (lf 51133398294605) (lf 3408193)) (node (lf 7969822190145161560200) (lf 140200551833759) (lf 811077) (lf 3539321)) (node (lf 11342749859) (lf 1477220814650114056) (lf 131407411994799) (lf 10201735192)) (node (lf 12684992677) (lf 6107586579) (lf 17249018097) (lf 128655343566906))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117661166649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243499) (lf 14698602707) (lf 3227907)) (node (lf 139273) (lf 855785096552530070) (lf 68725718556701) (lf 3490115)) (node (lf 10404224882845128286226) (lf 1144019320927797406) (lf 1612349146651181126) (lf 3441021)) (node (lf 30239321546787) (lf 128107668906181) (lf 8855513644349823500462) (lf 12482723857))) (node (node (node (lf 1122437) (lf 126458199326806) (lf 1122437) (lf 1122437)) (lf 1450033) (lf 990910679573217476) (lf 3326221)) (node (lf 10403111059) (lf 11584834534455804051498) (lf 139103053717709) (lf 3473749)) (node (lf 85837127663781805736280084) (lf 13624729795) (lf 136905372803273) (lf 13422362629)) (node (lf 127005875364007) (lf 1053955576194228418) (lf 811091) (lf 16644186232))) (node (node (node (lf 79791760533807327459983364) (lf 17047535718) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11289668611578869858322) (lf 119311441764553) (lf 3522847)) (node (lf 1237015) (lf 8389107771) (lf 17114521807) (lf 3457381)) (node (lf 1302683) (lf 117111747322053) (lf 8389533803) (lf 16912449541)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 141303956054201) (lf 138548666662936))) (node (node (lf 1679533) (lf 12684927125) (lf 1794139) (lf 3424567)) (node (lf 1253401) (lf 4228309039) (lf 811075) (lf 3391859)) (node (lf 11208532131) (lf 118211393167559) (lf 132507192090855) (lf 15435874311)) (node (lf 1053937981860438178) (lf 16174948557) (lf 17114718399) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 131954818023496) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 14698569875) (lf 3449251)) (node (lf 1187977) (lf 12416639145) (lf 14832853197) (lf 3408201)) (node (lf 120409073868947) (lf 175926021685280) (lf 128108608643239) (lf 1089543)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 7584211025) (lf 14228267092))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 7583703085) (lf 990909030104334484) (lf 3293455)) (node (lf 7748434236364146507923) (lf 105016045559963) (lf 2089179) (lf 3473751)) (node (lf 12684894365) (lf 8338874188302428700867) (lf 1117024664621465800) (lf 14362001413)) (node (lf 8486322024707362447494) (lf 5436448837) (lf 1859795) (lf 2080913))) (node (node (node (lf 7379382255801213173892) (lf 17047568490) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1466515) (lf 16711885015) (lf 3227941)) (node (lf 47832447000599) (lf 12685107373) (lf 1810641) (lf 3506535)) (node (lf 1318945) (lf 954875284611965060) (lf 925773) (lf 1105937)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 140754200232120) (lf 116559507521576))) (node (node (lf 647185) (lf 103366039732372) (lf 1558296054712647706) (lf 3391803)) (node (lf 18143619751945) (lf 11732412989545260630046) (lf 6913024035) (lf 3252619)) (node (lf 12013854883) (lf 127008023109831) (lf 140203907735783) (lf 16107233392)) (node (lf 368677) (lf 6107603027) (lf 17249067261) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 1531274456545771588) (lf 3383707)) (node (lf 1204243) (lf 136901614297257) (lf 139103053766869) (lf 3244363)) (node (lf 1286173) (lf 4765294659) (lf 1071984270166769830) (lf 1187973)) (node (lf 100616656707747) (lf 12175328513094859710530) (lf 141303419363561) (lf 14630920282))) (node (node (node (lf 581639) (lf 131956025983066) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 188022327492678) (lf 3227925)) (node (lf 10182728842672787832836) (lf 105015911211163) (lf 1761439) (lf 3391835)) (node (lf 2214846487) (lf 5704818755) (lf 1117024664621220008) (lf 15435874309)) (node (lf 26940786663433) (lf 761933) (lf 2039929) (lf 109961363914776))) (node (node (node (lf 630801) (lf 138555109113976) (lf 630801) (lf 630801)) (lf 12550824099) (lf 16711885013) (lf 3457321)) (node (lf 100615985504407) (lf 139100906021021) (lf 2105561) (lf 3244399)) (node (lf 10805829785) (lf 47834058006599) (lf 1024045) (lf 12214919222)) (node (lf 102815948431523) (lf 16040714443) (lf 8389369917) (lf 131952670539816))) (node (node (lf 1695889) (lf 34638307581975) (lf 14698569883) (lf 3309887)) (node (lf 1261025489527668744) (lf 140200551866543) (lf 15772442819) (lf 3449251)) (node (lf 2751766563) (lf 1646665) (lf 140203907735727) (lf 2080775)) (node (lf 12684992683) (lf 5839151171) (lf 141304224751857) (lf 117660227125306)))) (node (node (node (node (lf 73733) (lf 131955623329876) (lf 73733) (lf 73733)) (lf 12819226791) (lf 1531274456545656852) (lf 3195149)) (node (lf 3422740499) (lf 16711622809) (lf 16980353237) (lf 3342673)) (node (lf 6241394717) (lf 13356277955) (lf 132506789404841) (lf 11275378728)) (node (lf 127005875314855) (lf 129207314784459) (lf 1153054011731804336) (lf 15704662122))) (node (node (node (lf 1630343) (lf 128658296356966) (lf 1630343) (lf 1630343)) (lf 3691405347) (lf 118211661586583) (lf 3522841)) (node (lf 10537345173) (lf 855786745484361882) (lf 17114554583) (lf 3318163)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 130857655943338) (lf 16107044869)) (node (lf 1333091880732508168) (lf 14027432133) (lf 3080313) (lf 126454038577176))) (node (node (lf 1417349) (lf 12685041813) (lf 136903762026649) (lf 3211569)) (node (lf 6715326495144419672198) (lf 1564735) (lf 1153042465383121056) (lf 3441009)) (node (lf 2885984291) (lf 56630687883331) (lf 62129856897071) (lf 14362001415)) (node (lf 129204361715875) (lf 1712209) (lf 140754468700348) (lf 109963377180726))) (node (node (lf 1433759) (lf 1396149973036613654) (lf 68725718605909) (lf 3440961)) (node (lf 1269787) (lf 860289795624386718) (lf 565285) (lf 3187075)) (node (lf 11611185315) (lf 1477224663142154248) (lf 140203773485263) (lf 11274616849)) (node (lf 846773498580123812) (lf 14430150867) (lf 3162371) (lf 131953878499386))))) (node (node (node (node (node (lf 1204357) (lf 119860189937736) (lf 1204357) (lf 1204357)) (lf 7449468971) (lf 14430134467) (lf 3260675)) (node (lf 270353) (lf 828762948696850582) (lf 12839352759550854397980) (lf 3227973)) (node (lf 120409073885339) (lf 4228259873) (lf 1612349146651181094) (lf 3539325)) (node (lf 56627600613411) (lf 128106595131529) (lf 9372026984762365821102) (lf 13422362641))) (node (node (node (lf 1220741) (lf 128657222615126) (lf 1220741) (lf 1220741)) (lf 3288719401) (lf 8117540287063797563540) (lf 3162383)) (node (lf 14161207443) (lf 11584834534455804051482) (lf 139103053717661) (lf 3490133)) (node (lf 10537361557) (lf 14161600707) (lf 136905372803241) (lf 13422862408)) (node (lf 6715398561535624495238) (lf 1053962173398212802) (lf 811059) (lf 16912449553))) (node (node (node (lf 79791760605864921497911300) (lf 131957099724906) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499315) (lf 136903762043093) (lf 3178785)) (node (lf 47830433718291) (lf 8389107757) (lf 17114521759) (lf 3359079)) (node (lf 12819095703) (lf 918844288368394372) (lf 1024107) (lf 16912523388)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 136904835801273) (lf 17046896664))) (node (node (lf 918828892453732484) (lf 103366442500260) (lf 51133398278171) (lf 3473719)) (node (lf 18143619768341) (lf 4228309023) (lf 811043) (lf 3424627)) (node (lf 11476967587) (lf 127007486189767) (lf 140203907735787) (lf 15436144742)) (node (lf 3288703019) (lf 16174948553) (lf 140754603065534) (lf 128655075131446)))) (node (node (node (node (lf 1335431) (lf 136352864600136) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 8043744303020015894674) (lf 3482023)) (node (lf 1319057) (lf 12416639129) (lf 16980353243) (lf 3457353)) (node (lf 837756402579759250) (lf 175926021586976) (lf 1071984270166999238) (lf 1106053)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 7584210993) (lf 14362001425))) (node (node (node (lf 73735) (lf 17047404630) (lf 73735) (lf 73735)) (lf 7583703081) (lf 990910679573102740) (lf 3326223)) (node (lf 1220629) (lf 103916399648939) (lf 1794207) (lf 3490135)) (node (lf 12684861589) (lf 1613893) (lf 1117024664621465768) (lf 14362386518)) (node (lf 1384489) (lf 6241787981) (lf 1859763) (lf 92369177608216))) (node (node (node (lf 7379454313395251101828) (lf 136355548954736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550856883) (lf 136903762043081) (lf 3227943)) (node (lf 47832446984211) (lf 12685107357) (lf 2105565) (lf 3539303)) (node (lf 2214846489) (lf 1630279) (lf 925741) (lf 10201653272)) (node (lf 1400875) (lf 1712335) (lf 136904768684216) (lf 117659019165736))) (node (node (lf 647199) (lf 103366442385556) (lf 12765561280206010400794) (lf 3440955)) (node (lf 1261025489527685140) (lf 105015911309487) (lf 15772475619) (lf 3375481)) (node (lf 15235080355) (lf 7896134315035445444742) (lf 132507192058063) (lf 16643981319)) (node (lf 499757) (lf 5704933443) (lf 141304358969585) (lf 17047142454)))) (node (node (node (node (lf 1597603) (lf 119860995244116) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 1531274456545771540) (lf 3178761)) (node (lf 1543675923) (lf 136901614297241) (lf 121510733455517) (lf 3342667)) (node (lf 1946378261) (lf 5033730115) (lf 1071983720075411622) (lf 10200743941)) (node (lf 127004935774371) (lf 129206509478091) (lf 132507192074449) (lf 15435874321))) (node (node (node (lf 1122439) (lf 136354072559706) (lf 1122439) (lf 1122439)) (lf 797232803100295312) (lf 188022327492630) (lf 3277077)) (node (lf 10268876947) (lf 855787295844221098) (lf 2089167) (lf 3490139)) (node (lf 2080595991) (lf 5167980613) (lf 1925227) (lf 15436128358)) (node (lf 26940786647049) (lf 14027432139) (lf 3080313) (lf 116558433779736))) (node (node (node (lf 368669) (lf 17047683192) (lf 368669) (lf 368669)) (lf 12550824083) (lf 14564368537) (lf 3506473)) (node (lf 118209782161559) (lf 16980091053) (lf 2105553) (lf 3285391)) (node (lf 10805813401) (lf 56630151028807) (lf 1957999) (lf 12483354682)) (node (lf 129204227498147) (lf 1695943) (lf 208915598639164) (lf 138549740404776))) (node (node (lf 1302663) (lf 1396149973036711974) (lf 990912328639266970) (lf 3350935)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 15772442787) (lf 3473785)) (node (lf 3020234789) (lf 40136939708425) (lf 140203773485287) (lf 2080903)) (node (lf 11879686309) (lf 5839151123) (lf 17249050873) (lf 119859250413626)))) (node (node (node (node (lf 172037) (lf 138552693194836) (lf 172037) (lf 172037)) (lf 16040452263) (lf 121510330785941) (lf 3244301)) (node (lf 82814444134824463330082835) (lf 136901614182553) (lf 14832803997) (lf 3375445)) (node (lf 4093878293) (lf 13624713411) (lf 136904835915977) (lf 12214255621)) (node (lf 100617059360931) (lf 129207314800843) (lf 1085498367650955440) (lf 16107044881))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 14430036119) (lf 3244315)) (node (lf 14295441557) (lf 1548349) (lf 14698602655) (lf 3514795)) (node (lf 1319071) (lf 112713432342723) (lf 129207784521898) (lf 16107217008)) (node (lf 1333091880732491784) (lf 14832738501) (lf 3080313) (lf 128653061865496))) (node (node (lf 1679493) (lf 12685090981) (lf 16711885001) (lf 3277107)) (node (lf 7895918115861830975622) (lf 4228341815) (lf 1859683) (lf 3457393)) (node (lf 3422855203) (lf 56630687948871) (lf 61030076833839) (lf 14362402902)) (node (lf 129205167055019) (lf 12396576851988690042896) (lf 16980345020) (lf 116560447045686))) (node (node (lf 1695903) (lf 105015642742935) (lf 51133398294557) (lf 3522881)) (node (lf 50031738724379) (lf 1144019321196298414) (lf 195719646969892) (lf 3219847)) (node (lf 11611218085) (lf 1477224663142137864) (lf 140203773485231) (lf 11275477032)) (node (lf 3288719399) (lf 14698586323) (lf 3187075) (lf 136351925076026))))) (node (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 14430134419) (lf 3350935)) (node (lf 401425) (lf 855785096552431766) (lf 12839492372788972978204) (lf 3227975)) (node (lf 102815008776339) (lf 1441185969645944864) (lf 1612345298024710182) (lf 3383707)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 9372026984762097385646) (lf 13422960712))) (node (node (node (lf 1351813) (lf 131955757547606) (lf 1351813) (lf 1351813)) (lf 7583703087) (lf 990910679573217428) (lf 3211535)) (node (lf 12013756563) (lf 11584825526706189451290) (lf 1794263) (lf 3359063)) (node (lf 12684861595) (lf 14161633475) (lf 132506789159081) (lf 14227767301)) (node (lf 8486285992611741450374) (lf 1679437) (lf 679987) (lf 16912621692))) (node (node (node (lf 110512261243017) (lf 136355146301546) (lf 110512261243017) (lf 110512261243017)) (lf 1532083) (lf 119311441764505) (lf 3211553)) (node (lf 30238650343447) (lf 8389107741) (lf 1144034166482518174) (lf 3408231)) (node (lf 1302679) (lf 954873085387358340) (lf 876589) (lf 2080773)) (node (lf 8560118005452542083208) (lf 5302214727) (lf 140754200363224) (lf 100066832859176))) (node (node (lf 253969) (lf 103366442500244) (lf 51133398212635) (lf 3506487)) (node (lf 13745439023113) (lf 34638576148527) (lf 7181492323) (lf 3506547)) (node (lf 15235063971) (lf 127008023060679) (lf 132507192090831) (lf 15704342535)) (node (lf 3020251173) (lf 1728595) (lf 141304359002361) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 138551887888456) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 1744981) (lf 3514795)) (node (lf 1450129) (lf 16711622839) (lf 14832853149) (lf 3490121)) (node (lf 981871590655615122) (lf 175925887369248) (lf 1071984270166999206) (lf 1187845)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 7583965233) (lf 14362484822))) (node (node (node (lf 188423) (lf 126458467762266) (lf 188423) (lf 188423)) (lf 91882494582086001678942224) (lf 1761367) (lf 3358995)) (node (lf 46730922074131) (lf 103916399648923) (lf 1761487) (lf 3539287)) (node (lf 14832607389) (lf 4899512387) (lf 1080992019110232232) (lf 14630469637)) (node (lf 26940786663461) (lf 663629) (lf 1728691) (lf 100065759117336))) (node (node (node (lf 237585) (lf 138554572243056) (lf 237585) (lf 237585)) (lf 12282388643) (lf 136903762043033) (lf 3408169)) (node (lf 47832447049751) (lf 16980091067) (lf 1810593) (lf 3162479)) (node (lf 2214830105) (lf 47833655337027) (lf 8389533741) (lf 11275395112)) (node (lf 10994736874783114616866) (lf 13893198023) (lf 1153058409375531192) (lf 119858042454056))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 1558295504352788506) (lf 3522875)) (node (lf 1261021641035644936) (lf 105015911309471) (lf 15504007363) (lf 3408249)) (node (lf 8338730055520019054755) (lf 8486466157489772093574) (lf 132507192058031) (lf 16644104312)) (node (lf 11879686315) (lf 5704933395) (lf 17249067257) (lf 109963645616186)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226795) (lf 1531270608053633044) (lf 3227913)) (node (lf 1812111379) (lf 12416524441) (lf 139103053766861) (lf 3178833)) (node (lf 2214830101) (lf 6644342851) (lf 136905372803303) (lf 10201636888)) (node (lf 100617059377319) (lf 120410282221763) (lf 141303419117745) (lf 15436226662))) (node (node (node (lf 1237127) (lf 138553095848026) (lf 1237127) (lf 1237127)) (lf 1466419) (lf 1540278906820018198) (lf 3408153)) (node (lf 117108257235091) (lf 855787295844221082) (lf 2089119) (lf 3277149)) (node (lf 4228112407) (lf 5704851525) (lf 130857656139978) (lf 15704342533)) (node (lf 1333091880732508196) (lf 13758980293) (lf 3080313) (lf 117657945423896))) (node (node (node (lf 9887797121271134814212) (lf 17047715964) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685090995) (lf 136903762026697) (lf 3162411)) (node (lf 118209782145171) (lf 16980091037) (lf 2105505) (lf 3309935)) (node (lf 725166411895472272) (lf 56630687899719) (lf 62129856929895) (lf 13422878792)) (node (lf 129205167038635) (lf 16040714439) (lf 17181941980) (lf 17047027752))) (node (node (lf 1433735) (lf 1396149973036711958) (lf 1810525) (lf 3375425)) (node (lf 7969822186296669536392) (lf 140200551833775) (lf 1053968771877191842) (lf 3506553)) (node (lf 10773096719422698307588) (lf 1477224663142154308) (lf 131407411994831) (lf 10200743953)) (node (lf 12685025453) (lf 6107586627) (lf 17249050865) (lf 126456320278586)))) (node (node (node (node (lf 303109) (lf 17047388244) (lf 303109) (lf 303109)) (lf 16040583343) (lf 119311307415701) (lf 3260685)) (node (lf 10134659219) (lf 1116994424628641944) (lf 16980353229) (lf 3391829)) (node (lf 6241361941) (lf 14161584323) (lf 136904835915945) (lf 12214902838)) (node (lf 127005338427555) (lf 129207314768067) (lf 1153054011731607728) (lf 16107315312))) (node (node (node (lf 40134926082057) (lf 136354877866086) (lf 40134926082057) (lf 40134926082057)) (lf 3959840803) (lf 972895731106496662) (lf 3277083)) (node (lf 14295474325) (lf 4094124077) (lf 17114554575) (lf 3375461)) (node (lf 10671579287) (lf 117111478853827) (lf 1071985919098699946) (lf 16643981317)) (node (lf 128104447402149) (lf 990906280989769924) (lf 3080313) (lf 131951596797976))) (node (node (lf 1417373) (lf 12685090965) (lf 14564270233) (lf 3359031)) (node (lf 7896026205551489900678) (lf 4228341807) (lf 843875) (lf 3482023)) (node (lf 3422871587) (lf 98530627489893313900199942) (lf 13503521126143666798638) (lf 14630469639)) (node (lf 129205167022243) (lf 12396716465226540220432) (lf 17249067247) (lf 117659958689846))) (node (node (lf 1695919) (lf 7010591510958326464662) (lf 68725718605901) (lf 3547567)) (node (lf 50031738740763) (lf 1144019321196298398) (lf 1892455) (lf 3391869)) (node (lf 774711505958748292) (lf 128106595147973) (lf 140203773452495) (lf 12214255633)) (node (lf 4228259887) (lf 14295916739) (lf 3195139) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2166190831d0a6d 0x16dc37087070dd9 0x189c037485b8b52 0x17fc37e862690bb) (w 0x63442fc00300de 0x1bb42da48618316 0x1a9c432c61310c7 0x21a6383865e90cf)) (q (w 0x16ec13a886b8dda 0x17ec37d861890db 0xa437c00300ae 0x155c28245fb8bf6) (w 0x15c300861a90e3 0x1a7230dc6270c03 0x1a7c20a46278c26 0x13b42d848738c12))) (q (q (w 0x189e31386a690eb 0x1b0a43bc0cb04ed 0x1b7c36448798c1a 0x1bba43ec66510f7) (w 0x13f243fc6c10e02 0x87c0404881865a 0x22160ef853e9107 0x175a441c3d71105)) (q (w 0x2e421343b98772 0x222623085ca910f 0xcdc27e488b8bde 0x223e38386c4911b) (w 0x113428885ab087d 0x171a226c3670a3a 0xa12448c5170bf2 0x10ca449c245051e)))) (q (q (q (w 0x225e1f8889586ba 0x16fa343c6eb0d0d 0x226e30688998dea 0x183c347489d8d1a) (w 0x226e44d86528d1f 0x227e28c856b0a25 0x1bd2326c6eb0c99 0x13f2450c68d0dbe)) (q (w 0xd5428148a389be 0x13f443f85ba914b 0x173614c85cc90ff 0x1a92453c7010d3d) (w 0xa2c14246a58c1e 0x1bbc2dc48a9848a 0x1a7c456c6091157 0x914145827e915f))) (q (q (w 0x22c62aa850e84ff 0x6e2459c8650cbd 0x1c6400f801b1136 0x22de30486c6916b) (w 0x1bbc45cc7010dfd 0x22f62df85d51177 0x108a45fc56b0bc9 0xa2c45a43418682)) (q (w 0x194e3068652916b 0xa0a460c2c30ba9 0x1cca461c245051e 0xde438c83570336) (w 0x1824327868b0372 0x1c8c1f484170d3e 0x172c229845d0e4e 0x7400d8893051e))))) (q (q (q (q (w 0xada327c021003e 0x91c15b4719859e 0x173629485cc8e47 0x231630586f10b6d) (w 0x1bcc33d48c78cf6 0x182c37848c98de2 0x197c38386768c17 0x19de1a184228cbf)) (q (w 0x18e2378c5230b8d 0x232e37b86398d7a 0x172a360c7010d81 0x145c2e348cd851e) (w 0x23462f78746919f 0x22a2469c21b0101 0x60432748d58336 0x66c287464f9126))) (q (q (w 0x236626f850691af 0x137c28148db86ae 0x8400f88a291bb 0x1946379865091bf) (w 0x218c30986c511b1 0x238e08582ba91c3 0x239639584b10e8d 0x193a46fc8df0e65)) (q (w 0x32c38e80c311a2 0x181c316464f91ca 0x60445a460780de 0x18b612282890506) (w 0x139c45ac3570a05 0xbdc25a808091a3 0x18b4387870905f2 0x193c39f80c30e8e)))) (q (q (q (w 0x18b647280cb0e3a 0x1a9a327c29b1111 0x604142470f8e0e 0x183436184fc9113) (w 0xa6c2e446c38d46 0x239e14d85ca91cb 0x1a32474c5450e6d 0x22bc20b468d8dbe)) (q (w 0x23b60c9828491d7 0x1432477c5190a1d 0x15bc2d0436586ca 0x23ce1de834891e3) (w 0x23d62b7819f0a1d 0x23de18e83b70691 0x105237fc8ad0dfd 0x10ca456c6f70d4a))) (q (q (w 0x17f42fd48f986ae 0x17f630c80568bf7 0x10da30cc8650d89 0x186c03746c58196) (w 0x17fe37e85fe8c37 0x141a37ec2390b51 0x17dc2eb48658312 0x32c16e827691f7)) (q (w 0x23fe1f985fa91fb 0x2406197834f06f1 0x240e147824504c9 0x19f2482c23904ed) (w 0x13dc2d846118c22 0x241e2f485d68cfb 0x1452484c5f70b3d 0xfa442d490b8342)))))) (q (q (q (q (q (w 0x243e1f48414921b 0x104a488c2990b91 0x245619b891387d2 0x10d248bc3370825) (w 0x32c21a491990ce 0x2476457890e9237 0x1e1a48fc70f0dd9 0xfa448c4921866e)) (q (w 0x183c35684349233 0xcb41a683868c1f 0x137c0c484130a0e 0x244045851d0f2e) (w 0x1e5c48b87868f2f 0x183434e86c90b8e 0x10d435386ab0c26 0x1e043bc877d0196))) (q (q (w 0xfa4466829b0532 0x1e3c3c58477099a 0x2482306c4cd0b96 0x104c1a6832d070e) (w 0x1824353869f0866 0x16e437686ef0c26 0x22c264860d0f46 0x1e3c1f484770122)) (q (w 0x189c209460d8f16 0xfa41ab83370866 0x1aa438086e28c4f 0x13da3bec6fd0d4f) (w 0x16a227bc0110026 0x199a309c6130dc2 0x1412370c6ad0d7a 0x14da3c3c4df0316)))) (q (q (q (w 0x22b42dd478b89da 0x198e37986628f1f 0x16a428288b70dc5 0x62428247978312) (w 0x104c447869c8f47 0x182434f8916915b 0x1a7e22788e68c13 0x183445bc4b10f55)) (q (w 0x248605e829e8c1b 0x2212491c29f04d1 0x126c306488589ea 0x249e05e80f8924b) (w 0x2192494c5490f3d 0x1224263492b89be 0x22dc306807300e2 0x244047859e80e3))) (q (q (w 0x15942a2879a80e7 0x24943d3807380e6 0x1e9c49484cd00e2 0xfc448d4071924a) (w 0x1b7c36485028123 0xd5c263c4330d56 0x1b261ab84368c1b 0x1422314c62900dd)) (q (w 0x1824377479b84e6 0x5420646098b6a 0xd5c46e48b78022 0x22be4578412924b) (w 0x1b72494c3eb0c11 0x21ec35546dd8dbe 0x24b619b83768dbf 0x19a2497c0a70219))))) (q (q (q (q (w 0x22cc13d46698cfe 0x24c612685b09167 0xa22350c6f30d41 0x1b0c209493385e2) (w 0x1b3e37d86ce8d87 0x24d62d486a70865 0x18921d1c31d0745 0x1a9c48d46258df6)) (q (w 0x138441d46a78dfa 0x111421346fd89be 0x112c2e3493787f6 0x245e1f589169273) (w 0x24ee01280290851 0x24f611885730b41 0x24fe2b982f30bc9 0x16a2469c03911a5))) (q (q (w 0x149448846e38dc6 0x250e16e82749283 0xb0c3fc49458472 0x99409680c0928f) (w 0x17b42e3494984d2 0x127c25080649297 0x129425180648943 0x16d448f8438894b)) (q (w 0x1ec17e494d86ae 0x66c14042fd85fe 0x253e26f850485ff 0x20524a8c5a3086d) (w 0x152440d481587e2 0x25464a8850292a7 0xad24aac2470569 0x7c415a495783be)))) (q (q (q (w 0x256e0f182b492b3 0x1a124aec1dd0569 0x17fc00146858dd6 0x231646286da8bff) (w 0x18824afc3f10865 0x1452310c0570d76 0x82413a496189da 0xd5c4a849638416)) (q (w 0x25961ca853692a3 0x204a312c62500dd 0x11c07c496787e2 0x25ae023838a92d3) (w 0xe7427685770a6d 0x25be1b5851492db 0xe8a47bc02911ed 0x9c0bf43a3876e))) (q (q (w 0xd2e014834a82ff 0xd221a2c0290689 0xe40d343498052 0x6a601c81a8834f) (w 0x692070c03701c1 0xe40d541a58072 0x37e01b80de8357 0x36a06ec03701b9)) (q (w 0xec44140db806e 0x12e01a804a9107 0x55a024c0350091 0x23c11a408d811a) (w 0x30601280c0811f 0xd1a026c0350099 0xec1b741578052 0xd1e01d836c846b))))))) (q (q (q (q (q (q (w 0x23ca1b6c03b06e1 0x74059436f8052 0x11600d80448167 0x1021b8c08907bd) (w 0x6c02140418036 0xf7604483dc8087 0xd7a19dc0210675 0xc40c7435f8066)) (q (w 0x5de00f8176831f 0x8ba0a8c08502a1 0x13c447a422f810e 0x1c66123871887bf) (w 0x2182468c55711a1 0x180c00148618062 0xe30280028c07 0x15a302c61f00ad))) (q (q (w 0x188c02b461d8c3a 0x1be315806e80af 0x48a04ec62f0139 0x190c09c41238c82) (w 0x90e32e82428273 0xc6230fc6830631 0x1b942d443198d02 0x18ae37385a88c47)) (q (w 0x1ab22d4c6e90b51 0x1af435a462f8d7a 0x187e35e861e8c83 0x19ba31dc67f0c75) (w 0x19fc09146438cfe 0x4e633f81388247 0x27232ec7070d61 0x1c04335409d8e0e)))) (q (q (q (w 0x19be38086b28cd7 0x1b8a18cc7010631 0x1bcc311467f8e02 0x195e37d86568c47) (w 0x18ca30bc6eb0c2d 0x1bac32546338dd6 0x180e37586028c97 0x1812001c6d50005)) (q (w 0x1aec03746058daa 0x15e33a805680df 0x5a01bc037002d 0x1c2400b407980f2) (w 0xae01580168ceb 0x5a01ac035002d 0xec00b40398072 0x1d603a80168077))) (q (q (w 0x5a03bc077002d 0x1d8400b46818e96 0x1ab63aa80168d07 0x5a358c74f002d) (w 0x1d3400b46b38eca 0x1aee3ab80168d6b 0x5a35ec769002d 0x1dbc00b46d58eea)) (q (w 0x1b963b880168dc7 0x5a373c753002d 0x1d7400b46e98eb2 0x5e3b580168dd7) (w 0x202005c00b0101 0x3c040400d801a 0x2063868080801f 0x102022c02d0089))))) (q (q (q (q (w 0xb40214041805a 0x10e0418044805b 0xb2020c0830081 0x8c025402d8106) (w 0x1260118048808b 0x19d2025c0230099 0x1c2c015404d8032 0xd601180348057)) (q (w 0x20233ac7110d01 0x1cc434140818e26 0x1a0e39086ac8d03 0x1aca356c71b0d61) (w 0x1c5c35a46b18e6a 0x1ad639286ba8d67 0x1b5235dc7390d79 0x1d0437146bd8e92))) (q (q (w 0x1b8e3a286e48dab 0x1ba2372c71f0dcd 0x1cb437546e78e52 0x5e39e80168dd3) (w 0x9d432fc65f0611 0x1bae11c82dd0312 0xc22195c39f0655 0x7e40bf46f385ba)) (q (w 0x2e437dc26904ce 0x141c21882788e03 0x137c0c484318cfe 0xec01c85148e0f) (w 0x9c012826c8e13 0x1c4e030810c8e1b 0x1c06008824b0e01 0x1cc612584010b61)))) (q (q (q (w 0x382025c08b0095 0xd0c1c3408b828e 0x1d2e0a380dc8e8b 0x1d361ff84f30b61) (w 0x1d3e27a82490b61 0x1d4e013802504d1 0x1f5c421892b0fd9 0x15242a288448eab)) (q (w 0x1d660a1810c8eaf 0xdb23aec5451095 0x51c06f476187aa 0xec01b843e81bf) (w 0x1d961e88536828f 0x14523b4c1df0a71 0xfc0de419f833e 0x1dbe0a1810e8ed7))) (q (q (w 0x10e23b8c5450fc9 0x151435d44398196 0xb7416183088eeb 0x130c262800e91e7) (w 0x7460e8853a91eb 0x19fa495c23904e9 0x1a4a4b8c6ef09be 0x104a349c3930c06)) (q (w 0x8b437549738672 0x2c00686808dd7 0x171a3c9c793001e 0xb743f649758a3a) (w 0x25e6080886e92ef 0x19fa4bdc2950b95 0xf5c1a3497d89c2 0x2606116830892ff)))))) (q (q (q (q (q (w 0xa0a4c1c22d0b21 0x61442f498581aa 0x1d8c30d4987830e 0x11142e347638f2a) (w 0x262e1fc86029313 0x26361f683ef0bf5 0x10462d1841109f9 0x25ca4c7c5630a19)) (q (w 0x124c2eb497388f2 0x264e01f837c9323 0x2656007800b0071 0x14e24cbc3e90869) (w 0x104a4ccc4f503aa 0x6da198c3ed0662 0x6f24cdc2010412 0x20b24cec083010e))) (q (q (w 0x5a40f0499f87d2 0xfb41f785fe9343 0x17f419885fe9347 0x3ca198c0b1015e) (w 0xf2421949a58162 0x26a62a985fc934f 0x7400d862d01dd 0x18b633582a48037)) (q (w 0x1ab24d5c00d0da9 0x181435b49ad801a 0x7fc0dd4485890a 0x1ade0c4886c83ff) (w 0x1e12020c04106f5 0x24aa436c34d06f6 0x21ae0c485b710d6 0x11d24d7c1a30a29)))) (q (q (q (w 0xfc1bc49b18286 0x26d627a85b09367 0xdfc1a249b7849e 0x1d6423a49b98636) (w 0x26f61f8867e9377 0x10ca344c70f0d11 0x124c21343f387e6 0x111c21349bf87fa)) (q (w 0xfec22184229383 0xfce1a783f29387 0xdda4e2c3eb0825 0xedc1a246898d12) (w 0x14124e4c31d138f 0x24aa4e5c4eb030a 0x8240dd49cd8312 0x11e443749cf8402))) (q (q (w 0x11bc234810101fa 0x11be02b869a8203 0xb24e8c4e70cfd 0xbc21b402d8c2a) (w 0xfec213402f8066 0x16424eac49b13a7 0x26524ebc089010e 0xd1a4ecc4b3095e)) (q (w 0x109a4edc323079e 0x26e24eec3fd0912 0x24de49b84290932 0x18aa4dcc2270611) (w 0x15243e946a58d4a 0x56c0f381ce93bf 0x278e1f5846a93c3 0x224041837d0f09))))) (q (q (q (q (w 0x94014842c93cb 0x27a62b1850e93cf 0x27ae006800f006d 0x21c24e1c3431385) (w 0x4fc06d487189ce 0x27be147828093db 0xad24c7c4ed131d 0x4f404649f185e2)) (q (w 0x126c2eb49f389b6 0x27de172862493eb 0x27e6163814f061d 0xaea4fdc2c30dd5) (w 0x1f124fec2b703e6 0x19fc33049ff8196 0x280e18d836c9403 0x9da502c3e50715))) (q (q (w 0x192503c2dd1402 0x217a504c2d505ae 0x9ea1aec35b06ba 0x19a40dd80f1060a) (w 0x1aac35786530c76 0x32c1ab803f0d8a 0x1b7c28343058312 0x2f413346df886e)) (q (w 0x9e4066860290bf 0x274a505c18909d2 0x25f439c49d38882 0x1b9c4c8868092fb) (w 0x18bc48d899707e2 0x1406582770cce 0x1ba24c8c009000e 0x1416e89910962)))) (q (q (q (w 0x1c7c11b8009000e 0x11d24c8c5e70e42 0x152400b4a0d87a2 0xce4199886e941f) (w 0xa6c16c870c9423 0x1c3602d8059048e 0x143c28a851d068d 0xb6c2ba85e49427)) (q (w 0x9143724a158d76 0x1c002891b142f 0x104c34e870f0012 0x172a50cc3e9066e) (w 0x3d250dc5f50992 0x286438b82950116 0x9401185c5099e 0x1ca40028a1b08ee))) (q (q (w 0x171a045c72d0936 0x22e2fa808b0992 0x242658761070d 0x11744ba80290046) (w 0x1c002808b0d6a 0x176a045c5f50012 0x22e2fa808b04ae 0x9bc12389910e91)) (q (w 0x172c23086b3142e 0x1c00285f50116 0x18bc362408b8012 0x95e26f83570c56) (w 0x95c39a8517141d 0xfa40048007000a 0x1174394872504af 0x8dc2e485cb08a6)))))))) (q (q (q (q (q (q (q (w 0x1b8c122871f0e5a 0x1400380090116 0x14442bc81a4852b 0x138439a86bb0a1a) (w 0x171422e8725060a 0x1ab438f872d0b5a 0x133e0048007000a 0x137c35a851d0e69)) (q (w 0x24003800504ae 0x10dc1a684cf0b8e 0x22c37183e90b52 0x2400380050532) (w 0x9dc333862f0cd2 0x91c390829505ba 0x1cb4122871f0196 0x114c49d4257846e))) (q (q (w 0x1bca267c5af052b 0x17bc3a446f3845a 0x95e267872904ae 0x22c12b870d0e2d) (w 0x95e25386808117 0x6da267c4d50b8d 0x13942fd470d845a 0x12c43a4476189c6)) (q (w 0x15bc0d2408b8116 0x23a4bac50d0a22 0x2024c8c50f041e 0x16d436a4a17896e) (w 0x1c002808b1433 0x13e42094a1b8012 0x216a50ec8a70cfe 0x26f43404a1f87e2)))) (q (q (q (w 0x1426284c10e5a 0x16dc3778009000e 0x1ac4040873909ce 0x15ac2b985710aca) (w 0x1404586d5046e 0x22e3a48009000e 0xfc410b853f12f9 0x12d434080810742)) (q (w 0x1bbc258872d0956 0x24003805d000a 0x17940a482370b5a 0x17c450d808b0e92) (w 0x13060ee85388117 0x283c045c08b0e91 0x1b8c0048007000a 0x15c60028009000e))) (q (q (w 0x12d404047398bd6 0xf4423883a092fb 0x17742ef8537137b 0x16b4004805d0bb2) (w 0x1744de45df8ae2 0xab40f049bd8012 0x26f429b853d0afa 0x1aec2ef87390bae)) (q (w 0x5c2d6805b0a82 0x2400380050116 0x243a045c7490ae2 0x243a090c121023a) (w 0x484185811b022e 0xeac1d689128243 0xc3408c8308855b 0x1a041f584148233))))) (q (q (q (q (w 0x1c0028477091a 0x139c3cb43ad8012 0x137433f45578aae 0x19a413c45718b62) (w 0x1ce61fd893a8bbf 0x10da338c6050ce1 0x1ce23cbc5b9123e 0x86415d493b888a)) (q (w 0x1792040c76f0102 0xfec21249bd8bd6 0x109601480250882 0x23e209dc13b01c1) (w 0x12ac3a44a1b923e 0xc2a511c40d1443 0x1dba512c5b91192 0xbcc15d476f8956))) (q (q (w 0x12ac0404a2783ba 0x179434184b5096e 0x1c00282db05ba 0x1c7c04580590012) (w 0x28a610f83028103 0xaea515c2150a71 0x224439e4a2d83ba 0xc240c4822d0e6a)) (q (w 0x9ac14c82bd0d5a 0x1c002802704d2 0x1c7c04580250012 0xfac23d8414945f) (w 0x1c37482571463 0x15c212bc0050012 0x14253868107d6 0x1bbc0458009000e)))) (q (q (q (w 0x4022b8c7390e52 0x58418b846703ca 0x1a0433f82a50546 0xf9c2018415082e) (w 0x1b8c16787210ae2 0x1ba439c872904ae 0x394453866b0cde 0x16fc35986ef0196)) (q (w 0xc2c184814b01ea 0x14013826b057a 0x8c00480070032 0x22c388870b004a) (w 0x1c7c13b82750186 0x52c51787408297 0x233a0a5c71f04ea 0x119c08041618be6))) (q (q (w 0x79c33f841309c6 0xa941518337037a 0x5843908017045a 0x1c443858019059e) (w 0x19ac33d86510d42 0x9ac15e86790cde 0x1ab414d86b3007e 0x9401382690532)) (q (w 0x2400380050116 0x11ec2ea410187d6 0x1a0408086e302c3 0x1ce43928729094e) (w 0x32c39a86e9089a 0x1ab435981830312 0x9ac14c829b057a 0x1c002802704d2)))))) (q (q (q (q (q (w 0x30c04580250012 0x1c7c13a818104ee 0x28640a586791172 0x140a5867b0c16) (w 0x1ad2080c009000e 0x1cb41ab85c70a46 0x1c46786b11276 0x104a0a5c009000a)) (q (w 0x228c0b983b31346 0xf2442e86010672 0x1c2c00c85070a0a 0x52c37341e78e22) (w 0x1ac426f850703ce 0x1cf451785f9119e 0x8b4114814d029e 0x1acc1858309044a))) (q (q (w 0xa6414d82bd0d5a 0x16dc3a0826904d6 0x229c43d867b0df2 0x199433186690d82) (w 0x1401381010cc2 0x22c0128009000e 0x52e25a8a168203 0xc5e3a485ef0101)) (q (w 0x20608080810e91 0x17c4080ca0f0dc5 0x2400380810bd6 0x95a040c749000a) (w 0x9ec18580cb01ca 0x239c51782bd0d66 0x1d042f7831704d6 0x198c30586110b6e)))) (q (q (q (w 0x9c38187050d42 0x940048007000a 0x9aa072c71f0116 0x3942ea8257857a) (w 0x3960458025004e 0x113635980cb04f5 0x1d0418b829b145e 0x198c30586110b6e)) (q (w 0xaf42ea87030e0a 0x1ce4134826b0e5a 0x1401380e50dce 0x22c0128009000e) (w 0xb3c13540e58e3e 0x22c012802708cf 0x11ec25586808ae3 0x39423b89e70e52))) (q (q (w 0x8e434185710dc6 0x1c004871f0102 0x112c040c749000a 0x182e16d88be81cb) (w 0x198e333862f132d 0x60428984b5068d 0x1174394866304f6 0x1cb4065860b08a6)) (q (w 0x170c38f856b01ca 0xa6c35980810b8a 0x22c012802704d2 0x3960048005000e) (w 0x1ca439283e90609 0x20438f845308ba 0xa6c35982990d5a 0x22c012802704d2))))) (q (q (q (q (w 0x1400380e50d62 0x112c37440e58012 0x1c04080e50b87 0x265a072c009000a) (w 0x3943a445c58196 0x182e2a486e281cb 0x1c7c11c86830ae2 0x1c00280e5002e)) (q (w 0x197c13b46638012 0xaf438f80cb0cc6 0x8b414d86b304d6 0xa6435680e5002e) (w 0x22c012802704d2 0x170c0048007000a 0x2400380050102 0x143ba40e5862e))) (q (q (w 0x289a18bc009000e 0x16418b814b0ede 0x15c437187490116 0x2438f82dd0d06) (w 0xdf20a5c005000e 0x1ca439283370b1e 0x3a437484410892 0x1c6c14b86b30196)) (q (w 0x9dc184830b045a 0x1be434688690c22 0xaf411c86f50dda 0x9a413587210b7e) (w 0x22c01280270ae2 0x1b540a5871f0102 0x24003800501ca 0x2400380050c16)))) (q (q (q (w 0x940138256862f 0x564301458f8116 0xfb4208861d04ea 0x104c08b85a707de) (w 0x1c2c00c83370836 0x1bbc45386c10e22 0x163c18586ed10d2 0x1c7c2dc86f90c22)) (q (w 0x1407286d50296 0x1c5a0acc009000e 0x1046040814f08aa 0x8bc0d68455053d) (w 0xc5c072808103fa 0x22c012802704d2 0x6420886010cb6 0x15c437144118e22))) (q (q (w 0x52c49586830baa 0x1bb443486ef1172 0x1407286d50b72 0x170e38f8009000e) (w 0xc240ac84110dcd 0x16e437c86110616 0x1b542c785c30296 0x24003800501ca)) (q (w 0x1acc074827682b3 0x9a439082970472 0x1b8c0d985710e36 0xcd41d7855106fa) (w 0x9401385c302b2 0x21a437a868d0116 0xc240f4830b0dda 0x16e437c86110b1e))))))) (q (q (q (q (q (q (w 0x1c00280e50daa 0x5660a5871f0012 0xcd61bc83c306e1 0x1ca40d9833706fa) (w 0xc5c0fe8411045e 0x1a6432d86f50d1a 0x7a4185811b0c02 0x1be4308858f0612)) (q (w 0x1407286d50b72 0x640a58009000e 0x6ce38881590766 0xdf41bc83c30c49) (w 0x13f40bb81b5044a 0x8f411d8603065e 0x9ec13a81330b4a 0x18742fe864b0366))) (q (q (w 0x7a40ac811b0766 0x1b04388870b0032 0x21a437a868d0dde 0x163c18583090dda) (w 0x1c7c2dc86f90c22 0x1407286d50296 0x7120acc009000e 0x6ce01180270a4e)) (q (w 0x9401384591245 0x71607280810116 0xdf611e83ef0cfd 0x1c7a1f7c4490101) (w 0x1c5a208c3e91236 0x714394841108be 0xfbc39686ed0e1e 0x2042dc81590d6a)))) (q (q (q (w 0x1c00280e50daa 0xa5c22640818012 0x149c0d981cb0302 0x1ad41f7872d0102) (w 0x163c184822302b2 0x1bb437c88690c22 0x1c7c01180270b72 0x1b5418b873d0296)) (q (w 0x24003800501ca 0x81c0fe83088103 0x52e0d3828881cb 0x20417b82f912f9) (w 0x30c21b872c82b3 0x1454144834d0876 0x6ce1f380810116 0x14da0e2c21b034d))) (q (q (w 0x17d42eb41cb87b2 0xc5e045875283fb 0xfbe22985ef0b95 0x13f2208c35106f1) (w 0x6e2197c32f09c6 0x28aa1bac8e106ea 0x1ce221dc1a7043a 0x364144444d8886)) (q (w 0x1ec06c814a8b87 0x366040808b000e 0x11dc23d84250dcd 0x22e415b82bd0baa) (w 0x1b5437185b50dde 0x204045828f0ae2 0x240038681062e 0x13fc06c810f000a))))) (q (q (q (q (w 0x1d2206cc00500b2 0x36604080d905e2 0x3f40a780b10245 0x904301861d08fa) (w 0xfac19c83330c26 0x48e388870b0032 0x1b9c0a5c4410e71 0x16d437686f90246)) (q (w 0xa3c14686d50d66 0xc5c0048007000a 0x48e390808109be 0xdd4373844d0d69) (w 0x1bd433f865307d6 0x8fc0c285b50dde 0x13ec14781230daa 0x2040048007000a))) (q (q (w 0x48e39084df062e 0xc220c2c03f0821 0x6bc1c8885d05c2 0x1c2c470861f030e) (w 0x14b20d7c4df0e22 0xdd61c3838907ca 0x1ad422481af069a 0x18042fe85fb030a)) (q (w 0x22bc05880af0766 0x52c39483eb082e 0x1a3430888a302e6 0x1bdc37c86c1114e) (w 0x1acc2da86ef0dea 0x64147828d0daa 0x1c4438580290046 0x1c8427f83170102)))) (q (q (q (w 0x1ab434080d90246 0x3660048007000a 0x3ac1d689070e91 0x6f40a5830f0e52) (w 0x1be445386530c22 0x1cf437186ef0dea 0x154c0f481eb0b6a 0x36436a86b30a9a)) (q (w 0xc5c040828f051a 0x2400380050d5a 0x3663a484bb0b1e 0x6ec0ba822503cd) (w 0x3140a789870372 0x6407780f30192 0xccc26f87110e16 0xdd2091c3e9082e))) (q (q (w 0x6da011c0290046 0x2020a5c22902ea 0x265a0d7c317051a 0x4e2073c1b901ce) (w 0x265a07fc0ff05c2 0x241c39e41398192 0x1b8c3a485011306 0x28c421b83dd08ee)) (q (w 0x2bc0628697121e 0x640c389870c4a 0x1bbc45387110e16 0x1ab437a88950dba) (w 0xfc40048007000a 0x16d4376870f0272 0x18020f3c0d90e5a 0x266c487885d08fa)))))) (q (q (q (q (q (w 0x79c282814b01ce 0x21ec38788950272 0x1bbc37a86ed114e 0x1c4438580190b6a) (w 0x1acc06c872d07e2 0xce426f888d035e 0x1435688a30666 0x1d02073c009000e)) (q (w 0x20407381e7851e 0x11e430040e7862e 0x189409180b10662 0x640c381b110ba) (w 0x5cc0ba87110e16 0x6ec075830c8247 0x2bc1ae82250416 0x3ae388870b0032))) (q (q (w 0x8142c782410545 0x21742fd87210416 0x1b8c30085fd0ae2 0x243c518847d08f2) (w 0x2384282835b01d6 0x184444a81390246 0x19ac43d870f0c72 0x1bb437b86f9114e)) (q (w 0x1b542da86ef0dea 0x39c0ba8173051e 0x1c2c00c81af0d66 0x137c18b80810e22) (w 0x2400380050d5a 0x39e06c872d07e2 0x3ae37a85bf03cd 0x48e18b80810ca6)))) (q (q (q (w 0x48c073887901d5 0x1b8a073c3170102 0xaf423b849b0baa 0x94013826b0856) (w 0x1c002808b0052 0x16d437788b90012 0x39c37382950daa 0x1c0028a210d02)) (q (w 0x114451140298012 0x23e41a686b50046 0x16d4376870f0866 0x2400380050daa) (w 0xf9c06c872d09fe 0xc5c040828f0052 0x8e18b80810516 0x26f2014c45d0b8d))) (q (q (w 0x1aec16d87490aea 0x1cd42c785470612 0x16fc37c86110046 0x1ab4114828f0daa) (w 0x1404083170516 0x1b8a06cc009000e 0x1c00280d90aa6 0x60447740d98012)) (q (w 0x143b581b70d6a 0x1672073c009000e 0x8c39a851907ca 0x14e415481b281d7) (w 0x60413582d90b62 0x3ac392803f0372 0x1cf42b180e70446 0x16401280270a92))))) (q (q (q (q (w 0x1bd4329808b00b6 0x1aec27686ed0e1e 0xa2c35685bf0a8a 0xc5c040828f0daa) (w 0x2400380050dc6 0xe8202cc0230e6a 0x1742d883fd07a2 0x151435d84ed0116)) (q (w 0x1cd40048007000a 0x11bc1b8405d8046 0x1c4400c85d50906 0x1b542df86ef1172) (w 0x1418b8081051e 0x154406c8009000e 0x1b9c02e853681cf 0x264c1bc83c301ce))) (q (q (w 0x13b437a868d09f6 0x1cf42b18059036a 0x16fc2a286bb045a 0xa3c36a828b0d5a) (w 0x1437183170102 0x8c39a8009000e 0x17407586b480bb 0x88c116873d0ac6)) (q (w 0x151435d80230e6a 0xc5c040828b0d5a 0x2400380050dc6 0x14644c880ea80bb) (w 0x16c2a4873d0ac6 0x13b404083170516 0x264a02dc0230e6a 0x1c9434c803f066a)))) (q (q (q (w 0x154427d805b0c02 0x16402e89f90a92 0x1c4400c85450d76 0x1be430886f50d1a) (w 0x1b5414586ad0b7e 0x36418b8081051e 0x1400380090dc6 0x22c012802704ae)) (q (w 0x962f485e48033 0x8c39a856b02b2 0x285418440278032 0x17ac00b822d0a82) (w 0x642c78749004e 0x1ab42df86f90c22 0x14147828b0daa 0x1cd418b8009000e))) (q (q (w 0x1c5a002c0810046 0x20418b8005051a 0x1e2918028800b 0x260ba817310dd) (w 0x141200cc0c90869 0x175a011c1871336 0x17ac2ed40278bd6 0x13b42ba851480b3)) (q (w 0x176094810e80b7 0x23ea040c1f103c1 0x49c086408b8936 0x39e30c88d081b3) (w 0x192075c8670865 0x144a44065800a 0x56600284a08247 0x1c220bac0050949))))))))) (q (q (q (q (q (q (q (q (w 0x1401d41af800a 0x51e00281468077 0x1e201cc0050071 0x1401b4079800a) (w 0x1d60028074806f 0x265203bc00500ed 0x144f541b1800a 0x6d600289d88367)) (q (w 0x186a002c0051411 0x27343f941e78456 0x32c3dd42059046 0x81413a82770312) (w 0xa140a280dc840b 0x1aca12bc5af0502 0x1de4006800f0016 0xaa61fe8a0c852b))) (q (q (w 0xc5e1be823b0c05 0xcc63ff89430fd5 0x34005800f0dc9 0x66428743358f02) (w 0x56416885d88333 0xfdc4c543758bae 0xa6414d8048875b 0x94c12a86e48823)) (q (w 0x10ae30386d8884b 0x112616582cd00c9 0x14f2226c24704ca 0x714141446f83be) (w 0x21644e341c5850a 0x129616789548943 0xa4e29282930b91 0x12ee1c58a030719)))) (q (q (q (w 0x16c22a3c0bd084d 0xc1214571848e 0x19fc33088768487 0x176e19083448b1f) (w 0xd22305c10b08e9 0xfa4306465f8642 0x1e7c2f880728c1b 0x286c2da40738a92)) (q (w 0x1ce03987aa8cc7 0xae233dc4d30b3d 0x7a418446978216 0x1c401387aa83d3) (w 0x48a038c0730f4e 0x1772039c269013e 0xb1418446a1859e 0xc0c0b482ba8db3))) (q (q (w 0x1c1606188c28e07 0x22ba020c6150081 0x89c0f3470987d2 0xb1c24185d483cf) (w 0x1c4609b84348e17 0x17f238bc11b0615 0x58c0bf471b8a9a 0x1c8612289ee8e3f)) (q (w 0x25a2215c42b0ac1 0x1c9614b8459017a 0xb22394c2dd1209 0x5940bf42c98ce2) (w 0x177e2ef86cc8ce3 0x692366c1811161 0xa5c134416b82d6 0x440e2472d817a))))) (q (q (q (q (w 0x1cd6122812300e6 0x91406a828d0509 0x93417882808e73 0xaf416d83088e7b) (w 0x1d0612282670502 0x234a0d8c00d0361 0x340d7474980e2 0x6be038800b001e)) (q (w 0x3c358436586ca 0x1d4e038800d0016 0x2023b5c0a313d9 0x8544d0408182ca) (w 0x1dbe12689f082cb 0x11ba3bcc44113a9 0x13c40cf446f89ea 0x1d961ec8764833f))) (q (q (w 0x261a3b1c7330ec5 0xcc1ae40318062 0x2600f80088067 0xa2218bc5a5062d) (w 0x2c19a8039006e 0x1c426288f5001a 0x20942b2882686bb 0x6c23c0c5450a92)) (q (w 0x1e7e10e81b180e2 0x34007800b0dc5 0x15f42f247a780e2 0x65c14047ab85ee) (w 0x1c400581b290ef 0x2236051810c90f3 0x23a458c5490ff5 0x25c42da41ef83de)))) (q (q (q (w 0x4fe09f888c91a7 0xe82446c0d70511 0x7821e7c3cf0646 0x14dc29d84f5042e) (w 0x2c007868291df 0x78247ac071001a 0x241629e85370432 0x1c424c849d00c9)) (q (w 0x1a263448436920f 0x26b2491c09f01b5 0xb6249dc071001e 0x1122097c1f9025e) (w 0x10f406f444980e2 0x1c400789aa81bf 0xfec22384289287 0x125424880649293))) (q (q (w 0xec289449580e2 0x6c4005800f001a 0x50402e495580e2 0x19202ec2b9056a) (w 0x1c4441406580e2 0x11603880449107 0x562024c0710091 0x1c40ba415980e2)) (q (w 0x3e038800e82eb 0x32005c0710015 0x1c40d9400d80e2 0x6d603881b48367) (w 0xdd2002c0710009 0x1c4226437580e2 0x1c60388410889b 0x10462b385690015)))))) (q (q (q (q (q (w 0xdd20f4c1ed03d1 0x248413549718bee 0xb3c02c492184ca 0x1ba40e98175105a) (w 0x25f61fd840107fe 0x20944be85451055 0x10041ff86e903be 0x14e4412497d87f6)) (q (w 0xfec3c085ab0a8a 0x17402c478192fa 0xb3c20085af07fa 0xfec4be87811056) (w 0x19202ec3fb105a 0x1792168c2d305a2 0x1d043ef47818b02 0xaf412e82630de6))) (q (q (w 0x1be43088059045a 0x1743f985b7105a 0x5d40b1808b104e 0x1ba40bc87cd02f6) (w 0x1661fd840107fe 0x16bc135841d0bb9 0x5d4013405980b2 0xfec416805905aa)) (q (w 0x22e24d802680b3 0x12dc20ec1db0019 0x1bce2d58539096a 0x15f42bd84b70019) (w 0x274441146f38de6 0xd1c2db819f0dde 0x167c3ef83e50472 0x15cc2f2821105ee)))) (q (q (q (w 0x209c25a84b7001a 0x1bcc41283e70a86 0x20ac20083ff0dd2 0xfec02e87f300b2) (w 0x1642a4882a80bb 0xfec02e85f1104e 0x144202cc3fb105a 0x252a02ec50f12fe)) (q (w 0x1e5a22bc4570a46 0x160443c46f387d2 0x22ec460457f8afe 0x115448384268e83) (w 0xf2e1e583469177 0xfc2df88cb01dd 0x30402f817e81df 0x13bc01b48cb8246))) (q (q (w 0xa2c43b494b89e2 0x343744877848a 0x2324bec00f0016 0xa2c17f408d8256) (w 0x192c30e412b848a 0x15e42bb887885ff 0x261e0a789a492ff 0xf640a4821f0019)) (q (w 0x264600786bc9317 0xf6410f89958016 0x8442cf49a18292 0x26961b485149347) (w 0x170a4c5c98b1341 0x269401b45c385f2 0xa24446857f1296 0xda401d457f8b86))))) (q (q (q (q (w 0xbdc17c800e8b87 0x962b980249297 0x94400581a31119 0x15fc21e819e911b) (w 0x145221ec1a30512 0x10f42d6824f0b86 0x1314261888d0346 0x170e07e8978887b)) (q (w 0xbaa446c0bd1291 0x5f413642eb8ce6 0x109c1de8175000a 0x5d6223888d017a) (w 0x9b602c84470a8d 0x2082223c2410c25 0x19ce489841307d6 0xff415483a308e9))) (q (q (w 0x119e12384668553 0x26524bcc2d50bb1 0x12cc2578995801a 0x61c2ae85049343) (w 0xb9c174885c8abb 0x186630c894e9357 0x26b6420847b105d 0x271e032839b0a6d)) (q (w 0x16c24e6c86104e9 0x13c42d849d587fa 0x279e3ae885693b3 0xd5c40549eb88de) (w 0xfa43f849ed907a 0xe0c21349ef8fe6 0x27e6092810c93e3 0x85c23a85af02dd)))) (q (q (q (w 0x440068749021a 0x540ab4a038292 0x1bf443f88549413 0x15244284a0d82e2) (w 0x17d450bc857142b 0x148c17e88cd1433 0x14dc255819f141a 0x184501800d043e)) (q (w 0xcb41a488f70292 0x28241bf8383002a 0x85c29c4a038952 0x26ea506c21f1413) (w 0x16ac1a488f700c2 0x26ee00a80111406 0x280e425854110a1 0xbcc50dc6a113d5))) (q (q (w 0x213a510c149001a 0x288e3ab88490a82 0x26ec25488f71441 0x28860ec816e9377) (w 0x27e403089f10689 0x5400882a9021a 0x43603d89bb07fa 0x4344f8c4f51419)) (q (w 0x4362548149001a 0x52400682f313cd 0xaa415585dd0952 0x7ea086c10d1376) (w 0x27c4086417b82f6 0x4362548149001a 0xaae030806305b1 0xeee1c083bb0695))))))) (q (q (q (q (q (q (w 0xeec2cf85e113cd 0x285a4ddc211043e 0x2844fc49f18956 0x26ee4dd89f093f3) (w 0x280a515c5e10bad 0x84410f83bb1212 0xd221ddc9bb1456 0x1c4e007800b0e26)) (q (w 0x2426204840b00f1 0x26ee0a484ab0601 0x1e9a438c18910e1 0x12fc007800b0eea) (w 0x12a44ca44bf8292 0xeec25f89e68eeb 0x2c00b43bb821a 0x28ae47d83ba897f))) (q (q (w 0x28ac2eb85e11405 0xa5c13343bb8776 0x28be05180dc9457 0xaa2519c31b068d) (w 0x134433d4a3593f2 0xaa44fc89dc8cf7 0xc0410f82110cf6 0x28de1dd81490956)) (q (w 0x28ca51aca35084d 0xe0c299437f86fe 0x27e405189dd11aa 0x145427782a900ee) (w 0x109c05c80768147 0x28c2958383067e 0x28e03f837f07fa 0x129c05184531469)))) (q (q (q (w 0xbf410f821b146e 0x5241fe810d0602 0x9a2051c4ab0776 0xbc43ba42fd848a) (w 0xc844ea437f85da 0xdfc255830300ee 0xaa408582b10292 0x28e1dd80a3021a)) (q (w 0x2142158c62d0ddd 0x1c521bfc84b0a86 0x39c416401b8036 0x212c40888511086) (w 0xeee205860a81cf 0x23ba305c00b07a2 0x2412316c21f03a2 0x11d41a485ab00c6))) (q (q (w 0x1c4e47b8713001e 0xf6432f806311dd 0x52431687130eca 0xe0c443471391ee) (w 0x18b442c84a100ee 0x28c38983fd043e 0x1da250c9bb021a 0x11d2389c21f10b2)) (q (w 0x14dc29d85ab0566 0x178c1ec89908567 0x5241dd87130566 0x1284051810d11ee) (w 0xe6c22482b88e2b 0x1c4c15985ad0216 0x43410f8217141a 0xaca389c4a10146))))) (q (q (q (q (w 0x1af2159c9c91316 0x28c08682b3067e 0x52425087130c16 0x9aa051c4ab0e2a) (w 0x12ac4f3410d8892 0x1286051848d0567 0x1f52305c21f1345 0x1fac420885310d6)) (q (w 0x1d9400747138ffe 0x12241de836f0cbe 0x28c238862d0292 0xa3417e44a18942) (w 0x2104468884e8cbf 0x1c56424880f1056 0x1d963f980cb0f61 0x28a425c28b05f9))) (q (q (w 0x91c086485986de 0x28c2448858821b 0x216629383448147 0x21ae1de84890691) (w 0x28c19084090ae1 0x15144a340a38942 0xb7438944a18baa 0xdba389c7ff0fd6)) (q (w 0x4ec07b44938926 0xa2207cc0f90e02 0x4ee00581b30362 0x6ce2d8850b0511) (w 0xa2c42581bf050d 0xac2285c1b30a62 0x1fb42db823905ba 0x29c285880110aa)))) (q (q (q (w 0x1d6409f82bd0142 0x11d403085dd01f6 0x12ac05189c9068a 0x27e2158c2b30926) (w 0xaa44df87018286 0x17fc1e489aa910f 0x1d544a7827502e6 0x21ec43484fd07da)) (q (w 0x1bd437686c10cfe 0x8e40c485bb0dde 0x210c3eb87ed103e 0x1d1c3b9880110aa) (w 0x29c2d843ed8f52 0x1843ac851909ee 0x221c1a488f708ea 0xacc24982b10706))) (q (q (w 0xdc0ce8878814f 0x279a0cec2830502 0x29c1fe836f11f6 0x59414440a78956) (w 0x24bc09f84110a76 0x18c23a81430eb2 0xac61a488f700c2 0x272429885630f15)) (q (w 0x221e38084748f17 0x16c406b84f5006d 0x266435e48d1887e 0x23be05f80b900ca) (w 0xd0c47785691329 0xac42138887073a 0x1e2c1c184ab0146 0xfb2158c4ad014e)))))) (q (q (q (q (q (w 0x14dc3ac84dd0126 0xd2447b806108ea 0x23bc21343ed865a 0xac41c183ed0686) (w 0x29c3c585190956 0x23be0c4861887db 0x24ec3a98943066a 0x15542b484110ace)) (q (w 0x29c3c5851907da 0x19ea158c4ad0562 0x14ec0f084270462 0x26c43ac80110822) (w 0xedc0ab8475110e 0x2164293806100c6 0x78643580a70562 0x24142b384ad0839))) (q (q (w 0x23dc03185370a7a 0x7842d583fd0692 0x9244ec40a7814e 0xac60be826483c3) (w 0xa041448291145d 0x4ee09d8291832e 0x24121f6c4ab1405 0x18c29e89b1083a)) (q (w 0x25b41b7834911ee 0x1ec2c3441189da 0x14dc10c853c8b0f 0x216605389f08eb3) (w 0x1bea20ec3d90839 0x29c1f64947853e 0x262e04f803687db 0x207c3f685c50f89)))) (q (q (q (w 0x2154431870f105a 0x175c09d84d701ea 0x24bc09f84a9094e 0xe1423a88870a5a) (w 0x23dc20880610706 0x29c051834902ae 0xfb425588590926 0x221c1cd8004814f)) (q (w 0x17742eb84d313ba 0x216424983ed014e 0x8e433f40a7895a 0x4ee11c87e881eb) (w 0x14dc29e841d1209 0x18c47b85ab07da 0x29e05383fd0692 0x4fe475811f115d))) (q (q (w 0x5da1a4c2dd0fcd 0x12b405342ff85fe 0x1f6c47c87e2814f 0xa9410181ce870b) (w 0x27b43624203854e 0x1eea1f6c7bf0fce 0x992208c8231236 0x72a20ec2450516)) (q (w 0x267c40f41cb873a 0xdfe1bf885689af 0x264a42cc9771001 0x21e414348639142) (w 0x46c18742878362 0x24be22a85469143 0x16d24bbc1891289 0xa6c06047418e82))))) (q (q (q (q (w 0x1bea4c8c26b04ca 0xa3c17e85b102ce 0x1f44fc4999848a 0xff444382a90746) (w 0x1f5c37587ec8553 0xe8e400884310a2 0x29c0ab852313e1 0x1d3c03b899482af)) (q (w 0x12ac15484ad0952 0x277405c83fd10d6 0x55e053815708a6 0x29c0ab849303f9) (w 0x55e510800c814f 0xeec25589eb0d79 0xaa605388f70d42 0x76415d84730b61))) (q (q (w 0x124e12384f1001a 0x1af2154c36f0551 0x19415a81d30956 0x14ac375c3430892) (w 0x14ae05c80bf048e 0x19415a81d30d79 0x91c37541d38892 0xff421380b9017e)) (q (w 0xad412f81c28dd7 0x340ec81910462 0xa1a0c8c24702f2 0x253406586e50516) (w 0x1dc35986b10dd2 0x12a40c886d50d6a 0x14c402289b1094e 0x151c29586eb1392)))) (q (q (q (w 0x6461fe84270172 0x19415a81d70565 0x2fc12383430892 0x55a0e1c3fd084e) (w 0x91c2788179032a 0x12ac25481578d7a 0x70c4e485331362 0x6441fe84270172)) (q (w 0x28c05382a90d42 0xa1e25484928387 0x1ba437280cb01dd 0x1b5435a86b30d5a) (w 0x129c3a581b3050e 0x146428d89c91362 0x91c05181910386 0x2e40568547014e))) (q (q (w 0x3be15483fd084e 0x1b9437480cb1299 0x1b5435a86b30d62 0x142c35084ab13d6) (w 0x24bc4e483bb0e96 0xe0c20f82470882 0xaa41fe80a701de 0x55c29941918146)) (q (w 0x146c3c589e682af 0x12a40c884ab02ae 0x27244d883bb0d42 0xff40778383014e) (w 0xd0c0e940ef8552 0x286c35e4157848e 0x12ac05381571392 0x277405c80bf0146)))))))) (q (q (q (q (q (q (q (w 0x3be15480ef08a6 0x125422489590219 0xaa407783bd0842 0x28e05380a3048e) (w 0x1f12053c1df0575 0x204441687ed060a 0x1452077c8430fae 0x29a0abc3d507b2)) (q (w 0x94c4ab40a784a6 0x6ce2f6893e8323 0x26c40e58759001d 0xc844f381c38812) (w 0xad20e5c0a3063a 0x12ac0e541d38892 0xa1e2a287f88397 0x3a154c4e11091))) (q (q (w 0x3621c1c4a9095a 0x11d44d885b1055e 0xc7419081cb0bba 0x36605180130812) (w 0x36423887590705 0x123415980a30642 0x21f44bb40a381b2 0x72e291834a81b3)) (q (w 0x43412381f103a5 0x3be26b80ee83a7 0x1302157ca0d12b9 0x934212431d8ad2) (w 0xd2e00589428643 0x321c1c2550d2d 0x20aa20fc2ef05da 0xdc2210c80f06ae)))) (q (q (q (w 0xde61bc837b0756 0xde20ffc18703fd 0x25421bcc6070d36 0x140a1d5c3570f36) (w 0x34401b442589d2 0x124e0f8867088e3 0x1752114c2290db1 0x1bbc45c82c70e2e)) (q (w 0xefa24ac6f90c22 0x142e1cd84c18916 0x1772195c4f30655 0x2c49d452b800a) (w 0x214043830c8a63 0x5ee0ea817a8c0f 0x7ea338c4f50ed1 0xb2c11981d702fa))) (q (q (w 0x142e1f1850a83f7 0x1a0a34bc39b08dd 0x28c28546b19182 0x10e61ab84388147) (w 0x20c3c6835706f5 0x21c187450b8112 0xf8c2cf46b3810a 0x1b562b481d08b3f)) (q (w 0xae236cc217056d 0x111c2fd46e984a6 0x77c0b74447931a 0x15c35c84868dd7) (w 0x2ec0aa8968890f 0x17620aac45f052e 0xe1a24bc49705a2 0x4cc0a846b987c2))))) (q (q (q (q (w 0xcae204832a8e2f 0x1d2e29c85ad0575 0x70e279839f0385 0x1da62b982f70bc9) (w 0x1fcc3f789ef11f1 0x62c13a478b8fee 0x141c13886128f37 0x1e54285878490d7)) (q (w 0x62411c84308f2b 0x21a437a887b0dde 0x15cc2f244318dda 0x25dc43e8864910f) (w 0x283a47bc35710fb 0x22c249dc00b001a 0xb624a1c5d50586 0x160a16cc53903e6))) (q (q (w 0x3722c1c07d00f6 0x5f420e494d851a 0x255e16e833492a3 0x1faa4acc0cb04f1) (w 0x1ffc40787d511ee 0x36e00980da91ef 0x16c40e284f31315 0xa3c3a782451332)) (q (w 0x25760b18038838b 0x102c204873504ae 0x233414781c508c2 0x25a6230897a838b) (w 0x2f414d845b01f1 0x5c405682fc81f3 0x116e22e88cc85fb 0x9aa06cc0d90f45)))) (q (q (q (w 0x20420fac1f503ee 0x12fa0fbc81f066e 0x1f42c344bf801a 0x116e2fa845a8b0f) (w 0xcdc352c6a50825 0x494060497b89be 0x257409140c18142 0x914205840904ae)) (q (w 0x8e450089768247 0x25762f785c684af 0x172247ec23911f9 0xa742e4498b851e) (w 0x1d64040853c853b 0xfd61fa88fe8103 0x1f1426b86a70fd9 0x1f8a2e4c82d1002))) (q (q (w 0x156442e44118822 0x23fe25889a08eb3 0x242a136c42f04d9 0xfec0ba490b89e2) (w 0x1576273855c82eb 0x24ea0e9c06303a5 0x130c1ae493b801e 0x10f62c0843c86bb)) (q (w 0x2732148c07b0521 0x263613b80cf019a 0x17940a48a0d035d 0x15d42f784ed096a) (w 0x25e40ac85d6835f 0x5d24ccc5f712f3 0xbdc21e4175852e 0x48e2018122887b)))))) (q (q (q (q (q (w 0x282a4cfc5f513e9 0xf944b549a189d6 0x3435a496b88be 0x221a35ac00b001e) (w 0x23dc41548878bda 0x221e17b888691ef 0x23f24d1c9fb0f99 0x21da370c91b0dc2)) (q (w 0x12ac40f491b85ee 0x19844bb87d69357 0x8e4472867f0a4a 0xfa42fc87ed0b92) (w 0xa4c0e289e68b93 0x26ac25585f90b92 0x20b426f84ab142e 0x12340fe42938956))) (q (q (w 0x7f625588430526 0x7f60fe84ab1001 0x1092149c4970bad 0x27f40f1442586b6) (w 0xcd4190893283c7 0xc860d8800f10f2 0x112224bc39b0891 0x3408482b90d2e)) (q (w 0x77c18e85390ace 0x180a2e4c24709ea 0x17b44a04933847a 0xdc01c82849357) (w 0x35606a88ec806f 0x23b644987491185 0x14ea4d8c2531369 0x1b6415c4497892e)))) (q (q (q (w 0x2c055825f0db3 0xec08584bd01be 0x37e20182471362 0x7224dac5ad0511) (w 0x186a4ddc231032e 0x186e39b87670f32 0x1bec2d884f71195 0xa4e2fa829289ef)) (q (w 0x91c36c4737942e 0x1cde39b81fc8ecf 0x171a4dfc2110b41 0x16824e6c5a109a2) (w 0x173c0e484d1043a 0x12b44ca82310532 0x149414e80450952 0x26520e4c7370bf2))) (q (q (w 0x13da14ec4a9095a 0x48c39a893102ce 0x91c4b481c5051e 0x19c419580768247) (w 0x28c0e5874b0216 0x17e44e6416783ba 0x42c2498990838b 0x91c39182b5020a)) (q (w 0x17e447280ee8397 0x3bc0b389e681df 0x1da077c07f046a 0x28c27984490706) (w 0x166c4f3831d0b92 0x48c07782170422 0x25c414e81c90bf2 0x15a44f340a38e6e))))) (q (q (q (q (w 0x1cdc4b8829d0146 0x3be0e682208147 0x238a051c0a303f9 0xbbc3ba412384aa) (w 0x12b4181416785da 0x11742e641c9941a 0xe5c26042218146 0x344254819d067a)) (q (w 0xb2c1f0871f00e6 0xa0414181cb0892 0x59c051828f048e 0x1af2068c221095a) (w 0xe6c1dd86970386 0xb3c224837f0916 0x1b620b3c2210396 0x26545148217092e))) (q (q (w 0x1af408584a9095a 0x91c0e484f509e6 0x674149837e833b 0xc0a068c0d102ce) (w 0x1bc20b3ca29137e 0x28c22e80d10bf2 0x222a051c4a703fa 0x12ac05140d18536)) (q (w 0x14443cf850c8147 0xe401d8510833b 0x1d24441850e8073 0x75c29c419d833a) (w 0x11cc0d087028393 0x1fc03e85af1212 0x16c4498816a8397 0xf64286851f0396)))) (q (q (q (w 0x28c03f815707aa 0x85410c850e82af 0x72e26884ce82d7 0x7f6109820f0a1d) (w 0x4020f1c1e30575 0x4062b8840b0812 0x87c28e8347033d 0x340ec82bb033a)) (q (w 0x5a42c28a12833f 0x1ec0a482bb014e 0x100c2398101033e 0x28c2b885af0812) (w 0x1432053c29302ae 0x712080c3d507b2 0x404007856f03fa 0x5ac09141578a2e))) (q (q (w 0x6740ab80390016 0x29c25685170202 0x12b400640398146 0x145c080803907be) (w 0x78a01cc0a3014e 0x29e03d807504aa 0x55e27884ef0d79 0x123416883b90775)) (q (w 0xe42768a230bea 0x42c00586d90146 0x28c01c85ad02ae 0x55c01c419d8952) (w 0x83447841578146 0x59c0ab800b0246 0x145c0e585f90952 0x262a091c0a3033a))))))) (q (q (q (q (q (q (w 0x28c0ce85170bf2 0x52405341238246 0x13c427681230212 0x12ac051803909de) (w 0x29e17987808073 0x1bea091c56b12a9 0x15e40cc41579196 0x48e28b812282cf)) (q (w 0x62406585df10c9 0x23dc420419986ae 0x6642d38304833b 0x7164ab88f4833f) (w 0x1b7a0ecc4df033d 0x1e02106c2e50066 0x7c415c420f85ee 0x7c6123810d0596))) (q (q (w 0x84e423854510a5 0x20aa10bc28d0505 0x2102110c80f11b6 0x277c3ea423591ba) (w 0x3be11180ee84ab 0x253a149c6030da5 0x22a4298429d8ab6 0xa044a6828885a3)) (q (w 0xcdc4754305848a 0x17ec06684348657 0x914069821686ff 0x85e0c6894e81a7) (w 0xda1c1c29704c9 0xde17c894b0016 0x6921bfc37f0bf9 0x8e446943b982d2)))) (q (q (q (w 0x85e2ad82168777 0x24421ecc6ff0d61 0x3435d43df8a3e 0xb42239c00f0016) (w 0x12fa168c8790362 0x127c0024497801e 0x13062fa8978897f 0x382267c3eb1071)) (q (w 0x64c0e340e18026 0xfa441041c782f2 0x135c20b44d187d6 0xbf420b44f7903e) (w 0x147e2a5871a85fb 0x1922b7c2990b95 0x17e449c42b18562 0x7f60fe88f08b0b))) (q (q (w 0x16622d0c4d11029 0xcdc33945c98ada 0x103620689d88b9b 0x173e41b85451061) (w 0x4412485850819 0x145c2fc85c708a6 0x24ac3b2827a881b 0x1a5e3b887ea8bbf)) (q (w 0x15b43cf84ad0819 0x145c278850d0a22 0x16842688812881b 0x145c4c789e689a3) (w 0x12dc10d82fa8adb 0x15b42b585e50a26 0x145c2fc898b1332 0x6cc0d2851285f7))))) (q (q (q (q (w 0xbec4f385170ad6 0x262c4c7840d1332 0xbee28b85f91222 0xf2e1a383cb0b91) (w 0xae415a81411451 0x11741e582fa881b 0x145c2fc85850b8e 0x135c25584d085f7)) (q (w 0x6940e581fc8797 0x17e428b856b0a1e 0xbec00a84ef13ce 0x145c2fc898b1222) (w 0x6940b5853e8397 0xc8c0e585630a1e 0xbec00a84ef12ea 0x145c2fc898b1222))) (q (q (w 0x17cc1ba41a59332 0x1bec04f81568397 0x55e461809f82c6 0x263c2b183cf0a6d) (w 0x25e04b89e283fb 0x18d405980991439 0x7b408e83b10c0a 0x229c1f581610826)) (q (w 0x164213411d9172 0x1ffc11c87ea80b3 0x126c21342fb8662 0xcc61f087448647) (w 0x51a1bac5231409 0x11741ba414787f6 0x11140a343758d6a 0x21e40d88892828f)))) (q (q (q (w 0x15541ed859889af 0xa540c4894f1326 0xcd40d288e50ea6 0x14c4373833709ae) (w 0x223c007800d0016 0x104c351868d0d3a 0x1b9c1f5833708f6 0x14fe006800f0016)) (q (w 0x2c29f89990dc5 0x28a29fc00d001e 0x2c29f8681034a 0x17e44a0800f001a) (w 0x21f40e586828a7f 0x1b8c258897d06ae 0x149429884d7066a 0x14fc28b875309be))) (q (q (w 0x2654007800d0016 0xd4434984688397 0x223c32e886506aa 0x15440ae869d047a) (w 0x1b0c209897b0a8a 0x1e4c1f581cb08f6 0x1d4c051853109be 0xcdc29f85170a4a)) (q (w 0x2c026802b0dce 0x135c19a800f001a 0x67c07c82948397 0x135c19a8035035a) (w 0x3c0e5814712fa 0x48c3a9800b001a 0x51c4d586ac828f 0x2c006800f09be)))))) (q (q (q (q (q (w 0xdd44ca81230ea6 0x3c005803b006a 0x12c44ca4035801a 0x67e44986e4828f) (w 0x72e02d854108e5 0xd400b803b0362 0xd56006800b001e 0x169411e82e30419)) (q (w 0x6dc13c827b02ba 0x183c0c486550cce 0x1e4c1f88675009a 0x51c4be822d0956) (w 0x2c0078035002e 0x8361aa8753001a 0x83406588e70529 0x67c0a3897d0bde))) (q (q (w 0x2c00788790362 0x15bc356419f801a 0x3c006800b033e 0x162c45a419f8bde) (w 0x1b1434486ab10f6 0x1d4c26f8357066e 0x3c01a801707be 0xcd4065800d0016)) (q (w 0x51c4be887911da 0x7640e58752841b 0x23b419a820d0a62 0x5c01d88790362) (w 0x1e4c1f885ef006a 0x1b9c0a3897d0956 0x34007800b08a6 0x117435a8461052a)))) (q (q (q (w 0x11ca01ac995033e 0xec0d8805b09c2 0x51e006800f0016 0x1754240847f1351) (w 0x1bbc45c8675009a 0x265425587930b6a 0x3400780350696 0xea4236419f8016)) (q (w 0x1c8c2fe80fb08fe 0x67c15e82c5058e 0x16c3a988970c4a 0x19d4026802b0362) (w 0x34007800b0076 0x19bc255879307e2 0x16d4376870f0dde 0x3ee01a834b132a))) (q (q (w 0x43c02f82cd12b5 0x34005824703c6 0xc8417182e501f6 0x17e4ca84ab05b6) (w 0x17c07dc2d10389 0x51c42d405f835a 0x4a435041478ea6 0x3ec0058719021e)) (q (w 0x34005805f0dc6 0x265425581ad001e 0x12c44be405f85b6 0x17e4ca805f01f7) (w 0x12ac3c983eb11a5 0x51c4ca80350696 0x2654255879307d6 0x3c2094c0350696))))) (q (q (w 0x2cc021814d026a 0x18f431a86150206 0xcdc18b80030bf6 0x11ac2348115062a) (w 0x229c33786390826 0x1e3c2dc86ef0dee 0xa84094823d0476 0x34005804d0056)) (q (w 0x1e4c1f581ad001e 0xd41a589950956 0x1a0c11c81288007 0x3c005800d0006) (w 0xc16886e48007 0x6b4007800d0016 0x7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,7600842277622834233429),(2,16980213949),(3,140754200436937),(4,188186834760201105790816354310),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,1540278906819698713),(13,18791727109),(17,108209781791925588034134052),(18,1148557009375183023),(19,17114833116),(20,140754200363209),(21,106663500726279),(22,213310087823369),(23,188022327492615),(24,2089281327771039405301756061679620),(25,2089303612203088261587729672962052),(26,136903023509662),(27,631411686762739092706796355746),(28,136903896236219),(29,109414427410578),(32,117277905927059490474360856),(33,145140367032329),(34,13423018121),(36,11275534473),(37,13423149193),(38,106663500726277),(43,15089778950057228369924),(44,8117540287059636199510),(45,1148547113099509926),(46,70126220951341722899071142),(47,927837192092631103),(50,13691617436),(55,14942214005766452543494),(56,16711622793),(57,7822248247451828027543),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,1058470170803519653),(69,17114833109),(70,103914654646424),(71,97318457409704),(72,1540281106178695193),(75,12765561280206211293203),(78,124824616366432827151122451),(79,524942193812501096297558900887),(81,136904634491092),(83,1153061707843068079),(89,1243008891927830546),(96,116558635663509),(104,17114800281),(105,104465886863513),(106,64986552030362042941857945),(108,4058747620857750151209),(109,878301993499820183),(110,963857191877664914),(111,39050514756261587397473790933752791192),(112,963877534856102039),(114,175925887361063),(115,76775645036653104183443577),(117,66526292623430),(119,8781505959233354866731),(122,1878054926186668087),(124,75263528436841001277137032),(125,1148531166355374166),(127,15975290227836303171606),(128,127558852821199),(134,112162736734356),(140,175926021586973),(142,8458074317541219453231778599403524),(144,12545227169837714227229),(145,77078208564475834859372702),(149,127006345191593),(151,1135028614817333413),(156,1540278907021025305),(157,1116992771199557683),(159,544982289659494429),(165,162730741145638),(168,1297054836638056472),(170,110512261275801),(171,41376521710114312966717713053755154584),(172,16980353196),(176,1711436583985127484),(178,102266125508775),(179,8671014676765800259753),(181,1044962122311000235),(186,1139528917520294041),(187,1315075283132653602),(189,1058449278337654947),(191,94569275629730),(194,99135717566478937183559705),(199,10846928735012546469922),(200,1058450378654703779),(204,255045269985431156882185461785),(206,5111736737223203106542903112990818),(210,16712081639),(211,1035923583082487970),(212,1035927981128999074),(213,1035927981531660455),(215,140204444573927),(216,113261375971486),(217,1148554810351902895),(218,118209178296482),(225,129207382008003),(227,8560118013149324796040),(228,1071985919098577069),(232,1071985917487866029),(233,104466155413652),(236,3800421132487614603289),(240,15503868067),(243,2292105426830165765949484571869188),(244,21475344429),(247,97318457401512),(248,918837139931873428),(250,97868414558356),(251,139652205445189),(253,1085496715363328169),(254,72846451646458173576659148),(255,10920936397035444445192),(257,6369414459848786694579663816376346),(258,6288116494234483329109414207963177),(263,1153061707843035311),(265,138555110015096),(267,1612350795918270511),(272,108208158978402740492623910),(276,1441220604396412969),(279,11216124826914795126824),(282,13209003790334295916614),(289,163425616602532670644250787844),(298,138554572603432),(299,3800470677031586553897),(310,990910129816936569),(319,855784545857093782),(323,128655343722554),(328,64684541936387270565503131),(329,13540207406371123019780),(330,927837191354384408),(334,1612350795918204966),(340,138554169589859),(341,138552223965370),(342,1531271707766693965),(343,8670987631525918818479),(344,7527118359970459230364),(345,16913350875),(356,307032101584110996091390001156),(364,76171108344370893684162716),(373,14905252970223303507998),(381,11438116335072815579174),(382,102765483893268071521484837),(383,188180185631299740482142339076),(386,7896062248093343793298),(396,126034132625999394608021571),(398,1085496717980688559),(400,9408767321931125080118),(401,1139529467276443796),(405,544982289659535380),(407,195717969240100),(408,7969952819276588564616),(413,11953868503918762827842),(416,8117540287063797637315),(418,112163609419970),(419,963883583378350274),(420,1080963973643755579),(421,1117005968963780728),(430,9408807855977307422774),(431,12027664488512367419458),(434,71939646596776409353797790),(438,1035945575865442498),(439,121510263562434),(440,1513271052884099148),(444,54500619650197871383622213826284421126),(446,1878054926387961875),(447,3813545860838553627137867842359012137675833348),(449,846774597823266969),(450,103371643980144687702491190),(465,76775645018614514270404668),(469,886468435344656942433586110519),(470,14647124667723489001476),(476,819750801170038951),(477,544992185264070711),(485,14363033683),(487,119860459299015),(492,58639765169768347298898012),(494,1513254010252525640),(502,6937178365188342412731275467743314),(503,140204444393656),(505,188022327418947),(506,14351958748145626693636),(518,76775607935975732257636522),(520,103371644043195086847918162),(526,103366375317668),(527,927846539149631651),(528,9298122893429356421191),(530,1612349146651091011),(533,274854729019061305799199555590),(536,113945058969358580081680425),(540,12618036865012607672345),(541,8671005666813874069666),(542,1148544913002389679),(547,8377598313280522735265044985069572),(548,13691756731),(550,112162736898212),(555,1148554810352115913),(557,139104932667575),(563,139100771614868),(567,129206173786275),(568,873798943896707223),(569,1053955574180593770),(578,230284051237417362433687814148),(579,307037240588836579333829165060),(585,11476992165),(586,207266330951709),(587,1080977171944816752),(592,1711496513744511068),(594,139100973129898),(605,574473699433001613256558190728),(607,16980353213),(608,2072825),(611,4058747620859629420614),(615,139652607156307),(616,119861130461267),(635,12544930002089819013140),(645,1477298332434505745),(655,1747458779705901060),(661,16980345036),(664,927837192025522216),(675,990910679573217433),(683,34156102471260893316792361),(686,1612347497383321641),(696,15168323771),(703,631419243434582421274960904354),(705,1080995317913796767),(707,1144046262788341919),(711,29621892683356498238521369),(719,1153054011731583152),(724,237501088940082),(737,15121510078609214046209153087049875460),(738,1540278907021221913),(742,12544767872495180750921),(743,138554170359898),(749,124808261599429),(751,93699647064350406463643686),(765,14351864145614343290884),(766,14315015698961427202052),(767,14499438098204019703812),(768,14499483139698522718212),(769,14647012050793696116740),(770,14794631044877875544068),(771,21475344401),(772,544986138151632969),(773,1153054009718202543),(774,4058747620859629445193),(776,3547457),(777,227055728476210),(779,3252489),(780,66527836299302),(781,579387977797812130688010534940),(782,14610163604140780027908),(783,129660910084843282132140099),(784,14942204997467551956996),(785,231453774987314),(786,14351918195407746891782),(787,463921344993206345),(788,14610172612439680614406),(789,235302065684530),(790,1058456975925788847),(791,3514711),(793,3252501),(796,3514649),(797,3547417),(800,3514715),(801,3547451),(805,3252517),(806,3252519),(807,17181909145),(808,3449129),(809,3481897),(811,3186987),(814,3383643),(815,100616321048724),(817,544992185599803465),(820,3547447),(821,3416379),(823,3416411),(824,130857655820451),(825,12544767872495180750916),(826,106663500726289),(827,8117540287063797637321),(829,132507124834480),(830,8634112169872106864802),(831,229254751731762),(833,873800593164091450),(834,3252549),(835,3252551),(838,3481929),(839,3514697),(843,138554170064950),(847,140754200223897),(848,16980345019),(850,3615976216347537866802),(851,3615953696698589962265),(857,21475328017),(858,927851486079336520),(859,4464575970687882510377),(860,7969916788280345002120),(864,3416421),(865,3615976216347537866788),(866,12617964804669589348377),(868,12618036865013211799574),(870,1044962122310475815),(871,3187055),(874,1085496716369977517),(876,846779546229661850),(878,3481969),(879,31133455808773400576704534),(880,391858251517845529),(881,1135013769598091388),(882,873798394140835894),(883,954869784503271508),(884,846779545692692634),(885,71032730672951778725888163),(889,544983389372465174),(893,828760199246659732),(894,15705358435),(896,12483518613),(898,136901949841431),(899,1032550203062307902870994173993),(900,544986138285875268),(901,208915598581789),(902,1333127614860410916),(903,3383639),(904,1540278906819960863),(905,76171477256712379035877500),(906,886441239310459122617369034876),(907,1297054836503805975),(908,139100973129882),(912,136901949841574),(913,104466222637210),(914,959377232891216025),(916,170428262178838),(918,959364588507529369),(920,15168348307),(922,69521056876091378421235864),(924,118209782268057),(926,1148520721666203814),(928,68727597662267),(934,129206912049330),(935,15772303523),(937,1035941175671111782),(938,13209012797537443446854),(939,16108044413),(940,970579147049783329211019296774),(942,17047568509),(944,1751954682080706564),(945,569483248557709473859642834972),(947,103366643802266),(948,1153061708514123951),(949,100065961246871),(951,1148521271623344298),(956,139102651064468),(958,1544788553761251383),(960,1153061707843092655),(963,1612349146650828835),(965,103371644043211582744248378),(967,544986138151632916),(969,981897980142665818),(970,1477307135977652241),(971,544983389171138582),(973,11437445230550093021219),(975,131405465313438),(977,13208364209366475661353),(979,1135020367473262716),(981,1153061708111470767),(1061,100616656683156),(1068,139650460467263),(1069,66527030820914),(1070,14462598659850004201478),(1071,959370087072415897),(1072,2089281327771555914135819929124868),(1073,13909205359683929710617),(1075,2809977),(1076,3383607),(1077,1022646675111050293410137563159),(1078,12101964941685715771400),(1079,1541626551262151142884897198227460),(1080,13208377722364716572713),(1081,1878051627853299732),(1082,129208120131762),(1083,104465886994601),(1085,3481959),(1086,3800470670434516787241),(1087,66527030706212),(1088,195726290993188),(1090,1071985917487964323),(1091,1148554810351870127),(1092,828762948696719399),(1094,118211795779737),(1095,3383655),(1096,136905372786904),(1097,136901479940246),(1098,1540287703248683087),(1099,1540287703517159503),(1100,3473529),(1101,2433145),(1102,2695289),(1103,9408924972109151125670),(1104,1441203012076175389),(1105,195719982514212),(1106,13208364209366475857993),(1107,3416405),(1109,3407993),(1110,1616842849465811012),(1111,544986138151632964),(1112,131953878605882),(1113,544969643463589910),(1115,981902380739748003),(1116,3416445),(1117,959382180894810260),(1118,68727597662268),(1119,1153061708514517182),(1120,208915598639163),(1121,136901949841558),(1122,3022969),(1123,2629753),(1124,3088705),(1126,140754200232119),(1127,1153058409979633880),(1128,581897108391433735659549286578),(1130,127005875314838),(1131,8781695141208057634985),(1132,196819494158374),(1134,196819964190790),(1135,23892639749),(1136,66527366266918),(1140,15704498181),(1141,544982289659494420),(1143,544996034964021289),(1144,77380144830941916288123055),(1145,1441220604195168304),(1146,927843789497942074),(1148,1540287703248683081),(1149,16980517084),(1150,1396163717200535577),(1151,1761454),(1152,1477228511432826888),(1153,136901815623844),(1154,8670987639222433054882),(1155,14832804012),(1157,1071983718196240547),(1158,544989436820758578),(1159,1531274456680013844),(1161,1531274456680013892),(1162,1531274456680013897),(1163,1531274456948449353),(1164,66526292647958),(1165,140200014897321),(1166,544986138285875220),(1167,3088727),(1168,74961259975859206551306404),(1169,819742003801809045),(1170,1612349146651091017),(1171,7969952807728964640904),(1172,544986138554310729),(1173,1396149973305188390),(1174,1477227412391010374),(1175,120960574963865),(1176,124258908332215),(1177,119988322814695694584037380),(1178,441400597741617202),(1179,616564567463073759923684302996),(1181,1080977171944816765),(1182,77380661380308926557708457),(1183,1153061708514156719),(1184,140754200436905),(1185,1711499812279394396),(1186,170428262178854),(1187,74960116232682942630133908),(1188,968391031027605652),(1192,103366375350441),(1193,131955623436372),(1196,11437373169107428753433),(1198,140204444549336),(1199,188022595969094),(1200,1071985919434211494),(1201,1396176911071592495),(1202,1071985919098740941),(1203,963886874597425235),(1205,8892375589155761365145),(1206,129208120205519),(1207,8781690634858913194150),(1209,1531273906789957709),(1211,1396172513293557801),(1212,2097405),(1213,3800443657084633423922),(1214,963883581633183830),(1215,1076489519061254295),(1216,1441214007326769193),(1217,1657386792661942313),(1218,7932955736791659724953),(1219,1261054626854281224),(1220,1153058409375523029),(1221,140754200363191),(1222,51509674140279809521464314400583319556),(1223,1085496718383702214),(1226,139651802579102),(1227,188022327517206),(1228,2072817),(1229,1333126515751460900),(1230,162730472669201),(1231,16980582613),(1232,65969227092849154427487842011113897988),(1233,529889116310761553898064273463),(1234,8781690634858913095846),(1235,1540292101295194191),(1236,14315236392935354400772),(1237,140204444623017),(1238,9298194960917522522197),(1239,8781690634857772146863),(1240,129206710657187),(1241,12101392913613734617113),(1242,1022421581300023446),(1243,129206710624419),(1244,1441214007326769199),(1245,72846340749794557503545480),(1246,140204713033918),(1248,8117535783464169840788),(1249,990910129817362633),(1250,1531274456948449348),(1251,8781708649257690824860),(1252,13624737989),(1253,1612349146650714147),(1255,1333126515751460872),(1256,1878059875398467634),(1257,120960709206164),(1259,202317723713553),(1261,117661368910023),(1264,1342130966160039973),(1265,1558296054712672282),(1266,180333329285137),(1267,17047716074),(1268,8892389116999288766630),(1270,8855473093253559672903),(1273,9445723876418527658136),(1274,17181941973),(1275,117570913933355202111471622),(1279,1143997874074738711),(1280,170980635459634),(1281,17047617770),(1283,3615931166055800913942),(1284,1071985919098609839),(1288,1724175665335251888982071854546948),(1290,17047617661),(1291,17047716080),(1292,141304291860720),(1294,1878051627853299762),(1295,544989437089210418),(1297,16913400042),(1298,66524614721568),(1299,9408897926320587399322),(1300,1144045709810909342),(1301,846774597823176852),(1302,8670825501388973662362),(1304,1531292598890307604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462923,get4 s2462923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c2f584770bad 0x12ac3c9800308f6 0x2654006800f0016 0xc24d86e68007) (w 0xe006800b001e 0xe00180271329 0x8bc07282010a09 0xc5423440e58612)) (q (w 0x19fc11e85fb0253 0x19bc0bb83ad10fe 0x1e6a09ac4df0c96 0x1a0c19081350476) (w 0x137c07282c30ba6 0x11cc32d805b0ea6 0x152430e85fd0c02 0x6c42a881e90a8a))) (q (q (w 0xec33a804d0056 0x1bd443d86ef035a 0x1be430886ed10d2 0x1254005800d001e) (w 0x16d44ca84ab0f26 0xd41a580030f4e 0x219c364400380be 0x17ec01681fe80bf)) (q (w 0xeac06580cd0066 0x14244e5870f0ca6 0x9e413a813709d2 0x1bd443d85050b4a) (w 0xb637688690312 0x225c21889a10c51 0xb9c17482390e1e 0x1bb443481891256)))) (q (q (q (w 0x19d4026802b01f6 0x12ac3c980030a62 0x1a0c01a834b0b6a 0x396007800b001a) (w 0x3401a83d90695 0x189209ac00f0016 0x8942fe8295029a 0xc241858229051a)) (q (w 0xc1412282db006e 0x4d423f84810586 0x1b94258897d112e 0xac0d8868301ca) (w 0x340058675009a 0x1e4c0018531001e 0x1844376870f0956 0xd41a585b50df2))) (q (q (w 0x156c4fb85fc806f 0x225c016854f1302 0x12c42f8897d002e 0xac45e847f0902) (w 0x340058675009a 0x1c3c2558793001e 0x16d437c86110dda 0xd41a580370642)) (q (w 0x125a016c0030a62 0x194c0db822d0be2 0xd41a585b50dea 0x39600185310312) (w 0x3940b882471241 0xc01a802d057a 0xb601b832104de 0x17ac01384bf0bb1))))) (q (q (q (q (w 0x11ec27d841281cb 0xde1908036826b 0x1124047859f1275 0x155401689210596) (w 0x9bc11c87a30d06 0x5c409a86e7006e 0x8dc0018531114e 0x1e4c07287a70cfe)) (q (w 0x2c01a84df0956 0x157a016c00f001a 0x23641e483130526 0x1e8c11e823b0046) (w 0x152401b84df0312 0x21ec01685451146 0x14c4026802b0ca6 0x1e9c33f86c10006))) (q (q (w 0x3400584df01ca 0xd41a58899001e 0xc1f880fa8007 0xd41a585bb0dde) (w 0xe4ca84ab0f26 0x11ca015c03f06f1 0xc3a9805b0a8a 0x34007800b0076)) (q (w 0x1b9a016c1b1132a 0x175c4fa8477122e 0x229c01686e30bd2 0x227c35a85bb0dde) (w 0x1d4c0d880350696 0x3c005803b0006 0x26542558793001a 0xb42a08016805b)))) (q (q (q (w 0x6c44ca805b08e6 0x2c01d80030ea6 0x1442001c00d001e 0x1c8a005c05d064a) (w 0x91c08786d90606 0x127c27983a0801b 0x12d401385390a76 0x17640f9848d0aca)) (q (w 0xa007c5d702b2 0x12d4001401785f2 0x2f422a8322804f 0xde1468984805b) (w 0xee3f982390fbd 0x20f43f388ef0fa5 0x1f8c47e87ba809b 0x13b44f4408f8fee))) (q (q (w 0x4d60cd851b01f7 0x166a0a3c4ad079d 0x263a0cfc51b0ac6 0x16641da8147828e) (w 0x146c2b184ed0a6e 0x6c408080028363 0x146c276819f0462 0x146c27681fc8203)) (q (w 0x8c4001896d00c2 0x67c0a38536833f 0x146c2b184ed00c2 0x117c4ff8796828f) (w 0x20b41a383f1071a 0x143403e81b5069a 0x70429b83b70732 0x4d43f6851b032a)))))) (q (q (q (q (q (w 0x271c41c80650462 0x8cc2b184ed028e 0x158c276851b0a1e 0x4d44b28002826b) (w 0x158c276814700ca 0x4d62cb82310466 0x16720a3c47b0ce5 0x4d428d856309aa)) (q (w 0xa080c8550202 0x1d603a807900ee 0xe1a03bc40b0812 0x109a03cc36f0996) (w 0x1ba209ac0bf093a 0x25dc400419583be 0x67e42187ed0fae 0xa0d8c9ed11b1))) (q (q (w 0xbcc00141b7898a 0x50418141c185ea 0xd20e2c2b9056a 0xd625a84b71236) (w 0x153450882ff09f9 0x57c26f847908fa 0x78e1768a2c8397 0x97c21383bd0851)) (q (w 0xa0f9c5ab0892 0x101403a41fd8292 0x12e408741ff880e 0xa106c0a1024a) (w 0xae40e281410986 0x130c1814229856a 0x28415b81fd00fa 0x7fc2d884f300ea)))) (q (q (q (w 0x8a424981df04d6 0xa03ec247051e 0xad415c8141041a 0x1f413282670926) (w 0x129c006407d848e 0xbcc03d80a1024a 0x1b640ee82b505da 0xe840e8400d848e)) (q (w 0x5fc27980df00c6 0x91c4d885b1087e 0x16ac29c407b80fe 0x74401c83a081bf) (w 0x5fc279844500c6 0x37c4d885b100f6 0x1dac006826b04ce 0x1b6415a82ed043e))) (q (q (w 0x1f4123807f03ba 0xe62bb896e801b 0x1ee11c8a011255 0xa03ec2470571) (w 0x136a03fc5670ad2 0x37e2ca8593027a 0x17600a84f100b9 0x2412092c4b70005)) (q (w 0x14ba09ec015064e 0x4920e8c98b08b6 0xa341334125896a 0x92c03a40bb8176) (w 0xd40e841fd8492 0x19fc0af8506806b 0x15143e841d189d6 0x87e267881e841b))))) (q (q (q (q (w 0x1d2012c0250249 0x1da400b40ab8156 0x1f82012c4b5004a 0x20ba114c7df07e2) (w 0x1f3c3dc87e10332 0x169c2d183f1100a 0x8c63b48124845f 0x206440b85570fb9)) (q (w 0xa124c81b0f96 0x18da125c57b0afa 0x9d64c3847d10e6 0x113c2a384d9124d) (w 0xc5443742798536 0xa4e2358469022a 0x1a7a14ac0bd0cbd 0x12c07c83fb04f2))) (q (q (w 0xc2bb83648097 0x3ae1f480ea81f3 0x205a07cc16701f1 0x1d3403a4279935a) (w 0x15f409242b78e62 0x9a168c5ef0bca 0x1fca173c2f505e6 0x1f7c41588231346)) (q (w 0xbe401342e9904e 0x32c3d940278f56 0x10441c2843511f2 0xc0e067899685eb) (w 0x372182c4b110ad 0x4408740dd8022 0x4e009810e8023 0x1d2049c09300e9)))) (q (q (q (w 0x94403a40a5814a 0x2860508074821f 0x1d2128c40100e9 0x42c03a40a98152) (w 0x2d605a80748217 0x1d205bc0b700e9 0x41c03a40d781ae 0x1d605c8074820f)) (q (w 0x94205cc24f021d 0x91401b410f87fe 0x78e12681e2806f 0x35205dc2450175) (w 0x2e446840d5849e 0xbd621782f484a3 0xa4a13ac0b104e9 0x179c2f24293803a))) (q (q (w 0xc5e3d581248627 0x47451843218bd6 0x2c43c7411d914e 0x130c26288f48647) (w 0x40c0368392864f 0xfac2358469012e 0x1ce40cb81b480db 0x40e293893c812f)) (q (w 0x1e2c1c7862d064d 0x19742b285e508d2 0x151434e87f90e1e 0x1fbc19b83eb0826) (w 0x26643ff847b0bda 0x65e05187f50fe2 0xc9e45884c10ffd 0x179c4bc4197832e))))))) (q (q (q (q (q (q (w 0x17bc00388b0866b 0x200419a87ff032e 0x225c0648378832f 0xfc434586a9086e) (w 0x344400433586ae 0x267c45887fe8697 0x7643ec4355832e 0x49422b88870fde)) (q (w 0x1fdc25887f306aa 0x1ec440087c9032e 0xa641f7434b8696 0x65e0cb88010696) (w 0xcd21a5c02705a1 0x7f42d843358aba 0xd963a7807486ab 0x3721b7c3fb10e9))) (q (q (w 0x114c44840dd828a 0x65e0d2819686eb 0x9c2f24327864e 0xde61de8344804f) (w 0x20221c2c5450f79 0x151440c43938a8a 0xeae2a288248753 0xed62a285530c35)) (q (w 0x48a08ec47b0239 0x22fc2cc82f9079a 0x145c2f6820f0ad6 0x83e2a2883a8247) (w 0x279a1dbc47b1251 0xf362e887570ad6 0xed21e7c2f913cd 0x26ba112c309044a)))) (q (q (q (w 0x144a1dac1a3136a 0x6d20cdc51b0336 0x35c2778515135e 0x23fa0dac3cd1216) (w 0x6d61e681b5076a 0x12bc33d82110005 0x14520a4c149087e 0x242c06b827d09de)) (q (w 0x242c0ff81b50292 0x279a0a4c757079a 0xa0dac5d105ee 0xdac2e881b5079e) (w 0xecc11241b58292 0x22e425084950ba6 0x89637c86110dde 0x279c137843d06b9))) (q (q (w 0x5241b480b9036a 0x17c445f41498ba2 0x174c18541b58eae 0x184421a84a10266) (w 0x1bb437c88b90e1e 0x8342dd82250dde 0xf540cd422587e2 0xf040918213044a)) (q (w 0xbe417b82f10006 0x12ac2e781b505b6 0xeac1e687570ba2 0x48e2e889e70292) (w 0x4920a4c4950b79 0xeaa0cdc5f1127e 0xc2c38b80cb0962 0x21a425085d30e52))))) (q (q (q (q (w 0x16dc37786ed1172 0x181c0f486010c8e 0x66c14388e90aa2 0x1a5c46387570292) (w 0xb742e889e70246 0x1d5c4f3819b050e 0x48e2e881230d2e 0x174409181a50425)) (q (w 0x52610781238eae 0x5220dac4c3036d 0x28c2e7847b0c4e 0x17e446684530752) (w 0x6de09187570ba2 0x17443ab89ab13cd 0x7643278384841f 0x1d5c2fc820f041a))) (q (q (w 0x17440db86970292 0x76615985ce836f 0x1a8c2fd868d0309 0x1a94209823b047a) (w 0x6e600481b8830b 0xeac106c4b113cd 0x217a0dbc5d1036e 0x1744106420f851a)) (q (w 0xeac1f881d8841b 0x82428141d98ba2 0x8340ec42258a0e 0x12c433183aa83b3) (w 0x17440db82130292 0x3da0ecc75d03b2 0xe3418d80b508e2 0x71c1f2845f12d6)))) (q (q (q (w 0x24f4092420d808e 0x15cc30585e484fb 0x7641c983e5024a 0x17444f387570be2) (w 0x661f8801883b3 0xa1e01f86c70669 0xace22e852912b9 0x29e2f780a70249)) (q (w 0x112c17cc5411049 0x6dc415431b85a2 0xc6c4138999036f 0xb44225845d1006) (w 0xcd63c081248637 0x6cc092435d8bde 0xa1c45385cc8367 0x1d443f087dd08f6))) (q (q (w 0x1fac3ed87af0efe 0x18bc17a42879332 0xa1c11c83698c56 0x13fc19383cb0956) (w 0x13fc1b4428789ce 0x8e44d587c686d3 0xf2c1438369064e 0x9140ab428789ce)) (q (w 0x4920abc7350e42 0xa3c0ab85251376 0x1174230804508a6 0x114c230845d050e) (w 0x11627f831b0896 0x21020abc5ef117d 0x55c16889990292 0x7644244045808a)))))) (q (q (q (q (q (w 0x1161688999008a 0x288c18985550c19 0xb44422831b09ce 0x117440584531036) (w 0x52419a883c8293 0x1a9a022c5ef008a 0x1c843f141498dfa 0xc4c092821d0292)) (q (w 0xf2c23088410f76 0xc6c168844b08a6 0x175a0a4c35d064e 0x1faa0abc5ef0992) (w 0x18bc11c84370e0a 0x1b1c36589d106ae 0x55c38a8849101e 0xf2c22e835d0292))) (q (q (w 0xc6c168844b08a6 0x5260228589064e 0x230c03981bf013d 0x1c844c5828f048a) (w 0x5242a1804480e7 0x11447e87e4808b 0xc6c039832705a2 0x19842f7845308c2)) (q (w 0x11840a482d1070a 0x206423d891480e7 0x229c02288311012 0x114c22e84ab00e6) (w 0x1160a4831b05a2 0x4c00880a90cf9 0x91c15d82b5024e 0x6cc2c181250432)))) (q (q (q (w 0xb4402280a70bca 0x209a008c5ef0956 0xb9c008404587da 0x11426f877c80e7) (w 0x3d2022c83d0fce 0xc9c22584530796 0xdda04fc6a900e6 0xcdc1ab89250b16)) (q (w 0x27c3ee87db014f 0x1174355868d10f6 0x11417a84df08a6 0x114c230845d0796) (w 0x11603983270896 0x19cc23b85d704f1 0x23a054c817114e 0x205c19b80a90cc2))) (q (q (w 0x17bc2558045100e 0x1cc229845d08c2 0x1aa417a40458896 0x205c19b80a9011f) (w 0x2a61e584ab100e 0x1f6a047c3cb011d 0x27c17a40f581ea 0x17bc05484df0796)) (q (w 0x112c229846108ba 0x1fac19b8146813f 0x3d404f87dd0fc2 0x2a426f808f114e) (w 0x17bc25580451332 0x114c1e5845d08c2 0x1162258073064e 0x114047c2f70249))))) (q (q (q (q (w 0x266401a40118022 0x17bc1a581b70bde 0x112c008845d1006 0x208c23d897a806b) (w 0x130441540458076 0x117440183cb008a 0x114c40984ab1042 0x112c0088073006a)) (q (w 0x6bc0d28a228023 0x1792008c4c10022 0xfc4370403585ce 0xfc426f8256808b) (w 0x20cc3f387d3107a 0xc9c2e882e90a92 0x267c12440738956 0x1ef442483f10b8a))) (q (q (w 0x18bc4388831104a 0x814332866710f6 0x27e19382390956 0x1eb43e683f10b1d) (w 0x34425580a98f9e 0x17bc00885cb0532 0x16ac0b7810e828f 0xe04216842304b2)) (q (w 0x24441b41498996 0x18bc260882b0f86 0x12ac0a382050cce 0x344258807305b6) (w 0x172c14c80070a3a 0x8e400888cd12ba 0x137c2f78035064e 0x51c2608840828f)))) (q (q (q (w 0x1c28e84b100e6 0x23344ae85cb0532 0x51e2f780350022 0x1cc0a384c10fd5) (w 0xa64003851d0962 0x44466895d0b96 0x27a0a3c5ef006a 0x1f5442787eb05ba)) (q (w 0x51c16883131082 0x1c28e84b100e6 0x23340688035064e 0x442e5829912ba) (w 0x3f40dc40078bde 0xa941fb83f9007e 0x1e343ad87b70aa2 0x19ac32988211006))) (q (q (w 0x95c3308665045e 0x13fc11c8189040a 0x2a416182dd09be 0x14bc4cc82dd033a) (w 0xc9c11c84ff09be 0x208c02287ba813f 0x11619384ab105e 0x27c02281af0245)) (q (w 0x25742e582990956 0xd4466800701a2 0x20da054c5ef0022 0x13444cf882b07e2) (w 0x1b843e141238956 0x17bc01a83270982 0x2a606880a90246 0x69405482f9104d)))))))) (q (q (q (q (q (q (q (w 0x12ac04f8045035e 0x25742e58299000e 0xd400880d1119a 0x1a641b840458bde) (w 0x24041bd85ff078a 0x8fc355868d0aa2 0x24d421984c70482 0x1f8c2c484df06ae)) (q (w 0xd419381af0a5e 0x8a43a8871d12ba 0x172c14c87c7007e 0x3443d780070fb6) (w 0x13043f584ab0fbe 0x1142f78011119a 0x11426087eb03b2 0x12c42f78011119a))) (q (q (w 0x1f5426f80d8800f 0x27ca022c7eb1082 0x97416689070292 0x34412382b50596) (w 0x17bc00885cb12ba 0x49410c821d0bc6 0xdb403c409f800e 0x23400983e109b6)) (q (w 0xad415d8449059a 0x27c0688071048e 0x12d425b84b10956 0x49410c85810bc6) (w 0x17bc00885cb000e 0x1cc260804480e3 0x15cc2588555119a 0xacc00381250b02)))) (q (q (q (w 0x1c419385ef0022 0x1c62c08124808b 0x1c29785730249 0x172c14c895d008a) (w 0x1c03885ef0022 0x462ad8758800f 0x7fa022c0d5012d 0xa038c5710ce2)) (q (w 0x1ce2bc85770966 0x248c06d83450851 0xfec225843f0966 0xfec225893680f3) (w 0x5ac0f7859c811b 0x27e0b888a2812f 0x3fa054c52111ad 0xbf427e40d18192))) (q (q (w 0x10a206ac6c1114e 0x25643f640d986f2 0x1d413340db905a 0xbbc176800281ff) (w 0x1d41354123856a 0x51e12384f503e6 0x285a0a4c49913e5 0xa429181578982)) (q (w 0xa42fc8a188053 0x5ae27685708053 0x5be2a484c110ad 0x1abc2d2866901b5) (w 0xd5c0c486c50dbe 0x36e41687ed0196 0x36c2d185a70331 0x214206dc7ed105a))))) (q (q (q (q (w 0x1b0a0ccc16f034a 0x1cd40fb817109be 0x36c41c847b051e 0x1f140cc88430146) (w 0x1f5c22584610796 0x266442b80291022 0x66640f816f10a2 0xd5c0fb88ad0ea9)) (q (w 0xa44088843105a 0x28c41c847b043e 0x233440f899910ae 0x5bc42885f90332) (w 0x6142a889a8833b 0x7dc01f84df04ea 0x1fb40ce869f0f8a 0x1ea43a38773119a))) (q (q (w 0x17e401488110fae 0x11ec10f88430332 0x266442b80a31072 0x233c40f816f10a2) (w 0x5bc42885f90332 0x5261f181488147 0x97c0cb800d03b1 0x1e41a6808d10fa)) (q (w 0x172c09a84df0292 0x1f1406d898907f6 0x210c46687ed0096 0x215c051837508a6) (w 0x5bc42889990bf2 0x363eb80291022 0x192014c0970a71 0x10a2025c1f9025a)))) (q (q (q (w 0x4a43014079816e 0x8fc309408d8c3a 0x11a2051c4e5012f 0x1d205bc35f078e) (w 0x91413480db8e9a 0x1c3d4412982fa 0x16fa0a4c7a1025b 0x17e44a0416f90c6)) (q (w 0x19da006c00d02ae 0x18820abc065120e 0x6162ea82c70aa2 0x614240847f0c41) (w 0x65e44e837a830b 0x13b428a897f0509 0x105c1f385b08333 0x2f43c484fb033b))) (q (q (w 0x229c31c80f30eee 0x2142dd86ef0dee 0x2b44ce808309da 0xfac0e18790834b) (w 0x13ec20d841708ee 0x3cc3bb80bd0f12 0x1bbc37b88a70c72 0x2b404180850b76)) (q (w 0x6964ce81a503fa 0x1aca0d7c33f0851 0x14520d9c5b71192 0x2242b1851910da) (w 0x1ea20dbc4ed0106 0x6e60fe836100b6 0x9ac0dfc2bd0365 0x1a340db85330372)))))) (q (q (q (q (q (w 0x5c40d285bb0dea 0x20c0dd899d0302 0x194c2d981ad010e 0xc1a0d2c5b70dea) (w 0xd341bd86910c22 0xaf416d81450332 0x240c390828f1126 0x20c0428089048a)) (q (w 0xcdc0ce4145810e 0x3cc3bb80bd0f12 0x1a2c34888a70c76 0x6660568083010a) (w 0x13b40cc84fb13c9 0x15243d241998f0a 0xcdc3c489f5033b 0xc1a0dbc78513ca))) (q (q (w 0x18ec30880f104e6 0x17043bb81b70d22 0x2140cc82690536 0x145c3ce80870106) (w 0x1e140b881450efe 0xb7418341998a3a 0x1a443088087010a 0x114c21441b7857a)) (q (w 0x279419683370f12 0x91c12d8783036e 0x1dfc15e81990b5e 0x14743c28171028a) (w 0x1e942fa85d8828b 0x51428b879d0a92 0x21c04181bb133a 0x275a0a2c1a50f42)))) (q (q (q (w 0xdec1a685150aaa 0x1954328868f0db6 0x13b40418089028a 0x14743c285170f3a) (w 0x6720a2c1a50f42 0x279419b8789133e 0x6040dd86550d1e 0x1e740438083028a)) (q (w 0x1e8428e87850a2e 0x22744f24145834a 0x3ea0ccc785066e 0x1bd432981bb0302) (w 0x1b340dd41a58b6e 0x1bd436e865313ae 0x13b404380830b6e 0x6de4cc879d028a))) (q (q (w 0x6de0db84c10f41 0x1e8404181450349 0x1e720a2c087025a 0x6dc3d281450a92) (w 0x3c606580f0828b 0x1e720d2c0f30eed 0x15143d289990a82 0x1a402780670c36)) (q (w 0x514028806b00a6 0x6de19f8422828b 0x6920dcc1890efd 0x9ac13280ad051a) (w 0x6cc37b82bd0c72 0x1e8404180850b6e 0x26740b88245025a 0x4b444d87a0834b))))) (q (q (q (q (w 0x6ec0d281b8825b 0x1d8c0438083025a 0x1ac0278053028a 0x4b6033806900a2) (w 0x2f4396817d1175 0xe1c1a686f2828b 0x30c23883e1067a 0x11c0aa80f700ca)) (q (w 0x5560be817908be 0x197a0ccc1990f11 0x1143c6819902aa 0x5563c4812d0ef6) (w 0xf842a4852b0f49 0x11c106838d0f3a 0x696096877b08be 0x1e943d483210f31))) (q (q (w 0x149c3ce85490a82 0x243c23b81a50367 0x23ac377832d114e 0x1e343c483e90b6a) (w 0x5140aa80ad008a 0x664096877b048a 0x4b43bd8245028a 0x1cb40bc810e808b)) (q (w 0xc7c1928388834b 0x6cc02381c7016a 0x6940aa819908be 0x4b43bd8245008a) (w 0x2244628590808b 0x6940a240b5810e 0x2b40df8266828b 0x16fc37b863901e6)))) (q (q (q (w 0x1dec1458083010a 0x1143bb8245025a 0x116096877b0516 0x1dfc041808501e1) (w 0x231c3034085808a 0x16442aa803481e3 0x1e0c3d486dd0bd6 0x3c42db82dd0dea)) (q (w 0x1143bf80870112 0x3c63ce8035833a 0x5563c1819b0f51 0x1143bf808711e6) (w 0x17dc13e4087918e 0x149c1f280870f4a 0x1ea4078812d0ef6 0x14442778078810f))) (q (q (w 0x13b43cc407980ba 0x2d42aa85410a2a 0x115403c851b0f3a 0x214196834d0eee) (w 0x18e44f2879506f6 0x16e437a86f70d1a 0x1dec04180890332 0x21c3c2842f025a)) (q (w 0x146c05a879c80f3 0xd3428a85110aaa 0x1e42d5812d0ef6 0x2e2d5800a80f3) (w 0x20c0448079032d 0x142a03cc0870f0a 0x10bc03c8763113a 0x19c029804f00a2))))))) (q (q (q (q (q (q (w 0x21c3c2806b00d2 0x1e3425887a8809f 0x25140aa404f809e 0x13c0c080450efe) (w 0x1e742db86ed10d2 0x22fa01ac149006a 0x11628c88f10422 0xba027c23b1265)) (q (w 0x3da017c5bb123e 0x54c0fe824501c2 0x1c940a28047052e 0x1c3b94051817a) (w 0x19e258877280a7 0xfc4029802f0ed9 0x12ac3af80670eb6 0xe3c29d402f8ee6))) (q (q (w 0x116405e81ae80a7 0x3e2033c1fd0b5e 0x1fc2034c52109da 0x1ae3fe87f301d6) (w 0x274a03cc13b0ff9 0x15940134083920e 0xa1406e8280804f 0x21e0178242810b)) (q (w 0xc2044c03510c1 0xd42fe4031806a 0x37601a8600816b 0x15a070c0350c39) (w 0xd43024057806a 0xbc01a806e81e3 0xd4017862480df 0xbc01a862881ef)))) (q (q (q (w 0xbc01a885c81f3 0x4ee01785fa825b 0x17fa0a4c02f0c05 0xd42424153805e) (w 0xce01a803282ab 0x2601780350011 0xb220cbc02f0759 0xbc3b04199806a)) (q (w 0xbc01a85c2833b 0x6ce01a8486835f 0x79a0dcc02f088d 0xfd20ddc02f006a) (w 0xd44c641bf805e 0xbc01a837e8387 0x79e01a82fe838f 0xae01780350055))) (q (q (w 0x7be01780351421 0x81601a802f0855 0x72a106c0350a3d 0xa4a0e5c02f006a) (w 0x4210cc02f006a 0x472008c02f006a 0xd4046411d806a 0xd40c2408d805e)) (q (w 0xbe017804e806b 0x13e41788f91009 0x21ec0c2c86b086d 0x87e376870f0dea) (w 0x8be42a86191085 0x14f2121c4490db1 0x1164216424989ea 0x96e1a689b284b3))))) (q (q (q (q (w 0x69200bc2f7002d 0x1d421341a58b5e 0x83e122820e84bb 0x2702134c1791095) (w 0x93c042427387f6 0x36e3a780da810b 0x169c447870f0309 0x3e4326818e830b)) (q (w 0x93e003800c831f 0x20d213ac549106d 0x109a13cc24f0b6a 0x162c496427d8b56) (w 0x58e0b181a6850f 0x10b20d3c2150771 0x15c34d428f920e 0x11e4489429387ba))) (q (q (w 0x87433842998672 0x9da0d4c1a90356 0xb1c4504095812a 0xa0410a81248357) (w 0x914146876f05e2 0x9de0c488b2843b 0xa8c23481cd00a5 0x16a431586430c82)) (q (w 0xa06122887480a7 0x63a003c0070fd9 0x63e26f88d9044a 0x1fa20fec1fd056d) (w 0xbaa003c0070b6e 0x43c12e429b80de 0xace2b1859c84bb 0x14e42c383d30f3d)))) (q (q (q (w 0x94c37542b58a7a 0x105c09f80b284a7 0xaee06789188167 0x15d429c81dd0249) (w 0xd0412e42c989da 0x154406e42d1821e 0x87e10f85ba81bb 0x15f441885411065)) (q (w 0xb9e41c81250ae6 0x2892174c1251071 0x20dc161849502a2 0x60c09d86451332) (w 0x33c47e89450e5e 0x1bb44348729019a 0x60e12788350fea 0x62c0df83c50081))) (q (q (w 0x13c49283570386 0x60c3e7851b105e 0x251447e83f30b36 0x1a3443d88690e1e) (w 0xdcc2dd86f50dda 0x8e410882db0e5e 0xbcc3fa82f70fc2 0x20e42f084b11042)) (q (w 0x93c41a82e705d2 0x1f3c35b882e8083 0x20141f28103008a 0x1f843fa82390082) (w 0x20e42f082f705e6 0xba416d824f106a 0x15244bc88368083 0xf9c01684d08307)))))) (q (q (q (q (q (w 0x20cc2f08182837f 0x3ba020c8390082 0x251447982a30302 0x20e2077c2390586) (w 0xb9c4de41838962 0x20cc13a88390082 0x9401385ce8387 0x3ba012c1c30be2)) (q (w 0x21a4377866b05ba 0x3be37c86110dda 0x3bc108c19b0fe9 0x49402082e70b7a) (w 0x70c41a80250fc2 0x251410840ef849e 0x62413c86ed10d2 0x40c02287cf105e))) (q (q (w 0x70c2f8812507ca 0x1ee2022c0250fc2 0x20bc0278439037e 0x70c2f88041117e) (w 0x11440280250fc2 0x20da012c1831042 0x1bb4387802501de 0x9612788350b72)) (q (w 0x10608781b704b9 0x265a012c0251071 0x9040a44045826e 0x53406380ec809f) (w 0x5f40ac86a0818f 0x40e0eb815881df 0x6840ef80390245 0x914276816b03fe)))) (q (q (q (w 0x4de0ee81b48073 0x2ca0acc0bd1455 0x5ae07081ef0c66 0x91400280bb0561) (w 0x25604c80948177 0x14e40e283d30245 0x215204cc2af0a7a 0x13d4129400d801a)) (q (w 0x6d61258a288307 0x281a0dbc4ab0049 0x107c14441bf8472 0x7ca0b6c24d02da) (w 0xa2410a81230882 0x41c00182ed0506 0x24c4126816d0156 0x1124097410787f6))) (q (q (w 0xef40ac872d02ea 0x2c40f74123911a 0x288a097c413082a 0x17c401341598336) (w 0x1c3c47c803a804f 0x1bbc376867f01ea 0x9c436487ee82db 0x184c2ef803b0472)) (q (w 0x1f020bac8690e1e 0x16dc03c88290b1e 0x93c26f81750dda 0x19ac23282a482eb) (w 0x16ec16186ef117a 0xfc4414882b0fe6 0x5b20e1c24f0b4e 0x5d43ec800709be))))) (q (q (q (q (w 0x5b42dd40078386 0x1fa411487d909be 0xd5c10f416d849e 0xee01d885a82eb) (w 0x5d43f780f51155 0x24bc1e5403b8076 0x1c26f803b07ce 0x278419740f582da)) (q (w 0xc1a0e1c6570276 0x191405a815103ca 0xa8c15280fd0386 0x19e435f866d0aa2) (w 0x6340c580cf019a 0x6fc33f86130c46 0xfc416184df00f6 0x20a440687fd10a6))) (q (q (w 0x5b407a873f00f2 0x12ac012800701c6 0x137c0294007849e 0x1ff442983f10586) (w 0x14e12780791052 0x20aa03cc4df143d 0x8e403c407b8e82 0xee26f803a819b)) (q (w 0xea03dc0cd00f5 0xee03d87f307e2 0xec3f587410fb1 0x14d4003847700a6) (w 0x1e25884ab004a 0xf942f8860b0249 0x12d40e0800f000e 0x159401385f105b6)))) (q (q (q (w 0x13b45048124800f 0x138c27281c68077 0x1544387867f00a7 0x1bbc37684950aa6) (w 0x210439982db0b7a 0x1fdc3f18239107e 0x9c01d882307e2 0x9400385650962)) (q (w 0x1e0cd824f0956 0x1792007c5f1001d 0x159400780070be2 0x3e112855e800f) (w 0x9e42083bb0fd5 0x97201dc12304d9 0x1ee087807501b2 0x3e1ad800f0849))) (q (q (w 0xcc04482e304f5 0x1c9c384872a8113 0x93c29640cd8042 0x3661278532819f) (w 0x213207ac24f10a5 0x93c4234123849e 0x62e127873e82db 0x24820c6c24f053d)) (q (w 0x93c38941bf849e 0x70e12782128383 0x1aa080c24f0201 0x93c4a3406b849e) (w 0x796127822e838f 0x270a080c0070201 0x13b40b341f38946 0x846228833082cf))))))))) (q (q (q (q (q (q (q (q (w 0x2ea109c4ef1349 0x16d407a40bb851a 0x7c603181f0842b 0x7ba00fc01f03cd) (w 0x16ac09e41e78042 0x14622f8050827b 0x62a0abc45102ad 0x39c00640cd819a)) (q (w 0x136026812281cf 0x1b2013c02701e9 0x74046406d88f6 0x2361fe8024803b) (w 0x920c5c4030049 0xe6c012407780ee 0x87e1cf802483df 0x92114c4b90049))) (q (q (w 0x1224012422f873a 0x93e2458024849b 0x92129c48f0049 0x12a40124271894e) (w 0x9e6256802484eb 0x9213dc4bd0049 0x424012429f872e 0x41608280248213)) (q (w 0x92152c4910049 0x11d4012410b8216 0x4462318110804b 0xe82158c4630749) (w 0x118c45b42dd88c6 0x4e231801285cf 0x342031c0630a55 0x13cc0a340d1829a)))) (q (q (q (w 0x6162d28184828f 0x14a094c28b0251 0x86c01b40538b46 0xebc2c8421b8e72) (w 0x3d4075881c85d3 0x11ec40942eb9056 0x48a177c797117a 0xbac16182ef0a92)) (q (w 0xadc061806b0796 0x15fc14485eb069a 0x1eac4d781dd03b6 0x14e409281a305ee) (w 0x6dc00384ed0aea 0x17c4511406b848a 0x29414241a380d6 0x22fc51140a5810a))) (q (q (w 0x1ae03581a3011e 0x48a0d1c5eb0669 0x1aa0b6c16d0a82 0x1d02035c08f0346) (w 0x1c04012408f88f6 0x4460a181108347 0x50e13d82290005 0x99c135828b0925)) (q (w 0xb3c25287190182 0x7e4025828e8183 0x70c4cc816c8097 0xe2c1eb84ba82db) (w 0x93c12980648387 0x25e04b81b883b7 0x14da0eec5f10461 0x7bc0324229845e))))) (q (q (q (q (w 0x8c629b81c9045f 0x8a2117c22f0a6d 0xa114c4ed0aee 0x13cc29b427b84f2) (w 0x19c4085421f843e 0x7bc29e410b843e 0x13d427980fe850b 0x134c21340ff8b5a)) (q (w 0x53c0dd428f811a 0x137c2ac88a485d7 0xb60d2802c85df 0x694042c1930109) (w 0x9620c9c3fb021e 0x22c00641a58686 0x1d341b2826a8117 0x11043a782d084b3))) (q (q (w 0xb4403242f387f6 0x41c08880aa85eb 0xd9412880d706c6 0x2ae12284430e9a) (w 0x9141fd80db0ef1 0x36e05e81a481af 0x280a083c49b0bb9 0xa3c4fa41119332)) (q (w 0xf4415841a58946 0xb440468015077e 0xd0c228815707c2 0x1425182d705aa) (w 0x200447e882c802b 0x7bc0d181a484a3 0x1425182cf011a 0x1f1412887ec851f)))) (q (q (q (w 0x16fc376886904a3 0x128c167808b05e6 0x3940838111000a 0x1d40f080e68223) (w 0x69414781a3053e 0x1425182cf011a 0x20b41a9895e81cf 0x16fc376870f1022)) (q (w 0xc2c0a682ea8347 0x21443e281a30612 0x18e4308801b01ce 0x22c2df86f70df2) (w 0x41c00283a7057a 0x44406b8a02834b 0x39e073810681af 0x53e07b814f0419))) (q (q (w 0x3f4197804f054d 0x8b40dd8177039e 0x19640a7830f0456 0x1bc07c80a30c92) (w 0xb8416f83f101ee 0x68c4008811105a 0x1bbc33586c10dda 0x1f142df86f90c22)) (q (w 0x1bdc31c801b10a2 0x39c50185350b7e 0xaf404580d7034a 0x41c00283a7059e) (w 0x5a415a401b9332 0x266412f80a50342 0xb4421685ab0e9a 0xd0c2288157002a)))))) (q (q (q (q (q (w 0xb5c16a801b03e6 0x91408380050946 0x57400f40158222 0x5607280148037) (w 0x9240b2805d0745 0x280a027c0d91406 0x272402782950102 0xb44216827d11f6)) (q (w 0xb3c15e8455005a 0x9b406d80bd05aa 0x14251808b002a 0x14f2002c0e5020e) (w 0x1fa00ac9c90bb6 0x94016c10b0212 0xe6429b404f83de 0x81c0f2405d89e6))) (q (q (w 0x2064ed888480df 0x187a045c2df1371 0x3e2052c3590722 0xdc06040d7805e) (w 0x39e23e83228183 0x25ca07ec1331231 0xa4c2c8410787d6 0x42e0dd854d0213)) (q (w 0xa088c0f70419 0x15dc13d414f83c6 0x1d9c001415d8af2 0x9e413a82d3020a) (w 0x41627681c9045e 0x6620b4c14b0331 0xb3c01c41778232 0x4fc02281108073)))) (q (q (q (w 0x207c3a383cb105a 0x57408241a38416 0x5762a68198820b 0x66630484770d41) (w 0x1440f88110796 0x140cc881e834b 0x1440f827107d6 0x2a0ccc811034a)) (q (w 0x1dc0d0826901b2 0x674318400b8502 0x1bbc453885b0166 0x8e447e80950b6a) (w 0x2ce2da86ed10d2 0x5240ce834f0631 0x24140708093071e 0xb9c2a6820d027a))) (q (q (w 0x13b43a3828100c6 0x182423b813f105a 0x28c37788a7020e 0x16d437688010796) (w 0x1fb4005c00b103e 0x20b427b80ad0166 0x1bbc45387470796 0x207c42888110b6a)) (q (w 0x18e400800503ee 0x216c04a819d0419 0x9c41f5832b027e 0x1bb443487470472) (w 0x96c28840958b6a 0x1ce406c87d70f8a 0x21d40ff81a104d2 0x2b42768811048a))))) (q (q (q (q (w 0x2ce13883eb0656 0x280c03180950fda 0x20442da86f50d1a 0x140fb881f10a2) (w 0x832031c1991002 0x9c41f5813f012e 0x1d1c143809586a2 0x29c41684df0dda)) (q (w 0x16d437a868d10f6 0x36404a88dc81b3 0x210c26f80a7105a 0x1a34376874700c6) (w 0x20442da86f510f6 0x140fb881f10a2 0x2a031c1991002 0x1bbc45384f7015a))) (q (q (w 0x7dc42888110b6a 0x280c0598859000a 0x20442da86f50d1a 0x216400281f7103e) (w 0x9c2005c19900c6 0x83409f809587d6 0xbbc05380f7105a 0xb8416f800b1086)) (q (w 0x7dc0cc880100c6 0x1bd443d868d0e8e 0x207c42888110b6a 0x77c206400b800a) (w 0xe42b8807103fe 0xe62768247059e 0x262005c00b0019 0x91c16786a10206)))) (q (q (q (w 0x1c6022812080c7 0xa059c2470181 0xecc489400384ea 0xba408440c18762) (w 0x832081c54d01b3 0x4640ae41098242 0x81411382e30612 0x13fc0828303020e)) (q (w 0x4f615085350ba2 0x5260c283030065 0x1d1c486837d0476 0x156c0aec70f001a) (w 0x1d1c09e884309be 0xc3209ec70f114e 0x11602280fd81fa 0x82409081691301))) (q (q (w 0x8b402282050416 0x41405481070fae 0x14d42e884ff09da 0x1554150800d0e8e) (w 0xb3c077841c820b 0x3dc14d8108820f 0x1f5c116804502d3 0x414421855b020e)) (q (w 0x1d1c4d3813d0fda 0x194c37788a70796 0x1844376870f0dea 0x20b440f85b50df2) (w 0x18a082c2a1001a 0x85c0ae406389da 0x1bbc031884309be 0x16d437686f510f6))))))) (q (q (q (q (q (q (w 0x2144006882d103e 0x1fb209ec0051406 0x1c40b44107820e 0x1f5c116818701b2) (w 0x79444a854d020e 0x41409e80631086 0x1d1c501800b06e6 0x1b7437788a70796)) (q (w 0x1844376870f0dea 0x20b440f85b50df2 0xa84006800510a2 0xaec4b1811080c7) (w 0x21643f681210472 0x1c6400800d0e8e 0x6cc0d782410139 0x3a4199833903ce))) (q (q (w 0x2b43e284f7123a 0x5cc132826b051a 0xc340a582bd02e2 0x273c045899b0242) (w 0xf2c3a382df0412 0x1bd432988a70dda 0x91411686f90c22 0x20b440f85b50dde)) (q (w 0x1b3c084409d801a 0x274102856105c2 0x13fc27680a90fae 0x229c3a385350ba2) (w 0x155437c86110dde 0x1bb438783cb134e 0x34416881f0b6a 0xe1c1ca836c813b)))) (q (q (q (w 0x127c1f0805d077e 0x1f1422f80bb008e 0x68c196820d130e 0x3dc30b81090086) (w 0x229c3a3837301f2 0x184437b86390dde 0xf2c4d385550df2 0x207c2da86ed0e1e)) (q (w 0x210c2ad800d105a 0x2d202ec1ad013a 0xccc04bc339012e 0x7a426f828b01aa) (w 0x1d1c02e82e10242 0x1bbc45386ed0796 0x207c2da86f90c22 0x274421800d105a))) (q (q (w 0x46c48e405d9002 0x2a6160830f022e 0x2a408882e101f9 0x156c02e87d7045a) (w 0x269c038809d1086 0x229c1e587470016 0x1bb438788690dde 0x207c2da86f90c22)) (q (w 0x340028851105a 0x152c085405d9002 0x1fb409082bb00e3 0x276006874710b2) (w 0x117c05d80470d71 0x261c46e87c5069a 0x185c09580431086 0xb7c11680f90fae))))) (q (q (q (q (w 0x484054832d05b6 0x1d1c1b98071027e 0x8b40814043801a 0xa2c04b80d4808f) (w 0x210c26f842503d2 0x48402387d700d2 0x274021813105c2 0xf2c3a3800b06e6)) (q (w 0x21ec36e86ef114e 0x1bdc31c86ed0dea 0x207c2da86f90c22 0x340028851105a) (w 0x280c031805d1002 0x8e4029890c8087 0x1d1c42c87ed0242 0x3aa023c801001a))) (q (q (w 0x225442140538786 0x14c4c187d711aa 0x15342a580c3008e 0x280c02e8043086a) (w 0x1b7437788a70796 0x1844376870f0dea 0x20b440f85b50df2 0x18c006800510a2)) (q (w 0xd9c4d788fe8087 0x280c01c8042808f 0x11ac08a84188073 0x4440a9847d0666) (w 0x1bbc33788a70022 0x1f12008c55907d6 0x9940568297018e 0x1bdc31c80ef08ce)))) (q (q (q (w 0x4cc1864053859e 0x14c3eb822d04ee 0x8dc11d801105ca 0x1844377867f06fa) (w 0x137c1f587470df2 0x16dc37a887b042e 0x210c3f6881f04e2 0x10c00288510072)) (q (w 0xb3c077838280a7 0x8dc0e5812f0f8a 0x1d1c453867f06fa 0x1b042a684df07d6) (w 0x1e8c3c387d70dde 0x21443f6805303ca 0x207c2db86f510f6 0x137c0218271000a))) (q (q (w 0x23fa01cc0391086 0x1401c80b305da 0x13b402340398086 0x14e1b38960808f) (w 0x14a02ec0950cfd 0x137c02e405380e6 0x25140c080531086 0x21a437787ed0472)) (q (w 0x280c02185b70dda 0x2004002881f0016 0x1cc02340538072 0x5342c6830c808f) (w 0xb842db86f90c22 0xdc10d830080bb 0x44098805d0f8a 0x1bbc051867f0482)))))) (q (q (q (q (q (w 0x20043a385b70dda 0x9c41f5855b09be 0xe4002881f10a2 0x10c02980471086) (w 0x362008c00b1406 0x72c11689830786 0x1ce43e2812f08fa 0xfac051867f0482)) (q (w 0x20043a388a70dda 0x153443d88dd09be 0x1bd436e86ef0d82 0x440f282710302) (w 0x207c02980471086 0x16dc42883730072 0x2c5018043000a 0xab41494005801a))) (q (q (w 0x4606080b48017 0x1c3407485010de5 0xc3c0f58151037a 0x3dc3228011057e) (w 0x229c11680a9008a 0x184437a86530dde 0x1bb438788970df2 0x278a008c55b0b72)) (q (w 0xccc0f381af08fa 0x164cc8004806f 0x1c4414d820b00dd 0x1607280048073) (w 0x10e199813b0419 0x2c00f80111305 0x137c02184fd0a9a 0x49400b88768017)))) (q (q (q (w 0x4dc29c4011896a 0x10e1f58966802f 0x11610d81630e71 0x11e28d816711fd) (w 0x21d2029c11d0ddd 0xd1c05c890b00ee 0x215a02ec229043e 0x7ac00d4063800a)) (q (w 0x14c2da401b90fe 0x1a623d80cd00a7 0x13b41f285190051 0x12c441540298ac6) (w 0xa44513406f800a 0x209a039c12505e2 0xa9402740958962 0x25e2a980dc809f))) (q (q (w 0x1f5204ec0050ffd 0x1441540a9800a 0x2e6002880e8167 0x213a05dc0051081) (w 0x1440e40c1800a 0x33600287c2818f 0x1faa06ac00501e9 0x1442440d9800a)) (q (w 0x396002874281bb 0xaaa074c00505f5 0x140e040eb800a 0x3d60028a2281df) (w 0xb6207ec0050429 0x1412a4103800a 0x41e0028234820b 0xaa2084c0050441))))) (q (q (q (q (w 0x14182410b800a 0x45e0028420822b 0x9a090c00502b1 0x9d40a74005800a) (w 0x1422013c279005a 0xac01f8187139e 0xe13c80028057 0x2d40d786570405)) (q (w 0xa52095c47f0902 0x11941534045808a 0x7c11f80a302b6 0x11fc211832d09fa) (w 0xb0c46084770902 0x19ac42184df0aa6 0x1bbc37686c11172 0x200413881ad0b6e))) (q (q (w 0xbd200fc3fb0882 0x4c60be8179120e 0x14ea00fc01f00c5 0xd0c25781d505ba) (w 0xdc40b7881102ae 0x241888075014a 0x5cc0cb867f0482 0x15c196869b1146)) (q (w 0x1fc02c842301c2 0x76423b848108fe 0x137c2a988510e82 0x20043eb87c50a92) (w 0x12cc02282711086 0xfec2208135085e 0x1bbc36088df0dee 0x21a40cf801f0b6e)))) (q (q (q (w 0x18c00f85b70dda 0x11604b812c803f 0x20043a0847b04e1 0x7e031801f103e) (w 0x40a02cc4510081 0x5ec4f984bb0b26 0xf94228815709ea 0x9fa052c92f00b2)) (q (w 0xfc46c87d70302 0x30c052881106ae 0x3cc0768223007a 0x6ac12887c505b6) (w 0x44c24a811f0236 0x2340aa892f04ea 0x21ec23b882d0e8e 0x18e437688690dea))) (q (q (w 0xecc37c86110dee 0x152442888430aa6 0x90409d403d881e 0x28c00780b5007f) (w 0x225c24086d70cfe 0x1d1c01e803507e2 0x1bd443d801f105a 0x1d041d986ed0e1e)) (q (w 0x20042a281d90a92 0x1bbc26f88b90aa6 0x6e201ec8430b6e 0x25c05a86d1001e) (w 0x207c0518483112a 0x15142a9803d0796 0x21ec38783b30a92 0x16dc3a086f50dda)))))))) (q (q (q (q (q (q (w 0x1d1c416880109be 0x7e031801f1086 0x7c01ec00703b1 0x3b602987b4814b) (w 0xd5c44b80190055 0x8e403c806e8057 0x2740db801101b2 0x4605280bb003e)) (q (w 0x36412b83f100dd 0x139c04e81b703ba 0x2a400f800701ba 0x4605280bb0022) (w 0x1e639d80531035 0x225c120800f0275 0x1b5c0cb88270c26 0xd405a80e10962))) (q (q (w 0x1fec26f85530a8a 0x11fc46f870f107a 0x2960db89430902 0x137c11f8a1f0129) (w 0x6dc41e87fb014a 0x22e436086ed003e 0x16dc37a887b0dde 0x3ba04ac5490022)) (q (w 0x12c400f40a5828a 0x228c196804a81bb 0x1bbc0b880eb0d82 0x2942db8295041e) (w 0x117c04a80bb00ce 0x15401b813e8097 0x28c48682410016 0x225c1f884df0532)))) (q (q (q (w 0x19bc36e800b8e1e 0x1bd437686c1114e 0x12c06380fd0dde 0x30407281b706e6) (w 0x4400f80bb013a 0xde04a80dd0166 0x424122828d1111 0x2cc1f880bb000a)) (q (w 0x30c37a887b036e 0xdc05c805f0b7e 0x6dc06e80b307e2 0x25405d809d003e) (w 0x4a409a8156800b 0x114414580850326 0xcc018829c806f 0x464106403186b6))) (q (q (w 0x60407b828905b6 0x10dc46c82250186 0x21ec072822d0062 0x1844376870f0dea) (w 0x137c12285bf0df2 0xaf44a840318176 0xcc09a81570116 0x2a40c7828b0326)) (q (w 0x28c42d82410062 0x21ec37680e509be 0x16fc37c86110dea 0xfc422880d90176) (w 0x16fc376870f112e 0x3440db80bb0182 0x21a447e81b70df2 0x12e06685bf0dda))))) (q (q (q (q (w 0x1b74025800b018d 0x1bb436088a70cde 0xdcc2df86ef0dea 0x30405d809d01ca) (w 0x2cc00f81b70022 0x2e04a800501ba 0x36405d8031031d 0x21ec387889703a2)) (q (w 0x1bb406280c90196 0x16fc02f86ef0dea 0x6dc1f880110182 0x1406680b3003e) (w 0x2ec00581170172 0x762002c0dd012a 0x36c032400b8052 0x59407d4011920e))) (q (q (w 0x8cc2b184ed0a72 0xf9400285190566 0x404002401f83b2 0x1400f800a8053) (w 0x1ac018ca15003f 0x8e4151404b800a 0x14e41a487e7039a 0x15645885d30a92)) (q (w 0x1bbc45c866b1286 0x15d4276801f0b6e 0x7640258031000a 0xc60d38514803f) (w 0x14276821f06a9 0x12e00285630316 0x158c025801f00b9 0x14e44ed8031000a)))) (q (q (q (w 0x7c2b184ed0a6e 0xa602580050052 0xa4018c1b71429 0x7f40d382128053) (w 0x13b40f082810a72 0x142b1804707f6 0x1fbc1db87f0808f 0x12c047881e8097)) (q (w 0x1c014801f008e 0x2d401f812a808f 0x28c1f9848108fe 0x1d0416183f10aa6) (w 0x1d1c4008811105a 0x1bbc376866b0e1e 0xa429a801f0b6e 0x285400fc047000e))) (q (q (w 0x13b403580548053 0x19ac01485751286 0x142db86ef1172 0x18c00fc1d9003e) (w 0x257a01fc4b10053 0x3a40c0805b069a 0xfc0598a1f0216 0x16dc37688690e1e)) (q (w 0x1403580d90472 0xa40db801f013a 0xdf41a88008800b 0x62426f88a311c2) (w 0x1cea00fc3370d82 0xa1422440298a92 0xb40ef819509ea 0xc0f78242807f)))))) (q (q (q (q (q (w 0x76c001c077004a 0x91c0fd802d007e 0x18c00281d9004b 0x1d1c029881e808f) (w 0x51402380e30097 0x11e0318005048e 0x91c016803f0005 0x11240eb807c8007)) (q (w 0xb4001824f03b6 0x15600281d9007f 0x83c0fc82cd0021 0x38c002804b052a) (w 0x11c005401180aa 0x434196809e8017 0x16e05e80db085a 0x4342af81710045))) (q (q (w 0x1b5c02d84990a8a 0x1e8c3aa80350792 0x194c43d84df0aa6 0x1fb442186c11172) (w 0x1bbc37a87470fae 0x1405e800b0b6e 0x4402a845f0b12 0x38c02a804b008e)) (q (w 0x14013875c8017 0x272412481d88023 0x124c0fc8907085a 0x115414a820f0df6) (w 0xa340028247017a 0x20441db881e804f 0x2c0238011004e 0x934046892e8023)))) (q (q (q (w 0x1ec19486d4804f 0x75c0bd81c50132 0x241c0ec82cb03ea 0x11bc3ae404b848e) (w 0x24bc216810f1392 0x1405e84550096 0x8c2025c00b0022 0x94c42184ed0ac6)) (q (w 0x14c2a88003003e 0x207c3f6875d0e16 0x12c3a387d71022 0x442db86ef1172) (w 0x11c07180050016 0x76c001400b80c6 0x460cd80048007 0xf4416e400b8016))) (q (q (w 0x5040da833f0a76 0x3d40f881d3002a 0xb2c086820f0926 0x9cc4a480830932) (w 0x91c05e8145004e 0x1e200fc00b000a 0x9c400580e30a92 0x2c50a401f803e)) (q (w 0x7c0718068804f 0x5144a98027036e 0x11e0058005048e 0x382018c00b0061) (w 0xbc100820b0232 0x141c1e4835b0abe 0x1c1c26f81890dae 0x1342a98551006a))))) (q (q (w 0x1f4c41e87e7104e 0xa445c80f50a6a 0x21a430885490053 0x1bd437686f910f6) (w 0x7c00585b70dde 0x11c200fc031008e 0x92c338843b09e6 0x1cf4178828301a6)) (w 0x11c013801f051a 0x2c002824701ea 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1085496715363319898),(2,1523833),(3,17114734827),(4,2804202359321729925138),(5,16174489721),(6,2080888),(7,7424248313858473830319408588374083),(8,17114734713),(9,878288799226093659),(10,1058458076041486506),(11,9408911463510970130619),(12,1540281106178498585),(13,36573621947491938105360412),(14,470966083786432679036730082948247170752530),(15,126454105874553),(17,108209781791925588034134052),(18,1085496715363295322),(20,4650192711418473681544383733905315901549183067),(21,487341180580966929187847308135758572101657),(22,1085496715363180634),(23,1787965339641208836),(24,84121029124186),(25,255041944849009797557095907332),(26,14943574136288721600516),(27,71032288068200245532893336),(28,6937213027505272988817666328707126),(29,7933059316283614634105),(30,17114734717),(31,132506923262042),(32,990910679573143714),(33,117661971996755),(34,4612037324489103736836),(36,11275534473),(39,72846451560878234374987866),(40,963887431735910553),(43,1842014031989407748),(44,120960574890146),(49,2080892),(50,13691617436),(54,3858478138927955857346986421497822238285725717),(55,17113776214),(56,911158025127079012171409227780),(57,77077691934020390253641897),(58,117111008805013),(60,72543371159381484723986456),(61,972894630923747490),(62,103366643761306),(63,132507192090782),(64,71939757200665364160536739),(65,118211795583124),(67,19949416089176351397003268),(68,3456755716564354671502463074563354994669666308),(70,14295916634),(72,1540281106178695193),(73,13020446739),(75,216062423695364),(76,76775460533160478512660650),(80,106663500800149),(83,108210962428585053182926921),(84,11275305000),(85,4766898635458083695459913528737883),(89,14362312790),(91,7018520887577743580537522093613122),(92,13422788680),(93,15436054630),(96,16107143280),(99,14228095060),(102,10201563160),(103,131957033582760),(105,104465886863513),(106,1015928),(107,23576488700429018706722820),(108,12214829110),(111,8892407131946815783071),(112,1783467236833591300),(114,1015813),(115,4464521940138549551129),(118,64078676812790233945014276),(120,1805985234970443780),(122,1966314),(124,217708537167902),(127,1058470721297547448),(128,132506923622569),(130,16107503656),(131,1612415118758232134),(136,4169315466720074498052),(138,1761404),(139,963880279742406727),(142,15385147557460670873604),(144,17114677435),(145,16107110512),(146,2089134),(150,215509513912350),(151,6896247071901495585128682184916996),(152,972894628843135132),(154,118761551708317),(156,1540278907021025305),(159,544982289659494429),(161,14429831258),(163,71032767697063558201680036),(164,562203296739513763229722237431357458497540),(171,959382182841122972),(176,1711436583985127484),(181,462804125310120418610815963883814187581444),(182,1917048),(186,36573806514022314444136503),(187,6490678105270155553665856026542084),(191,94569275629730),(193,1058448727910678691),(194,15237474523479162675251),(198,101717040758936),(200,1058450378654703779),(205,17114734779),(212,8671005645374336860327),(216,886437612163912209989687238694),(219,2089050),(223,7859159752197719523492),(225,591805464962424588981524570248),(226,76773726363573865208463530),(227,6715416575933798350996),(228,1071985919098577069),(236,1917053),(241,1058448729051619482),(253,1085496715363328169),(264,959379434062266504),(267,1612350795918270511),(268,57490977024711020390225840203643396114),(270,1148521271623344281),(274,1612345298024710191),(293,140203773485214),(300,8670929096825458016420),(302,990910679573086370),(312,1761370),(343,8670987631525918818479),(347,1058470171541651618),(356,140203505017019),(360,990910679573176482),(395,140754603040951),(398,1085496717980688559),(413,11953868503918762827842),(439,1058472920455225522),(446,1878054926387961875),(548,13691756731),(550,112162736898212),(567,129206173786275),(568,873798943896707223),(585,11476992165),(586,207266330951709),(772,544986138151632969),(776,3547457),(777,227055728476210),(809,3481897),(823,3416411),(824,130857655820451),(831,229254751731762),(834,3252549),(835,3252551),(838,3481929),(864,3416421),(876,846779546229661850),(878,3481969),(899,1032550203062307902870994173993),(900,544986138285875268),(901,208915598581789),(903,3383639),(926,1148520721666203814),(934,129206912049330),(971,544983389171138582),(977,13208364209366475661353),(1069,66527030820914),(1076,3383607),(1085,3481959),(1088,195726290993188),(1099,1540287703517159503),(1107,3416405),(1111,544986138151632964),(1116,3416445),(1118,68727597662268),(1132,196819494158374),(1135,23892639749),(1155,14832804012),(1157,1071983718196240547),(1166,544986138285875220),(1193,131955623436372),(1216,1441214007326769193),(1217,1657386792661942313),(1229,1333126515751460900),(1243,129206710624419),(1250,1531274456948449348),(1252,13624737989),(1253,1612349146650714147),(1257,120960709206164),(1270,8855473093253559672903),(1290,17047617661),(1294,1878051627853299762),(1304,1531292598890307604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9e00580e300f1 0x78c10e81270025 0x92c338812508e2 0x484178828301a6) (w 0xada009c247051a 0x91c27685750ce2 0x9c42880f5008f 0xc400f800b000a)) (q (w 0x4c031401f8a92 0x7c0db80628027 0x7c0028013004f 0xc600f80628027) (w 0x11f409f82190829 0xdf4309823b02d6 0x1bb406c80e501c6 0x152c377866f114e))) (q (q (w 0x31c1f580c10a9a 0x9c00282470076 0x2c009801f0b6e 0x2ec2ba80168077) (w 0x3d401d84dd09be 0x2c00f8031000a 0xce0198184802f 0x8f40288149018d)) (q (w 0x5d430980b90476 0x30407284df042e 0x1c3c37a887b01b2 0x2c00985b70dda) (w 0x9c00f80b307e2 0x9c16480ba804f 0x1407a8031002e 0x260200bc00b003e)))) (q (q (q (w 0x39400282a102ee 0x7c00580c1045a 0xd6c06b8706804f 0x1e8c46c80b30ab2) (w 0x2ec26f8189022a 0x18c17182e50592 0x3d42a5854d004e 0x36406080e5000a)) (q (w 0x21a437a887b0dde 0x16dc37c86110dda 0x5c054800b0026 0x94002400b803e) (w 0x5e0ec8a150027 0x14123826104b1 0x1104041813104ca 0x19405f8082803f))) (q (q (w 0x108c4e4846e804f 0x11dc220815705a2 0xc603083fb03b2 0xc445e82bd003d) (w 0x7ec123802700c2 0x7e00281d907f6 0x1a1419d83570449 0x25c070801b025a)) (q (w 0x1b5c01c800f092a 0xd444b80190c26 0xfc42a9855109be 0x2c150882d0f8a) (w 0x1429a840f035a 0x1b0446f88b903b2 0x1c3c00f826f0dde 0x16dc37a887b0dda))))) (q (q (q (q (w 0x2443e2401b802e 0x210c00d87ed105a 0x16dc376870f003e 0x5e50a80170016) (w 0x1cf401b81810361 0x20f4002800b0516 0x61200dc007104e 0x32c11d823d0112)) (q (w 0x1b5c007801b0fce 0x1c3c44b8019006a 0x19fc45c887b10d2 0xfc437786f50dda) (w 0x137c25888270b6a 0x1efc39d883d0aa6 0x2c00b81b7000e 0x1ca00bc1d90a6a))) (q (q (w 0x5a00dc005048e 0xaf413340178a92 0x207c5188161015a 0x16d437788a71172) (w 0x5c00282470516 0x141c3f1401f8026 0x57c343823b016e 0x182450e84f90666)) (q (w 0x2bc1d8812f01c2 0x47451889c50e16 0x11ec1f5816103da 0x19bc43d88df103e) (w 0x1bd436088a71172 0x4c00f85b70dde 0x4e50a842f002e 0x434a863f00d9)))) (q (q (q (w 0xec400e805701e2 0x1c2c1628413015e 0x11ec518816101da 0x229c00282a10086) (w 0x1b0446f866f1172 0x9400585b50dde 0x4c29a8005103e 0x60ec8a15002e)) (q (w 0x5c000800712a5 0x11a418a806c8027 0x15c07886950c7e 0x229c3378a310762) (w 0x1bbc16382c50042 0xa842da88bd115e 0x5e1f5847b000a 0x40db85350026))) (q (q (w 0x75c00a400183b2 0x4e168804100ca 0xb422486d90285 0x561fd8247009e) (w 0xabc0e28493037d 0x91c45e82bd01fe 0x4005818d000a 0x2ac3a6807a803b)) (q (w 0xfec0028247136e 0xc7413181c4803f 0x4c27a818303be 0x7423b89d30846) (w 0x110409a801f0352 0x412383fb002a 0x124c12c4013800a 0x13c016844900fa)))))) (q (q (q (q (q (w 0x70a00ac247011a 0x104338807f01be 0x204200ec45107ca 0x1f5c3e2882d0056) (w 0x11dc00e801f8016 0x21ec34686530092 0x1bb4421870f0dea 0x542c4800b0b6e)) (q (w 0x8600280130002 0x2840b888810851 0x13cc27a80ff028e 0x26415c84dd0b56) (w 0x114400e890703ae 0x8445e82bd003e 0x1a343298049048e 0x1b0438786f510f6))) (q (q (w 0x16dc37688430dde 0x400a85890016 0x207a009c0050026 0x14d41388015802e) (w 0xfc002401d8026 0x4e444b8044803f 0x194c43d870f0046 0x2bc37a86ed0012)) (q (w 0x137c19c83330162 0x11ec384891d0b7e 0x1d1c42187c5105a 0x2c000881f0fae) (w 0x2854009801d003e 0x4e01e800983b2 0x272c0b9899b0abd 0x27b41088448803b)))) (q (q (q (w 0x24c3cb8191069a 0x3c00e80870136 0xfc444b874d10b6 0xa4413826f05e2) (w 0x20f426f80350dae 0xa842a481050aa6 0x140db8049048e 0x194c45c85350026)) (q (w 0x1c3c43486f510f6 0x237c37c86110dda 0x2c2da86ef0d82 0x600080090962) (w 0x4007c01712a5 0x4c00481b70a6a 0x26080800183b2 0x724483867100b1))) (q (q (w 0x242a009c4ed0ac6 0xdbc27682b70102 0xe642264017848e 0x19c40e3817f00ea) (w 0x63400282470a6e 0x2400980170016 0x427685630392 0x7240014009800a)) (q (w 0x400284ed0ac6 0x76429a8009002a 0x260088003942a 0x4001804703b1) (w 0x14d40074001800a 0x240008003036e 0xe031800183b2 0xca004c0050336))))) (q (q (q (q (w 0x216c10b823b047a 0x6c1f8801901b2 0x21ec07284b10166 0x16dc376870f0dea) (w 0x137c060800b019a 0x2403181b70176 0x3e00480f50002 0x19c426684d304b9)) (q (w 0x91c3a683170aaa 0xf6c228838a8023 0x41c4c1834d022e 0x16dc37a887b0dba) (w 0x405480bb0182 0x3c067800b0092 0xd6c0c2400f8012 0x4407c80d9005e))) (q (q (w 0x225c42d800f0ab6 0x12c405983f10032 0x1bb438780e5000a 0x30400580cd0b6e) (w 0x18c0db80bb09be 0x2407a80010012 0xc0238120801f 0x1ba007c005001e)) (q (w 0x4600580cd0272 0x39a009c4b10005 0x156c088401587d6 0x2cc44b80a700e2) (w 0x1b7407280130022 0x1c3c37a887b0d1a 0x2ec0db80150dda 0x2c06680c70b6a)))) (q (w 0x3c00180090182 0xb2400240018002 0x2407a80010006 0x32001c0d50003) (w 0x1c0b640058002 0x48a002c001000a 0xc2a480050002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h54 h58 h59 h61 h63 h64 h90 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462923 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4089 u63 63),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1120 7),(R u121 Z2100 121),Z3320⟩,⟨(R u71 (R Z314 u69 69) 71),(R Z1370 u123 123),Z2339,Z3623⟩,⟨Z599,(R Z1584 u96 96),Z2613,Z3875⟩,⟨Z898,Z1837,Z2850,Z3986⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4123,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1158,Z2161,Z3378⟩,⟨(R u65 Z399 65),Z1428,(R u112 Z2371 112),Z3710⟩,⟨(R u6 Z653 6),(R u65 Z1676 65),Z2683,Z3912⟩,⟨Z939,(R Z1900 u69 69),Z2910,Z4009⟩⟩,⟨⟨⟨Z162,Z4156,Z162,Z162⟩,(R u57 Z1235 57),(R u112 Z2250 112),Z3458⟩,⟨Z469,(R u32 Z1484 32),(R u111 Z2424 111),Z3776⟩,⟨(R u71 Z726 71),Z1724,(R u54 (R u50 Z2754 50) 54),Z3934⟩,⟨Z983,Z1958,Z3096,Z4029⟩⟩,⟨⟨(R u70 Z278 70),(R u90 Z1309 90),(R u112 Z2268 112),Z3574⟩,⟨Z526,(R u32 Z1537 32),(R u57 (R u50 Z2493 50) 57),Z3833⟩,⟨(R u1 Z808 1),Z1775,(R Z2832 u63 63),Z3962⟩,⟨(R Z1051 u69 69),(R u112 Z2048 112),(R u111 Z3247 111),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1129 7),(R u121 Z2107 121),Z3331⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1374 u123 123),(R u112 Z2356 112),Z3652⟩,⟨Z622,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3896⟩,⟨Z907,Z1849,Z2859,Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4129,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1174 32),(R Z2167 u122 122),Z3385⟩,⟨(R u65 Z412 65),Z1456,(R u112 (R u111 Z2410 111) 112),Z3718⟩,⟨(R u70 Z668 70),(R u65 Z1685 65),Z2693,Z3918⟩,⟨Z948,(R u54 (R u6 Z1915 6) 54),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4013 u63 63)⟩⟩,⟨⟨⟨Z188,Z4160,Z188,Z188⟩,(R u121 (R u90 Z1251 90) 121),(R u112 Z2254 112),Z3488⟩,⟨Z481,(R Z1506 u26 26),(R u112 (R u111 Z2462 111) 112),Z3789⟩,⟨(R u111 (R u71 Z732 71) 111),(R Z1744 u114 114),(R u54 (R u50 Z2764 50) 54),(R Z3938 u63 63)⟩,⟨Z1002,(R u7 Z1977 7),(R (R Z3100 u122 122) u123 123),Z4034⟩⟩,⟨⟨(R u7 Z286 7),(R (R u90 Z1319 90) u122 122),(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨Z532,Z1546,(R u57 Z2502 57),Z3841⟩,⟨(R u65 Z830 65),Z1786,Z2836,Z3970⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u57 Z2067 57),Z3292,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4112 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),Z2126,Z3339⟩,⟨(R u71 (R u70 Z345 70) 71),Z1409,Z2360,Z3660⟩,⟨(R Z630 u69 69),Z1640,(R Z2644 u123 123),Z3901⟩,⟨Z925,Z1863,(R (R Z2884 u52 52) u64 64),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,Z2185,Z3412⟩,⟨Z434,Z1466,(R u112 (R u111 Z2414 111) 112),Z3733⟩,⟨Z686,Z1698,(R Z2697 u114 114),Z3922⟩,⟨Z954,(R u54 (R u6 Z1924 6) 54),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4164 u63 63),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1258 121),(R u112 Z2260 112),Z3510⟩,⟨Z503,Z1516,(R u112 (R u111 Z2466 111) 112),Z3820⟩,⟨(R Z761 u48 48),Z1749,(R u54 (R u50 Z2770 50) 54),Z3949⟩,⟨Z1034,(R u111 (R u71 Z1999 71) 111),Z3158,Z4043⟩⟩,⟨⟨(R u71 Z301 71),Z1336,(R u111 Z2304 111),Z3602⟩,⟨(R (R Z552 u28 28) u44 44),Z1573,(R u121 Z2529 121),Z3860⟩,⟨Z845,Z1798,Z2840,Z3976⟩,⟨(R u70 Z1089 70),(R u57 Z2076 57),(R u112 Z3298 112),Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,Z4118,Z35,Z35⟩,(R u71 Z1152 71),(R Z2142 u58 58),Z3372⟩,⟨(R u1 Z376 1),(R u90 Z1416 90),(R u112 Z2366 112),Z3690⟩,⟨(R u6 Z647 6),Z1661,Z2679,Z3905⟩,⟨Z931,Z1884,(R Z2906 u118 118),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4139 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1229 57),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3437⟩,⟨(R u90 Z457 90),(R Z1479 u125 125),(R u111 Z2419 111),Z3749⟩,⟨(R Z709 u47 47),(R u50 Z1710 50),(R (R Z2748 u118 118) u125 125),Z3930⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1940 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4023⟩⟩,⟨⟨(R u70 Z274 70),(R u90 Z1298 90),Z2264,Z3524⟩,⟨Z519,(R Z1531 u96 96),(R u112 Z2477 112),Z3825⟩,⟨(R u1 Z795 1),Z1758,Z2812,Z3958⟩,⟨Z1041,(R u111 (R u71 Z2004 71) 111),(R (R (R Z3206 u118 118) u122 122) u125 125),Z4063⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1346 u28 28) u59 59),Z2334,Z3615⟩,⟨Z579,Z1579,(R u54 (R u50 Z2547 50) 54),Z3864⟩,⟨(R u90 Z873 90),(R (R Z1823 u44 44) u52 52),Z2845,Z3980⟩,⟨(R u70 Z1100 70),(R u57 Z2083 57),(R u112 Z3307 112),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1124 7),(R u121 Z2102 121),Z3321⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1371 u123 123),Z2348,Z3629⟩,⟨(R Z601 u5 5),(R Z1585 u96 96),(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨Z900,Z1839,Z2855,Z3987⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4126,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1163,(R Z2164 u122 122),Z3380⟩,⟨(R u65 Z405 65),(R Z1450 u61 61),Z2372,Z3712⟩,⟨Z656,(R u65 Z1679 65),Z2690,Z3915⟩,⟨Z942,(R Z1901 u69 69),(R u57 Z2926 57),Z4010⟩⟩,⟨⟨⟨Z163,(R Z4157 u63 63),Z163,Z163⟩,(R Z1237 u26 26),Z2251,Z3467⟩,⟨Z474,(R u32 Z1485 32),(R u111 Z2425 111),Z3780⟩,⟨(R u111 (R u71 Z727 71) 111),Z1730,(R u54 Z2755 54),Z3935⟩,⟨Z998,(R u7 Z1965 7),Z3097,Z4030⟩⟩,⟨⟨(R u70 Z279 70),(R u90 Z1312 90),Z2276,Z3575⟩,⟨Z527,(R u32 Z1539 32),(R u57 (R u50 Z2496 50) 57),Z3835⟩,⟨(R u65 Z821 65),Z1777,Z2833,Z3967⟩,⟨(R Z1053 u69 69),(R u112 Z2051 112),(R u111 Z3257 111),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1130 7),(R u121 Z2109 121),Z3333⟩,⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1403 90),(R u112 Z2357 112),Z3653⟩,⟨Z625,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2624,Z3897⟩,⟨Z913,Z1850,(R u54 Z2862 54),Z3994⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,(R u32 Z1178 32),(R Z2168 u122 122),Z3388⟩,⟨Z417,Z1457,(R u112 (R u111 Z2411 111) 112),Z3721⟩,⟨(R u70 Z673 70),Z1687,(R Z2694 u114 114),Z3919⟩,⟨Z949,(R u6 Z1918 6),(R u121 Z2942 121),(R Z4014 u63 63)⟩⟩,⟨⟨⟨Z189,(R Z4161 u63 63),Z189,Z189⟩,(R u121 (R u90 Z1252 90) 121),(R u112 Z2255 112),Z3491⟩,⟨Z484,(R u90 Z1512 90),(R u112 (R u111 Z2463 111) 112),Z3791⟩,⟨Z739,(R Z1745 u114 114),(R u54 (R u50 Z2765 50) 54),Z3941⟩,⟨Z1003,(R u71 Z1991 71),(R (R Z3101 u122 122) u123 123),Z4037⟩⟩,⟨⟨(R u7 Z287 7),(R (R u90 Z1320 90) u122 122),(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z538,(R Z1560 u63 63),(R u57 Z2503 57),Z3854⟩,⟨(R u65 Z832 65),Z1789,Z2837,Z3972⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u57 Z2070 57),(R u112 Z3293 112),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨Z368,Z1410,Z2361,Z3665⟩,⟨Z633,(R u1 Z1644 1),(R Z2645 u123 123),Z3902⟩,⟨Z926,(R Z1875 u5 5),Z2890,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4136,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3415⟩,⟨(R Z442 u26 26),Z1468,(R u112 (R u111 Z2415 111) 112),Z3735⟩,⟨(R u7 Z691 7),(R u50 Z1701 50),(R Z2699 u114 114),Z3927⟩,⟨Z957,(R u54 (R u6 Z1925 6) 54),Z3052,Z4020⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4165,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1260 121),(R u112 Z2261 112),Z3512⟩,⟨Z506,Z1517,(R u112 (R u111 Z2467 111) 112),Z3821⟩,⟨(R u112 Z772 112),Z1751,(R u54 (R u50 Z2771 50) 54),Z3950⟩,⟨Z1035,(R u71 Z2000 71),(R u54 Z3178 54),Z4044⟩⟩,⟨⟨(R u71 Z303 71),Z1339,(R u111 Z2315 111),Z3611⟩,⟨(R (R Z553 u28 28) u44 44),Z1575,(R u121 Z2531 121),Z3861⟩,⟨(R u50 Z849 50),Z1799,Z2841,(R Z3977 u63 63)⟩,⟨(R u70 Z1091 70),(R u57 Z2078 57),Z3301,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4119,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1153 71),(R (R Z2143 u44 44) u58 58),Z3373⟩,⟨(R u1 Z382 1),(R u90 Z1417 90),(R u112 Z2367 112),Z3696⟩,⟨(R u6 Z648 6),(R u65 Z1670 65),Z2680,Z3906⟩,⟨Z933,Z1886,(R Z2907 u118 118),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4153,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1231 57),Z2211,Z3439⟩,⟨(R u90 Z459 90),(R Z1480 u125 125),(R u111 Z2420 111),Z3756⟩,⟨(R u71 Z717 71),Z1715,(R (R Z2750 u118 118) u125 125),Z3931⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1944 70),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4026⟩⟩,⟨⟨(R u70 Z275 70),(R u90 Z1301 90),Z2265,Z3546⟩,⟨Z521,Z1534,(R u112 Z2487 112),Z3828⟩,⟨(R u1 Z798 1),Z1760,Z2813,Z3959⟩,⟨Z1043,Z2011,(R (R Z3207 u122 122) u125 125),Z4065⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1347 u28 28) u59 59),Z2335,Z3616⟩,⟨Z580,(R Z1581 u96 96),(R u54 (R u50 Z2560 50) 54),Z3866⟩,⟨(R u90 Z876 90),(R (R Z1824 u44 44) u52 52),Z2846,Z3981⟩,⟨(R Z1105 u118 118),(R u121 Z2093 121),Z3317,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1126 7),(R u121 Z2104 121),Z3323⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1372 u123 123),(R Z2351 u48 48),Z3635⟩,⟨Z616,(R u32 Z1595 32),(R (R Z2616 u52 52) u59 59),Z3879⟩,⟨Z902,Z1841,Z2856,Z3991⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4127,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1168 32),Z2165,Z3382⟩,⟨(R u65 Z409 65),(R Z1451 u61 61),Z2374,Z3713⟩,⟨(R u70 Z664 70),(R u65 Z1681 65),Z2691,Z3916⟩,⟨Z945,(R Z1904 u69 69),(R u57 Z2927 57),Z4011⟩⟩,⟨⟨⟨Z164,Z4158,Z164,Z164⟩,(R u121 (R u90 Z1246 90) 121),Z2252,Z3469⟩,⟨Z478,(R u32 Z1496 32),(R u111 Z2427 111),Z3784⟩,⟨(R u71 Z729 71),(R Z1742 u114 114),(R u54 (R u50 Z2758 50) 54),Z3936⟩,⟨Z1000,(R u7 Z1968 7),Z3098,(R Z4031 u63 63)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u90 Z1317 90) u122 122),Z2283,Z3577⟩,⟨Z528,(R u32 Z1540 32),(R u57 (R u50 Z2497 50) 57),Z3837⟩,⟨(R u65 Z824 65),Z1778,Z2834,Z3968⟩,⟨(R u6 Z1060 6),(R u112 Z2054 112),(R (R Z3259 u123 123) u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1139 71),Z2112,Z3335⟩,⟨(R u71 (R u70 Z343 70) 71),(R u90 Z1404 90),(R u112 Z2358 112),Z3656⟩,⟨(R Z627 u69 69),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2641 u123 123),Z3898⟩,⟨Z916,Z1851,(R u54 Z2863 54),Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4131 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1181 32),(R Z2169 u122 122),Z3390⟩,⟨Z421,Z1459,(R u112 (R u111 Z2412 111) 112),Z3722⟩,⟨(R u70 Z676 70),Z1693,(R Z2695 u114 114),Z3920⟩,⟨Z951,(R u6 Z1920 6),(R u121 Z2943 121),Z4015⟩⟩,⟨⟨⟨Z190,Z4162,Z190,Z190⟩,(R u121 Z1255 121),Z2257,Z3501⟩,⟨Z490,(R u90 Z1513 90),(R u112 (R u111 Z2464 111) 112),Z3792⟩,⟨(R u32 Z745 32),Z1746,(R u54 (R u50 Z2766 50) 54),Z3944⟩,⟨Z1004,(R u111 (R u71 Z1993 71) 111),(R (R Z3102 u122 122) u123 123),Z4038⟩⟩,⟨⟨(R u7 Z296 7),(R (R u90 Z1321 90) u122 122),(R Z2301 u61 61),Z3593⟩,⟨(R (R Z550 u28 28) u44 44),Z1571,(R u121 Z2525 121),Z3858⟩,⟨(R u65 Z834 65),Z1794,Z2838,Z3973⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u57 Z2072 57),Z3295,(R Z4076 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),(R (R Z2140 u44 44) u58 58),Z3351⟩,⟨(R u1 Z370 1),Z1411,Z2362,Z3670⟩,⟨(R u6 Z638 6),(R u1 Z1647 1),(R Z2646 u123 123),Z3903⟩,⟨Z928,Z1881,Z2891,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4137,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1210 u96 96),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3417⟩,⟨(R u90 Z450 90),(R Z1476 u125 125),(R u112 (R u111 Z2416 111) 112),Z3739⟩,⟨(R u7 Z697 7),(R u50 Z1705 50),Z2700,Z3928⟩,⟨Z963,(R u70 Z1935 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4021⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4166 u63 63),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1261 121),(R u112 Z2262 112),Z3514⟩,⟨Z510,(R u90 Z1525 90),(R u112 (R u111 Z2469 111) 112),Z3823⟩,⟨(R u112 Z778 112),Z1752,Z2806,Z3952⟩,⟨Z1037,(R u111 (R u71 Z2002 71) 111),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4046⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1344 u28 28) u59 59),(R Z2327 u125 125),Z3613⟩,⟨Z575,Z1576,(R u121 Z2532 121),Z3862⟩,⟨(R u50 Z858 50),Z1803,Z2843,(R Z3978 u63 63)⟩,⟨(R u70 Z1095 70),(R u57 Z2080 57),(R u112 Z3302 112),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4121,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1155 71),Z2150,Z3375⟩,⟨Z391,Z1421,(R u112 Z2368 112),Z3707⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),Z2681,Z3909⟩,⟨Z935,Z1892,(R Z2908 u118 118),Z4007⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,(R u57 Z1232 57),(R u111 Z2214 111),Z3445⟩,⟨(R u90 Z463 90),Z1481,(R u111 Z2421 111),Z3763⟩,⟨(R u111 (R u71 Z721 71) 111),Z1720,(R (R Z2751 u118 118) u125 125),Z3932⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1949 70),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4027⟩⟩,⟨⟨(R u70 Z276 70),(R u90 Z1306 90),(R u112 Z2266 112),Z3559⟩,⟨Z522,(R u32 Z1535 32),Z2488,Z3829⟩,⟨(R u1 Z800 1),Z1763,Z2819,Z3960⟩,⟨Z1045,(R Z2033 u48 48),(R (R (R Z3209 u118 118) u122 122) u125 125),Z4066⟩⟩,⟨⟨(R u71 Z312 71),Z1365,Z2336,Z3619⟩,⟨Z590,(R Z1582 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3868⟩,⟨(R u90 Z882 90),(R (R Z1825 u44 44) u52 52),Z2847,Z3982⟩,⟨(R u7 Z1116 7),(R u121 Z2096 121),Z3318,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1127 7),(R u121 Z2106 121),Z3328⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1373 u123 123),(R Z2353 u48 48),Z3645⟩,⟨Z618,(R u32 (R Z1608 u28 28) 32),(R (R Z2618 u52 52) u59 59),Z3881⟩,⟨Z905,Z1847,Z2857,Z3992⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4128,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1172 32),(R Z2166 u122 122),Z3384⟩,⟨(R u65 Z411 65),(R Z1453 u61 61),(R u112 (R u111 Z2409 111) 112),Z3716⟩,⟨(R u70 Z667 70),(R u65 Z1684 65),Z2692,Z3917⟩,⟨Z947,Z1905,(R u57 Z2928 57),Z4012⟩⟩,⟨⟨⟨Z187,Z4159,Z187,Z187⟩,(R u121 (R u90 Z1249 90) 121),Z2253,Z3470⟩,⟨Z480,(R u32 Z1497 32),(R u111 Z2434 111),Z3786⟩,⟨(R u111 (R u71 Z730 71) 111),(R Z1743 u114 114),(R u54 (R u50 Z2760 50) 54),(R Z3937 u63 63)⟩,⟨Z1001,(R u7 Z1971 7),(R (R Z3099 u122 122) u123 123),Z4033⟩⟩,⟨⟨(R u7 Z285 7),(R (R u90 Z1318 90) u122 122),Z2285,Z3578⟩,⟨Z529,Z1545,(R u57 Z2499 57),Z3840⟩,⟨(R u65 Z828 65),Z1780,Z2835,Z3969⟩,⟨(R u6 Z1063 6),Z2064,Z3291,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1142 71),Z2117,Z3337⟩,⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1405 90),(R u112 Z2359 112),Z3658⟩,⟨(R Z628 u69 69),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2642 u123 123),Z3900⟩,⟨Z919,Z1852,(R u54 Z2875 54),Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1186,Z2170,Z3401⟩,⟨Z425,Z1460,(R u112 (R u111 Z2413 111) 112),Z3724⟩,⟨(R u70 Z679 70),(R u50 Z1696 50),(R Z2696 u114 114),Z3921⟩,⟨Z952,(R u54 (R u6 Z1921 6) 54),(R u121 Z2944 121),Z4017⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4163,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1257 121),Z2259,Z3509⟩,⟨Z493,(R u90 Z1514 90),(R u112 (R u111 Z2465 111) 112),Z3818⟩,⟨(R u32 Z751 32),Z1748,(R u54 Z2768 54),Z3946⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),(R Z3103 u123 123),Z4039⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1322,(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨(R (R Z551 u28 28) u44 44),Z1572,(R u121 Z2528 121),Z3859⟩,⟨Z840,Z1797,Z2839,Z3974⟩,⟨(R u70 Z1086 70),(R u57 Z2074 57),(R u112 Z3296 112),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1150 71),(R (R Z2141 u44 44) u58 58),Z3353⟩,⟨(R u1 Z373 1),(R u90 Z1415 90),Z2363,Z3689⟩,⟨(R u6 Z644 6),(R u1 Z1650 1),Z2678,Z3904⟩,⟨Z929,Z1883,Z2905,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1216,(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨Z451,(R Z1477 u125 125),(R u112 (R u111 Z2418 111) 112),Z3746⟩,⟨(R u7 Z703 7),(R u50 Z1707 50),(R (R Z2747 u118 118) u125 125),Z3929⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1938 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4022⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4167 u63 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u90 Z1296 90),Z2263,Z3517⟩,⟨Z516,(R u90 Z1526 90),(R u112 (R u111 Z2471 111) 112),Z3824⟩,⟨(R Z786 u96 96),Z1754,Z2807,Z3956⟩,⟨Z1039,(R u71 Z2003 71),(R (R (R Z3205 u118 118) u122 122) u125 125),(R Z4047 u63 63)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1345 u28 28) u59 59),Z2329,Z3614⟩,⟨Z577,Z1578,(R Z2537 u114 114),Z3863⟩,⟨(R Z866 u26 26),(R (R Z1820 u44 44) u52 52),Z2844,Z3979⟩,⟨(R u70 Z1097 70),(R u57 Z2081 57),(R u112 Z3304 112),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4122 u63 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1156 71),Z2158,Z3376⟩,⟨(R u65 Z396 65),(R Z1426 u96 96),(R u112 Z2369 112),Z3708⟩,⟨(R u6 Z651 6),(R u65 Z1675 65),Z2682,Z3910⟩,⟨Z937,Z1895,(R Z2909 u118 118),Z4008⟩⟩,⟨⟨⟨Z161,Z4155,Z161,Z161⟩,(R u57 Z1234 57),(R Z2220 u123 123),Z3446⟩,⟨(R u90 Z466 90),(R u32 Z1483 32),(R u111 Z2422 111),Z3775⟩,⟨(R u71 Z723 71),Z1721,(R Z2752 u125 125),Z3933⟩,⟨Z981,(R Z1952 u118 118),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4028⟩⟩,⟨⟨(R u70 Z277 70),(R u90 Z1307 90),(R u112 Z2267 112),Z3572⟩,⟨Z525,(R u32 Z1536 32),(R u57 (R u50 Z2490 50) 57),Z3830⟩,⟨(R u1 Z806 1),Z1768,(R Z2830 u63 63),Z3961⟩,⟨Z1048,(R Z2035 u48 48),(R u111 Z3245 111),Z4067⟩⟩,⟨⟨(R u71 Z313 71),Z1369,Z2337,Z3620⟩,⟨Z596,(R Z1583 u96 96),Z2594,Z3874⟩,⟨(R Z894 u114 114),Z1828,Z2849,Z3985⟩,⟨(R u7 Z1118 7),(R u121 Z2098 121),Z3319,Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
