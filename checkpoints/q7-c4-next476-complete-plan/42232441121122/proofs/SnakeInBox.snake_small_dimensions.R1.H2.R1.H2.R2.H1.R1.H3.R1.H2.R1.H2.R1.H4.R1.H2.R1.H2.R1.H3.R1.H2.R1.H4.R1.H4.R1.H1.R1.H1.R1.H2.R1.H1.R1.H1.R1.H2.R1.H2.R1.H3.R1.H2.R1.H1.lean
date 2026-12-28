import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15704342535) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 127008023044291) (lf 68727060930637)) (node (node (lf 1302673) (lf 138549740404776) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 6376005711) (lf 2072757)) (node (node (lf 7895918115861830975622) (lf 17047486590) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825655833) (lf 136903762043081) (lf 3227925)) (node (lf 6375612447) (lf 69823216672799) (lf 6913024067) (lf 3211631))) (node (node (node (lf 73733) (lf 12214255633) (lf 73733) (lf 73733)) (lf 252227970163572744) (lf 119310502125705) (lf 62129856929895)) (node (node (lf 1319057) (lf 117659958689846) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 12396716465226540220432) (lf 1153060608667254972)) (node (lf 6789122479188201341064) (lf 34638710399027) (lf 121510733373595) (lf 3309861)) (node (lf 2214830105) (lf 4094107697) (lf 60480052543558) (lf 11274616837))) (node (node (node (lf 1630343) (lf 16107315312) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 120410416455883) (lf 110620845065368920025317422)) (node (node (lf 1677893651) (lf 136351925076026) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 5839151171) (lf 141304358904033)) (node (lf 120409073885339) (lf 1548349) (lf 139103322218715) (lf 3227955)) (node (lf 3422904355) (lf 1613893) (lf 132506789159081) (lf 15435874309))) (node (node (node (lf 9887797121271134814212) (lf 128653061865496) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 6241755205) (lf 132507057660081)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 47834326425623) (lf 3211529)) (node (lf 6241361941) (lf 1135011022429847708) (lf 69825364418591) (lf 3211601)) (node (lf 810742502202318980) (lf 47834058006599) (lf 15839617194) (lf 11274616839)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981319) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 8486466157489704943750) (lf 110016824881924623630434348)) (node (node (lf 1433735) (lf 13423247432) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 7449731147) (lf 1153058409375531192)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 3825541145) (lf 1117015867454570696) (lf 3277079)) (node (lf 4228112407) (lf 140200551866551) (lf 7315677253) (lf 3342703))) (node (node (node (lf 1122437) (lf 13422362641) (lf 1122437) (lf 1122437)) (lf 101716705222823) (lf 128106595131529) (lf 69826572574823)) (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 132506252353743) (lf 8523726910)) (node (lf 7969822190145161576584) (lf 279256166205636634) (lf 120960977551514) (lf 3309863)) (node (lf 123705863954585) (lf 34088887386144) (lf 128108608413863) (lf 12214255621))) (node (node (node (lf 79791760605864921497911300) (lf 16912621692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 129207314784459) (lf 62129856946257)) (node (node (lf 99516071190675) (lf 119860189937736) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 6241804357) (lf 1157564759124410592)) (node (lf 120409073868947) (lf 68723570860077) (lf 139103322218701) (lf 3309887)) (node (lf 11476983971) (lf 5167947843) (lf 1117024664621220008) (lf 16107044869))) (node (node (node (lf 1417349) (lf 139648178307096) (lf 1417349) (lf 1417349)) (lf 4094009387) (lf 13758980293) (lf 141303419117745)) (node (node (lf 84023517546408279781031942) (lf 15034171482) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 279253966913847318) (lf 47834259308566) (lf 3195149)) (node (lf 10537361557) (lf 4228341807) (lf 141302345474265) (lf 3195229)) (node (lf 30239724216359) (lf 56630687883331) (lf 1941613) (lf 12214919222)))) (node (node (node (node (lf 1204359) (lf 17046683655) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 43985364631620) (lf 139104127639757)) (node (node (lf 1695919) (lf 15436513382) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 14027448523) (lf 8389492796)) (node (node (lf 252219172996694036) (lf 138554169589866) (lf 252219172996694036) (lf 252219172996694036)) (lf 101717107974313) (lf 52233044189267) (lf 3277083)) (node (lf 10805829787) (lf 140200551833759) (lf 7248560196) (lf 1105925))) (node (node (node (lf 1105927) (lf 14630920282) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 8560262138234951729288) (lf 69826572574767)) (node (node (lf 3422740499) (lf 139650191573046) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 132506252353737) (lf 17181958334)) (node (lf 50031738707987) (lf 105016045559979) (lf 8389369947) (lf 3244331)) (node (lf 1008894837821472912) (lf 5033730115) (lf 127558852591782) (lf 13422362629))) (node (node (node (lf 7379454313395251101828) (lf 12080840728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 129207314768067) (lf 62129789829168)) (node (node (lf 810733704834072708) (lf 131954818023496) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691405331) (lf 6174687300) (lf 3195139)) (node (lf 2214830107) (lf 11658900734477227884572) (lf 1135028616763637916) (lf 3227975)) (node (lf 3020202019) (lf 598085) (lf 59930565173323) (lf 16912449541))) (node (node (node (lf 918828892453732484) (lf 109962437656616) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 14832771277) (lf 1153054011597390000)) (node (node (lf 100615985504407) (lf 136354072559706) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 118761685827734) (lf 3326221)) (node (lf 14832378013) (lf 4228309023) (lf 1153045214430691488) (lf 3211615)) (node (lf 56628540203047) (lf 98531217821735768159698950) (lf 8389501035) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 11274616849) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 128106595147973) (lf 1135039063399416012)) (node (node (lf 270353) (lf 16912908412) (lf 270353) (lf 270353)) (lf 4228243499) (lf 1712209) (lf 17249050861)) (node (node (lf 119307280507029) (lf 139654083887216) (lf 119307280507029) (lf 119307280507029)) (lf 101716973658265) (lf 423388948615282762) (lf 3326241)) (node (lf 12819095703) (lf 1144019321196232862) (lf 1892455) (lf 1089553))) (node (node (node (lf 581639) (lf 15436226662) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 50033081278531) (lf 69826438324303)) (node (node (lf 10403094675) (lf 15033909306) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 745555) (lf 141304359002353)) (node (lf 102815008792731) (lf 104466222637226) (lf 8389369933) (lf 3211569)) (node (lf 3422855203) (lf 13356277955) (lf 132506789404841) (lf 14630469637))) (node (node (node (lf 368645) (lf 117657945423896) (lf 368645) (lf 368645)) (lf 129204361715875) (lf 7315497035) (lf 141303419347177)) (node (node (lf 30238650343447) (lf 119861129461846) (lf 30238650343447) (lf 30238650343447)) (lf 12685058213) (lf 6174572564) (lf 3293443)) (node (lf 2214830101) (lf 139100906021021) (lf 52232909938719) (lf 3244363)) (node (lf 99517145063587) (lf 112163408068740) (lf 486447590205374506) (lf 1187847))) (node (node (node (lf 385031) (lf 126455112319016) (lf 385031) (lf 385031)) (lf 11611234469) (lf 15906611405) (lf 679987)) (node (node (lf 118208171532435) (lf 15705309290) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 14430027926) (lf 3260687)) (node (lf 1302559) (lf 69823216705591) (lf 876643) (lf 3342687)) (node (lf 96218610196643) (lf 127007486189767) (lf 68726792478765) (lf 1835015))))) (node (node (node (node (node (lf 286739) (lf 15704580202) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 127008023109831) (lf 68727060930605)) (node (node (lf 1433745) (lf 139649252048936) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 7449747535) (lf 16913465524)) (node (node (lf 7896026205551422750854) (lf 128658296356966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120639543) (lf 119311441666201) (lf 3277077)) (node (lf 2080595991) (lf 96114251522628260181950494) (lf 6913024035) (lf 3244399))) (node (node (node (lf 172037) (lf 12215001142) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 128106595147913) (lf 69826572574827)) (node (node (lf 1450129) (lf 119858981978166) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 12396716465226405969936) (lf 2089087)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 14765744330) (lf 3162407)) (node (lf 10625473221738958618640) (lf 4094042145) (lf 60480052543526) (lf 11275378728))) (node (node (node (lf 40134926082057) (lf 16643981329) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 129206509478091) (lf 110621361578709332567638062)) (node (node (lf 1946329107) (lf 138550948364346) (lf 1946329107) (lf 1946329107)) (lf 132503030849709) (lf 5839151123) (lf 141304224686305)) (node (lf 102815008776339) (lf 4094124077) (lf 123709890977949) (lf 3277107)) (node (lf 3615787041520735256611) (lf 4899512387) (lf 1117024664621465800) (lf 15436128358))) (node (node (node (lf 1286289) (lf 131951596797976) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 7315497029) (lf 141303419314385)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 279253966913945638) (lf 52232641372183) (lf 3227913)) (node (lf 6241624093) (lf 1135011022027194524) (lf 12913148743045081579550) (lf 3244369)) (node (lf 1368103) (lf 56630151028807) (lf 129758144315562) (lf 11275395112)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1646665) (lf 139104396091627)) (node (node (lf 1695879) (lf 14362771542) (lf 1695879) (lf 1695879)) (lf 8707709976289488486564) (lf 6375989319) (lf 2072701)) (node (node (lf 18143619768329) (lf 139653412798566) (lf 18143619768329) (lf 18143619768329)) (lf 8120639529) (lf 1117012018962432152) (lf 3162395)) (node (lf 6375596055) (lf 140200551866543) (lf 7315677221) (lf 3252619))) (node (node (node (lf 1220741) (lf 13422960712) (lf 1220741) (lf 1220741)) (lf 97318121824393) (lf 128107668971721) (lf 62129856897103)) (node (node (lf 1812111379) (lf 131953610063926) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 123709085556937) (lf 8523595838)) (node (lf 7969822190145161560200) (lf 279256166205571098) (lf 14698496154) (lf 3326247)) (node (lf 123705863938201) (lf 34088618950688) (lf 15571148998) (lf 12214902838))) (node (node (node (lf 110512261243017) (lf 17046683665) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609451) (lf 120410416439491) (lf 62129856946225)) (node (node (lf 99516339626131) (lf 15034024008) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328720) (lf 6241804309) (lf 1157563659344281824)) (node (lf 837756402579759250) (lf 68723570860061) (lf 139103322218653) (lf 3350935)) (node (lf 93469629776035) (lf 565315) (lf 1925227) (lf 16107217008))) (node (node (node (lf 1417373) (lf 12080971816) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 14832738507) (lf 1153054011597586640)) (node (node (lf 87421443301523) (lf 126458467762266) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091751) (lf 51682885550102) (lf 3244301)) (node (lf 12684861595) (lf 4228341791) (lf 141302345474257) (lf 3277149)) (node (lf 56628003282983) (lf 56630687948871) (lf 7584194667) (lf 12482723847)))) (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 40136872591368) (lf 139104127639725)) (node (node (lf 927837191354318982) (lf 15704948842) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 14027448519) (lf 8389361724)) (node (node (lf 252215324504653832) (lf 139653681234026) (lf 252215324504653832) (lf 252215324504653832)) (lf 101717107974297) (lf 52233044189259) (lf 3178785)) (node (lf 12819112095) (lf 860289795624386718) (lf 7248560164) (lf 1089543))) (node (node (node (lf 73735) (lf 1835025) (lf 73735) (lf 73735)) (lf 128105521160357) (lf 8560262142083443769480) (lf 69826438324327)) (node (node (lf 5570224147) (lf 109963645616186) (lf 5570224147) (lf 5570224147)) (lf 3288719401) (lf 8265082710607389065360) (lf 17181958334)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 6241869853) (lf 3260715)) (node (lf 1335331) (lf 5033746499) (lf 15503769766) (lf 13422862408))) (node (node (node (lf 237585) (lf 100065759117336) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 981897982156300482) (lf 508967238280806448)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 6174687252) (lf 3219847)) (node (lf 1946378261) (lf 103916399665325) (lf 1135030266232406172) (lf 3342663)) (node (lf 3020234789) (lf 630853) (lf 61030076801067) (lf 16912523388))) (node (node (node (lf 253969) (lf 117659019165736) (lf 253969) (lf 253969)) (lf 7315234853) (lf 15906513101) (lf 1153054011328954544)) (node (node (lf 118208171548823) (lf 138553095848026) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168998) (lf 14497276054) (lf 3162383)) (node (lf 14832345237) (lf 8523341879) (lf 1153045214430625952) (lf 3244383)) (node (lf 88858040197222780681601030) (lf 118210990497987) (lf 7315742797) (lf 14362001415)))) (node (node (node (node (lf 1597603) (lf 11275477032) (lf 1597603) (lf 1597603)) (lf 252227970163589156) (lf 119311039013063) (lf 1135039063399415980)) (node (node (lf 401425) (lf 17047126142) (lf 401425) (lf 401425)) (lf 7449468971) (lf 62127843434569) (lf 17249050845)) (node (node (lf 119307817394327) (lf 138555109113976) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424628641944) (lf 423388948615282714) (lf 3178789)) (node (lf 855771900802187414) (lf 1144019320927797406) (lf 61029808365639) (lf 1187973))) (node (node (node (lf 1122439) (lf 15704342545) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 12175256455500821782594) (lf 69826438324271)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 680003) (lf 141304359002337)) (node (lf 120407194837147) (lf 104466222637210) (lf 8389369885) (lf 3309873)) (node (lf 6644080675) (lf 13624713411) (lf 136904835915977) (lf 14630821978))) (node (node (node (lf 368669) (lf 119856968712216) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 5436448837) (lf 132507057856721)) (node (node (lf 47830836387863) (lf 15034138710) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 1761367) (lf 3326211)) (node (lf 4093911069) (lf 851282596235411612) (lf 69825364451407) (lf 3293515)) (node (lf 99517413499043) (lf 112163609419908) (lf 495454789460115498) (lf 1105937))) (node (node (node (lf 385055) (lf 128654135607336) (lf 385055) (lf 385055)) (lf 12684992683) (lf 8707854109071898132676) (lf 6577340466)) (node (node (lf 118209782145171) (lf 16107962480) (lf 118209782145171) (lf 118209782145171)) (lf 104465886920854) (lf 123709622509769) (lf 3293455)) (node (lf 2214846491) (lf 69823216705583) (lf 811075) (lf 3178861)) (node (lf 100616656707747) (lf 127008023060679) (lf 8389533805) (lf 1835143))))) (node (node (node (node (node (lf 548883) (lf 16107044871) (lf 548883) (lf 548883)) (lf 100617059360931) (lf 7896134315035445444742) (lf 8389501005)) (node (node (lf 1695889) (lf 12215287862) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 5302214727) (lf 2039929)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 136904298930377) (lf 3162391)) (node (lf 4228112411) (lf 105015911309487) (lf 7181459523) (lf 3285391))) (node (node (node (lf 303109) (lf 12482723857) (lf 303109) (lf 303109)) (lf 92919941079177) (lf 128107132035269) (lf 62129856929871)) (node (node (lf 1712273) (lf 15033876534) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 123709085573321) (lf 69826438225983)) (node (lf 7969822190145161576596) (lf 2287666513556575436826) (lf 14765744282) (lf 3211559)) (node (lf 88521357631641) (lf 34088887451696) (lf 56631426072614) (lf 1474565))) (node (node (node (lf 79790579942186610048679940) (lf 16644186232) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831894059) (lf 120410282221763) (lf 110621361574202983892762670)) (node (node (lf 1946361877) (lf 139650460008506) (lf 1946361877) (lf 1946361877)) (lf 132503030849705) (lf 6107586627) (lf 141303956250849)) (node (lf 120407194820755) (lf 4094124061) (lf 139103053766861) (lf 3309875)) (node (lf 11208532131) (lf 4899512387) (lf 1117024664621465768) (lf 15704342533))) (node (node (node (lf 1679505) (lf 136349643374616) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 7315628109) (lf 141303419314353)) (node (node (lf 84022336846697872777953286) (lf 138552827412566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 279253966913945622) (lf 51682885648454) (lf 3326217)) (node (lf 3394471143134332141588) (lf 1564735) (lf 12913288357382577569822) (lf 3342673)) (node (lf 30239321546787) (lf 56630687899719) (lf 129758144315562) (lf 1474567)))) (node (node (node (node (lf 1335429) (lf 16912449543) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 1433759) (lf 14631207002) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 7449731143) (lf 68726792364093)) (node (node (lf 18143619751945) (lf 131957099724906) (lf 18143619751945) (lf 18143619751945)) (lf 8120639513) (lf 1117015867454455960) (lf 3195163)) (node (lf 6375858207) (lf 140200551866527) (lf 6644342821) (lf 3187075))) (node (node (node (lf 1351813) (lf 14362001425) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 7969930299079227113608) (lf 62129856897071)) (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 132505178579145) (lf 69826371108926)) (node (lf 1269787) (lf 270248416591036442) (lf 1810525) (lf 3162411)) (node (lf 725166411895472272) (lf 32989107322912) (lf 15571148966) (lf 12482723845))) (node (node (node (lf 6198790635083801870468) (lf 17046839422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 129206509461699) (lf 62129856716849)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 5570600981) (lf 3162371)) (node (lf 981871590655615122) (lf 8389107757) (lf 1135030266232520908) (lf 3162439)) (node (lf 1351717) (lf 5167980613) (lf 61030211084363) (lf 16643981317))) (node (node (node (lf 1679517) (lf 100066832859176) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 15906480331) (lf 1153054011597586608)) (node (node (lf 100615582834835) (lf 128657491050586) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 119311441649815) (lf 3260685)) (node (lf 14832345243) (lf 8523341883) (lf 1153045214430691536) (lf 3342685)) (node (lf 56628540153895) (lf 98530627489893313900199942) (lf 68727060930667) (lf 12483354682)))) (node (node (node (node (lf 1597575) (lf 10200743953) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 43985364631560) (lf 139104396091597)) (node (node (lf 1187857) (lf 16107602032) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 13893198023) (lf 68726725247036)) (node (node (lf 252219172996694024) (lf 136355548954736) (lf 252219172996694024) (lf 252219172996694024)) (lf 136901614297269) (lf 52233044189211) (lf 3211553)) (node (lf 10671579287) (lf 1144019321196298414) (lf 6577225764) (lf 1106053))) (node (node (node (lf 188423) (lf 1835153) (lf 188423) (lf 188423)) (lf 128104447385737) (lf 8560262142083443753096) (lf 61030076833871)) (node (node (lf 3422773267) (lf 117660227125306) (lf 3422773267) (lf 3422773267)) (lf 7583703087) (lf 8855378520966094717072) (lf 17181958334)) (node (lf 10404368998033204142098) (lf 103916399583387) (lf 68725718605901) (lf 3309867)) (node (lf 2617548835) (lf 5570617411) (lf 136905372803303) (lf 14362001413))) (node (node (node (lf 368657) (lf 102264782405656) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 1053955576194228418) (lf 62129789599792)) (node (node (lf 30238247673875) (lf 138551887888456) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 5503483924) (lf 3227907)) (node (lf 4093878299) (lf 103916399665309) (lf 52232909938767) (lf 3162443)) (node (lf 10773096719422698307588) (lf 918844288368394372) (lf 495455339820105802) (lf 17046683653))) (node (node (node (lf 385041) (lf 119858042454056) (lf 385041) (lf 385041)) (lf 7315365933) (lf 14832738501) (lf 811091)) (node (node (lf 118209782161559) (lf 139652607492186) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168982) (lf 118761685827734) (lf 3211535)) (node (lf 14832607389) (lf 8523341871) (lf 1153045214162190496) (lf 3277151)) (node (lf 88859811084653856798556166) (lf 127007083520195) (lf 7315742765) (lf 14362402902)))) (node (node (node (node (lf 873787397950718084) (lf 1474577) (lf 873787397950718084) (lf 873787397950718084)) (lf 252224121671548936) (lf 128107132035271) (lf 1135037413930401964)) (node (node (lf 663569) (lf 102266795671606) (lf 663569) (lf 663569)) (lf 4228243495) (lf 62127843418185) (lf 141304224653533)) (node (node (lf 119309428007063) (lf 139654620758136) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424494424216) (lf 414381199000682522) (lf 3195173)) (node (lf 1318945) (lf 4228358193) (lf 61029808365607) (lf 10200743941))) (node (node (node (lf 1237127) (lf 15704662122) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 69826438291535)) (node (node (lf 84672462880915) (lf 128655343566906) (lf 84672462880915) (lf 84672462880915)) (lf 7583703081) (lf 679955) (lf 141304358969585)) (node (lf 102814874558611) (lf 103366643761306) (lf 12839492372788972978204) (lf 3162419)) (node (lf 2886000675) (lf 13624729795) (lf 128108608430249) (lf 1835013))) (node (node (node (lf 630813) (lf 15033630744) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 6241787981) (lf 132507057856689)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 52232641470535) (lf 3350935)) (node (lf 6241394717) (lf 1135011022429913260) (lf 69825364451359) (lf 3342667)) (node (lf 99517413531813) (lf 1630279) (lf 130307900137643) (lf 1187975))) (node (node (node (lf 647199) (lf 131952670539816) (lf 647199) (lf 647199)) (lf 15906218155) (lf 1695823) (lf 2072825)) (node (node (lf 118209782210711) (lf 16644833400) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 136904298930391) (lf 3326223)) (node (lf 2214846487) (lf 69823216705567) (lf 811043) (lf 3342701)) (node (lf 127004935774371) (lf 118211393151171) (lf 7584194637) (lf 15435874311))))) (node (node (node (node (node (lf 548899) (lf 16107233392) (lf 548899) (lf 548899)) (lf 127005338427555) (lf 8486430125394151096454) (lf 8389500973)) (node (node (lf 1302663) (lf 12483723322) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 6375989323) (lf 17249018041)) (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136281) (lf 123709622395033) (lf 3227927)) (node (lf 6375596059) (lf 105015911309471) (lf 7181459491) (lf 3309935))) (node (node (node (lf 565253) (lf 12483436602) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 128107668906181) (lf 62129856929839)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 132505178595529) (lf 8523726942)) (node (lf 7969822186296669536392) (lf 279256166205636650) (lf 120960977551514) (lf 3227943)) (node (lf 123705863954589) (lf 34088887451680) (lf 60480052314150) (lf 1474693))) (node (node (node (lf 79791760533807327459983364) (lf 16912449553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994520702001000833058) (lf 129206375243971) (lf 1974385)) (node (node (lf 10182728842672787832836) (lf 117661166649416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030833321) (lf 6107586579) (lf 1157564759124410608)) (node (lf 120409073901723) (lf 8389107771) (lf 139103053766813) (lf 3277117)) (node (lf 11476967587) (lf 5167947843) (lf 1117020816129196200) (lf 15704563818))) (node (node (node (lf 1286277) (lf 138548666662936) (lf 1286277) (lf 1286277)) (lf 3020251173) (lf 14027432139) (lf 132506789224625)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 252231819058266134) (lf 51682885648406) (lf 3178765)) (node (lf 10805813403) (lf 4228341815) (lf 12913288357382309134366) (lf 3178845)) (node (lf 56627600613411) (lf 56630151012419) (lf 15772237994) (lf 1474695)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 44535120437257) (lf 132507057873069)) (node (node (lf 1695903) (lf 1835188) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 7449862223) (lf 8389492828)) (node (node (lf 31337759285257) (lf 136355146301546) (lf 31337759285257) (lf 31337759285257)) (lf 66524279021593) (lf 1794139) (lf 3244315)) (node (lf 3468267126628559306774) (lf 140200551833775) (lf 7315431461) (lf 3219847))) (node (node (node (lf 1613957) (lf 14362484822) (lf 1613957) (lf 1613957)) (lf 97318121808009) (lf 8560226109437932765320) (lf 69826572574799)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 855780697969082534) (lf 132506252353741) (lf 2097407)) (node (lf 50031738724379) (lf 279255615845777434) (lf 6241869901) (lf 3195179)) (node (lf 1008894837821505680) (lf 4765294659) (lf 127558852591782) (lf 12483338298))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 129207314800843) (lf 62129789829200)) (node (node (lf 702645114753925252) (lf 128656283091016) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691405347) (lf 6241689621) (lf 3187075)) (node (lf 1286173) (lf 8389107741) (lf 1135030266232520860) (lf 3211591)) (node (lf 2751766563) (lf 5167980613) (lf 61030211084331) (lf 16644087928))) (node (node (node (lf 1679533) (lf 102265856147496) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 14027432133) (lf 1085497268139327664)) (node (node (lf 118207768879251) (lf 131956025983066) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 14497276102) (lf 3293453)) (node (lf 12684894365) (lf 4228309039) (lf 1013430876934635680) (lf 3162463)) (node (lf 56628540137507) (lf 98531217785703672605851654) (lf 62129722712109) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 10201735192) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 43985364615176) (lf 139104396091565)) (node (node (lf 139273) (lf 16644472952) (lf 139273) (lf 139273)) (lf 3154468903) (lf 114363102478534) (lf 68726725247036)) (node (node (lf 252219172996677640) (lf 138554572243056) (lf 252219172996677640) (lf 252219172996677640)) (lf 101717107875993) (lf 52232909905947) (lf 3277089)) (node (lf 12819095707) (lf 1144019321196298398) (lf 7248314404) (lf 1187845))) (node (node (node (lf 319495) (lf 15435874321) (lf 319495) (lf 319495)) (lf 128105521225897) (lf 1663051) (lf 61030076833839)) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 712787) (lf 2089150)) (node (lf 10404369013426366930962) (lf 105015911211163) (lf 68725718605853) (lf 3178801)) (node (lf 2885984291) (lf 3615931174303144902723) (lf 132506789404873) (lf 14362386518))) (node (node (node (lf 630801) (lf 109961363914776) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 5167996997) (lf 62129655382064)) (node (node (lf 47830433718291) (lf 139651399532616) (lf 47830433718291) (lf 47830433718291)) (lf 11289668611578869858322) (lf 50583038361620) (lf 3260675)) (node (lf 6241361947) (lf 139100906021037) (lf 69825364451415) (lf 3195211)) (node (lf 95119098552483) (lf 109964384813188) (lf 495455339820105770) (lf 17046741118))) (node (node (node (lf 647185) (lf 15033761832) (lf 647185) (lf 647185)) (lf 11879686315) (lf 15906480325) (lf 811059)) (node (node (lf 100615985488019) (lf 15436873830) (lf 100615985488019) (lf 100615985488019)) (lf 101167352037526) (lf 118761685827734) (lf 3244303)) (node (lf 8117414157133615939732) (lf 8523341855) (lf 843875) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 118211393167559) (lf 68726792478797) (lf 14630838362)))) (node (node (node (node (lf 1089541) (lf 1474705) (lf 1089541) (lf 1089541)) (lf 252227970163589128) (lf 128107668906183) (lf 1135039063399170220)) (node (node (lf 1187977) (lf 109963377180726) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 12396576851988690042896) (lf 16980484317)) (node (node (lf 119309428007061) (lf 139654889193596) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 423388398255423514) (lf 3227941)) (node (lf 2214846489) (lf 4228325425) (lf 61029808136231) (lf 10201636888))) (node (node (node (lf 1368199) (lf 16107044881) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 12175328519692063703115) (lf 69826438291503)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 6107619411) (lf 141304358969569)) (node (lf 120407060603027) (lf 104466155389082) (lf 123709890977997) (lf 3195187)) (node (lf 3422871587) (lf 111063963566275) (lf 136905372803273) (lf 1835141))) (node (node (node (lf 630829) (lf 126454038577176) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 7315529805) (lf 141303419347121)) (node (node (lf 47830836371475) (lf 128657222615126) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 52232641470487) (lf 3178761)) (node (lf 4093878293) (lf 1135011022429913244) (lf 69825364418639) (lf 3178833)) (node (lf 774711505958748292) (lf 56629748359235) (lf 15839617226) (lf 10201653272))) (node (node (node (lf 9961593105864873607174) (lf 136350717116456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 5436465223) (lf 2039989)) (node (node (lf 6715326495144419672198) (lf 16913268860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655849) (lf 123709622509721) (lf 3178773)) (node (lf 4228128799) (lf 69823216672815) (lf 7181492323) (lf 3162479)) (node (lf 100617059377319) (lf 127007486173379) (lf 7584194605) (lf 15436144742))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b2490c3031109 0xeec2ef49238616 0x249e37a807e924b 0x1fc368878f0de9) (w 0x7bc0f889298012 0x24b622583be9257 0x13ba497c3d11195 0xde4354493187f6)) (q (w 0x24d622785229267 0x1846309861100e1 0x24de3aa878d0ebd 0x24e62f481cd0b25) (w 0x184366878d0dcd 0x11442f2493b8012 0x1b363668008927b 0x24fe03086d30dd1))) (q (q (w 0x1e3c38a46f58dea 0x1ba603081a30dd2 0x1c24a0c2ad0395 0x17842f3828908da) (w 0x15162a280709287 0xb924a2c1ed05c5 0xf2c2c8494781ba 0x252e1ee84969293)) (q (w 0x1ada4a6c1490a49 0x384495494f871a 0x1ae4357495181c6 0x255631088f692a7) (w 0x724abc5790bb5 0x1aba4acc45104ba 0x17c42ea46bd8d7a 0x17ac2eb495b8af2)))) (q (q (q (w 0x9742f3495d8af2 0x2586147824692bf 0x1b4c368857b0011 0x258e25c867a8da7) (w 0x16524b2c5770b25 0x1e14399496787a2 0x12e426a47338e22 0x15541f584e492d3)) (q (w 0x1e2c3a8496b897e 0x139424785a08ea3 0xa7c354496d87d6 0x1c9e3c5872692df) (w 0x944b8c5770b29 0xf8c2d04973804e 0x25d631486a887c7 0x15d24bbc31105ed))) (q (q (w 0x8c4b449798962 0x80c17b4969804e 0x25f620084f892f7 0x1a4a4bfc44f0a55) (w 0x12dc26a4981868e 0x1a9a4c1c0270046 0x123435349858c5e 0x25924c4c4e5130f)) (q (w 0x1e3c386498b8bf6 0x1aac24786a88e1b 0x1c2e3c6870a931b 0x1c24c7c3fb09ed) (w 0xf7420949918c2e 0x265624186a69327 0x25da4cbc2ad0125 0xfec2d549998406))))) (q (q (q (q (w 0x26761c4833a9337 0x168a4cfc2030b59 0x16924d0c5770c52 0x26961f289a38aee) (w 0x18a44d3c5770b41 0x264630a89909353 0x1a9a4d5c9730f81 0x17ec34749ad8c7a)) (q (w 0x26c61ee84f6935f 0x14aa4d9c4f30f69 0x1b7437e49b58292 0x1bf63bc86dd80fe) (w 0x13ec3d8899309f1 0x9c01087bd1366 0x1dba4c9c0d30f6a 0x12044ca476f8f1a))) (q (q (w 0x264e4c18992932b 0xd1c4d9c5fb0d21 0x26e61f285a0936f 0xdcc35549bb8afe) (w 0x26fe0f182f6937b 0x16b24e0c9830f69 0xdcc35449c383c6 0x271e14a83aa938b)) (q (w 0xb8a4e4c5f10f89 0xf742d949cb83c6 0x273e0f185b2939b 0x8f24e8c3f709ed) (w 0x16dc2d649d383f2 0x275e33a896693ab 0x15124ecc3f90b55 0x106c27c45458a8e)))) (q (q (q (w 0x151c0a549db89e6 0x14ac29184f90176 0x277e021811693bb 0x16aa4f0c47507b1) (w 0x152c30e49e38802 0x16aa4f2c47900e2 0x81c2d649e78806 0x27ae101823e93d3)) (q (w 0xd761af806b06b9 0xd7e1dd846907b1 0x1e1a3aac78d0ea9 0x1fc32086fb0eee) (w 0x27be1e8859093db 0x27ba4f8c5ed0d1d 0x17c434749f38be2 0x27de1f284e493eb))) (q (q (w 0x91a366c6cf0d99 0x1b9c03046cf8536 0x27e62f589ee8dcf 0x1aca4fdc5e912c9) (w 0x1a0440f49fd8712 0x280606984f893ff 0x10ea501c6331389 0x28162ed85d708b2)) (q (w 0x281e138826b0749 0x1b4237ac6f500fd 0x17ac2c846d18f1e 0x19ea505c5791413) (w 0x31449d4a0d859a 0x1f643cb80950182 0x28462f88690941f 0x1642509c4bb141d)))))) (q (q (q (q (q (w 0x28562bc85f307a6 0x285e25d84bd1275 0xb9250cc2d50cf5 0x13043664a1b86ce) (w 0xf3e1e78590943b 0xb9250fc6330b45 0x18cc2d04a21859a 0x28962bc85929447)) (q (w 0x16ca513c2090b5d 0x12dc33d4a298412 0x28b625b84d29457 0x10ba517c3650d55) (w 0x188c3534a3187ba 0x28d625b84d09467 0x194251bc3d109a1 0x3742734a39857a))) (q (q (w 0x28f62bc89f89477 0x211251fc4b709cd 0xd043494a418cfe 0x291625b89f69487) (w 0x168a523c3dd09c9 0x168a524c57703de 0x17a42c84a4b83da 0x18842bf85a0949b)) (q (w 0x294631486a6949f 0x1a5a529c347104d 0x14b43494a558bf6 0x2966216882a94af) (w 0x1a9a52dc30305c9 0x161c33d4a5d8c66 0x18c03285508b0f 0xf942744a5f93fe)))) (q (q (q (w 0x298e4d7884094c3 0xb8a37bc6f700fd 0x28924a8c2e512a2 0xf944d34a258bd6) (w 0x299e1b686a894cb 0x13ba534c4b9146d 0x7f42d64a6b8802 0x29be2f4866e94db)) (q (w 0x19ea538c0a50146 0x150441a4a738aee 0x2ec19d4a7594be 0x29de04087dd01fe) (w 0x104253cc3650d51 0xf4426c4a7b87a2 0x29fe4d7884894fb 0x27ba540c52d14ea))) (q (q (w 0x13e2541c5770bf6 0x2a1600c840101fe 0x154a543c5fb0c9d 0x1aba544c06300ca) (w 0x2a044208a8b8d82 0xf745004a899512 0x21044a98a889403 0xb6c0954a899502)) (q (w 0x7b440d83190472 0x28c050809f03c6 0x207c53b82e91072 0x260441386930682) (w 0x15a427988230606 0x204296839b0d92 0x2a2442486850106 0x13cc2b4855285b7))))) (q (q (q (q (w 0xb6c069806300ca 0x208c544884d06e6 0xb9433c8a3685b7 0x34c1fd83731056) (w 0x154c2b484f309de 0x194296830305b6 0x208c544884d00c6 0x1a3c2f4867080c7)) (q (w 0x18c05280a300cb 0x212454088410a5a 0x28c296806480c7 0x2a044208065814a) (w 0x25642f042db9092 0x1684319883d0bbe 0x15dc426879b0fba 0x13624acc3dd1072))) (q (q (w 0xf4430284d11426 0xfec00e882b0366 0x205c41389590802 0x13bc07d80f51302) (w 0x1e6c3ee856909e6 0x1a4c13a85e914be 0x1b24544852d0d1e 0x2a2416d80630d0a)) (q (w 0x18e4178a751092 0x211416dc67f103d 0xaf41d5406380c6 0x284e296868e92b3) (w 0x296252fc4b7146d 0x29404f83dd07ca 0x29de296898094b3 0x164a540c2bd0cad)))) (q (q (q (w 0xe2417d4a898bfe 0x2a3e1b286b6951b 0x39437c87850e11 0x1e343bf4a9180fe) (w 0x29c62db8a708eff 0x20ac34785fb1082 0x14b425b84d107a2 0x2a4e53a884900c6)) (q (w 0x1b2c3574a959072 0x2a661dd8454952f 0x240a379c78d0de5 0x13e254dc5770af2) (w 0xfc4cb4a9d8332 0x2a7e1b382e2932f 0x15dc4f74aa1859a 0x2a961a388bc9547))) (q (q (w 0xd6e036806f06b5 0x1c2553c47f09c9 0x1aaa2a4c5490a96 0x2aa61c0854b8ac2) (w 0xe52275c3e509d5 0xbea1cac397011a 0xde419443978412 0x80c1794aab859a)) (q (w 0x1d363c6874c955b 0x186630c806f0c35 0xcfc19c816b1285 0x2abe2bb85a28c37) (w 0xce21dfc44d077d 0x72419c4ab184ba 0x2ad602581209567 0x224d8c0d31361))))))) (q (q (q (q (q (q (w 0x11cc33946d18da2 0x17b434844738cda 0x2ae633a8590956f 0x2aee2ab84bf09c9) (w 0x1bbe03087770ddd 0x2af6150829f05c5 0x1fa55fc4430bbd 0x95419c46f38de6)) (q (w 0x183430780709583 0x2b1612682ae9587 0x4aa563c1470675 0x13ec2774ac98096) (w 0x2b3602584329597 0x16ca567c44f0bbd 0x1bc1b14ad18806 0x164a1b1c1750aa6))) (q (q (w 0x2b4e33b82cf03aa 0x2b560ec81dd04c1 0x2a621afc02f06bd 0xb40ef4a9988d2) (w 0xf6e01783da83bf 0xf621eac02f07a9 0xfc10743d9805e 0x6be05081ae841f)) (q (w 0xb2a0f0c02d03c1 0xf408142cb8146 0x83601f820c8207 0x3fa080c03d0201) (w 0x9944b040ff807a 0x13e01d804e92c3 0x6c2026c03b0099 0x2840d641b18142)))) (q (q (q (w 0xb2605182c8835b 0x33a068c02b01a1 0x29425a40cf8056 0x12ce05284b2896b) (w 0xf5a028c03b00a1 0x10420343d7805e 0x10160208404880f 0x2782204c0410811)) (q (w 0x8c06349e1805e 0x1260108048818f 0x1282251c09d0945 0x8402244a1813a) (w 0x11e0108046808b 0xfba24fc09d093d 0xe41f843ef8072 0xfb601c83ec87e3))) (q (q (w 0x7ca0fbc03703ed 0xdc0fa41f3806e 0x39601a80e483eb 0x752074c03501d1) (w 0x2640d141d5804a 0xafe04d82be8347 0x26ea073c03501cd 0x545424ad78c42)) (q (w 0x24ae01b892a950b 0x2256cc57912c5 0x1b5c00446d58daa 0x1b6636c80088daf) (w 0x182004c6db0011 0x1bac03046db8dda 0x18637880608dd7 0x1fa376c6f900fd))))) (q (q (q (q (w 0x1d1416b407f8df6 0x1be63a082d68de3 0xb5a37dc73d05ad 0x1d0c16b473d8e7e) (w 0x1c163c6870485af 0x1cb2391c78d0e45 0x1e3437d472d8f1a 0x1c763c7871c8df7)) (q (w 0x1d5a397c78f0e5d 0x1e3c3b4473f8f1e 0x1cf63c7873c8e83 0x1c02371c78b0dc5) (w 0x1e2c38347018f16 0x1c7e3c5871e8e0f 0x1be236ac78b0da9 0x1e1436b46f98f16))) (q (q (w 0x1b6e3c286da8daf 0x1d6a376c7850dd9 0x1ddc36c47438eee 0x1fe3bb807e8db3) (w 0x1caa372c74b0dc9 0x1d2c38c472b8e96 0x263a580088e33 0x72030c74b00c1)) (q (w 0x22c00e403d807a 0x1d163c8801c8117 0x72018c0310039 0xfc00e403b8076) (w 0x106020801c807f 0x72043c0870039 0x1f6c00e40898112 0x1d5e3ee801c8e97)))) (q (q (q (w 0x723adc7f70039 0x1f8c00e47698fda 0x1e163ff801c8eef 0x723c5c7df0039) (w 0x1fc400e478d8fce 0x1e46401801c8f1f 0x723edc8130039 0x1fec00e47dd9016)) (q (w 0x1f8e407801c8fbf 0x723f3c7e90039 0x201c00e47e98fea 0x460088092803b) (w 0x24a009c0130125 0x1e540494015802a 0x12601980488127 0x11a022c0330089))) (q (q (w 0x25c02440478066 0x11604b80448093 0x13a023c097008d 0xa4026404f8052) (w 0x1460148050809b 0xc23a2c01f0e89 0xa401d40318f26 0x1d2e3cc874a8077)) (q (w 0x24a3abc79b0ead 0x1eec3ad40938f36 0x1da63d787688eb7 0x1e123bbc7a30eed) (w 0x1e7c3c547858f86 0x1e363d3878c8f17 0x1e423c7c7b30f1d 0x1f5c3ed47918f8e)))))) (q (q (q (q (q (w 0x1e6e3e787dc8f2b 0x1f8a3ddc7bf0fbd 0x1eac3f347c78fa6 0x1f6e3db87e88fa7) (w 0x259200ec7cb0039 0xbfc4a247dd83a6 0x179a3efc2cd06ce 0xe9213ec5df04fa)) (q (w 0x187a3f1c36705fe 0xb9a3f3c5df04fa 0x7b433d85a509c2 0xfc2d944e18aee) (w 0x9dc2f047e98082 0x14604f80508fdb 0x177a3f8c95511f1 0xde435547f58cb2))) (q (q (w 0x17ec2f8890c8fef 0x1ffe2bc85908ff7 0x1642401c9bd1139 0x244a403ca9b0be2) (w 0x18842ea480b8ffe 0x204e2f88912901f 0xdb4355480b9016 0x287a401c80312ab)) (q (w 0xf427a4a1f8afe 0x16dc2d54adb8082 0x2b7e56185de95bb 0x2b8612e8ac30bc1) (w 0x882571c2070b65 0x22a2572c30f0086 0xc144274ae78be2 0xc3c4294ae9860e)))) (q (q (q (w 0x186a574cae910da 0xd1c1d24aeb84ba 0xb8a577c36715db 0xc144424af1859a) (w 0xc2c4354af390d6 0x2bde2be892895eb 0x2bda57cc70d124d 0xf4c2684af78af6)) (q (w 0x2bf638386f695f7 0x4ca57fc3cb07dd 0x4c3ad4af995f2 0x20c641880150022) (w 0x1b9a580c3671161 0x4c449d4b0388ca 0x2c1e06982f4960b 0x19ea584c6d70e05))) (q (q (w 0xdec37a4b0b8af2 0x15fc33d4b0d86fa 0x2c461bc82e4961f 0x287a589c2bd0ca9) (w 0x6d40fb4b1583da 0xbd20fbc221043e 0xaf41d24b1781ea 0x7ac0f389289633)) (q (w 0x1614262867a9637 0x2c7607a84f28b0b 0x1bd258fc6211471 0x193a590c8370ffa) (w 0xdf43554b238c46 0x1824030877c964b 0x2c9e26386d48efb 0x2ca625d84bd0d99))))) (q (q (q (q (w 0x133633a84cd0b29 0x2cae47b862911f5 0x2bea596c6231265 0x18ec3544b2f8a5e) (w 0x2cce2bd843c9663 0x2cd62bc85f30bad 0x87a59bc043082d 0x4401f4b398086)) (q (w 0x94c2f04b3b802a 0x4d43998248967b 0x2cfe1e885968e67 0xb9455e8afd01cd) (w 0x12ec1e384d095fb 0xd040968328878f 0xa5414f821a9683 0xf444eb84d09687))) (q (q (w 0x2d16096852493af 0x2cea5a3c3d109a9 0x269a5a4c2090806 0x12dc4734b4b87ba) (w 0x2d3e06984f2969b 0x1b425a8c1c904bd 0x23e25a9c4bb097a 0x15f43694b558c66)) (q (w 0x2d5e1fd85b28da7 0x2d6637383c70da1 0x259a5adc0c50182 0x16dc4cd4b5d8aee) (w 0x2d861e8841296bf 0x13e41e883dd0821 0x2d96062811696c7 0x2d9e44986231129)))) (q (q (q (w 0x2da644a86291121 0x1bd25b5c5791125 0x2d644934b6d87a6 0x157c4d64b598de6) (w 0x2dc624684e496df 0x9224c4c55f1311 0x61c19445d38ba6 0x2dd6303893e96e7)) (q (w 0x8c01089930225 0x2dde31989069327 0x2de605484c309cd 0x1dda5bdc0130f35) (w 0x5fc08a4b7d8026 0x2bc09a4b7f8312 0x285c2684b818306 0x275c1e88605039e))) (q (q (w 0x54009878c93af 0x12ca50bc81f0022 0x181c3484b8388ce 0xb5409a4b858692) (w 0x2c425c3c3270656 0x181c3ee4b11859a 0xdf41bd89269713 0x2e365c08aaa9717)) (q (w 0x24ea5c7c2430bc1 0x2e462be857b08ca 0x16ca5c9c1ed15e1 0x1bb438b4b958416) (w 0x2e660218412972f 0x251a5cdc1e31399 0x1cb41244b9d86f2 0x2e8624a8454973f)))))))) (q (q (q (q (q (q (q (w 0x2e8e1dc841907a9 0x148a5d2c0ab065d 0xfc25d3c5df0d3a 0x10c59b84150786) (w 0x2eae25b84e49753 0xae615c86030ca1 0x68a5d6c4c109c9 0x2a40734b97972e)) (q (w 0x2ec625c84d0975f 0x2ece1b4836b1251 0x10425dac6e30dd5 0x11a41ea4bb787ca) (w 0x79c2d143d58776 0x140c58e4bb98b06 0xa5414f821e9777 0x2efe3018690977b))) (q (q (w 0xd2c34943498692 0x24c627d89309783 0x2f0e1e6852f09a1 0x1dd42b184b9127e) (w 0x1d925e2c6ed124e 0x2f2624f8bc780c2 0x13a25e5c6230d51 0x15d25e6c039006a)) (q (w 0x10425e7c0a1014a 0x18c43544bd1879a 0x15ca5eac37b17a7 0x2f5e05080a500c6) (w 0x2f6604e809b0ca9 0x2f6e4ca848b14f5 0x10125eec75f093d 0x158a5efc3bd092a)))) (q (q (q (w 0xad41d246fd8dfa 0x2f8e2fd865697c3 0x2f960db82670491 0x1a9a5f3c4b90a35) (w 0x105c4144be98ab6 0x26b25f5c09d012e 0x5401e4bed8ab6 0xa741734bef8026)) (q (w 0x63449342e785ca 0x3fa5f9c48b17e3 0xa744d04bf5832a 0x193c206859097ef) (w 0x103631485770bf6 0x127a5fcc93f17e5 0x16442458bfb88b6 0x2f6432786f30ebe))) (q (q (w 0x2fdc0c685770bf6 0x122c20680390d52 0x2fe2206c6290d4e 0x10342d04bf78072) (w 0x1c2206c5770c52 0x1494295817508d6 0x4c00887ba97f3 0x11745e44bfd906a)) (q (w 0x1a44347834f069a 0xb9c1b886f297ff 0x6841d64c0185ca 0x6f41234c03869e) (w 0x9ec19f4297852e 0x3744344c058676 0x30261dc8408980f 0x24a61f483eb1251))))) (q (q (q (q (w 0x302e036806b0c39 0x3036303834d0d2d 0x72607c1970725 0xf2c49d4c118bf6) (w 0x26f260ac3d31827 0xaf43f14c178aae 0x15ec2be893a8fc7 0x306e33a84d49833)) (q (w 0x1b3260ec3d10f65 0xb2260fc57b0afa 0x752610c5ad054a 0x482611cb290e36) (w 0x16242684c25833a 0x163426a4c278cf6 0x309e613868e9853 0xb8a615c42f0f1d))) (q (q (w 0x96c2f04c2d86e6 0xdfc55e86a8985f 0x30ce1a386909863 0x19424c2c55f1309) (w 0x28b261ac2b5157a 0x28b261bc16302be 0xe9c61cc15d02b2 0x117451a4c3b986e)) (q (w 0x1aec3574c3d88b6 0xeac0ad83a4987f 0x310602187b282b7 0x10ea621c2fd0471) (w 0x311e2448c458762 0x1814624c5390d1d 0x1d1e36d87469897 0xa425884fb0869)))) (q (q (q (w 0x2ac0994c4d805e 0x3146230868e989f 0xb94629c18b0d55 0x12542d94c558702) (w 0x316631c86f298af 0x257262dc34114ad 0x263437e495d8c46 0x1e643c98c5d8d56)) (q (w 0xf745b087b298bf 0x318627984f909f6 0x28d42cb8b910b29 0x2e463cc8793003e) (w 0x318e1b880e305c9 0x319612d838b067d 0x13ca633c72703e9 0xaa42f04c6989fe))) (q (q (w 0x31b624585a098d7 0xce2637c25b067d 0x19fc3d34c718716 0x12e429884d298e7) (w 0x37427987da98eb 0x2c0ce81230f16 0xac014800f001a 0x30545c84c7781a6)) (q (w 0xc643bb81e50426 0x1edc06e80e10f3e 0xd3c1a682dd09e6 0x31dc1d383ab0682) (w 0x1e4c015801f005a 0xb9406982e30f32 0x3c34087c70f56 0x31de3d3800b001a)))))) (q (q (q (q (q (w 0x134263cc5310d25 0x16440e7846516a6 0x249c49f83d312e2 0x7c2d285a3091a) (w 0x1f3a63dc7990f26 0x1e9c3d583030cfe 0x1f5a63bcc7718fb 0x1eac63fc373151e)) (q (w 0x1eac63f8c769903 0x31fe1e584d098ef 0x2a2c3e54c838daa 0x321e3df89af190b) (w 0x1e2c644c0dd05d1 0x1f2c36085709917 0x1a441d385fb033a 0x1e9c34087c718fa))) (q (q (w 0x3236005800d001e 0x1a3437589490da9 0x7c5478c8d069a 0xb4433b87990f26) (w 0x1efc29c853b059e 0x1a043e38c870a5a 0x3c3d387ab18ee 0x1ad24a4c00b001a)) (q (w 0x9bc37a46b58d82 0xe9c1d282950302 0x1a44354898d0d56 0x31f43cc8793003e) (w 0x14ec4a487d706e6 0x1eac34087c70a72 0x2c006800f0f4e 0x16441a68c129293)))) (q (q (q (w 0x17ec4a4853b0a72 0x1e643c9801f135e 0x1f1c16782d10cee 0x1e9c3d58c770d02) (w 0x304e007800d0016 0xf7421b83cb076d 0x12c421685230daa 0x14e43c7875b0dd6)) (q (w 0x1a3c4f7852d0a62 0x3c006801f0016 0x1e643c9802f0052 0x181464186ea990f) (w 0xd3c1a68c870d1a 0x19dc3cc8793003e 0x1f1c16782d10cf2 0x3c3d387ab0d02))) (q (q (w 0x1a4a641c00b001a 0x304c3e58c831292 0x1e9c63b86810f8e 0x1efc005800d001e) (w 0xf4460d89ee9293 0x306e34087a69827 0x24ea63bc5fb1825 0xd3c1a685390152)) (q (w 0x15ec34889af05ca 0x31dc4f786770afa 0x31f43cc8793003e 0x1f1c2fd87ab1902) (w 0x2c006800f1836 0x133c1d181109907 0x1a445ff85910cae 0x19dc24585fb135e))))) (q (q (q (q (w 0x28ec06e82e509d2 0x141c3db878b096e 0x1f1c641878f09f6 0x1e6400f87bf1836) (w 0x34005894918fa 0x320e64087ab001e 0x3742e08a3109d1 0x1edc3c5831b096e)) (q (w 0xa427d85070962 0x1eac6398949005e 0x3c16e8c830f96 0xac016800b001a) (w 0x2a436a4a318f4e 0x19dc2be857b05ca 0x28c43d98c1313de 0x7c29c87bf0dd6))) (q (q (w 0x31f464087990f26 0x1f1c1a6834f0f56 0x3c3d383410d02 0x1f1c347800b001a) (w 0x3400787a70d02 0x28c43df4c738016 0x3400783410f1e 0x6d41714a318016)) (q (w 0x134433c84cd1652 0x1b9c51883d109b2 0xd34639868d0c0a 0x7c34087c7069e) (w 0x32043d387990f26 0x3c006800b18fa 0x1a043e34a318f56 0x2c3d3869318e7)))) (q (q (q (w 0x321e518800f001a 0x3236209847f0941 0x85c1e88c8f882e 0x1ce46418291057e) (w 0xe9c0ae893f0ec2 0x320451883a504de 0x321c232801f18fa 0x11fc3794c918f32)) (q (w 0x86415984170826 0x1b541e2859503aa 0x5f433b82d1059e 0x1c7c64882e905c6) (w 0x57423286eb0dce 0x1e4c00f826f190e 0x28c41d383a50f32 0x321e63e8c810f56))) (q (q (w 0x1e9c648c69118e5 0x324e007800d0016 0x8ea643ca31190e 0x3256014802d0b82) (w 0x19ea649ca311925 0x1f6a64bc2d1097a 0x320461d87bf09f6 0x34005894918fa)) (q (w 0x140c3ed4c99801e 0xb9406a80e10f3e 0x2c4a48c7d05a2 0x32043d5800f001a) (w 0x252427d87be9937 0x1bcc5818b58993b 0xba4274848b03ca 0x7c06e819f1476))))))) (q (q (q (q (q (q (w 0x1eac63e87990f26 0x1efa581c4b71902 0x3264581879f0a0e 0x324c13787770566) (w 0x32743db8c9b074a 0x28c41d38c870f1e 0x3c006800b1292 0x322a4a4cc7d1902)) (q (w 0x325412081e30632 0x32743db89490b82 0xe941588c870f1e 0x1e9c014802d1462) (w 0x1f2c64087ab18fa 0x3c006800b1906 0xa7414883a48f57 0x28c610782fa9293))) (q (q (w 0x1ada581c2ad041d 0x3d46344b598712 0xf0e1e184d498d3 0x13e2165c2a70595) (w 0x6043554c7d85e2 0x2d643eb4c8182fe 0xb743e38361081a 0x2c01687a70d02)) (q (w 0x19c015800f001a 0x320e17e87ab00d2 0x80c55682cb0471 0xa4016830b0f46) (w 0x321e17e87ab00d2 0x1f0a645c4b709d1 0x320e3238c83190e 0x1e8c2dc82030479)))) (q (q (q (w 0x1eac014802d0616 0x30941d44c8785fa 0xac014836505e2 0x12a46154c258f56) (w 0x3c43db809307ca 0xf7461282f501ea 0xac416281e30b4a 0x2c0168241047a)) (q (w 0xbc014800f001a 0x13d2612c5770f56 0x1f6c615c0f509fe 0x3400583dd07ca) (w 0x1d92649c7ab001e 0x120c25080450dca 0x324c2d084110826 0x1ecc4f783d10c0a))) (q (q (w 0x1f1c1a08c250b82 0x1e8c3cf868105ba 0xb4185830d0f4e 0xac007800d0016) (w 0x1e142bb87cb05fa 0x2c64187cb190e 0x1b963df800f001a 0x1b943e7867f0f19)) (q (w 0x1b96006800b001e 0x1da23d1c4b714c1 0x155c3554c258712 0x321e1bb86f49907) (w 0x112649c3df0825 0xcd42f04c958dbe 0x14b4298875b0a4a 0x2c34885e90d26))))) (q (q (q (q (w 0xd841a0800f001a 0x28443c8806700d2 0xb741a086810f8e 0x2c016802b0f4e) (w 0x1282015c00f001a 0x155c273402d932a 0x1ecc1e88bb69933 0x1efa5dbc4990962)) (q (w 0xe140494c9b8962 0x19ba64ec7ab070e 0x328624c8c9f8562 0x3262651c6330d51) (w 0x31ac1074c99897e 0x3296206801c98d7 0x329e06d80d71251 0x1aaa654c0fd05f5))) (q (q (w 0x3f45184cab8aba 0x28c63d5800d011a 0x1f1c19d834118f1 0x3c006875b0d02) (w 0x3c006878d0016 0x19c2cc8a31029a 0x118449f4a318016 0x1f742c8868f069e)) (q (w 0x15dc3cc801f0d22 0x32be29b8692995b 0x18143738cb1869e 0x249c3798cad0c0e) (w 0x1aac354855d0c7e 0x7c00586810f8e 0x1e643c9800f001a 0x32743eb847d0f1a)))) (q (q (q (w 0x1eac51883650712 0x3c006875b0eee 0x3140b24a318016 0x14cc09781658342) (w 0x19ec16a86d50dd6 0x7c25c83d30796 0x324264ec7990f26 0x3246007800d0016)) (q (w 0x34005834718e5 0x1e9c6488cad801e 0xc4c64e878a9923 0xac007800d0016) (w 0x32763d787ab0aee 0x1e9c64e82d312c5 0x324a64ec7af0aee 0xdac1d24c938086))) (q (q (w 0x7ac1098439124e 0x1e643c989a3076e 0x12c42e244398aee 0x10e41ee842d0862) (w 0x1b34649878f09f6 0x119449f86e70f7e 0x135426880c50182 0x1e2c4b881cf0972)) (q (w 0xa400f83150626 0x1eac3cc8793005e 0x32442cc802b0dca 0x1d6c5188c9d0f5e) (w 0x3c006800b0eee 0xa43038c728053 0x28c43d78c910f4e 0xa6007800d0016)))))) (q (q (q (q (q (w 0xa4017ccad0f4d 0x1ada014ca310f5e 0x10e63d584f305da 0x1acc0a585690a49) (w 0x10c63082ed01fa 0x10e43df84fb0f66 0x1e9c189878b00ce 0xac3d587770052)) (q (w 0x10e6007800d0016 0xe9c31f819f18bd 0x28c6017836d14ce 0x1e2c51884390fad) (w 0x1b943d787a70626 0x3c006800b0056 0xa428787ab09b6 0xa45ac87aa8053))) (q (q (w 0x2c006878c8873 0x96c3c847af801e 0x19945118093055e 0x13bc2ba83dd07ee) (w 0x2c27d8c4d0962 0x28c62bb800f001a 0x181401680c5178d 0x27bc59b82730226)) (q (w 0x1ecc1e889670086 0xbbc07e81ad1462 0x19c00f80d305da 0x1e2c3bb85770f32) (w 0x1a043e3840d0f96 0x1efc63487af0052 0x1eac37284390fae 0x3c006800b0056)))) (q (q (q (w 0x318427d8c408053 0x1e2c3bb802909e6 0x2c3d587bf18d2 0x31ea014c00f001a) (w 0x87410f81d30566 0x36c06b81a11636 0x1e4c00f8113022e 0x13541e585770f32)) (q (w 0x173421f4067896e 0xedc39f859108b2 0x7ac58d89270796 0x268c2d080db01ae) (w 0x1e643c9801f09d2 0x2c3bb857712da 0x1edc25b800f001a 0x7c65344398052))) (q (q (w 0x25922e6c7990f26 0x8540d0853d16ea 0x1354033811107a6 0x24a43a080c1145a) (w 0x1e643c9801f124e 0x7ac0f385cd096e 0x45410b83aa8f5f 0x1ebc0cf818d1463)) (q (w 0x7ac0f385cd147e 0x1ddc2bb896d0dca 0x12dc007800d0016 0x1ebe21c80290f6e) (w 0xe9c35b802f1849 0x67c2b0818d0fae 0x1eac007800d0016 0x8645b68b9096eb))))) (q (q (q (q (w 0x1e4c00f82b70566 0x73c4944b6d8f32 0x2db41d5821b0542 0x44408a80c50182) (w 0x1b943cc8793003e 0x3c006800b0eee 0x86a5c8c0290f6e 0x1f5a612c2b703a6)) (q (w 0x1f5e31f862d190a 0x2dd45c881a118f6 0x10e425b896d147e 0xa43db85770b46) (w 0x143c3c587af184a 0x3c006800b0eee 0x1b0c3e34b758dca 0x1f2c29d8bb70ce2))) (q (q (w 0xac415e8b6d145a 0x87410d85e90212 0x1f5c2e681cf12ca 0x168c5ba80db01ae) (w 0x1e2c4b684390f5e 0x2c3bb85770dca 0x12dc287800f001a 0x1e3221cc0290f6e)) (q (w 0x1eac21c85cd8626 0x3c006800b0056 0xac2e687aa8873 0x1ebe007800d0016) (w 0x2db43ebc559147d 0x31410e821b0212 0x36c3eb41098182 0x2db663a8c728faf)))) (q (q (q (w 0x1e4c00f8b1b0182 0x1ddc2bb896d0f32 0x12fc007800d0016 0x2dd601487b70fae) (w 0x28b44938533127d 0x168c61281091686 0xc744b687d716ea 0x1e643c9801f0d0a)) (q (w 0x1edc25f802b0dca 0x15dc3d7878b0052 0x1ddc4b883cb07a6 0x426007800d0016) (w 0x4243e783150f19 0x2c006802b0f56 0x14bc49f4109801e 0x1bcc03380c516b6))) (q (q (w 0x7c0f58215124e 0x73c0e987990f26 0x87c08683aa80cf 0x30449482b30542) (w 0x1f3e3cc8793003e 0x2db25adc2d5064d 0x19c4d185a30f9e 0x73c3d3896d0fae)) (q (w 0x1b943d7878b0212 0x3400587770aee 0xa43db84bf001e 0x3400584390eb6) (w 0xbea014c7bf001e 0x101c27c406781a6 0xa4188878c8213 0x1eac007800d0016))))))))) (q (q (q (q (q (q (q (q (w 0x16e44cf40298056 0x1ebe0ca81008873 0x181c3dbc34d0d21 0x2c60d87c70f9f) (w 0x27523ebc00f001a 0x2b9410d878f03c6 0x2b96007800d0016 0xf742db84130f65)) (q (w 0x78c10b85b30b5a 0x16dc258866e96db 0x2db410e80430f1e 0xac42f485890f7e) (w 0x1a442fd87cb15ca 0xc543cd83110eee 0x2c01587ab0f4e 0xa43e1800f001a))) (q (q (w 0x326c33747bf8dca 0x2db601487c30b6e 0xac43df8595183a 0x17a42fd87cb15ca) (w 0x1e6c18887770d22 0x1eac3d386e5062a 0x3400587c70056 0xc5601487c3001e)) (q (w 0x1a4c29d8bc70941 0x18143eb8799003e 0x163c59b841308fe 0x1ddc15e83150432) (w 0xac3d587a70622 0x3c006800b0f8e 0x1efc5b6878e8f7f 0xaf43e586910bd2)))) (q (q (q (w 0x1e9c18887770562 0x2c3e3802b0f56 0x2db23dfc00f001a 0x17ec3e585b71842) (w 0x1e9c18880690bd2 0xa43e187ab0056 0x10c6468b3680d3 0x1ecc5b6c76115cb)) (q (w 0x18142c78069127e 0x1efc60186910bf6 0x1ddc3cc801f062a 0xac3d587a70622) (w 0x3c3e387d70dca 0x1e3a18ac00b001a 0x7c34689d700d2 0xc443bb87990f26))) (q (q (w 0xac3d5834f0fae 0x2c006800f0f8e 0x24ea034c7a7062a 0x2cdc060868f08ba) (w 0xf44609857d0af6 0x1e643c9801f13de 0xd3c3eb83110eee 0x3c3e3802b0f56)) (q (w 0x1e9c18a800b001a 0x120c51c46e580d2 0x1e6400f84a317fe 0x82c56380928947) (w 0x2b742d683f905d6 0x128c54087cb0b6e 0x14e43ad893f0ec2 0x1f0c3cc801f0a62))))) (q (q (q (q (w 0x1f5c18887770052 0xbc3b487c7069e 0xc541a0802b0f56 0x1b943c780690f4e) (w 0x7e007800b001a 0x34007868f0f8d 0x306c00f80690016 0xa60f18c24803f)) (q (w 0xac00f85cd0f3d 0x1eac007800d0016 0x3607e82f48017 0x74c007c1cf1275) (w 0x139c0c08110803f 0x2d0c2d1402b81b6 0x1f74007402f83d6 0x122c273400f92ca))) (q (q (w 0x16dc217406989d2 0x10fc1db40938962 0x128e4b683e9062b 0x17362b083770d59) (w 0x1ab631487e90f09 0x1a9a372c48117e1 0x2c35647938aae 0x1e6613c825e8d5b)) (q (w 0x18423cfc16b0295 0x2c4a146118016 0x1c600580708f4f 0x26422a2c00b0a89) (w 0x2c4f247ab8016 0x1efe0058ac28f67 0x152230dc00b0c35 0x2c3f445498016)))) (q (q (q (w 0x10600580408f87 0xfa3e5c00b15b5 0x2c045403f8016 0xf6005803c8117) (w 0x2b7a043c00b010d 0x2c04447d78016 0x1fa60058aea8113 0x2cea4a1c00b15c1)) (q (w 0x2c5a449918016 0x27960058bee93af 0x2eb2005c00b17f1 0xaec37a4ac3875e) (w 0x23745c988b4958f 0x54008878a95b7 0xb8a3c5c8170026 0x1b524e7c379139e))) (q (q (w 0x10256fcc97059e 0x16b42d583f50412 0x9c012859695c3 0x230c54f88ae95d7) (w 0x320414a89269677 0x1f4a5a4c6a9131a 0x208c0098011002a 0xf3e30283ce96eb)) (q (w 0x16e45c8c2010b59 0x6140ab8af8975b 0x19ea57cc51f0a32 0x1b4c0998bb785a6) (w 0x1bdc49387110daa 0x2ac0a982a10dda 0x2f9c3558489030a 0x59c0a541858a32)))))) (q (q (q (q (q (w 0x13162628b26978f 0x1a4c300834b0dcd 0x250430d4b278d1e 0x1b743c44941850e) (w 0xd4c1aa807097df 0x2fc612e85e486ab 0x2fe617b8b0305e9 0x2272601c5eb0ba9)) (q (w 0x29d42b74c1b868e 0x177a53ac0a50142 0x10d2204c409077a 0x10b2604c4331812) (w 0xf041e8882b0812 0x17c441e84b709a2 0x214296868f0bd2 0x166426d80a5013e))) (q (q (w 0x28453a88490ade 0x20d2204c835014a 0x2a5405280a10ade 0x1b5c16b44098812) (w 0x80c18b823e94eb 0x15ba051c0a3013e 0x20d405280a11526 0x3076298868e952b)) (q (w 0x209a610c149104d 0x17c42c94c419302 0x317e0a4833c989b 0x8b617d822d05e9) (w 0xea2630c26f0749 0xddc62c4c738c96 0x1aac35386e706ea 0x321621b852298f7)))) (q (q (q (w 0x148a646c681142d 0x123c3274c9188a2 0xd341d24c9b8902 0xd3429c8a0e993b) (w 0x1a44347857b0afa 0x21042fd8c7713de 0x31de4ff88490d82 0x15f429c8271141d)) (q (w 0x1a4434785970af6 0x329e1e889ef1826 0x15ec2be8a0f09a9 0x132c6204cad8cea) (w 0x6e43ab867b0292 0xb459b81d50366 0x18437787650e42 0x212404a8797018a))) (q (q (w 0xcb461044cb93fe 0x1b540d981b70eae 0x19e425d84bd0dd6 0x29f426a853b0d1a) (w 0x148c09684510996 0x1f6404a87970a4a 0x32b42f8883d0bf6 0x20ac1e886050c0e)) (q (w 0x18c052856f09f6 0x27fc424882f0142 0x1d5e2988bb08997 0x32b44b384cb1062) (w 0x213465386050c0e 0x13ec41583d118ee 0x20c04080850ade 0x27fc42480a50142))))) (q (q (q (q (w 0x132e5eb8063105e 0x134435383cb0309 0x132c40b418589a6 0x2543cb81848997) (w 0x132c2ab84b70fb2 0x21343608a62830b 0x6164ff8849030a 0x63a41ec9ff14fd)) (q (w 0x36c2b08c8106ee 0x298e31f86a8831f 0x2dbc4938a7d86ea 0x20e253fc7d9012a) (w 0x4dc0c78a7f14e2 0x9d436d893f0e22 0x1a4c347898108c6 0x134c06080c509a2))) (q (q (w 0x1b0442684090a16 0x1e5c41e88410d8a 0x136c4ff8849012a 0x61426584b7102e) (w 0xdd41bb8926826f 0x2dc20c2c7d9012a 0x266440d418f891e 0xfac23f88391626)) (q (w 0x36c2b084e6907b 0x2cde3e7893e94e3 0x14e429d80950f2e 0x2dc64ff8849026e) (w 0x2b841a3894d104d 0x20e414a85b7074a 0x61453f89270d52 0x1024538850b16e2)))) (q (q (q (w 0x1f6404a884d0d8e 0x20c429684b709b6 0x20c04281370a62 0x212440b86850102) (w 0x294a570c4cb13fe 0xa8435b83a50712 0x249c24f82b50caa 0x21243ec80950ec2)) (q (w 0xd345df4a5393fe 0x6344ac804896e3 0x36c0cf84e7022a 0x2dc449f86e114a6) (w 0x21042b7850b0816 0x2543cb8ae10d82 0x12dc26d80a50142 0x4dc29c853b0a5a))) (q (q (w 0x27fc42488170d0a 0xe2417a4a538996 0xd1c40f88270622 0x26cc1ce83a3074e) (w 0x1392570c2bd1036 0x207c329883d0902 0x1a4069818f0d1a 0x20f454783a4907b)) (q (w 0x2134360884115c2 0x294c034898901a6 0x27fc4248137096e 0x1de42b2483d8996) (w 0xdcc1b88a538dba 0x1f6404a83a506de 0xdcc5a483a695c3 0xe9a5dfc7d9012a))))))) (q (q (q (q (q (q (w 0x2efc2b2819f06e2 0x9bc030893f0ef2 0x1a4404a879715c2 0x1a451d89ff1092) (w 0xdfc3544ae181ba 0x28c40fa4bbf8c62 0x2fdc49382e9033e 0xb3c3778729127e)) (q (w 0x1f643cb86e71802 0x25bc1744a31812a 0x28c403d836f0aca 0x300433b8adf07d2) (w 0x18437386eb0ef2 0x13a40348ae1069a 0x20f441180dd1476 0x205c3ec80950f2e))) (q (q (w 0x14c429d84cb096e 0x27fc42481370a72 0x285c5208817061a 0x4de0408083010a) (w 0x29fa41ec52d0ae5 0x20e4300834f127e 0x14b4549868f0d26 0x1e5c5388b710ae6)) (q (w 0x205c05280a1012a 0x21242658137096e 0x1944244a3193fe 0x4dc518884113fe) (w 0x4dc05280a10ae6 0x1acc1c48c4080cb 0x28c606e88230d67 0x9d450782cf184d)))) (q (q (q (w 0x134c349868f08c6 0x134451884e9075e 0x208c26584b7102e 0x2842b9852d0d66) (w 0x4dc032884d014a 0x20f2032c9ff1092 0x20aa09bc0a50142 0x2f3c265c50714be)) (q (w 0x4de09b8bd700ca 0x13a405f80d30245 0x28404f8a59145a 0x18e031856e813f) (w 0x20bc27f80a50142 0x132e03284cb0d67 0x20e240bc9cd09d1 0xf042658a95013e))) (q (q (w 0x19435984b7146a 0x141c541882a813f 0x27c29680a50ade 0x19436088410142) (w 0x132e09b89ff1092 0x20f630182bb0ca1 0x126c20a8b130089 0x27360c584e30aca)) (q (w 0x1adc34683650751 0x68c37982b50ca2 0x27fc42487d9012a 0x194434683a8941f) (w 0x206c10185b29463 0x5f44118a31057a 0xf8450780e30312 0x1c5c4e684e507ba))))) (q (q (q (q (w 0x1bac36d876f0dc6 0x2543cb883d0dce 0x14ec25b86a3020a 0x141c41585310a72) (w 0x27c29680a50ade 0x1acc36088410142 0x4dc4ff884900ca 0x1a421f0c4cb1072)) (q (w 0xe24413834718e6 0xd94071817d1046 0x273615a8ac6907b 0x283e3ec80950f2e) (w 0x1b9c0d1834d0751 0x212404a87970e26 0xe244114a3193fe 0x209e1a38303104e))) (q (q (w 0x1c5c0d183a90756 0x20f45078b710db6 0xf840c786b706ca 0x12dc08280950f2e) (w 0x210404f85390a76 0x1acc35f88450d82 0x4dc4ff884900ca 0x1adc1b28a3087c3)) (q (w 0x1a8c50785650ede 0xeac41386b68acb 0xc0c17448278752 0x78c1018823107b) (w 0x209c15e881b0b66 0xf742b2818d0302 0xf8451f84e900d2 0x14c429c84cb1072)))) (q (q (q (w 0x1acc25b809f0a76 0x1b0435f8841108a 0x4144ff8849026e 0x1584359409f80ca) (w 0x1aac04f884d00ca 0x4de04f884d06ee 0x294050840900c5 0x208c1898a1680c7)) (q (w 0x1940418081010a 0x14e41e684d08103 0xe9413886e88107 0x1e5c1598b430756) (w 0xadc5184085812a 0x21449386f3127e 0x207c18c881b0106 0x2041b986a91876))) (q (q (w 0x2543cb82fd1312 0x27fc42481050fb2 0x20ac04f884d026e 0x13fc41784b70a0e) (w 0xeb2040c06500c6 0x2161a6869104de 0x1a4420a86030059 0xaec51840a187ca)) (q (w 0x28c1b285b91082 0x208c0508839155a 0xc2c181881b008a 0x1b9c0d1834d010a) (w 0x1e5c36f87130ebe 0x27fc4248105012a 0x213416d8845026e 0x20ac27f882f013e)))))) (q (q (q (q (q (w 0x20403280630a0e 0x208c2dc80a28103 0xeac18583031036 0x20e431882951082) (w 0x61453f81a30d52 0x1b6c49f86f30e2e 0x2543cb80810f9e 0x262409b81050fb2)) (q (w 0x27fc42482db108a 0x20bc25b809f109a 0x206032806309fe 0x2161a7853b0d25) (w 0x12dc04280830101 0x13fc283882f1056 0x27fc424806500c6 0x1960c484e680c7))) (q (q (w 0x5741d340818d56 0x27e1b282fa812b 0x28e2050c3bd080d 0x15dc52540a38c46) (w 0x4de2ff86e6814b 0xafa0c2c3770d55 0x4045fc42db84da 0x18e0318834879b)) (q (w 0x16421f0cab909a1 0x2fbc32244098aee 0x15f40da85928997 0xeb414982be8acb) (w 0xd9c51046b3874e 0x1f660fd82f28f2f 0xd4240dc25d0bc1 0x71c0ef43518e8e)))) (q (q (q (w 0x9c4136821a8e8f 0x3d418982f684db 0x208e1c482f2903f 0x2642413c37915e1) (w 0x18c4cb482b8026 0x5400987c2905f 0x1eba41ac0630022 0x276441a47af8176)) (q (w 0x4400a87849073 0x2fd2420c0630026 0x71c3cc48458176 0x28624a80a08f33) (w 0x2fca424c2a916a1 0x274372484d8072 0x26462bf8a228dcb 0x2c824cbc5791805))) (q (q (w 0xdc58d49d98f82 0x24a601c892893ff 0x2b7a00fc025003d 0x1b42a74a0f8cee) (w 0x172c403454d8a9a 0x201e16689ce8a9f 0x13ca415c0631055 0x1afc35749cf81fa)) (q (w 0x17a42ef87fa9443 0x10cc23783d89447 0x443e344318862 0x28c60318013002a) (w 0x186a51dc3f709dd 0xbca520c06304b6 0x11d42a94a5983fe 0xd7c295852302da))))) (q (q (q (q (w 0x29fe29888e894e3 0x2796031801113c9 0x22fa549c0bb0295 0x1ac2a94a958bf6) (w 0x148c0b6814a9573 0x6641c94ac78a56 0x2b86235845495bf 0x2c6e44382cd1109)) (q (w 0x221a590cc33110d 0x2f3e5208b5192aa 0x2f3a5ebc5e11125 0x25040444bcf8cfe) (w 0x11240a0814900e2 0x2f3a5f7c06308a2 0x1abc44d86ab06ca 0xf944c84bcf8cfe))) (q (q (w 0x148c21b895a97e7 0x2fe60e0824897eb 0x1e3412c8bef0bc1 0x51c2278451142e) (w 0x148c4464bef8292 0x19f444c852d0a62 0x10dc4fa8c038cfe 0x19f444c862312b6)) (q (w 0x1afc4474c218cfe 0x19fc610889b0d5e 0x308633f888e8d7f 0x16b2620ca3d1111) (w 0x27bc4444c738416 0x15b429689f498ef 0x19f444c84b10a0a 0xf744c84ca78d8a)))) (q (q (q (w 0x32ce0fe823c995b 0x31da65aca67110d 0x19f444c85f10af2 0x1b144bc4c778cfe) (w 0x22546538c7692f3 0x19fc447867f0d7e 0x2d605a81328d7f 0xb2263bc7f7110d)) (q (w 0x2ec5e34ca784ee 0x2fbc5904bc7832a 0x14c4601888d0a4a 0x17ec35f88930a5a) (w 0x2c8633f867d1132 0x1a3a075c0eb010d 0x19f444c85fb1642 0x13f44474b218cfe))) (q (q (w 0x22445518888996f 0x177a65dc67f1973 0x224c27e84ef0142 0x223265ec67f0d7e) (w 0x2e0a65fc4d10972 0x32f44474cc18922 0x32ee33f8cbb0bd2 0x6cc4438b291419)) (q (w 0x2c44287cb0676 0x3f407c81990dce 0x1c450b814f0276 0x12b4151827708a6) (w 0x1f94343866b0cda 0x16fc2bb881d0f4a 0xfdc2798b21112a 0x181428084ef07e6)))))))) (q (q (q (q (q (q (q (w 0x178433e88990c0e 0x19fc35f88930bd2 0x1b14447468780c6 0x16fc3438689197b) (w 0x140433f8b21112a 0x1afc44985e90bbe 0x300c34746878cfe 0x19fc33e88990d13)) (q (w 0x14c4292888c9987 0x22640ca868f0a5a 0x3316279867f0cfa 0x330c2ee8cbd0cd9) (w 0x22546628a170546 0x19fc35f88931642 0x33162a1888e9987 0x14940b38979111d))) (q (q (w 0x1834229867f198a 0x179c27783f707e6 0x224c28085e10f7e 0x19fc59088950d7e) (w 0x3314292497980c6 0x1a1c6618978998f 0x22542df84ef07ee 0x32ec33f85011642)) (q (w 0x1c2280c67f1122 0x177c3738449029e 0x2a8c2f486050c0e 0x226440e87a5049e) (w 0x1afc44988910cfa 0x1a1e031867f111a 0x1a1c2f085e91545 0x2f3c2ab85610de6)))) (q (q (q (w 0x1b1440e87e5051a 0x226c280888b16de 0x224c59088950d7a 0x1a1e33f88910d7e) (w 0x14c4601844f1119 0x1afc449867d1132 0x2b3c44649798cfe 0x291455185570bd2)) (q (w 0x2c8444a86bd1136 0x222c44886bf1126 0x298a5e7c67f0a02 0x1bcc443837b86f6) (w 0x14ec29286e717de 0x1e943f28a350a5a 0x14044458b6f103a 0x2c8444a86bd1136))) (q (q (w 0x181444886bf1126 0x19fc33e88990c0e 0x1afc2ef88929807 0x14c44464cbb8cfe) (w 0x17a465d8c03146a 0x2264280888b07a2 0x5e4551867f0cfa 0x22443438bcf142e)) (q (w 0x19aa280c67f111e 0x15b42ba81710f7e 0x22242df85050962 0x224c44786c50a02) (w 0x19fc59088950d7e 0x291c2d5450180c6 0x225425b85010b6a 0x2212282c67f1642))))) (q (q (q (q (w 0x290410588870fee 0x1af444d882f142e 0x279c35f88930b5a 0x22542da85051116) (w 0x1a1e280867f1642 0x22143e587e918ed 0x13cc07e80f90332 0x16ac20086bd1136)) (q (w 0x1afc44985010b6a 0x14144458b21112a 0x32dc03186870cfe 0x141633f85051116) (w 0xcec343c1990179 0x2fbc292800b02e6 0x114c50b808700e2 0xaa40e482771092))) (q (q (w 0x178433683bd08ce 0x16ac24985ad0bbe 0x14042da86bf1126 0x18c33f8b21112a) (w 0x224c66287be8d8b 0x19fc59088950d7e 0x27a43c64a4780c6 0x149409d813f142e)) (q (w 0x124c1de8453148e 0x1efc28085b50b56 0x224c59088950c1a 0x1a24031867f0d7e) (w 0x19f444c86c50bd2 0x69c2ba46898cfe 0x155c445888f09fa 0x223409d8cc68d8b)))) (q (q (q (w 0x141435e889b0d8a 0x16d4344866b0f7e 0x225435f88930a02 0x1416031867f1642) (w 0x25e44458a5f1111 0x141450b89e707f2 0x16ac3448673054a 0x225428085b50b5a)) (q (w 0x225465e867f1642 0x32fa280c67f1642 0x2832282c52d0a82 0x61c6274689896e) (w 0x2e7a35ec51d0a32 0x17b43738949037a 0xca4193846502ae 0x2604619834915e2))) (q (q (w 0x30d20abc347059a 0x1bac379871f15a6 0x12745e846bf8dce 0xd3c04a86968d8b) (w 0xd3415d83a48d2f 0x25e628086829293 0x25e435786bb111d 0x2c860258238948f)) (q (w 0x31a5cfc2cd1615 0x65c2924b099612 0x2fbe3198892979f 0x300e50b819909e5) (w 0x26a4627c3dd09dd 0x1404341860b112a 0x226c1b28ca31126 0x328c44985e1148e)))))) (q (q (q (q (q (w 0xaac523889b06ca 0x300c1568b571122 0x31dc27d888e98ef 0x32de0a0833c98ef) (w 0x20bc2b9841b0b65 0x2244292819702ce 0x223c2a086a90c52 0x31dc4458c83111a)) (q (w 0x2254523889b06ca 0x18c34c860b0c22 0x1eac0b385729977 0x188c44a85250962) (w 0x1a6465d88930d52 0x320c446888f0a82 0x226c1b28c771116 0x19aa65dc063148e))) (q (q (w 0x22542db84b10d86 0x328c35488910c46 0xaac5e78a16997b 0x32ec65e88930bc2) (w 0xd94641888d0a82 0x222c4478a471136 0x32ee280868318ee 0x320c44685410d05)) (q (w 0x1404523889b06ca 0xd9465e8bd6997f 0x224a65eca471136 0x59c44a86111646) (w 0x15b42b884990962 0x32f434c80630bd2 0x65c50b82ab0d06 0x22342808cbf0a4a)))) (q (q (q (w 0x291c44d83651906 0x32ec63b888b111e 0x17a42fa8bd69647 0x304022841297af) (w 0x15ec2bb86d307e2 0x2f5c59f89ef03a6 0x134426a8533178a 0x1bdc371875107a2)) (q (w 0x1f9414682ab124e 0x2c8c444881d0f4a 0x15744c684b91906 0x291c44d83650d56) (w 0x27bc06086d297af 0x22243d287e51826 0x11740164c779646 0x18c41e88a7b09a2))) (q (q (w 0x1f9463b8761124e 0x12e45918889103a 0x21442ae86a9131a 0xf744478c0309fe) (w 0x2f5c50b819909f2 0xd943558c831116 0x2252601ca471136 0x126432485730d86)) (q (w 0x1a0c1e88a7b0a0a 0x64c27c83dd1806 0x222c5eb8a170332 0x226c1b28c830d52) (w 0x14045918889148e 0x126453d4505911e 0x16cc36183dd0ce2 0x328c51e8891112a))))) (q (q (q (q (w 0xaac15385e11126 0x15045e78a17105e 0x226c1b285e912f2 0x223c5918889148e) (w 0x1e325ebc505111a 0x16cc30883bd027e 0x224429285e10bce 0x15dc15581cb1126)) (q (w 0x285c41781cd0af2 0x15045e78b3f13de 0x22344478b231112 0x1a0c0318bd70a0a) (w 0xfdc65c45058a02 0x2234641888b0806 0x291c44d83650a46 0x25e434f85e90a0a))) (q (q (w 0x291c53c889a9647 0x25e434f852297af 0x3043188af69807 0x214444a8c1313de) (w 0x13ec27f84a91112 0x15742778497111e 0x223464186ab1116 0x17a45918bd71806)) (q (w 0xd9440e87a50fca 0x141423e8a471136 0x2c8e254849695ef 0x224444a8bd78806) (w 0x223c4498ca30c46 0x320c354888b0bbe 0x1414523889b06ca 0x15044474af795ee)))) (q (q (q (w 0x2bdc44685231807 0x309449f4af792f2 0x2bd450a886b1876 0x225449381e30b72) (w 0x188c2b085b30b56 0x1aa431d86ab1122 0x223422788931946 0x20743d287e51906)) (q (w 0x225c523889b06ca 0x2bdc24a847d0a02 0x2bcc1744c258a0a 0x78c17885b9110a) (w 0x188c2d985ab112a 0xd9465186a91122 0x140444b8a471136 0x309444584f901a6))) (q (q (w 0x2bce2828af7092a 0xbc4442830705d1 0x31de069836503c6 0x27bc4b382731789) (w 0x16cc44885770c7e 0xf44268853318ee 0x13ec27f888910a2 0x1aa4355855d111e)) (q (w 0x224c227888d0972 0x222c27c84ef15e6 0x11f457b8495184a 0xd94523889b0a0a) (w 0x225c40e87a50fca 0x65454945058a02 0x101400c81008fcb 0x1492080c08d0122))))))) (q (q (q (q (q (q (w 0x112403885430276 0x11341304a9380c6 0xef42294af38036 0xaac12f4af7892a) (w 0x1f5e03187d6978b 0xd9c612c30312a1 0x4400a876898ef 0x1baa65cc0630026)) (q (w 0x5b43f24cbb941e 0x14ac27c8523197b 0x18c00a8b7c997f 0x18c30885e096fb) (w 0x33161b381569987 0xa1e144828705b9 0xd521b0c17506c1 0xc0c0ab435580c6))) (q (q (w 0x331e1b9891882af 0x2dee031801516f5 0x16c2626c5791899 0x332e2db8cc987f2) (w 0xcec12a814100e1 0x24aa666c0630672 0x1842495c4bb097a 0x18c3d3461180c6)) (q (w 0x1c603180708f4f 0x132027c063009d 0x18c2a2404d80c6 0x1eae03187aa8a8b) (w 0x1efa3d9c0630f65 0x18c30d47bf80c6 0x152603185488c37 0x4200ac0630029)))) (q (q (q (w 0x18c009401180c6 0x1fa603187e88027 0x275a4a1c0631285 0x18c00549d780c6) (w 0x18e03189408017 0x30b24a0c3371789 0x79617f82cf03ca 0x27b2630c27518c1)) (q (w 0x21ca4f6c6a9131a 0xd5c0384ccf8616 0x964009435986b2 0x33461a38ab684b3) (w 0x2fa20abc36702ad 0x24fc5a44cd38c5e 0xe9429a853718c2 0xdb44c08c33074e))) (q (q (w 0x18a446e4cd5868e 0xc344304cd791c2 0xc34181885299b3 0x2b061ab8ac090a7) (w 0x50466dc44900e1 0xa2a66ec5250a46 0x1472332c6650cb2 0x30f45e84cdf8a62)) (q (w 0x316631d8c5897a3 0xb72670c2c50cdd 0x82c41c4ce383be 0x10c10e4ce58b5a) (w 0x10c0894ce7861e 0xc4452c4113861e 0xca42968b4499d3 0x17b43284b459302))))) (q (q (q (q (w 0x4400987da99d7 0x5bc0d647db802a 0x100c008804099db 0xc445564cef8802) (w 0x33ce22885de99e3 0xb2267ac71f0dd5 0x33de339866b0506 0x2d9267cc0fb09f1)) (q (w 0x543ca4b658342 0xa9c3384cfb8022 0x33fe20085b299fb 0x100c1c283871069) (w 0xe3c1c880149a03 0x341639d86b29a07 0x1ada178c2f10b65 0x3b418e4d078722))) (q (q (w 0x342e156820c9a13 0x2c12686c30b1631 0x1d241c14b05825e 0x1d2607989e48707) (w 0x343e27784f30806 0x32ca688c1dd05b9 0x12e446c4cb383b2 0x164a689ca3509a2)) (q (w 0x4c67d4d158bf6 0x7ac31b85a299f7 0x345e156839a8c6f 0x1f5a65bc355196d) (w 0x244268cc0710892 0x148a68dc9171416 0x282c46f4d1d86be 0x28944884d1f91c2)))) (q (q (q (w 0xb2436486709a43 0x34960e685949a47 0x247a5bbcb77121d 0x328c4834d279016) (w 0x153c4494d29921e 0x34b625b88b49a57 0x1642697c4b711c1 0x52a698cd1b0ff6)) (q (w 0x103445f4d3382d2 0x23c04883989a6b 0xe441c780129a6f 0x34a6694891c9a73) (w 0x1782692ca9b1a49 0x2cac3544d3b8556 0x244c50589189657 0x24442f589169a7b))) (q (q (w 0xe340094d3f8ff6 0x95c0e54d418716 0x10641dc83d69a87 0x109423783da87af) (w 0x109620689148833 0x244448b89f911a9 0x27e63fd869088df 0x28264888a09122d)) (q (w 0x34ca698ca9b1a61 0x4400e4d338172 0x22f450588be9a8b 0x244431989089a8f) (w 0x2fbe5f788909a93 0x352e36486710b85 0x4aa6a6c0910725 0x1e726a7c12305da)))))) (q (q (q (q (w 0x2b6c439479d9326 0x18a445f4adb9142 0x2d9c44d4d519176 0x242458a888096cf) (w 0x241a6a9c911115e 0x109648e891b084a 0x52a5fec01517f9 0x28226aac16d032e)) (q (w 0x14aa504cd3f0d1e 0x355e00c8d559aaa 0x27826acca3511c9 0x355e68e835f1aae) (w 0x14aa6adcd3f0d1d 0x2a6604781971532 0x357627b87e50a55 0x22bc4848b931101))) (q (q (w 0x2f40434b939186 0x13426afc199032e 0x37442a4d619a5a 0x12dc4724d63916a) (w 0x359e2a180709acb 0x355600c84511aa9 0x17826b4c3370a55 0x278468e4d6b84aa)) (q (w 0x35be24b80149adb 0x35ba6b8c38b071a 0x24f4692866519fa 0x51c19b833300e2) (w 0xf04538852b0a86 0x35b41dd83b90832 0x11d41ed85b71aae 0x34941454d739a3a)))) (q (q (w 0xf32692c2ab054e 0x1a040688d4f063a 0x6c00c8387035e 0x35c469284ef0736) (w 0xeec1e08a9906ae 0x109c20c8d6d0772 0xf6c2e085b70852 0x15142a3854108ea)) (w 0x3466b98d571a3a 0x3441e6c2550bc9 0x355c68e8d730a8a 0x68cd6d0776)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,120409208225946),(6,968378385838825631),(7,17946667219472375166415629777144692740),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,188186834760201105790816354310),(20,91812979384361),(21,3210102794783312519188),(22,1513279301301706828),(23,3800470662737129971748),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,71637525624150771287539875),(50,423386199232077855),(51,104465886920727),(52,47834259382294),(56,13691617436),(63,14942214005766452543494),(64,572008835561701407),(65,68724980293705),(66,1024029),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,72846304040963891955007624),(74,418868854232907805),(79,100616455241791),(80,126457461932231),(81,572019282331656233),(82,60480052191273),(90,10404224894390134603803),(99,1243008891927830546),(103,85772108734610),(104,74962293209728156698190015),(114,10256632915856673923090),(115,10256777031044749778962),(116,10256777044239291965458),(117,873787398823288983),(127,819742003801809042),(128,7896107292886314451095),(129,963870386419851410),(132,8486470661089399423126),(137,4464440851152175808532),(155,117269973957713831009583108),(171,37783396483962196598063108),(173,34088618950685),(178,414364153013288985),(194,8523595807),(199,61028734484559),(209,1297054836638056472),(214,88521290514584),(215,123156108132508),(216,123156108132504),(234,1315075283132653602),(239,94569275629730),(240,98967590600869),(242,69822679687203),(249,10846928735012546469922),(250,10847144907794660253730),(251,727939572774482331711354249224),(262,819750800968704162),(263,1035923583082487970),(278,1049443179064270998),(300,1058459173606678686),(310,274750366615412774),(318,15772237997),(323,1067454278904684692),(331,1342104577746755623),(348,563012083210625065),(351,11216124826914795126824),(356,97318457409704),(357,131954214576300),(363,14757656497436265562130),(365,11216124833512066236456),(371,252231819058339862),(376,1040440378393026711),(394,54832805004209218390840193327301165123),(420,68727060521005),(424,307032101584110996091390001156),(426,112162871140533),(428,139101912670395),(429,112712626946228),(430,138551150198964),(431,1663173),(432,1135028614817333420),(433,1135030266232283316),(445,69825901060143),(449,122106156644342787438133278),(458,139650796044470),(459,1040435979809480854),(479,1058459725174702275),(481,45084876234772),(483,6174646339),(486,1062978718233223341),(487,68726054035529),(490,13624737989),(491,15637995717),(492,13691822274),(493,13691846853),(496,7248511044),(497,495452590436900937),(502,12027664488512367419458),(503,12027736546106405347394),(504,12027736550504854511682),(514,963883583378350274),(515,1035941177416278210),(516,7248601156),(518,69827377897575),(524,15638077637),(530,9372081032906099441784),(536,8560262138234951712904),(540,132506654793897),(567,9298240005716466172002),(569,1153054011328929968),(591,1513254010252525640),(592,1513271052884099148),(593,54832805016591036930521666209578516547),(601,1008921229322191048),(602,1080978823360118984),(610,14647124667723489001476),(613,2555858464789129534723152861593606),(614,5570330645),(624,3800421123141765840937),(629,463922444504735766),(640,249),(642,1564852),(674,139103053766828),(676,139103322218668),(677,69824827342879),(678,138553499295962),(679,126452226678852),(690,7248076835),(706,58829979541554),(707,58829375422499),(742,69826371051551),(745,90069069184355891866329122),(776,139104127639708),(780,138554573168874),(781,129205368479914),(795,481941791554527273),(818,77682376290325531360313508),(835,860274950338150547),(836,53881908715575),(843,563009331210420253),(854,7158066364011812626543),(857,91882494631631095138156576),(858,140203907621054),(862,698225990808482368784529850389),(863,10323059660070949794707048869685761505111411048452),(866,62127574949958),(870,14351864145614343290884),(871,10994759399378321236002),(872,14499438098204019703812),(873,1769969080590188548),(874,14647012050793696116740),(875,14794586003383372529668),(876,14942159955973048942596),(877,14794631044877875544068),(878,15089787958356128956422),(881,3252489),(882,14462675240287337824262),(883,14315015698961427202052),(884,188180185373013794954013704196),(885,14610163604140780027908),(886,14794640053176776130566),(887,14942204997467551956996),(888,14905230450025941975058),(889,14351918195407746891782),(890,1582216129875072045039775274549252),(891,14610172612439680614406),(892,14646976032994008252434),(893,14351828127814655426578),(894,235235811468354868127023104006),(896,3252501),(898,3186967),(899,3252503),(901,3186971),(902,3219739),(908,3350817),(910,3219749),(911,3252517),(913,3186983),(915,3252519),(917,3350823),(918,3186987),(919,3219755),(921,17614096474918247351157474233877225490),(926,14499402080404331839506),(927,3219787),(928,3219805),(929,3318091),(930,106663500726277),(931,94569476980901),(932,968387181260513431),(933,106663500726289),(934,3187015),(936,3252551),(938,3187019),(939,8389353540),(941,981891382267494490),(948,873800593164091450),(951,3187039),(955,873790697559441448),(958,2515296122368746694291070814126084),(959,3187055),(962,1035934577795940454),(965,927837191354384408),(966,106664708817042),(967,900826588974825544),(968,1053948976305422442),(969,69826371084375),(970,1144020968852832382),(971,32439351566358),(972,102266259726501),(973,1116999371088609400),(974,10201006085),(975,851282594758877330),(977,56630687899670),(979,129205301231772),(981,139104396091548),(983,117658147291287),(985,1067481769648562348),(987,8389492781),(989,123158322757778),(991,132507057873052),(993,127006613454994),(995,1135013769598091388),(997,972895730032459922),(999,1024045),(1001,873798394140835894),(1003,132506923384988),(1004,855785096552456355),(1005,963883581633183830),(1006,59380540481577),(1007,56628808704041),(1009,508939747201572905),(1010,102265051635863),(1011,1135039063264952522),(1012,129205368479907),(1014,129758144110765),(1016,1053968771675201647),(1018,1157557611157856458),(1019,69825297080375),(1021,131957099831405),(1023,7248633924),(1025,102266796236894),(1027,8523287544602980450359),(1029,1144042956669296708),(1031,4169450608248899780682),(1033,1144042956669296749),(1035,1040422779226832918),(1037,129758144192675),(1039,968374537346662553),(1041,1148520721666203814),(1043,571989592027619366),(1045,113261375971486),(1047,113262516822174),(1048,981897980142665818),(1050,127007418859678),(1052,1044962120633270430),(1054,544969643463589910),(1056,1035941175671111782),(1058,100065961246871),(1060,102266125508775),(1062,14462675234789779685392),(1065,100065759666233),(1168,100067638714425),(1169,819747499278802998),(1170,129758144274627),(1171,14462598659850004201478),(1172,2089303612203088261587729672962052),(1173,255040736181485135105280311300),(1174,986402131136774339),(1175,15034024005),(1176,127008694264009),(1177,69826370822199),(1178,129207382008015),(1179,2761035),(1180,15906152546),(1181,1541626551262151142884897198227460),(1182,1062978719374139562),(1183,14499483139698522718212),(1184,860282098304696475),(1185,1085496715363246236),(1186,3800308533151081578537),(1187,3210012722792375926809),(1188,563012079989489709),(1189,114363102478407),(1190,120960977428627),(1191,17114292383),(1192,140210792108072183817460617516317384163332),(1193,17114833137),(1194,8523595835),(1195,60480320782378),(1196,508940846511759392),(1197,68726859587658),(1198,69826572541994),(1199,129206173786275),(1200,1342104578082299938),(1201,6577414194),(1202,7248601124),(1203,6577266724),(1204,745477),(1205,56630956449871),(1206,463924643528065103),(1207,69823149498407),(1208,6912770084),(1209,843781),(1210,69826572509246),(1211,824258248953872534),(1212,2064564),(1213,1040432681274646678),(1214,127008023011478),(1215,129207314800794),(1216,8389361723),(1217,712709),(1218,69826572378191),(1219,69825297244231),(1220,69824827506767),(1221,68727060881444),(1222,8523472958),(1223,1040450275608436886),(1224,69826169856070),(1225,3758301189),(1226,8523489359),(1227,62129789821002),(1228,1040432131384615062),(1229,127558852731081),(1230,1148521271623344282),(1231,127558852468905),(1232,69826572509222),(1233,6912786470),(1234,56630687899686),(1235,7382818886),(1236,69826572509254),(1237,1884165),(1238,69825901346895),(1239,8389533788),(1240,118761684787223),(1241,8389533756),(1242,120410080764051),(1243,8389533755),(1244,495452590436966473),(1245,495454789795766345),(1246,8523595831),(1247,101167351906343),(1248,1753093),(1249,15571148839),(1250,8523726903),(1251,499933647257067552),(1252,128651249950725),(1253,752135226389880882),(1254,2292105426830165765949484571869188),(1255,118761685704863),(1256,972895730905194646),(1257,70124486727690471777525896),(1258,132506654941350),(1259,69823399079013472785457310),(1260,569483248557709473859642834972),(1261,118211527385238),(1262,76472638732914563931914398),(1263,2693476858882863341588),(1264,14832672962),(1265,127558852731075),(1266,113261375897751),(1267,127558852731087),(1268,127558852403363),(1269,70126220762173494508462216),(1270,2576143350272859703850055873200134),(1271,7248560201),(1272,68727060914268),(1273,68726658187337),(1274,8389484636),(1275,463922444504809545),(1276,131957099831356),(1277,15905644580),(1278,140754602647735),(1279,2089281327771039405301756061679620),(1280,14428987415),(1281,69826169856055),(1282,817073675336435017756311044138),(1283,34088618926117),(1284,9298240005709620805700),(1285,7584178244),(1286,53881573171255),(1287,14647012062340782800900),(1288,8389484604),(1289,14832083052),(1290,876621),(1291,113261778682014),(1292,53881573171219),(1293,265743168031834134),(1294,117571246064808974679588868),(1295,69826169856038),(1296,17114800353),(1297,131954952347757),(1298,7584178212),(1299,1044962120432017571),(1300,127006882062499),(1301,6577381426),(1302,6174728212),(1303,12818833502),(1304,1135020367473262716),(1305,69826572542046),(1306,6174728260),(1307,6174687305),(1308,62129789829161),(1309,118761685901513),(1310,7584178249),(1311,6308945942),(1312,129205368479919),(1313,12684599388),(1314,56631157776457),(1315,2089140),(1316,60480052191267),(1317,495452590436704297),(1318,15905603652),(1319,62129588461638),(1320,69826572509278),(1321,311989605208896916046913601542),(1322,68727060791356),(1323,14832083004),(1324,855785096552505513),(1325,544969643463688214),(1326,69826169856094),(1327,6174728265),(1328,463918595878494230),(1329,69825901084719),(1330,60480052453449),(1331,8523726907),(1332,6174761033),(1333,127008090284227),(1334,127558852354211),(1335,1085495067505197165),(1336,138553499279557),(1337,6912884786),(1338,163425616602532670644250787844),(1339,14832083003),(1340,12818833518),(1341,5369307206),(1342,8523669551),(1343,123159933067357),(1344,62129655382057),(1345,68727060881481),(1346,8523364143188296319128),(1347,68727060938832),(1348,62128984006692),(1349,17114734817),(1350,1148520721598955670),(1351,2089023),(1352,1582161660512826952449269436645382),(1353,8670983144969795371167),(1354,1080966173539803194),(1355,1148556460089540832),(1357,15705358435),(1358,118210789105823),(1359,265743168031834150),(1360,32439351566374),(1361,7248601161),(1362,1053944575775555645),(1363,423386199232225359),(1364,69824827285535),(1365,571990141984759834),(1366,1040435979876753577),(1367,7382818854),(1368,1058450378654703779),(1369,855787295844130979),(1370,60755311598650549368701076),(1371,68727060914236),(1372,1135030266232406189),(1373,69825095983174),(1374,499930348655099951),(1375,129758144356557),(1376,1139539911093215405),(1377,51682885541955),(1378,7010605017908716609702),(1379,986399381552087186),(1380,65289410679062857581273236),(1381,123709488177350),(1382,70125667467947571359850649),(1383,129758144454863),(1384,127008023109798),(1385,88255569576313871021703172),(1386,8633891473697612832933),(1387,508965588677877833),(1388,7181393970),(1389,569517102465632852031327158328),(1390,132506654941382),(1391,860289795624386711),(1392,1053963822665654466),(1393,127006881996963),(1394,101553901260615070033190937),(1395,1053942376752324662),(1396,819747501359702073),(1397,884741),(1398,562984042241654832),(1399,562982392772878384),(1400,279255616248537126),(1401,7637866384454172639403),(1402,98967321780281),(1403,119860459299015),(1404,127961291594075644193300841144209903845382),(1405,6174687309),(1406,1237808428613900994150928904167164654137769990),(1407,12027736546106405347397),(1408,1144014369366466619),(1409,1035932928931324066),(1410,15121510078609214046209153087049875460),(1411,104465954168855),(1412,163418362088262686699541282820),(1413,7181320242),(1414,21103076649220553042591711637287256068),(1415,58830784970802),(1416,571989592027619350),(1417,62129789599785),(1418,572015983460802601),(1419,968378385838825625),(1420,508940846780317737),(1421,102266796671027),(1422,118761685704857),(1423,508966138702258217),(1424,60755311630180695435149465),(1425,1085491219147604166),(1426,69825297080351),(1427,960679253586696574746052657156),(1428,1751945887061426180),(1429,1080990369439539262),(1430,572019282264154167),(1431,6107578445),(1432,69826169520175),(1433,12175328524639866028107),(1434,60480320806954),(1435,14499703833672449916932),(1436,2693476862731758125081),(1437,76169189644240363620548646),(1438,129758144077987),(1439,7248355364),(1440,851265545885409330),(1441,499930348118155300),(1442,8080236888327092396082),(1443,5503524884),(1444,118479416074478498493890566),(1445,13355565159),(1446,139652339056723),(1447,14497275927),(1448,102266662019166),(1449,1769960285570908164),(1450,1053965466630742119),(1451,127008023060646),(1452,17114292407),(1453,279256166205571091),(1454,6912811044),(1455,132506655056073),(1456,4899520520),(1457,118207566970953),(1458,30788271939592),(1459,1144046262452387951),(1460,1080990366486749295),(1461,15704948835),(1462,118478862735219878479077401),(1463,69825901289551),(1464,8389533741),(1465,3505160630171020443679),(1466,927841590474686518),(1467,9150639029325103300719),(1468,51682885148691),(1469,9150512897751291936888),(1470,7600842277073078861864),(1471,283757564930498568),(1472,1270064574820999191),(1473,1008921229322182856),(1474,8389091373),(1475,698225385275562317755575418908),(1476,68726389317673),(1477,118479416146543790858043398),(1478,698236568872411421204048740375),(1479,15839617067),(1480,127558852403369),(1481,623991299897468042646137585720),(1482,127006882062511),(1483,193132549993065123368197554182),(1484,328801260268757017),(1485,15502729255),(1486,38386604771976469790736409),(1487,58829375496247),(1488,1053954476615459010),(1489,128106796474565),(1490,2287662005008608698387),(1491,1157564208227508426),(1492,807167736395668423812269285401),(1493,6308945990),(1494,132506654728361),(1495,10256777031044749778965),(1496,6174761028),(1497,1582191376212774491127563522457604),(1498,9777116656828877504516),(1499,53881573171235),(1500,60480052076579),(1501,118210990366873),(1502,499930348118155272),(1503,69826572116015),(1504,68725651234845),(1505,50033282621513),(1506,860289794953273506),(1507,102265387180183),(1508,200569863221943472370722406404),(1509,69826572542014),(1510,5839142919),(1511,120960977461407),(1512,47833923788870),(1513,69826572173359),(1514,69826572148783),(1515,8892371098751414689994),(1516,7584202769),(1517,69825364353097),(1518,1747441190875791432),(1519,117661368910023),(1520,508940846780317743),(1521,68727060693040),(1522,1342130966160039973),(1523,51683221266458),(1524,69826371084367),(1525,13422329873),(1526,69825901322319),(1527,1053968768722526319),(1528,1062978718233223331),(1529,572015983461064777),(1530,990912322934259819),(1531,1927017100693637863179502787624964),(1532,10994736877532027912235),(1533,1513254010252492869),(1534,123159128162462),(1535,37782916724511538575179780),(1536,963140926683791400864667795462),(1537,139103053766836),(1538,104466155413658),(1539,9371630605862884007959),(1540,574473699433001613256558190728),(1541,138554371817629),(1542,8389361709),(1543,860289795624386715),(1544,8855310942778535420013),(1545,7248355348),(1546,170849024859902946555495235588),(1547,69825095983159),(1548,245135098992517561557031370756),(1549,837769594638147638),(1550,8389492827),(1551,1751954682080706564),(1552,2040032),(1553,25086834250646370157379588),(1554,164713781164942721221524460351161785958404),(1555,68725651423282),(1556,54431328804884),(1557,1013428126947401881),(1558,571987942693027878),(1559,129758144192687),(1560,571987942693027887),(1561,8389492795),(1562,4169450580208131653679),(1563,5838970909),(1564,5838741533),(1565,47832917016605),(1566,5839134797),(1567,17114833121),(1568,109963243298923),(1569,6494015113553259855929),(1570,12175256455500821782597),(1571,12175351037690066329669),(1572,8389492813),(1573,1024077),(1574,8389484580),(1575,14497275975),(1576,68726725124165),(1577,69823149367319),(1578,571987942693027871),(1579,127007486206118),(1580,117572721930475793989894150),(1581,14832607357),(1582,314463973982547148126529126406),(1583,986391685037899923),(1584,59927544922157),(1585,391843957598208031),(1586,1148547110146531482),(1587,14647174186978827886626),(1588,123709488029849),(1589,8707921675158453280930),(1590,495452590437032015),(1591,1058450378587496602),(1592,1148521271623278762),(1593,127558852468911),(1594,8389353492),(1595,164713781164942721221413779886719528648708),(1596,8389353532),(1597,2576130967244730079436896624230404),(1598,968382784355098791),(1599,6174687299),(1600,8523096095),(1601,69825095983166),(1602,14765744203),(1603,21103076649220552562976365720838914052),(1604,3210012722792375828505),(1605,5839044630),(1606,139102046765214),(1607,12396716462477425541128),(1608,129207382008003),(1609,3800358079344857653273),(1610,213307940339721),(1611,6577119251),(1612,69825095983126),(1613,62129655504975),(1614,562984042040262701),(1615,1085497268139327537),(1616,1085497268138287153),(1617,69826169856062),(1618,72542707243241762295095399),(1619,97318457401512),(1620,968378385771577503),(1621,69825095778335),(1622,109409930666087),(1623,68725584134173),(1624,8389353501),(1625,70126220762172394527023240),(1626,102266662019182),(1627,8080592741425252483229),(1628,927843789497942074),(1629,1541626554587324408186725149491204),(1630,121508518387863),(1631,986406529451737274),(1632,123159329726664),(1633,139103992889500),(1634,37783101092860988099788804),(1635,1144046254264148023),(1636,1044962121036144806),(1637,1085494517682479270),(1638,8670956115124821655739),(1639,963862687354896441),(1640,68727060914235),(1641,69826572410959),(1642,314474552267922711566639742980),(1643,8855473100951147896918),(1644,1053925883809447993),(1645,1058466322579816604),(1646,1058466873409495212),(1647,562999986703908890),(1648,8892393620597372215465),(1649,56826302738952798155849876),(1650,1044962120633344158),(1651,4464440851153048338457),(1652,855784546662473897),(1653,563012083211132976),(1654,103914654646424),(1655,8523364145386782736542),(1656,1040435979809628329),(1657,129758144454851),(1658,10810134324956612395012),(1659,9445818460806795608232),(1660,118210789040275),(1661,1144027566728003710),(1662,9445818463005819003055),(1663,127008023011494),(1664,8523364145387923792055),(1665,1148531167764930743),(1666,122105640121996824505810976),(1667,17114259615),(1668,74960226935671980496707731),(1669,860287595661549730),(1670,544997681480040489),(1671,1040450275608215705),(1672,6936804533563641110676),(1673,119861129478212),(1674,68727060840484),(1675,1144019320927740062),(1676,1085496717510803612),(1677,1135039063197188164),(1678,14765744325),(1679,1080992567791370308),(1680,1135035757280239652),(1681,42208100647482305159695230097293672616),(1683,1144052859521712196),(1684,9372063010810336575550),(1685,1053968768722509892),(1686,117660227100730),(1687,131955757547603),(1688,1135039063198056516),(1689,102265185853589),(1690,8855274894738653503546),(1691,139651869827258),(1692,1148531167496429731),(1693,129758144225455),(1694,1144046262451945540),(1695,138554573144173),(1696,1148531167496462499),(1697,842269348727128227),(1698,72543150109230114912059504),(1699,1080992565912174650),(1700,9298212981914779746415),(1701,42208100647480793891767277764707156144),(1702,932350138709885086),(1704,8855473085557985108026),(1705,76170960747876115205316732),(1706,8670965130570749173946),(1707,120409745252538),(1708,1135024762163789892),(1709,1135039063197196380),(1710,66196658585725773689602204),(1711,873803341943267476),(1712,963872581013241914),(1713,7896044216645155479575),(1714,138552827412563),(1715,1013431426891743404),(1716,986399381887869099),(1717,129758144192685),(1718,14698455234),(1719,7674755370652641116318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x347a214ca9b1411 0xf042778547946a 0x3446b683b90a5a 0x347423a83db084e) (w 0xeec6b485e481a3 0x355c6b680d11413 0x16ec33e842881a3 0x14b41e083db0b7e)) (q (w 0x28240688d1d08ea 0x2432068cd571ada 0x240a214c9050c66 0x10a621486290c46) (w 0x16fe34989f51549 0x22bc18283671725 0x19f6461891b1102 0x299a504c0110295))) (q (q (w 0xdb44614a998c66 0x230c1bc88ae9727 0x349610582fa9a3f 0x23526a7c367115d) (w 0x355e472890913ee 0x177a6b4cb3d010d 0x342401e43d587aa 0x1492684c2fb05e6)) (q (w 0x35a40384d71827e 0x14946b4c13b028a 0x35d612c85e09ae7 0x1a9a6bbc3731139) (w 0x10344554d798852 0x35f60c881ac9af7 0x22e26bfc6c70ae6 0x5140434d819866)))) (q (q (q (w 0x361612785e09b07 0x2240fcc1f90395 0x329467d4d87849e 0x4451888410026) (w 0x36266c28070994b 0x22b205bc0b70079 0x5842684d8b859a 0xd9c4554d8d89aa)) (q (w 0x33d667a81d49b1f 0x36462ca85910bfe 0x1ac09f808904bd 0x22841b38ada84bf) (w 0x9640e54adb916a 0x36561b688ba9b27 0xf2580cb011189 0x5741d64d978176))) (q (q (w 0x366e1b688b29b33 0x2a942f68981117d 0x27926cec6930d1e 0xd1c4434d9f81e2) (w 0x18a45334da18d26 0x369610582f29b47 0x22404580871949 0x22a41b983a69b4f)) (q (w 0x22b41b98d289b53 0x350e6a180129a53 0x1bd26d5c3731159 0x57c3494dad94fa) (w 0x8146a14daf89b2 0xa943384db18026 0x23526d9c0131a86 0x2424472891117e6))))) (q (q (q (q (w 0x97419f4bf3923e 0x2334501889e9b6b 0x36e61b988a69b6f 0x36ee48b8623123d) (w 0x81e6a182070025 0x22a21eac5b707a9 0x8cc0e54d4386e6 0x23e26dec1fb05e6)) (q (w 0x37063488dbf8be2 0x370e31989bd1151 0xa2a491c3031245 0x15e448842a5854a) (w 0x370e6e186a69b8b 0x223a6e3ca391101 0x16fc47f4dc98d02 0xa9615482a49b97))) (q (q (w 0x22ba2ddc5bb07b5 0x373648489111406 0x35ba6a7cd4f1185 0x52161c6670586) (w 0x51c1618b23158a 0x28d43ed42c38a56 0x2b162b484ee8ccf 0x2c8e6ac89811ac1)) (q (w 0x83a6b0c36d1601 0x2e8c277420f854a 0x347423a83db084e 0x34ae6958d58854b) (w 0xce413c820f0585 0x3441e08d2b06aa 0xf3400d8ba30a5a 0xf64538854300e2)))) (q (q (q (w 0xf6c2e082a506be 0xf346988d1d08ea 0x150c038835f0782 0x83e68e847514e2) (w 0xf041078d5d1645 0xf6c2138ba30a5a 0x11d4538854306be 0x15046e4420f9a3a)) (q (w 0x83e68e820f054b 0x2a12161ca3511b9 0x356a1ecc4ef09fe 0x35642a18071079a) (w 0x109c2db84ef14e2 0x14b41e0835f07b6 0x347423a8ba3041e 0xf6c2db8546950b))) (q (q (w 0x1f9427c852d0782 0x2e8c1dd852b02da 0x1b1c2ba454788ea 0x10641ed8a71084e) (w 0x52c0c8854707aa 0x641dd852b02da 0x347423a8a851ada 0xa9668e82a5041e)) (q (w 0xeee00a81470a55 0x16ec06886b70549 0x34668e8475041e 0xcec19e82ab04c1) (w 0xa96295846b06aa 0x521eac06f1571 0x112c04543db8896 0x109e39381f68833)))))) (q (q (q (q (q (w 0x42600a89e50211 0x359a2a3c0a109f1 0x445bd45bb8a7e 0x15cc2158570950b) (w 0x2e8e005833a9573 0x11ac2a94d1d980a 0x14ac2dd81751a57 0x5244a68c050676)) (q (w 0x35762968c849a63 0x148c0a0844500e1 0xa944a64d678a4a 0xf9447242a58292) (w 0x10642914d6d91aa 0x35be6d5891c8833 0x1b1c2b685071afd 0x36ae21486a89aff))) (q (q (w 0x104c20a845b0941 0x62c0c081148943 0x37465c783269b9f 0x128636e87650941) (w 0x14aa6e8c5e91ba1 0x113c5634dd382da 0x13e420f84f29bab 0x37662c085a09baf)) (q (w 0xf26edc0cd05b9 0x13ec27840ed81da 0x14ec29c86e689e3 0xbf46ed8ae89bbb) (w 0x22ec31988bc95d3 0xc2c186884e9bb7 0x27d42968bf4909f 0x1bf26efc63317eb)))) (q (q (q (w 0x1aa46f0c48b031a 0x15b26f1c6a70b42 0x17d414b4de58b76 0x1421d85d50bb6) (w 0x2d4c33d85db8e7a 0xdb450a872f0e7e 0x21ac4268b151772 0x2a6c2878973103a)) (q (w 0x1a9c4c8848b006e 0x287c651829d0c66 0x12c427d856c962b 0x6440b381ac9bcf) (w 0x22426f4c5070323 0x176a58ac893162a 0x2e4a2edc73f0e5e 0xc8618f83211422))) (q (q (w 0x122c26e83b507d9 0x17c1238b34876b 0xed433d83210bb6 0x213437b872f0ea2) (w 0xc860c6848b006e 0x143c1908bf5108d 0x79c0f681eb0d4e 0x328c4c88633155e)) (q (w 0xc8654d840b0d02 0x9c4230816317ed 0x28444c88a7d1946 0x1376626854f13ea) (w 0x176e40c87a11102 0x7cc1da81bf0cf5 0x1fc37b87290ea2 0x280c2458375031a))))) (q (q (q (q (w 0x18cc55789911946 0x1a9c34085da876b 0x2c542e386330642 0x176e2438c448643) (w 0x176431d8347048d 0x1cd43ae85db12b6 0x11840b186ef00c2 0x27d45088271039e)) (q (w 0x1f0441b8c4d0a9e 0x5042924b358be2 0x37b634089089bd7 0x2cd654d850f166a) (w 0x74c230816318f5 0x31342a789f51422 0x37b43e087fd106e 0x2c541908879166a))) (q (q (w 0xf4c29c8a348643 0x16846f18bf7166b 0x1f14400883b0d4a 0x138c0c586fc98f7) (w 0x378e0f685a505d2 0xb5c43080ad0221 0xe9c47c834718d2 0x2ca4640818b0cf6)) (q (w 0x1b6c49f86e7124e 0x2143e288011076 0x164216bc8a9131a 0x16926f6c3d30c0a) (w 0x37be00381e707da 0x378c2b088df05ae 0x24fc4c68753124e 0x143c0428c7b00c2)))) (q (q (q (w 0x2e243e288011076 0x1a4a16bcded14fa 0x24fc63dc53b186e 0xb5a6f8c561124e) (w 0x122c6f842d78816 0x1a9458b85a111be 0x1f14400883b06ca 0x37c45dd88de9be7)) (q (w 0x22a44308df3131a 0xb5c17e8305061e 0x1f14400883b1bda 0xba216bca7d1712) (w 0x26c60f685a51362 0xb5e48882d710f5 0xb5a6f9cc610fb9 0x2c5454d85c70d02))) (q (q (w 0x321a16bc3211206 0x2e246f68c87810a 0x26b43e288011076 0x244435586a70c7e) (w 0x9e613c87469beb 0x240c54d86811be9 0x29341074df590f6 0xb5c6fa420f8782)) (q (w 0x373a16bcb150642 0xadc64e4321842e 0x141c6be8524949b 0x1a8455c856d02de) (w 0x182c2a086c30962 0x32762a28cdc962b 0x122c6becdf10df9 0x63455785a1006e))))))) (q (q (q (q (q (q (w 0x37b453e89730d4a 0x4544284df58aee 0xeac442821718d2 0x37dc62785a49bef) (w 0x2bd46f1857709f6 0x37c4640818b1116 0x37b453e89731afa 0x2e246fa898d0aee)) (q (w 0xdc2d24c4f8a1e 0x15dc6278df78072 0x1022627c81d1132 0x1a4a628c60518a2) (w 0x1d2a04ac34f012a 0x9540a485bb1922 0xd0419c8ab10676 0xd941b683ad104a))) (q (q (w 0x11ea6fcc09b0132 0x37ee30684490a7e 0x164c6fec68d09a5 0x141f685a50426) (w 0x2ca433d86fb015a 0x1b9c1a3874f1bde 0x2141d583a7127e 0x15dc6fb89730816)) (q (w 0x9540384def9712 0x143c6f18dee9bff 0x320418585771bee 0x37d44c68df11afa) (w 0x15dc6fb89730a1e 0x378e6288a7d1712 0x26c04c8df90755 0xeaa6fcc30b1bdf)))) (q (q (q (w 0xf7464085a50642 0x31a427786fd10ce 0x37dc28784db09f6 0x11942c84321931a) (w 0x35661e98d591c03 0x35642b08c3b0de9 0x380e472855f11ca 0x13ec19089b1115d)) (q (w 0x37dc4b98df31c06 0xd5466643218aee 0x380e1b28b931363 0x7ae0f5863f155d) (w 0x7ac701830b0641 0x313c6fd8df91bc6 0x12c42bb82d7041e 0x14b466e43218b8e))) (q (q (w 0x17a43078c4f8d1e 0xac41a386711172 0x249c0c083ab074e 0x21449f8df5131a) (w 0x15dc6fb89730a1e 0x378e5c48c5103d6 0x10ac6f884ef11b5 0x37d46f1898d083a)) (q (w 0x15dc6fb89730a1e 0x20cc5c48c5103d6 0x1f2a6f1c6c911fe 0xfdc1f980fb1aea) (w 0x378a6fcc4ef09e6 0xc8416b85c70616 0x183c32c8de48643 0x13ec27980fd1bf2))))) (q (q (q (q (w 0x6041d54de38962 0x263439d8927057e 0x1f3c6fa86ef127e 0x379653e8c51010a) (w 0x1f843d086470a1e 0x37c44394e059032 0x21b46fa8de3131a 0x1e8428783030f9e)) (q (w 0x29f462888190fc2 0xc8444088771c0a 0xb0a190c2d70b8e 0x322a161c3d30a72) (w 0x43408584d515fe 0x68c14f821f021b 0xacc1ba83ab0d52 0x24fc6f887150e9e))) (q (q (w 0x157c2b084b70586 0x1f043fe883711ba 0x24fa161c7cf010a 0x1e0433b886d9bda) (w 0x2bfe37e864118aa 0x158c33b886d0ee1 0x263457f807b157a 0x378c4538db90d52)) (q (w 0x2143e782c309b6 0x172c20586470a1e 0xb0e3e087fd106e 0x1dc630680d11bf5) (w 0x86a161c30b0585 0x2d0c3548293053a 0x242416188f68527 0xb5c2e3832110f2)))) (q (q (q (w 0xc8658a8dc88587 0xb0e16b85c70586 0x2262436cc51190d 0x1aac4368aff9c06) (w 0x15dc6fb8973135a 0x12c43b88e0383d6 0x2e2457f8df29c0b 0x37bc25887711c0a)) (q (w 0x37be16b85c70586 0x1aac7018b8915fd 0x37be1858dee95ff 0x348c33882a30bc5) (w 0x1bc3068449095a 0x171c41986c915fe 0x2bfe6f782c305ae 0x1aaa5e0c53b1781))) (q (q (w 0x18f431f87cf10da 0x20643f087a10d4e 0x1e861618aff1102 0x1f8622484ad08f5) (w 0x2df257fc47f0b41 0xc843d04b7d8022 0x2242190c2d70b8e 0x1aac1b28ccd06aa)) (q (w 0x23da3d0c9551176 0xc843d084ad0ee2 0xb0e16b85c70586 0xb5e1aa83651999) (w 0xeaa190c9811171 0x8823d0c0990136 0x14845f84d23808e 0x24f462f833d0f36)))))) (q (q (q (q (q (w 0x2dea6f7c5bb04aa 0x974617833d028e 0x3244291879b089e 0x2dee1aa8def129a) (w 0xca26f7c9811181 0x249c0c3832b17f2 0x2e24377893f0e6a 0x1f344c686a90c7e)) (q (w 0xdb42e588431012 0x37bc29d8539068e 0x246c47e8b7b1182 0x12b43b888fc9be7) (w 0x1dc45bd44ad9be6 0xe145424b7b8962 0x2dec47e4df3870e 0x2dec4aa88c096f7))) (q (q (w 0x241c2e3887f095a 0xfac2d044ad8586 0xdd46434b7b8c7a 0x12b41618896990f) (w 0x241c6ef890e895b 0x380e06281109bbf 0x12b46efcddf1235 0x2c5447e44ad8586)) (q (w 0x2c5616184ad0b8e 0x141c29281470359 0x15cc350856d02de 0x23f42a086c30962) (w 0x5be16184ad0b8e 0x23044838a99121d 0xb0c58a816f095b 0x2a662dd8cdc82df)))) (q (q (q (w 0xb0c0b7860f11fa 0x230258ac2c31bbe 0x381648d8ddf9866 0x5bc703c5e91865) (w 0xb0c58a88c11236 0xb0c6f584ac962b 0x185c2a287ab0c16 0xa2a0b7cb1502de)) (q (w 0xd4c163825503ba 0x185e2578dfa8587 0x1e3a58ac2c31531 0x317c0e681d712ce) (w 0x22646fdca430516 0x382612a893d0a5a 0x38244a68b3d0f19 0x15dc12a82c7127a))) (q (q (w 0x5bc2e08b151532 0x134433a8dfa962b 0x37ee12a893d0a5a 0x37ec4a68b3d0f09) (w 0xf4412a82c7127a 0x2c5454c88cd1212 0x1eea58ac16f0b82 0xf54648894d167a)) (q (w 0x32de65b80709bf7 0x32dc704c4490bc9 0x113c2598d4a9c17 0x12cc0a0852a8967) (w 0x11c433844b380e2 0x5bc2e08dfb0966 0xb72259cb150d92 0x352e038835502e6))))) (q (q (q (q (w 0x8dc6a5806d1a31 0x2c546fd84b30462 0x30bc1dd423182de 0x337211bc451159e) (w 0x8c658a8dfb0462 0x12ce0a081750679 0x12ce2598e090aa5 0x1a1e69886870021)) (q (w 0x504295844f0f1a 0x5243dd4e0982e6 0x38242a984490a56 0x8dc259825d04b6) (w 0x2c546fd823119ba 0x242455188d48463 0x12cc2f48c4e8967 0x170411885e90c1e))) (q (q (w 0x26043b4423182de 0x5145678a08962b 0x33764c088b2989f 0x2fac6be8df51319) (w 0x25cc347860507a2 0x33742bb8df714fa 0x37ee4c088ba9afb 0x446bec1791afa)) (q (w 0x2c54627852b089e 0x290c1458253049e 0xb1c03582630a1e 0x61c37e4e0983ba) (w 0x1a94247863f065e 0x308c0da81b7155e 0x259c51a84d10cf2 0x2354461857707a2)))) (q (q (q (w 0x1f4440688471212 0x2b3c6be80149c1b 0x290c704828b049e 0x98c70681dd058e) (w 0x5bc10885c10462 0x3bc2794a438a1e 0x14b46d04d7d8f96 0x8c42968a431132)) (q (w 0xfc6218de49487 0x1e14018874b0e8a 0x42621c2110076 0x149449a81451b0a) (w 0x382459e8c429c13 0x324416386470a1e 0x94c1454c4383ba 0xb1c1ae878d03ae))) (q (q (w 0xbdc1ca41d79922 0xa2c1138233055e 0x514504824f06ba 0x75c29289350fca) (w 0x5bc62182c700d6 0x1f1a0a2ca430462 0x5146488e09167a 0x35c43b441459486)) (q (w 0x1bbc39081d50366 0x31442ca840904e6 0x209445d83d10aee 0x75e0a788b30f5a) (w 0x1cd43a587450ddd 0xa6c0e082491aea 0x299c302832b0652 0xdb461983470f9e)))))))) (q (q (q (q (q (q (q (w 0x24d42928a93025a 0x16ec64885cb0a46 0x34430b8071029e 0x1c464881d71ae2) (w 0x170410886170b76 0x14b419041c181a2 0x5bc11881450382 0x1c846c686ee83af)) (q (w 0x259c30381d51846 0x31441e881b313de 0x20cc3fc87bb0aee 0x8ce47b88cb0f7a) (w 0x8ca127cacf1ae9 0x8ce2e08cf30422 0x1494291813f19b5 0x5bc0e081d70466))) (q (q (w 0x1df20e0c1450462 0x38340388465029e 0x172c323850f0c2e 0x259c13988470fa2) (w 0x23fc46a89090aee 0x170410881c10966 0x514068823102de 0x15cc0b38524828b)) (q (w 0x2a8c47b41678b76 0x5bc2e081671196 0x183c32d86590bd2 0x37920a2c1450f7e) (w 0x136405f82dd05fa 0x1f1448188cf07a2 0x59e4fa883b1002 0xf6c0e0c08b08a9)))) (q (q (q (w 0x75e2928523028e 0x9340b3852d129a 0xd4c0ee828b04a2 0x8c603782110a1e) (w 0x224c40e8df51945 0x11464742339122 0x8ca1aec6e10ec2 0x8c6131850f0462)) (q (w 0x2644651829d1bc1 0x24445f984db143e 0x8c440688471212 0x9340eb42318a1e) (w 0xd4c0ee828b04a2 0x36320ebc94d00de 0x2fdc426823396a6 0xc9a145c29d036a))) (q (q (w 0x1c7c5f281d505a6 0x37d453e89670e5a 0x233c45e86e70dd6 0x1a3441d87c51206) (w 0x196e29d8ded0be2 0x20a446684dd119d 0x196c3c6caeb13de 0x2a6c10885bf0cb7)) (q (w 0x290e131850f1413 0x122c5fb82331715 0x328c119c29d036a 0xf4450a8a1f1322) (w 0x244446a88c312ce 0x1f4440688471212 0x98c16382311486 0x59a118ca9b0c8e))))) (q (q (q (q (w 0x233c1a08967039a 0x1e420b3c9f50d26 0x1c7c0ea81b31ace 0x259c4f782730dd6) (w 0x253441d87c5119e 0x2332521cded0b76 0x2bac4f7882909ba 0x14ec5218aa38be2)) (q (w 0x13720b3c50f02ce 0x23dc47c87bd1066 0x2a8c449416782ce 0x17d4145416782ce) (w 0x328c4b383d1142a 0x23542598a1f1322 0x203442389091222 0x84432381670fa2))) (q (q (w 0x51454d816f0b82 0x27bc1398a0882cf 0xa2e54d88cf12ce 0x28444fa82710cb5) (w 0x2a6c108828b189a 0x28542fa82328517 0x2644651896707a2 0x235446184b3143e)) (q (w 0x203442389091222 0x8c40b3828b0fa2 0x2a6c0b785c10a1e 0x1e342594167828a) (w 0x5bc2e081670bd2 0x164a0a2c1451536 0xde414b85f504ce 0x1c9c50281bd03e6)))) (q (q (q (w 0x63437b872f0e7e 0xa74245884d07be 0x59e50f89911946 0x232a118c60f0585) (w 0x1aac1b289b10c2e 0x5142e08577041e 0x181c436423382de 0x29f46fb86ab04cf)) (q (w 0x26b44b3802513de 0x185c16b428b8aee 0xa2a107c20f0d56 0x15dc119820f1066) (w 0x185c47b4233828a 0xd944d8860d01a2 0x8ce0a282330d56 0x15dc0a2820f11fd))) (q (q (w 0x1dc2107c2331212 0x25544594233895e 0x83c0a2816f0b82 0x1fac412886c8517) (w 0x18fc4aa82c38f5a 0x98c4d686a70d56 0x181c58682c285af 0x31444f78beb1bee)) (q (w 0x15dc1e88967004a 0x26b435386ab0c7e 0x8cc16b8071029e 0x83c0a2816f0b82) (w 0x99c4f742c38516 0x20cc355857704cf 0xb0c4b98a7d1bee 0x5142bb828b135a)))))) (q (q (q (q (q (w 0xa2c6ca86aa8517 0x1aaa145c20f028a 0x514107828b1726 0x2fac139886c841f) (w 0x15dc1e8896713de 0x574682428b92e6 0x37dc14542c380fe 0x29f44d686ab1112)) (q (w 0xa2e44c85770b82 0xb5e1e786750105 0x5bc107828b1121 0xf9420a420f828a) (w 0xa2e04e8097105a 0x233a1e7c0a109dd 0x20ec40087c504ce 0x1aac4d686330c7e))) (q (q (w 0x1a9a133ca9b0d4e 0x27cc48144b39a92 0x12cc54d8267119a 0x164c138869084cf) (w 0x2d5435344b38c0e 0x5bc2e0826689bb 0x1aca0a2c20f028a 0x9ec3d3420f82ba)) (q (w 0x1a84292816b00e2 0x182c2a086c30466 0x23f20b5c1451b92 0xd6435042338a82) (w 0x23e4319816684cf 0x185e6fb83d117d6 0x1a04448465b9196 0x1dc432d84dc8ee3)))) (q (q (q (w 0x196e14b8a0489bb 0x1504108850f09b9 0x1fbc1da44dd9536 0x59a1dac8cf1052) (w 0x36a4319828b1bee 0x46c27f822d1242 0x15cc2b6819d035a 0xd041ac8333095e)) (q (w 0x1eac29286a1028e 0x143c36186811bd6 0x46e10885c1076a 0x59c3c6c3d117d5) (w 0xed408d861682cf 0x2a6c2e082110a1e 0x5bc2e0816b09ba 0x1a04449411b828a))) (q (q (w 0x5ac08d8a5d076b 0x36cc3c2411b828a 0x359c0a384af0882 0xd5c00583590a46) (w 0x23dc4a686c30d42 0x259c0e689ef0bd2 0x137454d811b119a 0x5bc2e0814502d6)) (q (w 0x46c6cd8ca28237 0x5bc2e0816b119e 0x5ac1da81448237 0x37dc0b38a5c876b) (w 0x46c1da850f0c66 0x5bc2e08a9b0422 0x46e0a2877102d6 0x359c3cd8dbd1a51))))) (q (q (q (q (w 0x1a8419a833306ae 0x1b0c6f587ab0a4a 0x253408d816b02de 0x46c11988fd028a) (w 0x5ac08d84ad028a 0x516155833a8237 0x1e520b3c2a30ce1 0x95411b8b3d18be)) (q (w 0x5ae2a185bb0f7e 0x33ec3ca825b18bd 0x5cc695416f849e 0x9743ca80bd0a56) (w 0x51c19d833d0332 0xcd612a833c8467 0x5bc3ca844f1369 0x5ac11b8233049e))) (q (q (w 0x32dc2ee852a82d7 0x183c3df816d1136 0x1a3a0b5c16b08f2 0x23120b7c91f1026) (w 0x14b40b7898102d6 0x1efc127416b923e 0x2ac419e81970282 0x2534648879504ba)) (q (w 0x176431a843a8467 0x164c0dc82470bae 0x349c1e584c9161e 0x14e448988130aee) (w 0x27bc46b4237923e 0xed648f88130b82 0x15dc4418637046d 0x1cb43aa83b51226)))) (q (q (q (w 0x212c28785390dce 0x247c18f85770faa 0x58c1a6890b02de 0x5bc48f88130d22) (w 0x46c0b582330236 0xf2c1f483b682d7 0xb54169843f0d9a 0x239c5a68a2b12da)) (q (w 0x220c3ef88b11bc6 0x20443ea850f0b82 0x4d20b7c7550aee 0x6dc193832d06d6) (w 0x259c0ea800305a6 0x5bc2e388d70422 0x1bac480870b0e3e 0x212c28780850dce))) (q (q (w 0x284448585770faa 0x181c3028813068e 0x46c48f88c51866 0x247a0b5c16b02df) (w 0x206c3ca423398b6 0x28444898c91129a 0x240211bc91f0682 0x8cc11b82891532)) (q (w 0x247c1a08a111226 0x5ae08d816b02de 0x5be12881db0cc9 0x46c44d868102d5) (w 0x77c0e38e0a8237 0x2ca450c86cc82d7 0x23920efc6e7038f 0x369a119c8e1081a))))))) (q (q (q (q (q (q (w 0x7642dd8d67129a 0x17a46b5423783ba 0x245c29685bb0d1e 0x16844d4856d0852) (w 0x13ec27783dd083a 0x14843f342898aee 0xcb61aa8255067a 0xcb469f868f1b99)) (q (w 0xd5405f82dd0622 0x14b429f85bb145a 0x32446c38ca4865b 0x115416083da876b) (w 0x1c41da861903ae 0x51c6bf84ab094a 0x253429185250282 0x8dc1448233065a))) (q (q (w 0x46c36385c30b8a 0x13c45e3852483af 0x13ec55c856d083a 0x245c6d188c2846f) (w 0x37c411b82328513 0x299c4c0863d0a5a 0x20fc45f8955170a 0xa242068c5114fa)) (q (w 0x170c2bb89731bee 0x75e0eb811b0d8e 0x13ec2b6841d1595 0xe746f886aa846f) (w 0x2ffc32786570c62 0x12dc4c487cf0d22 0x1f043fe883711ba 0x14b429c82370bf6)))) (q (q (q (w 0x75c4828909135e 0x46c36385c30816 0x2264206889483af 0x75c44881d70236) (w 0x23fc20688fa83af 0x75e08d81d711ee 0x14f2160c25d0395 0x2422196c0610eda)) (q (w 0x284c11b43b594a2 0x247c48c85fb0d8e 0x8de08d85c303ae 0x1bac0dc871f03a9) (w 0x1a44042867b069a 0x8445a68ded0957 0x17ec3ea884b0b8a 0x46c48c898b0aee))) (q (q (w 0x75c11b891f1216 0x2b220ebc1d71202 0x141c18c80cd0356 0x12b634081d6846f) (w 0x227226ec6131ad5 0x32d2278ca67138a 0x32144cb45bb8c52 0x185e12a8c5e8c27)) (q (w 0x18662568c0303ad 0x2252332cd6b1939 0x177a2ddc6650b76 0x12b42dd46658892) (w 0x12b4448811b03ae 0x225430988928b77 0x16ec30c86138852 0x2f222ddc4ad0236))))) (q (q (q (q (w 0x26a41e9826b08fe 0x164c20486510c9e 0x1e9440e840b0aee 0x18440a7889516d2) (w 0x75c25685bb0bd2 0x25422ddc11b0b86 0x184a30cc30306e2 0x75c2568c030b76)) (q (w 0x12b4448411b8236 0x10dc4cb411b8236 0x16ee340889a83af 0x46e08d84ad1135) (w 0x18b455782910ca1 0x12b6545811a8523 0x140c3e580ef1bad 0x1db64a0852a8c27))) (q (q (w 0x2e241e983cb1975 0x1d143a58777128a 0x1f1c33387850062 0xd941c68ae916ea) (w 0x2e8c5ac86130d0e 0x14840a7817302ea 0x177c68c825d08a2 0x46c6178acf0bc2)) (q (w 0x12b41ea816b0a5a 0x2b44a246138b82 0x1bac437889d0daa 0x37b41e58c0d1302) (w 0x1e842bb89731bee 0x375c5918adb145a 0x19f456f81b31bf6 0xc4c1b28d3b178a)))) (q (q (q (w 0x5d416e86b705fa 0x34643a3814f02e6 0x14b408d86130bc2 0x53e2e084ad07aa) (w 0xc6a309c3d51a31 0x5b40ba8d4b133a 0x46c0b5861300da 0x2f120b5c5c107aa)) (q (w 0xb7418d86b71a72 0x5d456785e10e8e 0x53c0b5861302e6 0x12b41ea811b0b82) (w 0x5ae077803c829f 0x8d409581210a12 0x5d40b882dd03b2 0xc64679861302e6))) (q (q (w 0x3743d1878e8257 0x21040088b750fb6 0x2b3c08480150f16 0x31944ce838d04ba) (w 0x5b40ba8ccd196e 0x4261ea861300da 0x28d41e88cdd11a9 0x2b3c20384ef11b6)) (q (w 0x4ac286810919e6 0x14b408d814f0b8e 0x1eea084c681095a 0x9541a98617127a) (w 0x1f8403884ad167a 0x34608480d10b8e 0x342095c66500e1 0x1eea068c12b0462)))))) (q (q (q (q (q (w 0x177c12e894d08a2 0x344036806b196e 0x1492068c109095a 0x361422887bb189e) (w 0x12b468c8b3d0bbe 0x1492095c0d10212 0x35cc127414f84be 0x33cc0368109029e)) (q (w 0x34609585e101a2 0x46c06886590d5d 0x42658a87c681a3 0x46c4a980d10d05) (w 0x4400a810881a3 0xe2c3f480888213 0x53e6eb85468257 0x5d645c8dbf1865))) (q (q (w 0x1ae436080d111fe 0x10c15f42358236 0x1b0447f425f9b9e 0x14262968dca895b) (w 0x6640cb814f0a55 0x46c11a86ae829f 0x1694170867a846b 0xd943d086ee8a8f)) (q (w 0xa6c12386b70e6a 0x148c21b85d9036e 0x58c2f8831f17ea 0x14b45088c4d04e2) (w 0x1184452830313ea 0x1b042a789f5004e 0x1ae447f811b16b2 0x2a6c47c811b0d82)))) (q (q (q (w 0x46c360823501a2 0x175c62385d881a3 0xce437382430eaa 0x11841a0816304e2) (w 0x28442f88c4d004e 0x1aba11ac9f50a9e 0x46a068c11b01a2 0x1324255454f8d5e)) (q (w 0xa2c41444ab88c2 0xb4c0ef4613906e 0xd1c6e88c3283bf 0x19963ef88ac8c2f) (w 0x46c54580d111f9 0x199e3df8ace81a3 0x24d20b7c35302dd 0x199e22786671ba6))) (q (q (w 0x21a343c18b14a5 0x241a35cc38d1a62 0x11e429146658cca 0x113c0688acf0fce) (w 0x1dde69089168e8f 0x230c4728689115d 0x1e5606886ca8f0b 0x16fa3cdc3f71595)) (q (w 0x30cc45f47a78a5a 0x1a4455285d50c42 0x1a441a388ba8f77 0x1e9c29184370f76) (w 0x1f2e69f8a9b0f4f 0x265c52784371295 0x245c48489110c42 0x1d1c69f8a9b0f4e))))) (q (q (q (q (w 0x3442e18795094a 0x34bc50688aa8e8f 0x440098c108f4f 0x1a4c1a38a948fbf) (w 0x6ac42247e18d1e 0x1fa6292856f0fca 0xe3c3f4852d0fc1 0x375c27789e5083a)) (q (w 0x170c08d84fb029e 0x1f7c619441d81a2 0x12ac20447df9972 0x22fc4128a951316) (w 0x26dc3d347e98aee 0x1f842968bce8f4f 0x1e9c3f487e09023 0x324440887df071e))) (q (q (w 0x15dc4b987e10a5a 0x84435b841d0d6e 0x1e543a380d10b8a 0x2d2c277441d8236) (w 0x24144db88ba8f4f 0x1f7c20e87ca8fbf 0xb3452d441d81a2 0x53c518838f115e)) (q (w 0x13cc06986b706ca 0xe3c518414f89f6 0xf2c6c847cb9a0e 0xc0c6128c3b000e) (w 0xd943e588af059a 0x211c40687d10d6e 0xb3463b47cb8aee 0x245c10887ca8fbf)))) (q (q (q (w 0x12dc4b689091186 0x170c0a788e51ab2 0x230c06887470b8a 0x24242bb811b0f2a) (w 0x113c3f3414f883a 0x53e0a7854e883b 0x153e1f583e90fbd 0x203a2e1c44f04f9)) (q (w 0x13fc07f45c58afe 0x77e1e581de8e8f 0x38023cac5771121 0x5ec39947cb88c2) (w 0xa3e1d283a7051e 0x3532399c38f0d6d 0xc0c45447e7811e 0x203e51288be8fd3))) (q (q (w 0x53c08d8681148d 0x237c4a38860829f 0x246c2fd8dde9023 0x21b60a780d1122a) (w 0x53c08d8c3f11f9 0x32f4295414f90da 0x1104291486d8a46 0x18cc46b49418a7e)) (q (w 0x2fbc44d4945919e 0x13bc050886c9297 0x14040a7495189e6 0x25ce33f8898829f) (w 0x23124cec67f1135 0xf4446b49b19a6a 0x23ec2068900936b 0x124423384b493e7))))))))) (q (q (q (q (q (q (q (q (w 0x28660098d449413 0x290e21486211225 0x247a52dc4790c3d 0x22e2551c9170c52) (w 0x28a558c8fb136e 0x28f446540a38bd6 0x2b262f588929573 0x2e605c8169019d)) (q (w 0x33e47f89f311ed 0xd9c1668301128d 0x27ce3f386b682d3 0x287256dc4610659) (w 0x12dc46d4a1d8986 0x2c8e54d867a95d3 0xeb259ec62b124d 0x31125a5c0990136))) (q (q (w 0x2445794b8b88ae 0x115e22b85da95e7 0x275a2edc31f1ac1 0x355464849d78416) (w 0x290e2cc8a429747 0x18a31bc57f0c6d 0x10041ec406384ba 0x2f1e0128c2287b3)) (q (w 0x2d22569caeb15a5 0x2745ff4b498136 0x3e575800e9793 0x290a35fcaeb0d7d) (w 0x12e466f4a438c8e 0x2c9e1a48b2697d7 0x2b3628384b11599 0x194e24784810ca5)))) (q (q (q (w 0x4400a80130f1d 0x26c64d888c28f1f 0x10ea5f7c5fb1231 0x31a5f9c997142a) (w 0x308447e4bf58dfe 0x300e6bd88ae97ff 0x178a608c06907dd 0x14ac1ea8a5b066e)) (q (w 0x296e35b844f0a46 0x96c09584510bcd 0x1ae422883ba8257 0xeee0a38db5011a) (w 0x4ae095814918c9 0x194235cc38d0775 0xfa46ec4c21856a 0x301660282609847))) (q (q (w 0x2dd23b6c76d0bcd 0x2a3641589e5151a 0x4ac0098d410775 0x23e405188768777) (w 0x371c48b4c2591f6 0x8d61c482349887 0x311647c85f111fd 0x78256acad504f1)) (q (w 0x2b2444a41e1850a 0x29661c28a58850b 0x2ae647c8ab911f5 0x2b262958ae10a49) (w 0x1aaa570c37305c9 0x2352623cdc31b72 0xb1411f4c4f92ce 0x319607e89e498b7))))) (q (q (q (q (w 0x290263bc5f11125 0x51419e4c85870a 0x2d765ae8908828b 0x329616281ff047d) (w 0x32d6020803d09f1 0x1f14400883b0de9 0x1b4035861e9977 0x22c460188a6997b)) (q (w 0x333621489c49807 0x218a66dcc81074d 0x2372431c85f081a 0x12dc45042338466) (w 0x26c64d888ba99bb 0x95c1268d670111 0xa0419c4cdf929a 0x350a679c2c904ee))) (q (q (w 0x218c4334d218be2 0x349e4d3890890c7 0x1782694c91f1a92 0x2332695c2550c1e) (w 0x12542d54945928a 0x35064e288a49a6b 0x24026a6cb3f119d 0x4c65a4c25984a)) (q (w 0xffc4964cb5802a 0x34760a38d1c9aab 0x16b26acc623132d 0x94419e4d61905e) (w 0x35ce24a8a289acf 0x23926bdc44f12bd 0x188c4674d7f945a 0x310444948d191a2)))) (q (q (q (w 0x31346a64c41912a 0x32de0ed8cb69a9b 0x235a6c3c2a90b59 0x364648c8913147a) (w 0x22ba19fcc05067d 0x27a40094c0586e6 0x366e046833e93d3 0x16c21b1c54506c5)) (q (w 0x358435b45458416 0x368e51e88d49ac3 0x2b8a6d3c38b0d6d 0x2b8e00d8013080a) (w 0x2b1a68ec38d1a39 0xef42d54da988a2 0x36d62fd88fa9b67 0x2b1c1ed8d730381))) (q (q (w 0x36f61c78d248383 0x1154564806d0fc9 0x17c448d4dc390da 0x7f462b4dc7921e) (w 0xf6e1ed87c315c6 0x193a3e1cd550029 0x2a844524ae38bd6 0x355650888bc98af)) (q (w 0x179c3fa82ab0d61 0x1ac432c85e08feb 0x10142d9882f0552 0x13e23fac7f508a2) (w 0x33e40e04dcb908a 0x706048840313e6 0x1f0441b81571211 0x23944d288d4906f)))))) (q (q (q (q (q (w 0x373634683a4934b 0x90616381dd0481 0xbd26e8cd3f0d21 0xc8447f4dd38626) (w 0x22ec41b88a68643 0x1efc6b44837920a 0x148c29284490276 0x1ae45424d699922)) (q (w 0x37862de8b909bb3 0x2b22638ccdf18e1 0x225a66fc495077a 0x23c6ea4de39242) (w 0xc5c0258ca49bab 0x337e66f852a9bcb 0x2052664c2031991 0x2446b04deb822a))) (q (q (w 0xf2c00f4d61811a 0x2b8c49b849e9be3 0x23dc3f8896d17e6 0x12dc50583cb142a) (w 0x23ec47c8a9b11b6 0xb346de88a48fe3 0x24de45c85790cf6 0x2c2a571cc571171)) (q (w 0x9c41a84bf3896e 0x36f61818af098af 0xe447b854f1149 0x1e0e36a87828a9f) (w 0x2aba6fac0351521 0x25dc5be4dfb8c5a 0xef45634e01942e 0x194c26586509c13)))) (q (q (q (w 0x21dc2f082bd0bd2 0x101449b8de111f2 0x23404886a31c12 0x1fe41558599051a) (w 0x1adc15685b31066 0x1a746b846539b4e 0x23e42f08cc39986 0xf742728653126e)) (q (w 0xb9406980e30b66 0x22e447d82cd0606 0x254c6d388fd114a 0xaac15683650d5e) (w 0x12dc26d86b7071e 0x6470485b28ca7 0x35c61a1893e926f 0x273449f83430749))) (q (q (w 0x9941924de18f42 0x1f7a192c343074a 0x102c3f847df9846 0x194c28784db1572) (w 0x25b434347f18256 0x153c2bb84e51916 0x260c47b88331172 0x1ccc2a7c4b7179a)) (q (w 0x2ffc14686a30a1e 0x194e4a986530fe2 0x1a1e0ba8dc50f09 0x2446b089d50fe9) (w 0x1a1c35b82ad011a 0x1adc54b8da7071e 0x1692329c65309b6 0x2832170c4e905c2))))) (q (q (q (q (w 0x22e445286878aee 0x194c6d388f70e66 0x1e1646d8653896e 0x2ae23f8ca3d1165) (w 0x24dc6e184f907f6 0x23404886b7055a 0xb923fac7851b4e 0x2292500ca4f1402)) (q (w 0x277255cc8b906ce 0x188452783dd03ae 0x38220ebc08d11ee 0x1fd40eb40198032) (w 0x23ec47c8da70f0a 0x2346d4808883af 0xaac6618d3a8f0b 0x35d23fac6b70d5e))) (q (q (w 0x23404886998d32 0x1fd43c249dd8d5e 0x369c4a981d713ba 0x2f1a3faca9703af) (w 0x104c59d81b5042a 0xc0c19289670cf6 0x22bc6e283d1059a 0x22e40ba88cb101a)) (q (w 0x13e409683dd07f6 0x23449b8dc31592 0xab41b287330122 0x369c0eb88db0d6e) (w 0x5d446149378ca6 0x18d406c892a93bb 0x101c28185a110ce 0x13e427983dd0032)))) (q (q (q (w 0x19ec59d82e501a6 0x244445782cd0606 0x2340ba88470fa2 0x2444ee8a9b11ee) (w 0x3661a38b448033 0x1adc1b289370031 0x369c32988db0e66 0x196469d401983ae)) (q (w 0xb3406c46359ac2 0x8ec49c8ce081b3 0x13cc20384210836 0xc0c17280d309f2) (w 0x22bc33e82cd0aee 0xab41b287330122 0x18d40a78ba3054e 0x149211dc6b70d5e))) (q (q (w 0x276c05d841b94ee 0x177c33787851706 0x8ec61985e9049e 0xa9c04680911172) (w 0x1abc31a88f7029e 0x1fd432988db0d6e 0x23f46d381d70032 0xf4446940198a02)) (q (w 0x8ee12385d883af 0x1fca127ca070b25 0xd601c80351916 0x1bcc36680e100d1) (w 0x28ac50381de8843 0x15e45128a0b142a 0x77e61d89830f42 0x2ff231ac0f11ba5))))))) (q (q (q (q (q (q (w 0x340c6a246539a0e 0x2aba33ec3911a72 0x30f44e6478583e2 0x2f644c186510c9e) (w 0xaec2f786508feb 0xc8c68681f28bdf 0x1c943ae8a05048a 0xb5416986d10012)) (q (w 0x19ec16a82d31766 0x91633e86b68013 0x22a2191cbc90c9d 0x325c6f8467d82ae) (w 0x15e450a87ff0956 0x2142f889f5189a 0x260c41988ff114a 0x236c6e4803511f2))) (q (q (w 0x51c1c6833a9257 0x24ae5ac892a926f 0x5d449ccdc911fd 0x371433d492b9256) (w 0x108407082e693b7 0xb9e37586e70daa 0x108646182cd13b5 0x1db24eec159127d)) (q (w 0x20d42278d7b0b86 0xf322e1c6b7071a 0xf362918c9d0d3a 0xf3234ec01917f9) (w 0x24ac357869d089e 0xe3434e43cd929e 0x199c54b469d8d6e 0xf361e6892b0d3a)))) (q (q (q (w 0xb9c38881350649 0xb3417280e10dae 0xc0c0f882e2826b 0x22e455c854f059a) (w 0x13541a18ada8a9f 0x21dc05f87e3145a 0x107c21185bd0246 0x78c42e85b3080a)) (q (w 0x22e447d8ae302d2 0x143c1818983096e 0x1e8461d89530d16 0x1a04443441f8606) (w 0x16b40f18af10847 0xd944528303083e 0xe4c0c98adf1746 0x24ac35b8019079a))) (q (q (w 0x153e2a788f6883f 0x229428786a3079a 0x153c452441f883e 0x107c00c86528a9f) (w 0x2e9c357441f91b6 0x107e495841f089e 0x16cc0e4c1c90419 0x16e432c84050bc2)) (q (w 0xb3430b46598b6e 0x1a7647f88a50ccf 0x78c45c8dbd1149 0x2e8c36586590b5a) (w 0x6435b86af06ca 0x196620f83cd1256 0x1e122a7c54f11b5 0x19642a7476d8c5a))))) (q (q (q (q (w 0x194c1e686a30a1e 0x3774593454f8032 0x4fc3eb46538692 0x19662278dd50a56) (w 0x107c2a786af0d96 0xf3647e83cd1256 0x13e220fc0111969 0x1adc0cc819719be)) (q (w 0xf3400c854f883e 0x142628485248f0b 0x1adc357869b179d 0x1a6e00c83cd083e) (w 0x1a6c35b83650d39 0x1e1435c88b90f0a 0x1a6c1e68019083e 0x143628689508d37))) (q (q (w 0x6420f8d070d35 0xd8c62f469b879a 0x25341ea8261054a 0x2a130c0190116) (w 0x4640b782dd0666 0x3fc2d58683023a 0x98400b85b3038a 0x1f0c27c84ef152e)) (q (w 0x6435b84030d5e 0x3724538869b011e 0x169447b400b879a 0x1a0c0ec81cb03c6) (w 0x154c23c866f0592 0xf540a0833704c2 0x2a5c291852b01a2 0x12541fe84930d6e)))) (q (q (q (w 0x1a6c1e6801907ba 0x2e0058a9b1b92 0xd5416e8ad5196d 0x148c238849681a3) (w 0x47408c80d10882 0x24b4130801701fe 0x1a6c04780190d06 0x13bc27c8dc914e2)) (q (w 0x24f2005c3cd0016 0x52419b808b0f7e 0x1adc52d895f0282 0x1a6c005844f12fe) (w 0x27cc005cb591b92 0x110465f40198d36 0x34604784030382 0xb7409082251605))) (q (q (w 0x1a0c0d7881f0626 0xf541b08d33027e 0x148c295886d002e 0xfdc24a850d158e) (w 0x2a5c32c80d1011e 0x5d444c40ff8d6e 0x302c337822f05ba 0x134699879f0296)) (q (w 0x1244286842f0a12 0x32fc67c80f505da 0x23c53880ff09f2 0x2a5c32c80d1029e) (w 0x1a6c35b80191b92 0x2e280800b079a 0x2a9200cc3bd0809 0x33d207fc9f91616)))))) (q (q (q (q (q (w 0x2dc46a385391be2 0x203c1818095135e 0x1fac41288bd117e 0xb4416682cf0f5a) (w 0x227207fc42101fe 0x12dc07f88af1866 0x55c45040ff9a7e 0x20b445a88e111ca)) (q (w 0x34fc70280ff0f6a 0x369c35b873306ca 0x3fe00586bb0d82 0x2adc296834118e1) (w 0x1f430c411993e2 0x28ac2c0858305ce 0x1d1c277411d896e 0x368a0a5c00b09f2))) (q (q (w 0x2444005814f9262 0x5bc500890882df 0x245c16683670606 0x5be48888c3115e) (w 0x6be55b83470fe1 0x36645f80d91155 0x20ec45e8cc51151 0x214c3ce80d9035e)) (q (w 0xd946e184f309fe 0x2c49886b707b2 0x6be0b7808d0122 0x15fc3dd8d5d1b39) (w 0x3620e0c5ed106e 0x22f206cc8bf1b1e 0x7043e2883b0cfa 0x369c0b781af01b2)))) (q (q (q (w 0x3fc00586bb0d82 0x13bc27d8da281ff 0x24242bf85a107ba 0x5be0058911122e) (w 0x2b1207fc73301fd 0x6be005852519be 0x1b0448a8119121d 0x2c35d80ff1236)) (q (w 0x246c48a85ed1bbe 0x1b0435d80ff121e 0x35742e240ff8016 0x283208cc5ed13e2) (w 0x3fc35741c18afe 0x7162de846e81ff 0x34343bb8a1518ad 0x276c33b81c51102))) (q (q (w 0x245c48887d1108e 0x30ec25b831f0d82 0x2394457830306ca 0x89600586bb0d6e) (w 0x368a117c9c305c5 0x245c48882251072 0x1aec35b838d0d82 0xeaa112c0ff0016)) (q (w 0x7a615e81e9172e 0x52451884030295 0x2d6411281af028e 0x89600586bb01fe) (w 0x98625b8421115d 0xc2c44081c5133d 0x1adc1b28dc503be 0x230c48b8911101a))))) (q (q (q (q (w 0x1aec36088e504c2 0x2444112814f0016 0x2c36086bb122e 0x1cc43ac865a829f) (w 0xfac25b867b141e 0x7162bf85a307d2 0xc7c0e28b59115d 0x168440687d10a1e)) (q (w 0x18842bf85ef11ca 0x77e48b89111212 0x77c46187df0011 0x16841f583e90b46) (w 0x211c28788e5096e 0x18842bf880d0fa2 0x5bc48b89111212 0x245c0a789090c42))) (q (q (w 0x2c36086bb1222 0xd0449b40098d5e 0x347441a414f956e 0x2dc40e2416f81fe) (w 0x1e442bf86210b42 0x210400e87450062 0x4400a8013151a 0x5bc4a7831f0fb6)) (q (w 0x1b0400480ff0a1e 0x2e6c174416f8016 0x68c1d541c589d2 0x38c06e89cd03bf) (w 0x2a02112c7a1038a 0x1ffc25582619792 0x17b42bc8a25147a 0xbb63d082a593e2)))) (q (q (q (w 0x260c35b836508fa 0xf2c26a43338012 0x1c0436a8361818e 0x1a3c1a685390dd6) (w 0x20fc3458d3f13f2 0x71404a80dd01c2 0x260c01a83331156 0x1adc1b28b590d82)) (q (w 0x6cc00484b70016 0xcce0b7894d0832 0x72c1ed83370a4d 0x29b40fe81d90b7a) (w 0x23c4a684190d6e 0xccc490892301fe 0x356a0e5c16f16b2 0xcde29683338d16))) (q (q (w 0x2400586c10396 0x20b415288e08397 0x240e583638f6a 0x2c0b7847d0d82) (w 0x24fc38a82248397 0x2c2426942259292 0x3841128539078e 0x10640d981c501ba)) (q (w 0x30ec25b847d129a 0x1fa419b86b706ca 0x20ec48688a911be 0x240e587c51002) (w 0x5bc0058b590d82 0x188456b83228397 0x11f44c182ec844b 0xbb6547816f0012)))))))) (q (q (q (q (q (q (w 0x17b445387a90449 0xd045598418844b 0x34c44f88ab70a5a 0x8941c488230d16) (w 0x72c17682fd0606 0x896004816f08fa 0x25941e5800f0955 0x24143458d3f0812)) (q (w 0x14e43e48805107e 0x2464b80850666 0x2c36089050afe 0x3c11a88aa801f) (w 0x15fc41f80090a1e 0x2c3608225120a 0x2c36083630396 0x3e004816f08fa))) (q (q (w 0x283c33b83e905c1 0x21425b86eb023a 0x5be3008c48823b 0x5bc08e8b591151) (w 0x20ec40087c516e2 0x237c00586c1121a 0x8945ac87e8844b 0x240e5800f1206)) (q (w 0x1bcc3138cea801f 0x2a9c32741cb939a 0x72c31282259936 0x34b40bc816f0dce) (w 0x1eb43f588251972 0x1a445b8834f068e 0x209415241cb8bda 0x17b434883470f5a)))) (q (q (q (w 0x2400781cb08fa 0xd1c4fc41cb81fe 0x1b040e58235917e 0x72e004800f0016) (w 0x72c45a8cd111c1 0x3c00586c10012 0x4400987908397 0x2a944fc42a5802a)) (q (w 0x1b04004800f0396 0xe240a5400f8016 0xcca0e5c4030d6e 0x148c29680090d82) (w 0x5245ac814b092a 0x3fc0d78147083e 0x153a170c00f0016 0x46445d40d181a2))) (q (q (w 0x34411a85ed1866 0x3fc170800b0d82 0x233a068c00f0012 0x240c0a583f71506) (w 0x51c20f81cb16b2 0x1b0448681af0292 0x2a946e8414b8016 0x1b0400780d10296)) (q (w 0x2434580ff0016 0x5bc08e40098d5e 0x53c487400f8606 0x3fc54286c1122a) (w 0x2400586bb1236 0x1b0448a85ed1bbe 0x243c00586bb1236 0x243a068c6af0012))))) (q (q (q (q (w 0x1ffa07fc00917e6 0x1bac36a85ed0796 0x2adc0b78085069a 0x246c42188090f9a) (w 0x1b0448a890f0d76 0xb4416780090016 0x2445688e301fe 0x5ec0a88b9681ff)) (q (w 0x3fc1c48dde823b 0x1b0448a85ed0d6e 0x243c00586bb1236 0x46448340ff8012) (w 0x23c4f981490396 0x246c360891501a2 0x24487800b0d76 0x377a068c0ff035e))) (q (q (w 0x246c2f680d116b2 0x2c36086bb122a 0x263578009121e 0x24fa007cb71001d) (w 0x3c3ed40d18a72 0xc400e804109f2 0x21045ba874b0e8a 0x28c400a89e50022)) (q (w 0x4ac2e183bb0d72 0x63c2408b1281ff 0x13942de888103d2 0x16cc2d683dd080a) (w 0x286c61d81e301c6 0x12dc16681691676 0x211c40688c30606 0x21ba08cc8af11ca)))) (q (q (q (w 0x13942de8c9b03d2 0x1a5c2d683dd080a 0x2f343d085b3152a 0x251c07181e30c2e) (w 0xd9425b81c505c6 0x52e18186b71746 0x1ed441681571169 0x1c041b0414b8296)) (q (w 0x1b9c37580dd0d9a 0x2dc404a816f038a 0x1eb43f58825116a 0x19e416682d1059e) (w 0x1adc1b283030296 0x1adc1b28ba30232 0x2435d86c101fe 0x26dc44e414b8016))) (q (q (w 0xd9408c814b029f 0x1aec07f86b71746 0x466004800b0d82 0xd144f786c51831) (w 0x20343e888470652 0x34ec2f483dd1186 0x3540968c0f064a 0x13fc2b488670a4a)) (q (w 0x78c06985b309e6 0xc0c1668b3b1436 0x1aec45788c311aa 0x2c49886b706ca) (w 0x27bc16b8c188297 0x3546078d3b0bd2 0x15a442a8525010a 0x252406984f309fe)))))) (q (q (q (q (q (w 0x1fac41288b305ca 0xc0c35b83650f5a 0x185c00589310296 0x3560a586b706ca) (w 0xb344598a9513dd 0x24c436080d50cee 0x1aec07f814b0016 0x52c0a7800b0d82)) (q (w 0x1b0435d80ff0232 0x22aa06ac0090016 0x35445f89170cce 0x1aec07f86b706ca) (w 0x356004800b0d82 0x46623184651469 0x63c64d8c23026a 0x3844948bab14a6))) (q (q (w 0xb940f881ef01c6 0xc0c1668c3b1676 0x203446184b706ce 0x242447288470fa2) (w 0x3c45d4135915e 0x1eb43f58825116a 0x6f4057828e8297 0x286c04a83270652)) (q (w 0xd1c1b38349153e 0x52a0a8c3030296 0x4d40a78151059a 0x101a09ac5cb0d46) (w 0x13e427d85691922 0x230a0a5c00b09e6 0xb920a7c3030f2e 0x54618180d3151e)))) (q (q (q (w 0x25240f68cf51315 0x5bc0428a8f05d2 0x209445d8151059e 0x34c0a783030f5a) (w 0x3fc28781350296 0x1e5c00586c10d76 0x4d40a580d30606 0x2c36086bb01fe)) (q (w 0x65420d414f8a1e 0x35d405d87d282a3 0x30cc29685e90a4a 0x22bc44e81511302) (w 0x52c4368451029e 0x1aec07f850f026a 0x245a05dc00b0d82 0x3fc06a80bb01b2))) (q (q (w 0x2c35d86c10012 0x1ccc6838cb88177 0x1ccc6838a3081ab 0x380206cc00b0d76) (w 0x36207fc9e51056 0x2ec5ac80d5136e 0x36600a8a1881ab 0x2ec39980d50489)) (q (w 0x107205dc00b0d82 0x1aec4a080d58d82 0x1abc00480bb0016 0x183c3f6866c8177) (w 0x240958dd8826b 0xc04432412b8176 0xd1c4d989148297 0x4ac460891b0d82))))) (q (q (q (q (w 0x1abc05d800b0d76 0x250406a86ae8177 0x2c00480bb187e 0x27ba004c00b1442) (w 0x5f4172400b8af2 0x1d2427940bb82fe 0x2b40af893a81ab 0x7640fd823c8257)) (q (w 0x40e01e8103029f 0x10c20a8c23311cd 0x274c009810307ee 0x2362081c01b03b2) (w 0x46a0bdc4b9096e 0x29bc4b241958012 0x2a4400283ee835f 0x1d4c25b8a3f09ca))) (q (q (w 0x34d422a41c58dba 0x7c653f88fe8397 0x1594135821319e9 0xfb2119c9650ca2) (w 0x17f409b4235875e 0x22fc4d488ba826f 0x6940668120848b 0x13f427940cd81e2)) (q (w 0xb861b988a2834b 0x2352176c4af0cd5 0x31d426a830187a2 0x23cc2f888ec8647) (w 0xcce409891e864b 0xcde5788d6305d1 0x230a1a4cae7115d 0x176c6bb43619aaa)))) (q (q (q (w 0x306c45743639602 0x2d34004817a86cf 0xf1e1b2833a8777 0x177a1e6cccb13c9) (w 0x35c21eac5ab15ee 0x121c21e43db868a 0x2ac5f58be707d7 0x2b46134407800a)) (q (w 0x118c36d8703018e 0x1a3c268827502be 0x134a0afc4b918f2 0x27a401e4419818a) (w 0x22ba20dc0f301de 0x107659d88c3059a 0x3cc07781030081 0x3be281804b0632))) (q (w 0x10ca081c4fb131d 0x72210c4b10b82 0x16e42d8401d8d5a 0x5400880411056) (w 0x4318026 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,2089179),(5,7248633929),(6,968378385838825631),(7,2535600816101920690255795576684548),(8,113261375897747),(9,113261375938718),(10,113262785314974),(12,963883583579685063),(14,8855310942778535436399),(15,188186834760201105790816354310),(20,91812979384361),(21,3210102794783312519188),(22,1513279301301706828),(23,3800470662737129971748),(24,106663500726279),(26,1753095),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,8744815139666842198179),(50,423386199232077855),(51,104465886920727),(52,47834259382294),(56,13691617436),(63,14942214005766452543494),(64,572008835561701407),(65,68724980293705),(66,1024029),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,72846304040963891955007624),(74,68723637944349),(79,100616455241791),(80,126457461932231),(81,69826572541993),(82,60480052191273),(90,10404224894390134603803),(91,106663500767381),(92,10403119253),(93,252231819058225183),(99,1243008891927830546),(102,55617340025842873998188680),(103,1144052859925217504),(104,118781573882014700283232260),(106,972895730837864601),(108,1080977171944816752),(114,10256632915856673923090),(115,10256777031044749778962),(116,10256777044239291965458),(117,873787398823288983),(118,873798943896707223),(119,4706051403019945365448266207142039),(127,927842140230500392),(128,7896107292886314451095),(129,1040455223410761878),(132,76169927532045205417214044),(134,6612318096855620969749511825203209),(137,4464440851152175808532),(140,7315578957),(141,1144050660432199899),(142,23575750731573682906464262),(149,12629004750034642023317240070635831300),(154,1153054011530477741),(155,14315182367881767813124),(162,103366643802266),(165,1116976278525124663),(167,70124486763725866201800840),(168,9372081028507381710934),(171,37783396483962196598063108),(173,34088618950685),(175,37782326473707485906731012),(178,414364153013288985),(179,9445818463005818871979),(180,47832715681817),(181,968380583385440407),(183,8389533773),(186,128657894359165),(189,14631485523),(194,8523595807),(199,61028734484559),(200,10805797016),(202,136355080093915),(209,1297054836638056472),(210,136904298913942),(214,88521290514584),(215,8892375593002575126564),(216,123156108132504),(224,481941790480883767),(226,138850825897456141781044514376777770074118),(227,117571651816631147593515012),(228,819750801170038951),(229,8634121188616904990914),(234,1315075283132653602),(235,136352864600133),(239,87044946660746409988554776),(240,103915929796773),(242,69822679687203),(244,1260098282118112458754068413854438220898631686),(245,69825900961833),(248,138553499271261),(249,10846928735012546469922),(250,10847144907794660253730),(251,727939572774482331711354249224),(252,788223404620939427),(259,8523323606392395554974),(262,819750800968704162),(263,752701397239825061232456826909),(274,4169459615996836462671),(278,1049443179064270998),(279,8560329615803773542450),(280,8892389092256921264297),(281,2292184664666079042735703123427332),(282,12027664488512367419461),(283,8301940156211544694937),(285,6044425489279064998303697939562530),(288,72846340749793457857699976),(290,8855473085557984772154),(295,486442639986982957),(300,1058459173606678686),(303,50512935704933084584118407525000536089),(304,37783101313549465609904132),(307,9445872506202152861883),(310,274750366615412774),(316,11476992165),(318,15772237997),(322,131957100281965),(323,1067454278904684692),(324,9298239979323288158311),(325,117654656983057),(327,144294678647088453969743795054987790475282),(328,62129655570479),(329,571987942156083236),(331,1342104577746755623),(338,1053955574180593770),(348,563012083210625065),(351,11216124826914795126824),(352,1058448727910678691),(353,1248968329119399527176746130041626525287186438),(356,97318457409704),(357,131954214576300),(363,8389238857),(365,11216124833512066236456),(368,981884782848458815),(371,65108619976677221860663165035908726302504646808223748),(374,9445818463007429894349),(376,1040440378393026711),(384,138551887888453),(394,54832805004209218390840193327301165123),(400,138553499009116),(401,1135017063367720980),(402,1135035763588440154),(406,307037240588836579333829165060),(409,1144052859521712237),(410,1058449279075852442),(411,64684394222759312779304998),(415,8633932013241286017178),(420,1135035761172521014),(424,307032101584110996091390001156),(426,112162871140533),(428,139101912670395),(429,112712626946228),(430,118478862735219878479069208),(431,1663173),(432,1135035761440555066),(433,139650460467263),(435,1135009372893061174),(445,69825901060143),(449,122106156644342787438133278),(458,139650796044470),(459,1040435979809480854),(474,9298194910891220017246),(477,14362329171),(479,1058459725174702275),(481,45084876234772),(483,103366643630143),(486,72846303932862655343345815),(487,1035946675981082824),(490,8707921676262193184972),(491,15637995717),(492,8523409190180558913694),(493,14499483149046451929092),(496,7248511044),(497,495452590436900937),(501,12175328522440708546626),(502,12027664488512367419458),(503,12027736546106405347394),(504,12027736550504854511682),(514,963883583378350274),(515,817078208771338063420154093587),(516,7248601156),(518,69827377897575),(524,50583038042137),(525,70126220901797728548495511),(526,9297996782744185012262),(527,118211325837470),(528,72846082639502610793832584),(529,16980066362),(530,9372081032906099441784),(531,982955220867270668340573839368),(532,1080992568865448047),(536,8892371088303302451358),(540,132506654793897),(555,1486240109874995269),(569,1153054011328929968),(591,1513254010252525640),(592,2271823016320594566124354790293510),(593,54832805016591036930521666209578516547),(598,1157565308880167036),(601,8389410861),(602,1080978823360118984),(610,14647124667723489001476),(613,2555858464789129534723152861593606),(614,5570330645),(622,139103993028781),(624,3800421123141765840937),(629,463922444504735766),(632,102266796236910),(640,249),(642,1564852),(674,1044962120432017583),(675,3800470677032324751383),(676,139103322218668),(677,69824827342879),(678,138553499295962),(690,7248076835),(706,58829979541554),(707,58829375422499),(733,17047724158),(735,128655343722588),(742,69826371051551),(745,90069069184355891866329122),(759,62129789820973),(776,139104127639708),(777,126458200129553),(781,129205368479914),(794,855784546662342809),(795,58830784684073),(809,14315236413278399889412),(818,9150620988537844490281),(835,56630352240695),(836,53881908715575),(844,9482765993798876291230),(857,91882494631631095138156576),(858,140203907621054),(862,698225990808482368784529850389),(863,1260139118661004613611700301475312683729420294),(866,62127574949958),(870,14351864145614343290884),(871,10994759399378321236002),(872,14499438098204019703812),(873,1769969080590188548),(874,14647012050793696116740),(875,14794586003383372529668),(876,14942159955973048942596),(877,14794631044877875544068),(878,15089787958356128956422),(881,3252489),(882,14462675240287337824262),(883,14315015698961427202052),(884,188180185373013794954013704196),(885,14610163604140780027908),(886,14794640053176776130566),(887,14942204997467551956996),(888,14905230450025941975058),(889,14351918195407746891782),(890,1582216129875072045039775274549252),(891,14610172612439680614406),(892,14646976032994008252434),(893,14351828127814655426578),(894,235235811468354868127023104006),(896,3252501),(898,3186967),(899,3252503),(901,3186971),(902,3219739),(908,3350817),(910,3219749),(911,3252517),(913,3186983),(915,3252519),(917,3350823),(918,3186987),(919,3219755),(921,17114259631),(926,14499402080404331839506),(927,3219787),(928,3219805),(929,3318091),(930,106663500726277),(933,106663500726289),(934,3187015),(936,3252551),(938,3187019),(939,8389353540),(941,981891382267494490),(948,873800593164091450),(950,62129319632943),(951,3187039),(952,16980426854),(955,1135039063197188132),(958,2515296122368746694291070814126084),(959,3187055),(961,13540207406371123019780),(965,927837191354384408),(966,13422370833),(967,927851486079336520),(969,69826371084375),(970,15436513379),(971,32439351566358),(972,102266259726501),(973,123709488226505),(974,10201006085),(976,4161208337),(977,56630687899670),(979,118761685106791),(981,139104396091548),(983,117658147291287),(985,1067481769648562348),(987,8389492781),(991,132507057873052),(995,1135013769598091388),(997,6577430605),(999,1024045),(1001,873798394140835894),(1003,132506923384988),(1004,855785096552456355),(1005,963883581633183830),(1006,59380540481577),(1008,131953878605916),(1009,508939747201572905),(1010,102265051635863),(1011,113812272791734),(1012,1053942376483864633),(1014,129758144110765),(1018,279807698323423920401317855238),(1019,69825297080375),(1021,131957099831405),(1023,7248633924),(1025,102266796236894),(1027,8523287544602980450359),(1029,1144042956669296708),(1032,579420621525194965370460889138),(1035,1040422779226832918),(1037,129758144192675),(1039,968374537346662553),(1041,1148520721666203814),(1043,571989592027619366),(1045,113261375971486),(1047,113262516822174),(1048,981897980142665818),(1050,127007418859678),(1052,1044962120633270430),(1054,544969643463589910),(1056,1035941175671111782),(1058,100065961246871),(1060,102266125508775),(1062,14462675234789779685392),(1063,92369178271801),(1065,100065759666233),(1073,9298240003514221715480),(1128,8855491107653075984456),(1169,100066833408057),(1170,129758144274627),(1171,14462598659850004201478),(1172,2089303612203088261587729672962052),(1175,15034024005),(1176,127008694264009),(1177,69826370822199),(1178,129207382008015),(1180,1835132),(1183,14499483139698522718212),(1185,1085496715363246236),(1186,9371999958214516793416),(1187,3210012722792375926809),(1188,563012079989489709),(1189,1144042963649069167),(1191,17114292383),(1193,17114833137),(1194,8523595835),(1195,60480320782378),(1196,508940846511759392),(1197,68726859587658),(1198,69826572541994),(1200,1342104578082299938),(1201,6577414194),(1202,7248601124),(1203,6577266724),(1204,745477),(1205,56630956449871),(1206,463924643528065103),(1207,69823149498407),(1208,6912770084),(1209,16913473660),(1210,69826572509246),(1211,824258248953872534),(1212,2064564),(1213,1040432681274646678),(1214,127008023011478),(1216,8389361723),(1217,712709),(1218,69826572378191),(1219,69825297244231),(1220,69824827506767),(1221,68727060881444),(1222,8523472958),(1224,69826169856070),(1225,3758301189),(1226,8523489359),(1227,62129789821002),(1228,1040432131384615062),(1229,127558852731081),(1230,17047691390),(1231,127558852468905),(1232,69826572509222),(1233,6912786470),(1234,9298122893429356421158),(1235,7382818886),(1237,1884165),(1238,69825901346895),(1239,8389533788),(1240,9372081028507381481530),(1241,8389533756),(1242,139651399532613),(1243,8389533755),(1244,495452590436966473),(1245,495454789795766345),(1246,8523595831),(1247,101167351906343),(1248,1753093),(1249,15571148839),(1250,8523726903),(1251,499933647257067552),(1252,128651249950725),(1253,752135226389880882),(1254,2292105426830165765949484571869188),(1255,118761685704863),(1256,972895730905194646),(1258,132506654941350),(1259,8523364145387386757278),(1260,569483248557709473859642834972),(1262,118779765880413047222304772),(1263,2693476858882863341588),(1264,14832672962),(1265,127558852731075),(1266,113261375897751),(1267,127558852731087),(1268,1044962120968724638),(1269,70126220762173494508462216),(1270,2576143350272859703850055873200134),(1271,7248560201),(1272,68727060914268),(1274,8389484636),(1275,463922444504809545),(1276,131957099831356),(1277,15905644580),(1278,140754602647735),(1279,2089281327771039405301756061679620),(1281,69826169856055),(1282,817073675336435017756311044138),(1283,34088618926117),(1284,131955422748872),(1285,7584178244),(1286,53881573171255),(1287,14647012062340782800900),(1288,8389484604),(1289,14832083052),(1290,876621),(1291,113261778682014),(1294,14351958748145626693636),(1295,69826169856038),(1297,131954952347757),(1299,1044962120432017571),(1300,127006882062499),(1301,6577381426),(1302,6174728212),(1303,12818833502),(1304,1135020367473262716),(1305,69826572542046),(1306,6174728260),(1307,6174687305),(1308,62129789829161),(1309,118761685901513),(1310,7584178249),(1311,6308945942),(1312,129205368479919),(1313,1144042955796766823),(1314,56631157776457),(1315,2089140),(1316,60480052191267),(1317,495452590436704297),(1318,562984042040238121),(1320,69826572509278),(1322,68727060791356),(1323,14832083004),(1324,842274297670394025),(1326,69826169856094),(1327,6174728265),(1328,463918595878494230),(1329,69825901084719),(1330,60480052453449),(1331,8523726907),(1332,6174761033),(1333,127008090284227),(1334,127558852354211),(1335,1085495067505197165),(1337,6912884786),(1338,163425616602532670644250787844),(1339,14832083003),(1340,12818833518),(1341,5369307206),(1342,8523669551),(1343,123159933067357),(1344,62129655382057),(1346,1117005968963780728),(1347,68727060938832),(1348,62128984006692),(1349,17114734817),(1350,9408767321931125080118),(1351,2089023),(1353,8670983144969795371167),(1354,1080966173539803194),(1355,1148556460089540832),(1356,1058469622188564652),(1357,15705358435),(1358,118210789105823),(1360,32439351566374),(1361,9372081028500267327591),(1362,1053944575775555645),(1364,69824827285535),(1365,571990141984759834),(1366,1040435979876753577),(1367,7382818854),(1368,131956429242493),(1370,60755311598650549368701076),(1373,69825095983174),(1374,499930348655099951),(1375,129758144356557),(1376,1139539911093215405),(1377,51682885541955),(1380,1053962723153952922),(1381,123709488177350),(1382,72846340934452039373889689),(1383,129758144454863),(1384,127008023109798),(1385,10773384958046126833704),(1388,7181393970),(1390,132506654941382),(1392,571987942693027862),(1394,101553901260615070033190937),(1396,15034138707),(1397,884741),(1398,562984042241654832),(1399,562982392772878384),(1400,279255616248537126),(1401,932356736383549611),(1402,98967321780281),(1403,119860459299015),(1404,127961291594075644193300841144209903845382),(1405,6174687309),(1406,1237808428613900994150928904167164654137769990),(1407,495452590436917327),(1410,15121510078609214046209153087049875460),(1411,104465954168855),(1413,7181320242),(1414,21103076649220553042591711637287256068),(1415,58830784970802),(1416,571989592027619350),(1417,62129789599785),(1418,7158174459200237707356),(1419,968378385838825625),(1420,508940846780317737),(1421,102266796671027),(1422,118761685704857),(1423,508966138702258217),(1424,60755311630180695435149465),(1425,128658296160306),(1426,69825297080351),(1428,1751945887061426180),(1429,1080990369439539262),(1430,572019282264154167),(1431,6107578445),(1432,69826169520175),(1433,12175328524639866028107),(1434,8389320781),(1435,14499703833672449916932),(1436,2693476862731758125081),(1438,970579147049783329211019296774),(1439,7248355364),(1440,851265545885409330),(1441,499930348118155300),(1443,5503524884),(1444,14462819345029113585670),(1445,4026990609),(1447,14497275927),(1448,102266662019166),(1449,1769960285570908164),(1450,1053965466630742119),(1451,127008023060646),(1452,17114292407),(1453,279256166205571091),(1454,1135033558256656420),(1455,132506655056073),(1456,4899520520),(1457,118207566970953),(1458,30788271939592),(1459,1144046262452387951),(1460,1080990366486749295),(1461,15704948835),(1462,118478862735219878479077401),(1463,69825901289551),(1464,8389533741),(1465,3505160630171020443679),(1466,927841590474686518),(1467,9150639029325103300719),(1468,51682885148691),(1469,572013784102264911),(1470,927837192025522216),(1471,283757564930498568),(1472,1270064574820999191),(1474,8389091373),(1475,698225385275562317755575418908),(1476,68726389317673),(1477,1486237360290619461),(1478,698236568872411421204048740375),(1479,15839617067),(1480,127558852403369),(1481,1135009369202589759),(1482,127006882062511),(1484,328801260268757017),(1486,38386604771976469790736409),(1487,58829375496247),(1488,1053954476615459010),(1490,2287662005008608698387),(1492,807167736395668423812269285401),(1493,6308945990),(1494,132506654728361),(1495,10256777031044749778965),(1496,6174761028),(1498,9777116656828877504516),(1499,53881573171235),(1500,60480052076579),(1501,118210990366873),(1502,499930348118155272),(1503,69826572116015),(1504,8389091357),(1505,50033282621513),(1506,860289794953273506),(1507,3062357696612105732102),(1508,4612172451722599923716),(1509,69826572542014),(1510,5839142919),(1512,47833923788870),(1513,69826572173359),(1514,69826572148783),(1515,8892371098751414689994),(1516,7584202769),(1517,69825364353097),(1518,1747441190875791432),(1519,117661368910023),(1520,508940846780317743),(1521,68727060693040),(1522,1342130966160039973),(1523,51683221266458),(1524,69826371084367),(1526,69825901322319),(1527,1144046255204180077),(1528,1062978718233223331),(1529,7181361202),(1530,1747412050193326098),(1531,1927017100693637863179502787624964),(1532,10994736877532027912235),(1533,1513254010252492869),(1534,123159128162462),(1535,1835128),(1536,963140926683791400864667795462),(1537,9372081028507381448758),(1538,1135007170179334207),(1539,9371630605862884007959),(1540,574473699433001613256558190728),(1542,8389361709),(1544,807167736432570915860274233366),(1545,7248355348),(1546,170849024859902946555495235588),(1547,69825095983159),(1550,8389492827),(1551,1751954682080706564),(1552,62129789829167),(1553,60480052453443),(1554,1144046262452748456),(1555,68725651423282),(1556,54431328804884),(1557,1013428126947401881),(1558,571987942693027878),(1559,129758144192687),(1560,571987942693027887),(1561,8389492795),(1562,4169450580208131653679),(1563,5838970909),(1564,5838741533),(1565,47832917016605),(1566,5839134797),(1567,17114833121),(1568,131957100445876),(1569,9298239969427482067052),(1570,138554170409069),(1571,1053968768856744030),(1573,1024077),(1574,8389484580),(1575,1135017065582444580),(1576,8389451853),(1577,69823149367319),(1578,571987942693027871),(1580,117572721930475793989894150),(1581,72846340749790159054356616),(1582,314463973982547148126529126406),(1584,59927544922157),(1585,391843957598208031),(1586,968387181864665239),(1587,14647174186978827886626),(1588,123709488029849),(1589,8707921675158453280930),(1590,495452590437032015),(1591,1058450378587496602),(1593,127558852468911),(1594,8389353492),(1595,128654941069421),(1596,8389353532),(1597,8389320733),(1598,968382784355098791),(1599,6174687299),(1600,8523096095),(1601,69825095983166),(1602,129205167120559),(1603,2576175528250441160245465306939396),(1604,3210012722792375828505),(1605,5839044630),(1606,139102046765214),(1607,12396716462477425541128),(1609,3800358079344857653273),(1610,213307940339721),(1611,6577119251),(1612,69825095983126),(1615,1085497268139327537),(1616,1085497268138287153),(1617,69826169856062),(1618,72846340749794557503545480),(1619,97318457401512),(1620,968378385771577503),(1621,69825095778335),(1622,109409930666087),(1623,68725584134173),(1624,8389353501),(1625,70126220762172394527023240),(1628,927843789497942074),(1629,579387977797812130688010534940),(1630,138554573168797),(1632,123159329726664),(1635,1144046254264148023),(1636,8560329695528098390185),(1637,1085494517682479270),(1638,1080992568865447991),(1639,963862687354896441),(1641,69826572410959),(1642,314474552267922711566639742980),(1643,8855473100951147896918),(1644,1053925883809447993),(1645,571991241563504671),(1646,117659958665270),(1648,8892393620597372215465),(1649,56826302738952798155849876),(1650,1044962120633344158),(1651,4464440851153048338457),(1652,855784546662473897),(1654,103914654646424),(1655,8523364145386782736542),(1656,1040435979809628329),(1657,855786745417285800),(1658,188180185631299740482142339076),(1659,9445818460806795608232),(1661,1144027566728003710),(1662,9445818463005819003055),(1663,127008023011494),(1664,8523364145387923792055),(1666,122105640121996824505810976),(1667,17114259615),(1668,614076899398386931573699428514),(1669,860287595661549730),(1670,544997681480040489),(1671,1040450275608215705),(1672,6936804533563641110676),(1673,119861129478212),(1674,68727060840484),(1675,1144019320927740062),(1676,1085496717510803612),(1677,1135039063197188164),(1679,9297996782744386895935),(1680,8633895951455629451327),(1681,79791760677940109869613080),(1682,1040435979809579158),(1683,1135033558256959558),(1684,9372081025208846090310),(1685,132506923262125),(1686,117660227100730),(1687,131955757547603),(1690,127558852665547),(1691,139651869827258),(1693,129758144225455),(1694,1144046262451945540),(1695,138554573144173),(1696,123157517164654),(1697,1053942376886517823),(1700,9298212981914779746415),(1701,66800678647564632935727268),(1702,1053952272356966436),(1703,1135009372893577279),(1704,8855473085557985108026),(1705,76170960747876115205316732),(1707,76170813101875824142565458),(1708,69826572542026),(1711,873803341943267476),(1713,7896044216645155479575),(1714,138552827412563),(1715,846779545894019226),(1716,1085496717578297503),(1717,129758144192685),(1718,9298122893429356421191),(1719,1144050657008746559),(1721,1040445327000658083),(1722,1062978718501462174),(1724,1080992568865448030),(1726,972895730032459929),(1727,1135024762163789844),(1728,123157785583724),(1729,986394981894971547),(1730,129758144094381),(1731,127558852403371),(1732,1062978718367342748),(1733,1116992771199557683),(1734,5503483933),(1736,1144046262452551806),(1737,8670897547437199876254),(1738,1035930177400258623),(1739,106663500800151),(1740,418867754452779037),(1741,8633932013240480686234),(1743,927842140230459543),(1744,102266662002780),(1746,1040435979876753583),(1747,17114292399),(1749,1080992568865447998),(1750,21103583714416332946942206356913963012),(1751,68725651308573),(1752,7600900832114974679198),(1753,127558852632771),(1754,131956428742765),(1755,8486403093895949672520),(1756,1035927978377003071),(1757,9372081028500267327595),(1759,128657893859437),(1760,128657893859388),(1762,138554169589859),(1763,1135043461243666541),(1764,2072800),(1765,968382783750889624),(1766,4612176961918223188016),(1767,427872753006354440),(1771,128107534688406),(1773,8634112156673470488634),(1776,534942657727371861212458492072659976765444),(1777,136351657132089),(1778,72846340826355751168843929),(1779,9445818456959310553289),(1780,1013429226660176027),(1781,5608062417580499017736),(1782,8389410893),(1783,1116994970558857308),(1785,9150512907099087233144),(1786,193134968324319696343904960528),(1787,6913015815),(1788,71335294299873495299317918),(1789,62129319567398),(1790,563009882308452372),(1791,1058458075168858268),(1793,252219173265154070),(1795,15905824827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a220c41f0fb5 0x11be1b2837305f6 0x4c00889e51056 0x10c44204471802a) (w 0x11c45e58ca301b2 0xbe41888a1688e3 0x13a223cc9e51056 0x19e416882cf1252)) (q (w 0x1d6a255c94701ba 0x8c42208c831532 0x285c23882a517fa 0xa9600a80130022) (w 0xca437e84ab0239 0xd1c66a8c55074e 0xc0c1528769059a 0x1d14018847916ea))) (q (q (w 0x5400980110e96 0x210431f898d0d56 0x323451886a90862 0xe6a08ec501150a) (w 0x1a8c108811d01fe 0x5400886a9003a 0xecc21e401d8026 0x12fc2ab8af909ca)) (q (w 0x20ac237801c823b 0x54009801113ca 0xa9641a8840803b 0x283c21e85d10cf5) (w 0x1d5435e83b1090e 0x118c37386eb0e16 0x1a3c3498a8d04ea 0x13440428b151302)))) (q (q (q (w 0x1d2c3a2803118ea 0x12e400a80130022 0x7467d80091062 0x11be64687c68863) (w 0x4c00a80110862 0x3fe07f87d28863 0x20c4238c4b914e5 0xa9400e8cfb0012)) (q (w 0x67c0c1811488f3 0x1b7c09980c70092 0x1b5c366870f0e06 0x54c1d883d1141e) (w 0x134c268851b0a32 0xc7c23c82d1059e 0x4c00887450062 0x20c425c8211002a))) (q (q (w 0x10c400e8cfb0012 0x60e2808a850606 0x60c3b482cd08f1 0x3fc00a80110026) (w 0x84400a80130022 0x3fc298846e81ff 0x5400880091062 0x7600e8cfb0026)) (q (w 0xf2c2c7812b0d29 0x14c463a8ded09a2 0x1d2c3a28031039e 0x19ec00e8b7d1712) (w 0x244188c8d1462 0x5400980110aee 0xebc3c1864281ff 0xb3c01789a3091a))))) (q (q (q (q (w 0xc140f68a4b05a2 0x14c408441838aee 0x25c44c58183151a 0x1d1401880ff189a) (w 0x19ec351801d16fa 0x244188c8d1462 0x442808a850aee 0x20c425c80150026)) (q (w 0x122c2d340ff8012 0x2ff2084c9ad0c7a 0x1b441ef878f09f6 0x18fc3ed892709ee) (w 0x1aa42d284e30316 0x19dc16889bd0212 0xdcc0f282e9185a 0x1d1401889e503da))) (q (q (w 0x5400880410e96 0xc2c07f8cfb0026 0x1404542801d16fa 0x28d452680d08213) (w 0x10bc34083c11462 0x249c08d84b1142e 0xf942b0875b0f1e 0x107c3ed8c3b1906)) (q (w 0x1d2c01d87450062 0x263435585990082 0x1aa431f897501b2 0x54008801317fa) (w 0xc2c07f8cfb0b4a 0x2a1433b801d16fa 0x10c25040d18a02 0x28c429c843e8307)))) (q (q (q (w 0xf043618a35076e 0x1e3c258842f19ee 0x1c244ff80e50306 0x1bb4058811b0e7e) (w 0x1584645875b124e 0xec3a280311906 0x328c2cc80410e96 0x25d406c898d0d56)) (q (w 0x19dc0848bfd0c7e 0x1aa4068859f0cf2 0x745be80ff19f6 0x4c00a80110a02) (w 0xadc1d540418882 0x30ec5e881a30dce 0x1bcc3a281830616 0x1f6c2b086ed0e2e))) (q (q (w 0x1d2c3558975083e 0x5400980110062 0x2df4354863f131a 0x33ec2808a85003a) (w 0x35c368401d81fe 0x322c3c585830b02 0x12c460485071456 0xec3a2801d0f1e)) (q (w 0x15844938bfd01b2 0x46c31f874b0062 0x107c3ed8c830eb6 0x1aac354898d0082) (w 0x4c00a8cfb12ea 0x166407f85010022 0x742cd8a2a803b 0x1aa4020841f0fb6)))))) (q (q (q (q (q (w 0x1f4c04f80ff19f6 0x444f2882b0212 0x4615280150026 0x1a3a009c16f127d) (w 0x86a00ec5390bee 0xe6a018c2bd0612 0xe44008403b8122 0x1a9c15086aa8083)) (q (w 0x34642485e6813f 0xe3c1c88cc90021 0x3be1f980ee81b3 0x3fe283804b0841) (w 0x2282084c313162d 0x21f208dc8b5059a 0x29648288ab014a 0x2a020c1c5b90419))) (q (q (w 0x1904347821b88ba 0x24fc3c4860518a2 0x2b72152c9270dba 0x12c428542b787f2) (w 0x23d2182c5730ae2 0x2a4c57b43098a62 0xb8c1a083c6883f 0xc0c4f786770d22)) (q (w 0x247c0f188490272 0x183c21c88b10b5a 0x182c5d6801111ae 0x19b42f487bf0962) (w 0xf1e2dc86730952 0x179c210c41f0b55 0x2eb400883c70c1e 0x19b423986730952)))) (q (q (q (w 0x10821e3c5b9123a 0x10be2ef866b08ce 0x226c0d38d4b0ae5 0x10bc30687bf0cc2) (w 0xc0c48f8aef118a 0x69e48e82b11162 0x1a84424846706b1 0x15242f085df0cd6)) (q (w 0x8a411181a70c16 0x10e41e382c70b72 0x8a630682ec834f 0x69e2dc81a70b59) (w 0xcea217ca13123d 0x15cc0d58ced0322 0x247c57788c5085e 0x12a433585e90c16))) (q (q (w 0x1c40d380110736 0xb1c16283030452 0x16e448e83c70562 0xf520d3c4391162) (w 0x44567806d0b72 0x10842ef43c7858a 0xb1c2dc806d078e 0x141c60384e880db)) (q (w 0x239c20284bf086a 0x2fc63a43c787ba 0x23c1e380f9017a 0xfc0a185ab007e) (w 0x177c4628469088e 0x16e40fe822b15de 0x10e44588303123e 0x346447a80710562))))) (q (q (q (q (w 0x16e42d682c700da 0xfc55f8010807f 0xb14163806d00e2 0x1b61678c14807f) (w 0x1b0c334865f007d 0x3e661988c4807f 0x8ae48f8c1d11e9 0x12a40088d6907a9)) (q (w 0x14a2162c66f0ad6 0xf1e20f822b0276 0xf1c00889350455 0x17a430787bf0b56) (w 0x16e401f8bad058a 0xb142f48a130d86 0xfc48f85b9175a 0x8ae48e81a70d86))) (q (q (w 0x8ac30684af0cdd 0x16e448e81a7007e 0xc0c458403f9202 0x22c0448010834f) (w 0x188c48a4087810e 0x16ac11385b28113 0x11b457b85aa8117 0x34606885b28457)) (q (w 0xcf2162cdef1235 0x291444543c784ba 0xe2c00843d59112 0x65c1cd4405871a) (w 0x8ca20fc33d0672 0x33d42ca42338bfe 0x14cc1198421982a 0x10be0df85770a5e)))) (q (q (q (w 0x24fa218c38518dd 0xea1e4c6d10792 0x214009403b811e 0x15f40fa40139292) (w 0x2bfc32744418aee 0x1cdc35944698c56 0x32c043446f8de6 0x11ce164866e8197)) (q (w 0x160c33d81bf0b49 0x12ae2f8887a88f3 0x1d0c03f855d08ad 0x138e24382470e6a) (w 0x21a01ec0f70079 0x320c44540bd817a 0x2e5400c85e681ef 0x218c43442ab8556))) (q (q (w 0x13f61b9889a89cb 0x142647b8b551201 0x1642068c27d01a1 0x132633a868f0992) (w 0xe941d389dd1691 0x143627d89d08a17 0x21a294c4b71311 0x2e4441c413f827e)) (q (w 0x247c55186a88a9f 0x13f627e88848ad3 0x35422b5cc05123d 0x28fa2c0c6a712aa) (w 0x13422c1c55901c6 0x166e25c852f08b6 0x15ba2d3c4b91785 0x140c27b45c3833a))))))) (q (q (q (q (q (q (w 0x5c0a644f787ee 0x29e0538086802f 0x21a0a4c149010d 0x3ec04340c98192) (w 0x50e0a1808681f7 0x366a043c13d010d 0xb345ce413d8286 0x4ae011812a829b)) (q (w 0x8ca234c57708d1 0xbfc0f4423380be 0x171639481f483d3 0x1aa2122c3dd0489) (w 0x57c63a45d1938e 0x176e1ba86a882bf 0xddc2a545ed8c62 0x14a42f686f50a97))) (q (q (w 0x230c5b8816f010a 0x20943f588870d02 0x1abc45f88c50f5a 0x183e6288dac8bef) (w 0x2dbc3e780850a96 0x230c21c88bb0c2f 0xc2c443886f0d02 0x23143d688250fd6)) (q (w 0x1a0430b88c28c33 0x1eb441287eb0c2f 0x18863578887118a 0x1aa2161c2c30c1d) (w 0x743738c8718b2 0xfbc2744623810a 0x10c37c810b000a 0xeac10f81cf0346)))) (q (q (q (w 0x1aa414a829f1686 0x321c3a686f30e2a 0x37b4373893f0dd6 0x2143e785291456) (w 0x35a465c46598a96 0x1b9c49a86f3051a 0x14b42988539116e 0x21bc32c8677184e)) (q (w 0x152c31188bd0872 0x34b429487cf010a 0x1fac44386811186 0x186426d87ad104a) (w 0x230435788c50bee 0x188445d889d0a02 0x188629d84188bef 0x12dc3108b35166d))) (q (q (w 0xd3463086908cb7 0x209432d465f86e6 0xcda32dc8550f5a 0x196c493837f12de) (w 0x1fac51f85610abe 0xc1c26d8d63104a 0xc1e46188c110aa 0x101c099807d0879)) (q (w 0x101e25c851b0a32 0x196e2ff81d3167d 0x198624782950de5 0x258a333c7cb15f5) (w 0x19fc443457f8afe 0x19f629887e08cd3 0x1a5600486c1116e 0xfd40538c1f0cb1))))) (q (q (q (q (w 0x1b9c2d685ab0412 0x1eb441287eb149a 0x21459a84b70b32 0x1f3c6434659913a) (w 0x1a5e3d688250fd6 0x1a5c32c843910dd 0x1b1c30c8b350a52 0x1a2c33488c10d46)) (q (w 0x231230cc5f7113a 0x22e42fb86190d2a 0x30fc45c45f7916a 0x196621188c28c33) (w 0x30403645f78bee 0x309c6898c0d02be 0x1fac45b853118ea 0x1b604287ad104a))) (q (q (w 0x1b9c38b866103bd 0x200c59a81050db6 0xc1c32f8aa909e2 0x1b400488c506c6) (w 0x20943f5868b010a 0x22d418182df0f5a 0x8ba036c6691182 0x230418182df06c6)) (q (w 0x1a0458d86190cd2 0x34b403688c305be 0x24c445c406d8bee 0x2302036c06d060f) (w 0x230a2fbc6690606 0x22e435786bb0d2a 0x91612284ee8c33 0x364c0e689fb1ae9)))) (q (q (q (w 0x32e41028991117a 0xf741f980fd01f6 0x231451d84ef09e6 0x13ec03688bb0c32) (w 0x31442104205913a 0x1a0446187cf012a 0x7b40f78b1b05a2 0xf7406989a315c2)) (q (w 0xd8c2bb84ef09e6 0x13ec10282df0bee 0x23143d688250fd6 0x22e403688bb0c32) (w 0x26bc54588be840b 0x22dc34088c30a62 0x185c44343f38012 0x20943f58619118a))) (q (q (w 0x22d403688bb0f5a 0x15740c2406d840a 0x1aac2ae860e830b 0x23145f68c87010a) (w 0x9d454a88b91516 0x14c463c8ded0d1e 0x221c34088c30aee 0x22dc3d688250fd6)) (q (w 0x19a40368599032a 0x23142948260840b 0x230c45c8a9507e6 0x102c3d688870d02) (w 0x16dc45f85bd10de 0x22d403682051176 0x1b610288bb060e 0x36ba102c63d07c5)))))) (q (q (q (q (q (w 0x1a0446183d10a76 0xc1e03688b3110e 0xbf41888c2d1139 0xb7443788c5036a) (w 0x73400f80090daa 0x13341a088b70dd6 0x12ec25e8607017e 0x136434986790972)) (q (w 0x20943f584d107c2 0xb5c1e883070f5a 0xf8e03688b31186 0x2b8442a83131139) (w 0xbf436a80a90182 0x19dc2bd82dd0dd6 0x16440e682710376 0x1fac1a0868d167e))) (q (q (w 0xf4418387ad104a 0x24462806d1166 0x6ee05f8531116e 0x321c1ba884d130d) (w 0x43c02243f38a16 0x323c53d83f30616 0x24fc3718765005a 0x17ec30386eb00c2)) (q (w 0x20943f581bb0d22 0xb5c1e883070f5a 0x19a4460806d1166 0x14c445b8009118a) (w 0x2d8a087c8c307c6 0x1d940d98d97005a 0x22f467a84510a4a 0x1654291801f00c2)))) (q (q (q (w 0x12f42fd86070be2 0x304c33a84bb1a5a 0x24462810f09aa 0xf8c2968531116e) (w 0x20943f583d105ae 0xc1c03688b30f5a 0x108c33486831186 0x43e53e82c280db)) (q (w 0x6ee4d6863d18d9 0x2182161c40309dd 0x14046e343078be2 0xfce255830b07c7) (w 0x220418589731b8d 0x17c446743f387e6 0x108e2f888de8843 0x240a040c5610101))) (q (q (w 0x17c4303883b0c1e 0x17c43038cba899b 0x1004201841a89b3 0x142e16785868837) (w 0x100c07e89e901f5 0x278c07d45878802 0x57e298815e8bef 0x29a230bc5f11205)) (q (w 0x10e43fd46198a62 0x13d427d8dbe8cbf 0xfec51385f707f6 0x1fea2fbc7fb0b6e) (w 0x34c645468395ba 0x17dc211868307ba 0xe940838dfc8d07 0x2cd426c83750756))))) (q (q (q (q (w 0x2eac31080db0abe 0xac419984b709d2 0x17a4335866f0d82 0x108c34583f30b6e) (w 0x197c18383dd0bee 0x10846df87fb0962 0x14b40648da0820f 0x6a41c3856f024a)) (q (w 0xbd417b8209105e 0x36fc28384b10d06 0xc4c63b46958ff6 0x41e21081070d2a) (w 0xccc6418ac90649 0xbd41b28391032e 0x1a2c34185f70846 0x1a5617585b08d07))) (q (q (w 0x1a5e1d282b309b1 0x25541b6855f012a 0x1194346868b06c2 0x341c19943618b7e) (w 0x197c1f984ab06c2 0x5e42fb84230d16 0x289c3418695027a 0x4209ec7fb0b6e)) (q (w 0x16dc083813d0a8a 0x2b72083c7fb0842 0x108408387fb07ea 0x41e3fd8421056e) (w 0x16c209ec04303ed 0xc921b0c5b90406 0x2f5c1d1844b18f2 0x2e540f18011043e)))) (q (q (q (w 0x3f407d81150b66 0x30ac183804301a6 0x1a2c6df83f31452 0x1fec1b084ab020e) (w 0x336c26c444b89f2 0x16fc4c6868d08ca 0x16e434583f3012a 0xccc2d685458ff6)) (q (w 0xa34105838f070a 0x158a2fbc3650d16 0x31d44c686ab0ee6 0x371c08980e90e0e) (w 0x1a2c63481a5060e 0x3f40bc84db05be 0x3a605e80bf1b7e 0x80c10484ab014e))) (q (q (w 0xd9420081070b5a 0xe44199819701fa 0x1a2c20185f70022 0x37342df41a58896) (w 0x12ac1f985450566 0xe1c19981a50b72 0xd942fb80110722 0x112c20187fb0d16)) (q (w 0x1a342328696834b 0x26340bc85bf012a 0x80c25582f505fa 0xe460d280fd05f6) (w 0x41c1c8814301d1 0x80c2558397014e 0x10040d280fd05f6 0x56426c40e98896)))))))) (q (q (q (q (q (q (q (w 0x45422f8dcf0723 0x44c20a898d0d56 0xc1c6e384ab0086 0x3d417e85b50b72) (w 0xbcc14680d30b0e 0x3a44eb801105f6 0xf7408387fb0d16 0x3a60d2844b0806)) (q (w 0x2dfc22f89950721 0x10c0898415022a 0x16e41838dc70956 0x161c07a82fd0b6a) (w 0xbec179828d01a6 0x1fec34589d70022 0x112c20183dd020e 0x1052074c0e9034a))) (q (q (w 0x44e021821f1942 0x44c183810918ed 0xbd417e87fb0bd2 0x41c07e82fb03c6) (w 0x80c25585a907ba 0x69407480fd05f6 0x1adc19940e98896 0x3a634581a501d2)) (q (w 0x1fec35786c11b7d 0x69604284d88227 0xa362a584650a52 0x13641c8c34f0d25) (w 0x14a42a58605051a 0x1f1402186e8851b 0x293414f863b043e 0xdd41d580950d52)))) (q (q (q (w 0x152c14680750566 0x181432f84ab07e6 0x1a2c0898333020e 0x105a074c0e90846) (w 0xb410b8415075e 0x1c8c366876103ea 0xde01b86e7127e 0xb3c01b89310841)) (q (w 0x108c1d5883d05a2 0x152c640818b18aa 0x18143fd864709b2 0x36fc18185991392) (w 0xd244de8d21131a 0x105a01bc68b01d2 0x40c28e84210762 0x42c06e84230ac6))) (q (q (w 0x4cc069868d0346 0x20f41d283ab0d9a 0x19e416682d1059e 0x1e4618829f052a) (w 0x36fc181803700f6 0x26f4690898d0d52 0x1c2c34580e90692 0xb438a86e70ede)) (q (w 0x191c4e4893f0ec2 0xc0c63086050ff6 0x3a4690868b0692 0x1cc03a84d8805b) (w 0x3484302898d005a 0xafc1d5402d81d2 0x348404a802c806f 0x1a2c07483490606))))) (q (q (q (q (w 0xb40898332805b 0x19fc63b402d8d16 0x1a2c0168dc700f3 0x1a2c30c8324805b) (w 0xb430b40e98842 0x37dc4e484cc8207 0x41e0168a9b0206 0x29746518bf71321)) (q (w 0x2407441138bf2 0x1aac12f83aa81d3 0x29f439c8377033e 0x191c41d893f0c1e) (w 0x37dc4e486050ff6 0x371c54d830d040a 0x40c016868b00f2 0xa3625c832484bf))) (q (q (w 0x43c0d0816113bd 0x1aac303837704be 0x191c10286a70c66 0x40c6fb89c90ff6) (w 0x1a340168b4b1536 0x1aac1bb84d8857f 0x181429b8511013e 0x2546308cba875f)) (q (w 0x8145018c551862 0x40c54d86051a42 0xb41a483030cf2 0x105634580791b8e) (w 0xa3619980090519 0x1a4c022830d021d 0x1bdc250834f0dc6 0x152c30389ff0c1e)))) (q (q (q (w 0x1694199829f040a 0x241458df71372 0x12fc26084c3064a 0x1fec323842307ca) (w 0x371c0818a9b1392 0x43e016868b00f2 0x1bf4225c37719b5 0xc1c18682bf1696)) (q (w 0x37dc26d8dbf18d2 0xebc3468a7d082a 0xb454d810f040a 0x1a2c03c8dc70206) (w 0xc1c6348dbe857f 0x1364039811304be 0xafc3498275069e 0x1814102841514fa))) (q (q (w 0x2a6c081810f1392 0xa7c2d0410f805a 0x43c14641138b4a 0x102c074410f8d16) (w 0x10fc1e283b681d3 0x249c058873f0da2 0x26442a58a611576 0x2dbc14584790226)) (q (w 0x108c1f28bcd0cf6 0x40c54d89c90c0a 0x1a2c199810f005a 0x18140d2428b81d2) (w 0x29f40168a9b040a 0x40c34580e90666 0xc3404a825e834b 0xddc30381031946)))))) (q (q (q (q (q (w 0xccc03c8dc7034a 0x134212fc0e90d16 0xe9c1e8828d8d1a 0x97c1838c690fd2) (w 0xddc6408ca31b7e 0x1e46e38103034a 0x3a43458333021e 0x3b409340798516)) (q (w 0x2b3421a83b90192 0x12c0a784b10a0e 0xc0c1a48c7701d3 0x10843fd868b05fa) (w 0xc6463b410f80f2 0x34840748dbe834b 0x31dc03c84210ff6 0x320401b41a5834a))) (q (q (w 0x24fc26c8739006f 0x191c3d0809518c2 0x29f44e486050ff6 0x684237425f8206) (w 0xc1c02d8053069e 0x97c1bb81a509b2 0x1fec3238df70376 0x29f40168a9b0c0a)) (q (w 0xc1a0d2c2110206 0x36fc0d2830d021e 0x320464f83aa821f 0x2140dd810706ee) (w 0x17a4345810f07e6 0x12c4081802d1536 0x1e421087fb1b7e 0x6146588106821f)))) (q (q (q (w 0x43c0ca81bb064a 0x40c0168a9b0d16 0x32bc19241078d0a 0x41c1998009069e) (w 0x1b04335410f8d16 0x41c19985e90962 0x1e421085c10d16 0x19c203ccdbf0ff6)) (q (w 0x1dc26c41958562 0x696302807300ea 0x17c401784890c85 0xec409581b91772) (w 0x1b9c385877f0d7a 0x1344269867b04ea 0x14c425c8c791302 0x12ac1f98df7034a))) (q (q (w 0x24192810f00f2 0x191c34581070666 0x2a6c4e486050ff6 0x1a2c1f18103005a) (w 0x10443248590805b 0xbe1e883e514ca 0x228a03ccad91151 0x18b459e41038a62)) (q (w 0x245c4ae8910820f 0x361c653866e821f 0x6962de899e8257 0x97e2aa85590ded) (w 0x6143798c5917d1 0xafe2de89ea8517 0x2422183c0cb0179 0x290c48543259546))))) (q (q (q (q (w 0xd2607d84f48667 0x33c21d7c0c90179 0xe1400840d981b2 0x16b21e2c339070e) (w 0x104619c841f055a 0x21ca095c12b0bc1 0x14c44c0441592b2 0x36946cf82f48843)) (q (w 0x1b541d886bc8847 0x119636d86eb0e22 0x265c2ec8627048d 0x1bac39a86d50762) (w 0x2eda237c5790dde 0x122c28c44ab8afa 0x13a2260c3ed090a 0x7c3a680d71822))) (q (q (w 0x130e1388cf50dce 0x42266c4cf0b2d 0x1af426b44d9985e 0x14465f1883e89eb) (w 0x484092850700a1 0xd3c30286ee8243 0x1bba2a2c6930d1e 0x14d62a285370a6a)) (q (w 0x79c4d1848d07d9 0xd045a541e79772 0x15563c688288a8b 0x211c2aa85b70a21) (w 0x2072288c09b013a 0xb22288c5110d02 0x178433681350546 0x87a151c60b026b)))) (q (q (q (w 0x19fc40e45879386 0x25c28885868b6b 0x26c2da88430616 0x26c04e8be28a23) (w 0x16fe016868e8b0f 0x37aa2fbc681108d 0xbcc17d831301a6 0x7b441083ab06ca)) (q (w 0x25c04c821f03c6 0x15c28889d90136 0x1d402a807700a6 0x210c185881d00e6) (w 0xf74645421f8a02 0x20fc2c385f68a23 0x17de10f881901d2 0x211c2fccc3f1095))) (q (q (w 0x27642c38bd90c52 0x17dc2e085bd107e 0x1cc02b805300aa 0x87c40c807700ea) (w 0xbf440e85558aaa 0x161c18688148b0f 0x161c18188208b0f 0xd943d045879066)) (q (w 0x87c40c801119d2 0x34c08a45f78b0e 0x26430989990c2f 0x161c10f8819012e) (w 0x161c2a24613902a 0x20fc25881ae8a8b 0x211c68a8223044e 0xb7434081cd12ee))))))) (q (q (q (q (q (q (w 0x15dc08b80bf0a8a 0x14c02a899913b2 0x1d403980570132 0xc442c3809700ee) (w 0x14e40a821f1032 0x161c04b80990c2e 0x105a02ac613102a 0x15e04b809d07a2)) (q (w 0x14c07e8a3b0bed 0x15402b882909f6 0x155441940539066 0x87c40c831100a6) (w 0x21c0384053903a 0x15e2c387a080ab 0x208402b83730bf1 0x2f8c423405780a6))) (q (q (w 0x27441f883300ae 0x1ad442540578136 0x2641d5836506e6 0x14c41085870136) (w 0x210a029c83300ae 0x122029c0530b6a 0x15e0298021176a 0x107a039c53915f5)) (q (w 0x1d6046808f078a 0x50c09c844700e1 0xe6203bc25d04aa 0x1ac2043cd370556) (w 0x25e2db8673054e 0xd204cc5771bed 0x2d843f7403589b6 0x1ff401980391262)))) (q (q (q (w 0x1fe401a87f30132 0xd617884f88067 0xc9c19781551701 0x26608d8c548073) (w 0x174a04dc75307dd 0x19ec555832f04d2 0x1fc05980af0e6a 0x30c462a848f15fa)) (q (w 0x24cc3fb83791622 0x2760298033059a 0x2302057c5bd0a9d 0x197415740b39b16) (w 0x19c467e82c8822f 0x31346e28c4e8237 0x5560198a748273 0x6be43c840d10f9))) (q (q (w 0x1b9a10fc05313fd 0x14c49f422380a6 0xaae02986ea844f 0x1bba030c05300c1) (w 0x14c36d42af80a6 0xcc029807e891f 0xcc02986ec80ff 0xcc02986dc8a8b)) (q (w 0x14c01986f28a9f 0xcc02986f68aab 0xcc02989268b0f 0x174e01986cc8b6b) (w 0x1b422fbc0330da9 0xcc36b45f98066 0x185e01986d88c27 0x18ce019805315f9))))) (q (q (q (q (w 0x197602980331619 0x2ca232fc0330da5 0xcc5a946838066 0x1a560298bf68d0b) (w 0x213234bc0531251 0xcc600469b80a6 0xcc372469d80a6 0xcc029801e8d5b)) (q (w 0x1ac60198b48803f 0x1312359c033141d 0x14c57c44c58066 0x14c1a846b98066) (w 0x14c01986be86a3 0x55e02981568d77 0x1afe019805318b1 0x2c12366c033183d))) (q (q (w 0x27b2368c03300a6 0x1282369c0530066 0x321a250c0530066 0x1bf236ac03300a6) (w 0x2f1a36bc0530066 0x14c19646d98066 0x71e01981c6865b 0x1b6e01980531399)) (q (w 0x287236ec0530ef9 0x14c6fa46e58066 0x14c019800e8dcf 0x194e0298652801f) (w 0x7a2374c0330fe9 0x37820f4c0530066 0x14c17346eb8066 0x14c67a42e78066)))) (q (q (q (w 0xcc0298c148ddb 0xcc02981c48ddf 0x14c019811c838b 0x14c01984ca823b) (w 0xcc02982a48997 0x4e0298012854b 0xf2602980330791 0x10ba09bc053026d)) (q (w 0xf6a217c03300a6 0x14c11943db80a6 0xcc02984e28467 0xcc029862289c7) (w 0x14c019860e8c47 0x14c01986608c1f 0xcc02981068cc3 0xcc029828a820f))) (q (q (w 0xcc0298c5c8517 0x57e029815e8de7 0x97e019805304bd 0x1196019805308c9) (w 0x11be029803308dd 0xce01980530985 0x88a029c0530a69 0x9cc37644c38aaa)) (q (w 0x14d61e889670b22 0x13a237ac5f70b0d 0x21411146f78a8e 0x2cc33d46fd8f9e) (w 0x226044890e8e1f 0xcfa391caaf1215 0xd540a24731870e 0x1cc639880108e87)))))) (q (q (q (q (q (w 0x174a044c5010111 0x2d4444d40df81be 0x279c63980108e8b 0x1d262aa8bdc8e8f) (w 0x2f2020c38f0081 0x1cfc2da42ef85de 0x1d2e18c8d10871f 0x1a823acc09108e5)) (q (w 0x198411146158c2a 0x6a407581228eb7 0x1bde33c86f68247 0x1da62c3872703e5) (w 0x16d233fc67f1119 0x25c67b477d8c5e 0x170407447838b6e 0x1e163dc86fc81d3))) (q (q (w 0x1e1402f801d0549 0x1ee4353809f0aaa 0x2ea23c2c08511ea 0x2d7c34788c908be) (w 0xeac03081a30a72 0x1c643a888eb149a 0x1dcc1598a7d06ea 0x1e142b186d70ef2)) (q (w 0x21447a88d90f72 0x117e33f88f10616 0xb442698115018d 0xba41728683042e) (w 0x1c6618583ab03ca 0xfb42d28b5f11d5 0x6fc0dc8ce71192 0x2b437880c7000e)))) (q (q (q (w 0x236433f88f10cee 0x1d3c15784d3184e 0x1ee42478703044e 0x70c2e7824a87db) (w 0x216c6e78219042e 0x19d433c868318d2 0x1a3c38c88a307da 0x1cb41d586a900f6)) (q (w 0x312c24787030446 0x62c64083a7068e 0x1ee404288d90d56 0x23c41858377149a) (w 0x86426641c38cfe 0x31a442d8dcf0222 0x62c34688d91146 0x32041d383ab0d56))) (q (q (w 0xddc2a5807d0386 0x19fc478830b11ea 0x84c33b8592842f 0x62c10b82e905ca) (w 0x1aac1d583a70d1a 0xddc2a58c810386 0x19fc478830b00fa 0x84e22f81c391ea)) (q (w 0x85e11e827f047d 0x8f61fc84a70865 0x1cea11fc7070b0d 0x3b417b424b855e) (w 0xff41df40ed862e 0xefe18188aa84ff 0x7221f6c6170b89 0x1843b241c98552))))) (q (q (q (q (w 0x151438b42a9893e 0x56c2a583fd8346 0x7ec16044338756 0xf4c2978a3488bf) (w 0xf2c2bd8590894f 0x14be15d8ad2899b 0x2ae05581530265 0x1adc02084030069)) (q (w 0x4ce21e86bc806b 0x1716013802309ad 0x173e06386130e05 0x4a60d480f10251) (w 0x184e2f08ca70ce1 0x62054c0a905c9 0x2fb42aa40199a6a 0x1c1e11182e5830a))) (q (q (w 0x1c666308a0712c9 0x27c35486610749 0x28d42aa86d50d1a 0x1dce186854b0a52) (w 0x16dc5138a6b0691 0xc3c59c434987f6 0x15541a68222861f 0x1de632484830d22)) (q (w 0x68c3bc829f061d 0x31c1e14785857a 0x2ec33c82d10d66 0x1c543808785033e) (w 0x1ee413082270556 0xeac0ad89490a62 0x28e4540848308ba 0xc2c15e83a50d1a)))) (q (q (q (w 0xf0e35b83088177 0x2dc4111478b8c5e 0xa841b2878b0aaa 0x8401282208f1b) (w 0x86e300821a8043 0x843c683770785 0xd94185821b057a 0x18061a78d988787)) (q (w 0x1e3614e830f093d 0x1ab63b086ad0902 0x15ba3c6c78d0aa9 0x2eac46488d909f6) (w 0x14c43c6847f0936 0x6740bf81a30d5a 0x1a3438a8761075a 0x28e411182270932))) (q (q (w 0x14b41e182b91626 0x86c010868b03e2 0x67618582bd0c02 0xc242988b59116d) (w 0x120c24f87851902 0x28e454087150ec2 0x1a341a382270206 0xe944a483ab0176)) (q (w 0x8410d8601033a 0xba2010c30b057a 0x77a05dc30b03da 0x89c35486610e2a) (w 0xd22081c6d50446 0x5fc1d6419d89f6 0x14e4113417f874a 0x220a15cc5310f72))))))))) (q (q (q (q (q (q (q (q (w 0x1da2184c8750012 0xd262bb89a30226 0x130a1c1c07f0705 0x31a1e1c989166a) (w 0x28fa23fc4d51b1a 0x244754499831a 0x63c112449b9216 0x14ec61b8a54844b)) (q (w 0x152c29485548987 0x88c5ac88f50bda 0x5ec03987b90f6e 0x236461988b70986) (w 0x8437644c38bf6 0x13446c6857d0043 0x1a441e889ef04e2 0x23c426487b90106))) (q (q (w 0x19ea041c5fb0cfe 0x16361e5858d0d66 0x1a42146c58f0519 0x1dcc47a46018b1e) (w 0x16dc258866b0d82 0x128c4758ae51192 0x2b437685d308fe 0x162c26a867b0372)) (q (w 0x17a425b86010be2 0x89c3b082230eaa 0x9cc3dc848f0e06 0x19fc47888ef0d22) (w 0x269c244843e8947 0x1b041094489876e 0x23ac24483e70ada 0x232427d84b116be)))) (q (q (q (w 0x11fc2e988d915ca 0x14b453f80ad0946 0x134414684d50cf6 0x17c447786ed0d06) (w 0x88c3aa858f0b16 0x123c38182270ec2 0x16421f3c7b904e6 0x19dc0dc82d10dde)) (q (w 0x122613885fb0f72 0x86c2c5c56503e9 0xdc4113872b05c6 0x191426587810f12) (w 0x8210dc5fb186a 0x19dc16785930f96 0xd341a785fb0436 0x86e4d783031366))) (q (q (w 0x2e2c2ec81b7048d 0x1184111872d0eaa 0x31343ff85790c4e 0xb8a123c5fb13e2) (w 0x161a230c565059e 0xb8c62a82a518ce 0x12242c942a58606 0xb8423082a50cee)) (q (w 0xd34123821b0bda 0xb7c2fd89b3069e 0x23c43dc81570606 0x58c24441578cfe) (w 0x19dc4d786910b26 0x120c0ab421b8bf6 0x91e2fd8a391502 0xdc432887790cad))))) (q (q (q (q (w 0x91c0fa82e3073a 0x89c392802112ca 0x26bc0b1821b186a 0x17ec348834d0606) (w 0x863dc867f11e2 0x29520fac9af0a72 0x11841b2839d0f16 0x55c241865703ea)) (q (w 0x19fc47883030bf6 0xd9435b88f482af 0x15941678461185a 0x86e33f88f10606) (w 0x2a1c4d7845d0041 0x862fd81570436 0x195a0abc3710b69 0xd3c1ce822708b6))) (q (q (w 0xb8c1b881071366 0x10244b28a4903a2 0x840fa81ef059e 0x23c418187b90bf6) (w 0x2a2c47a40218cfe 0x15dc0dd860e83a3 0x7d6186885a83df 0x21d210dc3031145)) (q (w 0x91e33f88f10616 0x14e43e7822706b9 0x23241e88a351b1a 0x5ec26188ef01d2) (w 0xbf43dc8c6911b2 0x223447482470422 0x20c59f4247820a 0x91c10d40838bf6)))) (q (q (q (w 0x23c40fa867f11e2 0x155432941f58cfe 0x1814113421b97aa 0xa342668032848f) (w 0xce3dc84a3039e 0x152146c02d13dd 0x1dc008844315e6 0x178202ac25b04aa)) (q (w 0x1a0444640779bfe 0xb8634088f2854b 0xf0a1aec02d1865 0x23643dc817b010a) (w 0x12c4360878282f7 0x155464a84a0873b 0x228a250c3e50913 0xae435844a38042))) (q (q (w 0x1a441d2869318c2 0x1ec01b42b9874e 0x89c3b787390ac6 0x1ee41098c4b0446) (w 0xd344c689bd0d46 0x7441b980850572 0x19fc478830311de 0x40c14f8c88806f)) (q (w 0x136c5548b3502f6 0x263415c834d006e 0x1ee404286a9137a 0xdcc33f88f10606) (w 0x223417088ef03a2 0xa9615288f2806f 0xae601b8c691145 0x259c4f781b507cd)))))) (q (q (q (q (q (w 0x1aac02b8dce85c3 0x15e36a85550426 0x1a8c3e786fd0376 0x268c08982e103a2) (w 0x23bc0fa80850f72 0xae442d82a51896 0x15a109c57711b2 0x1f3c37e81bb14fa)) (q (w 0x1ee420581d10d46 0x312c47781f5010a 0x236415c885b054a 0x34ec67440578aee) (w 0x3ec2ef844d002a 0x73c43a84f901fa 0x27bc2f483e70366 0x15c464828d12ce))) (q (q (w 0x22342bb821307ba 0x312c01b88a3010a 0x21d200ac8d9054a 0x27bc1f38439039e) (w 0xa94625808512ce 0x54475819d1192 0xdc45188ef11b2 0x197c5b6887480af)) (q (w 0x19d426a80c10872 0x67446483d100ae 0xae442d801511d6 0xa943dc88d91896) (w 0x5647780371146 0x27c14980330205 0x70c3e7852902f6 0x1ee42cc839d11ea)))) (q (q (q (w 0x12dc03984db010a 0xa9447781f5002a 0x183a019c8751192 0x2a2c47740578a96) (w 0x21d418780328367 0xa7c33081030872 0x5ec35586a911d6 0x14a42a586d500ae)) (q (w 0x6cc47a87cf0dfa 0x5426d84b700e6 0x228c47887b9010a 0xa940fa867f006e) (w 0x62424c401591de 0x5426184a28067 0x161c16a85f6806f 0xa9202bc4ab0cf6))) (q (q (w 0x281c1544037806e 0x52081c59313de 0x232434088f30106 0x23d201bc0371262) (w 0x103445188b716b2 0x544798021136e 0x56340803711d6 0x2232010cc810755)) (q (w 0x1dd200ac8e9002a 0x272c56840378a8a 0x1bbc380847e8107 0x19d4614417b8556) (w 0x10407a84f68367 0x15ec1f841c38212 0x89c1328b8683a3 0xdb435883a30e1a))))) (q (q (q (q (w 0x2ebc14f82e883eb 0x2a2109c7050aaa 0x50c4eb40a9815a 0xbec1cb811f05de) (w 0x13e42008d01162e 0x281208fc0f5163a 0x50e0f981bd000e 0x3082132cb430995)) (q (w 0x267448e428d8c4e 0xa9633488c08527 0x23e047808d0e61 0x96c617822b0bcd) (w 0xae635982aa8457 0xeac4c6818507f9 0x1b3409b42e182b6 0xe5e004801485df))) (q (q (w 0x134426980c50ddd 0x5c423a85508747 0x141c2ba856d086a 0x12c2e080090962) (w 0xf9e186886882e3 0x177a1fec54f0f11 0x164202ac5e100aa 0x1404365440d8782)) (q (w 0x12540b584f888ff 0x206c12d8011089a 0x5dc03b4499929e 0x214c0a588ac80ef) (w 0x15f4173414b8a02 0x44c32142e78af6 0x242434388ae8947 0x8ac4f380108987)))) (q (q (q (w 0x23fc0f8868e8457 0x2a2c2f489530012 0x13de63e86b6899b 0x24190c1f10641) (w 0x16aa2a8c9531516 0x2d6410640198032 0x642dc8bdf0b66 0x154440d8c2f0bbe)) (q (w 0x32455a4563899a 0x15d620286b68acb 0xade2b18551056e 0x8ac5ac81830b65) (w 0x30bc15b894f19de 0x133400485511036 0x1a4c1a080768307 0x2ec45740778886))) (q (q (w 0x2ffc03b89091102 0x3ec6cb80b70726 0x7c42a68497089a 0x34c28181b10022) (w 0x246eb84ef153a 0x14042e386b706ca 0x1dc40d832080ef 0x254c54580090cc6)) (q (w 0x1de3578183099a 0x177c69584910eb1 0x1dc2a88405099a 0x9dc3ac40778d6e) (w 0x124c2e385e30cde 0x60c26683f7092a 0x13342ef40b78a02 0x1bc23384728457))))))) (q (q (q (q (q (q (w 0x1334004822b15ee 0x375c2e3406f80ee 0x2dc008819900de 0x14040c186b700ee) (w 0x1bc2668d3a80df 0x1dc520855080ef 0x2a2c447406f80de 0x6c4065817680ef)) (q (w 0xcc4221849900e2 0x206c2f085df00aa 0x254c2a686b7129e 0x1dc03782310012) (w 0x1be54584cd0aa2 0x15d4037892504fd 0x308a037c4cd0aa2 0x2d203bc3e90946))) (q (q (w 0x2d628c851d030e 0x25b43858755087a 0xd341e583d30446 0x28d433d8347069e) (w 0x236c47b85770d26 0x9c51a87b4816f 0x32c05b88fe8197 0xeec00481f1002a)) (q (w 0x254c0c1806f0d46 0x7e2004c5cb1516 0x14042e4406f83b2 0x5de2808906816f) (w 0x225a0c1c50110c9 0x140447141b18a02 0x7e628088d283e3 0x1b22115c5011235)))) (q (q (q (w 0x140448a42778a02 0xc8628088ac856f 0x1f321fbc501121d 0x140443f44438a02) (w 0x124e28086c688e7 0xc6a18ec5010639 0x1404684431b8a02 0x109628084248947)) (q (w 0x2a5a266c5011add 0x140433245038a02 0x15362808df28a3b 0xfa0ebc50103ad) (w 0x1404182403f8a02 0xb1628082c4860b 0x1c3a059c5010165 0x14046f145518a02))) (q (q (w 0x14062808b768ac7 0xa3a1dac3b5122d 0x1b040b8428f837a 0x85c1658aac82e3) (w 0xbe210bc203057e 0x14ac00a42bf83f6 0x85c65283cc8597 0x5217cc5bd12f6)) (q (w 0x148c00a43cd8a4e 0x12c2de82168a47 0x149e07a897a842f 0x4a4101804b05f1) (w 0xfda17cc04b0a0e 0x2401f452b99b2 0xefe1df82b6807f 0x3792293c3170a4d))))) (q (q (q (q (w 0xc440a745c78b82 0x3662de80d8829f 0x1bb211ec5b70479 0x9c3774025804a) (w 0xf2601383c88b93 0x79a074c31301d1 0x16411941e7800e 0x8ce298840680b3)) (q (w 0xb9a203c02308c9 0x112400a42e78cee 0x114622880148893 0x52227c44f0029) (w 0x150400a44658a7e 0x15062a180148a7f 0x52222c4450029 0x50400a4147828e))) (q (q (w 0x4ee09d80148283 0x52290c5210029 0x52400a413f827e 0x150e6c180148293) (w 0x114a00ac5250029 0x143c00b44538a1e 0x33618980cc802f 0xc8a02ac81b00a9)) (q (w 0x19dc37b43238972 0x2d633c80b48a1f 0x16209cc5cb0271 0x19d4173405980b6) (w 0x1da400186e685cf 0x15ba001c5a50226 0x422292c1ab0a82 0x42156c81f055a)))) (q (q (q (w 0x166c36b45e38f36 0x16b2240c481187a 0xbfc239459b8412 0x26ba17fc9230642) (w 0x18061cb85f18a62 0x37a313c0a90bed 0x155412f84e71586 0x37e25f871b0e3e)) (q (w 0x135425585330b91 0x2fc03684211afe 0xbac27b83bb05ba 0x16cc053826304f6) (w 0x11346b98bc50f32 0x1adc0088b59092a 0xe5c3518c3f1a0e 0x29e2f485e10bbe))) (q (q (w 0x24357868108fd 0x29e5238733014e 0x29c69f86c11889 0x29e52386810d5e) (w 0x1aba020c0410d6d 0xb4131c953095a 0x324c00f427b8012 0x363425582d5004a)) (q (w 0x2354180867b12ce 0x12e463488670f36 0x17f45ac85031186 0x242402085770bfe) (w 0x29c13d8397122e 0x2d642108a948083 0x291c3408041072e 0x1a0447f404184f6)))))) (q (q (q (q (q (w 0xbae186885c84f7 0xcaa13dc02d04f5 0x33fc07d44958682 0x80c69b80fd13d2) (w 0x12b667889990b72 0xe14105831d05e5 0xecc4c844e7975a 0x1cfc2bc8957140a)) (q (w 0x10dc29144f78b6a 0x194e36a8ca28a07 0xb2c00a846b0395 0x11ae5a080148397) (w 0xf8e0d8868107c5 0xcea331c3bd1741 0x12a42b94665828e 0x11942a080708cd3))) (q (q (w 0x19fe0eb84d08ceb 0x71a343c09f0515 0x1a040d846ad976e 0xa042dc82c88363) (w 0x24425486710cd6 0x1ac65ca80108123 0x19ac14085c10591 0x52140c4b10ce2)) (q (w 0x319417a46c78292 0x14fc29146c99b4a 0x1b3622485228d97 0x148a376c4ff14d5) (w 0x1bde33a86ef889e 0x6413e86750a45 0x1bf60a080148033 0x113c2ef470180e2)))) (q (q (q (w 0x15f413880248e07 0x1c2382c5910b2e 0x177c695870b8892 0x1c6e318877c8e1f) (w 0x1bb627f86ed1af9 0x298a06ac4ff01a9 0x11442ef437f86fe 0x1cac4a181488e57)) (q (w 0x11242f247318282 0x175c31c843a8bcb 0x2c0fc443b8bb2 0x55a2ebc3e307ee) (w 0x68436d415786de 0x1960c680648e73 0x2ffc3acc3031149 0x66415383988ed3))) (q (q (w 0x7ec3ec82f70472 0x8e6185888283f7 0x215a3b7c30b10ed 0x7640fd4773861a) (w 0x1dd6204890a83f7 0x142648085091a81 0x9446b38075002d 0x23140b488e680eb)) (q (w 0x1ce23bec8691162 0x1ce61d283a7033e 0x1e0e48c836d117d 0x1b5a3c2c0d70239) (w 0x1aa44c68c81052a 0xe941d389010d56 0x1e360dc80248f17 0x148a3c7c4fd01ed))))) (q (q (q (q (w 0x1d419c803b08aa 0xee038835904a2 0x85a03ac3870335 0xc34428419b862e) (w 0x222c2ab8744842f 0x112439883cc84a3 0x111e22385de862f 0x1c8a207c40f0ffd)) (q (w 0xecc35c4723853a 0x41418e4005800a 0x34c072836105ea 0x39655d8c9907ba) (w 0x2f8201bc0370acd 0x1a0444a42f586d2 0x159e3408c408767 0x106235cc49f1625))) (q (q (w 0x5f451f47458a66 0x2e9432f417d8ab2 0x27bc5f285598cee 0x155409b8735167e) (w 0x363426a807f0b6a 0x26342f684b70a96 0x197c33d479187a2 0x169c6c686ea8f33)) (q (w 0x17b437985b50972 0xff4320479b931a 0xb3c3e5853487fb 0x2af41fe45358cee) (w 0x18446c4479f98c6 0x1bbc22481410022 0x61429f86cb002a 0x2f6c353461182f2)))) (q (q (q (w 0x1b1c0a083c68f43 0x1124228835900e2 0x13743dbc53f0d96 0x110410880b689bb) (w 0x1ee6171867b045e 0x4dc054865f13dd 0x260c25b8c3b168e 0xe9432d87048f77)) (q (w 0x363436d8227026e 0x1ed437984b90b4e 0x221232dc3d10aaa 0x155432d87bb0d02) (w 0x1f1634085628f87 0x320c26e47c38f86 0x18bc38d87c3118e 0x22723e1c6110c62))) (q (q (w 0x196c4c187bb0f22 0x1ea43c847bb8aaa 0x1eec18188a1113a 0x30ec0f484408f77) (w 0x5a41818aa11456 0x22cc463889f059a 0x1c6c2c387270f76 0x2620b4c6310c5e)) (q (w 0x152c45040999552 0x7a4181809883d3 0x172c3e1816903d3 0x110632d88c682d3) (w 0x320c32dc6811115 0x2a040ea47bb89ba 0x15f4503849d0f87 0x28dc4f78b3f0a7a)))))))) (q (q (q (q (q (q (w 0x16423e3c7410e3a 0xf4c12484d50ab2 0x22cc25586eb00be 0x320c61d81370f8e) (w 0x1cbc2aa8983096e 0x66404344418882 0x22242acccf11332 0xfc23e3c8cd10e2)) (q (w 0x197c061853d1906 0x27bc60983e10af6 0x104c324849d15d6 0x1143e383d1082e) (w 0x1eec220830b061a 0x161c3a086e30ea2 0x18a42e5868b0e36 0x30e0b486310c5e))) (q (q (w 0xecc061854b0cb5 0x281c59f40c38ace 0x169c6c68227026e 0xf4437984b912d2) (w 0xfc6340888882d3 0x155438d84db02d2 0x11063e2862f0c62 0x192624f86db0cad)) (q (w 0x192232dc4b9165d 0x58c20c468b826e 0x215c32d87390d16 0x233426e84b9023e) (w 0x155426d81690f62 0xea220cc54f0eca 0x4dc0d186db0e0a 0x169c5a38d8d0046)))) (q (q (q (w 0x1dca011c4b907a2 0x137401188cd023e 0x155420c830b061a 0x134a1d4c5450e2e) (w 0x1bac1d3853302b2 0x1bcc25c865b07b6 0x5a43d888b302b3 0x1dca0b4c55509b6)) (q (w 0xc34379802318d2 0x11041d481690616 0x155438d84db0c52 0x18c431785450e2e) (w 0x114060865e8047 0xaf420b89ef1826 0x841e8864d0c96 0x2743d640458dbe))) (q (q (w 0x136c00087a91326 0x29ec0e889ee8003 0x11204ec64d0c96 0x11604e874f0e9a) (w 0x18bc31480010756 0x227a000cc8109b6 0x1f1400088b31622 0x630888030316)) (q (w 0x11631786290089 0x13b434085051a49 0x11204ec8cd172a 0x85a022c3ab0f3a) (w 0x15bc04e80450d02 0x32040008c690322 0x1bbc22484b50022 0x61429f86cb002a))))) (q (q (q (q (w 0x136c314802302f2 0x61d985670186 0x44011c1470029 0x17fc1548654808b) (w 0x1aa204ec6e90db6 0x1e1451f40018002 0x1ba2061c65b038a 0x4dc3284169826e)) (q (w 0x36342ad85550db6 0x12e44b4865b0d4e 0x71656083d10f6e 0x13720e8c4310021) (w 0x2ccc4f743a98f26 0x363405581370a3e 0x12e44b4865b168e 0x172c1e88ac10f6e))) (q (q (w 0xddc2aa836d06ca 0xfc439f870d06ea 0xddc317871b0d4a 0x1b42b383b30002) (w 0x22221f8c00106da 0xddc1ba8681038a 0x159c1f8806d06ca 0x6000836d0766)) (q (w 0xd420e2c77f0c89 0x4dc20443f182b6 0x600085ba882f 0x6c2017c577005d) (w 0x17b417040018002 0x11063af868a8833 0xad461e82250e91 0x12dc328864f0b9a)))) (q (q (q (w 0x222c44a840b16ce 0x155c34342b59136 0xad2196c223065a 0xad63408001050a) (w 0x8d424f87510ec5 0x28e0518472846b 0x282c4ca83d30e91 0x1aa42f683770c9e)) (q (w 0x102c44a88930852 0x415a86811262 0x8d2142c681050a 0x242c32785a108d2) (w 0x34f41e989310666 0x244c48c85eb0af2 0x102c15a84db050a 0x18ec37a42358002))) (q (q (w 0xb542c88a670796 0x19ec2b0855f05a6 0x2152142c5790d56 0xad62788a670336) (w 0xf4c61e87c30b2d 0x1c7461d86eb00be 0xcce1e586f485a7 0x75225aca67117d)) (q (w 0x13b632b8a810576 0x30a142c4b70509 0x614641855706e6 0x61438d873f1116) (w 0xc7c2e5840b09ba 0x30e318862f0c52 0x162a780050135 0x8d400086810185)))))) (q (q (q (q (q (w 0x6fc0f9409b8766 0x8d41d4888a8187 0x10fa04dc6810136 0xf4c20443a988b2) (w 0x16d42aa8227026e 0x16442be84ec887f 0xb4c61d81368a0b 0x1a04443836d0956)) (q (w 0x18bc2aa871b1306 0xecc25b854b0c62 0x1204282859685a7 0x1d7c09b864907a6) (w 0x66c57a44818aaa 0xb4c34082170ac6 0x69420a42d38002 0x22d41b681e91902))) (q (q (w 0x7a40ac871a83d3 0xdb4318862f0f6a 0x6944504159916a 0x564185830310e6) (w 0x26c00082d311c2 0xedc1d4840882b3 0xb5434b85f90796 0x15dc2da867b0e7e)) (q (w 0x22fc48284ab0c7e 0x18a43b841e9896e 0x155c2af81e905a7 0x260c2e5854b0b02) (w 0x26c11a815919ae 0xe7c5b282b482b3 0x2c4c32a886f0092 0x1d7c0b4805d093e)))) (q (q (q (w 0x157c1ba85550dbe 0x1a9c35488bf0f5a 0x1262058a670a96 0x1240b4ca671169) (w 0x30c02e86b88093 0x168c33d848100bb 0x15dc38e87290ebe 0xdcc2da807f0aaa)) (q (w 0x17b44c284b71176 0x299c2a586a70d52 0x12d40b4840b1306 0x26c00081590092) (w 0x9c454440498362 0xeaa04dc67706a2 0x16ea019c03302fa 0x17c22040498092))) (q (q (w 0xeb20acc555087e 0x1ba20b4c3451872 0xe9a04ec09d0bfa 0x1220bec3ab05b6) (w 0x18220f4c0011262 0x17433d42b58cb6 0x268425c805d82b2 0x1aa41b98db90aee)) (q (w 0x1d7c2c3872705a6 0x17b466981850aaa 0x1744d042db9356 0x1a0425c88910aee) (w 0x161c393840b05a6 0x334c0c285550ebe 0xb6c16f89ab0bda 0x41d9840b03d2))))) (q (q (q (q (w 0x135a02ec23509ba 0x14cc1e5851b02a6 0x41c01b81590bf2 0x16ea0a9c62b0972) (w 0x1a045b4405d80ba 0x24c412241e99262 0x12427d81e914ce 0x2d3a0f4c05d0002)) (q (w 0x2314458879709f6 0x4024805d03d2 0x3ec34c8570848b 0x2c7427984510322) (w 0x1b2c00a89cf0dde 0x944b242d38a7e 0xe9c32582bd068a 0x67c32d87190756))) (q (q (w 0xab41cc42db86d6 0x5e416d88690212 0x19ec44d82d502a6 0x23143ea84db0956) (w 0xb4c25c862d0aee 0x1741d984fb0816 0x12412289311216 0x1e9c0f48001046a)) (q (w 0x13ec0f489311216 0x1f14000c0010092 0x54e634821680bb 0x4024805d0d02) (w 0x17b400240018362 0x2eac294854b0d56 0x1625c855714a2 0x2a02024cc3d0551)))) (q (q (q (w 0x17611180490232 0xc4085859f1915 0xeb413981a30442 0x17402f83430c92) (w 0xcc2aa87130ebe 0x18b44b582bd02d2 0xe9425781948063 0xce350834106b2)) (q (w 0x14fc00a81410f56 0x1a042b1878f0d86 0x17634084fd0002 0x148c5ef88071109) (w 0x1743c7853f00da 0x1a0444d86810ac6 0x36dc4dc88a080bf 0x350c6dc83730d4a))) (w 0x10b9536 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139654957236449),(1,2089330849000458258072407478829079),(2,4685981951513737101370),(4,17114734827),(5,7248633929),(6,968378385838825631),(7,37783396483986388001677316),(8,13825851550),(9,14499703854015697059844),(10,14765211738),(11,734173611150237787),(12,71032952232064888589582426),(14,8389484621),(15,2804202359321729925138),(16,571991241295003679),(17,120958829715546),(18,2804103279580172009500),(20,91812979384361),(21,3210102794783312519188),(22,15704498285),(23,62129319895113),(24,18777597042971096405425662752280879108),(25,5192923329041194539364668957769784),(26,140203236450487),(27,4649007395823642066974),(28,85232590976020240381853719),(29,42208120895223239670095289293634560156),(30,873798943896756375),(31,1085496718316085374),(32,140202162446445),(34,990905180269953114),(35,145140366901257),(36,26297125300478481803739140),(38,11275534473),(39,13423018121),(40,13423149193),(41,1824026574669053956),(42,129758144192667),(43,242661033557225979291086602244),(44,508967237944975399),(46,76776124611457826080342143),(47,76776124638485472970604726),(48,1842014031989407748),(49,8744815139666842198179),(50,47834259251231),(51,104465886920727),(52,47834259382294),(54,1523770),(55,815247751231381667),(56,13691617436),(57,8389279821),(58,6899906530270782898326),(59,7423673909680245413871855394734147),(60,1053942374470172722),(63,222656339492894),(64,69824827506719),(65,69823399114975741431177266),(66,1024029),(67,5152313940969350606445128260706462),(68,1080992561953177711),(69,127006881947813),(71,8633918500242575319194),(72,77380144848956315938709693),(73,72846304040963891955007624),(74,68723637944349),(75,77380661380308376802107567),(76,64684394357903035728322591),(77,307043284701358272119549689860),(78,279807697548620133610335469572),(79,8523595823),(80,126457461932231),(81,756674564440596587),(82,8855473083361713324142),(83,140203236188269),(84,279253966913708051),(85,1270046982769172501),(87,127007083274398),(89,102266796179507),(90,85232664893609171287957532),(91,131957033337000),(92,10403119253),(93,4464575970687882436630),(94,873787398487720084),(97,10846928737761728200743),(99,1243008891927830546),(100,873797844385079445),(101,14362050565),(102,6752323569931961704584),(103,1144052859925217504),(104,1058472919582687418),(106,1013428127484199065),(108,9408879919618994905257),(111,725460369293713861437246685188),(114,3100131653182780890606843906712374363864416274),(115,10256777031044749778962),(116,72846082571938719637774489),(117,873787398823288983),(118,7158160952250988773529),(119,574469165407708167345565540503),(123,963869284827357246),(124,1144016568390230124),(125,968380584794800279),(127,8892344063958369771673),(128,7896107292886314451095),(129,2190742897925706221899583144034308),(131,1765473183786131486),(132,968378385771700377),(133,579425459516293093367579664447),(134,6612318096855620969749511825203209),(135,9298240005711567224874),(137,56631426072623),(139,72846525437915524630921382),(140,7315578957),(141,77380144848943669273002152),(142,449193827980232606682378444897349695553554),(143,1040449723973427353),(144,68008866511834724789567636),(145,557138306830746684840423358600),(148,68010047175525681025196168),(149,72846488553457669969150120),(153,3680006813881576788103724478474304666730725397),(154,9445818463007631278248),(155,1747458785141817348),(156,138551887749156),(157,87421711769690),(158,5963280985306567808740580452016153),(159,873787398689087578),(160,102814874558554),(161,449221575695813872622077860534568731607079),(162,103366643802266),(163,102815008776282),(164,873801142919979098),(165,12215058489),(166,4685864840329158909977),(167,8560113508450185797768),(168,9372081028507381710934),(169,8302003207706577412153),(170,19949416089176351397003268),(171,215509514051639),(172,279805581596367378791092420612),(173,34088618950685),(175,68725583839236),(178,414364153013288985),(179,9445818463005818871979),(181,968380583385440407),(183,8389533773),(184,77078319244936978246213785),(186,128657894359165),(187,15436021862),(189,203045137656841659306320478212),(190,91882494640638294527115296),(191,32989107322911),(193,10201530392),(194,8523571231),(199,61028734484559),(200,10805797016),(205,8855477597407708258457),(206,8892371098751414640823),(209,1297054836638056472),(210,127007083389097),(211,1144014369366941753),(214,88521290514584),(215,8855473075662380572712),(216,2072696),(217,6644080660),(221,69825901379663),(224,481941790480883767),(225,9408807862024956977305),(226,117572685036987101647323182),(227,14352008278397356883972),(228,100067035119783),(229,8634121188616233500762),(232,8670897558983346995354),(234,1315075283132653602),(235,13422755909),(239,87044946660746409988554776),(240,103915929796773),(242,69822679687203),(243,12027741054104078983203),(245,69825900961833),(247,38388006922677856573292548),(248,14362280022),(249,10846928735012546469922),(250,2576088871842601021463960498700292),(251,727939572774482331711354249224),(252,13422755912),(253,628929761796811337279447785608),(258,572013784102199369),(259,8523323606392395554974),(262,819750800968704162),(263,752701397239825061232456826909),(265,64635962855456802753581065960281014293),(269,38388006967732546490843140),(271,255039224581425708654999519236),(273,1747438439814627332),(274,508966137359908943),(275,1769956437951479812),(276,9445818462457674080461),(277,16912449656),(278,1049443179064270998),(279,8560329615803773542450),(280,8892389092256921264297),(281,449219582158053862214076055295554146762773),(283,8301940156211544694937),(284,1144006672785547321),(285,6044425489279064998303697939562530),(286,8892371093803075444872),(287,153387106943006),(288,72846340749793457857699976),(291,14499703851815465615364),(293,1373639670742876164),(295,486442639986982957),(296,9371909862031371526235),(300,1058459173606678686),(303,1783477685348655150),(304,37783101313549465609904132),(305,17114734716),(306,2555858464789129534728651158093854),(307,9445872506202152861883),(310,274750366615412774),(315,141304291885280),(316,11476992165),(317,128657894318189),(318,15772237997),(319,1058464123825193155),(320,77380144848953015793066158),(322,38387379751417390605754372),(323,1067454278904684692),(324,9298239979323288158311),(325,1751970081216880686),(326,62129655603247),(327,144294678647088453969743795057736569544722),(328,62129655570479),(329,17046683768),(331,1342104577746755623),(337,9445872508951938793640),(338,12483231802),(341,1783467236833591300),(342,968374537346736281),(343,1823999633479925764),(346,110016824881924623630557228),(347,16107110512),(348,22972025790621703985135620),(351,7010591510957722460310),(352,1058448727910678691),(353,127008090284239),(354,138550948331612),(356,97318457409704),(357,13557252186),(363,8389238857),(368,38386752359439857879466008),(370,1751970080948445230),(371,2008173975300007883874990888812548),(373,123155503849529),(374,9445818463007429894349),(375,4169455107445446819844),(376,1040440378393026711),(378,508939747201581103),(380,69823768022902696591040665),(383,12215189561),(384,138551887888453),(386,77380144799410671985098904),(387,7158151941202839290006),(388,92367433187368),(391,4464440855001540378649),(394,54832805004209218390840193327301165123),(395,72846488553451071154380890),(397,101717040758936),(398,101716906541208),(400,12214796342),(401,138551887618068),(402,9372081028507380973679),(406,2576173061135702079093468272230404),(409,23576599340351717395021828),(410,1058449279075852442),(411,64684394222759312779304998),(415,8633932013241286017178),(420,31132717862433863353253918),(424,37479504587904174327562244),(426,112162871140533),(428,139101912670395),(429,112712626946228),(430,15704498235),(431,1663173),(432,1085494517078352041),(433,139650460467263),(435,1135009372893061174),(445,69825901060143),(447,69825901027375),(449,38084041293694983679098910),(455,181974409265182),(456,8389361693),(458,139650796044470),(459,2089050),(462,9408924972110761762984),(465,27808319315341636364550148),(471,7158151941202637955222),(474,9298240003512543969374),(477,14362329171),(479,131953610063929),(481,2576175530970745538746072739053572),(482,927844889882189994),(483,1058449279075770522),(484,14499451614501533876242),(486,120959836307546),(487,1035946675981082824),(490,963880283500503134),(491,15637995717),(492,8523409190180558913694),(493,1769956439092584452),(496,7248511044),(497,15704457325),(499,1143997876692525113),(501,12175328522440708546626),(502,252559716987521837669936152580),(503,12027736546106405347394),(504,2515206976479379478414556534243332),(505,1135035760232996921),(507,15704457322),(510,33854018603831621241389086),(514,140201558532283),(515,125239032658703183214094897747641415933970),(516,7248601156),(518,13221331042),(519,486447589064515593),(520,76775349875214034392236202),(523,14315182364585917382660),(524,38387564146786789365252120),(525,8560329699926010437783),(526,9297996782744185012262),(527,9371792768990950310058),(528,8389353531),(529,8523323608043005337753),(530,1144052859925217400),(531,982955220867270668340573839368),(532,1080992568865448047),(535,18777576760562097364144412670617075716),(536,1058448729051619482),(537,314463066993034537474061615128),(540,132506654793897),(541,6693509638619974900721425469423658),(543,279805581596250284101269159940),(544,960675625517893595250708152324),(545,983045),(546,112713566543962),(547,129758144340163),(548,129206375243866),(549,69823015354399),(551,129206509461594),(552,129206240960602),(553,927853687049044059),(555,1486240109874995269),(559,8670811988390464225443),(560,486422848375021603),(562,123709890863194),(564,62129655570511),(565,8117418622243960217650),(567,153825576596613297182540045960594323554308),(568,6912958514),(569,11275272232),(572,56630352330787),(575,141304157569248),(580,277322145546947578873273106456),(583,1805985234970443780),(585,141304291885296),(586,851214418393251866),(588,631420755329839303496215912601),(589,126452293746778),(591,1513254010252525640),(592,2271884917554094473300468853620760),(593,58639912838315223733813410),(595,6107619405),(597,5503410211),(598,628946386260969099297092444329),(601,8389410861),(608,807164714265613851773148651586),(609,9298194941127789527099),(610,1787979085415464964),(612,8389492819),(613,38085258972482823352860702),(614,139650191523903),(620,1062978718501658782),(624,3800421123141765840937),(625,2576101250941131395784070798860322),(626,9372081028507381202968),(627,72846303869817209302147224),(629,463922444504735766),(630,10773407505183267921954),(632,102266796236910),(634,698225990808482368785201184796),(635,2576138398814971036839143815856158),(640,1053968765165699183),(641,14764687435),(644,1144042963649429686),(645,58829375463459),(646,1013428127551529110),(647,463918595073040435),(648,13355376662),(654,1035927977906888745),(656,121509659238490),(657,14765604954),(658,8302007725048556888154),(659,1040449723704877209),(660,8523538511),(661,128653061865529),(663,88255754282447587860946984),(666,28110218778400909642924036),(671,139103322218586),(672,123709890469978),(673,873787398823305306),(674,220457316237342),(675,3800470677032324751383),(676,139103322218668),(677,8523538463),(678,927846539149631608),(679,224855362748446),(680,837769594302906450),(682,213860246470686),(684,5152313940969350606442379280294057),(689,12215287865),(690,4077244706686494667585091468992662),(692,9372081028500267262014),(693,1144052856032034879),(698,17114448059),(703,58830785044530),(705,50033617985567),(706,58829979541554),(707,217708537167902),(709,10847171960179152715815),(710,14647084127631670812676),(717,127558852468899),(723,6107537481),(730,215509513912350),(733,17047724158),(735,15704498268),(737,1013430876934635553),(738,6174687237),(739,8892235967670164725913),(740,310772565826306066),(743,19948530528352378747502596),(744,571991241294995488),(745,1751936541212688388),(747,15705112696),(749,8523726895),(753,1013428127148654750),(754,1062978718434410586),(758,8523751471),(759,62129789820973),(760,8389533787),(763,1787965338231652356),(764,1769950939722170372),(768,17113784433),(775,314474552710730131132458958852),(777,77380144848958513820844200),(778,9445872508950931939516),(779,1823994135250616324),(780,8389353545),(781,129205368479914),(784,68724979900441),(785,38388006940710947719987204),(787,982944340756264076609256071172),(793,18444782921879008325203193786251018258),(794,855784546662342809),(795,58830784684073),(809,314474552858416692407604445188),(812,12483264570),(813,745549),(814,314460346836157933512206548996),(815,216060678782980),(816,1751961284318208030),(817,128656552321223),(818,855787295844065370),(819,6577340493),(820,9445818456959310487712),(826,123709890592858),(830,131953878605915),(831,109959216595026),(833,213860581916676),(834,216059605172228),(836,53881908715575),(842,235231579674516340720154148868),(843,255041944849009797557095907332),(845,1765463285496799278),(846,14351918200906983030806),(854,14352008287193919873028),(856,1040444776909299870),(857,1787965339641208836),(858,140203907621054),(861,18777536133840748870547120295097122844),(862,698225990808482368784529850389),(863,1751970081485447198),(866,62127574949958),(867,990898583200088154),(868,8523364149236147355831),(869,139103322062938),(870,129207381893210),(871,10994759399378321236002),(872,225328059175747842285173432324),(873,38387527320874626991898654),(874,38388006810105460289798148),(875,3505286745255513014302),(876,373822961012219938),(877,34155032438489284604035076),(878,307042983687591149205452980228),(881,3252489),(882,1751948089373245444),(883,23576045938027306682605586),(884,34156213174246084033363996),(886,1040455223410442393),(887,129207381909594),(888,14905230450025941975058),(889,4685878365971850575902),(891,1058469621383135322),(892,14646976032994008252434),(893,14351828127814655426578),(894,120958829699162),(896,990904080758308954),(897,129758144356442),(898,3984839030880432619548),(899,314467903175991386804165246980),(901,1058457524406288474),(902,3219739),(903,8892393622245230215258),(908,56629010038829),(909,1765480880501809182),(911,3252517),(913,9371981886635362476079),(915,3252519),(917,129758144258138),(918,3186987),(919,3219755),(920,8892393622245230207066),(921,17114259631),(924,279798025736162782765964795908),(926,14499402080404331839506),(927,3219787),(928,3219805),(929,918837140468916378),(930,50033282228249),(931,1044962121572868254),(933,6936791018366443921556),(934,3187015),(936,3252551),(938,3187019),(939,8389353540),(940,123157517115449),(941,274851403513696068247367155716),(948,15033876537),(950,62129319632943),(951,123156577591353),(952,16980426854),(953,900803496478572601),(954,1144040757645901892),(955,1135039063197188132),(956,2535581008456017508080296619376644),(958,9371909862031505948798),(961,1144046259230605375),(965,76775054092245224097546296),(966,2804134806976788209692),(967,9371909859832348270683),(968,314470926043992300028904824836),(969,69826371084375),(970,15436513379),(971,32439351566358),(972,1769959736888934404),(973,21103786558318504283435667027180896260),(975,2271904730338006189337881921118258),(976,69826370986057),(977,56630687899670),(981,139104396091548),(983,117658147291287),(985,1067481769648562348),(988,48853997195389282196488357323022417966),(991,132507057873052),(997,6577430605),(999,1024045),(1003,132506923384988),(1006,59380540481577),(1009,508939747201572905),(1010,102265051635863),(1011,113812272791734),(1014,129758144110765),(1019,69825297080375),(1023,7248633924),(1025,102266796236894),(1029,1144042956669296708),(1032,579420621525194965370460889138),(1035,1040422779226832918),(1037,129758144192675),(1039,968374537346662553),(1041,1148520721666203814),(1043,571989592027619366),(1047,113262516822174),(1058,100065961246871),(1060,102266125508775),(1063,92369178271801),(1128,8855491107653075984456),(1169,100066833408057),(1175,15034024005),(1176,127008694264009),(1177,69826370822199),(1180,1835132),(1186,9371999958214516793416),(1189,1144042963649069167),(1191,17114292383),(1194,8523595835),(1195,60480320782378),(1197,68726859587658),(1200,1342104578082299938),(1201,6577414194),(1202,7248601124),(1203,6577266724),(1204,745477),(1205,56630956449871),(1206,463924643528065103),(1210,69826572509246),(1212,2064564),(1214,127008023011478),(1216,8389361723),(1217,712709),(1220,69824827506767),(1221,68727060881444),(1222,8523472958),(1224,69826169856070),(1226,8523489359),(1228,1040432131384615062),(1229,127558852731081),(1232,69826572509222),(1233,6912786470),(1234,9298122893429356421158),(1237,1884165),(1239,8389533788),(1240,9372081028507381481530),(1242,139651399532613),(1243,8389533755),(1244,495452590436966473),(1245,495454789795766345),(1246,8523595831),(1247,101167351906343),(1248,1753093),(1250,8523726903),(1255,118761685704863),(1258,132506654941350),(1259,8523364145387386757278),(1260,569483248557709473859642834972),(1264,14832672962),(1271,7248560201),(1274,8389484636),(1275,463922444504809545),(1276,131957099831356),(1278,140754602647735),(1281,69826169856055),(1283,34088618926117),(1284,131955422748872),(1285,7584178244),(1286,53881573171255),(1288,8389484604),(1290,876621),(1295,69826169856038),(1297,131954952347757),(1301,6577381426),(1302,6174728212),(1303,12818833502),(1305,69826572542046),(1306,6174728260),(1307,6174687305),(1308,62129789829161),(1310,7584178249),(1311,6308945942),(1312,129205368479919),(1315,2089140),(1323,14832083004),(1324,842274297670394025),(1326,69826169856094),(1327,6174728265),(1328,463918595878494230),(1331,8523726907),(1334,127558852354211),(1335,1085495067505197165),(1339,14832083003),(1340,12818833518),(1342,8523669551),(1344,62129655382057),(1347,68727060938832),(1349,17114734817),(1351,2089023),(1354,1080966173539803194),(1357,15705358435),(1361,9372081028500267327591),(1362,1053944575775555645),(1364,69824827285535),(1367,7382818854),(1368,131956429242493),(1373,69825095983174),(1374,499930348655099951),(1376,1139539911093215405),(1381,123709488177350),(1385,10773384958046126833704),(1392,571987942693027862),(1394,101553901260615070033190937),(1396,15034138707),(1397,884741),(1398,562984042241654832),(1400,279255616248537126),(1402,98967321780281),(1411,104465954168855),(1413,7181320242),(1415,58830784970802),(1416,571989592027619350),(1417,62129789599785),(1419,968378385838825625),(1420,508940846780317737),(1421,102266796671027),(1423,508966138702258217),(1424,60755311630180695435149465),(1425,128658296160306),(1426,69825297080351),(1429,1080990369439539262),(1430,572019282264154167),(1432,69826169520175),(1434,8389320781),(1441,499930348118155300),(1443,5503524884),(1451,127008023060646),(1452,17114292407),(1453,279256166205571091),(1454,1135033558256656420),(1455,132506655056073),(1458,30788271939592),(1461,15704948835),(1463,69825901289551),(1464,8389533741),(1465,3505160630171020443679),(1468,51682885148691),(1469,572013784102264911),(1474,8389091373),(1476,68726389317673),(1477,1486237360290619461),(1478,698236568872411421204048740375),(1479,15839617067),(1481,1135009369202589759),(1484,328801260268757017),(1487,58829375496247),(1496,6174761028),(1500,60480052076579),(1501,118210990366873),(1502,499930348118155272),(1503,69826572116015),(1504,8389091357),(1508,4612172451722599923716),(1509,69826572542014),(1513,69826572173359),(1514,69826572148783),(1519,117661368910023),(1523,51683221266458),(1526,69825901322319),(1527,1144046255204180077),(1528,1062978718233223331),(1529,7181361202),(1530,1747412050193326098),(1532,10994736877532027912235),(1533,1513254010252492869),(1535,1835128),(1537,9372081028507381448758),(1545,7248355348),(1547,69825095983159),(1550,8389492827),(1554,1144046262452748456),(1555,68725651423282),(1558,571987942693027878),(1559,129758144192687),(1560,571987942693027887),(1561,8389492795),(1563,5838970909),(1565,47832917016605),(1566,5839134797),(1569,9298239969427482067052),(1571,1053968768856744030),(1574,8389484580),(1576,8389451853),(1577,69823149367319),(1578,571987942693027871),(1581,72846340749790159054356616),(1584,59927544922157),(1585,391843957598208031),(1588,123709488029849),(1589,8707921675158453280930),(1593,127558852468911),(1594,8389353492),(1596,8389353532),(1597,8389320733),(1599,6174687299),(1600,8523096095),(1601,69825095983166),(1602,129205167120559),(1605,5839044630),(1611,6577119251),(1612,69825095983126),(1617,69826169856062),(1620,968378385771577503),(1621,69825095778335),(1622,109409930666087),(1623,68725584134173),(1624,8389353501),(1625,70126220762172394527023240),(1630,138554573168797),(1632,123159329726664),(1635,1144046254264148023),(1637,1085494517682479270),(1638,1080992568865447991),(1639,963862687354896441),(1641,69826572410959),(1646,117659958665270),(1648,8892393620597372215465),(1649,56826302738952798155849876),(1650,1044962120633344158),(1655,8523364145386782736542),(1656,1040435979809628329),(1657,855786745417285800),(1663,127008023011494),(1666,122105640121996824505810976),(1669,860287595661549730),(1670,544997681480040489),(1671,1040450275608215705),(1675,1144019320927740062),(1677,1135039063197188164),(1679,9297996782744386895935),(1681,79791760677940109869613080),(1683,1135033558256959558),(1684,9372081025208846090310),(1685,132506923262125),(1686,117660227100730),(1687,131955757547603),(1691,139651869827258),(1695,138554573144173),(1700,9298212981914779746415),(1702,1053952272356966436),(1703,1135009372893577279),(1705,76170960747876115205316732),(1707,76170813101875824142565458),(1708,69826572542026),(1711,873803341943267476),(1714,138552827412563),(1717,129758144192685),(1718,9298122893429356421191),(1722,1062978718501462174),(1724,1080992568865448030),(1727,1135024762163789844),(1728,123157785583724),(1730,129758144094381),(1734,5503483933),(1736,1144046262452551806),(1738,1035930177400258623),(1739,106663500800151),(1747,17114292399),(1749,1080992568865447998),(1752,7600900832114974679198),(1753,127558852632771),(1754,131956428742765),(1756,1035927978377003071),(1757,9372081028500267327595),(1760,128657893859388),(1762,138554169589859),(1764,2072800),(1765,968382783750889624),(1767,427872753006354440),(1773,8634112156673470488634),(1779,9445818456959310553289),(1780,1013429226660176027),(1782,8389410893),(1788,71335294299873495299317918),(1789,62129319567398),(1791,1058458075168858268),(1793,252219173265154070),(1795,15905824827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c0b4c94b0d51 0x226c340805f188e 0x14fc011405f8d02 0x6560c880148217) (w 0x15b42b98de90029 0x17c25886c303d3 0x1a043c7853f0002 0x16e4309405f8b76)) (q (w 0x1a841ac84af0452 0x1b0c6178d2b0a92 0x30c444242178c16 0xc5c133422187fa) (w 0x8d630586c30a7e 0x176340805d1135 0x14fc350846b00d9 0xd8c128860b0d86))) (q (q (w 0x226c00086811636 0x17602f868100ba 0x15b42b984ff0359 0x5040a4803b095e) (w 0x14fc085801507b2 0x88a01dc0010d86 0x259c2d38d8d140e 0x1e9444486bf07a2)) (q (w 0x12e42b186771126 0x30c42bc86d280bf 0x12e402f867b035b 0x191c354818516be) (w 0x22141b985990ac6 0x4340805d0076 0x13e427f88448077 0x379c050805f89de)))) (q (q (q (w 0x1b0c29f86cb002a 0x22141b98168848b 0x1a0444d86810076 0x5a61ad86148077) (w 0x540b4866300bd 0x1b0c340853f0d96 0x3634503822680bf 0xf442d389670b6a)) (q (w 0x22f445987ad0c76 0xc0c25c867b059a 0xaa433b81ac8553 0x1664278898d030a) (w 0x1e43238b5f0606 0x1e602f86811636 0x244c46284b9173d 0x402f80791162))) (q (q (w 0x17e01d836300ba 0x13c425c8a0d1bb5 0x174122803b1536 0x229a03cc05f0002) (w 0xd8c03c88a91946 0x70203cc05f0076 0x244c462890b0972 0x17c12280791162)) (q (w 0xee02e80010076 0x61402fcc310da5 0x26340c3822080f3 0x191c19784f11006) (w 0x1b458d85990ac6 0x17841b182431136 0x1a0430585cb042e 0xca0d6c0010076))))) (q (q (q (q (w 0x182c3618d2b0a92 0x1a042b183730067 0x151a0e0c681110a 0xb8c2cf859d0972) (w 0x1e603c84f115c2 0x2c6c03c8471114d 0x172c32381c106c6 0x91401d86810ac6)) (q (w 0x226c000805d035a 0x1eaa01dc1b10d02 0x11ea02ec53f0dfa 0x16a41eb84a3088a) (w 0xbb46d886b10236 0xd6404881e1095e 0x10e402e86a106ae 0x1a04361853f0216))) (q (q (w 0x80c654874680f3 0x1d7c57240918b72 0x214433386bf07a2 0x224c5b5888910d6) (w 0x614354843918d2 0x12e432380f7033a 0x14a411f80e48217 0x28ac2ab8a3f0162)) (q (w 0xd9416f888b16d6 0x1e4085837506ee 0x2b9406340e58d02 0x1bfc3af8d8d015a) (w 0xa2c33d83d1168e 0x2dac4358889142a 0x15ca063c4b91126 0xcfc33881910d3e)))) (q (q (q (w 0x1b2467982090952 0x31a418e84e705e6 0x42c1b280e50122 0x1e603c86810d86) (w 0x80c2d786630a45 0x221a048c53f0b72 0x224c44587a5050a 0xe9c0fa83a481cb)) (q (w 0x1a842b083411876 0x3942f485f30d56 0xdb4449888b0f4a 0x5a40488af500da) (w 0x1a0436180790a7e 0x19a407e86b08123 0x54331819109f2 0x5a404886cb18d2))) (q (q (w 0x1e436186810a7e 0x3961e88ae48123 0x1e407b836d110d 0x401d86810122) (w 0x1ffc137822281ef 0xf6c1e583a51b1a 0x161c2da82d50bee 0x15e431d86bf0cf6)) (q (w 0x42e255898d0d52 0x46e25c81850cb6 0x299c449863b018d 0x6743238439110e) (w 0x1e404880f70d02 0x222203cc03b0002 0x2244445894b1372 0xd642578a9b03d2)))))) (q (q (q (q (q (w 0x1e4361805d0d42 0x24629f80010d02 0x1a04036894b14cd 0x2460488079018f) (w 0x14fc361805d04cd 0x6442b984af018e 0x14fc048801518d2 0x1e401d80010d86)) (q (w 0x222c4a5879280bb 0x24602e80790d02 0x1a6c0df80ad0bf1 0x29746518b4707be) (w 0x22242d08aaf14fa 0x19ec54d88911296 0x31e4d584b91536 0x252c2d083dd1595))) (q (q (w 0x224c54d80c71122 0x1a04048805d00f2 0x97c5f3405d8b76 0x17242fb86d10a66) (w 0x62c24440798796 0x1a8409684948123 0x2142063c53f002a 0x21ac4448c69061e)) (q (w 0xff414a829f04a2 0x299c4c680c7030a 0xec361864706da 0x174340860b0b96) (w 0x90c2db806d0002 0x85c21c85e10546 0x17430586c30b32 0x8b207bc0010076)))) (q (q (q (w 0x8a422383d501f6 0x2abc352881b0502 0xb7c3ca867b0186 0x1c9c25c821106ca) (w 0x29f40c28bed0b0e 0x1a841ac84af0c26 0xcc1b28ac10a92 0x1dc43058c2f0d86)) (q (w 0x472019c2350d02 0x47664c8c830162 0x1e54445865b0cf6 0x16d439f803302a6) (w 0x6143b88bed14fa 0x12e418f86810b96 0x2e3c0634033846a 0x182c361806d06da))) (q (q (w 0x88c097832a818f 0x1c6433d83db17f2 0x25a425c87950cb6 0xdb412881530e5e) (w 0x2fb417285b500da 0x31c0c2889114fa 0x3dc01986810b96 0x6000803b00ba)) (q (w 0x1941c182a10e45 0x6c400085ba8067 0x133435440019b92 0xddc1ba843e8077) (w 0x31e2fa824e80bb 0x2f9a07bc1d30b25 0x3da055c4d30156 0x341207bc5790bea))))) (q (q (q (q (w 0x79a096c351055e 0x7c3a6868312ce 0x54e25e84bb0446 0x1aca055c4b90155) (w 0x259a0b4c67918fe 0x18220d6c1e7039e 0x1dec4b2859507a6 0x6c62bb86830db2)) (q (w 0x70601286dd12c9 0x13b2073c70901cd 0xfb20f0c75f093e 0xbd43f183290262) (w 0x19dc0814131859a 0x40e181836f157a 0x40c265802f02b1 0x89437486db0cae))) (q (q (w 0x17220f3c4b90b06 0x16342c341e9992e 0xd0c0bf844083eb 0xf2c2e485d30576) (w 0x940188b1282ff 0x10242ca85ff0092 0x114a018c57702fe 0x85e3f38d0b0036)) (q (w 0x2110cabd0995 0x1782000c681148e 0x137c3cc42298932 0x2c44379871b01c2) (w 0x31541bc87f71266 0x140c6ac422d97aa 0x8fe32f8590846b 0x112122c5bd1335)))) (q (q (q (w 0x88432840458dde 0x18e43534221844a 0x9462948622849f 0x97e29184510d8d) (w 0xf0a133c00112f1 0x29b4376426f8102 0x1ecc2b642818b72 0x12c4339866b0506)) (q (w 0x1b0400485b70a0e 0x1024139878c850b 0x6542b742738b2a 0x1cc20cac4fb0962) (w 0x54151c1410f7e 0x14c4065815e8553 0x1aac0c484ea8197 0xa7434b41898ac2))) (q (q (w 0xa764c88a1f1946 0x16d438d8995150d 0x12c42db866a85a7 0x12c42db812a85b7) (w 0xbb612183c48257 0x17a179c25b0089 0xa2a02fc37918aa 0x88c145c6bf0bb6)) (q (w 0x40c287d10dba 0xa2e0c2828a863b 0x2624040809f07f9 0x27e25f85570f26) (w 0x184a195c4510bcd 0x4d42db8cc102ce 0x17a401685e10bbe 0x59e1ba8b30826b))))))) (q (q (q (q (q (q (w 0xe3a19fc70309b1 0xa642438457031a 0x43c6ac8a331796 0x432389111a36) (w 0x2be4a780ae8533 0x2aec3ae83150bf1 0x20434b854f0b6a 0x88a18ac67905aa)) (q (w 0x148a1abc2e51962 0x19746554359879e 0x15dc0dd8c510c1e 0xd2c657435b970a) (w 0x1a4a1c1c35b06df 0x1fc1a7873b041e 0x15dc0dd8a7d03de 0x254125817c841f))) (q (q (w 0x12cc1078c8106ee 0x83e53e8c510aee 0x91a125c44f0595 0x444042478c0e) (w 0xe7e000861e871f 0x154a1d3c0010c39 0x447243a98002 0xede00088d48767)) (q (w 0x24221e7c001123d 0x448b43d58002 0xf66000886687af 0x8aa1efc00108fd) (w 0x4457422b8002 0x9de000827687db 0x124a1fec0011221 0x43e844158002)))) (q (q (q (w 0x1076000841c888b 0x347a223c0011725 0x469f44538002 0x11ee0008d1a88d7) (w 0x355a23fc0011aa5 0x421244818002 0x121e0008d48884b 0x33a144c0010511)) (q (w 0x455140cf8002 0x124e0008c028913 0x2d7224ac0011885 0x43bb44998002) (w 0x12be0008d268947 0x371225ac0011349 0x40a844bb8002 0xd9e000836682a3))) (q (q (w 0xc0225ec0011ac9 0x419143018002 0xb1600082c48647 0x15a226bc0010ad5) (w 0x427244d98002 0xc96000832489bb 0xfca26fc0011b75 0x408743f38002)) (q (w 0x4e60008138821f 0x34a2272c0011afd 0x46b644e78002 0x13b60008cbc89d7) (w 0x353a261c0010985 0x44d844fd8002 0xed600083b48a0b 0xb8a000c00102e1))))) (q (q (q (q (w 0x18c438d858b0702 0xa8c37781d082e3 0xffc2d941d18046 0x6c0e542e38022) (w 0xff200dc147011e 0xedc1d984871376 0x35d407d408f87aa 0x28422884f901fa)) (q (w 0x14b407ec6ef0a46 0x6a407880748397 0x140a03ac4310022 0xe0634785d50a5a) (w 0x13d21ffc20118b5 0x16d423184590e1a 0xe1c006445986ae 0x111c64183b2801b))) (q (q (w 0xecc26b8c8289eb 0x146e2b08b248a07 0x11228fc2550ce9 0xfac119453f94b2) (w 0x151e63d826e87d7 0x1c021bec37d1955 0xa922a4c6750d9a 0x17b41374553936e)) (q (w 0x2314323820e8ac7 0x83e28288bb0f5a 0x1ef41adc35b1201 0x14de349853711ee) (w 0x136c3c5836d1201 0xd1c29b88b9068e 0x125a29bc9391172 0x13243564567889e)))) (q (q (q (w 0x10241a583cb0446 0xd2e2bb84b30d22 0x1bc22b4c5771bda 0x19ec08881ad015a) (w 0x21540cf818b0ea2 0x1bcc15582af02a6 0x1b540428c690d56 0xb7c26d820f06ae)) (q (w 0x12cc4d58c510a6e 0x54e2bb81bb14fa 0xd5e27d89cf1bf1 0x17a41ab8a7701f9) (w 0xb41c18c510696 0x31444d581530696 0x1d6c1d241538a6e 0x2e144aa8a670896))) (q (q (w 0xd1c4c080950a72 0x1f0445d8d950697 0x3f20a9c1530ad7 0x14c448c8c69032a) (w 0x17a401685fb0a5a 0x1f5446285691302 0x54e29b81531216 0x19e40d881b7065d)) (q (w 0x45424c8a370086 0x61c0c583b70a5a 0xd5c07e83d9033e 0x111426d8c690dae) (w 0x3f61ea8c610bd2 0x3f4172877b0569 0x15dc0dd837b18c2 0x121c651897512aa)))))) (q (q (q (q (q (w 0x1efa07ec3d514ce 0x31a41ab81950a82 0x12e41be8056822b 0x10241e58301022a) (w 0xa24533848701fa 0x14dc1bd81bb088e 0x15dc1e78659088a 0x1b5a02bc15307aa)) (q (w 0x1fdc618898d18aa 0x12e407ec379059a 0xfb42bb82cd0cf6 0x136c1ea8659079e) (w 0x314c0f7415380ae 0x83c5c480bb012a 0xd8c45d87ad113a 0xd8c4d5834a8363))) (q (q (w 0x6c602b81530362 0xc9c194828f15e1 0x25464b84b31422 0x15dc1a382cd18f2) (w 0x6c448588c51162 0x15e02b815306c6 0x54e46d8ae90a8d 0xdec14e83330629)) (q (w 0x2dec16a80810cce 0x6c633d84ab0aee 0xd1c1b6844b0de5 0x7bc1b68094841f) (w 0x83e1c1820f0a36 0x83c45a8d2d0a8d 0x15dc4d584b314fa 0x71a107c56b00ae)))) (q (q (q (w 0x91c111878100ee 0xeec255853b12da 0x26dc6198a110966 0x15dc1a389810f96) (w 0x242c3ea88e7118a 0x6c203bc057041e 0xf3c1d98577097a 0x1dc22283d50cb2)) (q (w 0x324093405780ae 0x71e0c8857280ef 0x22ca107c50d105d 0x30741cb42898016) (w 0x240168057051f 0x99a14ec93900ae 0x2a2c02b41c38386 0x1f240af429d853a))) (q (q (w 0x15c33e8396856b 0x108445f4315853a 0xfb416684708667 0xf5432c83970386) (w 0x10220e1c057062a 0xf5418084c30082 0x70c1abc3970972 0x70e02b83150cb2)) (q (w 0xd146c682f500f1 0x28ac16a803100b6 0x12fc2bb84a70956 0x11141cb840b12d6) (w 0x15c1ea865907ae 0x70c018c3b3053a 0xc4c4df42f5862a 0x12fc1ea84c3096a))))) (q (q (q (q (w 0x34c13383970766 0x12fc17a83b714c2 0x15c1cb81c30766 0x70e18a83d50cb2) (w 0x4bc299834502c9 0x11a416a817e825f 0x12ac020867b0812 0x111426185770cb6)) (q (w 0x4bc1cb84b907aa 0x196402b83970816 0x70c1ec829d07ae 0x196402b8357062a) (w 0x87c6fd412f862a 0x105a0b2c3e90d2e 0xd9438c815b0792 0x41c0f1855505f6))) (q (q (w 0x12bc4d1811301a6 0x111415e816509d2 0xc2083c3d50aee 0xd22018c315025e) (w 0x11e41f683d5020e 0x35c06d80dd12d6 0x12fc14e83d714c2 0xf641d98057072e)) (q (w 0xc427583b70386 0xc6097831507aa 0x31cc33687ed0591 0x17a40ba85b70872) (w 0x15e13b80311b02 0x9dc33682b115d9 0x36042f488b906c6 0x15e01885b700ae)))) (q (q (q (w 0x15e02b800902e9 0x1efa06bc20313a9 0x4ac00a80bd02e6 0xfd401e80d70a86) (w 0x16b41048ce50b56 0x17a4095403d8b6e 0x35c01e85310d1e 0x152c3e7825081b7)) (q (w 0x41e4e08c33116a 0xb43488aa501f2 0xc402b819d01b6 0x4be670801081b7) (w 0xb1c2f088490b59 0x12c401885b70cde 0x324091417f80ae 0x32cc11e83f5025e))) (q (q (w 0x141c18c804b01fe 0x48e13384b10b6e 0x15c49881070ef9 0x1a44552803101b6) (w 0x5fc0168123020f 0x1b4a097c0570062 0xd9c19b829f0132 0x1efc11b869109e2)) (q (w 0x16642e58b5f007e 0xd8c02b86470062 0x99c09785e901b6 0x10d423b83a6807f) (w 0x141c18c804b0482 0x41c04cc2670962 0x16dc09785e9007e 0x1b201fc0570062)))))))) (q (q (q (q (q (q (q (w 0x4ac01680db9866 0xfe018803f00ae 0xfe01f85e901b5 0xe4c0c987b30609) (w 0x36414286b50506 0x25c49882db0ce6 0xfc00486c1073a 0xc42db80570962)) (q (w 0x24c4558403f84ce 0xd2a02bc03f0062 0x25e01f89190f06 0x15c54a89c10bf6) (w 0x25c45f40db807e 0x2dc42b14097807e 0x58c61988b51a5a 0x25c07c868f0d22))) (q (q (w 0x15e02b80db15d6 0x178435b846d042d 0x9145ab80d10392 0x25e1cb83fb006a) (w 0x15c1cb803f0cf9 0x15e166805e807f 0x357a00cc5b90031 0x207c104882f0192)) (q (w 0x4fa02fc2670212 0x346395813b1aea 0x361412985430021 0x36e39580d100e2) (w 0x112406d8a770029 0x1b438185df0bc2 0x8b207cc06d1c0e 0xf443824107859a)))) (q (q (q (w 0x4ee2ac8266825f 0x22ca09fc5fb15d5 0xfc210817f8c32 0x26dc0bf40f981f2) (w 0x70e4da880a82ff 0x1a4455283470511 0xb5c0974217805a 0x7a097c02d11a2)) (q (w 0xfc10b401f898e 0x12dc137403f81f2 0x8b601f893881f3 0xff425d86670215) (w 0x152c222803d0217 0x15a01ec9310766 0xf41f682cd1616 0x16641168931097a))) (q (q (w 0x111c32386590062 0xeca01ec03f079e 0xf449c8c831262 0xfc1e784470062) (w 0x373c5de86f2807b 0x664677422d8086 0x33c44cc83ff029e 0xe3c2dc831106c2)) (q (w 0x31a41ec804f045a 0x53e13383b709b6 0xd041ec831305b9 0x2ef41d281cd0086) (w 0x1b4c1c782b31686 0xc42cc85cb0276 0x196453383b7088e 0xfc1e783b30a96))))) (q (q (q (q (w 0x2d1c05f810b04ce 0x53c1d984bd0a96 0x25545338647088a 0x111c01e83b71272) (w 0xc401f8659079e 0x15c5f980fc8217 0x166408583ed059a 0xfc32c83cf0c8e)) (q (w 0xc744f740fd8062 0xcbc1c7826d0cee 0xa5414d8439074a 0x1b4c28a83ed053e) (w 0x46c51b8d8d00ae 0x3f42d3837d0972 0xedc53389550602 0xc42cc8447007a))) (q (q (w 0xfc1e78659088a 0x11741f0403d8c8e 0xf6c09b83d31502 0x56c0c085b50aaa) (w 0xaf4686898d0756 0x6941c7844712aa 0x19645ea84450062 0xfc01e83d7079e)) (q (w 0x15c08383ec80af 0xf5c1e78659088a 0xeca07ec03f007a 0x209c64181e316ae) (w 0x3f402b83ed08a6 0xfc1e786590062 0x13c0fd80fa80af 0x80c4cc852719fe)))) (q (q (q (w 0x1e6a027c2670622 0xe3c15e83ab0302 0x25543c883b3009e 0xa642e58301088e) (w 0xedc1e78659088a 0xfc01e83d700ae 0xaf409e40fd8062 0x13c634838f07b2)) (q (w 0x1fc39484f51272 0xb7c07e8cd306fa 0xedc5ea80310b32 0x196401e83d700ae) (w 0x2e3207ec03f079e 0x6f4124826900b6 0xcba01cc2cd0072 0x1ee428b84c5037a))) (q (q (w 0x1c4439487350072 0x26342a2807f0b0e 0x1fdc4138b1118aa 0xfb422982cd165a) (w 0x11140188bd501fa 0xf5c02b83cf0cb2 0x24e201cc03f007a 0xf613380d9073a)) (q (w 0x132c3b28bfb1415 0x120c1b583690a9e 0x56c1a1804880af 0x2a042418057074a) (w 0xf41eb8495057a 0x3641c780350766 0x1a8c22285990816 0x27ba01ec267014e)))))) (q (q (q (q (q (w 0xedc05380090976 0x103c2134057807a 0xaf454084cb0b0e 0x33c41c7849506d2) (w 0x1a8c2cc836500ca 0x15c1eb822505be 0xd41d98397097e 0x99c01e83b7014e)) (q (w 0x2664069881680cb 0x99c1cb84bf0406 0xa7c18781a281fb 0x103c0fb407b80f6) (w 0x1e24394807b0c8a 0x123c03082af0e2e 0xd141a183ab093a 0x125468682bd1502))) (q (q (w 0x89403280fd071e 0xecc25f805707ae 0x29c01e83b7006a 0x1a8c222859905be) (w 0x12ec4b1403d872e 0xfb416683970012 0x19640188039007a 0x116c00f4057807e)) (q (w 0xd1432b8b0b0b0a 0xff423584a308f6 0x25c27e8d0d057a 0xb341cb8245071e) (w 0xc401c803d07da 0xfc02b83d70cb2 0x16f4547822e803f 0xd14177822080cb)))) (q (q (q (w 0x343415e80e301c2 0x1941c784fd0f2e 0xecc25f867b0af2 0x1a8c2228599003e) (w 0xf41f682cd072e 0xf5c32c80310072 0x2d1a00fc03f00ae 0xf7436282ab0c4e)) (q (w 0x4c42d983450686 0x166433d84ab0af6 0x78c1668397088a 0x12e401e83ed07ae) (w 0xf41cb841d09fa 0x15c00f83b70cb2 0x7e018803f0072 0x1f5a018c35b11ed))) (q (q (w 0xe6165852302da 0xc201ecb8503dd 0xb2a018c8b906de 0xe6427c81970142) (w 0x2eec156810901ea 0xfe00f82eb04ce 0x22e446d8ae90361 0x23dc48089c10aee)) (q (w 0x26ac018403f807e 0xe3a018c939007e 0xc3442f403f8616 0x14ac65684ee80af) (w 0x1b5a032c11509f6 0x214102827316e6 0xb5c4aa836d068e 0x29f442a857707a2))))) (q (q (q (q (w 0x8440328773061a 0x7c634805709b6 0x26ac186815e80cb 0xc463483e700ca) (w 0x152c0f74065803e 0x231c04bcc7b00f7 0x1282053c7cf1382 0x9cc19440e18a96)) (q (w 0x1bcc04283d1030e 0xd1c4aa80a701c2 0x31440dd806d06da 0x242053ca7d0aee) (w 0x15dc4fb896d0226 0x235c1dd83e50f46 0x2d6a048c0a711ce 0x2764255817b0536))) (q (q (w 0x12dc2948c7b0a96 0xd1c5338b8505ae 0x242c46688dd1b2a 0x242053c9c11176) (w 0x41407480a70196 0x19410880310c8e 0x2e1404b409184ce 0xc344e0885510b2)) (q (w 0x24402b83e7003e 0xa02bc01f00ca 0x2dbc0c48c8b0aee 0x31a41db83b309d6) (w 0xf3c18683d901d2 0x7c108805707aa 0x15e133803105be 0x16d46198c7b048d)))) (q (q (q (w 0xc2c2a58a7d10de 0x21e2032c01f16de 0x260c03240918616 0x333c01f801f0122) (w 0x15c427823918d2 0x7a018c01f0062 0xc0c1f640578eb2 0x3443f284f280cb)) (q (w 0x14b42f486ef002a 0x57c4c08c3306ba 0xc34181889d0f52 0x15c0a5806509fe) (w 0x15dc0d84057803e 0x1ea44508cdd0123 0x7c181889d114e 0x7c01881a700ae))) (q (q (w 0x15e25682668063 0x34dc07a897d00bd 0x15c427805f962e 0x15e018801f05fa) (w 0x7c01884390edd 0x29e1fa85aa812f 0x6a407881250192 0x16dc2838ce50b36)) (q (w 0xe2068c26705fa 0x1cac06440e1889e 0xbdc09087bf0412 0x21c0d480f1019a) (w 0x32c10b80e10846 0xfc08280d100a2 0x15c21c8097109e 0x99c00f82fd0062))))))) (q (q (q (q (q (q (w 0x25e183826680af 0x99c06480eb0249 0x7c02b876881a3 0x48c3df809881c7) (w 0x26613385b9046e 0x7c49182810295 0x32c00c8216820f 0x52c0328099061a)) (q (w 0xc407181071246 0x241200cc01f00ae 0x14a428d821b007a 0x12ac01240319356) (w 0x262c2bb80730966 0x31ec018890b1232 0x2f04018403d896e 0xc404883d48063))) (q (q (w 0x113c13e4031896e 0x24041b68b2a80af 0xf3a048c0190a0a 0x5444c18031007a) (w 0x64282809118d2 0x4ec10b40318422 0x1aa426f8790807b 0xedc1d983cf07ae)) (q (w 0xd944e0803d0cb2 0xc4293819b19e2 0xd9a018c2670032 0xefc2fd86910606) (w 0x7c01880650032 0xf618684dc8063 0xc40a58019034a 0x4042d94091803e)))) (q (q (q (w 0x6641cc8091009e 0xf41018cf11332 0x7c018814b0032 0xc2c0d7403184ce) (w 0xc2c43e404f807e 0x20410d806c8123 0x333c4c184b71312 0xc411c8091007e)) (q (w 0x13c02f801f0032 0x8e4427801905fa 0x6600f80311246 0x57a018c02d1839) (w 0xa3a027c4d1004e 0x99c00c800904f6 0x2ac449c405f9272 0x17c415a405f80be))) (q (q (w 0x17c0008105072e 0xf74089406d8032 0x12941e08079085a 0x1ccc0bd80111b1a) (w 0xb541cb865b0bfe 0x78203cc5770cf6 0xa441e580df0d5a 0x25b403c840912ca)) (q (w 0xf542bb865b0956 0x111432c83d70766 0x4283812900da 0xbf420580d90096) (w 0x31a425c8105003e 0x99c02f8019072e 0x17c545801880db 0xe5c0bf82b480f3))))) (q (q (q (q (w 0x3f41ea40d98032 0xf5c1db83b3005e 0x31a4036807901b2 0x17e082801900be) (w 0x400f817500c9 0x602f80190012 0xe5c00085f1077d 0x7c02f80650032)) (q (w 0x6400482168003 0x7c02f800100ca 0x17c032800101b2 0xfa000c105003e) (w 0x6400483f3051e 0xfc33e801f0002 0x641cb801f0002 0x17e4c1815e8003))) (q (q (w 0xb4036c28f0031 0xf6203cc0190012 0x6000801f061a 0x1e419985fb00d9) (w 0x60008019072e 0xc5a00cc13f0f91 0x1a4c6e0860d0a5a 0x99c000834106aa)) (q (w 0x1b61258010803f 0x4151833b070e 0x12cc5bd865280f3 0x23e429c88f711b6) (w 0x7c03c85bf1536 0xb2a06cc9011356 0xd5400082a30892 0x36206fc2670002)))) (q (q (q (w 0x35e5dd80d70b8e 0xb2c0cc84510ac9 0x51419d839b0326 0xa8c06b8319003e) (w 0x179206cc2670002 0x9741e383550c1a 0x415180d901c7 0x9462640d984ce)) (q (w 0x1f3c181837308c2 0x14ec29c88a511f2 0x36407ec02d0b7e 0x1c3a06bc0d70422) (w 0x66422885dd012e 0x51419d839b0596 0xa8c06f80d9867a 0x415180e30002))) (q (q (w 0x35c48040df84ce 0x10c400f807881af 0x117a080c0010546 0x23e2083c26703b2) (w 0x40401688cb0016 0x36206bc0d70217 0x7e00082a3003e 0x36613382a301c5)) (q (w 0x3f4071c001003e 0x35e10880d71202 0x8c415186f700e9 0x6e4587411384ce) (w 0x132401288cf119a 0x37b42c984b313de 0x1a442df81631536 0x3a40898439005a)))))) (q (q (q (q (q (w 0x99c00080d70422 0x12c12085488227 0x46e13385c10632 0x141c258840d0869) (w 0x26454d85c10096 0x406b811b005a 0x11422487428237 0x8c41518675079a)) (q (w 0xae433d412384ce 0x133c0d98271113e 0x13246a683d10796 0x14e434881630e0a) (w 0x84457585bf024b 0x46c0008123005a 0xf5206bc0d70226 0xf3c04c80ff195a))) (q (q (w 0x31a421c808e8227 0xcb2047c0010246 0x12f41d98a371b1a 0x135c65183d50502) (w 0x28542c885f5011e 0x12ec08983b70602 0xf3c49c812307fa 0x23e00080d7088a)) (q (w 0x414027c4b9009d 0x46e04780d78a62 0x57a027c531009d 0x31a406541298faa) (w 0x46c49c4131820a 0x2fc407780768277 0xff4281835f08ee 0x90421a80710772)))) (q (q (q (w 0x12c411b80ff0226 0x12c07485c10a0e 0x46c1e7808f0632 0x1de13380010276) (w 0x10e41d985570901 0x18ca077c4b918d2 0x1aa44c680a90a6a 0x19426b83ed1906)) (q (w 0x363426a818501de 0x1dc1db8301146e 0x11141e7813b0972 0x414108808f0236) (w 0x12dc0f5826e80ef 0x21dc1a688db11ee 0x23e4d58bbb010a 0x23c2db801b19c9))) (q (q (w 0x6e00081011b82 0x23e67283870c69 0x8ea071c0e30a11 0x271422b84610c76) (w 0x1d7439a8373137a 0x1f2c2598061055e 0x418f8aeb0ffe 0x3be2bc868f02c6)) (q (w 0x1a4406f88a511f2 0x37e49180e3026a 0x6e13b80770036 0x6a047c5b7011d) (w 0x37c085890101ae 0x13c03b82771202 0x147c19e401b820a 0x23e0478266809f))))) (q (q (q (q (w 0x37e2f4812b0059 0x6ec329410b8d1e 0x46e46f88dd0227 0x152c64581ef07dd) (w 0x554058811b0a52 0xf2c15581b90ea2 0x13242c884b31646 0x26ac000831f0b26)) (q (w 0x58c29c802d1536 0x14b40e8802d0d22 0x1e208dc2df0002 0x16fc1a082a30862) (w 0x408d80798d26 0x2e2c0e7823a8237 0x244c40585930c6e 0x15dc000831f005a))) (q (q (w 0x92c03a412b9712 0x1d7439a812b0546 0x2e2403082af12da 0x242c04280730aee) (w 0x46c44183bb11ce 0x1dc634808f1356 0x1d6000840b0036 0x163445381131151)) (q (w 0x1644259853b0556 0x2a6c26487cb0b26 0x429682a9005a 0x13c154412b9356) (w 0x1a4c2df83410546 0x4ae000812b009f 0x2284294854b0c45 0x2ef432041359152)))) (q (q (q (w 0x3bc354898d10f6 0x1e24023813506e6 0x1f3c15580610dc6 0xb429c8923020a) (w 0xaa4016869102c6 0x166432380010a5a 0x42c09dc9c10256 0x4f6205812b16be)) (q (w 0x15e407b850b03d1 0xb4489880b0992 0x19d41aa8334827f 0x4fc15182a908ca) (w 0x4f444188b1010a 0x6c03b800100ea 0x6140f7407584ce 0x3d4006820e827b))) (q (q (w 0x99c189881f162e 0x32e08280ca829f 0x1d400d8001029e 0x11c5de86a882ab) (w 0x1b846dc88790da6 0x6141a7824703de 0x248c3498275020a 0x1a3c01689ab0b96)) (q (w 0x14c4085416d8a62 0x4a4205864702da 0x1dc082807502aa 0x2a6c4f740758036) (w 0x429681d1005a 0x1e603c80008217 0x42e03c810b0235 0x233c29480810c45))))))))) (q (q (q (q (q (q (q (q (w 0xb7405f8c13118e 0x13246a681cd04e2 0xb434882670682 0x403c852d03a2) (w 0x14b40e840799382 0x26d41dd81c309a2 0x6c0008c6900f2 0x1e6133831300ea)) (q (w 0x3d400689d709f1 0x6c09880788237 0x100c1038d9680f3 0x5401184f3077a) (w 0x4a627f852309de 0x4d460983730151 0x73c0bd81290276 0x4946a687cf039a))) (q (q (w 0x58c57581050992 0xb4348812b0a72 0x248c000852d0552 0x6c06b8001009e) (w 0x13e03b807500f2 0xaa42a087bf0e1d 0x26d4405815f00f3 0x6c03a804f0faa)) (q (w 0x24e400dc1050002 0x3d464c83b2809f 0x99c189812701a6 0x2ee44b084f680eb) (w 0x5741fe8487075a 0x14b429e81d102c6 0x1d043978001063e 0x3d61ea8a7d0b6a)))) (q (q (q (w 0x87c37c81b90439 0x139451a80ad0796 0x1b9a093c3b3088a 0x49c07a8c990162) (w 0x199c33d86df008e 0x262404085550b0e 0x12f41d98a7d0aee 0xb7c047814f07aa)) (q (w 0x102c0828001063e 0x1cac06983ae811f 0x2ec06c87bf0546 0xe3c00083d508fe) (w 0xcb207ac26707da 0xaa41fe8a1501ee 0x49e22280010a5a 0x28d405483cb0b9d))) (q (q (w 0xecc61d812709ca 0x41429280f516be 0x7942588507088a 0xfc1c7808f07da) (w 0x151464b80e68253 0xf5453e85770176 0x614281855716be 0xfb44c686ab0252)) (q (w 0x414027808f09ae 0x1dc01f838f079e 0x3634093404f8036 0x23e25e83b3146e) (w 0x2de437340bb98d2 0x320c2ab8c9906ea 0x1d427f83b30a52 0x2ec0c28323017e))))) (q (q (q (q (w 0xedc180810505be 0x3d4035854880eb 0xff2035c00108fe 0xba406c82150272) (w 0x1004069816b0826 0x1ac27784f307ba 0xfb41db800109fe 0xe3c047803f071e)) (q (w 0x84c5fa406b876e 0xc8c6418d8d0152 0x1aa403581850972 0x1d426b83ed131a) (w 0x13c02883011272 0x6c1c7803f079e 0xaa200dc10500ee 0x2fb422c404f8cea))) (q (q (w 0x418f83751b72 0x9d425c85310b8a 0x2140c28c1d18f2 0x1d6018839680d7) (w 0x2a2c49c801b0012 0xc64133401b8036 0x23e189826680ef 0x99a054c31104cd)) (q (w 0x76413340bb85b2 0x39e0ee826681a7 0x99a07ac1db04cd 0xb74133412786a6) (w 0x4c61aa82668253 0x99a09cc81f04cd 0x33c4133413b850e 0x5564cc8266829f)))) (q (q (q (w 0x99a0aec63504cd 0x42413340cd819a 0x32606482668213 0x99a074c0e904cd) (w 0x1d2c133416d99c6 0x1be037826682eb 0x5fe00d8397019d 0x5fa0c0c46904c1)) (q (w 0x46c09c417f81ae 0x57208dc08f0002 0xcfc2354139870e 0xd34137415d8bd2) (w 0x58c57481878bda 0x1a4434788fb11b6 0x27f4480801902ba 0x4e408d801b07be))) (q (q (w 0x46e06b800102fe 0xcf20c4c01b1b69 0xd04037832b0292 0x3f4022869104b6) (w 0x2404000811b0422 0x3f62968189072e 0x104468b8b57016d 0x114046825b1482)) (q (w 0x1a4411a834111f2 0x408d817f01fa 0x14b40c483971202 0x54a046c01b11f6) (w 0x1a444c18bbf069a 0x23ec452808d11b6 0x6c1cb89010236 0x35c0c4868f0312)))))) (q (q (q (q (q (w 0x11ac6b58548811b 0x39c59040d78bd2 0x3d416040e780ee 0x4fc18440f584be) (w 0xa9c07380f5199a 0x4412683391a2e 0x119c248813100e2 0x15c42b681ab1412)) (q (w 0x14b429d85230046 0x124c20a800109fe 0x6c0468c69072e 0x6c04680d70d1e) (w 0x2dc20840238002 0x81c12b80bb01a6 0x1004079801102d6 0x24c427784f30586))) (q (q (w 0x41cb8c690046 0x8e04684ff0036 0x6c08285fb0569 0x307401140718046) (w 0x2fc0ba402380e2 0x19d4516813100e3 0x54429f852d08ca 0x23400d8001072e)) (q (w 0x54205dc0770046 0x6c011810500be 0x11ac05d8b5900bf 0x77a05dc01b0002) (w 0x123c33080e78e2e 0x2aa43548c610446 0xc0c04a86ab166a 0x124c5f7898306e6)))) (q (q (q (w 0x6c011810502a2 0x8c06540bb8176 0x183a05dc0bb072e 0xf0a065c9050c0e) (w 0x152c06586030bda 0x260c25b8529010a 0x6c1cb815117de 0x17e02f80f58046)) (q (w 0xa54150815b0555 0x12341f486430d66 0x15dc0f687870b4a 0x181c302805309c2) (w 0x241445588e1014a 0x6423585cb10fa 0x8c00d89230bf6 0x17c35180f50176))) (q (q (w 0x208c40d8c6a80a7 0x2ec02f8053011e 0x17a400d800108d6 0x6c08282b480a7) (w 0xd341a7807a80bf 0x1f2448288e10d22 0x14c011801b1232 0x30dc25b818680f7)) (q (w 0x2ee02980a58d22 0x262c38c878d1455 0x2ec24d80330aee 0x12dc000831f044a) (w 0x5bc0298691186e 0x6c1cb802302a2 0xe8402486568067 0x126c0178469069a))))) (q (q (q (q (w 0x1a4461b80330176 0x8c00d81511306 0xe5c03d821100a6 0x1260298c1c8067) (w 0x260c05d800f0935 0xe5c019807b02a2 0x14c60e80230036 0xc240178180801f)) (q (w 0x260c03d80bb0936 0x8c00d839702a2 0x3e024800f00a6 0x1140e1812f0d51) (w 0x1a44347852d02c6 0xd941c2838702ba 0xe5c00d82f9029e 0x403b8211011a))) (q (q (w 0x68c2e84033801e 0x181c12383c30e2a 0xefc4708d2f012a 0x4143e488ab198e) (w 0xe5c5f780330046 0x400d815d02f2 0xf2c35940498bf6 0x188c354879f00a7)) (q (w 0x157c1a682ab0e0a 0x1aac04a8b350d22 0x331c1df88e11552 0x6c48c87c91156) (w 0x8441cb85990046 0x1ee0248033001e 0x1c14155805302e1 0x1a443e786a90e4a)))) (q (q (q (w 0x1a3c04a85390026 0x1ed4450830306e6 0x4e00785990046 0x4c029c9830149) (w 0xf2c3598c628027 0x89438282ab0d76 0x14e429d869116e2 0x239c3ea83bb0d1e)) (q (w 0x1ec00981a71162 0x8441cb80230092 0xacc07340138066 0x3e424786d50a96) (w 0x1a4429d834d0a52 0x1f24470868f166a 0x41448c887d0122 0x4c1cb80230036))) (q (q (w 0x1de436a80208067 0x28e454085ed0c5e 0xaf429c853b0f9e 0x1ed46678873135e) (w 0xcc00980530046 0xcfc09d816c8043 0x2dc6c880bf0b36 0x2f241a0840b1826)) (q (w 0xaf432b8691044a 0xc2447387d50776 0x6c0ae80330042 0x23c00983970046) (w 0x126000800f0272 0x7941738c9702f5 0x2cd40408c61010a 0x331c4708d2f0066))))))) (q (q (q (q (q (q (w 0x41448c887d1156 0x1244e08923072e 0xce011801b0026 0x63c08185cb0389) (w 0x28e4540813f0446 0x239c1dd853b069a 0x1a440b783091162 0xcc2fd80210d1e)) (q (w 0x27041cb800f0b32 0x3e01180130092 0x53a009c5fb00be 0x30740074021945e) (w 0xd9426c400f8026 0x408f8b1707aa 0xe5c047800f0036 0xf540618aae8027))) (q (q (w 0x16240cd867b064a 0x1c9c09b8d8d0602 0x152c2f685870aaa 0x4c1d984bd0a52) (w 0xb7c1eb84450422 0x3c1cb83cf0036 0xf442c78d228047 0x155437181371b1a)) (q (w 0x12f4294854b0b0e 0xaf42f680130766 0xf3c011803f071e 0xf5c2228105072e) (w 0x24e2011c00f0036 0xed2019c00f18d2 0xcc1d985570042 0x400d8b59079e)))) (q (q (q (w 0x4241d94021801e 0x56c51b8365000a 0x6142aa81370a66 0xe3c66982bd0bda) (w 0x12e41e78021007e 0x418f802316b2 0x6c00783d7088a 0x25940da81f2800b)) (q (w 0x6c19283d5155e 0x8600282df001e 0x4e452c82e301d9 0x84408380210406) (w 0x14f2010c08f0002 0x11c51b8c1302c2 0x2a042448c3d03ee 0xfc1c78495057a))) (q (q (w 0x1b8c393876b0042 0x17b42a585870a8a 0xecc25e89890532 0x4141cb83cf0026) (w 0x1416f801b07ae 0x2c1c51f4005801e 0xecc2ab86ab06ca 0x145ac83cf0066)) (q (w 0x16047800f0002 0x15407580c90179 0x17a40ae872b1036 0x304c09380708027) (w 0x9141db89390a92 0x135c4ba83d50026 0xf5c1cb83cf0532 0x400d800f000a))))) (q (q (q (q (w 0x30b429783aa8043 0x1c5c61d858b0346 0x161c2a2871f0e4e 0x4c01083b30a96) (w 0x17b414c8975131a 0x41cb83cf09ae 0x1941f683d7020a 0x84400d800f000a)) (q (w 0x1aa432582e08027 0x4141e784d70bda 0x3c032801b07ae 0x17a411485de8043) (w 0x4c010800108d6 0x143a011c0050036 0xb3c16885830d2e 0x11142bb876d0cf6))) (q (q (w 0x6c00283ed07ae 0x4c00783b3097e 0xcc404581288067 0xc8c2f08bdf017e) (w 0xf5405785df0d6e 0x11ac01080230066 0x3c00280010bd2 0x8600980770036)) (q (w 0x1ca44988ad30f71 0x24e41ea82bb0e42 0x334c4ba82e100fe 0xf3c26b81850bda) (w 0x1941f683d7020a 0x84108801b000a 0x8e009800f0972 0x1c840ab8a0703a9)))) (q (q (q (w 0xf2c16786170bf2 0x2594204867b192e 0x15d201fc57708d2 0x1abc1ef84ff0586) (w 0x12e4011803f07aa 0xfb41eb84450002 0x6c007800500ca 0x8e01080130422)) (q (w 0x128c23d828d03e9 0xfe1eb844507fa 0x2bc1808d8d03cd 0x160c112803f0b96) (w 0x305c1ea83cf094e 0x8c1d98033097e 0x111400080130042 0x3c00283ed07ae))) (q (q (w 0xfc468640138036 0xaf42228001063e 0x86007801b07ae 0x841b286b709ad) (w 0x1941eb85fd0bfe 0x4c1c7801b000a 0x320436b4023801e 0x135c2f689bd0756)) (q (w 0xce1f68397079e 0x11e1e784d70831 0x1f74204845b0041 0x12468783d48093) (w 0x13fc35b83650716 0xcc02386af07be 0x194082800109b6 0x3c00d83d7057a)))))) (q (q (q (q (q (w 0x135c2f684328067 0xb440b24047879e 0x13844d181cf06e2 0x11140f689650092) (w 0x120c01983b307da 0x8c1eb8a81092a 0x6c0328013071e 0x992024c00f000a)) (q (w 0xfc01085cb03a6 0x12454784a70b06 0x11c3518397097e 0x2a0424180330766) (w 0xe3c15e8023092a 0x6c1eb81050026 0x3c00283ed00ca 0x237404f890a800b))) (q (q (w 0x34218806c801f 0x36400f80138152 0x6e00082a30246 0xf2c010c43d0169) (w 0x123c3ae8711184e 0x2ec4042846300c2 0x307434982750972 0x26ac000831f0a62)) (q (w 0x3452c801108fa 0x6c2e580010152 0x13042d288a68047 0xf2c0df8751059e) (w 0xaac51b8c270b12 0x21406084630746 0x9d40af8c751762 0x14c425c8c790d1e)))) (q (q (q (w 0x136c00d80231356 0x11d406b83a88037 0x524296827f0d1e 0x41c00980450282) (w 0x2a452c800d0022 0x32c2f685548027 0x2fbc23181850446 0x1a3c5d8862104ea)) (q (w 0x4c29884b918f2 0x3452c801108fa 0x26ac26e80010152 0x33a009c0050036) (w 0x97a011c00101ae 0x14b4022825b00de 0x6c00080230d1e 0x263400381328047))) (q (q (w 0x1ac203875d0e22 0x2fbc2318061091e 0x2ec431080c1069a 0x12e463a8c790d1e) (w 0x26ac00980230a62 0x418f801b09ba 0x402009c5cb000a 0x8200dc0010246)) (q (w 0x1d7438882330916 0x123c0038479184e 0x304231840700c2 0x2141a684d10d1e) (w 0x31d463c800f02be 0x418f84b90a62 0x6c00f400f9356 0x191c007812301b2))))) (q (q (q (q (w 0x3e00985cb0002 0x41c00dc52d04bd 0x2f4c06540218002 0x152c4c486d501f2) (w 0x1a4c5f7811904ea 0x31ec25b89ab0d1e 0xdcc39c80ca8047 0x13745f7868d0a96)) (q (w 0x2b4c34e4033800a 0xd3415582230e3e 0x37403480330d22 0x14c429c80210926) (w 0xf425b8c7b0046 0x26ac00784dd02a2 0x3e10880050026 0x12cc2c9878d0cf5))) (q (q (w 0x1a440b184c900e6 0x2a6c01682110d1e 0xec41f5400f801e 0x123c3ae87110d7a) (w 0x31d4347846300c2 0x13441a7834d004e 0x14c4000831f0d26 0xe5c2e580138972)) (q (w 0x3c03a800f0043 0x8e08080e2801f 0x8c2a481270669 0x172c00980010546) (w 0x114031825e8047 0x954347852d0bc2 0x4067854901ae 0x8e2e580130046)))) (q (q (q (w 0x2a6c47c811311ed 0x26ac0168691069a 0x233c4a28380804f 0x14b454d819513de) (w 0x8c01680050d1e 0xcc01389008067 0xb43478a9b0f96 0x285401340338046)) (q (w 0x4aa013c02311f2 0x9e01980270216 0x25b4113802b0b69 0x239c29c8637099e) (w 0x21a43ba89130776 0xcc01388831216 0x1a441a681631356 0x3c002884f0d1e))) (q (q (w 0x9e0118a9b005a 0xce09e828b1205 0x8c0168c1d004d 0x246458f8912804f) (w 0x243201ec8831216 0xddc1ba895b05a6 0x35e46d5803308ae 0x88c3aa803d0852)) (q (w 0x12cc2c887cb044e 0x27e434781631356 0x8c0168a9b004e 0xc4010800f801e) (w 0x522007c00f072e 0x332c2d8820707ea 0x7a011c1470b6e 0x34ac06c804f0202)))))))) (q (q (q (q (q (w 0x7e2e580130002 0x1d5400381b70875 0x9c43e58223004a 0x23e44808c4d0af2) (w 0x1e0b1802d15d6 0x140778ad31021 0xaac38f813506e6 0x58c5758539069a)) (q (w 0x9601686910b7e 0x148c6d98a6d0d8d 0x16fc29680010b72 0x24ba013c01f001e) (w 0x2e2c2ea403396be 0x152c37286bf1312 0x88c3aa803311b6 0x1ffc07b81cf0f96))) (q (q (w 0x24040038c4d0af2 0x16fc0b18aeb11f2 0x7c016800f0d22 0x21ec07288ce8067) (w 0x6dc367403d90c2 0xf42bc85d912b6 0x14000831f1a9a 0x24c42918437007f)) (q (w 0x89c3b0852d0c8e 0x9c1a682230e5a 0x1a44019853902c6 0xb40078aeb0b7e) (w 0x4345de4047803e 0xdd415986a90756 0x21ec46f80f90a52 0xbb2024c00510c2)))) (q (q (q (w 0x4d4049843b07f2 0x1ffc07783c10796 0x166426480490af2 0x1402680010682) (w 0x88c3aa82270e9e 0x3c2058691069a 0x16fc29c816315d6 0x1442024c02d0d22)) (q (w 0x6e437d80930162 0x4fc5858c4d0782 0x239c489880b0776 0x213c02680491106) (w 0xc7c013834d0446 0xcc29c81630002 0x3c57585bf0d22 0x11c00f802d000a))) (q (q (w 0x2e2c22b824e8067 0x1401e803f0ffe 0x1cb43aa80330386 0xd3411382230ec2) (w 0x2bac32380270a72 0xb434885bf02c6 0x7c2df8531003e 0x4420182f0803f)) (q (w 0x5540a78a59001a 0x9e00780010152 0xce00080d71b69 0x1bc0a28cff0291) (w 0x14b4022820104b6 0xcc348868f0682 0x172c009800f0002 0x24c4092403d803e))))) (q (q (w 0x27e40168019000e 0x14c400785bf003e 0x844013803d0b7e 0x288c60e82ca800f) (w 0x1ebc0d285b317be 0x66101800502aa 0x9e06981fd0581 0xea201ec52d0089)) (q (w 0x19d42248451012e 0x95412f82cb0332 0x1a4c1a0841f0676 0x5746178147007a) (w 0x7c00380190bd2 0xfe000800f004e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523833),(1,2089330849000458258072407478829079),(2,1253497),(3,1144032514194514041),(4,17114734827),(5,7248633929),(6,968376736571383967),(7,15436062841),(8,13825851550),(9,68727597776987),(10,14765211738),(11,734173611150237787),(12,72544072536510741208866937),(13,1058448727641661530),(14,8389484621),(15,139654150987897),(16,140203504148601),(17,596756921818069419368247418970),(18,4746613740602115850438143216386088),(19,1058472918575816867),(20,91812979384361),(21,3210102794783312519188),(22,15704498285),(23,62129319895113),(24,15704498267),(25,1080932638166720602),(26,140203236450487),(27,4649007395823642066974),(28,132506923384922),(29,1144014369434042478),(30,1058448728446967898),(31,76775460276420660706517082),(32,140202162446445),(34,1058466871261904986),(40,13423149193),(43,129206509215834),(44,508967237944975399),(46,314470925933271297691234828292),(49,8744815139666842198179),(51,104465886920727),(58,17114677373),(60,1085496717913579610),(63,222656339492894),(65,69823399114975741431177266),(66,1024029),(67,5152313940969350606445128260706462),(68,1080992561953177711),(71,12416639129),(76,8892371098750474854553),(77,307043284701358272119549689860),(78,279807697548620133610335469572),(79,4685977456161453727831),(80,126457461932231),(81,756674564440596587),(83,127558852616387),(84,12416639145),(85,10404387046520802197534),(89,102266796179507),(91,131957033337000),(92,10403119253),(97,10846928737761728200743),(99,481939040359612461),(100,106663500783765),(102,824246153520554120),(104,65289152424641977356902553),(106,1013428127484199065),(109,71335294254831449698164826),(111,72846304040963889941160045),(112,132506923425882),(116,8892344063957363138713),(123,7181017129),(125,968380584794800279),(127,8892344063958369771673),(131,1058448729051570339),(135,1080992561953210410),(138,72846451614924178414035034),(139,72846525437915524630921382),(142,54833230954618238120407525011547906094),(144,68008866511834724789567636),(147,12685107373),(150,20605305752726222479092222065643847684),(152,13691756731),(155,1747458785141817348),(157,130304477339796),(160,102814874558554),(161,449221575695813872622077860534568731607079),(162,103366643802266),(163,102815008776282),(164,873801142919979098),(165,12215058489),(166,4685864840329158909977),(167,127006345191593),(172,279805581596367378791092420612),(174,1080966725510209626),(179,8523702319),(180,1787979633292369924),(181,968380583385440407),(182,6936804528615503184020),(187,15436021862),(190,91882494640638294527115296),(193,10201530392),(194,8523571231),(200,10805797016),(202,72846082657524706085896282),(206,8892371098751414640823),(214,12027741060702088273955),(221,69825901379663),(224,20605305827016225989555466086323027972),(227,9445746396615687757976),(228,100067035119783),(229,584378731421072507006123483226),(235,13422755909),(243,171522419793768944739134791336856507351044),(245,69825900961833),(248,14362280022),(252,13422755912),(262,819750800968704162),(273,1747438439814627332),(274,508966137359908943),(275,1769956437951479812),(277,1015928),(278,21103746015787356286097354153567526937),(287,1769974031748055044),(291,1769983380348436484),(300,1058459173606678686),(303,1058466871261806682),(305,17114734716),(316,11476992165),(318,15772237997),(328,62129655570479),(329,17046683768),(331,1342104577746755623),(338,12483231802),(347,16107110512),(351,7010591510957722460310),(354,12483231836),(357,13557252186),(370,1751970080948445230),(377,1058466871261880410),(383,12215189561),(384,13422788677),(397,101717040758936),(400,12214796342),(401,13422518292),(402,1144046262183493743),(405,129205703884890),(424,37479504587904174327562244),(428,8486493184586101096538),(430,15704498235),(431,1663173),(447,69825901027375),(448,4612181473767208009818),(455,11275305000),(456,8389361693),(458,139650796044470),(459,2089050),(463,131957301805228),(465,27808319315341636364550148),(473,14362312790),(475,13422788680),(482,927844889882189994),(483,1058449279075770522),(487,17046683772),(490,15436054630),(491,16107143280),(492,10201563160),(497,15704457325),(502,12214829110),(507,15704457322),(510,15704490090),(514,140201558532283),(516,7248601156),(520,76775349875214034392236202),(522,17249059056),(525,8560329699926010437783),(527,9371792768990950310058),(528,8389353531),(529,8523323608043005337753),(530,139654084739192),(535,18777576760562097364144412670617075716),(540,132506654793897),(543,279805581596250284101269159940),(544,960675625517893595250708152324),(545,983045),(546,1015813),(548,129206375243866),(551,129206509461594),(552,129206240960602),(562,123709890863194),(564,62129655570511),(565,16108044397),(567,153825576596613297182540045960594323554308),(569,11275272232),(573,131957099823172),(579,1053968765165731951),(591,1513254010252525640),(593,131957099823140),(599,126452159594566),(605,15704490083),(606,14362312787),(612,8389492819),(614,139650191523903),(619,139650191556671),(620,1144046255069782078),(623,1144046255069847659),(625,2576101250941131395784070798860322),(627,1144042963648610374),(630,16108069021),(635,2576138398814971036839143815856158),(640,1053968765165699183),(654,1035927977906888745),(656,121509659238490),(657,14765604954),(660,8523538511),(666,28110218778400909642924036),(673,873787398823305306),(674,220457316237342),(676,1058469620040958042),(677,8523538463),(678,927846539149631608),(679,224855362748446),(680,837769594302906450),(681,102262970974321),(682,213860246470686),(691,1058460275534512218),(698,17114448059),(703,58830785044530),(707,217708537167902),(710,14647084127631670812676),(717,127558852468899),(730,215509513912350),(735,15704498268),(737,1013430876934635553),(747,15705112696),(753,1013428127148654750),(758,8523751471),(759,62129789820973),(763,1787965338231652356),(768,17113784433),(780,8389353545),(781,129205368479914),(813,745549),(818,855787295844065370),(826,123709890592858),(831,109959216595026),(834,216059605172228),(836,53881908715575),(842,235231579674516340720154148868),(845,1765463285496799278),(861,18777536133840748870547120295097122844),(863,1751970081485447198),(873,38387527320874626991898654),(874,38388006810105460289798148),(887,129207381909594),(891,1058469621383135322),(898,3984839030880432619548),(899,314467903175991386804165246980),(901,1058457524406288474),(908,56629010038829),(917,129758144258138),(919,3219755),(924,279798025736162782765964795908),(926,14499402080404331839506),(927,3219787),(930,50033282228249),(939,8389353540),(950,62129319632943),(969,69826371084375),(976,69826370986057),(983,117658147291287),(991,132507057873052),(999,1024045),(1023,7248633924),(1176,127008694264009),(1180,1835132),(1191,17114292383),(1194,8523595835),(1195,60480320782378),(1205,56630956449871),(1216,8389361723),(1222,8523472958),(1232,69826572509222),(1233,6912786470),(1246,8523595831),(1255,118761685704863),(1264,14832672962),(1274,8389484636),(1276,131957099831356),(1281,69826169856055),(1284,131955422748872),(1290,876621),(1295,69826169856038),(1305,69826572542046),(1307,6174687305),(1310,7584178249),(1323,14832083004),(1324,842274297670394025),(1326,69826169856094),(1327,6174728265),(1331,8523726907),(1335,1085495067505197165),(1340,12818833518),(1342,8523669551),(1344,62129655382057),(1349,17114734817),(1351,2089023),(1367,7382818854),(1394,101553901260615070033190937),(1413,7181320242),(1420,508940846780317737),(1452,17114292407),(1455,132506655056073),(1458,30788271939592),(1463,69825901289551),(1476,68726389317673),(1484,328801260268757017),(1496,6174761028),(1500,60480052076579),(1535,1835128),(1547,69825095983159),(1550,8389492827),(1554,1144046262452748456),(1559,129758144192687),(1560,571987942693027887),(1561,8389492795),(1563,5838970909),(1566,5839134797),(1588,123709488029849),(1596,8389353532),(1602,129205167120559),(1611,6577119251),(1617,69826169856062),(1641,69826572410959),(1650,1044962120633344158),(1708,69826572542026),(1722,1062978718501462174),(1734,5503483933),(1747,17114292399),(1753,127558852632771),(1765,968382783750889624),(1782,8389410893),(1791,1058458075168858268),(1793,252219173265154070),(1795,15905824827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474881 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9c01f801b0d1d 0x172c0098001001e 0x140a580248037 0x8941a686ba804b) (w 0x239c48c88b10056 0x1c14267802510d2 0x52c10885390992 0x58c0038019005a)) (q (w 0x7c00d89f90b7e 0x16fc2988005001e 0x321402240078036 0x4019868f0a5a) (w 0xb2c0b9870a8033 0xf1c12a825f02da 0xf43498341083e 0x17a40ae8c2f028e))) (q (q (w 0x7c00c831b0002 0xe7a00dc007000a 0x2e461784490276 0x1400a80450a46) (w 0x6c347852d0002 0x1400f80190636 0x4e2e58013000e 0x115200cc415038d)) (q (w 0x119c248842b1b66 0x148c00c85711412 0x309400a8191082a 0x16fc296801f000e) (w 0x14c4002800f0026 0x84003c0130b7e 0x1e00383970062 0x3e1b2814f09ad)))) (q (q (q (w 0x8fa009c0071271 0xc8c6c680c1026e 0x141ec84450602 0x138a00cc0070972) (w 0x113407d401b836e 0xf7425484f9092e 0x30c00689a30022 0xb7c0548a59020e)) (q (w 0x702006c2110002 0xb3c0b487190a66 0xc3422283ed09ae 0x7e00283d90cb6) (w 0x86000831f0239 0x172c108800d003d 0x3600080790c8e 0x14b427d84b10b85))) (q (q (w 0x2c426983230222 0x102200fc4b9015a 0xdcc1e587190c12 0x6b400f873d0bee) (w 0x841d9800d071e 0x1dec39487530eba 0x153c2c385b50cf6 0x29f40dd82e500fe)) (q (w 0xc34222831f0aee 0xf3c0c286470b96 0x403c865b0972 0x1c00283d90026) (w 0xfb429a8c30801b 0x84400784390da6 0x28dc0c2830d088a 0x2d7c1808d8d076e))))) (q (q (q (q (w 0x191c1e7809f0766 0xf6400683d50b96 0x403c84b9000a 0x89a00fc0070026) (w 0xf743b085b30052 0x7c1c78b9915ca 0x2d7c1db83011b1a 0x3404f83d50766)) (q (w 0x4c03c84b90cb6 0xf3c22280010c8e 0x1c00283d9061a 0x19c088400d8b96) (w 0x135c02e81a1018a 0x13640f1805906ca 0xc942bb89a10376 0xf5c1e7844507aa))) (q (q (w 0x9f4290833c803f 0x97c33a812704aa 0x960008021804e 0x95402b83c50821) (w 0x24c42a480b7024e 0x68461b83ac804f 0x14f451b84408053 0xa409b8a81187a)) (q (w 0x14a42a585550ece 0xaf401383b3097a 0x17b42228025071e 0x7c00983cf07ae) (w 0x141ec830d001a 0x110200fc001000e 0x16d400c840b0e8a 0x12e4669865b0aaa)))) (q (q (q (w 0xf5c2f6801f030a 0xf641e78445001a 0x50a006c007000a 0x287c24380c30afe) (w 0x139c34d873f1406 0x328c0c6807f0e52 0x6ec1fe816714ba 0x3425d83cf07aa)) (q (w 0x144c269401f800e 0x1a1406284f712ae 0x3dc5dc8695052e 0x1a6c0c6872f003e) (w 0x287c0dd8a5d1946 0xc7c1ea84e7090e 0x285425d84450002 0xf6400683fd02ce))) (q (q (w 0x7e00383cf000a 0x67c0c58e030259 0x6840be4025888a 0x942aa87370446) (w 0x3c4c686ab018e 0x1114000831f0422 0x59c50a84bb061a 0x141ec800d07fa)) (q (w 0x3e00f8007079e 0xecc1168931076d 0xddc2a586a90d56 0xf6418683cf030a) (w 0xe3c009801f000a 0x164a012c007001e 0xa4158821914de 0x16dc49884b10766)))))) (q (q (q (q (q (w 0xc345b28043076e 0x7c00684bb07b2 0x3c003838f0026 0xeda014c0050c8e) (w 0x1e8426b83b3033a 0x155435386a90abe 0x341fe81670d7e 0x4c00f8007079e)) (q (w 0x88a009c647004a 0xe3c07b80130052 0x28542228647001e 0x3e003800d07fa) (w 0x356451985ef0035 0x128c26f847b021e 0xff40b3800f07ae 0x418f83cf001a))) (q (q (w 0x1c131800d800e 0xd440b183a2801f 0x1c6439c8c97059e 0x1adc5ac836507da) (w 0x4222831f00fa 0x141ec865b0972 0x2aa009c577072e 0xdc21f87110a66)) (q (w 0x1041f6401b8a8a 0x56200fc2910eda 0x6c00c805b0816 0x418f85550b6a) (w 0x136c1cb86a3088a 0x3400783d7003e 0x10bc28c4019800e 0x122c24281ed192e)))) (q (q (q (w 0x1042578aaf07da 0x111400c84690c56 0x12e42bb867b0026 0x3c1eb83d5072e) (w 0x1d1200cc007001a 0x18b40ac401b8972 0xecc4b5802f013a 0x6c22280190026)) (q (w 0xe5c25c85770cf6 0xf5c00283d907aa 0x4e003800d001e 0xd94041809b0e71) (w 0xfb46d386b70022 0x111418f8035129e 0x66000800507b2 0x11141a88a8f0e71))) (q (q (w 0x2d641f6401f87ae 0xecc00f85ff03ce 0x1a8c222831f0032 0x4c00085cb0036) (w 0x141ec83970cb6 0x1c006800f07ae 0x4c23e85748027 0x127a009c00d0002)) (q (w 0x9ac32886570c4a 0x1634168846f0ec6 0x28f458583ed0372 0x2d6423584a308f6) (w 0xc7c00d801307fa 0xf5c25c84450002 0x141ec865b001e 0xc340068397000e))))) (q (q (q (q (w 0x6002800707b2 0xcec19c81411bfd 0x152c35f40058262 0x36000822a800f) (w 0xfda007c0010885 0x4e000800d13ea 0x299a00cc0010cfd 0x6e00082930a02)) (q (w 0x148a00fc00117fd 0x10d41dc835f13c2 0x12c42e080ff0096 0xa627f8358804b) (w 0xa4015c52d0589 0xd1c27f8c79004a 0x4006801f054a 0x15dc00184e8804b))) (q (q (w 0xf945b789550ac2 0x84416f80e903f2 0x154400084b7020a 0x15dc01281f1096e) (w 0x7c14982a502ee 0x108415240038002 0x72a012c00d0002 0x45461989810bd2)) (q (w 0x7c01282a50036 0xa4a014c001001a 0x150a016c00112aa 0xbe0548197057e) (w 0xbc00881ff05ed 0x148c00a84510f5e 0x401580a90dde 0x94152801b0052)))) (q (q (q (w 0x65200dc0010006 0x372a017c0010056 0xac29180150142 0x6c012801f005e) (w 0x7c2001c0010006 0x6c19080030d12 0x415281770aee 0x15842af85b48007)) (q (w 0x2e2429d8227005a 0xa4c6f681f103d6 0x3400781770aee 0x415282c50002) (w 0xa94014851c8037 0x96000800308e6 0x94001801b08e5 0x21412340038002))) (q (q (w 0x16d460e800f001a 0xf8c28083808037 0x15dc149807907ee 0x400f800302ee) (w 0x12e400c4025801a 0x178a00cc00d0a62 0x13ec05489cf14b2 0xae1c8800c8053)) (q (w 0x156c1bf801b0019 0xa419089bd0aba 0x5dc00082930032 0x4012801f0006) (w 0x2e2401587068033 0x15dc2988ded03d6 0x64239800f001a 0x40bb8293004a))))))) (q (q (q (q (q (w 0x151438880aa8033 0x5dc31e863f0a96 0x155c2988003063e 0x640f88293004a) (w 0x943c98001001a 0x400c81f10526 0x2403a800c8007 0x2621c80038006)) (q (w 0x35d412c8395022d 0x1ffa00cc39700f2 0x16a400c83f707c6 0x3cc20d816b01aa) (w 0x13bc27984030802 0x2d7c63484ff03ae 0x66000801f0006 0x33940d480a701a1))) (q (q (w 0x16dc283808f0b36 0x30cc152401b8006 0x96000800d00f2 0x414980070075) (w 0x1c3e78222800f 0x14e429d800f001a 0x340f88397000f 0x941fb80130002)) (q (w 0xc04c80df0036 0x340008019003e 0x82439580c88037 0x33409082f70f7e) (w 0x108c04380f10352 0x10e403c80e100a2 0x175c001808f072e 0x400c801b003e)))) (q (q (q (w 0xfdc00380128037 0x4e0008007801a 0xa941a380b3064d 0x1782012c00d0002) (w 0xa9401282431c0e 0x6c266801300f2 0x7c1cb801903e2 0x52009c001001a)) (q (w 0x17a42f080db14ae 0x3401c8449089e 0x1e415283471866 0x2a00ac001001a) (w 0x7e400a83f707c6 0x400f80031262 0x5600a801e8017 0x4200cc35d0019))) (q (q (w 0x199413c80230416 0xd0423e83c50676 0x1f3c348801d0daa 0x6415283e307ee) (w 0xa4c0018009002a 0x340078365072e 0x1afc35440098002 0x21400e82228023)) (q (w 0x44006800f0f9e 0x152c00a83f70012 0xe5c149800b03e2 0x400a85d70002) (w 0xa9403c80068013 0xe5c149801f029a 0x60c00483210296 0x400581f10026))))) (q (q (q (q (w 0x75c0068757000f 0xc21c8bff01be 0x32004c00d0002 0x260048007183a) (w 0x14c45af81d71761 0x340008003000e 0xc60b81f08007 0x2419080070526)) (q (w 0xe00f8a8b0002 0x1e0018001056d 0x1c00086010849 0x1a004c003001a) (w 0x2e000800d0aa6 0x3e00385fb0019 0x2ffa008c0570ded 0x2c00480010042))) (q (q (w 0x3e0078c1c8027 0x186a009c00d0026 0x16002846505e6 0x15341fc84a50acd) (w 0xe7a00ac0010012 0x179c0a4844900c6 0x30bc12d81450656 0x19d412f40198006)) (q (w 0x6420f825504ba 0x5417f8b190682 0x11cc00f800506ca 0x4003800b0026) (w 0x1c00685fb183a 0x2c641a08018802b 0x442a682ff008a 0x7c41b28a5f0a5a)))) (q (q (q (w 0x11cc00f8027000a 0x540fc800b0026 0xc0048001000e 0x5430c81f8800b) (w 0x160068001000a 0x13b400b40118d6e 0x72410685e1067a 0xd041c6838b072e)) (q (w 0x2c1c482ff1632 0x4c239801106ca 0x1c0008003000a 0x16b41fc80b6802b) (w 0x4420280150b66 0xc00980050016 0x41fb40058012 0x29e40a7400b800a))) (q (q (w 0x2400082930112 0xa4c05180050006 0x1e000800b000e 0x1c14980890075) (w 0xe5c00080050006 0x4007800c8003 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h32 h42 h44 h48 h50 h52 h58 h59 h61 h64 h111 h114 h119 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3969,(R u1 Z6 1),(R u1 Z6 1)⟩,Z931,Z1786,Z2767⟩,⟨⟨(R u71 Z301 71),Z4046,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z522,(R Z4146 u48 48),Z522,Z522⟩,(R u32 Z1381 32),Z2257,Z3415⟩,⟨(R u7 Z695 7),Z1553,(R u57 Z2502 57),Z3820⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3985,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z977 u52 52) u148 148),Z1834,Z2807⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4067,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R Z2035 u48 48),(R Z3208 u125 125)⟩,⟨Z574,Z1429,Z2311,Z3495⟩,⟨(R u32 Z751 32),(R u32 Z1598 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z1880,Z2829⟩,⟨⟨(R u42 Z425 42),Z4087,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1190,(R u57 Z2078 57),Z3298⟩,⟨Z616,Z1481,Z2358,Z3557⟩,⟨(R u1 Z809 1),Z1693,Z2692,Z3927⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4027,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),(R u6 Z1923 6),Z2901⟩,⟨⟨Z490,Z4128,Z490,Z490⟩,Z1336,Z2185,Z3352⟩,⟨(R u6 Z651 6),(R Z1531 u96 96),Z2401,Z3690⟩,⟨(R Z897 u114 114),Z1751,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3973,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z939,Z1798,Z2777⟩,⟨⟨(R u71 Z309 71),(R Z4051 u26 26),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),(R u7 Z1974 7),(R Z3103 u123 123)⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R u32 Z1392 32),(R Z2270 u106 106),Z3427⟩,⟨(R u7 Z703 7),Z1573,(R u50 Z2547 50),Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3991,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z982,Z1841,Z2811⟩,⟨⟨(R u1 Z370 1),Z4072,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),Z2045,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z578,(R (R Z1451 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),Z3505⟩,⟨Z772,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2630,Z3909⟩⟩,⟨⟨⟨Z164,Z4012,Z164,Z164⟩,(R Z1027 u5 5),Z1886,Z2862⟩,⟨⟨Z450,Z4104,Z450,Z450⟩,(R Z1210 u96 96),(R u42 Z2122 42),(R Z3313 u96 96)⟩,⟨Z625,Z1490,Z2369,Z3611⟩,⟨(R u65 Z830 65),(R u50 Z1699 50),(R Z2699 u114 114),Z3931⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4031,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1065 6),(R u70 Z1938 70),Z2905⟩,⟨⟨Z500,(R Z4132 u48 48),Z500,Z500⟩,(R (R Z1347 u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3373⟩,⟨(R u70 Z664 70),(R u32 Z1536 32),Z2473,Z3743⟩,⟨Z903,Z1760,Z2753,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3977,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2787⟩,⟨⟨(R u71 Z313 71),(R Z4057 u26 26),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u71 Z1988 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4160,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1403,Z2277,Z3446⟩,⟨(R u71 Z714 71),Z1579,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z990,Z1849,Z2815⟩,⟨⟨(R u1 Z382 1),Z4076,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,Z2054,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨Z599,Z1456,(R u42 Z2335 42),Z3521⟩,⟨(R Z790 u96 96),(R u1 Z1647 1),(R (R Z2645 u119 119) u123 123),Z3915⟩⟩,⟨⟨⟨Z190,(R Z4016 u26 26),Z190,Z190⟩,Z1035,Z1895,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z472 u106 106),Z4109,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1232 57),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3319⟩,⟨(R u6 Z635 6),(R Z1506 u26 26),(R Z2380 u106 106),Z3645⟩,⟨(R u50 Z852 50),(R u50 (R u42 Z1707 42) 50),Z2706,Z3935⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4036,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),(R u70 Z1946 70),(R Z2909 u119 119)⟩,⟨⟨Z506,Z4137,Z506,Z506⟩,Z1365,(R (R Z2218 u105 105) u111 111),Z3380⟩,⟨(R u70 Z674 70),(R u32 Z1540 32),(R Z2484 u111 111),Z3752⟩,⟨Z916,Z1772,(R u50 Z2758 50),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,Z1828,(R Z2800 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4061 u26 26),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),Z2011,(R u122 Z3195 122)⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,Z1415,(R (R Z2297 u61 61) u173 173),Z3475⟩,⟨(R u71 Z729 71),(R Z1584 u96 96),Z2594,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,Z1863,Z2820⟩,⟨⟨(R u65 Z399 65),(R Z4082 u48 48),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1176,(R u57 (R u42 Z2070 42) 57),Z3292⟩,⟨Z609,(R (R Z1476 u89 89) u125 125),(R u42 Z2346 42),Z3546⟩,⟨(R u1 Z800 1),(R u65 Z1670 65),Z2680,Z3921⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4022,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1043,(R u6 Z1915 6),Z2896⟩,⟨⟨Z480,Z4123,Z480,Z480⟩,(R u122 Z1313 122),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3325⟩,⟨(R u6 Z644 6),Z1517,Z2395,Z3665⟩,⟨Z873,(R (R Z1744 u106 106) u114 114),(R (R Z2725 u61 61) u181 181),Z3940⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4042,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1089 70),(R u70 Z1951 70),(R u57 Z2928 57)⟩,⟨⟨Z513,(R Z4142 u48 48),Z513,Z513⟩,(R Z1373 u123 123),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3386⟩,⟨Z686,Z1547,(R u57 (R u50 Z2493 50) 57),Z3757⟩,⟨Z925,Z1778,Z2762,(R Z3963 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3970,(R u1 Z15 1),(R u1 Z15 1)⟩,Z933,Z1789,Z2768⟩,⟨⟨(R u71 Z302 71),Z4047,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),(R u7 Z1968 7),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨Z526,Z4153,Z526,Z526⟩,(R u32 Z1382 32),Z2258,Z3417⟩,⟨(R u7 Z697 7),Z1560,(R u57 Z2503 57),Z3821⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3986,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z978,Z1835,Z2808⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4068,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),(R Z2037 u48 48),Z3211⟩,⟨Z575,Z1433,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3498⟩,⟨(R Z761 u48 48),(R u32 Z1601 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨Z161,Z4009,Z161,Z161⟩,Z1004,Z1881,Z2830⟩,⟨⟨(R u42 Z428 42),Z4088,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1193,(R u57 Z2080 57),Z3304⟩,⟨Z618,(R u32 Z1483 32),Z2359,Z3559⟩,⟨(R Z814 u145 145),(R u42 Z1695 42),(R Z2694 u114 114),Z3928⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4028,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,(R u6 Z1924 6),Z2902⟩,⟨⟨Z493,Z4129,Z493,Z493⟩,(R (R Z1344 u59 59) u155 155),Z2188,Z3353⟩,⟨(R u6 Z653 6),(R Z1533 u96 96),(R Z2404 u48 48),Z3691⟩,⟨Z898,Z1752,(R (R Z2750 u119 119) u125 125),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3974,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,Z1799,Z2781⟩,⟨⟨(R u71 Z310 71),(R Z4053 u26 26),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1105,(R u7 Z1976 7),Z3158⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,(R u32 Z1393 32),(R Z2273 u106 106),Z3441⟩,⟨(R u7 Z704 7),Z1575,(R u50 Z2548 50),Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3992,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z983,Z1842,Z2812⟩,⟨⟨(R u1 Z373 1),Z4073,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),Z2048,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z579,(R (R Z1452 u61 61) u157 157),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3506⟩,⟨Z778,(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨Z187,Z4013,Z187,Z187⟩,(R Z1028 u5 5),Z1889,Z2863⟩,⟨⟨Z453,(R Z4105 u48 48),Z453,Z453⟩,(R Z1213 u96 96),(R u42 Z2124 42),(R Z3316 u96 96)⟩,⟨(R Z627 u69 69),Z1491,Z2371,Z3613⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 (R u42 Z1701 42) 50),Z2700,Z3932⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4032 u26 26),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R Z2906 u119 119)⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u70 Z667 70),(R u32 Z1537 32),Z2475,Z3746⟩,⟨Z905,Z1763,(R u50 Z2754 50),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4058 u26 26),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),(R u71 Z1991 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4161,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1404,Z2278,Z3469⟩,⟨(R u71 Z720 71),(R Z1581 u96 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3999 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,Z1850,Z2817⟩,⟨⟨(R u1 Z383 1),Z4078,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1168 32),Z2059,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R Z601 u5 5),Z1457,(R u42 Z2336 42),Z3522⟩,⟨Z792,(R u1 Z1653 1),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4017,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,(R Z1900 u69 69),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z474,Z4110,Z474,Z474⟩,(R u57 Z1234 57),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3320⟩,⟨(R u6 Z638 6),Z1512,(R Z2381 u106 106),Z3651⟩,⟨(R u50 Z858 50),(R u50 (R u42 Z1710 42) 50),Z2713,Z3936⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4038,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1076 6),(R u70 Z1947 70),(R Z2910 u119 119)⟩,⟨⟨Z507,Z4138,Z507,Z507⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3382⟩,⟨(R u70 Z677 70),(R u32 Z1541 32),(R Z2485 u111 111),Z3753⟩,⟨Z919,Z1774,(R u50 Z2759 50),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3982,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z973 u52 52) u148 148),Z1830,(R Z2801 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4062 u26 26),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),Z2017,(R u122 Z3196 122)⟩,⟨⟨Z560,Z4165,Z560,Z560⟩,(R Z1426 u96 96),(R (R Z2299 u61 61) u173 173),Z3488⟩,⟨(R Z735 u111 111),(R Z1585 u96 96),Z2606,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R Z1874 u5 5),Z2821⟩,⟨⟨(R u65 Z405 65),Z4084,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1178 32),(R u57 (R u42 Z2072 42) 57),Z3293⟩,⟨Z610,(R (R Z1477 u89 89) u125 125),(R u42 Z2348 42),Z3550⟩,⟨(R u1 Z802 1),(R u65 Z1673 65),Z2681,Z3922⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4023,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,(R u6 Z1918 6),Z2897⟩,⟨⟨Z481,(R Z4124 u48 48),Z481,Z481⟩,(R u122 Z1315 122),Z2170,Z3327⟩,⟨(R u6 Z647 6),(R Z1528 u96 96),Z2396,Z3668⟩,⟨Z876,(R (R Z1745 u106 106) u114 114),(R (R Z2726 u61 61) u181 181),Z3941⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4043,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1952,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z516,(R Z4143 u48 48),Z516,Z516⟩,(R (R Z1374 u89 89) u123 123),Z2254,Z3388⟩,⟨(R u7 Z688 7),Z1549,(R u57 (R u50 Z2496 50) 57),Z3810⟩,⟨Z926,Z1780,(R u50 Z2764 50),(R Z3964 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3971,(R u1 Z16 1),(R u1 Z16 1)⟩,Z935,Z1794,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z303 71),(R Z4048 u26 26),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),(R u7 Z1971 7),Z3052⟩,⟨⟨Z527,Z4154,Z527,Z527⟩,Z1384,Z2266,Z3422⟩,⟨(R u7 Z700 7),Z1571,(R u57 Z2505 57),Z3823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3987,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z980,Z1837,Z2809⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4069 u48 48),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),Z2042,Z3231⟩,⟨Z576,(R Z1449 u157 157),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3500⟩,⟨Z766,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3907 u26 26)⟩⟩,⟨⟨⟨Z162,Z4010,Z162,Z162⟩,Z1019,Z1883,Z2832⟩,⟨⟨(R u42 Z434 42),Z4089,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1196,(R u57 Z2081 57),Z3307⟩,⟨Z619,(R u32 Z1484 32),Z2363,Z3560⟩,⟨(R u65 Z821 65),(R u50 Z1696 50),(R Z2695 u114 114),Z3929⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4029,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),(R u6 Z1925 6),Z2903⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,(R (R Z1345 u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359⟩,⟨(R Z656 u142 142),Z1534,(R Z2406 u48 48),Z3696⟩,⟨Z900,Z1754,(R (R Z2751 u113 113) u125 125),(R Z3947 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3975,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,Z1800,Z2782⟩,⟨⟨(R u71 Z311 71),(R Z4054 u26 26),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u7 Z1977 7),Z3178⟩,⟨⟨Z538,Z4158,Z538,Z538⟩,(R u32 Z1394 32),(R Z2275 u106 106),Z3443⟩,⟨(R u7 Z706 7),Z1576,(R u50 Z2551 50),Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3995,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,Z1847,Z2813⟩,⟨⟨(R u1 Z376 1),Z4074,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),Z2049,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z580,(R (R Z1453 u61 61) u157 157),Z2329,Z3517⟩,⟨(R Z786 u96 96),(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨Z188,Z4014,Z188,Z188⟩,Z1032,Z1890,Z2869⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u57 Z1229 57),(R u42 Z2126 42),Z3317⟩,⟨(R Z628 u69 69),(R u32 Z1496 32),(R Z2376 u106 106),Z3642⟩,⟨Z845,(R u42 Z1704 42),Z2703,Z3933⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4033,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),(R u70 Z1941 70),(R Z2907 u119 119)⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,Z1354,Z2205,Z3376⟩,⟨(R u70 Z668 70),(R u32 Z1538 32),(R Z2482 u111 111),Z3749⟩,⟨Z907,Z1768,Z2755,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3979,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2793⟩,⟨⟨Z315,(R Z4059 u26 26),Z315,Z315⟩,(R u7 Z1120 7),(R u71 Z1997 71),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4162,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1405,Z2280,Z3470⟩,⟨(R u71 Z723 71),(R Z1582 u96 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4000 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z993,Z1851,Z2818⟩,⟨⟨(R u1 Z385 1),Z4080,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1172 32),Z2060,(R (R (R Z3261 u111 111) u119 119) u125 125)⟩,⟨(R Z602 u5 5),Z1462,Z2337,Z3524⟩,⟨(R u1 Z795 1),(R u1 Z1655 1),Z2678,Z3919⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4018,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,(R Z1901 u69 69),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z477,Z4111,Z477,Z477⟩,(R u57 Z1235 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3321⟩,⟨(R u6 Z641 6),Z1513,Z2393,Z3661⟩,⟨(R Z866 u26 26),(R Z1742 u114 114),(R (R Z2721 u61 61) u181 181),Z3937⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4039,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1077 6),(R u70 Z1949 70),(R u57 Z2926 57)⟩,⟨⟨Z510,Z4139,Z510,Z510⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3384⟩,⟨(R u70 Z679 70),(R u32 Z1543 32),(R Z2486 u111 111),Z3754⟩,⟨Z921,Z1775,(R u50 Z2760 50),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3983 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z975 u52 52) u148 148),Z1831,(R Z2804 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4063,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),Z2023,Z3198⟩,⟨⟨Z563,Z4166,Z563,Z563⟩,(R Z1427 u96 96),(R (R Z2301 u61 61) u173 173),Z3489⟩,⟨Z739,(R u32 Z1589 32),Z2607,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R Z1875 u5 5),Z2823⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4085,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1181 32),(R u57 (R u42 Z2074 42) 57),Z3295⟩,⟨Z612,(R (R Z1479 u89 89) u125 125),(R Z2353 u48 48),Z3553⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),Z2683,(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4024 u48 48),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,(R u6 Z1920 6),Z2898⟩,⟨⟨Z484,Z4126,Z484,Z484⟩,(R Z1316 u89 89),Z2181,Z3328⟩,⟨(R u6 Z648 6),(R Z1529 u96 96),Z2398,Z3670⟩,⟨Z882,Z1746,Z2736,Z3942⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4044,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1093 70),Z1958,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z519,(R Z4144 u48 48),Z519,Z519⟩,Z1375,Z2255,Z3390⟩,⟨(R u7 Z691 7),Z1550,(R u57 (R u50 Z2497 50) 57),Z3817⟩,⟨Z928,Z1783,(R u50 Z2765 50),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3972,(R u1 Z17 1),(R u1 Z17 1)⟩,Z937,Z1795,(R u50 Z2771 50)⟩,⟨⟨(R u71 Z308 71),(R Z4049 u26 26),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),(R u7 Z1973 7),(R u122 Z3091 122)⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,Z1385,Z2267,Z3425⟩,⟨(R u7 Z701 7),Z1572,(R u57 Z2506 57),Z3824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3988,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,Z1839,Z2810⟩,⟨⟨Z368,Z4071,Z368,Z368⟩,(R u71 Z1144 71),Z2043,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z577,(R (R Z1450 u61 61) u157 157),(R (R Z2326 u111 111) u125 125),Z3501⟩,⟨Z769,(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3908 u26 26)⟩⟩,⟨⟨⟨Z163,Z4011,Z163,Z163⟩,(R Z1025 u5 5),Z1884,Z2859⟩,⟨⟨(R Z442 u26 26),Z4103,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1202,(R u57 Z2083 57),(R Z3312 u96 96)⟩,⟨Z622,(R u32 Z1485 32),Z2365,Z3602⟩,⟨(R u65 Z824 65),(R u42 Z1698 42),(R Z2697 u114 114),Z3930⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4030,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1063 6),(R u70 Z1935 70),Z2904⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,(R (R Z1346 u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3372⟩,⟨(R u70 Z661 70),(R u32 Z1535 32),(R Z2407 u48 48),Z3742⟩,⟨Z902,Z1758,(R (R (R Z2752 u113 113) u119 119) u125 125),(R Z3948 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,Z1812,Z2783⟩,⟨⟨(R u71 Z312 71),(R (R Z4055 u26 26) u48 48),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u7 Z1978 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,Z1395,Z2276,Z3445⟩,⟨(R Z709 u143 143),Z1578,(R u50 Z2560 50),Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3996,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z989,Z1848,Z2814⟩,⟨⟨(R u1 Z379 1),Z4075,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1158 u119 119),Z2051,(R (R (R (R Z3258 u111 111) u119 119) u123 123) u125 125)⟩,⟨Z590,(R (R Z1454 u61 61) u157 157),(R u42 Z2334 42),Z3519⟩,⟨(R Z789 u96 96),(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),Z3912⟩⟩,⟨⟨⟨Z189,Z4015,Z189,Z189⟩,Z1034,Z1892,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z469 u106 106),Z4108,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1231 57),(R u42 Z2135 42),Z3318⟩,⟨Z633,(R u32 Z1497 32),(R Z2378 u106 106),Z3644⟩,⟨(R u50 Z849 50),(R u50 Z1705 50),Z2704,Z3934⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4034,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),(R u70 Z1944 70),(R Z2908 u119 119)⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,Z1356,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3378⟩,⟨(R u70 Z673 70),(R u32 Z1539 32),(R Z2483 u111 111),Z3750⟩,⟨Z913,Z1769,Z2757,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2794⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4060 u26 26),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),(R (R Z2005 u111 111) u119 119),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4163,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1409,Z2289,Z3472⟩,⟨(R u71 Z726 71),(R Z1583 u96 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4003,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z995,Z1852,Z2819⟩,⟨⟨(R u65 Z396 65),Z4081,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1174 32),(R u57 (R u42 Z2067 42) 57),(R (R (R (R Z3263 u111 111) u119 119) u123 123) u125 125)⟩,⟨(R Z605 u5 5),Z1468,Z2339,Z3545⟩,⟨(R u1 Z798 1),(R Z1661 u161 161),Z2679,Z3920⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4020,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,(R u6 Z1912 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,(R Z1237 u26 26),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3323⟩,⟨(R u6 Z642 6),Z1516,Z2394,Z3663⟩,⟨Z872,(R (R Z1743 u106 106) u114 114),(R (R Z2722 u61 61) u181 181),Z3938⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4040 u48 48),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),(R u70 Z1950 70),(R u57 Z2927 57)⟩,⟨⟨Z512,(R Z4141 u48 48),Z512,Z512⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2221 u111 111) u123 123),Z3385⟩,⟨Z682,(R u32 Z1544 32),(R u57 (R u50 Z2490 50) 57),Z3756⟩,⟨Z924,Z1777,Z2761,Z3962⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3984 u26 26),Z35,Z35⟩,(R (R Z976 u52 52) u148 148),Z1833,(R Z2805 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4065,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R Z2033 u48 48),(R u122 Z3201 122)⟩,⟨⟨Z569,Z4167,Z569,Z569⟩,Z1428,(R (R Z2302 u61 61) u173 173),Z3491⟩,⟨(R u32 Z745 32),(R u32 Z1592 32),Z2613,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R Z1876 u5 5),Z2824⟩,⟨⟨Z421,Z4086,Z421,Z421⟩,Z1186,(R u57 Z2076 57),Z3296⟩,⟨Z613,(R (R Z1480 u89 89) u125 125),Z2357,Z3555⟩,⟨(R u1 Z806 1),(R (R Z1687 u105 105) u113 113),Z2690,(R Z3924 u48 48)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4026,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),(R u6 Z1921 6),Z2900⟩,⟨⟨Z487,Z4127,Z487,Z487⟩,Z1322,Z2183,Z3351⟩,⟨(R u6 Z650 6),(R Z1530 u96 96),Z2399,Z3689⟩,⟨(R Z894 u114 114),Z1749,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4045,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),(R u7 Z1965 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z521,(R Z4145 u48 48),Z521,Z521⟩,(R u32 Z1380 32),Z2256,Z3412⟩,⟨(R u7 Z694 7),Z1552,(R u57 Z2499 57),Z3818⟩,⟨Z929,Z1784,(R u50 Z2766 50),Z3968⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
