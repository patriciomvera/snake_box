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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14630821978) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 112163609419908) (lf 136905372803273)) (node (node (lf 385055) (lf 15704662122) (lf 385055) (lf 385055)) (lf 15906218155) (lf 120410416439491) (lf 69826438324271)) (node (node (lf 6715326495144419672198) (lf 119861129461846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 6107586627) (lf 8523726910)) (node (lf 2214846487) (lf 139100906021021) (lf 139103053766861) (lf 3162411))) (node (node (node (lf 73733) (lf 1187847) (lf 73733) (lf 73733)) (lf 128104447402149) (lf 127007083520195) (lf 486447590205374506)) (node (node (lf 401425) (lf 126454038577176) (lf 401425) (lf 401425)) (lf 4228243495) (lf 14027432139) (lf 132507057856721)) (node (node (lf 119309428072601) (lf 15705309290) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136281) (lf 47834259308566) (lf 141304224686305)) (node (lf 1318945) (lf 69823216705583) (lf 123709890961617) (lf 3244363))) (node (node (node (lf 1630343) (lf 1835143) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 40136872591368) (lf 8389533805)) (node (node (lf 84672462880915) (lf 138549740404776) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 6375989323) (lf 2064632)) (node (node (lf 120407194837147) (lf 139654083887216) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 1117015867454570648) (lf 3178761)) (node (lf 3615787041520735256611) (lf 4228358177) (lf 7181492323) (lf 3195245))) (node (node (node (lf 630829) (lf 11275477032) (lf 630829) (lf 630829)) (lf 1053937981860438178) (lf 7969930299079227113608) (lf 1135039063399415980)) (node (node (lf 47832447000599) (lf 15033909306) (lf 47832447000599) (lf 47832447000599)) (lf 3422855189) (lf 132505178595529) (lf 68726725247036)) (node (lf 4093878293) (lf 104466155389082) (lf 14765744282) (lf 3211543)) (node (lf 94569074278532) (lf 13624713411) (lf 60480052543558) (lf 1187845)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436128358) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 47834058006599) (lf 1117024664621465800)) (node (node (lf 1433745) (lf 16644186232) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 981897982156300482) (lf 110621361578709332567638062)) (node (node (lf 18143619768341) (lf 131955757547606) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 5570600981) (lf 2097407)) (node (lf 6375596059) (lf 138551150084252) (lf 1008927827197264028) (lf 3309867))) (node (node (node (lf 1122437) (lf 10201653272) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 118211393151171) (lf 15839617194)) (node (node (lf 1450129) (lf 138548666662936) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 14027432133) (lf 141303419117745)) (node (node (lf 7969822186296669536392) (lf 17047486590) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639529) (lf 118761685827734) (lf 1157564758855909600)) (node (lf 123705863954589) (lf 105015911309471) (lf 141302345441489) (lf 3211601))) (node (node (node (lf 79791760605864921497911300) (lf 15704580202) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 119311039013063) (lf 68727060930605)) (node (node (lf 172051) (lf 117659958689846) (lf 172051) (lf 172051)) (lf 1080961229026328720) (lf 7449862223) (lf 17249018041)) (node (lf 102815008776339) (lf 279256166205636650) (lf 52233044189267) (lf 3195149)) (node (lf 1351717) (lf 34088887451696) (lf 7315677221) (lf 3162479))) (node (node (node (lf 1679505) (lf 12483436602) (lf 1679505) (lf 1679505)) (lf 3020251173) (lf 8560262142083443753096) (lf 69826572574827)) (node (node (lf 47832447049751) (lf 136351925076026) (lf 47832447049751) (lf 47832447049751)) (lf 30789681315860) (lf 132506252353741) (lf 17249050845)) (node (lf 10537361557) (lf 4094124061) (lf 1810525) (lf 3195163)) (node (lf 56627600613411) (lf 4899512387) (lf 128108608413863) (lf 10201636888)))) (node (node (node (node (lf 1204359) (lf 16107217008) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 56630687883331) (lf 1925227)) (node (node (lf 1695879) (lf 17046839422) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 6241755211) (lf 62129856946225)) (node (node (lf 252215324504653832) (lf 15034171482) (lf 252215324504653832) (lf 252215324504653832)) (lf 466999) (lf 5503483924) (lf 2089150)) (node (lf 3468267126628559306774) (lf 4228341791) (lf 69825364451415) (lf 3309873))) (node (node (node (lf 1105927) (lf 12482723847) (lf 1105927) (lf 1105927)) (lf 101716705222793) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 15906480325) (lf 1153054011597390000)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 123709622509721) (lf 3195139)) (node (lf 1008894837821505680) (lf 140200551833775) (lf 1153045214430691488) (lf 3342685))) (node (node (node (lf 7379454313395251101828) (lf 16644104312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 119310502125705) (lf 139104396091627)) (node (node (lf 237589) (lf 128655075131446) (lf 237589) (lf 237589)) (lf 417811) (lf 114363102478534) (lf 141303956185305)) (node (lf 837756402579759250) (lf 279255615845777434) (lf 52232909905947) (lf 3326221)) (node (lf 303139) (lf 32989107322912) (lf 7248560164) (lf 3342703))) (node (node (node (lf 1417373) (lf 14362484822) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 12175256455500821782594) (lf 62129856897103)) (node (node (lf 100615582834835) (lf 119860189937736) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 8855446076609906966672) (lf 141304224522429)) (node (lf 12684894365) (lf 68723570860077) (lf 68725718605901) (lf 3211553)) (node (lf 56628540137507) (lf 565315) (lf 127558852591782) (lf 12214902838)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 252227970163589156) (lf 98531217821735768226848774) (lf 61030076801099)) (node (node (lf 927837191354318982) (lf 109961363914776) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 7315529805) (lf 508967238280806448)) (node (node (lf 119307817394327) (lf 136354072559706) (lf 119307817394327) (lf 119307817394327)) (lf 3825655849) (lf 52232641470535) (lf 141304358969585)) (node (lf 10671579287) (lf 8523341879) (lf 69825364418639) (lf 3227975))) (node (node (node (lf 581639) (lf 14362001415) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 8486466157489704943750) (lf 8389501035)) (node (node (lf 5570224147) (lf 126455112319016) (lf 5570224147) (lf 5570224147)) (lf 7583703087) (lf 5436465223) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 138554169589866) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 136904298930377) (lf 3260675)) (node (lf 3422855203) (lf 1144019321196298398) (lf 843875) (lf 3277151))) (node (node (node (lf 237573) (lf 17046757502) (lf 237573) (lf 237573)) (lf 129204361715875) (lf 128106595131529) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 62127843418185) (lf 68726792364093)) (node (lf 6241361947) (lf 104466222637226) (lf 414381199000682522) (lf 3260687)) (node (lf 368677) (lf 5033746499) (lf 1892455) (lf 1105925))) (node (node (node (lf 253969) (lf 1835153) (lf 253969) (lf 253969)) (lf 7315365933) (lf 129206509478091) (lf 69826438324327)) (node (node (lf 118209782161559) (lf 131954818023496) (lf 118209782161559) (lf 118209782161559)) (lf 279253966913847318) (lf 679955) (lf 1153060608667254972)) (node (lf 14832607389) (lf 8389107757) (lf 12839492372788972978204) (lf 3211559)) (node (lf 88859811120685952352403462) (lf 630853) (lf 132506789404841) (lf 13422862408))))) (node (node (node (node (node (lf 286739) (lf 1835013) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 1630279) (lf 136905372803241)) (node (node (lf 647199) (lf 16107044881) (lf 647199) (lf 647199)) (lf 11879686309) (lf 129206509461699) (lf 69826438291535)) (node (node (lf 7895918115861830975622) (lf 15034138710) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 6107586579) (lf 8523595838)) (node (lf 4228128799) (lf 103916332482716) (lf 139103053766813) (lf 3195179))) (node (node (node (lf 172037) (lf 1105937) (lf 172037) (lf 172037)) (lf 101716705222823) (lf 118211393167559) (lf 495454789460115498)) (node (node (lf 663569) (lf 128653061865496) (lf 663569) (lf 663569)) (lf 7449468967) (lf 13758980293) (lf 141303419347121)) (node (node (lf 6789122479188201341064) (lf 16107962480) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 466985) (lf 14497276102) (lf 141303956250849)) (node (lf 2214846489) (lf 69823216672815) (lf 141302345474265) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 58827026571307) (lf 43985364631560) (lf 7584194637)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 7449731147) (lf 2039929)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 1117012018962432152) (lf 3211529)) (node (lf 11476967587) (lf 4228325425) (lf 6913024067) (lf 3244397))) (node (node (node (lf 9887797121271134814212) (lf 12214255633) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944579064430763) (lf 8560226109437932765320) (lf 1135037413930401964)) (node (node (lf 30238650327059) (lf 126456320278586) (lf 30238650327059) (lf 30238650327059)) (lf 4093943829) (lf 132506252353743) (lf 68726725247036)) (node (lf 6241361941) (lf 1548349) (lf 120960977551514) (lf 3227927)) (node (lf 94569275629700) (lf 13624729795) (lf 60480052543526) (lf 1089553)))) (node (node (node (node (lf 1204357) (lf 15704342533) (lf 1204357) (lf 1204357)) (lf 127005875298467) (lf 56630151028807) (lf 1117024664621465768)) (node (node (lf 1695889) (lf 16912449553) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 1053955576194228418) (lf 110621361574202983892762670)) (node (node (lf 18143619768329) (lf 136353804124246) (lf 18143619768329) (lf 18143619768329)) (lf 855785096552431766) (lf 6241689621) (lf 17181958334)) (node (lf 4228112407) (lf 1564735) (lf 1135028616763637916) (lf 3178801))) (node (node (node (lf 1220741) (lf 11274616839) (lf 1220741) (lf 1220741)) (lf 128104447402121) (lf 127007486173379) (lf 129758144315562)) (node (node (lf 1712273) (lf 139648178307096) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 14832771277) (lf 1153054011597586640)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639513) (lf 14430027926) (lf 1157563659344281824)) (node (lf 123705863954585) (lf 140200551866551) (lf 141302345375905) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 16107044871) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609451) (lf 128107132035271) (lf 8389501005)) (node (node (lf 1946361877) (lf 119858981978166) (lf 1946361877) (lf 1946361877)) (lf 450611) (lf 14027448523) (lf 16712016089)) (node (lf 120407194820755) (lf 279256166205636634) (lf 52233044189259) (lf 3244301)) (node (lf 2751766563) (lf 34088887451680) (lf 6644342821) (lf 3211631))) (node (node (node (lf 1286277) (lf 13422362641) (lf 1286277) (lf 1286277)) (lf 4094009387) (lf 1663051) (lf 62129856929871)) (node (node (lf 84022336846697872777953286) (lf 138550948364346) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 32988704571412) (lf 132506252353737) (lf 17249050813)) (node (lf 12684861595) (lf 8389107771) (lf 6241869901) (lf 3244315)) (node (lf 30239724216359) (lf 4899512387) (lf 15571148998) (lf 11274616837)))) (node (node (node (node (lf 1335431) (lf 16643981317) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 56630687948871) (lf 61030211084387)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 7315497035) (lf 62129856716849)) (node (node (lf 252219172996694024) (lf 126458467762266) (lf 252219172996694024) (lf 252219172996694024)) (lf 3825655849) (lf 50583038361620) (lf 141304359002361)) (node (lf 10805829787) (lf 8523341883) (lf 52232909938719) (lf 3350935))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 8486430125394151096454) (lf 7584194667)) (node (node (lf 3422724115) (lf 117659019165736) (lf 3422724115) (lf 3422724115)) (lf 855780697969082534) (lf 15906611405) (lf 1153054011328954544)) (node (node (lf 50031738740763) (lf 139653412798566) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 136903762043081) (lf 3219847)) (node (lf 1335331) (lf 140200551833759) (lf 1153045214430625952) (lf 3162463))) (node (node (node (lf 237585) (lf 16912449543) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 128106595147913) (lf 132507057873101)) (node (node (lf 85771907383428) (lf 131953610063926) (lf 85771907383428) (lf 85771907383428)) (lf 3959873587) (lf 1712209) (lf 141303956185273)) (node (lf 981871590655615122) (lf 105016045559963) (lf 423388948615282762) (lf 3162383)) (node (lf 3020234789) (lf 1597507) (lf 6577225764) (lf 3252619))) (node (node (node (lf 1679517) (lf 14630469649) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 12175328513094859710530) (lf 62129856897071)) (node (node (lf 118207768879251) (lf 15034024008) (lf 118207768879251) (lf 118207768879251)) (lf 279253966913945638) (lf 712787) (lf 16980484317)) (node (lf 14832378013) (lf 499757) (lf 68725718605853) (lf 3244321)) (node (lf 56628540203047) (lf 5167980613) (lf 15503769766) (lf 12482723845)))) (node (node (node (node (lf 1597603) (lf 17046683653) (lf 1597603) (lf 1597603)) (lf 252224121671548936) (lf 98531217821735768159698950) (lf 61030076801067)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 6241755205) (lf 62129789599792)) (node (node (lf 119309428007063) (lf 138553095848026) (lf 119309428007063) (lf 119309428007063)) (lf 3825655833) (lf 52232641372183) (lf 141304358969569)) (node (lf 12819095707) (lf 8523341871) (lf 69825364418591) (lf 3342663))) (node (node (node (lf 1122439) (lf 14362402902) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 1646665) (lf 7315742797)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 6376005711) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 139653681234026) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858475176) (lf 123709622395033) (lf 3293443)) (node (lf 2886000675) (lf 1144019321196232862) (lf 876643) (lf 3318163))) (node (node (node (lf 630789) (lf 10200743953) (lf 630789) (lf 630789)) (lf 129205167055019) (lf 128107668971721) (lf 139104396091597)) (node (node (lf 47830433718291) (lf 109963645616186) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 12396576851988690042896) (lf 8389492828)) (node (lf 2214830101) (lf 104466222637210) (lf 423388398255423514) (lf 3293455)) (node (lf 95119098552483) (lf 5570617411) (lf 61029808365639) (lf 1089543))) (node (node (node (lf 385041) (lf 15435874321) (lf 385041) (lf 385041)) (lf 11879686315) (lf 120410282221763) (lf 61030076833871)) (node (node (lf 118208171532435) (lf 136352864600136) (lf 118208171532435) (lf 118208171532435)) (lf 279253416822489110) (lf 6107619411) (lf 2089087)) (node (lf 8117414157133615939732) (lf 8389107741) (lf 123709890977997) (lf 3227943)) (node (lf 96218610196643) (lf 918844288368394372) (lf 136904835915977) (lf 14362001413))))) (node (node (node (node (node (lf 548883) (lf 1835141) (lf 548883) (lf 548883)) (lf 127005875314855) (lf 47833655337027) (lf 132506789159081)) (node (node (lf 9961593105864873607174) (lf 16107315312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 129207314800843) (lf 69826438291503)) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168998) (lf 6241804357) (lf 69826371108926)) (node (lf 6375612447) (lf 138551150198956) (lf 139103322218701) (lf 3244331))) (node (node (node (lf 303109) (lf 1187975) (lf 303109) (lf 303109)) (lf 97318121824393) (lf 127007486189767) (lf 130307900137643)) (node (node (lf 1187977) (lf 131951596797976) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 14832738507) (lf 132507057660081)) (node (node (lf 7969714099905612644488) (lf 16644833400) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 466969) (lf 14497276054) (lf 1157564759124410608)) (node (lf 2214830105) (lf 69823216672799) (lf 141302345474257) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 15436144742) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831894059) (lf 43985364615176) (lf 7584194605)) (node (node (lf 1677893651) (lf 102266795671606) (lf 1677893651) (lf 1677893651)) (lf 132503030833321) (lf 6375989319) (lf 17249018089)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115739) (lf 1117015867454455960) (lf 3227913)) (node (lf 11476983971) (lf 4228259873) (lf 6913024035) (lf 3309933))) (node (node (node (lf 1286289) (lf 12215001142) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 8560262138234951729288) (lf 1135039063399170220)) (node (node (lf 47830836371475) (lf 128655343566906) (lf 47830836371475) (lf 47830836371475)) (lf 32989107339300) (lf 123709085556937) (lf 68726725247036)) (node (lf 6241624093) (lf 499771) (lf 120960977551514) (lf 3277079)) (node (lf 1368103) (lf 111063963566275) (lf 56631426072614) (lf 1187973)))) (node (node (node (node (lf 1335429) (lf 15704563818) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 56630687899719) (lf 1117020816129196200)) (node (node (lf 1302663) (lf 16912621692) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 1679437) (lf 1974385)) (node (node (lf 18143619751945) (lf 138552827412566) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 6174687300) (lf 17181958334)) (node (lf 6375596055) (lf 4228341815) (lf 1135030266232406172) (lf 3211569))) (node (node (node (lf 1351813) (lf 11275395112) (lf 1351813) (lf 1351813)) (lf 128104984289445) (lf 127008023044291) (lf 129758144315562)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 15906513101) (lf 1153054011597586608)) (node (node (lf 7969822190145161560200) (lf 131956831289446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 123709622509769) (lf 3162371)) (node (lf 123705863938201) (lf 140200551866543) (lf 1153045214430691536) (lf 3342673))) (node (node (node (lf 6198790635083801870468) (lf 16107233392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 114912455614601) (lf 8389500973)) (node (node (lf 1946361877) (lf 15033876534) (lf 1946361877) (lf 1946361877)) (lf 483379) (lf 14027448519) (lf 16712016057)) (node (lf 120409073901723) (lf 279256166205571098) (lf 52233044189211) (lf 3260685)) (node (lf 2751766563) (lf 34088887386144) (lf 7315431461) (lf 3285391))) (node (node (node (lf 1417349) (lf 13422960712) (lf 1417349) (lf 1417349)) (lf 7315234859) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 84023517438318590189256710) (lf 139650460008506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 32989107224596) (lf 8265082710607389065360) (lf 141304224653533)) (node (lf 14832345243) (lf 4094124061) (lf 8389369947) (lf 3277083)) (node (lf 56628003282983) (lf 5167947843) (lf 15571148966) (lf 11275378728)))) (node (node (node (node (lf 1597575) (lf 16644087928) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 98530627489893313900199942) (lf 61030211084331)) (node (node (lf 1695903) (lf 100065759117336) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 5436448837) (lf 62129789829200)) (node (node (lf 252219172996677640) (lf 128657491050586) (lf 252219172996677640) (lf 252219172996677640)) (lf 3825655833) (lf 6174572564) (lf 141304359002353)) (node (lf 10805829783) (lf 4228309039) (lf 69825364451407) (lf 3162439))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 8486466154191170060422) (lf 68727060930667)) (node (node (lf 1812127763) (lf 119858042454056) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 8707854109071898132676) (lf 9445818463007429755056)) (node (node (lf 50031738707987) (lf 131957099724906) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 119311441666201) (lf 3227907)) (node (lf 2617548835) (lf 860289795624386718) (lf 1153045214162190496) (lf 3211615))) (node (node (node (lf 368657) (lf 16912539772) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 128107132035269) (lf 132507057873069)) (node (node (lf 85772108734596) (lf 136351656640566) (lf 85772108734596) (lf 85772108734596)) (lf 3691405347) (lf 62127843434573) (lf 1153058409375531192)) (node (lf 1286173) (lf 103916399583387) (lf 3468402267056396386330) (lf 3211535)) (node (lf 3020234789) (lf 4765294659) (lf 59380205125668) (lf 3187075))) (node (node (node (lf 1679533) (lf 14630920282) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 12175328519692063703115) (lf 69826572574799)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 279253966913945622) (lf 745555) (lf 16980484285)) (node (lf 12684861589) (lf 499741) (lf 8389369933) (lf 3277089)) (node (lf 88858040197222780681601030) (lf 5167980613) (lf 136905372803303) (lf 12483338298)))) (node (node (node (node (lf 873787397950718084) (lf 17046741118) (lf 873787397950718084) (lf 873787397950718084)) (lf 252227970163589128) (lf 113812943986883) (lf 495455339820105802)) (node (node (lf 139273) (lf 119856968712216) (lf 139273) (lf 139273)) (lf 4228243499) (lf 7315497029) (lf 62129655382064)) (node (node (lf 119309428007061) (lf 139652607492186) (lf 119309428007061) (lf 119309428007061)) (lf 8120639543) (lf 51682885648454) (lf 141304358904033)) (node (lf 12819095703) (lf 8523341855) (lf 12913148743045081579550) (lf 3162443))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 44535120453701) (lf 7315742765)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 7583703085) (lf 7449747535) (lf 6577340466)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 136351858475160) (lf 136904298930329) (lf 3326211)) (node (lf 3422871587) (lf 1144019320927797406) (lf 811075) (lf 3342687))) (node (node (node (lf 368669) (lf 10201735192) (lf 368669) (lf 368669)) (lf 129205167022243) (lf 128107668906121) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 117660227125306) (lf 30238650343447) (lf 30238650343447)) (lf 4094058533) (lf 12396716465226540220432) (lf 8389492796)) (node (lf 4093911069) (lf 855787295844155546) (lf 121510733373595) (lf 3326223)) (node (lf 774711505958748292) (lf 3615931174303144902723) (lf 61029808365607) (lf 1106053))) (node (node (node (lf 647185) (lf 15436226662) (lf 647185) (lf 647185)) (lf 11611234469) (lf 129206375243971) (lf 61030076833839)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 5839151171) (lf 69826438225983)) (node (lf 1302559) (lf 8389107757) (lf 139103322218715) (lf 3309863)) (node (lf 100616656707747) (lf 109964384813188) (lf 136904835915945) (lf 14362386518))))) (node (node (node (node (node (lf 548899) (lf 15435874309) (lf 548899) (lf 548899)) (lf 100617059360931) (lf 56629748359235) (lf 136904835670185)) (node (node (lf 1302673) (lf 16643981329) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 129207314768067) (lf 110620845065368920025317422)) (node (node (lf 1253401) (lf 128657222615126) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 6241804309) (lf 69826371108926)) (node (lf 4228112411) (lf 138551150198940) (lf 139103322218653) (lf 3260715))) (node (node (node (lf 565253) (lf 10200743943) (lf 565253) (lf 565253)) (lf 128104984289447) (lf 127008023060679) (lf 15839617226)) (node (node (lf 1319057) (lf 136349643374616) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 15906480331) (lf 141303419314353)) (node (node (lf 7969822190145161576596) (lf 16913268860) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 991289) (lf 118761685827734) (lf 1157564759124345056)) (node (lf 10625473221738958618640) (lf 105015911309487) (lf 141302345474209) (lf 3178833))) (node (node (node (lf 79791760533807327459983364) (lf 15704342535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994520702001000833058) (lf 128106595147973) (lf 68727060930637)) (node (node (lf 1677893651) (lf 109963377180726) (lf 1677893651) (lf 1677893651)) (lf 797232803100295312) (lf 7449731143) (lf 17249018073)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 2287666513556575436826) (lf 1794139) (lf 3178765)) (node (lf 93469629776035) (lf 4094042145) (lf 7315677253) (lf 3342701))) (node (node (node (lf 1417361) (lf 12482723857) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 8560262142083443769480) (lf 62129856929895)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 32989107339284) (lf 132505178579145) (lf 17249050861)) (node (lf 10805813403) (lf 4094124077) (lf 14698496154) (lf 3162395)) (node (lf 30239321546787) (lf 1613893) (lf 60480052314150) (lf 10200743941)))) (node (node (node (node (lf 1597573) (lf 16107044869) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 47834057990211) (lf 1117024664621220008)) (node (node (lf 1433735) (lf 17046683665) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 5167996997) (lf 62129856946257)) (node (node (lf 252219172996694036) (lf 139652339056726) (lf 252219172996694036) (lf 252219172996694036)) (lf 1515577) (lf 6174687252) (lf 17181958334)) (node (lf 6375858207) (lf 4228341807) (lf 52232909938767) (lf 3244337))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (lf 128105521160357) (lf 127008023109831) (lf 15772237994)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 14832738501) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 136904298930391) (lf 3187075)) (node (lf 725166411895472272) (lf 140200551866527) (lf 1013430876934635680) (lf 3277149))) (node (node (node (lf 7379382255801213173892) (lf 16643981319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 128107668906183) (lf 110016824881924623630434348)) (node (node (lf 204821) (lf 126456051843126) (lf 204821) (lf 204821)) (lf 417827) (lf 13893198023) (lf 16711884985)) (node (lf 120409073868947) (lf 270248416591036442) (lf 51133398278171) (lf 3293453)) (node (lf 3020202019) (lf 34088618950688) (lf 7248560196) (lf 3309935))) (node (node (node (lf 1679493) (lf 14362001425) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 58829979607107) (lf 69826572574823)) (node (node (lf 84023517546408279781031942) (lf 117661166649416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 8855378520966094717072) (lf 141304224653501)) (node (lf 10805813397) (lf 8389107771) (lf 6241869853) (lf 3178785)) (node (lf 56628540153895) (lf 5167947843) (lf 127558852591782) (lf 12214255621)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 98531217785703672605851654) (lf 59930565173291)) (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 6241787981) (lf 62129789829168)) (node (node (lf 101715631349911) (lf 131956025983066) (lf 101715631349911) (lf 101715631349911)) (lf 8120639543) (lf 1761367) (lf 141304359002337)) (node (lf 12819112095) (lf 4228309023) (lf 69825364451359) (lf 3211591))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 8486466157489772093574) (lf 62129722712109)) (node (node (lf 3422740499) (lf 15033761832) (lf 3422740499) (lf 3422740499)) (lf 3288719401) (lf 1695823) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 136355146301546) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 136903762043033) (lf 3252619)) (node (lf 2885984291) (lf 1144019321196298414) (lf 9445746396616225063072) (lf 3244383))) (node (node (node (lf 630801) (lf 17046683655) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 128107668906181) (lf 139104127639757)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 62127843434569) (lf 2072701)) (node (lf 1946378261) (lf 105015911211163) (lf 423388948615282714) (lf 3244303)) (node (lf 335909) (lf 5033730115) (lf 7248314404) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 1835025) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 120410416455883) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 128656283091016) (lf 118208171548823) (lf 118208171548823)) (lf 252231819058266134) (lf 680003) (lf 16980353213)) (node (lf 14832345237) (lf 1024061) (lf 8389369885) (lf 3162407)) (node (lf 88859811084653856798556166) (lf 598085) (lf 132506789404873) (lf 13422362629)))) (node (node (node (node (lf 1089541) (lf 139271) (lf 1089541) (lf 1089541)) (lf 252227970163572744) (lf 118210990497987) (lf 495455339820105770)) (node (node (lf 270353) (lf 15033630744) (lf 270353) (lf 270353)) (lf 7449468971) (lf 7315628109) (lf 141303419347177)) (node (node (lf 101715631349897) (lf 15436873830) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 51682885648406) (lf 141304224751841)) (node (lf 855771900802187414) (lf 69823216705591) (lf 12913288357382577569822) (lf 3195211))) (node (node (node (lf 1368199) (lf 1835015) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 43985364631620) (lf 68726792478765)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 7583703081) (lf 5302214727) (lf 2072825)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 136351858360472) (lf 136903761928345) (lf 3350935)) (node (lf 6644129827) (lf 4228358193) (lf 811043) (lf 3178861))) (node (node (node (lf 630813) (lf 11274616849) (lf 630813) (lf 630813)) (lf 837765199746654370) (lf 8560262142083443769540) (lf 1135039063399416012)) (node (node (lf 47830836387863) (lf 119859250413626) (lf 47830836387863) (lf 47830836387863)) (lf 4094058517) (lf 123709085573321) (lf 8389361724)) (node (lf 6241394717) (lf 103366643761306) (lf 14765744330) (lf 3162391)) (node (lf 92370051022980) (lf 13356277955) (lf 61029808136231) (lf 139269))) (node (node (node (lf 385031) (lf 15704342545) (lf 385031) (lf 385031)) (lf 12684992683) (lf 129207314784459) (lf 69826438324303)) (node (node (lf 118209782210711) (lf 139651399532616) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 5839151123) (lf 8523726942)) (node (lf 2214846491) (lf 139100906021037) (lf 123709890977949) (lf 3326247)) (node (lf 127004935774371) (lf 112163408068740) (lf 128108608430249) (lf 14630469637))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2124a4c3330255 0x1f5c3aa494b8eaa 0x253600480850e62 0xf924a7c1f103e6) (w 0xfdc47949518902 0x2556213852292a7 0x19044abc3770db9 0x256e1cf870092b3)) (q (w 0x1da4aec4850abd 0x1e9a32bc6590cae 0x17424afc79d0faa 0x1d1a4b0c6310392) (w 0x258e031872d0faa 0x259e06889658012 0x224b4c4870c59 0x1cbc064896b8e5a))) (q (q (w 0x18c399874892db 0x1dc24b8c75512df 0x18c0d387490fae 0x25ce15881c68e93) (w 0x18bc14684a700ed 0xe0432b49758c52 0x25e62c0807692ef 0x258e00481d912c5)) (q (w 0xbca4bdc7310011 0x38417a497d83de 0x260620184d092ff 0x1c424c1c14f0ac1) (w 0x33c44f4985875e 0x3a4073894e930f 0x262e38a87089313 0x188a4c6c667123d)))) (q (q (q (w 0x1c64384498f8b76 0x264631c89568e33 0x264e2dd86390c39 0x26562dd86330c3d) (w 0x224cbc25d0c5d 0x266639987310b7a 0x17424cdc4f50d79 0xfdc2e9499d8b72)) (q (w 0xb341b782e4933f 0x1e1e3e687869343 0x13d428849a38eda 0x1e663e98798934b) (w 0x17824d3c4270bdd 0x26a6209851d0992 0x26ae012802305d1 0x1dea4d6c2a30e01))) (q (q (w 0x16e42e949af8fa6 0x26ce01380251363 0x1c024dac40b0bc1 0xd941a449b78cde) (w 0x26ee19a83089373 0x269601380231349 0x1b7a4dec2050611 0x13cc28849bf86d6)) (q (w 0x270e27186b09383 0x271601380231381 0x1bfa4e3c6750dfd 0x26724e4c51d098e) (w 0x1f5c3b449cb8c82 0x21409c87550ed3 0x1c0c26487008eab 0x1d9e3ea8766939b))))) (q (q (q (q (w 0x1da4e7c4270a51 0x100c22049d18cba 0x2756296852493a7 0x17824ebc4bd0dfd) (w 0xac404c49d98806 0x277621385ea93b7 0x178a4efc2050bd9 0x17924f0c5b90cde)) (q (w 0x16e42f049e38b72 0x27424f3c66f13cb 0x26cc40349d18cb6 0x27ae34186fe93d3) (w 0x1fea4f6c6410db5 0x1aec28849ef8a4a 0x27ce1b7834a93e3 0x1cfe042873f0eb9))) (q (q (w 0x274c295475d8f7a 0x200c4f7852d0fee 0x35c3fd80270042 0x1ece3ea87b293a7) (w 0x274a4ebc4bb13ad 0x190436e49d3938a 0x17824fac36b13df 0xe6438149f7881a)) (q (w 0x27ee0f2830893f3 0x1c024fec1e50bd9 0x18e440549ff8732 0x280e0f282f29403) (w 0x14a2502c4030be5 0x17dc2f64a078846 0x282e35b899e9413 0x16d2506c4250bd5)))) (q (q (q (w 0x132c3594a0f8a76 0x25e62c189789423 0x284e29284490a55 0x14ac05f858302a1) (w 0x45250ac5670abe 0x12bc1ff4a178086 0x286e21685ea9433 0x17b250ec42f0bd5)) (q (w 0x81411e4a1f8412 0xe1c03883849443 0xf8425183fe870b 0x1e763ea879c870f) (w 0x1a1c3ad87bb0f9d 0xfdc2e74a23810a 0x16ec513c86d144b 0x18d436d4a298c72))) (q (q (w 0x28b631c8a249457 0x33c1734a2f8b76 0x28be51788809463 0x2592519c3770dbd) (w 0x174437181b904ea 0xfc406680c70d7a 0x18e4286850f07f2 0x21c442e84f30b76)) (q (w 0x28bc436852d0a76 0x1a403285690b1a 0x223441087e10136 0x18e436d46e39102) (w 0x28d6206851c945f 0x28de05580a70b65 0xd624b5c72f12d5 0xa7c1234a398716)))))) (q (q (q (q (q (w 0x264c31087810686 0x157c3a3846b0e5e 0x15b42bb887500c6 0x1b741fc82750372) (w 0x173c2e886bd0db6 0x26c27985bb0c72 0x1b8c440888d0fc2 0x21c42968a288dc7)) (q (w 0x1b8e44688810dc6 0x13cc514c0cf0a1d 0x1b8e37188789477 0x21b443081d7133d) (w 0x18a51ec5f70bf2 0x18ec39787478e8e 0x76400485cf0e5a 0x13dc28480d103a2))) (q (q (w 0x1af417382e509f2 0x814186472d8b76 0x1b8c375870c8e5f 0x2194165872c947f) (w 0x1f8404d8a3f0756 0x1941c188811042 0x2224193836300ce 0x217251fc6e30d7e)) (q (w 0x35c08d82e1021e 0xc1418685d1078a 0x7941c586330d2e 0x1ac42f18701110a) (w 0x2ac054887d0cf2 0x1cb416588650b76 0x1bac37a8a3f1122 0x1afc4448363064e)))) (q (q (q (w 0x26c3f088211102 0x17fc43643c58dc6 0x1444102823907ee 0x7240eb82e110c2) (w 0x219435d80a9014a 0x28f435a4a3f8596 0x28fc2e88633110a 0x1bac37a872d078a)) (q (w 0x2ac054809b06c6 0x22042dd88210fc2 0x1b8c35f8889064e 0x1ad43908878878b) (w 0x18c43198885147a 0x16ec05580a90ba2 0xe341ac88688e5b 0x98443282f30716))) (q (q (w 0x19c0f281ff040a 0x18cc5124a3d8112 0x17fc442886d1483 0x218451e82390bf2) (w 0x1cb40e481d7147e 0x22042dd80a9014a 0x1cb635f8889064e 0xcfc0d9821303e9)) (q (w 0x1cdc08d82610ef6 0x1d5c186830506b2 0xe4c042886510d2 0x13140c7838b0732) (w 0x1bfc38081e50542 0x19c33c85e30bc2 0x16ec410809b0112 0xf14396887d1102))))) (q (q (q (q (w 0x1c32033c6e30d7e 0x1b8c43c81b38e2e 0xe2c39bc0671122 0x28f6318899c8ef7) (w 0x21b4442860508c5 0x174c4cf863307ce 0x16ec05580a5133a 0x46c17f833c947f)) (q (w 0xb2c4c482f48237 0x1c5c2a0833310ca 0x13cc4d484110e12 0x1f8404d852b10e2) (w 0x19c44885bb1042 0x28fc0e482350ef6 0x1afc44483270806 0x1b8c1e2872d10fa))) (q (q (w 0x2a40f280a51102 0x28fc0e482350236 0x178c2f081e50806 0x22042dd80a9014a) (w 0x1afc1e2872d10fa 0x289a08dc7370dc6 0x1ac435986310c0a 0x46c33388850e2a)) (q (w 0x22042dd80ab0152 0x1b8c1e2872d10fa 0xb9208dc0671122 0x150619382cd06ca) (w 0x1ac239bc3ab0e19 0x18c431988850e2a 0x2ac05481d7133a 0x1c5408d88608e2b)))) (q (q (q (w 0x1cb443e80671122 0x19e44086e3078a 0xf2a08dc0d70a55 0x33c4e043c586ca) (w 0x1c5633c89fe8dc7 0x188c30f849308e1 0x1cb616582f48c47 0x14823bdc0e10a41)) (q (w 0x9bc1e449c18806 0x21251fc275144f 0xfc44bd497192e2 0x1f5c39847338e66) (w 0x694065810e8e63 0x25ee31985ce8197 0xb4c35e4a438b76 0x291e31c86dc948b))) (q (q (w 0x16ec31d83f90b9d 0x13dc27c89649493 0x293616d86bc9497 0x173a527c38d05e9) (w 0x19e42f143f587ea 0x294e16982f494a3 0x159a52ac6790bc1 0x122c2af4a578916)) (q (w 0x296e2dd85d094b3 0x17ca52ec20b0bdd 0x13cc35e4a5f8416 0x298e279850e94c3) (w 0x1432532c6690dfd 0xfdc2864a6789e6 0x29ae15f869694d3 0x2902536c0e10a3d))))))) (q (q (q (q (q (q (w 0x13cc28f4a6f8b76 0x29ce1fb886c94e3 0x26c253ac1d705d1 0xd8c36f4a7783ae) (w 0x29ee2798a3494f3 0x178a53ec3650695 0x220253fc5b903e2 0x2a0e3348a818c4e)) (q (w 0x1bfc23586191501 0xb9230cc5530d7a 0x7bc2f14a8183ae 0x2a1e06782e8950b) (w 0x21a2544c6310b9d 0x75c2e94a8b86b6 0x2a3e0eb899c951b 0x1782548c2cb05c9))) (q (q (w 0x21a2549c6670b82 0x19044424a9586d6 0x2a662b486de952f 0x295a54dc6410b9d) (w 0xbd254ec019029e 0x19e437f4a9f863a 0x2a8e067885c9543 0x1434551853b14e5)) (q (w 0x21d427d856914c6 0x10342904a7390f2 0x2a964f688849547 0xbca3abc7570109) (w 0x296a553c2f51312 0x10344f24aa98c66 0x2ab61c987009557 0x21b4557c4f514d1)))) (q (q (q (w 0x21e453988710a5a 0x16d2539c8750ad2 0xd145454ab18e2e 0x155c381812f0716) (w 0x2fc29243458c32 0xe4c434835b02a6 0x148a30cc08700ca 0xe2c30c4a8b885a)) (q (w 0x164427d83448c33 0x2ace0ff85ec868b 0x2ac05486310d5d 0x2ade2dc86bc956b) (w 0x2a0c43e8a8b0911 0x1c0404580690cde 0x22441a288710c32 0x2ac437886ed110a))) (q (q (w 0x16242c585b50e42 0x1a42b4887514e6 0x19605580a700ca 0x1a6032857d10f1) (w 0x10fa1a2c38b0e01 0x27b4446458987ee 0x16e43208a248b17 0x10b4080852a8c33)) (q (w 0x2fc52b4a738032 0x1c743844a578032 0x46e201811a9563 0x223455cc5691465) (w 0xafc1e74abb80d2 0x2afe2b486da957b 0x279a560c4f314d1 0x15a44df4ac3881a))))) (q (q (q (q (w 0x2b1e15f869c958b 0xc32389c7130e11 0xb341724ac98756 0x2b361c587109597) (w 0x3ac3ac87cd0ec9 0x1f543e44acf810a 0x2ad62fb8ab48f93 0x122a568c72b0e11)) (q (w 0x1f543a94ad387c2 0x2b5616686bc8ea7 0x2b5e2dc85bb1255 0x2b6616682cb1189) (w 0x23c24edc03f13b5 0xe341794adb87ee 0x289256fc2d315bb 0xdac4724ae18b72))) (q (q (w 0x1cc03a838295c7 0x2b9e25c851c95cb 0x16162c2858700ed 0x133621884cd0d5d) (w 0xe942c3c59b0e05 0xee404983b695d3 0xee6105830c876f 0x2bae169839f0695)) (q (w 0x1e52576c2050609 0x1d433047958faa 0x5ac4ba465f8cbe 0x178a330c36106b2) (w 0x19443604aef8b72 0x2bce0b3835a95e3 0xd6257ac2411329 0x12c2344af784ba)))) (q (q (q (w 0x2bee0e2835895f3 0x78257ec04b0245 0x5a40694aff8386 0x14fc36a4b01817a) (w 0x96c1ac4b038c0e 0xa5c14a82f2960b 0x1cc63988008960f 0x12b635684ad0d65)) (q (w 0x173a584c6350db9 0x13ec28e4b0b8d6e 0x1d3a587c591161b 0xb9a3a7c0630f76) (w 0xa8c1794b1182c6 0xa041304b13854a 0x2c5e23c8626962b 0xd623a9c7530109))) (q (q (w 0x195403b4b1984aa 0x18942b24b1b8ca6 0x2c7e2968522963b 0x189a590c31512fd) (w 0x10bc2f94b23890a 0x2c9e03a8388964b 0xb22594c1790b1a 0xbc1c34b2b84f6)) (q (w 0x2b4e2518ad2870f 0x772580c02b1601 0xb40ef41dd805a 0x78601681e083bf) (w 0xfea200c02f0801 0xbc1ff43fb805e 0x84601f821087ff 0x78a0d8c0a70361)))))) (q (q (q (q (q (w 0x2a416441e3805a 0x35601580d48593 0x83a082c03d0209 0xf4081420f807e) (w 0x40601e81008207 0x132027c03b009d 0x29c0d7404d8076 0xb1e05482c6835f)) (q (w 0x13ba069c02b01a5 0x2ac27844ef8156 0x13b605584ec89e3 0xff2028c03b00a1) (w 0x10421943fd805e 0x10de02084368867 0x10c221ac0410869 0x10421c44318082))) (q (q (w 0x28660178a188873 0x2bfa595c0a91655 0x840244aff84fa 0x137605184dc8093) (w 0x11a022c0210089 0x28c26d40478042 0x105e01c841689b7 0x106a20cc0390831)) (q (w 0xe420a441b8072 0x7e601b81f8882b 0x7da0fac03703e9 0xd407541f7806e) (w 0x3be01a80ee81d7 0xb020d3c09f034d 0xd407642c18142 0x2c0e19c8b0281db)))) (q (q (q (w 0x29ca065c3250195 0x1042664a73802a 0x253e01b894e899b 0x266a4c4c0351311) (w 0x1cd40044b2d8b76 0x1ce639c80088e6b 0x2239dc73b0011 0x1d3403140098e7a)) (q (w 0x1d2e3a580628e7b 0x212031c75100c5 0x1d6c042474d8eb2 0x1d463ea875e810b) (w 0x1e023acc7d50eed 0x1f5c3c1475b8faa 0x1dde3eb879e8ebf 0x1d123c0c7d70f81))) (q (q (w 0x1f4c3b147458fa6 0x1cd63e987348ec7 0x1cf239cc7cd0e71 0x1f343a6473d8f9a) (w 0x1e0e3dd87a28e9b 0x21239dc7bb0e75 0x1e4c3bf40858f76 0x263c980088eff)) (q (w 0x72031c79300c5 0x24400e403d807a 0x1e4e3ec801c8123 0x72018c0310039) (w 0xfc00e403b8076 0x106020801c807f 0x72046c08d0039 0x208c00e408f811e))))) (q (q (q (q (w 0x1e8e412801c8f3f 0x723ddc83d0039 0x20b400e47c19066 0x1f4e422801c8f9b) (w 0x723eac8290039 0x212400e47d7906e 0x208e42c801c8fb3 0x72412c8510039)) (q (w 0x215400e48299082 0x20be417801c905b 0x72419c83b0039 0x4404c401d909a) (w 0x4e00980988023 0x26200ac0150131 0xcc02440998fba 0x11601980448093))) (q (q (w 0x122023c033008d 0x2740224049813a 0x11e04e8046808b 0x132027c029009d) (w 0xa4028404d8052 0x1f761538b2a80a3 0x1e4a41bc02d15fd 0x1f6c0184793803e)) (q (w 0xee014803a8063 0x1e8a3cfc7e30f3d 0x1f9404c47a38fca 0x1eee40087ba8133) (w 0x1f323e0c7f50f81 0x20243e947cd8fda 0x1f563f487d48fa7 0x1f623ebc7f90fad)))) (q (q (q (w 0x207441147d9901a 0x200640a88248fcb 0x20b2411c8051051 0x1fc441748199032) (w 0x20a63fe8832904b 0x267200ec8110039 0xc644be482d83aa 0x772417c2d3071a)) (q (w 0xa0431741dd84fa 0x121c1f2427d8c4e 0xe3418c83c89067 0x20f61918a809077) (w 0x75c4d04841859a 0x70e0e181dc908b 0x776313827d0cc9 0x2126020803f0be5))) (q (q (w 0x213644e80e11195 0x2482028c0a500a1 0x1a7c3134851931a 0x21661cf870290ab) (w 0x263632086391269 0x231257fc5bb0b9d 0x18e42e74b2b93f2 0x2bfc49d4b2f95ae)) (q (w 0x2cce333861c9663 0x2cc459ac6391275 0x2cde1c987029663 0x17045284b2b9656) (w 0x10401e852694a3 0x2cee2fb85ea9673 0x18a259ecb1b0c4d 0x17ca59fc25d1636)))))))) (q (q (q (q (q (q (q (w 0x18e44684b418412 0x2d1612e86609687 0x2d1e1c6836b0791 0x21025a4c2d305e5) (w 0x1da44a54b4b86ca 0x2d3e2dc8904969b 0xfe42864b518d7a 0x2d563b1875696a7)) (q (w 0x4da5abc3f1082d 0x4c3dd4b4d969a 0x21d643a80150022 0x25925acc38d11b1) (w 0x35c1834b5b826a 0x2d7e5a588c296bb 0x25ba5b0c5bb0d79 0x2d8e2e8894b0c76))) (q (q (w 0xbd25b2c5c10d79 0xafc34d4b67873e 0x2dae0f78a5096d3 0xc1a5b6c1d305c9) (w 0xafc1e44b6f81f2 0x7b40f4894c96e3 0x2dd628086bc96e7 0x25c25bbc0f90a49)) (q (w 0x1f1a5bcc87b1086 0x25ba3e3c64f00c6 0x2dee2e9894b093a 0x25aa5bec5030e69) (w 0x174a5bfc4f709f2 0xba4284c6b70a12 0x247c33789229703 0x2e1635f89269707)))) (q (q (q (w 0x11ca5c3c56b16a5 0xa7c3aa4b898b7a 0x1d560eb85d6853f 0x2d8a5c5c1d71595) (w 0x2dea5b1c5bb0d02 0x75c2dc8a8f0d0a 0x2e3631d861e96f7 0xfa5c7c0430439)) (q (w 0xb9a5c8c0150022 0xb341b68b9381a2 0x2e5e1298628972b 0x9225ccc5bb120d) (w 0x175a4d1c1391346 0x2d540764b9b87ee 0x14325aac2f51626 0x143a1f6c4f707da))) (q (q (w 0xd2a5cec4f90192 0x2e861b18b9f825e 0x1d1a5d1c6f90ac2 0x143c28a8b7f07f2) (w 0xa641518218974b 0xfdc505850c974f 0x2ea609785609417 0x87a5d5c5bb126d)) (q (w 0x14425d6c09d0142 0x10bc5c84baf87ee 0x13cc4874bb18416 0x7a4023821a9767) (w 0x1d1c3a5896b0e8a 0x149210dc0d10192 0x71412f4bb581ae 0x13dc27c8730976f))))) (q (q (q (q (w 0x248c33489209773 0x2ef633c89209777 0x26625dfcb4b116d 0x109c2f949998b7e) (w 0x27762fb89dc9783 0x4525e1c3f70881 0x7445dc4bc5819a 0x2f262cc89ea978f)) (q (w 0x27225e5c4c70a39 0x17ec36a49c98b32 0x14dc5bb453f8a7e 0x186e30d8248979b) (w 0x4425c5c3291715 0x274e011802113a6 0x24ba30bc6170491 0x13fc28f4bcf8cf2))) (q (q (w 0x4c4004bd1815e 0x2f5600987cc97a7 0x44a5ebc7690271 0x11125ecc18b0306) (w 0x12842764bdb87e6 0x2f7e32686dc97bb 0x20b25b3c2d316cd 0x9043144be18c9a)) (q (w 0x2f960e582e897c7 0x9225f3c44310d5 0x25ba5f4c94b0ebe 0xdb45884beb893e) (w 0x3240c4829e86db 0xb34173834b0692 0x16f424f8964853f 0x75c5b14b118b7e)))) (q (q (q (w 0xdb6166836c97db 0xc125f7c1ef1691 0x8342f94bf1840e 0x2fd63a6877497e7) (w 0x28125f6c67f17d9 0x12442ad4a0583ca 0x35c17a44918aae 0x2fe63ad824897ef)) (q (w 0xfea5fdc4cf0915 0xd425fec3df088e 0x14cc4aa4bff8162 0x189c376855e9803) (w 0x3016279851c9807 0x69a0dfc1bf0c2d 0x16e4499461797ea 0xe3c1c8894c97eb))) (q (q (w 0x3026206843e980f 0xfee1f084a307f5 0x302e2e281e90bc5 0xdc4606c6490db9) (w 0x2556296895486e3 0x1432607c60f0bd5 0x1d52608c3f30ad6 0x1d1a609c3f90c86)) (q (w 0x18c3d6496d92da 0x19a43804c1589b6 0xe401a8520982f 0x306e1f9843e9833) (w 0x1c025d6c1d71759 0x307e1d08c1d8cee 0x29c0558abb0b65 0x28c050869a9843)))))) (q (q (q (q (q (w 0x275c26285889847 0x309e3d384da984b 0x7440ec818917d1 0xb342a083490696) (w 0x27343348be986ca 0xe4c3818c1f0e02 0x217c41588bf117a 0x19bc4954c1f9696)) (q (w 0x2aa2614c6ff14ca 0x133c2184c2b83ae 0x1d742ce4c2d87c6 0x30be0678bae8ebb) (w 0x2302618c3251461 0x307e60f8b4b0d7e 0x18561a486150e01 0x2112619c6410d39))) (q (q (w 0x922422cc1f0646 0xd2461ac1b704d2 0x21144fa88bc986f 0x13d42ab4c1f983e) (w 0x30ee2ca86fe9873 0x28c04e844510d5 0x30fe2ca89ea987b 0x310600980150079)) (q (w 0x310e06282d105cd 0x311610283350475 0x311e27e84050a41 0x312617a82a105ed) (w 0x1314625c18f1295 0x313e0cc8100989b 0x2782628c0dd129d 0x10f42e74c538542)))) (q (q (q (w 0x19bc2dc86410d2a 0x31564b78c4c887b 0x173c262849509b5 0x308c34a87530f4e) (w 0x314c0c785b90c82 0x131421e80390e02 0x315221ec66f0dfe 0x10f42f04c538072)) (q (w 0x1af221ec5b90cde 0x2f7a62ac5bf059e 0x7444b14bdf86fa 0x5e4252807692c7) (w 0x208a62bc5610ace 0x316643c80130022 0x174462dc6b905c9 0x31241cb875298bb))) (q (q (w 0x6ec1234c5f85ea 0x9fc1b04c618536 0x3844554c6386b6 0x319e27585b698cb) (w 0x119a634c3df0871 0x33c2884c6b89d6 0xf061e0810e98db 0x31be20884131299)) (q (w 0x1dea638c60108d1 0x76452d477b881a 0x31d60cd83b498e7 0x7263bc0f50245) (w 0xfc44b24c798c82 0x31f60688c7b87f2 0x2c3018a810f99 0x10c263fc00f001a))))) (q (q (q (q (w 0x19443134c818bf6 0x32162c889f89907 0x1f4a643c3f70dc5 0xafc41d4c89887a) (w 0x16f42df89649077 0x323635b85109917 0x862644cc890039 0x29dc3e64c8f857e)) (q (w 0x2c2fa86030fa6 0xb22648c00f001a 0xb411d823f0552 0x1fe2649c06d0052) (w 0x16fc4b54c9587ee 0x6841e54c978b7a 0x326e0d081229933 0x202264ec1d70ba1))) (q (q (w 0x13ac2344c9f884e 0x296e0eb8a5a9943 0x171e35e85c70a19 0x1af2651c5cb0a21) (w 0x171c36d4ca58a0a 0x329e1cc82f28b8f 0x1c02654c25b0c51 0xb92655c3a31626)) (q (w 0x1b72656c1d906e6 0x16644e34caf86de 0xae458986969963 0x5940b08a629967) (w 0x57c0ad8a62996b 0x299a65bccb50796 0x1a6a65cc495092e 0x1c2265dc2b91626)))) (q (q (q (w 0x5741e44cbd8e2e 0x1664382415d879e 0x13d42874cbf8cea 0x330e1958a309983) (w 0x442662c3630df1 0x5342b04cc78092 0x332e1eb84709993 0x1fe2666c5750db5)) (q (w 0x14e43fe87d5190e 0x34005852f0a7a 0x127c2eb4ccf801e 0x14442e586bc99a3) (w 0x14b42344cd389ea 0x3356017802909d6 0x4da1bec37d1819 0x126c36d4c0d8162))) (q (q (w 0xbd40c6870299af 0x33c02343a5874a 0x19fc3a94cd98e82 0x2a661b18a9899b7) (w 0x17ca66ec1d312dd 0x2ee44a54cdf841e 0x18042fd8c8899c3 0x3226007800d0016)) (q (w 0x338e16583111461 0x1afc40c83770fe2 0x3396005800d001e 0x2062673c3771461) (w 0x1cc46264ce99466 0x1c0c4e6875c99d7 0x100c5e187f899db 0x42c292852b0a5a))))))) (q (q (q (q (q (q (w 0x20a411a82b5079e 0xbcc06b80e103ca 0xcf4014802d05ea 0xba40eb87ed020e) (w 0x340058ce5100a 0xb2c0678311001e 0x6cc40e4ce58fe2 0x2014672838b0732)) (q (w 0x311c3984ce58fe2 0x3394673881899df 0x3c00683110596 0x412672c7f10016) (w 0x2c094812d032a 0x252a678c02b0052 0x32cc34a818d0992 0x100c00e85210a3a))) (q (q (w 0x17fc234846509d6 0x11465c84450fae 0x1cc44b587430e8e 0x144440480d10192) (w 0x172c2dc85bd0b92 0x3c006801f0016 0x1f8c3ed802f0052 0x84c2798ce50596)) (q (w 0x7440ec87f10622 0xa43028ca099e7 0x33cc35e4ca1805e 0x33ce3f882cb09e6) (w 0x299c2eb8b110ba5 0x2c463f187db003e 0x17fc3e981f113c5 0x2c23084690806)))) (q (q (q (w 0xbc014800f001a 0x20242ff85ec99eb 0x92c0e081e503e2 0x18cc67a84d31976) (w 0x340058ca1003a 0x1fc41658311001e 0x16fc2e88c950b7e 0x1d3c3a587890e6a)) (q (w 0x32458883f907e2 0xba42a0837306ea 0x1f6c00f8cf305ca 0x1fc416583110fc6) (w 0x3c006800b1002 0x1fa428b8cf10676 0xd6c3e041c199ca 0x66417a819d071a))) (q (q (w 0x3400580d7020a 0x145c1658311001e 0xe341e2424b8fe2 0x32e45ed433b8622) (w 0x102428e4bdb92de 0x33740224c958b32 0x299c21f8441092e 0x1f8c00f83e9080a)) (q (w 0x73c0228bda880b 0x7c20287310396 0xb9406487e30fb6 0xb8c58841cb85ce) (w 0x25bc1f985110192 0x1f8c00f81cb06e6 0xdd45c941cb89e6 0xdcc0e782e4880b))))) (q (q (q (q (w 0xfcc1f4874b0e62 0x148425d80e7087e 0x1d143a984090a3a 0x1f6c00f81cb0e82) (w 0x10143fc84f30fc6 0x33943f481c10a76 0x73e3f883110596 0x102428e84bb0b11)) (q (w 0x1f8c3ed81cf1296 0x70429d87f909e6 0xbd20e7cce50fd2 0xc44588c39701d2) (w 0x1d140e54b938596 0xf3c0d387710ee6 0x2e4c0e78395160e 0x70429d87f9080a))) (q (q (w 0x33943f482cb0622 0x9841af41c18fe2 0x73e35f88188397 0xbca3b9c3770791) (w 0x1afc0e04b0783d6 0x32862b68a3297b7 0x92c65dcc990249 0xddc188802b0052)) (q (w 0x33943f487f10732 0x1ac5ed88190712 0x1fa40e0853d00da 0x3c006800b19ca) (w 0x28cc2b485b08497 0x1fc418883cb0342 0x1c6c67287e90a7a 0xddc0e0824b103a)))) (q (q (q (w 0x33761c5870c97b7 0x34005881917b6 0x92c40e871b001e 0xeb41b0424b8382) (w 0x1afc1254bdb84b6 0x26bc0fb41c18382 0x33c629885248497 0x3c00681c11052)) (q (w 0x2fdc67287e90016 0xe645fbc2cb0622 0x33ce3f88cbd103a 0xe6417a80d71975) (w 0xb2c188802b0052 0x70441485310fe2 0x20641bb8ce50fd2 0x2c006800f19e6))) (q (q (w 0x2b345fb87f08383 0x17820e0c1c1103a 0x96c1b047f1898a 0x32ee1888a4e97ef) (w 0xb920e0c1c11009 0xd62513c373144e 0xdcc5b64ce5875a 0x13d42b6850e96db)) (q (w 0x33d62b686de99e7 0x16ca67bc71d0e1d 0x32345124cf98342 0x12e426e4c8d87ee) (w 0x1af267dc4450882 0x33fe16b8cfd89f2 0xf22680c52d1009 0x6d41724d03852a)))))) (q (q (q (q (q (w 0xa846814d05837a 0xc3407c833e9a07 0x1af2683c1c1060a 0xac41084d0985a2) (w 0xec41d980989a17 0x343e1d587109a1b 0xb22678c0f919e1 0x6143814d118556)) (q (w 0x344411a4d138306 0x148268ac20515da 0x10bc3fe8d1789e6 0xc242f980d70806) (w 0x326c1e64d198382 0xac014838b0606 0x14c42934c9b8382 0x17f46224d1b81f2))) (q (q (w 0x31160e08029005a 0x743fc8619039d 0x31143e986030c0e 0x3116007800b001a) (w 0x15b43ec8b230f75 0x255c51986310c72 0x1afc07a88190132 0x3c0e083250fd2)) (q (w 0xc1c100800d0016 0xc9c40a830f060a 0xc8c3e64d1d8382 0x34005800f1a3a) (w 0x65c29e81b09a3b 0x8ec18181230252 0xc943f687e9188a 0xa40168d1d0646)))) (q (q (q (w 0x20540e0806b0056 0x2a8a091c30f064e 0x35c07c87fd09e6 0x1c0a40ac1c1060e) (w 0xe744b84c458b22 0x1cde39b81c09a3b 0x31fc68fc9590039 0x1fd41668ccf0daa)) (q (w 0x3c1bb871b0e6e 0x204239bc00d0016 0xfdc36a89591922 0x1b5263fc805199e) (w 0x31fc3eb85391912 0x2074007800d0016 0x1cde09188050e6e 0x3c39b87231a3d))) (q (q (w 0x73c402800d0016 0x73e007800d0016 0x1b4014802d1a29 0x68457e47378382) (w 0xd9451883cb0fd2 0x20741d587f5059a 0x8d40f2830313c2 0xa4016838b1a22)) (q (w 0x1f4c0e0806d0056 0x2c006868d0e6e 0x1c4440e402b801e 0xac18281e513c2) (w 0x70439b87d30c12 0x3c006800b039e 0x262015c68d0246 0xc141d483a71a32))))) (q (q (q (q (w 0x2d2c10c87c103ca 0x1f3430581d7057e 0x73c0e0868d0056 0x48c007800d0016) (w 0x10145b6896c8057 0x16fc2de849f0a22 0x282c3aa86b70d72 0x1f6c00f83f7133e)) (q (w 0x86a39bc1d70fc6 0x7c1748b6d019e 0x2bf60eb87e30fb6 0x336410d8273043d) (w 0x1f8c3ed801f019e 0x86e1f883f903ae 0xbb41b983750e95 0xb3c4b587350436))) (q (q (w 0xfe41f88afd05a2 0x17dc3e98a8f1362 0x2c0eb87370fae 0x1f6c007800d003e) (w 0x10143a34c7f8fc6 0x1aec5bf849f1913 0x1f6c00f85110a2a 0x101c2204c918fc6)) (q (w 0x1d1c3a1896b008a 0x1f8c3ed801f12de 0x25ac3a08044999f 0x126424f83ed088a) (w 0x32406780d1199e 0x267c13b81d11922 0x1f4c1fb85b90b9e 0x1fb430285f90ff2)))) (q (q (q (w 0x7c015881118fe 0x3c006800b0fb6 0x3d404c402b8246 0x31fe4eb84dc87db) (w 0x27ea667c5910a3d 0x70429089e301ae 0x118c275880493f7 0x26266cc02f0052)) (q (w 0xc2410684250752 0x27ec06b8809060e 0x70466c84030a42 0x27ea66cc4f30056) (w 0x8ec10287d3081a 0x33643fc87370fda 0x48c0e0802909e6 0x2c007802d0056))) (q (q (w 0x326c40a4cd9801a 0x324406782e30fd2 0x28944cf81d103b2 0x8fc3e982b50b72) (w 0x1cdc3f6823b040a 0x704014802d07ee 0x3c006800b0246 0xe9c04c47378056)) (q (w 0x201240ac1c10752 0x20a439b87d719aa 0x3c006800b19b2 0x13cc4fd4c9b8056) (w 0x108c21287fd0fa6 0xa427084630806 0x3c006800b005e 0x34340e04cd58056))))))))) (q (q (q (q (q (q (q (q (w 0x343615a83c899b3 0xe2c5c587ed047e 0x20040918029005a 0x3c1b2802b039e) (w 0xb63fa800d0016 0x33c10083ed0fd1 0xc145a582e70fda 0x1f5c66a802d060e)) (q (w 0xb3409181c10e6e 0x34005800f06ca 0xb20e7cc9b0fea 0x35c2128307102a) (w 0x100c4f385211012 0x2c0e7801d0382 0xb6279800f001a 0x2da433785eb1011))) (q (q (w 0xbc014846309a6 0x279c64f882887db 0x1f341f68403005a 0xac0e7801d1926) (w 0xb6007800d0016 0x1f4c18281e513c5 0x100c211842719b2 0x704007800d0016)) (q (w 0x1fd6680846487db 0xfb6017802907da 0x1c4431583ab04bd 0x1b400680970996) (w 0x16a4385406d8382 0x1f640368cd909e2 0x134c34e86310c66 0xa4037846308ca)))) (q (q (q (w 0x2c00e82bf005e 0x3362036c00f001a 0x35c4048307084a 0x1b4201852113f6) (w 0x20741f687fd09e6 0x324c3e681c1005a 0x34005802b039e 0x1cdc3fc402b801e)) (q (w 0xb3c4b5402b8056 0x1f6c00f82d1005b 0xfac2de85d280db 0xfb615a86ae839f) (w 0x267a232c6790e01 0x16a60eb8a750d72 0x7239bc4fb199d 0x3fc18647f9887a))) (q (q (w 0xfc403687468ffb 0x1f8c00f849d13f7 0x324e2b986de94eb 0xdd453a4c9b86f6) (w 0x26c417682e904f2 0x2bf264fc1d7151e 0x12741f8821b00da 0x44c10a83ce8437)) (q (w 0xaec0ea821895fb 0x26c44cf821a999f 0x48c64e81d7193e 0x3400587cd0b72) (w 0x35c186421b801e 0x3356219852a993f 0x33661b981d905d9 0x25ac3a180db198d))))) (q (q (q (q (w 0x1f6c00f874712de 0x69408a4cc78fc6 0x1b43a087470092 0x14441fc83f707e2) (w 0x33c3f1801f0d76 0x1ebc669857880db 0x1f8c00f83f90e7a 0x334c64885ce99a7)) (q (w 0x1f6c00f81d1174a 0x101467385b90fc6 0x84c0678cd900da 0x86c19987d50246) (w 0x3c00681c10056 0x336403682e90016 0x84c19987d5019e 0x3c006800b0436))) (q (q (w 0x86e01581230382 0x2e962888c911615 0x17fc41484270fe9 0xfdc1f887d7198e) (w 0x10140e88ba507f2 0x34005806d05d2 0x33c0178029001e 0x86c40481230fda)) (q (w 0x14441fc89fa8053 0xba417686bb06ea 0x75c017c7e3003e 0x336406781230052) (w 0x277a014c0cf0246 0x1644532406d8bf2 0x1fd60cc81028fdb 0x20042a08d0f0f81)))) (q (q (q (w 0xccc3e681d7066e 0x70401580290fd2 0x27ee005800f001a 0x2d325d2c1e5199d) (w 0x154c2ad84b702c6 0xe6c313846b0912 0x1f6c0378703073a 0x2cc3dd85410fc6)) (q (w 0x327431886bb05da 0x48c0eb82e50d72 0x27ec40e83330f9a 0xa43f483371002) (w 0x3400581c10056 0x2e9453a4c91801e 0x16444148d0701a2 0x1ae464e85d31922))) (q (q (w 0x75c1b182ed05ca 0x207409183330f9a 0xa43f4833713f6 0x343dd81c10056) (w 0x206240ec00b001e 0x189c318865112ae 0x86415f881113f7 0x3d4244830d03ca)) (q (w 0x20741ad8153012a 0x15043e0806b00de 0x75c19b88010246 0xa43f483330f9a) (w 0x3c00681c10056 0xfe44b6406b8016 0x2db417282e906ea 0x175c35c85bf0b7a)))))) (q (q (q (q (q (w 0x1f8c3ed801f0ba2 0x6ac402401f83ae 0x1f0407a814d033e 0xccc3e681d70a82) (w 0x3401583371002 0xa43f4800f0016 0x2c8c65480990382 0x1f04035801f0c62)) (q (w 0xcdc40081230a82 0x1fa419987cd03ae 0x340e0802b0052 0x183a00fc00b001e) (w 0x17b421284cf13f6 0x7c17e88150be6 0x15043e0821b1012 0x1f340eb83371002))) (q (q (w 0xac01487e90666 0x2c007800d0382 0x34453a86bc803f 0x18f42e9802f0a12) (w 0x7c40685bb193a 0x1fa419987cd03ae 0x2c091802b0052 0x2e0e0800f001a)) (q (w 0xba2006c0cf0b51 0x1f02007c1d1059e 0xb2c16688251592 0x7e005803f007a) (w 0x2592014ccd90e8d 0xbe0ea802b839a 0x1ae0f68ba70bc5 0x252c10c827312dd)))) (q (q (q (w 0x20b4015406f96e6 0x131428f402b933a 0x1ac03740998a42 0xae2dc802f0056) (w 0x258a037c2a119d5 0x1b92091c3f907e2 0xe74382419f86ee 0x28e438041c18b36)) (q (w 0x19bc42487d2839b 0x142625d8c4a8437 0x1bfa382c3171521 0x2c10d47db8b22) (w 0x1f8e0b581508437 0x1fa60bc816d06b9 0x195a402c00b12ed 0x2c4ba46578016))) (q (q (w 0x1de00580769013 0x2742406c00b12f1 0x2c58d48118016 0x19860058660902b) (w 0x21222c2c00b0b09 0x2c020481d8016 0x20b60058b388083 0x24201fc00b007d)) (q (w 0x2c01e40918016 0x236005808c807b 0x23a424c00b1679 0x2c5a2408f8016) (w 0x25b60058b3e92c7 0x2ec24bac00b1721 0x2c62049778016 0x2e0058c5692f3))))) (q (q (q (q (w 0x25c24e8c36307a1 0xc4417949fb857a 0xb2c55b4a398596 0x5400887d494eb) (w 0x316a3eac85d0026 0xb5439a4b1b8b92 0x82c0204b3999fe 0x10840204b3d8842)) (q (w 0x17b459e85ea967f 0x9c01285d6967b 0x23ac56e88d6968b 0x344c14c894a9723) (w 0x20925d2c701139a 0x21940098011002a 0xfd632583f49763 0x17e4620c2030bd9))) (q (q (w 0x61c0ac8b4c9897 0x1af25a6c55b0aa6 0x266409b8c5785b2 0x1d5c4a5876d0e6a) (w 0x2c40ab82a50e9a 0x30e438184c3030e 0x14045be4c918aa6 0x12cc0bc807696fb)) (q (w 0x6e41688964998f 0x142c17682e704ee 0x172435e43e987d2 0x307267fc2e119a7) (w 0x25cc3304c1d852e 0x1cfc3e849738516 0x341e12e862c9a03 0x342e1848d0b060d)))) (q (q (q (w 0x7d268ac6330c39 0x16ba68cc0850efa 0x347e05580a700d2 0x34862338c6908d1) (w 0x2ac05385af10f1 0xb3c5f24d239576 0x814199823c97cb 0x16ba052c0a9014a)) (q (w 0x2a605580a71576 0x1b6a692c14f0ac9 0x27e44324d278ada 0x34ae31c85d09a53) (w 0x8e2696c14f06bd 0x8a41834d2f83ca 0x5941734d31861a 0x34d613983c89a67))) (q (q (w 0x27c269bc6910799 0x34e61958a31019e 0x34ee05580a70b5d 0x26644b786451449) (w 0x334063856b1296 0x1bfc288850d0cea 0x208404d87e109ea 0x9743d14d3d87ee)) (q (w 0x121c0a783591a7f 0x21d42af85610dd6 0xe4c1ce88691a7a 0x21c045838b0736) (w 0x299444080690112 0x14b442e886d0e06 0xc1a034cd1f0a62 0x21f42f98205067e))))))) (q (q (q (q (q (q (w 0x35c20186ff0cde 0x1b0c2798a710a3a 0x3aa375c8710716 0x1d5c288876317a2) (w 0x271c2798a7107ee 0x1bac083853b10da 0x21c4381839b073a 0x208404d82ef00d2)) (q (w 0x1a669488851a3e 0x2242032c57d00c9 0xae430b406980d2 0x26c1e483cb196e) (w 0x11ac2af46eb9042 0x21a40a78d3e9103 0x18a4243856117d2 0x132437e86771506))) (q (q (w 0x19c30888210136 0x29c03280ab0b5e 0x1e8c12e81cc938f 0x121c5568869029e) (w 0x22144e385610abe 0x1be4390806900ce 0x19e03288911a76 0x217443684f5185d)) (q (w 0x164443885310a5a 0x16bc2d9872100d2 0x19444880ab014e 0x21c045806710ea) (w 0x8a430740678112 0x28da0e6c5f30bd6 0x12408a47a380ca 0x75c398815f0e86)))) (q (q (q (w 0xbb400783f10246 0x36c0678a3b0a22 0x1f84436853b10ba 0x271e27988210136) (w 0x32a51bc4870abd 0xe644bf49c7938e 0x2fa66518a869507 0x1e8a4e3c9c70245)) (q (w 0x271c1764d1f8dce 0x310c0678d390876 0x26c3f0885d0a86 0xc9c1b185171042) (w 0x29c03280ab0b5e 0x222438b8d1f00ce 0x33ba4e3c7a30e3e 0x14443b180c901d6))) (q (q (w 0xfdc62a894b0eae 0x1bac436839b0732 0xc9c4e381070a76 0x13cc68f806706c6) (w 0x166c410809b0fc2 0x16bc44888850b32 0x222438b872100d2 0x29c03280ab0e3e)) (q (w 0xd8c69c40698f46 0x21b41fb86e700ce 0x21c4298885d0a5a 0x19405585af00d2) (w 0x1c7c4448717014e 0x19a455640658f46 0x12ec264869480cf 0x1bae1bc83c880d3))))) (q (q (q (q (w 0x255c1f9857707d1 0x1f841bb8d391466 0x14b443688210136 0x223405580a70b5e) (w 0x1e8e55d887100ca 0x143437f83f11921 0xcbc3d149c78a1e 0x14bc2d747a390ba)) (q (w 0x21c455d87a31112 0x271a3d1c0ab014e 0x13cc410809b0fc2 0x2a924e3c7a30b22) (w 0x22344e388910e3a 0x1942c549c780ca 0x344c1ce81908b17 0x1c020c8c0df0b36))) (q (q (w 0x252c552c39b0d0a 0x3246410809b1792 0x6446488ab510f9 0x1cf44b7876d0276) (w 0x1b6c4df849d04f2 0x31c066850d0dbe 0x224469185430a1e 0x162c44287230e3a)) (q (w 0x194446809b0fc2 0x1e8c279885d0a2e 0xe744a5413b938e 0x646410809b0736) (w 0x147a2c5c4c91795 0x25ba4e3c0df0b36 0x26c3f08ab597be 0x223409d85750aee)))) (q (q (q (w 0x260c4344bcb80ca 0x17dc1e48b3d06d6 0x252c380887d0532 0x150c5e581911922) (w 0x22443928d23138e 0x13cc28b88210136 0x4ec2b688750ad2 0x1b0c04380890116)) (q (w 0x1e8c032888d10ba 0xf241d58a94810f 0xae434d82a50e22 0x26c3d4894b09b6) (w 0x226032888d1042 0x44c0c78abd0091 0x22406f81a30a3e 0x10ec1be896f0e86))) (q (q (w 0x1c7444285af0a86 0x29c04d87e1010e 0x15a427985170156 0x1b0c09d85750aee) (w 0x1e8c032888d10ba 0xf1c0678114810f 0x10ec15f804913de 0xddc56683c88113)) (q (w 0x150c4b787430112 0x1c7444285af06fa 0x1f8404389c91122 0x145c05580a70136) (w 0x15d42bb856909e6 0x223442e86c30276 0x167a043c7a300ca 0xe5c044c73f0f7a)))))) (q (q (q (q (q (w 0x26c1e483950732 0x2e941e5408b9042 0x208404d8399022b 0x68c1cb83ca8a87) (w 0x25bc3de85430b3e 0x1f84045827300c6 0x19444686dd0136 0x22e070809914da)) (q (w 0xbe40d18afd03ed 0x1df44b78c531296 0x1d1c62f82d50e9e 0x150e04d88210fc2) (w 0xe542cf89ad05f1 0x2ce420885430102 0x1d2c3de8c5f0d72 0x22c1bc80630e8e))) (q (q (w 0x38453685210132 0x26c3f0808710ca 0x1e8c279885d1042 0x4ec2ba856d0aee) (w 0x21741978065111a 0x22343918a96810f 0x194446895700ca 0x2a0a043c0871112)) (q (w 0x16ca045c31b0596 0x21c610413b8ad2 0x14ec560886c810f 0x21c429880a88637) (w 0x348c043831b0a87 0x14ec30c886c8637 0xc6c2b480ab0b5e 0x21c38e8885014e)))) (q (q (q (w 0x1e8e6108065111a 0x1ef632482bd0d2d 0x135c2218b690089 0x21760c6851b0b3e) (w 0x1c4436c838b0799 0x69c3a982b90d2e 0x19444688210136 0x1a5c36c83cc94db)) (q (w 0x218410285f29507 0x6044328a83057e 0x102453680e90316 0x1dd442e851d0806) (w 0x1d2c39e87b30e8a 0x26c3f087bd0e8e 0x15dc27986fb020e 0x14ec436856d0aea))) (q (q (w 0xc6c2b480ab0b5e 0x150c38e8885014e 0x3084032888d010e 0x1b723dec7a310fa) (w 0xeac434836b1a6e 0xe2c074818110ca 0x27ee15c89fa90bb 0x29b6410809b0fc2)) (q (w 0x1d1c0d383790799 0x223404d87e10ede 0xeac4324a8380ca 0x21a61b5831d10d2) (w 0x1dd40d383cd079e 0x2174536837d0e7a 0x1ef42c587110716 0x13cc083809b0fc2))))) (q (q (q (q (w 0x221418d85750aee 0x150c38d88890e3a 0x3084032888d010e 0x1c441c58a828f7b) (w 0x1bec536859f0f66 0xf3c43487108b3f 0xc7417c43cd879a 0x794102886510bb)) (q (w 0xf3415f88610be6 0x100c2cf818f030a 0x1ef453885210132 0x15b42ba87a310fa) (w 0x150c279831b0aee 0x1c7438d88851112 0x41c032888d1842 0x166c2a1431b810e))) (q (q (w 0xf3618d8891010e 0x14f455d80ab0b5d 0x1c0a053c0a7010e 0xc6c448839d079a) (w 0x1d8c0758c468157 0xe6c0c887570e62 0xf36410809b0fc2 0x1c041e58ba70c2d)) (q (w 0x33fc17282cf079a 0x15d41f485110192 0xddc51989570aee 0x1f84432833310c2) (w 0x272408388210136 0x14ec43684f3061e 0x2ac054853110e2 0x2234043831b1122)))) (q (q (q (w 0x289c4b843cd80ca 0x28cc16585751626 0xfa6410809b0fc2 0xfce2ba83f30a19) (w 0xe643808cb707d1 0x223418789c9079a 0xc6c44880ab00ca 0x2a4298887109e6)) (q (w 0x9cc1e843cd810e 0x31fa1f4c3790dba 0x103436e84430c92 0x221415e8a828a87) (w 0x2bb4052838b0bf2 0x114432854310fa 0xfa4196831d10c2 0x1e9c3a381a706f2))) (q (q (w 0x26c3f087410ede 0x2ac032888d020e 0xc6c44880a71112 0x14ec436853110e2) (w 0xf361e680870152 0x218443285f90149 0x22141e7832d063a 0x1c0443e86770532)) (q (w 0x1dd40c88c91034e 0x2f7c39e896f0ea6 0x208404d87e1079a 0x22244e480ab020e) (w 0x2244032888d014e 0x14c443884f30636 0x1b7a04dc0870152 0x26a052c37b0aee)))))))) (q (q (q (q (q (q (q (w 0x21b427980a507e6 0x2a4298853b10e2 0x196032888d010e 0x21e381818b0a3d) (w 0x26e27d85911469 0x29e1bb82cb05cd 0xc32054c15f0795 0xf8c21940ab8716)) (q (w 0xc6e3348a6a8323 0x1d1a1e6c5b91509 0xe7438143e98c8a 0x9cc13c83d08a3f) (w 0x31c463484668a87 0x19260818d0a8b3f 0x21e23d1c3df07fd 0x2c2c286406580ca))) (q (q (w 0x1f861658b208f7b 0x1a2a410c5b90b9d 0x6d42e848619a02 0xa5c16048658b7e) (w 0x2a3a14bc3cb07a2 0xe3452948698c82 0x21c60fe830490db 0x118243cc25d0c51)) (q (w 0x85c222487d93b2 0x22161bb82e6842f 0xc12444c3991471 0xc44548488d8756) (w 0x25d24ecc3771123 0x1944ed49758026 0x22fc102892e93b7 0x54009881c946b)))) (q (q (q (w 0x1fd2529c0650022 0x283452947f5817e 0x4400a87d2941b 0x313a536c0650026) (w 0x133c0c84a83817e 0x2a161568bb68323 0x31320dfc26d037d 0x28c284426d8072)) (q (w 0x29562e08a548a13 0x3452548c32316d9 0x201c5bc4a958b76 0x2aee01b8b72952f) (w 0x48a57ec03918dd 0x940174123804a 0x2c2e1918b70805f 0x31ca59cc6b91671))) (q (q (w 0x18445974b3d8c7a 0x21161098844965f 0x14924bac06512e9 0x12c11e4b6d81fe) (w 0x25e4367830896e7 0x4c00a8011105a 0x1941d983b113b6 0x2ede38d870896f3)) (q (w 0x4c00a80111031 0xb2c35e4bcb80ca 0x313638d870c9843 0x29d2627c4230a45) (w 0x96c3304a7589e6 0x804182466180ca 0x5b4257858c98bf 0x31a61c385670abe))))) (q (q (q (q (w 0x31be26584a109e1 0x157c0b684ab0b19 0xd62639cc6f0ace 0x7444b34c9184ae) (w 0x2edc4934cef89ee 0x248a680c6bf19ff 0x157c2b48d0113da 0x4045bc8bf09a17)) (q (w 0x2fc60328979105a 0x18ba68ac56d1221 0x444bc4d1f855e 0x674157897980ca) (w 0x28ca691c7110c52 0x542694cd011a2a 0x19044734d37817e 0x34f6038858c9a77))) (q (q (w 0x8dc2b081e1094a 0x2fc40268a83002e 0x1c2436486c50d7e 0x148c1f184cf0a4a) (w 0x348c24541e180ca 0x71c0f180750516 0x784079804b105a 0x2de44bc82af0556)) (q (w 0x11a4388819d13b6 0x342c267819107c6 0x1b146948c6918e6 0x1afc29185250e12) (w 0x157c0b6815083c3 0x6741da4b798ace 0xc4419188ac97e3 0x342e0eb88ae98e7)))) (q (q (q (w 0x71a691c4a50915 0x25cc0474d298412 0x11fc0a3814f00ee 0x264a69fc065090e) (w 0xd624c9c55f08d6 0x8342f64d418512 0x351629785229a87 0x8f26a3c5330321)) (q (w 0x9ec1634d498d9e 0x35360f28aee9a97 0x353e36586c50b59 0xbee1cf82d305f5) (w 0x354635584cb17b9 0x8c603282310099 0x134c355459f8b3e 0x6740604d538c62))) (q (q (w 0x355e07d808c9aab 0xa3a6acc4f31489 0x181435a4d5b8482 0x154c0c48c0c9abb) (w 0x6ec5fc4c0d8ab2 0x56431a87471a06 0x2d241a58349093e 0xb4c4df8caf06e2)) (q (w 0x136460d415986d6 0xdec05486e489b3 0xde415e83c88dcb 0x357e1698b6097f3) (w 0x2dca6b0c19b0ac1 0xaac3574d638c0a 0x359e20185229acb 0x1aaa6b4c14706bd)))))) (q (q (q (q (q (w 0x138c2684d6b8e42 0x66469b4d6d885e 0x269e2ff89a69a6f 0x15826b7c5fd0bd9) (w 0x35ce2bf8d718282 0x35d6032847f00ee 0x120e00d848304c1 0x12226bbc57f0ac1)) (q (w 0x97a244c4cf07c6 0x1944244d79855e 0x35ee18e8aa69093 0x543e04d7d871a) (w 0x35fe03280130022 0x2f526c0c16d1a6d 0x157a5eac065002a 0x19403b880d08f6))) (q (q (w 0x14ac29a81009b07 0x195c3144d858a46 0xe340ac4d8780ca 0x16d425584ee9b13) (w 0xc740ac4d8b8b62 0x36361cc894082b3 0x2a426c7c63915c1 0x2a46398896f059e)) (q (w 0x2f4e032801517a5 0x2dba6c8c3251885 0x16ec6954d938666 0x365602085f09a57) (w 0xb926cbc4250be1 0x36660ec899d04f2 0xd6c12a814700ed 0x253a6cdc06506b2)))) (q (q (q (w 0x20126cec4f709f2 0x19432b480580ca 0x202603288088caf 0x13a03bc06500ed) (w 0x194026404f80ca 0x2036032880c809b 0x2052408c0651021 0x1942c2481580ca)) (q (w 0x5603280148b0b 0x4a008c0650021 0x1944b1401380ca 0x25b6032896c92c7) (w 0x2a4bbc06512ed 0x194663400b80ca 0x1960328972998f 0x329a4b9c3571af1))) (q (q (w 0x35e618c82d503ce 0x288a69ac2791a69 0x23c2511c701139a 0xef26cfc40d0b22) (w 0xdfc03b4da18416 0xe4c1a44da38702 0x369e12c80129b4b 0x30ea0acc38d02b1)) (q (w 0x18cc4834da98cea 0x242433789049b57 0x36be19788a29b5b 0x36c6197831d1129) (w 0x2faa58cc37f1631 0x28cc1398ba502be 0xddc3b983cb12ae 0x51c23f80768ee7))))) (q (q (q (q (w 0xa3a5f5c5610abe 0x306a353c6a70d3e 0x1a0466d4c1b9972 0x36ce16186ae99b7) (w 0x44619880430221 0x8f411d82830591 0xd2c2b48ba89b6b 0xf4c2394ba9937e)) (q (w 0x44009882887a7 0x5c40d74829802a 0x10bc00880409b6f 0x121c3134db9885a) (w 0x1aac14382c69b77 0x6945e24dbd8d66 0x4400a87e4978b 0x370615586b09b7f))) (q (q (w 0x294a6e1c42d0be5 0x371621783a70752 0x1026e3c3770795 0x17fc6cb4dc9885a) (w 0xec41d980149b2f 0x37363c882969b97 0x17ca6e7c14d14d9 0xecc3884dd18606)) (q (w 0x3c6078833e9ba7 0x2d6a5b8c32d16e1 0x13ac50741318262 0x143427a8900941f) (w 0x33bc2864b5b94ce 0x29244cf8b9d0a2a 0x4c6df4cef87ee 0x7b433e85e29b7f)))) (q (q (q (w 0x66405f81048cfb 0x375e15883bc9bab 0x376603b847f1091 0x1da4a7c94f05e5) (w 0x290c49c4ddb8702 0x26344ab4ddd927e 0x25f6165897c9bbf 0x241a6f0c3870abd)) (q (w 0x174a6f1c9091486 0x296c45e4de58b76 0x21a44994de7926a 0x29dc4604de99186) (w 0x7242e94deb9262 0x2f3e5e789369bdb 0x24ba598cb31128d 0x22ea6f7c93708ca))) (q (q (w 0x2b5c2e98b2f03ae 0x37ce27988dc9be3 0x178a6fac4f31211 0x5bc0694df78b82) (w 0x27ca0b7c1290256 0x26342e749f3859a 0x5a40a84ddd9bba 0x37ee21e88e69bf3)) (q (w 0x37f604a80970775 0x37fe1d983b10025 0x37b26f7cdef1289 0xabc3144ded95ae) (w 0x380e5c187009c03 0x381649d8a431281 0x263449c8633127d 0xeb41d780129c0f))))))) (q (q (q (q (q (q (w 0x382e12b81c69c13 0x2cd45474e0d8562 0xff2707c8c31266 0x10021fec44707be) (w 0x24f2223c4550952 0x290447e4455887a 0x1b72254c939127e 0x25ec49f4a41931a)) (q (w 0x2b5c6ee497b9272 0x2f605e8df89bbb 0x23526fcc16b1a6d 0x249a708c3270622) (w 0x4400e4e139bbe 0x337e2fe8cde9c2b 0x239a006c3230019 0x2c2a70bc8e51486))) (q (q (w 0x19e44984b0b86ee 0x18e452d4e199272 0x40e05f810294b7 0x3f470dc4290081) (w 0x387e04b83b49c3b 0xbfe09282ff0259 0x1f9a53ec2cd14f9 0xb341a54e2193a6)) (q (w 0x21144604e2391d2 0x239a712c8eb128e 0x148a713c8e30cde 0x22fa70ec5251c3a) (w 0x38a64748945108a 0x14ac29185371505 0x24c45b588c09c57 0x24ba716c93911ae)))) (q (q (q (w 0x11564a2894308aa 0x38be47682cd05cd 0x250262cc01518b1 0x66c0a84de99bd2) (w 0x1b6c4bd4e3182da 0x38c42b3497b9c0e 0x2432719c0191c63 0x38cc50c4e3594ce)) (q (w 0x1b6a719cde1070e 0x2b4c2b34e379c0e 0x2b5a569c0950336 0x34dc2b34e398be6) (w 0x2fbc4604e3b8a52 0x2fbe47588d71262 0x143271ecbbf11c1 0x39065df8e3f9be6))) (q (q (w 0x390e46e80e1112d 0x38c2722c57f00ed 0x159a718c019090e 0x9543144e4786ae) (w 0x392e50c8de09c93 0x251a726c7e11151 0x5254dc9411536 0xeb41d78e4f89a2)) (q (w 0x1a9c6e08e4e9ca3 0xd4c03b89691bda 0x159c2bf814d06ae 0xf7c22383e718d2) (w 0x17dc7198e4b07c2 0x1a9e6f084af0802 0xabc1558ded051d 0xbfc19f86489bdb))))) (q (q (q (q (w 0x641d481b101a6 0x37b429183bd0036 0xf9c569837f1ca2 0x111c72583df07c2) (w 0x18142fb845908ae 0x160c2be84af0802 0x1a9c7198de1101a 0xbfe12a862c81a7)) (q (w 0x3784353880d01a6 0x34e72583e11c66 0x378a22ccad712f5 0x1a9e291864994ce) (w 0x392c1ef856907ce 0x12bc200845701a6 0x391c31640d39bc2 0x1b6c493497b87c2))) (q (q (w 0x25ec0694ad39c0e 0x72a069ce331c96 0x1afc22c41cb874e 0xf9c20086010bf6) (w 0x34c6f084af0ad2 0x34e7198e4b12f6 0x116649686791269 0x116433786691255)) (q (w 0x1b7c5178ae288b3 0x378e0eb8de492f7 0x37b64ba89790619 0x235c18f838d17dd) (w 0xc7e47589431182 0x23925f7c01102a1 0x19e45564e338726 0x23ac1cf88d69c8f)))) (q (q (q (w 0x394e106830c9ca3 0xc1401e820712f1 0x2e5c0464e55860e 0xfee1fd86269caf) (w 0xc3418280f10079 0x39660a2856081e3 0x5040a58e5700ed 0x18a272dc5611caf)) (q (w 0xdbc1a74e5d9b4e 0x39861cc88c49cbf 0x6ba731c43d11a5 0xccc0814e658326) (w 0x40e1008305061a 0x37b2733c39311c1 0x52c0464ded8206 0x39ae12786289cd3))) (q (q (w 0x36fa736c1db038d 0x2f2c53680130ff2 0x2a6e5fa8a9a8ff3 0x255a3fcc0110ff1) (w 0x39ac03b4bf59a76 0x2ee05d803c9cdf 0x2d065298b411039 0x1432738c2d311a9)) (q (w 0x234a739c51102c6 0x23c12f4e75871a 0x39ba12fc071028a 0x92273bc011028a) (w 0xd3e1a7834b053a 0x14a219ec33d0469 0x71a6fcc5611bf2 0x2ab44704da79b4e)))))) (q (q (q (q (q (w 0x39ee1c988e29cf3 0x239a5accb5911d9 0x19e473d4e7d983e 0x247a73fc7031c66) (w 0x3a0637f89210cf2 0x239a741c39311b5 0x1b6c5718635137e 0x19bc5564e858dbe)) (q (w 0x3a265a588b89d0f 0xc12434c8691185 0x2343fc4e8b841a 0xf2a746c08f0122) (w 0x37ba747c8d10732 0x4a6f7c8d50732 0x5342b14e0b9c16 0x3a4e1cc88d49d23))) (q (q (w 0x22cc4838b6b1191 0x2a944b84e95920a 0x4c1038e0a9d2f 0x382c15486b09d33) (w 0x9741b04e9b8026 0x23d438a88c69d3b 0x3a861cc88ce9d3f 0x2302751cd8d11a5)) (q (w 0x8240094ea583ae 0x75c38242099c16 0x382e49b88bb11a2 0x23421fdc5f707f5) (w 0x34e44514ea78732 0xc1411781c69d53 0x18e44904eab83fa 0x3abe0a383889d5b)))) (q (q (q (w 0x3ac633c89f911a1 0x241a759c24d06b1 0x3ad647b892b14f6 0x17ca540c3771501) (w 0x1bfa75bc261055a 0x13cc4854e7f9cfe 0x3aee2dd89389d73 0x22ea758ceb10dfd)) (q (w 0x3a8a75ecaff0eaa 0x381c4ab4ebf887a 0x15a41f38e409d83 0x3b1625784009d87) (w 0x393a763c5fb0801 0x103447b4e4f849a 0x148a764cdf70bce 0x26fc71f4ecb8b46))) (q (q (w 0xe4c5ac4e3f9c6a 0x115c5fe85229d9b 0x3b3e6f084af0802 0x15a41f38df11c69) (w 0x31a42bf807705fe 0x10043028ecf070e 0xbfc6ee8de1095e 0x15fc03b838707ce)) (q (w 0x37766f084af18d2 0xf9c6ee8e3b1c7d 0x100422b8bfd0ad2 0x12bc634857f070e) (w 0x393c1ac4ddd9bc2 0xdfc2238bfd01a6 0x37742b3814d101a 0xe1c6f084af07fe))))) (q (q (q (q (w 0xf9c3028e409c7f 0x100422b8e3b0ad2 0x160c71f857d17fa 0xe1c6f084af1bba) (w 0x390431386489c83 0x15a41f38e3f1c76 0x160c200845717fa 0xe1c6f084af1bba)) (q (w 0x38fe53389049bbb 0x29ce291853114e5 0x15fc03b82ff1c6d 0x17dc2918c691c6a) (w 0xf9c1c3840108ae 0x12bc5fe8ddd0ad2 0x17dc3244e379bc2 0x14ac2b483e70802))) (q (q (w 0xf842b3816d1a6e 0x16d2720c4af17fa 0x100463484570e4a 0x64c72083fb088e) (w 0xf842b3816d02a2 0x12bc71b8e4b0032 0x1a9a1fdcddd1bc2 0x100417f84570bee)) (q (w 0x15a41f38bfd070e 0xfec4068ddd095e 0x14ac76144479bc2 0x160c1f085671a6e) (w 0x15f42238e4b07be 0xfec25784010bfe 0x159a1f0cddd1bc2 0xf821fdc015029a)))) (q (q (q (w 0x377476380d30e22 0xfea069cde1095e 0x94412680410852 0xe221f0c567029e) (w 0x1dcc49c44298512 0x111e43f88471016 0x5222bc0751a79 0x25e466a46a78902)) (q (w 0x318c6ec4bfd802a 0x19845fe814d1aee 0x34f60c8852a99ab 0x38045fe819d0c4e) (w 0x391266acb2319aa 0x38045824de18af6 0x2f4e0088bd2960b 0x116e2d9845b0b61))) (q (q (w 0x38de631800b06b5 0x37840bc84a50b19 0x260c631835b0ace 0x15a44404e41829e) (w 0x51c23d80769c8b 0xf92725c5610abe 0x5340094e4f883e 0x4a761c3610566)) (q (w 0x2512763c3a9074e 0x11643804e939d26 0x3a8c3378ea09d9f 0x1372768c7030dfe) (w 0x11062208443092a 0xd22769c1850225 0x3b4a76ac36f059a 0x2f8c1a44ed3831a)))))))))) (q (q (q (q (w 0x1cfc3d684409daf 0x32bc3188ed68883 0x5b42b34ed986de 0x3b6e2428b7882db) (w 0x3f407f803d1cba 0x14ac22785249dbb 0x178276ecedd1dbf 0x11ac30e4ee18b86)) (q (w 0x2392772c55f1dc7 0x24d2773c8e30cf2 0x102774c92d14a2 0x264a775c0fd083e) (w 0xbb24c9ca2f0ad2 0x19e44c94eed8a16 0x3184238898e9327 0x18ec3af877707aa))) (q (q (w 0x2dea777c26d0ba6 0x63c3ae4b7b8d06 0x37842d64ef1898a 0x32740eb8eee9de7) (w 0xa842628bad0726 0x3c0fa4eef967a 0x29243a3877d01a2 0x217c3a980850732)) (q (w 0x131401b8b3d1dde 0x151c4d982a1031e 0x1bfc52a832715ae 0x3bbe52884650cf2) (w 0x3bd6421887b0eb9 0x3bde275852d0b59 0x64c77cc167035d 0x38dc77dc53b0327)))) (q (q (w 0x1c8427585ad0b66 0x1c041c5891f0afa 0x15f439086f89dfb 0x344c1e5891f06c6) (w 0x2d8c65b8ef49dff 0x21ec2a386fd1dfe 0x19fc34088071086 0x3441ba82ec9deb)) (q (w 0x3bd4381839d16c6 0x210c43d8efd0cfe 0x75c74488e3100e 0x18c431e88b90652) (w 0x183477788b9193a 0x5b1c6c115ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,120409208225946),(6,4899282969),(7,3758383124),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1148524568480202803),(20,117268608659935207436189700),(21,1148594558451811162241908863297452767048679428),(22,14351864154960192126980),(23,188186834760201105790816354310),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(49,15089778950057228369924),(50,71637525624150771287539875),(51,69826572542011),(52,62129655504975),(53,3800470662737129971748),(54,132506654793897),(55,15786022664454862465661105825210482692),(59,13691617436),(66,14942214005766452543494),(67,572008835561701407),(68,311989605208896916046913601542),(69,69824827285529),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,47834259382294),(77,572013783632502857),(82,1024029),(83,68723235282964),(84,418868854232907805),(85,100616455241791),(93,106663500767381),(94,102265185853589),(101,1946361878),(105,129758010237125),(106,10470228117),(117,10256632915856673923090),(118,10256777031044749778962),(119,10256777044239291965458),(120,74960559008592153927794850),(128,819742003801809042),(129,64684541936385620895318171),(130,963870386419851410),(136,4464440851152175808532),(138,970583376482177411904450985990),(141,14428987415),(145,2545817330752501710854),(152,15121510078609214046209153087049875460),(157,1153045213624926301),(172,37783396483962196598063108),(174,34088618950685),(182,121510733365405),(183,7969822186296669520008),(200,126457461932231),(201,10805797016),(207,8389492828),(211,1297054836638056472),(215,88521290514584),(216,123156108132508),(217,140204712927422),(223,1342132618984276011),(224,69826371051551),(225,11476992165),(229,579413671530262612657850040474),(230,9150666051477522923705),(231,4899495972),(238,1135039063264952522),(239,11275640994),(240,77078208559971686684491991),(241,11544101029),(250,10846928735012546469922),(251,10847144907794660253730),(252,10847144912193109418018),(260,8523323606392395554974),(263,819750800968704162),(264,1035923583082487970),(267,2951807851953010319397),(269,7158066364011812626543),(280,101716705083529),(293,14647174186978827886626),(303,66195846798365096429199515),(310,14462675234789779685392),(318,15772237997),(331,91882494631631095138156576),(335,151101157320956625369071994945446367854598),(352,11216124826914795126824),(355,97318457409704),(356,131953275027628),(381,571989591960371222),(383,1062978718233223341),(397,572019282331656233),(399,76171477256712379035877500),(413,3959873568),(414,614073272104356195530674733192),(418,12818833518),(423,737844302162181460226912567322),(438,51131250573341),(440,68727060521005),(446,8389533741),(450,16912982202),(451,1663173),(466,571987942693027871),(475,139650796044470),(476,1040435979809480854),(480,2324564503652676583444),(482,34088820342816),(486,60480052191273),(489,12175729348854992699467),(496,66196621633689181108936875),(500,117269973957713831009583108),(502,1085497268139327537),(505,68724980293705),(506,68726054035529),(509,8080601756871784095918),(510,15637995717),(511,13691822274),(512,13691846853),(514,3758506013),(522,12027664488512367419458),(523,12027736546106405347394),(524,12027736550504854519879),(525,12027736550504854511682),(532,138551150026908),(536,963883583378350274),(537,1035941177416278210),(538,1035945575462789314),(539,1035945575865450695),(540,1035945575865442498),(542,69827377897575),(544,2271823016320594566124354790293510),(547,9298212925288521121848),(554,9372081032906099441784),(555,138553499295917),(556,1080992568865448047),(557,9445782428162291474592),(562,69826169856062),(577,7637866384454172639403),(580,119860459299015),(584,423388398255448090),(596,9298240005716466172002),(598,1153054011328929968),(614,596758434119163686108693807280),(620,62127574949958),(621,1513254010252525640),(622,1513271052884099148),(630,1008921229322191048),(631,1080978823360118984),(632,1080987069898670284),(644,14462675240287337824262),(655,8523595807),(671,9445854489053589078169),(672,8120655908),(673,59927142178848),(706,139103322218668),(707,69824827342879),(708,5369307206),(709,61028734484559),(719,2776770847971051732626157993881245964991602840),(724,40135932846100),(739,68725651423282),(778,38387416644891793995292722),(779,193132549993065123368197554182),(780,68727060881481),(781,90069069184355891866329122),(785,817073675336435017756311044138),(804,1080992567791419460),(811,139104127639708),(815,138554573168874),(816,129205368479919),(830,481941791554527273),(851,986399931912011934),(881,5839028249),(882,563009331210420253),(885,562984042040262701),(898,66524480462884),(905,17114833145),(906,69826169856055),(908,17114800369),(918,34088619008022),(919,1040435979809530006),(920,14499438098204019703812),(921,14499451609002901815300),(922,14647012050793696116740),(923,69825095983126),(924,14794586003383372529668),(925,14942159955973048942596),(926,14794631044877875544068),(927,15089787958356128956422),(930,3252489),(931,14315015698961427202052),(932,188180185373013794954013704196),(933,14610163604140780027908),(934,14794640053176776130566),(935,14942204997467551956996),(936,3186967),(937,14351918195407746891782),(938,7248314409),(939,14610172612439680614406),(940,3186983),(941,3186987),(942,235235811468354868127023104006),(943,3219755),(945,3252503),(947,3186971),(948,3219739),(953,38388006738036867981164548),(955,3219787),(957,3800421137436625002521),(959,3350823),(960,3219821),(961,3318091),(963,3285291),(969,106663500726277),(970,3187015),(972,3252551),(974,3187019),(975,106663500726289),(977,13691838661),(985,3187039),(989,981891382267494490),(990,7248511044),(992,873800593164091450),(995,2515296122368746694291070814126084),(996,3187055),(998,873790697559441448),(1001,1035934577795940454),(1002,927837191354384408),(1003,900826588974825544),(1004,1053948976305422442),(1005,69826371084375),(1006,16107577515),(1008,47832917008409),(1009,851282594758877330),(1010,1144020968852832382),(1012,995399983804268701),(1014,572019282264416343),(1016,495452590437032015),(1018,117658147291287),(1020,628949711139081997844359790750),(1022,968378385771577503),(1024,1116999371088609400),(1026,1139541013624758459),(1028,129205301231772),(1030,139103053766828),(1032,139104396091548),(1034,132507057873052),(1036,1135013769598091388),(1038,127006613454994),(1040,7248601156),(1041,123158322757778),(1042,873798394140835894),(1044,963883581633183830),(1046,972895730032459922),(1047,56628808704041),(1049,1058466322244468931),(1051,1400997),(1053,508939747201572905),(1054,4026941481),(1056,4027015209),(1058,131949918642217),(1060,132506923384988),(1062,8043600154838470156311),(1064,1053968771675201647),(1066,1157557611157856458),(1068,69825297080375),(1070,544969643463589910),(1072,2555858464789129534723152861593606),(1074,7248076835),(1076,9371702663459472547943),(1078,32439351566358),(1080,855785096552456355),(1082,981897980142665818),(1084,129758144192675),(1086,534852968530378137405884260450),(1088,14765744203),(1090,68723235242004),(1092,8523276326),(1094,1148520721666203814),(1096,4026982436),(1188,65288746528717261354745992),(1189,14462598659850004201478),(1190,1582191371073917402547305542893572),(1191,140209296483178105209543627164724060356612),(1192,986402131136774339),(1193,15034024005),(1194,127008694264009),(1195,1024108),(1196,1024113),(1197,69826370822199),(1198,129207382008015),(1199,2761035),(1200,15906152546),(1201,129205368479907),(1202,1541626551262151142884897198227460),(1203,1541626551262151111359699806633988),(1204,1062978719374139562),(1205,14351864145614343290884),(1206,1085496715363246236),(1207,14499483139698522718212),(1208,1582216129875072045039775274549252),(1209,860282098304696475),(1210,113261375971486),(1211,69823399079013472785457310),(1212,113261375897751),(1213,128655343722588),(1214,463904850238169129),(1215,3210012722792375926809),(1216,114363102478407),(1217,120960977428627),(1218,17114292383),(1219,15033630741),(1220,2089303614319446410256819423412228),(1221,17114833137),(1222,131957099831405),(1223,60480320782378),(1224,1024107),(1225,986358145771987047),(1226,62129789820970),(1227,129206173786275),(1228,1769969080590188548),(1229,6577414194),(1230,7248601124),(1231,6577266724),(1232,68723436617764),(1233,17614096474918247351157474233877225490),(1234,745477),(1235,1040449724912836774),(1236,463924643528065103),(1237,3758505989),(1238,69823149498407),(1239,3252519),(1240,6912770084),(1241,843781),(1242,495452590436900937),(1243,69826572509246),(1244,34088820293674),(1245,1121496923871953046),(1246,1040432681274646678),(1247,8389361723),(1248,109407246106646),(1249,9445818463006959984816),(1250,712709),(1251,572004986935042073),(1252,69824827506767),(1253,68727060881444),(1254,8523472958),(1255,1040450275608436886),(1256,103907607314464),(1257,3758301189),(1258,123709488177302),(1259,8523489359),(1260,8389058596),(1261,113262516822174),(1262,132506655056073),(1263,127558852468905),(1264,69826572509222),(1265,6912786470),(1266,7382818886),(1267,69826572509254),(1268,1884165),(1269,69825901346895),(1270,8389533788),(1271,8389533756),(1272,4563820564),(1273,68723637968922),(1274,8389533755),(1275,495452590436966473),(1276,8523595831),(1277,2292105426830165765949484571869188),(1278,15571148839),(1279,8523726903),(1280,128651249950725),(1281,752135226389880882),(1282,15502729255),(1283,972895730905194646),(1284,132506654941350),(1285,6174613540),(1286,1044962120633270430),(1287,9445818456958035034265),(1288,9445818460806728736944),(1289,118211527385238),(1290,76472638732914563931914398),(1291,2693476858882863341588),(1292,14832672962),(1293,127558852731075),(1294,127558852731087),(1295,127558852403363),(1296,70126220762173494508462216),(1297,2576143350272859703850055873200134),(1298,7248560201),(1299,34088618967085),(1300,6174687257),(1301,68727060914268),(1302,68726658187337),(1303,8389484636),(1304,32989107339289),(1305,1024092),(1306,9150409311109021220904),(1307,129207382008003),(1308,4161200166),(1309,6174728217),(1310,15905644580),(1311,34088618926117),(1312,131957099831356),(1313,7584178244),(1314,53881573171255),(1315,8389484604),(1316,876621),(1317,205521017735412419855581757444),(1318,53881573171219),(1319,265743168031834134),(1320,69826169856038),(1321,127007418859678),(1322,69826169856070),(1323,8634062628077853401235),(1324,8634067138824441004226),(1325,8389484585),(1326,1044962120432017571),(1327,127006882062499),(1328,6577381426),(1329,6174728212),(1330,69826572542046),(1331,6174728260),(1332,6174687305),(1333,62129789829161),(1334,1035941175671111782),(1335,7584178249),(1336,6308945942),(1337,69823768085960788761034910),(1338,6912925751),(1339,6912770089),(1340,12684599388),(1341,56631157776457),(1342,4161232922),(1343,60480052191267),(1344,68723235242025),(1345,100065961246871),(1346,102266125508775),(1347,30789681315865),(1348,15905603652),(1349,127008090284227),(1350,6577225769),(1351,7248601129),(1352,7971175161069866637179166232985604),(1353,62129588461638),(1354,62129789821002),(1355,569483248557709473859642834972),(1356,14832607357),(1357,9372081028507380990020),(1358,8634062628077853696147),(1359,544969643463688214),(1360,69826169856094),(1361,463918595878494230),(1362,8523669551),(1363,140210792108072183817460617516317384163332),(1364,7584178212),(1365,60480052453449),(1366,8523726907),(1367,6174761033),(1368,17114734817),(1369,127558852354211),(1370,14499703833672449916932),(1371,6912884786),(1372,1810557),(1373,2089281327771039405301756061679620),(1374,508940846511759392),(1375,14832083052),(1376,6174728265),(1377,572019281995948105),(1378,14832083003),(1379,62129655382057),(1380,1148520721598955670),(1381,32989308715044),(1382,2089023),(1383,1582161660512826952449269436645382),(1384,1148556460089540832),(1385,1135039063198007388),(1386,6577340475),(1387,15705358435),(1388,12483739699),(1389,119860189937733),(1390,265743168031834150),(1391,32439351566374),(1392,7248601161),(1393,1053944575775555645),(1394,13758865594),(1395,423386199232225359),(1396,69824827285535),(1397,571990141984759834),(1398,1040435979876753577),(1399,7382818854),(1400,136355617022187),(1401,855787295844081821),(1402,94015828377707),(1403,1058450378654703779),(1404,70125667467947571225632921),(1405,855787295844130979),(1406,2089303612203088261587729672962052),(1407,7248633924),(1408,1269909),(1409,1153058407294771353),(1410,1062978717293699247),(1411,2287648496959042740265),(1412,68727060914236),(1413,68727060545577),(1414,51683154124870),(1415,69825095983174),(1416,391843957598208031),(1417,499930348655099951),(1418,1067481766225600674),(1419,129758144356557),(1420,1139539911093215405),(1421,59930027982904),(1422,8744815157811736830106),(1423,123709488177350),(1424,391847256133091353),(1425,129758144454863),(1426,127008023109798),(1427,138552223965340),(1428,138553499295933),(1429,102266796236894),(1430,7181393970),(1431,126452226678852),(1432,1144052859521712196),(1433,4169450608248899780682),(1434,1144042956669296749),(1435,8523595835),(1436,14647012062340782800900),(1437,132506654941382),(1438,876589),(1439,1040442028197167250),(1440,8523323612441722732690),(1441,1053942376752324662),(1442,884741),(1443,562982392772878384),(1444,279255616248537126),(1445,483369),(1446,127961291594075644193300841144209903845382),(1447,126458199302230),(1448,1035945567811420210),(1449,6174687309),(1450,1237808428613900994150928904167164654137769990),(1451,12027736546106405347397),(1452,1144016572148334655),(1453,119861129478212),(1454,104465954168855),(1455,139649252048955),(1456,7181320242),(1457,41210956509473238913629365550755815531),(1458,58830784970802),(1459,571989592027619350),(1460,62129789599785),(1461,572015983460802601),(1462,118761685704863),(1463,968378385838825625),(1464,544997681480040489),(1465,70125113957525223174881433),(1466,53882177216562),(1467,118761685704857),(1468,986399381552087186),(1469,21103746035580492607337230204225503236),(1470,14647124667723489001476),(1471,1751945887061426180),(1472,45633491058724),(1473,1080990369439539311),(1474,16711942268),(1475,6107578445),(1476,12175328524639866028107),(1477,66524480495657),(1478,495454789460140074),(1479,2693476862731758125081),(1480,76169189644240363620548646),(1481,5838921759),(1482,3959881757),(1483,129758144077987),(1484,128657222557782),(1485,7248355364),(1486,753683),(1487,698092031129903154),(1488,851265545885409330),(1489,633901773380059441153266114610),(1490,118479416074478498493890566),(1491,499930348118155300),(1492,8080236888327092396082),(1493,136355146301539),(1494,3758432273),(1495,5503524884),(1496,927841590474686518),(1497,139652339056723),(1498,14497275927),(1499,17114800353),(1500,1769960285570908164),(1501,1080992568462794863),(1502,1053965466630742119),(1503,15033761851),(1504,127008023060646),(1505,4899520520),(1506,30788271939592),(1507,1769960285772234756),(1508,69825901289551),(1509,1135020367473262716),(1510,136903627563161),(1511,9150639029325103300719),(1512,51682885148691),(1513,1117005968963780728),(1514,7600842277073078861864),(1515,14499546182396724600850),(1516,283757564930498568),(1517,1148547110146531482),(1518,1008921229322182856),(1519,1024045),(1520,68726389317673),(1521,15839617067),(1522,30789077327892),(1523,900763910636969992),(1524,3652824652553616826388),(1525,1058466873409495212),(1526,21103746045484012921620272403418497028),(1527,7600896323567142273179),(1528,860289795624386711),(1529,127006882062511),(1530,131953878605882),(1531,1058450378587496602),(1532,563012079989489709),(1533,1053954476615459010),(1534,8486470661089399259294),(1535,2287662005008608698387),(1536,136904701567177),(1537,1157564208227508426),(1538,6308945990),(1539,1582191376212774491127563522457604),(1540,463918595744276548),(1541,60480052076579),(1542,698225990808482368784529850389),(1543,9150666051477522923688),(1544,50033282621513),(1545,7583932457),(1546,200569863221943472370722406404),(1547,69826572542014),(1548,5839142919),(1549,47833923788870),(1550,69826572066863),(1551,131952670662715),(1552,6577340471),(1553,7584202769),(1554,69825364353097),(1555,1747441190875791432),(1556,1053968765165641822),(1557,7584178217),(1558,117661368910023),(1559,5503524889),(1560,4026941465),(1561,68727060693040),(1562,1342130966160039973),(1563,737844302235972945069583220773),(1564,51683221266458),(1565,69826371084367),(1566,13422329873),(1567,69825901322319),(1568,127558852403369),(1569,32989107134483),(1570,69825095983166),(1571,47833655304214),(1572,252231819058339862),(1573,132506654728361),(1574,140204444491966),(1575,118761685901513),(1576,17115392637104586048578121610167451652),(1577,1927017100693637863179502787624964),(1578,671779),(1579,53881573171235),(1580,123159128162462),(1581,54429852565540),(1582,59377654890532),(1583,855785096552505513),(1584,1342104577746755623),(1585,104466155413658),(1586,9371630605862884007959),(1587,77380144799410672119652512),(1588,138553499279557),(1589,72846340934460285912662152),(1590,5503483929),(1591,131956429430987),(1592,75264524574546076341141640),(1593,12215189561),(1594,860289795624386715),(1595,55617339931267281554931848),(1596,8855310942778535420013),(1597,170849024859902946555495235588),(1598,170849024859871421358103642116),(1599,1513279301301706828),(1600,75264229494198190269325506),(1601,139104396075210),(1602,69825095983159),(1603,5839069209),(1604,117268608659947303674707972),(1605,245135098992517561557031370756),(1606,7248355348),(1607,508937546970218532),(1608,855787295844196515),(1609,68725584134173),(1610,572004986935435337),(1611,1751954682080706564),(1612,88514847277112),(1613,8389353501),(1614,7248560169),(1615,104465886920727),(1616,1024091),(1617,54431328804884),(1618,53882311450674),(1619,571987942693027878),(1620,129758144192687),(1621,571987942693027887),(1622,3758506029),(1623,8389492795),(1624,69826572378191),(1625,4169450580208131653679),(1626,5838970909),(1627,47832917016605),(1628,5839134797),(1629,32439284416534),(1630,17114833121),(1631,572019280922140734),(1632,6174760980),(1633,66524480421913),(1634,1153060608667254845),(1635,130306960498860),(1636,120960977428639),(1637,12175256455500821782597),(1638,8389492813),(1639,30789345812518),(1640,51132458631204),(1641,59928887050277),(1642,4888645093211473689724737465942203),(1643,68726725124165),(1644,3758465044),(1645,117572721930475793989894150),(1646,17181958207),(1647,75264229494189392565485730),(1648,205521622272109204564518944772),(1649,4026982425),(1650,1148521271623278762),(1651,68723235242009),(1652,1135013769598091356),(1653,15786022664454862723915522857144205316),(1654,314463973982547148126529126406),(1655,264948790484181633768878030852),(1656,123709488029849),(1657,8389353492),(1658,8389353532),(1659,140203907621054),(1660,1153045214430625825),(1661,12396716462477425541128),(1662,6577078291),(1663,140204646015100),(1664,17114800252),(1665,32989107314727),(1666,32989107249187),(1667,1062978718233223331),(1668,6577340435),(1669,102265856147493),(1670,97310940299320),(1671,17114292407),(1672,131954214576300),(1673,8523096095),(1674,123159933067357),(1675,5839044630),(1676,1582161660513195954890786157494278),(1677,1013428126947401881),(1678,21103076649220552562976365720838914052),(1679,129206173819055),(1680,574473699433001613256558190728),(1681,1053963822665654466),(1682,990912328102273171),(1683,8389492827),(1684,1040427732599865507),(1685,8389484580),(1686,986391685037899923),(1687,8560081976655388672039),(1688,1049443179064270998),(1689,418865555026714644),(1690,59927544922157),(1691,102265051635863),(1692,66525017374745),(1693,1080966173539803194),(1694,1035946125419937942),(1695,586854611093760847591421329563),(1696,855786745148817573),(1697,127558852468911),(1698,136904298913990),(1699,9187514495933093601479),(1700,75264192537638754862809224),(1701,97318457401512),(1702,11208081511),(1703,1121524415421186256),(1704,77380144848956865627381960),(1705,1153054011328143441),(1706,860274950338150547),(1707,968380583385489559),(1708,53881908715575),(1709,8707709976289488437291),(1710,77380144848943669944123561),(1711,58829375496247),(1712,120960977461407),(1713,72845197051658138817970329),(1714,8892393620597372346543),(1715,14497275975),(1716,986391685037899933),(1717,9335137998565172584656),(1718,8892371098751414689994),(1719,136904701190310),(1720,120960977199261),(1721,123709756268701),(1722,8670983144969795371167),(1723,123709756252314),(1724,69822679687203),(1725,164713781164942721221524460351161785958404),(1726,164713781164942721221413779886719528648708),(1727,927843789497942074),(1728,121508518387863),(1729,1139531115335614620),(1730,7933005284084074922130),(1731,139103992889500),(1732,37783101092860988099788804),(1733,77380107905920325006196896),(1734,1144046254264148023),(1735,68726658228297),(1736,4026736659),(1737,968378385771602073),(1738,8560329688378923827346),(1739,1040445326866325670),(1740,56628607336493),(1741,8670956115124821655739),(1742,255040736181485135105280311300),(1743,65893836438640557743071303),(1744,76775312801574203954585758),(1745,139101912670395),(1746,571990141984718890),(1747,8670897547437199876254),(1748,69826572410959),(1749,1053959968133062742),(1750,8855473100951147896918),(1751,1053925883809447993),(1752,100065759666233),(1753,8892393620597372215465),(1754,72544109294885952004866184),(1755,103914654646424),(1756,8523364145386782736542),(1757,129758144454851),(1758,9445818460806795608232),(1759,1144027566728003710),(1760,9445818463005819003055),(1761,127008023011494),(1762,8523364145387923792055),(1763,68723637944352),(1764,1040449724778561682),(1765,1148531167764930743),(1766,122105640121996824505810976),(1767,69521315229589801582944358),(1768,1040440378393026711),(1769,17114259615),(1770,117659959255191),(1771,1144019320927740062),(1772,1085496717510803612),(1773,1139522868595876012),(1774,1062977620600905925),(1775,16108044413),(1776,123709890977964),(1777,7181205545),(1778,7181205540),(1779,1080992564704575596),(1780,9372026979810133655677),(1781,1135033561209864260),(1782,64685132263725575039074459),(1783,76775940184558281388187768),(1784,1053968767917203524),(1785,117660227100730),(1786,131955757547603),(1787,60480321019942),(1788,66499000725604619693564090),(1789,8855274894738653503546),(1790,139651869827258),(1791,1148531167496429731),(1792,129758144225455),(1793,1080990369439539262),(1794,1144046262451945540),(1795,138554573144173),(1796,1148531167496462499),(1797,9150639002939575582780),(1798,860290344910356643),(1799,9371999958212369432701),(1800,16644489273),(1801,138554573144288),(1802,72543150109230114912059504),(1803,1080992565912174650),(1804,9298212981914779746415),(1805,968387732694122642),(1806,972895730905047202),(1807,932350138709885086),(1808,10201006085),(1809,9150422796065487421466),(1810,9372081028504428544124),(1811,8855473085557985108026),(1812,9372063014105919062136),(1813,1121514518004285595),(1814,76170960747876115205316732),(1815,9371783728248402673684),(1816,8670965130570749173946),(1817,1053944575909773375),(1818,1135024762163789892),(1819,120409275457690),(1820,128656149364835),(1821,66196658585725773689602204),(1822,15033909416),(1823,1035945568885243972),(1824,1135027515372822675),(1825,7896044216645155479575),(1826,14697603147),(1827,69826169856059),(1828,129758144192685),(1829,990912327632511148),(1830,9297843628468534231095),(1831,968384984049549507),(1832,9297996782744386895935),(1833,1040435979809579158),(1834,62266837902639098355761298),(1835,71335294313378246397517979),(1836,120960977182867),(1837,71335294317890093033472159),(1838,1062978718501462174),(1839,562982392370118682),(1840,837769594772381754),(1841,8855256880340144021558),(1842,88521156288664),(1843,123157785600063),(1844,986394981894971547),(1845,129758144094381),(1846,779216205366214819),(1847,1062978718367342748),(1848,1116992771199557683),(1849,5503483933),(1850,1080963973643755579),(1851,584378731015203607185213055123),(1852,123157785600110),(1853,1035930177400258623),(1854,1080966176425631856),(1855,1053968769125179486),(1856,1053968771675316318),(1857,900822188578897983),(1858,1080992565912641628),(1859,69826572509243),(1860,126455112319035),(1861,1040435979876753583),(1862,76776087785532469634416786),(1863,70728875634314067816415264),(1864,990912328102273183),(1865,1144050657008746559),(1866,70730646913600100204798038),(1867,21103583714416332946942206356913963012),(1868,7600900832114974679198),(1869,5192893616968061312465120770941086),(1870,1058450378587398298),(1871,8486403093895949672520),(1872,1035927978377003071),(1873,1144046258962169919),(1874,138549740404773),(1875,1053942376886517823),(1876,8633760840166998048828),(1877,8597038522894575280291),(1878,128657893859437),(1879,9298145405384407744667),(1880,1053942376886493278),(1881,855787295844196525),(1882,8634112172071532183646),(1883,8634116666873188016290),(1884,136353804124243),(1885,138554169589859),(1886,128654135623748),(1887,76775644802409292737863743),(1888,138554573144189),(1889,542280003897311731716694786211),(1890,14832697541),(1891,927846539149631651),(1892,8633977006901596708902),(1893,1157548814125162694),(1894,1144016572147818555),(1895,1080992568865447998),(1896,9372026979811073187934),(1897,427872753006354440),(1898,68723637968938),(1899,8707921582792227905586),(1900,1058414636070035506),(1901,8670956116773820416146),(1902,4787230568708267983621621926019255),(1903,128107534688406),(1904,60480052314179),(1905,914291204744372322),(1906,8117553741230985011298),(1907,8634112156673470488634),(1908,8855491124145750409254),(1909,7933005284633897877655),(1910,418872702523605028),(1912,235235811468323352276554088454),(1913,9445746396066469249196),(1915,9445818456959310553289),(1916,88521290506392),(1917,1013429226660176027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2178986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b455d8bb91a11 0x1bfc38084c5031e 0x1ac60585e10bc6 0x75c19485d307e2) (w 0x344c1ba83ca9ddf 0x1efc3e287530e9e 0xaa77acd350c9e 0x193c02e8d9905a2)) (q (w 0xae19487530f7e 0x1a0c015839d1de9 0x327424e806b1dde 0x75c19485d307e2) (w 0x202c49588bb0057 0x1b5c5b1887f108e 0x2d8e56b868d0d82 0x131428c83db0829))) (q (q (w 0x126c0b28c5287b7 0x2954552846504ea 0x34ac5978a2f148e 0xf6c0de86bc8a33) (w 0x1d5c3be879903ea 0x13141cd818f010a 0x2bbc52a84650e2a 0x13046654d2b8cf2)) (q (w 0x3bd60a385609ddf 0x3bf61fc857514cd 0x3bfe1fc864b0b9d 0x1c0f484150bc9) (w 0x15dc65a86de800f 0x7a62cd894b12de 0x377268ec0a51a39 0x1baa544c3e71512)))) (q (q (q (w 0x11fc25a46eb8576 0x14ec73285609bbb 0x1be422d85ad02e2 0x19442be872109d6) (w 0x3c064068bea9ccb 0x2eb2781c1e90eb9 0x13147814bad8652 0x63c57785e1006e)) (q (w 0x3bfc55289b30dfa 0x342439a4f038b72 0xfc43cb800716fe 0x174c4b787470e96) (w 0x2f844d981d7014a 0x10ec0f485b91dfe 0x16e477f8aa51366 0x151c5f08f03139a))) (q (q (w 0xe401b85e4800f 0xac2dc80071a13 0x26cc308868d175a 0x2082003c5b91a12) (w 0x1b7a66bc64b19ae 0x1e7a054c37b0152 0x9540a78de1146e 0xd8c1ac8af706b6)) (q (w 0xe2c1c983d110ce 0x12d2782c0a1013e 0x3c1e329847f0af6 0xf3a784c6d90a1d) (w 0x3c16050809f1e0a 0x38d4785c49f0b9d 0x1a145774f0d87f2 0x1c5b141ed83da))))) (q (q (q (q (w 0x15a45f540078c1a 0x39744164f0f8db6 0x1494211841f01fa 0x1a7c7794f118a46) (w 0x149407f8f110caa 0xf3a779c4eb0a5a 0x1e444a582c1030a 0x3c0c3a7896f139a)) (q (w 0x2a9466b80a517be 0x1fac34685470f23 0x22ca788c85f1056 0x3c0c77989cd03d2) (w 0x151c18e8bdf115a 0x335c42f882b0fd6 0x230445b8f11154a 0x1e5b1860d000e))) (q (q (w 0x38fe1fc85751c7d 0x42c2888b571a2d 0x69c151821d021a 0xadc1cd83cf0e02) (w 0x25bc0f487710f2e 0x16642cd84f31c7e 0x201c421887b120a 0x25ba086cbdf014a)) (q (w 0x1f2c35c81e99dfe 0x2d5e3ae8687074a 0x167435c81e90f69 0x27345ab80811626) (w 0x3bcc4678ea10e02 0x2945ef810d0a2e 0x184421d868d0a8e 0x436403884310f6)))) (q (q (q (w 0x7a632980d31e0d 0x24c448f832d0219 0x2d8c30680071172 0x43658c880c800f) (w 0x26cc36b86110055 0x21dc34685b91a12 0x1ed673288b71cca 0x2c8c5828dcf06bd)) (q (w 0x1944780825506fe 0x39943da891e96af 0x1e5b1860d000e 0xac6e7ccd71a39) (w 0x26cc30889eb0e06 0x1a340f685b91a12 0x38fc5f0802a9c7f 0x34244d986110d1a))) (q (q (w 0x1c782802b8b72 0xaa71fc32d16c6 0x38fc0038b6310ee 0x2f7c6e787028057) (w 0x1fac37f86830d0a 0xac460885f1056 0x33c0d3402b800e 0x366c58c8dda9057)) (q (w 0x139c2c084b49bb7 0x178271fc65108fe 0x445ea4f058972 0x18343da802a97ab) (w 0x3bb42e9402b96c6 0x1b7436f8b1b03ae 0x1c0c1c58d9b06c6 0x24c41968b3711c6)))))) (q (q (q (q (q (w 0x139c0f4891e8f6b 0x376c47144e78f6a 0x3994381838b177e 0x139c32880d31c7e) (w 0x1834003802b1172 0x26fc470400796c6 0x27c05083ce8057 0x1ed659b88e089cf)) (q (w 0x2f4a45cc4871c9d 0xc125b1c3a9074e 0x104c2f04e3f83ca 0x224446a4e4f8d06) (w 0x3c461cd8d1c9ddb 0x3bfc5f08f138ee6 0x3bb4779890b0b32 0x213c40983770646))) (q (q (w 0x75c4a185b9110e 0x259a776c925117e 0x27ac789496785a2 0x221c42788131dfe) (w 0xc8c5f089430b72 0x1c45f8943125e 0x1c497860d1dda 0x24bc4c989369ddb)) (q (w 0x264e0038eed1286 0x264c3068e651249 0x5340d74e65800e 0x16b40b8853b0ac2) (w 0x1c8427585b30df2 0x183449281718afa 0x24da776c0071326 0x391e474892f1c8e)))) (q (q (q (w 0x39960038e651dda 0x23a2776cde117d5 0x3c564a18eff995e 0x19440038ef51c8d) (w 0x399432e880d1022 0xc9c3c840079326 0xc43c9879f1032 0x264e2748f068f23)) (q (w 0x7240ed899f0fad 0x29e4732c28f1a5a 0x11424c844494f3 0x330c3a087471e0f) (w 0x1aec5bf87bd080a 0xc9c0e8850d06c6 0x23f44cf83f71cca 0x84c40b88531116))) (q (q (w 0x25a42b48a7904ca 0x2e5c3c84f1784aa 0xb144b48f171306 0x84c346854704aa) (w 0x1c3028eed0b72 0x143435b8a789e2f 0x29e612a89690ad2 0x29e44c18b970fa5)) (q (w 0xfdc12a82c512d2 0x3c5c77688f51262 0x208a53cc0070c0a 0x115c51b8983172e) (w 0x18b623f862c9e2f 0xfea78cc1470acd 0x3c6e2438b231952 0x3c760a3817906bd))))) (q (q (q (q (w 0x18b678e862d0b19 0x35567208d550021 0x15a42b3848519d2 0x208a674c177028e) (w 0x163423f8567029e 0x18b412e825b19d2 0x29e478b8beb1e36 0x208e23f8d068c5b)) (q (w 0x29e64988ae111f9 0x195453c86311e1d 0x1c302862d0c62 0x33a602284448c5b) (w 0x145432780cf1e0d 0x2dfc3de87c30e82 0x74427c84f70e6a 0x16e41fb899f0a1a))) (q (q (w 0x205c429893111fa 0x1a342b48ab909ef 0x184400386050426 0x39ac00844f984ca) (w 0x1f0e2b0895d0296 0x94e0ed8253051d 0x94c3c8c7910fa5 0x1a342a38213070a)) (q (w 0xeda683ca37058a 0x88411782b30612 0x2fbc1278385051e 0x15844ae8d370296) (w 0x1c16280711a0e 0x1d3a0a5c4f90c5a 0x2c8c72e42219ce6 0xe1634687908567)))) (q (q (q (w 0x151c1c28d710565 0x264c6f080771cb2 0x3b621c2cdbb01a6 0x21dc1668bdf1e06) (w 0xe144708547123e 0x18b40a580070426 0x127c3df864e8297 0x74427b86bd16fe)) (q (w 0x267c53c8277059a 0x24c447e88eb0b72 0x1a340a5881710a6 0x184400386050426) (w 0x35cc159414b8c5a 0x16cc0b38560870b 0x247a1dbcde102cf 0x18141db88f315c2))) (q (q (w 0x1a8434f8631000e 0x52e0a588150caa 0x267c1fb82e30a29 0x13e651786df11ee) (w 0x1d0c3d4804519f5 0xfdc2bb8d3912de 0x1b6443f880b11ee 0x3292316c6390c96)) (q (w 0xa84778479185ba 0x9b45dc8e72945f 0x2fbe15081b518a6 0x2894435851911e9) (w 0x18b228cc639168a 0x146447b8a2517be 0x18f45f744f989f2 0x11944cf83f71492))))))) (q (q (q (q (q (q (w 0x23f453c8a5114aa 0x214c44589311272 0x84c34684f9102e 0x52c56b80070c0a) (w 0x18f413485d08297 0x6ec0fa839f18c2 0x1d7c3bb89af0c46 0x9b4203818f0eae)) (q (w 0x295423282a1098a 0x3964400426994a2 0xe164c98077070a 0x260c27ccb971001) (w 0x292a28ccf1b0ad2 0x18b628a850d01a2 0x146677685191465 0x1a8432a83b71029))) (q (q (w 0x249428c83b78d3e 0x13e228cc14b1286 0x23a45628a370f86 0x13e60a585191286) (w 0x36ec0698de10709 0xedc0a5892509f2 0x2cba1c2c14b124a 0x24dc4a183b787ee)) (q (w 0x18140a588fb070a 0x19346e7414b800e 0x7a627481e8870b 0x1c0a1c2c3851449) (w 0x2f7c6e744f99cf6 0x146643588350fee 0x1af43e1c2e10a21 0x2940e8874716fe)))) (q (q (q (w 0x30f413b8dce9327 0x16e41fb899f144a 0x57c6e64a4b9366 0x34245254b97810a) (w 0x2a944f587030a32 0x88228cc5b90c0a 0x193c3df87c516fe 0x7640e884f7093e)) (q (w 0x23f453c83f7133e 0x146440b88531116 0x1814109868d0b72 0x1adc1f942218c22) (w 0x12f42c443f387ea 0x1f2434383f5898e 0x1c0c15283f30e8e 0x24c45ef80a50dfe))) (q (q (w 0x88443d880711ea 0x52c00386050d1a 0x103422142218c22 0x12f6051809d10de) (w 0x13de2af81910a45 0x211c405838511ed 0x27ac33c868510fe 0xe1656b86ff0e06)) (q (w 0x24aa28cce190dfd 0x2b5c1c288f5145a 0x9d436e43858a32 0x1bfa13ac64d0ba2) (w 0x18141c24519977a 0x52e110814b000e 0x34da110caa111ed 0x10cc0b5852b19aa))))) (q (q (q (q (w 0x257437c8a370ac2 0xe16328857d0e42 0xdfc16282551cc9 0x1efe3288f1b1e02) (w 0xd2c1a883631ab5 0x62428681c90d76 0x21dc3ae83f7133e 0x1bf4264868511c2)) (q (w 0x16e468486510a8e 0x28b640682c50ad2 0x3382525c8770eb9 0x267c61e850d036a) (w 0x63c15084c507ee 0x28b438085e115de 0x1efc68489b30ad2 0x2382516c8f30b72))) (q (q (w 0x16e43df86fd14fa 0x292a53cc561025e 0x2bbc0c782a1098a 0x28b453c87010bc2) (w 0x342428b8547070a 0xe1448f4a4b8b72 0x9fc40443859496 0x1be42b0816b00ee)) (q (w 0x19442be872103d2 0x28b456088f283d3 0x28b60f486050ad2 0x29e44798aab1205) (w 0x29e616688e09497 0x292a5f7c2cd11b9 0x28b60f48605145a 0xe1451681e9123d)))) (q (q (q (w 0xc9c1e443858c0a 0xe140034a2d86ca 0x2f1c2e943858296 0x15f44924a4b8d7a) (w 0x1ed42dc87be978f 0x13e23dac60503d2 0x52c00387b516ae 0x368c37c4385870a)) (q (w 0x1d0e3a18ce889f3 0x30f4490867904d1 0x23cc3dacd0907ee 0x23d4677892a8f7f) (w 0x2d5e43d8843100e 0x14665ab87bf0a31 0x14623dfcc610c45 0x15f413282130a8e))) (q (q (w 0x146656b8569101a 0x23dc43588351a55 0x12f4684826896af 0x34c47088e8f0cf2) (w 0x6840d781190a62 0xd4c27485b30b5a 0x1be40a683631b46 0x1c8477a88110ac2)) (q (w 0x84c3028b570a8e 0x30f61fb8c3c98c3 0x31843da426984d2 0x1814109854716ae) (w 0x18141c2851915ae 0x3aa23dac14b000e 0x1be429183630a62 0x157c0c889210e42)))))) (q (q (q (q (q (w 0xfdc5128eb50c62 0x1ed41108aa115ae 0x1c30283850a32 0x3a6c3e942218296) (w 0x392c0a684e908ee 0xdfc0058da30abe 0x247c4c187210df2 0x267c0e48a250c62)) (q (w 0x146456b822111ea 0x1c302814b070a 0x88474184648443 0x1c302838511ee) (w 0xe8413685e08f6b 0xb345d18a4b0dfa 0x202c423887f0e42 0x39fc31888e51242))) (q (q (w 0x146456b83f7144a 0x88400386050296 0x2a821d0c7b5070a 0x151c33c8d0904d2) (w 0x2b5c10987b50742 0x9a61c280070c0a 0xd8c1668e7b0c29 0x18c447187210df2)) (q (w 0x23d456b8a25123e 0x146411082691256 0x1c302814b070a 0x20047558dee8443) (w 0xd541a9837f1c96 0x3bd440885610df2 0x8841c280070e42 0x2f1c492814b1306)))) (q (q (q (w 0x884723814b0442 0x2e0435e4007870a 0x59e2be81668297 0x51c110c2af06b5) (w 0x59c40842699ad2 0x59e2be86f90d42 0xd562b48a33128d 0xe164a38b350db5)) (q (w 0x66c0a388150565 0x1f9412e8af706be 0x11c21d0c983146e 0x91c30f86210cf6) (w 0x14145b285d10372 0x2cd42dc8b3107e2 0x14164a385751276 0x2cd43028a2511fd))) (q (q (w 0x19f42824519928e 0x146449d85b91186 0x15d43a3875b0f3a 0x16e440d888f0a8e) (w 0x24cc1c289470682 0x2cd436e816506f2 0xe840038385128e 0xf721aac00706aa)) (q (w 0x11d44b583f10822 0x29844d482db05b2 0x2364779890f1766 0x151c30288c3105e) (w 0x1e742dc88571036 0xfdc4c9899e870b 0x1d1c494838511fe 0x215c40d888f014a))))) (q (q (q (q (w 0xdac52389330b72 0x32bc326864b166a 0xe16003894711da 0x2a644a3435586aa) (w 0x260c43c87e48743 0xd8c523893b146e 0x3bb44944505928e 0x24ec1d08505051a)) (q (w 0xe144a38363148e 0x59a1aac00706aa 0xd5400389290e42 0x267c0e48e9a82cf) (w 0x12d447f814d08ee 0x1c8427481710016 0x260c3f28da30cb6 0xe041bf8d83101a))) (q (q (w 0x196c06985b91252 0xd5400389331b46 0x141c677400b82ce 0x206c447893b0d7a) (w 0x5c647682cd10ae 0x23fc0b881e91251 0xb9c4618d990c0a 0x251419382cd1716)) (q (w 0x59c00588ed06c6 0x1c49985b906aa 0x2dfc526896a800f 0x24320b3c7470017) (w 0x16b20b8c909087a 0x22920f4c57b09ca 0x23aa1aac8971d0e 0x2c7a1c2c93f1d0e)))) (q (q (q (w 0xe8629685ad0896 0x27843808a2f0dfd 0x24fc445866f13ce 0x16e42a38d091466) (w 0xb3c4b345058a2e 0x16e451986bd1116 0xfe41f88a631a12 0x5c42798a67004e)) (q (w 0x15a46f082650a0a 0x112c29145058b72 0x141439283a08a33 0x371a1d0c0070c12) (w 0x9d44418d1d064e 0x26cc21e8cd7154a 0x9b213ac5b91a12 0x1bfc20887310736))) (q (q (w 0x279c62a82d10e02 0x9d449f888b0cde 0x34244d984f30d7a 0xe840b885b91c9e) (w 0x1824282845b0342 0x5c6003872508aa 0x5c449689591261 0x10f44914171800e)) (q (w 0x1c0b8891f124e 0x9b618b872c82e3 0x1af415081bd1a31 0x1ec42bc42758e02) (w 0x174a1d0c0630543 0x1e4436d445585c2 0x16e454d89cb0dba 0x25044a386411266)))))))) (q (q (q (q (q (q (q (w 0x3b3a0b8c00702e2 0x34ac550445b9d4e 0x24d469586fe8a0b 0x1164441884b125a) (w 0x18862728ddc8c2b 0x10e623b847b0871 0x5c42c188371b0d 0xd941668ed68cfb)) (q (w 0x196472446a18726 0x239a3adc80d0e4b 0xb346d247918d42 0x238c12087b586ca) (w 0x361a3e9c66f1b0e 0x1f4c73c47dd8fba 0x19642c1875b0f22 0x1c0b8857d101a))) (q (q (w 0x2ee408a8a2c8fa7 0xb340a586bd03a2 0x239c2dc83270726 0x220c407884b125a) (w 0x94c4118076822b 0x34b44b4801d1ad2 0x15044ce88e70c62 0x8b60e48837045a)) (q (w 0x1dc12a87dd051d 0x189c350847f11ce 0x1c45f549678cae 0x2cdc4e6829e9327) (w 0xe4c1b289cb955a 0x259c0aa899311ce 0x212c4968327045a 0x35da116c5471106)))) (q (q (q (w 0x361c0d6812d02d2 0x14ec0258837045e 0x1c30581710c12 0x93c3da8d7e82d3) (w 0x1f74147824104aa 0x189c23f80771cb6 0x8be32b8dbb12ba 0x366c4bc89490779)) (q (w 0x18a2127c07304d2 0x4b44bc80bb04b2 0x27fc46240bb8256 0x1ed63378259955a) (w 0xccc3da86a111c5 0x257472d824f0176 0x1cc29d804b1b76 0x21f205dc22f035a))) (q (q (w 0x93e2dc866f1512 0x12c337869509a6 0x1c304853b0c16 0x30c5cf817a8f6b) (w 0xc9c1b282cd05ce 0x1ed40bdce7b11c6 0x6b405d86311326 0x182c1168169045e)) (q (w 0x1f4c0b880070c12 0x51c58e8d688177 0x4541b288e682d3 0x8b61cc826c822b) (w 0x1d4c0fa841501ca 0x1d1c3ac879512d6 0x125443284b907aa 0x27844f3826f052a))))) (q (q (q (q (w 0x308c34b86951a12 0x19bc2e880251042 0x10ec30582130b72 0x3262012c0070c12) (w 0x238c0bd832706ca 0x5a408a80251cf6 0x1be4318865702aa 0x5c400380bb0e52)) (q (w 0x11fc6d140258fa6 0x1c37a8627022a 0x9b205dc02502e2 0x393c20883991312) (w 0xccc55688dd118a 0x79420182351bf2 0x26cc61189e113ce 0x19bc2dc82850512))) (q (q (w 0xb9c06889ca81cb 0x39ec4718327059a 0x23120bdc87b1086 0xccc06b8aad045a) (w 0x6b40ba812d024a 0x5ec33780e50706 0x151c06986211b46 0x1f4c305804b02e2)) (q (w 0x14ec05d802506c6 0x5c437a80070c12 0x19bc73c40e5804a 0x189c23f8da302f6) (w 0x941b181710a8e 0x9437a80e50176 0x1a84474402582e2 0x257472d8bd3160a)))) (q (q (q (w 0x182406986211b76 0x2ee0b8857d000e 0x2fac072caad11d1 0x5c42be80bb0cb2) (w 0x1c49e892f0cde 0x1be43ad80e48177 0x24f4497866f02e2 0x5a4072417b800e)) (q (w 0x1ca40bd86570b06 0x24bc33781710176 0x2ee0038025127a 0x349422583e51001) (w 0x160423f88231bba 0x3920b4c0d31b46 0x20140b440e58cde 0x24bc49e80bb01ca))) (q (q (w 0x5c40038609004a 0x4941998dd4804b 0x15842918b01025a 0x279c12784030b56) (w 0x14ec0b8857d0096 0x10ec0128ad70c2a 0x1c30582130c12 0x24ac3198ee48177)) (q (w 0x84c37c86150176 0x2b5c304843b0c16 0x15f4003802508b2 0x1ed430a40bb82e2) (w 0x84c21d802515ae 0x18c400386090c16 0x1e9c3ce8cca845b 0x125425d84db0c3a)))))) (q (q (q (q (q (w 0x8be52186950dfe 0x2ec318822d1256 0x2b5c30a84590a8e 0x84c304843b004a) (w 0x248205dc0070c16 0x1414490422d8c66 0x2bbc01b8c23046b 0x10ec30a84590876)) (q (w 0x1aec287426f8426 0x174409180d1080a 0xc9c3198b9d1486 0x9bc43d88431256) (w 0x10ec30a86f90ad2 0x28c11a43838426 0x10ec5778695006e 0x1ca41c1863108b2))) (q (q (w 0x2b5c30a81710176 0x84c304843b004a 0x2ec48f80070c16 0x13946d188e48177) (w 0x1ed4319824f155a 0x185422c804b02e2 0x84c21d802515ae 0x182429d80bb0c16)) (q (w 0x18cc11740bb800e 0x11642a380bb1256 0x10ec0128ad70c2a 0x1c30582130c12) (w 0x9456b826e8177 0x1c05d860b0c12 0x118205dc0bb123e 0x1bbc06984b50872)))) (q (q (q (w 0xd646d184e503d2 0xe2c7498cf115ea 0x14ec556846511d2 0x182c02581710afa) (w 0x24dc49784590c12 0x1c05d893d004a 0x242012c0bb124a 0x159c71d80bb829e)) (q (w 0x93c2018c6f09e2 0x376c47041e993ce 0x380c279838b15aa 0x220454a422f9206) (w 0x1f7412981e8846b 0x15f42c1880d0b02 0x7a2127c0d31172 0x1604127827f1cda))) (q (q (w 0x19bc6a68583101a 0x5c42be875b022a 0x182c30480d31172 0x114c29141e9800e) (w 0x7a6003860903d2 0x182c76e87dd0679 0x182406988b90b06 0x79400381710eb6)) (q (w 0x4540f4845d13c2 0x1c304867d0eb6 0x34b208ac171004a 0x160411741e984aa) (w 0x1c08a85b90afa 0x14642d7411582e2 0x14b472d85611df2 0x8be06988b90c42))))) (q (q (q (q (w 0x158476f80bf0fc5 0x189c23f8e5b1b46 0x9411787290df2 0x34c45c8171022a) (w 0x3c02127c0070c12 0x32c01442539c92 0x33c14887530936 0x70451d86e30a36)) (q (w 0x1a8426288dd1afe 0x279c611832b0dfe 0x94c1aa87910cde 0x26cc6dd895d1cb6) (w 0x189a014c5b91a12 0x454127802908fe 0xa60038171004a 0x247a08ac57d123d))) (q (q (w 0x940148115045e 0x93e003860902e2 0x38046b0895d14d9 0x2a1a137cda31b36) (w 0x238c1668ad50b96 0x188437184f304de 0x4541278905123e 0x182401488a10656)) (q (w 0x34c0128171000e 0x45628288a28053 0x2ee4614879707b5 0xcac0678a29001e) (w 0xfc414d8cea849f 0x2a842328b9d10ca 0x228c3198a43132a 0x34244f389e1049e)))) (q (q (q (w 0x116449189b31846 0x1aec2028122849f 0x28a45548b9d1486 0x24b4450892b0656) (w 0x15f4127887b1086 0x5c4304843b0ad2 0x1c0148ad7004a 0x116c1778274849f)) (q (w 0x271c423887f08b2 0x2c7c4838e4f09e6 0x228c4f389e10806 0x10ec30a8459046a) (w 0x30a40378ece84df 0x34146218d3907e2 0x279c4f081150656 0x11644d98c231a12))) (q (q (w 0x10ec30a406f8c2a 0x1ca4662806e822b 0x24aa037c43b04de 0x93c037892d046a) (w 0x18240148ad708b2 0x5c4003860b0426 0x12e460a4029804a 0x18c1508b9c80df)) (q (w 0x93e0ec83f90246 0x203c425899d1042 0x9be36b85471106 0x279c0ec849500dd) (w 0x26744108c230d2a 0x9bc037c66f1366 0x18c432b81550876 0x1c30481710052))))))) (q (q (q (q (q (q (w 0x4562dc811484df 0x9d618e8397154d 0x1d4c0fa841505a2 0x1e9c3ac879512d6) (w 0xa5425c84db07aa 0x34244f389e103a2 0x267441086970d2a 0x1bc029805900be)) (q (w 0x18c410981150b72 0x10ec014826f08b2 0x16600386090c16 0x1be2e8824f0b9d) (w 0x1bc35b86b917d1 0x1b5c2a3832b019e 0x201c421887b0c62 0x9432b81551142))) (q (q (w 0x1be0b880590052 0x307466587770a11 0x2994380849513ae 0x173c34a8697152a) (w 0x1bc56b84591256 0x18c402c8843125a 0xa600385470052 0x38046ed8ad511d1)) (q (w 0x36ec4ae8e5b17a6 0x1884117890b09e6 0x16e4012860901a6 0x15f4014892f000e) (w 0x3c04072402582e2 0x5c401280598cb2 0xa44978007127a 0x5ec0b480e4804b)))) (q (q (q (w 0x24bc0b886090e52 0x940038029127a 0x267409185ce804b 0x16602c893c80df) (w 0x92037c5b900dd 0x24bc003817100b2 0x11ac54a40258052 0x24bc337823480b3)) (q (w 0x1012072c57d126e 0x39449241158d76 0x1c0b8893d004a 0x6040d340258052) (w 0x236419d8cbb0053 0x15e4533890f19e2 0x25bc03187710f62 0x32403781230c86))) (q (q (w 0x15045ca8d991c5e 0x94c47682cd06ca 0x223c36b8547020e 0x24cc19388571036) (w 0xd9471740e59282 0x22ac12980cf11da 0x33f2072c32701ca 0x195c0aa806f05a2)) (q (w 0x223c0b880e50c62 0x16e4003894510ae 0x1052072c0251266 0x1e543a981f51726) (w 0x12e426d87a70eb2 0xfc434b8a930572 0x2bbc34a81d107f2 0x223c21d85d11486))))) (q (q (q (q (w 0x199c31985b910ae 0x182c10980e51276 0x24cc00389410c12 0x190c3164007804a) (w 0x5a6064812281cb 0x1e01280071251 0xba45bf85cd0a21 0x963218747001e)) (q (w 0x19cc57782950d2d 0x5ee4b9856682e3 0x8be003898b0d81 0x23a0a8c25f02a1) (w 0x34f211ac3ad12c6 0x3ab4657424f9dbe 0x97e493825391c2 0x9be76980430581))) (q (q (w 0x159a13fc50b0ba5 0x93e0ce819b049e 0x22ea14ac4f315a9 0xfdc71a42a19696) (w 0xbc435e42c191fa 0x1c24003433d8bca 0x59e16c816686ab 0x2c8a1c1c82f11a9)) (q (w 0x5b44ae43db902a 0x159a0b6c48507b6 0x6340444439894a 0xebc720808c88b7) (w 0xe0e1c1892e88bb 0x2c8c0ee84b30abd 0x1396242822f08c3 0x23ac4868d5911ad)))) (q (q (q (w 0x1416117872a89e3 0x25ea284c423163d 0x32bc47345198ad2 0x1b74571861d0cce) (w 0x1b741b588e28b57 0x14642af846b0b56 0x18567038ad70a33 0x2a54549846b1301)) (q (w 0x24fc49889390cce 0x13947038ad70a32 0x8bc304850509be 0x37d452288d289cb) (w 0x440098c788a33 0x1b7c1b58d3a8c43 0x6b454146598db6 0x19f62b085af1a6e))) (q (q (w 0xec433e85690cb1 0x3b7c29189790896 0x1824003852d049e 0x1884657444b845e) (w 0x27d428c46219afe 0x19642b48d608a33 0xec428c8bf48cfb 0x15a451b867d0c42)) (q (w 0x112c38885b90cb2 0x1414272822f0e22 0x27d4471444b800e 0x112c30a4519925a) (w 0x2a7a225c22f0a32 0x2f2c1d888d705a6 0x35c388838b049e 0x2f2a127c52d0a4a)))))) (q (q (q (q (q (w 0xe8228ccdd30762 0x32dc1f88a671b32 0x235c169831d1af6 0x205c388838b0a32) (w 0x35f228cc88b10a6 0x151c28c461585a6 0x13cc4d4893111d6 0x1824127890d1e1a)) (q (w 0x1414475822f09ca 0x112c49885b9000e 0x112e24281dc849f 0x1852127c24f06a9) (w 0x9f21aac4130822 0x170459944e5890a 0x159c25285608a0b 0x157a28cc0bf14ae))) (q (q (w 0x69a310cde11aea 0x14c4080467d8ee2 0xd2415a8d5a8d43 0x15041b28a2d0392) (w 0xfc40b346ef859a 0x1bbe37788e082cf 0x2374394c5b914c1 0x1ca4464475b91c6)) (q (w 0x1d6e3ad838d119e 0x5423d8c49b1e15 0x18a423f8e771cba 0x158451b895d1ac2) (w 0x1c4437486e71806 0x54612780070e12 0xf2c149817f1345 0x1d6c1a547b58792)))) (q (q (q (w 0x1f4e3338a948eb7 0x18cc5ce840500dd 0x238c473886711ca 0xec438847dd9062) (w 0x200604a8e1e8fc7 0xb9a3adcad90eb5 0x1d6c70b87dd0a16 0x24223adce1115b2)) (q (w 0x242454a89050cce 0x208e18e88d08fbb 0x24842a08aa911cd 0x1c413181c70392) (w 0x3f41818d37007a 0x13cc3ee41c79dbe 0x71c470892115aa 0x2b5c30487e30d4e))) (q (q (w 0x1c446b0822f02a2 0x1ba42af846b0ac2 0x71e003824f0e12 0x1cc6c2841f0915) (w 0x98e76f8d37017e 0x98c3ad836511c1 0x157c09781c71002 0x1c443748d610ac2)) (q (w 0x54412780070e12 0x228a0a8c22f0c12 0x5420e3c90712fe 0x546003824f197a) (w 0x24f44a186411dfd 0x2492117c151045e 0x8bc0a88007197a 0x5a6068816882a3))))) (q (q (q (q (w 0x159a117ca611215 0x157a127c55f1b02 0x23fa131c57b08ee 0x241a304c8f70cf2) (w 0x93a3adc90f0cf2 0x1f7629285230322 0xfdc6f8482f8a5e 0x1d6e3ad8aac90af)) (q (w 0x21960a886031c79 0x13cc43ec5b915a9 0x210642088b29103 0x2206301836b1102) (w 0x14345e485751e25 0x236c1fb8be10646 0x23744578df31062 0x180c44087f310ce))) (q (q (w 0x5443008865105e 0x2432440c92710cb 0x23ac440882f052a 0x21940a885b90c02) (w 0x54438c892910cb 0x20bc5d98ad49103 0x16e447686011102 0x21960a8871910ca)) (q (w 0x180c440ce8911c5 0x23b2432c86502a2 0x186447f48b99bf6 0xfdc47f4619887a) (w 0x248c21e89289293 0x25ce0098e1492cf 0x260622c86671275 0x262647f8ac1121d)))) (q (q (q (w 0x24324c9c4b30cc9 0x24fc47e89471586 0x24fc33789469347 0x272e73e89409367) (w 0x272c712843d10d1 0x21f66fa887c90d3 0x21a24e5c6191172 0xfdc47c4a2f90ca)) (q (w 0x186443e4a4b8b9e 0x21f64e589a28c33 0x29364a0845913c9 0x2936526898113c9) (w 0x181c36587dd10f9 0x1f764328151145e 0x249c49189f511c1 0x239c5a588bc90fb))) (q (q (w 0x27d458588ae945f 0x2edc43e4a2f945e 0x1f763ee815110ca 0x5ba43ec38b145d) (w 0x24b2517c9790022 0x238c4328a5793ea 0x248a3eec7dd1262 0x18cc18d48658e3e)) (q (w 0x2a2653788f28637 0x5460a886bf0fb9 0x22dc4908b6b1199 0x354c2e747dd9252) (w 0x2a662dc83f71812 0x16e447082951205 0xc943b94a9b923e 0x2a9e1888772953f))))))))) (q (q (q (q (q (q (q (q (w 0x2a7c44f8bcd119a 0x238449483931536 0x249c401883f10ee 0x249c4b3891e9537) (w 0x2b061298d0092cf 0x248a54dc7191535 0x249c54d8ae392b2 0x2bd61698b209537)) (q (w 0x209c42d83930ee5 0xdac4d58a311156 0x2c161c98a9e9463 0x28c257ac38d15e9) (w 0x2a6444d4a31859a 0x2c2e51883251132 0x22844998e7b153d 0x2c2c403884310f6))) (q (q (w 0x14f429785390e32 0x2a6c0a887230daa 0x14f437188969617 0x236c1fb852f11ba) (w 0x2c2c39186d50a72 0x1ca2585ca9b02a2 0x167c359472995b2 0x16b40b981af012a)) (q (w 0x167e39184eb0b6a 0x31c423383df1431 0x13ac50785ad023e 0x2a7c48744678e46) (w 0x21bc3fd889b0e32 0x226e464838d1072 0xdac44d83391081 0x2202420cb0b0e52)))) (q (q (q (w 0xb4c4bf88a10672 0x21044678905071a 0x167a420cb0b061e 0x1dec440c8db0a72) (w 0x23744718151112e 0x2b6454088ae8ef7 0x37cc462877b0672 0x2a6c585830f1082)) (q (w 0xc3c38c8a308ef7 0x2106585877b066e 0x22bc44b800d1101 0x1dec19a83371082) (w 0x1dee54d8b0b02a2 0x16b40b98195035d 0x13ac420c4670b6a 0x1dec2978525105e))) (q (q (w 0x2c2c54d872302a2 0x225c00688da8ef7 0x27d44844881915e 0x3132394c77b0e52) (w 0x1b5419a886910fa 0x21f63bd8a9b02a2 0x18c432087911281 0x1e461b58a41195e)) (q (w 0x1e4244dc33510d1 0x1dec394887d0e36 0x1dec52b8a9b0a72 0x1dec38489ca8e53) (w 0x1e4438d86188f23 0x295c394877b1536 0x2edc45c46198ef6 0x2a6c30c872991c6))))) (q (q (q (q (w 0x2b142b046198ef6 0x21a45818a830f23 0x54436a8bb71136 0x2a6c29785250ef6) (w 0x39d4553487d8c32 0x203c425888311a6 0x158245cc9f51282 0x11346f085af1df2)) (q (w 0xabc434823d1cda 0x1fe472a82070556 0x226c07e80ff105a 0x21f438d88b9179a) (w 0x14bc292877b02a2 0x2a6c6a2841f0846 0x20bc3bd8a570c32 0x1dec39486191536))) (q (q (w 0x1866680844d9536 0x14e436a84670b3d 0x2a6447e44678e46 0x2434498872308ce) (w 0x54430c8947070a 0xe1622689311536 0x1c8c27588410da9 0x251c4f3893e8b3f)) (q (w 0x18642cf882e8c33 0x14bc292893102a2 0xe145db8d450806 0x1c421c2ca9b089a) (w 0xce436a444d9002 0x126c1d046198a7a 0x1dee3ee891e8e53 0x148a3eec4f31205)))) (q (q (q (w 0x200629985251dd6 0x20be2928d470a55 0xf421c2c6bf0709 0x331a420c09f0142) (w 0x25c2414869851a 0x123e2478eee8907 0x25da43ec3411d99 0xca45f2489b841a)) (q (w 0x25de7188a369173 0x26024e5c2cd1cbd 0x97403249818bb2 0x7865db81e080cb) (w 0x1fe2312c6251a7d 0x24c08147f9802a 0x283e2168a728207 0x3552518c0a11749))) (q (q (w 0xe645534a41829e 0xa7e264829e94af 0x253a012c6450049 0x253e17a80e901ce) (w 0x26724c0c68d1301 0x143a539c64503b2 0xe4453e4a8181a2 0x23a4166822e9533)) (q (w 0x12ec34c422f870a 0x16e411746998992 0x1ba117c385125e 0xa143584a9b973a) (w 0x2c0e1928894958b 0x4400a80130fad 0x2c2e28382e68faf 0x319a58ecc311155)))))) (q (q (q (q (q (w 0x18c44ab4b218a72 0x2a5452484709663 0x2cce73188d688e3 0x2d5e243825d0119) (w 0x2d5c245801b04c1 0x16341af81771482 0x159c2528b2908ae 0x2d5e049814d0ac2)) (q (w 0x20545f58b2904d1 0x2482134cca90caa 0x9a45b5c9271322 0x1b0c1178b5718b2) (w 0x3c641ed4b818d7e 0x8bc5b583db890a 0x2e0635f8b810d86 0x258a5cfc16905c9))) (q (q (w 0x264a5d1c7030716 0x2e04571499388ae 0x121c3174ae3924e 0xfea11ac25b046a) (w 0x24c22e8b81890e 0x2f6a22ec14d1d3a 0x117211ac235029e 0xae434b4ba5875e)) (q (w 0x2b8e35f8ae2978f 0x4a25edc14706c1 0x74c10f41299baa 0x11e3a08747008e) (w 0xf3a0e9c4111dc1 0x230a10fc3950572 0x318c1304be1857e 0x5ee0bd862e97cb)))) (q (q (q (w 0x25d44bc8ac91761 0x4c704845c9593 0xc6c45b445d846a 0x251a5f4c9231242) (w 0x1afc4b34c099c5a 0x3056146838892cf 0x14946278b570201 0x310e14581e29853)) (q (w 0x1fe2626c28903c5 0x159a3fcc3a70752 0x14941f18c619506 0xc443964c678a46) (w 0x31be46683990e5b 0x25044618c2b1275 0x317e1d38c5e98f3 0x32664958a8f1175))) (q (q (w 0x2a264908a891245 0x149462785191851 0x159c69185609853 0xbd265dca83194b) (w 0xe6454f4cc78732 0x21dc49388cd113e 0x3182665c803107e 0x318629185250322)) (q (w 0x149463384231975 0x72411c44238a46 0x3ac4750870298cf 0x23cc6c789209977) (w 0x267c47e4cd5924e 0xf6c5ab8bfc99c3 0x276c0a78e1a87b7 0xc1c0fe85670752))))) (q (q (q (q (w 0xcd44dd852b105e 0x1afc1ed8cd4905f 0x2b8c4b3833518be 0x9a41ed4bfd923e) (w 0x32221edc6bf15c6 0x7c40ec8b7f1492 0xc44179814b0d7a 0x214c49c83990596)) (q (w 0x322640b88d71116 0xc4435e8b0b0dbd 0x233466ac2cb06ee 0x24c2644cad71912) (w 0x2b5c64488cf19aa 0x2ff44b386bf07b6 0x3fc4bc4bfd9252 0x20bc62f8c4f1913))) (q (q (w 0x28ba417c533066a 0x12c1348c4f16ae 0x28be35f85330672 0x313c2928b5712f1) (w 0x28bc665426984d2 0x259c5fe86bf105e 0x7ec6b14a2f95c6 0x3cc4bc882d0586)) (q (w 0x149419c8b57083e 0x14cc6148c4f0a46 0x2ff4517882f0d7e 0x28be4948ae312ce) (w 0x2ff647e83f71bd5 0x231a614c9f91199 0x23d430488b1079a 0xf6c35f8b6a879b)))) (q (q (q (w 0x8841af43db92ce 0x20dc6a081e28443 0x313c5ab8ec71d32 0x28bc35f85331002) (w 0x1dea41bc3db15c6 0x14cc517896704d2 0x20dc35f8ae307b6 0xc545434269870a)) (q (w 0x10401e852a87b7 0x211c43f8970807b 0xc54179477b9016 0x20de0eb814a862b) (w 0x1c22423c09516ad 0x9a438c81e10d8e 0x37842b041e195c6 0x9a60a683a918c6))) (q (q (w 0x259e04980951701 0x5347208e9d0119 0x268c4984a2f92ce 0xb2c18882e69347) (w 0x236459988ce95c7 0x2e0622c89fe9667 0x392412a886906bd 0x33ae68983ca99d3)) (q (w 0x121c51b857b03b9 0x3afc7504cef9d1a 0x1e7c52b87e499f7 0x206441287930062) (w 0x4c03288788fcb 0x260c4ae8beb19de 0x7a457b8cee80cb 0x13cc46448199bc2))))))) (q (q (q (q (q (q (w 0x26ec4ed830699fb 0x22c3ea49bb866a 0x22e4148dbf1762 0x95c1268e4b011d) (w 0x64c2b04d019306 0x39344864d058b66 0x346660a8eb29a0f 0xd6268ecde11c95)) (q (w 0x348e163827b050a 0x23f4460800d1151 0x341429e85ac9a4b 0x34ae31c8ea69a0b) (w 0x23d447786091d91 0x3a545558ea08c13 0xedc49d4d3d8e02 0x64a1dbccbb11fe))) (q (q (w 0x2f6c2144d3f8a7a 0x1a9c2684bdb8386 0x341a20ec4df083a 0x2a3c4604d418732) (w 0x350446b4d479262 0xc444be4d41928e 0x25f649888d71182 0x25f64be8ecf1bd1)) (q (w 0x18826a6ce491dd9 0xef40a68cc919d2 0x230418d89388c43 0x187a664c947127e) (w 0x347c1de4ce98b82 0x347e2bd847f1d22 0x251c70c89e51261 0x33ee67d8ece9aa7)))) (q (q (q (w 0x354c67d8a4d1265 0xd841428eae949b 0x18aa67dcec306b2 0x15ec225462b902a) (w 0x206460a86289aab 0x378412a8d550ff2 0x1afc13480650afe 0x258c677406583c2)) (q (w 0x34b43f248199c82 0xa2c14688331c1a 0x3534200825b0cca 0x1f9640c8d1f0c42) (w 0x10d421b8d55146d 0x78435f80650fca 0x10d635f89a31d82 0x2faa3f2c33902dd))) (q (q (w 0x882419c0750af6 0x199414681dd0c4a 0x2064310828d9a9a 0x1afc0f080651066) (w 0x21c420e8e8c80cb 0x40e19a8ded0206 0x3262310ce071a8d 0x1afc3108e071322)) (q (w 0x15746a7845e8c4b 0x137c29c84d1070e 0x39040818624870f 0x9a403284351c6e) (w 0x117a081c1e10d7e 0x15842b38a19099e 0x157c7368de088bf 0xe1c74684cf03fa))))) (q (q (q (q (w 0x181c22f814f06ae 0x1afc3fc84df0a72 0x3b3c63c41fd83c2 0xe9c3fc841d03fa) (w 0x78413481030716 0x40e03284350d7e 0x251a0fecb811665 0x10764a0838792b2)) (q (w 0x1afc032810303fa 0x40e19a8c5e80cb 0x7f639186030c31 0x10d612a86550c51) (w 0x1940f0845f9dda 0x18964bc89ba89a3 0x21c671b87f5060d 0x159c6f082c51421))) (q (q (w 0xb1435949918ac2 0x26440c985b31bc2 0x40c0fe862509c6 0x9a403287230c06) (w 0xe2c3b9499183c2 0xc43cf830d0646 0x25d40088bd50f26 0x2f2c4bc80131b7e)) (q (w 0x3a9467049a3802a 0x215c30449bb95ae 0xc140f286bf1376 0x9a44d183a7066e) (w 0x264435f84d103c2 0x10041f2803e8c13 0xc34274855d040e 0x1fd436785b50b62)))) (q (q (q (w 0x10dc30488710326 0x390471b80650e46 0x9a44c889a3074e 0x119a134c6bf03c2) (w 0x28cc16044018c02 0x138c3918d050ad2 0x19420082690d7e 0x3464331426983c2)) (q (w 0xb0616186ad095a 0xb1411f828b0d59 0x34142da8de10d9e 0x64c160808b09c6) (w 0x1afc71b814d028e 0x22e0fe86030e46 0x375c2d882c31a91 0x15840a68193077a))) (q (q (w 0x8fe0fe86030e46 0x8e41af814d1bad 0x1ab41458c150502 0x8fc2bf8de1058a) (w 0x180c0fe804f0116 0x100435f84d10e46 0x22e13481e100ca 0xedc59786fd088d)) (q (w 0xf341fb8d3d18e6 0x9a40458bfd1c1e 0x1afc0f084d10802 0x40c312406580ca) (w 0x381c3708d528117 0x100c1ac881906c6 0x13dc6f083e10ad2 0x1afc6a281910a5e)))))) (q (q (q (q (q (w 0x381c36d86208207 0xc0c70e827d1cda 0x149435f81030ff2 0x13dc6f083e10ad2) (w 0x1946a281910a5e 0x38642f0410383c2 0x2b5c5198931128e 0x100c35f81030c56)) (q (w 0x37841f0857f0ad2 0x35140c8852f09ee 0x2932081c1e100ca 0x28cc5fe423f83ba) (w 0x40c630823f03fa 0x13dc0c885690af6 0x3514201852f0d7e 0xd62081c06503c2))) (q (q (w 0x3b1c74c81c317b6 0x1afc400882f01fe 0x5340ce8e368387 0x7ec66a8c08847f) (w 0xf456b825719f6 0x8fc4bc8e411032 0xa320fdcb330a4a 0xce45b942699066)) (q (w 0x9a4211897d0c0e 0x7ec1c58dd70556 0x70c6a2841f0d7e 0x313c292823f12f2) (w 0x1940f0852f0206 0x70c300859e8387 0x19429785250206 0x2c0a032c38503c2)))) (q (q (q (w 0x2edc0f041038622 0x133c2f5406580ca 0x7ee11689228387 0x24a2116cc2b116d) (w 0x10c45a0423f9776 0x2d044b1804084d3 0x39040328a2f146e 0x32a400a826884fb)) (q (w 0xa067208065145e 0x5400980411681 0xa367208a2f1952 0x9f635f827d1c25) (w 0x15a44c9828115a5 0x34a213ec6bf04fa 0x108402083590852 0x390452985eb1a02))) (q (q (w 0x38dc0a386bf16ae 0xa06032827d0bf6 0x294c2f58257167d 0x17ec1408b2906b2) (w 0x1afc7208b5704fa 0x258c048427d80ca 0x22aa140c983146e 0x3647f88c3001a)) (q (w 0x25c04a86a70abd 0xc0e4ff88cc8583 0xa0613e82811c25 0x436591810d1325) (w 0x2b4a140c6bf0501 0x1afc1408569021a 0x2fa4494410d84fa 0xa06214820884fb))))) (q (q (q (q (w 0x372429186cb0bd5 0x34041ac84290412 0x1afc0a3814d14a6 0xf21c2c9830ac2) (w 0x10bc1608e2b14be 0xe164c18561070a 0xede00a80130079 0xf367208a2f1952)) (q (w 0x12942c68eb70fd1 0x115c40e8dc907ca 0x2ca46488a5287c3 0x264c1e683e116ae) (w 0x1afc7208c69070a 0x29721e6c065021a 0xf8429b81010d96 0x10bc59185230a56))) (q (q (w 0x264c63483cd012a 0x4341c286bf1c82 0x10ac4a8410d80ca 0x19440e8c69070b) (w 0xf862fa85ea879b 0xf8c02043e580ca 0x3652200c55f0bd6 0x12ac3574423807e)) (q (w 0x17b42c682a90966 0xf8c1fd8567028e 0x17d4211840107ca 0xf9635f8e4100ca) (w 0x4c214c14d1c6d 0x17d41f2c3e5143e 0x3054266443780ca 0xd840a385f51a46)))) (q (q (q (w 0x2440ff81c515f6 0x17b450685eb0856 0x17d421b8095012e 0x43435f8e4100ca) (w 0x10dc50e83e4886f 0x436032810d0bea 0x2a521f2c2b10be5 0x276c2f644378cd2)) (q (w 0x194233c847088f 0x9a2255c6bf021a 0x2904046803d807a 0x264c2c68e0102ee) (w 0x159c2b084a5090e 0x1942fd86bf021a 0x28dc4c9896882ef 0x5340a78357007a))) (q (q (w 0x17ec35f810d02ee 0xf9466f403d80ca 0x2ca424581cb07c6 0x159c2b084a508ae) (w 0x434255803d0d7e 0x4b4665403d80ca 0x6c41d386cb0d9a 0x5340a38b0114a6)) (q (w 0x4342fe8051007a 0x19425585fb1252 0x310c654403d8d7e 0x1945ab80130412) (w 0x12ac2fe803d0d7e 0x115c52c412d80ca 0x2d5c10481e300ea 0xf4096801b00ca)))))))) (q (q (q (q (q (q (w 0x1afc03284ab0bfa 0x4b621c8a9c807b 0x2c8c24289930abd 0x115c59481ca82ef) (w 0x5dc1e6814f1306 0x1afc04b8095077a 0xd7a0bbc10d007a 0x133c52f41b184a2)) (q (w 0x17f44cb827c8397 0xef410581cb0bda 0x25c04a810d00ca 0x265a01ec177007a) (w 0x5e46964177890a 0x5e622b858d04c2 0x43403285f508cd 0x2ea0e5c03d0d7e))) (q (q (w 0x70c2f585670856 0xf42fa81cb0177 0x28e4466426180ca 0x9f60398b2684d3) (w 0x72c04a8da10bd9 0x17d40868261143e 0x260a01ec065007a 0x7a2086c14f025a)) (q (w 0x9544b3808d1012 0x4b601e8eed00e2 0x108c0e5c48703b9 0x20cc09684471c82) (w 0x4b601e86bf00ca 0x354362853d0b69 0x28bc0468a41032e 0x1c435f809312ce)))) (q (q (q (w 0x72c40e42619dda 0x444348ca88397 0x9840e5898303d2 0x1afc4198eed09de) (w 0x19409685fb007a 0xa341458208825b 0x20241af41cb945e 0x1c40e58447029a)) (q (w 0xf435f80651dda 0x32a20e5c12d04ba 0x65c00982090516 0x3bb436286cb1b16) (w 0x4b40e585fb12c6 0x3322096c03d00ca 0xa3c1b181cb8dbe 0xaa4101865f03be))) (q (q (w 0x17b403241df849a 0x15a46f083fb03be 0x434020840107c6 0xf435f80650bd6) (w 0x65c52941df825a 0x25d2130c3a703d3 0xa2e1828e8b029a 0x17f46a785690395)) (q (w 0x9f42778363025a 0x1942fd803d0d7e 0x9841458e368397 0x38dc11081e884c3) (w 0x2c04094819283d3 0x1b346c5826103d2 0x14401e86c50d96 0x72c03285fb0bfa))))) (q (q (q (q (w 0x37246a2412983be 0x19408681290397 0xa02094c03d025a 0x157c2b3857f029a) (w 0xd6400d827d0916 0x4c12b86bf088e 0x77e00d8ca5029a 0x15a40f4c6db1991)) (q (w 0x78c03a84ef1a9e 0x8240ef85fd0bf6 0x1947038ca5029a 0x6c01e86bf025a) (w 0x21a435640758252 0x108c68e8723050a 0xf422f810d0802 0x4a603280750bea))) (q (q (w 0x4b603283e100e9 0x24c126844706b1 0xf8c09641df8bea 0x347409481df07f6) (w 0x17d422f810d0846 0x43601e806500ea 0x287c009814d1949 0x17d422f810d0036)) (q (w 0x6e01e806500ea 0x12142728de10abd 0x43621585ea80eb 0x2ee03280bb0035) (w 0x4a62b48e0703d1 0x1942fe86bf1306 0x197c0698385103a 0xf403a86bf0176)))) (q (q (q (w 0x351205dc0650036 0x4a42af40d3885e 0x1afc2f681c303fe 0xf400d80bb00ea) (w 0x1d409440bb80ca 0x2ec2fe803d0d7e 0x353a03ac01b00ca 0x2ec03a855f0996)) (q (w 0x158a03ac01b007a 0x37842d985ad1a7e 0x70c35986ab050e 0x1d42fa872309c6) (w 0x6e01e80650036 0x250449d8a6f11fd 0x1d615485ec807b 0x249a05dcbe506c1))) (q (q (w 0xe6446b412993da 0x77e50f8012825b 0x17c20f1c0930175 0x2edc00d41e9841a) (w 0x88622387108413 0x6c0328423021a 0x15a436d8d24821b 0x1b1c364855f02de)) (q (w 0x70c3848e0700a2 0x7fc506871302ee 0x17ac21781050bda 0x43400980650036) (w 0x43653788fc820b 0x5e2126c3ad0e21 0x159c24284770e26 0x5c0a789830022)))))) (q (q (q (q (q (w 0x31a20bcc01b049a 0x19404883850e26 0x6c1268c590036 0x1c2212bc20902f2) (w 0x9340bc81050d8a 0x1c2a082c2090036 0x82c44685ed0da6 0x19408282570756)) (q (w 0x41600d87190036 0x6c08283af0851 0x5e62438b78820b 0x159a12bc2051add) (w 0x2bd444f42618386 0xa0648188cd11c2 0x394a143c37715c5 0x1cc69b428b8762))) (q (q (w 0xa36127848b194a 0xa3e49b86391285 0x23aa1abc3850029 0x18cc34a436194fa) (w 0xf3656f88cc870b 0x1c2a1f2ca4711c9 0xfee3178855055e 0xab4385869f0c51)) (q (w 0x121c21885f313b6 0x56449842ad87f6 0xf221fdc80710f6 0xac49344018db2) (w 0x238c1fd88ce8057 0x205472b43fb925a 0x157c2b0847f0282 0x2e945e94423946e)))) (q (q (q (w 0x10e62ff8c408853 0x117e49f836f11cd 0x3292233cd0119c9 0x3b6a252c4cf07c6) (w 0x12942b344ab812a 0x12ce089885a894b 0x88604980970441 0x2b52116c22d1241)) (q (w 0x257c26d44cb8b76 0x21444d48471070a 0x290c1f88a49123e 0x248456b890309e6) (w 0xa2c46644719246 0x23842dd86bd05a6 0xf361e688e08517 0x2d82101c2031add))) (q (q (w 0x16ec4cf44cd89e6 0x134647288db1a16 0x323a277c31d1691 0x233227bc8af1a16) (w 0xd5601c891f06aa 0x2de22aec035159d 0x218434b457b87c6 0x18a415f86310d32)) (q (w 0xa2c21c8921116e 0x25c37d857b0862 0xabc2ec82910126 0xac42f98877107e) (w 0x396221cc24d0e22 0x18a42bfcd870dda 0x147421c828b1242 0x35c07485f30806))))) (q (q (q (w 0x248c169831d05ea 0x93449288cd11c2 0xac41c587091316 0x145c38883b1055e) (w 0x15ec2f9428b89e6 0xd9c4b744398032 0x25bc1b383c88b1b 0xd1a2cfc4e713f6)) (q (w 0x99e1b383c904ce 0x11c21a3c1d30c29 0x11c628b8a890876 0x181e11a828b0a8e) (w 0x147468b89a908b5 0x21dc47083550b72 0x13cc60c89c5123e 0x1bec2a387e306ab))) (w 0x145c303822f0522 0x117c98b0516 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1144050660432199899),(4,15089733908562725355524),(5,117571651816631147593515012),(6,1144024267790418046),(7,3758383124),(8,113261375897747),(9,113261375938718),(10,113262785314974),(13,139654688628923),(14,1080970574069645424),(15,1148524568480202803),(18,2292182173068009245929932561891332),(20,1297054836503805975),(21,138553499009116),(22,14351864154960192126980),(23,188186834760201105790816354310),(24,106663500726279),(29,106663500726409),(30,1144046262452551806),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,64469099436978589752428320864226902020),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(44,111608014422123),(49,15089778950057228369924),(50,16711991515),(51,69826572542011),(52,62129655504975),(53,3800470662737129971748),(54,132506654793897),(55,3984960606077253189638),(58,127558852419759),(59,13691617436),(66,14942214005766452543494),(67,572008835561701407),(68,311989605208896916046913601542),(69,9187406393047214530718),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,47834259382294),(77,572013783632502857),(82,1024029),(83,68723235282964),(84,68723637944349),(85,100616455241791),(93,8633932013241286017178),(94,102265185853589),(101,1946361878),(105,1121523315909517519),(106,10470228117),(114,2292182183949005777313539297427460),(117,10256632915856673923090),(118,10256777031044749778962),(119,10256777044239291965458),(120,74960559008592153927794850),(128,819742003801809042),(129,12215058489),(130,16711901371),(134,1135017065582567531),(136,4464440851152175808532),(138,5570494493),(141,14428987415),(145,2545817330752501710854),(148,138553498411100),(150,1135007170179334207),(152,15121510078609214046209153087049875460),(157,1153045213624926301),(165,53879828267044),(168,128108541468858),(172,37783396483962196598063108),(174,34088618950685),(179,16284584582348655929011719492153163780),(180,310768716663095302),(182,132506923524303),(183,7969822186296669520008),(184,62129655570479),(187,1058466322848374947),(188,8670956110176750649490),(189,8670956114025377005730),(200,126457461932231),(201,10805797016),(207,8389492828),(211,1297054836638056472),(215,88521290514584),(216,846779545894019226),(217,140204712927422),(223,1342132618984276011),(224,69826371051551),(225,127558852665547),(227,579420621525194965370460889138),(229,9187519003930767147154),(230,9150666051477522923705),(231,4899495972),(233,60480052453443),(238,1135039063264952522),(239,1044962120968724638),(240,136904634532059),(241,8633932013240480686234),(244,1044962120432017583),(246,69825900961833),(250,10846928735012546469922),(251,10847144907794660253730),(252,10847144912193109418018),(253,131957100642413),(254,1121528813467279513),(257,136904701239465),(260,136904298946747),(263,819750800968704162),(264,1035923583082487970),(267,2951807851953010319397),(269,7158066364011812626543),(271,508937547909816352),(272,140203303690415),(278,128657894211697),(279,77078356169949774509105239),(280,101716705083529),(282,1148547112294113455),(287,1144046262452748399),(293,14647174186978827886626),(294,17114292399),(295,120410080755863),(297,128657894359165),(299,136904701305001),(300,102266796236910),(303,138554170409146),(304,1044962121841500314),(305,123709756661965),(307,2287662008307680649242),(308,123157516632102),(310,66524614680598),(311,50512935704933084584118407525000536089),(314,164713781164942721221266183405686354919428),(318,16913113277),(319,53882311180309),(320,1008923976758902936),(323,8389058580),(326,8634062628077182599319),(327,1135043461243666541),(330,6577381435),(331,91882494631631095138156576),(335,18444965493276002280678106195678068742),(336,128654135607355),(342,347128062019673460063309584136504566210718),(345,1062978719373877406),(352,120960977592515),(355,97318457409704),(356,131953275027628),(381,571989591960371222),(383,1062978718233223341),(385,123157517164654),(394,279253416822489113),(397,69826572541993),(399,76171477256712379035877500),(413,3959873568),(414,3800470677032324751383),(418,12818833518),(419,20106804756345199368739488912499589124),(423,737844302162181460226912567322),(426,4665508862199249842314189046734894),(427,8523382158137434161310),(432,1135009369000755226),(438,51131250573341),(440,68727060521005),(446,8389533741),(449,9150620988537844490281),(450,62129789821008),(451,139654889193585),(464,307037240588836579333829165060),(466,571987942693027871),(475,968387181260554386),(476,1040435979809480854),(480,2324564503652676583444),(482,34088820342816),(486,1008908583326646310),(489,12175729348854992699467),(493,30239925501977),(496,136905372786886),(498,1053944575775178810),(500,117269973957713831009583108),(502,1085497268139327537),(505,8389238857),(506,7449731145),(509,76171182108807199682666598),(510,15637995717),(511,13691822274),(512,4612176961918223188016),(514,3758506013),(522,12027664488512367419458),(523,12027736546106405347394),(524,12027736550504854519879),(525,12027736550504854511682),(526,139654890127486),(529,1085496717578297503),(532,5172638445673047561988331200168056),(536,963883583378350274),(537,1035941177416278210),(538,132506923262125),(539,69826572542026),(540,8523382157587074302110),(542,69827377897575),(544,2271823016320594566124354790293510),(547,1044962120968954014),(549,9298240006267497734348),(550,140201625600182),(554,53880633581589),(555,138553499295917),(556,1080992568865448047),(558,77078319217912082282799267),(559,1135039059975864381),(560,9298240006267497734346),(562,69826169856062),(563,9408830389919034073263),(568,8855491124152259788887),(577,932356736383549611),(580,119860459299015),(583,1486240109874995269),(584,423388398255448090),(594,128657558921370),(596,9298240005716466172002),(597,1058466322848366738),(598,1153054011328929968),(601,5608062417580499017736),(606,117654656983057),(613,7181320251),(614,7181361202),(616,1053952276451098682),(620,62127574949958),(621,1513254010252525640),(622,1513271052884099148),(626,129207314800813),(627,4161208337),(630,1008921229322191048),(631,544969643732164646),(632,9298122885736667512930),(635,6862945462283651186726),(636,9445872506202152861883),(642,508966138702258250),(644,123709488226505),(652,1053962723153600659),(655,8523595807),(671,9445854489053589078169),(672,8120655908),(673,59927142178848),(686,193134968324319696343904960528),(701,8080570227825497587858),(703,77682819030223540509294739),(706,139103322218668),(707,69824827342879),(708,5369307206),(709,61028734484559),(710,118779765956988535008526340),(719,534942657727371861212458492072659976765444),(724,40135932846100),(725,594281947880181792512215367754),(739,68725651423282),(779,193132549993065123368197554182),(780,9445854489604955381913),(781,90069069184355891866329122),(785,817073675336435017756311044138),(786,9187406390847587295390),(790,227803939328038019636633059332),(804,1080992567791419460),(811,139104127639708),(812,131953878605916),(816,129205368479919),(830,1765429197884588056),(848,68010084208624867069845650),(881,5839028249),(882,563009331210420253),(885,562984042040238121),(887,71334888345387139324649534),(898,66524480462884),(905,17114833145),(906,69826169856055),(908,17114800369),(914,139103993028781),(916,307037240588805054136437571588),(918,4161200150),(919,1040435979809530006),(920,14499438098204019703812),(921,14499451609002901815300),(922,14647012050793696116740),(923,69825095983126),(924,14794586003383372529668),(925,14942159955973048942596),(926,14794631044877875544068),(927,15089787958356128956422),(929,14462607681895216250904),(930,3252489),(931,14315015698961427202052),(932,188180185373013794954013704196),(933,14610163604140780027908),(934,14794640053176776130566),(935,14942204997467551956996),(936,3186967),(937,14351918195407746891782),(938,7248314409),(939,14610172612439680614406),(940,3186983),(941,76775423585595594822565947),(942,235235811468354868127023104006),(943,3219755),(945,3252503),(947,3186971),(948,3219739),(953,38388006738036867981164548),(955,3219787),(957,579387977797812130688010534940),(959,3350823),(960,3219821),(961,3318091),(963,3285291),(968,120406859030587),(969,106663500726277),(970,3187015),(972,3252551),(974,3187019),(975,106663500726289),(977,13691838661),(984,6577430605),(985,3187039),(986,144294678647088453969743795054987790475282),(989,981891382267494490),(990,7248511044),(991,449222240309811765080014312444696746885159),(992,873800593164091450),(993,45084540559397),(995,2515296122368746694291070814126084),(996,3187055),(998,873790697559441448),(1001,62129588461642),(1002,927837191354384408),(1003,927851486079336520),(1004,1053948976305422442),(1005,69826371084375),(1006,15034138707),(1008,47832917008409),(1009,17114259631),(1010,75263602025642968384422024),(1014,572019282264416343),(1016,495452590437032015),(1022,968378385771577503),(1026,1139541013624758459),(1030,139103053766828),(1032,139104396091548),(1034,132507057873052),(1040,7248601156),(1041,1053942376483864633),(1042,873798394140835894),(1044,963883581633183830),(1045,1297054836638056469),(1046,972895730032459922),(1051,53879828267049),(1053,508939747201572905),(1054,4026941481),(1056,4026990609),(1058,131949918642217),(1060,132506923384988),(1062,8043600154838470156311),(1068,69825297080375),(1070,544969643463589910),(1072,2555858464789129534723152861593606),(1074,1157564209167204464),(1078,32439351566358),(1082,981897980142665818),(1084,129758144192675),(1086,139650191056955),(1088,900822191331016762),(1090,68723235242004),(1092,8523276326),(1096,4026982436),(1101,8523364145387386757278),(1116,66523205230612),(1188,139651399532613),(1189,14462598659850004201478),(1190,1582191371073917402547305542893572),(1191,17115575208504905251154860536659836932),(1193,15034024005),(1194,127008694264009),(1195,1024108),(1196,1024113),(1197,69826370822199),(1198,129207382008015),(1200,15906152546),(1201,129205368479907),(1202,1541626551262151142884897198227460),(1205,14351864145614343290884),(1206,1085496715363246236),(1207,14499483139698522718212),(1208,1582216129875072045039775274549252),(1209,8855365003568129228912),(1210,113261375971486),(1211,1058466322043101370),(1212,113261375897751),(1213,128655343722588),(1215,3210012722792375926809),(1216,1144042955796766823),(1217,120960977428627),(1218,17114292383),(1219,15033630741),(1220,1144031966519083100),(1221,17114833137),(1222,131957099831405),(1223,60480320782378),(1225,1135039063399334109),(1226,62129789820970),(1228,1769969080590188548),(1229,6577414194),(1230,7248601124),(1231,6577266724),(1232,68723436617764),(1234,745477),(1235,1040449724912836774),(1236,463924643528065103),(1237,3758505989),(1238,69823149498407),(1239,3252519),(1240,6912770084),(1241,9372081028500267327591),(1242,495452590436900937),(1243,69826572509246),(1244,34088820293674),(1246,1040432681274646678),(1247,8389361723),(1248,109407246106646),(1249,9445818463006959984816),(1250,712709),(1251,572004986935042073),(1252,69824827506767),(1253,68723436503066),(1254,8523472958),(1255,1040450275608436886),(1256,103907607314464),(1257,3758301189),(1258,123709488177302),(1259,8523489359),(1260,8389058596),(1262,132506655056073),(1263,127558852468905),(1264,69826572509222),(1265,6912786470),(1266,7382818886),(1267,69826572509254),(1268,1884165),(1269,69825901346895),(1270,8389533788),(1271,8389533756),(1272,4563820564),(1273,68723637968922),(1274,8389533755),(1275,495452590436966473),(1276,8523595831),(1277,2292105426830165765949484571869188),(1278,15571148839),(1279,8523726903),(1280,128651249950725),(1281,752135226389880882),(1282,15502729255),(1283,972895730905194646),(1284,132506654941350),(1285,6174613540),(1286,1044962120633270430),(1287,8523409190180558913694),(1289,118211527385238),(1290,76472638732914563931914398),(1291,2693476858882863341588),(1292,14832672962),(1293,127558852731075),(1294,127558852731087),(1296,70126220762173494508462216),(1297,2576143350272859703850055873200134),(1298,7248560201),(1299,34088618967085),(1300,6174687257),(1301,68727060914268),(1302,66524614713392),(1304,14462819345029113585670),(1305,1024092),(1306,9150409311109021220904),(1307,129207382008003),(1308,4161200166),(1309,6174728217),(1310,15905644580),(1311,34088618926117),(1313,7584178244),(1314,53881573171255),(1316,876621),(1317,1080973869248774242),(1319,265743168031834134),(1320,69826169856038),(1321,127007418859678),(1322,69826169856070),(1323,4686035974913290977284),(1325,8389484585),(1326,1044962120432017571),(1327,127006882062499),(1328,6577381426),(1329,6174728212),(1330,69826572542046),(1331,6174728260),(1332,6174687305),(1333,62129789829161),(1334,1035941175671111782),(1335,7584178249),(1336,6308945942),(1337,7584145453),(1338,6912925751),(1339,6912770089),(1340,15033909299),(1341,56631157776457),(1342,4161232922),(1343,60480052191267),(1344,6174687261),(1345,100065961246871),(1346,102266125508775),(1347,30789681315865),(1348,131957100642504),(1349,127008090284227),(1350,6577225769),(1351,7248601129),(1352,7971175161069866637179166232985604),(1353,62129588461638),(1355,569483248557709473859642834972),(1356,3959676954),(1357,3984960641262296367110),(1359,38388006738019825550934020),(1360,69826169856094),(1361,463918595878494230),(1362,8523669551),(1363,38388006738036318225350660),(1364,7584178212),(1365,60480052453449),(1366,8523726907),(1367,6174761033),(1368,17114734817),(1369,127558852354211),(1370,14499703833672449916932),(1371,6912884786),(1372,1810557),(1373,2089281327771039405301756061679620),(1374,508940846511759392),(1375,14832083052),(1376,1148554809882443962),(1377,572019281995948105),(1378,9445818463005818986669),(1379,62129655382057),(1380,9408767321931125080118),(1381,32989308715044),(1382,2089023),(1383,1582161660512826952449269436645382),(1384,1148556460089540832),(1386,6577340475),(1387,15705358435),(1388,12483739699),(1389,119860189937733),(1390,265743168031834150),(1391,32439351566374),(1392,7248601161),(1394,13758865594),(1395,423386199232225359),(1396,69824827285535),(1397,571990141984759834),(1398,1040435979876753577),(1399,7382818854),(1400,136355617022187),(1401,855787295844081821),(1402,47832715681817),(1403,1058450378654703779),(1404,70125667467947571225632921),(1406,2089303612203088261587729672962052),(1407,7248633924),(1408,1269909),(1410,38388006724509026668822532),(1411,2287648496959042740265),(1412,68727060914236),(1413,418880399104999474),(1414,51683154124870),(1415,69825095983174),(1416,391843957598208031),(1417,499930348655099951),(1418,1067481766225600674),(1419,129758144356557),(1420,1139539911093215405),(1421,59930027982904),(1422,1143997876692025394),(1423,123709488177350),(1424,77380440019376194557911200),(1425,129758144454863),(1426,127008023109798),(1429,102266796236894),(1430,7181393970),(1432,1941629),(1434,1144042956669296749),(1435,8523595835),(1436,14647012062340782800900),(1437,132506654941382),(1438,876589),(1441,1053942376752324662),(1442,884741),(1443,562982392772878384),(1444,279255616248537126),(1445,483369),(1446,127961291594075644193300841144209903845382),(1447,126458199302230),(1448,1035945567811420210),(1449,6174687309),(1450,1237808428613900994150928904167164654137769990),(1452,1144016572148334655),(1453,119861129478212),(1454,104465954168855),(1455,139649252048955),(1456,7181320242),(1457,9150512907099087233144),(1458,58830784970802),(1459,571989592027619350),(1460,62129789599785),(1461,16913350880),(1462,118761685704863),(1463,968378385838825625),(1464,544997681480040489),(1466,53882177216562),(1467,118761685704857),(1469,21103746035580492607337230204225503236),(1470,14647124667723489001476),(1471,1751945887061426180),(1473,1080990369439539311),(1474,16711942268),(1475,6107578445),(1476,12175328524639866028107),(1477,66524480495657),(1478,495454789460140074),(1479,2693476862731758125081),(1480,76169189644240363620548646),(1481,5838921759),(1482,3959881757),(1483,1248968329119399527176746130041626525287186438),(1484,128657222557782),(1485,7248355364),(1486,753683),(1487,20856184249870266742734854),(1488,851265545885409330),(1489,1058448727709048926),(1490,77078319217912082282799263),(1491,499930348118155300),(1492,8080236888327092396082),(1493,136355146301539),(1494,8120508433),(1495,5503524884),(1496,927841590474686518),(1497,139652339056723),(1498,14497275927),(1499,17114800353),(1500,1769960285570908164),(1502,1053965466630742119),(1503,15033761851),(1504,127008023060646),(1505,4899520520),(1506,30788271939592),(1507,62129789829167),(1508,69825901289551),(1509,1135020367473262716),(1510,136903627563161),(1511,9150639029325103300719),(1512,51682885148691),(1513,1117005968963780728),(1514,927837192025522216),(1515,14499546182396724600850),(1516,283757564930498568),(1518,1008921229322182856),(1519,1024045),(1520,1144006672785481777),(1521,15839617067),(1523,900763910636969992),(1526,21103746045484012921620272403418497028),(1527,117660227125299),(1528,860289795624386711),(1529,127006882062511),(1530,131953878605882),(1531,1058450378587496602),(1532,563012079989489709),(1533,1053954476615459010),(1535,2287662005008608698387),(1536,136904701567177),(1537,1157564208227508426),(1538,6308945990),(1539,1582191376212774491127563522457604),(1541,60480052076579),(1542,698225990808482368784529850389),(1543,9150666051477522923688),(1544,50033282621513),(1545,7583932457),(1547,69826572542014),(1548,5839142919),(1549,47833923788870),(1550,69826572066863),(1551,131952670662715),(1552,6577340471),(1553,7584202769),(1554,69825364353097),(1555,1747441190875791432),(1556,123157517164638),(1558,117661368910023),(1559,5503524889),(1560,4026941465),(1561,68727060693040),(1562,1342130966160039973),(1563,737844302235972945069583220773),(1564,51683221266458),(1565,69826371084367),(1566,13422370833),(1567,69825901322319),(1568,127558852403369),(1570,69825095983166),(1571,47833655304214),(1572,252231819058339862),(1573,132506654728361),(1574,12684951717),(1575,118761685901513),(1576,17115392637104586048578121610167451652),(1577,1927017100693637863179502787624964),(1578,671779),(1579,53881573171235),(1580,123159128162462),(1581,54429852565540),(1582,59377654890532),(1585,104466155413658),(1586,9371630605862884007959),(1587,8560081976655522889765),(1589,72846340934460285912662152),(1590,5503483929),(1591,123157517164566),(1592,75264524574546076341141640),(1594,860289795624386715),(1595,55617339931267281554931848),(1597,170849024859902946555495235588),(1598,170849024859871421358103642116),(1599,1513279301301706828),(1600,75264229494198190269325506),(1601,139104396075210),(1602,69825095983159),(1603,5839069209),(1604,968387181864665239),(1605,245135098992517561557031370756),(1606,7248355348),(1609,68725584134173),(1610,572004986935435337),(1611,1751954682080706564),(1613,8389353501),(1614,7248560169),(1615,104465886920727),(1616,1024091),(1617,54431328804884),(1618,1053962723153952922),(1619,571987942693027878),(1620,129758144192687),(1621,571987942693027887),(1622,3758506029),(1623,8389492795),(1624,69826572378191),(1625,4169450580208131653679),(1626,5838970909),(1627,47832917016605),(1628,5839134797),(1629,1053968768856744030),(1630,17114833121),(1631,572019280922140734),(1632,6174760980),(1633,66524480421913),(1634,1153060608667254845),(1635,571987942693027862),(1638,8389492813),(1639,30789345812518),(1640,51132458631204),(1641,59928887050277),(1643,8389451853),(1644,3758465044),(1645,117572721930475793989894150),(1646,17181958207),(1649,4026982425),(1651,68723235242009),(1652,495455339820146730),(1653,571991241563504671),(1654,314463973982547148126529126406),(1656,123709488029849),(1657,8389353492),(1658,8389353532),(1659,140203907621054),(1660,1153045214430625825),(1662,117659958665270),(1663,140204646015100),(1665,32989107314727),(1667,9298122867041077018679),(1668,6913015815),(1669,102265856147493),(1670,97310940299320),(1671,17114292407),(1672,131954214576300),(1673,8523096095),(1674,123159933067357),(1675,5839044630),(1677,1013428126947401881),(1680,574473699433001613256558190728),(1681,855786745417285800),(1683,8389492827),(1685,8633895951455629451327),(1687,8560081976655388672039),(1688,1049443179064270998),(1689,418865555026714644),(1690,59927544922157),(1691,102265051635863),(1692,66525017374745),(1693,1080966173539803194),(1696,9372081014210508816508),(1697,127558852468911),(1701,97318457401512),(1704,77380144848956865627381960),(1707,968380583385489559),(1710,77380144848943669944123561),(1711,58829375496247),(1712,120960977461407),(1714,8892393620597372346543),(1715,14497275975),(1717,9335137998565172584656),(1718,8892371098751414689994),(1719,136904701190310),(1722,8670983144969795371167),(1724,69822679687203),(1727,927843789497942074),(1732,37783101092860988099788804),(1733,77380107905920325006196896),(1734,1144046254264148023),(1736,4026736659),(1737,968378385771602073),(1739,1040445326866325670),(1740,56628607336493),(1742,255040736181485135105280311300),(1743,65893836438640557743071303),(1745,139101912670395),(1747,8670897547437199876254),(1748,69826572410959),(1749,1053959968133062742),(1750,8855473100951147896918),(1751,1053925883809447993),(1752,100065759666233),(1753,8892393620597372215465),(1754,72544109294885952004866184),(1755,103914654646424),(1756,8523364145386782736542),(1758,9445818460806795608232),(1759,1144027566728003710),(1760,9445818463005819003055),(1761,127008023011494),(1762,8523364145387923792055),(1765,1148531167764930743),(1768,1040440378393026711),(1769,17114259615),(1772,1085496717510803612),(1775,16108044413),(1777,7181205545),(1778,7181205540),(1779,1080992564704575596),(1782,64685132263725575039074459),(1785,117660227100730),(1786,131955757547603),(1787,60480321019942),(1790,139651869827258),(1791,1148531167496429731),(1792,129758144225455),(1794,1144046262451945540),(1795,138554573144173),(1797,9150639002939575582780),(1800,16644489273),(1802,72543150109230114912059504),(1808,10201006085),(1809,9150422796065487421466),(1810,9372081028504428544124),(1811,8855473085557985108026),(1812,9372063014105919062136),(1817,1053944575909773375),(1820,128656149364835),(1823,104465954168871),(1825,7896044216645155479575),(1826,14697603147),(1828,129758144192685),(1831,572013784102264911),(1832,9297996782744386895935),(1838,1062978718501462174),(1840,837769594772381754),(1843,123157785600063),(1844,986394981894971547),(1846,779216205366214819),(1847,1062978718367342748),(1848,1116992771199557683),(1849,5503483933),(1850,1080963973643755579),(1853,1035930177400258623),(1854,1080966176425631856),(1855,1053968769125179486),(1856,1053968771675316318),(1857,900822188578897983),(1858,1080992565912641628),(1861,1040435979876753583),(1865,1144050657008746559),(1867,21103583714416332946942206356913963012),(1868,7600900832114974679198),(1871,8486403093895949672520),(1872,1035927978377003071),(1873,1144046258962169919),(1874,138549740404773),(1875,1053942376886517823),(1878,128657893859437),(1881,855787295844196525),(1884,136353804124243),(1885,138554169589859),(1886,128654135623748),(1888,138554573144189),(1890,14832697541),(1893,1157548814125162694),(1895,1080992568865447998),(1896,9372026979811073187934),(1897,427872753006354440),(1898,68723637968938),(1900,1058414636070035506),(1905,914291204744372322),(1907,8634112156673470488634),(1908,8855491124145750409254),(1915,9445818456959310553289),(1917,1013429226660176027),(1918,8389320781),(1919,1116994970558857324),(1920,1139539913039372460),(1922,495452590436917327),(1924,563009882308452372),(1928,2576175528250441160245465306939396),(1930,1135043458022441068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2178986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c145cebb09e1 0x88450482ac88b7 0x1c441588093012e 0x2b4412683b108b6) (w 0x8be11785170e22 0xab629082f10bc9 0x238446685b91489 0x8bc126891f0fc6)) (q (w 0xbc6481822f89e6 0x2a2222dca6f11b5 0x10e4146852b084e 0x24c04b87110562) (w 0xbd2278c2f1049a 0x233208dca930236 0x2852303c8e1071a 0x199c549840300b2))) (q (q (w 0x15ea304c093123e 0x13c430440198032 0x248c490824d05e2 0x24c0bc808e85e3) (w 0xabc2bf8e0082f3 0x3972278c7110e12 0x24c04b857b8dce 0x13c40bc457f8e12)) (q (w 0x9344c582f10afe 0xd82278cad105e3 0x10e4652812f04a6 0xac41c580970126) (w 0xd8612682f10e22 0x36722bfc25311d5 0x1784454867b01ba 0x100c00c84330a6a)))) (q (q (q (w 0xbd406b852b0a4a 0xb4c18e86bd1722 0x222c40b893911ae 0x2b5c48f809304a6) (w 0x2ea200cc0970afe 0xd8400c425386d6 0x240c3f187110716 0x66178824d045e)) (q (w 0xd86110869f1c01 0x36ca129c2d304a5 0x1144224823912c2 0x35c29585250866) (w 0xb4c2dc831d05ea 0x1f8c04b88d7063e 0x25dc15582b10716 0x1c44384836102a2))) (q (q (w 0x284c05f8790863f 0x189c357817917ba 0xc7c65786310566 0xaac049809711c2) (w 0x1c241b0891f02a2 0x13c411789030e22 0x249412682f10032 0x640828ac08033)) (q (w 0x88464085f282a3 0x1c441588439012e 0x24c00c8065020a 0x15840388d3682f3) (w 0x264c25386650a4a 0x884700862f0da2 0x1c4c384817902a2 0x41438882af0e32))))) (q (q (q (q (w 0x23ea00cc01900ca 0x262c544407187ee 0xb04762835682a3 0x886374855e82f3) (w 0x2440ff85f3099e 0x29820bcc70902f2 0x17fc506422f8596 0xebc0a8822d0032)) (q (w 0x28fc2e841518e22 0x262c0a88922845b 0xd468b883882a3 0x13cc26540358072) (w 0x34ba159c90311c2 0x2d2402581c9056a 0x23440e38541145a 0x2b6430382b311ca))) (q (q (w 0xd9470585ff064e 0x262c54482b311ca 0x2620e3c92502a2 0xace3a9896b01ce) (w 0xba160c2051b2d 0x22dc53083f105b6 0x16ec5548a431492 0x24845448cb70582)) (q (w 0xbe273883f1206 0x29245308a3f02cd 0x139c2dd8aa91486 0x23820b3ccb7138a) (w 0x262c388838b005e 0x262017c1c702a2 0x374c62c415181d6 0x71c00c802f0583)))) (q (q (q (w 0x3852017c925064e 0x71e1d98dff1b96 0xbe4c5802f1245 0xbc2a3868d08e1) (w 0xbc63098a60805f 0x1a5c34a8cb913f5 0x1a5a18fcc23138a 0x240a1abc2bd0c6e)) (q (w 0x2dc40fa402f805e 0x1e9431182450686 0xb6439880090ef2 0xb6c16c8c0705b6) (w 0x71c38840098d7a 0xbc4c58922838f 0x9160ac88d0805f 0xd6a017c02f16d5))) (q (q (w 0x1af21a1c14d075e 0x39c62443619d76 0x1d2c3a387350566 0x23ac16983608567) (w 0x11262dd822e8873 0x12140bb84e502f5 0x5de38883af14a6 0x157c78086ed05fd)) (q (w 0xbfe00c8c5882f7 0xbfc0bdc48502f5 0x11464c2802f0e12 0xbfa0bdc17b0e11) (w 0x2b4217fc711075e 0x114401782ff02da 0x1db409c826682db 0xbd407387390566)))))) (q (q (q (q (q (w 0x7cc17942ff85a6 0x181c1aa82d3063a 0xd9c394435591c2 0x30c41d8a630a22) (w 0x114c2ff8125116e 0x227c2f98431089e 0x248c1e68af503ca 0xc744e284f311c2)) (q (w 0x32dc4c586d70a8e 0x28e2092c31d09ce 0x4941b3c5ed03ca 0x2fc44bb838b119a) (w 0x640b683b5032e 0x247a092c02f0e22 0x1bec0b6835586aa 0x49609288cd0a8e))) (q (q (w 0x294a1aac3551199 0xb021e6c7110766 0x49648181250032 0x4942428c030e11) (w 0x7141074125805e 0x1a7c21886290be6 0x3b620e2c5f70bf2 0x249c466844f85a6)) (q (w 0x238427788cc88a3 0x1cac0e285ed03ca 0x1c44384838b12ee 0x4940b6802f0032) (w 0x7141aa8902838b 0xb040b686fb0a8e 0x51442441c58032 0x1cac24284ab0ace)))) (q (q (q (w 0xbc09281c50e12 0x2e7c286402f82da 0xbe0178924824b 0x14aa0a2c011076d) (w 0x1c440ce819b094a 0x5b60178019028a 0x1c4438486e91ac1 0x71600c802f028a)) (q (w 0x714388838b08a1 0x5b45d288e102da 0x7140178019028a 0xbc00c81451ba6) (w 0x14d40bc8c0e82db 0x14ac4c5809501e6 0x260a079c42f0a46 0x113407981010dd2))) (q (q (w 0x14ac38480950032 0x3744017816d085e 0xbc388842f0a56 0x1f4c48f402f82da) (w 0x88423589231242 0xbe4c5802f0e12 0x1bc4376838b0ddd 0x2574388817b101a)) (q (w 0x1b040b6802f0e12 0x3ce35f802f924a 0xbc080c10504bd 0xf8c218416d81e6) (w 0x5ee580812682f3 0xa020e2c1050899 0x1b4436980510256 0x10c40cb85eb0bfa))))) (q (q (q (q (w 0x640e28bf1076a 0x1c24082871112ee 0x146017806502da 0x7161e6848508c1) (w 0x115c4c98a850c51 0x17ec2f685610443 0x1c640e28c7500a2 0x1940b6871101e6)) (q (w 0x14601781050032 0x149411086d10bd9 0x31d45f880510ac2 0x3cc0828019038a) (w 0x5b438487110e32 0x117a00cc02f00ca 0x2b641b086dd12b2 0x2322017c4f31c0e))) (q (q (w 0x2374484890d02b2 0x3c5401787fb10de 0x1c7412687e31c0e 0x119a017c0190e2e) (w 0x28ac584856906c6 0xacc041827480a3 0x13cc53085c30b8a 0x14ac350852281e7)) (q (w 0x2554086416d8032 0x88649c8019038b 0xc74110811b1261 0x235c49f82d3071a) (w 0x116a08dc93911d6 0x234a110cb0906d6 0x2342129c8e704a6 0x88443f88e51b12)))) (q (q (q (w 0x14c46d88e2104a6 0x283c1c5828d0a4a 0x25c00c89550e22 0x3a12110c11b0126) (w 0xfec2e085ab1c8a 0x39d412942758c6a 0x914472425391ce 0x94c13a880b10fe)) (q (w 0x1c74126811b0442 0xbe01780190e2e 0x100c291852d0219 0x24fc49885c10bc2) (w 0xba086c0191272 0x1294765402f8fc6 0x24da08dc0190ac2 0x250c38e893d00a2))) (q (q (w 0x3bfc00c8717005e 0x24dc4a1893d0c6a 0x6438e8717005e 0x28ac7228504805f) (w 0x170452240518c6a 0xbe01787088443 0x91627982cb06c1 0x235a126c5ff0951)) (q (w 0x6438b890d048a 0x9d64fe82f2848b 0xafc0f58617079d 0x2f2c217816c8503) (w 0x91408d814d029e 0x6438b802f1a1e 0x13cc21c88d6848b 0x230412689de851b))))))) (q (q (q (q (q (q (w 0xe2c75d8167065a 0x24fc49c88530e22 0x1c74486828d11d6 0x9140e280190e2e) (w 0x1c7438b893f1272 0x1e843df41678032 0x13cc35e8b390f0a 0x17042f184110826)) (q (w 0x71468788d6838b 0x214c40b85470682 0x17041ab890d0bc2 0x24fc49c89310cce) (w 0x23ac1a38008838b 0x104c20885e3038a 0x151c48684f30bc2 0x170442988171116))) (q (q (w 0x24fc49c89310cce 0x59c4988667021a 0x1c7438b8939127e 0xd0a004c7090032) (w 0xbe2086cb0906c6 0xf3a0b3c521140a 0x1c746ef41c5834e 0x3332004c0090032)) (q (w 0x104415642458c8e 0x1d2c0798b390d72 0x1a52079c0a509e6 0x1f62126c06915ce) (w 0xa3600a80110026 0x10bc38883ab02d9 0x26004870882db 0x3ce18e824501e5)))) (q (q (q (w 0x1c7449e810d126d 0x1c5c4a1802f17a6 0x18d477f80090032 0x1c5c4a1871d127a) (w 0x1c2400489370032 0x242668936805f 0x18d41f88afe821b 0x2941bc874b0e6a)) (q (w 0x213c4098b09048a 0x24dc38b8943110e 0x2400c871d127a 0x242c08682d705aa) (w 0x3bfa086c00911aa 0x18d4388810d0756 0x1c5c4a1871d127a 0x43600489370032))) (q (q (w 0x53c0b68051125d 0x24f40178095089a 0x6438b89430e3a 0x43408d8009126e) (w 0xbc6878efe805f 0x1c5c49e89430c6a 0x2449b80190e3a 0xdf407940098e12)) (q (w 0x14665c84da805f 0x104295802f1051 0x1e7c3c98031003a 0x25e40088a6d1762) (w 0x11745d28bcb002a 0x2da2079c23502ee 0x2304140858b0976 0x100c218851d0bfe))))) (q (q (q (q (w 0x79407485f30bda 0x2bd45c88a4f196e 0x23ac18e84f305a6 0x235c486888b10a6) (w 0x1a414088ae821b 0x100c218851d0bfe 0x17cc69d86e50bda 0x79476c8c1909ce)) (q (w 0x59c179897f01d2 0x1c444bb838b09e6 0x56446e411b863a 0xb2c08d87fb10de) (w 0x1c441c58977021a 0x2438b871d01e6 0x27d4462411b8032 0xe2c086811b02b3))) (q (q (w 0x1c5c079871112ee 0x43600480190e3a 0xda451284d91915 0x214c40b888b0696) (w 0x3804318840311d6 0x3640978c7504ce 0x14c42d188a90ac2 0x79406b85f30a4a)) (q (w 0xc741698b91149e 0x1c5c46b88eb11fa 0x644aa87110716 0x28941f98c8a8237) (w 0x36463a8e010c62 0x168c44b8561014a 0x2fe406b85250a62 0x20c443388db05ea)))) (q (q (q (w 0xc74388838b0fe6 0x3b6400c89550236 0x59e08d87110716 0xb4c46d8d3b1449) (w 0x255438e81670d72 0x1c5c079811b0032 0x46c0ac80190e3a 0x1c7438b80f3021a)) (q (w 0x234a086c0090032 0x434473893f089e 0x1c5c07987110716 0x43600480190e3a) (w 0x46e24e849f14cd 0x162c03481d305fe 0x39c57e8c050112 0xbd40f981f101d2))) (q (q (w 0xc741698cb71722 0x214c47584f3071a 0x24c4486888b102e 0xbc471408991ae) (w 0x1fcc418886711ba 0x6ec05a87b4805f 0x293c05483490696 0xdac1c6837115ba)) (q (w 0xba0b3c31d005e 0x2240ac816705a6 0x10ca017c6110df6 0x14ac29685a3146e) (w 0xbd2044c0190a4a 0xb2c18e80d7159a 0x3cc2a3802f0112 0x56600c871d0e2e)))))) (q (q (q (q (q (w 0x20920b3c1990f21 0x18c42b08e5d017e 0x59c4df8caf0ad2 0x121c0ac88d7118a) (w 0x151c0178089049e 0x6438e871701e6 0xbc129893e805f 0x1c7400480f3021a)) (q (w 0x35fa017c0190e2e 0x29c2044c7e31ba6 0x374c5e540bf993e 0x27d400c87170fc6) (w 0x2260178d0f0112 0x71a079c01512e5 0x1c7401787e30112 0x1c74225402f8032))) (q (q (w 0x6438b82630113 0x2be2017c009005e 0xbc384410d89be 0x2411a8428805f) (w 0x27bc49e4159805e 0x250c38e816786d6 0x6438b815911d2 0x1c22017c709005e)) (q (w 0xbc65e82630112 0x645db80190012 0x662dd8a248013 0xbe0c1818105e9) (w 0x1442044c56d1475 0xa1c4a341598246 0xce445580cf0d7e 0x25020b6c33511b2)))) (q (q (q (w 0x24a4391817792b2 0x5b436a86bf128e 0xa9c15583588307 0x5844b241bb858e) (w 0x31417441c78166 0x2402062c32b05a2 0x1a11ac4f509e6 0x2ecc28842458012)) (q (w 0x2b3c002841684a7 0x1e6c2798a710a3a 0x70c24542638e7e 0xdd43a3426787c6) (w 0x315417682d112d6 0xb2c4cd42878d7a 0xaae68a8926854f 0x269a156c3d50829))) (q (q (w 0x1afc4a342c1840a 0xd0e32183e885ff 0xd1e47389e711c5 0x1aca1aac52f0a49) (w 0xe64465407580ea 0xd8627486aa86af 0x24021b5c3f711f9 0x18e448a4371909a)) (q (w 0x2cd44a3437d9236 0x2d2472182f8871b 0xed65a188d68757 0x39821dbc3e511d5) (w 0x8d21e6cb5910fa 0xd6a1f2cbb30012 0x122431343e98716 0xda42c643f38bd6))))) (q (q (q (q (w 0xfee05985c686d3 0xfec16f8c970d79 0x9e40b0849d0e8e 0x13d467a86db0a1a) (w 0x140c2808c5087f7 0xb2c35e826d05e6 0x11b433d861c8827 0x16d40b981ae8853)) (q (w 0x348404a81738b5a 0x1aec19582e68867 0x336066850e8873 0x31aa225c52d139d) (w 0x3164226c5390c02 0x14bc62c444f8fae 0x25d42f7806488a3 0x4c00a80110082))) (q (q (w 0x2f2c2b6850c88a7 0x114c43a84f50d7e 0xfdc53b445387ee 0x29b43018bd508af) (w 0xec22784530bea 0x4c00a80110082 0x44009882c889f 0x1f02228c451002a)) (q (w 0x28e2229cac91696 0x316438d81ef19ba 0x542298a5314da 0x2f2a229c0130022) (w 0x114441486bf0112 0x1176004887508b7 0x25e422e87e50fa9 0x5400980110076)))) (q (q (q (w 0x4c00884530f9a 0x116c3ea4453802a 0x2443a84530a7a 0x1f84414445398b2) (w 0x114c6df839908a2 0xce429e816e88b7 0xec4bc845b0faa 0x31640098011002a)) (q (w 0x1f020b7c6251762 0x114c6df8209183e 0x542278c5902de 0x21d20b7c0110026) (w 0x36fc1cc816f188a 0x5be228882908a6 0x209410d83450619 0x744bc897502de))) (q (q (w 0x4c0088015089e 0x8e20b7c4531b7e 0x17e42f8420984f6 0x54008804112ea) (w 0xe644db421b8026 0x1ab41b18d0c868b 0x1c842be80070df2 0xcf42818b54889f)) (q (w 0x21d42098c45074a 0x1a0c2ee85df089e 0xb2c51c826d0e02 0xa341a280f30ca2) (w 0xe645298a6d08ca 0x1e7c3c98031063a 0x1bec00a80130022 0x104e62c816f17a6)))))))) (q (q (q (q (q (q (q (w 0x3114228c1451051 0x1944193844f10ea 0x86c5368465051a 0x31640b78bd30df6) (w 0x86c05588248437 0x5400989750022 0x29b210dc41312f2 0x1044ba85f3136e)) (q (w 0x4400a821b003a 0x104c41280ab0026 0x5400989750022 0x69414b401d92f2) (w 0xe6418688248437 0xc9c3b9428d8716 0x2f4c00e8bcb0827 0xc43c9879f02de))) (q (q (w 0x7600a80130022 0x2d3428e83d908e5 0x72227c4fb0b22 0x444bc8975051a) (w 0x29b200ec0150026 0x13d455b428d94a6 0x36fc004887508a7 0x4400f828d003a)) (q (w 0x746df80150026 0x7445be86bc803b 0xca400f883688b7 0x5bc5e9801d17aa) (w 0x5400980110b72 0x1d5c34285e2803f 0xb3c16887351576 0x13142f3445d8d72)))) (q (q (q (w 0x316222fc9eb0d06 0x1cc420387d70a5a 0x1a14414894b0a52 0x1c042f2851b031a) (w 0x1ae416b89f908be 0xe646bc82f9194e 0x1e4c018897903de 0x5400880410f3e)) (q (w 0xcb400f8dbf0026 0x5bc5e9801d17aa 0x10442cd845c83df 0x1e4c01881451052) (w 0x4c4e687030f3e 0x36fc2f280150022 0x1ae400e8bd5003e 0x1046021844085f3))) (q (q (w 0xf745e5857508e9 0x36f41f3872114ce 0x10443eb84eb08c6 0x1ddc3b28abb01d6) (w 0x252c3a680b7000e 0x31142cd8d170f76 0x1e7c01d87930062 0x1c0c23285d90082)) (q (w 0x1a144db80f3139a 0x1aec35c81ef18b2 0x36fc38082f90bbe 0x5bc00e8bd5003e) (w 0x114400980150022 0x1d1c15d83ce8083 0xcb465b8c1b034e 0x1dd43a987930822))))) (q (q (q (q (w 0x514414859b0e9a 0xc43cf8703136e 0x273400a80130022 0x745ea87010d0a) (w 0x7c6df816f17a6 0x170c06d8730803b 0x298468b87d50b8a 0x1f5c2758d210a76)) (q (w 0x3cc01d8793003a 0xc42cd894b18b2 0x1eec00386850f3e 0x1040a28829188a) (w 0x26dc3818701139a 0x4400980151b7e 0x1e2ec801f02de 0x20a400385db14c1))) (q (q (w 0x36fc3808041028a 0x7bc41280ab003e 0x4c008897912ea 0x23da003c28d002a) (w 0x25c1de40118c66 0x1bfc15287028027 0x7650185ee802b 0x7e46e82d31191)) (q (w 0x2cea018c5f9041d 0x164448d403b884a 0x2ae2b6891c8083 0x1222012c1650049) (w 0xd8c1f440f39aea 0x289435c86dd05e6 0x794542813f063a 0x1b446c85ed128e)))) (q (q (q (w 0x312c00388ff0caa 0x18c440a84eb0ca2 0x17e435984e30d5a 0x7be07985ea82df) (w 0x1c0b786550c5e 0x12b435984e31896 0x5be2fc89450d5a 0x189c35584a103dd)) (q (w 0x6a409d819e851b 0xa3431888150d4a 0x12846d1413b928e 0x189c35586f9150a) (w 0x4ec32885850c52 0x4ee0b782c50bf2 0x17b20cfc65306c1 0x251a09dc5f90276))) (q (q (w 0x64c1ad428d957e 0xa342d981ad1b6e 0x19444a38b4711da 0xef427186ab0c62) (w 0x67c03b813b000e 0xad416282c3063a 0x23642fc894502de 0x17e41f9413b80da)) (q (w 0xb0c0038b2300e6 0x5bc0f7862682df 0x5be16285f900e6 0x11a429d8c650a41) (w 0x100c487843109f6 0x3040618cf283df 0xfc04a81ef01f6 0x11f401f81490bd6)))))) (q (q (q (q (q (w 0x2d1c31388ed0946 0x251c2fc81ff044a 0xad403688d9063a 0x5bc6ec891d00ee) (w 0xfe2fc85ed058a 0x1dc01f8b17000d 0x1a8c16182c502de 0x247201fc7210d52)) (q (w 0xfca07dc9471a4e 0x169427180070846 0x5042b2416f8d5e 0x3ea079c0f301f6) (w 0x17ac079800712ba 0x5bc3188655102a 0x1c842fc803f1896 0x312c0b78631157e))) (q (q (w 0x1c8401f89470bf2 0x1aba079c9450276 0xfc079865309d2 0x24a42fc89450276) (w 0x2440478006807f 0x19a449e408d811a 0x14942138544811f 0x12242f540918a56)) (q (w 0x19a445140f3894e 0x82473640fb9156 0x170c5ba413b83b6 0x5be12e835e8283) (w 0x1a0edc2cb07b5 0x1cd20f7c3af075a 0x19bc3ed420998aa 0xd640cd83bc851b)))) (q (q (q (w 0xb8428942bb86be 0xeb61d38bf685f3 0xebe39883ef12dd 0x7da009c0950025) (w 0x1a521dec5b90b7e 0xc321edc6711e0a 0x31ea1f4c197032a 0x173406282ed02ca)) (q (w 0x316067832b001e 0x144469c86bb0049 0x33c1958645018a 0xfc435d8286804b) (w 0x174c66c82e9093a 0xc8c0eb85b9151e 0xb441ba8c7a818b 0x3364174800f05da))) (q (q (w 0xa5e3c58296850f 0x23e447b8e83182d 0x1af40de85e48657 0x14ec2db43ef8b8a) (w 0x104631c88ba87e7 0x1e0c0428597091d 0x109626082470f12 0x10c643388310109)) (q (w 0x232228c2cd11d9 0xe4c46f40c18182 0x117e16688ae88bb 0xc2a230cb5f11d9) (w 0x30bc449430b8232 0x2fcc0bc862e88c7 0xe641e442af855e 0x17f4559808c88cf))))) (q (q (q (q (w 0x95c032446d80ca 0x128635f8ec088e3 0x22a446b8e510629 0x79456c86bf0942) (w 0x17ac210803d1ade 0x19423684710bfa 0x40218ac0090036 0x34c28c41018d7e)) (q (w 0x404297852501a7 0x225a18ac31500ca 0x229445580fb155a 0x33c192888481f7) (w 0x95c07d828b15b2 0x2400d86bf062a 0x88c35940fb80ca 0x1c8c27586d50bda))) (q (q (w 0x2400d825f0a72 0x1afc07d80650bfa 0x216c3f3877281f7 0x2b640818ce7104e) (w 0x1b8c487428b8516 0xa2c4558949062b 0x1afc07d89df079a 0x1942fe80090036)) (q (w 0x97e35f825e81f7 0x14bc29280d30395 0x17f455980650202 0x5ea069c06501f6) (w 0x6ac2f584a50332 0x1942fe81010a7a 0x49a07dc0d30672 0x157c12780bd0b4e)))) (q (q (q (w 0x14f430c81c304c2 0x1c12f85fd0672 0x6c03280d301f6 0x2f603282030012) (w 0x34e48f8bbd1251 0x762fd84270039 0x1dcc07dc6bf127d 0x212c4078d8d0622)) (q (w 0x2f3446989411106 0x49e5db89228203 0x203c55341018202 0x36344a088831096) (w 0x5ee07d88d3024e 0x15b448b801b1cf9 0x1afc49f82570a1a 0x14fc6fa88f907ee))) (q (q (w 0x2504080817b066e 0x295c4694101824e 0x245c00d8e7d04ae 0x40643281008037) (w 0x40449f8ca10035 0x2504441884b101e 0xc643b9401b824e 0x5ee2b680fa8203)) (q (w 0x6c0bd8065122d 0x5ec51980fa82f7 0x72e2968a0682f7 0x2832127c4f31391) (w 0x363454f425f9882 0x25040bd88a511a6 0x203c4258883127e 0x4b6096894684c3))))))) (q (q (q (q (q (q (w 0x389a0bdc17b1149 0x29c2145c6ff166e 0x3042236c59301d2 0x4b438044a189ea) (w 0x54a251c9471366 0x2b40464017802e 0x53e0a7808c815b 0x23207ec0fd0119)) (q (w 0x4f404641498292 0x2360a1808c827b 0x60a0a1c14903c5 0x170421441538012) (w 0x71e01181c68307 0x119a0f1c5b907b5 0x1bec76843db8622 0xa7e5ca829e8853))) (q (q (w 0xeba140c3190501 0x26642e885cf03a2 0xebe3be81f68633 0x174a233cd0b0e09) (w 0x13dc64b81e718f6 0x219c41886450686 0x32423381610fe6 0x23a419482cb05d2)) (q (w 0x23ac1098d0b0d7e 0x31ec138804683cf 0x2e6c2df8271992e 0x3240f385d10eaa) (w 0x304c17481db02c2 0x1fcc433883108ce 0x23a419482131a16 0x58647582cb0d7e)))) (q (q (q (w 0x52a0edc403068d 0xba20a5c6b70d76 0x1af20f3c2d10192 0x9e458d446785c2) (w 0x1d542e98de50f8e 0x9e464e44a58652 0xba41768c7b0d72 0x11a253c3291172)) (q (w 0x9e413982e5005a 0xb462a8c7a805b 0x52c3f988671062 0xb61f883f703ce) (w 0x17442df827118b5 0xfdc25380cf005a 0x1fcc4338831094a 0x33ca016c32903ce))) (q (q (w 0x2fd4475404787f6 0x28cc47542718d7e 0x13ac2d643fb8d7e 0x129e39188810a72) (w 0x129c19b853d0da9 0x15a447087230bea 0x15b446f806504ae 0x9c446286bf11d6)) (q (w 0xb44399427187f6 0xfee4b784051ce6 0x19dc253c39b0e01 0x12ae1ce85868953) (w 0x19141b981d918b9 0xc640648510895b 0xfec02f864307f2 0x315425484ab1296))))) (q (q (q (q (w 0x20c41fdc4ad049e 0x37cc47687f310ce 0x23a447383270a2e 0x3a5a260c2710e12) (w 0x7d44f144cd99ae 0x219c2188afd0efa 0x1af41688aa50fe6 0x26a42dc84ab18aa)) (q (w 0x1c2447684f30b72 0x57e0af82968863 0x2a4214bcb970999 0x3140f383f101a2) (w 0x2a3c2e9894b093a 0x20c468585b903da 0x137e10987f310ce 0x10c42dc8e4f0956))) (q (q (w 0x23a438488ed064e 0x28cc016443184e2 0x174c24e80d10a16 0x12761768c5b193a) (w 0xb463d8cd10a19 0xdd46f981e718aa 0x342c24e837706e6 0x1fcc4338831115e)) (q (w 0xc9c346806d0a2e 0x231413888e90982 0x1482016c43111c6 0x15dc0664431882e) (w 0x127477e8ab4893b 0x34d436e44c189e6 0x1302272c39906f2 0x130644b87f310ce)))) (q (q (q (w 0x252c1d189ad0755 0x29c42cd85990982 0x145c72188671062 0x23ac47488970642) (w 0x19140ea8b9a8643 0x132414c875283ab 0xeae3d88b528747 0x266a260ccf1112d)) (q (w 0x52c62a44ef8b82 0xf34553414b83a2 0x1fcc4338831118a 0x15b446f800911da) (w 0x13c4177827089e3 0x23ac51986bf11d6 0x15b432c42718d7e 0x13c6004871d11be))) (q (q (w 0x1fcc43388310ee5 0x20c45ef8f1089ef 0x93c27b87f310ce 0x9c447483271dfa) (w 0x13dc27888ec89ef 0x13de46e88e1005a 0xfea280ccbd11c1 0x239a1fdc4f3064e)) (q (w 0x20c401683fb0e42 0x9c447487f310ce 0xb628088ed11c2 0xfee46e84f711d6) (w 0x20c446f856d008d 0x712023c7f310ce 0x1cf43a387750746 0x9645958efd020e)))))) (q (q (q (q (q (w 0xf3419084e515d2 0x294023800911da 0x1fcc43388310dae 0x23a446e831d05de) (w 0xf3413a404784e2 0x9c4474831d05de 0x23ac1778ad90a02 0x2e7463e4047808e)) (q (w 0xfea0e2ca630a1a 0x25544704047808e 0x23aa023c0470643 0x2384384871709e2) (w 0x76e0ed85228747 0x369c0e48a3d1cb9 0x35fc1038a5511ca 0x100c20f80ff01fa))) (q (q (w 0x23b462785230a4a 0x14b402388e30746 0x1b045788d6a8393 0x7260e488c4840f) (w 0xf3429280d704d9 0x23a429681c905de 0x72647083a304e2 0x9b613886d70d81)) (q (w 0x16e46f98c210059 0x72446e804711c6 0x182a023c26d11d6 0x11c13882130bb2) (w 0x9b62cb851e8393 0x2ac44768c3f09be 0x23a419488e10392 0x11c2ec824511be)))) (q (q (q (w 0x2c7c47041c984e2 0xa341a388dd0806 0x9c42ec824511be 0xa36023860511ce) (w 0x22bc14683a311d9 0x58401641c98392 0x9c446e86c10dae 0x17dc47385ff115e)) (q (w 0xc8402381c911c6 0x2312016c1c911c6 0x104a023c8af00da 0x1a0c4da41618732) (w 0x59421c84c08393 0x231428885151be6 0x236c1fb80d111d2 0x1452146c271005a))) (q (q (w 0x34418b82cb1a66 0xc8414688e08643 0x23a401688db07ee 0x9c4360428d84e2) (w 0x111406780448643 0x1d1c24f84990a2a 0x7640e88b7f0e82 0x1adc2e98a2503ae)) (q (w 0x1d543a1432987ee 0x18424f84970632 0x325c23385d2868f 0x1c1402343a38e8e) (w 0x9e447188e7094a 0x267c2eb85b90c8a 0x3241a386d703b2 0xca42868c6d0a22))))) (q (q (q (q (w 0x23a4146832107ee 0x1fcc01688db04e2 0xd1c1d1883110ce 0x143463685110192) (w 0x236c14683f70652 0x1fcc4338831005a 0x11e5528296805b 0xa364f586830fe1)) (q (w 0x1d1c1a181d90bad 0xc861628d5c852f 0xe8e2fb84e10d55 0x10421fdc6391145) (w 0xc8c460441f8646 0x18e447b441f883e 0x119e31c89068873 0x24aa043c59b010d))) (q (q (w 0x18e4326887f099a 0x18e4326877a892f 0x3fc0ef80fc8983 0x3f20efc42d085e) (w 0x18e449544df9436 0x13962b68aae89c3 0x3ab2278c06d1319 0x137c21385270a5a)) (q (w 0x26342fb842714ba 0x13de59d898c89bf 0x13dc20180d71a2d 0x3c2227bc4df08ce) (w 0xe6c1e783c90212 0x37c2cc8efd0982 0x13cc2908c05093a 0x1abc38e82b5071a)))) (q (q (q (w 0x107c2fb86310d56 0x100c26f84670dae 0x263427584f107f6 0x14fa24ec4391d5a) (w 0x16ba280c723066e 0x1a281c1ab1572 0x17dc31885031aca 0x140e4c6853b09d6)) (q (w 0x18e4282cb8b11c9 0x5241ae451586ee 0xb1c13d82850a2a 0xc3410680070d5e) (w 0x140414785030772 0x18c424e8ead09d6 0x13c4208898d0bee 0x9ee21c84f70dae))) (q (q (w 0xe346228ca506f9 0xc1c1c583b30336 0x1b5c27b84df08ce 0xbf617e85f086bb) (w 0x12761e482b70981 0x2cdc1c985990152 0x127c36c86d7076e 0x374c1c644f792f6)) (q (w 0x13c420f841109ee 0x5f426f84670dae 0x29741ae82fd0286 0x1a17ec98d0bee) (w 0x17dc13d82fd03d2 0x2cea0f4c98d0872 0x10e40f4898d0842 0x7a64c684390076))))))))) (q (q (q (q (q (q (q (q (w 0x17c213dc0ff0a55 0xdf217ec5f9040a 0x35b41e3848119ea 0x2fcc0f28007043a) (w 0x3fc07e81130be6 0x346c1fd804301ae 0x1b5c756841f14be 0x263417e841103d2)) (q (w 0x33ac260435d8a56 0x25ec4e686d9093e 0x17e436b841f0152 0xe342f683c7931a) (w 0xa4410683b1074e 0x16721d8c38b0dae 0x33cc4e687030f6e 0xa3c08880ef0ec6))) (q (q (w 0x1b5c678835507f6 0x3fc0be851705de 0x120606080c31d5a 0x8141058411015a) (w 0xe2c21681e90bda 0xecc1c6819b01fe 0x1b5c21783b1000e 0x10044bd419b86ba)) (q (w 0x104420f83c7056e 0xea41c6819b0bf2 0xe2c1d880070766 0xd74217898d0dae) (w 0x1b6424f849c8337 0x27340be897b0152 0x8142088307061e 0xec60cd80ff061a)))) (q (q (q (w 0x7a41d881490901 0x81420883b9015a 0x10b40cd80ff061a 0x56c26040ad86ba) (w 0x44c24c8ed30763 0x44422189cd0e06 0xfec14784110086 0x3e418785f50bf2)) (q (w 0xc1414880d703be 0x2b444d8007061a 0x100c0f4898d0dae 0x2b60cd835d085e) (w 0x2f6424c89d70761 0x10c08884430226 0x17e41fd828f0822 0x77c07c830f0bea))) (q (q (w 0xc34182829101ae 0x263436b889b000e 0xd74217840303d2 0xeda088c0ad0336) (w 0x1b5c1bb83930286 0x44407f83b9015a 0x2b61ae842d0336 0x66c05687110719)) (q (w 0x1c7475640ad8dae 0x157a088c98d0e12 0x2942604113899e 0x12ac24f824f0287) (w 0x13041bd86de8337 0x93c255864b0336 0x202c02187488337 0x1bac1518681043a))))) (q (q (q (q (w 0xe6c1e780a90e02 0x12ac0cd807b056e 0x192c2788411083e 0x1b5c088838d03d2) (w 0x1112021c0ad08ce 0x31fc10a844307aa 0x1d644b587a903ee 0xde01b874712de)) (q (w 0xb5401b89550871 0x119c1e7885d05ae 0x12ac689818d074a 0x192c4c6868d0982) (w 0x3ab418e85d91402 0xed44fc8d2b139a 0x111201bc6d70086 0x112c2ac843907ae))) (q (q (w 0x42c07084670b3a 0x4dc06b86d9034e 0x21741e483cf12d6 0x1aec16982d705aa) (w 0x1fc65582a30532 0x3ab418e80370102 0x27e469589cd0e02 0x1d9c36b8043076a)) (q (w 0x31fc3b887470f66 0x1a34500896f0f52 0xc7469a864b131a 0x10c69586d7076a) (w 0x1e403d84c0806f 0x34ac32589cd006e 0xc7469580a90086 0xde36b8043076a)))) (q (q (q (w 0x1b5c01b81110719 0xdc38c828e806f 0xd9a03fc98d0dae 0x1fc1c685f51a56) (w 0xa3c4c68043076a 0xdf201bc6d7006e 0x10e21c86d709ca 0x357203fc03709c1)) (q (w 0x280424b40ad89d6 0xdc56b807f1a12 0x11946298a548217 0x10a088c63f1542) (w 0xdc03240438012 0x66c650837c8337 0x16b20efc6d70337 0xf3a0f4c4e9095e))) (q (q (w 0xe740d1870304de 0x25bc2668aa50f1a 0x192c4c6868d10fe 0xcbc0e48d091402) (w 0x1b5c0ef828f15ae 0xdf210ac07f006e 0x58c50b421d89ea 0xe7410a8047034a)) (q (w 0x1bfc33c87030c9a 0x28044c6868d0392 0x210456b807f1a12 0x1302137c6d9006e) (w 0x152400a8703073a 0x1dea15bc64b0ae6 0xe9465580a91a6a 0x192c69581c90e2a)))))) (q (q (q (q (q (w 0xc7435d807f15ae 0x77c1478037076a 0x2410e42d58dae 0xcbc023421d871a) (w 0xdec3a286df008a 0x2aec26687570882 0xa8c0e484ab0c9a 0x34244fb85e5071a)) (q (w 0x13fc1be8009097a 0x119c20684fb09fa 0x2b5c500898d0d1a 0x1b5c0ef828f00fe) (w 0xe746754047806e 0xcbc13788410eba 0x145c7568cf107f6 0x1b6455282d51a12))) (q (q (w 0x2b5c02381c9056e 0x77c147807f006e 0x33c4756426f8dae 0x1e4088821507f6) (w 0x1b7c13c837b0982 0x72416a8aa504de 0x1fc0238a010c96 0x1782023c03715ae)) (q (w 0x872088c5e50546 0x10a023c6d7008e 0xfac1ee40438876 0x2dc3bb873108ea) (w 0x12ac5518b0f1296 0x12f41f7811114aa 0x103460c86bd1792 0x2b5c500864b08ce)))) (q (q (q (w 0xe34023803700fe 0x50a10ec0430dae 0xdc56b81c90c96 0x1b5c021838d154a) (w 0x2a410a414380fe 0x193403f8465065e 0x77c1478143073a 0x2a602186d7071a)) (q (w 0xf2c1fb86d90a19 0x2a41fd8cf11046 0xe7468984651d5a 0x77c147807f0286) (w 0x10c36b838d008e 0x1740af4043843a 0x104c1ce84c10ea6 0x1a341bb8a331082))) (q (q (w 0x2a94500864b131a 0x2b5c03f828d1a12 0x11e1938213006e 0xe7468983ed079d) (w 0x107c052828d0216 0x2b5c31886d7008e 0x3ab4275807f006e 0x11e0218439131a)) (q (w 0xdf41368c9b0215 0x1b5c0238245051a 0x1b0c03f803715ae 0xdec649837c808f) (w 0x1b5c023838d0012 0x13ac38e86aa80bb 0x1b5c023838d0c62 0x263402184390c0a))))) (q (q (q (q (w 0xad435840439d5a 0x1ec03e84c08153 0x1a22085c64b00f2 0x302c31c806b0986) (w 0x30341eb81c70372 0x9e43a387670f92 0x26fc286850f0d7a 0x42c2b684f519ea)) (q (w 0x10c208841f1a12 0xe34004837d00ba 0x263434686d7008e 0xdc56b8a010c96) (w 0x66c147403780fe 0x10ca01bc6d7006e 0x14e435a86d50462 0x9c2021c60109d6))) (q (q (w 0x33c44e40479696 0x1ae59688d080bb 0x1fe5df810504e1 0x30ea085c5ff13bd) (w 0x50e136875319b6 0x174a0afc5ff1441 0x27d4491419b87e2 0x6e668a810504e2)) (q (w 0x80c50e8423000d 0x15a40dc80bd0bfa 0x345403f8d1503c2 0x26cc498407f8a5e) (w 0x49e09389408373 0x24e20e3c9811265 0x19a448a41c992b2 0x3f429341df922e)))) (q (q (q (w 0x19a435f81c883c3 0x41467a81de8393 0x212c582837711ce 0x7240bd8883101e) (w 0x49c07dc1c901f6 0x1c440ce8446824f 0x6762f5842f0a4a 0x49e5c28959024d)) (q (w 0x3ec0938bb705fd 0x1b5c5db841c8393 0x3ee09380fb0392 0x37e06f80db1299) (w 0x11a41ef81e907fd 0x180429c804d089a 0x16d2026c4eb0e46 0x13ac6388127823e))) (q (q (w 0x14e430087230daa 0x49c22641e9809a 0x1342758a1907be 0x14e430087230daa) (w 0x1e8c226412783d2 0x1b540938b21023e 0x13429c86010e46 0x12c4355404d83d2)) (q (w 0x1c8c27581e9009a 0xe9c003404d8c02 0x17b208fc3590752 0x49e1ac82bb0562) (w 0x7a602686bf0839 0x5de17f868d02ed 0x8560f4853d0019 0x7a4461894914ed))))))) (q (q (q (q (q (q (w 0x276446c421d9266 0x1afc4a3800d066e 0x75c2fa86d503d2 0x25043918215043a) (w 0x3649488c302ee 0x14320bbcabd1165 0x7a635d82cf18f6 0x315a072c0e50f79)) (q (w 0x8bc48742158b7e 0x14bc4c4421d91b2 0x54c2b489290a72 0x2400680650bfa) (w 0x1f7c2de82088463 0x82616686bd103e 0x1e1409c81bf1395 0x1e402982090ed6))) (q (q (w 0xb3435e8caf00f6 0x3242e482ea8413 0x15b465786bd0412 0x218a104c2cd06de) (w 0x21bc1738cf1062e 0x216c10484f30a0e 0x21dc1b782cd1986 0x95c19d88628413)) (q (w 0xb3417581d710be 0x916032809f06de 0x6e0fe89f50035 0x216c00d8b4b10bd) (w 0x221c0328245019e 0x15b443b88730412 0x18a401b401b937e 0xe4c3188ed50482)))) (q (q (q (w 0xaac4df420992ae 0x9be0408138848b 0x36fa13cc9f51281 0x8c42f581130846) (w 0x3405e82030bfa 0x2403282790012 0x2edc12241138412 0x1b52118c1130dae)) (q (w 0x24720b6c60302da 0xdbc118824599ea 0x116a089c1130412 0xb3419385411636) (w 0x20fc401874b06de 0x2f7c24f89250ae6 0x6c1b78caf0dbe 0x8c600489110226))) (q (q (w 0x9e642788131299 0x59a118cab10461 0x30d20b3c2310226 0xb341a589cb053a) (w 0x33d448b42b186de 0xe4461a8ed4856f 0x153c66942d58102 0xac405882d50272)) (q (w 0x1db43c482b71612 0xdb413b873d0e9e 0xc9c4d589a105ce 0x32bc36f849f02ce) (w 0xdbc16680090462 0x9bc0df41678036 0x4e40c38ed513e6 0xb3428380c90d7a))))) (q (q (q (q (w 0x2941b786df195e 0x1db43c4834f0ada 0x2f7c62a873d0e9e 0x127c011801b059a) (w 0xdbc36f8163195e 0xdc308836f05d6 0x1b7c28382cd195e 0x6e166836f05d6)) (q (w 0x1af201bc0fd0181 0x1b7c65785c91616 0x6e166801b06de 0x6a052c5311d71) (w 0x44c1048945064e 0x17f40a9401b82ce 0x1c8c0b6415380ca 0xc520b3c929001a))) (q (q (w 0x7f40b388ab0a5e 0x24a435f83871282 0x9120b3c00d1292 0x251c1bb853902a6) (w 0x59c00689290d7e 0xdec325874e801b 0x1d3a0a9c6df0db6 0x54e0a985730ae2)) (q (w 0x221a0b3cc3d10d5 0xc8c420416d8d7e 0x1afc445418786ee 0x8262b486f8837f) (w 0x61e35f81871115 0x308a118c3771081 0x35c25942458cde 0x61c5d6888684df)))) (q (q (q (w 0xac665e888e830f 0x277c20185ff17cd 0x19bc43d82050be6 0x61c42f809d0146) (w 0x222c43b82b11846 0x81a15bc3270462 0x59c103c60509d6 0x262c4478a5110fe)) (q (w 0x8c444588770d86 0x81454b81e5064e 0x14c02b818710be 0x1e403d805500fa) (w 0x59c15b888282cf 0xc34199826e82cf 0x217c04e809f060a 0xf3c1c58167030e))) (q (q (w 0x27619380a1013e 0x139a0b3c08d00ed 0xe64158426f864e 0x9be04e886304de) (w 0x21dc1378c331115 0x28e05080a31106 0xe2c1cc8cf7111d 0xc9c050809f079e)) (q (w 0x21dc051809d10c6 0x210204fc16d013b 0x27c44583770622 0x61c42f825710c6) (w 0x220a050c09d110e 0x10f444540a3887a 0x180c35f816d9106 0x2edc297888f0daa)))))) (q (q (q (q (q (w 0x2a5c0c3885f10ee 0x1f402980570142 0x221c03c807b00aa 0x5b4447426f813a) (w 0x2a5c5db871f0e46 0x1f402980570142 0x221c03c807b00aa 0x5b643b826f013a)) (q (w 0x6fc0b6830f0461 0x2a5a0b6c09d110e 0x14c02b80a1048a 0x1e403d805500fa) (w 0x321444741bf9106 0x21bc04e8887176e 0x1c8c051423182da 0x8c443183350daa))) (q (q (w 0x28454b818710be 0x15403e805300ae 0x27c445807900f6 0x2744438bb7111e) (w 0x217c30181be813f 0x27c04e8887030e 0x2744438bb7111e 0x14e453d886a813f)) (q (w 0x2edc4478591013e 0x5b4437809d110e 0x14c02b80a1152e 0x1e403d805500fa) (w 0x284032405390ee 0x14c439809d110e 0x84019897080a7 0x1b1c0ce402180a6)))) (q (q (q (w 0x2edc44f40558e12 0x3844e085ea80af 0x1545db890300ae 0x15448184fb0bfa) (w 0x95c4668bb70bfa 0x2edc0048911176e 0x2415589ec80ab 0x5ec3898bb7124e)) (q (w 0x15602a81070e32 0x3dc36a83550e4d 0x15e6dc86bf0a6e 0x246c46b8c851219) (w 0xc4456f407992b2 0x41413889f511ae 0x98402b86bf00f2 0x345202bc6bf001a))) (q (q (w 0x44c5198271020a 0x15c0fe86bf124e 0xce42f681e503fe 0x95c02a82030bfa) (w 0x13b459886aa80af 0x1ce06080d500e6 0x4f442488151aa1 0x249c29286c700e6)) (q (w 0x1afc6ab83551802 0x1c2fe85ed03fe 0x30c17340738406 0x2b6449383770182) (w 0x355c08181051cd2 0x1ee155812880f3 0x4ec17282c918cd 0x2b64493837703fe))))) (q (q (q (q (w 0x80c03d810500f2 0x17f4600804f0206 0x95c02a86bf04c2 0x362c3648db480f3) (w 0xd546ab819503fe 0x13c03980790a5e 0x10b42178c01000e 0x1ce02b82030bfa)) (q (w 0xf340898d0711ad 0x224465407984e2 0x350444488c9112a 0x17b40f28079020a) (w 0x342fe805700e6 0x17ac35f805504ae 0x10448640558bfa 0x15e24481dc8083))) (q (q (w 0xaea039c6bf1231 0x1e60498095023e 0x52409f847d00ed 0xeea03dc25d04aa) (w 0x342203ecdfd055e 0x145c01a40898b72 0x25545e18834806b 0x22442180330072)) (q (w 0xce41f80351072 0xe9201acdd10a55 0x9ac30d401f803e 0x1e2435e8aeb06a2) (w 0x2d5404280b9016a 0x2d9c65583a50992 0xb4c4ad8859073e 0x97a01cc0530066)))) (q (q (q (w 0x39c447440898bfe 0x1ac46e082c6813b 0x2860fe804c813f 0x25ba051c0530e8d) (w 0x14c3a540b580a6 0x18e02980628173 0x212061c0530e79 0x1d32042c03300a6)) (q (w 0x1cfa070c03300a6 0x1d4a07bc03300a6 0x1d5a081c0530066 0x252a094c03300a6) (w 0x25aa09dc03300a6 0xcc39a413d8066 0x5ee019873082db 0x2fb20c3c0330e75))) (q (q (w 0x2d520cec0530066 0x2dea0dfc03300a6 0xa7a0eec0530066 0x26620ffc0530066) (w 0xcc5bf42038066 0x9160198bb88463 0x48a12fc05315f9 0x28c2091c03300a6)) (q (w 0xcc5be42618066 0xcc0298b4c84d7 0xa7e0298d9c84df 0xabe019805319b5) (w 0x1dca158c033192d 0x4c215bc0530066 0x288a098c03300a6 0x18b215dc0530066)))))))) (q (q (q (q (q (q (w 0x3c42164c0530066 0x1d7216ac03300a6 0x1ba16bc0530066 0xe82037c0530066) (w 0xcc0b442e580a6 0xcc005416980a6 0xcc02989fa8017 0x14c0198a5685d7)) (q (w 0xc3e02987c685ff 0x253a18ac0530ab9 0xcc18f431780a6 0x14c0198124863f) (w 0x14c0198280824b 0xcde019859e8503 0xace01980530565 0x566029803302b1))) (q (q (w 0xce6019805318f5 0x98e019805304c5 0xcee0298033089d 0xd3e029803310c1) (w 0xa1e0298033050d 0x31601980530189 0xd5601980531535 0x921a1c0530685)) (q (w 0xda2012c03300a6 0x14c212435d80a6 0xcc08043678066 0xcc18c410180a6) (w 0x14c252431980a6 0x14c01981c486d3 0xcc0298142838b 0xcc0298cec8287)))) (q (q (q (w 0xa5e029829686db 0x37e019805301bd 0xd1e0198053068d 0x586019805302c1) (w 0xca601980530651 0x7a6029803303d1 0xce029803301c9 0x54a072c05304f1)) (q (w 0x4f4051405380a6 0x9e60b6812882a7 0x24ca047c08f126d 0x3ec047436f95de) (w 0x19bc60e8696811f 0x19bc03486fe81f7 0x28746a1800686f7 0xe1e0818c2686fb))) (q (q (w 0x1be2060c3010181 0x26bc0fa43018cb6 0x1ffc17f438d8252 0x1afc519891a873f) (w 0xec65db89108743 0x227217fc2ff1195 0x10f448b81fd190e 0xaac5db800d1236)) (q (w 0x2cc402143b38742 0x176428b83b311e2 0x10f448b872303fa 0xaac5db800d1236) (w 0xcd417f40438742 0x10c480807f0daa 0x10f448b86030e46 0x2edc006891b0ffe))))) (q (q (q (q (w 0x232a021c3a10556 0x3448d8257073e 0x244c1d082ab176e 0x10e36180730086) (w 0x40203fc6750275 0x22d43ff88cb06ae 0x1b0c03941018086 0x10c52d88b483fb)) (q (w 0xbfe0fe89151236 0x7f448d8959122d 0xe862fa86ac873f 0xc340cc89c3000d) (w 0x96c0dd83a10422 0x2bdc1ac835b04aa 0x10d404f41998e46 0xea41d3800709c6))) (q (q (w 0x246c4ab86310332 0x1c8c02182ff03fa 0x340808911073e 0xeb20ccc1fd1236) (w 0xa14691838902d6 0x13422b88f082d7 0x4040b583a11226 0x1c8c4ab86310332)) (q (w 0x22d44888959122e 0x246c00682ff0086 0x2b1404f416b83fa 0xea41d3800709c6) (w 0x1c8c4ab863102d6 0x6640808959122e 0x3402181fd1236 0xc8c15b41019222)))) (q (q (q (w 0x1ffc039891b08ba 0x3402188b50d86 0x1ce1d880438202 0x40611d82830479) (w 0x28920b5c31d11a5 0xc5a0ccc5890d1e 0x61c1d741418282 0x3240688152830f)) (q (w 0x6ee3af813a82a7 0x1eb20fec95500c9 0x1dd2031c4db00c6 0x266c021421181c2) (w 0x24c403285b90477 0x15405e423d99fe 0x235c165823c8507 0x84610881a6847b))) (q (q (w 0xb2c67f8ca7128d 0x17d42f681e50626 0x4ec60980b4856f 0x165c2ca837306ea) (w 0xafc4fc8b0707b6 0x10c09682b7127e 0xb2c1898047020a 0x33fc4a388d7102e)) (q (w 0x3aec11d42b7847a 0x230402a82cb017a 0x33fc46b823d056e 0x2304082804680ab) (w 0x22a2023c05508e2 0x10c27a836b18da 0x2f3405eccff008e 0x251c498809b121a)))))) (q (q (q (q (w 0x33fc023804311fa 0x8ee02a825700aa 0x16fc0a983230b51 0x304c2e981cf03aa) (w 0x23041b58817127e 0x100c1f041cf91fa 0x10453d8c051262 0x23f467f8947121a)) (q (w 0x3a940e78bcd008e 0x11e02a80bd0476 0x15613680150275 0x9f405ec14906b5) (w 0x350c2108057141a 0xe2c5d185fb0bd6 0x235c47581b90392 0x27e459b87db0e06))) (q (q (w 0x33fc0218947008e 0x33fc4a38041121a 0x389414180648083 0x106020810519fe) (w 0x304c1f881530189 0x31544d8805794e6 0x10c27a88171262 0x24fc460804103fa)) (q (w 0x30040238cff1d4a 0x24c20dcc041008e 0xb2c18884a3003a 0x10467f88d7025a) (w 0x313c045401d808e 0x2db455b82cd11d6 0x6e400e82571262 0x33fc0fe804309ea)))) (q (q (q (w 0x249c02380410a66 0xcd461088d6803b 0x13d449885b9009a 0x1b5467f80650086) (w 0x11c39185390c02 0x3502020c927003a 0x2840268c0104ae 0x11c00e8041124e)) (q (w 0x118c458401d99fe 0x10e08982708083 0x11e0588157026d 0x1ca01ac42f0069) (w 0x10e02181051942 0x1360d580f50255 0x1963148d4b0d61 0x5e2045c0af05e9))) (q (w 0x30fc08140a18386 0xad44e8410584da 0x6b440886b10df2 0x1c8429d85b70342) (w 0x227 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,13825851550),(4,2089179),(5,14352008278397356883972),(6,17047691390),(7,3758383124),(8,1053952271551668296),(9,139651869827254),(10,8523595823),(11,981874339568910491),(12,7248633929),(13,1024059),(14,16913473660),(15,529894558579941685179160387615),(16,23576857594774246886965257),(18,4464621032525229400068),(20,1297054836503805975),(21,138553499009116),(22,1523770),(23,252231819058225183),(24,72846377854951337586122914),(25,4169378529210425163780),(26,1040449725315670199),(27,7932973750639003910292),(28,38386567878488322371502104),(29,132506654990537),(30,1144046262452551806),(31,76775940216086230847529086),(32,900812294652051496),(33,2039933),(34,145138219417609),(35,1270046982769172501),(36,145140367032329),(38,68010047175525681025196168),(39,13423018121),(40,1513257308988751944),(41,1824026574669053956),(42,1765480879226576974),(43,4169428069355880726532),(44,111608014422123),(46,119856968712213),(49,24483625881584896529629188),(50,77380144848958513820844200),(51,69826572542011),(52,62129655504975),(53,1053942374470172722),(54,132506654793897),(55,59380540342290),(56,136352864600133),(57,16711893082),(58,9445818460808339390639),(59,13691617436),(60,1144017671995867295),(61,8670884048183659585691),(62,5152313940969350606445128260706462),(63,14462819373070820950046),(66,222656339492894),(67,69824827506719),(68,127007083274398),(69,2287648496959042527251),(70,873801142919995547),(71,1080992561953177711),(72,9150625515233592148118),(76,47834259382294),(77,572013783632502857),(78,1116994974384062515),(79,77380144848943669273002152),(80,8560329699376523444423),(81,1747438439814627332),(82,9150598489783376216147),(83,68723235282964),(84,1153054011597389873),(85,1144034160576274525),(86,77380144848953015792959657),(90,1769956437951479812),(92,1783467236833591300),(93,8633932013241286017178),(94,7158192487895150117023),(95,855784545655177303),(96,58639728370867339409965204),(97,1805985234970443780),(98,56627600457732),(101,1946361878),(102,50583038042137),(105,1144042963649429615),(106,10470228117),(111,215425143324316055107249823748),(112,220457316237342),(114,614054530138126393590352691218),(117,10256632915856673923090),(118,10256777031044749778962),(119,10256777044239291965458),(120,74960559008592153927794850),(121,1067480670539563211),(123,224855362748446),(125,572019282331623471),(126,968380584794800279),(128,8560118007651766681736),(129,213860246470686),(130,1751970080948445230),(133,127007083389097),(134,574472188275695565923736166553),(136,56631426072623),(137,626470505961059939956752064568),(138,5570494493),(141,7315578957),(143,927844889882189994),(145,37935634415634),(146,3394570237721109217301),(147,76775349875214034392236202),(148,217708537167902),(152,225328059175747842285173432324),(157,215509513912350),(158,1751936541212688388),(160,2089313520560286540824248676925444),(161,1751970081216880686),(162,118211325837470),(164,873801142920011931),(165,458787),(167,986394983572717723),(168,688320959004869893176219074578),(169,2804202360970795982852),(172,369315512288706578),(174,34088618950685),(175,69822882502625414641688712),(176,572025880273412100),(179,7527145383217088184475),(180,4630814741),(181,1080963974248136761),(182,1787965338231652356),(183,1058449279075770522),(184,62129655570479),(185,9445746394416664527000),(187,64683729964345468310192160),(189,1769950939722170372),(193,486447590541058127),(195,252559716987521837669936152580),(200,126457461932231),(201,10805797016),(204,508967787365474374),(205,6577217572),(206,314470321617782308483425861636),(207,9445818462457674080461),(211,1297054836638056472),(215,88521290514584),(216,846779545894019226),(217,140204712927422),(221,164382223220766),(223,18444782921879008325203193786251018258),(224,69826371051551),(226,3394592767813068537860),(227,9371999958209550753903),(229,1013428127551529110),(230,9150666051477522923705),(233,60480052453443),(237,72544035652047386371416122),(238,314470321470208355893749448708),(239,8855491117548680634458),(240,7969961822627082723490),(241,62129655570511),(243,3758391315),(244,3394430617334688399364),(246,69825900961833),(247,140201558532283),(250,10846928735012546469922),(251,10847144907794660253730),(252,10847144912193109418018),(253,131957100642413),(255,33551196781038019763724344),(257,216060678782980),(259,9150670557277851295913),(260,1153060608666992733),(263,819750800968704162),(264,2877899259225504448536),(266,5503410211),(267,2951807851953010319397),(269,752701396022321931371778646041),(270,1144031965311123554),(271,508937547909816352),(272,481941790480883767),(278,486442639986982957),(279,6577381431),(280,213860581916676),(282,14631485523),(287,1144046262452748399),(290,216059605172228),(293,14647174186978827886626),(294,4169459615996836462671),(295,8523538511),(297,1144031961552551956),(300,102266796236910),(303,255041944849009797557095907332),(304,1765480877078749217),(305,2069038538596870627716846978318360),(307,8634121188616904990919),(308,123157516632102),(309,1787979085415464964),(310,8523571231),(311,1906771832616264286537480967405586),(312,16711630906),(314,8560329615803773542450),(316,23576488659887275137712132),(317,118210789040287),(319,53882311180309),(320,2292105422599146807772811129749528),(323,310779163030224900),(325,1080990366889402462),(326,69825901379663),(327,1135043461243666541),(330,6577381435),(331,14315182349742510407684),(335,31132902365903947156406276),(336,128654135607355),(339,6577414199),(341,138553499271261),(342,12027664488512367419461),(343,1751970081485447198),(344,213861655527428),(345,970194041381436912129270509420465324856410116),(349,38387527320874626991898654),(352,1040449724912951465),(355,97318457409704),(356,3394543220520586067972),(362,38388006810105460289798148),(363,3505286745255513014302),(370,37480131907816965250711556),(373,34155032438489284604035076),(376,499959489203200050),(380,414376250258645029),(381,571989591960371222),(382,1085494517078352041),(384,9445872508950931939516),(385,123157517164654),(389,65591236305604590248927385),(391,307042983687591149205452980228),(394,23576045938027306682605586),(396,14499627254886598590468),(397,69826572541993),(399,34156213174246084033363996),(400,77380144848943669944098985),(404,45634631729156),(405,8855491107657035538504),(411,65300617398360822901911437020588376068),(412,2545848859249099292676),(413,449193827980232606682378444897349695553554),(414,3800470677032324751383),(417,1747458785141817348),(418,69826572509239),(419,230280121822639207673879478276),(423,38085258972482823352860702),(426,59380540866588),(427,981884782848458815),(430,1769956439092584452),(432,9445818463007429894349),(435,2576101250941131395784070798860322),(436,2515318406195041355172122556858372),(438,4685878365971850575902),(439,1144040757645918246),(440,8043744286523381202967),(445,572019282331623503),(446,1044962121572868254),(449,9150620988537844490281),(450,62129789821008),(451,2988723862498156331038),(454,23576045938032805247467550),(465,9445818463007362638025),(466,571987942693027871),(469,6577340493),(470,1058448729051619482),(476,1040435979809480854),(478,1324112719359836199),(480,2324564503652676583444),(482,34088820342816),(486,139650460467263),(489,12175729348854992699467),(498,14362329171),(500,100616455331999),(505,77379554481075717200412825),(506,7449731145),(510,15637995717),(514,3758506013),(522,12027664488512367419458),(523,12027736546106405347394),(524,12027736550504854519879),(525,12027736550504854511682),(532,1080990366620967006),(536,807167736432570919158876225558),(538,132506923262125),(539,69826572542026),(548,7181361207),(552,139650460008499),(553,6912958514),(554,53880633581589),(556,1080992568865448047),(558,981886981871714367),(559,102265856090152),(560,139650460352638),(562,69826169856062),(566,50033617985567),(577,932356736383549611),(580,119860459299015),(583,1486240109874995269),(584,423388398255448090),(592,6107537481),(595,8523726895),(596,8523751471),(597,8523538463),(598,7583760429),(613,7181320251),(616,1053952276451098682),(620,62127574949958),(621,1513254010252525640),(622,1513271052884099148),(631,58830785044530),(636,9445872506202152861883),(642,8633913962554328580137),(644,123709488226505),(672,8120655908),(673,59927142178848),(701,9482765993798876291230),(706,139103322218668),(708,5369307206),(709,61028734484559),(724,40135932846100),(804,1080992567791419460),(811,139104127639708),(816,129205368479919),(830,1765429197884588056),(881,5839028249),(914,139103993028781),(918,4161200150),(919,1040435979809530006),(923,69825095983126),(936,3186967),(940,3186983),(941,76775423585595594822565947),(943,3219755),(945,3252503),(947,3186971),(948,3219739),(955,3219787),(957,579387977797812130688010534940),(959,3350823),(960,3219821),(963,3285291),(970,3187015),(972,3252551),(974,3187019),(984,6577430605),(986,144294678647088453969743795054987790475282),(990,7248511044),(993,45084540559397),(996,3187055),(1005,69826371084375),(1006,15034138707),(1008,47832917008409),(1014,572019282264416343),(1022,968378385771577503),(1026,1139541013624758459),(1032,139104396091548),(1040,7248601156),(1041,1053942376483864633),(1045,1297054836638056469),(1053,508939747201572905),(1054,4026941481),(1058,131949918642217),(1078,32439351566358),(1082,981897980142665818),(1084,129758144192675),(1092,8523276326),(1096,4026982436),(1101,8523364145387386757278),(1188,139651399532613),(1193,15034024005),(1194,127008694264009),(1195,1024108),(1196,1024113),(1201,129205368479907),(1206,1085496715363246236),(1218,17114292383),(1219,15033630741),(1221,17114833137),(1223,60480320782378),(1226,62129789820970),(1229,6577414194),(1230,7248601124),(1231,6577266724),(1234,745477),(1236,463924643528065103),(1237,3758505989),(1239,3252519),(1240,6912770084),(1243,69826572509246),(1244,34088820293674),(1246,1040432681274646678),(1250,712709),(1251,572004986935042073),(1252,69824827506767),(1254,8523472958),(1257,3758301189),(1258,123709488177302),(1259,8523489359),(1262,132506655056073),(1263,127558852468905),(1264,69826572509222),(1265,6912786470),(1266,7382818886),(1267,69826572509254),(1268,1884165),(1269,69825901346895),(1271,8389533756),(1272,4563820564),(1275,495452590436966473),(1276,8523595831),(1279,8523726903),(1285,6174613540),(1287,8523409190180558913694),(1294,127558852731087),(1298,7248560201),(1299,34088618967085),(1300,6174687257),(1302,66524614713392),(1305,1024092),(1306,9150409311109021220904),(1308,4161200166),(1309,6174728217),(1311,34088618926117),(1313,7584178244),(1314,53881573171255),(1316,876621),(1317,1080973869248774242),(1320,69826169856038),(1322,69826169856070),(1326,1044962120432017571),(1327,127006882062499),(1328,6577381426),(1329,6174728212),(1330,69826572542046),(1331,6174728260),(1332,6174687305),(1333,62129789829161),(1335,7584178249),(1336,6308945942),(1337,7584145453),(1338,6912925751),(1339,6912770089),(1340,15033909299),(1342,4161232922),(1343,60480052191267),(1344,6174687261),(1345,100065961246871),(1347,30789681315865),(1349,127008090284227),(1350,6577225769),(1351,7248601129),(1356,3959676954),(1362,8523669551),(1365,60480052453449),(1366,8523726907),(1368,17114734817),(1369,127558852354211),(1371,6912884786),(1377,572019281995948105),(1379,62129655382057),(1381,32989308715044),(1386,6577340475),(1387,15705358435),(1388,12483739699),(1389,119860189937733),(1391,32439351566374),(1392,7248601161),(1394,13758865594),(1396,69824827285535),(1398,1040435979876753577),(1399,7382818854),(1401,855787295844081821),(1403,1058450378654703779),(1407,7248633924),(1414,51683154124870),(1416,391843957598208031),(1417,499930348655099951),(1418,1067481766225600674),(1420,1139539911093215405),(1421,59930027982904),(1422,1143997876692025394),(1426,127008023109798),(1429,102266796236894),(1435,8523595835),(1437,132506654941382),(1438,876589),(1442,884741),(1445,483369),(1447,126458199302230),(1448,1035945567811420210),(1453,119861129478212),(1454,104465954168855),(1455,139649252048955),(1456,7181320242),(1457,9150512907099087233144),(1458,58830784970802),(1459,571989592027619350),(1460,62129789599785),(1462,118761685704863),(1463,968378385838825625),(1467,118761685704857),(1473,1080990369439539311),(1475,6107578445),(1476,12175328524639866028107),(1478,495454789460140074),(1479,2693476862731758125081),(1481,5838921759),(1482,3959881757),(1484,128657222557782),(1485,7248355364),(1486,753683),(1488,851265545885409330),(1491,499930348118155300),(1493,136355146301539),(1495,5503524884),(1498,14497275927),(1504,127008023060646),(1506,30788271939592),(1507,62129789829167),(1508,69825901289551),(1511,9150639029325103300719),(1512,51682885148691),(1515,14499546182396724600850),(1520,1144006672785481777),(1521,15839617067),(1527,117660227125299),(1529,127006882062511),(1533,1053954476615459010),(1535,2287662005008608698387),(1538,6308945990),(1542,698225990808482368784529850389),(1545,7583932457),(1547,69826572542014),(1552,6577340471),(1554,69825364353097),(1556,123157517164638),(1558,117661368910023),(1559,5503524889),(1560,4026941465),(1562,1342130966160039973),(1563,737844302235972945069583220773),(1564,51683221266458),(1567,69825901322319),(1570,69825095983166),(1571,47833655304214),(1573,132506654728361),(1574,12684951717),(1578,671779),(1582,59377654890532),(1585,104466155413658),(1590,5503483929),(1591,123157517164566),(1595,55617339931267281554931848),(1601,139104396075210),(1604,968387181864665239),(1606,7248355348),(1610,572004986935435337),(1614,7248560169),(1617,54431328804884),(1620,129758144192687),(1621,571987942693027887),(1622,3758506029),(1624,69826572378191),(1625,4169450580208131653679),(1626,5838970909),(1627,47832917016605),(1628,5839134797),(1629,1053968768856744030),(1630,17114833121),(1631,572019280922140734),(1632,6174760980),(1633,66524480421913),(1634,1153060608667254845),(1635,571987942693027862),(1639,30789345812518),(1644,3758465044),(1649,4026982425),(1652,495455339820146730),(1656,123709488029849),(1660,1153045214430625825),(1662,117659958665270),(1665,32989107314727),(1671,17114292407),(1672,131954214576300),(1673,8523096095),(1675,5839044630),(1677,1013428126947401881),(1681,855786745417285800),(1688,1049443179064270998),(1690,59927544922157),(1692,66525017374745),(1711,58829375496247),(1715,14497275975),(1717,9335137998565172584656),(1724,69822679687203),(1734,1144046254264148023),(1736,4026736659),(1737,968378385771602073),(1740,56628607336493),(1743,65893836438640557743071303),(1745,139101912670395),(1748,69826572410959),(1749,1053959968133062742),(1750,8855473100951147896918),(1751,1053925883809447993),(1755,103914654646424),(1756,8523364145386782736542),(1758,9445818460806795608232),(1760,9445818463005819003055),(1761,127008023011494),(1762,8523364145387923792055),(1777,7181205545),(1778,7181205540),(1779,1080992564704575596),(1782,64685132263725575039074459),(1785,117660227100730),(1786,131955757547603),(1787,60480321019942),(1794,1144046262451945540),(1800,16644489273),(1808,10201006085),(1809,9150422796065487421466),(1812,9372063014105919062136),(1817,1053944575909773375),(1820,128656149364835),(1823,104465954168871),(1828,129758144192685),(1831,572013784102264911),(1843,123157785600063),(1847,1062978718367342748),(1849,5503483933),(1853,1035930177400258623),(1855,1053968769125179486),(1856,1053968771675316318),(1861,1040435979876753583),(1865,1144050657008746559),(1868,7600900832114974679198),(1871,8486403093895949672520),(1872,1035927978377003071),(1873,1144046258962169919),(1875,1053942376886517823),(1881,855787295844196525),(1886,128654135623748),(1895,1080992568865447998),(1905,914291204744372322),(1907,8634112156673470488634),(1908,8855491124145750409254),(1915,9445818456959310553289),(1917,1013429226660176027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2178986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae69a8a3f1339 0x782089c4eb0225 0x109c2fb8a5d1516 0x5e61988b8e825b) (w 0x2aa0d0c0b50cf9 0x4b2055c6750e22 0x6448a412d8a5a 0x1b720d5c6310ca2)) (q (w 0xf2a0dcc6bd0b92 0xbca0e1c397005e 0xe320e4c1f3072a 0x4462dc89e30222) (w 0x9320e7c18f14e1 0x262c48e41d58b16 0x237c00d891b166e 0x246c390870883c3))) (q (q (w 0x2f5a0fec8df0036 0x29f40ad82610162 0x11742cd83c90796 0xb341b282e7123a) (w 0x1cc48c832711be 0x8ec0fe89108477 0x262c48d41e183c2 0x16720fec9170036)) (q (w 0xa6407087b903c2 0x27341e583c91a26 0x247422e8aad166e 0x2464193891703fa) (w 0x7861b2834100e6 0x38426a866b0709 0x1ed409c876d0186 0x6dc0bf80b10526)))) (q (q (q (w 0x15043ff834914fa 0x56c0f083c9144e 0xc9c1e582cd05ce 0x2c61b280731232) (w 0x244209cc1b50719 0xe2c22e891d0366 0xd0400d891b0162 0x178c72781388037)) (q (w 0x2404489866f0b72 0x1741998d9315da 0x4a2058c2ef116a 0xe5c09d41398496) (w 0x1cc193891882ff 0x11e424181668367 0x96c12a807b000e 0x52c52482c880f7))) (q (q (w 0x15a42c2826507ee 0x13fc35e41678ffe 0x7860d383ca836f 0x26da0fec9591235) (w 0x56c0d0423d86ae 0xb9c0e1848d0212 0xb2c1b18da30796 0x141c0dc41098e5a)) (q (w 0xc7451980a71122 0xddc16580731232 0xc846bc88b4814f 0x15a42c286f3038a) (w 0x8d41b8853b0b5a 0x289c06b89d51202 0xbbc3ff84eb0e5a 0xb2c0398919063a))))) (q (q (q (q (w 0x2ac448e83990e42 0x424104850c8373 0xfdc2028a270652 0xe640dc88f10356) (w 0x246c3908ab1123a 0x1ffc00d88df014e 0x1cc48c831d122e 0x4ac0ee40a78596)) (q (w 0x1ffc62a81f9071a 0x26bc65b84f30e02 0x24744e684ab0252 0x42648b80a71316) (w 0x245445a82071b3d 0x119409581dd13c6 0x1cc48b8cb70ffe 0x22d4667819c8373))) (q (q (w 0x6e448982bb00da 0x12ac38087030ffe 0x232c65b898b123a 0x4260848917014e) (w 0x1be42c284350475 0x24541e4865106c6 0x1c0c08486810532 0x1c844c5891d0e02)) (q (w 0x9ec43a4109922e 0x19427484e30912 0x2454328806d1906 0xa4455286811226) (w 0x245c390898b123a 0x85a0cec0a71196 0x15a445a8a0b07ee 0x1ab437c84d30bf2)))) (q (q (q (w 0xf2c15a83630d62 0x4b447881ab079e 0x29c46589170e42 0x161423c84f88373) (w 0x32a46418725028a 0x2454328801b11be 0x344c0dc891308ca 0x24040ce836d02fa)) (q (w 0x262c48e87010212 0x144200dc9170e42 0x5cc122852d15b6 0x1ffc25b84e30276) (w 0x59c6628d388213 0x1cc48c81ab07ee 0x5ca0a2c9170e42 0x23c40b3c4eb0a5a))) (q (q (w 0x21d43308915028a 0xe741cd838b0212 0x33c402e800f113a 0x262c48e801b08ba) (w 0x245c05388cb0e42 0x278c10289128213 0xc1c0f28403067e 0x42407f830d0a56)) (q (w 0x6c1c5807319e2 0x32a084c0a71196 0x126c1f880a301be 0x17451d86e319b2) (w 0x101206fc7ff113a 0xfc4051816d05a2 0x298c66c85110936 0x23c42b48112828b)))))) (q (q (q (q (q (w 0x5b41f88c4716b6 0x41c0a280c901d6 0x4a4081876301be 0x240411a824f18aa) (w 0x6c1cd839d0212 0x245c4c5891d0ffe 0x764172401b814e 0xb92053c50d0ba6)) (q (w 0x6a06fc50b19b2 0x144200dc91b0366 0xb4419c810988aa 0x2c6c0a582310d7a) (w 0x15dc2ba864d0146 0x6cc3ff8a330dba 0xb5a00dc01b06ee 0x27bc00d4113873a))) (q (q (w 0x1b6c320801a82e7 0x6ae34b801a833b 0x2ac38782d51239 0x67432085750356) (w 0x1ffc0b98379077e 0xa5a055c01b0716 0x1a740818cb901be 0x1ffc1cd839d03aa)) (q (w 0x240400d8cb5046a 0x15a437c8631077e 0x5ce1b180ab1236 0x5cc0cec70d1239) (w 0xe1c34e41738716 0xe741fb83f903aa 0x18c4386891d0736 0x246c1c582350df2)))) (q (q (q (w 0x299c1df83630156 0x5ce480801b02e6 0x90448a81df1329 0x247422e83591632) (w 0x1c341c5801b0d1a 0xd8c0b981ab8b0a 0x5ce055891b0716 0x2ac48d838b0355)) (q (w 0x75c05881448357 0x40c0948c5d03a2 0xe6c1ce80b183aa 0x1c34318891d06ae) (w 0x8d43ff81ab0df2 0x246c00d89010716 0x2c20d5c1730156 0x6c48082350ffe))) (q (q (w 0x3442e682868163 0x7a409241b99ce6 0x29c06f8a63173a 0x12b40588b1b0372) (w 0xe7422e8da3091a 0x8d43ff83570736 0x246c00d89010716 0x6740d581730156)) (q (w 0x1a72053c1b30716 0x32d41df80b51972 0x12b40ea80b10276 0x6cc1c582350ffe) (w 0xe6c1ab801b1202 0x29c38b891d073a 0x28ec5ce81508157 0x2d417287610276))))) (q (q (q (q (w 0x2ac25686430372 0x24040d982350ffe 0xe6c1cc86d70036 0x29c38b891d073a) (w 0x2ae0c581ce814f 0x29e00d80a703f9 0x2472058c9590035 0xf3c1758cbf197a)) (q (w 0x1ffc05a8771034e 0x2e4c65b80b11236 0x29c1658a270fc2 0x246400d8901064e) (w 0xd3c34a40df80e6 0x190c524806f03aa 0x2e4c65b82350df6 0x32e4053872d01ce))) (q (q (w 0x6c480832701be 0xc62092c0731232 0x4ec0a8c7ff0c86 0x87c092891d197e) (w 0x1cb40738b93196e 0xc9c05382cb144e 0x246400d80df1202 0x5443b8412580e6)) (q (w 0x289c06f81250052 0x1cb43f082cb01ce 0x29c00d8901196e 0xa60398919064e) (w 0x277c1a385ff11e1 0x208428889130192 0x315445a803318da 0x184609864307f2)))) (q (q (q (w 0x240465b82350ffe 0x246419380a70036 0xa601488cb00e6 0x12b41728c550389) (w 0x32dc05882350ffe 0xc9c053801b1202 0xa601480731232 0xb92019cd13079d)) (q (w 0x144428680c9068e 0x29e1fb832918da 0xa43ff895511e2 0x37c11e891281bf) (w 0xb2c1cc8a27080a 0xc9c3ff82ef02c2 0x247403989190036 0x1741e08cc281bf))) (q (q (w 0xa406b80f9113a 0x1760398919064e 0x29e19384ad014d 0x2464478801b0ffe) (w 0x1aec5d7412580e6 0x546193840501a2 0x1cc48c88f1024a 0x1744db40738162)) (q (w 0x1cc48e89d50d72 0xa400d80df1196 0x1746b385e080bb 0x14b448e801b0cde) (w 0xa202ec02900e6 0x244a014c07312aa 0x7f2014c02900ba 0x244400d8029197a))))))) (q (q (q (q (q (q (w 0xa6168816c8037 0x74402ec2310d79 0x9dc20280a30b72 0x2c635b8ca280e7) (w 0x6fa06fc5bd0835 0x273416980390006 0x22e059808a8007 0x47406081491135)) (q (w 0x37145b7830d0772 0x3e45bb852b085a 0x32c6c880ee8167 0x33c07540c186ea) (w 0xcfc71f8a508197 0xf544f240eb8426 0xb4437e85d302f6 0xc9c6cc812b03b2))) (q (q (w 0xb440db40ef8b72 0x19b45e3411d84be 0x5261938cac824b 0x23a2006c00d1289) (w 0xf9c25a416184e2 0x4cc1a5417388d6 0x30fc02a418b859a 0x32a4079862e833b)) (q (w 0x6ec12340f384b6 0x1afc021801c8357 0x27341368210803b 0x6a021c15d079e) (w 0x4447c41b38012 0x6de00e89248023 0x189a0ddc0f70fa1 0x2d4203dc62900f6)))) (q (q (q (w 0x5062ec82cb0282 0x6fe2de85bf0565 0x3ce0798a1d000d 0x2449382ab0db5) (w 0x73e55886311316 0x2ac400482ab0055 0x2842f5402b9316 0x17cc687820e8143)) (q (w 0x189c05085f9185a 0x73c01588791952 0xec0f7871083bb 0x17ca01dc1dd0056) (w 0x36e40798d0f0062 0x21e4654803b130a 0xc60e780090056 0x29fc4f184c70d11))) (q (q (w 0x1af40e4826b03e2 0xb2c02980b90f9e 0x15c4401864d1636 0x18441bb86df0ae6) (w 0x2400d89570df6 0x7470888cd123e 0x262c558868d124e 0x260158d0f0062)) (q (w 0x183a015c01d0c19 0x744974031803a 0x14e00e88a68077 0x242a05cc01d0a89) (w 0x7447d40f3803a 0x73e00e86c08393 0x23520eec01d1279 0x7449b41df803a))))) (q (q (q (q (w 0x7be00e881283d3 0xcfa0f8c01d117d 0x740e641f9803a 0x7f600e8a34839b) (w 0x3c2103c01d1c51 0x7471140f1803a 0x83e00e8e928413 0x2d8a108c01d0705)) (q (w 0x741474217803a 0x1c600e8070843f 0x2eaa01fc01d007d 0x740524235803a) (w 0x39600e80e4814b 0x272048c01d0121 0x74708409d803a 0x8f600e8bce8477))) (q (q (w 0xc2200ec01d01d5 0x2bb2075c0f90666 0x8140af81011a22 0x57e2b1801a8203) (w 0x402122c55f0035 0x26f2025c04b0bfe 0x65c6db410181f2 0x92e6d781e8848f)) (q (w 0x7a2126c3270019 0xc9c01d42579046 0x26004803e84c3 0x40201fc16b03b9) (w 0x14ec08641018666 0x5ae0138338821b 0x12b2011c02302a5 0x9c1434153864e)))) (q (q (q (w 0x9c65a2831884d7 0x6fa13dc49b068d 0x11fc00d41bf8d72 0xa0e243801a84fb) (w 0x6a143c4770035 0x15f400d428f890a 0xaae2c0801a8527 0x6a159c47b0035)) (q (w 0x51c00d414d829a 0xad62c1801a828f 0x6a0a7c14f0035 0x151c00b401b8ac2) (w 0x1ee43c807a802f 0x9ea013c02700ad 0x1adc0df405780b6 0xc1c1a983ba80b7))) (q (q (w 0x6b440886f90036 0xa4c00384e30b66 0x1a5c24c869a835b 0x7a431981dc837f) (w 0xade197889e84f7 0x1af461c82d90261 0x4c423785528263 0xb561b1834c8263)) (q (w 0x144205cc0b90a45 0x3c05185cd0462 0x33c1928405150e 0x8340fc830485b3) (w 0xd6217acc4b074e 0x12345c682411b46 0x6ae14e81aa85ff 0x308214ecba10035)))))) (q (q (q (q (q (w 0xc2627a81df046a 0x2fea188c1d11121 0xc4402e431387c6 0x101416581ef0146) (w 0x18f439086f906c6 0x8d413d82930c76 0x18c411d82cb043e 0x7a418481df036e)) (q (w 0xc2627185b280bb 0x4b4188c0710a19 0xc5e14984f50ad2 0x1c842b481670621) (w 0xc66678829309ea 0x1aac35882c50055 0xc645b685a10a5a 0x87c18b85850e42))) (q (q (w 0xb1602e81b70c62 0x85c631812f1871 0x4c40b0431780ba 0x18f40068591062e) (w 0x262c14985850c76 0x7a40f7821f046a 0x3cc2798569036e 0x540a14131858a)) (q (w 0xc5e4c5821e858b 0x2540e580f902cd 0x72e1c9870682cf 0x3940d5846f131d) (w 0xb3c383839b073a 0x12dc35e81cb05a2 0xc662e084f504ca 0x7246788c2f00a5)))) (q (q (q (w 0x3cc390816709ea 0x161411e83190b22 0x7a418b800d0526 0x174098821f0076) (w 0xe8c1884167836e 0x1c8414984f502ce 0x18c42b48131043e 0x17e41634131836e)) (q (w 0x138c35886ab050a 0x4841854167812e 0xc2e2d985ad1b6e 0xb1c0498dc1041a) (w 0x1c8409886f900ba 0x1cba106c631036e 0x1c2d98195032e 0x59c02e820d0586))) (q (q (w 0x6dc39081310df2 0x6dc39086b10c62 0x30c402941978c62 0x1b441e81f0841b) (w 0x13a46d18161059a 0x1be402e8363032e 0x18c409881b70e42 0x8e4199804e832f)) (q (w 0x7f405685f9046e 0xa140b08b4b03e2 0x17640cb837f0512 0x6dc39086f900ba) (w 0x1a027c1310c62 0x13c10f40ad97e6 0x7e408b83f2809f 0x13ac390830d060a))))) (q (q (q (q (w 0x13ac6e082c30552 0x1c8427586b10e42 0x368c5a58160822f 0x1c840f8802b06c2) (w 0x5841668c30832f 0x3ac53080f283fb 0x58416681fd00a6 0x13a418540eb8b82)) (q (w 0xd8c0758da3042e 0x18c439080930df2 0x7a408b81970402 0x4c439086f90076) (w 0x1740db821f0c62 0x29435e4093809e 0x14c114822b009a 0x5840fe80eb059a))) (q (q (w 0x1ab435884e91b46 0x1c0f483630b82 0x65c01d805d0126 0x87c09887210df2) (w 0x13631881b7009e 0x14c111822518ed 0x7f407581a902ea 0xa141b18da300ee)) (q (w 0x8cc1138304814b 0x13a457286ab0752 0xec0cb804d014a 0x4c439081e90df2) (w 0x87c04980070c62 0x136027805d036e 0x1aac1428605058d 0x134052c4eb0d62)))) (q (q (q (w 0x1c8409886f90126 0x13631881b7043e 0x3cc049c09b0391 0x484678853b035a) (w 0x16cc2d68db70232 0x2544c5800d0e42 0x1be402684e3012e 0x6dc318821f0e42)) (q (w 0x13c01d813100ba 0x13e0a7801a809b 0x1767458c89060d 0x2562b48cc10525) (w 0x1cda04bc2930489 0x13413d40eb96ba 0x4660a3815e809b 0x6a090c28f0489))) (q (q (w 0x39c0724131828e 0x9f403b40e981d2 0x65e313843502eb 0x1fa0bac1750c4d) (w 0xa0c313407f8cee 0x6a44b6814e8353 0x640e441ad828e 0x7f602681e90033)) (q (w 0x8065f7834b11b9 0x724308804d15c1 0x18440268a8e843f 0x87c275832103e2) (w 0x87e2c2865d0e42 0x35aa112c4eb03f9 0x184411285850cba 0x8942fb8018844b)))))))) (q (q (q (q (q (q (q (w 0x1844026821f0076 0x87e57081c88033 0xbaa0bfc39502fd 0x11445b041a5834a) (w 0x89e4108932844b 0x2cdc71987ed11cd 0x2372114c591188a 0x8a4483890900ce)) (q (w 0x238411f8aac80cf 0x24a406983028453 0x6c403c80168457 0x1f6c481401784a2) (w 0x2504622890880f3 0x10242c78b0c8363 0x8ce6d488ff121e 0xf241e581a30349))) (q (q (w 0x8de7748940834b 0x8e64a0839311cd 0xf2a06dc0db0675 0x399c494423f99f2) (w 0xa160d5899484f7 0xd64009848b0489 0x1dc6d18251002e 0x5e07a807c8027)) (q (w 0x802025c3330095 0xd941c98ad50aa2 0x1f62c888dd1732 0x164446e875b1209) (w 0x6b40af40f59cfe 0x11f4313415f84fa 0x946237817a8403 0x9ba144c14706b5)))) (q (q (q (w 0x9ba002c00507b2 0x2a62128cc5504a2 0xb3c01441338266 0x29f4097801a8053) (w 0xaa64718e7b04df 0x19a4034818f0509 0x23da034ca65182e 0x7445258069144a)) (q (w 0x2eba0c7c5d103b2 0x444cf828585c2 0x14a008c18f0d7a 0x454172418f938e) (w 0x52c52482c90022 0x203c1fb85bb167a 0x1b5c19388f9126a 0x16ec00841158682))) (q (q (w 0x45427a89350023 0x1a208ac3411282 0xb0e2e881d903a2 0x19a414980590489) (w 0x13d40084059822a 0x4601e834100b2 0x4ea02cc4db16d1 0x9b46d480b50952)) (q (w 0x5440a980a70942 0x23dc49d880b0dae 0x460fe8011022a 0x37d43248e7305c9) (w 0x29f208ac80f00ce 0x145c1b681898312 0x50c73980a283fb 0x1a0408a81fd09ea))))) (q (q (q (q (w 0x292c5248aad0c7a 0x8e438183f70b76 0x250440788f911ce 0xcaa08ac0110dae) (w 0x4408a803d14de 0x164c0c08a70807b 0xd74017813a822b 0x20ec0f583cf09ae)) (q (w 0x2b7c16982bf16d2 0x2ffc101402f863a 0x289461a81818d72 0x40c1a187891736) (w 0x39cc28880850276 0x273425484f30956 0x80c35e41eb87ee 0xdb409d80d909ea))) (q (q (w 0x2d9c16983a50006 0x1c04405825711a2 0x39cc19b4003939a 0xdb409d84f50942) (w 0x38e20fec9cd0952 0x1a442c48a250806 0x7f468983cf0d26 0x202c10281010496)) (q (w 0x92e48383f70e02 0xcb415f803303f9 0x7ac001824b1176 0x7a4254880b07ee) (w 0x24d44728e331d9e 0x4401e893b11ee 0x460dd86868007 0xc3a01ecb111626)))) (q (q (q (w 0x267c52587b1147e 0x1c020ddc8f9101e 0x6ec35c85b9007a 0x37d464a8cb714ce) (w 0xf647c83f71212 0x4ac32784a106d9 0x21400887c51042 0x6ec53441eb87ee)) (q (w 0x2c4c0ae86b90d76 0x39ba0fec8f90532 0x9f40a380070cae 0xa4c04b801b0242) (w 0x7aa125c17d04da 0x1b5c0fe824b07ea 0x1c0428b88f90c22 0x234c30886d7007a))) (q (q (w 0x297c027403d807e 0x24b404b8283185a 0x299c14981bb0b72 0x1b5c48481b1196e) (w 0x7f647c83f70c22 0x47c1d4825d0179 0x8145928dc3000e 0xd8c4528179117a)) (q (w 0xa8c49683c90166 0x7ac14886850532 0x1b5c0fe85170496 0x1c0447c83f50c22) (w 0xf6001803d064e 0x193c25081a9009d 0x20844cf863104ee 0x21400887c50b72)))))) (q (q (q (q (q (w 0x23e430883f707ea 0x2c642c286d712c6 0xa2403b40bd8716 0x1ebc2bc848d1b46) (w 0x299c3ed8e7301c2 0x1b5c4848df5192a 0x7f663688a482f3 0x13742c484031a36)) (q (w 0x95e1fb84f50942 0x1eb412b82d70dfd 0x1bfa12bc51701ee 0xfdc0bc8257184a) (w 0xe6c58c80bd11f2 0xf41c5839d1d46 0xa64516403d8006 0x16e40bcc011017b))) (q (q (w 0x32dc533859b0376 0x1c0c30886d71212 0x23e44e68aad07ee 0x95e05e8aac8377) (w 0x95c0f581850789 0x2ab438181bb0a2e 0x239c11c88f9139a 0x1b5c0018611007a)) (q (w 0x51c0b7403d864e 0xa0c6d18077009e 0x5be149809704fa 0x84c01841bb8e4a) (w 0xbcc35e8275077a 0x5d632b817483d7 0xa5a12ec2031449 0xdb427a84a11ce6)))) (q (q (q (w 0x9d61fb81030ff6 0x7a13bcc450375 0x12ac464401f95d2 0x9f418e801e84fb) (w 0x9d613a88ee803f 0x6042e7427d84ee 0x1841fc82490a22 0x29c46d8215066e)) (q (w 0x13cc6228cb70686 0x9d43af8103138a 0x1b5c03f827d064e 0x60633b86750c22) (w 0x12ac46e8189166d 0xc01e81810496 0x62610280308303 0x2d41a18a3f1735))) (q (q (w 0x13d44d284a11ce6 0x7aa124c3f706da 0x1c940b784f50596 0x19bc12488f5118e) (w 0x26bc081807f0a2e 0x8ec33a86770252 0xdb427a81ea84eb 0x236c47a88c705a6)) (q (w 0x9d419385170492 0x26bc03f81030cde 0x9d633a86770252 0x9f626d82eb0d39) (w 0x9f2144c4f5170d 0x594066427d8686 0x226414481a504fa 0x23d40dd84f50166))))) (q (q (q (q (w 0x40c28b82490fee 0x59619380f70f5a 0xf2c2b7815b0a1d 0x13d4144835d066e) (w 0x236c0d2c36d02b7 0x40c28b82490fee 0x19bc13a8165064e 0x59633b867500fe)) (q (w 0x323402280c70405 0x1a4415f8445144a 0x1d0401983f70d26 0x274c01c87f28067) (w 0x628b80010fde 0x1a442c480df1449 0x1e5401940398d26 0xf3c019c0390f2e))) (q (q (w 0x145c33a866f0002 0x2d9c46340019a26 0x63411d800111b6 0xca000c24b1656) (w 0x236a019c6750cde 0x3884019404594fa 0x33c40228327079e 0x6c0978d130002)) (q (w 0x594136824b0526 0xf400181810a2e 0xce0a6801a8003 0x1914022c0630d35) (w 0x1c02031c31f05d6 0xd0c12e40018002 0xfdc5d78e7317a2 0x2341e9855a818f)))) (q (q (q (w 0x195c402835b025e 0x11c5d740df8c22 0x37c313846b0ab6 0x37e27a89630942) (w 0xa2413180db14e1 0x6ec06f88ef01b7 0x31a06fc38b0c22 0x23743f988db1be6)) (q (w 0x40c3b4877701be 0x19bc33a86fd00fe 0x37e1a1831e818f 0x5366588e730206) (w 0x40c17583430d2d 0xa2437f8e730b2a 0x5bc0b2c4f5134a 0x6ea0c0cb1907ee))) (q (q (w 0x60447782498fb6 0xfdc279814c84bb 0x23743f988db029b 0xe741c580c704ba) (w 0x31e1cc839b0726 0xd0c2ad8b891449 0xa245d78e73008e 0x2c640b784f5134a)) (q (w 0xe4c1c5861107ee 0x1da41cd839d0206 0x30413e425d8eee 0x6ec67888990512) (w 0x145c12e87f7118e 0x1d9407b87ad0dfa 0x1fc1cd810301c2 0xe741cc80c70cea))))))) (q (q (q (q (q (q (w 0xb4001803d0002 0x1012060c0010726 0x1eb41f8827d0052 0x40c0b28289064e) (w 0x26942ca812901ee 0x2c640b786ff0302 0xb41c5839d0736 0xe4c01e80030182)) (q (w 0x1a3c2c440018002 0xf64998227081a 0xa5c58987c90d15 0x5bc14481510596) (w 0x206c30885d90e4a 0x28e2060c8d9063a 0x24cc2dc81990bbe 0x3061fa88d90182))) (q (q (w 0x31e34587c9052d 0x54c37181a1079d 0x31c04082b9049a 0x18442ec81bb0512) (w 0x39cc48783f51036 0xf447f83e51292 0xf64a488ff121e 0xe44cf82e30791)) (q (w 0xa5c06487950562 0x13d45d78e73049a 0x206c2ec81bb0512 0x8201cc51707ea) (w 0xcbc0ae83cf0346 0x11142018d1b1156 0x190c348868f0332 0x89c33985b90c8a)))) (q (q (q (w 0x30401e80391266 0x8647f83f51292 0xd3c08183431041 0xf944878e730156) (w 0xa5a01cc2a51036 0x6ec3e4828902a2 0x206c30885d90d16 0x5bc27a8c6c807b)) (q (w 0x236468d8b191156 0x100c0a880b502fe 0x16e432286430332 0xe401e8933044e) (w 0xfd4010838b054a 0x252447f881b0c22 0xf2c08a81a68043 0xac43ba899f05c6))) (q (q (w 0x1b8c14b80c90186 0x6ec144824d02a6 0xf9448782531ce6 0xe64a488ff1036) (w 0x3b44cf82e30385 0xa5c63687510562 0xc74045872d0596 0x2ebc28b881b11b2)) (q (w 0x33c4455403d9ce6 0xf4060cc6d0103 0xf60dd828909ea 0x6d41188023175d) (w 0x267c20381510146 0x279457786450c86 0x206c49982270b72 0xe2063c94111fe))))) (q (q (q (q (w 0xe64a488ff007a 0x267c0d382e307a1 0x30c15882eb0eea 0x1b8c14b80c90466) (w 0x6ec144824d02a6 0x243c1298e730156 0x252447f881b07ca 0x75c0fb403d8072)) (q (w 0x3b44cf82f7036a 0x3243a887590562 0xe5c165829718da 0x206c46c831d072a) (w 0x3047398baf0a2e 0xf40dd828909ea 0x8406385d90072 0x25244a088ff0006))) (q (q (w 0x2c441a740218002 0xe618e82d31626 0x23fc40d86d7014d 0x8cc175403d9282) (w 0xf41448a2d0266 0x250440d83e51ce6 0x662053c8ed1292 0x1f2c07184030406)) (q (w 0x794345834f0be6 0xb4c56f886d1626 0x3061fa85d9063a 0x33c422883651639) (w 0x31e46c80c391da 0x23fc40d86110182 0x8405388ed1282 0x4ea060c0030002)))) (q (q (q (w 0xd7414d84d701ba 0xd442c484d91156 0x4bc20185310696 0xa4c00d852b0a4a) (w 0x35c56f82d31036 0x32ca06ec31d10da 0x16f415881870686 0x39cc10a86bd0116)) (q (w 0xa2427a802f175e 0xc741698adf01ba 0x29c06080c71036 0x25244a088ff0bb2) (w 0xbe000802111da 0xd0a053c6911459 0x6d440d800b02a2 0x29c4f28aef080e))) (q (q (w 0x24cc11385b9133e 0x25244a088ff005e 0x2e000802111da 0xa2414b82330205) (w 0x206c1f28e73007a 0xe3c1c889491282 0xf3400080c311da 0xbea000c0210016)) (q (w 0x4a407489af077a 0x16fc0b084ab0952 0x32c40ef800b8b7a 0x26f400b83048043) (w 0x14c01082050666 0x9dc079800d0dc6 0x5e2e7800d01e6 0x144406882e50a19)))))) (q (q (q (q (q (w 0x3cc27981ef0dae 0x211400b86430c8a 0x3cc13b8161040e 0xc00681dd00e2) (w 0x3cc0068c450002 0x2b0c01d40178002 0x77400680170043 0x5e00081c901e6)) (q (w 0xbe0e68aed0061 0x96c003842b0bd6 0xd6c1ac813f011a 0xc632b880515ee) (w 0x189c616802f0141 0xe4c0b080210062 0x3cc00b838b041e 0x77400681c90006))) (q (q (w 0x4e444440178002 0x864e684a904da 0x1cb42d480af01c9 0x844e684a904da) (w 0x10a017c5bf0b7a 0x15bc16c82eb0952 0x191432185970b2a 0xbc2e789f90a1a)) (q (w 0x7bc0ef823b0596 0x85a017c4f5001a 0x80401b4035806a 0x2cc6d1838101aa) (w 0xc443c807b06b6 0x6ec0178031806a 0x403881dd0392 0xd600185d9002e)))) (q (q (q (w 0xbc6788c6d00a5 0xa4c137402f89ea 0x176401a8161005e 0x403881dd0392) (w 0x26dc01d402f802e 0x40ee800d005e 0xb3c16880e4805f 0x27944cd840b080e)) (q (w 0xc401d866f0b72 0xe6c0b08b1902de 0xe2c107839d0726 0x7240018017005e) (w 0x600081dd001a 0xe1a001c7a704f9 0x1e3c10d401783aa 0x336401482dd0246))) (q (q (w 0x1b8c06783f104d6 0x234c168804b114a 0x84c193822f14c2 0x203c49a8de70b76) (w 0x3440648270805f 0x1fc0948103028a 0x19dc33a814b0956 0xc9c018c15309e6)) (q (w 0x32e400b4035938a 0x1a5c34a81c10572 0x10ec00bc03509e6 0x2e64161402f805e) (w 0xbe01789071212 0x5ac09480ab196d 0xd61f882d10052 0x744092803796c2))))) (q (q (q (q (w 0x38142e881d503b2 0xf94487824d0b76 0xbc40d893b1282 0x315459e8068805f) (w 0x1e6406b8430807b 0x32c41c581290e5e 0x176421d8c170952 0x77c25585cf07e2)) (q (w 0x3cc27981dd1842 0x77411a831b03e2 0xd0401781e9001a 0x33a40d58464805f) (w 0x1bfc16781d90b36 0x24b45e48a61133a 0x5c22c8ad7126a 0x3ec27a8112802f))) (q (q (w 0xdec01e89b70dfe 0x5c4838909120a 0x5c401b401788b2 0x17440ea81b503b2) (w 0x24cc1268e0515de 0x25041f2890f038e 0x2b5c00b881b1276 0xde1f88028802f)) (q (w 0x12a409486bd15fe 0xec1bd81ef0382 0x7a427981dd011e 0x2b5c00b800d01e6) (w 0x5e1a0843b005e 0x28c17285910589 0x18ec62a81c50372 0x271427989350c7a)))) (q (q (q (w 0x12a4255877a805f 0x191432181b9049e 0xbc4e284f30c66 0x400b804d064e) (w 0x36ac484402f8dae 0x24ec3198940807b 0x400b803d005e 0x136c3cc87aa802f)) (q (w 0x52c034402f855a 0x19a434b82bd007b 0x16fc01182e88087 0x75c60983f10d72) (w 0x22ec75e8153193a 0x7c2021c3270086 0x379c02181e90636 0x5ac068826a8087))) (q (q (w 0x75c0a581e70ba6 0x24d445e863d0b76 0x1874552836680a7 0x52c4108b3d0c3e) (w 0x24d449683270dfe 0xd0422c8ad703ba 0x275c1fc838680d3 0x12a41ce86951486)) (q (w 0x1ee22c80718e02 0x10540fa877f0f35 0x279c0f1834507e2 0x2bbc0e881710b9e) (w 0x145c03d892b0ba2 0x10c109845915ae 0x25541a0843b00d2 0xe32021c001002e))))))))) (q (q (q (q (q (q (q (q (w 0x2a94109828d073a 0x8dc4ff87010296 0x116456b892d00a6 0xb6435d8a2880a7) (w 0x963218645004a 0x23440128d1b1145 0x24ac4f383450806 0xc9c4f480530c66)) (q (w 0x5c4aa8043009a 0x78c01740438002 0x71c49986950bc2 0x16ec70283f912aa) (w 0x10c49d89410c66 0x421d80170a2e 0xfc43408278802f 0x19c3ce848e805f))) (q (q (w 0x125426d87a7086e 0x1bfc52186950976 0x12c44b40438cd2 0x239a029c259155a) (w 0x132c4734067955a 0x10a034c9351bea 0x10e034843b0c66 0x1c0c2c881ff1559)) (q (w 0x2394719832706ca 0x582021c043120e 0x10c0478069955a 0x24ec1f282248087) (w 0x10e00b80010086 0x229203dc95508b1 0x1ec556408d99e2 0x19a4038407b91ce)))) (q (q (q (w 0x255476740718c66 0x10ec03d80711c66 0x17440b482e680e3 0x114412683651c0a) (w 0x250447686330b76 0x5c02180711276 0xe6c0d840178002 0x18442ec81bb0022)) (q (w 0x51416880ca8087 0x8bc35e8d170eca 0x47408180e10252 0x10c49686850b72) (w 0x162c4078c550956 0x37d419382491212 0x36a021c0171212 0x9b462285910732))) (q (q (w 0x1ee44488c880e3 0x23e109810b03ee 0x79c101819b02f5 0x315404788b303ae) (w 0x1df403887fb064e 0x9b403f80850eee 0x184421d81bb09ea 0x19dc33a866f0682)) (q (w 0x2160dc834280e3 0x13cc25580310206 0x1c4482880704c2 0x433b86750cde) (w 0x7d2038c043002e 0x152c17c408f837a 0xa41f883dd0ba6 0x144a053c4f50d7a))))) (q (q (q (q (w 0x32405a85cb0ad6 0x1ae4101840503ce 0x4a43cd8419014e 0x13d46d4813b01ee) (w 0x2be0a985d90376 0xe340eb80271361 0x24145a78aef051a 0x52c1ce8399015e)) (q (w 0x1fec37f87010952 0x421d8249064e 0x10e0388043002e 0x79c5ce849f00e5) (w 0x10142e2831f02f6 0x4ec09480290d7a 0x704279824f0952 0x66c072407183a6))) (q (q (w 0x7bc62a81e70406 0x42c0f881d70646 0x9b46228055041e 0x1ce2c8803b09e6) (w 0x15ac24880470a25 0x40c3b4800307f2 0x2be33b867500fe 0x19d433b80730375)) (q (w 0x77400b80010cde 0x11d2039c04301e6 0xf742e780c18926 0x1af408e802907e2) (w 0x4a42dc84f318aa 0x2082061c13b0eee 0x40c05a834307f2 0x6fc02240c78276)))) (q (q (q (w 0x32e1248016808b 0x63a06ac6450089 0x32a06dc0f309e6 0x10e02180f300e6) (w 0x239c11c80bd0575 0x1ce25585d90c22 0xc9c27980850061 0x1cc33a86770206)) (q (w 0x1ce4e284ab002e 0x7c689810b02ed 0x1fa042c8dd0726 0x19d43fd8085034a) (w 0x21646e83930cee 0xc74459810b1191 0x1cc4848085065a 0x2082039c0430002))) (q (q (w 0x5ec1f883dd0182 0x1af43bb82db04be 0x85434285b90276 0x21627988e7125a) (w 0x1bf465b83430061 0xc62cc86770206 0x1664042866f04c2 0x1844255828b0b22)) (q (w 0x5c0398dad138a 0x2f1402940738086 0x1a6c45780490786 0x37c02f84db16d2) (w 0xe6c08187410f4e 0x1c0447387f30b32 0x10ec55684ab0dfe 0x14e55688dc8093)))))) (q (q (q (q (q (w 0x17c02c40498092 0x30c4714059811e 0x12ac3ed84a91962 0x19c02989c5155a) (w 0x403986110092 0x1af2024c043002e 0x13cc0ef809d0016 0x2c10982068017)) (q (w 0x81a005c1dd0cea 0x2c01d80010216 0x3cc02181dd0cde 0x1240b08aad0092) (w 0xa8c51c400b8086 0x6ec236834f072a 0x24ca021c6110bb2 0x10e021804994ea))) (q (q (w 0x14e0558115079d 0x14c1a781d7174d 0x6ec08588c3057e 0x94a033c6110bb2) (w 0x298462a803508aa 0xd648783e51036 0x243c1f2858b02a6 0x24cc33985b9001a)) (q (w 0x162c02188d900ce 0x298a021c90f07ca 0x19e0dd856f01a2 0x744007827f0aa9) (w 0x16c3b3813d026e 0xd0c07384bf081e 0x75404c8c050c8a 0xa2403380630b1e)))) (q (q (q (w 0x421d81bb08da 0xf941a089411036 0x2c4a08043121e 0x2f82007c001002e) (w 0x14e0be80530112 0x1c46183a90e5d 0x35c25c8ca916d2 0x75404c8c050c62)) (q (w 0x14c03184b70b1e 0x10ec0dd80670512 0x14e4a0881b0002 0xae468183750089) (w 0x26a440d843b006a 0x243c53985b907ca 0x2364029893306de 0x5c0008043001e))) (q (q (w 0x2c4a0890f07ca 0x31a007c00b049a 0xe45888b130256 0xf3446c8cb705a6) (w 0xd6476800d1036 0x298201cc10b16bd 0x16e4487804388a2 0xe647680391266)) (q (w 0x40c06380610005 0x162c01c80348007 0x243c1f286110002 0x190c18f40359282) (w 0x10ec5ca803980c6 0xafc06a40459036 0x16e4021405394d6 0x14c46180891266))))) (q (q (q (q (w 0x1140be8391196e 0x243c40d80010876 0x3c01a88ed1282 0x2982021c0170016) (w 0x236465b82d300b6 0x116476881b079a 0x206c02580251155 0x3012025c00d1282)) (q (w 0x26a2029c4b90976 0x230c02589330b72 0x190c022805316d2 0x10c04181d50c8a) (w 0xf9400b8001006a 0x3c0058941121e 0x1af2005c00b049a 0x16e451c82cb053e))) (q (q (w 0x3a8c4078955125a 0x2c00b824b11a6 0x2554005400f8002 0xdc35e40358002) (w 0x33c42dc880f03fa 0x1a1409481bb09ea 0x3c1258035125a 0x23a007c00b002e)) (q (w 0x2bbc35e82ad14ee 0x255449685b913ca 0xe6c09489af0f32 0x1bfc2cb87011b1a) (w 0x13d428b80010876 0x3c00b800b0376 0x27ac4aa892c801f 0x40dd800f0b2a)))) (q (q (q (w 0x193a007c00b002e 0xfc44108d350512 0x85435e82db02f6 0xdb409d84f50f02) (w 0x1c04342880f0dae 0x344c1e240438b72 0x18444aa892d0086 0x8e44e688e70a2e)) (q (w 0x400b800b001e 0xcbc046400f9282 0x3e005800f007e 0x8410180d90501) (w 0x29c202872d1112 0x106446782cb0296 0x1e6409d866f0dfa 0x36a4254826d0252))) (q (q (w 0x16435e402193d2 0x278427a80038006 0x1c041cc8ea10b72 0x1e9c09489af0042) (w 0x12a46d4826d0206 0x8628b842913d2 0x33c42e58c6d1141 0xfe053820303ce)) (q (w 0x144a021c4f513d2 0x154c0ab847307e2 0x2bc02f856f0aae 0x19bc20c84f50086) (w 0x1ddc1a085170876 0x9b409487990276 0x10e4f48da90952 0x1e6428b8419007d))))))) (q (q (q (q (q (q (w 0xc4f0403f89ea 0x1bfc27a803f0b72 0x26bc09d843b0086 0x9b408187a70252) (w 0xbbc4f484a91b52 0x184421d80350042 0x2c0dd8001001e 0x16e41534003802e)) (q (w 0x24cc46c81bb0043 0xfe0018017006a 0x94514856f00dd 0x1af4168808109ea) (w 0x10e2dc84f51036 0xd401f89330376 0x5c005800f0006 0xd60ad807e8007))) (q (q (w 0xd201fc2930551 0x27a473d803f04da 0x19bc33a895511c6 0x2ab44aa81da806b) (w 0x2c007852d006a 0x2ed201ac0030002 0x23b446c886d0a5a 0x40058003006a)) (q (w 0x3f42bd85b08007 0x2ddc29282830326 0x25c00d8b6d0242 0x3c29680430526) (w 0x2c00189551266 0xe01a8001002e 0xa007ccf11141 0x7944444003864e)))) (q (q (q (w 0x34337803b1782 0x34000800b0e02 0xc0ef820f03ba 0x30fc254838c806b) (w 0x2784167803f84da 0x9c546404385de 0x2adc2dc82cf0086 0xec0ee81bb09ea)) (q (w 0xec337806912aa 0x5c005803512aa 0xc0ee800d0002 0x2944552838c8003) (w 0x16542cb8b65059e 0x311403d40038dfe 0x17b405081e5012e 0x2982005c0010bf2))) (q (q (w 0xfdc2dd85d305c2 0x231c4648cfd175e 0x2e0058ea70732 0x368c1e484e90151) (w 0x204400bc6f906c6 0x1c84149801b028e 0x2e6415388c8804f 0x411d8027188a)) (q (w 0x22b41fb8de2804f 0x9c7538399118e 0x9bc016400b8016 0xf34595807d0526) (w 0x112449d400b8016 0x2c01ac90f11b2 0x3a7c4fb88c88017 0x3a9c75083990dfa))))) (q (q (q (q (w 0xd940ff404395ae 0x9c77380f50097 0x2c65d80430e02 0x2c56b821d0476) (w 0x9e14980328017 0x2acc37a8b15024d 0x439080750d56 0x400584eb0bee)) (q (w 0x13ac39080751b7a 0xce00580010bee 0x99a021c07d1655 0x2cec35582450cb6) (w 0x13ac39080430526 0xcc00580010bee 0x16cc77d801a8067 0xe640a040438b5a))) (q (q (w 0x1fec464890509ea 0x8ec65d85910b2a 0x13ac390804280a7 0x14c14980010016) (w 0x192005c0350066 0x368c274819f0bf2 0x32a421a85850df2 0x2312019c6510e42)) (q (w 0xa6465583c906ca 0x2b6411d801f0022 0x118200fc259139a 0xcc1e6801f0012) (w 0x2c308868d0bb2 0x2d3c15340098002 0x10d40b78c451192 0x7e000800b0012)))) (q (q (q (w 0xe64463809b1191 0x1be46d1815f014a 0xe2c7508b190b0a 0x32a43908009003e) (w 0x7e000800b0ca2 0x1c84149815f09f1 0x12446c40358ca2 0x7e004801f121e)) (q (w 0xa4c37c829d0059 0x502024c6510e42 0x3114464890509ea 0x26ac1e689cd0092) (w 0x14e000823b15b2 0x16e458883ab0089 0x243c46c8933144e 0xf3456c805307ca))) (q (q (w 0x2c11d8009003e 0x16cc29881ae8013 0x53c00984e90b5a 0x9c00d8a0f028e) (w 0x2e00087210526 0x4e65585bb0575 0x9b427a82cb0d7a 0x7e2ec823b0d1a)) (q (w 0x14442e982e11335 0x23441fb85bb09ea 0x7a022c955118e 0x2400580450732) (w 0x14c4541401f8002 0x644022c5230a56 0xa4c04b801b1dee 0x2b5c15340538e42)))))) (q (q (q (q (q (w 0x31406880a280b3 0x3274081863d0c76 0xc2ca859703da 0x233c27a86790dfe) (w 0x2b5c02c87ef11a2 0x4004801f00a6 0x24153800a8007 0xc49d85bb11b2)) (q (w 0x14c2778932803f 0x236449d82cb003e 0xe00480010006 0x11200fcae50601) (w 0x25c00d801f0626 0x2d2022c7210526 0x267c09d8e73147e 0x1fcc34083f70942))) (q (q (w 0x1af416988e511b6 0x4a02cc31d09ea 0x273413680590d72 0x277418e85d904b2) (w 0x11456c806b0d1a 0x23b427a8d5e8027 0x11400988d91276 0xc1e680090002)) (q (w 0x13d45228ee68027 0x14c0018ad704b2 0x16600980010012 0x1644688465119d) (w 0x1660098003079a 0x23b449984f50441 0x14c02c88d91276 0x2400080030026)))) (q (q (q (w 0x9b465582ba8007 0xb456c89b88027 0xcc31483cd0482 0x16600080030ca2) (w 0x1c8421a8585002d 0x8ec1cc80178ca2 0x231c14285d280b7 0x16140148ef707e2)) (q (w 0xe6c1468b190252 0x5c35e838b073a 0x1fbc46784f50b72 0x14c11d872100b6) (w 0x177427a833c80b7 0x96466382f30bbe 0x114c467405f8026 0x16c1e68ad900be))) (q (q (w 0xc11d86110d1a 0x4004805900a6 0x236401089328007 0x2402c80530006) (w 0x8d453040038002 0x266c00540098596 0x77c165800901e6 0x2982004c003046a)) (q (w 0x266c022400b813a 0x2404e800b01e6 0x2600182350002 0x2e001822f03bd) (w 0x2c079899b00a5 0xc00081df0596 0x2600182350012 0x18a40b082411371))))) (q (q (q (q (w 0x1aaa005c6510066 0x26c0e484eb0c0a 0xb2c4cd80348043 0xb2c02440458b72) (w 0x1e1c3b2404983be 0x2b2c09a80ed186a 0x7cc10483490042 0x2b7c4368ce30316)) (q (w 0xd9410881f10092 0x2c01d804502c2 0x8ec32886110e42 0x83c00481df0596) (w 0xe0008003001a 0x2614981311021 0xff407882b30969 0x3a64056809f0bd2))) (q (q (w 0x59c62684e906c2 0x2437c837f1b46 0x1c84149802700da 0x8143fe837c8043) (w 0x273401740458bf2 0x174c0f3826d0e02 0x1b445981d70296 0x31143fd89071732)) (q (w 0x2d8401b8de4805f 0x75c5d380110252 0x1b46788e210082 0x4b41368701139a) (w 0x13d42ec868d005e 0x94402a402f864e 0x29842c882d1049e 0xe6c27a88b30fd6)))) (q (q (q (w 0x8c13540378b76 0x18ec0a585d307e2 0xdc0eb8c9d0c7a 0x4437f40378b76) (w 0xdc48385911392 0xde1cd839d09ea 0xd042ec868d00da 0x106010802f064e)) (q (w 0x1ac40c986f30b65 0x348c10584e30176 0x7e417a830500ba 0xe2c020804519e2) (w 0xbe0108721005e 0x8142f783130489 0x2982020c2930bf2 0x11664e88b308be))) (q (q (w 0x1142dd85051175 0xdb41788010808b 0x28b41e582991a26 0xb340228aad139a) (w 0x1a34016839306ca 0x7c02083270bb2 0x106390802f0526 0x14ac18480ff0159)) (q (w 0x33c400d83130326 0xa4c00f8041012e 0x237200fc02f0e42 0x13d46228b9915aa) (w 0x23742c880be8083 0x814020838b0726 0x1041c98036808b 0x17643468045064e)))))))) (q (q (q (q (q (w 0x4001801f005e 0x2bfc13980a2806f 0xd741f883c91ce6 0x4a409d82db02da) (w 0x16ec34082af0d7a 0xa2410a89cd0e02 0xa82020c4f504da 0x1b427a84d10996)) (q (w 0xbc00f8037025a 0x37b200fc0030002 0xe2c00d8245050e 0xbe19384e9047e) (w 0x1be46d184e90085 0xde14987210012 0xba015c02b06c1 0x368c01b802b06c6))) (q (q (w 0x1c8400480270df2 0xa4c000801f0006 0x4bc1c98a7c805f 0x10e149801b005a) (w 0x2427c402f805e 0x10c022c2930e42 0x33c40c985b309d2 0x1c84149802f0036)) (q (w 0x8a017c0030002 0x254286826507e2 0x2a02021c5690b0a 0x28a024c4f50ade) (w 0x14e0248289167a 0xabc25340558286 0x27a4136805300aa 0x150c3ba882a80a7)))) (q (q (q (w 0x1bc3bd80e119b2 0xb44024828d154a 0x1af4029892b0512 0x14e13684f515ae) (w 0x1562c286f71d65 0x45c40886f515e5 0x1c1d380550b6e 0x2db439084eb0a12)) (q (w 0xbc00f805280ab 0x14b402a401f864e 0x7607c801c805f 0x2cf42e9804902d5) (w 0x16ec5b082cf05a2 0x24ec01081d709ea 0xc00f806d1186 0x2d2c47640218002))) (q (q (w 0x403688c30042 0x27c2010c01f0006 0xb24172840501a2 0x23fc4a4899f03a2) (w 0x93440d86d7006e 0x5ac08440538002 0x1240a5805585a2 0x2cf402984f516ca)) (q (w 0x24ec2dd824d1492 0x8600f80211266 0x2cf45ca82310145 0x114435e814b1492) (w 0x23b42dd881b049a 0x7e00f893b0042 0x6c37c812f05a9 0x9b40bc401b8526))))) (q (q (q (w 0xe4c55689cd0036 0x194430887210d1a 0x9040168001003e 0x19442ec80330c52) (w 0x3aa010c001003e 0x3c45089050666 0x36440ac82ec801f 0x3c0324053819e)) (q (w 0xd8c6d184e900a6 0x124021838b0df2 0x98462a8289002e 0x13d43288ca90e42) (w 0x14014400f806a 0x31540a480ef0222 0x28c002c1290276 0xd0417782130092))) (q (q (w 0x30fc08189a509ea 0x1942468aa504da 0x161437c8da309d2 0x1c8400b838b1632) (w 0xd400786511952 0x2f8c00d400f864e 0x1944390802d0726 0x238c12b82ba802f)) (q (w 0x30dc2a0401b9cf6 0xb41c982cd06ca 0x2a9461f813b0ebe 0x1a3400b826d0036) (w 0x7c010800f0c22 0x7c0010006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139654957236449),(1,139654957113526),(2,95043736220549200438650772061330057713906585834864644),(3,13825851550),(4,9335137999114458325082),(5,626470506330044370367256444978),(6,17046683768),(7,1144053408673554553),(8,33854018603831621241389086),(9,2576143350272859834463242905116722),(10,8523595823),(12,9335137992517119574123),(14,532371647621333657440020652073),(15,1144053409278337145),(17,342309858516942869),(18,544997684633870340),(19,1139534413333520474),(20,218257487716356),(21,633898146602645636570148307112),(23,76473450434696950452805815),(24,2576165635309519215055261321641988),(25,9335137998015349661883),(26,9335137998014946697306),(27,9335137992515777945690),(28,279807697548620133610335469572),(29,15436021862),(30,38387564223372722176458796),(31,314470925933329839538319974434),(32,38387342785857905052024836),(34,9335137992515979272282),(35,1270046982769172501),(36,745501),(37,4095605075810305138744),(38,15704457325),(39,990898583200088154),(40,1513257308988751944),(42,3615931161657016074268),(43,3431441215015337787410),(46,8523364149236147355831),(54,132506654793897),(55,59380540342290),(56,38387564232377724354101252),(59,13691617436),(60,1008923972798890075),(67,69824827506719),(69,279253966913708051),(72,1040454673654546582),(73,7379269652614107324503),(75,139103322062938),(81,1747438439814627332),(82,77380144848953015793066158),(88,6644080660),(89,1040449723973427353),(90,1769956437951479812),(92,1008924527454371992),(98,56627600457732),(99,279805581596250284101269159940),(102,50583038042137),(105,1144042963649429615),(109,963853891664805919),(112,220457316237342),(119,973059258737657649376161710084),(121,14362280022),(123,224855362748446),(128,1040449723704877209),(129,213860246470686),(130,1751970080948445230),(133,127007083389097),(134,70125999504837298370191513),(140,990902981246558298),(141,7315578957),(143,927844889882189994),(148,217708537167902),(157,215509513912350),(162,983041660207197352083364937732),(164,8120582189),(165,458787),(166,314470926191566252617507258372),(169,8121098285),(175,72846488553451071154380890),(176,12483231802),(180,4630814741),(181,310772565826306066),(182,1787965338231652356),(185,8707854109071897092165),(186,1139539909885001818),(189,1769950939722170372),(193,486447590541058127),(196,8855486621100778381479),(203,8892393622245230215258),(206,1765480879830581339),(212,129758144258138),(214,8892393622245230207066),(217,2089050),(219,1835128),(228,13422755912),(229,69826371108923),(231,252),(240,87044946678765206544547864),(244,15704457322),(245,48853997195389282196488357323022417966),(247,983045),(248,11275272232),(252,12416516248),(253,131957100642413),(257,216060678782980),(262,83570937266226),(271,109959216726119),(276,9372026982012915499135),(277,1144042963649429686),(278,486442639986982957),(282,15704457315),(285,1491001),(286,1053968765165699183),(291,105016045346968),(294,17046683705),(295,8523538511),(308,123157516632102),(310,8523571231),(317,139653010636863),(324,745549),(326,69825901379663),(327,129206509461594),(330,6577381435),(341,139103053652058),(343,1751970081485447198),(346,139103053258842),(347,123155503849529),(352,1040449724912951465),(363,3505286745255513014302),(378,8892371077858546016408),(382,1085494517078352041),(383,76471568695606915569041485),(391,307042983687591149205452980228),(394,23576045938027306682605586),(417,1747458785141817348),(426,59380540866588),(436,2515318406195041355172122556858372),(454,23576045938032805247467550),(470,1058448729051619482),(486,139650460467263),(500,100616455331999),(506,7449731145),(523,12027736546106405347394),(552,139650460008499),(562,69826169856062),(596,8523751471),(597,8523538463),(631,58830785044530),(672,8120655908),(706,139103322218668),(708,5369307206),(990,7248511044),(993,45084540559397),(1006,15034138707),(1032,139104396091548),(1084,129758144192675),(1193,15034024005),(1219,15033630741),(1221,17114833137),(1231,6577266724),(1243,69826572509246),(1244,34088820293674),(1259,8523489359),(1262,132506655056073),(1268,1884165),(1279,8523726903),(1298,7248560201),(1322,69826169856070),(1328,6577381426),(1331,6174728260),(1333,62129789829161),(1336,6308945942),(1337,7584145453),(1340,15033909299),(1342,4161232922),(1351,7248601129),(1362,8523669551),(1365,60480052453449),(1366,8523726907),(1379,62129655382057),(1388,12483739699),(1399,7382818854),(1420,1139539911093215405),(1422,1143997876692025394),(1435,8523595835),(1445,483369),(1458,58830784970802),(1473,1080990369439539311),(1482,3959881757),(1486,753683),(1495,5503524884),(1504,127008023060646),(1538,6308945990),(1542,698225990808482368784529850389),(1552,6577340471),(1556,123157517164638),(1564,51683221266458),(1567,69825901322319),(1578,671779),(1590,5503483929),(1591,123157517164566),(1606,7248355348),(1614,7248560169),(1620,129758144192687),(1627,47832917016605),(1630,17114833121),(1634,1153060608667254845),(1644,3758465044),(1652,495455339820146730),(1656,123709488029849),(1688,1049443179064270998),(1745,139101912670395),(1755,103914654646424),(1787,60480321019942),(1828,129758144192685),(1849,5503483933),(1856,1053968771675316318),(1905,914291204744372322),(1915,9445818456959310553289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2178986 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xb9a00bce490b09 0x5a41688569198a 0x17442e7806f06aa 0x11ac606401b8b72) (w 0x13ac01484b50ed6 0xf9c1f8850b1b46 0x267c2e986f911fe 0x52466c81d90b0a)) (q (w 0x16e400d830f04ca 0x24cc27a82890092 0x1b5c1a08033006a 0x194430887210d1a) (w 0x7c007824d1036 0x46c18740218002 0x33c4499890f0036 0x2c740a488c300da))) (q (q (w 0x11441b28b951696 0x1a3436b802111da 0x194430880030e42 0x3c000824d1036) (w 0x32740f8400f803e 0x6e11a804d00da 0x7e35e87c30ba9 0xa010ca250391)) (q (w 0x6e00780010036 0x3cc6788db70b65 0x72437c84e91556 0xdc0048045004e) (w 0x36a004c03b0e42 0x181408f813b021a 0x7c4120824302f6 0xb441f383f102d6)))) (q (q (q (w 0x7c5478ce90306 0x7a40f784ef18aa 0x3cc55581c909ea 0x204437a8155009a) (w 0x5cc30e4027846a 0x9c37c8da3003e 0x3cc55581c909d6 0x7a400c804d0e42)) (q (w 0x8200fc4f5046a 0x8f4004801f005e 0xc11a801b0076 0x40f48019009a) (w 0x25a004c00f001a 0x170411e804d1dc6 0x87a00fc1e90076 0x72c2c880f31dee))) (q (q (w 0x6c01d823d003e 0x134390800902c2 0x340f480010032 0xb340054009801e) (w 0x2e01981610726 0x1c8437c80a50125 0x32a401a800b0076 0x5a00cc0f30ca2)) (q (w 0x5e00080090ca2 0x34c418382230d69 0x36dc12383e9032a 0xbc678802b0b66) (w 0x1c8437c8da309d2 0x194400180170032 0x3c00680090016 0xa5407940178002))))) (q (q (q (q (w 0x660b0803b0b72 0xd9400c8cf10419 0x2c00b8161059a 0xc007800d0012) (w 0xf449040018002 0xc9c494892302a6 0xe00081fb0682 0x400182291251)) (q (w 0x2600081b68007 0x21c01840038006 0xc7440187dd1206 0x80c3bc81ea8017) (w 0x289404586b70d72 0x9a2006c43b191a 0x1a3c006400f8002 0x2f0420188f30b12))) (q (q (w 0x2c00781e50be6 0x23346148399063a 0x248c49486771006 0x324101400b8002) (w 0x364018a25175e 0x42c45b8051158d 0xc2006c00d11e6 0x42c60288b7065a)) (q (w 0xfdc1f88953082e 0x1eb400683431ce6 0x3dc09d81030f36 0x17643ee89030956) (w 0x3633b86751006 0x31b401180c900ad 0x16fc2de81630292 0x289464686b70d72)))) (q (q (q (w 0x862007c3f70f7a 0x22dc19682bf03ae 0x5e5e0810b03ca 0x100c2f981890bd5) (w 0x23cc007868f087e 0x2c006801712a6 0x2e00089231252 0x93c01c815502e9)) (q (w 0x200c4818079029a 0xe2c58c839d0952 0xb04479400d8e02 0x29ac00788b7002f) (w 0x94059889e801f 0xe64466800d001e 0xc005870104f6 0x449489231006))) (q (q (w 0xfc06880c48007 0xe741cc82d7018e 0xa3437f807114e6 0x52c2dc8aef136e) (w 0x248c48f8b830952 0x24a4001832713d2 0x782001c0090002 0x51465b80cf05be)) (q (w 0x1dbc1938a61059e 0x1a0415786fd0252 0x16643ee85bb1006 0x2600089030b36) (w 0xfc4068857914cd 0x40c3d78029028a 0xe6c17f80e10252 0x298416787010716)))))) (q (q (q (q (q (w 0x200c36b8009064e 0x166c2cc87dd0b76 0x2982004c0011206 0x240c2dd800914f2) (w 0x2600089210002 0x2cc44f8987021d 0xb5c0c2818d18de 0x2e28b867f0d02)) (q (w 0x1742c4801703f1 0x12dc4eb84c50166 0xe6c1cc82d7119a 0x2c380838b073a) (w 0x2ab2005c3270a2e 0x2c470827b0096 0x240008921064e 0xb5c2628a548017))) (q (q (w 0x247c232839d0736 0x248400485170016 0x18f411640098002 0x277421780b88017) (w 0x24417a80ff000e 0x3e470800d8166 0x2cc2b780cd113d 0x10400588e10146)) (q (w 0xa2427a85bb1006 0xadc08088b68017 0x2332005c00b065a 0x1bf4157800b1842) (w 0x16ec2c889030b2e 0x2ab4007400b89ea 0xc00589ff119a 0x42c889031242)))) (q (q (q (w 0x74186400b8012 0x7940de838b071a 0x2d946fb8465154a 0x247c069822b13fe) (w 0x248448184f50016 0x242ca85910b2e 0x41c0fc40098002 0x100c183831505fa)) (q (w 0x30141c580d7016e 0x1af4255870314e2 0x1f7448182ef0006 0xe4c007400b8002) (w 0x19fc340800b0e06 0x2461489210b76 0x2437f80010006 0x2600080091d02))) (q (q (w 0x2e28780471871 0x6dc00480011251 0x13d400540098002 0x65c15a804e8017) (w 0xc32881a910f2 0x26e4470400f8012 0x90400783cd15b2 0xc00486510c52)) (q (w 0xad408c400f8002 0x9540038077051e 0x368c1ad835f0752 0xaac0af4007875a) (w 0x1e32881ad000e 0x1c0c55683270095 0xc004800711c2 0x413d800f0002))))) (q (q (q (q (w 0xc004800f000e 0x40db80011252 0x1af42dc8012800f 0x233427a82cb0732) (w 0x24a411d86110d1a 0x1c00180090002 0x4ec07780a2801f 0x3448f8aa5020a)) (q (w 0x200c2ca85911206 0x12427a8c5504da 0x2774479400d8512 0x4412783f51206) (w 0x54308868d0bb2 0x142c1b440118dfe 0x2d400281d919b2 0x4448f8c3f033a))) (q (q (w 0x238400680150e06 0x9b440182ef0d1a 0xc9c144804909ea 0x29f42a68b36800b) (w 0x2a002c0050726 0x5b453c876b001a 0x5a41f881490a82 0x2e74287850d02d6)) (q (w 0x13d462a8049000a 0x2436b880304da 0x400780070006 0x40db80011252) (w 0xba2001ccbd0003 0x31542de80230162 0x1635c82890292 0x1462a80550d79)))) (q (w 0x13d449181530092 0x144c58000800b 0xc19380010366 0xe78003036e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1269 26)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3922,(R u1 Z6 1),(R u1 Z6 1)⟩,Z929,(R (R Z1745 u106 106) u114 114),Z2690⟩,⟨⟨(R u7 Z295 7),Z4006,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1093 70),Z1889,Z2821⟩,⟨⟨Z521,Z4123,Z521,Z521⟩,Z1356,(R u57 Z2081 57),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),Z1517,Z2363,Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3940,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z981,Z1775,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4026,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2897⟩,⟨⟨Z572,(R Z4142 u48 48),Z572,Z572⟩,Z1385,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304⟩,⟨Z739,Z1549,Z2472,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3964 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2764 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4046,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1186,(R u7 Z1973 7),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨Z610,Z4164,Z610,Z610⟩,Z1428,(R Z2272 u106 106),Z3351⟩,⟨(R Z814 u145 145),(R u32 Z1590 32),(R u57 Z2499 57),Z3811⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3982,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1053 u69 69),Z1847,(R Z2801 u114 114)⟩,⟨⟨Z484,(R Z4082 u48 48),Z484,Z484⟩,(R u26 Z1277 26),Z2043,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u6 Z650 6),(R (R Z1480 u89 89) u125 125),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3424⟩,⟨(R (R Z896 u90 90) u114 114),(R u65 Z1673 65),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z937,Z1751,(R Z2694 u114 114)⟩,⟨⟨(R u71 Z302 71),Z4010,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),(R Z1900 u69 69),Z2830⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),(R u42 Z2126 42),(R (R (R (R Z3258 u111 111) u119 119) u123 123) u125 125)⟩,⟨(R u7 Z701 7),(R (R Z1533 u90 90) u96 96),(R Z2377 u106 106),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3944,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,Z1783,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4030,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2905⟩,⟨⟨Z577,(R Z4146 u48 48),Z577,Z577⟩,(R u26 Z1390 26),(R (R Z2221 u111 111) u123 123),(R Z3315 u96 96)⟩,⟨Z769,Z1572,Z2478,Z3690⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,(R Z1027 u5 5),Z1830,Z2768⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4067,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R Z1213 u96 96),(R u7 Z1978 7),(R u122 Z3091 122)⟩,⟨Z618,(R (R Z1450 u61 61) u157 157),Z2277,Z3373⟩,⟨Z845,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u50 Z2548 50),Z3818⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3988,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1063 6),Z1851,Z2808⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2051,(R u122 Z3196 122)⟩,⟨(R u70 Z664 70),(R u32 Z1484 32),Z2329,Z3443⟩,⟨Z902,(R u42 Z1695 42),Z2630,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,Z1760,Z2700⟩,⟨⟨(R u71 Z310 71),Z4014,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u6 Z1914 6),Z2863⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4132 u48 48),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u32 (R u26 Z1376 26) 32),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R (R Z3263 u111 111) u119 119) u123 123) u125 125)⟩,⟨(R Z709 u143 143),(R u32 Z1537 32),Z2394,Z3550⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z994,Z1794,Z2753⟩,⟨⟨(R u1 Z373 1),Z4036,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u70 Z1950 70),(R Z2909 u119 119)⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1395,Z2256,Z3319⟩,⟨(R Z789 u96 96),Z1578,(R Z2484 u111 111),Z3749⟩⟩,⟨⟨⟨Z190,Z3974,Z190,Z190⟩,Z1035,Z1834,Z2781⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4072,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u57 (R u26 Z1226 26) 57),(R (R Z2005 u111 111) u119 119),Z3095⟩,⟨(R Z627 u69 69),(R (R Z1454 u61 61) u157 157),Z2289,Z3380⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3996,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),(R Z1874 u5 5),Z2812⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,Z1336,Z2061,Z3200⟩,⟨(R u70 Z673 70),Z1490,Z2337,Z3470⟩,⟨Z913,(R u50 (R u42 Z1701 42) 50),(R (R Z2645 u119 119) u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z973 u52 52) u148 148),Z1771,Z2712⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4020,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1120 7),(R u6 Z1921 6),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,(R u32 Z1380 32),Z2181,Z3295⟩,⟨(R u71 Z723 71),(R u32 Z1541 32),Z2399,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,Z1798,(R u50 Z2758 50)⟩,⟨⟨(R u1 Z383 1),Z4042,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1172 32),(R u7 Z1965 7),(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),Z4160,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2266,Z3323⟩,⟨(R u1 Z800 1),(R Z1583 u96 96),(R u57 (R u50 Z2490 50) 57),Z3754⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3978,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1043,Z1841,Z2788⟩,⟨⟨Z477,Z4076,Z477,Z477⟩,(R u57 Z1234 57),Z2023,Z3178⟩,⟨(R u6 Z642 6),(R (R Z1476 u89 89) u125 125),(R (R Z2301 u61 61) u173 173),Z3386⟩,⟨(R u50 (R u26 Z863 26) 50),(R u1 Z1653 1),Z2594,Z3896⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4000 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z1881,Z2817⟩,⟨⟨Z510,Z4109,Z510,Z510⟩,(R (R Z1347 u59 59) u155 155),(R u57 (R u42 Z2074 42) 57),(R Z3208 u125 125)⟩,⟨(R u70 Z679 70),(R u32 Z1496 32),(R Z2353 u48 48),Z3500⟩,⟨Z924,(R u50 (R u42 Z1710 42) 50),Z2680,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3923 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,Z931,Z1746,Z2691⟩,⟨⟨(R u7 Z296 7),Z4007,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),Z1890,Z2823⟩,⟨⟨Z522,(R Z4124 u48 48),Z522,Z522⟩,Z1365,(R u57 Z2083 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),(R (R Z1528 u90 90) u96 96),Z2365,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3941,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z982,Z1777,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4027,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2900⟩,⟨⟨Z574,(R Z4143 u48 48),Z574,Z574⟩,(R u32 (R u26 Z1386 26) 32),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3307⟩,⟨(R u32 Z745 32),Z1552,Z2473,Z3668⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,Z1008,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2765 50)⟩,⟨⟨Z421,Z4047,Z421,Z421⟩,Z1196,(R u7 Z1974 7),Z3052⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1433,(R Z2273 u106 106),Z3352⟩,⟨(R u65 Z824 65),(R u32 Z1592 32),(R u57 Z2502 57),Z3813⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3985,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1054 u69 69),Z1848,(R Z2804 u114 114)⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,(R u26 Z1286 26),Z2045,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u6 Z651 6),Z1481,(R (R Z2326 u111 111) u125 125),Z3425⟩,⟨(R (R Z897 u90 90) u114 114),(R u65 Z1679 65),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,Z939,Z1752,(R Z2695 u114 114)⟩,⟨⟨(R u71 Z303 71),Z4011,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R Z1901 u69 69),Z2832⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,(R Z1373 u123 123),(R u42 Z2135 42),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u7 Z703 7),Z1534,(R Z2380 u106 106),Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3945,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z987,Z1784,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4031,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),(R u70 Z1946 70),(R Z2906 u119 119)⟩,⟨⟨Z578,Z4153,Z578,Z578⟩,(R u26 Z1391 26),(R (R (R Z2222 u105 105) u111 111) u123 123),(R Z3316 u96 96)⟩,⟨Z772,Z1573,Z2481,Z3691⟩⟩,⟨⟨⟨Z187,Z3971,Z187,Z187⟩,(R Z1028 u5 5),Z1831,(R u50 Z2770 50)⟩,⟨⟨(R u26 Z433 26),Z4068,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 (R u26 Z1220 26) 57),(R u71 Z1988 71),(R u122 Z3092 122)⟩,⟨Z619,(R (R Z1451 u61 61) u157 157),Z2278,Z3375⟩,⟨(R u26 Z847 26),(R (R (R u32 Z1610 32) u64 64) u160 160),(R u50 Z2551 50),Z3820⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3991,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1065 6),Z1852,Z2809⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2054,(R u122 Z3197 122)⟩,⟨(R u70 Z667 70),(R u32 Z1485 32),(R u42 Z2334 42),Z3445⟩,⟨Z903,(R u50 Z1696 50),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,Z1763,Z2701⟩,⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u6 Z1915 6),Z2869⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4134,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u26 Z1377 26),(R (R (R u42 Z2142 42) u58 58) u170 170),Z3291⟩,⟨(R u71 Z714 71),(R u32 Z1538 32),Z2395,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,Z1795,(R u50 Z2754 50)⟩,⟨⟨(R u1 Z376 1),Z4038,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1158 u119 119),(R u70 Z1951 70),(R Z2910 u119 119)⟩,⟨⟨Z596,Z4157,Z596,Z596⟩,Z1409,Z2257,Z3320⟩,⟨Z792,Z1579,(R Z2485 u111 111),Z3750⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3975,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,Z1835,Z2782⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4073,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u57 Z1229 57),Z2011,Z3096⟩,⟨(R Z628 u69 69),Z1457,(R (R Z2297 u61 61) u173 173),Z3382⟩,⟨(R u26 Z856 26),Z1640,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3997,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1875 u5 5),Z2813⟩,⟨⟨Z504,(R Z4105 u48 48),Z504,Z504⟩,(R (R Z1344 u59 59) u155 155),(R u57 (R u42 Z2067 42) 57),(R u122 Z3201 122)⟩,⟨(R u70 Z674 70),(R u32 (R u26 Z1492 26) 32),Z2339,Z3471⟩,⟨Z916,(R u42 Z1704 42),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z975 u52 52) u148 148),Z1772,Z2713⟩,⟨⟨Z315,Z4022,Z315,Z315⟩,(R u7 Z1122 7),(R u6 Z1923 6),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z563,Z4138,Z563,Z563⟩,(R u32 Z1381 32),Z2188,Z3296⟩,⟨(R u71 Z726 71),(R u32 Z1543 32),Z2401,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,Z1799,(R u50 Z2759 50)⟩,⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1174 32),(R u7 Z1967 7),(R u57 Z2928 57)⟩,⟨⟨(R Z605 u5 5),Z4161,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1423 u90 90) u96 96),Z2267,Z3325⟩,⟨(R u1 Z804 1),(R Z1584 u96 96),(R u57 (R u50 Z2493 50) 57),Z3756⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3979,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1045,Z1842,Z2793⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R u57 Z1235 57),(R Z2033 u48 48),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z644 6),(R (R Z1477 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3388⟩,⟨Z872,(R u1 Z1655 1),Z2606,Z3897⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4003,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),Z1883,Z2818⟩,⟨⟨Z513,Z4110,Z513,Z513⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2076 57),Z3211⟩,⟨Z682,(R u32 Z1497 32),Z2357,Z3501⟩,⟨Z925,(R Z1742 u114 114),Z2681,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3924 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,Z933,Z1748,Z2692⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4008,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),Z1892,Z2824⟩,⟨⟨Z526,Z4126,Z526,Z526⟩,(R (R Z1370 u89 89) u123 123),(R u42 Z2122 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R (R Z1529 u90 90) u96 96),Z2369,Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3942,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z983,Z1778,Z2736⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4028,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2901⟩,⟨⟨Z575,(R Z4144 u48 48),Z575,Z575⟩,(R u32 (R u26 Z1387 26) 32),(R (R (R Z2219 u105 105) u111 111) u123 123),(R Z3312 u96 96)⟩,⟨(R u32 Z751 32),Z1553,Z2475,Z3670⟩⟩,⟨⟨⟨Z162,Z3968,Z162,Z162⟩,Z1019,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2766 50)⟩,⟨⟨(R u26 Z424 26),Z4063,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1202,(R u7 Z1976 7),(R u122 Z3089 122)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,Z1440,(R Z2275 u106 106),Z3353⟩,⟨(R u65 Z830 65),(R u32 Z1595 32),(R u57 Z2503 57),Z3816⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3986,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,Z1849,(R Z2805 u114 114)⟩,⟨⟨Z487,Z4085,Z487,Z487⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z2048,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u6 Z653 6),(R u32 (R u26 Z1482 26) 32),(R (R Z2327 u105 105) u125 125),Z3427⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z942,Z1754,(R Z2697 u114 114)⟩,⟨⟨(R u71 Z308 71),Z4012,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),Z1905,Z2859⟩,⟨⟨Z538,Z4130,Z538,Z538⟩,(R (R Z1374 u89 89) u123 123),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R u7 Z704 7),(R u32 Z1535 32),(R Z2381 u106 106),Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3946,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z990,Z1786,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z368,Z4033,Z368,Z368⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R Z2907 u119 119)⟩,⟨⟨Z579,Z4154,Z579,Z579⟩,(R u32 Z1393 32),Z2254,Z3317⟩,⟨Z778,Z1575,(R Z2482 u111 111),Z3696⟩⟩,⟨⟨⟨Z188,Z3972,Z188,Z188⟩,Z1032,Z1832,(R u50 Z2771 50)⟩,⟨⟨(R u42 Z434 42),(R Z4069 u48 48),(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 (R u26 Z1223 26) 57),(R u71 Z1991 71),(R u122 Z3093 122)⟩,⟨Z622,(R (R Z1452 u61 61) u157 157),Z2280,Z3376⟩,⟨(R u50 Z849 50),(R (R (R u32 Z1611 32) u64 64) u160 160),(R u50 Z2560 50),Z3823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3992,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1067 6),Z1866,Z2810⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2059,Z3198⟩,⟨(R u70 Z668 70),(R u26 Z1487 26),(R u42 Z2335 42),Z3446⟩,⟨Z905,(R u42 Z1698 42),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z957,Z1768,Z2704⟩,⟨⟨(R u71 Z312 71),Z4017,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4135,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u26 Z1378 26),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3292⟩,⟨(R u71 Z717 71),(R u32 Z1539 32),Z2396,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,Z1796,Z2755⟩,⟨⟨(R u1 Z379 1),Z4039,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,Z1952,Z2911⟩,⟨⟨Z599,Z4158,Z599,Z599⟩,Z1410,Z2258,Z3321⟩,⟨(R u1 Z795 1),(R Z1581 u96 96),(R Z2486 u111 111),Z3752⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3976,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,Z1837,Z2783⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4074,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u57 Z1231 57),Z2014,(R Z3103 u123 123)⟩,⟨Z633,Z1462,(R Z2298 u173 173),Z3384⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3998,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R Z1876 u5 5),Z2814⟩,⟨⟨Z506,Z4107,Z506,Z506⟩,(R (R Z1345 u59 59) u155 155),(R u57 (R u42 Z2070 42) 57),(R u122 Z3202 122)⟩,⟨(R u70 Z676 70),(R u32 (R u26 Z1493 26) 32),(R u42 Z2346 42),Z3472⟩,⟨Z919,(R u50 Z1705 50),Z2678,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z976 u52 52) u148 148),Z1773,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4023,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z569,Z4139,Z569,Z569⟩,(R u32 Z1382 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298⟩,⟨(R u71 Z729 71),(R u32 Z1544 32),(R Z2404 u48 48),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3962,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,Z1800,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1178 32),(R u7 Z1968 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z607,Z4162,Z607,Z607⟩,(R (R Z1424 u90 90) u96 96),Z2268,Z3327⟩,⟨(R u1 Z806 1),(R Z1585 u96 96),(R u57 (R u50 Z2496 50) 57),Z3757⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3980,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1048,Z1845,Z2794⟩,⟨⟨Z480,Z4080,Z480,Z480⟩,(R u26 Z1274 26),(R Z2035 u48 48),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z647 6),(R Z1478 u125 125),Z2311,Z3390⟩,⟨(R Z892 u90 90),(R Z1661 u161 161),Z2607,Z3898⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4004,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),Z1884,Z2819⟩,⟨⟨Z516,Z4111,Z516,Z516⟩,Z1353,(R u57 Z2078 57),Z3231⟩,⟨Z686,(R u26 Z1499 26),Z2358,Z3505⟩,⟨Z926,(R (R Z1743 u106 106) u114 114),Z2682,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3927,(R u1 Z17 1),(R u1 Z17 1)⟩,Z935,Z1749,Z2693⟩,⟨⟨(R u71 Z301 71),Z4009,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),Z1895,Z2829⟩,⟨⟨Z527,Z4127,Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),(R u42 Z2124 42),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u7 Z700 7),(R (R Z1530 u90 90) u96 96),Z2371,Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3943,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z984,Z1780,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4029,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2903⟩,⟨⟨Z576,(R Z4145 u48 48),Z576,Z576⟩,(R u32 (R u26 Z1388 26) 32),(R (R Z2220 u105 105) u123 123),(R Z3314 u96 96)⟩,⟨(R Z761 u48 48),Z1571,Z2477,Z3689⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,(R Z1025 u5 5),Z1828,Z2767⟩,⟨⟨(R u42 Z425 42),Z4065,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1210 u96 96),(R u7 Z1977 7),(R u122 Z3090 122)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,(R Z1449 u157 157),Z2276,Z3372⟩,⟨(R (R Z840 u89 89) u113 113),(R u32 Z1601 32),(R u50 Z2547 50),Z3817⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3987,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),Z1850,Z2807⟩,⟨⟨Z490,Z4086,Z490,Z490⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2049,(R u122 Z3195 122)⟩,⟨(R u70 Z661 70),(R u32 Z1483 32),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3441⟩,⟨Z900,Z1693,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,Z1757,(R Z2699 u114 114)⟩,⟨⟨(R u71 Z309 71),Z4013,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,(R u6 Z1912 6),Z2862⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4131,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1375,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R Z3261 u111 111) u119 119) u125 125)⟩,⟨(R u7 Z706 7),(R u32 Z1536 32),Z2393,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3950,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z992,Z1789,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4034,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R Z2908 u119 119)⟩,⟨⟨Z580,Z4155,Z580,Z580⟩,(R u32 Z1394 32),Z2255,Z3318⟩,⟨(R Z786 u96 96),Z1576,(R Z2483 u111 111),Z3746⟩⟩,⟨⟨⟨Z189,Z3973,Z189,Z189⟩,Z1034,Z1833,Z2777⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4071,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u57 (R u26 Z1225 26) 57),(R u71 Z1997 71),(R u122 Z3094 122)⟩,⟨Z625,(R (R Z1453 u61 61) u157 157),Z2283,Z3378⟩,⟨(R u26 Z850 26),(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3995,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),Z1869,Z2811⟩,⟨⟨Z500,Z4103,Z500,Z500⟩,Z1322,Z2060,Z3199⟩,⟨(R u70 Z670 70),(R u26 Z1488 26),(R u42 Z2336 42),Z3469⟩,⟨Z907,(R u50 Z1699 50),(R (R Z2644 u113 113) u123 123),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z1769,Z2707⟩,⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u6 Z1920 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z559,Z4136,Z559,Z559⟩,(R u26 Z1379 26),Z2170,Z3293⟩,⟨(R u71 Z720 71),(R u32 Z1540 32),Z2398,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3956,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,Z1797,Z2757⟩,⟨⟨(R u1 Z382 1),(R Z4040 u48 48),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1168 32),Z1958,(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),Z4159,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,Z2259,Z3322⟩,⟨(R u1 Z798 1),(R Z1582 u96 96),Z2487,Z3753⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3977,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,Z1839,Z2787⟩,⟨⟨Z474,Z4075,Z474,Z474⟩,(R u57 Z1232 57),Z2017,Z3158⟩,⟨(R u6 Z638 6),Z1468,(R (R Z2299 u61 61) u173 173),Z3385⟩,⟨(R u50 (R u26 Z860 26) 50),(R u1 Z1647 1),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3999 u48 48),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),Z1880,Z2815⟩,⟨⟨Z507,Z4108,Z507,Z507⟩,(R (R Z1346 u59 59) u155 155),(R u57 (R u42 Z2072 42) 57),(R u122 Z3203 122)⟩,⟨(R u70 Z677 70),(R u32 (R u26 Z1494 26) 32),(R u42 Z2348 42),Z3498⟩,⟨Z921,(R u50 (R u42 Z1707 42) 50),Z2679,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R (R Z977 u52 52) u148 148),Z1774,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4024 u48 48),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2896⟩,⟨⟨Z570,(R Z4141 u48 48),Z570,Z570⟩,Z1384,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3302⟩,⟨(R Z735 u111 111),Z1547,(R Z2406 u48 48),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3963 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2762⟩,⟨⟨(R u65 Z405 65),Z4045,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1181 32),(R u7 Z1971 7),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,(R (R Z1427 u90 90) u96 96),Z2269,Z3328⟩,⟨(R u1 Z811 1),(R u32 Z1589 32),(R u57 (R u50 Z2497 50) 57),Z3810⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3981,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1051 u69 69),Z1846,(R Z2800 u114 114)⟩,⟨⟨Z481,Z4081,Z481,Z481⟩,(R u26 Z1275 26),Z2042,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u6 Z648 6),(R (R Z1479 u89 89) u125 125),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3422⟩,⟨(R (R Z895 u90 90) u114 114),(R u65 Z1670 65),Z2613,Z3899⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4005,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1091 70),Z1886,Z2820⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,Z1354,(R u57 Z2080 57),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z688 7),Z1516,Z2359,Z3506⟩,⟨Z928,(R (R Z1744 u106 106) u114 114),Z2683,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
