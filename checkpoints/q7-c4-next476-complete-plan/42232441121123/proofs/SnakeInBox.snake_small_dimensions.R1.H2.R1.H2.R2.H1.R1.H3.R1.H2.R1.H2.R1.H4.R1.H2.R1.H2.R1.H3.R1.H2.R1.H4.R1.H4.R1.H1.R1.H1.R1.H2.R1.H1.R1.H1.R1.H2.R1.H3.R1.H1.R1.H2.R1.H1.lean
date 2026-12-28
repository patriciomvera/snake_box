import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2264998 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 2080894) (lf 141841429446674) (lf 141841429446674)) (lf 3288719403) (lf 14832738507) (lf 1851570)) (node (lf 118207768879251) (lf 855785096552431766) (lf 188022327492630) (lf 3178761)) (node (lf 8117414157133615939732) (lf 8523341883) (lf 139652608147614) (lf 3342661)) (node (lf 100617059377319) (lf 5302181955) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 1417373) (lf 131953878499386) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 14027448523) (lf 1153058409375531192)) (node (lf 119307280507029) (lf 136351858475176) (lf 977398781112287384) (lf 3178773)) (node (lf 1564831) (lf 860289795624386718) (lf 195720318058532) (lf 3375445)) (node (lf 128104984289417) (lf 1477224663142137864) (lf 7584210991) (lf 3375485))) (node (node (node (lf 3422773267) (lf 136353669906516) (lf 3422773267) (lf 3422773267)) (lf 131953275027628) (lf 12396716465226540220488) (lf 139104060407996)) (node (lf 50031738707987) (lf 105016045559963) (lf 68725718605909) (lf 3309863)) (node (lf 3422871587) (lf 1597507) (lf 1630363545496281162) (lf 3318163)) (node (lf 102815948431523) (lf 8560262138234951729288) (lf 140203773485263) (lf 100065759117336))) (node (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 1744981) (lf 141304291885296)) (node (lf 1946378261) (lf 8389107771) (lf 139103053717661) (lf 3473719)) (node (lf 94569275629730) (lf 5704884293) (lf 1062978719843958954) (lf 3424615)) (node (lf 4094009381) (lf 129207314800843) (lf 132507192107185) (lf 119858042454056)))) (node (node (node (node (lf 13020446866) (lf 117659958689846) (lf 13020446866) (lf 13020446866)) (lf 4228243495) (lf 15906513101) (lf 25233924152)) (node (lf 118209782145171) (lf 3825655833) (lf 14430036119) (lf 3195149)) (node (lf 4228128799) (lf 8523341871) (lf 193520221159456) (lf 3408201)) (node (lf 1384489) (lf 113812943986883) (lf 139104396091565) (lf 3506547))) (node (node (node (lf 148439304618014) (lf 116561655005256) (lf 148439304618014) (lf 148439304618014)) (lf 3288719401) (lf 1695947) (lf 208915598770236)) (node (lf 119309428007061) (lf 34638710399027) (lf 1558296054712647706) (lf 3375385)) (node (lf 270367) (lf 1144019320927797406) (lf 24025874470) (lf 3490133)) (node (lf 8560118005452542083208) (lf 114912455614601) (lf 7449960527) (lf 3473789))) (node (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 114912791199944) (lf 25636626494)) (node (lf 120407194837147) (lf 105015911276715) (lf 8389369941) (lf 3522857)) (node (lf 12013838499) (lf 13356277955) (lf 131407546245323) (lf 3473761)) (node (lf 129204361715875) (lf 58829979623499) (lf 1080995317913600174) (lf 117657945423896))) (node (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 121510599237829) (lf 3187075)) (node (lf 4093911069) (lf 8389107741) (lf 1135028616763637916) (lf 3391803)) (node (lf 1368103) (lf 117111747289283) (lf 68727060930667) (lf 3391851)) (node (lf 11879686315) (lf 1679437) (lf 141303419347121) (lf 138549740404776)))) (node (node (node (node (lf 145140367032329) (lf 136351656640566) (lf 145140367032329) (lf 145140367032329)) (lf 11879702699) (lf 8707854109071898132676) (lf 141303956185305)) (node (lf 963870386419859607) (lf 3825541145) (lf 119311441764505) (lf 3326221)) (node (lf 10551816850933027127318) (lf 69823216705567) (lf 193520221159456) (lf 3162443)) (node (lf 10920724719606218145828) (lf 117661570236615) (lf 1135037413930401964) (lf 3408249))) (node (node (node (lf 13825851550) (lf 131954818023496) (lf 13825851550) (lf 13825851550)) (lf 7583703085) (lf 1958095) (lf 1711436585126035516)) (node (lf 7969822186296669536392) (lf 94902964506261946789871642) (lf 14832853147) (lf 3162395)) (node (lf 270361) (lf 4228325409) (lf 132506789159081) (lf 3424599)) (node (lf 58827831877675) (lf 128107132035269) (lf 8523735119) (lf 3383707))) (node (node (node (lf 801725406134829203) (lf 139652339056726) (lf 801725406134829203) (lf 801725406134829203)) (lf 3959840787) (lf 6107603027) (lf 17249067199)) (node (lf 102815008776339) (lf 855787295844221098) (lf 68725718556701) (lf 3260715)) (node (lf 15235080355) (lf 15235342531) (lf 130307900137643) (lf 3375461)) (node (lf 1053937981860438178) (lf 12175256455500821782594) (lf 62129722499121) (lf 136349643374616))) (node (node (lf 47830836387863) (lf 105015777091735) (lf 120960776315076) (lf 3326211)) (node (lf 10537361557) (lf 103916332482716) (lf 14698602655) (lf 3350935)) (node (lf 3154452519) (lf 116561924366530) (lf 8389533805) (lf 3309935)) (node (lf 11879686309) (lf 5436448837) (lf 9445818464107210014896) (lf 1638472)))) (node (node (node (node (lf 13423149193) (lf 116560715481146) (lf 13423149193) (lf 13423149193)) (lf 11745452199) (lf 7449747535) (lf 140754200363224)) (node (lf 10330428900450345598996) (lf 136901614297257) (lf 136903762026697) (lf 3260687)) (node (lf 12819095707) (lf 140200551866543) (lf 7315431461) (lf 3178833)) (node (lf 101716705222823) (lf 44535120437257) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (lf 132503030849709) (lf 5436448841) (lf 140754468831452)) (node (lf 32437539397651) (lf 11584825526706189451290) (lf 6241869909) (lf 3522847)) (node (lf 2617548835) (lf 1441185969646010400) (lf 131957033337000) (lf 3359067)) (node (lf 10994736874783114616866) (lf 128106595131529) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 1243008891927830546) (lf 131957099724906) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12550824099) (lf 5839151171) (lf 141304359002353)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 121510733455517) (lf 3244337)) (node (lf 1351717) (lf 4899512387) (lf 129207851638955) (lf 3506533)) (node (lf 3020251173) (lf 120410282221763) (lf 1657386792527724592) (lf 102265856147496))) (node (node (lf 47832446984211) (lf 105015642742935) (lf 120960574849172) (lf 3482023)) (node (lf 14832378013) (lf 1564735) (lf 17114521759) (lf 3522881)) (node (lf 3691372583) (lf 4899528771) (lf 8389501005) (lf 3457393)) (node (lf 15906218149) (lf 7315497029) (lf 9445818463007429755056) (lf 1917034))))) (node (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 15906480331) (lf 2039929)) (node (lf 118208171548823) (lf 855784546461073558) (lf 1540278906820018198) (lf 3211529)) (node (lf 1302559) (lf 4228309039) (lf 139652339712158) (lf 3211591)) (node (lf 100617059360931) (lf 5839052867) (lf 139104127639757) (lf 3391859))) (node (node (node (lf 1679517) (lf 136351925076026) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 1712335) (lf 2072701)) (node (lf 119307280507017) (lf 136351858475160) (lf 1117012018962432152) (lf 3227925)) (node (lf 1318945) (lf 1144019321196298414) (lf 195720318058532) (lf 3391829)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 69826572574799) (lf 3391869))) (node (node (node (lf 82814444134824463330082835) (lf 138552693194836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 131953275027624) (lf 114912858317001) (lf 2089087)) (node (lf 10404224882845128286226) (lf 103916399648939) (lf 68725718605901) (lf 3375401)) (node (lf 3422904355) (lf 4765294659) (lf 1630363545496281130) (lf 3375457)) (node (lf 129204227498147) (lf 8560262142083443769480) (lf 140203773485231) (lf 102264782405656))) (node (node (node (lf 85772108734610) (lf 138554572243056) (lf 85772108734610) (lf 85772108734610)) (lf 34638307581975) (lf 1531274456545771588) (lf 141304291852528)) (node (lf 4093878299) (lf 68723570860077) (lf 1135028616763703500) (lf 3506487)) (node (lf 11275640994) (lf 11953868503918762827842) (lf 1071985919098699946) (lf 3457383)) (node (lf 7315234853) (lf 129207314768067) (lf 141303419363561) (lf 128654135607336)))) (node (node (node (node (lf 40134926082057) (lf 119858981978166) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 14832738501) (lf 25233924152)) (node (lf 118209782210711) (lf 8120639543) (lf 118761685827734) (lf 3244301)) (node (lf 2080595991) (lf 8523341855) (lf 23623073824) (lf 3424585)) (node (lf 26940786663461) (lf 118210990497987) (lf 1135039063399416012) (lf 3539315))) (node (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 7583703087) (lf 16040714443) (lf 208915598639164)) (node (lf 6789122479188201341064) (lf 34638710399019) (lf 1558296054712582170) (lf 3424537)) (node (lf 2214830105) (lf 4228358201) (lf 24025546790) (lf 3539285)) (node (lf 8560118009301034123400) (lf 119310502125705) (lf 7449960495) (lf 3506557))) (node (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 131955422773452) (lf 210015244632126)) (node (lf 102814874558611) (lf 105015911276699) (lf 6241820701) (lf 3162411)) (node (lf 15235063971) (lf 13624713411) (lf 131407546245291) (lf 3490145)) (node (lf 129205167055019) (lf 58829174300739) (lf 1144046262788145326) (lf 119856968712216))) (node (node (node (lf 30238247673875) (lf 139654889193596) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835849238) (lf 121510599237781) (lf 3195139)) (node (lf 6241394717) (lf 11658900734477227884572) (lf 1135028616360984732) (lf 3522875)) (node (lf 30239321546787) (lf 117111747322053) (lf 8389501035) (lf 3457387)) (node (lf 11611234469) (lf 5436448843) (lf 141303419314385) (lf 139649252048936)))) (node (node (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 1695823) (lf 141303956185273)) (node (lf 963870386419851410) (lf 8120639529) (lf 136903762043081) (lf 3162383)) (node (lf 12819112095) (lf 105015911309487) (lf 15772442819) (lf 3195211)) (node (lf 10920724719606218145800) (lf 117661570228418) (lf 1135039063399170220) (lf 3424633))) (node (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (lf 7583703081) (lf 1712209) (lf 141304224653533)) (node (lf 7969822190145161576584) (lf 11584834534455804051498) (lf 14698504347) (lf 3195163)) (node (lf 10805821596) (lf 4228259873) (lf 136904835670185) (lf 3473751)) (node (lf 58827831894059) (lf 114912455598217) (lf 8523735087) (lf 3408255))) (node (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 5704933443) (lf 17114718399)) (node (lf 120409073901723) (lf 855787295844221082) (lf 105181121517887267174711324) (lf 3326251)) (node (lf 12013887651) (lf 15235375299) (lf 131407411962059) (lf 3391845)) (node (lf 1053944578930204834) (lf 12175328513094859710530) (lf 1657386792662171728) (lf 138548666662936))) (node (node (lf 47832447000599) (lf 101717107859607) (lf 990910679573102740) (lf 3350935)) (node (lf 12684861595) (lf 138551150198956) (lf 17114554575) (lf 3375425)) (node (lf 3691323431) (lf 116561924391109) (lf 7584194637) (lf 3375473)) (node (lf 12685025453) (lf 6241787981) (lf 8892402629997261095088) (lf 1736788)))) (node (node (node (node (lf 368669) (lf 117660227125306) (lf 368669) (lf 368669)) (lf 12819226795) (lf 5302214727) (lf 140754200363192)) (node (lf 10330428900450345598984) (lf 136901614297241) (lf 119311307448473) (lf 3293455)) (node (lf 1302683) (lf 140200551866527) (lf 23891640388) (lf 3211601)) (node (lf 128105521160359) (lf 1477224663142154308) (lf 62129856929839) (lf 3539321))) (node (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 62127843418185) (lf 140754468831420)) (node (lf 50031738724379) (lf 11584834533905444192282) (lf 6241869901) (lf 3178789)) (node (lf 2885984291) (lf 1441185969645944864) (lf 136355079848104) (lf 3391835)) (node (lf 96218878664867) (lf 119311039013001) (lf 132507192090799) (lf 3539327))) (node (node (node (lf 1243039678521843730) (lf 136355146301546) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 12550824083) (lf 5839151123) (lf 141304358969585)) (node (lf 981886983818403986) (lf 1548349) (lf 139103053766861) (lf 3359031)) (node (lf 2751766563) (lf 5704818755) (lf 1071986469458690250) (lf 3539301)) (node (lf 7315234859) (lf 129206375243971) (lf 132507192107241) (lf 109962437656616))) (node (node (lf 47832447049751) (lf 855785096552530086) (lf 1761367) (lf 3514795)) (node (lf 12684861589) (lf 4228341815) (lf 139652608213198) (lf 3547567)) (node (lf 10846928735012546469922) (lf 47834058006599) (lf 8389500973) (lf 3482023)) (node (lf 15906349229) (lf 7315628109) (lf 679987) (lf 1966192))))) (node (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 14027432133) (lf 3080313)) (node (lf 118209782161559) (lf 1515577) (lf 188022327394326) (lf 3227913)) (node (lf 2214846491) (lf 4228309023) (lf 6241787937) (lf 3342663)) (node (lf 95668787273890) (lf 5839118407) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 1679533) (lf 138550948364346) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 16040730831) (lf 68726792364093)) (node (lf 101715094446217) (lf 136351858360472) (lf 1794139) (lf 3277077)) (node (lf 2214846493) (lf 1144019321196298398) (lf 7449665575) (lf 3424597)) (node (lf 8560118009301034123428) (lf 110514274869385) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 131953275011240) (lf 132505178595529) (lf 25636626542)) (node (lf 10404368998033204142098) (lf 103916399648923) (lf 68725718605853) (lf 3424553)) (node (lf 11208532131) (lf 5033730115) (lf 1630362445917274154) (lf 3408225)) (node (lf 129205167038635) (lf 8560262142083443753096) (lf 1144046262788374734) (lf 109961363914776))) (node (node (node (lf 116558702747794) (lf 139654083887216) (lf 116558702747794) (lf 116558702747794)) (lf 11437260579666835947558) (lf 1531274456545771540) (lf 141304157634800)) (node (lf 6241361947) (lf 68723570860061) (lf 995415378645057692) (lf 3522871)) (node (lf 11544076450) (lf 112713432342723) (lf 1941613) (lf 3539303)) (node (lf 7315365933) (lf 981897982156300482) (lf 141303419347177) (lf 131952670539816)))) (node (node (node (node (lf 145138219417609) (lf 128655075131446) (lf 145138219417609) (lf 145138219417609)) (lf 7449600047) (lf 15906480325) (lf 25233924152)) (node (lf 819742003801809042) (lf 31339772715033) (lf 119311441764553) (lf 3260685)) (node (lf 4228112411) (lf 69823216705591) (lf 193520221159456) (lf 3457353)) (node (lf 31338833174565) (lf 118211393167559) (lf 1135039063399415980) (lf 3252619))) (node (node (node (lf 1695903) (lf 119860189937736) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 1695943) (lf 1711436585126035516)) (node (lf 7969714099905612644488) (lf 33539064487963) (lf 1558295504352788506) (lf 3490073)) (node (lf 2214830105) (lf 4228358193) (lf 136905372803273) (lf 3359063)) (node (lf 8560118009301034107016) (lf 128106595147913) (lf 69826438324303) (lf 3539325))) (node (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 131955422773448) (lf 210015244632126)) (node (lf 120407060603027) (lf 105015911211163) (lf 8389369933) (lf 3195179)) (node (lf 11476983971) (lf 15235326147) (lf 130307900334283) (lf 3514795)) (node (lf 129205167022243) (lf 58829979639883) (lf 1974385) (lf 128653061865496))) (node (node (lf 47830433718291) (lf 11437260579116744491030) (lf 119311307415701) (lf 3219847)) (node (lf 4093878293) (lf 139100906021037) (lf 14698602703) (lf 3277117)) (node (lf 2751782947) (lf 112163609419970) (lf 7315742797) (lf 3211631)) (node (lf 12684992683) (lf 5167996997) (lf 141303419314353) (lf 1490998)))) (node (node (node (node (lf 11275534473) (lf 139650191573046) (lf 11275534473) (lf 11275534473)) (lf 12819243183) (lf 5436465227) (lf 141303956054201)) (node (lf 1253401) (lf 8120639513) (lf 119311441666201) (lf 3211535)) (node (lf 1319071) (lf 105015911309471) (lf 15772442787) (lf 3244363)) (node (lf 10920724719606218129416) (lf 1646665) (lf 1957999) (lf 3449251))) (node (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126824) (lf 5436465225) (lf 141304224653501)) (node (lf 7969822190145161560200) (lf 11584834534455804051482) (lf 120960977551514) (lf 3277083)) (node (lf 10805821592) (lf 4094107681) (lf 136355549880520) (lf 3490135)) (node (lf 58827831861283) (lf 128107668906181) (lf 110621361578709332567638062) (lf 3441023))) (node (node (node (lf 46731190509587) (lf 136354072559706) (lf 46731190509587) (lf 46731190509587)) (lf 12282388643) (lf 5704933395) (lf 140754603065534)) (node (lf 120409073868947) (lf 855787295844155546) (lf 121510733455565) (lf 3457325)) (node (lf 15235113123) (lf 1017924579749298371) (lf 131407411962027) (lf 3424613)) (node (lf 1417261) (lf 120410416455883) (lf 1657386792662171696) (lf 1376296))) (node (node (lf 30238650327059) (lf 105015642841239) (lf 120960776315028) (lf 3416479)) (node (lf 14832345243) (lf 138551150198940) (lf 17114554527) (lf 3440961)) (node (lf 3154436131) (lf 1630279) (lf 7584194605) (lf 3408241)) (node (lf 15906250925) (lf 7315529805) (lf 9445818464107209818288) (lf 1753174)))) (node (node (node (node (lf 630829) (lf 119859250413626) (lf 630829) (lf 630829)) (lf 16040452267) (lf 7449731147) (lf 140754200232120)) (node (lf 10330428900450345582600) (lf 136901614182553) (lf 136903762026649) (lf 3326223)) (node (lf 12819095703) (lf 140200551833775) (lf 23891640356) (lf 3244369)) (node (lf 128104447402121) (lf 1477220814650114056) (lf 8523751535) (lf 3187075))) (node (node (node (lf 3422740499) (lf 128657088397396) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 7583965261) (lf 140754468700348)) (node (lf 32437673615379) (lf 105016045559987) (lf 8389369947) (lf 3309861)) (node (lf 3422855203) (lf 1441185969377509408) (lf 1925227) (lf 3440987)) (node (lf 102816082665643) (lf 7969930299079227113608) (lf 140203907735759) (lf 92369177608216))) (node (node (node (lf 117108257235091) (lf 138554169589866) (lf 117108257235091) (lf 117108257235091)) (lf 837769598262853778) (lf 6107586627) (lf 141304224751857)) (node (lf 1286173) (lf 4094124077) (lf 139103053766813) (lf 3408183)) (node (lf 3020234789) (lf 5167980613) (lf 1071986469458690218) (lf 3359079)) (node (lf 3288703013) (lf 129207314784459) (lf 141303419363565) (lf 116559507521576))) (node (node (lf 10256632915856673923090) (lf 855785096552530070) (lf 47834326425623) (lf 3547567)) (node (lf 14832345237) (lf 4228341807) (lf 119861130412190) (lf 3178821)) (node (lf 96218610196643) (lf 5302198343) (lf 139104396091627) (lf 3506545)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 24830951474) (lf 2031736))))) (node (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 14832771277) (lf 25233924152)) (node (lf 100615985488019) (lf 3825655849) (lf 14564384919) (lf 3178765)) (node (lf 2214846487) (lf 8523341879) (lf 23623073872) (lf 3375433)) (node (lf 100067236438178) (lf 12027664488512367419458) (lf 139104396091597) (lf 3473779))) (node (node (node (lf 13691617436) (lf 139650460008506) (lf 13691617436) (lf 13691617436)) (lf 1450033) (lf 13893198023) (lf 208915598770268)) (node (lf 119307280490633) (lf 1531963) (lf 1558296054712647754) (lf 3277079)) (node (lf 2214846489) (lf 1144019321196232862) (lf 24025874502) (lf 3473749)) (node (lf 8560081976655523119240) (lf 119311039013063) (lf 8523735147) (lf 3441021))) (node (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 132505178579145) (lf 210015244632126)) (node (lf 102815008792731) (lf 103916399583387) (lf 6241820749) (lf 3457321)) (node (lf 11476967587) (lf 5033746499) (lf 131407546245347) (lf 3440993)) (node (lf 102816082649251) (lf 1663051) (lf 1144046262788374702) (lf 116558433779736))) (node (node (node (lf 116558702772373) (lf 138555109113976) (lf 116558702772373) (lf 116558702772373)) (lf 11437260579666835947542) (lf 1531270608053633044) (lf 3162371)) (node (lf 2214830101) (lf 8389107757) (lf 1135028616763703452) (lf 3359035)) (node (lf 11544101029) (lf 117111478853827) (lf 7584194667) (lf 3359083)) (node (lf 90673421238059478307651620) (lf 1053955576194228418) (lf 132507057856721) (lf 136350717116456)))) (node (node (node (node (lf 145140366901257) (lf 131953610063926) (lf 145140366901257) (lf 145140366901257)) (lf 91277957943850287122169894) (lf 15906611405) (lf 25233924152)) (node (lf 963857191877664914) (lf 66524279136297) (lf 136903762043093) (lf 3293453)) (node (lf 4228112407) (lf 69823216705583) (lf 23622975520) (lf 3490121)) (node (lf 22542605918217) (lf 113263121064130) (lf 1080994218401956012) (lf 3375481))) (node (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (lf 62125695672361) (lf 16040714439) (lf 1711436585126035516)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 14832853195) (lf 3522841)) (node (lf 270365) (lf 4228358177) (lf 136905372803241) (lf 3408215)) (node (lf 1400875) (lf 119311039013061) (lf 69826438324271) (lf 3359103))) (node (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 5839167571) (lf 17249067247)) (node (lf 120409073885339) (lf 102816351084699) (lf 8389369885) (lf 3244331)) (node (lf 12013854883) (lf 13624729795) (lf 130307900334251) (lf 3539297)) (node (lf 837765199746654370) (lf 58829979607107) (lf 62129856716849) (lf 131951596797976))) (node (node (lf 30238650343447) (lf 101717107957911) (lf 121510330671253) (lf 3227907)) (node (lf 6241624093) (lf 139100906021021) (lf 17114554583) (lf 3309885)) (node (lf 30239724216359) (lf 116561655931074) (lf 7315742765) (lf 3285391)) (node (lf 15906218155) (lf 6241755211) (lf 9445818464107210014928) (lf 1523770)))) (node (node (node (node (lf 13423018121) (lf 109963645616186) (lf 13423018121) (lf 13423018121)) (lf 16040468655) (lf 5436465223) (lf 136904835801273)) (node (lf 10330320810210796666888) (lf 101717107875993) (lf 136903762043033) (lf 3244303)) (node (lf 10671579287) (lf 140200551866551) (lf 128658095751330) (lf 3342667)) (node (lf 128104447402149) (lf 44535120453701) (lf 7584211051) (lf 3473785))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 7583965263) (lf 141304224522429)) (node (lf 1269787) (lf 11584834534455803985946) (lf 1810525) (lf 3490079)) (node (lf 1335331) (lf 1441185969646010416) (lf 136355549880488) (lf 3539287)) (node (lf 10994520702001000833058) (lf 119310502109321) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 46731190542357) (lf 138553095848026) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 6107619411) (lf 141304359002361)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 139103053766869) (lf 3457327)) (node (lf 8338730055520019054755) (lf 1613893) (lf 131407411765419) (lf 3457381)) (node (lf 3288703019) (lf 129206509478091) (lf 1657386792661942320) (lf 100066832859176))) (node (node (lf 47830836371475) (lf 100617327796375) (lf 118761551593620) (lf 3449251)) (node (lf 10805813397) (lf 138551150084252) (lf 17114521807) (lf 3506497)) (node (lf 3691307043) (lf 47833655337027) (lf 68727060930605) (lf 3441009)) (node (lf 12684992677) (lf 6241755205) (lf 9445818464106941382832) (lf 1785946)))) (node (node (node (node (lf 147339658756124) (lf 128655343566906) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 7449731143) (lf 136904768684216)) (node (lf 101715094462613) (lf 101717040758936) (lf 136903761928345) (lf 3391763)) (node (lf 1302679) (lf 140200551833759) (lf 23891312676) (lf 3342673)) (node (lf 128104447385737) (lf 1477224663142154248) (lf 7584211023) (lf 3219847))) (node (node (node (lf 5570224147) (lf 131955623329876) (lf 5570224147) (lf 5570224147)) (lf 97318457409704) (lf 7583965257) (lf 1153060608667254972)) (node (lf 50031738740763) (lf 105016045559979) (lf 6241869853) (lf 3162407)) (node (lf 2886000675) (lf 1441184869865881632) (lf 61030211084363) (lf 3178845)) (node (lf 129204361732267) (lf 8560226109437932765320) (lf 140203907735727) (lf 1245208))) (node (node (node (lf 117108525670547) (lf 139653681234026) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 6107586579) (lf 141304291885304)) (node (lf 2214830107) (lf 4094124061) (lf 139103053717709) (lf 3424567)) (node (lf 1315075283132653602) (lf 5704851525) (lf 1071986469458493610) (lf 3408231)) (node (lf 7315267629) (lf 129206509461699) (lf 132507192107217) (lf 117659019165736))) (node (node (lf 100615582834835) (lf 828762948696850582) (lf 188022327492678) (lf 3383707)) (node (lf 14832607389) (lf 4228341791) (lf 139652608213150) (lf 3227973)) (node (lf 100616656707747) (lf 5839069255) (lf 132507057873101) (lf 3539313)) (node (lf 1433647) (lf 13758980293) (lf 1859763) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb2436c0f1004d 0xa2c306486f8516 0x21c6042848a8c1b 0x21ce1a6834b0ab5) (w 0x181c3c087b10f1d 0x19dc3d348758bfa 0xa243cc62710ef 0x1e7c34a487b8d2a)) (q (w 0x21f600080290cd6 0x191a43fc17702f2 0x160c0134881861a 0x1d7429345838b0a) (w 0x22163ce87189107 0x221e33f878f0c09 0x1b6a442c8850d25 0x222e3c788898f62))) (q (q (w 0x7c333879d0d0d 0xf8c2b0488d8002 0x199c000488f8a26 0x22462cb85288ccf) (w 0x19b600f866d0d11 0xf7401346898d2a 0x7ec20180268d2b 0x160a449c55d0ac6)) (q (w 0x136c013489585de 0x220e33f8882912f 0x2266396867f0e41 0x99a44dc17304c9) (w 0x19e43ab489d80e6 0xb4a450c51b113f 0x3fc16948a38242 0x229e3bd8762914b)))) (q (q (q (w 0x1e443f48a98dc2 0x1e943c848ab80f6 0xc6401848ad8ea6 0x6f416a48af8636) (w 0x22ce20186389163 0x6443ae87b10d85 0x22d620184b48d87 0x1d9a45bc2230061)) (q (w 0x15ac2a047678f62 0x22ee2b385429173 0x22da45ec1cd0ac5 0x8040db48bf885e) (w 0x22ce20088b29183 0x1582461c4510bf9 0x3fc2748401081e 0x231e1af851e918b))) (q (q (w 0x1b42464c7b10eb9 0x122a368c6b50ede 0xe1423f48cb891a 0x1ed2467c457119b) (w 0x234e39888d18f2a 0x183a387c67b0e1d 0x235e33f88d58f1e 0x149a373c67f0dcd)) (q (w 0x12f431548d986fa 0x1e4c3ca877691b7 0x237e464878e91bb 0x1e3c470c7b10f5d) (w 0x23963d2872291c7 0x1dec39347098e12 0x19ec39447578eae 0x1ca647186088cf7))))) (q (q (q (q (w 0x13e4473c5bf0061 0x23ae3c8860891d3 0x1872476c6750ebd 0x123c30f48ef891e) (w 0x23ce3d287a291e3 0x183c31588f58f22 0x19e633c86c691ef 0x1752363c2e10c55)) (q (w 0x23e63d7867f0ee6 0x192247dc25304f9 0x192247ec67f0f5e 0x23fe30488e391c6) (w 0x1aca480c5710a39 0xb6c31e46b38f3e 0xca2481c339096e 0x1e7435849058242))) (q (q (w 0x241e33b87928d63 0x1b6c484c7b10de5 0x24361b584709217 0x191a487c52d0c31) (w 0x1d34356491191a2 0x244e2c480268d5b 0x191248ac7a50ea5 0x106432249178e52)) (q (w 0x246e33b87469233 0x195248ec21f0061 0x23843a148e991d2 0x1eba490c645123f) (w 0xc5c1694923910e 0x1674294492584a6 0x24a62ce8526924f 0x1d42489c5871225)))) (q (q (q (w 0x1e54362492b91c2 0x24b62d886448d8b 0x14aa364c67d0d91 0x235646a867f0eba) (w 0xe3a497c0d505b1 0x1e943a249318692 0x17fc2ae49338e46 0x1d743d88706926b)) (q (w 0x24e621f850e926f 0x19ce01486730d39 0x149a34ec2e10569 0x14bc330493b86fe) (w 0x24fe4648750927b 0x1cc24a0c7b10e59 0x234c23f47318f2a 0xdfc4a2c6491287))) (q (q (w 0x25261838648928f 0x1e824a5c4970c3d 0x253e313894d91c2 0x19224a8c8e50f21) (w 0x1e5c3024953861a 0x1c363bd870c92ab 0x18124abc9230c91 0x256e33a89598f22)) (q (w 0x1812233c4670e46 0x1244245495d915a 0x225e26e889692bf 0xf924b0c40b06e1) (w 0x138448949639166 0xbca4b2c63d0c76 0xdc2179c2f50042 0x1c4217ac34b07fe)))))) (q (q (q (q (q (w 0xf2444647118f3a 0x2ec0608967879e 0x6c40da84a9094e 0x146c3ab846292d3) (w 0x256c3d1475786be 0x146c43c875492b7 0x11924b6c35f12d7 0x189a4b7c7990cf6)) (q (w 0xdfc23f49718ad6 0x199e334866692e7 0xb42334c357077d 0x257428d497585f2) (w 0x25e61af851a92ef 0x7a4bdc8790f25 0x221c3ae46878d0e 0x4a4182833c910f))) (q (q (w 0x174c441877292fb 0xcfa4bfc37f087e 0x120a4c0c1e103ba 0x77419b498380e6) (w 0x1a24014498583c2 0x19ae3cf866a8d13 0x17f24c3c5670a35 0x197431c49898492)) (q (w 0x26362b586289317 0x1aa636d87b10d51 0x263e2b683610a35 0x189a4c8c1730a55) (w 0x26562b589938992 0x1cc4cbc2fb04cd 0x266e22c86669333 0x26761ac83770739)))) (q (q (q (w 0x14a24cfc35d0a35 0x10fc2ec49a18b4e 0x269621f85d29347 0x175243bc8770ea9) (w 0x92413349a78316 0x26ae43b898c9353 0x149a4d6c5990c89 0x26c61bf89af8b4e)) (q (w 0x180233ec67d0df1 0x196431c46f98a2e 0x26d609883389367 0x196431d49b78602) (w 0x26ee18086489373 0x1e4433a87530a39 0x4c449c47538c12 0x21d62278874937b))) (q (q (w 0x11924dfc95d0a39 0x257446349c1889e 0x270e14c827e92bb 0xefa4e2c2f90c91) (w 0x165429349c786ea 0x272e0a586009393 0x118a4e6c43f0a0d 0xd7c23149cf889e)) (q (w 0x274e11985d493a3 0x12024eac35307c9 0x25043c749d780e6 0x276e098850a93b3) (w 0x277639186750e8a 0x1cb433f87430a15 0x1cc098848113bf 0x278e119819293c3))))) (q (q (q (q (w 0x142c3c9c91b0f25 0xa5448dc1310c12 0x11fc44c846293cb 0x2266227837f06be) (w 0x279e39787a50f05 0x27a600180050a2d 0x1e0633f87810bf9 0x27ae39a874d0dc5)) (q (w 0x2ca4f6c1770a51 0x1ebc4a449ef810a 0x25bc305467f8cfe 0x1ee433d846292df) (w 0x27ce3ca876093e3 0x1e5436f49f58f6a 0x1e0a4fbc7b50dbf 0x5cc2fe852911da))) (q (q (w 0x27e60b9852891db 0x1e4e4e687930c09 0x18144fdc67f0f1d 0x27fe2b2851a93fb) (w 0x1c8e33a872313a1 0x1d8433b87b50c89 0x28062ce86448cef 0xb62501c9230c89)) (q (w 0x27a43004a058aaa 0x2826197850a940f 0x1952505c08512bd 0x14a417c8a0d8b2a) (w 0x1b6e36d875d04ca 0x18ea4e4c3751391 0x22f2507c2db0aca 0x165c29348bd8a2a)))) (q (q (q (w 0x284e14d80b29423 0x18ac50ac8f30e89 0x16745014a178a16 0x286e4bd86069433) (w 0x189c50ec94d0c89 0x28864a6862a943f 0x1dca511c5cb0ab5 0x1ebe3d78a258f62)) (q (w 0x15c44bd4a278ba6 0x1e8c313497b8c0e 0x25043a146758cea 0x28ae2b8851a9453) (w 0x1d2a516c5690c4d 0x169c501474b8e9a 0x28c648f850a945f 0x1924198c3310c1d))) (q (q (w 0x4c42884a338a16 0x1d8c2934a35887e 0x11fc39987638ef6 0xa251cc37f146f) (w 0x22ac13246978d2e 0x283c19b4a3b84ce 0x18143918790941f 0x18144a884628e47)) (q (w 0xdfc21f839a92a3 0x1de63bd8778947b 0x26b251fc7b70bae 0x24a2513c599144e) (w 0x27d43244a418cee 0x23443c24a439252 0x1802468c5fd0c8a 0x235c3ae4a4584ba))))))) (q (q (q (q (q (q (w 0x291e453873291af 0x35a524c04b05a5 0x156416c4a4b809e 0x9de13b8600949b) (w 0x142a372c6fb0dc9 0x1e543854a4f81d2 0x1d8e3b187b68e17 0x1912355c7950d55)) (q (w 0x294639a874d0f72 0x18023aac7950ea9 0x19d43ba4a5384a6 0x21e439246758ba6) (w 0x1e54392487988c6 0x295611985d88e4b 0x147252bc1690a55 0x1dbc3534a5982b2))) (q (q (w 0x1f6014807d0d32 0x3ec23a848f0ff9 0x1fcc3fa89130d4f 0x11fa52dc9b30c7a) (w 0x244a52ec5fd13ce 0x24fc28d4a5f81f6 0xd2c1f3493f8a4e 0x2286450878694c3)) (q (w 0x275a349c79d0d25 0x12d24c4c98913ce 0x1c52249e781e6 0x18e2532c00514c7) (w 0x179e2f38449080e 0x22861af88a11185 0x1f72533c48f08e9 0x1f863ed87e11142)))) (q (q (q (w 0x17c42fb85870891 0x3fc0f982f09143 0x243a534c6390bf2 0x11444e8490f8926) (w 0x16fc18c865493a3 0x29b614f861a94d7 0x13dc537c4f90061 0x146c1af882c94e3)) (q (w 0xe5c28348c39186 0x3fc4b287f294e7 0x1e0c4618a5b1226 0x1b743d887a50ea2) (w 0x180c23d82650db6 0x17d42b282f909de 0x13dc48788a10bce 0x29c410a85bf0cb6))) (q (q (w 0x1a9a36dc28702e6 0x1f84489896501fe 0x1e0c2fe46a78aca 0x92436d86a68f07) (w 0x22842f385f50c06 0x13bc53885bf042a 0x1fbc32d890f09ee 0xc743f684f7115e)) (q (w 0x854450852f14e2 0x196c4878a710b7e 0x13dc32d88e909ee 0x1a9e17d82648bcf) (w 0x1f8614386db8492 0x207a450c4090891 0x15a42e948c385c2 0x1862474c43f0b2e))))) (q (q (q (q (w 0x4841934a5b8cb6 0x29de08a813294eb 0xeb42454a7981ee 0xa6c0428a790166) (w 0x8c01282f094f3 0x29f625c89e494f7 0x29fe27084df004d 0x1d8245fc315117d)) (q (w 0x293c31547619222 0x24463d38747099e 0xdfc30289d90909 0xce4484872c949f) (w 0x1cb6144813113ae 0xc8e192802b0645 0xc9601180210b1d 0x162e2c580250b19))) (q (q (w 0x163601486930d01 0xb6416880f31125 0x242622b883a9127 0x174c3aeca250eb9) (w 0x292612d8a48944b 0xb42540c38b0915 0x71416a4a83839a 0x22164428028950b)) (q (w 0x169c3224a878882 0x1e943d186289513 0x2a2e4a686288f47 0x2ca546c4bd0c4d) (w 0x1762547c013093e 0x5341684a918a0a 0x51c0b24a93829e 0x11c0788064952b)))) (q (q (q (w 0x14cc24f8620952f 0x2a662b3883c8c43 0xb4254dc5fb13ad 0x1e3437f4a9d8396) (w 0x24d649a82d08dff 0x1cba335c66b0001 0x12f441d4a9f91e6 0x7c3a0868e9077)) (q (w 0x2a860f781d08d1f 0xb42349c6930051 0x16040134aa3838a 0x46c1694aa58afe) (w 0x1e8e3d18790954f 0x18223b4c7a50ed1 0x1dec3b547a38f46 0x17c421285f88ed7))) (q (q (w 0x10c421185f69553 0x2ab63d786469557 0xbda557c7b50c91 0x3fc2758ab1804a) (w 0x2ad60f482409567 0x2302530c3ff14c1 0x7ac54a48c183ae 0x2a3e14e8a8e952b)) (q (w 0x24ea310c29d0c41 0x13c5034ab78b2e 0x19be3378000940f 0x7a000c6710001) (w 0x1a2c00f46718d1a 0x7e348801e8d17 0xa2346c6990051 0x1a7c02140298d36)))))) (q (q (q (q (q (w 0x1a4635b81108087 0x79a088c6b90221 0x1b5c10741e78daa 0x1a663c385fc841f) (w 0x17f234dc7850bf9 0x1e2c2fe469f8f12 0x79e3bd81e68bfb 0x1cd2107c77b041d)) (q (w 0x1d3434846b78e9a 0x1abe37d86ae8d23 0x44235cc6fb0dd5 0x1ec439c41118df6) (w 0x1b5e3d286e88dab 0x10a374c7a50e75 0x1e943c140438f4a 0x1a6e3ca869a8dd7))) (q (q (w 0x1b2a35fc79d0d7d 0x1e7c36646cb8f3a 0x1bee3cf87128d9b 0x1a8a342c78d0d09) (w 0x1e3433746a38f1a 0x19c63b786708cdf 0xa2346c76f0d19 0x1bc436940298e82)) (q (w 0x637880008da7 0x2ad200fc6f1003d 0x57428e46f18422 0x64c4eb800e8e27) (w 0xcda39ac28702e6 0xa1c0b982651216 0x58239cc24905f6 0xa4419f416183d6)))) (q (q (q (w 0x7bc2b141eb8262 0xf8c1aa473b8ab6 0x95412b80088e83 0x2c41d284768e9b) (w 0x187c0428a791196 0xdb423843a58936 0x1dbe1f183dd095e 0x12bc26c873b004d)) (q (w 0x1efc14d87ec8ef7 0x51e0a381608f07 0x5862ad873b0b25 0x14ac23ec47d04d1) (w 0x35a3c2c1730dd6 0xda40b047878046 0x22413e41618696 0x1dee26a877a8f13))) (q (q (w 0x1e2e23b80fd08e1 0x1e363c584e908e1 0x144c3cac5150011 0x1f2c039880a8f3b) (w 0xa4414387c08f3f 0x1f5c14487bc8f4b 0x47c04947a58f4a 0x1f2e08f808e8f63)) (q (w 0x156a3ebc5130c01 0x13ea405c5e30bca 0x140a27dc4ff005a 0x10c42e584ff8056) (w 0x2ad601585ca94f3 0x216255cc4310a02 0x200a55dc5710ad6 0xb844c64abd9292))))) (q (q (q (q (w 0x2b062b5851a957f 0x1502561c11b01ad 0x15ac42f4ac58b2e 0x2af2564c51b158f) (w 0x10b41c94abd9376 0x1f3c52a87bc9597 0x1136211844c8f7b 0x73a566c11f0121)) (q (w 0xbc21485630e76 0x2b46552855a959f 0x2b4e0e68aa50ab9 0x203256ac11b01b1) (w 0x1cc2424ad78ad6 0xebc1da85f295b3 0x207c17d82b4875f 0x10f421b868895b7))) (q (q (w 0x224e0e6889295bb 0x2b7e00483510915 0x2b86211842d0785 0x157a42ac4bd10a9) (w 0x9241324ae3837e 0x1f5414787ec95cb 0x1f52574c60715cf 0x115c2404aeb8526)) (q (w 0x21ec37d83d295db 0x131c1b0846295df 0x2bce37587b295e3 0x150a57ac29b0c35) (w 0x2bde36a876712d2 0x187239cc2330e71 0x205257cc29b093e 0x3044464afb85f6)))) (q (q (q (w 0x2bfe14d861c95fb 0x2a4419d4b01893a 0x15942be87fb0466 0x12dc31e863905b6) (w 0xc4418786889523 0x2c162d388d09607 0x1eea583c4350d11 0x28a44e64b098cfa)) (q (w 0x2c3607f84e49617 0x2c3e2ce89211399 0x1a1a588c93308c5 0x10fc4174b138e22) (w 0x8cc2eb4b1590b2 0x2c660b989a0962f 0x9f258dc23303d5 0x10e42834b1d810a))) (q (q (w 0x17d2590c4bb163f 0x5b443e4b238866 0x11743754b2582e2 0x2ca62cb89d2964f) (w 0x289a595c48f0c31 0x181a513c567087e 0xa4c47f4b2d95d6 0x117c33748ff8602)) (q (w 0x2cc647f87fc965f 0x8cc16d89650ff5 0x1874142833d0672 0x5cc5724b33891e) (w 0x2ccc0988783166b 0x2cc4247861d050a 0x1ed43dd86df0cfa 0x1f543ff83010c92)))))))) (q (q (q (q (q (q (q (w 0x2c7a599c4fb1002 0x11543334b37898e 0x131c3364b3988a6 0x11445794b3b8996) (w 0x8bc0f34b3d9376 0x1a1c220815d0aea 0xab420a86670e32 0xd841af82af0176)) (q (w 0x12a4253850706b6 0x1c94374874b08c6 0x1ed43d987b70f72 0x94412784b908a2) (w 0x1fcc3fb8b3d1376 0x79e59988010faa 0xdb4013834b13cd 0x11d423c8499081a))) (q (q (w 0x2b0a117c1fb09ae 0x9c45984b5008e 0x18e40fd822f01f6 0x2982117c4d70c7a) (w 0x160c31d42af8852 0x15cc21e85d293cf 0x2cf600583a09667 0x132c59fc12f0a15)) (q (w 0x2d0e09483389683 0x15725a2c44f0901 0x6e25a3c5150386 0x141a368c0c50da2) (w 0x82c0c849199232 0x166442d4205840a 0x2d2e27680309693 0x21425a6c49715fd)))) (q (q (q (w 0x5340e74b4f889e 0x114c22a866a96a3 0x1a1c02a866a88a7 0x25bc231836106b6) (w 0x1a4c43d8b3b08a6 0x25be09887be80ab 0x2725a9c30112ad 0x16643fd4b5580ae)) (q (w 0x16743fd4b578ff2 0x2d6e489863a96b3 0x2d765a68b350fd9 0x1fc431d852d14d1) (w 0x141c46389130866 0x1472534c4b709ba 0x29a653486390aca 0x283e1198a0f13a5))) (q (q (w 0xd145afc2510ccd 0x1504343851b0d36 0x244c3fc80dd131e 0x2d863aa85650afa) (w 0x8a420b83610d11 0x141c4e78129025e 0xb6c25b8339066e 0x5745b0863b0c72)) (q (w 0x283c3fd8a6902b6 0x11fc3928755054e 0x2d62507c731089e 0xd6c5af4a6994d2) (w 0x263c28d869b0d0e 0x15f448987f901ba 0x2c8a5afc7550aca 0x12dc44b850703e6))))) (q (q (q (q (w 0x2c8e5af863b0c72 0x4a45488add0a0d 0xcdc19e87f905be 0x1fec11985a50b32) (w 0x29a40ad815d1646 0x1da41538a0f0b2a 0x19f43dc874b0f66 0x1d543db87790f76)) (q (w 0x283e22786490f6a 0x1efc09889030a15 0x19f450787f516ba 0x1ee43dd86df0e96) (w 0x25ca481c6490f6a 0x19243f887b50e62 0x18743fa849f089e 0xa1c3df87ed169a))) (q (q (w 0xc0448182850522 0x1ffc3ea8b530ffa 0x1fcc1178b309207 0x20043ea87ff1206) (w 0x24b20f3c2a703ce 0x42428549039286 0x116c01d84809287 0xd422d8480941f)) (q (w 0x2a4643b862894d3 0x142a58fc4cd163d 0xe7a591c7ab0e96 0x312598c43506f6) (w 0x192201dc10b0076 0x132441d410b929a 0x2d4e26486c69077 0x2d4a4dac2e11369)))) (q (q (q (w 0x11225aec3010216 0x23cc3634b5f87fa 0xc0432487b316c3 0xb8c2bd862896c7) (w 0x2d9e02f810096cb 0x1ff25b4c9bb1001 0x2da43da89070c0a 0x2db618089b496d7)) (q (w 0x15ec3894b6f850a 0xc44187887a96e3 0xdfc2d98526861f 0x25c507805a8623) (w 0x21ec03881270222 0x1a2c351830f0622 0x2c5988b650cda 0x123c24c87f50fe2))) (q (q (w 0x2c043df8b6f0c3a 0x1a7204bc67d0fe6 0x92414282670076 0x133434386b10c3a) (w 0xaca093c30d099e 0x76e171862903b6 0x76c3df849d024d 0x1502093c249061a)) (q (w 0x18940dc85ad0796 0xad415d866710f6 0x1ac01d816b02de 0xa341338ae500de) (w 0x1a1c35886cb024e 0x92418681db0cda 0x133426780970fda 0x23cc36b876916c2)))))) (q (q (q (q (q (w 0x1b7c385873113e6 0x1ed43d987bb0d56 0x1f542528b6b16d2 0x79c4008b5d0fe6) (w 0x1fdc25e8b628077 0xee0f388010076 0x5cc303888b15c9 0x25e078847880d7)) (q (w 0x49e078804700c5 0x142a0b5c18304f5 0x12d20b7c50f07e6 0x49c25a41e78236) (w 0xc4605d84a8861f 0x9541e5c5150c01 0xc4625f831087e7 0x18020dcc6cb0371))) (q (q (w 0xe8c1b6469d84ae 0x15d42ea46a38692 0x2cc60938a669117 0x1d0a5aecac30969) (w 0x125c5094b618daa 0x1c0c1c34a13810a 0x2da6227847e96cb 0x2c405980f70265)) (q (w 0x1c1e4a0870696d7 0x24b25b7c45908fd 0x2dce2d8837d0ec6 0x11d25bac43f0fb5) (w 0x124423a4b7789ae 0x2dee246847096f3 0x174a1bbc37716dd 0xe6a5bec43d07f2)))) (q (q (q (w 0x1a1434547078e0e 0x2e061bf839a96ff 0x1ff440088ff0fa9 0x2e161ff836c9707) (w 0x5b42944b878696 0xa44098833c82db 0x19b42b985d89713 0x16942d1887b15ba)) (q (w 0x3c0b881929717 0x10f456e866d0d06 0x1ed43628b8b0bae 0xb7c5c487b70ef2) (w 0xcf4094833705ba 0x1eec33e87d50466 0x19b2341c3010c92 0x16942d1887b0ae6))) (q (q (w 0x1a0c21f89a30bae 0xcf416f82dd0252 0x1de43ea8233066e 0x19243dd867d0f6e) (w 0x1dc34845a38602 0x1a4c3338129017a 0xe941b187f50dfa 0xad205ec7f108c2)) (q (w 0x2c9416f80b904a2 0x2e621b817115ba 0x2ce433382510d35 0x4a419d82df0d0e) (w 0xd0c05e87f30172 0x5c42ba84370a3e 0x249c4e985d7031a 0x16740b68a431666))))) (q (q (q (q (w 0x1ed44f987550f72 0x1edc3bc87b30dae 0x1eec33e8b890f7e 0xa1418082330c92) (w 0x175a05cc2870fda 0x168c05c843f0b3a 0xc0432487b70ef2 0x19743fd87d50466)) (q (w 0x200401d87ff1706 0x2e650a86268077 0x269c28e40bd8a0e 0x18a219dc9270ae2) (w 0xb8e17183a58aee 0x1d1c4888b1f0d0d 0x5ae12a816a8b47 0xb9626782e50c55))) (q (q (w 0x14a40c5818d066d 0xa445b645a58a3e 0x156c0e186948d07 0x21cc00485150aba) (w 0x11c42ca85a70ff2 0x127423a806100ba 0xd5c2d287bf096e 0x1a0c3df849d08e2)) (q (w 0x12f42b287f30fee 0x1b1c31484b70992 0x1d544f988f30cfa 0x19243da87b30f76) (w 0x2e0c18082e10faa 0x1c7a01dc8010076 0x166432345a5803e 0x1a4644f86988d07)))) (q (q (q (w 0x261c34ac92b1359 0x28564f9893a934f 0x1a7a59cc1fb05e1 0x1ae43d6469f8cf6) (w 0x1e8436a84a68d73 0x2e0e022806296db 0x11c25c5c4510951 0x10b44984b8d86ae)) (q (w 0xdac5bd49318916 0x1a3c35e815e971f 0x4e41fb80ef0d7b 0xcec313862903c2) (w 0x1de428e851b124e 0x1edc3aa89f311e6 0x16742b887b50f66 0x146a19dc59d0c8a))) (q (q (w 0xfb41b146918d22 0x2e4e18b82d09723 0x2e56174812b067d 0x225cbc9150ee9) (w 0x2e3428d4b9984b2 0x81c09f81b6971b 0x174c46e86069737 0x2e76170873891bb)) (q (w 0x2e7e16981ed05b1 0x1b725d0c0f505ad 0x1d5428d4ba38dd6 0xd241c94ba58f4e) (w 0x2ea606784b4974f 0xbbc5d5c40d004d 0x135c31e863905da 0x103431c4bad845e))))))) (q (q (q (q (q (q (w 0xbb41778a7f004e 0xe0c1c2887c975f 0x26c199826a90fb 0x19e435786e50326) (w 0x2c4c187330e6e 0x260e0b9807306fe 0x16425d8ca470a55 0x12d22c8c0230042)) (q (w 0x1e043d04bb38852 0x2ede299861e976b 0x27325dcc0711649 0x2c2c4b940b98172) (w 0x8cc0c84bbb889e 0x2efe14e861c977b 0x1aec0af4bc1892e 0x2ae09180aa9787))) (q (q (w 0x2f16090811b05a9 0x14425e3c30704c9 0xb843144bc9887e 0x3bc07689c09797) (w 0x3ac07389c0979b 0x23b2073cbcd0672 0x1ec24048ed8b2e 0x2f3e3728268979b)) (q (w 0x10745e8c34507a1 0x1e8e2b587a297a7 0x1bb25eac37f14b9 0x2dc16946ed8ce2) (w 0x2f5e32484a905f2 0x189a5ecc4d708f1 0x16b43494bdb87ee 0x2f7e297829e97bb)))) (q (q (q (w 0x19ba5f0c8f50c19 0x74416b4be386b6 0x72c18c82d897cb 0x2fa6111832897cf) (w 0x325f5c1cb0ac5 0x72c16c400d96fe 0x2fb621f85d696ff 0x1ed44a44bef8466)) (q (w 0x1144260846497e3 0x2fd6260862a97e7 0x1baa5fbc5d1067d 0xcda22ac24d08aa) (w 0x6125fcc2090406 0x87c0c24bfb8442 0x426084864897fb 0x156a5ffc4310ab5))) (q (q (w 0x273a600c3e10b72 0xc2c3444c038992 0x301e18b8654980b 0x191a604c433077d) (w 0x5740c84c0b8b4e 0xbfc0884191845a 0x115c23f4111817e 0x23a607c37f181b)) (q (w 0xb9c3144c11822e 0x196432a4c138af6 0x305e0398098982b 0x30660ae815b1119) (w 0x8160b882050a51 0x35a60dc30b0c95 0x7cc1204c1d81e6 0x30861ff83e4983f))))) (q (q (q (q (w 0x18a611c49b0159 0x309623884790936 0x18a613c40d06d9 0x30ae23c8c2981f6) (w 0x30b607f80f505a9 0x1a225b7c34316dd 0x185c0d14c2f8462 0x2cd659a881a9863)) (q (w 0x1fb43fd87390fdd 0x165c3fc4c338faa 0x1fd41bf8a37186b 0x141a61bc7f10ff6) (w 0x261a21ec43d098e 0x204a61cc607115a 0x1a22353c8250d4e 0x141c285843501d2))) (q (q (w 0x15e44cf4435963e 0x18e41778912933f 0x8345434c3b8c7a 0x192448c8507021a) (w 0x1d2c1b0835f1716 0x280c4a886e911c2 0x18143c8878f0f32 0x30c12786ea9233)) (q (w 0x1a3434b86b50cde 0x43401b80e1041a 0x129c5c58649083a 0x1174597410d8dd2) (w 0x103c07f8026883b 0x1a36247847088bb 0x96435ac25b0011 0x30f60e68560965f)))) (q (q (q (w 0x2ff613f8bfd04f9 0x11f25c2c8731709 0x159c2a0447d8bf6 0x310614c861a987f) (w 0x1b040bd4c438a5e 0x110428740298052 0x2cc02280928d83 0x1343004c45816a)) (q (w 0x31261a68c26988f 0xdb2625c9150e5d 0x13244b64c4d869a 0x31465cb851a989f) (w 0x10fc1af8c538ba6 0x1dd44798a2c98ab 0x12d262bc8e90992 0xd341b84c5981aa))) (q (q (w 0x31764f9852698b7 0x25aa43cc56910f1 0x16942204c5f8ae2 0x318602e84a28b4b) (w 0x189a631c8ad1719 0x15ac28e4c658af2 0x31a606a82d698cf 0x31ae30288ad0a3d)) (q (w 0x31b62cb8567127d 0x31be141819b04f9 0xe3a638c3510725 0x2fdc2874c7386a2) (w 0x31d6183889c97ef 0x191a63bc2e7066d 0x120263cc3090b66 0x113c4a84c7b80e2)))))) (q (q (q (q (q (w 0x31fe18b88fa98fb 0x15de2bb82310ba9 0x187a617c22b185d 0x13443154c818536) (w 0x28543da44d185d2 0x3ae07583389907 0x18e25f8c73117e1 0xd3c1c74c858afa)) (q (w 0x6ac0a28164990f 0x2ab44e94145835a 0x1d842944aad8b32 0x1a1a644c30702e6) (w 0xa4c3034c8b8aea 0x323e1858648991b 0x1442648c2e70cd9 0xcfa649c3fb07ea))) (q (q (w 0x268a64ac1df03ca 0x1de40ca8b3d0a32 0x1d1c3a486c50e16 0x4c4119843f0a1e) (w 0x191a64bc00b0522 0x140314c999442 0x32764f98a569937 0x14a264fc9150a35)) (q (w 0x8262d986470412 0x1472650c5670ba9 0x132462f4ca38272 0x1b245de4ca586be) (w 0xbec4d446c98eb6 0x2ef60bf827a9353 0x11d2653c1cd0ab9 0x1bb41754ca98936)))) (q (q (q (w 0x1d965e787648ddb 0x18a23ec47d13ad 0x234c3244bcf8006 0xc5c13d4cab890a) (w 0x247c2834cad84a6 0x264357872a995f 0x30460258c108133 0x2d42643c427190d)) (q (w 0x94c5c94b518432 0x2e461a28b909727 0x2b3a61ec5151879 0xd340b04acf8862) (w 0x260e143898282c3 0x138e271802309cd 0x139e2e2802f0b8d 0x31d22e2c2570f11))) (q (q (w 0xa4c48d45c78512 0x246e11080308f13 0xf041e1840506e1 0x32c611185c898eb) (w 0xd7c21f870712e5 0x1952383c44f06fe 0x28ea659c31d0b86 0x17f41c283830dca)) (q (w 0x61252ec44f14ba 0x32d614c82d9029a 0x2c265bc0fb05ed 0x4cc09a80f70026) (w 0x32ee0c0827a9973 0x108621083fd0895 0x20fa61acc350ff5 0x15c43fd4cbd98be))))) (q (q (q (q (w 0xa2417d89b4997f 0x1fb43df87ef1983 0x331602580d69987 0x330a663c5711041) (w 0x332e3d68cc98cfa 0x30ca666c02109d5 0x189a667c7ef05c2 0x15c42278cd1976a)) (q (w 0x9243f64cd38992 0x113c3ab4cd58fde 0xd7c1bf893e8eaf 0x33664dd87ee99af) (w 0x24fa66dc5a71911 0x33761bf893f8b4e 0x114c460831107a1 0x2b7443d86cd0df6))) (q (q (w 0x4ec0ec84370402 0x14742e985d506b6 0x1d542b58c5f131e 0x1e8436a87790f4e) (w 0x1ea43b588bb1172 0x317a229c4c912e2 0x324443d4cdf86ae 0x338650e89709923)) (q (w 0x1d12671c1af0a85 0x13bc3fb4c9f993e 0x339622784510fea 0x1fea33fc67f0f41) (w 0x33a64008ce78676 0x1fba33fc67f0c4d 0xd7c62f4ceb8076 0x33be03987be99db)))) (q (q (q (w 0x17c421985650179 0x15ec2d240bd8bee 0x141c1b080ed070a 0x270423f86270c56) (w 0x1cc4479874b139e 0x1ed43d987b90e4a 0x33c62648899089e 0x142679c2390be9)) (q (w 0x4fc0dc4cf580be 0x3942b4868717f2 0x2b9415a82b307f6 0x9243638bcb05c6) (w 0x1e4436b88f305c2 0x1e6c33e878f1112 0x10ec1ae839a81cb 0xc7c18e80308373))) (q (q (w 0xd7621b85d285c7 0x12a221dc5a70ff1 0xb843f74cf7855a 0x331608b8cc499f3) (w 0x12e4228859d1231 0x1404749199406 0x1c1ef81d099f7 0x109c1a783e499fb)) (q (w 0x2adc5238484884f 0x1edc5004a4786fe 0x86c0e74cff914e 0x1954681c5151a03) (w 0x34162db8ad10abe 0x28ee17d828b1475 0x340e2ad8d030abd 0x73a445c2311115))))))))) (q (q (q (q (q (q (q (q (w 0x341e2b0855b043a 0x249a684c4d50969 0x2a9a3b0c59d0ec2 0x1140464aa78242) (w 0x34362c1855c9a17 0x2c8a687c4f705c5 0x3943034d118252 0xc1c43240e58516)) (q (w 0x103420784789a27 0x195448d82829a2b 0x25b62b5896c9a2f 0x13cc68cc4f50061) (w 0x347614b8b1c9a37 0x9a68fc1f702c9 0x157a690c4d909aa 0xa5c4f74d238afa))) (q (q (w 0x349602e8ca893df 0xc2693c5b90061 0xc2694c5b90b76 0x7041684d2b8862) (w 0x364013811905da 0xa0c14b87ca9a5b 0x30ea697c317195a 0x15c45464d318cb2)) (q (w 0x34d61768a7e9a67 0x34c632c8d3112ca 0x9a1e4c3c90d11 0x34e61778d3785da) (w 0x3920e4c1c90061 0x541de40e585f6 0x26dc58489489a77 0x34f61198b889613)))) (q (q (q (w 0x26862d386771341 0x141a69fc97d15b9 0x2c4625c835f1622 0x350624c852d14b5) (w 0x350e14a828b0f81 0x14cc24c82990c3d 0x2a8e1768aa29a8b 0x351e14d82990029)) (q (w 0x299c34680fb1755 0x17b42f281fc9757 0x23843a58a329a93 0x1e9c3d087ab120e) (w 0x28c43244a338992 0x1922195c32b066a 0x1e64470874b1412 0x18ac19586090f1e))) (q (q (w 0xc2195c4c91466 0x282653586550b7a 0x73a2d7c5af17b9 0x28c62af855b02aa) (w 0x53e0a78149034d 0x17ca490c9210a19 0x1b1a519c5bb0476 0x23cc54648f591ea)) (q (w 0x6a40f8824097bb 0x338c1684d4b8356 0x35361f18d0699c7 0x17dc2f781f5047d) (w 0x4ae0958b549a9f 0x22de2188121116d 0xc25aac2150be9 0x354e1898d51862a))))) (q (q (q (q (w 0x2a826aac3e30ab5 0x2842384aa182aa 0x60414040a188f2 0x18a6acca711aaf) (w 0xa0a6adc4770f16 0x16fc60a4d5d8302 0x358635880c29abf 0x226b1c0d30061)) (q (w 0x1ae415a4d6584aa 0x359e18e8d168d73 0xb6455381ed03a1 0xa92553c11b04a6) (w 0x23942314d6980fe 0x2bf605d8afc9ad7 0x3609781310019 0x273c2318451108d))) (q (q (w 0x2ecc53084b49adb 0x1cbc36e847c9adf 0x35c62d5852888fb 0x14a26b9c42d18e5) (w 0x136453348d791ae 0x47408b82d89aeb 0x9c1ee8ad09aef 0x35ee17780269af3)) (q (w 0x1fe461cc28b1871 0x35f63fe87ed0ff6 0x21e26bfcd390c81 0x261c42448798992) (w 0x19245644d819096 0x1c8439388e1113e 0x20f44d3883e8e4f 0x269c42e4d83908a)))) (q (q (q (w 0x19226c2c86310d6 0x361e432884b19e2 0x1e5c307833b10d1 0x68c142851b113e) (w 0x18026c4cabb0482 0xbc6c48d8b82a2 0xbe46c18d8704b2 0x361429b82591396)) (q (w 0x360c331863e9b07 0x30f425a84ed0582 0x361e33186389b07 0xdbc01283b91b05) (w 0x1c1ab837105ea 0x1a0c4344d8389e6 0x23843cb860510b6 0x146a341c751113e))) (q (q (w 0x36363248d899256 0x2d242ea4d8f90ca 0x1edc48387790c0a 0x1a0c56486490f6a) (w 0x148a5a4c1fd044e 0xbe45a481590d06 0xbe455d8d8f1576 0x14d41b580271b0a)) (q (w 0xb342798357187a 0x2ecc1608641019e 0x2aec63146839b06 0x19043fe87ff0c0a) (w 0xf541b683b507c2 0x2ecc1608683000e 0x13244a843d59b06 0x216c43c88408d07)))))) (q (q (q (q (q (w 0x2d26601884490f3 0x214243cc87910c1 0x9643004b499692 0x1c9c6c68b4898c7) (w 0x19043ff8abb05f2 0x13b461e84b50582 0x1c9e279835705ea 0x21625a4c37f1061)) (q (w 0x2ada6c1c8651342 0x21ac427885d19fe 0xbc12181fc9b1b 0x2d2449f49cb9396) (w 0x2aec43288591096 0x2b245cb88e8927f 0x28025cbc83710be 0x2aec49f8b971b12))) (q (q (w 0x20d46c688629b13 0x9a6c4cd891b1b 0x3624299836b1396 0xd5c2768429187a) (w 0x190406782cd09e6 0xf543938bb30582 0x2b0442d43d584b2 0x1c9e3aa89070c0a)) (q (w 0x21a443586831089 0x22b64568ac88d07 0x272e434886b0c0a 0x219c605892b1581) (w 0x2b043fc492b90b6 0x363c605885c9b1f 0x1e443c7891511c2 0x36464e5892b165a)))) (q (q (q (w 0x181442d8ac110cd 0x19041ab8c3d1b27 0x19243da8755120e 0xd5c27989cb05f2) (w 0xb043208429187a 0x312c2424d959766 0x21ac428837f1592 0x26c442e4c4b906e)) (q (w 0x27cc6c78835109e 0x312c32487b50eaa 0x17d4309827f00d2 0xb417c8329047e) (w 0x26c6297852d005e 0x2abc625c7551b1d 0x318c0a889b0955f 0x2ecc160864104b2))) (q (q (w 0x13cc2768431187a 0xdb401283ff080a 0x1c1ab8d950a5a 0x13cc19343d587aa) (w 0xf561ea802f005a 0x26c640d844f1031 0x2c405980f700c9 0x1fe455b87f09b2b)) (q (w 0x1d744744d978fea 0x366e4c3885c9b33 0x218a6cecabb0a35 0x36766ce8d9b9b36) (w 0xed423a4d9f922a 0x368e0ac8c6a9b43 0x365a6d2c03b1049 0x369e40087fb19fe))))) (q (q (q (q (w 0x20826d4c0f101ad 0x36ae01d88270676 0xbc1934da59b4a 0xc06b84b49b5b) (w 0x24ac4344daf8242 0xbd40118dae9257 0x15726d7c00706e2 0x208a6d8c2230436)) (q (w 0x1faa6d9c03b15d2 0x16646444db5991a 0x20f4403883f0fba 0x1d4446488909b6f) (w 0x219440a8ac902e6 0x36e63f5886b10be 0x22b643588ad1b69 0x19243da890715d1))) (q (q (w 0xbe461e892b115a 0x219461c8814915b 0x368c0d14c3990be 0x1ed44838607050a) (w 0x22b42988c390c92 0x22b661e82f91256 0x30e632082c10969 0x22b26dacd430c0d)) (q (w 0x85418c891d1872 0x22b609080310626 0x2aec42e856710c5 0x1ed43aa8d9c9b77) (w 0x36e46dec6491b3b 0x14cc2968c391b7f 0xc418c8313115a 0xdbc61e83b90242)))) (q (q (q (w 0x1c17c835705ea 0x55a456cdaf07aa 0x36841b64c39838e 0x35bc06b8da90046) (w 0xac45680070006 0x368628a8db0915b 0x198430e48ad915a 0x291a138c2711b5f)) (q (w 0x218c3e9881300e6 0x291e41a885d109e 0xf5409088ad0061 0x1ffc5578800915b) (w 0x190417c8357155f 0xc418c8d6f0582 0x368445683d50242 0xf561ea81210062))) (q (q (w 0x22b61d1834906dd 0x36861d8840506e5 0xdbc1b980050f0d 0x3706564886a8f0f) (w 0x313a6e1c33b10c1 0x211441b886b158e 0x313e43b8bca958f 0xbc13884870a05)) (q (w 0x122c28142718056 0x371e55d86289b8b 0x197a563cdbd158d 0x36842fa852d0ca2) (w 0xac3c382150446 0x37261ab8d7c9b43 0x219c426844f10f1 0x367c3c848799082))))))) (q (q (q (q (q (q (w 0x21e643c8d9f8c0a 0x26c46e5c7a91795 0x91c28d8691113e 0xd340044dcd8c02) (w 0xd5c55d8a071b9a 0x92422788ec9b9b 0x218c40987e9109e 0x3734412885d1086)) (q (w 0xc742778dc90a66 0x1802476c02b0f0e 0x9d46e4c009069a 0x12d4456848b0096) (w 0x1e1c28183b505ea 0xbc19182f5096a 0xbd425a88ed0056 0x36a60238da891db))) (q (q (w 0xf5425a8da111d9 0x194431c48ed85ea 0x331407986409b43 0x21926e6c5030916) (w 0x37326e7c85f130e 0x1e1c1da802f115a 0xbd425a88ed1b42 0x307432048ed8056)) (q (w 0x216c4ca88669b43 0x241c47986051082 0x272c32487b50f66 0x21ac65288649b9b) (w 0xc2652c845106e 0x4841938dd189e6 0x3722476c8ed1ba7 0x12d46e4c0d50596)))) (q (q (q (w 0x23b46eac2f507aa 0x375e0b9889091db 0x12d46ecc0d50011 0x58c17981fc9bb7) (w 0x11226eec5ed0a62 0x1efa6efc3b1080a 0x1fec3f887d5192e 0x378e50380089bc3)) (q (w 0x21644108c4f18cd 0x2adc40b4c4f9576 0x371c5e588c31036 0x1d4444f88c90f52) (w 0x5646278abb0a36 0x313e1a68a449577 0xc418e8de3000a 0xf546b7811909e6))) (q (q (w 0x17d4308865e9bc7 0x169c42e4de59bbe 0x37a6025808e9bcf 0x197c5338da91add) (w 0xbc6ef85030bea 0x378c19382150446 0x226f5c8ed0242 0xd9c4658ded8112)) (q (w 0xa6430e4def8746 0x37bc29a8539091e 0x37ac01786610a06 0x4841ea83270646) (w 0x364a6f1cde311da 0x19243da8755120e 0x15ac66e4d939396 0x219c66ec833109a))))) (q (q (q (q (w 0x2e5c4324deb90b6 0x29ec1b64b9790d6 0x2ddc06b83b5000a 0x19046b78da901e6) (w 0x23b647681211bc6 0xbe46f1c3571b25 0xf546e48d6e9bdf 0xbc19048ed91da)) (q (w 0x1fe462b87f29b93 0x1f0a62bc7fb0fe2 0x37c64d8881b13ae 0x302c1bf89f5135d) (w 0x216c419884d1be7 0x7f40134df590d2 0x1f7a6fbc05f05e6 0x208259ac809166a))) (q (q (w 0x19244004df98b3a 0x1fa26fdc78f11c2 0x2c6642e88131632 0x37f6018842918b1) (w 0x340a6ffc9f51815 0x340a700c22315c6 0x2b3c2188c5b004a 0xbd40908e010062)) (q (w 0x14cc63587fc959f 0x18e46fb815902c6 0x37de10a821b0ca2 0x21a46e1cdc310cd) (w 0x232c6fb85029c07 0xed41d18475008a 0x21cc5c283dd0012 0xd5c01782231c02)))) (q (q (q (w 0xf544768acf0242 0xc9c0908dd1159f 0x22567cacf0242 0x12d25c2c22310e6) (w 0x172a6fbc55f059a 0x37545674e058a5a 0x342c46585029bab 0xed41d18d2508ea)) (q (w 0xc4c5c28df7170e 0xf5401782230632 0x37540908acf11da 0x2e1c45b8df6970b) (w 0x22dc1b38008916f 0x2e146fe88ed07aa 0xf566ea8121159e 0x245447986271b35))) (q (q (w 0x23b66dd896a916f 0x210c4278c7d10cd 0x21044e7884c959f 0x19ec3cb8b858c0a) (w 0x29126eac759113e 0x1c00284f305c6 0x122c13a86009c0f 0xc8c090802f0a06)) (q (w 0x381e7038121064e 0x140a704c2750645 0xed47034dad9b5a 0x22b44b08c5b06e6) (w 0x2182456c3d50816 0x22da703c86718be 0x381c4ac88b79b76 0x35e50380d69c0f)))))) (q (q (q (q (q (w 0xc410a85f51c0d 0x13cc32986510242 0x3836056829e9c17 0x1347064e0f8126) (w 0x1fa2026c6011c1e 0x209440988630e72 0x52c0fe82db11da 0xee4299804d0a2e)) (q (w 0x313a026c35706da 0x4cc0268005000e 0x86c10a831d0bea 0x377c70580310c3a) (w 0x194432984ef09e6 0x102c25b83570242 0x3484234846f09b2 0x1361ea88ad09ae))) (q (q (w 0x3702476c22316a9 0x1e843aa88e10c92 0x36ec6c286270f4e 0x22b426b8dee96ab) (w 0x1802627c04d07aa 0x1342968c4d1c12 0x22b42348c4f0916 0x37be1ea840b0d46)) (q (w 0xc46f782710645 0x102c35184ed0916 0x13445684d708d2 0x36b4627812107aa) (w 0xc2026c04d0242 0x1ac3f442719c02 0x1ae412881310ce 0x1ffa191c0510011)))) (q (q (q (w 0x238c6d948ad999e 0x38046e94c4f9002 0x13602683d5095e 0x254640c89b112a1) (w 0x20d44278ab710c5 0x365c3fd4dad90ba 0x1fec51687f89b2f 0x20f46058844945b)) (q (w 0x36ce01d88269817 0x12bc2ad84310b95 0xb2415e81fc9ba7 0x20342b4880e857b) (w 0x38264b083d49bdf 0x346a705c3e10061 0x318c0b14e0d8632 0x383e706804c98c7))) (q (q (w 0xc469483e10abd 0xc546c881c51c23 0x9640b14d9185f2 0x23b46c889049c27) (w 0x135c02683570cbe 0xec47078e091a42 0xec61ea840b06da 0x14da32fcb2f0c01)) (q (w 0x14c41b643b18762 0x20044ab8dc29b23 0x2b8a6e1c4d705f2 0x28ac4354e15895e) (w 0x36446e14e1790ca 0x3824707840b0762 0xbe46e643b187aa 0x36c469388729b87))))) (q (q (q (q (w 0xd341ab81211b86 0x349e02683b11c1a 0x216c3f38cdb1021 0x7f40ac8c6b10d2) (w 0x1f9e10d82150626 0x38343f38a530651 0xd341ab812105da 0x102c1b985310762)) (q (w 0x349c02683d5112e 0x37360e285608fcf 0xf5469388970fce 0xec41a6834b009a) (w 0xbe47068de28fcf 0x1f9c1ea84d7009a 0xf543f38d211b9a 0xec41a6834b009a))) (q (q (w 0x349e18c8dd08fcf 0x13409083571b86 0x216c4c388609b87 0x36066ea8d8118fa) (w 0x360441f89871079 0x37462778d819baa 0x225c17686630c75 0x12dc1ab8dc31ba2)) (q (w 0x370e1ea87e7009a 0x36c443981211a55 0x349c5aa4d2b869a 0xd5c3f38dc309ae) (w 0x4841ea84b705f2 0xec602683b11a56 0x1f9e189825317c9 0x2d5610d821503f9)))) (q (q (q (w 0x1ffa5f2c52d06d9 0x135c6e1cdbb12d6 0x2f9425b835706e2 0x37461ea840b0762) (w 0x157c11184311c09 0x34840e28e0d095e 0xec4026837106da 0x37466e883d50816)) (q (w 0x33c07f87e71b7d 0x1f9e17c8897004e 0xbb41948c6316a9 0x1d7c58c4c6394a6) (w 0x36e46dd896b116e 0x1f9c25b8a5318c6 0x14b429980071a4e 0xf54205835706e6))) (q (q (w 0x34ac090834d0762 0x2aba1d8c04d1ba2 0xec426b8d2705f2 0x34ac09083d506ae) (w 0x230a026c04d1ba2 0x208a1d8c62b12e2 0x227c3cb8dcb0c0a 0x12d401180d687ab)) (q (w 0x363c2b583d481af 0x227c4aa885a87ab 0x1ffc1ab8d8f07aa 0xf546af8d1a87ab) (w 0xbec03543d5809a 0x219c3f48813051e 0x135c4b0406b904a 0x2044186892a851f)))))))) (q (q (q (q (q (q (q (w 0xc0440f47e79046 0x24ae18088249187 0x146a4aac53119d5 0x2b0440f496b95ae) (w 0x204c2d38880955f 0x25c2440c82510ba 0x217c4358dc110ee 0x25ac1868aae90ef)) (q (w 0x24b44888b02861b 0x78c6f38ac1103e 0x19243228c6b0a36 0x1e3c483891511c2) (w 0x2abe6f586050f22 0x2384440830d0c91 0x18143c8878f122a 0x13b40188d5d0fce))) (q (q (w 0x46c0278ceb155e 0xfa46848ac3198a 0xdb41b789cb0046 0x22186c357170e) (w 0x13c42e2803102d6 0x255418647e789da 0x1902186c3d5009a 0xa3c1b683d594f6)) (q (w 0x281c5614881861a 0x2abe08d8da892ab 0x255256bcd6f16ee 0xdc417a84b50046) (w 0x22041da8ad712ab 0xc2186c30d051e 0x220613d80090306 0xaec17082fb1025)))) (q (q (q (w 0x1b5c66a87ef0572 0x1ff430282b98f22 0x2d4405b8cc50506 0x8c01285ff035e) (w 0xdb42ad855f096a 0x13418685b7170e 0x17c15288809607 0x8c1b8847500c2)) (q (w 0x86466282829103 0xbd4018855f096a 0x12d42ac8ddc9633 0xdac23a80271b52) (w 0x14544408b1918c7 0xed429884f30c02 0x13d42db86551606 0x22063a6804d061a))) (q (q (w 0x11d4635c05f0011 0x1822693c02306e2 0x2dc3fe87a50572 0xbd42af84b5035e) (w 0x29dc1508c4518c6 0xee430085151a4e 0x14c444083b509de 0x13d42db86551606)) (q (w 0x2215cc04d061a 0x54c23a88818092 0x17fc405855d05ea 0xc342db86550572) (w 0xae658183b5009a 0x1fb2581cb470011 0x2b8c0184997932e 0x258469084f5095e))))) (q (q (q (q (w 0xc3415c84f30b6e 0x318e55784b48573 0x122c30080890f29 0x349e57589168f2b) (w 0x235a695c2b919d5 0x35a40044db982e6 0x9a6b4c28304f6 0x8ec6f24dbf9606)) (q (w 0x157c0e78475005e 0x79c56180031a52 0xffc1b784b518c6 0x36442988023004a) (w 0x34ae15c830d1a56 0x70e28a81c30ac1 0x34ac2058d9119d5 0x7242ae42b98572))) (q (q (w 0x11400441c98a2a 0x30526e0c48b1a57 0xbc6e24c158b6e 0x79c5188ac30096) (w 0xbd40118025096a 0x200a518c28f06e2 0x313e01d8c4f060e 0x47c0c282831002)) (q (w 0x17fc6e085030056 0xf845a381ed1a1a 0x2ddc63180fb05e2 0x321432085e31462) (w 0x13415c828f182a 0xc3429d83a3076a 0xc341ea8d90861b 0x195215cc2b9051e)))) (q (q (q (w 0x13d46d4430d8cca 0x11d2518cd6f08ea 0x14d2557cd6f155e 0x12dc7034dc5876a) (w 0x25546e28aae9b97 0x255615c83571b96 0x9ec14182971bd1 0x372e0188dc58302)) (q (w 0xc326e8c5c315c5 0x25540268d1b0b86 0xbc0e749558572 0x29e42818dd58abe) (w 0x331456180030916 0x8c01284b503ce 0x37764b0837105ea 0x167440789531041))) (q (q (w 0x238466c8e1692a7 0x18143c8878f122a 0xae41ab89551c06 0x156c10e856092ab) (w 0xdc417a80d69bc7 0xae429a83b515ae 0x2fda06bc955051e 0x1f0428d8ad78262)) (q (w 0xac25fbcd43101e 0x2fdc6f8824905f6 0x25043c886d7122a 0x1e6c33e874b0f1e) (w 0x1cb2158c6050f32 0x20443e8844f05f6 0xac4411884d1082 0x6bc16d8133015a)))))) (q (q (q (q (q (w 0x170c2af8b190c82 0x2dc27984ef0062 0x318c5258cc51bba 0xdc417a8023096a) (w 0x1fd2056c28f06ae 0x350c5fb826919de 0x2454444874b0cfa 0x1e443c787990f36)) (q (w 0x350c112860f02d2 0x1ff40048d250062 0x17fc6958c6f19aa 0x7cc0f681c91a1a) (w 0xbc45d984ef0c9e 0xb6c6d480fb0cc6 0x2b43208b770c72 0x14dc1da83b90746))) (q (q (w 0xae402683570a6a 0x2b606b8955051e 0x34aa06bcdf11005 0x180463782b18a2a) (w 0x198c27a80ac85eb 0x255414782b90c72 0xae617d8806815b 0x20a21d1c4c91071)) (q (w 0x20124aac83912e6 0x25cc4024b199702 0x202417d8b349703 0xdfc4c84b359036) (w 0x202421f8b1897ef 0x1c241cd4b19900a 0x1c2621f837f1806 0x2c6e3e38b1b0fb9)))) (q (q (q (w 0x77e2eb81df0ba5 0x31be42489d70f99 0x331625a84f314c1 0x19125ffc3e117fd) (w 0x2d3c422495392a6 0x2062341c683169f 0x209a677c8250992 0x1c3c3be4afb95f6)) (q (w 0x377602580088e1f 0x230a1c7c42d071d 0x20f2461c6490b4e 0x379642e88491806) (w 0x239447086450b4e 0x205a6f4c7910f1e 0x237c49d4deb8602 0x28b46d648df8b4e))) (q (q (w 0x218c51e88349be3 0x33e43154e03909e 0x1f860b987e09c0b 0x10d247ac8f50c09) (w 0x132443144359286 0xe8e1d1884e9287 0x206441087091035 0x1752384c817104a)) (q (w 0x8cc2cb89150eea 0x13243f4885d1b36 0x1ffa4a1cdbb1286 0x212a703c7f30992) (w 0x1e9c39289cf18be 0x210a704c7ff1c0a 0x381c65ece09197a 0xd5c1b7852d09de))))) (q (q (q (q (w 0x170c0184e07815a 0x13d427988e69c13 0x385e32d8e0f8caa 0x1954695861317f9) (w 0x386630085530a2a 0x22b470c80491ac9 0x385c557847518c6 0x1fea1dac533076a)) (q (w 0xed425b8d6598be 0x1347038e1706ae 0x19521dac7ff015a 0x11d450385c30c22) (w 0x13cc6318ac30062 0x8c2058d0909ea 0x381c1da8b8706da 0x18e21dac04d015a))) (q (q (w 0x2b432b822f12c2 0x2ffc51143b5876a 0xb46d44a239bc6 0x36a66318d6f14c2) (w 0x381e3ea89f90fd9 0x369270ccb491095 0xdbc2968e1b8a66 0x322270ec3b5015a)) (q (w 0xed46d24e1f8b3a 0x11d26d2c0ad0a66 0x73c2af4e2198c6 0xc6ea8a06839f) (w 0x79c53c8ac30a06 0x102c710848f096a 0x2e1c1b68023004a 0x2b470e83b51b4a)))) (q (q (q (w 0x13fe01784fe9b4b 0x281c01785b9039d 0x79c56185030006 0x102c710848f096a) (w 0x2f945c38023004a 0x38741da8da50a5a 0x47c5fe41cf815a 0x29e42818b470e9a)) (q (w 0x10a40138c330fce 0x2abc2998c6301f6 0x29ec1b8836d16ee 0x1844309865d05b6) (w 0x73c14786390c82 0x2b602680ad076a 0x73e2ad8de30b95 0xc2147c5b71af1))) (q (q (w 0x336c40345cb9872 0x202261cc7dd107a 0x336e3ef884919b6 0x2b02344c2090d11) (w 0x2ca442e49ab9356 0x1dd46e387e910c6 0x146c44f89150f52 0x237c3024b299b76)) (q (w 0x21ac427885d106a 0x1abc3ad48df90ce 0x36960e682d89af3 0x203a04cc0730131) (w 0x65c1124d139a26 0x380c49b8dac832f 0x26b42cc88f8926f 0x146c2b587fe91f3))))))) (q (q (q (q (q (q (w 0x1ff43028791122a 0x375612d86009b5b 0xc1c4064e038012 0x388e06780269c3b) (w 0x389605682af1bb5 0x389e42d89ab10cd 0x13bc2798dcb1af9 0x96402683570a6e)) (q (w 0x2b466280d31c4a 0x1ffc4d587f89c53 0x71c1688e2b85b6 0x38b612c83571a36) (w 0x13cc7168d5f0061 0x33140698e25009a 0x1912714ce29015a 0x23845648e2d96ae))) (q (q (w 0x2b263d387a10eaa 0xc41b584ed10f1 0xb440e081c7004e 0x36145648dc705b6) (w 0x79c6c3825906ae 0xabc25a80cf0a6a 0x2b40268e251c52 0x24546c787fe90f3)) (q (w 0xb6c7138b2d0f22 0x26544204ac986ae 0x1c9c30287a710b6 0x13b41b58de90ffe) (w 0x7040aa85cb004e 0x2b241688a93028e 0x1341ab853b1002 0x33c0f38e2504b2)))) (q (q (q (w 0x38a405682af096a 0x217c4d5886a828f 0x168c01f86668b97 0x20bc527837712e6) (w 0x18a42b5857b1092 0x1e3c48388f31282 0x33c17b47278f22 0x2b415784b51593)) (q (w 0x21e40a38d91004a 0x189421a882e9b23 0x146c560820d0af6 0x2454470874b0c8a) (w 0x18143c8878f0f32 0x10d666e885a841b 0x10d4302820d0e4d 0x13b44e58d9311be))) (q (q (w 0x364416881c70062 0x1341ab81470a62 0x38a47128259026e 0x2b415781e710f2) (w 0x83621d8d26828f 0x38a421ac8010ffa 0x237e0be82248e4f 0x23844e5c43b0c89)) (q (w 0x268266ec6050f1e 0xc2418583070052 0x200466e885b1bea 0x237c018841309da) (w 0x2ebc16385e30bda 0x624298836f0c82 0x12d40f381470e4e 0x4dc056804d055e))))) (q (q (q (q (w 0x51e43c8e291c4a 0x96c06a8be71bf9 0x47c028472789ea 0x364612c8da490f3) (w 0x364e25a82c70ac1 0x3ec00488791bf9 0xb640e281cb004e 0x364c2598d910d6a)) (q (w 0x12cc35a82d290f3 0x2a0e12c8a829b4b 0x29362ff84b31499 0x12cc6c84de99bb6) (w 0x2b46d28c3d987a 0x30f46ed8147009a 0x369602680ad028e 0x37a46c983ff10f1))) (q (q (w 0x2b40268c3d1b4a 0xb3c2b04147828e 0x30f45268e0287ff 0x30f46ed804d015a) (w 0x180243cc04d015a 0x9641688c3d82aa 0x2b402682af1bb6 0x2ac45f24d9390f2)) (q (w 0x364c15784b5019e 0x369643c80ad028e 0x1d544798dc71b35 0x2d5c32287b50f66) (w 0xd5c6d28d9b8b96 0x36966c9887905b6 0x371a6f4c65b14d5 0xb6c1ab87ff174a)))) (q (q (q (w 0x13cc0188de91b76 0xabc0f381471b4a 0x36960568d9310f2 0x21645ab8cff1275) (w 0x371e42f882f1092 0x26bc28d85671c31 0x19143da875513e6 0xdfc6364df596ae)) (q (w 0x37d441b885110ca 0x21461ab836b1b8e 0x14a413085671019 0x1a6c28d87fb168a) (w 0x1ed43aa873113e6 0x36dc66d844f0c8a 0xdbc299880116ae 0xbb4013835710a2))) (q (q (w 0x2d5c51f864486df 0x214642f8b1510b2 0x21443fd856711f1 0x165c62885d6947f) (w 0x20dc432843f0ace 0x9142998851147e 0x13b40188225044e 0x544273827b06de)) (q (w 0x184c32e86010012 0x369417686390cae 0x79c06782c5058e 0xd5c1578c59096a) (w 0x21e40a380ad009a 0x378c01841479b26 0x20321b7c1e717fe 0x10c42fa48519292)))))) (q (q (q (q (q (w 0x36b43fc48798846 0xd341b78a3f86ae 0x7f2636c1470696 0x287a6c9c1bd032e) (w 0x113c4b94da58992 0x37d641e88491b5b 0x344a701c1810449 0x38663248851135a)) (q (w 0x216c43086950a35 0x389610981fc8d2b 0x34da6facdf5105d 0x1a5269bc64106d2) (w 0x1a5642d88610ace 0x181447183070fd9 0xd344008a530ffa 0x193c6c948e3828e))) (q (q (w 0x9c17682370c7e 0x357c29a853706ca 0x13447184f30062 0x12d40678c6d03ce) (w 0x191229ac1470696 0xb842e548c39186 0x36822e5c82710d6 0x14d463684b503ce)) (q (w 0x14d60a3834b000a 0x2142413c2a504f9 0x12d2471c6450b4e 0x24ac6f947878f0e) (w 0x217642e8835109e 0x1ffc62587b51395 0x13cc6f480309257 0xd5c49588009397)))) (q (q (q (w 0x14d40f389cb06de 0x262c0a3834b069a 0x8c5ae49cb8a6a 0x1ed44614b5d86e6) (w 0x172e2e5885d1896 0xd341b789cb155d 0x172a42ec1470696 0x217424786111c1e)) (q (w 0xdbc4e5852d06ae 0x51c1a58535069a 0x14b40028b5d009a 0x51c1a589cb0a6a) (w 0x20022e5c5351316 0x21765298d9d1c32 0x21724c5c4c9100d 0x386242ec34d06ae))) (q (q (w 0xdbc42e49cb9b3a 0x51c1a585cb069a 0x1d444648d9690bb 0xd5c1b38dbb0a36) (w 0x17542cb8de496bb 0x1dd40fe82270ff6 0x1d6448a8e130cf6 0x6f428d82db05a2)) (q (w 0x14e41b280271652 0x24da1b2cdbb06ae 0x2d741b2853318ae 0x217427984ef0062) (w 0xdbc29a804d06ae 0x33c0f385cb069a 0xd960a3834b096a 0x318c5618d751b11))))) (q (q (q (q (w 0x2d2a42ec357096a 0xd9c42e4b2989e2 0x361242ec34b000a 0x22ea5aec3571b56) (w 0x2b1c3d982ab0ed2 0x24fc6cd87091b8e 0x14cc6528b571c5a 0x21745948d8516ba)) (q (w 0xac3c342ab86ae 0x14d4155885d1c36 0x51c1a5834d06de 0x68a155c3650b96) (w 0x85c29c89371576 0x185c00b86551236 0xdcc518849d0c22 0x13bc27a84f306ae))) (q (q (w 0x1c266628ac30046 0x14cc65e89430fe5 0x13bc018870906ce 0xd9415584f309ea) (w 0x14d4002804d06ae 0x51c1a5834d06de 0xb1460e42ab8b96 0x190425a81e70c02)) (q (w 0xd2c1a682ab06cb 0xb620a3c147000a 0x2e7a155c2590382 0x348429ac2ab0d6a) (w 0x2b420583710962 0x21a22e5c147009a 0x241c47086050c8a 0x1ffc70287a70f42)))) (q (q (q (w 0x7144398595096e 0x13d426b888f1a42 0xd346f18bff0062 0x1c262e58147095e) (w 0x1ed439289071709 0x71444b86830c8a 0x18ea341c4f5096e 0x7b427581cf1016)) (q (w 0x1c243418d070042 0x1654594803109ea 0x21cc4478bff1bc6 0x51c257840b06ae) (w 0x172e2e5834d000e 0x51c26b8683947e 0x23cc70287fe8e13 0x217630287878f22))) (q (q (w 0x10d248dc9e50fa5 0x33ca21ac3730a62 0x19646ef80310b7e 0x1a0c44b84f309ea) (w 0x102c21a4683828e 0x1a0c0a387090b96 0x1a0e17688b0886b 0x3602458c2191c49)) (q (w 0x10d42e584b706ae 0x373a384c1470e12 0x1e3c48a88e11c5a 0x1a5443449378f22) (w 0x10d41ab89370c0a 0x10d62e5870909de 0x191440b8c831035 0x20122e5cdb30076)))))))))) (q (q (q (q (w 0x1a5640b87db0fc2 0x223c2ca81c50b95 0x34842978be510e6 0x10d4205852d06e6) (w 0x24ac43b45cb828e 0x135c1ab85cb096e 0x10d4205852d06e6 0x38ac16a45cb828e)) (q (w 0x2d2c6f18ceb037a 0x135c70b85cb09e2 0x14bc62683731a42 0x102c02683570a5a) (w 0x10d40a384b1095e 0x14d629a80ac8b97 0x21cc2af81c50159 0x14d2056c147095e))) (q (q (w 0x1c260a384b1009a 0x2e5c6e38b5719c1 0xd5c53c80ad1b1a 0x1c241b385cb096e) (w 0x2d72056c1471a42 0x846e981d1185a 0xdcc27580070a66 0x13fc056837118b6)) (q (w 0x10d40a3840b009a 0x2c143fc40ad8b96 0x20046db8cdb089e 0x33ac5cf8253048e) (w 0xd341b985331ba6 0x225c26b870909fe 0x12c4205804d015a 0x2b62e58435028e)))) (q (w 0x36ec5238ba50c61 0xdc414e80ae86e3 0x6f416a82db14ee 0x1ec41ab85390062) (w 0xdc65cf825b04a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224854557343762),(6,342297763620593673),(15,224855228514332),(20,23576045938032805247467550),(29,17047027771),(33,126033542186047456325828627),(38,1062977619862528191),(42,6896318872423626617281830531121182),(53,9298276008123998470268),(62,23576045938027306682605586),(75,990909029164490907),(76,103064136107847780455882772),(80,990909029164458135),(85,6789090952341407989793),(86,9372008967064314888389),(92,563012083076792393),(94,77380144857964061660258396),(107,103371053738379729924456506),(114,563016481458577463),(115,102770500975310554949681181),(117,11806335076028345942045),(132,210015244001311),(133,25569517630),(134,69293757475227655877804570514475728917),(136,15975290227836303171606),(147,10403119253),(149,10330559518033947336712),(162,8560118009301235474568),(163,1062977619929817285),(167,8560095491302897246344),(176,76171182144862936817508547),(181,855785096552505507),(182,196819963682851),(183,23622950944),(200,1333096279047479334),(203,589329885639389040764133908645),(220,1477242805352472646),(225,1062978718233108643),(228,8781713157804248031390),(231,76775645045663053022609610),(237,114859537981652103437107245),(239,1657386792661942317),(243,120960977551519),(245,1441184869328953369),(258,13209201853055220654116),(260,210030746918959),(262,128654135779449),(263,128452426897000134244384806),(279,9445872513348911407290),(312,71335294254830351528968350),(315,124257096229015),(327,77077913389546309835653276),(341,855786745148760218),(343,15705137349),(344,1058470720022175893),(348,954863182198333499),(350,71333670855770826777927844),(369,140201558532279),(370,208915598368797),(377,16912982202),(378,581902245551313766497782145173),(390,9408974521053518610622),(391,990912328101986453),(392,1558295504352665629),(401,7158138430403755819156),(402,131957302050973),(405,69827377963093),(408,206716306710561),(413,8523849841),(430,1657386792662171727),(434,76473265971762562971811986),(439,8707921672962920112330),(440,849340764727408320747844646200395533902702208663893565515017141518428),(443,188022327418947),(455,13423403202),(465,1135024768069378134),(466,1711436585461317677),(471,72846562344929316084162736),(472,1711496513744511068),(474,77077728913094523718484154),(484,264946674347497482404600463388),(485,15772041379),(490,1139540462862442682),(505,15772082339),(511,71335294344902343807885467),(526,218259165700130),(528,16107839691),(531,119860459299015),(538,1117022465598120133),(541,15704514671),(542,193521630486605),(550,16107839688),(553,4612194985665601642526),(554,229253879095315),(558,130306960498860),(563,544982289659494420),(574,125731495293176623191605273),(616,208915598581789),(625,138553297944788),(627,139654084813034),(637,17047437526),(639,17047404719),(666,584378126552253261978568859802),(699,1657393389933281325),(705,139104127639708),(709,138554573168874),(710,145690525548574),(712,138554371817629),(721,1891725157140602924),(722,33852911673072115048087580),(727,1751970081485447198),(738,968378385838825619),(739,11437553330685045260313),(741,1085497268206526661),(755,1148557009912471767),(766,28991701042),(774,25233924151),(784,1153058407294771353),(815,15168192699),(819,213859441066002),(820,8560226109437932273733),(821,216058464321554),(822,216059135492124),(823,218257487577106),(824,220457182003228),(825,224855362748446),(826,4612194985665668808784),(827,24093122670),(828,3481897),(829,3514709),(830,3547457),(831,572025879401300023),(833,9334908288042316177562),(834,3252489),(835,213310356422684),(836,945894393560710356611623010332),(837,217708402933788),(838,1121517267924459716),(839,222656205258780),(840,59379131383858),(841,213860246470686),(842,11437882147892192673864),(843,217708537167902),(844,28454830130),(845,28253503538),(846,15168102547),(847,22884794418),(849,128106796474565),(851,767598993546580010801077567526),(852,2547993),(853,3449113),(854,3514649),(855,3547417),(856,3186971),(857,3219739),(858,106665178718370),(859,3514711),(860,14056698240332883968026),(862,2804103279580172009500),(863,3186983),(864,106397868842550944512671776),(865,13245014472893621649444),(866,3449129),(867,208915598639163),(868,13171484206175590072356),(869,3186987),(870,3219755),(872,17614096474918247351157474233877225490),(873,3350827),(874,3383643),(875,3416379),(877,1396148323836420134),(879,3449143),(882,3547447),(883,3383611),(884,3416411),(885,27985068082),(886,4575134837390646280220),(888,16107577515),(892,128655881027746),(893,3219787),(895,3252549),(899,62128246136905),(901,3449161),(902,3481929),(903,3023177),(904,3187019),(905,195720317870121),(913,544986138151632969),(914,3449173),(915,9408897944465280819347),(916,25703686200),(918,3210102798083793805337),(920,3449175),(922,6937317024744442427481806768308265),(924,508939747201572905),(925,1071985919098699949),(928,8670987648569087393987),(933,3514721),(934,13020618931),(937,66527701696548),(938,3449189),(939,486439343130058825),(942,3023207),(944,69826572173350),(945,25703596102),(946,13245014476742516326422),(947,3383659),(948,3416427),(949,3481963),(951,8670956121723435049160),(956,3481969),(957,8781708649257825427669),(960,27716632626),(961,136901613240344),(962,1032550203062235828234526015529),(963,207274854793308),(964,66526627831833),(965,118761551593629),(966,9298140916629932441796),(969,66528037535817),(970,71032361864182091096711346),(974,15772442770),(975,8043600154838470156311),(977,563016481055932472),(978,100066833662009),(983,3137905),(984,117659959222418),(990,111230030598389572188110872),(997,117657945956498),(1003,15772180658),(1008,170428262178857),(1011,8080642284870048350391),(1029,9482711950605160300746),(1043,74960411403111618080604310),(1053,119860995530845),(1064,1720503712730833002),(1066,1117012562744901725),(1070,138550948339804),(1078,112161730027669),(1079,12214804537),(1080,972895730301067417),(1081,1071986469458452675),(1082,544983389372350514),(1083,9372081025201866506308),(1084,1153054011597381808),(1085,215509513912350),(1086,3210053249690054672402),(1087,2877989343313283760146),(1088,106664641708181),(1089,27716862022),(1090,185272944148510),(1091,2941049),(1092,3383607),(1093,202317723713581),(1094,2804202360970796040210),(1095,1062978719374139562),(1096,196820165550118),(1097,71939757254703061325463715),(1098,1139541013624758459),(1099,139103053766828),(1100,50583374045257),(1101,11437260579666835947561),(1102,93694961032856553415655449),(1103,3481957),(1104,130306155331784),(1105,846779546229530778),(1106,8154316667325106069658),(1107,3481959),(1108,2941239),(1109,3210084785883971903511),(1110,1135039059976437928),(1111,140201558532283),(1112,8707709975739732648100),(1113,140754468577483),(1114,1067474072664383642),(1115,15385719596536962973764),(1116,1630371791967707210),(1117,1630365194897940522),(1118,1071985917487964323),(1119,1076469725167837367),(1120,1342104578082299938),(1121,210022425903231),(1122,76170997623371307947630762),(1123,195718774595620),(1124,3383655),(1125,968391031363518614),(1126,188022327492687),(1127,188022595969103),(1128,69826371010610),(1129,3137879),(1130,66525151559718),(1131,66527835914278),(1132,196819963994185),(1133,208915598630972),(1134,4464621033075992297528),(1135,71938096822548198619160739),(1136,3383679),(1137,210022425870463),(1138,3416405),(1139,1148550412171329694),(1140,1657393389933256777),(1141,27918278712),(1142,9445818463005819003055),(1143,1153058408234655928),(1144,1121523864994226360),(1145,3416445),(1146,68727597662267),(1147,563016480049299512),(1148,572019282331656240),(1149,855786745887121558),(1150,27717001278),(1151,69827109019689),(1152,195721459277860),(1153,572004986935435334),(1154,139650796011694),(1155,3449209),(1156,981901272838471763),(1157,2629943),(1158,990910679573176521),(1159,1153058409979502793),(1160,28186746909),(1161,139104396091548),(1162,3416421),(1163,69827109437496),(1164,69827109281877),(1165,1134990677303566428),(1166,113262516822174),(1167,3137889),(1168,572017631990251552),(1169,3137657),(1170,1148521271623344282),(1171,196821105123366),(1172,196821105123398),(1174,25636626511),(1175,8080529691030267969683),(1176,972895730435399830),(1177,2892117),(1178,71939794188723605458084010),(1180,193521630388256),(1181,196819964059721),(1182,9482770506747238752425),(1184,3383639),(1186,572004986935361598),(1187,572004986935386174),(1188,25636626487),(1189,1121523864993988761),(1190,3137917),(1191,210564866211932),(1192,64685353606605971015630906),(1193,1720507011534602367),(1194,12618536833299245596754),(1195,8523817022),(1196,3407993),(1197,3121273),(1198,66526158331940),(1199,968391031161823382),(1200,121510263562434),(1201,9445872496305608679618),(1202,1153060609002741948),(1203,32342123319906909152313362),(1204,104576031414278396456689707),(1205,13135135722857952739382),(1206,563008783468109897),(1207,1245217),(1208,208915598762076),(1209,188022327492681),(1210,846779546229620799),(1211,8121057348),(1212,195720318197833),(1213,563016481458847800),(1214,1441182670775517215),(1215,508967238280863817),(1216,1441182670104338464),(1217,3210102804130772099097),(1218,1441185969377484837),(1219,195720653922372),(1220,391858251517845529),(1221,954863184950042678),(1222,208915598762044),(1223,195720251088973),(1224,196817279442985),(1225,208915598770261),(1226,208915598762069),(1227,11437801013271454957590),(1228,93694961019345754533543961),(1229,1751948089373245458),(1230,1477228511432826888),(1231,195721458982985),(1232,8523702310),(1233,1657386792527667248),(1234,1657386792662171721),(1235,69826572542020),(1236,1396148323836420118),(1237,68726657941564),(1238,210015244656747),(1239,196821105074246),(1240,963886880972759098),(1241,1148557009375559900),(1242,11806479191216354689049),(1243,11806488197316097802265),(1244,1148557009375559868),(1245,25636626491),(1246,193521630388249),(1247,8121057316),(1248,1531274456680013844),(1249,9187302805307043135638),(1250,25637150847),(1251,8560226109437798056007),(1252,24026931399),(1253,76776087785534667852079172),(1254,193521630543945),(1255,1531274456680013892),(1256,1531274456948449353),(1257,1657386792662171689),(1258,1022436976006627531),(1259,1540278906819895321),(1260,3088727),(1261,23623073817),(1262,22884876313),(1263,23019094048),(1264,414378999977271321),(1265,10920981429183024775176),(1266,8120926233),(1267,1153060608599883932),(1268,15705333907),(1269,2810167),(1270,196819963797539),(1271,65289927183393321821347976),(1272,1724929240522702916),(1273,3449191),(1274,3137895),(1275,3137847),(1276,196819963797545),(1277,25301082167),(1278,8523817015),(1279,23892697156),(1280,25636626545),(1281,8523817070),(1282,72241988714110318246510746),(1283,15704744083),(1284,9445881516148173267102),(1285,968391031162069145),(1286,140754602672239),(1287,188022327042067),(1288,196820165550150),(1289,9187446923243293974664),(1290,231454580334665),(1291,68725651243040),(1292,8523817073),(1293,563016481123303480),(1294,25569517678),(1295,572025879535648860),(1296,210564866080828),(1297,76775645045663053022716106),(1298,1616854396015837264),(1299,69826572542025),(1300,2892119),(1301,195721459277892),(1302,1711499815500619868),(1303,8523817067),(1305,72846488553457668425375913),(1306,1585329197415997465),(1307,60478978670662),(1308,60478978670665),(1309,767559397573063898854232350770),(1310,1477242806023561284),(1312,69826572566598),(1313,69826572238910),(1314,1017915782582255762),(1315,623994323983048643079346258044),(1316,855787295843999891),(1317,837767947586076827),(1318,8670992152169050259643),(1319,66526292549654),(1320,23019380846),(1321,15168135351),(1322,1657386792527724585),(1323,24026341446),(1324,23892107372),(1325,1148554810352271576),(1326,3210116308882407481394),(1327,1139543212782231701),(1328,128656686538949),(1329,1017920730653180050),(1330,124257901691062),(1331,1121517267924459668),(1332,188022326992915),(1333,1153061708514156719),(1334,9445854489602069692568),(1335,140202162634926),(1336,17114521774),(1337,1585317651268821061),(1338,139650796044462),(1339,1319068),(1341,13758865594),(1342,66526561083417),(1343,139103053717676),(1344,972895730502492310),(1345,1058450378654703779),(1346,8670825501939333439642),(1347,33852911673072115048103966),(1348,25636626539),(1349,210564866211900),(1350,208915598770267),(1351,9187383865151929393302),(1352,196271215050812),(1353,855787295844130979),(1354,1400997),(1355,14228349077),(1356,1053958868621434964),(1357,1540278905007923225),(1358,8670825501939333480623),(1359,3121495),(1360,1067481769782395051),(1361,9335110951675620638893),(1362,132507057873052),(1363,70729171052477563660419231),(1364,9445818463007429746864),(1365,1153054011328946352),(1366,4685981960860928032809),(1367,70730278001255318868762810),(1368,138552223965340),(1369,138553297895613),(1370,1144046262788145311),(1371,1612350796186968137),(1372,139654084813018),(1374,210019204644991),(1375,208915598762043),(1376,195721459228740),(1377,102265051635858),(1378,1630365194763722826),(1380,9298145405384407744667),(1381,14362927298),(1382,117659959230615),(1383,76171477184669074756173892),(1384,8892402629447102578844),(1385,72846562340430663319314588),(1386,119857237680274),(1387,106397278551261226790748185),(1388,1540278906014588953),(1389,777497073694332478412865028122),(1390,4169328977519896150044),(1391,8375794705192021311634),(1392,1044953874698936456),(1393,8781713157803979694253),(1394,11437260581316170539046),(1395,100066833408057),(1396,206720401211513),(1397,11275280441),(1398,188022595969046),(1399,32039412254177979615526942),(1400,186922681647181),(1401,25703366706),(1402,1153058409375260825),(1403,1022571721894742165034015277115),(1404,1153058407294886041),(1405,1144016572148334655),(1406,27505866598602031528951835),(1407,1153058408301519001),(1408,1153058408100192409),(1409,8781713157803442806930),(1411,24483552081083509158166556),(1412,4685743243139219906585),(1413,188573828218953),(1414,995415378645057725),(1415,69826572419145),(1416,409874300838477897),(1417,181974275031068),(1418,1080992566852010065),(1419,1657386792661942313),(1420,99139813315683128630083638),(1421,96721887745345894692323388),(1422,7932955736791659724953),(1423,193522435727433),(1424,193520154026057),(1425,25569230880),(1426,2877989335616702365714),(1427,229254281846834),(1428,14698602670),(1429,1153058409375523029),(1430,25234309241),(1431,13020651699),(1432,9187469458837173657752),(1433,202317723713613),(1434,93699647064366906251853880),(1435,193519751372873),(1436,130304812990620),(1437,216060276678700),(1438,12101424440460393652249),(1439,23623073821),(1440,23623016477),(1441,1441185969646010399),(1442,188022327517206),(1443,1071986469458256035),(1444,1080973869248602183),(1445,120410953072798),(1446,1153058408234410137),(1447,1144031967324389459),(1448,102266125508775),(1449,208915598581819),(1450,8707723493685574607012),(1451,131957099847791),(1452,16107167855),(1453,1153060609002537116),(1455,114912791191752),(1456,2892123),(1457,69827377725499),(1458,14462634706242028232770),(1459,66498779238544706291056787),(1460,188022327517254),(1461,7969822189045649948808),(1462,1715922041670615114),(1463,188022327386179),(1464,195721458720809),(1465,8523472969),(1466,900812292034797608),(1467,1139531116745236628),(1468,990910129816936596),(1469,990910129817329860),(1470,1657386792661917765),(1471,8670825501388973662362),(1472,12618473766404204675126),(1473,85772108750997),(1475,13624737989),(1476,1441185968840581145),(1477,1558296054712672282),(1478,1603402428120211564),(1479,990910129817362633),(1480,1459212463790161989),(1481,1148521271623344298),(1482,11806479187917081387033),(1484,106665178718354),(1485,1342104577746755623),(1486,563012079788154921),(1487,855786745484386458),(1488,8154307660125851435165),(1489,20871528498),(1490,25569361988),(1491,117661570228421),(1492,990912328102273181),(1493,75264377018611734270156972),(1494,9445872513348911407301),(1495,9445872493556225515707),(1496,23018913830),(1497,120960977592474),(1498,25569148978),(1499,1121515067961442473),(1500,215425143324293539857892040722),(1501,508957341266911305),(1502,7010591510958326489251),(1503,1153058408301404313),(1504,1153058408234295449),(1505,1747420847360221218),(1506,103366643761311),(1507,11437553313642615029798),(1508,1585329197415997472),(1509,208915598770235),(1510,1540278906819895327),(1511,89620667891861),(1512,12175256455500821782597),(1513,12175351037690066329669),(1514,47834259333170),(1515,7748737179928536990979777603788882),(1516,1139531116543770772),(1517,1711436585125912645),(1518,229256563884123),(1519,9187564044323074261144),(1520,25569468471),(1521,1787975785941057554),(1522,9187564044324349452482),(1523,9408897926320587399322),(1524,1144045709810909342),(1525,8781708649256550097071),(1526,1657386792661884976),(1527,1657386792661884969),(1528,23019380791),(1529,1531292598890307604),(1530,1711436583985127484),(1531,1612336500253843497),(1532,1441184869865873447),(1533,131402915176610),(1534,6789226075724734283926),(1536,8892393622247847977167),(1537,1531292598621872196),(1538,38386272807148184370774044),(1539,1153061708312830135),(1540,8560194582591139020881),(1541,14094456515276537757758),(1542,188022595969094),(1543,188022595969097),(1544,117658147291287),(1545,25502392365),(1546,1148557009375551678),(1547,84628017358724685541613588),(1548,2804202359321729925138),(1549,210015244632095),(1550,851282594758877330),(1551,131954080358574),(1552,981897982089142466),(1553,64382716206256697879199880),(1554,8117526769666905833618),(1555,130305551278274),(1556,103914050592914),(1557,8117526766917656969362),(1558,995399983804268701),(1559,4169315483214023999516),(1560,616564567499791583493427069064),(1561,1080966177365491772),(1562,16108044399),(1563,1080992567792304210),(1564,8634031089683906158676),(1565,1153060609002799291),(1566,11946778787),(1567,1630365194897940554),(1568,1153058409375260841),(1569,1153058409979240617),(1570,534854781291855223646099546248),(1571,15167840403),(1572,130307363242181),(1574,124808261599429),(1575,9372062984418836676735),(1576,24764055620),(1577,508967238280806468),(1578,508967238280847433),(1580,990912328102273171),(1581,124808798503109),(1582,28253732934),(1583,68727060791364),(1584,74961407666922430445822099),(1585,990912328102264981),(1586,208915598639181),(1587,195721459228708),(1588,8080520683831013228691),(1589,959373384130732181),(1591,103371791617131180762742839),(1592,124808932737223),(1593,124808395817159),(1594,70125667485961969869537416),(1595,11806479191216153296941),(1596,25636626479),(1597,1540278906819698713),(1598,544986138285875268),(1599,1148520721666203798),(1600,1121523865061089433),(1602,1153060609002922204),(1603,13624737991),(1604,69826370789417),(1605,1747458785142210588),(1606,25233924137),(1607,25636626463),(1608,37781809897339770271678492),(1609,193521361985568),(1610,1441211807900737568),(1611,62127306252313),(1612,4686036005154961473596),(1613,107212853936277),(1614,28254199878),(1615,23690313796),(1616,1657386792662163504),(1617,195720317820963),(1619,8781713157805590405283),(1620,990909029500002452),(1621,572004986129989654),(1622,1148520721666203814),(1623,25703448656),(1624,1080995317913600191),(1625,1153061708111470767),(1626,5050790465048302566615113711018138),(1627,138551150084245),(1628,65289410679062857648423062),(1629,7010591510958326538409),(1631,16107151469),(1632,1441220604195168281),(1633,1441254147555000445),(1634,9408893440865653530778),(1635,1080966173539803194),(1636,1950160905447866493),(1637,1715973724824600701),(1638,1135028616360984749),(1639,1080966177365491837),(1640,563009333223899186),(1641,563012081667448882),(1642,12483739699),(1643,495455338477822025),(1644,25637109887),(1646,15704514681),(1647,108310284869724),(1648,572025879535640668),(1649,896326019355865056621791903851),(1650,17113456723),(1651,16107167869),(1652,17047617661),(1653,17047175336),(1654,563012082002993225),(1655,1135023666812919866),(1656,1724947384276541525),(1658,7859114702455939711123),(1659,104575478007447636331159603),(1660,12483272765),(1661,963877533245440151),(1662,7637866384454172639403),(1663,24093122673),(1664,860289794953273506),(1665,71939794188730202729169068),(1666,5192928280801351725911869157114012),(1668,986405430141468826),(1669,819742003801809045),(1670,9335124487216131555484),(1671,140202162512055),(1672,25569230879),(1673,1144046258962169919),(1674,130306423758996),(1675,633902376736029476273035395222),(1676,140202431070382),(1677,17114554542),(1678,7932955736241568293017),(1679,12684927138),(1680,121510733455532),(1681,9335137999664885350570),(1682,990909029500002451),(1683,92367500550254),(1684,132507192090782),(1685,106663500767381),(1686,5131989433243117727418520215707794),(1687,631414104466799863026458869906),(1688,1148557009375371451),(1689,208915598811227),(1690,1139532216055341243),(1691,626468994619286449688080244892),(1692,139101912670395),(1693,65289669010057028514939032),(1694,1441214007326613529),(1695,6490650872100227161862114742992924),(1696,1148554810352115913),(1697,100065759666233),(1698,1121513418693992617),(1699,136901614297225),(1700,77682376290325531360313508),(1701,72544109294885952004866184),(1702,584378731273516566066379456674),(1703,77380144857964063808143528),(1704,927846539149631662),(1705,113262516986039),(1706,8781713157805590667459),(1707,7010591510958125162646),(1708,77076953956169401547169942),(1709,972894630654967954),(1710,7010587004609718722710),(1711,1148557009375183023),(1712,14351828114618972332050),(1713,986401580642582683),(1714,131949784694852),(1715,633902376735997948326663405718),(1716,614076899398386930474187800738),(1717,1878051627853299780),(1718,12544767872495180750916),(1719,1053963273782206618),(1720,196819762405414),(1721,15235350727),(1723,842270998262964375),(1724,2924825),(1725,1139522868595876012),(1726,1117024664688181316),(1727,1139540462862434491),(1729,1144046262451830822),(1731,9372085536505726861532),(1733,11946746019),(1735,195728774242372),(1736,1058450378587398298),(1737,39549320100205198233345256197312585897),(1738,65289816507423682427240584),(1739,1612420623699198152),(1740,1616860993286922313),(1743,1135039063197163588),(1745,11073953860),(1746,572025879535648853),(1747,1144046262452666568),(1748,8634067138823836876949),(1749,1144046259231064189),(1750,188022327517257),(1751,9372081033455855141048),(1752,1062978719843868847),(1753,139650460352638),(1754,206720401080441),(1755,72544183207967434388529236),(1756,544996031809904681),(1757,138554573144173),(1758,9298240005711566766142),(1759,71939794188731302441877650),(1760,7969961822627082551445),(1761,1135039063196926020),(1762,529895767542884520472601673883),(1764,932350138709885086),(1765,529900603504439915668638515355),(1766,8707921672961711890605),(1768,9408902456310104449197),(1770,15168135315),(1771,1612350796186705961),(1772,986394983572717723),(1773,8117553791814291906722),(1774,106663500800151),(1776,131954818482328),(1777,1062978719843958959),(1779,1135035757481656431),(1780,1148554810351902895),(1781,900822188578897983),(1782,968380584794800279),(1783,8855491097757337100342),(1784,940942638015984523951876931676),(1786,12618626906392110891114),(1787,589330793994158900944882360507),(1788,1080966173674037306),(1789,25302122558),(1790,8117553783566612283539),(1791,197370860888126),(1792,8707921659766834151599),(1793,71938096854073946102120617),(1794,208919692550236),(1795,196824796561518),(1796,1148549312391266462),(1797,1058466322579832990),(1798,140202430947515),(1800,72846488553450519318053022),(1802,71939794188740649968591021),(1804,14094456518576549838975),(1806,1053942376886517823),(1807,69826572116009),(1808,8117553799512148492474),(1809,986400481130938523),(1814,210022828949631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264998,get4 s2264998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37341b88367165d 0x37c21b8cb9f0bfe 0x36ec45b875f174a 0xed41b380311ba2) (w 0x12bc25b835706e2 0x13d4279804d0962 0x11bc26c8469086a 0x172c05681471a42)) (q (w 0x210c4e7884e86e3 0x227c33d87a9145a 0x378c6dd851b0eb2 0xd5c1b88c5b0062) (w 0x51c257840b096e 0x2b427a84f30b96 0x273c227869e86e3 0x180412387f50fe6))) (q (q (w 0x18ec17683b5069a 0xdc444b84d70cae 0x51c25b8357015a 0x272c43b40ad886a) (w 0x378c330861d04de 0x3134594848b0c02 0x102c25b83570d46 0x2b427785cb095e)) (q (w 0x51c26b8469086a 0xdc41b3853486e3 0x51c258804d1a42 0x203c0b98d8286e3) (w 0x102c1b943b58fca 0x370a1b9c371028e 0x1a0c44b44eb896e 0xc40e78ceb09d6)))) (q (q (q (w 0xdc41b9853318b6 0x2b427784ed09e2 0x102c02683570b96 0x10d40a384b1095e) (w 0x2b64798e04809b 0x51e3ee8173100d 0x25420e7c43f1051 0x20221b8cacf11ea)) (q (w 0x2bea1b9c7df13f2 0x22c40c244358602 0x172e3878b3c8a6b 0x333233dc9af10b5) (w 0x2e7c6904709804a 0x1d666908c248e1f 0x31a23f2c94f0c8d 0x8946b1486984b6))) (q (q (w 0xb4a43bc25905b2 0x132441448b18962 0x34845d948b7906a 0x24ae0f782d091eb) (w 0x1924322859d1a25 0x1fe03f8008926f 0x1eda49fc06d10f9 0x73c2e949438ed6)) (q (w 0x216458a85d2929f 0x11e424d812692a3 0x2c4c5e849cb88e2 0xfdc0f080ef0836) (w 0x319c560898d1172 0x23cc3da875519c2 0x22e632287b30ed2 0x28c63da89071919))))) (q (q (q (q (w 0x28fe1b085790a35 0x21ea53cc4d11809 0x2aee33686ed1686 0x1104267812f0a19) (w 0x27fc026450d8cda 0x4242874ac786ae 0x19b438f887b0882 0x13346324acf803e)) (q (w 0x8b61168c76899b 0x146a57dc3dd0821 0x23cc48a857917b6 0xba4075862a960b) (w 0x1e6c33e879111e6 0x2c4e0e2802681d7 0x14a21fdc3fb0a35 0x1d020b8c1710b66))) (q (q (w 0x110428847418a26 0x23cc5828a78967b 0x24b432487ff14f3 0x5c43c8878f11c2) (w 0x2c4a5a1c797114e 0x2c4e16982d1019e 0x24545a18b710ffd 0x14325a1cc8d0f22)) (q (w 0xc2c43d86930e32 0x304c582892d0c92 0x1d2c0b88b431086 0x1e6447988a711c2) (w 0x32343c887970f1e 0x2d0e29d83950b9a 0x824496857b159d 0x229c470874b1326)))) (q (q (q (w 0x241c48888f3160a 0x1e443cb878f0f32 0x2d0c3ee87e90c0a 0x244629d83950b9a) (w 0x3c02a815b0329 0x142c3c481d50666 0x1a0414984b7112e 0x2a8c6bd400f8d26)) (q (w 0x56e12980559626 0x10420cac7ef0fda 0x654340c3dd088e 0x23fc4a4830b001e) (w 0xbe4496857d072a 0xfd428d400f8c92 0x1a4c38c844106c2 0x42628585070212))) (q (q (w 0xf7422384db0821 0x1d2c00741958afa 0x16cc472867911c2 0x1e443cb878f0f32) (w 0x3e1498c8d122e 0x252417c815b100d 0x1e3c40c88e10c92 0x6540078c8d11fe)) (q (w 0x56e20b8526801f 0x3e2be804d001d 0x1f6401382ef0c81 0x132c567803b03aa) (w 0x16cc08484b7098e 0x23843a58645125a 0x1e443c78799122a 0x173400787dd0c0a)))))) (q (q (q (q (q (w 0x15f40268195072a 0x3e106853b1222 0x111c1b584d50821 0x1432149c57f07ba) (w 0x1ffc48a8b0516e2 0xc2c43d86930e32 0x16cc470874b0c92 0x1e443c787990b62)) (q (w 0x1f541ca8b2d1a4e 0x313a1fac5cd0a76 0xbb409081850502 0xc022850309fe) (w 0xa946148bb3004e 0x11e424d812701f6 0x134320847116f6 0xa4c1fa84d70afa))) (q (q (w 0x3e29d820d001e 0x224a106cb6f06c5 0xc21fac51504b2 0x15fe278850d8396) (w 0x35412d84ed05b2 0x242898d548f13 0x3c3fe489387ea 0x19144fa867a801f)) (q (w 0x19ee42d85a71172 0x205a45cc8691731 0xf8c39d48ff8d8e 0x2724568473b8a26) (w 0x244628983e306aa 0x35324e4c5bb0391 0xc2567c0070a26 0x272628a8c011392)))) (q (q (q (w 0x2062084c8b70211 0x78c53c4ad19376 0x426084882894f3 0x24544ae8a7912f1) (w 0x1fcc4708649125a 0x1d2c104892d0212 0x1e6448a88a711c2 0x18143c887970f1e)) (q (w 0x3c3ff85310b9a 0x8260c080308213 0x1a4a084c1090ff9 0x12d22d1c5a30616) (w 0xf8c48880cf09b2 0x47c67a82f694f3 0xb4c27f8d211bfa 0x35412d8789173e))) (q (q (w 0x165417c83f50012 0x2b1c53c86450c92 0x1e443cb8915114e 0x336449181090c0a) (w 0x34845d441099246 0x242c08aa507c6 0x1ff2449c3f51126 0x9545de41098212)) (q (w 0x280e6f38a0294f3 0x15ec4df81e10c51 0x1e4448388f30b46 0x169c2d9882f0c0a) (w 0x248c3228649125a 0x42400785311406 0x168c33d88668b47 0x3012084c4a50212))))) (q (q (q (q (w 0x168e40c8b371682 0x24b42d98deb1376 0x225c0ea86450c92 0x280e1fa80088cf7) (w 0x25e44ae81e30b45 0x1e4448a89bb102e 0x16cc49687990e96 0x1e3c47086490c8a)) (q (w 0x36b43fa45a38c0a 0x37342ff82d692bb 0x19ec5a1c2ed038a 0x1e3c3cc88e10e96) (w 0x135c25784b10c0a 0x18fa33dc57d112e 0xb0c320463f9a72 0x18e25aec5ff0aba))) (q (q (w 0x1541ee84110bd6 0x19242ca82f916ba 0x23842be804d0c8a 0x15633d86050f1e) (w 0x1e3c47085a315a1 0x15629880550c0a 0x192455e82f905e9 0xbb40f6855d0bfe)) (q (w 0x23844888afb004e 0x18143cb878f114e 0x11e42f585e301f6 0x13402a86410c72) (w 0x156298867b0afa 0x225c25784b11685 0x42402a800e85eb 0x2e6a007ccdd0ffa)))) (q (q (q (w 0x3c3fe40558d96 0x4264f48dd4801f 0x168e55285bb15c5 0x3cc33dcd6f08f1) (w 0x321431c891314be 0xb42488c4d712ca 0x86c1694ad1837a 0x2d7612c82d695c7)) (q (w 0x27225b8c1cb10d1 0x3c4004b85954a 0x1c6c0948b3c801f 0x1c6e343866d0d26) (w 0x2cf62fa8b5f0abd 0x276630589d91b59 0x2d7e41f833b1085 0x2e5e0078ce70ffd))) (q (q (w 0x20020abc1cd02ad 0x238449b4b97972e 0x2ef61ee8d389733 0x11c25edc5fb08c9) (w 0x23844d64bff8936 0x61a625c78f180b 0x68a627c219029a 0x5a4113875514b2)) (q (w 0x38b44d088f90f6a 0x34e431d4a598ace 0x198c66c8c5789b6 0x3c302878f11c2) (w 0x3c5cb8d87172e 0x1fe4625860498cb 0x328c35e4c4b8ff6 0x1754599892703ba))))))) (q (q (q (q (q (q (w 0x1e5c48a8779114e 0x2d6430289bf0f22 0x6242c180dd0ff6 0x14dc5cb8c650aca) (w 0x3e0078c4b001e 0x13744dfc8950c79 0x3c3fe4b978b06 0x312e6318478801f)) (q (w 0x1752007c00f1001 0x1de42d085290406 0x1846544203914e 0x31a61ee8d0498cb) (w 0x1952636c8ff1069 0xf7457d8df70bd6 0x31de02685b7004e 0x39c38d82050fb1))) (q (q (w 0x113c4668a3f0d8e 0xe8c363881a81cf 0x14642bd80e6840b 0x239448a83710c62) (w 0x25043cb88a70cf2 0x19f43cc874b0f1e 0x1e4447982050f36 0x1ac264806b0c0e)) (q (w 0x816102884e81cf 0x23fa1b8cc69004d 0x293238dc835116e 0x15742af83e1115e) (w 0x3c47fc5b7038a 0x35240df8d1a947f 0xbcc2db8b4702c6 0xc2634c00f147e)))) (q (q (q (w 0x13cc32a84f516aa 0x2d1c0b182f318d2 0x2d1e0078a3f0b6e 0x13d413884af1365) (w 0x2d1c32c84f30caa 0x9c600785b7147e 0x12bc58985ff1015 0x22c25a3c00f0ca2)) (q (w 0x8c14785ff0ca2 0x1952458c00f168e 0x31a62798b47915e 0x3c2db8ab31162) (w 0x15742ff82d89163 0x16dc328850d1907 0x2d1c00784f509e6 0x22c463b80cf09e6))) (q (q (w 0x22c6138800f0b6e 0x19640ca88970c7d 0x14ec026800f1162 0x3814035419584e2) (w 0x157c5a88d690c7f 0x9c2ff83dd1a06 0x2b3c00785b7051e 0x1e444798271032a)) (q (w 0x18fa147c4b7165a 0x14408e8e11063a 0x16dc680855d0bfe 0x2cb43c888f30012) (w 0x206231fc4b7159e 0x1a466a8b45132e 0x8642ff80511ad2 0x814018880b0abe))))) (q (q (q (q (w 0x13cc27784f5095e 0xa3c07a80fd0c7e 0x222457585b70012 0x9c4567878f1282) (w 0x654596879111e6 0x54c300480b801e 0x1952458c5150aba 0x202c07a80fd0c7e)) (q (w 0x3c2db88b1051e 0x1f72147c19504e2 0x18fe4c588750f0a 0x1fca3c2c7871659) (w 0x1db4335824f10ea 0x14ac20f85b50706 0x5a43c28cef0a52 0x1e5c453853d044a))) (q (q (w 0x1e44479820503fe 0x38123b6caeb165a 0x91c12b806b0c7e 0x8143b685590c02) (w 0x13d427786510062 0xcc06684f3096a 0x1e444798aeb0c86 0x1e3c4448797114e)) (q (w 0x13d44e4463f965a 0x17b431f876d8012 0x9c56785b70b9a 0xa3c138804d0d02) (w 0xa3e007853b032a 0xb8457280e7028d 0x1ac7028cef1316 0x13d417c8031063a)))) (q (q (q (w 0xa3c27784f30caa 0xe5400785b70b9a 0x1e3c4448aeb0a76 0x2cb43c888f3032a) (w 0x39c44b89b281cf 0x346a073c00f04e2 0x2acc49a81958396 0x65464142718b6e)) (q (w 0x19441388c77019e 0x16dc63485b711fe 0x383460a4195801e 0xdba0cac00f032a) (w 0x210a138c51307c6 0x13243f9428f9b5a 0xa3c31fce0506df 0x250438d84ef040a))) (q (q (w 0x18143c8878f11e6 0x39c298800f0cb2 0x8c1b8428f832a 0x17d459e8449037e) (w 0x13cc27a80310476 0xa3c0ca80e70a62 0x17d2073c00f0b6e 0x225c26d823d0892)) (q (w 0x8c0128370832b 0x1c9c138876c851f 0x39c0078a3f1a42 0x12bc6e880308d03) (w 0x1c6e27a84f31a42 0x4d23b6c1bf1a91 0x17c23981010936 0x1db40138787819a)))))) (q (q (q (q (q (w 0x9c401882930012 0x13d44e481630e36 0x39c026853109e6 0x3c32c868105e6) (w 0x181405687909017 0x1db40df8196815b 0x17c23c41978bda 0x240cb80270edb)) (q (w 0x1c6c1388afb0062 0x13cc27a86511392 0x1a04179880b0a76 0x3c2db86590bd6) (w 0xc20cbc0e7009a 0x11242fa880b8476 0x2d5432a48b18a76 0xdc247fc2f30b6e))) (q (q (w 0x9c400488ff0f0e 0xc44e4816305e6 0x16dc02688b10a62 0x1c6c27a84f3051e) (w 0x1a0400780e7032e 0x39e07381971222 0x1fba0cbccb30061 0x1e44479828f9796)) (q (w 0x1814340c7ff06e3 0x1c6e073857d0aca 0x346a3c3c3191405 0x39c2f2871b14d6) (w 0xec43ff40e7801e 0x22c62b587f88e37 0x4c460b48ff9796 0x280e3e6880d132f)))) (q (q (q (w 0x28fe30288b106e1 0x28fa47fc8ff0fdd 0x1964567c7ff01ce 0xc7432a4afb801e) (w 0x29125a8c5bf168f 0xf9c002800706a6 0x225c2c48194948b 0x15944bc87f2832b)) (q (w 0x18143c889151366 0x13d447381950fe2 0x2b3c488853b09e6 0x1fb20cac00f15f6) (w 0xc43f08d5f063a 0x1e3c44487ef0faa 0x14c427984f50c0a 0x6560078acf032a))) (q (q (w 0x1fe44d9c9710ffd 0x181c3c888f3159f 0x23cc4d94afb90de 0x280c42449b38f22) (w 0x213c4cb87d29407 0x1542954c159026 0xdfc17385450d0e 0x267c4c6856b099e)) (q (w 0x26cc3f887ff0fea 0x1e443b488f3122a 0x1563038797114e 0x98629582610f01) (w 0x1fca4cfc9b31659 0x141f34c69932a 0x12d40118d2f18ef 0xc469082f70432))))) (q (q (q (q (w 0x372c5cf82d305b2 0x364c0184c8384a6 0x323629d898d05b6 0x388a652c87f0a55) (w 0xf1c20884b5191a 0xa9c4d98055096e 0x21bc3c888f3009a 0x14ec64187f90ffe)) (q (w 0x1bfc1064055801e 0x7846c7868b0fea 0x23cc4c6891518ce 0x363c4c683f701de) (w 0x267c3ff88f3122a 0x1541ca85310ff2 0x18143c8878f1282 0x17ac0ca80e708c2))) (q (q (w 0x19642f285ed0bc6 0x194427784f509e6 0x23cc6344055801e 0x1fe43ff86050f22) (w 0x3c32c80e700aa 0x39e258870e80ab 0x1c442a18bd30a89 0x7841688687035e)) (q (w 0x319c1fb82db01de 0x25c4560898d0ad6 0x6545358030841b 0x3c02a84f509e6) (w 0x65618b8a0880ab 0x14ee41c8995109d 0x195202ac0550ff9 0x12bc64245e38b7e)))) (q (q (q (w 0x1e9a2f2c21b1a46 0x1da410645eb98ba 0x39a106c91511e6 0x224c39385ed84b6) (w 0x1bfe68d85bf0632 0x201a387c3191abd 0x51e40c814715ca 0x1c9e3f088a91321)) (q (w 0x474059489386fe 0x92451d41138226 0xb401585c8823b 0xfee1fb83fa933f) (w 0xce410081050da1 0x70c0044201866e 0x26ce14a87be8da3 0x282661a8ca10ff5))) (q (q (w 0x190251dc02d1b91 0x265c3e14bd3864a 0x1f3262ec8031036 0x8c1f34c698262) (w 0x2f2c17d86b89907 0x204435cc24905c2 0x328649d8694991b 0x20d43f488931025)) (q (w 0x27cc6504893904a 0x169c4224ca18dbe 0x169c41b4ca9907a 0x10ec4004cbd905e) (w 0x336e002808c999b 0x207c3f187271019 0x19de33b893a8e4f 0xea40fc9f704d5)))))))) (q (q (q (q (q (q (q (w 0x1d744fc493b8a5e 0x165c42f475d93a6 0x32841b949f796ae 0x103c2c94ca193e6) (w 0x2ad60168ab499c3 0x1a4210fc21f030d 0x33fc494469186be 0x36643fc4ce786fe)) (q (w 0x33ce3fd87f11b2e 0x274a556c5671559 0x1a7c2314cf58ace 0x33fe0448bfc8d3f) (w 0x1fe2680c9d30fa9 0xb6c6194d038ace 0x1fd43ab87f09a0b 0xd7c34f47578fe6))) (q (q (w 0x349e67889489a0f 0x1ffa6a4cccb1c09 0xa7430f4b6396c6 0x1ffa6aac4971a9b) (w 0xa244cc4d6399d2 0x2d7c42249998492 0x242e485899896bf 0x1efa6b4c29d0c35)) (q (w 0x116c4cd4d758512 0x1e8447088c29337 0x35ee40084c91c0a 0x1122062c6b10189) (w 0x7cc554c5f91552 0x137444b89130c76 0x159c62a4d8189b6 0x1f1c4cc880698ab)))) (q (q (q (w 0xd4c28b4d839072 0x30261ba8c089b0b 0x21ea5dacbb51c09 0x2fe42944d878b3e) (w 0x5d42944d898b42 0x4a428541758b42 0x363e21b85069b1b 0x1a1c43d81750ccd)) (q (w 0x7ec22e4d938cda 0x30861a58c2088bb 0x33f25e8c3ed17a1 0x135c2384cfd805e) (w 0x10d615384349b33 0x2eaa569c51515a5 0x170c3c34bab83f6 0x168e01085a28f0f))) (q (q (w 0x141a632c4d918c9 0x11bc6d44d9b8972 0x2a9e0158aa69b3b 0x272a6d0c02b1b89) (w 0x95c67f49cb89ae 0x240e1c2890299ff 0x2c4206dcd2d01b5 0x190c70c4b11889e)) (q (w 0x2abe55784709a5b 0x2eaa39ac9730e69 0x17344fb4bab88ba 0x2d0e2c28b4293ef) (w 0x33fa553c121154d 0xc06d4cff8006 0x436228810c81b7 0x296a204c4090895))))) (q (q (q (q (w 0x35a26d4c52d093e 0x31026b4c65d0a5e 0x165c62a4c418a66 0x178e32d85e298ab) (w 0x17de2fb88a10be1 0x357a450cdad1069 0xa5c6ab45e58bca 0xb8c66a8bb49b5b)) (q (w 0xc43ff85e30992 0x224c4274bb599ca 0x370e18e85e29127 0x2ed627a84f31769) (w 0x1efc1438d690fa9 0x33543f6898914ba 0xc42f18dc305f2 0x13d45da87f519ca))) (q (q (w 0x13245b14a5d89e6 0x1a6a5b1c8010ffe 0x1ed46218bb599aa 0x1fd466c844f0076) (w 0x29745b1865d1002 0x2d8e5ce87de94bb 0x233439a897d0b19 0x1b7c33c86b70dea)) (q (w 0x1f8414386e10dc6 0x95c047458d8466 0x127c0c0828104f6 0xa6430f86510062) (w 0x16235bc5331882 0x142c33381310d42 0x2dbc128824f1682 0x1a6c3a58c031382)))) (q (q (q (w 0x1e9c3d587250e62 0x1fd4264844f0d8e 0x1c1c3f846e18ffe 0x1f544c487bf0c42) (w 0xc43f681ff0b1a 0x30622c6c44f0ff6 0x263c28e82511682 0x1df43aa869b0e96)) (q (w 0x28dc4e983830eee 0x1b8e2b38597089e 0x1f522c6c58d0fe9 0x1fe461b86b70dc6) (w 0x16343fd80311966 0x113c27984f50cae 0x163652e86e10fea 0x200466a8af319b1))) (q (q (w 0x1fd43f9858d089e 0xa040b487608d6f 0x1ed43988b4500d2 0xa64400830119b2) (w 0x16343fd84ff14ea 0x1fd42c6803b14ba 0x1d722c6c7f30d6e 0x370c01846b78ace)) (q (w 0x1fba370c4f309ea 0x305a2c6c7fd0b1a 0x4c414489990d52 0x6a410981868d53) (w 0x37a468d46e3835a 0x1cd6301858d0e0f 0x233624f852d0c3d 0x16541fa497d8536)))))) (q (q (q (q (q (w 0x2976324864505f2 0x94c13e8cb50505 0x1ffc693880094eb 0x29d43f687f50fe6) (w 0x13fc08d811f0242 0x1734301858d0a06 0x22f40044af38e6a 0x16e61f085b90fae)) (q (w 0x316406a8ab305a5 0x10ec12983e10b72 0x192432287ed05f2 0x1ffc4008cf11292) (w 0x1cd457987f50fe6 0x10ee2e686030b1a 0x136c26e8d3916b5 0x10ec2dcc65d1876))) (q (q (w 0x338221dc6030b1a 0x222c34347098e12 0x31e460d87358d26 0x1d1c3bb87b5087a) (w 0x10f62278a37070a 0x144c445c3e30ac5 0x1e1e2e181cb0f0e 0x127c45ec5331a99)) (q (w 0x96c06a8be69567 0x344422947878f0e 0x13243fc8a2d186a 0x1e1c68d44538ff6) (w 0xcec4008453145b 0x16343f987ff0ff6 0x18e219dc43b0c06 0x27a434e445398ae)))) (q (q (q (w 0x113c39889d695e7 0x15c04c89c096b7 0x15e0988d8d15ba 0x132c55d830515b9) (w 0x8c4115843700ae 0x1ddc5048b330ba6 0xa145ad86f50e8e 0x188430d87ed0f7e)) (q (w 0x1fec3fc85331882 0x15e61a8cd70fe2 0x6340f5812b0dd9 0x1c4c29487bf031e) (w 0x19f457c851d131e 0x1fb43aa86ab13e6 0x8cc3ae87770efe 0x1fc402b87d51a02))) (q (q (w 0x1fd43f987fb19ae 0x10ec15387f9186a 0x114c5cb85650c46 0xcec301858d0cae) (w 0x10fc5128ab680af 0x94c4e140998b2e 0x192c19985d68257 0x1ed43bb87470a1e)) (q (w 0x4b6096850a831b 0x5c40b68c7b127d 0x4ac13f87d50f06 0x5a445587ed04a6) (w 0x27cc5a2892700d2 0xe0c1c2844f0e62 0x1d1c5a0843c82db 0x113c5ac8a3702da))))) (q (q (q (q (w 0x1fd43f987fb1002 0x180c2c6843b00ae 0x5b61c1852680af 0x30ea0b8c25304f5) (w 0x2e7c0e843059b02 0x113c26489e08677 0x10f61f18a228877 0x132e2c98ce11169)) (q (w 0x21ac3f48c891025 0x1c4e126866e8c07 0xb1c25a8d850c01 0x1e0e18b8a788eff) (w 0x180e4358de70c05 0x118c126824b17c5 0x122a3f4c7250d36 0x21452984ed18e6))) (q (q (w 0xbd4138486b892e 0x160c3198ba885eb 0x96c00483e305ea 0x247413f42f584b2) (w 0x1714044831509da 0xa643eb85150012 0x18022e2c25314a6 0xf7462c48b585ea)) (q (w 0xca2511c6371a72 0x21a416981cb09e2 0x145400480d51446 0x171445a85ff0a26) (w 0x2e5c229486980ae 0x1862434c869156f 0x2d6e2498abb8a66 0xb5a45ac8b5156d)))) (q (q (q (w 0x35451184ed0afe 0x15fe55b85ff0f3a 0x13b46a9479d916a 0x22d6129829b163a) (w 0x1e7602b879d0ffd 0x264e4c98b990f41 0x2002511c1fb05ed 0x288c16882531326)) (q (w 0x33c0e585630446 0x159438484b51652 0x197c31183e3087a 0x24da21ec79d00ae) (w 0x7dc0b347099442 0xc416d8b709327 0x200427684f10e12 0x243c484ed1aa6))) (q (q (w 0x132421e85130a2a 0x201a21ec0570f3a 0x1f742bf8c8914a6 0x2d7c422859d10d2) (w 0x10f602b843d107e 0xd9432083d91a71 0xb4c07d806686cb 0x22d4044831300a2)) (q (w 0x247c544457f81aa 0x15044a847098a1e 0x1ecc3db87690ef2 0x217a3cecb571a5a) (w 0x21a6432883718aa 0x8dc15e819f0169 0x12c403281330d06 0xa741b284dd112e))))))) (q (q (q (q (q (q (w 0x6741658224833f 0x2d425a81af0342 0x19453b83c70a86 0xc94319879d12a2) (w 0x1da43bc819f0aca 0x2ca469687b30f6e 0x180412c800909e2 0x252c299886b177e)) (q (w 0x1965ab8057053a 0x67e4068567101d 0x1e7415ecd030ff5 0x31544024365878e) (w 0x31543f8479d901e 0x25445b7c7fb163b 0xb043208b718aca 0x4cc05a81a111be))) (q (q (w 0x68625a8a97019e 0x18dc3198b55173d 0xd940d088970962 0x34b401887b70ef2) (w 0x52c0aa84ed09e2 0x21a45ab84e70a2e 0x104469c414b8bfe 0x6f416b41a18c82)) (q (w 0xd9644b84b10c6e 0x1de41b28b710341 0x2ca42268d2d0f6e 0x17fc0a58353069a) (w 0x21ac5df84e700ca 0x252c299886916ae 0x19621e8057053a 0x2e6c460814304d9)))) (q (q (q (w 0x10541e887170da6 0x52e2ea85d30462 0x1f52136c79d1019 0x32243f143d1850e) (w 0xed42b38d00882b 0x34b420a87b70ef2 0xed645a8b570fda 0x1fac42f89f70d6d)) (q (w 0x22d41da8865102a 0x19621e805700ca 0x1edc2998779129d 0xc1c14e8c0b1296) (w 0x159c45a88071b6e 0x20fc422883d1952 0x19621e805700ca 0x32ea1dacdff135d))) (q (q (w 0x2ca4226c2530626 0x1b4e02b86b78532 0x20bc3e68c970fc5 0x18d4671479d90b2) (w 0x5543bf47eb8aca 0x19041768245044a 0x19143d987690fd6 0x122c1b282730f3a)) (q (w 0x14e463986190c3e 0xc4c2768a5304a6 0x9165ab80571652 0x5c40b489a10ff1) (w 0xd3463a42738626 0x54414143658782 0x103462d477f95be 0x184c2298409077a))))) (q (q (q (q (w 0x294c122827306ca 0x15c59484ed002a 0xc4c3bf84891002 0x94c52986d31652) (w 0x19421e84e700ae 0x27cc49487fa848b 0xdd44008d2d0f6a 0x914278808d0916)) (q (w 0x19621e805700ca 0x2112122c26d100d 0x2c54287426d90d2 0x78c446427398d2) (w 0xd7c46383790a36 0x263c5a08b1d1062 0x4c438441e388aa 0x78c41f87c7039e))) (q (q (w 0x2d5c29389ed04e6 0xd7c2e58bee83c7 0x20bc3e687e3162a 0x1fcc5ab8b6f10b2) (w 0x124c13684970d6e 0x10f402b810900ca 0x27cc3a581e28813 0x1ed43d987b90eaa)) (q (w 0x124c12284971a5a 0x124c136840900ae 0x10f402b810900ca 0x2d5c6d287fe80cb) (w 0x1945af88011b76 0x3f40334065887a 0x1e5413a87e683c7 0x149c1ba87410916)))) (q (q (q (w 0x1ed43aa89f3158e 0x20043fd859d0c8a 0x91614c80570c3e 0x86c111888b0011) (w 0x17fc12a8257064e 0x121c104827f0502 0x13b414c82450413 0x91602b806509e2)) (q (w 0x205c3ec8c970f85 0x252a13ac7fb0076 0x91429c82750536 0x2eda122c06500ae) (w 0x19467542758532 0x9142498275064f 0x2964139424580ae 0x38b43dc874b0ff6))) (q (q (w 0x214139c01704da 0x27cc29383750916 0x9b45ab8e2d0f6a 0x9b614c824500ae) (w 0x15c136849704e5 0x9d2122c299048a 0x91602b82450926 0x33aa136ccff1b29)) (q (w 0x143a122c065048a 0x2cdc1d081df001a 0x1d2c3f8835f087e 0x1edc3dc870b0ef2) (w 0x16743f789bb0f6a 0x62440087f30ff6 0x26dc3df427380ca 0x1fb418382668743)))))) (q (q (q (q (q (w 0xdd424580690813 0x187a21eccd51252 0x1b7c4f9843d050a 0x1fec40089530f6a) (w 0x15c13984930a66 0x200a032c24500ca 0xc9a122c7d91912 0x1014225406580ca)) (q (w 0x142a139c3c30782 0x10f6264832792de 0x1ee43a587f30ffe 0x139e32e8c4288a7) (w 0x1fe22e5c8b10c4d 0x1ffc26487f112da 0x171427386b78fe6 0x172a369c05700ca))) (q (q (w 0x1c7c22047098992 0xc1632e83048e3f 0x1b8a3cec9490fd9 0x9641e547cd82ca) (w 0x1ee43a583268797 0x13243f5c79d0fcf 0x14bc6aa83050ffe 0x1b4c03287f300ae)) (q (w 0x23454043059002 0xdbc31546d38012 0x192416d87b311e6 0xc417c821b05ae) (w 0xdbe3c4825b01aa 0x1ffc27684f10da6 0x17141e5890f0cba 0x14bc18284931aaa)))) (q (q (q (w 0x238a2e2c05700ca 0x243c13a865d08a6 0x14bc18284931aaa 0x20042e2805700ca) (w 0x114e32e8ab6860b 0x264446383791831 0x1f543f8857908aa 0x1d544f988f309a2)) (q (w 0x252433f87b50f66 0x221bcc4c90fda 0x13b412980310afe 0x94c3eb83cb09e2) (w 0xde43ff445580ae 0x1943f9845308aa 0x16e435b4379860a 0xde6400837900ca))) (q (q (w 0x32f43ed8c891009 0x17bc10b823e88a7 0x12243bf42178bf2 0xd94084838d1aa6) (w 0x94c5298d4708aa 0x124c032852d0c3e 0x2faa1b2c05706f2 0x144c1f18b290b76)) (q (w 0x20041b787fe86f3 0x13b427883790012 0x15c03285b90796 0xde657182d686df) (w 0x1ecc47987091871 0xdbc301880111c6 0xd9403285b9060a 0x1ffc6bd87f2860b))))) (q (q (q (q (w 0x12bc2d1803086cb 0xdbe32e8c85112e 0x14bc14c82090c3d 0x33aa104c4f109da) (w 0xc140328209060a 0x139c675420980ae 0x8241b2830500ca 0xdbc0324209860a)) (q (w 0xd9602b84f109da 0x2af43d988f30c7d 0x12d21b7c8010ffe 0x29ec48980f3148a) (w 0x91222ac63d0c72 0x17d42ca8db30076 0x244c297863b03e6 0x137444b8d810892))) (q (q (w 0xd94487845509b6 0x194104836f0cba 0x19602b830509da 0x82611d81810355) (w 0x192122c493176d 0x210a02bc05709de 0x14e430c43059142 0xdbe0fc816486cb)) (q (w 0x11561418c1105b1 0x24ba244ca8b0c91 0x22e41bc457f84b6 0xb640f98ac88b73) (w 0x171612c887705a2 0xc4226c2990899 0x180e4a488068bf3 0x18fe2a089430c8d)))) (q (q (q (w 0x2ac20e0c1c105ad 0x16042ae46b78046 0xcec16c4709838a 0x1ffa3bfcb2f0677) (w 0x19123c4c8f30c4e 0xac3bf48159442 0x21a622e85f28eff 0x205a435cb1b107d)) (q (w 0x21de40c89b10d22 0xa3403987651321 0x291a146c37f02e6 0x162c026476599e6) (w 0x186c24c85389143 0x11e245ac29f0c3a 0x126455d48b9998a 0x1d9645a876511bf))) (q (q (w 0x15fc11789e90d3a 0x2eb461548b589de 0xb52497c4d70c7a 0x33cc3ff49439852) (w 0x87445a892f09de 0x1346ad494f8446 0x253c24c86190b16 0x87411188b5125e)) (q (w 0x2ddc4508476916b 0x9422548a18c32 0x14e40268759077a 0x18c2497cc710b16) (w 0x97416a82db0bd6 0xef41ba8acb000e 0x12dc26a84b10896 0x162c3ff804d08e2))))))))) (q (q (q (q (q (q (q (q (w 0x24bc30085391b76 0x2945808619177e 0x2284030805d0c3a 0x2eb46cc40a5893a) (w 0x13bc45a849d014a 0x2962ca8223043a 0xc7418c822f0ec9 0x12745df88ac8447)) (q (w 0xc6418e822f0446 0x296052865509de 0x320a111cc490099 0x11e4631806306a6) (w 0xd4c25b8d4886a7 0x112e4f489111126 0x1a5a318cca10f4d 0x1214285866f020e))) (q (q (w 0x25cc2d48ca308b6 0xd641bf87270a56 0x2cd431886950a36 0x1b7c39889f30e96) (w 0xec43d387ab0eaa 0x14bc111844a86b3 0x11242b288ec8897 0xd6625b84d506b2)) (q (w 0x18c6488889303fe 0x112423c83fd18c5 0x1c9e2fb85f5009a 0x1aac33e89b518b9) (w 0x1d963d287a70f5a 0x292c45c804900c5 0x1e9431887270b22 0x14bc015844b0c02)))) (q (q (q (w 0x13bc2f182150bee 0x35045358dc30b7e 0xd62225c0a51222 0x127430e8aaf050a) (w 0x17dc29788930896 0x370c2f184ef042a 0x24446a08a6b0b7e 0xc82052c1ff014a)) (q (w 0x34621acc65509ea 0x17ec4c140a5814a 0x12745df428d851a 0x29627980a48897) (w 0x16465c38c490ac5 0x1f0a2f1c7650f7d 0x200c3ec8817051a 0x224c2f18bcb1036))) (q (q (w 0x11c423c8053093a 0x15942c08d210b22 0xd6410d8215167a 0xbe427784f31222) (w 0x2946a085b70caa 0x229c29543598dc2 0xd6638383588b03 0xd64297880b0bed)) (q (w 0x13cc6a085b709ea 0x16442af4359814a 0x127414f45e3970e 0xd6411788ac8c63) (w 0x1c1e2e088ae8dc3 0x1b860528a2d0dc1 0x1b84393ccb31a35 0x30c423846e1814a))))) (q (q (q (q (w 0x1dec2c8814f0292 0x52628a81c90c02 0x213a0a7cccb051d 0x209440987d30d52) (w 0x164423b8053029e 0x8bc3b7855f0aca 0x17fc28983228b23 0x1d96258877b08d6)) (q (w 0x2f2c28e8d7918b9 0xdb423c80531996 0x5940fc8025111e 0xa1430b81a702b2) (w 0x5c27786e1014a 0x1474664875a8f87 0x1b843e181a302b2 0x1aa442547c3802e))) (q (q (w 0x14c2b887cf101e 0x17fc00484b300a2 0x331c6d8888f0abe 0x16443b287c30aca) (w 0x85400b814906b2 0x1b8451d891d0436 0x13d419084ef159a 0x237c3ff80a50ca6)) (q (w 0x1b84225822f0dc2 0x144704865480a3 0x14605284f309ea 0x2920a4ca290a1d) (w 0x1c9c028422f945a 0x3302028c0a5045e 0x203c42588211216 0x8be2b880a58f9e)))) (q (q (q (w 0x23cc398847d15b1 0x8bc0a743218f4e 0x13bc32d86570ffe 0x264406422f80a2) (w 0x38821acc80f1bde 0x15c405cc0b9096e 0x20241ac88050ede 0xd6624e880f100a)) (q (w 0x2423ec05d08ed 0x14542898c4d0b23 0x2dc25a8d090ef6 0x1fec2b8876f0d72) (w 0x2e21acc49d06b2 0xd644108817198e 0x2e6679849d0ede 0x127405c88bd1159))) (q (q (w 0x6fc11b82248173 0x8bc05c87fe846f 0x196c32b84ef0c9e 0x9743eb40b980a2) (w 0x22b2117c005000e 0x33ca1acc65b0cae 0x11d2329c0510cb6 0x3de09980f701f2)) (q (w 0x2e432d8a2d19e5 0x1d5448040f980a2 0xe14455814a8d73 0x22ec3fa832d0706) (w 0x224456285d51666 0x23242cb89ab1422 0x1dd43a888890ece 0x1fb43fc851b122a)))))) (q (q (q (q (q (w 0x36ec6ad83570ff6 0x42424c82a7094a 0x165c3ae87d48213 0x22f43f687fb0ff2) (w 0x28b424c8dbb0212 0x2e4028865b0cae 0x195c3ff84ef01f2 0x95c3e540b980a2)) (q (w 0xc40c0828104f6 0x3e627984f50ca2 0x38840c082371a41 0x1944327876f0062) (w 0x187c29c84f309ea 0x28b432d849d0536 0x14e2084c0510172 0xdfc3f8414b81f2))) (q (q (w 0x1e9c39887f5090a 0x348429a85650c4e 0x1a40228479096e 0x2412b8bfd04f6) (w 0x121617981630e82 0x24608825717f9 0x2e1c2348161096a 0x193c07c8391090a)) (q (w 0x52c30f84f30ca2 0x14432b8a2d0cb6 0x194c08480b907e6 0x52c14c8de08297) (w 0x194c028865b0212 0x195c3ff41098172 0x39a084c10900a2 0x30d4293414b84a6)))) (q (q (q (w 0x9ec2ff835506ea 0x58c17980090a6a 0x5ac690847700ba 0x12dc1d887a713e6) (w 0x35142c5804d08e2 0x356a0b5c4990c3e 0x2e457981090932 0x12140b587fe890b)) (q (w 0x194425780310296 0x13423884f309ea 0x2e408484990c3e 0x14432d86570b16) (w 0x14d6608828282d7 0x145c0aa815108a9 0x115618b8a5304a6 0x11546ce84eb08e9))) (q (q (w 0xa6c242835706ce 0x14432d865702d6 0x5ae05c81090932 0x1dec02e85130011) (w 0x2d222ac47108ee 0xd9c1dc800900ba 0x11413e40b588aa 0x121623b8d5b04ae)) (q (w 0x12dc3fd8cdf0ffd 0x2434e854d1c42 0x2d42428367009a 0x13d4328864f01ee) (w 0xfcc51684990c3e 0x196c05c810902d6 0x2b2a05ac0510cae 0x12646ad83c1000a))))) (q (q (q (q (w 0x144309829b0212 0x5ae05c80b51a8e 0x5ac2798ba704e5 0x126405a86131a8e) (w 0x2e4028865b0212 0xc5c0a5405189de 0x2e64e687f0816b 0x5ae3a581098ff6)) (q (w 0x2dd2052c0a510c5 0x162a242c5d313a6 0x13ae309804d175a 0x1fc2329cd6f08e1) (w 0x21a416a46e19346 0x12c40de82390892 0x2632393cd2109aa 0x1fb43fc8265065e))) (q (q (w 0x1e3c444879111e6 0x1ffc3cc874b0a1e 0xcb40c9432f95d2 0x1f541cc8265131a) (w 0x146c3f887ed0ff2 0x19e4444832f0ffe 0x1e5c3c7891511e6 0x1ff443786090f22)) (q (w 0x216c2b588668327 0xcbe6308470865b 0x2233cc6b707cd 0x24422f6c3190bda) (w 0x23cc38d47658cb2 0x4bc21c8b068e37 0x31b428585071b1a 0x1e443cc88f30e96)))) (q (q (q (w 0x1d9e3bc8d008873 0x1c6c3e1caeb11d5 0x216c04c88608f9f 0x365a04cc833109a) (w 0x18143cb87d3914e 0x202e5d7863c8fb3 0x216c43085670131 0x26602884ef0fb2)) (q (w 0x281c60e8bd31585 0x18f41928b388fb3 0x22bc168480d8c72 0x218e12c8031038e) (w 0x21244178bf70fc5 0x5cc4cd87de9093 0x21a609c86eb0d0e 0x91c077819303c2))) (q (q (w 0x8344c6856b18ce 0x1f3445785cb1092 0x941f486b710c6 0x229c3c888f3122a) (w 0x1f3643786090f2e 0x8f40d681f90be5 0x3bc434819283f3 0x15ac63383fb048e)) (q (w 0x21242e5820d131a 0x245447381f9115e 0x1e5c453879111e6 0x1f34224886f0c12) (w 0x1fb43e6802703aa 0x2a405387ff18fe 0x11c425180a100c2 0x13d427984a508f2))))))) (q (q (q (q (q (q (w 0x14404c80550eca 0x288c49540a789de 0x8e42fb85f30ca2 0x7e643180088327) (w 0x17ca1fdc3690d6e 0x9c68d823913fe 0x245447383fb0892 0x13cc43786090f22)) (q (w 0x14402a876509ea 0x9a3e6c3570132 0x193c1fd84490326 0x1f3412981950062) (w 0x1543b284f509e6 0x3164067809900a2 0x1ff405382af1ade 0x28fc3ff40a780a2))) (q (q (w 0x1ff405380990eca 0xc6439340a780a2 0x18120c9c4f30b7e 0x346c0ff81930872) (w 0x34840ea84b70eca 0x2640288055014e 0x89464e87a683ab 0x19442b281ef0c5a)) (q (w 0x17dc2f9882305c2 0x16fc11c819306fe 0xc4419884d10ce 0x13bc27a805503aa) (w 0x12dc04c876500a2 0x29c26a84491a42 0x4a4617409989e6 0x23cc47f806a814f)))) (q (q (q (w 0x1e4447985ca8327 0x2c6440741d58c12 0x1ec20c8ca487f7 0x25cc1cd8883007e) (w 0x1c341bf8a4f06ee 0x1e3c4a08797114e 0x1c341fd87f50c0a 0x1fba01fc6050f2e)) (q (w 0x43c2b181af0576 0x82c141807d0bfe 0x116c20c852b02d2 0xe6c44180690bf6) (w 0x2dc1bf8a4f12e6 0x318c5ec8357096a 0x1e4436b809509ae 0x25043cb88a70e1a))) (q (q (w 0x1fd412f86050f1e 0x318c5ec8357007e 0x388425187f109ae 0x160c6df410f89ae) (w 0x2e1c5ec805d00c2 0x28b408783dd07c6 0x14427786510c9e 0x128c3b743778132)) (q (w 0x13bc028810f06ee 0x264516864f0ca2 0x12d45c38bd8821f 0x18f42c180f301f6) (w 0x26426b810f0c72 0xdde3c38030821f 0xdc401385651605 0x11e43ff805d00c2))))) (q (q (q (q (w 0x382430283910e82 0x43c5168c4b07ba 0x26427784f309ea 0x394659880487f7) (w 0x20c441a88170062 0xfec251847081cb 0xfa1fdc05109de 0x28b40728357032e)) (q (w 0x26427984f50cca 0xfe028810f09de 0xfec25b87930ff5 0x26451680e5007e) (w 0x43c33284f509e6 0xfe02887fd00a2 0x2724004832f08f1 0x1d043ff83710aca))) (q (q (w 0x17ca072c6050722 0x2a94224855f03d2 0x136469084d5095e 0x13d41bb80e4821f) (w 0x154087876509de 0x13cc01f85b700a2 0x2bac19f40e58132 0x28cc3128505044e)) (q (w 0xe6c2198e050be6 0x1c343c888f306fe 0x18143cd867d0f2e 0x18141b887f50aca) (w 0x1ffc01887f10b6e 0x1d9427784f5145a 0x13cc01f805100aa 0xfe07283570132)))) (q (q (q (w 0x1ff204cca570505 0x1a0a01fc051007e 0x141b387591396 0x100c4e584b481cb) (w 0x31640fc410f86d6 0x39408783e71a72 0xc6427a84f3007e 0x1fb20cbc58b064a)) (q (w 0x1ab43fa87bf132e 0x7a66a18db50f32 0x14c69582190506 0xc12d8d250afe) (w 0xdac3ac80e517b2 0x190469c82ed05de 0x65c18c84ef007e 0x39418c830c81cb))) (q (q (w 0x126c23940e580a2 0x394018419780ba 0x3092072c4f509e6 0xefa0fcc02306d6) (w 0xc32113c537002a 0x1c300825d063a 0xc941a983e70c82 0x309424d8c6301f6)) (q (w 0x394028847108f2 0x976279803f03f2 0x307419286411b3d 0x9741ab8d6f1586) (w 0x1be2072c0e509ea 0x1400184790092 0x9f46d082a484bb 0x30440288d7d063a)))))) (q (q (q (q (q (w 0xd5c6b7804f09de 0xfc0728d2504ba 0xfdc1f8850681cb 0xc361a78aca84bb) (w 0x13d427980e50061 0x18143c4879081cb 0x135c25b832f9b76 0x7ec2c740e581ca)) (q (w 0x135c31c863d021e 0x126c0938942821f 0x1fe21a9c47108f2 0xdde3b48dbb0a82) (w 0x1c441bb841b17a1 0x149c1a183630dfa 0x1e443cb83f7114e 0x129419786051b3e))) (q (q (w 0x43c2ca839508c2 0x396072803f0c9e 0x12c469082ab0bd9 0x14407287fc821f) (w 0xcbe2bf835281cb 0xa260988289182d 0x1fd21a9c31915a1 0xa263df87ed0512)) (q (w 0x19440188181046d 0x190431c80fb05e2 0x220430085530a9a 0x1aa43e8423787e6) (w 0xdde4118811109a 0x89c11b83f783d2 0xf8c186842100a6 0x2f6424d8a2d18c6)))) (q (q (q (w 0xfc02884d71b32 0x13d427984ef01ca 0xfee51680e4846f 0x2401084cb0391) (w 0x126c23c8127184a 0xc746ae441988e2 0x10e40f487fc8873 0x89c20c8049008a)) (q (w 0x14411b84f509e6 0x14c01f84710936 0x318c186842107c6 0x170c27783fb08f2) (w 0x32ca0f4cd1b01ca 0x145422a42278cca 0x126c68d85c30ef6 0x1ff2186c0e5007e))) (q (q (w 0x53c3ff441990de 0x346c6e88565044e 0x12bc69083fb01ca 0xc34028823703d2) (w 0x126c23e414f83d2 0x15c42f5862683d3 0x15944bb87fc846f 0x170c00481c9061b)) (q (w 0xd9c27a84f31a36 0x3940a78357007e 0x2b5c3df43fb80a2 0x19f43cc874b0ff6) (w 0x11564bb84218f36 0x153432082db0c0a 0x372c07c84b5050a 0x32cc18e825706ae))))) (q (q (q (q (w 0x13bc26b8d250d3a 0xfec27984f50062 0x11ce01f814f01ca 0xb6c3028aeb08a9) (w 0x304425a854d0c82 0xd5c23982a504fa 0x53c01f84d71a4a 0x95c02884ef01ca)) (q (w 0x13cc27a8031063a 0x1443fe83fb0d3a 0x190416d842084af 0x21bc6da89770aca) (w 0x95c3fe84d706ae 0xfc02884d71a4a 0x374212bc3fb029e 0x349401384af061a))) (q (q (w 0xc41b5835718ca 0x39427983fb09ea 0xc36028803f029e 0x2944bb85710ffd) (w 0x144277830d0ffa 0x13d4018878704ae 0x53c1ab80e509e6 0xc40288257044e)) (q (w 0x29607284f309ea 0x3054501856b0a89 0x1e443cc87690d5a 0x6943d287fd1b6a) (w 0x84410c82a300aa 0xc641978925035e 0x126c05280510eca 0x11e4029803f08e2)))) (q (q (q (w 0x380a072c4b5078e 0x15ac147414f8476 0x53c596879111e6 0x1ffc3fc83f7063a) (w 0x3940e987fd0b7e 0x12d41f3800702ca 0x840298c2901e2 0x30940fc84790936)) (q (w 0x1d9401f805108e2 0x39605284f309de 0x1e443fc820d0ffd 0x64c3e141d3965a) (w 0x69454a82248327 0x19f466187fe834b 0x209a0fccdb50f36 0x26643e842118872))) (q (q (w 0xa1446a87fc844f 0xe9c1d48d5b0166 0x5a402a83750be6 0x8942ff835508ba) (w 0x39c08787b105aa 0x14418c80b5037a 0x12c42df84ef007e 0x3946908239095e)) (q (w 0x31c453140b5814a 0x64c00983c11596 0x4c104410f8936 0x43c0fc4193852e) (w 0x17fc1d48354821f 0x10e40d380090be6 0x1f2c54a81bb03de 0xc740c98181029e)))))))) (q (q (q (q (q (q (w 0x12dc2df87cf021e 0x29dc05a87fd0472 0x348426c876509e6 0x12bc028805509de) (w 0x346c01f80a501ca 0xa841d98c44816b 0x8e40c1817d0be6 0xbdc53b85c5009a)) (q (w 0x218c06781c71446 0x13bc3b280510632 0x2942df84f509e6 0xa82072c03f0936) (w 0x1ec40578c230026 0x394710410f8936 0xd9c00482af0936 0x39605a8d6f007e))) (q (q (w 0x20443e883211319 0x1ffc0e9885b109a 0x5a40c1817d0f4a 0x9640e382db0b8a) (w 0x1d94252831910c6 0x2942df84f509e6 0x2b6a0bec05109de 0x25dc560896b0c4a)) (q (w 0x245447986d70762 0x33543ff8db50f22 0x60c12a8282837b 0xcb464641d3863a) (w 0x74c0de882310ce 0x13bc07287cb02fa 0x2941ab80510eca 0x2dc01f83670012)))) (q (q (q (w 0x892072c0b51ade 0xaaa0bec31d0306 0x89c40841838632 0x1e446da8823109a) (w 0x43c0dec71b0dba 0x6ec0be818314ee 0x3484258846f0472 0x2407284b709b2)) (q (w 0x2943b284ef0b7e 0xfc05a836700a2 0x2d627a84f30062 0x280c60a8abf18b9) (w 0x1e443cc88f30d5a 0x3961bb8db51a86 0x96c18c867905a5 0x2943b280d518b2))) (q (q (w 0x2bcc072410f800a 0x2943b2847900a6 0x13bc01f80b5032e 0xc7410840e580a2) (w 0xc408780e482fb 0x39627980b509ea 0x1440f48af30379 0x12dc2778765007e)) (q (w 0x39400180050bda 0x13cc27a80b50062 0x1a046da40e5814a 0x15940be81838ffa) (w 0x16fc6928e21075e 0x43c0288765055e 0x9c11c804b009e 0x3941b58d6f019a))))) (q (q (q (q (w 0x13d405a8031007e 0x181a027c0a509e6 0x15943fe87ff06e2 0xee41d982850be6) (w 0x9c11c8c23015e 0x14428b8c4706d6 0x11bc234803f0b7e 0xc400285ed01ca)) (q (w 0x2d400184f309ea 0x136453b80a50eca 0x13bc3b281bd009e 0xc00285ed096e) (w 0x13d4018804f15e6 0x14405280b509e6 0x2be0e88b92809f 0x2d605286ff009d))) (q (q (w 0x9c4013876d0011 0x3962f482391392 0xfda087cbff007d 0x17c1f1800907e6) (w 0x14423c805318c6 0x13c08780b509de 0x3360668b6680bf 0x15940d2828f00d5)) (q (w 0x12cc2b18de30432 0x1ab414480530202 0x18143c8879911e6 0xfda035c2a305e6) (w 0x11e40a7817d80a6 0x27240df81fd02c6 0x43c02f8aa5004e 0xa4c2db805101ca)))) (q (q (q (w 0x13d4277803f009e 0x2943b280b505e6 0x11e202fcd1b0ca2 0x13c0878cb302fa) (w 0x17c05a84ef00a2 0x168c68d405f9a36 0x13c02f8d21095e 0x4d4066405f814a)) (q (w 0x2724013800918ca 0x39614985e90472 0x34946328b850011 0x6fc6d181fc821f) (w 0xd5c1498aa5004e 0x17c3b280b505e6 0x5f601f80a5009e 0x2428a83f300d5))) (q (q (w 0x1542db817d019a 0x39432884ef00a2 0x4d43b280b505e6 0x13c02f8367021e) (w 0x1ff427a803f014a 0x8e42f8406b80a2 0x60a072caa5004e 0x33400489c90aca)) (q (w 0x17c1b384f5026a 0x32cc3b280b505e6 0x14402a806b01ca 0x13c2db803f0526) (w 0x1ac0728c65014a 0x15402782930b6e 0xfe052803f00a2 0xfc69084af0b45)))))) (q (q (q (q (w 0xfe02780a51a36 0x328c34380770ccd 0xe145a28231185e 0x2ccc0b688831682) (w 0x340c3fa8a090a52 0x24543f987f9186a 0x1e5c45387790f22 0x1e643a5878f1282)) (q (w 0x13bc01f87fb0c0a 0x29c287404f8ffa 0x14621f837b1346 0x15a02fc03f0fe5) (w 0x13e027806b807e 0x23cc4a08b690409 0xe8a03bc7910f1e 0x2bec43788b713b2))) (q (q (w 0x94c0c08d2e814b 0x834182853a816b 0x1e3c47989411bea 0x2bcc05a8b2d0f22) (w 0x1fcc25280a504a6 0x13c38784ef0632 0x357a052c7fd007e 0x13cc32c85f7042a)) (q (w 0x2d602780550b7e 0x2d43ff84c910b9 0xfc052858d0fe6 0x256c10240a589de) (w 0x13c38787fe816b 0x11040838884819b 0x141c285825d082e 0x2d1406684c91806)))) (q (w 0x23944a0874b16d2 0x7fc3c8878f0f32 0x17343f980a5072a 0x3e2066c03f009e) (w 0xa1443781950326 0x13d40668b2d0c12 0x13c05284ef00aa 0x66c4ef0fea))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224854557343762),(6,342297763620593673),(7,139654621634779),(15,224855228514332),(20,23576045938032805247467550),(29,17047027771),(31,17114554581),(33,126033542186047456325828627),(38,129758010237125),(39,140203840585947),(40,7464798278087610916414266827923484),(42,136355616989403),(43,16711901396),(47,17114554452),(50,139654688628948),(53,17114800347),(59,113950556621578830302847046),(62,23576045938027306682605586),(63,873798943896707223),(75,990909029164490907),(76,13208724541322499899462),(80,990909029164458135),(82,9408956498957018136751),(83,4169315483214024024092),(85,6789090952341407989793),(86,102262970982492),(87,631420149132809441467375648930),(90,9298122900030587084886),(92,193527469187164),(94,77380144857964061660258396),(98,14351972229807048187922),(102,77078171639455891703849081),(107,103371053738379729924456506),(109,76472601789873624123146395),(115,8154447286008756527282),(117,1697925783156621341),(123,118761551306910),(124,636378257294323669680430325912),(132,193530154254428),(133,25569517630),(134,8458710629300250961646065736499221),(136,15975290227836303171606),(137,7969853728537095381128),(142,93696215524055651715604535),(147,10403119253),(149,9187320822454331687062),(150,193520220741657),(162,8560118009301235474568),(163,767586904288383888700465463352),(164,23018995744),(165,8154447286008756527287),(167,72846562137745039782396073),(171,71032730672951778725888163),(173,196819964010575),(176,76171182144862936817508547),(181,235861351923804),(182,196819964059715),(183,23622950944),(184,855786745887121574),(186,196820165058595),(198,1891581670068174928),(200,1333096279047479334),(201,72846340826355751168843929),(202,9445881516147971907742),(207,1080992565644075062),(208,76473265944734366996922555),(220,1477242805352472646),(224,6936818042713255731354),(225,1062978718233108643),(228,8781713157804248031390),(231,954873079749312593),(233,1148518522038804630),(234,1053911040402358328),(237,114859537981652103437107245),(239,1657386792661942317),(241,121510263193749),(243,120960977551519),(245,1441184869328953369),(256,3568263526443546791099684667418792828747341842),(257,233653805088815),(258,14020660520787329368150),(263,128452426897000134244384806),(267,77380144848956864553386152),(271,105015575634082),(273,1049463522445557957),(278,11806479191216153272361),(279,129205704016054),(283,563012083211010118),(290,1121514518205628585),(302,23622950981),(304,15238622938635363082263),(310,4381532852685511190736385330036872),(312,1062978719441445059),(313,72544109439018734414512264),(314,1121515067961434281),(315,124257096229015),(326,391853303446970393),(343,15705137349),(344,1058470720022175893),(348,954863182198333499),(350,16108044397),(369,140201558532279),(370,208915598368797),(378,9482765993799748903091),(391,990912328101986453),(392,1558295504352665629),(401,7158138430403755819156),(402,131957302050973),(403,23623565404),(405,69827377963093),(406,1135043461243666541),(408,206716306710561),(413,70729171052474814881349786),(425,9408686257138100986029),(428,9482775008693370405032),(430,1657386792662171727),(434,9445854494002398167208),(439,15906152610),(441,13208832627163129561174),(444,846779546229661850),(455,13423403202),(464,11806600824140488728632),(466,1711436585461317677),(474,69826169585726),(484,264946674347497482404600463388),(485,15772115107),(488,11274756151),(490,1139540462862442682),(505,15772082339),(506,1071985916682657955),(511,71335294344902343807885467),(516,11437801050654850301974),(522,8633832901059839606839),(524,16644489273),(526,218259165700130),(531,119860459299015),(538,139650191056955),(541,562997787881824281),(542,193524248059989),(549,1153058408100077721),(550,1121499123834806441),(553,76775423522575440971554888),(558,15906611389),(563,544982289659494420),(574,972894630654976147),(578,13577704450542265024620),(580,572025879401054268),(614,25502392397),(616,208915598581789),(625,138553297944788),(627,1139547611097129129),(629,616566683747421940270312759481),(637,17047437526),(639,17047404719),(646,1058459174680486046),(666,64684541936387269961408664),(699,1657393389933281325),(704,28521840678),(705,139104127639708),(710,986405980366913656),(712,7969952814328316182681),(722,33852911673072115048087580),(727,1751970081485447198),(732,66195846807381092649484442),(739,11437553330685045260313),(741,208922913775708),(753,1071985917353828522),(754,633902378470253133023124611247),(755,1148557009912471767),(763,77380144857964063674138800),(764,9187406393047214530718),(766,28991701042),(769,1720491618102927444),(774,25233924151),(784,1153058407294771353),(792,9187455946936901091496),(799,4685968450062046019646),(809,8634067138825112166554),(815,15168192699),(819,213859441066002),(820,8560226109437932273733),(821,216058464321554),(822,216059135492124),(823,218257487577106),(824,220457182003228),(825,224855362748446),(826,4612194985665668808784),(827,69826371051593),(829,8634067138824910356628),(830,3547457),(831,572025879401300023),(834,3252489),(835,213310356422684),(836,945894393560710356611623010332),(837,217708402933788),(838,1121517267924459716),(839,222656205258780),(840,486435494503718962),(841,213860246470686),(842,11437882147892192673864),(843,217708537167902),(844,28454830130),(845,28253503538),(847,414377900465750066),(849,128106796474565),(851,767598993546580010801077567526),(853,3449113),(854,3514649),(855,3547417),(856,3186971),(857,3219739),(858,106665178718370),(859,16913113277),(860,231455587180580),(862,2804103279580172009500),(863,3186983),(864,106397868842550944512671776),(865,13245014472893621649444),(866,3449129),(867,208915598639163),(868,13171484206175590072356),(869,3186987),(870,3219755),(872,8707921659767035371666),(873,534855084150499426909029597330),(874,3383643),(875,3416379),(877,1396148323836420134),(879,3449143),(880,1657434621619306544),(881,70124486759215669169111176),(882,3547447),(883,3383611),(884,3416411),(885,27985068082),(886,4575134837390646280220),(888,16107577515),(892,128655881027746),(893,3219787),(899,1148549312391143611),(900,8892402629447102455981),(901,3449161),(902,3481929),(903,1148557009375158447),(904,3187019),(905,1787965339641208866),(911,15053047611840715653192),(913,544986138151632969),(914,3449173),(916,25703686200),(918,3210102798083793805337),(920,3449175),(922,911158025127079014371506241564),(924,508939747201572905),(925,1071985918628880557),(928,1058466322244468931),(933,3514721),(934,13020618931),(937,66527701696548),(938,3449189),(939,963886881912488028),(942,508967238280601641),(944,69826572173350),(945,25703596102),(947,1914122208193396844),(948,3416427),(949,3481963),(956,3481969),(959,70729318639943150436868250),(960,27716632626),(961,9408681751889541669027),(962,1135009371954028636),(963,1148547112294113455),(965,118761551593629),(966,9298140916629932441796),(970,71032361864182091096711346),(974,25637077119),(975,8043600154838470156311),(977,563016481055932472),(983,3137905),(990,111230030598389572188110872),(1001,1914161798733021384),(1003,15772180658),(1004,76473413581743947452235931),(1008,170428262178857),(1010,4686036005156035461182),(1011,25703940188),(1012,15533946489698748350519),(1013,100065759715420),(1029,9445872497405590020283),(1030,9445872508402115772602),(1034,572025879535517756),(1039,14130485214428430385174),(1053,119860995530845),(1060,108207494895616089901580343),(1064,1720503712730833002),(1066,1117012562744901725),(1077,96722920961181204741783612),(1078,112161730027669),(1079,12214804537),(1080,972895730301067417),(1081,1071986469458452675),(1082,544983389372350514),(1083,64685353669692101000380466),(1084,1153054011597381808),(1085,215509513912350),(1086,3210053249690054672402),(1087,2877989343313283760146),(1089,27716862022),(1091,2941049),(1092,3383607),(1093,8781708649257691013290),(1094,2804202360970796040210),(1095,1062978719374139562),(1098,1139541013624758459),(1099,139103053766828),(1100,50583374045257),(1101,11437260579666835947561),(1102,93694961032856553415655449),(1103,3481957),(1105,846779546229530778),(1106,8154316667325106069658),(1107,3481959),(1108,2941239),(1109,3210084785883971903511),(1111,140201558532283),(1112,15704498285),(1113,140754468577483),(1117,1630365194897940522),(1119,1076469725167837367),(1120,1342104578082299938),(1121,210022425903231),(1122,76170997623371307947630762),(1123,195718774595620),(1124,3383655),(1125,968391031363518614),(1126,1121528811856789657),(1127,188022595969103),(1128,69826371010610),(1129,3137879),(1130,66525151559718),(1131,66527835914278),(1132,196819963994185),(1133,208915598630972),(1134,4464621033075992297528),(1135,1153058408100339881),(1136,3383679),(1137,210022425870463),(1138,3416405),(1140,1657393389933256777),(1141,27918278712),(1142,9445818463005819003055),(1143,1153058408234655928),(1144,1121523864994226360),(1145,3416445),(1146,986405430275440794),(1147,563016480049299512),(1148,572019282331656240),(1149,855786745887121558),(1150,27717001278),(1152,195721459277860),(1153,69824827506767),(1154,139650796011694),(1155,3449209),(1156,981901272838471763),(1158,990910679573176521),(1159,1153058409979502793),(1160,1153060609002791125),(1161,139104396091548),(1162,3416421),(1163,69827109437496),(1164,69827109281877),(1165,1134990677303566428),(1167,3137889),(1168,572017631990251552),(1169,3137657),(1170,1148521271623344282),(1171,196821105123366),(1172,196821105123398),(1174,25636626511),(1176,972895730435399830),(1177,2892117),(1178,71939794188723605458084010),(1179,1720514711739875455),(1180,193521630388256),(1181,1144051210724909115),(1182,9482770506747238752425),(1183,26296756221460927876374551),(1184,3383639),(1186,572004986935361598),(1187,572004986935386174),(1188,25636626487),(1189,1121523864993988761),(1190,3137917),(1192,111230030895653536008077418),(1193,1720507011534602367),(1194,12618536833299245596754),(1195,8523817022),(1196,3407993),(1198,188030850342985),(1199,968391031161823382),(1200,121510263562434),(1201,9445872496305608679618),(1202,1153060609002741948),(1203,32342123319906909152313362),(1204,104576031414278396456689707),(1207,1245217),(1208,208915598762076),(1209,188022327492681),(1210,846779546229620799),(1212,195720318197833),(1213,563016481458847800),(1214,1121528811856781465),(1215,508967238280863817),(1216,1441182670104338464),(1218,1441185969377484837),(1219,195720653922372),(1220,391858251517845529),(1221,954863184950042678),(1224,196817279442985),(1225,12684951717),(1226,208915598762069),(1230,1477228511432826888),(1231,131957436268703),(1232,8523702310),(1233,1657386792527667248),(1234,1657386792662171721),(1235,69826572542020),(1236,1396148323836420118),(1238,210015244656747),(1240,963886880972759098),(1241,10201538617),(1244,1148557009375559868),(1245,25636626491),(1246,193521630388249),(1247,9445872506752915439803),(1248,1531274456680013844),(1249,9187302805307043135638),(1250,25637150847),(1251,8560226109437798056007),(1254,193521630543945),(1255,1531274456680013892),(1256,1531274456948449353),(1257,1657386792662171689),(1258,1022436976006627531),(1259,1540278906819895321),(1261,23623073817),(1262,22884876313),(1263,23019094048),(1264,414378999977271321),(1265,10920981429183024775176),(1266,8120926233),(1267,1153060608599883932),(1269,2810167),(1270,196819963797539),(1271,65289927183393321821347976),(1272,1724929240522702916),(1273,3449191),(1274,3137895),(1275,139653681127535),(1276,196819963797545),(1277,25301082167),(1278,8523817015),(1280,25636626545),(1282,72241988714110318246510746),(1285,968391031162069145),(1286,140754602672239),(1287,188022327042067),(1288,196820165550150),(1289,9187446923243293974664),(1290,231454580334665),(1291,68725651243040),(1292,8523817073),(1293,563016481123303480),(1294,25569517678),(1295,572025879535648860),(1297,138554371448988),(1298,1616854396015837264),(1299,69826572542025),(1301,195721459277892),(1303,8523817067),(1304,25703686185),(1306,1585329197415997465),(1307,60478978670662),(1308,60478978670665),(1309,113812272791734),(1310,1477242806023561284),(1312,69826572566598),(1313,69826572238910),(1316,855787295843999891),(1318,8670992152169050259643),(1319,66526292549654),(1320,23019380846),(1321,15168135351),(1322,1657386792527724585),(1325,1148554810352271576),(1326,1720504262822486143),(1327,1139543212782231701),(1328,128656686538949),(1330,124257901691062),(1331,1121517267924459668),(1332,188022326992915),(1333,1153061708514156719),(1334,9445854489602069692568),(1335,140202162634926),(1336,17114521774),(1337,1585317651268821061),(1338,75262642876032423065501846),(1339,1319068),(1340,855785096552456355),(1341,13758865594),(1342,66526561083417),(1343,139103053717676),(1345,1058450378654703779),(1346,8670825501939333439642),(1347,33852911673072115048103966),(1348,25636626539),(1350,208915598770267),(1351,9187383865151929393302),(1352,196271215050812),(1353,855787295844130979),(1354,1400997),(1356,1053958868621434964),(1357,1540278905007923225),(1358,8670825501939333480623),(1359,3121495),(1360,1067481769782395051),(1361,9335110951675620638893),(1362,132507057873052),(1363,1053945129424142495),(1364,77380144848956864285180080),(1365,1153054011328946352),(1366,572019282264178729),(1369,136902687924377),(1370,139654084812959),(1372,139654084813018),(1374,210019204644991),(1378,1630365194763722826),(1382,117659959230615),(1383,208924122628188),(1384,7010609527555859275949),(1385,8892402629444485013660),(1386,119857237680274),(1390,4169328977519896150044),(1392,1044953874698936456),(1394,11437260581316170539046),(1395,100066833408057),(1397,11275280441),(1398,188022595969046),(1399,32039412254177979615526942),(1400,186922681647181),(1402,1153058409375260825),(1403,1022571721894742165034015277115),(1404,1153058407294886041),(1406,27505866598602031528951835),(1407,1153058408301519001),(1408,1153058408100192409),(1410,27985420365),(1412,4685743243139219906585),(1413,188573828218953),(1414,995415378645057725),(1415,69826572419145),(1416,409875400551432265),(1417,71032472495102539003814066),(1419,1657386792661942313),(1423,193522435727433),(1424,193520154026057),(1425,25569230880),(1426,2877989335616702365714),(1427,229254281846834),(1428,14698602670),(1429,1153058409375523029),(1430,25234309241),(1431,13020651699),(1432,9187469458837173657752),(1433,202317723713613),(1434,93699647064366906251853880),(1437,216060276678700),(1438,5192893617573557370555400063418538),(1439,23623073821),(1440,23623016477),(1441,9335110958272690364570),(1442,188022327517206),(1443,1153061708312797359),(1444,1080973869248602183),(1445,120410953072798),(1446,1153058408234410137),(1447,1144031967324389459),(1448,1153061708514123951),(1449,208915598581819),(1450,8707723493685574607012),(1451,131957099847791),(1452,16107167855),(1453,1153058408234557609),(1454,846779545692692634),(1456,2892123),(1457,64683730018403508856250423),(1458,14462634706242028232770),(1460,188022327517254),(1461,7969822189045649948808),(1462,1715922041670615114),(1465,8523472969),(1467,1139531116745236628),(1468,990910129816936596),(1469,990910129817329860),(1470,1657386792661917765),(1471,8670825501388973662362),(1472,12618473766404204675126),(1473,85772108750997),(1475,13624737989),(1476,1441185968840581145),(1477,1558296054712672282),(1478,1603402428120211564),(1479,990910129817362633),(1480,1459212463790161989),(1481,1148521271623344298),(1482,11806479187917081387033),(1487,855786745484386458),(1488,8154307660125851435165),(1489,20871528498),(1490,25569361988),(1492,990912328102273181),(1493,1121526613773295805),(1496,23018913830),(1497,120960977592474),(1498,231459681386578),(1500,215425143324293539857892040722),(1501,508957341266911305),(1502,9335110967619613073595),(1503,1153058408301404313),(1504,1153058408234295449),(1505,1747420847360221218),(1506,103366643761311),(1507,11437553313642615029798),(1508,1585329197415997472),(1510,1540278906819895327),(1511,89620667891861),(1513,9335133493865227976861),(1514,47834259333170),(1515,7748737179928536990979777603788882),(1516,1139531116543770772),(1517,1531274456545517588),(1518,229256563884123),(1519,9187564044323074261144),(1520,25569468471),(1522,9187564044324349452482),(1524,1144045709810909342),(1526,1657386792661884976),(1528,23019380791),(1529,1531292598890307604),(1530,1711436583985127484),(1532,1441184869865873447),(1533,131402915176610),(1534,6789226075724734283926),(1536,8892393622247847977167),(1537,1531292598621872196),(1538,227057674887275),(1539,1153061708312830135),(1540,8560194581487600410695),(1542,188022595969094),(1543,188022595969097),(1544,117658147291287),(1545,25502392365),(1548,2804202359321729925138),(1551,131954080358574),(1552,119860593516741),(1555,130305551278274),(1556,103914050592914),(1558,995399983804268701),(1559,4169315483214023999516),(1561,1080966177365491772),(1562,16108044399),(1564,8634031089683906158676),(1565,1153060609002799291),(1566,11946778787),(1567,1630365194897940554),(1568,1153058407294886057),(1569,1153058409979240617),(1572,130307363242181),(1574,124808261599429),(1575,12215214247),(1576,24764055620),(1577,508967238280806468),(1583,68727060791364),(1585,990912328102264981),(1588,128653061865505),(1589,959373384130732181),(1591,103371791617131180762742839),(1595,1053955576194228371),(1596,25636626479),(1597,1540278906819698713),(1598,544986138285875268),(1600,1121523865061089433),(1602,1153060609002922204),(1603,13624737991),(1604,69826370789417),(1605,1747458785142210588),(1607,25636626463),(1608,37781809897339770271678492),(1609,193521361985568),(1610,1441211807900737568),(1612,4686036005154961473596),(1613,107212853936277),(1615,23690313796),(1617,195720317820963),(1619,8781713157805590405283),(1621,572004986129989654),(1622,1148520721666203814),(1623,25703448656),(1624,1080995317913600191),(1625,1153061708111470767),(1627,138551150084245),(1628,65289410679062857648423062),(1631,16107151469),(1633,1441254147555000445),(1638,17047568495),(1639,1080966177365491837),(1640,563009333223899186),(1641,563012081667448882),(1642,12483739699),(1643,495455338477822025),(1644,25637109887),(1645,878301993499820183),(1646,15704514681),(1648,1135039063399309484),(1651,69826572378185),(1652,17047617661),(1653,17047175336),(1654,563012082002993225),(1655,1135023666812919866),(1658,1657386792662163497),(1659,104575478007447636331159603),(1660,12483272765),(1661,963877533245440151),(1662,932356736383549611),(1664,1657417029433278572),(1666,1080967826901483688),(1667,414377900465791026),(1669,819742003801809045),(1670,9335124487216131555484),(1671,140202162512055),(1673,1144046258962169919),(1674,130306423758996),(1675,633902376736029476273035395222),(1677,17114554542),(1678,7932955736241568293017),(1679,12684927138),(1680,121510733455532),(1681,9335137999664885350570),(1684,132507192090782),(1685,106663500767381),(1686,1720507014755827839),(1688,1148557009375371451),(1689,208915598811227),(1690,1139532216055341243),(1691,626468994619286449688080244892),(1692,139101912670395),(1693,65289669010057028514939032),(1694,1441214007326613529),(1695,6490650872100227161862114742992924),(1696,1148554810352115913),(1698,1121513418693992617),(1699,136901614297225),(1701,72544109294885952004866184),(1702,1121523865060974745),(1703,77380144857964063808143528),(1704,927846539149631662),(1705,113262516986039),(1706,1121523864993865881),(1707,7010591510958125162646),(1708,77076953956169401547169942),(1709,972894630654967954),(1712,14351828114618972332050),(1713,17047716080),(1714,131949784694852),(1715,633902376735997948326663405718),(1716,1139547611097014425),(1717,1878051627853299780),(1718,12544767872495180750916),(1719,1053963273782206618),(1720,196819762405414),(1721,15235350727),(1722,10201014327),(1723,842270998262964375),(1727,1139540462862434491),(1729,93699647181460495489728571),(1731,1765473183785664542),(1732,13209309970783231475759),(1733,11946746019),(1734,23623073823),(1735,193521630543951),(1736,1058450378587398298),(1737,7261382436133034192561482596843538),(1738,65289816507423682427240584),(1740,1139531116745236676),(1741,193520154091600),(1742,8634062631925674623125),(1747,1144046262452666568),(1748,1148554810352017561),(1749,1144046259231064189),(1750,7010587002960048496790),(1751,9372081033455855141048),(1752,1062978719843868847),(1754,206720401080441),(1756,544996031809904681),(1757,138554573144173),(1758,9298240005711566766142),(1760,7969961822627082551445),(1761,1148554810351870127),(1766,8707921672961711890605),(1768,9408902456310104449197),(1771,1612350796186705961),(1772,986394983572717723),(1773,8117553791814291906722),(1774,106663500800151),(1777,1062978719843958959),(1780,1148554810351902895),(1782,968380584794800279),(1788,1080966173674037306),(1789,25302122558),(1792,8707921659766834151599),(1794,208919692550236),(1795,196824796561518),(1796,1148549312391266462),(1797,1058466322579832990),(1802,71939794188740649968591021),(1806,1053942376886517823),(1807,69826572116009),(1814,210022828949631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c6c68385150d 0x1cc43a58af116d2 0x26543d387ab0e4a 0x210443384c9089e) (w 0x1c3c066885b109a 0x13c01f85cd03fe 0x336052839509de 0x1bac3f682471acd)) (q (w 0x113c44487ef023a 0xe0c1c28b4500d2 0x1e443c7894116d2 0x19643f984f509e6) (w 0x13c27780cd0b1a 0x2d1c4378609007e 0x163402785bf0cb2 0x396277803f019a))) (q (q (w 0x23cc3ff84c91c09 0x3e45a3410f8f22 0x1824142886f0326 0x16fc3f9810f165a) (w 0x1634052804f00aa 0xfc07284ef019a 0x2d046c68c90809f 0x13c3fa40558992)) (q (w 0x13e01f805709de 0x2962e186590bc9 0x472066c0770c09 0x220c23f859f08b2) (w 0x5dc03c807b10fa 0x22244a08ae504ce 0xa2c124860f0f1e 0x21d2072c8070572)))) (q (q (q (w 0x1e403d887d0496 0x200c23f84810516 0x1fd203cc9b11036 0x18143c7894116d2) (w 0x13c3c3858d00f7 0x1f207cc03f09de 0x4743f6410f94d2 0x1e444483850706)) (q (w 0x1634302878f1282 0x13bc0ff804f0f0e 0x3e427787f5007e 0x13c3c387ee80f3) (w 0x119c1ab874081f3 0x25040198a690012 0xce22786050f1e 0x17442e78dad1a01))) (q (q (w 0x1c4287833d0f7e 0x5f6034812905fe 0x2cec61782dd067d 0x1f44f28131098e) (w 0x97c0ff817d10f6 0x355c575417d9682 0x5f43fd4183850a 0x74c1c280330306)) (q (w 0x1e5c3bc8b4500d2 0x1e6c33e878f1282 0xc7430287990e96 0x163403d87f506ea) (w 0x1e401f878709de 0x29402f80f9009e 0x39440c4033809e 0xe9203cc839107e))))) (q (q (q (q (w 0x141c12e8add00aa 0x33bc5a08c031b1a 0x1b1a02ac821104a 0x1ee08e88131316) (w 0x8141c2838300aa 0x239447988890e96 0x1e443c7879900ee 0x199465980790c0a)) (q (w 0x283c100405583fe 0xacc15a8ae5027e 0x22244a0867d03b6 0x1e3c3cd88f30dae) (w 0x183412480eb0f22 0x201c17082b90516 0x1e641c88431032 0x141c339825d0e3d))) (q (q (w 0xe141bf8c031b1a 0x1e6403b88e50e96 0x33bc401860d0f22 0x222403d40a5904a) (w 0x18143c8878f11e6 0x29406683850706 0x202203dc5cd03fe 0x1e403d820517c2)) (q (w 0x363408740798a7a 0x1d2c1c289c1168a 0x1e6403b88e51282 0x33bc4f287910f1e) (w 0x2d4c3ff40778c0a 0x17c03b879111e6 0x154252807904be 0x13c3c3858d0066)))) (q (q (q (w 0x181401f84ef03fe 0x13bc02787870b1a 0x1e1c2c680b5007e 0xfc2778033009e) (w 0x14a2019cd1b00d6 0x7142af403f82f2 0xfe2d0803e809f 0x219443089fd101d)) (q (w 0x23844d6880080ab 0x1ff443786070f1e 0xcc02a80330ff2 0x17e22b89d680ab) (w 0x1ae55e894d1c09 0xa1c0b986c313f1 0x141c1ab8c0880ef 0x25043a589cf181a))) (q (q (w 0x1e443c7879911ca 0x8a417e8b8880f3 0x181425c807880f7 0x1144227884680f3) (w 0x3e019800e814b 0x140a05ac40f09c9 0xe24066c4fd0066 0x2c8c54640e58716)) (q (w 0x43e2ff835481f3 0x35b208ec11f0199 0xeb400c413f8972 0x60e3288d5882fb) (w 0x20ec42b84b91085 0x7740c586bc832f 0x62e28e85d51946 0x322a096c4bf0259)))))) (q (q (q (q (q (w 0x127423e41a58ae6 0x141c7848a8377 0x11623b8d5b008a 0x6f6297865d1655) (w 0x11d400284df06d9 0x123c08f8d0b011a 0x7a6022893103bb 0x237c30e844b0532)) (q (w 0x123c49841f9891e 0x2ddc26b830e83ff 0x59413b81a28403 0xdb46268241000e) (w 0x5c03180230042 0x5ac3dc40898112 0x159c64f416b9186 0x219441b885f139a))) (q (q (w 0x31344398a5302d6 0x12dc26f863306da 0x1404017808908ea 0x184c32b81bd1572) (w 0x774045835703f2 0x14cc5c3820103fe 0x14cc2478045091e 0x22e11786d08113)) (q (w 0x2d5c0b5c7630c89 0xdd432b88010116 0x1a8c3468633190e 0x9640e041dd804a) (w 0x23e419989208383 0x3874402819f087e 0x1d8c32383071a26 0xd44004419f96ae)))) (q (q (q (w 0x28920e1c1c31b9a 0x10fc4fb85270ace 0x67c432883710be 0x12dc31981dd0386) (w 0x321c35181bb0d1a 0x67e012865706ea 0x29cc0ddc4b70d19 0x1d2c28d852706ae)) (q (w 0x1ddc3be875513e6 0x217c4fb85670ba6 0x2d0c04541c3887e 0x160c56a85010852) (w 0x1346cc408b8042 0x13601085830116 0x22e43281c3106d 0x1fc43fd82bd1349))) (q (q (w 0x2d5c69687b70ef2 0x20c026808b0387 0x123c0cf848b0102 0xf2c1ea404d8cae) (w 0x27dc2b38c528103 0x219441b885f087e 0xda400480810386 0x18402e8027081a)) (q (w 0x29fc3468a6706ae 0xa02026c657009a 0x14045098121033a 0x10b43c58d9914ee) (w 0x1340428a0b03fe 0x123c29986130112 0x1360fc8657037a 0x1022040c48f03d1))))) (q (q (q (q (w 0x20044a987b50dbe 0x18dc1948a4919aa 0x2342808475005e 0x195c247811f1a16) (w 0xa140fc81bd00d2 0x3554247861f0532 0x47c6854089809a 0x35540448b770117)) (q (w 0x123c026861f0532 0x2c4c1bc83288113 0x2082046c2f51a72 0x290c3fd419d9252) (w 0x1ed44f9819d086a 0x2340cec80112a6 0x8042788127055e 0xdac32b848f16ee))) (q (q (w 0xdd40ce408d8102 0xb4a0cfc0811196 0xd9c0cf8d39165e 0x140408d812106d6) (w 0xe3432b8375011a 0x6f404480811196 0x123c30f829903f2 0x672040c04d1aaa)) (q (w 0xdd421385171686 0x140248dc10c02 0x137c53f81270006 0x1a3423b8d991ab6) (w 0x7e432b81bd0102 0x13430f82991aaa 0x238455e4049891e 0x1e74400404d8de6)))) (q (q (q (w 0x2e7c65b82d28103 0x236170862c8113 0x1f220cec02f047d 0x294484419f93b6) (w 0x70e3cf8846837b 0x2960de80a51071 0x20620decb4f0066 0x201c3e388451612)) (q (w 0x1cc454d85c683bb 0x7a64a487b50dbe 0x142a07cc13101f1 0x8427441f998d2) (w 0x1124012823e8403 0xe7c2928bec840b 0x1b14385877913c6 0x4c428887470e92))) (q (q (w 0x826119843f0016 0x1baa106c5391655 0x19c435280590072 0x118c0f280ed07f2) (w 0x23942288bf50c4e 0x16a42a0421191e6 0x4343224225879a 0x89e19280b4821b)) (q (w 0x8162fb82051a9d 0x1a9c41282491025 0x11dc2058a668453 0x187449e861e845f) (w 0x11444f889488473 0x1cc5f88b4484ab 0x9de25c89e084af 0x1902143ca5115d9))))))) (q (q (q (q (q (q (w 0x7d412042898b06 0xa2e49989d083eb 0xa4e25c828f939a 0x1d0c37488e117ad) (w 0x2b8413942a18e8a 0x11d4206886c8547 0x23f43a142ab88e2 0xbce01783288573)) (q (w 0x195217ac40d08e1 0x19d2182ca3b0862 0x32e2186c43f097a 0x4c04289ef022a) (w 0x19244698aec861f 0x21ec582866c863b 0x2b9c0b988d48643 0x12d2197c7ed0faa))) (q (q (w 0x115c4a240c98192 0x12f45b68a8c8667 0xdc60e68b5c86a3 0x1fc21bbc4d900ad) (w 0x28d43f8437b92ba 0xe8e3fd83898f7e 0x19541d2c5c314e1 0x1fd21d3c4f7115e)) (q (w 0x12dc05287bf13c2 0xa4c3f843af80ae 0xa4e5ad87fb0fee 0xebe3f98057075e) (w 0x1fd21d8c9cd1095 0x2f043fd87f11776 0x1fcc25b83af0c42 0x211c14583b0875f)))) (q (q (q (w 0x1fcc25b87f11132 0x31043f6428b80ae 0x1fca145c3af0516 0xa2e02b828b0526) (w 0x1fb440087e71291 0xa4e2f38bc109ce 0x15c2718d690515 0x17bc2238d38875f)) (q (w 0xee62be85b70c76 0x129c1f583cd0881 0x443fc86850e3a 0x26c28483950772) (w 0x1ba435787470942 0x1cbc39b873114b6 0x1cc02f81311002 0x12dc3df87f704ae))) (q (q (w 0x138c6ba80a50b9a 0xebc3f687f500ae 0xa4c29784e70312 0x15c25b84e30516) (w 0x247c1d840118fe6 0x94c150428b9056 0x95c09887ed0a16 0x1fcc3df87f70fea)) (q (w 0x94c5eb4257814a 0xebe4e888308543 0x27343f88ab3064d 0x252415087ec8763) (w 0x1d143a186e911c2 0x1fdc40084510762 0x195c31b87f30ff6 0x12dc27180110cba))))) (q (q (q (q (w 0x2d64322401180ae 0x1fec1d8874311c2 0x62e2ba818a8543 0x23e445d89691181) (w 0x1b3c38a83d30ace 0x129c020841b0cde 0x1ecc37487691716 0x24a434d86450282)) (q (w 0x27cc22889270b3a 0x9ca1d8c35b06c2 0x1465c802d0726 0x4c2998d95151e) (w 0x2c2c6074273893e 0x197426f8c3a8727 0xc4c5bf43b99a72 0xf5620584768783))) (q (q (w 0x2b921f3c6c91201 0x43a1fbc2491746 0x69c00b83ab076e 0xb417943ab853a) (w 0x167c0ad85d285e7 0xfe61c5887082b7 0x26c04e803500b5 0x1874296866080b7)) (q (w 0x54c35a43fb8c3e 0x3320a9c5b906f2 0x19544cf84098862 0x2c3431d440d8cae) (w 0xcc40044178c72 0x13dc6598a6e8843 0x10e665789ba886b 0x2d631e80b50c75)))) (q (q (q (w 0x159c4e98c050ee5 0x115611986e0888f 0x1fbc3fa89890fd9 0x4417844598f7e) (w 0x9426f8407042e 0x105a233c65d01fe 0x7cc554849900ae 0x3fc30c8467004e)) (q (w 0x119e32e86390c76 0x1efc1af8c9f13b5 0x22239c7f10fe6 0x48432a4087810e) (w 0x200412b8cea88fb 0x159457a84730926 0x29fc44b845d096e 0x119c32e86190b12))) (q (q (w 0x186c24f829e84af 0x1d5a239c65d0c32 0x95c2398a6d092e 0x162453f84b70aca) (w 0x11ce233865d0c32 0x179c53f84b70ead 0x11cc23385890aca 0xdd4334851a8967)) (q (w 0x1fdc57b8a370ea2 0x540de87f50ff2 0x177c265c7ef098f 0x249418f86550b2a) (w 0x117425b8565053e 0x15f448980f5112e 0x3342c48a7f0c86 0x179c55584b31b52)))))) (q (q (q (q (q (w 0x197430d846708e6 0x150c4b481c28967 0x1fb406b8c6f1352 0x1b74397876b0e7a) (w 0x35e37586990d36 0xa4c0e1c0a508b1 0x12cc6b480110532 0x225c25b865d0c36)) (q (w 0x1166233858914fe 0x125c30d8257053d 0x12dc149865d0c32 0x35a40e142578cba) (w 0x95c23980111886 0x162453f88970cba 0x310c182425788ce 0x854066823f0022))) (q (q (w 0x95c2f3865508fa 0x197453f84590bc2 0x35a12bc4670b12 0x12e43fb40d799aa) (w 0x1fbc6c180d708b3 0x11f42ca85fd0dca 0x19741828cd5019a 0x190c2f381bd0066)) (q (w 0x1fd44c487be81af 0x309c6268a6488e7 0x2f5440244b388f2 0x350425944d59012) (w 0x161c2be856501ae 0x310c233863d14be 0xa146b482571876 0x77206bc65d0c36)))) (q (q (q (w 0x70c16d829308b2 0x186c14280d700ca 0x30ec31e8c431ad2 0x12ca06bc65d04ae) (w 0x30ec2c380d711be 0x119c12b863d14be 0x1fba06bc65d1886 0x1eec0e1c67d0742)) (q (w 0x28e20eec649050a 0x8fc55582050b2a 0x1fd43f88b5108ae 0x162448888010fee) (w 0x127414f8499091e 0x197430d84670c32 0xc043f7420581ae 0x30ec24e820503ba))) (q (q (w 0x186c12b863d05b6 0x18620eec65d0c32 0x81632e81dd0942 0x1bac3d986910c05) (w 0x19603280a48527 0x335403282930fe1 0x30ec2b282050536 0x95c23381dd0c86)) (q (w 0x1d6a032c65d0c36 0x1fcc1af851b0386 0x159403284970fe2 0x95c31e82db1876) (w 0x186c142861908ce 0x2002032c1dd0cba 0x51a0e1c4a10bce 0xbec1b9869519ae))))) (q (q (q (q (w 0x135443b88a70dba 0x11f42ca86990dd6 0x335432e8305019a 0x125c14d81bd1002) (w 0x30ec2b280650386 0xa1406b846704ae 0x77432e86190c36 0x1fcc25c84c680cb)) (q (w 0x12e426541478fee 0x177c0a38819103a 0x2aac066847d0b2a 0x20040198b51047e) (w 0x30ec2c4857d0aca 0x127c14f849303ba 0x186c233861900ca 0x19606b865d04ae))) (q (q (w 0x35c032864319d5 0x19632e82571876 0x35e3fb84510fe5 0x25920a3c4b904a9) (w 0x15a0e1c65d0772 0x1fd20eec65d1222 0x1fc40528cd517aa 0x8160ee80650a5a)) (q (w 0x35b4390894106f5 0x19429681dd06be 0x19741028c3b096e 0x816032852d0fe2) (w 0x25540b9837f1761 0x20e441487dd100e 0x14b429780a5040a 0x1a62102c06503ba)))) (q (q (q (w 0x1fda12ac8a719aa 0x95612a825788ae 0x9541bf89910fa9 0x14bc0ee82050386) (w 0x9563fa87ed00ca 0x20b434a84571745 0x70c66a82551056 0x194296852f040a)) (q (w 0x1ed4040420583ba 0x95610285e70dbe 0x70c3f9835f028d 0x1fdc3f687e10fde) (w 0x1fc40ee88010faa 0x954032852f0a5a 0x1fd2102c2050bce 0x95e0ee825584ae))) (q (q (w 0x25943008a7b1899 0x1874137c1ff04de 0x14b458080450386 0x95c247865d00ca) (w 0x95e0ee80d7040a 0xe74463818f0fa9 0x24541bf835f0a56 0x1ccc453870d0e5e)) (q (w 0x95c29787f512e6 0x27744e8418f80ca 0x63c5a687bf0972 0x7743fb865d040a) (w 0x63e032852d0fe2 0x776032852d0fe1 0x105a149c2fb07ed 0x1fc21b9c63b14f6)))))))) (q (q (q (q (q (q (q (w 0x70c3f9439d9a0e 0xdfc5d889728387 0xee649d80648743 0xdfc23e8595146d) (w 0x26c01a8bb887ef 0xa44098899d013a 0xdfc29587d50016 0x1c3445386af0f7e)) (q (w 0x104c4b987330e6e 0x2c041dc83f7019a 0x7743fa865d040a 0x1fcc032852f04ae) (w 0x63c0e187ef031e 0x70e0c781c2813b 0x123c30e826f0089 0x63c032852d0fe6))) (q (q (w 0x1974102809d169a 0xf341e440658386 0x2d6c32b8800813b 0x70e4998a34831f) (w 0xa64245811f0da5 0x1412284930716 0x89c1b941dd800e 0x17047044205901a)) (q (w 0x18645ef861c84af 0xee66ba87ec84df 0x812113c2271019 0xa443ea4205886a) (w 0x2ab43fd43c98f7e 0x2d6464443cd8ff2 0x119e3ea880107ef 0xb64177804b01b1)))) (q (q (q (w 0x172468b821d1726 0xc5c32a8431133e 0x48419d404b84a6 0x96c5d984ff0a06) (w 0x24a12dc03301aa 0x632049ca8f04ea 0x24c6d344b3942a 0x19422387d50092)) (q (w 0x49c06781330b32 0x35bc06a80d316ee 0xcc21084d708e2 0x10841ab89a68127) (w 0x18c6148bd281ab 0x135c001825a80c7 0x127406a8bd900c6 0x135c0328093091e))) (q (q (w 0x35603287fa8127 0x1f62049c7f90126 0x35bc0328b8703ce 0x36745bb849909ae) (w 0x2ecc63b425b8126 0x49c0318a7b088f 0x2f6403284d718c6 0x96c6cc849d0126)) (q (w 0x49c2238062898f 0x100c6cc849d00ca 0x2f6463184c70c82 0x18e26b809304b6) (w 0x15a049c43f0871 0x7a43fa406380c6 0x100e400825b8f7e 0x1fb2223c3071001))))) (q (q (q (q (w 0x2a4429144038806 0x132e2478238898f 0x358a26ac6611655 0x3532271c0630066) (w 0x4bc28744e7893a 0xfee24c83fa89df 0x11d46b7836b10d9 0xc42279cd2108e2)) (q (w 0x199c00f88c108be 0x7e37e87010d96 0x186226ac04909a9 0x18409944f58cae) (w 0x9f405980b10226 0x18f427089e68163 0x225453f86388227 0x252a099c11305da))) (q (q (w 0x94c43880b102fa 0x214a058c0850536 0x156a0bec033097a 0x287a27ec161184e) (w 0x2e1c27e44ff897a 0x140e24e861e89fb 0x11d21b2c65706c9 0x9b226cc06109b2)) (q (w 0x9b6042829b0032 0x3a607480ef0a15 0x2ff2055c0530155 0x14262ff827f02a2) (w 0x20244278b631035 0x25cc03987c48a23 0x1fb2039cb810902 0x26ec6fc4523888e)))) (q (q (q (w 0xac06645298c8a 0x1ebc4d2453b805e 0x151625c8d8c8a83 0x23a104c2910411) (w 0xc06c408f8006 0x1600280d88007 0x22023c0470011 0x344004405d80ba)) (q (w 0x26065800881a3 0x1dfa065c2530781 0x138c00740d981a2 0xf063a68794801f) (w 0x24da206c0650819 0x190c229454d8c86 0x12e019804a88a7 0x1322a9c0330fed))) (q (q (w 0x740c5404d84be 0x62e32b8654803b 0xc3e14b8495061d 0x846472821117e5) (w 0x34fa2b3cb050d11 0x1de433e8a55172a 0x15fe25c8bba8ad7 0xd7c22881c308c5)) (q (w 0x1c941d884628387 0x12e42288a010f6a 0x8e614c82388763 0x161e25e89df181d) (w 0x9b22c5cded03fd 0x1894376426d892e 0x4c433e81eb192a 0x326a2c6c2910466)))))) (q (q (q (q (q (w 0x45c002458f893a 0x45c00145a39bba 0x130410841178b46 0x1a1c1568d608423) (w 0x1bac2548107007a 0x115c24080e90a16 0x1d2c31581e50dd2 0x1e3c3cc88f31282)) (q (w 0x11201ec4bd0f22 0x29c2074c48f0536 0x82c29341079bd2 0x102c626420b8a56) (w 0xba426788f6855b 0x133e22b8c7a8983 0x200433b80b10fe9 0x1fc424e8ccd19d6))) (q (q (w 0x187c466865b0a5e 0x168e24e829b1602 0xd5c0dd45b98fda 0x2454479851b0c4e) (w 0xa4e0b982928377 0x16fe3ea82bd0eb9 0x1fb22e2c5a11b0d 0x3ec16a446788ce)) (q (w 0x336c1b684768b8f 0x2f3c6e045c99a16 0x190c23345cf9936 0x174e454889a88cf) (w 0x2004291881f1291 0x187403485390cb6 0x123c02281ff0c3e 0x1efc3f8828d0fea)))) (q (q (q (w 0x1f541e8829f02e6 0x80c2b545df8fda 0x15c43d487ad02ba 0x1fdc3ff8d3307ce) (w 0x387c40080330cae 0x187429687fb0466 0x12640aec1730c3e 0xa7c3df83d10bbe)) (q (w 0x1efa1f3c7d50fda 0x1fdc3f987ed04ee 0x9de1f3805701ae 0x9dc3fa849302b9) (w 0x1efc3f683d10faa 0x330c114415d853e 0x41c444867d00ca 0x2004390872b0ff6))) (q (q (w 0x12e40a384630412 0x1fc4146835f0fea 0x5cc3df83d102ba 0x1fdc3f987d50fda) (w 0x51e1f3805701ae 0x20043ea8a311291 0x324c25f858c82bb 0x4c43fd84550746)) (q (w 0x12f44f242298f7e 0x1bc19042778ffa 0x31e4075822d04d6 0xcc4008523125a) (w 0x222433e82770fee 0x1e443c7879b11c2 0x5cc3df83d11b6a 0x1f540a387fd0fda))))) (q (q (q (q (w 0x1fb44fd8db480df 0x51c3fe80331002 0x5ce6dc87ec81d7 0x29c2116ca7d0ff9) (w 0x9de32a826b8632 0x14dc1518375065d 0x9dc32c8229091a 0x1f8402f87ef0fea)) (q (w 0x1de444489410e96 0x1e5c3c787990f36 0x165411687f30c16 0x1efc3f683d102e6) (w 0x1f540a387fd002a 0x3ac3fb806f0ffe 0x1fb40a387fd02ba 0x28044fa892680df))) (q (q (w 0x51e093808881d7 0x57664785af0c89 0xc20b9c0d31145 0x5cc1bc84b50852) (w 0x8a6214856282e7 0x2ecc01881211499 0xfcc6ec80cb096a 0x8b612987d714a6)) (q (w 0x214c42584570741 0x27ac44e428d9062 0x1fdc3df87ed00be 0xc8625c83ae8547) (w 0x123c53382ad08ed 0xcbe14d8502855b 0xf921afcd5305a1 0xe862ae85610856)))) (q (q (q (w 0x11d21d1c1190005 0x47c2e443af80ba 0x26a1f3c48f0916 0x7fa04dc1310522) (w 0x160c69b4291813e 0x10ae23a847100c2 0x24fa22ac6b90f4d 0x30342678aed00f6)) (q (w 0x1d1c3a787310cfa 0x115622a8d3280f7 0x111404480cb1aa1 0x94c23b83c5024e) (w 0x12d45de8172878b 0x3ec01345039bb2 0x14541d041f783ee 0xf8c19143a1800e))) (q (q (w 0x32607f80fb0192 0x1e0229bc9bf0c71 0xd141e9424f849e 0x163659782d68ad7) (w 0x11da2d7cdd905ad 0x2cba2e4c3671936 0x15e434745df87c6 0x1796315862705d2)) (q (w 0x179426284c30d1d 0x13161b384708987 0x1274509811501ed 0x1796004802681ef) (w 0xdbe54a836f0ab9 0x34406383db004d 0x20e22f3c1cd038a 0x92c38945e98972))))))) (q (q (q (q (q (q (w 0x17ae5a88a708497 0x122a2f6c8b11519 0x23b411f45ef822e 0x7a43e245f18bea) (w 0xa7413941e99056 0x20b2139c80108ce 0x12e405c429d92e6 0x1fec1398955053a)) (q (w 0x120403487b90e96 0x1ed439880a50fea 0x120a05cc8010a9a 0x314343426184c2) (w 0x107425f868a818b 0x32da139c4ad0956 0x11e45e283d91a72 0xac69081d103ce))) (q (q (w 0x324013429d800e 0xb4c5cf83dd1b22 0x30f406c40c981a6 0x2cbc09080d305b2) (w 0x39c06481e68907 0x120c5978121023e 0x120e29186488193 0x1ff420c87290101)) (q (w 0xc5419d40818066 0x34c015808104a6 0x2f12040c0c9000e 0x34840e28dcd03f6) (w 0x3241f1851303ce 0x326a040c0810beb 0x298423c829d0042 0x17d4064802d095e)))) (q (q (q (w 0x11a41c883548bef 0x126424e85f703ce 0x17fc0408b29005a 0x34c01581210676) (w 0x20606480070bea 0xd5601988e31001 0x23cc32984b7159d 0x2a9c04083550f66)) (q (w 0x17d4064800701a6 0x34e42c486408103 0xf645538055053a 0x135c03181e71ade) (w 0x32400380d30102 0x18408040078bea 0x20666c880080ab 0x1122064c2330fa9))) (q (q (w 0x67610b8aa9033a 0x1fb20f3c4730fd9 0x2d54568425b84b6 0xc5c29a8924853b) (w 0x806012820086ab 0xa0a1ecc5411511 0x32c423e44498e9a 0x103432b8065019a)) (q (w 0x14d65e2850088e7 0x20022a0c5d31bad 0x16262ca859d0316 0x174e20586a307cd) (w 0x2ff22fac11f03fd 0x7fa2fbc74d1bda 0x6c404e408b8116 0x27605d80bf0366))))) (q (q (q (q (w 0x6ce1888b610259 0x17ec464894104c1 0x5040a1820e84c3 0x83e0878b2e8287) (w 0x29d20a4c14912e5 0x65408f85fd8236 0x285a0cac3171b86 0x1e2c27446038262)) (q (w 0x299a305c48f0d1a 0xac2045c68d0116 0x299c0ff84fd02c2 0xc542fe42b18d1a) (w 0xe346f685010056 0x94c3eb83c107e6 0xc9405a45fd8932 0x14e457a460d8c76))) (q (q (w 0x454059461f95f2 0x2ce570811d019a 0x6a60d481f10355 0x2ccc2ea801f1721) (w 0x7e2cb8ac50a86 0x135c69c80db0381 0x5ca06dc4df14fe 0xa240678ba90bbe)) (q (w 0x3cc08b41ab89ae 0xac18d833a8383 0x33846f18a7083e3 0x182c34680250802) (w 0x17d412b45d58066 0x1722eac5d509fa 0x175415685130a2a 0x182c62684fc8bab)))) (q (q (q (w 0x30d42ca80330bbf 0x189620580448c43 0x165424782b10c42 0x123c3124621986a) (w 0x36ec01982b10bbe 0xc42fa80448563 0x36ec15885c10b86 0x2c04d42b1891e)) (q (w 0x1d0c127807a8017 0x26e3358b6480f7 0x1dd429389ed02b6 0x127c64045c38ebe) (w 0x17d61f2855e8bbf 0x189643883751481 0x37642af80cb1c15 0x21ea316caa5038a))) (q (q (w 0x432327cc8f18f2 0x1ed44e7846506b6 0x436397873111ca 0x341a329cc9b184d) (w 0x1fc43f980d70972 0x70a32ec2a719aa 0x1efc3f887f30972 0xde448241c38ff6)) (q (w 0x91c25480b705a6 0x1ed43d9869b0dd2 0x199640a864505b6 0x19b4194810310f5) (w 0x2dc07182d306f2 0x133425481e505b6 0x1ba4123862717ea 0x1ed43d9869b11e6)))))) (q (q (q (q (q (w 0x1ac24184510992 0x19942d985b10992 0x1fdc22884c900d6 0x1ae400846100ae) (w 0x1ed439289d10fe1 0x118402b40e38992 0x30d450e85ca83cb 0xdc07080c28b67)) (q (w 0x3860868b448187 0x38c3a585df064d 0x1324322810d8f72 0x132408646279002) (w 0x1fc44be87be821b 0x1c943a589d113b6 0x193a332c7a70f56 0x2004313810d0b62))) (q (q (w 0x38c5b9864e821b 0x19b4086852d0fe2 0x199426884cd1826 0x1fdc674806b0992) (w 0x162035c80103ca 0x12a44ed8b41006e 0x1c9436a874b08ca 0x11443d387a10f56)) (q (w 0x16632d8194806f 0x38e264896f142d 0x10f2086ccbf1519 0x1fdc08687ab0e96) (w 0x38a086c06b0066 0x1ac32d8cf915fe 0x50a071c06b00b2 0x30c1e9859b05fa)))) (q (q (q (w 0x1ac438886930cce 0xd1401b8c2f0d42 0x363c12e80df020a 0x1ea450b846508c6) (w 0x1eac3a587a70e4a 0x1b542548041094e 0x11442648bf50f42 0x11445fa87a10f02)) (q (w 0x1fec03580330fee 0x1e84699403781c6 0x2dc5c586d50ff6 0x132416d8cf9124a) (w 0x1ac07180330fee 0x1647024037806e 0x1c943d38d330ff6 0xcc3fb84c913a2))) (q (q (w 0xdc24f87f100d6 0x1fbc33286c6806f 0x1fdc264810d00b2 0xde03580370066) (w 0x1fd206fc7790909 0x1efc01b87ed0876 0x303c108872e81c7 0x1fdc3fa8da90fe2)) (q (w 0x1fec04a806b0066 0x2f3434b40e381c6 0x1fa410182610836 0x1ea43d083510e62) (w 0x34cc2b88cd30f4e 0x132407187f50fda 0x1ac01987f708a2 0xf4c1a840e3806e))))) (q (q (q (q (w 0x56c2e187170b2e 0x9341ad83610002 0x317c09e89f30ef2 0x1e9c3d488f319a2) (w 0x34cc676857108aa 0xe72000c4510992 0x196c083890f19aa 0x13243f680010ff6)) (q (w 0x1ac01987f708a2 0x6071847b006e 0x33201bca6b14e1 0x1ae32d830508fa) (w 0x67c21989c716d1 0xe8c16b40e38a0e 0xd601a8266820b 0xe82086c45f10fd))) (q (q (w 0x50e0e68a830d6e 0x1f5c1bb862d1a41 0x1c1e58d29045a 0x3d4452415b84a6) (w 0x39c0cac40b09d2 0x7960a3847508ee 0x11da108c5af0a69 0x17cc1d483b31b82)) (q (w 0x14cc68f8bab034e 0x34a411d81cb0422 0x87c17981210062 0x198411c83cb03ca) (w 0x77459785330c32 0x11d40ca8476834f 0x16e402b4195828e 0x5e4181826483bb)))) (q (q (q (w 0x157c15f863a82f3 0xc42de857d0852 0x7a0f2c31b0632 0x139a108cac5079e) (w 0x18d4138421f8a5e 0xa20d5c4d70356 0x140a014c52b0416 0x135c0d5823b965e)) (q (w 0x2ecc28641ab8266 0x9c45978dd905b2 0x31ac0134261800e 0x99e238847506d6) (w 0x7de09381f705ad 0x1e020abc25902ad 0xb42125c35b0496 0x70414142598382))) (q (q (w 0x87411080cb05a2 0xbbc08b421d84a6 0x159a138c2d105b2 0x33f42f242fd925a) (w 0x7142f3803107ae 0x70416c43038396 0xc16129835f0383 0x99a1a8c42b00b9)) (q (w 0x46c0f84267898a 0xd7e079800283e3 0x65a06dc4e101b5 0x27520cbc4b708e2) (w 0x24d42af855d0d6e 0x19640f2865486c3 0x71453f41e58b6e 0xe763208377926a))))))))) (q (q (q (q (q (q (q (q (w 0xdde099863306ed 0x134a01ac0390069 0xe6220850709de 0xd721d0c515194d) (w 0xd4423a435d8b3e 0xe8e53f826686a3 0x1be21d4c4b90fe5 0x1eda1d9cbcf1936)) (q (w 0x195c02540df81be 0x18c27d804b80ca 0x11c42c7847887a7 0xb4221dc601069a) (w 0x35143f14105820a 0x150c42c89d312a2 0x19042b28105035e 0x19461a806304a6))) (q (q (w 0x273c1ab80e2820b 0x1ee439287310e96 0x38e25c86450f6a 0xec440041af8fea) (w 0x1fdc03287fb087b 0x1de465182108883 0x8c43aa86e90ed2 0x269c3da87b30f6e)) (q (w 0x2a241ec89a111f2 0x110441f883d1532 0x19461a87f71002 0x1106496864e87b3) (w 0x118e3ff80010fe5 0x11f632b85370095 0x294c289838f0781 0xbe43b087fa871f)))) (q (q (q (w 0xa644e1827d02d2 0x192418e828a890b 0xa1c415428b8972 0xa3425c8b0f0b3a) (w 0xa2c17c827b02d2 0x121403480650fee 0xa641298275071e 0x15c1ec880100ca)) (q (w 0x118c008847d0fe6 0x2a8c120814484f7 0x94c0518d4b04f2 0xa6412984a1090a) (w 0x18444008065089a 0x15c1ec853704f6 0x28e231801108fa 0x110c1eb83b70341))) (q (q (w 0xbb469c8c1f028a 0x2dc080428b8c82 0x116423284a900a6 0x1ba41458583112a) (w 0x4d43da87b30e4a 0xbe418a86490bf2 0x113414c825304fa 0x1fcc228880100ca)) (q (w 0x14dc13d86110fee 0x4423e805707b2 0x4d623180a31566 0x200418e843d1095) (w 0xc41ed8086851b 0xedc1dd828b0342 0x9040a28d39112a 0xbe453c8aa305a6))))) (q (q (q (q (w 0xa643fb8253051a 0x18443f98065089a 0x11f41ec853704f6 0x3044034801100ae) (w 0x118c0518ab3026a 0xbb460f81448147 0x840fa8144826b 0x5c09a82890c82)) (q (w 0x184405182451aaa 0x11f41ec853704f6 0x113423180650022 0x17da051c0570532) (w 0x2a8209ac3cb0a26 0xc9408b82d706f2 0x186c31a8509026a 0x194051805704a6))) (q (q (w 0x25e4418414594a6 0x1ed406f8755107e 0x28c23e88011c5a 0xe3a06fc065186a) (w 0x37e06f85370c2a 0x183405a854f1741 0x51406f863308ba 0x19402b82530aca)) (q (w 0x2fec2af40b594a6 0xc8c16082c70506 0x105c17788b300ce 0x4d430a8ded0c76) (w 0x94c1c783cb0a26 0x294c051826d00ae 0x1d2c1d4810880cf 0x12c4008e2d0f72)))) (q (q (q (w 0x37e03280570fee 0x37c03385390169 0xb5a033c0650146 0x2d6289854f0012) (w 0xc428086571965 0xc540688a7481bf 0xf041c680df0056 0x294c1e585131bda)) (q (w 0x37e033849300ae 0xd3443884231a75 0x2a9c28b80e50a02 0x124c051805714a6) (w 0x39603380df0096 0x149c20d83470135 0x1ba45c584a70082 0x1ed43d989f30d36))) (q (q (w 0x1fcc25c84510c8a 0x12c40080e5026e 0x19c1ca80df186a 0x11ec03280570fee) (w 0x19e58787f08083 0x9c40b881cb0309 0x26e051805704a6 0xa0c2af821d0309)) (q (w 0x139416082c71166 0xc8c07a858313ce 0x149a06fc53704a6 0x1944f987fb0b12) (w 0x21ac070819e81cb 0xdd407286f50e8e 0x185c32a83bd1002 0x94c138809b0aaa)))))) (q (q (q (q (q (w 0x10429c80a50fee 0x1a44b084b7002a 0x19430f81e301be 0x28c52985150a26) (w 0x139420389e705b6 0x1fd2070c53700ae 0xc5c40080e5863a 0x10402b87f705f2)) (q (w 0xbbc070410980d2 0x37c6ee810905a6 0x94c30f853703c6 0x145403280a300ae) (w 0x39206fca530a26 0x142404d806905f2 0x37c32b86131002 0x28c3fb8a530a2a))) (q (q (w 0x20aa04dc0570082 0x212c41c85e9051e 0x9c42aa860081bf 0xa0c02b825301c3) (w 0x4fc43540e584a6 0x1c9433e864105b6 0x1ed43dd835712c2 0x2004212864b077e)) (q (w 0xc5418b88bf0062 0x1fdc0c280e505f2 0x165402b83f300ca 0x26c2ef80150082) (w 0x3962a385130146 0x1802084c3130439 0x15c084825301ca 0x2d241d8895481cb)))) (q (q (q (w 0x37c3da83330e62 0xbe418b88010c96 0x19402b80a50fee 0x4d40708282826b) (w 0x1654084818501ca 0x1041f980a304a6 0x3ac3fd40e180ae 0xa1c034828302d2)) (q (w 0x20045ac87f701be 0x19402b82530316 0xccc2ce8b4881cb 0xc5c09a880101be) (w 0x15c3fb80e505f2 0x12e40cf40df80ca 0x1d2c5ac87f301c6 0xc5c40086490f72))) (q (q (w 0x15c03287f705f2 0x6ba071c0a3002a 0x200400a87f316b2 0x37c2ef80e30316) (w 0x28c3fb809b01c2 0x5602b804100ca 0x15c3fb804b0879 0x118c3f9801501aa)) (q (w 0x1063b387b6802b 0x1cc43a58aed033d 0x28e3da87b90137 0x1f543df800b0fe1) (w 0xbe42a782d88017 0x297432486010012 0x238412987d71002 0x15945528a8d0f42))))) (q (q (q (q (w 0x162c30540df8fee 0x94c3eb86230bfa 0x13c11f40e1802a 0x11141e185f3084e) (w 0xc541898d290062 0x12641978d47032a 0xdb45f283fb1a8a 0x188c06f82530fae)) (q (w 0x351c1e2404f802a 0xfec24c852d0536 0x11c23c40e3802a 0x7cc10081c505ae) (w 0x185c30a8aa9033a 0x1e3412987d70532 0x7dc0d640e5802a 0x2ff40e2823d0a5e))) (q (q (w 0x1f5c6358d2b004e 0x1922075c01504a6 0xb4c03482f90146 0x13a407a80ff0646) (w 0x5c0758479096e 0x38c3c680e5093a 0x20043fb80e1009e 0x294c28a82530fae)) (q (w 0x13e00a862301be 0x54051c48f09f5 0x164402284fa81bf 0x94c3eb80e301be) (w 0x543118a530a2a 0xdac2c584fa81bf 0x294c28a804f01be 0x13e00a82530fae)))) (q (q (q (w 0x25c43d088e11511 0x7e43fb84bd1002 0x22c45ee8745097a 0x97c02785b90fee) (w 0x13e3118d63002a 0x94c3eb83cb1bd9 0x3861298d8a81bf 0x19432083250209)) (q (w 0x38e00a825301b6 0xf32072c2531879 0x94c07282d905f2 0x13c3ff80651002) (w 0xdc44c9815681cb 0x39607080e50a2a 0xa0a075ca5d1c59 0x94c17782c1022e))) (q (q (w 0x14540b38156820b 0x36c32080e30b0a 0x1ecc3b4801504a6 0x1f52071c7b70ef2) (w 0x3ac071810501ca 0x13c3ff880100ca 0x12427d40e181c2 0x13c3ff80e101c7)) (q (w 0xa7412140e1802a 0xbb42c281c503fa 0x172405883d281cb 0xe8c01080e50a2e) (w 0x1946a2849902c6 0x2c600a82530c02 0x145c1a6804507a5 0x39600a82530c02))))))) (q (q (q (q (q (q (w 0xcbc072838f09f5 0x2c400a80650a72 0x2c602787ff01c2 0x2c402780e30ffd) (w 0x13e00a80a3002a 0x2a4a051c49d075d 0x23a058c14d0382 0xa6c0a3811f14ce)) (q (w 0x5412980b1195a 0x23e027847d062e 0x29d4079811b0005 0x23c14181d31526) (w 0x23e027831704a6 0xd3432a80d90811 0x65453384790c2a 0xc5c13e829b028e))) (q (q (w 0x54129860108fa 0x14ec19d40b1809e 0x30441a680a081b3 0x1a32070c0d91bba) (w 0x2c40708ded069a 0x54129808f0c02 0xd52047c04f062e 0x14ec62681850d6e)) (q (w 0x65453384790932 0xc5c30080a3028e 0x94c04787d708fa 0x50a058c015009e) (w 0x2a0c6c880f31446 0xc5c23e808f0162 0x3fc17b408f809e 0x46c07a80028163)))) (q (q (q (w 0x36c10080b1124a 0x23c027801504a6 0xa0c10c81848007 0x2e4c49280f5022e) (w 0x804058831704a6 0x2c6001808f009e 0x7c417683530061 0x62c53f81330862)) (q (w 0x23c00180b10cae 0x13c18b801504a6 0x195c099804a8007 0x1eaa025c04f002a) (w 0x23e31587a70136 0x26e16d87f7096e 0x23c0be8571098d 0xd5c30881ad02b2))) (q (q (w 0x195404d847908ea 0x5c12b86f105b6 0x21c69582d9124a 0x1f5c06f8ddd00fe) (w 0x1a400a87831a8a 0x94c001829904fa 0x1ffc0278059062e 0x2ba025c7f70096)) (q (w 0x45c02cc02101e6 0x1e0c13e804b0676 0xc5c0018299089a 0x3042001c253009e) (w 0xcec2718b4b03ba 0x1c12f8a7904fa 0xa640018253002a 0x14bc007404b889a))))) (q (q (q (q (w 0x30440d488f4809f 0x10ec6ec407f84f2 0x4ac0a88bb3019e 0xcbc00b807f0c02) (w 0x23c412980070bf2 0x351414c8003009e 0x172a027c04b002a 0x23f43d0804f096e)) (q (w 0xcc400804b05f2 0x12e00180630ffe 0x11e4050812702e5 0x146c2e58357096e) (w 0x12243a887a105b6 0x94c00a880111fa 0x18c3ff80331162 0x168c007404f8006))) (q (q (w 0x54428b8cfb065e 0x142402782f902e2 0x94c00a8601000e 0x172a007c04b0006) (w 0x2ecc027c4b70216 0x2d2c189814a80ff 0x1a3400a8003000e 0x180400788f10446)) (q (w 0xfec1298003002a 0xc03180150066 0x172412986f8801f 0x126400184f30042) (w 0x21e007829b002a 0x12646a38ae11aa5 0x11d2047c00f002a 0x21c5e7825301ce)))) (q (q (q (w 0xa6c24c84f30042 0x26e001800f002a 0x26c047852d09d5 0xa6c0438bcf08ee) (w 0x12642798021001e 0x2002043c0150006 0x18c3ff803300fe 0x101410b8dbc80ff)) (q (w 0xd5c1b68c49004a 0x10ec23c86150c2e 0x33c093804f08ea 0xbe4189803100fe) (w 0x18040198801000e 0xa6c0258253002a 0xc03187ff010e 0x2f42d9404f801e))) (q (q (w 0x84c11086150c2e 0x10ec0c28477096e 0xa0c0a88dd9069a 0x12c40080cf1822) (w 0x13c0a382ad0066 0x1804043800f0536 0x18c3ff8253002a 0x348433d404b8006)) (q (w 0x13c0a3804b173e 0x94c031800f0536 0x358a007c003002a 0x3c11684d702b6) (w 0xe00a80030066 0x3e0d3829f07f5 0x1cec0a9845d1c29 0x123c00740159a42)))))) (q (q (q (q (q (w 0xcc00180cd0116 0x28c1e581ab000e 0x2fa400a84b507c6 0xcc00182f30652) (w 0x2fa2007c3cb000e 0x123c117401584ae 0x12741ea80a28097 0x3262027c04b0122)) (q (w 0x1943ff87f7097a 0xc6c55a82db1002 0x16542aa801505ae 0x2cbc00782f90006) (w 0x48428040638cbe 0x1fe00182f3001e 0xc8a043c6570265 0x117463580a30122))) (q (q (w 0xc15f855f1446 0x21c18d8063165e 0x9bc6b2408f80fe 0x9c208835708da) (w 0x24419184bd18d6 0x26e3fb87ff0146 0x237c3fa83930fe1 0x9bc30e87fb053e)) (q (w 0x12dc3fb805d08d6 0xd5c2f88d6480bb 0x24424e8591177e 0x26c25b805d0646) (w 0x23c16b81c50a9e 0x2cbc00182770846 0xc6401880630cbe 0x1fc04387ff0636)))) (q (q (q (w 0x17603f8651001e 0x96a031c26b00fd 0x21c31b88010146 0xf9203fc0030266) (w 0x18c03f86b70852 0x197c02e855905ae 0x140202ec00f165e 0x542b183df115e)) (q (w 0x1f5c28982c90242 0xf2c007800300ba 0x30842008478801f 0x2a942af842907ca) (w 0x1744578d6280bb 0x11c0048119002a 0xb2c3eb83cb1bb2 0x176001800f059a))) (q (q (w 0x11d423c84990bc5 0xf5c68a855e80c7 0x246ec805d09d2 0xc08c801500c6) (w 0xf2c16587d7008e 0x17d202ec00f059a 0x21c2c184df05e6 0x2400a806300ba)) (q (w 0x1f5c1e58dd9008e 0x3c16582cd0232 0x13a4031400f8006 0x3c01385ff1546) (w 0x5842748478802b 0x5432f8d0d0e12 0x3c0318c2d004e 0x103c200855e802b))))) (q (q (q (q (w 0x56031801500bb 0x17fc28980470111 0xfd449a855d1a72 0x18c2c184e880c7) (w 0x540078c2d00ba 0x326c09385c680c7 0x158c1a58471093a 0x5400785ff165e)) (q (w 0x11c16c406380c6 0x54031807f8fae 0xb6200ac00f07ea 0x2cba031c7d71bb2) (w 0x5403185ff1116 0x1f5a00ac00f07ea 0x10a45d98ddb059e 0x7140038d210062))) (q (q (w 0x68c03740878396 0x195432d86150482 0x1264047c01709f6 0x313c04380a308ea) (w 0x9c0258a950396 0x11c00a81c50012 0x3c1fa80030fae 0x126424e808e8123)) (q (w 0x2a54048840b08ee 0x2402380270096 0x1f5c04381cb038a 0xc00783f5189e) (w 0x13c191408f802a 0x1f5c001802d0112 0x23c16980ff004e 0xfd400a81c514fe)))) (q (q (q (w 0x23c044402d801e 0x5400781c514fe 0xc8c025811c809f 0x3fc013802d009e) (w 0xfd43eb8015038a 0xb6007808f05a6 0x1f5c01680a31599 0x123c00783f50006)) (q (w 0x13c0448322809f 0x3c1fa87d7011e 0x18540d18466809f 0x4cc60f8a951002) (w 0x5c02780650316 0xc62781cb0932 0x28c04782d3002a 0x3c1fa87d7005a))) (q (q (w 0x2260c584fa809f 0x13c133808b010e 0x1f5c0518015038a 0x3c1fa8003005a) (w 0x11c41338c4d0d6e 0x23c169802d009e 0xfd400a81c50c02 0x10042ad402d801e)) (q (w 0x13e238878d081e 0x1952047c0890ffd 0x188c27e84fb0cb6 0x21c0878367011e) (w 0x2cbc2ff800f07ea 0x23e00a8551005a 0x12641c84091885a 0xfd4043804f0137)))))))) (q (q (q (q (q (q (w 0x5404885ff001e 0xb4597808f0692 0x3c1fa80870112 0x6b4037404f802a) (w 0x196c30a86110482 0x13ec00b80030caa 0x9c3c58499093a 0x156c43983db06de)) (q (w 0x21c0e581c5009e 0x2cbc2ff800f07ea 0x9a027c015005a 0x156c43983db0f16) (w 0x22620782f480df 0xd5c3ff8ba51519 0xf9c0308b7914fe 0x9c3c583670692))) (q (q (w 0x123c03785650112 0xb42ff8b2f009e 0x540e280870fee 0x56007800307ea) (w 0xb60108c2d0555 0x122c04f83a51b5d 0x11c45338349024e 0x12c4100404f891e)) (q (w 0x9c2c18aa5009e 0x2eac32f82d5005a 0x3c2a380890a96 0x17ba027c48f002a) (w 0x2cbc6e6888f069e 0x71416882d50bfe 0xb1403184e880df 0xbb40e280250796)))) (q (q (q (w 0x3c247804f00de 0x2cbc44784e880c7 0x7140128063173e 0x123c027806f05da) (w 0xd2c6e64025801e 0x1fc031c5ff165e 0x714012847114ce 0x13c1e5848f001e)) (q (w 0x144c1ed83fe804b 0x2002037c0470fae 0x83c1ba83a502d6 0x16543eb836907b6) (w 0x1fe0128027002a 0x2265978a050cbd 0x9c025806f00fe 0xf2c00a800f004a))) (q (q (w 0x10c42804025809e 0x122c26c8a710106 0xd2c1a483e71bc6 0x1e2c011851306ce) (w 0x240444023891e 0xf2c02780250046 0x8e00a800f0006 0x34cc3d387551455)) (q (w 0x1ffc3fb85b70ff6 0xd5c53f802589f6 0x84011878b08ea 0x2242898561010e) (w 0x13e1e5800f002a 0xf2c2b0808709f5 0x3c00a80890a26 0x454080406f8046))))) (q (q (q (q (w 0x17041c8810f08d2 0x13c24c806f04ae 0x144c01185610586 0x3c00a80890fae) (w 0x155c6168478809f 0x54044804f0696 0x10bc04d404f801e 0x1f5c011820f0f16)) (q (w 0x1be00780150112 0x155c03783570049 0x3f416a82610c82 0xf2c011804f01f6) (w 0x29fa012c00f002a 0x10ac027c637150a 0x8c3fa406f8266 0x20e043888e80ff))) (q (q (w 0x1584462834b08e1 0x2342043c51305aa 0x23e2ca880108ae 0x23c2db82370ff5) (w 0x83c2388375096e 0x7142ab802706d2 0x1bc3ff807f010e 0x91c2ca8c9b093a)) (q (w 0x20c3fb80250fae 0xf2c00780150112 0x83c217839080df 0x5423484e907b6) (w 0x126404180230fae 0xda4031802680ff 0x1fc027813280c7 0x1bc031847708f2)))) (q (q (q (w 0x2243eb83cb004a 0x163a012c00f002a 0x13e23c847101f6 0x61c30d83ab0c61) (w 0x17742f085db08ea 0x164c0b280fb0b76 0x22540278369004e 0x152416a81fb08ba)) (q (w 0x2243eb80250a96 0xf2c00a800f0006 0x13e4d287fa804b 0x19143db877903d2) (w 0x127412b8d291002 0xc3f6802d018e 0xb3c0118595001e 0xb600a8565004a))) (q (q (w 0x1022031c11b0009 0x8c00a8063000e 0xd9c0168007804a 0x3c42c7402d8fae) (w 0x94016847908e2 0x13a450f8420805b 0x542ca87ff096e 0x30b42c1840f0aca)) (q (w 0x943eb82cf005a 0x30b404b402d801e 0xb42b0834b000e 0x3c3eb8513059e) (w 0x28f43ed4007804a 0xfdc3fd870b0fbe 0x184432286e30f6a 0x347c6b181330c2a)))))) (q (q (q (w 0xc69485950fda 0x3c597855505a2 0x95c23c83571002 0x5c011801501a2) (w 0x11c32f84750932 0xf2c00380a3004a 0x8e69c84e8802f 0x8c26f88150ffd)) (q (w 0x5c25b82db1002 0x3442aa825705a2 0x2cbc32f80091bb2 0x3c1e58025000e) (w 0x22aa003c0150b2a 0x1fd45e384811206 0xee43da86df0e62 0x20043f680b90a9a))) (q (q (w 0xec43fd4009814a 0x3e40087f70fe6 0x1fcc3fb84510d35 0x91c400854d0f6a) (w 0x3e02b800e802b 0x5e003865700ca 0x52011c5ff0169 0x19400380570006)) (w 0xac01704ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711131221),(1,16711639223),(2,981891931754954907),(3,136904969986235),(4,5152348606010681328240270141571122),(5,1261117858102050838),(6,342297763620593673),(7,139654688800980),(8,1121517817478733993),(10,76473745641159921017249971),(11,1157564209167163579),(14,111234309995293599326330908),(15,33618574564461274516257848356446332465251927556130),(17,71637525804301904147398813),(20,108201738862866473240772638),(25,2089179),(26,11437260579666835709971),(27,1153061708514386107),(28,58493090925011556421734685194536452168),(29,17047027771),(30,13909408041459914563660),(31,196820165124143),(32,1724971023843836012),(33,126033542186047456325828627),(34,7969961830873822691480),(36,1139547609352544425),(37,1121514519011106964),(38,176484099547191),(39,1657456611650535497),(40,7464798278087610916414266827923484),(42,66498779238544706291056793),(43,16711901396),(44,631420149095897933972839309467),(45,693329840980671586912967008264),(46,1071985918763180202),(47,1540281106178695193),(50,16980582641),(51,109959686529116),(53,77078208564479683687039158),(57,12618473766408566792274),(59,495426198802079780),(60,70125113741322199256195157),(61,106691061280270691323944985),(62,23576045938027306682605586),(64,25637667002),(69,75263749806794129624449176),(70,1711436585126035515),(73,572019281257635899),(76,13208724541322499899462),(78,3948013100575580577819),(80,990909029164458135),(82,119861130461267),(83,4169315483214024024092),(85,6789090952340601839637),(86,102262970982492),(89,70125667494969168184418440),(97,1270046982769172501),(98,27203635044603238440722450),(100,11275214897),(101,1058448729051619482),(106,16980582512),(107,14631469139),(108,70730056509706099892699290),(111,1058464122482909335),(116,75263565330339046180200631),(123,9187446939737511895176),(124,563009333223972889),(131,1148554810352132283),(134,27506124907066108020056094),(136,15975290227836303171606),(137,1153060608600088764),(139,119857237680279),(147,10403119253),(150,193520153632793),(153,1153060608600088763),(164,391858252927279136),(167,72846562137745039782396073),(174,213880648228971),(182,196819964059715),(183,23622950944),(186,196820165058595),(188,1396146674501828655),(193,77682892718092603582914710),(198,1891581670068174928),(199,9335174015815238623358),(200,1333096279047479334),(201,72846340826355751168843929),(203,1135026967361912925),(210,213312839983132),(217,409872650027114521),(220,1477242805352472646),(221,15385706071992776499308),(222,117661972283475),(225,1080980472224481371),(228,8781713157804248031390),(231,954873079749312593),(233,1148518522038804630),(234,1053911040402358328),(237,114859537981652103437107245),(239,1657386792661942317),(242,1148557009375551675),(243,963870386016632891),(245,1441184869328953369),(255,9187446939738653106326),(257,233653805088815),(258,5192928284428276682154301262872759),(260,508957340327026713),(261,24025546799),(262,77380440014867096902631592),(263,909835989534859443),(264,4103829902888339174347881879449015193512017954),(271,1121528812661973145),(274,1630362445917413455),(275,633901773527709963193415270586),(276,1071985919098740906),(284,9372081033454244257961),(285,76473229051252266354827426),(293,15238798580670903394359),(295,227054654545955),(298,14631485523),(299,140203773485214),(300,65893467774016297914032279),(301,117659959230591),(302,23622950981),(310,75263565325835445680275609),(313,104575441046401095313932314),(314,1121515067961434281),(324,1139539913106489500),(328,616559127186137466857959137429),(329,369327608795947049),(336,1121528259953025116),(337,65893172468435096575606834),(343,15705137349),(344,5172638445975463466322176242810989),(348,23690469438),(350,16108044397),(369,140201558532279),(370,208915598368797),(382,1032557458388221129003198824476),(385,8670884048183659610267),(386,65894058083342404176658583),(390,4612194985665668800585),(391,968384433085554841),(392,1558295504352665629),(400,12544866943991743733845),(401,7158138430403755819156),(402,131957302050973),(403,23623565404),(405,69827377963093),(406,1135043461243666541),(407,1121523864859762841),(408,206716306710561),(409,572007186294161470),(413,70729171052474814881349786),(424,626468692387845065625224626329),(428,9482775008693370405032),(430,202317723697231),(431,981888633555632283),(432,5111756550914215096721305320775850),(434,77078356174462170028376232),(440,1058449279075770522),(441,9445872506202018709690),(443,626469599635634616806730596539),(445,188030851285077),(452,1585377030198665308),(457,508957341535363145),(462,626469599672591155348932886715),(464,1071986469458370723),(465,9335025395928023793826),(466,140203773485271),(467,1153061708111732923),(468,14227841115),(473,1053940179809796245),(474,69826169585726),(484,11275534393),(485,15772115107),(488,11274756151),(499,616559127186155482906608713880),(508,7969961824276417274009),(513,139652339515544),(518,9408979025202498945214),(522,8633832901059839606839),(523,9445872506202018709708),(524,16644489273),(526,218259165700130),(528,1794174),(538,1153061708111732919),(540,69825163034683),(544,26309804159),(547,17046167607),(548,873802793596797078),(549,1153058408100077721),(553,8633977046488377712712),(554,68727060783140),(558,15906611389),(561,16913473748),(563,131953610522751),(569,9408979025202498945230),(577,210023768047743),(601,4685981961959097630793),(608,68727597367325),(609,1824166764683681836),(613,76776087826056621218791593),(615,1540281106178498585),(618,76775977105069128298438825),(625,136905305702619),(627,1121523864859648153),(631,23622975517),(634,1148557009912398040),(637,17047437526),(639,572025879535648859),(648,76170222679954783218835542),(657,17047142463),(660,210022828556415),(667,1153060608600146107),(669,1753263),(672,34156102286599014943440937),(674,193520154091551),(678,210022828523647),(681,2089050),(693,12175328513094859710533),(699,1657393389933281325),(703,508956791511097417),(704,28521840678),(705,139104127639708),(707,562999987039445024),(710,873801694353637530),(722,33852911673072115048087580),(735,8855491090059950407735),(738,215511863255070),(740,7969952817077162311832),(743,7969961822624532332693),(745,5050896938168657515807610586448024),(746,5172638445975463556395269174657177),(753,1071985917353828522),(757,1153061708514386103),(758,208922913775707),(769,68725651243033),(774,77380587588830132275151036),(784,5172638445975463466322176242810991),(786,65289927183384523513405550),(799,4685968450062046019646),(809,8744657519176167129237),(814,8043735289221744386107),(819,213859441066002),(821,216058464321554),(822,216059135492124),(823,218257487577106),(825,224855362748446),(830,3547457),(831,572025879401300023),(835,213310356422684),(837,217708402933788),(838,1121517267924459716),(839,222656205258780),(841,213860246470686),(843,217708537167902),(844,28454830130),(845,28253503538),(847,414377900465750066),(853,3449113),(854,3514649),(857,3219739),(862,2804103279580172009500),(863,3186983),(864,106397868842550944512671776),(866,3449129),(867,208915598639163),(869,3186987),(870,3219755),(874,3383643),(875,3416379),(877,1396148323836420134),(879,3449143),(883,3383611),(884,3416411),(885,27985068082),(886,4575134837390646280220),(892,128655881027746),(893,3219787),(899,1148549312391143611),(902,3481929),(913,544986138151632969),(914,3449173),(916,25703686200),(918,3210102798083793805337),(920,3449175),(922,911158025127079014371506241564),(924,508939747201572905),(928,1058466322244468931),(933,3514721),(934,13020618931),(937,66527701696548),(938,3449189),(939,963886881912488028),(942,508967238280601641),(948,3416427),(949,3481963),(956,3481969),(962,1135009371954028636),(965,118761551593629),(977,563016481055932472),(990,111230030598389572188110872),(1001,1914161798733021384),(1008,170428262178857),(1010,4686036005156035461182),(1013,100065759715420),(1029,9445872497405590020283),(1030,9445872508402115772602),(1034,572025879535517756),(1060,108207494895616089901580343),(1064,1720503712730833002),(1066,1117012562744901725),(1080,972895730301067417),(1084,1153054011597381808),(1085,215509513912350),(1087,2877989343313283760146),(1091,2941049),(1092,3383607),(1094,2804202360970796040210),(1098,1139541013624758459),(1101,11437260579666835947561),(1103,3481957),(1107,3481959),(1111,140201558532283),(1112,15704498285),(1117,1630365194897940522),(1125,968391031363518614),(1127,188022595969103),(1130,66525151559718),(1131,66527835914278),(1132,196819963994185),(1133,208915598630972),(1134,4464621033075992297528),(1135,1153058408100339881),(1136,3383679),(1137,210022425870463),(1138,3416405),(1140,1657393389933256777),(1141,27918278712),(1142,9445818463005819003055),(1143,1153058408234655928),(1144,1121523864994226360),(1145,3416445),(1149,855786745887121558),(1155,3449209),(1158,990910679573176521),(1161,139104396091548),(1162,3416421),(1163,69827109437496),(1164,69827109281877),(1165,1134990677303566428),(1169,3137657),(1180,193521630388256),(1184,3383639),(1187,572004986935386174),(1188,25636626487),(1195,8523817022),(1196,3407993),(1199,968391031161823382),(1201,9445872496305608679618),(1202,1153060609002741948),(1203,32342123319906909152313362),(1207,1245217),(1209,188022327492681),(1210,846779546229620799),(1213,563016481458847800),(1215,508967238280863817),(1216,1441182670104338464),(1218,1441185969377484837),(1219,195720653922372),(1233,1657386792527667248),(1238,210015244656747),(1241,10201538617),(1244,1148557009375559868),(1245,25636626491),(1246,193521630388249),(1248,1531274456680013844),(1250,25637150847),(1254,193521630543945),(1257,1657386792662171689),(1261,23623073817),(1266,8120926233),(1270,196819963797539),(1273,3449191),(1285,968391031162069145),(1286,140754602672239),(1288,196820165550150),(1290,231454580334665),(1292,8523817073),(1293,563016481123303480),(1299,69826572542025),(1303,8523817067),(1309,113812272791734),(1319,66526292549654),(1321,15168135351),(1325,1148554810352271576),(1336,17114521774),(1343,139103053717676),(1348,25636626539),(1350,208915598770267),(1358,8670825501939333480623),(1359,3121495),(1361,9335110951675620638893),(1362,132507057873052),(1363,1053945129424142495),(1369,136902687924377),(1378,1630365194763722826),(1385,8892402629444485013660),(1397,11275280441),(1398,188022595969046),(1399,32039412254177979615526942),(1404,1153058407294886041),(1406,27505866598602031528951835),(1408,1153058408100192409),(1416,409875400551432265),(1419,1657386792661942313),(1423,193522435727433),(1424,193520154026057),(1426,2877989335616702365714),(1427,229254281846834),(1429,1153058409375523029),(1431,13020651699),(1432,9187469458837173657752),(1433,202317723713613),(1434,93699647064366906251853880),(1437,216060276678700),(1438,5192893617573557370555400063418538),(1439,23623073821),(1440,23623016477),(1442,188022327517206),(1452,16107167855),(1461,7969822189045649948808),(1469,990910129817329860),(1470,1657386792661917765),(1473,85772108750997),(1475,13624737989),(1477,1558296054712672282),(1478,1603402428120211564),(1479,990910129817362633),(1498,231459681386578),(1504,1153058408234295449),(1505,1747420847360221218),(1508,1585329197415997472),(1511,89620667891861),(1517,1531274456545517588),(1518,229256563884123),(1532,1441184869865873447),(1536,8892393622247847977167),(1539,1153061708312830135),(1542,188022595969094),(1543,188022595969097),(1545,25502392365),(1548,2804202359321729925138),(1559,4169315483214023999516),(1561,1080966177365491772),(1562,16108044399),(1564,8634031089683906158676),(1566,11946778787),(1567,1630365194897940554),(1568,1153058407294886057),(1569,1153058409979240617),(1574,124808261599429),(1576,24764055620),(1583,68727060791364),(1596,25636626479),(1598,544986138285875268),(1602,1153060609002922204),(1604,69826370789417),(1607,25636626463),(1610,1441211807900737568),(1613,107212853936277),(1617,195720317820963),(1621,572004986129989654),(1622,1148520721666203814),(1633,1441254147555000445),(1638,17047568495),(1639,1080966177365491837),(1642,12483739699),(1646,15704514681),(1651,69826572378185),(1653,17047175336),(1658,1657386792662163497),(1659,104575478007447636331159603),(1660,12483272765),(1666,1080967826901483688),(1670,9335124487216131555484),(1671,140202162512055),(1678,7932955736241568293017),(1681,9335137999664885350570),(1684,132507192090782),(1686,1720507014755827839),(1688,1148557009375371451),(1690,1139532216055341243),(1692,139101912670395),(1694,1441214007326613529),(1696,1148554810352115913),(1698,1121513418693992617),(1717,1878051627853299780),(1720,196819762405414),(1721,15235350727),(1722,10201014327),(1723,842270998262964375),(1727,1139540462862434491),(1732,13209309970783231475759),(1735,193521630543951),(1737,7261382436133034192561482596843538),(1741,193520154091600),(1749,1144046259231064189),(1752,1062978719843868847),(1757,138554573144173),(1768,9408902456310104449197),(1772,986394983572717723),(1782,968380584794800279),(1789,25302122558),(1792,8707921659766834151599),(1795,196824796561518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2264998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x19541648229115d 0x15c00180150012 0xf2c44a802300ca 0x91c2c18017000e) (w 0x1932004cb2f0682 0x159403287fb0082 0x200417c85950022 0x22542a582d50e0e)) (q (w 0x160c00b853701ea 0x8c30080070012 0x261e588950b06 0x1dc3af85191ad5) (w 0x1f541198e070eba 0x283415f805c802b 0x18ec20b80150b2a 0x119c40086570a6e))) (q (q (w 0xc3f687f30ff6 0x15c052800900ca 0x2acc3f84017800e 0x1fec3f589cd0047) (w 0x9600187b90e96 0x14dc32b88010a9a 0x19400180170022 0xea43fb4017800e)) (q (w 0x1c02b8017005b 0x1c02b802c802f 0x10632b83a6805b 0xc1c1e880c9066d) (w 0x1fb43dd867d0ff6 0xc032854d0006 0xb6c00b80411002 0x200401680650542)))) (q (q (q (w 0x119a016c0170082 0x4403288010006 0x104004802d0c82 0x1fca004c007002e) (w 0x243ff8001000e 0x1fdc25c8024800f 0xc3f683070c8e 0x1ffc0328007186a)) (q (w 0x100a004c0570002 0xf9a008c0030cae 0x12c23b836d0692 0x22c45ee4017891e) (w 0xb625e87fe804b 0x20040038ccd09fd 0x2600488008083 0x195c0c78bc10385))) (q (q (w 0x15c3fb80090c86 0x1fcc00087ff00ca 0xf1c59884b4808f 0x1f9431f87f7096e) (w 0x333440084470082 0x1fb410f81070ff2 0x1243ff88b10006 0x842020c047000e)) (q (w 0x146c474857713da 0x1dac36a87f90ff6 0x1e843aa89f30ef2 0x1fb454687a70f52) (w 0x30d445884610006 0x10400384e30fee 0x10602380490ffe 0x1fec61a85bf0fd9))))) (q (q (q (q (w 0x104023c003000e 0x20040208c388097 0x1ffc0008003020e 0x176003804b00ca) (w 0x1484077813b0d79 0xd5c3148c130a86 0x1a343aa88f30ed2 0x12dc3da87b307de)) (q (w 0x10543f286470c7e 0x1043f683071912 0x22c400181071002 0x1943ff805d000e) (w 0x1ecc42840418096 0x22c400185a70376 0x10402e80650ffe 0x1c02581071002))) (q (q (w 0xaf2025c7f50083 0x237c3e9405d800e 0x25402f80110e66 0x1fdc00180410fda) (w 0x1f1202fc00709c6 0x8c020801111be 0x17461a897f00be 0x4600380470ff6)) (q (w 0x27b42bb801f0ff1 0x1dac36a851b02da 0x1d544f98a150ef2 0x2a343d387a90f42) (w 0xc3f680110ffe 0x1743fb8c3508c2 0x1fd400384e30ff6 0x27cc42440118082)))) (q (q (q (w 0xc1c4a483b50f6a 0x10400187ed1002 0x7e1bf8395000e 0x1fdc012872f181d) (w 0x1ffc003801f0066 0x1fc200fc01100ca 0x1d545c640239a82 0x19fc3da8499096e)) (q (w 0x8c400894908a6 0x22c400187ed003e 0x4403287ff000e 0x104001825a803f) (w 0x1ca011c011043e 0x350422b8a8d153e 0x8c40080330fee 0x1ffc00388b10006))) (q (q (w 0x4400f821f00ca 0x12e400a40118096 0x1ffc0328c350ff6 0x1c00187ed0002) (w 0x15c3fb8041014a 0x5600887f30022 0x1efa00fc0110fe5 0x1fd43ab872d1566)) (q (w 0xbe430682db0752 0x1fb4004840d0cae 0x1fdc02080a50006 0x1940088057002a) (w 0x1c00f80010ffe 0x43ff8065057a 0x1b72001c007003e 0xcc3fb87e1004a)))))) (q (q (q (q (q (w 0x832003c0030fde 0x260c480650cae 0x462068a3b08e5 0xc00387ff0012) (w 0x1e2c552400784be 0x86c10a85e3167a 0x13dc32a848f14e2 0xc32d85b700d6)) (q (w 0x23c42ea829e8013 0x123c004853909ea 0xb6c32b8112802b 0x5442587390a22) (w 0xc3f780070012 0x42003c18904be 0x14bc3ea40118006 0x13a00fc48f14b6))) (q (q (w 0x1fbc04687a90ef2 0x1ffc61a8dbb0006 0xcc3fb87ff097a 0xa440454023803e) (w 0x9624784750d1a 0x123c011804906c9 0x174c0224023803e 0x23bc5958bc1004a)) (q (w 0x27415a4025891e 0x1dac3738ac50a86 0xb8404687a90f42 0x1ffc25e856905f6) (w 0x1f6c41788310092 0x1fd400f8c350046 0x1fbc01987f70492 0x1752003c0070006)))) (q (q (q (w 0x11bc022401f8092 0x5400f808b002e 0x1c3fa848f0012 0x1a4005400784be) (w 0xa6c07486ab03fe 0x236c3f688ef0f4e 0xcc3fb80070cb6 0x11ec0018cf919d6)) (q (w 0x43f980650ffe 0x822005c0650ffe 0x1fc43df87f30972 0xcc3fb826d0faa) (w 0x5e005820c802b 0x82200fc00306e5 0x1f543f887bf097a 0x3dc00b86570ffe))) (q (q (w 0xcc3fb8019002a 0x1fb400587fb002b 0x1ef200bc47b000e 0x1de409886390aca) (w 0xe4c3998149096e 0x173422b8c0f087e 0xcc3fb86570fe2 0xe4c30187c48033)) (q (w 0x643ff82e1097a 0xcc3fb80030fde 0x161c06a87fe8033 0x1efc01987f70262) (w 0x663fa80190fe2 0x132a011c00319d5 0x12e40e740418092 0x12aa022c50f0a16))))) (q (q (q (q (w 0x29a023c2730976 0xe4c3fd404b825e 0x73c21c404f897a 0xe24190405d907e) (w 0x1ed43dc87250e96 0xc3f7805d0a52 0x17602b87f71002 0xc0409882b90089)) (q (w 0x17425c87c7107e 0x1fdc00187ef1002 0x10d4250404580ae 0xfc577405d8c3a) (w 0x1a6434f88a706b6 0x1fec6c783eb017e 0x1d1c25384a90a0e 0x1fb4124869b0e7a))) (q (q (w 0x114425c80030fde 0x1160208044807f 0x6202fc06508c5 0x115c59a40639602) (w 0x18bc3d386df176a 0x2c03180091162 0x296c30e852f050a 0x17c6a0800319f2)) (q (w 0xcc3fb84bd0cb6 0x79a004c0650ffe 0x310c3f6800708ae 0x24247849d0032) (w 0xcc3fb8d410cb6 0x2602f80030fde 0x2c7c062400b8046 0x1c417281db056a)))) (q (q (q (w 0x32ac47986d70e96 0x1ee42c385fb08b6 0x4c44a3837f0f66 0x1fc43fa80810602) (w 0x8e46a2848f0f7e 0xc3ff8cf90fde 0x13466140199002 0x2c10f80190fda)) (q (w 0x1ffc02f80091002 0x1032004c00300ca 0xb843ff86570226 0x34f40f582f905b6) (w 0x2e11980030fde 0x1b46c98b250321 0x3034240816f0706 0x27cc3a588cf099e))) (q (q (w 0x1bd437b86c50e62 0x1fdc12a81b30016 0xf2400187ef0066 0x4c400487fb0faa) (w 0x2e01187f50f7e 0x306200ccafd008d 0x317c22a83ed068a 0x129c06084bd0faa)) (q (w 0x1b5422b83110952 0xc3f786c70f42 0x243fd87f5097a 0xcc3fb86570ffe) (w 0x2e0058b010046 0x4c432b844b0f7d 0x95402781490ffe 0x10fc3fa80330fee))))))) (q (q (q (q (q (q (w 0x12ca026c0090ff6 0x10fc026880116b2 0x35143fa87fb0fe2 0xc9a005c0090016) (w 0xdec3fb8ab30972 0x1ee4398874b00ae 0x20044dd803b0f6a 0x2c3f980030fde)) (q (w 0x17e6208756809f 0x2be43df807b13b5 0x243fd857f0fe2 0xc3f787f5089e) (w 0x7c2b2805f0faa 0x195c01987f70972 0x1fcc00087ff009e 0x314467a400b8016))) (q (q (w 0x30d43ea87f9057a 0x243fd404f8012 0x11dc1ab804f00bf 0x13842e4874d0766) (w 0x195c5808435101a 0x12424780090006 0x8c27a85390016 0x2c024848f0012)) (q (w 0x2400a8830809f 0xeb450540638016 0x196005832f01ee 0x2e0c3a683750131) (w 0x1e2c23b85c90b9e 0x1943fd8c5f06ae 0x27cc03184f705c6 0x1fdc25e88db0f4e)))) (q (q (q (w 0x2c2478dab0066 0xc3ff8cf90012 0x35143f8404f809e 0x20fa027c7f3009e) (w 0x2c0048015002e 0x1fbc01d804f072a 0x1043f940178006 0x10600b82990016)) (q (w 0x21424b81830c39 0x17411340638532 0x1884186401f803e 0x2402487ff0562) (w 0xe5403180330fee 0x5c02787f30016 0x5e00487fb0082 0xc0228657003d))) (q (q (w 0xa6423080570012 0x5c00087ff0016 0x20042ce8624803f 0x7c24b87fb00c6) (w 0x200200fc00b0012 0x7c02f8067002a 0x15c3fb84b90016 0x81200ac01708c2)) (q (w 0x2c00480030cae 0x118402b80010ffe 0x124c13a803b002e 0xc3f7800b002a) (w 0x3e004800e8017 0x3c004853309a9 0x3e00187ef0076 0x14cc00584e71985))))) (q (q (q (q (w 0x1fdc46d87ad0cfa 0x63c3ff8cf90066 0x1fcc001800f0c86 0x190c0c787ff0002) (w 0x35c1494001801e 0xf4400187ef0faa 0x3c019800b0fda 0xc1ac40158002)) (q (w 0x3e000800b001e 0x2c0018009199d 0x150408987f8802f 0x1ffc61987d505b6) (w 0x1fbc17d8cd5002e 0x1fec3f683d10006 0x2c0008015001e 0x1c01d40018012))) (q (q (w 0x2c3f6800108f6 0x92007c0030fde 0x1c00780490cc2 0x11ec00587ed0012) (w 0x432e40078002 0x1fbc00380570fee 0x1fca000c0030016 0x118c008853d007e)) (q (w 0x1fdc000800b0012 0x44a003c0230066 0x1c32b80111a0a 0x2c00180090002) (w 0x1c00b87fe800f 0x339c3f840078046 0x1fec003825b1566 0x2c00087f50012)))) (q (q (q (w 0x2c4402687f2801f 0x2acc3f8843f0023 0x200401987f70546 0xbec0038cd5001e) (w 0x2c3f680030fde 0x243fd80010fea 0xcc00887f68007 0x1fc421f80010fea)) (q (w 0x243fd80071566 0x3c6738800801f 0x1c6ba8ab30fe2 0x43fa80090ff6) (w 0x6001800b0fda 0xc4c0a740038ffa 0x83c19140078396 0x12bc23f83750e82))) (q (q (w 0x31f44e0835700a6 0x6946514009896e 0xb441af82d88017 0x8408b400f9aee) (w 0x612008c33b03a2 0xc5c141860102a2 0x164002401584a6 0x5fc19d811b0df2)) (q (w 0x94c0198283002a 0x4412c4015862e 0x30f400740118676 0xcc18b80150022) (w 0x4629d800f84a6 0xcb43e8885501f1 0x4404287f710ce 0x246a00ac0010066)))))) (q (q (q (q (q (w 0xd3400a819703aa 0x37b40428a53090e 0x71c65682850022 0xc5c01983050432) (w 0x12008c00f005e 0xb4416c86f901e6 0x4414181d30432 0x94c019800f0056)) (q (w 0x15e401e4005862e 0x144c4b18d22801f 0x7cc0f688791a1a 0x16dc01980ff05e2) (w 0x1964642857d03ca 0x2a72008c57d1372 0x1e4200aca710ca2 0x1ffa00bc60517ba))) (q (q (w 0xcc3fb80170022 0x2f0a00bc0030aca 0x2c9c44d845f0cce 0x1814001401f8dd6) (w 0xe2c17184488047 0x33e446d4025871a 0x18143c888f30057 0x1ff401987f70ffe)) (q (w 0x1fda01dc0010022 0xae47980330056 0xf941fe865111d9 0xc646d88e010a26) (w 0x29c401780170066 0x1fdc008802c807b 0x1e143fe403f8066 0xfe008803f0002)))) (q (q (q (w 0xf401f81cb06c1 0x16dc0198a71005e 0x29c200bc0170022 0x1e00b85b7000e) (w 0x16d200bc02b12b1 0x5dc4f688d5083e 0x229c3758179083a 0x181c3c788890f2e)) (q (w 0xac12380148057 0x15e4261868b0ee2 0x14f416d82e905ce 0x23cc01987f70c86) (w 0x1fdc4798a8d11b6 0x420c87ed0066 0x173420c87ff11d6 0x1c01b80030022))) (q (q (w 0x1fd2003c0010076 0x1e444798a8d001e 0xcc3fb86050ffe 0x400380110ffa) (w 0x323c63c8692800f 0x46000884c801f 0x20ca00ac0010945 0x4430402b8002)) (q (w 0xf6000885a8077 0xa9201fc0010cc5 0x420c40418002 0x21414b827e8003) (w 0xcc5178800808b 0x1405640498ff2 0x5a026c02d199a 0xcd42854005800a))))) (q (q (q (q (w 0x2a243dc88150e96 0x1ffc00080051002 0x1243fb802d0ff2 0x1fdc3ff8001009a) (w 0x248c04040058092 0x12618780b2802f 0x4c2988001050a 0xcac3f9404d95d6)) (q (w 0x1c400804d0936 0x5a026c7ff000a 0xc5413e404f8c86 0x94c2be8c010062) (w 0x3764004823a80a7 0x1a402985150a26 0x1fdc4728941168a 0x181448c87910f1e))) (q (q (w 0x14c40c98285009e 0x1fcc227800115d6 0x337424a87f50936 0xcc03c87f68013) (w 0x1fd43f980091002 0x4c29884950936 0x4c024400995d6 0x2bac02680090a62)) (q (w 0x1baa004c2850002 0x2ac2854049848e 0x126c3f984b91382 0x12413e831f16d6) (w 0x25043a58aed00d2 0x1e443c7879911ca 0x1efc00982850c0a 0x1fdc0008aeb052a)))) (q (q (q (w 0x4e23d803304aa 0x1fec0098a191001 0x4e14a87bf0012 0xdfc30285810f2d) (w 0x4e0b480130fe2 0xbe412a86490841 0x23844a0828112e6 0x1814527878f00d2)) (q (w 0x136000828508f6 0x1e3c4708d0f0101 0x11414082530c0a 0x2bac14a87bf010a) (w 0x1812022c2850002 0x40c08a711bf6 0x15e17c805395d6 0x94c3f7830100a5))) (q (q (w 0x1efc02280571a3a 0x14e0008aeb052a 0x6040298a711001 0x1165758001008a) (w 0x1143fa80130099 0x1a4024827e809b 0x1e443c789410902 0x1fd400982850c0a)) (q (w 0x11401982550002 0x2450c87fa8027 0x1343f880131002 0x2e3a004c2950f7e) (w 0x734181401389be 0x1161ee87f68067 0x1fda024c3e30fed 0xf843fb404d89da)))))))) (q (q (q (q (q (q (q (w 0x15e27887f680a7 0x1fda02cc4db0fed 0x34c3fb405d89ae 0x18e06787f680bf) (w 0x1fda032c4dd0fed 0x12d43fb40679bb2 0x1b625284fa80d7 0x1402037c4a507c9)) (q (w 0x6c00e4071894a 0x154c00385ec8037 0x143c590804a803b 0x3449c4073887e) (w 0x2c5c1cf839b16fa 0x1ca006c43f03be 0x10fc2eb800d06fa 0x1de2d488d8801b))) (q (q (w 0x1e8a03ccbf91ae1 0xc3ff800519f2 0x259c25640058ff2 0x17ec128812500f7) (w 0xcdc19c81d7036a 0xbfc05f82b7056a 0x93c128807a80ff 0x1ba42a987f90dd6)) (q (w 0x1ee3f782df05ba 0xaec0da8967008d 0xb7c03d85fb08be 0x1ba433e807f05ba) (w 0x1e443c7879b0dae 0x2fc3fc80030c0e 0x11e3f782ff0aa6 0xa03dc0030012)))) (q (q (q (w 0xe5c4c3407f8012 0x30d415e88dd1422 0x20e3fc80030ff6 0x1fcc0de84b90e45) (w 0x190c32c8d31006e 0x72043c0030aa6 0x1ffc303879111e6 0xc03f8083010e)) (q (w 0x21e6078552803b 0x432044c6590bd5 0x335436d86eb164e 0x21c3fa80890fda) (w 0x1e443c788891282 0x20c30387ef0aa6 0x1ec00187f900ee 0x2444f801d000a))) (q (q (w 0x1e5c01140058006 0x160018887000a 0x93401a80750085 0x6dc05f82ff08be) (w 0x1b2c349866702f6 0x57c1e786bb0d7e 0x30fc45d822513a6 0x1de410188890036)) (q (w 0x1e3c09c89150ed2 0x235c3a987910f2e 0x1fec61a82bd0c0e 0x1fca00dc7f90006) (w 0x6c0238d310a8a 0x181c3cc874b0aa6 0x6da00ec00300fe 0x21ec366866b04a2))))) (q (q (q (q (w 0x150c1a1820703b2 0x50428d851d044a 0xc440b6888c8047 0x94466a80890fea) (w 0x1e443748553054e 0x169201ac797114e 0x1fcc5a08d9b070a 0x1fbc01b8d310fea)) (q (w 0x8c2b6856f006a 0x1446b85270282 0x245400d86590b9a 0x1d2c3cb88a70ed2) (w 0x154c375801d0f32 0x1fc30387910ff2 0x2cec59f40058006 0x8e3368d310fe6))) (q (q (w 0x8c3f780bb0959 0x15b42b7853f0cda 0x30343fa40238aa6 0x335433780890686) (w 0xd62a982a704a2 0x301c3f9824b0fd9 0x4f401a87ef1a62 0x1a5c011851b0a3a)) (q (w 0x16542d485ab10f6 0x19643fc86eb000a 0x1ba448a85530036 0x1d2c3c789410f22) (w 0xc03f86070f32 0x1b6411a4005803a 0xacc19b841d0362 0xbec3f086db02ee)))) (q (q (q (w 0x1fbc16d87ed00f2 0x1fd469889650112 0x17ec22884570fe6 0x229c444867d000a) (w 0x1e5c3c7879b0dae 0x1fe400186070f22 0x1fc00d86590b9a 0xb450d40058aa6)) (q (w 0x1fc00287ff1162 0x25ea002c0030aa6 0x1ffc0018553097a 0x2400280070ff6) (w 0x261400f401b8006 0x2f2200ec26502ee 0x6941b1812f097e 0x7428e851f0ae6))) (q (q (w 0x9940bb86670dfa 0x1d2c3c78889122a 0x2c9c3cd867d0f32 0x1e44375845f08a2) (w 0x26f43df401d8c0e 0x7e465895f0fe2 0x4a4098887f00f9 0x76131801c8047)) (q (w 0x1fb401289390fe1 0x167c0b48023003a 0xdd4293852b0416 0x1e5c4538069003e) (w 0x117c59387990e96 0x115c3fa84510fe6 0x1fc30387910dd6 0xc00280070ff6)))))) (q (q (q (q (q (w 0x144c2ae401d8aa6 0x29c46e881bf00de 0x4c24683a30b0a 0x268a011c55309ee) (w 0x30bc012c693034a 0x24e40dc8129025e 0x1a4c0058028805b 0x4a4097887f164a)) (q (w 0x2e293859f0a56 0x2c9401481370045 0x1654295801b10fe 0x1e5c45385270b3e) (w 0x1fec001807f0c0e 0xe72014c005000e 0x22bc69c83a30b0a 0x4443f780358796))) (q (q (w 0x4c246800b0052 0x167c01687f109ee 0x1e6c293820b0b2a 0x1c343bc8791122a) (w 0x1e643a58797114e 0x1fec001807f0c0e 0x1fcc22f8005000e 0x115c3fa801b08a2)) (q (w 0x123401a400b8aa6 0x1fc43f784f70026 0x4a412b89390222 0x1e643a5879b0206) (w 0x1fec001807f0c0e 0x11443f98005000e 0x154c22b87f50036 0x19ac0ba86728053)))) (q (q (q (w 0x1fb2016c7030e0a 0x4c413487bf010a 0x1fd400689390a4a 0xb41c3403588ae) (w 0x15940e48022805b 0x13e41d2802d06ba 0xa401a87f109ee 0x740058375003e)) (q (w 0x115c22f87f30fea 0x154c3758b2708a2 0x1c343bc87910036 0x1e3c4448797114e) (w 0x1fc30387990e96 0x1400387fb0006 0x34e41d2839c8017 0x12e46c7401d8026))) (q (q (w 0x15943fa801d0fe6 0x104c1ae8385115e 0x1e5c3bc801b0aa6 0x1fc30387990e96) (w 0x1400387fb0006 0x13bc0948024803b 0x168421f893900e6 0x1de42a9800d0b3e)) (q (w 0x1e643a587970e1a 0x1fec001807f0c0e 0x1af2006c005000e 0x4a412e850b097e) (w 0x4f40af86bb0d26 0x1e4448a87530a36 0xc30387990e96 0x7e119822b0462))))) (q (q (q (q (w 0x181c3cc874b0a1d 0x1744025800300fe 0x1fc2a9801f0ae6 0x2c00280070ff6) (w 0x2f6c53f87f2803f 0x2a8c25f80ed0c82 0xaa416d87ef0dda 0x154c19e833f05f2)) (q (w 0x1e44472801b0c46 0x1fc303879b0cfa 0x159400582470006 0x1c3fd85750ae6) (w 0x141467b4023800a 0x17146c485d705d6 0x4a409785fb10f6 0x4bc336868f0dde))) (q (q (w 0x154c2b985750046 0x1e44374801b0c46 0x19f43cb88a70ef2 0xc03f86070f36) (w 0x2c00280070ff6 0x1bec2b54023803e 0x4a4282887b094e 0x137c3f9402587e2)) (q (w 0xcc2c18bdb0822 0x37425f80ed004e 0x1bb455182d105a6 0xbe415482db0fde) (w 0x9419e833f1302 0x17641ab843307e2 0x8c3a982030a36 0x188c29e8553003e)))) (q (q (q (w 0x1ba447289150036 0x19f43cb87790f22 0xc03f86070f36 0x91c00280070ff6) (w 0x1fba00dc00b0bf6 0x7420d83810032 0x15d446b85270282 0x6c1ae859f0ae6)) (q (w 0x229c005800d0fe2 0x1e443cb86e90ef2 0x1c3fd807f0c0e 0x160018553000a) (w 0xc2003c49b1219 0x1aa005c057009a 0x18c02a400d80c6 0x124289855a8033))) (q (q (w 0x6c56980668037 0x34d431d401b80c6 0xfc31e401d8c72 0x8e6948d22803f) (w 0x183c3c788e11a59 0x7c4898640804b 0xa6157806a803f 0x600080251001)) (q (w 0xa2016c3250ca5 0x841d14029824e 0xe8a019c28906e2 0xcc07d82ed179e) (w 0x1aa019c475024e 0x3ec0798479170e 0x1e3c4708080806b 0x10e4d98609006f))))))) (q (q (q (q (q (q (w 0xb42c180fb0225 0xfc23a84710c72 0x326c2c6402d802a 0x294c0004047824e) (w 0xec513803c8003 0x3134000803d8056 0x4cc0f7804708ee 0xfc4008d39003a)) (q (w 0x137c2708a7f002a 0x24c3f74001805a 0x10c00ac02b0076 0x200401684b70002) (w 0xbe447d8d2c8003 0x2a405088010c92 0x11e4099800108e2 0x1e3c470803f1016))) (q (q (w 0x25d2000c0090c12 0x9432481ef04a6 0x1e3c53f845d11c2 0xf400486090002) (w 0xfc400801d0266 0x1e3c47085288003 0x200400ec0090c12 0x1d2c25d8050804b)) (q (w 0x1edc3dc84390ef2 0xc044dd843f0666 0xac01d80110fde 0x160c06e8035004a) (w 0x203408986390aca 0x46000803f1002 0x4425b801d0029 0x255a000c8010002)))) (q (q (q (w 0x333448b40118a46 0xc40080158012 0x6c02f8d28803b 0x96022806b0037) (w 0xae28983db0ab5 0x190469c806d0049 0x6000801d0afa 0x2dc25484570fe9)) (q (w 0xbe4008825305a6 0x1ca43c886490dd2 0xbb425b80090c12 0xc000805d14fe) (w 0x600180171002 0x8c2be80451afd 0x17409981cb007e 0xb61cc851a8047))) (q (q (w 0x2c01180150005 0x2e400800100ae 0x16c2878c950059 0x4b409886a10d0e) (w 0x2c843fc87bf02ba 0xcec0178070802b 0x94c16c8155154e 0x245423080148047)) (q (w 0x1e6c33e874b0f22 0x1e64356878f11c2 0x1b0200ac0090c12 0x279409887190976) (w 0x20bc3e2815d135a 0x46c0388413002a 0xbe40088a530046 0x1e64470874b0c92))))) (q (q (q (q (w 0x2400586090f1e 0x294c6b988708017 0x400584910906 0x2e00180090e52) (w 0x17cc219896f0a1d 0x9f4020819b0332 0x2cbc00880df0506 0x16541ce8d390056)) (q (w 0x1d2c324864505f2 0x18243c7879911c2 0x4cc01f857d0002 0xdda00ac0090016) (w 0x19241a882f90c6e 0x1e3c2ca88e10742 0x12440998607122e 0x15f40008009002a))) (q (q (w 0xc0058133007e 0x600180171002 0x15f432080251a71 0x2e02e8133007e) (w 0x4c400f80190f81 0xfa40b78d390246 0x3c38c873f0072 0x17423086231292)) (q (w 0x191442885990b5a 0x1e3c4708001072a 0x2430487990e96 0x7c03182d2801f) (w 0x2f3c06c401580ba 0xdac0038479024e 0x17400a8d3905de 0x18400f40158016)))) (q (q (q (w 0x126c00384751a72 0x94c4e28014800f 0x18243c788e1001e 0x3e000800b0012) (w 0x12345bd802908e9 0x1740058007001e 0x1722005c06d0002 0xe8c010851707f2)) (q (w 0x94c52982d102aa 0x4c69c848d11c6 0xddc0038032801f 0x191417c8595001e) (w 0x4c69c848d0c92 0x2439480010016 0x182401b88010006 0x600280030012))) (q (q (w 0x1cd2003c4370319 0x192c5a0830b0612 0x1de459987990e96 0x241c00386050f2e) (w 0x2002003c8010c0a 0x2384003400b96b2 0x1fec3f986070f1e 0xc00080090016)) (q (w 0x11940618b8a800f 0x2e22888e50dd2 0x1d143c883310a15 0x110464786b30016) (w 0x2002005c4b90c92 0x194006400f8022 0x714018802700a6 0x34e416982d7062a)))))) (q (q (w 0x92006c0cb04a6 0x15f400d800d00b2 0x1c00e800f009e 0x2a003c0031002) (w 0x26ec3f9878f11c2 0x24304878f11c2 0xc4008001000e 0x78428e4001800a)) (q (w 0xbf2003c57b0c52 0x1ffc0038c8f0982 0x229c3c888f3122a 0x181c3c788e10f2e) (w 0xc00288010002 0x30012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h26 h32 h44 h48 h50 h52 h58 h59 h61 h64 h90 h105 h111 h114 h115 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u51 := (R (R (R Z4057 u26 26) u90 90) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2264998 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4062 u26 26) u90 90),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1113 7),(R u70 Z1940 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z504,(R Z1373 u123 123),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3351⟩,⟨Z682,(R u32 Z1538 32),(R (R u111 Z2432 111) u112 112),Z3641⟩,⟨Z929,(R u51 Z1758 51),Z2783,Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4086,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u71 Z1988 71),(R Z3103 u123 123)⟩,⟨Z557,(R (R Z1423 u90 90) u96 96),(R Z2271 u112 112),Z3412⟩,⟨(R u111 (R u71 Z732 71) 111),(R Z1581 u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3707⟩,⟨Z996,(R (R Z1825 u44 44) u52 52),(R u51 Z2813 51),Z3873⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4120,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1213 u72 72) u96 96),(R Z2034 u8 8),(R (R Z3209 u122 122) u125 125)⟩,⟨Z599,Z1457,Z2335,Z3505⟩,⟨(R u1 Z806 1),Z1640,(R (R Z2721 u49 49) u61 61),Z3756⟩,⟨Z1035,Z1849,Z2846,Z4017⟩⟩,⟨⟨⟨Z460,Z4162,Z460,Z460⟩,Z1336,Z2117,(R (R Z3314 u96 96) u112 112)⟩,⟨(R u6 Z638 6),(R u32 Z1485 32),Z2374,Z3577⟩,⟨(R (R Z892 u66 66) u90 90),(R u50 Z1710 50),(R Z2751 u125 125),Z3787⟩,⟨(R u6 Z1074 6),Z1892,Z2889,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4067,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z516,(R u32 Z1381 32),(R u111 Z2214 111),Z3373⟩,⟨(R u7 Z694 7),(R u32 Z1543 32),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3653⟩,⟨Z951,Z1773,Z2794,Z3840⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4102,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u32 Z1168 32),(R u111 (R u71 Z1999 71) 111),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z569,Z1429,(R (R Z2299 u47 47) u61 61),Z3432⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1585 u96 96),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3713⟩,⟨Z1001,Z1832,(R u51 Z2818 51),Z3877⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4127,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),(R (R Z2059 u72 72) u112 112),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z610,Z1465,(R u48 Z2341 48),Z3515⟩,⟨(R u65 Z826 65),(R u65 Z1670 65),Z2729,Z3761⟩,⟨Z1043,Z1860,(R Z2855 u115 115),Z4022⟩⟩,⟨⟨⟨Z474,Z4166,Z474,Z474⟩,(R Z1346 u59 59),Z2154,Z3318⟩,⟨(R u6 Z647 6),(R u32 Z1497 32),(R Z2379 u112 112),Z3591⟩,⟨Z898,Z1724,Z2755,Z3803⟩,⟨(R u70 Z1086 70),Z1905,Z2900,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4074,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),Z1952,Z3095⟩,⟨(R Z525 u67 67),(R u32 Z1392 32),Z2253,Z3380⟩,⟨(R Z709 u47 47),Z1550,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3661⟩,⟨(R Z973 u52 52),(R (R Z1797 u67 67) u115 115),(R Z2804 u114 114),Z3859⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4109,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1178 32),(R u111 (R u71 Z2004 71) 111),(R (R Z3184 u58 58) u64 64)⟩,⟨Z577,Z1449,(R u111 Z2306 111),Z3441⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1593 32),Z2692,Z3719⟩,⟨Z1013,Z1837,(R u51 Z2823 51),Z3881⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4131,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1235 57),(R u57 Z2070 57),(R u111 Z3247 111)⟩,⟨Z618,(R Z1476 u125 125),Z2348,Z3522⟩,⟨(R u65 Z834 65),(R u65 Z1682 65),Z2736,Z3775⟩,⟨(R Z1053 u69 69),(R Z1874 u5 5),Z2875,Z4029⟩⟩,⟨⟨Z481,Z1354,(R (R Z2164 u105 105) u122 122),Z3327⟩,⟨(R u70 Z664 70),(R (R Z1528 u90 90) u96 96),(R u111 Z2421 111),Z3613⟩,⟨(R u51 Z905 51),(R (R Z1744 u66 66) u114 114),(R u50 Z2764 50),Z3824⟩,⟨(R u70 Z1095 70),(R u6 Z1918 6),Z2907,(R (R Z4051 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4079,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),(R u7 Z1968 7),(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z550 u44 44),Z1410,Z2263,Z3386⟩,⟨(R u71 Z726 71),Z1575,(R u50 Z2560 50),Z3689⟩,⟨Z982,Z1812,Z2808,Z3863⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4113,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1193,(R u48 Z2022 48),(R (R Z3205 u122 122) u125 125)⟩,⟨Z586,(R Z1453 u61 61),(R u48 Z2330 48),Z3467⟩,⟨(R u1 Z795 1),(R (R u32 Z1610 32) u64 64),(R (R Z2696 u114 114) u115 115),Z3733⟩,⟨(R Z1027 u5 5),Z1841,Z2835,Z3885⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4158,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u121 Z1260 121),(R u57 Z2078 57),Z3292⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),Z2362,Z3547⟩,⟨Z845,(R u50 Z1696 50),Z2745,Z3782⟩,⟨(R u6 Z1063 6),Z1883,(R (R Z2885 u52 52) u64 64),Z4034⟩⟩,⟨⟨Z490,Z1365,(R (R Z2168 u105 105) u122 122),Z3335⟩,⟨(R u70 Z674 70),Z1534,(R u111 Z2427 111),Z3619⟩,⟨(R u51 Z916 51),(R u51 Z1749 51),(R u50 Z2770 50),Z3829⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z2911,(R (R Z4058 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z3052⟩,⟨Z507,(R Z1374 u123 123),(R (R Z2194 u44 44) u59 59),Z3352⟩,⟨Z686,(R u32 Z1539 32),(R (R u111 Z2433 111) u112 112),Z3644⟩,⟨Z935,(R u51 Z1760 51),Z2787,Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4087,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u111 (R u71 Z1993 71) 111),Z3158⟩,⟨Z562,(R (R Z1424 u90 90) u96 96),(R Z2274 u112 112),Z3415⟩,⟨Z739,(R Z1582 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3708⟩,⟨Z998,Z1828,Z2814,Z3874⟩⟩,⟨⟨⟨Z391,Z4121,Z391,Z391⟩,(R (R Z1214 u72 72) u96 96),Z2038,Z3211⟩,⟨(R Z601 u5 5),Z1459,Z2337,Z3508⟩,⟨(R u1 Z809 1),(R u1 Z1644 1),(R (R Z2722 u49 49) u61 61),Z3758⟩,⟨Z1037,Z1850,Z2847,Z4018⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4163,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,Z1339,(R (R Z2138 u44 44) u58 58),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u6 Z641 6),Z1490,(R Z2376 u112 112),Z3578⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R Z1715 u2 2),(R Z2752 u125 125),Z3789⟩,⟨(R u6 Z1076 6),Z1895,Z2890,Z4043⟩⟩⟩,⟨⟨⟨⟨Z161,Z4068,Z161,Z161⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z519,(R u32 Z1382 32),(R (R Z2220 u105 105) u123 123),Z3375⟩,⟨(R u7 Z697 7),(R u32 Z1544 32),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3654⟩,⟨Z952,Z1774,(R Z2800 u114 114),Z3841⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4103,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1172 32),(R u71 Z2000 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z574,Z1430,(R (R Z2300 u47 47) u61 61),Z3434⟩,⟨(R u32 Z751 32),(R u32 Z1588 32),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3715⟩,⟨Z1002,Z1834,(R u51 Z2819 51),Z3878⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4128,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R (R Z2061 u72 72) u112 112),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨Z612,Z1466,(R u48 Z2342 48),Z3517⟩,⟨(R u65 Z828 65),(R u65 Z1673 65),Z2730,Z3762⟩,⟨Z1045,Z1864,(R Z2857 u115 115),Z4023⟩⟩,⟨⟨⟨Z477,Z4167,Z477,Z477⟩,(R Z1347 u59 59),Z2156,Z3319⟩,⟨(R u6 Z648 6),(R Z1506 u26 26),(R Z2381 u112 112),Z3596⟩,⟨Z900,Z1730,(R u50 Z2758 50),Z3806⟩,⟨(R u70 Z1089 70),(R u6 Z1909 6),Z2902,Z4047⟩⟩⟩,⟨⟨⟨⟨Z187,Z4075,Z187,Z187⟩,(R u71 Z1142 71),Z1958,Z3096⟩,⟨(R Z526 u67 67),(R u32 Z1393 32),Z2257,Z3382⟩,⟨(R u71 Z720 71),Z1571,(R u121 Z2531 121),Z3663⟩,⟨(R Z976 u52 52),(R (R Z1798 u67 67) u115 115),(R Z2805 u114 114),Z3860⟩⟩,⟨⟨⟨Z368,Z4110,Z368,Z368⟩,(R u32 Z1181 32),Z2011,Z3198⟩,⟨Z578,(R Z1450 u61 61),(R u111 Z2317 111),Z3443⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1595 32),Z2693,Z3721⟩,⟨Z1019,Z1838,(R u51 Z2824 51),Z3882⟩⟩,⟨⟨⟨Z421,Z4136,Z421,Z421⟩,(R u121 Z1255 121),(R u57 Z2072 57),(R u111 Z3257 111)⟩,⟨Z622,(R Z1477 u125 125),Z2354,Z3525⟩,⟨(R u65 Z835 65),(R u65 Z1685 65),Z2738,Z3776⟩,⟨(R Z1055 u69 69),(R Z1875 u5 5),(R (R Z2880 u52 52) u64 64),Z4030⟩⟩,⟨⟨Z484,Z1356,(R Z2165 u105 105),Z3328⟩,⟨(R u70 Z667 70),(R (R Z1529 u90 90) u96 96),(R u111 Z2422 111),Z3614⟩,⟨(R u51 Z907 51),(R (R Z1745 u66 66) u114 114),(R u50 Z2765 50),Z3826⟩,⟨(R u70 Z1097 70),(R u6 Z1920 6),Z2908,(R (R Z4052 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4080,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z552 u44 44),Z1411,Z2264,Z3388⟩,⟨(R u111 (R u71 Z727 71) 111),Z1576,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3690⟩,⟨Z986,(R (R Z1820 u44 44) u52 52),Z2810,Z3864⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,Z2023,(R (R Z3206 u122 122) u125 125)⟩,⟨Z590,(R Z1454 u61 61),(R u48 Z2331 48),Z3488⟩,⟨(R u1 Z798 1),(R (R u32 Z1611 32) u64 64),(R (R Z2697 u114 114) u115 115),Z3735⟩,⟨Z1031,Z1843,Z2836,Z3886⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4159,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u121 Z1261 121),(R u57 Z2080 57),Z3295⟩,⟨(R Z631 u69 69),Z1481,Z2363,Z3572⟩,⟨(R u50 Z849 50),(R u50 Z1701 50),(R Z2747 u125 125),Z3783⟩,⟨(R u6 Z1067 6),Z1884,Z2886,Z4036⟩⟩,⟨⟨Z493,(R Z1370 u123 123),Z2170,Z3337⟩,⟨(R u70 Z676 70),(R u32 Z1535 32),(R (R u111 Z2429 111) u112 112),Z3620⟩,⟨(R Z919 u3 3),Z1751,(R u50 Z2771 50),Z3830⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),(R u57 Z2928 57),(R (R Z4059 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u70 Z1944 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z510,Z1375,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3353⟩,⟨(R u7 Z688 7),(R u32 Z1540 32),(R u48 Z2450 48),Z3651⟩,⟨(R (R Z947 u67 67) u115 115),(R u51 Z1763 51),Z2788,Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4088,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u71 Z1994 71),Z3178⟩,⟨Z567,(R (R Z1427 u90 90) u96 96),Z2276,Z3417⟩,⟨(R u32 Z742 32),(R Z1583 u96 96),(R u51 Z2613 51),Z3710⟩,⟨Z999,Z1829,Z2815,Z3875⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4122,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1215 u72 72) u96 96),Z2043,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z602 u5 5),Z1460,Z2339,Z3510⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),(R (R Z2725 u49 49) u61 61),Z3759⟩,⟨Z1039,Z1851,(R Z2853 u115 115),Z4020⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4164,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R Z1344 u59 59),(R (R Z2140 u44 44) u58 58),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u6 Z642 6),Z1491,(R Z2377 u112 112),Z3579⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1720,Z2753,Z3792⟩,⟨(R u6 Z1077 6),(R Z1900 u69 69),Z2896,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4072,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨(R Z521 u67 67),Z1383,Z2251,Z3376⟩,⟨(R u7 Z700 7),Z1547,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3656⟩,⟨Z953,Z1777,(R Z2801 u114 114),Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4104,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1174 32),(R u111 (R u71 Z2002 71) 111),(R (R Z3182 u61 61) u64 64)⟩,⟨Z575,Z1434,(R (R Z2302 u47 47) u61 61),Z3437⟩,⟨(R u48 Z752 48),(R u32 Z1589 32),Z2690,Z3716⟩,⟨Z1003,Z1835,Z2820,Z3879⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4129,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1232 57),(R (R Z2062 u72 72) u112 112),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z613,Z1468,(R u48 Z2343 48),Z3519⟩,⟨(R u65 Z830 65),(R u65 Z1676 65),Z2732,Z3763⟩,⟨Z1048,Z1866,Z2859,Z4027⟩⟩,⟨⟨Z478,(R Z1348 u59 59),Z2158,Z3320⟩,⟨(R u6 Z650 6),Z1516,(R u111 Z2419 111),Z3602⟩,⟨(R u51 Z902 51),(R (R Z1742 u66 66) u114 114),(R u50 Z2759 50),Z3820⟩,⟨(R u70 Z1091 70),(R u6 Z1912 6),Z2903,(R (R Z4048 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4076,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R u7 Z1962 7),Z3097⟩,⟨Z527,(R u32 Z1394 32),Z2258,Z3384⟩,⟨(R u111 (R u71 Z721 71) 111),Z1572,(R u121 Z2532 121),Z3665⟩,⟨(R Z977 u52 52),Z1799,Z2806,Z3861⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4111,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1186 u8 8),(R u48 Z2016 48),Z3199⟩,⟨Z579,(R Z1451 u61 61),(R (R Z2327 u105 105) u125 125),Z3446⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u32 Z1599 32),(R (R Z2694 u114 114) u115 115),Z3722⟩,⟨Z1022,Z1839,Z2830,Z3883⟩⟩,⟨⟨⟨Z428,Z4137,Z428,Z428⟩,(R u121 Z1257 121),(R u57 Z2074 57),(R (R Z3259 u123 123) u125 125)⟩,⟨Z625,(R Z1478 u125 125),Z2360,Z3531⟩,⟨(R u65 Z837 65),(R Z1687 u105 105),Z2739,Z3778⟩,⟨Z1057,Z1880,(R (R Z2881 u52 52) u64 64),(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨Z486,Z1360,(R (R Z2166 u105 105) u122 122),Z3331⟩,⟨(R u70 Z668 70),(R (R Z1530 u90 90) u96 96),(R u111 Z2424 111),Z3616⟩,⟨(R u51 Z911 51),Z1746,(R u50 Z2766 50),Z3827⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),Z2909,(R (R Z4053 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4081,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),(R u7 Z1974 7),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z553 u44 44),Z1421,Z2265,Z3390⟩,⟨(R u71 Z729 71),Z1578,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3691⟩,⟨Z987,(R (R Z1823 u44 44) u52 52),(R u51 Z2811 51),Z3866⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4118,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1202,(R u48 Z2025 48),(R (R Z3207 u122 122) u125 125)⟩,⟨Z592,Z1455,(R u48 Z2332 48),Z3495⟩,⟨(R u1 Z800 1),(R (R u32 Z1612 32) u64 64),Z2700,Z3737⟩,⟨Z1032,Z1847,Z2840,Z4015⟩⟩,⟨⟨⟨Z451,Z4160,Z451,Z451⟩,(R Z1263 u90 90),(R u57 Z2081 57),Z3301⟩,⟨Z633,(R u32 Z1483 32),Z2365,Z3574⟩,⟨(R u50 Z858 50),(R u50 Z1705 50),(R Z2748 u125 125),Z3784⟩,⟨(R u6 Z1069 6),Z1886,Z2887,Z4037⟩⟩,⟨⟨(R Z495 u3 3),(R Z1371 u123 123),Z2185,Z3339⟩,⟨(R u70 Z677 70),(R u32 Z1536 32),(R (R u111 Z2430 111) u112 112),Z3632⟩,⟨Z925,(R u51 Z1752 51),Z2781,Z3831⟩,⟨Z1105,(R u70 Z1935 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),(R u70 Z1946 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z512,(R u32 Z1380 32),(R u111 Z2203 111),Z3372⟩,⟨(R u7 Z691 7),(R u32 Z1541 32),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3652⟩,⟨(R (R Z950 u67 67) u115 115),(R Z1768 u3 3),Z2793,Z3839⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4089,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1163,(R u71 Z1997 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z568,Z1428,(R (R Z2297 u47 47) u61 61),Z3427⟩,⟨(R u48 Z746 48),(R Z1584 u96 96),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3712⟩,⟨Z1000,Z1830,(R u51 Z2817 51),Z3876⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4123,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,Z2049,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z609,Z1462,(R u48 Z2340 48),Z3512⟩,⟨(R u65 Z824 65),(R u1 Z1653 1),Z2727,Z3760⟩,⟨Z1041,Z1852,(R Z2854 u115 115),Z4021⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4165,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R Z1345 u59 59),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨(R u6 Z644 6),(R u32 Z1496 32),(R Z2378 u112 112),Z3589⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1721,(R u50 Z2754 50),Z3801⟩,⟨Z1079,(R Z1901 u69 69),Z2897,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4073,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1132,(R u70 Z1951 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z522 u67 67),Z1384,Z2252,Z3378⟩,⟨(R u7 Z703 7),Z1549,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3658⟩,⟨Z954,(R (R Z1795 u67 67) u115 115),(R Z2802 u114 114),Z3858⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4108,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1176,(R u71 Z2003 71),(R (R Z3183 u58 58) u61 61)⟩,⟨Z576,Z1445,(R u111 Z2304 111),Z3439⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1590 32),Z2691,Z3718⟩,⟨Z1004,Z1836,Z2821,Z3880⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4130,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),(R u57 Z2067 57),(R u111 Z3245 111)⟩,⟨Z616,Z1471,(R u48 Z2345 48),Z3521⟩,⟨(R u65 Z832 65),(R u65 Z1679 65),Z2733,Z3764⟩,⟨(R Z1051 u69 69),Z1869,Z2869,Z4028⟩⟩,⟨⟨Z480,Z1351,Z2161,Z3321⟩,⟨(R u6 Z653 6),Z1517,(R u111 Z2420 111),Z3603⟩,⟨Z903,(R (R Z1743 u66 66) u114 114),(R u50 Z2760 50),Z3823⟩,⟨(R u70 Z1093 70),(R u6 Z1914 6),Z2906,(R (R Z4049 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4078,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z3098⟩,⟨(R Z549 u44 44),Z1409,Z2259,Z3385⟩,⟨(R u71 Z723 71),Z1573,(R (R Z2537 u114 114) u115 115),Z3670⟩,⟨Z981,Z1800,(R u51 Z2807 51),Z3862⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4112,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R u48 Z2019 48),Z3200⟩,⟨Z580,(R Z1452 u61 61),Z2329,Z3465⟩,⟨Z792,(R (R u32 Z1609 32) u64 64),(R (R Z2695 u114 114) u115 115),Z3724⟩,⟨(R Z1025 u5 5),Z1840,Z2834,Z3884⟩⟩,⟨⟨⟨Z434,Z4138,Z434,Z434⟩,(R u121 Z1258 121),(R u57 Z2076 57),Z3291⟩,⟨(R Z627 u69 69),(R Z1479 u125 125),Z2361,Z3540⟩,⟨Z840,Z1693,Z2742,Z3780⟩,⟨(R u6 Z1060 6),Z1881,(R (R Z2884 u52 52) u64 64),Z4033⟩⟩,⟨⟨Z487,Z1362,(R (R Z2167 u105 105) u122 122),Z3333⟩,⟨(R u70 Z670 70),(R (R Z1533 u90 90) u96 96),(R u111 Z2425 111),Z3618⟩,⟨(R u51 Z913 51),Z1748,Z2768,Z3828⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2910,(R (R Z4054 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4085,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123)⟩,⟨Z556,(R (R Z1422 u90 90) u96 96),Z2269,Z3403⟩,⟨(R u111 (R u71 Z730 71) 111),Z1579,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3696⟩,⟨Z993,(R (R Z1824 u44 44) u52 52),(R u51 Z2812 51),Z3868⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4119,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1210 u72 72) u96 96),(R u48 Z2028 48),(R Z3208 u125 125)⟩,⟨Z596,Z1456,(R u48 Z2333 48),Z3498⟩,⟨(R u1 Z804 1),(R (R u32 Z1613 32) u64 64),Z2703,Z3742⟩,⟨Z1034,Z1848,Z2841,(R (R Z4016 u26 26) u90 90)⟩⟩,⟨⟨⟨Z454,Z4161,Z454,Z454⟩,Z1322,(R u57 Z2083 57),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u6 Z635 6),(R u32 Z1484 32),Z2372,Z3575⟩,⟨(R (R Z866 u2 2) u26 26),(R u50 Z1707 50),(R Z2750 u125 125),Z3786⟩,⟨(R u6 Z1073 6),Z1890,Z2888,Z4038⟩⟩,⟨⟨Z503,(R Z1372 u123 123),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3341⟩,⟨(R u70 Z679 70),(R u32 Z1537 32),(R (R u111 Z2431 111) u112 112),Z3635⟩,⟨Z926,(R u51 Z1754 51),Z2782,Z3832⟩,⟨Z1110,(R u70 Z1938 70),(R u121 Z2943 121),(R (R Z4061 u26 26) u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
