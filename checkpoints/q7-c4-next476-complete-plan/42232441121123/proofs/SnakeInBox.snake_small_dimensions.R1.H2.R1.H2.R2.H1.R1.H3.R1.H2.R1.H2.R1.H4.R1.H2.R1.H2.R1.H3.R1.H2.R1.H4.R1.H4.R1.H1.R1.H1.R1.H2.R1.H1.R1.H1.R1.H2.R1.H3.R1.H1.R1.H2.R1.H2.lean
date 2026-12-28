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
private def s2264998 : Store4 := (node (node (node (node (node (lf 548899) (lf 97318524526761) (lf 1531274456545771540) (lf 210015244632126)) (node (lf 819742003801809042) (lf 103916399648923) (lf 139103053717661) (lf 3408183)) (node (lf 10551816850933027127318) (lf 13356277955) (lf 13355938164705535475786) (lf 3342703)) (node (lf 8560118009301034107016) (lf 120410416439491) (lf 140203773485231) (lf 1638472))) (node (node (lf 1417373) (lf 12282388627) (lf 14564384967) (lf 3219847)) (node (lf 119309428007061) (lf 8389107741) (lf 139652608147614) (lf 3178821)) (node (lf 10805821596) (lf 116561655931074) (lf 1941613) (lf 3424633)) (node (lf 129205167055019) (lf 15906480331) (lf 141303419347121) (lf 136351656640566))) (node (node (lf 10134659219) (lf 100617327796375) (lf 1117012018962432152) (lf 3293453)) (node (lf 120409073885339) (lf 8523341855) (lf 1859747) (lf 3424597)) (node (lf 2751766563) (lf 1646665) (lf 139104127639757) (lf 3408255)) (node (lf 12684992683) (lf 1712335) (lf 25233924152) (lf 136352864600136))) (node (node (lf 1237015) (lf 101717107875993) (lf 6241869853) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 1144019320927797406) (lf 127558517047462) (lf 3408225)) (node (lf 819750800968704162) (lf 8560262142083443769540) (lf 69826438324271) (lf 138548666662936)) (node (lf 16040468655) (lf 132505178579145) (lf 208915598639164) (lf 128657491050586)))) (node (node (node (lf 1597603) (lf 97318457409704) (lf 121510330671253) (lf 140754603065534)) (node (lf 1253401) (lf 102816351084699) (lf 1135028616763637916) (lf 3359035)) (node (lf 12819095707) (lf 15235375299) (lf 13355938164155175485482) (lf 3457393)) (node (lf 58827831894059) (lf 981897982156300482) (lf 1974385) (lf 1917034))) (node (node (lf 148439304618014) (lf 1499191) (lf 119311441764553) (lf 3416479)) (node (lf 7969822186296669536392) (lf 103916332482716) (lf 193520221159456) (lf 3227975)) (node (lf 3422855203) (lf 47833655337027) (lf 8389501035) (lf 3539321)) (node (lf 1053944578930204834) (lf 14832738501) (lf 8892402629997261095088) (lf 116560715481146))) (node (node (lf 12013756563) (lf 828762948696850582) (lf 1558296054712647706) (lf 3244303)) (node (lf 120409073868947) (lf 69823216672799) (lf 195720318304324) (lf 3408215)) (node (lf 11544076450) (lf 1477224663142154248) (lf 1135039063399416012) (lf 3539327)) (node (lf 15906250925) (lf 16040714443) (lf 141303956185305) (lf 119860995244116))) (node (node (lf 47832447000599) (lf 101717040758936) (lf 6241820749) (lf 3277083)) (node (lf 14832345243) (lf 4094107681) (lf 16175145161) (lf 3514795)) (node (lf 10920724719606218145800) (lf 8560262142083443753096) (lf 140203907735787) (lf 102265856147496)) (node (lf 12819226791) (lf 5839167571) (lf 141304224653533) (lf 139652607492186)))) (node (node (node (lf 145140366901257) (lf 1466419) (lf 118761551593620) (lf 141304224751857)) (node (lf 10330428900450345598984) (lf 846779546229620890) (lf 14698602655) (lf 3350935)) (node (lf 1564831) (lf 5167980613) (lf 130307900334251) (lf 3359091)) (node (lf 96218878664867) (lf 5167996997) (lf 1657386792662171696) (lf 2080894))) (node (node (lf 13825851550) (lf 11437233557518980268054) (lf 119311441666201) (lf 3547567)) (node (lf 50031738724379) (lf 1564735) (lf 193520221159456) (lf 3490121)) (node (lf 12013838499) (lf 118210990497987) (lf 7584194637) (lf 3391869)) (node (lf 4094042157) (lf 1695823) (lf 811091) (lf 136351925076026))) (node (node (lf 10182981046451145187346) (lf 3825655849) (lf 14832853147) (lf 3178773)) (node (lf 1286173) (lf 140200551866543) (lf 15638225095) (lf 3539287)) (node (lf 11342766243) (lf 128106595147973) (lf 1135039063399170220) (lf 102264782405656)) (node (lf 8707709976289488486564) (lf 1712209) (lf 140754200363224) (lf 138552693194836))) (node (node (lf 100615582834835) (lf 1531963) (lf 8389369885) (lf 3178789)) (node (lf 12684861589) (lf 1441185969645944864) (lf 15638012073) (lf 3424613)) (node (lf 101716168335497) (lf 58829979639883) (lf 16175194319) (lf 119858042454056)) (node (lf 1450033) (lf 5839151171) (lf 140754468831420) (lf 139653681234026)))) (node (node (node (lf 13423018121) (lf 3959840803) (lf 188022327492678) (lf 141304157634800)) (node (lf 101715094462601) (lf 4094124061) (lf 17114521759) (lf 3473729)) (node (lf 2214830105) (lf 117111478853827) (lf 1071986469458690218) (lf 3539315)) (node (lf 129204227498147) (lf 6241755205) (lf 141303419363561) (lf 117659958689846))) (node (node (lf 3422724115) (lf 105015777091751) (lf 136903762026649) (lf 3178765)) (node (lf 102815008792731) (lf 4228309039) (lf 811043) (lf 3178833)) (node (lf 12013887651) (lf 13893165251) (lf 8389500973) (lf 3506557)) (node (lf 7315365933) (lf 5302214727) (lf 1859763) (lf 117661166649416))) (node (node (lf 117108525703317) (lf 66524279136297) (lf 1810525) (lf 3277079)) (node (lf 4093911069) (lf 860289795624386718) (lf 15637995687) (lf 3178845)) (node (lf 100617059360931) (lf 119310502125705) (lf 62129856929839) (lf 119856968712216)) (node (lf 7449600047) (lf 7583965261) (lf 2072701) (lf 131955757547606))) (node (node (lf 118209782161559) (lf 11584834534455804051482) (lf 121510733455517) (lf 3162411)) (node (lf 2214846487) (lf 5033730115) (lf 1117024664621220008) (lf 3359083)) (node (lf 8560118009301034123428) (lf 129206509478091) (lf 17114718443) (lf 138549740404776)) (node (lf 3288703017) (lf 1744981) (lf 25636626542) (lf 138555109113976))))) (node (node (node (node (lf 141841429446674) (lf 132503030849709) (lf 1531270608053633044) (lf 17249067247)) (node (lf 963857191877664914) (lf 105015911276715) (lf 1135028616763703500) (lf 3424567)) (node (lf 10805829787) (lf 13624713411) (lf 13355938164705535475754) (lf 3375473)) (node (lf 1400875) (lf 129206509461699) (lf 17114718415) (lf 1736788))) (node (node (lf 1679517) (lf 12550824099) (lf 14564384919) (lf 3227907)) (node (lf 6789122479188201341064) (lf 11658900734477227884572) (lf 139652339712158) (lf 3227973)) (node (lf 10805821592) (lf 116561924366530) (lf 7584194667) (lf 3449251)) (node (lf 129205167022243) (lf 14027432133) (lf 141303419314353) (lf 138550679928886))) (node (node (lf 10403094675) (lf 105015642742935) (lf 1794139) (lf 3326221)) (node (lf 102815008776339) (lf 69823216705591) (lf 15772442819) (lf 3473749)) (node (lf 3020234789) (lf 44535120453701) (lf 139104127639725) (lf 3441023)) (node (lf 15906218155) (lf 16040730831) (lf 25233924152) (lf 138551887888456))) (node (node (lf 30238247673875) (lf 136901614297257) (lf 51133398294605) (lf 3162395)) (node (lf 10805813403) (lf 4228358193) (lf 130857454583974) (lf 3440993)) (node (lf 1384489) (lf 8560226109437932765320) (lf 13503521126143666798638) (lf 139648178307096)) (node (lf 11745452199) (lf 114912791199944) (lf 1711436585126035516) (lf 131956025983066)))) (node (node (node (lf 13020446866) (lf 131953275027628) (lf 120960776315076) (lf 141304359002361)) (node (lf 18143619768341) (lf 855787295844221098) (lf 1135028616360984732) (lf 3391803)) (node (lf 1302683) (lf 1017924579749298371) (lf 131407546245347) (lf 3482023)) (node (lf 58827831861283) (lf 1053955576194228418) (lf 62129856946257) (lf 1966192))) (node (node (lf 1433759) (lf 34638307581975) (lf 136903762043093) (lf 3449251)) (node (lf 7969822190145161576584) (lf 138551150198956) (lf 23623073824) (lf 3342663)) (node (lf 2886000675) (lf 47834058006599) (lf 7315742797) (lf 3187075)) (node (lf 1417261) (lf 15906480325) (lf 9445818464107209818288) (lf 117660227125306))) (node (node (lf 801725406134829203) (lf 855785096552431766) (lf 12765561280206010400794) (lf 3260687)) (node (lf 837756402579759250) (lf 105015911309487) (lf 195720318304292) (lf 3424599)) (node (lf 1368103) (lf 1477224663142137864) (lf 1135039063399415980) (lf 92369177608216)) (node (lf 12684992677) (lf 1695943) (lf 141303956185273) (lf 128657088397396))) (node (node (lf 47832446984211) (lf 136351858475176) (lf 8389369941) (lf 3391773)) (node (lf 10805813397) (lf 3825606689) (lf 16175145129) (lf 3539297)) (node (lf 10920724719606218129416) (lf 1663051) (lf 132507192090831) (lf 109962437656616)) (node (lf 16040452263) (lf 6107603027) (lf 141304224653501) (lf 131957099724906)))) (node (node (node (lf 145140367032329) (lf 3959873587) (lf 120960574849172) (lf 141304291885304)) (node (lf 10330428900450345582600) (lf 855786745484361882) (lf 17114554575) (lf 3375425)) (node (lf 1318945) (lf 5704851525) (lf 130307900137643) (lf 3391859)) (node (lf 102816082665643) (lf 5436448837) (lf 1657386792661942320) (lf 102266795671606))) (node (node (lf 1204243) (lf 11437260579666835849238) (lf 136903762043033) (lf 3383707)) (node (lf 50031738707987) (lf 4228341815) (lf 1859683) (lf 3162443)) (node (lf 11476983971) (lf 13490512067) (lf 7584194605) (lf 3416479)) (node (lf 7315267629) (lf 5436465227) (lf 811059) (lf 138550948364346))) (node (node (lf 1243039678521843730) (lf 3825655833) (lf 121510733373595) (lf 3227925)) (node (lf 2214830107) (lf 140200551866527) (lf 15638225063) (lf 3359067)) (node (lf 100617059377319) (lf 119311039013063) (lf 1957999) (lf 109961363914776)) (node (lf 1433647) (lf 5436465225) (lf 140754200363192) (lf 139652204838996))) (node (node (lf 118207768879251) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 14832345237) (lf 1441185969377509408) (lf 136905372803273) (lf 3457381)) (node (lf 128105521160359) (lf 58829979607107) (lf 16175194287) (lf 128654135607336)) (node (lf 3288719401) (lf 5839151123) (lf 140754468700348) (lf 136355548954736)))) (node (node (node (lf 13423149193) (lf 3959840787) (lf 1540278906820018198) (lf 3162371)) (node (lf 119307280507017) (lf 8389107771) (lf 139652608213198) (lf 3506497)) (node (lf 2214830105) (lf 117111747289283) (lf 1071986469458493610) (lf 3252619)) (node (lf 129205167038635) (lf 7315628109) (lf 141303419363537) (lf 119858981978166))) (node (node (lf 1812127763) (lf 105015777091735) (lf 136903761928345) (lf 3195149)) (node (lf 120407194837147) (lf 4228309023) (lf 7181459523) (lf 3244369)) (node (lf 15235113123) (lf 14430036163) (lf 139104396091627) (lf 3539325)) (node (lf 90673421238059478307651620) (lf 7449731147) (lf 1851570) (lf 119860189937736))) (node (node (lf 85772108734610) (lf 3825541145) (lf 6241869909) (lf 3375385)) (node (lf 6241394717) (lf 1144019321196298414) (lf 15235342503) (lf 3342685)) (node (lf 11745419427) (lf 119311039013061) (lf 69826572574799) (lf 128653061865496)) (node (lf 11879702699) (lf 7583965257) (lf 68726792364093) (lf 136353804124246))) (node (node (lf 118208171532435) (lf 11584834533905444192282) (lf 139103053766861) (lf 3195179)) (node (lf 4228128799) (lf 5033746499) (lf 1925227) (lf 3391851)) (node (lf 8560081976655523119240) (lf 120410282221763) (lf 16040943823) (lf 139649252048936)) (node (lf 62125695672361) (lf 51132995625029) (lf 210015244632126) (lf 139654620758136))))) (node (node (node (node (lf 1335443) (lf 132503030849705) (lf 1531274456545656852) (lf 17249067199)) (node (lf 963870386419859607) (lf 105015911276699) (lf 995415378645057692) (lf 3506487)) (node (lf 1319071) (lf 15235326147) (lf 13355938164705535279146) (lf 3408241)) (node (lf 32438613270563) (lf 129207314800843) (lf 17114718383) (lf 1753174))) (node (node (lf 1679533) (lf 12550824083) (lf 14430036119) (lf 3326211)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 6241787937) (lf 3162439)) (node (lf 1335331) (lf 116561924391109) (lf 68727060930667) (lf 3473785)) (node (lf 837765199746654370) (lf 14832771277) (lf 9445818464107210014928) (lf 139650191573046))) (node (node (lf 12013707411) (lf 855785096552530086) (lf 51133398278219) (lf 3162383)) (node (lf 120407194820755) (lf 69823216705583) (lf 15772442787) (lf 3490133)) (node (lf 1315075283132653602) (lf 44535120437257) (lf 139104396091597) (lf 3473791)) (node (lf 11879686309) (lf 13893198023) (lf 25233924152) (lf 139651399532616))) (node (node (lf 30238650343447) (lf 136901614297241) (lf 68725718605909) (lf 3195163)) (node (lf 10537361557) (lf 4228358177) (lf 130857051930790) (lf 3473761)) (node (lf 26940786663433) (lf 8560262138234951729288) (lf 13503584176538449985582) (lf 1376296)) (node (lf 12819226795) (lf 131955422773452) (lf 1711436585126035516) (lf 136354072559706)))) (node (node (node (lf 40134926082057) (lf 131953275027624) (lf 990910679573102740) (lf 141304359002353)) (node (lf 10330320810210796666888) (lf 855787295844221082) (lf 14698602703) (lf 3522875)) (node (lf 12819095703) (lf 1613893) (lf 131407546245323) (lf 3506545)) (node (lf 10994520702001000833058) (lf 1679437) (lf 62129856946225) (lf 2031736))) (node (node (lf 1695903) (lf 11437260579666835947558) (lf 119311441764505) (lf 3482023)) (node (lf 7969822190145161560200) (lf 138551150198940) (lf 193520221159456) (lf 3424585)) (node (lf 87650737709102135901454371) (lf 1468216364308684866) (lf 7315742765) (lf 3219847)) (node (lf 7315234859) (lf 15906611405) (lf 9445818464106941382832) (lf 128655343566906))) (node (node (lf 1220629) (lf 855784546461073558) (lf 1558295504352788506) (lf 3293455)) (node (lf 981871590655615122) (lf 105015911309471) (lf 195719646969892) (lf 3473751)) (node (lf 30239321546787) (lf 114912455614661) (lf 1080994218401956012) (lf 1245208)) (node (lf 15906218149) (lf 16040714439) (lf 141303956054201) (lf 131955623329876))) (node (node (lf 47832447049751) (lf 136351858475160) (lf 6241820701) (lf 3522847)) (node (lf 12684894365) (lf 1441185969646010416) (lf 16712016073) (lf 3375461)) (node (lf 101716168335525) (lf 58829979623499) (lf 132507192090799) (lf 116559507521576)) (node (lf 16040583343) (lf 5704933395) (lf 141304224522429) (lf 136355146301546)))) (node (node (node (lf 110512261243017) (lf 3691405347) (lf 1761367) (lf 141304291885296)) (node (lf 101715094462613) (lf 1548349) (lf 17114554527) (lf 3408193)) (node (lf 2214846489) (lf 5704884293) (lf 131407411962027) (lf 3424627)) (node (lf 129204361732267) (lf 6241787981) (lf 1657386792527724592) (lf 109963377180726))) (node (node (lf 1543675923) (lf 101717107957927) (lf 136903762026697) (lf 3211529)) (node (lf 10404224882845128286226) (lf 4228341791) (lf 876643) (lf 3244363)) (node (lf 12013854883) (lf 13893181639) (lf 68727060930605) (lf 3441021)) (node (lf 4094009381) (lf 5436465223) (lf 679987) (lf 139650460008506))) (node (node (lf 117108257235091) (lf 8120639543) (lf 14698504347) (lf 3326229)) (node (lf 1946378261) (lf 140200551833775) (lf 16040927431) (lf 3391835)) (node (lf 11745435815) (lf 114912455614601) (lf 69826572574827) (lf 116558433779736)) (node (lf 4228243499) (lf 7583965263) (lf 140754200232120) (lf 119861129461846))) (node (node (lf 100615985504407) (lf 32439015923739) (lf 121510733455565) (lf 3424553)) (node (lf 14832607389) (lf 1441184869865881632) (lf 136905372803241) (lf 3506533)) (node (lf 101716705222821) (lf 12175256455500821782594) (lf 140203907735759) (lf 131952670539816)) (node (lf 62125695688745) (lf 6107586627) (lf 139104060407996) (lf 138554572243056)))) (node (node (node (lf 630829) (lf 12550856883) (lf 188022327492630) (lf 3187075)) (node (lf 119309428007063) (lf 68723570860077) (lf 119861130412190) (lf 3522881)) (node (lf 270365) (lf 117111747322053) (lf 1062978719843958954) (lf 3375481)) (node (lf 102816082649251) (lf 13758980293) (lf 132507191877809) (lf 128655075131446))) (node (node (lf 3422740499) (lf 105015642841255) (lf 1117012018962530504) (lf 3244301)) (node (lf 102814874558611) (lf 8523341879) (lf 1925347) (lf 3375445)) (node (lf 8338730055520019054755) (lf 14430101703) (lf 132507057873101) (lf 3359103)) (node (lf 11879686315) (lf 7449731143) (lf 2039929) (lf 128656283091016))) (node (node (lf 116558702747794) (lf 8120639529) (lf 6241869901) (lf 3424537)) (node (lf 6241361941) (lf 1144019321196298398) (lf 130857454813382) (lf 3318163)) (node (lf 12282290339) (lf 128107132035269) (lf 69826572574767) (lf 131951596797976)) (node (lf 11879702695) (lf 12396716465226540220488) (lf 208915598770268) (lf 138552827412566))) (node (node (lf 118209782145171) (lf 105016045559979) (lf 139103053766813) (lf 3457325)) (node (lf 2080595991) (lf 6644359235) (lf 61030211084363) (lf 3285391)) (node (lf 8560118005452542083208) (lf 129206375243971) (lf 16040943791) (lf 1490998)) (node (lf 7583703085) (lf 51132995510293) (lf 25636626494) (lf 139654889193596))))) (node (node (node (node (lf 1597587) (lf 132503030833321) (lf 121510599237829) (lf 17114718399)) (node (lf 963870386419851410) (lf 105015911211163) (lf 1135028616763703452) (lf 3522871)) (node (lf 10671579287) (lf 13624729795) (lf 13355929156955920744490) (lf 3441009)) (node (lf 58827831877675) (lf 129207314768067) (lf 9372026984762365821102) (lf 1785946))) (node (node (lf 13691617436) (lf 837769598262853778) (lf 118761685827734) (lf 3350935)) (node (lf 7969822190145161576596) (lf 139100906021021) (lf 23623073872) (lf 3211591)) (node (lf 2885984291) (lf 1630279) (lf 62129722712109) (lf 3506553)) (node (lf 1053937981860438178) (lf 15906513101) (lf 9445818464107210014896) (lf 109963645616186))) (node (node (lf 10403111059) (lf 855785096552530070) (lf 1558296054712647754) (lf 3211535)) (node (lf 120409073901723) (lf 69823216705567) (lf 7315431461) (lf 3359063)) (node (lf 11275640994) (lf 1477224663142154308) (lf 139104396091565) (lf 3506559)) (node (lf 12685025453) (lf 1695947) (lf 25233924152) (lf 117661971955796))) (node (node (lf 47830836387863) (lf 136901614182553) (lf 51133398294557) (lf 3244315)) (node (lf 12684861595) (lf 4228259873) (lf 16712081641) (lf 3490145)) (node (lf 10920724719606218145828) (lf 8560262142083443769480) (lf 16175194347) (lf 100066832859176)) (node (lf 16040452267) (lf 131955422773448) (lf 1711436585126035516) (lf 138553095848026)))) (node (node (node (lf 145138219417609) (lf 131953275011240) (lf 120960776315028) (lf 141304358969585)) (node (lf 10330428900450345598996) (lf 855787295844155546) (lf 17114554583) (lf 3277117)) (node (lf 1302679) (lf 5704818755) (lf 131407546245291) (lf 3539313)) (node (lf 10994736874783114616866) (lf 5436448843) (lf 1657386792662171728) (lf 2064508))) (node (node (lf 1695919) (lf 11437260579666835947542) (lf 136903762043081) (lf 3514795)) (node (lf 1269787) (lf 138551150084252) (lf 23622975520) (lf 3457353)) (node (lf 11476967587) (lf 1468220762757849154) (lf 8389533805) (lf 3375485)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 9445818463007429755056) (lf 131953878499386))) (node (node (lf 1243008891927830546) (lf 1515577) (lf 14832853195) (lf 3326223)) (node (lf 981886983818403986) (lf 140200551866551) (lf 16040927459) (lf 3490135)) (node (lf 30239724216359) (lf 119310502125765) (lf 1135037413930401964) (lf 100065759117336)) (node (lf 15906349229) (lf 1958095) (lf 136904835801273) (lf 136353669906516))) (node (node (lf 10256632915856673923090) (lf 136351858360472) (lf 8389369933) (lf 3457315)) (node (lf 14832378013) (lf 1441185969646010400) (lf 16712016041) (lf 3391845)) (node (lf 101716705222823) (lf 58829174300739) (lf 17114734831) (lf 117659019165736)) (node (lf 8781505959783715651750) (lf 6107619411) (lf 140754468831452) (lf 138554169589866)))) (node (node (node (lf 11275534473) (lf 3691405331) (lf 47834326425623) (lf 141304291852528)) (node (lf 119307280507029) (lf 4094124077) (lf 17114521807) (lf 3440961)) (node (lf 270367) (lf 11953868503918762827842) (lf 1071986469458690250) (lf 3473779)) (node (lf 102815948431523) (lf 7315529805) (lf 132507192107185) (lf 116560447045686))) (node (node (lf 1812111379) (lf 101717107957911) (lf 119311307448473) (lf 3227913)) (node (lf 10404368998033204142098) (lf 8523341883) (lf 811075) (lf 3260747)) (node (lf 15235080355) (lf 14430052551) (lf 8389501005) (lf 3473789)) (node (lf 7315234853) (lf 7449747535) (lf 203416228479026) (lf 116561655005256))) (node (node (lf 117108525670547) (lf 31339772715033) (lf 120960977551514) (lf 3227927)) (node (lf 4093878299) (lf 140200551833759) (lf 16040927399) (lf 3490139)) (node (lf 12282306727) (lf 128107668906183) (lf 62129856929871) (lf 117657945423896)) (node (lf 7449468971) (lf 5436448841) (lf 136904768684216) (lf 128657222615126))) (node (node (lf 118208171548823) (lf 11584834534455804051498) (lf 139103053766869) (lf 3457321)) (node (lf 8117414157133615939732) (lf 4765294659) (lf 136904835670185) (lf 3539301)) (node (lf 6789194545579406164104) (lf 12175328513094859710530) (lf 140203907735727) (lf 136350717116456)) (node (lf 7583703087) (lf 6107586579) (lf 2089087) (lf 139654083887216)))) (node (node (node (lf 147339658756124) (lf 12282388643) (lf 188022327394326) (lf 3195139)) (node (lf 101715094446217) (lf 8389107757) (lf 139652608213150) (lf 3547567)) (node (lf 270361) (lf 112163609419970) (lf 1071985919098699946) (lf 3408249)) (node (lf 129204361715875) (lf 14832738507) (lf 141303419347177) (lf 131953610063926))) (node (node (lf 3422773267) (lf 105015642841239) (lf 977398781112287384) (lf 3260685)) (node (lf 120407060603027) (lf 8523341871) (lf 1859779) (lf 3391829)) (node (lf 1351717) (lf 963883583378350274) (lf 132507057873069) (lf 3383707)) (node (lf 11611234469) (lf 14027448519) (lf 3080313) (lf 131954818023496))) (node (node (lf 116558702772373) (lf 8120639513) (lf 8389369947) (lf 3490073)) (node (lf 6241624093) (lf 1144019321196232862) (lf 130857454813350) (lf 3375457)) (node (lf 12282355879) (lf 128107668906181) (lf 69826438324303) (lf 136349643374616)) (node (lf 12819243183) (lf 132505178595529) (lf 208915598770236) (lf 139652339056726))) (node (node (lf 118209782210711) (lf 105016045559963) (lf 139103053717709) (lf 3359031)) (node (lf 4228112411) (lf 6644392003) (lf 61030076801099) (lf 3309935)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 140203773485263) (lf 1523770)) (node (lf 7583703081) (lf 1531274456545771588) (lf 210015244632126) (lf 7583703081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1df23ffc0e5004d 0x136c126480184aa 0x20160ab84e09007 0x145a403c079084d) (w 0x1c72404c3050606 0x16dc2e087110e7e 0x203631587349017 0x191c014480f8bba)) (q (w 0x187c39686469023 0xc2a409c0030052 0xb0c2fd43818702 0x20162dc8804902b) (w 0x15062a18541004d 0x18cc2a1c71d0b7d 0x206639f867e902f 0x7c30d872b0c71))) (q (q (w 0xe1c28e481b8006 0x186c001481d8986 0x7c310863a8c37 0x109a323c6470c77) (w 0xe84013481f8862 0x208628c851f039e 0x9a411c2a70a81 0x12f42dd482588f6)) (q (w 0x20a6034822e904f 0x1322415c62d0de5 0x3d4146482d861e 0x1bbc399871e905f) (w 0x20ce16880309063 0x64c147483585a6 0x20e61d085ee906f 0xc241dc3a108ad)))) (q (q (q (w 0x1cfc37c483d83da 0x12d429485008df3 0x21062b3851e907f 0x210e25a85230a05) (w 0xc2422c1a30a3d 0x20f2423c585079a 0x12dc0014849879a 0x20e2310c6210c3e)) (q (w 0xc4c2664839873e 0xcdc21784269097 0x213e2148426909b 0x1382354c71b0d51) (w 0x1c8c3a14851866e 0x1ac242ac6cb10a7 0xcdc42746b18c5e 0x13a42b784e290af))) (q (q (w 0x1a26319868890b3 0x1c1a42dc45f0bc1 0x1cf242ec7210e46 0x218638e885f8e7e) (w 0x1b0a431c7330d7d 0x1b12361c6f30e16 0x21842e146c58c5e 0x219638f85c28de7)) (q (w 0x219e319873d0bf5 0x1752434c55309bd 0x10ac2eb486b8856 0x18a439885e090db) (w 0x1ccc398486f88be 0x171c2f0871f10e3 0x21d62b7860890e7 0x178233bc62d0ced))))) (q (q (q (q (w 0x87412348778536 0x21ee2ad85f890f3 0x21f620c83bd0bf1 0x170c430c8610bf9) (w 0x22061c3845690ff 0x17ca332c72d0cc9 0xbbc441c459052a 0x18ac39085c0910b)) (q (w 0x1c8c34b48878d2e 0x1cac33148898e42 0x222e31587208cc7 0x223633f873f0d25) (w 0x17ea447c31d0815 0x1ba432f485390a6 0x22462a380268cbf 0x17e2449c7330ddd))) (q (q (w 0xedc2fc48958de6 0x225e27385d0876f 0xc2315c62b0dc5 0x217c36f489983d2) (w 0x205e40b873c9137 0x16b244ec33709b9 0xb3c146489f879a 0x55c26f48a1843a)) (q (w 0x22462a288909147 0x1bb2452c1e905bd 0x1c8c33a48a790be 0x22a606482928ceb) (w 0x16ea455c52f0bb9 0x1ccc37048ad89b6 0x16e428c46bf8d7e 0x22c61ed84ae915f)))) (q (q (q (w 0x189e01486270c9d 0x129a327c29b04f1 0x22ce1ed86c10c56 0x1b2a45ac73f0d8d) (w 0x215420c46cb8e46 0xaf42fe48b78bfa 0x22ee21985d69173 0x177445ec85f0e5d)) (q (w 0x230615e85fa917f 0x17f2461c8630e3d 0x52c11648c58586 0x232619384e4918f) (w 0x1aba465c14b09c9 0x205c2fe46af8e16 0x233e38f85be919b 0x20c42df48d18c52))) (q (q (w 0x235627484de91a7 0x1372425c5b11095 0xf7c2d648d7866a 0x11f441248d98aea) (w 0x236e2b985ac904b 0x58246ec3a90645 0x237e26e84e10ae6 0x137a470c8390711)) (q (w 0x23962b988e382b6 0x2242473c15702fd 0x17cc2f888e98902 0xab401082aa91d7) (w 0xc0c1ce83228557 0x1ace39586b2855b 0x2cc1b9836d1035 0x62c22484470162)))))) (q (q (q (q (q (w 0x1b7437f418b830e 0x158e01485630c9a 0x193626486c307fd 0x1774361c8d10e61) (w 0x203c37846ff8a4a 0x1b1420048d18992 0x14a42ee48ed8e4e 0x186e30e861a91df)) (q (w 0x132230ec2b10515 0x203c39048f18626 0x18e631c801e91e7 0xbca47ac11f095d) (w 0x8c247bc1170576 0x6bc17a48f980d2 0x191c01441af836a 0x187a47dc11d0c8f))) (q (q (w 0x148c264461f8e5a 0x1a0a47fc4b511fb 0x16da429c22d10a6 0x14a42ef49018426) (w 0x19fc39f865a9207 0x14ac18a84c88cb7 0xc34209452b896a 0x11ac2ee467f88b2)) (q (w 0xacc11749058a52 0xc44264490780d2 0x24261ed85948623 0x1bc2485c3db0b1d) (w 0x15542fc480d901a 0x18cc37684ca921b 0xe2c22b490f8e7a 0x18c6318869c9223)))) (q (q (q (w 0x17ba34ec25f0b89 0x47c17749138c1a 0x17c248bc2b7122b 0xadc2fe49198c1a) (w 0x247625a84ca9237 0x1c7c31486ef0995 0x47c45846ef8b86 0x155448785f8923f)) (q (w 0x24860ae84e0921f 0x202a491c15d09c9 0x234c265492587d2 0x24a61f48400924f) (w 0x922495c2950be9 0xac42fe492d84c6 0x12d4291890e925f 0x24c61938362921f))) (q (q (w 0xffa499c3db094d 0xc4c1ff493587d2 0x24e60ff8590926f 0x12aa49dc0690839) (w 0x1b7c255493d823e 0x47c20e86c70c66 0x7fc0b446c780d2 0x18ae3158720927f)) (q (w 0x1c8608f85c30956 0x1ccc389494184be 0x1c442db49438d92 0x27402547118c66) (w 0x1ba4342409d8142 0x18bc38649458d9e 0x1cf445c462f9212 0x12f428b46338c66))))) (q (q (q (q (w 0x23b647685c4928f 0x25263a386c507fd 0x1d0c341c7230d05 0xaf445c822d1297) (w 0x24cc31585be929b 0x16fc319871c929f 0x145628a829292a3 0x129a317c62f0dcd)) (q (w 0x18b6384862d0dca 0x254e14a85210be1 0x1b82422c4c51089 0x23cc2e0495590e2) (w 0x255e45e85f891e7 0x1cfc38149598bba 0x256e2c7873d8e7a 0x18a631487310bb9))) (q (q (w 0x22aa398c8b50dbd 0x14942ee495d88b2 0x1b9e37486e692bf 0x12aa315c62b0b8d) (w 0x47c25849619136 0x18ac499496387b6 0x1926324802892cb 0x17ea4a9c95305d9)) (q (w 0x230c1ff4967856e 0x1c2c38448c38b7e 0x24324b5c59312d3 0x1a624b6c55512b6) (w 0x89c2dd496f92d2 0xf6c189834692e3 0x25ce02480ca868f 0x1ab2343c69f0d0d)))) (q (q (q (w 0x9a42eb46ad8e46 0x1976391865c92eb 0x1b3c37487470bf1 0x1bc639186f092ef) (w 0x1c124bcc21d0b75 0x1b02314c58f0c52 0xc4c407c3ff101e 0x1b0639186c092f7)) (q (w 0x16524bdc52f12f5 0x22c494497d83fe 0x192c37e86588117 0x10624bfc02900de) (w 0x22424c0c5b71286 0x10d43dd498381e2 0xc0c1c549858fca 0x19163958644930f))) (q (q (w 0x240648089431275 0x25c24a1c0e708ad 0x103a4c4c0070012 0x71c154498b8856) (w 0x26362f785af01ea 0x18224c7c3eb126d 0x138a4c8c57705a2 0x182424c84211132)) (q (w 0x183c2b7889709ce 0x12640184993892e 0x129a4cbc497132b 0x1c4c2db43438686) (w 0xc4c1f5864c8e27 0x2666159822c8c9b 0xe9c1f1499b8426 0x267614d87ac874f))))))) (q (q (q (q (q (q (w 0xb7a4cfc60f0ba1 0x41409049a18222 0x8c01282a89347 0x120423f8026934b) (w 0x24862608920934f 0xb6a40ac95b1029 0x153216dc2dd0056 0x93216ec0230042)) (q (w 0xb0c13c495b82ba 0x55c12249a98426 0x1a9639586a49357 0x15262a480250a95) (w 0xa4c14580e71041 0x208643887048a97 0x1f224d6c5910bbe 0xcc421349af87de))) (q (q (w 0x26ce22f85dc9363 0x5224dac4a50b29 0x39402e412f825e 0x148c3e549b78086) (w 0x26ee2da893a9373 0xa2a351c71b0d45 0x187c00148af915e 0x1c2438586e48c3f)) (q (w 0x26f622f87c88e13 0x19024dfc5b10991 0x1392320c01f0dba 0x70c0d346dd897a) (w 0x191632280289383 0x9a4e1c19b0515 0xa324e2c53d0a7e 0x1ccc37d49c78216)))) (q (q (q (w 0x2726112828c8df7 0x145a4e5c30109c1 0xe1425e89cd8af6 0x169c1e185ae939f) (w 0xf3c1e085ac8787 0x274e39e85fa93a3 0xaba4eac7430bf9 0x3d424589d7804a)) (q (w 0x276e10e89aa93b3 0x261a0dec1bd0415 0x6fc0974987873a 0x6fe25e8840825f) (w 0x256a420c4c111c9 0x188c00148e5843e 0xe31280028c47 0x7a312c63f003d))) (q (q (w 0x190c00f463d8c7a 0xa63258028803f 0x402070c66b01c1 0x19bc09641018cda) (w 0x6ee33e81ba825b 0x16da31fc7170b6d 0x1c642db46438e2a 0x4b6385812c8b6f)) (q (w 0x1b3a0ddc70b0375 0x1ba436b464b8dd2 0x198634f86608cd7 0x402336c69f0d19) (w 0x1cfc36941018d3e 0x19f6399868a8cdf 0x382345c7330da9 0x1ccc38940e18e66))))) (q (q (q (q (w 0x190e39186428d1b 0x19ea33cc72b0cf1 0x1c6c31b467b8e5a 0x194e38d86528c6f) (w 0x188a32bc71b0cad 0x1bf435b46238e36 0x189637e86248d3f 0x1952014c6fd0051)) (q (w 0x1a4400146558d22 0x7e348801e8007 0xbd20dec1db0379 0x147a348c11f04b6) (w 0xc2a35bc5170386 0x88400546cf870e 0x94417646d3843e 0x13b42eb46d58566))) (q (q (w 0x9a374c4350daf 0x1bf622784790d6e 0x1d34385c2650ef9 0x145c35b85508e27) (w 0x105e20b82308e2b 0x13e238bc0230195 0x1c6626f84e506ae 0x1c6e181831b0e29)) (q (w 0x91a391c45f0f0d 0x11d437e472b80fa 0x1044079840a8dfb 0x3cc244840a81e7) (w 0x4e41c4851e8e5b 0x9443a747338012 0x94c3a5473f84b6 0x137239fc73f0ece)))) (q (q (q (w 0x43c0434767897e 0x277626185ba92b7 0x16662cc859f0a2d 0x126e24f802d0935) (w 0xd2224fc02b0945 0x1faa4efc3db001a 0x13224f0c52f0a52 0x22e43c949e3896a)) (q (w 0x279e14d890293cb 0x1fc24f4c5290991 0x42c06549eb93c6 0x1e7c486879c93db) (w 0x14a43f849ef918a 0x27924f5c9eb13e3 0xf041f349e59236 0x27ce087808487cf))) (q (q (w 0x6924fac4e909b9 0xf1c4fbc51f0d6e 0x271428b49f9805e 0x68c4e2851893f7) (w 0x27fe0ad84e493fb 0x107a500c5290f39 0xd7c2d4441f80d2 0xf54323435b86b6)) (q (w 0x68c2a54a0387b2 0xf041e583668a97 0x1f9622f87e4940b 0x281e2088301084d) (w 0x8b2504c1950a35 0x9643be4a0b8426 0x283e2e08a0d8eca 0x1072508c25d0ec9)))))) (q (q (q (q (q (w 0x19944084a1387de 0xddc31186b48ccb 0xe00186aa8d6b 0x17ba1dcc3b9065a) (w 0x20e418583ab0752 0x285e3468740942b 0x12e41dc4a19918a 0x287613285d29437)) (q (w 0x2d2296c52d0375 0x3e607c803b01a6 0x19bc37c818b0a05 0x287e21d85d48317) (w 0x13b42e84a2184ca 0x1e92512c4351447 0x9942ea4a278566 0xbc2515c4391453))) (q (q (w 0x14ec3c581ff136a 0x17cc2f782950a42 0x61c29649b588b2 0x14b60a1829703f2) (w 0x91a516c4e70ba5 0x7d42c94a2f8b72 0x28c61e6833e83eb 0x191a519c2c3045d)) (q (w 0x18c43a44a3587a6 0x10643988932946f 0x28ee07a84849473 0x1ef251ec6bf07fd) (w 0x164a51fc7eb07b6 0x7fc3484a4183fe 0x1a8635286a09487 0x129a522c079048d)))) (q (q (q (w 0x292622e8a4787ae 0x1742525c3d10b55 0x15542c74a4d8856 0x25b2527c52307b6) (w 0x2946291896d87b6 0xcba529ca110b81 0x97443f432f85ee 0xfdc311487f856e)) (q (w 0x295643f878c87ef 0x7fc14a88eb0f15 0x175412782f305de 0x14844844a578856) (w 0x7fc36a82950be2 0x288c44b87810f16 0x295c08f871314b3 0x18c452a842b0baa))) (q (q (w 0x17f43a2874912d2 0x1e443b2878f056e 0x24cc3b54a578936 0xfac22d893694b7) (w 0x291e2348a46926f 0x297623684690c75 0x1ad252fc56709b9 0x129c18a80b30766)) (q (w 0x12e425a8449088e 0x1a2c37383ff096e 0x1d043a386c10c86 0x246c22d83eb0e86) (w 0x14cc0fd81ba8167 0x1ae431c83dd0286 0x2c413983b30c36 0xc3c18a831304ea))))) (q (q (q (q (w 0xffc2248447094e 0x1d1c360868b0dce 0xfac3a187410e8a 0x246c10d821908b6) (w 0x1d943c187870166 0x250a058ca570f22 0xeac18f80270606 0x11dc2078413086a)) (q (w 0x10c4f640b3839e 0x3c4013883908ae 0x17cc2f781cf0166 0xf1c4c340b388ee) (w 0x7ee2a085f08377 0x9ce29883d90b1d 0x12aa13ac00d0695 0x107235ac46d023a))) (q (q (w 0x10ec5114a5787d2 0x298e25a87d694c3 0x129a511c42f1445 0x212c1ff4a65876e) (w 0xcf4018484b8626 0x10c419b842694cf 0x29ae246803094d3 0x1f7a514c4331451)) (q (w 0x1d042fe4a6d87d2 0x29c609981a494df 0x188248ec91d0f11 0x13a444e46218972) (w 0x29d608f874c94e7 0x1e2a53bc2b71199 0x17c253cc7890aaa 0x29643be4a7b9122)))) (q (q (q (w 0x263252cca290866 0xf443c085f109e6 0x11f4253884b1122 0x12d43c4484b88b2) (w 0x148429d891c931b 0x24e2425c84b0bde 0x186a48ec1ff12a6 0x190c17c89538436)) (q (w 0x14ac28086390992 0x22443c480d1096a 0x29f637885210a76 0x7cc1da83150c8d) (w 0x129c49a8117023a 0xa5422c82ef05da 0x50c53e85f10bde 0x24743c5884b0282))) (q (q (w 0x106436086f104e2 0x1b7218ac6cb07d2 0x243c0b387890296 0x154c425878b03fe) (w 0x18e418789529097 0x12d429584c90c86 0x14ec448878901a2 0x292a487c6f10a42)) (q (w 0x116441284a7038e 0x243e48785f10bde 0x45c4da8a03094d 0xbb417987890532) (w 0x1e2c0ff855d0aaa 0x212c0a08143121e 0x106419383150aa6 0x1b2c33a86c104e2)))))))) (q (q (q (q (q (q (q (w 0x1d1c37387410df6 0x1d144b487490c62 0xfa42fe87430de2 0x47c44284aa862b) (w 0xc543c28a590e9a 0x1d244b486e70c62 0xc562fe87450e8e 0x26940e784e70a99)) (q (w 0x11644da85f30bde 0x1b044b4863107fe 0x1d0c3a287490626 0x10ec1f485fd0f02) (w 0x287451485d50f0a 0x96c128874d0efa 0x1e3415b8315049e 0x1e3c3b2827114ee))) (q (q (w 0x1e0c0598a54862b 0x1e443b2878f062a 0x1062058c2710162 0x198c31c4315877a) (w 0xfcc01d841c9097 0xede1db84ac910b 0x1072487c5b909bd 0x17521f9c03507e6)) (q (w 0xcac1a4491d8872 0xec05b43d387a6 0x22f42fe403b81fa 0x26d623589bc92a7) (w 0x21da4deca0b0ef9 0xa6c48a4a2988d6 0xadc4a98a28922b 0x292e43888769453)))) (q (q (q (w 0x295615b85fd0e82 0x296614e85390bbd 0x1e4253bc05701ed 0x16fc3c64a7d9236) (w 0x29fe53e87431116 0x28ca540c2b71229 0x93c5404a338426 0xb1c16288109507)) (q (w 0xf6c2ae81f4858b 0x14a0fac4e70f16 0x454080808d110a 0xb140fa881100ce) (w 0x296431d863d0ca6 0x1e143c0800d07a6 0x174c2ea842b086a 0x1e0c515874d1506))) (q (q (w 0xec4d440678c62 0x8bc01d864e811b 0x198c2ea8213049e 0xb0c238846f0c72) (w 0x177c0d682768203 0x10e40804115853a 0x84c16181150e9a 0x157c1b785008203)) (q (w 0x20442ed818f0976 0x53c13c827b0c36 0x194031803b029a 0x40412b822f1416) (w 0x18ec31c86630cf2 0x1df410982c3022a 0x292c237847100ce 0x21c433e86fb12d2))))) (q (q (q (q (w 0x197434186ad0d96 0x1d0c3a087450e92 0x1d942218a7f14fa 0x2c43c88a290f06) (w 0x1e1c22f8a548077 0xee05887910076 0x341a4832f0695 0x2c6072841280cf)) (q (w 0x406072804300b5 0x139208ac1590489 0xe54255418f82be 0x42c22b41ad895e) (w 0x95e080845683eb 0x232214ec10b0095 0x13142dd42c58296 0x12ba1b7c21f065f))) (q (q (w 0x36e1ed893301b6 0x16ea1cac3cb0941 0xcec00543d38442 0xc041a8831e8977) (w 0x194e29985908c9f 0x16ea464c9ed08ad 0x12f42e584df046a 0x28a61df83e49353)) (q (w 0x1b5a17ec2fd0659 0x10cc05546d78876 0xfa420c4a4b80f2 0x106253ec32714b3) (w 0xf6c3b543f187e2 0x2a0e23b840e94ff 0x102a542c42d081d 0xca41f84a878852)))) (q (q (q (w 0x2a2631b863c87e3 0x1d92545c1010825 0x21fe3c6879110fe 0xc0c1cec39d063d) (w 0x96c08f82f2951b 0x18ec2988594951f 0x15742ad88111406 0x53c38986d69523)) (q (w 0x18ec31a801102d2 0x2a442c983d91406 0x25a43a186750f02 0xa64547874d0e8a) (w 0xbcc08b82ed052e 0x1d24318876503fe 0x18ea008c2b70bfa 0x15742ad88110a62))) (q (q (w 0x441ed89090b26 0xbcc14c8297022e 0x25a43b281ff05da 0x17f43a486310e8a) (w 0x1b5c3c04011856e 0x1d243188a8f0e9a 0x93c15b81ff0bfa 0xbc422c892a829f)) (q (w 0x1bc20e42f1895a 0x1e1432b85b50436 0xba4525864904ee 0x60c1788113022e) (w 0x156c3c484bd0a32 0x14842a9855d0aaa 0xf6c00d89090b26 0x9443be814f0682)))))) (q (q (q (q (q (w 0x2a3c3a68011049e 0x19f44b486e70c62 0x1d143a387490d96 0xadc2fe87430e82) (w 0x18443c5876503fe 0x1e4401d878f10fe 0x53e4aa85dc8023 0x1b2c360808b14ad)) (q (w 0xba629a85de8117 0xea08ac21f0229 0xbc600885d90c2a 0x93c4d4814b1379) (w 0x159c37484bd09be 0xadc481878909e6 0x1e0c14d87430d06 0x1d04438887708d6))) (q (q (w 0x18d612d8a808a6b 0x282c25281650695 0x93c38982ef05da 0x129627385d682cb) (w 0x10e4205830d02ca 0x14d43c086350e9a 0x21dc22c846b0f06 0x1a0c35688710c62)) (q (w 0x17f43a187410e92 0xbc415b829b0eca 0xec3c8801110fe 0xee2aa85fa8023) (w 0x18fa0b2c31311fd 0x229c48642f19056 0xcfa31ac8ff0a6b 0xaa231fc307078a)))) (q (q (q (w 0x19b439d4657839e 0x1cbc33784468cdb 0x24ae1f5844890ff 0x2a1a4d4c56709bd) (w 0x16e44fb49bd863a 0x55c131817c93ef 0x2a06260800a9497 0x41c0404a91897e)) (q (w 0x190433981449527 0x19ce25e8a5e8c83 0xc5a178c2f10991 0xb3c1454a5f8722) (w 0xa8408c82f4952b 0x2a5e44987048233 0x12d42aa84c91272 0x2a6e111800a9533))) (q (q (w 0xa4a42ec85d0b81 0x115a54ec28d0382 0xeac0134a9f8182 0x17bc15282a71543) (w 0x2a8e05984770be6 0x9c552c3ab0bdd 0x2a9e15282a7134e 0x153e01180210a9d)) (q (w 0x1cba554c3c708ad 0x13dc2eb4aab8e22 0x53e0a78932955b 0x182211ec23d09c9) (w 0x28a41b44aaf8af2 0x7fc36a4a2986ca 0x2ac62d884028dab 0x1752559c1ff02cd))))) (q (q (q (q (w 0x186a55ac43304ce 0x1a6a55bc4b70972 0x222c34e4ab98d62 0x1a5e08f82ef0d2e) (w 0x1a76088810b051d 0x8b255dc3ef1015 0x68428c4abd857a 0x2b0614d85de957f)) (q (w 0x2b0e17980d905d9 0x1c72163c2c70bf9 0x12cc2dd4ac58e22 0x1b6036841c958f) (w 0x1782405c4b51015 0xbe41ba46c38d86 0x1896312868e9593 0x112415880af0519))) (q (q (w 0x11dc209468f8bfa 0xb24032822e9597 0x8be2af864480cb 0x210a164c16109c9) (w 0x13bc2eb48438aaa 0x170c44482ee959b 0x2b3e0d382909113 0x2b460d082d10525)) (q (w 0x3a569c1ed05c1 0x684149400f9512 0x2b5630582ae9513 0x164a56bc15509c5) (w 0x22e256cc1ff07b6 0x183c44b4adb8e86 0xc4c55888f095bb 0x2b7e22c85dc9563)))) (q (q (q (w 0x177c570c8710d29 0x77c1054ae385da 0x3ee07d85fc95cb 0x145a525c4ef1495) (w 0x24d2573c3850ad6 0x1fc1264ae988d6 0x7e40a1816680ff 0x2bae1f7841883f3)) (q (w 0x177a576c1070105 0x182229cc539053e 0x52c0fc4aef8c1a 0x12f42be8abe95e3) (w 0x2bce034808e957f 0x50e0a181411035 0x206e25e857909c9 0x32a57ac55309c9))) (q (q (w 0x97c34b4af781ce 0x2be621b80a48d2f 0x16a562cac50b7d 0x2bee2058413086e) (w 0x23fa562c4b51589 0xeac18f48d391a6 0x2bfe078805a95fb 0x2c0607a80e9051d)) (q (w 0x129a581c1fd0c8d 0x19a2582c3d908d2 0x23fa1bbc3770d3e 0x1e8a34fc5c11062) (w 0x202583c7b31332 0x2c2e42b8b09821e 0x137a188c5370621 0x2c3e2758b0d82aa))))))) (q (q (q (q (q (q (w 0x17cc2f782a71121 0x2d410c868c9623 0x204433486230c42 0x3540ec80290c92) (w 0x17f41dd80ff006e 0x188634584471256 0x29cc3b380731501 0xfda334c33710ae)) (q (w 0x3d401343f587ea 0x10ac20543f7875a 0x2c56112800a9627 0xef41964b178446) (w 0x1c021dec5f90832 0x68c28e47018c4e 0xe76404839c9633 0x174a20bc5b5082d))) (q (q (w 0x2c7627a8b1b84c6 0x21a58fc3dd095d 0x2c8605680ab0082 0x2bf2591c85f10f5) (w 0xc1418f4b25860a 0x163c54b84c8964f 0x257a594c3db0626 0x32422b4b2b90e2)) (q (w 0x2cbe1828322965b 0x2582598c46b12bd 0x10d402f4b33823e 0x22d45754b358876) (w 0x203e292880e966f 0x1102468c52f11a1 0x14dc2ee4b3980aa 0x2cee29484ca8a6f)))) (q (q (q (w 0x133259ec0c90521 0xbb2266c5bf1062 0x14842c685f5052a 0x2cfe29189268b1b) (w 0x20a2175c2eb1211 0x217c43e4b41857a 0xfa4461487d916a 0x2c0e0fb8b029687)) (q (w 0x16ea5a2c2650bad 0x1b2c56d4b47808a 0x2d2629d85ee95b7 0x274e2aa89d31271) (w 0x17025a5c5330c71 0x117c4774b4d84ba 0x2d4616085fc969f 0x12c25a9c29f0c75))) (q (q (w 0xbd21cbc39b072e 0x24220d9c1b30372 0x25a40b58275098e 0x1b8c37286750d5a) (w 0x47c0ff83db095e 0x91a0b5c00d04b6 0x26fc1ff41b98b9a 0x26fe003805a898f)) (q (w 0x2cfa46ac56f11a9 0x1c042b24b3f896a 0xc4c23588d08acb 0x218c44984c68e03) (w 0x2d560d18518898f 0xa8a5abc437081d 0x2b8436a42a38c4a 0x2b864b4897c8c4b))))) (q (q (q (q (w 0x58220bc4171275 0x6c40b34b59826a 0xa6c36a4167836a 0x2d6e002805a8363) (w 0x2d7610e82cf0489 0x129a5afc8631269 0x45c47d489b9136 0x2bb60238aec91f7)) (q (w 0x1e5246bc8d70061 0xefc1b44b6192f6 0x11c5494b6386ca 0x29c60f18a709527) (w 0x297a54ac21d1529 0x131458c4a5f85f2 0x27fe26089fe9633 0x27e2587c573161d))) (q (q (w 0xbfc50d49f9879e 0xee617d83b885ff 0x1c6a399c5b90e65 0x8c243471b860a) (w 0x88439544838906 0x1cae1298b40890f 0x2a62390c25d0e41 0x26d42ee4a1b8a46)) (q (w 0x2d060f580309533 0x2782086c10d1091 0xc8a5b2c5210a2e 0x2d9e1b283670746) (w 0x2da616a85810c11 0x9125b5c0f1055d 0x14bc3c54b6d82a6 0x94c159891496df)))) (q (q (q (w 0x1df43a6877f16e3 0x2dd602380ca96e7 0x2dca5bbc52f0f5d 0x122a5bcc73b0c62) (w 0x2aac2ee448b8042 0x1dfc109877c9557 0x2df61c3833e96f7 0x1dfa4f4c4b513d1)) (q (w 0xeec2b14b7f9236 0x17f42fc844703b2 0x20425c0c85f0cde 0x255c4774b5396a6) (w 0x2e1645e8ac09707 0x280a5c3c77f12ce 0x131c3704b89822e 0x2e2e1898933098f))) (q (q (w 0xfac3c2848f0f0d 0x18cc3974b8d87d2 0x443bf46338bba 0x23442d8897a971f) (w 0x1ec00545b18626 0xb5c16a80309723 0x2e5643889029727 0x2dd25cbc29b0efd)) (q (w 0x1f41264b75820e 0x214627888509733 0x69a5cdc4ef09bd 0xe225cec0090706) (w 0xa725cfc3c5060e 0x69214ec5b9021e 0x145c28d84c503ca 0x194e0fe86529743)))))) (q (q (q (q (q (w 0x147428b81e70349 0x2e9623a84569747 0x271a5d3c1eb02c1 0x10404049c78222) (w 0x138408684de9753 0x150428c410d8492 0x2eb624b8b929757 0x10ec00b4baf8c12)) (q (w 0x2ec6276836306c2 0x104a5d9c2bd0fed 0xc25dac3ab075a 0x2ee62498bb7892a) (w 0x5225ddc2611489 0x12d459d4bbd8396 0x11e423a80269677 0x2f0629d851a977f))) (q (q (w 0x2d5a5e1c33509c5 0x15b40184bc580aa 0xf3c018456b8ad6 0x2f2630481e7178f) (w 0x42415281970515 0x2af25e5c0cd004e 0x2af61288215029a 0x26ca5e6c60d1621)) (q (w 0xa944d34bcf8a5e 0x2f4e5e688eb17a3 0xdb43234bd58c1a 0x2f5e15280268c8f) (w 0x16143044bd9854e 0x67e0cf803097b7 0x28c626f8a3109c1 0x2f7648b8a371171)))) (q (q (q (w 0x129a5efc1ff151d 0x28f622d8313147a 0x2f8621a84f3133d 0x2f8e12f82550e9d) (w 0x13dc21a82630bad 0x270e15289c297cb 0x2f9e1328263002d 0x262c58980f11541)) (q (w 0xfac22d88ec9543 0x2fa60ab824891db 0x2602117c561045d 0x10f4054456187d2) (w 0x16140184beb8036 0x9125f7c58317db 0xcfa5f8c15f05aa 0x13c427143bf877e))) (q (q (w 0x2fd643889b297e7 0x82a5fbc4bf0015 0x2fe60bf817d038a 0xa6c48a886f0d29) (w 0x21be4438bde8d2b 0x822443c1ff1359 0x26b62d685a50392 0x2fee2b885730061)) (q (w 0x15ee2be857b0061 0x20f61e781111079 0x13925fec1df0b55 0xb340184bff8676) (w 0xb5c03f4c018596 0x300e5ff800a80ff 0x1fc5cc8bef1522 0x30161c3851680ff))))) (q (q (q (q (w 0x301e16b80750495 0x13c45e1c5831785 0x13c419988049813 0x104c04b840a9817) (w 0x1044079805a812f 0x303e0a9824c981b 0x9e2577c57715dd 0x12645f6466d8cda)) (q (w 0x2ebe5d78bed892e 0x884018815f1731 0x1fc21289fe9823 0x300a03fc15f049a) (w 0x57c03f85b9043e 0x265424c84971822 0x125c5d786050c06 0x1d844ef87f480ff))) (q (q (w 0x271c0e081a693bf 0x2ebe085821d0526 0x19a2601c07104dd 0x7a40b0466989d2) (w 0x2fce19b8bf29827 0x242260ac4f909c5 0x2e24179485d90ba 0x47408f800e9713)) (q (w 0x12f42bc889c801f 0xffc1f587d4982f 0x261c22b4c19926a 0x1a0420b4c1b9552) (w 0x89414944178d92 0x148c25a82f0983b 0x41c0238086983f 0x9c1bf89fa9843)))) (q (q (q (w 0x1e2412a869e93f7 0x9563c6877d0f16 0x1e243c1846b0dfd 0x1bfe3c7878d0f16) (w 0x1f5a611cbd90be9 0x1fba612c7d911fe 0x309e3fa87fd0c6a 0x17ba614c4b50999)) (q (w 0x229c2644c2b8c2e 0x13042dd4c2d8bfa 0x230a618c223185f 0x2ba43e94c3388d6) (w 0x28dc5ef4c358fbe 0x1ff461987d2946f 0x20c44f54c338ff6 0x30de3fd87fd0b7e))) (q (q (w 0x30e63f689e90ff1 0x124c16f4c3b8b7e 0x30f6618802f005a 0x30fe3d583e90f51) (w 0x31063e683e90fb1 0x2a405580eb00b9 0x139409a85ba80bb 0x2ae1af840e8153)) (q (w 0x1ec2621c13f0999 0x443d94c458022 0x312607280ca988f 0xb4625c02f05bd) (w 0x140658456989b 0x17043fd4c4f8222 0x20ac42f87250bfa 0x8c62746ed8dda))))))))) (q (q (q (q (q (q (q (q (w 0x313e0048323055a 0x31460f681e50a31 0x30a63f88c290ff5 0x1fcc3bb8a1b0fd9) (w 0x17f43a1888b0b7e 0x13c409e813f1852 0x88c27484ed0982 0x222c5074a1b833a)) (q (w 0x1702614c5fd0e86 0x148c3fa4c5397c6 0x286a62ac9e10fde 0x444018889905a2) (w 0xc3415683211632 0x313c61e80090562 0x4f60ce813c9437 0x312401180ab063d))) (q (q (w 0x240028c1b0196 0x3142055c02b1436 0x1752055c0ab098a 0x2c6611d8a1b8c2a) (w 0xc2627c421067d 0x2ae61e81110156 0x30b64f08c2d0f21 0xc82055cc310155)) (q (w 0xc9261ec3510602 0x1c5a62bc35d0746 0x1c5e1908325000e 0x128a4f5c9eb0ff9) (w 0xac0178b190846 0x1fbc47e87f48847 0x13cc302861291fb 0x77c0f68c570b56)))) (q (q (q (w 0x95258cc02b0e2e 0xb542768c57861a 0x16ea62cc02b0e2e 0x8fc62dc00b060a) (w 0x115c61e8427008e 0x30b262ec35f055a 0x31742514c2d8966 0xb6c15684570e2e)) (q (w 0x115c62c802b005e 0x10c6244c59855a 0x115c58c8c589893 0x17ba58cc2ad0156) (w 0x39c2fa4c598c0a 0x3176251842716ea 0x317e3f888ff0fed 0xd7c0178c3d18b9))) (q (q (w 0x115c58c8c590e2e 0x17d238bc02b055a 0x24143fc4b1995ee 0x21c42df87cf0fda) (w 0x17f43a187411116 0x12d43804c59986e 0x1fc43e287fd0fee 0x124c01847018fa6)) (q (w 0x318608882df18bb 0x170461c47178e2e 0x27ac2fe87431116 0xa1462d46ed8dda) (w 0x2ac22b8c398192 0x1c5e38b8c5b855a 0x2a164c4ef0591 0x319622b8c638192))))) (q (q (q (q (w 0xd761ae83a307c5 0x1eb43d8869f0f5d 0x1d940b5874c98cf 0x13bc634c78b0f02) (w 0x315c207835f0872 0x31ae182897098af 0x77c16a85ab18ad 0xd7401881091892)) (q (w 0x42424986070c0a 0x20a62bc7171836 0xc0419f4c6d808e 0x262c6248c1a98df) (w 0xd7425185ab0c26 0xb7c0ef81ed005e 0x184e38b811118ae 0x31c660d8c49081d))) (q (q (w 0x31c42108c2d09c9 0x2a616c30d184e 0x30b4251407d80fa 0xd446374c2d805e) (w 0x7a43098c2c98e3 0x44415882df03da 0x30ea309cc570e2e 0x17f43a186f11116)) (q (w 0x269418f4c2d986e 0x32c1af80071877 0x306c62480e71506 0x1c5c08886130bea) (w 0x1c5e1868c2c8c27 0x30e460d4c2d8562 0xb62309c6130156 0x14943fb4c39805e)))) (q (q (q (w 0x7440134c578fe2 0x1e42639c0570556 0x17f43c84c7594f2 0x2cb263bc71d10be) (w 0x2e8263cc031078e 0x2e8263dc1ed1412 0x27e41e78b2f004a 0xab40888c7b0062)) (q (w 0x13dc266878c9743 0x17bc639813f028e 0x128c0ef81e50c0a 0xd442078041109e) (w 0x12cc1bf800b06be 0x314463d8809073a 0x444186802f03da 0xe7605586131742))) (q (q (w 0x44416f811118ba 0x2024005439d873a 0xa1c22b44cd83da 0x316c1ce42878a36) (w 0x2ea442784a29743 0xd7c1a88bc5081e 0xb2c2668287151a 0x2ac01781ed05a2)) (q (w 0x2e84088839d0c26 0x2a3441e8286899b 0xa1c18c800a850f 0x133463c86130156) (w 0x2ae5d08111073a 0x224c43885dd11f9 0x1f3c49a87da850f 0x1b14392839d8b7e)))))) (q (q (q (q (q (w 0x25c2266c6f51056 0x2400384931726 0x109c11f85ba8c27 0xb6c088802f0946) (w 0xb7e309811105be 0x128a11fc23f05b5 0xd7c16f46139896 0x30f446e8b2f064a)) (q (w 0x1fca16fc0ab0752 0x16ea362c7f911a2 0x3154143483d8da6 0x1392143c6c5119e) (w 0x16ac14346c58966 0x1814088803103be 0xc7a143c4930c0e 0x24635484f89da))) (q (q (w 0xc416a884f000e 0x22641ae86c5050e 0x181c247849318e2 0xea422c830d0222) (w 0xa1e05582df08ee 0x27aa1aec1ed17f9 0x1cbc378885f0bfa 0x315461385dd0e6a)) (q (w 0xb7c23b8c2c8d8b 0x16ea427c2870156 0xa1c2798b27047e 0xb7c203884f084e) (w 0x8fe05583a90c9e 0xc411f842305b5 0xea4327848d084e 0xa1c16f8477080e)))) (q (q (q (w 0x184c42781110156 0x2a11fc2870222 0x31ec63042878096 0x8fe11f80ab089e) (w 0x230a16dc25f10dd 0x311400887a9187e 0x1eac034875085bf 0x1e2c4af87888847)) (q (w 0xc40f684e48c27 0x213e088848d1132 0xc2437c0110f69 0x237405548c38222) (w 0x23f61688bb8919f 0x13a418f4b2f847e 0x16ea5d0c0ab0752 0x30b625e8bfd962e))) (q (q (w 0x2e84158830d0d8a 0x233c597845908ee 0x2822467c0ab047e 0x13c418f4b2f889e) (w 0x30f61588c589743 0x31161d484e90649 0x66c28e4c4b8156 0x316e1e0803098b3)) (q (w 0x8fc15888fd0e2d 0x316462580ab08ee 0x8fc0558c4b177e 0x1c5e46783050606) (w 0x30f4625c2d118b9 0x30f611f8111061a 0x2d0c3f688ff0fe5 0x1f2a5a1c4cd184a))))) (q (q (q (q (w 0x13345a187cd11fe 0x17c247fc48f099b 0x23fc41282a50c2e 0x8fc22c830d187a) (w 0x2f1a47fc0ab0e2e 0xc1462888090222 0x11dc62586c49687 0xac4186871711fe)) (q (w 0x2d0c08880ab08b2 0x2b3a055c23f119e 0xc92362c2cb043a 0x7a4272471789da) (w 0xb22567c1ed11ff 0x2b3c0188979079e 0xc1418080090156 0x2ae11f88cf0222))) (q (q (w 0x8fe2f088ef1339 0x6a40f784d30b75 0x25cc0028031119f 0x168c24a84930196) (w 0x18240118025174a 0x15bc546831f0642 0x23724cec0ab09d2 0xadc3d64acf88ee)) (q (w 0x1e7450089e29687 0x27a64f487ac9403 0x1ff44f5880d11dd 0xb0c4f4480d8fe2) (w 0xb0c3d149e99402 0x13ac5c742c38f66 0x57c126499d933a 0x27a644989e893d7)))) (q (q (q (w 0x1bb42e082c30e3e 0x231445389e28587 0x1fb43fc87a10a52 0x134c12646ed8f62) (w 0x26942fa48a78b76 0x30f60858c48978f 0x17f2625cc1b1506 0x15c0054c5d9686)) (q (w 0x31ae022800a98c3 0x31ce5468567128d 0x2a63dcc3d08ad 0x300e12682451806) (w 0x31f6262819f0a31 0x109c63fc0410015 0x320e15e87929903 0x26764ce84e918e5))) (q (q (w 0x1614639c6190c11 0x12546244c859772 0x3212643cc1b081e 0xb0a644c99d0156) (w 0x229c61b86ed141a 0x115c0fa8b7512e6 0x237419182ad0046 0x30f420742c3861a)) (q (w 0x12d44684c3d9836 0x4462387ad0f5e 0x32241618c3d08b2 0x2ac18684f906be) (w 0x13c419042c3933a 0x2e861d48ba091a3 0x16fc38f89e918ed 0x229c61b8c270dda))))))) (q (q (q (q (q (q (w 0xc7c0118b7512e6 0x306c61e810b06be 0x2e84642830d11a2 0xb0e4ce80ab0586) (w 0x1bb62c2815509c9 0x914126826118d9 0x67c5d148a782a6 0xab4012851d03ea)) (q (w 0x12f44e788dd0646 0x13940ca8a70833f 0x1244018857b0a32 0xc2156c4bd139e) (w 0x180c40d851903c6 0x12f44e78aaf092a 0x13e41a88b8f11a3 0x27a6161899d0156))) (q (q (w 0x2e942be810b0061 0x67c546831f0a2e 0x67e27889cf097a 0x2dd62c081950a31) (w 0x28225d0cc7d0015 0x67c4f44ba38b02 0x79c28e42c38586 0x27fc46749e98a2e)) (q (w 0x13c42c28973041e 0xc840188023004a 0x30ea107cc710646 0x83c2fa8a8306be) (w 0x123c4c3845718f6 0x2b3c4ce80ab0926 0x2674615420f8586 0x83e10782c3159e)))) (q (q (q (w 0xd4415688d10945 0x2ac4e7819f09f2 0x185c24a820f133a 0xb0c567899d0bde) (w 0xc44ff800a833f 0xab61598796841f 0x1f1a161c2b30f3d 0x9ac05148cf88d6)) (q (w 0x1d54521876c933b 0x641368176959f 0x115c249898682ef 0x27361c289cc984f) (w 0x1eba615c059081d 0x29b43e94c37921a 0x1ea2619cc3314db 0x1ed261dc7b308d6))) (q (q (w 0x11c0054a27944e 0x27bc61b87ac988f 0x91404a824c93df 0x1d603a803098db) (w 0x25ca642cb970bc1 0x1fd24b9c45703ea 0x233c3ee4c8988d6 0x322e2c08030919f)) (q (w 0x103c26785c90c11 0xea44b98c7b0b76 0x2a3418f83210046 0xc860cf80ab09da) (w 0x306c4c3802d1891 0x57c12244cf98f6 0x323663d840e9893 0x2e3a24fc02f093d))))) (q (q (q (q (w 0x67e190819f09de 0xa4a09ec13d0061 0x2ecc3cf43218346 0x4f40ad80309767) (w 0x139209ec2230982 0x2a647c3cb079e 0x67c60d80c91862 0x278c294878e9923)) (q (w 0x1e342df871f1126 0x325611285ba9927 0x32440cf84bd0016 0xc40638292992f) (w 0x325c11181a31933 0x2ac64889cf157e 0xaf43ce49cf833e 0x325e0dd8c649923))) (q (q (w 0x8940648ad118f1 0x88c1904c9b892a 0x3276144851c8643 0x264264fc13b0b75) (w 0x27a40184ca18c1e 0x1e72651c1f5139a 0xf3c2d54ca59172 0x58464745ab8782)) (q (w 0x324c3c44ca78062 0xc146518c93861a 0x7ba654c9cf0606 0x24345d94cab82a6) (w 0x278a5d9c5fd194a 0x14d63f687f30a6a 0x2f5a656c6ed09f1 0x14d25ebc5f50636)))) (q (q (q (w 0x14d63f687f30a46 0x16fc43082bd0ef9 0xc143c889790f1a 0x79c2724861939e) (w 0x15545944caf83c6 0x32ce2918cb1896a 0x1614272815f04a9 0x2184249803115de)) (q (w 0x7d418080ab061a 0xc0c65483051946 0x23e43aa4861939e 0x7d458c48f98f2e) (w 0x1c4308ca908ae 0x91a430c9cf0606 0x32840184b1984de 0x218265ac4931953))) (q (q (w 0x8c4644cb789ce 0x32e64f187889193 0x31543a18cbb8de2 0x32f45d98790997b) (w 0x32ec39a4cbf92f2 0x1f0c65887d09977 0x25e41644cb18fde 0x330618283010012)) (q (w 0x32fe182830d197d 0x32fa65eccbd1765 0xc0c65b83051946 0x2c846344cbf939e) (w 0x13942e485cb02be 0x13b400d858517b6 0xc427783050602 0x268c65f8493091e)))))) (q (q (q (q (q (w 0x7d465b88610156 0x273c18184570182 0x330e1e78586997f 0x1e9a662c49114d5) (w 0x443c4878b12da 0x13b4437cc5510de 0x32c43fa496d89de 0x25b44304cb198aa)) (q (w 0x273c18183051946 0x2f6a4b6ccbf196e 0x8c1928c870b92 0xc42768c2713da) (w 0x32fc4b68493092a 0x328c43080070156 0x21864e78303060a 0x7d42dd828115ed))) (q (q (w 0x21844b6c5f508ae 0x273c0038303060a 0x88c0cb829290c3 0x273c58a8a9c939f) (w 0xc8c2288bbf13db 0x2184055819f0752 0x16fc2fc87fa990f 0x1cd4397888b10be)) (q (w 0x154c22c878f190a 0x20745df819b1012 0x2734018849508ee 0x2184227830513d2) (w 0x222c1ce4cb7990e 0x30cc2fc87430d82 0x125422c819b104a 0x116418682de873b)))) (q (q (q (w 0x32dc1ce832509e2 0x154c6628031092a 0x202440e89cd13d2 0x218422783a9061a) (w 0x324c16fcc87060a 0x30ce4308477073b 0x3112649c6ed1771 0x20da622c8611866)) (q (w 0xc342664837854a 0x30cc62282df08b2 0x2f6c0184c3390c2 0x1fea65bc493092a) (w 0x154c0c745358a6a 0x217c62f89ef0bf2 0x16fc38f871d1126 0xc14180830d0a6a))) (q (q (w 0x321c6628837188a 0x2184228839d104a 0xb7c619848f0156 0x7ba1cec4e705bf) (w 0x27b40cf45358382 0x218422880ab033f 0x177452a8b768ff7 0x1f0c49987f493db)) (q (w 0x21c437389ed13df 0x27b62fc87410e8e 0x1f143bd816b0ec5 0x41405289ed0fee) (w 0x154c0cd84a3021e 0x1164404881d139a 0xc142048407073a 0xc6416f84ef0036))))) (q (q (q (q (w 0x4164308bbf0ff6 0x4146618cc110dd 0x2efc3fd831909de 0x127c430839d05be) (w 0xb7c43083a90e2e 0x41423b8716820b 0x41616f88610752 0x1b9c39b85e713dd)) (q (w 0xa5465c86f51056 0x27ba3bdcc55051e 0x20ac37387370bba 0x5ac3b047fb8dea) (w 0x1f0c3bc87f510df 0x1eb431881b0939b 0x280439d87730fd6 0x27343fd861313c6))) (q (q (w 0x78c4ad80a50ef6 0x1614272818f1346 0x6c62a80070062 0x13bc468831f164e) (w 0x101c23c840909da 0x11441d48459061a 0x2ac16f839d10c2 0x4142498c71092a)) (q (w 0xb7c43083a90e2e 0x7fc4b586e48ef7 0x1dbc3fdc93307b6 0x32da468c7d90f72) (w 0x2ac082877b0c16 0x32f4406410585be 0x27a430a85d5046e 0x2c9c66284270b76)))) (q (q (q (w 0xea422c830d0c9e 0x414247839d089e 0x218423b840705be 0x41418c819e820b) (w 0x218422880ab177e 0x21841d483248157 0x2ae16f84ed0156 0x2672082c3db0f6d)) (q (w 0xadc513419f8036 0xb7e37886e2846f 0x122a0e5c1cb055d 0x2a745df439d804a) (w 0x193e5df8afa8917 0x2cf23bdc8bf0bf5 0xe2c596480d844a 0x22fe038800a90c3))) (q (q (w 0x402443c29b110d 0x25ae2058413086e 0x26763a1888b1699 0x1322237c46f0a6d) (w 0x130c367439b8736 0xc7423a83ae8a6f 0x14f629e837f07c2 0x152a367c3dd094d)) (q (w 0xc22a5c4c50446 0x123414984910342 0x30124e6c0c9044a 0x27b62a5800b0986) (w 0x1e9a4f7c80d1535 0xe1c35b4a0190ee 0x15b463e4a9b8986 0x2b9e2628ae70062)))))))) (q (q (q (q (q (q (q (w 0x27141c38bbf153d 0x152c4f6800b0a7e 0x2a7e2a5800a93db 0x15b64e2856d1411) (w 0x39c504cc1b0825 0x2d242f788911306 0xa2a59ec47711d6 0x7941464b4d8326)) (q (w 0x30ce1118290980b 0x1e4a622c9c515cd 0x2a460c9671182 0x16d42004967870e) (w 0x31f621b840a98bf 0x17ca643c85f1219 0x31ec2094cbd9046 0x2d5e02c8b56997f))) (q (q (w 0x1f0a660c0730015 0x21dc3d54a019402 0x328a467c7dd119e 0x104a651c4c3070e) (w 0x2b043bf4cc780ae 0x332e38f88711993 0xb4454f4ccd8f1e 0x20ce4198608953f)) (q (w 0x1e22667c23f0f1d 0x334e5608cd18a52 0x1e3c66ac23f1876 0x336608f8af299af) (w 0x1dfa66dc75b0f3a 0x14b431e4cd399a6 0x18f616a86088a5b 0x23bc3c74cdd8aee)))) (q (q (q (w 0x336c3eb4cdf8f12 0x1f7466c876099b7 0x1c1c54ce18f46 0x122e228848a99c7) (w 0x122a672c5770c11 0x27b464d8ce7844a 0x27b65dc857705a2 0xe6a64dc8ab0f15)) (q (w 0x97c3a6439b8732 0x30e60168c3899d3 0x1d42675c2dd0be9 0x1e4e3c987ab19b2) (w 0xe2a676c11f0eb5 0xf241c54cef8046 0x2b04159866c99e3 0x1c0a336c2130536))) (q (q (w 0x1c04046f98df2 0x33d618987c499e7 0xeb42a84cf78fa6 0xbc618982f099f3) (w 0x1d844ef8ab90d21 0x274a4efc7f503fe 0x148c49c49d38a46 0x33ee49c87649573)) (q (w 0x321267ec5230f11 0x99c2eb4cff96f2 0x1f2a681c4331a03 0xfa43c2483f907e) (w 0xc9c1e883609a0b 0x84c12989069a0f 0x174a684c88d120f 0x7f40074d0b84ce))))) (q (q (q (q (w 0x94c3a64d0d92fa 0x344633180b69a1f 0xf0e2d783c307c5 0x1532594c5231651) (w 0x45c255454d8742 0x34561ea84a69a27 0xad615a81171111 0x2b221fbc1cf07ed)) (q (w 0xbc5ce48898722 0x2e761e58c4e9593 0x8da627c4770815 0x13144fe423784e2) (w 0x299e0af8a6693fb 0x2a82491c4c11245 0x160454f4aa1839e 0x15b6010856c953f))) (q (q (w 0x29aa5abc47916ad 0x116c2534a6b82be 0x213e25f884e9a2f 0x2eba267c409099d) (w 0x13040544baf8056 0x312e6258c4e8153 0x25aa453c02b114d 0x2f2c067496b88ee)) (q (w 0x28f61f48a3c819f 0x102a5d9c5f71765 0xe845cf4bcb987a 0xc40f2851f18a2) (w 0x125c24c889909ca 0x15e424784bd155e 0x2e661108b98987b 0x213a550c3f71541)))) (q (q (q (w 0x4445d7484f8676 0x312e23b8c4a975f 0x1882067c005019d 0x24113462187d6) (w 0x13d46854d19800e 0x13dc58d4d0b8c22 0x33963078ce49637 0xe9e2d683a70b4d)) (q (w 0x1d5a68dc2d519c9 0x20a68ec63116e2 0x54c12582450442 0x175c30280310876) (w 0x20e27b8b1b04c6 0x347e49d8945120d 0x18e433382970119 0x23625c8ab70c46))) (q (q (w 0x94c483865b15e5 0x84c50c465b823e 0x2a745b5804a9433 0x29ea579c225138e) (w 0x2c4423d847d17b2 0xe7467c4a7b8c22 0x191432986389a43 0x348e1c3851e8ca7)) (q (w 0x16040d08a9f0986 0x10ec27b8d00953f 0x8940648ad09a03 0x2b465dc8a9f953e) (w 0x164a692c1f70b21 0x12ba173c5ff05ce 0xb9c2574d27822e 0xb9e3a187070dc6)))))) (q (q (q (q (q (w 0x164a08dc11b0955 0xbca2c9c3db1606 0x69a179c2b903ee 0x114c1474d29953a) (w 0xfa423586c688a7 0x154467c883a9a57 0x1f2c4e9876c9077 0x3162696c7cd0fa6)) (q (w 0x2264124445388a6 0x34c627b85d09a5f 0x73c41d4d33885e 0x34d60e782ae9077) (w 0x25b42fa837b17b1 0x34de67e878a92db 0x34e62fa83af17b1 0x11442f681930521))) (q (q (w 0x9443b24d3b904a 0x8741658b6c9a7b 0x1d6c0b5877296db 0x2d9a69fc7eb0f7a) (w 0x12ba5b3c365060a 0x1d42676cced147e 0x1d463d3876902d6 0x35063aa82530f2d)) (q (w 0x1d326a1c4f71a05 0xe8c1f24d45922e 0x12aa1b2c36706ca 0x184458e4d4794ea) (w 0x352e66885dc9a93 0x22e43be4d4d88d6 0xcbe111832e9a9f 0x1d1c6a8c6e71a8d)))) (q (q (q (w 0x11ac6aacd4f1aa7 0x2c04089b09aaf 0x356603984269363 0x16bc2d281e10411) (w 0x301660282909ab7 0x29126aec4f51a05 0x34be03c82651a5e 0x522556c42f1559)) (q (w 0x8944544d5f839a 0x358667d878a9153 0xeba4f7c9ef1809 0xf342704d6386f6) (w 0xf1426e43cd89be 0x2d0426e4d658792 0xd1c3de4d6789c2 0x35a613189da868f))) (q (q (w 0x11f42a0819b08a5 0x114e23d8bd9104a 0x137c0ad81331931 0x35ae2aa87ca9933) (w 0x138426e81eb0b0d 0x1e0463a8b289adb 0xe026b7c78b0f06 0xd1c3f543818672)) (q (w 0x35c64ec828e868f 0x15cc5a081a7018e 0xe7427384e109ba 0x22e43cb4b4194f6) (w 0x7b60f685869ae7 0x359c44c884909bd 0xd661ac817a9aeb 0x1af20cbc1970521))))) (q (q (q (q (w 0x34b42008c7510ce 0x1343c88d2d1a0a 0x138c12181570096 0x8c4eb42438562) (w 0x2c1c387148d7b 0x275e0b2878090cf 0x14fe0cd853f0a31 0x1f3247cc8f90f8d)) (q (w 0x25e45ac4d059ad6 0xf3c26e84ef0b76 0x323e0178c8f0796 0x34b60f181e709bd) (w 0x1fdc3f881650f89 0x1bc442f8bb30fa6 0x137a6b5c7350e5e 0x259a6bbc1e103ba))) (q (q (w 0x15f40d0851f1152 0x32c456f81f49af3 0x2b7e62a8333060e 0x2c5c694cd290525) (w 0x1d044388adf1af7 0x2ebc08887911766 0x2b7e6478031018e 0x34b46ba88a90975)) (q (w 0x35b456f802b093e 0x17e461a4adf991e 0x1cd439786c110be 0x11643c5878f1156) (w 0xe1c29b81f5061a 0x4445794c358922 0x17e467a4af3821e 0x1b2c431874307fe)))) (q (q (q (w 0x23441f484190d92 0xc9c199843f04ce 0x11642488783186a 0x17442e9838703ea) (w 0x348428b85530c2a 0x2bcc005838703ea 0x12ea468cadf018e 0x128c6b38d75139a)) (q (w 0x23466478adf11a2 0x273625184bb1acd 0x23fa56fcd6b0bbd 0xaf44e948ff83da) (w 0x1e443c4877d0eca 0x20ec4f74c358f16 0x68428f8455070e 0x2b7a41dcabf0afa))) (q (q (w 0xa3c1498295043a 0x22a4005830b08aa 0x23fe6478caf11fe 0xc447f833b17f9) (w 0x23fe2768c8f0946 0x32c447f8baf1869 0x31542a487010156 0x1c0646884ed09de)) (q (w 0x145c05584d50a6d 0x2c1c381f51a42 0x20ec01880c715e6 0x30c464788d10e02) (w 0x1c061bd845689ab 0xc2c38bc3ab0e2d 0x3254228845512da 0x20943808bd89077))))))) (q (q (q (q (q (q (w 0x32bc41d8837051e 0xc425184bb109e 0x1c0664a89cd0016 0x20ee3ec8c410831) (w 0x210c1a3c3470f95 0x1ab436586fb1076 0x210e5d987430e82 0x29b43fb8a390f89)) (q (w 0x1a740c188430fbe 0x7d422c847b17b2 0xc9c1998843860e 0x124464a800b1ada) (w 0x13544bc8c8f0e02 0x114e2298880909f 0xb2427683271085 0x2c2298587109e))) (q (q (w 0xac24880c70222 0x325464789790e02 0x1372229cc3109aa 0x273226ac3cb079e) (w 0x1c0627384d5000e 0x2c0188d2d1151 0x139c26a8d750e02 0x1e3c6a6883e8e03)) (q (w 0x17e43a088710df6 0x154c22b836b0f22 0x139c26a84dd1682 0x1c04063811114f6) (w 0x69c34e483f88a6 0xc1c0fa839d13b2 0x31c579800b107e 0x114c53d87010056)))) (q (q (q (w 0x35d46bc80308e03 0x210e2ee878e907f 0x353c3a0884f90e2 0x14844e3821d0f22) (w 0x7d428b845913b2 0x20fc579800b070e 0x159c29f89fb0182 0x139c26a8a7b0e02)) (q (w 0x1af4488456788a6 0x4444e3832113b2 0x88c4208031018e 0x29ec26a85670012) (w 0xc2229c45309ce 0xac6bd45679082 0x79c454800a8e03 0x78c45441e79986))) (q (q (w 0x79c01884e30016 0x22640f684e283cf 0x90c17041e783ce 0x32463c8d2908b2) (w 0xbc24683cf0016 0x130425f85b903ce 0x14020f3c453097a 0xd1c3a086fb1a6e)) (q (w 0x31d45d987430d5a 0x2cb4697836b0f22 0x3c430a8d3b00be 0x1084602804b0ba2) (w 0x128c0648337084a 0xc9c1e5800b0062 0x12fc2dc84b303ce 0x79e22984bd0982))))) (q (q (q (q (w 0x1e220f6c2e11a51 0x12f427684b31ade 0x5a0f3c1e708a6 0x2d9c21385d70132) (w 0x218204cc337085e 0x3014121c6bd13b2 0x3240f6802f068f 0x130425f85b91522)) (q (w 0x79c53d8453097a 0x20fe1fb85a88843 0xe740ab82090d8a 0x32463c84e31a52) (w 0x2c1e583c1079e 0x30421cec4a3093e 0x123454880310596 0x130425f85b9073a))) (q (q (w 0x29ec2738453097a 0x1c020f3c42103ce 0x12f40f380c70222 0x79e22984bf0982) (w 0xe762c1833909b9 0x292210c43f12e9 0x114e06089b70242 0x1f0a430c5cd0145)) (q (w 0x1f32440c77913be 0x20844be48d1959e 0x244625a8b2891ff 0x161400583330ecd) (w 0x79c249803112db 0x114c4d1886092eb 0x115a430c0c1136e 0x218421049b79ae2)))) (q (q (q (w 0x34b40aa801b136e 0x182425f830709be 0x1614168800b0ece 0x25d404384930062) (w 0x2f6a210c1e7091e 0x1084305803105a2 0x3262210c1e70926 0x88c01888350b0a)) (q (w 0x182c12148618982 0x30141688a9f17b6 0x1c11280c90062 0x124c430842112eb) (w 0x2a5c4be442183ce 0x24124dbc52302ca 0x24164eb882b0e6e 0x1db43db816b0ea9))) (q (q (w 0x1e2c3c78789120a 0x182c2e485cb00ba 0xc41688a9f17b6 0x13b4277801b0926) (w 0x79c24780870842 0xcfc2c289fe8843 0x1f0a482c0090062 0x1082437c77910de)) (q (w 0x10860f3849312ea 0x2c0af84bf09bd 0x79c24980310b0a 0x172c5ed49758842) (w 0x25d4249803117e2 0x79c21082cf043a 0x137c2e5860892eb 0x13040ae8bef16ba)))))) (q (q (q (q (q (w 0x2a7c12149c7859e 0x124c5e480310c16 0x1c06488a9051a 0x87416789c712ea) (w 0x79c65a81e70842 0x1e7a121c1e7092a 0x147a210c7af1416 0x1c5c05549758afa)) (q (w 0x35941838d668e2f 0x98c08689aa938f 0xcfc6b3410d82ae 0x15f62be8b0c93b3) (w 0x104a4efc5490155 0x10d469849fb984e 0x29ee59280aa9473 0x31ec02d830919dd))) (q (q (w 0x223448a4a978826 0x2c9428f488d9052 0x2a3428d8915951a 0x2b7e2bf8834959f) (w 0x1f72579cb791991 0x1ecc3d187610cb6 0x34245b84b0d95e6 0x1d743cf87d90f5e)) (q (w 0x2d061f283609653 0x21c43658417083d 0x195436d44178e6a 0x195602a8410883f) (w 0x89c4ee4b678016 0x1e3a5b8c0070012 0x130c0054bc98c16 0x102c20886fd00aa)))) (q (q (q (w 0x309e49987809823 0x31e63738c358f16 0x1e3c3098c8f8e72 0x1524055840b08b2) (w 0x28ac25285d70c16 0x2bb46944c958872 0x874260824717e2 0x92264cc2cf12f2)) (q (w 0x8841e9804109a6 0x134e2eb8411181a 0x2f6a658c21f185d 0x330e0188cb585aa) (w 0x332624a84930b92 0xc40af890f1891 0x33242e986050c06 0x32542698493092a))) (q (q (w 0x175c54189de89a7 0x1814517490f894a 0x332463785d31ace 0x306c0fa849315da) (w 0x2a34267890f080e 0x134e64a8c9909a6 0x173424984951985 0x27ae16a89ea921f)) (q (w 0x10424984950062 0x243c2088c0d0442 0x11d4632490f84ca 0x25e425f8c95964e) (w 0x63a64cca8d1962 0x330e5938bb90b0a 0x323401885cd1969 0x12546378cc308ea))))) (q (q (q (q (w 0x243c5468c990926 0x1c6c65f44d389a6 0x2da468d8bbf0c16 0x2c1c389f70d6e) (w 0x15e441383d312f2 0x134e65884d3097a 0x125400d89a31641 0x134c21c8acd01e6)) (q (w 0x326625f8b9c921f 0x5545cd8cc389c6 0x2b342e986030062 0x8946064cc989de) (w 0x175420586050916 0x5a41a2878099df 0x1cfc52d897d03fe 0x24f43ae4cf593c6))) (q (q (w 0x25a43738ced19ea 0x1cdc39c86f10cea 0xa5444085e70e6a 0x315422c8bbf03a2) (w 0x95c20948818a92 0x35dc193814b1102 0x271c3b384df1a5a 0x2c30585c9097e)) (q (w 0x2ee42c282d117b6 0x30c40a3849509a6 0x182454e8ad49103 0x30142c282d100ae) (w 0x89406480310096 0x27cc24a84931102 0x124c24a8cc909a6 0x1254654890f19de)))) (q (q (q (w 0x12fc2dd48818926 0x32a6113800b15ab 0x33be62a8af310dd 0x33bc594cb290fe9) (w 0x33d6269860b19df 0x134c67a80b319dd 0x124c24a8cc91102 0x6c43d34881921e)) (q (w 0x296c0ff89090f2a 0x1cec4b486e70c62 0x21bc11f87370e72 0x243e3078a2c8363) (w 0x29fa52dc4bf067d 0x1d9a53fc58f1272 0x243c4404cef860e 0x32dc2e487669103))) (q (q (w 0x2ee42c282d10016 0x30c45468407165a 0x175c30589de99eb 0x31bc67a4d098baa) (w 0x22044878d090926 0x1df4336875099eb 0x182c62a8b2910de 0x277a336c90f1992)) (q (w 0x124c33685d30166 0x306c0fa80af19ea 0x2a346848439080e 0x101e440890f09a6) (w 0x16e42458a8b1a51 0x161430388471ace 0x10e42e685cf1066 0x181e24a84931862)))))))))) (q (q (q (q (q (w 0xa5464785e70f1d 0xc42dc8d2d051e 0x101c2e586050916 0x116462a84950926) (w 0x23f465b45e788a2 0x313c20585e70cdb 0x20ca2f3c4070c0e 0x183c249856f092a)) (q (w 0x330c6ba45e78bce 0x182424a82d903d2 0x16145db42d98926 0x17342e7849305b2) (w 0x181e2f3840709a6 0x6c65948c550361 0x1c018833f15ad 0x13bc2e88c0d0c06))) (q (q (w 0x134c24984950362 0x102c22c8c4f0bce 0x2a442dd41b18c0e 0xbc01589048ea3) (w 0x4e409881d1041a 0x1541558ca9185e 0x15245df81b104ce 0x181c627840b0822)) (q (w 0x4c62f3840709a6 0x139c2b782d9133d 0x179c09881b18c1e 0x1734336413189a6) (w 0x2ac6b3420d880e 0x11d423b8b270a92 0x181e5fb8d668bcf 0x172c0558aa30a91)))) (q (q (q (w 0x179c59686068cdb 0x2a34249849518de 0x4c433686079862 0x8361068add080e) (w 0x1734018858505b1 0x125463785e7191a 0x83454684d30926 0x4c620381310cda)) (q (w 0x1c00484bf12e1 0x8340d8813085b3 0x12544ec413189a6 0x1144b341b18926) (w 0x1bf4482841318f6 0x15e425e8493092a 0x8360988ad1104e 0x31bc65789150a31))) (q (q (w 0x124c24a820d0062 0x123c09884bd0af2 0x83660d840a8263 0x25b411280c90916) (w 0x124c24a86050062 0x4c421a84ed0ba2 0x2c32203cad11862 0xf941b48be7013e)) (q (w 0x102c2088475009a 0x32ec309409f886a 0x11641868c550f1e 0x27c2678435081e) (w 0x124c27686e918aa 0x17443058be1080e 0x27e098843509da 0x2c02286fd081d))))) (q (q (q (q (w 0x137426f8333026a 0x27c25e8579104e 0x123c098843509da 0x20cc2c28bb8813f) (w 0x124c24a86190263 0x222c507878c86d3 0x101e484878087cb 0x1d940ff83e50e0e)) (q (w 0x34e40aa85210f16 0x2c25f89c709be 0x4c41f386030062 0x218404f841300aa) (w 0xda423b8493092a 0xda2098c09f0882 0x4c46274369813e 0x3264627413186d2))) (q (q (w 0x57c30c84df09c6 0x4c40188585196a 0x4c624a8493013e 0x80c1f1883f051d) (w 0x2efc23a84510326 0x8b4172890286d3 0x1c7c438877d0f12 0x1b9c257871d1032)) (q (w 0x134e507878f0e4e 0x8b448182e302d1 0x1df43c48765068a 0x134c3c78cb90f02) (w 0x224c43886771032 0x170c38f87250e3a 0x1fe20b4c78d1002 0x134a171c7ed0a52)))) (q (w 0x16a41e882e31002 0x8440a581690a42 0x16ec26f8d77161e 0x110402a800b097e) (w 0x269c4130816 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,179774580604946),(7,342297763620593673),(8,17047027771),(15,224855228514332),(20,220457316237342),(29,1720444884228071486),(46,65289816507423682427240584),(50,93696436745360302324047897),(51,812187196398708364145649328153),(54,1540278906819895327),(58,927842140230459543),(62,968380584794800279),(63,17114521783),(65,631424683563949266448806125726),(69,15532572889063620878361),(70,427415756355313198590093403929942987825170),(75,990909029164458135),(76,75264192582696194499223720),(78,8006720191787879833747),(79,140204444442837),(84,15973531811),(85,129758010237125),(88,990909029164490907),(89,9445872513348911407290),(103,76472601789873624123146395),(109,193521630388253),(112,126033911165968225795260436),(121,118761551593629),(124,1270046982970499095),(125,210015244001311),(128,10403119253),(130,954873079749312593),(134,9187523508078002978985),(138,855785096552505507),(140,11806479187917081387033),(141,193520220741657),(150,128451984121095870547787811),(151,1400997),(152,5172608730275811116078709243150523),(158,927844338582708382),(161,2804202359321729925138),(167,563012083076792393),(178,1603343596932210761),(179,10920747242002669969446),(180,5111781309109246460283846236979238),(181,62127306252313),(187,614078712491936917093268881560),(197,8376907545761727842980801274331195),(199,1071980969417171119),(203,6936818042713255731354),(207,614078712491900883347575062676),(214,23622950944),(215,1441182670104338464),(216,77077581307616737791377602),(217,1441211807900737568),(220,77682671366174216857993366),(221,15705137349),(222,16107577515),(223,132506923385002),(229,138551150026908),(243,1144051209248342203),(246,5152311451789907329214400867582106),(250,120960977551519),(252,1333096279047479334),(253,1153060608599883932),(262,8634067138825112166554),(263,8781578029473656455314),(279,1751970081485447198),(283,139650191056955),(286,8781668101466002743475),(287,1711496513744511068),(289,136903896236219),(298,1117024664688181316),(299,990912328101986453),(313,202317723713613),(314,12101424440460393652249),(323,7158138430403755819156),(334,124805241274515),(337,4575134837390646280220),(341,16912982202),(342,954863182198333499),(346,544968544220545055),(353,1080963973643755579),(354,130857050890279),(355,210015244214303),(356,616566079247587108063962054818),(364,13087752374),(365,544997681479884825),(366,131957302050973),(367,2924897),(369,1135043461243666541),(371,1891581670068174928),(372,1711436585461317677),(373,13577312604386650169377),(376,3984938119419493163058),(377,11806425144722022850592),(382,1468227909583437895),(383,445897599628140562),(392,1603350193397932105),(394,1540292101295194191),(400,1058450378587398298),(407,15772115107),(417,1585317651268821061),(419,343043510217555332003574753853741219397779),(428,574469769870617971911373930660),(429,72846562344929316084162736),(430,9445818463005819003055),(434,72544109439018734414512264),(436,328071750950725543767011550989370344825007),(439,15772082339),(443,10441334570166161858626),(448,1017933926202114243),(458,139652608090270),(459,193521361985568),(461,195719647174733),(462,1148545463496597699),(467,77380144857964063674138800),(475,14094897809208094875680),(476,337809559236395026),(478,945889565199456721862931316802),(479,963885232645791938),(481,77380144848956864285180080),(486,127558517121190),(489,15168102547),(498,231463842136232),(499,16107839688),(504,188022327418947),(505,188022326992915),(506,218259165700130),(507,15906611389),(515,1657434621619306544),(523,14056810828124276441113),(527,2859285),(528,767595366769121160316886384678),(529,7896044216645155479575),(553,4442382557376655340636081629610120),(567,25502392397),(577,138553297944788),(579,968378385838825619),(581,8154447286008756527282),(589,17047437526),(591,17047404719),(594,136905372663992),(605,118210855977106),(611,1589830048264396868),(614,74962256307222364193259588),(615,8634062631925674623125),(617,188591443217924831234418151438703133300513294245028002),(618,15571108047),(650,72241988714110318246510746),(661,195720251088973),(662,128462978637287673307668508),(666,71938096881095543866368166),(667,1058466322244468931),(668,25502392365),(670,8892389109851255054537),(671,8892402629447102455981),(672,139104127639708),(673,3375225),(676,138554573168874),(677,1071985916682657955),(678,1080994218401947820),(679,138554371817629),(688,441400597942943794),(689,4132570630348928827422),(690,4649079464412796272670),(691,1085495067370872990),(693,132507192090782),(694,1085496716369977517),(701,16040943774),(702,1058473470948925609),(710,792358097817810361451045961784),(713,911158025127079014373318180892),(716,9482711950605160300746),(725,1153054011597381808),(728,563012082002993225),(731,237501088940082),(771,42374010723375134013444006248120361147),(777,1711499815500619868),(781,213859441066002),(782,846779546229620799),(783,216058464321554),(784,8458710629300250961646065736499221),(785,218257487577106),(786,14056927923913879904297),(787,224855362748446),(788,4612194985665668808784),(789,23690420280),(790,24763924560),(791,1589832798117109808),(792,3547457),(793,572025879401300023),(794,69826572542020),(795,3252489),(796,213310356422684),(797,216059135492124),(798,1153061708312797359),(799,117661368910023),(800,2804103279580172009500),(801,231453774987314),(802,213860246470686),(803,264946674347497482404600463388),(804,217708537167902),(805,3514711),(806,3984938123268387938377),(807,66196547842207636369146002),(809,911158025127079014371506241564),(810,972894630654976147),(811,130304812990620),(813,391845606865444884),(814,3449113),(815,3514649),(816,3547417),(817,3186971),(818,155586130198558),(820,8892402618451113877657),(821,3514715),(822,616566683747421940270312759481),(823,3383643),(825,132506923630790),(826,3449129),(827,3481897),(828,3186987),(829,3219755),(830,3416379),(831,117107921231941),(833,3449143),(835,3547447),(836,3383611),(837,3416411),(838,229254751731762),(839,7748737179928536990979777603788882),(840,1441184869328953369),(842,4612095880082298961945),(843,66524614721561),(846,103366643761311),(847,544997684500004920),(848,2679109),(849,3252549),(850,3187015),(852,3252551),(854,3449161),(855,3481929),(856,3514697),(857,3187019),(858,23623016477),(859,1071985919098699949),(862,16913113277),(863,2892117),(864,3449173),(865,68727597662268),(866,579413671530262612657850040474),(867,414378999977271321),(869,3449175),(871,106397868842558641228316744),(873,13020618931),(874,11806425146921314607145),(875,136902688047257),(878,130857655910566),(883,3514721),(884,136903493492920),(886,1148542163082404009),(887,544994935116857380),(888,3449189),(889,25703686200),(892,3023211),(893,3416427),(894,8781708649257825427669),(895,1135043461647253716),(896,70729318639943150436868250),(900,3023201),(901,136901614051382),(904,227055728476210),(905,136901613240344),(906,76171182144862937689981130),(907,1121524415018467525),(908,74962256325243360108675238),(909,76171182144862936817508547),(912,66526627831833),(913,14630756445),(917,11437553330685045260313),(918,9298140916629932441796),(920,2892119),(921,71939757218683061540380835),(926,3137905),(927,100066833662009),(936,1458322),(947,130857454584003),(957,4686036005156035461182),(969,693311106394170870723267461140),(1010,1117012562744901725),(1021,508967237207007273),(1023,112161730027669),(1024,12214804537),(1025,8375718130255870181526),(1026,1044943977483493545),(1027,972895730301067417),(1028,1071986469458452675),(1029,544994384287301682),(1030,986391685037899923),(1031,37783101309053563436679236),(1032,215509513912350),(1033,2877989338365145890834),(1034,38387564232380472663433271),(1035,3137657),(1036,3383607),(1037,140203504746662),(1038,1062978719374139562),(1039,968384434092056726),(1040,3121521),(1041,1139541013624758459),(1042,139103053766828),(1043,1925298),(1044,93694961032856553415655449),(1045,3481957),(1046,1603340847549161539),(1047,8154316667325106069658),(1048,3088741),(1049,9445881514499979567262),(1050,140201558532283),(1051,9334908288042316177562),(1052,140754468577483),(1053,12618653927989874393158),(1054,15168192695),(1056,132506721837219),(1057,208924121595996),(1058,1071985917487964323),(1059,140203773190302),(1060,131404995747998),(1061,155585995964444),(1062,136903627710614),(1063,229265086709852),(1064,1017931726775984294),(1065,38387453335714659312222246),(1066,3137879),(1067,118211795820694),(1068,1148550409621127334),(1069,208915598630972),(1070,4464621031974131662896),(1071,3383679),(1072,77077581276084391761961118),(1073,3416405),(1074,27918278712),(1075,5111761503278835184085664288489618),(1076,127558516785263),(1077,1153058408234655928),(1078,1121523864994226360),(1080,3416445),(1081,563016480049299512),(1082,140754603090110),(1083,208915598639163),(1084,855786745887121558),(1085,210015244656719),(1086,1860056470931521615),(1087,1715922041670615114),(1089,140754467659837),(1090,188022327042067),(1091,4612194985665668538409),(1092,1486237360290619461),(1093,3449209),(1094,309511306245583695217347149849),(1095,990910679573176521),(1096,139104396091548),(1097,3416421),(1098,69827109437496),(1099,140754200436952),(1100,113262516822174),(1101,25703448656),(1102,1071984269831364809),(1103,77380144830929271837483184),(1104,1148521271623344282),(1105,1071984269831102633),(1106,1144019321196175518),(1107,64684541936387270565503131),(1108,986392784549527699),(1109,208915598811228),(1110,13356122279),(1111,71939794188723605458084010),(1112,193521630388256),(1113,187474316591177),(1114,3383639),(1115,572004986935361598),(1116,25636626487),(1117,1121523864993988761),(1118,3137917),(1119,873798943896707223),(1120,1720477324451766382),(1121,13825990830),(1122,210015244214327),(1123,11437733460926311882802),(1124,8117553793464096211090),(1125,130857051930663),(1126,8523817022),(1127,14020660520787329368150),(1128,96722920961181204741783612),(1129,66528037658692),(1130,1148550411298873510),(1131,8781695138457600770206),(1132,77380661380308926490812592),(1133,9445818460806795624623),(1134,121510263562434),(1135,72846340938953988660068514),(1136,9445872496305608679618),(1137,1071984269831037091),(1138,104465886896278),(1139,8560118013149794607240),(1140,1139543212782493909),(1141,1153060609002741948),(1142,544985588395606036),(1143,208915598762076),(1144,1603340847549161545),(1145,563016481123303480),(1146,23622975513),(1147,1441182670775517215),(1148,6288076879548615713192807867236390),(1149,351322555464122401),(1150,140202430947515),(1151,1715933587683541033),(1152,3615953696698589962265),(1153,208915598762044),(1154,9408803361175249379486),(1155,1396163717200535577),(1156,1657386792527667248),(1157,1657386792662171721),(1158,210015244656747),(1159,140204444623032),(1160,508967238213738569),(1161,1148557009375559900),(1163,11806488197316097802265),(1164,1148557009375559868),(1165,25636626491),(1166,1153058408100200601),(1167,193521630388249),(1168,127556637876387),(1169,130855172759715),(1170,4464553466435654320178),(1171,66527702040612),(1172,1531274456680013844),(1173,1558296054712672282),(1174,9187302805307043135638),(1175,25637150847),(1176,8560226109437798056007),(1177,193521630543945),(1178,1531274456680013892),(1179,186923084324937),(1180,1657386792662171689),(1181,1540278906819895321),(1182,23623073817),(1183,10920981429183024775176),(1184,8120926233),(1185,990912328102289565),(1186,2810167),(1187,130857723322570),(1188,1724929240522702916),(1189,3137847),(1190,571987942693027878),(1191,66528037535817),(1192,8523817015),(1193,25569517630),(1194,3121505),(1195,25569517678),(1196,572025879535648860),(1197,117659959222418),(1198,208922041360497),(1199,1711436585461702748),(1200,25703448608),(1201,1585329197415997465),(1202,544997683493412920),(1204,3481969),(1205,9335038906726906101915),(1206,9408884423218085249170),(1207,3023169),(1209,8117553791813754970268),(1210,1058470170803429546),(1211,23019380846),(1212,15168135351),(1213,4612194975768520573001),(1214,1657386792527724585),(1215,23576045938027306682605586),(1216,441400597741617202),(1217,1139543212782231701),(1218,8043757814362546061384),(1219,128656686538949),(1220,124257901691062),(1221,1121517267924459668),(1222,1917027),(1223,1531274456948449353),(1224,1153061708514156719),(1225,140204444623063),(1226,140202162634926),(1227,17114521774),(1228,11437247068867953836070),(1229,1396148323836420134),(1230,25703686185),(1231,1148554810352271576),(1232,139650796044462),(1233,1319068),(1234,13758865594),(1235,139103053717676),(1236,1085496718383661222),(1237,855785096552530089),(1238,77380144857964063808143528),(1239,981901272838471763),(1240,534855084150499426909029597330),(1241,208915598770267),(1242,119860995530845),(1243,4169446092553100795945),(1244,1053958868621434964),(1245,1540278905007923225),(1246,990910129817362633),(1247,107212853936277),(1248,1067481766225600674),(1249,9335110951675620638893),(1250,132507057873052),(1251,1044959371988590750),(1252,855787295844024467),(1253,1044959371585937574),(1254,76775349852705930182115474),(1255,855786745148760218),(1256,1153054011328946352),(1257,572019282264178729),(1258,28186763326),(1259,1603391426090852437),(1261,855786745887121577),(1262,15772180658),(1264,131957099831405),(1265,195720318378052),(1266,210019204644991),(1267,208915598762043),(1268,1062978719843958959),(1269,1148518522240229526),(1270,9408924974309382463675),(1271,66195846807381092649484442),(1272,1144042956669296749),(1273,117659959230615),(1274,1085498367248244934),(1275,71939757146614470708412578),(1276,1058470171139063970),(1277,77077655067571434797875348),(1278,8892402629444485013660),(1279,130855172694179),(1280,14020660513089002373192),(1281,4169328977519896150044),(1282,1044953874698936456),(1283,7969961830873486770324),(1284,8634067138824910356628),(1285,11437260581316170539046),(1286,100066833408057),(1288,11275280441),(1289,188022595969046),(1290,9445872500703588040899),(1291,210563054059570),(1292,572011034249224247),(1293,9372081033455855141048),(1294,1153058409375260825),(1295,1153058407294894233),(1296,1153058407294886041),(1297,140754200223945),(1298,140754200207561),(1299,1144016572148334655),(1300,72544109439017634902868104),(1301,1153058408100192409),(1302,140754200436920),(1303,1022421581367271574),(1304,8560307181378185216166),(1305,11437553315291949621270),(1306,24483552081083509158166556),(1307,1724940783850954777),(1308,1153058408100339881),(1309,995415378645057725),(1310,409875400551432265),(1311,1080992566852010065),(1312,1657386792661942313),(1313,1441214007192395801),(1314,7932955736791659724953),(1315,193519751372873),(1316,193520154026057),(1317,1121496923871936648),(1318,1153058409375523029),(1319,1657394489444884553),(1320,69826572542025),(1321,25234309241),(1322,69827377725499),(1323,188022327517206),(1324,188022327517254),(1325,1022434776983339207),(1326,216060276678700),(1327,1459212463790161989),(1328,140754200109209),(1329,128657222557782),(1330,1720568580225597519),(1331,968383333573910686),(1332,118210990121110),(1333,986406528176414878),(1334,1144031967324389459),(1335,27918327870),(1336,102266125508775),(1337,1085498367248359625),(1338,1245217),(1339,66498779238544706291056787),(1340,131957099847791),(1341,1049463522445557957),(1342,188029843726421),(1343,13577704450542265024620),(1344,15235301522),(1345,1139531116745236628),(1346,990910129816936596),(1347,990910129817329860),(1348,8670825501388973662362),(1350,13624737989),(1351,1441185968840581145),(1352,1859730),(1353,100065961246871),(1354,1148521271623344298),(1355,38884523528448632045054639130302152850),(1356,1711487719396319340),(1357,1071985918628880557),(1358,855786745484386458),(1359,1148547112294113455),(1360,1121526613773295805),(1362,1153060607593390277),(1363,9445872493556225515707),(1364,120960977592474),(1365,4612172461069388365874),(1366,1121514518205628585),(1367,140754603040958),(1368,13135613063733839470612),(1369,10920981429183024775204),(1370,1153058408234295449),(1371,26106159122),(1372,1657386792662163497),(1373,4464553468634811793458),(1374,1396185707164540963),(1375,129758144192687),(1376,208915598770235),(1377,1441185969377509405),(1378,66527634800690),(1379,1458275),(1380,932356736383549611),(1381,1139531116543770772),(1382,136903694680233),(1383,1071985917353828522),(1384,140203504918715),(1385,1144045709810909342),(1386,1597618),(1387,1071984267951988905),(1388,1657386792661884969),(1389,23019380791),(1391,1148549312391143611),(1392,1914091971287842857),(1393,4612172441276031369264),(1394,131954214576300),(1395,8892393622247377756318),(1396,1531292598621872196),(1397,188022595969094),(1398,117658147291287),(1399,1148557009375183023),(1400,1333157302681051177),(1401,837769596450611308),(1402,124258102853743),(1403,851282594758877330),(1404,64382716206256697879199880),(1405,8117526769666905833618),(1406,130305551278274),(1407,103914050592914),(1408,995399983804268701),(1409,4169315483214023999516),(1410,193521630486605),(1411,767598993546580010801077567526),(1412,100065759912082),(1413,7933059328928870760594),(1415,132506319184041),(1416,1153060609002799291),(1417,1121517267924459716),(1418,106665178718370),(1419,13020651699),(1420,74960411403111618080604310),(1421,1153058407294886057),(1422,1153058409979240617),(1423,106397868842550944512671776),(1424,534854781291855223646099546248),(1425,227057674887247),(1426,130307363242181),(1427,124808261599429),(1429,1878069771674411100),(1430,990912328102273171),(1431,71939794188740649968591021),(1432,1711436585461702741),(1433,25703448601),(1434,1121515617717026965),(1435,227055258755142),(1436,74961407666922430445822099),(1437,195721459228708),(1438,1153060609002791125),(1439,66528037658660),(1440,594281344524441473973153743044),(1441,1053944575909773375),(1442,1121523865061089433),(1443,15167824019),(1444,1153060609002922204),(1445,1747458785142210588),(1446,7010609527555859275949),(1447,208915598762075),(1448,25636626463),(1449,37781809897339770271678492),(1450,8781713157805590405283),(1451,986405429872664729),(1452,819753550150434983),(1453,89620667891861),(1454,1148520721666203814),(1455,1878051627987542084),(1456,495231026451139551355619393590),(1457,8560262141533687939208),(1458,8855509136350269907053),(1459,7969952814328316182681),(1460,1153061708111470767),(1461,138551150084245),(1462,842274297670394025),(1463,16107151469),(1464,129205704016054),(1465,1441254147555000445),(1466,9408902456311715061933),(1467,1080966173539803194),(1468,1715973724824600701),(1469,12483739699),(1470,71032472540147332377280711),(1471,25637109887),(1472,1022576859977044976198056820766),(1473,572025879535640668),(1474,210564866211899),(1475,837739358068785260),(1476,6490650872100448527294598884982812),(1477,508966137695477833),(1478,17113456723),(1479,17047175336),(1480,968380583385489559),(1481,140201558532279),(1482,229256563875900),(1483,12483272765),(1484,968378385771577491),(1485,1121527164266946726),(1486,119310435016898),(1487,119860459299015),(1488,71939794188732401953521810),(1489,9408902456310104449197),(1490,986405430141468826),(1491,1076460377775333538),(1492,819742003801809045),(1493,9335124487216131555484),(1494,140202162512055),(1495,1053945129424142495),(1496,9187415407944057520296),(1497,1720507014755827839),(1498,130306423758996),(1500,17114554542),(1501,7932955736241568293017),(1502,12684927138),(1503,121510733455532),(1504,9335137999664885350570),(1505,1148545462221480102),(1506,990909029500002451),(1507,1139540462862442682),(1508,141304358969468),(1509,8634067138825112166586),(1510,1148557009375428795),(1511,208915598811227),(1512,1139532216055341243),(1513,9445881522748665798843),(1514,1148557009375371451),(1515,626468994619286449688080244892),(1516,139101912670395),(1517,140754602672303),(1518,4685743243139219906585),(1519,1441214007326613529),(1520,1148554810352115913),(1521,100065759666233),(1522,1121513418693992617),(1523,136901614297225),(1524,828762948696875158),(1525,5030567484122876373856105905963156),(1526,17114718423),(1527,17114718366),(1528,1148519072331612335),(1529,1071974922304430246),(1530,229256563884123),(1532,72544109294885952004866184),(1533,16175194270),(1534,15168192699),(1535,1071980970558120102),(1536,113262516986039),(1537,614076899398386930474187800738),(1538,846779546229661850),(1539,9408668240539762811033),(1540,1148531717923217574),(1541,905330739767566505),(1542,972894630654967954),(1543,7010587004609718722710),(1544,589330491172390169231435776153),(1545,860287595661549730),(1546,74962256325229065182445734),(1547,1148547113166758089),(1548,12544767872495180750916),(1549,1053963273782206618),(1550,855786744947359891),(1551,508965587268436018),(1552,117659959255191),(1553,1139540462862434491),(1554,13135162773048992120900),(1555,193527469187164),(1556,819747499681980478),(1557,990910679572783257),(1558,15772172475),(1560,1532067),(1561,846779545692692634),(1562,193530154254428),(1563,14094393438487771439162),(1564,113812272791734),(1565,1135023666812919866),(1566,140754603040983),(1567,963886880972759098),(1568,1080981572541087827),(1569,90717830266948),(1570,8892389109847899226268),(1571,106663500800151),(1572,855785096552530095),(1573,9335106464020858314938),(1574,139651869827258),(1575,1139531116745236676),(1576,1062978719843868847),(1577,206720401080441),(1578,138554573144173),(1579,9372026982006338330733),(1580,8707921672961711890605),(1581,14027178142),(1582,1720503712999268458),(1583,1531274456545517588),(1584,959373384130732181),(1585,986394983572717723),(1586,8117553791814291906722),(1587,74962256307206961366515768),(1588,131954818482328),(1589,106664641708181),(1590,7010587004609114611861),(1591,963883583378350277),(1592,1049456374747553989),(1593,9408974521053518610622),(1594,139654084771951),(1595,25302122558),(1596,235861351923804),(1597,990912328102264981),(1598,990909029500354713),(1599,106663500767381),(1600,7969961822627082551445),(1601,837769594772381754),(1602,208919692550236),(1603,227057674887275),(1604,1135039055009652821),(1605,1148549312391266462),(1606,8117553799512148492474),(1608,1053942376886517823),(1609,1148542164491878569),(1610,4604649262148889462709454460379298),(1611,70730278001244872233148578),(1613,208923316428892),(1614,71335294344902343807885467),(1615,11946778787),(1616,1148554810351902895),(1617,1062978719441445059),(1618,1720503712730833002),(1619,8338748072117685993630),(1621,71938096854073946102120617),(1622,631424382291846665559384572079),(1624,1499299),(1625,572019282264367177),(1626,140754602614959),(1628,195728774103108),(1630,9445872506752915439803),(1631,8117553797862142804154),(1632,968380583385440407),(1634,14698602670),(1635,990909029164490899),(1637,207270425108588),(1638,207274854793324),(1639,1711506412570886236),(1640,15704498285),(1641,208922914275453),(1642,14020660531782445645949),(1643,1711506412571099322),(1644,10330568525234946908180),(1645,693317152056286612000097107988),(1646,1153061708514123951),(1647,208924122628188),(1648,693322592222474877832591245332),(1649,1053955576194228371),(1650,1148554810351927471),(1651,8154447286008756527251),(1652,10201538617),(1653,9335133493865227976861),(1654,12987588820458376724586),(1655,130857454624963),(1656,1076488967493869762),(1657,878301993499820183),(1659,1144030867007455301),(1660,1135039063399309484),(1661,1657417029433278572),(1662,15704399981),(1663,837769596450611292),(1664,136902687924377),(1665,1121523864993865881),(1666,8855491114250145751124),(1667,8560262138234816569415),(1669,1139547611097014425),(1670,911158025053301045276124127241),(1671,10201014327),(1672,14351972229807048187922),(1673,23623073823),(1674,193521630543951),(1675,193520154091600),(1676,107214867447987),(1678,130874115864363024458932279),(1679,391858251517845529),(1681,8781708649257691013290),(1682,1657386792662171695),(1683,23622975519),(1684,70729171052474814881349786),(1685,562997787881824281),(1687,75263565298804501731590297),(1689,1153058408234557609),(1690,138554371448988),(1691,16108044397),(1692,76473265944734366996922555),(1694,11274756151),(1695,8855491107655827783786),(1696,954863186761908281),(1697,1121514518205505689),(1698,11806600824140488728632),(1699,23623565404),(1700,1139547611097129129),(1701,208922913775708),(1703,25637077119),(1704,28790947932),(1705,25703940188),(1706,100065759715420),(1707,819738703588991061),(1708,972895730300821651),(1709,77380144848956864553386152),(1710,1121528812796190873),(1711,15906152610),(1712,1657456615542866028),(1713,71334740911058234872725699),(1714,127558517121227),(1715,1044959372189941918),(1716,1121500773370749097),(1721,1720491618102927444),(1722,1044959372189884574),(1723,127558516875439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264998,get4 s2264998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110410e815f18d9 0xda4209840b09a6 0x20cc018860d0c0a 0x125443081310ade) (w 0xe72098c09f0926 0xf9439a4369897e 0xe763f687f911de 0x32521f2c6070261)) (q (w 0x31bc2b78d670ece 0x124c24a83e50ace 0x1862098c131151a 0x101c3c543e588ee) (w 0x1e342df872512d2 0x14840f781f183e2 0x18642dd8d390512 0x12fc376830708ae))) (q (q (w 0x13e40aa858507ce 0xb445ed83e50262 0x2ce42054567813e 0x159c00580c913f6) (w 0x24141688bdb07ca 0x2ee404f84950926 0x31c453d8c9287cb 0x4c404f84f907ca)) (q (w 0xa240f743e58926 0x12fc185845709b2 0x1c7c5ca878e8acf 0xb8c14a85bf0f12) (w 0x52c0f18169051e 0x159c22a830709ca 0x12fc4bc85bb0422 0x21d42d1859f0156)))) (q (q (q (w 0x15bc04f88fd1772 0xf945e6813109d6 0xb8e35e838a82d3 0x8940648b2d180a) (w 0x5a45dc8bcd0016 0x1254249890507ca 0x2ac26c830a82d3 0x64c101859f03de)) (q (w 0x12fc47e8bb910ea 0x339c00541938ade 0x64c5dc85e785a2 0x24140b48bbf089e) (w 0x4c41f28493092a 0x31ec565413195a2 0x5a65ce8301060e 0x4c404f8c4b195a))) (q (q (w 0xcfc1838cbe8327 0x13e42a486ed0156 0x4c40c9809f0926 0xf9659c84128327) (w 0x12fc53d8bcb0016 0x2414098809f0326 0x12540188493092a 0x253c3e141938926)) (q (w 0x1c7c43885dd0fea 0x53c3fc46078b7e 0x315430387c10fe6 0x64c0a7c45908ee) (w 0x2b2c30c4193813e 0xc04423860918f6 0x6c46b38d75138e 0x27c24a84930262))))) (q (q (q (q (w 0x1b543b546078326 0x34342ca48338f2a 0x6140db812c907f 0x20fc30d801f0432) (w 0x12bc23986d90db6 0xf6c1a583f101b6 0x1abc4b488331266 0x7c1618420803f)) (q (w 0x22d43738631184a 0x1c9c39488931032 0x171c38f87250e3a 0x25bc36a401f98ce) (w 0x1e841ed852312fa 0x1f043f687f30eee 0x28c1278c67003e 0xe342fa89a3052a))) (q (q (w 0xc3418f8afd017e 0x2b2c4fd801b1842 0x1540a5815502be 0x161400584e30066) (w 0x125448283f90886 0x12fc19f84b30326 0x11042ec84930c0e 0x7e04f81311896)) (q (w 0x7c271889918e5 0x12fc19f8bb90b0a 0x27c24984950c0e 0x296c271401f8326) (w 0x16140aa84df025b 0x27c0a7801e830b 0x53e3068b3c803f 0x7bc06580210351)))) (q (q (q (w 0x1c18384d908ae 0x52c6698b068327 0x64c0c784e516f6 0x12542d186051422) (w 0x12fc275814f0ade 0x1104071819e8327 0x31ec22b840d0196 0x256c0f484e5060e)) (q (w 0x4c40c98cb50c12 0x15bc2498495120a 0x21c425f800709d6 0x16fc38e88190e3e) (w 0x32a0c9c09f003e 0x6de0558c1b0a9e 0x1c0db81930f19 0x7c0a784950262))) (q (q (w 0xf945e54193813e 0x64c005809f0262 0xf962498495120a 0x64c1f28afd0155) (w 0x21c466741939772 0x4741eb8a3487cb 0x280425584a71a26 0x1c7c39388710dce)) (q (w 0x344c08e8a3487af 0x1b9c18884ab094e 0x8fc39a87390de2 0x1f043f687f9096a) (w 0x8fe0e983d70b7e 0x11645df81ab1772 0x53c04f81310326 0x38c0514193803e)))))) (q (q (q (q (q (w 0x32c610826b0882 0x115c180815f081a 0x271c3b384df18f6 0x32e00d8007097e) (w 0xc7c57e83a30b51 0x138c0ee815f09a6 0x241409880cb067e 0xc404f814f030a)) (q (w 0x1254249856f0326 0x6ac11f4193803e 0xc40c98459177e 0x27c24a84930262) (w 0x33ea00fc01f029e 0x2844432419392d2 0x8fe3c683e503bb 0xcfc1808169189d))) (q (q (w 0xc466568d6682d3 0x1c1c388c910cd 0x27c188833f02d2 0x15e437e8bb90262) (w 0x1254482801f097a 0x79455741698926 0xc4625e89750b32 0x78c557859f0a31)) (q (w 0xe1c19f881b1132 0xc462bc84bd0622 0x2c3c18880cb0361 0x12545dc86fd02d2) (w 0x12f4098809f0926 0x7e247801f0af2 0x195a065caa70be5 0x4c62f785f305ba)))) (q (q (q (w 0xc40ce88350515 0x67600581698446 0x28a188c1171605 0x25ac41b43a38036) (w 0xf5e00383190c9e 0xc741d0896b08ad 0x2f64596819c8843 0x7c1eb84210716)) (q (w 0xb7416884950926 0x13c40bc419d8a92 0x1d3466c877c82f3 0x314c393865f0f0a) (w 0x78c126842197c6 0x2f14454804d18fe 0xf5c5658005044a 0xa94153831d0c9e))) (q (q (w 0x123c00f85f517b2 0x31ca0cec19d05a2 0x67604f819d05a2 0xf5e02a84370819) (w 0x1254249819d0061 0x8c18e8afa833b 0x89c16a8c72881b 0xe2c2fa80090b76)) (q (w 0x31ec07882dd152e 0x102c2098afb086e 0x7c206819d013e 0xd3c05444d38926) (w 0xc64267800b081e 0x134e0ce801f09a6 0x1e3c65a8ccb18a5 0xe845e38c550c32))))) (q (q (q (q (w 0x124c2098c7b0716 0x27c00f8bc5000e 0x91c453826e89b3 0x2bb404f825505aa) (w 0xc3460d8049091e 0x7c2698bc509b2 0xccc185419d833a 0x56c1ab84de84ab)) (q (w 0xe4c2534357841e 0x130426f43938732 0xe66278815512da 0x1254249819d0061) (w 0x134e427871e833b 0x95226cca0d0b86 0x134c2df45499522 0x238a269c45918aa))) (q (q (w 0x11dc26945999522 0x124c0188585033a 0x67604f878d092a 0xc2269c2d11699) (w 0x15e4022800b06ae 0x1d7a1abc827097a 0x1ec43d087db0cb6 0xd5a210c4210b3f)) (q (w 0x2b2c5688c7b070e 0x67400f8477189e 0x6721abc4950926 0x4d438c45a395a2) (w 0x1141c3800b0732 0x102c209882718f6 0x15e425e801f013e 0xe665dc85a3033a)))) (q (q (q (w 0x2e82303c2d5181d 0x8438a8551070e 0x18645b4464f8046 0x1bf42628c108caf) (w 0x7c21b8bb90b02 0x20043c6465b833a 0x195c579878e8d5f 0x6745dc8ba30a42)) (q (w 0xe642278bbf0b46 0xe6432d809f06ae 0xe6621b865486af 0x2ee400583510b31) (w 0x12542498579041e 0xd461b7800a841f 0xd5c00f8319041d 0xd7c26e45a3833a))) (q (q (w 0x1bf4022840f069e 0x160400f84bd104e 0x168c24984950062 0x27d20cec357033a) (w 0xd3e00f819d0aee 0xd3a1abc2051955 0x115c1c58309060e 0x2bec206841301ca)) (q (w 0x2a184c493003e 0x56e12a88d502b6 0x2c6212acb730f1d 0x241c3af434f8c0e) (w 0x113c548815a86bf 0x2ee400f819d0612 0x2be400a826a82b7 0x29e21b895b014e))))))) (q (q (q (q (q (q (w 0x5a406081cb0279 0x67424a8493029e 0x6dc2cc413d9836 0x15dc0a78495027a) (w 0x7c18c800b033a 0x5640f7413d82b6 0xb444e7415985aa 0x1f6c1af87a082d3)) (q (w 0x1a0438f8c530f62 0x268c05381b787ca 0x80c0c8815902d2 0x11e45df84510812) (w 0x15dc005813d08b2 0x27c0ce814f091e 0xc400f815b0632 0x1e4a053c4950926))) (q (q (w 0x197c66d8ce113ce 0x2f8c38f872710e2 0xa3209ec59f18a6 0x2cb411282d105c6) (w 0x1c0ce814f0192 0x1144f5813c82b3 0x53c209804d0082 0x124c24a8031033a)) (q (w 0x123c00f80a707ae 0xb541a7413d813e 0xc40ac813c82b7 0x4f624980a7092a) (w 0x7bc208812f06b1 0x57c42c8c7f04de 0xb540ad84e917e2 0x27c1cc81b70442)))) (q (q (q (w 0x15dc247814f003e 0x1400385e708b2 0xc409e8bbf0406 0x6742498495014e) (w 0x1e346668c52827b 0xd6c290815b02d3 0x6ec2bb8bc5191a 0x1240ac809f029e)) (q (w 0x2fc0138203008e 0x7c09e831d1836 0x124c24a80a70062 0x540bd4159833a) (w 0xd342d4401582aa 0x55400a84e3039a 0x27c274823f0406 0x4f422c801f0aee))) (q (q (w 0xc400385e7177e 0x29c0028493092a 0x56e0ac819d029e 0x7bc1a681c30b51) (w 0x15dc16a815f09c6 0x6745df8203003e 0x53c0ad81b68323 0x1c2f38459091e)) (q (w 0x4f40ac8191000a 0x29c24984950062 0x27c00f819d09d2 0x4f60ab8bc2814f) (w 0x5660ce89ed014d 0x328c0138cc70015 0x56e2d0820315ce 0x10820c8cc7d003d))))) (q (q (q (q (w 0x15c1c3800b06de 0x27c209804d18f6 0x29c0c88159091e 0x6de05f8a7680af) (w 0xd5c0e5c04d0841 0x6540e881470826 0x15c4e2802715ce 0x15a404f815b0322)) (q (w 0x123c00f80a70a7a 0x53c0ac82ab092a 0x15e5dc8605033a 0x6445b481cb0825) (w 0x564247809f014e 0x2ee202bcbb900ae 0x15c5df844f0ada 0x6da02bc19d014e))) (q (q (w 0x9c0058b570246 0x14f42d0820315ce 0x2d5c622800a828f 0x12cc621415b978a) (w 0x9c0ca8b7503a2 0xaac186853d138a 0x29c02b814f02b2 0x83a0c8c01f033a)) (q (w 0xaac0a38191036e 0x56c091814f02b2 0x67405380570632 0x27c3c68495003e) (w 0x9c10185a6828f 0x14840b4415b938a 0x48c0db800b15ce 0xaac02b8319092a)))) (q (q (q (w 0x56c5b4814f02b2 0x14f404f84e9028e 0x6740538569003e 0x15a40a3815b16ae) (w 0x7c27480a70a7a 0x113c2b6401f833a 0x6745dc801f177e 0x12f446b401f814e)) (q (w 0x1d440f8856680af 0xb44013854d0756 0x11542b3409f8a42 0x20dc0e484d3064a) (w 0x2c16e809f004a 0xb4430485eb003e 0x27c06489c8813f 0x27e16886090bd6))) (q (q (w 0x129c51f8d370a0d 0x1c9c373871f0df6 0x2ac43c040a78b7e 0x218c44987831a6e) (w 0x11ca091c5bf0e3e 0x14606e8051083e 0x1441fe8a571849 0x48c026804b00c2)) (q (w 0xcc0bb8089014e 0x1c7c449871d116a 0x41447a40338b7e 0x5943dc404b8eaa) (w 0x1e2c0258a5700a3 0x934130806119da 0x22d4373803316da 0x1c7c38e87271126)))))) (q (q (q (q (q (w 0x12ba019c2250b7e 0x1b9c382834b107e 0xc4c37a88930d62 0x1f3c1ed81650a46) (w 0xcc3e087ed0fe6 0x16ec2598c150292 0x8940c181bd03c6 0x115419f800b183a)) (q (w 0xe341d78d6306d6 0x27c0558c23004a 0x7c24784930886 0x241416885d907ce) (w 0x31cc24a8493091e 0x275c47c403385a2 0x1c7c38e88931032 0x1d7a025c73f0b7e))) (q (q (w 0x12c3e0877702d6 0x844025c7890f16 0x115c04384530ea2 0x137c4e3814b02be) (w 0x7c21e800b1522 0x241401981850036 0x21e249848f092a 0x22a419f81e309c5)) (q (w 0x124c2478087000e 0x20da019c03305a2 0xcc043c82508a2 0x161416886090c32) (w 0x25cc57b8cea8067 0xcfc183800708ae 0x6a204fc5b909ca 0x7c40f780a78386)))) (q (q (q (w 0x13e40aa85850a42 0xaa410085348157 0x26941c58457017e 0x16ec54884bf0bea) (w 0x55404f80ab02aa 0x24142c2803309f2 0x2ae249848f092a 0x6c40af8007044d)) (q (w 0x24142c285b9013e 0x27e249848f092a 0x33aa025cb7b0095 0x12a05fc12101da) (w 0x57c13580bf1642 0x12fc19f84e30296 0x27c00d843d0b76 0x12542c28033003e))) (q (q (w 0x12e2478493030a 0x12c05586050261 0xce00f86ff0066 0x1f3c49982df02c9) (w 0x12e3e087ed0fe6 0x1efa04fc1050f99 0x253c3c040ab91e2 0x16fc38f88930156)) (q (w 0x1efc1a1883a8157 0x148c25a80aa817f 0x129c51f809f017e 0x1c7439388b50dce) (w 0x116402585bf099a 0xce00f848f0066 0xdec0f18bd9051d 0xccc2a484e508aa))))) (q (q (q (q (w 0x16e411282230016 0x141c2c585088097 0x22a4596818306d6 0xb443a88ac70157) (w 0x21c25387890df6 0x16fc39386e70e3e 0x7c266830d0096 0xb443048619091e)) (q (w 0x1d4205fc0330b0a 0x1bec16880870156 0x1d92043c5bf0e3e 0x12c0438cfd12fa) (w 0x25a41688585061a 0x21e27885bf0e4a 0xc34043804b158d 0x12e168858511a6))) (q (q (w 0x21e1fd84190f09 0xc9c0438a591849 0x25b445481e309c6 0x1254249804b10c2) (w 0x1c7c44982d10b0a 0x1e0c2df871d116a 0x2b5a025c01f091e 0x12c3c4408789e2)) (q (w 0x182430c8033017e 0x1e343c582d10b0a 0x8444f58b7a8067 0x12d452b868d00c2) (w 0x1e0c3c48785171a 0x16fc38e88b50e3e 0x1e34019801f091e 0x242418884ae8067)))) (q (q (q (w 0x612025c3db0656 0x7c3c140ab89de 0x3761ed89b6817f 0x148c17841058ed2) (w 0x1e0425a8b7b07d2 0x24240ff87788247 0x224c39b87051582 0x315408281651056)) (q (w 0x48c3c241058f02 0x2ac082860b196a 0xc9c2b087848157 0x2e6c5bd84b3010e) (w 0x20e041858502aa 0xc9c34388c709c5 0xacc69e89810b6e 0x1e141f484b5020b))) (q (q (w 0x1e3a091cb7b0efa 0x51e36488711582 0x1e140a383e90835 0xc9c62a824d00c2) (w 0x137c271860b0b72 0x48c0af82d5196a 0x2ac276877f0106 0x12cc16240838b0a)) (q (w 0x1b2c321822d14b2 0x2fa055c3e90d06 0x124c24a82430106 0x1e24019801f091e) (w 0x13ac0c240338f16 0x11ac26c839c8107 0x1e0c3c4878f0a52 0x25e425f8c028247)))))))) (q (q (q (q (q (q (q (w 0x2bbc091821d02be 0x338c4ad412385a2 0x8c0778beb08ae 0x2c8409080e301d6) (w 0x7c21e84950926 0x1d7a071c01b091e 0x1e841f489251202 0x1cfc25a8785124a)) (q (w 0x2dec13580e30f12 0x7c3c1877f091e 0x1c7c4388cd681c7 0xb54577878d14a6) (w 0x2414041812301c6 0x123c01984950926 0x2bbc1a34083803e 0x7c16880c9044a))) (q (q (w 0x18142d340e3800e 0x4bc0a481ef039a 0x29c2d440eb8aee 0x9b41aa82d506ae) (w 0x3ac00a817b02f2 0x15dc1028155010e 0x12d449240159082 0x1ec43d687ab1422)) (q (w 0x1e82053cb7b0f06 0xfa4082868d03ba 0x29c3c28789096a 0x29e3c1857716f6) (w 0x57c16a82211805 0x1c0718015014e 0x20c274884112da 0xcc249848f003e)))) (q (q (q (w 0x1ad46898b52802b 0xd4c46d408388d6 0x77c44b84e3074e 0x339430784e703d2) (w 0x124c0198577002a 0xc3c0a18b3a802b 0x1dfc4cc877c8067 0x2834108871d1032)) (q (w 0x63c376814b0b76 0x2a7c52c83271036 0x1c7445a84bd0b02 0x2fc2478785002a) (w 0xba2053c78d0b7e 0x129c1c98a030106 0x30ec35a8ae91a26 0x2df2041c7af0f66))) (q (q (w 0x35d440d851f09da 0x124c24781e903ca 0x38e25e8581092a 0x3ae25e84ef0af9) (w 0x29c0718bc9155d 0x2e2c3d340ef802a 0x1ebc6b38b7709da 0x1b8c68a8082820b)) (q (w 0x1b24365886310e2 0x30ec082832714b2 0x2ec2041c7af0f56 0xc3441983d114fa) (w 0x18c45748933094e 0x1cec36086cb0dce 0x11ac43b87350e72 0x1cd2082c29b01d6))))) (q (q (q (q (w 0x21dc10982510156 0x32243cf87750586 0x20c0758581020a 0x3394557860b017e) (w 0x2a7c05384bd01c6 0x124c24a81d3002a 0x2ae077801f091e 0x1f643b7829b0c49)) (q (w 0x20c05588cf0f32 0x1254249848f01de 0x339425e8a9f03a6 0x3ac0718aaf0c16) (w 0x2fc00a80a7003e 0x27a467c8972803f 0x2fc41c38a9b0c9e 0x13b42e5833f07a6))) (q (q (w 0x123c0af818f09be 0x160454f84950926 0x2abc3058ce5097a 0x54053801f01c6) (w 0xa5c31d40159772 0x3e007834a803f 0x20e0fe85270b21 0x1eb2053cac31711)) (q (w 0x582055c79d0426 0xc1c19f40bf8266 0x3be3828cfa81c7 0x278a082c30d101d) (w 0x48e292852b0066 0x1dcc3b586f102c9 0x4ce56088870e6a 0x1fdc3f989510f3d)))) (q (q (q (w 0x217c4868790828f 0x1e3440085c10e3a 0x540a380150f12 0x53e1f7893a828f) (w 0x5664f288bd1909 0x1ccc28c83a10a3d 0x1f9a0adc1390b72 0x1f520b4c9b508b6)) (q (w 0x10020b5c3eb07d2 0x12120b4c16b02d2 0x542514177875a 0x16e41854179893a) (w 0x61659f87888307 0xe2a0c8c10f02f1 0x13bc2e941959aca 0x1f9c22d87d0833b))) (q (q (w 0x118408d41a9936a 0x6c60ab88508237 0x2fca0dbc5311695 0x128450283cf02e2) (w 0x215c020807b1506 0x184452640419616 0x11fc18f407b89ea 0x2ea4040840f000e)) (q (w 0x13bc52641c9821e 0x2a0c23b82568397 0x74663c8746839b 0xa320cbc223032d) (w 0x5220e9cbd9162e 0x8c012805b000a 0xc7c59389ca83bb 0x109a0b6c16d03ba)))))) (q (q (q (q (q (w 0x22b40bd41c98392 0x114250802b0416 0xc7c011802500b6 0x5b40e48301067a) (w 0x2c4c4c58a8d039a 0x98c020801900f6 0x72c305842b0bae 0x27920b6c4ef1a06)) (q (w 0x77634981cd90be 0xc7c20880451819 0x128408784270676 0x11621585bb09aa) (w 0x12f43c881d11765 0x116423f8477008a 0x340c131804102da 0x72c30584ef0bae))) (q (q (w 0x952020c42b00f6 0x353c3c8404583ba 0x5b6349885f00f7 0x176c31c8ab70991) (w 0x12ac0d6834500c6 0x1b9c049808f095e 0xa7c15086f10cba 0x22e417787430e8e)) (q (w 0x1d343be811f057a 0x5b43c887810f1e 0x10ac2eb824f009a 0x2c24503408f8082) (w 0x10441d4831f000e 0x23e215808f081e 0x3b607681030241 0x40e54e8b6b0519)))) (q (q (q (w 0x26ba090c93d0ead 0x347c3da416d82d6 0x1e943ef8a6d0ec6 0x74618987c28397) (w 0x8ca0eec9f10ff9 0x320a0f2ca0b0846 0x1f1a0f4ca27046e 0x7a20b5c16d02d6)) (q (w 0x5aa0b6c2b10516 0x29620f7ca6d002a 0x1ea20f8c5fd10aa 0x1e5c3aa87d317ba) (w 0x83e18088de8407 0xa111c9bb0e55 0x9d4033806305ee 0x1ab40488abd0692))) (q (q (w 0x3408f865d0d06 0x18e25f820e8007 0x1d0c34186cb0445 0x83e3fe80679172) (w 0x88e3ee845f0fa9 0x1d8c3da873f1119 0x7a43d287fd0fbe 0x83e10787a28467)) (q (w 0x8de2f082e50bf9 0x1b22107c20f0ec1 0x2964189823f96be 0x95612187e884a3) (w 0x1cba00fc299003d 0x8424441cd839a 0xf8c012820884af 0x1ed4109823284d7))))) (q (q (q (q (w 0x35c17a42338f4a 0x20c459d40d7823a 0x1a0c4ea426d8b8a 0x2e9c270429783ca) (w 0xa8631085f88533 0x359a155c2dd02ed 0x26b2161c425021e 0x1ff2135c3a704d6)) (q (w 0x1f72162c7d308d6 0xea44c5420f841e 0x252445c42df8822 0x2b6c52b42e387d6) (w 0x25dc50942e980d2 0xbd62a085f485df 0xc2649986bf131d 0x217c347430b88b6))) (q (q (w 0xc9637086df0d16 0x13b41a1ca0506c9 0x10021a3c42b066e 0xeac3ff43499166) (w 0xcb21a5c40b081e 0x199c3ae86a91266 0xed405a82fb023e 0x344c22484470956)) (q (w 0xd3e35a845b1a2e 0x1e741aac3ef0d8d 0x1d4a1abc75b0fc2 0xeac20543598626) (w 0x30e41e7860886b7 0xf6c22f862886bf 0x17e40ec85fc86cb 0xe660fa89cc86df)))) (q (q (q (w 0x147a1cec66f0e5d 0x4f401843ab94e2 0x122209ec2d505ae 0x215450943af81ea) (w 0x117c36143b58bfa 0xf8e0038c0c87af 0x154c270814b10a5 0xcdc043803087cb)) (q (w 0x28121f3c4970932 0x26a21fdc5d717ce 0xcd44fa43fd897a 0x106e3918612881b) (w 0xff60ab84eb07f9 0x22da05dc0bb08ad 0xf342c3441f87de 0x44444c442189be))) (q (q (w 0x206a211c4bb09ca 0xeae25e85790756 0x109a21ec4d51acd 0xc641b044538586) (w 0x21fc4d943618666 0x68c619445588be 0x124e4b187f6891f 0x12563a689630f01)) (q (w 0x16044cb449d8f16 0x125c41a8609099b 0x20d45ed899489b3 0x1b9c24e44f9892e) (w 0x1e4415e85fd0e8e 0x99c22c8d3309f2 0xd3c20c4509833a 0x1b9c4958121110a))))))) (q (q (q (q (q (q (w 0x1d043a386cb0d16 0x1e443c388b90e86 0xd3e121816b04e2 0x12f4557811111ad) (w 0x149e277857901d6 0xda40b888dd06c5 0xc460483cb0782 0x17c2294c2d305a2)) (q (w 0x28542428bd905ba 0x120c38084bf0666 0x160c0bc810b1862 0xd3c29385290c12) (w 0x17441338509087e 0x90c22c84ef033a 0xc2c3c0434f8f06 0xc2e699878b0f0e))) (q (q (w 0x10fa242cb1b0ef9 0x13bc0ce85d104ce 0x1e0a1a7c34f090a 0xc2e121834f0616) (w 0x1df43c88d531171 0xd3e4c98ab51a92 0xc2a242cb331171 0x142612184831a16)) (q (w 0x17c42d283e117b1 0xf721f0c53b0ad2 0x1aec223838f06e2 0xf8400987890c6e) (w 0x10fc04884a90682 0x267c34586610dc6 0x1e4436486d10d96 0xba4034814f023e)))) (q (q (q (w 0x162422c874d0f0e 0x90c2418d0f02d6 0x58c284877d0f0a 0xc2c1a784f51a92) (w 0x1e0c12184590906 0x2d41d983768027 0x2c141bbcd13094e 0xb821d9c92b088e)) (q (w 0x426148828b0212 0xc921f0c2b113b5 0x47c3be84ab043a 0x1d343c3878505d2) (w 0x1a3a174c16b0f06 0x263c3df4325843a 0x1e046808d468953 0xc943be45099266))) (q (q (w 0x1b7c345885f1172 0x1e441f585090dc2 0x17b43c1878b0f0e 0x120c00986110c16) (w 0x35a2009c24308b2 0x22e43be85fd0562 0x1e2c28486df10be 0x120e4028be8864b)) (q (w 0x1c6c54d8bbf1625 0x149e1658a888a13 0x230a294c3a90821 0x147a295c6091322) (w 0xe841c443c5878a 0x1e4229ac5190a3e 0x14f6397885f0c02 0x18ca2a4cb850bf5))))) (q (q (q (q (w 0x1e443be878308ca 0xd402944658f0e 0x24ca029c0910126 0x1304518456192aa) (w 0x43c01845678012 0xefc44f456d8796 0x4e458a4577867e 0x340a2bec9ef180a)) (q (w 0x6a4255458189de 0x185434d80150dce 0x16463aa811f11a2 0x17c22ccc3cf02f1) (w 0x5e22cfc5ef1476 0x543c845a18222 0x16de44d891a8b47 0x5de2f981770be1))) (q (q (w 0x13722e2c62f12c5 0xd643aa42998532 0x1e040b2878286b3 0x24e4643870282cb) (w 0x7fc20345cb8a46 0x288c3018614880f 0x17ae27788048bcf 0x13b419b83cf08a5)) (q (w 0x347c3be4453885e 0x181e3a6877f0f0a 0xe946ad80130551 0x184407a802508fe) (w 0xa7614e8a90874b 0x169c1e18b3517f6 0x17441d28027038e 0x18442f785f101ea)))) (q (q (q (w 0x1a0c0f2877c8c43 0x1e44300874303cb 0x52c00a83d303d2 0x8d409a82268c4b) (w 0x167c27086250b76 0x10bc21d843506a6 0x16bc2d385530786 0x93c0138bd9038e)) (q (w 0x3d42e985d1074a 0x188430885ef0be2 0x89e1d1843e826b 0x28c426e81eb16b1) (w 0x7ae2dc8d190aee 0x16ec260809d0015 0x15bc24d409d95aa 0xa640058339074e))) (q (q (w 0x16e40f58c31044a 0x174c2198a61013a 0x151c41282690ba2 0x174c09a889101d2) (w 0x131c49e409d8c22 0x1e043c1874d0626 0x1164290842f03d7 0x182211ac547134e)) (q (w 0x236401883398222 0x126c1a9ccdd0ade 0x269c4128235087e 0x184404e8a1d0ba2) (w 0x2e3a04ec1350a8e 0x7ac217879105d2 0xfdc22c8521143a 0x17442a389a7104a)))))) (q (q (q (q (q (w 0x181a0f5c1350c22 0x98c1a7823582d6 0x174c04e8d0b0026 0x269c41284590c22) (w 0x9a204ec1350a8e 0x174421985d303d6 0x184422c834f0c22 0x76c5808b8e83d7)) (q (w 0x274448820903be 0x8d20edc1350a8e 0x76c0098b1d1a16 0x269c412861103d6) (w 0xd7a0edc1350a8e 0x5e41048013163a 0x264c304833903be 0x269c04e859703b6))) (q (q (w 0x27609a85470c22 0xce20edc45b0f0d 0x18441af81790ade 0x2622174c99303d7) (w 0x104c57e83a3964e 0x2c4458e82e8874b 0xe2a174c611013a 0xb6622b83c705b2)) (q (w 0xa541a781db0405 0x151407382d9046a 0x174c12782e90a76 0x22442f98b1d1a16) (w 0x184404e8b11026a 0x76c51c83a483b7 0x17cc4c18b110a8a 0x184458e8135013a)))) (q (q (q (w 0x18c46a2877e83b7 0x17f412787490407 0x27442b7826a846b 0x151c3c88cdd0412) (w 0x174421c8269086a 0x76c30885d3026a 0x8d415b877e85d3 0xa54588843905d2)) (q (w 0x17442e9809d0be6 0x10fc2e842358c22 0x35ca174c611046a 0xbc6346874105e2) (w 0x1e0216cc2d902d5 0x2dec4c682d905e2 0x151429082e904ca 0x8d444880e71622))) (q (q (w 0x2742f981350a76 0x1bda16cc6110ba6 0x1e0c1898cb90406 0x148416c84330f02) (w 0x17cc14a8b110a76 0x93c2e88135013a 0xb6611a86110ba6 0xba621f89930f21)) (q (w 0x10cc13281eb0f21 0x27458882d905d2 0x8d430885d10ba6 0x3374104835283d7) (w 0x10ec13485470f22 0x174c09a85d103d6 0x2e3a09ac1db0c22 0x76c09a81eb8bee))))) (q (q (q (q (w 0x276308809d1622 0x4d63c383eb0f05 0x2720edc45b05c5 0xfbc3c3409d89ce) (w 0x1e641f7879a8413 0xb661048784846b 0xb8e2f889a50b3d 0xd7c4fc83cb1245)) (q (w 0x2abc2bc811102f2 0xdc432342e9897a 0xd3e30584f885e3 0x2a1a9c6bf12c5) (w 0x2fe40ef81151732 0x98c556801902fe 0x26c208acd03013a 0xcc41318427021e))) (q (q (w 0x240038aad085e 0x5960b2878a8663 0xaae09882ab05c5 0x1f0a171c57f1915) (w 0xe963fa876112c6 0x1e2a1d3cd0f0ef9 0x30f2263c78913a6 0x1cc449d45778c16)) (q (w 0x99c0ce457f895e 0x128c0888d288b2f 0x3241128aa9093e 0x172c3b24225802a) (w 0x12fc180843d09de 0x168c2aa8c310016 0x102c60d80c70192 0xc3431a40c988ee)))) (q (q (q (w 0x2bfc67544a38b46 0x14112459f80b6 0x128c565859f08ee 0x274064842b0872) (w 0x2743c540c988ee 0x2c9a064c7890192 0x172426a8b25178e 0x2cc4c581f502f2)) (q (w 0x133c5418435151a 0x338a059c4770192 0x167c4d282259552 0x27423b8c7b0202) (w 0x313c21c80c91596 0x8942cf44a38166 0x313c21c809d0202 0x31ec25185f50742))) (q (q (w 0x11dc06480b31596 0xac54889c68167 0x3261e4858719e2 0x652112c33b0ecd) (w 0x3260648cef1502 0x540cac1e7171d 0x13bc2c3c0b30947 0x541d080c90b3f)) (q (w 0x269406445a7813a 0x79c2d385f50b3e 0x167e04e80b3002a 0x16ea2d3c015093d) (w 0x2cc00a81e712e6 0x17d22d7ca910b3e 0x167c2d782dd1286 0x341440a459f813a))))))))) (q (q (q (q (q (q (q (q (w 0x1f343e9809f0f2e 0x540f381308b5f 0x2f1a2e5c09d0166 0xf1c1c546078742) (w 0x79c2cf80070c0e 0x1e0a1c5c0150166 0x2ecc3a1864307d2 0x72e5bd81cb0f0a)) (q (w 0x1b9c3c08a4f19d9 0x2ecc3a2874712d2 0x72c3c8884d0f16 0x274059801503ce) (w 0x6e41fd41cb8966 0x21342d381791342 0x2b320dcc01509da 0x10fc5c7861184c6))) (q (q (w 0x29ac4968b8e8c43 0x16ec0e581b90c42 0x115c0fa8049008e 0x2cc00a81e70716) (w 0x2292023c5cb0b3e 0xec62e40498222 0x79c6808b8e8373 0x307a0e5c0b3002a)) (q (w 0x7bc3d2821319ee 0xe2e3f887f70f6a 0x1e7c62084b51431 0x32cc3ca459f8fd6) (w 0x1e9a2e5c7970f3e 0x18863d487af1966 0x2ae05585cb0426 0x100c20e83f30119)))) (q (q (q (w 0x1b2c33e846d08d2 0x28642db83290d82 0x7c418987430e82 0x1ef451f8c5d0fae) (w 0x2363d6879d0f96 0x167c25a8a170371 0x7a404680ab03d2 0x540f3838b0886)) (q (w 0x27405980470396 0x7a4221808d0c42 0x79c02381cb0716 0x23600a809d0166) (w 0x16ba028c3e900a1 0x1443eb40ab9372 0x1d0c37880ab07d2 0x2346208c3f0372))) (q (q (w 0x540f381e90716 0x11c0e5809d0166 0x1442c084a280a3 0xf4a028c0470166) (w 0x22ec00d805d09a2 0x10cc2c08079100e 0x64402e408d84ca 0x1742e4813080bb)) (q (w 0x540f387170702 0x11c0e5808d04ca 0x2cc65883d30016 0x32202ec051013a) (w 0xe62046c09d0c0e 0xf4c02e808d09aa 0x2cc658801503ce 0x124124405d80a2))))) (q (q (q (q (w 0x16e45488071048e 0x174024c265002a 0x11c059801503ce 0xc1c1cc405d80a2) (w 0x55c00585eb079a 0x6c1e985bb09de 0x144658805d0092 0x2cc00a81e70396)) (q (w 0x24443c04047808e 0xf6c2db40498aaa 0x1e44024878a80a3 0x27c2db87a880bb) (w 0x28fc44d8c5c80e3 0x79c3c8807100ba 0x116404e80b3002a 0x2d0202ec0470396))) (q (q (w 0xcdc21788dd091a 0x1a32038c4ef0662 0x6e43a0808d931a 0x27e3c1878507d2) (w 0x1c43c480490f05 0x1e2c23d82b7013e 0x5404e80b303ce 0x1dfc2c3804700ba)) (q (w 0x11e00a80b303ce 0x2fa408a8c4d0321 0x98c0ab84bf1356 0x11c1088b7b021a) (w 0x79c2c384ef0b46 0x1e42023c0b3002a 0x2dfa024cc75170e 0x1e3c66a872f10be)))) (q (q (q (w 0x11c2d1801503ce 0x239c0e2814880bb 0x32c400c80719496 0x27e2778263155a) (w 0x672055c4531139 0x99c56640b38c2a 0x135401840c98872 0x45663783e2821b)) (q (w 0x1374086802d067e 0x11640ac8790821b 0xa7469484cf0816 0x98c3c780c50222) (w 0x16e40238015159a 0x33fa062ca910982 0x104422c81010206 0x2cb464641b98816))) (q (q (w 0x6e4546831f08ea 0x12fc54880c505c2 0x543c7810d0b72 0x2b3413180470192) (w 0x23a086c05d09de 0x98c06484ef002a 0x4b45cd41b9959a 0x6e4086802f02aa)) (q (w 0x127a086c4ef00ba 0x43400a815517e6 0x31606280308397 0x5c41b383df0c29) (w 0x10420f3c33509c6 0x1cd2194c00b168e 0x1ed20f2c1e903ca 0x794560877d052e)))))) (q (q (q (q (q (w 0x34d44e0880d03d2 0xd342d485210a9e 0x11c3c786150652 0xccc00580150ba2) (w 0x13740a5815102de 0x79c06280ab09be 0x32400a810d0396 0x93c02384ef0ba2)) (q (w 0x43602e8acd04c6 0x72e0f4853d1909 0x11640e58c310e01 0x154c088810b041a) (w 0xd845fd82630f1e 0x5456686150b36 0x17408685d1008e 0x2e0c0ee41cb89de))) (q (q (w 0x1e920eec5dd0f12 0x17e43b187df082e 0x8320f2c72f10be 0x42c0f281dd08b2) (w 0x28c20eec0150296 0x6e40ee84e1022a 0x18542b88bfb0396 0x32402380150f1e)) (q (w 0x17445668263049e 0x4342a9805d09de 0x15cc2b880c4822b 0x174408681150c2a) (w 0x1742778047002a 0x1d340338784818b 0x1e4208ac791021b 0x5408a41b9857a)))) (q (q (q (w 0x5220e5c77d0856 0x5fc0be8567040e 0x45608a877c82fb 0x17406481570395) (w 0x98c038417f818a 0x5f430a407189de 0x1220bec4ef033a 0x10842dc80498212)) (q (w 0x541078201038e 0x35da0dec1bd18aa 0x82c01781e1025a 0x2cec648412d837a) (w 0x177439a86f10ef6 0x2cec3f841bd98aa 0x177439a86f1037a 0xc0402d841308b2))) (q (q (w 0x28c42708553000e 0x315400a820f09be 0x16e42d3804880b7 0x2ef40a4802100b6) (w 0x4b40bd813f025e 0x83c2b3801918aa 0x941e14049802a 0x16e0ba8d5f0292)) (q (w 0x28c42ce831b1ac5 0x15243bf412d89be 0x138c1df85a4827f 0x4240b6813f0aa6) (w 0x5409685b9097e 0x4045d2413f8d7a 0x81409f83a1176a 0x640bd8207177e))))) (q (q (q (q (w 0x2a445938cc6827f 0x2fec18381f48293 0x52426f8a3109c2 0x2efc09f8149804e) (w 0x4fe00c817b040e 0x80a0a4cbbf0291 0x27940ac87490bb6 0x1af409685b90212)) (q (w 0xe9c09f85210292 0x69c5df8015041e 0x5ec1028567040e 0x16c3c880490032) (w 0x1c40be85cd0092 0x11c00a817f0ace 0x10d400c842b09de 0x12602e80c9018a))) (q (q (w 0x12ba02dc6151499 0xc743ff40c5823a 0x2efc205840f1836 0x16e020805a8213) (w 0x2aa096c45b0c99 0x4446ba413f8132 0x12ec21288e48293 0x87c110842282db)) (q (w 0xcf40888d2f1092 0x5b20bac433100e 0x16e4697416d890e 0xcf40b6811102ea) (w 0x5b61328433100e 0x13b419b83e51139 0x227430585e682eb 0x35620bdc4ed1446)))) (q (q (q (w 0x2a420beca9109a2 0x29a4055807380e6 0x182c2e8417f89da 0x5e41e38844837b) (w 0xba419c82d1194e 0x72e25e8579155e 0x11dc541805905e9 0x7ea0eec439008e)) (q (w 0x17ba0f0c5f30902 0x7841528823134e 0x1c6c57e851683cb 0x10e42eb41e7951a) (w 0x16423c840e83f7 0x36406f84aa8403 0x80e352832c81b3 0x81625e86b70755))) (q (q (w 0x2982103c3e910f9 0xf4c1a8421f8c2a 0x1ea434a87548443 0x1e5214bc7d10f92) (w 0xca63dc87530d8e 0x1d8219cc2b30d29 0x2084484433d823e 0xd360dc877c867f)) (q (w 0xcf21a8c45f06a9 0xf6c49984af08be 0xbc0158178867b 0xd9e22d8d1286c3) (w 0x332040c0050101 0x1c0664005800a 0x10e021800a800f 0x2a02ac0550015))))))) (q (q (q (q (q (q (w 0x2f400540c38186 0x2f660586d28017 0x149a066c579128d 0x30c3804381843a) (w 0x15e2bc80568717 0x18a102c5790409 0xfe40b440638012 0xe6600a878682d3)) (q (w 0x15ea1d0c60b0c11 0x130463f43ab821e 0x3ec25543bf897e 0x109457a85f881f7) (w 0xfac1a983fe8787 0x357402243538626 0x183c58e4045813a 0x2ae27680aa87a7))) (q (q (w 0x157408b8645036d 0x296417384af0096 0xf7e45a83db1646 0x1a440d985db0545) (w 0x96c0ff811f0c62 0xf9621c89be87c7 0x1682110c4bd0441 0x30f417443f3878e)) (q (w 0x100e13286d685d3 0x105e6238107000d 0x41e20b81070009 0x84e10982591015) (w 0x109c03b80730879 0x9664a588c480e7 0x21d42d282d718b5 0x139c3078cb50ade)))) (q (q (q (w 0x8f62dc823c882f 0x1086275815709c5 0x108e30783c10a55 0x225a212c2691459) (w 0x3574047443d8872 0xea4593408f89ea 0x115427f8aaa88a7 0x1f2234c45f07de)) (q (w 0x12f44bc446d897e 0x11e627788a288eb 0x1042243c0f1051d 0x128e5d48cf3063e) (w 0x17ec3c1846b12c1 0x12943c7842b023e 0x1d342fb834d013a 0x28dc2fd44bb84d2))) (q (q (w 0xd343b284bb0f16 0x2f2225dc74d0bee 0x1e1403387911a56 0x175c2e98783085e) (w 0x1e42267c4ed0dd2 0x13463a6877d00ce 0x138608f83db0afd 0x243c3c3878b07de)) (q (w 0x133c3c084d1002a 0x1712268c77d0e9a 0x182c3c7852f08be 0x1e2c00a87870baa) (w 0x8ac5ef44f5921e 0x19d43188091127e 0x127437186eb0cba 0x13d4215878308b6))))) (q (q (q (q (w 0x1e1c3c5811f03fe 0x1e040068015121e 0x1d0a048c74d099e 0x1e0445c83db0006) (w 0x1212001c55b099e 0x12943c7842b136a 0x110c001878b013a 0x2443c884bb0e9a)) (q (w 0x1d9469e84d10f0a 0x652001c2690efa 0x65613484a50856 0xcec28481c90a6d) (w 0x1dfc1218b170856 0x31d425e85bb0022 0x154c0018787032a 0x1e1404887910976))) (q (q (w 0x34f43b284cf09a2 0xe134874d0efa 0x1e1c00a8c290f21 0x1e1c00a834d0f1a) (w 0x1ca452940918006 0x656001878d0d0e 0x117423083f50a59 0x170439082130e4a)) (q (w 0x1e243bf899b029a 0x183424b8c3d0a56 0x22e20a6c74d0ade 0x7263c88765133a) (w 0x1df469e8765029a 0x65404880030f1a 0x1e340e4877c829b 0x11841f141958006)))) (q (q (q (w 0x1e2c203849d072e 0x6120e4c74d023e 0x59c0da814b1036 0xe5c4be4167866e) (w 0x59c08d82a31406 0x1b9c31886910392 0x1c9c39489690cee 0xaec15c82b30e4a)) (q (w 0x65408f82db14a6 0x1d940a6878b03fe 0x1e343a6877d1a7a 0x5362ec80910006) (w 0x284c325872714a5 0x1df40a6878500d2 0x244001878d0e9a 0x1e3c22f894080d3))) (q (q (w 0xc3c6809100d2 0x22e43c840698e9a 0x53608081028123 0x59e5a8822f0bf1) (w 0x2f3a0c2c4930f89 0x31d20cac6e110e2 0xf6c47f41b5802a 0xcfc4af41c9979e)) (q (w 0x7fc3c787810427 0x8ac391878e8457 0x13b43c582a38eca 0x1f8215dcc5509de) (w 0x1fbc3de87730392 0x13bc27682bb0fd6 0xaaa0dac1b518aa 0x17120e4c60b008e)))))) (q (q (q (q (q (w 0x34dc3c5874d03fe 0x4c422c87810eca 0x13b430583a1059e 0xaee27781b50aa6) (w 0x1e041ed8a3d0f05 0x1dc406e87c885b7 0x4b206ec7e10f76 0x1f5c53187c70a46)) (q (w 0x13bc06e82db0f72 0xaec510878b1456 0x182c023863d132e 0x3762a98791036a) (w 0x1df40a789451051 0xa15dc7870e9a 0xbb2001c0dd09de 0x1b9c31889331106))) (q (q (w 0x7fc4be870d0e1e 0x4b43c1891d049e 0x12d429183db0c16 0x154c1d082b10eca) (w 0x1e4427780030f12 0x1e2c3c88399036a 0x12a2001c4ed0f02 0x29e400140dd88b6)) (q (w 0x1cd436080dc8007 0x12ac59586e0825b 0x1e2416dc11f036b 0x1d9219fc45f0f16) (w 0x27842c0817f0456 0x117c3c5874d0f12 0x1c8c115433f867e 0x99c0bf833f0ee2)))) (q (q (q (w 0x1e243c58525002a 0x8ae53c87910f1e 0x10cc11581bd0f21 0x722115c00314f2) (w 0x31d40de834f0856 0x25540c241c98006 0x288c52682c512be 0x29e43b187fd0c2a)) (q (w 0x8ac3c480030f16 0x55413441858392 0x137c24c899714ce 0x614115855309ba) (w 0xd1c18f42c58006 0x10440aa83a9002e 0x136c64089971316 0x10420aac4c10856))) (q (q (w 0xcfe215898b08a6 0x40c3c78b790835 0xcfc021860500fe 0x13040aa84e3066e) (w 0x89452682c50b72 0x5411580030aa6 0x210a0aac1c9030a 0x8960d4882b0e6e)) (q (w 0xa8c19b842f0685 0x1e243c58003002e 0x7240c2801518aa 0x17741d2422b8456) (w 0x218c36086e10e6a 0x8ac1f381648547 0x1e242a98c55044a 0x6140e4801502aa))))) (q (q (q (q (w 0x8940b2878882ab 0x31d400a860b18aa 0x21b42e985d7085e 0x2b920aac00302aa) (w 0x239c2dc8245038a 0x292c23c815704c6 0x61613281fa82cb 0x9d44b1804d0cfd)) (q (w 0x197c35886e70126 0x96c006811f07b6 0x315415883a0801b 0x1c3434d897d151e) (w 0xf6c2a981ff001a 0x640b287650f16 0x24e2a98003030a 0xc411c83cb09c5))) (q (q (w 0x182c16a81110ba6 0x2b8437241c58742 0x1d643b0833d0a4a 0xf6c049875b0e96) (w 0x640b280150f16 0xc63a81c5030a 0x3fc17840938aa6 0x111c5478119053e)) (q (w 0x1a2c31885e30892 0x12ac37086eb10e2 0x96c1f7852508be 0x1f0c2ac811f03fe) (w 0x1d4c3dc876b0f76 0x5940e280930f7a 0xc2a981850032 0x31d400a81550f16)))) (q (q (q (w 0x1ad401b81228127 0x19bc37389290892 0x1cbc39c86f10d82 0x1eec3e18b310e6a) (w 0x1ef43db87b90ed6 0x48e29282128233 0x25a422384fd12f9 0x24cc37086e50d16)) (q (w 0xf6c0ff81230fce 0x1de42b08b308247 0x48e0d481230eda 0x48c3e5897b0fdd) (w 0x24b208cc1a90232 0x59421f85b90136 0x26e308847902ae 0x31d400a81190f15))) (q (q (w 0x24c04d8a7903de 0x7142a9800302aa 0x24e63a80030aa6 0x1d343c084e10ef9) (w 0x247c3ac41198f0a 0x247c3ab4123930a 0x48c1f781658f72 0x8d411686850dce)) (q (w 0x165c21f81190b6a 0x138c260814b02c2 0x93c01783cb09aa 0xac408885d302f2) (w 0x16f40de83a10c16 0x3243ab4119802a 0x1b9c4be89630ede 0x257c39b873912d2)))))))) (q (q (q (q (q (q (w 0x1f7411183db0a4a 0x824091c7d70f72 0x46400a8a7903de 0x1e2c0aa8c750126) (w 0x24ca0e4c5530006 0x543c3845f032a 0x10620cac78b18ea 0x85c10a86cb0772)) (q (w 0x26cc23484550e6a 0x1e543dd852503f7 0x24c00a81950f7a 0x1e3c0e4878b18ea) (w 0x55463a80930232 0x6562a980030f16 0x48c104c97b0f8d 0x6543dc82230fba))) (q (q (w 0x24c08c80150392 0xc3c5815518ea 0x8243ee40938aa6 0x5241d041198f72) (w 0x65611f8a588247 0xd8c1858aa50645 0x13040b0817106be 0x13545e183690782)) (q (w 0x174c0bc802f0796 0xe8430584350222 0x24c3c78c75037a 0x5c62a9800302aa) (w 0x5c463a81c50f1d 0x20f20b8c0030aa6 0x6f62a984dd0666 0x28bc26d85cd0685)))) (q (q (q (w 0x1e220e2c5b9049a 0x2e5c5d88591020a 0x1764049856d1a52 0x6441e08aed0f16) (w 0x26d40aa8a7903de 0xfec21a802f02e2 0x16e426081c50322 0x5c0aa8609037a)) (q (w 0x24c2a980030806 0x8e430285d2820b 0xb5416b80311786 0x1e440498003020a) (w 0x41653c85a314f2 0x10ec0fd82550465 0x185451285d103de 0xc3f887a518ae))) (q (q (w 0x24c1a0815514f2 0x1d3a0dec1710bb2 0x1d620e2c79d05b6 0xd5c363852503f6) (w 0x26d40f781c9838a 0xd040aa8a79002a 0x6f40b8878b0126 0x6d43f04209820a)) (q (w 0x6d600a811f06aa 0x24c10482690dd1 0x35c0a14209820a 0x2cec1ec8643007e) (w 0x19bc318897d0892 0x1cbc39d86f112d2 0x7fc2ee87350e6e 0xfbc22f845506e6))))) (q (q (q (q (w 0x31543c38789131a 0x176404986e9049e 0x1e2206bc1710f16 0x1b5c385878703f6) (w 0x7bc04981710682 0x6f400a820901ae 0x31540aa8a79020a 0x35e3b281710bb2)) (q (w 0x4f413180bd1355 0x26d468081c8817b 0x1e2c53c86e903de 0x540b8834102aa) (w 0xc04980d7017a 0x1d3439181b4820b 0x414133878b002a 0x71209ec17101ae))) (q (q (w 0x99c09e879b08be 0xc00a80bd020a 0x35c0b880930f16 0x5543c28a790f22) (w 0x36006870c8007 0xe22049c4c70ec9 0x35e28c851d0792 0x128a082c055081d)) (q (w 0x4f62158427021e 0x102c02c854117ad 0x341c52c4143881e 0x55649a830d094e) (w 0x35a0b8c1cd1935 0x91a06bc009098a 0xa1a03acc4900ea 0x3d407880bb070e)))) (q (q (q (w 0x6d665e85ee8177 0x6f625c82190e21 0x71619686a1062d 0x20642b810f0101) (w 0x10420e4cb170521 0x29620e6c319137e 0x5220fdc44705fe 0x12dc346414989aa)) (q (w 0x13941d584268413 0x102a109c4bd0676 0x2c01342158632 0x13741e58122842f) (w 0x117c1aa87848247 0x8663a680eb132e 0xdac4d985210199 0x1b84438868b088e))) (q (q (w 0x8d422f811f0956 0x3ac4cb80150432 0x1d342bc84bd08f2 0x48c3c780150f0e) (w 0x86627784bd0af2 0x1f743e881d10329 0x2f3c3dd41958352 0x1b2c43886e31266)) (q (w 0x540e8c4190d92 0x12f42bc84dd064e 0x65408c85f703de 0x12f42bc84dd064e) (w 0x17dc0f780150352 0x265c06481230dae 0x243c3c580eb097a 0x864277857904ce)))))) (q (q (q (q (w 0x4bc6af851881d7 0x4be5b087a28247 0x30c05c837d004d 0x1f1a0cac1a30336) (w 0x77c43a41a388b6 0x265a0d4c4e911b6 0x31444cb41df99ba 0x10c403941ef8c12)) (q (w 0x26ca039c4f1066e 0x41c213421999a2 0x12fc2608b908447 0x1ee40338752844b) (w 0x55637381548457 0x47408b8d110c71 0xdec5ec8b6a845b 0x69c0fa84130d3a))) (q (q (w 0x8ce004802b177e 0xdfc19080bb004d 0x2ee063828d153a 0x31c1498c9f0715) (w 0x7d211acb170222 0x444087848b0176 0x17f205dc235162e 0x1bcc03d4235869a)) (q (w 0x8e600a878d0d5e 0x8e410e82cd1a51 0x2ec00480c70056 0x31640e7869c8473) (w 0x130c0fa8bbf0336 0x8e411fc0bb070e 0x8cc01089be8473 0xb422789870826)))) (w 0x16c23f0176 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136905305702511),(2,981874339568910491),(3,981891931754954907),(5,873801142919995547),(6,13614656455245585260569),(7,812112847091835652280317968417),(8,17047027771),(9,1121517817478733993),(10,2089179),(15,216059135631419),(20,220457316237342),(22,8080633282618394402968),(25,7220847336251717979489314869051410),(29,1720444884228071486),(32,1139547609352544425),(33,106663500800149),(34,75264524570030380810575999),(35,139104932937947),(36,136904902926505),(37,7464798278087610916414266827923484),(40,572019281257635899),(41,693329840980671586912967008264),(42,959373384130699413),(43,9408897951061142519966),(45,76775977105069128298438825),(46,136904902926548),(49,8892375586956536889512),(50,93696436745360302324047897),(51,69824827285529),(52,12215189656),(54,1540278906819895327),(56,1121496923871920264),(57,118210990252185),(58,7600914343464887795865),(61,25637666998),(62,968380584794800279),(63,17114521783),(64,7933059328928870850712),(65,1657386792662163501),(67,1071967225521758377),(69,15532572889063620878361),(70,229263878537266),(71,628948804481543224874180722857),(72,25637666871),(73,1080992564704698430),(75,990909029164458135),(76,75264192582696194499223720),(77,5050914274467769438302336189915305),(78,16980582641),(79,1121514516997546136),(83,792315780285699283117016465452),(84,15973531811),(85,136904366022857),(88,990909029164490907),(89,9372081033455854878889),(93,986405429403148447),(94,9408961001455925780649),(95,819750801170038951),(97,873801142920011931),(98,23622975517),(100,136903493230745),(101,9445872497405590020283),(102,140203572158666),(103,76472601789873624123146395),(107,8707921668563799457955),(108,23622819869),(109,193521630388253),(110,12544866943991743733845),(112,126033911165968225795260436),(113,963883583579685063),(117,140204444573865),(118,12684894363),(119,1873589811547062380),(121,118761551593629),(124,1270046982970499095),(125,1720568580225597471),(128,10403119253),(129,9298014799895098245269),(130,8117540287062723543193),(131,119857237680279),(132,8634062633576015929516),(134,117657945759799),(138,139652339515544),(140,623986465153501310516911063122),(141,193520153632793),(144,1585384726779887702),(145,1071985919098396834),(150,14057499958035926966357),(151,623982232805936190179303374902),(152,9445872508402115772602),(153,4746579074049701650113707457028155),(154,14631469139),(158,616559127186155482906608713880),(159,9187523502032635371688),(161,626468692387845065625761702041),(163,1117024664688484534),(164,15571108031),(166,9298014799895098228885),(167,1540281106178695193),(170,8702000573720692741363109489991765),(172,837769594772889692),(173,8781708644858771955875),(178,12987471708173145874518),(179,213880648228971),(180,12544920997089721884692),(181,119861130461267),(182,136903627563161),(184,8855274924975357665372),(186,5050879605194201894842310649634866),(187,9445872496306011209884),(188,14362984606),(189,9408961005855650275529),(190,1049463522244354201),(191,136903627710617),(193,909835989534924979),(194,1121523864859762841),(197,8376907545761727842980801274331195),(199,1071980969417171119),(200,14362984599),(201,1914122208193396844),(202,8670884048183659585691),(203,846779545894019226),(206,140754199969961),(207,614078712491900883347575062676),(209,963886874731700310),(212,9445881516149381341359),(214,23622950944),(215,1441182670104338464),(216,1017931726776098985),(217,1441211807900737568),(218,1153060608600146107),(219,213312839983132),(220,17046167607),(221,15705137349),(222,227054654545955),(223,132506923385002),(226,25390320246295870222934082),(228,873801694353637530),(229,9445881512851248955560),(230,7969952817077162311832),(232,539802308031601507083408261190),(233,9334971342286396809370),(237,572007186159927351),(238,9335174018015067340953),(239,1153061708514386103),(240,1153060608600088764),(242,1153060608600088763),(243,623994324130717185556929380549),(244,139650460467263),(245,12483625087),(246,5152311451789907329214400867582106),(247,77380661366800328511209687),(248,572004987136688190),(250,120960977551519),(252,1333096279047479334),(253,57496047646921996804430357535576883218),(256,986407079945412761),(257,1751943140833026114),(258,1148547111153352890),(259,1860056470931546191),(260,229253677867058),(262,8634067138825112166554),(263,9372081014210508816508),(265,1058464674117869734),(266,990910679573143747),(267,7527145383217088184475),(268,208922913775707),(271,9372081033455855018137),(272,15772172471),(273,8043753311867665350811),(274,124808999461015),(275,4401812786409674590713741585858708),(277,7896107267044569317431),(278,3320756231030870073362),(279,1751970081485447198),(281,579422134933377657742273380511),(282,210023768047743),(283,14095023909999875948577),(284,1117013118406844575),(286,1071965575784620211),(287,1058466323251028127),(289,136903896236219),(296,414379000178745414),(299,1135028616763637933),(300,170982581428279),(309,633898146676441609618545033384),(310,563016481055899684),(313,202317723713613),(323,7158138430403755819156),(331,623987674079257896191242256440),(332,8560307172580884021410),(334,15235014804),(336,1032557449865667722273482096661),(337,103070224362134158690844764),(341,77380587588830132275151034),(342,954863182198333499),(346,544968544220545055),(349,65893172468435096575606834),(353,1044959372793987223),(355,210015244214303),(356,616566079247587108063962054818),(364,14631485523),(366,131957302050973),(367,9187451444438664585364),(369,140203773485214),(371,1891581670068174928),(372,140754603040954),(373,13577312604386650169377),(375,572017631923200022),(376,32342123319908009335046172),(377,11806425144722022850592),(378,1139539913106489500),(382,1468227909583437895),(388,508957341535346761),(392,4169315483214024024092),(394,1540292101295194191),(402,9187559515433605259356),(404,64684910866750845907255368),(407,15772115107),(408,9187446933141247565976),(412,4612095878432830185497),(415,9187500984034565619860),(417,8855482109254881034376),(419,9187559530829721444488),(420,4169378538558824456212),(421,8744747601617900372123),(422,17047142463),(423,1148557009912258747),(424,562999987039297561),(425,4169378541857560666137),(427,70730204047610646264250455),(428,954873082366435352),(429,1067474072463122637),(430,9445818463005819003055),(432,1753263),(434,4612194985665668800585),(435,193520154091551),(439,25636626479),(443,58488181977758225071223978116285423634),(448,1058448729051619482),(453,8633950029289935356063),(457,23622950981),(458,139652608090270),(460,2089050),(461,195719647174733),(462,3121499),(464,1148557009912447166),(465,7527172410313954246838),(467,12215058489),(471,1135028616763637949),(473,3925402124514703855432116935496037710361231378),(474,572007186294095894),(475,14094897809208094875680),(478,945889565199456721862931316802),(479,15234949269),(481,14094330404038524461183),(482,8781708649256885739690),(486,127558517121190),(489,1148554810351870121),(491,68727597654076),(495,571743005287257297219443752036011606614044),(496,842274297670344767),(498,9187455946937571967125),(499,1148548761293234345),(504,188022327418947),(505,14362960063),(507,15906611389),(510,132506923229353),(513,136902688039065),(518,1085498367248294089),(523,1148554810352304311),(527,572007186294161470),(528,1085498365369049257),(529,9408961006406211346619),(530,9445854494549872017560),(542,1153058409979486361),(554,563009333156790346),(562,9371927890723666370668),(566,1022435325195337879),(567,25502392397),(570,15772115127),(577,8560181064094803370134),(579,7010605014608973611157),(581,8154447286008756527282),(583,1058449279075770522),(586,1585377030198665308),(589,17047437526),(590,1585399023652765788),(591,17047404719),(614,140203773485271),(617,9408686257138100986029),(620,1153061708111732923),(624,4169356018910816034841),(636,140754602877115),(650,72241988714110318246510746),(660,995414279200546964),(661,9445881516151394648251),(666,71939757254718455763452074),(668,25502392365),(671,8892402629447102455981),(672,139104127639708),(673,3375225),(677,1071985916682657955),(678,1080994218401947820),(689,4132570630348928827422),(690,4649079464412796272670),(693,132507192090782),(694,13356089495),(699,1148557009912422615),(702,8080547705979137286298),(704,136903627448473),(710,792358097817810361451045961784),(713,911158025127079014373318180892),(715,140754199847065),(716,16040771742),(721,1794174),(725,1153054011597381808),(728,563012082002993225),(731,69825163034683),(777,1711499815500619868),(781,213859441066002),(782,846779546229620799),(783,216058464321554),(785,218257487577106),(787,224855362748446),(789,23690420280),(790,24763924560),(792,3547457),(793,572025879401300023),(796,213310356422684),(797,216059135492124),(799,117661368910023),(800,2804103279580172009500),(801,231453774987314),(802,213860246470686),(804,217708537167902),(809,911158025127079014371506241564),(815,3514649),(817,3186971),(818,155586130198558),(820,8892402618451113877657),(821,3514715),(822,616566683747421940270312759481),(823,3383643),(825,132506923630790),(827,3481897),(828,3186987),(829,3219755),(830,3416379),(833,3449143),(836,3383611),(837,3416411),(838,229254751731762),(843,66524614721561),(846,103366643761311),(847,544997684500004920),(849,3252549),(854,3449161),(855,16644489273),(857,3187019),(858,23623016477),(862,16913113277),(864,3449173),(866,579413671530262612657850040474),(867,414378999977271321),(869,3449175),(871,106397868842558641228316744),(873,13020618931),(874,11806425146921314607145),(878,130857655910566),(883,3514721),(884,136903493492920),(887,544994935116857380),(888,3449189),(889,25703686200),(892,3023211),(893,3416427),(900,3023201),(904,227055728476210),(905,136901613240344),(909,76171182144862936817508547),(918,9298140916629932441796),(926,3137905),(927,100066833662009),(947,130857454584003),(1010,1117012562744901725),(1021,508967237207007273),(1025,8375718130255870181526),(1027,972895730301067417),(1028,1071986469458452675),(1032,215509513912350),(1033,2877989338365145890834),(1035,3137657),(1036,3383607),(1037,140203504746662),(1038,1062978719374139562),(1039,968384434092056726),(1041,1139541013624758459),(1043,1925298),(1046,1603340847549161539),(1047,8154316667325106069658),(1050,140201558532283),(1052,140754468577483),(1054,15168192695),(1061,155585995964444),(1067,118211795820694),(1069,208915598630972),(1070,4464621031974131662896),(1071,3383679),(1073,3416405),(1074,27918278712),(1076,127558516785263),(1077,1153058408234655928),(1078,1121523864994226360),(1080,3416445),(1081,563016480049299512),(1082,140754603090110),(1084,855786745887121558),(1085,210015244656719),(1090,188022327042067),(1091,4612194985665668538409),(1092,1486237360290619461),(1093,3449209),(1095,990910679573176521),(1096,139104396091548),(1097,3416421),(1098,69827109437496),(1104,1148521271623344282),(1109,208915598811228),(1111,71939794188723605458084010),(1112,193521630388256),(1114,3383639),(1116,25636626487),(1119,873798943896707223),(1120,1720477324451766382),(1122,210015244214327),(1125,130857051930663),(1126,8523817022),(1136,9445872496305608679618),(1138,104465886896278),(1140,1139543212782493909),(1141,1153060609002741948),(1142,544985588395606036),(1143,208915598762076),(1145,563016481123303480),(1147,1441182670775517215),(1149,351322555464122401),(1153,208915598762044),(1156,1657386792527667248),(1157,1657386792662171721),(1158,210015244656747),(1159,140204444623032),(1161,1148557009375559900),(1163,11806488197316097802265),(1164,1148557009375559868),(1165,25636626491),(1166,1153058408100200601),(1168,127556637876387),(1169,130855172759715),(1170,4464553466435654320178),(1171,66527702040612),(1175,25637150847),(1176,8560226109437798056007),(1177,193521630543945),(1178,1531274456680013892),(1179,186923084324937),(1182,23623073817),(1184,8120926233),(1190,571987942693027878),(1193,25569517630),(1195,25569517678),(1196,572025879535648860),(1198,208922041360497),(1202,544997683493412920),(1204,3481969),(1212,15168135351),(1214,1657386792527724585),(1215,23576045938027306682605586),(1217,1139543212782231701),(1220,124257901691062),(1221,1121517267924459668),(1222,1917027),(1223,1531274456948449353),(1224,1153061708514156719),(1225,140204444623063),(1227,17114521774),(1231,1148554810352271576),(1233,1319068),(1234,13758865594),(1235,139103053717676),(1238,77380144857964063808143528),(1241,208915598770267),(1246,990910129817362633),(1247,107212853936277),(1249,9335110951675620638893),(1250,132507057873052),(1262,15772180658),(1265,195720318378052),(1268,1062978719843958959),(1273,117659959230615),(1274,1085498367248244934),(1275,71939757146614470708412578),(1278,8892402629444485013660),(1279,130855172694179),(1282,1044953874698936456),(1284,8634067138824910356628),(1288,11275280441),(1289,188022595969046),(1293,9372081033455855141048),(1294,1153058409375260825),(1295,1153058407294894233),(1297,140754200223945),(1298,140754200207561),(1300,72544109439017634902868104),(1301,1153058408100192409),(1305,11437553315291949621270),(1310,409875400551432265),(1312,1657386792661942313),(1313,1441214007192395801),(1314,7932955736791659724953),(1315,193519751372873),(1316,193520154026057),(1318,1153058409375523029),(1320,69826572542025),(1322,69827377725499),(1323,188022327517206),(1324,188022327517254),(1326,216060276678700),(1327,1459212463790161989),(1328,140754200109209),(1330,1720568580225597519),(1332,118210990121110),(1335,27918327870),(1337,1085498367248359625),(1338,1245217),(1343,13577704450542265024620),(1346,990910129816936596),(1347,990910129817329860),(1350,13624737989),(1353,100065961246871),(1354,1148521271623344298),(1356,1711487719396319340),(1357,1071985918628880557),(1358,855786745484386458),(1360,1121526613773295805),(1364,120960977592474),(1367,140754603040958),(1369,10920981429183024775204),(1372,1657386792662163497),(1373,4464553468634811793458),(1375,129758144192687),(1377,1441185969377509405),(1378,66527634800690),(1380,932356736383549611),(1383,1071985917353828522),(1385,1144045709810909342),(1388,1657386792661884969),(1391,1148549312391143611),(1393,4612172441276031369264),(1397,188022595969094),(1398,117658147291287),(1400,1333157302681051177),(1406,130305551278274),(1408,995399983804268701),(1410,193521630486605),(1417,1121517267924459716),(1419,13020651699),(1423,106397868842550944512671776),(1426,130307363242181),(1427,124808261599429),(1431,71939794188740649968591021),(1435,227055258755142),(1437,195721459228708),(1441,1053944575909773375),(1442,1121523865061089433),(1444,1153060609002922204),(1447,208915598762075),(1448,25636626463),(1450,8781713157805590405283),(1452,819753550150434983),(1453,89620667891861),(1454,1148520721666203814),(1457,8560262141533687939208),(1458,8855509136350269907053),(1459,7969952814328316182681),(1463,16107151469),(1464,129205704016054),(1469,12483739699),(1471,25637109887),(1472,1022576859977044976198056820766),(1479,17047175336),(1481,140201558532279),(1483,12483272765),(1486,119310435016898),(1487,119860459299015),(1493,9335124487216131555484),(1494,140202162512055),(1495,1053945129424142495),(1496,9187415407944057520296),(1497,1720507014755827839),(1501,7932955736241568293017),(1503,121510733455532),(1504,9335137999664885350570),(1512,1139532216055341243),(1513,9445881522748665798843),(1514,1148557009375371451),(1515,626468994619286449688080244892),(1516,139101912670395),(1520,1148554810352115913),(1522,1121513418693992617),(1523,136901614297225),(1524,828762948696875158),(1526,17114718423),(1527,17114718366),(1530,229256563884123),(1533,16175194270),(1534,15168192699),(1535,1071980970558120102),(1536,113262516986039),(1538,846779546229661850),(1539,9408668240539762811033),(1545,860287595661549730),(1547,1148547113166758089),(1548,12544767872495180750916),(1549,1053963273782206618),(1552,117659959255191),(1555,193527469187164),(1557,990910679572783257),(1558,15772172475),(1560,1532067),(1562,193530154254428),(1563,14094393438487771439162),(1564,113812272791734),(1566,140754603040983),(1571,106663500800151),(1572,855785096552530095),(1578,138554573144173),(1580,8707921672961711890605),(1583,1531274456545517588),(1584,959373384130732181),(1585,986394983572717723),(1586,8117553791814291906722),(1588,131954818482328),(1589,106664641708181),(1594,139654084771951),(1595,25302122558),(1611,70730278001244872233148578),(1613,208923316428892),(1614,71335294344902343807885467),(1616,1148554810351902895),(1618,1720503712730833002),(1619,8338748072117685993630),(1624,1499299),(1628,195728774103108),(1632,968380583385440407),(1634,14698602670),(1640,15704498285),(1647,208924122628188),(1652,10201538617),(1660,1135039063399309484),(1662,15704399981),(1664,136902687924377),(1671,10201014327),(1674,193521630543951),(1678,130874115864363024458932279),(1681,8781708649257691013290),(1682,1657386792662171695),(1683,23622975519),(1684,70729171052474814881349786),(1691,16108044397),(1694,11274756151),(1695,8855491107655827783786),(1696,954863186761908281),(1697,1121514518205505689),(1699,23623565404),(1701,208922913775708),(1704,28790947932),(1706,100065759715420),(1707,819738703588991061),(1710,1121528812796190873),(1712,1657456615542866028),(1714,127558517121227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e40b084e710d1 0x217c122c0491766 0x7d422c8d4b0e5e 0x1e4421c820f005a) (w 0x5411c8cc5175e 0xac0888d290b72 0x2ec004823f018e 0x541228790805b)) (q (w 0x83422c8cde841f 0xb4107874110e2 0x4445d78d290b72 0x24063802b0472) (w 0x17d2016c23f0176 0x51c1198bd90a8e 0x7d460d837b175e 0x31c0168477008e))) (q (q (w 0xb611f80bb0012 0x1e4205dc05901ed 0xc4448440f796fe 0x51e38386e31162) (w 0x1e7a0fac1ff0ec9 0x1d743ec87e306a2 0x1e4422f8398841b 0x2042033c0670d8e)) (q (w 0x4343be401f803e 0x1c45f28018821b 0x16ec5ac83cc80e3 0x18b4485420f805e) (w 0x30ac2a0423387b6 0x15e44fb42398bd2 0x9160128256847f 0x128212ac6d30499)))) (q (q (q (w 0x62c38142578d3a 0x99e384890a84b7 0x183c13583c11359 0x6240c382f084d7) (w 0x13a42b882c2830f 0x2c5a0c4ca7310ae 0x52455742758306 0x18241f985168293)) (q (w 0x1c66588070853f 0x1ce436086cb02a9 0x156c40841558e6a 0x14bc0ff8ae28587) (w 0x17c416e8176858b 0x15bc0d489ac82ef 0x66406b41a989d2 0x35e23f89a708ee))) (q (q (w 0x11dc5ec80cf032d 0x2042067c47f134e 0xb4c69441978cf6 0x221c3b2402b8056) (w 0xb5630788748333 0x9ae2b7836104d5 0xd1c3018087002d 0xb5e19b860f132e)) (q (w 0x2fa04cc09902f5 0xccc29a80bf83c6 0x15e426f84dd066a 0x2d120bdc015097a) (w 0x96451942db8876 0x6741fe861484b3 0x112202ec26300ba 0x1b04233840101aa))))) (q (q (q (q (w 0xbc63a0868b0e86 0xa82061c0c30519 0x1d0c49a8401061e 0xa8636486cb10c6) (w 0xbfe121805d03d5 0x2bf2185c6151445 0x116c1a94317937e 0x1e2c3a687810f06)) (q (w 0xc8e0668cd08643 0x5ea19ac4e704d5 0x355c3c8417b81d6 0x3344232433d9a02) (w 0xa8452c83270ce6 0x5641f482430f0e 0x1e441fc846b0f0a 0x1e2c297846482b3))) (q (q (w 0x11ac0ac81710486 0x4fc276879107f2 0x566276833d07f2 0x1b040b8c98f0f01) (w 0x2e5a19ec46b0e86 0xd461fc85e10486 0x21c41a8833d0f0d 0x1e521a9c46b0e82)) (q (w 0x8dc25543559172 0x218c36086e10e6a 0x1e442358355131e 0x199405b423786a6) (w 0x9e413b80d503ae 0x10142da83ed0536 0x299446082c707fe 0x7a43bf83530626)))) (q (q (q (w 0x1cd436083f90486 0x1ce4373872f0d12 0x56411b878706a2 0x5643c0846b0f22) (w 0xc4ab8d4a816f 0x75e2358c9a82b3 0x1ce4373830b1869 0x75e23585d903ae)) (q (w 0x8de03082a114ad 0x2ce2ec82630165 0x35401b890d06ed 0x111c224839305f2) (w 0x19bc37381691832 0x1cbc39c86c110be 0x1e2c13888ab0e6a 0xbfc0f5878702d6))) (q (q (w 0x2dc0eb80b30bb2 0x2ce1fc846b0f22 0x90c3bf805d0021 0x17605b83f90bb2) (w 0xcf437382db1a8d 0x1e1206ac46b0e8e 0x1c4c5228247046e 0x5a61f582290e9a)) (q (w 0x1b7c43888ef1701 0x16240b4893d0dc2 0x1dfc10e83eb0166 0x1e4402e878714aa) (w 0x2d4415880b708d6 0x2cc27380d50bfa 0x2dc3c8805d0f0e 0x27e0b6809e80bb)))))) (q (q (q (q (q (w 0x2ec2059cb6f1365 0x1d4c19384ed017a 0xc34365808b14b2 0x1e1c1f586c107fe) (w 0x17439a83db002a 0x48425383d10956 0x22e23587390dce 0x267c1e981a9087d)) (q (w 0x22c3c5860f09ce 0x1b9c25383d100ba 0x22e23583f90e72 0x2de2ee8521082d) (w 0x2dc00a80b30f0d 0x1fc235805d0116 0x135c603408b80ba 0x9943018599143a))) (q (q (w 0x22c30480b782da 0x7ec0c540bd80ba 0xdc3dc87bd0a4a 0x1b9c20084491266) (w 0x1ce436086cb0cde 0xc30987350e5e 0x543c383eb08d6 0x5b402e860f0f16)) (q (w 0x89a06ac77f0116 0x44c05682050ada 0x111c255804d06d6 0x1b0433786e70802) (w 0xfac39a872f0e72 0x326c00d83f906c2 0x543c3846b01aa 0x2f4307816d04ca)))) (q (q (q (w 0x356045840300ba 0x12ac02681130159 0x1ce436086e70802 0x2d942e48a990e6a) (w 0xf1c45f8767097e 0x1d4123815d0796 0x6c06a821d16ba 0x543c383eb08d6)) (q (w 0x2f430780b704ca 0x22c1fc840300ba 0x1d4277809a80eb 0x2dc0b683f90806) (w 0x17405e860f0116 0x1e2c001813280eb 0xba4668890f033a 0xb3c302877f143e))) (q (q (w 0x174045826500ea 0x3344001819880eb 0x1dfc61c8179187a 0xdda045c78b0222) (w 0xdc1c8800309f6 0xffc53f84490d6a 0x25a433786e70802 0x1cbc39c82fb0d82)) (q (w 0x2a6422a87350e6e 0x1e1c1f5846b07f2 0xc8a04dc05d002a 0x4640e8809b0a42) (w 0xb4427c8031078e 0xfe42ec808b04e2 0x543c383eb08d6 0x165c530807500ba))))) (q (q (q (q (w 0x9aa045c78b0222 0x22c273899f0866 0x22e2cb8a6100ba 0x22a04dc52f14fd) (w 0x309a045c05d0c0a 0x2cc056c7390dce 0x17400a878708d6 0xb543c540b78b12)) (q (w 0x22e045805d016e 0xd8426f8b590b75 0x1e140aa8d4a816f 0x10ec03a817b08d6) (w 0x2f602e808b09da 0x267c05e80730131 0xfe404584ed0876 0x183c1a1407380ba))) (q (q (w 0x13b4511842f066e 0x2664b48a7e8117 0x352c151873701ba 0xc2ec846b19a2) (w 0xbcc08f8358817b 0x26c68a83670aca 0x25a4373863107fe 0x1cdc39c873b0d82)) (q (w 0x11ac09780b30e6a 0x176439f83f907d6 0x4b4059409b89f6 0x543c385f70136) (w 0x1cc00b808b1326 0x264c05e805d00ea 0x5c04580150f0e 0xf9a045c05d00e6)))) (q (q (q (w 0xc8204dca230c06 0x26c00a87871326 0x22c03983f900ba 0x352c6a887388117) (w 0x174075807308d6 0x15e425e80b68137 0xd5c019874a8167 0x24f435a80370726)) (q (w 0x10041ff84490242 0x1bc4360866f0dce 0x352c39a872f0e72 0x1e1c1f5846b0166) (w 0x22c03a805d002a 0x832019c09b00e6 0x139c27683290b62 0x1e1c1f5846b0066))) (q (q (w 0x22c03a805d002a 0x26444cb403380e6 0xf444988a58806f 0x38a02ec4a70242) (w 0x3a441740739aca 0x103c20883a90912 0x217c07d4075829a 0x22e39386e70e3a)) (q (w 0x26e1b68463088d 0x21d421083cb1725 0x9f42f840b38ade 0x15d429d83c70a36) (w 0x2de16982d10062 0x2e4c21483a3063d 0x2f624b840f0826 0x2dea06ac4bd0291))))))) (q (q (q (q (q (q (w 0x9a06ec60d17a6 0x102c207831d18c2 0xde4564821681c7 0x6840cd81950062) (w 0x4660a1805481f7 0x2ae2071c21501c5 0x42c015412192d2 0x4e41e2815a8057)) (q (w 0x15e426288270152 0x33e24080ce8153 0x15a430680b70c11 0x22bc0cd89a6816f) (w 0x4b2097c5f5025b 0x186a096c1e50bd2 0x8b40db827b0256 0x4ae2988533023a))) (q (q (w 0xf7425380c508e5 0x50e2628b548267 0x14120a4c5591a49 0x19e4359818d1112) (w 0x46608c840e82ab 0x1e0a071c9a701c5 0x2643a2415b88b6 0x102c1f284128133)) (q (w 0x5c20aec5bb060a 0x17e43a186c108b6 0x1e3c04e80030f0e 0x27c09f41698066) (w 0xc3402e413f89da 0x1b0436586e7126a 0x116c2fc87430e8e 0x27400180170f0a)))) (q (q (q (w 0x1e1202ec0330f1e 0x98c5f4806105de 0x100c276813f00ba 0x8743c383f902d2) (w 0xcc3c7809d0006 0x5a6019878280bb 0x1743c141718f1e 0x209c121834f0f22)) (q (w 0x2c148417b843a 0x145a0c5c4c30a22 0x6565ec88231072 0x1f1c0d183090f71) (w 0x1743c841998fb2 0x1824015859880bb 0x30c402e860b059e 0x11d40bd8243043a))) (q (q (w 0x1d1202ec1710f06 0x11d4668417b8326 0x11d422f81588327 0x351a0d1c7910f0e) (w 0x68c273818508be 0x26cc39c86e700ba 0x126a0d1c7870326 0x1f20d4c05d0856)) (q (w 0x74610e89dd065e 0x34c07c838f1095 0x1b9c17784ab094e 0x1d1c33584470892) (w 0xe52069c3ef0bf2 0x10ac03e8427175e 0x30c42dd84bf08ea 0x34a07cc05d043a))))) (q (q (q (q (w 0x11643c8878704e2 0x3e43c289a70356 0x27402e84750006 0x1c2069c1a30f1e) (w 0x10e408240718192 0x17d413f8246820b 0x10d40658b250b9a 0x16ec2078413050e)) (q (w 0x31a20d5c05d043a 0x27408282a501c6 0x6a410e85bb097e 0x17403880d31862) (w 0x1b120d4c1a30f1e 0x17d4148828d0386 0x1840d581010352 0x1e14069810505de))) (q (q (w 0x11d425f800301f2 0x1e3c04e8c310b76 0x17410e87910346 0x23945d740d38f0e) (w 0x2fb42c185990322 0x17430583a103ca 0xe2c2cc40f9859e 0x104c2e683050c12)) (q (w 0x9940a680751316 0x16ec07c82cf048e 0x1d6069805d043a 0x25a07cc3611a51) (w 0x3e46238aed060a 0x1f41828b128323 0x30c42dd80750322 0x34c167805d043a)))) (q (q (q (w 0xaba03ac21d104e 0x3a4002419181ea 0x9140c888a10216 0x34c02e821d019e) (w 0x209c0d3400580ea 0x3a4083824d03c6 0xb3c10e8a951142 0x1d406982450322)) (q (w 0x134c01840cf800a 0x7941e7802b054a 0x33c30583a1134e 0x17410e8075000a) (w 0x34a2002c0d3059e 0x352a015c21d1892 0x2aa403ac45912a6 0xac41658031019f))) (q (q (w 0x130425f8c630056 0x16ec00a8791005a 0x11c3c7821d00ba 0x10245b1402b800a) (w 0x8ec01882871552 0x318c2768a9d0596 0x7345f3821d005a 0x10d400281090042)) (q (w 0x34e015826500ba 0x10d45f38a051801 0x103a083c02b00ba 0x34c5ad821d0916) (w 0x99421a81090042 0x646002802b00ba 0x64408384f30cd9 0x9940698b5b0822)))))) (q (q (q (q (q (w 0x10d408480210056 0x1e42069c05d000a 0x11c3c78015019e 0x173c4908c62819f) (w 0x1d4207815d0796 0xc406780c10202 0x1e4401682b10596 0x99410e805d002a)) (q (w 0xac00280470f1e 0x4dc25f8c6280eb 0x53419f8aed049a 0x34c015826500ea) (w 0x11c10e805d0b76 0x2efc50440cf800a 0x1d40a680cf153a 0x874023802b04ca))) (q (q (w 0x882002c00500ba 0x1610e800513ba 0x2a6c2be83f7165d 0xe1c616402b977e) (w 0xb84569802b08ae 0xae0168015000a 0xb7a02ec2e315a5 0x14a408240758856)) (q (w 0x21603a80850872 0x1e1416c80670e99 0xe0c41a84a080cf 0xa0c088805d0a3e) (w 0x1461689dd0986 0x2b643b2402b8056 0xa14413405d8f02 0x10d4567402b8056)))) (q (q (q (w 0x1224067c40f0826 0xac01385b91386 0x1c6c244841281a7 0x34c5fe8bab0a7e) (w 0xac0678b01004e 0xeb41cf851a81a7 0x33e06780d3020f 0x16e426180430205)) (q (w 0x152c457851917b2 0x34c2a0848881a7 0x33c0158b01020e 0x26fc080848681a7) (w 0x147c181840b0872 0x33c01585b9162e 0x10c14940d381a6 0x33c069810393ba))) (q (q (w 0xa4a067c02b0a96 0x2c5a069c9dd18c6 0x33c06985b91a46 0x2772067c02b0a96) (w 0xf1c5548c650512 0x66c0168bbf0062 0xe8424d41078342 0xeb41cf85168223)) (q (w 0x1e3a09bc40b0e5a 0x183c304414d8222 0x5342ec81e70936 0x152c08381830632) (w 0x209c58b85b90056 0x33e20a6c0cf0a26 0x41c0cd849b05aa 0x60e067802b0a96))))) (q (q (q (q (w 0x8c24d82d50aa1 0x104c2058439137e 0x152c083819b0306 0x53418080cf0056) (w 0x41c0888827162e 0x446067802b0a96 0x1724105818100d1 0x14304860f0b9a)) (q (w 0x10d421c849b0032 0xdf4091802701e6 0x66c08885171012 0xac2a581070342) (w 0x33c4138b170b72 0xdf407980268033 0xd6a088c5171012 0x35746534123875a))) (q (q (w 0x16454289a703ce 0xc04213813d021e 0x48c01380f30632 0x2c5c00c842b0222) (w 0x66c0d088270b72 0xac002854b019e 0x84580834a8033 0x2542668a1a819f)) (q (w 0x262c1808101084e 0x91204ac42b0816 0x15044e2809508a2 0x2ff414780cf004e) (w 0x142c091850f1542 0x25621580190056 0x316440e83070445 0xa2c14785b9162e)))) (q (q (q (w 0x34c244410f8336 0x66c012832f0502 0x10ac04a810f054a 0x207424440d38056) (w 0x940698a9d162e 0x25408782a50336 0x3162069c02b0856 0x40c2dc8b170606)) (q (w 0x66c069840b1316 0x254197842b0056 0x130c1be8c9c81a7 0x9d2021c04313ba) (w 0x277418d837d0676 0x2ff2081c0d3004e 0x40c087cb170a2a 0x34c01380750086))) (q (q (w 0x25419780190056 0x1dc1e784a08087 0x27a42138201132e 0xc641818301027a) (w 0x10ac07980230986 0x8c005810e8047 0x1419780950086 0x126a005c0190056)) (q (w 0x8e00c800b0af2 0xcbc01181071039 0x8e0158019021e 0x104c20580f107c9) (w 0xc6c0df85508087 0x73c1fb88230086 0x8c287850d051e 0x8e00c802b021e)))))))) (q (q (q (q (q (q (q (w 0x8ac021c90b0f15 0x1e442fc874512d2 0x2e421c82e30ad6 0xac002877d019e) (w 0x8c144800b0aa6 0x1a04ac0190a42 0xb42cc40078216 0x8c0058019000e)) (q (w 0x277418c8095000f 0x102c07283e48017 0x2e011800b0826 0x116424489590b45) (w 0x148400c85530f1e 0x2c5808541075a 0xac01189dd0512 0x1c58080b08017))) (q (q (w 0xa24005851d0606 0x8c01589dd0986 0xb2426e4007985a 0x1a2c3a088b88017) (w 0x182c41182568033 0x107a011c0070486 0xc9c1998199057a 0x1e443c3877d0016)) (q (w 0xac19d800a8057 0x182c04e8243000a 0x8c0d08bfd0017 0x62a011c32f000e) (w 0x15042dd80958b72 0x95a058c32f1046 0x182c411850f079e 0x2a05cc0070486)))) (q (q (q (w 0x2c5c05c8023005e 0x150404a80070162 0xa3a005c32f1046 0x2ffa011c0bf1826) (w 0x15040748023012a 0x1c00581b50026 0x2c5c002832f1046 0xa0c1d0802a8163)) (q (w 0x1394183851f0342 0x8c04a809d0486 0x6d4009854101d2 0xcbc41180070016) (w 0x8e0588b17000a 0x2743c5817b0c01 0xac42a980130a42 0x143c1478adf0f22))) (q (q (w 0x2c0da80e91046 0x16ec00380230a82 0xcbc4118541012a 0x1e042a987fa8017) (w 0x1e2c2f88a61032a 0xeca011c4bd013a 0x1ac17b868b0dce 0x76c3a0874705e2)) (q (w 0x6e42fe841f076a 0x1d94011860b0f22 0x1e0c3c2878b00d2 0x13ec002877d04e2) (w 0x5ac005809d0f0e 0x111a011c0070486 0x663be836b0032 0x35544998d010f01))))) (q (q (q (q (w 0x143a386e70f16 0x12f400c85168057 0x1e4401585f90aa6 0x8c00981b50c16) (w 0x2c04e8787000a 0x66003824302d6 0x64011c15b0f0d 0x8a00cc0070486)) (q (w 0xa62011c0070486 0x58419d82130b92 0x2c630584d8812b 0xaf469e81f505d9) (w 0x1df43a486310f16 0x154c0ca40b9800a 0xa5405c85f9097a 0x2740da85f10026))) (q (q (w 0x6405887910016 0x5845ff40bf800e 0x12f455f855317fa 0x2c04e80b90bf2) (w 0x2c43c88005065e 0x27419282950032 0x6405887910046 0x2ff455f80948047)) (q (w 0x8c2fa8013097a 0x14197800b017e 0x1e0a005c0070032 0x2c3c78033000e) (w 0xf2c0b784e2800f 0x108c4d6890f0b5a 0x15bc3078ca10a56 0x116c015400b89ce)))) (q (q (q (w 0x1df415e85fb0f0e 0x2740038003000a 0x1e0c12180330f1e 0xaf404940138f22) (w 0x143be8791000e 0xcc3c7809d0026 0x13b411340138f06 0x27cc02f85d30baa)) (q (w 0xd2200cc9a304d2 0x172011c3eb08b6 0x1e1420e86cd12d2 0x942015c3eb00c2) (w 0xa742cc405f88b6 0x17c193829909c6 0x29405185cf0f0a 0x1e04011804d0056))) (q (q (w 0x643c58a610036 0x5840bb82a71346 0xc1218787000a 0x30c41b08007013a) (w 0xcc3c7860b069e 0x1d3200cc0130f06 0x1e1c22d83eb0d8e 0x90c002877d0f0a)) (q (w 0xd3c30580190b2e 0x1e0c019878f0026 0x59429182668027 0x663eb87d90f72) (w 0x1e2c3c084e10e99 0x1df4512801907de 0x4c02080c9000a 0x11c3c3809d0006)))))) (q (q (q (q (q (w 0x12d43ad4019800e 0x6e1f7814f0c86 0x64002860b0229 0x6600980c90082) (w 0x1e3a00dc6cb0035 0x64002877d00ce 0x1c02480130192 0x1b9c22f849c8047)) (q (w 0xb5c66889b30e72 0x1c00a87870016 0x293400c878f0192 0xae00984ef0046) (w 0x2934002808f0c29 0x3012026c01309de 0x2140f6898b075e 0x89402483bf188e))) (q (q (w 0x20442b83310b72 0x8c015804d0156 0x32400380050032 0x5fc13440198026) (w 0xd943c540238dd2 0x17e404c878a8057 0x1e4400380030032 0x6400280230093)) (q (w 0x29fc3c540238026 0x17e0bf82d6809b 0x26cc39b8969009a 0x8c1a784f90f1e) (w 0x4c00380030032 0x1e2c4ae8b128047 0x2934382866d10e2 0x4c30a804d10d6)))) (q (q (q (w 0xc2c3c780030032 0x1e1c00a8007008e 0xac3c040238046 0xc02480150f0e) (w 0x3ba015c78f000e 0xc00c878b17ea 0x1263c3878f000e 0x28a40e68459192d)) (q (w 0x940108159002e 0x4243c8821f1862 0x10d42768049002a 0x4c003878f0056) (w 0x10c3c040258032 0x1d144b48d608057 0xc00c87910bf2 0xae41764043800e))) (q (q (w 0x494311864903ee 0x1a448e8105049e 0xa942a6827502ba 0xc9c1958295054e) (w 0x17cc2f780cb00d6 0xfc420e841900da 0x8cc365863108b2 0xfbc3c587070e1e)) (q (w 0x28943c287810056 0x11c3c380430c16 0x1df40018023004a 0x640098007000a) (w 0x9622f878e8047 0x242015c023013a 0x143be8439133e 0x1cbc42f84e70026))))) (q (q (q (q (w 0x2743c7802b0bba 0x14034402b8046 0x1092015c02b0032 0x318c0f64043887a) (w 0xbc10785b9097e 0x127c3348b268093 0x15f45b385bb0d7a 0x2fec04e8b1718c6)) (q (w 0x2c61880490062 0x1734016800709ce 0x6413480130086 0x1164319404d800a) (w 0x173402680630816 0x1e4404e878f09ce 0x8c021877d0016 0x10e00280130032))) (q (q (w 0x124021886d02f1 0xac3c3802d1862 0x139c00c8013000e 0x1600280230016) (w 0x33443c7809d1a6d 0x632002c007000a 0x145c74007832e 0x5419c87868017)) (q (w 0x1dfc15682968027 0x663c78033000a 0xbcc48b83d5003d 0x18c403284af035a) (w 0x1d1c3a486830dce 0x94c08f88b90e86 0x140c0c38500803f 0x29fc2918d3e8047)))) (q (q (q (w 0xadc2ff873d0057 0xac3848494805b 0x10e08e83108057 0x1e3c00c80331a81) (w 0x8e37c80228033 0x315401983650f6d 0x432024c0030f1e 0x3243c88005008a)) (q (w 0x1e3c019878300e2 0x143bf8011013a 0x1cec00d8d1c808b 0x2dec66885e50e6a) (w 0x145cb877f0efa 0x35400a878708be 0x1143078a4d087a 0x6e04e878f09ce))) (q (q (w 0x293400d83d30669 0x11430784e717c2 0x2743c780330f06 0x1e2c22f802a8037) (w 0xc00a87870f1e 0x3402e402b8036 0x1d943c0874d0f16 0x354006c01b0006)) (q (w 0x1cc11f4045830a 0x15e441380a909ba 0x5400284bd06c2 0x614022860b0056) (w 0x172454681368057 0x2a4174823f0c16 0x12f41b08579104e 0xac00a8005001a))))))) (q (q (q (q (q (q (w 0x117c0568c9a801b 0x28ac3c5860b0f1e 0x543c3801b001a 0x1d94521874c801b) (w 0x326c39d8631172e 0x1e2c22f80050036 0x100c512860b0f1e 0x6c00a8787001a)) (q (w 0x120a006c0710016 0x295c030826309de 0x7c43a183270d96 0x1e4415b891b0022) (w 0x343c180050efe 0x98c0ce402b8f0a 0x24f409086e4808b 0x1fec3c084030e9a))) (q (q (w 0x1d9417480030f12 0x1e1c305845b008a 0xcc3c7802b002a 0x6c00287830f16) (w 0x96c55c400d801a 0x1e2a015c7891a6e 0x90421340338036 0x209c41e833b0426)) (q (w 0xb2022c42b097a 0x143bf80450006 0x1c400b83470f22 0xcc006801b02da) (w 0x5e3c1800d00fe 0x27c0b6801b18d1 0x3400b83f9027e 0x4d4023830a801b)))) (q (q (q (w 0x12cc25e8a6f0d1a 0xe9c0f48b7b02ea 0x1df43c880111a86 0x3400d80050efe) (w 0x6c27b805a802f 0x143bf8011002e 0x1e3c3058a22802f 0x2892016c01702d2)) (q (w 0x5e00b802d00be 0xb63c885770005 0x1d42088989063d 0x5c0068005067e) (w 0x2e5c16240338856 0x1df4002877f0566 0x23140164045801a 0x1a4c4b4885f15b2))) (q (q (w 0x6c002877f0d32 0x2b62016c00d0efa 0x1e2469b898d0046 0x1dfc00d878b0006) (w 0x35c6354023800a 0xcc02c854105ea 0x8c25e85bb16e2 0x2b0c14a81dd0f0e)) (q (w 0x1e3c01686d511ee 0x1a43b281ff008a 0x143bf82b31a7a 0x6c3c5800d0efa) (w 0x1d32011c0170f02 0x1e3c02d83a70026 0x8c02084ef0b02 0x1df400d80050efe))))) (q (q (q (q (w 0x182c1554013801a 0x4c00d80050047 0x160400c402d802a 0x3400a80eb005a) (w 0x7c3a640198026 0x1e442c0801b0f16 0x343be8b7b0032 0x12200cc0050efe)) (q (w 0x5c00d80050046 0x5e00a87870026 0x5c61e860b02e1 0x643c5800b0026) (w 0x116401540138036 0x72c0018131131a 0x1d94022878f0c16 0x1e1c3be8d3d05b2))) (q (q (w 0x1dfc00680150f16 0x2c00d8013000a 0x291c095804a8007 0x3243c1845b03e2) (w 0x24cc1f880db095e 0x19f44b486e707b6 0x1d1c03587810d96 0x34043a187410e8a)) (q (w 0x4345bf894d04b2 0x1dfc159800316f6 0x1e1400d878b000a 0x2e006877d0026) (w 0x5e51e80c90f05 0xaec680878107b6 0x2c3c880150f0e 0x1dfc159800316f6)))) (q (q (q (w 0x1e14006877d000a 0x2e00d878b0026 0x1e1400a80170f0d 0x34043c083db0026) (w 0x4e00d878b0006 0xc4c5238533001d 0x324257878305d6 0x1d1c35689690dce)) (q (w 0x4c07b87430e8a 0x343c680878107b6 0x1e2c0018163000a 0x2c006877d0036) (w 0x145a002c78d0007 0x30a005c51901f6 0xc30c400d962e 0x265c50987dc801f))) (q (q (w 0x111a009c0150f0e 0x1f6c1f787f90fca 0x5e00180150f0e 0x2f0200cc1ef053d) (w 0x16ac5d584c311c2 0x3d415481c70382 0x14ec05b8569002a 0x14ec48c860d1692)) (q (w 0x16fc5fa871e8037 0x7c00d878e803f 0x1429080150f0e 0x21c45cb885a803f) (w 0x1e1c3c785bf0e3e 0xc00d878d002a 0xae03984dc8047 0x584450829507ad)))))) (q (q (q (q (q (w 0xac275863f1036 0x2afc06680150f0e 0x8c0a184bd0016 0x32016c01f0ad2) (w 0xccc41a8b9f0d7a 0x103427489f500ae 0x33425e801b002a 0x8c55f85690286)) (q (w 0x212c05a400d803e 0x292423080fd110a 0x111c22681f90026 0x1a2c33b88b50dce) (w 0x1c7c392871d0e4e 0x1de42df83ef04ba 0x1e1c01687dd0f86 0x9c41b5801b002a))) (q (q (w 0x12f401584eb0296 0x3431f881b157e 0x15a4011801f019a 0x5c1ce85e08027) (w 0xa5400987f90fca 0x13ac40d81611142 0x54006802b0c7e 0x2afc066836b0036)) (q (w 0x8c0a184bd0016 0x265c001801f0ad2 0x2e00f8023157e 0x365a8836f0c89) (w 0x1102009c0030fb5 0xc3e040178006 0x7e00187f28037 0x185a011c0030fd9)))) (q (q (q (w 0xc137402b8006 0xce001819e805b 0x932001c0030d5d 0x330440f404180fa) (w 0x57c25f8040808b 0x922020c5b90982 0x3da023c07904c2 0x1362fb8049902e)) (q (w 0x15e50881570005 0x1e4407b83e10bf9 0xc12782d9002a 0x160c5c940159422) (w 0x2fa410e823d01ee 0x107419380610496 0x217c45a80150832 0x10545088003049e))) (q (q (w 0x2eb407b40158a86 0x8742df871d10be 0x1d3403c80470496 0x93c0018a1104be) (w 0x265c63b85be808f 0x16e508800302a6 0xadc02d405d8562 0x1745dd821d0efe)) (q (w 0x284412f874d008e 0x265c3c8405b8006 0xc023815300b6 0x15c00a40479422) (w 0x26f200ac0470f0a 0x12fc5ff404788fe 0x16e17b81c480af 0x2f202ec3eb0135))))) (q (q (q (q (w 0xdfc3c34037806e 0x18e1c3878680bf 0x1e1a032c48d0f0d 0x12443c34067870a) (w 0x1b623d878680d7 0x1e1a038c4770f0d 0x3043c34073818e 0x1f623e878680eb)) (q (w 0x1e1a040cc630f0d 0x110c24d408588ae 0x24622184a0811f 0xf7a049c60d0165) (w 0x171c00240958e0e 0x12bc52480428133 0x10c258409b87b6 0x27630681de8087))) (q (q (w 0x23ca04fcaeb0f09 0x28e3c78cd1004a 0x45c32281b71211 0xf6c458809b018a) (w 0x29623086408137 0x191408b83930956 0x132409481450ce2 0x1b9c38f88930dde)) (q (w 0x7f400285c10e4e 0x34da054c1ff03ee 0x2ae2c48211104e 0xeec223839b0149) (w 0x25f42c7812903fa 0x25a405586ef0b2a 0x1c7c39288930d16 0x16cc00280150b82)))) (q (q (q (w 0x2961ea83990b6a 0x1e0c43a8b9301b9 0x111c012845b0c1a 0xdc404c871f0d16) (w 0x2943c5800b0f12 0x1400a83990762 0x7cc4bf40a58b6a 0xbb434b82b51426)) (q (w 0xa5410d87850eca 0x8a404e80930562 0x37443a88eb0efe 0x2941cc860d17aa) (w 0x1ca4318871d116a 0x24e00280150132 0xe6404982190f1d 0x26438f88710016))) (q (q (w 0x2d2049c005002a 0x1944331861b037a 0x112435a804f06e6 0xe41b38941088e) (w 0x24c3c188ed08b6 0x1c74393868b0dce 0x2c3c480990e3e 0x16d400280150732)) (q (w 0xc3c1b38812809f 0x2a407f80a68127 0x45c0d784ad0892 0x1c9c37385b50b66) (w 0x142e087290c62 0xf6c021885c813b 0x112c021c36d14be 0x16d401f803918be))))))))) (q (q (q (q (q (q (q (w 0x111a01cc68b10c6 0x1a8c01c80930086 0x1a2c2da809d0c92 0x16cc26581290d3e) (w 0x52439386e71126 0x142e0872512d2 0x16c543809e8073 0x116c3c1809b0f02)) (q (w 0x52401c845908ba 0xc344b488b50dce 0x1a7c392871d0e4e 0x1e2c0028cfd0b82) (w 0x1400a83990f12 0x16ea01cc04f014a 0x1c7c01c84bd0422 0xe600280150132))) (q (q (w 0x2bac52485210095 0x30f43c2801901b6 0x25a42bc84bd0732 0x1b9c38e88b50e4a) (w 0x2c3c585c70e4e 0x163200cc005002a 0x12c2c9856503b2 0x25a42fb8aeb0656)) (q (w 0x18c438e88b50e4a 0x3141cc8a490e52 0x45c4b2845907b6 0x171c39386e71162) (w 0x202409c8054807f 0x10b411c840b0a32 0xfc3c28a850b76 0x116c08f87830e9a)))) (q (q (q (w 0xe644b288b108b2 0x1b9c2bc84bd09f6 0x543c585c70e4e 0x2c00c800f000a) (w 0x51c2ab890a8017 0x29240628523001f 0x1c9c44589690dce 0xe641ed85c70e4a)) (q (w 0x2c3c48005002a 0x116448980248033 0x265c3c2403f8732 0x21d44c6835d1576) (w 0xe400280150c1a 0x643c583990016 0x5425383d10146 0xfc1cc800b000a))) (q (q (w 0x5431580190f16 0x3140074019800a 0x260c01b400f87b6 0x1e0c3c288eb11d2) (w 0x263443a89371576 0x3c3c5860d0a8a 0x1b9c4d9878f1492 0x222c431887112d2)) (q (w 0x170c38f87250e4e 0x1e240028039002a 0x6429083990016 0x1c741938b368017) (w 0x305c04c84dd0f0a 0x541cc84bd0af2 0x3e0058781000a 0x1a341f7807f0f09))))) (q (q (q (q (w 0xe41cc800f131a 0x66002801510ca 0x27fc3b3804500d1 0xcdc4cb8585010e) (w 0x23201bc00b0f02 0xfbc2e1871f001e 0xe6400c80370f0a 0x3e01c8005002a)) (q (w 0x1dc1188bef1195 0x10c40be8a6900c2 0xcdc03f877d00d2 0x1c7440c84f10072) (w 0x3c00280150b82 0x38200cc00b0f02 0x221408e846101b2 0x1a9c30f863b006a))) (q (q (w 0x284c1ea83d9065a 0xc54101403595d6 0x3144be8a41036e 0x82457583ef006a) (w 0x52c0fc8ab30282 0xc9c56287891036 0x643c283ef15d6 0x25a433b88b50dce)) (q (w 0x1c7c392871d0e4e 0x13c42e0878b0eca 0x2c3c0800f09d2 0x141cc80150072) (w 0x1e440189788017 0x223a007c21d100e 0x12fc02a4019886e 0x19401840358982)))) (q (q (q (w 0x754003403780d6 0xe603a8084800f 0xb0a01fc0750175 0x130c28b40438aba) (w 0x27f4040404580c6 0xdd2022c075008a 0x13e28385030abe 0x1562f78bd10be1)) (q (w 0x2eca02dc02b0be5 0x18e2e3871d10be 0x17f448d8c371685 0x17d2034c6f300cb) (w 0x21202dc05b1122 0x18c3c8406b8376 0xb7418b40038006 0x1e6080806a80ef))) (q (q (w 0xbd4247802101c5 0xa945ad80e28043 0x103c080802101e2 0x104c54680848043) (w 0x25e203fc0f101ce 0x217c07b4035806a 0x33a42e180878e3a 0x150407881e0811b)) (q (w 0x103c20585ef00ee 0x72203bc0170056 0xa049c101137e 0x2944011400392f2) (w 0xc011c01b003e 0x70c0498411164e 0x1e445ec805503ca 0x12044d380170056)))))) (q (q (q (q (q (w 0x1dfa001c07708fe 0x14600d801f00a2 0x1dc22c8003011a 0x21e45d940038f22) (w 0x25c3c885fd0562 0x794001840b0142 0x217c01580cb0826 0xe00a85c30e3a)) (q (w 0x17f40e1821d0c39 0x269c1fb885f00c6 0x542e180030e3a 0x1e4402a81e50046) (w 0x5403440038056 0x2b3c0c781a480ab 0x233444a81e90aa6 0x12a031c791002a))) (q (q (w 0x16dc4b486e708ba 0xf6c20f87450e8e 0x4c3bf82b71236 0xc04031801b003e) (w 0x104c18f8b270012 0x1504068807f01e2 0x17bc4d281cf0a42 0xac3c8813103c2)) (q (w 0x15401140098006 0x154c25e8baa8027 0x14400a86f30bf2 0x120400981e10382) (w 0xc0048459134e 0x5a001c7910056 0x1ac209840b00b2 0x1ac205400980ea)))) (q (q (q (w 0x2332009c0170202 0x544271401b869a 0x4c01a801a803f 0xcc275801e8027) (w 0x2e742cc89231842 0x2f5c07680730102 0x103c209801700d6 0x24448805b0026)) (q (w 0x143c8808f0006 0x114039856a8013 0x5e02f80850027 0x7e261837d0a2d) (w 0x17d45ec808f002d 0xe00180090a76 0x2bc22483ef0f09 0xac400d821d051a))) (q (q (w 0x1bcc38f85fd0d16 0xa9422c80150b86 0x140018071134e 0xe00280490f22) (w 0xac41a6804112f1 0x260018037119a 0x12011c34513c5 0x8a004c7910012)) (q (w 0x18e402984af0366 0x59c08d811f0ca2 0x8e52487890e9a 0x2ebc694802f0121) (w 0xbe10e82930276 0x1c7c44983f90045 0x217c39486310dce 0x170c393865f0e3a))))) (q (q (q (q (w 0x117458f4023802a 0x24344a0811f0d72 0x8c3de875302ce 0xbc08580910762) (w 0x17f4158801b12f2 0x1c74393885f0dce 0x2600a80090b86 0x17f4158800f0469)) (q (w 0x1bcc0018009085a 0x12ba004c005002a 0x5bc2d483d114ea 0x934123802d02e6) (w 0x7c58b801b03a2 0xac42a9812f17b2 0x217c37385fd0bf2 0xc2e1871d0e4e))) (q (q (w 0x240f2802b0a76 0x17b4096400f802a 0x50c2fe81190562 0x225438e855310be) (w 0x3c21681e50b82 0xac29d8003002a 0x1e44002800903ca 0x2f62001c0050092)) (q (w 0xac29d85f5002e 0x1d3a004c07103ca 0x44c08f805b007e 0x4cc1c681ad17b2) (w 0x22e400686b90db2 0x157c03883f90bb2 0xd042fc8ca50aaa 0x1b9c38e885f0006)))) (q (q (q (w 0x3600a85c30e4e 0x1c402d80750519 0x4045ad80f8801f 0xa9c18e80190826) (w 0x24038800f17b2 0x2f6402c805a801f 0x6621b8019081e 0x3410e892f001d)) (q (w 0x542e1871d10be 0x103a006c0030012 0x342148a8700f2 0xc03880090032) (w 0x2a4c0e94009811e 0x62442b8669097e 0x215a006c0471766 0x25e4145813b08da))) (q (q (w 0x11c5ec800d043a 0x4b400c8020801b 0x17e41588553001a 0x11c5ec84290bfa) (w 0x5437980030012 0x170c0438791000a 0xe0058005002a 0x1a004c3370db9)) (q (w 0xec5a88083024e 0x31d4493850310f6 0x1e444c6878b0f12 0x1c944b4871f0df6) (w 0x9c42e1871d10be 0x1e42003cd37002a 0x1e003881700ca 0x12006c0030f05))))))) (q (q (q (q (q (w 0x2c1431c4007800e 0xbf4416400f8d6a 0x162c47d84ae8033 0x2974258401f8a62) (w 0x162c693804311f6 0xef2010c5330a62 0xfa452c80950032 0x3c3558785003a)) (q (w 0x17f416086450c4e 0x224c445855d0ab6 0x1c7c35a871d116a 0x662df87270dce) (w 0x156c00c8533003d 0x16fc39386e70aba 0x2457887648033 0x740a387810362))) (q (q (w 0x17f41608645001e 0x156c2a984bd0d6a 0x1c9433b888b0aba 0x842df87270dce) (w 0x1c9c373855d0ab6 0x1ec00a80190b7e 0x343c580070f22 0x261ea82e6800f)) (q (w 0x1ad416082bf0ca5 0x9cc39386e70bfe 0x242df872512d2 0x1e2c3c885bf1116) (w 0x1440b8007001a 0x91c210802c800f 0x295c52c8061064e 0x2638e88b50f0a)))) (q (q (q (w 0x295c492803d00dd 0x12d411480890f0a 0x87449287aa801f 0x5400780090422) (w 0x154c2af80290cb2 0x17e41b78b510562 0x22d400384b50bfa 0x2638e885f1236)) (q (w 0xdbc5a882070ac5 0x243eb885f0bf2 0x2638e80070b12 0x10402b83c304a9) (w 0xac42a9803702be 0x217c00485fd0bf2 0x16fc006801b0e3a 0x116c49b86ce8013))) (q (q (w 0x1c9c373871f10c6 0x157c35c800d00ba 0x1a2c003858902ce 0x1c7442f85f90e3e) (w 0xfac22d8b80801b 0x1624001800d0f96 0x217c0048b51000e 0x143c885bf0e3a)) (q (w 0x3600d87908013 0x9c033807d0071 0xa44166819b0062 0xe0410e8bd9051a) (w 0x3c0368016801f 0x34026853b0026 0x143c880070012 0x1c740458b80801b))))) (q (q (q (q (w 0x16243c1845b07d6 0x2400a85c309f6 0x1e44001800d000e 0x2252001c00b000a) (w 0xb941db40078abe 0x2d3c439836f0ac6 0x1e3c01288950bfa 0x1c9c373871f10e2)) (q (w 0x170438e885f16a2 0x64c3c740098006 0xafc0aa400d8006 0x32e400385fd045e) (w 0x2d4437d88930f12 0x11c431c871d10be 0x21c429c846f11e6 0xc3c785c10e3e))) (q (q (w 0x1c0a0826c800f 0xc3b2878f0f12 0x2e3c004800d08ea 0x141a003c7910022) (w 0x49c388804f088a 0x190435980010252 0x240c1cd80df0c72 0x26346688d4b1676)) (q (w 0x1c0b183fd0f12 0x224c43886fb0a72 0x1e3c2e0871f0e3a 0x6001878b0f22) (w 0x2e5c48684750f11 0x1c74438885f0bbe 0x429785c10e3e 0x1ec00187910f1e)))) (w 0x2c2e0871d10be 0x28015000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2264998 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1190,(R (R Z2140 u44 44) u58 58),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R Z521 u67 67),Z1460,Z2374,Z3574⟩,⟨(R Z709 u47 47),(R u65 Z1670 65),(R Z2721 u61 61),Z3825⟩,⟨Z1003,Z1889,Z2847,(R (R Z4051 u26 26) u90 90)⟩⟩,⟨⟨(R u70 Z277 70),(R u121 Z1258 121),(R u111 Z2201 111),Z3320⟩,⟨Z569,(R u32 Z1497 32),(R (R u111 Z2432 111) u112 112),Z3632⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1743 u66 66) u114 114),Z2753,Z3860⟩,⟨Z1045,(R u70 Z1941 70),Z2900,Z4074⟩⟩,⟨⟨(R u65 Z396 65),Z1362,(R Z2274 u112 112),Z3378⟩,⟨Z616,(R u32 Z1544 32),(R u121 (R u115 Z2529 115) 121),Z3710⟩,⟨(R u50 Z849 50),Z1799,Z2787,Z3882⟩,⟨(R u70 Z1091 70),(R u111 (R u71 Z1993 71) 111),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4110⟩⟩,⟨⟨Z474,Z1409,(R u48 Z2333 48),Z3439⟩,⟨Z656,(R Z1585 u96 96),(R (R u115 Z2644 115) u123 123),Z3759⟩,⟨(R Z945 u67 67),Z1846,Z2821,Z4030⟩,⟨(R u71 Z1146 71),Z2049,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1210 u72 72) u96 96),Z2161,(R (R Z3259 u123 123) u125 125)⟩,⟨Z527,Z1471,(R Z2379 u112 112),Z3589⟩,⟨(R u71 Z726 71),(R u65 Z1685 65),(R Z2726 u61 61),Z3829⟩,⟨Z1019,(R Z1900 u69 69),Z2859,(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1322,Z2251,Z3331⟩,⟨Z577,(R (R Z1528 u90 90) u96 96),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3645⟩,⟨(R u1 Z800 1),Z1748,(R u50 Z2758 50),Z3864⟩,⟨(R Z1055 u69 69),(R u70 Z1949 70),Z2908,Z4079⟩⟩,⟨⟨(R u65 Z411 65),(R Z1372 u123 123),(R (R Z2299 u47 47) u61 61),Z3385⟩,⟨Z625,Z1553,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3718⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z1824 u44 44) u52 52),(R Z2800 u114 114),Z3886⟩,⟨(R u70 Z1099 70),(R u71 Z2000 71),Z3095,Z4114⟩⟩,⟨⟨Z484,(R (R Z1422 u90 90) u96 96),(R u48 Z2340 48),Z3446⟩,⟨(R u70 Z668 70),(R u32 Z1599 32),(R u115 Z2679 115),Z3763⟩,⟨(R Z976 u52 52),Z1851,Z2834,Z4034⟩,⟨(R u71 Z1153 71),(R u57 Z2067 57),Z3198,Z4139⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1216,(R (R Z2167 u105 105) u122 122),Z3301⟩,⟨(R Z552 u44 44),(R Z1479 u125 125),(R u111 Z2421 111),Z3613⟩,⟨(R u111 (R u71 Z732 71) 111),(R u50 Z1705 50),Z2733,Z3833⟩,⟨Z1031,(R u6 Z1912 6),(R (R Z2881 u52 52) u64 64),(R (R Z4062 u26 26) u90 90)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1346 u59 59),Z2258,Z3339⟩,⟨Z590,Z1534,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3658⟩,⟨(R u65 Z826 65),Z1774,(R u50 Z2765 50),Z3874⟩,⟨(R u6 Z1071 6),Z1958,(R u57 Z2926 57),Z4087⟩⟩,⟨⟨(R Z443 u2 2),(R u32 Z1380 32),(R u111 Z2306 111),Z3412⟩,⟨Z633,Z1575,(R u115 Z2623 115),Z3724⟩,⟨(R u115 Z928 115),Z1828,(R Z2805 u114 114),Z4018⟩,⟨Z1105,Z2011,(R (R Z3099 u122 122) u123 123),Z4121⟩⟩,⟨⟨Z503,Z1428,(R u48 Z2345 48),Z3488⟩,⟨(R u70 Z676 70),(R (R u32 Z1611 32) u64 64),(R u115 Z2683 115),Z3778⟩,⟨Z985,Z1866,(R u115 Z2838 115),Z4039⟩,⟨Z1163,(R u57 Z2078 57),(R (R Z3206 u122 122) u125 125),Z4161⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z1234 57),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3316 u96 96) u112 112)⟩,⟨Z561,(R u32 Z1484 32),(R u111 Z2427 111),Z3617⟩,⟨(R u32 Z751 32),Z1721,(R Z2748 u125 125),Z3841⟩,⟨Z1037,(R u6 Z1923 6),Z2890,Z4067⟩⟩,⟨⟨(R u1 Z376 1),Z1353,Z2265,Z3372⟩,⟨Z609,(R u32 Z1539 32),(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨(R u65 Z835 65),(R u115 Z1784 115),(R u50 Z2771 50),Z3878⟩,⟨(R u6 Z1077 6),(R u7 Z1971 7),(R u121 Z2943 121),Z4103⟩⟩,⟨⟨Z460,Z1384,Z2329,Z3427⟩,⟨(R u6 Z647 6),(R Z1581 u96 96),(R u115 Z2630 115),Z3742⟩,⟨Z935,Z1834,Z2810,Z4023⟩,⟨(R u7 Z1130 7),(R u48 Z2025 48),Z3158,Z4128⟩⟩,⟨⟨Z510,(R Z1451 u61 61),Z2362,Z3517⟩,⟨(R u7 Z691 7),(R u1 Z1647 1),(R Z2699 u114 114),Z3801⟩,⟨Z999,Z1881,(R u115 Z2843 115),Z4046⟩,⟨(R u32 Z1174 32),Z2117,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1193,(R (R Z2141 u44 44) u58 58),(R u111 Z3245 111)⟩,⟨(R Z522 u67 67),Z1465,(R Z2376 u112 112),Z3575⟩,⟨(R u71 Z714 71),(R u65 Z1673 65),(R Z2722 u61 61),Z3826⟩,⟨Z1004,Z1890,(R u115 Z2849 115),(R (R Z4052 u26 26) u90 90)⟩⟩,⟨⟨(R u70 Z278 70),(R u121 Z1260 121),(R u111 Z2203 111),Z3321⟩,⟨Z574,(R Z1506 u26 26),(R (R u111 Z2433 111) u112 112),Z3635⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1744 u66 66) u114 114),(R u50 Z2754 50),Z3861⟩,⟨Z1048,(R u70 Z1944 70),Z2903,Z4075⟩⟩,⟨⟨(R u65 Z399 65),Z1365,Z2276,Z3380⟩,⟨Z618,Z1547,(R u121 Z2531 121),Z3712⟩,⟨(R u50 Z858 50),Z1800,Z2788,Z3883⟩,⟨(R u70 Z1093 70),(R u71 Z1994 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4111⟩⟩,⟨⟨Z477,Z1410,Z2334,Z3441⟩,⟨(R u70 Z661 70),(R u32 Z1589 32),(R (R u115 Z2645 115) u123 123),Z3760⟩,⟨Z951,Z1848,(R Z2829 u51 51),Z4031⟩,⟨(R u71 Z1148 71),(R (R Z2059 u72 72) u112 112),(R (R Z3182 u61 61) u64 64),Z4136⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1213 u72 72) u96 96),(R (R Z2164 u105 105) u122 122),Z3291⟩,⟨Z528,(R Z1476 u125 125),(R Z2381 u112 112),Z3591⟩,⟨(R u111 (R u71 Z727 71) 111),(R Z1687 u105 105),Z2727,Z3830⟩,⟨Z1022,(R Z1901 u69 69),Z2862,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z311 71),Z1339,Z2252,Z3333⟩,⟨Z578,(R (R Z1529 u90 90) u96 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3651⟩,⟨(R u1 Z804 1),Z1751,(R u50 Z2759 50),Z3866⟩,⟨Z1057,(R u70 Z1950 70),Z2909,Z4080⟩⟩,⟨⟨(R Z417 u105 105),(R Z1373 u123 123),(R Z2301 u61 61),Z3386⟩,⟨(R Z627 u69 69),Z1571,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3719⟩,⟨Z898,(R (R Z1825 u44 44) u52 52),(R Z2801 u114 114),Z4015⟩,⟨(R u70 Z1100 70),(R u111 (R u71 Z2002 71) 111),Z3096,Z4118⟩⟩,⟨⟨Z490,(R (R Z1423 u90 90) u96 96),(R u48 Z2341 48),Z3452⟩,⟨(R u70 Z670 70),(R u32 Z1604 32),(R u115 Z2680 115),Z3764⟩,⟨(R Z977 u52 52),Z1852,Z2835,Z4036⟩,⟨(R u71 Z1155 71),(R u57 Z2070 57),Z3199,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z1229 57),(R (R Z2168 u105 105) u122 122),(R (R Z3313 u96 96) u112 112)⟩,⟨(R Z553 u44 44),(R Z1480 u125 125),(R u111 Z2422 111),Z3614⟩,⟨Z739,(R u50 Z1707 50),Z2736,Z3835⟩,⟨Z1032,(R u6 Z1918 6),(R (R Z2884 u52 52) u64 64),Z4063⟩⟩,⟨⟨Z368,(R Z1347 u59 59),Z2259,Z3341⟩,⟨Z599,(R u32 Z1535 32),Z2488,Z3661⟩,⟨(R u65 Z830 65),(R u115 Z1775 115),(R u50 Z2766 50),Z3875⟩,⟨(R u6 Z1073 6),(R u7 Z1962 7),(R u57 Z2927 57),Z4088⟩⟩,⟨⟨(R (R Z446 u2 2) u26 26),(R u32 Z1381 32),Z2311,Z3415⟩,⟨(R u6 Z635 6),Z1576,(R u115 Z2624 115),Z3733⟩,⟨Z929,Z1830,Z2806,Z4020⟩,⟨Z1110,(R u48 Z2016 48),(R (R Z3100 u122 122) u123 123),Z4122⟩⟩,⟨⟨Z504,Z1434,Z2354,Z3495⟩,⟨(R u70 Z677 70),(R (R u32 Z1612 32) u64 64),Z2690,Z3780⟩,⟨Z986,Z1869,(R u115 Z2839 115),Z4043⟩,⟨(R u32 Z1168 32),(R u57 Z2080 57),(R (R Z3207 u122 122) u125 125),Z4162⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z1235 57),(R (R Z2192 u44 44) u47 47),Z3317⟩,⟨Z562,(R u32 Z1485 32),(R (R u111 Z2429 111) u112 112),Z3618⟩,⟨(R u48 Z752 48),Z1724,(R Z2750 u125 125),Z3854⟩,⟨Z1039,(R u6 Z1925 6),Z2893,Z4068⟩⟩,⟨⟨(R u1 Z379 1),Z1354,Z2269,Z3373⟩,⟨Z610,(R u32 Z1540 32),(R u57 Z2505 57),Z3691⟩,⟨(R u65 Z837 65),(R u115 Z1786 115),Z2781,Z3879⟩,⟨Z1079,(R u7 Z1974 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4104⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u32 Z1392 32),(R u48 Z2330 48),Z3432⟩,⟨(R u6 Z648 6),(R Z1582 u96 96),(R u115 Z2636 115),Z3749⟩,⟨(R u115 Z937 115),Z1836,Z2814,Z4027⟩,⟨(R u71 Z1139 71),(R u48 Z2028 48),Z3178,Z4129⟩⟩,⟨⟨Z513,(R Z1454 u61 61),Z2363,Z3519⟩,⟨(R u7 Z694 7),(R u1 Z1653 1),Z2700,Z3803⟩,⟨Z1000,Z1883,(R u115 Z2844 115),Z4047⟩,⟨Z1176,Z2122,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1196,(R (R Z2143 u44 44) u58 58),(R u111 Z3247 111)⟩,⟨(R Z525 u67 67),Z1466,(R Z2377 u112 112),Z3578⟩,⟨(R u111 (R u71 Z721 71) 111),(R u65 Z1676 65),(R Z2724 u61 61),Z3827⟩,⟨Z1009,Z1892,(R u115 Z2850 115),(R (R Z4053 u26 26) u90 90)⟩⟩,⟨⟨(R u70 Z279 70),(R u121 Z1261 121),(R u111 Z2214 111),Z3327⟩,⟨Z575,Z1516,(R u48 Z2450 48),Z3642⟩,⟨Z792,(R (R Z1745 u66 66) u114 114),Z2755,Z3862⟩,⟨(R Z1051 u69 69),(R u70 Z1946 70),Z2906,Z4076⟩⟩,⟨⟨(R u65 Z402 65),(R Z1370 u123 123),Z2281,Z3382⟩,⟨Z619,Z1549,(R u121 Z2532 121),Z3713⟩,⟨(R (R Z866 u2 2) u26 26),Z1812,Z2793,Z3884⟩,⟨(R u70 Z1095 70),(R u71 Z1997 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4112⟩⟩,⟨⟨Z480,Z1411,Z2335,Z3443⟩,⟨(R u70 Z664 70),(R u32 Z1590 32),(R (R u115 Z2646 115) u123 123),Z3761⟩,⟨Z957,Z1849,(R Z2832 u51 51),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u71 Z1150 71),(R (R Z2061 u72 72) u112 112),(R (R Z3183 u58 58) u61 61),Z4137⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1214 u72 72) u96 96),(R Z2165 u105 105),Z3292⟩,⟨(R Z549 u44 44),(R Z1477 u125 125),(R u111 Z2419 111),Z3596⟩,⟨(R u71 Z729 71),Z1693,Z2729,Z3831⟩,⟨(R Z1025 u5 5),Z1905,Z2863,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1344 u59 59),Z2253,Z3335⟩,⟨Z579,(R (R Z1530 u90 90) u96 96),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3654⟩,⟨Z814,(R (R Z1769 u3 3) u51 51),(R u50 Z2760 50),Z3868⟩,⟨(R u6 Z1067 6),(R u70 Z1951 70),Z2910,Z4085⟩⟩,⟨⟨Z421,(R Z1374 u123 123),(R (R Z2302 u47 47) u61 61),Z3388⟩,⟨(R Z628 u69 69),Z1572,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3721⟩,⟨Z900,Z1826,(R Z2802 u114 114),(R (R Z4016 u26 26) u90 90)⟩,⟨(R u70 Z1102 70),(R u71 Z2003 71),Z3097,Z4119⟩⟩,⟨⟨Z493,(R (R Z1424 u90 90) u96 96),(R u48 Z2342 48),Z3467⟩,⟨(R u70 Z673 70),(R (R u32 Z1609 32) u64 64),(R u115 Z2681 115),Z3775⟩,⟨Z979,Z1860,Z2836,Z4037⟩,⟨(R u71 Z1156 71),(R u57 Z2074 57),Z3200,Z4159⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z1231 57),Z2170,(R (R Z3314 u96 96) u112 112)⟩,⟨Z556,Z1481,(R u111 Z2424 111),Z3615⟩,⟨(R u48 Z746 48),(R u50 Z1710 50),Z2739,Z3837⟩,⟨Z1034,(R u6 Z1920 6),(R (R Z2885 u52 52) u64 64),Z4065⟩⟩,⟨⟨(R u1 Z370 1),Z1350,Z2263,Z3352⟩,⟨(R Z601 u5 5),(R u32 Z1537 32),(R u57 (R u50 Z2493 50) 57),Z3665⟩,⟨(R u65 Z832 65),(R u115 Z1778 115),Z2768,Z3876⟩,⟨(R u6 Z1074 6),(R u7 Z1965 7),(R u57 Z2928 57),Z4089⟩⟩,⟨⟨Z451,(R u32 Z1382 32),(R u111 Z2317 111),Z3420⟩,⟨(R u6 Z638 6),Z1578,(R u115 Z2626 115),Z3735⟩,⟨(R u115 Z931 115),Z1832,Z2808,Z4021⟩,⟨(R u7 Z1124 7),(R u48 Z2019 48),(R (R Z3101 u122 122) u123 123),Z4123⟩⟩,⟨⟨Z506,Z1445,Z2360,Z3510⟩,⟨(R u70 Z679 70),(R (R u32 Z1613 32) u64 64),Z2691,Z3782⟩,⟨Z988,(R Z1874 u5 5),Z2840,Z4044⟩,⟨Z1170,(R u57 Z2081 57),(R (R Z3209 u122 122) u125 125),Z4163⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z1255 121),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3318⟩,⟨Z563,Z1490,(R (R u111 Z2430 111) u112 112),Z3619⟩,⟨(R u48 (R u32 Z755 32) 48),Z1730,(R Z2751 u125 125),Z3858⟩,⟨Z1041,(R u70 Z1938 70),Z2895,Z4072⟩⟩,⟨⟨(R u1 Z382 1),Z1359,(R Z2270 u112 112),Z3375⟩,⟨Z612,(R u32 Z1541 32),(R u121 (R u115 Z2525 115) 121),Z3707⟩,⟨Z840,(R u115 Z1789 115),Z2782,Z3880⟩,⟨(R u70 Z1086 70),(R u7 Z1977 7),Z3052,Z4108⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R u32 Z1393 32),(R u48 Z2331 48),Z3434⟩,⟨(R u6 Z651 6),(R Z1583 u96 96),(R (R u115 Z2641 115) u123 123),Z3756⟩,⟨(R u115 Z939 115),Z1837,Z2815,Z4028⟩,⟨(R u71 Z1142 71),(R Z2034 u8 8),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4130⟩⟩,⟨⟨Z516,Z1456,Z2365,Z3531⟩,⟨(R u7 Z697 7),(R u1 Z1656 1),Z2703,Z3823⟩,⟨Z1001,Z1884,(R u115 Z2845 115),(R (R Z4048 u26 26) u90 90)⟩,⟨(R u32 Z1178 32),Z2135,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1202,Z2154,(R u111 Z3257 111)⟩,⟨(R Z526 u67 67),Z1468,(R Z2378 u112 112),Z3579⟩,⟨(R u71 Z723 71),(R u65 Z1679 65),(R Z2725 u61 61),Z3828⟩,⟨Z1013,Z1895,Z2856,(R (R Z4054 u26 26) u90 90)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1263 u90 90),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨Z576,Z1517,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3644⟩,⟨(R u1 Z798 1),Z1746,Z2757,Z3863⟩,⟨(R Z1053 u69 69),(R u70 Z1947 70),Z2907,Z4078⟩⟩,⟨⟨(R u65 Z405 65),(R Z1371 u123 123),(R (R Z2297 u47 47) u61 61),Z3384⟩,⟨Z622,Z1550,(R u50 Z2560 50),Z3716⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R (R Z1820 u44 44) u52 52),Z2794,Z3885⟩,⟨(R u70 Z1097 70),(R u111 (R u71 Z1999 71) 111),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4113⟩⟩,⟨⟨Z481,Z1421,Z2336,Z3445⟩,⟨(R u70 Z667 70),(R u32 Z1595 32),(R u115 Z2678 115),Z3762⟩,⟨(R Z973 u52 52),Z1850,(R u115 Z2833 115),Z4033⟩,⟨(R u71 Z1152 71),(R (R Z2062 u72 72) u112 112),(R (R Z3184 u58 58) u64 64),Z4138⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z1215 u72 72) u96 96),(R (R Z2166 u105 105) u122 122),Z3295⟩,⟨(R Z550 u44 44),(R Z1478 u125 125),(R u111 Z2420 111),Z3602⟩,⟨(R u111 (R u71 Z730 71) 111),(R u50 Z1701 50),Z2730,Z3832⟩,⟨(R Z1027 u5 5),(R u6 Z1909 6),(R (R Z2880 u52 52) u64 64),(R (R Z4061 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1345 u59 59),Z2257,Z3337⟩,⟨Z580,(R (R Z1533 u90 90) u96 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3656⟩,⟨(R u65 Z824 65),(R (R Z1772 u3 3) u51 51),(R u50 Z2764 50),Z3873⟩,⟨(R u6 Z1069 6),Z1952,Z2911,Z4086⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1375,(R u111 Z2304 111),Z3390⟩,⟨(R Z631 u69 69),Z1573,(R u115 Z2621 115),Z3722⟩,⟨Z903,Z1827,(R Z2804 u114 114),Z4017⟩,⟨(R u70 Z1103 70),(R u111 (R u71 Z2004 71) 111),Z3098,Z4120⟩⟩,⟨⟨(R Z495 u3 3),(R (R Z1427 u90 90) u96 96),(R u48 Z2343 48),Z3483⟩,⟨(R u70 Z674 70),(R (R u32 Z1610 32) u64 64),(R u115 Z2682 115),Z3776⟩,⟨Z982,Z1864,(R u115 Z2837 115),Z4038⟩,⟨Z1158,(R u57 Z2076 57),(R (R Z3205 u122 122) u125 125),Z4160⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1232 57),Z2185,(R (R Z3315 u96 96) u112 112)⟩,⟨Z557,(R u32 Z1483 32),(R u111 Z2425 111),Z3616⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1715 u2 2),(R Z2747 u125 125),Z3839⟩,⟨Z1035,(R u6 Z1921 6),Z2889,Z4066⟩⟩,⟨⟨(R u1 Z373 1),Z1351,Z2264,Z3353⟩,⟨(R Z602 u5 5),(R u32 Z1538 32),(R u57 (R u50 Z2496 50) 57),Z3666⟩,⟨(R u65 Z834 65),(R u115 Z1780 115),(R u50 Z2770 50),Z3877⟩,⟨(R u6 Z1076 6),(R u7 Z1968 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4102⟩⟩,⟨⟨Z454,Z1383,(R (R Z2327 u105 105) u125 125),Z3425⟩,⟨(R u6 Z641 6),Z1579,(R u115 Z2627 115),Z3739⟩,⟨(R u115 Z933 115),Z1833,Z2809,Z4022⟩,⟨(R u7 Z1126 7),(R u48 Z2022 48),(R (R Z3102 u122 122) u123 123),Z4127⟩⟩,⟨⟨Z507,(R Z1450 u61 61),Z2361,Z3512⟩,⟨Z682,(R u1 Z1644 1),Z2693,Z3783⟩,⟨Z998,(R Z1875 u5 5),Z2841,Z4045⟩,⟨(R u32 Z1172 32),(R u57 Z2083 57),Z3211,Z4164⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z1257 121),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3319⟩,⟨Z567,(R u32 Z1496 32),(R (R u111 Z2431 111) u112 112),Z3620⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1742 u66 66) u114 114),(R Z2752 u125 125),Z3859⟩,⟨Z1043,(R u70 Z1940 70),Z2896,Z4073⟩⟩,⟨⟨(R u1 Z385 1),Z1360,(R Z2271 u112 112),Z3376⟩,⟨Z613,(R u32 Z1543 32),(R u121 (R u115 Z2528 115) 121),Z3708⟩,⟨Z845,(R Z1794 u67 67),Z2783,Z3881⟩,⟨(R u70 Z1089 70),(R u71 Z1991 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4109⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R u32 Z1394 32),(R u48 Z2332 48),Z3437⟩,⟨(R u6 Z653 6),(R Z1584 u96 96),(R (R u115 Z2642 115) u123 123),Z3758⟩,⟨(R u115 Z942 115),Z1839,Z2820,Z4029⟩,⟨(R u71 Z1144 71),Z2043,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4131⟩⟩,⟨⟨Z519,Z1457,Z2372,Z3572⟩,⟨(R u7 Z700 7),(R u1 Z1659 1),Z2712,Z3824⟩,⟨Z1002,Z1886,Z2846,(R (R Z4049 u26 26) u90 90)⟩,⟨(R u32 Z1181 32),(R (R Z2138 u44 44) u58 58),(R (R (R Z3236 u47 47) u59 59) u64 64),(R u32 Z1181 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
