import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2226271 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 1477224663142154308) (lf 195720318058532)) (node (node (lf 116558702772373) (lf 3375481) (lf 116558702772373) (lf 116558702772373)) (lf 7583703081) (lf 5436465227) (lf 62129856929895)) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 121510330671253) (lf 210015244501054)) (node (lf 15235063971) (lf 5033730115) (lf 6241869901) (lf 3375401))) (node (node (node (lf 13423149193) (lf 3440987) (lf 13423149193) (lf 13423149193)) (lf 1053937981860438178) (lf 128106595131529) (lf 127008761233574)) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 999913480378728646) (lf 110620845065368920025317422)) (node (node (lf 14832378013) (lf 126458199326806) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 122610110881991) (lf 3260675)) (node (lf 11275640994) (lf 1613893) (lf 8523604055) (lf 3375413))) (node (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 120410416455883) (lf 1925227)) (node (node (lf 1261025489527668744) (lf 109962437656616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328817504276) (lf 1728595) (lf 1153054011597586640)) (node (node (lf 10805829783) (lf 131957099724906) (lf 10805829783) (lf 10805829783)) (lf 4228309039) (lf 119311307448473) (lf 3293453)) (node (lf 100616656707747) (lf 116561924366530) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 7315529805) (lf 129207784521898)) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 14430134467) (lf 3080313)) (node (lf 270361) (lf 140200551833759) (lf 12765561280206010400794) (lf 3408153)) (node (lf 1333091880732508168) (lf 127007083520195) (lf 811075) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (lf 10994736881380318609451) (lf 114912455614661) (lf 1612349146651181094)) (node (node (lf 30238650343447) (lf 3473785) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 5302214727) (lf 69826572574823)) (node (node (lf 2214830101) (lf 136352864600136) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 17181958334)) (node (lf 12013887651) (lf 6644359235) (lf 6241820749) (lf 3506473))) (node (node (node (lf 147339658756124) (lf 3375457) (lf 147339658756124) (lf 147339658756124)) (lf 1417261) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 7583965263) (lf 62129856946257)) (node (node (lf 8117414157133615939732) (lf 1753174) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124077) (lf 999917878962176198) (lf 3449251)) (node (lf 30239321546787) (lf 5704818755) (lf 52232909938767) (lf 3506485))) (node (node (node (lf 3422740499) (lf 3506535) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 120410416439491) (lf 13355938164705535475754)) (node (node (lf 119307280507017) (lf 126455112319016) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579116744491030) (lf 5704933395) (lf 1153054011328954544)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 8523341855) (lf 977398781112287384) (lf 3244303)) (node (lf 127005875314855) (lf 56629748359235) (lf 1144036915530023070) (lf 3473729))) (node (node (node (lf 5704425491) (lf 3408241) (lf 5704425491) (lf 5704425491)) (lf 11879702695) (lf 14027432139) (lf 62129722712109)) (node (node (lf 10404368998033204142098) (lf 139650191573046) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 8043744303020015894674) (lf 141303956185305)) (node (lf 1335331) (lf 1144019321196232862) (lf 122610379350171) (lf 3522841)) (node (lf 128105521160359) (lf 118211393151171) (lf 6913024035) (lf 3408201)))) (node (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 128107132035271) (lf 128108608643271)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 131953275027624) (lf 7449731143) (lf 69826572574767)) (node (node (lf 6241361941) (lf 119860995244116) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 52232641470535) (lf 17249059064)) (node (lf 2751766563) (lf 13624713411) (lf 121510666272924) (lf 3244331))) (node (node (node (lf 13691617436) (lf 3490145) (lf 13691617436) (lf 13691617436)) (lf 4094042157) (lf 50033081294923) (lf 136905372803241)) (node (node (lf 963870386419859607) (lf 126454038577176) (lf 963870386419859607) (lf 963870386419859607)) (lf 837769598262853778) (lf 7583965257) (lf 1657386792662171696)) (node (node (lf 4228128799) (lf 136354072559706) (lf 4228128799) (lf 4228128799)) (lf 12685099180) (lf 999917328870719638) (lf 3383707)) (node (lf 56628540153895) (lf 11953868503918762827842) (lf 69825364451359) (lf 3424567))) (node (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 119309428007061) (lf 1376296) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973036613654) (lf 6107586627) (lf 203416228479026)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 52233044189267) (lf 3178773)) (node (lf 127005875364007) (lf 47834057990211) (lf 193520355475536) (lf 3424579))) (node (node (node (lf 5704491029) (lf 3506545) (lf 5704491029) (lf 5704491029)) (lf 12819226791) (lf 14027432133) (lf 7584194605)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 46734814781461) (lf 140754200363224)) (node (lf 2886000675) (lf 4094042145) (lf 122610245001371) (lf 3277083)) (node (lf 6789194545579406164104) (lf 963883583378350274) (lf 15504007331) (lf 3162443)))) (node (node (node (node (lf 145140367032329) (lf 3490135) (lf 145140367032329) (lf 145140367032329)) (lf 129204361715875) (lf 119311039013061) (lf 127558852821190)) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (lf 417827) (lf 14966989007) (lf 69826438324303)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 1540282755446358038) (lf 3187075)) (node (lf 3020234789) (lf 15235342531) (lf 6376087631) (lf 3178801))) (node (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 58829979607107) (lf 1117024664621465768)) (node (node (lf 13745439023113) (lf 1245208) (lf 13745439023113) (lf 13745439023113)) (lf 169328817618980) (lf 132505178579145) (lf 141303419347153)) (node (node (lf 6375596059) (lf 131956831289446) (lf 6375596059) (lf 6375596059)) (lf 4228341815) (lf 136903762043081) (lf 3178765)) (node (lf 10846928735012546469922) (lf 117111747322053) (lf 122610245099727) (lf 3359035))) (node (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 5167996997) (lf 129758144512202)) (node (node (lf 7969822186296669536392) (lf 116560447045686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 14698586323) (lf 15168323762)) (node (lf 2214846489) (lf 140200551866551) (lf 52232909905947) (lf 3211543)) (node (lf 1035927981531652258) (lf 12027736546106405347394) (lf 193520221159456) (lf 3195205))) (node (node (node (lf 117108525670547) (lf 3473779) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 15906480325) (lf 131957302051020)) (node (node (lf 120409073901723) (lf 1523770) (lf 120409073901723) (lf 120409073901723)) (lf 136351858475160) (lf 1531270608053633044) (lf 1153058409375531192)) (node (lf 87650737709102135901454371) (lf 175926021586976) (lf 990912328639266970) (lf 3211559)) (node (lf 8560118009301034123400) (lf 1035945575865442498) (lf 7315431461) (lf 3342667))))) (node (node (node (node (node (lf 548883) (lf 3342675) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 1477220814650114056) (lf 1892455)) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (lf 11216124826914795126824) (lf 5436465223) (lf 69826572574827)) (node (node (lf 2214830107) (lf 126457259802696) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 990910679573217476) (lf 1720444884026638398)) (node (lf 11476983971) (lf 5570601027) (lf 6241869853) (lf 3408169))) (node (node (node (lf 368669) (lf 3490139) (lf 368669) (lf 368669)) (lf 1053944579064430763) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 12684861589) (lf 128657222615126) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 122610110881943) (lf 3326211)) (node (lf 11544076450) (lf 4899512387) (lf 6376054815) (lf 3391797))) (node (node (node (lf 3422724115) (lf 3408231) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 129206509478091) (lf 61030211084363)) (node (node (lf 101715094462613) (lf 116559507521576) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 5839167571) (lf 1153054011597586608)) (node (node (lf 12819112095) (lf 136355146301546) (lf 12819112095) (lf 12819112095)) (lf 4228309023) (lf 136903762026649) (lf 3326221)) (node (lf 127004935774371) (lf 116561924391109) (lf 140202699579599) (lf 3375425))) (node (node (node (lf 1677893651) (lf 3309935) (lf 1677893651) (lf 1677893651)) (lf 7449468967) (lf 6241755205) (lf 1941613)) (node (node (lf 50031738740763) (lf 131953610063926) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530086) (lf 14430134419) (lf 3080313)) (node (lf 10805821596) (lf 860289795624386718) (lf 12765570287405265141786) (lf 3424537)) (node (lf 1333091880732491784) (lf 118211393167559) (lf 811043) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 6375989323) (lf 62129856897103)) (node (node (lf 4093911069) (lf 1638472) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 990909030104334484) (lf 140754602934462)) (node (lf 15235113123) (lf 6644392003) (lf 6241820701) (lf 3522857))) (node (node (node (lf 1417373) (lf 3408225) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 819742003801809042) (lf 116558433779736) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282388627) (lf 5436448841) (lf 62129856946225)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 999917878962176150) (lf 3482023)) (node (lf 56627600613411) (lf 5167980613) (lf 69825364451415) (lf 3522869))) (node (node (node (lf 5570224147) (lf 3539303) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 129206509461699) (lf 109411845445267746617638954)) (node (node (lf 119309428007063) (lf 128654135607336) (lf 119309428007063) (lf 119309428007063)) (lf 1396149973036711974) (lf 6107619411) (lf 811091)) (node (node (lf 14966579355) (lf 1966192) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 1117012018962432152) (lf 3260687)) (node (lf 100617059360931) (lf 47834058006599) (lf 1144036915261587614) (lf 3506497))) (node (node (node (lf 1946361877) (lf 3441009) (lf 1946361877) (lf 1946361877)) (lf 12819243183) (lf 13758980293) (lf 7315742797)) (node (node (lf 87421711769747) (lf 109963645616186) (lf 87421711769747) (lf 87421711769747)) (lf 855784546461073558) (lf 1744981) (lf 141303956185273)) (node (lf 2617548835) (lf 1144019320927797406) (lf 121510733439179) (lf 3162395)) (node (lf 128104447402121) (lf 127007486173379) (lf 7181459523) (lf 3424585)))) (node (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 114912455614601) (lf 128108608643239)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 7449862223) (lf 69826438324327)) (node (node (lf 6241624093) (lf 126458065109076) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 52232641470487) (lf 17249059056)) (node (lf 2751766563) (lf 15235326147) (lf 121510263619740) (lf 3260715))) (node (node (node (lf 148439304618014) (lf 3514795) (lf 148439304618014) (lf 148439304618014)) (lf 7315267629) (lf 58829040083011) (lf 132506789159081)) (node (node (lf 963870386419851410) (lf 128653061865496) (lf 963870386419851410) (lf 963870386419851410)) (lf 4094058533) (lf 12396716465226540220488) (lf 1657386792661942320)) (node (node (lf 6375612447) (lf 1785946) (lf 6375612447) (lf 6375612447)) (lf 12685099164) (lf 119311441764553) (lf 3178761)) (node (lf 56628003266595) (lf 112713432342723) (lf 69825364418639) (lf 3473719))) (node (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 1053955576194228418) (lf 130307900334283)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579116744491030) (lf 6107586579) (lf 1859795)) (node (node (lf 8191210140627843104918) (lf 2080894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 52233044189259) (lf 3195157)) (node (lf 819750800968704162) (lf 56630687883331) (lf 193520355475488) (lf 3457347))) (node (node (node (lf 10182981046451145187346) (lf 3359091) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 855780697969082534) (lf 14832771277) (lf 13429734148749316948012)) (node (node (lf 120409073885339) (lf 128655343566906) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 51132995510293) (lf 140754200363192)) (node (lf 3422871587) (lf 1441185969645944864) (lf 999920078253867210) (lf 3359011)) (node (lf 8560118009301034123428) (lf 1035941177416278210) (lf 15772442819) (lf 3195211)))) (node (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 128107132035269) (lf 127558852821158)) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 13893198023) (lf 69826438324271)) (node (node (lf 14832345243) (lf 1736788) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 1540278906820018198) (lf 3195139)) (node (lf 335909) (lf 14161633475) (lf 8523604059) (lf 3211569))) (node (node (node (lf 13825851550) (lf 3457381) (lf 13825851550) (lf 13825851550)) (lf 11879686315) (lf 12175256455500821782594) (lf 1080992019110232232)) (node (node (lf 1261025489527685140) (lf 139648178307096) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328817618964) (lf 114912791199944) (lf 141303419347121)) (node (node (lf 4228112407) (lf 136354877866086) (lf 4228112407) (lf 4228112407)) (lf 4228341807) (lf 119311441666201) (lf 3195149)) (node (lf 10847144907794660253730) (lf 954875284611965122) (lf 140202699612375) (lf 3391803))) (node (node (node (lf 12013756563) (lf 3342701) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 7315497035) (lf 129758144512170)) (node (node (lf 7969822190145161576584) (lf 117659958689846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 14295916739) (lf 2039929)) (node (lf 270367) (lf 140200551866543) (lf 12765570287955625001034) (lf 3227927)) (node (lf 1384489) (lf 12027736550504854511682) (lf 1859683) (lf 3227973))) (node (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (lf 7583703087) (lf 15906611405) (lf 131957302050988)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 136351858360472) (lf 1531274456545656852) (lf 2089087)) (node (lf 11208532131) (lf 175925887369248) (lf 999919527894007962) (lf 3227943)) (node (lf 8560118009301034107016) (lf 1646665) (lf 195720318304324) (lf 3178833))))) (node (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 3424633) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 6376005711) (lf 62129856929871)) (node (node (lf 1946378261) (lf 128656283091016) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 8117540287063797563540) (lf 141304358756543)) (node (lf 12013854883) (lf 5033746499) (lf 51133398294605) (lf 3424553))) (node (node (node (lf 630813) (lf 3318163) (lf 630813) (lf 630813)) (lf 1053944578930204834) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 118208171532435) (lf 100065759117336) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 5436465229) (lf 110621361578709332299202606)) (node (node (lf 14832345237) (lf 131955757547606) (lf 14832345237) (lf 14832345237)) (lf 499771) (lf 119311441649815) (lf 3350935)) (node (lf 11544101029) (lf 46734412128323) (lf 8523604047) (lf 3424565))) (node (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 120410282221763) (lf 61030211084331)) (node (node (lf 119307280507029) (lf 117659019165736) (lf 119307280507029) (lf 119307280507029)) (lf 34638307680279) (lf 6107603027) (lf 1085497268139327664)) (node (node (lf 14966595743) (lf 1917034) (lf 14966595743) (lf 14966595743)) (lf 8523341879) (lf 136903761928345) (lf 3162383)) (node (lf 100617059377319) (lf 1630279) (lf 140202699579551) (lf 3408193))) (node (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 7315497029) (lf 7584194667)) (node (node (lf 50031738707987) (lf 136351656640566) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530070) (lf 14698569923) (lf 3080313)) (node (lf 10805821592) (lf 1144019321196298414) (lf 122610379350227) (lf 3473689)) (node (lf 128104447402149) (lf 127007486189767) (lf 7181492323) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 110514274869385) (lf 1612345298024710182)) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (lf 97318457409704) (lf 7449731147) (lf 62129856897071)) (node (node (lf 6241394717) (lf 139651399532616) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 990910679573102740) (lf 17114579134)) (node (lf 8338730055520019054755) (lf 97322144410151951708749891) (lf 121510733455565) (lf 3162411))) (node (node (node (lf 1679517) (lf 3440993) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 963857191877664914) (lf 117657945423896) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550824099) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 2214846491) (lf 126458467762266) (lf 2214846491) (lf 2214846491)) (lf 499757) (lf 972895731106496662) (lf 3514795)) (node (lf 30239724216359) (lf 5704851525) (lf 52232909938719) (lf 3359031))) (node (node (node (lf 3422773267) (lf 3391851) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 129207314800843) (lf 13355938164705535279146)) (node (node (lf 101715094446217) (lf 131952670539816) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973036711958) (lf 5839151171) (lf 811059)) (node (node (lf 12819095703) (lf 139654083887216) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 1117012018828214424) (lf 3293455)) (node (lf 127005338427555) (lf 56630151028807) (lf 6376103969) (lf 3522881))) (node (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 14832738507) (lf 7315742765)) (node (node (lf 120407194837147) (lf 116560715481146) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 51132995625029) (lf 141303956054201)) (node (lf 2885984291) (lf 4228358193) (lf 121510733373595) (lf 3195163)) (node (lf 128105521160357) (lf 127008023044291) (lf 15772475619) (lf 3457353)))) (node (node (node (node (lf 145138219417609) (lf 3424599) (lf 145138219417609) (lf 145138219417609)) (lf 129205167038635) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 10256632915856673923090) (lf 3359103) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 450611) (lf 14027448523) (lf 61030076833871)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 1540282755446358086) (lf 17249009904)) (node (lf 303139) (lf 13624729795) (lf 1826911) (lf 3309867))) (node (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (lf 4094009381) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 3422855189) (lf 132505178595533) (lf 1657386792527724592)) (node (node (lf 2080595991) (lf 139652607492186) (lf 2080595991) (lf 2080595991)) (lf 12684984476) (lf 136903762043093) (lf 3211529)) (node (lf 56628540137507) (lf 117111478853827) (lf 69825364418591) (lf 3506487))) (node (node (node (lf 12013707411) (lf 3195245) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 1679437) (lf 130307900334251)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957927) (lf 102157552558725185994768402) (lf 1859763)) (node (lf 1318945) (lf 105015911309487) (lf 51133398278219) (lf 3227925)) (node (lf 1035923583082487970) (lf 56630687948871) (lf 1585318752055590944) (lf 3490115))) (node (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 15906513101) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 131953878499386) (lf 102815008776339) (lf 102815008776339)) (lf 101717040758936) (lf 1531274456545771588) (lf 140754200232120)) (node (lf 3422904355) (lf 175926021685296) (lf 999920078253867162) (lf 3391779)) (node (lf 8560081976655523119240) (lf 1035945575462789314) (lf 15772442787) (lf 3244363)))) (node (node (node (node (lf 11275534473) (lf 3359067) (lf 11275534473) (lf 11275534473)) (lf 129205167022243) (lf 114912455598217) (lf 1044962122311188646)) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 14966972619) (lf 69826438291535)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 1540282755446259734) (lf 3219847)) (node (lf 368677) (lf 15235375299) (lf 6376087583) (lf 3244337))) (node (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 12175328513094859710530) (lf 1117020816129196200)) (node (node (lf 1261021641035644936) (lf 100066832859176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328146415636) (lf 131955422773452) (lf 141303419314385)) (node (node (lf 6375858207) (lf 1884262) (lf 6375858207) (lf 6375858207)) (lf 4228341791) (lf 136903762043033) (lf 3244301)) (node (lf 10847144912193109426215) (lf 112163609419970) (lf 122610245099679) (lf 3440955))) (node (node (node (lf 14161240211) (lf 3211631) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 5436448837) (lf 129758144315562)) (node (node (lf 7969822190145161560200) (lf 119858981978166) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 14295916691) (lf 3080313)) (node (lf 2214830105) (lf 140200551866527) (lf 12765570287955625000986) (lf 3277079)) (node (lf 1333091880732508196) (lf 113812943986883) (lf 843875) (lf 3342661))) (node (node (node (lf 85772108734610) (lf 3539315) (lf 85772108734610) (lf 85772108734610)) (lf 3288703017) (lf 8707854109071898132676) (lf 130307833036972)) (node (node (lf 837756402579759250) (lf 116561655005256) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 121510599237829) (lf 210015244632158)) (node (lf 11476967587) (lf 1597507) (lf 1810525) (lf 3309863)) (node (lf 1400875) (lf 44535120453701) (lf 195720318304292) (lf 3211601))))) (node (node (node (node (node (lf 141841429446674) (lf 3391829) (lf 141841429446674) (lf 141841429446674)) (lf 10994736874783114616866) (lf 1477224663142137864) (lf 1612349146651181126)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 7449747535) (lf 62129856929839)) (node (node (lf 6241361947) (lf 131954818023496) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 990910679573217428) (lf 17181958366)) (node (lf 15235080355) (lf 5570617411) (lf 51133398294557) (lf 3457321))) (node (node (node (lf 630829) (lf 3342687) (lf 630829) (lf 630829)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 5436465225) (lf 1974385)) (node (node (lf 14832607389) (lf 136353804124246) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 122609976533143) (lf 3416479)) (node (lf 1368103) (lf 5167947843) (lf 8523603999) (lf 3473717))) (node (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 101715094462601) (lf 119858042454056) (lf 101715094462601) (lf 101715094462601)) (lf 30239992635415) (lf 5704933443) (lf 1153054011597390000)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 8523341871) (lf 1117012018962530504) (lf 3211535)) (node (lf 127005338443943) (lf 47833655337027) (lf 1004422578034032798) (lf 3440961))) (node (node (node (lf 46731190509587) (lf 3375473) (lf 46731190509587) (lf 46731190509587)) (lf 91277957943850287122169894) (lf 7315628109) (lf 62129722712141)) (node (node (lf 10404224882845128286226) (lf 1490998) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828762948696850582) (lf 14698569875) (lf 3080313)) (node (lf 10805805208) (lf 1144019321196298398) (lf 122610379350219) (lf 3490073)) (node (lf 101716168335497) (lf 127008023060679) (lf 6913024067) (lf 3375433)))) (node (node (node (node (lf 13020446866) (lf 3539285) (lf 13020446866) (lf 13020446866)) (lf 129204361732267) (lf 119311039013063) (lf 13208364209366475784230)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 131953275027628) (lf 6375989319) (lf 69826572574799)) (node (node (lf 4093878293) (lf 117661971955796) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 1761367) (lf 141304358969585)) (node (lf 1351717) (lf 13356277955) (lf 121510733455517) (lf 3195179))) (node (node (node (lf 1679533) (lf 3473761) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 1663051) (lf 136905372803273)) (node (node (lf 963870386017198226) (lf 119856968712216) (lf 963870386017198226) (lf 963870386017198226)) (lf 12550824083) (lf 7583965261) (lf 1657386792662171728)) (node (node (lf 2214846487) (lf 131956025983066) (lf 2214846487) (lf 2214846487)) (lf 499741) (lf 999917878962077846) (lf 3547567)) (node (lf 56628003282983) (lf 5704884293) (lf 69825364451407) (lf 3408183))) (node (node (node (lf 5570256915) (lf 3441003) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 119307280490633) (lf 136350717116456) (lf 119307280490633) (lf 119307280490633)) (lf 1396146124410372118) (lf 5839151123) (lf 679987)) (node (node (lf 14966579351) (lf 2031736) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 1794139) (lf 3326223)) (node (lf 127005875298467) (lf 56630687899719) (lf 6241787937) (lf 3547567))) (node (node (node (lf 5704458261) (lf 3482023) (lf 5704458261) (lf 5704458261)) (lf 12819226795) (lf 15906480331) (lf 7584194637)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 51132995624981) (lf 136904835801273)) (node (lf 3422855203) (lf 4228259873) (lf 122610245066907) (lf 3244315)) (node (lf 128104447385737) (lf 127008023109831) (lf 15504007363) (lf 3490121)))) (node (node (node (node (lf 145140366901257) (lf 3473751) (lf 145140366901257) (lf 145140366901257)) (lf 102816082649251) (lf 119310502125705) (lf 127008828350631)) (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 483379) (lf 14027448519) (lf 61030076833839)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 12617996332616565440534) (lf 3162371)) (node (lf 3020234789) (lf 14161600707) (lf 6376087639) (lf 3457327))) (node (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 58829979639883) (lf 1117024664621465800)) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (lf 4093943829) (lf 132505178595529) (lf 141303419347177)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 119311441764505) (lf 3227913)) (node (lf 56628540203047) (lf 117111747289283) (lf 105785658223678075989245982) (lf 3522871))) (node (node (node (lf 10403111059) (lf 3244397) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 5436448843) (lf 129207851638955)) (node (node (lf 7969822190145161576596) (lf 109963377180726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107957911) (lf 14430150867) (lf 1728691)) (node (lf 2214846489) (lf 105015911309471) (lf 51133398278171) (lf 3277077)) (node (lf 1035927981531660455) (lf 12027664488512367419458) (lf 193520355377184) (lf 3178821))) (node (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (lf 3288719401) (lf 14832738501) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 136351858475176) (lf 1531274456545771540) (lf 136904768684216)) (node (lf 6644129827) (lf 175926021685280) (lf 999920078253801626) (lf 3162407)) (node (lf 8560118005452542083208) (lf 1035945575865450695) (lf 1053968771877191842) (lf 3260747)))) (node (node (node (node (lf 13423018121) (lf 3391835) (lf 13423018121) (lf 13423018121)) (lf 837765199746654370) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 14966972615) (lf 69826438291503)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 12617996332616565440534) (lf 3227907)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 6376054863) (lf 3309873))) (node (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 12175328519692063703115) (lf 1117024664621220008)) (node (node (lf 1261025489527685128) (lf 102265856147496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141673934684180) (lf 131955422757064) (lf 141303419314353)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 136903762026697) (lf 3260685)) (node (lf 96218610196643) (lf 116561655931074) (lf 140202699612367) (lf 3522875))) (node (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 6241787981) (lf 1062978719843958954)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 14698602707) (lf 3080313)) (node (lf 270365) (lf 140200551833775) (lf 12765570287955624935450) (lf 3375385)) (node (lf 1333088032240467976) (lf 118210990497987) (lf 876643) (lf 3162439))) (node (node (node (lf 116558702747794) (lf 3252619) (lf 116558702747794) (lf 116558702747794)) (lf 7583703085) (lf 1695823) (lf 131957301805228)) (node (node (lf 981871590655615122) (lf 117661166649416) (lf 981871590655615122) (lf 981871590655615122)) (lf 94902964506261946789871642) (lf 121510599237781) (lf 210015244632126)) (node (lf 12013838499) (lf 4765294659) (lf 6241869909) (lf 3326247)) (node (lf 25841543503907) (lf 40136939708425) (lf 195719646969892) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14b24aac1c90c39 0x70c30e49578142 0xe4c1c8865892b3 0x21cc44b888092b7) (w 0xca4aec6d10dbe 0x22443a3495f8e8e 0x258600380330e36 0xe7a4b1c1b5036e)) (q (w 0xf9c29449658892 0x25a61a586fe92cf 0x15ca4aac6d512a9 0x1b724b5c44d0b7e) (w 0x25be398896d9102 0x25ce28a89719022 0x25d6331818f0bf9 0x22044bbc8970f59))) (q (q (w 0x25ee37182cb12f3 0xa438b888f0e71 0x1c44bfc00712fb 0x17cc227865e9303) (w 0x1c5e38b80069307 0x1cea4c2c6810c11 0x1d1c4c3c0290e3a 0x93423780309313)) (q (w 0x25f24c5c65b0cc2 0x20124bec007033a 0x17b436c498d8e62 0x26464c68810931f) (w 0xb324c9c1b10595 0x1cac41d4995811a 0x266607d8574932f 0x266e1ae85c50e19)))) (q (q (q (w 0x1ecc4cec86f108d 0x24c0488962933f 0x268e44988829343 0xc3c2ba49a5906e) (w 0x225c3c049a78dae 0x26ae0ee89a99082 0x19424d6c46f0af1 0x1c3c38349af8bbe)) (q (w 0x70c315861c9363 0x177c33286489367 0x26de10e8660936b 0xb324dcc2530409) (w 0x1ec415d8377016e 0x1cc439487a10f86 0x26ee14a88951136 0x26f626b85350a55))) (q (q (w 0x1c7438d85e1000d 0x26fe26286d08e3b 0x17fa4e0c5dd0bf9 0x225c42049c3875a) (w 0xaf430687a1138b 0x1e4a4e3c2950362 0x27263b8879390c2 0x1b8c4d1c9a30f45)) (q (w 0x135c299852c9397 0x16a41ea8514939b 0x21fc3f145a98996 0x273e443889a8fc7) (w 0x124c30349d1902a 0x1b9a4e9c3d50a2a 0x1fba4eac72b1112 0x20dc2ff47ef8e5a))))) (q (q (q (q (w 0x27663f7878893af 0x27324eac9d50f0d 0x1cc43dc49db87ce 0x1dee43f877a8f73) (w 0x20dc4eec5dd0bfd 0x1b8c44189df8e4e 0x278e1e6860693c3 0x21aa4f2c5bb0a61)) (q (w 0x1b8a4f3c885110e 0x271444049e9934a 0x22524f6c60713d7 0x27c644089ef912e) (w 0x27ce34486e70dfe 0x17fc4fac9970f4d 0x201a4fcc2bd13ef 0x27f63f489fb9126))) (q (q (w 0x20344ffc8330f51 0x202a501c2bd1403 0x13e4502c83b10de 0x28261e2852c940f) (w 0x20324ebc72713ad 0x27c4370472d8e5a 0x283644186e09417 0x1eaa507c8070e4e)) (q (w 0x272c15c47ab8e5e 0x284e4b787ac9423 0x77a50ac5bd0a61 0x165429549d593aa) (w 0x28662cd8700942f 0x1e8250dc7271085 0x135c2964a1d92ee 0x288629a86f6943f)))) (q (q (q (w 0x288e2dc844d0af5 0x13e23c3c72b0f0d 0x219c3584a258986 0x1c02513c8950e62) (w 0x1bf2514c731112a 0x1c02515c5150922 0x1e82516c6e113e2 0x22443b64a299452)) (q (w 0xcc07487470edb 0x28be14a82ca8e8f 0x124c37f4a31868a 0x221436f4a338e02) (w 0x28de3e38a358e52 0x1e643b5c88f0ed5 0x28ee39488849473 0x28f63d688970f85))) (q (q (w 0x1bc2307c6930c1d 0x273c37f4a3f8c5e 0x1d9e41987669483 0x224c41b4a439116) (w 0x291650586fc906f 0x1bf2523c8930f45 0x291c3e24a49890e 0x293631186f09497)) (q (w 0x20b2527c98d1129 0x20242ec8a518e52 0x2956138803a94a7 0x1d8252bc59b0ba5) (w 0x27bc4144a59948e 0x29762e986fd14b7 0x1c1a52fc3e70c31 0x16843804a618b86)))))) (q (q (q (q (q (w 0xa9c1ac831a94c7 0x299e0e4861a94cb 0x29a62ee86890c11 0xf3c535c5dd0c19) (w 0x29be2ee860694db 0x27bc41a4a718d12 0x1e16443878494e7 0x1e2a53ac69d0df9)) (q (w 0x2104535478b8e5e 0xc824b6c96d0e62 0xa5415e4a7781f6 0x29ee1c783f294f3) (w 0x13e22e7c5cf080d 0x224c4154a7d8d9e 0x294c27d4a7f900e 0x2a0607d857a94a7))) (q (q (w 0x1f9a541c6d50cb5 0x175a542c841112e 0x1ab42eb4a878962 0x1c943a74a8986f2) (w 0x121452447258066 0x29261e786068e9f 0x18c43894a8b8bca 0x2a3e4e28834951b)) (q (w 0x2042548c28103c5 0x264428a4a93912e 0x20564438814952b 0x298c54bc9d10a29) (w 0x1c0254cc3cf0b42 0x2a762d08a9b868a 0x1bda54fc8930f05 0x69c1734aa18a7a)))) (q (q (q (w 0x2a962f686189547 0x202c395883b0bfd 0x20ee0d3861a8e57 0x298a553c3450dfd) (w 0x69c1654aa98696 0x2ab62cb85d29557 0x1fb2557c1cf05cd 0x283c27c47ed90de)) (q (w 0x2ace0e082e69563 0x287a55ac6250c35 0x2a7c3d14a1f8a6e 0x2a7e36589c28f47) (w 0x30255bc3e50c31 0x11dc1e04ab98026 0xeee23b83ba9577 0x186a55ec3ef0c31))) (q (q (w 0x7240fc4abf839a 0x2b0e02c80aa9583 0xcc2562c4d90ae9 0xf02198c3330056) (w 0x1fc2199c39108d6 0x27d42fe47f1911e 0x10e421a897e958f 0x156c07080e50873)) (q (w 0x80610082030aba 0x1a843a6882510c5 0x137c51146a18066 0x17ec50284f49447) (w 0x1bc15d4a05875a 0x222c39684f69593 0x2b361e785149597 0x17ea38bc7190e2d))))) (q (q (q (q (w 0xa6c38b4719940e 0x2b464f485fa959f 0x13da569c3ad0bf5 0x1ce40144ad580de) (w 0x2b5e31686188e73 0x2b6603781610175 0x2b6e14b83250571 0xdda56ec161017d)) (q (w 0x2b860b08adf864a 0x28924b7c96f1081 0x1ac15d4a2580de 0x56c1a1837895c7) (w 0x2a9e3498aa695cb 0x1944324845b0875 0x2b9e14a82cc8ca3 0xdea574c3430126))) (q (q (w 0x146a575c235045e 0xa541674aed878a 0x2bc6117837495df 0x26240194235846a) (w 0x2ea579c15f1313 0xdea57ac06b02ba 0x224438d4af782c2 0x2bee33285fa95f3)) (q (w 0xa743684afd8bbe 0x1eb444b875e95ff 0x19ac1d785fa9603 0x13244bf4b038bbe) (w 0x2c1e2c58b05898e 0x142a584c1b10c19 0xb32585c57d0742 0x2c3e0468b0d8672)))) (q (q (q (w 0x2c461d183c70805 0x1822589c3ab0bf5 0x12c435a4b158d26 0x2c6614e82cc962f) (w 0x26fc27c898d10e5 0x168437e498d898a 0x181a58dc683137f 0x2c7e1e78b1d8d26)) (q (w 0x1f32590c4530af1 0x22841bb872f8e5e 0x2c8e2fb86d88f9b 0x2c9656983ad140d) (w 0xdda593c9e90bf9 0xcfc50c4b2982c2 0x2cb6229857a9657 0x1882597c5df0bf9))) (q (q (w 0x130c4ae4b31839e 0x2cd62ef8b269667 0x13da0acc1590bad 0x27a44e14b378986) (w 0x2cee17782e69673 0x1bf259ec4e701f9 0x60436c4b3f8d06 0x2d0e2cb85d09683)) (q (w 0x130c27a4b458962 0x2d261d684f4968f 0x11425a5c2810d61 0x23428c4b4d873a) (w 0x2d465498880969f 0x20ac5a9c1610ba5 0x1bc59b88070e4e 0x201e0cd82bc8e4f))))))) (q (q (q (q (q (q (w 0x204439888290ba5 0x2d5604681610a32 0x2cda0f0c28103c1 0x29444424a95952a) (w 0x58437085d314a3 0x14544c884f496af 0x264626183cf075a 0x2d66409889310e9)) (q (w 0x2d6e004800b0bed 0x1cc639888730da1 0x1ed640c88330f69 0x18225aec3250605) (w 0x19625afc5dd036a 0x2b2c3714b618bda 0x227c39684f49597 0xae44fa89c296c7))) (q (q (w 0x221c4224b658336 0x1ec25b4c89b16cf 0x2dae44d87b1910e 0x1b443048a1b10e9) (w 0x12c42e84a1b8362 0x2dbe0d8860896db 0x1bda5b8c06f0579 0x294436e4b738a72)) (q (w 0x198c2fd4a5196da 0x1ca444d86fc96eb 0x1a2437e4729908a 0x2de60cd85fe96ef) (w 0x1b625bdc19b1381 0xe842844b7d96b6 0x287e0508a1e96ff 0x1c225bfc06116fd)))) (q (q (q (w 0xa5415c4b81866e 0x28260418a089707 0x181a4dbc5f5136d 0xae25c2c6810bca) (w 0x1c4c3784b878336 0x2e2e38886c69713 0x22545c6c89710cd 0x20a25c7c6af112b)) (q (w 0x3ec5964b919526 0x135c4b34b938016 0x2e5e0c785fe972b 0x2912418c8331061) (w 0x296c2e94b998d26 0x2e760b085d89737 0x211c3034b9f8962 0x145440b884790de))) (q (q (w 0x1b725d1c3cf1743 0x1d2401949ed93da 0xb344d082ca8e93 0x2400684e8974b) (w 0xd143da82cc89d3 0x1bf25d3c08d169e 0x2a5e34483cf152e 0x29ba5d4c665165d)) (q (w 0x283c27a4bab879e 0x2eb619f86fe941f 0x203640689ff0575 0x10024ffc4d70a51) (w 0x21b25d7c3cf0962 0x2e3c59f486d90de 0xcdc1714bb18d06 0x2ed60e1861a9767))))) (q (q (q (q (w 0x2ede1408665162d 0x2ee65388b690e01 0x1b4437e89cf10ed 0x2eee15886d8939f) (w 0x2ea5dec99d102d 0xcdc37f4bbf80de 0x12c41d684009783 0x2f161d684fa9787)) (q (w 0xc825e3c05b01f9 0x15c5964bc98cae 0x1f3c3db4b2d8016 0x284e50982d08f6f) (w 0x1faa5cac5331729 0x195c2bd47eb910e 0x2f3617a86f69797 0x22725e7c19b138d))) (q (q (w 0x221c3b14847908e 0x20cc44f86fc8ec7 0x221c41c4bd19032 0x2f4e1408af69073) (w 0x20225eac2a70db1 0xa9c1754809910e 0x15ae2b586d897af 0x2cda35ac2810d69)) (q (w 0x19c42fe4bd9816e 0x10044fe84f497b7 0x1cac27a49fd875a 0x2f7614b82b88e57) (w 0x2543a588610eb9 0xa6415c40958066 0xa40038197065a 0x1c6e448873b0e36)))) (q (q (q (w 0x145239dc7150e0d 0x17ea3aec6d116b2 0x114a5acc607151e 0x27d415c4bdf8722) (w 0x1d16447874493eb 0x2f862ee85df126d 0x15d42bb839b08a5 0x2f8e0068bba8737)) (q (w 0x5342984be58016 0x66c4fa8b7a97cf 0x135c29a850693eb 0xa5c14a88d497d3) (w 0x66c1d6872a97d7 0x28fe29c8a3e97db 0x1b225a4c4c51691 0xd6c3844bef8512))) (q (q (w 0x225c4398afe97e3 0x21d643a86d090e7 0xa7457fc3390595 0x28162ee8a0497e7) (w 0x1bc223ac4750975 0x5441b44bf58e1e 0x2fe6241851497ef 0x21125fdc59f0bae)) (q (w 0x2d4428e48459482 0xd92520c3cf0dba 0x26f21b2c367006a 0xbaa1b3c14d02a2) (w 0x7241714bfd839e 0x18042f083b097ff 0x223c3ef4c018bfa 0x2df602e8b7c8fbf)))))) (q (q (q (q (q (w 0x19e633c802f0cf5 0xc8418c81191315 0x262e2ee86088cf7 0x2102601c4cb1221) (w 0x2e363578841971a 0xe841e284a30849 0x301e2dd870c980b 0xc62604c3df0a59)) (q (w 0x166c5224c0b843a 0x303e34986fc981b 0x304631a85390df1 0x174a609c5a11489) (w 0x60c18c4c158afa 0xf142154c17830a 0x5f40d14c198946 0x14c08b807e82fb))) (q (q (w 0x18d42a286f89837 0x1f6644887d88df3 0xb2a60ec6cf169d 0x2a9260fc25704aa) (w 0x21fc3ed4c2187ce 0x2a0e54183188fb7 0x147257ccaf9000d 0xa5404682cf0f6a)) (q (w 0x12c45c789be9847 0x2e3e36585fa937f 0x16ac612c4cb0a29 0xa44128740984f) (w 0x30a62f686208e83 0xd4e1a985a70e01 0x30ae13282630595 0x882616c4a30bad)))) (q (q (q (w 0x1d140194c2f8482 0x19d433b80308e8b 0x30ce0a5831a9863 0x1e92426c8931099) (w 0xf1430e47a5910e 0x21bc4284c35834e 0x30de26f852890a3 0x2d8261cc44d0941)) (q (w 0x225437f4c3b889a 0x30f61f78620912b 0x2214443889b14c5 0x30fe2268572910b) (w 0x164c620c02f0669 0x2bb430f4c43824e 0xb4416681a70d9e 0x220444b87ad1022))) (q (q (w 0x2f7a168c08d0dc2 0x8ac4dc47ad88d6 0x5f611e817c9023 0x198211ec5f11365) (w 0x17c455f49b38bda 0x2bb61548bfc9373 0x183a37cc2f30df1 0x1a04545460f8bca)) (q (w 0x2e4e2738b9297bf 0x2df2596c4e71659 0x17745ac4b7d80b6 0x1c7e38f800696b3) (w 0x1a390c721000d 0x1cfc01440078e46 0x1cf639e80288e47 0xca014c7430051))))) (q (q (q (q (w 0x1d34019473f8e96 0x1d0e3b981788067 0x99a0bcc77502f1 0x1f541c642678f2e) (w 0x1d363e8838c8e97 0x13521c6c7d30719 0x200c26a47739002 0x1dd643c86d089ab)) (q (w 0x1b423cbc8770da1 0x21f436847d190f6 0x99e43782668da3 0x20621c6c86f0719) (w 0x20cc41147d39066 0x1d2e419874a8fab 0x1efa3b4c7cf0ed1 0x225c40e47bf8f9e))) (q (q (w 0x1d0e44b87428f9f 0x207a3ddc8930f75 0x224c0bc48019126 0x200e449887482f3) (w 0x1e5a3a6c8870e99 0x223c3bb4797910e 0x1e36447878c8eef 0x1e3a3a9c8910ea5)) (q (w 0x22443f9478f9122 0x206644888548fe7 0x1d5239bc87f0e6d 0x21fc3ad475590fe) (w 0x1c7e43f871e8eb7 0x1fda3b9c87f0ee5 0x218439047f790c2 0x1c8e43087228e43)))) (q (q (q (w 0xca39fc8610e7d 0x1f043bf4033904a 0x1e3e080068eff 0x2702014c7c10051) (w 0x28f41ba47c18332 0xa7419c81b10596 0x19641208660903b 0x208e227839e903f)) (q (w 0x1bda412c297170d 0x215629f88338c52 0x111c2b383bd0a05 0xc2430c4d9089e) (w 0x21be2b3858f103e 0x21d632c881f0cfd 0x18fa43bc02d01f9 0x21e630d8621082a))) (q (q (w 0x21ee1c883b710e9 0x21ba43ec0a705c9 0x494281486f8b1a 0x1644281487f8a12) (w 0x17bc30c488790fe 0x22460a780b2911f 0x2b2212c3b50849 0x17cc36c4893829e)) (q (w 0x19625c3c4db112f 0xd42e54bfd8d6e 0x12c40098404988b 0x31261a58700988f) (w 0x2352625c5df0bf5 0x52c07e4c4d9536 0x31463408646989f 0x3134629c33f0e01)))))))) (q (q (q (q (q (q (q (w 0x2c562f28b14989b 0x2c262ac49f07f1 0x189430c4c57829e 0x198440f821e98b3) (w 0x317601c849d18b7 0x188262fcc310cb1 0x107c3624c61839a 0x2bdc4514c638832)) (q (w 0x12bc254898898cb 0x19ee10e867a98cf 0x31a600783990a59 0x31ae24c849f0855) (w 0x170c636c5c50075 0x14241c7852c98df 0x31ce107865c98e3 0x24d263ac29d0595))) (q (q (w 0x247a63bc92b0b2e 0x31dc63cc59b0b42 0x2096192882498ef 0x1b8444089ef18a5) (w 0x31f6265851898f7 0x1744020848112c1 0x15742ad85e10bc6 0x2004401883109ee)) (q (w 0x15fc441888b13f6 0x1c041a7834d0dba 0x31fe3b6895e869b 0x28a619f8a291049) (w 0x200a640c32912fd 0x13d2641c8830bba 0x321e2c48c85875e 0x1a419487170e72)))) (q (q (q (w 0x2f742f085e300e2 0x27ec5238803057a 0x28a44634c89852e 0x1c3f24c8b926a) (w 0x2092647c3d9191b 0x1eac4124c91948e 0x1314649c2970da2 0xeb40348c8e992b)) (q (w 0x17842ee84f5166e 0x115c6404c8f8bc6 0x156c5ee80e101ca 0x203c3e787ab0aba) (w 0x17842f18c8f100a 0x120c0cd84c5192a 0x204c41585150ba2 0x115e262857f1922))) (q (q (w 0x3124640c8031131 0x324644c8c52991f 0x39a3adc75b0e91 0xa5c4014c9598fe) (w 0x24cc22b88d0992f 0x207222bc91b1252 0x3224441481d8502 0x24c464cc19b0dc2)) (q (w 0x165c4994c9b918e 0x23e422b8c9d9252 0x327e31486f088af 0xce44744ca18a7e) (w 0x329651489529947 0xaea653c7550e79 0x39438b875100e6 0x1cbc1818b2901c2))))) (q (q (q (q (w 0x226445087a50f76 0xcfc1928a631136 0xa5c27585e10bc6 0x32a44018c909953) (w 0x132c14b8ca511a6 0x150c17886f49923 0x32a631186f2994b 0x32ae03987210ead)) (q (w 0x2312645cc911915 0x31dc645892b1452 0x1b7c19f88849917 0x32464e58824910b) (w 0x261a656c6d505c9 0x32be2fe895f0cd6 0x115e17e8c8b08ad 0x273a13cc2790d65))) (q (q (w 0xb324e7c5e50d26 0x1d543b74c8b8696 0x10409680e900e6 0xc0c59483770206) (w 0xa041ba4cb18576 0x32d625389889967 0x32de037857f09ed 0x1aca65cca7f09e9)) (q (w 0x38c4b04cbb8502 0x2c5265ec4d309a2 0x1f7c3eb4cbf8362 0x330e0cb82b89983) (w 0x2841724cc58652 0x332625585d0998f 0xc9415d4ccb8b02 0x6bc0d58960999b)))) (q (q (q (w 0x33462688802999f 0x28429545eb8bd6 0x335626b853719a7 0x291c2ff8b7f0579) (w 0x4c56e4b7f906e 0x33660cd8b7e99af 0x28a266dc5350de1 0x33764a989330b36)) (q (w 0x1c0266fc6931819 0x22043a489ef069e 0x303436e869b0d32 0x27c4624434f8b36) (w 0x5e24f8c8bd0dbe 0x134c38f81950406 0x177c14b88030bd6 0x1a6c3bd81bd1106))) (q (q (w 0xb0c60686dd069e 0x5e62cd8cdf13e2 0xbc412a832518c9 0x20c64588bd0372) (w 0xf1457c852d0ef2 0x1cbc58a8607032a 0x22843d88b6716fe 0x134c268889b1132)) (q (w 0x135c34989cf0dfa 0x6f629a85df052e 0x233433284b11761 0x232464f8a4d1182) (w 0x233c29a86f5037a 0x3374463859b02f2 0x1d5a0bcc95308ae 0x65403982070f26)))))) (q (q (q (q (q (w 0xaec45e822f183e 0x1bd4178837517ba 0x6f64518325052e 0x14dc0de86e1119d) (w 0x2ca407080e51146 0x1eec39783030602 0x22843d287b11476 0xc94380889b1132)) (q (w 0x115c463859b067e 0x5e414b895309d6 0x6f61bf83da82f3 0x2ca446e82f1115d) (w 0x291c4bb87c5059a 0xcfc41283250f42 0x14d437a89bd0106 0xa5c2ca859b1262))) (q (q (w 0xa442d42039452 0x3244101422f8ce6 0x5e64a9845702f2 0x26f2101c4d30e3d) (w 0x22f21a7c5950106 0x1bd404b82f1059a 0x228c57c853d0eb2 0x39407181770716)) (q (w 0xc0c180855b1652 0x1e5c3dd88010e5e 0x226c44c88a10f62 0x143c19f83250e02) (w 0x15fc262859b052e 0xd32071c8c71186 0x233c505859b098a 0xa5c46188c701c6)))) (q (q (q (w 0x5de2c48cc881c7 0xd3626384c90e2d 0x226c1c5c7a51049 0x1bc5018ad487b7) (w 0x13bc27689f88f27 0x29c2276c6cb0336 0x14a4496892f078a 0x240429c8c9f147e)) (q (w 0x267439684fb075a 0x1bc15e87a70f52 0x2874412485b8336 0x237419f82cd1183) (w 0x1bd429582f10106 0x13b442d88af0a7a 0x166c2ca82970982 0xcfc3e28ade89db))) (q (q (w 0x13b40cd85cd1912 0x257c0238af88b9b 0x30ac18185e10bc6 0x25dc3dc8731059a) (w 0xcfc41283250f42 0x1bd417888dd175a 0x17343c988af0a7a 0x169c14b819b09da)) (q (w 0x2444498859b0b4a 0xf6e1ed8c530b36 0xaf436584f10bfd 0xa5c0cd8c9b09db) (w 0x220c52388370db6 0xa5c66245cd8dc2 0x162c2c489868f73 0x166c2e6891090b7))))) (q (q (q (q (w 0x115c07183db18f6 0x188c4a640e382f2 0x17741ba893f0502 0x1e8452387310f8a) (w 0x23a419c8825064a 0x14f437886f505e2 0xa5c0cd87931176 0x24742bf84c511a6)) (q (w 0xf6c64c895087b7 0x234c48e8935098a 0x38e0bc845701c6 0x32120bcc7bf1141) (w 0x1a6c37f43db8b0a 0x173624e87ac88af 0x9dc03987550e91 0x2ca41bb80410206))) (q (q (w 0x40e15d830306ea 0x23423aac25f0e8d 0xc9465847939452 0x226c3d28297067e) (w 0x228439788990f76 0x239c17888b8915f 0x25dc3e282cd1652 0x209419287a1148e)) (q (w 0x20c37a8297067e 0x16844948535137a 0x23444a987930b2a 0x66c30047939236) (w 0x66c4e58bdc918f 0xcfc192810291bb 0x1eec3978103852e 0x1b7c441888d148e)))) (q (q (q (w 0x177c34d8cae9203 0x19bc25786ae9223 0x124c2d38900925b 0xcfc45786ff0e02) (w 0x24be00984069203 0x23444a98901129d 0x1e4e071854f0f26 0x104074825318fd)) (q (w 0xc0c18082bb06ea 0x1e9414b833f064a 0x1cbc44c87bb1136 0x1c415d49019142) (w 0x24d614b832b1263 0x272e2c5815f0ba5 0x27c6192815b06ed 0x196a4fcc4c30a31))) (q (q (w 0xaea501c5f50426 0x1bc5948a1d9496 0x319629c842c9763 0x2c5263dc545193d) (w 0x177c4914c7f834e 0x3a44e48206990b 0x322634189229393 0x1742645c539193d)) (q (w 0x1d6c04b4c998e9e 0x13d23adc2cd1856 0x2b2a1d2c4c7074a 0x1c7c64dc4c900d2) (w 0x257c39c885b074a 0x13ea64fc7450e92 0x257c39c885b075e 0x27ec64f4caf8e8a))))))) (q (q (q (q (q (q (w 0x77264fc6e11106 0x13d2658c25904c6 0xea54fc3ad153e 0xf9c2964cc587de) (w 0x33760508cc98a76 0x337e15482ab001d 0x24aa406c80d166d 0xc945d8492b8986)) (q (w 0x1c040418a1699c3 0x285e3d78899059a 0x14ac50b80a111cd 0x24a42ca84df0a7a) (w 0x291c4f78a630e02 0xcfc4128ce38f42 0x234414b8c91129e 0x339e0c1821e99cb))) (q (q (w 0x1c7c39c885b0749 0xe963a2895f0e92 0xeb454f85cf1571 0x1fb44cb806f0026) (w 0x1ea43b3872d0f4e 0x2a7e2d08b768b9f 0x2dde26384c915f1 0x3382674c85b15aa)) (q (w 0x254c67288b9067e 0x38e14b80e30f26 0x1c723c9c5a113f1 0x17744e1471d8bc6) (w 0x33ae3128a5e99cb 0xea439c806715f1 0x2ddc56584f5075e 0x19e3a2895f10b6)))) (q (q (q (w 0x2dda64cc5a51931 0x124428a4ced832a 0x28ae2d98a2a99df 0x13da678c99d0ee9) (w 0x334a679c4c900d2 0x146267ac4df0a7a 0x25fa67bc4cf008e 0x1b5430d4cf98322)) (q (w 0x33f625385d699f7 0x33fe01f84cf0a31 0x1d52653cca700e5 0x29640604d0180c6) (w 0x340e3d287bc94b3 0x1012682c4a70801 0x3a2683c4a70796 0x12ea684c135008e))) (q (q (w 0x6c44bd4d0b88d2 0xc1415280e892f7 0x1e409443058602 0x9e634882789a1b) (w 0x1b844418a47100d 0x338614b8ce0900f 0x2b8e14b832b15c5 0x257a687c1910579)) (q (w 0x28d43de4d1190b6 0x1a409c87549a27 0xa5c15d83030602 0x34560cd89108eab) (w 0x6c436f897918e9 0x10140de840692f3 0x1eec3e241bd8026 0xa5c1928b290606))))) (q (q (q (q (w 0x45c029807c9a2f 0x346e0e582e29a33 0x188268ec19b03bd 0x117c2e94d1f83a2) (w 0x52c2bc4d218bae 0x349668c85789a47 0x100a68ac6991a29 0x3842ae4d278026)) (q (w 0x34ae2fa86d89a53 0xcfc5704d2d8552 0x34a62c18d289a5f 0x1b62698c3c5143d) (w 0x2cda699c4e70556 0x38a69ac58b00e2 0x348c2b940e38e22 0x2fa468c8ac49a47))) (q (q (w 0xe3c20583bc9a6f 0x168467a89289a73 0x313c2bc4d3b8b2a 0xaec68083009a7b) (w 0x1f143d287bb15c6 0xc946978d170f8e 0x28cc37f854f052e 0x40a680c7010b4e)) (q (w 0x338c4bb87bb0f86 0x335447382cd142e 0x26f40418d011172 0x16542d389290a6a) (w 0xa5c3808a631466 0xcfc45784d909d6 0x40e07184eb0a9e 0x1e3438b85eb040d)))) (q (q (q (w 0x32ca457c0730ea2 0x340619f8cb3864a 0x3840728277115d 0xc0c69783750322) (w 0x2f7415d87b90602 0x22843d287bb0e5e 0xc94380889b1132 0x40c499859b067e)) (q (w 0x259a081c29709d6 0x22be26f87b98a72 0xe2e1c587c71a5d 0xf5a419c5451065) (w 0x18a452f49678fc2 0x34fe26185149a2f 0x1eec3aa4d41878a 0x239c4808969142e))) (q (q (w 0x137c69d853d126a 0x1684499892919c6 0x28a42cd85a70b4a 0xcfc1928ce11172) (w 0x38c14b81031236 0x2a4c3f340e391a2 0x1d5625584008207 0x29d2480c4cd0a29)) (q (w 0x211e34e83cd108e 0x24d626b84d918ed 0x174a514c0610a15 0x240263bc15f0222) (w 0x131427a43c7878e 0x12bc23286ae99c7 0x174409985d89a77 0x40e08184009a87)))))) (q (q (q (q (q (w 0x1cf26a2c16100e5 0x38c4a94d478e6e 0x352e68c850a9a93 0x11ac1de4d4d8aea) (w 0x18226a8c3911a9f 0xde26a9c5e90356 0x2f644fc4d5582c2 0x346a5ecc8151012)) (q (w 0x188c37b4d1b8552 0x181c36585149aaf 0x356e01487fe9ab3 0x1d146aec733002d) (w 0x358634186fe9abf 0x1aba6b1c3ad15f9 0x265c3ba4d6590da 0x226c2ef87969acf))) (q (q (w 0x2bf45398b3e9ad3 0x280650084f89ad7 0xfc25d4c19b1751 0x1cc26b6c3950936) (w 0x265c5d44d6f8e3a 0x35bc4af4d718f4e 0x35ce39687d09adf 0x39607280e100e5)) (q (w 0x35d605f87691035 0x35de0b6822d040d 0x268e37089a30575 0x35dc1804d7980de) (w 0x35ee028807c9aef 0x1bf26bec4c50ab9 0x127c53d4d7f8b5e 0x133457c4d818a5a)))) (q (q (q (w 0x316e36a8c5a9b07 0x10a24c2c5e51309 0xbbc0fb4d858036 0x9841674d878392) (w 0x4f44af42cf859a 0x17c40074d89891e 0x2aa6c6c5ef1b17 0xa644014d8f828e)) (q (w 0x69c5d94d918bc6 0x25f60ca897c9767 0x364e2f182990f2d 0xec26cacd670bf5) (w 0xd6418c4d9788b2 0x366e36682b89b33 0x20e43d28d9d8bfa 0x177c6b38ba89b3f))) (q (q (w 0x368e41b88689b43 0x1a0c2fd8da59696 0x5c41024da78bbe 0x279c36f425b84b6) (w 0x8fc19049e78d5e 0xe3c1fc4da98636 0x36b607985789b57 0x258265bc4c5196d)) (q (w 0xfe26d7c3d307aa 0x10b21cbc397092e 0x2a142024db18c5e 0x36d65de860c9b67) (w 0x19f6016802b0cf9 0x58a6dbc19d165d 0x1da45df4db9828a 0x36ee0a48362977f))))) (q (q (q (q (w 0x5845a78bbf1035 0x12742bc4bbf811a 0x4fc6dc85749b7b 0x25fa6dfc6d702c6) (w 0x1c46e0c3af0752 0x370e679819d032a 0x333a6e2c6350ded 0xfc26e3c60d0116)) (q (w 0x186c3108dc98c52 0x373653f85d29b97 0xa046cf87c706e9 0xa040ee4d9f8336) (w 0x374617986f49b9f 0x270c15e86cb1401 0xaf2500c19b075a 0x1c5a2e7c19b0b9e))) (q (q (w 0x1f2a6e9c5e10bc6 0x28dc1bb47cb8fde 0xc726eac161146f 0x2c9a6ebc1510296) (w 0x66c59a4dd98336 0x376e0ae85d8966b 0x196a6eec3450595 0x30ac37f4ddf8436)) (q (w 0xcb415c435186a2 0x169437e4de1833a 0xcbc1bb4de38d1e 0x14aa6f3c15f1bcb) (w 0x43c59b4de98a76 0x42459b4deb8226 0x4366f58377021a 0x117e22e845f168d)))) (q (q (q (w 0x42e1bc810b06e9 0x37b634785b30e05 0x286a4f8c33d13e1 0x15ca50dc6810bca) (w 0x176c36c4def8b82 0x2d465a88b4e9be3 0x25726f9c0930a31 0xe0421d4df58bbe)) (q (w 0x37e626c850a9bef 0x1d126fdc04101cd 0x74c3104dfd8d32 0x380634189b49bff) (w 0x2d3a2e7c06f0b9d 0x18ac37b4e038b2e 0x2b7e19c8ade9c0b 0xf2e2d983cb0a29))) (q (q (w 0x33e22d9c32f1261 0x88418f4931832e 0x86c1ad83209c0f 0x382e10d86609c13) (w 0x52706c48f0c0d 0x86c1904e0f9a8e 0x384e313861a9c23 0x3856197815f146d)) (q (w 0xae270bc1c70c3d 0x330a578c32d15e2 0x12c43594cc3865a 0x226c54e4e198502) (w 0x38763878a4c9c37 0xae270fc25506e9 0x387a710c17302d6 0xa6c4014e1f84c2))))))))) (q (q (q (q (q (q (q (q (w 0x389613881d49c47 0xa3a713c3590e19 0x4cc3804e2984d6 0x16fc38641338262) (w 0x361e3158d869c57 0x1462716c44d0cb1 0xb92717c4cb0b2e 0x16ac3804e31866e)) (q (w 0x38d61ac87089c67 0x1462718c0831c61 0x69c0fb4e378b56 0x2a8e0418aa29c73) (w 0x109a71dc27506e9 0x17842ff4e3d8946 0x1a4c37f4e3f8746 0x280436689c29c83))) (q (q (w 0x132c71b4a018336 0xc9414b89f49c6f 0x9f40cc81dc93eb 0x22c2d689f89c87) (w 0x391e2de852a9c8b 0x392626585970a29 0x6741604e4b879e 0x281c5004e4d865a)) (q (w 0x51c0564a01875a 0x393e2f68dde940f 0x130c500c06f1401 0x394e04680ba9ca3) (w 0x39560ca82990579 0x17f438f82390e79 0xb04366829b1bd6 0x66c72a83a9057a)))) (q (q (q (w 0x18226f5c4c309f2 0x261a658c1af1962 0x333c4af81dd0466 0x27043e08cf89caf) (w 0x1f046588e568f83 0x1d2a67cc5dd1262 0x395e4e983d3087e 0x25f61d783a912f9)) (q (w 0x284272cc5a10ba1 0x150406a4a11852a 0x39762a0807c9cb7 0x2bf272fc5ab0df9) (w 0x11e41de4e6193d2 0x398e091807c88f3 0x2cda732c96f17bd 0x46c18e4dc39b86))) (q (q (w 0x1cd400c4e67824e 0x395472680c119d2 0x2402674c06f02c2 0x9fc4c4490186fe) (w 0xeee20f83ba9cd3 0xe5e21683970851 0x1fde21e87f70ee1 0x1c44e58a7f166d)) (q (w 0x13646de8ac4966f 0xf840e7800e9b7b 0x239a735c61b0c32 0x257a736c8f915fe) (w 0x1bfc519813304b2 0x39c60e3861a9cdf 0x366c2ff4e738c4e 0x325273ac8390f4a))))) (q (q (q (q (w 0x158c2ad8137020e 0x39c1518802820f 0x257c3b8871f0e3a 0x414132873f0e92) (w 0x1c0424681370082 0x1236400855b1afa 0xc2101c4d10405 0x140a39fc47b024e)) (q (w 0x25fa3b8c4d70a6a 0x2a4c6ac4c958536 0x133c6e34d59938a 0x147434e86cb099a) (w 0x27145498d590a2a 0x39de157800e9b8f 0x12441ec4e79855a 0x39ee2d086fd0a2a))) (q (q (w 0xb9273ec21d0cbd 0x353a712c2e71c4a 0x19943234d4f92b6 0x3a0617786f29cff) (w 0x2b1c4124e838c62 0xe5432c4ac78336 0x17fc36682bc9d0b 0x3a2625985d69d0f)) (q (w 0x37406d80510165 0x343e14c8d0e9d17 0x38ca746c0590db1 0x2652747c4cb1902) (w 0x11e2748c8030f5e 0xe4c1de4e938726 0x1abc6d185fa9d2b 0x15e274bc4b1075a)))) (q (q (q (w 0xe4c1e04e9981f6 0x3a762618ba29d37 0x1b74441883716f1 0x356e6ad84b296f3) (w 0xc7a74fc0770a95 0x26942ff4ea181f6 0x7a417249a58dba 0x8cc1ba41e985d6)) (q (w 0x3a961cc83f89d47 0x2c92753c665164d 0xa041bd4b2580de 0x3aae22785729d53) (w 0x1aba756c3451329 0x209a757c4850926 0x4c54848278052 0xd1c34f86fe9523))) (q (q (w 0x266627389989d63 0x28ae54989ef1455 0x1462677c49319dd 0x1b62759c08b0b6a) (w 0x60c1904eb589ca 0x20c06a4eb786d6 0x3aee2618a0e9d73 0x1bda734c27b1cd1)) (q (w 0x4ec28c4ebd85e2 0x2b12760c7011d7f 0x216c39a4ec381f6 0x386e40a8e1a8e6b) (w 0xfca762c5370a55 0x166c54d4ec7872a 0x1a0c44a8b4a9d93 0x3b2e1968c66912b)))))) (q (q (q (q (q (w 0x17740d888450c11 0x1ce2767c3451d9b 0x137c5ea4ed18ce2 0x3b560d2818c9da7) (w 0x169c76bc3490e01 0x33f62d28cfc9db3 0x176276dc2310505 0xdea76ec46708c2)) (q (w 0x298a76fc2330472 0x17e458b4ee18692 0x1fac43681e3125e 0x175c416882f0f0a) (w 0x4c0b082810962 0x3b9603780c09dc7 0x1c0a5c7cb8f09e9 0x2c03e4ee796d2))) (q (q (w 0x3bae14a89949dd3 0x220c2ee88370bf5 0x1bfc130898a9ddb 0x177c7534eef8d3e) (w 0x3bc626086d89d4f 0x5ae2f1816b0bf9 0xddc1bd82570505 0x20dc5238d9c84af)) (q (w 0x2c6619c8b189de7 0x2e3e4fd8837171d 0x196a4f2c4df13c9 0x15042834ef5843a) (w 0x3be60c281d29def 0x29d277dc3f112b1 0x1a346884efd8b4a 0x3bfe004807c9a23)))) (q (q (q (w 0x3c06153835905c5 0x78a781c6ef01a9 0x27ec5a34f058026 0x3c2626b86d89e0f) (w 0x28ba579c15b15e5 0x31d2785c3450362 0x2f041714f0d8696 0x3c3e3b4880e9783)) (q (w 0x246c4a987931251 0x3c4603b805e8f27 0xea503c057140d 0x15c6c74ab7956e) (w 0x3b1e24d8ec69b1f 0x3662673c26d19cd 0xe046cb4d99854e 0x39f62fa8e7c9b2f))) (q (q (w 0x31a2630c5f118c1 0x179458e4c698da6 0x39fe2ef8e7e963b 0x21ea638c4db18e1) (w 0x1bec071487b8726 0x3c4e08b803081c7 0x36da43ec2ab10f9 0x19946d34db78cda)) (q (w 0x3c5600d81f89b4f 0x22e278bc26b03f1 0x11c41e04f1999c2 0x2b3278dc4290856) (w 0xf3c1d684b10206 0xd7c38441038986 0x20945258cb29e3b 0xf4c3db8ba49e3f))))) (q (q (q (q (w 0x130c3ae86d107aa 0x3c8e5a788b89e43 0xbbc190818303a9 0x3c9e09183349e4b) (w 0x2b52794c1c505c5 0x2e126e6c1611b9a 0x11dc2c94cf199e2 0xccc2bd85730236)) (q (w 0x125423484bc9e57 0x46c23985929e5b 0x3cbe796857b0ae6 0x3cc626381951301) (w 0x3f2799c5dd0bf5 0xac2c94f3580ae 0x15cc08d80fc9e6f 0x5341b14f398af6))) (q (q (w 0x3cf60cd88be9e77 0xfc279fc46d08a5 0x127c52a4f41889e 0x3d1601e87169e87) (w 0x319a7a3c1d10c35 0x53402f4f4982b6 0x3d36052800e9e97 0x37ea7a7c07900bd)) (q (w 0x37ee2b0855b0272 0x12b625683ab0801 0x35a641cc830db9 0x14a27a8c0770136) (w 0x17745694f5387c6 0x3cd60a38f349eab 0xe41f8800b0159 0x29c1754f57806a)))) (q (q (q (w 0x3d6e315861a9eb3 0x3d7624d839508a1 0xf3c5ef8bbd0a39 0x267444e8a9e977b) (w 0x3d7e137821e953f 0x19743848f618bea 0xce45d24f6398be 0x19647b0865c9ecb)) (q (w 0x3d9e1a287029ec3 0x29a27b4c58d0af1 0x262a7b5c6891dce 0xae25b4c70316d2) (w 0x1eac16581dd06da 0x20d441f89770f16 0x6c42ee819b0bfe 0x30ce0a88c329edb))) (q (q (w 0x3cd27b7c0510155 0x27942b98f718236 0xea7b9c4df0af6 0x1c1c530815106be) (w 0x151400e4f758e12 0x3dde31484270846 0x3de62e88c771ab5 0x25327bdc4e30155)) (q (w 0x170401d4f7d868a 0x68a7c0c5bf1eff 0xa5c4ae4f838492 0x135c29b85089f0b) (w 0x163c2c680309f0f 0x18641f28a549f13 0xf9430f4f8b956a 0xae27c7c6251f1b))))))) (q (q (q (q (q (q (w 0x3e460ce89c10472 0x17fc08784650e79 0x258a7c9c2b9057a 0x3bda7cac4c70992) (w 0x17d40074f9780ee 0x3e6e18b8f5e9f33 0x37727cec2110631 0x3a8a7cfc29f0352)) (q (w 0x28cc35042398472 0x16ac5d14ea38dfe 0x3e8624f86209747 0x1c3417582ed1125) (w 0x24a27d1c3591e02 0x73c1b54fa589ae 0x934237867e9f4f 0x3ea636989b70cb6))) (q (q (w 0x3e127d5c4351311 0x86401d4fad8bca 0x35561408d548433 0x1ca634987291629) (w 0x2d0a7d7c35f0e19 0x2d0e2bf83ad1972 0x32e629f862f17e9 0x1bda7d8c1c1001d)) (q (w 0x3ece31a853f05de 0x727dac53513fd 0xae27dbc2f105de 0x3a525c3751496) (w 0xc27dcc4e509ce 0x3eee2b980f3088e 0x15d27dec4d9158a 0x15fc5654fbb9f76)))) (q (q (q (w 0x1adc1274acb898a 0x19e41274fbf8d7e 0x3fc2268fbf0522 0x3f0601c80370062) (w 0x37f27e1c1c905cd 0x130c3ae469b8d36 0x3f1614486c49bfb 0x3f1e069811502c5)) (q (w 0x3f2663784e10a61 0x3f2e010854701b1 0x3f360e8835f05c5 0x2f24eac01313a9) (w 0x2f600986e71486 0xa3a373c5ef001d 0xa3e0fc81f70486 0xea521c7150e15))) (q (q (w 0x30f60e785f1187a 0xa327e7c44f0cb1 0x91e36486c1048e 0x3f4605384e30a61) (w 0x10927e9c26b0d8d 0x3f565ca85330932 0x3f5e4ed80a71b19 0x18827ecc3ed0c41)) (q (w 0xd5c01d4fdb8be2 0xfbc7efc3551fbb 0x3f8e7ec800e9fc3 0x3a7f2cf591b1a) (w 0x2741744fe787da 0xd8405182ea9fd3 0xec1f48fc88147 0x3fae3168f8c9f93))))) (q (q (q (q (w 0x3fb631683e112a9 0x31628580c50a05 0x1f27f7c1c505d1 0xea7f8c50910fe) (w 0x1c5a7f9c35f06c2 0x7141754ff5832a 0x3d4e2998f529fef 0x18827fccff30e15)) (q (w 0x3c2f78fc905c2 0xd7c1b08c3d198a 0xd846624c3d8e1a 0x30f47e8870d06be) (w 0xec0e88f58987b 0x149c6304f598556 0x3f960e882eb1fca 0x3f9436a82a91fc5))) (q (q (w 0x17142e18f5903a2 0x170c7ba870518da 0x28a261ecc3d18db 0x311c4a54a298afa) (w 0x8fc1104c479172 0x52c15383211866 0x2ea43328da4847f 0x3f9604c82fa9fc7)) (q (w 0x74a7fdcc6f1729 0x3d241bc4ffd84e2 0x57c0b08e0e9e93 0x142c03089a29c1f) (w 0x36f43d685789fff 0x3cc427a500189b2 0x3cc64e18cf309f6 0xeb441b89fb1606)))) (q (q (q (w 0x33c62f28cf0a007 0x3aaa802c6970c11 0x25bc4c54eab89ca 0x401e2c78be892df) (w 0x40260a380570165 0x402e0a681470641 0x4036018844718bd 0x403e4a58e611289)) (q (w 0xefc238840b0941 0x40462b984d90782 0x239445b8eeb124d 0x404e3d788830dba) (w 0x1c1a80ad00f129d 0x406638a90178b7e 0x1b624bdc29512f5 0x1cbc41f501b89b2))) (q (q (w 0xc5c0eb8ed4a03b 0x15dc31486350da6 0xccc1df802f0ae6 0xd6415680390782) (w 0x407e00685bf2032 0x3a5438386351f81 0x15cc36c84410302 0x136418b830d01e6)) (q (w 0xab4004901f1b7a 0x248a7e0c5bf2032 0x245a80cc92515fa 0x407e48e89151ad6) (w 0x252c4a98d6b1289 0x408e2ef89a4a043 0x15cc812c5952041 0x3a9c4a250279cfa)))))) (q (q (q (q (q (w 0xccc0069010a053 0xe841998e7d204a 0x35844a850259f82 0x27bc44486dd1286) (w 0x26fa815c835132e 0x29cc2fd49bf8d06 0x25042ef8701205b 0x17c436c502f929a)) (q (w 0x3f041d09026a063 0x4062813d02509b2 0x168481750338b42 0x4052817c94d124a) (w 0x409c22690358742 0x2514394893ca04f 0xab436c472992a6 0x17ec5398b1aa06f))) (q (q (w 0x254c49489450cca 0x40e65f08a739296 0x2f7a0ebc1d70319 0x24a44a2893d153e) (w 0xa44127503b92a6 0x1684492503d8072 0x1684490503f929a 0x254c2d08928a083)) (q (w 0x239c14a8f6ca087 0x40f27b6c93d11a2 0xc431a8b419682 0x342b98441077a) (w 0x36f418680f3062e 0xab4813902509b2 0x242c81d894aa07b 0xee45a08030a077)))) (q (q (q (w 0x127473e903b0c6a 0xc5c7e0903d0b72 0x40c46de830d01e6 0xab4813902509b2) (w 0xe41468b8a9683 0x40964d289509f83 0x3f04808c5bf2021 0xefc01784710c66)) (q (w 0x2d0400683c10666 0x409e36e893a9f83 0x347e0862f077d 0x3a2c68c4fc19682) (w 0x404a81ec50705ee 0x58c81e49d793ae 0x1084319852906b2 0x110424d83bd083e))) (q (q (w 0xdc00685bf2022 0x404e6de80f309b2 0x27bc4a28e411279 0x41163708881207b) (w 0xcdc823c953129e 0x110422683bd0c4a 0x404c26c800d0ae6 0x253a824cb411f82)) (q (w 0x226c51d904b8dba 0x165419b904d8e02 0x2d04809904f92a6 0x232a809cfc12092) (w 0x2c7c49e50498336 0x2d9c4858929128a 0xcdc4a987011136 0x39f43118be10c5e))))) (q (q (q (q (w 0x13642b985b90b2a 0x18bc1de846b2022 0x3f045a0800d2026 0xda42df8576963f) (w 0xf04199802d01fa 0xe401b800d0012 0x130c4924b41963e 0x338445a4fc1922e)) (q (w 0x2b84458501391ea 0x1794304505191e2 0x36c08e807ea0a7 0x61436c40d981b2) (w 0x341de50558c42 0x252c57e8944a0af 0x416e20f8506a0b3 0x110407e811720ae))) (q (q (w 0x242df85731b7a 0x2d0426c8b1f006e 0x415e0c789a49683 0x3f282ecd4911f1) (w 0xe41b4505f822e 0x2c7c5a0803720c3 0x15e436b818c963f 0xec52a80fd04de)) (q (w 0x5242bb4b418012 0x2d065a0906382a2 0x4052832c00d077d 0x1c1436381a50c6a) (w 0x3f42bb803b04d6 0x1b7c4a850678012 0x265c4f788890e02 0x26944a75069906a)))) (q (q (q (w 0x15e426f85caa0d7 0x3f42bb865920ce 0xb45a0802f0012 0xe841e0833320c6) (w 0x2c7c832841b001a 0x4196137865a9683 0x1bfc81f86892081 0x34f42b9503f8e02)) (q (w 0x1b4c1e08333005a 0x2d0600680091682 0x2f842ff903d1069 0x634630818f12a6) (w 0x1b4c01d8a5506b6 0x15dc2b980f9062e 0x40f673e82ad066e 0x25244678da71285))) (q (q (w 0x1c0444d8a3b0dba 0x28b651689529b4f 0x2532820c94f0b2a 0x25464a889471cc2) (w 0x419e01d835b209d 0x19944a5506d82a2 0x20e482c506f928a 0x41c64a987011136)) (q (w 0xd6c836862f0b2a 0x102c81e81510076 0xe8419983bf1cfa 0x2d0458f800d066e) (w 0x40f61ae803a9683 0x85c0c6506d86b6 0x41d682d83bca0e7 0x400407e905f005a)))))))) (q (q (q (q (q (q (q (w 0x2d0426c800d0012 0x17d48325077806a 0x2e2a83bd07720f3 0x1c4c37a4b8b84d6) (w 0x524562507b85b6 0x39944a5507d82a2 0x242c4a2893d1252 0x420629083f0a0ff)) (q (w 0x22e4473808d1779 0x251449e89291296 0x41dc01d4bbd9216 0x41de58f8b4120fa) (w 0x419a841c2ad2061 0x2c7c3d6857320fa 0x419e83b8b4109b2 0x252c38086652059))) (q (q (w 0x3db43188953128a 0x419c818902d97c2 0xab41aa83370742 0x13643d685730b2a) (w 0x2d0483e803b06b6 0xec83c9077163e 0x2c7e58f8b4120fa 0x2d06205838f077d)) (q (w 0xf0a833c4710d8d 0x21da83bc41b08e2 0x21de1df83c30016 0x23e483cc82511a1) (w 0x421e505903ea10b 0xe483d85230b95 0x2bec4a55089806a 0x417c06e4afb928a)))) (q (q (q (w 0x1c42845c057015a 0x41dc363862f0e0a 0x423601a887704d6 0x24a414e84c31435) (w 0x24f44a588e711a2 0x18d447c89451236 0xd7c2dd90350c52 0x1b6250dc03510ee)) (q (w 0xb7c847c00f0726 0x15e45a0852d00ae 0x15cc2e5841f0666 0xd94199857910ee) (w 0x15cc50d80350072 0x286e1998fb90af2 0x286a82fc05320bd 0x3ee42bc8573211a))) (q (q (w 0x253250dc333163e 0x41a46d3894715fa 0x413682689529b4f 0x29ca834c3cf1bf9) (w 0x15ca539c9450bbe 0xec846c5bf1f72 0xccc83183690666 0x423a50dcb1f1436)) (q (w 0x3ee42bc80fb062a 0x286c848c333163e 0x424e18a86d89437 0x93a84ac62b1bfd) (w 0xcc412750978342 0x1afc31981a12133 0x11ac1c89074a137 0x52482f84d90ae6))))) (q (q (q (q (w 0x12ea83aca1b2002 0x2b1a84ec41b08e2 0x23e44a288d10cca 0x2df42ed862b1296) (w 0x3c02d90350db2 0x42861c98bbaa13f 0xd7c363909f0016 0x1c1484e803b04d6)) (q (w 0x40040a490750b7e 0x41d650d84d9163e 0x427436386e90e21 0x428e349893ca13f) (w 0x15c05650a5928a 0x42a61c783f0a14f 0x136401c87ad0ae5 0x417c80050ab9436))) (q (q (w 0x172c363871117d2 0x42ac1358039213a 0x286c83e907506d2 0x16541d09020a15b) (w 0x42c6053800ea15f 0x42ba859c40b2151 0x41f41b490ab215a 0xea83ad0751436)) (q (w 0xe4400750ab8b72 0x42d619b904ca15b 0x18da847c4d9211d 0x423a85bc7110d8e) (w 0x2c7c80080fb062a 0xd8a50dca1b20ea 0xb6c06e50758072 0x1794599508f81aa)))) (q (q (q (w 0x2d7614b8b5ca173 0xc285dc0e311dd 0x42f603c8331049e 0x363a85fc0e311f1) (w 0x430629885290a7a 0x239c49e8cbf11a1 0x139c74c4cbf928a 0x430e01d849d1d33)) (q (w 0x43164cc90ad0ae5 0x3d82863cc731ec1 0x15cc62e8e9b005e 0x418c863803b1f72) (w 0x18d44eb50c98666 0xd7c85e818f0342 0x3e5c135826f066e 0x2b144e685cb09b2))) (q (q (w 0x102c283905f00a2 0x176c223800f083e 0x4194863895b1a9e 0x41f426c83a10072) (w 0x275e58f8a1b2192 0x15d46a8905f20b5 0xea6a7c4d90ae6 0x432483e84d912d6)) (q (w 0xda44eb8b1f1436 0x2c7c50d90c920fa 0x139c2ba49d793ae 0xea82dc149001e) (w 0x3a61fc4e7187e 0xc5c2bc50c992b6 0x432e32c865d0da6 0x3a848d09113ad)))))) (q (q (q (q (q (w 0x433e75590cd9332 0x43464eb8a1b163e 0x141c7b789cd0b95 0x354420f840b1f2e) (w 0xd6c1aa90c92196 0x275c50d8b1f0072 0x4344848907d09b2 0x434e2df803aa193)) (q (w 0x3a86acd512195 0x2c7c86a90d7876a 0x434486490c31436 0x275e848907d13ae) (w 0x286e08d814901f9 0x253a58fc83715f5 0x424648d89291d76 0x2c50d84e50af5))) (q (q (w 0x249a864c3331576 0x222436e8919168e 0x434641e89970e5a 0x2c2df8ff31775) (w 0x1b6286ac4e5001a 0xe42e5852d05be 0x13941b4836502a2 0xd9286ad0d502a2)) (q (w 0x41842e542df85be 0x286c86a857aa0c3 0xf0c00584e5083e 0xccc5a08abb1d36) (w 0x1c5286ac9d708ee 0x1c1c5be86290c4a 0xd43d6857b01fa 0x43542c784d90072)))) (q (q (q (w 0x337c36c50d993ae 0x5243d6857aa1b7 0x286c2bd50dd806e 0x253c6ea88b8a1bf) (w 0x60435f824f0646 0x18942fb87070316 0x58c86d908f0e76 0x283286dc33706c6)) (q (w 0x4262870c94f163e 0x1b642fb818b0302 0x18a41b1829119be 0x436486d862f0c6a) (w 0x163c23b83bd0842 0x275c7c484fd0a02 0x426686a84d921ba 0x4264005839121bd))) (q (q (w 0x426686a84d913ae 0x43662ed862117c1 0xec13586c721c1 0x436e2df870502a2) (w 0x2cc871c0d505e9 0x439402c90e2a1cb 0x207446850e38db2 0x23e4473893d1296)) (q (w 0x6041278323103b 0x18d431490e30bee 0x4282871c3bd0842 0x58c871800b001a) (w 0x9bc135835f0d8e 0x436486d803b0dea 0x16fc8598a55213a 0x42640a887050b76))))) (q (q (q (q (w 0x163c26c84770742 0x43547c484fd0a02 0x3cd42bd509993ae 0x436487050a18a5e) (w 0x9ac13887110d8e 0x93c41c8b96a1b3 0x254c81f83311136 0x2f84135826f066e)) (q (w 0xef486c862f0c52 0x426461b8f890742 0x427423b8d3909fa 0x2e5e4eb90d50072) (w 0x2e5c86cc00b21bd 0x435426c80390f5a 0xa2c82e4b9793ae 0x43641de50db8d8e))) (q (q (w 0xda286cc4d91aa2 0x435426c909921ba 0x2e2c1b44b97972e 0x165484c90b49717) (w 0xb7c80d50b5972e 0x14b484c862f1d2a 0x435426c84fd216a 0xb7e4eb84771a72)) (q (w 0xec16f908906c9 0x11dc69c85b90a5a 0x426486a84fd09b2 0x42d45cb815113ae) (w 0x42645cb815120c2 0x163c27e90a085bf 0x137c23b83c31aa2 0x2e5c20f8528972f)))) (q (q (q (w 0x137c4eb84771a72 0x16e4863803a972f 0x275c5cb81510ace 0x43641e14b9785be) (w 0x25e4468506188ee 0x23e4473893d129e 0x422619b8ff312f3 0x30e44d886250c66)) (q (w 0x418420d84771a72 0xea84cc9d705be 0xd841af90a19872 0x435602f800ea16b) (w 0x253c45c83251ba9 0x15b402f4dd591f2 0xc9440e50d98daa 0x18d431490e391f2))) (q (q (w 0x34e484c90b50e76 0xb7c830841b08ee 0xaac02f509993ae 0x34b40a68149001e) (w 0x18bc1b28b8b216b 0x421c4a750e589b2 0xb6c0f8818f204a 0x1b542b6863900be)) (q (w 0x431c0078c290bb6 0x428452a826b20ca 0xb6e19b8c391406 0x431c007907b21b1) (w 0xb6c501836920ca 0x42648728365216a 0x13642808f89076a 0x107c210841b2192))))))) (q (q (q (q (q (q (w 0x11dc69c83a120c2 0xb6e5cb82df13ae 0x5442df8ff306c5 0x159c863815106d2) (w 0xb6e16f89d705b6 0x24a449e8bdf1295 0x2e2a16fc9451216 0xd961f98037092e)) (q (w 0x2e2e48d84c31251 0x5442dc8a550c41 0x40966a488fa972f 0x1394005844f21bd) (w 0x421e51e8d54a0f7 0x19621ddc4fd0775 0xc2c12750998ace 0x85432d430b8626))) (q (q (w 0x428655d89d68627 0x3db285ac5bb186d 0x1b62864c6250c66 0x43661ad82910616) (w 0x1cea86fcbe121c1 0x16fc61c50e59f02 0xd6c86490e49873 0x11dc1d083bd06b2)) (q (w 0x22e2864c9d705b6 0x439649488e71dd6 0x439e1ab90ab186d 0xdac0a681510a5d) (w 0x113432e50e9a1ce 0x411c10a90eb8076 0x4352823c33706ae 0x682876c6d50bea)))) (q (q (q (w 0x43b418950ef855a 0x53407c815121ba 0x1c447e9904706d6 0x3e2428084d905b6) (w 0x189420d90c92142 0xc4e4eb8477077a 0x43a42ca8e4f2041 0x16846425047972a)) (q (w 0x32164a9902121c2 0x1b62870c2ad001d 0x43c62f690ed9cf2 0xef431c9047190a) (w 0xc4c26c83a11a72 0xb6c85090c90776 0x4372189c9d708ee 0x18cc1de504782a2))) (q (q (w 0x31cc2b389fea1bb 0x254a874cf8921d2 0x22044f7903fa07e 0x405487483372096) (w 0xe8469c83bd0c5a 0xc4c86e83bb05b6 0x275c85090c908ee 0xec2df84a08627)) (q (w 0x43261ad835d2143 0xe441c79077209e 0x139479582db0626 0x85432f50e98626) (w 0x1af424c8706a1e7 0x43261ad90c90076 0x4104849d0930af5 0xb6c19b90472192))))) (q (q (q (q (w 0xe4c1c7839109ca 0x43a47c490f30626 0xe4c1c882db13ae 0xd6c86950c98626) (w 0x411c795904f21d3 0x413e16d831309ca 0x14a2850c35b2141 0x25225cbc4e5172e)) (q (w 0x406475d894315fa 0x2bf448a50f5a1a2 0x43d686890f5122e 0x254c817902b2065) (w 0x18dc8508b972042 0x13f41da906f097e 0xcdc1d090c9209e 0xe3c1c889d708ee))) (q (q (w 0x13944ad90470726 0x381a189c2db0626 0x93a5cbc355054e 0x1282703c26f04d6) (w 0x18bc1de502ba1d2 0xd54873903ea05f 0xcdc58f88991eda 0xd647b6503397c2)) (q (w 0xef431a86292066 0xeec16d83a11a72 0x275c23b8313205e 0x40be8558fb48777) (w 0x3db2540ca81001d 0x85432e844d1fbe 0xef47c486350c52 0xc4c16d83a10782)))) (q (q (q (w 0xeee1dd89d708ee 0x40ce27290e92125 0x2f8458f8843197d 0x13948198bd512a6) (w 0xf0c31786350c52 0xc4c4eb84770742 0x139482383930722 0x2c7e16d83bb12b6)) (q (w 0xc2a65fd0e91361 0x18c413586d921de 0x256c8238cbf06d6 0x275c58f8bd51f12) (w 0xc4c1dd84e50726 0x16542bd430b85b6 0xcdc703902d061a 0x32fc0f686f4997f))) (q (q (w 0x9c431087130c76 0x2f5484a41ed97aa 0x7b48178cbfa076 0x3e241da830b2066) (w 0x275c1d08b1f09fa 0xe3c1c8800d0626 0x256c27290470726 0x25020f6c2db0776)) (q (w 0x24da16dc9390d26 0xb6e16d86890d06 0xc2e47c8ae11171 0x89413986130db1) (w 0x3f45e380090076 0x3da435f85c10b7e 0x1c24386802d005e 0x18946a883bd077e)))))) (q (q (q (q (q (w 0x24a41e7896c8627 0xeee485893d129e 0x275e1448273034e 0x16ec004803b044a) (w 0x40446f7857301fa 0xb401784771ed2 0x35441de83bf0c7a 0x234258fc1ed0626)) (q (w 0xe845bcc94f16f2 0x3da63198def97c2 0xc4e0f68313163e 0x15cc6a780370f59) (w 0x239c19c8978963f 0x2f845bc497991f2 0x1894816c63316f3 0xe8418984d9077e))) (q (q (w 0x40be19f88f28627 0x3e22819c33f11f1 0x11dc2b9503fa1b6 0x2c7a827cd51077a) (w 0x106c1898711207e 0x417281fd04f1e56 0x177c2ff50a18c66 0x200a855c8f31e7a)) (q (w 0xd2c47345138a26 0x429437e50c991f2 0x1b7486dc88113de 0x40ba87bc94f21cf) (w 0x40be38086fd2146 0x253c36e888113de 0x417431390f6a147 0x40fc189859512a6)))) (q (q (q (w 0x43de0e882eaa07f 0x417a87cd0c92099 0xd2c46c50fb8296 0x3c0e5803aa1fb) (w 0x42841df50ff85c6 0xc4e189903f09b2 0x17b43848d5117f9 0xce4473503f8c4a)) (q (w 0x23e4184c3092143 0x2b34485510197d6 0x4402881c929127a 0x440636e88830f76) (w 0x1ec43f58d051749 0xc243ae87bd099a 0x24ec49383cf0672 0x440447b890911ca))) (q (q (w 0x37c79a82eb17d6 0x176c36a81fd19ce 0xb401785950b76 0x413c32c865d0af2) (w 0x40fc1d08d51077a 0x43fa184c1ed0626 0x141c03d807905f6 0xbaa682c02d0782)) (q (w 0x19742bc826d1e6a 0x426a87fc3330076 0xc482f85790cae 0x341487f83b90a0e) (w 0x18cc4b586d90bea 0x17043848309083e 0x337c0f683130e1a 0xc24319903f12f2))))) (q (q (q (q (w 0x3a184c1ed0626 0x31cc01d4d059406 0x1c342e0903f8ace 0x43fe0f6870ca137) (w 0x7b455d909b1f11 0x34e41de841b1872 0xc26189830908ee 0x106e6a88b610c79)) (q (w 0x426e2b990fb0af1 0x14b436c80a71f31 0x3cf44f088f0a203 0xe844f0cd4911ee) (w 0xc24189841b0c4a 0xb8c7f2800ea20b 0x34140184fe585d6 0x427a883c0ed01ee))) (q (q (w 0x87c28380390512 0x426c62780090cba 0x11ac1df904f0af2 0x4374319802d005e) (w 0x427e1848313220a 0xef486e862513c1 0xc241d0909f08ee 0x17d410c865a8613)) (q (w 0x427e028800e93c3 0xccc32c51058a5a 0xc24884c6d309b2 0xd1446a43098626) (w 0x442e38a87088627 0x400428385c120bd 0xc2481a510d963e 0x43e687c8952a21f)))) (q (q (q (w 0x2c7c80090fb0a0d 0x2b46568894e963f 0x429a87dc1c70c41 0x71417182eb05da) (w 0x27a430050a78076 0x196c136803a8c03 0x17b461d85c11852 0x18e4205905d0e1a)) (q (w 0x443c18481ed0c7e 0x17b46a88658a223 0x7b452151138c5a 0x83c32d4a438612) (w 0x445e0b18e5aa22b 0x24f44a986891825 0x304e4a7894b1252 0x3cac205841f13fe))) (q (q (w 0x44448898a430c6e 0x22e2521c309221e 0x2896494891b144a 0x442a88cc9e1001d) (w 0x87a88dc30903da 0x172c10fc65d0072 0x3cd462780090a5a 0xb401785791a46)) (q (w 0x447655d83c10666 0x446288fc5f52209 0x4452890c03100f2 0x16e401d9121223e) (w 0x3e242b38c72a23f 0x44741dc911f0a0e 0x16e401d841f0816 0x444c31b8a432236)))))))))) (q (q (q (q (q (q (w 0x4476184910f2222 0x447e4788c4911bd 0x1a244718c4911e9 0x44746094c49a23e) (w 0x443c88891132236 0x16f4609511d8612 0x444c521911b223a 0x442488783092222)) (q (w 0x35ac4714309a21e 0xa745d34a4391c2 0x427a609c4c3174f 0x318400751098bea) (w 0xa74472510f8076 0x2ac40888a0ea223 0x446e19c88e2a227 0xc288ec2f701a5))) (q (q (w 0x9741035121a22a 0x1aba103c3070606 0x7c2119c6b30466 0x1eb2181c01f05f2) (w 0xc1e2ba85790b7e 0x2472624cc490df9 0xcfc478492b9256 0x285626f8a14a247)) (q (w 0x3a651cca311f5 0x38c479512580ae 0x44a607188f4a24f 0x3a72895c49f07e5) (w 0x246449386930bca 0x409c36e89431212 0xcfc4754e9da1b6 0x1a4c4f58a48a04f)))) (q (q (q (w 0xb8c06182ea93d7 0x246c75d89288187 0x252c5d7890a9d77 0x2fca5d7c93d1252) (w 0x1a245d64bf38362 0x254c4428928a1b7 0x348c5e3488591f2 0x1ac2896c6d70af2)) (q (w 0xa04340883710d2 0x252c468894515f6 0x44be5f0906f127a 0x17740cd89f71049) (w 0x18d447c893d11a2 0xc241d083bf13ef 0x232641288c8a263 0x27de18483a113ed))) (q (q (w 0x141c899c6e90e11 0xef423b9135a136 0x44c44fb84d91aa2 0x44d24fbc1ed0612) (w 0xef41df847709b2 0x7b44fb86291aa2 0xdc82f49f78612 0x136484d90010f5a)) (q (w 0x238c65988bca263 0x44d631a905c9967 0x44de4fb8309077e 0x3b3a89cc1d105c5) (w 0x2344473913b8d12 0x417289ec93d1296 0x44fe184863513ee 0x450626c909b0a0d))))) (q (q (q (q (w 0x172c004821f16f9 0x15cc2bc8d23189e 0x11dc26c91410a6a 0x35441de802d005e) (w 0xc2489b89f7227e 0x311601c8c44843f 0x44a445f86831fc5 0x417289bcd49224e)) (q (w 0x27dc184821f0c56 0xc2673e800e843f 0x24f2839d0730075 0x25125ccc94f1732) (w 0x17944f5513f8bbe 0x24a44a2890b0dba 0x27ae4a78953127a 0x237a8a1c21d0641))) (q (q (w 0x3df44715145868a 0x252c34189529efb 0x234459a8944a28f 0x452614a8da0966b) (w 0x87c1d083092029 0x189480ac33309ce 0x40528a5c4d9077e 0x66c468501589b2)) (q (w 0x13647b483bea29b 0x87c184914b202a 0xc2626c833309ce 0xb7a0f2c1e504e5) (w 0x41ca16fcbaf150a 0xc6c60b856f0942 0xc6c07c86d70da6 0x87c0f6800f066a)))) (q (q (q (w 0xccc83b84e70dae 0x18d40d2802d1682 0xc241e0802f077e 0x2ea445e430989b2) (w 0x443a542c29511c6 0x73401d4f698b7e 0x3df280ac5f120e6 0x35ae4a88da71ad6)) (q (w 0x35ac4a18d791165 0x254406e8a43052a 0x305c191816305ee 0x165480f86211662) (w 0xab480a49518be2 0x3da44a8800e9487 0x3a64691857300fe 0xb420f84210c5a))) (q (q (w 0xf041df83331682 0xc2410f81ed0742 0x2cfc3418a2680ff 0x2546841800e877f) (w 0x87c03f900101f6 0x66c508407f8612 0x289e4a188cb11c2 0x360a5a0d14d2045)) (q (w 0x360e4af8d6b899e 0x25426d3cb41129d 0x1fc3128d511d32 0x1b6203fc309043e) (w 0x3da60078951855e 0x1fc10f85ed0612 0x407e74c800ea02b 0x106e31286270835)))))) (q (q (q (q (w 0xec839c0f90641 0x4054156821d20ef 0x7b403f8c3b1c9e 0x3cc018407f843e) (w 0x40562b9857508d6 0x16542dc8e9d12a5 0x452e2e6901e9d3b 0x453e10f8309218a)) (q (w 0xa1c13981cb1ed9 0x3e0410b8319066a 0xc1c07982ad0742 0x453c03f81ed21fe) (w 0x454681a821f0612 0x85c0df828904e5 0x18cc6a890110076 0xc1c07c903522a2))) (q (q (w 0x453c184821f03da 0x45461d0900ea023 0x413a8a9d14d0bfd 0x1fc18483a1205a) (w 0x1fc6f75155a06a 0x455e07983349bdf 0xc248aa85cd0af2 0x37bc86e802f043e)) (q (w 0x16e44f55159a06a 0x456418c82170076 0xab40f68def0c66 0x40d403f9011229e) (w 0x87c8aa85cd1a46 0x6fc139407f8612 0x26647cc865a9bdf 0x40467dd8f99842a)))) (w 0x453e03f8309043e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(20,224855228514332),(25,222656339492894),(51,841835799856399728057218514974),(63,614089594743031565641498271938),(74,23576045938027306682605586),(81,9408663734191356371091),(94,4464440851152175808532),(97,7010587004609114611861),(98,8117526774614708134039),(108,65289816507423682427240584),(113,11275329595),(114,83419239239165634297397269),(129,4169428083102863499337),(131,57491017589530227767376192838092308498),(133,175926021586973),(134,12545227169837714227229),(153,210015244001311),(172,1585318751249883161),(181,195720317820963),(187,1585318751585804361),(188,3137851),(190,1400997),(222,6653437517734143567478510691098649),(235,4665513812750333806467795175899299),(240,1333127614860410888),(242,70426939548029912150778021),(244,8597038522895112151190),(246,1062977619862528191),(256,856686849419560108617013616683),(257,218259165700130),(259,6369414459848786694579663816376346),(268,1058459173606678686),(271,8707912661913830965434),(279,4132561623149539852316),(281,1657386792661942317),(282,175926021562405),(284,175929175818285),(286,1121523314097201315),(287,579423343010606505986220114079),(291,9445818460806795608232),(299,96725281694003295951323168),(301,1342104577746755623),(307,128452426897000134244384806),(316,13577375657530682105897),(327,72544109294885952004866184),(359,1396146124410445846),(360,70126220478393933774643225),(365,1080992568865448047),(367,8855491124151589601348),(385,614078712491936917093268881560),(386,6369374840931900075437192479227932),(387,77077655067571434596901018),(388,8707912661914770514114),(389,175934343938110),(393,837769594772381754),(408,1548474),(409,14228742341),(422,213860716535842),(423,1121514519010205719),(424,14094708658021262049327),(425,210015244181535),(434,42208019500511218624274671951200903354),(435,1121514519010992287),(453,69822948122649),(454,128451984265228652957433923),(459,574473699433001614905490047112),(461,70730351792736862132076698),(466,6896229738623997239905925789351954),(477,1117019165788012582),(479,4685981960860928294960),(483,1540282755446284355),(485,12618144951404268740681),(493,1531273906789957709),(525,74962293209729257149620421),(530,65289853509024612403929224),(540,32342123319906909152313362),(555,1720444883825049647),(559,1531271707766693965),(570,130306155331784),(572,130305551278274),(582,567654461237064957555474871973295283519509),(598,1477242805352472646),(618,123313754401981196552126482),(628,981902380739748003),(630,13135468935901245489188),(649,15385025962469889556503),(693,1017935026519105714),(724,1540287703517159503),(729,169330495340573),(742,128657827389637),(743,382846103856685081),(757,1878059874593038386),(768,66527701794852),(775,13208440772759499882534),(808,7343049350197241128486661276581930),(828,16108069098),(829,8670987632625430446243),(830,15906717853),(845,1751970081485447198),(848,33854018603831621241389086),(858,1657386792527724585),(872,237501088940082),(883,127008828047506),(892,1153058407294771353),(907,213859441066002),(908,3984938119419493122068),(909,118788325313796579814244370),(910,26374594578),(911,218257487577106),(912,220456510832658),(913,220457182003228),(914,224855362748446),(915,423388948346871833),(916,1144042963648364582),(917,3615976216347537866788),(918,3514709),(919,3547457),(920,227055728476210),(922,145691532501036),(923,3252489),(924,213310356422684),(925,140204377506014),(926,217708402933788),(927,130306960498860),(928,222656205258780),(929,124825206662251983023669283),(930,213860246470686),(931,27203708840586732533669906),(932,217708537167902),(933,129660910084843282132140099),(934,127243058445614023782727747),(935,210015244394575),(937,3219733),(938,1477223013874712644),(941,51509836397080758508651464891606171666),(942,3615985224646304251954),(945,3449113),(947,3514649),(948,3547417),(949,3186971),(950,3219739),(952,1121517267924459716),(953,119989208398040966321684498),(954,233103042428978),(955,3186983),(957,3252519),(959,3350823),(962,3449129),(963,3481897),(965,3547433),(966,3186987),(967,3219755),(969,1540370724900470806),(971,231453774987314),(977,2531625),(978,3449141),(981,3547445),(982,128656686538949),(984,3449143),(986,2810167),(987,3547447),(988,9187519002281500098761),(989,3416379),(991,3547451),(992,881445952768691939758376714258),(997,2695489),(998,210560637960224),(999,3383643),(1000,235302065684530),(1001,3514711),(1002,3514715),(1004,3219781),(1005,3252549),(1007,3187015),(1009,3252551),(1013,3449161),(1014,3481929),(1015,3514697),(1016,3187019),(1017,3219787),(1019,10441334570166161858626),(1024,3416411),(1025,229254751731762),(1027,66523809259540),(1028,3449173),(1030,3394592769463409852436),(1032,1342104578082299938),(1034,3449175),(1036,3219821),(1038,8855473085561676562492),(1039,129207784521901),(1041,71032730817084561135534275),(1042,20670013481),(1043,192969391308828),(1048,3514721),(1049,1121523314298650777),(1051,3416421),(1052,3449189),(1053,127558852821031),(1056,3023207),(1058,197370860912702),(1059,4685936919366223913033),(1062,3416427),(1064,3481963),(1066,1121523315104096440),(1069,216060276678700),(1072,71032620136623418419798216),(1078,3481969),(1079,8670987650769654341845),(1081,1860040527677186103),(1082,1080993118353457354),(1083,7822320315492702863515),(1084,74962256293718162717081766),(1085,1080993117480984771),(1086,968378385838825619),(1087,972894631594852509),(1090,139652339548281),(1091,8043753310768959422660),(1095,127558852591811),(1096,1004420376862843026),(1097,1004420374849577106),(1098,4685981960860928032809),(1099,129206710722738),(1111,9187519002281768575177),(1120,20871340073),(1123,195720318058537),(1124,1387235140342431803),(1134,66524480495657),(1152,1540282755446251587),(1160,7220852289221612606357741884391452),(1173,1144031967324389459),(1174,202317723713613),(1175,12101424440460393652249),(1176,2804202359321729925138),(1178,139652272644191),(1192,124258908332179),(1194,8560329690579088072873),(1195,7969961829224420925593),(1196,8560329705973257412771),(1197,129758144274627),(1198,66527030820914),(1199,215509513912350),(1200,2877989338365145890834),(1201,31132717844420014532444178),(1202,68312389428000567644946627),(1203,14462634706242028232770),(1204,1720444884026351671),(1205,9408897944465281007823),(1206,66527366266918),(1207,66527836299302),(1208,2809977),(1209,544987237797478470),(1210,195728975896674),(1211,3383607),(1212,1117019163908817064),(1213,544992183921860649),(1214,382843903960907794),(1215,2804202360970796040210),(1216,25692477869171840758489106),(1217,1062978719374139562),(1218,1612350796187099174),(1219,216059135492124),(1220,2878034374362090684444),(1221,196819964190758),(1222,3615971712746970824724),(1223,129208120131762),(1224,3800452668132514504777),(1225,11437445230550093021225),(1226,11437373172956055093273),(1227,3481957),(1228,999920078253678739),(1229,140202162479263),(1230,3481959),(1231,2941239),(1232,31133049939862585220587543),(1233,66524480421908),(1234,66527030706212),(1235,8191345281054270775475),(1236,2941225),(1237,1616818657256849444),(1238,8744747603266966757530),(1239,1630363545428901930),(1240,140204444623070),(1241,129208120066218),(1242,1630365194897940522),(1243,129206173786275),(1244,127558852403363),(1245,1724912746170343449),(1246,1121518367436087446),(1247,4685981960860928237641),(1248,195720318345252),(1249,1603335349118509092),(1250,3383655),(1251,31133455732197361558257684),(1252,17614096474918247351157474233877225490),(1253,193520355418141),(1254,968391031363518614),(1255,4685954936513512489010),(1256,3137879),(1257,108211478892380371997573199),(1258,4464440851153048338457),(1259,5030634338325680553560535754686633),(1260,2695465),(1261,1040449725718405270),(1262,195719982514212),(1263,229255087161380),(1264,1062978718501462174),(1265,13208364209366475857993),(1266,1148538315932745878),(1267,544997684701659216),(1268,2924665),(1269,9372063010810337345736),(1270,544996034964373574),(1271,3383679),(1272,21475319839),(1273,572023680713678910),(1274,59380540596265),(1275,77077728913094523718484154),(1276,1540282755446382614),(1277,3416405),(1278,3394583760616230035526),(1279,999917878962200774),(1280,382851053202513945),(1281,129758144077987),(1282,3984960641266122113097),(1283,117658147291287),(1284,972895731105456151),(1285,3137657),(1286,3407993),(1287,544986138151632964),(1288,66524480462884),(1289,544969643463589910),(1290,986406529182982294),(1291,1030031402612741356131510050866),(1292,210015244476478),(1293,995400533492850834),(1294,176475643199508),(1295,968391031162069145),(1296,1121523864994226360),(1297,1058466323385409690),(1298,1531341535278465092),(1299,9150639002939575582780),(1300,959382182504931349),(1301,1860056470931521615),(1302,139646097670206),(1303,170428463505446),(1304,170432825581606),(1305,210015244378174),(1306,3448953),(1307,66524614721568),(1308,2498843),(1309,3449209),(1310,2629943),(1311,1153058409979502793),(1312,4464575988282216226838),(1313,8523323606392395554974),(1314,69827109437534),(1315,3416373),(1316,13208364209366475923529),(1317,279256165601640484),(1318,1153058409979633880),(1319,3137877),(1320,544997683627786313),(1321,3394583759515912765460),(1322,113262516822174),(1323,1585336893997539360),(1324,1391629878721413128),(1325,3137889),(1326,572017632124567584),(1327,1044962122311327945),(1328,140754602877135),(1329,210015244443710),(1330,1148521271623344282),(1331,1044962122311065769),(1332,1612358493171146790),(1333,196819494158374),(1334,1612345297286537254),(1335,196819964190790),(1336,1612358493171146822),(1337,1144046262452666436),(1338,1720444883556876367),(1339,8080529691030267969683),(1340,169328481959956),(1341,1035941177416278213),(1342,1531270607113969684),(1343,2892117),(1344,67103463608383189422661794),(1345,8707921653169563066538),(1346,13135162744458602962995),(1347,1585329197550215200),(1348,106397278551262328584126496),(1349,13208364211565834723401),(1350,1157564758922961065),(1351,2941285),(1352,10920981438528873594905),(1353,3383639),(1354,28413151353713250492006420),(1355,38387564200847579160395849),(1356,4685936913318104604734),(1357,210015244501047),(1358,210015244443703),(1359,1616862092798517335),(1360,1121523864993988761),(1361,828762948695810071),(1362,129208187412678),(1363,1720444883825385527),(1364,1720444882482847799),(1365,1396207697866973234),(1366,1585317652476911648),(1367,8523224525002509672598),(1368,544982289659494420),(1369,6789226075724801400982),(1370,1085494518957547686),(1371,8560329705973458780318),(1372,10330505466592283009044),(1373,121510263562434),(1374,1044962122311327951),(1375,1044962122311000227),(1376,70126220762173494508462216),(1377,819753549076562071),(1378,999920078253891738),(1379,59380205051945),(1380,1387155418501234713),(1381,66526561083412),(1382,12618036868861838114889),(1383,213859441205282),(1384,136346690404420),(1385,1603340847549161545),(1386,1531274456545771545),(1387,1040455772227027113),(1388,153937332346902),(1389,20670013476),(1390,153933305790472),(1391,175925820317728),(1392,175926021677081),(1393,169328750338073),(1394,175925551824927),(1395,170428463505430),(1396,170430141227039),(1397,175924880646176),(1398,1040435979809480854),(1399,170427993604118),(1400,1441321209710395437),(1401,351322555464122401),(1402,153933574250518),(1403,175925887369241),(1404,216058464321554),(1405,1603413424443506756),(1406,195720653922372),(1407,1396148323769270310),(1408,2547993),(1409,195720251088973),(1410,3136320333084090449948),(1411,3431477249313136279586),(1412,13208332681418425950249),(1413,959382179283705925),(1414,1396148323769270294),(1415,11437373171306787651609),(1416,1477228511432826888),(1417,1603340847549096009),(1418,1612358492768493606),(1419,1657386792527667248),(1420,170428262178838),(1421,1720444884228071511),(1422,1612358492768493638),(1423,4746660793811798592015280780124346),(1424,579422437386256546727319847066),(1425,8634112169872106864802),(1426,3984938119419493163033),(1427,66527702040612),(1428,175926021685273),(1429,210015244476475),(1430,70730351788226115544473747),(1431,195720318378020),(1432,1040455772025577635),(1433,544989436820758578),(1434,128654135730284),(1435,423388948346871837),(1436,544989436686442532),(1437,9187302805307043135638),(1438,8080624266071344644251),(1439,1720444884228071518),(1440,92367097782340),(1441,3357699281317467390025),(1442,12987016785233059700809),(1443,1531274456680013892),(1444,1531274456948449353),(1445,1657386792662171689),(1446,1022436976006627531),(1447,12617996332616565317657),(1448,13909268417776233930777),(1449,193520355475481),(1450,3468402264857372975129),(1451,66526762467353),(1452,495455339551440964),(1453,128658297348243),(1454,172627486793754),(1455,1612349146650828835),(1456,129758144553162),(1457,1724929240522702916),(1458,3615944684551599964201),(1459,3449191),(1460,4685968447312394436646),(1461,3137847),(1462,1585329197550370889),(1463,13208364209366475661353),(1464,1387155417830031385),(1465,1121523864994128056),(1466,195728975347780),(1467,216059739791394),(1468,1117021365884747844),(1469,195720318345257),(1470,128658296758419),(1471,126038486647647109917327396),(1472,17181958207),(1473,169328817659940),(1474,1612350796187099206),(1475,129206912049330),(1476,1144051210657792216),(1477,14363033683),(1478,1616854396015837264),(1479,1878060424416108612),(1480,2892119),(1481,70730351788226115544768659),(1482,1040453574143418569),(1483,579413671530262612657850040474),(1484,1117019159948779614),(1485,210562785706016),(1486,193520221159449),(1487,1585329197415997465),(1488,33249260510085932840009798),(1489,314470019238996674107950121033),(1490,767553957406875633023147499570),(1491,38386863152508585210470425),(1492,195720653922345),(1493,1612349146651091017),(1494,210015244632123),(1495,12102145102722234908740),(1496,382840057213894681),(1497,828762948696006695),(1498,1044962122310951075),(1499,1657386792460558377),(1500,4685981958111276613694),(1501,8338874179505261658258),(1502,594281949503896141948328804446),(1503,3468379745759724494873),(1504,115459204999272810784219246),(1505,1477242805889343558),(1506,1531274456545697812),(1507,837767947586076827),(1508,71032767638504118662086810),(1509,71032767724088456044175514),(1510,9187523502580377649304),(1511,3800470670434248237076),(1512,188574767890526),(1513,1441214007192395801),(1514,124258908332215),(1515,855786745819873430),(1516,127242910916704578211946521),(1517,1603343596327903268),(1518,169328817692708),(1519,13208377722364716834889),(1520,15705358435),(1521,8338874184453332582546),(1522,1017928977594400950),(1523,8191322758108935610527),(1524,1121517267924459668),(1525,12483739699),(1526,3615976216347537907753),(1527,9445818460806795616425),(1528,140754602647727),(1529,1396172513293557801),(1530,1148554810352271576),(1531,1144036913717919918),(1532,12617996332616565530703),(1533,12988048106798344429600),(1534,9482711950605160300746),(1535,8523251547150365376681),(1536,107606351922296704683540516),(1537,981901272838471763),(1538,7969898738139854856261),(1539,140202431144126),(1540,7969961829224622350486),(1541,8670825501939333480611),(1542,69827109437531),(1543,1720444883825385566),(1544,9445854480257496055977),(1545,38386863152510234477912089),(1546,193528878317600),(1547,855787295844130979),(1548,8560262138230790037575),(1549,14228349077),(1550,12617996332614753345561),(1551,1396146124410462255),(1552,1058473471284797641),(1553,3468379737511575207961),(1554,1540282755714834502),(1555,1540300897656692806),(1556,129208120033446),(1557,1396176911071592495),(1558,193528073011232),(1559,1067481766225600674),(1560,132507057873052),(1561,1004406083547447455),(1562,1044962122310148135),(1563,999919528296767686),(1564,9408897943914786971846),(1565,1062978720179642575),(1566,140203236450487),(1567,71032583247640517277892755),(1568,13758865564),(1569,14832795837),(1570,139652943757487),(1571,12102145059831818010665),(1572,115461271246282647860666462),(1573,195720318378052),(1574,1720477324451766366),(1575,1004404981955256466),(1576,109411956125732189210689610),(1577,210015244501051),(1578,1035950524204638402),(1579,1004420376862851223),(1580,1085494518957547718),(1581,8670879544034813395106),(1582,8670987650768714547362),(1583,1085496717980811420),(1584,127006881996963),(1585,8892393612350565425328),(1586,75264192528649149941842056),(1587,4169328977519896150044),(1588,8375794705192021311634),(1589,8560293671679284551816),(1590,1148544913539522743),(1591,140202699579566),(1592,7969961830873486770324),(1593,1062978718233125037),(1594,1396149973305188390),(1595,193520354959381),(1596,119861129764959),(1597,1153058409308299417),(1598,1540282755714834454),(1599,1612380484343259239),(1600,210563054059570),(1601,66527366365234),(1602,9372063014109140664388),(1603,186922681647181),(1604,8634040066642900017238),(1605,1153058409308414153),(1606,179774580604946),(1607,38387010757986372278476850),(1608,8120655913),(1609,53881573171241),(1610,2804202364819757875228),(1611,229254751731771),(1612,1720568580225597519),(1613,66526628192275),(1614,14631485535),(1615,299607182058628102668637421596),(1616,1153058409308397769),(1617,1144016572148334655),(1618,1153058408100192409),(1619,25390246315180194898550802),(1620,1153058409979633848),(1621,25389877335262724433813522),(1622,1022421581367271574),(1623,841824919265624663074185379860),(1624,108209781791925588034134052),(1625,96722920826073209880666166),(1626,24483552081083509158166556),(1627,186923084324889),(1628,1148554810352115913),(1629,1657386792661942313),(1630,27506124907062259125338139),(1631,23204115262115257778403302864294080535428595040418),(1632,2679109),(1633,169328146489385),(1634,1040449724778659998),(1635,7932955736791659724953),(1636,8523364151435908554902),(1637,1585318751988457545),(1638,169328750510100),(1639,31132717844412317951049746),(1640,1878054926790713394),(1641,8191327264458147291289),(1642,999917329071923353),(1643,1261048030589820950),(1644,126038486647647109917327401),(1645,1153058409375523029),(1646,8523364151435908800665),(1647,13020618931),(1648,46733405413401),(1649,1531274456948449348),(1650,1603338097897578532),(1651,102266125508775),(1652,102770059122647514673905689),(1653,1085494518957662409),(1654,216059739791397),(1655,1540292101295194191),(1656,4169446102448839639090),(1657,186923151433747),(1658,9187478468235586101401),(1659,1540282755445907475),(1660,487343506080444590341741575926080321323026),(1661,127558852436134),(1662,1585336893124976672),(1663,1540282755445858323),(1664,1441221707330707497),(1665,2580789),(1666,1062978717696237714),(1667,1477228511835529224),(1668,1270064574820999191),(1669,114912791191752),(1670,66498779238544706291056787),(1671,169327542427668),(1672,279808000370438408770792292382),(1673,2580601),(1674,881451695461622613920129990684),(1675,1121523315976626377),(1676,10403119253),(1677,855785096552505507),(1678,162730472685576),(1679,1040455772025577647),(1680,193520355352608),(1681,990912328639266975),(1682,8117553796212875002005),(1683,12101392913613734617113),(1684,12765570287405265018909),(1685,129206710583459),(1686,129206710624419),(1687,175930383753241),(1688,968391030155190343),(1689,124259512279187),(1690,186922815889437),(1691,75263823616291722141278360),(1692,128106796474565),(1693,1657386792661917765),(1694,552187756521978178479307587730),(1695,1540282755446382662),(1696,1540340480276619349),(1697,193520221159455),(1698,10182981049200192692242),(1699,145690391314460),(1700,17047027771),(1701,8117526774614708150424),(1702,67103500542409781875867800),(1703,576947161807529617883995259038),(1704,13624737989),(1705,1612349146650714147),(1706,1441214007326613529),(1707,1121528813870317752),(1708,15237506057474258165830),(1709,33852911673072115048087580),(1710,213310087823369),(1711,2878016359962641629193),(1712,1720444884228071486),(1713,1603343596932210761),(1714,1914091971422290000),(1715,196269402898482),(1716,210563658039346),(1717,216059874009122),(1718,117661368910023),(1719,124824616492546812467724306),(1720,169882130669609),(1721,187473309876274),(1722,1544752266052026376),(1723,6369414459848860486064506487029797),(1724,544982288182951961),(1725,85772108750997),(1726,12765570287955625025562),(1727,1720444884026613839),(1728,569519823655680271254642270358),(1729,3210107310478574501918),(1730,70125667436420724566597785),(1731,9187518980837935972488),(1732,1765463285496799278),(1733,127008828309650),(1734,15504007314),(1735,100065961246871),(1736,27985068067),(1737,28253503523),(1738,486442641329258546),(1739,1459212463790161989),(1740,1148521271623344298),(1741,169331434946596),(1742,1603450799382822948),(1743,508966135682007081),(1744,508965587268288553),(1745,3023205),(1746,1607847196761096233),(1747,136350717009988),(1748,855786745484386458),(1749,1035945575865442501),(1750,8117553796212875288733),(1751,31133049908326391303356434),(1752,75264524574546076341141640),(1753,1616836251590639624),(1754,1544791303614152742),(1755,23891632173),(1756,14966595740),(1757,860289795624386715),(1758,990912328840634522),(1759,990912326558556316),(1760,3136257265096450080786),(1761,12544200349122673811493),(1762,1121515067961442473),(1763,1022576859644949536925567754265),(1764,75264229494198190269325506),(1765,75264155684703897294225574),(1766,423388948212629529),(1767,1333127614860410916),(1768,1153058408301404313),(1769,26106159122),(1770,136351925338174),(1771,1004406083547381919),(1772,66527702040617),(1773,1585317651738239001),(1774,1396185707164614694),(1775,1062978719843836079),(1776,20669939757),(1777,210015244656719),(1778,175926021455901),(1779,21475344413),(1780,8191322758109136625814),(1781,881516078029444208515036291092),(1782,14093884491595019575358),(1783,7010555477762724143267),(1784,14094319715),(1785,12617996332616565317663),(1786,66527634800690),(1787,12175256455500821782597),(1788,990912328840544404),(1789,7018411948854286449054533474811925),(1790,3615985224646505578546),(1791,69823804902878945012416674),(1792,1630372891680661546),(1793,12617982821817683206169),(1794,1121523315305283753),(1795,8707723493685574607012),(1796,9408897926320587399322),(1797,1058470170803527855),(1798,13208364209366475989071),(1799,342297763620593673),(1800,8670825501388973662362),(1801,1085494518957285542),(1802,8120680477),(1803,1044962120431952041),(1804,1657386792661884969),(1805,188574767702071),(1806,1148554810352263384),(1807,175925887361063),(1808,169328817528867),(1809,229254751731731),(1810,69520023853916902279889046),(1811,140202632241335),(1812,131954214576300),(1813,140202431078590),(1814,1062978719844098255),(1815,188022595969046),(1816,828762948696006679),(1817,1720444882751512638),(1818,140754602647735),(1819,1540300897656692758),(1820,8560118005452407636007),(1821,175933739221052),(1822,8560194582591139020881),(1823,195717969240100),(1824,1720444883825385534),(1825,162730741145638),(1826,12617982821817884336153),(1827,8080646800015889784982),(1828,188022595969094),(1829,1540287703517159497),(1830,20669898772),(1831,1062978720179380399),(1832,391859901724696601),(1833,10330568524683647590420),(1834,20669816852),(1835,39190504949886482228739043525603127154102753591363),(1836,1585336893997506640),(1837,64382716206256697879199880),(1838,8006846305221964112018),(1839,1720444884026613847),(1840,66528037658692),(1841,103914050592914),(1842,4464621031426389368905),(1843,995399983804268701),(1844,4169315483214023999516),(1845,8560329705973458854034),(1846,1396218151280459814),(1847,14463967798669093511201),(1848,1044962122311000233),(1849,1085494518957334697),(1850,231451761541156),(1851,106665178718370),(1852,13020651699),(1853,7748727318113949533057877208006722),(1854,1062978718233223331),(1855,1630365194897940554),(1856,1153058409375260841),(1857,1153058409979240617),(1858,1062978719843934403),(1859,1603450796698271764),(1860,871611341558249396141625507872),(1861,534854781291855223646099546248),(1862,124258908037267),(1863,4685914397519326462002),(1864,29621892683356498238521369),(1865,130307363242181),(1866,124808261599429),(1867,4169459615997574684745),(1868,990912328102273171),(1869,124808798503109),(1870,5152346128317656790451792561955016),(1871,74961407666922430445822099),(1872,8080520683831013228691),(1873,945824577541351404649922805790),(1874,1035952723227951303),(1875,66528037658660),(1876,1441214007192395808),(1877,1058467972988494019),(1878,11437553330685045260313),(1879,1657386792527847503),(1880,210015244574767),(1881,12618144951404268347417),(1882,124259512377522),(1883,5152195083914909636979437472039066),(1884,7969714099905478328343),(1885,963886876610756676),(1886,1121523865061089433),(1887,12617996332616565383199),(1888,115465033918152339079446559),(1889,8191345281055881388179),(1890,8191322759759008047254),(1891,126457461932231),(1892,210015244476471),(1893,4169328985766367576092),(1894,4685968447310246895657),(1895,572017632728244265),(1896,1747458785142210588),(1897,1017933926738911415),(1898,68310876623829394643009699),(1899,210015244501023),(1900,25636626463),(1901,11216124833512066236456),(1902,193521361985568),(1903,175929175679008),(1904,210015244443679),(1905,508958439838654489),(1906,1261054627055607816),(1907,1616862092597116990),(1908,107212853936277),(1909,1396163717401862169),(1910,207265190436932),(1911,1720571878760570927),(1912,15168061523),(1913,229255422640164),(1914,1062978719843836067),(1915,8117526774615043678356),(1916,819753550150434983),(1917,4706091024657542326584349174341795),(1918,210015244574799),(1919,89620667891861),(1920,1148520721666203814),(1921,616564566319127896384810942600),(1922,10920801280799883427865),(1923,1878051627987542084),(1924,124259244089522),(1925,1396185710385881129),(1926,1396185707433091110),(1927,2793753),(1928,64383048328715367900954771),(1929,112161730027669),(1930,70125113957525223174881433),(1931,70124745022643199228035208),(1932,83568588472379),(1933,70125667485961969869537416),(1934,140754602614959),(1935,62126568202281),(1936,255045270243748640802382209074),(1937,12618257545243579269175),(1938,41376886793488085464959554867162308762),(1939,12684984469),(1940,7010591510958326538409),(1941,999919528028291269),(1942,16107839691),(1943,8855437074908613066961),(1944,7221379647748785893827884867944492),(1945,195720318345284),(1946,102265051635863),(1947,121510263619757),(1948,67103463608383188885553298),(1949,860289795624386711),(1950,102265856147493),(1951,1053963822665654466),(1952,71032472540147332377280711),(1953,1004412131129745566),(1954,213864877146146),(1955,1044962122311065775),(1956,792315780285699278718835720220),(1957,63475652987732343903125651),(1958,968380583385489559),(1959,64383048328717017235505299),(1960,65289927318509556979671187),(1961,8191322759759008489673),(1962,1603340847884705865),(1963,7896107292886314451095),(1964,69823399110542519071654035),(1965,1121523315976249510),(1966,119860459299015),(1967,860289794953273506),(1968,8707921659766834151596),(1969,5192928280801351725911869157114012),(1970,767553957406875633022946172978),(1971,1720444884026638391),(1972,1017928977527300258),(1973,4685981958111276548134),(1974,126456052383812),(1975,819742003801809045),(1976,121508518387863),(1977,77077212341207866380173498),(1978,140754602877111),(1979,75264155603631956639121576),(1980,7139685507467339227586915228549141),(1981,7933050311282644942999),(1982,1144046258962169919),(1983,1148540515224502446),(1984,140202699612334),(1985,12684927138),(1986,66527030820923),(1987,968391031027605652),(1988,121510733455532),(1989,72846340961487381234966686),(1990,1044962121036144806),(1991,1085494517682479270),(1992,1603450799047196717),(1993,980556116875652175360547979300),(1994,31132976175410885589000222),(1995,8117526774615043678355),(1996,584378731125947130271006941357),(1997,860282098304696475),(1998,7010609527555859259555),(1999,1396185707164540963),(2000,1040455773703495846),(2001,631414104466799863026458869906),(2002,14295916630),(2003,76775312801574203954585758),(2004,72544220096955831746379939),(2005,264946674347497482404600463388),(2006,544994385696800827),(2007,140202632208559),(2008,873798944366583954),(2009,1121513418693992617),(2010,1121518367436087494),(2011,136901614297225),(2012,14698569890),(2013,71032583247640519694049452),(2014,71032583247640519895376044),(2015,77682376290325531360313508),(2016,1080981572541087827),(2017,8523224525002509721750),(2018,8892393620597372215465),(2019,55616417571542299204288648),(2020,9408807858725817925782),(2021,5030567484122876373856105905963156),(2022,9408879910273146044591),(2023,1062978719844098243),(2024,999917328065290387),(2025,9445818463005819003055),(2026,571993285771895304358878273672),(2027,8523418197381021769911),(2028,1040455773166526630),(2029,127006881923235),(2030,927846539149631662),(2031,113262516986039),(2032,8523364145387923792055),(2033,62129789820969),(2034,614076899398386930474187800738),(2035,1040449724778561682),(2036,7010591510957521100953),(2037,1040445326866325670),(2038,8523301092793580413097),(2039,7010591510958125162646),(2040,7969952822025031712914),(2041,140201558532279),(2042,213859441090578),(2043,7010587004609718722710),(2044,1153061707239243959),(2045,9408879927317589729454),(2046,860287595661549730),(2047,66498779337643686885818418),(2048,8634067138824910708890),(2049,126034464739460212029202476),(2050,13208350698567593484326),(2051,9187464955237546303636),(2052,117659959255191),(2053,842270998262964375),(2054,8892389113699948134556),(2055,131957099798596),(2056,584378731125947130272080740539),(2057,8855274908481676288062),(2058,67103500542408131735937196),(2059,140754602909903),(2060,13135162773048992120900),(2061,124259512524978),(2062,2924865),(2063,8117553791814291906722),(2064,1144046262451683396),(2065,66527634685988),(2066,139650460352638),(2067,900822188578897983),(2068,128650981548068),(2069,5172556729540163436510176932749470),(2070,74962293200720958181679172),(2071,14094366441083222614110),(2072,127007687327907),(2073,12483289151),(2074,136355549888709),(2075,124258908332195),(2076,9372026982013318381636),(2077,9372026982013318381768),(2078,1148531167496462510),(2079,584378731162845122018858606750),(2080,139654621552702),(2081,17047404639),(2082,1053968765165707326),(2083,8634062630276407222431),(2084,128654135607333),(2085,3080440),(2086,139654620495934),(2087,8191340772507579359426),(2088,11806952137353191014462),(2089,1612349146919657510),(2090,1040455772831006883),(2091,90717830266948),(2092,195729177788484),(2093,67103500542399335240056991),(2094,17047175336),(2095,102265185853589),(2096,67103537435890781596934330),(2097,990912328102305951),(2098,1062978719843868847),(2099,9445818463005617725616),(2100,31133455840301347754287154),(2101,136346019069988),(2102,140201558532283),(2103,16108044397),(2104,9372026982004190380094),(2105,8080529691030267969695),(2106,932350138709885086),(2107,66196289538246061134823594),(2108,20670906427),(2109,71032583252144118314819770),(2110,990912328840503455),(2111,8855491124151589601401),(2112,8228225251256720482498),(2113,127007687401635),(2114,20671053992),(2115,1400681610680279065),(2116,77078171621434346637312168),(2117,4381530368947414688892457042763912),(2118,9408830389920309264546),(2119,65289041739672835490742408),(2120,1117010369559887940),(2121,68312500148999056084426939),(2122,616564568016525613482655465634),(2123,71333560125763489681965218),(2124,8707921672963121455323),(2125,8117553796212875280533),(2126,128107132076229),(2127,106663500767381),(2128,12214329403),(2129,9150639029329062781022),(2130,128658296529007),(2131,529900603504439915668638515355),(2132,963883583378350277),(2133,13135135725059861676090),(2134,111613651992722),(2135,1144046262452740293),(2136,968380584794800279),(2137,1049456374747553989),(2138,1148538315999994054),(2139,628948502065701954619470053552),(2140,4464594007628528132146),(2141,963872586113998934),(2142,4787176090580609573917170106278035),(2143,12483625087),(2144,75263823593768775060996251),(2145,67405731997299143102152851),(2146,67103500542408131735937186),(2147,8707921659766834151599),(2148,102266796236863),(2149,71335294317890092899229883),(2150,8191345281054606319778),(2151,8670969634721742938274),(2152,13172092278998179741764),(2153,1148540515224240286),(2154,63475763668198435427893396),(2155,959377234770280594),(2156,42374010728325080449711114990290010276),(2157,1720444884228038715),(2158,8892380094404589273257),(2159,1117024664688574532),(2160,106665178718354),(2161,1080990366889853096),(2162,1396233544444084286),(2163,1053968765165707358),(2164,9408843900718117511326),(2165,8707921669111542005918),(2166,124258908389563),(2167,102816351060133),(2168,1058472920119525563),(2169,8707921672961711890605),(2170,74962256307222364193259588),(2171,8523251546600273993878),(2172,1144050657277689950),(2173,1040455772025512105),(2174,7822239212209657339963),(2175,9408902455211935359173),(2176,581897108391433735659549286578),(2177,12618608891992795234386),(2178,65289927305006456960729237),(2179,71335294313378246397517979),(2180,1058470720022175893),(2181,140204377505982),(2182,42373889026438005247400865327216107706),(2183,8523323612441722732690),(2184,1116992771199557683),(2185,544982289659494429),(2186,1062978719843737773),(2187,527423211087881405179851079816),(2188,8707921661966058504338),(2189,1080963973643755579),(2190,614073271809167750806910435464),(2191,115460902113240587350884446),(2192,8707921672961846010012),(2193,1035930177400258623),(2194,106663500800151),(2195,1053944578661408874),(2196,1080966176425631856),(2197,1035950523265114306),(2198,8117553791813754970268),(2199,1080992568865783876),(2200,70730278001253668527489173),(2201,1148554809815277758),(2202,1144051210187776186),(2203,9372026982010365214847),(2204,8523251547150365376687),(2205,572019281995685929),(2206,1080990366621302911),(2207,1917027),(2208,8117553799512148492474),(2209,8670825501388973564058),(2210,1035927978377003071),(2211,139654083764331),(2212,508965587268329513),(2213,579423344117555273294792843426),(2214,1376293),(2215,614089594706088537898178093250),(2216,131957100421241),(2217,195724344836164),(2219,986392234793730203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2226271,get4 s2226271 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2226271 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc07d8e092185 0x53c02f51558b82 0x450e1569142a2b3 0x456e2bc83110cbd) (w 0x48c00791592185 0xc8410a821b0062 0x456c2b891431cee 0x15c473b831aa2b3)) (q (w 0x453c10f81ed203e 0x302e1568c0aa2bb 0x1fc10f81ed22ba 0x1b542b88bc8a2bb) (w 0x450a8afd01f1793 0x45628b0ce7d0ae2 0x45748af915b08d6 0x87c0f6914f22c2))) (q (q (w 0x3da203fc07f0612 0x87c8b083091792 0x87c8b0901f03da 0xc2410f901103da) (w 0x40460c586d89ed3 0x173480f82ad0632 0x40541568f9ca29f 0x87c0f6914f218a)) (q (w 0x75a7cecf690612 0x20e457d41d797aa 0x453e16d86fd1136 0x2fc28accbe112a6) (w 0x31041de515b8e1e 0x30e0618f6ca2bb 0x107c31a85071cc6 0xf028aec3a122ba)))) (q (q (q (w 0x1b640c3915d1882 0x1fc0f6914b2062 0x15e418780f31d32 0x3e741848f690b9a) (w 0x61c061514b843e 0x18d428381d71cc6 0xe48278333083e 0x1eb418890310492)) (q (w 0x15d48629015134e 0x3e748a589990ae6 0x87c0f683a11ed2 0xc203fc07f0612) (w 0x2382061c20d20ce 0x1a4c4f781d79536 0x41345228881228a 0xc264a9894f0dbe))) (q (q (w 0xc2188c4990d8d 0x3a7418883b70516 0x427414486c68667 0x3cc31e83330076) (w 0x15e469183930cb2 0x40b403f839109ca 0xe441c986590742 0x3be47d0433380fe)) (q (w 0xc4411d8319054e 0x30c12749a78076 0x30e1c989a7050e 0x269e01d81d31f41) (w 0x9a43104e9d801a 0x3a747cec6c71ed3 0x30c018847117aa 0x340d08393071e))))) (q (q (q (q (w 0x289e6d38a268187 0xe4c27283a117aa 0x189c0f680c30646 0x15e407983930cb2) (w 0x1fc27283911a46 0xa3418840c38666 0x2a6c47343338076 0x8340f2824e9b4f)) (q (w 0x40562618acc9d3b 0x40b648a89371246 0x2512826c1c504e5 0xe84833c94f1682) (w 0x30e38880c2a28b 0x1c040eb8b3f1ef9 0xe840619020a297 0xe441c986590b2a))) (q (q (w 0xc3c36c40c380fe 0xc41428e9d22bb 0xe4c1da83b70c7a 0xa1c8ae824e9d3b) (w 0x440a8aec031041a 0x1b7426188811526 0x253c8afc9291236 0x41ac0c7915d0766)) (q (w 0xe4c1d08be11d3a 0x23457743b38b2a 0x419e31390669d3b 0xec0f683a10766) (w 0x30c2dd8d230b7e 0x15e407983930cb2 0x30e03f84e50722 0x40d21d9d0fb0c7d)))) (q (q (q (w 0xe441c986590186 0x40b448240c380fe 0x45761368620a05b 0x1a0c74b51618442) (w 0x428c4a951638bbe 0x42747ce51658b2a 0x189c38883330072 0x313c015838f22ca)) (q (w 0xe4c32c85790016 0x30c27283911a46 0xe4c32c90af00fe 0x39b2199c07f0722) (w 0x22044bb86d90526 0x69c0e8894f0dba 0x275a857c63d0c42 0x2cca4ebd0af0c4e))) (q (q (w 0x162439c8717054a 0x24a475d81990326 0x23e44a7891b11a2 0x18943198be120d6) (w 0x7b41d089d7076a 0x894080838f06fa 0x2c2bc8c4f0056 0x341c986590186)) (q (w 0xe44691803b0b76 0xccc2df807f09ca 0xe4c1c88659206a 0x40cc82040c380fe) (w 0x3e7401d419392a6 0xe3c2dc85bd213a 0xbec17241998726 0xcce442894e854b)))))) (q (q (q (q (q (w 0x15ca442c99d18fd 0x1fc1c884e50186 0x1bf434981d68187 0x21de43b857883af) (w 0x40cc3498ee71515 0x2514485893d1252 0x188c3188f6c93af 0x3aee8ad803a98ff)) (q (w 0x30c5ea83a118fd 0x31fe03f84e50726 0xf0c69ec02d1a79 0x275e4eb89529dcf) (w 0xe4c32c8c7f163d 0x3e7603f84e50722 0x14d4374870913ad 0x188c31785951f3a))) (q (q (w 0x30c1c9865918fe 0x275e0f6807f0722 0x352444d88392155 0x275c7734f9da05e) (w 0x30c31784e50016 0x275e03f839118fe 0x248c48a8e511165 0x232a459c9051196)) (q (w 0x93a63fcc4b118e 0x1b6418790ef1ed2 0x4562187c20d0c76 0xedc018830f0c56) (w 0xe4c1c783a1076a 0x3da689e89529dcf 0x41bc44d883918fd 0x40bc8a58952a05f)))) (q (q (q (w 0x40d62ca8bd5205f 0x18d4820c62b2075 0x242c8b1891aa0d7 0xed465f509d928a) (w 0x32fe1c9838f001a 0x13941c983a12069 0xec2dc906b206b 0x41ae1c884e51a46)) (q (w 0x3df2855c629225d 0x254c8379071213a 0xa9c1778f28a0e3 0x3b9c81a863520e2) (w 0x30c0f683a120d6 0x275c2ca83930cb2 0xe44272857901e6 0x18ac16f4ee780fe))) (q (q (w 0xedc018830f206b 0xe4c1c783a1076a 0x23442e788b8a0d7 0xa4c838c90b1236) (w 0x1bac36c81d11d16 0x8438486210dd2 0xe3c1d090ab0c76 0x18d481a50af8726)) (q (w 0x16ec01d906b215e 0xe846dc8ee70b7e 0xe4c32c80c303da 0x15e40798d2313ae) (w 0x3b9e03f839109ca 0x401c820913712a5 0x40d62bc909b189e 0x449c89489bf11d5))))) (q (q (q (q (w 0x41bc8128d492176 0x2c1da9034937f 0xea81ac39109ca 0x29ca820c5b90b7a) (w 0x4104539506b8742 0xd443b4a738742 0x41bc84e894a90ef 0x40d489a8876a13b)) (q (w 0x196406184e514e6 0x275c03f83910726 0x44cc88648779dce 0xc1c627802d0786) (w 0xc1c31a90aa860f 0x7b41d08ee710ee 0x196406184e50016 0x275c03f83910726))) (q (q (w 0x1fc27283910ae6 0xab4108832080ff 0x30c73b8da88187 0xf042b48f89060f) (w 0x1fc0f6821f08ee 0x45124ebc95b10ef 0xc7411d90b70c4e 0x3e2443b83b513ae)) (q (w 0x126403f81ed0ad2 0x914388831094e7 0x1fc7c485cb14e6 0x189c6ff863c8623) (w 0x34188803513d6 0xed44eb8393071e 0x15a47c48da9054e 0xc4643b81ed00fe)))) (q (q (q (w 0xc8c51386270775 0x834139831d034e 0xe841888f81050e 0xa9c43b83b513ae) (w 0x1fc2b48f891b52 0x1c440cc431183da 0x165418890b50612 0x13f443b89d7071e)) (q (w 0x15a47c48da9054e 0x3e020ccc1ed00fe 0x18fc2ca902121f6 0xe3c1d081990c6e) (w 0x21dc1da89d70726 0x4bc24389608333 0x133c0ca8a8b1482 0x24f44d285d30ba2))) (q (q (w 0x20c44a289291216 0x22244458803133a 0x253c5f086dd1106 0xa4c12882b11a3e) (w 0xc465ab88b88613 0x64c7c083090db1 0x15942ca857d0742 0xe3c1be800d0016)) (q (w 0x66443b83b50726 0x253a0c9c9d700fe 0x14b405083098622 0x64c85a859521f2) (w 0x21dc1c785650afa 0x64e0cc807f09fa 0x64c2be83a12121 0xa9c7b6419980fe))))))) (q (q (q (q (q (q (w 0x189431990a30636 0x6642dd83c312a6 0x15a42ca81ed0742 0x64c2c9812713ae) (w 0x40820ccc07f08ee 0xe840cc90f50b76 0x275c03f85950afa 0x2f547b641938326)) (q (w 0xdf638787088333 0x19640cc8f9d12a5 0x18c43118e9506fa 0x11dc0f683a10c5e) (w 0x1fc2b385650b2a 0xc1c10f43bb8326 0x197410a821e90ef 0x275e03f856712b6))) (q (q (w 0x1fc2b481ed10ed 0xeec4eb903a944f 0x1fc7c48a27076a 0x1fc4eb8f8894e7) (w 0x275c65f89be93af 0x289c1da8a730c56 0xeec0c985651f12 0x41aa4ebcc4500fe)) (q (w 0x11dc4eb8e9b2132 0x1caa4ebc3bb00fe 0xbcc06b4a27a092 0x165431d8db9177a) (w 0x36a415782a71122 0xabc36a90f321ae 0xb7a539cda90186 0x27dc1da803b18e6)))) (q (q (q (w 0x15a42b383a114e6 0x64c2e085bf03da 0x3e24280858f09fa 0xb7e1dd89d700fe) (w 0x252c4fbcee31171 0x354539c90b11a2 0xec68f8db91122 0xef474a80210016)) (q (w 0x140416f86290c56 0x165423b84fd0b1e 0x17040c983bb00fe 0xb7e4eb85bf2166) (w 0x1cb448d8b471251 0x2f8483785fb107a 0x3a6c1e186290cb2 0x11dc2be83a105be))) (q (q (w 0x64c1dd807f0ace 0x230c7f1891485bf 0x2f842ca914e93af 0xb5c8174c4f92a6) (w 0x313c31587130dea 0x3a5429686d90cb2 0x165423b83a11a72 0x16ec1dd85670aca)) (q (w 0x1fc27e819305be 0xb5c1da887685af 0x1fc2b481ed1f12 0x1fc23b83c285af) (w 0x196489742df85ae 0xb7c31a86291d36 0x11dc1d083bb05ae 0x64e0c9807f0ace))))) (q (q (q (q (w 0xc1a16bc6290785 0xb7e7c4865f0ada 0x36a4183c0fb001d 0x85416f86d50bea) (w 0xabc85642df9f12 0xeee2bd80c31b52 0x87c86e82df16f1 0x1fc23b81ed0742)) (q (w 0xed44ad89ea8787 0x34e429443c38786 0x13640c984770786 0x437a1e1c07f09fa) (w 0x18dc1da821f05be 0x1fc0f683a10786 0x159685088f88787 0xf0e1e1819321fd))) (q (q (w 0x13641d0819920b9 0x11dc31786311d2a 0x260a0ccc3c300fe 0x40e47c482df042a) (w 0x3ed40cc81ed0742 0x64c03f84771a72 0x196481d42df8786 0x87c1c88393076a)) (q (w 0x34e47da819905be 0xf0c0c9807f08ee 0x6660c981ed0e1a 0x328a16fc0212239) (w 0x64c79543c3867e 0x1fc23b83c109ca 0x419a0ccc1990783 0x106e0cc83a10836)))) (q (q (q (w 0x362a32fd0f31909 0x3ec20d865f0726 0x14a47c483a10af6 0x1fc23b8d3909fa) (w 0xf0426c81990326 0x106c2b683ba8837 0x7b41e084d91f12 0xcca1ddc07f0326)) (q (w 0x3cd400580fd142a 0x13941c8857b0236 0xeec10f84771a72 0x15ea10fc19300fe) (w 0xcce272803b01f2 0x7b40c9870d043d 0x2f541879094843f 0x3e2469c862b0c46))) (q (q (w 0x64c2bd83bd001a 0x13643148e951aa2 0x87c03f847705ae 0x18a44df430f8332) (w 0x3ed44ad86230c56 0x64c18783bd1a72 0x18a403f847705ae 0x7b43868199043e)) (q (w 0x92419a407f8326 0x253c4bd88e68327 0x3cda0f6c93d11a2 0x112401d421f805e) (w 0xb5e224800e8493 0x64414c81ab0e85 0x6ae6d48f888323 0x164a187cec70a61)))))) (q (q (q (q (q (w 0x15ec7c4812708da 0x3ec4cc8da90636 0xeee1e28b848723 0x15cc07984450061) (w 0x14221e0c4e50aea 0xf7c1cf441ba13e 0x197e1578ea0888b 0xc8413980f90075)) (q (w 0x11242bd4877855a 0xf3c494497b862a 0x15a438649bf9216 0xb5c84649eb8636) (w 0x2de6861899885af 0x2b12627c4531d31 0x90418c4c859f12 0x34e62588d64997f))) (q (q (w 0x352e6428f891a95 0x14aa6b2c11b0af5 0x13526c5c531082a 0x179c30344d5800e) (w 0x4d402389629cef 0x2c3614e8b5d161a 0x3a6e05383df001d 0x26ba61bc533186d)) (q (w 0x1fcc1bf825b0876 0x36242ff866b0f1e 0xd1c6db8dd9091e 0x2c5458e914d05fa) (w 0x40cc4688b99214a 0x21344ce893d128a 0x1b844418889106e 0x26be5f0854f208a)))) (q (q (q (w 0x388a5ccc7dd0761 0x4f46c48ccf16ee 0x220c52286ff091e 0x181c304888113de) (w 0x1b7c444899d1aa6 0x22244ce87871962 0x220c41b85ff0752 0x3792711c19b0dbe)) (q (w 0x21643a287410266 0x379611c867310a6 0x8c7c8829b19f1 0x3a863a288530ce6) (w 0x1a7475083491bc9 0x22044f78a471c46 0x1e1c658888d0e5e 0x37642328889133a))) (q (q (w 0x220c41b85ff0752 0xaf26f2c19b0dbe 0x1d040388d0f159e 0x2b3e339885310b2) (w 0x123c288838707ad 0x14440b988028a23 0x1d243be87e30372 0x123c1a3813d0066)) (q (w 0x27bc58e8e41154e 0x220c4448881133a 0x144634986df12de 0x1762553c48b1bed) (w 0x388e42d8d0f82be 0x6661d08b750331 0xc25bac44708f9 0x119c2fd4ea1842a))))) (q (q (q (q (w 0x246c1d790911dcf 0x6bc34f898a9e6f 0x208e2f98822835f 0x3cca05dc0830175) (w 0x58476e85d908ba 0x222c4188883106e 0x17743208de49f3b 0xc640798ea09bcb)) (q (w 0x1a9c6f24ea18636 0x12ca6f2c9af1236 0xea456750218ff6 0x45345bd8f9113ba) (w 0x37966f288d0959f 0x40be22384b908f9 0x181a81ac56d063d 0x119411750398906))) (q (q (w 0x330c4ee832f2077 0x220c41b8a470572 0x41162ee8dd90dbe 0x19726f2cde51279) (w 0x40d67c48215206a 0x1b1c8218411186d 0x196c36a9035048a 0x16543888f89042a)) (q (w 0x34147de44118c7a 0x16542088eab1d86 0x104682e89af1bca 0x27a42ee81991bf1) (w 0x19dc7c48c851e26 0x26bc6f285950822 0xee42c6847c8823 0x11f633a84470972)))) (q (q (q (w 0x379423e84111279 0x1ca208c63d135e 0x8c13e8e4d15ee 0xa6c75086730646) (w 0x277482282a708ca 0x23e48a688e71bb2 0xd244af87531032 0x20dc2ee86411536)) (q (w 0x1cbc3808337148e 0x223434e869f13de 0x1b8452288831102 0x104446884eb1a92) (w 0x18f44d78de508fa 0x111213ec93d0d4e 0x3ef2208c5f3089e 0x56c2ea44459f12))) (q (q (w 0x5624d7c95f0966 0x181a0acc95f0966 0x5624f4c69d07aa 0x56601489870ffe) (w 0x19ea61bc2af0721 0xea33dc5f5055a 0xc842de8d058436 0x3ec15783911446)) (q (w 0x17cc7e74de589be 0x3ef633d800f1d87 0x26ba7bcc4f31ef1 0x17444c384830ffa) (w 0x9f613e894e8ffb 0x26be00a8461080d 0x3e6610f8eab1f31 0xcca81ac4470cb9)))))))) (q (q (q (q (q (q (q (w 0x17cc2278e2d1bbe 0x411632f90e09bbf 0x41260798127063e 0x377c82490350b25) (w 0x3d2c01d50358b2a 0x3c1c8c2af0722 0x494079857b089a 0x412626f90429e97)) (q (w 0x3d2c2c984471501 0x40d410e821b2092 0x3eea540c5951bbe 0x16547cc8a812092) (w 0x1c4425d86c69503 0x3c07d857b089a 0xa2c01784d91bbe 0x11145018595088a))) (q (q (w 0x9f43198a810b2a 0x3d2e2238e7c9503 0x24f44858f551235 0x1b7444188371eab) (w 0x198c33b84451f33 0x165413e86331502 0x17cc227881e9503 0x412600a8406a06b)) (q (w 0x13ec339806f135d 0x2e3c3f688570e66 0x131c38f834d13f6 0x65444188890992) (w 0xeb459c86dd141e 0x24f4485891b0bba 0x15cc79a830e898f 0x87c82184df0aea)))) (q (q (q (w 0x2a042ca827d0c66 0x113c62f44c98056 0x1d544c348578be6 0x18144b1895f0746) (w 0xb2c3ad869f15c6 0xa5c47390c912d2 0xd940f4475591f2 0x1d5405382ab0a62)) (q (w 0x215c501800f007a 0x291c3f689ef12ee 0x1b7444188891102 0x410c2d085a50b4e) (w 0x132426c893d1216 0x2a042ca827d0c66 0x1d020f4c02b0452 0x38b44f04365a226))) (q (q (w 0x3c4c6fc44c98bea 0x3e246428573088e 0x214c339475589b2 0x131c398834d08ce) (w 0x3d5411b8297032a 0x1b744418881106e 0x246c47c85dd1672 0x1a9c3aa893d1216)) (q (w 0x165413e863303b6 0x7a403f8a810c82 0x45c6a88df883d3 0x13647c48c850ae6) (w 0x165413e86331f32 0x7a461886770cc6 0x19b411685fc83d3 0x5c40dc834b04b6))))) (q (q (q (q (w 0x1e3c3f9877b0ca2 0x36241e4813d0e92 0x2c747208261091e 0x21344ce89ef162a) (w 0x220c4448881106e 0x251448590a50dba 0x18cc0ed854f127a 0x5c60f48be104fa)) (q (w 0x13ec27a80711609 0x20dc4fd8f3083d3 0x3b141814261875a 0x5c60b8894e8697) (w 0xd92247c2b509f1 0x19cc4298859069a 0x6740ca84c708ce 0x246c7cc83ad1672))) (q (q (w 0x76c35385dd1216 0x9f449e86410c66 0x163c2bc427d929e 0x1364227885701e6) (w 0x53c7a7833486cb 0xc6c6228f8916f2 0xabc61b8de51b52 0xcdc33d800f01f6)) (q (w 0x5c41b284d90e02 0x1c0213eca0b04fa 0x282c13e81712066 0x113c7c48dac84fb) (w 0x3ef400786771862 0x253a1b2c67b09b2 0x5c4873427d84fa 0x2d720b8c94f04fa)))) (q (q (q (w 0xc941ba427d81be 0x200c67685fe898f 0x2c1c4014651906e 0x98614b819504c2) (w 0x200a3aacb5b12a1 0x13b641b8a4709da 0x2362429cc3118e5 0x2cf42bb49698986)) (q (w 0x10bc2bb49af8ae6 0x2b8e14b87309503 0xc7a582c26f0635 0x30c42644b07855a) (w 0x2ce62439038962b 0x26820b8c17112a5 0x342c32e4b3d8d2a 0x1140394c5f8d8e))) (q (q (w 0x270c0ce826099db 0x436c47c4d89906e 0x5a40dc4dad9296 0x30dc3be8411001e) (w 0xd1c01984df128a 0x410c2888337068a 0x1bf44f98de30b4e 0x1a244b785dd07f6)) (q (w 0x36b437e85951296 0x220441b89ef0332 0x252c36e86891106 0x253c49e81db0bba) (w 0x5c60b886390c6e 0x254a0c6c21d0319 0x207c222417182e2 0x14462ee8b26888b)))))) (q (q (q (q (q (w 0x3a31bc4d91ded 0x1504281496f889e 0x141a6d6c4d913e7 0x25f42fd4ec59a32) (w 0x16ca77bc5dd1382 0x1f347204f138d9e 0x3cc684d8df88f9b 0x6e27a7c06912f9)) (q (w 0x1dde3bb874515d2 0x1a343548d4312bd 0xd342fc84f89a87 0x1c5a7ccce55057a) (w 0x3e6439c4e579cae 0x9543584f998cde 0x2674436868d1316 0x18de03d86369f7b))) (q (q (w 0x419e883831706c5 0x3e6e3828f9b0af5 0x3a7b1c4471ec5 0x1af4384506b8136) (w 0xc42238b752196 0x170482d509180fe 0x42861d6890aa133 0x139441150a389f2)) (q (w 0x3d8e7b180309047 0xea855c5bb0e0d 0x42be1ae90ada02e 0x11348368bc90e19) (w 0x42ce10a865b0cba 0x416c61f50b782e2 0x30fe755870d001e 0x6847df820f1f02)))) (q (q (q (w 0x87c85b83311406 0x381c01d50bb82e2 0x405c38387090b82 0x280c0d083312176) (w 0x15ea85dc171216e 0x1c34836844d1f72 0x1b545fe50c382e2 0x3a8638285671d42)) (q (w 0x1c34861835d0991 0x5c401880f31d42 0x1b547cd89ea9d43 0x3d2c806865d0da6) (w 0x5c4750802d088e 0x3a86836870893d7 0x310c4f58f4ba02e 0xd748a149eb82e2))) (q (q (w 0x1b541904f9b8992 0x1c1468290c98cb6 0x3e6c86185c10b7e 0x430c2df8ea102e2) (w 0x27ac84880f31f36 0x25e24f5d0bb02e2 0x19746738d059fca 0xc436a84471ec2)) (q (w 0x42ec4f58ec3201a 0x430e1af89789f37 0x1b5402f814d21d6 0x3c2738f5f0cb6) (w 0x1b5468250cb9d86 0xec5fe865d04da 0x38ac38685c10ace 0x3e6c08d81252196))))) (q (q (q (q (w 0x5c44f590bb1d86 0x19640c4856a9a0b 0x1c222b5c5f50cb6 0x341408d81252196) (w 0x42ec0b8856b1f36 0x3cdc5674d0593d6 0x2be4151891b11a2 0x124435183d310ba)) (q (w 0x23e446486090c1a 0x196c13985db034e 0x267452388370c82 0x220c49482511112) (w 0xaac4bc42a38dc2 0xec15186570db2 0x15d42e085bb0e0a 0x139c078896b0af2))) (q (q (w 0x25e2151c6fb007a 0x1704386849186c2 0x1afc151800f0992 0x40bc0188ec30d4e) (w 0x27ac68290bb00fe 0xea151c1710c7a 0x1c1c38485c12186 0x27ac0b882a3202e)) (q (w 0x3ec5e5865e8547 0xabc36c885d8da6 0x2326621800f09ce 0x377c4648b79001d) (w 0xd6c1ae87050992 0x86c7c0870c9193 0x2b3e6218a8313d7 0x424407989eb2191)))) (q (q (q (w 0x232685988c9159e 0x3d2a4f5c35b215d 0x239a464c1711192 0xd7c5f58acf859a) (w 0x17c041814d21d6 0x196c01886d5024a 0x3d7c27384470ada 0x15ac83d800f1ec2)) (q (w 0x1b744408977043e 0x2654473456b866e 0x151c0f780d51172 0x58c4f2824f1252) (w 0x306c0788f350062 0xd7c1f9857517d6 0x3c01c8fb904de 0x25dc1989099187e))) (q (q (w 0x2dd419b86dd1102 0x15ac75586bd00fe 0xa8c31988c90d7e 0x246a0f7c1710e0a) (w 0x4a426080612146 0x441c0a1900d0aea 0x7bc26485f51406 0x1c142b58b751d56)) (q (w 0x232419886bd00fe 0x5c436e888313f6 0x246a0f7c2a30c66 0x24a42b5c93d202a) (w 0x7bc38685950b76 0x1b744408a931216 0x7be151863302e2 0x242c38385950ad5))))))) (q (q (q (q (q (q (w 0x1b744408a931252 0x7bc85582a30c66 0xbc7b141ef82e2 0x132400742a3805a) (w 0x3eec8aa8ec30b82 0x13640b890b71f12 0x14c284456b83de 0x30e422684150af6)) (q (w 0xea20ac4d900fe 0x41ec00784150922 0x6847df820f0d7a 0x15ac19886331406) (w 0x1c340f78f8902e2 0x417c6fc441582e2 0x15d4464d1070923 0x136403f84151d56))) (q (q (w 0x10560f7847d0ad6 0x17042df903f1f11 0x30fe1078fbe9797 0x1414094854102c9) (w 0xc4682c0f100f2 0x11f426c800f187e 0x6845e58ec30076 0x10542df85c10992)) (q (w 0xcc40f7807f0c66 0x23e220ac1710ad6 0xcc461f818f15b6 0x15ac36e8883148e) (w 0x1cc26efc1ef1f12 0x6e400281730ee6 0x1a8c432885f0efe 0xb0c303860d04c6)))) (q (q (q (w 0x3e1c19b906720a2 0xf482f8e2b0a1e 0x19742bd85db07ea 0x38b41e28399001e) (w 0xec23f8c39089a 0x190435386fb0a9e 0x267444084d909d6 0x1b74446872f1112)) (q (w 0x3a451c8282800b 0xbfc4738c1f02be 0xcdc1b0837506ee 0x22044bb88830f76) (w 0x1c34095888d0e5e 0x3c7df803d03fa 0xa5c56d8857031e 0x377c00288f9064a))) (q (q (w 0x3e242c682291406 0x1fc353854f0b1e 0x76c19886bd03de 0x1b744418a470c7a) (w 0x162b5841502e2 0x3aac2ba8b751191 0x7bc26c807f000a 0x792002c56b0d7a)) (q (w 0x3a635f8c3f041e 0x3a401880791bf1 0x3b0c5ba803b001e 0x170438284c91796) (w 0x105431e80050b7e 0x5c435e856b0662 0x1c1c002c1ef00fe 0xa2401d40e982e2))))) (q (q (q (q (w 0x18f425d86c70257 0xcc4703870883cb 0x10546828f62882b 0xcc476184d9001e) (w 0x18cc01d84c90342 0x16fc151807f03ca 0x140748bcb0b82 0x162b5817103de)) (q (w 0x25fa074cf1d0075 0x133426781950756 0x2c9c79982971f22 0x242c88189290bba) (w 0x291c549893d11f2 0x1b744418881106e 0x18cc074897883cb 0x1c1c2ca85c103ca))) (q (q (w 0x1adc8558663202e 0x14618810102e2 0xa8e33d800e83df 0xd6c01d441586b6) (w 0x3d2c0f7456b8e12 0x160b880050d6e 0xc040f7c3370e19 0x246c7c4824f03fa)) (q (w 0x63c319890b2006 0x2b6c14b8db711a2 0x23e44a28325104a 0x291c41b83310afa) (w 0x362c18746c78f76 0x1dfe0a4870c861f 0x215e5628df920be 0x362446886331215)))) (q (q (q (w 0x251448d88251606 0x291c363885711f2 0x2f8436e8883106e 0x1adc03f86bf000a) (w 0x58472946c782e2 0x2326335873c90cb 0x31dc319871f03ca 0x23440ca84cd099e)) (q (w 0x2b6c6db88030576 0x20dc14b8325104a 0x251449488f9148e 0x1b74441888b1062) (w 0x16ec2ca800517c2 0x360a0f2c1710d8e 0xc944f888031c42 0x1a5c363ca47052e))) (q (q (w 0x25fe524860d0d2a 0x23e449e890b079e 0x1cbc444899d128a 0x24a436e8883111a) (w 0x2f840b881e52156 0x18cc83c41e5800a 0x1b744418a4703ca 0x130c57141e591f2)) (q (w 0x2dd647e88ff1473 0x3ec181819f001d 0x14ac7e4857b0a6e 0x28bc04181a7061e) (w 0x13644738295059a 0x1b7c440897702e2 0x389c19b835b0c7a 0x3e240b8899b180e)))))) (q (q (q (q (q (w 0xe3421987389797 0x2e943a283a3099a 0xa545748a2f036e 0x24a41e78e1508fe) (w 0x24f4485803b11ce 0xcdc1ad835d128a 0xe365f08e270e1a 0x200c26684cf12c5)) (q (w 0x25dc1c688888867 0x219445c438d9102 0x1b7261fc8e71252 0x3e241148bcb071a) (w 0x1afc0b881e5000a 0x3d543369002871b 0x251441b891b1216 0xe3436e888317c2))) (q (q (w 0x35aa1c6c0050afa 0x1834401895f036a 0xa545748c2b0d2a 0x24a44738bab079e) (w 0x2674441893d1216 0x1b7c44089771112 0x7c2615c9451797 0x32c0648181030e)) (q (w 0x1b6429480ab05ae 0xc54763830f0076 0x301c2ba857306b6 0x266471384df1336) (w 0x145f089451796 0x5c40f28e270d7e 0x1cc2187c38d0c7a 0x7b2163c60d058e)))) (q (q (q (w 0x389c386838d866e 0x5c40f2830f0c66 0x3e8c0058452861f 0xcd41368579005a) (w 0xc6c190803b1f12 0x136415390a71b52 0x34164b1860c9797 0x5c431e8bcb1855)) (q (w 0x31dc1604bcb97c2 0xec43ee8029065e 0x37644d2866b1202 0x24a4468914d1b6e) (w 0xfec27585bb0b2a 0x20c45e58633128a 0x222c41b8a471526 0x2f8436e88831102))) (q (q (w 0x17042df81e5000a 0x5c418787050b76 0x36dc4e98f789797 0x23445a084c31bd6) (w 0x24f448d89291e6e 0x457c1fd8633128a 0x291c4ce8a931062 0x2204445883713f6)) (q (w 0x2f2c36e88831112 0x16540028be10d4e 0x160b8830f0b76 0x7920d5c5690355) (w 0x27ac386430f8ad6 0x7960f2800502e2 0x7942e085bf061d 0x1422002c171000a))))) (q (q (q (q (w 0x144a741e58a96 0xc3e6188e2c800b 0x25aa222c44d0889 0xc3e226830f1aca) (w 0x45545a0c2af0355 0xd967c0835b06ca 0x417a248c4911589 0x2f2e5628df90292)) (q (w 0x30da615c46d0af5 0x35960078c3789ce 0x267c5844d6b86ba 0x26ba4cfc3cf17e6) (w 0x252a6c1c02d08f6 0x130c4394d89a052 0x23e448d892911ce 0x377e002871490e7))) (q (q (w 0x36a6a7cd4f0921 0x3d92703c143029a 0x113443a4f37853a 0x377c38381709eab) (w 0x377e226881e82e3 0x15d2628c5e518a1 0x15c596857b08da 0x2cb62f28ae280af)) (q (w 0x23ac4778e6511e5 0x3b9a732c8f111ea 0x4b44e44ee788c6 0x4b61ba837704a6) (w 0x2c22480fd0af5 0xdc83a4253806e 0x23bc43288a69393 0x1a04492486591aa)))) (q (q (q (w 0x28e44624f5f9242 0x2cb44a04a399186 0x3bda596c9391f82 0x1c47a74f63a1a2) (w 0x314406f8a809ecb 0x1dd43df885116ba 0x33823dfc2970da2 0x216c6794a818672)) (q (w 0xf546d7895f1b6e 0xcec19e8835100a 0xa5c3df8ae319e2 0x15ea3dfc6650bba) (w 0x239a7b8c5731ee2 0x23e448588d1133e 0x24f44948be1133f 0x3e6e4d881709ef3))) (q (q (w 0x14a47d1cec71ee1 0x3f2687e88ec9f77 0x3ed2801c00b0155 0x3e8e26c89bd1f46) (w 0x3e6c0b8863120b9 0x137c7dd852a9f37 0x5ee0bd800e9f77 0x344280ac29716c9)) (q (w 0x270c2fd8bab046e 0x1fa43f38837138a 0x2ebc4fe859f0b46 0xeb41e784b10206) (w 0x130c2ee894b1216 0x21045b747e99252 0x1ba438348419696 0x36cc30349fd9f76))))))))) (q (q (q (q (q (q (q (q (w 0x27f64fe81709a23 0x36ce16d8681128d 0xfde411825307ed 0x19fa814c7e91235) (w 0x40cc670502f88f6 0x246c4a988b9207f 0x419e29e905191f2 0x18d47cd90291f76)) (q (w 0x1a244a9507582e2 0x9c40ec50799296 0x41d683a905c83b3 0x2532848d09d12a5) (w 0x3b1c86050a3a252 0x429e26f85750ae6 0x78c4e98af71abd 0x2a4c3e2833d0676))) (q (q (w 0x291c5258787133a 0xa0419287a70f42 0x17742618297104a 0x246c4688929229a) (w 0xfec31a88f91296 0xd7c68d4d5fa052 0x1c1c01d800f0dd6 0x2a429483e307be)) (q (w 0x27f46c58539014e 0x357c68dc17109be 0x42be83a81711f36 0x39b2814cf9b2051) (w 0x234447381b11182 0x5c4814863511f2 0x438a460d0af17d6 0x23044fec9fd0c6a)))) (q (q (q (w 0x3e6c0b89075215e 0xf3c54f8a709183 0x252c48589531252 0x2c32814cf9b153f) (w 0xe8c5d24b0d8672 0x353e83e8d4ea0eb 0x113425f83f50941 0x353c01d858d20f6)) (q (w 0x1c344a2835f06c2 0x252c46090290d02 0x28a42ec507d9f36 0x8cc2fc8e0f057e) (w 0x6645d784ad0d5e 0x291c3f7883110d6 0x210c4248b67106e 0xc9483e8bab1a22))) (q (q (w 0x177431d81db09b2 0x24a447c8297079e 0x3e6c4a588c10962 0x41d45d742bf9216) (w 0x1e9c3d087ed12ee 0x418428480610576 0x1c1c38686e91a9e 0x24a44a584d90d16)) (q (w 0xa5c19283391216 0x3e6c460902911f2 0x28a615f88e702e2 0x2e0c5d785f90d5d) (w 0x2d9c52387ef10d6 0x28a45d588431092 0x12c415f88e7064a 0x23e44a5890b1252))))) (q (q (q (q (w 0x7bc52542bf9f36 0xa5c4a58281064a 0x417447c88d1229a 0x5c47cd82bf0c6a) (w 0x5c44608fa3057f 0x27f2460c171226a 0x5c415f88c11a36 0x1f2c57b41719f36)) (q (w 0x252c14088b9188e 0x5c60b8893c857f 0x26ba3e5c6651129 0x24ac5f64895a0c6) (w 0x324a460c90d11a6 0x35cc27a49af8bba 0x28a66a488f093fb 0x2bde8138ce11151))) (q (q (w 0x22ea527ca4f1789 0x324e48688d30b9e 0x2354514913b2145 0x404a514cd49117e) (w 0x1522688c9171efa 0x248a68dc6f501a6 0x22b26a7c8c51fc6 0x22b6477890f19c2)) (q (w 0x24a48218c131171 0x16843934c1391ce 0xcfc78c4f7d914e 0x22ee67088ba9e33) (w 0x24a482189911215 0x1c9c45c4f9b9236 0x409e49490432027 0x35241798f1912a5)))) (q (q (q (w 0x3e6a78cc8f91236 0x246a7cdc5450afa 0x3e6e7cd857d204e 0x3522814c1710ded) (w 0x3e6c47c902905e6 0x246c6098952a053 0x3df44774c1391f2 0x1bdc1778d49204a)) (q (w 0x246c0b890291826 0x304e8338f9b0afa 0x5c46098f190ded 0x3c6617986f69827) (w 0x304c49e4f7d8a7a 0x314c64b88989827 0x17747cdc4c3192f 0x246c4a989292086))) (q (q (w 0x9f2814c93d11f2 0x239c50b85750f76 0x338445c8cf50a7a 0x246c4a99033052e) (w 0x40a426f8c1311f2 0x3382609c9b104fb 0x7be47c891b03de 0x24f429e85450fd1)) (q (w 0x40a40f788b8a053 0x9f460981710dee 0x3aa446841ef9236 0x239c52382ef0f8a) (w 0x338403783390576 0x9f6192829702c2 0x22e417982f11039 0x252c47c832504fa)))))) (q (q (q (q (q (w 0x304c48d81ef04fb 0x304e0c78e3883df 0x38e61e284a30845 0x271a587c29d161d) (w 0x271e47388d1229a 0x2292754ca3d161d 0x272438650638672 0x257c13f885aa0cf)) (q (w 0x20c43e28bfb06f6 0x1e843d48a471526 0x2b24406833d0676 0x130c0b0806f19c2) (w 0x1f32564c325052e 0x9f448d47cd82c2 0x2b8451e8eea84fb 0x41d63328e96947b))) (q (q (w 0x22d448385cf1199 0x14ac74d8528a0fb 0x126c2154e9b8a72 0x38f61e28e3ca147) (w 0xcfc5d6817916b9 0x20e413089c282f3 0x19c437f889b1132 0x1a242ee8e970cde)) (q (w 0x253a130caf7067e 0x2bde14b83251af2 0x24f449490b91289 0x42be48d8297129e) (w 0x321c7c8822f1ded 0x130c15d85b300d2 0x24a441b89fb148e 0x253c3708883127a)))) (q (q (q (w 0x19043538297064a 0x23e2859c1ef1236 0x23e485981ef215e 0x42ce2d08c0ea15f) (w 0x1a5e34b81b720a5 0x414e1a3869f0e05 0xa439c87f91cad 0x321c7c881951e9e)) (q (w 0x3bda72bc0690986 0x42de4a4893b0cca 0x4679857d0f7d 0x201441a8949216e) (w 0x130c49d85e515c6 0x179457188051a6a 0x249c261893b1286 0x10fa3dfc1ef1232))) (q (q (w 0x20545b3874d13a6 0x167c21f474d87a6 0x10fe3e9874b0a2a 0x387c3e9c68b12bd) (w 0x10fc424860d0c0e 0xf4c3a687c713e2 0x1ce44c387f10e2e 0x16247b1443f864a)) (q (w 0x6547a7843f0cde 0x130c15d8bdd033a 0x182221fc325052e 0x1d143a6c68d1c3e) (w 0x321c4f886710e72 0x1cb43e28ef713a6 0x291c4cb899d1526 0x10fc3d387a10f52))))) (q (q (q (q (w 0x32ba21fc3250986 0x17e60ce85f91f7a 0x2704338874d195d 0x274c27c89f10bf2) (w 0x2674549872d0f8a 0x1e843d48a47132e 0x10fc03482bb0f4e 0x246449384c31276)) (q (w 0x153c4a48325052e 0x6cc304443f8c82 0x56c2e945f98d1a 0x20323a6c5a30e5b) (w 0x10fa3d4c0710b16 0xc943df87a90bba 0x24ec48c8927052e 0x28da21fd0af03de))) (q (q (w 0x1c5a3d4c33d02b6 0x261c39c895f0bf2 0x1cfe126873e8bf3 0x42023dfc4591bed) (w 0x1164553480d893e 0xf0e17e83c2946f 0x3d42553c1d11989 0x13747884bdd8a6e)) (q (w 0x3c4626b8f529bef 0x3e5a598c5f11661 0x5448744f4f89ba 0x3d8e83d8eaa9ea3) (w 0x10420c8c5e90321 0x180c6d9441189ca 0x214e01588529b67 0x3e2a31bc58f0c6d)))) (q (q (q (w 0x16ec7b94f8b8c4a 0x3e5e1f18fd49ee7 0x44c27eac15120b5 0x16fc187505b8a02) (w 0x2cde2c58b36861f 0x3ea211fc035047d 0x17c482a4fa9843a 0x41ee0a3908aa0ab)) (q (w 0x40aa5a1c4c31685 0x3ec1c8502b86ba 0x420637d914a8723 0x3f1a58fcb1f0a05) (w 0x1a644884fc7a0be 0x3e663388f989223 0x1984832846f1eb9 0x2954310803b04de))) (q (q (w 0x1c2453087070b8a 0x28a845d0ab0bda 0x1a9c6d940a38556 0x8fe0a8823e9b67) (w 0x40aa857c01b222d 0x136458f502b8892 0x1236262848c963f 0x10fe0f7843f11ed)) (q (w 0x42e6338819d1381 0x13da85dc07109ed 0x81a861c0710b16 0x43263b787911a12) (w 0x3052865ccf31ded 0x15145fa50d19062 0x2e045d850db8c5e 0x1c3c14b88b9064a))))))) (q (q (q (q (q (q (w 0x24a4834890aa1bb 0xa5c2ca90dd21b6 0x254a834c43f1236 0x165483489291f36) (w 0x3e6e47c843f1236 0x219a834c6351d01 0x1a0433286af1ab2 0xaec0ca8caa90cf)) (q (w 0x2b2445c4cab9706 0x3e6c48d89291296 0x40a46e2890a9593 0x252c13e881d0206) (w 0x9f65788e0e8207 0x1bda081c3250205 0x40c1788d5f2052 0x207634090748207))) (q (q (w 0x165456481031251 0x23e421f8f9b1236 0x11d43614103927a 0x177449e443f8d92) (w 0x3fba081c94f0206 0x267c494447585da 0x2b261af837c933f 0xba417182ab0159)) (q (w 0x1c1401d8545038a 0x18d483482ef0dee 0x1704564803a9abf 0x2c047294f9b8b7e) (w 0x323a729c161161e 0x8740074c8f853a 0x341104fef889e 0x4941c88fef08a6)))) (q (q (q (w 0x310c10f8593063e 0x3e42ba857b08da 0xa547904fef806a 0x246c4739043068a) (w 0x191a790c929127a 0x1fd439e843b0cda 0x41a628a83d30e3e 0x1c3c8ad903d0e15)) (q (w 0x456c38790171efe 0x437e36d810321bb 0x43862a2862f0ded 0x19ea75ac5f31d69) (w 0x242a873c701066e 0x409c4c882f121c2 0x2892813d0431252 0xb941788e4d09e6))) (q (q (w 0xf4c38b87391fbe 0x1e4c28a829b0106 0x1e9440a8d930f2e 0x177449484c31012) (w 0x289648d8589054e 0x25148738eb5001d 0x2664512889b2166 0x3c8415390270afa)) (q (w 0x17744a986db0206 0x24a48218b37127a 0xbaa512d0df1236 0x3c9615382e51e4a) (w 0x30cc6d48f2700bd 0x177479050e1855e 0x5447928953127a 0x31142e5814b029e))))) (q (q (q (q (w 0x1b6c08190df144a 0x3ad44db800e944b 0x213483450e9889a 0x226414c829b102a) (w 0x251437e89cf1136 0x16245bc90e9214a 0x3c8415390270afa 0xdc36d81030a9e)) (q (w 0x17744a9847f0072 0x410c59b84c3127a 0x289486f891b1252 0x289610f902e8b13) (w 0x1e5c85c8c871929 0x226c41c88091b26 0x2e841e985dd0dfa 0x17744a99043166e))) (q (q (w 0x325683c894b0986 0x181c49683d30761 0x1f5a6c9c5dd1492 0x18246c983d50eee) (w 0x19723bbc5dd0c0e 0x15ec10f902f062e 0x11344db8fb9211a 0x19826c9c5bf1c56)) (q (w 0x10542f98f21889e 0x113c19944158436 0x41a631a8f18a04f 0x409c6b550df8a8a) (w 0x450c875c0350b82 0x3ec70450ef81f2 0x361220ac415055e 0xf1431a88b92052)))) (q (q (q (w 0x2e141d088d119d2 0x17744a28afb1752 0x20e41fd893d1296 0x2d9c3d287631012) (w 0x43d61ae90eea053 0x43e66c984150076 0x192c4e2825b1309 0x430c38c8a37100a)) (q (w 0x1e3c3f98071166e 0x1774261895f18ce 0x3bda38cc4a90d02 0x96c0008609151e) (w 0x1fe421d864b040a 0x1d0401483d30f2a 0x1c642d18b371742 0x1abc13f827b0952))) (q (q (w 0x213c435892d0d62 0x251483790290d02 0x130c2ee87e921f2 0x24a449e891b1296) (w 0x1b6c08182fd0a9e 0x325448d425b8b12 0x162412d8929127a 0x1d8c3d28ce884b7)) (q (w 0x2d6c69945899012 0x12c45c68bde8c97 0x36945bd46db8d02 0xa6c1978a4a8e33) (w 0x1d1438b80290692 0xdfc1d887d70fba 0x32c453889e91aa6 0x20e43c28b670bfe)))))) (q (q (q (q (q (w 0x19c433782810bba 0x5623f4c6890e32 0x2cea427c1611a42 0x343c4c34a8f854e) (w 0x1c0c1b786b2971b 0x32561bf85fe86df 0x175a658c15b0bad 0x226c435882d06de)) (q (w 0x257c7118e6886df 0x9ec1b785a70b4a 0x343e416886b0d66 0x1c2a0aec15d0ba5) (w 0x25126d2c5c106ba 0x65c0f14a8b9516 0x5e3998739002e 0xb8a0cbc3d31ced))) (q (q (w 0x9ec1bc4e23854e 0x36a41104e778682 0x38ac877803a9def 0x1b6c4a25029882a) (w 0x26b2877c94b1216 0x38b24d6c67f205e 0xec5bc831b0e7e 0x239a716c0fb06d6)) (q (w 0x24f44a988d11d9e 0x2a562618a949d9f 0x247448a87cb1185 0x210446850f9922e) (w 0x21064a288e70d02 0x3b3e4a990a51d9d 0x2efa87ec0f30b25 0xcdc5b44bbf8986)))) (q (q (q (w 0x35ce6b98ad496d3 0x65400a873503d1 0x20243f589c3080e 0x19bc3388d0f1072) (w 0x7a61d684b11d2e 0x30442ee90791216 0x1c4c49e89531296 0x1cd60ed80b505e6)) (q (w 0x288c87fca5505cd 0x21f407d80a706ae 0xbbc75a85f5001e 0x3e62886c2a71da6) (w 0x343c40487a514fa 0x294c33786710b16 0x162e1d684b11d2e 0x14e453ec6350de1))) (q (q (w 0x1bc0b0858b1216 0x252c45c85dd20f2 0x1cd4389893d12a6 0x16e47ef473584b6) (w 0x33d41788d0f998e 0xd546f24f99854e 0x137c0078e9b2082 0x96c7e78ef52227)) (q (w 0x17cc2fa91129f9f 0x5842c5890b1f9e 0x198c7cc88b900de 0x23442ee90790e32) (w 0x24f44a9894b1ed2 0x33d22c5c25b0e6a 0x28455947359a1e 0x33d612689ac9567))))) (q (q (q (q (w 0x692687c24d0669 0x162c48d4fcf8496 0x444e6c7857a8b17 0x137c294852b072a) (w 0x447656c88a4a22f 0x2023e6c3450f99 0xd5402f831b0246 0x3ec26f8f99014e)) (q (w 0x175c52d8c0e814f 0x251c6d98fe294b7 0x36ce49f894d11a6 0x3ca615383551e51) (w 0x3c6e21483931e35 0x31a6634818705d5 0x2a3a4ebc9d7122d 0xe6629283991f62))) (q (q (w 0x2342292c2ef1821 0x2a3e4a2894b1fc6 0x42442928db305b6 0xb6e2c5871304b6) (w 0x162c848871314f9 0x15ec79f85749823 0x3b3a79fcd8f1b67 0xb6e2c582db1822)) (q (w 0x162c16d85392121 0x338447842db84b6 0x3a2c5d1231162 0xaac1b4826f1e42) (w 0xb9c17486d50552 0x33861778dc49823 0x148c37a4f218a72 0xec84881c51822)))) (q (q (q (w 0x16f42dc82ef0a4a 0x1c4c12d82db03de 0x7a2292c2db20ba 0x1a2447581e98bba) (w 0x1a240f488d69823 0x11c11a812c83d3 0x2c645c18b5f02be 0x5e418081e915be)) (q (w 0x11e19f8689064a 0x11a096ce0f0bad 0x1ec45b387bb0e5e 0x226c44c88a10f4a) (w 0x11e5f58c1118a6 0x28bc4f88e1f12bd 0x228432887b10e5e 0xeb4423889b1132))) (q (q (w 0x238c4838c530bba 0x11c47a911b064a 0x5dc13e404797d6 0x20c439785d7080e) (w 0xeb425887a50fd6 0x240c44d889f1142 0x11c88f91231272 0x13c26a404797d6)) (q (w 0x6d40bc8bb9070e 0x17747b58689192e 0x3f2448b88d911da 0x101a023c0471226) (w 0x19bc3388831025a 0xdbc74b889f0fd6 0xeb425885dd1ece 0x98434488eb11aa)))))))) (q (q (q (q (q (q (w 0x2472027cd110b16 0x4b647d8ca31176 0x4244320804712a5 0x11e0ed850f016a) (w 0x11c48d81db009d 0xb6c0f785950a4a 0x11e4a9854f04b6 0x23b2027c6351ef9)) (q (w 0x5de7e488ab15c2 0x44740bcc3450599 0x29c41e2852d0106 0x1cbc5f581770b16) (w 0x22843b187b116ce 0x34440968c491136 0x137c0238539009e 0xb6c0f7859504b6))) (q (q (w 0xb6c51440478a4a 0xb6c81280470a4a 0x11c425e4047808e 0x22e2027c42b0852) (w 0x3b1c889412d82c2 0x5de26f85290a56 0x14ac88b83e31e7d 0x7d20f4c4df0a52)) (q (w 0xa245b881a7031e 0x22e401d8295145e 0xd1448d87b10f4a 0x3b92130c89b11ce) (w 0x1d8c48d88b902c2 0xa9c39a427d9136 0x221471142db85de 0x1bfc56c83370eca)))) (q (q (q (w 0x246c85288b9128a 0xb6c26f85310106 0x1bdc8868b5b0732 0x3b4c023863105de) (w 0x3ca4820436f84b6 0x2b6445c438785de 0x226c3b1891b09ab 0x14c404182db06de)) (q (w 0x2d6c1cc84df070e 0x18c417786f7221a 0x24f412d8ed3008e 0x265c11785fa85b7) (w 0x202c255832d065e 0xd145e28a531762 0xa542ee83ad02c2 0x22e4473890b00de))) (q (q (w 0xe1e1568d2a86df 0x96c853857d06dd 0x2a6a1b7c6410d4e 0x16f400f88e704c2) (w 0x3df41b785950b72 0x24f448d825b0c62 0xd1452786fe86df 0x239c48590a500de)) (q (w 0x98437e43999172 0x1a4c2ca85b90b7a 0xe642be8945214e 0x7c023863104b6) (w 0xdbc7be893d1236 0xb6c023863104b6 0x239c3e6894484c3 0x254a16dc93d1172))))) (q (q (q (q (w 0x9bc32f426184c2 0x3794157885d1c5a 0x14ac88b800f014a 0x1a74427436f89be) (w 0xdbc2ca90530e06 0x226c191832d065e 0xd142c48bb1105a 0x24f445c88e7052a)) (q (w 0x30221b7c6a71236 0xdba1ccc00f0156 0x137c7be910d070e 0x98429c83fb03b6) (w 0xdbe12d80470c62 0x4449e827d03ad 0x1b64144818103ea 0xe64156803b037e))) (q (q (w 0x7a42ca85b90b7a 0x137c7be8ce10eaa 0x11c31882610a72 0x75e4a9836f04b6) (w 0x246c48583ad1ed9 0x98612d81d71f32 0x234448586cf1401 0x9f648d88b920e2)) (q (w 0x9f21b7c2950b9d 0x4102130c1d704c2 0x3ad474d800f014e 0xa9c12d84df070e) (w 0x114c2348c64814f 0x310c29385731e56 0x3f7c0c5831918d2 0x1d541f183df001e)))) (q (q (q (w 0x3b4c7db80a71e36 0x18bc37b84df054e 0x96c1308539008e 0x16cc661822e814f) (w 0x1ebc41b8a4716f6 0xa540d883af1bba 0x24f446888e71eda 0x104483545259236)) (q (w 0x104626f8f2b0a56 0x17cc2278e0b2081 0x149632085248b13 0x24fc4698bcf11d1) (w 0x176c1e280610a4a 0x26c36c852d00be 0x162400782af01f6 0x1a9c26f83870822))) (q (q (w 0x1bdc05381d705ea 0x98429c80470c5e 0x3c2c473426184b6 0xc7a208c93d11a2) (w 0x9847674525960a 0x4142053c0a703ae 0x96c82e86311efa 0x3df2023c0a7008e)) (q (w 0x339449e40a78c62 0x23445f988e683af 0x7140fc426191f2 0x43fc66345898512) (w 0x37122c5c0a105e2 0xdc7f745b38a72 0xec1ad8c068b9f 0x16ec0f786519336)))))) (q (q (q (q (q (w 0x2512349c25b008e 0x24f44a5890b103a 0x1a4c6c98be11236 0x96c02385bb03de) (w 0x96c02385bb1362 0x1c0e420894a8d27 0x14e485a83e30ca1 0x11c2dd81ef0d26)) (q (w 0xdc813404784b6 0x450c00741ef806a 0x96e0f780f9186e 0x236a099c13306ed) (w 0x343c18f465192d2 0x91418c46938482 0x22e239ac28d0476 0x246c48588d11ca2))) (q (q (w 0xabc53b47cd9252 0x210614a8c80903b 0x24f44a5871911a1 0x213e82285248e33) (w 0x239c46890791d99 0x251242ec93d12a6 0x254c4a588d10f96 0x22162f286488f97)) (q (w 0xc6245dc2410cbd 0x9148ab48e99a1e 0xab443b83190642 0x23ae24d842290ef) (w 0x23ee31a82f31e29 0x3a49fc49b0c31 0x241211ec3f1047a 0x177c74b49699786)))) (q (q (q (w 0x235e46c88d711c2 0x235c2618d691539 0x22cc649907d1a9e 0x1a0c83e48d793ae) (w 0x1a0c48e48d99926 0x235c45988d9122e 0x443c0c190729167 0x60c83b48d78c42)) (q (w 0x363246cc61b039a 0x443a470c0471332 0x3aac151491d87e2 0x235c00742a3986e) (w 0x187246bc0471cf2 0x346a4ebc62b038e 0x8444788b31e06 0x402460d803b13ae))) (q (q (w 0xac1498dbf01f2 0xf045ea86d90aea 0x1c4c02388d709ca 0xf06151906f186e) (w 0xfc41ca84e50ae5 0x236400743c18782 0x18a430c83e11cf2 0x30dc02383c11167)) (q (w 0x96c727803a8783 0x2894848804711af 0x30dc02388b30782 0xf060238c371b1a) (w 0x30ea151c2a32121 0xa8c0239091144a 0x18a455b42a38782 0xe401b80470546))))) (w 0x17c46b242a38782 0xa8e02382a30bde 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1117025214377279707),(3,224854557343762),(11,960730933800335960648701935640),(20,224855228514332),(25,222656339492894),(35,136904634491092),(39,72544109439018734414512264),(43,70730351788228314701947027),(51,841835799856399728057218514974),(63,129758010237125),(74,23576045938027306682605586),(81,1148518521434792083),(83,1121528812796190873),(93,1261090910939324436),(94,4464440851152175808532),(97,855786745148760218),(98,8117526774614708134039),(108,65289816507423682427240584),(113,11275329595),(114,83419239239165634297397269),(116,1153061706165313694),(129,8486488679886760657016),(131,57491017589530227767376192838092308498),(133,175926021586973),(134,12545227169837714227229),(149,1085480771773603998),(150,1245217),(153,14094753694018005598239),(172,58488303677168211638218353363164299289),(174,1585318752055173145),(181,195720317820963),(184,1049465171914481850),(187,569519521534910338388012220568),(188,1396185707164614678),(189,106663836426386),(190,1400997),(198,71032730672951778725888163),(200,1860043273771753507),(201,12684927132),(203,1612349146651091011),(204,13135131245652913725538),(213,67405768890801585246396594),(215,1612358492499599401),(222,6653437517734143567478510691098649),(235,1603407916885942308),(236,1035932929870848162),(240,1333127614860410888),(242,614082944876156840297146548372),(244,579423041849193380587272323224),(246,1117019163640266814),(247,8670969634170376511647),(256,856686849419560108617013616683),(257,218259165700130),(259,6369414459848786694579663816376346),(268,1058459173606678686),(271,14832795821),(279,4132561623149539852316),(281,1657386792661942317),(282,175926021562405),(284,175929175818285),(286,616563962926336436769712840850),(287,8634080632029593223327),(291,9445818460806795608232),(292,986399931912011934),(297,67103463608385938268831900),(299,96725281694003295951323168),(301,8670969634170040967327),(304,1396218151281426535),(307,128452426897000134244384806),(316,13577375657530682105897),(318,116561655693464),(327,72544109294885952004866184),(337,5152348606010828924711959480746171),(338,74960411403111618080604310),(351,8855121742660817616937),(355,1022646675111050293410137563159),(359,1396146124410445846),(360,70126220478393933774643225),(363,9408830389920308936850),(365,8634112154476125085756),(367,614078712491900883347575062676),(385,614078712491936917093268881560),(386,6369374840931900075437192479227932),(387,986394983572717723),(388,136349643161692),(389,175934343938110),(391,77077913389546309835964623),(392,83571004653660),(393,837769594772381754),(408,1548474),(409,67103463590368790980288686),(421,2765594611086946122866445938797927947406966934),(422,213860716535842),(423,1121514519010205719),(424,14094708658021262049327),(425,210015244181535),(434,77077913389544660568547515),(435,1121514519010992287),(439,382846104192229401),(446,140204444623038),(451,129206710657187),(453,69822948122649),(454,1117019164244361384),(456,549711573879893098299791671443),(459,574473699433001614905490047112),(460,4381532852081675465720679040745618),(461,70730351792736862132076698),(466,6896229738623997239905925789351954),(473,614090803631948688221258956975),(477,1612398075589779559),(479,4685981960860928294960),(481,139650191056955),(483,1540282755446284355),(485,12618144951404268740681),(493,1531273906789957709),(507,319903644713798186420075828836850340413596),(520,1396242340537237631),(522,1148547112294113455),(525,65289853518029062610894999),(530,65289853509024612403929224),(537,8458019849992732020460884108566558),(540,32342123319906909152313362),(543,9445818460806661603504),(546,71032730830600308826693819),(555,1720444883825049647),(559,1531271707766693965),(570,7010587002960048496790),(572,130305551278274),(574,8892389109851255054537),(582,69293757475227655951596053707677515797),(583,12544168821175362150437),(584,67103500542409780936261790),(598,1477242805352472646),(611,175926021677104),(612,1062978719373877406),(618,153941829132310),(628,981902380739748003),(630,1878054926387920932),(648,66527702081572),(649,15385025962469889556503),(658,846779546229661850),(690,12483739711),(693,1153061706165346462),(708,72846340749794557503545480),(709,75263565298804501731590297),(724,1540287703517159503),(729,1121514518205628585),(742,128657827389637),(743,67103463617394786254078111),(757,1878059874593038386),(764,487303126865555190616936877163705083854866),(768,66527701794852),(775,13208440772759499882534),(795,986405429872664729),(805,1053968771340230803),(808,963886880704323638),(815,986391685037899923),(828,16108069098),(829,129205368479907),(830,15906717853),(841,8744598961936791732378),(843,1612347497383387183),(845,1751970081485447198),(848,33854018603831621241389086),(858,1657386792527724585),(867,1032538710445530014099412729895),(872,237501088940082),(877,4169450608248899690569),(883,127008828047506),(892,1153058407294771353),(897,72544183072851744959291490),(907,213859441066002),(908,1080990365681303660),(909,118788325313796579814244370),(910,26374594578),(911,218257487577106),(912,220456510832658),(913,220457182003228),(914,224855362748446),(915,423388948346871833),(916,1144042963648364582),(917,3615976216347537866788),(918,193520355475487),(919,3547457),(920,227055728476210),(922,7010605019008362463400),(923,3252489),(924,213310356422684),(925,140204377506014),(926,217708402933788),(927,15906611389),(928,222656205258780),(929,124825206662251983023669283),(930,213860246470686),(931,27203708840586732533669906),(932,217708537167902),(933,129660910084843282132140099),(934,193520221216799),(935,210015244394575),(937,3219733),(938,1053968770736283795),(941,51509836397080758508651464891606171666),(942,3615985224646304251954),(945,3449113),(947,3514649),(948,3547417),(949,3186971),(950,3219739),(952,1121517267924459716),(953,119989208398040966321684498),(954,233103042428978),(955,4103824452388942463250896121136116743893483554),(957,3252519),(959,140202632011931),(962,3449129),(963,3481897),(965,3547433),(966,3186987),(967,3219755),(969,1540370724900470806),(971,231453774987314),(977,2531625),(978,3449141),(980,66524480495647),(981,3547445),(982,128656686538949),(984,3449143),(986,2810167),(987,3547447),(988,9187519002281500098761),(989,3416379),(991,1486237360290619461),(992,881445952768691939758376714258),(997,1144046262452289598),(998,963886881912979608),(999,3383643),(1000,235302065684530),(1001,14462756321575989264414),(1002,3514715),(1004,3219781),(1005,3252549),(1007,3187015),(1009,3252551),(1012,8539208914063286560323427423821860),(1013,3449161),(1014,3481929),(1015,3514697),(1016,3187019),(1017,3219787),(1019,10441334570166161858626),(1022,58488303677172442878587018309305466908),(1024,3416411),(1025,229254751731762),(1027,66523809259540),(1028,3449173),(1030,1004422027338637506),(1032,1342104578082299938),(1034,3449175),(1036,3219821),(1038,986392784549527699),(1039,129207784521901),(1041,1058466322244468931),(1042,20670013481),(1043,192969391308828),(1048,3514721),(1049,1121523314298650777),(1051,3416421),(1052,3449189),(1053,127558852821031),(1056,210563054059575),(1058,197370860912702),(1059,4685936919366223913033),(1062,3416427),(1063,66195846807381092649484442),(1064,3481963),(1065,1085496716369977517),(1066,1121523315104096440),(1067,77077212345713665768980666),(1069,216060276678700),(1070,9372026979811073523774),(1072,71032620136623418419798216),(1074,84632703417257186367586324),(1075,34156102471267492534288454),(1078,3481969),(1079,8670987650769654341845),(1081,15237974491765063204962),(1082,1080993118353457354),(1083,66196289538246060597887139),(1084,74962256293718162717081766),(1085,1080993117480984771),(1086,968378385838825619),(1087,972894631594852509),(1090,13355938164705535516714),(1091,8043753310768959422660),(1095,127558852591811),(1096,1004420376862843026),(1097,1004420374849577106),(1098,67103500542403733286764700),(1099,129206710722738),(1110,7896161328933473271870),(1111,9187519002281768575177),(1117,8744743082623365390483),(1120,5152261941744786324319101940105301),(1123,195720318058537),(1124,1783485383003439132),(1131,584378731457997530797838942395),(1132,4706091024657726794019588242030755),(1134,66524480495657),(1136,75264008092740208515776699),(1140,8744612477683811827868),(1141,70125667467950870230540484),(1149,9187383869000824176793),(1152,1540282755446251587),(1160,881451695461622613919794446364),(1166,69823362217059869948887186),(1173,1144031967324389459),(1174,202317723713613),(1175,12101424440460393652249),(1176,2804202359321729925138),(1178,139652272644191),(1183,1044962122311262411),(1192,124258908332179),(1194,8560329690579088072873),(1195,7969961829224420925593),(1196,8560329705973257412771),(1197,129758144274627),(1198,66527030820914),(1199,215509513912350),(1200,2877989338365145890834),(1201,31132717844420014532444178),(1202,68312389428000567644946627),(1203,14462634706242028232770),(1204,99140551185408143391367238),(1205,9408897944465281007823),(1206,66527366266918),(1207,1058466322579734674),(1208,2809977),(1209,544987237797478470),(1210,195728975896674),(1211,3383607),(1212,1117019163908817064),(1213,549711573879897606298606723251),(1214,382843903960907794),(1215,69293271175240814881911463180241518651),(1216,25692477869171840758489106),(1217,1062978719374139562),(1218,1612350796187099174),(1219,216059135492124),(1220,2878034374362090684444),(1221,196819964190758),(1222,3615971712746970824724),(1223,129208120131762),(1224,3800452668132514504777),(1225,11437445230550093021225),(1226,11437373172956055093273),(1227,3481957),(1228,999920078253678739),(1229,140202162479263),(1230,3481959),(1231,64684910884781742191599714),(1232,31133049939862585220587543),(1233,66524480421908),(1234,66527030706212),(1235,571996610686721521227194974366),(1236,2941225),(1237,1616818657256849444),(1238,8855504628902889095322),(1239,56630352240681),(1240,140204444623070),(1241,129208120066218),(1242,1630365194897940522),(1243,129206173786275),(1244,127558852403363),(1245,1724912746170343449),(1246,1121518367436087446),(1247,117661166788679),(1248,195720318345252),(1249,1603335349118509092),(1250,3383655),(1251,6715371504199101104148),(1252,113812272791734),(1253,193520355418141),(1254,968391031363518614),(1255,4685954936513512489010),(1256,3137879),(1257,108211478892380371997573199),(1258,4464440851153048338457),(1260,2695465),(1261,1040449725718405270),(1262,195719982514212),(1263,229255087161380),(1264,1062978718501462174),(1265,13208364209366475857993),(1266,1148538315932745878),(1267,544997684701659216),(1268,13208440770560141221967),(1269,1153061707037794491),(1270,544996034964373574),(1271,3383679),(1272,21475319839),(1273,8117526774615044030617),(1274,59380540596265),(1275,684609272076116009),(1276,1540282755446382614),(1277,3416405),(1278,3615976216347537866802),(1279,999917878962200774),(1280,382851053202513945),(1281,129758144077987),(1282,3984960641266122113097),(1283,117658147291287),(1284,972895731105456151),(1285,3137657),(1286,3407993),(1287,544986138151632964),(1288,66524480462884),(1289,544969643463589910),(1290,986406529182982294),(1291,1030031402612741356131510050866),(1292,210015244476478),(1293,995400533492850834),(1294,176475643199508),(1295,968391031162069145),(1296,1121523864994226360),(1297,1058466323385409690),(1298,131957301944532),(1299,579406717181132930051274850372),(1301,1860056470931521615),(1302,139646097670206),(1303,170428463505446),(1304,170432825581606),(1305,210015244378174),(1306,3448953),(1307,1486240109874995269),(1308,124829487036529496532934696),(1309,3449209),(1310,391847256401567769),(1311,1153058409979502793),(1312,4464575988282216226838),(1313,8523323606392395554974),(1314,69827109437534),(1315,3416373),(1316,13208364209366475923529),(1317,279256165601640484),(1318,1153058409979633880),(1320,544997683627786313),(1322,113262516822174),(1323,1585336893997539360),(1324,1391629878721413128),(1325,4685954936513512472608),(1326,572017632124567584),(1327,1044962122311327945),(1328,140754602877135),(1329,210015244443710),(1330,1148521271623344282),(1331,1044962122311065769),(1332,1612358493171146790),(1333,196819494158374),(1334,1612345297286537254),(1335,196819964190790),(1336,1612358493171146822),(1337,1080973873007231070),(1338,1720444883556876367),(1340,169328481959956),(1341,1035941177416278213),(1342,1153058408301666473),(1343,2892117),(1344,46733204054041),(1345,8707921653169563066538),(1346,13135162744458602962995),(1347,1585329197550215200),(1348,106397278551262328584126496),(1349,13208922659568896106569),(1350,1157564758922961065),(1351,131957100183662),(1352,10920981438528873594905),(1353,3383639),(1354,3468402264857574424596),(1355,38387564200847579160395849),(1356,4685936913318104604734),(1357,210015244501047),(1358,210015244443703),(1359,1144046261110374503),(1360,1121523864993988761),(1361,828762948695810071),(1362,129208187412678),(1363,8523364145387386757278),(1364,1720444882482847799),(1365,1396207697866973234),(1366,1585317652476911648),(1367,8523224525002509672598),(1368,544982289659494420),(1369,64986552030362042941857945),(1370,1085494518957547686),(1371,8560329705973458780318),(1372,10330505466592283009044),(1373,121510263562434),(1374,1044962122311327951),(1375,1044962122311000227),(1376,70126220762173494508462216),(1377,819753549076562071),(1378,999920078253891738),(1379,59380205051945),(1380,1148554810351870127),(1381,66526561083412),(1382,12618036868861838114889),(1383,1396215944204140566),(1384,136346690404420),(1385,1603340847549161545),(1386,1531274456545771545),(1387,1040455772227027113),(1389,20670013476),(1390,153933305790472),(1391,175925820317728),(1392,175926021677081),(1393,227055728476219),(1394,175925551824927),(1395,170428463505430),(1396,170430141227039),(1397,175924880646176),(1398,1040435979809480854),(1399,170427993604118),(1400,1441321209710395437),(1401,351322555464122401),(1402,153933574250518),(1403,136345146581017),(1404,216058464321554),(1405,1603413424443506756),(1406,195720653922372),(1407,1396148323769270310),(1408,2547993),(1409,195720251088973),(1411,846779545692692634),(1412,13208332681418425950249),(1413,959382179283705925),(1414,777520040222619542640635863079),(1415,1396163717200535577),(1416,1477228511432826888),(1417,1603340847549096009),(1418,8892389109847899226268),(1419,1657386792527667248),(1420,170428262178838),(1421,1720444884228071511),(1422,1612358492768493638),(1423,70730757621106484413374650),(1424,579422437386256546727319847066),(1425,8634112169872106864802),(1426,3984938119419493163033),(1427,66527702040612),(1428,175926021685273),(1429,210015244476475),(1430,1022611016633013156889496518715),(1431,195720318378020),(1432,127006882062499),(1433,544989436820758578),(1434,128654135730284),(1435,51682885672989),(1436,1612345298024800335),(1437,9187302805307043135638),(1438,274855031287450240997352857623),(1439,1720444884228071518),(1440,67405768890801585246396563),(1441,409875400551432265),(1442,12987016785233059700809),(1443,1531274456680013892),(1444,1531274456948449353),(1445,1657386792662171689),(1446,1022436976006627531),(1447,12617996332616565317657),(1448,13909268417776233930777),(1449,193520355475481),(1450,3468402264857372975129),(1451,66526762467353),(1452,495455339551440964),(1454,172627486793754),(1455,1612349146650828835),(1456,129758144553162),(1457,1724929240522702916),(1458,3615944684551599964201),(1459,3449191),(1460,7047228253789777281062),(1461,3137847),(1462,1585329197550370889),(1463,13208364209366475661353),(1464,1387155417830031385),(1465,1121523864994128056),(1466,124829487036547088719085627),(1467,216059739791394),(1468,8117553783566612283539),(1469,195720318345257),(1470,128658296758419),(1471,126038486647647109917327396),(1472,17181958207),(1473,169328817659940),(1474,1612350796187099206),(1475,129206912049330),(1476,1144051210657792216),(1477,14363033683),(1478,14500726159587446194220),(1479,1878060424416108612),(1480,2892119),(1481,70730351788226115544768659),(1482,1040453574143418569),(1483,579413671530262612657850040474),(1484,15052921508301967499330),(1485,210562785706016),(1486,193520221159449),(1487,1585329197415997465),(1488,33249260510085932840009798),(1489,314470019238996674107950121033),(1490,767553957406875633023147499570),(1491,38386863152508585210470425),(1492,195720653922345),(1493,1612349146651091017),(1494,210015244632123),(1495,12102145102722234908740),(1497,828762948696006695),(1498,1044962122310951075),(1499,1657386792460558377),(1501,8338874179505261658258),(1502,594281949503896141948328804446),(1503,423386199433338905),(1504,115459204999272810784219246),(1507,837767947586076827),(1508,71032767728592055201939643),(1509,67103500542409780936302778),(1510,9187523502580377649304),(1512,188574767890526),(1513,1441214007192395801),(1514,124258908332215),(1515,855786745819873430),(1516,127242910916704578211946521),(1517,1603343596327903268),(1518,7933059319581545537683),(1519,13208377722364716834889),(1520,15705358435),(1521,8338874184453332582546),(1522,1017928977594400950),(1523,8191322758108935610527),(1524,1121517267924459668),(1525,12483739699),(1526,3615976216347537907753),(1527,9445818460806795616425),(1528,140754602647727),(1530,1148554810352271576),(1531,1144036913717919918),(1532,12617996332616565530703),(1533,12988048106798344429600),(1534,9482711950605160300746),(1535,8523251547150365376681),(1536,107606351922296704683540516),(1537,981901272838471763),(1538,7969898738139854856261),(1539,140202431144126),(1541,1058450378654703779),(1542,69827109437531),(1543,1720444883825385566),(1545,8560118005450527793189),(1546,193528878317600),(1547,855787295844130979),(1548,8560262138230790037575),(1549,14228349077),(1550,12617996332614753345561),(1551,1396146124410462255),(1552,1058473471284797641),(1553,3468379737511575207961),(1554,1540282755714834502),(1555,1540300897656692806),(1556,129208120033446),(1557,8191349784655307579546),(1558,193528073011232),(1559,1067481766225600674),(1560,132507057873052),(1561,1004406083547447455),(1562,1044962122310148135),(1563,999919526551707795),(1564,9408897943914786971846),(1565,1062978720179642575),(1566,140203236450487),(1567,1261125555622969364),(1568,13758865564),(1569,14832795837),(1570,139652943757487),(1571,12102145059831818010665),(1573,195720318378052),(1574,1720477324451766366),(1575,579422437386238531228627591315),(1576,13355951675504417628234),(1577,210015244501051),(1578,1035950524204638402),(1579,1004420376862851223),(1580,1085494518957547718),(1581,8670879544034813395106),(1582,8670987650768714547362),(1583,633898146602668144122588954794),(1584,127006881996963),(1585,8892393612350565425328),(1587,4169328977519896150044),(1589,8560293671679284551816),(1590,1148544913539522743),(1591,140202699579566),(1592,7969961830873486770324),(1593,1062978718233125037),(1594,1396149973305188390),(1595,193520354959381),(1596,119861129764959),(1597,1153058409308299417),(1598,1540282755714834454),(1599,1603410121479520324),(1601,66527366365234),(1602,999919528095088794),(1603,186922681647181),(1604,8634040066642900017238),(1605,1153058409308414153),(1606,179774580604946),(1607,4685914399168258334775),(1608,8120655913),(1610,1603335348178935844),(1612,1720568580225597519),(1613,66526628192275),(1614,14631485535),(1615,299607182058628102668637421596),(1616,1153058409308397769),(1617,1144016572148334655),(1618,1153058408100192409),(1619,25390246315180194898550802),(1620,1153058409979633848),(1621,6247190151800804315117632153124882),(1622,1022421581367271574),(1623,841824919265624663074185379860),(1624,193520355377183),(1625,96722920826073209880666166),(1626,24483552081083509158166556),(1627,186923084324889),(1628,1148554810352115913),(1629,1657386792661942313),(1630,27506124907062259125338139),(1631,8744612478234171687085),(1632,2679109),(1633,169328146489385),(1634,1040449724778659998),(1635,7932955736791659724953),(1636,8523364151435908554902),(1637,1585318751988457545),(1638,169328750510100),(1639,31132717844412317951049746),(1640,1878054926790713394),(1641,8191327264458147291289),(1642,999917329071923353),(1643,1261048030589820950),(1644,126038486647647109917327401),(1645,1153058409375523029),(1646,8523364151435908800665),(1647,13020618931),(1648,1121515067961434281),(1649,1531274456948449348),(1651,102266125508775),(1652,102770059122647514673905689),(1653,1085494518957662409),(1654,10182981076687983411221),(1655,1540292101295194191),(1656,4169446102448839639090),(1657,186923151433747),(1658,8855504628902889234586),(1659,1540282755445907475),(1660,487343506080444590341741575926080321323026),(1661,127558852436134),(1662,1585336893124976672),(1663,1540282755445858323),(1664,1441221707330707497),(1665,2580789),(1666,7261357683376951388031920141221906),(1667,1477228511835529224),(1668,1270064574820999191),(1669,114912791191752),(1670,66498779238544706291056787),(1671,15906349212),(1673,2580601),(1674,881451695461622613920129990684),(1675,1121523315976626377),(1676,10403119253),(1678,162730472685576),(1679,1040455772025577647),(1680,193520355352608),(1681,990912328639266975),(1682,8117553796212875002005),(1683,12101392913613734617113),(1684,12765570287405265018909),(1686,129206710624419),(1687,175930383753241),(1688,968391030155190343),(1689,124259512279187),(1690,186922815889437),(1691,75263823616291722141278360),(1692,1914091971422289993),(1693,1657386792661917765),(1694,552187756521978180129649016978),(1695,1540282755446382662),(1696,1540340480276619349),(1697,970651380441328343035581005902),(1698,10182981049200192692242),(1699,145690391314460),(1700,17047027771),(1701,67103463621898386485379224),(1702,67103500542409781875867800),(1703,8634040089182888378454),(1704,13624737989),(1705,1612349146650714147),(1706,1441214007326613529),(1707,1121528813870317752),(1708,15237506057474258165830),(1709,33852911673072115048087580),(1710,213310087823369),(1711,5172631010476250655314609458978974),(1712,1720444884228071486),(1713,1603343596932210761),(1715,196269402898482),(1717,77077212341196320501153951),(1718,117661368910023),(1719,124824616492546812467724306),(1720,169882130669609),(1721,3615976216347537719321),(1722,1544752266052026376),(1723,6369414459848860486064506487029797),(1724,544982288182951961),(1725,85772108750997),(1726,12765570287955625025562),(1727,1720444884026613839),(1728,569519823655680271254642270358),(1729,71637046152936537535758494),(1730,70125667436420724566597785),(1731,9187518980837935972488),(1732,131957099798564),(1733,8597182655677521797270),(1734,15504007314),(1735,100065961246871),(1736,27985068067),(1737,77077876496054313656377531),(1738,486442641329258546),(1739,1459212463790161989),(1740,1148521271623344298),(1741,169331434946596),(1742,1603450799382822948),(1743,508966135682007081),(1744,508965587268288553),(1745,3023205),(1746,1153061707037761695),(1747,210018935758942),(1748,855786745484386458),(1749,1035945575865442501),(1750,8117553797862075695257),(1751,31133049908326391303356434),(1752,75264524574546076341141640),(1753,70730351788228314702299290),(1754,1544791303614152742),(1755,23891632173),(1756,14966595740),(1757,860289795624386715),(1758,990912328840634522),(1760,3136257265096450080786),(1761,12544200349122673811493),(1763,1022576859644949536925567754265),(1764,75264229494198190269325506),(1765,75264155684703897294225574),(1766,423388948212629529),(1767,1333127614860410916),(1768,1153058408301404313),(1769,26106159122),(1770,136351925338174),(1771,1004406083547381919),(1772,66527702040617),(1773,1585317651738239001),(1774,1396185707164614694),(1775,1058470171944542381),(1776,20669939757),(1777,210015244656719),(1778,8670956121172135600275),(1779,21475344413),(1780,8191322758109136625814),(1781,881516078029444208515036291092),(1782,14093884491595019575358),(1783,7010555477762724143267),(1784,14094319715),(1785,12617996332616565317663),(1786,66527634800690),(1787,7859114700806605160595),(1788,990912328840544404),(1789,7018411948854286449054533474811925),(1790,3615985224646505578546),(1791,69823804902878945012416674),(1792,1630372891680661546),(1793,12617982821817683206169),(1794,1121523315305283753),(1795,7969853728537095381128),(1796,9408897926320587399322),(1798,13208364209366475989071),(1799,342297763620593673),(1800,8670825501388973662362),(1801,1085494518957285542),(1802,8120680477),(1803,1044962120431952041),(1804,1657386792661884969),(1805,188574767702071),(1806,1148554810352263384),(1807,175925887361063),(1808,169328817528867),(1810,69520023853916902279889046),(1811,140202632241335),(1812,131954214576300),(1813,140202431078590),(1815,188022595969046),(1816,828762948696006679),(1817,1720444882751512638),(1818,140754602647735),(1819,1540300897656692758),(1820,8560262138234816569415),(1821,175933739221052),(1822,8560194581487600410695),(1823,195717969240100),(1824,1720444883825385534),(1825,162730741145638),(1826,12617982821817884336153),(1827,8080646800015889784982),(1828,188022595969094),(1829,1540287703517159497),(1830,20669898772),(1831,1062978720179380399),(1833,391845606865444884),(1834,20669816852),(1835,21545207955883678162951812450703041225798037915947646169874453),(1836,1585336893997506640),(1837,64382716206256697879199880),(1838,8006846305221964112018),(1839,1720444884026613847),(1840,66528037658692),(1841,103914050592914),(1842,594281949503896141948596985914),(1843,995399983804268701),(1844,4169315483214023999516),(1845,8560329705973458854034),(1846,1396218151280459814),(1847,14463967798669093511201),(1848,1044962122311000233),(1849,1085494518957334697),(1850,231451761541156),(1851,1441214006856900640),(1852,13020651699),(1853,7748727318113949533057877208006722),(1854,1062978718233223331),(1855,1630365194897940554),(1856,1153058409375260841),(1857,1153058409979240617),(1858,1062978719843934403),(1859,1603450796698271764),(1860,871611341558249396141625507872),(1861,534854781291855223646099546248),(1862,124258908037267),(1863,4685914397519326462002),(1864,29621892683356498238521369),(1865,130307363242181),(1866,124808261599429),(1868,990912328102273171),(1869,75263823593768775262331042),(1870,1396163716931960857),(1871,74961407666922430445822099),(1872,140754602803387),(1873,945824577541351404649922805790),(1874,1035952723227951303),(1875,66528037658660),(1876,1445703313101611033),(1877,1058467972988494019),(1878,11437553330685045260313),(1879,1657386792527847503),(1880,210015244574767),(1881,12618144951404268347417),(1882,129207314702514),(1883,5152195083914909636979437472039066),(1884,7969714099905478328343),(1885,9408961006404063682718),(1886,1121523865061089433),(1887,12617996332616565383199),(1888,115465033918152339079446559),(1889,129758144454851),(1890,8117540287063797227672),(1892,210015244476471),(1893,4169328985766367576092),(1896,1747458785142210588),(1898,68310876623829394643009699),(1899,210015244501023),(1900,25636626463),(1901,11216124833512066236456),(1902,193521361985568),(1903,175929175679008),(1904,210015244443679),(1905,508958439838654489),(1907,195719647174733),(1908,107212853936277),(1909,1396163717401862169),(1910,207265190436932),(1911,1720571878760570927),(1912,15168061523),(1913,229255422640164),(1914,1062978719843836067),(1915,579413369261873683508621492378),(1916,819753550150434983),(1917,4706091024657542326584349174341795),(1918,210015244574799),(1919,89620667891861),(1920,1148520721666203814),(1922,10920801280799883427865),(1923,1878051627987542084),(1924,124259244089522),(1926,1396185707433091110),(1927,2793753),(1928,999917329072120009),(1929,169330495610909),(1931,70124745022643199228035208),(1932,1121523865060974745),(1933,70126073332352037504467080),(1934,140754602614959),(1935,62126568202281),(1936,1121514518205620393),(1937,12618257545243579269175),(1938,616563659809352239834249511062),(1939,12684984469),(1941,999919528028291269),(1942,16107839691),(1943,8855437074908613066961),(1944,66499000712091072300875962),(1945,195720318345284),(1946,102265051635863),(1947,93695551441268998171746359),(1948,67103463608383188885553298),(1949,860289795624386711),(1950,102265856147493),(1952,71032472540147332377280711),(1953,1004412131129745566),(1954,213864877146146),(1955,1044962122311065775),(1956,792315780285699278718835720220),(1957,140754602909883),(1958,968380583385489559),(1959,990909029500002451),(1960,1148540515224379579),(1961,8191322759759008489673),(1962,8855495625552529318092),(1963,7896107292886314451095),(1964,69823399110542519071654035),(1965,1121523315976249510),(1966,119860459299015),(1967,8855473100950074122326),(1968,8707921659766834151596),(1969,8670969634170376544442),(1970,46733874995221),(1972,1144046262183968936),(1974,126456052383812),(1975,819742003801809045),(1976,8191340772507713486999),(1977,9408825884121323061434),(1978,140754602877111),(1979,75264155603631956639121576),(1980,70730646913609997017858216),(1981,7933050311282644942999),(1982,1121523864993865881),(1983,1148540515224502446),(1984,140202699612334),(1985,12684927138),(1986,66527030820923),(1987,968391031027605652),(1988,121510733455532),(1989,8892371099300230848670),(1990,1044962121036144806),(1991,1085494517682479270),(1992,1603450799047196717),(1993,980556116875652175360547979300),(1994,31132976175410885589000222),(1995,69823399142077063520346248),(1997,9408961006405204795575),(1998,1697913690542153753),(1999,1396185707164540963),(2000,1040455773703495846),(2001,616563660990087993334540337338),(2002,14295916630),(2003,76775312801574203954585758),(2004,8855495617304178679971),(2005,264946674347497482404600463388),(2006,544994385696800827),(2007,140202632208559),(2009,1121513418693992617),(2010,1121518367436087494),(2011,136901614297225),(2012,14698569890),(2013,69521425968616984666505402),(2014,1914091971288031279),(2015,77682376290325531360313508),(2016,1080981572541087827),(2017,8523224525002509721750),(2018,8892393620597372215465),(2019,56221839725553345283408008),(2021,5030567484122876373856105905963156),(2022,9408879910273146044591),(2023,15906177189),(2024,999917328065290387),(2025,9445818463005819003055),(2026,8117553787416043864223),(2027,8523418197381021769911),(2028,1040455773166526630),(2029,127006881923235),(2030,927846539149631662),(2031,113262516986039),(2032,8523364145387923792055),(2034,614076899398386930474187800738),(2035,1040449724778561682),(2036,7010591510957521100953),(2037,1040445326866325670),(2038,8523301092793580413097),(2039,549711573953698099439372484767),(2040,7969952822025031712914),(2041,140201558532279),(2042,213859441090578),(2043,7010587004609718722710),(2044,1153061707239243959),(2045,9408879927317589729454),(2046,860287595661549730),(2047,66498779337643686885818418),(2048,8634067138824910708890),(2049,878301993499820183),(2050,13208350698567593484326),(2051,9187464955237546303636),(2052,117659959255191),(2053,842270998262964375),(2054,8892389113699948134556),(2055,131957099798596),(2056,115460667695267),(2057,684598826581549141),(2058,3615944684551600037929),(2059,140754602909903),(2060,13135162773048992120900),(2061,124259512524978),(2062,2924865),(2063,8117553791814291906722),(2064,14315177848892333588552),(2065,66527634685988),(2067,71032583243129772234465454),(2068,1148547112294138043),(2069,631415616398945729796646625467),(2070,846821717518113724626027495518),(2071,131957301944492),(2072,127007687327907),(2073,12483289151),(2074,129207314702509),(2075,124258908332195),(2076,13208364209366475874383),(2077,4132561623149070090268),(2078,1148531167496462510),(2079,837739355384012825),(2080,122610245099694),(2081,17047404639),(2083,8634062630276407222431),(2084,99141657449598617896943640),(2085,3080440),(2086,7010587003510207103145),(2087,8191340772507579359426),(2088,139652205330584),(2090,127007687491747),(2091,90717830266948),(2092,195729177788484),(2093,8634062631925674623125),(2094,17047175336),(2095,102265185853589),(2096,67103537435890781596934330),(2097,819738699293483032),(2098,1062978719843868847),(2099,1148539964663218358),(2100,1121515067961319577),(2101,968380583385440407),(2102,140201558532283),(2103,16108044397),(2104,954873083440857138),(2106,4169459615447818870857),(2108,139654083764327),(2109,534854781365651207139991150728),(2111,8855491124151589601401),(2112,14094393464879741657182),(2113,127007687401635),(2114,20671053992),(2115,1400681610680279065),(2116,77078171621434346637312168),(2117,1153061708111864023),(2118,9408830389920309264546),(2119,65289041739672835490742408),(2120,1144046262452650184),(2121,68312500148999056084426939),(2122,616564568016525613482655465634),(2123,71333560125763489681965218),(2124,77077138554220025931382943),(2125,8117553796212875280533),(2126,1080992567658086527),(2127,106663500767381),(2128,13422469189),(2129,70125667467950870230540424),(2130,128658296529007),(2132,963883583378350277),(2133,140754602909911),(2134,1153061707037655198),(2135,527423211493718783650184741012),(2136,968380584794800279),(2137,1720444883825385559),(2139,7221151909703515439184013160579090),(2140,195720653889581),(2141,1531274456545771549),(2142,4787176090580609573917170106278035),(2143,12483625087),(2144,75263823593768775060996251),(2145,186922681647133),(2146,67103500542408131735937186),(2147,8707921659766834151599),(2148,539059443551759349404209521211235583098903),(2149,107606942218117509823504412),(2150,8191345281054606319778),(2151,8670969634721742938274),(2152,235860075986976),(2153,1148540515224240286),(2154,63475763668198435427893396),(2155,959377234770280594),(2156,42374010728325080449711114990290010276),(2157,1148554810352017561),(2158,1148554810352165051),(2159,136902687924377),(2160,552184733137414379198139777171),(2161,1080990366889853096),(2162,1396233544444084286),(2163,14094370921041806483550),(2164,8670956116773887688850),(2165,77077691956548834019262623),(2166,124258908389563),(2167,8855491107651800850519),(2168,1058472920119525563),(2169,8707921672961711890605),(2170,9408897943914652590239),(2171,8523251546600273993878),(2172,76775645036643205490835518),(2173,1040455772025512105),(2174,8154447285459940237467),(2176,581897108391433735659549286578),(2177,12618608891992795234386),(2178,65289927305006456960729237),(2179,71335294313378246397517979),(2180,1058470720022175893),(2181,140204377505982),(2183,8523323612441722732690),(2184,1116992771199557683),(2186,1062978719843737773),(2188,8707921661966058504338),(2192,8707921672961846010012),(2194,106663500800151),(2197,1035950523265114306),(2198,8117553791813754970268),(2204,8523251547150365376687),(2206,1080990366621302911),(2207,1917027),(2208,8117553799512148492474),(2209,1058450378587398298),(2211,139654083764331),(2212,508965587268329513),(2214,1376293),(2216,131957100421241),(2217,195724344836164),(2222,1040455772025512107),(2223,8486466160788306337886),(2224,70730683861140239514165410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2226271 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f541568fe72181 0x26642ba8d8d0db2 0x458473343c189be 0x3f9c1cf846d0b26) (w 0x22ce81b821f001e 0x3cac1e08a2511ae 0xa8c26f8c371b1a 0x30ec45948d7808e)) (q (w 0x28947958d8d11ae 0xa8c26f83c1186e 0x2c6c48242a3808e 0x23421e0c8ff120e) (w 0x22ce4a588e72292 0x259246bcd8d008d 0xf947bb48ff87d6 0x25964b48940920b))) (q (q (w 0x18624b4cc430639 0x28a602389d78c46 0x293e30c8395001d 0x11cc3624a538ae6) (w 0x186c2c9826908f6 0xe54199857b01e6 0x3c2728a531452 0x11ce61b80470c46)) (q (w 0x2be057816702a5 0x188c23982ad11b1 0x386c28a4167808e 0x28a6821892911ce) (w 0x2b662608a7792a6 0xab40e783c50db2 0x186c30c83eb001e 0x11c3118d8d02ce)))) (q (q (q (w 0x11ca0b3c2a3186e 0x137c6c68abd2106 0xa8c3118c3702ce 0x139c4a84167808e) (w 0x11ce52a861a8547 0x173c2bd83951cf1 0x11cc30c8fb901f2 0x3a2e7c167008e)) (q (w 0x164c83281250722 0x15d4236844f144a 0x260a1c8c1670af6 0xc5c0078eab144a) (w 0x3ee40b3839101f6 0x11c2e786292122 0x173e7d4831e8723 0x11cc07c82ad043a))) (q (q (w 0x70c3e54951808e 0x11cc7f789510c36 0xe441568337008e 0x3f3c727495182ce) (w 0x11c7f7803b1486 0x3e42e74b05855a 0x87458284df123a 0xe44156800d0012)) (q (w 0x11c4a886290c56 0x11c4a886292122 0x173e6158b928723 0x17b446b88e101f6) (w 0xe4602383910da6 0xa8c36c897b001d 0xa8e0b383911f72 0x424246bc49b1661))))) (q (q (q (q (w 0x235c30d8629136e 0x59c023836b039e 0xa8c1c88039006e 0x238622689b68547) (w 0x31fc51386651199 0xf044e183ad0336 0x201440589ef132e 0x353a1e0d0f909ee)) (q (w 0xf047e084c31912 0x43e403088c121f2 0xb840e4805f1eee 0x197a1e0c3370c3e) (w 0x23062c98221024e 0x15ec236891d843e 0x17b400780fb1332 0xa8c36985ef0be2))) (q (q (w 0xa8e02383910072 0x293a1c8c3950c31 0x3e47f7857b055e 0x59c023862308e6) (w 0xfac18349518546 0x254449f86190af6 0x11c15186231f72 0x14543da8a2e92a3)) (q (w 0x137c494904311ce 0x69c0e18b050982 0x238430d83c51fbe 0x188c0b38337154a) (w 0x1ed64a882a3008e 0xe6c470c02d1881 0xf1453b439b9886 0xe6c18f81830c3a)))) (q (q (q (w 0x137c26080f90f6a 0x11c31184731fde 0x59c7ef82a3055a 0xf4438b439b92a2) (w 0xdc7d3861a87a3 0x59c4a889b90736 0x59e02382a30c46 0xa8e07d85cf1331)) (q (w 0x87c01c84411181 0x3ec4cc82a30af6 0x1b4c2f885ed1b1a 0x21d20b3c04702ce) (w 0x1f2a1cdc00f089e 0x173e4a988e7068a 0x1ed610a86770cb5 0x3ee42b781cf1d6d))) (q (q (w 0x1f2e01c80370dae 0x1f2c36c8bd51df1 0x3e8424f86190c56 0x1f2e0b380470072) (w 0x186a460c26d0c35 0x20744b7495184d2 0x42724bdc21b0cc2 0x3bdc1904a2787c2)) (q (w 0x289c53bce79149f 0xec07c815112a6 0x289e02387cb02ce 0x2304239881d1fcd) (w 0x18645138035188a 0x289e3e58167008e 0x2c160a7815121c1 0x113c6918a250cb1)))))) (q (q (q (q (q (w 0x2c6e07c8b05001e 0x3f9a5adca2702ce 0x172c30c84731bca 0x59c0238a2716b6) (w 0x3f9c30c4a278f96 0x33d44274b5b8b96 0x86c3308571089e 0x18a4848484f9c9e)) (q (w 0x289e0238a271727 0x289c4278b1b0075 0x420c02387cb02ce 0x289e7dc884f808e) (w 0x18a458dc3f118c1 0xec10b832108e6 0xc840c18dca9763 0x15bc5138bb102a2))) (q (q (w 0x213c36b84e509be 0x15be3e58167008e 0x1f2e4928fc10a29 0x1862427c9651229) (w 0x2c5ad4965893e 0x2072513c62312ca 0x289c007803b1182 0x289e311896508e6)) (q (w 0x275e02389d70add 0x87c62182211bad 0x3c4eb83951a46 0x289c01a80f9160a) (w 0x11c2b78fb902ce 0x11cc4bd803a93af 0x236c328851492f7 0x226c3d888151462)))) (q (q (q (w 0xd1447348db9b4e 0xa9c46d8952944f 0x113c6918c431866 0x25ec2de8b05001e) (w 0xf1480681a701e6 0x275c55287b50c36 0x188c4b285951f72 0x236e02381670ade)) (q (w 0x2b6462188e11641 0x2bb40c1861d078a 0x53c61983212286 0xec2de80f902a2) (w 0x236c00682ad1372 0x11c2b7862312ca 0x26e401d456f82ce 0x25ee01a8a7691b7))) (q (q (w 0x187c007826d1039 0x295430f481d8076 0xdaa40ec81d13af 0x293c2be8abb0782) (w 0x126400780fb16f2 0x59c40e80390b72 0x17bc36a86d30bb6 0x11c2b785ed0be2)) (q (w 0xaec542884e8783 0x207641c87a50fd6 0x251c4868bb711a5 0x21ac44d9081129a) (w 0x19946cf481d903a 0x162c179881c909f 0xc8c03081230102 0x1484292805f0dee))))) (q (q (q (q (w 0x172c07d83e70a4e 0xf1424f800f0076 0x1b4c0b385950782 0x17b42f885ef0daa) (w 0x293a040c0470ade 0x1ec457343c186d6 0x17b45c9481d9136 0x206040856f008e)) (q (w 0x14b437b80c70039 0x1b4c1f385391e36 0x23846218c4e818f 0xe4486c52511a7) (w 0x1b546c680fb0782 0x15bc2f685f10bde 0x1cfc36243c1808e 0x7241468b970e7f))) (q (q (w 0x2de430f8a4f043e 0x3c24f849901f6 0x3d624a3c5cb188a 0x16e46c6803b06aa) (w 0x17bc36a8167128e 0x188c2b785ed0be2 0x2061e08081008e 0x20407c815112f5)) (q (w 0x15bc2f785f10bda 0x1862040c04702ce 0x11cc386416787d6 0x36341e0c00f02ce) (w 0x2f321f5c081008e 0x58c06a456f8a92 0xc7a4a3c0f31836 0x34a4a6c5771886)))) (q (q (q (w 0x251c0b18a778dda 0x15bc4a680f31836 0x60c49f8707055a 0x186c0e18ab70042) (w 0x20430c83ef0166 0xfac01d80470be2 0x234415f890a929b 0x2a161ad870c857f)) (q (w 0x15ec22684411239 0x139c07d89990076 0x24760408a850012 0x3ee40078f2b11fd) (w 0x177c83a4abb808e 0x2a1455d803a95b3 0x24746c6891d0102 0x3643e64abb808e))) (q (q (w 0x2cc590c021160b 0x1ba437586d909be 0x2aec2f882ad0e0e 0x24744a6862b0c52) (w 0x25360408047150a 0x2d6e00783e1111d 0x36e453b4b79808e 0x251e0798c1b128e)) (q (w 0x15ba4b4c9690af1 0x71c0108969128e 0x17bc1ca861b1182 0x3ee4007888f0e12) (w 0x16fc023803b06b6 0x25342dd8b790166 0x41b446c456f8102 0x234a46cc5f1055a))))))) (q (q (q (q (q (q (w 0xec29288d3882a 0x251e00582af01f6 0x16fc02388d90ade 0x2c122b7c081129a) (w 0xd6c38486e90dd6 0x18ac01085bf0076 0x2cc023856f0c52 0x15be040894d0b76)) (q (w 0x25a60068b1b0075 0x27de46889f71215 0x25342df89470add 0x17bc30d456f8102) (w 0x16fc01d800f03a2 0x15bc040804707d6 0x251e375870887d7 0x2aec2df803b1f9a))) (q (q (w 0xd64153804707d6 0x186a1f5c0810ade 0x17c40e78f01128e 0x234c01d494786b2) (w 0x3ec48e831b0b7e 0xd644a383eb0016 0x204023856f054e 0x15be1ae870c87d7)) (q (w 0xfae04083eb0b82 0x15ec2b9811b04a5 0x234e1f8861884a7 0x24764b2893f0af5) (w 0x29f24a3c67900fd 0x16ec5de494d8a7e 0x18d417a4a778b2a 0x29dc29f86f10dea)))) (q (q (q (w 0x37448714a7786be 0xd6c1af8a770a86 0x1fa53bc7070e12 0x267c49e4a7d9d26) (w 0x23c472988de933f 0x3de246fc8b11242 0x42ac135843f0c62 0x32e45f88ac906fa)) (q (w 0x17041b14a7794ee 0x1c1a55dc9b10e12 0x374253bca771efe 0x405c53b4b058a86) (w 0x3544749866094ef 0x237c2ee899e9637 0x140c28580610a86 0x317c33b8f891636))) (q (q (w 0x136455d826f04d6 0x32e438490ab202e 0x43744d88f9b14ee 0x18c4095843e933f) (w 0x32e44d885c1133e 0x2c6c32e499fa02e 0x267c8714abb9aa2 0x267c81489eb133f)) (q (w 0xd84869499f94ee 0x3dfa4f5cf1d0e0e 0x3c744f5870b1c56 0xea4cfc99f13d7) (w 0x394c4944b799c56 0x2e4e47c88e71172 0x239c45c8a3d1251 0xcdc8558a3d91f2))))) (q (q (q (q (w 0x2e5e384899f160a 0x175a5d8c3371479 0x36948564bb79722 0x29de53b84151773) (w 0xbbc3798f8102e1 0x267c53b8b971e3a 0x2f84381893c933f 0xce451e4703a0de)) (q (w 0x16ec53bc8f911ce 0x2ef603b8508972f 0xa16107828504e5 0x36e414281eb1d15) (w 0x21848a0858f1f12 0x12c41e78867128a 0xbcc83486f71216 0x252c494803b21c6))) (q (q (w 0x2e5c2a18595127a 0x16ec2df85c10e0a 0x3c5a0f5c99f0e1e 0x219e4e4836314aa) (w 0x13646428f891d89 0x1ec43e38ade972f 0xa7419c8161059a 0x20c47c88e71172)) (q (w 0x2f0e0f58a77137a 0xbcc4cf870f21c5 0x7ac0b885430dee 0x43ac01d41eb9786) (w 0x2f1601b90ea9787 0x58c08e81210a0d 0x15ec2f98306979b 0x13642df844d088a)))) (q (q (q (w 0x2fc61c7904e979f 0x24f4494906f21dd 0xea5f9c99f0e1e 0x10541c38bc5179e) (w 0x18c4b14bc589b2 0x1d9c4c58ae9187e 0xf4c1ea89c512ee 0x2bec5ac8835107a)) (q (w 0x41a47f888b90742 0x239c83787550e06 0x24f44a286810bca 0x2fcc29f89291296) (w 0x7ac5e2870f09b2 0x41bc3574963933e 0x12c45c28b6710d6 0x24f44a286811216))) (q (q (w 0x41a43814b599296 0x3ed41e28b5903d2 0x2f144b185bb0a6a 0x7ae4cf870f03d6) (w 0xba417182ab1125 0x1704382803b038a 0x13646a547038b7e 0xe1c7158bc292c7)) (q (w 0x3e225acc359082a 0xec8a081c5050a 0x16fc2e0870510c2 0xbc437b863b02e2) (w 0x7ac5ac870f0a86 0x5c2142c4d9133e 0x1c32430c63b0e06 0xfdc1fa8c391fe6)))))) (q (q (q (q (q (w 0x258c017802b097e 0x1c3c26c8b59050a 0x3aaa1fac1eb133e 0xfd426c904f09fa) (w 0x2d6414288610dee 0x267c38781eb09b2 0x93c1af829087eb 0x15ec32986570e1a)) (q (w 0x14247f88d191a66 0x7ac5ac83310e1e 0xfde5cb84d9133e 0xfd225fc325057d) (w 0xa1425f82ef0e06 0x24f41e781eb0e1e 0x2f1447c89291216 0x5c2142c99f17e6))) (q (q (w 0x1a0438c43f59c4e 0x3ecc49e894b128a 0x1c3c83781eb050a 0x27d447c44bf933e) (w 0x3a32bc93d11a2 0x142443780770be6 0x372381c4d90a06 0xed4210800f00ee)) (q (w 0x14417240dd8e06 0x21862848ff10556 0x218403f86630cad 0x17043828bcd01ba) (w 0x2d6429f86f707ea 0x13647d984bf1a5a 0x3764cf81eb050a 0xfdc214800b18a9)))) (q (q (q (w 0x34b40d0853f1fe2 0xa147d984d9097e 0x3edc4cf86eb05e2 0x13a1fac1eb01ba) (w 0x3c7c47c43f79b56 0x21864a5865791a2 0xfd41fb8e2b066e 0x2d6406e86eb1f6e)) (q (w 0xa1429f8fb3097e 0x7ac4cf870f09b2 0x3e8c1ac8c0681bb 0xa1606e85bb03d6) (w 0xa147a98ff3180d 0x13640f580dd0b76 0xa9c0d5870c81bb 0x235c00741eb86b2))) (q (q (w 0x177c56342858492 0x7ac468894511f2 0x41bc33c807f0a06 0x150c6ab8e050dee) (w 0x293a0f5c0dd09b2 0x17c41728fcd140e 0xfd61ac8bd5054e 0x34cc028861305cd)) (q (w 0x1bdc2848ff10556 0x3fe21fbc0dd09b2 0xa3a25fc6e9202e 0xa1479c499f8392) (w 0x2b1e1139096850b 0x258a5acc2a92061 0x267c1488331158e 0x12fc379870f0cf2))))) (q (q (q (q (w 0x136406e8b591f5e 0x16fc37480e8897f 0x33ec89c499f8b82 0x1bcc382803b03a2) (w 0x12fc2df85c1133e 0x7ac1fa801f07ee 0x1bda1fac4d901ba 0x12fe6ab83f7928e)) (q (w 0x1bcc30c87051959 0x4234503899f2152 0x12fc27e90010ae6 0x7ac5ac83f51aa2) (w 0x30da0f5c4d901ba 0x13642818ff10356 0x405c6d280e887eb 0xd6415383f50dda))) (q (q (w 0x19e485e40e985e2 0xe44d882270522 0x89e00584d91b66 0xec1fac35f21ed) (w 0x14411385bf0b82 0x3fc42c68d190556 0x2d640d085030a12 0x27aa113c4d901ba)) (q (w 0xbc407482270dda 0x163480f40e985de 0x2f542f782279d2a 0x354426c80dd16b2) (w 0xb54375861c897f 0x94c7f986d90e16 0x35445f8904f0bde 0x3a5468f8f8084a7)))) (q (q (q (w 0xec3768f1c8e17 0x42a4385858d2282 0x12fc12985bf0b82 0x37426c80e91aa2) (w 0x21ec79840e983d6 0x316c40f8ac91f12 0x34cc5ea800f089e 0x2d6407485ed131e)) (q (w 0x3a2a074c0dd09b2 0x381c38641eb979a 0x150c702802103d6 0x7ae07480dd09b2) (w 0x22e46aa901d1751 0xcdc4a588d1128a 0x381426c8ff1186e 0x94e0f580dd1aae))) (q (q (w 0xf041ae80f9015d 0x17a057c00f0bde 0x35ac058899909fe 0x136400582af01f6) (w 0x17bc2c78a528783 0x70c1e0800f015e 0x18ac379870f051e 0x2be06e8a8509b2)) (q (w 0x68438686e721b1 0x36e4745428f8cf2 0x381443f85c10042 0x37426c854303d6) (w 0xf0414741eb81d2 0x37484180e912c6 0x7c12980af09b2 0x2be4d880e903d6)))))))) (q (q (q (q (q (q (q (w 0x94e30f85ef1019 0x381401d81c71eb6 0xabc7f8428f8c56 0x140c25fc7050356) (w 0xafa385c4d90dea 0x19e47c4824f0646 0xafc692850a857f 0x223c4608951078a)) (q (w 0x3c37485ef0722 0x6847c0835b0e12 0xafe26c80dd2106 0xd6c03c8da90669) (w 0x3ec01d805f0a4a 0x16fc26c82bf055e 0xa3c0748c570b82 0x1c2c06e85bf0b82))) (q (q (w 0x170475d81eb015e 0x1b62057c0af0b7e 0xafe158800f0bde 0x319a385c59514e5) (w 0xa3c385480d82be 0x7ac2df85c1051f 0x1c3c654470b81ba 0x23062f783f0903f)) (q (w 0x9c4374861f08e6 0x419c01d870d0e0e 0x35524a8c0dd01d2 0x23e445c83391d52) (w 0x252c473892911a2 0x37440f80e903d6 0xe5484a41eb815e 0x36cc2bd800d0bde)))) (q (q (q (w 0x258e01a870d0292 0x36cc2bd8395111d 0x25444cfc70d0292 0x419c0f5862b1c0a) (w 0x207c07484d90e16 0xa3a057c0af01ba 0x348c2b985bf103e 0x35441fb854309fa)) (q (w 0x2bc06e881f09b2 0x16fc376856a815f 0x12fc37841eb8b82 0x140c06e82f50c56) (w 0x2dfc415428f89b2 0x25148a68b6d0bbe 0x6ac149894b1216 0x15f42ca84d90e0a))) (q (q (w 0xfdc7a8870887ef 0x7ac281828f05e6 0x7ae26c80af01d2 0x2a1405786ed1771) (w 0x3bac5808c3e851f 0xcdc47389291172 0x1840748ff1186e 0x13640f5828f0a12)) (q (w 0xa545bf886887ef 0x453425886b50bbe 0x239c48588d1128a 0x41bc1fb82f31296) (w 0x2bc07481eb051e 0x11ca0f5d0dd09b2 0x17041b1827104a6 0x94e80b87070e12))))) (q (q (q (q (w 0x3a406e86ed0dde 0x385a147c1eb015e 0x3fc4005803b07e2 0x16fc2e08a730c56) (w 0x136414780dd0b2a 0x34640058db287ef 0x3a41fb90671fe2 0x1364147850903d6)) (q (w 0xe401a896887ef 0x6240bf824f0522 0x1dc19882bf2062 0x19e47c483f705e6) (w 0x136414785030a12 0x7ac05780e901ba 0x188c1298bf482ff 0x7ac0bf81898e1e))) (q (q (w 0x3d2a0bfc0e901ba 0x18620f5c0af0dda 0x163474a867900fe 0x3a643738618851f) (w 0x35442df90a9051e 0x251c26c80dd2106 0x59c19942bf82fe 0x2a1482783338bde)) (q (w 0x37426c8947057e 0x7ac70e817f1aa2 0x1bb412941eb81ba 0x16fc854828f2282) (w 0x7ac6a880e901ba 0x2be057817f128e 0x2c00685ef1775 0x37426c80af209e)))) (q (q (q (w 0x6240f5817f01d2 0x2be07480dd03d6 0x409a0bfc5bf11a5 0xabc5e7800f1f02) (w 0x13644c78387082a 0x25ba0f5c0dd0313 0x25a4285909b00aa 0x17b42df85c110de)) (q (w 0x7ac06e84d9131e 0x9c484a4253815e 0xfc4614861920aa 0x17b438690671ec6) (w 0x457458d865a851f 0x1704129803b2152 0x17b40f5828f0b7e 0x37426c80e9015e))) (q (q (w 0x7ac151800e815f 0xfb41f784d92106 0x3a606e85bb1f6a 0x114c6d9802d1e69) (w 0x3d6c43042539ee2 0x1c3419b836714aa 0x1c3c07482530bda 0x3ed41f783ed0e0e)) (q (w 0x136405785bb137a 0x400428140af81ba 0x2d6c15780fb0356 0x14fc31486f10e0a) (w 0x136406e9083015e 0xf8421140e983d6 0x140c2c6800f097a 0xa8c147d0d709b2)))))) (q (q (q (q (q (w 0x140402f42bf89b2 0x79c07d80b10852 0x1b54866800f20d2 0x2adc713888f03a6) (w 0xafc01b83e51f1a 0x420c0f580e9150a 0x18a465c885509b2 0x3a6057853f01ba)) (q (w 0x10b47db80cd1725 0x14242c68061097a 0x33629f84d90a06 0x10340e38e5b05e9) (w 0x1b6430c861b00b2 0xce432b41e78076 0x41a44a588e711f2 0x79c36a805f18ae))) (q (q (w 0x79e29f862910aa 0x23e40f5cd711049 0x3ecc4a588d1128a 0x141c2b48bcd03ce) (w 0x18a442a80cd20b6 0x186a0f3c53f09b2 0x3c2f89031030a 0x170406683b503ce)) (q (w 0x32e407488550b7e 0x2bc06e84d90c52 0x103406a8a7683cf 0x2d640c2813f0c3a) (w 0xa3c79c85f12062 0xed46d982530f5a 0x18a442a80cd20b6 0x2ec209fc53f09b2)))) (q (q (q (w 0x295430f840d01aa 0xec5e68faf0e1a 0x36cc129813f01ee 0x215406683b520b6) (w 0x14fc3148cb901d2 0x79c05780dd09b2 0x3e3416c870c819b 0x18a40f380cd20ce)) (q (w 0x3a406e80af10aa 0x50c06a8a3c819b 0x21bc386833714aa 0x1642848507081a) (w 0xb540c2800f00aa 0x186430d83e107ca 0x3a406685ed131e 0x37431484d910aa))) (q (q (w 0x2e52066c0af0a7e 0x37405780cd0b76 0x170438a856a815f 0xc72066c0af0b7e) (w 0x83414384bb0e7e 0x3767c4858d0ad2 0x220c523914d0579 0xa4c074c94f0dbe)) (q (w 0x3c2f786d91ce6 0x140c030854b00ee 0x1b1209fc4d91bf2 0x37409f41e78976) (w 0x3342b5803b0e0a 0x2bc2df85c111b2 0xa3e057873a81bb 0x17c416b42bf81ba))))) (q (q (q (q (w 0x17bc0b342d5927e 0x1b1412688ba82cf 0x126c30f81d30516 0x3c07d857b092a) (w 0xec26c8f892106 0x15cc4cc82d485b3 0xd7401d816705b2 0x2a1471382bf0e1a)) (q (w 0xcca06ec4d901ba 0x59e542904f1aa2 0x42a430c888f044d 0x59c2df85c111b6) (w 0x37626c80dd1aa2 0x1cea0b3c35b2215 0x3a2113c0af019a 0x1b646fc829300c2))) (q (q (w 0x1adc03f84d90bde 0x189c0578f510e12 0x114a074c22701ba 0x3a6429282bf91c2) (w 0x3e0400782af01f6 0x17042df896901d2 0x1fc30a839e81d3 0x83414386b704e6)) (q (w 0x17bc7a88f810e12 0xd6c5a0800e85b3 0x159c16c8f81063b 0x17044b480e91f12) (w 0x37411384d90b7e 0xc40bd8fbe81d3 0x3c24d84411fb6 0xc3418b82490076)))) (q (q (q (w 0x15cc2ba899901e6 0x23fc01d417b89b2 0x136484942d98bde 0x74a186c0e90e1a) (w 0xc3424d862120aa 0x389c31384d90076 0x374386835d150a 0xea186c22701d2)) (q (w 0xcce30886bd0942 0xfde473914d1421 0x2ba40d683ab1311 0x28bc8a685ff1c2a) (w 0x239c494890b11a2 0x22044bb8883106e 0x114c23f894f0dba 0xb6418685db0666))) (q (q (w 0x5ec7c4858d0452 0xcdc1ae86b700fe 0x2a14713870d0e0e 0x374113862701d2) (w 0x3760c480af09b2 0x1eec074cb5d11f1 0xfc41ca8f3082f7 0x18fc33c90fb00fe)) (q (w 0x37405785bf09b2 0x89e74f8df88313 0x17bc53e8b1f001e 0x25a406e80af0312) (w 0x279a0c4c5bf0b82 0x62401d430d8cca 0x242a0c4c5bf0b82 0x253c199c94b14a2))))))) (q (q (q (q (q (q (w 0x2bc2ca81890afa 0x16fc239910a8313 0x12f60c480af0b82 0xfc430f8a552215) (w 0x16fc2e084bd0bde 0x187a0c4c189015e 0x12f60e3861b1182 0x9cc07e802b0449)) (q (w 0x2c1ca86150af2 0x2fac0d38e6c897f 0x1c1425f8d1f0c42 0x17bc2e084d90d7e) (w 0x152c08a82de897f 0x426c2bc850501fa 0x22441388621072a 0x136425f8f1d0e12))) (q (q (w 0x16fc2e0896901ba 0x25dc2f7800b0c4e 0x2bc0c486dd1102 0x400433e80fc897f) (w 0x12fc4a7456b80fe 0x170406e800b0ad6 0x89c58f44bf815e 0x12fc00780af01ba)) (q (w 0x89e2df85c112d2 0x12fc113847900fd 0x291c84242279f02 0x57c2558cb4897f) (w 0x24a42e985d10e9a 0x15ae44588311216 0x3e0430ac2512096 0x89c2be8f890452)))) (q (q (q (w 0x34a113c0af0b2a 0x402417b854b022a 0xe3c0e8850501fa 0x223c30d909b0af2) (w 0x136400585ef0722 0x11c436240d38042 0x9a409f83bd08f2 0x37406983f10c3e)) (q (w 0xec05784bd12d2 0x6242e085bf044e 0x3e241148614827f 0x165401d813f0afa) (w 0x4fe05785c10b7e 0x6264a58e7f1289 0x89e057813f0e75 0x177c14e85130599))) (q (q (w 0x24a44a288f911ce 0x1b74441888112ee 0xcdc7d78615129e 0xe546ff42698e1a) (w 0x36cc2bd800d0bde 0xe4601b814906c2 0xa140048331158d 0x9a41c8803b06c6)) (q (w 0x2f2c2be8f890452 0x1c1c35f86b700fe 0x1364113870d0c4e 0x89e09f80dd015e) (w 0x9a64948b0f11cd 0x11c66c68efb001d 0x13642b98d5110ad 0x12f2289c13f01ba))))) (q (q (q (q (w 0x79230ac36320ce 0x16c30a8fc305da 0x15ec50d814920be 0x37405784d91ee2) (w 0x79609f870d044e 0x72401d849b0c3d 0x1856386861506be 0x79230ec037133d)) (q (w 0x89c30e80dd0c2a 0x187a0f2c4d9027e 0xd8c833827107e2 0x12fc50646bf8e1a) (w 0x11ca377c94f0dcf 0x1c3483386bf0bde 0x3740f286ee8d7f 0x413a0f2c513015e))) (q (q (w 0x13640f28bf1111e 0x186209fc227027e 0x34f41cd41e58766 0x7941f8800b089e) (w 0x3e0406e80af09b2 0x25a409f85ed10de 0x1c22113c5bf0b82 0x17b43308bfd04de)) (q (w 0x1c2435b865a8737 0xfc46148a5504da 0xe6e2f6839b089e 0x39cc1cd80d302fd) (w 0x17047c0886f044e 0x17b406e80af0b7e 0x84c0e940d3827e 0x5241b0865b190a)))) (q (q (q (w 0x295413886270d6e 0xc3c1f88c290c32 0x1c343838f63051e 0x17b406e84d901a6) (w 0x16ec39d40d3827e 0x36ca06ec0af01a6 0x376446840f781ee 0x5fe57388e6827f)) (q (w 0x253c36f888112ee 0xec1f785310106 0x13645428e271336 0x301c19b80af0b76) (w 0x35445e5422781a6 0x301c2dd84d90ae6 0x3c221d9c22701a6 0x18841f68db3178e))) (q (q (w 0x29542c785bb09b2 0x114c7b94513980e 0x163428985ef0c22 0x419c7e8828488a7) (w 0xa162dd803907de 0x92c7c383030ddd 0x36343628db300a6 0x114c1af826b0bde)) (q (w 0xec52a84bb0a26 0x3e2405784d9050a 0x301c1d990610b1a 0x34c2dd822701ba) (w 0x18743138390844f 0x3746038227006a 0x89e06985bb09b2 0x2a14222899b0075)))))) (q (q (q (q (q (w 0x23e21c8c5ed0b76 0x1cbc18543b395c2 0x111636e830b911a 0x189c17b8bdd1ba9) (w 0xec36283610286 0x280c832823b001e 0x163461884bb0cb6 0x413c42b858f1f12)) (q (w 0xe447b18337015e 0x136418785bb0e1a 0x34c11380dd0bda 0x252436d893a81a7) (w 0x41fc48489271286 0x2bc06985bb20de 0xa5c1928ffe81bb 0xba44d088e6844f))) (q (q (w 0x2a4c34a81a7078e 0xd6c4408d5912da 0xec36e83cf1482 0x24f4494890b128a) (w 0x85c836831885d3 0x1b121c8c2ad0076 0x7ee14581fb0496 0x152c06280d105d1)) (q (w 0x16fc2ca8df90a06 0x2bc26c80d30b82 0x2cf453540c58b76 0xf3c5208a49078e) (w 0x24a4485894511ce 0x32fa174cbe1127a 0x10fc36287051a1e 0x2a4c1744453850e)))) (q (q (q (w 0x1b844448881133a 0xba606985bb0b2a 0xedc4708391001d 0x12ec2298030876f) (w 0xba4153803b076e 0x2bc00285c10b7e 0x3a6407980dd01a6 0x253c06285cd2002)) (q (w 0x1a5436340c5815e 0x22344b68d590e5e 0xf3c36e88831102 0x24a4485894511f2) (w 0x1b7206ecbe1127a 0x94401d42e99dda 0x16fc2ca80d301ba 0x253c06285bb0b82))) (q (q (w 0x15ac36e40c5815e 0x16ec2ca8f8104a2 0x3147c482290afa 0xa3c062c0af129e) (w 0xd4542849081bb 0x3142b980390f5a 0x31438643b789b2 0x61c06781f488a7)) (q (w 0x37e428186d91a32 0x7b4145819f09b2 0xec22082d70062 0x389c2298337062a) (w 0x3cc4cc80d3000a 0x15cc1db857501f2 0x2bc06e84d9018a 0x136406285731aa2))))) (q (q (q (q (w 0x37611388f8819f 0x3a2067c4d9019e 0x23e419c80e99a26 0x3544067431591ce) (w 0x33e26c80c50ae6 0x24f44948a8b1215 0x25b21dbc889133a 0x2ba41e782950866)) (q (w 0x242c4a288e70d2a 0x25dc441893d1252 0x1b841db8be11102 0xede229835901a6) (w 0x1b1411d82450cbd 0x3ec151857b092a 0x2674397897e8867 0xf3c4418889111a))) (q (q (w 0x251447c85e50dc2 0x34c49e89291216 0x20c1a543b7876e 0x28bc573828b034e) (w 0x1364603833703da 0xd2e47380d3015e 0x3e4c40180450ee5 0x63c15e8e3f164e)) (q (w 0x153c47382950696 0x1794287822909d6 0x25dc4418a47106e 0x34c49e86e31102) (w 0xa3c71389451216 0x3140678f89076e 0x12ac41385b68697 0x1cbc2ec89f1090a)))) (q (q (q (w 0x222c446806b1062 0x1b840b08b571346 0x23e445c8325052e 0xd2c7dd85371216) (w 0x31406986fb0a9e 0x143c7c482290afa 0x253a062c0cf076e 0x31606280cf815e)) (q (w 0x24c36584871a09 0x2b342008d590096 0x1fb41e78a41078e 0x22045498889133a) (w 0x105401d40938dba 0xede2e085bf0697 0xedc229c4d901b9 0xe845d74485818a))) (q (q (w 0x34c36e88890fda 0x15f419944878b76 0x253c2ca8487090a 0x89c4784333815e) (w 0x31dc864448589b2 0x6740ca89a30e3e 0x1b3c2678adb064a 0x440c47c8a41078e)) (q (w 0x220c3dd8a471252 0x222c41888811526 0x1214320854f0dba 0x8ec36244859216) (w 0x30c425d84878cba 0x163c7c4858d0ace 0x16541a584848923 0x1424885bb0b82))))))))) (q (q (q (q (q (q (q (q (w 0x16fc19980d3015e 0xba449e4333818a 0x129c05c80948697 0xfc3f684010806) (w 0xa5c4d188890f52 0x290412886e1064a 0xec47c8093079e 0xedc49e890b1252)) (q (w 0x34c2dd85c10b2a 0xccc1d080c50b7e 0x1cec049c0af129e 0x13646a640b9815e) (w 0x11344db8bce8667 0xedc836870c876f 0x100e0628093076f 0x341c242cf3711cd))) (q (q (w 0x4400f82ed1622 0x453414481f503e6 0x12464858adb031e 0x15f4431874d0065) (w 0xec23f896b0d46 0x29ac0d382630922 0x1a9c32086fb1756 0x1426c890b079e)) (q (w 0x220c523840311f2 0x25dc444899d0fda 0x1b7444588311102 0x31405c80d3127a) (w 0xa2c3624491815e 0x15ec6428d0b0cee 0x24c3bf44ab89b2 0x6c405188e68a27)))) (q (q (q (w 0x19dc50188d1001e 0x15ec64284ab089e 0x24c069893d09b2 0x144c0d38037018a) (w 0x24f4057800514d6 0x267424880b901a6 0x24a41e786dd1112 0x28e069893d1216)) (q (w 0x163c2c68c3103cd 0x3d8c135904f1796 0x30c488341e789b2 0x15cc2ba844701da) (w 0x79c01d44919d56 0x79e0628093180e 0x3dcc6188497090d 0x25ac226858f1f12))) (q (q (w 0x5344f244ab89b2 0x3d8c25583f303ce 0x31404980a3180e 0x100c06980af000a) (w 0x29b449440938172 0x24c06740a39216 0x2e631681f28127 0x13642818e5d1bf1)) (q (w 0x34e0578166818b 0x79e03b85410a09 0x252c49e86810619 0x18e400e84268807) (w 0x1f5c7fa8d888957 0x220c40183830762 0x114a1c1c6dd201e 0xe7a229c0cd22a2))))) (q (q (q (q (w 0x12bc1c1450587c2 0x252c4948403099e 0x1b744418803128a 0x11742e8440397c2) (w 0x403c1c1845d88c6 0xe0e36e888b1062 0x2d6c289c5f10c35 0x31522a5c62d038e)) (q (w 0x3634282456b872a 0x23e414b84028b6f 0x100c2a58b348807 0x1846275906f07f6) (w 0x184231ccd8d157d 0xec2dd809301a6 0xe0a069c5c10b7e 0x18b40e3861b0bb6))) (q (q (w 0xfec2758beb166a 0x1c5478e4383a0de 0x100c01e83830c23 0xec18e83fb09d6) (w 0x2bc06980090016 0x17042dd85950126 0x1efa069c4530b7e 0x30c18e43838912)) (q (w 0x253a201c5691f12 0x2392069c0af01a6 0x34c14744539ca6 0x150400483c081a7) (w 0xcca1e0c0930a66 0x36ca199c4d913e6 0x74a351c49b072a 0x89c43246c78036)))) (q (q (q (w 0x89e36e888b0ece 0x23944938e53116d 0x89e11386db91ee 0x3c2a5818510f1) (w 0x263c84d8055089e 0x2bc26c85031bf2 0x61606985ed0126 0x1b8e01589ad13c1)) (q (w 0x612385c767187d 0x3a0c2cf81019a 0x37e468c80c50dc6 0x1b8e26c85030a82) (w 0x89c39fc35f1fed 0x12ac371805500a2 0x150405785c10b7e 0x113c03080930a06))) (q (q (w 0x37e484d856b1e5a 0x16ec0c280cd09b2 0x44620c2cf8101a6 0xac43a867f089e) (w 0x17d438144ab805a 0x34c049854110de 0x18445d8910a8ad7 0x2bc06685bb1f02)) (q (w 0x24a066c1850ad6 0xbe40f941858666 0x15ae537893c8667 0x1b8e01b844d1e71) (w 0x239a066c0cd051d 0x25dc49488b91d3a 0x2ef2147c6dd1102 0x9a447c47038a82)))))) (q (q (q (q (q (w 0x3c205863884d3 0x17042df910f1f02 0x198c1a5894e8817 0x17042df800f13c2) (w 0xe8404983b50816 0x1cec05780d3019a 0x17748a9434b815e 0x176c3318ad08c73)) (q (w 0xc42b3886f18e6 0xee41d086371e9e 0x16fc1a585c10076 0x2bc04980cd01a6) (w 0xec20a85bb14ee 0x184406985bf0b82 0x16fc2e0803b015e 0x222a066c0af0e76))) (q (q (w 0x253c069c6df0e16 0x140c2a080af14ca 0x13646fc80610126 0x1846144904c8697) (w 0x45c1a580dd129d 0x3146fc85411cc6 0x24c05784d90a06 0x73400740c58b76)) (q (w 0x9ca06ec505156a 0xa9208bc1f302fa 0x2c3c45b41cd8e7e 0x253c4b6893c854b) (w 0x16dc1cf81a7078a 0x6ac20182730daa 0x2bc26c835b041a 0x3e2414385670126)))) (q (q (q (w 0x372106c0cd018a 0x3a945f140dd9b1a 0x25e400d842918aa 0xbdc06b434b8a82) (w 0x6c2c44403a15e 0x2ec408b442985da 0xd2c17c828f034e 0x104c1cf428f8dce)) (q (w 0x7d400786c50daa 0x5f410582410e7e 0x10a40e286111126 0xa1c373828f06be) (w 0x16fc106894f01ba 0x2bc00285bb1f12 0x334062856701ba 0x3167c084d90126))) (q (q (w 0x1b1417b841d1d15 0x1fc14381cb037e 0x343c19a8db910ee 0xd6c1c880f3042e) (w 0x17042df85bb015e 0x1fe0498541019a 0x35c72d801b05ed 0x7162a0889101bb)) (q (w 0x17342a0807f2281 0x400404983b5001e 0x6fc7b6407f818a 0x64c43b8a430396) (w 0xd6c1c880f3042e 0x40041d085c10b7e 0x72c15482ea8327 0xc544a7420d86be))))) (q (q (q (q (w 0x1fc4498193041a 0xed400780af0b76 0x31480080df0126 0xd7c0e5827280ff) (w 0x30e1ad80c28327 0x18cc0df819f03e5 0xa94472419f850e 0x220c36f88f7124e)) (q (w 0xbe40cf84bf0f5e 0x64c0618db9038a 0x15a428082870416 0x3c03f858f1f12) (w 0xed405780cd0b76 0x16fc01d8093018a 0x34c36d407f8b82 0xd6c15f831a8187))) (q (q (w 0x2c07d8e99055e 0x30c1fa864a818b 0x37e4030805100aa 0x79c2df85c10076) (w 0x16ec26c809300fe 0xd7c0e64055815e 0xec06280548187 0x1562df807f0b82)) (q (w 0x2bc26c87030611 0x1542be85950126 0x4fc4a7405580fe 0x9cc5be81c701a7) (w 0x1b2433182410e0a 0x37c420c841f18c6 0x2bc2e684d92282 0xc4143805b018a)))) (q (q (q (w 0x1541dc900101e2 0x170403f803b0126 0x233a02dc0cd0b7e 0x31647b893b13ea) (w 0x2f843318193827e 0x107417b8d1f0d8a 0x35c8578421081a 0xee401882871cb6)) (q (w 0x7163128004833f 0x71c0e5c01b03e9 0x92c20486c4839b 0xa1c0e381cd0c3e) (w 0x3a340cf41e78dde 0x71426c81e70bee 0x140427e8093015e 0x2c18e8f8900aa))) (q (q (w 0x242df85c10076 0x163c6dc80cd00fe 0x15f42ca830900b6 0x61402ac0af00b6) (w 0x1fe02a8a8480b7 0x22e20c2c5411b09 0x1b7c440897704d2 0x2ac4f2819f929e)) (q (w 0x1a8c7d786ef030a 0x1fc79c858f01fa 0x16c01a805509b2 0x2bc04980cd038a) (w 0x58c2a0840281fb 0x24c29981e883cf 0x417c0f3819f03d3 0x3f400580571b66))))))) (q (q (q (q (q (q (w 0x16c2c7807f1f5e 0x24c26c8039006a 0x23aa02bc0af00aa 0x3e401d807f896e) (w 0x3f626c85730aea 0x67e5f089c71279 0xbdc03080b301ad 0xf141f2819f1ea6)) (q (w 0x12dc21684230036 0x13642a081630076 0x150407e8e270b1e 0x24c05781c500ae) (w 0x15ea07ec055019a 0x1fe15180fb00fe 0x150403f856f01f9 0x24c06681c509b2))) (q (q (w 0x366207ec055015e 0x2c1c007419f8442 0x904250856d0492 0x7ec36284171a1e) (w 0xc620fdc4b70516 0x253c1fb8323071a 0xf7400782ad0422 0x82e00e842707ca)) (q (w 0x12dc10581fb1fe1 0x163c0e284d90076 0x1fa0fdc2f91f12 0x33404984d90782) (w 0x15c2b781fa80ff 0x16c713807f01fa 0x24c06681c500aa 0xd8c386405b815e)))) (q (q (q (w 0x3f602a870c80ff 0x5240fdc6a30af5 0x1bbc0c280fd0417 0x3340e284d900fe) (w 0x16c02b8055015e 0x6c377407f8126 0x84625b842d01fb 0x92601d83610e19)) (q (w 0x3340e2807f0422 0x16c02b8055015e 0x3e3202bc0930a82 0xcdc6ea407f8392) (w 0x16c02b80af0423 0x3db202bc0550e1a 0x16e2a0842b0036 0x1b7c440897721c9))) (q (q (w 0x9a63868337129e 0xb5425b8f5300b6 0x15cc4cc87ad0936 0x2bc06681c509b2) (w 0x389c04980570742 0x301c059405b80aa 0x10ca145ce27186e 0x402405982af0d26)) (q (w 0xa2c1ad803b1ea6 0x389c066809309b2 0x79c0f482688167 0x3e24280856f0166) (w 0x714713805b0b1e 0x15c05780cd00aa 0x3a44a7405b8126 0x15d406f870d066e))))) (q (q (q (q (w 0x16c057805509b2 0x272412981e68167 0x3f484741e789b2 0x1c34823816303ce) (w 0xed402a80af09b2 0x163c02d905b0126 0x15e02b80b309fa 0x15402b82110e19)) (q (w 0xd9402ac05b015e 0x1e42854057819a 0x13247618031001e 0x16e26c86bb050e) (w 0x89a059cdad0125 0x1e4227800f1a5a 0x136428580612136 0x2cc02b85bb015e))) (q (q (w 0x3c468640fd80aa 0x9b408b897883cf 0x18409485710cc2 0x1b744458767187e) (w 0x89a08bc2f90662 0x142c30881e980c2 0x1324107824f0342 0x2cc07e8c310062)) (q (w 0x11f405784d900b6 0x17042dd809300aa 0x1c1406680570662 0x7a4285405b9f02) (w 0x2bc26c80b31e3a 0x3e0402d80570b76 0x159c4298f8080b7 0x33402a805b1f12)))) (q (q (q (w 0x18dc0b281e680b7 0xa1c2648031001e 0x3a059c47d0d76 0x3f67a78637162a) (w 0x445412785db20ad 0x11f46188031041e 0x16c02b83310742 0x68604980cd00aa)) (q (w 0x3c2fa8d2d022d 0x13640d081e70816 0x1c142dd80af038a 0x59402b83310166) (w 0x15402d83b501fa 0x45e2e08093019a 0x18402880c308a5 0x445400785070daa))) (q (q (w 0x30c401884c918c6 0x2bc45b847d09b2 0x24c06683b501fa 0x37bc33180c48187) (w 0x3c20584c90432 0x23dc49380c303ce 0x2cc07e8165022e 0x16fc2dd8055015e)) (q (w 0x24c02d83b50b82 0x1c1406680570662 0x30e61891208167 0x30c401882870d85) (w 0x6fc20e81f8818b 0x17740c98bef0512 0x15c4094806111be 0x17d410c86630cc2)))))) (q (q (q (q (q (w 0x79c205800f0992 0x16fc2dd816505f2 0xcc402d83b50b82 0x2cc0628f1d00ae) (w 0x24c23e80af038a 0x31431b80cd00aa 0x71402a847d0166 0x15e0668093015e)) (q (w 0x15c7c4856710a5 0x15e02a80cd1f02 0x30c4018828718c5 0x15d482f850a80b7) (w 0x105401a84d900ae 0x17b423940b380aa 0x31601a80390e1a 0x13243318f331279))) (q (q (w 0x220c0788837001e 0x136428386df00b6 0xe8401a905f08fa 0x3aac0e280c5082a) (w 0x136402b857500aa 0x24c05980af019a 0x184385405b819e 0x2c436f805f1116)) (q (w 0x25dc56740b1929e 0x20c8258beb1102 0x106a058c0b11bee 0x14cc294852b0812) (w 0x3c38683370162 0x132436a856d0d8a 0x30c81a8853050e 0x16c2c78f891862)))) (q (q (q (w 0x136401a84151f5e 0x3340e2805508fa 0x16e02b80af0126 0x15c06684910075) (w 0x136402a896b00b6 0x2ce2f68ab68163 0xec25b844d090d 0x2c47c4858f1862)) (q (w 0x24c06681c500b6 0x372061c055015e 0x3cec51e854100ee 0x1c3419b814306c2) (w 0x14cc052852a819f 0xedc061800f019e 0x15c057809309b2 0x30c4501903500b6))) (q (q (w 0x3e2406680550b1e 0x2f7c48940558162 0x15e487891711fa 0x16e32683831895) (w 0xfc2049c2410449 0x1b5415881e50016 0x2ccc48d40a592d2 0x2946f88929129e)) (q (w 0x15438a8f1d17d6 0x17044b48fb902ce 0x2dd2052c5bf0b76 0x27e2057c9030bca) (w 0x4449088b11d72 0x175c2038fad02aa 0x12c403084f309de 0x2bc4d18d7914a2))))) (q (q (q (q (w 0x40b4192829700ae 0x26745498b2d1062 0x2224440888b0fda 0x2940818e650dba) (w 0x16ec2ca854702ce 0x3d143eb405780aa 0x240446183b10a96 0x2ea47738ea7032a)) (q (w 0x243c48a85df1cc2 0x2a4c441883707f6 0x385a052c6dd1102 0x13cc81140af8c5a) (w 0x1742058c19b1bd6 0x36dc4f885d3101a 0x94448a88ed014a 0x222c4188883106e))) (q (q (w 0x29636e888d0e5e 0x3a9c5d48a391e79 0x220c41b88810bbe 0x406427889a28187) (w 0x23bc14b8ae3064a 0x187c2ed83c51a7e 0x30c31681c70c36 0x22045498883106e)) (q (w 0x1a41e840c38dba 0x261c4f889a312be 0x6540ce8c870e72 0x34d469f8325052e) (w 0x248c4798adb0986 0x291c4fd82510186 0x1cbc4408a931106 0x165405286dd111a)))) (q (q (q (w 0x23d42ef8ae2814b 0x22040528fc11282 0x15c02a85bb0dba 0xf1405740a582ce) (w 0x177c6d0875d119e 0x246414b89270986 0x2944a1894911ee 0x1542dd859502ce)) (q (w 0x6543bb40a580ae 0x2dec7538e610d02 0x30e48789130cca 0x32bc102868500b5) (w 0x1ce4047878d0fe2 0x27e47b28d3512fa 0x2a4c42689fb1a7e 0x36dc57e82fd1102))) (q (q (w 0x220c41b86651606 0x33675381950dba 0x12a439c87df07ad 0x3d7c5c2830d1396) (w 0x2c0c1d480cd1242 0x220c41b8afd1b6e 0x222c4188889133a 0x220c41b80c30dba)) (q (w 0x25dc444899d10da 0x1c5a066c6dd1102 0x1ce44c4808f1b22 0x42e41ea8c8707a6) (w 0x34d42618d3f13f2 0x33448a8923126e 0x2a4c44189fb106e 0x238a047c6dd1102)))))))) (q (q (q (q (q (w 0x1d14466847515d2 0x20c39c80b1116a 0x274c6db87fd02b2 0x1f2c69a8c870a32) (w 0x3f0449289411272 0x9441ad808f122e 0x291c4fd883717c2 0x25dc444899d1106)) (q (w 0x222c41888811526 0x6e44c2408f8dba 0x25f447887790122 0x370c8618ae310b6) (w 0x65454984c313f2 0x3d9414b8ccc8163 0x2ea46db80b111de 0x20dc4408ea715fa))) (q (q (w 0x26744418a4713f6 0x2f8406186dd1112 0x26744368883106e 0x1b7444089771112) (w 0x30e72b89a28163 0x2b6c69a8325052e 0x2454491893711e6 0x27ec41b8be10162)) (q (w 0x22244ce8883148e 0x1b7444588811526 0x2c459688f48163 0x94436e8881011e) (w 0xfec02a85950a9e 0x15e2dd80a500ae 0x1fe43ca820500b5 0x2c0c00080290e82)))) (q (q (q (w 0x20dc42690b71b6e 0x2524332893b0d02 0x26845eb88e480b7 0x27e44c28083034e) (w 0xf4c1ea88131086 0x1a0426185e51742 0x9442a78ba100b6 0x16ec4938b370986)) (q (w 0x179402a89190b2a 0xbf44a4893b0d02 0x15c4a1810306b6 0x15e02a85bb014a) (w 0x12f202cc0591121 0x15448d405b8c56 0x2c5c14088d0811f 0x41bc6b1883710d2))) (q (q (w 0x229a052c05b1216 0x357c46a8bbf21be 0x187a058c8ef0b2a 0x1e2c0ee81a71a82) (w 0xa0441a883f1526 0x2c479e88bf0bfa 0x165447785df0cca 0x37f445640b18c52)) (q (w 0x2bc1e288e70672 0x3d6c86f8beb0bb6 0x3362ca8d5f038e 0xf143db8aab0c3d) (w 0x33e19c875d0da2 0x33a06ec1eb1179 0x213a07ec4c30bbe 0xce407e88c5064a))))) (q (w 0x135206ecbeb01ba 0x145a07ec81b0ed2 0x20c49480fd0986 0xf147e682eb05e2) (w 0xd7c30d861f0daa 0x2c406680dd03a2 0x2962ca80a50c52 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1117025214377279707),(3,224854557343762),(11,960730933800335960648701935640),(20,224855228514332),(25,222656339492894),(35,136904634491092),(39,72544109439018734414512264),(42,17114554581),(43,77078171666485738221559983),(44,1004420376863072407),(45,75264155630656303316459689),(51,841835799856399728057218514974),(63,8560329695528098390185),(64,1144051209248342203),(71,17114554452),(73,1067481767030907042),(74,23576045938027306682605586),(81,1612406327765426214),(82,1563331797529080739286485381318349665335358968944890044501),(83,1121528812796190873),(87,1040442028130164905),(89,8671014676764122529950),(92,69822882502621565881204900),(93,1261090910939324436),(94,4464440851152175808532),(97,176498343574599091510901268013599890908320643517486021011489202204),(98,9408897951063156179119),(99,616564265785075222772851482792),(103,4706090985967488344345289387597874),(105,136350717018210),(108,65289816507423682427240584),(113,11275329595),(114,83419239239165634297397269),(116,102262702063642),(123,579423041849166354041235824787),(129,8486488679886760657016),(131,57491017589530227767376192838092308498),(133,175926021586973),(134,12545227169837714227229),(149,1085480771773603998),(150,1245217),(153,14094753694018005598239),(159,92367097790562),(174,1585318752055173145),(181,195720317820963),(184,1049465171914481850),(187,569519521534910338388012220568),(188,1396185707164614678),(189,229260657147930),(190,1400997),(191,170436516626454),(194,70125556755956282309288089),(196,1630435022207828042),(198,71032730672951778725888163),(200,1860043273771753507),(203,1612349146651091011),(204,13135131245652913725538),(207,631420149132809441467375648930),(213,67405768890801585246396594),(215,1612358492499599401),(222,6653437517734143567478510691098649),(226,1117025214377189577),(229,70125113921492577663877273),(230,574474001110883039772300050585),(235,1603407916885942308),(236,1035932929870848162),(240,1333127614860410888),(245,62129588101161),(246,1117019163640266814),(247,8670969634170376511647),(253,8634076146023964139674),(256,856686849419560108617013616683),(257,218259165700130),(259,6369414459848786694579663816376346),(261,70730351788228314232512671),(262,1148518522038804630),(268,1058459173606678686),(271,14832795821),(279,4132561623149539852316),(281,1657386792661942317),(282,175926021562405),(284,175929175818285),(286,616563962926336436769712840850),(287,8634080632029593223327),(291,9445818460806795608232),(292,1148539964596084910),(297,579423041849166354041236045975),(299,96725281694003295951323168),(301,8670969634170040967327),(304,1396218151281426535),(307,128452426897000134244384806),(316,13577375657530682105897),(318,116561655693464),(322,631419243582268978700674875550),(355,1022646675111050293410137563159),(359,1396146124410445846),(360,70126220478393933774643225),(363,9408830389920308936850),(364,69823546702512806597869726),(365,8634112154476125085756),(367,614078712491900883347575062676),(372,66527702081604),(385,614078712491936917093268881560),(386,6369374840931900075437192479227932),(387,986394983572717723),(389,207270425329726),(390,544997684701651024),(391,77077913389546309835964623),(392,83571004653660),(393,837769594772381754),(408,1548474),(409,614088383898493834126666530968),(422,213860716535842),(423,1121514519010205719),(424,14094708658021262049327),(425,210015244181535),(435,1121514519010992287),(439,382846104192229401),(446,140204444623038),(451,129206710657187),(453,69822948122649),(459,574473699433001614905490047112),(460,4381532852081675465720679040745618),(461,347128062019673460063309584136504566210718),(466,6896229738623997239905925789351954),(473,175934343200793),(477,1612398075589779559),(479,4685981960860928294960),(481,139650191056955),(483,1540282755446284355),(485,12618144951404268740681),(493,1531273906789957709),(501,136903896236219),(520,1396242340537237631),(522,1148547112294113455),(530,65289853509024612403929224),(540,32342123319906909152313362),(543,9445818460806661603504),(546,102264782921790),(555,1720444883825049647),(558,193520355352645),(559,1531271707766693965),(568,574474001590633507423142617234),(569,8560329705973794463902),(572,130305551278274),(578,93698466098895186926518331),(582,69293757475227655951596053707677515797),(583,12544168821175362150437),(597,594282251587799614311007232146),(598,1477242805352472646),(606,70126220897294129323958441),(607,27985920168),(611,175926021677104),(628,981902380739748003),(630,1878054926387920932),(642,69823804956933137469309123),(648,66527702081572),(649,127558852329635),(658,846779546229661850),(690,12483739711),(693,196828017311814),(709,75263565298804501731590297),(724,1540287703517159503),(729,1121514518205628585),(742,128657827389637),(743,1144046262452404392),(757,1878059874593038386),(764,487303126865555190616936877163705083854866),(768,66527701794852),(775,13208440772759499882534),(776,8892186428074263658665),(778,42373848456667642065302308967016636574),(782,631420150756321099780917444767),(796,195724344877124),(805,1053968771340230803),(808,963886880704323638),(811,102265856598078),(815,986391685037899923),(828,16108069098),(829,129205368479907),(830,15906717853),(843,1612347497383387183),(845,1751970081485447198),(848,33854018603831621241389086),(858,1657386792527724585),(863,5172588922933061775547948055576734),(867,60755237834196101562048649),(881,71032583243131972063019154),(883,12483625081),(887,16644522152),(892,1153058407294771353),(907,213859441066002),(908,1080990365681303660),(909,118788325313796579814244370),(910,26374594578),(911,218257487577106),(912,220456510832658),(913,220457182003228),(914,224855362748446),(915,423388948346871833),(916,1144042963648364582),(917,3615976216347537866788),(918,193520355475487),(919,3547457),(920,227055728476210),(922,7010605019008362463400),(923,3252489),(924,213310356422684),(925,140204377506014),(926,217708402933788),(928,222656205258780),(929,124825206662251983023669283),(930,213860246470686),(931,27203708840586732533669906),(932,217708537167902),(933,129660910084843282132140099),(934,193520221216799),(935,210015244394575),(937,3219733),(938,1053968770736283795),(941,51509836397080758508651464891606171666),(942,3615985224646304251954),(945,3449113),(947,3514649),(948,3547417),(949,3186971),(950,3219739),(952,1121517267924459716),(954,233103042428978),(957,3252519),(959,140202632011931),(962,3449129),(963,3481897),(965,3547433),(966,3186987),(967,3219755),(969,1540370724900470806),(971,231453774987314),(977,2531625),(978,3449141),(981,3547445),(982,128656686538949),(984,3449143),(986,1085496717980688557),(987,3547447),(988,9187519002281500098761),(989,3416379),(992,881445952768691939758376714258),(998,963886881912979608),(999,3383643),(1000,235302065684530),(1001,14462756321575989264414),(1002,3514715),(1004,3219781),(1005,3252549),(1009,3252551),(1012,8539208914063286560323427423821860),(1013,3449161),(1014,3481929),(1015,3514697),(1017,3219787),(1019,10441334570166161858626),(1024,3416411),(1025,229254751731762),(1027,66523809259540),(1028,3449173),(1030,4169328977519896174622),(1032,1342104578082299938),(1034,3449175),(1036,3219821),(1038,210560637919254),(1041,1058466322244468931),(1042,20670013481),(1048,3514721),(1049,1121523314298650777),(1051,3416421),(1052,3449189),(1053,127558852821031),(1056,210563054059575),(1058,197370860912702),(1059,4685936919366223913033),(1062,3416427),(1064,3481963),(1069,216060276678700),(1070,9372026979811073523774),(1072,131953878958142),(1075,574461911299320603914576052360),(1078,3481969),(1081,15237974491765063204962),(1082,1080993118353457354),(1085,1080993117480984771),(1086,968378385838825619),(1087,972894631594852509),(1090,13355938164705535516714),(1091,8043753310768959422660),(1095,127558852591811),(1098,67103500542403733286764700),(1099,129206710722738),(1111,9187519002281768575177),(1113,1080963977402212434),(1123,195720318058537),(1124,1783485383003439132),(1131,1040445327000658083),(1134,66524480495657),(1136,1679549),(1140,8744612477683811827868),(1149,9187383869000824176793),(1152,1540282755446251587),(1154,75264155603635255375331496),(1158,38884361249360832493149562518862250131),(1160,881451695461622613919794446364),(1166,70126220951344472349335706),(1173,1144031967324389459),(1174,202317723713613),(1175,12101424440460393652249),(1176,2804202359321729925138),(1178,139652272644191),(1183,1044962122311262411),(1190,1153058408100339881),(1194,8560329690579088072873),(1195,7969961829224420925593),(1196,8560329705973257412771),(1197,129758144274627),(1198,66527030820914),(1199,215509513912350),(1200,2877989338365145890834),(1201,347129391227386835375641520504257415397535),(1202,1044962122311393487),(1203,14462634706242028232770),(1204,8523359645637190901918),(1205,9408897944465281007823),(1208,2809977),(1209,544987237797478470),(1210,195728975896674),(1211,3383607),(1212,1117019163908817064),(1213,70729318639943150436868250),(1216,25692477869171840758489106),(1217,1062978719374139562),(1219,216059135492124),(1220,2878034374362090684444),(1221,196819964190758),(1222,3615971712746970824724),(1223,129208120131762),(1224,3800452668132514504777),(1225,11437445230550093021225),(1226,11437373172956055093273),(1227,3481957),(1228,999920078253678739),(1229,140202162479263),(1230,3481959),(1231,5172593874995782449405275707916447),(1233,66524480421908),(1234,66527030706212),(1235,571996610686721521227194974366),(1236,2941225),(1237,1616818657256849444),(1239,56630352240681),(1240,140204444623070),(1241,129208120066218),(1242,1630365194897940522),(1243,129206173786275),(1244,127558852403363),(1245,1724912746170343449),(1246,1121518367436087446),(1247,117661166788679),(1248,195720318345252),(1249,1603335349118509092),(1250,3383655),(1252,113812272791734),(1253,193520355418141),(1254,968391031363518614),(1255,4685954936513512489010),(1256,3137879),(1258,4464440851153048338457),(1259,8560329694978141315230),(1260,2695465),(1261,1040449725718405270),(1262,195719982514212),(1263,229255087161380),(1264,1062978718501462174),(1265,13208364209366475857993),(1266,1148538315932745878),(1267,544997684701659216),(1268,13208440770560141221967),(1270,544996034964373574),(1271,3383679),(1272,21475319839),(1275,900812294652305502),(1276,1540282755446382614),(1277,3416405),(1278,3615976216347537866802),(1279,999917878962200774),(1280,382851053202513945),(1282,3984960641266122113097),(1283,117658147291287),(1284,972895731105456151),(1285,3137657),(1286,3407993),(1287,544986138151632964),(1288,66524480462884),(1289,544969643463589910),(1290,986406529182982294),(1291,1030031402612741356131510050866),(1292,210015244476478),(1294,176475643199508),(1295,968391031162069145),(1296,1121523864994226360),(1297,1058466323385409690),(1298,131957301944532),(1299,12214853695),(1300,9371909859828791132230),(1301,1860056470931521615),(1302,139646097670206),(1303,170428463505446),(1304,170432825581606),(1305,210015244378174),(1306,3448953),(1307,1486240109874995269),(1309,3449209),(1310,963872587053727806),(1311,1153058409979502793),(1314,69827109437534),(1315,3416373),(1317,279256165601640484),(1318,1153058409979633880),(1319,70729171052474814881349786),(1322,113262516822174),(1323,1585336893997539360),(1324,1391629878721413128),(1325,4685954936513512472608),(1326,572017632124567584),(1327,1044962122311327945),(1328,140754602877135),(1329,210015244443710),(1331,1044962122311065769),(1332,1612358493171146790),(1333,196819494158374),(1335,196819964190790),(1336,1612358493171146822),(1338,1720444883556876367),(1340,169328481959956),(1341,1035941177416278213),(1342,1049463522445557957),(1343,2892117),(1344,46733204054041),(1345,8707921653169563066538),(1346,140202632241327),(1347,1585329197550215200),(1348,106397278551262328584126496),(1350,1157564758922961065),(1351,131957100183662),(1352,10920981438528873594905),(1353,3383639),(1354,3468402264857574424596),(1355,38387564200847579160395849),(1356,4685936913318104604734),(1357,210015244501047),(1358,210015244443703),(1359,1144046261110374503),(1360,1121523864993988761),(1361,828762948695810071),(1362,129208187412678),(1363,8523364145387386757278),(1364,1720444882482847799),(1366,1585317652476911648),(1367,8523224525002509672598),(1368,544982289659494420),(1369,64986552030362042941857945),(1370,1085494518957547686),(1371,8560329705973458780318),(1372,10330505466592283009044),(1373,129206039650474),(1374,1044962122311327951),(1376,70126220762173494508462216),(1377,819753549076562071),(1378,999920078253891738),(1379,4787228079226556281432398798061730),(1381,66526561083412),(1382,12618036868861838114889),(1385,1603340847549161545),(1386,1531274456545771545),(1387,1040455772227027113),(1388,508967238213738569),(1389,20670013476),(1390,153933305790472),(1391,175925820317728),(1393,227055728476219),(1394,175925551824927),(1395,170428463505430),(1397,175924880646176),(1398,1040435979809480854),(1399,170427993604118),(1400,1441321209710395437),(1401,351322555464122401),(1402,153933574250518),(1403,136345146581017),(1404,216058464321554),(1405,1603413424443506756),(1407,1396148323769270310),(1409,195720251088973),(1410,1153058408100077721),(1412,13208332681418425950249),(1413,959382179283705925),(1414,777520040222619542640635863079),(1415,1396163717200535577),(1416,1477228511432826888),(1417,1603340847549096009),(1419,1657386792527667248),(1420,170428262178838),(1422,1612358492768493638),(1424,534854782324953969761937703058),(1425,8634112169872106864802),(1426,3984938119419493163033),(1428,175926021685273),(1429,210015244476475),(1431,195720318378020),(1432,127006882062499),(1433,544989436820758578),(1435,51682885672989),(1436,1612345298024800335),(1437,9187302805307043135638),(1439,1720444884228071518),(1441,409875400551432265),(1442,12987016785233059700809),(1443,1531274456680013892),(1444,1531274456948449353),(1445,1657386792662171689),(1446,1022436976006627531),(1447,12617996332616565317657),(1448,13909268417776233930777),(1449,193520355475481),(1450,3468402264857372975129),(1451,66526762467353),(1452,127007687368867),(1453,1044962120633172114),(1454,172627486793754),(1455,1612349146650828835),(1456,129758144553162),(1457,1724929240522702916),(1458,3615944684551599964201),(1459,3449191),(1460,7047228253789777281062),(1461,3137847),(1462,1585329197550370889),(1463,13208364209366475661353),(1464,1387155417830031385),(1465,1121523864994128056),(1467,216059739791394),(1468,1148538314254827678),(1469,195720318345257),(1471,126038486647647109917327396),(1472,17181958207),(1473,169328817659940),(1475,129206912049330),(1476,1144051210657792216),(1477,14363033683),(1478,14500726159587446194220),(1479,1878060424416108612),(1480,2892119),(1482,1040453574143418569),(1484,15052921508301967499330),(1485,210562785706016),(1486,193520221159449),(1487,1585329197415997465),(1488,33249260510085932840009798),(1489,314470019238996674107950121033),(1490,767553957406875633023147499570),(1491,38386863152508585210470425),(1492,195720653922345),(1494,210015244632123),(1497,828762948696006695),(1498,1044962122310951075),(1499,188572553052192),(1504,115459204999272810784219246),(1508,71032767728592055201939643),(1512,188574767890526),(1513,1441214007192395801),(1514,124258908332215),(1516,127242910916704578211946521),(1517,1603343596327903268),(1520,15705358435),(1522,1017928977594400950),(1523,8191322758108935610527),(1524,1121517267924459668),(1525,12483739699),(1526,3615976216347537907753),(1530,1148554810352271576),(1531,1144036913717919918),(1532,12617996332616565530703),(1533,12988048106798344429600),(1534,9482711950605160300746),(1535,8523251547150365376681),(1536,107606351922296704683540516),(1537,981901272838471763),(1538,7969898738139854856261),(1539,140202431144126),(1541,1058450378654703779),(1542,69827109437531),(1543,1720444883825385566),(1545,8560118005450527793189),(1546,193528878317600),(1547,855787295844130979),(1548,8560262138230790037575),(1550,12617996332614753345561),(1551,1396146124410462255),(1552,1058473471284797641),(1553,3468379737511575207961),(1554,1540282755714834502),(1555,1540300897656692806),(1556,129208120033446),(1558,193528073011232),(1559,1067481766225600674),(1560,132507057873052),(1561,1004406083547447455),(1562,1044962122310148135),(1565,1062978720179642575),(1566,140203236450487),(1569,14832795837),(1571,12102145059831818010665),(1573,195720318378052),(1574,1720477324451766366),(1576,13355951675504417628234),(1577,210015244501051),(1580,1085494518957547718),(1582,8670987650768714547362),(1587,4169328977519896150044),(1589,8560293671679284551816),(1590,1148544913539522743),(1591,140202699579566),(1592,7969961830873486770324),(1594,1396149973305188390),(1595,193520354959381),(1596,119861129764959),(1597,1153058409308299417),(1598,1540282755714834454),(1601,66527366365234),(1602,999919528095088794),(1603,186922681647181),(1605,1153058409308414153),(1606,179774580604946),(1607,4685914399168258334775),(1608,8120655913),(1610,1603335348178935844),(1612,1720568580225597519),(1613,66526628192275),(1614,14631485535),(1615,299607182058628102668637421596),(1616,1153058409308397769),(1617,1144016572148334655),(1618,1153058408100192409),(1619,25390246315180194898550802),(1621,6247190151800804315117632153124882),(1624,193520355377183),(1625,96722920826073209880666166),(1627,186923084324889),(1628,1148554810352115913),(1629,1657386792661942313),(1630,27506124907062259125338139),(1632,2679109),(1633,169328146489385),(1634,1040449724778659998),(1635,7932955736791659724953),(1636,8523364151435908554902),(1637,1585318751988457545),(1639,31132717844412317951049746),(1640,1878054926790713394),(1641,8191327264458147291289),(1642,999917329071923353),(1643,1261048030589820950),(1644,126038486647647109917327401),(1645,1153058409375523029),(1646,8523364151435908800665),(1647,13020618931),(1648,1121515067961434281),(1649,1531274456948449348),(1651,102266125508775),(1652,102770059122647514673905689),(1653,1085494518957662409),(1654,10182981076687983411221),(1655,1540292101295194191),(1656,4169446102448839639090),(1657,186923151433747),(1659,1540282755445907475),(1660,487343506080444590341741575926080321323026),(1662,1585336893124976672),(1663,1540282755445858323),(1664,1441221707330707497),(1665,2580789),(1667,1477228511835529224),(1668,1270064574820999191),(1669,114912791191752),(1671,15906349212),(1674,881451695461622613920129990684),(1675,1121523315976626377),(1676,10403119253),(1678,162730472685576),(1679,1040455772025577647),(1680,193520355352608),(1681,990912328639266975),(1683,12101392913613734617113),(1684,12765570287405265018909),(1686,129206710624419),(1687,175930383753241),(1688,968391030155190343),(1689,124259512279187),(1690,186922815889437),(1691,75263823616291722141278360),(1692,1914091971422289993),(1693,1657386792661917765),(1695,1540282755446382662),(1697,970651380441328343035581005902),(1698,10182981049200192692242),(1699,145690391314460),(1700,17047027771),(1704,13624737989),(1705,1612349146650714147),(1706,1441214007326613529),(1707,1121528813870317752),(1709,33852911673072115048087580),(1710,213310087823369),(1712,1720444884228071486),(1713,1603343596932210761),(1715,196269402898482),(1718,117661368910023),(1719,124824616492546812467724306),(1721,3615976216347537719321),(1722,1544752266052026376),(1723,6369414459848860486064506487029797),(1725,85772108750997),(1726,12765570287955625025562),(1727,1720444884026613839),(1728,569519823655680271254642270358),(1729,71637046152936537535758494),(1731,9187518980837935972488),(1733,8597182655677521797270),(1734,15504007314),(1735,100065961246871),(1736,27985068067),(1737,77077876496054313656377531),(1738,486442641329258546),(1739,1459212463790161989),(1740,1148521271623344298),(1741,169331434946596),(1742,1603450799382822948),(1745,3023205),(1747,210018935758942),(1748,855786745484386458),(1751,31133049908326391303356434),(1752,75264524574546076341141640),(1753,70730351788228314702299290),(1754,1544791303614152742),(1755,23891632173),(1757,860289795624386715),(1758,990912328840634522),(1760,3136257265096450080786),(1763,1022576859644949536925567754265),(1764,75264229494198190269325506),(1766,423388948212629529),(1767,1333127614860410916),(1768,1153058408301404313),(1769,26106159122),(1770,136351925338174),(1771,1004406083547381919),(1772,66527702040617),(1773,1585317651738239001),(1774,1396185707164614694),(1775,1058470171944542381),(1776,20669939757),(1777,210015244656719),(1778,8670956121172135600275),(1779,21475344413),(1780,8191322758109136625814),(1782,14093884491595019575358),(1785,12617996332616565317663),(1786,66527634800690),(1789,7018411948854286449054533474811925),(1792,1630372891680661546),(1793,12617982821817683206169),(1794,1121523315305283753),(1795,7969853728537095381128),(1796,9408897926320587399322),(1798,13208364209366475989071),(1799,342297763620593673),(1800,8670825501388973662362),(1801,1085494518957285542),(1803,1044962120431952041),(1804,1657386792661884969),(1807,175925887361063),(1808,169328817528867),(1810,69520023853916902279889046),(1811,140202632241335),(1812,131954214576300),(1813,140202431078590),(1815,188022595969046),(1816,828762948696006679),(1817,1720444882751512638),(1818,140754602647735),(1819,1540300897656692758),(1820,8560262138234816569415),(1821,175933739221052),(1822,8560194581487600410695),(1823,195717969240100),(1824,1720444883825385534),(1825,162730741145638),(1826,12617982821817884336153),(1827,8080646800015889784982),(1828,188022595969094),(1829,1540287703517159497),(1830,20669898772),(1831,1062978720179380399),(1834,20669816852),(1836,1585336893997506640),(1839,1720444884026613847),(1844,4169315483214023999516),(1845,8560329705973458854034),(1846,1396218151280459814),(1847,14463967798669093511201),(1848,1044962122311000233),(1850,231451761541156),(1851,1441214006856900640),(1852,13020651699),(1853,7748727318113949533057877208006722),(1854,1062978718233223331),(1855,1630365194897940554),(1856,1153058409375260841),(1857,1153058409979240617),(1858,1062978719843934403),(1859,1603450796698271764),(1860,871611341558249396141625507872),(1861,534854781291855223646099546248),(1863,4685914397519326462002),(1864,29621892683356498238521369),(1866,124808261599429),(1869,75263823593768775262331042),(1872,140754602803387),(1873,945824577541351404649922805790),(1878,11437553330685045260313),(1879,1657386792527847503),(1880,210015244574767),(1881,12618144951404268347417),(1882,129207314702514),(1886,1121523865061089433),(1887,12617996332616565383199),(1888,115465033918152339079446559),(1892,210015244476471),(1893,4169328985766367576092),(1896,1747458785142210588),(1898,68310876623829394643009699),(1899,210015244501023),(1900,25636626463),(1901,11216124833512066236456),(1902,193521361985568),(1903,175929175679008),(1904,210015244443679),(1905,508958439838654489),(1907,195719647174733),(1908,107212853936277),(1911,1720571878760570927),(1912,15168061523),(1913,229255422640164),(1914,1062978719843836067),(1918,210015244574799),(1919,89620667891861),(1920,1148520721666203814),(1922,10920801280799883427865),(1923,1878051627987542084),(1924,124259244089522),(1926,1396185707433091110),(1927,2793753),(1928,999917329072120009),(1929,169330495610909),(1932,1121523865060974745),(1936,1121514518205620393),(1937,12618257545243579269175),(1938,616563659809352239834249511062),(1939,12684984469),(1941,999919528028291269),(1943,8855437074908613066961),(1945,195720318345284),(1946,102265051635863),(1948,67103463608383188885553298),(1949,860289795624386711),(1952,71032472540147332377280711),(1953,1004412131129745566),(1955,1044962122311065775),(1956,792315780285699278718835720220),(1957,140754602909883),(1958,968380583385489559),(1962,8855495625552529318092),(1963,7896107292886314451095),(1965,1121523315976249510),(1966,119860459299015),(1968,8707921659766834151596),(1969,8670969634170376544442),(1970,46733874995221),(1972,1144046262183968936),(1974,126456052383812),(1975,819742003801809045),(1976,8191340772507713486999),(1978,140754602877111),(1981,7933050311282644942999),(1982,1121523864993865881),(1984,140202699612334),(1985,12684927138),(1986,66527030820923),(1987,968391031027605652),(1988,121510733455532),(1989,8892371099300230848670),(1991,1085494517682479270),(1992,1603450799047196717),(1994,31132976175410885589000222),(1995,69823399142077063520346248),(1998,1697913690542153753),(1999,1396185707164540963),(2002,14295916630),(2005,264946674347497482404600463388),(2007,140202632208559),(2009,1121513418693992617),(2010,1121518367436087494),(2011,136901614297225),(2012,14698569890),(2014,1914091971288031279),(2016,1080981572541087827),(2017,8523224525002509721750),(2018,8892393620597372215465),(2019,56221839725553345283408008),(2021,5030567484122876373856105905963156),(2022,9408879910273146044591),(2025,9445818463005819003055),(2026,8117553787416043864223),(2027,8523418197381021769911),(2028,1040455773166526630),(2030,927846539149631662),(2031,113262516986039),(2032,8523364145387923792055),(2034,614076899398386930474187800738),(2035,1040449724778561682),(2036,7010591510957521100953),(2037,1040445326866325670),(2038,8523301092793580413097),(2040,7969952822025031712914),(2041,140201558532279),(2045,9408879927317589729454),(2046,860287595661549730),(2049,878301993499820183),(2050,13208350698567593484326),(2051,9187464955237546303636),(2053,842270998262964375),(2056,115460667695267),(2057,684598826581549141),(2058,3615944684551600037929),(2061,124259512524978),(2064,14315177848892333588552),(2065,66527634685988),(2069,631415616398945729796646625467),(2071,131957301944492),(2072,127007687327907),(2073,12483289151),(2074,129207314702509),(2076,13208364209366475874383),(2077,4132561623149070090268),(2078,1148531167496462510),(2079,837739355384012825),(2080,122610245099694),(2081,17047404639),(2084,99141657449598617896943640),(2085,3080440),(2088,139652205330584),(2090,127007687491747),(2092,195729177788484),(2094,17047175336),(2097,819738699293483032),(2098,1062978719843868847),(2099,1148539964663218358),(2101,968380583385440407),(2102,140201558532283),(2103,16108044397),(2104,954873083440857138),(2108,139654083764327),(2109,534854781365651207139991150728),(2113,127007687401635),(2115,1400681610680279065),(2116,77078171621434346637312168),(2117,1153061708111864023),(2118,9408830389920309264546),(2124,77077138554220025931382943),(2127,106663500767381),(2128,13422469189),(2129,70125667467950870230540424),(2130,128658296529007),(2136,968380584794800279),(2137,1720444883825385559),(2140,195720653889581),(2141,1531274456545771549),(2143,12483625087),(2145,186922681647133),(2146,67103500542408131735937186),(2147,8707921659766834151599),(2149,107606942218117509823504412),(2151,8670969634721742938274),(2152,235860075986976),(2154,63475763668198435427893396),(2157,1148554810352017561),(2159,136902687924377),(2162,1396233544444084286),(2163,14094370921041806483550),(2164,8670956116773887688850),(2166,124258908389563),(2168,1058472920119525563),(2169,8707921672961711890605),(2170,9408897943914652590239),(2174,8154447285459940237467),(2176,581897108391433735659549286578),(2177,12618608891992795234386),(2178,65289927305006456960729237),(2180,1058470720022175893),(2181,140204377505982),(2184,1116992771199557683),(2194,106663500800151),(2197,1035950523265114306),(2198,8117553791813754970268),(2206,1080990366621302911),(2207,1917027),(2209,1058450378587398298),(2211,139654083764331),(2214,1376293),(2217,195724344836164),(2223,8486466160788306337886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2226271 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a058cda3162d 0x16fc2e083eb014a 0x15c02a80470b76 0xc9480a40a5928a) (w 0x336483805b119a 0x165405783c50eb9 0x41bc2fe40dd924a 0x66c41287a7132e)) (q (w 0x177c14b80dd119a 0x23d42ef80cd1282 0x29448b8fc11282 0xfac02385bf0b76) (w 0x12f202bc05700aa 0x16418d40a58c4e 0x45408e811f1f96 0x842a38e8b02c6))) (q (q (w 0x3f9202cc2f70f9a 0xa9c0e88bd50bde 0x230a02cc35b00b2 0x33648c88ed1922) (w 0x3ee405280590ddd 0x15c2e085bf12d2 0x243202cc0550b76 0x2c02a80fb055e)) (q (w 0x92c38286c2814b 0x3760be81a304e6 0xd7c30880930d89 0x7d405c82f90826) (w 0x71c05780dd039a 0x2cca049c9b90512 0x23dc47988ef0bbe 0x239205ccbeb019a)))) (q (q (q (w 0x130c0678803141a 0x249c64888c4819f 0x33e2ef80ce81bb 0x33c4a18c911195) (w 0x3345f580b901ba 0xd7c1558fe48173 0x29404980b903a2 0x7144dc8b5b0016)) (q (w 0x16ec2ca805500b2 0x24a202cc0570b7e 0x24e4408a931a7e 0x1642ca85bb22bd) (w 0x32c2052c94f00aa 0x261c3ff895f0966 0xf545818db70052 0x9444a2893d166e))) (q (q (w 0x20c441b80a507f6 0x22045498d3f1116 0x1654353891b1106 0x1b8402c805700aa) (w 0x1664a785bb1252 0x187c21f840f0d91 0x188c138826b149a 0x164023837d0e1e)) (q (w 0x15e2df805500ae 0xf1482580931235 0x1c5438482711852 0x15c02a85bb0b2a) (w 0x2a9462c839a80b3 0x17b42e085bf0b76 0x2e604986dc814b 0xf142dd8595011e))))) (q (q (q (q (w 0x1644a78057014a 0x2ac41d0882280b3 0x2a4c01e8cff001e 0x29626186dd1102) (w 0x1b7444089770909 0x24f405c83d507a6 0x2e648d892911f2 0x94457b89f10129)) (q (w 0x20c10680a50586 0x1cbc1e283d513f2 0x220444680931526 0x2e4047893d11f2) (w 0x15c20a80590206 0x1b7402a85950b76 0x16402b84150206 0x16ec49480550b76))) (q (q (w 0x19843148f4080b3 0x9c413784731852 0x17b42e085bf0b76 0x39c2049c055008e) (w 0x195a052c5ed0c56 0x11c4a580a5082a 0xce4049837d00aa 0x16420a88f911ce)) (q (w 0x40bc89640b980ae 0x113c81a84ab0cb2 0x1bac1f88d331f9a 0x74468f861b0c52) (w 0x10542e085bf0b76 0x24c384837d0bda 0x16405c8055008e 0x3ce202bcf8100ae)))) (q (q (q (w 0x188402cc4e5072a 0xdd2049c00b0bde 0x2e67348987064e 0xc9c1ba822b05fd) (w 0x220489f8872819b 0x31455a839a819f 0x9c401a80390bda 0x33c82540dd8e1a)) (q (w 0x1cec542835f01ba 0x15428780570e1a 0x3f62d18df281bb 0x2c0c6db8d35130d) (w 0x45e02b870c8207 0x1774439411d86b6 0x143c36e8881127a 0x15c08e80551f5e))) (q (q (w 0x33c36e40dd81ba 0x33668480cc819f 0x16206ec0dd129d 0x15c39d40598016) (w 0x36cc06f80e8823f 0xe426f80350126 0x24a46038271066e 0x4a602b80dd023a)) (q (w 0x22e434a80891f29 0x1641f9853b0c0e 0x20c4f2852b078a 0xa744018e6d059a) (w 0x26744bb894511ce 0xd444188891102 0x2f8448d893d09be 0x15402b803911f2)))))) (q (q (q (q (q (w 0x301c19b81290dba 0x37402b89291f5e 0x1adc8324059823a 0x3f12094c5ed018a) (w 0x105c20781f512ea 0x20c4f2852b07e6 0x25e414e85dd059a 0x137c7d7803911ce)) (q (w 0x3d8c1358271066e 0x301c383812902e2 0x22044bb8883106e 0x1c1c094893d11f2) (w 0x47c06e8929180e 0x1b7402b811d00b2 0x3f1c13e4059929e 0x16c35f80210dd6))) (q (q (w 0xe4386870706be 0x23ec32b405b806a 0x36cc02d894b147a 0x9ac1af833704a6) (w 0xd41f580931362 0x11c02b870d04e2 0x16e01c805500b2 0x3ee430d862912d1)) (q (w 0x11c01a80390da6 0x372461440dd80aa 0xe406e805b018a 0xfac38682710126) (w 0xd402a8059008e 0x219c13e405b80ae 0x1ba429e86ed003e 0xd7c01c82530a56)))) (q (q (q (w 0x1c3413880930e0e 0x11c3dc803507d6 0x15c02d84df00aa 0xac79a409380b2) (w 0x11bc33f852b0aea 0x419433086e9144a 0x137c04985ed018a 0x9bc4d8870700b6)) (q (w 0x16402383eb0e1a 0x2ac202cc05700aa 0x17c45da405b875a 0x316342830c8127) (w 0x3763698bb51f71 0x34fa08ec62d0c3a 0x7247f5411f8b3e 0x2e608580b88253))) (q (q (w 0x1ac4357845f1cd1 0x9fc33486b082ab 0x47e1ea811e82b3 0x3d2a0b1c10b1e91) (w 0x1b1c45c41658e2a 0x12dc16885f1084e 0x7147c58f8f07ca 0xcdc1d083ad1216)) (q (w 0xdd20b3c03b11ce 0x257c14a8c1f056e 0x312c558823710b6 0x11fc0b38a0f134a) (w 0x44fc473803b01fa 0x25dc41b84c3066e 0x223439788811526 0xd7402c86dd1106))))) (q (q (q (q (w 0x251404780570e1a 0x154067892902ca 0x1a5c081895e819f 0x130c4a2811f01fa) (w 0x22244ce8837127a 0x2204549888313f6 0x33c04788e70dc2 0x15c71340cf9252)) (q (w 0x44fc57140cf819e 0x23e426186dd1102 0x24c30a908c8207 0x4a638683610252) (w 0x24a404780cf0205 0x1645bc408f929e 0x33e02b808f04b6 0x33e06780592079))) (q (q (w 0x15ec36a80fb21d1 0x1cec4db8fb9061e 0x23c02b80cf089a 0x34d40618ada819f) (w 0x30e19285dd052e 0x30a4081c18303a5 0x189c35b83f10cb6 0x39b20b2c5ed0c4a)) (q (w 0x2fac370888112ee 0x59430d81a702cf 0x17b43838f630e2a 0x23c02c80570e1a) (w 0x3341d24165819e 0x6d44af80910eda 0x2bfc08682cd036e 0x47c07e829d0672)))) (q (q (q (w 0x25dc549872f11ce 0x220444689fb0f76 0x23e426186e11106 0xa7464140cd9236) (w 0x24a4066893c81fb 0x154067854f02ca 0x33602b80590492 0x377c5fe8ce70c35)) (q (w 0x43622685ed1366 0x27ec41b80c31115 0x22244ce8883148e 0x30e36e88811526) (w 0x87c0788c311ec1 0x154371896b0af6 0x30c47c411f889a 0x434494891b127a))) (q (q (w 0x153c06687070e2a 0x23c320805500ae 0x2792047c94f019e 0x137c0a6814903f6) (w 0x15c02c803b180e 0x27c6f440c3811e 0x2e605c895e819b 0x59c16f81a71c25)) (q (w 0x15342238593024a 0x33ac295857b0aea 0x5340a181490e76 0x15438685ed0492) (w 0x23c26f803b21ea 0x33e061805700b2 0x223439783370765 0xfcc06686df1172))))))) (q (q (q (q (q (q (w 0x43d47b180cf13ca 0xec061870d029a 0x23c02b84df00b2 0x3363258f388187) (w 0x197a067c9c9180d 0x266410f82211886 0x16402b8055001e 0xfbc16c9055021b)) (q (w 0x3cac061803700b2 0x15404784df00ae 0x261c14a8f908293 0x1d244af877b0372) (w 0xde4085826302b6 0x267439789ed0c1a 0x223449e8837148e 0x2f8437088831112))) (q (q (w 0x9d414681db02d2 0x164c22a847b0d8a 0x1410f80f3021a 0x1cec2b9857b066e) (w 0x126c1f48497180e 0x137c02c8057078a 0x154061847f011e 0x12d487e410d8292)) (q (w 0xb5c224902b0af6 0x7b20b2c055001e 0x1b640c0818703ee 0xcdc0028165055a) (w 0x32c0648c070e76 0xdc0a487550156 0x43429489e50186 0x16047805709be)))) (q (q (q (w 0xc5c0078c311305 0x364c4db80f301f6 0x142268a231c56 0x389c061808f00aa) (w 0x30c067800580ae 0x137c14240cb811e 0x126c06640cf806e 0x1cec08f80cf006e)) (q (w 0x1112066cc0709be 0xcdc06689e50142 0x23c0618c070196 0x36ca002c00500ae) (w 0x144a7408f81f2 0xbc4177827c800b 0xb9c30b8d328187 0x30c0028055008e))) (q (q (w 0x126c66f8f391ee2 0xb6408b836307e2 0x11c02c80571e56 0x30e02a800507d6) (w 0x4a2065c291158d 0x1541f580470c56 0x33419880ca819b 0x3c22080f10062)) (q (w 0xfac2ba85730076 0x9f2065c67900aa 0xb8404c861f0c56 0x15b42c9812500be) (w 0x337c250800f0882 0x30c59880cb0076 0x3cbc1f5811706c6 0x15c79582d90e1e))))) (q (q (q (q (w 0x154002804700b2 0x225408a907a8133 0x88c76a40c38aee 0x8417380c3043e) (w 0x186c7ad86e90dd6 0xec00781cf11ae 0x1b4c36b84e509ce 0xd8c02380570132)) (q (w 0x141f58059022e 0x3cbc482409980aa 0xec369807f1e56 0xd8c04c8629156e) (w 0x11c02c80570e1e 0x45c002805507d6 0x30e02b87068133 0x30c04c80cf0075))) (q (q (w 0x141f5804700b2 0x258c4cf409980aa 0xd8401b8055008e 0x1bac59040c38e1a) (w 0x8f41f886190dd2 0x30c36984e509ce 0x11c02b870d029a 0x1404c803700aa)) (q (w 0x3361ca83f08197 0x32ca067ca2f11a9 0x1ebc3e280cf18ea 0x1b4c30d81a7097e) (w 0x30c08e833706c2 0x2641f580570e1a 0x11c06586290e1e 0x15c383800500aa)))) (q (q (q (w 0x32c26f80c28197 0x26600280570132 0x30e02a83eb20cd 0x8406d8beb20e1) (w 0x186431586e90dd6 0x3cec1b183f10286 0x3d8c2f680590186 0x26438383eb0e1a)) (q (w 0x1540028057008e 0x30ec6c18f548187 0x1c341248361089a 0x339c32d40cb8bda) (w 0x2182067c21f144a 0x33c84c81c307d6 0x17b406186290c36 0x32c1b18f63066e))) (q (q (w 0x11c04c870d1362 0x141f5805900ae 0x1ba430d40c380aa 0x137c2ba852b019e) (w 0x32c6dd8f3b0186 0x1c344d883eb00b2 0x11c04c87070bda 0x16002805700aa)) (q (w 0x156098812f0599 0x380a02bc6831cfd 0x383c2ec40598996 0x27ec3f6882b080e) (w 0x26ac5b740999016 0x137400740c38362 0xe8471e40cb89b6 0x20c45a38e490ba2)))))) (q (q (q (q (q (w 0x220444589fb1526 0x15fc49940cf9106 0x33e2cb80ce81b7 0x3c626284c3123d) (w 0x36e07880db09ed 0x3ce2e380050b95 0x145404a800307b1 0x1c943f284c313f2)) (q (w 0x4360a780f281f7 0x17b408ac62b14cd 0x47631586f2822f 0x47e38b832f0e71) (w 0x4a6499857f1235 0x2582097c58302b9 0xe5a098c3c9079a 0x1b4c26b84dd1cd6))) (q (q (w 0x28406c41498a12 0x5763378ed081b3 0x2c4de912b0a59 0x135c2848ff100a2) (w 0x53c53d8fb482cb 0x36044de4167806e 0x2b7a0b4c53509ae 0x3dba0b8c325143a)) (q (w 0xd3c0bc416782ce 0x27bc3e387b1189a 0x27bc6d341798f86 0x369a0bec9530f86) (w 0x69c6ee87b11136 0xde40c7827503ea 0x58414a8345057a 0x254c00f88b911ce)))) (q (q (q (w 0x254a0bec06102fa 0x5f43d089ef1b4e 0xe3c01683bc82fb 0x26f40288ff100fa) (w 0x135c0be85951f6a 0x53c294402d8a6a 0x2c1c78c710156 0x141c2848477077a)) (q (w 0xb629a84d7005a 0x239c47c81791a5d 0x2072028c9531172 0xc6a03eca9b068a) (w 0x1bf20bccda91e4e 0x5c20bec95320f2 0x3c3c0604171852a 0x6860788c028327))) (q (q (w 0x6fe65183c30625 0x140d080f1121d 0x2e6c76440f19256 0x254c49981610b36) (w 0x18620d0c8b911ce 0x307475641c5871e 0x2141bf8c8c839b 0x3e7c202892f037a)) (q (w 0x1d8c3d887eb017e 0x712042c01302c2 0x20540e641bd8bde 0x410c54e889b0f62) (w 0x71645c88e712a6 0x24ca0e6cf071025 0xa320f2c9530b36 0x191a0f3c4bb005e))))) (q (q (q (q (w 0x1bf20f4c4370d2a 0x149c30c420f891a 0x10fc0f382468423 0x87e5f58e6c83cf) (w 0x88e8508ce31265 0x2fd40e2c1c51251 0x239c14a8050844b 0x896311822480a3)) (q (w 0x1edc38483371329 0x1449980591036 0x24a411286ed038a 0x89647382951172) (w 0x2e54041859500f9 0x2fd44a9802d13b6 0x188c47382250a6a 0x242c0098d1c844b))) (q (q (w 0x1bdc3d9862f0f0e 0x6c417a841110ba 0x239c4a9834511a2 0x24f40e285351172) (w 0xec5618524844f 0x14b42de85b91b1e 0xd9c1b542378a52 0x3c32f8de50436)) (q (w 0xe1c016823707be 0xc8c49989450c62 0x2ca47648e411296 0x26743e3889b14d2) (w 0xd1451887b30f62 0x14426b88b912a6 0x5da016c8e7038a 0x5a211ec49f07c6)))) (q (q (q (w 0x197c7f883990156 0x8f41c3803b0436 0x96a055c4d7046e 0x7d2120c3670b7a) (w 0x6642068031048a 0x1424803852d02d2 0xaec57380610106 0x1f1c41c87a50f62)) (q (w 0xc8c4708f8306ee 0xa541a282410156 0xe1c2ee860311ce 0x10c42af40ab89ae) (w 0x1d2439e80e70b02 0x224196832f0ede 0x26ec400804b0406 0x3b2450b880300fa))) (q (q (w 0x254c1a2893303ca 0x6040fa4241852a 0xab420682750db2 0x8f400783f306f2) (w 0x8dc1c781990e5e 0xc8c7f888a1106e 0xb6c3aa8e41142e 0x6dc12080ab128a)) (q (w 0xbf401681a7036a 0x7140b084d700a2 0xa544a983451172 0xb62ee860311ce) (w 0x3744028ca8d0ded 0xb601680ab85e6 0xbcc37882250e25 0x24f40c0ce050c56)))))))) (q (q (q (q (q (q (q (w 0x1694042402d805a 0x1f1c48589f70962 0x252c3898d551916 0x143c45c8953068a) (w 0x355a042c60311a2 0xb4113808505ea 0x682016c1c511ce 0x20482840858252)) (q (w 0xb601680850333 0xdea028c0510de9 0x6865728e771d96 0x3b220fac6231549) (w 0x2d52112c4c516c6 0x16ac54b42278b2e 0x16ac5e842378996 0x1a7c304423d9c6e))) (q (q (w 0xa6c38f8ccf0e92 0x2d22120c6cd0532 0x31ac027424594fe 0xf9c3148b950493) (w 0xeb4454424b8a6a 0x94e01c836a849f 0x2e8a12dc9c90e11 0x9943804269898a)) (q (w 0x1fc01d426f8dfa 0x329a03fc35f06c2 0x472a82b9021e 0x72c1994271832a) (w 0xf9c057803a8397 0x31aa139c5c30b8a 0x7a13ac6f71f6e 0x189c0e9427d8192)))) (q (q (q (w 0xa262f6861a850b 0xa22145c3e518b1 0x15e2147c1c90c4e 0x5445f340ed81da) (w 0x3f9c3108a550523 0xa9640482228547 0x17b42378f5d0c31 0x14b41088528855f)) (q (w 0xac62f38cd08423 0x3a0bec17d1279 0x163c023407980f2 0x20dc4fd90ca856f) (w 0xb462628dcc857f 0x174407384810fed 0x1a2472f42d58e9a 0xb6e262893285af))) (q (q (w 0xefc4da82011021 0x1e443fa843d0cca 0x156c02684890e3e 0x2264400884d1afa) (w 0x29c43cb86fd02e6 0x2d9c2628a690d12 0x1362ee83a9075e 0x3842100c9551f85)) (q (w 0x138400742df86aa 0x210454d42e189c6 0x1984237845085ef 0x138426f82ff8cb6) (w 0x1b4c32d43098da6 0x72e31981ca861b 0xc3e57c83a7130d 0xc4e29c82e10a55))))) (q (q (q (q (w 0x1aba129c03704a5 0xbaa18ac68b2072 0x37020a0c1430282 0x3954160829b065e) (w 0x3fa20a1ce4d057a 0x68c0fb431785da 0x127c0a7803a863b 0xcc63158f7c864f)) (q (w 0x2e7c0b085530bad 0xcd614686c48667 0x14a429780371ef5 0x2e21a5c249009e) (w 0x1f1c58b8ae50cce 0xce43d987b110da 0x93e12788aa8173 0x3954726811f0581))) (q (q (w 0xd3e07989b0823f 0x244a112c57f0449 0xd8647688c3135e 0x66c68e83ff13b9) (w 0x20dc2ee81b11612 0x1ecc4ce87870f5e 0xf3c6da8acc86cb 0x317424f8b3086d7)) (q (w 0x1c1c0a880f304b6 0x3eaa12dc5ed0e12 0x53c1cc4375886e 0xf7c17785290a5a) (w 0x3400585b30a72 0x864184438389c2 0x373448d421985c2 0x165426081291172)))) (q (q (q (w 0x23e21c6c4d709be 0x22e4473891b1502 0xe361c6870c8723 0x252c45c8b9f1215) (w 0xe6e094882d0733 0xe7e45c8ad51235 0x13dc27a806f049d 0x4a4404839e849f)) (q (w 0xe421cdc70f0736 0xe6c5308ff320da 0x130426f84d7071a 0x242c50088d0871b) (w 0x1b4c08a439b9236 0xe6e1cd88b8874b 0x4a445c81e51b99 0x135c26f84c11236))) (q (q (w 0xd1452543a7871a 0xbc406c43b3852a 0x36629e84d709c6 0xbc406c8ab30041) (w 0x3661d382e10dae 0xa0433280b11751 0x175c5c88b4e8163 0xede179811c874f)) (q (w 0x38121dfc3ed111d 0xdc07b43c185de 0x66207bc4e70016 0x144a94199800a) (w 0x2b0412181a28787 0x2fdc10541a39b0e 0xe9404e83170402 0xbcc31580050392)))))) (q (q (q (q (q (w 0x14f404f8e46813b 0x2f94238409f89be 0x37401b80f71b1a 0x3de8218c4c81bb) (w 0x254c0df817b1132 0x3de07b895282f7 0x44fc47c8b8b191d 0x254c06e859511ce)) (q (w 0x66404f862b0102 0x5ea04fc005008e 0x1455e891d01be 0x1e5c169865081bb) (w 0x17c44d80830f62 0x164c0d3812501ee 0x15d40fd84410c3e 0xcc40bd80df0af6))) (q (q (w 0x3c06e85db0daa 0x3ee40df8f2b05b2 0x27c01d8beb0126 0x204023862b0332) (w 0x2e2c3cb405f800a 0x176c4a98c4d1136 0x17c2ca89650b72 0x14040803b17d6)) (q (w 0x17e04f80470c56 0x187c2f7833107e1 0x18ac01c81c71eb6 0xda436a8bfe813f) (w 0x27c02f809d14ce 0x11c31580050102 0xbcc419819905e6 0x381202fc0470332)))) (q (q (q (w 0x2762a1808185e6 0x1470282ef0301 0x14d40e2409f80be 0x2740e4800501bb) (w 0x68a07bc09f00be 0x714092c62b05de 0x18ac00280f70a26 0x27c29f801f0a6a)) (q (w 0x336a04fc05f013a 0x150c78c40f78e26 0x6060af85d682f7 0x20442ce84d31a51) (w 0x1e343a287170052 0x11ca0ccc7d70fba 0x149c57641a382a2 0xaac15141bf9fce))) (q (q (w 0x334c0a8858b0552 0x80629e895707de 0x162a0dfc87d037d 0x6fc0a882010daa) (w 0x14f4669895707de 0x2abc17041bf85e2 0xbc405081bf0dae 0x8061f68210837f)) (q (w 0x297c04dc09b1b19 0x390a105c6291992 0x3362108ccc30f46 0x1962151c2950bba) (w 0xaae6a8887b08f2 0x2bba169c5430ded 0x61c71242d98106 0x3a2218bc6d505ce))))) (q (q (q (q (w 0x130c51543319a42 0xf46261897286d3 0x22e21ebc71318f5 0x23e44738929174e) (w 0x289c4a943dd92a6 0x242c11b892887d3 0x252c4a9893d1266 0x89e2658226846f)) (q (w 0x3eba0bec1e502f9 0xfce01c803501e6 0x1bfa1fac57f0e59 0xfde4a9907907d2) (w 0x14b42e285c30431 0x14ec29743ff8a5e 0x2754485440387c6 0x24056440991a2))) (q (q (w 0x2600480fe815b 0x3a005c00b01fd 0x14c007403d807a 0x17602e800e80a7) (w 0x3a03bc077001d 0x3d4007407580ea 0x3ae075800e81eb 0x337a007c0ef001d)) (q (w 0xa9c16f40ef9fda 0xb7e1708e9a81ff 0x4412205cfb92189 0x3d44bd440d85c2) (w 0x10461548ab2881f 0x1dfa0f4c5e503d1 0x337c88044138296 0xc562ee8314882b)))) (q (q (q (w 0x28a220bccdf1fc9 0x12c44a544198df6 0x64e0c984f68837 0x1b6220ec5dd06d5) (w 0x17c484f441f8196 0x57435a44218bde 0x2b9408581630e8a 0x65418741638502)) (q (w 0x108e38e85fd0bf6 0x10a636586cf09d9 0x10c614d80690579 0x1bfa219c1830cb5) (w 0x11063488437868e 0x19c4196819d1b39 0x2e3c4348b16888b 0x9fe1d6867104fe))) (q (q (w 0x112624982590e89 0x114e0ca84291b21 0x1072028c2ef00a1 0x59222aca991766) (w 0x1c3c741445f8742 0x1474551860e88df 0x303c44d881516ce 0x11d6858816888e3)) (q (w 0x2b223cc0830a3d 0x422c12d40ad829a 0x11ee178883284b7 0x5223ec5b11dad) (w 0x118427d840700de 0xd34399873908ce 0x2b4c0cd819d032a 0x561d686cb134a))))))) (q (q (q (q (q (q (w 0xeb653a869d1c19 0x3512203c4770779 0x2e346a14045808a 0x2bca240c68b0d52) (w 0x11862e885d308c2 0x121689281470015 0x51e24281470011 0x3b02242c1291321)) (q (w 0x256417044878b6a 0x26c30c448d8da6 0x187a04dc48d0a5a 0x4352246c6270392) (w 0xa8c3d74491860e 0x4ce1a481328927 0x98e30682630c0d 0x1462255c4771d29))) (q (q (w 0x12d626585ad0116 0x3f7c01d900b15d9 0x32c73e821d11ae 0x17b41538bd51c9e) (w 0x12f602e8b228977 0x132689f8e911171 0x142226ac68d0fa5 0x13767b79003077a)) (q (w 0x13864a58e011289 0x23e2271c4b1074d 0xd6c63744e587d6 0x1742273c7070e12) (w 0x12962cc8581094a 0x2f605e8aa313a9 0x18a452f86d30415 0x1a3c2d78a4489df)))) (q (q (q (w 0x13ce80d83ea89e3 0x187a27ac62d14cd 0x13ee4ed83e705ba 0x11f43a2869b1afd) (w 0x144e36b850289fb 0x198228bc3a90bfd 0x8747ef8403093a 0x2846638e25062e)) (q (w 0x3f545e4451f854e 0x3fc2bc8dbd0076 0x2f5469690cf060e 0x41e449e452589b2) (w 0xa9c75a85248a5f 0x252c34089448a4b 0x152e3148547927a 0x154e46880b11215))) (q (q (w 0x18ac2a585679296 0x38da2a5c9450a8e 0x274475945699aea 0x1a0c4a2456d9dc2) (w 0x9cc5ca456f9296 0xbcc2b389448ae3 0x782277c54709de 0x254a2b3c40513b2)) (q (w 0x101c28445778ade 0x152c1df8d1717d2 0x101e29a84d70a8e 0xa7414080b90591) (w 0x22a445288a320c6 0xa7484382c88173 0x2e446888e70672 0xb74203909f0386))))) (q (q (q (q (w 0x251434286870106 0x69c68b84ef1296 0xefc87688f90c36 0x2e626b85470a96) (w 0x31bc55381c705e9 0x186c05c89bd0b8a 0x15dc27785470c32 0x92c1de40b98a96)) (q (w 0x14240e38477003a 0x14a42068c6f17d2 0x17c426b85350c2e 0x2fa42558508838f) (w 0x239a164c4d70a6a 0x5e447c812d02e2 0x427c4de870518da 0xf9c164806100a6))) (q (q (w 0x1b542f881c70c3e 0x152c1df8cdb0172 0x2e62bb84ef0a8e 0xf9c29c82490f71) (w 0x252c2a5801d0aa6 0x5c627789450a8e 0xe620e3c2730f71 0x93a139c9fb1056)) (q (w 0x93e139891b05b6 0x13bc2a38171038e 0x15dc00280b90252 0x1b4c68b838c8173) (w 0x151c27785770172 0x1c340a684728173 0x5c630c83ef0a56 0x140e3c129049d)))) (q (q (q (w 0x2a8437b85390aee 0x2e62a580b91442 0x1b5417182431c51 0x4540e482ef1582) (w 0xbc4169424f9b0e 0xf140d3856684e7 0x2c2a169c6190c36 0x3044978b9f00c2)) (q (w 0x12c43b387ef1062 0x1ad216dc01302c2 0x1b4c16d887120de 0x151c2a5801305a6) (w 0x232a169c94b0962 0x7c12782d30aa6 0x252c2a5854704e6 0x242c2a582731172))) (q (q (w 0x156c32186b485a7 0x20ac417880110da 0x24a44998c9d168a 0x251409488d10962) (w 0x32459d43399216 0x72412785490daa 0x252a064c3c1022a 0x3c42bb80050672)) (q (w 0x2e416980c90ade 0x24ca064c54b0a8e 0x14494824f8996 0x138a169c0b90aee) (w 0x239c64e88b9025a 0x1406480b91216 0xce64a582d30aee 0x22cc5a1809d1235)))))) (q (q (q (q (q (w 0x251448589330836 0x15dc06480050672 0x2e449482d30a8e 0xb4e86f88b88193) (w 0x200c86f88131e45 0x44fc47382951166 0x251405c8c9d0192 0x7360e68d3e8673)) (q (w 0x1c9a127c24f0671 0xce664e891b0252 0xbaa1c6c47b1172 0x373c13a81a7021a) (w 0x1e2c71382a706b2 0x66c0f5883f11f2 0x14fc7d988d11752 0x93c2bb8945071a))) (q (q (w 0x252c2b7854b0786 0x32606480b90a8e 0xe401a80f31509 0xbbc0778bfe821b) (w 0x324494407f80fe 0x21c4b040b98172 0xa8c42140c98116 0x7ae7ef831881df)) (q (w 0x32a127c2a709e5 0x137213acbd51dea 0x14d47da852d029e 0x24d416d42a389ae) (w 0xb6e5488ee30f12 0x3f721c6c6230511 0x346425b817901fe 0x5e61538149085a)))) (q (q (q (w 0xe842e88e391a7d 0xd1c42243bd968e 0x13920d7c1af0d3e 0x8f43d88933161e) (w 0x24a437f808d1136 0xf0e45c83e911ce 0x4352203c0770a11 0x49c09180ed089e)) (q (w 0x12a406240ed9f72 0x49e2ce83f4818b 0xfd61ec8cc10761 0x103625485990ba1) (w 0x3ee420585cd0af1 0x11ce183831e8817 0x3702254c2ed140d 0x27ec6798a0f2186))) (q (q (w 0x68a255c6dd1106 0xe8428641a392ca 0x138e2f68cea89bb 0x13964a990a50ad5) (w 0x13be4998c271251 0xa22279c5ed1fb1 0xed42814529834e 0x337c1da85128a5b)) (q (w 0xb8c25482ea8a27 0x151e369861a8953 0x622a4c337145d 0x14f41c8454b9a8e) (w 0x1c340b8899b06ce 0x18641708c6f198a 0x89c49441718bda 0xd9e49988e71172))))) (q (q (q (q (w 0x239c2a9c5971845 0x1445c89291266 0x5c40d38619078a 0x29408a861b0386) (w 0x7322b3c62b0bda 0x24a464e891b2142 0x18641e2856f8252 0x27441980050bda)) (q (w 0x45430d81c302e2 0x18ac17980a50bda 0x2e2c20c40a58ace 0x5c67ae8874822b) (w 0x1c0413782c51add 0x27e404889ef06d2 0xbb420841c39526 0xf9c29d809a8823))) (q (q (w 0x444447b409b8c5a 0xb9c05682e28833 0x44fc85085fe815b 0x20c41de45679236) (w 0x2674163851a877b 0xb1e4408a931112 0x157c10185830e79 0x69c5b4451b8ac6)) (q (w 0xc22bbc2e705ca 0x36a4223914301da 0x103a076c0f90636 0x54407c83212022) (w 0x136473c8037011e 0x6ac0768d22811f 0x39e426c8151029e 0x14ac0e240ed811e)))) (q (q (q (w 0xe1c86a84ff00ee 0x23c1ab814d09b2 0x39e46428da9000a 0x23e07c80ed158a) (w 0x253c076c3e91459 0x293a0a6c0052086 0xd40a682a706ae 0x536047800d01f2)) (q (w 0x854879824d1bad 0x113c2f98d231f12 0x6ae04784d903de 0x22044bb83e902fd) (w 0x2854041894f0dbe 0x7ec1ce8bd5000a 0x13640a690410af6 0x6ac04780f9006a))) (q (q (w 0x41040fd8fb4829b 0x2ac8a6417f89b2 0x14243d28061057a 0xfa438085431136) (w 0x2ae4a99043038a 0xe745ea841f0526 0xdc26c857b0f5a 0x5fc002808f001a)) (q (w 0xd407c81ab029a 0x8fc2a181c4806f 0xdc002814d02fe 0x340d580f9006a) (w 0xbcc01041ef811e 0xed428080d501ae 0x140a06bc1c50156 0xa4c0f780d70816))))))))) (q (q (q (q (q (q (q (q (w 0x5140a7823f149e 0x5340bf803702a2 0x3e401a84d9000a 0x360d5808f001a) (w 0x435201bc15b1cd1 0xb2047ccdf05ba 0x2dac6ee40d797ea 0x73c2a341459d92)) (q (w 0x1fcc4af414d8196 0x6ae2f7850482ff 0x7be0928fb3003d 0x5120fdc0390669) (w 0x170c788423f8362 0xb762588332849b 0xcce0af815b06e9 0x26c40f38499048d))) (q (q (w 0x2ec0b441e78e1e 0x2ee5f4877100c2 0xcd666f90b11c49 0x1d22056c2a90159) (w 0x59c0b442a98fc6 0x1d243bd81b882cf 0x5cc0ba826686eb 0xe401a80f282eb)) (q (w 0x99e5db8acc81e7 0x16421cec14b1e49 0x135c29a877110fe 0x13fe4c384d48817) (w 0x7be1d28b5903dd 0x59e3b8816717d1 0x5a4155887b2211 0xef20b4c77117d2)))) (q (q (q (w 0xe721dec809102a 0x42c42e4803506ae 0x105469683e305be 0xa9c5c384d709c6) (w 0x46407f439d8a7e 0x7dc12181f88a0b 0x1ac40cc8d9683ef 0x1a046288885125a)) (q (w 0x365c00387dc8333 0x90e25b842a83f3 0x10b2215c7410f3d 0x141a216c6330972) (w 0x1c5cc44b98da6 0x1b3414c829b0bfe 0x137603084dc800f 0x220415889771749))) (q (q (w 0x1449945479106 0x1a603489808af3 0x293a2bdc119028d 0x1d121aec03506ba) (w 0xbbc39988e71cee 0x203c2d980190e5e 0x32742cc859d0326 0x13146e6806f196e)) (q (w 0x1449981291236 0x20b200cc1db07f6 0x10cc7fe4193854a 0xf142f68c290e1a) (w 0x1ad420089450cc6 0x265c43687ed1ac6 0x6fc11190a11016 0x2d142e889290b2a))))) (q (q (q (q (w 0x106c49981db0326 0x246c00281291296 0x2e456c41939216 0x64c46880a5128a) (w 0x64e4a5890b1236 0xa9626b8fd921d9 0xa9464e8c251251 0x69c47c8621078a)) (q (w 0x1e9440a8dcf104a 0x25142f6886b0f0a 0xfc2152c94b0162 0x84c01886210886) (w 0x32c26d807b0306 0xfc62f685030a1a 0x21fc31081830195 0x14236859102e2))) (q (q (w 0x1dc41f844338bda 0x198c5b0865b0866 0x17b415582a50d6a 0x23448a680b1128a) (w 0x24cc0c9809d0a86 0x252c485841b000a 0x15ac85c84fe813b 0x26744168ccb127a)) (q (w 0x204c40b8815106e 0x99c725815f02b6 0x327449489bf0996 0x24f420d80051266) (w 0x2c6485894b013a 0xbc236902f0cb1 0xaac002840b0ee2 0x17cc2fa80768327)))) (q (q (q (w 0x2c605881930592 0xcca0c9c3bb1f69 0x165463785d504a2 0x8b43b8857d0326) (w 0x26d457d89c10742 0x2d9c42688310312 0x21ac43488711072 0x14499906f0d5e)) (q (w 0x25142f280b91296 0x24f4058890b0836 0x132c5d04193813a 0x64c64e8929137e) (w 0x2c44a280b90bca 0x27449e80051266 0x21b470c80988163 0x281413f880b0cde))) (q (q (w 0x106c48582232142 0x2c448d84c50252 0x242c4a580051266 0x120204cc09d127a) (w 0x9fc4fd866f1056 0x131404c8223140a 0x24f405881291236 0x242c0028933013a)) (q (w 0x29446840999296 0x1fb46b1892f128a 0x88c850880b132e 0x106c00281291236) (w 0x252c48580991172 0x23448a681de813b 0x30a40d381e08163 0x1e1c3f68405078a)))))) (q (q (q (q (q (w 0x2344009894b0836 0x20bc1cc4193814a 0x22e4485819303c3 0x2640f041938132) (w 0x64c05c906f1a72 0x64e49e894b1216 0x27dc15587711939 0x252c00285ed014a)) (q (w 0x15f449e809d0132 0xb7473f409d8326 0x21a4438884d1062 0x251405c906f0d5e) (w 0x106c0028933013a 0x252c48580991172 0x32741338928813b 0x102c74a82aa8327))) (q (q (w 0x88e05c800503c3 0x88c116c47702c9 0x88e05c853502d2 0x5a40f085350459) (w 0x11d20b4d06f000a 0x1dc47da8d2d071e 0x15f42ca818902ce 0x20c45cf85d705ba)) (q (w 0x1abc4348871109a 0x24cc26b822302d2 0x252c48588b90836 0x71c096809d0c06) (w 0x64a0b4c0050132 0x4b40b489290996 0x26420d80051266 0x275a04cc09d1216)))) (q (q (q (w 0x26c453085c50a42 0x1c3c3118a4d06fa 0x23441b28260813b 0x9ac473843f0c62) (w 0x1c242738c6f1fe6 0x1c3c48589b114c2 0x27604c809d127a 0x38d40b4c9af11f1)) (q (w 0x24f420e81b111ce 0x1c3c318862311a2 0x24cc2658c9d0132 0x242c04e8929000a) (w 0x26c407981e68327 0x71e0c9809d0132 0xedc47382950991 0x1c24052833708de))) (q (q (w 0x27449484cb0e1e 0x2640e380051266 0x1edc5c090e4814b 0x1bcc237881b05e6) (w 0x64c0e380a52206 0x132c64e80990e1e 0x27449480051266 0x18d44d788d08133)) (q (w 0x24a400289330996 0x27604c8629127a 0x27604e8e3511f1 0x272052c0b9151d) (w 0x3014359409d9eea 0x271443585ff0c16 0x1e0c3c08785106e 0x3c0400e81a71b9e))))) (q (q (q (q (w 0x64e14085dd0a3e 0x1f14359880d06f5 0xcec3d38a4710da 0x195c1928825067a) (w 0x1c64338819311f2 0x252c1408629127a 0x27437586e90c5e 0x26431a88d1229a)) (q (w 0x78c5e98d5c8327 0xcf43c387c50e8a 0x209432b87a7148e 0x453414082fd064a) (w 0x225c19a41c791a2 0xd64153867b05c2 0x1a2c34681c711f2 0x24f431a83fb0326))) (q (q (w 0x264317894b0c52 0x19ea0c9c09d0dd6 0x18d405241e186b2 0x64e0c980990c5e) (w 0x450c13a81191a1d 0x17d469684e9182e 0x141ac8f0103aa 0x18d4468816907e6)) (q (w 0x24cc265809d0dd6 0x24f40c98929000a 0x18d405280990c52 0x30a04ec0990c5e) (w 0x239c49e85dd229a 0x17e20b4c8d10502 0x19bc197837f007e 0xaf43068aef15ca)))) (q (q (q (w 0x25dc3e48b7b1706 0x3db441b8a47138a 0x1a2c3c187810f0e 0xa540618dcf0422) (w 0x24f40d885dd229a 0x2344473894b0502 0x18bc04e86290187 0x24ca04ec0990c6a)) (q (w 0x2620c9c005044e 0x3274494901318f6 0x328464581291236 0x373a0f1c099000a) (w 0x2948a685ed1076 0x20b403f878511a2 0x27404c85d306ce 0x78c096870f1296))) (q (q (w 0x263a0f3c005193a 0x144c0e780a50196 0xf142a988e700fe 0x24cc30d8619034e) (w 0x78c387809d000a 0x2920e7c0990a7e 0x78c387809d00fe 0x44fc401407f8132)) (q (w 0x239c02c82951026 0x24a426588b900fe 0x73a03fc0051266 0x15f4094807f0bda) (w 0x22e4002892903ce 0x92c057801c80ff 0x2be1f3870f1ff6 0x2bc00c80c71a2d))))))) (q (q (q (q (q (q (w 0x252c04e809900fe 0x78c09688b90e1e 0x2be136810280ff 0x18641f283e105fe) (w 0x29400285ed0c36 0x1c3c04e847b21be 0x1fe04c807f03c6 0x26486d90df0149)) (q (w 0x2745fa80a4818f 0xc540ac81988207 0x3ef41bf87d516be 0x3654421886910a2) (w 0x200c3ba8cf10fa2 0x2be44b341598bba 0x21a45378b5f062a 0x5b40fc41999086))) (q (q (w 0x2dfc57d8c51136a 0x135c0cc8837109a 0x41bc4a285dd0a1e 0x66627582951296) (w 0x134c0cc84cb1251 0xa54275815909a2 0x40c17788e70032 0x252c05c906f025a)) (q (w 0x144998bf50dee 0x24f404e809907f6 0x31c45c894500fe 0x246c0788dcc8207) (w 0x14e429f8c9d0252 0x1bec06388b90206 0x552063c099000a 0x21b406d8e4500da)))) (q (q (q (w 0x20b44178809102a 0x246c45c83d516a6 0x14fc2a28ba10252 0x1464e80991266) (w 0x40e03f893d1252 0x1fc04c8ce10e31 0x14fc078810282ab 0x26437d81550a72)) (q (w 0x1fc49e894b0bba 0x2dfc421856a81e3 0x3edc027914d078a 0x2dcc29c824d1f66) (w 0x132c26289291236 0x1449984c10d9e 0x24f42ee809d0132 0x26a4305410380fe))) (q (q (w 0x337c17581a703ba 0xb7c1e283df0a4e 0x9346968ff3009e 0x2dcc7db853909ae) (w 0x203c3d58142809f 0x246c1cf806f0e56 0x4534140804f0252 0xbc417788b911a2)) (q (w 0x177404c800516e6 0x1fc49e894b018e 0x3af2027c103013a 0x1942fc41438a8a) (w 0x2d9c06d8e4500da 0x2d4c4168809102a 0x246c5d083d507a6 0x1964948c9d0252))))) (q (q (q (q (w 0x1c3419b83590cad 0x2e8400e83c50492 0x22e4032853f1f66 0x13c64e89290286) (w 0x3c4338866f0206 0x27404c80051266 0x1fc49e894b0bba 0x42e42a580be809f)) (q (w 0x24f404c83fb025a 0x64a032c0b500fe 0x4bc032406d8252 0x1da4416892d16de) (w 0x205441b886d133a 0x23440988171036 0x24cc64e892900b2 0x1fc49e85dd000a))) (q (q (w 0x25dc58c408d91ce 0x382405f88f90ebe 0x20c6c78ac30022 0x27341a585c518de) (w 0x4629c80b513fe 0x319c0448d2100c9 0x14499812f0bae 0x2bd44c3406591ce)) (q (w 0x1674189895f0106 0x24b41c385950b32 0x39dc56f88f900ca 0x20c4397886b2172) (w 0x212c5b388370ece 0xf142b588431092 0x239c00289330022 0x27400c84d703b6)))) (q (q (q (w 0x1fc04c893d02d2 0x23405a80c7025a 0x2fa2008c94b009e 0x14c00788e10b22) (w 0x437c06140538632 0x13c00888b900cb 0x262008c07f0132 0xbd4027c07f00ca)) (q (w 0x3822032c09d0dee 0xec1ad821b00a6 0x9344cd8e79070e 0x14e002838309ae) (w 0x206c356872f0341 0x132c02c8583074e 0x239c64e892906ce 0x87a02cc12d1172))) (q (q (w 0x1ec43dd82b1161a 0x23e456f87c70f8a 0x6414a805900a6 0x14499812d00ca) (w 0x4434580c70132 0x1fc49e88e71296 0x24a200cc04f1172 0x6429c853f00da)) (q (w 0x14473804f1172 0x1419c40198132 0x640a188b91252 0x922027c099013a) (w 0x389c5c38c6b07f2 0x740e388f9054e 0xfec027853f1f66 0x44346868b018e)))))) (q (q (q (q (q (w 0x640a1893d1296 0x13e04c809d00fe 0x238468784510cb9 0x38241ef8d99001e) (w 0x31bc63582490436 0x23e415381e11c4e 0x14e41778fb7038e 0x1a3400c804f16e6)) (q (w 0x144a580110d16 0x24f404e809907f6 0x91a008c0c700fe 0xd3c47384b708de) (w 0x24a407981510326 0x26c438488b90252 0x1c3c86d8cb9147e 0x27404c80050022))) (q (q (w 0xfac81f88f88023 0x4a40f28b6c8033 0x254c00c891a809f 0x14a489f40198022) (w 0x8fc7478145127a 0x39e403b849080a7 0x2ac03e81bd0106 0x136428790432106)) (q (w 0xfa414a80531266 0x239c6a488f911a2 0x264a02cc01112a6 0x16449e80658926) (w 0x254c029893309b2 0x150c00883e911a2 0x192029c8e7052a 0x8048764059852a)))) (q (q (q (w 0x2dfc41285db11f2 0x16449e8a17148e 0xa54029892909ae 0x444a983e9229a) (w 0x14e47388d10a86 0xaf4030887b0a11 0x58a02cc623148e 0x6b427989291bda)) (q (w 0x21a444c8dcf034e 0xcb402c87830f8a 0x42fc2f683b321da 0x150c1f485cf0502) (w 0x252c8a6801112a6 0xa5446880530c46 0x94c17f405991ce 0xecc10e83231816))) (q (q (w 0x22cc4a28281217e 0x130426c80cb09b6 0x45344a580590da6 0x254c47388d10c46) (w 0x242a02cc0530022 0x3da4518862f06ca 0x24f40d8801112a6 0x16402988d111ce)) (q (w 0x44311871280a7 0x1660298ca504e6 0x252c16b87e91135 0x444a983fb0c5e) (w 0x19422a890a80cb 0x254c4948c790996 0x44499893d11a2 0xb9c0a88a5480cb))))) (q (q (q (q (w 0x255c0508cc7093e 0x13ac03284d719a6 0x14c17882730a86 0x4172032d14d00b2) (w 0x34b4203406d8022 0x410c2388945170e 0x254c31789bf14fa 0x24f413985430022)) (q (w 0x2f5418b80a11252 0x1b4153806509b2 0x1c4c02982f100b2 0x14e0088053194a) (w 0x5ec31887131609 0x5da029c0530022 0x212441885d10b2a 0x163415183c514e2))) (q (q (w 0x12c44a981670afa 0x2a7c29a80531296 0x16600883fb127a 0x2e22032c53500a1) (w 0x14d402c80650c76 0xfec49e8011153e 0x17740778b6e80b3 0x1f1c3f4892880cb)) (q (w 0xc8c01d8bd31446 0x854183847301fe 0x14945ea8f890be6 0x22e42758953070e) (w 0x136449e801100a6 0x239c05282a7001a 0x23448a6905d00ca 0x13644a5893d0a5e)))) (q (q (q (w 0x4402c890b0a7e 0x34389894c801b 0x3600880591216 0x8dc29a80510059) (w 0x16600680530022 0x13045738a0914dd 0x200c49487b116ce 0xa54747889b1132)) (q (w 0x3ecc47383e907ee 0x14bc4a980590a7e 0x34499893d0bba 0x109420a40598022) (w 0x2d2c359906f0946 0x165437e889d10da 0x7429783c513fe 0x23444a58281227a))) (q (q (w 0x242c29f805300b2 0x19626b801112a6 0x1f64ce889d02f9 0x27a40cb80c90479) (w 0x29bc6a980651252 0x14bc02988b900fa 0x340d789330bba 0x23440088953127a)) (q (w 0x18ec07b406580b2 0x4403283fb046e 0x27da006c059001a 0x14c0ed87131942) (w 0x44821800d1296 0x1c4c74081c480b3 0x234431580530022 0xb6a02cc00d00b2)))))))) (q (q (q (q (q (q (w 0x22e4008890b229a 0x92c4a588d100a6 0x1640068053003a 0x19431580f680cb) (w 0x36008800d00b2 0x14c00880dd01ad 0xb0c02cc00d0c46 0x176c1fe85fe80cb)) (q (w 0x20b4127851d0bae 0x1d8c49988371526 0x2b742b487610ebe 0x1f6009801112a6) (w 0xae4782836d14c5 0x1d7c523878713de 0x297203fc7610eca 0x1ac28589110afa))) (q (q (w 0x36dc03f8ab900c2 0xe8433184bb128a 0x22c0a685ff0bfa 0x23e4821890b00fa) (w 0x4b40ed914d0716 0x239c311801112a6 0x22e4494800d00ca 0x9dc4af407f80a6)) (q (w 0x31dc7828cc3130e 0x1eac55c8d071a42 0x1d9c3f788310f16 0x226009883d107e) (w 0x1fa046c5db17a9 0x242c03e808b0112 0x4b40ed914d2086 0x23e40a6808d1252)))) (q (q (q (w 0x444a986230716 0x239c00680531172 0x296408f407f80ca 0x25146db873d00d6) (w 0x1c7c1d586630976 0x4b471f85ff0bfa 0xe2c47c81db229a 0x194473801112a6)) (q (w 0x22602988b90026 0x28ac13783c70191 0x22441a89ef1526 0x23403f86cf0532) (w 0x242c0a6807d010e 0x23e40ed914d025a 0x19447386230716 0x24a400889532086))) (q (q (w 0x1f602988b9001a 0x348403fc7452041 0x28ac418826f0bae 0x22641a883d13de) (w 0x1c2518bb71201 0x17f41d084651b62 0x1b3c2b680890bfe 0x1e1fd86a70d9a)) (q (w 0x1ce41d08dd30bfd 0x128c19780631b62 0x348466182b9057a 0x22641487a10bae) (w 0x300203fc74f00fd 0x1cf448887db045e 0x1e9466182b9065e 0x9bc03f85d7105a))))) (q (q (q (q (w 0x107a04cced90dfa 0x24444a285ed21ce 0x3b6404c8027004a 0x23e415386a70dfa) (w 0x2244f783fb0716 0x1f429f84eb000e 0x4b48a690431252 0x194473801112a6)) (q (w 0x22e400681db003a 0x348403f400780a6 0x9bc76c80898bae 0x20d441e89ef1062) (w 0x410c03e83fb000e 0x34029812d0d4e 0xbaa003c01112a6 0x69c29582c90346))) (q (q (w 0x2ae4058808300c2 0x20fc3b3878b19ae 0x23e4153812d107a 0x135c00889530716) (w 0x76c27d890b0026 0x1c29a86231442 0x22e4006806511ce 0x291c08f407d80a6)) (q (w 0x3bfc55c803d0ec2 0x142443f80611dd2 0x38fc2ff83a10756 0x23427d890b00fa) (w 0x1c29a84d71442 0x4b48a6838b11f2 0x254c0ed806511ce 0x188c02988b90022)))) (q (q (q (w 0x7bc02c4007801a 0x1c468405980a6 0xf3c044400780b2 0x27bc6e388311dc2) (w 0x1662d08835107a 0x346d883a10c71 0x14c00e8007127a 0x30426e8d2680cb)) (q (w 0x4c6e3875f0fce 0x128c032890b137e 0x143c2e985d70afa 0x24f409689530b42) (w 0x4402888d1000e 0x36ba03ec0531172 0x2e1c01e82090322 0x27bc17e82a721ce))) (q (q (w 0x257c721878f2066 0x3b8437e8605128a 0x371c4f490b314c6 0x20a43c28b6713de) (w 0x6bc02c807d105a 0x22e4096805111a2 0x177400686a700a6 0x254c2d08007127a)) (q (w 0x24c40ef40598022 0x21c0458c77199e 0x348466b80c11622 0x20a43c0875f0fce) (w 0x5842d080131b8e 0x298c292903280fb 0x2674265889d1266 0x177439480a306d6)))))) (w 0x444a985a10a1e 0x24f402c853f1216 0x89800e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2089179),(3,16711999701),(4,981874339568910491),(5,981891931754954907),(6,16712073429),(7,873801142919995547),(8,2089209),(10,881516078767467093851218976796),(11,960730933800335960648701935640),(12,136903896236057),(20,224855228514332),(22,1144051209046769816),(25,222656339492894),(27,4169315483214024024092),(30,13020446739),(34,10182981076688318988309),(35,136904634491092),(38,8539208914063286591853024137355333),(39,12987651862057871876169),(40,1144051209046778025),(41,16711852185),(42,1396146124410331167),(43,1630372891680661578),(44,1121515068766740567),(45,544982289659535380),(46,116011497177243),(47,1121524964774281385),(50,107603585397145335366230184),(51,841835799856399728057218514974),(52,3136288802389140717589),(54,16711631016),(58,873787398689071253),(59,959373384130699413),(60,959373384130732181),(62,314467903028426456258895487001),(63,945824577541238800366258470942),(64,1121523315305160857),(66,1144034166348103832),(68,9187469457735648206886),(71,519993456228230582797042139284),(73,127558852354211),(74,23576045938027306682605586),(77,1040449724912836761),(79,1121524965579645097),(81,1612406327765426214),(83,1121528812796190873),(86,7896035226495579611288),(87,100067035119783),(89,8671014676764122529950),(92,136905305702511),(93,5679691252683384001706771167313945),(94,3732416506927949220889058504548372),(98,66528037658703),(100,26297014565956549695709207),(101,14295916706),(102,963883583579685063),(103,933476914734918033530277257301),(105,136350717018210),(108,1121514518876848311),(113,11275329595),(114,83419239239165634297397269),(116,102262702063642),(117,873787398823321755),(118,139650191532126),(121,14967029935),(122,873801142920011931),(125,465523227511552005697920345700783280603160),(126,544992185264070711),(131,57491017589530227767376192838092308498),(133,175926021586973),(134,140202095370415),(138,963886880704684102),(139,1121525515335164073),(142,1153058409308160169),(146,9187518980837935956104),(147,193520154091551),(148,14631469149),(149,1085480771773603998),(150,1245217),(152,31132533399492327435911186),(153,1720550988039290911),(159,92367097790562),(160,824256599485063327),(161,1121523864054456473),(163,119857237680279),(164,574469468081893944218419888264),(174,213312839983132),(178,616563660768709048951132160152),(181,195720317820963),(184,8855495625552462184647),(186,128452426897001783578976291),(188,328071252490214743209334861936117387821192),(190,1720514711740268762),(191,181974409265182),(192,193520355377181),(194,70125556755956282309288089),(196,1630435022207828042),(198,71032730672951778725888163),(207,631420149132809441467375648930),(213,8523341629039725543619),(223,1121523315238166681),(225,1022576859312876617302698024990),(226,139652339515544),(229,614091104682591267289528844452),(230,3468402264857574424644),(235,1603407916885942308),(236,1035932929870848162),(240,1148547110146597027),(242,17047437407),(244,13355929156956256428111),(245,7600905337914900496554),(246,1117019163640266814),(250,1121528814138876102),(251,8560118007651766681736),(253,72846488539933675336597672),(257,218259165700130),(259,6369414459848786694579663816376346),(261,9187518998432873783449),(262,1148518522038804630),(263,8458710629299623772347559611744277),(268,1058464124093710494),(271,170436786044966),(274,572007186159927351),(279,4132561623149539852316),(281,1657386792661942317),(282,175926021562405),(284,175929175818285),(288,886403455323485637546479001630),(289,72846340893922941464002696),(290,1589821252104265801),(299,96725281694003295951323168),(301,1153061708111863994),(305,1612345298024710191),(308,314470019238996674107950145609),(311,210015244501039),(312,93090387505631892080975896),(316,13577375657530682105897),(318,119310434623625),(322,72846377854951337586122914),(324,129208187412646),(325,1085494518957596873),(327,1085496718316200105),(328,968389381894693023),(340,179775386009630),(343,8744815164409612288203),(344,1878057675569782834),(347,1121522765885300893),(351,15385071002864545603612),(355,113945058969358581625307191),(359,1396146124410445846),(360,423388948615307289),(361,136902687924248),(362,3925075450285259298399631540656125106509275154),(364,170434436194342),(367,9187478466035623321762),(368,14430134434),(372,66527702081604),(379,572011035054719031),(385,614078712491936917093268881560),(386,6369374840931900075437192479227932),(388,1058464124093710506),(389,207270425329726),(390,129758144389290),(391,14499451614501533876242),(392,83571004653660),(398,70124486714179673029623944),(403,122608902586519),(408,106397868842559740739911712),(422,213860716535842),(424,14094708658021262049327),(425,210015244181535),(430,77077654918930103683768474),(432,8486457139293252649042),(436,1860056470931546191),(439,382846104192229401),(442,23576045938032805247467550),(451,129206710657187),(454,1121528814138876070),(456,116560716284056),(459,574473699433001614905490047112),(461,954873083440857170),(462,42208039782920519601835896163590955191),(463,1531340431739813970),(466,1121523314969731241),(470,14094924830806597451855),(478,8702196135605312338428378846257237),(479,127558852731075),(480,1121523315305275561),(481,628948803485405517049330917486),(485,12618144951404268740681),(488,544987237797503046),(491,9372067517708566601881),(493,1531273906789957709),(494,76774685589762096732291154),(500,17047142463),(501,136903896236219),(505,140202095337647),(506,252565158334463871949644275778),(511,9408897942265989218454),(513,8191322756459869184150),(516,7379454300744222801945),(518,1585329197416144975),(519,8633950029289935356063),(520,968374536541331609),(521,17114063003),(523,74960559008592153927794850),(524,1116994974384062515),(525,16106790985),(528,127008827957397),(529,14500744182779632386066),(532,229253879324708),(533,167680623869980),(534,72845750548569687986610312),(536,169330495225875),(539,210015244632111),(540,32342123319906909152313362),(544,210015244656687),(546,195733740199981),(548,1751961284318208030),(553,27985092643),(555,1720444883825049647),(558,193520355352645),(559,616563660768709048951131799621),(560,106389493939684383798968364),(570,5050889508714959228579277966860450),(572,12618253041643951898694),(574,210015244476447),(578,65894279052406987376205897),(579,14094852773211485650975),(582,1085494517078352041),(583,12544168821175362150437),(584,542281212970705300034520531092),(594,193520154042445),(596,64684541936387270162825371),(597,4464526443738177044514),(598,1477242805352472646),(602,1540281106178498585),(604,1022438076189417620),(606,8634112161074939969691),(607,27985920168),(611,175926021677104),(618,1765473183786131486),(624,1630435022207967274),(625,1085496718316462281),(626,1612428320280723526),(627,140754602877115),(628,981902380739748003),(630,1878054926387920932),(631,1540350933690474566),(632,572023680713580623),(634,1040455772226904233),(638,14353287334229856444462),(642,8670820997789681836189),(648,66527702081572),(651,1603335349118459940),(653,856682920299893829687501406234),(655,4766935774263393062232304699900057),(658,8670960626972329730231),(662,8117540287063797604547),(663,139654084739183),(675,933437922818731081443022659634),(676,170437120548902),(690,12483739711),(691,1603410124433063972),(694,572004986935042073),(695,981902380739657798),(696,9408879927317589729449),(699,455617249380983810458697654366),(700,2089050),(701,119859452272791),(724,1540287703517159503),(757,1878059874593038386),(768,66527701794852),(776,8892186428074263658665),(830,15906717853),(845,1751970081485447198),(848,33854018603831621241389086),(883,12483625081),(887,16644522152),(892,1153058407294771353),(907,213859441066002),(909,118788325313796579814244370),(911,218257487577106),(912,220456510832658),(913,220457182003228),(917,3615976216347537866788),(919,3547457),(920,227055728476210),(922,7010605019008362463400),(923,3252489),(924,213310356422684),(926,217708402933788),(929,124825206662251983023669283),(930,213860246470686),(931,27203708840586732533669906),(932,217708537167902),(933,129660910084843282132140099),(937,3219733),(941,51509836397080758508651464891606171666),(945,3449113),(947,3514649),(949,3186971),(950,3219739),(957,3252519),(963,3481897),(967,3219755),(969,1540370724900470806),(971,231453774987314),(978,3449141),(981,3547445),(986,1085496717980688557),(989,3416379),(992,881445952768691939758376714258),(999,3383643),(1004,3219781),(1005,3252549),(1014,3481929),(1017,3219787),(1024,3416411),(1025,229254751731762),(1027,66523809259540),(1028,3449173),(1034,3449175),(1036,3219821),(1042,20670013481),(1048,3514721),(1051,3416421),(1052,3449189),(1059,4685936919366223913033),(1062,3416427),(1078,3481969),(1091,8043753310768959422660),(1111,9187519002281768575177),(1123,195720318058537),(1124,1783485383003439132),(1134,66524480495657),(1136,1679549),(1140,8744612477683811827868),(1160,881451695461622613919794446364),(1174,202317723713613),(1183,1044962122311262411),(1195,7969961829224420925593),(1197,129758144274627),(1198,66527030820914),(1199,215509513912350),(1208,2809977),(1209,544987237797478470),(1211,3383607),(1212,1117019163908817064),(1219,216059135492124),(1220,2878034374362090684444),(1221,196819964190758),(1222,3615971712746970824724),(1223,129208120131762),(1224,3800452668132514504777),(1227,3481957),(1229,140202162479263),(1230,3481959),(1233,66524480421908),(1234,66527030706212),(1235,571996610686721521227194974366),(1241,129208120066218),(1243,129206173786275),(1244,127558852403363),(1246,1121518367436087446),(1247,117661166788679),(1248,195720318345252),(1249,1603335349118509092),(1250,3383655),(1252,113812272791734),(1253,193520355418141),(1255,4685954936513512489010),(1258,4464440851153048338457),(1261,1040449725718405270),(1262,195719982514212),(1263,229255087161380),(1264,1062978718501462174),(1265,13208364209366475857993),(1267,544997684701659216),(1271,3383679),(1277,3416405),(1278,3615976216347537866802),(1280,382851053202513945),(1285,3137657),(1287,544986138151632964),(1288,66524480462884),(1289,544969643463589910),(1292,210015244476478),(1295,968391031162069145),(1301,1860056470931521615),(1303,170428463505446),(1304,170432825581606),(1305,210015244378174),(1306,3448953),(1307,1486240109874995269),(1309,3449209),(1314,69827109437534),(1315,3416373),(1319,70729171052474814881349786),(1323,1585336893997539360),(1325,4685954936513512472608),(1327,1044962122311327945),(1329,210015244443710),(1332,1612358493171146790),(1333,196819494158374),(1340,169328481959956),(1345,8707921653169563066538),(1347,1585329197550215200),(1348,106397278551262328584126496),(1353,3383639),(1354,3468402264857574424596),(1357,210015244501047),(1362,129208187412678),(1363,8523364145387386757278),(1364,1720444882482847799),(1366,1585317652476911648),(1371,8560329705973458780318),(1373,129206039650474),(1374,1044962122311327951),(1381,66526561083412),(1382,12618036868861838114889),(1387,1040455772227027113),(1389,20670013476),(1390,153933305790472),(1393,227055728476219),(1394,175925551824927),(1395,170428463505430),(1397,175924880646176),(1398,1040435979809480854),(1400,1441321209710395437),(1401,351322555464122401),(1404,216058464321554),(1409,195720251088973),(1417,1603340847549096009),(1419,1657386792527667248),(1422,1612358492768493638),(1426,3984938119419493163033),(1429,210015244476475),(1431,195720318378020),(1432,127006882062499),(1436,1612345298024800335),(1439,1720444884228071518),(1443,1531274456680013892),(1445,1657386792662171689),(1446,1022436976006627531),(1448,13909268417776233930777),(1451,66526762467353),(1454,172627486793754),(1455,1612349146650828835),(1456,129758144553162),(1458,3615944684551599964201),(1464,1387155417830031385),(1467,216059739791394),(1469,195720318345257),(1475,129206912049330),(1477,14363033683),(1482,1040453574143418569),(1486,193520221159449),(1492,195720653922345),(1494,210015244632123),(1504,115459204999272810784219246),(1513,1441214007192395801),(1514,124258908332215),(1516,127242910916704578211946521),(1517,1603343596327903268),(1526,3615976216347537907753),(1532,12617996332616565530703),(1533,12988048106798344429600),(1535,8523251547150365376681),(1536,107606351922296704683540516),(1542,69827109437531),(1543,1720444883825385566),(1545,8560118005450527793189),(1546,193528878317600),(1548,8560262138230790037575),(1552,1058473471284797641),(1556,129208120033446),(1558,193528073011232),(1559,1067481766225600674),(1560,132507057873052),(1561,1004406083547447455),(1562,1044962122310148135),(1566,140203236450487),(1571,12102145059831818010665),(1577,210015244501051),(1580,1085494518957547718),(1591,140202699579566),(1592,7969961830873486770324),(1596,119861129764959),(1598,1540282755714834454),(1603,186922681647181),(1605,1153058409308414153),(1610,1603335348178935844),(1612,1720568580225597519),(1613,66526628192275),(1614,14631485535),(1615,299607182058628102668637421596),(1621,6247190151800804315117632153124882),(1629,1657386792661942313),(1630,27506124907062259125338139),(1634,1040449724778659998),(1635,7932955736791659724953),(1637,1585318751988457545),(1641,8191327264458147291289),(1642,999917329071923353),(1646,8523364151435908800665),(1647,13020618931),(1651,102266125508775),(1652,102770059122647514673905689),(1654,10182981076687983411221),(1655,1540292101295194191),(1659,1540282755445907475),(1660,487343506080444590341741575926080321323026),(1662,1585336893124976672),(1664,1441221707330707497),(1665,2580789),(1669,114912791191752),(1674,881451695461622613920129990684),(1683,12101392913613734617113),(1686,129206710624419),(1688,968391030155190343),(1691,75263823616291722141278360),(1693,1657386792661917765),(1698,10182981049200192692242),(1700,17047027771),(1709,33852911673072115048087580),(1712,1720444884228071486),(1715,196269402898482),(1718,117661368910023),(1721,3615976216347537719321),(1723,6369414459848860486064506487029797),(1725,85772108750997),(1726,12765570287955625025562),(1733,8597182655677521797270),(1736,27985068067),(1740,1148521271623344298),(1741,169331434946596),(1751,31133049908326391303356434),(1755,23891632173),(1760,3136257265096450080786),(1766,423388948212629529),(1769,26106159122),(1770,136351925338174),(1772,66527702040617),(1773,1585317651738239001),(1774,1396185707164614694),(1776,20669939757),(1777,210015244656719),(1779,21475344413),(1786,66527634800690),(1789,7018411948854286449054533474811925),(1795,7969853728537095381128),(1799,342297763620593673),(1801,1085494518957285542),(1803,1044962120431952041),(1807,175925887361063),(1808,169328817528867),(1811,140202632241335),(1815,188022595969046),(1816,828762948696006679),(1817,1720444882751512638),(1818,140754602647735),(1819,1540300897656692758),(1821,175933739221052),(1823,195717969240100),(1825,162730741145638),(1828,188022595969094),(1830,20669898772),(1831,1062978720179380399),(1834,20669816852),(1836,1585336893997506640),(1839,1720444884026613847),(1844,4169315483214023999516),(1847,14463967798669093511201),(1850,231451761541156),(1852,13020651699),(1853,7748727318113949533057877208006722),(1858,1062978719843934403),(1859,1603450796698271764),(1872,140754602803387),(1873,945824577541351404649922805790),(1879,1657386792527847503),(1880,210015244574767),(1881,12618144951404268347417),(1882,129207314702514),(1887,12617996332616565383199),(1892,210015244476471),(1900,25636626463),(1901,11216124833512066236456),(1902,193521361985568),(1903,175929175679008),(1907,195719647174733),(1911,1720571878760570927),(1912,15168061523),(1913,229255422640164),(1914,1062978719843836067),(1918,210015244574799),(1924,124259244089522),(1926,1396185707433091110),(1929,169330495610909),(1936,1121514518205620393),(1945,195720318345284),(1949,860289795624386711),(1953,1004412131129745566),(1955,1044962122311065775),(1958,968380583385489559),(1963,7896107292886314451095),(1966,119860459299015),(1970,46733874995221),(1978,140754602877111),(1985,12684927138),(1986,66527030820923),(1987,968391031027605652),(1992,1603450799047196717),(1995,69823399142077063520346248),(1998,1697913690542153753),(2002,14295916630),(2010,1121518367436087494),(2017,8523224525002509721750),(2025,9445818463005819003055),(2027,8523418197381021769911),(2028,1040455773166526630),(2032,8523364145387923792055),(2041,140201558532279),(2050,13208350698567593484326),(2053,842270998262964375),(2065,66527634685988),(2072,127007687327907),(2073,12483289151),(2077,4132561623149070090268),(2081,17047404639),(2084,99141657449598617896943640),(2092,195729177788484),(2094,17047175336),(2098,1062978719843868847),(2101,968380583385440407),(2102,140201558532283),(2103,16108044397),(2108,139654083764327),(2116,77078171621434346637312168),(2117,1153061708111864023),(2128,13422469189),(2129,70125667467950870230540424),(2130,128658296529007),(2136,968380584794800279),(2137,1720444883825385559),(2140,195720653889581),(2141,1531274456545771549),(2143,12483625087),(2145,186922681647133),(2147,8707921659766834151599),(2152,235860075986976),(2154,63475763668198435427893396),(2159,136902687924377),(2163,14094370921041806483550),(2168,1058472920119525563),(2181,140204377505982),(2207,1917027),(2211,139654083764331),(2214,1376293),(2217,195724344836164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2226271 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c05681f70639 0x4344424408b85de 0x22c0d380a30112 0x58403e88d10c62) (w 0x14c00f800d1172 0x1774423850f137e 0x242c00889530b42 0x1c49e80590a7e)) (q (w 0x5945c3847480b3 0x254c81982a7070e 0x135c00380530022 0x305405d407d8a6a) (w 0x226c44f87631062 0x1c0403e89448113 0x24f44a98089181e 0x24a4008812d000e))) (q (q (w 0x1f602988b900b2 0x14c45c845f1a4d 0x242c00388d10a6a 0x2b743b287ed078a) (w 0x16547da89bd0106 0x22e4485801300fa 0x4402888d100a6 0x4e02c89290a6a)) (q (w 0x52442183a113bd 0xadc6968d7b09ca 0x26f416f8d37078a 0x135c2ca81e51f6a) (w 0x1c49e8053003a 0x34028862f229a 0x19203ec5350022 0x212441b8831185a)))) (q (q (q (w 0x144029812d1086 0x42c424840658022 0x3ad42928d2d0a02 0x7426b839d02f2) (w 0xa9c29a862f00a2 0x139460c8a5a8113 0x1f40328089128a 0x4b44a9862f00da)) (q (w 0x340288053003a 0x1c49e85350022 0x1e02c89290026 0x1c02980110389) (w 0x44003802c801b 0x1e00680530a6a 0x11c2ee898d1265 0x36003891b127a))) (q (q (w 0x254a009c0110059 0x24cc48d90a1044a 0x239c0088007008e 0x4a4122804e805b) (w 0x252c0d3838c809f 0x1f1c4bb8d011e1a 0x2d9473a87a1227e 0x246c8508325104a)) (q (w 0x242c0088953000e 0x239c47c819b052a 0x13c48d4051805a 0x44fc6b38566809f) (w 0xfac112893280a7 0x1c48d90a100a2 0x146008895311ce 0xb4028808111a1))))) (q (q (q (q (w 0x4a44fe40138026 0x246c04f913f005b 0xf1408a4051800e 0x239c14a8051154a) (w 0x1c5c5801112a6 0x1c48d90a10c56 0x1212028c0130a7a 0x410c028893d008e)) (q (w 0x246c008853d1252 0x146009890b000e 0x1c02883eb0721 0x13e027894a80b3) (w 0x4402880590109 0xdbc45c4051800e 0x246c473805111a2 0x14a02cc90b000e))) (q (q (w 0x188c8a68aa5052a 0x26441e2893d009e 0x246c49981290ade 0x24a4485805111ce) (w 0x14f482180071716 0x4e00980590022 0x23e402880111a91 0x4e003801307d6)) (q (w 0x17c08e828f0e25 0x196a028c04705de 0xc0446381fd0cc6 0x39d43d387bd132e) (w 0x17b48198325104a 0x11c48d90a112a6 0x45341f588f9052e 0x1c009805111a2)))) (q (q (q (w 0x2e2c02940598022 0x6fc5b888b880a7 0x159c41f87ab00a6 0xa5c028914d00b2) (w 0x246c02383eb11f2 0x14e0098011000e 0x131485082970059 0x246c029913f1266)) (q (w 0x304c0eb402d800e 0x18c44e289971316 0x13e483788051016 0x22e400f806f164a) (w 0x14c49984c52142 0xbbc89f80071236 0x444a990a50026 0x15da02cc90b127a))) (q (q (w 0x14f40508cd30b2a 0x9a449480d900b2 0x246c4a9893d214a 0x14c499890b000e) (w 0x23e4153913f0022 0x16600982ef005a 0x3f0c818827d0249 0xbbc02c83c1074a)) (q (w 0x4c01688f9054e 0x13140948bec805b 0x234489f80531266 0x242c003891b005a) (w 0x14c0278932805b 0x16600880071216 0xb8c0f883371c75 0xa0c1b9405f85de)))))) (q (q (q (q (q (w 0x4c43cd81570692 0x18241e4869f15f2 0x17c0d38a6914d6 0xa6c0c7819d0566) (w 0x75c2ee82930532 0x1cbc08b893d001a 0x202c40789c5132e 0x280403784f9100a)) (q (w 0x254c45c801f0736 0x131400990a11216 0x246c00880531266 0x24a2006c02d000e) (w 0x4a40f28991014e 0x242c003891b0022 0x24f4027800d00a6 0x24cc4858007022e))) (q (q (w 0xb400fc01100a6 0xf140fa404f8026 0x4a44c881cd127a 0x444a9892918f2) (w 0x1c48d90a11216 0x3d0a029c02d00a6 0x255c66982e71c0e 0x36429e80a1198e)) (q (w 0x13c010805900a6 0x36009800d05e2 0x4c00682a700d9 0x360168013003e) (w 0x41e43cb82930aed 0x454a009c9530bba 0xf641e083a90bc2 0xbc42a28013127a)))) (q (q (q (w 0x2e2c00683fb1236 0x4e41c8011000e 0x370427c80b706f1 0x1a441a3879702ea) (w 0x21c734895f1ba6 0x7e39c88090ada 0x239c0488dd305ed 0x1ce400f88b90026)) (q (w 0x1c5c5894b1236 0x2284397889d18f2 0x205471b808309de 0x4449989531136) (w 0x1572009c7e11252 0x20242c384f7020a 0x7e44c88011136 0x861d78585168d))) (q (q (w 0x17ea016d0b91295 0xb41ec83a90bc2 0xfec3f080130ce2 0x13bc41c894b001a) (w 0x254c63c801f102a 0x226c40480211716 0x246c49480111266 0x2a9405c4013800e)) (q (w 0x1c4c37c812c809f 0x2d2c468857f0ba6 0xb449e8629009e 0x3400989870ce2) (w 0x227443688391296 0x13bc1e2889f1062 0x254c63c801f102a 0x226c40480211716))))) (q (q (q (q (w 0x246c49480111266 0x437c1e14013800e 0x1c0088953022e 0x32ec468401f801a) (w 0x122449e8189003e 0x4c34783d50906 0x2054426886d09de 0x254c44d8899113a)) (q (w 0x4e494894b0022 0x238400fc0f50635 0x3d1c1f08171156e 0x439c31485ed009e) (w 0x14bc05c8337054e 0x397c38088e711f2 0x254c0068a9b18a6 0xbda016c0111266))) (q (q (w 0xb2027c8e7227e 0x254c63c89290026 0xef444f40138022 0xea4107402d9136) (w 0x27ec44d8b4709ee 0x22e2029c813102a 0xb42e9854517b2 0x226c00680071236)) (q (w 0x42fa02cc89f1062 0xf72028c3eb00a2 0x34821805107ae 0x11c00889531716) (w 0x4e003801307d6 0x1e5a028c00d1e42 0x1774499889b098a 0x246c49e804702fa)))) (q (q (q (w 0x239c14a8011000e 0x1c4c645405180a2 0x20e402689dc80bf 0x24cc094889b229a) (w 0x11c0be81e500a2 0x252c009805f127a 0x1c48d801112a6 0x50c4734013801a)) (q (w 0x18bc003839f052a 0x902026c00d0026 0x15744ee81370752 0x1f3c4cb8efd0e02) (w 0x201440589ef138a 0x24cc2628953009a 0x440f281291236 0x66c49e8007008e))) (q (q (w 0xfa4178851e809b 0x226c45c89450e02 0x1343cb8d73139e 0x1774006895320ba) (w 0x246c49984c5127a 0x11c00881e50252 0xb4a026c8d1000e 0x1314006804d1b9a)) (q (w 0x794094891b1266 0x13600380470022 0xbbc17282a72065 0xfa419b801112a6) (w 0x1643c98a630106 0x4c317895300a6 0x4a449984c5001a 0x24a4023801103ca))))))) (q (q (q (q (q (q (w 0x146003891b009a 0x2a4c1ea8eb30481 0x35cc4028a95138a 0x246c45c839f00de) (w 0xbc41538e3080bf 0x164473879314c6 0x352447c82f700a6 0x453439583a900be)) (q (w 0x18bc4a9805111a2 0x24f42ee800d0026 0x7940948933098a 0x13449480470022) (w 0xb42023c0071236 0x64499812903ca 0x6600880071236 0x121c54d8cef01f5))) (q (q (w 0x14c0168e5f04de 0x6fc027402d87f6 0x4c023800d09c6 0x6445c801112a6) (w 0x24cc094802c809b 0x24a407188f907d6 0x180c317891b009a 0x254c0098007008e)) (q (w 0x6445c85450022 0x82c5c54013801a 0x11c00680070982 0x7944579042800f) (w 0x11c00680110b2a 0x4486f80128023 0x3400c88b9000e 0x257c04b82ce800f)))) (q (q (q (w 0x363ac85990b3a 0xb32008c43d1bf5 0x24fc0664013807e 0x8e411a85108033) (w 0x12bc2c08b9c805b 0x11e14a82ce807f 0xb2a026c1b11425 0xdd2027c1b70682)) (q (w 0x1462ee8a6b04c6 0xc2029c9711c91 0x140c28383b900f2 0xab40c640598196) (w 0x3abc5fc89e680bf 0x2a4c444886d19de 0x4143a340659102 0x2d7412f81390082))) (q (q (w 0x1e943dd82bb0602 0xc9414b87c70f8a 0x1be2bd831880db 0xb2a03ec16b0375) (w 0x257a040c16b053e 0xa541a840858686 0x7ac2bd83208113 0x14b402c408b854e)) (q (w 0x52c1ae40598196 0x2608c8008811b 0x3664713821b18dd 0x2661f7861e8123) (w 0x2762be85030251 0xaea02cc54100b1 0xa6c38f409f8212 0x196c4708b4c8147))))) (q (q (q (q (w 0xec2052ca830cba 0x8ac18240a788ba 0x39bc1b8876d130e 0x10c00940ab867e) (w 0x23c07a8aa68027 0x331c1758aed01a2 0x334c29883ed1fc2 0x1d6a021c0a1054e)) (q (w 0x17d477a404b8096 0x6047738738811f 0x43c0ae40ad8ba2 0x66c6ec88070572) (w 0xd1c67e80328163 0x379c0af88590692 0x191a05bc22f0ce6 0x129433584350d4a))) (q (q (w 0x220c426885f0e7a 0x2e62ef888b1062 0x17cc32a800f063d 0x2fe153898e8177) (w 0x1ce202fc5f500bd 0x4640cf40c18ed6 0x69c51840c38056 0x2ee36a80ba818f)) (q (w 0x3361c0845905a9 0x86c72782af0cc1 0x16042af40d18bda 0x57c01b40d78a36) (w 0x366003894e806f 0x37618580db8dc2 0x6cc0ff82990e85 0x1fec3a287170bd2)))) (q (q (q (w 0xf4c6ad84b315d6 0xf14246893d159a 0x2fec72485d7010e 0x20c439784b50a32) (w 0x22342c185811526 0x1b845ab88811116 0x24cc265812d193a 0x1a9c45c8929000a)) (q (w 0xcc2043c007129e 0xd5430840e3825a 0x410c4b940ef8436 0x3c6003894f1252) (w 0x34a07ace2f1251 0x1c88540d3800e 0x7e73c801e81ef 0x2618c80090641))) (q (q (w 0x24cc48d81291af9 0x402c00440ff800a 0x88401581468207 0x2347134105949e) (w 0x14015808d8016 0xae1ac8aed054e 0x88418c81190119 0x2bb4527805d0056)) (q (w 0xae1538359000a 0x24190814b1c4d 0xac0ea80098306 0xa9c1ac82eb000a) (w 0x3dc39a86c48057 0x103c713803b0932 0x61c0ea86130bde 0xd64175802b0db2)))))) (q (q (q (q (q (w 0x30bc474402b854e 0xac33e82a706b2 0xd6417580050012 0x30c0054009854e) (w 0x7045278413097a 0x1417580090392 0x1ba004c359054e 0x31f2015ca4f020a)) (q (w 0x1b7c7d288811526 0x165463784e901b2 0x1b6404189331c4e 0x2401581030316) (w 0x26153800506b2 0xae00480f31c4d 0xe4c06c809d0621 0x2841708bd50a46))) (q (q (w 0x389c2ca802b2162 0xd64002808b042e 0x2a015c0090072 0xc6419084bd0232) (w 0xbac106826d03a2 0x1400480350056 0x1c52004c359054e 0x31f4494400b800e)) (q (w 0x14499859518de 0x24f407e88e68057 0x2442828c6e80bb 0x2af401d406f9c4e) (w 0x26dc4d3408b81a2 0x3a843848151093a 0x189c35b8e350e0e 0x14e0298928811b)))) (q (q (q (w 0x18641e280d91266 0x236002810d011a 0xb940ea82ed010d 0xd64153832705d6) (w 0x109c00d80868123 0x17744df83a101a6 0x1ae435b893d05d2 0x7841f980911c6a)) (q (w 0x14c33180d91c4e 0x23406c80051266 0xb1401687388123 0x1cbc38b8e2f08ba) (w 0x5bc1508a931062 0x2204445888d07a6 0x1b74163851112ba 0x24f417484cb0bba))) (q (q (w 0x2444948c9d11ce 0x198c0028933011a 0xb606c8c310202 0x239c49e82950a8d) (w 0x41b423f86e11252 0x3c190833706b2 0x17d42f985ed0caa 0x14499802d0daa)) (q (w 0xc0a016c0d91862 0x4fc86a81cb20d6 0xc840918f8303b2 0x17b432a80bb001e) (w 0x1b4c36a85f50be6 0x1bc06c86630bb6 0xb427386bb1862 0x39c2af400f800e))))) (q (q (q (q (w 0x3e7422c8ae5001a 0x1e7439e82830b02 0x134c1018af90ede 0x67440182b1009e) (w 0x200414a8dd9032a 0x2234397888112ee 0x20dc79985dd0bfa 0x24cc046c6df1106)) (q (w 0x24628782fd000a 0x3c048808b1279 0x198c00286a711ce 0x1bc4cd80d90202) (w 0xb427386b71862 0xb62f6808a801f 0x253c1af8611027d 0x3e1c17c406f800e))) (q (q (w 0x246c0d3807903e6 0x131410f83a1031e 0x200c4bb8f330bfa 0x1b944418881106e) (w 0x1bc4738979053a 0xec4a788f9127a 0x30c433180051266 0x17cc2fa85db001e)) (q (w 0x1c35d86b70caa 0x22e03a80dc80df 0x3ac38690d5066e 0x1532048cf4d0b8a) (w 0x1d6003807900ea 0x435406f80e901b1 0xf8c858852b00ea 0x1c3425083371392)))) (q (q (q (w 0x194c35c806f0b86 0x1b542fa85f30122 0x1be618800f0da6 0x1d64ae84c51235) (w 0x28ec3cb86e10831 0x246c2628d7d1042 0x2aea03cc0070252 0x1e428585070a66)) (q (w 0x24cc86a80df0236 0x176c0078c31000a 0x17cc2fa86d50da6 0x3dd438385950caa) (w 0x2d5c458407980de 0x221c2be83a105d2 0x17447c40918a0e 0x24404ec91b098a))) (q (q (w 0x1e4835852301b2 0x19d433180051266 0x3c36985f50be6 0x1bc38385951eea) (w 0x1bc38483370116 0x3c61885f50be6 0x1ce459c874480df 0x20c439785d715d6)) (q (w 0x2224445888d133a 0x2d5c36e85110b02 0x24f409688b90bba 0x14499833d129e) (w 0x16543318c310202 0xcdc3868c6f04a2 0x375400788f9000e 0x220a03cc007001e)))))))) (q (q (q (q (q (q (q (w 0x10443708361057e 0x3c2477882e10252 0x22e49e80050db2 0x1ee29b807b18e1) (w 0x1449985dd00e9 0x22c1498cdf00f6 0x1d608080a1127a 0xa7452383251955)) (q (w 0x13ac26984d11106 0x239c04e805d0dba 0x14499807511f2 0x1e44a780b50202) (w 0x3c618866300de 0x17747c2405d800e 0x23e4494893d0996 0x24cc007805d129e))) (q (q (w 0x26ca02ec007000a 0x1adc157828919ce 0x19dc007805d04b6 0x384c377400f800a) (w 0x36202ec0070bda 0x2a94313806f8dce 0x174673802f1eba 0x2d842f6865b000a)) (q (w 0x6430c402f801e 0x3d74470801e8033 0x316405983e120da 0x17b4002828b0c4a) (w 0xbc727808f16c2 0x304073401f801e 0x332c2c1813519ee 0x156c2b18e430056)))) (q (q (q (w 0x20043c38a931062 0x220c44488811116 0x242c46886dd0996 0x144998929193a) (w 0x389c0d382fd085e 0x17b400c862703a6 0x35b46148e4f011e 0xbc0078b61003e)) (q (w 0x30a200cc007129e 0x33140168e27050a 0x393c00c899b18de 0x3c002802f011e) (w 0x234402688e68033 0x112c85880d9127a 0xa44041803b0942 0x1c3419b82e11b16))) (q (q (w 0x7e003863d18de 0x3cec1ff853b01b9 0xae637870d066e 0x3fcc19b840301b9) (w 0x28406e402d8e1a 0x23c015802d005f 0x3c35e863d003e 0x1c3419b87070032)) (q (w 0xba00fc00718de 0x12540fd402d866e 0xb8418686590426 0x14c2017c00f0da6) (w 0x1c347f9802f005a 0xac68586c4805b 0xb841098659051a 0x272414883090da6))))) (q (q (q (q (w 0x1c34007802d06c6 0x7b200fc01f18de 0xcdc00c801f1c4e 0x7e0038c6f0e1a) (w 0x1974362823b03f5 0xf8c24d84970c7a 0xae0038019001e 0x7c015906d2111)) (q (w 0x1c00c8c6f0e1a 0x362c83580dc803f 0x3f4c36287050c7a 0x431c2f9845108d2) (w 0xcdc1ad906504d6 0x278410c8019000a 0x7c01c800f006a 0x86c052402b800e))) (q (q (w 0x7c01c802b00de 0x31ba00fc00f000a 0xae00f8e2701de 0x81c12b816101c9) (w 0x1c5c3c8879d0ea2 0x131426981950406 0xac43978f9115b6 0x20dc52387bb1006)) (q (w 0x268c36f8883111a 0x24f414b83250bba 0x76c002893311f2 0x7c00c86a70c82) (w 0x584655402d81b2 0x80c3ce825702be 0x131414a8a11032a 0x2b94073402f89a6)))) (q (q (q (w 0x1e74006828301ae 0x6541018af90ede 0x3e7422d84650bfe 0xcbc046822f0b02) (w 0x3e44269804f005e 0x200c15889770e5e 0x223441b8a471002 0xa5436f88831102)) (q (w 0x1a9c49e88e70bba 0x6400289330c82 0x36400f81db0a1e 0x36016802b05fa) (w 0x8ba00fca351041 0x33e43e0813b0472 0x17741e9895d0092 0x160c2c08e491c5e))) (q (q (w 0x1e1c441883711a2 0x22343978889133a 0x220454985a90996 0x2d44473402b8dba) (w 0x327404388b90dba 0xb600289330996 0x3d201ac9bf00a5 0x164409080d50106)) (q (w 0x24cc28385090772 0x1362a0801b000a 0xee422884952145 0x13e36983970cb2) (w 0x14e2288f5d0485 0x18cc029846b0859 0x17d403b804c80a7 0x150402780530cb2)))))) (q (q (q (q (q (w 0x3c01a86330036 0x24cc00c800d127a 0x1b744408a93000a 0x24a2026c007129e) (w 0x3402680d9005a 0x19040158928809b 0x332027c0051266 0x156c2ae85ff02be)) (q (w 0x45342e985dd0996 0xf40278929193a 0x12fc41882fd011e 0x220c44588371002) (w 0x1449986410dba 0x1a9c49e804d129e 0x1c0068019001e 0x132c00f855a807b))) (q (q (w 0x144998929193a 0xb43198184803f 0x1a9c49e80350056 0x7c00289291266) (w 0x1964217839501b2 0x190401e85f312b6 0x3e00c800d001e 0x272c67b83d319f1)) (q (w 0x49c72485a90042 0x24f448d80ff11a2 0x2a4c4188929193a 0x27ec4008787133a) (w 0x2224440888b106e 0x1449986dd1106 0x33a00fc007129e 0xb436e86330036)))) (q (q (q (w 0x24a449e891b006a 0x253c00281291266 0x64006800f003e 0x9bc3a24005800e) (w 0x1c31f400d9db2 0x660038710801f 0x105a00dc00705f5 0x42c41754007800e)) (q (w 0x8600c86c0803f 0x3f0c36a8fd919bd 0x15cc499402b8392 0xbb4050802a805b) (w 0xd61bf83f48057 0x24ca01ec40901b1 0x137c499404d89b2 0x14e2238932809f))) (q (q (w 0x24ca02ec44f1265 0x113449940758b72 0x1e62de893280ef 0x24ca03dc0f91265) (w 0x15d449940838b1e 0x22e2a785c8810f 0x262047c29904e1 0xda048c6270392)) (q (w 0x26625885d71996 0x16742cc85831311 0x34ec7078a870bb2 0x8cc65d84050802) (w 0x27625886b304f6 0x176476e85831cd1 0x58469d90488143 0x1d2439b80a1006e))))) (q (q (q (q (w 0x2741e680990b3a 0x32ec35786b304f6 0x387c80240378962 0x57458b409d8bca) (w 0x2b2052c7450143 0x29c79986710d52 0x1a2c26a87450fb2 0x56c05240a78d1a)) (q (w 0x12c454380990302 0x28608580a08133 0x24a406c83d11235 0xf601e88b8814b) (w 0x1d603c80750075 0x2b676c8a3312bd 0x364f78a2b0019 0x16542e884a30041))) (q (q (w 0x239c00488f88043 0x39ec67782a88167 0x132c72f826f090e 0x1ed40298030816b) (w 0x1a6421d40318cb2 0xb2029c64f0c92 0xed40d5402d80ee 0x2161a0808480ef)) (q (w 0x3afa05dc59d12bd 0x1a2c4f140c1827a 0x10ac14140c38bba 0x80c04081a90cd6) (w 0x25dc44188370172 0x175a040c2551102 0x22a05cc4a70b32 0x20451740398072)))) (q (q (q (w 0x1cbc4bb83791bce 0x220c41b8db7111a 0x177c44082950e62 0xc1c281068103) (w 0x17602e80768007 0x22c858801d1f2d 0x3f5c0548b3115ae 0x276c5ca83e719ba)) (q (w 0x57c2c18aac803b 0x3363378b1280ef 0x2a22067c32f02b9 0x20dc05380c102b6) (w 0x1cbc44588311106 0x2a4c28a83d3111a 0x2692053c6e11102 0x160c6ed40c1832a))) (q (q (w 0x160c4c380ba81a3 0x35657985d90bae 0x352022c15f0089 0x1a3425880cd0186) (w 0x33b201bc5dd006e 0x5b45ab87210eae 0x134c2ac80e10aae 0x2b6c15d8b5d0602)) (q (w 0x291c3dd82b11006 0x28a061c325052e 0xcac04f40a38532 0x13141ed409f852e) (w 0x39a40ae86b0819b 0x200c24789c281ab 0x388206ec83713f6 0x2c41ba816b019e))))))) (q (q (q (q (q (q (w 0x220c52388370e8a 0x5cc0dc40b18dbe 0xde476d8376819f 0x3861f38c2881bf) (w 0x25dc23e83511d45 0x161c85d40e593de 0x36dc39c40e7898a 0xc946bb8ada81d3)) (q (w 0x114c03340eb852e 0x27ec2208ed91bc6 0x19e41b8a47088a 0x3a2077cf132185) (w 0x1e7c06f40e99606 0x25206fc03315e6 0x1fc02485d702c2 0x408a024ced91006))) (q (q (w 0xa6c6e084f9056a 0x177c229834d1006 0x20dc0748db713f6 0x16942d380de80ff) (w 0x25745bb895e812b 0x27bc4418efd08a6 0x37e2ee86e11102 0x327c051819d0a2d)) (q (w 0xeb422980df0e92 0x22244ce8883106e 0x1774370888113de 0x177407240df81de) (w 0xd1444188811006 0x2ee2cc80ba81cb 0x1554773808f01ad 0x1fa047c5510aae)))) (q (q (q (w 0xb62074c9fb01ce 0x25c02340f3834e 0x174a023c75912be 0x2be4023859d00aa) (w 0x1563168c20808f 0xea02ec04d00b9 0xb6016808700f6 0x66c463845d1801)) (q (w 0x27bc1a981c28077 0x1d401640878986 0x12c41d8402d809e 0x1c5c39e87d701a2) (w 0xfc6fa84d30406 0x23c023403f8bd6 0x17ac6fa84cb09a6 0x177c4008a47052a))) (q (q (w 0x199459781951b6e 0x35a023c0c5106e 0x2be465e84390176 0x2912027c4d109a6) (w 0x1fa047c5a50d32 0xec4060407fa186 0xa439c87dd0e2e 0x27ec03f89448053)) (q (w 0x138c36786e11106 0x5c118806880ff 0x1c42f08c871ba6 0x13b45b884290862) (w 0x453422988070572 0x22243c389fb11a2 0x5e3708883148e 0x121c1c480c901f5))))) (q (q (q (q (w 0x3644401808706d2 0x24a43c980a504de 0x27bc44190431716 0x254c37088811526) (w 0x21e14b88f880e3 0x1e4c13783690091 0x2a4c4f790431252 0xa54643807f12a6)) (q (w 0xfec35386cd0d9e 0x20c444189fb1102 0x22e2024c6e11116 0x1c40ed809b19d2) (w 0x27ec1fd8049002e 0x222c3b38883148e 0x37a00bc6030dc2 0x254c49e8eb11db2))) (q (q (w 0x27bc4418a4713f6 0x5e00b86e11102 0xa54043800911cd 0x14262913f1006) (w 0x1b8444180170af2 0x378403440179236 0x321c06e86cd0bc2 0x3bc229801500b6)) (q (w 0x27ec41b890b2142 0x22243f68883148e 0x36448d80170dc2 0x1dbc3fa8010802b) (w 0x2f6c6cd871f0652 0x283c2558f650752 0x3a4066840d1936 0x13142bf8acb01ce)))) (q (q (q (w 0x200452389fb106e 0x19c4a9401188a6 0x220c4a580110af2 0x222c418888113de) (w 0x36448d801501b6 0xf2c13286a08023 0x132c7198e5f090e 0xb0200aca9313de)) (q (w 0x13f200bc1110226 0x8bc39c869b086e 0x3a14003404988fa 0x69c02f85ed1852) (w 0x390c0d28945066e 0x198c114866d0472 0x10438f400791a2 0x17846fd85610ede))) (q (q (w 0x17fc74386cb0bc6 0x94232846708b6 0x8e400383e88083 0x57c00b8a56800f) (w 0x1cbc02080070092 0x20043c389ef1062 0x223417e8837148e 0x220c44488811116)) (q (w 0x1068a686df00de 0x242c2d584e31251 0x118c22c83ab0ab6 0xfbc619808a8093) (w 0x24a47d28043143e 0x18c60088b9002a 0x1cf415387170fb6 0x3946f088e70e72)))))) (q (q (q (q (q (w 0xc8c087804900de 0x20dc52388011de6 0x17844418881100e 0x1b3489f85df0bc6) (w 0x34c36f86010d96 0x13ac4a588d1229a 0x254c02086030022 0xe00180b4802b)) (q (w 0x123417583c508f1 0x40cc1f482a70392 0x132c2d58e33066e 0x7a020ca9313de) (w 0xa9c0e483bf0126 0x286447388f9066e 0x24a43138ec91656 0x252c44089ef0082))) (q (q (w 0x564a980150dbe 0x12e200fca2b0d41 0x276c21080210afa 0x18942998a5f172a) (w 0xf9c70b80748043 0x14a020c627172a 0x257c3c787f3040a 0x23c0ca83a30756)) (q (w 0x25142fe85fb1b6e 0x24445e04043a27e 0xf405e806b034e 0x4534468801b1172) (w 0x164096401b9216 0x39642eb89b90afa 0x1b0c2518735050e 0x1f5a024c6250d82)))) (q (q (q (w 0x34c01d86cb001a 0x13ac1fd80490cc6 0x298c19b88d10022 0x5c230400d93de) (w 0x291c41b808f1a2a 0x3b6444588311106 0x22044f7826f0dfa 0x119c64c40178dbe)) (q (w 0x1c00b86a1016e 0x1e1c8a688d10c06 0x3b64446872f1112 0x242c4f7826f0dfa) (w 0x410c07682a7001a 0x20dc44588311252 0x23e436f88811106 0x7a006c0191a92))) (q (q (w 0x3406986cb0bbe 0x24a482186fd04de 0x22044f78ed90c06 0x1654669400d8dbe) (w 0x234400d80170a6e 0x3b644418837229a 0x5e36f888113de 0x393c01880830059)) (q (w 0xa9c00b401b8bda 0x2b46f3871a802f 0xfa453c80890026 0x2514335801711ce) (w 0x844858e3f0036 0x440268663000e 0x352447c914d11a2 0x1e1c4418a47106e))))) (q (q (q (q (w 0x22044bb89ef1112 0x2234397888b1062 0x20c28540078dbe 0xaf400d80611862) (w 0x231c366913f0742 0x291c006800701a6 0x23e436f8883106e 0x4402688d1229a)) (q (w 0x1e4a580151a92 0x9c5788d030155 0x11243cc82830046 0x131c099837704b2) (w 0x2eb46298a3300da 0x40cc14b83251416 0xbb4071400d91f2 0x1a6434d8bff0ff6))) (q (q (w 0x3b6453186fd066e 0xa9c4f78831128a 0x3b4440888b051e 0x10449490430dc2) (w 0x3d5c527401387f6 0xbac049848d05da 0xa3c15384a917fe 0x298c07683370392)) (q (w 0x5e31389292086 0x1e41ab814102a5 0x6e153807b0152 0x6c048812b0d85) (w 0x25200dc6270392 0x239c1f48a9b0112 0x76c331866b0036 0x10c1a384568037)))) (q (q (q (w 0xbf44a28db70036 0x213441b81db001a 0x223439789771106 0x1b7444089ef1db2) (w 0xa2406388e68037 0x25dc00b801b051e 0x242c36e888113de 0x4400680190026)) (q (w 0x1c31381db002a 0xfa2003c9531296 0xc724400d89ea 0xe50c859b0996) (w 0x740a78039134d 0xc4948b9513b6 0x4e065860307f6 0x4c00ac0991215))) (q (q (w 0x166c6a490bf21ce 0xa009c5ed1002 0x15447389291552 0x17b430183fb09ea) (w 0x20c44a28013002a 0x200443689ef1526 0x220444591470d22 0x13c42cd88831112)) (q (w 0x1a9c00886df181a 0x40cc0754003800e 0x4f40bf401391f2 0x358412e848b146e) (w 0x41642708057167e 0x43c200ac6a7128a 0x54008804d00ba 0x20dc426888113de))))))))) (q (q (q (q (q (q (w 0x42fc00186df1106 0x30d46234017800e 0x6648588d1007a 0x2bcc1bd832f1311) (w 0x12b414084451db2 0x106c13c8619078a 0x234400b890b001e 0x1fb44368a470d4e)) (q (w 0x17b4446872f1112 0x220c41b884d002a 0x22044f78de30006 0x298a00bc0070dbe) (w 0x17b402a8929001a 0x1bfc355807c801b 0xfa414a8ddd0142 0x1e5400980bf11ce))) (q (q (w 0x3b6401987450efa 0x76c006890b0882 0x543208de3002e 0x21b44f789770e5e) (w 0x20dc52387bb109a 0x220c4448881111a 0x13400386030dbe 0xe4a980110006)) (q (w 0xec410181a913a9 0x29e42f5873119da 0x1b9c00488e7052a 0x1c8c39e87570fb6) (w 0x19ac2bc801109d6 0x22044a280d30cda 0x220c41b85ff148e 0x44fc8a688d10dbe)))) (q (q (q (w 0x2372003c94b000a 0xcbc508400d8656 0x3447c800911ce 0x14468914d000e) (w 0x239a003c0031296 0x132c0178929187a 0xa5c57183250bd6 0x251433681db0af2)) (q (w 0x291c440894b000a 0x1b7c446872f1106 0x20405c8084801b 0x39542ff80450762) (w 0x1d5c3ed8203032a 0xcbc391873d130e 0xa542f58803005e 0x3447c800911ce))) (q (q (w 0x20dc52388310e5e 0x1b7c441888b111a 0x76c2bc86fb0c06 0x144a2866d0cd6) (w 0x95a006c4eb1296 0xeac192873d013e 0x24a43ce85711216 0x15e457184cb0406)) (q (w 0xeac485401383b6 0x24a419785710e7a 0x200c2658203005e 0x2447382950bd6) (w 0x36dc0ca801311f2 0x291c39785fb0bfa 0x220c440888d106e 0x144a285790dbe))))) (q (q (q (q (w 0x3600681db1296 0x200c57182950165 0x1a009c8831102 0x252c002913f001a) (w 0x239a003c0030022 0x69c0e480f70a92 0x325438b400d9852 0x160c67b815d1ba6)) (q (w 0x39246c8855b0ac6 0x20dc49484cb0b2e 0x38400740159002 0x5461e80af0c36) (w 0x198c5b0865b085e 0x17b48a686a70af2 0x20dc4688ba9128a 0x18641fd800e802b))) (q (q (w 0x19422e83c5006a 0x180c49485971c92 0x20c44408a930d4e 0x3cc07040179116) (w 0x3e1c00c401b93b6 0x30f4473801b001e 0xe844038061002e 0x34c46386cb0d9a)) (q (w 0x2ea44a285ed002a 0x4427588d1229a 0x1fb435380030af2 0x220454989771112) (w 0x1c36f8883106e 0xac02388e6801f 0x132c01f89291172 0x4c6db81950d9e)))) (q (q (q (w 0x44fc4a290590bfa 0x20dc353857920de 0x20c444089771106 0x422a00ac6df1116) (w 0xf1400640178016 0x1a9c2bc89291c92 0x1b7c4408a9312ee 0x13ac0078015002e)) (q (w 0x1c35380030022 0x1e101879c8007 0x27042ff810f2075 0x65472a8de10572) (w 0x36ba006c5dd0532 0x254c49480f1090e 0x17744018d910536 0x116c1e2874a801f))) (q (q (w 0x239c211830f143e 0x200c14a829b0146 0x14200ac987106e 0x2b9a00bc8e71a62) (w 0x5c1a286ff0096 0x543678ced100e 0x25dc445888309d6 0xeb44af87530e92)) (q (w 0x22244ce8eef0bba 0x143c36f888113de 0x1cc72a40159172 0x3b9c7ce80150002) (w 0x291c41b84eb130e 0x3b644af87531106 0x267477785dd075a 0x1b7c44089ef1112)))))) (q (q (q (q (w 0xa6c6a28ede8003 0x6747c88e4d1de6 0x20dc2758001065a 0x22343978883148e) (w 0xeb476c895f0ea6 0x22244ce8eef0bba 0x636f888113de 0x19cc051837f1639)) (q (w 0x66c5bd89dd0572 0x94197815f04ae 0x220c52388370046 0x20643a4888d0e5e) (w 0x3b643a2879912be 0x267477785dd075a 0x1b7c44089ef1112 0x133c0068af8802b))) (q (q (w 0x24a400790b3099a 0x3b644af80150002 0x220c52388370d4e 0x3bbc2ee83ad1526) (w 0x22044f78889133a 0x24f400889530dbe 0x2f4c45c40018006 0x2c41978cd5019e)) (q (w 0x165482183e9068a 0x24b437f860901aa 0x1dec83c894b148a 0x3bbc76c87450e92) (w 0x254c00885dd075a 0x27bc444899d10da 0x1b7c446872f1102 0x6001893d0002)))) (q (q (q (w 0x13c10188c903d1 0xc9456d809d032a 0x2d7c3228742801b 0x1cf41018195036a) (w 0x24473808d0cd6 0x2204353800d11f2 0x26744268801148e 0x36dc446872f1112)) (q (w 0x1b3c4418837128a 0x177400280130996 0xa0a004c5790dbe 0xdec0cd8195000e) (w 0xcbc0af809d0572 0x4c6db86cf0012 0x291c4ce872f128a 0x220c444888d106e))) (q (q (w 0x1a9c2ee85790dbe 0x30a002c001000a 0x3dd427388f90aca 0xa2003c57909d6) (w 0x200c053829b125a 0x3924265859707a6 0xdc003892900ee 0x20c44a590b90016)) (q (w 0x21b43f6899d1526 0x2224440888b106e 0x177400286df1106 0x42bc801109d6) (w 0x6c8003127a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  intro h26 h28 h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h90 h114 h119 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2226271 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,(R (R Z1820 u44 44) u52 52),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z3858,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u32 Z1181 32),(R u7 Z1962 7),Z2807⟩,⟨⟨Z633,Z4104,Z633,Z633⟩,(R Z1450 u61 61),Z2161,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),(R u1 Z1647 1),(R u48 Z2331 48),Z3508⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3737,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),Z1841,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z510,Z3886,Z510,Z510⟩,(R u57 Z1232 57),(R Z2005 u119 119),Z2829⟩,⟨⟨(R u70 Z674 70),Z4126,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2201,Z3323⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1693,(R u48 Z2388 48),Z3563⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3784,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1880,Z2700⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4036,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2064,(R Z2906 u119 119)⟩,⟨⟨(R u71 Z717 71),Z4158,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1539 32),Z2264,Z3378⟩,⟨Z926,(R (R Z1744 u66 66) u114 114),Z2424,Z3613⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,(R u7 Z1127 7),(R u6 Z1921 6),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z590,Z4072,Z590,Z590⟩,Z1365,(R u121 Z2104 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1579,(R Z2301 u61 61),Z3433⟩,⟨(R (R Z976 u28 28) u52 52),Z1775,(R u57 (R u50 Z2496 50) 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1028 u5 5),Z1826,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z480,Z3862,Z480,Z480⟩,Z1196,(R u7 Z1971 7),Z2811⟩,⟨⟨(R u6 Z644 6),Z4110,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R Z2167 u122 122),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u65 Z835 65),(R u1 Z1656 1),(R u48 Z2340 48),Z3514⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3758,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1057,Z1849,Z2681⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,(R u121 Z1257 121),(R u48 Z2019 48),Z2862⟩,⟨⟨Z682,(R (R Z4130 u62 62) u126 126),Z682,Z682⟩,(R u26 Z1486 26),(R Z2217 u123 123),Z3333⟩,⟨Z900,(R u50 Z1701 50),Z2393,Z3569⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3791,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),Z1889,(R Z2722 u61 61)⟩,⟨⟨Z562,Z4042,Z562,Z562⟩,(R Z1343 u28 28),(R u57 Z2074 57),(R Z2910 u119 119)⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1544 32),(R Z2271 u112 112),Z3385⟩,⟨Z933,Z1749,(R Z2432 u112 112),Z3617⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3827,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2757⟩,⟨⟨(R Z602 u5 5),Z4076,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),Z2112,Z3095⟩,⟨Z792,(R Z1584 u96 96),Z2306,Z3439⟩,⟨Z986,Z1783,(R u57 Z2503 57),Z3653⟩⟩⟩,⟨⟨⟨⟨Z141,Z3716,Z141,Z141⟩,Z1035,Z1831,Z2623⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,(R (R Z1214 u72 72) u96 96),(R u7 Z1977 7),Z2815⟩,⟨⟨(R u6 Z651 6),Z4114,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2181,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨(R u26 Z847 26),(R u65 Z1673 65),(R (R Z2379 u112 112) u126 126),Z3521⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3762,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1071 6),Z1854,Z2691⟩,⟨⟨(R Z525 u67 67),Z4026,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1263 u90 90),(R u48 Z2028 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4137,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R (R Z1529 u90 90) u96 96) u126 126),(R Z2222 u123 123),Z3341⟩,⟨Z907,(R Z1715 u2 2),Z2398,Z3575⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z569,(R (R Z4046 u62 62) u126 126),Z569,Z569⟩,(R (R Z1347 u28 28) u59 59),(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2277,Z3412⟩,⟨Z942,Z1757,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3625⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3831,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1153 71),(R u70 Z1944 70),(R u50 Z2766 50)⟩,⟨⟨Z613,Z4084,Z613,Z613⟩,Z1411,Z2126,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u1 Z804 1),(R u32 Z1601 32),Z2317,Z3446⟩,⟨Z998,(R Z1794 u67 67),(R u121 Z2529 121),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3722,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1043,Z1836,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,(R u57 (R u26 Z1225 26) 57),(R u71 Z1993 71),Z2820⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨(R u50 Z858 50),(R u65 Z1682 65),(R u48 Z2384 48),Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3778,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),Z1869,(R Z2695 u114 114)⟩,⟨⟨Z529,(R (R Z4030 u62 62) u126 126),Z529,Z529⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),Z2049,Z2899⟩,⟨⟨(R u7 Z701 7),Z4154,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1535 32),Z2257,Z3372⟩,⟨(R Z919 u3 3),Z1730,Z2419,Z3589⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3816,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1120 7),(R u6 Z1912 6),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,Z1353,(R u121 Z2096 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u48 Z746 48),Z1573,Z2289,Z3424⟩,⟨(R Z950 u67 67),(R Z1769 u3 3),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3633⟩⟩,⟨⟨⟨Z454,Z3839,Z454,Z454⟩,Z1170,(R u70 Z1950 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z622,(R (R Z4088 u62 62) u126 126),Z622,Z622⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2141 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨Z814,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2327 u125 125),Z3500⟩,⟨Z1002,(R Z1798 u67 67),(R u50 Z2560 50),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3706,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,(R (R Z1823 u44 44) u52 52),Z2594⟩,⟨⟨Z474,Z3859,Z474,Z474⟩,(R Z1186 u8 8),(R u7 Z1965 7),Z2808⟩,⟨⟨(R u6 Z635 6),Z4107,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),(R Z2164 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z830 65),(R u1 Z1649 1),(R u48 Z2333 48),Z3509⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3739,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1054 u69 69),Z1846,Z2678⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R u57 Z1234 57),Z2011,Z2830⟩,⟨⟨(R u70 Z676 70),Z4127,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2203,Z3327⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u50 Z1696 50),(R u48 Z2389 48),Z3564⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3786,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1881,Z2703⟩,⟨⟨Z556,Z4037,Z556,Z556⟩,Z1322,(R u57 Z2067 57),(R Z2907 u119 119)⟩,⟨⟨(R u71 Z720 71),Z4159,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1540 32),Z2265,Z3380⟩,⟨Z928,(R (R Z1745 u66 66) u114 114),Z2425,Z3614⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3824,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2753⟩,⟨⟨Z596,Z4073,Z596,Z596⟩,(R Z1370 u123 123),(R u121 Z2106 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1581 u96 96),(R Z2302 u61 61),Z3434⟩,⟨(R (R Z977 u28 28) u52 52),Z1777,(R u57 (R u50 Z2497 50) 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,Z1828,(R Z2617 u52 52)⟩,⟨⟨Z481,Z3863,Z481,Z481⟩,Z1202,(R u7 Z1973 7),Z2812⟩,⟨⟨(R u6 Z647 6),(R (R Z4111 u62 62) u126 126),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,(R Z2168 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z837 65),(R u1 Z1659 1),(R u48 Z2342 48),Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3759,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),Z1850,Z2682⟩,⟨⟨(R Z521 u67 67),Z4021,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1258 121),(R u48 Z2022 48),Z2863⟩,⟨⟨Z686,Z4131,Z686,Z686⟩,(R u26 Z1487 26),(R Z2219 u123 123),Z3335⟩,⟨Z902,(R u50 Z1705 50),Z2394,Z3570⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3792,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),Z1890,Z2723⟩,⟨⟨Z563,Z4043,Z563,Z563⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z727 71),(R (R Z4163 u62 62) u126 126),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,(R Z2274 u112 112),Z3386⟩,⟨Z935,Z1751,(R Z2433 u112 112),Z3618⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3828,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R u50 Z2759 50)⟩,⟨⟨Z607,Z4078,Z607,Z607⟩,(R Z1374 u123 123),Z2117,Z3096⟩,⟨(R u1 Z795 1),(R Z1585 u96 96),Z2307,Z3441⟩,⟨Z987,Z1784,(R u57 Z2505 57),Z3654⟩⟩⟩,⟨⟨⟨⟨Z161,Z3718,Z161,Z161⟩,Z1037,Z1832,Z2624⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,Z1216,(R u7 Z1978 7),Z2817⟩,⟨⟨(R u6 Z653 6),Z4117,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,Z2183,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨(R u50 Z849 50),(R u65 Z1676 65),(R (R Z2381 u112 112) u126 126),Z3522⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3763,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1073 6),Z1858,Z2692⟩,⟨⟨(R Z526 u67 67),Z4027,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u26 Z1274 26),(R Z2034 u8 8),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),(R (R Z4138 u62 62) u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2251,Z3351⟩,⟨Z911,Z1720,Z2399,Z3577⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3810,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2732⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,(R Z1348 u59 59),(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨Z735,(R (R Z4167 u62 62) u126 126),Z735,Z735⟩,Z1553,Z2278,Z3413⟩,⟨(R Z945 u67 67),Z1760,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3627⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3833,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1158 u119 119),(R u70 Z1946 70),(R Z2777 u62 62)⟩,⟨⟨Z616,Z4085,Z616,Z616⟩,Z1421,Z2135,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u1 Z806 1),(R u32 (R Z1608 u28 28) 32),(R Z2323 u125 125),Z3477⟩,⟨Z999,(R Z1795 u67 67),(R u121 Z2531 121),Z3663⟩⟩⟩,⟨⟨⟨⟨Z187,Z3724,Z187,Z187⟩,Z1045,Z1837,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,(R u57 (R u26 Z1226 26) 57),(R u71 Z1997 71),Z2821⟩,⟨⟨(R u70 Z668 70),(R (R Z4121 u62 62) u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨(R u50 (R u26 Z860 26) 50),(R u65 Z1684 65),(R u48 Z2385 48),Z3546⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3780,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1086 70),(R Z1874 u5 5),(R Z2696 u114 114)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4031,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R Z2059 u72 72) u112 112),Z2900⟩,⟨⟨(R u7 Z703 7),Z4155,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1536 32),Z2258,Z3373⟩,⟨(R Z921 u3 3),(R Z1741 u66 66),Z2420,Z3591⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3817,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1122 7),(R u6 Z1915 6),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z578,Z4067,Z578,Z578⟩,Z1354,(R u121 Z2098 121),Z3052⟩,⟨(R u48 (R u32 Z749 32) 48),Z1575,(R Z2297 u61 61),Z3425⟩,⟨Z951,(R Z1772 u3 3),Z2488,Z3635⟩⟩,⟨⟨⟨Z460,Z3840,Z460,Z460⟩,(R u32 Z1172 32),(R u70 Z1951 70),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z625,Z4089,Z625,Z625⟩,(R (R Z1427 u90 90) u96 96),(R (R Z2143 u44 44) u58 58),Z3211⟩,⟨(R u65 Z821 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2328 u125 125),Z3501⟩,⟨Z1003,Z1799,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨Z477,Z3860,Z477,Z477⟩,Z1190,(R u7 Z1967 7),Z2809⟩,⟨⟨(R u6 Z638 6),Z4108,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2165,Z3247⟩,⟨(R u65 Z832 65),(R u1 Z1653 1),Z2334,Z3510⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3756,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1055 u69 69),Z1847,Z2679⟩,⟨⟨Z513,Z4017,Z513,Z513⟩,(R u57 Z1235 57),(R u48 Z2013 48),Z2831⟩,⟨⟨(R u70 Z677 70),Z4128,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u26 Z1482 26) 32),Z2205,Z3328⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1698,(R u48 Z2390 48),Z3566⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3787,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),Z1883,Z2704⟩,⟨⟨Z557,Z4038,Z557,Z557⟩,Z1334,(R u57 Z2070 57),(R Z2908 u119 119)⟩,⟨⟨(R u71 Z721 71),(R (R Z4160 u62 62) u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1541 32),Z2269,Z3382⟩,⟨Z929,Z1746,Z2427,Z3615⟩⟩,⟨⟨⟨Z425,Z3825,Z425,Z425⟩,(R u7 Z1130 7),(R u6 Z1924 6),(R u50 Z2754 50)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,(R Z1371 u123 123),(R u121 Z2107 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1582 u96 96),Z2303,Z3436⟩,⟨Z981,Z1778,(R u57 Z2499 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1829,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z484,Z3864,Z484,Z484⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1974 7),Z2813⟩,⟨⟨(R u6 Z648 6),Z4112,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R Z2169 u122 122),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z840,Z1661,Z2360,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3760,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1851,Z2683⟩,⟨⟨(R Z522 u67 67),Z4022,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1260 121),Z2023,Z2869⟩,⟨⟨(R u7 Z688 7),Z4134,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1492 26) 32),(R Z2220 u123 123),Z3337⟩,⟨Z903,(R u50 Z1707 50),Z2395,Z3572⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3803,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1103 70),Z1892,(R Z2724 u61 61)⟩,⟨⟨Z567,Z4044,Z567,Z567⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z4164,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,(R Z2275 u112 112),Z3388⟩,⟨Z937,Z1752,(R u48 Z2439 48),Z3619⟩⟩,⟨⟨⟨Z434,Z3829,Z434,Z434⟩,(R u71 Z1148 71),(R u70 Z1940 70),(R u50 Z2760 50)⟩,⟨⟨Z610,Z4079,Z610,Z610⟩,Z1409,Z2122,Z3097⟩,⟨(R u1 Z798 1),(R u32 Z1589 32),Z2311,Z3443⟩,⟨Z992,Z1786,(R u121 Z2525 121),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3719,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1039,Z1833,Z2630⟩,⟨⟨(R Z495 u3 3),Z3880,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 (R u26 Z1220 26) 57),(R u71 Z1988 71),Z2818⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,(R (R Z2191 u44 44) u59 59),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R u50 (R u26 Z854 26) 50),(R u65 Z1679 65),Z2382,Z3524⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3775,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1074 6),Z1860,Z2693⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,(R u26 Z1277 26),Z2040,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4139,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2252,Z3352⟩,⟨Z913,Z1721,Z2401,Z3578⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3811,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),Z1905,Z2733⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1350,Z2086,(R u121 Z2943 121)⟩,⟨Z739,Z1571,Z2281,Z3415⟩,⟨(R Z947 u67 67),Z1763,(R (R u48 Z2459 48) u64 64),Z3629⟩⟩,⟨⟨⟨Z448,Z3835,Z448,Z448⟩,Z1163,(R u70 Z1947 70),Z2782⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,(R (R Z1422 u90 90) u96 96),(R (R Z2138 u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u1 Z809 1),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2325 u125 125),Z3479⟩,⟨Z1000,(R Z1796 u67 67),(R u121 Z2532 121),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3733,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1048,Z1838,(R Z2644 u123 123)⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,(R u57 Z1229 57),(R u71 Z1999 71),Z2823⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),Z3320⟩,⟨(R u50 (R u26 Z863 26) 50),(R u65 Z1685 65),(R u48 Z2386 48),Z3547⟩⟩,⟨⟨⟨Z368,Z3782,Z368,Z368⟩,(R u70 Z1089 70),(R Z1875 u5 5),(R Z2697 u114 114)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4033,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R Z2061 u72 72) u112 112),Z2902⟩,⟨⟨(R u7 Z706 7),(R (R Z4156 u62 62) u126 126),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1537 32),Z2259,Z3375⟩,⟨(R Z923 u3 3),(R (R Z1742 u66 66) u114 114),Z2421,Z3593⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3820,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1124 7),(R u6 Z1918 6),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,Z1356,(R u121 Z2100 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u48 Z752 48),Z1576,(R Z2299 u61 61),Z3427⟩,⟨(R (R Z973 u28 28) u52 52),Z1773,(R u57 (R u50 Z2490 50) 57),Z3641⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3841,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u32 Z1174 32),Z1952,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z627 u69 69),Z4102,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2154,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z824 65),Z1640,Z2329,Z3505⟩,⟨Z1004,Z1800,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3708,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1027 u5 5),(R (R Z1825 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,Z1193,(R u7 Z1968 7),Z2810⟩,⟨⟨(R u6 Z642 6),Z4109,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),(R Z2166 u122 122),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u65 Z834 65),(R u1 Z1655 1),Z2336,Z3512⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3757,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1056 u69 69),Z1848,Z2680⟩,⟨⟨Z516,Z4018,Z516,Z516⟩,(R u121 Z1255 121),(R u48 Z2016 48),Z2859⟩,⟨⟨(R u70 Z679 70),Z4129,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1483 32),Z2214,Z3331⟩,⟨Z898,(R u50 Z1699 50),(R u48 Z2392 48),Z3568⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3789,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),Z1886,(R Z2721 u61 61)⟩,⟨⟨Z561,Z4039,Z561,Z561⟩,Z1336,(R u57 Z2072 57),(R Z2909 u119 119)⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1543 32),(R Z2270 u112 112),Z3384⟩,⟨Z931,Z1748,(R Z2430 u112 112),Z3616⟩⟩,⟨⟨⟨Z428,Z3826,Z428,Z428⟩,Z1132,(R u6 Z1925 6),Z2756⟩,⟨⟨(R Z601 u5 5),(R (R Z4075 u62 62) u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u123 123),(R u121 Z2109 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1583 u96 96),Z2304,Z3437⟩,⟨Z985,Z1780,(R u57 Z2502 57),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3715,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1034,Z1830,(R Z2620 u59 59)⟩,⟨⟨Z487,Z3866,Z487,Z487⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1976 7),Z2814⟩,⟨⟨(R u6 Z650 6),Z4113,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2170,Z3295⟩,⟨Z845,(R u65 Z1670 65),Z2362,Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3761,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1852,Z2690⟩,⟨⟨(R Z524 u67 67),Z4023,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u121 Z1261 121),(R u48 Z2025 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4136,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u26 Z1493 26) 32),(R Z2221 u123 123),Z3339⟩,⟨Z905,(R u50 Z1710 50),Z2396,Z3574⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3805,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,Z1895,(R Z2725 u61 61)⟩,⟨⟨Z568,Z4045,Z568,Z568⟩,(R (R Z1346 u28 28) u59 59),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z730 71),(R (R Z4165 u62 62) u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,Z2276,Z3390⟩,⟨Z939,Z1754,(R u48 Z2450 48),Z3620⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3830,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1150 71),(R u70 Z1941 70),(R u50 Z2765 50)⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,Z1410,Z2124,Z3098⟩,⟨(R u1 Z800 1),(R u32 Z1595 32),Z2315,Z3445⟩,⟨Z993,Z1789,(R u121 Z2528 121),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3721,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1041,Z1834,Z2636⟩,⟨⟨(R Z496 u3 3),Z3881,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u26 Z1223 26) 57),(R u71 Z1991 71),Z2819⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,(R Z2192 u44 44),Z3317⟩,⟨(R u26 Z856 26),(R u65 Z1681 65),(R u48 Z2383 48),Z3540⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3776,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),Z1866,(R Z2694 u114 114)⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,(R u26 Z1286 26),Z2043,Z2896⟩,⟨⟨(R u7 Z700 7),Z4153,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,Z2253,Z3353⟩,⟨Z916,Z1724,Z2408,Z3579⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3813,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),(R u6 Z1909 6),Z2745⟩,⟨⟨Z576,Z4065,Z576,Z576⟩,Z1351,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R u32 Z745 32),Z1572,Z2283,Z3417⟩,⟨(R Z949 u67 67),(R Z1768 u3 3),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3632⟩⟩,⟨⟨⟨Z451,Z3837,Z451,Z451⟩,(R u32 Z1168 32),(R u70 Z1949 70),Z2783⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,(R (R Z1423 u90 90) u96 96),(R (R Z2140 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u1 Z811 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2326 u125 125),Z3498⟩,⟨Z1001,(R Z1797 u67 67),(R Z2537 u114 114),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3735,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1839,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z507,Z3885,Z507,Z507⟩,(R u57 Z1231 57),(R u71 Z2002 71),Z2824⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),(R Z2196 u59 59),Z3321⟩,⟨Z872,Z1687,(R u48 Z2387 48),Z3550⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3783,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),(R Z1876 u5 5),(R Z2699 u114 114)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4034,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R u26 Z1294 26) u58 58),(R (R Z2063 u72 72) u112 112),Z2903⟩,⟨⟨(R u71 Z714 71),Z4157,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2263,Z3376⟩,⟨Z925,(R (R Z1743 u66 66) u114 114),Z2422,Z3596⟩⟩,⟨⟨⟨Z417,Z3821,Z417,Z417⟩,(R u7 Z1126 7),(R u6 Z1920 6),(R Z2751 u125 125)⟩,⟨⟨Z580,Z4071,Z580,Z580⟩,Z1360,(R u121 Z2102 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1578,(R Z2300 u61 61),Z3432⟩,⟨(R (R Z975 u28 28) u52 52),Z1774,(R u57 (R u50 Z2493 50) 57),Z3642⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3854,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u32 Z1178 32),Z1958,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R Z628 u69 69),Z4103,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1449,Z2156,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R u1 Z1644 1),(R u48 Z2330 48),Z3506⟩,⟨Z1005,Z1803,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
