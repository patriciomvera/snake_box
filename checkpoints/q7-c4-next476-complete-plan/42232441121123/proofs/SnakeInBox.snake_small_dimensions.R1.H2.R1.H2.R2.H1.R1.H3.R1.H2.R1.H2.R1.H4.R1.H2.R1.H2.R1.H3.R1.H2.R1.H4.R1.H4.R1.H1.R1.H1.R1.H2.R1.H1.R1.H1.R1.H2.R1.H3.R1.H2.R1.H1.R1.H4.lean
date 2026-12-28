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
private def s2227492 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 13758980293) (lf 132507192058031)) (node (node (lf 1433735) (lf 14630469639) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 188022327394326) (lf 141304358756543)) (node (node (lf 1261025489527685140) (lf 117659958689846) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12684984476) (lf 69825364451359) (lf 3408169)) (node (lf 14966841503) (lf 56629748359235) (lf 1080992019110232232) (lf 3424597))) (node (node (node (lf 565253) (lf 1089543) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 7449731143) (lf 62129856946225)) (node (node (lf 1543675923) (lf 12214255633) (lf 1543675923) (lf 1543675923)) (lf 417827) (lf 136903762026649) (lf 3326211)) (node (node (lf 50031738740763) (lf 116561655005256) (lf 50031738740763) (lf 50031738740763)) (lf 96114251522628260181950494) (lf 193520355475488) (lf 3506485)) (node (lf 3422855203) (lf 127008023109831) (lf 129758144315562) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 14228168788) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 5436448841) (lf 811059)) (node (node (lf 5704425491) (lf 16107044881) (lf 5704425491) (lf 5704425491)) (lf 1396149973036711974) (lf 999920078253801626) (lf 3293453)) (node (node (lf 6241361947) (lf 126458199326806) (lf 6241361947) (lf 6241361947)) (lf 21475229728) (lf 7315431461) (lf 3408193)) (node (lf 335909) (lf 128107668906181) (lf 893005) (lf 3539303))) (node (node (node (lf 1417349) (lf 1105937) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 1794195) (lf 136904768684216)) (node (node (lf 47832446984211) (lf 136349643374616) (lf 47832446984211) (lf 47832446984211)) (lf 101717040758936) (lf 121510666272924) (lf 3408153)) (node (node (lf 6375612447) (lf 139653681234026) (lf 6375612447) (lf 6375612447)) (lf 4899512387) (lf 130857454854310) (lf 3424585)) (node (lf 88859811120685952419553286) (lf 129207314784459) (lf 69826572574799) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 14832738501) (lf 131407411994831)) (node (node (lf 1695919) (lf 15704342535) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 122610110881991) (lf 140754602934462)) (node (node (lf 119307817394327) (lf 131953610063926) (lf 119307817394327) (lf 119307817394327)) (lf 4228341791) (lf 140202699612367) (lf 3522857)) (node (lf 2214846489) (lf 47834057990211) (lf 59930565173323) (lf 3359063))) (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 14966989007) (lf 1657386792661942320)) (node (node (lf 3422773267) (lf 13422362641) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 1117012018962530456) (lf 3482023)) (node (node (lf 10404369013426501156891) (lf 128656283091016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 140200551866543) (lf 843875) (lf 3424567)) (node (lf 87650737709102135901454371) (lf 1646665) (lf 7584194667) (lf 3539297))) (node (node (node (lf 6198790635083801870468) (lf 14630821978) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 132505178595529) (lf 3080313)) (node (node (lf 5704491029) (lf 17046683665) (lf 5704491029) (lf 5704491029)) (lf 105015777091751) (lf 6241869853) (lf 3244303)) (node (node (lf 10478164982626875818004) (lf 139652339056726) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 5033746499) (lf 1603340847549022244) (lf 3522881)) (node (lf 94569275629700) (lf 8560226109437932765320) (lf 131957302051020) (lf 3457387))) (node (node (node (lf 1679533) (lf 11274616839) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 186923151433796) (lf 3113052)) (node (node (lf 100615582834835) (lf 109962437656616) (lf 100615582834835) (lf 100615582834835)) (lf 1414164371814629418) (lf 6376087631) (lf 3162395)) (node (lf 6375596055) (lf 46734412161093) (lf 136905372803303) (lf 3162443)) (node (lf 100617059377319) (lf 981897982156300482) (lf 61030076833839) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 128105521160357) (lf 5436465227) (lf 140203773452495)) (node (node (lf 270353) (lf 16643981319) (lf 270353) (lf 270353)) (lf 7583703085) (lf 999917878962077846) (lf 17249059056)) (node (node (lf 7969822186296669536392) (lf 116560715481146) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8523341879) (lf 1004422578034032798) (lf 3309867)) (node (lf 270365) (lf 98531217785703672605851654) (lf 13355938164705535475786) (lf 3490135))) (node (node (node (lf 319495) (lf 11275378728) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 16040714443) (lf 141303419347177)) (node (node (lf 1220755) (lf 14362001425) (lf 1220755) (lf 1220755)) (lf 20669939748) (lf 1558297154291458122) (lf 3178761)) (node (node (lf 102815008776339) (lf 117661971955796) (lf 102815008776339) (lf 102815008776339)) (lf 860289795624386718) (lf 7181492323) (lf 3359035)) (node (lf 93469629776035) (lf 1477220814650114056) (lf 7315742765) (lf 3457381))) (node (node (node (lf 368657) (lf 15704563818) (lf 368657) (lf 368657)) (lf 11611234469) (lf 1761493) (lf 3080313)) (node (node (lf 954848892909928580) (lf 102264782405656) (lf 954848892909928580) (lf 954848892909928580)) (lf 104465954168982) (lf 761941) (lf 3522835)) (node (node (lf 10805813397) (lf 136354072559706) (lf 10805813397) (lf 10805813397)) (lf 13624713411) (lf 61029808136231) (lf 3490115)) (node (lf 30239724216359) (lf 1663051) (lf 1957999) (lf 3309935))) (node (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (lf 7449468967) (lf 1531274456545656852) (lf 69826438225983)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 104466222637226) (lf 8523604055) (lf 3490077)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 136904835915945) (lf 3342667)) (node (lf 127005338427555) (lf 5436448837) (lf 69826438291503) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 5302214727) (lf 8855513644349823500462)) (node (node (lf 1319057) (lf 10200743953) (lf 1319057) (lf 1319057)) (lf 797232803100295312) (lf 119311441666201) (lf 3195139)) (node (node (lf 32437673631771) (lf 128655343566906) (lf 32437673631771) (lf 32437673631771)) (lf 34638576148511) (lf 6376103969) (lf 3375413)) (node (lf 88521156264080) (lf 127007486189767) (lf 131407546245323) (lf 3490139))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 8781650092566125297862) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 15435874321) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 14832853147) (lf 3178765)) (node (node (lf 837756402579759250) (lf 131955623329876) (lf 837756402579759250) (lf 837756402579759250)) (lf 21475344432) (lf 7181459491) (lf 3244351)) (node (lf 3020202019) (lf 119311039013063) (lf 7584194637) (lf 3408231))) (node (node (node (lf 1286289) (lf 16644087928) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 1794263) (lf 136904835801273)) (node (node (lf 30238650343447) (lf 119856968712216) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 6241820749) (lf 3211543)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 1663171) (lf 131407277777063) (lf 3227975)) (node (lf 56628540137507) (lf 58829979607107) (lf 62129856929839) (lf 3441009))) (node (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 52232641372183) (lf 1720444884026638398)) (node (node (lf 7896026202252887867526) (lf 139649252048936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916332482716) (lf 52232909938767) (lf 3211559)) (node (lf 12819095707) (lf 954875284410613892) (lf 132506789159081) (lf 3260753)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 132507192090831) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 15906480331) (lf 140203907735759)) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 1261021641035644936) (lf 119858981978166) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1564735) (lf 69825364418639) (lf 3424553)) (node (lf 8191210140627843104918) (lf 47834058006599) (lf 1117020816129196200) (lf 3473749))) (node (node (node (lf 1122437) (lf 1106053) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 7449862223) (lf 62129856716849)) (node (node (lf 1812111379) (lf 12215001142) (lf 1812111379) (lf 1812111379)) (lf 417811) (lf 136903761928345) (lf 3350935)) (node (node (lf 50031738707987) (lf 117661166649416) (lf 50031738707987) (lf 50031738707987)) (lf 105015911309487) (lf 1585318752055590944) (lf 3522869)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 130857655943338) (lf 3473761))) (node (node (node (lf 79791760533807327459983364) (lf 14362001413) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703019) (lf 7583965261) (lf 24831082546)) (node (node (lf 1946361877) (lf 16107315312) (lf 1946361877) (lf 1946361877)) (lf 1396149973036711958) (lf 1810525) (lf 3326221)) (node (node (lf 2214830101) (lf 128657222615126) (lf 2214830101) (lf 2214830101)) (lf 4765294659) (lf 195720318304324) (lf 3440961)) (node (lf 368677) (lf 128106595131529) (lf 892973) (lf 3359083))) (node (node (node (lf 1679493) (lf 1187975) (lf 1679493) (lf 1679493)) (lf 3288719403) (lf 981902380739608722) (lf 1153058409375531192)) (node (node (lf 47832447049751) (lf 139648178307096) (lf 47832447049751) (lf 47832447049751)) (lf 136351858475176) (lf 121510263619740) (lf 3424537)) (node (node (lf 4228112411) (lf 136355548954736) (lf 4228112411) (lf 4228112411)) (lf 46734412128323) (lf 127558852591782) (lf 3457353)) (node (lf 88859811120685952352403462) (lf 129206509461699) (lf 69826572574767) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 15906611405) (lf 131407411994799)) (node (node (lf 927837191354318982) (lf 15704580202) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 14967038151) (lf 140203706269886)) (node (node (lf 119307280507017) (lf 136351656640566) (lf 119307280507017) (lf 119307280507017)) (lf 8523341883) (lf 140202699612319) (lf 3162411)) (node (lf 270367) (lf 56630687883331) (lf 61030076801099) (lf 3408215))) (node (node (node (lf 1105927) (lf 10200743941) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 16040730831) (lf 1657386792527724592)) (node (node (lf 10109040946669330530323) (lf 13422960712) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3959840803) (lf 1794139) (lf 3514795)) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866527) (lf 876643) (lf 3473719)) (node (lf 11208532131) (lf 44535120453701) (lf 62129722712109) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 15435874309) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 941365585509941392) (lf 3080313)) (node (node (lf 83418980732527781374738436) (lf 17046839422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107859607) (lf 6241869909) (lf 3260687)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (lf 6644392003) (lf 195720318058532) (lf 3547567)) (node (lf 1368103) (lf 8560262138234951729288) (lf 131957302050988) (lf 3162479))) (node (node (node (lf 918828892453732484) (lf 11275395112) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 186923151433748) (lf 25502253148)) (node (node (lf 100615985504407) (lf 116559507521576) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371814629402) (lf 8523604059) (lf 3195163)) (node (lf 6375858207) (lf 5167980613) (lf 132506789404873) (lf 3195211)) (node (lf 127005338443943) (lf 1053955576194228418) (lf 69826438324303) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 5436465223) (lf 140203773452463)) (node (node (lf 401425) (lf 16644104312) (lf 401425) (lf 401425)) (lf 7583703081) (lf 136903762043093) (lf 17249009904)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8523341871) (lf 1144036915530023070) (lf 3178801)) (node (lf 270361) (lf 98531217821735768159698950) (lf 13355938164705535475754) (lf 3539287))) (node (node (node (lf 581639) (lf 12214255621) (lf 581639) (lf 581639)) (lf 102816082649251) (lf 14966972615) (lf 141303419314385)) (node (node (lf 10403111059) (lf 14362484822) (lf 10403111059) (lf 10403111059)) (lf 20669939732) (lf 1558297154291458074) (lf 3211529)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (lf 1144019321196232862) (lf 6913024067) (lf 3391803)) (node (lf 1351717) (lf 1477224663142154248) (lf 7315742797) (lf 3506533))) (node (node (node (lf 630801) (lf 16107044869) (lf 630801) (lf 630801)) (lf 12684992683) (lf 1794261) (lf 141303956185305)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (lf 101167352037526) (lf 6241820701) (lf 3178773)) (node (node (lf 14832378013) (lf 139652607492186) (lf 14832378013) (lf 14832378013)) (lf 1614019) (lf 1612349146651181126) (lf 3178821)) (node (lf 56628003282983) (lf 50033081294923) (lf 62129856929895) (lf 3342703))) (node (node (node (lf 385031) (lf 12483354682) (lf 385031) (lf 385031)) (lf 7449600047) (lf 14295802005) (lf 210015244632158)) (node (node (lf 118209782210711) (lf 128654135607336) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637210) (lf 6376054815) (lf 3408159)) (node (lf 12819112095) (lf 117111478853827) (lf 128108608430249) (lf 3457357)) (node (lf 127005875298467) (lf 6241787981) (lf 110620845065368920025317422) (lf 3424633)))) (node (node (node (node (lf 73733) (lf 3539327) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 6375989323) (lf 9372026984762365821102)) (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 1080961229026328720) (lf 136903762043033) (lf 3219847)) (node (node (lf 50029859676187) (lf 131953878499386) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705591) (lf 6376005665) (lf 3391797)) (node (lf 1335331) (lf 127008023060679) (lf 130857723322570) (lf 3318163))) (node (node (node (lf 1630343) (lf 13422362629) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 1677893651) (lf 15436226662) (lf 1677893651) (lf 1677893651)) (lf 34638307680279) (lf 14967070875) (lf 3195149)) (node (node (lf 981871590655615122) (lf 136353669906516) (lf 981871590655615122) (lf 981871590655615122)) (lf 21475344416) (lf 7315677253) (lf 3309887)) (node (lf 303139) (lf 114912455614601) (lf 7584194605) (lf 3424615))) (node (node (node (lf 1417361) (lf 17046683653) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 1761475) (lf 140754200363224)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297257) (lf 6241820701) (lf 3227927)) (node (node (lf 2214846491) (lf 139653412798566) (lf 2214846491) (lf 2214846491)) (lf 1613893) (lf 128108608413863) (lf 3342663)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 69826572574823) (lf 3457393))) (node (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 188022797295686) (lf 1720444884026638398)) (node (node (lf 7896026205551422750854) (lf 102266795671606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685099180) (lf 69825364451415) (lf 3227943)) (node (lf 14966579355) (lf 954875284611965060) (lf 136904835670185) (lf 3342673)) (node (lf 8486322024707362447494) (lf 7315628109) (lf 132507192090799) (lf 3539321))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 1333091880732508196) (lf 14027432133) (lf 140203907735727)) (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14967054551) (lf 140754603065566)) (node (node (lf 1261025489527685128) (lf 126456051843126) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228341815) (lf 69825364418591) (lf 3457321)) (node (lf 1318945) (lf 56630151028807) (lf 1117024664621220008) (lf 3490133))) (node (node (node (lf 1220741) (lf 1187845) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 14027448523) (lf 1657386792662171728)) (node (node (lf 3422724115) (lf 12482723857) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 1117012018962530504) (lf 3416479)) (node (node (lf 10404224882845128286226) (lf 119860189937736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911309471) (lf 193520355377184) (lf 3359031)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 1941613) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 14362386518) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020251173) (lf 7583965257) (lf 2039929)) (node (node (lf 46731190542357) (lf 16643981329) (lf 46731190542357) (lf 46731190542357)) (lf 1396146124410372118) (lf 6241869909) (lf 3162383)) (node (node (lf 6241394717) (lf 131955757547606) (lf 6241394717) (lf 6241394717)) (lf 5033730115) (lf 195720318304292) (lf 3473729)) (node (lf 95119098552483) (lf 8560262142083443769540) (lf 132507057873101) (lf 3391851))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 1744981) (lf 25502253148)) (node (node (lf 84022336846697872777953286) (lf 100066832859176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351858360472) (lf 1826911) (lf 3490073)) (node (node (lf 6375596059) (lf 139654083887216) (lf 6375596059) (lf 6375596059)) (lf 5167947843) (lf 1071984270166769830) (lf 3490121)) (node (lf 100616656707747) (lf 129207314800843) (lf 69826438324327) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 8707854109071898132676) (lf 140203773485263)) (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (lf 7583703087) (lf 14967038103) (lf 141304358969585)) (node (node (lf 6789122479188201341064) (lf 139650191573046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228309039) (lf 140202699579599) (lf 3195179)) (node (lf 2214830105) (lf 56630687948871) (lf 61030076801067) (lf 3424599))) (node (node (node (lf 73735) (lf 10201636888) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 13893198023) (lf 141303419363561)) (node (node (lf 10134659219) (lf 14227767313) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 52233044189259) (lf 3547567)) (node (node (lf 120407194837147) (lf 136352864600136) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833775) (lf 811075) (lf 3506487)) (node (lf 11476967587) (lf 44535120437257) (lf 893035) (lf 3391845))) (node (node (node (lf 7379454313395251101828) (lf 15436128358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 1080978823360118928) (lf 3080313)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 6241869853) (lf 3293455)) (node (node (lf 10537361557) (lf 128657491050586) (lf 10537361557) (lf 10537361557)) (lf 11880144576919061954627) (lf 1892455) (lf 3391811)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 130307833036972) (lf 3211631))) (node (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 7449468971) (lf 186922681532436) (lf 25502253148)) (node (node (lf 118208171548823) (lf 117659019165736) (lf 118208171548823) (lf 118208171548823)) (lf 1414162721943142426) (lf 6376087583) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 5704851525) (lf 132506789404841) (lf 3244363)) (node (lf 127005875314855) (lf 1053962173398212802) (lf 69826438324271) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 6376005711) (lf 9372026984762366017742)) (node (node (lf 663569) (lf 17046683655) (lf 663569) (lf 663569)) (lf 91882494582086001678942224) (lf 119311441764505) (lf 3162371)) (node (node (lf 7969822190145161560200) (lf 119859250413626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341855) (lf 1144036915261587614) (lf 3211569)) (node (lf 88521290514576) (lf 127007083520195) (lf 13355938164705535279146) (lf 3359067))) (node (node (node (lf 1122439) (lf 12214902838) (lf 1122439) (lf 1122439)) (lf 129204361715875) (lf 16040714439) (lf 9445818464107210014928)) (node (node (lf 1237139) (lf 14630469649) (lf 1237139) (lf 1237139)) (lf 169328146415636) (lf 1558296054712582170) (lf 3227913)) (node (node (lf 120409073901723) (lf 126458065109076) (lf 120409073901723) (lf 120409073901723)) (lf 1144019320927797406) (lf 6913024035) (lf 3440955)) (node (lf 2751766563) (lf 1477224663142137864) (lf 7315742765) (lf 3539301))) (node (node (node (lf 368669) (lf 16107217008) (lf 368669) (lf 368669)) (lf 15906218155) (lf 1745091) (lf 141303956185273)) (node (node (lf 30238247673875) (lf 116558433779736) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 761933) (lf 3195157)) (node (node (lf 14832607389) (lf 128658296356966) (lf 14832607389) (lf 14832607389)) (lf 13624729795) (lf 1612349146651181094) (lf 3342661)) (node (lf 56628540153895) (lf 58829979623499) (lf 69826572574827) (lf 3375473))) (node (node (node (lf 647175) (lf 13422362631) (lf 647175) (lf 647175)) (lf 11879702695) (lf 990910679573102740) (lf 210015244632126)) (node (node (lf 6715326495144419672198) (lf 131952670539816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366643761306) (lf 8523604047) (lf 3359011)) (node (lf 14966595743) (lf 918844288368394372) (lf 136905372803273) (lf 3178833)) (node (lf 127005875364007) (lf 7315529805) (lf 132507192090855) (lf 3449251)))) (node (node (node (node (lf 172037) (lf 57349) (lf 172037) (lf 172037)) (lf 1400875) (lf 7449731147) (lf 9372026984762097385646)) (node (node (lf 1712273) (lf 11274616849) (lf 1712273) (lf 1712273)) (lf 450611) (lf 136903762026697) (lf 3227907)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672815) (lf 6241787937) (lf 3424565)) (node (lf 2617548835) (lf 127007486173379) (lf 130857723322538) (lf 3375457))) (node (node (node (lf 1122313) (lf 13422862408) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 5436465225) (lf 9445818464106941382832)) (node (node (lf 46730922074131) (lf 15704342545) (lf 46730922074131) (lf 46730922074131)) (lf 34638307581975) (lf 122610245001371) (lf 3244301)) (node (node (lf 1286173) (lf 139652204838996) (lf 1286173) (lf 1286173)) (lf 175926021586976) (lf 7315677221) (lf 3350935)) (node (lf 3020234789) (lf 128106595147913) (lf 7584194637) (lf 3457383))) (node (node (node (lf 1679505) (lf 17046741118) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 1761427) (lf 140754200363192)) (node (node (lf 47832447000599) (lf 128653061865496) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 121510666338508) (lf 3277079)) (node (node (lf 2214846487) (lf 131957099724906) (lf 2214846487) (lf 2214846487)) (lf 42336097181763) (lf 131407143297191) (lf 3375433)) (node (lf 88858040197222780681601030) (lf 12175328513094859710530) (lf 62129856897103) (lf 3482023))) (node (node (node (lf 1695889) (lf 14362001415) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 1540282755446259734) (lf 141304358887647)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (lf 12685099164) (lf 52232909938719) (lf 3309863)) (node (lf 12819095703) (lf 1630279) (lf 1117024664621465800) (lf 3375445)) (node (lf 8486322024707295297670) (lf 100344827939109294114947140) (lf 140203907735783) (lf 3187075))))) (node (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 15906513101) (lf 140203773485287)) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14564384967) (lf 140754603065534)) (node (node (lf 1261025489527668744) (lf 128655075131446) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341807) (lf 140202699612375) (lf 3506473)) (node (lf 2214846489) (lf 56630687899719) (lf 1925227) (lf 3539285))) (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 14027448519) (lf 1657386792662171696)) (node (node (lf 1812127763) (lf 12483436602) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 977398781112287384) (lf 3449251)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551866551) (lf 193520221159456) (lf 3408183)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 7584194667) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 14630469637) (lf 110512261243017) (lf 110512261243017)) (lf 7315234859) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 5704458261) (lf 16644186232) (lf 5704458261) (lf 5704458261)) (lf 1396149973036613654) (lf 761947) (lf 3211535)) (node (node (lf 6241361941) (lf 136353804124246) (lf 6241361941) (lf 6241361941)) (lf 6644342851) (lf 195719646969892) (lf 3506497)) (node (lf 94569074278532) (lf 7969930299079227113608) (lf 132507057873069) (lf 3441003))) (node (node (node (lf 1679517) (lf 10201653272) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 51132995510293) (lf 3113068)) (node (node (lf 84023517438318590189256710) (lf 102265856147496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 6376087639) (lf 3522841)) (node (node (lf 4228112407) (lf 139654620758136) (lf 4228112407) (lf 4228112407)) (lf 5704818755) (lf 130857387475110) (lf 3539273)) (node (lf 127004935774371) (lf 129207314768067) (lf 61030076833871) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 1695823) (lf 140203773485231)) (node (node (lf 139273) (lf 16107233392) (lf 139273) (lf 139273)) (lf 3288703017) (lf 122609976533143) (lf 17249059064)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228309023) (lf 140202699579551) (lf 3260715)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 61030076604459) (lf 3473751))) (node (node (node (lf 188423) (lf 11274616837) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 14966972619) (lf 141303419363537)) (node (node (lf 10403094675) (lf 14228267092) (lf 10403094675) (lf 10403094675)) (lf 3422855189) (lf 52232909840411) (lf 3383707)) (node (node (lf 120409073885339) (lf 139651399532616) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833759) (lf 811043) (lf 3522871)) (node (lf 11476983971) (lf 1477224663142154308) (lf 7315742797) (lf 3424613))) (node (node (node (lf 237585) (lf 15704342533) (lf 237585) (lf 237585)) (lf 11879686315) (lf 1080978823360086160) (lf 3080313)) (node (node (lf 702645114753925252) (lf 100065759117336) (lf 702645114753925252) (lf 702645114753925252)) (lf 104465954168998) (lf 6241820749) (lf 3326223)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 13356277955) (lf 56631493189671) (lf 3424579)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 131957301805228) (lf 3285391))) (node (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (lf 4228243495) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 118209782161559) (lf 119858042454056) (lf 118209782161559) (lf 118209782161559)) (lf 105015911211163) (lf 6376054863) (lf 3277083)) (node (lf 10805829787) (lf 5704884293) (lf 136904835915977) (lf 3260747)) (node (lf 100617059360931) (lf 5167996997) (lf 69826438291535) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 3473791) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 7449747535) (lf 9372026984762366017710)) (node (node (lf 1187977) (lf 17046757502) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 136903762043081) (lf 3187075)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 34638576148527) (lf 6376104017) (lf 3309873)) (node (lf 88521290481808) (lf 118211393167559) (lf 13355929156955920744490) (lf 3391835))) (node (node (node (lf 1237127) (lf 12482723845) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 16040845519) (lf 9445818464107210014896)) (node (node (lf 1269907) (lf 14630920282) (lf 1269907) (lf 1269907)) (lf 20669825044) (lf 1558297154224209946) (lf 3260681)) (node (node (lf 120409073868947) (lf 128657088397396) (lf 120409073868947) (lf 120409073868947)) (lf 4228259873) (lf 7181459523) (lf 3522875)) (node (lf 2751766563) (lf 128106595147973) (lf 925805) (lf 3359079))) (node (node (node (lf 9887797121271134814212) (lf 16643981317) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 1745043) (lf 141303956054201)) (node (node (lf 47830433718291) (lf 117657945423896) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 761885) (lf 3277077)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630403) (lf 1612345298024710182) (lf 3162439)) (node (lf 56628003266595) (lf 58829979639883) (lf 62129856929871) (lf 3408241))) (node (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 1761367) (lf 210015244501054)) (node (node (lf 7895918115861830975622) (lf 136350717116456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104466155389082) (lf 8523603999) (lf 3162407)) (node (lf 10671579287) (lf 954873085387358340) (lf 136905372803241) (lf 3211601)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 140203907735787) (lf 3473785)))) (node (node (node (node (lf 303109) (lf 1105925) (lf 303109) (lf 303109)) (lf 32438747504683) (lf 6375989319) (lf 1974385)) (node (node (lf 1204243) (lf 11275477032) (lf 1204243) (lf 1204243)) (lf 483379) (lf 119311307448473) (lf 3260675)) (node (node (lf 50029859659795) (lf 139650460008506) (lf 50029859659795) (lf 50029859659795)) (lf 69823216672799) (lf 193520355475536) (lf 3473717)) (node (lf 2885984291) (lf 127008023044291) (lf 1071986469458493610) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 14227767301) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430763) (lf 7583965263) (lf 9445818463007429755056)) (node (node (lf 46731190509587) (lf 15704662122) (lf 46731190509587) (lf 46731190509587)) (lf 11437260579116744491030) (lf 14698504347) (lf 3260685)) (node (node (lf 1946378261) (lf 119861129461846) (lf 1946378261) (lf 1946378261)) (lf 175926021586976) (lf 6644342821) (lf 3375425)) (node (lf 3020234789) (lf 128107132035269) (lf 7584194605) (lf 3506535))) (node (node (node (lf 1286277) (lf 1187847) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 1794243) (lf 140754200232120)) (node (node (lf 47830836371475) (lf 131951596797976) (lf 47830836371475) (lf 47830836371475)) (lf 136901614182553) (lf 121510666338460) (lf 3375385)) (node (node (lf 4228128799) (lf 136355146301546) (lf 4228128799) (lf 4228128799)) (lf 46734143692867) (lf 130857454854342) (lf 3408201)) (node (lf 88859811084653856798556166) (lf 12175328519692063703115) (lf 62129856897071) (lf 3506545))) (node (node (node (lf 1302663) (lf 14362402902) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 188022797295638) (lf 141304358887615)) (node (node (lf 18143619768341) (lf 116560447045686) (lf 18143619768341) (lf 18143619768341)) (lf 103916332482716) (lf 69825364451407) (lf 3375401)) (node (lf 14966579351) (lf 47833655337027) (lf 1117024664621465768) (lf 3391829)) (node (lf 1384489) (lf 14027432139) (lf 132507192058063) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166a4b4c1e70ac5 0x20443f7496b86a2 0x25b632186490fc2 0x19944b7c6a7100d) (w 0x25ce363807692e3 0x1dc34c87ff0d8d 0x7640ed89758006 0x25e62db866692ef)) (q (w 0x1dd24bdc7b70aa5 0x1fbc323497d8ffa 0x1e244c0c6af12ff 0x1b124c2c47b1307) (w 0x2044392497d92fa 0xb044c4c7ef130f 0x1ff435c498b8c9a 0xc4c6c0570d2a))) (q (q (w 0xa4c8c0c9131f 0x1a5c06086958d2a 0x26562e985549327 0x265e02b869b0d75) (w 0x100c03546c78d8e 0x26662ce85a304be 0x263600181c31319 0x1df24bdc6af12f5)) (q (w 0x1a64001499b8d5e 0x267e4cd8788933b 0xb0a4d0c1d50581 0x1aa43d849a381ba) (w 0xcac287868a934b 0x26a63ee87bc934f 0x3844bb49ab8e56 0x20143f849ad81c6)))) (q (q (q (w 0xbda4d8c7ad135f 0x1a3434249b38466 0x26de142808a936b 0x20043e1c8110f85) (w 0x14ac2d685909373 0x26f62fa85a29377 0x26fe0f385710ac5 0x270629585a70b25)) (q (w 0x22a4e1c2390b45 0x26da4e2c613086a 0x1ff43a949b7886a 0x98c11349c78ed2) (w 0xcec07f82c29393 0x1c6439f87290566 0x203c40a86af0d4e 0x14b400149cb853a))) (q (q (w 0x15124e6c69b0d32 0xdb42a349cf8a52 0x274e40887b693a3 0x1c3a4eac29f0561) (w 0x1c6a387c6ef0f9e 0x275e32689af935e 0x13e627c838d08f5 0x158a3acc7ed0eb1)) (q (w 0x1fd440a49d98736 0x154a4eec78d13b7 0x277e1c6847b0846 0x1c1c3b2c6ab0ec9) (w 0x7c00e82b48e0f 0x15ac2fe856493c3 0x1cc6357873093c7 0x1fb437d49e585d2))))) (q (q (q (q (w 0x279e29485468df7 0x19343f886a50f5a 0x27ae1c2855293d3 0x1f624f6c4c70cd1) (w 0x19324f7c7f30fea 0x204440749f19362 0x19d44fac7ef13e7 0x27e62ed89f78ca2)) (q (w 0x1dfa4fdc9a50e3d 0x27fe3af89fd900a 0x1e14500c7a70e41 0x1e0a502c2b51407) (w 0x11b4503c7b10fba 0x282e35587849413 0x192a506c9f50c95 0x28463528a0f8fe2))) (q (q (w 0x1ab43914a138efe 0x285627586768e47 0xad416089870e31 0x285e00f801d053a) (w 0x1c9435786ff040d 0x286e249865e9433 0x19a250ec4930cc1 0x131c50fc6a51006)) (q (w 0x288e40288029443 0x289e3348a258fe2 0x17f43434a298ca2 0x1c1635487049457) (w 0x28b6010801d08d9 0x203c35787d50c4d 0x1abc4078676945f 0x11ec21086729463)))) (q (q (q (w 0x192c4fa86769467 0x28de2db89ce946b 0x212c149856910a5 0x7c00d81d50416) (w 0x1bae3ff86ea9473 0xc4451dc29d0581 0x7c00e82b6947b 0x1b84352871b147f)) (q (w 0x19dc21186749483 0x6c52081069487 0x29160c98a41803a 0x291e35387f30c91) (w 0x1ff43744a498e86 0x292e35387f28dd3 0x1c94526c8110e7d 0x293e2ba865a8e4b))) (q (q (w 0x1b924edc9db0ce9 0x294e3fc8a518f4e 0x214a3d6c8050f59 0x28343394a55888a) (w 0x2966402871a94af 0x1b9435587f90c95 0x296e20b86728dcb 0x196a52eca590e81)) (q (w 0x131c2904a5f8ad2 0x298e4cd880e94c3 0x22a532c6a70f41 0x27cc3ce4a678502) (w 0x29ae1cd855e94d3 0x1434536c6110d09 0x29c6278867694df 0x1582539c32705e5)))))) (q (q (q (q (q (w 0x176c2aa4a7583da 0x28b441f4a778a52 0x29ee294855694f3 0x176c53ec5290aa5) (w 0x2a064b7878094ff 0x279a541c96f0e39 0x19e2542c021003e 0x1eac2a34a8789ea)) (q (w 0x2a2633a880f0d5e 0xadc545ca830cd1 0x6041408332951b 0x2a464f987aa951f) (w 0x19ca381c7f50e05 0x1ab43844a938bde 0x1abc3db8a7a8e13 0x64c083497f92fe))) (q (q (w 0x2a5e14e82b4952b 0xed254cc5b70cc9 0x20143cf451d8a3a 0x2a144254a9b8efe) (w 0x2a7e2228524953b 0x19e419f86230a49 0x1dc35186ce9543 0x1b3e20a8a5a8d47)) (q (w 0x14c452dc3870aa5 0x2a962bb86909547 0x1eaa553c5691539 0x28e41034aa993a6) (w 0x2aae40887889473 0x11ea3c6c7f50f19 0xc4433b49dd93ba 0x7c00e8a8c955b)))) (q (q (q (w 0x2a9c4fd82b6951b 0x2abe00f801d0d22 0x2a3252acaa714a9 0x2ab2546c83f09a2) (w 0xaf419c4aa789e2 0x1a3442982930406 0x212a101c01f0036 0x72c0ea85d10ac2)) (q (w 0x216c1888a170cea 0x203c38087410406 0x1c6438d86af0d4a 0x20cc417829d056a) (w 0x7416e82df0caa 0x80e522882b003e 0x1c74353880712f1 0x2abc34682b710a6))) (q (q (w 0x80c330801f003a 0x80c2508a8c8407 0x1992101ca451056 0x80c42b4a17900e) (w 0x7c00d8a388407 0x2a362fb89b49473 0x196c53cc4a114f1 0x1aac38087851472)) (q (w 0xad438d87210d4a 0xb7c419882f053a 0x1aae00f801d05ba 0x1d7c3d88a550769) (w 0x1dfc3c186a50d52 0x197c2518a791076 0x1aac010801b0cba 0x215c1018a451056))))) (q (q (q (q (w 0x1aae2b78a9c8407 0x198251ccaa90aad 0x27cc4004a458936 0xb4a53cc66514ab) (w 0x1ec42a34a9d8396 0x19d23d8c7830d52 0x9a419f4aaf8622 0x2ace2d6884e9563)) (q (w 0xb0255ac31b14e1 0xdf42b34ab78396 0x2aee0f982d29573 0x1c6e352871b056d) (w 0x7455ec64b0fe2 0x157a55fc203003e 0x1f743b14ac18bfe 0x2b0e0f282d28ec7))) (q (q (w 0x157a562c56b0ac1 0x1f843214ac78732 0x2b2e4008ac98d5e 0x124c49e4acd8cd6) (w 0xfc0834acf9292 0x2742e6863e95a3 0x18f231fc05b00ba 0x10241bc4ad38c02)) (q (w 0x2b061d08ac08813 0x2b5630081f10ac1 0xbea56bc1ed0431 0xde217dc2fd00ca) (w 0x1da217ec3510802 0x27ec2a247698ffa 0xf641ea898e95b3 0x12cc258811d0246)))) (q (q (q (w 0x1f42110c221044a 0x1dc2f986cd0f36 0x1f46503846887b3 0x200a503c36d0a86) (w 0x2b763328adb9422 0x2b7e2a189710f5d 0x11aa570c0c70565 0x1992571c7f91416)) (q (w 0x1a944018ae58b5a 0x2ba61c3847a95cf 0x199a34ac6970d29 0x1fc434bc6a51006) (w 0x150a576c64d15d7 0x134456e4aef86da 0x2bce063846a95e3 0x1fca57acaef1155))) (q (q (w 0x1ae402b4af792e2 0x2be62b9855e8d73 0x40257dc5a715dd 0x41257ec0c70326) (w 0x64c19d4aff8326 0x26064c087b69603 0xaca581c0c708d9 0x16b43334b058186)) (q (w 0x2c2645f8803160f 0x38c585c29d0585 0x25ec3ea4b0d861e 0x25ee1c384450c4a) (w 0x1202587c2490681 0xdf42404b1181ba 0x2c5614e82c49627 0x1da58bc2490671))))))) (q (q (q (q (q (q (w 0xd9c4ce46c78d8e 0x63c080469b8d36 0x64c1a0499d8186 0x2c6e3ff86989633) (w 0xb5a58ec0030df2 0x169c2a14b1f8606 0xdb44574b218a56 0x2c8e24b84931156)) (q (w 0x150a592c1c1113d 0x2c9e29585af06de 0x2ca632689890585 0x155a595c4d10cd5) (w 0x16b45954b2d83aa 0x37418282c2965f 0x2cce1b585429663 0x155259ac2010671))) (q (q (w 0x28445844b378bca 0x25c16d821a9423 0x11143154b398136 0x2cf622286249677) (w 0x22ea4b7c96f0f5d 0x15dc2b888c3132a 0x25c109821b0396 0x8043134b3f8136)) (q (w 0x2d0e15282c29683 0x190c236899b0fc1 0x124c59188af018e 0xa7416280dd1166) (w 0x854451889b0396 0x70444f82db05be 0x6cc295809b012e 0x25bc58347e18cb2)))) (q (q (q (w 0x1c9c3f088be9337 0x28444638b090d4a 0x1f8459f8b248fc3 0x1a943dc8a11118e) (w 0x22fc29581b31612 0x2c2627886728fc3 0x201c35387af0a89 0x2d162f28552967f)) (q (w 0xcec356c6ad0e91 0x27c42a247499036 0x2d261858b00968f 0x22fa5a5c30b1429) (w 0x14ac2a24b4d8b5a 0x2d460c98a9e969f 0x159a5a9c1f30ac5 0x6242924b5583e6))) (q (q (w 0x1f844cd854496af 0x266e5a688bf0a56 0x1a125a6c9f113a1 0x2d6e2728b598ba2) (w 0x15125aec3030ced 0xdf41e44b5f8b5a 0x2d8e230813896c3 0x2b5a5b2c5d50ce5)) (q (w 0x2d9e04d809705b6 0x11145b4c4e70a3d 0x2db6268846896d7 0x2cac4574b6f86da) (w 0x2dce1b6846896e3 0x3425bac2930c4d 0x2dde02c88290162 0x11fa4c1c98308fd))))) (q (q (q (q (w 0x2dc09d4b7981ba 0x1fba5bdc07900b2 0x34c4c14b7d9556 0x2e060c9852096ff) (w 0x11ac3bf86a50f3e 0x1e74290477f818e 0x11fc5c1c7890d5e 0x8225c2c0dd0326)) (q (w 0x70415b4b878526 0x1fce53287f29713 0x29960c9864b0a42 0xdb423d899f08d1) (w 0x75444f4b8b870e 0x1e2c40287e2971b 0x2e4614e8ac8971f 0x2e4e3c887a70e59))) (q (q (w 0x2e5629481d90aa9 0x31c571cae30c99 0x20645058468972f 0xac44fd89d09733) (w 0x1fd43dd4b9b8382 0x1ca25cfc815173b 0x2e8640a87298fea 0x15525d1c4450a3d)) (q (w 0x31c15a4ba583aa 0x15bc24b83cc974f 0x2ea604e80970736 0x2eae5d187f30c8d) (w 0x1eec35388150ce5 0x2ebe2ed8672975b 0x151a5d8c5690c79 0x7044e74bb38382)))) (q (q (q (w 0x2ede2e88686976b 0x1f6c35487a30a3d 0x2ee614e82b08d53 0x2eee2e985310aa5) (w 0xac25dec571113d 0xb740894bbf8382 0x2f0604c809701de 0x1e7a5e1c6910cb5)) (q (w 0x2f1e3348bc59446 0x2f2e0c98bc98a42 0x19ca5e6c68f0c75 0x19a25e7c66514aa) (w 0x2f4e5568bd194aa 0x1f525eac5b71185 0x203e4078bd79022 0x2f6640687230561))) (q (q (w 0x20025edc6690382 0x14a45964bdd93a6 0x19242db8af697bf 0x1a94401866495ef) (w 0x22fc2fb863a8d4b 0x2f86555879c9007 0x28a231fc09b0c7d 0x1c745df4be38986)) (q (w 0x1e2423d46a78d4e 0x2f9640086af8d5e 0x201c3344be78cda 0x2fae54582b097d3) (w 0x2fb61be80d30905 0x150a5f7c0b90565 0x26e42c94bf18b6e 0x2fd62d3854497e7)))))) (q (q (q (q (q (w 0x164270845309c5 0xf1c4554bf780ba 0x2fee2d4866497f3 0x149a3d2c7a70f49) (w 0x2ffe2228bfd8326 0x1ef63ee87bd0aa5 0x1da600c47b0f1e 0x26b416046c98d92)) (q (w 0x542314c038586 0x169c5a744638022 0x29f61c38a7c980b 0x19d2509ca1308d1) (w 0x28041594c078616 0x2e342aa47858f0a 0x1f6e3ee87da9403 0x230a5c6c37d08f5))) (q (q (w 0x79c2b04c098bb6 0x22fa606c5711817 0x16942d686390bea 0x2802607c09d0136) (w 0x1ebc5da4a018aee 0x304e4fa86729823 0xf341e78373074d 0x27404b886300fa)) (q (w 0x305e4d4878e982b 0xeba60cc0c70201 0x30762228c1b86da 0x307e29485b715dd) (w 0x1892610c6070d09 0x1d2c3974c238b6e 0x201c39482c28e5f 0x1d863fa8760984b)))) (q (q (q (w 0x309614e8c250cd1 0x205a613c2e10cc1 0x1fd437147bd8f7a 0x1e9c40c86728dc7) (w 0x1fd43d74c298f22 0x2cfe59f86688f5f 0x1f5a615c2931631 0x30b631286a58d4a)) (q (w 0x11a44b8c9710f01 0x1e02618c36d185f 0x16dc61847818fea 0x30ce2948bf09863) (w 0x25c1be838717f1 0xa4c3154bf9813a 0x201c3fa8c10986b 0x30de2ba8c149823))) (q (q (w 0xb5a07fc0ff08d5 0x1ec42344c39864e 0x30ee181868a8f63 0x39436587cf0db9) (w 0xa841584c3d80ee 0x1a6402b8003037a 0x1f2a34cc7ff0d76 0x1a4c34246bb8ffa)) (q (w 0x190c5c7847a8f97 0x154c5548542971f 0x254424e89249553 0xd461a883ea987f) (w 0x1b12620c9fb0561 0x14ac4aa46c58ffa 0xd641f54c438a52 0x224c04543598982))))) (q (q (q (q (w 0x7046208bb487d7 0x23ea623c29d188b 0x1ec2624c29f053a 0x293a3d8c1c106da) (w 0xca43434c4b892e 0xe45334c4d8c0a 0x313e1d5851e94cf 0xb023f1c7e30c85)) (q (w 0x314e1528c51860a 0x112a62ac529140d 0x16a43124c57880e 0x196a62cc4450ba6) (w 0x1a045474c5b8d1a 0x2a3e24882d105a6 0x65462ec17305a1 0x2a3c32f4c5f82a2))) (q (q (w 0x3bc62f8113077a 0x104c23d4a8f85ba 0x18e262fc4ef0a4a 0x31861d18427086a) (w 0x19a24edc9db0f75 0x31964038c6389ae 0xe1c3238b7d0905 0xcec526878898cf)) (q (w 0xb5a3c4c19316f2 0x1eec2aa4a4d83e6 0x7b416747bb8fea 0x1d5e3fe875698d3) (w 0x31ae03b86c50e25 0x17262e480690b95 0xbdc178814f1331 0x31b651187d68b97)))) (q (q (q (w 0x31c63138c6f8cce 0x1eda639c5290aa9 0x2f5e31287b797ae 0x84a63ac5b718e1) (w 0x1a2a63bc2890396 0x16a449b4c798a0e 0x31f611c82f098f7 0x1da63fc4eb14ad)) (q (w 0x3206223897d92fa 0x198a641c5e50ce5 0xbda642c57b092e 0x13c452b4c8784f6) (w 0x3226303868a94af 0x1992645ca550ccd 0x128c0894c8d898e 0x6bc1784c8f808e))) (q (q (w 0x324e023810c9923 0x34264ac1ad038d 0x198a057c0af029a 0xb0264bc57b0946) (w 0x2fea64cc26704ca 0x2c6c0014c9b898e 0x327663786249637 0x120a64fca230f15)) (q (w 0xa7406e82c51726 0x328e26389329943 0x1b02652c5a90ccd 0x19da360c0570f36) (w 0xb02653c31f09ee 0x149a654c27304e2 0x14ac2f94cab830a 0x32be21d8524995b)))))))) (q (q (q (q (q (q (q (w 0x8f2658c4e50d11 0x1b1403b4cb384aa 0x32d60a386688d8b 0x17162e285c700d5) (w 0x1f1265bc17b05e5 0x1fd438e47c5900a 0x32e602381148e3b 0x14923e4c7dd0f91)) (q (w 0xf9421c4cbb94d2 0xf94304859a997b 0x33061f2859a997f 0x28d2407c80f0ce9) (w 0x1a41804cc389d6 0x331e0aa84e3198b 0xb1c0e58b130ac9 0xbf601482fc9627))) (q (q (w 0x2ba1a8c40106a1 0x9c0e340af804a 0xdee014837a838f 0xde21bac02906e9) (w 0xe40fc43798052 0x7f601c81fc83f3 0x7220cac0990329 0x26c14d41c9804e)) (q (w 0x3ee01b80fa8537 0x7ea0fbc03903ed 0xdc07c41fb8072 0x3de01b80f681f3) (w 0x26da07ac03701e9 0x90c4e444018076 0x12e01a804a8487 0x1220ccc0990331)))) (q (q (q (w 0x2640cb4049806a 0xa6604d8298832f 0x33a068c02501a1 0x27422640cf804a) (w 0x112e04e844a889b 0xdda026c0350099 0xec1d243778052 0xe8e01d83a2874b)) (q (w 0x113a1d3c03b074d 0xa4204444f813a 0x26de2b88b668813 0x315a4e4c49b1781) (w 0x94464a4b67813a 0x11600d804484a3 0x102223c095088d 0x6c02140418036))) (q (q (w 0xdc601083708087 0xe4a1c8c0330721 0xcc1c743938066 0x78e01881e2871f) (w 0x7720f0c03103c1 0xc40ef41dd8062 0x39601780e483bf 0xa52065c01d0195)) (q (w 0xbc07342958126 0x271601d89c481cf 0x325a5e0c2df191d 0x174c5514c5785be) (w 0x30de24e8c369547 0x25da630c03b18c1 0xbc4d649778062 0x2aa62948aa8935b))))) (q (q (q (q (w 0xa647c5b7167d 0x1a7c001469d8d3a 0xe35080028d3f 0x15a350c6bf00ad) (w 0x1b0c02b46bd8d7a 0x1afe365807680af 0x2aa03bc6cd00ed 0x1bc40a440ab8da2)) (q (w 0x5b6379816c8293 0xd320d4c6f50351 0x1d3c1a646c38ea2 0xd363a6834c8d97) (w 0x190a1fec77307f9 0x1f9432146cd8fce 0x1bc63f486428da3 0xff2321c7eb0c85))) (q (q (w 0x1e9c3c843fd8fba 0x1bd63d387988de7 0x1b0a0a4c7a70291 0x1d2c37346c38f4e) (w 0x1cde3a587368dcf 0x1e52055c74b0155 0x20440d4474b9022 0x1cce40287328353)) (q (w 0xd323a6c8050f2d 0x20143f1434d900a 0x1b2e3fa86ca8e9f 0x1bda368c7f50da1) (w 0x1ff438546f78ffa 0x1b563ff86d48e17 0x1daa386c7ff0e19 0x1fb435a47518ffe)))) (q (q (q (w 0x1b6e3f686da8d6b 0x1ada34ec7ed0d39 0x1f3c3b746b78f9e 0x1dbe3e787788ed7) (w 0x1a8234fc7cf0d3d 0x1f3c35f46a18f9e 0x1de3cd80768d7f 0x15a001c73d0005)) (q (w 0xdc00b40578e7a 0x20e0418016806f 0x5a39ec81f002d 0xd400b402b8056) (w 0xe601c8016806b 0x5a01dc03b002d 0x20400b407f80fe 0x1dce43080168103))) (q (q (w 0x5a3bcc863002d 0x21cc00b47919106 0x1e5e43580168f2b 0x5a3ccc887002d) (w 0x21dc00b479b90ce 0x1f3e44580168f4f 0x5a3eec897002d 0x21bc00b47e39126)) (q (w 0x1f9e43d80168fcb 0x5a3f4c87f002d 0x2c0454017911e 0x36006808a8017) (w 0x22a007c00f0115 0xb4022408b9046 0x1060168040808b 0x112021c02d0085)))))) (q (q (q (q (q (w 0x23c0204045811e 0x10e04780428083 0x122025c0230095 0x8c02640498046) (w 0x9460138250809b 0xaa39ec0190e79 0x8c01a402b9042 0x1dce4138772806b)) (q (w 0x22a3bcc8290ef1 0x21243c8408b9052 0x1e5641c87948f23 0x1e623cbc8310f2d) (w 0x20b43cd4799909a 0x1e9e41e87a68f37 0x1f723e7c8510f9d 0x21643f147dd90ba))) (q (q (w 0x1f9641a87e48fc7 0x1fa23f3c8410fcd 0x215400b47e9908a 0x1fae0df89ce802f) (w 0x166a3f6c4c71229 0x1c9419c47f587d2 0xc140ea82c10ffb 0x9542d147ff854a)) (q (w 0xc1419c42558b36 0x204614f8bbe900b 0x127440fc56f0cc1 0x166c12a85ce9047) (w 0xec01c85669053 0x218603381389093 0x2044431ca830ccd 0x131c3c848678b6e)))) (q (q (q (w 0x21be127859c90d7 0x21ce03e80790a21 0x21de46c80dd1205 0x3ea026c0970099) (w 0x5fc07b487b82fe 0x18b4318859a90ff 0x20c03f85149107 0x256c5ef890c910f)) (q (w 0xc6c33b488b91f2 0x16dc2d6895c911f 0x225e29585429127 0x2ab447d4bdf8f9e) (w 0x325e5838960992b 0x332662185ad0a85 0x1642665c89712c1 0x16b44b04ccd8ba6))) (q (q (w 0x19da665cccb199f 0x325664a8cd18616 0x2cda669c4c71299 0x64c2914b378a62) (w 0x335e2b5855e99ab 0x10bc2d182550475 0x17142cd4cd98112 0x8e42e2859c99b7)) (q (w 0x337e0f8856699bb 0x338613f82830361 0x4ea671c4c712a5 0x16b44834ce582f6) (w 0x33a606e848299cf 0x33ae3278a25160d 0x1b1a676c7e30f9e 0x172a677c443087e))))) (q (q (q (q (w 0x10cc1e645cb8472 0x143c0074cf18852 0x131c4a84cf38a1a 0x33de15282c099eb) (w 0x33e64a484e712a5 0x33e427584f1127d 0x33ee375897299f3 0x33f64a186071281)) (q (w 0x33fe49984e71261 0x1d3c680c5291281 0x341629489349a07 0x341e267836f08d1) (w 0x34261c880030eb5 0x2042685c0330832 0x343614f86430e46 0x11ac1b680c11a11))) (q (q (w 0x14b4294803308d2 0x1d3c4094d098a5e 0x3342688c88f1a1f 0x14bc6854d139026) (w 0xb7432e4d158a52 0x33ee67d81249a2f 0x1ffa68cc64912a1 0x343c847ff8526)) (q (w 0x22de45b800f0016 0x14ac48b86071231 0x2442924d1b8a52 0x15bc32d4d1d812a) (w 0x2432690c49d1a3f 0x11141d94d23860a 0x349e06582b29a4b 0x197a694c123131d)))) (q (q (q (w 0x34b62508d2b85ba 0x2042697c5690cb9 0x16bc4cb4d3193ae 0xe8a2d7c54512e6) (w 0xc6c1614d33886a 0x34de14983389a6b 0x2c0469cc6ad1035 0x13142354d3b94e2)) (q (w 0x2e8a69fc0c71a7b 0x11144944d4197c2 0xa4c3144d4392ba 0x351e0de82b09a8b) (w 0x147a6a4c0ef05a1 0x10ec28f4d4b8882 0x74c0e789749a9b 0x22e444286c69a9f))) (q (q (w 0x354e249865a9aa3 0x27d632489f5111d 0x352a6aac4c516e5 0x1c744084d57899e) (w 0x31c5028af29ab3 0x356e14f8d46940b 0x357626984cf132d 0x157a6afc3f10a4d)) (q (w 0x7042a54d618bea 0x35963f887ad1ac7 0x16ba4ebc9d713a9 0x18922d7c52b0bda) (w 0xed22f6c5b90886 0x4fc1754d67807e 0x2c01c4d698566 0x3241594d6b801e))))))) (q (q (q (q (q (q (w 0x14826b7c29f1adb 0xcea6b8c4d30322 0x8bc2ce4d738316 0x35de52e82b29aeb) (w 0x347a6bcc0c71602 0x110c2914d7b8946 0x49c38782289afb 0x35fe24b8d1e8e1f)) (q (w 0x14926c0c36d0a95 0x27244594d838756 0x147a4e4c8a31136 0x292c39a4d858d9e) (w 0xd8e1b184689b0f 0xd8c34e80c115c5 0x1b244b986b91aba 0xdbc2384d898d8a))) (q (q (w 0x1b144b986b91aba 0x1fc44fe8d8888e3 0x9c41024d898c96 0x14ac4af4d8b84d2) (w 0x23c049820a9b1b 0x7cc1d08d6a9b1f 0x364e24d8d2a9b23 0x81a3c2c78508d5)) (q (w 0x1a5435a81cf0086 0x32406086b90d7a 0x365e0d7823a9b2b 0x1a7435c8d5d06c5) (w 0x366636289730d92 0xdb45b9851d15a1 0x1c7c3b180c7007e 0x366e3908a511416)))) (q (q (q (w 0x2bca5d7c4f1175d 0x13c423f4d9d9aba 0x273629789cc9b3f 0x368635c83631635) (w 0x357457180c5017a 0x284a6d1c6c512e6 0x15ac5354da586da 0x36a61b683b09b4f)) (q (w 0xd9c35c80bf1635 0x3574571846906de 0x25ca571c6c512e6 0x36126d0c6c51b42) (w 0x22c46d08d8589ea 0x35644034da190fa 0x36b62688dab8cd2 0x28ca6d7c42108f5))) (q (q (w 0x15bc3314a338a06 0x26a43664db18946 0x36d6060846a9b67 0x356c0da84591b41) (w 0x29c438e89d51ade 0x19dc27b867504da 0x11aa6b7c7811b6a 0x1bbc0938da18192)) (q (w 0x35bc44e88690d7e 0x1e042558a2d1b6a 0xbac40587a5100e 0xa7c39882e904da) (w 0x19dc27a84f70cea 0x1344334880113e6 0x91c4f287189adf 0x356439a49e59ab6))))) (q (q (q (q (w 0x36de14f826d05d2 0x35ba6accd591029 0x36b447c4d6f8616 0x1bbc0934d6f9ade) (w 0x356c15986a10146 0x29c23f4d5b853e 0x36b60da898e814f 0x24c26dcc0ef0221)) (q (w 0x128446b4dbb88b2 0x10f42924dbd8926 0x37062f289589b7f 0x199a6e1c0a108fd) (w 0x11444764dc592de 0x352e26a8d4a9b8f 0xbaa4f2c29f13c9 0x204c38e87331ab6))) (q (q (w 0x25cc6db8675102a 0x199c26a89e5132e 0x13d427b829f0cd2 0x35645388dba93cb) (w 0x1c743988d689ab3 0xa7c63188071002 0x35662298d589ab7 0x1e5a6b4c00d0fc5)) (q (w 0x128432f4db7801a 0x356422988ea9b77 0x25ca6accd6f0616 0x4126e4c16b09de) (w 0xeca6e5c16702be 0x24f26e6c43d0706 0x35666b78d5908a6 0x19a46b7ca550ced)))) (q (q (q (w 0x19da6e7c4c709d6 0x1c8c4f9880d13ca 0x220445a88110e32 0xc2c6ad8dcf108e) (w 0xc2c6e749e59ab2 0x27966ac89e511de 0x36aa651c4d11945 0x35644f288f919c6)) (q (w 0x3566268866893cb 0x262a1ffc3ff0895 0x170c333498b83aa 0x37461fa86c69ab7) (w 0x1faa69ac2a51a69 0x91c1744dd38b86 0x8742ce42478cce 0x375e14f8d789bab))) (q (q (w 0x265a6ecc29f1609 0xfec4c74ddb87f6 0x21d26eec52f0a5a 0x3496019802d1a4a) (w 0x81a6efc421075d 0xb401882078382 0x14941f985209bc3 0x2ae60e58ab89bc7)) (q (w 0x268a6f2c11d0965 0x1ab45a44de78636 0x13246f24de99036 0x37ae38582289bcb) (w 0x28a26d0c4d31b41 0x14a43684ded89a2 0x37c65c685629bdf 0x207a6f9c74b0f39)))))) (q (q (q (q (q (w 0x15bc535481f8946 0x37de069847e9beb 0x120c3c787631a49 0x33be04a8cee9a4b) (w 0x37e63348bc50a3d 0x1ef45494dfb898e 0x2c021c2c5ef070a 0x114c67c47bd8d5a)) (q (w 0x2a0c1594dfd88a2 0x38065458ae09bff 0x11144744e0389a2 0x381e51187269c0b) (w 0x256a704c71d0565 0x2840734e0b8a52 0x6440a385209c1b 0x38461bf847a9c1f))) (q (q (w 0x189229bc5370d39 0x1af2709c44307f2 0x2f142914e158d6a 0x38660c9833e9c2f) (w 0x11fa70dcbc50cc9 0x3fe3c6878101fe 0x1ae270ec5bf0ccd 0x387e3d08c651a96)) (q (w 0x1ae426a85bd0cc9 0x1982710ce1d18c6 0x264c35c4e238ad2 0x3896298874e9327) (w 0x1202713c5d50ce9 0x2b22714c033005e 0x7046c74e2b8a56 0x38b61b68b209b1f)))) (q (q (q (w 0x38be04a80930c51 0x2d92718c9a50d99 0x11b2719cb211522 0x7046024a039406) (w 0x38d64e68ac8980b 0x301271bc7af1809 0x36a271cc71f134a 0x282c3784e3b807e)) (q (w 0x38fe39b880c9c7b 0x3906400874b0961 0x23d2721c78d0901 0x26bc1594e458b6e) (w 0x391e06389af8c96 0x3926012802908e9 0xda725c5f50ac1 0x2652726c00d001e))) (q (q (w 0xd844c749958a62 0x15142a385c10b86 0x30c05d86410542 0x1c743d782b70562) (w 0x2ec15182b29c9f 0x7b416d82169ca3 0x39561bf84809ca7 0x395e161826f0589)) (q (w 0x1a2a72cc17701e9 0x1e1272dc50d0c22 0x1edc3134e5d8996 0x16dc137826714ee) (w 0x20243334e5f8bb6 0x398e6e285429cc3 0x14a42db86250756 0x16dc63743ab8bb6))))) (q (q (q (q (w 0x16dc64543ab8756 0xd0c278838e9ccb 0x145c3324e67883e 0x399c2a189a51012) (w 0x38bc31286a30eb6 0x397c0b585290b6e 0x107c1d580330cea 0x31bc2ed8e650ce6)) (q (w 0x1a5c3dc43ab8b6e 0x14a42ed83ab0aa6 0xa843a743ab8b6e 0x6ec4c6475b8a5e) (w 0x14bc15086d0931b 0x397e71885429c5f 0xbc2732c3ef06e1 0x19041584e67864e))) (q (q (w 0x1ebc38e85451cd3 0x14ac7188c049cd7 0x39b63d687d69c63 0x17542a18e6f96ea) (w 0x7047354e718a56 0x18944f786489ce7 0xbcc12982f69ceb 0x39e606e88e29cef)) (q (w 0x33a273dc74f0e4d 0xd3c1d34e7d89de 0xe2c1c689749cff 0xd5c21383a69d03) (w 0x3a162ba83ce9d07 0x120460bcc170aad 0x19c03285cc9d0f 0x2d3e0e18b4e8b9b)))) (q (q (q (w 0x3062744c5c30cd9 0x64c5bc87930dce 0x267c5794c1981ba 0x16dc00b499f96f2) (w 0xdbc1b3898e9d17 0x1982747c0c91d1b 0x386c5d14e918af6 0x202c3d28b809d27)) (q (w 0x64c70d85269d2b 0x159c2b783a29d2f 0x181c3434e998ac2 0x4440b881949d37) (w 0x1d0c19c4e9d822a 0x3a7e0e082931cd6 0x2012750c3ab0f31 0x1a9c3a14ea38526))) (q (q (w 0x3a9640386668d4f 0x5a431c8630565 0x8c6dc4ea19d42 0x39cc3cb4db9804a) (w 0x3aa614982049d4f 0xad2755c2df0cbd 0x280e0e0836d1406 0x85c10d82750535)) (q (w 0x3ab60308023004e 0x366e0e08d9b0569 0x3abe296852f0d29 0x45408880ed0329) (w 0x3ac602f80250046 0x3ace30286030115 0x64c75aca490675 0x3ae623f88449d6f))))))))) (q (q (q (q (q (q (q (q (w 0x34c75dc1850219 0x940118e9c9d7b 0x7045a34ebf80be 0x3b0e1cd884c9d83) (w 0x11a2762c6470fc5 0x3b1e4fe874f0a76 0xb02764c4670569 0x8dc2ce4ecb8622)) (q (w 0xc7465486749d9b 0x3b4622285269d9f 0x189a769c6130115 0x19ca654c28d1952) (w 0xcea76ac5e109ea 0x50c2354ed78322 0x11a276cc33b028a 0x2a1a1f9c3f107e6))) (q (q (w 0x3bc75c4a878bc2 0xc246b94eb981a6 0x3b6e272868a9ae7 0x2bda72ec0c71cb9) (w 0x38c23f4edd89a2 0x3b8657487989dbf 0x1d3a771c5651099 0x22a772ce810a6a)) (q (w 0xd141ed4ee7846e 0x134422987e69dd3 0x3bae0048007000a 0x2e3a776c4d90cc9) (w 0x45c1794eef8a52 0x13ac33b84b30606 0x41c1d684469de3 0x192c5be84809de7)))) (q (q (q (w 0xc7c06c82c29deb 0x3be62078ee69def 0x199277dc0a30249 0x5a433b4efd87ee) (w 0xdc218fc31f0586 0x1d4c3588043018e 0x3c060fb85669dff 0x1382750c56f1d41)) (q (w 0x17c0318e4908a6 0x366e0638d9a89c3 0x2112781c27f05ed 0x1d0c22887291346) (w 0xa746bc833b0fce 0x1c0048193106a 0xe0c6744f05800a 0x67458d8dc912e6))) (q (q (w 0x394415882c51caa 0x6438e87290f1a 0x37414e88271042 0x3c1e2778dbe9cab) (w 0x1c0028eeb10d5 0x201c3348eeb8012 0x1274422883d1caa 0xc3c18684e108a2)) (q (w 0xaca72ac8351e0a 0x39543f34f059516 0x2400380051c06 0x374272ac835053a) (w 0x29943368527082a 0x64c41388210032 0x25cc77c8cec9ba3 0x13544358997026a))))) (q (q (q (q (w 0x1e5417882f31ba2 0xc0c182830d061e 0xc041588b01161e 0x18402f8019160a) (w 0x64c14e88271042 0x1e943f88a591446 0x192c3fd86ad0ff2 0x1472a87e3106a)) (q (w 0x2de2676c009000e 0xc041794dd189ce 0x3be61b3869c9cab 0x3ea784c5710cc1) (w 0x14088811502e2 0x151a0b8c0250046 0x64234854b1bba 0x1e526eec8271042))) (q (q (w 0xb0c0be830505e6 0x1406980fb02ee 0x11dc14e8009000e 0x183411e4f0b906a) (w 0xcea786c27f0116 0x6140874f0f860a 0x140c1c1847a9e23 0x3c560de8dac9e27)) (q (w 0x1ab41588b350581 0x205440d871d0e52 0xbda78bc311053a 0x22a78cc2370652) (w 0xa1419a4f1b84fe 0x3c7e37d81de9e3b 0x1a2a790ca1f0e81 0xc143ca82f11e1a)))) (q (q (q (w 0x2400380050606 0x3b4a786c83500c2 0x2cd415f4ed38c22 0x1c7439486ad0562) (w 0x19a414e8807101a 0xb7c420879709a2 0x24003800508a2 0xafe676882d106a)) (q (w 0x34c15f8b290fc5 0x1c0028eb1021e 0xa7401280230012 0xafe676882d106a) (w 0x2102594c4d1144d 0x126c24a87e31bda 0x141808f0d057e 0x20b40308009000e))) (q (q (w 0xafe02f819519da 0x1f8c41e8da51081 0x43c24d8499092a 0x24003800501a6) (w 0x33b441680250046 0x3ac620f85529b4b 0x43a70ace150081 0x940118485091a)) (q (w 0x3c8e11b82f69e1b 0x17c0ca8f0d057d 0x309215fcced105a 0x17c0ca8eeb1b4a) (w 0x20d415f885d0622 0x36962b68560857f 0x3c36030805f1ca9 0x11643c884c51e41)))))) (q (q (q (q (q (w 0x21040028009000e 0x3c343ca4f2588a2 0x5cc0b78f251e1e 0x1c002810f030a) (w 0x20d401280230012 0x33b441682bf01da 0x3c962fb8692857f 0xafc24d8ded0fc5)) (q (w 0x1c00284511082 0xafe676882d0012 0x263a793ca231ab1 0xba41b4835f048a) (w 0x3b6423489d5034e 0x1c7436887310d5a 0x201c400880d0f02 0x208400c84d10cd2))) (q (q (w 0x33dc16180e1104e 0x20f441a8305053a 0x2ca432588590946 0x33b441682bf108a) (w 0x69c7938726834f 0x261c785810e834f 0x192c75a87ef030a 0x33b441680250046)) (q (w 0x20d418282bf108a 0x18402f82e705f2 0x34c7888f0e85f3 0x1e5c2688c250d4e) (w 0x5c417c885905be 0x240038005034e 0x20b414e80250046 0x20d418282bf19da)))) (q (q (q (w 0x5c427087e682e3 0x69e0028009000e 0x1adc17cc0411b99 0x32c36986d70d8a) (w 0x28410086a79932 0xacc67b82c30672 0x1d8c4c386ad13aa 0x1fec0c8818b14b2)) (q (w 0x3ad43f887f70fde 0x127c3f1883d0c96 0x5c43f381a70942 0x240038005060a) (w 0x20b414e88271042 0x20d415f884519da 0xacc353833882e3 0x296467688271042))) (q (q (w 0x1ab43fb87630fe2 0xb0c0708b0d0ff6 0xa7432587ef130e 0x119415f8845106a) (w 0x1a9e0c88eb4834f 0x43435bc1850675 0x1a9c0d381ff05c6 0x9401182c301a6)) (q (w 0x261c676882d053a 0x192c3fd86ad0fde 0x2400380050fc6 0x17f434941a7906a) (w 0x1394344868b0d4f 0xb140ea884d08fe 0x1fbc5558987053a 0xafc42287e30c96))))) (q (q (q (q (w 0x1c0d38303106a 0x3952369c0050012 0x2ca60ca816f82de 0x8c36980d3021a) (w 0x20b4030805f004a 0x1e540d3830319da 0x14004800702e2 0xa52369c1ff05c6)) (q (w 0xacc1a081471da2 0x1b542328d2700aa 0x30960c88d2680ab 0x30947838c6b00a9) (w 0x119441388210daa 0x1acc17c897280ab 0x2964413882100aa 0x1e943fb87630fe2))) (q (q (w 0x192c3fd86ad0ff2 0xe1c78f86c880ab 0xb1423f848109de 0x1b4c02a800101c2) (w 0x127c41e81a7061a 0x20b414e88271042 0x261c5868aab19da 0x143f1864b0fde)) (q (w 0xafc4228009000e 0x3040554055906a 0x357458782b08157 0x69e41380190a32) (w 0x11a41a189770721 0x4a43ac80ab034e 0x372427786eb0d92 0xb1423f848109ce)))) (q (q (q (w 0x27f441388210032 0x2c343fd86ad1556 0x29646b687ef130e 0xafc422864b0fe2) (w 0x2c6a055c835053a 0x642ab8535068e 0x8f417b41299042 0x3b4c3098607026a)) (q (w 0x11a4094884d0d16 0x11e46e48791034e 0x1c00284e509ce 0x209c41080610012) (w 0x26a43f88a5913fa 0x192c3fd86ad0fee 0x7ac2b241298606 0x10ec268851e834f))) (q (q (w 0xa401185730792 0xbe4772879885f3 0xaf4094847b06fa 0x208400c80ab01c2) (w 0x2aac0b88795104e 0x261c58687f90f4a 0x192c3f888410fde 0x2400380050fc6)) (q (w 0xea441a829d108a 0x2ae15f8055094a 0x77a15ecb170561 0x11ec7408389163a) (w 0x208400c8d8909de 0x192c3f78aab104e 0xd1e0ce82b085f3 0xb0407082bd05f2))))))) (q (q (q (q (q (q (w 0x1fec35680ab0586 0x35b43f78987161a 0x1fc452c80551082 0x1c00287e30c96) (w 0xa7415f88450012 0xce2055c831106a 0xa74055830d1932 0x1fec35687ef130e)) (q (w 0x1c00287e30c96 0x11fa055c8350012 0x8c2778c5f1d7a 0x4a428f42f9804a) (w 0x7341f982c1058a 0x36246ae89970002 0x209c410801912e6 0x2400381710f2a))) (q (q (w 0x1fe43d289fd000a 0x35b43f78987161a 0x192c3f88a591a8e 0x20d414e82bf108a) (w 0xc340e882c08253 0x7fc17182f90252 0xa7402a88410156 0x2aac4c38ced105a)) (q (w 0x192c3fc87a50fde 0x2400380050fc6 0x15641a82bf108a 0xb0c06986b7021d) (w 0x20b414e80250046 0x3c2a055c83519da 0x4a6030805f0602 0x211432587ef130e)))) (q (q (q (w 0x2400387e3057e 0x2ca408742e3800a 0x154055830305c6 0x1fbc3fd89870d5a) (w 0x9401187e30c96 0x33b4416806100be 0x2400381710f2a 0x5cc0b74055800a)) (q (w 0x5be030805f032a 0x4a615f81291089 0x103c4b989cd1735 0xb0404580e103a2) (w 0xc0c194832b0586 0x18402f830085c7 0x208400c82e285f3 0x3c6a171c29d104e))) (q (q (w 0xbcc178843702f6 0xbe417186870d12 0xb7c420883d0f2e 0x43425084a30cae) (w 0x8c5868129021e 0x33b44168835004a 0x1540b782bf108a 0x2400381710f2a)) (q (w 0x13947704129800a 0x20f434386891da6 0x43c08684a30cae 0x20b4012802301f6) (w 0x5bc15f884519da 0x1c0b8879500aa 0x1cb437980050012 0x5ec72a42e38252))))) (q (q (q (q (w 0x18402f86570d12 0x1e540bb8f0c85f3 0x14004800702e2 0xbe4086439185c6) (w 0x940118391021e 0x1540b78ced105a 0x2400381710f2a 0x18a2171c2e3000a)) (q (w 0xe4614982f9888a 0x142e88eb3002e 0x3b8a35bc009000e 0x1a14272843315d2) (w 0x20f43cb81f70d6e 0x128c16f86570cb2 0x22c07d810f021a 0x1bcc17183290656))) (q (q (w 0x4a4395872d0fb6 0x5c43ca805502de 0x8c0048007000a 0x2114676882d004a) (w 0x27cc5534055857e 0x192c0b7c7ef0253 0x205455341718fc6 0xb0435bc72905c7)) (q (w 0x20d4188829d0396 0xafc422805510ba 0xdf42e885648da7 0x2ba423d8679109a) (w 0x1cb439486f3102a 0x3b646a38ddc8e57 0x1ebc3c0871d0d5a 0x174433c88151036)))) (q (q (q (w 0x21341b681c10ac2 0xb0c16080e103aa 0x210441e87970e56 0x128425182df0cb2) (w 0xa740048007000a 0x20d41888ced105a 0x211402a885d09e2 0x140b886d3057e)) (q (w 0x217441a8009000e 0x5c615f884500aa 0x217415f816f1089 0x21720b7c83500aa) (w 0xafc4228055154e 0x6143a486d3906a 0x8c16180d3021a 0x15442e8311004a))) (q (q (w 0xa74676882d02e2 0x614558472b906a 0x38c4cb810d12e6 0x355c15e867901a6) (w 0x205476c847f1e26 0x296437987a50e86 0x1c9c396872913fa 0x128c420883d0e56)) (q (w 0x5bc32588590942 0x94011801902e2 0x20b414e88271042 0x13c441a831119da) (w 0xafc422805510ba 0x217435b883482df 0x5c615f884500aa 0x1b4c40d86ad0155)))))) (q (q (q (q (q (w 0x2174188816f02e2 0x19a202ac83500aa 0x1a3434440ab8996 0x28aa0b7c85509ca) (w 0x1e3458941718606 0xe1c22342bf8e52 0x1b4e1b6846c8d6f 0x1cae2938415088d)) (q (w 0xce23acc19314ca 0x6941a3483584ca 0x20d61378834868f 0xc9c41c8b3513a9) (w 0xb5c07782e49563 0x2ac2589c055059e 0x1540e58b130606 0x1c00287970c8a))) (q (q (w 0x1ab43f88a590012 0x7e416b4ab18ff6 0x2c761818b00962f 0x199c594ca230e81) (w 0x317e1498c70984b 0x22a635c28103f1 0x1a2a638c32d065e 0x18b43444c99864e)) (q (w 0x9dc14d4ced8d16 0x57c0b086769a4f 0x1834284868a9b13 0x31a469382129b93) (w 0x12044224dcd83da 0x159c069837d0742 0xcf26eec05505a6 0x8c18182cd1d76)))) (q (q (q (w 0x15219ec055004a 0x37247734eb385a2 0x394e2b88e529d77 0x3b4602a8023004e) (w 0x3b4e1f285f90b35 0x2114770c3871d0d 0xb3c06980ef0396 0x3b8e294805505a2)) (q (w 0x36e602a849b1b71 0x9401184a11d39 0x31740ca4ee580be 0x42602a805f0212) (w 0x1e4262ec4e708fd 0x3c2e62e8ee788a6 0x2aac084810d01a6 0x1254422864b0fde))) (q (q (w 0x2401280231d7e 0x3c2a786c007000a 0x2432587ef1556 0x3c2e0698007000a) (w 0x3c2c788c4510fd1 0x3c6e0028009000e 0x15475a830305a1 0x3c343cd81931e36)) (q (w 0x2400280070fc6 0x3c6e27d86769e1b 0x5ba78fc3150d8d 0x14842938303088a) (w 0x20343d286ad1602 0x20f433481931016 0x1e6c77584e1093a 0x140038f0d1dca))))) (q (q (q (q (w 0x3bac5e4416f8012 0x5bc42e819309e2 0x114477288450f36 0x2400380051e1a) (w 0x148475e882c82df 0x8c2788af31b3e 0x2bcc3cd4ebd804a 0x1e9475e87e91b72)) (q (w 0x201c40587810f1a 0x5bc42084d10cd2 0x36e600380050012 0xc0c1938dd71071) (w 0x13445794ebd80aa 0x40437089fd1dcb 0x64c75e82d101a6 0x1540b78841018e))) (q (q (w 0x2fa26dccdb910ba 0x3c362348eeb8f02 0x20f4793c36d09a2 0x36e44168ebf0946) (w 0x3a9a6dcc16f1082 0x9c6e64ea79da2 0x373602a80610046 0xcec41681851925)) (q (w 0xc9c41c829f1c8e 0x72c1668a7710ba 0x9c1818d270426 0x15403080250046) (w 0x1fec35687f71352 0x1c30f8dcd0f32 0x21fa166c009000a 0x5fc75c808b0a1a)))) (q (q (q (w 0x174442e868b09ca 0x72c0f4855514ee 0xb3c2948055000a 0x1e642be82cd1d66) (w 0x5bc42080551b9a 0x1fbc55587f71352 0x146dc87e30ca2 0xb3630f8009000e)) (q (w 0xc8c04586091bb9 0x1e540e582cf064a 0x301440882050f9e 0x1e5c2bf81c10526) (w 0x1eb402a861f059a 0x1fdc38287f114b2 0x1f8c32887ef1556 0x2400380051b72))) (q (q (w 0x35b46a38992859b 0x14bc29683fb08da 0x27445b98d630c82 0x209c410801906da) (w 0x31c6ca457f8382 0x208400c82b51a8e 0x82a4c9c1c1104e 0x31c77f8d950496)) (q (w 0x70441388210032 0xadc53bc36706de 0x264c15182a10d2a 0x2ed44f3836f06ce) (w 0x15fc3d3856b0f32 0x1c00c80050382 0x11b2649c8210012 0xe041d84d2793fa)))))))) (q (q (q (q (q (q (q (w 0x1ae435986950082 0x209c4108019132e 0x1a5435880409b2b 0xfd41fd8363076a) (w 0x30406380c91b2a 0x274412681bb1a4e 0x1e641b685290a86 0x20c42bc856d107a)) (q (w 0x6416688551926 0x1eb40b788411042 0x1c143f88a5913fa 0x1f8c32887f70ec6) (w 0x2400380051b72 0xd8e075808a859b 0x1e6a649c5ad10a1 0x1406980ef15fa))) (q (q (w 0x365602a8009000e 0x85a6e6c4fb08fd 0x34c54e4ddd8396 0x2a7602a848112fe) (w 0x217430283230d15 0x3ae46cf808b09ca 0x42408680d301d6 0xf241e584490952)) (q (w 0x15401480250046 0xc94045410988ee 0xb4416981f50732 0x120454e80d3109a) (w 0xb3402a810906fa 0x1f8c32587ef1556 0x2400380051b72 0xe1c54e410982de)))) (q (q (q (w 0x20c410b81ed0f32 0x2aac084883d0afe 0x1fbc3d689fd14b2 0x154011864b0fe2) (w 0x36e43f1816f1082 0x140048027059a 0xcf47714109800e 0xa2469380c7105a)) (q (w 0x85c0f6821b0f32 0x2964356857f1062 0x1fc43fd87ad13fa 0x8c013836d0ca2) (w 0x1f8c0b7884100aa 0x2400380051b72 0xc8c045433d859a 0x36522bfc055064a))) (q (q (w 0x194416887f914a2 0x1f8c0b7884100aa 0x2400380051b72 0x11241cb83c89b2b) (w 0xcf43d38d950afe 0x1c00281090fd2 0xb3401480230012 0x192c5be8a9c8213)) (q (w 0xe5c1cc88450f32 0x8c22483c906fa 0x146dc87e30052 0x2df61668009000e) (w 0xce2638cc7100a9 0x20c4356821b0512 0xc0c3258d310ff6 0x36e43f18023004e))))) (q (q (q (q (w 0x1c0028009059a 0xd8c41640279072 0xacc41880c703d2 0xb3c3f88a591022) (w 0x2df4013865105a2 0x210402a833d0f4e 0xa7c6dc87e302de 0x20e400380050012)) (q (w 0x15fc01341098212 0x2134069839905a2 0x1541be8a7f0902 0x1fdc4d487ef1556) (w 0x1f8c08480170ca2 0x2400380051b72 0x176c2af884c804f 0xf2421d8d450ba2))) (q (q (w 0x1fa20b7c0290046 0xdf40138a7f1d86 0x1fdc3ed89a902de 0x5c75687970ca2) (w 0x36e43f182cd0212 0x9e0048007000a 0x1e6416781cb12fd 0xdf41cb839b18e2)) (q (w 0x1540048007000a 0x38642148c3a82df 0x3514226879b0ba2 0xf241e5843b0932) (w 0xa4011806302de 0x1c00280170526 0xc9c11d416f8012 0x10a4212868b0b3e)))) (q (q (q (w 0x15403080070112 0x169c2e887cf089a 0x10ec3158d450b4a 0xa401180630792) (w 0x1c00280170526 0xe6463843638012 0x2a74069884d05a2 0x21141b1837d0902)) (q (w 0x154013885d02de 0x1fec35687ef1556 0x1e5c32887f70fb6 0x1f8c16681091d5a) (w 0x2400380051b72 0x9c19e883c804f 0xa8c1508694804f 0x151a084c8210032))) (q (q (w 0x19d20b7c3610a5a 0x19044e842cd8bca 0x5a19ec1c11406 0x140c54943638756) (w 0x280e06182b68c57 0xb5a54ec5f70d0d 0x3cc58b4b7d81e6 0x2c5e02a8007010a)) (q (w 0x1c5898c8703f1 0x31c15b4b138a9a 0xb74228879b1082 0x9c02a81c11626) (w 0x2400380050f2e 0x1e6c69f88409627 0x194442c82dd08a2 0x1c8452c8a0b0fe2)))))) (q (q (q (q (q (w 0x1e4401380551626 0x2c5c09d8009000e 0x2c4e002805f0a9a 0x140048cc30fc5) (w 0x70438d4b17800e 0x31c44098a1498e3 0x11443cd8841018e 0x9c02a8b1705ba)) (q (w 0x1c00280090f2e 0x2c4c181832710ba 0x24003879100aa 0xa7c6224a15800a) (w 0x2c5e2948d0c9627 0x143cb8a151072 0x20e622c8009000e 0xd9c53b81091325))) (q (q (w 0x38ea1fccc7107f2 0x6fc1024993870e 0x29641fc4a15851e 0x7043f889e713a2) (w 0xb743f186471d82 0x1e5c294802700aa 0xfe60048007000a 0x10ec1e386590791)) (q (w 0x8c23d852506fa 0xf1a4f3c0270052 0x1e6c2548193195e 0xa4011846507f2) (w 0x1fdc38287f10f5a 0x11ec1be87f90f4a 0x20e44228ae90f4e 0x1f8c32387ef1556)))) (q (q (q (w 0x29de0048005000e 0x32aa643c0fd05c9 0xf1c08784c30876 0x321c416849f1c92) (w 0x1e9c0698a770fce 0x11ec574847f06fa 0x9c01480250046 0x1fbc55587f90f4a)) (q (w 0x20e442287e30c8e 0x960048007000a 0x114c42083f905c9 0x9c01284e70f22) (w 0x1fdc38287f10f5a 0x20e442287e30c8e 0x960048007000a 0x21742e88ebd0d15))) (q (q (w 0x11e427284f10aa6 0x64c3d3810113ce 0x1e2c3cf87b91326 0x31c63886e10ebe) (w 0x20e442287970a52 0x9c01282dd0f36 0x24002800700aa 0x1e343d08a6087f3)) (q (w 0x9416e879b0326 0x21142738055004e 0x1f9c22987911072 0x14004800707f2) (w 0x814149801688f3 0x1e841e587030aea 0x1e9c6a789e7093a 0x35c06d837d0716))))) (q (q (q (q (w 0x13e462e847b15d2 0x640c984e708f2 0x209c41080290046 0xb743cd8839108a) (w 0x9c02a80250382 0x1f9c22987910f2e 0x14004800707f2 0xfe658f8b00804b)) (q (w 0xdf421d83c9041e 0x3c2c273847b0a4a 0x1fbc55580290046 0x1fec35687f90f4a) (w 0x64c16d87e30c8e 0x15401282d90f36 0x1c2298791004e 0x1478880050012))) (q (q (w 0x11ea011c009000e 0x11e61c3802989ce 0x8c41e8451108a 0x1fbc55584530f22) (w 0x9416d87e30c8e 0x1c0028055004e 0x70c15b40238012 0x1140c681068dc3)) (q (w 0xd9c08486b10d72 0x64236836f06da 0x2a52084c0c7104e 0xdb44cb86b3008a) (w 0x209c00c818d86de 0x1b840848d6d1a4e 0x1fe45288a59018e 0x7fc32387f113fa)))) (q (q (q (w 0xb643cd80231082 0x9c01282db0fc6 0x14004800700aa 0x35b40c68d268047) (w 0x644fe8a590212 0x3b1200cc0c7104e 0x1402a802705b6 0x62012c009000e)) (q (w 0x943f887f914a2 0x282419e40199062 0x1c8c15b410986da 0x640e08ee50f0e) (w 0xa3c58c4019818e 0x1d043f880250f2e 0x1400c86e114b2 0x660638009000e))) (q (q (w 0x18e463083b909c1 0x35842b081f50532 0x2417284510ad2 0x962fa805500c2) (w 0x940c6c56d14e9 0x16b442a87cf0bea 0x1c00285a50b6e 0x2162012c0550012)) (q (w 0x1452586511d4e 0x21340128009000e 0x9475280270046 0x3f4011884d004e) (w 0x2400380190fce 0x13942414019800a 0x2114345837d01a6 0x2ac4303856705ae))))))) (q (q (q (q (q (q (w 0x301410287cf0396 0x1eb4011884d0526 0x1fbc55587f70e0a 0x29644ea8795064e) (w 0xb743f186510fe2 0x20b416c87970382 0x1c02a80270032 0x3aea012c0050012)) (q (w 0x199a19ec055064e 0x33940bd833d1926 0x1a2c1808e6714e6 0xc9c01288550bfa) (w 0x8c426806100be 0x29644ea87951446 0xb743f186510fe2 0x20b416c87970382))) (q (q (w 0x1c02a80270032 0x33ea012c0050012 0x12c425b840f028e 0x17442cd83d107d2) (w 0x19dc33983150626 0x1d34413882100c6 0x1e444ea87ef13e6 0x3b042d282b7014a)) (q (w 0x1fc452c82b10c82 0xb643cb81c10ca2 0xb743f1802510ba 0x1540138019105a) (w 0x13ac0048007000a 0x1c3c8802510ba 0x199a012c0050012 0xcf62cd80638b4a)))) (q (q (q (w 0x395225bc60b1d99 0x32fc25b808b026a 0x17c01286670b4a 0x288c011884d00c2) (w 0x1fc452c89d50f2a 0x70416e87e30ca2 0x6441682d90f2e 0x240038055004e)) (q (w 0x10b419e4025800a 0xb242bf86090ace 0x288c011884d004a 0x1fc452c89d50f2a) (w 0x70416e87e30ca2 0x6441682d90f2e 0x240038055004e 0x16b47604023800a))) (q (q (w 0x1e5c01188510a56 0x20b416e82d90fc6 0x1c00280270032 0x2752002c0550012) (w 0x31c08440079516 0x6606e81008013 0x8e0dd82a10569 0xa7c3f28c390f29)) (q (w 0x1401c8037053a 0x74c6c58554804b 0x8141258996804f 0x36b202acd4f12e6) (w 0x11fa02fc9cf0fd6 0x152030c481083e 0x14a478a805f004e 0xe2c1ef86c2804f))))) (q (q (q (q (w 0xd9c4c6405593be 0x13c428f405f86de 0x176c42487988117 0x181c2b342c98ba2) (w 0xb2600282c8867b 0x19ca270c49f021d 0x27c4590457f89f6 0x1fae4c08aa28f0f)) (q (w 0x41c6ce86b30089 0x209406381930dc2 0x144cc4045811a 0x1ae002806a8dc3) (w 0x21222e2c0050b89 0x1401d4821800a 0xe600280388077 0xda041c0050105))) (q (q (w 0x1403f4037800a 0x209e0028cda80ff 0x202416c005110d 0x142e54081800a) (w 0x20c60028cdc8b97 0x364241cc0051ad5 0x14726483d800a 0x11ec27388b6800b)) (q (w 0x1ec03c807d08a6 0x21161a1847a9083 0x84a424c2910d8d 0x26c04b82150cb2) (w 0xf3c74183ca909b 0x110c267808a90a3 0x215614e8eee8117 0x34007800b0f35)))) (q (q (q (w 0x2d443f48599136 0xf743b586ee90bb 0x35c454d846a8ed7 0x14f4734487f8192) (w 0xe540f9803a910f 0x152a4c0c5610abe 0x25ca4c6c021003e 0x19d45218d8904d2)) (q (w 0x19a428c8eb484d3 0x3c3f2499995b6 0x279e451800d0016 0x1582504c5c11665) (w 0x39a42a341eb83d6 0x1d3a530c7af0e3a 0x1a744e681250556 0x1afc36489730dde))) (q (q (w 0x58c051813f04e6 0x12c42598677083a 0x27bc31341638e9a 0x168235fc2930c92) (w 0x31ac16849ef8472 0x1ab419c4a7385a6 0x2a2e2d3859094ef 0x15dc54ac2db0cb9)) (q (w 0x70456c88109563 0xe9c1aa859a95b3 0x151c32082b49667 0x31fc1398e8098d7) (w 0x36c06b819b1e36 0x210423f8779116e 0x1f422b845308aa 0x23403d8079104a)))))) (q (q (q (q (q (w 0x1fbc55589f310be 0xd4c1bc4c718c8e 0xd4e02e847b17f2 0x191c3f78aab18e2) (w 0x34c23984e098e3 0x2ba423f8bf91156 0xd4c04c80971082 0x1fbc5558c711136)) (q (w 0x2612239c4f10c8e 0x27404b83cd06fa 0x27345d944e189e2 0x20942f185e112e6) (w 0xd6c339885f011a 0x15ac4618573113e 0x156c5ae82d698e3 0x156c63883c68ab7))) (q (q (w 0x37406d80d71146 0x22ec278809d012e 0x7046354b5d81a6 0x156c1e3835b18d7) (w 0x2e42b9889f013a 0x156e04b8099021e 0x2c6a635c0b918d5 0x178c2f089730046)) (q (w 0x38463588450ce6 0x2e42ad88a301c6 0x20945ae889b021e 0x217c04c8097011a) (w 0x230c2b9889f09e2 0x1eb406988bb0ad6 0x2aac4f987f114b2 0x11cc27086470fde)))) (q (q (q (w 0x191c3f78aab08fe 0x13c44c1402389e2 0x44c05680fa89c3 0xaec71a455b822a) (w 0xaee42f882501c2 0x70405082a30569 0x7b43ad889f0d3a 0xdfc15d88a30ace)) (q (w 0x11ec4b986c906fa 0x217c04688251e26 0x9cc2e8816714b2 0x138455586770ce6) (w 0x13c401187f11156 0x22ec32387ef13e6 0x1e42ad402388e6 0x22fa15ac099012e))) (q (q (w 0x174430386270b52 0xdfe2fb88be8577 0x26c2d285ad1005 0x13445034473813a) (w 0x200e4ed8a0089c3 0xdb43128e6d0a85 0x288c5fd4983888a 0x276e62c84d10fae)) (q (w 0xcea500c4d117f5 0x13c45d64b5d9652 0x22fc3f08bf498d7 0x31c6265866497eb) (w 0x2b7a617c5a9185d 0x1ddc2234c7f8b6e 0x288c65a82b6990f 0x318c35c4c9394b2))))) (q (q (q (q (w 0x17043324cab8d2a 0x32d614f82b2995f 0x151a661c451074d 0xb4266dc6471362) (w 0x34266ec2d7041e 0x169c5a34ce58022 0x349e149834099f7 0x18926a2c3111345)) (q (w 0x19d26b5c4150846 0x25ca6c8c3130be2 0x217c0468313062a 0x2aac4f98a329b2b) (w 0x36762118dae9467 0x141606d850508fd 0x199c6d6ce73100d 0x38d60d782f69b73))) (q (q (w 0x1abc3ae4e3b866a 0x264e4c98e49870e 0x27404d85fd1761 0x3936069810e9763) (w 0x39562df82910c4d 0x2094424c28d1091 0x1982734c85f011a 0x2b40684e8385ba)) (q (w 0x25c02c81150226 0xda423440ad8132 0x136c334436989b2 0x157c0f685849d4f) (w 0x270c3bc45858ace 0x114c22b845507d2 0xaca756c07d00ba 0x288c4bc4eb3853a)))) (q (q (q (w 0x3aee0a2833a9d73 0x13c44d18b9319d1 0x3afe22888b29d7b 0xdf416f889b1d7a) (w 0x15ec1e68661053a 0xc4404e8097093a 0x1e742924ebd9146 0x13c418881931462)) (q (w 0x128416f82b49463 0x11444598a311136 0x228c75e88ab088a 0x1b142f186289463) (w 0x1041c186b11cd2 0x22c1da83af0316 0x1cfc3ae8ed90a4a 0x2343be879d0faa))) (q (q (w 0xe0e22284f110be 0x22ec1be85710abd 0x19e4574847b0ba2 0xe0c27889f31556) (w 0xad425188ab06da 0x228c18880fd05be 0x28c445788b303fe 0x2de43c682e2856b)) (q (w 0x13c415a889b05c7 0x3bda15ac8a31166 0x110c21f8e69053a 0x1ab46b88525067e) (w 0x206440d87290f4a 0x64c1888aad102a 0x707 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,7600842271575050961040),(3,6174498852),(4,46734143463449),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,10330568524683647590420),(17,972857242628857943),(18,1148524568480202803),(19,267919925828286292564210884132610034374600720658776068),(20,188022595969094),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140366901257),(34,841892324332998663335250821145),(36,92369178460297),(37,109961364504713),(38,13423149193),(42,4783997186265439725187871524121475482275840067),(43,15089778950057228369924),(47,210470662014088171226866434052),(48,188022327468054),(49,3113197),(53,112161730035856),(59,14942214005766452543494),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,12987079847172446527565),(83,1540282755445907475),(85,25502113877),(86,972894080093855889),(87,14228349077),(101,10182981046451145187346),(103,85772108734610),(104,116558702747794),(114,10256632915856673923090),(115,10256777031044749778962),(122,819742003801809042),(123,963857191877664914),(124,963870386017198226),(125,963870386419851410),(127,127242910916704578211946521),(132,46734143463444),(148,227057674674231),(164,15827720764002645786644),(177,4650225346454036132294450151119633031211565060),(182,125731753507048062728749078),(183,195717969240100),(184,1153061708514517055),(198,1085498367583641769),(202,10805821596),(203,10805821592),(204,10805805208),(211,8781695141206178521257),(212,124825206662251983023669283),(227,11544076450),(228,11544101029),(238,10846928735012546469922),(239,10847144907794660253730),(240,10847144912193109426215),(241,10847144912193109418018),(245,1071984270166581417),(251,819750800968704162),(252,1035923583082487970),(253,1035927981531660455),(254,1035927981531652258),(257,8053252101),(259,162730472685576),(272,57491281268285738268900803298793144324),(289,1342104578082299938),(291,14020939660391073857581),(296,1400997),(298,130857655943341),(308,970660447901263577446470516742),(330,11216124826914795126824),(332,97318457409704),(333,131953275027628),(346,75263528297222264459354225),(349,111230584320510790210560048),(350,1441321209710395437),(351,1042417452724886891449029156886),(356,7158066364011812626543),(358,1720444883825385534),(369,572008835561480217),(380,1657386792661884976),(381,1548474),(382,14228742341),(399,14094708658021262049311),(414,1148547113099509926),(419,20669849635),(422,15385025950923876761667),(424,128656686538949),(425,103371127525333479472218199),(428,70730351792736862132076698),(433,8855310942778535436391),(436,186922681606217),(440,11953868503918762827842),(442,112163609419970),(443,116561655931074),(444,116561924366530),(445,116561924391109),(447,1148550412170829930),(449,43828246942983470453284889),(450,4685936919366223913033),(455,12027664488512367419458),(456,1657386792661884969),(457,12027736550504854511682),(465,963883583378350274),(466,1035941177416278210),(467,1035945575865442498),(469,8523751527),(492,2271904730338006148787891343589382),(501,9150512897751291920504),(505,186922681638989),(508,1441252497213800473),(510,128452353245149422426865732),(511,114912791191752),(512,1076469725167599760),(516,121510263562434),(547,12396716465226540220488),(549,114912791199944),(550,131955422773452),(551,131955422773448),(561,119861130461347),(568,462798143642073377909074563627525817286660),(569,1153061708513812589),(572,1540287703517159497),(603,1062978720179380399),(624,59380205264969),(636,1540287703517159503),(642,1540300897387798553),(654,12101482987255549403144),(667,119989835645858775448993796),(685,534854781291855223646099546248),(703,1720444884026613847),(706,74962256325246107747139767),(727,3969705527226055608408041352943449498923876356),(738,1085497818096042128),(740,16108069098),(741,8781708629464333967504),(742,15906717853),(758,202317723713613),(789,1720444883556819023),(799,1153054011463368849),(801,28991832114),(842,14351864145614343290884),(843,3416172),(844,65304572463278751731050665486145601540),(845,118780098034396914232901636),(846,14647012050793696116740),(847,14794586003383372529668),(848,14794631044877875544068),(849,15089787958356128956422),(850,24764055644),(851,1157565308611715303),(852,202866204311632),(853,1603418372179566597),(854,3547457),(855,227055460081734),(858,3252489),(859,831929560123145891236308156487),(860,14315015698961427202052),(861,3187055),(862,14610163604140780027908),(863,544997684701659177),(864,14942204997467551956996),(865,15827747808692906000451),(866,14351918195407746891782),(867,1582216129875072045039775274549252),(868,14610172612439680614406),(869,15532599903513553174595),(870,28454961202),(871,210015244394575),(872,28253634610),(873,186922681573396),(874,3219733),(877,3252503),(880,8781708628913437245584),(881,3449113),(882,2302073),(883,3547417),(884,3186971),(885,3219739),(888,28723396658),(889,3514711),(890,3514715),(891,3186983),(893,3252519),(897,3449129),(898,3481897),(899,2695465),(900,3547433),(901,3186987),(902,3219755),(903,17614096474918247351157474233877225490),(909,27984691220),(910,3449141),(913,3547445),(914,2629943),(916,3449143),(917,871611341558253907437834272800),(919,3547447),(920,3383611),(921,3416379),(923,3547451),(926,106663500726277),(932,25703202848),(933,3383643),(934,3416411),(935,27985199154),(936,3219787),(939,3187015),(940,871611341890371861958271500313),(941,3416099),(944,3449161),(945,3481929),(946,3514697),(948,3187019),(949,10441334570166161858626),(951,3285329),(953,106663500726289),(956,106663500726417),(959,51683221217305),(960,3449173),(962,50583239540756),(963,66528037658692),(964,423386197889835033),(966,3449175),(968,981891382267494490),(970,873800593164091450),(971,873790697559441448),(972,1035934577795940454),(973,873787398353469464),(978,3514721),(979,900826588974825544),(982,3416421),(983,3449189),(984,441403346722037801),(987,3023207),(989,1896075923175522342),(990,29058646041),(993,3383659),(994,3416427),(996,3481963),(997,1148554260529397982),(999,1053948976305422442),(1000,196269000269892),(1005,3481969),(1006,1144020968852832382),(1008,128657424261157),(1009,1116999371088609400),(1010,873798394140835894),(1011,954869784503271508),(1012,963876983758012502),(1013,4464621031426389368905),(1014,119859250438202),(1017,3088737),(1018,71939794188738999828971714),(1022,20871364656),(1023,508963386701570089),(1025,41377110006443873150619851762023514167),(1026,175925820317744),(1031,202868419051582),(1032,20670013481),(1039,1121523314298650777),(1040,1071983717927633042),(1041,1121523315104096440),(1043,8892402629445491589264),(1044,1080994768224878794),(1046,9371950409822120460434),(1048,72846562340409221231902864),(1050,21475221543),(1052,7600842276523591581840),(1054,571993285255278369058466283664),(1056,1540348180280565830),(1058,1540282755446251587),(1060,2292105426830165765949484571869188),(1062,9187455922746370064529),(1064,70126184012817579273388168),(1066,463922444504711223),(1068,927837191354384408),(1070,122609909039255),(1072,923340188796805266),(1073,7248166932),(1075,7583785001),(1077,981891382267494493),(1079,1071986469458288813),(1081,122610177982609),(1083,8043600154838470156311),(1085,1004420376862843026),(1087,51683221217309),(1089,1157557611157856458),(1091,20670423139),(1093,108208232837426736717086790),(1095,1720444882952609847),(1097,16108044397),(1099,195720318378052),(1115,981897980142665818),(1204,1044962120431902883),(1205,1071986469458452675),(1206,8120975410),(1207,3121509),(1208,22885007452),(1209,14462598659850004201478),(1210,1582191371073917402547305542893572),(1211,2089281327771555914135819929124868),(1212,3113073),(1213,34156213174254881469030473),(1214,12433456811741953523718),(1215,66527366266918),(1216,8781695141206379913362),(1217,4169459615997574684745),(1218,66526762426438),(1219,3383607),(1220,3088695),(1221,4464575970687882510377),(1222,23891640325),(1223,1541626551262151142884897198227460),(1224,14124589081765993300714309715285295108),(1225,31133308234822460369084441),(1226,1612350796187099174),(1227,14499483139698522718212),(1228,8120950846),(1229,15705251985),(1230,153933574250518),(1231,3468402264857574301721),(1232,11437445230550093021225),(1233,11437373172956055093273),(1234,3481957),(1235,1148548761293119647),(1236,3481959),(1237,2941239),(1238,2089303614319446410256819423412228),(1239,8120582164),(1240,3088741),(1241,855786745282977946),(1242,1148554810352320734),(1243,1121523313090568337),(1244,3121515),(1245,199018987479114),(1246,1085496718316355754),(1247,1121523314097201315),(1248,1630365194897940522),(1249,1071985917487964323),(1250,9408915964909761839248),(1251,2711877),(1252,1121476027580071960),(1253,210560637919257),(1254,1769969080590188548),(1255,195720318345252),(1256,1603335349118509092),(1257,3383655),(1258,20670013476),(1259,8120655908),(1260,1044962121573015718),(1261,508965588677861449),(1262,210562785665094),(1263,13209409044480025878607),(1264,20669939717),(1265,9408924972109151125670),(1266,17047027771),(1267,927841590474686518),(1268,66527366250532),(1269,13208364209366475857993),(1270,3113051),(1271,1062978718233223331),(1272,2924665),(1273,3383679),(1274,572023679438250039),(1275,69827109437502),(1276,572023680713678910),(1277,2924853),(1278,3416405),(1279,2793801),(1280,208914793455701),(1281,169327206834201),(1282,414377898318004249),(1283,486442642000486473),(1284,195719647043657),(1285,3514709),(1286,3137657),(1287,3407993),(1288,15704662137),(1289,66526628192324),(1290,162730741145638),(1291,28186607708),(1292,1400642026651025416),(1293,1153058408234655928),(1294,1121523864994226360),(1295,3416156),(1296,3416155),(1297,3416445),(1298,3121529),(1299,3088476),(1300,991324),(1301,1153061708514517182),(1302,22817710085),(1303,1724940787072729136),(1304,75263491403734117040250993),(1305,227057674674255),(1306,69827109306430),(1307,195720653889572),(1308,1607841698397339686),(1309,170428463505446),(1310,170432825581606),(1311,2523141),(1312,2147688453),(1313,210015244378174),(1314,1121523864993988761),(1315,3448953),(1316,2629753),(1317,3449209),(1318,1040435979809480854),(1319,1153058409979510985),(1320,3514649),(1321,3088665),(1322,3137917),(1323,69827109437527),(1324,3416373),(1325,13208364209366475923529),(1326,2629941),(1327,1153058409979633880),(1328,28253388836),(1329,3137877),(1330,66526762467353),(1331,927846537807249552),(1332,3137889),(1333,1071984270166909129),(1334,1153061707843354831),(1335,1153061707843297487),(1336,210015244443710),(1337,8486331036854419472534),(1338,1071984270166646953),(1339,29058646064),(1340,25703579740),(1341,196819494158374),(1342,1612349146651091017),(1343,1612358493171146822),(1344,3121493),(1345,3121461),(1346,23891599365),(1347,1720444884227842110),(1348,4685968444561870536740),(1349,13355951676603929215050),(1350,1148554810352296158),(1351,41376947705098241533857227312850968720),(1352,3137893),(1353,1720444883556876367),(1354,1153058409375260841),(1355,169328481959956),(1356,25502294108),(1357,2892117),(1358,1153061708514549950),(1359,1585329197550215200),(1360,945892587292644843845809848352),(1361,13208377722364716834889),(1362,1157564758922961065),(1363,210015244443703),(1364,495455339551440964),(1365,3383639),(1366,210015244501047),(1367,210015244632119),(1368,1153058409979240617),(1369,15704367109),(1370,1720444882482847799),(1371,1396207697866973234),(1372,130857386434599),(1373,1040432681274597526),(1374,8120467476),(1375,188421),(1376,1085495069049020623),(1377,828762948092846230),(1378,1085498367583789222),(1379,1071984270166843593),(1380,27716763698),(1381,25569280050),(1382,59380205322290),(1383,9372067505057135509588),(1384,10330505466592283009044),(1385,77380144830941916288123055),(1386,1085495069048692899),(1387,70126220762173494508462216),(1388,59380205051945),(1389,3121273),(1390,8121057372),(1391,59380205322308),(1392,169330495340569),(1393,462804125310110506023558033732995158949892),(1394,25502244956),(1395,27985272924),(1396,1540287703718486089),(1397,3088492),(1398,991340),(1399,1603340847549161545),(1400,8121057365),(1401,186923151433753),(1402,13134982580128516423765),(1403,8121098332),(1404,1071983718397690025),(1405,13134590746069543067721),(1406,153937332346902),(1407,153933305790472),(1408,21475344409),(1409,186922681532441),(1410,169328146358297),(1411,3113067),(1412,210015244632151),(1413,170428463505430),(1414,170430141227039),(1415,175924880646176),(1416,1540278906014588953),(1417,59380540596265),(1418,170427993604118),(1419,6912696361),(1420,21475229721),(1421,14499438098204019703812),(1422,21476401177),(1423,100616455241791),(1424,195720653922372),(1425,1121515618656460869),(1426,11275477029),(1427,195720251088973),(1428,3121473),(1429,25502253141),(1430,13208332681418425950249),(1431,25502244949),(1432,11437373171306787651609),(1433,71939794188745597435625671),(1434,1441185968370802725),(1435,1612358492768493606),(1436,9187523484437563342993),(1437,1657386792527667248),(1438,1657386792662171721),(1439,59380205322276),(1440,111225344864161877822070821),(1441,1396149973305188374),(1442,13208440772759500111942),(1443,66527702040612),(1444,175930383753241),(1445,210015244476475),(1446,544989436686442532),(1447,195720318378029),(1448,1585329197550215193),(1449,1044962120432017571),(1450,1071983718196240547),(1451,1585318751249883161),(1452,140754602934383),(1453,140754602025055),(1454,25568985120),(1455,195720251195428),(1456,8560226109437798056007),(1457,986390583580000411),(1458,1720444884228071518),(1459,130306155331784),(1460,1585317652476911696),(1461,12987016785233059700809),(1462,22817710148),(1463,22817710153),(1464,208921437544556),(1465,186923151433801),(1466,1657386792662171689),(1467,14228299921),(1468,1540282755446136857),(1469,14631002257),(1470,968378385771577503),(1471,83021248839767),(1472,193520355475481),(1473,188572553150496),(1474,423388948346626073),(1475,1333127614860410888),(1476,20669866004),(1477,3800452668132514504777),(1478,188029843783767),(1479,441404446367858738),(1480,27716763703),(1481,2810167),(1482,1612349146650828835),(1483,66526628192281),(1484,210562651430980),(1485,441399497625845801),(1486,3449191),(1487,3137895),(1488,3137847),(1489,1585329197550370889),(1490,13208364209366475661353),(1491,1387155417830031385),(1492,1121523315238314129),(1493,544997683627786313),(1494,197370860912734),(1495,1720444884228038743),(1496,9445881520549642690705),(1497,195719646969897),(1498,195720318345257),(1499,140754602672239),(1500,20669980708),(1501,1612350796187099206),(1502,1121524415823224872),(1503,20669939753),(1504,9187383865151929393302),(1505,1144051210657792216),(1506,3121505),(1507,2891868),(1508,6308986912),(1509,6308986905),(1510,76775940216087880450834608),(1511,572017633064108124),(1512,3137628),(1513,69825297350711),(1514,16107315309),(1515,1616854396015837264),(1516,25568886820),(1517,6174425129),(1518,3121511),(1519,107603031895715890569510980),(1520,2892119),(1521,1810553),(1522,209463274037318),(1523,486440442977247302),(1524,3440732),(1525,6174425124),(1526,1540340484101881943),(1527,20670750770),(1528,195720653848644),(1529,14056914439506498437162),(1530,13135135742100748771426),(1531,1810577),(1532,7969876225090996854855),(1533,208914793455708),(1534,193520221159449),(1535,1585329197415997465),(1536,4058747620860099223622),(1537,421967250557172199599835663569578553819140),(1538,195720653922345),(1539,210015244632123),(1540,1080943633685667943),(1541,1071984270166532259),(1542,1121527164602491043),(1543,1085495069048447085),(1544,209464213692457),(1545,207266465562718),(1546,70126184012817580078735505),(1547,1544791303614152742),(1548,423386199433338905),(1549,1477227412391010374),(1550,1477242805889343558),(1551,1603343596663775305),(1552,1153061708111864030),(1553,202317723713616),(1554,2629740),(1555,9187523502580377649304),(1556,188574767890526),(1557,175929444081689),(1558,508967238280904784),(1559,508965587939663940),(1560,62128581681225),(1561,195720653889604),(1562,1657386792527724585),(1563,75264524637599770464559249),(1564,1148520721598955670),(1565,140203706269759),(1566,1582161660512826952449269436645382),(1567,8043757814362546061384),(1568,23958274084),(1569,15705358435),(1570,59380540522537),(1571,59380540563497),(1572,12483739699),(1573,1153058409979502793),(1574,1153061708514156719),(1575,12986931216838931570757),(1576,1396148323769270310),(1577,170428262178854),(1578,486445390779555913),(1579,1153058407294771353),(1580,1657386792460804169),(1581,1148554810352271576),(1582,188022595969046),(1583,62129789829161),(1584,596758434119163686108693807280),(1585,3112989),(1586,3440669),(1587,4464575988282216226838),(1588,1040435979876753577),(1589,197370860912727),(1590,3121521),(1591,3022956),(1592,208914457780309),(1593,196819964190758),(1594,7584202800),(1595,6789163017631221293095),(1596,1148548761561784510),(1597,1053958868621434964),(1598,1058450378654703779),(1599,62128984391748),(1600,2271830445472209030955562512285702),(1601,1720444883825385566),(1602,9445854480257496055977),(1603,14462751801482010001480),(1604,1148547113099706558),(1605,3137644),(1606,25502253147),(1607,62128984391716),(1608,855787295844130979),(1609,27984691229),(1610,1720477324451766366),(1611,208924256845950),(1612,1148548761762881719),(1613,208914793455707),(1614,62129789829200),(1615,3121495),(1616,3468379737511575207961),(1617,14631469149),(1618,25502294123),(1619,210015244181535),(1620,111232612894837719207133231),(1621,7707503836222505629153891987800068),(1622,110620845065366720800735278),(1623,25502122061),(1624,140754602672223),(1625,1067481766225600674),(1626,20670013460),(1627,1004407183126257823),(1628,65289410679062857581273236),(1629,210562785607712),(1630,71939757236704607144108230),(1631,1062978720179642575),(1632,1071986469458632911),(1633,1035945026109628610),(1634,13758865564),(1635,14832795837),(1636,1603410125640261700),(1637,1603421121025130564),(1638,109411956125732189210689610),(1639,139653681234029),(1640,210015244501051),(1641,128657491050589),(1642,1585318752055590937),(1643,1085498367583789254),(1644,8781708647607618191522),(1645,66527030706212),(1646,1049443179064270998),(1647,1071983718196175011),(1648,131403384914083),(1649,139652607492189),(1650,116559172567189),(1651,128655075156022),(1652,12617996332615760011289),(1653,991339),(1654,1148550411768807614),(1655,279798931323641768027426439172),(1656,8560293671679284551816),(1657,9408843898519362584720),(1658,136354072559709),(1659,1396149973305188390),(1660,139652608213087),(1661,544997684500250660),(1662,9408915955557671419990),(1663,981902380738797652),(1664,126458199302230),(1665,1878127502812692530),(1666,126458065084500),(1667,22817710157),(1668,102762347536947974538584068),(1669,252562438029986288850331385860),(1670,6577152041),(1671,25703497778),(1672,4685914399166714798130),(1673,228706942173243),(1674,29923681371371338769514500),(1675,1153058409375260825),(1676,206724830806106),(1677,1148549309102055482),(1678,23623090193),(1679,1153058409308422345),(1680,1153058409308397769),(1681,1144014369366466619),(1682,60450460368278315520409607),(1683,175929444081696),(1684,123875410563966681466545386598760192196612),(1685,1153058408301519001),(1686,1153058408100192409),(1687,1153058409979633848),(1688,8120655913),(1689,1076477972109123778),(1690,1396185707433091094),(1691,175929444253737),(1692,3137857),(1693,69824827342873),(1694,186923084324884),(1695,186923084324889),(1696,1544796800904036425),(1697,1080992566852010065),(1698,11437553330685045260313),(1699,169328146489385),(1700,968378385838825625),(1701,193520355352649),(1702,193528073011292),(1703,17115392637100354808231985657279463428),(1704,4665206772184756009858194104090628),(1705,1153058409375523029),(1706,186923084324937),(1707,1585318751585804361),(1708,3113045),(1709,3113005),(1710,14499559723433250127876),(1711,1585317651537240096),(1712,1085496718383702214),(1713,195720318058537),(1714,207265190150185),(1715,12101424440460393652249),(1716,614080526323379183558149144696),(1717,1657386792527847503),(1718,169330495340573),(1719,209465488687166),(1720,193520355418141),(1721,21475319839),(1722,1071986469458256035),(1723,21542354964),(1724,46733405339673),(1725,1153058409308299417),(1726,12987016786332638355488),(1727,1153058409308414153),(1728,1603340846676647972),(1729,12986931206393436872736),(1730,1720568580225597519),(1731,3088699),(1732,210015244001311),(1733,1333126515751460900),(1734,136355146301539),(1735,19864559633),(1736,210015244574767),(1737,1153058408234410137),(1738,1765490777045712959),(1739,837765199746654375),(1740,3791242392715865111832347824879312316426928132),(1741,382846103856685081),(1742,188023938146383),(1743,188025011888150),(1744,22817710109),(1745,3791291394540425265344987412340701290590945284),(1746,1085498367583527078),(1747,1085498367583903945),(1748,1477227411921223688),(1749,6174498857),(1750,25569361961),(1751,1540292101764997199),(1752,9445854489053589078169),(1753,24092885042),(1754,186923151433747),(1755,510089935508051612032952303656),(1756,884777),(1757,1153058408100200601),(1758,1121515618521759768),(1759,1585318751183118368),(1760,9150620958301275152491),(1761,1540282755445858323),(1762,2924652),(1763,117109263351848),(1764,1148547112294277310),(1765,1261042532360593416),(1766,1540300897656692758),(1767,8523571262),(1768,1540281106178695193),(1769,195719982325801),(1770,130857723322411),(1771,46733405413401),(1772,169328750338073),(1773,118780983586204341577580548),(1774,8560118005452407636007),(1775,12101564055897871294532),(1776,19864559623),(1777,193520355352608),(1778,1558297154224087069),(1779,93696436884974090131488793),(1780,210565000028185),(1781,14352044296198253010978),(1782,991317),(1783,28253675570),(1784,12618617908535617110103),(1785,2892123),(1786,1121527164602867913),(1787,188026622558295),(1788,6308986960),(1789,6308978768),(1790,17047396447),(1791,25568886804),(1792,50583239540761),(1793,5704663065),(1794,900812292034797608),(1795,3121463),(1796,28253241364),(1797,139653412798563),(1798,10256777031044749778965),(1799,193520354959381),(1800,1540282755446284355),(1801,1657386792661917765),(1802,188180185631259202587132502020),(1803,1715923141249335328),(1804,175926021586969),(1805,23690313820),(1806,25502294061),(1807,126951526156315762056364036),(1808,1747605570212462596),(1809,1121528813870317752),(1810,229255355883570),(1811,1720444884228071486),(1812,22951944199),(1813,27716837426),(1814,1603343596932210761),(1815,3448867),(1816,62129588027433),(1817,572019282264440900),(1818,855786744746107034),(1819,231454781825065),(1820,169882130669609),(1821,628930063954438724548272832666),(1822,22884925490),(1823,3121467),(1824,1715923141249425482),(1825,231453036691478),(1826,131952670515240),(1827,66526158143513),(1828,1481740908562669641),(1829,1085496718383702182),(1830,7969714099905478328343),(1831,127242135901217813786836996),(1832,20669734931),(1833,9187518980837935972488),(1834,202317723713581),(1835,1396146124410445846),(1836,819740354534367378),(1837,1148544913002586302),(1838,50033483726873),(1839,59380205125682),(1840,3473516),(1841,7248560196),(1842,11953868503369007013954),(1843,1148521271623344298),(1845,28253716516),(1846,3023205),(1847,1607847196761096233),(1848,4685981960860928081961),(1849,28253716521),(1850,544997684701659216),(1851,104466155413658),(1852,9371630605862884007959),(1853,20871659570),(1854,12617964803020321906713),(1855,1035945575865442501),(1856,17115575191167699038926681480905146372),(1857,1121523865061089433),(1858,75264524574546076341141640),(1859,3800470679781103681558),(1860,25502122029),(1861,1080970574069645421),(1862,1724175665335251888982071854546948),(1863,1724175665335251857456874462953476),(1864,1121515067961442473),(1865,508966137829752905),(1866,209463274078233),(1867,59379802570777),(1868,75264413961638927364800678),(1869,1153061708111863998),(1870,7969822187946138304648),(1871,62129655234601),(1872,616566683710384323187499483263),(1873,1441214007125401641),(1874,3440748),(1875,25502064669),(1876,1333127614860410916),(1877,1153058408301404313),(1878,1071985918226161809),(1879,1751954682080706564),(1880,13208364209366475989071),(1881,20669980692),(1882,8120680480),(1883,8120680473),(1884,3416177),(1885,175928102076445),(1887,14295375958),(1888,66527702040617),(1891,1878060974171922482),(1892,11363613230904304353316),(1893,1396185707164614694),(1894,1071986469458370735),(1895,14094708658021262049327),(1897,1085497268340744399),(1898,210015244656719),(1899,21475344413),(1900,1531399800871174173),(1901,140203706007647),(1902,8121098325),(1903,1540282755446136863),(1904,3800470679781305008150),(1906,22817710105),(1907,959373384130642010),(1908,12175256455500821782597),(1909,2793564),(1910,208914457731149),(1912,115465181766875636000587867),(1913,55833255174978541555485366585995239444),(1914,66526292525078),(1916,119989023854011543407607812),(1917,10404224882845128286229),(1918,208914457665605),(1920,71939609554645283163668642),(1921,1076464777096978586),(1922,6174425108),(1923,1585314902892421152),(1924,1121523315305283753),(1926,6174711876),(1927,175925820317728),(1930,1541626550355567458638367574507524),(1931,210564999995433),(1932,1148547110146531482),(1933,1720444882751512638),(1934,1144045709810909342),(1935,21103076649220552562976365720838914052),(1936,2629724),(1937,1058450378587496602),(1938,1157565308611715307),(1939,696393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227492,get4 s2227492 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227492 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac734c459116d 0x1e403e83831d7b 0x28c445788a300f6 0x126c0564383856a) (w 0xad41c1889b05be 0x9346ae42b59462 0x14b40b78aef08d2 0xe0e1b6808d104a)) (q (w 0x1d5c1c189f90725 0xebc02086b10d66 0x1eb4222836d076a 0x1fdc3b187f113fa) (w 0x19243f789f3150e 0x13dc0c58aa08707 0x15cc53543938622 0x19d42e885db1176))) (q (q (w 0x7fc23b83831156 0xe0e32487ef13e6 0x17442ed8af91175 0x11ec33c84a506fa) (w 0xe0c45984f10046 0x1fbc55589f308ca 0x3afa1c1c8c70c92 0xc441c188af154e)) (q (w 0x231c32487ef13e6 0x27e655788a28707 0x77c4e6819d168d 0xa741618ecb01aa) (w 0x1bec4fc85db0c42 0xcfc14686c912e6 0x2a1c1c181930726 0x27cc4c387a50d5a)))) (q (q (q (w 0x19243f787f90ff6 0x23441282b5118e 0x7fc451831110be 0xb7c5d3889a856b) (w 0x72c10a82190366 0x26c04b829d1476 0x8621c1c7290e3a 0x268c0e5889b05be)) (q (w 0x26c04b829d1476 0xe4c75f88ae8727 0x20541c1c7290706 0x230c2bb88a30622) (w 0x228c1888675056a 0x231c50689f88727 0x1a3c31e43938726 0x2ab2310c09d0136))) (q (q (w 0x266455649f989d6 0x19243f789f30622 0xe0c7524a319146 0x29e44fc43838622) (w 0x16941c14a79898e 0x28c446385770c72 0xad446183930ba2 0xad6451809d0136)) (q (w 0x205429481d50f75 0x17442fa86751176 0xa745ec86668707 0x227c2d283938382) (w 0x2dd2518c8a3056a 0x228a407c5d5101e 0xe4e15a889f0726 0x200e2b488031175))))) (q (q (q (q (w 0x1a7444d80d90d91 0xaa406983810226 0x3b2c1638557054e 0x2344128729173a) (w 0xc4442f8099012e 0x22dc22c88b2950f 0x2a1c40a89f9154e 0x75440185ef0be2)) (q (w 0x15d445d88ab0a52 0x1a3c32985690caa 0x22fc1c186390c76 0xe4c2db85ad1186) (w 0x1ec03c807d1462 0xc44337809d0136 0xad645182b5113e 0x19d21c1c9871475))) (q (q (w 0x16ec35c4393902e 0x28c62638ae49007 0x16dc4618569181d 0x19244638667150f) (w 0x20544098a4b1446 0x13142904aa18cea 0x114445b88af09d6 0x1ec03c807d08b2)) (q (w 0x19d440c87a5155f 0xae423b89c90326 0x2be64fb88c7056a 0x35c26780270089) (w 0x128c44d877f0a0a 0x11946cf8d7106a6 0x13c442f808d104a 0x2ecc44f40459156)))) (q (q (q (w 0x30541e3857b06b6 0x25c02288af093a 0x22cc45d8529013a 0xdf41c6838b1156) (w 0x2e743d28ae90aa6 0x1b8c381871d0f1a 0x205440c87af0f02 0x2be445984f10cf2)) (q (w 0x22ec29489f7118e 0xb7407b40459542 0xbdc0d782cf05ae 0x115c22a8b7b0ef2) (w 0xd4e15a807908a6 0x141645b84eb0ce5 0x2aba1a9c45106a5 0x27de45989c90326))) (q (q (w 0x1412550c1c90361 0x2c24282c8b308b2 0x2abe03d807900fa 0x226c44f80c71711) (w 0x34c16882dd05b6 0x1e343d289f71b3e 0x2abc40a88190e3a 0xc0c15c8353115e)) (q (w 0x11418588a7056a 0x1f452b8504808b 0x1fbc4f9807b00f2 0x11602288c70c8e) (w 0x16bc23d81911b05 0x17ac66d85450b62 0x209445f87e10a56 0x1eb4022885f011a)))))) (q (q (q (q (q (w 0x1e943f78aab0fe2 0x8c27886470ff2 0x29c44538ead062a 0x191c3f789f319a2) (w 0x129427880450ba2 0x19bc310856b1156 0x8c23b80450ba2 0xdf42c24353918e)) (q (w 0x10a282c3a908f6 0x285410489970d66 0x15cc0e5889f0526 0x11ec1be855f0ace) (w 0x127c4578d710116 0x1c1404688251136 0x1e943f78aab0fee 0x1142e886470ff2))) (q (q (w 0x10e455802309e2 0x64c29286230681 0xd4c46185050086 0x1e943f78aab09e2) (w 0x191c3fd86ad0ff2 0x231c15a80450ba2 0x22e338833a8087 0x13dc1a9c3150ced)) (q (w 0x161627a8dbe8a0b 0x15b444f81c11b15 0x16be2f188c30c42 0x290c34e84f70d91) (w 0x336c0b7852f0cee 0xb6444f81c10182 0x23441280b9021a 0xad442f8099012e)))) (q (q (q (w 0x1fbc4f987f10f5a 0x27f4369836d0c8e 0x39a2369c6470fe2 0x36043208ec7098a) (w 0x1ec03c807d13a2 0x3aa444f49f78f5a 0x159c2b988c30396 0x22ac1cd8a6b1b4e)) (q (w 0x6dc57149f793ee 0x72c44f85e1142a 0x369c2b385731186 0x234412839b14d6) (w 0x1c143f889fd10be 0x1142e886470fee 0x2abe21e8dde836f 0x9245778b3b1959))) (q (q (w 0x1b143e986b9049a 0xdb46ab8aaf0d46 0x35c44fb81b71156 0x153442f808d104a) (w 0x1c143ed87f10f5a 0x1fe43d287f70ec6 0x11433885d10c8e 0x114445741b7862a)) (q (w 0x10c45988c7036e 0x6dc75e8676836f 0x27cc03d807900fa 0x22cc46386470fde) (w 0x1fdc38285af0086 0x1142e8866f0c8e 0x2e2444f4043918e 0x43c08980b905b2))))) (q (q (q (q (w 0x1fc452c8099012e 0x355c4cb41b78c8e 0x9343388d951ae2 0x22bc5a68aef0da6) (w 0x209424c84951156 0x17c42f78529011a 0x1e943f887ad008a 0x10c45d86470ff2)) (q (w 0x6dc15a80ef118e 0x6de46382b501de 0x1b1224ac24b0681 0x16945e645af8a0a) (w 0x1744337809d0136 0x22ec02285db1186 0x27cc28246d38086 0x1f4e46386470fde))) (q (q (w 0x64c2928e0f1de5 0x217c04687d312fa 0x1142f885ef0bb6 0x226c3fc87a514a2) (w 0x1eb43698543036e 0x14a446386470fe2 0x1ae23e9c0431176 0x23441287d30b5e)) (q (w 0x1142f885ef10be 0x273c58787ef13e6 0x64c3f887ad0da6 0x1fec35681b71136) (w 0x231c02188bb0c8e 0x226c0c980450116 0x191c3fd86ad036e 0xfdc6af408b918e)))) (q (q (q (w 0x64c36985430116 0x1eb429481b71136 0x191c3fc87a50fe2 0x22e46380431176) (w 0x22bc267836f1425 0x11ec1c388ab093e 0x2aac6f181931136 0x191c3fc87a50fde)) (q (w 0x15e450a889e836f 0x11ec2a883871156 0x6440c586c50d72 0x127e42f808d104a) (w 0x1a8c3bd86b708f5 0x29c22d7c85f011a 0x27cc2d786b7862a 0x8c0db849f0a4a))) (q (q (w 0x1fdc38287ef1556 0x230c33785d10c42 0x1142f785f10bb6 0x22ec32387f90f4a) (w 0x22cc27888c70086 0x1adc36240238116 0x22ec61b8c088087 0x70438d878a8117)) (q (w 0x34c1c3889f0906 0x44c45585770172 0x128461b8661022a 0x153423b8099012e) (w 0x3a1473f83cc836f 0x2e2c45584a30aea 0x230c0db88af09a2 0x25c03e854d0bb6))))))) (q (q (q (q (q (q (w 0x13c423b8045013a 0x6de15a802305ba 0x13c424fc4d117cd 0x18862508e228b5f) (w 0x16941be85af115e 0x26c2b486390abe 0x3ab445346d3813a 0x78a3e9c9e50e37)) (q (w 0x81429789cd0df2 0x1e3c3d687050a8e 0x34c060847f0f16 0x2ddc0e0810d0212) (w 0x217c04c8097104a 0x207c45588af06da 0xa4c2f184f10572 0x175445f87d3113e))) (q (q (w 0x26dc16e86d31186 0x174401181b71176 0x42633782b5008a 0x13c445784d10efd) (w 0x26020dbc1091136 0x6dc045856f08ae 0x8c02285d1056a 0x150459d408b88ee)) (q (w 0x1d843ed820b1ace 0x14943d087a30e06 0xfc0c98293088a 0x78e32b82d0836f) (w 0x157c369c4550745 0x1c6a3e9c07d0ad2 0x22fc357873f1692 0x1f4c45d85e5070e)))) (q (q (q (w 0x174444f81b71186 0x226c2788477008a 0x8c04588ab0212 0x72c51c85448e37) (w 0x18e410c81b30b4a 0xe1c46185771672 0xb6c45d85db0a52 0x27404d8097136e)) (q (w 0x8c02285d1056a 0x264a3e9c08b1156 0x16942d7499389e2 0x15a42af863906fa) (w 0x22bc46189931176 0x1f4c44f871b036e 0x42444d808b1156 0x174404e809b09e2))) (q (q (w 0x41a045c0450046 0x64c3b386e7018e 0xae4011808b1392 0x15a42af4109856a) (w 0xec4222837d1186 0xfc1b681091ace 0x1142e88df51156 0x8c04589c91166)) (q (w 0x1fd2084c2b50572 0x281c2d2845908b6 0x22cc2e8807d00ba 0x179445f85290116) (w 0x11408488bb09a2 0xf341a783788e37 0x125c2ba8e850fa7 0x176c461871b1156))))) (q (q (q (q (w 0x17445781091176 0x8c022809d012e 0x227c228808b1166 0x2dc2084c08b1166) (w 0x19844d284931012 0x2ce42d281b30a8a 0x14a446185770c72 0x26dc16d88bb0bb6)) (q (w 0x8c04588b30212 0x26c15a80450ba2 0xa744d14023813a 0x22e50c82c4808b) (w 0xdd2084cc8b14e1 0x31ca15ac47508aa 0x17c41bac67504de 0x3afa38dc6c508eb))) (q (q (w 0x17f456247f581ba 0x268e2958cfa9327 0xdf41cd8ce91165 0x181c345856709ca) (w 0x2aac4d188bf1393 0x264c46186510fde 0x21024fbc0231196 0x14ac2a487ab1556)) (q (w 0xdf430388bf0b6e 0xf3c1e6856106b6 0x2ea424e856f1166 0x27404b89f7118e) (w 0x8c46589931186 0x150c73682ba942b 0x22fc14985b70a56 0x8541ad8607113e)))) (q (q (q (w 0x12742b783cf0ac2 0x230c04e809b012e 0xaee01188cb1326 0x1fbc55589c91421) (w 0x6cc15d88c70ca2 0x232c1618303142a 0x1d3c3c542bb8046 0x22fc240852b1393)) (q (w 0x15842b1860706fa 0x232c5d4856f1166 0x6fc0ef4a158046 0x13cc3648da30df6) (w 0x234412847f00c2 0x189a0dfc19d10be 0x227c45f82010b4e 0x159c2b985d10c0e))) (q (q (w 0x6fc459839b0ac6 0x1fbc4fe87db1556 0x27dc32887f10fee 0xc0c4578a15118e) (w 0x153472b82c30576 0x232c0e589931186 0xd6c1e741bf8046 0x1e2c3d68bf50a86)) (q (w 0xdf445f84810b4e 0x22cc2b085630c0e 0x27404b8ba90ade 0x8c46589931186) (w 0xe6c24088b28577 0x181c50849f786fa 0x2aac4fb8a158ace 0xaec46386510fde)))))) (q (q (q (q (q (w 0x232c0e581bf0c82 0x1f6c5a041bf8046 0x22fc3fb85a71346 0x17443038651113e) (w 0x158c2b388c70ae6 0x374459839b1752 0x232c0e589931186 0x27dc2b142bb8046)) (q (w 0x1fec32588c70ade 0x6fc396872f0de6 0x1f620dfc1cb0576 0x22fc2d386271c6e) (w 0x158414985d10c0e 0x230c4db856f113e 0xaee01188cb1326 0x28560118a151195))) (q (q (w 0x28544fb80d307f1 0x1fbc3fd8aab0d5a 0xaee15d88c70c96 0x6fe0e581bf1146) (w 0xeb435e81c30a8d 0x23441285251bc6 0xa547098996875b 0x10541a08b0f075e)) (q (w 0x1dc4ea8423083e 0x1ce41d6816b0642 0x1bdc37d89cd0e26 0x9bc0f086f90dfa) (w 0x4144ce80bb1602 0x2c7416b80d30202 0x1d8c52887a50d5a 0x1fec3d68a590fb6)))) (q (q (q (w 0x19443f887f70ff2 0x217c04688250326 0x22ac15c81cb0a9a 0xcea0f0c023037e) (w 0x34c16b826f8606 0x1fec52886ad020a 0x72c0c986510ff2 0x6fc45581e1007e)) (q (w 0x1f642db8c3483c3 0x230c22283b30ec2 0x159c2b0837d0ad2 0x26dc44f803f0396) (w 0x6fc45581e1118e 0x2e43f082b4875b 0x2bec083820b115e 0x1f643d786e30e06))) (q (q (w 0x1114149852b0c52 0x17f430388c3117e 0x64c01f83ad0ba2 0x78446389b7113e) (w 0x2fdc01188cb00ba 0x22da083c1bf1156 0x37462e81e188a6 0x2bec45784511166)) (q (w 0x1e403e87af0f1a 0xe8a1d6c52b00f6 0xeb43ec43f9802a 0x22fc22285a70c4a) (w 0x17442fe86071186 0x41c45181bf1156 0x231a1d6c0231196 0xecc325803f177a))))) (q (q (q (q (w 0xdf42b087611496 0x11140e583ad0ace 0x1a2a20ac1bf1156 0x64c29284e504de) (w 0x1e841d687431196 0x22ac4618445082a 0x1512137c023037e 0x22ca0cec52f033a)) (q (w 0x25d220ac4511082 0x23441280d901aa 0x10f41b08aff10be 0x1d8c52883b30762) (w 0xfc32687f70ff2 0x227c46381cd03a2 0xdf4137856d0ad2 0x72c1d685670ac2))) (q (q (w 0x41c45181bf1156 0x3663468bb081ab 0x19343fb8705040d 0x364463803f01aa) (w 0x199a083c0231196 0x41c44f856d181e 0x231c32887f11446 0x41e01188cb01b2)) (q (w 0x1e943128b5b0a49 0x19443fb87f90fb6 0x232c2db86930326 0x230c32284450046) (w 0x365c2ce41bf820e 0x1c143a28b1883a3 0x82601f82930412 0xd541d1845907d1)))) (q (q (q (w 0x174303859b0abe 0x134463f426f80fa 0x1b4a20fc36d075b 0x2e415a442380fa) (w 0x1ebc3718bf50202 0x157c2e886250fb2 0x114445980dd0846 0x22fc295841f115e)) (q (w 0x228c54385cf04de 0x82444f8571136e 0x11140df88c70326 0x1741d481071186) (w 0x2fdc01188cb00b6 0x131c0f0410181aa 0x1f445f852b18fe 0x364461807b00f2))) (q (q (w 0x27404b83cf06b6 0x404455856f093a 0x365a083c0231196 0x181c2ce85611d5a) (w 0x15bc06c85cf020e 0x232c03d805b00ba 0x41e08088ab0046 0x1a2c0d782bb0661)) (q (w 0xfa428887790b46 0x1144756845308ae 0x1ec03c807d00ba 0x232c30381011156) (w 0x2c520dfc4550046 0x19443f789870fea 0x41c46380d51146 0x17f42b586388413)))))))) (q (q (q (q (q (q (q (w 0x30142a288c30b4a 0x8c465809d0136 0x227c4f881c10a56 0x22fc10482bb03da) (w 0x22ac08388c7037e 0x1f4c1e741078202 0x25c02e856f1336 0x284446341bf813a)) (q (w 0x41c08088ab037e 0x12a41bc83ce837f 0x1742af8a6b072a 0x2af2104c09d012e) (w 0x8242b9889f0382 0x40445580fd0c8a 0x181c08388af018e 0x82601188cb037e))) (q (q (w 0x3aa2137c4d11409 0x19042a287b50e12 0x22bc06a81c104de 0x3644618a87020e) (w 0x8c4658209118e 0xb145c989f6820f 0x26dc45180dd053a 0x22cc2af8107113e)) (q (w 0x8244638ba90ade 0x8c46581bf0c0e 0x35608088ab01aa 0xf2474383871155) (w 0x2c8c45983a701ba 0x7f410780150cb6 0x25c03d807d0396 0x35445d8529013a)))) (q (q (q (w 0x33a080c8a306b6 0xdb445782b508ae 0x854426857b1156 0x26c04b805900ba) (w 0x40616d8100819f 0x2344128e511955 0x1ee45118a5910be 0x28241b083870aae)) (q (w 0x15ec59188ab1166 0x72c080865d0cbe 0x70c0dd889f019e 0x6cc07e8bf7176a) (w 0x14a42db8543146e 0x22ba080c0d51176 0x1f426884c703c2 0x231c57b807b00f2))) (q (q (w 0x15ec59241018202 0x22bc27088ab079e 0x27404b8b2308a2 0xd6c06a88bb0a52) (w 0x22bc3798414820f 0x22ac2ab836d0f7e 0x14a4329857b17f2 0x37477041bf86b6)) (q (w 0x2ce41e488a31156 0x227c06781cb037e 0x3f404e8097176a 0x22cc5fb835b0366) (w 0x40430f8693020e 0x16dc51b85290a86 0xe9a067c0d51176 0x41c03e80cf06ae))))) (q (q (q (q (w 0x150c080861f0d26 0x22ec2db8a370a52 0x2dcc3ac40cf81aa 0x170475389970eee) (w 0x288c3d28af10b86 0x191c3f887f913fa 0x33c0468825118e 0x18fa080c8af09a2)) (q (w 0x27404d863d0bee 0x2bd2083c0231196 0x1a3423981070aea 0x14a401188cb0202) (w 0x33c46180d51176 0x330c1e34101915e 0x2b9c3c541bf86b6 0x22dc1c384c7082a))) (q (q (w 0x1f422884531166 0x35445d807b00f2 0x150a0f0c8bf0202 0x7844558455037e) (w 0x14a404e809700fa 0x16b408080d51176 0xa520dfc7e1117e 0xd044cb82670e2a)) (q (w 0x99c14a41e18676 0x231a104c33b0682 0x139c54684c714ca 0x114c4598873116e) (w 0x1ec03c807d08a2 0x9be76d8520841f 0x1e94356833b0606 0x6fa15dc80b101a)))) (q (q (q (w 0x33c4618101041e 0x39f2080c0231196 0x11cc2a241bf871a 0xbca107c0231196) (w 0x229c34588b7097a 0x19a44ea8b1d098e 0x16c02c807d0602 0x17dc2cd807b00f2)) (q (w 0x288c52c86ad117e 0x1fc43fd85a50b5a 0x1a344638647168e 0x33c4618101041e) (w 0x22ec29480231196 0x25e4461405981aa 0x191c463807d8d1a 0x20243fb80231196))) (q (q (w 0x311a067c059134a 0x11cc46140d58b6e 0x40601188cb0b6e 0x33c0808dc500b1) (w 0x33e1828b4280b3 0x11a2107c1e5059d 0x114407d436193fa 0x404576441588ae)) (q (w 0x2bb44634423918e 0x16b41bf863888e7 0x232c04e809b0b4a 0x167204ec4730046) (w 0x1b5c065437f8472 0x1a8415184d10953 0x324c15882b70cd2 0x170c02c808d104a)))))) (q (q (q (q (q (w 0x1fc452c8a230b82 0x147225ec8c70ca2 0x1c5c35982090082 0x19a463186c1132e) (w 0x170c02c808d104a 0x1d8c3f88a230b82 0x19443fd86ad0fee 0x227c2bc88ab0a82)) (q (w 0x11cc46384bd0382 0x1a4a046c8c3013a 0x236211808d0c3e 0x25c03c8415021d) (w 0x2ca475140798132 0x232c3468bd48133 0x276080808d0046 0x30c2080c7db1869))) (q (q (w 0x22bc455841589a2 0x16444d84a10946 0x36b43364423811a 0x12f616f889f08e7) (w 0x226c45780ad09a2 0x234211809d00b2 0x2e4431451d9186 0x34b44518079053a)) (q (w 0x226c46184230a3a 0x1e604e808d00b2 0xad445180b9152d 0x16444d805d1a5a) (w 0x1c8c0e0857517ee 0x36445d8bb50f6a 0x15dc44f80231196 0x27403c8107011a)))) (q (q (q (w 0xad427088ae856b 0x41c2ba88ab013a 0x1e406c88bb0a52 0xad601188cb011a) (w 0xad42508b6f115d 0x22ac5da87b31416 0x15dc2ba88bb113e 0x232c03c80d9020e)) (q (w 0x23402c889b0046 0x39cc44f4079813a 0x226c25e80ac81b3 0x230c211809d00b2) (w 0x1e445784d10d1a 0x2b601188cb011a 0x1e2083c52909c1 0x23401188cb00fa))) (q (q (w 0x84c75681d080fb 0x18940d988bf0ba2 0x22ec22289cf18b2 0x19842bd85711156) (w 0x26c04b807b05be 0x173c04e80591136 0x230c211805b00ba 0x8c46580790d1a)) (q (w 0x201c3d7808d015a 0x36403e88090fb6 0x8e04e807d100e 0x2ab202cc4f51525) (w 0x176188805b9396 0x196a03cc327059d 0x131c28f407b890e 0xc6c67b407d89d6))))) (q (q (q (q (w 0x25e277847a811b 0xa4c52c87411631 0x27600688388137 0x2562056c02314cd) (w 0x208206cc8f703da 0x8c005800f001a 0x23f2109cac703a3 0x3c3cc42b59862)) (q (w 0x108e011800d0016 0x365a25ec0b31cb1 0xd1473244e184f6 0x18fe2988b448a3b) (w 0x3452359c43719b1 0xd24685434b8696 0x1ce62958a8a8da7 0x39723a2c84b1aa1))) (q (q (w 0xc46a74759853e 0x1f4e33789e48ef3 0x17a3f0c0331d01 0x7c78a405f803e) (w 0x137403384de803f 0x1854044861689bb 0x16c62d88b4e89bf 0x39c230ac5871991)) (q (w 0x39cc47846178b4e 0x209665186648feb 0x279c01c803705ad 0x143c679800d0016) (w 0x17dc4a248398046 0x21062d685b71286 0xa0c04ec0230139 0x217e1ad83ca909b)))) (q (q (q (w 0x224a439c17d0801 0xde244dc5a50b36 0x227e1e583cd080a 0x1a1a451c7e108f5) (w 0x183434248a78c1e 0xcb445348ab8a1a 0xbdc0d781f8914f 0x11c08848af85b6)) (q (w 0x65e0ca819702a2 0x2eea459c1e9059d 0x14a463f48bb9b66 0x236a45fc9351272) (w 0x14a42a148c39dca 0x8c0058004918f 0x232e1828b00800b 0x138a4bac5b71235))) (q (q (w 0x5f419844e380ca 0x26de40888e49337 0x23ea4fbc1c111cd 0x246c473891701aa) (w 0x28461528acc81ab 0x28561b683871551 0x1d7a50cc3870c7d 0xf9c1d14a3986c2)) (q (w 0x9cc20e83d894cf 0x1d2c33b86730962 0x1e3423d4a8793e6 0x295652a8cd09517) (w 0x146c0a44a978cce 0xf6c09180bf1bca 0x1c343a88b1b0486 0x10fc1318cef12e6))))))) (q (q (q (q (q (q (w 0x189c1b3819f048a 0x31fc59385450c4a 0x1ebc40585ad0a56 0x20043a587db100e) (w 0x20243e489c11376 0x19ea05fc4d115ca 0x2b7a0a4c74f1026 0x301a122c52b09a2)) (q (w 0xd843cf43db9916 0xa6233dc36d1746 0x2e342af4aa9849e 0x2af621283fe955f) (w 0x2f42562c2df1971 0x180c3424ac789a2 0x12c40b28efa95bf 0x68c6f544b5896a))) (q (q (w 0x5042d486b9106a 0x33dc17582e907f6 0xa9433486671c3a 0x261c3f887331446) (w 0x5063fd86ad0fde 0x32a2571c70b0d71 0x2b9e35c86c5053a 0x1a2a577c2910671)) (q (w 0x3c416b4af18c26 0x27662b989d895eb 0xfa257bc5710ac1 0x2eba57cc42d06aa) (w 0x1b6257dc9a9102e 0xc1460146d58daa 0x2c0078794963b 0x8ea591c023001a)))) (q (q (q (w 0x8ee2d0859b04fe 0x31ca592c3110cf1 0x151a59cc679173e 0x2d0629481c11882) (w 0x15825a1c181196d 0x8c169856310e6 0x8c0078db690e7 0xf142518048968b)) (q (w 0x2d36011856f0792 0x19225a7cc251691 0xc444b241418282 0x1a1c42682d696df) (w 0x2dde2d68c5496e3 0x8c284850b07d5 0x8c0078d6887d7 0x2e9e16c8d4896f7))) (q (q (w 0x25b25afc52b16bd 0xec2b2496d853e 0x274005800f001a 0xe642b24ba98046) (w 0x2ec62b585ff175f 0x1b825d9c1c30561 0x8c03546e18046 0x1006011840080d7)) (q (w 0x122025c0230095 0x8c4e240498046 0x171601185c4938b 0x3a547c023151d) (w 0x8c005400f8046 0x36011800c8017 0x172a413c023104d 0x8c41845cb8046))))) (q (q (q (q (w 0x8e011883c9063 0x73615381cd1d95 0xf6633a8a4307b1 0x159a41ec387171d) (w 0x2ef6308868b0866 0x14ac58385ad17e5 0x8e4518894297ab 0x11543f48453127e)) (q (w 0x1fc4511845108ae 0x16946464be78c96 0x24fc51889430b3a 0x28c442086669463) (w 0x28c62db8c8c9083 0x288c22884531081 0x21065f3864b0fe2 0x25040b584ff0e35))) (q (q (w 0x17442fa86750ce6 0x1704266859d0d72 0x19a44a185a50b86 0x21f44218b070cce) (w 0x26a43f88a231162 0x192c3f789f30fee 0x2524229893f17ce 0xcd20b5c4511082)) (q (w 0x159c66f84cd83e6 0x250c4a089c315f2 0x19c2e885d50bb6 0x5e4181813b0cea) (w 0x11543f482f505e2 0x2514229894908ae 0x100c2e7471b88a2 0x2fd64e1859d04be)))) (q (q (q (w 0x98c4b9870d0485 0x164c28084ff0c4e 0x14ac2d38b650baa 0x2934188890089ff) (w 0x21c04281770c3a 0xc0c17b814f0276 0x250c5fa85d10cea 0x5ac4a2871b09fe)) (q (w 0x21f45f388411292 0x66c229893f1162 0x114422b84550fd2 0x1f6c3f887c505ce) (w 0x192c3f789f30fee 0x66e1ea86c682d7 0x7943f783831201 0x72c18587d30c92))) (q (q (w 0x19246c382e88707 0x14c44b643d58616 0x1c36309868689ff 0x23b43f881e71a05) (w 0x1c6e14f8d310c92 0x5ac48981b313ad 0x15cc1d1484188a2 0x33f45de833d0ac2)) (q (w 0x14a429589411286 0x1fc4174874f0606 0x291c32488ed0e6a 0x1c6c0d8821d1a62) (w 0x115c22a87e9053e 0x2104228816b1226 0xf5410e81b08e37 0x1c6c4a4829f0706)))))) (q (q (q (q (q (w 0x244c22b84550fd2 0x5ae420845102d6 0x50211ac2350019 0x34cc2b14383860a) (w 0xa4c70c43d58ac2 0x17945d68b368e37 0x275e1968af09083 0x316a59bcc6f1675)) (q (w 0x19825d6c49d0aea 0x2f9e2bd849d05b6 0x2fde16e82db0091 0x297619c8a5d0561) (w 0x2fe622f84610f31 0x300e2d1825509c1 0x92c13481451bb5 0xce419d86670cd2))) (q (q (w 0x5163a18807102a 0x12125c1ed05a5 0x9a662686870c06 0x302630886130009) (w 0x303e0fa832d059d 0x159260ac4270745 0x294c0814c378ae6 0x3232081c03f0ca2)) (q (w 0x18343454a539446 0x85c12b829a9883 0x28843a042578432 0x1a4c3444c479602) (w 0x324e2638bc898df 0x3c005800d0fd1 0xe84005803a8fd3 0xf9c11d4cab873e)))) (q (q (q (w 0x18d412d8298995b 0x18240024cb78c7a 0xa140064cb98c16 0x1f72661c4370302) (w 0x159a664c00b001e 0x21342b14cd9873e 0x2df61978b7c99d3 0x2bd46048cd9006d)) (q (w 0x302257acb7d05ae 0x17f46d24cd981e6 0xcbc07582d499e7 0x33f6219868a99f7) (w 0xb525d7c611175d 0xcbc0074d0383d2 0x6ec34a4d0b865a 0x34c671f82ea9a2b))) (q (q (w 0x123c66f4d338cce 0x123e0fa82d715ea 0xbdc5a182530479 0x169c7374af582f6) (w 0xa040fb4b43980a 0x30de1cd8c369a9f 0xc82694c11d1a51 0x64c70a43218e76)) (q (w 0x181c535473b8322 0x355e2658c2e9aa3 0x22ea6afcadb12f1 0x3466448bb8a62) (w 0x74c2f485549993 0xc5c18c89729acf 0x5f40bb82f6862f 0x1ac1f088268633))))) (q (q (q (q (w 0x35a62e98c74904f 0xddc20283b70871 0x251a6c1c45306f2 0x191c48588e1008a) (w 0x1a5a6c3c7270fe2 0x43c34bcd871126 0x11640ca80d101f6 0xde417e806713de)) (q (w 0x114c1e080150022 0x1a4c536857d0786 0x142419380870606 0x262e14e898a8afb) (w 0x250c6c3c4d1185d 0x2a826c5c931128a 0x15bc2bd82ef03f6 0xbf41bb80690982))) (q (q (w 0x15f4193808906f2 0x15f622980150a12 0x36565098c2f12bd 0x27cc4d286771995) (w 0x24e26cbc77d0f06 0x367e49e89371c66 0x19da6d1c52b19b5 0x2db26d2c965158e)) (q (w 0x152a6d3c7b31416 0x2c2449e4db39126 0x36cc3d58da713e6 0x15640d881b31b16) (w 0x360c17785d109be 0x5422c89ef0982 0x362e1ad857d05fa 0xc0c6d284d11b29)))) (q (q (q (w 0x27bc6c584e51b3e 0x362e2be835b05fa 0x191c4af8e2712cd 0x1eac4d289f30fee) (w 0x19dc54885429b2b 0x369627889469b3f 0x10e26c5c4531b15 0x24ea21cc9ef09be)) (q (w 0x24f226fc95f1b0e 0x137c4b14d8796da 0x365c6cf8d8689bf 0x310c27288930606) (w 0x367e30b89549b2f 0xedc2b78d970871 0xbf41bb840513de 0x15f400a835b06f2))) (q (q (w 0xe1c495457d9b16 0x21044ae4d8b92ae 0x2512420c96512ae 0x25026cbc96509e2) (w 0xa745a04da789e2 0x15f6229857c9683 0x259c47c8ccf1d81 0x36de6f689349b67)) (q (w 0xa645e64dbf92b2 0x336c4b34bcd8112 0x2f3621b8bcc9bb7 0x377e28486031b05) (w 0xe4c4d485551b7d 0xc0c0d881cb1b66 0x2a246ed43939886 0xbbc2e883930366))))))))) (q (q (q (q (q (q (q (q (w 0x310c18184c11b06 0xddc2b5857913de 0x15f417e8ddf06b6 0x15e46ef8bcd002a) (w 0xbf41bb8069080a 0xe4e2be801506f2 0x541c9857506ed 0x37044af43938afa)) (q (w 0x191c4d88cca8afb 0xb3454886149513 0xe4a548c95f12b2 0x704479439388a6) (w 0x310c5e6c5470c2a 0x36ce28484c09b07 0xbf403381390666 0x21c00a801106f2))) (q (q (w 0x237a1c9c3930112 0x24d2581c9391606 0x237a6dfc9370a62 0x15526e0c91b1bae) (w 0x5440684ddb8a62 0x31620a8c1110226 0xbaa62ccaa30f6e 0x224c2a14ddf853e)) (q (w 0xe4a709c7ad1bd7 0x279448e439388a6 0x5360a681389c2b 0x386604380890665) (w 0x388e197832d0019 0x34056827d0361 0x6040bc84c09c67 0xdda719ce331cb3)))) (q (q (q (w 0x1ab438d4e5d802a 0x43c2bd86968e37 0x18ec0ca80d10392 0x388c340850710f6) (w 0x3413b82850606 0x1a5e00881390982 0x336c43dca9112cd 0xa4c6b44a919886)) (q (w 0x1a5c22c851499b7 0x4e414284c10b36 0x38cc0348011001a 0xde417e8e5900ce) (w 0xefc1e183c1002a 0x167234bc3931cba 0x369a6b4c28504fa 0x19dc33a8d970bb6))) (q (q (w 0x1eac4e989949c67 0x25944868ccb03aa 0x397647c895b12c2 0x25726cfcd9f12ad) (w 0x23c2732c3ab059a 0x1eac4f98e651b3e 0x15d472e8c430a8e 0x337c0d98a910af6)) (q (w 0xa1419483230362 0x4d4177800d015a 0x2a464f783030982 0x367e4b08da312cd) (w 0x258c47b861712bd 0x19dc40a8a4b0c8e 0x15cc0d881b31b3e 0x8cc272856b0ade))))) (q (q (q (q (w 0x139451a8a888c2f 0xca418189ef10f6 0x37aa43dc181001a 0x397433b88150f5e) (w 0x15ec2ba84e51886 0xca4191861710f6 0x2a440c0800d015a 0xbf41bb89ef076e)) (q (w 0xe4c00a830306b6 0xcac00643938d2e 0x8cc0d846178652 0xe4e22983928d2f) (w 0xd3e1db834f06ed 0xdee1df840506f5 0x41a1dbc3ab12c5 0x24f4497895b199e))) (q (q (w 0x21ee4498666877f 0x2a2622f84610101 0x2cc07b814d0229 0x191c70987f0829b) (w 0x367e1c98a889523 0x24bc4b2852b083d 0xde26f5c93d12c2 0x2186007800b10c2)) (q (w 0x159c26887d10c29 0x2b434187e70f9e 0x36cc260800f0016 0x117c23080828fa3) (w 0xd6c43087d09b67 0xd3c19982fd1b66 0xe4c6cf82fd1cb2 0x108c0ea89948fa3)))) (q (q (q (w 0x15bc2bd8017168a 0x1fdc3238b7b0aea 0x2f7c3d589a513a6 0x2c1bb87cf0b5a) (w 0xc9c6d989e7001e 0x218617e8e5906b6 0x15ac32389b10c29 0x117c1bb87e30f9e)) (q (w 0x2c824d8c35b08c2 0x117c3e780171b2a 0xc0c1ad89b108c2 0x117c1bb49b190c2) (w 0x1f446cf89b10aea 0x3a843ee4bdf8726 0x3656230845f06ee 0x3652709c5711e01))) (q (q (w 0xe4c43089b117be 0x33423e8cd9f0fa2 0x114c3e848619bd2 0x26c604483308fa3) (w 0x34ca5efc61b03a1 0x329449c4d95853e 0x367e33484d1126e 0x1f763f18a350fb9)) (q (w 0x166a51acb9f0599 0x1a411d4b9f850a 0x36cc17e800f06f2 0x2e7e17e8e59173e) (w 0xede4b383b712b1 0xe4c3e88453173d 0x3976230807e973f 0x399626082ef0b41)))))) (q (q (q (q (q (w 0x25ae142896b0101 0x39a62ba856f0c39 0x13941bb80830fba 0x166c3418437001e) (w 0x39642308e6512d6 0x1f441c9830305fa 0x10221c9c453173e 0x11a449d47d188be)) (q (w 0x269450587f70c8e 0x1f441c947dd8f66 0x39844d286148727 0x25ae4af86158b5a) (w 0xba21c9c4530725 0x258a5cfc6691c7e 0x1a1271fc8f71686 0x276c4a24e61850a))) (q (q (w 0x399649189431282 0x2422737c9e5123d 0x32f2738c9070b52 0x259265ec5090c1a) (w 0x17944ae4bf197e2 0x17544aa4e7d92ae 0x368a73ece7d0bb6 0x37b449b4e7f8382)) (q (w 0x1f3a740c61512be 0x15ac7404e7f9cfe 0x3a061ad845306ee 0x2b62742c30b1231) (w 0x25bc5724ea18b5a 0x2392665c9611996 0x3a145384ead8382 0x35d403f4e859286)))) (q (q (q (w 0x27dc4f489169d7b 0x1aa4f4c9e5123a 0x4b609681331d7a 0x27a2099c2350b39) (w 0x15ac2bc859b0bee 0xd6c229837705fa 0xc4447d49e99d02 0x3af634986869d03)) (q (w 0x10c41a84ebf8c26 0x24e41d5893486a3 0x3b161d589089d87 0x225c763cb6d126d) (w 0x191c3f887ad13fa 0x114c768c89309be 0x3b864f4835b1db7 0x27dc4ba89f10a95))) (q (q (w 0x187270ac9e51c2a 0x7140d84ee3810a 0x3461980169ddf 0x27c64f8800b0846) (w 0x108c00683631991 0x2fc67058bf086c7 0x24121b1c00b06c5 0x246a619c917111e)) (q (w 0x30cc2ed8909111e 0x166c13f85a09867 0x8d421b84c09c17 0x15cc70a41398272) (w 0x142c6374e158c0e 0x4e40438e150c3a 0x166c2d08e0b0476 0xddc17e806700d2))))) (q (q (q (q (w 0x114c230840906f2 0x27a41c9835b1dc2 0x76c07087e08273 0x74466f88208477) (w 0x3856152890a93d3 0x2422770c30511fd 0x13444984ef3860a 0x3bee6708a889def)) (q (w 0x24d44988ae91241 0x7be0f782d69dff 0x3c0647e8ae91209 0x25ca785c3871659) (w 0x1fac48046998d32 0x23f44848905120e 0x3c4e77b86689e23 0xe1c5b689ff075d))) (q (q (w 0x9ac11449ff888a 0x23aa794c2ed05d6 0x1302795c8d51856 0xe21a8c68b06a2) (w 0x3cb616b809d03de 0x3cbe4a08b7911b5 0x1302619cc330ce5 0x36944b34f3182ee)) (q (w 0x3cc60bf8f309b4b 0x2442799c30b122d 0x348c48f4f3589a2 0x3cde3b287de9a47) (w 0xb52059c0b3006d 0x243a79cc09d000a 0x3ac0024f3b8616 0x3cfe0ea8c529e7b)))) (q (q (q (w 0x24d252aca550cd1 0x27fc4894f4189a2 0x243c48b89111236 0x23ac2db8b1293ff) (w 0x134449a89391e87 0x1e042344f459e6a 0x3c3445f4f47900e 0xddc2ba857b1e8a)) (q (w 0x23c245fc13906b6 0x20444784f0d90ce 0x22fe22988be9e8b 0x22fc2b7845306ed) (w 0x34dc47241398272 0x205464a48bf9212 0x3d2e0fa82ce9e93 0x204041807f06c5))) (q (q (w 0x3cc679880f69e9b 0x1872788cf111215 0x27bc041859b1c16 0x209e2fb88268c3b) (w 0x242a34bc6970019 0x11d43634f4f8622 0x3d4e324895e9ea3 0x1f9a4f8c07f13e1)) (q (w 0xeb27aac7e31bda 0x1f9c3cc80170a52 0x4d42858350875b 0x1e66268893686a3) (w 0x23ca7abc23905ed 0x236a693c95d1a4e 0x32944ab4f598326 0x3d7626889389eb7))))))) (q (q (q (q (q (q (w 0x24227afc3111209 0x14dc3644f6196de 0x20c03f8bde8a6f 0x16dc6b24bdf8102) (w 0x1f8c00b87970c8e 0x4e41ad8edb13de 0x15cc2b582fd08c2 0x25aa6b2c45306ee)) (q (w 0x2a461ad8c431522 0x382c65e89f10fc5 0x11841ad8a9113de 0x3b424f8c45305fa) (w 0x4e41ad89f10c3a 0xd3c17e837b08c2 0x3b1a30ecd6508a6 0x360c3d98a0b0c2a))) (q (q (w 0x114c1bb857906b6 0x3d5230acd650c3a 0x118409c861513de 0x1e5a30ac45305fa) (w 0xdda30ec7e31cfe 0x338430c47e38ade 0x27c634486870a12 0x2a462d48bf31949)) (q (w 0x324425d84390d2d 0x2704581443985e6 0x1f0c50585d11d8e 0x12ec3d587b30d16) (w 0xbcc2a18115043a 0x1954180819505e2 0x34444983ad13e2 0x310c0e4845308c2)))) (q (q (q (w 0x4e41c9835b06a2 0xde403480670fc6 0x15ec2ba83c30782 0x34630a845306ee) (w 0xc0417981350871 0x118409c83931e9a 0x19c1a782fd06f6 0xddc2bd81c90aea)) (q (w 0x1f8c068837900d2 0x279a068c4530c2a 0x1e5c16b834f9682 0xdc041807f17f2) (w 0x3444f78e0b0072 0x1f8c1bb82fd0af6 0xd6c22984610c2a 0x6c2068c1390726))) (q (q (w 0x7c40064139845a 0x10cc21b856685fb 0x2d942ea8a2e86a3 0xdee09a82f686f3) (w 0x19ca1c9c311120d 0x64410443ad9cfa 0xc5436287450e26 0x1a3454e43c1910a)) (q (w 0x10e63468c4c8787 0x237a30ac29d1cbd 0x24e47ae8909133e 0x2ab448347b3928a) (w 0x250a4cfc9f30fc7 0xa1a4f8c95515d2 0x1aec70f428783d2 0x2d947b04a2f8be6))))) (q (q (q (q (w 0x237254ec6770fc6 0x24a2581c93715fa 0x70447549f193e2 0x19cc2f287e29683) (w 0x142421c800e8fc7 0x24dc00488dc96cb 0x23ca5f9c92911e6 0x2fe63d788971ac6)) (q (w 0x201a65ec893102a 0x134447f4bf997f2 0x359616e8f309ac7 0x2c1a068c45f01a1) (w 0x14826c1c5ad1b5a 0x3cfc47e4e0b9eb2 0x39fe48788e9124e 0x3b464758b43126d))) (q (q (w 0x3b6e47a8dab1235 0x255c48481d51081 0x1c745dc484191ea 0x3d3622289209e63) (w 0x250c48081d51bb5 0x348a6edc8ed1282 0x1f440684f558616 0x97418040d188a6)) (q (w 0x138e03484e28fa3 0x2dea7acc5fb1d99 0xc8c0064f638016 0x142456f4f65864a) (w 0x2dec4c58b449ecf 0xca419589e70846 0x1344490498b8606 0x3da664f866896f7)))) (q (q (q (w 0xc9c194800b1315 0x3d3c4b3498b8656 0x3d842ed8f5e9e9f 0x4127b0c6770ce6) (w 0xa7c174416182c2 0x5860b481609ed7 0x1892074c0e9006d 0xada0b4c95d1a86)) (q (w 0x288c5834d4388ce 0x3dbe0e08b5e9edb 0x19cc7b6cf6d1025 0xdbc2e085429ee3) (w 0x3dd67538f1e9ee7 0x111c26b81910a45 0x36242924f77932e 0x265c3bd8973088e))) (q (q (w 0x13546574f7980ae 0x3dee1f0840c995f 0x3df601980310aad 0x1eb42e08efd118d) (w 0x3aec3344efd9446 0x1fec35687f11446 0x3dfe1fd85429d77 0x3e060e985f118e5)) (q (w 0x13dc4b98c63132d 0x2a145118f8389ea 0x26a47c085291efa 0x1eb46e98efd0fee) (w 0x13442934f858fe2 0x3e1404a8091115a 0x149a7c2c7f90f4a 0x3e143234f87888e)))))) (q (q (q (q (q (w 0x11d42e18f829f0b 0x3bf44d489f31656 0x1fc43fb87ef1446 0x21a444e88eb0c8e) (w 0x3e166db8f85105e 0x25cc36287751eed 0x3bf45498677062a 0x3df47c08d1d1ab6)) (q (w 0x26a44f987a5150a 0x1fbc3fc87ad1446 0x187c32487f10fee 0x14a47c285830752) (w 0x2a4c2e18f789eef 0x27cc3d28b2b08ea 0x31945118efd1352 0x1fdc3f787f91496))) (q (q (w 0x227447586470fe2 0x187c7bb882f10d2 0x3dde7c285830752 0x2d127c2c4130aa5) (w 0x350c2a34f898016 0x199c33488870382 0x1fc43d68a2314b2 0x3ddc47889350c92)) (q (w 0x244049833e910f 0x356c23a8f829a87 0x288c77e89a913e6 0x3dde3f887f70fde) (w 0x356a443c453110d 0x3e366e98f8b92de 0x17047b9896f1655 0x111c0c5852292df)))) (q (q (q (w 0x111c5ab4b2b92e6 0xe342a94b5792e6 0x1dec5ab4f8f8bde 0x5125abc057132e) (w 0xc4c7ba4f918e3a 0x1a627bac807028a 0x3e041b382a30192 0x2e7453086d1056e)) (q (w 0x7042948f750e3a 0x231444888571f1a 0x23dc4b784f509ee 0x264234cc93b0a52) (w 0x1b4415b83670546 0x264638e8a611c5e 0x264440a8a931ee9 0x224442b896f0a52))) (q (q (w 0x3e3449d8529118a 0x221c47b81c112b2 0x114c44389590d32 0x221e2f28f708d33) (w 0x2caa4c8c95912be 0x265c2098b2b8eee 0x35643f34f718a3e 0x3e4e26887e69eeb)) (q (w 0x1fc4031ca2300c5 0x17ec0994f958c8e 0x32b600a8cac8267 0x4ce76981330019) (w 0x21e4456883f1eed 0x191c51384d1126a 0xdb41b04f9788a6 0x1ee440983749f33))))) (q (q (q (q (w 0x1ae436285f11f32 0x13447a38d5b1d4e 0x14a427a84f712de 0x2314448885706da) (w 0x1a642bc892d12b2 0xdd62298f971276 0x11b24b7cf8b0b61 0x356c78f4f47855e)) (q (w 0x2a4c33b8d1d18ca 0x1e9454284751efa 0x288c77e89a913e6 0x1fbc3fc8a4b0f5a) (w 0x14a432387f10fee 0x108420b8c1a9f17 0xda435c86bb0be6 0x3a9c339867704e6))) (q (q (w 0x288c3b189f31ab6 0x1fc43fb87ef13fa 0x212c49389350c8e 0x15e430f8f8b1172) (w 0x105e2c383750d32 0xa8c34e83810699 0x1af43b483df0e9e 0x356c75381bb0d72)) (q (w 0x1eb451189d11ee6 0x251a1a6c36d0a52 0x24b4574838188b2 0x14a41c2834d0f16) (w 0x23144ac892d1276 0x12ac20b88571122 0x161c1ba86990af2 0x191c3f98f78869b)))) (q (q (q (w 0x21d454986730be2 0x356c631883b1152 0x1fbc5118efd13e6 0xdd430f86470fe2) (w 0x105e34c8579124e 0x23c45883870765 0xc54362408f812a 0x3df45498d5b1c3e)) (q (w 0x1eb41398529150a 0x19dc3398a231a3a 0x352c6d783c08843 0x116421089411ab6) (w 0x2aac3d286ad1a3a 0x1fec5258a231352 0x1fc43fb87ef0ff2 0x19cc33b82730c8e))) (q (q (w 0xdd434c81ff0c3e 0xd321e0ca0d082e 0x1e34574434d88a6 0x10864438928882f) (w 0xdd41a683c11321 0xdd62788922869b 0xb321e0c3150e89 0x24c1a042cd9e76)) (q (w 0x2d8c26046998122 0x1fce1e884c08d77 0x2ee2443c29f1591 0x259a4c8c54713f6) (w 0x49a4e8c34d148e 0x67c17482ed0612 0x24f2176c0010556 0x201c33489fb89a2)))))))) (q (q (q (q (q (q (w 0xd36229834d13a2 0x1b143bb818b1f0d 0x167a4e8c6b9132e 0x2512506c63b07fe) (w 0xeac49c4b638756 0x318c23a8f1e9837 0x27cc0a28a931ab6 0x3ddc5118efd1352)) (q (w 0x1fc43fb87ef1496 0x2304429888d0c92 0x178c7c144758756 0x199428b84d50c4a) (w 0x1fdc51187db1ab6 0x22e432385b70fe2 0xf0228bc84b110a 0x19dc26a84d70bc6))) (q (q (w 0x356c33286731daa 0x1fc43f78a2313e6 0x255c28b86470b6e 0xf061a683b708ea) (w 0x25942db8aed076d 0x2c921a6c3c1069a 0x17c2a143c189e2 0x17a23ac529139e)) (q (w 0x2c340ee45178182 0x1a5237bc6f70d8a 0x994313405580aa 0x26a43ed85df18e6) (w 0x2c9600587e684cb 0x36be1958617001e 0x17dc03583e10b35 0x3c7e28386849dab)))) (q (q (q (w 0x3dde3438f671c45 0x3dd27bccb7b0cd1 0x17dc6ba845f08c2 0x36cc4c54f83869a) (w 0x209a4c5c34d19da 0xcac7ab4f8780ce 0x945df4f8b8266 0x167411b800f168a)) (q (w 0x118428585090bee 0x4bc1a68f8b1316 0x29647c1834d1daa 0x262e32587f11446) (w 0x312433482e91e69 0x33b410e8303065e 0x3dd4099850b0b3a 0x32b439985f708c2))) (q (q (w 0x192c3f88a231f06 0x287a4c5c34d1316 0x117c2308b459f26 0x32b61958133177f) (w 0x142c230800f1689 0x167411b8ced0a12 0x191c3f88cad0b96 0x1fc25a2c34d0bee)) (q (w 0x2fba5dfc647177e 0xcbc41381571892 0x4cc6ba812d02e6 0x2f8c7bd845f177e) (w 0xbec31980d10bee 0x191c3f88a59168a 0x345470f40d1869a 0x3cd433385c313aa))))) (q (q (q (q (w 0x117c7ba809f0cd2 0x384423f802f157e 0x141c68e81331e26 0x34467684e50a16) (w 0x296455587a51ef2 0x1fbc3fc8a4b1446 0x15e41a686470fe2 0x1a12068cb451316)) (q (w 0x8ac7c3412d8bee 0xa5c31d8a0d0896 0x4cc22f8f750016 0x288c09685090a16) (w 0x262c2bc86470fe2 0x114c1a685f701a2 0x172c04040d19f2a 0x3e4c336412d8652))) (q (q (w 0x16b46ac893682af 0x288c229822b8cce 0x34417dc6470fe2 0x660c9801881a3) (w 0x1fc4319ca230455 0x244c574890e904f 0x2044475498b922e 0xc9c1348b70941b)) (q (w 0x22e404788a884d3 0x2afe5658668811f 0x2d162bc8ae91259 0x199c17485a51ba9) (w 0x251a5dfca230e66 0x3d9c7b14b45968a 0x1a1a5f1c32f065a 0x1e045b94bef8c0a)))) (q (q (q (w 0x36ca656c669100e 0x3b5c4e84d158266 0x103c68a8f531ace 0x242c197832d1ec6) (w 0x15e447b8f3f1ba6 0x187c1818f27125a 0x1ca4462889110ae 0x202c3d28a4b173a)) (q (w 0x1ebc7b9880d0d5a 0x24742688669100e 0x2746318893b0a52 0x111c67684e50a3d) (w 0xaac58d87771a2b 0xd9c56489df014a 0x251c5b6846b06da 0x187c31689d118f2))) (q (q (w 0x1e04400889110ae 0x202c3d28b9d0f1a 0x19a440387af1ee6 0x24ec294891d09a2) (w 0x1ddc5f18d148c5b 0xaac1528b1b1216 0xd9c56489df014a 0x251c5b6846b06da)) (q (w 0x1e947b9862d08b2 0x1ebc3c0878d173a 0x19a440388011016 0xd34229893b09a2) (w 0x14a444888570c3e 0x18b6068891d12b2 0x23da3bbc2a51889 0x24b43d78579176a)))))) (q (q (q (q (q (w 0x16b45978107100e 0x114c49d8ed312be 0xcac7b189590c62 0xd34068862d0652) (w 0xca41958f631ece 0x33b4068834d0c5a 0x18c46264579869a 0x2d1447b49d19eb2)) (q (w 0x199c403878d1ce6 0x13944af85ad12b2 0x15e41f589d10a0e 0x346068834d0c5a) (w 0xe1c79f89ab1659 0x19c20586ba8af3 0x26ae06886928c5b 0x2a624e8c1790d15))) (q (q (w 0x3a2a5a2c9571e82 0x55c5f1c00b001a 0x44a0abc00b001a 0xbfa63cc17302fa) (w 0x2c72129c6e104a6 0xcbc0ab42ff854a 0x22b40a041579a16 0x13447ae8f351ac6)) (q (w 0x2d143d68a27150a 0x18340ab87f11446 0x191c3f88a230c66 0x1a14181828508a6) (w 0x26ac068834d0d12 0x55e1f288288283 0x20a64d586850699 0x333212ac3e504a9)))) (q (q (q (w 0xcbc63749ab8a62 0x2d162988886963b 0x2462660c60d1981 0x246c48789130fd6) (w 0x21430c47eb922e 0xfdc7bf4ccd810e 0x23fc57988ce99db 0x98c0ad870e9a2b)) (q (w 0x28c131c3390676 0x359e196868a8e1f 0x25124d8c0871361 0x237a6bac9410ba6) (w 0x23726eac93915fa 0x2bf44684e8b8326 0x2bf44664ed39222 0x2dd44734ed591d6))) (q (q (w 0x255c5a2895c9ea7 0xa342ef8c749eb3 0x242c15286d09ee7 0x199c1828d309eeb) (w 0x13445664d31854a 0x1f763ee84749ef3 0xc2408c82a31a65 0x1dc402b86a30006)) (q (w 0xfc41a284111dd2 0x1f2411286251356 0x2a447b982910fb6 0x199c63a880912d6) (w 0x14a4462889110ae 0x257c2d389590ba6 0x4663e187d48007 0x11ac3e1c0c90a2d))))) (q (q (q (w 0x26ac08b87f28fab 0x1b3439b87c91bbe 0x3dd239bc29f0c86 0x16dc3338807163a) (w 0x14a4068891d12c6 0x183c3068f6312b2 0x1fce0a08829069a 0xa414c9d30e7d)) (q (w 0x3444b1891d0fe6 0x36d2001c4ab0282 0x1f844b985b11aba 0xc243d5877d071a) (w 0x1cdc44388bb060e 0x5062d38529053e 0x397a39bc9ad14f5 0x24142d6836d054a))) (q (w 0x23aa3f9c935124e 0x15e649088ff0af2 0x26a43978a5b1cfd 0x1ee245dc6cd0c86) (w 0x24c46ed836d06c2 0x1b0c5d11246 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9150634525731852083386),(2,113261375897751),(3,6174498852),(4,46734143463449),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,1261055728110739476),(15,188186834760201105790816354310),(17,69823399079013472785457310),(18,1148524568480202803),(19,267919925828286292564210884132610034374600720658776068),(20,188022595969094),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,963232807665663901731551051782),(34,1396163717401862169),(36,11275534473),(37,13423018121),(38,13423149193),(42,21545397986827323098018418830287816871371842878897428843511812),(43,15089778950057228369924),(44,210015244574799),(45,572008833883758617),(46,69825297047577),(47,25692219484141622464217094),(48,188022327468054),(49,3416301),(53,13691617436),(59,14942214005766452543494),(60,1148520721666203814),(61,1153058409375523015),(62,193522570059856),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,16624574878776999966588936),(70,1396185707433091110),(71,1477307135977652241),(75,188022327468102),(76,1715933584395001897),(77,169882130128921),(78,113261375971486),(83,1540282755445907475),(85,25502113877),(86,113262516822174),(87,14228349077),(89,106663500800151),(95,279807698286521398665425240068),(101,10182981046451145187346),(103,170428262178838),(104,1117025214377279707),(106,8855473085561676562490),(108,9150409311109021220904),(114,10256632915856673923090),(115,10256777031044749778962),(116,873798943896707223),(122,819742003801809042),(123,963857191877664914),(124,963870386017198226),(125,963870386419851410),(127,127242910916704578211946521),(128,1914091971287842857),(129,4464440851152175808532),(131,59380540809289),(132,69826236833854),(140,3023211),(148,227057674674231),(150,77077802709064273244840082),(153,8892393622247377756318),(156,842268249215500451),(160,20280788598044247297277121449663653143218202132484),(162,15495837013154633662468),(164,4685968444563615367218),(166,4381530368947414688892457042763912),(168,65289816507423682427240584),(171,8855509141299213754572),(176,1261060124546637832),(177,4650225346454036132294450151119633031211565060),(180,111230030895653536008077418),(181,14295179350),(182,125731753507048062728749078),(183,195717969240100),(184,1153061708514517055),(198,1085498367583641769),(202,10805821596),(203,65289410679062857648423062),(204,10805805208),(205,145655974592827369775372087065332959723524),(206,195720317820963),(211,8781695141206178521257),(212,124825206662251983023669283),(219,508958439838654489),(223,12618036865013010325529),(227,11544076450),(228,11544101029),(230,1396185707164540963),(232,1071983718733037726),(238,10846928735012546469922),(239,10847144907794660253730),(240,6490648394708548527162717735354372),(241,9482747969503688581270),(245,1071984270166581417),(247,855784546259722390),(251,819750800968704162),(252,1035923583082487970),(253,1035927981531660455),(254,1035927981531652258),(257,8053252101),(259,162730472685576),(260,11807285363036437938208),(263,855785096552456355),(265,8781695141206379839646),(272,57491281268285738268900803298793144324),(277,25503285460),(282,1058459173606678686),(285,17115575191170419306506276129692844036),(289,1342104578082299938),(290,59380809244740),(291,14020939660391073857581),(293,1040432681274646678),(296,1400997),(297,1071985916615540892),(298,1071985918628978861),(299,72544109294885952004866184),(305,53171269989662569038296849017894821906),(306,1914091971288031279),(308,77380661380294631497326750),(311,12987656376651138957344),(323,71938096854073946102120617),(330,11216124826914795126824),(332,97318457409704),(333,131953275027628),(346,7379517346744583757878),(349,1716011661733363744),(350,1441321209710395437),(351,1042417452724886891449029156886),(356,7158066364011812626543),(358,115459795308565926865854536),(369,572008835561480217),(374,94911081208762366941224988),(380,1657386792661884976),(381,15705268345),(382,1040444774828761246),(383,51509674140279809521450803599419424772),(395,118477608298068373619736582),(396,102815747006615),(399,14094708658021262049311),(400,122106156644342787438133278),(414,1148547113099509926),(419,20669849635),(421,3652793136153727483908),(422,1144050660432199899),(423,62266395108709436267986985),(424,127008559980710),(425,210015244501023),(428,70730351792736862132076698),(432,39715433027438719618825055942277300310),(433,76775645018625510192038046),(436,186922681606217),(440,11953868503918762827842),(442,963880279943667784),(443,116561655931074),(444,4685981960860928294960),(445,986392784549527711),(447,1071986469458370723),(448,136354139668566),(449,4464621005034888495108),(450,4685936919366223913033),(455,12027664488512367419458),(456,1657386792661884969),(457,1053942376886517823),(465,963883583378350274),(466,1035941177416278210),(467,1035945575865442498),(469,8523751527),(470,14094393464882962882654),(475,1144050660901961848),(479,9371999958215322828926),(480,1720444884026581047),(481,1148554810352296126),(490,8560329699376322068646),(492,63473212942080005790860637184259653638),(493,69826371223611),(501,9408956492909703970936),(505,186922681638989),(508,963883583378350243),(510,128452353245149422426865732),(511,114912791191752),(512,131404995747998),(516,121510263562434),(522,7583998025),(523,1896072074280755273),(527,62128984334409),(528,8633977016247445602376),(529,1035941175671111782),(540,1148554810351902895),(547,12396716465226540220488),(549,114912791199944),(550,131955422773452),(551,131955422773448),(561,119861130461347),(568,462798143642073377909074563627525817286660),(569,7248511017),(570,881445952768732451262758518790),(572,1540287703517159497),(583,631421359645211193615417008303),(586,175929175679008),(591,486440442641686598),(596,14757773576731113988114),(602,856739739850376759401481732117),(603,1062978720179380399),(606,100065961246871),(614,76775312801574203954585758),(622,14832845012),(623,9150666053127595032644),(624,102266125508775),(625,14832795821),(636,1540287703517159503),(639,66527634972731),(642,25636626463),(651,25692219484141622665543686),(654,1459212463790161989),(667,17780432595306561345418996226648489988),(685,534854781291855223646099546248),(700,4300366067002191644385814308880443),(702,9150639029325103300719),(703,1720444884026613847),(706,1585336893124976672),(727,572016532143120454),(728,23891632173),(738,132507057873052),(740,16108069098),(741,1071985916682657955),(742,15906717853),(758,202317723713613),(778,59380205125687),(779,1148531167496462499),(782,74962034766124202461380676),(784,9187564043225441697945),(789,1720444883556819023),(790,71637046152936537535758494),(793,27986313428),(799,1612358492768493638),(801,28991832114),(829,508958441114083401),(842,14351864145614343290884),(843,7600900822769125843102),(844,2621457),(845,118780098034396914232901636),(846,14647012050793696116740),(847,14794586003383372529668),(848,14794631044877875544068),(849,15089787958356128956422),(850,24764055644),(851,1157565308611715303),(852,202866204311632),(853,1603418372179566597),(854,3547457),(855,227055460081734),(857,1058468521871622306),(858,3252489),(859,210015244443679),(860,14315015698961427202052),(861,67103500542403732950991004),(862,14610163604140780027908),(863,544997684701659177),(864,14942204997467551956996),(865,15827747808692906000451),(866,14351918195407746891782),(867,1582216129875072045039775274549252),(868,14610172612439680614406),(869,15532599903513553174595),(870,28454961202),(871,210015244394575),(872,28253634610),(873,30830375736082308503060484),(874,2285845),(877,3252503),(880,1071985916615409820),(881,3449113),(882,2302073),(883,3547417),(884,3186971),(885,3219739),(888,28723396658),(889,3514711),(890,3514715),(891,64639999057443808924198315264516947974),(893,3252519),(897,3449129),(898,3481897),(899,2695465),(900,3547433),(901,3186987),(902,1153061707843092655),(903,53171269989662569038296849017894821909),(909,1950120765219479577),(910,3449141),(913,3547445),(914,2629943),(916,3449143),(917,871611341558253907437834272800),(919,3547447),(920,3383611),(921,3416379),(923,59485042114989304906479123748639342596),(924,1630365194897940554),(925,22971214066318568870453252),(926,106663500726277),(930,569483248557709473859642834972),(932,25703202848),(933,3383643),(934,3416411),(935,27985199154),(936,3219787),(939,3187015),(940,50033483800601),(941,3416099),(944,3449161),(945,3481929),(946,3514697),(948,3187019),(949,10441334570166161858626),(951,3285329),(953,106663500726289),(955,486445388564717609),(956,2089281327771039405301756061679620),(959,51683221217305),(960,3449173),(962,50583239540756),(963,66528037658692),(964,423386197889835033),(966,3449175),(968,981891382267494490),(970,873800593164091450),(971,873790697559441448),(972,128657088397405),(973,873787398353469464),(978,3514721),(979,900826588974825544),(982,3416421),(983,3449189),(984,441403346722037801),(985,72543445338204484932599902),(987,3023207),(989,1896075923175522342),(990,29058646041),(993,3136257261247286870022),(994,3416427),(996,3481963),(997,1148554260529397982),(999,1053948976305422442),(1000,12684927132),(1001,11275329595),(1002,102762089250996946368331782),(1005,3481969),(1006,337595334718214536677202859471514527465478),(1008,2089303612203088261587729672962052),(1009,14094366414690983927902),(1010,873798394140835894),(1011,954869784503271508),(1012,963883581633183830),(1013,594281949503896141948596985914),(1014,119859250438202),(1017,569516498519231845246576640059),(1018,1896141898235347046),(1022,20871364656),(1023,508963386701570089),(1025,117269973957713831009583108),(1026,175925820317744),(1031,4685981960860928032809),(1032,20670013481),(1039,1121523314298650777),(1040,1071983717927633042),(1041,1121523315104096440),(1042,208921840746604),(1043,25301958868),(1044,2941249),(1046,9371950409822120460434),(1048,8892402629444485013660),(1050,21475221543),(1052,77077249216676666681966646),(1054,3800470683630535516210),(1056,628946084140262211876436181086),(1058,1540282755446251587),(1060,2292105426830165765949484571869188),(1062,131405465313438),(1064,70126184012817579273388168),(1066,463922444504711223),(1068,927837191354384408),(1070,122609909039255),(1071,8560262138234951237701),(1072,69825297080345),(1073,7248166932),(1075,7583785001),(1077,981891382267494493),(1079,1071986469458288813),(1081,8560329686730864517286),(1083,8043600154838470156311),(1085,25503334634),(1087,51683221217309),(1089,1157557611157856458),(1091,27716763707),(1093,108208232837426736717086790),(1095,1720444882952609847),(1097,16108044397),(1099,195720318378052),(1101,131957368897645),(1103,70125667485961969869537416),(1105,56826586140753352908173121921944256516),(1107,1153061708111470767),(1109,1153061708111732943),(1111,5050889501158213557734320394002586),(1113,855785096552505513),(1115,981897980142665818),(1117,38219361821305768617624631680086761522),(1119,11806997171151514878006),(1121,1531350327344545877),(1123,195720318345284),(1125,175925820317721),(1204,1044962120431902883),(1206,8120975419),(1207,876589),(1208,22885007452),(1209,14462598659850004201478),(1210,131953878474810),(1211,2089281327771555914135819929124868),(1212,3113073),(1213,34156213174254881469030473),(1214,12433456811741953523718),(1215,66527366266918),(1216,8781695141206379913362),(1217,4169459615997574684745),(1218,66526762426438),(1219,3383607),(1220,3088695),(1221,103371644043204984734203962),(1222,23891640325),(1223,1541626551262151142884897198227460),(1224,53880633614372),(1225,1148550411634417830),(1226,1612350796187099174),(1227,14499483139698522718212),(1228,8120950846),(1229,860289795624386711),(1230,153933574250518),(1231,15238064547260976152670),(1232,11437445230550093021225),(1233,66528037658660),(1234,3481957),(1235,1148548761293119647),(1236,3481959),(1237,13355951675504417628234),(1238,2089303614319446410256819423412228),(1239,8120582164),(1240,113812272791734),(1241,855786745282977946),(1242,1148554810352320734),(1243,1387208752063012918),(1244,3121515),(1245,199018987479114),(1246,1085496718316355754),(1247,1121523314097201315),(1248,1630365194897940522),(1249,1071985917487964323),(1250,1148549312122773662),(1251,2711877),(1252,23019143218),(1253,210560637919257),(1254,1769969080590188548),(1255,195720318345252),(1256,1148548761762652315),(1258,20670013476),(1259,1148544913472151727),(1260,1040449724912836774),(1261,508965588677861449),(1262,210562785665094),(1263,13209409044480025878607),(1264,20669939717),(1265,9408924972109151125670),(1266,17047027771),(1267,927841590474686518),(1268,71939609590682877617750162),(1269,13208364209366475857993),(1270,3113051),(1271,1062978718233223331),(1272,103371791689222865969561694),(1273,3383679),(1274,572023679438250039),(1275,102265856147493),(1276,210015244476471),(1277,139652204839005),(1278,3416405),(1279,594280739987771709761461452858),(1280,208914793455701),(1281,169327206834201),(1282,414377898318004249),(1283,486442642000486473),(1284,195719647043657),(1285,3514709),(1286,1387225244737634363),(1287,3407993),(1288,486442642000273463),(1289,66526628192324),(1290,4058770141606545367113),(1291,28186607708),(1292,13208440772759500021833),(1293,1153058408234655928),(1294,1121523864994226360),(1295,3416156),(1296,3416155),(1297,3416445),(1298,3121529),(1299,3088476),(1300,991324),(1301,1153061708514517182),(1302,22817710085),(1303,4683308956637000069656007891684930146676113412),(1304,25502294107),(1305,227057674674255),(1306,1616862092395864126),(1307,195720653889572),(1308,180875837481028),(1309,170428463505446),(1310,170432825581606),(1311,2523141),(1312,2147688453),(1313,210015244378174),(1314,1121523864993988761),(1315,3448953),(1316,2629753),(1317,3449209),(1318,1040435979809480854),(1319,1153058409979510985),(1320,3514649),(1321,27985281115),(1322,69825297350715),(1323,69827109437527),(1324,3416373),(1325,13208364209366475923529),(1326,34088216297508),(1327,1153058409979633880),(1328,28253388836),(1329,3137877),(1330,66526762467353),(1331,71032472540147332377280711),(1332,3137889),(1333,1071984270166909129),(1334,1153061707843354831),(1335,1153061707843297487),(1336,210015244443710),(1337,8486331036854419472534),(1338,1071984270166646953),(1339,29058646064),(1340,69826236866615),(1341,196819494158374),(1342,1612349146651091017),(1343,1612358493171146822),(1344,3121493),(1345,3121461),(1346,23891599365),(1347,562167573919715776909369589954830655422470),(1348,14698274978),(1349,231453506592838),(1350,1148554810352296158),(1351,5050896936657500187238431068463253),(1352,508967238213845034),(1353,1720444883556876367),(1354,1153058409375260841),(1355,69826236891195),(1356,25502294108),(1357,2892117),(1358,115461787800179096280883294),(1359,1585329197550215200),(1360,774712605671735459),(1361,13208377722364716834889),(1362,1157564758922961065),(1363,210015244443703),(1364,97318457401512),(1365,3383639),(1366,210015244501047),(1367,12618644930687499223127),(1368,1153058409979240617),(1369,15704367109),(1370,1720444882482847799),(1371,1396207697866973234),(1372,130857386434599),(1373,1040432681274597526),(1374,14027415752),(1375,6577422386),(1376,1085495069049020623),(1377,828762948092846230),(1378,75263602169766953224446100),(1379,3137621),(1380,27716763698),(1381,25569280050),(1382,59380205322290),(1383,9372067505057135509588),(1384,10330505466592283009044),(1385,77380144830941916288123055),(1386,1085495069048692899),(1387,70126220762173494508462216),(1388,59380205051945),(1389,3121273),(1390,8121057372),(1391,1153061708514443471),(1392,169330495340569),(1393,11031495253841127014404),(1394,25502244956),(1395,33617994427942115373695103633691433075283809320964),(1396,1540287703718486089),(1397,3088492),(1398,991340),(1399,175929444253741),(1400,1148544913472209071),(1401,186923151433753),(1402,70730388551099426396192927),(1403,1121527164602491046),(1404,119860459299015),(1405,1616862092798517335),(1406,153937332346902),(1407,153933305790472),(1408,21475344409),(1409,10331230640148587560982),(1410,169328146358297),(1411,3113067),(1412,210015244632151),(1413,170428463505430),(1414,170430141227039),(1415,175924880646176),(1416,1540278906014588953),(1417,59380540596265),(1418,170427993604118),(1419,6912696361),(1420,21475229721),(1421,14499438098204019703812),(1423,100616455241791),(1424,195720653922372),(1425,927843789497942074),(1426,64080669371927710689116244),(1427,195720251088973),(1428,3121473),(1429,533621239635708683153523776462564964302854),(1430,13208332681418425950249),(1431,25502244949),(1432,11437373171306787651609),(1433,71939794188745597435625671),(1434,1441185968370802725),(1435,62129655324720),(1436,4685968447312394436646),(1437,1657386792527667248),(1438,1657386792662171721),(1439,59380205322276),(1440,116559507521573),(1441,62129789820969),(1442,227056332628027),(1443,66527702040612),(1444,175930383753241),(1445,210015244476475),(1446,75264155603631956639121576),(1447,69826236604441),(1448,1585329197550215193),(1449,1044962120432017571),(1450,1071983718196240547),(1451,32154284990970113392250164659425571394690488516612),(1452,140754602934383),(1453,140754602025055),(1454,25568985120),(1455,23891632164),(1456,8560226109437798056007),(1457,1080981566836760662),(1458,631424684560150017519197315230),(1459,130306155331784),(1460,1585317652476911696),(1461,12987016785233059700809),(1462,22817710148),(1463,1144046254264148023),(1464,77380661222659848177696918),(1465,186923151433801),(1466,1657386792662171689),(1467,481941791152185417),(1468,1540282755446136857),(1469,116561655078984),(1470,1148536114761744543),(1471,83021248839767),(1472,193520355475481),(1473,188572553150496),(1474,423388948346626073),(1475,1333127614860410888),(1476,20669866004),(1477,3800452668132514504777),(1478,188029843783767),(1479,441404446367858738),(1480,27716763703),(1481,2810167),(1482,1612349146650828835),(1483,66526628192281),(1484,210562651430980),(1485,441399497625845801),(1486,3449191),(1487,414365254538379306),(1488,3137847),(1489,1585329197550370889),(1490,13208364209366475661353),(1491,968378385771602073),(1492,8781695141206715383966),(1493,544997683627786313),(1494,1148554810352115913),(1495,9408884439712907468966),(1496,1085494517682479270),(1497,20669939757),(1498,195720318345257),(1499,140754602672239),(1500,20669980708),(1501,1612350796187099206),(1502,1148544912465576102),(1503,15385656543381857722418),(1504,9187383865151929393302),(1505,1144051210657792216),(1506,3121505),(1507,2891868),(1508,6308986912),(1509,6308986905),(1510,13135135749249117732932),(1511,572017633064108124),(1512,3137628),(1513,69825297350711),(1514,7382851626),(1515,1616854396015837264),(1516,25568886820),(1517,6174425129),(1518,3121511),(1519,76775645036653652596768914),(1520,2892119),(1521,8855365003568129228909),(1522,209463274037318),(1523,1121513418693992617),(1524,3440732),(1525,6174425124),(1526,1540340484101881943),(1527,1153061708514181295),(1528,13135225826743384260676),(1529,8634031099579511013482),(1530,72544330885506665060581539),(1531,136901614297225),(1532,1716000112163782724),(1533,208914793455708),(1534,193520221159449),(1535,1585329197415997465),(1536,4058747620860099223622),(1537,1071985917487956135),(1538,195720653922345),(1539,210015244632123),(1540,1148549312122437783),(1541,1071984270166532259),(1542,1121527164602491043),(1543,1148544910922014895),(1544,209464213692457),(1545,207266465562718),(1546,963885232645791938),(1547,1544791303614152742),(1548,423386199433338905),(1549,1080980467325132884),(1550,1477242805889343558),(1551,1603343596663775305),(1552,1153061708111864030),(1553,202317723713616),(1554,2629740),(1555,9187523502580377649304),(1556,188574767890526),(1557,175929444081689),(1558,508967238280904784),(1559,508965587939663940),(1560,62128581681225),(1561,115461271246282647860666462),(1562,1657386792527724585),(1563,8781690628810659405990),(1564,1148520721598955670),(1565,140203706269759),(1566,1582161660512826952449269436645382),(1567,8043757814362546061384),(1568,1148547112495603902),(1569,15705358435),(1570,59380540522537),(1571,6107414553),(1572,12483739699),(1573,1153058409979502793),(1574,1153061708514156719),(1575,12986931216838931570757),(1576,1396148323769270310),(1577,170428262178854),(1578,486445390779555913),(1579,1153058407294771353),(1580,508965588677877833),(1581,1148554810352271576),(1582,188022595969046),(1583,62129789829161),(1584,596758434119163686108693807280),(1585,3112989),(1586,3440669),(1587,4464575988282216226838),(1588,1040435979876753577),(1589,197370860912727),(1590,3121521),(1591,1148554260529266878),(1592,208914457780309),(1593,196819964190758),(1595,6789163017631221293095),(1596,7969853728537095381128),(1597,1053958868621434964),(1598,1058450378654703779),(1599,62128984391748),(1600,2271830445472209030955562512285702),(1601,1720444883825385566),(1602,9445854480257496055977),(1603,14462751801482010001480),(1604,1148547113099706558),(1605,3137644),(1606,25502253147),(1607,62128984391716),(1608,855787295844130979),(1609,6308978720),(1610,1720477324451766366),(1611,208924256845950),(1612,1148548761762881719),(1613,208914793455707),(1614,62129789829200),(1615,3121495),(1616,3468379737511575207961),(1617,14631469149),(1618,25502294123),(1619,210015244181535),(1620,111232612894837719207133231),(1621,8523364145386782736542),(1622,6174711881),(1623,3113037),(1624,140754602672223),(1625,1067481766225600674),(1626,20670013460),(1627,77380144857964063808143528),(1628,1076489519061254295),(1629,210562785607712),(1630,1725010614383083588),(1631,1062978720179642575),(1632,1148547663123931343),(1633,131406606360739),(1634,13758865564),(1635,14832795837),(1636,1144027566728003710),(1637,1144042956669026372),(1638,1080995317913796767),(1639,139653681234029),(1640,210015244501051),(1641,128657491050589),(1642,1585318752055590937),(1643,1085498367583789254),(1644,9408915964910835785879),(1645,62129588461609),(1646,1049443179064270998),(1647,1071983718196175011),(1648,131403384914083),(1649,139652607492189),(1650,116559172567189),(1651,128655075156022),(1652,8818588629354134683806),(1653,991339),(1654,195719647174733),(1655,279798931323641768027426439172),(1656,8560293671679284551816),(1657,1148550411634155686),(1658,136354072559709),(1659,1396149973305188390),(1660,139652608213087),(1661,9408668240539762811033),(1662,1148548760756347070),(1663,981902380738797652),(1664,126458199302230),(1665,7010591510958125162646),(1666,126458065084500),(1667,22817710157),(1668,102762347536947974538584068),(1669,1148531167764930743),(1670,6577152041),(1671,25703497778),(1672,4685914399166714798130),(1673,228706942173243),(1674,12544740833309257072694),(1675,1153058409375260825),(1676,206724830806106),(1677,1148549309102055482),(1678,23623090193),(1679,1153058409308422345),(1680,1153058409308397769),(1681,1144016572148334655),(1682,60450460368278315520409607),(1683,11806997199738817560608),(1684,15121510078609214046209153087049875460),(1685,1153058408301519001),(1686,1153058408100192409),(1687,1153058409979633848),(1688,59377587773466),(1690,1396185707433091094),(1691,175929444253737),(1692,3137857),(1693,69824827342873),(1694,186923084324884),(1695,186923084324889),(1696,1544796800904036425),(1697,21475344401),(1698,11437553330685045260313),(1699,169328146489385),(1700,968378385838825625),(1701,193520355352649),(1702,193528073011292),(1703,860287595661549730),(1704,9408897951063156121801),(1705,1153058409375523029),(1706,186923084324937),(1707,508965587872555076),(1708,3113045),(1709,3113005),(1710,14499559723433250127876),(1711,991345),(1712,1085496718383702214),(1713,116560447119414),(1714,5050864751123136243077158024700050),(1715,1148548761762848943),(1716,129758144225455),(1717,1657386792527847503),(1718,169330495340573),(1719,209465488687166),(1720,193520355418141),(1721,21475319839),(1722,8855473100950074122326),(1723,21542354964),(1724,46733405339673),(1725,1153058409308299417),(1726,12987016786332638355488),(1727,1153058409308414153),(1728,1603340846676647972),(1729,876585),(1730,1720568580225597519),(1731,1531363525510807620),(1732,210015244001311),(1733,8855473093253559672903),(1734,136355146301539),(1735,19864559633),(1736,210015244574767),(1737,1153058408234410137),(1738,59377789132826),(1739,1144046261109653599),(1740,3791242392715865111832347824879312316426928132),(1741,382846103856685081),(1742,188023938146383),(1743,208923317321940),(1744,22817710109),(1745,66527634685988),(1746,1144050659156230239),(1747,1035945570563047519),(1748,1477227411921223688),(1749,6174498857),(1750,25569361961),(1751,77076843347766401886961748),(1752,9445854489053589078169),(1753,14698537122),(1754,186923151433747),(1755,126458065264742),(1756,884777),(1757,1153058408100200601),(1758,1121515618521759768),(1759,1053968770869780564),(1760,8855274908481676288062),(1761,1540282755445858323),(1762,2924652),(1763,117109263351848),(1764,1148547112294277310),(1765,1261042532360593416),(1766,1540300897656692758),(1767,8523571262),(1768,1540281106178695193),(1769,195719982325801),(1770,10331257661746351833110),(1771,46733405413401),(1772,169328750338073),(1774,8560118005452407636007),(1775,172627486793754),(1776,19864559623),(1777,193520355352608),(1778,1558297154224087069),(1779,93696436884974090131488793),(1780,210565000028185),(1781,9372026982012110307454),(1782,991317),(1783,28253675570),(1784,12618617908535617110103),(1785,2892123),(1786,1121527164602867913),(1787,188026622558295),(1788,6308986960),(1789,6308978768),(1790,17047396447),(1791,25568886804),(1792,50583239540761),(1793,5704663065),(1794,900812292034797608),(1795,3121463),(1796,28253241364),(1797,12987543739375549136988),(1798,10256777031044749778965),(1799,193520354959381),(1800,1540282755446284355),(1801,616566079247609626062098907298),(1802,1116992771199557683),(1803,1715923141249335328),(1804,139651869827258),(1805,23690313820),(1806,25502294061),(1807,126951526156315762056364036),(1808,1747605570212462596),(1809,1148531167496429731),(1810,229255355883570),(1811,1720444884228071486),(1812,22951944199),(1813,27716837426),(1814,1603343596932210761),(1815,3448867),(1816,62129588027433),(1817,115461787800176899405111358),(1818,855786744746107034),(1819,231454781825065),(1820,169882130669609),(1821,628930063954438724548272832666),(1822,22884925490),(1823,9150666016837537218667),(1824,1715923141249425482),(1825,231453036691478),(1826,131952670515240),(1827,66526158143513),(1828,1481740908562669641),(1829,1085496718383702182),(1830,7969714099905478328343),(1831,127242135901217813786836996),(1832,20669734931),(1833,9187518980837935972488),(1834,202317723713581),(1835,1396146124410445846),(1836,990912328102305951),(1837,1148544913002586302),(1838,120409543688351),(1839,59380205125682),(1840,1153061707239121071),(1841,7248560196),(1842,72544183289049822014390357),(1843,1148521271623344298),(1844,76775977100566077822804142),(1845,28253716516),(1846,3023205),(1847,139650460352638),(1848,1080992565644075062),(1849,28253716521),(1850,544997684701659216),(1851,104466155413658),(1852,9371630605862884007959),(1853,20871659570),(1854,1080992568865448047),(1856,837769594772381754),(1857,1121523865061089433),(1858,14094366432287129591914),(1859,3800470679781103681558),(1860,25502122029),(1861,128653061865505),(1862,1724175665335251888982071854546948),(1863,1724175665335251857456874462953476),(1864,1121515067961442473),(1865,508966137829752905),(1866,209463274078233),(1867,59379802570777),(1868,75264413961638927364800678),(1869,1153061708111863998),(1870,7969822187946138304648),(1871,62129655234601),(1872,58830449238057),(1873,1441214007125401641),(1874,3440748),(1875,25502064669),(1876,1333127614860410916),(1877,1153058408301404313),(1878,100066832859173),(1879,1751954682080706564),(1880,13208364209366475989071),(1881,20669980692),(1882,8120680480),(1883,8120680473),(1884,3416177),(1885,25300549661),(1886,1148554260529397950),(1887,9408956502256358244527),(1888,66527702040617),(1889,1080990368634232916),(1890,1080963974650716214),(1891,1531352530394366020),(1892,11363613230904304353316),(1893,1396185707164614694),(1894,1071986469458370735),(1895,14094708658021262049327),(1896,8634031081983633637460),(1897,10331131546663133855766),(1898,10331131536767529058326),(1899,21475344413),(1900,1531399800871174173),(1901,1080966176425508956),(1902,8121098325),(1903,1540282755446136863),(1904,954863182198333499),(1905,9372026984762097385631),(1906,22817710105),(1907,959373384130642010),(1908,12175256455500821782597),(1909,2793564),(1910,208914457731149),(1911,779216205366214819),(1912,115465181766875636000587867),(1913,1080963973643755579),(1914,66526292525078),(1915,117661972013142),(1916,119989023854011543407607812),(1917,131406337794212),(1918,27985240141),(1919,103371644043211582743494740),(1920,103371643980144688172294198),(1921,1076464777096978586),(1922,6174425108),(1923,1585314902892421152),(1924,1121523315305283753),(1925,108202661326189092441350185),(1926,1035920280856084539),(1927,175925820317728),(1928,614090803668837666171980791862),(1929,208921572311126),(1930,1541626550355567458638367574507524),(1931,210564999995433),(1932,1148547110146531482),(1933,1720444882751512638),(1934,1144045709810909342),(1935,1153061708313092311),(1936,2629724),(1937,1058450378587496602),(1938,1157565308611715307),(1939,696393),(1940,777516413555755586005349187610),(1941,11806871062664293785684),(1942,62266837902638546922160274),(1943,103371644043178590817992759),(1944,28253282340),(1945,1035930177400258623),(1946,116560715554874),(1947,3023177),(1948,7600914343464887763102),(1949,900822188578897983),(1950,927842140230459543),(1951,1396172513293557801),(1952,126458065109085),(1953,7822176154119567999035),(1954,1387235140342431803),(1955,1531270607113969701),(1956,1891614110291845214),(1957,1040435979876753583),(1958,954873079749312593),(1959,1144050657008746559),(1960,4259929638372363518329334689455885696635027460),(1961,111228038350008171214241850),(1962,1144016572147818555),(1963,1058450378587398298),(1964,15238091597452954959931),(1965,1711499815232036966),(1966,131955623329885),(1967,1035927978377003071),(1968,115461787800176897257627742),(1969,1117005968963780728),(1970,927846539149631651),(1971,1153061708514418895),(1972,2809948),(1973,172627486793770),(1974,3137643),(1975,23891632169),(1976,32154284990972439541242795818063384684016464609284),(1977,7584145455),(1979,77380661380312225830854819),(1980,59380205264946),(1982,196819494387719),(1984,1612358492499599401),(1986,13208364209366475874383),(1988,927837192025522216),(1990,6912581673),(1991,13208440770560141221967),(1992,11400659828791113203716),(1993,954869784503271517),(1994,1941625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2227492 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x310c48b87f312a9 0x23f46738a148fe7 0x2dda4b5c579054a 0x2464488890f1e6a) (w 0x1fcc62188bb12d6 0x1fcc77b83608fe7 0x3c9c3f343618ba2 0x388c685800b0f4e)) (q (w 0x15dc2ba8361065e 0x18143448f6708b2 0x114c001868d0d0a 0x24dc2f2893c86c3) (w 0x1fcc2d683da8fe7 0x22ee4888937127a 0x24a24b5c4f11715 0x20044f98f27059a))) (q (q (w 0x15d41df88bb0456 0x912166c00306c2 0x24d449385ad06da 0xc2ba82cd12aa) (w 0xb364f28918848b 0x244c1dfcc6b14b5 0x10861ba84209177 0x16b42f283db1175)) (q (w 0x91462184510842 0xd8416680030aea 0x15dc73780030aee 0x2552122c3610006) (w 0x91448b88f11d42 0x91600185771886 0x24444878f3512d5 0x15d422c89e51226)))) (q (q (q (w 0xc1228a8d0aee 0x6ae0d58038859b 0xb1a1b0c29f1735 0x13c443042c79742) (w 0x39bc22982cc8843 0x9140018a8d0aee 0x21866d38a54859b 0x245c7998f911e89)) (q (w 0x15dc45c88851096 0x914546800312b6 0x31da122c2cd0006 0x29ec59d81b3007a) (w 0x2e743ed8a370766 0x201c40487af0ec2 0x11142db83870cce 0x32b2166c9391242))) (q (q (w 0x41a45dc92b1eba 0x251449189310b6e 0x243c1b689fe92d7 0x1edc5d249d39222) (w 0xdb449747b796ea 0x2dec5e749ff927a 0x31644984a1586ea 0x258258ec9371242)) (q (w 0x238a5bbce7d0ba6 0x173a5cdc93d1c02 0x21c771440b8816 0x31ae443880098b3) (w 0x31d62db85290cce 0x16dc63a8107121d 0x41e4b582cd1176 0x2442166c58105b6))))) (q (q (q (q (w 0x36aa63bc9391e86 0x34ce48d88f51eba 0x31d479a847311cd 0x376e2bd8d330b6e) (w 0x343447a42cd859a 0xb32686c5291236 0xb36001824508b2 0x274a45dc8bb1271)) (q (w 0x274e12288bb18ea 0x2444475877711fd 0x35463a8d0c8eef 0x9144e980030af6) (w 0x29fa06ac459059a 0x352166c38715f6 0x3cdc1d940d588a6 0x1ff63fe8a3a93a7))) (q (q (w 0x29fe49a8f411861 0x1c747a2857b124e 0xc7a08669100e 0x35448b824512ae) (w 0x169c407400388a6 0x91672c86ba81ab 0x234a35dce3d08d1 0x203e4878f3b1bae)) (q (w 0x24e257dc0f114e5 0x2d0c4a14dc19b82 0x2d0c48c4e7f91da 0xdb435d4ea191ce) (w 0x24c46eb88d69dc7 0x14a42bc4f379226 0x23522bcc9111262 0x24f479dc9310842)))) (q (q (q (w 0x3dd62788a549e87 0x19a429482a51595 0x2b1c5534f7b921a 0x256a7bfc91f11f6) (w 0x244a430c91710c2 0x3dd44984f7f9efe 0x14a47714f75927a 0x20343de88d69dc7)) (q (w 0xc2c52a866909e2 0x19a45408ee49f07 0x3dd67ba89109f0f 0x2afa7c5ce0311c5) (w 0xa7c7014f91853e 0x3e427ccc8e31f2f 0x3e0c7bd4f9b8a52 0x228a7bdcf751efe))) (q (q (w 0x1e043c68e2f1b6a 0x29c440385f1062a 0x13c456386690ce6 0x20dc4528913123e) (w 0xb7c3304f7f9eea 0x3d0a7cec49b1f07 0x20543c68eff0946 0x24f477b84f119a2)) (q (w 0x3e8612e806a9f3f 0x3dd64888f9f1ee9 0x13442948f911efd 0x14a45654f759eea) (w 0xa7c7cfc4d10cd2 0x3e9648f893d1f47 0xc2c2948d0f14e1 0x3e944888931053e)))))) (q (q (q (q (q (w 0xc7ba86609f4b 0x21867a088609eeb 0x3e2c49e4f759eea 0x3dd622c8f749f17) (w 0x31c704ce090289 0xb6c16f8f7a9f4f 0x3dec4f28f7e9ef7 0x5127bdcfa509a2)) (q (w 0x3dec4304fa58da2 0x1982430c4591eea 0xa7c7bc4f758946 0x200444389109ef7) (w 0x3eae6248aca9f53 0xb741978ee510b1 0x201c3c08fa91f56 0x19745468c430456))) (q (q (w 0x3d9c4da86050006 0x2186430868d0d12 0x3cfe1528e7b1e7d 0x24e27d4c4d1157d) (w 0x11aa7d5c91118ea 0xa7c48d8a37055e 0x201c3c087af1f52 0x21847d584d10cd2)) (q (w 0x3dd449342af8a52 0xa7c7018a7f11b6 0xabc48b8957126a 0x236a157c8610006) (w 0x3dd648b89351f2e 0x203477087bd11a9 0x31dc4bc82db05be 0x23423dec9111272)))) (q (q (q (w 0x201c3c08ee51f22 0x3e4629484d10cd2 0x343462485b71ef1 0x14a47c882df05ba) (w 0xb7c47847bd8f7a 0x245c4ab8f7510ce 0xabe43082af0f7a 0x218649c886711d5)) (q (w 0x393c53d81b31bb9 0x10ec1e24d0d973a 0xa945984ddd86fa 0x3dd614f8fa69663) (w 0x2cc260dcc1b1279 0x23545808f918e4a 0x3e9e770893111fe 0x367a7d5c9b10d15))) (q (q (w 0x29c2635cdbf18d6 0x2b2a7d6cb491a72 0xf45b04faf8a62 0x11a4082848106b6) (w 0x1cb44fe8a510de6 0x64c06e8b310e4e 0x2d861858f749663 0x2b12331c2df0cc5)) (q (w 0x3e6448f4ac58946 0xa4c3fe4f75927a 0x23fc6bc88ce9f33 0x3ec62d389829af3) (w 0x237c4958d9b11e9 0x37061858dc09f67 0x237c6cb87891211 0x3cbc4824789928a))))) (q (q (q (q (w 0x37066e0891a9e5f 0x25b27dacded11c1 0x3ed24b6c93b1b7e 0x3ede4b68fb59f2e) (w 0x244479a8b9711a1 0x30ec75b4b97923a 0x17dc7da893b11aa 0xabc7ba8b971f6e)) (q (w 0x257c7d78d58972f 0x25b46f6829f12b2 0x247479a8a2892db 0x32c0518f289877) (w 0x1bbc36b870b05da 0x135412686a10d72 0x19a463182b10566 0x1fc45118a590e66))) (q (q (w 0x22b4325829f15da 0x2562176c93b107e 0xbb46f6829f1f3e 0x2e5c07e82af0956) (w 0x25b461d46d78b0e 0xc2c75b496d855e 0x3692176c93b05da 0x19a452a8807148e)) (q (w 0x1b5c176866f09a2 0x12ac61d896d0b0e 0x13c464142ed855e 0xc4c2f886788daf) (w 0x1ae43b880548cf3 0x2ecc0dd851700ae 0x11d202ac0c11a0e 0x256446288910b4e)))) (q (q (q (w 0x130c0a0496d92c6 0x215c4b680011b6a 0x1eac4b188c51122 0x256429888870efa) (w 0x14c4443877d1b42 0x24ec4a3895912be 0x277c1ef4141855e 0xe2c3c68b9d0d96)) (q (w 0x11ec27783de8d97 0x25ca1efc6f30d86 0x154c41a86c38bba 0x35cc1ef87bf0aae) (w 0x1a541c586cb0e86 0xf7e35c89970ed2 0xf7c2dc84cf0fb9 0x27540e181bb0a2e))) (q (q (w 0x15521efc29f0566 0x1b14267c5df106a 0x341c6b985bb0d72 0x282c3a0847513be) (w 0x29644d289a91556 0xf7c38f87190e42 0x1504132847087bf 0x133c23845178386)) (q (w 0x35cc28b89cf0b76 0x282c3a089df08da 0x29644d289a91556 0xacc38f87190e42) (w 0x224442b83df0182 0x24ec4a38959118a 0x161c2558963053e 0x177c0eb855487bf))))))) (q (q (q (q (q (q (w 0x15060c585208a2f 0x146c45146cb89e6 0x134c3c2451b8316 0x14a41ef47218192) (w 0x24ec14f81410e42 0x50617682af12b2 0xbb6184818b1d69 0x1a521efc29f1f51)) (q (w 0x265c35c89730a2e 0x1236246885c8a2f 0x3d523eec3ef1dd1 0x7d4011485d85ce) (w 0x228e2a68b768047 0x2da2096c60f0259 0x3c5f14a47898a 0x134e269887e96d3))) (q (q (w 0x2bd241cc50d1071 0x8e45fa487f810a 0x123e309848e95eb 0xd8a39dc01b0e75) (w 0x5dc0a64363801e 0x2dde14f8b9e829b 0x2a72547c4a3151d 0x24428d4a9d8cde)) (q (w 0x2d5e68e8b568a37 0x2b9a0b1c01d02c5 0x100c57c4ae7931a 0x74413e85a31ad2) (w 0x1a1428780ad0ace 0x181c78f8e9b14de 0x228e30f88a2972f 0x123a43fc18110fd)))) (q (q (q (w 0x24439d448f865a 0x2bee0088afa8e77 0x24725cfc66f1c65 0x273a0a0c2af0282) (w 0x8aa157c5bb0386 0x2c924e7c29f1596 0x17dc4538f771a16 0x2d9c62b8776964b)) (q (w 0x1dde31b863d0b4a 0x1ddc2bb85750af1 0x2c947d3833104ee 0xf7c34685f70d0e) (w 0x15e64e785090a16 0x139449e8d0f19a1 0x15e43bbc3df053e 0x239c2d28c448af3))) (q (q (w 0x243c2ba8c570c6e 0x9dc1968c491716 0x1a3459186050d0e 0x1dfc46885090a16) (w 0x244479a8f7f09ca 0x14922bcc5791226 0x64c6ec8d7319de 0x70c43c883f11aa)) (q (w 0x39ac38e87a50d5a 0x3dcc403880b101a 0x273e27289790b6e 0xf3c59984070899) (w 0x11c1ad867d0796 0x398c6ed84a318ae 0x1ef463b85b7020e 0x24e463589cf1272))))) (q (q (q (q (w 0x1ddc1ef85090af2 0x1e046da8474820f 0x25d433488070f5e 0x3cd426988a510e2) (w 0x13942bc81071222 0x15d42518c5a820f 0x15e640888cc880f 0x5023bbc29f15c2)) (q (w 0x15ec54a4107820e 0x273e2e989368f7b 0x33ba570c00d0fcd 0x1e9a314c6291a8e) (w 0x2c96005800f001a 0x2b82599c68d17dd 0x245a570c00b001e 0x41e083893507be))) (q (q (w 0x18da5d9ce0310b1 0x1125b3c63d16ce 0x104c6844b939726 0x37e43c0878d08f6) (w 0x13444258669100e 0x14a44a0893509ca 0x198a083c141020e 0xf7c48e41418aee)) (q (w 0x340a5f1c1071276 0x14a45f14bef85b2 0x2cca083c10712b2 0x232c46b4be3865a) (w 0x23b261dc6ad17eb 0x2f145d147ff8ffe 0x1a044598f38988b 0x7f2635c7bd05b6)))) (q (q (q (w 0x7f610d821704ea 0x2b3213ac2a51a21 0x943e78f930b5a 0xcac621800b001e) (w 0x10e43448a8d0c2e 0x2f445534c778d1a 0x340e49888ff127a 0x38a468e869b1655)) (q (w 0x1e946838b6d145a 0x201c40587810f1a 0x1a6e27884d10cd2 0x1344595c29d1599) (w 0x342e49e890d199e 0x1fcc49b8f6d1611 0x34466b786668fe7 0x2e2c5d984071649))) (q (q (w 0x343f480251f26 0x2d94005842315c2 0x3d9c63b84e50a16 0x191408384390d1a) (w 0x128c2ba866096cb 0x243449782dd1767 0x3b9414e836d11c6 0x201c3c086d11b0e)) (q (w 0x31de49e84d10cd2 0x1c746c387c30561 0x1e1446488950f02 0x31da3c2c93d09a2) (w 0x2a9a63bc95b0a52 0x24c447f829d1a1e 0x11842e587e69a1f 0x29c458483030ba2)))))) (q (q (q (q (q (w 0x8e4192837a9a8f 0x16942308f930266 0x204c51186670cd2 0x1fcc687845f1a8e) (w 0x41c49889350a52 0x1fce5b28c770c8a 0x19e428f851b0a41 0x27cc3d28a2d1b6a)) (q (w 0x202c3c0878d1c5e 0x134433488071002 0xc447d2451b89e2 0x17442e54d0f853a) (w 0x351e33b86730606 0x29c41b683130d35 0x27cc5198b6d1b6a 0x201c40087811c5e))) (q (q (w 0x187c28d8f410cd2 0x1a6e3f98b6518ee 0x2ecc6b7cb731245 0x235c687890105ba) (w 0x14a440387811dca 0x21f477b89410cd2 0x1fcc34d88431162 0x11ea34dcb6518ee)) (q (w 0x2c3451d82c30476 0xb5a11dc7290f1a 0x36ca3f9c2d1115e 0x331c17948af9386) (w 0x31de14e86d096cb 0x2b2a205c4e30815 0x1f0c5dc4d87853a 0x37e648488c11bb7)))) (q (q (q (w 0x11d440686ad0d31 0x28da23ac5b71532 0x1ebc3c08bf10faa 0x13442db866d100e) (w 0x24f444a88c912ca 0x146c5b14bf192b6 0x249c62b87f48a37 0x16dc53f88db100e)) (q (w 0x369c4ab877f0cd2 0x2fc476184d10a36 0x142c635451b8d22 0x24dc4908c991b92) (w 0x15544ca83870ba2 0xb6c03c81cb14f6 0x23ac63b88ff064e 0x25e44038b9d1ce6))) (q (q (w 0x29fe2db85291262 0x154c2f6838b06e1 0x36ba1b8c52914b6 0x1bdc3a94bf18652) (w 0x154c2aa8371071a 0x183445743718a52 0xf9c2d146f787ca 0x4b63078237025a)) (q (w 0x41c49a8a7f1271 0x13cc01348af8c8a 0x15ec23f806111ea 0xc9c168866101a6) (w 0x37e449582dd0946 0x36d41b3836d11be 0x3b94683846b1b42 0x1c743c68b9d16da))))) (q (q (q (q (w 0x214c3d787810e06 0x2da2013c8c1111a 0x5a030c3290656 0x4d42308f5708be) (w 0x2da43078ecc94ff 0x169437b806114fe 0x201c597866d12ba 0x9e4a284d1004e)) (q (w 0x36846da8e2908e9 0x13443c687810f5e 0x11d62bd8f8280c3 0x23b446b8a7f8946) (w 0x1e04772806112d6 0x1862db87af176a 0x3a924b5c45f1cb9 0x9e01385b700c2))) (q (q (w 0xb74330857b0fe9 0x249c5dc84a3120a 0x230c235836d0f86 0x201c3c0871d16da) (w 0x3d044ab85b70cda 0x41c01388851172 0x9e34d88af0c8a 0x18609a8f5712d5)) (q (w 0x4b609681371e31 0x146a3fac32b00c1 0x189a013c69b004e 0x2f5c551451b851a) (w 0x227234dc5d3088a 0x63c29048af9b1e 0x110c26a8c2c831f 0x135442448c38b7a)))) (q (q (q (w 0xcac344496b89ae 0xcfa6c7c50b17af 0x8f219fc30d051a 0x3842404daf9cee) (w 0x1461c89e69bf3 0xa4c1bc4c39813a 0x24d458e893886f3 0x306e60d8934963b)) (q (w 0x24f449b80d511d5 0xc9c1074e339272 0x349e7458d269cc7 0x11a415482a71df1) (w 0x2bca75ac7810da2 0xe41694af39c7a 0x2b41694037806e 0x3ade2bd865a9c7b))) (q (q (w 0xc02561c0ef1585 0x9e410c425f84be 0x72612e81c884f3 0x241c484837911c9) (w 0x14945348c8284bb 0x24245a188e486f3 0x28d431f4a69920e 0x22ce19188b28c7f)) (q (w 0x24e251acb4311e1 0xb6c7484ec39da2 0x3ba604e82569d9b 0x3e7257dcafb02a1) (w 0x2c0446a4ef98af6 0xf2c202844c9e33 0x3d7c33b4405879a 0x1dec223444d8fc6)))))))) (q (q (q (q (q (q (q (w 0x1eee3dd88068ef7 0x1f8e2688f87119d 0x366a78fc4d11f0d 0x15dc7ce4d9b853a) (w 0xa5c0f482189e53 0xb7471e8d4883d3 0x366c3cd421981de 0x1f9c3cb87a70fca)) (q (w 0x222445e86c68f37 0x1942e747a7909e 0x11640134e3d80ce 0x3ce614e8f04804f) (w 0x3b164868ec51209 0x237a6c4cd890675 0x25027a0c8db0756 0x117c0404b6396c6))) (q (q (w 0x3db623082331eab 0x9641784f7785ee 0xe4a12cc299049e 0x3d6c4aa4f7f8b5a) (w 0x3e7e29885929eb7 0x22ca7d2c25f05e1 0xe1c42a48b385b6 0x224c6218b3e90ab)) (q (w 0x2dd45fd88f2967f 0x158a7d7c7d9100e 0x158a7dac3a30072 0x157a7dbc561086a) (w 0x3ed27dcc431085a 0x3ed62b883a3137e 0x3eee2b1884d0abd 0x260a4eec9dd0781)))) (q (q (q (w 0x23fc47e89070a56 0x3ef616d8c689307 0x23fc4eec4f113b9 0x235a7dfc931127a) (w 0xa745cd89dd140a 0x27a40d7837a93bb 0xdec5d445678ace 0x7c62b081f1035e)) (q (w 0x5a1bdc5d5126d 0x345708b25082a 0x10561d189e90c16 0x325cdcce913d1) (w 0x2e6c01d85cb0c16 0x18422f84150ade 0x3e82674c461004e 0x4bc25f82f1081a))) (q (q (w 0x186c7bb8f6d1df6 0x9c5ef83770ace 0x33a42e4846108be 0x117c1d144bf889e) (w 0x186a25fc4bf1f43 0xa0e2b1855f0506 0x3db409787d105e1 0x7c430d8efb1eee)) (q (w 0x15bc141839517be 0x11840138ce9097e 0x12dc0078414897f 0x33a6230802700c2) (w 0x159c25c89b30c35 0x3e84013845f17be 0x12fc205846119d2 0x3401d8b9a8acf))))) (q (q (q (q (w 0x118403084b7001e 0x12e4781861a9367 0xa0c1ca8bdf03e2 0x102c2b3856f1366) (w 0x102e2308027097e 0x182422f85cb0105 0x2d0c47c44bf88c2 0x35922b3c96512c2)) (q (w 0x2d5452682cf0862 0x2447149b383e6 0x33a649e892f11f2 0x97648084f104b9) (w 0xdb41888cbd0ce9 0x224c12e8a151d86 0x32f66c08928942b 0x1b44295853f126e))) (q (q (w 0x199c4038bf90f5e 0x26fc4d9825d053a 0x9766f58893004e 0xdd4338836d1c65) (w 0x27cc5fc8a9d142a 0x4e440081e703e6 0x8b417887d10456 0x1034260812f00d6)) (q (w 0x20c12e8c15085a 0x224c22f837708c2 0x102c25f8deb0b92 0x12e45b24139804e) (w 0x3e6447941398272 0xf02116c95d0726 0x169c3a789451026 0x39c414e822d0a56)))) (q (q (q (w 0x14ac30a425d8ace 0x9742b38a69045a 0x26cc4df8b4d06b6 0xe64230845f0106) (w 0x18242e88fb70396 0x4e42b782130856 0x102c0138089010e 0x26fc2048b4c845b)) (q (w 0x10ac1168db3002a 0x4e42b783990426 0x102c0448087004e 0x39a420a413988b2) (w 0x2a2401d88211736 0x3452116c45f004e 0xec2b1425d9ac6 0x15a422f80398072))) (q (q (w 0x60a1c9c461004e 0xd620ccc0f90332 0xbcc180806702aa 0x342fa81351cee) (w 0x15a41c98ad503e2 0x2a9c47f4155804e 0x16bc6b743019262 0x1e044f9830109a2)) (q (w 0xc0611588071002 0x24bc268836d1995 0x31842d28301127a 0x7cc1be856904b2) (w 0xe7404185cb03ce 0x17fc7db82130abe 0x15a40aa80870112 0x116409c8461004e)))))) (q (q (q (q (q (w 0x24347cc88f88273 0xa1430d415592ca 0x2b4200856084b3 0x118401c43019f76) (w 0x1fc116439388be 0x8b622f846108b2 0x8b422f846117bd 0x358c334422d804e)) (q (w 0x1ca45118a3b0783 0x55433a88151026 0x5562b189bf0396 0x3efc26889dd0fc5) (w 0x157425181b10366 0x17440aa837d0746 0x196c22c801515ea 0xbd411c8691004e))) (q (q (w 0x4d47b283030472 0x23e20aac0270602 0x1ab46938e271a6e 0x1e24400880d13e6) (w 0x79c25188930cce 0x96414185610746 0x1a4422c865b02aa 0x3d9400a8303004e)) (q (w 0x6c20aac139045a 0xbd457a85590392 0x8e422c8415026a 0x15c411680150022) (w 0x72601381550ade 0x1e041b68e2d1d8d 0x201c6cb83750f5e 0x8b6719822b1a22)))) (q (q (q (w 0x7244498deb08b2 0x15bc2b881390606 0x36cc0aac02702aa 0x10c42168b548393) (w 0xa0e30489c284b3 0xa0c449822d1bd5 0x3edc2b8856f08b2 0x9c19a81f304b2)) (q (w 0x22404381390606 0xa0a0aac1c902aa 0x14ac68541c987ca 0x15a41c9422d92c2) (w 0x3bda141c02702aa 0x376c48041098212 0x11a427888b110fa 0x201c3c0871d08d6))) (q (q (w 0x42468186651a22 0x13443c28a168213 0x42449e890d053a 0x16747b285a508b2) (w 0xc0c2fa82390392 0xa0c0aa80270272 0xdd60338cc48213 0x3efa200ccc706b2)) (q (w 0x19d44098a231ab2 0x15841be85d1045a 0x100417a81af0ac6 0x116409a81090606) (w 0x55401385690602 0x42614181391eca 0x3eda116c3890d29 0x2b540848087099a))))) (q (q (q (q (w 0x5542b481390506 0x17544944109804e 0x2d7c65e41399256 0x8c42e3859c82ab) (w 0xa0e1bd89388463 0x237c47a80091255 0x39fc4a240099272 0x243402288e286f7)) (q (w 0x7cc71d44099292 0x2240438db30976 0xd46084802706a2 0x102e13d827f0ac1) (w 0x42220acdaf05ed 0x1164230845f105a 0x15bc1d18cde8857 0x8cc17b8301050a))) (q (q (w 0x186c74c4285801a 0x60417b8f57035e 0x12ec2158285010a 0x424013845f08b2) (w 0x11ec4a2428586a2 0x10cc21b855e86a3 0x19cc31988128973 0x12fe3c5847a8977)) (q (w 0x174425d8bd512c1 0xbdc7ab81f1043a 0x2b5400681350302 0xa142b484b90856) (w 0x42608484e5004e 0x32142cbd10ce5 0x21420a442b95aa 0x13362d38e9e8977)))) (q (q (q (w 0x159e40a87291615 0x157a30ac1f50ac9 0x3a1cec611073a 0xe41ce830115e2) (w 0x309a1cec109004e 0x654087461b894e 0xbd2087c12f015e 0x432319c4c1198e)) (q (w 0x2bc08781950cae 0x29b430d8633025e 0x84c02681af1f72 0xe8407d8fb703ce) (w 0x9c08486110abe 0x234a057c39d001a 0x30c440688e90e36 0x31b461a410f8cca))) (q (q (w 0x18ce1948af08c37 0x1f3c338c52b1f61 0x2c9400b85d10c0e 0x36cc00781d115c2) (w 0x118401381090c66 0x43a38dc0270ade 0x3a7c475410f89a2 0x1340a88009021e)) (q (w 0x116407d80099126 0x1a2c32986550606 0x343088a6d0392 0x2bc2b8856f0e36) (w 0x424013863308c2 0x43e0078038815f 0x184c04083950abd 0x9c544810e8393))))))) (q (q (q (q (q (q (w 0x43e08480af0a12 0x3430b861303e1 0x7c4230810e83e3 0x4240578509004e) (w 0x38b47368c34821f 0xcf43e781f18b4e 0x3e2400b803b088a 0x3c04e8ae1164a)) (q (w 0x5540e088e88f0b 0x202459741559c5a 0x5564498155134a 0x23ac49081b711a9) (w 0x5443d98bf302aa 0x4b438686530caa 0x142427287850652 0x43c2b78571009a))) (q (q (w 0x2bc28380fb004e 0x184c66f40fb8212 0x55600a800d0746 0x15bc0aa846101f5) (w 0x2bc2838509021e 0x1582057c109004e 0x30e430980fb83ea 0x424013839d0a12)) (q (w 0x1c32087c0af0572 0x142461c8c0f0caa 0xae4013810f0e36 0x43e08480af064e) (w 0x1e42b086550d0d 0xc9c52681f31812 0x6dc230810e836f 0x2be0848027015e)))) (q (q (q (w 0x3d9c087c5fd1751 0x2bc2b4868d0872 0xbca057c109004e 0xcac09a8c890802) (w 0x42405780870a16 0x182c2d140af804e 0xe764398c68836f 0x55a38dc1ed05b6)) (q (w 0x182c0f541578c12 0x43e2b4810e8c17 0x245a3c2c49d1d6d 0x232c48247899e8a) (w 0x2c023d9c8db122e 0x1c9419d47d18e4a 0x128475547258586 0x19b46248dfe9043))) (q (q (w 0x21ce7908338905b 0x2f624d9c71d0561 0x285633489dd9892 0x232a534cbe10a49) (w 0x251448d8a9d9f22 0x9e257ac8df1212 0x1c3a13ccee9109a 0x3dac6ef8191033e)) (q (w 0x13cc4b5470f8676 0x3c1c29285271676 0x25ae222879f0fae 0x2d96005800f0069) (w 0x37fa5cdc7af146d 0x24225ecc66d053a 0x142c0074bdf9e72 0x64c4b54bf38a12))))) (q (q (q (q (w 0x30560f6825697f3 0x5a43128c051c09 0x3186196870c984f 0x3ebc3d786a5184d) (w 0x309e2fe89b48d4b 0x3eaa65ec68d1a5d 0x2dd47024cc58c22 0x26ec0b44cc78c4a)) (q (w 0x19a440487db0f92 0x332e71c881082d3 0x1ab4580870f11a1 0x200440689dd0e62) (w 0x257a416c82d0cd2 0xca475f49dd8b5a 0x142428581d099bf 0x342e2d38e749a07))) (q (q (w 0x34be47e8ea311d1 0x1f2a6b2c61303d5 0x9f474d4d6f8c26 0x16726c0c1b71106) (w 0x2b413d8e9b0c62 0x36041f383a3067a 0x4643124d818c0e 0x258c34d89588233)) (q (w 0x169c496894712be 0xe0a34dc95f12c6 0x23ca1c1c84b1172 0x25544a189291e16) (w 0xe1c5f286669b5f 0x251c496895913ba 0x36ce1c3898497cb 0x2c426edcd870cd1)))) (q (q (q (w 0x33344e84dff870e 0xe0c453890493a3 0xe0e4ab89170846 0x2bbe70e8b2915dd) (w 0x1f2a1d7c3f7075d 0x1b1471047cb8c1e 0x1fd63fa8f629c0b 0x3af2710c5b712f5)) (q (w 0xfc428f4e278652 0x15cc0f543f187ee 0xfde295888683d7 0x2472719c4190fb9) (w 0x6246774e3987ee 0x16444dc887a8313 0x2f765ee8a7a9373 0xa1a71dcb1911a1))) (q (q (w 0x2d5c2544287852e 0x7ba0a3c1470d42 0x7d44c941ef865a 0x1a862b580d08953) (w 0x2eba734c23d1ccd 0xc046444baf83da 0x24d274cc0850112 0x24c449c89211546)) (q (w 0x3d6c71289f09547 0x1fc43f78a231556 0x1a6c788829d0c9e 0x165471988969c4b) (w 0xb5c5bf8e649c67 0x213458e869b1c4a 0x114c1948e270c26 0x142c284850709ca)))))) (q (q (q (q (q (w 0x142c0aa8a888d37 0x24e258ec5090a0e 0x313c1a84b7f9e9a 0x2d144934e259256) (w 0x236c726847e968b 0x13fc0c2803d1282 0x2e42338525076a 0x26bc7238bab088a)) (q (w 0x27c414f8aa3168a 0x26a45558f590f4a 0x1fdc3f787f90ec6 0x2c7408387eb0c8e) (w 0x141c27284a50d36 0x7ac47544a588a6 0x1eb43098937180a 0x69a27fc6470fe2))) (q (q (w 0x119c6d141a78ae6 0x27da233c1c11712 0x1fbc29589a3110e 0x8b20f5c64703d6) (w 0x35cc4d789730182 0x70c68386b9132e 0x368423d829f0376 0x22244a1891913aa)) (q (w 0x27f413081eb109e 0x1fbc55587f114b2 0x13fc32387fb0d5a 0x1fe43d28d1d0c26) (w 0x246a0f5c4e50c8e 0x1fbc0f5895d07ee 0x129422985070c8e 0xdf40d341eb99be)))) (q (q (q (w 0x14ac7188b8f11ee 0x247414f89470c26 0x337c0f5895f12c6 0x7ae252850709ca) (w 0x1e1c2e981bb06e1 0x24d42d38bb51346 0x38ca116c8791262 0x1da423882270bae)) (q (w 0x17c35c80df0e16 0x11ec23f87c31b42 0x2aac3e289fd1c52 0x16c459082e70fde) (w 0x1eb42d3898d164e 0x268c0dd86470fe2 0x1ae43ab838e86e3 0x2eec6858d71087e))) (q (q (w 0xd9c1b889411aea 0x2c842d88b27131a 0x26a43f887ad0b4e 0x191c3fc87a50fee) (w 0x1f6c3f887ad045a 0x1fbc4c387f71352 0x191c3fc87a51a3a 0x37c3ad869486e3)) (q (w 0x341c1c586b90f4e 0x11ec23f82af071a 0x22244a189551b42 0x1eb41b88937109e) (w 0x1fbc55587f113fa 0x191c3fc87a51a3a 0x2fbc586890881bf 0x119c46f86c511ea))))) (q (q (q (q (w 0x3dc45ab80d30d72 0x341c23f89df0b62 0x25744ab83511b42 0x24e44468853128a) (w 0x310c130832901be 0x1fc452c89fd0f5a 0x2aac4c387f71352 0x1fe43d28d1d0fde)) (q (w 0x7744ca40df8c8e 0x17c48b86f901c2 0x1f546d088871aba 0x6ec5558e2908fe) (w 0x244c3e18cb486e3 0x16c44c6837110fa 0x169c4d18b21180a 0x29644fe87ad0fde))) (q (q (w 0x191c3fb89a90fe2 0x1fc43d68c43045a 0x261c3fb89a90fb6 0x1fe43d28d1d0fde) (w 0x1544d7422d8c8e 0x24644ea8da1053e 0x213c444894312aa 0x27f4621822d126e)) (q (w 0x1fdc4d487f114b2 0x1e9468e87ef1556 0x246a02ac6470ff2 0x1fbc06f80551eb2) (w 0x147a02ac2610c8e 0x35744cb80df87e6 0x13942558054845b 0x7ac25283a908a6)))) (q (q (q (w 0x89c71940558a0e 0x15c36087710e22 0x25b42d88b270002 0x231442b87ad0f8a) (w 0x258c2d389590ba6 0x26b416b890a8003 0x11fc4ca80d30396 0x231442b878b0f72)) (q (w 0x14c4600838b071a 0x300400083718ba6 0x251c26982610956 0x114c49d84e50a0e) (w 0x258c4ac85d30a62 0x257c083832905ce 0x114c28381eb00aa 0x16ec0dc8b468003))) (q (q (w 0x38c07085170fc2 0x15c46b240558716 0x169c56c88eb03d7 0x9c49b89110a56) (w 0xe3e2298001015e 0x7c6473844503e1 0xfce4498dc51c59 0x243c4748b7b1b55)) (q (w 0x23421f9c1eb07e6 0x31ac47d8c1914fe 0x15921fbc91309ca 0x1c2410281cb171a) (w 0xa4c3d587b51556 0xfdc4fb88e70a8a 0x1394489852b0b4e 0x15921fbc56f0c26))))))))) (q (q (q (q (q (q (q (q (w 0x190c1be872f156e 0x2392233c305171e 0x14ac23344719996 0x119c26688ec88cf) (w 0x3ec6248471060a 0xfcc2b783f703d6 0x243a07dc61309ca 0x2ae423d41f183e2)) (q (w 0xb06394878d0582 0xe3a1f9ce6d1675 0x142428580af01f6 0x422980270a0e) (w 0x7ac43388f281f7 0x114c0578919004e 0x23d207dc00101f6 0x7ae49581eb06c2))) (q (q (w 0x13940d3837d171d 0x15121b0c9450c26 0x204438f89a51126 0xa7c1b088f50382) (w 0x14ac0f5895d0a56 0x3ec49c895d1236 0x114c05780270a0e 0x33ac49b40018002)) (q (w 0x11840e440fb9276 0x458e86a115aa 0x2aac23d8f128393 0x7ae3f887ef1446) (w 0x24821b0cfa71221 0x24ec49889351b66 0x72427285071bda 0x7242728be508a6)))) (q (q (q (w 0x2b6c789438f8a0e 0xa841c5869487ef 0x1ae4564847b0546 0x16d42d98aab18ca) (w 0x192c57687ef1496 0x21e449b8dbf126a 0x25f2233c83f115a 0xfc4209844702ba)) (q (w 0x13445b6851f0a42 0x11ec23f8e291a3a 0x1fe44fe8aab0f4a 0xea413087f10fde) (w 0x187c0e48467071e 0x192c22984e50002 0x104e229850707ee 0x147c365838d1901))) (q (q (w 0x1e343d28d0708f6 0x2cbc403880b0f02 0x251c4ac893b09a2 0x104c44888c512be) (w 0x114c30f826109ca 0xea428381c90002 0xee456941c9871e 0x9dc52f856516ce)) (q (w 0x2ccc34685690502 0x430281c9004e 0x2d7a000c50908a6 0xdc20e4c367003e) (w 0x251c4b18a011446 0x33da1b8c95f1276 0xc141be833d0396 0x261c4a3890b08f6))))) (q (q (q (q (w 0x127c49d438f9556 0xdf45758647128e 0xa046b4833d0b4a 0x141c27286931d36) (w 0x3602209c00108a6 0x14242838d6119ae 0x191a233c60f0a16 0x1394229849f83d6)) (q (w 0x4233837d0a0e 0x7d46c0856088cf 0x19a4400838f0952 0x119c49d891d09a2) (w 0x142c28484e50826 0x141c000860f025a 0x1f84357438f88a6 0xb0c0ec80e101c6))) (q (q (w 0x19443f7898719ee 0x20fc47f8ee1054a 0x370c61e4413915a 0x129604f8f5488cf) (w 0x104e49884131221 0x1b2c28f8e1d19dd 0x28b448d8f351ae2 0xbfe17f83c08953)) (q (w 0xe2c5168d1d0952 0x1e940198f13071a 0x7ac4fe8a23130e 0x191c3f887ef0ff2) (w 0x1a4c45383830826 0x29c131438384c2 0xba41758cf70346 0x261c55586ad048e)))) (q (q (q (w 0x1fbc3fd8a230e66 0x193c1528ebb0fe2 0x24c448888ff1dc2 0x1a8c1f8877a8347) (w 0xe1c5b686cb0a3e 0x7ac4fe87a5071a 0x3cd432787f10ff2 0x91e43888a5122e)) (q (w 0x1e945168d1d05fd 0x1fe44fe8a23130e 0xe2c32387f10fde 0x36dc24f8033071a) (w 0xfdc30f8261048e 0x2612123c5870346 0x114c283893109ca 0x2754126814685d7))) (q (q (w 0x1f9c04f829f135e 0x13542d2845f0266 0x29643d286690cce 0x1fe41c683871446) (w 0x244432382eb0fe2 0x22b443c8931126a 0x187c130850b107e 0x141c000812d020e)) (q (w 0x119a04fc45309ca 0xe34235847f0d96 0x7ac4fe8aab0f4a 0x21c43f887ef0ff2) (w 0x191c79a8a65114a 0x3e5c6b98c3c828f 0x347425282b904c2 0xe3423f80d303de)))))) (q (q (q (q (q (w 0x2aac3d286ad0066 0x1fbc3fc87fb03d6 0xae404f8db7028e 0x142c1c184ab048e) (w 0x4b41c781070a12 0x139428382610002 0x4b4083864708a6 0x114c283838f0002)) (q (w 0x4096810707ee 0x27e2298507071e 0xcf42d1856f14cd 0x141c140827d0602) (w 0x9c307850b0a12 0x15c4305414788a6 0x936430891083d7 0x7ac0a38b33025a))) (q (q (w 0x404f8453004e 0x15bc33d890e85d7 0x12a217fc91b1f76 0x1e344fe8a230f42) (w 0xbfc1be847b0f16 0xbfe43889131e6a 0x2d321c1c02f1879 0xd6c697843b171a)) (q (w 0x1ab45b68ba30a3e 0x20343c0878d0f4a 0x134433488071016 0xe3e229802703d6) (w 0x19a415282c1100d 0xe3c26889091de6 0xbfc22980270c1e 0x9c0a38b3305d6)))) (q (q (q (w 0x984000812d013e 0x139428385090a16 0x264476438f88a6 0xe3c7898901128a) (w 0x142428384e505fe 0x2ccc09682610a16 0x114c01381eb028e 0x2661758001013e)) (q (w 0x7d42b08655181d 0x9c0a38e9b0c1e 0x404f809908a6 0x15cc00f8f888003) (w 0x2c9c5908b25108a 0x3845d489a31c5a 0x2b9a00fc9e708fe 0x342c313843f0522))) (q (q (w 0x7c2e885a7164e 0xcf43e787730056 0x2c006809d0076 0x1f6c3f887ad17e6) (w 0x1e946b889870fee 0x2aac23f80e30ff2 0x2b84272864b0fde 0x141c3f489e708a6)) (q (w 0x187200fc50b0a12 0x2c945d4836d0ada 0x114c57089e30bfa 0x34005803b067a) (w 0x15cc1e44099813a 0x26400f8016813f 0x2fcc005800d07d6 0x2dc200fc50b0a12))))) (q (q (q (q (w 0x14681867d0d06 0x400f850b0a12 0x1542ef8c72803f 0x1fc44fe85291a0e) (w 0x25dc32387f71352 0x3841c6838b01c6 0x1b6415e822c80ab 0xe3461e80e5060e)) (q (w 0xacc23f847b0182 0x296455587a50d5a 0x1fec1768e4713fa 0x192c3f887ef0ff2) (w 0x30e4591829f09a6 0x14840a180548133 0x1e94235847f08f6 0x1fbc3fc89fd1556))) (q (q (w 0xf2202ac6470fe2 0xd6c3d281479a9a 0x2e2c50987f9164a 0x15400b80d10c8e) (w 0x1dcc39e802b006a 0x2b84006800b0076 0x3e4c04c842308a6 0x13941f5801f0846)) (q (w 0x141c3f4845315c2 0x2c3b9873d0056 0x1424000800d17e6 0x15bc0a3401f8a16) (w 0x202c592835b0f4a 0x3e4c5fd8c31185e 0x43c19e80170f9e 0xd401d801f004e)))) (q (q (q (w 0x2fcc04e800b001a 0x1424285800115c2 0xce2000c45309ca 0x28b476c8d431092) (w 0x3a644c98d80803f 0x2bc414080850112 0x14ac2688a1080ab 0x24744af890b13ba)) (q (w 0x15441386471276 0x2bc46b78633065a 0x15622984770002 0x191c3f88a231b3d) (w 0x3462798ede8133 0x51e000832918dd 0xca400086050d15 0x1f2c04c4147828e))) (q (q (w 0x91a04cc4530002 0x359c1158ee11332 0x1fc451180990c0a 0x114c25589110c8e) (w 0x154000814708ee 0x1f744d540999bda 0x202435187c90ee2 0x28042d484ef09e6)) (q (w 0x11dc4b1837109be 0x257c49d88c51122 0x1b243f08096828f 0xa9c3c68eb501a2) (w 0x2cbc7bc88070552 0x2314448885713ba 0x3464af853109a2 0x51c3028d671216))))))) (q (q (q (q (q (q (w 0x41c49d812d0652 0x11dc02a809912b2 0x98400084530956 0x2663998dde80ab) (w 0x4b64888c1d121d 0xfda0a3cdd7119d 0x7ae229805508b2 0x1560f580550701)) (q (w 0x5520f5cd311211 0x22454485610ade 0x114c0138613010a 0x1540138af10502) (w 0x15622c800108a6 0x2c943e78671002d 0x556570800f001a 0x260a116c36d1259))) (q (q (w 0x10ec04f42479ce2 0x1afc73a835b1f12 0x1f3c00b85a70f0e 0x2714007800d16ca) (w 0x27e30885d11ec6 0x165a140c00b02a9 0x302c1c942eb844e 0xc1448342ed8ae6)) (q (w 0x367400f42ff9232 0x25c00f4371860a 0x164c2c882250da6 0xc14161837101c2) (w 0x282c32186ad0e5e 0x1b443e386f10de6 0x120443e401f854a 0x189a1b8c033005e)))) (q (q (q (w 0x25a1c0c2910b56 0x27c1404097871a 0x114c02a8d8f0016 0x434285d114da) (w 0xcac179409f8d26 0xbce09a8401026a 0x134451189dd0cc9 0x36621c7c4531276)) (q (w 0xaf41a3883509de 0xc0c14e8a3b0582 0x17f464c868b1216 0x23144488857013e) (w 0x1e7c36587410e4e 0x368438e8001071e 0x201c3c08db5128e 0xbec49d84d10cd2))) (q (q (w 0x19a44008e3908a6 0xbec49d84d112be 0x1f744dd409f88a6 0x3ad43e484690eda) (w 0x17a440388090f02 0x224442b80d1165e 0x12ac4af853109a2 0xe3c3c58959012e)) (q (w 0x27c17d893b128e 0xbcc7b140d188a6 0xc9c34486930c06 0x41c068890b1932) (w 0x422982fb013e 0x14a45c8409f80aa 0x114c76e8ae081a3 0x3c00685f7002e))))) (q (q (q (q (w 0x18402a8dc90d16 0x1860008461013e 0x1842298ded17e1 0x1fd2030c09f0dee) (w 0x27c02a80610dee 0x181c19781d080c3 0x6bc0fb42c19912 0xe8c2ce833d05e7)) (q (w 0x181c2b5856d0c62 0x2444770899885f7 0x161c2558ded0346 0x68e2298061013e) (w 0xd1e3458f250d11 0xd1c1978ded15c1 0x15404f81a308a6 0x13842b041a38002))) (q (q (w 0xf944de82551106 0x68c7ca8cc0871f 0x72c62841a3813e 0x2efc17d87270ac2) (w 0xb0448582a50d26 0x181c342891d00aa 0x41c644845f0606 0x18400084530346)) (q (w 0x18b42e742fb813e 0xf9465f8255071e 0x181c34282fb010e 0x27c03081a3020e) (w 0x18622c800108a6 0x23fa04fc12d1235 0xdbc00f41079616 0x219429585a70d76)))) (q (q (q (w 0x235c46e88df1056 0x2cc479b401f854a 0x158a096c3a9003e 0x2c04e81550ade) (w 0x2dfc08c873882ab 0x55208cc9371272 0x1a342e88611138a 0x15400086890d16)) (q (w 0x5560308453004e 0x68e48d8c31121d 0x1304122814b0299 0x138c11f8aa08297) (w 0x195402682d30296 0x9647db8af70ca6 0x11840e8808303e6 0x19fc013800108be))) (q (q (w 0x2bc02a81550662 0x84a0a5c45300c2 0x19fc0a5814d8ade 0x184229802700aa) (w 0x15bc180414b82aa 0x1a1408785d10502 0x9c02a800114da 0x5560aa806108a6)) (q (w 0x52e0aa84590295 0x157c32986550011 0x117c2308fb50746 0x4345830302fa) (w 0x52c0438453004e 0x5a2004c0610d1a 0x2dfc61641559126 0x34c412341699272)))))) (q (q (q (q (q (w 0x74644981eb1126 0xe8a0f5c9831211 0x1564550424586aa 0x95644986a4848f) (w 0x287c140c72719ed 0x8fc12385630396 0x45c1e884c109c6 0x7ac18281d102aa)) (q (w 0x224c0b481a3004e 0xb3a0aac5d1015e 0x5a60f98b530caa 0x68e7ae84d11da1) (w 0xe8c7da816902aa 0x19fc22f846100fe 0x15400080090ba2 0x52c0438453004e))) (q (q (w 0x2b32004c0610d1a 0x23fc15281558a56 0x23ea0b4c9371222 0x33dc45f41d19476) (w 0x287c393874103a2 0x8ac7038cf683d7 0x7ac3cc8f3508e2 0xcbc2b081cb1a66)) (q (w 0x434582ed0606 0x15bc346814b015e 0x18422980270012 0x8fe68d8f7883d7) (w 0x285c698878104b9 0x241a123c361047e 0x34cc7508d3108e2 0x1744449824714fe)))) (q (q (q (w 0x9762688360848f 0x68e12e8a7f0345 0x60c033815306b1 0x3e604380f90332) (w 0x3de4577852b0e1d 0x1c7439889b7060a 0x201c4008863000e 0x287c75087410cd2)) (q (w 0x45c07c8a7f1a66 0x42558c49048e 0x7ac33f85d10012 0x224c0b4814b08c2) (w 0x114c03080af0d1a 0x1a3422980af0346 0x7ac2e8800900c2 0x8ac721880681f3))) (q (q (w 0x29341be80d306f6 0xe4c07c871b16a6 0x15bc0f585d10cfe 0x114c013868d0012) (w 0x954699400980c2 0x21c22f84611f6a 0x17f40a585d1015e 0x9c00080090d0a)) (q (w 0x46207cc45300c2 0x130c72c83d109a2 0x17f444985d101f2 0x2434480270d0a) (w 0x114c030814b0002 0x8fc0968d7881f3 0x15344df8c490772 0x5a42b78d7b1a3e))))) (q (q (q (q (w 0x7a08cc5fd1126 0x1ab47a981471602 0x8ac404880d0fb6 0x17442a681690232) (w 0x224c6bd8af50752 0x15bc1c981a30bfa 0xcbc2e885fd01f2 0x2434486850606)) (q (w 0x114c05780270002 0x1164030814b02b2 0x2bc66280268013 0x3cc4403401f88a6) (w 0x904268882c81f3 0x16741f085a50b9e 0x44c0d78c0306c2 0x194c32a8e13009a))) (q (q (w 0x5cc19e855f0ae2 0x7c4cd83310746 0x161c61380550956 0x2bc644845f0606) (w 0x9c00486070d0a 0x7e22980610002 0xf9465f862d02ad 0x46664482c1065e)) (q (w 0x1ca40e88cf7136d 0xa02096ca170e3a 0x4b479a8d63177e 0x16742d280af1892) (w 0x72c72e81e7035e 0xc0c00f856f0ac2 0x309c08c833108be 0x9c0048c890c0e)))) (q (q (q (w 0x18405780550002 0x1a12000c45908a6 0x16f477640098c26 0x2c00687ce803f) (w 0xc9c3444055801e 0x46621d8c3480c3 0x16a459381c9112d 0x51e1548694825b)) (q (w 0x52e2e3886f0c6d 0x23cc47487af1c59 0x54e3338c5f100e 0xed20abc22d1275) (w 0x5741614169807a 0x1ca40a2415f82be 0x3b2a0b9c3111a8a 0x1ca435682b1166a))) (q (q (w 0x19a40a2880d0e3a 0xa4c43941838622 0x68e5e88c948333 0x72620487d111c5) (w 0x1dc277838908f5 0x77c37c86fd1636 0x33e42638b8483a3 0x3e2a0f5c47712a6)) (q (w 0x1cec293422d853a 0x27f43b1879f076a 0x2d8c4a4423f8f06 0x9566518668848f) (w 0xd3212ecca308d5 0x428a42818002 0xbb60bf82c18a22 0x217a17dc5710e35)))))))) (q (q (q (q (q (q (w 0x15c432e433186fa 0xd561de804c869b 0x2b3a0c7c4c9031d 0xd6623284a11cf2) (w 0xd860e085b71cd5 0x115c317898110a1 0x238a1bdc3cf08a2 0x7b44ec438994fe)) (q (w 0xed60778150871f 0x2db21dcc78d1bfd 0x1e0449e83a913fe 0xf062dc8802877b) (w 0xf262638c451919 0x240a1e7cd771e1d 0xc442b343e189d6 0xa741e743e5955a))) (q (q (w 0xfae5c088d6879f 0x24fa1fbc3111205 0x16b44a6440190ee 0x348c42e8e808813) (w 0x119e27d847a8827 0xb8a238c9f313f1 0x79c1ea42e389e2 0x120622f84610072)) (q (w 0x117c1c981f307a9 0x127e263893e8727 0x2952111c22305d1 0x3a2c29044a589d6) (w 0x333c00084088953 0x112c03482988983 0x130e7358ea48897 0x2e1c1d9855105f1)))) (q (q (q (w 0x1e8c38187610fb6 0xfc0c985270f42 0x240a17cc293088a 0x13c4273890d0002) (w 0x134e51180aa8993 0x137e45a80011191 0x138e1eb85e70b21 0x30c2277cc251009)) (q (w 0x19ca27fc9331946 0xcac592416382c6 0x1394658890f0012 0x31c0c9877f079e) (w 0x29bc16d88d311fa 0x2494262834d1f3a 0xf3e47485710002 0x269c1948a6f1649))) (q (q (w 0x332c0f885d10d0e 0x2e5c49481ff1686 0x13ac3bf41f1879e 0x203c0848925098a) (w 0xf3e497846511a6 0x704188829d14b9 0x23a46c988fd0526 0xf3c24d865b0ae2)) (q (w 0x24aa0f8c1f1125e 0x34fa0f8c1f114be 0x2494283c4c51dd6 0xf3e46983cf0002) (w 0x32da0f8c1f10936 0x11d2225cb670896 0xfc10345098942 0x144655286608a17))))) (q (q (q (q (w 0x197a28ac2df1d56 0x11643c845118a22 0xa7470445518fd2 0x2c01b45678622) (w 0x164616e800f001a 0x340058f1f0fcd 0x16ae2c88859001e 0xb5c181874914e1)) (q (w 0x1fa4002809d1992 0x21640c985ab08a2 0x139c41e45918b22 0x22dc2118b250a62) (w 0x43c0128bad00aa 0xb042c88a8d0002 0x3c2d584510fd2 0x227a2c8c00b001a))) (q (q (w 0x158c01345ab892e 0x3c005803b013a 0x2742b145b3801a 0x34007800b0076) (w 0xa7426286ba8b6b 0x108c294859113ce 0x2c3f3836d0b6a 0x16cc45b800f001a)) (q (w 0x173e5cc89f88b67 0x1f9c1b68591069d 0x15a421185771f12 0x3c006800b0b66) (w 0x1ee4012874e869f 0xe1c2c889e7165a 0x3c1a784510fd2 0x43c211800b001a)))) (q (q (q (w 0x2c4414e89c88b67 0x16cc3cb882110b2 0x164434689e70a52 0xd3c22887e9070e) (w 0x108c005800d001e 0x3c5c7c445b3821e 0x16cc664859113ce 0x179c2bb8f828bcf)) (q (w 0x128422887e9154e 0x33241a7859113ce 0xa740b945e78b66 0x164417189e682e7) (w 0x179c42c85b31992 0xd3e1a784510fd2 0x2c01d80350b55 0x2c942ba800d001e))) (q (q (w 0x15d444f45ab869e 0xec01a834f164a 0x16ce006800f0016 0x13142f3c4e71709) (w 0xb8c6648001116e 0x1f9c2d984a310b2 0x3c005834f164a 0x16444f387e9001a)) (q (w 0x20643d2807c8b67 0x10ec2c889e713f2 0x12745d68cc9079a 0x2c942ba80350076) (w 0x3400585b3069e 0x2c2d98ee7001e 0x16aa03ec00d001e 0x144a03ec07d08a2)))))) (q (q (q (q (w 0xec002849108b2 0xd3e005800d001e 0x1f6c06485d10c51 0x202478286870e3a) (w 0xc0c187830d100e 0xa4c14e81990cd2 0x1f9c262873d0056 0xd3c22c88b708a2)) (q (w 0x2c007807d002e 0x2162015cf89001a 0x13940158eab0efe 0x22dc22887e7098a) (w 0xec002849108b2 0xae006800f0016 0x19542028c311649 0x1f9c26280350056))) (q (q (w 0x5c22c88b708a2 0x3c005803b00fa 0x13145e3402b801a 0x64c08988588a27) (w 0xd42898521030a 0x11443f384c509ca 0x142488459116e 0x34007800b0076)) (q (w 0x1e546eb88588a27 0x20e461c82190606 0xd3c289802b0fca 0x1f9c01d80050922) (w 0x34007800b08a2 0x1b8c3a18b188057 0x3e240c9829315a2 0x5c24b8b2505b6)))) (q (q (q (w 0x11443f380c700fa 0x2164006800f0016 0x2c01b802b0936 0x34fa01bc00d001e) (w 0x131429387a10f02 0x64c2da8027116e 0x216422887e70cb2 0x125c59284450936)) (q (w 0x2c007807d002e 0x3ba210cc02b001a 0x2c10c807d006a 0x3e2210cc00d001e) (w 0x22dc262821905f2 0x5c2da8423004e 0x2c22887e700fa 0x125c592800d001e))) (q (q (w 0x866015849b10b2 0x2c9403e82f9002d 0x108c24d8859092e 0x1f9c01388b7098a) (w 0x34007800b08a2 0x16e411f42f98056 0xdb462a84690b76 0x9c45b84c505f2)) (w 0x111422887e70846 0x1f400b8497164a 0xac006800b001e 0x47f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,1049465171914481850),(2,113261375897751),(3,6174498852),(4,1153061707843354799),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,1261055728110739476),(15,208914793275469),(17,8523364145387386757278),(18,1148524568480202803),(19,136904634491092),(20,188022595969094),(21,9187451444438194569374),(26,106663500726409),(27,9187446935889221370014),(28,1044962120163410066),(29,109414427410578),(32,145138219417609),(33,963232807665663901731551051782),(34,1396163717401862169),(36,11275534473),(37,13423018121),(38,13423149193),(42,1053955574180593770),(43,15089778950057228369924),(44,210015244574799),(45,572008833883758617),(46,69825297047577),(47,25692219484141622464217094),(48,1153061707239088311),(49,3416301),(53,13691617436),(59,14942214005766452543494),(60,1148520721666203814),(61,1153058409375523015),(62,1121528812192252062),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,16624574878776999966588936),(70,1396185707433091110),(71,1477307135977652241),(75,188023401275471),(76,229252335624218),(77,169882130128921),(78,113261375971486),(79,99140772600428057558827066),(83,1540282755445907475),(85,25502113877),(86,113262516822174),(87,136903896236219),(89,106663500800151),(95,279807698286521398665425240068),(101,10182981046451145187346),(103,170428262178838),(104,27716804663),(106,572019282264178729),(108,9150409311109021220904),(111,12988039103448051523661),(114,10256632915856673923090),(115,10256777031044749778962),(116,873798943896707223),(122,819742003801809042),(123,963857191877664914),(124,25568927780),(125,136355147055188),(127,127242910916704578211946521),(128,1914091971287842857),(129,4464440851152175808532),(131,11437936188882120327190),(132,1144051209248342203),(135,77078208564475834859372702),(140,1657439569421631529),(148,227057674674231),(150,7220817625690774972714188800131078),(153,8892393622247377756318),(156,8855491107653075984456),(160,9445854494552153727129),(162,15495837013154633662468),(163,117570471175466436234625028),(164,4685968444563615367218),(165,9445818464107142906029),(166,9187550532425754198174),(168,65289816507423682427240584),(169,70729539901752157729030229),(170,59380809302066),(171,1117009269243183173),(175,1396146124410331167),(176,1261060124546637832),(177,69293757475222517943071197891028713478),(180,1477255999693332548),(181,14295179350),(182,125731753507048062728749078),(183,195717969240100),(184,1153061708514517055),(185,38386604753945026233417732),(193,314464577301704776925877157892),(196,2292112845403273377191477546893316),(198,1085498367583641769),(199,1585318751988064281),(202,10805821596),(203,65289410679062857648423062),(204,62128581492777),(205,145655974592827369775372087065332959723524),(206,195720317820963),(209,837769594772635740),(211,8781690621113876734121),(212,124825206662251983023669283),(213,106663836426386),(219,1058472919582498986),(223,12618036865013010325529),(227,11544076450),(228,9371909859830469214270),(230,1396185707164540963),(232,3813566278610727844145420400216484857193218052),(238,10846928735012546469922),(239,10847144907794660253730),(240,6490648394708548527162717735354372),(241,9482747969503688581270),(244,72846340749794557503545480),(245,9371927843438290460697),(247,1148518522038804630),(248,77380439974334699382939720),(251,819750800968704162),(252,1035923583082487970),(253,1035927981531660455),(254,574473698252265855907775398024),(257,8053252101),(259,162730472685576),(260,11807285363036437938208),(263,855785096552456355),(265,8781695141206379839646),(268,9187523502032232497310),(272,57491281268285738268900803298793144324),(273,11585037197538547351599),(277,25503285460),(278,1144030863786229815),(280,1085498367852109997),(282,1058459173606678686),(285,69952712599129397743488613589283110916),(287,9187514494832977756318),(289,1342104578082299938),(290,963883583579685063),(291,1144046262184230998),(293,1040432681274646678),(294,1080980471285088340),(296,1400997),(297,1071985916615540892),(298,25503154388),(299,72544109294885952004866184),(300,1040445327000658083),(302,1531343734301171732),(303,15906349212),(305,53171269989662569038296849017894821906),(306,1914091971288031279),(308,77380661380294631497326750),(311,12987656376651138957344),(314,572011035054530615),(316,594283460734921598935651041416),(320,136355080093915),(321,8855491114250145751124),(322,69826371108956),(323,72846562137745039782396073),(330,11216124826914795126824),(332,97318457409704),(333,131953275027628),(343,195720653889581),(346,7379517346744583757878),(349,1716011661733363744),(350,1441321209710395437),(351,1042417452724886891449029156886),(352,122609909481630),(355,1724912745834659862),(356,7158066364011812626543),(358,572019281995948105),(369,69824827285529),(373,60153611234756722313895573175625154594),(374,122609909481623),(377,819750801170038951),(381,136904701305001),(382,1040444774828761246),(383,1053944579600760895),(384,1044962120968954014),(395,118477608298068373619736582),(396,102815747006615),(399,14094708658021262049311),(400,122106156644342787438133278),(408,8560262138230789955653),(414,1148547113099509926),(415,1441214006856900640),(419,1148554260193722558),(421,3652793136153727483908),(422,1153058409308160169),(424,12618653927983163359302),(425,210015244501023),(426,128106460676233),(428,76775977001475885534470167),(432,28253757481),(433,9372026979812684185758),(436,186922681606217),(440,22952984583),(442,1679549),(443,116561655931074),(444,4685954936513512472608),(445,5213176025363082342712514320982152),(447,1071986469458370723),(448,1657386792662163501),(449,193134968324319696343904960528),(450,4685936919366223913033),(452,9372067496263928496152),(455,1040449724912951465),(456,1657386792661884969),(457,8560329702126040711351),(462,8560329682882506596518),(465,963883583378350274),(466,1035941177416278210),(467,1035945575865442498),(469,8523751527),(470,14094393464882962882654),(471,12101482991104444407878),(474,534855084556336815274430972040),(475,1144050660901961848),(476,15532622428658716827673),(478,1896155095327817801),(479,4685968447312663076937),(480,14315182367881767813124),(481,1148554810352296126),(484,508966137829744713),(487,1121506268579274824),(490,8560329699376322068646),(492,63473212942080005790860637184259653638),(493,69826371223611),(495,6577365051),(496,981884782848499766),(498,69825297047574),(501,12987471681780974321750),(504,193520355352645),(505,1607847196626591792),(507,981884782848458815),(508,963883583378350243),(510,128452353245149422426865732),(511,114912791191752),(512,8043744286523381202967),(514,72544109439018734414512264),(515,1148554810352017561),(516,128657491075162),(517,127558852403371),(521,139650460467263),(522,8633932013241286017178),(523,1896072074280755273),(527,62128984334409),(528,69824827318297),(529,1035941175671111782),(533,8892375605648972603550),(540,1148554810351902895),(547,12396716465226540220488),(549,633898146676441609618545033384),(550,14094366441082954178654),(551,131955422773448),(561,119861130461347),(563,1540300897656692806),(568,227057674706999),(569,7248511017),(570,1121515067961319577),(572,1540287703517159497),(576,8560329702126040711337),(582,14966522007),(583,9408879931715770310831),(586,175929175679008),(591,119861129486422),(594,69825163124795),(596,12987561753774327054428),(602,856739739850376759401481732117),(603,1062978720179380399),(604,127558852796623),(605,8633932013240480686234),(606,100065961246871),(607,228704727523398),(608,128651317059674),(609,884772),(612,100061934182454),(614,62129588125737),(615,13209309970786117500975),(617,27985141845),(622,14832845012),(623,8456454161),(624,102266125508775),(625,109411771653785653128945743),(631,59377587773488),(636,1540287703517159503),(639,981901274583351369),(642,25636626463),(643,6107602969),(644,1121513418693877913),(645,1333105624627855385),(648,1144051209046786217),(650,1144051209046663321),(651,267897727120140612170597113742653769388235147372969988),(653,1657386792662171695),(654,1459212463790161989),(667,17780432595306561345418996226648489988),(672,193520355475487),(680,510089935508024590435187638358),(685,534854781291855223646099546248),(691,4685720703697921556484),(700,1387201054407876632),(702,9150639029325103300719),(703,1720444884026613847),(706,1585336893124976672),(727,572016532143120454),(728,23891632173),(738,132507057873052),(740,16108069098),(741,1071985916682657955),(742,15906717853),(743,4685887375921428070455),(755,414381199336071193),(758,202317723713613),(773,1058473471284469929),(778,8781695141206178586799),(779,1148531167496462499),(781,1715933587683541033),(784,9187564043225441697945),(789,1720444883556819023),(793,1148544913472184495),(799,572015983460925502),(801,28991832114),(817,9445854489604351402137),(828,1720444883556876335),(842,14351864145614343290884),(843,7600900822769125843102),(844,2621457),(846,14647012050793696116740),(847,14794586003383372529668),(851,1157565308611715303),(852,202866204311632),(853,1603418372179566597),(854,3547457),(857,1058468521871622306),(858,3252489),(859,210015244443679),(860,14315015698961427202052),(862,14610163604140780027908),(864,14942204997467551956996),(865,970579147049783329211019296774),(866,14351918195407746891782),(867,1582216129875072045039775274549252),(868,14610172612439680614406),(869,193520221216799),(870,28454961202),(871,210015244394575),(872,28253634610),(873,30830375736082308503060484),(874,2285845),(875,1720444883825385559),(877,3252503),(880,1071985916615409820),(881,3449113),(882,2302073),(883,3547417),(884,3186971),(885,3219739),(888,28723396658),(889,3514711),(890,3514715),(893,3252519),(897,3449129),(898,3481897),(899,2695465),(900,3547433),(901,3186987),(902,1153061707843092655),(909,1121523866067722409),(910,3449141),(912,5704663069),(913,3547445),(914,279253416822439958),(916,3449143),(917,871611341558253907437834272800),(919,3547447),(920,3383611),(921,3416379),(923,59485042114989304906479123748639342596),(924,1630365194897940554),(930,569483248557709473859642834972),(933,3383643),(934,3416411),(935,27985199154),(936,3219787),(940,50033483800601),(941,3416099),(944,3449161),(945,3481929),(946,3514697),(949,10441334570166161858626),(951,3285329),(955,1387201054408089659),(956,2089281327771039405301756061679620),(959,51683221217305),(960,3449173),(962,1153058408100339881),(964,1387235141550932070),(966,3449175),(970,873800593164091450),(971,873790697559441448),(972,128657088397405),(973,524947030106138416117301051538),(978,3514721),(979,579387977797812130688010534940),(982,3416421),(983,3449189),(984,441403346722037801),(985,11806952137355204690022),(987,34156213174254881468768297),(989,1715931938080702502),(990,1153058407294886057),(993,3136257261247286870022),(994,3416427),(996,3481963),(1001,11275329595),(1005,3481969),(1008,2089303612203088261587729672962052),(1009,100065759371318),(1010,873798394140835894),(1011,954869784503271508),(1012,963883581633183830),(1014,119859250438202),(1017,616563659809352239834249511062),(1022,34088551841830),(1023,64683729964354815769665591),(1026,175925820317744),(1032,20670013481),(1039,1121523314298650777),(1040,1153058408100077721),(1041,1121523315104096440),(1042,208921840746604),(1044,2941249),(1048,8892402629444485013660),(1050,21475221543),(1052,9408843898519027040310),(1056,628946084140262211876436181086),(1058,1540282755446251587),(1060,2292105426830165765949484571869188),(1062,131405465313438),(1066,463922444504735799),(1068,927837191354384408),(1077,981891382267494493),(1083,8043600154838470156311),(1085,25503334634),(1087,1053964920901877919),(1093,108208232837426736717086790),(1095,1720444882952609847),(1097,16108044397),(1099,195720318378052),(1101,131957368897645),(1105,1144042955796766823),(1107,1153061708111470767),(1109,1153061708111732943),(1111,19865600017),(1113,1121499123834806441),(1115,981897980142665818),(1117,131955624050800),(1121,7584202829),(1123,195720318345284),(1125,175925820317721),(1204,1044962120431902883),(1205,8437762202212180584148362973986820),(1207,876589),(1208,22885007452),(1209,14462598659850004201478),(1210,131953878474810),(1212,3113073),(1213,34156213174254881469030473),(1215,66527366266918),(1219,3383607),(1220,3088695),(1221,103371644043204984734203962),(1222,23891640325),(1223,1541626551262151142884897198227460),(1224,53880633614372),(1227,14499483139698522718212),(1229,860289795624386711),(1230,153933574250518),(1231,15238064547260976152670),(1232,11437445230550093021225),(1234,3481957),(1235,1148548761293119647),(1236,3481959),(1237,13355951675504417628234),(1240,113812272791734),(1241,28253241380),(1242,1148554810352320734),(1244,72544182748559586372632650),(1245,199018987479114),(1246,1085496718316355754),(1247,1121523314097201315),(1248,1630365194897940522),(1249,1071985917487964323),(1250,1148549312122773662),(1251,2711877),(1253,210560637919257),(1254,1769969080590188548),(1255,8634031051746929598548),(1256,77077876491556762013655195),(1257,1661872247864344584),(1258,20670013476),(1259,1148544913472151727),(1261,508965588677861449),(1262,136355146301549),(1264,20669939717),(1266,17047027771),(1268,71939609590682877617750162),(1269,13208364209366475857993),(1270,3113051),(1271,1062978718233223331),(1273,3383679),(1274,572023679438250039),(1275,102265856147493),(1276,210015244476471),(1277,139652204839005),(1278,3416405),(1280,208914793455701),(1281,169327206834201),(1282,414377898318004249),(1283,486442642000486473),(1284,195719647043657),(1286,1387225244737634363),(1287,3407993),(1290,102266795950116),(1292,13208440772759500021833),(1293,1153058408234655928),(1294,1121523864994226360),(1296,3416155),(1297,3416445),(1298,3121529),(1299,3088476),(1300,991324),(1301,1153061708514517182),(1302,22817710085),(1303,4683308956637000069656007891684930146676113412),(1304,25502294107),(1305,227057674674255),(1306,8486258940773581807718),(1307,195720653889572),(1308,180875837481028),(1309,170428463505446),(1310,170432825581606),(1311,2523141),(1312,2147688453),(1313,210015244378174),(1314,1121523864993988761),(1315,1585317102452645968),(1316,2629753),(1317,3449209),(1318,1040435979809480854),(1319,1153058409979510985),(1320,3514649),(1321,27985281115),(1322,69825297350715),(1323,69827109437527),(1324,3416373),(1325,13208364209366475923529),(1327,1153058409979633880),(1328,28253388836),(1329,3137877),(1332,188572553052192),(1333,1071984270166909129),(1334,1153061707843354831),(1335,1153061707843297487),(1336,210015244443710),(1337,8486331036854419472534),(1338,1071984270166646953),(1339,29058646064),(1340,69826236866615),(1341,196819494158374),(1342,1612349146651091017),(1343,136902687924377),(1344,3121493),(1345,3121461),(1346,23891599365),(1347,562167573919715776909369589954830655422470),(1349,231453506592838),(1350,1148554810352296158),(1351,616564567426117206536262721685),(1352,508967238213845034),(1353,1720444883556876367),(1354,1153058409375260841),(1355,69826236891195),(1356,25502294108),(1357,2892117),(1358,47832715681817),(1359,1585329197550215200),(1363,210015244443703),(1364,97318457401512),(1365,3383639),(1366,210015244501047),(1367,12618644930687499223127),(1368,1153058409979240617),(1369,15704367109),(1370,1720444882482847799),(1373,1040432681274597526),(1374,14027415752),(1375,6577422386),(1376,1085495069049020623),(1377,7932928714643200041113),(1378,9187383865151929393300),(1379,3137621),(1380,27716763698),(1381,25569280050),(1382,59380205322290),(1383,9372067505057135509588),(1385,77380144830941916288123055),(1387,70126220762173494508462216),(1389,3121273),(1390,8121057372),(1391,1153061708514443471),(1393,11031495253841127014404),(1394,25502244956),(1396,1540287703718486089),(1398,991340),(1399,7583809581),(1400,1148544913472209071),(1401,441403346721849369),(1403,1121527164602491046),(1404,119860459299015),(1405,38219686411669016857175189368389943432),(1406,153937332346902),(1407,153933305790472),(1408,21475344409),(1409,10331230640148587560982),(1410,169328146358297),(1411,3113067),(1412,210015244632151),(1414,170430141227039),(1415,175924880646176),(1416,1540278906014588953),(1417,59380540596265),(1418,170427993604118),(1419,6912696361),(1421,14499438098204019703812),(1423,100616455241791),(1426,927851486079336520),(1428,3121473),(1429,59380205322295),(1430,13208332681418425950249),(1433,1148554810351927471),(1435,62129655324720),(1436,4685968447312394436646),(1437,1657386792527667248),(1438,1657386792662171721),(1439,1080992568865161252),(1440,116559507521573),(1444,175930383753241),(1445,210015244476475),(1446,75264155603631956639121576),(1447,69826236604441),(1448,1585329197550215193),(1449,1044962120432017571),(1450,1071983718196240547),(1452,140754602934383),(1453,140754602025055),(1454,25568985120),(1455,23891632164),(1456,38386530984983129904693252),(1460,1080977171944816749),(1461,12987016785233059700809),(1462,22817710148),(1463,1144046254264148023),(1465,186923151433801),(1466,1657386792662171689),(1467,50581696110634),(1468,1540282755446136857),(1470,1148536114761744543),(1471,1080980472223924305),(1472,193520355475481),(1473,188572553150496),(1474,423388948346626073),(1475,1333127614860410888),(1479,441404446367858738),(1480,27716763703),(1481,1544782505105088537),(1482,1612349146650828835),(1483,1153061708111864023),(1485,231454781792292),(1486,3449191),(1487,14094393462682865885246),(1488,3137847),(1489,1585329197550370889),(1490,13208364209366475661353),(1491,968378385771602073),(1494,1148554810352115913),(1495,77077581330128137985908905),(1496,1085494517682479270),(1497,1121528811856789657),(1498,195720318345257),(1499,140754602672239),(1500,20669980708),(1502,1148544912465576102),(1504,9187383865151929393302),(1505,1144051210657792216),(1506,3121505),(1507,2891868),(1508,6308986912),(1509,6308986905),(1510,13135135749249117732932),(1511,572017633064108124),(1512,3137628),(1513,69825297350711),(1514,7382851626),(1515,1153061707239088287),(1516,59379802365972),(1517,6174425129),(1518,209463877877798),(1519,1080963973643993108),(1520,2892119),(1521,1148554810351870127),(1523,1121513418693992617),(1524,3440732),(1525,6174425124),(1526,1540340484101881943),(1530,11806880061063025877047),(1531,136901614297225),(1532,8437762202212180584144514683289604),(1533,208914793455708),(1534,193520221159449),(1535,1585329197415997465),(1538,195720653922345),(1539,210015244632123),(1540,1148549312122437783),(1542,1121527164602491043),(1544,209464213692457),(1545,207266465562718),(1546,594281345077744705445953872008),(1547,1544791303614152742),(1549,1144046262184214612),(1550,1477242805889343558),(1551,1603343596663775305),(1552,1153061708111864030),(1553,202317723713616),(1555,1148554810352263390),(1556,188574767890526),(1557,175929444081689),(1558,508967238280904784),(1560,62128581681225),(1561,115461271246282647860666462),(1562,1657386792527724585),(1563,8781690628810659405990),(1564,9408767321931125080118),(1565,15975844221721384542263),(1567,8043757814362546061384),(1568,1148547112495603902),(1569,15705358435),(1571,6107414553),(1572,12483739699),(1573,1153058409979502793),(1574,1153061708514156719),(1575,12986931216838931570757),(1577,170428262178854),(1579,1153058407294771353),(1580,1144046262788341919),(1581,1148554810352271576),(1582,188022595969046),(1583,62129789829161),(1584,1153061707843035311),(1585,3112989),(1586,3440669),(1587,4464575988282216226838),(1588,1040435979876753577),(1590,3121521),(1592,208914457780309),(1594,7584145467),(1595,28253634615),(1596,7969853728537095381128),(1597,1053958868621434964),(1598,1058450378654703779),(1599,62128984391748),(1601,1720444883825385566),(1602,9445854480257496055977),(1603,14462751801482010001480),(1604,1148547113099706558),(1605,3137644),(1606,25502253147),(1607,62128984391716),(1608,855787295844130979),(1609,6308978720),(1610,1720477324451766366),(1611,208924256845950),(1612,1148548761762881719),(1613,208914793455707),(1614,62129789829200),(1615,3121495),(1616,3468379737511575207961),(1617,14631469149),(1618,25502294123),(1619,210015244181535),(1620,111232612894837719207133231),(1621,8523364145386782736542),(1622,6174711881),(1623,3113037),(1624,140754602672223),(1625,1067481766225600674),(1627,77380144857964063808143528),(1628,1076489519061254295),(1629,210562785607712),(1630,1148554810352263352),(1633,131406606360739),(1635,13577704450542265024620),(1636,1144027566728003710),(1637,62129588101161),(1638,1080995317913796767),(1639,139653681234029),(1640,210015244501051),(1641,128657491050589),(1642,1585318752055590937),(1644,9408915964910835785879),(1645,62129588461609),(1646,1049443179064270998),(1648,131403384914083),(1649,139652607492189),(1650,116559172567189),(1651,128655075156022),(1652,9371900862527893078142),(1654,195719647174733),(1655,279798931323641768027426439172),(1656,8560293671679284551816),(1657,1148550411634155686),(1658,136354072559709),(1659,1396149973305188390),(1660,139652608213087),(1661,9408668240539762811033),(1662,1148548760756347070),(1663,981902380738797652),(1664,126458199302230),(1666,126458065084500),(1667,22817710157),(1668,102762347536947974538584068),(1670,4694622676902870769214268136135798204114452484),(1671,4685914377723351973892),(1672,69826236891198),(1673,228706942173243),(1674,12544740833309257072694),(1675,1153058409375260825),(1676,206724830806106),(1678,23623090193),(1680,1153058409308397769),(1682,60450460368278315520409607),(1683,11806997199738817937514),(1684,15121510078609214046209153087049875460),(1685,1153058408301519001),(1686,1153058408100192409),(1687,96721445086547316539195451),(1688,59377587773466),(1690,1396185707433091094),(1691,175929444253737),(1692,3137857),(1693,69824827342873),(1694,186923084324884),(1695,186923084324889),(1696,1544796800904036425),(1699,14094370921041806483550),(1700,968378385838825625),(1701,193520355352649),(1703,860287595661549730),(1704,9408897951063156121801),(1705,1153058409375523029),(1706,186923084324937),(1707,508965587872555076),(1708,3113045),(1709,3113005),(1711,991345),(1712,1085496718383702214),(1716,129758144225455),(1717,1657386792527847503),(1718,169330495340573),(1720,193520355418141),(1721,21475319839),(1725,1153058409308299417),(1726,12987016786332638355488),(1727,1153058409308414153),(1729,876585),(1730,1720568580225597519),(1731,25569280055),(1732,1720550988039307295),(1733,8855473093253559672903),(1734,136355146301539),(1736,210015244574767),(1737,1153058408234410137),(1738,59377789132826),(1739,1144046261109653599),(1741,382846104192229401),(1744,22817710109),(1746,1144050659156230239),(1747,1035945570563047519),(1748,1477227411921223688),(1749,6174498857),(1750,25569361961),(1751,7261682063566814304858785549402167),(1752,9445854489053589078169),(1754,186923151433747),(1756,884777),(1757,1153058408100200601),(1758,1121515618521759768),(1760,8855392020766370291824),(1761,1540282755445858323),(1763,117109263351848),(1765,1261042532360593416),(1766,1540300897656692758),(1767,8523571262),(1768,1540281106178695193),(1769,195719982325801),(1770,10331257661746351833110),(1771,46733405413401),(1772,169328750338073),(1773,6577422391),(1774,8560262138234816569415),(1775,172627486793754),(1776,19864559623),(1777,193520355352608),(1778,1558297154224087069),(1779,93696436884974090131488793),(1780,210565000028185),(1781,9372026982012110307454),(1782,991317),(1783,28253675570),(1784,12618617908535617110103),(1785,2892123),(1786,1121527164602867913),(1787,188026622558295),(1788,1540278906014588947),(1789,6308978768),(1790,17047396447),(1792,50583239540761),(1793,5704663065),(1794,940868584889192379772817162244),(1797,12987543739375549136988),(1798,10256777031044749778965),(1799,193520354959381),(1800,1540282755446284355),(1802,1116992771199557683),(1803,1715923141249335328),(1804,139651869827258),(1805,23690313820),(1807,126951526156315762056364036),(1808,4169459613248795631689),(1809,1148531167496429731),(1810,7140255004015704473460266058350661),(1812,22951944199),(1813,27716837426),(1815,3448867),(1816,62129588027433),(1818,855786744746107034),(1819,231454781825065),(1821,1441254145540964400),(1822,16108069021),(1823,9150666016837537218667),(1824,1715923141249425482),(1826,131952670515240),(1828,1481740908562669641),(1829,1085496718383702182),(1831,127242135901217813786836996),(1832,20669734931),(1833,9187518980837935972488),(1834,202317723713581),(1835,1396146124410445846),(1837,1148544913002586302),(1839,59380205125682),(1840,1153061707239121071),(1841,9408681751889541669027),(1843,1148521271623344298),(1844,631420149132809441467375648930),(1845,28253716516),(1847,139650460352638),(1849,28253716521),(1851,104466155413658),(1853,20871659570),(1854,1080992568865448047),(1855,8634040089182888378454),(1857,1121523865061089433),(1858,14094366432287129591914),(1859,3800470679781103681558),(1860,25502122029),(1862,1724175665335251888982071854546948),(1863,1724175665335251857456874462953476),(1864,1121515067961442473),(1865,508966137829752905),(1866,209463274078233),(1867,59379802570777),(1869,1153061708111863998),(1870,7969822187946138304648),(1871,62129655234601),(1873,1441214007125401641),(1875,25502064669),(1876,1333127614860410916),(1878,100066832859173),(1879,1751954682080706564),(1880,13208364209366475989071),(1881,20669980692),(1882,1042465502581863159756377604100),(1884,3416177),(1885,25300549661),(1888,66527702040617),(1889,8855491114252897206356),(1890,1144046262183968822),(1892,11363613230904304353316),(1893,1396185707164614694),(1894,1121515067961434281),(1895,14094708658021262049327),(1897,10331131546663133855766),(1898,10331131536767529058326),(1899,21475344413),(1901,1080966176425508956),(1904,954863182198333499),(1905,463921344858890290),(1906,22817710105),(1909,2793564),(1911,779216205366214819),(1912,115465181766875636000587867),(1913,1080963973643755579),(1914,66526292525078),(1916,1121514518205505689),(1918,27985240141),(1919,103371644043211582743494740),(1920,103371643980144688172294198),(1922,6174425108),(1923,1585314902892421152),(1924,1121523315305283753),(1926,1035920280856084539),(1927,175925820317728),(1930,1541626550355567458638367574507524),(1931,210564999995433),(1932,1441268439192338494),(1933,1720444882751512638),(1934,1144045709810909342),(1935,696345),(1936,2629724),(1937,1058450378587496602),(1939,696393),(1940,1121528812796190873),(1941,11806871062664293785684),(1942,62266837902638546922160274),(1943,103371644043195086847918174),(1945,1035930177400258623),(1946,116560715554874),(1948,6174466068),(1949,7896161310240097861691),(1950,927842140230459543),(1951,463924641648795689),(1952,1080990364607701016),(1953,9371909876323143286843),(1955,1531270607113969701),(1956,1891614110291845214),(1957,1040435979876753583),(1958,954873079749312593),(1959,1144050657008746559),(1960,4259929638372363518329334689455885696635027460),(1963,1058450378587398298),(1966,131955623329885),(1967,1035927978377003071),(1968,115461787800176897257627742),(1969,1117005968963780728),(1970,927846539149631651),(1972,2809948),(1973,172627486793770),(1975,23891632169),(1977,7584145455),(1978,1144030866068144254),(1980,59380205264946),(1981,59380205264955),(1982,196819494387719),(1983,1053942376886542399),(1984,1612358492499599401),(1985,1121523865060974745),(1986,13208364209366475874383),(1987,6174711833),(1988,927837192025522216),(1990,6912581673),(1991,13208440770560141221967),(1997,6912966715),(1998,1121523864993865881),(1999,13355938164705535516714),(2001,6912909371),(2002,1067457577842196636),(2004,6577365042),(2006,572004985593094169),(2009,72542928631195542101860402),(2010,616563962926336436769712840850),(2012,127558852665547),(2013,1044962120969011358),(2014,1121523313560445097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2227492 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86411f85710f35 0xac24b849b006e 0x34005800f08a2 0x205c3ed83908057) (w 0x2c007807d002e 0x5c1648673001a 0x34007800b00fa 0xcf47188054806f)) (q (w 0xec03e8017013a 0xa74007800d0016 0x1fa427880368433 0x332c3ca40378056) (w 0xcf410c80551872 0xec03e8017013a 0x866006800f0016 0xde10c80371991))) (q (q (w 0xac01b8fb50f2d 0x34005800f0752 0x1e84435851e806f 0x22dc27384790f1a) (w 0x111401587e90002 0x1f400b80370846 0x866006800b001e 0x108c10c82cd1991)) (q (w 0x3c03e8017006e 0xac3f4800d0016 0x86603e8362806f 0x2c9410c856f0071) (w 0x2c006800f006e 0x21643bf87e68073 0xdc59284a3093a 0xac3f488b709ce)))) (q (q (q (w 0x3c006800b10d6 0xf1a015c0390002 0x20241ad87db0232 0x3e242948c8d18fe) (w 0xac202857b16d2 0x5c01d803510d6 0x34005800f00fa 0x445b8037164a)) (q (w 0xac20240178072 0x2c9400b84230ade 0x2c01d8035006e 0x5e03e800d001e) (w 0xae6e684fb1851 0x13f406d809902d9 0xd609081870612 0xde00b86471ec5))) (q (q (w 0x27419e852b00a9 0x34007800b0076 0x13c427585508073 0x19dc58f87e48077) (w 0x2c002809d155a 0x1fbc4f9800f001a 0x3c006800b0076 0x15612782148077)) (q (w 0x108a01bc03b006d 0x943a780390a52 0x3400586470fe2 0x332400b8f63001e) (w 0x96c14d400b806e 0xf541ab8562801b 0x23745c28906801f 0xde1b688d2804b))))) (q (q (q (q (w 0x1a2201cc0890669 0xee4d88687086e 0x2d0203ec9cf1271 0x2a04cc2b10eee) (w 0x315c454409d865e 0x36e44c889d118a 0x46647982db120d 0x5b622284c71859)) (q (w 0x19da0c3c5710fa5 0x21b210cc67304e6 0x8fe0178031162a 0x96e287850d0015) (w 0x2a139c74b1001 0xac6196832f175e 0x2402164c4c71451 0x324a17cc913054a))) (q (q (w 0x237c27383098326 0x30aa19ac94f128a 0x235c47686691652 0x15b40fb434f893e) (w 0xd8e000893e86af 0xe4630085ff0015 0xf1e0f6856d1c95 0x32321eac4cb15b9)) (q (w 0x16642af442395b6 0x20c040800a89fb 0x17544b1407f80fe 0x118422f807e8103) (w 0x100c57c84fc8107 0x238c2ea88dc88bf 0xe541b983c488c3 0x71402a8eee86e7)))) (q (q (q (w 0x95c042827880ab 0x9e67208c8c838b 0x8e417a43c5898e 0x144e5408d3c89fb) (w 0x97477f455198e2 0x381212ec78d0f02 0x13ac5e7459189ee 0x16ae5ff89648b33)) (q (w 0x1a24386850f0015 0xca400545b394de 0x29bc2d985b58656 0x16ee14e8ee28b73) (w 0x1daa2f4c6f318b9 0x1b2c28f81250822 0x184e5b9892a8c03 0x65c04383a70809))) (q (q (w 0x15ec0a88bc10026 0x11e20a8c4a3008e 0x13144a941979a82 0x18761918f22874f) (w 0x1a1c62681810015 0x116c03f46298d0a 0x100c1f4462d88ba 0x1164201c59d0b46)) (q (w 0x10c42d0462f88b6 0x39ec67b46598b3a 0xd944cb4671854a 0x21c01c43659636) (w 0x17747c286248073 0xb6c348865c810f 0x17ec005467b8ae6 0x15d434845f98bf2)))))) (q (q (q (q (q (w 0x2daa2fdc6610cbe 0x338c6468683978a 0x9040f0469b92a6 0x2c04181820f038e) (w 0x7fc0d98e4f0e86 0x20a453d41c78326 0xa240e583870682 0x394c10d821712b6)) (q (w 0x232444a885b038e 0x24bc30f819305b6 0xb6c3308acf17ce 0x135c26a84650aee) (w 0x2c1c5948340838f 0xf1c56b89610512 0x1b14389820883c3 0x3c1c3658e8904ce))) (q (q (w 0x1e844038b010682 0xe1c0e38d0d0e86 0x2b3c0c981e112b6 0xb6c497804b0cc2) (w 0x232444a885b17ce 0x187c07e81ff08ca 0x15b41ce41c78aee 0x15c47ce41e183da)) (q (w 0x90621b82c0842f 0x147a1cec2990c71 0x23520c4c5210312 0x6942ab4037806e) (w 0x23ca0d2c5350e9e 0xdb46ab46a18b5a 0x23a447588ef11e6 0x3b417046a391ea)))) (q (q (q (w 0x19842488cd91812 0x15bc1cd86910cfa 0x1e22076c4971afe 0x1a96624871d1bde) (w 0x23b2357c1810d0d 0x18144da46bb9626 0x2152302c00b0582 0x245c48a890f09ce)) (q (w 0x286447646bf9226 0x24ca365c8f311d2 0x249447788d91b36 0x173e26285ce8def) (w 0x104c46b805b1201 0x1bf658b88da80b7 0x24d237bc6f71205 0x1c3648888eb162e))) (q (q (w 0x262a387c4eb1265 0x1df44f98aab1696 0x2ba239dc4c516e6 0x1bc239ec387182e) (w 0x10cc5aa4749853e 0x604160803b0d66 0x1ace74d86071842 0x23420cdc3d70335)) (q (w 0x1d5e48a89111a7e 0x1da646d8d3f1295 0x1dae46e8d3f1299 0x1da42628a9b17fd) (w 0x252c4ab8935124e 0xe9c49e476991b6 0x1dae3b58936874f 0x18b42b8807b137d))))) (q (q (q (q (w 0x7c4449816c80f7 0x1bdc6248ec31f66 0x174422c807b08a2 0x2e5c2dc8685184e) (w 0x1ec170865f090a 0x1ee3168a6f1c46 0x7c632984870abd 0x1d5c12687590af1)) (q (w 0x19a440387810e3a 0x3d424844878dee 0x121c30b832b0742 0x1a04346845d0c5a) (w 0x7c422c84511946 0x2d520f8c07b0cfe 0x7c22bcce230742 0x1ec33f8579181a))) (q (q (w 0x4ac17b407b8c5a 0x6cc128806b142a 0xfb42e48215081a 0x2bc464489c50536) (w 0x1541bb848b15ee 0x15c44df81e70e36 0x113c025845b0c5a 0x1374651868d1cb6)) (q (w 0x1ec2d9845108b2 0x1f6c5ba861280ab 0x199440388090f02 0x174435188931d86) (w 0x4ae651868b1912 0x122c287867d13d1 0x4aa0f8c45d08b6 0x154346845108b2)))) (q (q (q (w 0x1ec2d98e5b03e2 0x3cc0f1849080ab 0x1ee22d83a5109a 0x4ae32b82cb0921) (w 0x2c0c6ea8cdb1da9 0x1da433488070dc6 0x4ac16880d303c7 0x79403d860d086a)) (q (w 0x1164651868b0c5a 0x1a24346845100aa 0x1834307800a80f7 0x34c16d81e30257) (w 0x1ec16b82cf16fa 0x1a24345868d1946 0x1ee02a845108b2 0x143c286848d1e59))) (q (q (w 0x1ee22e845b00f6 0x78e31682350c5d 0x1dfc46f89db11b9 0x16a40b641f1879e) (w 0x248449b893300fa 0x328c0f181f11272 0x1da428784e50cfa 0x7c6228805508b2)) (q (w 0x197c670821105c1 0x2ccc0f886870cb6 0x18b4242850f0016 0x328c59f41f180f6) (w 0x1a343078ce10366 0x1c745dc8d148423 0x85633488070f02 0x6cc0d88239090d))))))) (q (q (q (q (q (q (w 0x7ee0fd8ca3042a 0xa6c2d0806907d1 0x6ac0d7821b001a 0x84430c81fb038a) (w 0x1a3402586570ca6 0x34540678ed2801b 0x201c3c086e30e52 0x12f46668f570cd2)) (q (w 0x3424880d301ea 0x1a24345868d1946 0x116c31683a503e2 0x154228845908ba) (w 0x14c463b400d80f6 0x1a63b487810ed6 0x3452067cca317d1 0x328c067878100d2))) (q (q (w 0x14343448c410d1a 0x114422c807b001a 0x31c01b400d80aa 0x3c6402ac46b08d2) (w 0x1e04334880d0d5a 0x340678ca30606 0x2b7a006c45908a2 0x34dc46640698a1a)) (q (w 0x2812067cb0100f7 0x328c77540f5853a 0x238a0d5cca300aa 0x1c3c5e541c59f0e) (w 0x328c0d588d5127a 0x6ae006845108b2 0x328c0f8c5130cd1 0x25e41b0880683f7)))) (q (q (q (w 0x60e14e81828423 0x114422e82dd0769 0x2b0c02642158936 0x6ac31682dd042a) (w 0x169c1f98c04842b 0x2f845bc421b8526 0xcac00542358a4a 0x1a24536800904a3)) (q (w 0xa6e16f834c8013 0x3c221bbc39f0abd 0x37044b243a585b6 0x40848f74876b) (w 0x23547bd88d0879f 0x3c7c7a1891087db 0x3a1429585ad07da 0x424115880113e6))) (q (q (w 0x42622c83cf0002 0x1202115c6910699 0x207c01384590ae2 0x426013810905be) (w 0x12841e7c2df1e11 0xfce229810887db 0x354a206c4c91201 0x12847c144358d22)) (q (w 0x116e2288942889f 0x160222ec49d0bf5 0x13b46f2448187e6 0x1c2c36280570486) (w 0x352202bc7530eaa 0x34fc49c4485864e 0x121e251849d11be 0x255c245c5291599))))) (q (q (q (q (w 0x242419a829d1aa2 0x131c2bd82df05b6 0x15ec3308001129e 0x32344038781090e) (w 0x12f6000894f1256 0x3a42264cc771211 0x32344038781090e 0x121e000894f1256)) (q (w 0x3abc0dd82430b2d 0xa540cd87130e16 0xd04587830f061a 0x2ee406180bb0676) (w 0x24245ef81931196 0x121c16f82db11be 0x1f2435684bd12ba 0x201c404880d0e3a))) (q (q (w 0x44a784c7191a 0x2304446885303fe 0x121e2628a068487 0x18b2180c1810601) (w 0x12f616e80ef1576 0x253c26ec4c51959 0x24ac228893908b2 0x15bc0768a6a8a27)) (q (w 0x144e10b851301db 0x16ce0e089b30289 0x214c16f85c991ea 0xa744b288c1111a) (w 0x2afa2fdc90916de 0x2dcc23482430a76 0x204447a83ed1272 0x201c38e8781053e)))) (q (q (q (w 0x253c263891b0cd2 0x1e0430942438002 0x33f42af453b900e 0xb440758c09000a) (w 0x1603c832703ea 0x134e49c84d3129d 0x184e3c088070155 0xd6c7128bc11699)) (q (w 0x61421d861308d2 0x148428f80d306fa 0x1e2c3cf8c5d06a2 0x2514273893909a6) (w 0xd46289894f098e 0x23d4269c29d17b5 0xd4448484c707da 0x226c6d64351929e))) (q (q (w 0x23d4176842f0cd2 0x15640f682d10d16 0xb7403c8327000a 0x144c263824306a2) (w 0x19a2002c001129e 0x298c5b642438a76 0x144b28945154e 0x24e46d8892b06da)) (q (w 0xd4628989091b76 0x24245b7829d0b91 0x214c44688c112ca 0x142fd83508a27) (w 0x34b46d888ba86a3 0x1a421a8c35105ba 0x652002c351000a 0x44c0888c79019a)))))) (q (q (q (q (q (w 0x2c5c4ab40cd85a2 0x23d448d800506a3 0x4fc1a2898e8a77 0x25122e4c4b30962) (w 0x13ac2738965090a 0x374c15b85c10b92 0x1c747398a610e96 0x200415082a30f5e)) (q (w 0x131c3348beb100e 0x704460888d10a6 0x422e8026890b 0x144ab8485129e) (w 0x121616e853b11ea 0x16ca29dce8f056d 0x121428945b3853a 0x12d61e984b48a27))) (q (q (w 0x23d424284d31211 0x144c000894f098e 0x4263894e890b 0x17ee00086908a27) (w 0x81a242ca7f0909 0x131c2cc461983aa 0x195e25086608b33 0x144c4a78f6908f1)) (q (w 0x24ac00289570002 0x1a4469646a3890a 0x11444a246a38d46 0x2fa2351c6a30def) (w 0x255c29486a30992 0x343c4b244c9800a 0x214c29484c90a26 0x144ab88c1111a)))) (q (q (q (w 0x253a264c6a31212 0x13457d45138002 0x90a351c0ef05ba 0x253c49c84cb090a) (w 0x90e00284c9004e 0x11dc27385131b2d 0x2c3048212890b 0x311c46a42138c16)) (q (w 0x34bc48744c99266 0x25043ff89128a27 0x311c4a746099202 0x182e48d88df1de6) (w 0x234a304c6091289 0x3c0423f8ae901ba 0x131c2f3471b9e5e 0x249446988fd0eab))) (q (q (w 0x1dae6368b3a8ed3 0x5e12d8bd7002d 0x3e648180f90cd9 0x2daa3b6c24311bd) (w 0x90c19a4771898e 0x150626285408ee7 0x1244287850d03c5 0x1ee03d88de8a1b)) (q (w 0x1dde1cb84990921 0x4ea07bc01101ed 0x4c09d40118022 0x2d605a807e8027) (w 0x1fa09dc45700fd 0x2dc03f40b18162 0x4de09b807e816f 0x1fa078c0f100fd))))) (q (q (q (q (w 0x115409d407f8262 0x4ee303859a8263 0xe4a03fc07f0975 0x14c4271439388b2) (w 0x12ee1528de688af 0x2742140c4810501 0xb8c0f5448182f6 0x138e29487b683d7)) (q (w 0x1c6a043c529010d 0x28b4684471b88ee 0x1c9614e87248ef7 0x16a3bec5871371) (w 0x12f4351405b8cde 0x172600e85c88d47 0x4c228bcf7d0a2d 0x107c49a478383e6))) (q (q (w 0xc5c1114787924e 0xa9434e8b1b0d92 0x17642eb85368447 0xd9218bc5950b2e) (w 0x27342a285430376 0x165622889128a6f 0x1e462f183130ce9 0x312a3cacefd1ea1)) (q (w 0x139c48f89130d1a 0x1dbc377479789d6 0x147c0928411088e 0x12c4051813f0a82) (w 0xdbc48787970966 0x1e9469e846906da 0x200440587810e96 0x2444265861f100e)))) (q (q (q (w 0x1dbe108891a8823 0x354a3cbc1ed05ad 0x13ac489891f0d1a 0x23440c9852109ce) (w 0x131c5b9891107da 0x15c440587a50f02 0x201c5258647123a 0x31240e58eca8f37)) (q (w 0x247c1e38e4b11f6 0x1ed62b8800107e6 0x1ca43da879b1229 0x201c5258647123a) (w 0x1fb45fe479b921e 0xfb448f88d10002 0x23ec624809f1d96 0x157c53a81cb06fa))) (q (q (w 0x111464e85d115ee 0x1ca42b8879b1236 0x247440587a50ec2 0x199c4038a4b0c8e) (w 0x11e42ca409f921e 0x243c60f8911122a 0x25e440387af0f1a 0x25ca3dac9171236)) (q (w 0xc3c58280870a6e 0x39445f388fb1892 0x21c446887571602 0x29fc1578837114a) (w 0x2e743ed86ad0f6a 0x239c3d787810e3a 0x3dcc4038809101a 0x246c4ba89790422)))))))) (q (q (q (q (q (q (q (w 0x12842884757922e 0x1ed616f8001004e 0x1a3432e47b78eae 0x243a3e3c57705be) (w 0x13ac7948bb30e76 0x245416f87c7123e 0x244239dc7b70f6a 0x1edc2bb873b0cae)) (q (w 0x10443ab473b85be 0x245448884cb0cd2 0x1ed62288411804e 0x247c20982c71929) (w 0xb1e48b88fb03aa 0x29843a585c9056d 0x170415182a10e3a 0x36e45f588071002))) (q (q (w 0x229443889f70cd2 0x14423dbc1ff098e 0x1f2e47387c785b6 0x18ac35b82190d8d) (w 0x13c4403881518c6 0x1f3e22984108c57 0x3e343e787b71229 0x244c48f891709e2)) (q (w 0x387a3dbc7cb0f6a 0x356c27888150086 0x17c45458043900e 0x13c41c383bf070a) (w 0x21c43db849d121e 0x10442948837114a 0x1ed44898917123e 0x244c2788f490f6f)))) (q (q (q (w 0x1cda3e5c91f0f6a 0x1e345ce84831c22 0x22941c383850f96 0x23ec48b8529106e) (w 0x244c48f84f10f6e 0xb8c46847378f6a 0x142647d89130a12 0x38c07087e114f5)) (q (w 0x2e747c082c7039a 0x13c441b88a50e52 0x23ec0ea8913123e 0x142447387cb122e) (w 0x247c2088737121e 0x263a0e6c7b70f6a 0x29646e98a031ca2 0x1eb4504816f0f5a))) (q (q (w 0x43ab416f8a52 0x1dbc47342c7839a 0x139c5c184788a13 0x23440c985950e6f) (w 0x10445d6890f122e 0x448a8509098e 0x134c47d4757839a 0x131c3ab8d2d0edf)) (q (w 0x245420885090d1a 0x1d5e47381cd0002 0x2eb42bb8d530d7d 0x104447d82c70d1a) (w 0xb1e3ab81cd0002 0x2ffa35fc68d1561 0x23442638a31178a 0x243c35f891b0e76))))) (q (q (q (q (w 0x24543ab82c717ce 0x73620881cd0002 0x1b1a163c4c70e6d 0x199c19d84950626) (w 0x125624d86a28823 0x2452351c4651e69 0x2444263873b88a6 0x5f407b46a38d46)) (q (w 0x239c351876e8eaf 0x239a3b7c1cd07da 0x188428447b58422 0x7341f6876f05ba) (w 0x24642d684728a13 0x84448d85691c96 0x19a2239c6a3039a 0x1ede406876f8d46))) (q (q (w 0xc54258819b150d 0xa2c1478b0109d6 0x21c43468e3b123e 0x7342a68837114a) (w 0x246c28488d10d46 0x393c487419b8e96 0x201c400819b1a42 0x1ab4754876f1406)) (q (w 0x72c3db87090e46 0x20dc452887108e6 0x142447388d1039a 0x25d20cdc73b13ee) (w 0x165204fc09f0f36 0x104c00089150bce 0x2c0404f8be711f6 0x734334880d0d5a)))) (q (q (q (w 0x66c28488d10d46 0x24443518f86813f 0xa3e468819b813e 0x2db43c088070edd) (w 0x243c04f891106da 0x11cc251828e88e7 0x15a474188fa851f 0x239a239c28f039a)) (q (w 0xa3c35184d3079e 0x7340cd88d108e6 0x1f0c3c08b6c8337 0x25e45ec8beb100e) (w 0x1a8c452887112ea 0x66c48d809f1222 0xbec3da409f853a 0x73447d819b1236))) (q (q (w 0x2e5c359409f813e 0xa3e16e881e839b 0xd4a1e7c53f1d91 0x17bc4f543538a02) (w 0x2a4c2f78eb088e7 0xf040e1854a8a03 0x31c44a643c18d72 0x5dc0094509926e)) (q (w 0x5dc00840b38166 0x13ac4a840b38166 0x292c4f9864b0cee 0x18d20bbc8071002) (w 0x237229fc56b0892 0x16b4494454b8b5a 0x1a8e2d689368b2b 0x9c20484cb0f61)))))) (q (q (q (q (q (w 0x1cee2d689428d67 0x1dbe2d685c30f4d 0x16b42e1884f145d 0x187c3b7816718ce) (w 0x86433b8a4b1126 0x192c3f789f30ce6 0x1fbc26b8a3302cf 0xfec3fc87a51a3a)) (q (w 0x59a3cdc4f10c96 0x31946a5879b1b0a 0x292c4f987a51a3a 0x13c432587ef0ff2) (w 0x1e6e4b4862c82cf 0xe84079842b01e1 0x279404f40f1873e 0x40578109073f))) (q (q (w 0x1e9e5d08ab48857 0x18d41978429021d 0x31842fe8c271456 0x224a087c5690d1a) (w 0x114435147b19e52 0x1ec42a587590f6b 0x131c1f984088f63 0x1ff23dbc4f114aa)) (q (w 0x72c1448ce705fe 0x17f46798637031a 0x1b442588c430b12 0x131c44985a509ce) (w 0x27b4400874b100e 0x1ec439d80010812 0x1a342bb829f05ce 0x162600084091126)))) (q (q (q (w 0x1ec420484510211 0x162466787b70e76 0x1ec62d689548b13 0x1ede2c4800113c9) (w 0x1edc20484c717b5 0x16262c486a1053e 0x7a40d383bb0c71 0x5f4005839104ee)) (q (w 0x2ec42b58c690496 0xb044eb417d83da 0xa5c31b8c370d1e 0x2ec42b5800b0722) (w 0x69e0be82db03da 0x26720c6c18d1125 0x140c3cb876f01a6 0x19d433983030626))) (q (q (w 0x1fe41fd89f314a2 0x152c3288a290fde 0x5f416d89dd05b2 0x17442d281a702b2) (w 0x224c0c685fd199e 0x5f41c7873a82fb 0xe6c5a9862c82fb 0x69e449856b031b)) (q (w 0x7a651484c70811 0x10244ee845d0855 0x13c4609802b0c96 0xb2c069873b199e) (w 0x157c2b185d10bfa 0xae0d388930ad6 0x3bd214bc4f1199d 0x114c05742cb81a6))))) (q (q (q (q (w 0x131c7b4847c871f 0x27c1c7840909ce 0x2774069873b0b12 0x1cec015837d0596) (w 0x3c7c351402b834e 0x131c7b4847a8597 0xeec22984088777 0x2eb466784f108bb)) (q (w 0x69c39d88930596 0x333c278847a8597 0x2aac01484090002 0x140e4ee86510fde) (w 0x69c39d854b0596 0x140a165c37d0b2a 0xb2c0d3873b051e 0x1592165c59506fa))) (q (q (w 0x1dba056c391015a 0x1fa281c3390516 0x224c2b58b53064a 0x66e2c4819a80ff) (w 0x204448c45639126 0x192c3f88a590b5a 0x158c4ee817d0d42 0x1854005407f80fe)) (q (w 0x15ac165807f0722 0x295a03fc8930b2a 0x27740d3873b0ba2 0x15ac2af85fd199e) (w 0xdca165c893072a 0x1a8c292849d0876 0xb742a58d590326 0xc9451187a505a2)))) (q (q (q (w 0x2c2404f88131032 0x333c16584f113ca 0x157c7dd85d10bfa 0x224c2b5807f072a) (w 0xac0d3873b02fa 0x1274351402b8b2a 0x152c0248f1f079a 0xe640be856b051e)) (q (w 0x224c01585950892 0x5f6337868e80ff 0x40d3c9ed0811 0x1fc4511817d199e) (w 0x14fc03f89dd0c96 0x16942ca802b0bfe 0x295c4ee402b9126 0x224c2fe8ccf0ba2))) (q (q (w 0x5f61c9840880ff 0x204c5118669098e 0x174401583a91612 0x1fc2b485fd199e) (w 0x12f40d5407f9126 0x1fc39d802b0752 0xdce22c84088597 0x1fc39d8a29098e)) (q (w 0x1dba03fc2cb13ba 0x7b42b242cb8432 0x288c0d343918ada 0x333c3f88001034f) (w 0x2d5431643938c92 0x36243b7444980fe 0x1ab43348a4307f6 0x1fec75d8a2313e6))))))) (q (q (q (q (q (q (w 0x14fe32487f10fde 0x224c29f856913b9 0xcb466785610a7f 0xc0c03f826103ea) (w 0x158e03f856083eb 0x7b4225819b0d1d 0xac1d488930ac6 0x2c197832500fe)) (q (w 0x158e22483a103ea 0x19241458a770ff5 0x15b44ee86a10a7e 0xcbc66785630ad2) (w 0x224c18181f50016 0x140a0fac4490742 0x288c3348ebb07f6 0x5643fd86ad0fe2))) (q (q (w 0x19243f789f31486 0x3cc16b81ed0d42 0x1d02145c9dd03ea 0x152c5808459034e) (w 0x1dba0d3c28b097a 0xfd40b0828b8286 0xecc5218677020a 0x1fe43b189f314a2)) (q (w 0x192408187f70fde 0x152c4ee86a1007e 0x3c407785690ada 0x2c16b826101a6) (w 0xac44981a70046 0x7d422483a106fa 0xfd4367828a82c3 0x29441d981051b96)))) (q (q (q (w 0x1fbc3fc876313e6 0xfc32481030fee 0x15b42a589dd0d42 0x34c07880ef0ad2) (w 0x8c00582d704c2 0xe841be802b1126 0x8e0b081f50892 0x3cc078ca4d0c59)) (q (w 0x20e2011c1f50046 0x333c34582b9091e 0x8e03f81f50046 0x1024079c2c913b9) (w 0x224c2d2810f0002 0x13c41dd817c8207 0x333c01583a906fa 0x15a4011873b0206))) (q (q (w 0x15a403f855f1126 0x59c4ee407f9126 0x40c667802b00fe 0xb2a011c0230e76) (w 0x31946c285c1194e 0x1fe452589f30f4a 0xae27584c70fde 0x1cea03fc00103d1)) (q (w 0x333c553802b06e6 0x193c3f789f300fe 0x18a2015c02319ce 0x1fe34680090852) (w 0x169434686350336 0x224c01589dd0ad2 0x5862508a5e8207 0x10240b3c4711001))))) (q (q (q (q (w 0x333c351842b1ab2 0x27740118ce70206 0x37f433b417d8056 0xfb43508f170337) (w 0x333c0118f7f19ce 0xac4ee817d0206 0x19841f982e0834f 0x152c171873b0926)) (q (w 0x333c0118ce7034e 0x27742b4817d0206 0x27e20bec8930056 0x5f420484c717a2) (w 0x8c6738103199e 0x1a8c1f6854a8207 0x3c5c05589cb0d42 0xc4433a88131446))) (q (q (w 0x333c2e8802b13ba 0x339c44981030bfa 0x19d20bec4090046 0x17f466785d11efe) (w 0x69e01188930206 0x333c0118f1719cd 0x1a8444981030bfa 0xac4ee817d07e6)) (q (w 0xae3d88023834e 0x1cf2045c1c10115 0x40e011802b1886 0x5f6449868d052d) (w 0x155c3e087090a15 0x1a8401583871886 0xdb45e641a78046 0x69c2a58d2d0d46)))) (q (q (q (w 0x1ee43d6810302fa 0xac1c38c430aae 0x1acc35141038046 0x69e01186a11886) (w 0x333c1c284170085 0x69c696868d02fa 0x2acc44985ad117a 0x74c01880231886)) (q (w 0x69e350802b0206 0x18ec346862b199d 0x296c144843b0ba2 0x1d7c3dc820b0766) (w 0x22f4727816f0e02 0x16942d685c30382 0x310c55985c11126 0xfc01583870046))) (q (q (w 0xc40e781a70a96 0x40e01586a10206 0xc9c2048cb10775 0xe1c44980010d1a) (w 0x5be2c4809f0056 0x13c41f983bb0811 0xac1c3816f199e 0x139c26041038206)) (q (w 0xac1c383bb09e2 0x45538cce82df 0x2cb41f986a0834f 0x10240d38815173a) (w 0xe1c0818ce702de 0x40e01580231886 0x8520b7c4cb03e1 0x40c39d81a78752)))))) (q (q (q (q (q (w 0x70479486a0839f 0x339c62188931322 0x8c081873b039e 0x73c1b687b4839f) (w 0x5a0e7c1030e76 0x5e346843900d2 0x27b20e9cb5d0cd1 0x73c0d541e9900e)) (q (w 0x40e1d481030e76 0x154a0d5c3151b11 0x3ca0e7c55704e2 0x3ce00084090206) (w 0x17040f8cc630edd 0x26a423987f11446 0x36440118c430fee 0x3cc66787ef13e6))) (q (q (w 0x1fbc4f985050056 0x333c08189dd0c8e 0x2c408840f381e6 0x14140f840b1816a) (w 0x1fc451185c100b2 0x191c3f789f31b22 0x18ea05ac3930056 0x10220f8c3410512)) (q (w 0x8c23280270a0e 0x293a0fac0b513ba 0x224c0798595093a 0x1172105c0b513ba) (w 0x1240be83cd06fa 0x2f9c2ba849d01fa 0x333c39d82e319ce 0x7d43518bad0416)))) (q (q (q (w 0x277444980f30b2a 0x1adc2084215816a 0x27cc35685011406 0x70438e8b9d1446) (w 0x1e843cf879d0f52 0xde42928889117a 0x2f9c35082150876 0x1cec0be82e319ce)) (q (w 0x8c6218ab30b82 0x16545d68ccf0056 0x1a8c105819301e6 0x2d44ee889303ea) (w 0xae0fa86a308a2 0x224a0bec38f013d 0x1654015854b080e 0x7d605a89dd01e6))) (q (q (w 0x224c2ba8e8319cd 0x152c07985950946 0x343c05a89dd0056 0x22f44448c431566) (w 0x7d466780230b5a 0x3ce6dc88e88057 0x23c447c84510d95 0x199c4038b9d1b72)) (q (w 0x2ecc34685770056 0xb7469686210cc2 0x36e447241f58942 0x128401581410417) (w 0x3ca4105421583ea 0x24342f283bf1202 0x188448282150d1a 0x23f4483852b0056))))) (q (q (q (q (w 0xb7c105421583ea 0x7d401582150417 0x8541058bb2842b 0xbaa105c02b03ea) (w 0x1a5429b83451bb2 0x1c4c38a82670e16 0x6ec58082090682 0x1f2435685431ca2)) (q (w 0x20343d7871d1cd6 0x25bc33388071012 0x1a22104c52b0326 0x946301821584a2) (w 0x131c1e2858b1599 0x2c18c8a4c84c3 0x27bc11c82591eca 0x29d2133c4b70262))) (q (q (w 0x1f4c04f42718ae2 0x24843ac88d28513 0x1d64466428b924a 0x236a14bc8ef11d6) (w 0xb2e4a589350eb2 0x50c11485bd15c5 0x3c3c17486670566 0x1d0439a88070e32)) (q (w 0x1b4456481db03b2 0x50e57786710e9e 0x25044a185ad0d75 0x8a62ef86c283b3) (w 0xbae4b2821111f1 0x34f21b9c21111e5 0x1e0451b88970f86 0x23ac47788070f5e)))) (q (q (q (w 0x336c652889d10d2 0x1db21bcc3730b52 0x96a1c9c94f1a7e 0xefe34286870652) (w 0x1bda1e6c57314e9 0x24e439489090976 0x1f4c5b0814505b6 0x22343b689650616)) (q (w 0xfd604f88c110a6 0x182c26382db1db5 0xfd40008243129e 0xfee2fa859c87eb) (w 0x101e24984591945 0x24ba208c9c707b9 0x288c518442b8b56 0x10bc2d144498f3e))) (q (q (w 0x8e47b287771986 0x11760778d4914e6 0x212c4828f5f0b65 0x323a238c8851172) (w 0x37ac2298ce30382 0x14ac2b7857111f2 0x25844b288a312b6 0x201c3d78f6e88e7)) (q (w 0x23c4000894b1462 0x39f42bd85d312b6 0x304451844bb8ade 0x25544798001129a) (w 0x39f42bd84bb12c2 0x36e225dc8930ade 0x12ec2bd88f51126 0x223444982088977))))))))) (q (q (q (q (q (q (q (q (w 0x1db44ae88c110a6 0x8240ff85808413 0x174c49442098976 0x11444a044c1924e) (w 0x131c40587a516d6 0x310c4a58787191a 0x116a280c4c11126 0x201c03e878d08f2)) (q (w 0x174c4a68c8d083e 0x310c44984c10a02 0x82625d82090502 0x186a140c8a312b5) (w 0x1406518845b888a 0x1e9429084850ded 0x323426389391016 0x253c0c9852b090e))) (q (q (w 0x2fea243c76d1256 0x86c07945038ed6 0x1e945b58dc68a0f 0x14ac20f880b11d6) (w 0x23bc47484c7191a 0x12ec243841f8a0e 0x121e10488930ae2 0x24a447985011299)) (q (w 0x15c425d848712ba 0x24da243c2091126 0x14064ae8c3108a6 0x24a428084530f31) (w 0x2a5a25dc4870976 0x121c00088931b2e 0x140625d85d508ee 0x121c280838f1235)))) (q (q (q (w 0x3d72280c4bb0baa 0x2694404866508a2 0x175428089451126 0x175447a8f6f0976) (w 0x11cc10484bb0ae2 0x3742104c4870002 0x253c4a289091726 0x1f449a44738eda)) (q (w 0x253c2ea894c80fb 0x250c1718118890f 0x3c7c1418d530cba 0x1a442ea820903fe) (w 0x4662ea83730cde 0x118225dc7991861 0x4e208cc66f0232 0x4642ea84a30976))) (q (q (w 0x13ec4cf446188ca 0xfcc28484871002 0x250c23083a51126 0x118623285d51cfa) (w 0x4e424384cb1861 0x17442308df508b2 0x4e62ea83731cfa 0x4e414183ed06e5)) (q (w 0x46673e85d50232 0x4e6104866f1785 0x1a441c783f50cb9 0x82409c8493066a) (w 0x4e608c82430cde 0x246c057816f090d 0x2304429888d16c2 0xa0c08c876d018e))))) (q (q (q (q (w 0x37a45a540c78272 0x4e65c0876c8233 0x5be18187a504dd 0x1db40c982bb0cd1) (w 0x1744000894f098e 0x148a137c0c712ca 0xc0c311868b09ca 0x17440c9833b0682)) (q (w 0x202c40687a50d5a 0x131c15dc6690507 0xe8417e433584de 0x824316855f0ac2) (w 0x1f217ec5d1134e 0x1f60008ca31862 0xfd63348ca519a5 0x334c26385d31295))) (q (q (w 0x419a894a88c3 0x174c46d80c70502 0x844137433584de 0x1f225dc8f1090f) (w 0x9bc14082090cae 0x29fc2604501818e 0x9bc25d82df0a02 0xa0219ac955066a)) (q (w 0x1f6063826f00fa 0xde403e8a7f1251 0x11842e982bb11ba 0x31c13782810002) (w 0x195c16f837280fb 0x82415d88dd00fa 0x31c140800108c2 0x1f619a826f0ba6)))) (q (q (q (w 0x23740008cd30575 0xa0613780c712c2 0x334c17e82ff0331 0xa0425e82df11e6) (w 0x9bc06389610002 0x116c47e428180fa 0x27c18288e50cce 0xbf617e807c8577)) (q (w 0x1cc4111835d07f9 0x56c091811d1092 0x2024400858f044a 0x2ddc6ca81d309de) (w 0x23942638445194a 0x227443488ef11d2 0x27c15d84cd105e 0x37d425e85d705fa))) (q (q (w 0x416f85d100fa 0xbac140826f0b52 0x2e1a111c2df018e 0x10aa112c3b30e0e) (w 0x354c4fd8bfb178a 0x31c47186911afe 0xa0403e820904de 0x3d3474b42818446)) (q (w 0xaee4b8805511aa 0x88c1408df50019 0x37aa006c07d0ba2 0x125c50e8223818e) (w 0xa0600682090cc2 0x9bc4498ca30575 0x198424b82810002 0x8240068a1d148a)))))) (q (q (q (q (q (w 0x252467c8234801b 0x9c448683f3046b 0x17441f688e30326 0x34137844500fa) (w 0x88e11180c7125e 0x88c47c821b12c1 0x86e13780c7125e 0x892111c2dd0cad)) (q (w 0x157c2b0837d0396 0x1f410485d1007e 0x107a01fc26f088a 0x401f88f30b4e) (w 0x9bc2e8807d04e2 0x16a408087a2807f 0x233446b88d90ee2 0x9bc222803f11ba))) (q (q (w 0x88c1388001001a 0x1744104807d0436 0x131c70d8520807f 0x24940c984e70b52) (w 0xfc49488d31246 0x3413782090446 0x4b201fc21b0002 0x11ac2598d710146)) (q (w 0x1ebc3c0874b0f4a 0x280440388011016 0x248c474892509ce 0x24a443a88a91242) (w 0xa4c2d485028203 0x23bc3418a00825b 0x328c09688eb11da 0x4b46188936825b)))) (q (q (q (w 0x41378ca30202 0x3401f82710436 0x236201fc5d100fa 0x235a080cc3f16a2) (w 0x30d45ff88ed07da 0x202440587db0f4a 0x127c22285a917f6 0xfd2096c9431246)) (q (w 0xfb44778c3518da 0x25342d48925088a 0x23642d48bf8844b 0x137c4238881129a) (w 0x202c3d287711446 0x31c3b483f50002 0x9bc10d803f0002 0xaee2248b6a8503))) (q (q (w 0x89427f42fd898e 0x86c000828105fa 0x11ea112c26f00fa 0xaa4153878d0da6) (w 0x323413083c5100e 0x24942d4828189ce 0x894494883b11fa 0x86c01f80010a9a)) (q (w 0x37e201fc26f00fa 0x2c342af831706fa 0x1f2429c858b0b1a 0x202436887290f1a) (w 0x17441fa829d100e 0x30c449842258b52 0x248c24f812d0553 0x3410d8001007e))))) (q (q (q (q (w 0x248a01fc26f00fa 0x3a545fd412d8552 0x86e483840d119e 0x16a4415828111b1) (w 0xafa012c025170a 0x2fec403880b02de 0x3740c985e7129a 0xa74130416f8002)) (q (w 0x1482130c4e70b52 0xa3c46681930892 0x139c263826111ca 0x23cc47c800111de) (w 0x1f413780c7090e 0xac47de4281807e 0x139c0b788d88553 0x328c53f821b004a))) (q (q (w 0x153413785d11046 0xaa400083a9001a 0x82403e803f0502 0x237413088d8804b) (w 0x211c440822484c3 0x5bc66984c709be 0x31c00085d104c2 0xa0401282df04de)) (q (w 0x86a0b7c20900fa 0xb7c0b78903098e 0x82400082a9004a 0xfc006807d04de) (w 0x315c11640258502 0x19ec48686911a42 0x1f40638281004a 0xa0c1fa4025807e)))) (q (q (q (w 0x235c000893f098e 0x9bc01f8a7f1292 0xfe0068025018e 0x9401f848711d9) (w 0x2cf44b24025801a 0x325c71b8806807f 0xe2203ec96112ca 0x24f41f989531a7e)) (q (w 0x23e464b88070f02 0xa7471540c780fa 0x23e40638be7121a 0x325c400896100fa) (w 0x1f401f892e80fb 0x325c40487db004a 0xfe4b089650b52 0x1f623d86d30961))) (q (q (w 0xbc419283230015 0xfa20b7c375018f 0x86e2ce85a10862 0x5ba112c1790021) (w 0x4c411c821b0cb2 0x2e44486416f88aa 0x9863738afe845b 0x2592137c3b10ece)) (q (w 0xef44034281953e 0xa0e4fd892f0cd2 0x114449e42b188ca 0x270c70c42b18562) (w 0x32e45aa83a304b2 0x1e0c06682cf01d6 0xb74158813108aa 0x160401f804d0942))))))) (q (q (q (q (q (q (w 0x4cc0b7403f8446 0x115406680e901d6 0xfc31881f51cde 0x1342508d2d0446) (w 0x338a01fc28305ba 0xa0c26980cd88a6 0xfe47c803f121a 0x33640380cd0cd1)) (q (w 0x232442d88951c9e 0x70401f88e3125e 0xfe01f8ce911f2 0x2042074cb9b100d) (w 0x134c486409b8136 0x114c0988ce303e6 0xfc2b788f91c96 0x2fdc1bd413385d6))) (q (q (w 0x15245dc835b121a 0x14ac40387af0e3a 0x4cc4b08ccf192e 0x70424e88231a42) (w 0xbac47c803f0ade 0x252467c807c8267 0x1e343a58953097a 0x201c40080af038a)) (q (w 0x39bc48682a30542 0x27ec2698beb0cd2 0x216c2a68133127a 0x23e40e0803f0752) (w 0x1c7429d8a6080fb 0x201c2e182a30542 0x7043348db917d6 0x3a60748a308267)))) (q (q (q (w 0x232442d88950265 0x1f401383a7127a 0xdf41e541f591f2 0x26a430c888b007a) (w 0x264438f835b0e0a 0x23e40e0890d1772 0x33201ec95b0a52 0x7041bd835b14c2)) (q (w 0x1242ba849d0cb6 0xbac2ba803d0446 0x23e403e81f5093a 0x377423d403d807e) (w 0xfe234835b0a3e 0x252a024c4eb129d 0x12602484eb0756 0x25ca03ec4a3007d))) (q (q (w 0x48c69489cd07a6 0x5410d40cd8a5a 0x3d2c79e82d083eb 0x165c2ec822684b3) (w 0x1c4434e83450e72 0xac629586c10d7a 0xafe29782ab1591 0x147a175c4ed0a81)) (q (w 0x9a17ec43f09d2 0x127474842ff88a6 0x2445248340862f 0x14f43a740938126) (w 0x199c14f8a5913aa 0x12e418043259446 0xcd651182548603 0x167c21784510c09))))) (q (q (q (q (w 0xc0c0c08f6b043a 0x1a3454685f70d0e 0x7de1fc81f686bb 0xdce1c38aab1621) (w 0xa5422083af17fd 0x1dc4b98717132e 0x7241a0830d061e 0x64c4ce8b0f1e0e)) (q (w 0x7fc42d88951192 0xe1c48688e3007a 0x1c6436f875d1772 0x24bc1b9879d0e7e) (w 0x124c24e8359159e 0x256c471890d08ca 0x128c4fd81c48393 0xa02141c93d0506))) (q (q (w 0x254c67c847917c2 0x24bc4ad819308a6 0x124c2328acf093a 0x128447181c9038e) (w 0xf20e4c03d0506 0x8d20e4c1c90456 0x72416d890d08a6 0x124c01e8965088a)) (q (w 0x238c0c9849d125e 0x7aa0e4c2830942 0x7240e3890d08a6 0x11942508acf11c6) (w 0x24320e4c03d0506 0xf447181c71e72 0x72428a422b99c6 0x3abc1164235807a)))) (q (q (q (w 0xd0458782950e26 0xc3414e86ad17d6 0x74c4868801101a 0x64c05d81c70cd2) (w 0x338c11a88e30456 0x7fc42d889508a6 0x7120e3c03d0c3e 0x71649e89fb046a)) (q (w 0x11440e241c7838e 0x8b622981c48457 0x2f9c3a981471219 0x24bc1a2851d0342) (w 0x3a413c8acd18fe 0x254c671869b19f2 0x216c44a85b7045a 0x25240e28465007a))) (q (q (w 0x25944ad85290456 0x15c45e14147838e 0xf40e481c7028e 0x51e3958520807b) (w 0x22d20d0c02b15d9 0x1c0c45741c5815e 0x71e0ff86990e86 0x13ac2638e170cd1)) (q (w 0x4120e4c091012a 0x13c426f422b8dca 0xc94507422d89ce 0x131c7908698846b) (w 0x29c2141c4df0503 0x24404a822d1976 0x72422c88b486b3 0xfb40e241c98506)))))) (q (q (q (q (q (w 0x27cc44c88a51e36 0x1d0439f80dd064a 0x244188833b0e4a 0x24c46281c7113a) (w 0x71614181c91162 0xa0c1ac83031f79 0x71445081c91162 0x24c46281c7113a)) (q (w 0x5466fb8150838b 0x22a2141c4531169 0x2441418a7f058e 0x24c46281c7113a) (w 0x13c02981c50e8a 0x1b4037805100e2 0x542141c1c91162 0x22a406d878d0d1a))) (q (q (w 0x8b452387370f42 0x7244588091012a 0x1c402780530e8a 0xb7c036806f00a2) (w 0x22d426581c7113a 0x24c46281c5004e 0x36e44c8283115a 0x11c5b6833108f5)) (q (w 0x1e043c6857b0946 0x291c39b87a11152 0x71c44e8091012a 0x1c402780530e8a) (w 0x132c036806f00a2 0x36c46484fb115a 0x22641418027116a 0x22c404988c5038a)))) (q (q (q (w 0x2f9c047404f8392 0x1e843b082e31142 0x71c44e822d1a3a 0x137c02781c91162) (w 0x71414088b5004e 0x1b1a027c093118a 0x6e027801b005a 0x235c46c84e70775)) (q (w 0x15840f3862d0002 0x15c4303855f06fa 0x14e2638bc680a3 0x13946448303188d) (w 0x131c2f3805307d6 0x181c2b081e70c5a 0x4ea029c0510ae2 0x12c41e88c8d0b4a))) (q (q (w 0x14843cf8a230e9a 0x14c20684c70326 0x9c42b081e70c5a 0x14e02885710c0e) (w 0x1c9427283031911 0x100448181931942 0x18b40008053127e 0xdf42b081cb03ce)) (q (w 0x15c430382710abe 0x28c4492405180a2 0x1e3451187a11746 0x2492029c47b0f16) (w 0x2a62036c36d09ce 0x11a4037c781100e 0xdf4000805300da 0x2482036c6070abe))))) (q (q (q (q (w 0x403689330576 0x207c0008ca3025a 0x15840f3862d07da 0x181c16f8cbd0eda) (w 0x14602880fd0ae2 0x24c2036c0530259 0x9dc5154071898a 0xf72047c56b15a6)) (q (w 0x2461a287510b5a 0xbc01985291d0d 0x81c43440938062 0xc4019897e812b) (w 0x8e412940db9122 0x2e7453d41518dc2 0x22345ee8a30838b 0xcc000868d1102))) (q (q (w 0x1f1c43641c78062 0x81c51e840710d2 0x288c384872f0cd2 0xcc53d87b90f82) (w 0x24c43e8031005a 0x71e06d81c7112a 0x8aa0e4c2d91585 0x79e016802f0326)) (q (w 0xcc50d8da910f1 0x21f406d81c7005a 0xb6c11f42078126 0x321410388748457) (w 0x71c049887d0456 0x1cbc3df876501b6 0x1c2404a8f7d0f82 0xc40168f7d0f82)))) (q (q (q (w 0x1a146b4825a8127 0x14a404940db8d0e 0x201c3818b868127 0x1a440008881191a) (w 0x16dc30f8031005a 0x21e40288434838f 0x187c0b68c31001a 0x24c44285710b6e)) (q (w 0xe6c3cd400d898e 0x22040068875040f 0x71c43485710bf6 0x3604988850c3e) (w 0x1c0c04ac3a50129 0x19a41f2880710da 0xb401784c709d6 0x71e04988850062))) (q (q (w 0x22540e384591101 0x36006888d0d1a 0x126c4328f1f10f1 0x198a006c00d0926) (w 0x22c43441c78ae2 0x126c436829d038e 0xc4016802f097a 0x22e0498885001a)) (q (w 0x114443c836d04dd 0x35fc43a808b10ca 0xb40178033001a 0x38a2006c093110a) (w 0xec43ae808b9556 0x21e4016803306da 0x17ca0e3c00d10fa 0x356c4cb87cd160e)))))))) (q (q (q (q (q (q (w 0x20546a58b0918ca 0x1e2c3c68a230f42 0x207401984f10906 0x24c03a8073005e) (w 0x1ce027800d10fa 0x219423e82610f25 0x1a34440816109ce 0x223403988950002)) (q (w 0x2214016802f0066 0x71c006887d0126 0x22042738d2480e7 0x21f401780330002) (w 0x1d603983a9001a 0xbc01984f11a49 0x1d444a80730752 0x2192019c00d10fa))) (q (q (w 0xb4017822315fe 0x221401988750ade 0x252039c6df0126 0xbc57e88650946) (w 0x24c4428031005a 0x1b7c37f803310ea 0x38a2016c07310f2 0xa74162872d0de6)) (q (w 0xc4017802d10da 0xdc2016c00d10fa 0x360168aab001a 0x8fa016c573040d) (w 0x3782017c64d1312 0x224432487f70e0a 0x79c4324031801a 0x191c04587ee8067)))) (q (q (q (w 0x3444880ef10fa 0xce00688910066 0x1ce00681e71121 0x1cc43282d90495) (w 0xce04988850066 0xbc019803110d1 0x3232006c00d1122 0x15cc109402f816a)) (q (w 0x168c21784028063 0x1ce70a891c8067 0x247447b8f3f1215 0xb4c3ab82ce80eb) (w 0x14a403a89588117 0x2d7c4af407592b2 0x25623888f08127 0x210c47681831201))) (q (q (w 0x88205ac04f001a 0x1de20c1c00d009e 0x13c35c41c7809e 0x84e027899683cf) (w 0x1da110c04f0d79 0x1b1203bc00d009e 0x1b22115c04f001a 0x25ca116c00d009e)) (q (w 0x1a5211fc00d009e 0x3434e424b801a 0x9860068b1a84a7 0x33ba137c00d0d3d) (w 0x13c02f4277801a 0x3405f405f801a 0x3475740bf809e 0x13c00681448503))))) (q (q (q (q (w 0x13c00683d8828b 0x13c00687c28507 0x3402788488577 0xb1e0068eb4858b) (w 0x8ea169c04f0a2d 0x13c1c1423b809e 0x13c006896a8663 0x13c006817286b3)) (q (w 0x34027856682e7 0x3402781d086db 0x340278e8c83a3 0x34027816286e3) (w 0x13c0068f1482c7 0x34027859086f3 0x626006818886f7 0xd96027800d06c9))) (q (q (w 0xe0e027800d0b65 0xe26027800d0c55 0xe8e006804f0b91 0xe9e027800d0f29) (w 0x10e027800d0085 0xebe027800d0a6d 0x15e006804f00ad 0x8a6006804f0451)) (q (w 0x4ca0a1c04f0285 0xf02099c04f001a 0x13c06643b1809e 0x3415840cd801a) (w 0x8ac0f3400d809e 0xac612581e6809f 0x1dea1dec26f0ddd 0x1e9401f43c18f02)))) (q (q (q (w 0x139c0008950807f 0x2b221e5c9471b4a 0x8e40d843d380e6 0xf662ef851a8363) (w 0x257a1f2c29d1d59 0x272040c0250102 0x1d54482409d865a 0x3a196c8db1296)) (q (w 0x3e098845103e6 0x27c1858b4900f5 0xfa6779847280f7 0xb040058e610d11) (w 0x11143548b3c87f3 0x101e242894487fb 0xe7604486030739 0xf2199cc590665))) (q (q (w 0x268476583030786 0x10a465b41d583aa 0xf0e34689b50896 0xcce199860d0139) (w 0x23f44698a9d1245 0x139c2d483fc883f 0x255c4a58955098e 0x37946f9818e87fb)) (q (w 0x8b437d81dc8857 0x22404282c083bb 0x10fe5348ae88863 0x229c34283330d11) (w 0x30841808e9a8667 0x18454683328603 0x5fc0bd87f28667 0x1a1c21b8be304d2)))))) (q (q (q (q (w 0x9443424269864e 0x79a128c09f0872 0x2a644a74437837a 0x112623284fe8883) (w 0x2492225c2e31205 0x3e1c46c844914fe 0x236416f8bb28893 0x1126224894f1f0e)) (q (w 0x11262248cad1249 0x16dc7498b5b12f5 0x253c166803d0a52 0x644109822888b7) (w 0xd645048a7d0316 0x3a42230c5290b6e 0x11c63228925187e 0x1184239c451127d))) (q (q (w 0x8fa230c94f108e 0x30c1b2830f010e 0x240c7598e511602 0x30fc23a8be711b2) (w 0xf640dd8461124a 0x1ab41578a37118e 0x1ebc38e8b9d0fb6 0x201c404880d1446)) (q (w 0x24cc32288470cda 0x30e4a785b70892 0x1c4466a841b00ed 0x6ec1138b0504ee) (w 0x26ec14e88cb061e 0x240c07c852b1522 0xa445f3894d004a 0xd044928051051a)))) (q (q (q (w 0x64c5ff86911602 0x23644a785b7108e 0x1f24403871d07da 0x1ab440587a51012) (w 0x30c4a58441101a 0x1482061c4491266 0xfdc16d8a1d19f2 0x113c46c81931602)) (q (w 0x202c40687a50d5a 0x15dc346803d0cd2 0x30e22489330186 0x2a7412884e51791) (w 0x240c49f81eb0326 0x23642bb8ab11aa6 0x112449980c31042 0x25342d3819c81f3))) (q (q (w 0x2ec1818e9b03a2 0x2c3472b8b151296 0x1e341dc8019008a 0x1e843d786e30e52) (w 0xb8c5ff829d007a 0x24fc16d89030802 0x7fc4238d530cba 0x3e44a7882111b2)) (w 0x24cc0618785124a 0x198892 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,1049465171914481850),(2,1121528264113987696),(3,6174498852),(4,1153061707843354811),(5,13825851550),(6,4036588706510639401915147547395314026906009604),(7,1044962121438789815),(8,981874339568910491),(9,981891931754954907),(11,1148554810352132283),(12,9187523503679016239194),(13,23576857594774246886965257),(15,208914793275469),(17,15705366637),(18,136905305702511),(19,136904634491092),(20,188022595969094),(21,1917037),(22,127008023060649),(23,208922913742939),(24,1058472919515340958),(25,8781708647608356454570),(26,409875398806200345),(27,954873082366435352),(28,139651869827254),(29,1153061706232447158),(30,17047691390),(31,71286788699919914937246594041859727445),(32,145138219417609),(33,126941896924386839004299268),(34,1396163717401862169),(36,1080990369036886111),(37,13423018121),(38,13423149193),(39,23576857594774246886965252),(40,1148554809949610153),(41,65893836375585214956232774),(42,12544740843204861722709),(43,471004797551800011190476262536428080349188),(44,210015244574799),(45,64684394357916784388718678),(46,69825297047577),(47,382843903960907794),(48,1153061707239088311),(49,3416301),(52,1153061708514386127),(53,13691617436),(54,539806542482095451823904882758),(55,22885048412),(56,963886874731700310),(57,1116994974384062515),(58,9150620990741029388408),(59,222656339492894),(60,1148520721666203814),(61,96723253128685217759035519),(62,479174404018136991216243966403271409197141),(63,77078208564479684828078267),(64,1080992561953177711),(65,1794210),(67,13578415989046484197455),(69,7896035226495579611288),(70,1396185707433091110),(71,77380661380308376802107567),(72,14499631777181145325637),(73,1603417822490198052),(74,1035927981128671334),(75,188023401275471),(76,11364149204895264104498),(77,62126366728217),(78,140201558532279),(79,16711630906),(83,1540282755445907475),(85,25502113877),(86,72846340961476385917362334),(87,136903896236219),(88,7969867239336178819208),(89,119857237680279),(90,7896026211047369834582),(91,13020446875),(95,4169459615446946004996),(97,9482747970052034363482),(99,927844889882189994),(101,10182981046451145187346),(102,16451042332821105475138180444626051076),(103,1441244249936764990),(104,27716804663),(106,572019282264178729),(108,9150409311109021220904),(109,9445881514501993226455),(111,12988039103448051523661),(114,10256632915856673923090),(115,10256777031044749778962),(116,62129319927844),(118,9187559539625948684456),(120,1040449724174753942),(121,109962437951560),(122,414377898653548569),(123,963859941059395735),(124,9187564036075662573658),(125,136355147055188),(127,127242910916704578211946521),(128,7139947987934601126711443109691482),(129,136904902025289),(131,11437936188882120327190),(132,1121524964774281385),(135,9408961006406077309111),(140,69825095753753),(148,227057674674231),(149,140203773485214),(150,7896161336627437469782),(152,1745058),(153,50583239467012),(155,986394983572717723),(156,12987629356147651887196),(157,1148547663124029642),(160,9445854494552153727129),(161,2292174759634422954695082511843332),(162,230905965166596),(163,106397868842558641094066208),(164,4685968444563615367218),(165,9445818464107142906029),(166,9187550532425754198174),(168,1071985916615352476),(169,70729539901752157729030229),(170,59380809302066),(171,1117009269243183173),(175,1396146124410331167),(176,9445854494553160720537),(177,1032557449865676730022895304725),(179,209465488662583),(180,1477255999693332548),(181,14295179350),(182,508967238280896585),(183,8707921668564403577015),(184,1153061708514517055),(185,572004985123053572),(187,1716007812100775998),(190,16711901242),(193,856686849419560108615469981700),(195,1121524415823077435),(196,7139687983347417654214681811951620),(198,1044962121573015735),(199,1585318751988064281),(202,10805821596),(203,34155954856781406968406089),(204,62128581492777),(205,1720514709927485502),(208,1917049),(209,837769594772635740),(210,1878197864107655203),(211,136903627563081),(212,124825206662251983023669283),(213,210028196782111),(216,1058448727910678691),(219,1058472919582498986),(223,12618036865013010325529),(226,231454110433318),(227,255039224581425708654999519236),(228,968374536541331609),(230,1153061708111863994),(231,1612345298024710191),(232,56826565841000196995517915490515304452),(233,6174523424),(234,767598088881595827172558651433),(236,8634112172069384536123),(238,23576045938032805247467550),(239,10847144907794660253730),(240,1085494516138827945),(241,1071985918360535198),(243,1747438439814627332),(244,3440731),(245,1144034157958455321),(247,1148518522038804630),(248,96723511387634441186312224),(250,8707921668563799457955),(251,529900603873446856936226357415),(252,1035923583082487970),(253,981901273106915348),(254,574473698252265855907775398024),(257,8053252101),(259,1044962121573015721),(260,1121528264315969647),(261,9187564044874708885558),(263,855785096552456355),(264,925737),(265,1769956437951479812),(266,9445881505703886545070),(267,1121523315238051993),(268,210015244501039),(269,8707921668563799654570),(272,1783467236833591300),(273,1121523864859762841),(274,981889733067243675),(276,1765473183786131486),(277,213860246470686),(278,217708537167902),(280,1085498367852109997),(282,991291),(285,8539149487198412810484449901035524),(287,215509513912350),(288,131406606549150),(289,136905305038960),(290,963883583579685063),(291,1144046262184230998),(293,1751936541212688388),(294,1080980471285088340),(297,1787965338231652356),(298,25503154388),(299,72544109294885952004866184),(300,8523323608043005337753),(301,140202699579566),(302,1042415034356662335661885079572),(303,15906349212),(304,1769950939722170372),(305,53171269989662569038296849017894821906),(306,1914091971288031279),(307,8707921675711229157559),(308,633902378322679176034596118711),(311,1805979736741134340),(312,1121527164602605737),(313,3121499),(314,572011035054530615),(315,34155142983842989261160452),(316,486440442977280074),(320,213861655527428),(321,945824577541351404649922805790),(322,69826371108956),(323,72846562137745039782396073),(324,136901681283199),(325,8043735289219730964539),(327,1121523314298642585),(330,11216124826914795126824),(331,8043735271627544813608),(332,97318457409704),(333,1153058409308037273),(340,77078208523943437877567657),(343,195720653889581),(344,22972025741072761161400324),(346,7379517346744583757878),(349,46733874995221),(350,1441321209710395437),(351,27716444195),(352,122609909481630),(354,34155032438489284604035076),(355,127254089670637592743698436),(356,991323),(357,8486484175183594438715),(358,572019281995948105),(361,3991987215282628121533946897725072046939062276),(369,69824827285529),(373,193520154091551),(374,122609909481623),(377,819750801170038951),(380,963872587053187123),(381,136904701305001),(382,1585329197416144975),(383,16711991515),(384,1153061708111872231),(388,6308978713),(395,1121513418694000809),(396,102815747006615),(399,14094708658021262049311),(400,122106156644342787438133278),(402,3416123),(406,8486484158690920022103),(408,23576045938027306682605586),(409,77380661416339374320894135),(410,27986182356),(414,1148547113099509926),(415,1441214006856900640),(419,1148554260193722558),(421,3652793136153727483908),(422,1153058409308160169),(423,8043744278826799997014),(424,1080990361922789417),(425,210015244476447),(426,128106460676233),(427,72846377854951337586122914),(428,125732454690518685939138564),(430,777503422879783291222234931259),(432,28253757481),(433,140202094575702),(434,118779507625996565514174468),(436,186922681606217),(438,69822679515140),(440,25692219515670119061798916),(441,15237474523479364001817),(442,1679549),(443,1071984270166909123),(444,22972025727563611546730500),(445,114852638845343483753250820),(447,1071986469458370723),(448,1657386792662163501),(449,571991241227837444),(450,4685936919366223913033),(452,126941896996449381045862404),(455,16711901371),(456,8892402627246200119465),(457,12544907498385736335445),(462,631422266524083873873889951912),(463,139654688358568),(465,57491017592008827855231581563587305490),(466,1121523315305275561),(467,69293758047160790136698516317545922564),(469,8523751527),(470,14094393464882962882654),(471,118790096345330748506652676),(472,117278939093348055045603332),(474,9372026969915737178224),(475,1144050660901961848),(477,51683154124870),(478,1274554980711415812),(479,1153061708313059515),(480,15532604417009791909959),(481,631424684560217578660768891048),(482,59379936878666),(483,1085496718316200105),(484,508966137829744713),(485,136353804124255),(486,1071983718397567145),(487,11363640256901188984882),(489,15238127599858473697378),(490,66527701983317),(493,69826371223611),(495,6577365051),(496,981884782848499766),(498,100066832834597),(500,75264487690068425435906107),(501,12987471681780974321750),(502,1121523315103834265),(504,193520355352645),(505,136904902926505),(506,208922914537585),(507,981884782848458815),(508,1153061706702373022),(509,1085497268340842666),(510,594281949503914106863445794889),(511,114912791191752),(512,8043744286523381202967),(513,8781708644858772078762),(514,72544109439018734414512264),(515,131955757547615),(516,128657491075162),(517,127558852403371),(518,117659958763574),(520,11990861072357764194370),(521,139650460467263),(522,8633932013241286017178),(523,1896072074280755273),(527,7896107283538921455675),(528,69824827318297),(529,8121057371),(533,423388396711551001),(536,14967029935),(538,9372067517708633825493),(539,14315015697312763838468),(540,1148554810351902895),(543,3800452665383265574944),(547,12396716465226540220488),(548,9187460426341030772821),(549,8043600141094574809113),(550,14094366441082954178654),(551,1121523864859648153),(555,13355929156956256428111),(557,5192913425217984169122629134508105),(558,4766935774263393062232304699900057),(559,8744815164409612288203),(561,119861130461347),(563,1540300897656692806),(568,75263676010794690531770440),(569,119861062352982),(570,1121515067961319577),(572,1540287703517159497),(576,9408920470160737034395),(581,59380540866610),(582,14966522007),(583,9408879931715770310831),(586,75263565325835445680275609),(591,119861129486422),(594,69825163124795),(596,12987561753774327054428),(602,7018411948854286435545383860142101),(603,1062978720179380399),(604,127558852796623),(606,1121523315238166681),(607,228704727523398),(609,884772),(612,981901277200547902),(615,13209309970786117500975),(617,6174466089),(622,6107603017),(624,102266125508775),(625,4169459615997909983273),(636,1540287703517159503),(638,1058449279075770522),(642,25636626463),(646,77077802709076369751982230),(648,1144051209046786217),(649,96721445104569415321395272),(654,1459212463790161989),(680,59379735502868),(685,534854781291855223646099546248),(700,77077802691061419875950755),(702,9150639029325103300719),(703,1720444884026613847),(706,1585336893124976672),(716,69826371223643),(727,572016532143120454),(728,23891632173),(730,140201558532283),(732,1153061707843297467),(733,463921344858890295),(738,132507057873052),(741,1071985916682657955),(742,15906717853),(743,572007186159927351),(756,235851351777302),(758,202317723713613),(764,132507192090782),(768,3925075450285259298399631540656125106509275154),(770,9408961006404600709278),(772,72544035643024243929972822),(777,22884868181),(779,1148531167496462499),(782,1058448729051619482),(788,9445881516151394648251),(790,1761442),(791,1071985918360535210),(793,1148544913472184495),(799,572015983460925502),(801,28991832114),(812,129758144356522),(828,1720444883556876335),(843,7600900822769125843102),(850,1896141899443912872),(851,1157565308611715303),(853,1603418372179566597),(854,3547457),(855,1153061708313125023),(858,3252489),(863,1148554810351870121),(870,28454961202),(871,210015244394575),(872,28253634610),(873,30830375736082308503060484),(874,2285845),(875,1720444883825385559),(877,3252503),(881,3449113),(884,3186971),(885,3219739),(888,28723396658),(890,3514715),(894,1035911481138683928),(897,3449129),(902,1035944475011383380),(903,981901275522916436),(909,103371643980144692064665687),(910,3449141),(912,5704663069),(913,3547445),(914,34088551710742),(916,3449143),(920,3383611),(921,3416379),(924,1630365194897940554),(932,28723396667),(933,3383643),(934,3416411),(935,27985199154),(936,3219787),(941,3416099),(944,3449161),(950,136905304703000),(953,1121528263242072176),(955,8191322756459869184150),(958,8854932610720404881482),(959,51683221217305),(960,3449173),(961,127007888695463),(962,1153058408100339881),(964,1387235141550932070),(966,3449175),(968,210015244656687),(978,3514721),(979,1400689308939542583),(982,3416421),(983,3449189),(985,11806952137355204690022),(989,1715931938080702502),(990,1153058407294886057),(994,3416427),(995,1144051209046778025),(996,3481963),(1001,11275329595),(1005,3481969),(1009,100065759371318),(1017,616563659809352239834249511062),(1026,175925820317744),(1032,20670013481),(1039,1121523314298650777),(1040,1153058408100077721),(1042,208921840746604),(1048,8892402629444485013660),(1050,21475221543),(1056,628946084140262211876436181086),(1058,1540282755446251587),(1083,8043600154838470156311),(1085,25503334634),(1087,1053964920901877919),(1095,1720444882952609847),(1097,16108044397),(1101,131957368897645),(1109,1153061708111732943),(1113,1121499123834806441),(1121,7584202829),(1123,195720318345284),(1125,175925820317721),(1212,3113073),(1213,34156213174254881469030473),(1219,3383607),(1222,23891640325),(1229,860289795624386711),(1230,153933574250518),(1234,3481957),(1235,1148548761293119647),(1236,3481959),(1237,13355951675504417628234),(1240,113812272791734),(1242,1148554810352320734),(1246,1085496718316355754),(1248,1630365194897940522),(1249,1071985917487964323),(1253,210560637919257),(1257,1661872247864344584),(1258,20670013476),(1259,1148544913472151727),(1262,136355146301549),(1264,20669939717),(1266,17047027771),(1270,3113051),(1273,3383679),(1274,572023679438250039),(1276,210015244476471),(1278,3416405),(1286,1387225244737634363),(1293,1153058408234655928),(1294,1121523864994226360),(1296,3416155),(1297,3416445),(1298,3121529),(1299,3088476),(1300,991324),(1301,1153061708514517182),(1302,22817710085),(1304,25502294107),(1305,227057674674255),(1306,8486258940773581807718),(1307,195720653889572),(1308,180875837481028),(1309,170428463505446),(1310,170432825581606),(1311,2523141),(1312,2147688453),(1313,210015244378174),(1314,1121523864993988761),(1315,1585317102452645968),(1317,3449209),(1318,1040435979809480854),(1321,27985281115),(1322,69825297350715),(1324,3416373),(1327,1153058409979633880),(1334,1153061707843354831),(1336,210015244443710),(1340,69826236866615),(1341,196819494158374),(1343,136902687924377),(1345,3121461),(1346,23891599365),(1349,231453506592838),(1350,1148554810352296158),(1351,616564567426117206536262721685),(1352,508967238213845034),(1354,1153058409375260841),(1355,69826236891195),(1358,47832715681817),(1363,210015244443703),(1364,97318457401512),(1365,3383639),(1366,210015244501047),(1367,12618644930687499223127),(1368,1153058409979240617),(1370,1720444882482847799),(1374,14027415752),(1375,6577422386),(1376,1085495069049020623),(1378,9187383865151929393300),(1379,3137621),(1380,27716763698),(1381,25569280050),(1382,59380205322290),(1391,1153061708514443471),(1394,25502244956),(1396,1540287703718486089),(1400,1148544913472209071),(1401,441403346721849369),(1408,21475344409),(1411,3113067),(1412,210015244632151),(1414,170430141227039),(1417,59380540596265),(1429,59380205322295),(1435,62129655324720),(1436,4685968447312394436646),(1437,1657386792527667248),(1438,1657386792662171721),(1440,116559507521573),(1444,175930383753241),(1446,75264155603631956639121576),(1447,69826236604441),(1452,140754602934383),(1461,12987016785233059700809),(1462,22817710148),(1465,186923151433801),(1466,1657386792662171689),(1471,1080980472223924305),(1472,193520355475481),(1474,423388948346626073),(1479,441404446367858738),(1482,1612349146650828835),(1483,1153061708111864023),(1486,3449191),(1487,14094393462682865885246),(1489,1585329197550370889),(1490,13208364209366475661353),(1491,968378385771602073),(1494,1148554810352115913),(1498,195720318345257),(1499,140754602672239),(1500,20669980708),(1502,1148544912465576102),(1507,2891868),(1508,6308986912),(1509,6308986905),(1512,3137628),(1513,69825297350711),(1514,7382851626),(1523,1121513418693992617),(1524,3440732),(1525,6174425124),(1526,1540340484101881943),(1530,11806880061063025877047),(1535,1585329197415997465),(1539,210015244632123),(1546,594281345077744705445953872008),(1549,1144046262184214612),(1550,1477242805889343558),(1552,1153061708111864030),(1553,202317723713616),(1555,1148554810352263390),(1557,175929444081689),(1558,508967238280904784),(1560,62128581681225),(1561,115461271246282647860666462),(1562,1657386792527724585),(1565,15975844221721384542263),(1569,15705358435),(1571,6107414553),(1572,12483739699),(1574,1153061708514156719),(1575,12986931216838931570757),(1577,170428262178854),(1581,1148554810352271576),(1582,188022595969046),(1583,62129789829161),(1585,3112989),(1590,3121521),(1594,7584145467),(1595,28253634615),(1596,7969853728537095381128),(1597,1053958868621434964),(1598,1058450378654703779),(1599,62128984391748),(1601,1720444883825385566),(1603,14462751801482010001480),(1604,1148547113099706558),(1605,3137644),(1606,25502253147),(1608,855787295844130979),(1610,1720477324451766366),(1612,1148548761762881719),(1613,208914793455707),(1615,3121495),(1617,14631469149),(1619,210015244181535),(1620,111232612894837719207133231),(1621,8523364145386782736542),(1622,6174711881),(1623,3113037),(1625,1067481766225600674),(1627,77380144857964063808143528),(1628,1076489519061254295),(1630,1148554810352263352),(1635,13577704450542265024620),(1638,1080995317913796767),(1640,210015244501051),(1644,9408915964910835785879),(1645,62129588461609),(1646,1049443179064270998),(1650,116559172567189),(1654,195719647174733),(1656,8560293671679284551816),(1657,1148550411634155686),(1658,136354072559709),(1659,1396149973305188390),(1660,139652608213087),(1661,9408668240539762811033),(1663,981902380738797652),(1664,126458199302230),(1666,126458065084500),(1667,22817710157),(1672,69826236891198),(1673,228706942173243),(1674,12544740833309257072694),(1675,1153058409375260825),(1676,206724830806106),(1683,11806997199738817937514),(1685,1153058408301519001),(1686,1153058408100192409),(1688,59377587773466),(1690,1396185707433091094),(1692,3137857),(1693,69824827342873),(1694,186923084324884),(1699,14094370921041806483550),(1701,193520355352649),(1703,860287595661549730),(1705,1153058409375523029),(1706,186923084324937),(1708,3113045),(1709,3113005),(1711,991345),(1712,1085496718383702214),(1717,1657386792527847503),(1718,169330495340573),(1720,193520355418141),(1721,21475319839),(1725,1153058409308299417),(1726,12987016786332638355488),(1727,1153058409308414153),(1729,876585),(1730,1720568580225597519),(1731,25569280055),(1733,8855473093253559672903),(1734,136355146301539),(1737,1153058408234410137),(1744,22817710109),(1747,1035945570563047519),(1749,6174498857),(1751,7261682063566814304858785549402167),(1752,9445854489053589078169),(1754,186923151433747),(1756,884777),(1758,1121515618521759768),(1761,1540282755445858323),(1767,8523571262),(1768,1540281106178695193),(1771,46733405413401),(1772,169328750338073),(1773,6577422391),(1775,172627486793754),(1777,193520355352608),(1778,1558297154224087069),(1780,210565000028185),(1782,991317),(1783,28253675570),(1784,12618617908535617110103),(1786,1121527164602867913),(1789,6308978768),(1790,17047396447),(1792,50583239540761),(1793,5704663065),(1797,12987543739375549136988),(1798,10256777031044749778965),(1799,193520354959381),(1803,1715923141249335328),(1808,4169459613248795631689),(1813,27716837426),(1815,3448867),(1818,855786744746107034),(1822,16108069021),(1823,9150666016837537218667),(1824,1715923141249425482),(1826,131952670515240),(1828,1481740908562669641),(1829,1085496718383702182),(1834,202317723713581),(1835,1396146124410445846),(1839,59380205125682),(1841,9408681751889541669027),(1843,1148521271623344298),(1844,631420149132809441467375648930),(1845,28253716516),(1851,104466155413658),(1855,8634040089182888378454),(1869,1153061708111863998),(1870,7969822187946138304648),(1871,62129655234601),(1873,1441214007125401641),(1875,25502064669),(1876,1333127614860410916),(1881,20669980692),(1884,3416177),(1888,66527702040617),(1889,8855491114252897206356),(1890,1144046262183968822),(1893,1396185707164614694),(1894,1121515067961434281),(1895,14094708658021262049327),(1899,21475344413),(1904,954863182198333499),(1906,22817710105),(1912,115465181766875636000587867),(1916,1121514518205505689),(1919,103371644043211582743494740),(1922,6174425108),(1923,1585314902892421152),(1926,1035920280856084539),(1927,175925820317728),(1932,1441268439192338494),(1934,1144045709810909342),(1935,696345),(1939,696393),(1940,1121528812796190873),(1941,11806871062664293785684),(1945,1035930177400258623),(1948,6174466068),(1949,7896161310240097861691),(1952,1080990364607701016),(1955,1531270607113969701),(1959,1144050657008746559),(1963,1058450378587398298),(1968,115461787800176897257627742),(1977,7584145455),(1980,59380205264946),(1991,13208440770560141221967),(1997,6912966715),(1998,1121523864993865881),(1999,13355938164705535516714),(2001,6912909371),(2002,1067457577842196636),(2004,6577365042),(2006,572004985593094169),(2012,127558852665547),(2014,1121523313560445097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2227492 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e4228845b127d 0x249400c85711296 0x112449980c30f0a 0x72c0e280428033) (w 0x11c41678387070a 0x34ec16d83030626 0xf467c81731206 0x24fc29488470d1a)) (q (w 0x2f9c225404388a2 0x6a05dc2cd124a 0x1e341578105037e 0x308a061c7af0dc6) (w 0xa4416282770bba 0x30c3a187d90682 0x1004392830d061e 0x24fc07e88471206))) (q (q (w 0x3ae41ac40c38326 0x64c06182db08e2 0x253c26a84d70b6e 0x24fc00c88470086) (w 0x14ac565404388a2 0xf4028894d07ea 0x253c481829d05c6 0x252c17d8451127e)) (q (w 0x1a340f540c38086 0x252c17d89030186 0x10e228893f0086 0x2c3472b8f070035) (w 0x16c4676899d020a 0x1ebc37187290f4a 0x169c59e87d90fbe 0xa740c9894f004a)))) (q (q (q (w 0x1c92061c94d0a56 0xf402880c302e2 0x24fc200819305c6 0x15c417d8d531206) (w 0x1e1449280fd0032 0x6c08240c38086 0xc341878d5b1e0e 0x1c94400879d0dbe)) (q (w 0x24fc200819306e6 0x15dc6a984d509ae 0x1e1449280fd0032 0x30c4a589030086) (w 0x6e279801a81f3 0x149419f899d020a 0x1b7c1578ced1e0e 0xdcc3d5879d0e7e))) (q (q (w 0x240c29480fd10ee 0x114449f8193088a 0x252c00c80f9129e 0x10c3c289250186) (w 0x73c00d810081f3 0xabc6768dd90766 0x1c743b08b9d0f4a 0x2c043a187470f5e)) (q (w 0x274193840f013e 0x14a407e86450606 0x388200dc387088a 0x2ec01e801b176e) (w 0x286c32f894f127e 0x6407c82db1562 0x14a40218785124a 0x2ba200dc0c31296))))) (q (q (q (q (w 0xb14228893f09e6 0x1e8c3c687db1676 0x10e2db88470f42 0x62c02086b50459) (w 0xe1c2928e490766 0x1044e940bb888a 0x8ac16286b11676 0x24fc1c380bb09e6)) (q (w 0x177c2ee804308a2 0xfb44a581ff108e 0x135416f8471088a 0x253c2db801909ae) (w 0x6c46c844f0aee 0x1044bd84728083 0x14a416f84710b6e 0x15dc4a783ed1296))) (q (q (w 0x6e00d88d9089e 0x6600d8ca30031 0x23bc4238ca30265 0xfa00dc4650032) (w 0x201c40587810f1a 0x106108894e807f 0xe22021c5e1047d 0x5ba05dc4f1082e)) (q (w 0x644778db90b4a 0xe0a061c01b1266 0x23bc423890307ee 0x10246dc40f98032) (w 0x23bc07c80c30203 0x13a061c03d0032 0x30c1cf40f989ae 0x16dc74f40c38032)))) (q (q (q (w 0x5c60a7861c820b 0x328c2d2873106b9 0x20440038db90e32 0x261c0ea41738382) (w 0x2ee42b487191296 0x10a44818cb7053a 0x27c6268629064e 0x17dc546868702e6)) (q (w 0x23bc0e080c30d1a 0x6447781010032 0x6600c88ef0082 0x23c65b40419a32) (w 0x44a047c56b0bfa 0x33c417682c102ea 0x189c02b851c8187 0x174c4d58f9f0bda))) (q (q (w 0x91c518836280af 0x180c1fc4101928a 0x5d634486850656 0x248c2bd84e311d9) (w 0x101c4a185a902da 0x24041fc86030c1a 0x1a14030832b0ba2 0x139400489410d12)) (q (w 0x676000801909ce 0x16dc199820918bd 0x15bc2bd88ed0c12 0x2d642db8c2c837f) (w 0x101c0df8923088a 0x6426384e709ca 0x7620dfc19d0002 0x6fc2b48577151a)))))) (q (q (q (q (q (w 0x64273819d013e 0xbfa0cec4e50002 0x6fe0ce8cf90ad2 0x2cda0e2c38f19f1) (w 0x15bc47689230526 0x13940e280030ae2 0x101c01e84f119f2 0x6740df84070b6e)) (q (w 0xf400080188007 0x101a0cec4f109ce 0x6744a141bf8b6e 0x24c43c28922838b) (w 0x138c05f816d11da 0x67427689411086 0x18340e28019080e 0x184195840d07f2))) (q (q (w 0x2d6400486890d0a 0x6fc1c784e519f2 0xbe429481428013 0x1a241998303081a) (w 0x101c004809f09ca 0x7140ce89411086 0x23b20a1c19d048e 0x2d3c08288d70536)) (q (w 0x6fc000803d0616 0x6742038009013e 0x308467c41058286 0x13940e28143020a) (w 0x34c4257877c820b 0x2740a1c40d0a56 0x6fc272868914da 0x161c0128009013e)))) (q (q (q (w 0x7560008019020a 0x2404f81bf07b5 0xf40828587004a 0x7ae0ce88ec83b3) (w 0x1dca104c19d1281 0x824000810519b6 0x50a0eac1d903aa 0x94004809f037e)) (q (w 0x76400080190b0e 0x7540f58a95020a 0x27434440098006 0x2b2c333410595be) (w 0x67462388d68287 0xc182865d05be 0x33e4082840d0032 0x27a0dfc4e50012))) (q (q (w 0x139467c81bf02ea 0x161c1f941758012 0x360c0f5417582ea 0x18c393417582ea) (w 0x72c270808d07f6 0x18e1738e4b0296 0x1b6c0ce88cb1c19 0x80c0ed822d06da)) (q (w 0x34d4629831f1486 0x1c9c3a088131b4e 0x1034152832500c6 0xf418580030c8a) (w 0x13940ba81c5151a 0x2ac44f240038012 0xbfa031c4e5151a 0x33e403180030bea))))) (q (q (q (q (w 0x71400484e5151a 0x2a3467c817d02ea 0x13940048175038a 0x9c1e383f28007) (w 0x4001869108a6 0xf41c782888013 0x2600480638002 0xc943a0819d17e9)) (q (w 0xe3c04f8027089e 0x18c2bb8009081a 0x23600180010d22 0x28f40e58e4b07e5) (w 0x15dc04683250e4e 0x27c004840d00c6 0x4348803d071e 0x19fc16a40098006))) (q (q (w 0x3054025810b04e2 0x275c0f683a50552 0x12e2b8868d05b6 0x18e06080c90561) (w 0x552046c2c50681 0x7140048019095a 0x20243e4829d0e72 0x943b985a907ea)) (q (w 0x103402881c50d1a 0xc0048cf90096 0xa8c564410b89ca 0x155a0a5c34304c2) (w 0x52c63b820903ba 0x35ac0dd84ed047e 0x1f6c4638a37150a 0x20047b987af173a)))) (q (q (q (w 0x16dc4bc88071012 0x33e434685290ee6 0x7fc00480190006 0x2ca085c10b0412) (w 0x844203414b829e 0x42c0f580030d1a 0x1052004c00919f2 0x1a2a0aac0850656)) (q (w 0x174c54841758862 0x257c4b189590a62 0x3ae43eb8cc682fb 0x7163468a2a837f) (w 0x1a428784890159 0x17f452f81c5136a 0xf0a056c68d0ad2 0x7562fe8c270862))) (q (q (w 0xe54201827b05e5 0x181c2b0855f0732 0xe0402b41d98002 0x1bd45ca808700af) (w 0x1ee43eb87c904ca 0x1d3c36686f11cbe 0x1e9c69a41db8a52 0xd341e38690844f)) (q (w 0x42601382db0212 0x8fa0d8c1e50361 0x157a123c3530432 0xd9c0b142518ba2) (w 0x27f440a846908d6 0x35fa0b1c78b0f1a 0x4ec01142898d22 0xa4e2b481d48047))))))) (q (q (q (q (q (q (w 0xac623281fb0031 0x235a0ecc05103b1 0x3c7c3f188010252 0x4a601e84d10cd2) (w 0x134433481670fc5 0x345403e890082cf 0x15ec2688009111e 0xc94409879f0f16)) (q (w 0x3564403878108ca 0x325401e407d807a 0x13ac22c801a859b 0xc94409807d059a) (w 0x59a03ec03d013e 0x13ac7b0803d1e52 0x119403e80af0032 0x13445e8802d007a))) (q (q (w 0x1f453f812880fb 0x30471786d280fb 0x19a41e28551100e 0xdf41018d610056) (w 0x640b1846718ba 0x191405a81a3015e 0x153401e846509a2 0x7406086d28253)) (q (w 0xf142d785511c5e 0x6451885b7100e 0x68c05780b50ee6 0x119426880090252) (w 0x153403e83a9007a 0xac2cc41298ade 0x37d46b080190ba2 0x4a41cd828908b2)))) (q (q (q (w 0x2392094c56f007a 0x201c368829d0266 0x4ce29484d10156 0x4cc00e8f391065) (w 0x9c00c84d1012a 0x1f4094803d08ca 0x1f60e080f4803b 0x134465689f911f9)) (q (w 0x8fa04acac7007a 0x248a07ac1270dd6 0x104c5388f2708b2 0x2b1c04a801b015e) (w 0x6e00e803d08ca 0x49200ecb7311f9 0xf7204ac0a3027e 0xd141f782a31c56))) (q (q (w 0x25409e846f024a 0x39dc375875100d6 0x107408b8375047e 0x12c42598ef10606) (w 0x1d2c33b821906a6 0x2004142878113e6 0x13ac2688669100e 0x27c08489e480d7)) (q (w 0x6e00d8465015e 0x13ac52a806b013d 0x134401e801b0032 0xda41d184688037) (w 0x1e043a581bd036a 0x2fac46688d30182 0x1dfc0fd88071002 0x1ae26884650156))))) (q (q (q (q (w 0x426346826900c1 0xde2035c29f00d5 0xd7c0038db51b42 0x1e04516846906d2) (w 0xa2c2688669100e 0x3208bc465052e 0x12cc0c1811f0236 0x3e7c05f819f09da)) (q (w 0x9245ba88f111e6 0x1aac313854518fe 0x1f6c3e4874b0886 0x20244008c2d0f5e) (w 0x310c334802b100e 0x400c84d1004a 0x1242006c01b0d1a 0x4441aa850d0cfa))) (q (q (w 0x29fc006845d151e 0xb74522849b01de 0x6c6c9868d0486 0x2fe0e4862c801b) (w 0x36232800d092a 0x11945f4878100a9 0x44600684d1092e 0x1344232861300a9)) (q (w 0x6c00680010032 0x46e1b088cc80ab 0x201c3c083931dca 0x6c00084d10cd2) (w 0x3402a8ecd023f 0x45c04f40558222 0x1afc62d81090aea 0x4006811100aa)))) (q (q (q (w 0x15d4035400d8036 0x6435f8c5b1a56 0x1a3404f80090002 0x6c084800d0036) (w 0xb7416d811e80ab 0x56c15782d280d7 0xfc41a28d011282 0x317425884b305fa)) (q (w 0x28b42348db51b42 0x1e345ce874b0f4a 0x200440587af0f02 0x13440558bc9100e) (w 0xd2a088c2d101a6 0x340423d8a2d014e 0xc9c0358110822f 0x2e8c08b83df013e))) (q (q (w 0x201c3c687810ee6 0x12cc258880b0f4a 0x15405588010e96 0x64006800909a2) (w 0x6202ac01b0002 0x1ae00d800109ba 0x90c0848f9b013d 0x1ac493801b09a2)) (q (w 0x992088c0550946 0x39419886d90122 0x370c25883ef02ba 0x1d2c234847f012e) (w 0x20043c0878d04ba 0x2ac5e488071012 0x6426884650222 0x2415c801b0002)))))) (q (q (q (q (q (w 0x1ac491892701fa 0x1ae00680550946 0x1ef432e8575023d 0x1ac2328055094e) (w 0x3e8c1654055801a 0x408f8109013e 0xb6c00d806b08ca 0x16dc132405580aa)) (q (w 0x3fc23f833111b6 0x4e417e80a302b6 0x11ac259852107d6 0x1e043c6874b0f4a) (w 0x201c40488011016 0x1ac02a868d1ab2 0x64268800d0012 0x3615c801b0002))) (q (q (w 0xdf42b782a91699 0x1e3407f847b11a6 0x11143c0846906b6 0x148400d8807001a) (w 0x241f5851f0876 0x156268880b0f4a 0x316c35f808f094d 0x15409c868d0ad2)) (q (w 0x147c21d800d0036 0x1194004880b0f4a 0x1694087405589a2 0x28c43b9406b8cca) (w 0x15403580010032 0x156268801b001a 0x3c2035c5790c59 0x23e3088cd9013a)))) (q (q (q (w 0x154047806b0d15 0x96a035c01b001a 0x6c02a806b091e 0x1a2c00d4055801a) (w 0x5340cc88e880d7 0x13445d1832f0606 0x90c00684bd0012 0x23e02a801b0d1a)) (q (w 0x23a048c02b198d 0x12c334880b0f4a 0x1ac00689d709a2 0x1ac04e8a6d0036) (w 0x962025c00d0036 0x6c0258611013a 0x12e006805505ba 0x90468b855919f5))) (q (q (w 0x1ae25e82dd0cfa 0x3402a804b0d0e 0x61408a408f8036 0x1e9423585210172) (w 0x2094403880b0f02 0x10bc2af889b0ca6 0x134402682590866 0x1ac00482dd0002)) (q (w 0x6c047868d0096 0x15425e8465051e 0x12c0358271001a 0x1ae00d800d00aa) (w 0xd34121802502a5 0x36c40e6802b197a 0x12c03583270d02 0x6c006805505ba))))) (q (q (q (q (w 0xac01281be801b 0x6044d882c1172e 0x161c300404b8486 0x35c405183ef004a) (w 0x11ac2348cc70966 0x1e043ed874b0f4a 0x2024400880b0692 0x119441283c5100e)) (q (w 0x6c000801909a2 0x1542d2802280ab 0x2c217812d00a6 0x12c17383290b72) (w 0x6c00084d108ca 0x139414d8d7b001a 0x752011c2430302 0x8c2b48c5b0936))) (q (q (w 0x8e14d8d7b0036 0x20243ed8c210121 0x90c5ac84d10cd2 0x35ec14d8023184e) (w 0x31b404840238036 0x15c4025c0250cd2 0xf8c11c80b080a7 0x13f202ac13b0b3a)) (q (w 0x44c31680b302a2 0x15471e81950ab6 0x15600086330016 0x1ab402a8b730a25) (w 0x3564403880d0f02 0x194c0268c7900a6 0x3426885710caa 0x1a3412186810cfe)))) (q (q (q (w 0x18ba026c01b0046 0x353c23181af0742 0x156000855f0ac2 0x1ae015816d01e5) (w 0x134423280550095 0x1a34121867f001a 0x12e026801b0046 0xdf402ac46500d9)) (q (w 0x12c7ce80090abe 0x19fc00084d1009a 0x6c011868d0486 0x15842318d4e8097) (w 0x12c2b78df514fe 0x423280230cfe 0xf02011c00d0036 0xf147bc88070832))) (q (q (w 0x157c303802b0cd2 0x15415a837d053a 0x62025c00109a2 0x9400d800100d6) (w 0x24025404d8c3e 0x400c804d1f3a 0x7da025c01b001a 0x102c019404d82ea)) (q (w 0x12e4026837704b6 0x181c644855f0ac2 0x34000804b00a2 0x3ca025c01b0046) (w 0x12c45d183d11136 0x2004405874b0f4a 0x181c6448d5909ca 0x1344025857100a6)))))))) (q (q (q (q (q (q (q (w 0x8c00d80010032 0x714121404b8c3e 0x12e011801b0096 0x134473f803f0cd1) (w 0x90c00681d9004a 0x12c2b784a318b6 0x101201fc0090036 0x2bc430882570aba)) (q (w 0xb7c02380c30d16 0x128c62d8023007e 0x8e00d804b0ade 0x316c011802d01d9) (w 0x6c025856f0946 0xb62b882068047 0x11a468a82bb1771 0x201c3c0871d08d6))) (q (q (w 0x119400684d10cd2 0x34046ed40238046 0x1ba404a403f9202 0x45c22383df0eea) (w 0x291c62783f10832 0x62c5b684b10966 0x1e043c6874b0f4a 0x201c400880b1792)) (q (w 0x134433482b10776 0x2400d80010032 0x8c268803f0046 0x34046c3403f801a) (w 0xd2a025c9010202 0xef2026c47b1b6a 0x1b441ef80950542 0x1484422804d02ba)))) (q (q (q (w 0x317425884b31746 0x28b42358b6d1b6a 0x1e043c6874b0f4a 0x28c440388011016) (w 0xfc30f804b09a2 0x6c00080190012 0x390201fc023001a 0x16942d1866b07a2)) (q (w 0x96c06d868704fa 0x310c54685f709ca 0x12e34680010032 0x852026c0171891) (w 0x14e626806904b6 0x1344025804d1f51 0xfc011800d0036 0x3a41f28acc8097))) (q (q (w 0x237a026c5290b6e 0x242412188f500fa 0x400c84d1009a 0x72026c00d0036) (w 0x763c086d1053a 0x28c448485bb1255 0x1344294801d100e 0x8fc0738e56803b)) (q (w 0x15636c84e909da 0x2bcc56685b70ed9 0x339474e406989a2 0xb7c023813d03fa) (w 0x31fc0d98d1500be 0xa8c48480e900de 0x15ec24b8069053a 0x1194294804d003a))))) (q (q (q (q (w 0x8c01f804b09a2 0x6c0008019001a 0x61402a8d7c803b 0x70c56283af00c6) (w 0x14b43d787290f4a 0x32406088db0a5e 0x249c5f588f10172 0x380c03488071016)) (q (w 0x30c42db82111e72 0x212c4ab829d1462 0x12c268801d120a 0x34011803f08ee) (w 0x3600d80010032 0x1a3401d86af0c09 0x76355883a8037 0x31f411c822505e9))) (q (q (w 0xee08d876c8047 0x18ea01fc21111d9 0xb0a023c59d1552 0x3ee4122404b8142) (w 0x1561ba81f4809b 0x325202fc23918fa 0x279419287c71026 0x172031c03d05ce)) (q (w 0x9c46a88ff0e1e 0x1ae6a3844c80d3 0x27c0358a211025 0x114c6fe801900c6) (w 0x343e380690262 0xa8c0924063807a 0x1bac25980951e0a 0x1d2c33b8315048e)))) (q (q (q (w 0x2f22034c6691002 0x134c478406b8322 0x3449a88210416 0x1be307825a80db) (w 0x6203ec00d1269 0x1364109408f88a6 0x23bc00088f88123 0x21fc71a82d6812f)) (q (w 0x2ae10889088143 0x36f416f80510a21 0x2ffc5b588e5119e 0x943ed87a5186a) (w 0x28c40b688091016 0x187c00688ff098e 0x23fc04784450b6e 0x2402058c8fd001a))) (q (q (w 0x1e3423c80c388a2 0x44818a31100e 0x187c05889051d8a 0x2c647e800d11fe) (w 0x1a206dc577089d 0x12c4142813f083a 0x3a600382b70966 0x2a5c14285eb00d1)) (q (w 0x1d2c0e080e881db 0x201c400871d13e6 0x24341f084c70cd2 0x2394250890318b6) (w 0x3c600688ff01b6 0x3a63348a8301d1 0xb7c47280f10155 0x3447f40f188a6)))))) (q (q (q (q (q (w 0x15a4108800481ff 0x128441088e50cb6 0x2ec061400581fe 0x1448288330177) (w 0x23946dc85c10b86 0xeea061c0ff1042 0x14c480810f870e 0x2a34481809f09ca)) (q (w 0x30c486800102e6 0x208447285810416 0xea407f84a10cb6 0x2aa002c005120a) (w 0x239400288fd0aea 0x3fc25088210cb6 0x12840788660800b 0x2ec47e40ab81fe))) (q (q (w 0x15a42ba890d120a 0x170c2e089090d1a 0x3fc4198db90422 0x2ee47280ab000a) (w 0x15dc18b80b11211 0x2ac32a80ff0176 0x114407f4005800a 0x2f24263808e8157)) (q (w 0x1034006819311fe 0x1600288cf0156 0x772047c2770a49 0x2ae2948a7b039e) (w 0xc82058c9a9034a 0x28a449d407780ee 0xbb40bd80a08177 0x28619386030482)))) (q (q (q (w 0x192448a83250fe1 0x2542061c01912a2 0x3d2078c019046a 0x9b40b280a3027e) (w 0x1ccc15982e91bbe 0xa7c3a187410e3a 0x23e707808e8147 0x3a6a07ac14b05e1)) (q (w 0xc3c11f40ff8d26 0x44e0a582f68223 0x289402040c7818e 0x45618c8cb88083) (w 0x18603086a71931 0x254432583350fe1 0x5ec0aa41178032 0x3ee431886928237))) (q (q (w 0x185c019859d14da 0x642e589c30472 0x47e0618607002a 0x261c767837b0505) (w 0x13dc27a87ef13e6 0x211c4fa81770c96 0xa9418d801912a2 0x172c11c8114824b)) (q (w 0x45652680f1122a 0xc742de85bf01f1 0x19d44a786670cd2 0x329c2e885f509ea) (w 0x288c4f985cb1a8e 0x4943f887ef122a 0x15342c388470c96 0x454481801912a2))))) (q (q (q (q (w 0x27cc0cd40f992a6 0x3e4181864b0fde 0x47c00c895112a6 0x4560a7801081f3) (w 0x30c63e8f5702f6 0xe9c27b8d468187 0x356c1928c63122a 0x26a43f88a23108e)) (q (w 0x1fbc4f980590fee 0x254c00c89510c92 0x253a08fc0f91296 0x47c34585f712f2) (w 0x19243f88a230186 0x240a061c01912a2 0x3c448a832701a2 0x47c06180f91296))) (q (q (w 0x644a8864b0fde 0x326411b825a8033 0x6409840c39cce 0x1060208b068033) (w 0x2532068c2a304a5 0x6602081170032 0x812020c0a50095 0x361419b822b086e)) (q (w 0x12e18985050a42 0x11c31b856b1579 0x12dc118859b0532 0x84c6434047878e) (w 0x3c601e8966814b 0xcea07cc09f1239 0x24c208bc18b062a 0x174464c825b18ba)))) (q (q (q (w 0x22cc05780190aaa 0x3ef449a80790396 0xb6c19382d101a6 0xc9c7de89350a52) (w 0xd3460d411f801a 0x1e345ce811f0d22 0xb6c6518665100e 0x3449c85b7015e)) (q (w 0x6444f98068823f 0xa145e488010bde 0x24d401e870f0cd2 0x328c00c82e70212) (w 0x784006811f015e 0x422034c2db023e 0x23aa084c327038a 0x42449c80690422))) (q (q (w 0x2d04074411f801a 0x19a440089f30e96 0x2bc00c8ca30e1e 0x47c01e8069001a) (w 0x47e645857e80d3 0x38f4098825f0045 0xfc08f808104ce 0x187c00c80690c8a)) (q (w 0x1694133802a8047 0x1144011411f80d2 0xf43b9811f00d2 0x8e034845105f6) (w 0x3b2092c45100d1 0x70447988cd031e 0x27cc26380e9098e 0xbec09280090e96))))))) (q (q (q (q (q (q (w 0x1a401185690446 0x323440587a51002 0x3a600c803d023e 0x15a407487831c95) (w 0x4c2011c0690046 0x1a401e80091a8e 0x323440089f308a2 0x5bc03480190b4a)) (q (w 0x320c70540e980d2 0x200440589f30f4a 0x64263803d15ca 0x294c3cf84c70952) (w 0x82c27580190056 0x6403482b901d2 0x3d02074c03d0046 0x1a442638d2d1796))) (q (q (w 0xf403480e90092 0x349a011c0230032 0x20243a087c91382 0x874015887b14a6) (w 0x2ef43b982dd018e 0x29340f9845100f2 0x9400c832700d2 0x3242024c0230212)) (q (w 0x3262074c1af0226 0x3da076cccd02fe 0x1e416e80ed08a2 0x424193806901d2) (w 0x120400840ed8046 0x7bc64887f3029e 0xc9c02480ed05ae 0x1a409880230212)))) (q (q (q (w 0x12609880688023 0x3d5c0a7825f00bd 0x44024805f98fa 0x4c2008c023064e) (w 0x4416d80691cc6 0x53c73440118046 0x344401e402380ca 0x1a422980108093)) (q (w 0x1a60958f1c8023 0x38f2024c0090091 0x183401980ed951a 0xc0c12f80490c2e) (w 0x114411c801508a6 0x15409884fd0b4a 0x114c098823909fa 0xcc0768038802b))) (q (q (w 0x5e400880690806 0x115411280670436 0x4c400a82ef08a6 0x4c4229805e802b) (w 0xfbc3004015802a 0x1c3c5e94033868a 0x328c0088005007a 0x3400a8039815e)) (q (w 0x1460288b408093 0x1560af830f03a5 0x2c0406586d501cd 0x17e0838ed70082) (w 0x14449a829d1bdd 0xa74334880717d6 0x2bc6518011000a 0x5600a800d0092))))) (q (q (q (q (w 0x8dc25b845f036d 0x10cc10685648093 0x1fc65b8cbd0c7a 0x309c34684390c52) (w 0x2352028c5690bfa 0x24c40048b8514fe 0x1f6c5ba88eb005a 0x326c0b688091242)) (q (w 0x14401289390b52 0x4400280391946 0x5449b80af0032 0x14ac46e4039801a) (w 0x19e3c68dd10da2 0xa7400c84c707d6 0x202c3d288070012 0x1400c802b191a))) (q (q (w 0xe41f680150022 0x235a034c01507e6 0x1144034405d80ba 0x114401c40698072) (w 0x32e0158a5280ff 0x1b442958c5f11e5 0x1dcc6468807053a 0x940348011000a)) (q (w 0x114c00c807f002a 0x27e401e407f8072 0x4400284a118b6 0x20044f985690072) (w 0x39e03f84c70cca 0x287414e80670169 0x54008800505c2 0xf42b480690072)))) (q (q (q (w 0x131c332880700a2 0x62028c0e700fe 0xe4028806988a6 0x1f6201cc0150056) (w 0x2dfc63d86250da2 0x5462180251272 0x44002829d0072 0xf40158a7880a3)) (q (w 0x540088005002e 0xea414e81da802f 0x9449c8c7b00a2 0x640088005002e) (w 0x5449b883f015e 0x11440068039126a 0x127c5e383ea802f 0x5c34680030002))) (q (q (w 0xcb4263806c80a3 0x4400080190d1a 0x5c01c8941002a 0x1fe1888d1080db) (w 0x14104806d007a 0x25542d680170022 0x249a036c0150072 0x23c43ed8a7f167a)) (q (w 0xb8c06a881711b6 0x440028311075a 0x255c2d380251282 0x82400a895500da) (w 0x249a05ac039002e 0x54012894107fa 0x3560008039002e 0x4424e84750659)))))) (q (q (q (q (q (w 0x401c80171282 0x35432280b501e2 0x2d432280f100da 0x1b40128957146a) (w 0x1b601c801512aa 0x1f24132874b00ad 0x1f5c1eb8c7f054e 0x131c0ed88091002)) (q (w 0x25c5188a53078a 0x23cc417897b0756 0x1427181eb11da 0xe46218011002e) (w 0x15e0368465002a 0x400c85e90f7d 0x1db44208ba501ba 0x15c4a2840711ea))) (q (q (w 0x310c0088017000a 0xe400a802500da 0x224a02bc0151126 0x361c6464097802a) (w 0xe46218011000a 0x15c1f980970032 0x2e746d74057802a 0xc44553863f102a)) (q (w 0x5c0088005007a 0xea400a80391886 0x11e204bc06d070e 0x400c80cb0f16) (w 0x1b600a806d012e 0x540158bad01e5 0xf453c8068812f 0x44002806d012e)))) (q (q (q (w 0x1b602b80150056 0xac008807f0009 0x1fe00b8009002a 0x2eb46468c9f0e35) (w 0x1fc07880010032 0xac01c80110c8a 0x36c00b8009002a 0xf2036c05700da)) (q (w 0x44002805100ba 0x5c02b80db0012 0x36e4476405180da 0x54015806d00a2) (w 0x328c5954017802e 0x310c0578011000a 0x5401580170072 0x17dc228801a8023))) (q (q (w 0x50a00ac011151a 0x27c1528c430056 0xb1459d40178022 0x1f6c090811d0bba) (w 0x2024698816d06d6 0x127c08085b718fe 0x27c00080191a02 0x251449188430022)) (q (w 0xae400b801508a2 0x9c6518daa802f 0x4404f845111d6 0xc24469401b801a) (w 0x64273810f09ce 0xc5e440398002 0x146000868d093e 0x64c028834f1289))))) (q (q (q (q (w 0xe6000803911ae 0xe4104830911b5 0x12fa01cc0010032 0x27c3468003064a) (w 0x441cf40038022 0x27c77084c880a3 0x2ab202bc00d0022 0x24290405d9bd2)) (q (w 0x202c3d288d50326 0x2502036c00d0cd2 0x6203fc8db153a 0x50450640978002) (w 0x1a340068011013e 0x128c67f8efe815f 0x9c00680af0936 0x4404f83250f16))) (q (q (w 0x2f242728104815f 0x23540c980570d1a 0x6425280f1015e 0x19a4403871d0c8a) (w 0x9c6518011013e 0x34b401c40af801a 0x19ac3528806816b 0x6c05a80150056)) (q (w 0x2eb40088c5b0aee 0x64263868d015e 0xe1c00140158002 0x1420f807f002e) (w 0x124c25080391562 0x27c5d6868d002a 0x144001c0af0022 0x27c1928d12802b)))) (q (q (q (w 0x18a01cc0090022 0x5406d80390926 0xe0578003007a 0x334400c84590215) (w 0xc9418588131b9e 0x279401e8011013e 0x30ea00ac011013e 0x19ac403880d00ce)) (q (w 0x14624841f0206 0x642638011013e 0x5845d683010002 0x15a400a868d1aa6) (w 0x1afc14940398006 0x15a45d68d530072 0xe600180150d1a 0x131c16e80ad00d9))) (q (q (w 0x5465e80010032 0x80447540638006 0x15c629880505be 0x1c9c3a08063000a) (w 0x27c01c8325000e 0x64263800d0022 0xc00a8cbd0002 0x1dcc44981be8007)) (q (w 0x73400180250002 0x4c43c1808b0caa 0x23a2003c00f0022 0x202c3d28b6b0422) (w 0x90c2638669007e 0x400c8003000e 0x70c1838188800f 0x2fac01d89e1019e))))))))) (q (q (q (q (q (q (q (q (w 0x1e94403871d053e 0x19a440686ad1016 0x37940088003013e 0x131c33488010e96) (w 0x1c14787730012 0x4404f80010032 0x2512003c0510006 0x27c46b88ed0136)) (q (w 0x3aa2007c0030022 0x11fc06b8379038e 0x13e40148de30716 0x1c743c687a50f12) (w 0x10ac3a187470e06 0x64c61580351482 0xd44008809f033a 0x27c00080190dfa))) (q (q (w 0x3c00380030022 0x334469c807a802b 0xc008809f007a 0xe346f1808c8053) (w 0x2e3c21587a50e86 0xd429487490da2 0x23c446688f50326 0x400c8015105e)) (q (w 0x4404f829f0052 0x3c0ce80070006 0x230c72a8220801f 0x14d412982610452) (w 0x48c14f86d10a66 0x3794259801d0242 0x1f6c40387af032e 0x19a4400874b1012)))) (q (q (q (w 0xfc2638011013e 0x3c3400480030486 0x90c02880010032 0x27c003800f0446) (w 0x62003c0030022 0x1a44004c0011bf6 0xfb41048927088a 0x3eb2007c0031042)) (q (w 0x27c4a088db1e66 0x2407840158022 0x8244938015088a 0x2f9c322800f05f6) (w 0xbec0018957000e 0x31d404f4015800e 0x2c200ec0150022 0x10fc3c5878f087a))) (q (q (w 0x400c803508f2 0x362c0c9842101e2 0x1db44958945080e 0x4404f8645003a) (w 0x2f9c0ff82b90006 0x1e00a800705f6 0x235a00ac71d0131 0x1b200ec29f1c02)) (q (w 0x1c651828f000e 0x3479d40298956 0xa400c8001007a 0x1c008809f051e) (w 0xf417d87d28053 0x2dfc0048011013e 0x24c40ce80290006 0x23a004c007001a))))) (q (q (q (q (w 0x1e8415984cf055e 0x1c8c35689a51352 0xd432186cd0da2 0x24d446a8d050326) (w 0x6740068939107e 0x9c00c829f0006 0x4404f80070012 0x24c4038801c8053)) (q (w 0x64008809f0052 0x760038009004e 0x24d41c38d05171d 0x248453f870c8053) (w 0x344988cff0052 0xa7c0048027003a 0x1e008809f000e 0x3b3400180110499))) (q (q (w 0x260038921092e 0x1a00dc01b000d 0x153400d401d88a2 0x14a42638abe8037) (w 0x14440008019053e 0x24249801b05b6 0x69c0038011013e 0x7449c4009800e)) (q (w 0xc943a0401b8006 0x3cac00a87428053 0x24d414f84bd05f6 0x27c004801b003a) (w 0x1e00680070022 0x1ecc2ed85290291 0x13ac619881b0d5a 0x104c62480270032)))) (q (q (q (w 0x441da8007007a 0xb44f240098006 0x3be40048011013e 0x26008809f13ca) (w 0x24001857b0869 0x26008809f13ca 0x3b84159805500bd 0x1c7439486ad08a2)) (q (w 0x131c4f68807101a 0x1c6248005001a 0x24000801908ee 0x23aa004c011013e) (w 0x3426389390332 0x4404f83050006 0x400c8007000a 0x410b8056802b))) (q (q (w 0x301a00dc451000e 0x272c3d285850146 0x1d1c0c9805d0232 0x764908f1911aa) (w 0x3c3c60e85191471 0x290c12880a306fa 0x4404f8c0719a2 0xb600380050b9e)) (q (w 0x377c17480c104c5 0x1ab41598d6d057a 0x206c38e87330eb6 0x161c01688151026) (w 0xdc2e7801907e6 0x742b88dd711a6 0x104c10b8003076a 0x24228801b007a)))))) (q (q (q (q (q (w 0x27c00380051892 0x114400a40098022 0x1f400480510012 0x35cc02f400988a2) (w 0x203479c87290d5a 0x3412a8ee1100e 0x1c00284771946 0x1144004854d004e)) (q (w 0x27a004c011013e 0x33200ac0110052 0x2afc69882790a5e 0xa441468e45098e) (w 0x3a8c19c81eb105e 0x6462480151ae6 0x41f48005060a 0x24008809f000e))) (q (q (w 0x8ec0e840158006 0x5600a80508037 0x38407183050035 0x20d440a878d044e) (w 0x67455a881b0d5a 0x3b2c51f801503fe 0x27540dd87291892 0x14008809f0e3a)) (q (w 0xd940b4401b800e 0x29fc36c810d1246 0x20d47068277030a 0x1ab46b98ed71e1e) (w 0x16c40d89cb05be 0x28fc3b08015111e 0xc1415980410172 0x1c744ea81bb0386)))) (q (q (q (w 0x3b2c04f8d3501a6 0x140088c490e52 0xc00d8945000e 0x2400a810b0012) (w 0x207c02685a28037 0x1744012825105be 0x301c10e88d7030e 0xba45a48b9f14e2)) (q (w 0x6c39a8743102a 0x540048c490006 0x14008809f060a 0x7a400c401b800e) (w 0x191400d80f10002 0x542b88df0803b 0x33dc0e5819d0f1a 0x14182801d0e52))) (q (q (w 0x96008809f000e 0x3a013c19d1515 0x1b442a7807d062e 0x5462482df004e) (w 0x4001800907d2 0x33dc322801b01e2 0x14182801d0e52 0x94008809f000e)) (q (w 0xc6f788da8007 0xc146248045004a 0x4404f801d0e52 0x2c02001c007000a) (w 0x1418288d70052 0x24008809f000e 0x5c4a0400f8006 0x3449883ed062e))))) (q (q (q (q (w 0x3c4001800f05be 0x1c00286450036 0x2382001c0150012 0x192c002c003188e) (w 0xa1a003c019144e 0x3fa004c2370646 0x45417b400d8006 0x4618c800f85e2)) (q (w 0x105411e80650165 0xc71f895e802b 0x6e2148638802f 0x224c76183d5002d) (w 0x46c64c85d10bfa 0x400c80650026 0x18200bc327149a 0xbc40a780130236))) (q (q (w 0x4c405b8017047a 0xc9c0008a4d082a 0x288c01740178006 0x2c1a00ec6490fe2) (w 0x744af89590f76 0xbdc0bd8c990ba2 0x7e462181af001e 0x72c0008019002e)) (q (w 0x3e001832705ae 0x1da00bccb31f49 0x74c3e4826b08ae 0x199c5ea81931012) (w 0x27744ac8cf511c2 0x400c866f12be 0x201c52586490006 0x2c0ac802b191a)))) (q (q (q (w 0x6464c85d10c06 0x7b417382b90002 0xc9c16882d905ae 0x5e2e68016803b) (w 0x96c050801b0581 0x83466e801d10fe 0xb4416b81e5002e 0x8c0094017864e)) (q (w 0x105400b8481016e 0xb5c00781ed03ca 0x3d2007c3270002 0x257a00ac415002a) (w 0x8740d0800317aa 0x32642e880010022 0xc9c10782d9091a 0x164c76088f2802f))) (q (q (w 0x310c32487f10f8a 0x1744301889302fa 0x139423f401b8006 0x6c3f78c991556) (w 0x118c0b58bbd0c92 0xb9407580ef0d2e 0x5c10e81ad01a6 0x5407480790022)) (q (w 0xc0008327001e 0x1ebc0e080928023 0x277447b8667100e 0x400a80170022) (w 0x3e0018327001e 0x31c13f84311931 0x3c0008089064e 0x406382330c5a))))))) (q (q (q (q (q (q (w 0x460078089064e 0xbdc05b814f0025 0xb5c0f7827b05e2 0x400780850022) (w 0xc349400f864e 0x1a2c18180048023 0x19a2002c0010032 0xc0008a2319ea)) (q (w 0x142728b808027 0x33d4009879f11c2 0x1600185f70002 0x201c3c0815708d1) (w 0x33d4228893b0cd2 0x12c2009c0030002 0x400c83cb19ea 0xcc2a140158006))) (q (q (w 0x161c00189470796 0x1ebc17385c5027a 0x5440587a5100e 0x1d2c1e584b30152) (w 0x2b3400c8c8d1002 0xc2d2800119ea 0x30c0b8825a802f 0xa74485401b9932)) (q (w 0x17dc56680170036 0x42d28cf50b8a 0x2b0400540178006 0x14c318800b8092) (w 0x5c2948959134e 0x6e00185f70002 0x17dc1e58aaf128d 0x352c300401d8006)))) (q (q (q (w 0x742b5892d014e 0x251c1e580150966 0x14a429689590036 0x1e343a587a5002e) (w 0x33d440388011016 0x400c8587191a 0xb9c2e2813d0b4a 0x400c84230006)) (q (w 0x328c00340178b4a 0x292c32380048037 0x642d28c8d100e 0x108c00c40058002) (w 0x2fc47b401d8002 0x5c48e85a51626 0x14a440083d30006 0x1400e8959191a))) (q (q (w 0x5c2d280010032 0x1cc24540058006 0x108c001895919ea 0xe2c13786dc803b) (w 0xab423d847f01ca 0x1b4415f878b0316 0x294c5e488071002 0x251c1e58c8d0a52)) (q (w 0x215c48e895919ea 0x7415c80fd0846 0x642d28017000a 0x2f2a00ec0030002) (w 0xc67a88e10796 0x64002801d0846 0x26f2002c5a50002 0x18c422f8e4b09c2))))) (q (q (q (q (w 0x171c00b8005039a 0xb2400c40058002 0x36ac47b40178002 0x33cc00b891d19ea) (w 0x19a200ec0030002 0x8e67a801504e6 0x5c012c0030002 0x167400e81af0c5a)) (q (w 0x1409d83d10bee 0x400b8022803b 0xc002813b07a2 0x32641ab833c8047) (w 0x269c12d8cab0016 0x741bf84b70046 0x2e00285f70002 0x143422884990035))) (q (q (w 0x1a2c18180011336 0x1ddc003401b84b6 0x2742288ca30606 0x1a00ec0010d16) (w 0x1144651801d01de 0x160c316837f0036 0xc0c00580050002 0xc2fb825b0d16)) (q (w 0x8bc212839c800f 0x17dc31686590b36 0x17dc345809d000a 0x6c1ff8638803b) (w 0x18b4117859b0532 0x1400e89b10c5e 0x1c2fb825b0d16 0x1c1bf862c800f)))) (q (q (q (w 0xe72003c5f7000a 0x160c2cf8639049e 0x17dc1cb842d084e 0x6e001800b000a) (w 0x328c514800300e9 0x6c2da809d08a2 0x412d868b000e 0x78a003c00b0bee)) (q (w 0x1c04485f7010a 0x6e40eb81a8800f 0x8ac125821f0556 0x149c2748775014a) (w 0xd9c06280bd028e 0x11a469e81931702 0x2fc47082eb1a0e 0x14a442b893b07a6))) (q (q (w 0x201c3c0880112b2 0x2474334880b0f4a 0x96a00dc0030752 0x1c2fb8c990012) (w 0x14a463b890a8013 0xc334880712b2 0x114400d8012803b 0x187c67a801d0012)) (q (w 0x1c00580010032 0x92003c0170006 0x64164859b07a2 0x1c00285f70002) (w 0x2ab410c83308003 0x28cc235847f1b86 0x62c3c0878d13e6 0x2f2440388010326)))))) (q (q (q (q (q (w 0x8aa002c4d10cd2 0x12003c5050432 0x407889470796 0x24ea004c0031276) (w 0x12a005c003158e 0x2e9c16b88f70396 0x1c0c3d288e101de 0x2f24403880b0326)) (q (w 0xc0c03588570cd2 0xc556890b0cee 0x1e043d280de8027 0x134433488071016) (w 0x4078800b0026 0x2e001893b09a2 0x13ac009c4590031 0x4004800b01e2))) (q (q (w 0x2e00189588013 0x24ea00bc00311c1 0xc4a3401b8006 0x8e001892c803b) (w 0x258a012c0030d1d 0xc48540278006 0xae001895e8053 0x23da016c00310ad)) (q (w 0xc06c402f8006 0xd600183b68067 0x277201bc0031e9d 0xc1a340398006) (w 0xf600180fa8077 0xf2a01fc0031b19 0xc05d40418006 0xe001857c808b)))) (q (q (q (w 0xeba010c02106e1 0x20c00c4049931a 0x1361f380188097 0x62028c1350031) (w 0x4dc00c4053825e 0x15632083ce8033 0x13e0c8818b009d 0xa202bceb30051)) (q (w 0x3e14e80f9001e 0x8c01380410791 0x318c26b8e1680b7 0x10e2f1804280bb) (w 0x62026c04d0b35 0x66029804d1062 0x442026c4cb1599 0x1442fc4053861a))) (q (q (w 0xa8406840198032 0x847a3854680a3 0xdc33a40218546 0x12cc175809480bf) (w 0x1d343d2846b0dda 0x204c40c8781058e 0xa433b8275102a 0x3c4275802d006e)) (q (w 0x3041404061898a 0x82031c46d0762 0x1d6c3a78d5b1d4e 0x863d689fd1446) (w 0x12a007c29f001d 0x169418180191eae 0x11433384c7028a 0x20fc01e8001127a))))) (q (q (q (q (w 0xc944888a231496 0x666f686470fe2 0x3c402080050039 0x6340308012800b) (w 0x2401f856b000a 0x4c002403d8036 0x1e0401e80231aaa 0x6c2688669100e)) (q (w 0x2fc00e40058032 0x2ed436b805f005e 0x3c4002800b0006 0x1ebc004802b0072) (w 0x3b9400b880113e6 0x134433488070f02 0x132001c0190036 0xfc0018097001e))) (q (q (w 0x6400d80090072 0x37b46af89388007 0x15403140058006 0x1eb452c89fd0042) (w 0x7c2db86651d4e 0x9c00d802d1446 0x308a004c0050006 0x4e11f80430d9e)) (q (w 0x11ba00bc1c31cd5 0x84c024836f0182 0xd9c13040198122 0x324390846f0546) (w 0x4a00cc01909b6 0x1e0400c87910356 0x201c0dd81c30f5e 0x1f5c40989790986)))) (q (q (q (w 0x6c01680090e82 0x3c400180270b6e 0x3c5644009800a 0x30c40114013807e) (w 0x7e04b84cb079a 0x94c02986ed0969 0x14b46298a3b03ce 0x30402681df0502)) (q (w 0x15c14e8ca90192 0x844017801f0052 0x6437c80130c0e 0x1ebc2a6802d1c5e) (w 0x1f6c394871d0f02 0x5c400874b1012 0x25c2658665100e 0x9c2db801b0012))) (q (q (w 0x6a004c0050006 0x28dc15d80971a7a 0x199440387af0f02 0x2c29485b718fe) (w 0x9c00d80970996 0xc0028009006a 0xc16480688007 0xc4195800c800b)) (q (w 0x19a426380688013 0x318c109400d9446 0x7c200bcd5b195e 0x174406843b0d5a) (w 0x8fc2e881e7002e 0x19e43398007009e 0x170c2d2850500b2 0x114400140198b82)))))))) (q (q (q (q (w 0x14426a8acc8037 0x2ac1a0838b009e 0x6ec14a8b9d0d5a 0x1c4c403880d0386) (w 0x8b46dc86670986 0x2ab410c8019000e 0x14a430f80590a0a 0x17c441a8b38800f)) (q (w 0x5c08b823f0626 0x2e7451186ad1f1e 0x1c40a88131036 0x11c01c40078a52) (w 0x1e345f640178b4a 0xcc403839105ae 0x5c6dc8667005e 0x1744181803701f2))) (q (q (w 0x3c45848a7119a2 0x2c00e8041004a 0x5c0068812802f 0x6c020801d000e) (w 0x14078802d0006 0x6c40984007804a 0x19cc01480f90102 0x11440208aad19a2)) (q (w 0xbc2db84c30366 0x25e440089f30422 0x1c00180f1004e 0x3c5664007800a) (w 0x25c26380010072 0x140038001007e 0x3614f8acc8003 0xefc2da806f0075)))) (q (q (w 0x104428e400f9156 0x545d183ef068a 0x3407c800f0082 0x131c29488c7010e) (w 0x201c5ce87af0b6e 0x20043a588090fb6 0x25c518880b0f4a 0x2402d400d8b0e)) (q (w 0x3400581cd172e 0x4401385b7012e 0x11946dc802f0026 0x28c440085b70006) (w 0x1c04b8001004e 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h90 h105 h114 h122 h123 h125 h126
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
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u62 (R u32 (R u26 Z1494 26) 32) 62)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2227492 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,(R u70 Z1938 70),Z2839⟩,⟨⟨(R u71 Z309 71),Z3961,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3247⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4067,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2398,Z3509⟩,⟨(R u71 Z732 71),Z1749,(R Z2696 u114 114),Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3897,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,(R u7 Z1977 7),Z2863⟩,⟨⟨(R u1 Z370 1),Z3985,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u26 Z1225 26) 57),Z2265,Z3327⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,Z1560,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3569⟩,⟨(R u1 Z800 1),Z1789,(R (R Z2751 u113 113) u125 125),Z3760⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,Z1057,(R u48 Z2022 48),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z431 26),Z4007,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R Z1344 u28 28) u59 59),(R Z2326 u125 125),Z3378⟩,⟨⟨(R u6 Z642 6),Z4126,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u32 (R (R Z1613 u28 28) u30 30) 32) u64 64),(R u50 Z2560 50),Z3615⟩,⟨(R u50 (R u26 Z860 26) 50),Z1839,(R u62 (R u50 Z2770 50) 62),Z3792⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3941,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u121 (R u105 Z2109 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z490,Z4029,Z490,Z490⟩,(R (R Z1422 u90 90) u96 96),(R (R Z2379 u112 112) u126 126),Z3433⟩,⟨⟨(R u7 Z695 7),Z4161,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u50 Z1696 50),(R (R Z2642 u113 113) u123 123),Z3654⟩,⟨Z923,Z1886,Z2814,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u28 28) u52 52),(R u70 Z1949 70),Z2844⟩,⟨⟨(R u71 Z313 71),Z3969,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z560,Z4073,Z560,Z560⟩,(R u32 Z1537 32),Z2422,Z3515⟩,⟨(R u48 Z746 48),Z1757,Z2706,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),(R u71 Z1993 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3991,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),(R Z2272 u112 112),Z3335⟩,⟨⟨(R Z604 u5 5),Z4108,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1575,(R u57 (R u50 Z2490 50) 57),Z3575⟩,⟨Z814,Z1799,(R u62 Z2755 62),Z3764⟩⟩,⟨⟨⟨Z188,Z3922,Z188,Z188⟩,(R u6 Z1069 6),Z2043,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z440 26),Z4013,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1353,(R u48 Z2333 48),Z3385⟩,⟨⟨(R Z656 u30 30),Z4131,(R Z656 u30 30),(R Z656 u30 30)⟩,(R u1 Z1653 1),(R (R u50 Z2566 50) u58 58),Z3619⟩,⟨(R (R Z897 u90 90) u114 114),Z1848,(R (R Z2800 u114 114) u126 126),Z3806⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3945,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,(R (R Z1450 u30 30) u61 61),(R u48 Z2384 48),Z3441⟩,⟨(R u7 Z704 7),Z1704,Z2678,Z3661⟩,⟨Z929,(R Z1900 u69 69),Z2819,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u7 Z1962 7),Z2849⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3973,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1178 32),(R Z2221 u123 123),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨Z577,Z4079,Z577,Z577⟩,(R u32 Z1541 32),(R Z2430 u112 112),Z3524⟩,⟨(R u48 (R u32 Z755 32) 48),Z1769,(R Z2721 u61 61),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1039,(R u71 Z2000 71),Z2896⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3995,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R (R (R (R u26 Z1291 26) u28 28) u30 30) u58 58),(R (R Z2297 u41 41) u61 61),Z3351⟩,⟨⟨Z618,Z4113,Z618,Z618⟩,(R Z1581 u96 96),(R u57 Z2499 57),Z3589⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1823 u44 44) u52 52),(R u50 Z2760 50),Z3780⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3930,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),(R u121 (R u105 Z2093 105) 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z472 u90 90),Z4018,(R Z472 u90 90),(R Z472 u90 90)⟩,(R (R Z1371 u89 89) u123 123),(R u62 (R u48 Z2341 48) 62),Z3410⟩,⟨⟨(R u70 Z670 70),Z4137,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1673 65),Z2613,Z3629⟩,⟨Z903,Z1852,Z2806,Z3824⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3951,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R (R Z2143 u44 44) u58 58),Z3231⟩,⟨⟨Z516,Z4042,Z516,Z516⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2388 48),Z3456⟩,⟨(R u71 Z717 71),Z1715,Z2682,Z3670⟩,⟨Z937,(R u6 Z1918 6),Z2824,Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,Z1002,(R u7 Z1971 7),Z2855⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3979,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1210 u96 96),Z2258,Z3319⟩,⟨⟨Z583,Z4085,Z583,Z583⟩,Z1546,(R u48 Z2439 48),Z3563⟩,⟨(R (R Z791 u96 96) u112 112),Z1778,Z2729,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,Z2005,Z2908⟩,⟨⟨Z421,Z4003,Z421,Z421⟩,Z1322,(R u105 Z2309 105),Z3372⟩,⟨⟨(R Z627 u69 69),Z4119,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u32 (R (R Z1609 u28 28) u30 30) 32) u64 64),(R u57 Z2506 57),Z3609⟩,⟨(R u50 Z852 50),Z1830,(R u50 Z2765 50),Z3786⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3934,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),(R u121 (R u105 Z2102 105) 121),Z3098⟩,⟨⟨Z480,Z4023,Z480,Z480⟩,Z1409,(R u62 Z2346 62),Z3424⟩,⟨⟨Z686,Z4155,Z686,Z686⟩,(R u105 (R u65 Z1684 65) 105),Z2627,Z3645⟩,⟨Z913,Z1869,Z2810,Z3828⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3957,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),Z2188,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z524,Z4047,Z524,Z524⟩,(R (R Z1528 u90 90) u96 96),Z2393,Z3500⟩,⟨(R u71 Z726 71),(R Z1744 u114 114),Z2692,Z3692⟩,⟨Z947,(R u6 Z1924 6),Z2835,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z972 u28 28),(R u70 Z1941 70),Z2840⟩,⟨⟨(R u71 Z310 71),Z3962,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4068,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1534,Z2399,Z3510⟩,⟨Z735,Z1751,(R Z2697 u114 114),Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3898,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,(R u7 Z1978 7),Z2869⟩,⟨⟨(R u1 Z373 1),Z3986,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u26 Z1226 26) 57),Z2269,Z3328⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,Z1571,(R (R u48 Z2459 48) u64 64),Z3570⟩,⟨(R u1 Z804 1),Z1794,(R (R Z2752 u113 113) u125 125),Z3761⟩⟩,⟨⟨⟨Z163,Z3919,Z163,Z163⟩,(R u6 Z1060 6),(R u48 Z2025 48),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u26 Z433 26),Z4008,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1345 u28 28) u59 59),Z2329,Z3380⟩,⟨⟨(R u6 Z644 6),Z4127,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u1 Z1644 1),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3616⟩,⟨(R u50 (R u26 Z863 26) 50),Z1841,(R u62 (R u50 Z2771 50) 62),Z3801⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3942,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1113 7),(R u105 Z2112 105),(R Z3103 u123 123)⟩,⟨⟨Z493,Z4031,Z493,Z493⟩,(R (R Z1423 u90 90) u96 96),(R (R Z2381 u112 112) u126 126),Z3434⟩,⟨⟨(R u7 Z700 7),Z4162,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1698,(R (R Z2644 u113 113) u123 123),Z3656⟩,⟨Z924,Z1890,Z2815,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u28 28) u52 52),(R u70 Z1951 70),Z2845⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3970,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1168 32),(R u105 Z2207 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z562,Z4074,Z562,Z562⟩,(R u32 Z1538 32),Z2424,Z3517⟩,⟨(R u48 (R u32 Z749 32) 48),Z1760,Z2712,Z3718⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z1034,(R u71 Z1994 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z391 u41 41),Z3992,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1234 57),Z2276,Z3337⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,Z1576,(R u57 (R u50 Z2493 50) 57),Z3577⟩,⟨(R u65 Z821 65),Z1800,Z2757,Z3775⟩⟩,⟨⟨⟨Z189,Z3927,Z189,Z189⟩,(R u6 Z1073 6),(R Z2059 u112 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z443,Z4014,Z443,Z443⟩,Z1356,(R u62 Z2335 62),Z3386⟩,⟨⟨(R u70 Z661 70),Z4134,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1659 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3620⟩,⟨Z898,Z1849,(R (R Z2801 u114 114) u126 126),Z3818⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3946,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨Z506,Z4037,Z506,Z506⟩,(R (R Z1451 u30 30) u61 61),(R u48 Z2385 48),Z3443⟩,⟨(R u7 Z706 7),(R u50 Z1705 50),Z2679,Z3663⟩,⟨Z931,(R Z1901 u69 69),Z2820,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,(R u7 Z1965 7),Z2850⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3974,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1181 32),Z2252,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨Z578,Z4080,Z578,Z578⟩,(R u32 Z1543 32),(R Z2432 u112 112),Z3545⟩,⟨(R u48 (R u32 Z758 32) 48),Z1772,(R Z2722 u61 61),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R u71 Z2002 71),Z2902⟩,⟨⟨(R u65 Z405 65),Z3996,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R (R u26 Z1292 26) u28 28) u30 30) u58 58),(R (R Z2299 u41 41) u61 61),Z3352⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,(R Z1584 u96 96),(R u57 Z2502 57),Z3591⟩,⟨Z845,(R (R Z1824 u44 44) u52 52),(R u62 Z2761 62),Z3782⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3931,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),(R u121 (R u105 Z2096 105) 121),Z3095⟩,⟨⟨Z474,Z4020,Z474,Z474⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2342 48),Z3412⟩,⟨⟨(R u70 Z674 70),Z4139,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2615 u52 52) u59 59),Z3632⟩,⟨Z905,Z1854,Z2807,Z3825⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3952,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1130 7),(R u105 Z2152 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2389 48),Z3462⟩,⟨(R u71 Z720 71),Z1721,Z2683,Z3675⟩,⟨Z939,(R u6 Z1920 6),Z2829,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3886,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,(R u7 Z1973 7),Z2856⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1213 u96 96),Z2259,Z3320⟩,⟨⟨Z584,Z4086,Z584,Z584⟩,Z1547,(R u48 Z2444 48),Z3564⟩,⟨Z792,Z1780,(R (R Z2747 u113 113) u125 125),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),Z2011,Z2909⟩,⟨⟨(R u26 Z424 26),Z4004,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1334,(R u105 Z2315 105),Z3373⟩,⟨⟨(R Z628 u69 69),Z4120,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u32 (R (R Z1610 u28 28) u30 30) 32) u64 64),(R u50 Z2547 50),Z3611⟩,⟨(R u50 (R u26 Z854 26) 50),Z1832,(R u50 Z2766 50),Z3787⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3937,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R u121 (R u105 Z2104 105) 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,Z1410,(R u62 Z2348 62),Z3425⟩,⟨⟨(R u7 Z688 7),Z4157,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1693,Z2630,Z3651⟩,⟨Z916,(R Z1874 u5 5),Z2811,Z3829⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3958,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z526,Z4063,Z526,Z526⟩,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2394,Z3501⟩,⟨(R u71 Z727 71),(R Z1745 u114 114),Z2693,Z3696⟩,⟨Z949,(R u6 Z1925 6),Z2836,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z973 u28 28) u52 52),(R u70 Z1944 70),Z2841⟩,⟨⟨(R u71 Z311 71),Z3967,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u105 Z2197 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4071,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1535 32),Z2401,Z3512⟩,⟨Z739,Z1752,(R Z2699 u114 114),Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,(R u71 Z1988 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3987,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),(R Z2270 u112 112),Z3331⟩,⟨⟨(R Z601 u5 5),Z4104,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1572,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3572⟩,⟨(R u1 Z806 1),Z1795,Z2753,Z3762⟩⟩,⟨⟨⟨Z164,Z3920,Z164,Z164⟩,(R u6 Z1063 6),(R u48 Z2028 48),Z3052⟩,⟨⟨Z434,Z4009,Z434,Z434⟩,(R (R Z1346 u28 28) u59 59),(R u48 Z2330 48),Z3382⟩,⟨⟨(R u6 Z648 6),Z4128,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u1 Z1647 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3617⟩,⟨Z872,Z1846,Z2782,Z3803⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z2117,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z495,Z4033,Z495,Z495⟩,(R (R Z1427 u90 90) u96 96),Z2382,Z3437⟩,⟨⟨(R u7 Z701 7),Z4164,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u50 Z1699 50),(R Z2645 u123 123),Z3658⟩,⟨Z926,Z1892,Z2817,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z1952,Z2846⟩,⟨⟨Z315,Z3971,Z315,Z315⟩,(R u32 Z1172 32),(R u105 Z2209 105),Z3295⟩,⟨⟨Z574,Z4076,Z574,Z574⟩,(R u32 Z1539 32),Z2425,Z3519⟩,⟨(R u32 Z751 32),Z1763,Z2713,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1035,(R u71 Z1997 71),Z2890⟩,⟨⟨(R u65 Z396 65),Z3993,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),Z2278,Z3339⟩,⟨⟨Z610,Z4110,Z610,Z610⟩,Z1578,(R u57 (R u50 Z2496 50) 57),Z3578⟩,⟨(R u65 Z824 65),Z1812,(R u62 (R u50 Z2758 50) 62),Z3776⟩⟩,⟨⟨⟨Z190,Z3928,Z190,Z190⟩,(R u6 Z1076 6),(R Z2061 u112 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,Z1365,(R u62 Z2339 62),Z3388⟩,⟨⟨(R u70 Z664 70),Z4135,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1661 u41 41),Z2594,Z3623⟩,⟨Z900,Z1850,(R (R Z2804 u114 114) u126 126),Z3820⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3949,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,(R (R Z1453 u30 30) u61 61),(R u48 Z2386 48),Z3445⟩,⟨Z709,(R u50 Z1707 50),Z2680,Z3665⟩,⟨Z933,(R Z1904 u69 69),Z2821,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,(R u7 Z1967 7),Z2853⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3977,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1186,Z2253,Z3317⟩,⟨⟨Z579,Z4081,Z579,Z579⟩,(R u32 Z1544 32),(R Z2433 u112 112),Z3546⟩,⟨(R (R Z789 u96 96) u112 112),Z1775,(R Z2724 u61 61),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1043,(R u71 Z2003 71),Z2906⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3997,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R Z2301 u41 41) u61 61),Z3353⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,(R Z1585 u96 96),(R u57 Z2503 57),Z3593⟩,⟨(R u26 Z847 26),(R (R Z1825 u44 44) u52 52),(R u62 Z2762 62),Z3783⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3932,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R u121 (R u105 Z2098 105) 121),Z3096⟩,⟨⟨Z477,Z4021,Z477,Z477⟩,(R Z1373 u123 123),(R u62 (R u48 Z2343 48) 62),Z3413⟩,⟨⟨(R u70 Z679 70),Z4153,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1679 65),(R (R Z2616 u52 52) u59 59),Z3641⟩,⟨Z907,Z1860,Z2808,Z3826⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3955,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1142 71),(R Z2169 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2390 48),Z3477⟩,⟨(R u71 Z721 71),(R Z1742 u114 114),Z2690,Z3689⟩,⟨Z942,(R u6 Z1921 6),Z2833,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3895,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,(R u7 Z1974 7),Z2857⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3981,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u26 Z1220 26) 57),Z2263,Z3321⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,Z1552,(R u48 Z2450 48),Z3566⟩,⟨(R u1 Z795 1),Z1784,(R (R Z2748 u113 113) u125 125),Z3758⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,(R Z1053 u69 69),(R u48 Z2016 48),Z2910⟩,⟨⟨Z425,Z4005,Z425,Z425⟩,Z1339,Z2317,Z3375⟩,⟨⟨Z633,Z4122,Z633,Z633⟩,(R (R u32 (R Z1611 u30 30) 32) u64 64),(R u50 Z2548 50),Z3613⟩,⟨(R u26 Z856 26),Z1835,(R u62 Z2767 62),Z3789⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3938,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R u121 (R u105 Z2106 105) 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,Z1411,(R (R Z2376 u112 112) u126 126),Z3427⟩,⟨⟨(R u7 Z691 7),Z4158,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1694,Z2639,Z3652⟩,⟨Z919,(R Z1875 u5 5),Z2812,Z3830⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3959,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R (R Z2192 u41 41) u44 44),Z3245⟩,⟨⟨Z527,Z4065,Z527,Z527⟩,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2395,Z3505⟩,⟨(R u71 Z729 71),Z1746,(R Z2694 u114 114),Z3707⟩,⟨Z950,Z1926,Z2837,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u28 28) u52 52),(R u70 Z1947 70),Z2843⟩,⟨⟨(R u71 Z312 71),Z3968,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u105 Z2198 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4072,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1536 32),Z2420,Z3514⟩,⟨(R u32 Z745 32),Z1754,Z2700,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),(R u71 Z1991 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3988,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),(R Z2271 u112 112),Z3333⟩,⟨⟨(R Z602 u5 5),Z4107,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1573,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3574⟩,⟨(R u1 Z808 1),Z1798,(R u50 Z2754 50),Z3763⟩⟩,⟨⟨⟨Z187,Z3921,Z187,Z187⟩,(R u6 Z1067 6),Z2034,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z437 26),Z4010,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1347 u28 28) u59 59),(R u62 (R u48 Z2332 48) 62),Z3384⟩,⟨⟨(R u6 Z651 6),Z4129,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1650 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3618⟩,⟨(R (R Z896 u90 90) u114 114),Z1847,Z2783,Z3805⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3944,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z2135,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z496,Z4034,Z496,Z496⟩,Z1428,(R u48 Z2383 48),Z3439⟩,⟨⟨(R u7 Z703 7),Z4166,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u50 Z1701 50),(R (R Z2646 u113 113) u123 123),Z3660⟩,⟨Z928,Z1895,Z2818,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1958,Z2847⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3972,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1174 32),Z2214,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,(R u32 Z1540 32),Z2427,Z3522⟩,⟨(R u48 Z752 48),Z1768,Z2716,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1037,(R u71 Z1999 71),Z2893⟩,⟨⟨(R u65 Z399 65),Z3994,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u26 Z1277 26),Z2291,Z3341⟩,⟨⟨Z616,Z4112,Z616,Z616⟩,Z1579,(R u57 (R u50 Z2497 50) 57),Z3579⟩,⟨(R u65 Z830 65),(R (R Z1820 u44 44) u52 52),(R u50 Z2759 50),Z3778⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3929,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),(R Z2062 u112 112),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z468 u90 90),Z4017,(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R Z1370 u89 89) u123 123),(R u48 Z2340 48),Z3390⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1670 65),Z2610,Z3625⟩,⟨Z902,Z1851,(R (R Z2805 u114 114) u126 126),Z3823⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3950,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R (R Z2142 u41 41) u58 58),Z3211⟩,⟨⟨Z510,Z4039,Z510,Z510⟩,Z1468,(R u48 Z2387 48),Z3446⟩,⟨(R u71 Z714 71),(R u50 Z1710 50),Z2681,Z3666⟩,⟨Z935,(R u6 Z1912 6),Z2823,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3884,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,(R u7 Z1968 7),Z2854⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3978,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,Z2257,Z3318⟩,⟨⟨Z580,Z4084,Z580,Z580⟩,Z1545,(R u48 Z2437 48),Z3550⟩,⟨(R (R Z790 u96 96) u112 112),Z1777,(R Z2725 u61 61),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,(R u71 Z2004 71),Z2907⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3998,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R (R (R u26 Z1295 26) u28 28) u30 30) u58 58),(R (R Z2302 u41 41) u61 61),Z3355⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R u32 Z1595 32),(R u57 Z2505 57),Z3596⟩,⟨(R u50 Z849 50),Z1828,(R u62 (R u50 Z2764 50) 62),Z3784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3933,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),(R u121 (R u105 Z2100 105) 121),Z3097⟩,⟨⟨Z478,Z4022,Z478,Z478⟩,(R (R Z1374 u89 89) u123 123),(R u62 (R u48 Z2345 48) 62),Z3417⟩,⟨⟨Z682,Z4154,Z682,Z682⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2618 u52 52) u59 59),Z3642⟩,⟨Z911,Z1866,Z2809,Z3827⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3956,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),Z2170,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2392 48),Z3498⟩,⟨(R u71 Z723 71),(R Z1743 u114 114),Z2691,Z3690⟩,⟨Z945,(R u6 Z1923 6),Z2834,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3896,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1006,(R u7 Z1976 7),Z2859⟩,⟨⟨Z368,Z3982,Z368,Z368⟩,(R u57 (R u26 Z1223 26) 57),Z2264,Z3323⟩,⟨⟨Z593,Z4089,Z593,Z593⟩,Z1553,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3568⟩,⟨(R u1 Z798 1),Z1786,(R Z2750 u125 125),Z3759⟩⟩,⟨⟨⟨Z161,Z3917,Z161,Z161⟩,(R Z1054 u69 69),(R u48 Z2019 48),Z2911⟩,⟨⟨Z428,Z4006,Z428,Z428⟩,(R Z1343 u28 28),(R u105 Z2320 105),Z3376⟩,⟨⟨(R u6 Z638 6),Z4123,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u50 Z2551 50),Z3614⟩,⟨(R u50 Z858 50),Z1837,(R u62 Z2768 62),Z3791⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3940,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R u121 (R u105 Z2107 105) 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z487,Z4028,Z487,Z487⟩,Z1421,(R (R Z2378 u112 112) u126 126),Z3432⟩,⟨⟨(R u7 Z694 7),Z4159,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1695,(R (R Z2641 u113 113) u123 123),Z3653⟩,⟨Z921,(R Z1876 u5 5),Z2813,Z3831⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3960,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3246⟩,⟨⟨Z528,Z4066,Z528,Z528⟩,(R (R Z1531 u96 96) u126 126),Z2396,Z3508⟩,⟨(R u71 Z730 71),Z1748,(R Z2695 u114 114),Z3708⟩,⟨Z951,(R u70 Z1935 70),Z2838,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
