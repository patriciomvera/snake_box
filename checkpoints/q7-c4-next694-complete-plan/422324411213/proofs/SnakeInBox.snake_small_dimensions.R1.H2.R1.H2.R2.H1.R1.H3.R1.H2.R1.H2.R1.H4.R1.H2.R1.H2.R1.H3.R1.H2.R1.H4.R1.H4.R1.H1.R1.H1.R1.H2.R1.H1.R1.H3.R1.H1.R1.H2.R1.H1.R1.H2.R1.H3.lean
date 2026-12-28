import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2314682 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 1417261) (lf 129207314800843) (lf 7584194605)) (node (node (lf 5570207763) (lf 15704580202) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 5839151171) (lf 132507057856721)) (node (node (lf 102814874558611) (lf 116561655005256) (lf 102814874558611) (lf 102814874558611)) (lf 499771) (lf 999920078253801626) (lf 3227907)) (node (lf 11476967587) (lf 13624729795) (lf 195720318304292) (lf 3350935))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (lf 15906250925) (lf 15906480331) (lf 1135039063399170220)) (node (node (lf 5704425491) (lf 14227767313) (lf 5704425491) (lf 5704425491)) (lf 105015777091763) (lf 121510330671253) (lf 25233924152)) (node (node (lf 6241624093) (lf 139652204838996) (lf 6241624093) (lf 6241624093)) (lf 138551150084252) (lf 139103053766861) (lf 3162383)) (node (lf 56628540203047) (lf 954873085387358340) (lf 1071984270166999206) (lf 3391821))) (node (node (node (lf 1286289) (lf 14227767301) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 7449731143) (lf 132507192090855)) (node (node (lf 84023517438318590189256710) (lf 100065759117336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 466969) (lf 5839069209) (lf 141304224522429)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (lf 105015911309487) (lf 69825364451407) (lf 3277083)) (node (lf 11879637129) (lf 1035941177416278150) (lf 61030211084363) (lf 3375457))) (node (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 16174686383) (lf 7583965263) (lf 9372026984762366017742)) (node (node (lf 828750302635278484) (lf 119858981978166) (lf 828750302635278484) (lf 828750302635278484)) (lf 105016045559987) (lf 12765570287955625001034) (lf 140754603065566)) (node (lf 14966579351) (lf 4094107697) (lf 811075) (lf 3244337)) (node (lf 58827831894059) (lf 1044949476249747592) (lf 131407411765419) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 1053962173263995074) (lf 8389500973)) (node (node (lf 82814444134824463330082835) (lf 16644104312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4093943829) (lf 102157552558725185994768402) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 128656283091016) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 6241869901) (lf 3350935)) (node (lf 15235080355) (lf 8338874188302428700867) (lf 1892455) (lf 3522881))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 14832738501) (lf 62129856929871)) (node (node (lf 83418980732527781374738436) (lf 14630469649) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015642742935) (lf 117112082825364) (lf 17181909176)) (node (node (lf 12684861595) (lf 16107044950) (lf 12684861595) (lf 12684861595)) (lf 4228341791) (lf 995415378645057692) (lf 3293455)) (node (lf 12282290339) (lf 56630151028807) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 1679493) (lf 14630821978) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 14027448519) (lf 140203907735783)) (node (node (lf 711652314142883974) (lf 10201251864) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416639129) (lf 696345) (lf 1153060608667254972)) (node (node (lf 6375596059) (lf 136355146301546) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 139652943790286) (lf 3211559)) (node (lf 12416491657) (lf 5436416071) (lf 61030076801099) (lf 3539297))) (node (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 450611) (lf 114912858317001) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 12765570287405265141786) (lf 141304359002361)) (node (lf 270367) (lf 1441185969377509408) (lf 6913024035) (lf 3424565)) (node (lf 96218878664867) (lf 58829979623499) (lf 1071986469458493610) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 5436448837) (lf 139104127639757)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 1387141673934684180) (lf 14698569923) (lf 811059)) (node (node (lf 981886983818403986) (lf 139651399532616) (lf 981886983818403986) (lf 981886983818403986)) (lf 1024061) (lf 68725718605853) (lf 3547567)) (node (lf 1351717) (lf 5167980613) (lf 1612349146651181094) (lf 3342661))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 4228259887) (lf 1695823) (lf 62129856897071)) (node (node (lf 702645114753925252) (lf 15704662122) (lf 702645114753925252) (lf 702645114753925252)) (lf 855785096552431766) (lf 52232641470535) (lf 208915598770268)) (node (node (lf 14832378013) (lf 126458467762266) (lf 14832378013) (lf 14832378013)) (lf 8523341879) (lf 6376087639) (lf 3195157)) (node (lf 15503646887) (lf 56630687948871) (lf 16712016103) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 16107217008) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 14966972619) (lf 140203907735727)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 136351858475160) (lf 1794139) (lf 210015244632126)) (node (node (lf 10805829787) (lf 138554572243056) (lf 10805829787) (lf 10805829787)) (lf 1144019321196298414) (lf 6376104017) (lf 3162411)) (node (lf 1044936280432230564) (lf 114912455614601) (lf 13355938164155175485482) (lf 3457381))) (node (node (node (lf 1187977) (lf 14227767303) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 1080978823360118928) (lf 1657386792662171696)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 121510733439179) (lf 141304291885304)) (node (lf 88521290514576) (lf 5033730115) (lf 15504007363) (lf 3424567)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 7584194667) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992683) (lf 100344827939109294114947140) (lf 1135039063399416012)) (node (node (lf 14161240211) (lf 12482723857) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835947542) (lf 5704933445) (lf 1859763)) (node (node (lf 2214830101) (lf 128657088397396) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 68725718556701) (lf 3244301)) (node (lf 94569074278532) (lf 117111478853827) (lf 131407143526599) (lf 3162443))) (node (node (node (lf 1630343) (lf 12214902838) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 7449747535) (lf 69826438324303)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 8120885333) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576148511) (lf 8523604055) (lf 3227927)) (node (lf 127005875364007) (lf 127007486189767) (lf 16175145161) (lf 3440987))) (node (node (node (lf 1433745) (lf 17046683653) (lf 1433745) (lf 1433745)) (lf 7583703085) (lf 16040845519) (lf 140203773485263)) (node (node (lf 84122774184073) (lf 102266795671606) (lf 84122774184073) (lf 84122774184073)) (lf 11584834534455804051482) (lf 51133398212635) (lf 141304358887647)) (node (node (lf 10671579287) (lf 139654889193596) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 1585318752055590944) (lf 3309867)) (node (lf 1044936280432214152) (lf 1044949476249747652) (lf 130307900334251) (lf 3457383))) (node (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 5839167571) (lf 141303419363561)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 122610245001371) (lf 3162371)) (node (lf 2885984291) (lf 5570617411) (lf 1053968771877191842) (lf 3391803)) (node (lf 129205167055019) (lf 129206375243971) (lf 7315742797) (lf 3473779))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 3288703019) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 1812127763) (lf 16107044871) (lf 1812127763) (lf 1812127763)) (lf 837769598262853778) (lf 5839151123) (lf 141303419347153)) (node (node (lf 120409073885339) (lf 13422477384) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 990912328639266970) (lf 3260675)) (node (lf 12013838499) (lf 15235342531) (lf 195719646969892) (lf 3375425))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 14027432133) (lf 1957999)) (node (node (lf 1946361877) (lf 14228267092) (lf 1946361877) (lf 1946361877)) (lf 101717107957927) (lf 120960574963908) (lf 141303956185273)) (node (node (lf 85837127663781805736280084) (lf 14630469718) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564735) (lf 139103053766813) (lf 3211535)) (node (lf 10846928735012479320070) (lf 954875284410613892) (lf 1044962122311188646) (lf 3440975))) (node (node (node (lf 1417361) (lf 14228168788) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 7449862223) (lf 140203907735787)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 991289) (lf 8120885273) (lf 140754468831452)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 105015911309471) (lf 69825364451359) (lf 3440925)) (node (lf 15637815463) (lf 1035941177349128326) (lf 61030211084331) (lf 3408225))) (node (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 16174686381) (lf 7583965261) (lf 9372026984762366017710)) (node (node (lf 828746454143238280) (lf 126456051843126) (lf 828746454143238280) (lf 828746454143238280)) (lf 105016045559979) (lf 12765570287955625000986) (lf 140754603065534)) (node (lf 14966841503) (lf 1441185969646010416) (lf 811043) (lf 3309873)) (node (lf 58827831861283) (lf 1044949476249731208) (lf 129207851638955) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 1053962173398212802) (lf 139104396091627)) (node (node (lf 10134659219) (lf 16912449543) (lf 10134659219) (lf 10134659219)) (lf 1387141674337452068) (lf 14698586323) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 131954818023496) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 8389369947) (lf 3416479)) (node (lf 12013887651) (lf 1613893) (lf 61029808365607) (lf 3547567))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 15906480325) (lf 62129856929839)) (node (node (lf 117108257235091) (lf 14630920282) (lf 117108257235091) (lf 117108257235091)) (lf 855785096552530086) (lf 990909030104334484) (lf 16712007864)) (node (node (lf 14832345243) (lf 16643981398) (lf 14832345243) (lf 14832345243)) (lf 8523341883) (lf 1135028616763637916) (lf 3326223)) (node (lf 15503515811) (lf 56630687899719) (lf 132506789404873) (lf 3342675))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 14966989007) (lf 132507192058063)) (node (node (lf 819738705199775878) (lf 119856968712216) (lf 819738705199775878) (lf 819738705199775878)) (lf 16711622839) (lf 991305) (lf 139104060407996)) (node (node (lf 4228112407) (lf 138554169589866) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 122610177917086) (lf 3227943)) (node (lf 15637880997) (lf 114912455614661) (lf 13355938164705535475786) (lf 3375461))) (node (node (node (lf 270353) (lf 12483354682) (lf 270353) (lf 270353)) (lf 483379) (lf 132505178595529) (lf 1974385)) (node (node (lf 32437673631771) (lf 138550679928886) (lf 32437673631771) (lf 32437673631771)) (lf 103916399583387) (lf 122610379350227) (lf 141304359002353)) (node (lf 270365) (lf 1441184869865881632) (lf 7181459523) (lf 3473717)) (node (lf 102816082665643) (lf 58829979639883) (lf 1062978719843958954) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651620) (lf 6241755205) (lf 139104127639725)) (node (node (lf 12013723795) (lf 10200743953) (lf 12013723795) (lf 12013723795)) (lf 1387141674337337364) (lf 14698569875) (lf 679987)) (node (node (lf 1286173) (lf 14227783764) (lf 1286173) (lf 1286173)) (lf 8389107757) (lf 8389369941) (lf 3383707)) (node (lf 303139) (lf 5704851525) (lf 1612345298024710182) (lf 3211591))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 5436465227) (lf 69826572574767)) (node (node (lf 954848892909928580) (lf 16107044881) (lf 954848892909928580) (lf 954848892909928580)) (lf 855784546461073558) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 12684861589) (lf 128657491050586) (lf 12684861589) (lf 12684861589)) (lf 8523341871) (lf 6376087631) (lf 3227925)) (node (lf 100617059360931) (lf 98530627489893313900199942) (lf 15638257865) (lf 3473751))) (node (node (node (lf 385055) (lf 16643981317) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 16040714443) (lf 140203773485287)) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 52233044189259) (lf 210015244501054)) (node (node (lf 10805829783) (lf 139654083887216) (lf 10805829783) (lf 10805829783)) (lf 1144019321196298398) (lf 778273) (lf 3195179)) (node (lf 1044931881714614408) (lf 128107132035269) (lf 131407546245347) (lf 3359079))) (node (node (node (lf 1319057) (lf 14228185172) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 1080978823360086160) (lf 1657386792661942320)) (node (node (lf 50031738740763) (lf 12482953274) (lf 50031738740763) (lf 50031738740763)) (lf 102816351084699) (lf 121510733439131) (lf 141304291885296)) (node (lf 88521156264080) (lf 5570601027) (lf 15504007331) (lf 3473719)) (node (lf 129205167038635) (lf 120410416455883) (lf 68727060930667) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 15906218155) (lf 14027432139) (lf 1135039063399415980)) (node (node (lf 7748434236364146507923) (lf 12483436602) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437233557518980268054) (lf 51132995624981) (lf 1728691)) (node (node (lf 6241394717) (lf 131955623329876) (lf 6241394717) (lf 6241394717)) (lf 103916332482716) (lf 121510733455565) (lf 3260685)) (node (lf 1368103) (lf 117111747289283) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 13490135177) (lf 12483338298) (lf 13490135177) (lf 13490135177)) (lf 4228243495) (lf 5302214727) (lf 69826438324271)) (node (node (lf 47832446984211) (lf 16912621692) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 712777) (lf 1711436585126035516)) (node (node (lf 1302559) (lf 139652607492186) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 8523604047) (lf 3277079)) (node (lf 8486322024707295297670) (lf 127007486173379) (lf 16712016073) (lf 3490139))) (node (node (node (lf 1695889) (lf 17046741118) (lf 1695889) (lf 1695889)) (lf 11216124826914795126800) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 101715094462613) (lf 109963377180726) (lf 101715094462613) (lf 101715094462613)) (lf 11584834534455803985946) (lf 52232909905995) (lf 141304358887615)) (node (lf 12819095707) (lf 4228325425) (lf 1859683) (lf 3457325)) (node (lf 1400875) (lf 936859236700815496) (lf 130307900137643) (lf 3539303))) (node (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 6107603027) (lf 141303419363537)) (node (node (lf 87421711769747) (lf 136351925076026) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 120410684874907) (lf 3187075)) (node (lf 2886000675) (lf 13356277955) (lf 7315677221) (lf 3440955)) (node (lf 129205167022243) (lf 129207314784459) (lf 7315742765) (lf 3506547))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020251173) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 5570224147) (lf 16107233392) (lf 5570224147) (lf 5570224147)) (lf 3825623077) (lf 6107586627) (lf 141303419314353)) (node (node (lf 102815008776339) (lf 119860189937736) (lf 102815008776339) (lf 102815008776339)) (lf 4094124061) (lf 999919527894007962) (lf 3293443)) (node (lf 11476983971) (lf 14161633475) (lf 1603340847549022244) (lf 3408193))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 14832771277) (lf 62129856929895)) (node (node (lf 5704458261) (lf 704529) (lf 5704458261) (lf 5704458261)) (lf 105015777091751) (lf 990909030104334484) (lf 17181909224)) (node (node (lf 10805813403) (lf 15435874390) (lf 10805813403) (lf 10805813403)) (lf 4228341815) (lf 139103053717709) (lf 3244303)) (node (lf 10847144907794593103878) (lf 954875284611965060) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 1679505) (lf 704517) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 100949364644900102929465414) (lf 132507192090831)) (node (node (lf 100615985504407) (lf 109961363914776) (lf 100615985504407) (lf 100615985504407)) (lf 8120639513) (lf 696393) (lf 140754468831420)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 140200551866551) (lf 140202699612367) (lf 3359007)) (node (lf 12416508041) (lf 1646665) (lf 59930565173291) (lf 3490145))) (node (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 1080961229026328720) (lf 7583965257) (lf 8855513644349823500462)) (node (node (lf 828750302635278472) (lf 128655075131446) (lf 828750302635278472) (lf 828750302635278472)) (lf 105016045559963) (lf 12765570287955624935450) (lf 140754602934462)) (node (lf 8191210140627843104918) (lf 1441185969646010400) (lf 7181492323) (lf 3375413)) (node (lf 10994520702001000833058) (lf 1663051) (lf 1071986469458690250) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 1679437) (lf 132507057873101)) (node (node (lf 10403094675) (lf 16912539772) (lf 10403094675) (lf 10403094675)) (lf 1387141674337452052) (lf 14295916739) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 136352864600136) (lf 837756402579759250) (lf 837756402579759250)) (lf 499757) (lf 6241869853) (lf 3449251)) (node (lf 15235113123) (lf 5167947843) (lf 56631493189671) (lf 3178821))) (node (node (node (lf 188423) (lf 1105925) (lf 188423) (lf 188423)) (lf 3288719403) (lf 15906611405) (lf 69826572574823)) (node (node (lf 117108525670547) (lf 15435874321) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552530070) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 10805813397) (lf 16912449622) (lf 10805813397) (lf 10805813397)) (lf 4228309039) (lf 1135028616360984732) (lf 3391763)) (node (lf 12282355879) (lf 47834057990211) (lf 16175145191) (lf 3424597))) (node (node (node (lf 1679517) (lf 15704563818) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 16040730831) (lf 132507192058031)) (node (node (lf 819742003801809030) (lf 126454038577176) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297241) (lf 598041) (lf 2089087)) (node (node (lf 6375858207) (lf 139653681234026) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 139652943790238) (lf 3260711)) (node (lf 15637881009) (lf 128106595147973) (lf 13355938164705535475754) (lf 3391845))) (node (node (node (lf 401425) (lf 13422362631) (lf 401425) (lf 401425)) (lf 417827) (lf 132505178579145) (lf 62129856716849)) (node (node (lf 50029859676187) (lf 139650191573046) (lf 50029859676187) (lf 50029859676187)) (lf 105015911276715) (lf 122610379350219) (lf 141304358969585)) (node (lf 270361) (lf 1597507) (lf 7181459491) (lf 3359031)) (node (lf 129204361732267) (lf 58829979607107) (lf 1071985919098699946) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 7315497029) (lf 139104396091597)) (node (node (lf 14161207443) (lf 10201735192) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 981901281160872082) (lf 203416228479026)) (node (node (lf 1946378261) (lf 119860995244116) (lf 1946378261) (lf 1946378261)) (lf 8389107741) (lf 8389369933) (lf 3178765)) (node (lf 368677) (lf 5704884293) (lf 1612349146650951718) (lf 3227975))) (node (node (node (lf 1237127) (lf 10200743941) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 5436465223) (lf 69826438324327)) (node (node (lf 1237015) (lf 16107315312) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 712789) (lf 208915598639164)) (node (node (lf 14832345237) (lf 131956025983066) (lf 14832345237) (lf 14832345237)) (lf 8523341855) (lf 8523604059) (lf 3277077)) (node (lf 127005338427555) (lf 113812943986883) (lf 136905372803273) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 16644087928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 14966972615) (lf 131407411994831)) (node (node (lf 1677910037) (lf 138548666662936) (lf 1677910037) (lf 1677910037)) (lf 33539064422427) (lf 51133398278219) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 138555109113976) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 761937) (lf 3244331)) (node (lf 1044936279761125512) (lf 114912455598217) (lf 131407546245323) (lf 3408231))) (node (node (node (lf 1450129) (lf 704519) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 1080978823225868432) (lf 1657386792527724592)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844221098) (lf 121510733373595) (lf 141304291852528)) (node (lf 1335331) (lf 6644342851) (lf 15772442819) (lf 3522871)) (node (lf 102816082649251) (lf 129206509478091) (lf 62129722712109) (lf 3391859)))) (node (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (lf 11879686309) (lf 13758980293) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 13422362641) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 6241820741) (lf 15168323762)) (node (node (lf 4093878293) (lf 136353669906516) (lf 4093878293) (lf 4093878293)) (lf 138551150198956) (lf 139103053766869) (lf 3293453)) (node (lf 56628003266595) (lf 117111747322053) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 7379382255801213173892) (lf 13422362629) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 7449731147) (lf 69826438291535)) (node (node (lf 47832447049751) (lf 17046683665) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 991319) (lf 141304224653533)) (node (node (lf 2214846491) (lf 128658296356966) (lf 2214846491) (lf 2214846491)) (lf 69823216672799) (lf 8523603999) (lf 3162395)) (node (lf 15637733541) (lf 927851487757353094) (lf 1117024664621465800) (lf 3539291))) (node (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 1712209) (lf 140203773452495)) (node (node (lf 101715094446217) (lf 116560447045686) (lf 101715094446217) (lf 101715094446217)) (lf 11584825526706189451290) (lf 52232909905947) (lf 141304358756543)) (node (lf 14966579355) (lf 4228325409) (lf 843875) (lf 3178801)) (node (lf 58827831877675) (lf 8560226109437932765320) (lf 131407411962059) (lf 3359083))) (node (node (node (lf 1812111379) (lf 15435874311) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 5704933395) (lf 141303419363505)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 999920078253867210) (lf 3195139)) (node (lf 3422871587) (lf 13624713411) (lf 6644342821) (lf 3522875)) (node (lf 837765199746654370) (lf 120410416439491) (lf 8389533805) (lf 3539315))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 7315234859) (lf 1053955576194228418) (lf 8389501005)) (node (node (lf 5570256915) (lf 16643981319) (lf 5570256915) (lf 5570256915)) (lf 4094058533) (lf 6107586579) (lf 9445818464107210014928)) (node (node (lf 120407194820755) (lf 126457259802696) (lf 120407194820755) (lf 120407194820755)) (lf 8389107771) (lf 1810525) (lf 3326211)) (node (lf 12013854883) (lf 15235375299) (lf 195720318058532) (lf 3440961))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 15906513101) (lf 69826572574827)) (node (node (lf 5704491029) (lf 1187926) (lf 5704491029) (lf 5704491029)) (lf 105015777091735) (lf 120960574963860) (lf 140754200363192)) (node (node (lf 10537361557) (lf 15704342614) (lf 10537361557) (lf 10537361557)) (lf 4228341807) (lf 139103053717661) (lf 3260687)) (node (lf 11745419427) (lf 1630279) (lf 1071983720075411622) (lf 3211601))) (node (node (node (lf 1286277) (lf 1089622) (lf 1286277) (lf 1286277)) (lf 11745452199) (lf 14027448523) (lf 132507192090799)) (node (node (lf 100615985488019) (lf 116558433779736) (lf 100615985488019) (lf 100615985488019)) (lf 8120639513) (lf 991317) (lf 140754468700348)) (node (node (lf 4228112411) (lf 131957099724906) (lf 4228112411) (lf 4228112411)) (lf 140200551866543) (lf 140202699612319) (lf 3162407)) (node (lf 15637880999) (lf 44535120453701) (lf 59930564976683) (lf 3514795))) (node (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 1466419) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 828750302635262088) (lf 131953610063926) (lf 828750302635262088) (lf 828750302635262088)) (lf 103916399648939) (lf 12765561280206010400794) (lf 140203706269886)) (node (lf 1318945) (lf 1441185969645944864) (lf 6913024067) (lf 3391797)) (node (lf 10994736874783114616866) (lf 50032947060803) (lf 1071986469458690218) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 5167996997) (lf 132507057873069)) (node (node (lf 12013707411) (lf 17046683655) (lf 12013707411) (lf 12013707411)) (lf 1387139474911428628) (lf 14295916691) (lf 9445818464106941382832)) (node (node (lf 981871590655615122) (lf 138551887888456) (lf 981871590655615122) (lf 981871590655615122)) (lf 499741) (lf 68725718605909) (lf 3482023)) (node (lf 8338730055520019054755) (lf 5704818755) (lf 1612349146651181126) (lf 3195205))) (node (node (node (lf 319495) (lf 1089543) (lf 319495) (lf 319495)) (lf 3288719399) (lf 8707854109071898132676) (lf 62129856897103)) (node (node (lf 117108525703317) (lf 15436226662) (lf 117108525703317) (lf 117108525703317)) (lf 828762948696850582) (lf 6376054855) (lf 2072701)) (node (node (lf 12684894365) (lf 17046683734) (lf 12684894365) (lf 12684894365)) (lf 4228309023) (lf 1826911) (lf 3178773)) (node (lf 15503581351) (lf 56630687883331) (lf 136904835915977) (lf 3359063))) (node (node (node (lf 1679533) (lf 16107044869) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 13893198023) (lf 140203907735759)) (node (node (lf 819742003734659206) (lf 128653061865496) (lf 819742003734659206) (lf 819742003734659206)) (lf 16711622809) (lf 991257) (lf 210015244632158)) (node (node (lf 86441664369572614550798358) (lf 136355548954736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 860289795624386718) (lf 139652943691934) (lf 3309863)) (node (lf 828759099600830600) (lf 110514274869385) (lf 13355929156955920744490) (lf 3424613))) (node (node (node (lf 663569) (lf 13422878792) (lf 663569) (lf 663569)) (lf 417811) (lf 941365585509941392) (lf 1657386792662171728)) (node (node (lf 50029725442067) (lf 109963645616186) (lf 50029725442067) (lf 50029725442067)) (lf 105015911276699) (lf 122610379350171) (lf 141304224751857)) (node (lf 88521357631641) (lf 4765294659) (lf 15772475619) (lf 3408183)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 7315628109) (lf 139104396091565)) (node (node (lf 12013756563) (lf 12215001142) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835947558) (lf 1744981) (lf 1859795)) (node (node (lf 6241361947) (lf 126458065109076) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 8389369885) (lf 3195149)) (node (lf 11611185315) (lf 97926090784102505085681668) (lf 131407277777063) (lf 3342663))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 6376005711) (lf 61030076833871)) (node (node (lf 30238650343447) (lf 16643981329) (lf 30238650343447) (lf 30238650343447)) (lf 466999) (lf 5839167561) (lf 1711436585126035516)) (node (node (lf 14832607389) (lf 136354072559706) (lf 14832607389) (lf 14832607389)) (lf 34638576148527) (lf 6376087583) (lf 3211543)) (node (lf 127005875298467) (lf 127007083520195) (lf 16712081641) (lf 3391835))) (node (node (node (lf 1302673) (lf 16912523388) (lf 1302673) (lf 1302673)) (lf 7583703087) (lf 16040714439) (lf 131407411994799)) (node (node (lf 3825410069) (lf 139648178307096) (lf 3825410069) (lf 3825410069)) (lf 11584834534455804051498) (lf 51133398278171) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 139654620758136) (lf 14966595743) (lf 14966595743)) (lf 1144019320927797406) (lf 761889) (lf 3260715)) (node (lf 1044936280432230536) (lf 128106595131529) (lf 131407546245291) (lf 3424615))) (node (node (node (lf 1712273) (lf 1106006) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 1728595) (lf 141303419363565)) (node (node (lf 10404224882845128286226) (lf 128655343566906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221082) (lf 122610245066907) (lf 141304157634800)) (node (lf 2617548835) (lf 5033746499) (lf 15772442787) (lf 3359035)) (node (lf 129204361715875) (lf 120410282221763) (lf 8389501035) (lf 3424627)))) (node (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (lf 12685025453) (lf 14832738507) (lf 1135037413930401964)) (node (node (lf 1677893651) (lf 13422960712) (lf 1677893651) (lf 1677893651)) (lf 11437260579116744491030) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 6241361941) (lf 138552693194836) (lf 6241361941) (lf 6241361941)) (lf 138551150198940) (lf 121510733455517) (lf 3326221)) (node (lf 56628540137507) (lf 918844288368394372) (lf 1071984270166999238) (lf 3342667))) (node (node (node (lf 9887797121271134814212) (lf 13422862408) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 6375989319) (lf 69826438291503)) (node (node (lf 84022336846697872777953286) (lf 17046839422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639543) (lf 712729) (lf 141304224653501)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 96114251522628260181950494) (lf 69825364451415) (lf 3195163)) (node (lf 12416589991) (lf 1035937878814244998) (lf 1925227) (lf 3318163))) (node (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 62127843434569) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 12214517814) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834533905444192282) (lf 50033349713947) (lf 140203773386943)) (node (lf 12819095703) (lf 4228259873) (lf 876643) (lf 3211569)) (node (lf 58827026554915) (lf 1044945627757707400) (lf 131407411962027) (lf 3391851))) (node (node (node (lf 3422724115) (lf 15436144742) (lf 3422724115) (lf 3422724115)) (lf 12550824099) (lf 6107619411) (lf 141303419347177)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 999920078253867162) (lf 3219847)) (node (lf 6644129827) (lf 15235326147) (lf 195720318304324) (lf 3309887)) (node (lf 1053937981860438178) (lf 129206509461699) (lf 7584194637) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x256e48e84b51255 0x256c26384bd1225 0x12f4265890292b7 0x25760d885a28997) (w 0x3924afc1ab0b45 0xdf42f249618592 0x1c3440b496386fe 0x1524b3c6b112cb)) (q (w 0x203c39149698e46 0x25ae00280550dfa 0xe224b6c19f0342 0x1aca4b7c3b507fa) (w 0x25ce2fe89718622 0x13f24aec69912b9 0x1424bac4010a8a 0x163a4bbc6130c22))) (q (q (w 0x6442c049798fa6 0x25f6410876c92f7 0xfc37c880d0e29 0x624c0c00512ff) (w 0x17aa4c1c5750aee 0x124c2c5750806 0x18942c846f98df2 0xfc37f8716930f)) (q (w 0x1424c4c7230e2f 0x179c2f682270842 0x9fc14080189317 0x263e18c8976931b) (w 0x25fa4c8c52100a1 0x25e24bfc005032a 0x15bc34e49798e26 0x1c2c3b3828c9327)))) (q (q (q (w 0x265e05c8298932b 0x15fc387c70f0fa1 0x42c27f47d19012 0xbdc0b184fe9333) (w 0x26763f887d89337 0x2ec4b647738ee6 0x2054401499f817a 0x1b824d1c7cd1343)) (q (w 0x269e32789a58dd6 0x13fa4d4c1eb05f1 0x1b0a4d5c69b05d2 0x86c02849ad8842) (w 0x15cc00c49af8842 0x26ce37686e09363 0x1f724dac25100d1 0x26e640889b79042))) (q (q (w 0x157c2fb89710b96 0x157c2fb85ca9377 0x26fe32085ec937b 0x6ac4e0c5b10b45) (w 0x157c2f885cc9387 0x271e0fd85ec938b 0x272632f845700d1 0x1e324dac4571369)) (q (w 0x7923ccc799101a 0x34c14c49cb845a 0x1e0c3b8828d06ca 0x2094389870d0eca) (w 0x124e6c269103e 0x1bfe37f86fd0ac2 0x17aa4d6c41f1359 0x4dc295841f085a))))) (q (q (q (q (w 0x27462ae8580939f 0xa2a4e9c8210fa5 0x1d5a4eac26b060e 0x1d9a3abc7410fce) (w 0x1ffc3ca49a19342 0x275e40388248f2b 0x276600f801d051d 0x1d2a3bbc7130eed)) (q (w 0x9ec00c474b8ffe 0x15742c149db84fa 0x277e1d4858e93bb 0x20024f0c50b0d69) (w 0x208440f49e393a6 0x279e201850493cb 0x1f524f4c5350da5 0x27943b249eb8e16))) (q (q (w 0x1c2c40986b493db 0x205440949ef8a16 0x27ce32486e293e3 0x1a224fac4010a09) (w 0xc0c35a49f78c92 0x1c4c3f4867093f3 0x207c36949fb903e 0x100c28149fd8e26)) (q (w 0x28064fe876493ff 0x1cfa501c5fd13a1 0x3e4391873f901e 0x110c368472380aa) (w 0x20143504a058da6 0x20043504a078e1a 0x282e40f87131413 0x201239ec80d0e79)))) (q (q (q (w 0x20843c14a0d8e1a 0xe74251476d8eda 0x284630b8050941f 0x1b3a509c8150f99) (w 0x20543b34a0b9416 0x10e621c86ce942b 0x163a50bca150f09 0x16a43524a19874e)) (q (w 0x287612680689437 0x1f0636789e50f81 0x1b4a50fc65d0dc1 0xd1417b4a218a72) (w 0x6c42d04a2384f2 0x15743168590944b 0x28a62ae8592944f 0x18b4515c55d0b1d))) (q (q (w 0x28be4b28768945b 0x2772508c6151421 0x1f2a4eec021003e 0x18f43674a3193ca) (w 0x1c4c3e98a289467 0x42c17e4a099412 0x28de25f8844946b 0x179a51cc5fd0d61)) (q (w 0x14c42714a3b8d32 0xc1c16c4a3d88fe 0x154384872a947f 0x10e621b84388e13) (w 0x1594395c3ab0b1d 0x290e2db86f29483 0x1eba522c9d30f95 0x201c3d847af9042)))))) (q (q (q (q (q (w 0x292619886d2948f 0x2922525c31113c1 0xb3c41a4a4d8a72 0x16ec3554a37946e) (w 0x28dc25d883d149f 0x1c4c40f8a20946f 0x294e40b86b094a3 0x28de4298a371089)) (q (w 0x1aa252ac6431365 0x27944084a57859e 0x167a52dc6b114b3 0x200c3504a5d8ade) (w 0x1b42530c70b14bf 0xcec5104a638662 0x1d9e530876694cb 0x1a82530c4a107c5))) (q (q (w 0x16ac2d04a679012 0x29ae1dc859e94d3 0x1fcc2e584db0d29 0x1ae440887130fba) (w 0x1f7629189908d73 0x10124c8c4290745 0x6d42d04a6d935a 0x75a538c64d14df)) (q (w 0x19044a44a738362 0x29d62ae855f1282 0x1b1c36285271421 0x29e624584fe94ef) (w 0xc7618f804b0639 0xc7e1be841d0745 0x3d41f683e91301 0x78c27184e101e2)))) (q (q (q (w 0x259c3e74a7b83ba 0x29fe1c98a7d8afe 0x1ad2540c0a50519 0x17dc3584a838622) (w 0x1be637d86f8950b 0xfa37dc9671009 0x16cc2cf47158e2a 0x9ac180828a900b)) (q (w 0xc041b249678586 0x2a26051828c950f 0xa62545c63514c5 0x25e43f44a8d84d2) (w 0x25e61d584650cde 0x1bf24c4c98900a9 0x143a486fd901e 0x2a462f8857e951f))) (q (q (w 0x17dc3594a938abe 0x2a5e1928298952b 0x120437c4a998172 0x2a7631a85909537) (w 0x19ba54fc4650ce9 0x25943e74aa188ca 0x2a8e138829892cb 0x1b3a552c9651529)) (q (w 0x1f3c2c04aa78a72 0x2a9a554c8170e1a 0x18d42c74aab8c4e 0x1c463888788955b) (w 0x1a723c4c82b06ca 0x1bac3614aaf8af2 0x2ace37586c49563 0x141255ac32b13d1))))) (q (q (q (q (w 0x157c2c04ab7880e 0x1c2c3e685809573 0x6dc2d347cd9006 0x2af617f86ca9577) (w 0x1b8255fc2cb055d 0x147427e4ac18c46 0x2b1631386ce9587 0x1d403882cb14e5)) (q (w 0x187c311868a958f 0x11402186ef0d9e 0x43a564c07700ea 0x15c0208acb8132) (w 0x2b3e25a88a2959b 0xe9c1ed4ad1914e 0x2b5617f86b495a7 0x217c41985711361))) (q (q (w 0x4c00a85789363 0x1c4c3f9869495af 0x2b6618082d88fe7 0x2b6e2ae819f0b21) (w 0x2b7602280410a59 0x1f5a56fc56f0bc9 0x2b8e4128ae1900e 0x20943b8c8070ee1)) (q (w 0x27ae4f587f495cb 0x15fa573c4c5113d 0x20943674ae98bde 0x1b3a575c7d70e1a) (w 0x9e417b4aed8c5a 0xbf2577c89b112e 0x133444a4af18bbe 0x2bd656b869c95e7)))) (q (q (q (w 0x2bde04e838b0951 0xa2a57cc0e909c5 0x15dc4e34afb84d2 0x18942b2858e938f) (w 0x2bfe25083da95fb 0x22ba580c9f10f85 0x2b1431688b11326 0x281e50388169607)) (q (w 0x1bec3504b058d6a 0x2c2652c86ce960f 0x296435a4b0b8d62 0x1c4c4088a82961b) (w 0x22fc5248b0f903e 0x17f445a4b11912e 0x2c5641087e89627 0x2c5e337881f903e))) (q (q (w 0x2c66232862d0d9e 0x1bee35085fd0df5 0x16c02b851d0a95 0x204c3584b1b95a2) (w 0x190c3464b1d8e16 0x20443584b1f9162 0x1a92590c7d30e26 0x204c5414b238b6e)) (q (w 0x122c34e4b258e16 0x2ca616186a0964f 0x1aea595c4bd114d 0x12fc4534b2d8bfa) (w 0x27416780e6965f 0x205c3868769051a 0xc4413482b70d6a 0x1cc03884bf112a))))))) (q (q (q (q (q (q (w 0x2c6c45d88a70a0e 0x293a58dcb2b1172 0x225444f8b31859a 0x22e445384bf0976) (w 0x2c6e58d88971656 0x1992599c5df03fd 0x217c41989b11306 0x15fa59ac05b00b2)) (q (w 0x1041904b378bfa 0x1bea59cc6c10086 0x225c15d88b50a0e 0x141259dc8bb04f2) (w 0x1a6c201898505e6 0x147426388a2967b 0x74c1cc85bc967f 0x15742c783a70712))) (q (q (w 0x1c402188330332 0x1c4c3e988af00ea 0x194c0dd86a11002 0x43c17c81ff0bc2) (w 0x10459d8b3f0a52 0x16402b80450086 0x2c6c37386231672 0x20cc4c6869b0d32)) (q (w 0xaec140827f10be 0x2cee45c8279112e 0x1a72503ca071505 0x2cd6279810b166a) (w 0x2b340098b330d39 0xbd417b8b35021e 0x10c02086e71676 0x2ce458d805900ae)))) (q (q (q (w 0x2cee4dc85cc9667 0x1a7259fc51d12b5 0x10c0ff818d0316 0xafc5034b4180b2) (w 0x2d0417a8279112e 0x190c3734a078a0e 0x14ac296848b140e 0x22e459986eb1176)) (q (w 0x2ce458d80450082 0x1a7459e898c940f 0x217c41985df0bae 0x26343108b3c9667) (w 0x10c4198b3305ea 0x122c58d885f008a 0x2d061c5857e9667 0x2742af8b438952))) (q (q (w 0x1c343b487cf051a 0xadc18886bb102e 0x1a741338279112e 0x22c42f9848b0a0e) (w 0x1a6459a82f6968b 0x14ac2968b33168a 0x1bb445d88b50dce 0x10459c8a070dd2)) (q (w 0x227a503cb1b008a 0x11941c58b3387b6 0x163c337857f074e 0x1c343e987eb0f9e) (w 0x204c40b87130e16 0x1dc03886b11022 0x22bc45886250be6 0x2ada389c55b1362))))) (q (q (q (q (w 0x1c4c59ac0150216 0x2c6c283805b008a 0xc8417d47138916 0x260c08585050bc6) (w 0x10c41988b50e26 0x122c45d8b1b10be 0x1a6402080450a5a 0x178c56a82fa8e27)) (q (w 0x20cc4c1810b0a0a 0x22ec58d850710be 0x1c2c40986990916 0x2a144584ad59006) (w 0x200c385881315aa 0x104022852d0a0e 0x22e415f86a11176 0x1b6c58d87131366))) (q (q (w 0x1c2e5038345112e 0xa34389c09d0951 0x1c3640b870d0ed2 0xc4415b837d0d6a) (w 0x99c4c682ef0a0a 0x14b4245870b0d3a 0x217c02280411066 0xd1444b8b1b0a0e)) (q (w 0x1ac2385c8bb140e 0x1c2c2954a078be6 0x1f12385c0450082 0x1f642c747c58f8e) (w 0x1c9402a47d98fe2 0xa644cf82968e4b 0x4c00b8494933f 0x2b561d58a2a892b)))) (q (q (q (w 0x7f259cc32b0da1 0x1fc43f7498d931a 0xcc41958aee8fdf 0x19044584aef8646) (w 0x1d42f785f70d16 0x1142954b4580ee 0x16c43554b478082 0x2d2e2dd83e09693)) (q (w 0x227a5a6c07700e2 0x9e45814b4f8976 0x2bbc44b889b159a 0x288452686cf0656) (w 0x2982566c8ab0a6a 0x225407280df0d46 0xe9c25980b5097e 0x1ec425d889f169a))) (q (q (w 0x11fc5668825100e 0x1b0403b807300e2 0x22fc29a86ef116a 0x229c5a388ab0dd2) (w 0x29862d886a48f63 0x2252566c2cb0d51 0xad41b2816d059e 0x1b3c4eb87f69607)) (q (w 0xb3c57949d78d2a 0x1a9435485bb113e 0x1a723d8c7b115e7 0xe641e14b478506) (w 0x217c02d83e107c6 0x1b825a6c07700e2 0x22e25a8c6eb0c92 0x14a43d88b539656)))))) (q (q (q (q (q (w 0x276a3d8c041008a 0x4324edc83310be 0x2d5602b8041012e 0x189c457856f1161) (w 0x178c17e4b578c5a 0x2d6e2fe866e96b3 0x2d7600a8091156d 0x179c201818b1319)) (q (w 0x1dd24c6c69d0bca 0x1dc414c47758f16 0x2c845164b5f902e 0xadc5af4b218bfa) (w 0xcc45afc2691506 0x2d8e1a786e696c3 0x1f3a3ecc7d9104d 0x2aa43584b65900e))) (q (q (w 0x1ec428e8ace9553 0x296c5624acf914e 0x22d42f988bf0a72 0x2b1c44b4b679176) (w 0x20543c28b03064a 0x226c18186b71026 0x141c3558b670e16 0x22ec45a85f3114e)) (q (w 0x1a725b3c8b1159e 0x14e45644b6984f2 0x2d9c58786ed117e 0x141c56788bb0d4a) (w 0x12ec4534ac9914e 0x2d9e2d78acf913e 0x2c743f54ac99592 0x194c3704b1d8cde)))) (q (q (q (w 0x1eb640387ac96d7 0x1b9c38582a1069d 0x16402b86530dc2 0x14b4245869d1636) (w 0x2b242b78041008a 0x26fc31042a18f62 0x14145aa82f3167a 0x15bc02180450806)) (q (w 0x22fc29c8b1096ab 0x2d544ed86ab0542 0x22ec296848b0d3a 0x2c6c02080450a0e) (w 0x2b242b787b1114e 0x147456842a196ce 0xa863d882a113b7 0x188c31686e1117d))) (q (q (w 0x141c51c88ba9593 0x2d562ae8b369623 0xeac5994b678716 0x2cce03b8071074e) (w 0x1f5440a88131621 0xa84457855d0b1e 0x2ccc1c58a7c9623 0x22ec2ae85fd1622)) (q (w 0x141c45382a1115e 0x226c28389f89623 0x2b2431688bf0e16 0x2c6c15088af1622) (w 0x66c2c94b6d9176 0x12a404582af1666 0x26345b386991306 0x1e1458186210aba))))) (q (q (q (q (w 0x201c40a87cf0fae 0xc0c5b688171026 0x1b9c44d8323069e 0x2b2445888bf0e16) (w 0x2c4431186250c5a 0x20cc42f80450cd6 0x2c6c02c80570086 0x22ec45382a1115e)) (q (w 0x1c2e3d88add0916 0x1f3e2db8b4d169d 0x229a3ebc5b51699 0x22d456e82a10f9e) (w 0xa863d889db0e16 0xaca385c6e90dc1 0x9ac14547b1868a 0x1c9c3f3873a8f9f))) (q (q (w 0x1b8205fc055017e 0x4cc25347278dee 0x9401484aa8e77 0x940998a109027) (w 0x163c522857e9307 0x276e1be8406931b 0x163a390c80d0e41 0x27ae1d5869513d6)) (q (w 0x29162ae855f1279 0x13fc2808385080d 0x2b2600b8b46870b 0x22240344add802a) (w 0x9ac13488d89607 0x2d3e3768b229623 0x2d9e01280290951 0x19445b6c3470dc5)))) (q (q (q (w 0x287601b8a1c96df 0x1a5250dc6ed1435 0x1bb435247f58fea 0x9c4192829696e3) (w 0x2dd6213846e96e7 0x19ba5bbc30311ed 0x2de623286250be6 0x2dee026804f0635)) (q (w 0x7260e581c907c5 0x2df6293852500a1 0x1a2a5bfc9a10515 0x2e061de844908ae) (w 0xbd417d83431595 0xd42565c2790d3a 0x1421a8c35300c6 0x13f41138129135a))) (q (q (w 0x14743638a7906a7 0x12c30e4b838916 0x6dc1594b85809a 0x2e260d882aa970f) (w 0x186a57ac09915e9 0x262a30cc619009e 0x186e17e82f50252 0x1acc4c5c9f10fd5)) (q (w 0x16425c6c6711717 0x16ec3564b8f8aba 0x2e4e25d89009723 0x19bc3e9cb150fa5) (w 0x2e362fe8b8c962b 0xbd25cac1db05f9 0x7cc17c4b9783f6 0x2e6e31a86ce9733)))))))) (q (q (q (q (q (q (q (w 0x16ec4ad4b9d8a6a 0x2e8652c86b2973f 0x3925d1c50b0d61 0x61417a4ba58076) (w 0x6040cc4ba7830e 0x1e3e407878e9753 0xbd25d5c09d0519 0x28ec17a4bad85fe)) (q (w 0x1bf637e80049477 0x19ba5d7c5b10d59 0x2c5c5534b8b9716 0x17cc3594b1788ca) (w 0xfc3df871c9763 0x28c18a828c8e3b 0xcf429e86d29767 0x8fc11e8296976b))) (q (q (w 0x145c18a86b4976f 0x2eee10d81fe9773 0xbd2390c72100a9 0x183c0284bbd83e6) (w 0x57417b4bbf8c1a 0x1f7e40a87de9783 0x39a3b4c8070ed1 0x1fc43f14bc38076)) (q (w 0x2f1615c89968fc7 0x244a5e3c40108b5 0x19542f24bc98976 0x19ba5e5c4010ade) (w 0x10042f543c7878e 0x2f3e4128a20979b 0x14b45e8c04f0641 0xb041b24bd3826e)))) (q (q (q (w 0x9e45c44bd582da 0xc7e014831e97af 0x6624edc41d13b5 0xa41d24199804e) (w 0xe7e014839e874b 0x6ea1d1c0290745 0x1cc0b841bb806e 0x99603a826482e3)) (q (w 0x32a067c035019d 0xd406640cb806a 0x32601a80c8819b 0x272a4dac0391369) (w 0xcc01e49cb8406 0x1ce0398172807b 0x2c2059c0250165 0x1dc23840b1804a))) (q (q (w 0x11be03b846e82e7 0xe82238c07708e9 0xe41e043a18052 0xefe01c83be8783) (w 0xf0a1dec0390779 0x1dc23943c38072 0x11d6014899088e7 0x2dd24c8c5b1158d)) (q (w 0x85c5d44ac780ee 0x119e037846696eb 0xe5a4e1c5731385 0xc41d943978042) (w 0x68e01781a28767 0x2a20d2c02f0349 0x1b412d40a9803a 0x26fe2b789be84b7))))) (q (q (q (q (w 0x2722060c02d0181 0x15cc53849c98072 0x2e961678ba494e3 0x2e425c3c27b170d) (w 0x18945204b91859e 0x2cd62498b349483 0x2bd25aec49316b9 0xe45c04af5812e)) (q (w 0x25b6017896c9703 0x2aa24c6c55d1319 0xae44e64aa98bfa 0x1c0638080048573) (w 0x12381c7030009 0x1c1c00247058e0a 0x1c1e38d803e800b 0xfa38cc719007d))) (q (q (w 0x1ca402a403f8e3e 0x226396808880ab 0x53a091c7430245 0x1d6c109414f8e8a) (w 0x10663d084188427 0x1222222c7a30889 0x1fe434a44898f56 0x1c7e3fb86948e37)) (q (w 0x1a52394c7fb0d29 0x1fc410946958ffa 0x1cb63e387ba8427 0x1ed23a1c78b0ef9) (w 0x20840a747459042 0x1d6e40a8778829f 0x2223bcc8150f6d 0x205420c4089902a)))) (q (q (q (w 0x1df640a87f48833 0x1d1a38fc8070e3d 0x20343a84747901a 0x1cc640787308ea3) (w 0x1e6a3a9c80f0ea5 0x1ffc399478b901e 0x1ce63ff87388e67 0x1d32380c7ff0e01)) (q (w 0x1f9c381474d8fce 0x1c1e3f387068e07 0x152382c7bf0e09 0x1e0400240558f7e) (w 0xfe3c0803e800b 0x6201ac0350031 0x20b400c406180c2 0xae01580188f03))) (q (q (w 0x62019c0330031 0xe400c4037806e 0x17602e80188073 0x6202fc05f0031) (w 0x217c00c479b90ba 0x1e8e43d80188f43 0x623d5c86b0031 0x218c00c47b590fe)) (q (w 0x1eee43780188f6f 0x623dfc8810031 0x222400c47c79122 0x1fc644680188fcf) (w 0x623fac8670031 0x21dc00c47f790e6 0x6644280188ff3 0x1a2006c00d00d1)))))) (q (q (q (q (q (w 0x44034400f801e 0xf6011803c8023 0x1e02013c02716e9 0x20bc015401b8036) (w 0xce01180328057 0x1e82034c8310f35 0x21243d147819066 0x1e8641d87aa8f37)) (q (w 0x1eda3d1c84b0f69 0x20fc3dd47ab906e 0x1ede42687be8f6b 0x1f9a3ddc85b0f8d) (w 0x215c3f847bf90aa 0x1f9e41c87f48f8f 0x1fe23f8c8430fed 0x214400c47f5908e))) (q (q (w 0x179410d85ec8033 0x1fe62d786aa8fef 0xfec276839f0945 0x1423fdc48b0806) (w 0x1ff6276851f0fee 0x1884215842d0959 0x18823ffc5e50fee 0x169a403c5e50fee)) (q (w 0x432406c039006e 0x28bc359480f809a 0x24ac25f88d2902b 0xdf41cd88069043) (w 0x20be25e87f4905b 0x20c625e84cf1191 0x1ff658d851b0ff9 0x20ce25481350945)))) (q (q (q (w 0x20ee419852b0945 0x20fe2ba85770031 0x167a424c50b1245 0x584067484b8ae2) (w 0x20864188820909b 0xf6a428c39907b5 0x5840644857873a 0x12342ba869c90bb)) (q (w 0x18402e854e90bf 0x1534032854890c7 0x19a4031854e8a93 0xcec369454d88b2) (w 0x17f42fb894690cf 0x21be2af857e90d7 0x292446c48738f6e 0x21ee1818a9490ef))) (q (q (w 0x21fe52285f70afd 0x432440c86f1299 0x18942e5488582ba 0x22362fb894c9113) (w 0xcac36948819102 0x24ca43bc8771123 0x159454e49338a16 0x2a7622a83c2939b)) (q (w 0x33258dc16d0ab1 0x2de44624b7582c2 0x152a5d4c8d1119a 0xe225ecc05d00c2) (w 0x167a5edc45508a2 0x1fdc0fe4bdd8b56 0x19c2288bdf8bda 0x2f8e5df85e497c3))))) (q (q (q (q (w 0x2f960fd8bbf0bcd 0x63a5f3c1b50b4d 0x24ea5f4c24b049e 0x5740874beb8a16) (w 0x118c230898897db 0x186e0fd861a97df 0x2fc6225845507c1 0x17a25f9c50b126d)) (q (w 0x9c414b4bf583da 0x24bc298893a97ef 0x14d429c892297f3 0x25a25fccbf917f7) (w 0x194c4924bfd8e7e 0x15744924bff924e 0x1e72601c77d1803 0x12d4491479d8e02))) (q (q (w 0x301e3be8822980b 0x3da604c7390e49 0x12d44794bfd97fa 0x12d44964c0b91e2) (w 0x1df2607c91f181b 0x3c3cd4c1184d6 0x22ae4558011001a 0x1c62609c5af0d49)) (q (w 0x3d44c04c158e66 0x305e16686a89303 0x3066380875503cd 0x1cd260dc8231121) (w 0x24b2381c0a90e06 0x115c1de4c1d897a 0x159431a89d6983f 0xcee19d829893af)))) (q (q (q (w 0x2f54610c7111055 0x12d45c94c239442 0x309653d82d69727 0x2422613c77b0f72) (w 0x282a614c94708ca 0x12143be4c2b8c6a 0x2bdc147456b8ad6 0x30b65098a150b06)) (q (w 0x19ba617c4cd11ad 0x2352618c4650c4e 0x1c02619c90f099a 0x1d0c4154c35890e) (w 0x30e6320859e986f 0x30ee245851d094d 0x26b4281808d1109 0x2e0c61d813300a2))) (q (q (w 0x1b0c113848b1026 0x276a409c51d0d8e 0x25dc36249ad88a2 0x1b0c1a984fe9707) (w 0x8e439143538d8e 0x30f629c892c8e47 0x89c245873b0635 0x30fe28e86c70d86)) (q (w 0x19ba620c5f90b99 0xda621c5ff08c6 0xa32622c011001a 0x9ac1828c47814e) (w 0x312e23c871e9893 0x3136180816906c9 0x313e2bb81f10bcd 0x2945ea8a170519))))))) (q (q (q (q (q (q (w 0x31462af8926942f 0x1d5e07c875703cd 0x3022a9c55306c9 0x302614c8bb71812) (w 0x2522629ca0d0ef5 0xc944764c558abe 0x316623c892e98af 0x7f262dc301142d)) (q (w 0x14e45764c5d830a 0x1bfe2b186fe95db 0x221a62fc99d0e35 0x17140f34c61897a) (w 0x318e29c892a8b8b 0x1aca632c6351281 0x30540544c6792ca 0x31a600787be982b))) (q (q (w 0x3e2635c4bb125d 0x1b4a636c1450106 0x29644fc4c6f94b2 0x31ce25e892e98e3) (w 0x31d6181816d06c9 0x1aca63bc41b08dd 0x9c419d4c798c12 0x1acc10382d68677)) (q (w 0x9ac62d43098612 0x9ac1828a8898b7 0x2a2620b8716860b 0xb5c05081490e45) (w 0x1c8e135828d05b2 0x21d263dc1270955 0x12f44524c7d98c2 0x49c04680b098ff)))) (q (q (q (w 0x320e0ae85029903 0x13a2642c15d0135 0x3c42714c878ef2 0x322e64084a69913) (w 0x9ec646c5770d39 0x32461808bd4991f 0x14346444c938656 0x325623f892a9913)) (q (w 0x325e249827d0d39 0xe7a641cc8309f9 0x243a64cc37b079a 0x32764968c9b8976) (w 0x324a64fc44902e5 0x1c7a650c82b0e22 0x4b40b84ca38aba 0x316a652c0e301ca))) (q (q (w 0x13344854c5b8582 0x32a625d890a994f 0x21d2655c4bb1139 0x1bc5f74cad8976) (w 0x32be28589f897df 0x24a2658c4bb1245 0x1f645194cb38a72 0x2fe21d4c63d0752)) (q (w 0x28bc14647d98916 0x32de2898912996b 0xa32517ca2f13f1 0x5fc2e24cb98ed2) (w 0x30603d80c082ff 0x19ba2e2cc7312ad 0x1f2220ac463082a 0x5b405447c98e22))))) (q (q (q (q (w 0x32ee24584a698e7 0x2442580cb010ab1 0x32042554c6b98d6 0x32fe20e839e997b) (w 0x141c55e4cc186fa 0x145c18586b4957b 0x330e2d486aa8617 0x1df2662c4b91235)) (q (w 0x189c3684cc78aca 0x332e2af87f29993 0x1be037806d0ce5 0x1c6a666c7ef0cdd) (w 0x28c45624ccf8e1e 0x24f2669ca9319a3 0x33563678ac50c5a 0x335e1c0844f0779))) (q (q (w 0xd8a540c2c11501 0x1d0c40e4cd984ae 0x20443a284e099b7 0x3336666881899bb) (w 0x8160bc820503cd 0x128a4d0c9a10519 0xa42564cdf8716 0x19042d04ce1804a)) (q (w 0x3c008803499c7 0x2f7e34c8bde99cb 0xf7a4c3c565130d 0x9bc1464ce78076) (w 0xb2c0ea4ce9813e 0x8ec14d4ceb8362 0x5344b44ced8532 0x15cc3db4cef887e)))) (q (q (q (w 0x1f4c3384cf18ae2 0x17f411d8231144e 0x1c5c67747d38c5a 0x8341c881210fa6) (w 0x277435886b30da2 0x27c44f289d10afe 0x1fb43f587e916ca 0xc4316855d0bfa)) (q (w 0x4841e4866e8243 0xeac452862d0bfa 0x1fbc1e3857e8243 0x1b3c412882716ca) (w 0x18b42ae85fd0242 0x208c4f889708243 0x14e41d9420d8bfa 0x1ac21e3c43f06de))) (q (q (w 0x15fc38788190aa2 0x19bc3848797078e 0x5342ae85fd00de 0x48401886d10fa6) (w 0x18b410686cf087e 0x1e3c24e8396878f 0x12bc1d944138826 0x1ac41b784130f26)) (q (w 0x1fac5b289f10afe 0x48421f83c70fda 0x834367855d0bfa 0x154433741218c5a) (w 0x163c5908ae10fda 0x18b410686cf0242 0x1df2090c5fd0aba 0x31e2106c56304da)))))) (q (q (q (q (q (w 0x15bc61c43138626 0x104e0c9897e878f 0x12762b1826d0e3d 0xe5a257cccf0afd) (w 0xd1417a478f881e 0x25fe348828a8fa7 0x2c865b287690b02 0xa64676832f0e41)) (q (w 0x31e650987ea9873 0x156c34b8cdf0afd 0xbdc10c82fc999f 0xa644ca876e99bf) (w 0x33b625a8920932b 0x1c7a677c77d0edd 0x2d942bf4cf388fe 0xdec1e14cf5902e))) (q (q (w 0x33e6081850299ef 0xc5c18c842b00a1 0x204c28e86c70d86 0x14421586c29027) (w 0x33bc14c4cfb96fa 0xc6467d4cfd864a 0xec44b54cfb862e 0x16d41f14cff875e)) (q (w 0x134025861e9a03 0x2ae60ca8ab88c3f 0x1b92681c15702e1 0x11442814d0582aa) (w 0x54468184fe9a0f 0x2042684c69b02e2 0x12d44214d0b8fe6 0x34362d783bc9087)))) (q (q (q (w 0x327e1ef8c9f07c5 0x211c34d8b671085 0x38c0a981709087 0x4843d1415381ce) (w 0x343e40b86b296cf 0x27e240ac8150519 0x2d9c00c4d118a26 0x15842b186f896cf)) (q (w 0x340c68281709a27 0x58c0ae82f89a0b 0x1f363e686a09a2b 0x1efa68bc331052d) (w 0x7e42f34d19905e 0x95c5db86709a37 0x31361948c4c9a3b 0xfba68fc4bf0f55))) (q (q (w 0x133c3d54d2186e2 0xc8c07482f6899f 0x348e29a86d309c6 0xa62692c48b0955) (w 0x1c8219ec33d016e 0x16bc5b34d278c72 0x34a625a884696cf 0x12a4670848b0a55)) (q (w 0x11c01480250092 0x12625f88468053 0x2a0a670c24b05f9 0x34ae1468769102e) (w 0x29618880a50a26 0x2a1a696c2f70f41 0x311a543c2b7064a 0x2f414c4c47861e))))) (q (q (q (q (w 0x34be13482b7065e 0x33c426815f0dc9 0xc441b14d3181be 0x7e41a382fc9a67) (w 0x34de12883569a6b 0x34b269cc1f905f9 0x1c1b28a8705fe 0xadc421800b0012)) (q (w 0x341469848439072 0x8c00380290dd2 0x12441b8047004a 0x2469487f11a32) (w 0x210a014c0070016 0x59c0b8815502a2 0xa2c10483629087 0x210c06f430d861a))) (q (q (w 0x940118299016a 0x20dc13482b7008e 0x2932024c8390092 0x2094526484393ca) (w 0x293442d4d058ee2 0x34a641c88470052 0xa442d8d051071 0x1c440244d05908e)) (q (w 0xcc46828d291056 0xa641c802910b6 0x1df2024c50f0d69 0xd8a23ec27508fa) (w 0x1e1241cc23b045e 0x19e4372485b93e2 0x90c1324d058dce 0x5040a186d29a53)))) (q (q (q (w 0x19642a286e68287 0x13f422c85e49a5b 0x33ae2d88cea9a63 0x1b4a69dc6eb0dc9) (w 0x8c0a94d3d8a7e 0x2822011c047004a 0x18d43684025874e 0x34fe0908018808f)) (q (w 0x1b8a6a0c1590191 0x194c3714d438dd6 0x15bc32b8d1a9a8b 0x20dc16680229a37) (w 0x2752011c029097e 0x8c42a4029945e 0x24003882f108e 0x9b414740078016))) (q (q (w 0x1ec43d040098326 0x99c134826b0fce 0x2e0038037006a 0x8e1ca838f0825) (w 0x169a209c3110d75 0x12d43f848378ade 0x2dfc35048478fea 0x43a42ac2bb04d2)) (q (w 0x85c0fe4a2f8256 0x4d457f852896ff 0x2bfe3778d188a53 0x351e003878114ee) (w 0x309c6a4c5650e3d 0x34ec5a883230f46 0x1fd45ec847f0a62 0x99c01580690036))))))))) (q (q (q (q (q (q (q (q (w 0xbfc28380070f36 0x17ac3db83170f42 0x1a643c08b7d0432 0x184292851d080a) (w 0x1de46124bd9800e 0x11fc51088230eb6 0x1eec29a832b0fea 0x1e842f587b717b2)) (q (w 0x6c17f83170432 0x99c34c802b00d2 0x1e6c3c08b7d0a0e 0x184292851d080a) (w 0x43200dcd47000e 0x2bfc361402b8252 0x1c431401b8036 0x274161828c80d3))) (q (q (w 0x297a3cdc2ff04ce 0x1e6c50a88638586 0x9923cdc69b094e 0x10742024a5f843e) (w 0x1b2c3cd87be95ff 0x5c45d280b08f37 0x17401a84a70266 0x1ed25ecc0070d36)) (q (w 0x1e6c3fa8bd90976 0x37c68f479b8d96 0xcc25d87b50a52 0x5cc28e80350072) (w 0x14940b880610036 0x1c3cd852700ba 0x12ec3fa401b8fea 0x1e6e2dd86a48a53)))) (q (q (q (w 0x1af42948bd98f6a 0x1872294cd190036 0x3096113869b141e 0x5ca68fc53f0d9d) (w 0x1c00d80610d06 0x352e2dd87be9a8f 0x1b1c6a383e10986 0xcc05781330f56)) (q (w 0xe7c3fa84a70072 0x1a6c29484a30856 0x2c26a6c0070036 0xcc351817101ca) (w 0x3464003805d006a 0x30943638d4707c2 0xe7c6a68a1112ee 0x1e0425384a30856))) (q (q (w 0x6c34d80390066 0xe7a00dc0070a52 0x4ac17c45298856 0x1c4c74c25826e) (w 0x25de0038976931f 0x26ba028c00700a1 0x1c3ee49af800e 0x28460038a108fbb)) (q (w 0x2efa53bc00714ed 0x1c5be4bbf800e 0x2036003880c96fb 0xda01cc0070071) (w 0x1c0304037800e 0xd6003803480c3 0x1ff202ec00700b9 0x1c5f147fd800e))))) (q (q (q (q (w 0x17e003805e97c7 0x2f9230dc0070c35 0x1c6224be5800e 0xd4e0038352988b) (w 0x33925c1c0071705 0x1c67d4ce5800e 0x1e003881299f7 0xc6a409c2591311)) (q (w 0x351e0218041068a 0xa5a6a6c1330161 0x1eaa6a7c269056e 0x22540078011001a) (w 0x354e04a885c9aa3 0x341e2458d0714f1 0x355635089a31525 0x161a4bfc57b12fd))) (q (q (w 0x25a26abc021003e 0x1b4450281430466 0x3400887e68287 0x1682119c897001e) (w 0xc645084d59835e 0x2ff26adc6c70d86 0x13a42708147022e 0x30d62428c3497fb)) (q (w 0x3576216813700a1 0x1b9a6afc72d1051 0x1f9a6b0c3470cb6 0x17aa6b1c27f0502) (w 0x258c65f4d6583f6 0x359e2f885ca997f 0xf0c1c183810bc9 0xf8467b83e29ad3)))) (q (q (q (w 0x160c348828e9ad7 0x39404580ce8d23 0x24c34e4d6d81ce 0x34f204ac0951adf) (w 0x265a6b8c47f180e 0x228a6b9c77d0ede 0xdfc2944d758946 0x35dc50b8d749aef)) (q (w 0x9a416785bb112a 0xad434b8d47112e 0x174c371832305fe 0x19ac02286a50c3a) (w 0x1b1c35486c30086 0x20644b845d38542 0xdfc1cf4a178e1e 0x29445184a31a8f))) (q (q (w 0x16ec44b889504d2 0x1a5c02282cb059e 0x1aa415a86a50542 0x174e2e988bb1aeb) (w 0x1d42f785f7163d 0x144c53f4b1f80ee 0x128c26288a294ff 0x35e62da889f1a8e)) (q (w 0x1a5c02285d3116a 0x35e22e9c6a50542 0x1a941508697008a 0x19bc63c857e9af3) (w 0x227a6bdc4650726 0x2d5c2ad8d7b0b76 0x1b0c2f785d3117e 0x22d41508d751176)))))) (q (q (q (q (q (w 0xe7a2e9c6a51af2 0x228c2518d7d8b76 0x1b0c30e85750ba6 0x1146bc8d751176) (w 0x1a9415086970086 0x35d608585028ba7 0x22aa599cb33114d 0x1b3c29785351332)) (q (w 0x26744138b391136 0xe8c5ab8b33145a 0x15d445f88af0f02 0x22c4374856f0aee) (w 0x1142fe85f11176 0x1a5c02c805700b6 0x15e24b85d30542 0x1b3a44dc539114d))) (q (q (w 0xdfc1d148ab96ae 0x1c42dd83e29667 0x11424b8b3300ee 0x18b437488be9af3) (w 0x156c53f8d7b1176 0x22ec2898a069aff 0x35ec5ab88bf0dd2 0x35fc457856f1162)) (q (w 0xe4c2bf870f1032 0x156c02b8d79113e 0x340457340578ba6 0x125c5998057116a) (w 0x15e03b8071008a 0x2bbc1c9c85b06c9 0xc840b6831112e2 0x10404680ab112a)))) (q (q (q (w 0xe7a020c8bb0086 0x228c251837f0fae 0x11434b82a100ae 0x26c45a280408faf) (w 0x16d435582b50fae 0xdfc2538045073e 0xa8402b88a30946 0x22fc37788bb0d2e)) (q (w 0x2d2a020c5d30dda 0x20644b947d7874e 0x17f42bf885b8e1e 0x28b24d8c6e91176) (w 0x22ac4128ae10fae 0x22bc4d888bf1136 0x174c2ad807700e2 0xe7c02088b50716))) (q (q (w 0x15c45184a306fe 0x10602286970542 0xf840cc859b03a5 0xe7c02085730b5e) (w 0x15c45184a306fe 0x1d40388043008a 0x106150869700ee 0x2d4a02bc53915d5)) (q (w 0x17f453e40418082 0x174e3d3846680ef 0x333a3ebc3110519 0x181c358489b9346) (w 0x268e2fb85809157 0x26324d8c10b05f5 0xab2573c6250be2 0xf0a0e3c2b3038e))))) (q (q (q (q (w 0x100c27e4aef8706 0x10dc221866e968b 0x110e18186b2886f 0x1a724ccc4931331) (w 0x61417e4b4b8922 0x181412c867096af 0x204e12b88128c0b 0x1ad2680c2cd0d55)) (q (w 0x19a42f345198a32 0x10144e387809af3 0x114245848f091a 0x9a4146405b80b6) (w 0x1a726bfc3110f03 0x2cbc44a4d81811e 0x2b3c2dd86ab059e 0x279452688a6959f))) (q (q (w 0x22e415f86a11002 0x1b0a44bc897159e 0x14d45244acf8c16 0x296e2858a5b1b07) (w 0x1c526c2c2f30d39 0x142c5424d878c02 0x225c4c88b529b13 0x228c2dd8b4c912f)) (q (w 0x12ec44f88a7096a 0x225c59588b9114e 0x228e19a86d2912f 0x2c3436848a78a7a) (w 0x264600a80b09173 0x2e3a595c2691789 0x1c8431f86d10476 0x29a63248a688477)))) (q (q (q (w 0x22ea547ca8f0345 0x5dc2c04b4d8d86 0x9a414d4bc58ac6 0x36361cc84a29b17) (w 0xd941b5823104b5 0x17f458f88b49b1f 0x2a8a58fc897117e 0x6a41554aa3864a)) (q (w 0x364e3878a669b23 0xf6a6cac1fb0bcd 0x31742f34d979432 0x22ec4b988b49b33) (w 0x2f7a6cdc6e90dda 0x2c4c45d4d9d8702 0x225c45f86e90dda 0x2c7c5a64b1396a6))) (q (q (w 0x2d4c15085ef1626 0x2bce5798b529627 0x27458fc3111029 0x29fe2ae8a7e969b) (w 0x225c45f8d9b15e5 0x16c6cc4d9b96a6 0x22c431181cf0946 0x2de433781910716)) (q (w 0x11942ae89d10afe 0x16ec2d8889f115e 0x1c402c82cf0d56 0x2cbc44a804100ea) (w 0x1143108b130542 0x22ec37688b50086 0x225c45f8af30dd2 0x205c5b28b5315a2))))))) (q (q (q (q (q (q (w 0x1066cd88190fde 0x257a021c3311a9d 0x14ec5194045877a 0xcc415c8a4880b3) (w 0x1c6183881480b7 0xaaa03ac0130161 0x2bea150c279068a 0x225e1888895856e)) (q (w 0x287244fc00f1889 0x2ac04d48af8082 0x22d60d889409163 0x34008800f1019) (w 0x2446a048bb8082 0x257e53588ba917f 0x3c00680110f45 0x11241f14a1d8082))) (q (q (w 0x15bc6784a6b87be 0x2bce0c08b7e95a3 0x5fa57dc24718b9 0x9e43e9417f840e) (w 0x1e3e1b8878e840f 0x35923e9c653106d 0x15cc5f348378aee 0x2ab62b28aac9627)) (q (w 0x292597c45917c1 0x157c6b340a58582 0x20b61bf882c96a7 0x8a5bfc03119fd) (w 0x19c3314023803e 0x49c02846618cc2 0x17ec55c46638082 0x21fe2df887e9573)))) (q (q (q (w 0x17f449386431251 0x10444f4be18bee 0x2f9e05288c8913f 0x75a622c24f113d) (w 0x57c4da4c5d8076 0x33fe62d88d499e3 0xf7c1f084230745 0x4400687c69a83)) (q (w 0x19926b2c041001e 0x196c3714d6784a2 0x4cc1904d998696 0x367e0d682aa9b37) (w 0x2e9262fcc5f15f9 0x10a42964da182ce 0xc7c28284fd0256 0x111c20d81729b47))) (q (q (w 0x4ac212852c9b4b 0x369e6d2850509fa 0x1da6d4c1f505e9 0x245c48d8dab8aba) (w 0x36be2ae857e9b5b 0x36c6020800d19c9 0x36ce15e832518e9 0x14b26dac0910219)) (q (w 0xe041e14db78096 0x4ac0864db987b2 0xd3a6ddc50509fa 0x342c3584dbd82be) (w 0x2a5e15b8a969b7f 0x26326e0c41f080d 0x29644484dc38756 0x26326e3c4431b8b))))) (q (q (q (q (w 0xe2c03b4dc98c6a 0x37361f289bc9b97 0x1b5a584cb091509 0x2c226e7c77d1046) (w 0x76c2e64dd18c46 0x1ac452c8a489ba7 0x31de2238c769bab 0x8a26ebc15f0135)) (q (w 0x193c3704dd983b6 0x1c841348d1c9bb7 0x78c3ce4d1d8e2a 0x377e12c8d1c9bbb) (w 0x37860b1815b09fd 0x1b9a6dac1591b69 0x540644de38cbe 0x379e2d885a09bcb))) (q (q (w 0xffe00b83ff03fd 0x37a622783810809 0x1a6434b81611909 0x26744138aec990b) (w 0x15dc12481fc95db 0x1e826f5c5e50bd2 0x104007800d0022 0x179412581fc8f43)) (q (w 0xcc436a4ded8bd6 0x37c628d85029bdf 0x37ce36a8ae3171d 0x36d25e0c1631781) (w 0x33c42d04df58256 0x33c602082af0b46 0x1443ee83fb0a01 0x10418c831705ca)))) (q (q (q (w 0x1044bb85e69bef 0x37ee2d783d89bf3 0x12aa6fec33112a5 0x37fe34b842b085a) (w 0x38063718c450565 0x2c0a701c52f0dc9 0x2c0e02085450a8e 0x31a6020801118d1)) (q (w 0x268a674c2c119d1 0x146c02849a38abe 0x17a2702c0410a3e 0xe42d24e078c16) (w 0x227c0068011001e 0xee42d24e098082 0x38362d5864b1c17 0x6544e882110515))) (q (q (w 0xbd40ad8a2e8423 0x1044c74a2f85f6 0x25de0208976931f 0x26d2028c04100a1) (w 0x10401e49b58082 0x26be02089ae807b 0x1f724e4c0411391 0x10450847dd8082)) (q (w 0x29de0208a769423 0x2efa4c1c0411305 0x1045be4bbf8082 0x46020801096fb) (w 0x3a006c0410019 0x1045f1400f8082 0x186e020861a97c7 0xd4a5f2c04117c9)))))) (q (q (q (q (q (w 0x1045c143538082 0x33960208ce49707 0x1a67dc04119f5 0x1046ad40078082) (w 0x1060208d5c9ab7 0xbd26aec0ab094d 0x56c18b8e0f83de 0x169a708c10f00a2)) (q (w 0x1a5c32e86e708aa 0x2a542fb8b3a9c27 0x1f643674e158abe 0x16b42d04e178d9a) (w 0x18d431389251252 0x279434b8e170c46 0x249c0c28b291002 0x123c24687f503f6))) (q (q (w 0x386613488de9c2f 0x1b9c15982c910b9 0x188c70c83450542 0x385c49781850d36) (w 0x2ca440084770fe6 0x1fd40fd89270abe 0x356a70cc48f091a 0x38644e24e1b8dd6)) (q (w 0x1f7c5be8e1b1252 0x7bc0ed8b291006 0x12343fa81fb124e 0x385e70b892f091e) (w 0x249c70b8d891259 0x1fd4245892303f6 0x200c4f8848f091a 0x17bc5d14e179652)))) (q (q (q (w 0x1a5c6c489270bce 0xd245d64d899246 0x19445f0800f0d66 0x2eb634d8d890c9e) (w 0x24a25f0c38b0959 0x1fd42458bad12e6 0x200c4f8848f091a 0x19d25d6ce171652)) (q (w 0x14242a885371bbe 0x271c1f284e709d2 0x43c5c286db0226 0xbec36586c701d2) (w 0x21d44228477145e 0xb0c2458923114a 0xd1446f89290d36 0x1fd41a4800f0862))) (q (q (w 0x139e1a3848f091a 0xa6408c813f1a39 0x9642068269051a 0xc5c1b2836300a2) (w 0x10c427382ff0632 0xd241a388df001e 0x21d44228323068a 0x123c24687f5114a)) (q (w 0x200c3bc8a150586 0x20044be88090fde 0x24b4594880b0e22 0x4664948e17175a) (w 0x1434091809d0959 0x240c5f7839d02d6 0x19c4232825904ae 0x1b9c09d86230cde))))) (q (q (q (q (w 0x1445f6810f16fa 0xbfc18c831701d2 0x123c08c82f505fa 0x122c4918875108a) (w 0x2ca440487ef141a 0x385c34d8bad125a 0x215446f41199252 0xbfc0ac81910566)) (q (w 0x66c17a82fd031e 0x29b40078b8f0db6 0x188c32d865917fe 0x17c449385e7106e) (w 0x1a5c49481190bde 0x12343fa848b0d36 0x2ca4404899d091e 0x4665d6892d1c2e))) (q (q (w 0x29dc091c31716f9 0x464273c6eb1c36 0x249208ccbad125a 0x43c31a8159170e) (w 0xbf430d8319124e 0x237c191862305ea 0x2fe452489e90d9e 0x12343fa869b0d2e)) (q (w 0x24bc2458923091e 0x5342a0823a8aa3 0x190436886cf124a 0x14442f387150c46) (w 0x249c2f786090c0e 0x211454a86b30d6a 0x1b4a11dc8a510ea 0x144617a83230fb2)))) (q (q (q (w 0x1544496823b05fe 0x200c4f8869b0d2e 0x20044f28809133a 0x122c4918e171652) (w 0x144211dc119125e 0x1882288c92f0d36 0x179c4c782270842 0x272a2a8c697138e)) (q (w 0x19c411689690ea6 0x189c2e685430a82 0x15062af85f1158a 0x2e1c3a9c33111bd) (w 0x19403181590cd2 0xc8c17e8129021e 0x249c2a886230da2 0x8ec49485110a82))) (q (q (w 0x1a6c70b8119125e 0x122c49188a510ea 0x123c24687f502ea 0x1fbc40187df05a6) (w 0x2ca440089e51012 0x8ee1f489888233 0xc64288c31700a1 0x237c4be8d4e8a83)) (q (w 0xcac35081a91002 0xb5a2a8c2c30336 0x215619586a118a6 0x2ca24c4c65f0dc5) (w 0x6ac60149e9941a 0x28be13586a11006 0x644161876712cd 0xef23b3c11911e6)))))))) (q (q (q (q (q (q (q (w 0x1f4c2d08bad8b66 0x24944938bff1c26 0x1df4191855d0abe 0x1a843bd880305ae) (w 0x28bc0c781db13d2 0x1a5c13582c30602 0x12343fa869b08ee 0x1d9c08c88f3091e)) (q (w 0x21540ed818e945f 0x9ac16183010aa2 0x1a6c34b8a2f125e 0x23cc247848d0fea) (w 0x3a08cc7670232 0x17f45d141f783ee 0x168460f85a28aa3 0x21562f889268ecf))) (q (q (w 0x273631a8aeb1399 0x2dc2517c34b1bc5 0xafc4604aeb8b6a 0xb2c35542c7858e) (w 0x2ef25f6c5bb16e3 0x46c5444bbd862e 0x25c4541820b0286 0x205c4128d3306ca)) (q (w 0x14208dc3110f0e 0x50e27e810307f6 0x13fa544c48b14f2 0x19fc11441438286) (w 0x6c415746858d0a 0x300e31d8d2697ff 0x307e0c3818303a5 0x1b9a3e0c7c10ab1)))) (q (q (q (w 0x11241de4c53868a 0x34764f88ba28893 0x349e2b985710069 0xc0c63a89ef0f09) (w 0x362637b86e493df 0x44006800f0fe9 0x374e6e982f49bbf 0x385e325864d1b61)) (q (w 0x11640b18251001d 0x3400887ba9c33 0x58c22c82511c3b 0x3886121868c9c3f) (w 0x387a711cc450b45 0xc441b24e199c32 0x389620185e49c3f 0xd34713c0c50561))) (q (q (w 0x382e32e8e0a9c53 0x25762d983b712b9 0x38ae25488330161 0x38b61a5834d0021) (w 0x2ec2717c1ad0565 0x9ec02e4e31860e 0x38d666d82d89c67 0x7fa71bc3070886)) (q (w 0x9e417e8bc10432 0x1afc09c4e3982ba 0x15c43f34e3b815e 0x3c44c04e3d8ae6) (w 0xcfe3bf833e9303 0x140a3bfc6530dcd 0x38fe2458d0713b6 0x387262fc56518bd))))) (q (q (q (q (w 0xce44b44e1d801e 0x12445a24337866e 0x278e4f186a08673 0x2440674b45971e) (w 0x9341ab4e4182b2 0x57c0ac82fc849b 0x1441fd8be29c87 0x391e4b682969c8b)) (q (w 0xad415d82af0465 0x392e18c80509c93 0x255418886251719 0x39364a08949129e) (w 0x3552727c2bf1aa9 0x39464a8894b0586 0xe8421183cd08b5 0x394e27e848b0746))) (q (q (w 0x122c27e84530dc1 0x395637b895b0a8a 0x239c4728b7911c5 0xb943654e5791b6) (w 0x15043654e598a02 0x397672c83f31cb7 0x397e48984c91191 0x397c25a84bf118d)) (q (w 0x39862dd83a09cbf 0x5c2a28e5d1caa 0xfcc2dd8d469cc7 0x398c24584fd0d3a) (w 0x151472e8e5504fe 0x24a454989269cab 0x2564669894a9cbb 0x21ac2c34e6392a2)))) (q (q (q (w 0x399e37a86c29ccb 0x39a649484bd129d 0x132c4a48cc912ad 0x39a473287cb13ca) (w 0x332426589549993 0x15cc0d5818f0322 0x28c42bf4cc98b7a 0x157c734c6d31ccb)) (q (w 0x1a72735c953128e 0x33544404e6d8ae6 0x200c4008a1313ca 0x8a412a8e4d1652) (w 0x21ac73585b3032e 0xc8c13f8cc90a5e 0x33241ce80511cc6 0xe2c41b84fd0a5e))) (q (q (w 0x122c72a827f0646 0xb94365810305e2 0x226a664c95b1a0e 0x63c7288b2910d6) (w 0x8a412a81c31c9a 0x9fc1c585b3032e 0x40c02884010d96 0x332400b83f3073e)) (q (w 0x256c68382f105ca 0x226e13f869c8387 0x3982664cced125d 0x242a676c1c3002e) (w 0x2902726c93f0756 0x24b44a5894315da 0x32cc4a94e6b92b2 0x39be29c89249967)))))) (q (q (q (q (q (w 0x30f44ac4e718242 0x13f41f98d7c987b 0x70c676848b002e 0x24a47268dc89ce7) (w 0x21ac4a9893f128e 0x220463c8b789b93 0x31e6488894d128a 0x372463c8e6519a9)) (q (w 0x254266aca4510d6 0x3354735c90f1cd6 0x14bc22888370b76 0x1b2c72a838b1ce6) (w 0x122c7368d0705ca 0x70e13f81c319da 0x394a676c6f10d19 0xe82729c5450c9e))) (q (q (w 0x70c00b895b0b6a 0x39ce06f88209cab 0xfcc73ac5b9073d 0x39e600b8e531cef) (w 0x21fa632cc651291 0x25044aa80471462 0x39dc27e4e7b9292 0x70c72a848b002e)) (q (w 0x226e2b9889a9cef 0x16e42d684cb1cf5 0x39dc22888370b8a 0x70c191838b1cf2) (w 0x395468382e50d96 0x14020e1c1c30b6e 0x4341aa8e558a8a 0x4c1d1831f009a)))) (q (q (q (w 0x70c0338065002e 0x23cc23c88f09cef 0x24642b289169cf3 0x246c23c89289cfb) (w 0x23e462d88d09cff 0x23d464888cc9d03 0x3a162b285909d07 0x38c072812d0165)) (q (w 0x169c0c3869c9d0f 0x2a4e549894a9d13 0x15fa51fc26b147d 0x2a4c4a84e8b90d6) (w 0x3a2e5098a939d16 0x3a360868127094d 0x70c03280131a0e 0x24aa0e1ce770916))) (q (q (w 0x39de265890d0976 0x3a747c1270219 0x1402748c34d0696 0xe82749c16302b6) (w 0x39ec4ab4e95802e 0x3a565cf8e949cf7 0x3a5e12882490bcd 0x1b44659862d1cdd)) (q (w 0xb1c3504e998da6 0x252c2f88950858f 0x2d945494e9b90d6 0x3a763698a93904a) (w 0x3a7e1a38349001d 0x38fa750c1f5031d 0x3a5424580131d1a 0x15dc74b4e8d80c6))))) (q (q (q (q (w 0x29e2746ce8d1d47 0x3a752c16302b6 0x70c74a8ea51d1a 0x3a54245889a9d1b) (w 0x108c6764ea79d1a 0x8a2676c5b9073e 0x16f41ce8051032e 0x94400b8ea719da)) (q (w 0x3c1a382430492 0x1b2c0e181031d4a 0x3a3474a8e3f05ca 0x254c42d888099db) (w 0x399242dc86b1cd2 0x252c4a886d30be2 0x29142db885b12b2 0xc8c1c58ced1cda))) (q (q (w 0x276c27e852f04fe 0x38fc17286cb0916 0x3a54752800f068e 0x3c7518e8d0386) (w 0x70e0e18e951d4a 0xe841d28015101d 0x33b6090894e90b7 0x25644a2888d14fd)) (q (w 0x1aca732c9211222 0x2a444a8486b90d6 0x3a747324a919296 0x124c02f4e65948a) (w 0x20642214e698922 0x15fc257870f1cf2 0x216e5cf885a9d1b 0xdfc34e4b9f80c6)))) (q (q (q (w 0x39a45cf85029d2b 0x2347474b9f863e 0x3a76033854e9d1f 0x70c5cf4ea380c6) (w 0x3440783a2973f 0x131c478480f8022 0x4400688469d4f 0x124c03048479caa)) (q (w 0x151427e8e558922 0x3aa440788469d53 0x124c0344847863e 0x140c28084911d57) (w 0x3a4c423885b063e 0x211e0e18b9f063e 0x216e16182b711d1 0x42c1778e9500bd))) (q (q (w 0xc7c0e18e690a06 0x16ec6344b9f908e 0xe843f88ddf0972 0x3a4c7548011001a) (w 0xbbc34e4e95863e 0x12441bf85031d5b 0x256c18f85b50742 0x2d9c3dd4eaf908e)) (q (w 0x13f424883a10f8e 0x39925b3c31f1332 0x2d9c29785b10b76 0xe2c74a895b1d5e) (w 0x2e7c42381c30646 0x140c085806896cf 0x399618f8eab173f 0xb9473284910a05))))))) (q (q (q (q (q (q (w 0x396436186dd0d96 0x70c18f884716ce 0x2d9e0738820908f 0x56c72cce8f1975) (w 0x11ba732c8471c7e 0x23e274ac3d30846 0x3aae47b88fb1aaa 0x322757ce8f094d)) (q (w 0xdec1de4eb18122 0x3ad626688ce9d67 0x39da75bc3cd1d65 0xaec4764eb98b56) (w 0x2554718894e9d77 0x13f2718c8fb1292 0x2a4c74c4ebd8916 0x2442549ca450b8a))) (q (q (w 0x31e44a94ebf8976 0xdf40304c7992b2 0xe6473b4ec193b6 0x1a741bf80689d87) (w 0x15fa762c3450916 0x1edc2af85f7142e 0xd1c75480111aca 0x17c1bf8b269d53)) (q (w 0xe2c7628ea906ae 0xb9436582ef1d4a 0x38fc0858ec109fa 0x211c2458e650386) (w 0x3996033834e908f 0x39e06f82a701cd 0x23e256cc26b15b1 0xb62754c8f70be6)))) (q (q (q (w 0x38da762c8fb04d6 0x25244a7826b0be6 0x199c45d4ec791f6 0x3b2e238845a9d93) (w 0x144c48c8bb11235 0x3aec3504ecd8d6a 0x124c6ba4ebb92ae 0x3b3e00684511aeb)) (q (w 0x3b464cc8ec109f9 0x37aa571cae3008d 0x37b2769c25117ea 0x140c1d18697009e) (w 0x203e18f880f0022 0x2ccc76ac04f1bd5 0x395427e8b2f08b2 0xc7c7498ed3101e))) (q (q (w 0x35742dd8820901f 0x33b44a04ed78916 0x3b664ab8ced92aa 0x258c65f8ed700bd) (w 0x211c40782511da6 0x3abc27f4ed78386 0x3b541cf4edb8916 0x344174cbf997e)) (q (w 0x352c76ec0111dab 0x3476d86df197e 0x3b5c24589750022 0x70c423880f1d4a) (w 0x3b7e4178c68997f 0x1340258d471bd9 0x3b866608503021a 0x122c770839900d1))))) (q (q (q (q (w 0x211c4078ea5197e 0x3abc6834cbf8386 0x122c76d8cbf001a 0x70c423880f1d4a) (w 0x124c27f480f9dae 0x17aa65fc15b00ba 0x13f4280869705e2 0x9444b1805e9d5f)) (q (w 0x1a5c17885029daf 0x19a2770c5e50bd2 0x31a2771c5b50b5e 0x1fc40308ee3098e) (w 0x1b7c22c80110742 0x35d47578ed71dc2 0x211c0e1831f1d26 0x1a1400c4e93901e))) (q (q (w 0x333c2c185fd0322 0x352c15f86a08d0b 0x1b84342870f1012 0x28742ae8b270bba) (w 0xe2c1a287d30466 0x7cc01b848b09fa 0x359401c82ef1512 0x3a9453c82e50d96)) (q (w 0x266419c805f00c2 0x1a160e18847101e 0x17c0308ee31dbd 0x16d476e8c689d5f) (w 0x15bc50e81210032 0x1a143dd8eaf0bce 0xb9466086cb1aca 0x13f402f806103e6)))) (q (q (q (w 0xce44cc8a8914f2 0x122c40788470386 0x153a172ce931d4a 0x3a944078067068e) (w 0x352a342c2e51d26 0x258c7708cc1105e 0x3b3c42381c30dbe 0x3a9440782e50d0a)) (q (w 0x1cac6ef4d4b9d26 0x287436b882515c2 0x17ac3da855b0ade 0x116470c82f10022) (w 0x330477085030c46 0x3b3c297848b0646 0x1842a74e199d4a 0x211c0e18e190732))) (q (q (w 0x203c17286851d9e 0x70e6a58e931d4a 0x4ae095815b0219 0x284c4f886b11521) (w 0x1a16095850485cb 0x11d4248880f802a 0x29f65228a7c908f 0x2a4648c84b9124d)) (q (w 0x542a28e2d168d 0x3a726a5c491002e 0xd560b1835502c6 0x124409585051a96) (w 0xc7c23a8b33002a 0x253a6a5c1c30852 0x1bda70cc95500ee 0x1b8457a85af0b56)))))) (q (q (q (q (q (w 0x9444ed8505021a 0x147c245806700c6 0x3a4e0e18d4b0a3a 0x3a760b880e71041) (w 0x276c2824eaf869a 0xd3a76bc06502b6 0x3a6c1724edd9d5e 0x20643588c1c85cb)) (q (w 0x3a6c70c857f0e1e 0x9ec13e80609dc3 0x3a4c2dd8edc9dcb 0x147c214839f07ae) (w 0x122c76b81c30942 0xdf43424e939a96 0x122c0e18e93002a 0x169c5224e939a96))) (q (q (w 0x1a347704edd8ab6 0x3c76a4ee78486 0x2c0c775c0111dd3 0x1b740b18ee71ddb) (w 0x2d1a773c5450dbe 0x35f400a801706fe 0x1dc00c4eef8696 0x3c1cf85b51de3)) (q (w 0x3bbc008800d1aca 0x22bc74a8edd1dce 0x58c36f85451d6e 0x10a4283838b1d26) (w 0x70c6a5851d0916 0x3a5653e8e6a9d27 0x5547394edd9d36 0x39da773c15f1ce7)))) (q (q (q (w 0x16cc5494eef8b72 0xc8c1c58e771dde 0x70c6a58e930a3a 0x3304407839e9527) (w 0x10a46a5880f8916 0x2a4e54985bb0386 0x2a4a6a5c2511c41 0xe921aace9306aa)) (q (w 0x133a407c429101e 0x5c40068c6901ce 0x133e1a6834b1d22 0x2a4e1a78dbd1ce5) (w 0x38860e185b9101d 0x62423c31f108d 0x35940068a1d1b56 0x3a4e5e38c4f1ce7))) (q (q (w 0x3a4c32c8e911ce5 0xd341a58eaf0b5e 0x26c02e4e738a0e 0x1b841288a929d27) (w 0x39cc2dd851d0dee 0x2a4e702851d0a3e 0x2a4a739c00d1a31 0x10a464c838b1c42)) (q (w 0xe6425083d307ae 0x70c1aa880f108e 0x17413e809a9527 0x3886647815f02b6) (w 0x7c400785771799 0x38842dd8e9c979b 0x17146388e989c43 0x31c403b88f898e3))))) (q (q (q (q (w 0x156c2b78e19183a 0x141c19183591d2e 0x38842dd8ee70a3a 0x12841cc8a930b72) (w 0xf5c423848b0a3e 0xd540e1838b101e 0x5c5978010908f 0x2a4e21484751666)) (q (w 0x58c2a284cf069d 0x26c0618820899f 0x153c1ac80691dca 0x58c5e685b5099e) (w 0x35942ad8ef0899f 0x1b7c2a287fd001a 0x2cce28e81630a0e 0x85415382a9039d))) (q (q (w 0x3b942f4809b15e6 0x153c1ac806908b2 0xe7c1eb84cf1666 0x13bc27584290716) (w 0x38145e684a10a3e 0x13b476981631526 0xa9e1aa81c3108e 0x258c154c4590021)) (q (w 0x58c2768ed3054e 0xa9e0e18355108e 0x1b821aac18f00bd 0x29044a8435984a2) (w 0x252c487892d1286 0x23cc05c88c2899f 0x262e4c58b78908f 0x2a4e4fc8ea90d61)))) (q (q (q (w 0x2cce49084c911ad 0x1a12638c4cd118d 0x1a1624880150806 0x19a270ccaa711e5) (w 0x388627685e508b2 0x23bc754c4bb11e5 0x23942f988e69d5f 0x17ac20086689da7)) (q (w 0x3b9674b81f30bce 0x1a82773c4750385 0x3bce74d8ef18fa2 0x39ca770ca451dc1) (w 0x7cc5e685e70cb2 0xd1c2dc85b31dc2 0x2cdc41f4e738692 0x297c50982fb0216))) (q (q (w 0xb4416381cf1006 0x2f1a163c6990ab6 0x1efa41fc5450cb2 0x36c46b280df058e) (w 0x2f340dd883f001a 0x16e42d98ee103e6 0xd141a483471ce6 0x6ec0e58b668377)) (q (w 0x32641cf83d707a6 0x128421485070716 0xd240b88e050a3a 0x70c77382a70a3e) (w 0xb1e1a18e9c8377 0x297e34c85771d25 0x249a5b3c1631dad 0x147c1634bc78a72)))))))))) (q (q (q (q (q (w 0x39ec53e8e50858f 0x2cdc4ac4a7d9d36 0x284c4f28e9912a6 0x33b259bc8031002) (w 0xad459b8ebb0d42 0x13d404d80cd1786 0x9445fa805f02e2 0xc8c2838a7d00c6)) (q (w 0x57c0848e92966f 0x156c34c8b3706ae 0xb1c53e8ee50aee 0x147c24585070646) (w 0xf5c2d9851d1c0a 0x1284153838b073e 0x3b9c0dd84291cea 0x7cc2f541bb8386))) (q (q (w 0x256c76181ba858f 0x29f675685048377 0x2cde1a385450021 0x19c44a88a85128d) (w 0x1c3c50988190fd6 0x58c1544bcd8afe 0x3a5c4b182f10a0a 0xdfc1be84910bd6)) (q (w 0x33b6761895a8553 0x39ce12482430451 0x6ea73dc5b5073d 0x35f60e184291afa) (w 0x29f62488b3714f9 0x10a459bc5bb0749 0x3a760dd81c31d27 0x1aa2756c5b70375)))) (q (q (q (w 0x16c474a4ebb8396 0xe647568e9b14fa 0x141c1c58e9d0a3a 0xdfc1be81bb0386) (w 0x35f4154849116ce 0x18d44a341bb854e 0x189c49e41c3927e 0x2dda0e1c1c30c5a)) (q (w 0x2c0a153c6b5150a 0x1944ed42a99dd2 0x43253ec4fd1db6 0x151c7764b77801a) (w 0x147423a4d7d8a8a 0x3a76245895a9d2b 0x23f2756c32b11ed 0x10a427e4ed78656))) (q (q (w 0x2472772ccc1073e 0x227c1594ee78992 0x21ba672c00d19ca 0x3241564a319462) (w 0x217404982aa9deb 0x29f418f4ef78562 0x5747474ef989fa 0x3bf671f8c3b1df7)) (q (w 0x3bfe74a8ef912b6 0x3ab64938ead1441 0x234780cc4f00b9 0x3c0e27f8edb0cc6) (w 0x140a782c4291ce9 0x142783c4fd1df6 0x3c0607f81071e02 0x17aa784cf07094d))))) (q (q (q (q (w 0x179a785c57703e2 0xb72786c57703ee 0xcc446c4f0f860e 0x3c4e05588209e23) (w 0x276a78ac6f70dc5 0x3bec2534f1788a6 0x3b8253eca7d1c7e 0x141c214839f0b66)) (q (w 0x246c09089169e33 0x140c57a88849e37 0xc7c02685b309fa 0x3c6453e83a30742) (w 0x13f278cceef0716 0x3ac278ec6e71e2e 0x6b415582b30592 0x3c7e4b284429d63))) (q (q (w 0x3ac46724f218afe 0x3ac674e8f1899cb 0x17ac64181f71bd9 0x11d41d1831f009e) (w 0x22ea6f6c56f1796 0x1b643e985e7048e 0x15bc5e58d450a8e 0x5745bb4f198efe)) (q (w 0x17946f8804d0cae 0x37b4660839f1dca 0x37b62d98bcb0ade 0x3c8e77781bb1b11) (w 0x172719c27d1c65 0x7b42f34f25820e 0x27e447c4f278cb6 0x17f46d788f49e53)))) (q (q (q (w 0x284c4f88f2913f2 0x3cb603186689e57 0x10042538edb1e06 0x5c406f4f2f89fa) (w 0x3cce0cb818e9e63 0x218a79ac4bd11bd 0x141c76c8c1d1e56 0x368c1ce838b1e5e)) (q (w 0x3ac46f68f230b7a 0x2d5400c4f239dde 0x2d566b28a1d001e 0x2d52797c0af1041) (w 0x69c0c74b55801a 0x15dc0fb8197001e 0x1444108d5d105e 0x256c1ce84a71e5e))) (w 0xf4c41f8f230a8e 0x3ac46f685bd079a 0xf379dde 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,1153060607526346949),(4,169328549060628),(5,1148524568480202803),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,9335011874682304741522),(17,25692219484141622464217094),(18,896282853212880934),(19,1400997),(20,563000534916071460),(21,851282594758877330),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,13423018121),(31,15089778950057228369924),(32,130306960498860),(33,170432825581606),(34,70126220951337324852560035),(35,1720444883825385534),(36,1711436583985127484),(40,13691617436),(42,14942214005766452543494),(43,197370860912727),(44,210015244574799),(45,572008833749540889),(46,106663500832914),(47,106664373272722),(48,113812473921682),(52,1144036913919049874),(55,202317723713553),(56,4612172439626495442964),(57,10805805208),(58,89620667891861),(59,563012082405703748),(68,126033542186047456325828627),(74,15167840403),(82,68725181399065),(84,10182981046451145187346),(88,85772108734610),(89,116558702747794),(95,1582161660512826952449269436645382),(96,10256777031044749778965),(100,86871620378770),(101,100065759912082),(102,100066162573463),(103,100066162565266),(115,7047480482860056608904),(140,117112149319766),(141,1039908021006457467783245512708),(144,69827377897575),(145,1139532216055341243),(149,995400533492850834),(161,71032583247640519694049452),(167,124825059142337090847719446),(169,828748103612006536),(184,10805821596),(185,131955422773452),(191,1342132618984276011),(204,11544076450),(209,1324087980348203042),(210,1324114368627269666),(221,1062977619862528191),(225,1080992568865448047),(227,1049443179064344726),(228,936859236566507685),(251,1058459173606678686),(258,1342130966160039973),(259,1148521271623344298),(262,27985068067),(264,13135468945795038199853),(265,128452353101016640017219620),(281,927841590474686518),(285,145655974592827369775372087065332959723524),(294,1144019320927740062),(301,1369155862660497452),(306,131953275027628),(336,1148520721666203814),(339,1711496513744511068),(340,631424381664594305662957502622),(348,1724912746170343449),(355,8707921672961711890605),(370,126039814934830801083924548),(386,1387141124581466137),(388,114859537981652103437107245),(389,208915598368797),(390,11807303349947962114093),(393,25502392365),(398,16912982202),(399,14228742341),(411,118477608298068373619736582),(412,1058467972988494019),(413,11437553315291949621270),(414,93696436745360302324047897),(415,122106156644342787438133278),(424,139650796044470),(425,9445872498505571590354),(426,559607537227072307414397386898),(428,1153061707239121071),(450,70730351792736862132076698),(457,1715905546915610656),(459,11953868503918762827842),(463,112163609419970),(464,116561655931074),(465,116561924366530),(466,116561924391109),(468,4685936919366223913033),(473,12027664488512367419458),(478,113263121064130),(479,126457260597442),(480,126457663258823),(481,126457663250626),(483,1085496718383702214),(511,7637866384454172639403),(521,208915598770268),(522,1657386792661917765),(524,126034501605920164077453380),(539,1657386792527847503),(540,210015244394575),(545,208915598770235),(546,126941269766614630185648198),(548,114912388505794),(563,12396716465226540220488),(567,114912791199944),(568,131955422757064),(569,131955422773448),(570,121510263562434),(574,1878054926387961875),(580,123313754401981196552126482),(586,119860996235427),(590,28253503523),(599,486442641329258546),(613,1638521),(615,108208159095515029616263292),(627,1148557009375371451),(648,1139522868595875996),(652,1711436583582269469),(660,130305551278274),(672,139101912670395),(676,17047478490),(678,1144046262788341983),(680,208915598811227),(681,1441204111722119224),(693,1878059874593038386),(738,17047683198),(745,14462751801482010001480),(770,1657393389933281325),(780,138554573168874),(781,71939757254703061325463715),(783,138554371817629),(816,1144046262788374758),(817,112161730027669),(834,71032583252144118314819770),(840,13135468926553584599060),(842,237501088940082),(860,20771418766623103065175181218470658098),(892,14351864145614343290884),(893,563016481458847800),(894,14499438098204019703812),(895,1769969080590188548),(896,14647012050793696116740),(897,1703885825068828578298268649308164),(898,14942159955973048942596),(899,14794631044877875544068),(900,15089787958356128956422),(901,1148557009912447198),(902,115158043577132507074068530),(903,3481957),(904,3547457),(905,117112082825237),(906,14315015698961427202052),(907,14499483139698522718212),(908,14610163604140780027908),(909,233103042428978),(910,14942204997467551956996),(911,231453774987314),(912,14351918195407746891782),(913,234990830374753901008364115624510278187228067623206918),(914,14610172612439680614406),(915,9408974521053518610654),(916,235302065684530),(917,13208364209366475923529),(918,3514715),(920,3219733),(921,3252501),(924,3252503),(925,990909030104277149),(926,3186971),(927,3219739),(929,3547451),(930,3383643),(931,3186983),(933,3252519),(934,3285287),(936,3186987),(937,100064081657919),(939,17614096474918247351157474233877225490),(941,3416379),(947,8560329705973391835302),(948,3449141),(950,2629943),(952,3449143),(953,2941239),(954,3547447),(955,3383611),(956,3416411),(958,229254751731762),(959,1148547113099706558),(960,1387141674337493012),(964,1724912746170351648),(965,3219787),(967,1459212463790161989),(970,3252551),(972,2711877),(973,17181909193),(974,12212041833064035303428),(976,927843789497942074),(977,1035934577795940454),(981,873787398353469464),(982,3449173),(983,3383639),(984,9408681751339450286230),(986,900826588974825544),(987,1053948976305422442),(989,1144020968852832382),(991,1116999371088609400),(992,4685968442364458041376),(994,3514721),(995,1135013769598091388),(996,2892097),(998,544994935116857380),(999,1387141674538827812),(1000,207265190395972),(1001,1148547113099509926),(1003,1387177408465354772),(1004,139652272644191),(1006,139103053766828),(1007,3416427),(1009,3481963),(1011,873798394140835894),(1015,3481969),(1016,954869784503271508),(1017,227055728476210),(1018,106663500726358),(1019,1071985919098699949),(1020,136904701452472),(1021,8670974137771211972808),(1022,71939757254721205549359317),(1023,623994324130717185556929396884),(1026,1071983720075436230),(1027,76171182144862937689981130),(1030,8781690634857503539346),(1031,67103537435890781596934330),(1033,2292105426830165765949484571869188),(1034,4612172440176251256852),(1039,3137905),(1040,2031768),(1046,76171182144862936817508547),(1047,106663500726393),(1048,1245305),(1049,117112082825373),(1051,1062978718233223331),(1052,1441184869865873447),(1053,9298140914980463673540),(1055,9408897943914786971846),(1057,227057674674231),(1059,837753097467387927),(1060,119855156797526),(1061,1071984270166769859),(1062,122607761547410),(1064,7859249834636969795720),(1066,128650444644438),(1067,7859249836836194402440),(1069,16644489273),(1070,122605748281490),(1071,129206912049330),(1073,3407993),(1075,1720444882952609847),(1077,1711499815500619836),(1079,195720318378052),(1081,107603031895715890569510980),(1083,1720477324451766366),(1085,208915598762043),(1087,1603407919570575428),(1088,13135225823437870047300),(1090,1004404981955256466),(1092,109411956125732189210689610),(1094,1144042956669296749),(1096,210015244501051),(1098,169328817659940),(1099,169333179736100),(1101,127007687401635),(1103,113261375971486),(1105,210015244501023),(1107,25636626463),(1109,208915598639181),(1111,113262516822174),(1112,64383048328715367900954771),(1114,1116993324109987942),(1116,4686036005154961473596),(1117,8781690634858308944030),(1119,10403119255),(1177,1053962167961600093),(1197,2031828),(1198,1040442027928903859),(1199,71939646596776409353797790),(1200,824246703007907976),(1201,1071986469458452675),(1202,3121509),(1203,169332911333412),(1204,14462598659850004201478),(1205,1582191371073917402547305542893572),(1206,2089281327771555914135819929124868),(1207,68312389428000567846273219),(1208,25502392428),(1209,25502392433),(1210,9408897944465281007823),(1211,139104127639708),(1212,34156213174254881469030473),(1213,195724143591522),(1214,3383607),(1215,1387168615258095672),(1216,15121510078609214046209153087049875460),(1217,1139543212782231701),(1218,1062978719374139562),(1219,1612350796187099174),(1220,1153061707843092655),(1221,14056981996249688105033),(1222,495455339551440964),(1223,1139541013624758459),(1224,107212853936277),(1225,129208120131762),(1226,18740564065547416412274708),(1227,93694961032856553415655449),(1228,999920078253678739),(1229,544759813722670512407171031194),(1230,3481959),(1231,3456755716564354659121853792878012350811127812),(1232,1697890048626016276),(1233,195721459228708),(1234,1148557009375576286),(1235,1148557009375445199),(1236,7010609527555657932954),(1237,8191345281054270775475),(1238,128657827389637),(1239,130305752391836),(1240,8080520683831013228691),(1241,1148554810352320734),(1242,131404995747998),(1243,3383659),(1244,3121515),(1245,68726859587658),(1246,1630371791967707210),(1247,1085496718316355754),(1248,1121523315976487078),(1249,136904701427875),(1250,1630365194897940522),(1251,1071985917487964323),(1252,1148549312122773662),(1253,1342104578082299938),(1254,572015983461122086),(1255,76170997623371307947630762),(1256,195720318345252),(1257,3383655),(1258,1387177408666730532),(1259,4685954936513512489010),(1260,169328549183493),(1261,128656686538949),(1262,23891599365),(1263,13208364209366475857993),(1264,208915598630972),(1265,24093073464),(1266,3383679),(1267,8670969634171383210138),(1268,3448953),(1269,33249260510082084213694514),(1270,3137845),(1271,4612095880082298961945),(1272,3416445),(1273,1153061708514517182),(1274,8670969634171383308442),(1275,77380661380311127192035504),(1276,208915598639163),(1277,1724940787072729136),(1278,227057674731582),(1279,8670960626972128469146),(1280,169883070087230),(1281,1603350194404778020),(1282,210015244378174),(1283,1711436585461702748),(1284,544992184458739750),(1285,572023680512278584),(1286,3449209),(1287,990909030104408265),(1288,139104396091548),(1289,3416421),(1290,3416373),(1291,23958888556),(1292,1612398075388420194),(1293,140204444623079),(1294,1035941175671111782),(1295,1153061707843354831),(1296,210015244443710),(1297,1148521271623344282),(1298,1071984270166999223),(1299,1612358493171146790),(1300,196819494158374),(1301,196819964190790),(1302,1612358493171146822),(1303,1148544913472151727),(1304,210563725353028),(1305,1720444883556876367),(1306,8080529691030267969683),(1307,983045),(1308,208915598811228),(1309,71939794188723605458084010),(1310,1558296054712688666),(1311,1414199006632304666),(1312,13208377722364716834889),(1313,1157564759124418793),(1314,15705358435),(1315,3449175),(1316,210015244501047),(1317,25502392411),(1318,210015244443703),(1319,16711753912),(1320,227057674674238),(1321,230905831325788),(1322,1148554810352296158),(1323,17181909145),(1324,3137917),(1325,572025879401291831),(1326,1071985919501590726),(1327,581900432752898156115484917908),(1328,17181909223),(1329,210015244632119),(1330,1720444882482847799),(1331,28455149624),(1332,9408924972110828871846),(1333,1044948926493917320),(1334,9445872496305608679618),(1335,8781695141208057569443),(1336,1085495069048692899),(1337,8560329682882506653832),(1338,1117025214779031651),(1339,1153060609002741948),(1340,999920078253891738),(1341,470968576149796767899684002923542193684484),(1342,70730278001253669399994554),(1343,563009333962121289),(1344,1387155418501234713),(1345,25502392412),(1346,208915598762076),(1347,175925820317728),(1348,71032583247640519895376044),(1349,1720444883825385527),(1350,1396149973103861782),(1351,163424407381511107640194809860),(1352,128657088520298),(1353,14020606488585171869788),(1354,208915598762044),(1355,1396148323769270294),(1356,93694961019345754533543961),(1357,117571246064808974679588868),(1358,126458804101314),(1359,1657386792527667248),(1360,1657386792662171721),(1361,1396148323836420118),(1362,196271215042620),(1363,210015244632151),(1364,563012082405703716),(1365,1720444884228071511),(1366,1612358492768493638),(1367,8634112169872106864802),(1368,1148557009375559900),(1369,1148557009375559868),(1370,210015244476475),(1371,579423041849166354041907200154),(1372,23891632173),(1373,8781690634857772146851),(1374,139104059367485),(1375,1121496924475932822),(1376,140754602934383),(1377,9335052420825128517834),(1378,1720444884228071518),(1379,130306155331784),(1380,8338874184453332582546),(1381,68312352435422232300568732),(1382,17181909175),(1383,1153060609002922204),(1384,127008827916394),(1385,936859236566106183),(1386,1612349146651091017),(1387,128658297348243),(1388,172627486793754),(1389,1612349146650828835),(1390,1017928977594400950),(1391,1071986469458731210),(1392,3449191),(1393,1616862092395864126),(1394,3137847),(1395,508965588677738564),(1396,195728975347780),(1397,140204444623049),(1398,1616862092798517335),(1399,126459072594119),(1400,72241988714110318246510746),(1401,102266259726501),(1402,128658296758419),(1403,117112081784853),(1404,12765845008632473411666),(1405,102266125508775),(1406,1612350796187099206),(1407,981897982089142466),(1408,1715923141249335328),(1409,9408956492909703970936),(1410,563016480049299512),(1411,563016481123303480),(1412,4686036005155968368732),(1413,4686036005156035477596),(1414,210564866080828),(1415,25703719004),(1416,12483739699),(1417,1071983718196175011),(1418,1616854396015837264),(1419,4685981961960506974281),(1420,4685981960860659859529),(1421,1585318752055590937),(1422,4612194985665668808784),(1423,563009330807717908),(1424,1896074820777869348),(1425,17181909233),(1426,27985420380),(1427,124259512524978),(1428,3080313),(1429,1396163717401862169),(1430,1711436585461579836),(1431,8670987650768714547362),(1432,136902688039065),(1433,139652205052030),(1434,70730351788226115544768659),(1435,1121524414548639941),(1436,210015244632123),(1437,14056914439506498437162),(1438,71335294326897291684176051),(1439,139104865722587),(1440,195726291075170),(1441,13135041162660484579426),(1442,544996034964029478),(1443,8338874179505261658258),(1444,16711999672),(1445,124259512377522),(1446,671105071203156018),(1447,17114800369),(1448,1148557009375518942),(1449,1630365194897940554),(1450,7221161813223830109583615036997700),(1451,7010605019007691284634),(1452,71032767638504118662086810),(1453,1657393389933281360),(1454,70730351788226115544473747),(1455,563000535117389846),(1456,572025878327255062),(1457,77077802650513079706960030),(1458,3449189),(1459,8634062630276407222431),(1460,124258908332215),(1461,1153061708111864030),(1462,1153061708312830127),(1463,1153061708514156719),(1464,16712007863),(1465,1396148323836420134),(1466,122607761555607),(1467,7600896323567142273179),(1468,13577366650333239763017),(1469,13758865594),(1470,139103053717676),(1471,2089303612203088261587729672962052),(1472,72846488539929276753395888),(1473,1153060608599883932),(1474,131957302050973),(1475,1040435979809480854),(1476,1040435979876753586),(1477,4612194985665668710460),(1478,563012083210747952),(1479,196819964190758),(1480,140754200109209),(1481,14228717655),(1482,855786745484230699),(1483,8670825501939333480611),(1484,8670825501939333439642),(1485,1720444883825385566),(1486,1720444883825385563),(1487,5152284227084046265861081671360674),(1488,210564866211900),(1489,208915598770267),(1490,1121506818872516758),(1491,855787295844130979),(1492,911196412949619837479378837528),(1493,1387190602873372722),(1494,1049465720596390082),(1495,140754200355000),(1496,1711436585461702716),(1497,11363757330148186365977),(1498,210015244181535),(1499,11437481256048577101871),(1500,25502392349),(1501,1067481766225600674),(1502,9335110951675620638893),(1503,132507057873052),(1504,1004406083547447455),(1505,905324690909896852),(1506,195720317820963),(1507,128651384143967),(1508,14227767369),(1509,1062978720179642575),(1510,5111761502065297146961323725717552),(1511,230905965371454),(1512,138552223965340),(1513,138553297895613),(1514,175926021685273),(1515,1040435980078088375),(1516,9445854468710006407240),(1517,8338932739496235008195),(1518,8892402627248079315142),(1519,71939757146614470708412578),(1520,120960574455877),(1521,8892402629447102578844),(1522,72846562340430663319314588),(1523,684615868609110066),(1524,8818561578617231671459),(1525,1144034160576274525),(1526,16711753911),(1527,279798931323641768027426439172),(1528,1044957722989633672),(1529,1117012562744901725),(1530,8781713157803979694253),(1531,11437260581316170539046),(1532,17047437407),(1533,14630772831),(1534,3858156880637391879129872562009310750438457350),(1535,1040432681274720406),(1536,15435849814),(1537,117572721930475793989894150),(1538,14630469717),(1539,210563054059570),(1540,28317832031714857941190544562782150670487830790150),(1541,14228602938),(1542,16912449621),(1543,16913170556),(1544,229254751731771),(1545,140754200355017),(1546,1703910586891928834940339568640004),(1547,140754199961753),(1548,2150098839976533167854894152990724),(1549,228706942173243),(1550,16912449657),(1551,1044933531653136520),(1552,3137857),(1553,572004985593102361),(1554,995399983804268701),(1555,38365611197765780921311502653806152128594427559940),(1556,1080992566852010065),(1557,4686017989107923009592),(1558,126038375953610293308178468),(1559,139648178307145),(1560,13577375657532561645641),(1561,138551888117884),(1562,14647124667723489001476),(1563,3137851),(1564,7890624882220976496232911356428294),(1565,139102919499924),(1566,139654889177183),(1567,1153060607526346938),(1568,13355938164155175510058),(1569,202317723713613),(1570,131405465313438),(1571,1387155418232799261),(1572,1387155418434175005),(1573,1896069325031907378),(1574,175925820325919),(1575,1071986469458256035),(1576,15704285270),(1577,1148548761762881719),(1578,136355146301539),(1579,1144014369366466619),(1580,139646433140819),(1581,46733405413401),(1582,8560194574893215695001),(1583,4169446102448839639090),(1584,16643710983),(1585,136347965653087),(1586,9150639029325103300719),(1587,196271215050812),(1588,9150512897751291936888),(1589,17047289982),(1590,1270064574820999191),(1591,209465488687166),(1592,116558433779785),(1593,10182981049200192692242),(1594,11806479191216354689049),(1595,14027415752),(1596,628949711139100025437411065924),(1597,8117526774614708166811),(1598,2031623),(1599,991249),(1600,10403119253),(1601,990912328639266975),(1602,1022439721631121555),(1603,15385007945872021471258),(1604,12765570287405265018909),(1605,990909030103998616),(1606,129206710583459),(1607,129206710624419),(1608,175926021677081),(1609,175930383753241),(1610,136347495653459),(1611,124259512279187),(1612,128106796474565),(1613,138551887888471),(1614,16913072252),(1615,8855482102657811251336),(1616,210565000028185),(1617,231454110531634),(1618,828749203123650696),(1619,131954818023449),(1620,131954818023511),(1621,13422485521),(1622,598023),(1623,208915598630971),(1624,14630469705),(1625,139654083772511),(1626,1715904447135498260),(1627,116556621914198),(1628,1896048432230318100),(1629,120960977641620),(1630,8117526774614708150424),(1631,67103500542399335240056991),(1632,13624737989),(1633,136905372786872),(1634,1080980466922553431),(1635,1878059875398467634),(1636,17047388286),(1637,227056332455986),(1638,1715933587817988176),(1639,1603406276679344236),(1640,1607854893543809118),(1641,572019282264440900),(1642,628946084140262221769155002436),(1643,13624737991),(1644,11806425148020893351983),(1645,3121467),(1646,14056842373115293614154),(1647,855786745484386458),(1648,8818399453978650075290),(1649,8892389116999288766630),(1650,7600914342914796273819),(1651,1044945627757707417),(1652,169328817414163),(1653,1121523313090527368),(1654,16644612291),(1655,170980635459634),(1656,574474002033287802400930152614),(1657,1896069325300359218),(1658,209464213651524),(1659,126457663250629),(1660,8117553796212875288733),(1661,9445872493556225515707),(1662,29621708112329671178600470),(1663,9297843628468400013371),(1664,136904768413849),(1665,14966595740),(1666,1148550411768807614),(1667,990912328840634522),(1668,990912326558556316),(1669,209463542431794),(1670,9187528014427953094850),(1671,230905831325756),(1672,208915598581819),(1673,1751954682080706564),(1674,1004406083547381919),(1675,11437553313642615029798),(1676,136352462291090),(1677,1062978720179380399),(1678,229256563884123),(1679,1720444884026613847),(1680,12175256455500821782597),(1681,7748737179928536990979777603788882),(1682,990912328840544404),(1683,127008827957394),(1684,131954214576300),(1685,4612100382582213328916),(1686,1148547112294277310),(1687,170430141227039),(1688,584378731273521082861757259978),(1689,1441220604396503088),(1690,9408897926320587399322),(1691,1144045709810909342),(1692,8670825501388973662362),(1693,1148557009375445182),(1694,1720444882751512638),(1695,72542707243241762295095399),(1696,8560244123836442230920),(1697,1148557009375576254),(1698,1153061708111863998),(1699,124808261599429),(1700,1896074273907949618),(1701,9445818463005819003055),(1702,103914050592914),(1703,170428463505446),(1704,927837191354384408),(1705,122609707712663),(1706,544997684500004920),(1707,23891640325),(1708,1071984270166999215),(1709,1153060609002799291),(1710,990909030103982227),(1711,3137883),(1712,1148547112495440047),(1713,873801144262352950),(1714,1135020367473262716),(1715,8855513644349823500479),(1716,8781713157805858996423),(1717,8560325192478562525320),(1718,6789221562228831101064),(1719,124258908037267),(1720,4685914397519326462002),(1721,242662544862056434120058617881),(1722,990912328102273171),(1723,130307363242181),(1724,5152326321881675633144491138203818),(1725,4169459615997574684745),(1726,1148554259388391598),(1727,1387177408465395732),(1728,124258908020883),(1729,210015244476471),(1730,1017928977057407131),(1731,117269973957713831009583108),(1732,9408974521053518479550),(1733,1396146674501730326),(1734,990909030104375491),(1735,96725281694003296756662304),(1736,855785096552530083),(1737,23958855736),(1738,8781713157805590405283),(1739,886427939687426135477235540066),(1740,1153061708111470767),(1741,138551150084245),(1742,589330490434425815846331203746),(1743,855785096552530095),(1744,1121506818402730017),(1745,9298158932677642305733),(1746,16107839691),(1747,76171182072796546619556049),(1748,7010609527555859275939),(1749,563012082741248068),(1750,72544035633983503530098756),(1751,195720318345284),(1752,113261375897751),(1753,1441220604195168281),(1754,102265051635863),(1755,1135028616360984749),(1756,70126183976784384342171844),(1757,67103463608383188885553298),(1758,860289795624386711),(1759,4612172461069388365874),(1760,1053963822665654466),(1761,4058770141606545268804),(1762,209465488687163),(1763,572025879401316411),(1764,628946084140262221769155149892),(1765,887277853652828252),(1766,1630414673927848043),(1767,38387453497865138430525490),(1768,8818115693112499880028),(1769,7342702750563246543845719276347490),(1770,4686036004055584309303),(1771,63475652987732343903125651),(1772,8707709976289488437291),(1773,1153061708514443471),(1774,819548647207832387062027304964),(1775,113261375897686),(1776,990912328639176863),(1777,1148544913472209071),(1778,107212988154007),(1779,1121527164602957990),(1780,119860459299015),(1781,71939794188730202729169068),(1782,4787230568708710723498737468457146),(1783,1720444884026638391),(1784,8080633286467893411994),(1785,4685968447312394436646),(1786,121508518387863),(1787,76473229060259465408258235),(1788,9335124487216131555484),(1789,9187518994583979081924),(1790,1144046254264148023),(1791,1067477920552427668),(1792,633902376736029476273035395222),(1793,140754602672223),(1794,121510733455532),(1795,9335137999664885350570),(1796,8781695141206715383966),(1797,9408884439712907468966),(1798,1085494517682479270),(1799,7010609527555859259555),(1800,5131989433243117727418520215707794),(1801,9408879925118163730598),(1802,563010433741979690),(1803,1085498917339250839),(1804,1720477320760639546),(1805,1148557009375428795),(1806,1144027566728003710),(1807,1441220604396503072),(1808,42207857228854686786719680753169031342),(1809,72241878051680066983215262),(1810,8781713157805590667459),(1811,7010591510957521100953),(1812,9408668240539762811033),(1813,959382182505414802),(1814,1148531167764930743),(1815,855784546461147286),(1816,114857251139427585899315320),(1817,106664910282911),(1818,14056698240332883968026),(1819,4612172441275964211226),(1820,579423343010606505986220114079),(1821,5213205737435330040287445438906521),(1822,1040456320707346486),(1823,8634067138824910708890),(1824,12215083159),(1825,842270998262964375),(1826,72846562340430665466871964),(1827,3456755715068729765043245875887660757487321092),(1828,510085099804764146317266985017),(1829,1139522868595876012),(1830,8855473093253559672903),(1831,544997684500004919),(1832,9298240005711365873732),(1833,5172611206458158057745763490373826),(1834,120410684907682),(1835,911196413097328924449980784694),(1836,8117553797861068751003),(1837,1139540462862434491),(1838,1603413424443408452),(1839,1736856),(1840,1121524414548582594),(1841,76776087785534663959494724),(1842,932350138709885086),(1843,9372085536505726861532),(1844,120410684645538),(1845,76776087785534671073902716),(1846,127007687327907),(1847,126452360855647),(1848,1035897741673111647),(1849,8707723493685574607012),(1850,1085495616992747714),(1851,2031816),(1852,116560715472954),(1853,9187564044324349452482),(1854,1053968770869780564),(1855,131955623329875),(1856,8855274908481676288062),(1857,11806952137353191014462),(1858,1612349146919657510),(1859,7822248233706993107080),(1860,8781690634858577576099),(1861,15385719596536963022916),(1862,64079931191380099839066162),(1863,102265185853589),(1864,1148531167496429731),(1865,1121524415152685253),(1866,1139532216458059970),(1867,1062978719843868847),(1868,14094456518576280952894),(1869,138554573144173),(1870,16644792531),(1871,1148531167496462499),(1872,68311208692247067823997091),(1873,17047478447),(1874,990912328840503455),(1875,116560715784250),(1876,12482846778),(1877,74962256307206961366515768),(1878,1720503712999268458),(1879,13423296570),(1880,623996741834773451176983150778),(1881,113263121064133),(1882,128653061865545),(1883,128106930692293),(1884,136355616989415),(1885,140754200371365),(1886,999920078253891786),(1887,139651399532631),(1888,1053953926456688786),(1889,136353737646275),(1890,94909827262544455701856282),(1891,614090803668639458854739361818),(1892,628946084140266739667870007454),(1893,594283158134536328401124917446),(1894,14020606488586916700220),(1895,67405731997299143102152851),(1896,579423041886100376784526074018),(1897,8855491097757337100342),(1898,7600932352364429688953),(1899,1135009369202589759),(1900,9372081032906099441784),(1901,8191345281055881379998),(1902,628949711139100025437410787396),(1903,74961001748459373261471890),(1904,76171477301774766809251908),(1905,76775977100566077822804142),(1906,8191340772507579359426),(1907,136353669906457),(1908,927848187544453241),(1909,113261375897721),(1910,77078171589916297077833886),(1911,16644972777),(1912,544994935116955704),(1913,76171182126785858426667064),(1914,57430765657770609861656722),(1915,8228103641971012452504),(1916,70730351792736862400454842),(1917,122608030015637),(1918,626468390267088644108977742010),(1919,626472621913281156384195887290),(1920,589330793994154389098380648603),(1921,2654109944230093135625988170908084682077192341),(1922,1085495618133598402),(1923,8117553796212875280533),(1924,8117553797862679724218),(1925,1062978718233108643),(1926,8781713157804248031390),(1927,11585118260681968533530),(1928,837769594772381754),(1929,136353737253011),(1930,9408974521053518610622),(1931,131407344656581),(1932,77077728922108321519419582),(1933,8855473099851636383828),(1934,631420150387336677060953809086),(1935,196271215050811),(1936,563009333626437691),(1937,41875712489184682273767875726341062842),(1938,986394981894971547),(1939,9408902456311715061933),(1940,14020606462192799055964),(1941,126039372167910649313853508),(1942,9372026984762097385631),(1943,136353737318549),(1944,5829873772956795175048),(1945,8338730057169554948259),(1946,12214804534),(1947,23295492576455605055179868760398307028270709096569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314682,get4 s2314682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b5479cc65b17e9 0x381459384ed0aee 0x20fc4ad85471e6e 0x16f479183cd07a6) (w 0x2c9e7778eb11bda 0x253c2ae85fd1e41 0x3c8647d89551282 0x3c9c79bc00f105d)) (q (w 0x129c797808f00a2 0x2c9c34c839d0a8e 0xf4c41f895b1e42 0x37b42de8f23079a) (w 0x3cee1c58eef1d62 0x13b47938f0b1da9 0x2c9c34c8f3b1c0a 0x20fc1c5895b1e42))) (q (q (w 0xf34791854707a6 0x3ac46f68eef0b7a 0x17a403381fc87a7 0x2214009854d0a9e) (w 0x13402785031906 0x7f623a83a3063e 0x28740078d3f1c39 0x219a41fc00d1aca)) (q (w 0x3cac47c88e71046 0x171441080c300ee 0x129c28384ef0136 0x221676c8c1d0a5e) (w 0x1a444284a11e0d 0x17942ad86990aee 0xe2c2a6854f0802 0x37b479183d303fa)))) (q (q (q (w 0x129a442ceef1d62 0x313c71080511e5e 0x129a593c39d0aee 0x38767108d3f9e26) (w 0x387434c88b11041 0x5743348b2700d2 0x2214032806302c2 0x16f479183d303fa)) (q (w 0x7f67588eef1bda 0xf4e2f2824b0bd5 0x7f2442cf1b123d 0x2c9e77f81fd9d3a) (w 0x2682045c08b0069 0x34fc3f38b29057e 0xafc69f87be857f 0x1a6404581c71622))) (q (q (w 0x1b6410c8f0d1bf2 0x4cc37a831b1a0e 0x3b6c17f809d1d1e 0x256c3658c3b0d86) (w 0x7f474a8eef0376 0x268435042bf964e 0x68405d8b7e9343 0x25f42c8858f152e)) (q (w 0xa343b58765133a 0x250449588e90aba 0x268442988b711f6 0x5d415a82c904ce) (w 0x177402e80e50d3a 0x5640838c810c46 0x3c6427f8f0302a2 0x326409d81bb0a8e))))) (q (q (q (q (w 0xfec36582ff07ae 0x30ec04e806513b6 0xafc641831f1982 0x1b0c37a81fd1d2a) (w 0x7f60fe8e951dde 0xafe45d8b131019 0x7f218fc27111d1 0xc9446e41fd9d3a)) (q (w 0x1a6c5f48e68964f 0x34fe793805097d3 0x7c428080ff00a1 0x8dc0f341f18bc2) (w 0x19ba6f6c2dd05b2 0x3e2105c6730416 0x15144ed4e1d828e 0x19a2710c4ff0a06))) (q (q (w 0xd562f38c4506aa 0x100469841f783ee 0x3ac605784a69a63 0x248270ccb391c31) (w 0x318c4ab4c5998b2 0x3bfe19588f49dab 0x3c0e47e851311e1 0xd262bcc5711fd)) (q (w 0x36c41584f138122 0x131c48b4f1b913e 0x3c9e19588ee9e47 0x3cae15580db0565) (w 0x133a797c0c51b61 0x37144fc44cf9526 0x3cee16682ac9b8b 0x244a65bccb71259)))) (q (q (q (w 0x3cf65c98903098a 0x12d44928dab1251 0x36b448f4dab981a 0x39840fe4dab9b56) (w 0x3cfe19288e29b5b 0x23bc47984c11185 0x7f62dd81fc9e83 0x33041cf84291e11)) (q (w 0x177434e4f438916 0x3d1e25f88d49e8b 0x7f47a14f49925a 0x122c78441fd9b5a) (w 0x3c260328e8e9b5b 0x122c7838e3f13b6 0xa7e572829e9e87 0x20fa726ce4d1251))) (q (q (w 0x20fe02f806100ba 0x39ac6e48e7119a9 0x12d44924cd598f2 0x17941e986689b93) (w 0x3a86750800e9ce3 0x246243fcaa510fd 0x9940e74aa58a26 0x3d360fd82fc9e97)) (q (w 0x238a7a7c3111761 0x37f44734f518662 0x18402e8ec89bfb 0xad47794ec980be) (w 0x6f41294f53839e 0x17cc59d8bb0837b 0x122c7308e9c9677 0x398613f8ec89763)))))) (q (q (q (q (q (w 0x1eea7aac1ef031d 0x3d5e00c87b719a6 0x15cc75081b5001d 0x35f27adc27f1eb3) (w 0x197c15f4f5d80be 0x3adc7ae8573001e 0x3d5a75bcf1d0a8a 0x3d5e1c58ed10a5e)) (q (w 0x3d7e22a84590b4d 0x27ee562862713f5 0x42c75b889b1ead 0x6ec4ad8e3f0212) (w 0x3ade75c8bb103fa 0x6ec78c83cd0779 0xa0434e4eb99796 0xbcc7248a0a9e33))) (q (q (w 0xdc01a87bb0c46 0x17942f5852f0f7e 0x3b946f88d751906 0x16cc1d08cc1073e) (w 0x346c2b78bcb1762 0x392675b8eb903fa 0x50c7abc3170d95 0xbf27b0cbb103fa)) (q (w 0x7ec0078f638212 0x2f2c68d8e4904fe 0x2f2e0fe81bb1d6e 0xad415d82b10fcd) (w 0x1423f3c035006e 0x13f427f841d0206 0x26b46ba8f5c9c93 0x3ade0fe8bb11da2)))) (q (q (q (w 0x1f9c75b8c2b0f75 0x35d43df87a30f6e 0x6ec768852f135a 0x30ae5e58bb103fa) (w 0x3ade4a4887f12a9 0x9740e782b51de6 0x256c1ce8051032e 0x69c0818a450716)) (q (w 0x3c0fa82f505fe 0x38840848f1d0a8a 0xe744ad4ef384fe 0x3bcc18b8f5d80a2) (w 0x151400781f505ea 0x6ec2de83d71e3a 0x424615827f1796 0x7f45d88e210206))) (q (q (w 0x69c13082529de7 0x394c007865103ea 0x42477985b91982 0x2ec40fe81bb1c42) (w 0x6247a94e539856 0xf5c522838b0d3a 0x87c76c81970b7a 0x39240f782f5062e)) (q (w 0x70c3674ef384fe 0x2d944f288811e3b 0x3d72440c8171022 0x21ac17f82f503de) (w 0x9fc1c58e631102 0x72c0c7486b8a5e 0x21aa0e5c1a90556 0x140c08185bd1cce))))) (q (q (q (q (w 0x30ac7298ef3135a 0x7f45d881bb1796 0x364c5aa486b9dde 0x358463482c31103) (w 0x15dc41f4c2b8212 0x26ac1118c2b06aa 0xd560f981091332 0x1efc02f87e71101)) (q (w 0x39d41aa82f504fe 0x1074200810903e6 0x13f427f81431ec2 0x7f40dd838b1332) (w 0xd564358bcb1762 0xa040858d351d9d 0x58404d48818a8e 0x358613f8f4c9857))) (q (q (w 0x140c6c9c2eb0bd5 0xb9c02f8d789ca7 0x18b45054d798502 0x1e8c00c87bb0fce) (w 0x30ac7674e638f7e 0x7e402881331cc6 0x14bc6bc82fd03e6 0x394c27c8d611a62)) (q (w 0x398e14080689857 0x2d625cbc27f172d 0x35825acc69909f2 0x3462733c83709f2) (w 0x399c27c82f70502 0x21ac0dd81fd06aa 0x39d46ba8d189ceb 0x7f443583551cce)))) (q (q (q (w 0x220468c4e758376 0x394c20e8e671856 0x1b643618b549857 0x17a440186691426) (w 0x18417587e70d42 0x140c64187bf00be 0x39d46158b591aea 0xe2c1aa8e671dde)) (q (w 0x2f2c5d881fd0376 0x1f9e2db835590d6 0x20fa435c6430dc5 0x330417b85af0502) (w 0x36142f544f989f2 0x140c41f856f16ab 0xd545d884f91aea 0x1f9c0dd81fd172e))) (q (q (w 0x2f2e2dd8cc089f3 0x177c37186a31e95 0x1a6417a802703e6 0xcc5e5850316aa) (w 0x13e4440803700be 0x7f45cb83551762 0x330227cc7e70376 0x2943f84bcb9dc6)) (q (w 0x35b405887ab094e 0x2f2c3728d090d46 0xbd451d826704f2 0x1843e3810303e6) (w 0x50c02f805d0066 0x13e44cc84fd09fe 0x7f40dd8b970d96 0x1a72052c3551762))))))) (q (q (q (q (q (q (w 0x2d6466085af1af2 0x399c1aa8bb108a2 0x20fa058c1bb03fa 0x35d472984f98ade) (w 0x7f47338bb10162 0x319c2bf40b18376 0x643e3855d0bfa 0x2c475c88810f46)) (q (w 0x1f9c05282ff0716 0x2c60dd81fd1cce 0x144374841d173d 0x2c418c83170d86) (w 0x2ec40fe81bb1cce 0x179a058c0a506aa 0x100402f8bcb09f2 0x7da27cc41d1cf6))) (q (q (w 0x7f427c85771eb2 0x7de20e8e7b0802 0x88c0fb8f450dcd 0x3d844d5810905d6) (w 0x266427e84ff0286 0x7f40dd80a50162 0x30c2052c3551762 0x16bc50987b50fd6)) (q (w 0x1eec2f9883f10e6 0xe2c3db87c70032 0x3352058c9ad1aea 0x11642d381f78b76) (w 0x7d40c6800f08aa 0x2c413f8ba705ea 0x26b4641838b0b6e 0xeac311898c8163)))) (q (q (q (w 0x1ed43d186e30bee 0x13e62da85a90dda 0x642f98a1710e5 0x1edc3e387f509f2) (w 0x9fc6d4800e89f3 0x320c058854509f2 0x2c61c589ad1aea 0x3b44724827f1c1d)) (q (w 0x7f40dd86cb0162 0x2c605283551762 0xe7a27cc6ed16dd 0x40c1aa85bb17a2) (w 0x2ec405289ad0a06 0x1caa3d1c1fd0162 0x249c4a381c315da 0x1eae49e894d1212))) (q (q (w 0x2ab443785f11c99 0x1b3c4128b6515c2 0xeac57347e78386 0x1f9c488892f12a6) (w 0x21ce25d89068fcf 0x1eac3f38a17924a 0x397a3f3c38b073a 0xe8405983d701c6)) (q (w 0xc5c02880cf0fce 0x1a473681890556 0x1a8c377869d0ab6 0xba43d186c30dd2) (w 0x35d42818c830206 0x7f40dd852f135a 0x2c405283551762 0x2942dd8ee4814b))))) (q (q (q (q (w 0x42052c3551762 0x12446418d3107a6 0x2ce52488e48163 0xd5622584590d19) (w 0x6f60f581bd0451 0x23a23d1c1ad04a5 0x2b146fe47e78662 0x21ba573c6d30166)) (q (w 0x2dbe4a4894f19a2 0x14425cfcced0149 0x2dba288c6cb0736 0x2dbe4a4894f0be2) (w 0x2ec6123824b0b4d 0x2ca5e5c49109f9 0x2e7a059c6cf0c6a 0x4846fe4c2b8b6e))) (q (q (w 0x16ec2d88cd49863 0x334628988dc98cf 0x319a66ac5bb1e79 0xdfc0588b9f0716) (w 0x30ae052837d1856 0x6f411486d91d75 0x14417482f304ba 0x33541bf839b0d3a)) (q (w 0x6ec61585450022 0x140c0818c83173e 0x6f6052837d0922 0x29f2615c4590ccd) (w 0x2c45cf8cd50922 0x6f4052837d06fe 0x1a74174802a837b 0x2e7e36585031906)))) (q (q (q (w 0xdfc5cf81bd09f9 0x29400a849106fa 0x17c6be8068814b 0x9fc0f782fc837b) (w 0x337c14081bc973f 0xe8c2778e05173e 0x2940dd81fd0852 0x26a20dec95b1d86)) (q (w 0x16dc0de43a3862e 0x2e7c7318cde9353 0x7cc0fe4c6783fa 0x29427689630bd2) (w 0x13bc0dd8c6699db 0x70c5844c67814a 0x29147358c790f56 0x141c1c5854d19da))) (q (q (w 0x319c1cc89a90a5e 0x6f42d880a51c0a 0x6f40528429166e 0x153428e8b368a9b) (w 0x15360de80a50852 0x29146198cf50d75 0xb3c07047ab9d36 0xbfc68187ab1613)) (q (w 0xe7c00881eb05f2 0xa0413c884d0716 0x1a6416385bb19be 0x33d426747ab99be) (w 0x3a6c52282e50faa 0x7f41cc80111e72 0x10a4283838b0f56 0x15140dd84ef09da)))))) (q (q (q (q (q (w 0x128428f81bd0a8e 0x26a42a680a51c0a 0x36aa267c1bd0b62 0xe2c26783a50b5e) (w 0x26a405284290a0e 0x305c72f43a5837a 0x5400b837f168e 0x1ba4362831703fa)) (q (w 0x15341d287dd0a3a 0x6f60de80a509d6 0xe967618f050149 0x2e7c66f8d7905f1) (w 0xb1c0f984f50802 0x337c085883e899f 0x381426786990aee 0x7f477084cf8a3a))) (q (q (w 0xe2c1d285bd0732 0x29428e85070376 0x13ae28e8d88874b 0xe940dd81bd1a09) (w 0x6f40dd83a509d6 0x13ae2db83a5814a 0x381426781f31309 0x14740dd838b03ee)) (q (w 0x7de1d280a509d6 0x4340328e711db9 0xdf41bf83990a0a 0xe2c0fb81fd002a) (w 0x147428f848b0a0e 0x7de0de80a509d6 0x133e74d8a451799 0x205c72b8769112d)))) (q (q (q (w 0x291417286b10fd6 0x370c4a142e59d36 0x644172892d121e 0x3a6c26782550452) (w 0x1a745b482e905e6 0x33046a3850516aa 0x122c28385bb0716 0x188c682851d1c0a)) (q (w 0x10a40fb81bb0dce 0xb961d281bd014a 0x1f52174ccdb1e1d 0x2cb2267cb8f164a) (w 0x24fc47a831105d2 0x73c0cd8c9d099e 0xf40ed8215042e 0x54433280e1130a))) (q (q (w 0x434133806500c6 0x141434e80e91b6a 0x541be837f0732 0x1a8c31182e503fa) (w 0x7dc3728d050dce 0x1284702851d074a 0x141c0dd848b0a3e 0x24220ddc1bd014a)) (q (w 0x6f674285950756 0x337a0fbc4651201 0x315a0fec69b09e6 0x6ec4ad42178656) (w 0x6ec74980a485cb 0x16cc73b40a585ca 0x42428241bb814a 0x6ea172c4910022))))) (q (q (q (q (w 0xc820ddc0a50b62 0x1c043aa42e98446 0x13ae0278db6874b 0x38122a6c3fd0021) (w 0x19142f2459599be 0x9e46b147ab8802 0x26a634d82fc907f 0x182592c00d18d1)) (q (w 0x3814251496f92de 0x107c2964b378916 0xbdc2828e05026e 0x2d56085899919be) (w 0x2f364a58afd12a1 0x13f408183f700a1 0x26c2633c49109fe 0x42400749b18502))) (q (q (w 0x9fc17e825318d3 0x39bc0238bc698f3 0x3a4fec9e513fa 0x1f725e3c3430682) (w 0xff42824cdb862e 0x15146ed4ced85de 0x342608183209a0b 0x29e268cc4071ae9)) (q (w 0x1f9c4ab4d319c0a 0x358e15d88ea8fcf 0x35e6183826b05ad 0x32f2636c73f18d9) (w 0x122265ecd311c0a 0x159c2c74489800a 0x331666289288acf 0x209a6bec0c30069)))) (q (q (q (w 0x20c4b64d858fc6 0x9c456c8a97028a 0x251c614866e8107 0x241c550893e828b) (w 0x141c6e684fc9853 0x36a63ef89f1150a 0xeca6d5c4bd124d 0x12c621f84b106f2)) (q (w 0x68c258817d0ef9 0x154392874f0f2a 0x2a2c21f8333029a 0x26744f28aad008e) (w 0x2d1440188091002 0x15fa0a6c6350d42 0x2920bec3950c0e 0x22aa052c38b15d2))) (q (q (w 0xc5428c44b18a2a 0x50e3ee8142862b 0x1466018802f0b25 0xbd408181f300a1) (w 0x1e9423348ab85ee 0x22ac5de8e4a9517 0x2ba6236842e9157 0xda221ac4350b1d)) (q (w 0x10ba6dbc06b00da 0xfec236839d0a36 0x38145444dc38c1a 0x25964b283129513) (w 0x25a423381690ab1 0xd0c1a08b249b9b 0x18f41d8858e9bb7 0x383e1408b549bfb)))))))) (q (q (q (q (q (q (q (w 0x186e2bb827f0c35 0x186c3df85751c49 0x1e9e3d38dcc9c4b 0x3736245851d0945) (w 0x32724c1030a09 0x2d561408b551bae 0x1fda6ebc5130fe1 0x128a725c5750806)) (q (w 0x191c7864e4d8916 0x394e2bb87ab001e 0x101a731c3130e29 0x259455c4e6780c2) (w 0x100c7028cf892cb 0x38943df860f177e 0x364255cc61b0916 0x9ac4794d9184f6))) (q (q (w 0xc0416183629c4b 0xb1c34c82fa9cd7 0x3c6273ac31703e6 0x3bf47264e7b95ae) (w 0x2efc3238bf49d0b 0x4a471f8d2497eb 0x2b3c3618a111306 0x1fca749c51d14ee)) (q (w 0x92417b4eb984d6 0x3b0e13f82fa9d77 0x3d52767cbbf1ca5 0x66c5a24edd84fe) (w 0x24a4090892c9dc3 0x3bce0fd818e9dc7 0x249277ec4bd1251 0x12f47714f05897a)))) (q (q (q (w 0x17147778ed91e0a 0x1fde3fb8a889e1f 0x282a7a2c17307b5 0x1bd4363414d829a) (w 0x3b9e28e8ee69e97 0x23627a6cb3f1e1d 0x365a531cb3914c6 0x11742ae862d014a)) (q (w 0x1fbc4ce8d978cde 0x18b440188091426 0x3c3c7778f4a9ea7 0xfec2a04f4b9e9a) (w 0x4cc6928cc49eab 0x29437a86c312ee 0xb0c35088031426 0x3c3c777893f0aba))) (q (q (w 0x1c8a662cf4b1e9a 0x279459c86d3140a 0x20040538a150eb6 0x9ac35089a11006) (w 0x245c77f88f50586 0x73a053c8ad10fa 0x3c3a391c223043e 0x3bbc37a8f4d0d86)) (q (w 0x2ca401d8f52915b 0x29c77785bd1dff 0x25dc4c781331976 0xbfc66288ad0bde) (w 0x3c3c2688f4d1e96 0x22b6201805e814f 0x2d9457087ef1b2d 0x3c3a662c825104e))))) (q (q (q (q (w 0x148c3634d978d8a 0x3c3c37a8d9712ee 0x14843614f4b9dde 0x81444a4f4d8a82) (w 0x1c143a787590346 0xb5c043817b046a 0x289c51683791d8a 0x1da4570871f0eb6)) (q (w 0x9ac59c88251046 0x221c42988fb0656 0x3d320bdc62d0aba 0xbfc37a817b131e) (w 0x29c4a0894f1e96 0x29e7878eef0b7e 0x24fc4a382c30299 0x5360e188b31106))) (q (q (w 0x2a421bcc1a9039d 0xec5948f530be2 0x147479183c5029a 0x3d4c59446c98d92) (w 0xf1477f814c944f 0x291437a86c90bde 0x3bbc2de8f0f014e 0xb0c7378a0a8d93)) (q (w 0x29c0e186c91417 0x17c447b46c99dde 0x1b0c2908a270a82 0x2ca440089e51672) (w 0xec0e183c5029a 0x16f40538a451e1e 0x1b2677786f50d92 0xec36485ef144d)))) (q (q (q (w 0xf140538a45029a 0x70c5058eef0b7a 0x2e6a0a6ceef014e 0x16f401d8cc51daa) (w 0x25242f889410386 0x3bbc0a6894f014e 0x5360858060814f 0x36940b9844d0bc9)) (q (w 0x282e05388308d93 0x129c7268c811c7d 0xc040bd4a278916 0xbfc7a6817a9523) (w 0x250478786f51b2e 0x16fc7778a0b129e 0x2744011857e82f7 0x33164c786c68047))) (q (q (w 0x23ea6cbc9770a46 0x253c37a8d971522 0x15740114a918b7e 0x3c3c548817a8047) (w 0x5ee50589411dde 0x32045a983e50a05 0xe2c4118d250fbe 0x122c6318b6f1736)) (q (w 0x252477384c9123a 0x253c469862d02f6 0x3bbc0538a0b1282 0x373449040a79e1e) (w 0x200c50980a5098e 0x5ee4a2855d1652 0x1d1c3908d2f0345 0x255c0bd8f0e9417)))))) (q (q (q (q (q (w 0x8bc33840a7814e 0x26743f78631171e 0x8be0578cba82f7 0x3a42548c00d0fe1) (w 0x2c25b7c6e31a0a 0x12a2058c5750806 0x186c02f4c63811a 0x21ec5524cbb868e)) (q (w 0x1b8a153c2a71e06 0x4455b487b8696 0x2b544804ab796ee 0x3ae2748c9171226) (w 0x3b9e480890308f2 0x1652552caa51295 0x1944371459589de 0x1eae5df87aa9dff))) (q (q (w 0x1fda781c80f1db5 0xa042ca47f78802 0xd1c55c88811e1f 0x1412440cb030ca2) (w 0x4945bb4ab9883e 0x194478d4b7782a2 0x383e2498e0e9e47 0x3ca27a5c34900ba)) (q (w 0x3bbc37b4a399472 0x3d3674784a49e53 0x20c61ed803b1061 0x1b9a569c03b15a5) (w 0x216c3504f5382b6 0x200c4f88a389eb3 0x5540af80e49ebb 0x12e625c88de9ec3)))) (q (q (q (w 0x115c30c81bb1061 0x3d62418c659089a 0xd3453c85071eba 0x9444188eeb02b6) (w 0x16f479486e50dc2 0x30744ad80a71dde 0x20c62b288888b7b 0x2d74282841f09fd)) (q (w 0x18c33248898122 0x25dc7804b5d80ca 0xce427e80ff07f6 0x122c28e84ff1db6) (w 0x9546ec4f2992b6 0xc04735819105ae 0x16f24b3c26b12ce 0xc9425c4dd99e52))) (q (q (w 0x230225ccea7164e 0x2cfc2de4e6b8992 0x8b409e87569eb3 0xb6209ec36306ca) (w 0x393475384b98972 0x216c35088030eb6 0x25c17f802b1c66 0x1a740dd86cb04ce)) (q (w 0x13f407485dd0baa 0x16f47ac84ff0672 0x7c40e547579bb2 0x2dec0e38db1006a) (w 0x196436186cb0db6 0x1b6c36341cb8cb6 0x140407f812919ca 0x19640e589770baa))))) (q (q (q (q (w 0x1d5e74e87568397 0x541fe810d0a09 0xd3437343fd80ca 0x3766623802299cb) (w 0x39927aec34b0dcd 0x2e143654e6580ca 0x339457a802b021a 0x23dc2f88dd88057)) (q (w 0x23d447c889911e2 0x2c4425c486990d2 0x3a9c35088030eb6 0x2ec04444b990b6) (w 0x39e443487cd0512 0x2c4452288d911e6 0x1a844018a151426 0xbfc36585ef0602))) (q (q (w 0x3934015885b0972 0x3d6477c84ff01d2 0x3bbc3ab85bd014e 0x249431289288113) (w 0x256a25cc92916a6 0x2245ae8f591db6 0x22674e8eef0eae 0x233a2dec16d119d)) (q (w 0x101a3abc927132e 0x3a3c28247cd88a6 0x3bbc39380a690d3 0x95c3188b8c9133) (w 0x2bd6625892a91e3 0x8141b980870749 0xb6416b871f02f2 0x214c4748271064a)))) (q (q (q (w 0xc9471a43a5910e 0x339613883030886 0x22626ecc3230dcd 0x1dec16c48999e52) (w 0x2ec05089949c6b 0x3ac1378e36932b 0xfc38480050652 0xdc42198d210f3e)) (q (w 0x78c33788310822 0x23c412c87ef0fc6 0x2e3440c8eb71676 0x214c4aa84430606) (w 0x18942ae88b7110e 0x164a485f11282 0x23ec44c80eb967e 0x2242688eef129e))) (q (q (w 0xb641b0899e8823 0x23a457e8271075e 0x19c4230802b1256 0x2b843a187eb0cde) (w 0x1f843f287df0ee2 0x13f407483e51062 0x221c429841109fe 0x17c44a08625116e)) (q (w 0x22640028dd91292 0x22447d84d1129e 0x1674e80a71dde 0x15fc1d2834d1b11) (w 0x23c45b287771406 0x110c18188171022 0x23ec4a789550bfa 0x16fc4a0855d1dde))))))) (q (q (q (q (q (q (w 0x29c32d8659164a 0x71a015c089000a 0x274c3c143619c66 0x95c0d08363171e) (w 0x104659f802a874b 0x2bd4192877b15b1 0x39341b0891d11d2 0x13fc6f080e902b2)) (q (w 0x23ec13584110672 0x196459289410aba 0x22400280a70cb6 0x13fa208c5ef0376) (w 0x1c62219c3391e4a 0x1f543808a151892 0x26342c7838f072a 0xe9448e899516fe))) (q (q (w 0x216c1008e4d064a 0xd8402881bb11d2 0x5641fd85d502ea 0x13f46f0843301fe) (w 0x221c429833909fe 0x4ec311855d116e 0x9ac32d8659164a 0x253c4958b3f0602)) (q (w 0x29c4a08eef11f6 0x10440158089000a 0x13c43098f0a86c3 0x2dec0f843958fba) (w 0x66c2f7818f0d96 0x31246a781910046 0x284c50a8775112a 0x2dfc2c787d50fb6)))) (q (q (q (w 0x216c19283a5132a 0x9ac18081cb11d2 0x23ec45b888710a6 0x2c9409d86230aba) (w 0x5d4495865b0cb2 0x24743df83950f7e 0x1a6c248848b0926 0x29c01583610d2e)) (q (w 0x14777894f1282 0x23ec07580238112 0x13440448eef129e 0xd6c6248bee8057) (w 0x19bc1048ad90652 0x1d0c3f589d10ce2 0x1f7c1158b650ed2 0x20c433287e10fca))) (q (q (w 0x3a41f28453123a 0xac27f84fd1db6 0x188c4a0888710a6 0x25242f8800516ba) (w 0x3bbc011894f11f6 0x1412002ce9d0112 0x12a2011c4fd1bea 0x14741a9402b90d2)) (q (w 0x16d479e40898916 0x246431a892081d7 0x15e02b872a8397 0x24920f8c4bb124d) (w 0x18d470c42098976 0x16dc00243539d5a 0xd8626688c886b7 0x240c48985fd14fd))))) (q (q (q (q (w 0x18944a643a59252 0x1847a244118386 0x17c55b44338072 0x1882278c05d00c2) (w 0x1947964743885a 0x1e7e66a80048eeb 0x31aa3edcca91251 0x1f961ad87db0242)) (q (w 0x21a61d58aed1459 0x25444878959125a 0x2b523f2c35b0fca 0x1f6a44ccb2b0ee6) (w 0xca46bc435b86b6 0x11040f3889d0e4a 0x164c2c889870756 0x1bf43aa87490346))) (q (q (w 0x1c7c24084830e02 0x14641358193032a 0x5ec3bb8d571406 0x20644088b6515c2) (w 0x17f42ae8443102e 0x3c0c200802a83cf 0x23dc1a5834d0f42 0x122c31186250dce)) (q (w 0x23de58a8ad48057 0x79c47784650056 0x27d2015c2950bfa 0xd342548ddf1d1e) (w 0x249c31186e70696 0x1fbc0528b790cde 0x119440b881916ca 0xac47989030886)))) (q (q (q (w 0x15743cf87e50916 0x3062015c35b0bfa 0xc8c6bc8193032a 0x1ddc31186250dce) (w 0x280c2fe8d571022 0x20a4cac81716ca 0x236c1d88083864a 0x2b542c7859100de)) (q (w 0x14642408483132a 0x1fbc0bd87771aae 0x2d943b88ae10e3e 0x110c40b88191022) (w 0x1be58885fd0aba 0x2cb228ccea51db5 0x1464283880f0e1a 0x1466188848b0dce))) (q (q (w 0xadc28c862311ed 0x1bc46c88ef08ca 0x1222037cb110bfa 0x15fc1b980870326) (w 0x2d9438f8ce51406 0x237c18386b3102e 0x1bc479884510ea 0x15742fe802b1622)) (q (w 0x1e7c3f2849709a2 0x142dd8c9d06b6 0x1be6e489168057 0x1401585bb142d) (w 0x244c5768e90800b 0x124c3e685048057 0x3a0448d435b802a 0x244c62d88c886e7)))))) (q (q (q (q (q (w 0x25dc7a1448991e6 0x29e425181270376 0x1e7c245851d094e 0x49e3528005800a) (w 0x205c38f847917cd 0x3b5c67f45199506 0x14355470d92b2 0x397c3f2c2cf0f3f)) (q (w 0x23de16786aa901f 0x208a4cac22300a1 0x267e23c88911822 0x46a4faccb90235) (w 0x312c412411b8e3e 0x20743888db295db 0x9c415e8a9895eb 0x31d4596c76d1533))) (q (q (w 0xaf448988dd118e 0x2cfe59388dd118e 0x1b9a5f3c3251181 0x3ae44084c199cca) (w 0x31261818e7d1d9a 0xcac6498c211441 0x312e4898921118e 0xd4c62c8d491299)) (q (w 0xd4e40b881113ca 0x2a6a62dc2cf0d4d 0x262c7664a9b8906 0x1a924c5c91b1232) (w 0x1db45954c6b8dd2 0x244c4638ca99922 0x1bbc3524cb991ba 0x33fe2f88d7a99ab)))) (q (q (q (w 0xdca6a4c4b5125d 0x2bb424443738656 0xf82244c32b1672 0x2a6446e4aed889e) (w 0x368254cc913118e 0x2a5c5438901016a 0x1dc458888dd1792 0x2ce461b8ad89a9f)) (q (w 0x9ac2444c378656 0x35ee47b8e5e8913 0x37b26d0cd0b1505 0x96c1b34dd980fa) (w 0x37d629c8b9a9bc3 0x3866199863f0da9 0x1642719c62f12d1 0x27e20cec631033a))) (q (q (w 0x342e13585131a16 0x2bfa020c2270081 0x103c6904aff86fa 0xffe03383fe9a43) (w 0x85a5f4c69717d1 0x15dc5f2421785a6 0x37c62458df097cb 0x2aea458c48f1161)) (q (w 0x123c6ae4abb8ae6 0x1a1634283389abb 0x32ea208c5890821 0x12c5fa4cbb8cb6) (w 0x8be28f822e97eb 0x1c254bc269152d 0x9fc750407184d6 0x297e34b8a5e9c6f))))) (q (q (q (q (w 0x3d0a65fc163197d 0x39544b74e798942 0x6762b4819c92df 0x3a222b4c0631c71) (w 0x1a647304e398ae6 0x44670881109cc3 0x2d52219c0330865 0x1b345734b558216)) (q (w 0x29f653e84a295cf 0xa6405e80bb1c8d 0x104633584109c23 0x39d252fc57514bd) (w 0x58c2b44e478c26 0x39d628e8e848ad3 0x442730c2811cc1 0x1b3474c41118026))) (q (q (w 0x3a0601d8f309cfb 0x274253ec48b14f9 0x256a300c601032a 0xca456c480f901e) (w 0xc8c79186e293a3 0x2a6446382cb17aa 0x5dc5474a998dda 0x268c31b823d0106)) (q (w 0x3b9c1d58ad51452 0x12042418a991722 0x244c42088711232 0x1ddc37683031142) (w 0x5de5c889028107 0x32dc2fb851914fe 0x1c440418479124e 0x2d943b88ae10e3e)))) (q (q (q (w 0xa9c40b8811103a 0x151c376826b0d5e 0xd4c15340838a8a 0x20e13586af0106) (w 0x36645b78e2d1521 0x2e4456342a78c86 0x90c2db86890d1e 0x1b8c1538b3f069e)) (q (w 0x1462153c6ed0c86 0x1abc6858479196e 0x13140bb435384d6 0x1bb41a98d0b08f2) (w 0x20c2a28547054e 0x3e409d854e8107 0x1c54281873d08a2 0x120c51f830901d2))) (q (q (w 0x1c7c4f8875b08ee 0x105c28b88251046 0x22446e3832b0a0e 0x228448988411b8a) (w 0x9ac29784d11242 0x32dc6e2892e82ef 0x11e468542a78d5e 0x14bc0418177054e)) (q (w 0x1e3c2bf40839816 0x2cec0f18a9b0f1a 0x18945b287e31062 0x246440b88190be6) (w 0xc0c6248ecd1316 0x21c442089131236 0x35a42138172854f 0xe2c36c83df07c6))))))))) (q (q (q (q (q (q (q (q (w 0x3a342dd8b910076 0xd4e48d85fd1e7a 0x109e00a80170505 0x20c15383531cbd) (w 0x3a32153c54504d6 0x342c73f85fd0932 0x20c153835384d6 0xa9c1a98176854f)) (q (w 0x32e2041cc0b0106 0x16dc62d4177964e 0x3cf21a9c6ef054f 0x16dc66a449995d6) (w 0x1cf6041891f0a33 0x2562386c5190e19 0x1c341a9892d133e 0x1cf4041852f0932))) (q (q (w 0x5da1a9cc0b101e 0x1c0a0bbc6e9159a 0xadc44a828d0326 0x1c0e00787f08933) (w 0x1c363748b911e79 0x5de041891f02ee 0x1c444808b311a9d 0x312c412882b1792)) (q (w 0x14bc0bb89211122 0x4400787b482ef 0x189467f473d801a 0x12d4386892c9317) (w 0x203c0bb80831cbe 0xdcc31684888107 0x55c5d243739a92 0x16ec5f8854f02c2)))) (q (q (q (w 0xdcc79e84898076 0x203c1a981770106 0x1bb477f40839816 0x34008870282ef) (w 0x20e041806e86a7 0xdce3478ac70d11 0x256c041855d00dd 0x20e07586aa80df)) (q (w 0x247a075cdb31191 0x3694576468f896a 0x11e42fb8dbe8e07 0x377c00587b71bae) (w 0x291400683530022 0x1b9452a8e9f0692 0x2932005c6ed09f2 0x247c46e8921161e))) (q (q (w 0x7ec02e44799226 0x5c0ff470d8806 0x4d45aa870d080e 0x2f4c275852d05f6) (w 0x42427f8505083e 0x36a4411470d80c6 0x144c1348dbe8f6f 0x31644ac88ed111a)) (q (w 0x39243d5480f9242 0x296454a47ab8802 0x24641888aa7123f 0x31bc4b841cb8396) (w 0xd240058d64933f 0x2e37684f90dca 0x377c25b8aeb0e79 0x3414005854706a6))))) (q (q (q (q (w 0x2e03784f90dda 0x11dc729827f0e19 0xce438f85ef1bae 0x141c412899f1332) (w 0x11e41348a4d0662 0xd4e489853911ba 0x1fc225bc5751695 0xc8c3118e0f0c36)) (q (w 0x3d8a4d1ca21154e 0x375c72981fb0686 0x2a0c2f785071332 0x268c41189f112e2) (w 0x72c1a98279096e 0x1bc48989170aba 0x46a1a9c00b1992 0x46e1348331056e))) (q (q (w 0x186a041c2cd0105 0x1b4c36783230c46 0x296625a83529347 0x1b4450280851811) (w 0xadc08d8bb50532 0x237a042c2690662 0x132446480850106 0x205c408877113ca)) (q (w 0x20e4928a830aba 0x21144528875196e 0x2c664835314b2 0x1da424c4085981e) (w 0x145c41284810906 0x2934198811b0572 0x210446e847904d2 0x46e18888711142)))) (q (q (q (w 0x9e41a9c2cb0559 0x12d448b855d0236 0x237c13c8f3a940b 0x27942648a491192) (w 0x32dc4898a831022 0x26a502ccc9140a 0xa045e08cdf1b36 0x14bc5028c0e94b3)) (q (w 0x2142a7816102c6 0x2942042c06f0016 0x2a0c17b88110646 0x35d4085850717a6) (w 0x9e44e384b700c2 0x72c08d84010c8a 0x21403789170aba 0x21625a800b1992))) (q (q (w 0x21d465b80831225 0x33240428845114a 0x1b12005cc0f0016 0x148429185411422) (w 0x2c041c6ef1ab6 0x18bc392400b80de 0x120c5bf87010b1e 0x9a4697871f0902)) (q (w 0x1d0a042cae10ee2 0x12d4771411b89d6 0x72e66488851b92 0x28a41d58bed1201) (w 0x237416582a10336 0x2b845018193010a 0x25cc478881716ca 0x244c43888a11082)))))) (q (q (q (q (q (w 0xe5a042c3110aba 0x1cac2c78c43075e 0x282c3c646ef8aba 0x163c2c886ef0762) (w 0x100c2f646ef8aba 0x7e465d85750e57 0x21448d47438cb6 0xb92042c06f122e)) (q (w 0x16ec47b48858806 0x12d41d288c9140b 0x22147a543a58992 0x3722505c0630a8e) (w 0x2160058085074a 0xe960848d611415 0x1d0c140810b1a69 0x29461a483a48e87))) (q (q (w 0x2c0e58085181d 0x72e5c88e5e810b 0x244c48c8a411202 0x336c3624a7f95c2) (w 0x72c0fb4a8f8d86 0x189453f87ed0cde 0x1ba448b891b1232 0x29fe12b867083ef)) (q (w 0x240a548c4b503ed 0x24a4493898b0396 0x29143748a91124a 0x2b5c64b41cb83ee) (w 0x17bc00581ca83ef 0x1bc3748a8f1b2e 0x2c5452041cb810a 0x1bba4c5c62508ca)))) (q (q (q (w 0x2b843f7857f178a 0x209c12b8b650ee2 0x2aac4e689fb104a 0x18b429c855d0be2) (w 0xfec6ba80348ddf 0x12dc1568d910fba 0x9e41658bbd1156 0x37bc36a88dd0646)) (q (w 0xcc415b8e10939b 0x2dc446e49fb84d2 0x28b46fe83af13f6 0x2734412877115c2) (w 0x21042dd86ef1232 0x14e42ae88711142 0x18b4015891b0c5a 0x244c48b89211236))) (q (q (w 0x2c0e5808500de 0x2afa015c4b50017 0x16ec6bd406f84f2 0x13140158903010b) (w 0x145458e400b8016 0x1c7a015c60308c6 0xd2437241cb84d2 0x34146a886038a8e)) (q (w 0x1bbe46884f90dda 0xdd61d783750b1d 0x19ca2b3c3af0acd 0x7fa420c4651026) (w 0x20fc3d8487199be 0x227c0088db10466 0x20fe27a82f88f63 0x2544487898b1295))))) (q (q (q (q (w 0x24662a38f4a9143 0x1d0c0078e9f0749 0x27362db86aa9243 0x364213ac2750e01) (w 0x17dc6ea49fb868a 0x2a3e3c785849483 0x1bb468286031bbd 0x20fc1634a9189f2)) (q (w 0x2a661138320907f 0x2ab2546c2b71519 0xd046cf4aa795c6 0x1afc6e94aab84f2) (w 0xdfc6a04aad8bde 0x370427f4abf87be 0x7fc17c4ac78a0a 0xf7c2118172959b))) (q (q (w 0x2a0c4754ae387c2 0x2c562628c7095db 0x2c5448084c91189 0x2c560c881d29203) (w 0x2ce0598f510da5 0x3232593c2cb1399 0x17dc5524b3184fe 0xbea552c6b50d66)) (q (w 0x16dc47b4b3b9d76 0x9840d681d6967f 0x13402586209697 0x18c03288848c43) (w 0x383c6b0805c96df 0x34aa5b8cb6f0212 0x3d425c8c269056e 0x4844684bb59862)))) (q (q (q (w 0x3b8c4924bc9919a 0x1bc45782ac9817 0x3542618c2790596 0x31266ef873d0982) (w 0x7d40f58c6700bd 0x2a6417d4c4b9332 0x26a427f4c598436 0x26ec49649a99896)) (q (w 0x8940cc49bb924e 0x2e865d086d298b7 0x301a51ac2811469 0x9fc02f4c0784d2) (w 0x1732633cb3b1362 0x2a6417a4c6f8aca 0x32365e488d498e3 0xbd417e821f1a11))) (q (q (w 0x3a1a63cc27f18f2 0xf6265cc03b059e 0xb2c5554cbb889e 0x2aac6d88c309557) (w 0x16ec1678c5c9863 0x168422b85a298bb 0x114c227859e99ab 0x168c622859e99b7)) (q (w 0x34ae1c081091a13 0x199a69ac9771679 0xe0427a859f0746 0x189c67f43a38fba) (w 0x1eec00c87f10f6a 0x15cc2b8855b15a2 0x35261658bd69a83 0x50c4d586130d95))))))) (q (q (q (q (q (q (w 0x364c28041438d3a 0x22ac30883fb0d96 0x39820a1c1430d36 0x1a7427e84ff1a56) (w 0x91462e8e5e8a03 0x3b240d585a10cce 0x26640a185010922 0x50e0058f3d0b62)) (q (w 0x148c4bb81f3107d 0x91629085410fba 0xe8c2d181af05c9 0x1a741228e61076e) (w 0x16c40a187dd03fa 0xf720a1cf3d0016 0x3b4401c80331b4a 0xf721d1c99909fa))) (q (q (w 0x5cc59a80390066 0x15bc1d185211d2a 0x50c34b85710ae6 0x50e00585b11e7a) (w 0x169c15f81851ec5 0x6147b18e088a03 0x37ea41fc5a1036a 0x3b446a080391b4a)) (q (w 0x15c434b899909fa 0x22ae005856f0ae6 0xafa4d5c0391bf5 0x195c0074c5d9c46) (w 0x16bc62e80390c36 0x2c5b883391e7a 0x10bc4ca4d2b9c1e 0x2fa408184fb05ea)))) (q (q (q (w 0x140433389a91896 0x398476483a10d3a 0x6bc2d143a18016 0x13fc08480110b62) (w 0x383c00583a10922 0x11cc0a18d2b0c32 0xef41c08bca8743 0x93c33343a18742)) (q (w 0xbd2239c5a30b3e 0x26a4625810305d2 0x1a7441f866717d2 0x11cc1db8e611d92) (w 0x2c69583a10b5e 0x31721d0c1431c1e 0x346c008800f0072 0x199a27dce0f16e2))) (q (q (w 0x1a7441f84f319c2 0x11cc1db8e611d92 0x46c79e85af09f6 0x50c707800b0742) (w 0x368c6d389aa8237 0x1a5c2b885731a82 0x2c0a18e0f0236 0x12442a684fc8237)) (q (w 0x1a920a1c06700ca 0x270c03043a18de6 0x3cf41dc89990286 0x397a279c11b0016) (w 0x14147208995974a 0x1f740b881fd1a92 0x3cf42d78cdb0a46 0x13cc005811b00ca))))) (q (q (q (q (w 0x39546d1896e83fb 0x5c23a8dfa92df 0x13cc0fe8e0f12de 0x16bc1dc895f089a) (w 0x19c032800b1e7a 0x337c3ee41fd8236 0x1840858e0f1332 0x7f434c85710ae6)) (q (w 0x3cf208dc00b0236 0xedc79e41fd8b5e 0xbe23eec47309e7 0x31140ff810917a6) (w 0x16a42d1859f0c9a 0x25be04184eb0016 0x20340818e6913cd 0x13ec3208bbf1176))) (q (q (w 0xe227dce0f16e2 0x13fc0848d090702 0xe42d149a989fa 0x109434549ab806e) (w 0x16842968241085a 0xb94282864d0206 0x12444d4896f0702 0x2c2d484fb1356)) (q (w 0xe12120c0831c1e 0xbdc190804d026e 0x3c320810919be 0x90413f8a71107e) (w 0x906041800b0b52 0x144c29c8dd10b49 0xdc3fa80390f8e 0x15cc56887bb0fe2)))) (q (q (q (w 0x257c79e44fb8ae2 0x194033864b12df 0x2c2d484fb0482 0x46e08d80831c1e) (w 0x141469a838108e5 0x1a744d482ef0a46 0x3c62120c9ab0922 0x16c412044738926)) (q (w 0x40c4bb424188e6 0xe540fd86cb05f6 0x1b421cac27f1bee 0x902291c5cb1b0a) (w 0x26a6005811b0356 0x16825b8c2510ccd 0x39b41ca8b711352 0x46c005824104fe))) (q (q (w 0x3502120c00b0b62 0x2cd4019803907ba 0x22ac290847502e6 0x9042b785730ae2) (w 0x148459a43958016 0x9042b788ab1a82 0x90600583950b5e 0x4d41408b3b16a9)) (q (w 0x107c201852d1356 0x2c27f850517a6 0x22bc4da85a0872b 0x124c1ca45219a12) (w 0xe560848b6f00ba 0x22ae24884931355 0x2bb24d4c1fd0015 0xe824dac8eb19a2)))))) (q (q (q (q (q (w 0x90600581fd0482 0x18255ccab91669 0x3954239869d19da 0xbea576c11b0482) (w 0x113c55d41ef83de 0x7f466a4b3588a6 0x19c0328357036e 0x46c576800b0482)) (q (w 0x2d5632a89c695db 0x148e2af86270a45 0x1aaa5aac40116a9 0x7f45e5c5a5054a) (w 0x19c032811b06ae 0x42c282844f08a6 0x2c2b9857100c2 0x9061208aed0d2e))) (q (q (w 0x14b40ff81371361 0x1482576c4eb0a5b 0x1eaa1cac00b072a 0x2c2d483951caa) (w 0x157c40743958106 0x32e472f47ab929a 0x167c31189bb1726 0xa041f2805d0702)) (q (w 0x4241ca870d0a0a 0x2c2d4852102be 0xe5612080830236 0x167c28283bb0299) (w 0x22ac1ca864b19b6 0xe5600582410b52 0x32dc34785391741 0x207438885528d1f)))) (q (q (q (w 0xad460686b11742 0x332434784791986 0x2f1c2f782fb05fe 0x2f945aa85e70206) (w 0x46c191864103f6 0x9fc12080830016 0x1345e84479872a 0xe165e983850aa7)) (q (w 0x6142d189950779 0x11e400b838505f6 0x14840aa815f0212 0x20c13f800b0b52) (w 0x11e61ca811b0482 0x208c4f88aa5181d 0x33540db83568d1f 0xe54538847900ca))) (q (q (w 0x2c12085a90236 0x42c55c89988237 0x19c1f9852c872b 0x26641ca850509d6) (w 0x15cc2b784fb0216 0x16a4041811b0d2e 0x179a08dc00b0482 0x235a120c1f30c1e)) (q (w 0x11e649788ed1656 0x116427dc5b10b3d 0x14b608d800b08aa 0x17b451a84030071) (w 0xbf2386c65703f2 0x58c52c480f90e2 0x153c08d487182c2 0x2c2d883a0932b))))) (q (q (q (q (w 0x16bc1de8b129377 0x7d417e852104a2 0x1f7402e4a59801e 0x14b44ca800b08e6) (w 0x91612289fe8fbb 0x17412281fd0fb9 0x46c4ca810902c6 0x2c4dd84730a5a)) (q (w 0x9142488068848b 0x1402122c4730236 0x3584333883f1a1a 0x13dc52c806302c6) (w 0x91400b827f1cda 0x46c005852d08e6 0x115422c859e848b 0x13de2d4854f08e7))) (q (q (w 0x1dc44f880431369 0x1eac36788251046 0x167c2d186230336 0x15a404185a90a5e) (w 0x2c08d824509ee 0x2f4c0ff8d148a03 0x14041c08c8309d6 0x18c08488711356)) (q (w 0x22ac041811b09ee 0x13de00582450b52 0x1406290870d1c11 0x140443884f31355) (w 0xf1c1208e450206 0x20c45584f70c82 0x46c12285a908e6 0x1a3c36743c78016)))) (q (q (q (w 0x253470a895889e7 0xbfc0ed862309e6 0x2f0417e8d61107e 0x29c4007810902c6) (w 0x20c23983c704fe 0x14bc00582450b52 0x2c3436742458236 0x174140880e878f)) (q (w 0x28d402f44f380c6 0x28d227bcc2b0496 0x38242d2805f048e 0x2dc42d244f789ee) (w 0xd5a27bc4f7115e 0x184085880f1796 0x46c27b806708b2 0x15bc2b985710d32))) (q (q (w 0x153a27bc00b048a 0x13de08d84f708aa 0x14067518357101d 0x290227bc9a909ed) (w 0x1eec3f887c70a26 0x15cc2b88ad11c7a 0x154c5e98d188a5b 0x14b408585008ccf)) (q (w 0x15cc34c811b0a5e 0x20c00582450ade 0x6c42d2408389ee 0x153c22a84590a03) (w 0x13dc00585a90236 0x58c27940838106 0x15cc2b780830212 0x2c08d82450ae2)))))))) (q (q (q (q (q (q (w 0x19741dd859e8107 0x14846f180108237 0x5ca122c9ab0236 0xe8c23a83dd084a) (w 0x16943118cff0f6a 0xdc01987f100c2 0x15bc56880190072 0x9142ad86970ae2)) (q (w 0x25ba122c0830016 0x2c2b980830cba 0x378a122c245001e 0x1c2c57643dd868e) (w 0x141432e840107e6 0x124c0858999001a 0x2c04183dd0026 0xfcc4d4824487e7))) (q (q (w 0x916041800b07ba 0x197c02f83b71095 0xe40198abe87e7 0x2c1f980111356) (w 0x3cf404182450a8a 0x3a7c32f883e88eb 0x13de2b9827f001e 0x1d0c4c486e90ccd)) (q (w 0x42c0068b3b068e 0x13dc23a80150502 0x20c12285450016 0xef432f8b12848b) (w 0x91223ac017001e 0x38220fec00b03fa 0x1bb427c8d050c92 0x20c00581fd0b52)))) (q (q (q (w 0xe142758acc83fb 0x19448c849109fe 0x4241a4854700c6 0x9fc1c282f6848b) (w 0x180c3bf86e9048a 0x1942a383490212 0x20e005808303fa 0x6c41658cf11711)) (q (w 0x91632b8d5883fb 0x6ea1c2c4c10e79 0x377a275c4a90c32 0x13e66a884f7897e) (w 0x14b62458e211a49 0x2d7c3ab80d31751 0x2a1c15b8b91064a 0x1dc43f787111cae))) (q (q (w 0x2a0c40b8819103a 0x34e7a08c330606 0x25c29685070f36 0x1a7464b8267011e) (w 0x122c51a8c3f15ae 0x1c6a684aa812f 0x195e245851d0d8e 0x1c4074809d0a59)) (q (w 0x1fbc72b82b719ca 0x110c06988190a0e 0x3a6c7a08c331622 0x34e188828a80e3) (w 0x1a9430c81bb1c55 0x94424580970cae 0x30ec27540978496 0x1aea128c6a50916))))) (q (q (q (q (w 0x295c04b44eb996a 0x23342668906812f 0x30fc3cd80708a5b 0x1b8c52b83470696) (w 0x35dc0dd4071812e 0x90c2db8372812f 0x1c4575865102ee 0x1b8c2a3834e80e3)) (q (w 0xe1c5a341779366 0x14145638015002e 0xdce1a786df02b6 0xc944cb876d18e9) (w 0x35946ef82330f42 0xdcc37285471aa2 0x16dc58886a7056a 0x3a4c038848b02ee))) (q (q (w 0xa643b68e1e82ef 0x2a441c286ee8467 0x19ac03881770c06 0xd34624417795d6) (w 0x1b942a38c48870b 0x2bac0388177070a 0x13045ec417794ae 0x44006800f1aa2)) (q (w 0x1b842a38ddf14ae 0x1c603881770cca 0x141452b8c8104a1 0x151468286e108a6) (w 0x17b2038c48b00e2 0x28a20bbccc11aee 0x5dc2f44251933a 0x1da43eb43859982)))) (q (q (q (w 0x104c32bcb11102e 0x141c04e8c9d0ccf 0x17bc0bb84a30952 0x1aa43fd82b50bd2) (w 0xd3c1248c3f0916 0xd3e03886df0a8e 0x23ac46a8ca91259 0x1e6c1a7468f91fa)) (q (w 0x1b8c32d8c48869f 0x1c42a28547069e 0x34a1a7ca570f36 0x34e58888170ed2) (w 0x13e2093c34f024d 0x22643fa434f8a8a 0x346a8873d0022 0x188c32c87b1143a))) (q (q (w 0x1e6c191834f0dc2 0x2cc43a1860314ae 0x31221a7c0710916 0x180c3a1834f1a5a) (w 0xd3e52b879b00e2 0x1e8400781e70031 0x287400680111bbe 0x142a285471aca)) (q (w 0xa546cc82cb0d4e 0x1e6c1a78c3f024e 0x110a00cc071169e 0x2cb46d9407195ea) (w 0x239c49488f9024f 0x2745a1434f91a2 0x110c40b865716ca 0x1b7e25f88c28caf)))))) (q (q (q (q (q (w 0xc9434746ef91e6 0x237a386c8fd11d6 0xd3a260c8db0982 0x12fc46f47578bfa) (w 0x195a038c0710edb 0x2334460855d056e 0x122c3ab86ef00e2 0x195e25f892c80e3)) (q (w 0x1bb437480711e91 0x262c47240718032 0x236a377c8e71da6 0x2e423abc8df0976) (w 0x29f42548507013a 0xb3c35586190376 0x1e8618887570916 0x1c4a3d5c0ab0951))) (q (q (w 0xadc40a87fd1a8e 0x339407485031be2 0x122c18187db0bfa 0x3abc3fd87571622) (w 0x94a389ca050f42 0x326a3d0c1ed04ba 0x1c4c3dac92d140a 0x1bb437486d900e2)) (q (w 0x381464547138032 0x4f23ddc48b1a62 0x28fc0b5817900fa 0x4f61888e1f1af2) (w 0x1c603887130fc9 0x1bbe46d86ef11bd 0x1c4e46284bf1205 0x1c543e3c1931535)))) (q (q (q (w 0x205c0518b210e3e 0x21fc54a88150722 0x24a4485894712ca 0x22cc441884f11a2) (w 0x18945c547d7948a 0x1f7618884651d6a 0xcbc05184611025 0x20540158b8d1716)) (q (w 0x5b405c86250466 0x227446289031212 0xc443ee883d10da 0xc4413487d704d2) (w 0x1bb474d86ef056e 0xae29680190dd2 0x2302051ca0b0f61 0x12ec46444c18982))) (q (q (w 0xe9439e47b1899a 0x9a411983231a5a 0x2314481816d0172 0x1d0c26082b70f62) (w 0x1c400c86e90056 0x21fc57b88148057 0x13aa1d2c2b704d2 0x128c2548507013a)) (q (w 0x122c16786ab0376 0x9a418886191d36 0x238a377c6ef056e 0xc44377893d074a) (w 0x282a1d2c48b1d36 0x4c425346ef80ca 0xca39ec171025a 0x5323d8c00d0022))))) (q (q (q (q (w 0x10043fb85050aea 0x1ec40a6c5450cb2 0x1bbc39e82cf1ada 0xac1d287431662) (w 0x6437686e90916 0x141c542402b80e2 0x284c4f88ccf074b 0x1f7625f89268faf)) (q (w 0x2d9450147e5919e 0x234425f89288fe3 0x1c3c40c8f4e8feb 0xe2c3fa87e51b5e) (w 0x24923f2ce9b1c56 0x1f943fbc8cd097e 0x1f96502848b1cf6 0x2b8a0a6c48b0299))) (q (q (w 0x443d880390b76 0x2cc4377814d001a 0x1ba424587e50e86 0xac03880190dda) (w 0x9a415b8cb48057 0x2e423f2c3110826 0x213e473883f8622 0x250c4968e9b1141)) (q (w 0x64374802b0dda 0x1bbc0a68d6490e3 0x1bbe24587431662 0x24b444cca051e8d) (w 0x1c401586ef10e2 0x42015c0190dd2 0x3bda038c5450a8e 0x151c36e8f1b035a)))) (q (q (q (w 0x1e7e3cf86ef8a8a 0x21c600c802b0596 0x9e473d8b5d1de9 0x1bbc4388c53068a) (w 0x1bb4015848b0596 0x1a641c446ef8032 0x36440d6805f0556 0x1b7427683c11e36)) (q (w 0x240a1e0c5450a8e 0x30a40de892916f2 0xa84311819b028a 0x1fbc1e0800518a6) (w 0x104c40b881915c2 0x128c25485070156 0x1bbc16686ab0376 0x1ba42458e9b0c32))) (q (q (w 0x6f600c86ed0056 0x28a1e0c48b1979 0xd143a18b311a5a 0x1e8470240a3852a) (w 0x1fec78d8dad035a 0x15142a386dd0db2 0x28c16686ab000a 0x122c00c86e90056)) (w 0x827 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1049465171914481850),(3,1153060607526346949),(4,169328549060628),(5,136904634491092),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,9445881520548904394965),(13,9335011874682304741522),(17,8191340772507713486999),(18,896282853212880934),(19,1400997),(20,563000534916071460),(21,9408961000357622358198),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,13423018121),(31,15089778950057228369924),(32,15906611389),(33,170432825581606),(34,70126220951337324852560035),(35,1720444883825385534),(36,1711436583985127484),(40,13691617436),(42,14942214005766452543494),(43,4685968447312663076937),(44,210015244574799),(45,572008833749540889),(46,106663500832914),(47,106664373272722),(48,113812473921682),(52,1144036913919049874),(55,1121499123834732694),(56,1148540515224412334),(57,10805805208),(58,89620667891861),(59,563012082405703748),(65,136903896236219),(66,16711844041),(68,1153060607727722709),(69,106663500767381),(74,15167840403),(75,1049463522445557957),(81,77078319217912082551234743),(82,13135131245652913725538),(83,1144050660432199899),(84,10182981046451145187346),(88,1062978719441445059),(89,14094366441082954178654),(95,1582161660512826952449269436645382),(96,10256777031044749778965),(100,86871620378770),(101,100065759912082),(102,100066162573463),(103,100066162565266),(105,14057256753761316438052),(115,7047480482860056608904),(117,11806600823042721931319),(136,76472601789873624123146395),(140,117112149319766),(141,9408884439714182586563),(144,69827377897575),(145,1139532216055341243),(147,562997786136993817),(149,995400533492850834),(158,435613604393199462129036878888928048095253),(161,999920078253842627),(162,111230030895653536008077418),(166,77077691956552683652341922),(167,124825059142337090847719446),(169,828748103612006536),(184,10805821596),(185,131955422773452),(187,8781717661403473027242),(189,1914091971288031279),(190,1603350193397997645),(191,1342132618984276011),(204,11544076450),(206,1612350795918204963),(209,1324087980348203042),(210,1324114368627269666),(221,129758010237125),(222,631424684301927125685863252093),(225,1080992568865448047),(227,1049443179064344726),(228,936859236566507685),(229,231453774987319),(243,60450903175713274703863862),(247,6936818042713255731354),(248,15704342601),(251,1053968771340230803),(254,9187523510829667770546),(258,1342130966160039973),(259,1148521271623344298),(260,15435874377),(261,1657386792661942317),(262,27985068067),(264,13135468945795038199853),(265,128452353101016640017219620),(267,139650191056955),(279,120410818715801),(281,37781219511454120752185366),(285,145655974592827369775372087065332959723524),(288,8892402629447102455981),(290,1058473471284887727),(294,1144019320927740062),(296,233653133688870),(301,1369155862660497452),(306,131953275027628),(314,119988322814695694584037380),(335,14130485213878339026966),(336,1148520721666203814),(339,140754200436889),(340,631424381664594305662957502622),(348,1724912746170343449),(351,589329282504779927391449628818),(355,8707921672961711890605),(370,67103463590368790980288686),(372,138551150026908),(386,1387141124581466137),(388,114859537981652103437107245),(389,208915598368797),(390,11807303349947962114093),(393,25502392365),(394,208915598581789),(398,16912982202),(399,1116992771199557683),(411,118477608298068373619736582),(412,1058467972988494019),(413,11437553315291949621270),(414,93696436745360302324047897),(415,122106156644342787438133278),(423,8855274924977035386992),(424,139650796044470),(425,1121500773102272662),(426,9445818463006825767088),(428,1153061707239121071),(429,72241951798120116749811859),(432,10201251913),(441,42373990440961601020782400536692834478),(442,13208364209365737578563),(444,6789226074624954228872),(450,1071985917353828522),(457,1715905546915610656),(458,70730351788228314702241939),(459,11953868503918762827842),(463,112163609419970),(464,1144052860529279208),(465,326709956869046373637753005264153272082594),(466,208922041360491),(468,4685936919366223913033),(473,12027664488512367419458),(478,113263121064130),(479,126457260597442),(480,8191340774156578160792),(481,126457663250626),(483,4686036005155095937084),(489,1062978719843958959),(494,1148544913472184495),(505,77077581330124837706023058),(510,67103463608385938268831900),(511,932356736383549611),(520,1144042955796766823),(521,631424684338820613833282355353),(522,1657386792661917765),(524,126034501605920164077453380),(531,107214867447987),(537,72543076353791114240868498),(538,13208364209366475874383),(539,1657386792527847503),(540,210015244394575),(545,208915598770235),(546,126941269766614630185648198),(548,114912388505794),(563,12396716465226540220488),(567,114912791199944),(568,131955422757064),(569,1044962122311393487),(570,9408879922368914677918),(572,11438125340071033815102),(574,1878054926387961875),(580,1144051209516687513),(586,119860996235427),(588,419241834279339531873842320166084881203204),(590,28253503523),(599,486442641329258546),(600,25502392397),(603,129207314702514),(604,13356523699727302836298),(608,109963377836086),(613,1638521),(615,563010433473806374),(627,1148557009375371451),(629,37782916774041237798141972),(632,38884422113922013292942183907135291538),(633,70729318639943150436868250),(635,113261375897625),(636,113261375897752),(637,1121527164602958022),(640,1071984270166769847),(648,626468994619286449688080244892),(652,16980582641),(656,8560329705973794463902),(657,4685981960860928131134),(660,130305551278274),(662,126457260212326),(672,139101912670395),(676,17047478490),(678,986399931912011934),(680,208915598811227),(681,16913113277),(691,1612349146651091011),(692,8634080632029593223327),(693,1878059874593038386),(714,67405768890801585246396594),(734,128653061865505),(738,17047683198),(745,14462751801482010001480),(768,195720653889581),(769,1153061707037761695),(770,1657393389933281325),(780,138554573168874),(781,1071985916682657955),(783,138554371817629),(784,138554573168797),(811,16912449561),(816,1144046262788374758),(817,112161730027669),(819,56221765789932420124311572),(834,8670969634170376544442),(839,9297996782746064617534),(840,13135468926553584599060),(842,237501088940082),(860,20771418766623103065175181218470658098),(868,8855500134100428792012),(879,102264782643258),(892,14351864145614343290884),(893,563016481458847800),(894,14499438098204019703812),(895,1769969080590188548),(896,14647012050793696116740),(897,8855482104307212951688),(898,14942159955973048942596),(899,14794631044877875544068),(900,15089787958356128956422),(901,1148557009912447198),(902,1135009372893806716),(903,3481957),(904,3547457),(905,13423018056),(906,14315015698961427202052),(907,14499483139698522718212),(908,14610163604140780027908),(909,233103042428978),(910,14942204997467551956996),(911,231453774987314),(912,14351918195407746891782),(913,851281496253972616),(914,14610172612439680614406),(915,9408974521053518610654),(916,235302065684530),(917,8781708649257691013290),(918,3514715),(920,3219733),(921,3252501),(924,3252503),(925,990909030104277149),(926,117112082538654),(927,3219739),(929,1148547112294113455),(930,3383643),(931,3186983),(933,3252519),(934,3285287),(936,3186987),(937,100064081657919),(939,13423263798),(941,3416379),(947,8560329705973391835302),(948,3449141),(950,12214255641),(952,3449143),(953,2941239),(954,1144046262788341919),(955,3383611),(956,3416411),(958,229254751731762),(959,1148547113099706558),(960,1387141674337493012),(964,1724912746170351648),(965,3219787),(967,1459212463790161989),(970,3252551),(972,2711877),(973,17181909193),(974,12212041833064035303428),(975,5213210692822633602569799978115224),(977,8781505963632073498794),(979,533621239635708683153523776462564964302854),(981,959382182505422995),(982,3449173),(983,3383639),(984,927837191622869129),(986,138555176460412),(987,115762838568873246023598187),(989,999919528095088792),(991,1116999371088609400),(992,4685968442364458041376),(994,3514721),(995,14351958748145828020228),(996,2892097),(998,1076488967493869762),(999,1387141674538827812),(1000,207265190395972),(1001,1148547113099509926),(1003,15385606991695557001323),(1004,139652272644191),(1005,16107765872),(1006,15704342553),(1007,3416427),(1009,3481963),(1010,563009333223677972),(1011,1144050657008746559),(1015,3481969),(1016,1896084170183860260),(1017,227055728476210),(1018,16107372656),(1019,15436284006),(1020,136904701452472),(1022,71939757254721205549359317),(1023,623994324130717185556929396884),(1026,1071983720075436230),(1027,76171182144862937689981130),(1030,8781690634857503539346),(1031,70729171052474814881349786),(1033,2292105426830165765949484571869188),(1034,4612172440176251256852),(1039,3137905),(1040,2031768),(1046,76171182144862936817508547),(1047,106663500726393),(1048,13355951675504417628234),(1049,117112082825373),(1051,1062978718233223331),(1052,1441184869865873447),(1053,9298140914980463673540),(1055,68725651202068),(1056,500914421684320078174888386807470143619076),(1057,227057674674231),(1059,837753097467387927),(1060,119855156797526),(1061,1071984270166769859),(1062,122607761547410),(1063,8855256879239759888404),(1064,7859249834636969795720),(1066,128650444644438),(1067,7859249836836194402440),(1069,16644489273),(1070,122605748281490),(1071,129206912049330),(1073,3407993),(1075,1720444882952609847),(1076,572019281995948105),(1077,1153061708514549950),(1079,195720318378052),(1081,126457259802711),(1083,1720477324451766366),(1085,1153061708312797359),(1087,1035896640953155644),(1088,5172628540037113112642078031437944),(1090,71032583243129772234465454),(1092,70730351788228314701947027),(1094,1144042956669296749),(1096,210015244501051),(1098,169328817659940),(1099,169333179736100),(1100,1135044008784920663),(1101,127007687401635),(1103,113261375971486),(1105,210015244501023),(1107,25636626463),(1110,8670956114574058995858),(1111,113262516822174),(1112,7859114700806605160595),(1114,1116993324109987942),(1116,4686036005154961473596),(1117,8781690634858308944030),(1119,10403119255),(1144,563012082740985903),(1147,16712007833),(1152,14228717720),(1167,210564866203708),(1168,77078319217912082282799267),(1177,1053962167961600093),(1197,2031828),(1198,1040442027928903859),(1199,71939646596776409353797790),(1200,824246703007907976),(1201,1071986469458452675),(1202,8389484589),(1203,6491148592609201574776840244412475),(1204,14462598659850004201478),(1205,1582191371073917402547305542893572),(1206,2089281327771555914135819929124868),(1208,25502392428),(1209,25502392433),(1210,9408897944465281007823),(1211,139104127639708),(1212,34156213174254881469030473),(1213,195724143591522),(1214,3383607),(1215,1387168615258095672),(1216,15121510078609214046209153087049875460),(1217,1139543212782231701),(1218,1062978719374139562),(1219,1612350796187099174),(1221,4169450608248899690569),(1222,495455339551440964),(1223,1139541013624758459),(1224,107212853936277),(1225,129208120131762),(1228,999920078253678739),(1229,544759813722670512407171031194),(1230,3481959),(1231,572025879401316414),(1232,544968544019169300),(1233,14094370921041806483550),(1234,1148557009375576286),(1235,1148557009375445199),(1237,8560329705972988919954),(1238,128657827389637),(1239,130305752391836),(1240,986391685037899923),(1241,1148554810352320734),(1243,3383659),(1244,3121515),(1246,1630371791967707210),(1247,1085496718316355754),(1248,1121523315976487078),(1249,136904701427875),(1250,1630365194897940522),(1251,1071985917487964323),(1252,1148549312122773662),(1253,1342104578082299938),(1254,16712081592),(1255,76170997623371307947630762),(1256,172627285237786),(1257,3383655),(1258,1387177408666730532),(1259,4685954936513512489010),(1260,169328549183493),(1261,128656686538949),(1262,23891599365),(1263,13208364209366475857993),(1264,208915598630972),(1265,24093073464),(1266,3383679),(1267,8670969634171383210138),(1268,3448953),(1269,33249260510082084213694514),(1270,3137845),(1271,4612095880082298961945),(1272,3416445),(1273,1153061708514517182),(1274,21104029887808696766092831246501593092),(1275,77380661380311127192035504),(1276,208915598639163),(1277,1148520721666203811),(1278,1860115304400543806),(1280,169883070087230),(1281,1603350194404778020),(1282,16711753881),(1283,1711436585461702748),(1284,544992184458739750),(1286,3449209),(1287,990909030104408265),(1288,139104396091548),(1289,3416421),(1290,3416373),(1291,15436677222),(1292,1612398075388420194),(1293,140204444623079),(1295,1153061707843354831),(1296,210015244443710),(1297,1148521271623344282),(1298,1071984270166999223),(1299,1053963273782337688),(1300,196819494158374),(1301,196819964190790),(1302,1612358493171146822),(1303,1148544913472151727),(1304,210563725353028),(1305,1720444883556876367),(1307,983045),(1308,1711499812279394396),(1309,71939794188723605458084010),(1310,1558296054712688666),(1311,1414199006632304666),(1313,1157564759124418793),(1314,15705358435),(1315,3449175),(1316,210015244501047),(1317,25502392411),(1318,210015244443703),(1319,16711753912),(1320,77078319217912082282799263),(1321,230905831325788),(1322,1148554810352296158),(1323,17181909145),(1325,572025879401291831),(1326,1071985919501590726),(1327,8670992119180412764308),(1328,17181909223),(1329,1720477324451766382),(1330,1720444882482847799),(1331,28455149624),(1332,9408924972110828871846),(1333,1044948926493917320),(1334,9445872496305608679618),(1335,8781695141208057569443),(1337,8560329682882506653832),(1338,1117025214779031651),(1339,1153060609002741948),(1340,999920078253891738),(1341,470968576149796767899684002923542193684484),(1342,1053963273782337722),(1343,1657386792662171695),(1344,1387155418501234713),(1345,25502392412),(1346,208915598762076),(1347,175925820317728),(1348,8670969634171584471212),(1349,14315177848892333588552),(1350,170428463505430),(1351,881511234947517659560595226660),(1353,14020606488585171869788),(1354,208915598762044),(1355,170428262178838),(1356,138554371448988),(1357,14351958748145626693636),(1358,126458804101314),(1359,1657386792527667248),(1360,1657386792662171721),(1361,1396148323836420118),(1363,572015983460925502),(1364,563012082405703716),(1365,136901748514991),(1366,60152780015004877472015828802689917026),(1367,8634112169872106864802),(1368,1148557009375559900),(1369,1148557009375559868),(1370,210015244476475),(1371,38884422113922013366774196199052525724),(1373,1071983718196240547),(1374,139104059367485),(1376,140754602934383),(1377,9335052420825128517834),(1378,1720444884228071518),(1379,70730351788228314702299290),(1380,8338874184453332582546),(1381,68312352435422232300568732),(1383,1153060609002922204),(1385,936859236566245447),(1386,1612349146651091017),(1388,172627486793754),(1389,1612349146650828835),(1390,1017928977594400950),(1391,1071986469458731210),(1392,3449191),(1393,8855482103757322895496),(1394,3137847),(1395,14094393464879741657182),(1396,72846488485888830205403332),(1397,140204444623049),(1399,126459072594119),(1400,72241988714110318246510746),(1401,102266259726501),(1404,12765845008632473411666),(1405,102266125508775),(1406,1612350796187099206),(1407,119860593516741),(1408,1715923141249335328),(1409,9408956492909703970936),(1410,563016480049299512),(1411,563016481123303480),(1412,1121484278414360724),(1413,4686036005156035477596),(1415,25703719004),(1416,12483739699),(1418,1044931881714384933),(1419,4685981961960506974281),(1420,4685981960860659859529),(1421,1585318752055590937),(1422,4612194985665668808784),(1423,563009330807717908),(1424,1896074820777869348),(1425,17181909233),(1426,1117005968963780728),(1427,16712081591),(1428,3080313),(1429,1396163717401862169),(1431,8670987650768714547362),(1432,129206710657187),(1433,139652205052030),(1434,1040445327000658083),(1435,120410819035308),(1436,210015244632123),(1437,846779546229661850),(1438,71335294326897291684176051),(1439,16712081561),(1440,195726291075170),(1442,544996034964029478),(1443,8338874179505261658258),(1444,16711999672),(1445,8892375579808905945224),(1446,671105071203156018),(1447,17114800369),(1448,1148557009375518942),(1449,1630365194897940554),(1451,7010605019007691284634),(1452,71032767728592055201939643),(1453,1657393389933281360),(1454,1080995317913796767),(1455,563000535117389846),(1456,572025878327255062),(1457,77077802650513079706960030),(1458,3449189),(1459,8634062630276407222431),(1460,124258908332215),(1461,1153061708111864030),(1462,1153061708312830127),(1463,8670969634170376511647),(1465,1396148323836420134),(1466,122607761555607),(1467,927843789497966747),(1469,13758865594),(1470,139103053717676),(1471,2089303612203088261587729672962052),(1472,72846488539929276753395888),(1473,1153060608599883932),(1474,131957302050973),(1475,1040435979809480854),(1476,1040435979876753586),(1479,196819964190758),(1482,855786745484230699),(1483,1058450378654703779),(1484,8670825501939333439642),(1485,1720444883825385566),(1486,1720444883825385563),(1487,855786745148760218),(1488,4686036004055584063548),(1489,208915598770267),(1490,1121506818872516758),(1491,855787295844130979),(1493,1387190602873372722),(1494,1049465720596390082),(1495,140754200355000),(1496,1040455772025512107),(1497,11363757330148186365977),(1498,76775645018612311555809343),(1499,11437481256048577101871),(1500,25502392349),(1501,1067481766225600674),(1502,9335110951675620638893),(1503,132507057873052),(1505,905324690909896852),(1506,195720317820963),(1507,927846539149631651),(1508,8855473066866287550488),(1510,108208159095515022501929030),(1511,230905965371454),(1514,175926021685273),(1515,1040435980078088375),(1517,8338932739496235008195),(1518,8892402627248079315142),(1519,71939757146614470708412578),(1520,120960574455877),(1521,8892402629447102578844),(1522,8892402629444485013660),(1523,819738699293483032),(1525,1144034160576274525),(1526,16711753911),(1527,279798931323641768027426439172),(1528,1044957722989633672),(1529,1117012562744901725),(1530,1085496716369977517),(1531,11437260581316170539046),(1532,17047437407),(1533,14630772831),(1534,3858156880637391879129872562009310750438457350),(1535,1040432681274720406),(1536,15435849814),(1537,117572721930475793989894150),(1538,14630469717),(1539,210563054059575),(1540,28317832031714857941190544562782150670487830790150),(1541,1135039062928777302),(1544,229254751731771),(1545,140754200355017),(1546,1703910586891928834940339568640004),(1547,140754199961753),(1548,9408911456362869244086),(1549,228706942173243),(1550,16912449657),(1551,1044933531653136520),(1552,3137857),(1553,572004985593102361),(1554,995399983804268701),(1555,38365611197765780921311502653806152128594427559940),(1558,126038375953610293308178468),(1559,139648178307145),(1560,1121509569463771294),(1562,14647124667723489001476),(1563,69826370822170),(1564,7890624882220976496232911356428294),(1565,139102919499924),(1566,139654889177183),(1568,13355938164155175510058),(1569,202317723713613),(1571,1387155418232799261),(1574,175925820325919),(1575,1071986469458256035),(1576,15704285270),(1577,1148548761762881719),(1578,136355146301539),(1579,1144016572148334655),(1580,76171071234683574798221466),(1581,15906152610),(1583,4169446102448839639090),(1584,16643710983),(1585,959382182505439379),(1586,9150639029325103300719),(1587,66195846807381092649484442),(1588,8080601748624037404827),(1589,140204713124072),(1590,1769964133459124247),(1591,13355938164705535516714),(1592,76171071248199321818316956),(1593,10182981049200192692242),(1595,14027415752),(1596,5111756545775210326091619905093795),(1597,8117526774614708166811),(1598,2031623),(1599,991249),(1600,10403119253),(1601,990912328639266975),(1602,1022439721631121555),(1603,15385007945872021471258),(1604,12765570287405265018909),(1605,990909030103998616),(1606,9298240003514221715480),(1607,129206710624419),(1608,175926021677081),(1609,175930383753241),(1610,136347495653459),(1611,124259512279187),(1612,128106796474565),(1614,16913072252),(1615,8855482102657811251336),(1616,210565000028185),(1617,231454110531634),(1618,828749203123650696),(1619,131954818023449),(1621,13422485521),(1622,598023),(1623,208915598630971),(1624,14630469705),(1625,139654083772511),(1629,8560226112736803233988),(1631,8117553787416043864223),(1632,13624737989),(1633,136905372786872),(1634,9445872506752915439803),(1635,1878059875398467634),(1637,227056332455986),(1638,1715933587817988176),(1641,572019282264440900),(1643,13624737991),(1644,11806425148020893351983),(1645,1044962122311262411),(1646,14056842373115293614154),(1647,855786745484386458),(1649,8892389116999288766630),(1650,563009331009085466),(1651,1044945627757707417),(1652,169328817414163),(1653,1121523313090527368),(1655,170980635459634),(1656,574474002033287802400930152614),(1657,1896069325300359218),(1658,209464213651524),(1659,126457663250629),(1660,8117553796212875288733),(1661,9445872493556225515707),(1662,29621708112329671178600470),(1664,136904768413849),(1665,14966595740),(1666,1153061708514418895),(1667,990912328840634522),(1668,8560329705973794521246),(1669,563003835195998267),(1671,230905831325756),(1672,208915598581819),(1673,1751954682080706564),(1674,1004406083547381919),(1675,11437553313642615029798),(1678,229256563884123),(1679,1720444884026613847),(1680,1486237360290619461),(1681,7748737179928536990979777603788882),(1683,127008827957394),(1684,131954214576300),(1687,170430141227039),(1688,999919528095088794),(1689,1441220604396503088),(1691,1144045709810909342),(1692,8670825501388973662362),(1693,1148557009375445182),(1694,1720444882751512638),(1695,77077728922105571733528732),(1697,1148557009375576254),(1698,1153061708111863998),(1699,124808261599429),(1700,1121523313560477879),(1701,9445818463005819003055),(1704,927837191354384408),(1705,122609707712663),(1706,544997684500004920),(1707,23891640325),(1708,1071984270166999215),(1710,120960574496915),(1711,3137883),(1712,1058450378587398298),(1713,1135007169977983033),(1715,8855513644349823500479),(1717,8560325192478562525320),(1718,6789221562228831101064),(1719,124258908037267),(1720,4685914397519326462002),(1721,242662544862056434120058617881),(1722,990912328102273171),(1724,1414199006632304682),(1726,873798943896707223),(1727,1387177408465395732),(1728,124258908020883),(1729,210015244476471),(1731,117269973957713831009583108),(1732,9408974521053518479550),(1733,1396146674501730326),(1734,990909030104375491),(1735,96725281694003296756662304),(1736,104465954168995),(1738,8781713157805590405283),(1741,138551150084245),(1742,589330490434425815846331203746),(1744,563003835665760306),(1746,16107839691),(1748,126038708035597594008600683),(1749,15704465514),(1750,990912328840593594),(1751,195720318345284),(1752,113261375897751),(1754,102265051635863),(1755,175926021652497),(1756,70126183976784384342171844),(1757,67103463608383188885553298),(1758,860289795624386711),(1759,4612172461069388365874),(1761,8892389109851255054537),(1762,572025878461775931),(1765,887277853652828252),(1766,139102919499972),(1767,38387453497865138430525490),(1770,4686036004055584309303),(1772,52178243255081260601996605983754985491),(1773,9150512907099087233144),(1774,819548647207832387062027304964),(1776,792373507637284016428989906976),(1777,1148544913472209071),(1778,107212988154007),(1779,1121527164602957990),(1780,119860459299015),(1781,71939794188730202729169068),(1782,6369414459848786694579663816376346),(1785,4685968447312394436646),(1786,1720444883825385559),(1788,9335124487216131555484),(1790,13208440770560141221967),(1791,1067477920552427668),(1792,633902376736029476273035395222),(1793,140754602672223),(1794,121510733455532),(1795,9335137999664885350570),(1796,8781695141206715383966),(1797,9408884439712907468966),(1798,1085494517682479270),(1799,9298158932676165722259),(1800,421967250557172199599835668075929242042372),(1801,9408879925118163730598),(1802,563010433741979690),(1803,1085498917339250839),(1804,1720444883556876335),(1805,1148557009375428795),(1806,10404369016175146000402),(1807,1441220604396503072),(1810,12482953267),(1811,7010591510957521100953),(1812,9408668240539762811033),(1813,959382182505414802),(1815,855784546461147286),(1816,114857251139427585899315320),(1817,970579147049783329211019296774),(1818,15495544278082228994074),(1819,68311909709049317496742046),(1820,1071983719001669795),(1821,5213205737435330040287445438906521),(1823,8634067138824910708890),(1824,12215083159),(1825,842270998262964375),(1827,9335110958272690364570),(1829,1071985918628880557),(1830,120960977641668),(1831,544997684500004919),(1832,9298240005711365873732),(1833,8892393622247377756318),(1836,8117553797861068751003),(1837,1139540462862434491),(1838,1603413424443408452),(1839,1736856),(1841,117279824591106785948073988),(1842,113812272791734),(1843,8633995072433504403602),(1845,100065759371318),(1846,127007687327907),(1847,126452360855647),(1848,628946084214071732561583390922),(1849,8707723493685574607012),(1850,9335106466220082897082),(1851,2031816),(1852,8634062631925674623125),(1854,1720507014486941758),(1856,7416302772144540139668),(1857,11806952137353191014462),(1861,15385719596536963022916),(1863,102265185853589),(1865,1153060609002791125),(1866,1139532216458059970),(1867,1062978719843868847),(1869,138554573144173),(1871,1148531167496462499),(1873,17047478447),(1874,990912328840503455),(1876,12482846778),(1877,74962256307206961366515768),(1878,1720503712999268458),(1880,990909030104015001),(1881,113263121064133),(1884,227055728476219),(1886,999920078253891786),(1887,139651399532631),(1888,1053953926456688786),(1889,846779545692692634),(1890,94909827262544455701856282),(1891,614090803668639458854739361818),(1893,594283158134536328401124917446),(1895,8892389109847899226268),(1896,579423041886100376784526074018),(1898,139654620708959),(1900,9372081032906099441784),(1902,8338770589565932830883),(1903,74961001748459373261471890),(1904,752167665607172152),(1906,8191340772507579359426),(1908,927848187544453241),(1909,113261375897721),(1910,77078171589916297077833886),(1911,16644972777),(1912,544994935116955704),(1913,71032730672951778725888163),(1917,122608030015637),(1918,16107118704),(1920,589330793994154389098380648603),(1922,15436030054),(1923,8117553796212875280533),(1924,113811936993429),(1926,8781713157804248031390),(1927,67405768890801585246396563),(1928,837769594772381754),(1929,106663500800151),(1930,9408974521053518610622),(1931,131407344656581),(1934,14094393464882962882654),(1935,196271215050811),(1936,76171477301772564833435716),(1939,900822188578897983),(1941,7010587004609114611861),(1943,927842140230459543),(1945,8338730057169554948259),(1946,12214804534),(1947,7600932352364161155193),(1948,9408902456310104449197),(1950,1736904),(1951,1035927976698961979),(1956,16912679036),(1958,66498779337643691248697499),(1959,208915598811243),(1961,1148548761762652315),(1962,9335110967619613073595),(1963,1139540462862295213),(1965,8523323606392395554974),(1966,1148548761762848943),(1967,1040455773703495846),(1968,860288694569083016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6437480a30f3d 0x6f4209848b0056 0x3272051c02b0596 0x6605180190dd2) (w 0x10ca051c2790b29 0x146c3fe80ab0aea 0x6f624584a30952 0x62209ccf715c5)) (q (w 0x2ada00cc02b17da 0x28bc32e85971c52 0x153459a8e668057 0x1b9c1a68dbb156e) (w 0x62015ca2f0056 0x9ec73645979692 0x1e7e16585968ddf 0x13aa3d0c73d1ad9))) (q (q (w 0x38aa275c2690622 0x1fee36e85950502 0xef21a7c34f12a1 0x197460c48718ae2) (w 0x14141c0884a913b 0x2286373815b158e 0x1a92455cb6d1c11 0x128c00c85b10ff6)) (q (w 0x1fee2cb82cf0916 0x2392459c4eb11b5 0x5ac1b244eb89d6 0x1d6417f871d11c7) (w 0x76c0bc81e51362 0xe443f18db70b9e 0x2aa440c87850042 0xb4c54287d700ee)))) (q (q (q (w 0x119458e862b0ab6 0x327442788b309d6 0x141434e832307ca 0x38ac64082811c1e) (w 0x3a6c2cb82b50f3e 0x12a404e85071b9a 0x1fec2518e050402 0x862cb82cf0916)) (q (w 0x16a432486031155 0x6401086ed1a0a 0x13ae0d785a48043 0x1b6400a800d077a) (w 0x151c2d886a51c56 0x1f5e24580190a8a 0x38ac6408015158d 0x1e7c00c87d7113a))) (q (q (w 0xb3c24584a90042 0x6ec68440218b2e 0x146c28e8d470c32 0x15c401b85a48faf) (w 0x1fee3528d090db2 0x1a8c0dd80070c31 0x1f5c6ba87fa800f 0x33042a285471d66)) (q (w 0x1c24580191136 0xb92351c5970042 0xf7477285710236 0x6424580070d46) (w 0x286c0108cc10b2e 0x1f5c6d640078032 0x642a285471d66 0x46e01080071982))))) (q (q (q (q (w 0x5400b8571168d 0x64245811b1dca 0x286c00380210f3e 0x1c444240078032) (w 0x1d0c140814d101a 0x264c329856f1662 0x22b2010c0190916 0x22ec2558f07011e)) (q (w 0x15142a387fd08ea 0x122c4c986530ade 0x46e00380210032 0x227434283bd09f5) (w 0x11d6329856f0efe 0x3acc5d881770bcd 0x15142a3811b1176 0x15bc329802108ea))) (q (q (w 0x1e00c879f000e 0x101c563804d1b69 0x38fc251411b8046 0xa04085859502ef) (w 0x1b7436c8e0907e6 0x16bc35285450a8e 0x122c00c889b000e 0xedc1ec43f38042)) (q (w 0x128c28d843302e6 0xe457144758916 0x11d623a83990066 0x26a27dc48b072a) (w 0x42c06683df0942 0xe8c0308a05038a 0x257c629884b0d32 0x19432e83b91c16)))) (q (q (q (w 0x841f983dd09f6 0x2bac3fc848b1136 0x8600380190b5e 0xb2c06e86670e19) (w 0x146c04e817307c6 0x122c25184a90a0e 0x356470443a3856a 0x26c5028b7487e7)) (q (w 0x2fb42d783f30d32 0xe8c73c84a709de 0x122c2d787f91d36 0x39b40c385a087e7) (w 0xe641f9805f0ae6 0x151c36c8e090746 0x3a6c01087f90a8a 0x16bc35286e915d6))) (q (q (w 0xfce00380190916 0xdac0b68be71185 0x20743888d330622 0x37c12a870d1526) (w 0x168c18e83cf0452 0x1bbc0c1818702a2 0x36ec2b98e6d0316 0x276c30c82b508ea)) (q (w 0x141c1cc8ac70236 0xe8c73c84a71c0a 0x122c2d787f91d36 0x2a4c0c880d28307) (w 0x186418e868f1ce6 0x16941e780df0646 0x197c5178de3115e 0x60c083800d0e7a)))))) (q (q (q (q (q (w 0x46c25385071c0a 0xe8c1cc8e79158e 0x3a6c01087f9056a 0x16bc35286e915d6) (w 0xfcc00380190916 0x382c15286e68307 0xfcc0c1865d113a 0x6400387f90b5e)) (q (w 0x4f446141838042 0x1ddc388831117aa 0x28e4408881d01a6 0xd3c34785fd0cce) (w 0xc8c457815501be 0x38143fe82010efe 0x12a425383cf0a0e 0x61c01b808f0126))) (q (q (w 0x16841db83b90546 0x15bc32989930b3e 0x134401081830b7e 0x122c3fc82b515d6) (w 0x642d786a50dd2 0x6673b8007800e 0x2552010c3111341 0x1bda01bc9490bee)) (q (w 0x9fc00d408f8a3a 0xd1c787805e8037 0x15142a388ba8127 0x4f6763895481a7) (w 0x3a4a0c1c8710b49 0x197c39341878dd6 0x15c42b9805c8547 0xa94022805c854b)))) (q (q (q (w 0xd3e03288a0808b 0x194c3708007011d 0xfce0838ac68747 0xbd22cbccfb0d8d) (w 0x9fc00781f51d3e 0x764112868a8ccf 0x26bc365468584c6 0x2b5448442eb85d6)) (q (w 0x87c4d8468f924e 0x1414223868b042a 0x1a8e085839506b6 0x3d4a386c2ff0ccd) (w 0x1a3c49e479f96ba 0x17a410a868a8d1f 0xb6634982d88faf 0x3d5a16ece1d05b9))) (q (q (w 0x1df23fdc51d0c26 0x271c0a6484b9536 0x3c020a6c6590802 0x13fc1fd80ff177e) (w 0x2a22427c33909fa 0xe646e648718482 0x22761ce8dcc910b 0x15046ba866700bd)) (q (w 0x64442889d080e 0x221630c85470a8a 0x2cda450c5b303a1 0x1b2c2a08317073a) (w 0x221644280191157 0x3932456c48b141d 0xd1c78a48b39682 0x17a442c007110a))))) (q (q (q (q (w 0x3ba245dc5710ae6 0x151444288c380e2 0x1a72442ca7d0a8e 0x357441048e58ab6) (w 0x246601d83da91cf 0x3ae24b7c3b70711 0x1b8a3e3c55f0f8e 0x23e0038347011e)) (q (w 0x27c44ce86b11799 0x2ca4358c8031012 0xf8c1d385b31e0a 0x262674d803b07b6) (w 0x20824cac8bb12dd 0x265e28389899312 0x20824d4c8bb14dd 0x26d66b589af8076))) (q (q (w 0xe640dd805f1352 0x5cc00c8007132e 0x147430c85450a36 0x1c479b4997910a) (w 0x151c2a289971377 0x3aac0148e50932f 0x75c0e982b50322 0x208412e81af0076)) (q (w 0x26240dd89b50716 0x4c00a800d0126 0x151c00c8007132e 0x146c0b98e050a0e) (w 0x221428e86190a8a 0x2274113861c910b 0x227628e86c30d8e 0x39341c58e8b10c5)))) (q (q (q (w 0x291400c86d9113a 0x1ac2431c8850cbe 0x20847828b2915a6 0x1ac6283889d1d36) (w 0x13bc7028b9f0125 0x26264d784128127 0x146c0b986b10376 0x227430c854510c6)) (q (w 0x221432f80190db2 0x1e6469046b1800e 0x1ac446148638f1e 0x1e32358c5470a8a) (w 0x10541ba83970f8e 0x250443f85810c4a 0x157c495888710a6 0xdd6183894f0be2))) (q (q (w 0x1a641c48a191281 0x165404986230cbe 0x2c0c2458347011e 0x3c52047c4ed000e) (w 0x64473944158cbe 0xd2c18e88e9112a 0x23ec1838375082a 0x1da457087ef011e)) (q (w 0x205c40c881116ca 0x14744aa8619150a 0x125c72685071c0a 0x157c5818019078a) (w 0x23e00386b11292 0x88c4aa8f5b10fd 0x14433382ff0a82 0x15146ba81030f7e))))))) (q (q (q (q (q (q (w 0xc8c20a43758a8e 0x3a45818e75027a 0xe744d68e3f06ea 0x23c1c580190732) (w 0x4f600386b11292 0x31bc6218ddd07dd 0xec44db87eb1062 0x1f2c50984830902)) (q (w 0x15fc2578625131a 0x23ec135813d1282 0x214c2688e3f06ea 0x17c42af892b110e) (w 0x1c3588949129e 0x641ce83990716 0x255209ec08f135a 0x4f4283851d00ee))) (q (q (w 0x253c2af808f0716 0x23e00386b11292 0x10ca051c3450145 0x151c2a28071001e) (w 0x1a842f787d0827b 0x22b42a082c30d96 0x3b4413f88e50716 0x1c9c24580191c9a)) (q (w 0x13f40038e4d1e2e 0xf6a1bac48b011e 0xf744e4800f0f62 0xfbc37b860287df) (w 0x1c393865d02e6 0xfbe00c851d0a36 0x10564a18ad31799 0x23ac20a82bb13c5)))) (q (q (q (w 0x10544f48a52882b 0x147403381731d36 0x641ba85070a36 0x9e41278f2a882b) (w 0x1c1a384150e4e 0x23c1ba83ef0a3a 0x4241728f36849f 0x199439342e589ea)) (q (w 0x1c1ba851d011e 0x115c2268918882b 0xdd428e84150e4e 0x93c0038019011e) (w 0x23c24584a907de 0x1c410424f86ea 0x13ea127c24f07df 0x3c5c32e850518d2))) (q (q (w 0x1c24583dd0e4e 0x393c47544fb8032 0x1aea301c94b12a2 0xe5440b805f0e1a) (w 0x199e033806313d2 0x3a0472087030a09 0x199c20a80650076 0x147c283848b0c06)) (q (w 0x641cc838b1d36 0x18640dd84fb0942 0x23c1ba851d049e 0x10561a28d88849f) (w 0x1c20a824f1041 0x93e1ba851d011e 0x26344be83af1c21 0x9a42bf86250f96))))) (q (q (q (q (w 0x23a442d83231282 0x314c17a892b1c72 0x150400d8431089e 0x3b444ed8f1705d6) (w 0x22b4081838b0732 0x13fc6e684fd1332 0x214c00c848b0a3a 0x253c2f8855f116e)) (q (w 0x26f200dc0071292 0x141c1f28a071372 0x2c9408484ff0a0a 0xf7439386230cba) (w 0x1c4aa894f0916 0x1f8c43189bc85d7 0x157c50380771032 0x1f845b288b286eb))) (q (q (w 0x141c27e83e5137a 0x1fac337846106ea 0xbac4a086251b52 0x157c2f8801b12aa) (w 0x13441278949129e 0xf14003848b092e 0x10ca00dc08f0032 0x4ac6c4424f8022)) (q (w 0x23c00d851d000e 0x4ae2458c631c9a 0x38ac23a80dd0055 0x1a7414184a910a2) (w 0x399c1fe8571076e 0x393428d851f0032 0x4ac2828da50036 0x38e2015c08f0916)))) (q (q (q (w 0x5c20387cd089e 0xac1ad872681bb 0x393428e851b01ba 0x122c0958505000e) (w 0x1e7c6dd402b811e 0x6c04785050056 0x3a0441040dd8916 0x374083808d0257)) (q (w 0x1c24585050046 0x147c00d808f0032 0xe0456340dd9c9a 0x13d41ec8283889e) (w 0xac00280dd1b4a 0x6c04780190916 0x39e461d402b9c9a 0xbae015801b01bb))) (q (q (w 0x122c27e8f170e4d 0xbac015808f000e 0x122c1a78b6286b7 0x23c15186190376) (w 0x1c01582eb0036 0x2adc5b38d88869f 0xe74245834f0cba 0xac1ad851f0036)) (q (w 0x23c00382eb0546 0x2e1c278434f8032 0x2b1c08d8b67020e 0xd3c393865d156e) (w 0x23c003848b0546 0xac1ce83990036 0xd6c28f82eb0032 0x180c67a8a928547)))))) (q (q (q (q (q (w 0x3c5c6dd434f9d36 0xd3c39381f716ba 0xd6c28382a3148a 0x23c003848b05d6) (w 0x23e015838b0036 0x17c41758cf51c61 0x23c4a4894f0abe 0x6c003802b0716)) (q (w 0xae1a58e2e8037 0x196c3fe85770379 0x122c25480ab027a 0xfbc28d801b0032) (w 0xb440e8408f9c9a 0x1c32d8726827b 0x93a0dec01b0a3a 0x640a6892114a2))) (q (q (w 0xec6b541d18036 0x93e002817303ef 0xa8e03284011b75 0x6424581d1049e) (w 0x6c1d1851d0a36 0x38ac0478e4d037a 0x2944006408f8916 0x1eac41041bd829a)) (q (w 0x1c245808f03a3 0x20341e689a8811f 0x15bc32982bf01a6 0xca069c5470a8a) (w 0x6ec36c84131e1a 0x151411789770d86 0x6c1cc80d30a8e 0x23c410851d0032)))) (q (q (q (w 0x20bc581424f800e 0xb462a287431242 0x73c38782b514cd 0x3c1400781a71b5e) (w 0x3c7c6d742eb905e 0xbac47d89551282 0xf5c2f782250442 0xb442a385450376)) (q (w 0xe2c1cc80d3049e 0x8bc02880070036 0x93e00c808f073a 0x93c168c03b0825) (w 0x641cc80d30a8a 0x1ff2069c01b011e 0x15142bb800f0cb6 0x34c1f7424f8a8e))) (q (q (w 0x148464c82be81a7 0x15bc32989751d4a 0x6c24583a30efe 0xafe00c839d0732) (w 0xbae02887fb0219 0xbac025822f0f75 0x23c00c839d0036 0x122c069851d09fe)) (q (w 0xb4600282d085d7 0x13fc17581091916 0x34c15f848b0a3a 0x3b7a175c019011e) (w 0x6c16887431242 0xbac06982bf0732 0xfbc00c808f000e 0x34c15f82d0869f))))) (q (q (q (q (w 0x23c1a782eb14a2 0x1c410801b0032 0x122c0a682a2857f 0x34e00d80d3057e) (w 0x1c069851d11cd 0x23e403b88fc8547 0x20642218d62857f 0xafc778857f0e1e)) (q (w 0x17bc4588f210186 0x3ce42ad86990ade 0x141c27784ed0ffa 0xe2c1178d5d00a2) (w 0x3432d8743073a 0x6c2a280d30a8e 0x1c00c808f0546 0x169a15fc0071042))) (q (q (w 0x3a9445785211932 0x1dfc2b7865312ea 0xe7400d848b0746 0x1d0c0de42d18032) (w 0x1c15f872685d7 0x19644c4434f8546 0x34c1758005069e 0xb4400c82a30036)) (q (w 0x16003808f057e 0x17a00dc2610f45 0x23e4b78a69036a 0x2052069ca091e09) (w 0xad40698955006e 0x38ac25480e5013a 0x3bbc1d3868b07a2 0xe2417f80410336)))) (q (q (q (w 0x94c34c8267132a 0x1654049884d05f2 0x122c1a380a303d6 0x19440c38019000e) (w 0x381412f84ed09de 0x23a049c0051c9a 0x2bbc564408f9176 0x28e01d83df153a)) (q (w 0x34e164803b1695 0xe22051c0a31041 0x17c345869907a2 0x7a410d802b03a6) (w 0x6b400d885d004e 0x1944051834b01a6 0x340c049808f04be 0x3bbc702851f0a8a))) (q (q (w 0x1472684ed000e 0x2c0a00dc48b0032 0x1514003801b1376 0x69c63c401b8a8e) (w 0x15140c3834703ea 0x37a015c0050ca2 0x24e426808f8076 0x17c4d6802b1b59)) (q (w 0xae00d80190732 0xd2c0d9827b0565 0xd2c0d982528147 0x340c0498820834f) (w 0x128412f81e9034e 0x17c015851f1c0a 0xe6400380050ca2 0x1c77680190036)))))))) (q (q (q (q (q (q (q (w 0x36b200dc5470a8a 0x154c203402b935a 0x35d4140834705ee 0x5400281870216) (w 0x1c24581d08127 0x24c01541a78036 0x151c00d800d034e 0xec0e9402b8a8a)) (q (w 0x1a2a0d9c1af0127 0x6cc2d282250796 0x3a020d9c25f035e 0x122c0d985791ade) (w 0x6432880071dde 0x5470281a70942 0x4c2a28547001a 0xac28f80050036))) (q (q (w 0x36b200dc0071042 0xd1c7a6402b9aea 0x18c24584ff0dce 0x69e00d80050ca2) (w 0x6c32883470dcd 0x339c41041b3800a 0x36ec28f810d0506 0x18c00d848b0366)) (q (w 0x640028eef034e 0x3a3c095410d800e 0x43400a8889158e 0x18c0d3851f0366) (w 0x6c00c848b00ce 0x11ac65d410d800e 0x1ec42368856834f 0x69c00784070072)))) (q (q (q (w 0x13fc4cc81090a9a 0x1b9a01cc48b09fa 0xb9456341b38692 0xf8a0dac011164a) (w 0x6d40e8c46b0076 0x3bbc08680390916 0x6c0028019000e 0x42c0d385048073)) (q (w 0x19ec1ec41e9872a 0x6cc28286e50506 0x7a401c81090692 0x640028eef0916) (w 0x81a01cc01b000e 0xe441041e983fe 0x19246dc4039800e 0x56c37286e70cf6))) (q (q (w 0x13fc25281a71d1e 0x64777848b09fa 0xe4002801b000e 0x7ae00d86e6834f) (w 0x7ac0ad82830a09 0x3bbc2458b6319ce 0x43400d8007000a 0x1b920f5c0190072)) (q (w 0xec1f1867b06e6 0x3bbc24581eb0c9e 0x43400d8007000a 0x7da0f5c0190072) (w 0x1b9c37286490cf6 0x7ac0e88ab7069a 0x1c0028eef0916 0x147c01c810d0036))))) (q (q (q (q (w 0xe600c81a70a36 0xfba086c1b11c15 0xec1f040398072 0x276c227846b1042) (w 0x14777848b09fa 0x6c00c8039000e 0xa0462c86a2834f 0x61c2458e41019e)) (q (w 0x6cc0958c53000a 0x69c28f8e050942 0x1c002801b1dde 0x4ae00c8039073a) (w 0x14141ca81090369 0x3c5c328864f09fa 0x14003848b0256 0x3a02095c0390036))) (q (q (w 0x46e2458e650236 0x5c408d803b01cd 0x6c24586e716ce 0x4ac73c80190732) (w 0xfbc01c81a70a3e 0x2ddc04783ee81cf 0x194432785050046 0x4ac73c80e71e2e)) (q (w 0xe400d80050916 0x1c4417401b8032 0x22043a18921037a 0x1c002801b030e) (w 0x8540e940238a8a 0x227c3d88af30073 0x13b45df8bf50bd2 0x393428f8e05049e)))) (q (q (q (w 0x3bbc00d86430046 0x151c2a28007000a 0x8bc767805e8047 0x6c00388211aba) (w 0x6401183990a8e 0x2efc69f4071800a 0x151c2a282a881cf 0x640118399000e)) (q (w 0x38142768bf48047 0x6c002802300e2 0x1d0c0318e588047 0x122c01184ff0036) (w 0x23ac4fc88d880e3 0x20044f8897d0532 0x255208dcb111006 0x46c35088fb0052))) (q (q (w 0x22c45e180b5056a 0x8a40c888210156 0x17c3738323063a 0x97c729869909ea) (w 0x39c7258bf503da 0x147c7028bbf02e2 0x1d0c7ae80710a0e 0x370c321818700c6)) (q (w 0x1c00c80050036 0x3bac59240298046 0x14321884f00e3 0x25d400380290046) (w 0x74a073c48b0036 0x13d417d826305d2 0x1a6444f87b10bd2 0x5344388a5103e6)))))) (q (q (q (q (q (w 0x147c5df8c4f030e 0x46e70280050c86 0x1c423584010fad 0x190c702851f177e) (w 0x14777802901ce 0x4ae00d80070032 0x36f441080ab011d 0x1743738155069a)) (q (w 0x64777811b0256 0x392c0148023000e 0x190c28f8bbf189e 0x39c70280050036) (w 0x1e2d984ea800b 0x3cf200cc00512b5 0x1400c801b810a 0x6601680be800b))) (q (q (w 0x2e3a011c1e50b9d 0x17d433840298342 0x18c4014408584b2 0x2fe79f8e828053) (w 0xef2073c109158d 0x194443d411b8702 0x53632f86e08257 0x3d720c3c3450dc9)) (q (w 0x142e241a78cb6 0x27945628daa8367 0x3cd415d86a11002 0x6ce77e852f0366) (w 0x1184232886319a5 0x209c3f785f10cde 0x2b1441187df16a6 0x14bc26884970c4e)))) (q (q (q (w 0x25240028957129e 0x34840bc879c836b 0x334c2c08461071e 0x2d942f8855f0cde) (w 0x2d4c41387ef104a 0x2b1441187df138a 0x6d448e847d0c4e 0x23a4443885309a2)) (q (w 0x14bc56288230abe 0x25240028957129e 0x4fc14c41b38366 0x189c5a9413f8282) (w 0x6d622188d88283 0x2f520decb0f10ed 0x11e446b87710f0e 0x29dc33b86ca83a3))) (q (q (w 0x7b61678b3283d7 0x7b60f68b490015 0x24ba067c015019d 0x1405341f59816) (w 0x25044c38948814f 0x142a741f7929e 0x1a6c1c442258a96 0x584112424f8d32)) (q (w 0x7f62d881fc84bf 0xc444fa42838ade 0xaa62ff8d868547 0x7ba15fcc211921) (w 0x324c46c41ef84fe 0x2cec1ab42d19182 0x23b46bf895885cb 0x337c6cd82f685d3))))) (q (q (q (q (w 0xc7618186b685d7 0x25621a7c33111c1 0x211c14e435b911a 0x85c788429d97ee) (w 0x1a475e437398ae 0x6ac3b340699d82 0x1a5c24884931356 0xe26424892c86eb)) (q (w 0x24e21c7cbeb12b1 0xb5a1d1c9590a6a 0x12fc46743cd83c2 0xfbe025852a87af) (w 0x343a1fec76d1181 0x1447044079642 0x105629c853111da 0x10ce45480051179))) (q (q (w 0x11861f586370b95 0x2f3a23ac119094d 0x11f6479829d0ee2 0x295c252ca430d55) (w 0x129435444eb859e 0x12c0f98df8894b 0xcc6d88ca489db 0x13e4008800f001a)) (q (w 0xadc13482a2801b 0xb3c006400f8662 0x3603884f71aa2 0x2422008c9770d95) (w 0x17400640338be2 0x198a02ec06100be 0x17e25184a70856 0x1b92030c06706ad)))) (q (q (q (w 0x1c673286e308b2 0xa2a277c34d0019 0x13c65888a6313da 0x2c7227ac47f13d5) (w 0x1b4a27bc4650a16 0x219211fc6cf047e 0x13e6016802f1b16 0xd2c1a6810d0019)) (q (w 0xa2c08e8c14821b 0x4760c980030012 0x14aa1a6cca31049 0x13ee2548429026e) (w 0x4f22a2c0151c55 0x15bc5f1413d8126 0x152e00289228a8f 0x2f722a6c56f19c5))) (q (q (w 0x130c46a454f8772 0x1934325800c8beb 0x6c42d6854c8c07 0x18de01381d28c33) (w 0x151a07fc0ff0a05 0x134306868b0836 0x17542cf45478c82 0x197634d84a28bab)) (q (w 0x17232fc627129d 0x1752331c4930922 0x17562b784211bd2 0x233a333c4731a11) (w 0xf6233bc8d70c4e 0x3cca1ecc3b70732 0x2e8a01cc1970072 0x1ac628586a399ba))))))) (q (q (q (q (q (q (w 0x279a35dc1fb1d85 0x266402e44918922 0x2b402e43398672 0x1b6628f800a815b) (w 0x2402381ca4f1209 0xd1c006470d94ae 0xb3c5a447278692 0xbd40ad83568e87)) (q (w 0x1314481479d85f6 0x243c09089068f47 0x12fc49747ab9216 0x1aac16787b191ae) (w 0x24bc75f87bb8b76 0x1f1e1a08d388f7f 0x29223e5c4290951 0x108420247cd980e))) (q (q (w 0x17aa210c5e70bda 0x1a5c3e8c5e708a6 0x279436b84788faf 0x1b5e40b88110ee2) (w 0x1f861388cef17ed 0x1c5a3fdc5b90279 0x1821c6c6fd071a 0x10d4337406180ca)) (q (w 0x191c00644358c5e 0xb2471346458c8a 0xf4462d868a8c8f 0x341308b4b1142) (w 0x6c42d685a51c1a 0x1a140cc81d487a3 0x30c1e88449007a 0x385c69385730b4a)))) (q (q (q (w 0x2e245ff815f19e2 0x330a061c1b10b5a 0x85c18081d1059e 0x85e140805c83a3) (w 0x62e6338b3b0316 0x2d74140c4590449 0xf4637486e50dc6 0x2bfa224c1630449)) (q (w 0x1ff616384ed08a6 0xd214ec29d05a1 0x58c3714035818e 0x89432889b2818f) (w 0x58c37042d1801a 0x3214152480d8dc6 0x26e04d805c854b 0x232446f82bf1491))) (q (q (w 0x1eca15fc37311e6 0x11fc49d425184a2 0xd8448147b3925e 0x211e29a8914905f) (w 0x1ca2424c3250fc1 0x115455d484d84d6 0x58c1128071165e 0x15bc6a2865316d6)) (q (w 0x8ee1f5823a909f 0x21763cd86e90f75 0x196e32c865b0019 0x7f2431cc8d11ad) (w 0x43a0fec69b0d2e 0x81c17e83190122 0x2d743328e010496 0xd140c386e308b2))))) (q (q (q (q (w 0xd24006409184f2 0x5363728a1f029a 0x1efa22cc2cf175d 0x16c43334665800a) (w 0x3b44034857106f6 0x42408580051136 0x147424584a31c7e 0x1aac2dd809680d3)) (q (w 0x40c0b88d6d16d2 0x320406c80db0212 0x147424584a31c7e 0x14bc66940979876) (w 0x25c5d28cc109fa 0x40c0848c8102e2 0x128c61d838b1c7e 0x25e332851d0916))) (q (q (w 0x2b9a06cc51d144d 0x14445b485ef1462 0x2ac1c5805d06fe 0x122c2518c3b015e) (w 0x25c4a98cb30a3a 0x13f206dc0050a32 0x17bc2e583e50912 0x242c45685410d96)) (q (w 0x208c57087df15aa 0x3c7449f81c3104a 0x24a465980db1136 0x144a9851d0916) (w 0x36404b85190abe 0x24242f788aa812f 0x20944348b650afe 0x1a45228f1d127a)))) (q (q (q (w 0x14644a389270a72 0x128c1c58005129a 0x37404b851d0916 0x4cc111831a80d3) (w 0x1a60348dcc812f 0x366488898b1289 0x36e2b8857300b9 0x3cf206ec2cb1691)) (q (w 0x7b2244ca0500d2 0x122472f41ed800a 0x1941f9406980d2 0x6621f9c493002a) (w 0xf46758a73043a 0x16c41658a4f0dde 0x397c3a1800a8333 0x36c56e80448913))) (q (q (w 0x1161ba806507e6 0x14a45888b4d0951 0x1745c08e0f0bde 0x3412684730776) (w 0x1512126c0050916 0x1941de83759d66 0x167c0d581bf049a 0x93615a848b0b42)) (q (w 0x141c0de81d111fd 0xa944078e790946 0x41c1f9852f02c6 0xb2c3a18f490916) (w 0x16c43528b490de6 0x15cc34c8069000a 0x17dc58f410781b6 0x1da44f282e91d5a)))))) (q (q (q (q (q (w 0x2a0c58888171022 0x141c04e8c8105d6 0xaa0dec4a30952 0x6f4660839f0a36) (w 0x15c406d810706ae 0x3d24379824d0d32 0x1a43a1848b000a 0x1a945a482cb056a)) (q (w 0x379a015c4890b62 0xac03381af0306 0xf3c31b402b8b62 0xe541a881bd04a6) (w 0x3d243798ea304c2 0x1c6f3869901b6 0x1a40028067035e 0xb2c15a87430916))) (q (q (w 0x12242d886a51692 0x41c00640078056 0xf8423586f281b7 0x41e1dc85a5038a) (w 0x1742458d810951 0x1c4414e84788307 0xdcc40b881d0ee2 0x6d423e88fe835f)) (q (w 0x26c41b981af0886 0x17bc30f8a991776 0x1bcc0c183cb0d16 0x1435280691e92) (w 0x6ac0df83b700ba 0x36c2d0859f0336 0x140158007020e 0x1a42d886a50e86)))) (q (q (q (w 0x12245a482cb056a 0xae2458176800f 0x41e1b986d71505 0x141c083889b09e5) (w 0x14bc0b1815d0056 0x1d0c7a486230916 0x19ec1ec86030596 0x1a40028b490de6)) (q (w 0x16c424480070d4a 0x38ac1e78c1e8057 0x122c34e83f300ba 0x180c3a185a30056) (w 0x1bcc33d83d90cfa 0x1c3528069000a 0xf82015c5b10912 0x19ec01581c50b3a))) (q (q (w 0x1a40028b490de6 0xae00385b10d4a 0x38aa022c1090089 0x122c1f985051d82) (w 0x1ec2022c1ab008a 0x41e40889e50d9e 0x41c541850702ed 0x122c022852f02ba)) (q (w 0xdd43b34045800a 0x180c01580450b46 0x147a486f30c96 0xb2c3a1848b00d2) (w 0x12242d886a51692 0x36a015c0070c46 0xac379864d0c96 0x1a400286a5000e))))) (q (q (q (q (w 0x237a003c4890b62 0xb04460402b882a 0x2ed44cf4045856e 0x253406c895281b7) (w 0x41e25f886281b3 0x60e03480050741 0x1eac02b8b17127d 0x3a6c52280d90386)) (q (w 0x16ec002806903ea 0x233202bc0070306 0x322206cca05097e 0xfc4e58537090e) (w 0x1e443a887210df2 0x58c29041838f1a 0x30ec0578010835f 0x2e0a0dac0690a3a))) (q (q (w 0x1b0a0dec6c70a4e 0x6f418b898f16fa 0x7163b08d8e837b 0x74641685290bc9) (w 0x742126ca050fb5 0x1449a41d19982 0x11fc1a68d3c84a7 0x14c41298cb284c3)) (q (w 0x3432a895e84a7 0x85e13f8216853b 0x304a122c2450539 0x323c02e429d8de6) (w 0x14fc3a942a5992e 0xd3619289ee85d3 0x32a1a8c4bf1189 0x9344684095812a)))) (q (q (q (w 0x4bc09286ba86eb 0xe8612687f4872b 0x69a1e7c03b12c1 0x69e0338063044a) (w 0x3221ecc81f1541 0x4c08740c98026 0x32e00a80ca8027 0x17200ac015021d)) (q (w 0x9f402e407980f2 0x236046805c821f 0x17213ec48f00b9 0x42c02e40998132) (w 0x2ae055805c8217 0x172082c10500b9 0x40402e40fb81f6 0x40613d810e80bb))) (q (q (w 0x402087c48d04f9 0x194c56f427d92ba 0x105613c87c687e7 0x3b42239cb3d042d) (w 0x414279447d8cc6 0x11862b28460891f 0x1e7a249c057014d 0x14641e844f382ba)) (q (w 0x10d62ae843487a3 0x23d2119c2690465 0x1404840bf817e 0xafe36682be8123) (w 0x1b8a290c10f0d39 0x3ec04d45298dd2 0xcdc1e64035806a 0x9c438086fd0e4a))))))))) (q (q (q (q (q (q (q (q (w 0xcde3128c6e81f7 0x16042bf81930719 0x1d3c0d2438d8dfe 0x151604e809a879b) (w 0x18de0d8827d0565 0x87c0ec803b1981 0x25dc04b831b0376 0x14746e68c3b1b5a)) (q (w 0x8bc1678069036a 0x6d63748a56812f 0x1b7a0ddc2cb0949 0x3aa447788f3140a) (w 0x18cc39082a88c9b 0x119440988410cea 0x19961be84a28c67 0xa92064c15f0191))) (q (q (w 0xb343fc42a58ade 0x150e2a188a28ccf 0x29a31ec63d13bd 0x204639467d8b66) (w 0xaa40ca85868daf 0x56400a45878e2a 0x56400946df9e26 0x11ac34346df8dbe)) (q (w 0x17dc46746ef8b56 0x1d3e2fb89088dff 0xf822fbc5f7124d 0x12fc2fb475388d6) (w 0x20c2458ac68ec3 0x14062d685008ecf 0xda23c8c4bd0bed 0x2ac071436984b6)))) (q (q (q (w 0xe4e1c986b48f3f 0x163a2fbc4bb0bed 0x1a3211ec593047a 0x1d3a2c7c36b04aa) (w 0x1d8437f85f7140a 0x17de3578791006e 0xe341b883050045 0x1d7c11887510df2)) (q (w 0x2f546c7836b0eba 0x1c442bf8ce90326 0x2d943b48b210fc6 0x25c440b8819103a) (w 0xc442af816d12ca 0x1ac42e48dbe8047 0x2892118c50b08fe 0x264557457f8b62))) (q (q (w 0x17263188e328133 0x1692346c5b31449 0xc6ec45a58cf6 0x3204175467b8152) (w 0x1bfe2d98a728d63 0x323a7c1091335 0x2cec27f850308a2 0x19042f3474f8e9e)) (q (w 0x1d7e3cc83f08ea3 0x341c0068cbf16b1 0xce408584150a06 0x12dc2458b69191e) (w 0x18944a5476184f2 0xdd23c8c94312a2 0x1f1e2dd8799994e 0x1f6e48386251211))))) (q (q (q (q (w 0x18940f8481f8412 0x16ec3e387db103e 0x1046208894483e3 0x70a0f8c5b103e1) (w 0x1f7433b41c38e86 0xe8431386cd0386 0x189e0f886aa8387 0x156233bcca11569)) (q (w 0xc8c33686e70a5e 0xc440b68e1f06d6 0x20743e287110c46 0x2a0c336c2c11036) (w 0x2a0c7a789328f8f 0x142c31289308fb7 0xb3c31347dd9266 0x23dc46747f78fee))) (q (q (w 0x143ee81f10f8e 0xe8431281c30822 0x7c463547c78fee 0xe8420887c70f22) (w 0x115438544118386 0x13343a188c88f23 0x12ec1a847c79206 0x14c413482308fbb)) (q (w 0x1d0c3ee42318be6 0x1f1e20887c70822 0x6bc29447f79132 0x70c3dd41af8e16) (w 0x7c43fb8c6b0f8e 0x18c11283dc8e17 0x12fc46043dd80ce 0xb2c13e8b888f77)))) (q (q (q (w 0x8c4465410d821a 0x141d084bf119e 0x1eec3858627059e 0x7c40868627059e) (w 0x1abc14e87c70822 0x4363e384110e16 0x248c285866d0fb5 0x281449788c9000a)) (q (w 0x4340e183a10f8e 0x8c4635892c8463 0x70c0f8810d125e 0xd0c1a0800c821b) (w 0x114c20241c385ea 0x4a0f8c5e70bd6 0x8642f4423182b6 0xd0605584a6853b))) (q (q (w 0x128c05789770a21 0x201a208c48d094e 0x141c28d8b1d0c46 0x189e3f888168a23) (w 0x1a72336c3b7042d 0x189c2a8470b842e 0x15dc04684a88c4f 0x70c56582fb0fae)) (q (w 0xc5c13c81f310be 0xd3a3ddc52716fa 0x14d449a42e985d2 0xe8c0908930869f) (w 0x1b42090c34f0a6a 0x1d3a174c6cf05d2 0x198c08585031eaa 0xe8e080869c869f)))))) (q (q (q (q (q (w 0x1f1e00b857703e1 0x12a23f8c9f911fd 0x100c04d47f78156 0x198c09b813301fe) (w 0xe3c35a895881ff 0x201e66286c2871f 0x138240fc4bd0231 0x10ee1d9843b087e)) (q (w 0x198c23e89ad0a05 0x11f60858cde887f 0xb2c28e86f30d4d 0x30ba353c1ed000a) (w 0x323c2dd89110156 0x1a9c2d8800b0916 0xe7c254800500ae 0x146c02b848b10be))) (q (q (w 0x1a9c2d8800b0b76 0x4042018510873f 0x17f4232839f0d32 0x2c488851d12b2) (w 0x15c35385b10b76 0xe7e593800512a6 0x223c4a6835b0045 0x11f2011c95910b2)) (q (w 0x2cc40f98985042e 0x23fc19180230c1e 0x49c05c816d0466 0x273415a82cf11ae) (w 0x19ac47684d10866 0x3814245851912b2 0x7b4002839f125e 0x2e600287b08047)))) (q (q (q (w 0x188c72583850fed 0x281459889111542 0x1fb440b87f103e6 0x381424580570a0e) (w 0x2e428e89590bfa 0x14011895303da 0x12a404e87e4824f 0x49c5b28daf0716)) (q (w 0x17f405c8743128a 0x7b4245851d12b2 0xe7c476802312a6 0x3442011c0050a0e) (w 0x135c3be40b993e2 0x279451088a4824f 0xc1c19583670f06 0x10ca035c06d00d6))) (q (q (w 0x1ae4f8806b195e 0xa34160897306e9 0x220c425892880db 0x27540bc857b0bfa) (w 0x1f424b80a90582 0x7438c87330e2a 0xc1c50a8d7900da 0x45c135830900d6)) (q (w 0x105c3ad832b147e 0x1b64f889711506 0x25cc48d8a8106e9 0x9ac50a830700da) (w 0x15bc3a8406d93e2 0x1c540bc884a8467 0x27644ea897f09f2 0x285418386ab056a))))) (q (q (q (q (w 0x35e4135830900d6 0x28fc08b8971082e 0x27c4541875b0656 0x6ec44888250ee2) (w 0x1b343578bf90712 0x1b42db89f11506 0x129c15a8baa822f 0xc1c2db83098d56)) (q (w 0x2a0c283806d142a 0x27c408b826b0916 0x15740938914822f 0x8cc08b89170016) (w 0x76c03685f70172 0x2a0c2f78d79147e 0x27c413589710656 0x14c07c406d8eb6))) (q (q (w 0x45e65789348173 0x122c25180a50611 0x9ac4a2800b0aba 0x8c50a8a13060e) (w 0xc22052c06d000a 0x2854183826b0916 0x1b405285b10046 0xe3a052c06d03da)) (q (w 0x1b44f883070d5e 0x1144168406d814a 0x58c6bc81db0bd2 0x295432186e30646) (w 0x17f408b41278dda 0x2943ad85ef024e 0x1b44f884430bee 0x2960f185ce80db)))) (q (q (q (w 0x45e443885312d5 0x5fa093c2051af1 0x51c6bc8a3f0172 0x126c050877d01f2) (w 0x1ad4221875b04d6 0x143c4f88315060e 0x1cd43ac867b1bda 0x834383871d0e82)) (q (w 0x1ac3ad826b0626 0x47c2218417003a 0xa444f883070d6a 0x17dc2df8a15060e) (w 0x28613589f10886 0x27c4438d131cc5 0x1ac3be80a1058a 0x105c00e87cf00da))) (q (q (w 0x27c435a811f0886 0x285413583070522 0x1cd41898706813f 0x1ad4221841700d6) (w 0x2a2050c9f1060e 0x20405080b981ae 0x743e7809f0936 0xa444f886b5023e)) (q (w 0x20650a826b060e 0x3e40298147024d 0x9ac54a8ded010e 0x1d6438387410eb6) (w 0x105c035801f0e3a 0x110c10783070d6a 0x135c043c08113e2 0x1d6c6bc8a3f02f2))))))) (q (q (q (q (q (q (w 0x27c418386b50102 0x2864f8830a813f 0x21c001817905b9 0x15ec3a0877d013e) (w 0x1ad410784170e0e 0xc1c13589e10886 0x7c035875b13e2 0x85a035c0a10102)) (q (w 0x17dc58340818806 0x4041cc865c810f 0x2866ce8100813f 0x1fda06bc05d00a1) (w 0x12fc452411f8ae6 0x22dc5028caa824f 0x49c44988a518fe 0x51e13c8282824f))) (q (q (w 0x5fe2cf8791035d 0xee41ce84050ffd 0x43c2548aeb076e 0x12ec72f809d118a) (w 0x230446a850b107e 0x5fc00288c91196 0x15fc2cf85a10356 0x6be2d886530ade)) (q (w 0xe4c10b83250c99 0x240c29083b70622 0x6ac2cf84cd1cbe 0x5b415e85b10b42) (w 0x194c2b7850b097e 0x15bc2bf876d035e 0x248a0f6c1af0ca6 0x140f68205897e)))) (q (q (q (w 0x5fc0d78657035e 0x1d0c2d8856f0ca6 0x6be1328b1482ff 0x18c03281c30f39) (w 0x3f41fc805083db 0x3f60fd81f3020a 0x21b2106c27304e9 0x12f444385bb0976)) (q (w 0x2924198829e841f 0x2194447802f005a 0x1a4c25f88611a02 0x83c01680310966) (w 0x8ce002888f0a72 0x9966808a4d10c9 0x994139c4bf10c1 0x83c1198a47104a))) (q (q (w 0x83e6308005111e 0xc429882510965 0x21e423f802f005a 0x9ca107c875041e) (w 0x21b42d788751a02 0x8ce107887d195a 0x1ba443c8a4b1115 0x29344474251800a)) (q (w 0x1dc44128c1304a2 0x219413482b70536 0x21f4017802d0466 0x32b44368875041e) (w 0x340443242339022 0x12fc34988610536 0xb401885390966 0x25f42d78875005e))))) (q (q (q (q (w 0x1fe415a82330f5e 0x32b4436820f10fa 0x11fc29884b2805f 0xbc447800510f2) (w 0x1ebc43a802d0062 0x912016cc7d0466 0x1082017c5b30ade 0x23ea018c5ed08a2)) (q (w 0x324155420f863e 0x12ec3d540c9855e 0x9165708ad48467 0x41c0fa4251904a) (w 0x996093896c820f 0x9ce016812714f5 0x1c5a13ac1270e29 0x49c38c4283824e))) (q (q (w 0xfe093803e8537 0x1c1a14fc1270e39 0x49c02a42af824e 0x49c3844055805a) (w 0xb439042bd805a 0x49c39242c5824e 0x49c4b442dd805a 0xb437c4309805a)) (q (w 0xc5601687008617 0xc7e093802d184d 0x1c121adc02d0df9 0x49c6044367805a) (w 0xb45f7438f805a 0x10ce0938b7e873f 0x110e093802d1871 0x2ff223ec02d1869)))) (q (q (q (w 0x300a24dc02d024e 0x260227cc02d024e 0x1e9a287c02d024e 0x204a288c02d024e) (w 0x12622bdc02d024e 0x49c00c4499805a 0xb409382a28033 0xb4093800e8547)) (q (w 0x476093811c801f 0xe32154c1270551 0x18ca1c6c127005a 0x8ea2bfc02d024e) (w 0x3ea11dc127005a 0x60a07dc02d024e 0x17220c1c02d024e 0x161a2d7c02d024e))) (q (q (w 0x49c08b4587824e 0xb6016820c822f 0x3e422800f1259 0x9d2093c2c504e9) (w 0xc3c471420d8616 0x2b6c2198a2a8b93 0x18ce245874e8b9f 0x139423e850d0535)) (q (w 0x1449b465789d2 0x19ee4958ed50a62 0x140a353c20f0fe5 0xd6a331c6630216) (w 0x18040c9803f01de 0x366a01fc7970f26 0x12ac68a83f70a82 0x122c70281ff1906)))))) (q (q (q (q (q (w 0x142077c01700c6 0x337c1fd8d6101fe 0x255207fc10905ee 0x197c4a446f9952a) (w 0x165408481768cbf 0x85c03280e702c6 0x3fc64140e78916 0x122c0b181610b2a)) (q (w 0x3a07fc0e7042e 0x1b4c0bbc02b149a 0x3d2435a881113ca 0x2cc404d809d0156) (w 0xc8c283848b0f7e 0x7b417f834302be 0x85c66f80e703e6 0x29e428e8d31000a))) (q (q (w 0x41a2cac10901fe 0x177405580a70d12 0x2cc434e809b0ade 0x1040af848b0a0a) (w 0x39c0f981ed043e 0x337c00285950de2 0x29e428e82171a62 0x128a053c10901fe)) (q (w 0x1f9c4cf40e7887e 0x255c33d8955006e 0x39dc2838d8c81ff 0x41e41189f11506) (w 0x39dc34c83b717b9 0x1b3c0598ae70c46 0x3fc60e81070b8a 0xcc404e82a2820f)))) (q (q (q (w 0x1da44ec85c50952 0x141c4ed8a83102e 0x30f40158a790a0a 0x122c13381070a5e) (w 0x216c053810900ca 0x21c60e4107800a 0x203c0b18a790a0e 0x18c42d80ff020e)) (q (w 0x1405380170212 0x3fe1a1880e810f 0x424031808704f2 0x3452043c0a7002e) (w 0x38140f982c7044e 0x2dbc20185751906 0x21c083c0a70916 0x13ae2758f48810f))) (q (q (w 0x143df80070165 0x12a404e81770b2b 0x20444f287bf0916 0x2da427580051506) (w 0x141428389db070e 0x29c032848b14f2 0x4240838087000a 0x141c54184ea82ef)) (q (w 0x165441189f101ce 0x21c0bb852f0ad2 0x5c084848b000a 0x1b2a043c107014e) (w 0x6cc07785410c2e 0x29e421f83f70ad2 0x21c28e80691906 0x29c00b81090916))))) (q (q (q (q (w 0x3fc0064087820e 0x43432f40a784f2 0x1fbc2aa866e81cf 0x5a42bd40ef904e) (w 0x41e057813881ff 0x13ba09cc1a90e45 0x2b9468b41778696 0x2b0c49b41b39b06)) (q (w 0x2ba21a5c52f0a6a 0xfde2928615073a 0x1b9221fc57112dd 0xd66112800d06b2) (w 0x2df2129c2531251 0x25da275c6cb0452 0xfba277c6bd1d62 0x43c255404f809e))) (q (q (w 0xf661ec8b9c87df 0x8ea194c3290475 0x359c4064555864e 0xf44374851906b2) (w 0x16562f8868e87a3 0x116a14ec29d1bd5 0x17760bb86db0dba 0xb72064c27b0191)) (q (w 0x77411d46158f2a 0x1d2c0d141e183c2 0x18c112465f85ba 0x93c10b468f80ce) (w 0x6660fe81988db7 0x232c1678cb10e05 0xb245e14205840a 0x2ac09c86ca8dbb)))) (q (q (q (w 0xe741cc8a1100a2 0x30ec6e6822f0dea 0xec164851d0112 0x13fc68382248113) (w 0x2bc36e812502de 0x55c07241258a3e 0x4e65f8825f044a 0x389449682c30545)) (q (w 0x38c044832b013a 0x211404380c511e6 0x4e4002892f12b6 0x2084164803b0cfa) (w 0x4940b884cb0d3e 0x132c4ad88210232 0x27c15540898d3e 0x75c12e82431c0a))) (q (q (w 0x11a41f1422f835a 0x8740eb42a3873a 0x35f43cf41d583aa 0x29ac1cc81d50352) (w 0xec16482a300a2 0x3406283ce843b 0x19f4117821d0112 0xb244ad8119024a)) (q (w 0x1a7c41084cb0076 0xb0c01283de8113 0x66c0d480ab0732 0x18dc32380e3124a) (w 0xb244ad8f61018a 0x1a7c41084cb0076 0x109404f8f2a804b 0x1440a9839d07c6)))))))) (q (q (q (q (q (q (w 0x6b40eb81d50486 0xec164821d001a 0x1b740988474813f 0x2084265895b015e) (w 0x9404f41258d3e 0x1a7c4ad88210996 0xb240a94025824a 0xb0c6aa8926813f)) (q (w 0x73c10a82210f8e 0x27c05581a9032e 0xe2c1ce839900a2 0x208401d82c912b6) (w 0x24a409280890d3e 0x27e26580250b72 0x3cac479832312cd 0x73c391822103de))) (q (q (w 0xb2413d81a9032e 0x19d42f4885482a7 0x214422e8447089a 0x974110800d076a) (w 0xf4c006419784aa 0x1b241ed83b51bd2 0x17c449381ad8aea 0x1e3a0e7c9290bde)) (q (w 0x31bc62186710306 0x6b20ebc6251062 0x10d40eb89270c26 0xdb40e78daf02f6) (w 0x14945be81531afa 0x1544004892d0946 0x1fbc4ce87110c02 0x28543ad87790fbe)))) (q (q (q (w 0x202c36f8a1313e2 0x2ca41e788031012 0x21141e281710586 0x24a4491803b0232) (w 0x256c41084c7013a 0x249409280890d3e 0x132c01285b90b66 0x256c08c84a9013e)) (q (w 0xeca044c09f0d3e 0x282431786310c2a 0x2ac1b682c3168a 0x191c071819b0352) (w 0x22409d8f61018a 0x16e42d98929124a 0x256c164803b004a 0x132c1e2869f1042))) (q (q (w 0x22600a808c804b 0x7cc49385f1066d 0x564072409f83b6 0x3d8417c40e382a2) (w 0x8a40e6819701c6 0x249401d8427013e 0xc04479409f8b66 0x24a434e809f042e)) (q (w 0x15ac0eb409f85fe 0x184c6d78435124e 0x24b45be809f0bde 0x249449180290aa2) (w 0x6440ca85b30cfa 0x1fbc4ce8009051e 0x27c450a87790fbe 0x268440188091426))))) (q (q (q (q (w 0xf1434f89290d42 0x237c13482bb108a 0x464254809d0946 0x185c559409f8b72) (w 0xc44021892d125e 0xa3c0c881d30336 0x200417f8a1512fa 0x9a435089a11006)) (q (w 0x10e131803b0576 0x29ac212805102e6 0x128c419809f07c6 0x464254809d0076) (w 0x47c577409f91be 0xec6738a6b0706 0x15ac21a81d681cb 0x21144938e5d0be2))) (q (q (w 0x1f7c3bc8a131252 0x217c2bb87f6824b 0x8440048029024a 0x284c50a87ef133a) (w 0x248c35088031012 0x16cc33e8929124a 0x27c34c80e50b72 0xf1434f84a9013a)) (q (w 0x237c13482bb0232 0xa6c23e877c813f 0x36bc00485ff061e 0x200c5098a150422) (w 0x300449186a11342 0x16cc33e8929124a 0x9a4422869f0b72 0x161a004c38b0576)))) (q (q (q (w 0x3a0418780b50886 0x24b436585270942 0x36bc2f785ff0bfa 0x200417f8a1312fa) (w 0x10c435089a11006 0x2114494841300ca 0x1624004803b0716 0x24b2072c2690576)) (q (w 0x2bc23a85270042 0x3940218051024b 0x9a415d8009073a 0x14007892e8087) (w 0xee43a9400f809e 0x23cc18084f081cb 0x24bc09e82170322 0x19242cc859d0d3a))) (q (q (w 0x1a7c34583e10c46 0x169209ec8df0576 0x24bc0d986c50336 0x54e13482ff1566) (w 0x360c49786eb13ed 0x54c146876513ca 0x3a54491813d0796 0xe6408c800f0c2e)) (q (w 0x10c49280090076 0xaec092805104c6 0x3e1ce88df04d2 0x307c0d585730071) (w 0x98c00784a70156 0xe7408c812500a2 0xaec004803b0732 0x237c021892504d2)))))) (q (q (q (q (q (w 0xc1c76e88f2801f 0x44055892d0356 0x4f62b782ff094e 0x24b44798e950ff9) (w 0x24c11080210602 0x1dfc68b892e8043 0x2d474080df02ae 0x66c14b8d8b0646)) (q (w 0x64409e84a10042 0x284c50a897d0d22 0x200c40080510ade 0x1a8409289a1124e) (w 0x249400789291aaa 0xaec08c80090086 0xe741c588df04d2 0x337a004c03b0732))) (q (q (w 0x2a1c007c8f3042e 0x59c0b8815502a2 0xc8c00740218096 0x2d47208a8d152e) (w 0x25f43888021011e 0xaec35088011016 0x1b9a007c39911be 0x394191864904be)) (q (w 0x2d844948b5f125e 0x24b404780b50df6 0x3c0288b7d0262 0xec1ce88df0576) (w 0x129c010c5b30a0e 0x1ce416e40438232 0x2edc220814b0182 0x164c5a282971b16)))) (q (q (q (w 0x25f4404899d04d2 0x39615d86a11002 0x98c5be8b051259 0x141c072819b0126) (w 0x64400484750512 0x1a844018a130b06 0x34402189251802 0x16e41c588df0576)) (q (w 0x2604e80088087 0x17f4496800f16f9 0x11d401089251b5e 0x1a844018a130716) (w 0xaec00480431252 0x15442a5400991be 0x3e496892903ea 0x132c0128009013d))) (q (q (w 0x1a7c41084c712b6 0x4c45e14009897a 0xcac6b84021815e 0x10e08784a6804b) (w 0xf8a049c3c310ad 0x129a04fc5b908da 0x4440f740e58d2e 0x14945be851d0a82)) (q (w 0x4962938a108223 0x18ca09ec465120d 0x440818cf90102 0x240a040c48b0a3a) (w 0x249c2f984f70b76 0xd64327865904a6 0x1b9437083490c46 0x1410285310a5e))))) (w 0x297 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089179),(3,136904903024859),(4,121),(5,136904634491092),(6,13825851550),(7,1711506412973899862),(8,1139539913106489500),(9,981874339568910491),(10,981891931754954907),(12,23576045938027306682605586),(13,2040020),(16,8154420257813519638681),(17,136904030511230),(18,4685914397519326437426),(19,1400997),(20,1612350795918270511),(21,12214591542),(22,1787965339641208836),(23,129208120058014),(24,71939757254721205347827882),(25,1053952271551668296),(26,519993456154421085755086708884),(27,1135043461243666541),(28,70126036267705661419446408),(30,13423018121),(31,59157278440174732516448795035282137092),(32,15906611389),(33,120960574570644),(34,12215058489),(35,1720444883825385534),(36,1711436583985127484),(39,138553297944749),(40,13691617436),(42,222656339492894),(43,136905305702619),(44,210015244574799),(45,572008833749540889),(46,873801142919995547),(47,8744747599968431603867),(48,139651869827254),(52,139104932937947),(53,27985420347),(54,229264885522491),(55,1121499123834732694),(56,1153061706232447158),(57,10805805208),(58,89620667891861),(59,563012082405703748),(60,13020446739),(64,9335110967620284154043),(65,136903896236219),(66,1657386792662163501),(67,120410818961567),(68,8043510086148887371925),(69,106663500767381),(70,106663500800149),(71,905311496300576916),(72,633902378470248627224138178743),(73,569516801045942794356994359432),(74,124257028997271),(75,9335174018015067324569),(76,8634112161074939969691),(77,63475763668198435427893396),(79,1085480223628624008),(80,589330490434385281800417427618),(81,1148518522038804630),(82,109411771653782902739001379),(83,70729761348287922366070938),(84,10182981046451145187346),(85,959373384130699413),(86,959373384130732181),(88,1062978719441445059),(89,14094366441082954178654),(92,10182981062394332225554),(95,11806952137355204690022),(96,10256777031044749778965),(97,8892371081706903888050),(99,1153061708313125023),(100,828762947891519640),(101,107214598766743),(102,100066162573463),(103,107214598815895),(105,8892375589154754781337),(107,7527145383217088184475),(108,1121522764542165079),(109,628946083992472056265190506590),(110,16711999671),(113,828749753013706888),(114,124809335447700),(115,1080992561953177711),(117,11806600823042721931319),(119,1724940787072729181),(125,427412432859333708665878816354712972050436),(126,8670884048183659585691),(127,34155032438489284805361668),(128,13020618931),(130,873801142920011931),(131,66498779238544706291056793),(133,986394983572717723),(134,136905305702511),(135,14295916706),(136,76472712510875411835805852),(139,614054530138126393590352691218),(140,117112149319766),(141,113263322398919),(142,6247190154822971267680319211503620),(143,69823841863936481481474201),(144,76776087785532471244742751),(145,1139532216055341243),(146,1139543212782493909),(147,23576857594774246886965252),(149,1153061708514123951),(156,8560293663431403446408),(158,1035937873042128977),(159,11437233557518980227103),(160,1630372891680661578),(161,999920078253842627),(162,111230030895653536008077418),(163,1121525515335196855),(165,77380661416338271922790495),(166,1153061707843354811),(167,124825059142337090847719446),(185,131955422773452),(187,140201558532279),(189,1914091971288031279),(190,1603350193397997645),(191,140204444573927),(193,3858471301544345691677519588121253200085139460),(195,1153061707239088311),(197,8080547705979137286298),(204,136904701304984),(206,1612350795918204963),(209,1324087980348203042),(210,1324114368627269666),(211,140203504623791),(215,72544109249848856017960997),(217,4685882853078333800486),(218,140204713123993),(221,139654890201271),(222,1153060608600088763),(225,7600905337914900496554),(226,119695462562491609781731360),(227,1049443179064344726),(228,936859236566507685),(229,231453774987319),(232,623994324130717185556929380549),(234,1044936280230903944),(235,151404599881235030769198111991806663833254538265028754042201063428),(240,264946674236744958718098243588),(243,60450903175713274703863862),(244,631420149132809441467375648930),(245,9335138000213634621628),(246,9371792768990681841823),(248,71335294344911141041881258),(250,1144052859925217366),(251,108208011521562439939194918),(254,136904701534391),(258,16711893082),(259,1148521271623344298),(260,15435874377),(261,1657386792661942317),(262,22972025741072761161400324),(263,1116994974384062515),(265,128452353101016640017219620),(267,13020651699),(270,70125556782979528468431001),(274,14966964382),(280,981889733067243675),(281,9298240003517442941015),(285,264946674236686412472698241028),(286,1612345298024710191),(287,210015244501039),(288,8892402629447102455981),(290,1896075923175432265),(294,136905305038960),(295,909835989534924979),(296,1724939137335353417),(297,16107044959),(301,1369155862660497452),(303,14966964375),(304,4685936915517463314482),(306,255039224581488759049782706180),(313,7017978670445036409790575547867140),(314,1747438439814627332),(318,127007083389107),(320,16040845470),(321,1769956437951479812),(333,1783467236833591300),(334,71939794188730202729193658),(335,1823999633479925764),(336,1148520721666203814),(338,8671010166568029536439),(339,140754200436889),(340,1747458785141817348),(343,1805985234970443780),(348,1724912746170343449),(350,224855362748446),(351,6863008534123541938262),(354,213860246470686),(355,8707921672961711890605),(360,1148554810352058526),(364,11584929111147557642266),(366,217708537167902),(370,628931273101677823104461815962),(372,1720494916637810798),(373,9298014799895098245269),(386,1387141124581466137),(388,215509513912350),(389,1751936541212688388),(390,11807303349947962114093),(393,25502392365),(394,1787965338231652356),(398,1711436585126035515),(399,571692156758394553084842900243493201264644),(404,2170443155347562347837641692774404),(412,8670969634721742938274),(413,11437553315291949621270),(414,93696436745360302324047897),(415,122106156644342787438133278),(416,8117526774614573990041),(421,626472621138477368489003647071),(422,4612095878432830185497),(423,626468692387858565978746405026),(424,109961364037704),(425,1121500773102272662),(426,9445818463006825767088),(428,140754602803358),(429,1769950939722170372),(432,10201251913),(435,1823994135250616324),(436,792373507637284014229966651424),(441,139650460467263),(442,136905304703000),(444,6789226074624954228872),(450,1071985917353828522),(452,138553095594070),(454,118790096345330748506652676),(455,421968579764885573702909716409178833223698),(457,4612100383681993441312),(458,1058448727709327517),(459,11953868503918762827842),(463,34155142983842989261160452),(464,16712073328),(465,124258908389559),(466,208922041360491),(468,4685936919366223913033),(478,113263121064130),(479,126457260597442),(480,8191340774156578160792),(483,4686036005155095937084),(486,1819510327638024226),(487,905324141154082966),(488,9408979025202499076302),(489,1062978719843958959),(491,128653061865559),(492,314470926191660846905205416009),(494,140203236221103),(503,990909029164531860),(505,1148547663124029642),(507,9335137985918976737481),(510,12215058486),(511,932356736383549611),(515,563009331076202532),(520,76473229051248967887052953),(522,1058448729051619482),(524,126034501605920164077453380),(528,71939757254718455763452074),(537,255041944849009797557095907332),(538,13578415989046484197455),(539,1657386792527847503),(540,210015244394575),(541,7018520887577743580537522093613122),(543,8523341629039725543619),(546,126941269766614630185648198),(548,14966964415),(556,140754200354969),(560,13355929156956256428111),(563,12396716465226540220488),(567,114912791199944),(568,131955422757064),(569,8707921670763829485747),(572,11438125340071033815102),(574,1787979085415464964),(580,16711901396),(583,8633950029289935356063),(584,1058467972921188506),(585,1080992569067618523),(586,119860996235427),(588,51176981723552188949443642598399033348),(589,57491017589530227767376192838092308498),(590,28253503523),(594,139654890201272),(599,486442641329258546),(600,25502392397),(603,129207314702514),(604,13356523699727302836298),(608,109963377836086),(615,563010433473806374),(627,1148557009375371451),(629,76473265913198172744007844),(630,9335124487216131694765),(631,77682819030223540106969241),(633,9408920470160737034395),(634,33249260510084283572494386),(635,4612194985665668800585),(636,1751970081485447198),(637,76170481078504048477839508),(640,1085498367583764663),(647,225328059175747842285173432324),(648,7951576108272503065370377547481134),(652,16980582641),(656,124259109585058),(657,4685981960860928131134),(660,1148557009912447166),(662,126457260212326),(672,139101912670395),(673,210015244476447),(674,63475763668198435427893269),(675,8892389116999288594608),(676,17047478490),(678,1085496718383702182),(679,8892402627248079364297),(680,208915598811227),(681,16913113277),(682,2170443155347562347836541241622532),(691,1612349146651091011),(692,8634080632029593223327),(701,34155032438489284604035076),(703,7464241205068825641104891594375172),(711,6491004971315210995288227581460512),(714,108207494967673680248553581),(715,9445872497405590020283),(727,1765473183786131486),(734,128653061865505),(738,17047683198),(740,175926021652509),(743,7261375016048990631702390764617732),(745,14462751801482010001480),(746,8744815164409612288203),(750,77682892686577302802784439),(762,1134990677303566423),(763,15704498285),(768,195720653889581),(769,132507192058014),(770,1657393389933281325),(780,132506923622583),(781,1071985916682657955),(783,138554371817629),(784,138554573168797),(787,563012082741239844),(795,1040442027593359510),(798,13208440770560141156425),(802,132507192090782),(803,855784545655709849),(806,16711630906),(811,7017946483096730252800011519868932),(813,140203773485214),(814,120960574849203),(815,2877935295169953021982),(816,1144046262788374758),(817,8117553791814291906722),(818,990909030104391875),(819,1121523314298642585),(822,1040442028197372083),(827,69825095753753),(829,16643981407),(834,72846562326909968631308424),(838,1071983720075436215),(839,1826991),(842,237501088940082),(849,37782916783066031587999818),(851,124830741298040616528920658),(856,9298014799895098228885),(860,20771418766623103065175181218470658098),(861,1058449279075770522),(875,10182981076688318988309),(876,1121522765885300893),(877,909835989534859443),(879,119857237680279),(887,77380144857966264375173321),(892,14020660539472852377660),(895,8523301086746266435720),(901,124258908389563),(902,140754200199368),(903,3481957),(904,3547457),(905,13423018056),(909,233103042428978),(911,231453774987314),(915,140201558532283),(916,235302065684530),(917,8781708649257691013290),(918,3514715),(920,3219733),(925,990909030104277149),(926,117112082538654),(927,3219739),(929,16711999641),(930,3383643),(931,3186983),(934,3285287),(939,13423263798),(941,3416379),(943,11990861072357764194370),(944,8670960626972329730231),(947,616564869915907603014637543578),(948,3449141),(952,3449143),(953,2941239),(954,1144046262788341919),(955,3383611),(956,3416411),(958,229254751731762),(959,1148547113099706558),(960,1387141674337493012),(964,1724912746170351648),(965,3219787),(967,1459212463790161989),(972,136905305423984),(973,17181909193),(976,64383048355752359163535496),(977,13422477397),(981,9298240003517442941000),(982,3449173),(985,139652607492179),(986,138555176460412),(987,115762838568873246023598187),(989,5132034008454961661890280507793591),(991,17047691390),(992,4685968442364458041376),(994,3514721),(995,8707921668563799457955),(996,2892097),(997,995412629731778708),(998,572011035054719031),(1000,1062978719843999914),(1001,1148547113099509926),(1003,1062978718837366954),(1004,139652272644191),(1005,1711496515891994737),(1006,13423018071),(1007,3416427),(1008,29621708125842119395303462),(1009,3481963),(1010,563009333223677972),(1011,1144050657008746559),(1015,3481969),(1017,227055728476210),(1018,16107372656),(1019,7859258839087176761497),(1020,136904701452472),(1021,74962293052074129307779236),(1026,1071983720075436230),(1027,1153060608600146107),(1030,140754603065503),(1031,70729171052474814881349786),(1034,4612172440176251256852),(1039,14295916665),(1040,2031768),(1046,76171182144862936817508547),(1047,13423018070),(1048,13355951675504417628234),(1049,117112082825373),(1051,1062978718233223331),(1052,1441184869865873447),(1053,9298140914980463673540),(1055,68725651202068),(1057,227057674674231),(1059,981901275522916436),(1060,3615931166055868063782),(1062,235302065684539),(1063,1153061708111863994),(1069,16644489273),(1070,139104932667518),(1071,129206912049330),(1073,9372081028507381202968),(1075,1720444882952609847),(1077,1153061708514549950),(1079,195720318378052),(1081,126457259802711),(1083,1720477324451766366),(1096,210015244501051),(1098,169328817659940),(1099,169333179736100),(1101,127007687401635),(1107,25636626463),(1114,1116993324109987942),(1116,4686036005154961473596),(1119,10403119255),(1144,563012082740985903),(1147,16712007833),(1152,14228717720),(1167,210564866203708),(1197,2031828),(1201,1071986469458452675),(1208,25502392428),(1209,25502392433),(1211,139104127639708),(1212,34156213174254881469030473),(1213,195724143591522),(1214,3383607),(1215,1387168615258095672),(1217,1139543212782231701),(1218,1062978719374139562),(1222,495455339551440964),(1223,1139541013624758459),(1224,107212853936277),(1225,129208120131762),(1231,572025879401316414),(1233,14094370921041806483550),(1234,1148557009375576286),(1235,1148557009375445199),(1238,128657827389637),(1241,1148554810352320734),(1243,3383659),(1247,1085496718316355754),(1248,1121523315976487078),(1249,136904701427875),(1250,1630365194897940522),(1251,1071985917487964323),(1253,1342104578082299938),(1255,76170997623371307947630762),(1256,172627285237786),(1257,3383655),(1259,4685954936513512489010),(1260,169328549183493),(1261,128656686538949),(1262,23891599365),(1264,208915598630972),(1266,3383679),(1272,3416445),(1273,1153061708514517182),(1276,208915598639163),(1277,1148520721666203811),(1278,1860115304400543806),(1280,169883070087230),(1281,1603350194404778020),(1282,16711753881),(1286,3449209),(1287,990909030104408265),(1288,139104396091548),(1289,3416421),(1290,3416373),(1291,15436677222),(1293,140204444623079),(1296,210015244443710),(1297,1148521271623344282),(1298,1071984270166999223),(1300,196819494158374),(1301,196819964190790),(1302,1612358493171146822),(1305,1720444883556876367),(1307,983045),(1309,71939794188723605458084010),(1310,1558296054712688666),(1314,15705358435),(1315,3449175),(1316,210015244501047),(1317,25502392411),(1319,16711753912),(1322,1148554810352296158),(1323,17181909145),(1325,572025879401291831),(1326,1071985919501590726),(1327,8670992119180412764308),(1328,17181909223),(1330,1720444882482847799),(1332,9408924972110828871846),(1334,9445872496305608679618),(1338,1117025214779031651),(1339,1153060609002741948),(1340,999920078253891738),(1343,1657386792662171695),(1345,25502392412),(1347,175925820317728),(1348,8670969634171584471212),(1349,14315177848892333588552),(1350,170428463505430),(1351,881511234947517659560595226660),(1356,138554371448988),(1359,1657386792527667248),(1360,1657386792662171721),(1361,1396148323836420118),(1363,572015983460925502),(1365,136901748514991),(1366,60152780015004877472015828802689917026),(1368,1148557009375559900),(1369,1148557009375559868),(1370,210015244476475),(1374,139104059367485),(1376,140754602934383),(1383,1153060609002922204),(1385,936859236566245447),(1386,1612349146651091017),(1388,172627486793754),(1389,1612349146650828835),(1392,3449191),(1397,140204444623049),(1399,126459072594119),(1400,72241988714110318246510746),(1401,102266259726501),(1404,12765845008632473411666),(1405,102266125508775),(1406,1612350796187099206),(1407,119860593516741),(1408,1715923141249335328),(1412,1121484278414360724),(1413,4686036005156035477596),(1415,25703719004),(1416,12483739699),(1420,4685981960860659859529),(1421,1585318752055590937),(1424,1896074820777869348),(1425,17181909233),(1429,1396163717401862169),(1432,129206710657187),(1436,210015244632123),(1437,846779546229661850),(1439,16712081561),(1445,8892375579808905945224),(1447,17114800369),(1448,1148557009375518942),(1449,1630365194897940554),(1451,7010605019007691284634),(1453,1657393389933281360),(1458,3449189),(1460,124258908332215),(1465,1396148323836420134),(1469,13758865594),(1470,139103053717676),(1474,131957302050973),(1475,1040435979809480854),(1476,1040435979876753586),(1479,196819964190758),(1482,855786745484230699),(1483,1058450378654703779),(1484,8670825501939333439642),(1485,1720444883825385566),(1488,4686036004055584063548),(1489,208915598770267),(1491,855787295844130979),(1494,1049465720596390082),(1497,11363757330148186365977),(1500,25502392349),(1501,1067481766225600674),(1502,9335110951675620638893),(1503,132507057873052),(1506,195720317820963),(1507,927846539149631651),(1508,8855473066866287550488),(1514,175926021685273),(1515,1040435980078088375),(1517,8338932739496235008195),(1518,8892402627248079315142),(1519,71939757146614470708412578),(1520,120960574455877),(1521,8892402629447102578844),(1522,8892402629444485013660),(1526,16711753911),(1529,1117012562744901725),(1531,11437260581316170539046),(1532,17047437407),(1533,14630772831),(1535,1040432681274720406),(1536,15435849814),(1538,14630469717),(1541,1135039062928777302),(1544,229254751731771),(1545,140754200355017),(1547,140754199961753),(1549,228706942173243),(1553,572004985593102361),(1554,995399983804268701),(1558,126038375953610293308178468),(1560,1121509569463771294),(1563,69826370822170),(1568,13355938164155175510058),(1569,202317723713613),(1571,1387155418232799261),(1574,175925820325919),(1576,15704285270),(1577,1148548761762881719),(1578,136355146301539),(1583,4169446102448839639090),(1586,9150639029325103300719),(1589,140204713124072),(1590,1769964133459124247),(1592,76171071248199321818316956),(1595,14027415752),(1597,8117526774614708166811),(1600,10403119253),(1603,15385007945872021471258),(1604,12765570287405265018909),(1607,129206710624419),(1608,175926021677081),(1609,175930383753241),(1610,136347495653459),(1615,8855482102657811251336),(1617,231454110531634),(1635,1878059875398467634),(1637,227056332455986),(1638,1715933587817988176),(1641,572019282264440900),(1643,13624737991),(1644,11806425148020893351983),(1645,1044962122311262411),(1647,855786745484386458),(1650,563009331009085466),(1657,1896069325300359218),(1662,29621708112329671178600470),(1664,136904768413849),(1667,990912328840634522),(1669,563003835195998267),(1675,11437553313642615029798),(1678,229256563884123),(1679,1720444884026613847),(1681,7748737179928536990979777603788882),(1684,131954214576300),(1687,170430141227039),(1688,999919528095088794),(1691,1144045709810909342),(1693,1148557009375445182),(1697,1148557009375576254),(1698,1153061708111863998),(1699,124808261599429),(1700,1121523313560477879),(1701,9445818463005819003055),(1705,122609707712663),(1707,23891640325),(1711,3137883),(1712,1058450378587398298),(1717,8560325192478562525320),(1720,4685914397519326462002),(1721,242662544862056434120058617881),(1726,873798943896707223),(1727,1387177408465395732),(1729,210015244476471),(1733,1396146674501730326),(1734,990909030104375491),(1735,96725281694003296756662304),(1736,104465954168995),(1738,8781713157805590405283),(1741,138551150084245),(1744,563003835665760306),(1746,16107839691),(1751,195720318345284),(1759,4612172461069388365874),(1762,572025878461775931),(1765,887277853652828252),(1767,38387453497865138430525490),(1770,4686036004055584309303),(1773,9150512907099087233144),(1776,792373507637284016428989906976),(1778,107212988154007),(1780,119860459299015),(1785,4685968447312394436646),(1786,1720444883825385559),(1788,9335124487216131555484),(1790,13208440770560141221967),(1791,1067477920552427668),(1793,140754602672223),(1794,121510733455532),(1795,9335137999664885350570),(1796,8781695141206715383966),(1801,9408879925118163730598),(1802,563010433741979690),(1804,1720444883556876335),(1805,1148557009375428795),(1818,15495544278082228994074),(1819,68311909709049317496742046),(1821,5213205737435330040287445438906521),(1824,12215083159),(1825,842270998262964375),(1827,9335110958272690364570),(1829,1071985918628880557),(1837,1139540462862434491),(1839,1736856),(1842,113812272791734),(1845,100065759371318),(1847,126452360855647),(1848,628946084214071732561583390922),(1851,2031816),(1854,1720507014486941758),(1867,1062978719843868847),(1869,138554573144173),(1871,1148531167496462499),(1890,94909827262544455701856282),(1893,594283158134536328401124917446),(1900,9372081032906099441784),(1904,752167665607172152),(1906,8191340772507579359426),(1913,71032730672951778725888163),(1917,122608030015637),(1924,113811936993429),(1929,106663500800151),(1934,14094393464882962882654),(1939,900822188578897983),(1943,927842140230459543),(1950,1736904),(1956,16912679036),(1967,1040455773703495846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2314682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f40a8cccd0639 0x16ec48184651582 0x142c298852f04a6 0x52c3268005040a) (w 0x16c40fa414b8b6e 0x16dc3df85390d5e 0x14102414b8296 0x54e29c85310f7e)) (q (w 0x52c3524171924e 0x65e1b383cc8297 0x15120d6c1531249 0xac546883f016a) (w 0xc8c40b84150ee2 0x100466f8a83001a 0x11cc2f4810b0a0e 0x183c0f98e4b0672))) (q (q (w 0x14bc54486451662 0x11a0e7c48b010e 0x11e29786350f6e 0x20c0e781710916) (w 0xcc40a586af0de6 0x74e00287bf0056 0x74c0f7c0071cdd 0x1bcc3df8083039e)) (q (w 0x74e0a586af000a 0x141469884470d09 0x20441d242118916 0x42c4fe8143042b) (w 0x2ffc15681890646 0xf410888bf00de 0xb2c47b8bed1862 0x143df852f0b6e)))) (q (q (q (w 0x2da413c8171010e 0x73c0e980830916 0x1abc00286f30106 0x114c3b341438296) (w 0x21c45f8de50a0a 0x852108c0830916 0x114c19184fd13fa 0x8441658c31055a)) (q (w 0x50c33c86031a02 0x73c0b881d304f2 0x14bc04180870916 0x1efc0a586af0de6) (w 0x11c3df4143800a 0x143df81ef000a 0x30da023c48b02e2 0x100c0748bdf0c46))) (q (q (w 0x14bc34e83a30922 0x323c32680050f7e 0x1a1463b85e8839f 0x1b440ec862315e6) (w 0xf04411860f04c6 0x193400287bf00da 0x3b942db88f7007a 0x2d2c02381cf0aea)) (q (w 0x122c47b8bed007a 0x50c326832b0a5e 0x1437985b70f7e 0x11e165814b0d5e) (w 0x11c0058619000d 0x140a586af0de6 0x1e140a980ea808f 0x50c32688f700da))))) (q (q (q (q (w 0x1bcc2db80470056 0x11e0a586af000a 0x814269855f0d71 0x11c5fc86ed021a) (w 0x9a45a981710296 0xc443ed88190fc6 0x1bb408683a10be6 0x374015817f02e2)) (q (w 0xae0a5804717f2 0x1fca075c32305ad 0x50e1b7835b04de 0x72c0d6865f0b25) (w 0xb74184847d0286 0x277421b81930a6e 0x2b843f78daf1406 0x206440888f116ca))) (q (q (w 0x17f44b98311102e 0x2fe4376855d0742 0x6b402382050296 0x4a436f402b8056) (w 0x50e1a2861a808f 0x2b6c21a808503ad 0x1f8c0bd836f0e5a 0x1ca425787d50fd6)) (q (w 0x15743be871b18be 0x5c620285e88297 0x2a2a0d6c7b51e91 0x320e7c439058a) (w 0x42c2f484150802 0x4320e9cbbf03e6 0xbda0ecc62314ba 0x77410641ef820a)))) (q (q (q (w 0x397a108c3ed07d2 0x210c4644215892e 0x2a0c2648e6b1022 0x88650287bf0a26) (w 0x236a114c513161d 0x8a43df84c51b06 0x3e439f8308845f 0xdcc51087a281f3)) (q (w 0x8a41178c050106 0x20e11087bf092e 0x88603e811501ed 0x103c1378ccb07e1) (w 0x44c24f80f706e2 0x1cfc3c580510442 0x3a42a9830919be 0x138c6918323087a))) (q (q (w 0x1b4c11f854309c2 0xf1c3d689e50e8a 0x2a0c18888171022 0x14d423d85130d5e) (w 0x88624b84888227 0x44a114c6671e79 0x14d46e2864d04f2 0x144c3df8221040a)) (q (w 0xa9c48040838106 0x44e04186ed092e 0x16d435682cd1cbd 0x20c37684970226) (w 0xddc01f843a8227 0x2114514817d0c4e 0x131425a8c01124a 0x2b845b282ab0336)))))) (q (q (q (q (q (w 0x1d1427184e1102e 0x11ec28980491022 0x5f625a8c00807f 0x99c1a282cb007d) (w 0x5f468587f30c9a 0x44c02488110742 0x14102802b08f6 0x8a201fc3110106)) (q (w 0xfe01f8215092e 0x12624b87431cbd 0x237c60082691b41 0x81423d8513096a) (w 0xfc0248083000a 0x1c406382d0807f 0x43426740498dda 0x1ee03d82988107))) (q (q (w 0x1f1a063ccdb0235 0x44e0fd8b970aa6 0x217c36c81d31c09 0x122c59886450ec2) (w 0x21da08dc279010e 0xb4c03681bb1046 0x237a036c7bf0d5e 0x1da46bf88c11846)) (q (w 0x1ac419186d3104a 0x128c04e8399042e 0x5f618886af094e 0x20444f28a4907f9) (w 0x19340be85071506 0xad43df802b00da 0x5f635781bb094a 0x231c46e884700b5)))) (q (q (q (w 0x2924260400b8016 0x35fc3ab405b8f7e 0x2a0c28384a7013a 0x2094411876913e2) (w 0xc443df800b00b6 0x2c0be802b007e 0xfc25281bb056a 0x16e3df86af0622)) (q (w 0x292a059c9a30165 0x1934059882313e2 0x122c3ec820500da 0x1a5c34d800b0a42) (w 0xc4401f81bb00b6 0x3da005c7bf0d5e 0x34c006403f84de 0xcb414b405b843a))) (q (q (w 0x11540bb406d8342 0x2d4432489f30a02 0x15a45ab82b28167 0x17a417186c481ef) (w 0x193c30589a708a2 0x5f61a48347001a 0x11ba091c1231c35 0x19446a586890b72)) (q (w 0x1464a89368343 0x1c7c33d831e8377 0x9ac002893710a6 0x6ec4a0856511f6) (w 0x684006816316a2 0xc8c09285071cca 0xd544d341639292 0x29b20e9c1770343))))) (q (q (q (q (w 0x190c14e8df9070e 0x140e98e6502c6 0x149c0918b7b05fe 0x2df410c821f024a) (w 0x66c64a884882c7 0x23a400289370ff6 0x13d449541d390b6 0x350c31181d3121a)) (q (w 0x25041358005126e 0x155427041d393e6 0x1c7c396831f1912 0x8561358853109a) (w 0x3409d892b08fe 0x15940d081d30256 0x380c4a0886b1292 0x87c111816313e6))) (q (q (w 0x141c0928b7d0402 0x23ec002893705fe 0x15b407d41238246 0x3d41f683eb0e3e) (w 0x1d1427184e101e6 0x3ee40b88110eee 0x20c423083ed03ad 0x4ae5028756824b)) (q (w 0x147404086bf0161 0x4ae09583fc8103 0x197a0b1c07107a1 0x74e2ae8a29047a) (w 0xd3a100c055067d 0x6f428e8081042e 0x341c0fc800c8103 0x2c410b810b05fa)))) (q (q (q (w 0x2b402840b1810e 0x43c25184a7073a 0x27943698478843b 0x88640b88110ee2) (w 0x3da111c27f1de5 0x193c140825f02ba 0x5da07bc34504f2 0x24da0aecd3b134e)) (q (w 0x3e2114c2050012 0x8e40a4807d022a 0x1d6c14682d715b2 0x9ac3c387850ed2) (w 0x11c17a407d8602 0x45605d843281f3 0x35a02dc5b900b5 0x3f400683f507fe))) (q (q (w 0x1df206bc1f903e6 0x11c17e40fd8906 0x52613c81c3008f 0x16842d38f5f1759) (w 0x1a5c087848d0356 0x43c6c6821c8387 0x117c317866e843b 0x4e0948012845f)) (q (w 0x816102881f126d 0xc52088c5270221 0x5f4371423984de 0x2df20bec6430dd6) (w 0x1b2c121ca3b03e6 0x6f435e824284a7 0x1ee03f807a8487 0x1fe219826f01f9))))))) (q (q (q (q (q (q (w 0x174a07ec5771b29 0x18ac53f425d8506 0x9ee5be821c84c7 0x8361f683e90419) (w 0x23ea140c7bf12ad 0x217438642898c9a 0x26442bc8520851f 0xa5e256807580ea)) (q (w 0xb84215828f14ae 0x5343728b850a82 0x1ba440386c30d8e 0x53628c85070d9a) (w 0x51429683d90e25 0x209c3f7879b14ae 0x1a7c140810d05d2 0xa3e26882950742))) (q (q (w 0x373c4e5802d0ea9 0x160426a83ed02f2 0x19c42af8523138a 0xcc41d08d57028a) (w 0x1f7c3f7828f1826 0x2094411882716ca 0x1a7c140829505d2 0xb62688bf9021a)) (q (w 0x12ac0c88379021d 0xb2c52280750b02 0x20945b2803d0332 0x1fbc086867104aa) (w 0x304c14b403d904e 0x24a4611837484ab 0x1a7c14086d5007a 0x36441f7428f821a)))) (q (q (q (w 0xc8c0cc82cb00ea 0x9e460b8255051e 0xbfc5fc802d0256 0x1b1c2cb85ef170a) (w 0x134416988070d86 0x3c72016c5190a0e 0x1a7c1408bf90332 0x1a7c1408f1d0e86)) (q (w 0x222147c4d117f2 0xe2c17d84ad0462 0x2ab466981db0686 0xa043a18a450b9a) (w 0x2e1408682790d3e 0x2265fc86bf0a32 0x224669838b0079 0x209c3ef87ef028a))) (q (q (w 0x2e145fc828f1046 0x9e434f828109a2 0x334a044c519021a 0xa040cc807517c2) (w 0xe2c21740758d3e 0x29142e58cd307ca 0x2fe422e80750e86 0x1f7c3f781450cde)) (q (w 0x1a7c1408823104e 0x150428c810d04f2 0x22414786cb0632 0x14643cc84d10a32) (w 0x22628c879880eb 0x1b3a0a2c62d10e5 0x2492077c14501de 0x2fe407789031632))))) (q (q (q (q (w 0x134403a81470112 0xb434f82810a0e 0x2a4148402d829a 0xc136819317aa) (w 0xb1439a81a3066a 0xabc5c783a90e8e 0x2114600825704ea 0x209457087690976)) (q (w 0x19cc105882b0e22 0x1b3c41387ef08ca 0x3be14a84970412 0x1c7c24e826f0615) (w 0xaa42ae847f0ace 0x3bc41e8903120e 0x1b3c4128ae10a1a 0x18b450b40ef882e))) (q (q (w 0x51c5fc808901de 0x1a7c0a6828109a2 0xb42f786cb05fe 0x1ba4048402d8a0e) (w 0xf404440918a32 0x165c2f78b8504aa 0x3c7460b82790d86 0x2fe428c869f0502)) (q (w 0x5201ec0690122 0x15e410d82fb03da 0x44418b85210d8a 0x9e401e8b7d0a4e) (w 0x249a01ec09100d2 0x11fc0ed8929138a 0x3a400a84e303da 0x2fb423840898452)))) (q (q (q (w 0x22459d80a708b6 0x14842bc8383070e 0x1b0429385250222 0x198408682790a0e) (w 0x208c3ef87790a92 0x1a7c140803d1e3a 0x1a40488bf90a32 0x95c03f8a2c807b)) (q (w 0x7400f829280ff 0x5a419a8364803b 0x19c45f68032803f 0x9b4086807f0256) (w 0x209c3f7882515c2 0x2fe428c82811e3a 0x1a7c13582890122 0x29143be82690256))) (q (q (w 0x914034822908fe 0xa045fc8f1d104a 0x9a4144812b0122 0x43434f877d04d6) (w 0x8a423f8a450a32 0x1c7c71a403380d2 0x3cf203fc26b01e6 0x263c17d408997da)) (q (w 0x152422d40ef8fae 0x1bcc60b8198828b 0x34040cc41478d5e 0x320a3c1470b52) (w 0x3474411414d88b6 0x51c59f800a8333 0x2f2425f8c0a8017 0x1efc00586f3182e)))))) (q (q (q (q (q (w 0x3c72005c1470d5e 0x15dc11141479346 0x4342ca807483db 0x1d60d685190112) (w 0xb423b8af901dd 0x1de403a8c8f03f6 0x934412882315c2 0x3240a38bc7182e)) (q (w 0xb2c5fc85490556 0x146411487bf17da 0x9e400581ad0222 0x226a016c1a90112) (w 0x128a016c02d03fa 0xf62bc837f007a 0x16444928c231199 0xe14412862315c2))) (q (q (w 0xc8c171819b1cfa 0x441a9806f05fe 0x129c25180ad0116 0x14842ad810f0a32) (w 0x22413c885f17da 0x1af46a387ba80df 0x2ac03740758a4a 0x1efc42f8075094e)) (q (w 0x2fb413c8521021e 0x1aa400581ad005a 0x43c01e80890596 0x22413c802d0a42) (w 0xd02005c00b035a 0x374005402d821e 0x6140238ba68017 0x4a454c8112807b)))) (q (q (q (w 0xc82023cb971ac2 0x6f4048406f826e 0xd146a480890dd2 0x13ec25340758016) (w 0x217c789808b1446 0xab404489fb021e 0x2c1a282790596 0x4a40f4407580ea)) (q (w 0x203c36f80918096 0x2aac4fd82ad00ea 0x9e400583450596 0x16dc2d884928017) (w 0x1d600582cb0d56 0x7d2064c02b0da5 0xc8c17f88631846 0x1bcc66f82fb182e))) (q (q (w 0x381408d810b03e6 0x1d841528c8f0a3a 0x122c3df807510be 0x9e4044800b000a) (w 0x20444f280c88017 0x392c0c582ff0d6a 0x2040d685071c0a 0x143df848b1662)) (q (w 0x29e4043822480eb 0x1841ab8d3700ea 0x21c00283230016 0x20632d8d3680eb) (w 0x6b4114850b1171 0x1dd417f87bf0a32 0x177c04082fb0692 0x1d4191800b0c46))))) (q (q (q (q (w 0x43c385856f042e 0x57c03782e48193 0x2ac016809b009e 0x13e10b810f0016) (w 0x8a401582211495 0x1d419181ad009e 0x263c2f4404f8016 0x17a2037c2491676)) (q (w 0x2b44bb801105c6 0x1bc006815f14be 0x1840278e4716fa 0x43c38582170016) (w 0x1ba40de406f8192 0xb4066809a81df 0x17a454c8041015a 0x85c087800b05c6))) (q (q (w 0x1bc07783490192 0x2c8c03b83a08227 0x2b4028842f0716 0xb4066809b0a16) (w 0x46e11481ad021e 0x4ac0a3c09d107d 0x3320afc507035a 0x46c0af809b14ae)) (q (w 0x44c17d81f30bb2 0x85c00586e10896 0x324087870b0ab6 0x3bc1a48347001a) (w 0x1fda064c07500de 0x26c1d080cd1b96 0x51c0d6855b021e 0x33628581ad0256)))) (q (q (q (w 0x3bc0d680c90dda 0x8a4005806f0692 0x43c385821700ea 0x2743b4878080df) (w 0x39f42558045104a 0x1b043df841d005a 0x14640de80ef0a82 0x1c2c2b7800b0256)) (q (w 0x332064c2ff021e 0xd24202845114aa 0x3240d6804f0aa6 0x1c2c03785e305f6) (w 0x8a4191800b042e 0x20ea027c10f00ea 0x43c03a83f906fa 0x664174406f809e))) (q (q (w 0x2042f783490f7e 0x1bc2f685eb0c46 0x1d4114800b035a 0x13c42f82ed0aea) (w 0x3260aa873c80df 0x1c4a066c37d0cb9 0x17b4311827b1542 0x12c2f78107019a)) (q (w 0x217c2ba80110d96 0x1efc36988270fde 0x66c4e040cd81de 0x19a41c082b70366) (w 0x1af474b85e70bd6 0x1efc03080c9019a 0x6f40778bf90742 0x2c095806f0a32)))))))) (q (q (q (q (q (q (q (w 0x43c03a82290646 0xbb417082670aea 0x1efa027c04f10be 0x1be0d6802b1742) (w 0x19640188a550c41 0xc8c54c806f1d3e 0x7ec2bb801700ea 0x1aec4c785ef05fe)) (q (w 0x7240f6406f809e 0x6ac2d883bd0d56 0x146433480171386 0x107420d8e9f0aa6) (w 0x20dc07e8e970fae 0x7ec35d806f0f8e 0x1d40278b310aee 0x29540778620809f))) (q (q (w 0x204210803100c2 0x1340f8815b0016 0xbbc42f85770462 0x13c1788b310916) (w 0x18422889b28063 0x2bfc20f84aa809b 0x17a4026806f880a 0x48406d404d977e)) (q (w 0x1bc2f485ef00eb 0x14842b787270f7e 0x56c040804d035a 0x43c085808d00ba) (w 0xbc4177885f0062 0x17a2026c00b009e 0x13429583f51bfe 0x204072805d0216)))) (q (q (q (w 0x234290800b02b6 0xbc401882ef10be 0x1840b8404d809e 0x13407789770a4a) (w 0x148402e808101ca 0x217c018810b011a 0x13c17782f102b6 0x14ac07240318016)) (q (w 0xc40288699177a 0x90441684a8809b 0x144026870b1bf2 0x136018861b021e) (w 0x10e018861b0085 0xc40218c250099 0x10b420f85e8809b 0x10e021804d009f))) (q (q (w 0x1a642ba808d05d5 0x186c51d85e70a82 0x1344bb852a809b 0x10c0188c25009e) (w 0x85c33285ec809b 0xc430d810f0d32 0x23417e404d809a 0x186c021804d10be)) (q (w 0x42c17e40438062 0x1cac10b404d90be 0x186c021804d0d32 0xbcc25b40438062) (w 0x342288d070cc6 0x7cc0438a891c0a 0x234072404d83f2 0x186c290885f009f))))) (q (q (q (q (w 0x23402887cb0062 0x43c42f81f300ba 0x18602180310c36 0xbaa037c54902c9) (w 0xc40f98b7d00c2 0x14421484a90086 0x43c02181f3026e 0xc403082f70c36)) (q (w 0x116c0b2800c8103 0x7e4294854900e6 0x108c03085e3009a 0x22c05684a31a8e) (w 0x8741df810f094e 0x217c016804303e6 0x186c290856f0102 0x8746a385530062))) (q (q (w 0x18417b80810946 0x10c0f9810f0a42 0x1792016c0310c36 0x128c41d842d083e) (w 0x1ce1bd84a280c3 0x2c8c37686830289 0x1a645f1813500e6 0xeec03a87be8103)) (q (w 0x20b45ed86db0dce 0x43c00581ad0102 0x1a64018861b009a 0x176c2f7802d042e) (w 0xe6423840758086 0x1524039824f08b6 0x146429482430c22 0x186c026810f00ea)))) (q (q (q (w 0xb417382170062 0x3b2a039c0430bb6 0x6b428c85290a92 0x1a0c34086a480eb) (w 0x1b8a040c54908b6 0x1abc0e880810dda 0x93c1cc839b00ea 0x1a64018861b009a)) (q (w 0x10c2ed802d042e 0x6b40158dd480eb 0x1b9c2838b7d0f7e 0x1d41bd84550956) (w 0x186c087800b0256 0x85c02181f30062 0x1ce03985ef005a 0x2540b2812d094d))) (q (q (w 0x14a412185490822 0x186c026810f0016 0xbcc17386990062 0x1440fc8073001a) (w 0x176c0f9824f0736 0x1d601682170086 0x129c376812d00dd 0x41a037c0951646)) (q (w 0x1522037c06f02de 0x25459181650dda 0x7440378131167e 0xe641cd805100ea) (w 0x7cc087800b049e 0x1a64018861b009a 0xb417982e7042e 0x7e4039800d0bb6)))))) (q (q (q (q (q (w 0x43c030406f8086 0x1a64018861b009a 0x85c037837b0086 0x2540b24061805a) (w 0x15242558411025a 0x184294824312ee 0x1cc006806f06f6 0x1340fc810f0016)) (q (w 0x85c34c80310c36 0x10c01682f305ce 0xfe4419805080c3 0x43c03085e512c6) (w 0x1a64018861b03e6 0xb6021802d042e 0x10e0258c2500bd 0x1a6410b837d058d))) (q (q (w 0x85c578870a80bf 0x19e42d88e7080c3 0x1be16786a90d56 0x2d6c2fe8daf0279) (w 0x2d942a888190fde 0x190c1d08551102e 0x194037807387e6 0x188c00580cf0196)) (q (w 0x6b41148575005a 0x8a4311807280df 0x8cc0fa4073835a 0x594322800d0caa) (w 0x1bc03987bf0a92 0xe2c1cc8b7d0262 0xf4c0258833094e 0x1842ba85eb009a)))) (q (q (q (w 0x1be5988031005a 0xdf42f08c250955 0xc4016806100de 0x7d412887aa80df) (w 0x3432a86cf0a5a 0x1efc2a481650c8a 0x1cc0d6802b0c46 0x1784419838b0732)) (q (w 0x2c4365809503f2 0x4d4057812d05f2 0x2cc4005806f0266 0xc401680610aea) (w 0x1b045cc8b7c80df 0x1d60de841100e7 0x1992026c04d1309 0x15d417c85eb139e))) (q (q (w 0x128c283883e8103 0x2040f980510736 0x2744c88075035a 0x134037800b0256) (w 0x2cc4018802d00c2 0xe6c02f805080eb 0x1ce03981bc8103 0x1bc03a80810951)) (q (w 0xc4016806110be 0xe6c39d805080df 0xbe411380410946 0xc4030806f0bae) (w 0xc40214041805a 0x2642021c04105e6 0x142c41f406194ae 0x6b437980050452))))) (q (q (q (q (w 0x274030800b0256 0x10c4bb8bbf094e 0x2c2c011404390be 0x6b4283802b0a56) (w 0x10b42f7802d0c46 0xbcc0218c2512ee 0x8e018804110be 0x2fe42728d5f0d9d)) (q (w 0x141c29580ef0f7e 0x128c114802d0c46 0xf94598804d01d2 0x8c2f5837d07f2) (w 0x10442f82f30aea 0x10c6128c7a8087 0xbcc01185eb06fa 0x104018885f0aea))) (q (q (w 0x8c027870a8047 0x14aa021cb310082 0xf1c0d6404d8a82 0x1efc5fc804d0a4a) (w 0xbd4021850705fe 0x42c08285df0cb6 0x8c10b870b00ba 0x188c0188b310082)) (q (w 0x122c0234023805a 0x1060188023021e 0xba41f28c871045 0x25dc3df87d9106e) (w 0x4a4074804101de 0x8140878b971ac2 0x188c01184770916 0x6c0058031005a)))) (q (q (q (w 0x4fc19783928047 0x17bc1f286a2805b 0xcf411a823a8063 0x504198830d0b92) (w 0x249c49488c9138a 0x233a020c26913b2 0x11fc25f871f0abe 0x1da411480410087)) (q (w 0x20ac38888230fbe 0x20943b882691a2e 0x1464086806905d2 0x11437487bf0046) (w 0x2984020c00b0256 0x3543f240478e86 0x8a428580431192 0x362c021c2690bee))) (q (q (w 0x2e8c40b80450ee2 0x4ac0d682290bee 0x1fd2026c0230016 0xb40ca8a1b073e) (w 0x296c5d987b31072 0x2c6c6df8311112e 0xac1c48c511192 0x13440d87c50ee2)) (q (w 0x9a44ec881d0e22 0x2e8c40b8769008a 0x11c0d682290bee 0x8c3a1800b0256) (w 0xe9c02184b2805b 0x11fc38f855b0b46 0xac2d88269005a 0x1340cd8817148e))))))) (q (q (q (q (q (q (w 0x8c11485f71746 0x4ac3a18047035a 0x1e01180070016 0xca016c2690931) (w 0xe8434f8d2f146e 0x39f441188250ee2 0x2c09583310a32 0x267a019c023000e)) (q (w 0x1c50b40438662 0x1c06c8924808b 0x9a40a54045808a 0xa04374879a808f) (w 0x249c27a80331212 0x1c522869f0be2 0x15c114810d008a 0x3a6c005812b04d2))) (q (q (w 0x2312019c3a10046 0x11a026c0410f36 0x1345028909107a 0x2c0958979097e) (w 0x11424b8007148a 0x11fc1d08033021a 0x11e01180570452 0x11fc5d181cb102d)) (q (w 0x2c0958047035a 0xcc1148007148a 0x492023c02300ae 0x5ec3a28bc50c0a) (w 0x1dc3f58b650fc6 0x206440884f70106 0x3c1c48d1d102e 0x125c0038a45035a)))) (q (q (q (w 0xe840198229021a 0x8c493804500ae 0x2322026c047108a 0x4fc197814f016e) (w 0xa0413286e914ae 0x12e4242848709be 0x1fcc1748b8f08c2 0x27944e989b712fa)) (q (w 0x4340038a450d3e 0x11402b80330452 0x9a44228023124e 0x4ac023804d056e) (w 0x2814020404f8016 0x136c25c40418f36 0x1fa438f87df009e 0x240c55087ed0fd6))) (q (q (w 0x249c02682690082 0x2c09583a1008e 0x8a40868007148a 0x1e019802300ae) (w 0x17dc00580430255 0x14640d6802b0046 0x2bac1a84033800e 0x2cfc34f80330502)) (q (w 0x2a9c1eb4041800e 0xeac5a787bf0662 0x2c0958b3f0082 0x2e0118007008a) (w 0x2c0038b3f06c1 0xcc57582808047 0x1c34f80231206 0x122003c01b0016))))) (q (q (q (q (w 0x2e0038a550c86 0x58a00dc4f70359 0x542011c0070dd2 0x8c0d683890be6) (w 0x1934086892908ca 0x249c0028295000e 0xadc1a688c88047 0x8c28c8b3f035a)) (q (w 0x8a4003864d1206 0x15ec54f4023800a 0x1fbc07980f10c5e 0x2064672801b0722) (w 0xe2400785fd00ee 0x20bc52b86e9035a 0x193400282291802 0x24a44818845000e))) (q (q (w 0x2e14a80230016 0x1ada007c7dd105d 0xc0c2f9850b01f6 0x7842e5401b84e2) (w 0x142427240238b9a 0x5ac07f40338cae 0x10e00282288083 0xac022c06b1835)) (q (w 0x2d3c3df80070c9a 0xca023c519035a 0x1d0c50b40498a1e 0x13e5f6800f009b) (w 0x156202bcbed001d 0x8bc1c884650082 0x17f403b8903153e 0x2d942ae81e713ba)))) (q (q (q (w 0x27e43e187eb102e 0x6b4015850b00d6 0x193400282290dd2 0x13c5f68295000e) (w 0x15fa020c05714ae 0x18f462180f301e2 0x18b44818c01186e 0x12ec793826080bb)) (q (w 0x2b843f789dd00ba 0x2244412882716ca 0x1bcc04b822917f6 0x15c52b80410f7e) (w 0x13c06e8bed008e 0x106003864d04d6 0x1e62027c32b1845 0x2245f680470082))) (q (q (w 0x15e03e8b388083 0x2d4146809d1611 0x1da43b88b110676 0x20ac3888a8702ce) (w 0x1c326830114ca 0x176020812b056e 0x126424085611821 0x172402e8e5f092e)) (q (w 0x2994411882b0e22 0xa3403d801d009e 0x1da419287711622 0xadc003864d0602) (w 0x382027c0410256 0xb3c3888a8702ce 0x27443382bf1056 0x2d41808769051a)))))) (q (q (q (q (q (w 0x2c443b8864d0676 0x10409582b7000e 0x311c636405d809e 0x3044898c370e6e) (w 0xcec0688097071e 0xc043b4828d00f6 0xc943b882b71622 0x10409580070c9a)) (q (w 0x14f429d8535009e 0xac0d686cd17f2 0xae402b402b80ba 0x14ec01588c917aa) (w 0xc94027805d0a6a 0xadc003864d0602 0x17b2015c0410256 0xb3c2b787f9018e))) (q (q (w 0x16c4311810d03b2 0x288459c81db1192 0x209416b8c931cfa 0x11c015877b0f0e) (w 0x193418083251622 0xae020812b000e 0x6b2027c1b51191 0x8a440b89e1036a)) (q (w 0x1c3268301000a 0x15e34f802b0502 0x15743be87d50b9d 0x2c4402b8835017e) (w 0x1dec56c80f5189a 0x11fc15b836304ae 0xc943c38c91009e 0xd6440686230256)))) (q (q (q (w 0x27840d686e900e2 0x11c02083a1102e 0x193418080050452 0x1a7c0158281000e) (w 0x15ec1d6844480af 0x78c1cf85090092 0x16f441a82730476 0x188c02b817f08b2)) (q (w 0xd640a9847f101a 0x6b43748071009e 0xd8c12c825713c2 0x324462685c9150e) (w 0x1e1c3dc881705ae 0xc041928b110ef6 0xe84114812b056e 0x1a7c0158281000a))) (q (q (w 0x11c003864d0082 0x6c63581ac8093 0x7402383a1119e 0x2cac0a983010ed2) (w 0x1dc4002822908fe 0x4ac19282b70092 0x16c4003864d0082 0x1a7c015828102fe)) (q (w 0x162c515401b8e86 0x1c7c1678a4f120e 0x2b840038b110976 0x293c026401d8082) (w 0xb3c00e871f0b1a 0x14114847f1622 0x2fdc34f802b0502 0xc9415b80490ee2))))) (q (q (q (q (w 0x1c32680410256 0x328c466401d8036 0x2cac23f801b003a 0x1411483251622) (w 0x1dc434f802b0502 0x4ac003864d0092 0x1e6c007401b8082 0x1e1403581ad0dd2)) (q (w 0x4ac19288c917aa 0x1a7c01582810602 0x6c003864d0082 0x293c0058924800f) (w 0x6c00382cf0e86 0x4ac34f802b0502 0x9c467e40078082 0x3d4078820c8017))) (q (q (w 0x1c42988fb1292 0x1c37b8d448037 0x179c06b85e4803b 0xacc15a8ee08057) (w 0x1c3118955055a 0x11e10b81ee8083 0xbf2024c26f0419 0x4e72182f50026)) (q (w 0x203c0ff804b0dbd 0x136225868a8097 0x31c2027c00712b5 0x118410040579776) (w 0x20641c987e3046e 0x234c3598e1502da 0x252401b894117e6 0x1411486cd12aa)))) (q (q (q (w 0x1044a1405d800e 0x1a84188805c8083 0x17dc5d18817141a 0x193c006813b0082) (w 0x141148c530c46 0x6c415a82d3052a 0xd1415682c90566 0x187c02b404184f2)) (q (w 0x3dc026822480af 0x6fc0e380410ad2 0xab415981a900ae 0x52020c279068a) (w 0x10427980990122 0xacc0d881a9101e 0x1061a28279000a 0x12e407804b01f1))) (q (q (w 0x56471b864f0ded 0xf4009818d0302 0x61c6298279000a 0xd146c882c91aa6) (w 0x38544a4403d800e 0x233a026c00712aa 0x4642fa84c31c2a 0x76c17f8495009a)) (q (w 0x188c13c80050026 0x36441648d5318a6 0xf4511404d868a 0x4c0c6869d009a) (w 0xd1402080050096 0x1a3c629401384f2 0x19c1a281490496 0x5201ec013000a))))))))) (q (q (q (q (q (q (q (q (w 0xbd417e80990252 0xacc05182470372 0x140098063007a 0x2e8a009c34504f2) (w 0xec09c40158bee 0x6201ec2c90b72 0x25042ae84b3047a 0x3d42ee83a70772)) (q (w 0x138427183e501e6 0x20445238ae10e8a 0x2784218846b102e 0x25540bb8bf30606) (w 0xf44d286e70dc2 0xa54495867b08fe 0x34400282290c86 0x660038e77000e))) (q (q (w 0x19ec4aa8bf309c1 0x14114892b08fe 0xc407e4041800e 0x366c04d4031938e) (w 0x4140b08047042e 0x1c9c70483b70dce 0x153c2d58bdd07ba 0x29b47034047821e)) (q (w 0x8640d08df90aea 0x1409b831b043e 0x2b3c305817d0c86 0x12e3058ab30dd6) (w 0x2fcc6df826911d1 0x12c4aa85ef000a 0x11c4ad404d800e 0x1c49584bb121a)))) (q (q (q (w 0x1c01e8820808f 0x314c25d890d00af 0x1c321892b009a 0x5b423e81c4809b) (w 0x225c24c8193032a 0x1a4c429831110b6 0x23a4242848708f6 0x1c0dd405d800e)) (q (w 0x19ec018804680c3 0x190c025895517e6 0x250400380050452 0x184026855b0aba) (w 0xc600480070c1e 0x36fa00cc01911f5 0x24ac107855d08fe 0x1c4aa894117e6))) (q (q (w 0x2400c40478012 0x12c2f78031008e 0x208400380050452 0x2bec4df4019800e) (w 0x213c33f85d50a9a 0x1430780310032 0xc6063859e8033 0x37a42a381c1013d)) (q (w 0x29a42d58bdd15fe 0xfcc2b780050a9e 0xc2023c0190c86 0x15bc1f980470b5a) (w 0x71200cc0190c86 0x65402e847d02d6 0x9a444a871f0326 0x157442988e910b6))))) (q (q (q (q (w 0x1ad440b87691282 0x2502018c0070622 0x314a023c0070012 0xb242dc803b0272) (w 0x9ac018890d0512 0x207438f87110976 0x157423f86b5102e 0x2554495831117e6)) (q (w 0x11c321866b0012 0x14114804b0032 0x160038821000e 0x66453823f0589) (w 0x234a018c0071281 0x1c48e4047800e 0x136003892a8097 0x1bda02ec0071219))) (q (q (w 0x1c4aa4061800e 0x19e00386f080c7 0x23a2034c007129d 0x1c4a4406f800e) (w 0x1de00386f480eb 0x208203ec00714e9 0x1c45a4081800e 0x21e0038e768107)) (q (w 0x3b12044c0070b89 0x1c76c408b800e 0x246003885a811b 0x376a04ac0070fcd) (w 0x1c01b4097800e 0x26600381f6806f 0x45a04fc00718a9 0x1c35340a3800e)))) (q (q (q (w 0x2de00386f88163 0x19ea05fc0070695 0x1c09140c1800e 0x3260038214818f) (w 0x18a003c00718c9 0x1a6406140cb8586 0x16b42808a250706 0x7546948b888187)) (q (w 0x16cc0d8827d0dfe 0x180c06140cd8076 0x35613f8110819f 0x153a069c5b901a5) (w 0x192c37740d78c96 0x36e34b811e81b3 0x21a01ac1010069 0x2f408a405780ae))) (q (q (w 0x3766ab838c817b 0x60a000c0010239 0x122c11440e18406 0x3de1fd822881df) (w 0x8a207cc4030451 0x147411440fb8802 0x406084822881ff 0x8a2081c1030451)) (q (w 0x146c11441058a3e 0x42e08582288213 0x8a2086c4ff0451 0x140c114411189fa) (w 0x45626885488227 0x102208bc4d10815 0x15c406d411989a2 0x2ce37580b281b7)))))) (q (q (q (q (q (w 0x2015c0fd0055 0x8b4070400184da 0x19c41f6878f02f2 0x172c4e284611886) (w 0x1de43ef87ed0b02 0x26343ea8ae11426 0x14342bd40e195fa 0x17c4034411b8a12)) (q (w 0x9dc00d411d80ea 0x125c027401b8512 0x29dc0638ab0823f 0x17bc375811f0096) (w 0x143a090c11d006e 0x2b6413981e3090a 0x9ac3ad877905ae 0x4964118ab48247))) (q (q (w 0xa22091c32b0246 0x373a094c281024a 0xb5c56c85c309ae 0x9ac09181290eb6) (w 0x17ec2fc855f146e 0x48e14082890656 0x1d6c64480f105b1 0x3cc18441298ef2)) (q (w 0x3cc07881268257 0x18e431d85c109ca 0x1a4c26f82de825b 0x138c00d8dce8263) (w 0x13a434982de8037 0x1434141830901e6 0x18ec2e185c1025a 0x1de43ad85350c72)))) (q (q (q (w 0xcc16a8122825b 0xb4c2af85d103c6 0x17ec09687df0ef2 0x14d451b80750bf2) (w 0x48e09082810656 0x136436582ff05b5 0x171c098801b0a0e 0x1d6c3bc812d0246)) (q (w 0x17e42af8a370bde 0x14d401b80750bf6 0x484140832b05a6 0x6e0908281024a) (w 0x11f400f8abd09c1 0x1724141829b0612 0x242091c5350002 0x1442061c2b50186))) (q (q (w 0xbfc36584cd0a0e 0x1724091828317aa 0x48e29a8a370186 0x1384092c47f0099) (w 0x1f143888122825b 0x20a441587690ef2 0x17bc36988251046 0x363a091c2810a6a)) (q (w 0x49427087bd0e22 0x9d4286816b061e 0xcd427c80c30eba 0x17e42f88a370246) (w 0xdc29a811d0bf6 0x18ec00386390c46 0x1d42e081210502 0x1b5406187888247))))) (q (q (q (q (w 0x4ec19a81690c06 0x1b2c14182ff0612 0x14d451b85070a1a 0x1c4406183688263) (w 0x5a430186d51056 0x1d8c184813b066a 0x14d451b829f0506 0x3b409284e2826b)) (q (w 0x4e6140853501db 0x1543b1830f1bc1 0x20ac3bc87110272 0xa0429a86d51046) (w 0x119c3e0405582d6 0x1ea4140804d0976 0x5ac02a8335057a 0x17c42f78131026a))) (q (q (w 0x1d408e85fb0bf2 0xdc09082810a6a 0xcd40b48de080ab 0xa0c17f87630612) (w 0x141c28686cb053e 0xf245154131946e 0x5ac0b48126826b 0x1e9407682c4824f)) (q (w 0x2b8409a825d08ce 0x28dc09387c1104a 0x14d45cd88230ef2 0x2e6c41587110262) (w 0x17c42f780550062 0xdc03a85fb0bf2 0x48c09082810a6a 0x208c3bc812c80ab)))) (q (q (q (w 0x1d41f585350d9e 0xa2c05c829081db 0x794001826d02f2 0xa7c17f87350eb2) (w 0x141c28686cb055e 0x1da43ef85d101da 0xfac36788251046 0x157c51b85ef00aa)) (q (w 0x14d403a85fb0bf2 0xdc00d81210502 0xfc38f40038246 0x17440ef847d0066) (w 0x12438f403f80a6 0xfc26a849d0093 0xa6c3a0850d0abe 0x1d451b850d055e))) (q (q (w 0x208c3ef8779104a 0xa0429a83330daa 0x2e6068808080ab 0x42e4847d0535) (w 0x14d451b80910f9a 0x4b614080ed80de 0x1d0423e8049007d 0x42e482af0536)) (q (w 0x132000c7690abe 0x84365403f95aa 0xfc02e805b0632 0x415a80cf0062) (w 0x19405c8047025a 0xa24025855f146e 0x1f7c4128ae10ed2 0x208c3bc882b0e22))))))) (q (q (q (q (q (q (w 0xa0429a83330daa 0x11fc57c80a68043 0xad4158804d0352 0x28dc04b80c50002) (w 0x8ac006828900ea 0x1d42af80ed008e 0x1c443ef88250ed2 0x208c3bc80551056)) (q (w 0xa0429a83330daa 0x48c00180210172 0x17ec2fc85ef0036 0xdc03a8121023a) (w 0x107464084ac8003 0x1b4c29780bf021a 0xa045ea878313ca 0xe06880ff01de))) (q (q (w 0x12ac2e88c811729 0x1f7c1fb839d07ca 0x37d456a882300ba 0x1d42af8031000e) (w 0x203c347810c8037 0x2da42b985710216 0x2b84026801b0043 0x9e406880ff01de)) (q (w 0x37d401080308037 0x3bc13c8075009a 0x6c412402181fe 0xc19180950042) (w 0x9446fa40038502 0x6e03a8031000e 0x8603780910f01 0xfe2b985710155)))) (q (q (q (w 0x2da404a8a010041 0x129c140809d007e 0x304507805d0036 0x15040018047009a) (w 0x1b2c17f80ef0502 0x3bc253400381fe 0x3c24086401b81fe 0x44a024c9ad13b6)) (q (w 0x128a02ac1111df6 0x6c024c0550092 0x3bc024401b81de 0x3bc07f8003094e) (w 0x48408e85ef0002 0x608f80370096 0x9a4144801300dd 0x76c2a082f48007))) (q (q (w 0x35aa009c40d1882 0xbea01bc3e108ae 0x4946df404981d2 0x90407b80508097) (w 0x145c58040558bca 0x15d42f2405b9772 0x2f94085406581f2 0x462032c10300ca)) (q (w 0x3ec0884097883e 0x2e61cc843e814f 0x28dc2e582110b99 0x1b2a05fc5bf0002) (w 0x1445be84a70266 0xc431280e0818b 0x291451b80750002 0x31630e80c4819f))))) (q (q (q (q (w 0x2a2068c5370611 0x284403b407b80f6 0x17a2070c6c70d96 0x5cc6d280ed8cb2) (w 0x2bbc22780ec8217 0x283c2778e5a81db 0xfc5b44111837a 0x347c4d180e68233)) (q (w 0xb24066411d8a7e 0x6a44bd818e819b 0x27c07389c503b6 0x2d94034800100ea) (w 0x47e41187df104a 0xa2404f826b0049 0x532012c281009a 0x35f415981b90b36))) (q (q (w 0x9e45b48573091e 0x19408086448243 0x3de07b811300cb 0x28664780a10d39) (w 0x182c36580f70a81 0x48e07f81bd00ee 0x3fc070810305ed 0x4945078540824b)) (q (w 0x2bc070412581fe 0x38650784a70a82 0x25c06f83d50241 0x38408c8d7d01b6) (w 0x123c08a80810e7a 0x2da42b88573024a 0x254311800704f2 0x30436986cf0646)))) (q (q (q (w 0x36e0708080812f 0x2be404d40df81fe 0x38408c8d7d0a0e 0x2da42b885730102) (w 0x11fc41187790182 0x38604b804d01be 0x1614143828506c5 0x1d543c689cb0f1e)) (q (w 0x172c1f683150616 0x125c07080070b9a 0x451b82d3078a 0x1c4441187df16ca) (w 0x1f34037849d1056 0x1c7c13782670182 0x1d402680df08fe 0x172a070c097104a))) (q (q (w 0x28a08ac49b0c72 0xcd408a83ed07d6 0x1c7c13780e10666 0x1f7c06f847f093a) (w 0x25c41288230ef2 0x21c0008075013e 0x24060804d05a6 0x28e5de827a812f)) (q (w 0x268c191809504f2 0x3f413d40df8da6 0x1f342ad807d09da 0x7cc024407d8c16) (w 0x141c5be86c109c6 0x1bc13c80db037a 0x37c411877900fa 0x6f4091807708fe)))))) (q (q (q (q (q (w 0x21c02680c1012e 0x472024c0890012 0x13434d8697023e 0xfdc2a081ea812f) (w 0x35c2d581170b42 0x5c34b81b7012e 0x1f34037810f01aa 0x207c23b80ef013e)) (q (w 0x25e04380490fb2 0xc2c0c8878d151d 0x76c1f681a9031e 0x2d943ef85cd0b96) (w 0x275c412882304de 0x25c01880071736 0x1d404f87cd00de 0x11dc34b84970002))) (q (q (w 0x3bc08781750d36 0x1243ec881f146e 0x3582003c087078a 0xf945e384e901d2) (w 0x1de441b87d100de 0x1dc411860b00fa 0x1c0de89a303f6 0x11dc34b8087103e)) (q (w 0x1243ec810f01de 0x3e405c40078112 0x55c1e780208093 0x3ec112825f013a) (w 0x6c089810d094e 0x6e144830101fe 0xb4037827d1325 0x3d42ae85610062)))) (q (q (q (w 0x6c0128d710252 0x1da43ad808b01d2 0x308c4128823008e 0x125c060804d1122) (w 0xcac1358a37010e 0x2400382890602 0x1534066806e8037 0x3d42d981ab005a)) (q (w 0x15742b08ad90062 0x11c3b4875b0252 0x19dc41288231ae2 0x2244195830104d6) (w 0x28dc1448025009a 0x3bc08787d9103e 0x1c04384970036 0x20c15040078112))) (q (q (w 0x201200dc2b50122 0xf82010c6530ade 0x19b44c94025839a 0x3c4c31b40218042) (w 0x15cc2b88345101e 0x99c134869d00de 0x21bc009839680ef 0x68a009ca130fbe)) (q (w 0x1f543f5809904c6 0xd143c687490026 0x9bc037830b06b6 0x28dc133826904da) (w 0xc431280010aba 0x75a009c07500d2 0x1ee404c8085178a 0x1fac38787e302f6))))) (q (q (q (q (w 0x1c6c38f84af0faa 0xec41d78013198e 0x403a80cf0c4a 0x10c23f8069146e) (w 0x28c009c0310aba 0xd1434e85890312 0x24400d82a104f2 0xf142738497056a)) (q (w 0x128c2928c9e8037 0x337c19185c880fb 0x28f427080e9041a 0xfc03c80e50a0e) (w 0x6540c9869d0ae6 0xe642c280c5042e 0xec03e838b073a 0x1c3c38887b90b66))) (q (q (w 0x28dc38d86950e3e 0x27c000847f09ce 0x8403b804300ea 0x6c04080c107ba) (w 0x1c0438009009a 0x1e8407680248043 0xec39383490fa2 0xdc0e680e2804b)) (q (w 0x9412980730cb6 0x30b40c884eb0076 0x13bc08580310aba 0x1bc134852509ce) (w 0x1b045be81f3040e 0x23a012c111037a 0x1cf405a85750156 0x1c9c1a48a8d0fa2)))) (q (q (q (w 0x2b4c51540378646 0x94c17a862300be 0x943b787d5006e 0x7cc103810b00de) (w 0x1b045be852501aa 0x4c0de84ef0222 0x6c04080210062 0x21c1e28009009a)) (q (w 0x6e00384e7092e 0x86014877300d9 0x6ba012c81f0035 0x6ac01d85810072) (w 0x9a438d870f0b66 0x384c797402980de 0xa41a281b7170e 0x11dc34b84e70102))) (q (q (w 0x4043810f0d36 0x1c1ee8025013e 0x9402680130036 0xf1400384e7092e) (w 0x6a41594013810e 0x50c6b0865b02b2 0xd240174025868a 0x23a014c6530c36)) (q (w 0xe5405781071c82 0x24a01bc0d50632 0x20dc3eb85411b4a 0xec01b89770022) (w 0x7ec01480250102 0x5c06a80870026 0x139c00d869b021e 0x1c42244011800e)))))))) (q (q (q (q (w 0x4e37589f316a2 0x2c6a00bc16b0dad 0xb42318c910f92 0x121426e84d70a1e) (w 0x3c407a83250602 0x285451b84970efa 0x9ac03783250116 0x4414483010086)) (q (w 0x6e3ad80070012 0x142423183e50831 0x15f4329850f0bda 0x156c04f856112fe) (w 0x76c00980690036 0x1bc192808b05ae 0x6543ad8043146e 0xc0450a828b0326))) (q (q (w 0x24008828904d6 0x4ac274401b800e 0x2fc10680dd0c52 0x9603a8001146e) (w 0x3d456c83290065 0x1d46448a37004a 0x14c3158022804b 0x28dc0008075004a)) (q (w 0x11fc0608c8900d2 0x3aa011c043009a 0x70c0c7877f03b6 0x1f4c050869b021e) (w 0x96329856f034e 0x2cc012809f0045 0x6540c9801b0106 0x1de43ef828b0322)))) (q (q (q (w 0x9ac5098a150eb6 0x2400882890602 0x32200dc589000e 0x134060847f0aae) (w 0xa2418080750512 0x1d3439a402984b2 0x11fc3f0807b034a 0xa2c0c9806f009a)) (q (w 0x16241358497051a 0x37e435e8e3a805b 0xb5c07481db0bce 0xb43b287770116) (w 0xa442786530ade 0x17240b3804704ae 0xc945438bd506c6 0xc04135804300de))) (w 0x6c3c28c4d0ede 0x2400380110512 0x53 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704457325),(1,9408974513348882677811),(2,17114734827),(3,17047724245),(4,121),(5,3615931166055868063766),(6,13825851550),(7,1638552),(8,16980287675),(9,9408979020804250878134),(10,208922913775707),(11,1243039682212929557),(12,1752110270291624014),(13,1878140148338303032),(14,9408974516655136497854),(15,1441221703773913119),(16,4169428062209994801199),(17,4036919500520018330725059198730641344964165666),(18,3501564123234325330672866251762733414267445298),(19,1400997),(20,76473081445754132885159992),(21,8781713157805590405275),(23,129208120058014),(24,15436021862),(26,63475763690716433900347540),(30,1085490119233167513),(32,1558385675715149898),(33,2089050),(34,69827377741883),(35,10201530392),(36,71032915257503700668145754),(37,37783359567977494002491442),(38,983126),(39,212),(40,13691617436),(42,596759038729742035897977897050),(43,16175063223),(44,210015244574799),(45,563001635836788765),(46,13422755912),(48,17249042672),(49,16912449656),(50,8892393622245230207066),(51,17249059068),(52,16107110512),(53,27985420347),(55,12214796342),(58,15704457322),(63,29622040257309088250552351),(64,152),(65,100616522104934),(67,200),(69,11585393013795148234778),(70,1144052859925217400),(71,905311496300576916),(72,1491001),(74,139650191523903),(77,63475763668198435427893396),(79,15704457315),(82,109411771653782902739001379),(83,8670969634721139122266),(84,10182981046451145187346),(86,959373384130732181),(88,15237848374478392541266),(89,1148557009375518903),(91,1711506404919828540),(94,255041944849050336551080484868),(96,983135),(97,132507124949049),(99,633902378470253123675799134328),(101,16912449593),(102,1080990917652308121),(104,1765463286839099438),(105,1085478023397236889),(108,9445818463007362638025),(115,1080992561953177711),(119,14295916634),(123,596758434229871177646676074586),(124,129206240960602),(125,129206509461594),(126,1071986469458370723),(128,102815008776282),(129,102814874558554),(130,121510330343514),(132,121510330736730),(134,999920077649428570),(135,14295916706),(137,990907380299677786),(141,34155585908381434494828548),(147,2878034374362090708996),(174,1148557009375445175),(203,30830043577577799233454084),(206,1612350795918204963),(231,945824577541238800366258470942),(233,108202661236107752769863710),(265,128452353101016640017219620),(267,13020651699),(274,14966964382),(284,1787965339372634116),(285,264946674236686412472698241028),(286,1612345298024710191),(287,210015244501039),(301,1369155862660497452),(303,14966964375),(305,1657386792527945775),(314,1747438439814627332),(320,17046683768),(321,1769956437951479812),(324,12483231802),(340,1747458785141817348),(354,213860246470686),(366,217708537167902),(373,9298014799895098245269),(386,1387141124581466137),(388,215509513912350),(389,1751936541212688388),(393,25502392365),(429,1769950939722170372),(459,11953868503918762827842),(463,34155142983842989261160452),(515,563009331076202532),(537,255041944849009797557095907332),(538,13578415989046484197455),(599,486442641329258546),(600,25502392397),(647,225328059175747842285173432324),(680,208915598811227),(701,34155032438489284604035076),(711,6491004971315210995288227581460512),(727,1765473183786131486),(740,175926021652509),(768,195720653889581),(769,132507192058014),(787,563012082741239844),(803,855784545655709849),(838,1071983720075436215),(903,3481957),(904,3547457),(909,233103042428978),(911,231453774987314),(916,235302065684530),(918,3514715),(920,3219733),(930,3383643),(943,11990861072357764194370),(955,3383611),(958,229254751731762),(967,1459212463790161989),(994,3514721),(1001,1148547113099509926),(1008,29621708125842119395303462),(1009,3481963),(1015,3481969),(1017,227055728476210),(1026,1071983720075436230),(1034,4612172440176251256852),(1052,1441184869865873447),(1063,1153061708111863994),(1079,195720318378052),(1096,210015244501051),(1107,25636626463),(1167,210564866203708),(1208,25502392428),(1209,25502392433),(1217,1139543212782231701),(1233,14094370921041806483550),(1256,172627285237786),(1266,3383679),(1272,3416445),(1288,139104396091548),(1296,210015244443710),(1298,1071984270166999223),(1301,196819964190790),(1305,1720444883556876367),(1307,983045),(1314,15705358435),(1316,210015244501047),(1339,1153060609002741948),(1345,25502392412),(1361,1396148323836420118),(1368,1148557009375559900),(1392,3449191),(1424,1896074820777869348),(1458,3449189),(1465,1396148323836420134),(1488,4686036004055584063548),(1500,25502392349),(1503,132507057873052),(1514,175926021685273),(1515,1040435980078088375),(1569,202317723713613),(1574,175925820325919),(1595,14027415752),(1604,12765570287405265018909),(1643,13624737991),(1644,11806425148020893351983),(1647,855786745484386458),(1657,1896069325300359218),(1721,242662544862056434120058617881),(1751,195720318345284),(1759,4612172461069388365874),(1785,4685968447312394436646),(1786,1720444883825385559),(1790,13208440770560141221967),(1804,1720444883556876335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2314682 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x11c016c0cd010d 0x46c2ac403397aa 0x19d4337835f0c52 0xe60668046806f) (w 0x11941cf805d060a 0xca01dc069146e 0x3040348a37006e 0x313401d80750002)) (q (w 0x9ac180828b032a 0xde1938cd88067 0xee51285b3010d 0x10c01986530ade) (w 0xa241808069006e 0x8c11d80a48067 0x11fc0608c89146e 0x1d40008043009a))) (q (q (w 0x9640ee82128047 0x403a8023032a 0x1f8c38780690602 0x9c66b85ec8047) (w 0x289401287d30b66 0x15bc329826b0362 0x1d943bb87450046 0xa401b80330ed6)) (q (w 0x1fac3e1830100d2 0xa2400d8785189a 0x8e00480070022 0x4401180b30025) (w 0x2ec0264013800e 0x1bc5518b73032e 0x1a401b8589146e 0x8e1448301000a)))) (q (q (q (w 0x158401186530075 0x4c2ad809f0ac6 0x2400d876f0f0a 0xb2009c0070022) (w 0x24416080470166 0x4e00380090026 0x11fc04780b50015 0x4bc0268081010e)) (q (w 0x31c5588a111306 0xa2402186eb14ee 0x6e03780910aba 0x28ac05487310b5d) (w 0x2f405d85c9051a 0x1e0c3b2819f0faa 0x1f843be800b00fe 0x28dc23f8d730162))) (q (q (w 0x84192855d0602 0xc4037828904d6 0x24400d8069009a 0x1c0088043092e) (w 0x2e00480130062 0x46c2bd840f09c1 0x1f5425784350cea 0x1ca4396877d0fd6)) (q (w 0xec4515401b8aba 0xaa414182c50b5e 0x6e1cf801b0bfe 0x6a010c0f313a1) (w 0x157423f877d0faa 0xebc621850e8037 0x8f4318819d0116 0x84300801b064e))))) (q (q (q (q (w 0x1cb43bd870f1912 0x1c7c38d87d50fd6 0x30423f877d0e52 0x10c51b8069009a) (w 0x44144830104d6 0x4c018855d000e 0x15c0ae40118012 0x1e003800b0022)) (q (w 0x242005c26d0471 0x13a008c2c10072 0xd41124007800e 0x6e29980d08027) (w 0x8610b83b71009 0x32011c0ef0091 0x36053810d0202 0x192012c465072d))) (q (q (w 0xa013c103177e 0x1fcc001c00704d6 0x31dc2f24029813e 0x2b412f809a805b) (w 0xac07e8105021a 0x15bc07780d900aa 0x1a1a011c0230c82 0xd2400e402b805a)) (q (w 0x3da00ec007005e 0x182016c1090c1a 0x1c031402f800e 0xd600380668067) (w 0xbaa01bc0070119 0x1c05b4039800e 0xfe00380408077 0xa0a003c0070195)))) (q (q (q (w 0x10618984b11772 0x207422e87110b1d 0x188c13a804100b6 0x1b3c00c81270612) (w 0x17bc45380591c32 0xaa024c6070c12 0xae320856f0b5a 0x2c24185151b7d)) (q (w 0xdac1d78433024e 0x96c570871103a6 0x205c40e81950326 0xb744b884070eba) (w 0x292411f80490032 0x15743358059114e 0x18fc41c8df28033 0x10400f83090666))) (q (q (w 0x2b844f887111bfa 0x6441288231056 0xb2404040198aba 0xc8c04a828917ae) (w 0x3041408a211122 0x8a00fc031009a 0x15bc320802b0042 0xa2403a85ef0a16)) (q (w 0x1ac01d86b31506 0xc400f882313e2 0x13c060804d0032 0xcc1888281146e) (w 0x4a00cc0350012 0x3408980f901f6 0x337c17b8051026e 0x9e401680270072)))))) (q (q (q (q (w 0x1a340074013821e 0x39c5eb856f0592 0x1bc14483230c46 0x292444886d30d9e) (w 0x25cc40889e50182 0xdc140803300d2 0x12a007c0090032 0xcc021850b0006)) (q (w 0x1404f80050002 0x1e3a00cc009001e 0x12ec20783710ebe 0x36bc21a804d007e) (w 0x205c5708b650bfa 0x20443a288190fde 0x16fc02180330aa2 0x213c00e8086803f))) (q (q (w 0xbc034801f0062 0x15642318024803b 0x1cbc3c6801b002e 0x121c242830b06b6) (w 0xa44378263102a 0x64c00e80750006 0x13c24b83111642 0x20442fe850b146e)) (q (w 0x20643f7881716ca 0x1a42a8881b0f8a 0x3c02180330032 0xf9c0e7400f8012) (w 0x1f1400584e10ab2 0x204440d871f0e8a 0x104285847f102e 0xb74191835d0026)))) (q (q (q (w 0x1b4c51989a30612 0x24433588a71c32 0x32005c55d001e 0x2a0c283850b01de) (w 0x2e005882313e2 0x2c03a891f1be9 0x34c01e80450512 0x3c04883c50622)) (q (w 0x1341408a370066 0xc4043804f0182 0x132005c0810012 0x54001881719e6) (w 0x3c5228009000e 0xe00580050086 0x191c19180c11741 0x20c02380010502))) (q (q (w 0xb0432086490c06 0x2400383110186 0xc2c4800f0122 0x400480368003) (w 0x13423f87f28007 0x15443138811050a 0x400780690aba 0xcc00180430062)) (w 0x4404340038012 0x40018009001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h26 h32 h44 h48 h50 h52 h58 h59 h61 h64 h84 h90 h96 h107 h112 h114 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314682 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1057,Z1892,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z377 1),Z3970,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1261 121),(R u57 Z2078 57),Z2897⟩,⟨⟨Z612,Z4102,Z612,Z612⟩,(R u32 (R u26 Z1482 26) 32),(R Z2326 u125 125),Z3321⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R Z2805 u114 114)⟩,⟨⟨(R u26 Z431 26),Z3993,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1349,Z2161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4122,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1533 u90 90) u96 96),Z2363,Z3382⟩,⟨Z916,(R Z1743 u114 114),(R Z2642 u123 123),Z3672⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3917,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2833⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,(R u32 (R u26 Z1387 26) 32),(R u44 Z2232 44),Z3200⟩,⟨⟨(R u7 Z694 7),Z4155,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1571,Z2396,Z3446⟩,⟨(R u84 Z983 84),(R Z1797 u107 107),Z2703,Z3758⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u84 Z1196 84),(R u48 Z2019 48),Z2853⟩,⟨⟨(R Z576 u108 108),Z4068,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1455,(R Z2297 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z730 71),(R u32 Z1598 32),(R u57 (R u50 Z2496 50) 57),Z3547⟩,⟨Z1019,(R Z1850 u108 108),Z2742,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1069 6),(R Z1903 u69 69),(R u50 Z2771 50)⟩,⟨⟨Z391,Z3974,Z391,Z391⟩,(R u26 Z1286 26),Z2086,Z2907⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,Z1490,(R u48 Z2331 48),Z3328⟩,⟨(R u65 Z834 65),Z1687,Z2594,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3885,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R u70 Z1949 70),Z2809⟩,⟨⟨Z443,Z3997,Z443,Z443⟩,Z1365,(R (R Z2167 u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),(R Z4128 u107 107),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1537 32),(R Z2377 u112 112),Z3388⟩,⟨(R u84 Z926 84),Z1752,Z2678,Z3696⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3922,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z2837⟩,⟨⟨(R Z522 u107 107),(R Z4022 u107 107),(R Z522 u107 107),(R Z522 u107 107)⟩,(R u84 Z1409 84),(R u48 (R u44 Z2236 44) 48),(R Z3208 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4159,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1576,(R (R Z2429 u107 107) u112 112),Z3500⟩,⟨(R u84 Z991 84),(R u44 Z1804 44),Z2712,Z3764⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3951,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u26 Z1220 26) 57),Z2038,Z2857⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,Z1460,(R Z2302 u61 61),Z3291⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R u32 Z1612 32) u64 64),(R u57 Z2503 57),Z3566⟩,⟨Z1031,Z1860,(R Z2750 u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),(R u6 Z1918 6),Z2787⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u26 Z1294 26) u58 58),(R u121 Z2107 121),(R u57 Z2927 57)⟩,⟨⟨(R Z631 u69 69),Z4112,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 (R u26 Z1494 26) 32),Z2339,Z3339⟩,⟨Z845,(R u50 Z1705 50),(R (R Z2616 u52 52) u59 59),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1118 7),Z1958,Z2813⟩,⟨⟨(R Z468 u90 90),Z4006,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1373 u123 123),Z2181,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4134,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1541 32),(R u48 Z2383 48),Z3413⟩,⟨(R u84 Z933 84),Z1763,(R u84 Z2682 84),Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3932,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2841⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,(R (R Z1424 u90 90) u96 96),Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4163,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1582 u96 96),(R u48 Z2437 48),Z3517⟩,⟨(R u84 Z999 84),Z1832,(R Z2726 u61 61),Z3780⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3957,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),(R Z2061 u112 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z590,Z4079,Z590,Z590⟩,Z1468,Z2307,(R (R Z3313 u96 96) u112 112)⟩,⟨(R (R Z789 u96 96) u112 112),(R u1 Z1647 1),(R u121 Z2528 121),Z3575⟩,⟨Z1037,(R Z1875 u5 5),(R u50 Z2754 50),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1091 70),Z1926,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z412 65),Z3987,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1345 u59 59),(R u44 Z2119 44),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z644 6),Z4118,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2348,Z3375⟩,⟨(R (R Z896 u90 90) u114 114),Z1721,Z2632,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1126 7),(R u7 Z1968 7),Z2820⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R u26 Z1378 26),(R u44 Z2226 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,Z1546,(R u48 Z2388 48),Z3425⟩,⟨Z942,Z1778,(R u84 Z2692 84),Z3737⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3937,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1178 32),(R u71 Z2004 71),Z2846⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,(R Z1451 u61 61),Z2285,Z3245⟩,⟨⟨(R u71 Z723 71),Z4167,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1586,(R (R u48 Z2459 48) u64 64),Z3524⟩,⟨(R u84 Z1003 84),(R Z1846 u108 108),Z2733,Z3789⟩⟩,⟨⟨⟨Z368,Z3961,Z368,Z368⟩,(R u121 Z1255 121),(R u57 Z2067 57),Z2890⟩,⟨⟨(R Z602 u5 5),Z4086,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),Z2317,Z3317⟩,⟨(R u1 Z798 1),(R u1 Z1655 1),(R Z2537 u114 114),Z3591⟩,⟨Z1045,Z1884,(R u50 Z2759 50),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),Z1895,Z2767⟩,⟨⟨(R u1 Z379 1),Z3971,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1263 u90 90),(R u57 Z2080 57),Z2899⟩,⟨⟨Z616,(R Z4103 u107 107),Z616,Z616⟩,(R u32 Z1485 32),(R Z2327 u125 125),Z3323⟩,⟨(R u65 Z826 65),(R u65 Z1682 65),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3882,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R u70 Z1944 70),Z2806⟩,⟨⟨(R u26 Z433 26),Z3994,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1350,(R (R Z2164 u108 108) u122 122),Z3096⟩,⟨⟨Z656,(R Z4123 u107 107),Z656,Z656⟩,Z1534,Z2365,Z3384⟩,⟨(R Z919 u20 20),(R Z1744 u114 114),(R Z2644 u123 123),Z3683⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3918,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2834⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,(R u32 (R u26 Z1388 26) 32),(R u44 Z2233 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4156,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1572,Z2398,Z3454⟩,⟨(R u84 Z984 84),(R Z1798 u107 107),Z2704,Z3759⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u84 Z1202 84),(R u48 Z2025 48),Z2854⟩,⟨⟨(R Z577 u108 108),Z4071,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1456,(R Z2299 u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z732 71),(R (R u32 Z1609 32) u64 64),(R u57 (R u50 Z2497 50) 57),Z3550⟩,⟨Z1022,(R Z1851 u108 108),Z2745,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1073 6),(R Z1904 u69 69),Z2781⟩,⟨⟨(R u65 Z396 65),Z3975,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u26 Z1291 26) u58 58),(R u121 Z2096 121),Z2908⟩,⟨⟨Z625,Z4109,Z625,Z625⟩,Z1491,(R u48 Z2332 48),Z3331⟩,⟨(R u65 Z835 65),Z1693,Z2607,Z3620⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z1110,(R u70 Z1950 70),Z2810⟩,⟨⟨Z451,Z3998,Z451,Z451⟩,(R Z1370 u123 123),(R Z2168 u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),(R Z4129 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1538 32),(R Z2379 u112 112),Z3390⟩,⟨(R u84 Z928 84),Z1754,Z2679,Z3706⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u71 Z1993 71),Z2838⟩,⟨⟨(R Z524 u107 107),Z4023,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u84 Z1410 84),(R u48 (R u44 Z2240 44) 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4160,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1578,(R (R Z2430 u107 107) u112 112),Z3501⟩,⟨(R u84 Z992 84),Z1826,(R Z2721 u61 61),Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3952,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u26 Z1223 26) 57),Z2043,Z2859⟩,⟨⟨Z583,Z4075,Z583,Z583⟩,Z1462,Z2303,Z3292⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R u32 Z1613 32) u64 64),(R u57 Z2505 57),Z3568⟩,⟨Z1032,Z1866,(R Z2751 u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1079,(R u6 Z1923 6),Z2788⟩,⟨⟨(R u65 Z408 65),Z3979,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R u26 Z1295 26) u58 58),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z633,(R Z4113 u107 107),Z633,Z633⟩,(R u26 Z1499 26),(R u48 Z2341 48),Z3341⟩,⟨(R u50 (R u26 Z854 26) 50),(R u50 Z1707 50),(R (R Z2618 u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1120 7),(R u7 Z1962 7),Z2815⟩,⟨⟨(R Z472 u90 90),Z4007,(R Z472 u90 90),(R Z472 u90 90)⟩,(R Z1374 u123 123),(R Z2196 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4135,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1543 32),(R u48 Z2384 48),Z3415⟩,⟨Z935,Z1768,(R u84 Z2683 84),Z3721⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3933,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u71 Z2000 71),Z2843⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,Z1428,Z2278,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4164,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1583 u96 96),(R u48 (R u44 Z2442 44) 48),Z3519⟩,⟨(R u84 Z1000 84),Z1837,Z2727,Z3784⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3958,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R Z2062 u112 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z596,(R Z4080 u107 107),Z596,Z596⟩,Z1471,Z2309,(R (R Z3314 u96 96) u112 112)⟩,⟨(R (R Z791 u96 96) u112 112),(R u1 Z1649 1),(R u121 Z2529 121),Z3577⟩,⟨Z1039,Z1880,Z2755,Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,(R u70 Z1093 70),(R u70 Z1935 70),(R Z2801 u114 114)⟩,⟨⟨Z417,Z3988,Z417,Z417⟩,(R Z1346 u59 59),Z2124,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z648 6),Z4119,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1528 u90 90) u96 96),Z2360,Z3376⟩,⟨Z898,Z1724,Z2636,Z3663⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3912,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2821⟩,⟨⟨Z490,Z4012,Z490,Z490⟩,(R u26 Z1379 26),(R u48 (R u44 Z2228 44) 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z686,Z4139,Z686,Z686⟩,Z1547,(R u48 Z2390 48),Z3427⟩,⟨Z950,Z1784,(R u84 Z2693 84),Z3739⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3938,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1186 u20 20),Z2005,Z2847⟩,⟨⟨Z556,Z4065,Z556,Z556⟩,(R Z1452 u61 61),Z2287,Z3246⟩,⟨(R u71 Z726 71),(R u32 Z1592 32),Z2488,Z3531⟩,⟨Z1004,(R Z1847 u108 108),Z2736,Z3792⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3962,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1257 121),(R u57 Z2070 57),Z2893⟩,⟨⟨Z607,Z4087,Z607,Z607⟩,(R Z1479 u125 125),Z2320,Z3318⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),(R u50 Z2548 50),Z3593⟩,⟨Z1048,Z1886,(R u50 Z2760 50),Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1063 6),(R Z1900 u69 69),Z2768⟩,⟨⟨(R u1 Z383 1),Z3972,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u26 Z1271 26),(R u57 Z2081 57),Z2903⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R u26 Z1487 26),(R Z2328 u125 125),Z3325⟩,⟨(R u65 Z830 65),(R u65 Z1684 65),(R (R u50 Z2566 50) u58 58),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3883,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1946 70),Z2807⟩,⟨⟨(R u26 Z437 26),(R Z3995 u107 107),(R u26 Z437 26),(R u26 Z437 26)⟩,Z1353,(R Z2165 u108 108),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z4126 u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1535 32),Z2372,Z3385⟩,⟨(R Z921 u20 20),(R Z1745 u114 114),(R Z2645 u123 123),Z3689⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3919 u107 107),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),Z1979,Z2835⟩,⟨⟨Z506,Z4020,Z506,Z506⟩,(R u26 Z1391 26),(R u48 (R u44 Z2234 44) 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4157,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1573,Z2422,Z3460⟩,⟨(R u84 Z985 84),Z1799,Z2707,Z3762⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3949,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u96 96),(R u48 Z2028 48),Z2855⟩,⟨⟨(R Z578 u108 108),Z4072,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1457,(R Z2300 u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨Z735,(R (R u32 Z1610 32) u64 64),(R u57 Z2499 57),Z3563⟩,⟨(R Z1025 u5 5),Z1852,(R Z2747 u125 125),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),Z1905,Z2782⟩,⟨⟨(R u65 Z399 65),Z3976,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u26 Z1292 26) u58 58),(R u121 Z2098 121),Z2909⟩,⟨⟨(R Z627 u69 69),Z4110,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 (R u26 Z1492 26) 32),(R u48 Z2333 48),Z3333⟩,⟨(R u65 Z837 65),(R u50 Z1699 50),Z2610,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z2811⟩,⟨⟨Z454,Z4003,Z454,Z454⟩,(R Z1371 u123 123),(R (R Z2169 u108 108) u122 122),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u70 Z670 70),(R Z4130 u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1539 32),(R Z2381 u112 112),Z3403⟩,⟨(R u84 Z929 84),Z1757,(R u84 Z2680 84),Z3710⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3930,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u71 Z1994 71),Z2839⟩,⟨⟨(R Z525 u107 107),Z4026,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1411,(R u48 (R u44 Z2241 44) 48),Z3211⟩,⟨⟨(R u7 Z706 7),Z4161,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1579,(R (R Z2431 u107 107) u112 112),Z3503⟩,⟨(R u84 Z995 84),Z1828,(R Z2722 u61 61),Z3776⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3955,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u26 Z1225 26) 57),Z2049,Z2869⟩,⟨⟨Z584,Z4076,Z584,Z584⟩,Z1465,Z2304,Z3295⟩,⟨(R u48 (R u32 Z758 32) 48),Z1640,(R u57 Z2506 57),Z3572⟩,⟨Z1034,Z1869,(R Z2752 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),(R u6 Z1924 6),Z2793⟩,⟨⟨(R u65 Z409 65),Z3980,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1322,(R Z2112 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4114,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1500 26),(R u48 Z2343 48),Z3372⟩,⟨(R u50 (R u26 Z863 26) 50),(R u50 Z1710 50),(R (R Z2619 u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1122 7),(R u7 Z1965 7),Z2817⟩,⟨⟨Z474,Z4008,Z474,Z474⟩,Z1375,(R u48 (R u44 Z2224 44) 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4136,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1544 32),(R u48 Z2385 48),Z3417⟩,⟨Z937,Z1773,Z2690,Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3934,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,(R u71 Z2002 71),Z2844⟩,⟨⟨(R u44 Z531 44),Z4030,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1436,Z2281,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4165,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1584 u96 96),(R u48 (R u44 Z2446 44) 48),Z3521⟩,⟨(R u84 Z1001 84),Z1838,Z2729,Z3786⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3959 u107 107),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),(R Z2063 u112 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,(R Z1476 u125 125),Z2311,(R (R Z3315 u96 96) u112 112)⟩,⟨Z792,(R u1 Z1650 1),(R u121 Z2531 121),Z3579⟩,⟨Z1041,Z1881,Z2757,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3879,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1938 70),(R Z2802 u114 114)⟩,⟨⟨Z421,Z3991,Z421,Z421⟩,(R Z1347 u59 59),(R u44 Z2128 44),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4120,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1529 u90 90) u96 96),Z2361,Z3378⟩,⟨Z911,Z1730,Z2639,Z3665⟩⟩,⟨⟨⟨Z189,Z3915,Z189,Z189⟩,(R u7 Z1129 7),(R u7 Z1974 7),Z2823⟩,⟨⟨Z493,Z4013,Z493,Z493⟩,(R u32 Z1381 32),(R u48 (R u44 Z2229 44) 48),Z3198⟩,⟨⟨(R u7 Z688 7),Z4153,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1553,(R u48 Z2392 48),Z3441⟩,⟨(R u84 Z981 84),(R Z1794 u107 107),(R Z2694 u114 114),Z3741⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u84 Z1190 84),Z2011,Z2849⟩,⟨⟨Z567,Z4066,Z567,Z567⟩,(R Z1453 u61 61),Z2289,Z3247⟩,⟨(R u71 Z727 71),(R u32 Z1593 32),(R u57 (R u50 Z2490 50) 57),Z3545⟩,⟨Z1013,Z1848,Z2738,Z3801⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3967,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1258 121),(R u57 Z2074 57),Z2894⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,(R Z1480 u125 125),(R Z2323 u125 125),Z3319⟩,⟨(R u1 Z806 1),(R u65 Z1673 65),(R u50 Z2551 50),Z3596⟩,⟨(R Z1051 u69 69),Z1889,(R u50 Z2764 50),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1067 6),(R Z1901 u69 69),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z386 1),Z3973,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u26 Z1274 26),(R u57 Z2083 57),Z2906⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,(R u26 Z1488 26),Z2329,Z3327⟩,⟨(R u65 Z832 65),(R u65 Z1685 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3884,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1947 70),Z2808⟩,⟨⟨(R u26 Z440 26),(R Z3996 u107 107),(R u26 Z440 26),(R u26 Z440 26)⟩,Z1354,(R (R Z2166 u108 108) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),(R Z4127 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1536 32),Z2374,Z3386⟩,⟨(R u84 Z925 84),Z1746,(R Z2646 u123 123),Z3690⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3920 u107 107),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1148 71),(R u71 Z1988 71),Z2836⟩,⟨⟨Z512,Z4021,Z512,Z512⟩,(R u32 Z1394 32),(R u48 (R u44 Z2235 44) 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4158,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1575,Z2424,Z3498⟩,⟨(R u84 Z986 84),Z1800,Z2710,Z3763⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3950,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1216,Z2034,Z2856⟩,⟨⟨(R Z579 u108 108),Z4073,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1459,(R Z2301 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨Z739,(R (R u32 Z1611 32) u64 64),(R u57 Z2502 57),Z3564⟩,⟨(R Z1027 u5 5),Z1857,(R Z2748 u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2783⟩,⟨⟨(R u65 Z402 65),Z3977,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u26 Z1293 26) u58 58),(R u121 Z2100 121),Z2910⟩,⟨⟨(R Z628 u69 69),Z4111,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u26 Z1493 26) 32),Z2335,Z3335⟩,⟨Z840,(R u50 Z1701 50),(R (R Z2615 u52 52) u59 59),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),Z1952,Z2812⟩,⟨⟨Z460,Z4004,Z460,Z460⟩,(R Z1372 u123 123),(R u44 Z2175 44),Z3158⟩,⟨⟨(R u70 Z673 70),(R Z4131 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1540 32),Z2382,Z3412⟩,⟨(R u84 Z931 84),Z1760,Z2681,Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3931,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2840⟩,⟨⟨(R Z526 u107 107),Z4027,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u84 Z1421 84),(R u48 (R u44 Z2242 44) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z709,Z4162,Z709,Z709⟩,(R Z1581 u96 96),(R (R Z2433 u107 107) u112 112),Z3505⟩,⟨(R u84 Z998 84),Z1829,(R Z2725 u61 61),Z3778⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3956,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2059 u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z587,Z4078,Z587,Z587⟩,Z1466,Z2306,Z3301⟩,⟨Z766,(R u1 Z1644 1),(R u121 Z2525 121),Z3574⟩,⟨Z1035,(R Z1874 u5 5),Z2753,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),(R u6 Z1925 6),Z2794⟩,⟨⟨(R u65 Z411 65),Z3986,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1344 u59 59),Z2117,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z642 6),Z4117,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,(R u48 Z2345 48),Z3373⟩,⟨(R u84 Z872 84),Z1715,Z2627,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1967 7),Z2818⟩,⟨⟨Z480,Z4009,Z480,Z480⟩,(R u32 (R u26 Z1376 26) 32),(R u44 Z2225 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4137,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1545,(R u48 Z2386 48),Z3424⟩,⟨Z939,Z1775,(R u84 Z2691 84),Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3936,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1172 32),(R u71 Z2003 71),Z2845⟩,⟨⟨(R u44 Z543 44),Z4031,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1450 u61 61),Z2283,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z721 71),Z4166,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1585 u96 96),(R u48 (R u44 Z2448 44) 48),Z3522⟩,⟨(R u84 Z1002 84),Z1841,Z2730,Z3787⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3960 u107 107),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),Z2064,Z2887⟩,⟨⟨(R Z601 u5 5),Z4085,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1477 u125 125),Z2315,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u1 Z795 1),(R u1 Z1653 1),(R u121 Z2532 121),Z3589⟩,⟨Z1043,Z1883,(R u50 Z2758 50),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R Z2804 u114 114)⟩,⟨⟨(R u26 Z424 26),Z3992,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1348 u59 59),(R Z2142 u58 58),Z3052⟩,⟨⟨(R u6 Z651 6),Z4121,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1530 u90 90) u96 96),Z2362,Z3380⟩,⟨Z913,(R Z1742 u114 114),(R Z2641 u123 123),Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3916,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z2824⟩,⟨⟨Z495,Z4014,Z495,Z495⟩,(R u32 Z1382 32),(R u48 (R u44 Z2230 44) 48),Z3199⟩,⟨⟨(R u7 Z691 7),Z4154,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1560,Z2394,Z3443⟩,⟨(R u84 Z982 84),(R Z1796 u107 107),Z2700,Z3756⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,Z2017,Z2850⟩,⟨⟨(R Z575 u108 108),(R Z4067 u107 107),(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1454 u61 61),Z2294,Z3257⟩,⟨(R u71 Z729 71),(R u32 Z1595 32),(R u57 (R u50 Z2493 50) 57),Z3546⟩,⟨Z1017,(R Z1849 u108 108),Z2739,Z3803⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3968,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1260 121),(R u57 Z2076 57),Z2896⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,Z1481,(R Z2325 u125 125),Z3320⟩,⟨(R u1 Z811 1),(R u65 Z1676 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3611⟩,⟨(R Z1053 u69 69),Z1890,(R u50 Z2765 50),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
