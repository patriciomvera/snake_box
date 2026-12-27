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
private def s2314103 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 117661166649416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217821735768159698950) (lf 195720318058532)) (node (node (lf 1695919) (lf 3359083) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 14832771277) (lf 8389500973)) (node (node (lf 6715326495144419672198) (lf 15435874309) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 8117540287063797563540) (lf 8892402629997261095088)) (node (node (lf 1319071) (lf 16912621692) (lf 1319071) (lf 1319071)) (lf 140200551866543) (lf 14832853149) (lf 3260675))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 119861129461846) (lf 128105521160357) (lf 128105521160357)) (lf 1477220814650114056) (lf 136905372803303)) (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 16040714443) (lf 62129856929871)) (node (node (lf 88520954912905) (lf 11274616839) (lf 88520954912905) (lf 88520954912905)) (lf 11584834534455804051498) (lf 14564384981) (lf 3080313)) (node (node (lf 2617548835) (lf 17046896664) (lf 2617548835) (lf 2617548835)) (lf 1441185969645944864) (lf 2089175) (lf 3260685))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 8560262142083443769480) (lf 61030211084331)) (node (node (lf 46732801122323) (lf 3391869) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 5839167571) (lf 140203907735727)) (node (node (lf 120409073901723) (lf 15704342535) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 16711885001) (lf 208915598639164)) (node (node (lf 29140078338083) (lf 13422362676) (lf 29140078338083) (lf 29140078338083)) (lf 14161633475) (lf 2105553) (lf 3424537))) (node (node (node (lf 1417349) (lf 3490139) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 47830433718291) (lf 11274616837) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 14698569923) (lf 62129856946225)) (node (node (lf 12684861595) (lf 12483436602) (lf 12684861595) (lf 12684861595)) (lf 103916332482716) (lf 14698504347) (lf 141304359002361)) (node (node (lf 56628540153895) (lf 128655075131446) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 7181459523) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 1612349146651181094)) (node (node (lf 270353) (lf 3342701) (lf 270353) (lf 270353)) (lf 7449468967) (lf 15906611405) (lf 132507057873069)) (node (node (lf 1253401) (lf 16107044869) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 990910679573102740) (lf 811091)) (node (node (lf 12819095703) (lf 10200973336) (lf 12819095703) (lf 12819095703)) (lf 860289795624386718) (lf 14832804045) (lf 3416479))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 136353804124246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 110514274869385) (lf 136904835915945)) (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 1712209) (lf 61030076833871)) (node (node (lf 7969822186296669536392) (lf 12214255623) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559979) (lf 14564384969) (lf 141303956185273)) (node (node (lf 3422871587) (lf 109962437656616) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 17114554583) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3473749) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 138554169589866) (lf 129204361715875) (lf 129204361715875)) (lf 58829979623499) (lf 131407546245347)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 6107619411) (lf 140203773485263)) (node (node (lf 981886983818403986) (lf 16643981319) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 9150562459341049888920) (lf 141304224653501)) (node (node (lf 3557105701) (lf 15435874356) (lf 3557105701) (lf 3557105701)) (lf 4899512387) (lf 17248755921) (lf 3162395))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 7315497035) (lf 62129722712109)) (node (node (lf 47830836371475) (lf 12214255621) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674136010772) (lf 51132995624981) (lf 1657386792662171696)) (node (node (lf 12684861589) (lf 14362484822) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 68725718605909) (lf 17249067257)) (node (node (lf 88859811084653856798556166) (lf 17047142454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 954875284611965060) (lf 15504007331) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508168) (lf 117661971955796) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8486430125394151096454) (lf 128108608643271)) (node (node (lf 1319057) (lf 3309935) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 7449747535) (lf 139104396091565)) (node (node (lf 1261025489527685140) (lf 16912449541) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297257) (lf 188022327492630) (lf 1859795)) (node (node (lf 2214846489) (lf 116558433779736) (lf 2214846489) (lf 2214846489)) (lf 1144019320927797406) (lf 16980353181) (lf 3547567))) (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (lf 91882494582086001678942224) (lf 12396576851988690042896) (lf 132507192090855)) (node (node (lf 50029859676187) (lf 13422878792) (lf 50029859676187) (lf 50029859676187)) (lf 103916399583387) (lf 119311441666201) (lf 140754200363192)) (node (node (lf 12013854883) (lf 126455112319016) (lf 12013854883) (lf 12013854883)) (lf 97322144410151951708749891) (lf 17114521759) (lf 3326223))) (node (node (node (lf 368645) (lf 3408215) (lf 368645) (lf 368645)) (node (lf 1053937981860438178) (lf 17047617648) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206509478091) (lf 130307900334251)) (node (node (lf 86321931657363) (lf 1089543) (lf 86321931657363) (lf 86321931657363)) (lf 12282388643) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 1946378261) (lf 2080903) (lf 1946378261) (lf 1946378261)) (lf 8389107765) (lf 1558296054712647754) (lf 1153060608667254972)) (node (node (lf 92370051022980) (lf 16912449588) (lf 92370051022980) (lf 92370051022980)) (lf 46734412161093) (lf 1859683) (lf 3244321))) (node (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 6241755205) (lf 68726792478797)) (node (node (lf 100615582834835) (lf 13422362629) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711974) (lf 1531274456545771540) (lf 141303419347177)) (node (node (lf 1302559) (lf 15436226662) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 68725718556749) (lf 17249050865)) (node (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (lf 47834058006599) (lf 7315677253) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 97318121824393) (lf 131955623329876) (lf 97318121824393) (lf 97318121824393)) (lf 44535120453701) (lf 1071984270166999206)) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 14027448519) (lf 1135037413930401964)) (node (node (lf 88520954929301) (lf 1187847) (lf 88520954929301) (lf 88520954929301)) (lf 136351858475176) (lf 14430134471) (lf 2039929)) (node (node (lf 10805829785) (lf 128653061865496) (lf 10805829785) (lf 10805829785)) (lf 4094042145) (lf 1794255) (lf 3227913))) (node (node (node (lf 1237127) (lf 3342667) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 17047437402) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443769540) (lf 1080992019110232232)) (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 16174948557) (lf 140203907735783)) (node (node (lf 10404224882845128286226) (lf 14630469639) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221082) (lf 14564368537) (lf 2072701)) (node (node (lf 8338730055520019054755) (lf 138549740404776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235326147) (lf 2105565) (lf 3195157))) (node (node (node (lf 1286289) (lf 3539287) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 129206509461699) (lf 1071986469458690218)) (node (node (lf 702645114753925252) (lf 1089553) (lf 702645114753925252) (lf 702645114753925252)) (lf 837769598262853778) (lf 14295916691) (lf 9372026984762097385646)) (node (node (lf 4093878293) (lf 426001) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 14832853195) (lf 141304358887615)) (node (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 97926090784102505085681668) (lf 811043) (lf 3162407))) (node (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 13758980293) (lf 7584194605)) (node (node (lf 118209782161559) (lf 14362001413) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091763) (lf 121510599237781) (lf 132506789224625)) (node (node (lf 2080595991) (lf 16107315312) (lf 2080595991) (lf 2080595991)) (lf 11732412989545260630046) (lf 12839492372788570325020) (lf 3187075)) (node (node (lf 100617059360931) (lf 136351925076026) (lf 100617059360931) (lf 100617059360931)) (lf 56630151012419) (lf 195720318304324) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3408183) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 119860189937736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007083520195) (lf 1892455)) (node (node (lf 927837191354318982) (lf 3391851) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 7895918115861830975622) (lf 15436128358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 990910679573217428) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 2080785) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 139103053766869) (lf 3293443))) (node (node (node (lf 303109) (lf 3457347) (lf 303109) (lf 303109)) (node (lf 128105521225897) (lf 126458199326806) (lf 128105521225897) (lf 128105521225897)) (lf 1477224663142154248) (lf 132506789404873)) (node (node (lf 82814444134824463330082835) (lf 3424627) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 1695943) (lf 62129856929839)) (node (node (lf 101715631349909) (lf 11275395112) (lf 101715631349909) (lf 101715631349909)) (lf 11584834534455804051482) (lf 119311441764553) (lf 3080313)) (node (node (lf 2885984291) (lf 11274715176) (lf 2885984291) (lf 2885984291)) (lf 175926021586976) (lf 1761439) (lf 3293453))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 17047535718) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443753096) (lf 13355938164705535475786)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 6107603027) (lf 140203773485287)) (node (node (lf 120409073868947) (lf 15704580202) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 14564270233) (lf 1711436585126035516)) (node (node (lf 3557072931) (lf 14227767348) (lf 3557072931) (lf 3557072931)) (lf 8338874188302428700867) (lf 1712289) (lf 3473689))) (node (node (node (lf 1679493) (lf 3277149) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 1053962173398221003) (lf 7584194667)) (node (node (lf 47830836387863) (lf 11275378728) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125476) (lf 14698569875) (lf 62129856716849)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 138551150198956) (lf 990912328639266970) (lf 141304359002353)) (node (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (lf 918844288368394372) (lf 7181459491) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 401425) (lf 3162479) (lf 401425) (lf 401425)) (lf 7449600047) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 18143619768341) (lf 16107217008) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 1761367) (lf 811059)) (node (node (lf 1302679) (lf 100065759117336) (lf 1302679) (lf 1302679)) (lf 1144019321196298414) (lf 16980353237) (lf 3449251))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 138552827412566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455614601) (lf 128108608430249)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 62127843434573) (lf 61030076833839)) (node (node (lf 7969822190145161576584) (lf 12214919222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559963) (lf 16711885015) (lf 141303956054201)) (node (node (lf 6644129827) (lf 116559507521576) (lf 6644129827) (lf 6644129827)) (lf 5033730115) (lf 17114554575) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 3490133) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 17047568490) (lf 129205167055019) (lf 129205167055019)) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 5839151171) (lf 140203773485231)) (node (node (lf 981886983952621714) (lf 16644104312) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860077) (lf 1794139) (lf 140754468831452)) (node (node (lf 3557138469) (lf 15704342580) (lf 3557138469) (lf 3557138469)) (lf 46734412128323) (lf 17248755873) (lf 3277083))) (node (node (node (lf 918828892453732484) (lf 3375461) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 5436448837) (lf 8389501035)) (node (node (lf 47832446984211) (lf 12214902838) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 46734814781461) (lf 1657386792661942320)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 4228341815) (lf 51133398294557) (lf 17249067249)) (node (node (lf 88859811120685952352403462) (lf 109963645616186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 15772442819) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 119860995244116) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8486466157489772093574) (lf 128108608413863)) (node (node (lf 1450129) (lf 3342703) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 5302214727) (lf 1135039063399416012)) (node (node (lf 1261021641035644936) (lf 16912523388) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297241) (lf 1540278906820018198) (lf 1859763)) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (lf 4228358193) (lf 139103053717709) (lf 3383707))) (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 131956025983066) (lf 58827831877675) (lf 58827831877675)) (lf 128107668906181) (lf 136904835670185)) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 12396716465226540220432) (lf 140203907735787)) (node (node (lf 50031738724379) (lf 14228185172) (lf 50031738724379) (lf 50031738724379)) (lf 105015911276699) (lf 136903762043033) (lf 140754200232120)) (node (node (lf 15235080355) (lf 128654135607336) (lf 15235080355) (lf 15235080355)) (lf 13356277955) (lf 1144034166482518174) (lf 3391763))) (node (node (node (lf 368669) (lf 3424599) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (lf 120410282221763) (lf 131407411962027)) (node (node (lf 117108257235091) (lf 1106053) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 14430150867) (lf 9372026984762366017710)) (node (node (lf 2214830101) (lf 10201735192) (lf 2214830101) (lf 2214830101)) (lf 8389107757) (lf 12765561280206010400794) (lf 139104060407996)) (node (node (lf 94569074278532) (lf 2080820) (lf 94569074278532) (lf 94569074278532)) (lf 5167980613) (lf 843875) (lf 3277089))) (node (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 7315497029) (lf 68726792478765)) (node (node (lf 118207768879251) (lf 13422862408) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711958) (lf 1531270608053633044) (lf 132507057856721)) (node (node (lf 2214846491) (lf 15704342545) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 68725718556701) (lf 17249018097)) (node (node (lf 100617059377319) (lf 126456320278586) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 7315677221) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 1044962122311188646)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 1712335) (lf 1135039063399170220)) (node (node (lf 101715094462613) (lf 1105937) (lf 101715094462613) (lf 101715094462613)) (lf 136351858475160) (lf 14430134423) (lf 3080313)) (node (node (lf 10805813401) (lf 131951596797976) (lf 10805813401) (lf 10805813401)) (lf 1441185969645944864) (lf 2089179) (lf 3178765))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7969930299079227113608) (lf 1117020816129196200)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328720) (lf 16174948553) (lf 132507192058063)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 136903762026697) (lf 68726792364093)) (node (node (lf 1351717) (lf 17047027752) (lf 1351717) (lf 1351717)) (lf 13624729795) (lf 1810593) (lf 3277077))) (node (node (node (lf 1417361) (lf 3359067) (lf 1417361) (lf 1417361)) (lf 3288703013) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 954848892909928580) (lf 1187973) (lf 954848892909928580) (lf 954848892909928580)) (lf 33538661834789) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 6241361941) (lf 1187892) (lf 6241361941) (lf 6241361941)) (lf 95509714816837451367415836) (lf 14832853147) (lf 17249067199)) (node (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 112713432342723) (lf 7181492323) (lf 3211559))) (node (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 14832738507) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 14362386518) (lf 100615985488019) (lf 100615985488019)) (lf 101717107957927) (lf 119311307415701) (lf 141303419117745)) (node (node (lf 4228112407) (lf 16643981329) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 14832853205) (lf 3195139)) (node (node (lf 127005338427555) (lf 138550948364346) (lf 127005338427555) (lf 127005338427555)) (lf 56630687883331) (lf 195720318304292) (lf 3473717))))) (node (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 8486322021408760414342) (lf 126457259802696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 1187857) (lf 3441003) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 14832738501) (lf 139104396091627)) (node (node (lf 7896026205551489900678) (lf 15704342533) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530086) (lf 972894631594852500) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 2080913) (lf 12819095707) (lf 12819095707)) (lf 140200551833775) (lf 139103053766861) (lf 3318163))) (node (node (node (lf 565253) (lf 3178821) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 128657222615126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142137864) (lf 132506789404841)) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 16040714439) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 425991) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584825526706189451290) (lf 136903762043093) (lf 3080313)) (node (node (lf 3422855203) (lf 100066832859176) (lf 3422855203) (lf 3422855203)) (lf 175925887369248) (lf 2089167) (lf 3326221))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (lf 1663051) (lf 13355938164705535475754)) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 5704933443) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 16107044871) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107771) (lf 16711884953) (lf 1711436585126035516)) (node (node (lf 29140078370853) (lf 14362001460) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 2105505) (lf 3490073))) (node (node (node (lf 1417373) (lf 3342685) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 1053962173398212802) (lf 68727060930667)) (node (node (lf 47832447000599) (lf 425989) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125460) (lf 8043744303020015894674) (lf 62129722499121)) (node (node (lf 10805813397) (lf 14228267092) (lf 10805813397) (lf 10805813397)) (lf 138551150198940) (lf 1810525) (lf 17249067261)) (node (node (lf 56628540203047) (lf 136351656640566) (lf 56628540203047) (lf 56628540203047)) (lf 954873085387358340) (lf 15772475619) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 138551887888456) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127008023109831) (lf 1612345298024710182)) (node (node (lf 663569) (lf 3211631) (lf 663569) (lf 663569)) (lf 11879702699) (lf 1695823) (lf 139104127639725)) (node (node (lf 13745439023113) (lf 16643981317) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 188022327492678) (lf 679987)) (node (node (lf 1564831) (lf 102264782405656) (lf 1564831) (lf 1564831)) (lf 1144019321196298398) (lf 14832803997) (lf 3482023))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 17047404630) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906183) (lf 136905372803273)) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (lf 7583703085) (lf 62127843434569) (lf 13503521126143398363182)) (node (node (lf 7969822190145161560200) (lf 12482723847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648939) (lf 14564384921) (lf 136904835801273)) (node (node (lf 11476967587) (lf 117659019165736) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 17114554527) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 3539285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 83418980732527781374738436) (lf 57349) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 5839151123) (lf 140203773452495)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 4094074925) (lf 51133398278171) (lf 140754468831420)) (node (node (lf 88253503491431971867082756) (lf 16107044916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5167947843) (lf 17248690337) (lf 3178785))) (node (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (lf 11879686309) (lf 6241787981) (lf 7315742797)) (node (node (lf 47832447049751) (lf 12482723845) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 51132995510293) (lf 1657386792527724592)) (node (node (lf 14832607389) (lf 14630920282) (lf 14832607389) (lf 14832607389)) (lf 4228341807) (lf 68725718605901) (lf 141304224751857)) (node (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 47833655337027) (lf 15772442787) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 1712273) (lf 3375473) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 7449731147) (lf 1135039063399415980)) (node (node (lf 1261025489527685128) (lf 2080773) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614182553) (lf 188022327394326) (lf 1728691)) (node (node (lf 10625473221738958618640) (lf 119856968712216) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228358177) (lf 139103053717661) (lf 3178761))) (node (node (node (lf 581639) (lf 3457353) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 136354072559706) (lf 58827831894059) (lf 58827831894059)) (lf 128106595131529) (lf 1117024664621465800)) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849705) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 50031738740763) (lf 14362001415) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 14564368585) (lf 136904768684216)) (node (node (lf 12013887651) (lf 131952670539816) (lf 12013887651) (lf 12013887651)) (lf 13624713411) (lf 1810649) (lf 3490067))) (node (node (node (lf 630829) (lf 3473751) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 17047683192) (lf 3288703019) (lf 3288703019)) (lf 129206375243971) (lf 129207851638955)) (node (node (lf 117108525670547) (lf 139269) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 4093911069) (lf 11274616849) (lf 4093911069) (lf 4093911069)) (lf 8389107741) (lf 1558296054712647706) (lf 1153060608667254972)) (node (node (lf 94569275629700) (lf 102266795671606) (lf 94569275629700) (lf 94569275629700)) (lf 5704851525) (lf 876643) (lf 3178789))) (node (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 7315628109) (lf 8389533805)) (node (node (lf 100615985504407) (lf 14227767301) (lf 100615985504407) (lf 100615985504407)) (lf 1396146124410372118) (lf 12544200348022960848916) (lf 141303419347121)) (node (node (lf 2214846487) (lf 15704662122) (lf 2214846487) (lf 2214846487)) (lf 34638576148527) (lf 12839352759550854397980) (lf 1157564759124410608)) (node (node (lf 127005338443943) (lf 128655343566906) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 6644342821) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 138552693194836) (lf 101716705222821) (lf 101716705222821)) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 13893198023) (lf 1957999)) (node (node (lf 101715094462601) (lf 1187975) (lf 101715094462601) (lf 101715094462601)) (lf 136351858360472) (lf 14430036119) (lf 3080313)) (node (node (lf 725166411895472272) (lf 136349643374616) (lf 725166411895472272) (lf 725166411895472272)) (lf 175926021685296) (lf 1794207) (lf 3195149))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 131956831289446) (lf 96218878664867) (lf 96218878664867)) (lf 8560226109437932765320) (lf 1117024664621220008)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 15435874311) (lf 102814874558611) (lf 102814874558611)) (lf 846779546229620890) (lf 119311307448473) (lf 208915598770268)) (node (node (lf 29139809902627) (lf 12214255668) (lf 29139809902627) (lf 29139809902627)) (lf 14161600707) (lf 1777873) (lf 3162391))) (node (node (node (lf 1679505) (lf 3391835) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 129207314768067) (lf 1062978719843958954)) (node (node (lf 954848893111279748) (lf 10200743941) (lf 954848893111279748) (lf 954848893111279748)) (lf 33538661834773) (lf 14430134467) (lf 1974385)) (node (node (lf 6241624093) (lf 12215001142) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 14698569931) (lf 17114718399)) (node (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (lf 117111478853827) (lf 6913024067) (lf 3227943))) (node (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 15906480331) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 14630469637) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 16644186232) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 14832853197) (lf 3219847)) (node (node (lf 127005875298467) (lf 17047175226) (lf 127005875298467) (lf 127005875298467)) (lf 56630687948871) (lf 195719646969892) (lf 3506485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 128656283091016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007486189767) (lf 1612349146651181126)) (node (node (lf 139273) (lf 3457387) (lf 139273) (lf 139273)) (lf 4228243495) (lf 15906480325) (lf 132507057873101)) (node (node (lf 7896026205551422750854) (lf 15704563818) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530070) (lf 990909030104334484) (lf 9445818463007429755056)) (node (node (lf 1302683) (lf 92369177608216) (lf 1302683) (lf 1302683)) (lf 140200551833759) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 131955757547606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 1958095) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 1105972) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834533905444192282) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 2886000675) (lf 102265856147496) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 2089119) (lf 3162383))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (lf 50033081294923) (lf 13355929156955920744490)) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 5704933395) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 16107233392) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 136903761928345) (lf 141304224653533)) (node (node (lf 3020234789) (lf 14630469684) (lf 3020234789) (lf 3020234789)) (lf 46734143692867) (lf 14832836817) (lf 3522841))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 1679437) (lf 62129722712141)) (node (node (lf 30238650327059) (lf 1089588) (lf 30238650327059) (lf 30238650327059)) (lf 1387137825643986964) (lf 1744981) (lf 1657386792662171728)) (node (node (lf 12684894365) (lf 14362001425) (lf 12684894365) (lf 12684894365)) (lf 138551150084252) (lf 51133398294605) (lf 141304358969585)) (node (node (lf 88858040197222780681601030) (lf 138550679928886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 954875284410613892) (lf 15504007363) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 1333088032240467976) (lf 17047289928) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7896134315035445444742) (lf 1612349146650951718)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 5436465223) (lf 139104396091597)) (node (node (lf 18143619768329) (lf 16644087928) (lf 18143619768329) (lf 18143619768329)) (lf 101717107875993) (lf 1540278906820018198) (lf 203416228479026)) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 16980353229) (lf 3514795))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 126458467762266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125705) (lf 136905372803241)) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 62127843418185) (lf 13503516619794991923246)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 11476983971) (lf 119858042454056) (lf 11476983971) (lf 11476983971)) (lf 6644392003) (lf 17114521807) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175328513094859710530) (lf 130307900334283)) (node (node (lf 83418980840616371454885892) (lf 1105925) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550856883) (lf 6107586627) (lf 140203773452463)) (node (node (lf 2214830107) (lf 2080775) (lf 2214830107) (lf 2214830107)) (lf 4094074909) (lf 51133398212635) (lf 140754468700348)) (node (node (lf 774711505958748292) (lf 16643981364) (lf 774711505958748292) (lf 774711505958748292)) (lf 5704818755) (lf 1153042465383121056) (lf 3211553))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 7315529805) (lf 7315742765)) (node (node (lf 84023517438318590189256710) (lf 12483338298) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579116744491030) (lf 1531274456545771588) (lf 132507192074449)) (node (node (lf 8117414157133615939732) (lf 15435874321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341791) (lf 68725718605853) (lf 17249050873)) (node (node (lf 100616656707747) (lf 117660227125306) (lf 100616656707747) (lf 100616656707747)) (lf 56629748359235) (lf 1053968771877191842) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 128657088397396) (lf 101716705222823) (lf 101716705222823)) (lf 1646665) (lf 1071984270166999238)) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 7449731143) (lf 1080994218401956012)) (node (node (lf 1261025489527668744) (lf 2080901) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717040758936) (lf 14564384919) (lf 15168323762)) (node (node (lf 10805829789) (lf 126454038577176) (lf 10805829789) (lf 10805829789)) (lf 4228259873) (lf 1794263) (lf 3211529))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 138553095848026) (lf 58827831861283) (lf 58827831861283)) (lf 128107132035209) (lf 1117024664621465768)) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 14027432137) (lf 132507192090799)) (node (node (lf 50031738707987) (lf 14362402902) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844221098) (lf 16711885013) (lf 1153058409375531192)) (node (node (lf 15235113123) (lf 136350717116456) (lf 15235113123) (lf 15235113123)) (lf 14161584323) (lf 1810641) (lf 3178773))) (node (node (node (lf 9887797121271134814212) (lf 3490135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 17047715964) (lf 3020251173) (lf 3020251173)) (lf 129207314784459) (lf 1071986469458690250)) (node (node (lf 117108525703317) (lf 1187845) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 14295916739) (lf 9372026984762365821102)) (node (node (lf 6241394717) (lf 11275477032) (lf 6241394717) (lf 6241394717)) (lf 68723570810925) (lf 1558295504352788506) (lf 17249067247)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 5704884293) (lf 811075) (lf 3227941))) (node (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 14027432139) (lf 7584194637)) (node (node (lf 118208171548823) (lf 14228168788) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036613654) (lf 1531274456545656852) (lf 141303419314353)) (node (node (lf 4228128799) (lf 16107044881) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 12839492372788972978204) (lf 3162371)) (node (node (lf 127005875314855) (lf 131953878499386) (lf 127005875314855) (lf 127005875314855)) (lf 47834057990211) (lf 7315431461) (lf 3391797)))) (node (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 17047388244) (lf 128104984289445) (lf 128104984289445)) (lf 1477224663142154308) (lf 1071983720075411622)) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1695947) (lf 62129856929895)) (node (node (lf 119309428007063) (lf 10201653272) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 972895731106496662) (lf 3080313)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 175926021685280) (lf 1761487) (lf 3244301))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 1728595) (lf 140203907735759)) (node (node (lf 120409073885339) (lf 15436144742) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 136903762026649) (lf 208915598770236)) (node (node (lf 2751766563) (lf 12482723892) (lf 2751766563) (lf 2751766563)) (lf 15235342531) (lf 2105561) (lf 3375385))) (node (node (node (lf 1286277) (lf 3440987) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 981897982156300482) (lf 1071985919098699946)) (node (node (lf 1237015) (lf 10201636888) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 14430134419) (lf 62129856946257)) (node (node (lf 10537361557) (lf 12482723857) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 14698569883) (lf 140754603065534)) (node (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 6913024035) (lf 3309863))) (node (node (node (lf 1695903) (lf 3539303) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 14027432133) (lf 8389501005)) (node (node (lf 118209782210711) (lf 14630821978) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 990910679573217476) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 16980353243) (lf 3227907)) (node (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (lf 98530627489893313900199942) (lf 1603340847549022244) (lf 3522869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147a52cc1f70c35 0x7c430d4a5b81f2 0xee41da865694bb 0x227c46588ac94bf) (w 0x2312530c70f0e3a 0x299639e8a638f16 0x1ea2533c7a900dd 0x1c037877b117a)) (q (w 0x29ae0f181e514d3 0x19d4536c3510e7d 0x29663898a5894df 0x29c6346868b00d5) (w 0x1c6a539c8bb1075 0x29de3c98a75915a 0x29cc3f64a79909e 0x29ee465880094e7))) (q (q (w 0x1c841788a7d915a 0x2a0645d879a94ff 0x1c541c0570eee 0x2a1e06080c9150b) (w 0x304544c777000d 0x1a7c3044a8b8ef2 0x15c3be879c951b 0x1aa548c7a9151f)) (q (w 0x196432f827508fa 0x2a561af8a709527 0x2a0a54bc58500d5 0x210a541c0070396) (w 0x1dec0034a998f26 0x1c5a54dc77d0182 0x194c3af4a9d8bca 0x1e243fb82e48ca7)))) (q (q (q (w 0x2a8645780c1153f 0x13c4551ca99109d 0xbc2552c0c70a22 0x3941794aa783c2) (w 0x2aae3c688709553 0x227443e4aad8bf2 0x29aa558c807155f 0x22ba559c0ed01d6)) (q (w 0x2ade4368ab59186 0x1d2a55cc23f0675 0x232c3f14abb88fa 0x158a55ec20d10ee) (w 0x91c19f4abf88fa 0x11f4135806a9583 0x2b1614f80829587 0x22fc440c8cb1101))) (q (q (w 0x7c4314861a958f 0x175433186449593 0x2b36126865e9597 0x2b3e36784a50105) (w 0x8e2562c4a51589 0x175c0034ad184f6 0x2aea569c77d0ef6 0x130c387447b88f6)) (q (w 0x1da42a287329577 0x2b5e2e985fa95ab 0x21da56cc3d50bf9 0x18343fa8adb9196) (w 0x2b7615f81e105ce 0x2b7e160834905c5 0x1fbe3e5888f0fdd 0x2b86210848f0849))))) (q (q (q (q (w 0x1884571c7730e5d 0x9400f8ae095cb 0x2ad655a87f695c3 0x1ae43824ae78e42) (w 0x134c291851e95d3 0x2bb61fe850c95d7 0x22ac4174aef8992 0x2bc6204861a905f)) (q (w 0x17f2579c78f106d 0x10245754af590da 0x8c01082e695ef 0x2bee15e870e95f3) (w 0x1f72406c7931019 0x7ac3d587dd9156 0x235400088cd00de 0x20d444e88b48003))) (q (q (w 0x23362e985fc83d7 0x2356457878910da 0x226257ec3f30c0d 0x1c8257fc8b11166) (w 0x2c0e2fe8b01956e 0x2c163038adb1159 0x17f4583caab0ff5 0x2112584c5d305ce)) (q (w 0x21a43fe4b0b9186 0x2122587c84b161b 0x13cc588c871113a 0x2c563b787329627) (w 0x212a57ac78915e9 0x2c662798b178f1e 0x22bc46187f705cd 0x22bc38f4b1b8e42)))) (q (q (q (w 0x211458fc789163b 0x1ffe3c887fe9643 0x21e2591cae705c5 0x29ec3fa4b258f12) (w 0x2ca6269851e964f 0x2302595caf50fc9 0x2cbe4578b2d9186 0x1d7a598c7250e82)) (q (w 0x232c44f4b338d72 0x1f9a59ac70f0fea 0xd143a04b378f1a 0x2cee26084f29673) (w 0x2b5a59ec0250042 0x22c438e4b3f8cea 0x2d0e40e8b418f16 0x2d1645888b31039))) (q (q (w 0x22c23e4c8bb0f91 0xf8427f4b478f16 0x2d2e316872e9693 0x1aa5a6c8690f89) (w 0x230c4364b4f8d22 0x1fda5a9c83316a3 0x2d5e40d8b559186 0x24525acc6210e5d)) (q (w 0xa6c0414b5b8ed2 0x2d7e204861696bb 0x84a5b0cb510fc9 0x240415785d31656) (w 0x18b431388e11212 0x7c399872f0622 0xce2595c0250046 0x18625b1c2cf06fe)))))) (q (q (q (q (q (w 0x174c3064b6583ee 0x2da62e9860696cf 0x1fe25b5ca63108d 0x1a3c5a74b6d94c6) (w 0x9401188cc969f 0x2dc65898ad896df 0x1faa5b9cb6d0e81 0x21dc5b347eb8f22)) (q (w 0xcfa5baca750f26 0x19d439e4b778286 0x2dee1d9841096f3 0xce25bec5a11229) (w 0x2df447c4b7f8682 0x2e0638684f296fb 0x25c1cb6f1201 0x83c10982a507ea))) (q (q (w 0x23c44708ae10842 0x8c3998b2b0622 0x20d43f388e9004a 0x8408b87c30f1a) (w 0x21c45b74001803e 0x1fec310878d1202 0xe6415782e91212 0x23d21ccc0230042)) (q (w 0x173c2b2858b09ee 0x10941a884a91222 0x1fdc422883705d2 0x1f943f487890f1e) (w 0x23c447083990426 0x1ccc3978b2b0622 0x940118021003e 0x23a4000818f11ca)))) (q (q (q (w 0x1d3433085fe8003 0x24441ccc0250046 0xb9c1a083510e16 0x1e3c43887fd05d2) (w 0x2cf4424884b0f1a 0x8429b88f511ca 0x38c5ad80010046 0x20c2000cb7d01ca)) (q (w 0x1ec23e1c8771196 0x2c6a3c3c06f0f0e 0x1ec60118021057e 0xd143f3c6750e7d) (w 0x23c61fa8606906f 0x1d941cc4ae18bb6 0x1c2c1a083511222 0x21b447282e705d2))) (q (q (w 0x1c7c45787890fee 0x243448a80230042 0x18845c140018002 0x2c6e56d886a8733) (w 0x213a595c2af0425 0x22cc4294b5b9196 0x2dbe465886a90a7 0x29ba5bec8c30fc9)) (q (w 0x189c5c14b85918a 0x2e26427850c970f 0x23e25c5c1d70611 0x21c42fe4b8d967a) (w 0x24125c7c8490f1a 0x7f41844b918cd6 0x20d644e88349727 0xc225cacb2109e5))))) (q (q (q (q (w 0xa4c37e4b9783de 0xad43824b998e0e 0x2ca62938b289737 0x2b625becb7d0fed) (w 0x101c30b4b9d8e12 0x2a5e2c38a96973f 0x17404a86990e0d 0x1af43824ba180b6)) (q (w 0x2e9624283e69747 0x2e9e2a0852b1401 0x185c30d86bd0401 0x1a625d4c0190816) (w 0x2eae244806b0b22 0x18625d6c47b08bd 0x8b25d7c6bd03f6 0x16545a74bb183ee))) (q (q (w 0xd8a5d9c74f0e9a 0xf9a1b1c36500ca 0x17ea1b2c3b508f2 0x11245424bb5960e) (w 0x15440998137089a 0x2ede11982370aaa 0xf542fc8b1109dd 0x2ee658f88c09623)) (q (w 0x2ef63328bbb8e7a 0x2efe2fc8a6510dd 0x1d025e0c0c705c9 0x2c5c2784bc386a2) (w 0x2f1e3838978978b 0x1cf25e2cbc5116d 0x1e244608bc98cd6 0x14325e5c71b115e)))) (q (q (q (w 0x1de45444bcd87ea 0x1e244608a6c9513 0x17e25e7c721115e 0x2f4e0638bd19626) (w 0x17e2142c2850471 0xf542fc4bd59602 0x130406384f097af 0x2f6e53288b097b3)) (q (w 0x15a5eec71b12f9 0x7dc1864bdf8f36 0xf54315896297c3 0x24c3b18ae897c7) (w 0x1d8c4bc4ae9812a 0x2f9634e869f0ebe 0x2f9e0dd866115ad 0x2fa6160834305c5))) (q (q (w 0x2fae10380190829 0x1c844be83110a5e 0x182c43b8793115a 0x8bc34e81d707d6) (w 0x18c43828229087a 0x23c03a8073123a 0x2fb630180950126 0x3943c6880705e9)) (q (w 0x25744ad887d057e 0x1a740eb83110c16 0x1c14114822f07ea 0x14fc317896912a6) (w 0x254049808f0a4a 0xfd429089688c17 0xb925f8c60717df 0xd0c19180070136))))))) (q (q (q (q (q (q (w 0x1df44b0877b0582 0x256c3ed836906fe 0x235c17581e70ebe 0x82440787f71232) (w 0x149c559896897e7 0x21415f831b05e6 0x256c4ae891911ae 0x2f944c24bf586d2)) (q (w 0x1a740d08bf317ea 0x2f964c286a90d56 0x18325f9c343073d 0x1a645f28bef97de) (w 0x16c5f8869d0e06 0xf2404a809300ba 0x22b43c988771002 0x2594305897d0e42))) (q (q (w 0xf145f6896307aa 0x2f964ba85d50376 0x2f9411281d717dd 0x1c84456879310ee) (w 0x182c4be8093011e 0x2fb44b183d512ca 0x25d42ea81bb078a 0x29de53b88768c17)) (q (w 0x182c2fc4be58c12 0x182e43689750baa 0x25b259dc0c71675 0x259427784c30afe) (w 0x30c1724bed8aca 0x1f5402b81cd17df 0x1c3bb87790f36 0x235c042870d09a2)))) (q (q (q (w 0x145c1864bf19232 0xb044ae896106fe 0x1c3c4ad82bd057e 0x149c4b6895317e2) (w 0xfbc4b48bed0b06 0x182430381a107ea 0x1c84456879310ee 0x22843fb85d50436)) (q (w 0x25f44b188450412 0x13044b445178682 0x8940eb8be497db 0x25f43a6874b0a2e) (w 0x1a7436d862f0c62 0x17dc38187071302 0x1984335866f0cda 0x23c03a80730c16))) (q (q (w 0x25d42ea80950126 0x261228bc6030376 0x19ac536460b8ed6 0x145e30585168db7) (w 0x3b45f2c2bf05e5 0x79c1ff8bf186e6 0x1ea43ed882d00de 0x1ea613e8919010a)) (q (w 0x131c172815d09e1 0x15c1ec82c5017e 0x1dec3ce8827000e 0x106424787a90efa) (w 0x1b9c37483a908d6 0x21dc44c86090c0e 0x22c43c9878b1002 0x235c042871b115a))))) (q (q (q (q (w 0x82442287f71232 0x10f41888bea817f 0x14bc3198229045e 0x23c03a8073123a) (w 0x25923bec0950126 0x258c1ea879d8a6e 0x1df61e286030efa 0x68412d80bf12b5)) (q (w 0x21dc44c86090dd2 0x22b445887930f16 0x17e43be897d0e36 0x198c34f886d0376) (w 0x25d42ea851712f2 0x64c3db80ce817f 0x1ddc08981150ef2 0xafc28980070836))) (q (q (w 0xbd438681a50596 0x254c4b483c901ca 0x14d429c852112c6 0x145e4b2891911ae) (w 0xeac32182850c8d 0x1de43bb87ed000e 0xb1c16581cd0faa 0x1a643804285834a)) (q (w 0x17402d86b915d2 0x144a3bec0950126 0xfac26087a981ca 0x14a421e895312d2) (w 0x145c1ea89630a86 0x200442787c50a2f 0x22b445b87930f1e 0x75c0fb895d0e4a)))) (q (q (q (w 0x24c04786250452 0x2fc4b883c5012a 0x75c28b47b78376 0x254049808f0452) (w 0x1f7a28bc3c50376 0xa1c3c181e90f0a 0x1c3426682f3000e 0x1f623c2c91911ae)) (q (w 0x54c0f480571502 0x44c08a825b0502 0x106420d86ed0dce 0x2140d087850a26) (w 0x1e16072891911ae 0xa1420c825b0dd9 0xbd438682bf0a26 0x254c4b480e50f0a))) (q (q (w 0xf244b285390a42 0x18ac4b18bd707a6 0x175448c88d70a2e 0x25c4104888310da) (w 0x1e4c42788010bee 0x22c43c58899115a 0x1c6c45b878f0f8a 0x10661f58512850b)) (q (w 0x97c28bc25b0739 0x209e548806e8f0b 0x1f6c3bdc8bd0ef5 0xda4186482d800e) (w 0xd3c172839f057a 0x1e6c02b81930186 0x38400387770ef2 0x246446b808501be)))))) (q (q (q (q (q (w 0x64c06181109503 0x144c20d81129523 0x1c26680b915d3 0x15c3cd87790eee) (w 0x14844b48a811522 0x1e3c427881d0f8a 0x72c4b287930f16 0x22b445888b70386)) (q (w 0x254c5eb83d30792 0xc3c4b1872512b6 0x7dc11482250c56 0x1edc4bc828512ba) (w 0x24c04780850bee 0x25d42ea891911ae 0x25c443687f70376 0x198c4bc4285817e))) (q (q (w 0x1e6e2ea86250bf2 0x1ede2ea86630bf1 0x25e43e2c77d1309 0x25d4436879b0f6e) (w 0xa1605f8971050a 0x25923cdc86d0bf1 0x14bc292896307aa 0x2a441e98bde8fef)) (q (w 0x1ddc3df89630ef2 0x259400387930a76 0xeb426084cd1002 0x25a4072870f05ea) (w 0x25e4331879b0fee 0x70c0e582bf0f8a 0xc544ae895b12a6 0x8a411781d703ee)))) (q (q (q (w 0x25c4142897d0c52 0x24c0478085017e 0x25d42ea891911ae 0x260205fc8a10376) (w 0xb1c38742858e96 0x1dde3b6874a875b 0x1cfa3bcc54112c5 0x198c5e3479b8cd6)) (q (w 0x1efe04a80930cc2 0x255c436c1c912b5 0x17e205fc0bf1163 0x2a062ea866d07ae) (w 0x1d4a5e3c1e10c19 0x1dc43aa4beb8cc2 0x2fd63b8874a8eab 0xdac1794bf78cc2))) (q (q (w 0x10825fdc0e517f3 0x17e25fec3c907da 0x82c1ce4bff87a6 0x2c7e58f80be9803) (w 0x24c0478311045d 0x298e531886e9807 0x18a44bc8a8d12e1 0x89411781d70c5e)) (q (w 0xbca602c093011e 0x2a6444f4c07858e 0x25b42618abb09e6 0x1fdc4b280c70b52) (w 0x3944b489850a4a 0x254c0eb82bf05ea 0xc4418a822912ba 0x24c04781c912ae))))) (q (q (q (q (w 0x2a6639681bb0baa 0x25a2604ca630f35 0x2a644ad4c0b8a56 0x2fc3c4880312ea) (w 0x1c0a54ccb1f12fa 0x30144584c0d8ee6 0x21e458f897d1532 0x17540dd80bf0f12)) (q (w 0x2c4c2ff40bf92ea 0x258c4b284c107aa 0x17ea458c5410a6e 0x1e6c462878b10de) (w 0x25d42ea89810cd6 0x21ac2fd4a99817e 0x1e463c8881e980b 0x2fc4ba85d51161))) (q (q (w 0x17bc38b481f816e 0x1ddc27c80dc981f 0x207c330866312f2 0x25d402c88db1532) (w 0x3723bbc3410212 0x236c3bb89690a4a 0x2c4a3bbc10900b2 0x17ea40fcbd707aa)) (q (w 0x30462ea8a999602 0x2b9c1744c1392ea 0x25f405f8c12982b 0x1d8c3a54c178eee) (w 0x306e3b887029833 0x130c4b485a912d9 0x13e44b284f10982 0x21144c28c190aca)))) (q (q (q (w 0x25e439088af0f12 0x198433586631302 0x25d43bb897d182e 0x1d344c044f9816e) (w 0x13e433089750cd6 0x198c4c089790ee2 0x17ea27cc9750cd6 0x2fc4ba87778baa)) (q (w 0x1e3443885fa982f 0x14ac4588968983b 0x307e2bf874e9163 0x187a610c1fd0c35) (w 0x13045304c2383fa 0x1a744788970984b 0x24c5d087030c42 0x1a644ba85d5012a))) (q (q (w 0x22c25d0c05d00b6 0x22c64ba85d5017e 0x25f2613c4c109e1 0x2fc27c8c131162) (w 0x2c0456c44f9816e 0x13041ea8b709163 0x14b42a1896912c6 0x14e44b280b70baa)) (q (w 0x25d405f84f912a6 0x1efc3b6898089f3 0xc4418447bf8cd6 0x2e261fa8b8896e3) (w 0x19ac28385831301 0x21ac21085fb078a 0x181c43b87931062 0x255c4b8804107ea)))))))) (q (q (q (q (q (q (q (w 0x1c0c31786210d3a 0x175404a80930e0e 0x1c5c19781449063 0xed41dc80170ac6) (w 0x160c283874f07c6 0x236c3b388310d32 0x1c402e805b00b2 0x258c27c80bf12ea)) (q (w 0x10f2418c53f12a6 0x2d6c3fa4c1387d6 0x23c1888bb09853 0x13042774c2b8126) (w 0x258c4b283d5185b 0x1d2c2b285410a6e 0x1c9c02e805b0d2e 0x30be438878d1092))) (q (q (w 0x13244b2883112d9 0x25c45c484bf0982 0x30bc316862112c6 0x1e72418c86b0f26) (w 0x25e4316896315b2 0x175441885fb0cc6 0x258a418c0bf12ea 0x25b25c4c62d1742)) (q (w 0x13bc5d0c5690b36 0x14dc4b284c107aa 0x17ec438878d1092 0x2fc41889810cd6) (w 0x26143bc89750baa 0x30be1ea84ee9063 0x25e2618c2af0dd1 0x1c5a3dfc6630f7e)))) (q (q (q (w 0xedc26083b915f6 0x14ec21e896507ce 0x181c1f583f512c6 0x1df438289710d3a) (w 0x23c02e88db0ece 0x21dc4c280950126 0x17ec4358793113e 0x175405f88310f7e)) (q (w 0x30a4172477d92ea 0x20c653c85108f7f 0x51a57dc0e50a21 0x30a603880590166) (w 0x22b2619cb21184d 0xf544b14c3596b6 0x30e62608830986f 0x1d7c19f86c304a1))) (q (q (w 0xdac4b8898512c2 0xbd417981e106d2 0x144261dc07300b6 0x202461ec78f10ae) (w 0x4b418a89571876 0x5405280ab015a 0x24744ae8107057e 0x1304048808f00e2)) (q (w 0x2b606f896512d2 0x3c418980db0259 0x23c02c88db015a 0x254a056c95b0122) (w 0x25a426080ad154a 0x15942dc895b01be 0x20c44be40ad92ca 0x25944b484c1015a))))) (q (q (q (q (w 0xabc10840ad81be 0x2a960e488cc9063 0xfd44b1843b078a 0x30ee1f58095011e) (w 0x30fe02081c91655 0x189c310896312f2 0xba261dcc3b12e2 0x30ec2864c418392)) (q (w 0x257418889570e5e 0x213c3f2887115f6 0x21243c987890f1a 0x31c6138843108a) (w 0x309a3c6c95b0982 0xb9c3fe878f1096 0xafc4b289690392 0xc5405b895d12ae))) (q (q (w 0x1e344a981270626 0x24404785b912b6 0x2b44b489650aca 0x30da056c5b90e66) (w 0x13bc1f583c50876 0x1e2442788450a1a 0x1c7c45688af0f26 0x23c2da80ad12fa)) (q (w 0x25a42608565012a 0xf9c21e40ad92ca 0x247402e88db082a 0x1e3604a808f00ea) (w 0xf542868aa309dd 0x22823c7c4c107ea 0xeb4438c8511186 0x5400b85ee875b)))) (q (q (q (w 0x1e4c44f870e9547 0x2022621c2bf113f 0xc8a622c85710d2 0x78c3044c478686) (w 0x179432b4c498ba6 0x2f165e287209897 0x2c1c56c4c4d818e 0x21ea627c1c905c6)) (q (w 0x22cc402487b9166 0x2c9659288a0900b 0x31460f0870f0c12 0xb9a629c1e10c11) (w 0x19842fc4c55818e 0x1e244228c2e98af 0x30be2d08984908b 0x2dbc40040ad815a))) (q (q (w 0x31660e48ad696df 0x141262dcaa30e2d 0x1a743af4c5d878a 0x1ba2630c36918bf) (w 0x317262fc36918be 0x19843a64c5d816e 0xafc1714c638682 0x2b362f68acc98cb)) (q (w 0x319e34f85db0c0d 0x2b2634c1c905c5 0x2ee45bc4c6b8b16 0x25e2636c56516f3) (w 0x232c44a4c6f8cea 0x23243ff82e2912b 0x31ce3a081c918e3 0x174c5e34c7592ae)))))) (q (q (q (q (q (w 0x1c42bd85b298ef 0x31e661780ad00ea 0x25d263dc5370e5d 0x2f6a5e5c6b31796) (w 0x24c381871b0cc2 0x26045e5cbcb012a 0x26041a8895a97b7 0x31644ad4c7d98d6)) (q (w 0x2e2435987030cc2 0x1e4c3c5887710de 0x31f43a088bf118a 0x1884317897112ae) (w 0x24c5ed897d18f6 0x25a40568565012a 0x31ac4c08c79185e 0x31b44bc4b898b72))) (q (q (w 0x2f6e63589811712 0x1d12636c3490e81 0x1fe46344c7d8cea 0x1a945594c7f8f16) (w 0x145430686070996 0x1e4c42788770a1a 0xfd42e98745117e 0x18cc4b889630cea)) (q (w 0x246446b80850c52 0x31d61a882bf18ea 0x256a640c4c915f5 0x25f45c4897918ea) (w 0x25a4635898117b6 0x2b463d8565185e 0x31d62dc8bdb12fa 0x30ec1d2810b0a1d)))) (q (q (q (w 0xb944a98957055e 0x25b418983110992 0x15ec2dc872f0e66 0x206c3fc886f0a6e) (w 0x1e243c5884f0fca 0x22fc46088c50f26 0x25a42b28b390582 0x2b45c48979185e)) (q (w 0x31d44ae8bdb12fa 0x2b6635898106a2 0x1c5c19b865304a1 0x542dc807300b6) (w 0xdfc2ad81471852 0x2b44b08b63059e 0x16c02c895b06ce 0x257463c8c6b00e2))) (q (q (w 0x19d42fc40ad98ea 0x156e5dc8bc28a1f 0x17ea329cac70c89 0x10ec4b147898cc6) (w 0x1e4e332873c8f17 0x215444e887d0c0d 0x2b1e1fa887d8a1a 0x150c61b4b8992e2)) (q (w 0x2c16582871a97b7 0x1ba614c3f50a25 0x2c7c3bb47ab8f56 0x22ba58fc9750cc6) (w 0xbca422c71b108a 0x198c3bb4c37988a 0x25e44ba80bf1877 0x2da2635c6b90d86))))) (q (q (q (q (w 0x2c842774c7587ea 0x212c58682e49643 0x2c3620e82129097 0x143244dc89d1135) (w 0x182c4bc4c7987d6 0x1da44c2460b96f2 0x320c305897c9907 0x321616c87168c17)) (q (w 0xe8a643caaf10a9 0xf5420f4c8986d2 0x32361ea84f69917 0x323e2e9867517ad) (w 0xcfa648c0b10289 0x19d43734c938caa 0x202e410880a992b 0x325e462880505e5))) (q (q (w 0x1c0c358866b12e9 0x326604a80930cc2 0x325e15f8c971785 0x21ba3e0c8b30f81) (w 0xb3c38b486f9166 0x13bc53288469937 0x1dcc3824a6587aa 0x211e4598846993b)) (q (w 0x143a532c67514c9 0xfd43c54c9f8ba6 0x1e2e04a808f07d6 0x17ea650c2af0dd9) (w 0x321c2864ca38cf2 0x329e1bf830c994b 0xb8a5c7cb8f09dd 0x22ec4454ca98582)))) (q (q (q (w 0xa401685069117 0x1c3c438850c9957 0xa40b48b4e90e3 0x181c58d85f8995b) (w 0x32be1da84609637 0x2292658cb0705c5 0x22ec3d34aad955a 0x1c3c59286068f4f)) (q (w 0x2d841074b2587ea 0x32ce0b0856296c3 0x32d62e985d51475 0x321600b80191909) (w 0x316265bc94b0105 0xafc658c1c91962 0xf545568aba9973 0x134c2928502955b))) (q (q (w 0xb0415f89d49577 0x32f6295872e9977 0x32fe0e483d5171d 0x1412660c52f1695) (w 0x1c12661c029005a 0x1d7a662c2b50d82 0x2d72663c6c10702 0x2d4c2104b5d8076)) (q (w 0x2286450870e96a7 0x3326163836b05e1 0x27d2588c5d31621 0x1d9c3974ccb868a) (w 0x19c0348360999b 0x3346247850c999f 0x334e2c7859100d5 0x33562ca859300d5))))))) (q (q (q (q (q (q (w 0x1c0266bc37d1589 0x33662078499094a 0xe2a610c5e91841 0x1a5a1c5c38d00fa) (w 0xc321c6c06700ca 0x7dc1824cdb83fa 0x20ae45d882a99bb 0x1a5262dc0b318b5)) (q (w 0x2a4a349c69300d2 0x1a5619f833702c2 0x1ba439f8b2d112d 0x33862e9860899bf) (w 0x144a671c6870cad 0x13245094ce58e12 0x21de44a887699cf 0x181a44ac67519bd))) (q (q (w 0x136c38b4ce599ca 0x33ae126833699d3 0x33b630d81d705e9 0x1cfa677c295067d) (w 0x2642678c8c31182 0x6bc19b4cf381ca 0x1240924cf58362 0x33e60d681d299ef)) (q (w 0x33ee31985470e6d 0xbc267ec341066d 0x20a213fc27f04fa 0x1dec00348299156) (w 0xbd267fc7970ef7 0x1452680c1d701be 0xafc07282f5188a 0x3416332873e9a07)))) (q (q (q (w 0x22bc46188c10fcd 0x2d0444c47e78e3a 0x230638485f89133 0x1e8a683c4c90a19) (w 0xb923d1c05710ce 0xd641724d0982b6 0x179430f4d0b8186 0xbc2687c3eb1a1b)) (q (w 0x1d02688c28b0512 0xfd46724d1386b2 0x1146228865699cb 0x1aa3d3c7a700dd) (w 0x22ba68ac6870d12 0x8fc1504cf199e2 0x220e46188829a2f 0x4b23fcc8b30ff1))) (q (q (w 0x33c438f4d198092 0x221e44e888699e3 0x116c2f286c50cad 0x3476206861e9a37) (w 0xaea68fc06906cd 0x7342fd4d2184ca 0x1872691c70b0592 0xbcc0eb870d0832)) (q (w 0x232c400884f05ee 0x1066072871f115a 0x32ba1b2c02d06c9 0xac0e7480188f2) (w 0x74601581d0839f 0xfa20e9c02b03a5 0xb41f143e9805a 0xf9e01683e687c7))))) (q (q (q (q (w 0x81a101c03b0405 0xec10242078076 0x75601581d4840b 0x37215dc0930575) (w 0xe408340dd8052 0x80601d8200820f 0x40a082c0390209 0xe408041038072)) (q (w 0x213e01e8ac48203 0x132562c25515a1 0xdc025404d806e 0x676048819c8097) (w 0x36a15cc0930571 0xa406c40db8052 0x12f604a84bc81b3 0xf92027c037009d))) (q (q (w 0xf420843e5805a 0x104e01e84128823 0x1052207c03d081d 0xb45d24415807a) (w 0x2e963148c2a95a3 0x34825bdc03d16f5 0x99c67c4c2b8126 0x32e01080ca995f)) (q (w 0x12ca023c01f008d 0x7c02144b3811a 0x11600f80448087 0x12c2564c5e91591) (w 0x941ec44b1811a 0x100601a840087b3 0x79a1ffc03507fd 0xcc0f441e78066)))) (q (q (q (w 0x73601181cc83d3 0x332067c021019d 0x2240ca40cd8042 0xac604582b0832b) (w 0x2b3a077c03101dd 0x17a45d74acf807a 0x336e1688cda975f 0x33ea66bc03d19ad)) (q (w 0x1a7c5704cf9862a 0x316e0588c5a99f7 0x29aa66cc03d19b1 0xc45594a6b8066) (w 0x2ea60098ba89567 0x2ab258dc5d31635 0x1dfc0034d218baa 0x1e063c080068eff))) (q (q (w 0x15a003c783000d 0x1e7c02b47838f42 0x15e3d280568f3f 0x1ba3d0c7ad00dd) (w 0x1ed4051406f8f5e 0x28e3d980a28f4b 0x1c3a1d8c8230761 0x228c38747ad914a)) (q (w 0x1ece453870e8f5f 0xec2387c8a90e1d 0x21a442b43b1913a 0x208e43488608f6b) (w 0x1f1a3d2c8690f49 0x208440947c79042 0x2086465885a9027 0x2172407c8c3101d)))))) (q (q (q (q (q (w 0x230c05148579186 0x216e46188a08147 0x1ef23d7c8b30f5d 0x22ec3ec47bd9176) (w 0x1fb645d87ec8fb3 0x1e623dcc8bd0f71 0x22ac3eb47999156 0x1dfe455877e8faf)) (q (w 0x1e0a3c0c88f0f01 0x223c3d04783911e 0x1e43380068f43 0x1f82037c86700dd) (w 0x206402b47e19032 0xe601c801a80af 0x6a03dc07b0035 0xdc00d4819919e))) (q (q (w 0xee01d801a806f 0x6a01ec03d0035 0x1e400d407780ee 0x217648d801a80f3) (w 0x6a430c91d0035 0x24bc00d48679276 0x223e491801a90d3 0x6a44ec93f0035)) (q (w 0x249c00d48a1923e 0x2296498801a9147 0x6a453c9430035 0x252c00d48a992a2) (w 0x22ce4a6801a9157 0x6a45dc92b0035 0x24dc00d48bd9266 0x6e4a3801a9187)))) (q (q (q (w 0x20a007c00f0105 0x4c04140118022 0x20e46980828027 0x10a023c02f008d) (w 0xbc0224043805e 0x11e0438046808b 0x112021c0870085 0x9c0264045810e)) (q (w 0x12e013804a809b 0x30aa027c027009d 0xac65748cb851a 0x206600e8818919f) (w 0x217201bc027006d 0x236c430485d91b2 0x20e46d808290c3 0x21a2433c8ff10cd))) (q (q (w 0x238c447486991de 0x2276481889c911f 0x228a450c8df1141 0x23cc45248a391ce) (w 0x229e48388a6914b 0x22aa454c9171151 0x244c45948ab921e 0x22ee47588ba9167)) (q (w 0x230a45ec8f71179 0x242c00d48c391f6 0x234e2f38ba88037 0x2b5a46dc2bf1a45) (w 0x99c0e748ff838e 0x195c135865e839f 0x244e22e83c284cf 0x31a248dc36b0739))))) (q (q (q (q (w 0x189c39a491d8582 0x72456f491f8a76 0x6b60d681ce9247 0x73e32b82670d35) (w 0x249e01e803b0c3d 0x1cfa495c0670289 0x19d4491892f96da 0x10b431e49318692)) (q (w 0x73a216c6190c3e 0xc1a499c3b507be 0x5ac27f493781fa 0x117c32f416b8a0a) (w 0x27720dac019036a 0x26f249dc99501ca 0x2c16c493f9246 0x23c02749438012))) (q (q (w 0x251e2f38616809f 0x10ea4a5c18b020d 0x62c081494d87c2 0x135c2f5871692a3) (w 0x290c63b89e89753 0x19ac5224c2b9376 0x17542fc4c778cea 0x17e2691c8a7195f)) (q (w 0x292a692ccb50cd6 0x61c0a24d27995e 0x34ae3358a4a9a53 0x128c20a4d279a4e) (w 0xf401c851e9a5b 0x34c631186169a5f 0x127c32f8267049d 0x345432b4d338102)))) (q (q (q (w 0x34de0fd861e9a6b 0x34e614c829d0371 0x278269dc187028d 0x39428a4d3d8cd6) (w 0x1c8c597879a9a7f 0x350e12686949a83 0x35161b583450739 0x351e69783bf0a3d)) (q (w 0x35262d785b10025 0xbc26a5c2410cb5 0xd0c48e4d4d858e 0x28943618a22923b) (w 0x216c2e98a229a9f 0x354e2e9885a9aa3 0x24726aac3d709dd 0xb046abc70f0ffe))) (q (q (w 0x356e330874a9ab3 0x299a6aec2d10405 0x2edc3224495892a 0x219a6afc8211102) (w 0x25b4009800f0022 0xc4c2a3873292db 0x358e313872e9ac3 0xdac4f44d658a76)) (q (w 0x35a609b8a849acf 0x14fc6b5c3130e65 0x35be48e89ba9adb 0x24726b8c5d510b5) (w 0x12942074d7395ce 0x35de157839c9aeb 0x204442f8bb70641 0x35ee15786ea9af3))))))))) (q (q (q (q (q (q (q (q (w 0xc1a6bec1c505c5 0xd0c1724d7f81f2 0x77c0ed8a689b03 0x3616267885a9b07) (w 0x2d542fe8c5d05cd 0x361e0e48c5d96a2 0x22226c4c5250e5d 0x1dfa341c68300ae)) (q (w 0x131c544488989a2 0x211c2774d8b898a 0x2c9c48e4d8d87aa 0x1c2427585fc9b1f) (w 0x1ac430b44eb85ce 0x364e2b38d549b23 0x32ca6cac3d51381 0x121c1f1806b076a))) (q (q (w 0x32ac28185070a76 0x32ce13a84d50b06 0x11ec2b180a71a51 0x32ac659816900d6) (w 0x1d3c3a5827509aa 0x127c4004cb38b06 0x3666538874c9b2f 0x2d446cdc1c90c01)) (q (w 0x2b9c6544d9d915e 0x1042124d9f8392 0x368e02082109b43 0x3696009800f0075) (w 0xd1c6d3c0c905c9 0x13043d74da98582 0x36b626085109b57 0x36be26285e10f5d)))) (q (q (q (w 0x8ea6d8c5d51449 0x1d3a3f7c13b0fde 0xf543004db386c2 0x13141e584ee9b6b) (w 0x362c1eb8bde8797 0x22bc5858bc509ee 0xa241064db78e3e 0x2e7427742818502)) (q (w 0x17545234b9d87aa 0x21c04582129b73 0x7f42068da4810f 0x14c4204851e9b77) (w 0x22a26dfc0f91b7b 0x30126e0c2d105a6 0x13045164c05913e 0x76c022820e9b87))) (q (q (w 0x2f7c3cf8a890f32 0x93a6e2c0c90182 0x131c3bd4dc7835e 0x17645694dc9898a) (w 0x2f7c1e5877a95a7 0x37363118b5e9b97 0x272a6e7c3d50841 0x372c5334dd18baa)) (q (w 0x125c2864dcb8f4e 0x37562e98c4e9ba7 0x13c26ebcaaf0f59 0x18626ecc4c70182) (w 0x40894ddb8bca 0x1442000c021003e 0x1cfa6eec099099a 0x1ec44744ddf94c6))))) (q (q (q (q (w 0x378600888aa8f63 0x218a6f1c011111d 0x228a2bac5750f06 0x256c00780130022) (w 0x379e1e884249bcb 0x1cfa53fc1e114fd 0x1a0447f4de98d02 0x37ae118865891ff)) (q (w 0x2fbe160834717dd 0x34226c0cb551b01 0x11d45424ded868e 0x37b26f7c5d90bae) (w 0x29f46a64ded8582 0x36253ec1e10e3a 0x83a6f8c15f014e 0x7fc30f4df38392))) (q (q (w 0x37de0c385629beb 0x1c5a227c44f0aad 0x199c3734df98bda 0x109c1f14667895e) (w 0x34a42b14dfb8766 0x37fe2e987ae9bfb 0x1432700c3431aed 0x132442d4e038982)) (q (w 0xaac33e86e89c0b 0x381e265850c8557 0x2dc704c4bf0a09 0x2db65b68c6c9c17) (w 0x31b626a85830a05 0x13fa706c5d31485 0x381a291c4d30a46 0xd246cf4e0f87da)))) (q (q (q (w 0x384e6f885069c23 0xed470ac47907c5 0x38660f08d4c9c2f 0xd2c70dc67d0e7d) (w 0x387e31087349c3b 0x2f7a710c0c709e5 0x159c5424a8b9516 0x155c2a881370266)) (q (w 0x12c402b88409c47 0x389e2ed885a9c4b 0x38a601a80310a25 0x140a715c58b0e9d) (w 0x38be2c58e2d89a6 0x24404a80ad0b9d 0x23dc2c585089c63 0x21a719c029005a))) (q (q (w 0xf543db40878392 0x23404586ea9c6b 0x38e655587ac9c6f 0x38ee2d1859f1b49) (w 0x30ea71ecb0f09e5 0x12742074c3b8392 0xd046544e3f8776 0x1fec5558c3a9c83)) (q (w 0x13542bd85029c87 0x14142c48dfa9c8b 0x1046e74e479576 0x392613a83609b9f) (w 0x11fc39784310979 0x162c28485cf0936 0xa9c1ce4e4b8ede 0x393e58b87b29c9b)))))) (q (q (q (q (q (w 0x2a6a728c8131191 0x26d254dcdaf0bc6 0x95c11d4daf8cea 0x2ad41724e538346) (w 0x31c72ac71f156b 0x39663b8874e9caf 0x155272dc0a501b1 0xf1427f4e5d8986)) (q (w 0x147c2518b7a9cbf 0xa401685089cc3 0x399635886189cc7 0x399e00880130071) (w 0x2a12546c5db1519 0x19fc3408e698792 0x1c2c16185fb0bfa 0xba417180c30172))) (q (q (w 0x39ae1a887f910de 0x39b605c82c505c9 0x39be0fb83110455 0x39c626583ed0a25) (w 0x39ce179828705e9 0x39d61728b0f09e1 0x216a73bc3490ad2 0x37a273cc5d90586)) (q (w 0x17946c84de986ae 0xc241c381029b23 0x142c30681d7060a 0x2a0e0e18a829cf7) (w 0x39f62ec82c30f5d 0xcda73fce390bf1 0x5a47254e8186fe 0x6040ce4e4b82ce)))) (q (q (q (w 0x1ac2418e838b9e 0x1d2c3a782751c96 0x1c2c1714e4b8b16 0x1fe4743c5fb1d0b) (w 0x11b47124e8990de 0x1cfc39e835506a6 0x39cc1b987a69c4b 0x64c1d24e8b85e6)) (q (w 0x38e461d4e8d86aa 0x2d4444b4e8f8baa 0x7247444e919862 0x22643734e9386a2) (w 0xafc1a88cb09d2b 0xce4134833e9d2f 0x3a6e0e489ba9d33 0xbcc54fca9f1005))) (q (q (w 0x3a7e135833c9d3b 0x200a750c0e51341 0x13243d74ea390b6 0x231443785f89d4b) (w 0x3aa625d85ce9d4f 0x1102755c3b30829 0x212c2794ead8976 0x173a757c4c1018e)) (q (w 0x121c0354eb18336 0x1d3c3a5835d06be 0x1d2a759ccb30b06 0x3ad666a806b090e) (w 0x3ade1b58ea305e5 0x3ad61ae835f1d69 0x1f1c17983950221 0x446421884d14f6))))) (q (q (q (q (w 0xe561fd83fd14d1 0x84408a839705ed 0x216459b87c71016 0xfd402087a910aa) (w 0x108a1cbc1e101ca 0xfd4020860d0f86 0x144c643860c8f87 0x19c03286988f8f)) (q (w 0x1dde0e587769d73 0x1d12716c5211c59 0x241a75dc68106a6 0x16844614ebd9ae2) (w 0x3b0616783609d7f 0x22fa761c49f0ac5 0x19d400d4ec5913e 0xf5c1e78a849d8f))) (q (q (w 0x70c765c0c91d93 0x23ca766cdd90396 0x18b444e888f1baa 0x2c00486210c5e) (w 0x18cc39a4ecf801a 0x3b4e313840e9da3 0x1d7a76ac6190c3e 0x7244474ed78d86)) (q (w 0x6c747888e9db3 0x2c00486210c52 0x1b941094edb801a 0x1046d081c91b36) (w 0x1884447801b1146 0x243c789030c52 0x2cdc555800d0016 0xf542778849106a)))) (q (q (q (w 0xd0c75746e58982 0x1dbc2da87328f1f 0x3b764a581269b43 0x16ec37288df0626) (w 0x159401480270e5a 0x162c47b80091b42 0x16d439746e591f6 0x10ea372c76f0dca)) (q (w 0x342db8da19a5a 0x15046b1802d004e 0x2c00486e5114a 0x3b02372c76f001a) (w 0xe7276fc06100be 0x7241578e89103a 0x31c3df8afa9dc3 0xf546cd47bf8982))) (q (q (w 0x1fec6b18aab11e6 0x72465882e31206 0x237c2a28315111e 0x228c76f88eb0f7e) (w 0xaf4006800b0012 0x1c5465588f711f6 0x1d3c1a0874b0cc2 0x1efa76fc76f0dca)) (q (w 0x1c5465588f7057a 0x3b8e3a788e70682 0x22ea772c3d51d5d 0x15144508ee31d82) (w 0x1b943a78edf0e66 0x3400580090ede 0x1b9647d806100be 0x330a760cb5b15f5))))))) (q (q (q (q (q (q (w 0x3b8e38a8edf8a6e 0x245a48dc2af1235 0x2b5448b4ee78ed2 0xe9463f881c9dd3) (w 0xc5444782bd055e 0x228c37288b306a2 0x3ba40058009001a 0x31fc0c78edc98ff)) (q (w 0x3b9c3978ecf0036 0x1514774831306a2 0x22cc15e8029004e 0x228c77188f70dca) (w 0x31fe0058009001a 0x1b9445983511145 0x3b76004800d0016 0x3b74497c92f05c9))) (q (q (w 0x1b9445982bd0cea 0x23dc63f88a1018e 0x2400688a31dc6 0x2d6c5e64edd8016) (w 0x72417384c10fea 0x18bc44e88f3111e 0x2c00486210c5a 0x3aba774c0c7001a)) (q (w 0x23cc1ea8eeb86a2 0x1dcc774872f0a82 0x31fc4508edd1216 0x22cc77188f71146) (w 0x2c00488fb0dca 0x13ca372c2bd001a 0x14ac39a4c7f8e12 0x3b8e2e0872e9dbb)))) (q (q (q (w 0x223a774cc8f1139 0xabc1064eed9d26 0x3bc618a87329ddf 0x2a944474ef38a66) (w 0x24310862f113a 0x38f2552c00d0016 0xf5456c82e70e12 0xa3c15d4e3d8392)) (q (w 0x9c015822b045e 0x17645444ef580c2 0x168448b4ef78bae 0x802372c6e51df3) (w 0x3bee30b861b0d7a 0x49277ecdad11f5 0x169c0414eff831e 0x3c0e0e48a989e03))) (q (q (w 0x1b94782c71b1155 0x3c1e006800b0012 0x13ba608c1c91821 0x17c6585885b0be2) (w 0xb9a784c6b11b99 0x17c439e4f0b89da 0x132453045f1965a 0x23ec70288669e1b)) (q (w 0x2c00485b10b5a 0x176c38e88af001a 0x1acc44e8083120e 0xaf435c86c10d7e) (w 0x2c00486e51156 0x141a702c917001a 0x197c75e4f0f8b06 0x20c22f84c9052e))))) (q (q (q (q (w 0x23ec2cd85a510ce 0x18c00488af0b42 0xaf4389800d0016 0x381448b875f031a) (w 0x1962702c76b1e0e 0x381448b4ebd8496 0x72c1a682e29c0b 0x3c4e28888fa9e23)) (q (w 0x2c0048e051d8d 0x22e47834f15801a 0x22cc78a8bba9e2f 0xa428385650b16) (w 0x1b944558715005a 0x3c66006800b0012 0x131c48b85a11e25 0x22b45ad8f1911ee))) (q (q (w 0x3be44614f139e0e 0x24006800b01d6 0x2a8447b4ef99e26 0x22ac15e85390e4a) (w 0xb3c47783430dca 0x3477c88bb1146 0x3c5a550c00b0012 0x23dc06082e50ffe)) (q (w 0xa41a18aa10a0a 0x23bc15e8715005a 0x3be445d88a3059e 0x2a86006800b0012) (w 0x3602789c34919e1 0x2e416788ef057a 0x228477c88bb1146 0x34004800b1542)))) (q (q (q (w 0x2437288ab163a 0x1cfa372c00d0016 0x3c545364aa1868a 0x228c78388af165a) (w 0x24006800b1166 0xa9c68886e89b03 0x3c563b28d809df3 0x22740768c490729)) (q (w 0x130c36785110a1a 0x23dc04188fb10ce 0x3c642d385a10b36 0x1b9446c88d1003a) (w 0x1a74006800b0012 0x1a74374827f094e 0x381400d82bd0ebe 0x29ec45a8aaf1136))) (q (q (w 0x2478388ad16b6 0x1b9678a800d0016 0xe04624c5a50105 0x1b940c682eb1286) (w 0x127c2ac845e8dcb 0x1d4c3ab86571287 0x1c4c00680630e9a 0x18c4a14f179b02)) (q (w 0xcb41274943801a 0x250c32b865d0d96 0x229c78b8f150e96 0x18437286610cc6) (w 0x24702801b0e26 0x245c6c0800d0016 0x5740ac8c268dcb 0x55c0a98c269287)))))) (q (q (q (q (q (w 0x30b2702c943073e 0xe7278ac46b08da 0x13c20aac3a302aa 0x15942bf88670986) (w 0x3c5e006800b0012 0x216c5aa85f517d1 0x13bc16788ef057a 0x228c78388af1616)) (q (w 0x130c2b286e51176 0x2c6c0857f10ce 0x3c6447b8009001a 0x3c663b289169e0f) (w 0x17c7838db31b02 0x22ec6c082cf00c2 0x24006800b0dca 0x37c07c8efc8dcb))) (q (q (w 0x1a7c2ed8c509b03 0x36ce0638e7698a3 0x44a73bc3410ea1 0x174438b4113808e) (w 0x36ce2618db29dfb 0x298261bcc3715f5 0x202c17a4f078baa 0x3c7612580829e37)) (q (w 0x2445e85371c65 0x23ca78fc00d0016 0x150447d88a11dca 0x2c004852b0a8a) (w 0x174c4384f21801a 0x330a792c3f51e47 0x14e47194cc389a6 0x24006800b117a)))) (q (q (q (w 0x3c9e2fa885a9c67 0x3ca658584c309e6 0x141a40ac7831029 0xa42c18f2b89aa) (w 0x14a42214f2d805a 0x3cbe01680270976 0x3cc638f8c350a25 0x3cce1e9846d083d)) (q (w 0x19fc6cd84710e79 0x11406383d89e6b 0x2a3a412c8250f2a 0x318c17241c5838a) (w 0x213455587ff0bf2 0xf542e984f71092 0x18cc31488f3113a 0x1ccc39780c7062e))) (q (q (w 0x2c004876f1e3e 0x42447582bf001a 0x3ba44794f378a56 0x3b3c31986290036) (w 0x24399872f062e 0x23ac15f800d0016 0x18b47974ee986a2 0x32344528c7d1216)) (q (w 0x2314006800b0012 0xb943fe87f9162e 0xd4447582bf018e 0x2c0068f371166) (w 0x356c2fc4c7d8012 0x227447985d307aa 0x1cbc18b86290c66 0x2c004876f0e66))))) (q (q (q (q (w 0x1fec5558109001a 0x1dcc537801a9ab7 0x23146ad88b31dd2 0x243fd87f91556) (w 0x1594084800d0016 0x14ac66188f718fa 0x22cc3b7874e9ab7 0x2c004834106a2)) (q (w 0x356c1724ee9801a 0x31c47582bf1dd2 0x330c47b8c7d0aca 0x1efc47b4c7d8a56) (w 0xafc01680290a12 0xd444758c7d11f6 0x31c4258bd89ab7 0x21a469d83389097))) (q (q (w 0x391464b836906d6 0x356c2b2884b117a 0x39415f86e50052 0xd9c4758c7d11f6) (w 0x22cc1a8806100be 0x325e004800b001a 0x1ff45ad8b4d15d1 0x130475782e50fea)) (q (w 0x23dc4798ae9818e 0xd4464b85370a82 0x3400580091166 0x31f447d80e5057e) (w 0x44478b4c9791d6 0x23ac07282bf1dd2 0x23ec64b8f1f018e 0x325c78f87bf18fa)))) (q (q (q (w 0x23ac15f8c7d11f6 0x31f62928cc28223 0xb943fc88c51785 0x3942648c36992f) (w 0xafc48b85a111f6 0x176c3d94c3791d6 0x356e3b2875e9987 0xce419f83670532)) (q (w 0x16942d38d3b0106 0x24372806100be 0x156c4594f178a96 0x21a41b48f169e6f) (w 0x24006800b06d6 0x30de4758c37122e 0x39c433f81a11509 0xb8c7368d0b05ea))) (q (q (w 0x29ec5ad87451d76 0x22b40728b2d16aa 0x1c7c47988fb115e 0x14041a885350a42) (w 0x3cb426a857b1166 0xa400e8c3710ce 0xafc46c88d1005a 0x2408888ab11d6)) (q (w 0x395a61bc00d0016 0x165c4614ebb86a2 0x23dc0638bc50982 0x3408888ab186e) (w 0x2f1278bc0090016 0x31c78b88670986 0x4444558c3711ee 0x30de006800b0012)))))))) (q (q (q (q (q (q (q (w 0x23ec38f8ec11159 0x22f46558e2d097e 0x3400580091cae 0x1d3a655c2bf0052) (w 0x159465583411e32 0x23ac08888ab186e 0x32ae004800d0016 0xa429084d30a01)) (q (w 0xfc47994ec1805a 0x1dec3bf8a670f3e 0x14d447981cb1ce2 0xb4014801d0a02) (w 0x3b0447d88d911a2 0x12fc57d45018aca 0xbd41b981a10a02 0xb8c68582f31ce6))) (q (q (w 0x20d453d8b5b1cda 0x22bc45a88ad16aa 0x23ec07283510e3e 0x22cc75d88bd1d82) (w 0xafc08888ab1956 0x1594004800d0016 0x1cd2088c8eb186e 0x5f408345018c52)) (q (w 0x9c0048129025a 0xc5476c417d8052 0x156c4878b7305c6 0xafc006800b0012) (w 0x398c2b2835111d6 0x44446f850b02fa 0x139c29c8e331166 0x237c006800b0012)))) (q (q (q (w 0x37bc2fe4b738222 0x234400e8c2d0c02 0x166c0a34c3791b2 0xdac43489170672) (w 0x63c0cc839f06d2 0x17c006800b0012 0x44446f88eb0dca 0xdac19c88689957)) (q (w 0x41c0c182f30312 0x34005800901be 0x23ac28582bf0dca 0x37bc65581269bdf) (w 0x24459836706a2 0xa4013800d0016 0x44446f806100be 0x22e43c888ad14f6))) (q (q (w 0x1d9460f4cab8e3e 0xda419c8917028e 0x37be372805f0012 0x2a746e581e31139) (w 0xe040418251091a 0x15940a38339067a 0x243b2874f183e 0x17c006800b003a)) (q (w 0x1b9446c88d100c2 0x3ac076827f122e 0xbc470283a3069a 0xafc6f7839f05e6) (w 0x63c5b988f711d6 0x372e08888df0332 0x169404182990ebd 0x1d942cd8147067e))))) (q (q (q (q (w 0xd041cf8369122e 0x1b9402f80091b96 0x44446f8199031e 0x2fce1b58bf29b97) (w 0x63c5f98dcb10d1 0x23ac006800b0012 0x49c06f85109b97 0x2d6c3c88cab1b96)) (q (w 0x22b445c8b0b14f6 0xa4013871f115e 0x23dc260811111be 0x30d45e64cab96e6) (w 0x2465588aa9b97 0x245a655c00d0016 0x39ce2728def8b36 0x34004850b1956))) (q (q (w 0x3c546f34cab96e6 0x2d141cf4de7951e 0x7140214b458e3e 0x30b420f842108da) (w 0x236400e83c707da 0x7040218de6838b 0x740e2877b037a 0xb8c06088d911a2)) (q (w 0x22d45aa883505ca 0x30da0e0c721115e 0xf4427980c105c2 0x740e0834d151e) (w 0x2c2c5a884c111b2 0x369a0e0c721115e 0xfc428641c5869e 0x7043ca87a707db)))) (q (q (q (w 0x23cc26088d911a2 0x2d540e288ad16b6 0x32ac2a18721115e 0x24455811111be) (w 0x2dcc47b800d0016 0x299a61bc8eb057e 0x23644688c3707da 0x22b45ad88f30982)) (q (w 0x237c65585430e42 0x2c00488ab0222 0xfb65b988f7001a 0x1f3c3e887990381) (w 0xdc413f83a3032a 0x1e440e28bf107da 0x22b445c8b5514f6 0x150c4798721115e))) (q (q (w 0x2c00488ab1956 0x44446f82bf001a 0x7065b988f711d6 0x229a13fc2510679) (w 0x243978edb153a 0xfb6372800d0016 0xcfa3e8cd531005 0x18e261bc24b0702)) (q (w 0x34b4774843b1d9e 0x49c1f685bb0b86 0x9c2cd894b09ca 0x23dc260802d0052) (w 0x245c3b4872f16e6 0x142c2a2817d062a 0x237c0e0800d0012 0x3afc47582bf0222)))))) (q (q (q (q (q (w 0x446004800d0016 0x245a0bec29f0721 0x92c19f41118222 0xfb65e188b28383) (w 0x2a12272c6250c31 0x7d430e45bb84ae 0xd3428b82e291d7 0x252e1a68d7c8a2f)) (q (w 0x2dce261856909e1 0x3c02655c5690e81 0x4444734d7d8b4a 0x369e0728dac8223) (w 0x31fe1ea8c7f17ad 0x216a6f3c3c71509 0x144a75fc2cb098e 0x9f41ce4ed9988a))) (q (q (w 0x6a40d082e29db7 0x3b6e1438eda9e03 0x23bc1a18c0117d1 0x3e418e4c0186fe) (w 0x4443728305061a 0x3c5c1b48c009e2f 0x223c38c811103ae 0x2d54006800b0012)) (q (w 0x300645c8791115e 0x3122799c2030619 0x117a624c385070e 0x2cb440d455d8aba) (w 0xabc1a88cde9e73 0xe141c3808299bf 0xaee14882ba9e77 0x89279ec4a70cad)))) (q (q (q (w 0x3cfe0fb8cdd0576 0x23ec7a0c4c10a25 0x187c06f83eb081a 0x3d0e08886e50612) (w 0xda41818eff0741 0xe860888029004e 0x14b607c852d0a3d 0x3bfe08886e5060d)) (q (w 0x39ba78ec5ab1e39 0x9c0158e6f8c52 0x1dbc3a54f458222 0x1f1a7a4c5651e8f) (w 0x75c47d84c107ea 0xc1c18280df01f2 0x3d2e2e981110dca 0xfb27a6c6331149))) (q (q (w 0x14e473185651c66 0x1c6c4578b2d1c67 0x2400688a309ce 0x312448b4f4f8016) (w 0x25441834c498222 0x3d3c08886e51892 0x3400580091156 0x15942c58f369e9f)) (q (w 0x228c4558f4f1d82 0x3cde0058009001a 0x3d3e29b87690e65 0x1cca7a8c37f0ebd) (w 0x3b9e79b8ee70a6e 0x1d7c182829d1af9 0x35f608886e506fe 0x21bc44e8c8f1e99))))) (q (q (q (q (w 0x29bc47188c51e8a 0x1cdc767801b1262 0x35f447782c11e42 0x3445183510ed2) (w 0x3bb2498c00b0012 0x24c448b4d7d9e8a 0x245a498cee711ee 0x22742e983f51cf6)) (q (w 0x6c61f88e31e8a 0x2b6c5558b37154a 0x130427988431092 0x23cc47d80c707aa) (w 0x15142a0852b1142 0x22cc3b787330e62 0x2c00488a31262 0x23dc08886e5001a))) (q (q (w 0xac79f49319dce 0x4443728061004e 0x237c0c78cf6954b 0xb041a18e57073e) (w 0xc0c48b837f11de 0xac1b482bb044a 0x4440308029004e 0x30fe36e88b90f22)) (q (w 0x360404185af12a1 0x240f989170316 0x30fc77f83050222 0x4443728aa50c6a) (w 0x22b45ad8ee711ee 0x2449888ab0e4a 0x2a9636e800d0016 0xdec04186c51e85)))) (q (q (q (w 0x75c2f2830506fa 0x247410688a710d2 0x18dc0e482af1876 0x1b9436e8aa5111e) (w 0x2d4477388f70222 0x22d459b88af16aa 0x22ac39288ad16b6 0x3400580091262)) (q (w 0x7144a58a8a954b 0x17642eb847509e6 0x2e746cd87090e16 0x234400e83d515b2) (w 0x3712545c1c911b2 0x74173894b018e 0x30fe0e488d911a2 0x20946e2825d0425))) (q (q (w 0x2364468801d018e 0x20961e783d70392 0xba41a6834f0f3d 0xb0c544877f104a) (w 0xf5c1e78c3f058a 0x188c44e8c59119a 0x240e48a8b114a 0x2344006800b003a)) (q (w 0x7145ef4cf791b2 0x13dc3868d8b08ea 0x2364468801d09e6 0x10826c0cb551616) (w 0x1e5c544804307de 0x234400e8a8f17be 0x1e540214dc591b2 0x11d41e584251512))))))) (q (q (q (q (q (q (w 0x31c0648dc508de 0x9840e18d810182 0xf542e985f915b2 0x18c431288f3113a) (w 0x2a944858cf711c6 0x3b9c47b88d1003a 0x22bc5aa8b0b16a2 0x1c9445a8835166e)) (q (w 0x2c00489311156 0x3d404143cb801a 0xf2e1e588e6954b 0x2e2a483c66b120d) (w 0x1b942898b7501be 0x12ec21e4b8b8222 0x20a67bc02d004e 0xc240ff840706fa))) (q (q (w 0x2e2c06f8903060e 0x1b9467b83eb0a26 0x2d6c26083cb0222 0x24c4455871f115a) (w 0x23dc006800b0012 0xfd45c540839dce 0x238c11581f7113a 0x2d6c04188f31516)) (q (w 0x22b45a88b0b16aa 0x9c260871f115e 0x22ac77388f70222 0xac45183cb1262) (w 0x20e0058009001a 0xb8446f83a11e95 0x70c0e58d81018e 0xa8c2e98bd715b2)))) (q (q (q (w 0x8ac0fb822f113a 0x2d543c88a8b11c6 0x22bc45c8b511616 0x9c01583d50e4a) (w 0x22ac77388f70222 0x3400580091262 0x3cbc45243a18796 0x228c04188c30742)) (q (w 0xf2c006800b0012 0x1c7c61a8b8a8107 0x101c47d889d0982 0x12d421e83eb080a) (w 0x3b9c47b802d004e 0x2c00489311156 0x44225ac3cb001a 0xa8c1ce4a8b9e76))) (q (q (w 0x22e44718791045e 0xac1b4871f1b3e 0xf2c49888ab004e 0x2400688a30686) (w 0x237a67bc8ef0016 0x238c06381f3154a 0x22bc5aa891d05ca 0x33dc3928307060a)) (q (w 0x1b941d088a5096a 0x22ac77388f70222 0x228c1a182c11262 0x23bc0058009001a) (w 0x75c5ba40838106 0x1024545889d060a 0x2c00483eb080a 0x101608886e5001a))))) (q (q (q (q (w 0x101425ac529087d 0x1d7a202c02d004e 0x1a7424d8a8b0b92 0x10f421f84a91af6) (w 0x2400d802d004e 0x2a2a552c00d0016 0x37c4818307080e 0x2a941f585131716)) (q (w 0x245c20288fb0982 0x3b9c47b81110dca 0x22d444d88ad16b6 0x20c77a888f0e4a) (w 0x2449888ab0796 0x239a041c00d0016 0x20e04188f30742 0x7416282c31511))) (q (q (w 0x175c2fe43a191a2 0x1c2c56c43cb8792 0xba2202c1c91c7a 0xc32498c3590186) (w 0x3fc7994a8b81fe 0x444372800b00fa 0x3c5c6778202954b 0x2e2e30186e50016)) (q (w 0x33be1e783a117bd 0x33de46c801d08e6 0x23dc0638b7f05d1 0x2e2c1898c7d1142) (w 0x20c08886e50392 0x340058009111e 0x13c47a488b296ff 0x23dc06384c316e6)))) (q (q (q (w 0x243c1898c7d1142 0x2d5458b88af0e4a 0x19844518b7f0ffa 0x2c43380830222) (w 0x180c5528147001a 0x31625c5c00900be 0x244478b7f160e 0x2e2c473800d0016)) (q (w 0x180c02f8aa5028e 0xdfc48b4aa58012 0x32c2552c111154a 0x22f25bfc3430582) (w 0x227c48784c318fa 0x24741608d9f0fea 0x2e2e006800b0012 0x10ec21f84bb0c6d))) (q (q (w 0x174c5c588e69b8b 0x223c4338aa511de 0x2e2e006800b0012 0x23bc5c5834311cd) (w 0x23be48b85a9154a 0xb9c131834f19ed 0x2d5462c88cd05d2 0x30fa552c1c916a2)) (q (w 0x11cc1e788250742 0x346d04825954a 0x373a5c5c02d004e 0x9c6e24c3f87ea) (w 0x71c1064cf7805a 0x2d5441242a98552 0x72445788cd15b2 0x22ac451871b1e06)))))) (q (q (q (q (w 0x174c04181110626 0x340058009111e 0x83c0868dac904b 0x36860718dac821b) (w 0x18146bd8c191215 0x12c42b288b3122e 0x20ec6138b730a26 0x360c3d380bb01c2)) (q (w 0x2364468801d03be 0x2bb444d88af1616 0x2c004888f116a 0x2d6c6d084c9001a) (w 0x23bc47d871b115a 0x299c2b58a8e83bf 0xaa40868281184e 0x2bb46d081df0c12))) (q (q (w 0x22b45858aaf16b6 0x7438d88af116a 0x23ec26488d911a2 0x2b6441288a111de) (w 0xf5c56b86610ba6 0x2444788cd079e 0x144a086c00d0016 0x1bac6c1860501c2)) (q (w 0xabc5768da1041a 0x2a9400d8851112e 0x2e2c06384a90976 0x43448785411146) (w 0x233456c83cf114a 0x180c46c88d1003a 0x23ec264888f0ba6 0x2c41288a111de)))) (w 0x86c00d0012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(3,14942159955973048942596),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(27,106663500726409),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(33,145138219417609),(34,145140366901257),(35,145140367032329),(37,92369178460297),(38,109961364504713),(39,13423149193),(43,15089778950057228369924),(55,14942214005766452543494),(59,873787398823231620),(60,873794545850138756),(61,932351786366419076),(65,1507461),(67,162731278016529),(81,126033542186047456325828627),(86,1810577),(95,128657424261157),(101,10182836931263069331474),(102,10182981046451145187346),(103,10182981059645553156114),(108,85772108734610),(109,116558702747794),(110,116558702772373),(119,10256777031044749778962),(128,819742003801809042),(129,963857191877664914),(130,963870386419859607),(131,963870386419851410),(134,881502774680547282434910756900),(136,1491077),(137,84634547578176125953818644),(170,175926021586973),(181,972894631594852509),(190,1144045709810909342),(202,1297054836638056472),(206,88521290514584),(214,11476992165),(218,589330491430653589614870552739),(224,8670825501388973662362),(226,1387155418031472669),(230,10773132750418941878306),(231,76171182144862937689981130),(232,11275640994),(233,11544076450),(234,11544101029),(243,10846928735012546469922),(244,10847144907794660253730),(245,3088713),(256,819750800968704162),(257,1035923583082487970),(258,1035927981128999074),(259,1035927981531652258),(307,1071985919098699949),(319,579412764798963876194101248154),(320,1333126515751460900),(322,1153051261744062588),(340,162730741145638),(341,13577366650333440614441),(344,11216124826914795126824),(348,97318457409704),(349,131954214576300),(433,16912982202),(434,14228742341),(453,139650796044470),(454,131957302050973),(458,17115575191167699038926681480905146372),(459,31133049957880832020783129),(460,1603418372716699653),(464,1751973376999989299),(470,1544788553761251383),(472,128451984265228652957433923),(485,195717969240100),(492,11953868503918762827842),(497,112163609419970),(498,116561655931074),(499,116561924366530),(500,116561924391109),(502,114857250896190319161475125),(511,12027664488512367419458),(512,12027736550504854511682),(514,13134464626585258762260),(519,963883583378350274),(520,1035941177416278210),(521,1035945575865450695),(522,1035945575865442498),(524,589329584920319404785757773849),(534,614090803816416128959495078054),(551,7018530795329298214214326133735450),(552,8781713157805590569165),(573,140754468577483),(586,118478825837213285475287046),(600,1513254010252525640),(601,1513271052884099148),(602,8560257634635324358792),(606,1080978823360118984),(626,8892402627248079052966),(629,107605761522903003248869412),(636,128657424294033),(640,1121523315305283753),(647,1603350194404737092),(651,11807303349947760787501),(657,990910129817329860),(662,968389381894627481),(685,68727597662261),(686,950372784764707010),(698,230284051237417362433687814148),(733,12629004705464568999712994250933190660),(760,15385147558010427162674),(773,141296975978588),(809,14056914439506498437162),(819,13577312605488443662409),(833,2515296122368746694291070814126084),(841,138554573168874),(842,4827795385798881102874204657811588),(877,208915598762037),(882,1466501),(903,237501088940082),(938,1139543212715376828),(955,1603340848152879149),(956,136903761469512),(957,14499438098204019703812),(958,9187564044874977255511),(959,14647012050793696116740),(960,14794586003383372529668),(961,14794631044877875544068),(962,175926021562405),(963,15089787958356128956422),(964,1603343596932317220),(965,7969876225090996854855),(966,70126184003809280507003025),(967,26297272829387928985026585),(968,3547457),(969,1711436585461702748),(972,3252489),(973,208915598762044),(974,136903761469524),(975,14610163604140780027908),(976,14794640053176776130566),(977,14942204997467551956996),(978,129660319644891343849947155),(979,14351918195407746891782),(980,12617964804669589348377),(981,14610172612439680614406),(982,233103042428978),(983,231453774987314),(984,100063678734341),(985,235302065684530),(986,3514711),(987,195720653922372),(988,3219733),(990,3186967),(991,26297272793356932942807065),(992,3449113),(993,255045269985462691974577700889),(994,1085496168627888273),(995,31133455808773400576704534),(996,3186971),(1000,170980971003954),(1003,3252517),(1004,3186983),(1006,3252519),(1008,3350823),(1011,68727597834300),(1013,3547433),(1014,3186987),(1015,17614096474918247351157474233877225490),(1019,1121515618656460869),(1020,3449141),(1023,3547445),(1024,128656686538949),(1026,3449143),(1029,3547447),(1030,3383611),(1031,3416379),(1033,3547451),(1034,11695578040494670872580),(1036,106663500726277),(1039,3984938119419493163028),(1040,3383643),(1041,3514715),(1043,1582216129875072045039775274549252),(1044,3252549),(1045,3187015),(1046,10883876259756947587076),(1047,3252551),(1048,1333127614860410888),(1050,3481929),(1051,208915598811195),(1058,544986138151632969),(1059,3449173),(1061,27808503967444253712728089),(1063,1076469725167599760),(1065,3449175),(1067,3416411),(1069,229254751731762),(1070,106663500726289),(1072,106663500726417),(1075,981891382267494490),(1076,873800593164091450),(1078,9731121189),(1079,3449189),(1080,441400597741617202),(1083,3023207),(1085,3449191),(1086,4058747620859629420614),(1088,3383659),(1089,3416427),(1091,3481963),(1092,119989245278008415965200388),(1093,3187055),(1095,873790697559441448),(1098,563012083210747952),(1100,3022969),(1101,3481969),(1102,1035934577795940454),(1103,227055728476210),(1104,873787398353469464),(1105,106663500726324),(1106,900826588974825544),(1107,1053948976305422442),(1108,139650997174418),(1109,1116999371088609400),(1112,544989436686442532),(1113,1135013769598091388),(1117,873798394140835894),(1118,954869784503271508),(1120,195720318181444),(1121,963876983758012502),(1125,16107577515),(1126,195719982514212),(1127,1400997),(1129,72846340961481333518287016),(1130,207264854605860),(1133,881501563540767069599198150660),(1141,8781695141206178521257),(1143,118208775364711),(1144,13208364209366475923529),(1151,1603350193733214249),(1155,128651786952813),(1161,71032730817084561135534275),(1165,11806425146921314607145),(1166,169328750534697),(1167,1121523315104096440),(1169,1387177408666705961),(1171,71939609680752668994322564),(1173,923340188796805266),(1175,4612172440176049930260),(1176,11363757328497979400217),(1177,623994324130717185556929355971),(1179,7932955736791659724947),(1181,8043600154838470156311),(1183,11364014073260701827113),(1185,1531271707766530077),(1187,1071984270166769859),(1189,1387137825644060713),(1190,65289853509026811628535944),(1192,117657945956498),(1206,981897980142665818),(1324,8560329690579088072873),(1325,7969961829224420925593),(1326,8560329705973257412771),(1327,1071986469458452675),(1328,66527030820914),(1329,3121509),(1330,4612194975768520573001),(1331,14462598659850004201478),(1332,1582191371073917402547305542893572),(1333,2089281327771555914135819929124868),(1334,208915598770229),(1335,208915598811189),(1336,9335119983611806351492),(1337,2761003),(1338,3375225),(1339,2941049),(1340,2809977),(1341,3383607),(1342,4464575970688150986793),(1343,4464575970687882510377),(1344,195720251088973),(1345,1541626553982344917482255098626052),(1346,1541626551262151142884897198227460),(1347,14124589081768713752801872549542674436),(1348,14351864145614343290884),(1349,7932955736241568268447),(1350,1612350796187099174),(1351,14499483139698522718212),(1352,1261037034668236822),(1353,589330491430522965431245996164),(1354,76473302905766062459060356),(1355,9335047917222749143172),(1356,66527702040612),(1357,69958594530104525375331509517569540100),(1358,129208120131762),(1359,1400652473018236948),(1360,208915598770235),(1361,128658297348243),(1362,126035423992666192624295956),(1363,11437445230550093021225),(1364,11437373172956055093273),(1365,3481957),(1366,3984938122718229372978),(1367,3481959),(1368,2941239),(1369,2089303614319446410256819423412228),(1370,1697890048424689684),(1371,3088741),(1372,7010609527555657932954),(1373,1121517267924459668),(1374,1616818657256849444),(1375,8744747603266966757530),(1376,7010605019008228155546),(1377,8744671015681398014084),(1378,1342104578082299938),(1379,4058747620859629420617),(1380,1121523314097201315),(1381,1630365194897940522),(1382,1071985917487964323),(1383,9408915964909761839248),(1384,121510263562434),(1385,1769969080590188548),(1386,140204444156057),(1387,195720318345252),(1388,1603335349118509092),(1389,3383655),(1390,255045269358160792482652389396),(1391,1387177408666705956),(1392,13208364211565834723401),(1393,136905372795096),(1394,136905372786904),(1395,2531449),(1396,215427259202817858582060670998),(1397,968391031363518614),(1398,1540287703248683087),(1399,1540287703517159503),(1400,8560329705974398525606),(1401,3514697),(1402,229254751617060),(1403,1040449725718405270),(1404,169328347856901),(1405,1540278906819895321),(1406,13208364209366475857993),(1407,3088753),(1408,2924665),(1409,66527030706212),(1410,544996034964373574),(1411,2924853),(1412,3800335553099242700820),(1413,3416405),(1414,89463499352823209046384676),(1415,2793781),(1416,3984960641266122113097),(1417,1607831801718931476),(1418,139104932790456),(1419,3514709),(1420,1932090974889607188),(1421,495455339551440964),(1422,3407993),(1423,13135135742100748836977),(1424,544986138151632964),(1425,544968543817842724),(1426,33249260510082084213694514),(1427,2548021),(1428,968391031161823382),(1429,1333127614860394504),(1430,3416445),(1431,3121529),(1432,68727597662268),(1433,1153061708514517182),(1434,169881123831858),(1435,3481897),(1436,208915598639163),(1437,12544177830023884349465),(1438,186922815889413),(1439,1603350194404778020),(1440,3448953),(1441,2629753),(1442,66524614721568),(1443,3449209),(1444,8117540287063797637321),(1445,1153058409979510985),(1446,3514649),(1447,9335137999109827461252),(1448,3416421),(1449,1607825203843858440),(1450,3416373),(1451,2629941),(1452,1153058409979633880),(1453,3383639),(1454,927846537807249552),(1455,8781695141208057897161),(1456,1607807609510068232),(1457,1148521271623344282),(1458,8781695141208057634985),(1459,196819494158374),(1460,196819964190790),(1461,3121493),(1462,1391681010508718133),(1463,2924855),(1464,9187302805307043135638),(1465,1531292598890307604),(1466,66527366266918),(1467,8080529691030267969683),(1468,68727597834332),(1469,1035941177416278213),(1470,2531625),(1471,486445388564701225),(1472,1531270607113969684),(1473,23892639749),(1474,230905831366709),(1475,1603418372179566597),(1476,69518584679072394235232329),(1477,8486475169087610232965),(1478,186931338715141),(1479,3615976216347537866788),(1480,128651249950725),(1481,8523224525002509672598),(1482,544982289659494420),(1483,6789226075724801400982),(1484,9445818463007429755055),(1485,77380144857964063808151721),(1486,13135613054937746448420),(1487,8781695141208057831625),(1488,1148497627961860181),(1489,77380144830941916288123055),(1490,1121523313090568337),(1491,136903760986184),(1492,129206912049330),(1493,8744810654758710935684),(1494,9445872496305608679618),(1495,1085495069048692899),(1496,70126220762173494508462216),(1497,77380587593322185016606852),(1498,169881795051556),(1499,57491281263333675548262985215131041796),(1500,3121273),(1501,68727597793372),(1502,563016481458970716),(1503,563009333626634308),(1504,11363577188362316300313),(1505,208915598639157),(1506,544986138151632916),(1507,13208332681418425950249),(1508,208915598762076),(1509,77380661380261092231422044),(1510,1540287703248683081),(1511,68727597793333),(1512,3984938119419493122068),(1513,32644613074284487656251417),(1514,66527702040644),(1515,1603340847549161545),(1516,12544200349122673680409),(1517,977365241510404165),(1518,25234964625),(1519,14315015698961427202052),(1520,8523251546600273944726),(1521,8597223162781037666373),(1522,1396149973036736534),(1523,195728975896679),(1524,169328750534692),(1525,139102986403949),(1526,117657475653715),(1527,1387141124380139545),(1528,1396163716932083743),(1529,1441184320042999840),(1530,139104396083420),(1531,139104395952237),(1532,1396148323769270294),(1533,11437373171306787651609),(1534,1477228511432826888),(1535,1603340847549096009),(1536,933483866575033789441976475687),(1537,9187523484437563342993),(1538,486442641329111076),(1539,1396149973305188374),(1540,196271215042620),(1541,136903761469526),(1542,9187564047075276095664),(1543,8634112169872106864802),(1544,544994935720812585),(1545,8560226109437798056007),(1546,544968543817728020),(1547,1603410124768157804),(1548,1148557009375559900),(1549,9335137999664952508592),(1550,233653469462564),(1551,140754468692156),(1552,1044962120432017571),(1553,8781690634857772146851),(1554,544989436820758578),(1555,1531274456680013844),(1556,12618036865013211799574),(1557,13209012797537443446854),(1558,1531274456680013892),(1559,1761425),(1560,1657386792662171689),(1561,544986138285875220),(1562,3088727),(1563,9408897926320587399322),(1564,66526292647958),(1565,1603343596931948585),(1566,235851083300886),(1567,99135717629538678218235929),(1568,1387141674136051732),(1569,1860040527677153333),(1570,2810167),(1571,11584834533905645584410),(1572,1564805),(1573,1071986469458731210),(1574,4464526443738177118233),(1575,29621818855846707108134953),(1576,34156102471260893316792361),(1577,13208364209366475661353),(1578,11363577184513824161817),(1579,195728975347780),(1580,1603340847884443689),(1581,128658296758419),(1582,1032507282617525124442947469348),(1583,111230621285991657998114864),(1584,140754602025023),(1585,140754467790909),(1586,1387141674270367780),(1587,1612350796187099206),(1588,1387141674136125481),(1589,13135230329793323671697),(1590,1139531116745236628),(1591,131951127142509),(1592,1715904446934171684),(1593,4612100382582012002345),(1594,1612349146651091017),(1595,131957099831405),(1596,188029843726418),(1597,140754200363221),(1598,136903627808901),(1599,13135613063733839470612),(1600,1540281106178695193),(1601,17249018001),(1602,1017928977594400950),(1603,2941271),(1604,175934678630432),(1605,1477227412391010374),(1606,1531274456545697812),(1607,13134644792563941941321),(1608,837767947586076827),(1609,71032767638504118662086810),(1610,1657393389933281360),(1611,4612100382582012002324),(1612,9445818460252811534445),(1613,124258908332215),(1614,9187564047075007660208),(1615,1603350194404778052),(1616,1657386792527724585),(1617,1603343596327903268),(1618,197368176328774),(1619,9408681751339450286230),(1620,1387141674538803236),(1621,1711436583985127484),(1622,9335137999112042094736),(1623,195720318378052),(1624,3984960623671788322857),(1625,77380587629354282248519824),(1626,15705358435),(1627,9150512897751291920504),(1628,3984960623671922565161),(1629,102266795630643),(1630,140754200363223),(1631,29622077164319030540410921),(1632,1153058409979502793),(1633,1927599471299543090),(1634,77380661380308926557708457),(1635,1153061708514156719),(1636,170428262178854),(1637,1053944575775555645),(1638,1148554810352271576),(1639,13758865594),(1640,1540278906820108367),(1641,1139532213303509124),(1642,9335047913924214259844),(1643,8818439988574923710608),(1644,596758434119163686108693807280),(1645,1040435979809480854),(1646,8523251547150365376681),(1647,4612194985665668489257),(1648,196819964190758),(1649,8892402629447102603466),(1650,108211478923908318168162326),(1651,981901272838471763),(1652,124259512541362),(1653,8670825501939333480611),(1654,767592950577887103354531102742),(1655,22100139622928278676362561616793960452),(1656,68727597793340),(1657,7822104082230603603991),(1658,855787295844130979),(1659,74961887291268948945076357),(1660,1153058407294771353),(1661,13208377722364716834889),(1662,855786745484361789),(1663,9777071615334374490116),(1664,1396207703839662130),(1665,3210048751039504760857),(1666,1711436585461702716),(1667,188022595969094),(1668,11363613217159335264285),(1669,11363757328498918924313),(1670,1071985919434211494),(1671,1071985919433949255),(1672,1396176911071592495),(1673,1711436584051974173),(1674,8892398125842777112708),(1675,71938096872088344611627174),(1676,65289410679062857581273236),(1677,1062978720179642575),(1678,8781690634858913194150),(1679,138552223965340),(1680,3984978655114875707442),(1681,107603031895715890569510980),(1682,13135135749246232125508),(1683,1603421121025122372),(1684,102265051635858),(1685,139653681225837),(1686,126458200121538),(1687,65289927305004255789858948),(1688,8892402627248079315142),(1689,8781708649256885633186),(1690,596759038692808002157692452996),(1691,8781690634857772081315),(1692,8818561578617231671459),(1693,119857237680274),(1694,1053942376752324662),(1695,1540278906014588953),(1696,68727597785148),(1697,4827795385798881102874204188049540),(1698,1441220604195168304),(1699,562090067762867631467000905860),(1700,1148536115567116432),(1701,8781713157803979694253),(1702,1396149973305188390),(1703,9408915955557671419990),(1704,15385620503041577467954),(1705,229255087276082),(1706,1531274456545771597),(1707,3615931166055666696233),(1708,441397847418904617),(1709,140204713033918),(1710,8486326531056171548839),(1711,4605253625684767295239061072528333671166427140),(1712,1153058407294886041),(1713,1153058409308422345),(1714,1153058409308397769),(1715,139650191056955),(1716,123875410563966681466545386598760192196612),(1717,1153058408301519001),(1718,1153058408100192409),(1719,1387248334481612853),(1720,229255355711538),(1721,66524413337641),(1722,1076477972109123778),(1723,1441214007326769193),(1724,4683302147832440875226235008871917653831237636),(1725,1657386792661942313),(1726,69955674170159444106998084484595548213),(1727,7932955736791659724953),(1728,8458094129719561315204217260228628),(1730,1878054926790713394),(1731,1032507282617525124442947469353),(1732,1153058409375523029),(1733,14351949740946371952644),(1734,1896066026362781769),(1735,170978017976361),(1736,1085496718383702214),(1737,1531273906789957709),(1738,109956867596340),(1739,15705137349),(1740,77380587566286841209553028),(1741,1603340845535633449),(1742,1697916437710413865),(1743,544968544220520489),(1745,10920801280799883444249),(1746,62266099929281262238433412),(1747,1540278907021221913),(1748,1387155418434150429),(1749,1896069325031907378),(1750,188022327517206),(1751,1080956277935153192),(1752,128657222557782),(1753,37782289553216984324653081),(1754,1603340846676647972),(1755,20106439628393494648384201385637363716),(1756,136355146301539),(1757,4685768992811240399326955795775620),(1758,8523364151435908554902),(1759,8523364151435908800665),(1760,139650997346483),(1761,139652338720851),(1763,837765199746654375),(1764,14499523693536048365572),(1765,1697913690206650441),(1766,8892402627248079429833),(1767,12101446958458664722457),(1768,15704285236),(1769,1540292101295194191),(1770,31132976130364993576517673),(1771,197368914526258),(1772,1531274456545533971),(1773,1071985919501590694),(1774,188022326992915),(1775,196271215050812),(1776,614080526323379183558149144696),(1777,510089935508051612032952303656),(1778,113261375897652),(1779,115708633899865784369771796588578694283268),(1780,208915598319661),(1781,1071986469458690091),(1782,1387159816480661533),(1783,1794181),(1784,10403119253),(1785,1333094629511577608),(1786,8781690634857772146863),(1787,990912328639266975),(1788,129206710583459),(1789,128106796474565),(1790,66499000698575874298183826),(1791,231454110531634),(1792,11806425148020826218537),(1793,188022327517254),(1794,12545227169837714227229),(1795,188022327394371),(1796,972894630654935123),(1797,972894630654402581),(1798,17047535715),(1799,188022327418947),(1800,563016477834649641),(1801,8117526774614708150424),(1802,111613853606082),(1803,13624737989),(1804,11437445230550361497641),(1805,1711436585461317677),(1806,1711436585461309485),(1807,1121528813870317752),(1808,12544168821175362166809),(1809,3858152796252067821123685783276885234803589124),(1810,940872212773613520461909590020),(1811,1878059875398467634),(1812,188022327492615),(1813,140754468643004),(1814,120960709206164),(1815,1139529467410686100),(1816,17181638801),(1817,7707843070483250018617475646259253),(1818,1603343596932210761),(1819,202317723713553),(1820,196269402898482),(1821,7932883669850363396228),(1822,107597534220986440384585748),(1823,117661368910023),(1824,1387212593038794788),(1825,1391674414445535273),(1826,120411020501140),(1827,616564567463073759923684302996),(1828,130304812990620),(1829,5192923331459193712010269698424964),(1830,1441214007326769199),(1831,187473309876274),(1832,3121467),(1833,1342130966160039973),(1834,544968543817842708),(1835,4464494904794943995929),(1836,139104395952316),(1837,85772108750997),(1838,1558296054712672282),(1839,990910679573217349),(1840,69521204589670402100863126),(1841,120960776315013),(1842,8892389116999288766630),(1843,62266099888742817472839812),(1844,12629146746706792224430061777502388228),(1845,8539203950212026318532644777803780),(1846,1387141674135920659),(1847,9187518980837935972488),(1848,1540278906216013846),(1849,7896161342680187682949),(1850,27808430166957159992410132),(1851,1153060608667254845),(1852,229253677752355),(1854,231452701007907),(1855,486442641329258546),(1856,9408686257138436554922),(1857,9445723876418527658136),(1858,1387163115082653732),(1859,13135468948544085729316),(1860,1896074820777844772),(1861,963211045192985788600021024774),(1862,1441220603456757785),(1863,4169446090902021226537),(1864,1607847196761096233),(1865,1896084169847906345),(1866,544997684701659216),(1867,4612172463815684169769),(1868,855786745484386458),(1869,139649251450917),(1870,18740564061042717273276436),(1871,8744603470484557111450),(1872,1143997874074738711),(1873,170980635459634),(1874,1896069325300359218),(1875,209464213651524),(1876,9445818454210262933664),(1877,1035945575865442501),(1878,8892375597402300137608),(1879,26297272829388478740840473),(1880,9445723876418527666329),(1881,633901773859670280180612595844),(1882,633901772531405614486912106628),(1883,3615931166055800913942),(1884,138554371817629),(1885,4612231000715101093913),(1886,8781713157805590405295),(1887,1878054926387961875),(1888,120960709206149),(1889,990912328639307930),(1890,209463542431794),(1891,8855310942778535420013),(1892,1724175665335251888982071854546948),(1893,14124447072712326717601454937149063172),(1894,56494056013013123156515318840518819844),(1896,1121515067961442473),(1897,75264229494198190269325506),(1898,616566079173800140566827647142),(1899,1153061708111863998),(1900,1400667318371532822),(1901,175925887361063),(1902,136904768676024),(1903,136903493566597),(1904,4169450583507002105897),(1905,136904768684241),(1906,26297272851906476877692953),(1908,1121517262420287541),(1909,37782141979269342450565145),(1911,1333127614860410916),(1912,1153058408301404313),(1913,1153058408234295449),(1915,1751954682080706564),(1916,111232612894837719207133231),(1917,596757225156504625426975752354),(1918,14094319715),(1920,1387141674136035363),(1921,544994935116832809),(1922,1693489812353597586),(1923,66527634800690),(1924,8892389116449197318345),(1925,93090719587568061463805988),(1926,544989437089210418),(1927,9335038906727510081684),(1928,169328347856941),(1929,563016481123033141),(1930,1531271707766693965),(1932,17249050757),(1933,1950088878576943126),(1934,77077691956538387585024133),(1935,139104932110420),(1937,463918595878469682),(1938,463918595878494258),(1939,1878046129221156901),(1940,15384994431772456689684),(1941,990912328840544404),(1942,139102919499909),(1944,544983389171138582),(1946,14021128846211247677481),(1948,3121473),(1950,1062978719843999946),(1952,1540278907021344790),(1955,139104932954332),(1959,140204444393656),(1960,1153061708312830135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2314103,get4 s2314103 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2314103 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c08681c911cd 0x436006800b0012 0x228c45080c71549 0x22d4392890f0626) (w 0x2c00487e5166e 0x77e0418111001a 0x2f6417485651dd1 0x228c45081c9018e)) (q (w 0x22d4392890f0626 0x21d45558b170ffe 0x4440ef810d10e6 0x2c004888f0106) (w 0x43647788fb001a 0x2cb44518e330639 0x3b7c455871b115e 0x37bc433810d117a))) (q (q (w 0x20c006800b0012 0x33dc29a8e72821b 0x14345e683eb114a 0x22ac38d88ad16b6) (w 0x180c006800b0012 0x43425f88ef11f6 0x23bc2738e7283bf 0x4360068009021a)) (q (w 0x2e2c412c4bb1215 0x39ac74988a50cea 0x22cc2b28bc3118a 0x22f429b8f1f1cc6) (w 0x228c45081c9021a 0x223c47781df0626 0x34005801d0012 0x20c08888d911a2)))) (q (q (q (w 0x162c1f6410d8c06 0x3400580090aca 0xfb62648bcc83bf 0x1f6c3bd84cb1799) (w 0xd447368f0103ce 0xfb44338f2d1166 0xfd45ba86070512 0x398c47d853511e6)) (q (w 0x234400e81df1d82 0x228410485d305d6 0x2d5459688a3061e 0x2d6c45a8aaf115e) (w 0xc44455871b115a 0x240888083021a 0xba21f6c00d0016 0x44a477c34d0396))) (q (q (w 0x2a3c544879701c2 0x2364468801d17be 0x11c0c981168227 0xf3c1d0879517be) (w 0x1c3427983d707aa 0x11e06388d9003a 0x1e0c4318f290aed 0x2a9646c801d07ae)) (q (w 0x36dc5528d810bf1 0x2364468801d0386 0x71475d8b510ba6 0x2d5406388ef008e) (w 0x22bc58588b7169a 0xfb447b82090e36 0xc44455830f1142 0x444041810d1146))))) (q (q (q (q (w 0xb9c004800d0016 0x23dc06388ef008e 0x2c2c5aa8b4d07da 0x228c38d88af116e) (w 0xc4418788ab1142 0x2c004810d0412 0x4360418111001a 0x2d442798d811181)) (q (w 0x102425a43ed9616 0x2294089862b1186 0xfb41eb83d5079e 0x11c17381c50386) (w 0x2c0048b0b16aa 0x31c0168027001a 0xc44782404791c6 0x2c00481110106))) (q (q (w 0x2d340234113801a 0x238c08988af116e 0x33ba023c10d1206 0xd3c27983ed87ae) (w 0x2d5417382e90e1a 0x12d646c801d1616 0x1dbc460c5410e5d 0x2f7c2b988b311a3)) (q (w 0x2438683a109e2 0x2364006800b003a 0x1024297843e8743 0x238e313802d004e) (w 0x229c34e81d71bb5 0xabc61d86eb041a 0x240c006800b0012 0x209447bc1c9021a)))) (q (q (q (w 0xb401384430952 0x2aac25a88970fca 0x189c1d082e70ff6 0x2400583d5114a) (w 0xc741eb83cf001a 0x240c04181090412 0x31c02381c9021a 0x241ea88a50a82)) (q (w 0x82418e800d0016 0xe8602380830212 0x238c5558e3d11e5 0x130417388c30ff6) (w 0x3400580090e1a 0x2c4c20244b58392 0xe84279482587aa 0x424104831d096a))) (q (q (w 0x240c06380470106 0xfb42fe43a1821a 0xb9c174870b069e 0x21244268aab0ffe) (w 0x7402381c90742 0x6a00ec0c711b2 0x110c25484bb11ee 0x209445285410c4e)) (q (w 0x44c447831d096a 0x2aac44d8b37115e 0x7447787fb16aa 0x9c006800b0012) (w 0x4344818083005a 0x336200ec0c70212 0x7fc15c87010976 0x31f43108d910c32)))))) (q (q (q (q (q (w 0x444030800d063a 0x2d92016c5e50d62 0x1ac42f2802d0c4a 0x19d4335890b114e) (w 0x3400580090cc2 0x35f4487402d8222 0x2c0048b470e4a 0x434481802d001a)) (q (w 0x231453640478106 0x240c041802d008e 0x38b44a8402d821a 0xe741b4830d03be) (w 0x7dc31282290546 0xa4013802b063a 0x43448180830dca 0x7445e81090222))) (q (q (w 0x2074004800d0016 0xb44598f1f118a 0x2c00e88bd0212 0x1d2a013c009001a) (w 0x9c34b81df1e32 0xb4459806100c6 0x2c00e88bd0212 0x9e4628009001a)) (q (w 0x1d4c3a787710d2d 0x2314030806303be 0x7445e802d1166 0x24005800d0212) (w 0x40a013c0270682 0x134c4a840298306 0x240c08485e50e2e 0x7445e86e5021a)))) (q (q (q (w 0xae004800d0016 0x4440fb8f1f0639 0x22cc08689030106 0x42400e88bd005a) (w 0x11e004800b001a 0xac0238c490619 0x9e01381110dca 0x9c5a38f1f1e09)) (q (w 0x22f4084802d1166 0x24006800b003a 0x9e24f845e803b 0x239a015c7630ebd) (w 0x37c28a401d803a 0x187c18688fb07d6 0x75c60085e50d86 0xabc61d820d114e))) (q (q (w 0x2d4408689030dca 0x22b45ad88b5166e 0x2d545f4886906fe 0xc4c4558725115e) (w 0x228c187888f0392 0x444041801d11be 0xb6004800d0016 0x61c78e89070e7d)) (q (w 0xd447408b631a76 0x2ccc3b188b306ce 0x17c1bf802d1216 0x43448186e500c2) (w 0x2d545f48869165a 0xc4c4558725115e 0x228c187888f0392 0x444041801d11be))))) (q (q (q (q (w 0x245c004800d0016 0x17943638ebc8013 0x365b68ade8017 0x130400ec0c71049) (w 0x11e2a08d62805b 0xb9a02fc62d1181 0x21a2030c1c30586 0xafc16088bb194e)) (q (w 0x2401d8039057a 0x1dfc131879e80c7 0x1c2c16289430bf6 0x1841e782e705d2) (w 0x20e26084f30392 0x4360e381bf1509 0x2a0a088c0e30a21 0x1d12089c3d7079e))) (q (q (w 0x1d943a541df86a2 0xfb63b2874e8743 0x12d62f286c30c3d 0x51a372c2bf1645) (w 0x162c5fa416382c6 0x23660b08144912f 0x2438a85251a5d 0x238e58087b691bf)) (q (w 0x362473c48707c5 0x23de28388f382d2 0x309a47dca7719f5 0x29e428649039d9a) (w 0x235c08982e8920f 0x25c2485c919010a 0x44c4ab8ad70c56 0xd043a886610106)))) (q (q (q (w 0x2c2c5aa84f31216 0x22bc2b3856b16a2 0x21446b8721189a 0x304c06384c91232) (w 0x14444b680e10a1a 0x13cc2b283c50b36 0x150c4a980c717b2 0x23c039807100ea)) (q (w 0x22bc58584c1012a 0x20e71888ad16b6 0x29c22b3c0091529 0x24549490b8012) (w 0x1ae004806a921f 0x2a5a48bc0091585 0x245a749438012 0x2a0e0048baa94e3))) (q (q (w 0x3452549c0091765 0x2434a4a958012 0x2a5e0048cd28d2b 0x351a552c00919a9) (w 0x244934ac38012 0xf6004803c924f 0xea589c0091a5d 0x2403d403b8012)) (q (w 0xe6004803880f7 0x34d203bc00900ed 0x2403c4b238012 0x2d3e0048d4280f3) (w 0x36ea5b6c0091b49 0x247254b8b8012 0x2ece0048d989757 0x38ea600c0091ccd))))))) (q (q (q (q (q (q (w 0x2475a4c138012 0x260048eb29893 0x209a63ec3a91c0d 0x1cb41124cd3855a) (w 0x3356049808f0452 0x17e41ea8f4f12c9 0x1a74304887916a2 0xd8266cc6610ba6)) (q (w 0x33be02d805906fe 0x6bc32f855d0e2d 0x81c00c81b10bda 0x1cc03a875f19de) (w 0x1a5c34d874f0c52 0x1c9c317805b00ba 0x258c3968cd9015a 0x75c31489710c66))) (q (q (w 0x288c70c89ee8abb 0x33de34f89ca99b3 0x27344e283f510fa 0xafc1784d159382) (w 0x34d615f8f229a5f 0x44009800f1141 0x2bc4a848a192a6 0x351e26a8ec29a87)) (q (w 0x18026b1c5f31d09 0x1a6a6bec0250046 0x4c45d4d818c4a 0x360e4ae8011001e) (w 0x18625ffc67f17fd 0x36863128d9983ea 0x29826d2ce850bf9 0xd7c5384db78986)))) (q (q (q (w 0x1d326ddc74f0e96 0x164454b8a7106ba 0x133c4444dc59b76 0x12240b6806a9113) (w 0x138c27088ba9bb7 0x134c29284fe9bdf 0x1c7457f86e89c0f 0x17cc42d4e19855e)) (q (w 0xb5416b88ba9c67 0x38f63c388929c77 0x3852725c24d0cb9 0x198c3214e1594be) (w 0x18bc18887309cc7 0x7245da891c9ccf 0x39ce1a289d4976b 0x39ee2208eab0885))) (q (q (w 0x3aae2fe870b05cd 0x4b409580a5020d 0x83e086820e9d67 0x23c0fb830f0459) (w 0x1c47594eb58126 0x49a75dc091011e 0x6ec05b82291a02 0x24404786e505ca)) (q (w 0x22bc5aa82bf0126 0x340638e88ad14f6 0xd444c087651c61 0x1c403a8de51a02) (w 0x3aec18c898500e6 0xc6638c850b05d6 0x25d238cc56912c9 0x1a7436186e90cca))))) (q (q (q (q (w 0x216c4018aa89a03 0x3b062d089689d7b 0x2142761c3b911cd 0x14342fc8ecd96a2) (w 0x29b2767c3f507aa 0xf8a76fcaab118e 0x50c2b14ee78772 0x3bb61dc83e69dd3)) (q (w 0x29ba77acc831c61 0x37277fcaab118e 0x13ca782c5470a76 0x3741ea853317da) (w 0x3c144b180b712ca 0x2c5c77a853700b2 0x3b9c283405990e6 0x302a06ec7110a76))) (q (q (w 0x2c5c06384f30982 0x3744b283d510e6 0x1740568ef500b2 0x1642a2895280b3) (w 0x16677a87791dea 0x316433086750509 0x1e34319872712ae 0x25c477a80ad0a76)) (q (w 0x300c2ae898481bb 0x31644ab8cd5040e 0x74c77a80730cc2 0xa164b885ed00b6) (w 0x15760568c830e95 0x15744c08c8f0f39 0x17ac06e8963050a 0x3764b880591dea)))) (q (q (q (w 0xa164ba80bf0f11 0x1d2c3958727045d 0x19840e4898112ae 0x25942fc85fd191e) (w 0x14bc29287f712c6 0x17b406e897103a6 0x16c02c82850bca 0x2b42e88093011e)) (q (w 0x14ac77a40599dea 0x1e341df843c81bb 0x15a42cd896c850b 0x16602c895a8abb) (w 0x25e42f286210f89 0x24c64e472b80b2 0x1dcc3834779812a 0x25a43be87790c92))) (q (q (w 0x3bd404a809301ba 0x2b1a06ec05912f2 0x14ac4b486498982 0x1cac4b885d10d3a) (w 0x30fc4a947799dea 0x2bcc295854512d2 0x1c0c33085f910e6 0x174404a80930ef2)) (q (w 0x1c9c1ea872b12e2 0x37431789571dea 0xa1206ec05912f2 0x3744b1852f0c5a) (w 0x23c02e89651dda 0x1644bc8ef5012a 0x16677a85370e56 0x1c1a06ec5690e79)))))) (q (q (q (q (q (w 0x25404987010eae 0x174433a8bd4850b 0x1c9e02c897d078a 0x17f2395c76b1c61) (w 0x1c6c4578b5110da 0x25e4142863112ae 0x174402e83e30e4e 0xee41e2805912fa)) (q (w 0x1c9e33a8bbe850b 0x166c29a871912d9 0x1c6c4578b2d0e7a 0x1cc03880750cea) (w 0x25f238cc05912fa 0x13e23bcc05916f2 0x25944b885070bca 0x25b42648569179a))) (q (q (w 0x1c6c4568b5b0b36 0x258c3bc85a112d2 0x1cc03880750e32 0x1c6602c897d0e22) (w 0x13fc4b28ba116f1 0x1644be87110e32 0x25f43b58bca8e33 0xa1438c897900b2)) (q (w 0x259429a84fe8ef3 0x1c444b187791742 0x1ae45c44779850a 0x25b438184c90d3a) (w 0x16842cd876b12d2 0x24c039807100ea 0x25823bec5d1012a 0x1df43bc47899672)))) (q (q (q (w 0xa16142871912f2 0x132438ccdcb0e35 0x1d42cd8ec112da 0x1644be807300e2) (w 0x1742f286988ef3 0x17434d477d80b6 0x14d44b2478d80b6 0x22bc596873d1742)) (q (w 0x1644be86610e36 0x1df44b8877912c6 0x1e3439582850e72 0xa164c28739050a) (w 0x3b9a395c5bf0e05 0x19ac2fd47798a6a 0x1e360a1833c8efb 0x1d2a142c0ad0509))) (q (q (w 0x29c2b1864f0b7e 0x13e42f685eb10c2 0x2b4388850709fe 0x2fd2327c2851302) (w 0x14d431a879d8d0a 0x13fc27c85e500b2 0x260405687110a0e 0xc7418447c5850a)) (q (w 0x1ea40eb895d0452 0x25a41fa84c90c1a 0x23c29a852112c6 0x29438985d10126) (w 0x21840e980d312a6 0x2abc02d85ed0bd6 0x1c6c4568b5b116a 0x141c27c85e512e2))))) (q (q (q (q (w 0x25f438880ad09fe 0x1d4327896d00b2 0x13e63e2807100e6 0x25e2327c05d0ef2) (w 0x1de602c897d11c6 0x2b42e88bf70bf1 0x13e41e282851302 0x1644be87791602)) (q (w 0x1de64ba84f9078a 0x109c5ba81d70451 0x3b9c049808f07d6 0x255c02d81d300ba) (w 0x22bc5a885fd0392 0x17944b883c50e3a 0x37942e8805912fa 0x1c427c87790bda))) (q (q (w 0xc1a3e2c07500e6 0x26141bf830d0436 0x25844ae87c50882 0xd0417282c1057e) (w 0x19840e4875312ae 0x2d445aa85f90bfa 0x2946f2871d115e 0x2dc3bc85ed10c2)) (q (w 0xee4773864f0a06 0x1d402e84f9078a 0x254047807300e2 0x2b438987110ba2) (w 0x1644be82851302 0x1d4c1a0839c89f3 0x256a327c6610dc2 0x193c56b85f90226)))) (q (q (q (w 0x17ac4308e05012e 0x25e41838b1f06d2 0x80c10386310436 0x235c0eb81b30c12) (w 0x1c4c48c808500e6 0x180c1428981015a 0x1e444578b0b16a2 0x1c6c45a8aaf1172)) (q (w 0x1644be84f912ca 0x381408942038ba2 0x259448c808511ae 0x25a44ad836909f2) (w 0x17b42f58861012e 0x1d944c2464f817e 0x13b40ae82e48ef3 0x37944818113057e))) (q (q (w 0x25c327830d12ba 0x2fc2f685eb10c2 0x235c03a85f915ae 0x2464042807300e2) (w 0x2c2c5a887130ba2 0x22e43c888af16aa 0x13e44b289690e36 0x254a327c05912fa)) (q (w 0x17dc27980c70a86 0x1c6c4578b0b0982 0x1644be84f912ca 0x97612e839c8f8b) (w 0x1dfc186879f06d2 0x39e44ae80c90182 0x1b9417483d7079e 0x21446b87c51606)))))))) (q (q (q (q (q (q (q (w 0x130438985d11232 0x22e43c888af16aa 0x25f427c89650e36 0x19843a9834100b2) (w 0x256c1428981015a 0x80e4b482030c9e 0x25921dfc3bf0829 0x80c06f84f91b5a)) (q (w 0x254047843d0876 0x22b45ad805d1dda 0x25f427c89690e36 0x1d430183bf00b2) (w 0x80c5e689628407 0x130438d88ad16b6 0x25f427c896512d2 0xe844c2420380b2))) (q (q (w 0x19841428981015a 0x10560638b80877f 0x30bc101443d9cae 0x13e63318a988407) (w 0x25f42e883bf1531 0x25c42f280bf00b2 0x1de471840598406 0x166142898100b2)) (q (w 0x379205fc0ad0e95 0x25740eb83eb1a06 0x18a45d28cd50c2e 0x164039807100ea) (w 0x255c6cd895a8407 0x254c30081bb0406 0x2bec677895c8407 0x1b0c101886b16b6)))) (q (q (q (w 0x174c4ba89711dae 0x13044a983d50baa 0x258c4b4866112ca 0xa16063881e8407) (w 0x1cc03880751bca 0x25a426089630cc2 0x26143a7820312ca 0x14dc2a0854512a6)) (q (w 0x2fc0568e310a56 0x1c84041895a8407 0x3b042d08e310a92 0x20e4b2820312fa) (w 0x20c2a18ecf12c5 0x2fc3308e3112ca 0x1d42cd896d0992 0x174c760807100e6))) (q (q (w 0x1c644b1408392e2 0x132471880830a6a 0x1cc03a859b12da 0x25f44b88ec100e2) (w 0x317c1ce40838406 0xbc415f8de4877f 0x1cc038807512ba 0x34340eb8cef06d2)) (q (w 0xfac60b8ed70d86 0x2d4453d8b5b0a1a 0x20c39088af115a 0x25f405f86611c62) (w 0x166c4b684c90406 0x3b04038807300ea 0x1de44c280ad0e9e 0x2fe61789688107))))) (q (q (q (q (w 0x80e041860b1301 0x26022a4c0411655 0x1cc03a80830aba 0x80e101855d80e2) (w 0x2612305c3450fcd 0x31c17442038406 0xd4c33e8cf08c9f 0x1f162cd89848ef3)) (q (w 0x1f9e5368e931189 0xcfa3fbc4e10e2d 0x1e22436c391035e 0x32ac097834116c6) (w 0x166c5d0896d1cba 0x2604039807100ea 0x215c59689850106 0x13044a98afb12ba))) (q (q (w 0x22b45ad88af017e 0x21ce5e1895a8f13 0x2e844398d8d1189 0x20c4c0854112c6) (w 0x80c71880bf0982 0x2fe3c48bdd130a 0x150c4b184c11089 0x2fc718854512fa)) (q (w 0x49a101c55d1d82 0x309c28980b701be 0x2c2c048808f0f16 0x1c6c4568b5b115e) (w 0x25f42608b208abb 0x2f6c3c4c2030ed2 0x8023c5c0bf1d82 0x541f58d0d0436)))) (q (q (q (w 0x37c08386c30a26 0x2dc3c9812712ea 0x22b45e28b2d16b6 0x1c8c18c8ebb115e) (w 0x23c039807105d6 0x86e260850b0122 0xc044ba8d0f0a25 0x4b43c98d0101be)) (q (w 0x2cb444d8b5b024e 0x22bc45a88ad016e 0x23c157871b178a 0x86c4ae84c10122) (w 0x255c5f18eb4811f 0x23e10d895d011e 0x1e2c047855d12e1 0x20c4c08789078a))) (q (q (w 0x1da44be876b12f2 0x80c05f8ec10982 0xc1c6ae830a811f 0x2fe635861e8123) (w 0x386a096c2a719a5 0x2e84047420386a6 0x1cd2047c0831302 0x23c4c2421b8626)) (q (w 0x15c41e884ee811f 0xc662b987408603 0x15b44ab8041041d 0x1cfc6c081d702ba) (w 0x1c0c382861f0e7a 0x25c41f586b91932 0x2f342868e0f01c2 0x2cb459b8b5b0a22)))))) (q (q (q (q (q (w 0x1c6c45788b5115a 0x21402d88d700ba 0x254c02c89190126 0x25f429a89630a72) (w 0x260404a85b30a6e 0x1d44b684c90106 0x14844b4807100e6 0x16e04789651c62)) (q (w 0x7dc4ab80411061 0x16405f408583ae 0x2f344b888af16a2 0x14341f5853512c6) (w 0x25f438d88ad16b6 0x1cc4b684c90a6e 0x1d403885b312d2 0x23c4b28e310a42))) (q (q (w 0x2f344ae8971010a 0x22b459b8b5b15f6 0x16c4bc871b116a 0x1c403a896d0992) (w 0x258c29c895300e6 0x25a429b897d0a6a 0x23c4b28e310a42 0x1b6432c405b8f8a)) (q (w 0x13fc499886080e3 0x1d402e81b505ae 0x23c4b2808300b2 0x2182039c717015a) (w 0x136426b845f159a 0x17603a805d09aa 0x22bc5968a6d12b5 0x1dac4bc86650e36)))) (q (q (q (w 0x20c4c0805b130a 0x21615f82e480eb 0x174039409386a2 0x1d43ab859b12ea) (w 0x1dac047896500b2 0x261402d876912fa 0x1642df805a80b3 0x176641805a80b3)) (q (w 0x260402d876b18dd 0x55c1cf405b8106 0x261402d8cf080e7 0x25841a2805d12fa) (w 0x166041898100b2 0x2f7a02dc6850e95 0x7540dc405d8cf2 0x20e1eb8b2080eb))) (q (q (w 0x362047c53f1c3d 0xafc5544095802e 0x174c5a885f8815b 0x175427c40bf915e) (w 0x83e42d8850836b 0x1aba1e8c82d03cd 0x6842fd44f99c7a 0xafc17a455d8bb2)) (q (w 0x1e2e33a8e968f13 0xc123c9c36b180d 0x93432c47c583de 0x218629e8502905b) (w 0x32a21adc81506b5 0x20560e48d9b160e 0xd145508f391235 0x235e2608a6490e7))))) (q (q (q (q (w 0x77c0e48e891189 0x240e78d887e83bf 0x1cfa0d8c1b10401 0xd2449749198692) (w 0x255e00a80d892a7 0x256e167837f0609 0x2db24aec35118c9 0x1645ae49618022)) (q (w 0x26dc0fb8a3e92c7 0x4c008892692cb 0xa24b4c059001e 0x2e7c4b440298156) (w 0x3c009889c92e3 0x371a4bac0590022 0xb3c7404979852a 0x26062908e2e92fb))) (q (q (w 0x34da4c2c5ed1c95 0x1af46d04a658bd2 0x2b0e3888ac2963f 0x398a595c4a71a65) (w 0xee44994b5d8baa 0x2db61608db29267 0x44a1cac0350729 0x8c08641138046)) (q (w 0x2e062618e22821b 0x1b4636880810da5 0x1b4e02c815f00d5 0x1dda49bc2d3126d) (w 0x18fc69247778cde 0x1efe15f87be9713 0x360c01d80390619 0x16c46a48011001e)))) (q (q (q (w 0x1acc5134b9f80b2 0x2e863358675144a 0xa744b0c05912c1 0x2efe0c4884e974b) (w 0x10fc220847f07cd 0x4c00788b29797 0x14425eac0590022 0x2a7c5544ab39566)) (q (w 0x2f6e1a189fa953f 0x2f6a5eec6cb0ebd 0xe145ee4bdb8706 0x24745ab8e0097bb) (w 0x2fb60b4836697c7 0x319a5fbc1f30609 0x91c19b4c039bae 0x273467b89c8980f))) (q (q (w 0x305e2e985f89817 0x3002617c1c918c9 0x51261fc059001e 0x19d44fb4c5f8156) (w 0x31be33a89cc98d7 0x269a49fc93f1349 0x3b1439e4c838392 0x26fc16389bc9933)) (q (w 0x334e2608b10993b 0xae266ac3f51635 0x226c374426584ca 0x33de1f5887c99df) (w 0x1bf2680c3151a31 0x30b2681c6610952 0x2f7a687c8c5108e 0x236c77c4d198fda))))))) (q (q (q (q (q (q (w 0x2f7c3cf87a70fae 0xd4c156839c91b7 0x34ce1638f069a4b 0x26fa69bc2c71ae1) (w 0x19944e54d49868a 0x35c60b2819c9abb 0x40a62fc18318bd 0x1f4040840f002e)) (q (w 0x363607e830c9b03 0x117a578c62b15e1 0x14526d0c49d0776 0x14561fa8cfb190e) (w 0x196c2f68297049d 0x4c4344c878cae 0x36ce02c8011001e 0x197432b8299049d))) (q (q (w 0x16242c6806a9b8f 0x14d41f14dcb80b2 0xb8a700c5030a0e 0x1ffc178820d0726) (w 0x21ac43a8a7b0fd6 0x7842e981c90bfa 0x387e5b088cc9c37 0x1862711c0a50201)) (q (w 0x164184861b177e 0x1640098de2977f 0x16448586589bc7 0x38c63dc87ce9c5f) (w 0x29ec5e3870b05e9 0x2e941864e3d95b6 0x16b465b4e578ebe 0x378265bc0590b56)))) (q (q (q (w 0x74a6f0c0590026 0x17543be4e6384e2 0x3a061608a608efb 0x149e26985270a09) (w 0x4c008803d0c39 0x3a4e02c8961001e 0x188c35d84070c39 0xcdc0c281629d6b)) (q (w 0x1642b34163867a 0x242e02c890a8acf 0x1aa487c059121d 0x164427406b80b2) (w 0x13602c804c909f 0x245a025c0590095 0x164567491780b2 0x250e02c8942959f))) (q (q (w 0x2a0a538c05914e1 0x1645494a8380b2 0x32b602c8cac9527 0x1a5254ac0591529) (w 0x16454b469580b2 0x335e02c8cd6952f 0x4a552c0591549 0x164007401380b2)) (q (w 0x4602c8010801f 0x2d3a591c0591645 0x1645c54b4f80b2 0x32ce02c8cb29717) (w 0x2eca5d5c0591755 0x1646004bb380b2 0x304e02c8c129803 0x22624c0591891))))) (q (q (q (q (w 0x1646dd400980b2 0x371602c8dc49b77 0x218202cc0591bb5 0x1adc007486181a6) (w 0x90c19b4ddb8d6a 0x51c035818506ba 0x976131825c9d77 0x187a760c3f510e1)) (q (w 0x3b3e38886cd0946 0x27126e2c7711b89 0x1d7c3b18a271876 0xafc4e24ef58d3a) (w 0x3bd41bf8f0593b6 0x135c461824d144a 0x254277ac4d309b2 0xdfc4ad830d061e))) (q (q (w 0x1c5477a89ad1e0a 0x28b40d788af16a2 0x1c7445684bf113e 0x230c1268a250baa) (w 0x3bd626984d909ae 0x2b2a782c7631b75 0x2a947828a271dea 0x8c438e88af1106)) (q (w 0x230c1268a250486 0x134c51684d909ae 0x3c5e2d280109deb 0x97c5ef87a702e2) (w 0x23e451386a30bf6 0x22bc5a88967126a 0x3c66512866b0baa 0x1dac3af83831e2d)))) (q (q (q (w 0x15b434e844b1e32 0x2f2432286470ade 0x3bd4515879b0cd6 0x93451285d5145a) (w 0x13545108231048e 0x134c26c84d71186 0x1c744578883165a 0x6141c08f169deb)) (q (w 0x1e6c1a0833d066e 0x1a1c0138acc9e2f 0x1c4478b8a250cb2 0xe0c67e40278e2a) (w 0x1b045d080110e7e 0x9e38a80270d7e 0x9c5138a6f1389 0x136426b88c309aa))) (q (q (w 0x1c744578b2d09a6 0x58c1f640279dea 0x2b3626c871509aa 0xbcc0a9817511b5) (w 0xab423382bf05ca 0xe7403589c5055e 0xd041af835d073e 0x276c008848d159a)) (q (w 0xda41bf83830702 0x230c4b3893511f2 0x2d545a884d909ae 0x29ec45a889b115e) (w 0x1c7445c8791115a 0x289c77a80271456 0xd7c69d4acd89a6 0x13645668337067e)))))) (q (q (q (q (q (w 0x1c540138a2b09aa 0x276a566c4d31dea 0x27140dd830d0dca 0xcfc0dc83410306) (w 0x33843ac81d7066e 0x1b246a78bad0022 0x19644c2869d0d96 0x2b343308663144a)) (q (w 0x135438a8711144e 0x2abc26c84d71186 0x28ac77a871d116a 0x2a923acc4d3004e) (w 0x2b367828a9306ba 0x28ac3ac8ba18ec6 0x134c51684d3004e 0x1d662248826804f))) (q (q (w 0xd7c67ec35d00d5 0x3bd6367875e9a77 0x3542782c5db14c1 0x1c744d688af03e2) (w 0x103a6a8c2c11b3e 0x3b3c25a86190c56 0x17545118a251a9e 0x26b4457885b0ba6)) (q (w 0xd0c6a88d9f0e3a 0x230c25f87110582 0x136401389ef138a 0x134c51684d309ae) (w 0x353e2c583a0804f 0x186a124c2490021 0x248a6a8c6191aea 0x33326bacc3b160e)))) (q (q (q (w 0x1cd2767c53b0c5a 0x3c5e319853b0622 0x12a1f6c58b07d9 0xb8a78cc3130622) (w 0xcf25abc39d16ae 0x1d3413581630166 0x9da0b1c35d0e2a 0xc22378c6f70de2)) (q (w 0x1afc61f46f783ee 0x30fa35fccc70ebe 0x103a78dc6cd0d9e 0x179c01c44998932) (w 0x19946774f1d8bd2 0x444614cef916a 0x67278fc013001e 0x3c01e4f2182ce))) (q (q (w 0x1e7a791c40b081a 0x1af461f47d78fae 0xa7c0084f298d76 0x22a2796c4a7031a) (w 0x3cce0078f2f8026 0x3cde0c684a7053e 0x1c0a79dc4450aa1 0x102c30f4f3f8522)) (q (w 0x3cb67968f369e87 0x2a2a1e3c3c71701 0x3d0c01c4a8b870e 0xc346c68f1b1e3a) (w 0x102c01e4a8b9516 0x139635c84e49703 0x296278dc5b909fd 0x3c6a52cc62b0806))))) (q (q (q (q (w 0x7cc1854f1b8b7e 0x14140b580d89e6f 0x3d261a48d049e8b 0xc8a015c6c10055) (w 0x7fc6c64e519ca2 0x29926c6c2d3001e 0x7fc1868a8b0a3a 0xb445c0861e9517)) (q (w 0x36340ff8a8b0e26 0x3a42545c5b10b5e 0x337a6c6cc3b0cc6 0x3c418e4e918cca) (w 0x16c42d789609e97 0x3d4e14d82009e9b 0xc8c6b4c1331ad1 0xde640b83789eab))) (q (q (w 0x288240bcbb914dd 0x2ee661684ef0986 0x3d5e28380b71ca9 0x13546a388010ac5) (w 0x300e2ed8c029a8f 0x3d6623f84850b9d 0x167c799c0111e65 0x1aac3044f5b8b46)) (q (w 0xdd41bb8a668d57 0xdde16b833e86eb 0x1eca53bca7719c1 0xfd4260841f15e6) (w 0x29042b48a2e95e7 0x3d7e2ea8e7e9ebb 0x2ac0834f618cc6 0x115c5914f638306)))) (q (q (q (w 0x29ac1784b2380d6 0x273447189ca9ecb 0x2b45144f67939e 0x22bc38d89e5133a) (w 0x23ec4e04f699006 0x27144e789cd1396 0x135438b4f6b9392 0x3dbe69d87529edb)) (q (w 0x29527b8c5d51605 0x3dce55588b50e36 0x349a7bac5e90e2d 0x26147b9ca571ee6) (w 0x293460889cc9eef 0x2822608ca45136a 0x27a27bcca3d07ea 0x26ec52189d30f16))) (q (q (w 0x386e15f8e1a8f17 0x29044dc89e713a2 0x26ec0e48b029ef7 0x3da27bec9d314aa) (w 0x7244d94af595ea 0x3da62fe8b891396 0x7840728e3d10d5 0x27a44d083f51712)) (q (w 0x292c52b8a2d1486 0x27b271eca0f1376 0x266a7bfc9ef0982 0x3e0650c89cd1676) (w 0x3e0e50c84c1144d 0x36a7c2c5db0c11 0x4a6094812b02ca 0x27144e58cfb1381))))))))) (q (q (q (q (q (q (q (q (w 0x10cc28141659392 0x57e0af81449f0f 0x3e2603f8081071d 0xa5c2b187150371) (w 0x540088963028a 0x641f24f8b831a 0x32d45818a549f1b 0xd1444a4f8f8376)) (q (w 0x292c52882af0d3e 0x26ec52b8a4313fa 0x3e3c31981d49f23 0xa7c32b859b14ca) (w 0x19c7c580690022 0xf141f38365031a 0x16647c684270032 0xa7c14b86589f17))) (q (q (w 0xd940338dfc9f1b 0x547c5871107ce 0x2b6c5464dfd8032 0x27a469381e110d6) (w 0x295c5218a4b14a2 0x3dc452a4f8b9376 0x17a40dc81bb1496 0x3e3e12382d50c4e)) (q (w 0x3e4e52588e314a1 0x1c443a9832b0ac5 0x3e5e7c98a549f2b 0x3e540dc81d50c62) (w 0x258c4c282d51eee 0x6340088381048e 0x29243318a4e9eef 0x3e5403a4f9998ee)))) (q (q (q (w 0x3ddc319862d1f16 0x91c1c0837b1f1e 0x26140c6801112c6 0xf9c1b283e500d2) (w 0xb542cc8019078a 0x91c0dc40759bfa 0x3dde16a829b1bfb 0x57c0338f8707c5)) (q (w 0x6400a8d47028a 0x51603e807509aa 0x5147c3c5ed1f19 0x3e3e0728514828b) (w 0x28ac527899f13ce 0x3e565068a491482 0x16640c681450021 0x3e6e16a8f74828b))) (q (q (w 0xe047cec3c51ee5 0x1d4c2cc818d0022 0x51403a8d470656 0x290c6958e969f3f) (w 0x3a5e4e989e91376 0x3bfc6934fa19ef6 0x3bfe52b89d314a2 0x3e7c7ba8fa10c5e)) (q (w 0x135416a837b078a 0xe046a3832b0ea6 0x166403a818d0022 0x6340088f87028a) (w 0xecc1f240758b32 0x11fc3814145884e 0x10c423f83e89f0f 0xfa400b892a9f3f))))) (q (q (q (q (w 0x349c52b4fa387ca 0x3e9e63b873e9f4b 0x3ea627084e300f1 0x1c0c316875b1ee5) (w 0xa4414f8f9f078a 0x1c5a7d5c07d1f46 0xf1477f4fad8772 0x189c3198f909dff)) (q (w 0x3ebe2cd8efe9f23 0x3e2a053c0a702bd 0x3eba0afc6270c66 0x1d47d485631f56) (w 0x1d6c3a54fab86ca 0x292c3db8a509f63 0x3ece1e28f968f6f 0x3e7c1e28c1b1f2d))) (q (q (w 0x3eac7d88291053e 0x3ec646c87529837 0x3e8c60d862718b6 0x3ea42b18fab00fa) (w 0xf9a60dc36500ea 0x24ae009800f1256 0x316e27084e300f5 0x3eae0c6859b071d)) (q (w 0x3eb403c4c1b9836 0x3ea42b181430666 0x3ed660d836500ea 0x378c4ba81e11519) (w 0x18b431386330036 0x2b6c45a871b1bc2 0x19ac691886b1556 0x3c5ea83e5114e)))) (q (q (q (w 0xdfc2d58d830026 0x6a7dbc18d078a 0x22ac4538fb991c6 0x3ef62cc8f329f77) (w 0x1c5a7dfcfb71f39 0x13841dc85630666 0x3efc1b2862d07ca 0x3f0603a8c1b1f6a)) (q (w 0x17bc64d84e31151 0x3eb27e1c3e50c4e 0x3efc1678fc309c2 0x57c1f24fad9f6e) (w 0x1664009415f878a 0x3efc7e08fad02be 0x306c0c680751f6e 0x306e5fa815f9f6a))) (q (q (w 0x306c3a5875b1f2d 0x1d2c3b7815f078a 0x238c4fb415f82be 0x3b8260dc9f513f2) (w 0x2ac0814ee186a2 0x3eb61d9840e8207 0x3912395c5bd0e55 0xa443958d47014e)) (q (w 0x6342cd838f053e 0x17544fa4fb582be 0x3eb62138fac9f6f 0x3bfe2cd8fb51dfd) (w 0x34ac66accd51485 0x3ed652b8a2d141e 0x294c5268f49139d 0x26fa7a4c9f9148e)))))) (q (q (q (q (q (w 0x16fc6364c839906 0x3bfc6a3874b014e 0x3ef277fc15f031a 0x3db27dfc37b06fe) (w 0x166c1c880790772 0x50c199818d1f7e 0x57c77f80751a8e 0xcce040838882bf)) (q (w 0x2862623c2c1188d 0x27fc50a89911f1e 0x3bfe50b8a1113b2 0x3db6525866514a1) (w 0x21f2000c00111b9 0xfd426085db0d3e 0x283c5288a2d1486 0x9dc035487d9496))) (q (q (w 0x26b246ec0d506c6 0x25a266cc9db19b2 0x23ec5164f8f8dae 0x292c5078a511486) (w 0x3ba62718ee89f7f 0x321a7e0c00f093e 0x371a6a5c29f1a96 0x158c1f3871100d2)) (q (w 0x24ae1b2892b0026 0x129c7768069190d 0x6346a5892b1656 0x2bd44e7492b86ca) (w 0x6ec0e886331606 0xe143ad874b11ba 0x2184148829706d2 0x88418e475b89aa)))) (q (q (q (w 0xa5c14d830911ba 0xe2e1c580a50522 0x274c38e82c11569 0x2bd652a8ab593fa) (w 0x2dc1c587530682 0x23721c5c4d50a06 0x18cc0e88e830ede 0x354575875b0716)) (q (w 0x10c44308503014a 0x115c03c8433084e 0x297c70a85d10e26 0xa5c1488f8d1a96) (w 0x24ac26a83c5053e 0xe2e7d5807502be 0x1d6e14f8a5f00f1 0x196c38883350ac5))) (q (q (w 0x129c79743358cae 0x3ba43ad83350eba 0x57c03a8365031a 0x18c47be48dd8716) (w 0x1e2c52847758eea 0x18b43198f7b1257 0x1ac1ae8e830eea 0x10c4430850301aa)) (q (w 0x115c70b833d0866 0xcd42e887130286 0xdec7c6800b0eb6 0xf1414f8381052e) (w 0x13541c5815f00ea 0x3cb419a475b91ba 0xf7445443359c2e 0x3f040af8075066a))))) (q (q (q (q (w 0x23740c6838b0eb6 0xb1c73f40758b36 0x3dcc3168f9082bf 0x12141f483c50b36) (w 0xcd603a857f00ea 0xe2e2e8861f1969 0x19ac3adcb01195d 0x4c008800f114e)) (q (w 0x3cfa3bacbd5196e 0x15ec19a4861853e 0x29f44dc433580ea 0x27ec4f38a4114a6) (w 0x1dc16980b491bb 0x4a53ec189030a 0x2b4477680191656 0x352c0c6857b090a))) (q (q (w 0xcd619a80750ab2 0x273a575c4a70025 0x2cae4db8a4d1d22 0x28ac5208cfb149d) (w 0x2732643ca49141a 0x3944c64cb782ca 0x13045154e1593de 0x2b4403a4e91943a)) (q (w 0x742776c0750af6 0xb545894f2f85aa 0xf8a79fc71705ae 0x143c52b4f7d8c62) (w 0x16ac009450f94a2 0xf147b98f918702 0x15fc19a8eed031a 0x6345754fab80ea)))) (q (q (q (w 0x297e1dc8f8d14be 0x9fa575ceed1f56 0x289a13fc37b059e 0xa4413b4f819f02) (w 0x15ec1f34fab852e 0x9fc7c54fc3890a 0x250c035813f02da 0x3eac79787169287)) (q (w 0x3e2c64d835d0722 0x13847c889431936 0x18b431986270032 0x1d424283c507d2) (w 0x297c0c683b915d6 0x1d42bd83351dda 0x1d045e48cca80eb 0x250e0e48f70866b))) (q (q (w 0x27ec4f3836b11b9 0x16ac2d6877491bb 0x297e2c18ad08eeb 0x2f22575c1c913a1) (w 0x292c52b8fa514c6 0x30044b0830c9ddb 0x1a747da4c01801e 0x3dc62cd8f9c9e5f)) (q (w 0x297c1f18ccf0ea5 0x61c0534f8b9ee2 0x3e966a38c6d1f23 0x6fc3bd849706e9) (w 0x13146158ce105e2 0x216c5578a7b0bfa 0x22bc45a88ad16a2 0x287c16381e10e42))))))) (q (q (q (q (q (q (w 0x295452189bb13d2 0x260c48a894f13fa 0x2a8c0588716837f 0x158c0338d290c46) (w 0x10cc7d283e706ca 0x2c67b88a5f1f16 0x30fa1bac1c91349 0xc1c182803903f2)) (q (w 0x2b445fa8f72898b 0xf142cd80b109aa 0x2fd665d8c9c8163 0x35c06a831d0989) (w 0x327603383e70a06 0x21a41a28d9f1155 0xb4c45188b3111e 0xdac53f4f7385a2))) (q (q (w 0x223c43488ab1176 0x140c06a8bf5113a 0x37927c5c06707ce 0x378c6d98de11c22) (w 0x25e41864e11801e 0x324462f8ddb0cb6 0x1a42b181871a52 0x61e1f3836500ce)) (q (w 0x385c31d86b11895 0x3eae7c885629f4b 0x1ac12780d500f1 0x9047088bd49f6b) (w 0x90632c82491f6a 0x2427dac6b71e65 0x3a0c15981190246 0x1ac37882770b9e)))) (q (q (q (w 0x17b432a8c9d03a2 0x10c47da824106c6 0x140c7d5845b07c2 0x188c7b98075030e) (w 0x2c47d284330b36 0x25c0df40918b3a 0x158c32b8d290ba2 0xf141f3836500ce)) (q (w 0x1ac15982a08233 0x19547c58e11040a 0x3eac22d82410bda 0x1d408c83e10a06) (w 0x166c04888dd0866 0x4660588fa50c46 0x37846c181e114ed 0x376c35a8de312ea))) (q (q (w 0x188c08c869d0d6e 0x167404880b11f4a 0xc147a580388123 0xad43954119861a) (w 0x376c32d824f0a06 0x3eac6fb8d29002a 0x1a423c83e50ac6 0x2447be863100ce)) (q (w 0x2c4a048cfc30162 0xc920c3c51f014a 0x167412441bf8692 0x195c32e8dc70d6a) (w 0x13541f3836500d2 0x24605880910e22 0x2c40488a5f0f39 0x1b3c0fa861e8123))))) (q (q (q (q (w 0xc3418781028163 0x3004081c1f3060a 0xd8e2cd8f968483 0x19746fb82491b8d) (w 0x2b441f3836500d2 0x25a232ac5e51a36 0x1d5c25a8659052a 0x179468d8ed70b5a)) (q (w 0x274459d899e8de3 0x6a3ceca2b143a 0x2f544ba8011193e 0x2c0658088dd801e) (w 0x22bc5a88e0d0a1d 0xa5430f450f8e36 0x3ccc2f286c70cb2 0x166c2cb85991f5a))) (q (q (w 0xa6432e4c019ee2 0x143c52a4c9d8cae 0x2442cd8c01078a 0x129c124450f8b3a) (w 0x327e4718a169803 0xd8a694c7bf1339 0xe21b1c091078a 0x369c4d04ddb814a)) (q (w 0x2d6c5168a1f13d2 0x17140938a5514ea 0x16642cb874b0482 0x3eac31b8c9118be) (w 0x19c21984350ac6 0xf9c1f283650caa 0x143c52f809100ea 0x2bd2048c3630b36)))) (q (q (q (w 0xd042df8e45016e 0x166c04887530e96 0x2462ce850f14be 0x143e4b48a65124d) (w 0x279232ac2c710b5 0x30046e34a75858e 0x1c441b186570cba 0x13541f3806906ca)) (q (w 0x56c59040918122 0xdac4f14363972a 0x1f5e3eb81cc95eb 0x2e52048c59d0121) (w 0x34e47d44c01818e 0x7e41864da78e2a 0x2f344ef4dc78e2a 0xdac66c4e1193ae))) (q (q (w 0x239266cc9ef13b6 0xa0c11d4af995f2 0x32a141c3250646 0x3de43d443259bba) (w 0xea6eec99b13c6 0x1c5418689611b8e 0x288c57d89969b8f 0x3dc60b08c909e97)) (q (w 0x140a79ec45b1e79 0x370c50f4f7381ae 0x295c7b68aa09b87 0x359c4fe4f6d93fa) (w 0x35766ae89cc9acf 0x371a7bcc0ab0071 0x19943744f8b89c6 0x104625184109f2f)))))) (q (q (q (q (q (w 0x3e964b08c3f0615 0xc320abc1570749 0x27da7dac3050236 0x1cf466586651672) (w 0xd444df4b398e82 0x2f0c4df4ccb868a 0x33227e2c741068a 0x37dc6484fc783c2)) (q (w 0x2252648c7150ac6 0x19d45bf4fc9855e 0x3f361b589de9f97 0x3f3e4d8891d1391) (w 0x3f4639483131d05 0x351c400807f014d 0x287a053c4d51f56 0x370c73f480190fa))) (q (q (w 0x174c33a82c70b2e 0x295c5218a5113d2 0x138c262487d93fa 0x62c62f85630b32) (w 0x21f47e88c91060e 0x2b442cd8075078a 0xf9c03383651f3e 0xf94313862d0866)) (q (w 0x3f2c4e9487d8122 0x295c5218a511376 0x244319859b13fa 0x317e70b8faa95a3) (w 0x39147e184d515a2 0x2b46048887d0a6e 0x1354568862d18bd 0x21f429b8e451f86)))) (q (q (q (w 0x7fc1824ad18122 0x2b443138c5e9923 0x13547e185371c8a 0x140a43ec09110fa) (w 0x3d1a568c4d51f56 0x246048887d14be 0x21f632b8c9d0db1 0x4252fc98500f6)) (q (w 0x369c7c74c5f8b5a 0x37f40084da78a1e 0x91c2d58c5e9bfb 0x1ec03b8b0098bf) (w 0x2e22580c8ab00f2 0x6bc30f4b899812 0x1f40a086d7067e 0x37f2604c5e900fe))) (q (q (w 0x22a27d5c01103da 0x93419f4fcb8b36 0x3f4e70889da9fa3 0x3eae38a87111f55) (w 0xce27eac3511a09 0xcfa7ebc7150abe 0x317e38a8c5f0abe 0x1e403d80771f1d)) (q (w 0x369e2cc8da69fb3 0x1c543888fd91812 0x19d46ce4c0989c6 0x22cc00d888f0e36) (w 0x30244c288ab1146 0x24403a83c50b36 0x188c0a2836509c6 0x1a41f2862b03aa))))) (q (q (q (q (w 0x3632604c4d507ce 0x6c44788a70d3a 0x1bc462f88a3124e 0x138c388809100ea) (w 0xf943158623028a 0x1c446d3492789aa 0x37ba62fc59d09c6 0xec08c81c90dca)) (q (w 0x2c6f188ab1146 0x167462f8d1b130a 0x30243a98341124e 0x1d4311862b03aa) (w 0xf9427187150122 0xf9c034814506ca 0xd9c7eb414589aa 0x2bae57589b8924f))) (q (q (w 0xf9c0348067124d 0x249e03a809109aa 0x8541504c098742 0x3eac00888cf043e) (w 0x3024368859d0b32 0x138c03a83c51f76 0x8560a286370122 0x85432b875714bd)) (q (w 0x13541b284e30e22 0x244493874b028a 0x223c4a188a6828b 0x51210ac8ab1146) (w 0x51604889271b8a 0x87e33286531a09 0x26ec4f482bf18a1 0x386c4f4465394a2)))) (q (q (q (w 0x26924a1c9bb13a6 0x297e15f89e31876 0x5160a28f47124d 0x37f4493c1fb0021) (w 0x22a42cc82d50bd2 0x3ba46fb81d50b36 0xf941b280690c56 0xf960a2809107ce)) (q (w 0x17a400886cf0a1d 0x16a42d58fad1f76 0x129c30f4c09878a 0x3e6c4544c5f8946) (w 0x351c0a081431812 0xf960a2809107ca 0x3ba47cd83c50429 0xf9431186251c2e))) (q (q (w 0x103a10ac1450122 0x1d437884270b52 0xb5c38b43e59a36 0x17940a288a9084f) (w 0x1bc610a83e50122 0x1d4a604cee91151 0x50419f4d9d86ba 0xb5412680111b4f)) (q (w 0x85468d800b0de2 0x3ee210ac09100ea 0x3ba445588a7078a 0x30643ba46f19b2e) (w 0x3ba43788079078a 0x3ba445480911b2e 0x294a378c0911b2e 0x26623baca471712)))))))) (q (q (q (q (q (q (w 0x3e0464f843d11c6 0x306638e88af1616 0x286c4f28d291451 0x3d8c7b381271832) (w 0x23144378d269833 0x91c2cc8010993f 0x3e9c1a08d27866e 0xb541e28a57193e)) (q (w 0x4a40ce8c18993f 0x7b47b182a10446 0x16642cb80110482 0x6e206dc01501b6) (w 0x6760f783050442 0x18dc16a83c501b5 0xd0421a84330da2 0xd7403583e10662))) (q (q (w 0x4fc31a8df7193e 0x1bc42cd8d970ac6 0x2440a28075042a 0x365c6fb8c9f0ea6) (w 0x244378814500ea 0x2bac2fe40db8b36 0x22bc5a88cb51ed2 0xf141a087750e3a)) (q (w 0x6dc2cc8dfc8447 0x88c19b8cf5035a 0x85437882d500ea 0x2440a28d971bee) (w 0x292c5c48a56835b 0x158c09f83668447 0x1a404881451b2e 0x349c06d81ad1efa)))) (q (q (q (w 0x37dc37882d500ea 0x37140a280911b2e 0x235206dc0db0122 0x2274447871d0392) (w 0x3f020d6c8ab1146 0x16b416b8143186e 0x2d60c580b48483 0x197221ac2d51fa1)) (q (w 0x22a22d6c5630662 0x1e4038463785ae 0x3f02038c2d7065a 0x1ac0b488a9016a) (w 0x1c419f82450496 0x16b42b084351e7a 0xce416b81ac816b 0xcb61e28c090ac2))) (q (q (w 0xcb4368c2410359 0x36c0488075078a 0xb54675432d842a 0x11e47748fca8de3) (w 0x1d4378832d1efa 0x3f02196c0db0122 0xcfc12581ad0b3a 0x1b442d685610c6e)) (q (w 0x158464941ad878a 0x1b9445d46d18e26 0xe4447830d0392 0x3ba445588a30076) (w 0xd040d687130da2 0x26142b08434835b 0x8540a281ac8eeb 0x1d404880db0eea))))) (q (q (q (q (w 0x1acc45441ad865a 0x3ba42b183310cb6 0xcb40d68f7d08f2 0x24406d8775028a) (w 0xb5c58041ad80ea 0xf142b087530672 0x6b403a80910eea 0x2c02196c0db042a)) (q (w 0x21f432b87570ea2 0xf1479e832d1dd2 0x1d404880db0eea 0x2c02196c215035a) (w 0xcb436887531dd2 0x24406d8775078a 0xcb610a81ad00ea 0x1dd405a82411601))) (q (q (w 0xf142d684791a76 0x1d5c3a588dc816b 0x196c45786d916a2 0x1e403d83310e3a) (w 0x3ba42b18df71156 0x6b419680b50da2 0x24403a83c50eea 0x2d606d8215028a)) (q (w 0x1e40a28df71e65 0x18b470b8ee900f6 0xce206dc0b50122 0x1bc460485610c6e) (w 0x6b62cd80750122 0xcc432d86b301b5 0x2443168e170ac6 0x36e0d680b5028a)))) (q (q (q (w 0x385c31380710e2d 0x2d40a2849f0da2 0x302403a80910eea 0x1c603a80910eea) (w 0x174c33a8ddf0bf1 0x90444e801b1166 0xd041e2807107ca 0x2443ba80db035a)) (q (w 0x1c605a8f4700ea 0xb5419b81b70e2d 0x302206dcd971812 0x1a7458d41ad9b2e) (w 0x22743af866b07ea 0x18b43108767114a 0x199476f8d22836f 0x22cc46181b70036))) (q (q (w 0x4210ac8a71146 0x16a410a82d5180e 0x3ba46fb80db0b56 0x1d43a983c51b2e) (w 0x1c405a81450122 0x19945318d2281b7 0x230c0db801b1f4e 0x229c45981ad0b52)) (q (w 0x6b66cb8ee9078a 0x278451287bf1331 0x3dd41e28222836f 0xcbc03a8341035a) (w 0x36c0388d970ac6 0x8560488145016a 0xf8a111c767198d 0x3a9c7d342419a3e)))))) (q (q (q (q (q (w 0x140c4798fb51ef6 0xf1412084330c66 0x90665a8f990682 0x88c1208d1f07cd) (w 0x16ac00887170366 0x1d40d68f75042a 0x37dc7748341016a 0x365c2b1832f027e)) (q (w 0x24406d814500e2 0x4a038c0b51e8e 0x13846fb8f3d193a 0xa647c3806a8123) (w 0x2447ce40b5847e 0x36e03883b50772 0x51624d84a70e05 0x1af4381828f0c3d))) (q (q (w 0x2d614680b4835b 0x6b400982b90289 0x6b62608bcc828b 0x36a0d9c1f30541) (w 0x367403540db8b36 0x13842b1813f01b6 0x2b1a10ac071076a 0x283c5218a2d1b86)) (q (w 0x1dc42cb87030d3a 0x18ec2cc8013056a 0x85423f83db07be 0xee40488df7196a) (w 0x1c41da84e101b6 0x1d4c1ef8cfc8483 0x5163b88144865b 0xcc64e181c91355)))) (q (q (q (w 0xecc12086250289 0xcb47cf83b91bee 0x13842b1813f01b6 0x1c410a8069076a) (w 0xa5414c861e828b 0x2440a28fb2842b 0x166c03883b9076a 0x158c6fb8fb0828b)) (q (w 0x138400b814501b6 0x27d206dc071076a 0x175452441458cd6 0x1be43778d168483) (w 0x326c2e7806b040a 0xee400c853707be 0x8163b986210c5e 0x173c2a28c9b1c79))) (q (q (w 0xee41e282051f3e 0x4c3b9862f0c5a 0x18842cb859d0b32 0x13842b1813f0b36) (w 0x3cbc3814205876a 0xf141ef806b0566 0xb3c7d043db8ee6 0xfa40348367066e)) (q (w 0xf1410285c307b6 0x18842cb862f0c5a 0x1d42cd83b9193a 0x13842b1813f016a) (w 0x4c06d8773076a 0x1d6038859d0b32 0x158a05ac53715a1 0x167431680b51f46))))) (q (q (q (q (w 0x36c03a83b509c2 0x36c3b9874b00e2 0x285c016899880eb 0x281c4d98a251396) (w 0x32bc6cd89b2816b 0x36c65789ca81b7 0x24403a8fae81b7 0x1d603883b50772)) (q (w 0x8162cc859d0025 0x23621edc4a70dad 0x158c6fb8717065e 0xed41dc80750ea6) (w 0x1c6038801709c2 0x327410240759f86 0x1d41dc80710ab2 0xed6531877c80eb))) (q (q (w 0x166c2b283c51dd9 0x1c42bf807100ea 0x1d61ae8ab880e3 0x26a45028fc713ad) (w 0x3a9c3a243df93d6 0x285c6c689c287cb 0x72400644339356 0x26d452789f7139a)) (q (w 0x156631683e8801b 0x28944ed81e11f09 0x273a2d5c9ad1446 0x9c41b345ad86a2) (w 0x170e1678e3a84e3 0x1e3231bc00f1bc1 0xdec008463b85ae 0xf0c03c46d186fa)))) (q (q (q (w 0x108c23584b28db3 0xb0419044218842 0x210421046ef8692 0x3c401c44218f0e) (w 0x5e404f8a6a8de3 0x1be61638c4717f2 0x216a3a2c1c90ef9 0x19fc2fc4757857e)) (q (w 0xd6418c477587ae 0xd4019860c8633 0xd5403987408f0f 0x22e43c888af165a) (w 0x115c2be848a80e7 0x11d42fc457d8d0e 0x21f62f589128f1b 0x378a44ec48f0c0d))) (q (w 0x22c1d148a3801e 0xb545a748ab8112 0x12e42be48bb8bda 0x230e02184248afb) (w 0x37a246ac2cd0641 0x46cc77714c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(3,14942159955973048942596),(4,9445872513348911407301),(5,1062978720179380399),(6,9298239979326039523420),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,3136315827835799674905),(19,117112149319766),(20,117658147291287),(21,1148557009375183023),(22,3210116314929519992857),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,140754200355017),(37,11275534473),(38,13423018121),(39,13423149193),(43,15089778950057228369924),(44,130306960498860),(45,1153060609002922204),(46,117269973957713831009583108),(47,140754200436937),(48,169328347734036),(49,9408713264989821378611),(53,13691617436),(55,14942214005766452543494),(56,129758010237125),(57,207266330951709),(58,9334908288042316177562),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,544986138151632973),(66,1387141674270367764),(67,162731278016529),(71,9187564043225441697945),(72,71335294344912241560207555),(73,1387177408398270484),(74,107212853936277),(81,126033542186047456325828627),(83,70730278001253668527489173),(86,11437373172956055117849),(88,9408879933363896836265),(90,70730056608792437849260138),(95,207265190436932),(101,10182836931263069331474),(102,10182981046451145187346),(103,10182981059645553156114),(108,85772108734610),(109,1603410121479520324),(110,1711436585126027349),(119,10256777031044749778962),(128,819742003801809042),(129,529895767542884520472601673883),(130,963870386419859607),(131,963870386419851410),(134,188186834760201105790816354310),(136,1540278906819698713),(137,210470662604424519479910858758),(140,614076899398386930474187800738),(148,65289816507423682427240584),(150,2292105426830165765949484571869188),(162,1053944575775580218),(170,175926021586973),(171,1441203012076175389),(175,3984938117769286082615),(177,77380587503252942792122541),(178,108207494967681382668443700),(181,972894631594852509),(190,1144045709810909342),(195,65289927305006456960729237),(202,1297054836638056472),(206,576948369626382439260745965731),(214,1540287703248707657),(216,819753550150434983),(217,71938096854073946102120617),(218,66528037658660),(219,579420622632206799567095038005),(223,94905288791508336031121434),(224,8670825501388973662362),(226,1387155418031472669),(230,10773132750418941878306),(231,76171182144862937689981130),(232,11275640994),(233,11544076450),(234,11544101029),(239,4612172457768705761321),(243,10846928735012546469922),(244,10847144907794660253730),(245,3088713),(256,819750800968704162),(257,208915598811181),(258,14698438830),(259,1035927981531652258),(263,188572821504050),(266,1040455772025512107),(269,1121523865061089433),(271,37783101322572609528234026),(273,1148554810351902895),(288,138554169589859),(292,1058459173606678686),(302,175929175818285),(306,97318457401512),(307,1071985919098699949),(312,138551150026908),(319,579413671530262612657850040474),(320,1333126515751460900),(321,6369414459848786694579663816376346),(322,32644613074284487991795737),(340,162730741145638),(341,13577366650333440614441),(344,11216124826914795126824),(348,97318457409704),(349,131954214576300),(384,12544348966810664149065),(396,1711436583582212125),(402,103373340571621238872670229),(406,626468994619286449688080244892),(408,116559507521573),(409,932350138709885086),(410,1711496513744511068),(429,2515206976177037316018260806860804),(433,544982289659494429),(434,14228742341),(442,819747494782476325),(443,855786744947359891),(444,14905252970223303507998),(453,1071985367463542883),(454,131957302050973),(458,2089303612203088261587729672962052),(459,31133049957880832020783129),(460,1603418372716699653),(464,140204713017564),(470,1544788553761251383),(472,128451984265228652957433923),(474,209465354575908),(479,911220592425490498433657045040),(483,3858152796251905559371883185707444078876082180),(485,195717969240100),(488,1338772745269375909803418336673796),(492,11953868503918762827842),(493,1144046262788374702),(495,93700237423229859704143944),(497,112163609419970),(498,4612172461069388251196),(499,116561924366530),(500,116561924391109),(502,140204712829116),(511,12027664488512367419458),(512,12027736550504854511682),(514,13134464626585258762260),(519,963883583378350274),(520,126457260597442),(521,1035945575865450695),(522,12544168813477774123033),(524,589329584920319404785757773849),(528,54500619650197871383622213826284421126),(531,124258908332179),(534,614090803816416128959495078054),(537,8634031081983633637460),(538,1058450378587398298),(542,102763159162152673310318617),(551,7018530795329298214214326133735450),(552,8781713157805590569165),(573,140754468577483),(586,118478825837213285475287046),(588,963885232645791938),(600,1513254010252525640),(601,1513271052884099148),(602,1148547113099509926),(606,1080978823360118984),(610,510089936098419493731738828946),(626,9408924972110828609702),(629,107605761522903003248869412),(636,274854729019061305799199555590),(640,1121523315305283753),(647,589329282504779927391449628818),(650,4169446102449175207958),(651,11807303349947760787501),(657,990910129817329860),(659,968391031027605652),(662,968389381894627481),(676,10920981438528873594905),(684,9187564044324886380741),(685,68727597662261),(686,195720317820963),(691,1139541013624758459),(698,230284051237417362433687814148),(702,1085496717511073988),(725,886435798775245876927977603158),(726,136347831435325),(733,12629004705464568999712994250933190660),(737,106665178718262),(760,15385147558010427162674),(773,68727597834299),(795,1117005968963780728),(797,986391685037899923),(804,4058747620859629445193),(807,11363577188362316185625),(809,628946082221521563797697478709),(810,1878054926186668087),(819,13577312605488443662409),(833,2515296122368746694291070814126084),(841,138554573168874),(842,71939757254703061325463722),(853,13208350698567593484326),(863,77380661380285835404099735),(872,927846539149631651),(873,112161730027669),(876,559612373815898078554839335058),(877,208915598762037),(882,544968543952085028),(887,11585118262331840045098),(888,873798943896707223),(891,8523224525002509721750),(892,3501638963419682434022504760086342791531200516),(903,237501088940082),(908,544992185599803465),(915,563012082405703748),(917,1085498367919464624),(930,1603350194001715241),(938,1139543212715376828),(939,1878054926186635317),(940,145655974592827369775372087065332959723524),(941,66527702114372),(954,1603350193397997645),(955,195720250826797),(956,68727597834285),(957,14499438098204019703812),(958,195721459228708),(959,14647012050793696116740),(960,14794586003383372529668),(961,14794631044877875544068),(962,175926021562405),(963,196819494387719),(964,1396146124611698710),(965,9371981917425580875889),(966,1603335349655412804),(967,26297272829387928985026585),(968,3547457),(969,170428262178838),(972,3252489),(973,208915598762044),(974,102767992790143508155433028),(975,14610163604140780027908),(976,14794640053176776130566),(977,14942204997467551956996),(978,129660319644891343849947155),(979,14351918195407746891782),(980,12617964804669589348377),(981,14610172612439680614406),(982,233103042428978),(983,231453774987314),(984,100063678734341),(985,235302065684530),(986,3514711),(987,1603421121428668484),(988,3219733),(990,3186967),(991,3210116307782828728345),(992,3449113),(993,255045269985462691974577700889),(994,7010591510958326489251),(995,31133455808773400576704534),(996,3186971),(1000,170980971003954),(1003,1541591888941272553707278082113540),(1004,3186983),(1006,3252519),(1008,3350823),(1011,68726724927529),(1013,3547433),(1014,3186987),(1015,17614096474918247351157474233877225490),(1019,124259512377522),(1020,3449141),(1023,3547445),(1024,76775645036653104183541960),(1026,3449143),(1029,3547447),(1030,3383611),(1031,3416379),(1033,3547451),(1034,3984802997685233033257),(1035,68727597834293),(1036,106663500726277),(1039,3984938119419493163028),(1040,3383643),(1041,3514715),(1042,3136315827835799674900),(1043,1582216129875072045039775274549252),(1044,3252549),(1045,3187015),(1046,8781713157805590405283),(1047,3252551),(1048,1333127614860410888),(1050,3481929),(1051,208915598811195),(1058,544986138151632969),(1059,3449173),(1061,27808503967444253712728089),(1063,131404995747998),(1065,3449175),(1067,3416411),(1069,229254751731762),(1070,106663500726289),(1072,9445818463005819003055),(1075,981891382267494490),(1076,873800593164091450),(1078,5152195083914909636979437472039066),(1079,3449189),(1080,441400597741617202),(1081,4612194984562868543529),(1083,3023207),(1085,3449191),(1086,8670956118423893475523),(1088,3383659),(1089,3416427),(1091,3481963),(1092,14647124667723489001476),(1093,3187055),(1095,873790697559441448),(1098,563012083210747952),(1099,139104396083413),(1100,3022969),(1101,3481969),(1102,13208364209366475874383),(1103,227055728476210),(1104,927837191354384408),(1105,927837192025522216),(1106,900826588974825544),(1107,1053948976305422442),(1108,139650997174418),(1109,21475344401),(1112,544989436686442532),(1113,1135013769598091388),(1117,1071985916682657955),(1118,954869784503271508),(1120,140754200363209),(1121,99141657449598617896943640),(1125,16107577515),(1126,195719982514212),(1127,1400997),(1128,139104932921545),(1129,72846340961481333518287016),(1130,11584834534455803985955),(1131,4612194975768654815305),(1132,68726657818669),(1133,2256099855298882340245098690814610110032607842041862340612),(1135,75263565330335746504278162),(1137,66528037658692),(1139,130305551278274),(1141,8781695141206178521257),(1143,169328347815956),(1144,13208364209366475923529),(1147,66498779337643691449974930),(1149,4464621031426389368905),(1151,1603350193733214249),(1153,1616822506151526422),(1155,66526292623430),(1157,139104127639708),(1159,8781708649255677542556),(1163,130305752391836),(1164,1711436585125765173),(1165,11806425146921314607145),(1166,169328750534697),(1167,1121523315104096440),(1169,1387177408666705961),(1171,1040444774828761246),(1173,9372026979811073523837),(1175,4612172440176049930260),(1176,11363757328497979400217),(1177,76171182144862936817508547),(1179,968378385838825619),(1181,8043600154838470156311),(1183,11364014096904631050294),(1185,1144014372185366596),(1187,1071984270166769859),(1189,1387137825644060713),(1190,65289853509026811628535944),(1192,117657945956498),(1193,4612172439626294116372),(1195,89620667891861),(1197,1148520721666203814),(1198,1387177408398270500),(1200,113261375971486),(1201,113262516822174),(1202,9150409311109021220904),(1204,8781690634858308944030),(1206,981897980142665818),(1208,71939646596776409353797790),(1210,1035941175671111782),(1212,102266125508775),(1214,1148521271623344298),(1216,139102651064468),(1218,1062978718233223331),(1324,8523301092793580413097),(1325,7969961829224420925593),(1326,8560329705973257412771),(1327,107603253202604875472871475),(1328,66527030820914),(1330,1071983718196175011),(1331,14462598659850004201478),(1332,1582191371073917402547305542893572),(1333,2089281327771555914135819929124868),(1334,208915598770229),(1335,208915598811189),(1336,139104396091548),(1337,2761003),(1338,1116992771199557683),(1339,66527836299302),(1340,2809977),(1341,3383607),(1342,63475763726756775992746132),(1343,4464575970687882510377),(1344,195720251088973),(1345,130307833176236),(1346,1541626551262151142884897198227460),(1347,14124589081768713752801872549542674436),(1348,14351864145614343290884),(1349,77077802691061419808841903),(1350,1612350796187099174),(1351,14499483139698522718212),(1352,1261037034668236822),(1353,1153060609002741948),(1354,132507057873052),(1355,16980353196),(1356,66527702040612),(1357,69958594530104525375331509517569540100),(1358,129208120131762),(1359,215420307399717210549720915988),(1360,208915598770235),(1361,128658297348243),(1362,139103053717676),(1363,11437445230550093021225),(1364,11437373172956055093273),(1365,3481957),(1366,3984938122718229372978),(1367,3481959),(1368,2941239),(1369,56826586123420682381639029437679927300),(1370,1144016568054153236),(1371,3088741),(1373,1121517267924459668),(1374,1616818657256849444),(1375,8744747603266966757530),(1376,7010605019008228155546),(1377,8375794705192021311634),(1378,1342104578082299938),(1380,1121523314097201315),(1381,1630365194897940522),(1382,9445881522748665798843),(1383,1148549312122773662),(1384,8117553799512148492474),(1385,1769969080590188548),(1386,140204444156057),(1387,195720318345252),(1388,1603335349118509092),(1389,3383655),(1390,255045269358160792482652389396),(1391,1387177408666705956),(1392,13208364211565834723401),(1393,136905372795096),(1394,136905372786904),(1395,2531449),(1396,215427259202817858582060670998),(1397,138549740404773),(1398,1540287703248683087),(1399,1540287703517159503),(1400,8523413693780588830886),(1401,255045269985485213823152980018),(1402,1080963973643755579),(1403,1040449725718405270),(1404,20669939717),(1405,1540278906819895321),(1406,13208364209366475857993),(1407,3088753),(1409,66527030706212),(1410,544996034964373574),(1411,2924853),(1412,3800335553099242700820),(1413,3416405),(1414,89463499352823209046384676),(1415,2793781),(1416,3984960641266122113097),(1417,7969961829224152318098),(1418,139104932790456),(1419,3514709),(1420,1932090974889607188),(1422,3407993),(1423,1085494518957334697),(1424,544986138151632964),(1425,72846562340430665466871964),(1426,33249260510082084213694514),(1427,2548021),(1428,968391031161823382),(1429,74962256009935854345502827),(1430,3416445),(1431,3121529),(1432,68727597662268),(1433,1153061708514517182),(1434,169881123831858),(1435,3481897),(1436,14020606488585171869788),(1437,12544177830023884349465),(1438,186922815889413),(1439,1603350194404778020),(1440,3448953),(1441,2629753),(1442,66524614721568),(1443,3449209),(1444,8117540287063797637321),(1445,1153058409979510985),(1446,3514649),(1448,3416421),(1449,1607825203843858440),(1450,3416373),(1451,2287666510258040602660),(1452,1153058409979633880),(1453,3383639),(1454,1630365194897940554),(1455,8781695141208057897161),(1456,1607807609510068232),(1457,1148521271623344282),(1458,8781695141208057634985),(1459,196819494158374),(1460,196819964190790),(1461,3121493),(1462,4612095892726682656793),(1463,2924855),(1464,9187302805307043135638),(1465,1531292598890307604),(1466,66527366266918),(1467,8080529691030267969683),(1468,68727597834332),(1469,1035941177416278213),(1470,2531625),(1471,486445388564701225),(1472,1040449724778561682),(1473,23892639749),(1474,230905831366709),(1475,1603418372179566597),(1477,69823399079013472785457310),(1478,186931338715141),(1479,3615976216347537866788),(1480,128651249950725),(1481,8523224525002509672598),(1482,544982289659494420),(1483,6789226075724801400982),(1484,9445818463007429755055),(1485,77380144857964063808151721),(1486,13135613054937746448420),(1487,77076954028230293784477750),(1488,1148557009375371451),(1489,77380144830941916288123055),(1490,131405465313438),(1491,136903760986184),(1492,129206912049330),(1493,77380587629365827322159256),(1494,9445872496305608679618),(1495,1085495069048692899),(1496,70126220762173494508462216),(1497,1153060608599883932),(1498,486442639785631785),(1499,57491281263333675548262985215131041796),(1500,12544767872495180750916),(1501,68727597793372),(1502,563016481458970716),(1503,574474002033287802400930152614),(1504,11363577188362316300313),(1505,208915598639157),(1506,544986138151632916),(1507,13208332681418425950249),(1508,208915598762076),(1509,70125667485961969869537416),(1510,1540287703248683081),(1511,68727597793333),(1512,3984938119419493122068),(1513,32644613074284487656251417),(1514,1135020367473262716),(1515,1603340847549161545),(1516,12544200349122673680409),(1517,77078319019720707825705013),(1518,1153061708111470767),(1519,14315015698961427202052),(1520,8523251546600273944726),(1521,508940846713184297),(1522,1396149973036736534),(1523,195728975896679),(1524,169328750534692),(1525,139102986403949),(1526,138551150084245),(1527,1387141124380139545),(1528,1396163716932083743),(1529,1441184320042999840),(1530,12483739699),(1531,7010591510958326538409),(1532,1396148323769270294),(1533,11437373171306787651609),(1534,1477228511432826888),(1535,1603350193397932105),(1536,4464494916890578559001),(1537,4169446102448839639090),(1538,486442641329111076),(1540,76774907099320766885748898),(1541,1080992568865316916),(1542,9187564047075276095664),(1543,8634112169872106864802),(1544,9150666053124642177132),(1545,118209178296482),(1546,544968543817728020),(1547,195720318345284),(1549,9150666053125849776186),(1550,233653469462564),(1551,140754468692156),(1552,1044962120432017571),(1553,8781690634857772146851),(1554,544989436820758578),(1555,1531274456680013844),(1556,12618036865013211799574),(1557,13209012797537443446854),(1558,1531274456680013892),(1559,1387141674270367785),(1560,1657386792662171689),(1561,544986138285875220),(1562,3088727),(1563,9408897926320587399322),(1564,66526292647958),(1565,1603343596931948585),(1566,235851083300886),(1567,113261375897751),(1568,1387141674136051732),(1569,1860040527677153333),(1570,2810167),(1571,1414164371814653978),(1572,9445872493556225515707),(1573,1071986469458731210),(1574,4464526443738177118233),(1575,29621818855846707108134953),(1576,34156102471260893316792361),(1577,13208364209366475661353),(1578,11363577184513824161817),(1579,195728975347780),(1580,1603340847884443689),(1581,120410684907682),(1582,1032507282617525124442947469348),(1583,127008761307302),(1584,140754602025023),(1585,140754467790909),(1586,1387141674270367780),(1587,1612350796187099206),(1588,1387141674136125481),(1589,1080966173539803194),(1590,1139531116745236628),(1591,131949784834100),(1592,1715904446934171684),(1593,4612100382582012002345),(1594,1612349146651091017),(1595,131957099831405),(1596,188029843726418),(1597,140754200363221),(1598,188022327386179),(1599,13135613063733839470612),(1600,1540281106178695193),(1601,102265856147493),(1602,1017928977594400950),(1603,886441239310459122617369034876),(1604,175934678630432),(1605,1477227412391010374),(1606,1531274456545697812),(1607,13134644792563941941321),(1608,8523251547150365376687),(1610,1657393389933281360),(1611,4612100382582012002324),(1612,4612172461069388365874),(1613,124258908332215),(1616,1657386792527724585),(1617,1603343596327903268),(1618,197368176328774),(1619,9408681751339450286230),(1620,1387141674538803236),(1621,1711436583985127484),(1622,1139543212782231701),(1623,195720318378052),(1624,3984960623671788322857),(1625,9445872513348911407290),(1626,15705358435),(1627,108207716346633462725804084),(1628,3984960623671922565161),(1629,102266795630643),(1630,140754200363223),(1631,29622077164319030540410921),(1632,1153058409979502793),(1633,1927599471299543090),(1634,77380661380308926557708457),(1635,1153061708514156719),(1636,170428262178854),(1637,12483272765),(1638,1148554810352271576),(1639,13758865594),(1640,1540278906820108367),(1641,3984960641266256355401),(1642,76775275543258197465309252),(1643,1076469725167837367),(1644,93700237486280254487330902),(1645,1040435979809480854),(1646,8523251547150365376681),(1647,4612194985665668489257),(1648,196819964190758),(1649,8892402629447102603466),(1650,108211478923908318168162326),(1651,981901272838471763),(1652,124259512541362),(1654,767592950577887103354531102742),(1655,13909408043660213051440),(1656,68727597793340),(1657,7822104082230603603991),(1659,7342299593926838509650),(1660,1153058407294771353),(1661,13208377722364716834889),(1663,9777071615334374490116),(1664,75263602169766953224446100),(1665,9445818464106940571729),(1666,1711436585461702716),(1667,188022595969094),(1668,11363613217159335264285),(1669,11363757328498918924313),(1670,1071985919434211494),(1671,1715922041402204228),(1672,1396176911071592495),(1673,1711436584051974173),(1674,594281948913537227862888300596),(1676,11031495253841127014404),(1677,1062978720179642575),(1678,8781690634858913194150),(1679,138552223965340),(1680,3984978655114875707442),(1682,1441220607819104301),(1685,139653681225837),(1686,126458200121538),(1687,1396149973036736550),(1688,8892402627248079315142),(1689,544994384287326263),(1690,3800421137436423675957),(1691,1878059873988993079),(1692,8818561578617231671459),(1693,139101912670395),(1694,1053942376752324662),(1695,1540278906014588953),(1696,68727597785148),(1697,117661905387671),(1698,1441220604195168304),(1699,8634067138824910708890),(1700,102262970490932),(1701,8707921659766834151599),(1702,1396149973305188390),(1703,140204713017557),(1704,70126220951341722899071142),(1705,229255087276082),(1706,1531274456545771597),(1707,3615931166055666696233),(1708,441397847418904617),(1709,140204713033918),(1710,1080992561818869812),(1711,4605253625684767295239061072528333671166427140),(1712,1153058407294886041),(1713,1387168615258095669),(1714,1153058409308397769),(1715,139650460467263),(1716,15121510078609214046209153087049875460),(1717,1153058408301519001),(1718,1153058408100192409),(1719,1387248334481612853),(1720,88521290481813),(1721,66524413337641),(1722,4612194984013112713257),(1723,1441214007326769193),(1724,4683302147832440875226235008871917653831237636),(1725,1657386792661942313),(1726,23891640325),(1727,7932955736791659724953),(1728,7896107292886314451095),(1729,927841590474686518),(1730,1878054926790713394),(1731,1032507282617525124442947469353),(1732,1153058409375523029),(1733,14351949740946371952644),(1734,508967238213476393),(1735,170978017976361),(1736,1085496718383702214),(1737,1531273906789957709),(1738,109956867596340),(1739,15705137349),(1740,8781695141208057569449),(1741,1603340845535633449),(1743,544968544220520489),(1744,119860459299015),(1745,10920801280799883444249),(1746,13135468926553853173796),(1747,8080529691030267969695),(1748,1387155418434150429),(1749,1896069325031907378),(1750,188022327517206),(1751,1080956277935153192),(1752,128657222557782),(1753,927843789497942074),(1754,1603340846676647972),(1755,544989437089194034),(1756,136355146301539),(1757,1153060609002799291),(1758,8523364151435908554902),(1759,8523364151435908800665),(1760,139650997346483),(1761,139652339761235),(1762,16980517051),(1763,522472963416333114554352582802),(1764,14499523693536048365572),(1765,14832804012),(1766,8892402627248079429833),(1767,12101446958458664722457),(1768,15704285236),(1769,1540292101295194191),(1770,31132976130364993576517673),(1771,197368914526258),(1772,1531274456545533971),(1773,106663500767381),(1774,6937178365188342412731275467743314),(1778,113261375897652),(1779,115708633899865784369771796588578694283268),(1780,208915598319661),(1781,1071986469458690091),(1782,1387159816480661533),(1784,10403119253),(1785,1333094629511577608),(1786,8781690634857772146863),(1787,990912328639266975),(1788,129206710583459),(1789,128106796474565),(1791,231454110531634),(1792,8117526774615245340820),(1793,188022327517254),(1794,12545227169837714227229),(1795,1121517267924459716),(1796,972894630654935123),(1797,972894630654402581),(1798,17047535715),(1799,188022327418947),(1800,103371643980144687702491190),(1801,8117526774614708150424),(1802,7896044216645155479575),(1803,13624737989),(1804,544997684701659177),(1805,463908148705927209),(1806,1711436585461309485),(1807,3800335546501367627784),(1808,12544168821175362166809),(1809,819742003801809045),(1810,940872212773613520461909590020),(1811,1878059875398467634),(1812,188022327492615),(1813,140754468643004),(1814,120960709206164),(1815,9335124487216131555484),(1816,2367765),(1817,1878060973500547109),(1818,1603343596932210761),(1819,202317723713553),(1820,196269402898482),(1823,117661368910023),(1824,1387212593038794788),(1825,1391674414445535273),(1826,120411020501140),(1827,616564567463073759923684302996),(1828,130304812990620),(1829,8707921672961711890595),(1830,1441214007326769199),(1831,187473309876274),(1832,14056698240332883968026),(1833,1342130966160039973),(1834,544968543817842708),(1835,633902376736029476273035395222),(1836,139104395952316),(1837,85772108750997),(1838,1558296054712672282),(1839,990910679573217349),(1840,69521204589670402100863126),(1841,12684927138),(1842,8892389116999288766630),(1843,1153058409979240617),(1844,12629146746706792224430061777502388228),(1845,8539203950212026318532644777803780),(1846,1387141674135920659),(1847,9187518980837935972488),(1848,1540278906216013846),(1849,837769594638147638),(1850,27808430166957159992410132),(1851,1153060608667254845),(1852,229253677752355),(1853,574473699433001613256558190728),(1854,231452701007907),(1855,486442641329258546),(1856,544989436485001269),(1857,9445723876418527658136),(1858,1387163115082653732),(1859,13135468948544085729316),(1860,1896074820777844772),(1861,963211045192985788600021024774),(1862,1441220603456757785),(1863,4169446090902021226537),(1864,1135024768069632083),(1865,8781695141206715383966),(1866,544997684701659216),(1867,9371999958213309300861),(1868,855786745484386458),(1869,139649251450917),(1870,18740564061042717273276436),(1871,8744603470484557111450),(1872,1143997874074738711),(1873,170980635459634),(1874,1896069325300359218),(1876,9445818454210262933664),(1877,13135468926553383272468),(1878,8892375597402300137608),(1879,26297272829388478740840473),(1880,9445723876418527666329),(1881,534854781291855223646099546248),(1882,1085494517682479270),(1883,3615931166055800913942),(1884,138554371817629),(1885,5131989433243117727418520215707794),(1886,29621892683356498238521369),(1887,1878054926387961875),(1888,3800470679781909274674),(1889,130307363242181),(1890,209463542431794),(1891,8855310942778535420013),(1892,1724175665335251888982071854546948),(1893,14124447072712326717601454937149063172),(1894,2924887),(1895,1148554810352115913),(1896,1121515067961442473),(1897,75264229494198190269325506),(1898,616566079173800140566827647142),(1899,1153061708111863998),(1900,1400667318371532822),(1901,175925887361063),(1902,136904768676024),(1904,4612194984563069853737),(1905,136904768684241),(1906,26297272851906476877692953),(1907,124808261599429),(1908,990912328102273171),(1909,37782141979269342450565145),(1910,1144052859521433668),(1911,1333127614860410916),(1912,1153058408301404313),(1913,1153058408234295449),(1914,1153061707843092655),(1915,1751954682080706564),(1916,111232612894837719207133231),(1917,596757225156504625426975752354),(1918,14094319715),(1919,4868357730335917248893802712858708),(1920,1387141674136035363),(1921,544994935116832809),(1922,544994385696800818),(1923,66527634800690),(1924,8892389116449197318345),(1925,93090719587568061463805988),(1926,544989437089210418),(1927,9335038906727510081684),(1928,169328347856941),(1929,563016481123033141),(1930,1531271707766693965),(1931,1121513418693992617),(1932,136901614297225),(1933,141301540077764),(1934,127008827957394),(1935,963883581633183830),(1936,103914654646424),(1937,8523364145386782736542),(1938,463918595878494258),(1939,1878046129221156901),(1940,1085498917339250839),(1941,990912328840544404),(1942,17047609535),(1944,544983389171138582),(1945,139651802579102),(1946,14021128846211247677481),(1947,7010591510958125162646),(1948,3121473),(1949,1558357077675171922),(1951,8338901217047823794363),(1952,1540278907021344790),(1953,8781690634858913095846),(1954,7969952822025031712914),(1956,114857251139427585899315320),(1957,103371644043178590817894455),(1958,140202162372775),(1959,140204444393656),(1960,1153061708312830135),(1961,860287595661549730),(1962,28682984419982309845688739230674320646646179872772),(1963,544758000333977082968624504882),(1964,1153040265621577888),(1965,17047412910),(1966,9298194960917522522197),(1967,486447589131583538),(1968,508965587268436018),(1970,421967250374600801396843684066801486004228),(1971,1117024664687247412),(1972,107603032057848774280364100),(1973,74962256307231160421384244),(1974,14020669548879184478394),(1975,1139540462862434491),(1976,851282596168188059),(1977,8117540287063797244057),(1978,127007687327907),(1979,8338788611661627687075),(1980,106663500800151),(1981,9298194941130742661188),(1983,963886880972759098),(1985,1080981572541087827),(1988,139651869827258),(1989,542281515644913593256714158230),(1990,1062978719843868847),(1991,628946084140266739667870007454),(1992,12483518613),(1993,1144046262451904580),(1994,5111761502069724842976655652880508),(1995,13577366650333441122352),(1996,138554573144173),(1997,127007687401635),(2002,7600914343464887763102),(2003,1711499815500619836),(2004,120410684645538),(2005,63778437885496107359035550),(2010,7010587004609114611861),(2011,128655343509562),(2014,139652674994334),(2015,76775645036653104183443577),(2018,208919692550236),(2019,1396172513293557801),(2020,563012083210747945),(2022,1035927976698961979),(2023,1387235140342431803),(2025,103371644043204984465670198),(2026,1711436585461702709),(2028,628946084140266739667064602770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2314103 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f634380710af9 0xc0246ec2df09e5 0x322a479cbff0e12 0x13fa489c4970922) (w 0xfd469f4a6389aa 0x1f1616887c49573 0x2b1e4f782c11389 0x2e52580c3430739)) (q (w 0x1e5c4614b1b85be 0x22404583a48f2f 0x2a8e55184269187 0x2d445aa84eb10b5) (w 0x5846a38f2a89d7 0x16c3a58a71195a 0x2f625a7c5831526 0xb0444f4b899086))) (q (q (w 0x306614b8338980f 0x324e2fe8b0718c9 0x295264ec2d50679 0x32b43a54b419682) (w 0x33ae2f681b8993f 0x15da67ac24d0371 0x17f22bbc05710ca 0x242c3a9486585be)) (q (w 0x345e2e98a9899fb 0x16162c28d3b0e99 0x17e2691cdf11a8d 0x1d3a693cad70226) (w 0x161e48585870ace 0x652693c5d31a4d 0xd0c55a4d2982ea 0x3040894ab593fa)))) (q (q (q (w 0x362c2fb84f29a7f 0x19dc5ef806105ce 0x338413e86e89a8f 0x9f6557889b0d4e) (w 0x21f26cec0f30071 0x1c4c19f487d89c2 0x11740484ddf8cb2 0x13b42fe40918bd6)) (q (w 0x378e1c2875e9bc3 0x3dfc5e64def8d82 0x37f64f989ef13d6 0x38ee30682ed113d) (w 0xb3c1bf86bf1cad 0x38f6360875e8d7f 0x3a9e7e38ab1178d 0x447634edf87ea))) (q (q (w 0x6240954ec7801e 0xd0c72a417f82fe 0x3cbe3e781949e57 0x27ac4f788fb13e9) (w 0x1b5279ec9f313ee 0x27327a3c07f00fa 0x174c4e44f638686 0x1e36238878c9efb)) (q (w 0xe7c13d81730fdd 0xff463347ef873a 0xcce03f83329f03 0x27ba7c2cbf510b5) (w 0x27dc4f589f519f6 0x2aa44cc4f8793e6 0x3f1c4d94f9d944a 0x26d27cfca3b13c2))))) (q (q (q (q (w 0x22527d0c9e31f8e 0x28a244ac2a70d4e 0xdac7284dab9b56 0x394616383451542) (w 0xc8a7d1c7ed1ca5 0x30474e4fad9022 0x32469f4e9d81d6 0x3ebe1608c029a7f)) (q (w 0x279a7d8c3f51805 0x27ec50689b91dbe 0x3ece00b81009dbf 0x35aa7dcc343189d) (w 0xb046274d6b8a8a 0x314a7ddc9ad138a 0x57a43bcc3110ee 0xf54507415f87aa))) (q (q (w 0x14dc27f4fc1943e 0x1c47e1c4d50af6 0x3f2e34f8a4a80e3 0x1a6a7e8c2c113a5) (w 0x334c5044fd78912 0x1be27edca271432 0x198c61846f986d6 0x35662e98d589fbb)) (q (w 0x272a7efce4f09dd 0x363c7d04fe18cc6 0x26d44fb8a3d139a 0x3e867ed8a3c9b1f) (w 0x270c4e28cd31381 0xc5439a4fdb9392 0x340a7f2c5331fc7 0x31d457985f90d3a)))) (q (q (q (w 0x174c3d68aab07aa 0x3a8c7e34af38982 0x3b145374d03858e 0x2bce6eb8af29fcf) (w 0x26346ebc01d13d5 0x19d45284fe9934e 0x3fb63b4872e9fd7 0x16ea5fdc2c717f5)) (q (w 0xdac72883210136 0x2a8445f880d068a 0x3fbe7f689fc8b77 0x3fc616383491d5d) (w 0x2bce26085d315e5 0x3b127f9c3150e61 0x151410d4ff58bb6 0x34062a38d008437))) (q (q (w 0x284254fc0c7153d 0x301c3fa4cf399e6 0x2fec4ec4ff785ca 0x277a7fcca111322) (w 0x2b44f04f4b9e96 0x3ff63528a669ff7 0x3ffe3538edb0c11 0x350a02cc27500b1)) (q (w 0x1d74796451b8a36 0xcbe1978f709a87 0x298a796c5a11eb5 0x7fc5c54a638b06) (w 0x308e2f48c229717 0x2fe20dfc2c1037d 0xb044a94bf9857e 0x3d6e2708f8a92a7)))))) (q (q (q (q (q (w 0x3b1a053c4fd014d 0x16bc5cf44fd8026 0x2a2e3678a8a973f 0x672081c07d0205) (w 0x14dc5d5419d85a2 0x52675d81489757 0x351a712c08d1c49 0xb1c2dd4d478cf2)) (q (w 0x236e6be88da8b77 0xbcc07680eb1ec9 0x3e3423e8da09d77 0x187c4b482970cbe) (w 0x1d7c0c68ec792c6 0x3d962cd85e50b4a 0x3b1a7b8c6c30ed2 0x179476b85af0b62))) (q (q (w 0x2a2a2d4c6c30b52 0xafc54f4a8b870a 0x2eae3b78baa953f 0x16ea0a4c0150291) (w 0x72c56b45bb8046 0x3242784ec78cf2 0x3e361b78c469f17 0x400600b801905b1)) (q (w 0x3fca801cdd91a4d 0x401e3b690058c5e 0x3eee50083431f75 0x2292804c0111179) (w 0x229600780130022 0x2c9e48e8b271f8d 0x402271ec7671c79 0x2e62804c00f0026)))) (q (q (q (w 0x3fac3b9862d0976 0x2a847998661141e 0x227c3da88bf035a 0x13041608a570f66) (w 0x2e665e089a0835b 0x6b650f81ad1459 0x130443883f5141d 0x16740d64feb8582)) (q (w 0x2e620d6c59b0b32 0x27a2680c2c11a02 0x2e644dd8d6b1f8e 0x1fd44058d010582) (w 0x287c160889f0e1e 0x28b2680c76f1b86 0x5a450f8d011fd6 0x9d41a0836102ce))) (q (q (w 0x1dbc2bf874b0e9e 0x166c4fe859b035a 0x38320d6c59b1486 0x3cda0d6c1ad0b36) (w 0x3b7c5154d01861e 0x38f61c28e3c9c1b 0x2bee57d8c4517f5 0x8bc115828f040d)) (q (w 0x31162cd89d2840f 0x1fda76fc59b13f9 0x18cc7f147f78bd6 0x1d2a7f1c5471e6f) (w 0xa9c37445858b0a 0x2dc61678b709fd7 0x1e22805c2bf0f5d 0xabc4dd500d81d6))))) (q (q (q (q (w 0x94674c8250a01f 0x30fc6c185c3194d 0x2afa2e1c9610026 0x1dfa55fc69b1fae) (w 0xec1844ca78596 0x258c18440398072 0x16162c385849faf 0x2e5a2c3c48707d1)) (q (w 0x9d455f4b9781f2 0xd9e13a8366957f 0x40464f0866313c5 0x34ea7f0cfe11399) (w 0x2fda809c7530916 0x2f2a5fbc2cf06f6 0x274a21fc43f0772 0x26ec5258fcb1b1a))) (q (q (w 0x28625e5ca4314a2 0x36344dc44338866 0x363652489d1149e 0x3f92768c3111da1) (w 0xb546fc50158c66 0x405e07f8c3e9bf3 0x3dea80cc66b1395 0x3dee50e8a0d07aa)) (q (w 0x375280dc0f30a3d 0x306419e501d857e 0x407e389830c9833 0x8b2810c62f1fc9) (w 0x3e92811c2b503e6 0x3f5c6bf4fa5871e 0x209a6bfc0f90626 0x2506482894112e6)))) (q (q (q (w 0xa27ebc2bf192d 0x1c542628dc70626 0x371e15f8bc0898b 0x194e525865313a5) (w 0x1612812c7f518c9 0x258c18345858ede 0x2dc6167831116e2 0x29445e68ecd191d)) (q (w 0x290c5168dc3141e 0x3b362c28a1f14ae 0x3bc4813c6390e5d 0x3b3440050298a8a) (w 0x6b60d68c449003 0x146c7ad48019002 0x3d6e14887049d9b 0x9c2571c62f15c5))) (q (q (w 0xcfc19b8229027e 0x1f40408299174a 0x40ae13981d284e3 0x2e94138822905aa) (w 0x1cbc2de87050e0e 0x16643178dc50ee6 0x1cba138c2b50b3a 0x5f4816c7050b7a)) (q (w 0x3ccc15a804d04e2 0x18bc7f985990b3a 0x9c640087731cce 0x2294804802d1bc9) (w 0xb645088a31e3e 0x40262cc859d1e65 0x274c4dd83512039 0x290c50f8a0f13d2))))))) (q (q (q (q (q (q (w 0x4fc1b3501d9ef6 0x22ec43e8078a05f 0x40c61bd901c90fb 0xc34819c029067d) (w 0x21f281ac2cf1ad6 0x2a541f4813f06ee 0xb5436c43778d0e 0xcdc31d87130e2a)) (q (w 0x1a641b3847d090e 0xa3415983771d72 0x21f2159c7050dfa 0xddc2ac8ddf0286) (w 0x1c0a1b3c24b0afa 0xa3c19b833f205e 0x2a8c4a8830d052a 0x1dcc1678d6b1d9a))) (q (q (w 0x407403e80811b8a 0x37143b982b306ce 0x20420982711002 0x1f0c4d042b3a012) (w 0x290c5168a0f1376 0x2a8c4a8830d03ae 0x1dcc1678d6b1d9a 0x1f404082711002)) (q (w 0xd9c80e8cb52012 0xacc25485bd0e5e 0x9c44008dc50ee6 0xace80480810826) (w 0xaca1b3c7732059 0x9c44008dc52062 0x40d480e42b3a012 0xacc14c829f053a)))) (q (q (q (w 0x9c44008dc50ee6 0x16740164271a012 0x8c415042b38b32 0x9c613881ac8543) (w 0x3a0a1bbc2d716ed 0x1d3c1af8d3b096e 0xfa62a0876f0afe 0x50c2628df900f1)) (q (w 0xb3c12587f7067e 0x40245e5807d0102 0x104e13885411da2 0x26ea262c92b14ad) (w 0x290c4f489d31972 0x1d2c67c83410cc2 0x9c43b7857f0e9e 0x173475945598826))) (q (q (w 0x1247f983151cf6 0x13142bec5410c66 0x20420982710ab2 0x1efa2acd00900fa) (w 0x295c4e989a106a2 0x17364f48a1f145a 0x104c138855907d2 0xdec1be8fbc8827)) (q (w 0x2042be45598826 0x12418a817f0722 0xb5403c417f8a82 0x2a7a2becc190c76) (w 0x27a44e989a106a2 0xfa452b8a1f145a 0x1564209836904e2 0x1c447bb8fa887d3))))) (q (q (q (q (w 0xcac23e81d50ac6 0x1d2c804835d1a76 0x13143b7857f0e9e 0x104c2ac83e902fe) (w 0x3d6c1c8417f84e2 0x1dcc5a5432b82fa 0x6b4138854102fe 0xc445fb417f8b2e)) (q (w 0x9c63b99004835b 0xfa60d68c3f16e1 0x5fa209c3f51a69 0xec30d417f8b36) (w 0x129430d44c5881e 0x2b2426244a58c32 0x185a262c629081e 0x369a2acc61b174a))) (q (q (w 0x143e30f850f035e 0x7ec0d78da71d25 0x7d430d41fb8c32 0x744d0463b8c52) (w 0x287c50789d31376 0xec01e861a8d33 0x109e27184268077 0x186236cc29f0dad)) (q (w 0x1c162ac8963109e 0x1f0e27084e30075 0xcf23fbcd771375 0x127461148018486) (w 0x17545e8449d8942 0x19c68f44a187aa 0x914344865890fb 0x28045ec898e8d13)))) (q (q (q (w 0x74504492b87aa 0x28647c1899b136a 0x2b44d04951939a 0x2b651689d313d2) (w 0x316c2af81fd10d9 0x21b6040807f0e2a 0x21b438b8c9b0361 0x128c25386170c52)) (q (w 0x6c60bf808118be 0x21b62da85b90e5d 0x16fc39a83150b99 0x3fcc2e64aa38b2e) (w 0x18622e6c5971546 0x283a551c2950532 0x287c5288a4b1c6a 0x3b8a564c8c510de))) (q (q (w 0xa3c30c4b4b8b7a 0x6b42e6428f8526 0x5fc2ce81b11f1e 0x1ac5a5848a835b) (w 0xd042b18277027e 0x295c39e8fa70aca 0x7443498f991592 0x100c1dd828f035a)) (q (w 0x2a8c1bb803d0766 0x167438285591f1e 0xea0d6c17f0362 0x7462ce8205001e) (w 0x197c1bb845d0079 0x7440d686c70496 0x6c42ce85590e0a 0x94419f41ad82fe)))))) (q (q (q (q (q (w 0x295c564873e83a3 0x2b247cc8a6c84a3 0x6b431389d314ae 0x13f466f45cd82fe) (w 0x2f54451801b0d3a 0x8140078de512d2 0x2afc2be44fd8b3a 0x92c32f856108ba)) (q (w 0x173427e800b0d8e 0x5fc0d686290362 0x13f20d6c17f1f36 0x5fc7d487c30c52) (w 0x299227ec1ad0362 0x1c1414f8627081e 0x15860088247067e 0x10d40d786d71da9))) (q (q (w 0x158403e818d067e 0x138426d855f09fa 0x6c40bf81ad0e2a 0xcbc2298562835b) (w 0x1dbc2bf8c1f1a76 0x5fc21387171fb2 0xcbe0d6859d0b0a 0xcbc27085851fb1)) (q (w 0x6b60bf81ad084e 0x1b5c0fd8ed30a1d 0x158403e818d086a 0xb547ba8ce90abe) (w 0x6c421381ad0032 0x129c30b41ad82fe 0xa3c1b341b18946 0x18840d880130d7a)))) (q (q (q (w 0x3c551837683f7 0x6c438281fb0076 0x5fc0d6859d0c42 0x2ebc2ce80108077) (w 0x6b431081b10076 0x370c34c403b82fe 0x1dc16b81d0835b 0xd9477441fb80fa)) (q (w 0xa3e2208439006e 0x3ba460c887d08c1 0x185401e8e930286 0x1504397876f051e) (w 0x17942f485e70e26 0xec5a5886d0b32 0xddc03c428f82fe 0xdda197c3db0532))) (q (q (w 0x3a4c30e8079052a 0x1b6430e432f865e 0xa3c207832f12c6 0x17a42f385970b32) (w 0xcbe0bf803b0bca 0xd9e2f485e71151 0x34ec213c47b1dd1 0x94221ac76f0afe)) (q (w 0x17941a084351f32 0x3c60c817f0076 0xec38983670286 0x16640bf832f0c4e) (w 0x5fc1b3803a8287 0xddc1468ba284a3 0x16641958251001e 0x50c3108b4b0ee6))))) (q (q (q (q (w 0x474025425182fe 0x14bc21f851f0e6a 0x1872025c7110812 0xacc20786bd03fe) (w 0x166410d83e9051e 0x188401d85e70b2e 0x50e128817f0286 0x50c0a0818d03f5)) (q (w 0xec2f385e90bca 0x5062cd803b82fe 0x3a4a0a1c3811de9 0x1b1c32f41fb8d72) (w 0x1cc42df873484a3 0x27d41ea8f5e851b 0xa3e4f68f7f13d6 0xa3631483110519))) (q (q (w 0x3372159c76f0e5d 0xcae0fb8311177e 0x7ea197c6c71b31 0x240c5e341fb8c42) (w 0xd9e1fa81e101ca 0x14ec1bbc6330e5d 0x1d3c00488f6886b 0x298a21cc4d50b06)) (q (w 0x3f3c4f940098012 0x114e7068a40887f 0xe5a230c66110c1 0x3bc21b3c3670e1a) (w 0x3b0c32f43978a7e 0x13f670b865b1c2e 0x1412287c3111e9d 0xb645d4453b81a6)))) (q (q (q (w 0xd9a16cc0170032 0xe543e343678ba6 0xa4186455f86e6 0x27ec5f189d08053) (w 0xe1477a45619372 0x1616721891c8afb 0x294a2e6c6271fd9 0x3a5230aca470cd6)) (q (w 0x175432146d78cc6 0x1f1e4b184b48f87 0x22a64e88f031371 0x392247bcc490e9d) (w 0xd245204903871a 0x9cc38049699392 0x1c6a117c2b7045e 0x13411440bf817e))) (q (q (w 0x29961b98a6a84e7 0x1334352860d1552 0x39c467287090e1a 0x29ae1fa80e50f52) (w 0x2a8e70e8f391a49 0x27ba55fc1d716cd 0x89a564c9eb18ea 0x34144e842278c56)) (q (w 0x8a25b8c9cb139a 0x25a44f94b778852 0x2ea639389fa92d3 0x6ca5d7cdaf1371) (w 0x21c4aa41b3856a 0xb44186408792b2 0x8a25e5c38503f2 0x92432f4bd58092)))))))) (q (q (q (q (q (q (q (w 0x1d3c481874a97c7 0x23ae31588ea9207 0x277a150c2a30541 0x316e15e82bf061a) (w 0x13343868a651d75 0x26f42c289a4899b 0x317e3358bce94cb 0x287265ccfbb1389)) (q (w 0x337e50d8a171a82 0x33962f28629065d 0xfec1fe84cd1565 0x2ace71a89ea899b) (w 0x3092674c3d51415 0xf545ca4d1f857e 0x17a40f884a49a6b 0x2ace55989f4894b))) (q (q (w 0x36664fa836b13c1 0x369e54480eb0a21 0xd40188f411269 0x36be0f28ce0806b) (w 0x1ba43738f150259 0x1ba259ece37167a 0x216a156c2ad0cd2 0x369c5ef4669897e)) (q (w 0x377e2ea8d1e9b4f 0x802193c2c1064d 0x1a9c6d741af835e 0x36be3da85128403) (w 0x27646798ed91ff1 0x3a8a679ca1113da 0x103a6fccaa90baa 0x3e047124e0d8776)))) (q (q (q (w 0x22d474a8b2d155e 0x23147ea4e1d915e 0x390e7128ca09c6f 0x4c0078011114d) (w 0x26346e389be914f 0x33a66748a1a9c93 0x39c60bb817505e5 0x3a4e1a885691095)) (q (w 0x3f5a759c11309e5 0xacc52b83510ad2 0xc544d080c71472 0x274c50f831113d2) (w 0x2a7c2cb8a2c9d73 0xc544d089fd0686 0x359c4e989e9143e 0x3ae61888eb90076))) (q (q (w 0x3b0e75c850102fd 0x314a766c4c31471 0x173a55ec1e1157a 0x2f42769c74b0906) (w 0x3b566e18a1f1f82 0x216c3cf88890ae9 0x1e6c3c682db06b2 0x1ddc59685d51792)) (q (w 0x3b665a8877d0386 0x3b8e16280b905cd 0x2882774c017020d 0x13ca78ac4c30982) (w 0x1cc279cca1f1b86 0xd3c5ef4f418c52 0xba41628f5b9512 0x3d7e5aa885b1cf2))))) (q (q (q (q (w 0x1d343a5835d152d 0x36da7bbc76f1eeb 0x82c3eb4f81857e 0x2b5c374855d04b6) (w 0x96e1d483fe8417 0x3a6c1d4c5411da1 0x371c06389e905d2 0x3a221ffc7f9143e)) (q (w 0xaca7c1c1c90cea 0x3e40944f8f8a6e 0x214c4028a6a9f37 0x37144fe485390f6) (w 0x3ea61a8834314ae 0x211c4d084151731 0x3a1456c44158ff2 0x105413889bb0392))) (q (q (w 0x3f0450f87f910de 0x36d27d4cfa9082e 0x13bc170856517d6 0xd04423886f09e6) (w 0x1d3c3468a9697d7 0x28e42618bea8d1b 0xd0c52b89fd0076 0x295420b8fc106a2)) (q (w 0x2d1e5a38a1f0e42 0x3bc44f48c2f1375 0x15145f5c76f1ad6 0x3f043fc8b47082a) (w 0x13ca20aca1f082e 0x17642eb81cb150e 0x19d42fc86010e12 0x294420a8a5711e6)))) (q (q (q (w 0x21bc4c1894f122a 0x105c7e08a1f108e 0x19dc02e44159f52 0x105620a8b4080bb) (w 0x14ea479cea51471 0x147a29dc53f09b2 0x3d1405280170822 0xf8a208c4d30a0a)) (q (w 0x40428180170b26 0x134c080c18b1c46 0xc442088e610a4a 0x362439983970c52) (w 0x2a1e29284d3086a 0x2d0629284d31cc1 0x74a400c2d51001 0x19c03480d9002a))) (q (q (w 0x134c080851e81b3 0x2a1e3b78a868203 0x274c4f4809314ad 0x2d1e2c588f68127) (w 0x2fb674c8bed0671 0x2d045bd807f1c45 0x27044a989ea96f7 0x32f63b98cbc985f)) (q (w 0x2832673cf1519cd 0x2dcc2798e6187aa 0x24ee49d8a209d4b 0x3d1651b866b1461) (w 0xbda7d4cd2b14ad 0x279a7ddcd4d1c2a 0x3c545084d3d9a7a 0x39cc4f34ce799ce)))))) (q (q (q (q (q (w 0x3c562ea8f9c9ce7 0x339a7cec5d513c1 0x30fa6e1cdc30b36 0x368432b4fbd9d6a) (w 0x28e27e7cd910d62 0x14dc7224fd78282 0x3b8633a8ee09fb3 0x216a2f8c09d0be1)) (q (w 0x17c406582dd1dee 0x11cc5ef87830f76 0x1cf4277826302b2 0x2cb458584c31956) (w 0x2460488c088197 0x5663908ab70ef9 0x17c622586a90c85 0x28e463680a714c5))) (q (q (w 0x29f42f481b8814f 0xc841728231016e 0x2fa41a182c10376 0xbe44078b5506d2) (w 0x3dc79442f985fe 0x156217fcdbd1b9a 0x892531c51d0316 0x37ca467c8cf1196)) (q (w 0x178442d4a7d8082 0x91471744cb8996 0x2b0c30d424580ca 0x2b0e2c58502956f) (w 0xe8225bc4b71299 0x25361f6858b04ea 0x3a3a604c62d1d59 0x134c5894c6d8992)))) (q (q (q (w 0xe41678fa49627 0xe60098011001e 0xe26e6c58b00b5 0x229a717c31315aa) (w 0x227c2b285db00b6 0x16843fa8f1f1096 0x2db41a188b31782 0x25b44ba88690986)) (q (w 0x7ec3b386bf00c6 0x4c008800f0b36 0x3ab66f28e2f1142 0x2294604c5411811) (w 0x142c604802c9f4b 0xc44717803d006e 0x3c45e8ead0072 0x2ada604c0110026))) (q (q (w 0x30fc4b086210a56 0x44009800f007a 0x379441288a4956f 0x22f44b684c31146) (w 0x33040088013001e 0x302478f8ab702fe 0x379471788a1018e 0x22f475680390622)) (q (w 0x1dcc0088013001e 0x20962928b128073 0x25b443484c91aad 0x3c2cd86bf00c6) (w 0x174c79980130022 0x399c5ac88a312ea 0x209478f87730a6e 0x44009800f0072))))) (q (q (q (q (w 0x130c44f40399bca 0x7241a88da4956f 0x213455587ff1bca 0xf542b484ef1092) (w 0x3c45e84c31146 0x25d2589c0110026 0x22846ea854516b2 0x3c45e801d0686)) (q (w 0x360c16380130022 0x37144348de50072 0x130c4518b131166 0x44009800f117a) (w 0x2fd42e88fb89627 0xec77d88691bca 0x2c4c433859b02fe 0x22f401c803d1146))) (q (q (w 0x219e0098011001e 0x3882589c59b1e65 0xc5444f88a11086 0x17446f28731057e) (w 0x3c01e89610c36 0xe46c180110026 0x32f478f4c098986 0xe46c182bf15e6)) (q (w 0x22f41ea8c0912ea 0x25b40098011001e 0x1dcc6f288671626 0x360c70d8de490cf) (w 0x228c45e83d50072 0x219c31089750c5e 0x219e0098011001e 0x21e442d80631bc9)))) (q (q (q (w 0x132401c8d83178e 0x3c7c1fa859b12da 0x440098867104a 0x228e0fd8975001e) (w 0x83e3d482bf041d 0x223c1cb88a11bca 0x1d9c6c185d31146 0x3c7c1fa84c90072)) (q (w 0x440098867104a 0x25b40fd8975001e 0xdc7d28f330b36 0x44009800f007a) (w 0x20962d08f328073 0x12d44b68c6d114d 0xe400d89610b36 0x4c008800f007a))) (q (q (w 0x219e15f88251e3e 0x229c2e886631559 0xf44b084b50c36 0x3c00980390036) (w 0x228e2cd896d0022 0x170c43485851bc9 0x12d445380390036 0x44007803d12c2)) (q (w 0x219c6f24aad8026 0xdc42af4867955a 0xbdc0d2870b0596 0x1fa4404820d05ea) (w 0x217440c8c3d03c2 0xabc2cd896d0992 0xe400d88251e3e 0x25d4008800f0026))))))) (q (q (q (q (q (q (w 0x72410642f790ce 0x157e0f08807166e 0x2af2307cca50c1d 0x183c1ca85df037a) (w 0xda41b8875f0d3a 0x3b46f2855f1a5e 0x20640f082f701d6 0x25b4264876910ba)) (q (w 0x209478f82af0b36 0xe400d886712ea 0x6e008800f0026 0x2e473687a50ff9) (w 0xb04264813701c2 0x21a46ac8de48073 0x219c4ba801b0b86 0x1324008800f0026))) (q (q (w 0x209478f859b12da 0x23c46308be48037 0x215442c8aaf1016 0x3942e983f50a26) (w 0x18a46c188a512ea 0x1ccc39783110c66 0x3c7c2cd896d0992 0xe5c09441bd904a)) (q (w 0x30fc0de88a1062a 0x4c008800f006e 0x3c00d888f1bca 0x6e3b480130022) (w 0x2f42016c8250059 0xf542e98eaf18c6 0x22944128f1f0992 0x4c00788bd018e)))) (q (q (q (w 0x18a445140378022 0x22cc016803712ea 0x22946f280631d26 0x15142a088bd1142) (w 0x1da44b6801b0a6e 0x4c008800f0b36 0x6e79988251e3e 0x229a016c5670d19)) (q (w 0xf44b084b50baa 0xde0088013001e 0xf625d86310881 0x216c01b85d312e9) (w 0x1c6c4578de500c6 0x18dc0098011001e 0x166c4b684c90036 0xb47ba400f9e66))) (q (q (w 0x3c2d08f1e8023 0x29e4614400f9e66 0xb602084208027 0xde2b886710e79) (w 0x28044c78afb13ad 0x57c4c6406393d6 0x186a094c9911316 0xea0afcd51077a)) (q (w 0x121c36941bd8b06 0x263a17bc4ff0a06 0x129c3af444187aa 0x17ac22f455f8666) (w 0xe8432c865b0b1e 0x15fc35985c38b4a 0x2a5c342874d04d2 0x24744d7460f80b6))))) (q (q (q (q (w 0x1d3c2c88bb28c6f 0x1a361c3800e8ce3 0x1cca369c5d3156d 0x15041bb8109062e) (w 0x1b4c50243778ede 0x1c2462b46d39406 0x32342b284f30e96 0x5fc36947e987aa)) (q (w 0x2e9c39983170c52 0x139c3f489d717f6 0xaca369ca7b0212 0x1dbc3f448098a56) (w 0x2fec5d382b28fd3 0x1fa44f589d70da6 0x29ec3fd8aab018e 0x2f043fe8b170fea))) (q (q (w 0x19c41a080111976 0x26d21bbc3770ede 0x1b4e504899b19f2 0x1fa64d9831113c1) (w 0x13fc05b83c51611 0x20660e4858b1586 0x24a2412c5a5001d 0xc601880330f12)) (q (w 0x2a3434f81a71595 0x22d455788af1106 0x21762618c98834f 0xf2433c5391585) (w 0x276a01ec5430092 0x2842434c9ef058e 0x264c4d68a01003a 0x277c5fd8996911f)))) (q (q (q (w 0x3dc44cb48a193e6 0x228e2ea85d31332 0xebc23482591ad1 0xc842a887430356) (w 0x204442f88c50646 0x9662f28e648357 0x3a1d7c46d1941 0x28d2234c6bd0d76)) (q (w 0x28e235dca1b0ad2 0x2b9235eca1f0ad2 0x2c1c20248a58a8a 0x31c0e482bf18aa) (w 0x7dc3128258914f 0x22f60ae8d469167 0x274a4b0c59d1b41 0x1c8c4578b2d14da))) (q (q (w 0x1984342896d94ae 0x25d635886250dfe 0x29524b0c9611b21 0x11dc4b0497592ea) (w 0x1ac42f286570dfa 0x39409289a094f3 0x24c3c480b701be 0x28b2092c9e913a6)) (q (w 0x2a540cb81251826 0x22b45aa8a7b14f2 0x29540eb8723115e 0x25e423b8d3a824b) (w 0x196432b86fd0ea2 0x8640928685152e 0x1ac42f281f1042e 0x25d415a82b70c4a)))))) (q (q (q (q (q (w 0x12e437e41259166 0x49430c41978d0e 0x49635886250bca 0xad409281b1001d) (w 0x49631285e512ea 0x19c31285e51f9d 0x85e15a800f1a36 0x19c10b89610cad)) (q (w 0x85e31286b10bca 0x110c2a18ea11e61 0xfac516840f0992 0x115430b807f1826) (w 0x7c410c865708f2 0xad445989e90c4a 0x85c5918a3900d6 0x186415b86b10bca))) (q (q (w 0x86635885e50c4a 0x1ac10c8451001d 0xadc35885e5042e 0x85e37d86f5056a) (w 0x1c0210cc5691771 0x25b215bc6b10b82 0x189410b82b70cc2 0x15a45dd42178ee2)) (q (w 0x295410b8124856f 0x85e39e8a56824b 0x3a228c64b0c2d 0x1de03b807b00f2) (w 0x258a03cc4e309c2 0x1ee5c0861f031a 0x114222ac6c7001d 0x11462f2847d1b42)))) (q (q (q (w 0x147a0d8c1b10ab1 0x102c2cf847794c6 0x17746c244e18bce 0x15661268c9c89c7) (w 0xc0406280bb1bcd 0x2ee2618b7309de 0x27f2180cb6b16e5 0x290c4f489bb1f8e)) (q (w 0x23141ff8fc08bbb 0xd442b48cab0e4e 0x28e44d08a510ba6 0x3152325c17f1486) (w 0x35403b4687857e 0x1bd615f8cc281ab 0x1bee4f18a3d148a 0x262c4cb86f51331))) (q (q (w 0x25862d8800e8deb 0x3a4b6c5af1dea 0x25b44bac3830702 0x2c2c80149798b5e) (w 0x6141c84a6396a2 0xce20c2c33d066e 0x198c76a427f84fe 0x82a1c8ca511496)) (q (w 0x2342105cec70cf2 0x164c6dd4a798c66 0x140a556cd3b0eda 0x70255bc0d702da) (w 0x75c41841c186f6 0x193e1a8864e95e7 0x2c1e26f84dd00ed 0x196432f847d08bd))))) (q (q (q (q (w 0x1c4426e84db08fb 0x2c4e3628d1c9613 0x3532591c415141d 0x2a3a5b5c2c71d46) (w 0x7a21e6c77b079a 0x1b9a5d3c5d30bb2 0x1cd244ec6a5113a 0x302631583110a82)) (q (w 0x3b8c174815d1d91 0x30f606380610bee 0x2e5421e870d1179 0x2c2c0638679187a) (w 0x10f638f88af16aa 0x3d7a45ec76f1ad5 0xb9c23983cf0e1a 0x2d5462c85fd11de))) (q (q (w 0x30f60e485d316a2 0xba4162834f1d91 0x30fe47782e700c2 0x1ad635a86b7001d) (w 0x45408b8099019d 0x4563b98e66819f 0x45e00c85e91aa1 0x335c186818303a1)) (q (w 0x2dc78746b7859e 0x370c26482e51472 0x27f41608c070686 0x22bc4568b550d6e) (w 0x175462f872114ae 0x45452a8a2d1496 0xef458f80191166 0x102c30c84690766)))) (q (q (q (w 0x18940fb85e70c36 0x3ea467846b793a6 0x40ac3804b1f94ae 0xad481182270856) (w 0x189430e8eb5001e 0x74c115422783ee 0x89c24c804d045e 0x17a430e80fd01e2)) (q (w 0x6245df8f291e3a 0x7dc3128cdd0dee 0x8743b886fe81e3 0xe3a0c4c6252056) (w 0x62411482b51b8a 0x17a40fb862508d2 0x292c62f8a57009a 0xc3c1888a551166))) (q (q (w 0x274c35b8dc101e2 0xdf417c89fc8313 0x274c39088af0312 0x3704078831114aa) (w 0x295a0c4c7110d6e 0x1c043b886611e26 0xdec4fe84bb1746 0x634234800f056a)) (q (w 0x7dc31281891d6a 0x3c41888a5513a6 0x18620c4c6b71b82 0x7dc31281891a86) (w 0x87658f8a548313 0x11a2113cdaf0f65 0x370418686190316 0x14146e18f30845f))))))))) (q (q (q (q (q (q (q (q (w 0x74c114842f0852 0x74474c82b51b02 0x2942f4871101be 0x295407e8a2d0156) (w 0x3ec794861d07d6 0xc44187822f1e3a 0x62418688b301e2 0x7dc31286b71b82)) (q (w 0x29c2df8b4e814b 0x89c6e184c91472 0x27f41608343043a 0x3ca430e83eb014a) (w 0x3c7407e80fb145a 0x62418680df045e 0x37044e980f10622 0x7dc52585d50d6e))) (q (q (w 0x1da052c6251166 0x169c00740a785ae 0x3ee3148fe481e3 0x15f4078c5a501e1) (w 0x87654b83a08313 0x3fb201fc03f0875 0x162c3aa422f8a56 0xb5e2208990856b)) (q (w 0x1844778f5b05d1 0x216c0d4860c85f3 0x19ac4d944298bbe 0x10be7ac8dfa8857) (w 0x189c20484a708ed 0x171c38344418a5e 0x1cbc2c7806b04de 0x1db43a5874d02da)))) (q (q (q (w 0x26f463489a482db 0x9ce138827288ef 0x2fd43fc8dff087d 0x171e7668a1e8a5f) (w 0x27b22efcfd113f9 0x1ade4f989eb1622 0x1bfe4e28b7f1359 0x2a0a380c18d0ebd)) (q (w 0x1c1e0b686910d0a 0x1d564ea8e4913d9 0x3312015c02b01e1 0x3212477c0f11696) (w 0x2a0e28388e71dce 0x3652477c76d11dd 0x285a2ffc5ff1952 0x37442ea89991782))) (q (q (w 0x29ec78a889e963f 0x3b2473f4bbf97ea 0x9cc151839b0112 0x2dac17981d7013e) (w 0x1c3c405881d0cc2 0x27e3d788110646 0x27c4de8bc11315 0x17fc0dd81a304ae)) (q (w 0x2aac1908ff9006a 0x1eb4408880b0f6a 0x2c7c3d7870f0f66 0x2fd43308af90eaa) (w 0x2efc7ce40359ace 0x14dc01a87f5113e 0xd040a6852b00be 0x1a14397900717ea))))) (q (q (q (q (w 0x36ec73388ef1ace 0x29c43b687070e9e 0x2e6c007403582da 0x5fc2cc8b4b08d2) (w 0x14ac29b8ce70b3a 0xd601a876d0e5e 0x268a04fc76d18f5 0x261c4d589ad1dca)) (q (w 0x269c16089a282db 0xac6f7868c84af 0x370c34c82738b4a 0x15143b683170a56) (w 0x1db43978731006a 0xd63b6805f013e 0x26fc4f68dd7134d 0x17fe44789c4813f))) (q (q (w 0x1c1e3b68aad1525 0x27644c5801d13ad 0x2b0a40ec9bd134a 0x223e549858b193e) (w 0x18843b68b4f02fd 0x35644e148ef806a 0x2ab64f689ab142a 0x27ac4d48d591409)) (q (w 0x35645114af99382 0x2d2e4f789c5135a 0x27f44dd8d591485 0x23bc6738b4f93a6) (w 0x2e6e01a862f0c42 0x198419086b31bd5 0x205440685d1196a 0x3f341a187f5189e)))) (q (q (q (w 0x2fd44e489b1087e 0x3c9465c481587aa 0x339c5fa88150ba6 0x20566738aad15f2) (w 0x27bc4f58f2513e5 0x18bc5fa8b9b102a 0x339c01a86210c5a 0x1eb240acdc511de)) (q (w 0x2e6e55785d317ea 0x13244e3863713e1 0x2e6e43c8b551736 0x26bc4d184c90825) (w 0x2e6c1fa85d3178e 0x18bc47788150e0e 0x13246ac4413806a 0x26f44d289d513ba))) (q (q (w 0xd4477862f0826 0x3cea209c8150e0e 0x16c342865d0aca 0xc842e88cb50462) (w 0x1fd44068821113e 0x10fc7e684c90686 0x104c4e489f3145e 0x1884477862f0eda)) (q (w 0x20543838bf5006a 0x26b45938a228827 0x104c4f789c513b6 0x1c1c01a86210c5e) (w 0x13243e84413902a 0x28045018a0507be 0x20543838bf50826 0xd431686210c5e)))))) (q (q (q (q (q (w 0x106c46643df91de 0x7845e381c91be6 0x2cdc4018b510ba6 0x26ec209c807155e) (w 0x10fe2d080350c5e 0x269423b8c6318b1 0xf7c2d08a0f087e 0x1db401a862f0c5a)) (q (w 0x11de4018b5516a2 0x7243838ad913b1 0x10fc23b89a517ea 0x18b41ef85a1141e) (w 0x2d442e980350c5e 0xf7c2d089d31006 0x1c1c7e08942887f 0xf7c2d0862d0bba))) (q (q (w 0x10fc01a862f0c42 0x18841ef85a11486 0x132451c43df806a 0x13244ee443f945a) (w 0x388c282447793b6 0x40628f81010316 0x26b451188191389 0x28ba0c5c70d097e)) (q (w 0x13244d789c71032 0xd4310862f0316 0x14dc38684bf11de 0x1c5c6678ee68317) (w 0x1ccc5a082fd1526 0x18b46b684110e0e 0x12fc3b680350c42 0x62e1ef818b0a4a)))) (q (q (q (w 0x62c67385a10b8d 0x37145a7418b91de 0x62c01a86210c5e 0x62e1b58b6a806b) (w 0xd43b68def01e1 0xb043d9403587be 0x149601a8baa87bf 0xa5c6fa8e0d04a1)) (q (w 0x112c3ac45dd8bca 0xf6e7a683da8e0f 0x2bc23acc76112f1 0x1b2c007476d83e2) (w 0x92458446c98d92 0x744dc47d1960e 0x201e50e8a0d13a2 0x168425f84d30d31))) (q (q (w 0x15862b08a4e902b 0x27346a48fc91345 0x274c3258a5691df 0x192e2d084d3143e) (w 0x92411e8a971205 0x1ccc11081b91f56 0x18bc0f6864b0ede 0x1c5438888150c52)) (q (w 0x168c007852b160e 0x6c432541ed8b3e 0x168c0f68cbd1012 0x267a0f6c7110a32) (w 0x3fa44f6423d900e 0xd447c188c48493 0xc4c7cd451994de 0x137e29984d309be))))) (q (q (q (q (w 0x290a325c5a114a1 0x295a403c8a50b42 0x192c2d088158a32 0x26ea403c1ed100e) (w 0x274a403c8070b42 0x201e40389438b42 0x1d3c4fe8163152d 0x292a0b1c3410686)) (q (w 0x324c6b385d50022 0x3f040e4816316ae 0x136c3b782af057e 0x7b402784df09a6) (w 0x16844dd85a11286 0x7b402784df13d2 0xd42d08a510b42 0x2b545214163900e))) (q (q (w 0x7b40b180fb062a 0x283c20a8b8481f7 0x1da44e9816394ae 0x20544dd48079de2) (w 0x134c40385a113a6 0x40a2403c1ed0a66 0x3ec30181ed0ede 0x278a403c8070dba)) (q (w 0x13a40ac035117a 0x1c5418984df172e 0x3dea26fc1ed160e 0x1f424a1c6031d2e) (w 0x16844a1859f0b46 0x168c35a47d189a6 0x168426989430fa2 0x3ec403864b09be)))) (q (q (q (w 0xd43b7902689bf 0x180c0f6853309be 0x1da452844df81f6 0x137c8108ef10c97) (w 0x7b60f68533100e 0x137e4d18c511395 0x2a9c304876118c1 0x176c401887914a2)) (q (w 0x291415f8e2703c2 0x182601a89cd136a 0xcfc1af80ab028d 0x1b5472b829912fa) (w 0xdfc3af84a71e8e 0x3f8c81440ab859e 0x1f4618a8f408dab 0x14fc69d84270871))) (q (q (w 0x6f40a080090e9e 0x109e3b781bd8b36 0x109e213876f1965 0x1da21cc40b128d) (w 0x240a403c5e70bd2 0x109c2cd803b0ede 0xc442804427806a 0x251e7e08f609287)) (q (w 0x27f46e189e9058e 0x2942553ca4b14a2 0x15fc2134947928e 0x2bc62a08ec2884f) (w 0x1dc252859b098a 0x165c0bf8629100e 0x18ec1ed861a894b 0x201c3148b810872))))))) (q (q (q (q (q (q (w 0xa340bf43db8032 0x18ec2018aa6851b 0xa3401d8807040a 0x166c0bf84a507b6) (w 0x29b41a88c70840b 0x18a4169832a851b 0x27447308bd28657 0x90450e899f1d22)) (q (w 0x36647fd43db9f32 0x17442ea8a7b0656 0x130459d8bd11086 0x254c4f7432b818e) (w 0x30bc1ea80c70656 0x274c50f89a1018e 0x5fc2cd803b07b6 0x165c10284271f32))) (q (q (w 0x5fc314859b15e2 0x5fc2a08ae4840b 0x3fc44f4432b840a 0x268452b8fc1145a) (w 0xf6e50f89d313fa 0x2ec408b826d03a5 0xf6c18881f71cde 0xec213832b009a)) (q (w 0xee0bf86290b36 0xec10286291979 0x11045af403b82fe 0x5fc2a28500822f) (w 0x140201dc03b062a 0x348a102c53f062a 0xcae7ec8fc30af6 0x292c52b83b50f35)))) (q (q (q (w 0xec29b8734876b 0xcae18a832a87b7 0x1a4c038803b07b6 0xea038c03b084e) (w 0x14dc3b987370656 0xee038862f0076 0x39ba195d00b13c5 0x63438243db8376)) (q (w 0x2e0428e8cda8873 0xb44169807a8883 0x10340c68d7f109e 0x110203dc53314b6) (w 0x1c4c6bf4441926e 0x1034220818d00f6 0x1ee189853314b6 0x1ec38a8b93160d))) (q (q (w 0x3ea03dc31301f2 0x14cc3018a510b9a 0x201c308901a81f7 0x3ce0798f1c8883) (w 0x12963138dbd022e 0x14cc262c64b0e5d 0x311c0cf8d688a03 0x19bc406853b11be)) (q (w 0xf141e983c91432 0x324c6278bb50fea 0x3d8c0e485d5123a 0x2734522900106d2) (w 0x1c5c4b689f717ea 0x24243b087590b52 0x1ec4f18977128a 0x29442cd8a331412))))) (q (q (q (q (w 0x14cc07d8441094a 0x1ee2808629136a 0x1ffc56f897913ed 0x29140e4874510ea) (w 0x26d452885a9139a 0x1ec52785010c52 0x31ca03dca510ed2 0xcaa07dc351057e)) (q (w 0x175453688c51ad6 0x3dc45228f99139a 0x1da403d8a270992 0xcae2cd8a330e72) (w 0x129615f81c91809 0x3dc452285d5139a 0x166c51984c913c6 0x1da43e889b5144e))) (q (q (w 0xbac40a450180f6 0xcac52785010a67 0xcac2998a4e8a03 0x72444f90248a67) (w 0x17544e6853b857e 0x14cc4f18f71148a 0x1404330874d0682 0x289c2cd8a330992)) (q (w 0xcac52787d1136a 0x129203dc07b0ed2 0x198452284c90baa 0x6f47bb80111466) (w 0x140603d8a508657 0x14ce3a785951765 0xd742b38aa50e95 0xcac6c7453f8a66)))) (q (q (q (w 0x33e43698d6113c6 0x140408489cd0ede 0xaa2195ca4f082e 0x2d822d4c94b16fa) (w 0x1a0c3cc8ad7008a 0x17364bb89090f3e 0xfac240803f1be5 0x2b7469d874b166e)) (q (w 0x3245d9890b0ff6 0xf5c2e6814d038a 0x105c31f853f1432 0xf1452781c90ba6) (w 0xafc0f085a91c36 0x2d9c1f58b28807f 0x317429388790236 0x182425f84c31432))) (q (q (w 0x6f41e28a33007e 0x7842e981c91c36 0x1ccc4f18d8f057e 0x140451e81091ac2) (w 0x289c80a89b50a8e 0x293c3b78a4f0656 0x14046c7403f939a 0x6f41898ad4837b)) (q (w 0x2f9c0dc41bd94a2 0x169c2d28ba48657 0x256c1bf87690ebe 0x6f41898a510903) (w 0x111e2238550837b 0x289c1a884c90a75 0x28cc2e985a1139a 0x6f44f18a510b36)))))) (q (q (q (q (q (w 0xfc2808a3d136a 0x7846f9403f9fc6 0xafc2e98d86837b 0x24cc47386568a8f) (w 0x169425e45a99c2e 0x140431c45cd8b9e 0xc5456a403f807e 0x1314528803f0a03)) (q (w 0x1324783403f8a8a 0x3c3628970898b 0x29e16a80a68c13 0x33c231dc4c1120d) (w 0xcbc304464b9996 0x1b4e7ae8a148c13 0x1da43af86cb01e1 0xe0c1c088248e0b))) (q (q (w 0x2f741c388248707 0x2f34072898e8eb3 0x1e667a58e110a22 0x26aa3cdc0ed1b59) (w 0x41a3e8c9af0ad2 0x540a34107802a 0x52e00b814a802b 0x1da00bc017028d)) (q (w 0x2bc03b4097812e 0x51e1698076815f 0x1da169c4d900ed 0x2a403b40b38166) (w 0x34e06980768153 0x1da068c0d100ed 0x4f403b40fd81fa 0x4f6168814680ef)))) (q (q (q (w 0x4f20a3c4d705a5 0x1b0c62542d394b2 0x70616781c089b3 0x61a26ec4dd09c1) (w 0xb445cb4187960e 0x13862cd8ec285a3 0x3a722f8c5db0be1 0x174c43b4807857e)) (q (w 0x2462cd8090902b 0x1e62412c5d31139 0x4f408c47998a16 0x2ae2cd80aa8233) (w 0x1d7a105c0550415 0x1d0c50e484f8ec2 0x21de42188bf09e2 0x376a25ec59f0979))) (q (q (w 0xf3244ec5e70bd2 0x2b4c2fd85f90386 0x237e3ef81e8879b 0x179c30e84bb0931) (w 0x3c421c8963198a 0x2ccc2af87010b42 0x3a4a21cc6250d72 0x27b44c689bf17ea)) (q (w 0x27c466685370a8a 0xd44fd82eb0b36 0x3c224cc22f13de 0x24263b2890797ba) (w 0x13ae384870d09d5 0x24ce16280c105cd 0x32e58580cb16e5 0x19e41a681cb1d0d))))) (q (q (q (q (w 0x15cc0628bc4926f 0x16bc2d88db2818b 0x7dc169830c8b63 0x20e3c68082928b) (w 0x19c43a581691215 0x9a42e1494b9302 0x876338859b043a 0x269c147863310d9)) (q (w 0x198c4f98c510b42 0x27b426189f713ea 0xa3a2e1c59b13e2 0xa3e2e185a1008e) (w 0x30ec55983a9134d 0x27bc5ec88491556 0x27d46b585a1131a 0x159401a89f70eca))) (q (q (w 0xa3a1d4c58b13da 0x1d941d489d517ea 0xd44fb89f50cc6 0x1d9448189bf0b16) (w 0x2abc7c3428f806a 0x1c8465d88b504e6 0x27d44f985db1b6e 0x27b42cd89f10eca)) (q (w 0x170e5fa8f068753 0x27d44df83a90312 0x166c4f884c90eca 0xea614789f913de) (w 0x2754424cb5b1901 0x1c7c4c68189115a 0x27c42e685391e7a 0x170a0c4c9ef0b36)))) (q (q (q (w 0x59c0c485c384e6 0xfb44a68ccf06c2 0x27bc26483a90b16 0x166c4f8876513ea) (w 0x6262d0828f13f2 0x33121d4c58b1205 0x1d942e1486d8c62 0x166c4f884c913f2)) (q (w 0xda40aa8a8e8b87 0x11ac2588ef5107a 0x1a7c3508ca113e6 0x38640e3889b0f22) (w 0x175454c88b51172 0x257c60d871d0cc6 0xabc4fc89f511da 0x170c20b876513ee))) (q (q (w 0x27d40c485a113de 0x29cc562496d851e 0x17c456586e90962 0x69c23588831136) (w 0x1c7474a88af116a 0x1a7c33189f91836 0x27cc0d3c9f513ee 0x25c62cd89f11dea)) (q (w 0x18ac20c8bd51319 0x2a640d381bb13e6 0xe144b1829113aa 0x17544b883690eba) (w 0x1d944b689a70cc6 0x27dc20b859b13e2 0x6242d089ef0b86 0x20414789f913ea)))))))) (q (q (q (q (q (q (q (w 0x29820d3c0f100fa 0x13ac73c428f97ea 0x214c4f744198386 0xc444c6841113aa) (w 0x1da429b8f4f2052 0x257c4f58c8f13da 0x305c1e289fd11da 0x27dc53788c510de)) (q (w 0x170e4f989fb18d6 0x33e421a83110ea9 0x18cc3b485410e6e 0x23144d387f90b86) (w 0x27f41a88a6f0a32 0x27f22e1c9f713f6 0x352c2d845018a02 0x1d7c2a88dfd088a))) (q (q (w 0x27d45ad88210d66 0x13bc330866b1086 0xf5426189f31622 0x27ec2b4876713d6) (w 0x5fc4f889ed006a 0x16c63b49028888b 0x15a435b496d888a 0x1ade4f684c318d6)) (q (w 0x69c4848377137d 0x1adc4fd896d131a 0x5fc4f889ed088a 0x269c29d89be888b) (w 0x19c44ea86330682 0x15040d389090e5e 0x27cc35bc7610ba6 0x27b40bf89f10986)))) (q (q (q (w 0x170c4df4761888a 0x11143b4805f0b87 0x2a12222c9fd0ec2 0x2d5447f89311cda) (w 0x38c210476196a2 0x20cc428851315de 0x1d82210c3f50992 0x174c5a88bff0796)) (q (w 0x159425f8e5e8ec3 0x332c07d853b1926 0x16c425f86b691ff 0x23fc4fd80351032) (w 0x26fc5fa8c8313aa 0x27cc4d385d31ada 0x11144fe87690a6e 0x27ac1b389d48d6f))) (q (q (w 0x170a1b3cecf1c7a 0x206622286b70a4a 0x27bc40c836701e1 0x269c22289f30b42) (w 0xd9e35b898d13fa 0x1d7c1b48bf51551 0x2abc4058ac90d3a 0xfd4289885510b2)) (q (w 0x27c44f78e150992 0x14044c689f30b36 0xd9c21a89eb13aa 0x170a280c44513fa) (w 0xd9c2228501150e 0x1262280c9fd0ed2 0x27f44ea85010c5e 0x27f41b3850f06ce))))) (q (q (q (q (w 0x3b7c4f84367888a 0xacc4fd84458ad2 0x27f2280c5410933 0x2ba41a08671034e) (w 0xc444ea8bf501ca 0x27ec3b78731013e 0x13044df84e7088a 0x15144c6850113d6)) (q (w 0x8bc4fe409f8932 0x27f204fc09f13de 0x3dc44fe44458b42 0x22f45fa8e8f13ea) (w 0x3dfc124851913f6 0x189c4fb89a7088a 0x26fc04f86210c52 0x27f204fc4e706ce))) (q (q (w 0x31b44fa44998ed2 0x27f42cd8f7113e2 0x269c57289f713de 0x27b429b872f0c52) (w 0x2fd44df8367013e 0x11fc25e4445888a 0x111624c844488ff 0x269c24cc51913f5)) (q (w 0x2b944fb8205117a 0x27b422283670a6e 0x14944f644c1813e 0x13064df84c1013e) (w 0x1262280cb8b0619 0x2b944fb89bf0982 0x14dc2228943134e 0x27e1b3809f13da)))) (q (q (q (w 0x3dc40c4444581f6 0x27ec0c4c9fd06ce 0x8144d389bf088a 0x27ea222c9d506ce) (w 0x1dbc6b240fb81f6 0x3ec1b384450983 0x269c4df809f13aa 0x126207dc367040a)) (q (w 0x26fc4fb89a70ede 0xc4c6b6808f088b 0x23e1b3820501f6 0x27dc2a484c113d5) (w 0x23c4c68367006a 0x19ac0ef40fb8fd6 0x27dc310825913ea 0x3ec4fd84991996))) (q (q (w 0x77e4df809f06ce 0x81604f8fc513f5 0x23c0ef88c90a4a 0xbec222873283bf) (w 0x14dc4fa85e50e2e 0x81401a89f71876 0x269c4df88751192 0xbee1b381fd028e)) (q (w 0x27aa222c77313ed 0x11146b284999cd6 0x3bbc4fd8205118a 0x75c17d87eb01f6) (w 0x23b44af892d03be 0x269c4df898d06ce 0x126207dcc83011e 0x2314476895f125a)))))) (q (q (q (q (q (w 0x26344df89fb040a 0x14dc58a41df811e 0x3ec18b891f03be 0x23e04783671906) (w 0x23c31485371fdd 0x14dc572408f86ce 0x193c1ed875481f7 0x21343ff82491996)) (q (w 0x26fc4f78f7f17b2 0xd9c4c6804d0a56 0x27ec04789ed013e 0x77e2a08545006a) (w 0x77e0ef8ae506cd 0x622102c5450565 0x2aca0c4c2b30a82 0x2ce4462886f008e))) (q (q (w 0xd9c4fe87691ee2 0x27dc04789ed013e 0x6260ef818913f6 0x27d40d385d51751) (w 0x77c4fb809f1ee2 0x62431389eb07aa 0x27f404789ed06ce 0x27e3b78046811f)) (q (w 0x309c2778dd91d95 0x9262fa8f0a8313 0x1cfa17dc2bf14c1 0x216c59f836785b6) (w 0xf6e2e98b51165a 0xafc1ac8d091661 0x1c6c5978318888b 0x109406380428933)))) (q (q (q (w 0x2f7c23a846f09ee 0x72c0e18d8b0f2a 0x1c245818bd70392 0x366c3cb404387aa) (w 0x15423a846d079a 0x13063b88dcc88db 0x1802277c7590ebd 0x143e5ef805d0396)) (q (w 0x170e7bc8183002d 0x60e2e181830029 0x35b22e1c66b1331 0x19ac503464f8ee6) (w 0x1d563358a168d6f 0x3d146738569197d 0x19ac512475982fe 0x19ac34089408f2b))) (q (q (w 0x1c4452e8b068f2f 0x3dc07981b09033 0x147a079c8190a3e 0x15a406540f79032) (w 0x6c62c48aba8197 0x1bf41c3849b03f5 0x1d9c2be86b91666 0x19ac51d41fb8c42)) (q (w 0x31dc35c8fa88937 0xe1c7d4457d8e72 0xe7415287968ecf 0x7fc80f8df4854b) (w 0x18940fb861c8f2f 0x187c6fa8c129033 0x15f461180fd0bce 0x21343cb8f2c909b))))) (q (q (q (q (w 0xa4400747978afa 0x63428f859f0e56 0xc0c2f3861e8e57 0x1e5c3958c2301fa) (w 0x31dc2be8c23160e 0xe147d443038cc2 0x1d9c007472b8e72 0xc0c20687390e56)) (q (w 0x1cec23a82a48e57 0x22bc596833500e6 0x2e7a152c8b90f22 0x1cac7d482eb1516) (w 0x1ce4181840b027a 0x31dc3b58b328607 0x5d439d839e8e57 0x2d6c3c88511066a))) (q (q (w 0x22bc45688b9165a 0x13242158721054a 0xa942518818854b 0x3c24681fb0c2a) (w 0xda41c3838506fe 0x1ce42cd8f450e56 0x1e542be8c770cc2 0x7ee39c8fa90606)) (q (w 0x3c2152c0730e45 0x1e52181c76b198e 0xe7c69480e50b42 0x29ec19a873b0f26) (w 0x1c7445788ad165a 0x22ac12e8a8f0f9e 0xc0c0a28b910cfe 0x34f45a18c77054a)))) (q (q (q (w 0xdac39c8fa903f6 0x31dc7d48303028a 0x51639c81fb1a7a 0xd24452884b0b85) (w 0x2fd43ca81df0ad2 0x8bc18187552032 0x166c7a281fb01f6 0x1ce40a286150c42)) (q (w 0x51639c8fa918ee 0x7ee15f8b351b8d 0x344a117c1450935 0x16bc4b042a58ade) (w 0xe1e3b98c76866b 0x183443f87eb14f9 0x10ac11783f5196a 0xf547b4449b828a))) (q (q (w 0x126c2e18d6d0eaa 0x183443c8b51070e 0x51411783f5196a 0x1ce43ac8754870f) (w 0x193c0a2842b196a 0x303224dc50b18ee 0x23c415184a90d3a 0x20cc43c82130846)) (q (w 0x7244b987610fca 0x2e4463b86610cd6 0x8bc1fa8145196a 0x126c2e1804106a2) (w 0x10ac1c3803303b6 0x45463b4033845e 0x4062019d0190066 0x1ea442881158eae))))))) (q (q (q (q (w 0x32d463b82710b86 0x34f411783f5028a 0x76e26487390066 0x10ac5e3811510f1) (w 0x51465a84c903b6 0xcc69e822f07ea 0x166c7d440338e72 0x1ce401981159e8a)) (q (w 0x12e42428e828067 0xbf438b414580ce 0xa8e2d08fa883b7 0xce39c80330f2a) (w 0x452151c7390545 0x45639c87950992 0xbf630682890c0d 0x1e5208ac2a30229))) (q (q (w 0x185411785a10e32 0x34ac08a87390066 0xa8e66280f0822b 0x3c436088610ebd) (w 0x45435b84bb0cc2 0x1ce47d48c770ed6 0x4462648110822b 0x2d921c3c27901e1)) (q (w 0x18cc7f644238c52 0x50c078442b8a82 0x26f2242c7690287 0x126e4e6838510e6) (w 0x121404780f11dea 0x18a44d18f711fc2 0x2c42251c7691fda 0x2712254c5690066)))) (q (q (q (w 0x211c46287430692 0x15a401983d51772 0x166c51085411402 0x23c29585371422) (w 0x3bd40784033890a 0xa122d7c7690afb 0x16d43a589c50cc2 0x28046e187691456)) (q (w 0x264c29b8a110a82 0x16bc51185db0a8a 0x170e382852b144a 0x170a111c22301e1) (w 0x28442d78a230952 0x15042cd8a011442 0x1c1429585371b86 0x1ecc3da87988953))) (q (w 0x2db44de45c38c06 0x279c4c589dd13b2 0x370c5fa85c28c9f 0x3a4c4c345c38bb6) (w 0x26e412b89af1356 0x2e2235bc3111346 0x261c3e889a3180e 0x1cae01a89b91356)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18791727109),(3,14942159955973048942596),(4,9445872513348911431893),(5,1062978720179380399),(6,9298239979326039523420),(7,13825851550),(8,140754468823227),(9,4464575984433589985302),(10,981874339568910491),(11,981891931754954907),(13,136903023509662),(14,3136315827835799674905),(19,117112149319766),(20,64684541936387269961408664),(21,140204713058494),(22,446469076174420962374633225212215601266694),(24,170436516552711),(25,77078208532950638205575254),(26,16980582641),(27,1711436585058869325),(28,27506272399950055978770451),(29,136904902926505),(30,1085478024403820697),(31,136905305038960),(33,3969995483858265604722155265909893866039853060),(34,145140366901257),(35,140754200355017),(37,616564265785075222772851482792),(38,13423018121),(39,13423149193),(43,15089778950057228369924),(44,15906611389),(45,1153060609002922204),(46,14315182367881767813124),(47,140754200436937),(48,169328347734036),(49,64684910884781741117685832),(53,13691617436),(55,14942214005766452543494),(56,1121528264315855017),(57,207266330951709),(58,9334908288042316177562),(59,873801142919995547),(60,14698569890),(61,9408961005855985311856),(65,13134626769917887266893),(66,1387141674270367764),(67,19865600017),(71,16711630906),(72,71335294317890092899197090),(73,1387248340119765012),(74,107212853936277),(75,13020446739),(79,139104932913353),(81,126033542186047456325828627),(82,1144046812006899881),(83,13020651699),(84,106664641708181),(85,633902378470248627224138178743),(86,11438125357665233338430),(87,116011497177239),(88,9408879933363896836265),(89,116011497177243),(90,70730056608792437849260138),(93,3791296840221634264565139832245526067243171844),(95,66527702081604),(98,4612231000717047078937),(101,1032479775053560347006257381380),(102,10182981046451145187346),(103,693329840980653572514457526280),(104,873787398689071253),(105,959373384130699413),(106,959373384130732181),(108,112711016054933),(109,1603410121479520324),(110,1711436585126027349),(119,10256777031044749778962),(120,2089134),(121,70126220906306276246757529),(123,70126220906306276246757526),(125,136905372786901),(126,968380584794800279),(128,5131984484808465964665015606100120),(129,64684541936387270565503131),(130,963870386419859607),(131,963870386755453079),(134,188186834760201105790816354310),(136,1540281106178498585),(137,210470662604424519479910858758),(138,15704498285),(139,75264192600716640524058825),(140,74960559008592153927794850),(146,9372063014658963726505),(148,4300331404680501380445756228968472),(150,2292105426830165765949484571869188),(158,13020618931),(160,136903896236219),(161,140754603008187),(162,9445818452010501447832),(163,14295916706),(164,76472601789873624123146395),(165,981891933634019483),(170,175926021586973),(171,1441203012076175389),(172,68727597785124),(175,70126220951341723637317798),(177,9372081013112204828725),(178,108207494967681382668443700),(181,972894631594852509),(182,529902416081372929049055608872),(190,1144045709810909342),(191,136904634491092),(193,119857237680279),(194,76773726363573865208463530),(195,7969961822627082551445),(196,462799306899207946952036556567329374257156),(197,441397847418920998),(202,1297054836638056472),(203,9445818464107142906061),(206,70428267776658012068192419),(211,1148557008905388090),(213,38365811911278215035338545744538098112483345612804),(214,9371909876326365200536),(215,819750801170038951),(216,1121514519011106964),(217,72846562137745039782396073),(218,66528037658660),(219,579420622632206799567095038005),(222,10920936392637800587272),(223,11585118260682169860122),(224,1058448729051619482),(226,1387155418031472669),(230,10773132750418941878306),(231,76171182144862937689981130),(232,70729171052474814881349786),(233,11544076450),(234,11544101029),(237,1017928976923287703),(239,136905372418106),(243,10846928735012546469922),(244,10847144907794660253730),(245,3088713),(246,136903627792584),(253,29621818896379103888711705),(256,1612350795918270511),(257,208915598811181),(258,139104932921497),(259,574473698252265855907775398024),(261,61151708623732728287013357033615392772),(263,29621892683360896285057049),(266,1040455772025512107),(267,1711507513289834588),(268,102766738411498663056154692),(269,136904768413849),(270,9445881522748464660715),(271,37783101322572609528234026),(273,140204444623035),(275,3615953696699328118806),(279,128651249950822),(286,76170148956021185508769874),(288,138554169589859),(290,9335124487216131694765),(292,93090940984534540164177970),(296,8671010170415783207082),(299,102265856090152),(300,1085496718383702182),(301,12027664488512367419461),(302,175929175818285),(306,97318457401512),(307,1071985919098699949),(312,136905372278937),(313,1153061709319905463),(318,1914091971288031279),(319,579412764798986396391261356186),(320,1333126515751460900),(321,6369414459848786694579663816376346),(322,32644613074284487991795737),(326,563009330606391332),(327,837769594370015314),(336,8781505959233354866731),(337,9445881516150992011433),(338,1711436583984865309),(340,162730741145638),(341,13577366650333440614441),(342,1657386792662163501),(344,11216124826914795126824),(345,139104932921560),(346,1139543212715319484),(347,563016481123295317),(348,97318457409704),(349,131954214576300),(360,7932928714643200041113),(361,1040442027123564713),(363,954873082366435352),(364,1058463023508177078),(379,71636972352453842398707867),(380,51176819464273243414784537131453825028),(381,544989436484968501),(382,1612345298024710191),(383,72846304045475188969119897),(384,1715940183612497940),(385,17114734779),(396,1711436583582212125),(402,103373340571621238872670229),(403,11584834533905645518874),(405,881484945164732978026796834919),(406,626468994619286449688080244892),(407,8671014676765800259753),(408,116559507521573),(409,113812272791734),(410,17114521774),(429,2515206976177037316018260806860804),(433,544982289659494429),(434,14228742341),(435,14020088505349865627685),(442,819747494782476325),(443,76473745627619976351752217),(444,14905252970223303507998),(449,17114325179),(451,2089007),(453,1071985367463542883),(454,131957302050973),(456,628946084140190170777220038676),(458,2089303612203088261587729672962052),(459,1153058408100077721),(460,1603418372716699653),(464,140204713017564),(468,9445872508402115715258),(470,1544788553761251383),(471,13577312604387992510505),(472,128451984265228652957433923),(474,1144052859521171492),(479,911220592425490498433657045040),(483,3858152796251905559371883185707444078876082180),(485,195717969240100),(486,65305546098163960627262069445190795268),(488,1338772745269375909803418336673796),(492,11953868503918762827842),(493,126035128889809657284673589),(495,1927594522087743541),(497,112163609419970),(498,4612172461069388251196),(499,116561924366530),(500,9187406393047214530718),(502,140204712829116),(511,1042422289055269142750961246233),(512,12027736550504854511682),(514,13134464626585258762260),(519,963883583378350274),(520,69521204589672051368296600),(521,11474338724744826101801),(522,1896155095327383605),(524,229253879078947),(528,566248469837696112585378001374178724347910),(529,9187550532427431993513),(531,139104932937947),(532,15386196902770717016099),(533,140204444295337),(534,614090803816416128959495078054),(535,9445782423213079830688),(537,8855491114252897206356),(538,1153058408100339881),(540,77380661380308375325556905),(542,20106865618431104442132124938300080132),(543,139652608213075),(544,70428452410750080338509977),(546,11363757365882650009629),(547,12765561280206010441805),(551,7018530795329298214214326133735450),(552,8744815164409612288203),(553,5111736737223203106542903112990818),(554,1076489519061647518),(560,9445818447611515232365),(564,132507192058014),(566,32522068879422984747060014540601052949992112701444),(571,981902378725433398),(573,140754468577483),(574,71939757254718455763452074),(575,1080982122096296133),(576,1148554806727999671),(578,140204444541115),(586,118478825837213285475287046),(588,563016479579480093),(589,5172608717882697750672173101908009),(590,1040445327000658083),(592,3984978651816139497492),(593,77078208559972235902689332),(594,3984938117768413618217),(596,1148554808741314646),(600,1513254010252525640),(601,1513271052884099148),(602,1148547113099509926),(603,7969952819276588564616),(606,1080982122096328904),(608,139104396075221),(610,544994384891535410),(613,1878059874324602930),(614,6937351638406278129091736837947396),(620,1148547663124029642),(622,1044962121640239299),(623,579406717439409859581773774898),(624,9187523504231927152809),(625,1878057675569782834),(626,9408924972110828609702),(629,1878047779428147236),(631,1153061708313223351),(636,274854729019061305799199555590),(638,1071985917353828522),(640,571993285255309899204398399638),(647,7870456373679777930733653311225860),(650,4169446102449175207958),(651,11807303349947760787501),(652,68727060471849),(653,14161215639),(657,990910129817329860),(658,139104932765848),(659,968391031027605652),(662,968389381894627481),(663,15533194440244534247506),(665,1153060608600088764),(669,3615931166605556752425),(671,1153060608600088763),(675,1032507282617525127191860781097),(676,10920981438528873594905),(684,1058449279075770522),(685,68727597662261),(686,195720317820963),(687,1153061706232447158),(688,9298239979326039621694),(691,1139541013624758459),(698,230284051237417362433687814148),(699,307037240588836579333829165060),(702,140754603008190),(706,508965585724809257),(707,130306356609221),(724,623994324130717185556929380549),(725,886435798775245876927977603158),(726,136347831435325),(727,140204444541118),(728,9408961005855918588057),(733,1393943589519678536846289103611853534897766406),(737,4340960602211268461226849939021911),(739,139652608196691),(742,633902377990543199417793052832),(750,4827795387310923906688518142222511),(751,17047175219),(760,13355929156956256428111),(767,64685353669682208348749906),(772,71032952232065437472727198),(773,68727597834299),(775,1153061709319905515),(778,1135043461243666541),(795,11364176226488867577909),(797,66526292648006),(804,4058747620859629445193),(805,102262970982508),(807,76170370371000962132697142),(809,76775645036626712816574546),(810,1878054926186668087),(819,13577312605488443662409),(820,229262335164466),(824,140754468823228),(833,2515296122368746694291070814126084),(835,11363577185613537116185),(836,8892402629447102455981),(838,1148531167496429742),(841,138554573168874),(842,71939757254703061325463722),(844,9371900862527893078098),(853,13208350698567593484326),(858,132507192090782),(859,41875732727022096322292922433210605608),(861,9150566961835326505053),(862,1144034166347636829),(863,77380661380294631497326750),(868,140203773485214),(872,927846539149631651),(873,9298194960924904570973),(874,9445854494003337437337),(875,544997684701651024),(876,9372026984762365821119),(877,208915598762037),(882,544968543952085028),(887,11585118262331840045098),(888,873798943896707223),(890,1059747404275054983727332892696),(891,8523224525002509721750),(892,427446162526816703371777089616536173412356),(893,1059749217811574547537573068853),(895,7895963127665627152443),(896,140754603065503),(898,140204444573886),(899,17780270328602092265278209970992627716),(903,237501088940082),(908,544992185599803465),(915,563012082405703748),(917,338961284868717961153406165260220875890728),(930,1603350194001715241),(941,66527702114372),(944,38091780359720031063593876495393197729053239459844),(950,8523413693780588830883),(954,1603350193397997645),(955,195720250826797),(956,68727597834285),(957,14499438098204019703812),(958,195721459228708),(959,14647012050793696116740),(960,14794586003383372529668),(961,14794631044877875544068),(962,175926021562405),(963,196819494387719),(964,1396146124611698710),(965,9371981917425580875889),(966,195719647174733),(967,26297272829387928985026585),(968,3547457),(969,170428262178838),(972,103371643980144692064608338),(973,1540278907021221919),(974,102767992790143508155433028),(975,14610163604140780027908),(976,14794640053176776130566),(977,14942204997467551956996),(978,129660319644891343849947155),(979,14351918195407746891782),(981,14610172612439680614406),(982,233103042428978),(983,231453774987314),(984,100063678734341),(985,235302065684530),(986,3514711),(987,1603421121428668484),(988,3219733),(990,3186967),(991,3210116307782828728345),(992,3449113),(993,1630363545496281162),(994,855785096552456355),(995,77077692010592030286143646),(996,3186971),(1000,8043735271625733152808),(1003,1541591888941272553707278082113540),(1004,3186983),(1006,3252519),(1008,3350823),(1011,68726724927529),(1012,9187532492732100952104),(1013,3547433),(1014,3186987),(1015,435579043755315770397467999636953747382290),(1019,11807060213846025683004),(1020,3449141),(1023,3547445),(1024,846779545894019226),(1026,3449143),(1027,26297272802366881110859795),(1028,139104932921559),(1029,3547447),(1030,3383611),(1031,3416379),(1033,3547451),(1034,4169459615997909983273),(1035,68727597834293),(1038,64080447956952331439456310),(1039,3984938119419493163028),(1040,3383643),(1041,3514715),(1042,13578415989046484197455),(1043,1582216129875072045039775274549252),(1044,3252549),(1045,3187015),(1046,8781713157805590405283),(1047,3252551),(1048,1333127614860410888),(1050,3481929),(1051,208915598811195),(1058,544986138151632969),(1059,3449173),(1060,1860036679722000409),(1063,1148557009912447166),(1065,8539174248719281661762457749815300),(1067,3416411),(1069,229254751731762),(1070,37782916801080430097506354),(1074,13134523170631635591189),(1075,1139527817807208596),(1076,963872587053187123),(1078,77380661380295731948413097),(1079,3449189),(1080,441400597741617202),(1083,1020138762519694994750529044500),(1085,3449191),(1086,16913113277),(1088,3383659),(1089,3416427),(1091,3481963),(1092,14647124667723489001476),(1093,3187055),(1095,9445872508950663569618),(1098,563012082740985903),(1099,139104396083413),(1100,3022969),(1101,3481969),(1102,127008827957397),(1103,227055728476210),(1104,93700237360177263883894871),(1105,1148554804378492952),(1107,3136275285543548690457),(1108,9297915686064854237282),(1112,544989436686442532),(1113,1085496718316200105),(1117,1071985916682657955),(1118,139104932520089),(1120,140754200363209),(1121,21475328017),(1125,16107577515),(1126,195719982514212),(1127,8855265911731607879816),(1128,139104932921545),(1129,72846340961481333518287016),(1130,11584834534455803985955),(1131,4612194975768654815305),(1132,68726657818669),(1133,275402814367539348174450523781080335697339824468000774),(1134,102761830983068566870712357),(1135,14905428604010761609250),(1137,66528037658692),(1139,130305551278274),(1141,8781690621113876734121),(1143,8855274917278641930292),(1145,15533302544222139375666),(1147,9445872497405590020283),(1149,4464621031426389368905),(1153,9445872508402115772602),(1155,140754603040951),(1156,140204713009335),(1157,139104127639708),(1159,8781708649255677542556),(1161,1477241706377764937),(1163,130305752391836),(1164,1711436585125765173),(1165,11806425146921314607145),(1166,169328750534697),(1169,1387177408666705961),(1171,1040444774828761246),(1173,841863911624790196802671910965),(1175,4612172440176049930260),(1177,1387155418031357971),(1179,1603450799718309933),(1181,8043744286523381202967),(1183,11364014096904631050294),(1185,1121523315305275561),(1186,8523301090044801261718),(1187,76775644937557412525260850),(1189,9445872505652397138133),(1190,140204712829101),(1192,72543445338214381611319408),(1193,563009331009069076),(1195,89620667891861),(1197,1148520721666203814),(1198,1387177408398270500),(1201,113262516822174),(1202,9150409311109021220904),(1204,1135033562417643581),(1210,140201558532283),(1214,1148521271623344298),(1216,139102651064468),(1218,1062978718233223331),(1325,7969961829224420925593),(1327,107603253202604875472871475),(1328,66527030820914),(1329,8458032230904466647746753067089926),(1330,6715371509697263132726),(1331,14462598659850004201478),(1332,1582191371073917402547305542893572),(1333,487341180215430467547065320298431920603140),(1334,208915598770229),(1335,208915598811189),(1336,139104396091548),(1338,1116992771199557683),(1339,66527836299302),(1340,139104932667561),(1341,3383607),(1343,4464575970687882510377),(1344,195720251088973),(1345,4807475834065779903630703364325524),(1348,14351864145614343290884),(1349,1148544913002389679),(1350,1612350796187099174),(1351,14499483139698522718212),(1352,1261037034668236822),(1353,1153060609002741948),(1354,132507057873052),(1355,16980353196),(1356,66527702040612),(1357,69958594530104525375331509517569540100),(1358,129208120131762),(1359,26297272802366881110859801),(1360,208915598770235),(1361,563012079989514285),(1362,139103053717676),(1364,11437373172956055093273),(1365,3481957),(1366,8486457139293252649042),(1367,3481959),(1368,2941239),(1370,1144016568054095892),(1371,7969952822024561991833),(1372,12618036865012607672345),(1373,1121517267924459668),(1374,33249260510064489745686564),(1375,196823789396038),(1376,7010605019008228155546),(1377,1139529467276443796),(1379,117660227125299),(1381,1630365194897940522),(1382,9445881522748665798843),(1383,1148549312122773662),(1384,8117553799512148492474),(1385,1769969080590188548),(1387,195720318345252),(1388,1603335349118509092),(1389,3383655),(1391,1387177408666705956),(1392,13208364211565834723401),(1393,136905372663977),(1394,136905372786904),(1395,2531449),(1397,138549740404773),(1398,1540287703248683087),(1399,1540287703517159503),(1401,1333157306506223624),(1402,1080963973643755579),(1403,1040449725718405270),(1404,8486403096097724186696),(1405,391858251517845529),(1406,13208364209366475857993),(1407,3088753),(1408,1441185969578876976),(1409,66527030706212),(1410,544996034964373574),(1411,14430134434),(1413,3416405),(1414,89463499352823209046384676),(1415,2793781),(1417,8671010170416655884454),(1419,3514709),(1420,1932090974889607188),(1421,36573142359167619555549221),(1422,3407993),(1423,93095922141399633053057074),(1424,544986138151632964),(1425,1896155095328423989),(1426,33249260510082084213694514),(1429,74962256009935854345502827),(1430,3416445),(1432,68727597662268),(1433,1153061708514517182),(1435,3481897),(1437,12544177830023884349465),(1438,500952138589626941808174621418806397075462),(1439,1603350194404778020),(1440,75264118741675603815604374),(1441,2629753),(1442,66524614721568),(1443,1153060607123562683),(1444,8117540287063797637321),(1445,8486466146492507406418),(1446,3514649),(1447,1144040761672925266),(1448,3416421),(1449,1607825203843858440),(1450,3416373),(1452,1153058409979633880),(1453,3383639),(1454,1630365194897940554),(1455,8781695141208057897161),(1457,1148521271623344282),(1458,8781695141208057634985),(1459,196819494158374),(1460,196819964190790),(1461,3615931167705336832038),(1462,4612095892726682656793),(1463,2924855),(1464,14020660535082455892020),(1465,1531292598890307604),(1466,66527366266918),(1467,574464934093543529900582158500),(1468,68727597834332),(1469,41376886855392946000530453952975798421),(1471,486445388564701225),(1473,23892639749),(1475,1603418372179566597),(1478,186931338715141),(1479,3615976216347537866788),(1482,544982289659494420),(1484,93096659740909767536058418),(1486,13135613054937746448420),(1488,1148557009375371451),(1489,77380144830941916288123055),(1491,1324112719359836199),(1494,9445872496305608679618),(1495,1135039058767880232),(1496,70126220762173494508462216),(1498,486442639785631785),(1499,57491281263333675548262985215131041796),(1500,12544767872495180750916),(1501,68727597793372),(1502,563016481458970716),(1504,11363577188362316300313),(1505,208915598639157),(1508,208915598762076),(1509,1148518522038804630),(1510,1540287703248683081),(1511,68727597793333),(1515,1603340847549161545),(1516,12544200349122673680409),(1517,77078319019720707825705013),(1519,14315015698961427202052),(1520,8523251546600273944726),(1521,71939757254711858424995998),(1522,1396149973036736534),(1524,169328750534692),(1525,762647840324513794652226682933),(1526,9298014799895098245269),(1527,1387141124380139545),(1528,1396163716932083743),(1529,1441184320042999840),(1530,12483739699),(1531,842274297670394025),(1532,1396148323769294870),(1533,1396163717200535577),(1534,1477228511432826888),(1535,1603350193397932105),(1536,4464494916890578559001),(1537,4169446102448839639090),(1538,486442641329111076),(1539,1860040527677186101),(1540,1121523314298642601),(1541,1080992568865316916),(1543,8634112169872106864802),(1544,9150666053124642177132),(1545,118209178296482),(1546,544968543817728020),(1547,195720318345284),(1548,846779546229661850),(1550,233653469462564),(1551,140754468692156),(1552,1044962120432017571),(1553,1071983718196240547),(1554,544989436820758578),(1555,1531274456680013844),(1556,12618036865013211799574),(1557,13209012797537443446854),(1558,1531274456680013892),(1560,1657386792662171689),(1561,544986138285875220),(1562,3088727),(1563,9408897926320587399322),(1564,66526292647958),(1565,1603343596931948585),(1566,8458019846062468561463897093095428),(1567,6247192628587318910587235498770436),(1568,1387141674136051732),(1569,1860040527677153333),(1570,1794100),(1571,1414164371814653978),(1572,9445872493556225515707),(1574,4464526443738177118233),(1575,29621818855846707108134953),(1577,13208364209366475661353),(1578,11363577184513824161817),(1580,1603340847884443689),(1581,69520245138269195536343091),(1582,1032507282617525124442947469348),(1586,1387141674270367780),(1587,1612350796187099206),(1591,131949784834100),(1594,1612349146651091017),(1596,188029843726418),(1598,188022327386179),(1599,13135613063733839470612),(1601,102265856147493),(1603,886441239310459122617369034876),(1604,175934678630432),(1605,1477227412391010374),(1608,8523251547150365376687),(1609,3615868116210773565476),(1610,1657393389933281360),(1611,4612100382582012002324),(1613,124258908332215),(1616,1657386792527724585),(1617,1603343596327903268),(1619,119988322814695694584037380),(1620,1387141674538803236),(1621,1711436583985127484),(1622,1139543212782231701),(1623,195720318378052),(1624,3984960623671788322857),(1626,15705358435),(1627,108207716346633462725804084),(1635,1153061708514156719),(1636,170428262178854),(1637,12483272765),(1639,13758865594),(1640,1540278906820108367),(1641,3984960641266256355401),(1642,76775275543258197465309252),(1644,93700237486280254487330902),(1646,8523251547150365376681),(1647,9298276034514290114620),(1648,196819964190758),(1649,8892402629447102603466),(1650,1121525515335098537),(1651,119861130461267),(1652,1117009269243183173),(1653,8670771448846790983843),(1654,767592950577887103354531102742),(1655,13909408043660213051440),(1656,68727597793340),(1657,529902416745590867123740753990),(1658,71032730672951778725888163),(1659,7342299593926838509650),(1661,13208377722364716834889),(1662,1139539913106489500),(1663,9777071615334374490116),(1664,7010587002960048496790),(1665,3800470677031586553897),(1666,1711436585461702716),(1667,188022595969094),(1669,11363757328498918924313),(1670,1071985919434211494),(1671,1715922041402204228),(1672,1396176911071592495),(1674,594281948913537227862888300596),(1675,66527702081572),(1676,11031495253841127014404),(1679,4464553466435654311989),(1680,3984978655114875707442),(1682,1441220607819104301),(1683,7220805245081456353340006162628614),(1684,1297054836503805975),(1686,126458200121538),(1687,1396149973036736550),(1688,8892402627248079315142),(1689,544994384287326263),(1690,544982289659535380),(1691,1878059873988993079),(1692,8818561578617231671459),(1693,139101912670395),(1695,25692219556204164505796614),(1696,68727597785148),(1697,1958079),(1698,1441220604195168304),(1703,140204713017557),(1705,229255087276082),(1706,1531274456545771597),(1708,463915845555757097),(1709,140204713033918),(1710,1080992561818869812),(1711,4605253625684767295239061072528333671166427140),(1713,1387168615258095669),(1715,139650460467263),(1716,15121510078609214046209153087049875460),(1717,140754199961753),(1719,1387248334481612853),(1720,88521290481813),(1721,66524413337641),(1722,4612194984013112713257),(1723,1441214007326769193),(1724,4683302147832440875226235008871917653831237636),(1725,1657386792661942313),(1726,23891640325),(1732,1153058409375523029),(1733,14351949740946371952644),(1734,9298240005714318688366),(1737,1531273906789957709),(1739,15705137349),(1741,1603340845535633449),(1742,968380583385440407),(1743,544968544220520489),(1745,10920801280799883444249),(1747,3813545860838553627137867842359012137675833348),(1748,1387155418434150429),(1749,127248593063336578107744306),(1750,188022327517206),(1752,128657222557782),(1754,1603340846676647972),(1755,544989437089194034),(1756,136355146301539),(1759,8523364151435908800665),(1761,14363033683),(1762,16980517051),(1764,14499523693536048365572),(1765,14832804012),(1767,12101446958458664722457),(1768,15704285236),(1769,1540292101295194191),(1773,106663500767381),(1774,6937178365188342412731275467743314),(1775,4464593998832300646453),(1776,13134523184377678299157),(1777,1153061708312797359),(1780,208915598319661),(1782,1387159816480661533),(1783,1153061708514123951),(1784,10403119253),(1786,8781690634857772146863),(1787,990912328639266975),(1788,32341975777489413881610265),(1789,128106796474565),(1792,8117526774615245340820),(1793,188022327517254),(1794,12545227169837714227229),(1795,1121517267924459716),(1796,972894630654935123),(1797,972894630654402581),(1799,188022327418947),(1801,8117526774614708150424),(1803,13624737989),(1804,544997684701659177),(1806,513166580958660711953458665296182335045636),(1807,3800335546501367627784),(1809,819742003801809045),(1810,114852565035841494197010436),(1811,1878059875398467634),(1812,188022327492615),(1813,140754468643004),(1814,120960709206164),(1816,2367765),(1817,1878060973500547109),(1818,1603343596932210761),(1819,1891580570556522549),(1820,196269402898482),(1821,1022646675111050293410137563159),(1823,117661368910023),(1824,1387212593038794788),(1825,7708226811039650114531746854019076),(1826,120411020501140),(1827,616564567463073759923684302996),(1829,8707921672961711890595),(1830,1441214007326769199),(1831,187473309876274),(1832,563009331009085466),(1833,1342130966160039973),(1834,544968543817842708),(1835,633902376736029476273035395222),(1836,139104395952316),(1837,85772108750997),(1838,1558296054712672282),(1839,990910679573217349),(1840,1135017065582338117),(1841,12684927138),(1844,12629146746706792224430061777502388228),(1846,1387141674135920659),(1847,9187518980837935972488),(1848,1396146124410331167),(1849,1135009372893061174),(1850,27808430166957159992410132),(1851,1153060608667254845),(1852,229253677752355),(1853,574473699433001613256558190728),(1854,231452701007907),(1855,486442641329258546),(1856,544989436485001269),(1857,9445723876418527658136),(1858,1387163115082653732),(1860,1896074820777844772),(1861,963211045192985788600021024774),(1862,1441220603456757785),(1863,4169446090902021226537),(1864,1135024768069632083),(1865,37782289562238477230555161),(1866,544997684701659216),(1869,139649251450917),(1871,8744603470484557111450),(1874,102767992727026588422127636),(1875,3800470670434516787241),(1876,9445818454210262933664),(1877,13135468926553383272468),(1879,26297272829388478740840473),(1880,9445723876418527666329),(1881,56493914028713421065495267738692747270),(1883,3615931166055800913942),(1884,76775977069031534984896681),(1885,51509674140279809521464314400583319556),(1886,29621892683356498238521369),(1887,1878054926387961875),(1888,3800470679781909274674),(1890,209463542431794),(1892,1724175665335251888982071854546948),(1896,1121515067961434281),(1897,9445872497405791412384),(1899,1153061708111863998),(1900,1032479775643851669708254265348),(1901,175925887361063),(1902,136904768676024),(1904,563012079989465129),(1907,124808261599429),(1908,963877534856102039),(1909,37782141979269342450565145),(1910,1144052859521433668),(1911,1333127614860410916),(1912,1153058408301404313),(1913,1153058408234295449),(1915,1751954682080706564),(1916,111232612894837719207133231),(1918,14094319715),(1919,4868357730335917248893802712858708),(1920,1387141674136035363),(1921,544994935116832809),(1922,544994385696800818),(1923,66527634800690),(1924,8892389116449197318345),(1926,544989437089210418),(1928,169328347856941),(1931,1121513418693992617),(1932,136901614297225),(1933,141301540077764),(1936,103914654646424),(1937,8523364145386782736542),(1939,1878046129221156901),(1941,544967994062028820),(1942,1761454),(1943,1765429197884588056),(1946,14021128846211247677481),(1947,1121515067961319577),(1948,12544930002089819013140),(1951,8338901217047823794363),(1952,1153058409308160169),(1953,8781690634858913095846),(1955,1080995317913796767),(1956,114857251139427585899315320),(1960,1153061708312830135),(1961,860287595661549730),(1962,28682984419982309845688739230674320646646179872772),(1963,544758000333977082968624504882),(1964,1153040265621577888),(1970,1153061708313223399),(1971,1117024664687247412),(1973,74962256307231160421384244),(1974,14020669548879184478394),(1975,1139540462862434491),(1976,140204444573927),(1977,8117540287063797244057),(1978,140754468831419),(1979,139104932954299),(1980,106663500800151),(1982,15435849780),(1984,4464553468634677567541),(1986,1878103311409496146),(1988,139651869827258),(1989,12544200348022960726045),(1990,1414162722144378906),(1991,139104932921557),(1992,12483518613),(1993,1144046262451904580),(1994,5111761502069724842976655652880508),(1995,13577366650333441122352),(1996,138554573144173),(1999,93700385132288238238384187),(2000,594280739987771709756495724636),(2001,1751958532250755109),(2003,1711499815500619836),(2004,139654890078317),(2006,15495544278082228994074),(2007,34156102471260894323499061),(2008,34156102471263643907989554),(2009,878301993499820183),(2010,7010587004609114611861),(2011,128655343509562),(2013,93699647064350406463643686),(2014,72846303932862655343345815),(2015,76775645036653104183443577),(2016,139652205445189),(2017,136903896244420),(2019,1396172513293557801),(2021,1144042955796766823),(2022,1035927976698961979),(2025,103371644043204984465670198),(2026,1711436585461702709),(2027,1144051208778375258),(2028,136903896244372),(2029,69521130789177804647530548),(2030,1657386792662163497),(2031,3615976216347537866802),(2032,131957099700276),(2033,136902687924377),(2034,1121523864993865881),(2035,4612194979066853892146),(2037,1657386792662171695),(2038,140204444549336),(2042,1715930288813129778),(2043,29621708116834919939194900),(2044,93699647181460495489728571),(2046,970579147049783329211019296774),(2047,108210667280679874568093743),(2048,107214867447987),(2053,1896069324696117301),(2054,11437373169107630080019),(2055,139649251942449),(2056,1080992565644075062),(2057,76473265944734366996922555),(2059,968387181864665239),(2065,72846340749794557503545480),(2068,9445854494003337691289),(2073,64684541954401668739301527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2314103 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac317902301e1 0x14dc6e1859b0d6e 0x15042a2804d0a56 0x1ade01a808f0952) (w 0x301c11e886b0e89 0x334a395c5db0412 0x27043a2c1150ad2 0x1cac11e89c71386)) (q (w 0xd40478dc30b36 0x1c142e186b70412 0x14ac29b85450a82 0x265a11ec4a90bb6) (w 0x170e5208a151d26 0x170a35bc7691665 0x1d0a2e1c0350582 0x8be11783d51a1e))) (q (q (w 0x8f451785c31391 0x12a42a285370b36 0x285a11ec6b7011e 0x28ec5188a070e8a) (w 0xd435b823d1492 0x1c142a085370b36 0x19cc3a1423d8952 0x389c16680bb0696)) (q (w 0x2ee2b48b0b165a 0xb36427869d0c91 0x293c7cc85691f41 0x14ac30185db059a) (w 0x28643828a450952 0x28242cd8a330a6e 0x15f451e42cd8a82 0x8f63b4823d059a)))) (q (q (q (w 0x89c40583eb19d9 0x32d440f42cd8e1e 0x1d2c33089c9018e 0x281450a89970b6a) (w 0x15042a287691482 0x1c1429585371b86 0x176c68a434b8b5e 0x1b7448145c39396)) (q (w 0x8f438287690b6a 0x389c16089d08c93 0x19246438a4910f2 0x370c2a085af0696) (w 0x23c382852b0a6e 0x28c21a5c23d0dba 0x21e2324ca2f1f62 0x3ebc4e140bb8176))) (q (q (w 0xb0432446b7942e 0x1ada324c9c71406 0x1ade32483f50e8a 0x15a4063889f10ed) (w 0x27fc4c785db0cca 0xb041a486b7140e 0x270235bc6490e72 0x25644e189890176)) (q (w 0x24944e5816511ca 0x8ba05dc6490d6e 0x281450a86d312d2 0xd2c39c85af0176) (w 0x15142cd808f047a 0x14ac29b8dc30a82 0x38da05dc4a90e0a 0x265c3698bd9108e))))) (q (q (q (q (w 0x28f44e48a3b142a 0x395a0b2c7390b36 0x280a117c2cf2066 0x15a449d8a310a2a) (w 0x170c37d86f517b2 0x1ed477f859b02ca 0x370c3cc88511616 0xf543df89d682cb)) (q (w 0x1bd43a78b3b0682 0x3bfc0b28cb7190e 0x2abc4288b0b0f6a 0x5966e1879910aa) (w 0x592059c0b3181d 0x16942da8299045e 0x1d7c1118f4701e2 0x1c1425480bb090a))) (q (q (w 0x14dc2a085450ed2 0x377451340bb8a56 0x8f61c180ba8447 0x278c11185d30759) (w 0x370c32a4223947a 0x8f4047852b0a6e 0x1b7c2fc434b90a2 0xf541fa8c75083e)) (q (w 0x2abc1a589d913ae 0x214442a8b51106a 0x1e642e985370a82 0x15142a08dc30446) (w 0x8f4047852b0a6e 0x2c2c59d89c8875b 0x200c45044a9942a 0x28544cb83d50952)))) (q (q (q (w 0x15042a283ad140a 0x1e621d6c23d0a6e 0xf54254851590a2 0x370c5028a15132e) (w 0x14566e185148953 0x1e622d7c65513ad 0x12a42e98dc30696 0x14ac29b85450a82)) (q (w 0x279c1ea82188697 0x16bc1a589d913ba 0x12a42e985151616 0x15142cd83ad006a) (w 0x23c29b8dc30a82 0x3c210cc52b047a 0x2ec10c834b870a 0x8cc11b83c68433))) (q (q (w 0xc8427884f30a9e 0x20344108b17188e 0xd0c5e087f50ffa 0x259c4e28ac7018e) (w 0xf7a1d6c93511f2 0x31c2e983d51632 0x264c51189c5078f 0x151410c8a011422)) (q (w 0x14ac29b8dc30a82 0xb3210cc23d011e 0x278c52280e50baa 0x2c7a1efca271336) (w 0x200c6e88b550686 0x370c0728aa9059a 0x1282254cbf506d2 0x40444f089bd018e)))))) (q (q (q (q (q (w 0x370c25489d913ae 0x266433181288943 0x15042a2898f1146 0x8f429585371b86) (w 0x23a094c2191ee2 0x207a250c72d0942 0x27146d880c70cc6 0x12845008a11144a)) (q (w 0x151439683df0252 0x14ac29b8dc30a82 0x2fd410c8f710176 0x37e405a43df847a) (w 0x2544094881d0bfe 0x15143b483df1e82 0x14ac29b8dc30a82 0x8647b880bb06d2))) (q (q (w 0xb3205ac23d17ea 0xb364e28dd101ca 0xda45ed8a9f1455 0xd0c54f803287bf) (w 0x33cc1c482cd07be 0x14ac29b8dc30a8a 0x2fd47b8808f06d2 0x185c1f58035047a)) (q (w 0x188435c86190536 0x193c05d8219016a 0x23c29b85450b36 0xce05a8035047a) (w 0xcc4c588a316d5 0x1ae4310861903ae 0x14dc6e18545016a 0x23c05d83690a56)))) (q (q (q (w 0x267a019c219047a 0x3f7c4cd8569006a 0x26544c882d70252 0x370c2a085450b36) (w 0x289205ac52b0a6e 0x28045108a11075a 0x4a65fa808f1d7a 0x275c4de83d50f1d)) (q (w 0x2d409489db13b2 0x15042cd80330ba2 0xda429585371b86 0x8647b8808f0176) (w 0x2ec1a5823d17ea 0x8ec33d8d188067 0xc8453682e502a6 0x204446287f517e6))) (q (q (w 0x227c0f281e31036 0x2a8c5b5885b0f5e 0x14240918ed2816b 0x1ccc5a380bb9a76) (w 0x1da471585250066 0xa6411741298b16 0xc4c2d380f10b4a 0xdfc240875f0b42)) (q (w 0x128c4e842198ed2 0x35d4518422f8066 0x289211eca371466 0xa6e5158a271aea) (w 0x2912166c7690ebd 0x129412085d51dc2 0x2b947cc823d0992 0x23c7b880330b36))))) (q (q (q (q (w 0x2ee216bc369090a 0x285c1ea891d161e 0x162c6e18e8f140e 0xc5c481807b0aca) (w 0xb5c01a809f0e66 0x3dc401987690b36 0x8241758485011e 0x8ba03dc50b059a)) (q (w 0x270469089c30752 0x271c57280471fc2 0x1da42cd807b1396 0x1ee2428f710066) (w 0x289a117c5a11389 0x2b942d08a250b0a 0x12140478f710066 0x311a03dc07b045e))) (q (q (w 0x15f2166c70f1026 0x35a416682d786d2 0xf4c2fd87770386 0x227c73f886b0792) (w 0x23c2d089ad0992 0x1da402389a9090a 0x26bc490895511c2 0x2b944da86630b36)) (q (w 0x3fb431489b30baa 0x18a44d18f710066 0x1ee019807b1fda 0x36c5ff81c31cd1) (w 0x23644378e890186 0x26e455088c5125e 0x142c01c816d0a4a 0x24844aa88e11ee2)))) (q (q (q (w 0x198c2ea859b135e 0x23c4d18343130e 0x16844d64039890a 0x26946b5803902db) (w 0x18a43f489b51352 0x3fb43998ae5008e 0xe67b880330ed2 0x3dc44f08a6513c5)) (q (w 0xe41048485011e 0xe6019807b15ca 0x16943808de3001d 0xe63b48039008f) (w 0x121401c804717e9 0x302c47740398ed2 0xb363b4804680f7 0x2fd2189c3830ebd))) (q (q (w 0xd2e3b48313059a 0x2894515866b0dfd 0x356451e43839446 0x29bc57543ad936a) (w 0x227c43588bf0bf6 0x26ba240c3ad07bf 0x8f624084c9047a 0x8f403dc07b13a1)) (q (w 0x137a11ecf99196a 0x271c4de89cd0992 0x166c11e44819392 0xcc7f6862d011e) (w 0x168414d44858856 0x23c242816d00f6 0x1da41a580390626 0x10ac0198fed0c5a))))))) (q (q (q (q (q (q (w 0x268c33a849a82db 0x1324681429b93a2 0x290451589e70ba2 0x198433a8659146e) (w 0x1684189808f0b36 0x1c143b480f1052e 0x14645bf8a40890b 0x1da4189808f090a)) (q (w 0x174c26483de890b 0x26c44d789ad175e 0xc5c01f829b090a 0x5b438285a101e2) (w 0xe4189808f0b36 0x1da439982cd0696 0x10ac0198fed0c5a 0xbcc5b78d2682db))) (q (q (w 0x268c4d289551242 0x340c4de429b9362 0x12944ef43df9962 0x174414d83df1392) (w 0x41c5d680970cbe 0x370c55680df1dd2 0x10c421b8509024e 0x5340cd81690b9e)) (q (w 0xd04330890b00b2 0x23c2cd8671043a 0xda47f6834b0626 0xc5c01c85a1052e) (w 0x213c38085a5001e 0x1ccc21582cd02da 0x35e202cc7690066 0x18dc7cf80310686)))) (q (q (q (w 0x202c2408b87010e 0x1ebc43587e30fea 0x370c44f870f1696 0x32d448185650b16) (w 0x213c1b485a100b2 0x166c316842b02da 0xd2c01c8313011e 0x1da40198fed059a)) (q (w 0xf2424a83b08063 0x311c0998d69151e 0x70c0e5836b17e2 0x18dc56f893f05fa) (w 0xe645ff80870f0e 0x200c3fa83f5164a 0x20445558b37155e 0x1eb442d889f15f2))) (q (q (w 0x114c0478b4b0f5e 0x1662e98639006a 0x33644ed84131359 0x104c7e340879402) (w 0x41e50189dd135e 0x41c26485a1010d 0x166c3b48313011e 0x21c2d08058810f)) (q (w 0xd2c01c83130b36 0x1da40198fed059a 0x149451540598062 0x7ec05a88031ff2) (w 0x259c47c885b1806 0xd0c2e988711326 0x200c37c408786d6 0x1ebc42d818b1022))))) (q (q (q (q (w 0xfd41f7896711f2 0x21e2e9808707e6 0x21c5008ebd131d 0x276a043c5d306d6) (w 0x88c04389d71d82 0x2312043c5d3011e 0x280c4ca8a6f10a6 0x28dc4b588fd1466)) (q (w 0x2ffc2dd40b58992 0xa3443780c30386 0x19d453788c5125e 0x24d451584cf0686) (w 0x289c4c98a0112ce 0x149423b80b51442 0x1b542d0808719ce 0x23c2cd80590c5e))) (q (q (w 0xb341a580390626 0xc43b480331fda 0x132457d40598ba6 0x40a44c485a1138a) (w 0xe43b48313011e 0xb344de859b138e 0xfd411740878062 0x21c31789a31d4e)) (q (w 0x23c02c89bd1382 0xcc7f682cd0626 0x1662e980310ed2 0x1bcc54a85651d61) (w 0x1bbc11886590356 0x204452085d1196a 0x26c429780350a76 0x3fb41a58639062e)))) (q (q (q (w 0x24f401880330e66 0xd0c7e6896f1202 0x1da4189808f1392 0x28bc26482cd13be) (w 0xc62cd803900b2 0x18bc36a8afb132d 0xc4c04784c90062 0x28bc0198fed0ed2)) (q (w 0x16416689df0b36 0x168451140318072 0xc601c80590062 0x28da01cc1b9028d) (w 0x339c2928a2b0992 0xb0403d40598b36 0x21e1c1807b847a 0x11dc2648c53145d))) (q (q (w 0x297c15f89e0816b 0x23a061c86f0f5e 0x1b0460380c30432 0x3c436586cf196a) (w 0x22fc462842b0062 0x1d34720808e820f 0x17ec3308f991eea 0x41a0b6c7f910de)) (q (w 0x7244d689af0992 0x16842cd88c502da 0x1b2c3678cb50d82 0x1da4215803101e2) (w 0x1ebc10c8256820f 0x26b44d784c90186 0x16842cd816d0392 0x1b2c3678cb50d82)))))) (q (q (q (q (q (w 0x1da4215803101e2 0x240c2b28bb68187 0x3ac3d2416d811e 0x1c03780c90262) (w 0x8e419887f10f46 0xafc26481c30396 0xafc3d687b3183a 0xc7c10c8129134a)) (q (w 0x112c226844902da 0x2d7456586631372 0x26cc4da84c91faa 0x23844aa8921135e) (w 0x1a743b4859b135a 0x32d436082790b42 0xc407886cb0d9e 0x221442f81070856))) (q (q (w 0x33fc02241078186 0x84c16282c3089a 0xabc7478b5d0fd6 0x23a449489e110ea) (w 0x1160e484a50bf6 0x4a63308f751f31 0xc5c084803f008a 0x1b0420b869d0432)) (q (w 0x3c436586cf196a 0xcc399842b0062 0x41c06188850ed2 0x3a3c4018f9e808b) (w 0x2662061c2c110b6 0x3a3c55687f518aa 0x35ac0e48cb5113e 0x1ec481858b0186)))) (q (q (q (w 0x11404782c1075a 0x1b3c65a86c10b36 0x10ac01880f10d96 0x277203dc1070ed2) (w 0xabc0478abd0432 0x1ec5178a331ab2 0x32d4360869d0b36 0xc407886cb0d9e)) (q (w 0x23a03dc1070392 0x289451380450b0a 0x16842cd807b1442 0xc407886c10d96) (w 0xea40434045820e 0x1b2c36786c1011e 0x1da4215803101e2 0x166c2d0804519ce))) (q (q (w 0x86405a85aa80f7 0x339c62e887900f6 0x72402284bf0e1a 0x168434e859b020e) (w 0x3c436586cf196a 0x116019842b0062 0x27344d18fe11029 0x1b0434e89bd1392)) (q (w 0x864022842b0d96 0x1ee01880f10d9e 0xf1478c8cf70875 0x21ac68185f9137a) (w 0x240c2b285b71abe 0x3f844e280870992 0x271c4e489a31396 0x23c49288e512b2))))) (q (q (q (q (w 0x1ccc215804500f6 0x1b2c36086cf196a 0xcc3b4859b01e2 0x1162d080310d3a) (w 0xd0c0318e35036d 0x1eb45558aaf196e 0x32d418f8bf50446 0x5c05340639dfe)) (q (w 0x23c1ae8075066e 0x164454b805900c6 0x16842cd87390a4a 0x1b2c14c86c1008a) (w 0x211c49540598062 0x3f6c5378727118a 0x1d665a8eff1f42 0x316c4eb8c7513b5))) (q (q (w 0x382c172407b857e 0x32dc1e2807b0f5e 0x21bc3fc887b0bf2 0x9dc1a08743118a) (w 0x1a4c7ca80751b96 0x1a742b280591f32 0xa64149829d0eba 0x41411086cb196a)) (q (w 0x1ccc7f686390622 0x16842d387690066 0xc407886c10b62 0x3d642e64059808a) (w 0x339c28184ff1ae2 0x1ea03ac59b097e 0x17e473f886b15b6 0x1c4438a803880f7)))) (q (q (q (w 0x3e6403d83c509fe 0x1684018869d0a4a 0x88418885b1196a 0x1ccc7f680450c72) (w 0x280201cc7690066 0x1ea043c3d502ca 0x18c04780870252 0xc434e80391dfe)) (q (w 0xc442d88cb50b42 0x1ccc7f680450c72 0x272201cc7690066 0x16403a80390b86) (w 0x16c431c8311020a 0x1b2c360829d0532 0xc42d380f10eba 0x1ccc7f680450b42))) (q (q (w 0x3c2019c7690066 0xc401980398d9e 0xce3538ffc8063 0x20dc46487910fed) (w 0x23c6b38a571996 0x179479f4045807e 0x295a031c4dd00b3 0x18c1da40758cea)) (q (w 0x26ec3c583510392 0xfc7f2804513a6 0x14ac0f688090436 0xc44048a570062) (w 0x18e28c89ba808b 0x295c01f807b93a6 0xf1429340878062 0x21bc20a80b70bf2)))))))) (q (q (q (q (q (q (q (w 0x2d62e988c5125e 0x283c52188370cea 0x332c047803f0582 0x114043862913a6) (w 0x30e0188a570062 0x4162d1859f07d1 0xd4433a80b514d9 0xafc52b8a0f1486)) (q (w 0x274c061810513d2 0xfc01880870c52 0x11fc7034087808a 0x26042c581230b9e) (w 0x28e205ac76f0a56 0x15fc2ec85d71eaa 0x359c1a1874b189e 0x19e433b8f77011e))) (q (q (w 0x24544a7876f0cc2 0xc44f482bf1306 0xf0c2cf84628187 0x3cfc3a7840b0912) (w 0x19c460f8f750b0e 0x2fac48e834113fa 0x30c6da88750ffe 0x72450f84151022)) (q (w 0xc450789d31376 0x1dbc77988bd03da 0x40a422080b50a56 0x114043876f0e66) (w 0xfe01f852b03da 0x28e42e985690e4d 0x11652b8a431f82 0x1b14043c5a3001d)))) (q (q (q (w 0xf8c28240b58d8e 0x147c2d18e231f66 0x274a061c4d30a56 0x2a438b410592a6) (w 0x184420580a992ae 0x134c01f841102d6 0x2a2083c52b1b12 0x37ec5bd80670c22)) (q (w 0x134c01f81070766 0x14ac72340a99b12 0x19d4082410789a6 0x15942c58561001a) (w 0x342178e06801b 0xc341b4837b011e 0x184c007813d0a3a 0x18e46b8840d0816))) (q (q (w 0x2dc05483110b46 0x362401f8031020e 0x12f2006c52b0e66 0x38b46b885cf1eb2) (w 0x2a601f852b1c0e 0x41e04a8957030d 0x3b9c6fa86c71dd9 0x162c0838505078a)) (q (w 0x2a42b285890b1a 0xfc01883110c72 0x3c2958d890e66 0x134c00685a30b3e) (w 0x30c71181b08153 0x3428f85a30152 0x36269803f0a56 0x36347cc8105011d))))) (q (q (q (q (w 0x1a7436386d90676 0x2dc31c8df5042a 0x254c52b40a99be2 0x233c149865b1f32) (w 0x7cc11289d3011e 0x13439480a917ee 0x18c52840a9816e 0x76c39a406394ae)) (q (w 0x3b9c00c81d30152 0x3c711869b07c6 0x168c033806502d2 0xc428f81070b3e) (w 0x343b784d30a56 0xfc7168e071c2e 0x30e03189d28153 0x343b781238062))) (q (q (w 0x23c0828a568253 0x8a415d88cb0676 0x18a467281f51f32 0x2d042d18f230252) (w 0x36443e89571bb6 0xecc1f1806700d2 0x38b405b8df10152 0xfc02680311c0e)) (q (w 0x342dc800d0ede 0x2a601889d2801b 0x50a06ccc45138d 0x212445641058eca) (w 0x3644de871d045e 0x274c4c480a9139e 0x3663158b648153 0x2ec2094cdf117d9)))) (q (q (q (w 0x1c5427f41318c56 0x5963b780108287 0x3db20b5c0d70a11 0x2aac51c88c70282) (w 0x3450f8e350ad2 0x283c52b8a4b14a2 0x5b631480c28283 0x2904527869f1491)) (q (w 0x62e0188a42830f 0x29420d5c0311495 0x1a7c50341b18062 0xc47e541b7940a) (w 0x290a0c5c1b10316 0x64406741d39f96 0x1e0c54787bb14ce 0x1e443be8e8d038e))) (q (q (w 0x2314464886f0f82 0x1c9c5e483d307aa 0x33e02082af0baa 0x5b60c5803102d9) (w 0x10fc0edc4a513a5 0x18a44dd8427001a 0x74c2ea86630c4e 0x5b44f48a4b14a2)) (q (w 0x294433181da83db 0x171c4f48a4b0baa 0x26ec0b681ed084e 0x76e52881d30c52) (w 0x1a620f6c8bd0a49 0x76c45e81ed0b8e 0x29440e986290c4e 0x5b6018816d084e)))))) (q (q (q (q (q (w 0x2d1c71580bb0a49 0x14dc3b787330b16 0x76e07e851e8177 0x2022025c04b16bd) (w 0x103449341ed82da 0x1c4458386170c32 0x202418a812283eb 0x504067412382da)) (q (w 0x253c35086a300c6 0x283c52b8983122a 0x26842958eb91376 0x5b40d581ed0246) (w 0x1a7475c804b0362 0x12e0b6818b0a56 0x2bdc44e85b91c59 0x12c6c4800d16be))) (q (q (w 0xc40c5816d0d3a 0xaea025c16d1dba 0x2ec4389830504da 0x39bc21181f70622) (w 0x166c2138a56819f 0x50615f89468247 0x48c21f8a4b13a6 0x62c52b809f1f1e)) (q (w 0x6ae018804b02da 0x6ac4f480cf0d31 0x8147c7809f009a 0x1a740918a57087e) (w 0x12c018818b02da 0x33e0188b22813f 0x33c29b894300c5 0x302403140cf8062)))) (q (q (q (w 0x1ce47ea88c5019e 0x3f5a067c03113d2 0x274a0d5cf6d0ad2 0x292c0c581b1019e) (w 0x1eba067c031013e 0x253c6e18a1f1536 0x75c80641ed922a 0x17842f186190ef6)) (q (w 0x7b47ec88f30ba2 0x201405b8bf114ce 0xd4415f88c5125e 0x260c48a894f1faa) (w 0x274c0188a2d0cca 0x1a8c350809f019e 0x6c40c5804b1496 0x12e018869d02da))) (q (q (w 0x1ce427381ab042d 0x27e5258a510cca 0x8144d080c713a5 0x292c2ea84e70722) (w 0xbe2067c8d11012 0x2d74499844d0892 0x268444087ff018e 0x72445e886b10ea)) (q (w 0x290c4dd865318b2 0x24544a786270c66 0x274c52586631306 0x27a20b6c04b14a2) (w 0xa144d088bd0282 0x17544e9816d141e 0x139c5258a510cc6 0x295c51c85c7019e))))) (q (q (q (q (w 0x27e273809f0246 0x33e07180e114d1 0x23c77885851375 0x1dbc4e980bb0a4a) (w 0x294404f8a1f0a6e 0x3f544e9409f9496 0x27c52b8a4b14a2 0x2ee6188a50813f)) (q (w 0x274a070d00b13d1 0xd441ff4123882a 0x50652b89d31342 0x294461d8f371375) (w 0x48c50781410a56 0x274c04f88c510de 0x16e455d41239496 0x3b4421a8093016e))) (q (q (w 0x344e9852b00c6 0x27c46287f90246 0x48e2ea88f28127 0x250c4f482bf00e2) (w 0x226c02580bb1376 0x274c52b8665118e 0x21ec67d8a430a6e 0x2944525809f118a)) (q (w 0x48a025c093145a 0xafc49780b71fb2 0xd440318ed113d2 0x231429b804b141e) (w 0x292c5288665013e 0x24c51689d314ae 0xffc7f189a08097 0x23144e98a5706a2)))) (q (q (q (w 0x274c031804b013e 0x30ec4dd4071941e 0x12c20a80708127 0x12e4e9809f118a) (w 0x10543b783970a49 0x12c4e9809f118a 0x21bc5258a510126 0x1c64e9809f118a)) (q (w 0x1c45078a790125 0x231443789d30096 0x12e5288a4b013e 0x3a02fc77300bd) (w 0x1c619b837d06f6 0x2d3a004c00902fd 0x10fc6ac40938b8e 0x162c29f894b011e))) (q (q (w 0x26ec02580630ede 0xc44e980311486 0x594025409f80be 0xacc03140bb806a) (w 0x274c02f85410c4e 0x59404f809280bf 0x17c2a080630012 0x274c460862d0096)) (q (w 0x1dcc3b780c28013 0x31d452140098012 0x1a743638cd480bf 0xf14507824b09fa) (w 0x53c11d832680c7 0x1fc41b08d2904a6 0x2a2400381690f9a 0x37c075818f024e))))))) (q (q (q (q (q (q (w 0x2fe40ec81dd0736 0xfc4f48d67145a 0x8344d088bd0a8a 0x203440d83cb0a92) (w 0x2d545558b3714f6 0x72448e87fb0fea 0x23c1a089d3055e 0x295c3b781650ce2)) (q (w 0x13c48a894f00f6 0x18fc0048a0f1376 0x6b201fc6dd0096 0x13e00485450a56) (w 0x35ac03dcc4313d1 0x7242e988cd10d6 0x244dd8fc10d32 0xfc5288a430ee6))) (q (q (w 0x2d644e9817f0b8e 0xfc5288773009e 0x6f420d8c2a809f 0x151c64987e510f2) (w 0x1dcc6b589e906a2 0x283c29b803514ae 0x174c4dd81c90012 0xfc52880fb1486)) (q (w 0x326a049c04f09a6 0x248c0a281df1dce 0x78443a89e90ffe 0x1041e28e1f119a) (w 0x134c04989a10822 0x14dc3b98009141e 0xd452b80fb1486 0xfc528804f0392)))) (q (q (q (w 0x2332049c9bb13a6 0xbf4210409f96a6 0x1fec5aa8aaf0187 0x21e4061412387ea) (w 0x48c17182c30ec2 0x27c1e28fc31472 0x24544a7804106a2 0x72401a8a571306)) (q (w 0x290c51683f50ba6 0x257204fca5101f6 0x27a4615887916aa 0xfd404f89a11ad6) (w 0x274c0e48093145a 0x290c01a8a570ee6 0xfc528804f01f6 0x260048a0f1376))) (q (q (w 0x13fc06b890b0659 0x45a01fc4d70a06 0x21a027c62709a6 0x21e07c830d03fe) (w 0x2d7432386a30471 0x1e7c3f8877f0756 0x1422049c5d50f46 0x2bfc376409f8aca)) (q (w 0x11c43a140c38e36 0x27c5e140fb88e6 0xd245a183a4813f 0x260a08bc08b0112) (w 0x45c091c97b0062 0x49e31f8114822f 0x5063178eb90e6d 0x153444481a3037d))))) (q (q (q (q (w 0x25244868a68828b 0x2cb40938918829f 0x28cc6558a18824f 0xb040a28e3282db) (w 0xd243a08919101e 0x2d5456f4145965a 0x15bc0a2879e8317 0x1d0423a8023022e)) (q (w 0x2cb448c82610692 0x49c14141458316 0x15d40a2854d0006 0x203c5aa82e509d2) (w 0x216c13087a30fe2 0x1d0448c84750be6 0x62c0118b2d0692 0x1d02001c2c1022e))) (q (q (w 0x2d5459683491bda 0x18a427040038006 0x2614048411782fe 0x6c51680630cc2) (w 0x16645688df70b2e 0x14dc004803b1c2e 0x6e7e184d50af6 0xc44536807b117d)) (q (w 0x247c7873514ae 0x83c4f4403b8a6e 0x2418a83111342 0xb141e483d080c7) (w 0x23cc73e85f9057e 0x231444a8b6710de 0xf6c536835110f2 0x24544a7876f14ae)))) (q (q (q (w 0x174c1fa80090412 0x14dc571800880f7 0x10fc1fa80628123 0x3452185d3145a) (w 0x1ccc397862913a6 0x24429b8a0f0012 0x1ec4e941278036 0x290c33a8a2d087e)) (q (w 0x283c0048629001a 0x295c00d809114a2 0x1e2203dc1270ede 0x1f6c07280e1174e) (w 0xf34516843f1df2 0x260c00686750396 0x29441048915129e 0x2014437801b0122))) (q (q (w 0x39b44ae88c71136 0x23143fc8d0b06a2 0x274c18889e9057e 0x1ec39a83151342) (w 0x1dbc52b80090a6e 0x29444e98a6f024e 0x49c3b78a570122 0x287c3b78044801b)) (q (w 0x334a00dc00d02fe 0x2682022c5690cea 0x40a44fe89d3078e 0x6c0228a5702ca) (w 0x171c51c8a510096 0x283c0068a1f02fe 0x2afc11540459486 0x2e3c42181bb15b6)))))) (q (q (q (q (q (w 0x274c2b480631676 0x18bc52b89a1009a 0xfd4022803504e2 0x283c7e08a1f0012) (w 0x171c51c8a430ba6 0x50201ac00d02fe 0x1d2022c0090ee6 0x274c4d0828506ee)) (q (w 0x283c00483150622 0x6c399800d143e 0x14ac0228a510096 0x174c2e38035145a) (w 0x6e0068a4302fe 0xd64e9800d02c5 0x28b2031c76f0e61 0x14ac4f482bf1dd6))) (q (q (w 0x11405289a113a6 0x295c01a8a5104e2 0x347e08a1f00c6 0xd6004801b0c52) (w 0xd0c52b80bb13f9 0xafc5168eaf06a2 0x274c4d0852b13d2 0xd418a8eb90622)) (q (w 0x247e0801b0c52 0x3822006c00d143e 0x174c60b803b078a 0x24bc05b86330a82) (w 0x3c5c4f482bf06a2 0x19d453688c510de 0x29e452b809114a2 0x6e4e98009001a)))) (q (q (q (w 0xbd456987db174d 0x2b407288f306e2 0x290c2f2804f145a 0x2e44028e450036) (w 0x29b449788c5016e 0xafc33a8f371342 0x3c5c528804b13d2 0x82448a894f0122)) (q (w 0x295c4e983510a82 0x6e004800d14f2 0x23141ff8f371341 0x287c08b8a391956) (w 0x29e452b89d306a2 0x342a0801b0012 0xd5433f87a28013 0x1e8a006c7410e7a))) (q (q (w 0x36006856f0ada 0x2a5a00dc5e51e11 0xf7427f403584d2 0x1161a888c28077) (w 0x12e09e83dd0285 0x22c04688990dd5 0x18e0018b1c809f 0x25fa03ac26b05ed)) (q (w 0xd0c4af80451b8a 0x1c7c45c87911186 0x1c440af404592b2 0x2246448d5a80f7) (w 0x19d44bf89830116 0x23402786ed0d3a 0x1e4445a889b0116 0x25da027c71d1172))))) (q (q (q (q (w 0x116091804f008a 0x11400f802f104d 0x13e2b88d54805f 0x22632f84510cb1) (w 0x1f403f80710309 0xe3c14f85dc8117 0xa44599408d9f12 0x329a048c6231746)) (q (w 0x30d471440b98592 0xc44a740bb8e42 0x45e18782d081c3 0x1012091cdef0669) (w 0x14c40794127818e 0x253a079c62b0812 0x2ec4a441418b42 0x50449a84c901c2))) (q (q (w 0x2ee4a7859b1272 0x13fc55b8c4906c1 0x1d944a6858b07da 0x17a46ce40e18a72) (w 0xbfc20488d30a3e 0x2c4c22a41418a62 0x18ac2f286088287 0x197c24f847c828b)) (q (w 0x58e53a89f882bf 0x27e44db8d0313c9 0x5fe35984ee82cb 0x2eda0b2c165147d) (w 0x2f7a0c2c0bb008a 0x114547418b808a 0x6ae022879e831f 0x1e0a02bc04500ad)))) (q (q (q (w 0x11403741ad808a 0x1143d0406f8176 0x2ec3d341b18176 0x1143d541bd808a) (w 0x11453341d98176 0x2ec54441dd8176 0x7b605d877e83bf 0x1e020fdc0bb0ef5)) (q (w 0x2ec00342058176 0x8360228574800f 0x362a107c0bb15a5 0x2ec6e442158176) (w 0x8660228394842f 0x86e02280bb1d15 0x44e05d80450225 0x43605d80450219))) (q (q (w 0xd6a10ec0bb1111 0x2ec46d4221808a 0x2ec77b4223808a 0x2ec0228d68844b) (w 0x11405d8d268453 0x8f602285768477 0x94e02280bb1a7d 0x4b605d80450259)) (q (w 0x3aea12bc0450d05 0x1145354271808a 0x9e605d8b3c84ef 0xa0e05d80451b4d) (w 0x1f5a142c0450999 0x114016428d808a 0x2ec76c402d8176 0x2ec7594291808a))))))))) (q (q (q (q (q (q (q (q (w 0x1147644293808a 0x2ec27c429b8176 0x2ec61f429d808a 0x11461e42b3808a) (w 0x11453142cd8176 0x11402e42d18176 0x2ec022843c80bb 0x82e022820a85ef)) (q (w 0xbe602280bb0799 0xbfe02280bb0e0d 0xce05d80450065 0x62602280bb0311) (w 0x33a182c0450a1d 0x32a067c0bb008a 0x11b2065c0bb008a 0x10a188c0bb008a))) (q (q (w 0x24a021c0bb008a 0x53a049c0450176 0x114006414f808a 0x11605d80b8801b) (w 0xa3205cc1bd0315 0xf5456c85f904c2 0xc560ef818a8177 0xc5e4e284c9138d)) (q (w 0x280a193c8a11445 0x144a196ca2f179a 0x22d455783319c76 0x227a1a5c8ad16b6) (w 0x934675435b82c6 0xdd615f837486ef 0xe0e52a8a771485 0x14121c7c1150e79)))) (q (q (q (w 0x74208dc11f0236 0x574106439186fa 0xb3c1c8800e872b 0x3a607481de8723) (w 0x8de11a8237019d 0x1a320c2c1850641 0x7f403d4385870a 0x242a03dc14709a6)) (q (w 0x197a1cbc7471ee6 0x2d8a1ccc5e50d8a 0xbfa014c37f0052 0xcc211ac2350466) (w 0xbfe3868adb16b6 0xcc60ec87dd03cd 0x28d21d4c0310011 0x8b21d5c3a90e36))) (q (q (w 0x27a115c22b04da 0x3a1405b85fd078a 0x140a04fc35105d2 0x524400422d8e22) (w 0x164c55285831a76 0xc4c5678d2c8293 0x1ac0908361096e 0x135c790818102d2)) (q (w 0x3b4c0c0848709fe 0x162c0b4827500d6 0x75c19541218e92 0xfd434e8b670cb2) (w 0x60638a871118ea 0x9b664586df17ad 0xc52003c00711bd 0xc8213ac0c10192))))) (q (q (q (q (w 0x5840c1432b86d2 0x176c34f821e8307 0x294c5238a4d147e 0xeb61bf88ba843f) (w 0x21020d7c295035d 0xdda1d8c4b100ae 0x8cc18a437783de 0x239a1dac44d0892)) (q (w 0x2a2c19a43c3812a 0xcd66638334878f 0x27141e6c5191359 0xf4e0e4868687a3) (w 0x4ae0cc80f50255 0x99632c82650e05 0x2662179c09905e5 0x345a1efc9cb018e))) (q (q (w 0x1d6a12ec25d0f0a 0xd040b743e987aa 0x39743a180b7025e 0x290450a86d31866) (w 0x2c7442b8b2d145e 0x137458381da825f 0x76e20486231842 0x1cfc0de83530315)) (q (w 0x3cba1f9c6df0922 0xa246d143ff831e 0x2cb4157819507e6 0x1c7445a8b37115e) (w 0x339c2868a10881b 0x6f424b86bd0b42 0xfcc650867d0316 0x226c4578b2d0ad2)))) (q (q (q (w 0x1c744568b5b116a 0x104e2d08a208823 0x284c24b86bd0c76 0x6f4101818a882b) (w 0x22bc5968411082a 0x84a101c28b0e3a 0xeba00fc01f0046 0x168450842138cf6)) (q (w 0x270c2b489c6875f 0x80c0bb83a506a2 0x2cdc00f88b90f22 0x22d444d8213055e) (w 0xd540ab42038e3a 0x6f4143883082af 0x1434288848f021e 0x1af42d08ce71422))) (q (q (w 0x62c6bd88ad16b6 0xaac0c787cf032a 0x5dc1098b37003e 0x80c618873b074a) (w 0x1e4445a889b02ae 0x43e157871d1172 0x6f41438da30961 0x123c7018412850f)) (q (w 0x43c35e8569050e 0x20f41d28177032a 0x62c0c7873b0f9e 0x80c1558d7b1862) (w 0x2cdc00f88ad16b6 0x55c45a889b0426 0xabc38e88b90f22 0x15a461c8412821f)))))) (q (q (q (q (q (w 0x10340ba86bd1386 0x1f3c41e84910962 0xd440c78c311942 0xe7469283a30e76) (w 0x7c1098157021e 0x22e444d8b370f22 0x7e38e82af116a 0xe92087c52903b5)) (q (w 0xe7a0abc39d02ee 0x22b453d83731ce2 0x28d20bbc8b90f22 0x63a0edc3a919e2) (w 0xdc417842038ae2 0x166c4dd428783ca 0x130c71342ab935e 0xc44f443559436))) (q (q (w 0x6342af87c68063 0x143476b830307d6 0x166c23b89db1fa6 0x1c944568b5b0ed6) (w 0x148429a803113ca 0x10461898e72881b 0x30a413e8429019d 0x104e55783f515de)) (q (w 0x1b0c2f28af30859 0x1045fe841313be 0x262c4eb89db08ee 0x2d6c29c85350a42) (w 0x22d44568b37106a 0x279c33a871b115e 0x8242cd89dd11d2 0x10344f1803113ca)))) (q (q (q (w 0x10b40d780888083 0x2262cd86c30bca 0x22bc5a88c591379 0x6be01889e50e3a) (w 0x277c0d786611a9d 0x824020863d0112 0x10629a8031081a 0x174c5b382fd0661)) (q (w 0x2abc5ad842915de 0x22bc45a88ad01c6 0x11dc4ee871d0026 0xc44f280410b36) (w 0x14d44eb83f51316 0x57a020c52113b6 0xb6476b80f1052e 0x26f400189e70eca))) (q (q (w 0x27542f286c30b36 0x2242df83128113 0x277c39288af0d86 0x14e401889e50082) (w 0x1d8c5668bf48083 0x8dc46a80ce8113 0xda44ea85111c1e 0x1a746e9875f0626)) (q (w 0xe7a067c76511d2 0x12b4096819305ae 0xa9c06786e70cce 0x33ec08889df077e) (w 0x226c5578b5b0f22 0x22d445688b9101e 0x27744748721115e 0xc44f2898b0b36))))) (q (q (q (q (w 0xfb433083410eca 0x14e402089e11a9e 0x166c290847713b6 0x12b409640cf93ae) (w 0x23a434e86e71f2e 0x16fc20840e38cca 0x2ef42b7856d01c6 0x22d444d859b13ba)) (q (w 0x1c6c4578b2d1a0a 0x44401889e513ce 0x33c38d88ad16b6 0x277401889e513c6) (w 0x262c4eb804113c2 0x166c29089db0a72 0x33c42de8460819f 0xc0c208818d0712))) (q (q (w 0xc44f286b91666 0x2b844ef89e70ed6 0x275c29089db15b6 0x38e067804113c2) (w 0xda42bc83410309 0xac39c83ed0112 0x208418189d501c6 0x1044f084e7101a)) (q (w 0x166c290847713ba 0x23a40d68863019e 0xc438e89e481c7 0x38c0c2c8ad02bf) (w 0x19cc2ea864481c7 0xd0419541af8466 0x279c1f680890056 0xc0c4ea8233035e)))) (q (q (q (w 0xae0c28881101a 0x6be6a786610f85 0x6bc4f3856d0aa1 0x277422488811042) (w 0x166c23b81850b36 0x4cc2b78554835f 0x279c5388d4e846f 0x208418189d5046e)) (q (w 0x6bc071814d030a 0x1044f089dd0056 0x33c2cd852108ee 0x1c940f5802c8057) (w 0x183444f81a90662 0x1bc44886ad07ea 0xe1c5ad8dd315b6 0x6145ad81110baa))) (q (q (w 0x11dc06786dd0056 0x14e4290898b13b6 0x278401889e513ae 0xae2cd89dd0082) (w 0xaa016c06f06f1 0x354035402b8a6a 0x51c27f850307c2 0x1062d6821e8063)) (q (w 0x30e2037c2d519e9 0x182c51a40cf81da 0x3a5206ac59b0752 0x22b45ad8dd319a2) (w 0x76c1a889c681c7 0x1d8c13941858cea 0x34a410287d28353 0x2fec0d080eb02a6))))))) (q (q (q (q (q (q (w 0x132c664879317e6 0x183c0d48a3113ba 0x29ec47e8a390ee2 0x2fa445c8791115a) (w 0xb041a18b5505ca 0x27c44578003146e 0x353c6128a12835f 0x2fa41df86610be6)) (q (w 0x2d5444d87910eca 0x22bc45a88b9146e 0xea451a871d01aa 0x35651c83430582) (w 0x28cc0d7c1af0e39 0xc7c1d48a3501aa 0x16840d78a2081ab 0x28cc18f83a9146a))) (q (q (w 0x1a8436b41af9472 0x1f2c0d681b10956 0x26c13d87ef0276 0xc8462381a302e6) (w 0x145c5f4880f11fa 0xb940a981af073a 0xe7c16088af16aa 0x28d41d588b90f22)) (q (w 0xcc204dc3430752 0x319c54683fd0342 0x35436782af145e 0x28c40238a2101e2) (w 0x277448487650b42 0xdbc1b5836d1472 0x2abc5f48a370136 0x22bc45a8b550006)))) (q (q (q (w 0x2aa04dc1af0756 0x1d9448483130072 0x2ae2ae81e88073 0x63c3f082f10426) (w 0xa74446889306e6 0x35633a8ef90d5e 0x4ee34a824b01e1 0x1c820b9c37303b9)) (q (w 0x26c4e341a38696 0x29ec5ad82848137 0x27744568a77160a 0x26c4f880390756) (w 0x28d42ed8a2111fa 0x387438e41af8752 0x6bc51b866511f6 0x1b2c5198a2f1462))) (q (q (w 0x3c451086c10d9e 0x28d447e8a390b42 0x28e20d7c69d0752 0x26c4f841b181e2) (w 0x12fc0708ce68137 0x6c41c0809a83b7 0x60c19f409b9472 0xa820c1c2cf00e2)) (q (w 0x33246a2832103ae 0x28e20d8c2c7068a 0x179464d41eb8b42 0x26c0d78d5a840b) (w 0x61451b421f9472 0x2a820c2ca33043e 0x22bc596821f822a 0x27c41d48a350e3a))))) (q (q (q (q (w 0x9cc35f817f146e 0x6143b585a70b4a 0x203c1b581b0846f 0x1e444568a7b115e) (w 0xc0c4f841b19172 0x6bc39181b104e7 0x8dc4ee80f10136 0x6be1d48185146a)) (q (w 0x22b453d8cc904e5 0x26bc51781e10756 0x3c425d886d0122 0x8dc4ee81850ed6) (w 0x2ae40ed89948363 0x26c5998a2f065a 0x8dc4ee81850ed6 0x7ac51081b11406))) (q (q (w 0x26c0d78a368137 0x28d438f88ad16b6 0xd8204dca390752 0xec0184185871a) (w 0xbe43e74031828e 0x5dc0858099032a 0x2d545a8839f05ca 0xafc45c8791115e)) (q (w 0xee4568a7b17ca 0x35c284803f07c5 0x328204cc0670a72 0xabc6cd81c9161a) (w 0x1274368819c835f 0x1ec4c2824d0c7a 0x1a2c2f28a9d028e 0x21945ca407b859e)))) (q (q (q (w 0x5ee0bd8dac833b 0x17ec5eb87850761 0x304188823c8363 0x10c6008b951642) (w 0x2c2c5a8893707aa 0x22d441a88af16aa 0x1c3469a40438e3a 0x22bc5aa81c50192)) (q (w 0x16540a441eb8e3a 0x19cc12f8cf08293 0x9ce0a982e4846f 0x2e5213dc2c503d9) (w 0x1002142c7090bea 0x27417942a18bae 0xb5e2f6882c813b 0xc216cc6a31fd5))) (q (q (w 0x112418a4031954a 0x2452a42f3889a 0x23e04789f88013 0xb0409a87af1f59) (w 0x194403b833c8623 0x1f41c840778bd6 0x17b4037407f80fe 0x1de389807680df)) (q (w 0xc562e98ec5106d 0x8d632282350c85 0x3ada195c59b0135 0x1ae4023432d858e) (w 0x92c1bd81b28663 0xea45958a468367 0x5b400f87d08697 0x1c744578b2d0e82)))))) (q (q (q (q (q (w 0x10cc15b834a803f 0x146a0b6cf991b1a 0x3c0c4e542b7861e 0x22bc44186451366) (w 0x60a1a5ccb50e3a 0x166c7a88e570532 0x1f4040837f059e 0x10438c812e86f3)) (q (w 0x3dac0db8187079a 0x3044035843b02da 0x122c6fa811d061e 0xedc1de83c10a36) (w 0x1c4425f80af028e 0x8fc12382310136 0x17042dc829512b6 0x3e641bc85bf0b8a))) (q (q (w 0x60c14c83030d26 0xea42cd808106fe 0x302c16d801e815f 0x46c54c84c910b6) (w 0xee41e888af0696 0x3044454871d0bce 0x8c404d8119063a 0x3e6414a895b048e)) (q (w 0x2041bf81830606 0x2bc38b8efd0b36 0x7e1d482cf01e2 0x337c6788c391455) (w 0xce45f683410a06 0x37c167801f0206 0x3e641bc85bf0b72 0x3c4057837f0606)))) (q (q (q (w 0x2f644ce401f8752 0x1bc442386bb1436 0x22742f388c50a06 0x16b44e780410e7e) (w 0x1c5c00f8a531452 0x16e42df8f99015e 0x8c41bc82cf0606 0x2041bf8183048e)) (q (w 0x16841d480f10b36 0x2cc0b08016803f 0xa540ff8337067e 0x1f400f830d1796) (w 0xdfc167859b01e2 0xb3c7da8128803f 0x2be3b5817e8083 0x2ce4578bf51aa5))) (q (q (w 0x16bc5ad8bcd10d1 0x46645788ad10b6 0xb1c1768c2913d5 0x2d6c44f8fbb10d2) (w 0x3af44ce411b94f6 0x22b438e81631452 0x46e1d485d30236 0x2cc4407854d0645)) (q (w 0x27bc3908345115e 0x1c342648a291456 0x174c08c411d8752 0x47408d89d502be) (w 0x174c08c8720823b 0xea44f2847713aa 0x4a61fa81a28233 0x2c72097c86914c1))))) (q (q (q (q (w 0x4bc09489eb0b5e 0x27bc03183168253 0x174c09484c91456 0x394c1e540638232) (w 0xe6a094c7ed03be 0x1f340c5819504aa 0xc8419181330252 0x206c435881117fe)) (q (w 0x7940f180ed01d6 0xcb442d889f0f5e 0x13241a285d316d6 0x28a450589f914a6) (w 0x464031890d02c6 0x166c04d811d0212 0x18e2d0863f0752 0x18c402485431cf5))) (q (q (w 0x1324059871c8233 0x16944ba859b0136 0x21b407840b3815e 0x21a453f89ad023b) (w 0x12ec2d080b313b6 0x16944ba860f00c6 0x2ce057876b06d2 0x200c5fd81191339)) (q (w 0x13242e9885b02ca 0x27940b18a2913f2 0x183c03184bb0166 0x26c30185a512ea) (w 0x1dac2d080af0b36 0x11f2031c3a906d2 0xa5c25a82510776 0x17940c680f112c6)))) (q (q (q (w 0x176414140b38b36 0x2d6c42d81198bae 0x22b403986810cfe 0xd143918cf1115e) (w 0x28fc520890106d2 0x13244f989df058e 0x2bc19980b31446 0x26c03186b30b42)) (q (w 0x18e18183a90b36 0x2242039c76b0c1d 0x1dac3af40af801a 0x18e359807300c6) (w 0x1c5a039c5d70451 0x35cc4dc407780ee 0x2ce1d48a5313f6 0x18d2094c3a90c79))) (q (q (w 0xea451f412f8752 0x57e1d4899c8267 0x286a0b2c3a9139d 0xea4514416d8752) (w 0x60e1d48a0a82ff 0x29320c3c3a914a5 0xea44f2418d8752 0x6de1d4831a8347)) (q (w 0x24320ffc3a9148d 0xea44db42298752 0x91e1d4831c847f 0x3d9a128c3a912c9) (w 0xea47a442558752 0xa561d485ac8507 0x185216dc3a91b55 0xea466f42ed8752)))))))) (q (q (q (q (q (w 0xc6e1d48ce8862f 0x36e2092c3a90249 0xea40a7431d8752 0x58e1d48162829f) (w 0xe0a196c3a906b5 0xea403d43378752 0xce61d4835480f7 0xd1607c830f0611)) (q (w 0x1c4c09e83bb0cbd 0x34041a28297053e 0x2c1c2968f2d03e6 0x337208bc0f9022e) (w 0xb4c098822b0576 0x350c7a1413183ee 0x1bdc1858713027a 0x408c7de41f383ee))) (q (q (w 0xb4c31586f70262 0x12431581308457 0x7ce07c81f28263 0x4ac0fb80490455) (w 0x492095c0490a86 0x17a43b6412580c6 0x11e3b280468457 0x8a20a4c2d50291)) (q (w 0xc3c0f942978f62 0xa7e2f2832e83e7 0x50a038c2cf00e1 0xc0c01c41438bca) (w 0xaee16a83768073 0xa6a146c0230519 0x8413a429b804a 0x76e2cd81da84eb)))) (q (q (q (w 0x61a169cf930011 0x163c76942d59152 0xcbe3b8888e8617 0xa2079c0f30281) (w 0x3efc0044029859e 0xace01282b28283 0xbe21a2c76b0871 0x4841f642f99afa)) (q (w 0x146028820a8243 0x26a105c4d50135 0x1e404d434b89b6 0xd5622b809a80f3) (w 0x26a1adc45d0135 0x15fc04d437788b6 0xe062c0809a86f3 0x26a1c1c5970135))) (q (q (w 0x167404d43898b32 0x4fe09f809a8723 0x119204dc5630135 0x152c22f439b8a96) (w 0x52e2a5814a8753 0x5200bc54b002d 0x152c2d940158a96 0x3ce6df80f28757)) (q (w 0xd121dfc4c31d49 0x1c2c12443458352 0xbfe38582fe8493 0x402090c1211a9d) (w 0x14c028410189a6 0x14e384811880a3 0x46629c820b065d 0xf060cd8a710e95))))) (q (q (q (q (w 0xf36374846f0dd5 0x2daa1e8c2c11fed 0x68c047831d0992 0x332c7d343d582fe) (w 0x1006264822e87fb 0x10362ed86a915f9 0x10462ed8edb0d55 0x5944e88ccb1a81)) (q (w 0x6a45fa44139396 0x48e3b18122882b 0xb2c04e80e70145 0x8e409a836f09a2) (w 0x1fb40de81df03ce 0x73422687d50fb2 0x2d7456585f11862 0x226c13e8a7b00a2))) (q (q (w 0x22b40d08b511106 0x29dc54c88af116a 0x27346058fe10e3a 0x5944e48f7d11ca) (w 0xc7c20a40a39396 0x8e418189be8473 0x272c1958e270146 0x5944e4871d115e)) (q (w 0x8cc3f982b08473 0x78c190839d043a 0x10441b58fc71992 0x48c4df8341137a) (w 0x270c4e28ba11526 0x8e438684c30992 0x203c5578a7b0f22 0x22bc45a88ad1172)))) (q (q (q (w 0x5944e488e50e3a 0x28c3b186dd1396 0xc0c20941238656 0x28e19580a30246) (w 0x390c1ec80050519 0x8ba002c1ab1052 0x2a6419581a51e1a 0x27344e886751efa)) (q (w 0x48e0b280a300c6 0x29840508013045d 0xf24091821d03be 0xd4c0c581ab000a) (w 0x2abc2fc873f104a 0x15bc5a88b2d1136 0x22bc45a85690ada 0xcac38e8b791532))) (q (q (w 0x5944e48f7d11ca 0x18c4e689d10cea 0x4405140138146 0xcaa050c0130eca) (w 0x2845fa885b0802 0x22bc0098f7d1212 0x4e05181650e3a 0x28636187651ec9)) (q (w 0x32842fc841d0009 0x84c2b4856f01c6 0x23944e88b790cea 0x226c4578b2d16a2) (w 0x13240b2871b116a 0xb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18791727109),(1,229256563482677),(2,41872974022173816607526275330271911945),(3,252559716987521837669936152580),(4,2080888),(5,1062978720179380399),(6,14943574136288721600516),(7,13825851550),(8,140754468823227),(9,17114644532),(10,734173611150237787),(11,878288799226093659),(13,1085496718316462281),(14,3136315827835799674905),(15,1148556459149582519),(19,117112149319766),(20,77076917053675704140742808),(21,1148537216286769206),(22,2877975834164675854366),(23,23576857594774246886965257),(24,9335025395928023793826),(25,1765473183786131486),(26,139103053521067),(27,1711436585058869325),(28,140204712616119),(29,7646735834365729453010208816332804),(30,1085478024403820697),(31,626468692387845065625761702041),(32,9298014799895433887893),(33,2515318406497789395488630710173700),(34,1787965339641208836),(35,140204713033911),(37,8117540287063193477299),(38,13423018121),(39,1531292598487629901),(40,111234309995293603218694183),(41,846780910995311342739739869188),(43,1842014031989407748),(44,71032915271017248933298363),(45,1153060609002922204),(46,1747458785141817348),(47,13209012797532610945097),(48,169328347734036),(49,17114734827),(53,13691617436),(55,1058448727910678691),(56,927844889882189994),(57,245139633645072363017155600388),(58,71636972352453842398699675),(59,586854610761651900270440104093),(60,14161297498),(61,5132043911975644857291557976891575),(63,8633918500242575319194),(65,13134626769917887266893),(66,1387141674270367764),(67,69823399110542519071817881),(68,9408979020803042885683),(69,9371792768990681841823),(70,5152313940969350606445128260706462),(71,12483231802),(72,77380661380308376802107567),(73,4036588706510639401915147547395314026906009604),(74,107212853936277),(75,13020446739),(76,626468692387831547679516893337),(77,990907380299677786),(78,1396149973036474387),(79,940942035619001954950856482852),(80,140204713009383),(82,1144046812006899881),(83,13020651699),(84,12215058484),(85,107605245117662175701565479),(86,11438125357665233338430),(87,14021178385808088203268),(88,9408879933363896836265),(89,1135009371954053173),(90,131407411994839),(92,23576857594774246886965252),(93,59152633699042693170467129635004186628),(95,66527702081604),(97,544997684567212080),(98,4612231000717047078937),(101,15385147557460670873604),(102,10182981046451145187346),(103,544983389372342303),(104,873787398689071253),(105,959373384130699413),(106,2256099855299016151527420887043510655571757980124482600964),(108,8781690634857973473449),(109,1603410121479520324),(110,1711436585126027349),(112,1148557007496298649),(113,113945723119710774787457103),(116,117571245988247781886844932),(119,10256777031044749778962),(120,2089134),(121,72846340961481334525075609),(123,70126220906306276246757526),(125,1711436583045472316),(126,968380584794800279),(128,626462949805720937454579925144),(129,64684541936387270565503131),(130,140204712976571),(131,7969961822624532332693),(134,2804202359321729925138),(135,1085494518219350199),(136,1540281106178498585),(137,3136257270044453732370),(138,15704498285),(139,1058464122214359193),(140,1139543211171323994),(141,4340930887418937534361532038103095),(142,9445881516149381341353),(144,77078356025829088472670357),(146,132506923622569),(147,13134464626585258762265),(148,131957033337000),(149,8523301086746266378393),(150,34155032438489284604035076),(151,131957033582792),(152,72544072477964496748748953),(153,15436021862),(157,77077802709081865632309426),(158,13020618931),(159,102814874558554),(160,9372026982013318381768),(161,8818602140153620512926),(162,1058472919515340958),(163,14295916706),(164,1139532216055324835),(165,878304192523100251),(167,36270652577777240387076114),(170,175926021586973),(171,175925887369247),(172,68727597785124),(175,10201530392),(177,102266796179507),(178,983092),(181,8117540287062857719961),(182,14228062292),(185,1765453939111026734),(187,1697890048558907423),(189,1540278907021287455),(190,1144045709810909342),(191,14362280022),(192,7261984122447446396588967345184841),(193,13422755912),(194,8855504637147817132204),(195,16912449656),(196,6896247072506069346547671505321988),(197,1747438439814627332),(198,16107110512),(199,1769956437951479812),(202,1297054836638056472),(203,9445818464107142906061),(206,881449881593178787760650494003),(209,12214796342),(211,1148557008905388090),(212,140204713058487),(213,1783467236833591300),(214,1805985234970443780),(215,911231474232967042094778982441),(216,484615261805990667741504324258799961735172),(217,72846562340409222574235817),(218,66528037658660),(219,12416630936),(222,213860246470686),(223,11585118260682169860122),(224,1058448729051619482),(226,1387155418031472669),(230,10773132750418941878306),(231,76171182144862937689981130),(232,70729171052474814881349786),(233,1144042963648520303),(234,11544101029),(236,217708537167902),(237,1148557007562940499),(238,215509513912350),(239,1751936541212688388),(243,10846928735012546469922),(244,10847144907794660253730),(245,544982289055391773),(246,1787965338231652356),(249,1040449723704877209),(250,8781695141207319666846),(253,1769950939722170372),(255,15704457322),(256,1612350795918270511),(257,118781573882037241345441796),(258,1058472920119468215),(259,574473698252265855907775398024),(261,14295916634),(262,28110846098317549125206020),(263,216060678782980),(265,13577366650332300025897),(266,1751946989861617668),(267,1769961388371099652),(268,255041944849009797557095907332),(269,14352963048115160891414),(270,1787979085415464964),(271,208922913775675),(272,307032101584111000490510352388),(273,4103821730130007090783872064666157002707419164),(274,213861655527428),(275,3615953696699328118806),(276,983045),(277,1040449724912836771),(278,1022438076189417620),(279,17113464884),(282,60149798141751235799932432834730622980),(283,563016481055809573),(285,107598382906339412232339474),(286,37480131907816965250711556),(287,11275272232),(288,138554169589859),(290,9335124487216131694765),(291,12416516248),(292,11363640256901188984885),(296,824250549083619368),(297,382843905034723349),(298,131957099364404),(299,307042983687591149205452980228),(300,1085496718383702182),(301,12027664488512367419461),(302,1441218408124760109),(306,5192893617573557370566395716550824),(307,1071985919098699949),(310,881512444057863269419273756742),(312,6287802019077125185725624316477444),(313,11363464594523139874845),(314,25692477869176789232009237),(315,59489890163016414495491372106742177796),(316,61151384105179070044943191091162890268),(317,14647012061241271402500),(319,579412764798986396391261356186),(320,1333126515751460900),(321,14020660535082456924280),(322,544989986441961492),(323,1396172513025081391),(327,837769594370015314),(328,15385147566256697024516),(329,841824919413230137012828405778),(330,8389591101),(331,12214247429),(333,3136257265096450080786),(334,4095654622004349616158),(335,1058473471284469929),(336,12027736557652217020487),(337,9445881516150992011433),(338,1711436583984865309),(340,162730741145638),(341,11275026472),(342,1657386792662163501),(345,11363577193310118510612),(346,1139543212715319484),(347,950361238483050647),(348,97318457409704),(349,8670811988390464225443),(358,126034317106939383767007236),(360,126034501655466357584994332),(361,139654084771908),(362,1134999473396482146),(363,1071986469458370723),(364,1657386792527945775),(365,15533122346360974778418),(374,138554169557101),(377,264946674236677399775751061508),(379,299615645683275229366602375172),(380,118790096345335697382801426),(381,544989436484968501),(382,1612345298024710191),(383,15237474523479162675251),(384,1715940183612497940),(385,17114734779),(386,960749069052707266935260413956),(389,1153060607324954784),(392,242663753787876050948525039647),(393,140754603065531),(394,4612194981815633010738),(395,1135035763185582140),(396,1711436583582212125),(397,116561655300165),(398,15704457315),(402,103373340571621238872670229),(403,93700237486280254487199846),(405,2089050),(406,15237848374478392541266),(407,1139543211373142226),(408,1153061708514517175),(409,113812272791734),(410,1153061708514386107),(411,139653412667430),(412,126038338654803130382508082),(418,9408979020804250878121),(421,14430134362),(426,129206375243866),(429,129206240960602),(433,544982289659494429),(434,14228742341),(435,14020088505349865627685),(442,819747494715351077),(443,129206509461594),(444,16980353114),(448,14832345178),(449,1761370),(450,140201558532279),(451,2089007),(452,1695834),(453,1071985367463542883),(454,131957302050973),(455,208922913775708),(456,1302618),(458,28110846098317550266187780),(459,636377653495591242205761257625),(460,1058472919918264490),(461,1053955576127045723),(464,140204713017564),(468,927853687049044059),(469,1144031966921998427),(470,9408911463508352622755),(471,140201960325204),(472,24483625881584896529629188),(474,2170443155347414701820859834843140),(479,12544920987185862844436),(480,9445872508950931579033),(481,8744657519176167129237),(483,140203236450487),(485,195717969240100),(486,1657386792661917744),(488,3615931166605825187860),(489,11363577185613537157145),(490,579420622779915867842576629798),(493,126035128889809657284673589),(495,1053925882802642965),(497,112163609419970),(498,4612172461069388251196),(499,116561924366530),(500,544994935721074761),(502,140204712829116),(505,63140865380791959980438915659935744004),(510,1711499815501119613),(511,22971214034791723016847364),(514,13134464626585258762260),(518,1612347497383583817),(519,963883583378350274),(524,229253879078947),(546,11363757365882650009629),(547,12765561280206010441805),(551,7018530795329298214214326133735450),(564,132507192058014),(573,140754468577483),(588,563016479579480093),(590,1040445327000658083),(600,1513254010252525640),(601,1513271052884099148),(602,1148547113099509926),(608,139104396075221),(610,544994384891535410),(620,1148547663124029642),(622,1044962121640239299),(625,1878057675569782834),(626,9408924972110828609702),(629,1878047779428147236),(638,1071985917353828522),(640,571993285255309899204398399638),(651,11807303349947760787501),(652,68727060471849),(657,990910129817329860),(662,968389381894627481),(665,1153060608600088764),(669,3615931166605556752425),(671,1153060608600088763),(684,1058449279075770522),(685,68727597662261),(686,195720317820963),(687,1153061706232447158),(691,1139541013624758459),(702,140754603008190),(724,623994324130717185556929380549),(742,633902377990543199417793052832),(751,17047175219),(760,13355929156956256428111),(797,66526292648006),(805,102262970982508),(820,229262335164466),(824,140754468823228),(836,8892402629447102455981),(842,71939757254703061325463722),(858,132507192090782),(868,140203773485214),(872,927846539149631651),(877,208915598762037),(882,544968543952085028),(896,140754603065503),(903,237501088940082),(915,563012082405703748),(954,1603350193397997645),(955,195720250826797),(956,68727597834285),(962,175926021562405),(966,195719647174733),(968,3547457),(973,1540278907021221919),(974,102767992790143508155433028),(982,233103042428978),(983,231453774987314),(985,235302065684530),(987,1603421121428668484),(988,3219733),(990,3186967),(994,855785096552456355),(996,3186971),(1004,3186983),(1011,68726724927529),(1014,3186987),(1020,3449141),(1024,846779545894019226),(1026,3449143),(1027,26297272802366881110859795),(1030,3383611),(1031,3416379),(1033,3547451),(1035,68727597834293),(1040,3383643),(1041,3514715),(1042,13578415989046484197455),(1045,3187015),(1047,3252551),(1050,3481929),(1051,208915598811195),(1058,544986138151632969),(1059,3449173),(1067,3416411),(1069,229254751731762),(1070,37782916801080430097506354),(1074,13134523170631635591189),(1075,1139527817807208596),(1079,3449189),(1086,16913113277),(1089,3416427),(1091,3481963),(1093,3187055),(1099,139104396083413),(1101,3481969),(1103,227055728476210),(1107,3136275285543548690457),(1112,544989436686442532),(1113,1085496718316200105),(1117,1071985916682657955),(1125,16107577515),(1126,195719982514212),(1131,4612194975768654815305),(1134,102761830983068566870712357),(1137,66528037658692),(1139,130305551278274),(1141,8781690621113876734121),(1147,9445872497405590020283),(1153,9445872508402115772602),(1155,140754603040951),(1156,140204713009335),(1157,139104127639708),(1159,8781708649255677542556),(1161,1477241706377764937),(1163,130305752391836),(1165,11806425146921314607145),(1166,169328750534697),(1175,4612172440176049930260),(1179,1603450799718309933),(1186,8523301090044801261718),(1190,140204712829101),(1195,89620667891861),(1197,1148520721666203814),(1201,113262516822174),(1210,140201558532283),(1214,1148521271623344298),(1216,139102651064468),(1218,1062978718233223331),(1325,7969961829224420925593),(1328,66527030820914),(1334,208915598770229),(1335,208915598811189),(1336,139104396091548),(1341,3383607),(1344,195720251088973),(1345,4807475834065779903630703364325524),(1352,1261037034668236822),(1354,132507057873052),(1355,16980353196),(1356,66527702040612),(1358,129208120131762),(1360,208915598770235),(1362,139103053717676),(1367,3481959),(1368,2941239),(1370,1144016568054095892),(1376,7010605019008228155546),(1377,1139529467276443796),(1387,195720318345252),(1388,1603335349118509092),(1395,2531449),(1397,138549740404773),(1398,1540287703248683087),(1399,1540287703517159503),(1402,1080963973643755579),(1408,1441185969578876976),(1409,66527030706212),(1411,14430134434),(1413,3416405),(1421,36573142359167619555549221),(1422,3407993),(1430,3416445),(1435,3481897),(1437,12544177830023884349465),(1439,1603350194404778020),(1442,66524614721568),(1443,1153060607123562683),(1444,8117540287063797637321),(1446,3514649),(1448,3416421),(1450,3416373),(1453,3383639),(1460,196819964190790),(1461,3615931167705336832038),(1462,4612095892726682656793),(1464,14020660535082455892020),(1465,1531292598890307604),(1466,66527366266918),(1467,574464934093543529900582158500),(1468,68727597834332),(1473,23892639749),(1478,186931338715141),(1482,544982289659494420),(1484,93096659740909767536058418),(1486,13135613054937746448420),(1498,486442639785631785),(1501,68727597793372),(1505,208915598639157),(1511,68727597793333),(1515,1603340847549161545),(1520,8523251546600273944726),(1521,71939757254711858424995998),(1522,1396149973036736534),(1524,169328750534692),(1527,1387141124380139545),(1529,1441184320042999840),(1530,12483739699),(1533,1396163717200535577),(1536,4464494916890578559001),(1538,486442641329111076),(1539,1860040527677186101),(1545,118209178296482),(1546,544968543817728020),(1547,195720318345284),(1548,846779546229661850),(1553,1071983718196240547),(1554,544989436820758578),(1555,1531274456680013844),(1558,1531274456680013892),(1560,1657386792662171689),(1563,9408897926320587399322),(1564,66526292647958),(1565,1603343596931948585),(1568,1387141674136051732),(1572,9445872493556225515707),(1574,4464526443738177118233),(1578,11363577184513824161817),(1586,1387141674270367780),(1591,131949784834100),(1596,188029843726418),(1598,188022327386179),(1599,13135613063733839470612),(1601,102265856147493),(1605,1477227412391010374),(1608,8523251547150365376687),(1610,1657393389933281360),(1611,4612100382582012002324),(1613,124258908332215),(1616,1657386792527724585),(1617,1603343596327903268),(1620,1387141674538803236),(1622,1139543212782231701),(1623,195720318378052),(1624,3984960623671788322857),(1626,15705358435),(1636,170428262178854),(1637,12483272765),(1639,13758865594),(1648,196819964190758),(1649,8892402629447102603466),(1655,13909408043660213051440),(1656,68727597793340),(1662,1139539913106489500),(1667,188022595969094),(1670,1071985919434211494),(1672,1396176911071592495),(1679,4464553466435654311989),(1684,1297054836503805975),(1687,1396149973036736550),(1688,8892402627248079315142),(1689,544994384287326263),(1690,544982289659535380),(1691,1878059873988993079),(1692,8818561578617231671459),(1693,139101912670395),(1709,140204713033918),(1710,1080992561818869812),(1713,1387168615258095669),(1715,139650460467263),(1719,1387248334481612853),(1723,1441214007326769193),(1725,1657386792661942313),(1726,23891640325),(1737,1531273906789957709),(1739,15705137349),(1741,1603340845535633449),(1743,544968544220520489),(1748,1387155418434150429),(1752,128657222557782),(1754,1603340846676647972),(1755,544989437089194034),(1761,14363033683),(1762,16980517051),(1767,12101446958458664722457),(1768,15704285236),(1769,1540292101295194191),(1775,4464593998832300646453),(1776,13134523184377678299157),(1780,208915598319661),(1784,10403119253),(1786,8781690634857772146863),(1792,8117526774615245340820),(1794,12545227169837714227229),(1799,188022327418947),(1801,8117526774614708150424),(1803,13624737989),(1804,544997684701659177),(1810,114852565035841494197010436),(1816,2367765),(1820,196269402898482),(1823,117661368910023),(1829,8707921672961711890595),(1830,1441214007326769199),(1831,187473309876274),(1832,563009331009085466),(1833,1342130966160039973),(1834,544968543817842708),(1836,139104395952316),(1837,85772108750997),(1839,990910679573217349),(1840,1135017065582338117),(1841,12684927138),(1846,1387141674135920659),(1850,27808430166957159992410132),(1851,1153060608667254845),(1852,229253677752355),(1854,231452701007907),(1855,486442641329258546),(1856,544989436485001269),(1857,9445723876418527658136),(1858,1387163115082653732),(1860,1896074820777844772),(1864,1135024768069632083),(1866,544997684701659216),(1869,139649251450917),(1871,8744603470484557111450),(1876,9445818454210262933664),(1877,13135468926553383272468),(1886,29621892683356498238521369),(1887,1878054926387961875),(1901,175925887361063),(1907,124808261599429),(1911,1333127614860410916),(1916,111232612894837719207133231),(1920,1387141674136035363),(1921,544994935116832809),(1922,544994385696800818),(1923,66527634800690),(1926,544989437089210418),(1928,169328347856941),(1933,141301540077764),(1939,1878046129221156901),(1941,544967994062028820),(1942,1761454),(1946,14021128846211247677481),(1948,12544930002089819013140),(1961,860287595661549730),(1963,544758000333977082968624504882),(1975,1139540462862434491),(1978,140754468831419),(1980,106663500800151),(1984,4464553468634677567541),(1986,1878103311409496146),(1989,12544200348022960726045),(1990,1414162722144378906),(1992,12483518613),(1993,1144046262451904580),(1996,138554573144173),(2001,1751958532250755109),(2004,139654890078317),(2010,7010587004609114611861),(2011,128655343509562),(2016,139652205445189),(2030,1657386792662163497),(2032,131957099700276),(2035,4612194979066853892146),(2042,1715930288813129778),(2047,108210667280679874568093743),(2048,107214867447987),(2055,139649251942449),(2056,1080992565644075062),(2057,76473265944734366996922555),(2059,968387181864665239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2314103 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2844e58c7d11c5 0x4c19585d7000a 0x59438d88ad16b6 0x11c1898bf48147) (w 0x1434e81238eca 0x272c6e88fdd1e0e 0x59438d88b51136 0x26f2119c32b0992)) (q (w 0x43406a8097075a 0x1c2c2b786e901c6 0x2de433a82130c96 0x1b0c05089d1000a) (w 0x84405182330c7e 0x239415782a91dde 0x22bc5a880130c06 0x29ec45a8b371136))) (q (q (w 0x13240b2871b115a 0x5e422740058656 0x325471285111c1e 0x20e41c386af03ba) (w 0x38c4488057031e 0x19d4006856d0ade 0x2844e88b790ef2 0x4c30188e50c7e)) (q (w 0x226c4578857165a 0x1c6c4568b5b116a 0x25e19584c902ca 0x6f42888c7d01d1) (w 0x356a051c4c90faa 0xab44e883690d3a 0x28c0e682370f0a 0x3c1c07182d9034a)))) (q (q (q (w 0x272c7f088e3036a 0x226c36e88e5012e 0x1e444568b5b116a 0x13240b2871b1172) (w 0x2844e840978656 0x17ec6e887790147 0x2d440098679038e 0x3a60b2871b115e)) (q (w 0x28435780af13a1 0x180c472832b0c7e 0xb2c4de40af8026 0x20dc2b7801f0126) (w 0x239439c8b7907fa 0x220c59681650dba 0x2742049c32b1396 0x3c1c23580930246))) (q (q (w 0xa2405789cb01b6 0x38c650855d0d3a 0x22bc5968b511862 0x59438d88b51136) (w 0x3a4104832b0992 0x19d40514093812e 0x28e36e80131fc2 0x24e0518093045d)) (q (w 0x16844e28005012d 0x76c7c240058126 0xa7c07840938152 0x16840d480928147) (w 0x22bc596821f13a2 0x18c0b28dd10e3a 0x2734049c303137e 0xef430f4005800a))))) (q (q (q (q (w 0x25c4e640af8e2e 0x102c4e282090126 0x3c204bc0050026 0x179c04b80b18162) (w 0x1c7204bc013000a 0xabc0b289d119de 0x3f8470c40db9346 0x2734009869d0d86)) (q (w 0x25c4d181650126 0x3d4c80080ae81d3 0x1d9402383130afa 0x4c00285e70032) (w 0x86a057c0e9012e 0x26f44e2804501da 0x7c2d081ab0316 0x3284665835307e6))) (q (q (w 0x1a8c2b6856f16e2 0x36c6ae8bbb0d42 0xe9c472832b1396 0x22bc59689d1000a) (w 0x22b453d88b51136 0x5944d180af0e3a 0x36e04b8093139a 0x12440d5804501a9)) (q (w 0x32842b6856f06a6 0x23941958bbb0e7e 0x141d380130c06 0x22bc5968b5113a2) (w 0x22b453d88b51136 0x27340b289a30e3a 0x36c31f80af0126 0x31ba022c097137a)))) (q (q (q (w 0x35605789d10126 0xabc06a80450dd1 0x268c38e88b51136 0x25c04989cd02ca) (w 0x3c4125897c808b 0x2a8439f89bf0682 0x1c744578b2d13a2 0x11405780db02ca)) (q (w 0x11646fa800e8127 0x24c33084d90776 0x3a406d80450b4e 0x1600980050bce) (w 0x632022c7650af9 0x6aa049c1ff0cc6 0x14f45a44097843a 0x59404281a2815f))) (q (q (w 0x17a42f380d2810b 0x36e7c8809a81ab 0x13ca074c62301e5 0x1840c585f7042a) (w 0x3b606381c518aa 0xafc047801f0345 0xbb444b809281e7 0xfd4113410d8cc2)) (q (w 0xc7429d41238bb6 0x130c04783430346 0x4340b2823f02da 0x6941a28008834b) (w 0x181c1fc81bc834b 0x190433682750316 0x78c632832104c2 0x1fd4064881103ca)))))) (q (q (q (q (q (w 0xf443d78b6b10f2 0x176c19c832d0622 0x8a426181a50266 0x58c086816d03fe) (w 0x5941a181a306d6 0xde43a5410d811e 0xbb43308771021a 0x37140c3410d8126)) (q (w 0x436049810d022a 0x43417681a90011 0x9bc31882b8821b 0x58e25d87030dfa) (w 0x6966489017060d 0x2942049c10d0125 0x7c4fd410d83a6 0x4fc04d41b593ce))) (q (q (w 0x7361bb8656838f 0x1e4068835b0135 0x34609f855902de 0x6f40a780bd0315) (w 0xd5403540bd8452 0x1b140e6414f8cae 0xe4400741cd8bca 0xd6c2f5865683b7)) (q (w 0x8462b4885c83cb 0x84e04d89170675 0x8a432183b50c89 0x1d4a10fc63f0126) (w 0x1ac552850302d2 0xb7c44f42278d2e 0x1406082251606 0x130c5ca83630316)))) (q (q (q (w 0x19e433b89050656 0x5ca117c71b115a 0x274066417386e2 0x8ce2df8502819b) (w 0x11e478d42378416 0x82c11b8df10136 0x64e0c9812c846f 0x6ec4dd82bb13d1)) (q (w 0xba462085df057e 0x2dda11cc0091caa 0x18ac0dc861b1196 0x26ec2e98a4303e2) (w 0x2fa448e885b0376 0xf8469d89fd0bbe 0xd0411c80b70a12 0x51c38a84bf0e22))) (q (q (w 0x193430c423996aa 0x26ec0f8862b0372 0x18046cd8a430376 0x8e43a98661182e) (w 0x292c38e88af16a2 0x51c38a87110012 0x7c636e85350b16 0x29c40868c791845)) (q (w 0x191c34e82f3029a 0x5243a986610c8a 0x2401384bf122a 0x82c31f8147033e) (w 0x29b452b410d8baa 0xadc186419f9f52 0x8c408683290f8a 0x1ddc38a87110372))))) (q (q (q (q (w 0x2942086c14703de 0x198c0dcc74b0ee2 0x4340dd85fb0cc2 0xafc4f482c50baa) (w 0x4362ef81470292 0x3c0c61d86610371 0x67c0a4810d1376 0x220c596863f028e)) (q (w 0x177c5a888ad16b6 0x12fc38e88af10b6 0x239a086c5d50012 0x2fc5214149876e) (w 0x239c1d981008373 0x1422080c4ff0ea6 0xf147c941498292 0x2004045801484c3))) (q (q (w 0x98429142438486 0x9be6cb809a84c3 0x28b213ec49d0731 0x26844f489fd17f6) (w 0xab657a89f6851b 0x283c51683f11a0d 0xac639288ad16b6 0xe741cf81910325)) (q (w 0x292c16384c48327 0xade4f489fd145a 0x1c744568a7b0159 0x84c6f882328573) (w 0xe3410582b906d2 0x162c3a78753051a 0x1c744568a7b0706 0x3124709809a8427)))) (q (q (q (w 0x162c69d823708f6 0xaee14682378416 0x1c744568a7b0426 0x385c78d42138706) (w 0x71e10581c70597 0x162c3a78cfd051a 0xe0c38f88ad14f6 0x22b453d82bb0426)) (q (w 0x3c32109c3830e3e 0x27a451685d5057e 0xf0a15dc9d31496 0x404465742df871a) (w 0xd0472a82bf13c2 0xb7c1e282550ea6 0x260429080b709fe 0x22bc5a882bb09a6))) (q (q (w 0x956109858b0e3a 0x3a5216fcf2b13f9 0x88c14e82ed895e 0x9dc08882b106e2) (w 0x28b405681af126e 0x26845078a5113d2 0x22bc5aa8b5113a6 0x22d45578b371136)) (q (w 0x44568b5b14f6 0x198438f88b7169a 0x162c67e8753029a 0x6be12a863f0426) (w 0x6f454884670315 0xac407283711a76 0xa3405689370222 0x268452889e9145a))))))) (q (q (q (q (q (q (w 0x2d4410981af13a6 0x2d6c53d88af16aa 0x22dc5a68001115a 0x134c08040ad8e3e) (w 0x39541ba82e88203 0x16409782070152 0x255c1f18e63199e 0x4041a08169012a)) (q (w 0x6dc38e88af16aa 0x134c27f80b7009a 0x95405689810a42 0xae2026c0090b16) (w 0x148419740599ace 0x16400440a989a6 0x1360268dc50152 0x13fc5618df104dd))) (q (q (w 0x14d415d858b0416 0x1940184059809a 0xc2056ccfd0ab2 0x2b40b4835d12ae) (w 0xf140f840ad9be2 0x2b428181018a12 0x29ec4e98a51051a 0x14d42c5871d115a)) (q (w 0x16602c863f009a 0x29c1138e9f0ea5 0xb7c4e9412f9a76 0x2dc13080ad17ea) (w 0x14d42c580591302 0x396202cc009009a 0x12ec74185cf02ce 0x14d402c8771035f)))) (q (q (q (w 0x397a026c58b009a 0x274c52582d3021a 0x13429c858b00b3 0x81e4c280d2836f) (w 0x8b40a38e171c95 0x395405b85030a12 0x26467e890b0682 0x332109c5390b16)) (q (w 0x39540a98d291c62 0x27f45f2834317e6 0x27a415f82131ace 0x22e453d879113a6) (w 0x424273871d115a 0x1972066c1b7009a 0x9a40a9ce171dce 0x33f44858ccf06c2))) (q (q (w 0x3360668008836f 0xada109c3411ca9 0x371402681190982 0x134c1974223819a) (w 0x33402682230a72 0xe5c7b740cd8012 0x33f2057c53f015e 0x219c05b80d70426)) (q (w 0xf140b542138b16 0x5ae11c81f119fa 0x1c7431f88af0426 0x29444f482bf00b2) (w 0x13429c858b13a6 0x173a02cc009019a 0x1643b884bb0782 0x162c0268539019a))))) (q (q (q (q (w 0xc4c69c80f0809b 0x6ec3888715028e 0xac15f86e51eae 0xe3424384831d06) (w 0xe844a686971206 0xd043b280050b16 0x2b02015c04d07da 0x1694078801512ea)) (q (w 0x240c1c6830b0332 0xe844a6832b0d2e 0x1c5429c87650b16 0xac00ac0e1028e) (w 0x19a4283402b809a 0xc9c2e980bf078a 0x22bc456853914f6 0x59c5fa871d0b9a))) (q (q (w 0x242c2b3868b02d2 0x1d941f6802b0142 0x162c02683a10cc2 0x4cc1b480448057) (w 0xafc18e81231d7a 0xcac0ff84c9000a 0x5fc0c1815f01ca 0x46a00ac01500b3)) (q (w 0x23c2e6836b0a72 0x159c345813302ce 0x132400a80a11216 0xcac01581a302fe) (w 0x1d942c583a107da 0x1b245f14015809a 0x157c34b83a90b4e 0x8b400c83e11892)))) (q (q (q (w 0x14d401881210a12 0x25341f6832b002a 0x1343b2858b0742 0x17541a289b2802b) (w 0x2a0c25f885b196a 0x1438f88af1b3e 0x32b434780890682 0x69c2c583a107da)) (q (w 0x168400a84c11b8a 0x524070402b809a 0xc62c583a10a72 0xc401580590345) (w 0x168400a8cad0982 0x162c02683a107da 0xac29a8ea88057 0x168400a8a7102ce))) (q (q (w 0x1341f683a10eca 0x5c1c440158b16 0x1c40458df11c02 0xb3c035826b067a) (w 0x37c44ab827e802f 0x5c03484870a0e 0x64c4d04017859e 0x7441b4802b94a2)) (q (w 0xeac018c081091a 0x141c6f8895700fe 0x1d2469d88f708ce 0x162c00b8341046e) (w 0x5e1c68015059e 0x274c026c10d1495 0x19846be801680b3 0x404c018839a802f)))))) (q (q (q (q (q (w 0x37c427d809512ae 0x34ec233835f0682 0x2d443db40318ea6 0xf14018850680d3) (w 0x172411b8069004a 0x16400b8f750ea6 0x2d4400a858b059e 0x1c6c45c8791115e)) (q (w 0x162c2df8902802f 0x16472f4017802e 0x22bc2c5801700d2 0x71c67e40178e36) (w 0xc629f858b046e 0x1a6167855900ed 0x37c428383c50371 0x1984485856700d2))) (q (q (w 0x5c00a82050b16 0x3ffc016802a80d3 0x290c15881110ba6 0x2abc5288a2d1342) (w 0x1e444568b5b116a 0x22bc5a88b831172 0x34ec233802b8e36 0x81403487530682)) (q (w 0xc7c00a82eb0b16 0x290a016c0170062 0x1c413e8a0f0302 0x1ec0154069849a) (w 0x1a41a08d3b08ce 0xc40168147004e 0x2d4400a82eb063e 0x1c6c45a8aaf115e)))) (q (q (q (w 0x36c119402b802e 0xb62c585330596 0x5842838e170135 0x54c78d403182d2) (w 0xd8448582690e96 0x162c0168031199e 0x27f41a18f56805b 0xac2c589d30bbe)) (q (w 0x1ae55a89d28063 0x12bc09640778056 0x283c1588e950dd2 0x93c27e869d14a2) (w 0x5bc0a5807d02e2 0x140c70085cb0032 0x35f403b80b70a0e 0x19c0a680650cc2))) (q (q (w 0x162c2998cfd0ea6 0x22d444d88af16a2 0x5c015802d0e36 0x2541f1803080cb) (w 0xac0328ccf02d2 0x20403e83aa8063 0x385c27e8267049e 0x6aa00cc0191dce)) (q (w 0x7b40ef805d05da 0x3c4473681c317de 0x26842ef89fd05c6 0x274c48a8a51141e) (w 0x38041d380190d3a 0xd0466780310a0e 0x2d542c5802d00ca 0xac00b871b115e))))) (q (q (q (q (w 0x12bc15380c2802f 0x17cc107818b03ba 0x2fa47368f0d044a 0xac40888bef0686) (w 0x26842ef89fd1e22 0x274c48a8a51141e 0xac00b820b004e 0x22bc4568b5516b6)) (q (w 0x1d403840178e36 0x35464d40198ea6 0xe5c01f82068057 0x545a3802b0282) (w 0x14e427f8e1710ce 0x3e4a015c58b002e 0x35c1e2802b036e 0x14e42c5886709fe))) (q (q (w 0x1a7402f402b802e 0x34ec4878a0f00f6 0x16412680690132 0x9c0a387110b16) (w 0xc2407a808c804f 0xc3c0f78a430f8a 0x367c53089bb0ba6 0x274c2ef89fd0686)) (q (w 0x2d44557802700b2 0x51c38d88af116a 0x5c01584bf0e2a 0x4ba00bc009002a) (w 0xf741f080ad1be2 0x90c1c4402789fe 0x34c09782270032 0x34ec01380af01ae)))) (q (q (q (w 0xf741f08ac30096 0x662c5853509fe 0x14d456180b700d5 0x2400a80170032) (w 0x4340568100804f 0x14d44e98a51009a 0xae013858b002e 0x5aa016c30f0261)) (q (w 0x1c74457804d021a 0x162c01589d314a2 0xae01380170a6a 0x3c1c5f48f2703e1) (w 0x274c52885df13fa 0x5c38e88af16aa 0x240158027097e 0x70428085ee802f))) (q (q (w 0x255c72d810706f6 0xee477380671e5a 0x168c16780191936 0x162c29084d309fe) (w 0x2200cc9811be2 0x64013c0b700d6 0x6600a80171302 0x7e47da837b004d)) (q (w 0x167c007898101a6 0x296c1d9813d0b46 0x162c29084d309fe 0x5e00a80170032) (w 0x162c72c8cad112d 0x6600b858b0a0e 0x225c0b0869106c1 0x37142c5809b1cb2)))))))) (q (q (q (q (q (q (q (w 0x177c2628a4a804f 0x6470b8027145a 0x2400b8dc50982 0x6600b84c100b2) (w 0x1dc42c58535035d 0x58a013c0170032 0xeac15a8081094e 0x173c0cd819914e2)) (q (w 0x14e43b8858b0976 0x5c01380190232 0x6405480168033 0xe844848184802f) (w 0x6a41f68039129a 0x562c58015002e 0x5e1008ab1050d 0xab457784e304e1))) (q (q (w 0x665138a3d13c6 0x8fa013c36d1c99 0x4d47c6402b976a 0xfe161827a8063) (w 0x12e160834704e5 0x2400a8fc11f25 0x1660ba8c38809b 0xafc164878d0175)) (q (w 0xdec34a405f8e16 0xe441c4800f0496 0x242c0a74065859e 0x12c409686ec80cf) (w 0x1ae2618d9280d3 0x2f5a034c05d00d1 0x1b8c3708c8b0542 0x1d61d886ea80e3)))) (q (q (q (w 0x1de13c812d0cf2 0x1ee36386c503b5 0x21c12380ff17c1 0x1b1c36281a5001e) (w 0x1ce402189d280fb 0xaa41104043922a 0x344414482bf00be 0x1e6c096829d073a)) (q (w 0x1ce4301804300d6 0x2c2c5a889150c7e 0x2d6c53d8b37115e 0xc7c45c8791115a) (w 0x1c6c45a88351226 0xfd436f8c8a80bf 0x17c03fca430372 0x370c516884506c6))) (q (q (w 0x287c38d88b5106a 0x344444586ae80bf 0x1ac0f582bf060a 0x18fc301838313a6) (w 0x27a400a8a1f122a 0x181469782208103 0x1b84136839d02aa 0x6e42e9825d0cee)) (q (w 0x27a402f80811486 0x2c2c5a889150e72 0x1e444568a7b115e 0x20d4489831f1172) (w 0x5450f871b116a 0x1ee4182832480bf 0xa74446888b0222 0xffc1d140878d5e))))) (q (q (q (q (w 0xa9c4e989371676 0x10c035808700da 0x2d4448a863f0c06 0x1e444568b5b16aa) (w 0x22d441a89131172 0x3f0479c8363145a 0x370c38d88af1616 0x1fc5078015143e)) (q (w 0x1c6c45a8835145a 0x547e08a1f141e 0x22c4170839c80db 0x304415822500e2) (w 0x34d41b189d3060a 0x1794032806b0986 0x2c2c5a889150c06 0x1a7445c8791115e))) (q (q (w 0x1c6c45a88351226 0x1c62858015143e 0x5541d18191005d 0xfac583852d1342) (w 0x1b7c13682d7084a 0x198433c86770dc2 0x290c0dc86a70ba6 0x2d4402f806d00e2)) (q (w 0x3f0445c8791115e 0x22d441a89130d3a 0x283c00a8a1f0e36 0x6f402e8c16805f) (w 0x28b41b1817b053a 0xa2c50f89151b86 0x1ac0f5830480bf 0x1abc03289d31116)))) (q (q (q (w 0x18fc30185e50102 0x1a7400a8a1f122a 0x1b60f589d280cb 0xe0c4e984c31801) (w 0x5cc4f4852d1342 0x9b41f5806d031e 0x6e42e986790cee 0x17c58380651486)) (q (w 0xbc1b4828b1176 0x245431f869d1226 0x20d44578b0b16a2 0x22b45ad8a7b116a) (w 0x3f0450f8a0f0e36 0x1640ca402f802a 0x1f4c45882e1168a 0xc1406081ad044a))) (q (q (w 0x1ac4e989371676 0x28b479c83630086 0x2c2c5a889151b86 0x283c38d88af16aa) (w 0x17e00a8fc1143e 0x3bc45882e102ed 0xc1460087bd044a 0x2744e98be5057e)) (q (w 0x22bc5a8891513d2 0x142c38d88ad14f6 0x5450f83631a6a 0x22c408b8e9a80cb) (w 0x300406082251342 0xd8c03289d3060a 0xe0c03584c31a6a 0x22bc5858b51122a)))))) (q (q (q (q (q (w 0x19600a8a1f0e36 0x85469a827513a5 0xfbc036818b0342 0x338433c86771162) (w 0x290c0dc85d316d2 0x1c6c45a8aaf122a 0x17a036ca51141e 0x547e08a0f00ca)) (q (w 0x65417083a480bf 0x89409687d31162 0xc1406082b1035a 0x1ac4e989371676) (w 0x3ce41b1817b0086 0x2d4448a8dc3145a 0x2d6c4578b551616 0x1c6c45c8791115a))) (q (q (w 0x547e08a1f141e 0x7240f4406580be 0x3bc45882f50342 0x3043de87d9044a) (w 0x274c15f83051802 0x24544f4837106e6 0x22b453d88af16a2 0xd8c69a850b0e36)) (q (w 0x3cb2038c015143e 0xb3c03e86950496 0xe0c03584c300e2 0x179402f836900ca) (w 0x134017806d0c06 0x283c38d88af1616 0x547e08a1f14a2 0x3444067829c805f)))) (q (q (q (w 0x10c507405f858e 0xac4096404394a2 0x1ac4e98b010062 0x24546e183630086) (w 0x1e44457880f1616 0x287c528871b1172 0x1964fe80151f82 0xc141538fa30641)) (q (w 0x177c580834317d2 0x1ac261836313a6 0x13431f80650706 0x2d545858b51122a) (w 0x22e43c888af101e 0x3f0450f8a510e36 0x13601789fd002a 0x274c18282b10379))) (q (q (w 0x370c1b1804300d6 0x22bc5858b51122a 0x3f0450f8a510e36 0x27f41b6836f002a) (w 0x3041128db68087 0xd8c4e985df060a 0xe0c03584c31a6a 0x2c2c5a889150086)) (q (w 0x2944507871b115e 0x13400a8fc1143e 0x130c1c1402f805e 0x197c1ad80a68087) (w 0xd7c09f824b1832 0xe241228067001e 0x1362f2807b0722 0x2c2c42d88dd15b1))))) (q (q (q (q (w 0xbc004406596a2 0x19e41d8068805f 0xa6c0ec817b1c09 0x1a61e782c5007e) (w 0x2d6c3c882d91e0e 0x72c0e18b0b1136 0x22d445688b901c6 0x3e4c38e8a99115e)) (q (w 0x370c51689d30baa 0x24545258a1f14a2 0x198c528406d8012 0x1b600a806d1496) (w 0x96c258882f107d 0xa640be833e80e3 0x23ac0538f7901fa 0x168c79684dd01ee))) (q (q (w 0x1024294822b0c56 0x3b43868c4c80f7 0x1f633b867905ee 0x1b9c303882500e1) (w 0x226c55781d31486 0x26ec45a83d700f6 0x274c781871d1f26 0x287c52886630baa)) (q (w 0x1b428580091496 0x1b60178417002a 0x2a64038c2531ca9 0x177c4e983431f26) (w 0x29444fe86630baa 0x1b40048a4b143e 0x11d4616406d802a 0xf5c60b407f88e6)))) (q (q (q (w 0x7740de818f00ba 0x1d61e680748103 0x97c65140878cf2 0x554697870b0442) (w 0xdc41448d11073a 0x1e6c035829d054e 0x18fc39c8603009a 0x1e6c10c4089863e)) (q (w 0x309475f82c905fe 0x22e5ad8009122a 0x22452185d30d4e 0x29ec5858b51122a) (w 0x1641d1408996b6 0x724110405982f6 0xa047028d770552 0x16414e828b0512))) (q (q (w 0x36403589bb055e 0x1ce430185e5009a 0xc7c00489150c7e 0x219479c408d8d3a) (w 0x24546128e7900d2 0x22bc5858b511b86 0x22e43c888ad16b6 0x245168a1f0e36)) (q (w 0x2d545a8893700d3 0x2d6c6e18dd3115e 0x24516871b115a 0x290c4e986a70ba6) (w 0x374c04489e9011a 0x2cdc4578b0b1b86 0x1e444568b5b116a 0x28b450f871b1172))))))) (q (q (q (q (q (q (w 0x3244e940898012 0x5450f856b184e 0x37842a9408d809a 0x274c09c81c300c2) (w 0xfdc02987c903be 0x19e402e80eb0926 0x1dc07185110c76 0x1343cd806b011a)) (q (w 0x2d4448a802f082e 0x22bc42b8b551616 0x22b45ad88b51136 0x545288a1f0e36) (w 0x22a04ac31f0012 0x25452185d30402 0x22d455788af1b86 0x28b450f871b115a))) (q (q (w 0x1b452880890012 0x403a045c015005e 0x240b88059028a 0x26ec1be894480b3) (w 0x123c0058d7b001e 0x144431d866101be 0x16403b848d01c6 0x105c026808d00d6)) (q (w 0x22bc5858915005e 0x22b45ad88b51136 0x287c38d88b90f22 0x136004801514a2) (w 0xa9c76d834f00e9 0x245420b89d300d2 0x370c57688b90f22 0x1444568b5b0ba6)))) (q (q (q (w 0x22d444d88af16a2 0xcdc0048a2d0e36 0x22c4f4804d1486 0x370c036802f0112) (w 0x13600a8a51145a 0x33c688825d0101 0x27a470282c700be 0x27f400489151ace)) (q (w 0x2d5448e89d280a3 0x26ec004871b115e 0x16634e85e501b2 0x309202fcda913a5) (w 0x28b450f80698bbe 0x16452185d30012 0x154033405993fa 0x14202ac1bd0102))) (q (q (w 0x18fc0178dd300b2 0x22bc5858b511b86 0x1e444568b5b14f6 0x28b450f871b1172) (w 0x146004801514a2 0x17c03b867704f1 0x21a02cc915082e 0x1a202fce19055e)) (q (w 0x26ec0a28a430ba6 0x5c41b78e0500be 0x2454017841700b2 0x226c4578b551616) (w 0x1c6c45c8791116a 0x545288a2d143e 0x13402889fd0012 0x14c612405980da))))) (q (q (q (q (w 0x359c4f48e05058e 0x17e4fe8009122a 0xb44d0807d13a5 0xb60048a51122a) (w 0x290a033c48f0c75 0x35ec4dd802d15da 0x19e433b805f00ce 0xbc028805901c6)) (q (w 0x2d545858dc300da 0x2d6c45a889b115e 0x1c6c45c8791115a 0x545288a2d143e) (w 0x3cb2016c04d0012 0x50a026c4091bea 0x3bbc0eb861f0b46 0x1ec4e989bb0392))) (q (q (w 0x2cdc52884090bca 0x1b4016871d116a 0x54427a4051805e 0x7ec2b583cf0aaa) (w 0x2c2c5a8803300aa 0x22d444d88af10ae 0x274a019c6a50986 0x130c457885b057e)) (q (w 0x287c1c1871d0ba6 0x14402aca4313d2 0x8ea02cc02d002a 0x2d4403e8c4d0ad6) (w 0x19e2618b551616 0xabc16682dd02ad 0x19c4d081171376 0x216c20c82c50066)))) (q (q (q (w 0x1c7445c8791115e 0x1a9c2e984c3122a 0x287c1c1841713a6 0x1b4458340339486) (w 0x3e4296859f061a 0xe4c0d84069859e 0x1b9c374856b1cda 0x3134033806b104a)) (q (w 0x274c03489a100fa 0xcdc5b481d707d6 0x290c2e980590066 0x245450f84c300a2) (w 0x2c2c5a88a510706 0x2abc44d88af16aa 0x1c7445c8791116a 0xbc036802d002a))) (q (q (w 0x1362f2804c8067 0x216a028c4091a19 0x2d402840598086 0x290c2e9805880a3) (w 0xb1c66481d700a2 0x22b453d88af13d2 0xbc036802d0e3a 0xcc4fe8015143e)) (q (w 0x13605a804c80a3 0x174c26185df10b5 0x1345218383115e 0x1c740198a1f00a2) (w 0xbc036802d002a 0xbe6e2802d8012 0x285a019cd1f13a5 0x1754019404d8baa)))))) (q (q (q (q (q (w 0x287c51689e91496 0x18941324033802a 0x1d4469d84b9032e 0x1dc40058689152e) (w 0x1462f286b10d0a 0x4944fe8d6f13a5 0x14438e88af16aa 0x17a019c02d0066)) (q (w 0x274c28b85d30106 0x287c6e18a2d1486 0x1e440178d6717ea 0x2d445858b5516b6) (w 0x1c7445788ad1172 0x34ca019c0150066 0x27a452589fd0986 0xcc00a8383143e))) (q (q (w 0xd43384051805e 0x179432c877100b6 0xb402886850d62 0x2400a803300aa) (w 0x130c2b58f8a8067 0x1ddc2fe829b006b 0xb0c1628b511616 0x17543908f07115e)) (q (w 0x62a028c1c90986 0x2a043bb8da9042a 0x2d445aa885b0832 0x177c4e98725115e) (w 0xbc4fe85d5122a 0x15600a8a1f1496 0x31c73682931829 0x159473b82e480b3)))) (q (q (q (w 0x8ec1688253058a 0x2d545a885fb0bf2 0x1fc12b405b8ba6 0x45c5218a2d00b6) (w 0x2e6478889bb014a 0x177c1a18da9123a 0x2c2c5aa802f13fa 0x1b7439c8721115e)) (q (w 0x1a1431f80330ee2 0x274c00a8a1f122a 0xb60048055005a 0x2392017c29711c9) (w 0x9401080231d56 0x8e2d08dc28043 0x965228d3713c5 0x246c1918137000d))) (q (q (w 0xe12003c2c7004e 0xce02380450d9a 0xb202acf07142d 0x28402a405b8b42) (w 0x540118015005a 0x156016810517ea 0x17e2618f071489 0x2d445aa89370075)) (q (w 0x395445789e10192 0x17c38d8f07005e 0xee1a184c317ea 0x1b92012c0251639) (w 0x94331822f00e2 0x130c5fa803b2022 0x9600283430656 0x2d6c6d88c790715))))) (q (q (q (q (w 0x1c8445788ad10b6 0x9435c870112c6 0x11419983690eca 0x28408281a717ea) (w 0xb419580550986 0x3c12012c02d0b42 0x285c4ec8a15057e 0x404411d89de8077)) (q (w 0xd444f82bf058a 0x22b45a88b0b0076 0xee65a8721115e 0x370c01d8303051d) (w 0xb4002832b002a 0xb42d08025196a 0x463b280108077 0xd0c1b580071991))) (q (q (w 0x175c2e989df13e6 0x22bc407885b0bb2 0x22e43c888ad14f6 0x2d6c53d8dc30032) (w 0x22bc5a88b83115a 0x445fa85a10e42 0xcac00a803b00c6 0x1e012802d000a)) (q (w 0x54457802310b5 0x69c1608033196a 0x1400389090072 0x2e2003c721005a) (w 0x87c0e58d111ba6 0x3240358ca91e02 0x214442187f5110e 0x1eb418883d11006)))) (q (q (q (w 0xf54403885b113e 0xafc261822902fe 0x23c0ff831d0346 0xda404783430b42) (w 0x5b40028045020a 0x1c016832b002a 0x72c1a68c648033 0x155c0f182f28047)) (q (w 0x5cc0bc80e705e2 0x62c0c7821b037a 0xd403585f10046 0x1fd44118887050e) (w 0x1ecc3d688031086 0x640998339113e 0x540b684c30452 0x24c00281a3057e))) (q (q (w 0xcac00381ff063a 0x1fb402e4019805a 0x7140608e530476 0x20441728ca90642) (w 0xdac1a1886b0fea 0x5c2e9889f0f5e 0x440c68133011e 0x6431f80630142)) (q (w 0x8a400281a3057e 0x54003816d0986 0x8d2008c02d0656 0x22144218031006a) (w 0x8a416d889f1022 0xc7402d82c10986 0x23c34e809303fe 0x4401c80471212))))))))) (q (q (q (q (q (q (q (w 0xcac00a800702da 0xb9a003c02d000a 0x175c008c275050a 0x2c2c0358f111cf2) (w 0x1c2c38f88af16aa 0xb1414d819c802b 0x2d4400a8e7914c2 0x1c7c4578b0b006a)) (q (w 0x13247404015926e 0x6603288ae802f 0x26244d18dcf1381 0x281c1ef8c7e804b) (w 0xce57383d2805b 0xa6a01ac5d51f01 0x298406282c3058a 0x292c0e481588073))) (q (q (w 0xee0038a571376 0x2bac3ce80c70565 0xea022c007133e 0xd4418b403b814a) (w 0xec4e94047943a 0x26841a880588077 0x2c2c02283191b86 0x1c7c4578b55165a)) (q (w 0x287c01d89d31166 0x3a4417d403b8012 0x11600389e70482 0x85427982490071) (w 0x2d5458580c700c2 0x262a01cc71f115e 0xe44cc89931bbe 0x2cb41c785710316)))) (q (q (q (w 0x1c7c1ab8359115e 0x11408a8cf1005e 0x347a022c9d3143e 0xcc4f4405380a6) (w 0x1144d081251376 0x2450f89d30076 0x4546e88bd68067 0x304a01dc00713a2)) (q (w 0xfac6868df51846 0x22cc2f286b1004a 0x22d45a888350076 0x270c4e0871b115e) (w 0xe0a012c033021e 0x1c7c4578b0b077e 0xee003899f018e 0xe3c00080390315))) (q (q (w 0x2cb45a6802d006e 0xd5c1ac8b511616 0x1c7c67888af116e 0xfa44c74001822a) (w 0xec08a80011332 0x49c4dc4001821e 0xb6003899f141a 0x2c1c0ea81fd00dd)) (q (w 0x179445982050d12 0x13ac00e40378d62 0x320c4d3898d13d6 0xdc5a8802d0006) (w 0x44598721115e 0xdc4f64001821e 0x22bc1488003142e 0x447a8a1d0e3e))))) (q (q (q (q (w 0x60038033004a 0x7615f804314c1 0x9600389e70482 0x22bc59680dd0705) (w 0xcc01281150e3e 0x3cb2012c9d30002 0x26e4016c625053e 0x279c4cf8a0d114e)) (q (w 0x13da00dc0070036 0x854089818b0ae2 0x31541428a61098e 0x1841a58717057a) (w 0x2d545b98de90632 0x1c7c4578b0b165a 0x26842f280c7005e 0x944e980010036))) (q (q (w 0x1c02340018066 0x240008a1e8037 0x90474089fa8003 0x3c1c4fa4025800e) (w 0x262a019c4c316da 0x2fd40198999006a 0x18c00280250662 0xcac261876b0606)) (q (w 0x403180050036 0xd2418087428067 0x24c0478569018e 0xcc0c3816d02be) (w 0xcac00280630606 0x7d2000c0070002 0x168c31180e908d2 0x13b40ae8c408067)))) (q (q (q (w 0x2d540c485fd047a 0x19bc1618b511616 0x3c0c78388af0cda 0x26e4575872100a2) (w 0x4aa01ac0071222 0x1c68f89e7061e 0x283400c871e806f 0xd401b80199cc2)) (q (w 0x29241208e91000e 0x1c4e980011456 0xe608a8bce806f 0xe0a01bc03713a6) (w 0xee00389b900a2 0xec0f9801d13cd 0x760038a490482 0x1c7c01780cb115d))) (q (q (w 0xdc01c801c8077 0x2a7200ec00113a6 0x7f409e803780f2 0x188c69882590806) (w 0xda021c6b10bca 0x794207813d1846 0x338c1f34037839a 0xf4221840306ca)) (q (w 0x1c52b403d8092 0x11e2b4855a808b 0x3cd402940438086 0xc6451689e90556) (w 0x2d445968b5b1bd2 0x1c7c01d88af115a 0xf201dc109005e 0x150c31186b10bca)))))) (q (q (q (q (q (w 0x10c01d84bb0002 0x1144e9801d0002 0x27ac6418db48077 0x66c1c0834101a2) (w 0xdc3308a9519e2 0x2d4435881090196 0x1c844578b0b171a 0x22bc00180011166)) (q (w 0x11401d801d0e42 0x13c029403793a6 0xc645168dc313d2 0x2c2c5968b5b1bd2) (w 0xbc38f88af115a 0xbe01b804513a6 0x3a1423a826304e9 0x366c56c8b9d0796))) (q (q (w 0x1c4dc8aeb080a 0x2d445068e610832 0xde0038b551616 0x2b645ce873b1d09) (w 0x283c4dd81c91b36 0x2d545858b511f82 0xb439088af006e 0x40178033003a)) (q (w 0x3c2000ca1f13a6 0x763b584bb0122 0x2c740018fb710b5 0xc0c031833117ea) (w 0x1419584c30ed6 0x18c19584c3004a 0x9600080050606 0x27b41608f0d075d)))) (q (q (q (w 0x18c1818025009a 0x6000832b000a 0xd241f240258012 0x24c18e808f0636) (w 0x18c181801d0ad2 0x5940b680250656 0x60038001030e 0xb1414d8b1b1605)) (q (w 0x1dd40c5821514c2 0x2cb46f48b510932 0x22bc20c871b115e 0x290c2e980258e4a) (w 0x274c0008045122a 0x28ac08e8034805b 0xcac261876b000a 0x292425d8001196a))) (q (q (w 0x1684003802d00c6 0x11c195402f805a 0xbe016802f000a 0x32d419584c30031) (w 0x140318047000e 0x4016802f0656 0x287c031801a8033 0x107a00cc0191386)) (q (w 0x77c25983c907de 0xb1402b818b1082 0x20d44578a611cf2 0x39d200dc71b116a) (w 0xb61ac85730192 0xd642b980c9192d 0xce00c8008805f 0xd600382c101e5))))) (q (q (q (q (w 0x174c0608e390475 0xde19584c30266 0x130c0c38e4f16e5 0x1c03180350656) (w 0x4cc2e9802d006e 0x24c0c3832b0986 0xcc0038063006a 0x64000816d02ca)) (q (w 0x175c02780108003 0x4638587090bb2 0x445a880210049 0x2c2c5aa8b2d1bd2) (w 0x114008c71f115e 0x2d5400a401993a6 0x293c38e88af16a2 0x44003832b0986))) (q (q (w 0x460008019000a 0x270c50e88171431 0x4600380010022 0x561ab81cb1d11) (w 0xbe41eb80c109e9 0x7ea00cc203031e 0xbc27a82c5079e 0x85c00c85730192)) (q (w 0x9600880088033 0xb618e8035113d 0xf1c0c188d702fd 0x61c195856901b2) (w 0x111c0b9402f800e 0x7a41128d2f0316 0x3be406480c10422 0xbc0d18085057e)))) (q (q (q (w 0x1b0c14a8519047e 0x643ed802d0bca 0x130c30182291cfa 0x20143fc884710de) (w 0x22fc41088c71136 0x15a439e88c5002a 0x19d40b680250656 0x61c0b28001031a)) (q (w 0x5b200cc0070022 0x1c0c3832b16e6 0x21bc4238b3f04a6 0x594393873d118a) (w 0x15a409985d30cea 0x1c0c3816d0656 0x4400c8009031a 0x57417440018002))) (q (q (w 0x14d4507401182b6 0xb8c2fe803f0792 0x7241a8809f1ac6 0x3cd415281ab16aa) (w 0x2cb46f4891516a2 0x295c4dd871d115e 0x295c4dd87e7000e 0x6600389d30002)) (q (w 0x139c38e8291115d 0x292c48a8a570002 0x294400389d3024a 0x2c0ed40198032) (w 0x3cd41ca4025839a 0xce00380b2805f 0x26ec39f802f1775 0x292c01281250cc2))))))) (q (q (q (q (q (q (w 0xc1488de913fa 0x1c744578b51165a 0x644e9800109ce 0x1c48a8a5114ae) (w 0x6440b8a568033 0x28aa00cc00713a6 0x5c00380258b42 0x904195830313f6)) (q (w 0x6d200bc00700c6 0x22b442d8c07057e 0x5c527402f915e 0x5e0038019000a) (w 0xde031830313e9 0x29b4330800b01e1 0xa4401b8a4513ee 0x2cb45aa80030042))) (q (q (w 0x139c38e88af16a2 0x5c00c8001000a 0x29c4ba813a8017 0x18640948403080e) (w 0xcc77781d7096a 0x30ec52485e50d86 0x1b7400289b915d6 0x17940584017800e)) (q (w 0xbe003802e8043 0x90401784c90049 0x28a012c0070656 0x341c51540378c56) (w 0xfac4568b5b0656 0x9401085a1000e 0x2cdc00c8005002e 0x1c744578b51116a)))) (q (q (q (w 0xc3c01440178016 0x5a010c1f712b6 0x64002800b102e 0x5e40b8a3c8017) (w 0x28b45078aef0035 0x148429a870d041a 0x2f0c04f82e30022 0x72479a8b3f06a2)) (q (w 0x37a452189bb0ba6 0x2cb45aa8b5b1706 0x1c7445788ad16a2 0x114005800109ce) (w 0x97c2fd401193a6 0x290a00cc6810e7e 0xbf40f3401b8016 0xafc01f83fb16ea))) (q (q (w 0x174c2648e7910b6 0x1c7445a8aaf115e 0x3cb435a81b2804b 0x216c15f89e90b46) (w 0x148404f81c3043a 0x6ac3ef8025145a 0x2d5410482a5001a 0x27f42e98b510032)) (q (w 0x2cb4536867f0006 0x3a014c71d115e 0x1ad41c489e90366 0xa41068391088a) (w 0x29b45e189fd0cfe 0x644e98003033e 0x2d445968b551706 0x6c2e9871d115e))))) (q (q (q (q (w 0x44005800109ce 0xe52007c007008a 0x1e340e1815d012e 0x2de41ed8b3f0e7e) (w 0x2cb46f48b510cea 0x462e9871d115e 0x2d445c1801714a2 0x3c4e9871d115e)) (q (w 0x2c00084e7008a 0x29040318038801f 0x1c5208017000e 0x13240178724802f) (w 0x18c2e9832b1456 0x1400b85a1000e 0x289200cc00f0016 0xd9c42d84c90db6))) (q (q (w 0x174c5a88b2d15ae 0x18c002832b163a 0x6c19a864a8037 0x18c3b58019022a) (w 0x2c0078005002e 0x6e2dc85088033 0x1041868247023e 0x241c1bf82cf12b6)) (q (w 0x75c0f083c513ce 0xcc77788cd1f32 0x44dc8aeb05aa 0x1c52785d3000a) (w 0xdfc0818c368053 0xafc4f3803381e2 0x216c01789fb057a 0xcac51584c91d02)))) (q (q (q (w 0x1c38e88af0ba6 0x22d459b80290b42 0x6438e88af16a2 0x2c0078005002e) (w 0xfc1e48a088053 0x233404f82e30a6a 0x289a017c3510392 0x6ac01780250b42)) (q (w 0x3453687df0cfe 0xa415280111bd2 0x2d445968b551706 0x5c00c871d115e) (w 0x139c007832b000a 0x61a002c00b0002 0x1c0e7400b800e 0x3e0038282801b))) (q (q (w 0x16a2008c00710f9 0x1c00f4017800e 0x660028008800f 0x1324047833502fd) (w 0x7246588c050692 0x18c01a832b0016 0x18c425d82a2803f 0xc405e40258ed6)) (q (w 0xf2440981cb0386 0x301417e88bf01f6 0xb473f83d10e1e 0x16840bf84c907ea) (w 0xcac0128183081a 0x8fc14a81ff006a 0xc740498133003e 0x21e400c876b00c6)))))) (q (q (q (q (w 0x1400581650006 0x7c181808e803f 0x103a00fc0050032 0x16842f3855f003a) (w 0x33240eb84e50c3a 0x1dac31283310346 0xac181808f0d72 0xc0c04780031006)) (q (w 0x18c18e8093003e 0x140b2800b0032 0x762d080188007 0x23c00982c10629) (w 0x64195817f0992 0xc0c68133003a 0x8fa00fc0050016 0x7c16785190066))) (q (q (w 0xc0c6800b0026 0x7e00c8005003a 0xd40038ff5001d 0x4cc009800303fe) (w 0x1400e817f0992 0x1e00f80190656 0x5fc26485d31fcd 0x634005832b003a)) (q (w 0x68c15f81330006 0x640098007000a 0x1400483c7000f 0x6fc03987ae801f) (w 0x8c4010808f0582 0x3432f84670022 0x12d406c8e3f002a 0xb473e85e50d86)))) (q (q (q (w 0x8a4007817f0992 0x8fc33a80090656 0x1c301851904a2 0x29bc45f880d118a) (w 0xc0c681650016 0x16fc00d400d800a 0x2ac08582ee801f 0xbe43e787db032a)) (q (w 0x24bc28c80070c06 0x8c402886f057e 0x22fc406803106d6 0x2fcc0258295004e) (w 0x23143fc88c90f22 0x394409b816514de 0x63433a800d0346 0x24195800b0006))) (q (q (w 0x3c1894011800a 0x17943618037002e 0x740bf84c9005a 0x22fc05b8011011e) (w 0x1464537892f047e 0x2c14a80010cea 0x241958003031a 0x340d182bf000e)) (q (w 0x502ca 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314103 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z4103,Z945,Z945⟩,Z1772,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3801,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R u70 Z1946 70),(R u50 Z2771 50)⟩,⟨⟨Z521,Z3927,Z521,Z521⟩,Z1356,Z2165,Z2908⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z4012,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1575,(R u112 Z2359 112),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z4123,Z992,Z992⟩,(R (R Z1823 u44 44) u52 52),Z2678⟩,⟨⟨(R u1 Z382 1),Z3835,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,(R u71 Z2000 71),Z2809⟩,⟨⟨Z564,Z3945,Z564,Z564⟩,(R Z1450 u61 61),(R u112 Z2250 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),(R Z4031 u63 63),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1611 32) u64 64),(R u112 (R u111 Z2414 111) 112),Z3376⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,⟨Z1034,Z4156,Z1034,Z1034⟩,Z1850,Z2704⟩,⟨⟨Z431,Z3874,Z431,Z431⟩,(R u57 Z1223 57),(R u57 Z2067 57),Z2841⟩,⟨⟨Z622,Z3969,Z622,Z622⟩,Z1481,(R u112 Z2266 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z850,(R Z4051 u90 90),Z850,Z850⟩,(R u65 Z1684 65),(R u112 (R u111 Z2469 111) 112),Z3434⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3739,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),(R Z1901 u69 69),Z2753⟩,⟨⟨Z478,Z3905,Z478,Z478⟩,Z1286,(R u121 Z2107 121),Z2863⟩,⟨⟨(R u70 Z667 70),Z3988,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1528 u90 90) u96 96),(R u111 Z2317 111),Z3291⟩,⟨⟨Z907,Z4072,Z907,Z907⟩,Z1730,(R u57 Z2505 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z4109,Z951,Z951⟩,Z1780,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1951 70),Z2783⟩,⟨⟨Z527,Z3931,Z527,Z527⟩,(R Z1372 u123 123),(R Z2169 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z729 71),(R Z4016 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1581 u96 96),(R u112 Z2366 112),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3635,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z4129,Z1000,Z1000⟩,Z1829,Z2682⟩,⟨⟨(R u65 Z402 65),Z3841,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1174 32),Z2011,Z2818⟩,⟨⟨Z577,Z3949,Z577,Z577⟩,Z1456,(R u112 Z2254 112),Z3096⟩,⟨⟨(R u1 Z806 1),Z4036,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),(R u111 Z2420 111),Z3384⟩⟩,⟨⟨⟨Z187,Z3712,Z187,Z187⟩,⟨Z1043,Z4160,Z1043,Z1043⟩,Z1860,Z2727⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,(R u57 Z1231 57),(R u57 Z2076 57),Z2846⟩,⟨⟨(R Z631 u69 69),Z3973,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1488,Z2273,Z3199⟩,⟨⟨(R u50 Z860 50),(R Z4057 u90 90),(R u50 Z860 50),(R u50 Z860 50)⟩,(R u50 Z1696 50),(R u112 Z2478 112),Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3763,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u6 Z1915 6),Z2757⟩,⟨⟨Z487,Z3909,Z487,Z487⟩,(R (R Z1295 u28 28) u58 58),Z2124,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3996,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2335,(R u112 Z3296 112)⟩,⟨⟨Z921,(R Z4076 u63 63),Z921,Z921⟩,(R Z1745 u114 114),(R u121 Z2529 121),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z976 u28 28) u52 52),Z4113,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1795,Z2623⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3824,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2794⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3935,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1410,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u32 Z745 32),Z4021,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1585 u96 96),(R u112 Z2371 112),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z4135,Z1004,Z1004⟩,Z1837,Z2692⟩,⟨⟨(R u65 Z411 65),Z3860,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1186,(R Z2033 u48 48),Z2833⟩,⟨⟨Z584,Z3956,Z584,Z584⟩,Z1462,Z2258,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z832 65),Z4042,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1661,(R u111 Z2427 111),Z3390⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3718,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1053 u69 69),(R Z4164 u63 63),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1881,Z2733⟩,⟨⟨Z448,Z3897,Z448,Z448⟩,(R u121 Z1257 121),(R u57 Z2083 57),Z2853⟩,⟨⟨(R u6 Z638 6),(R Z3978 u63 63),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1494 32),(R (R Z2297 u47 47) u61 61),(R Z3208 u125 125)⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4061 u90 90),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1704,Z2488,Z3471⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3780,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2761⟩,⟨⟨Z503,Z3915,Z503,Z503⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2140 u44 44) u58 58),Z2896⟩,⟨⟨Z686,Z4004,Z686,Z686⟩,(R u32 Z1539 32),Z2346,(R u112 Z3304 112)⟩,⟨⟨Z928,Z4081,Z928,Z928⟩,Z1751,(R u50 Z2547 50),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,Z4119,Z983,Z983⟩,Z1800,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u71 Z1991 71),(R Z2804 u114 114)⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,(R (R Z1423 u90 90) u96 96),(R u111 Z2207 111),Z3052⟩,⟨⟨(R u112 Z772 112),Z4027,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1601 32),(R u112 (R u111 Z2410 111) 112),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4139 u63 63),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1846,(R Z2696 u114 114)⟩,⟨⟨Z424,Z3864,Z424,Z424⟩,(R Z1210 u96 96),(R u112 Z2051 112),Z2837⟩,⟨⟨(R Z601 u5 5),Z3961,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1477 u125 125),(R u112 Z2262 112),Z3158⟩,⟨⟨Z840,Z4046,Z840,Z840⟩,(R u65 Z1676 65),(R u112 (R u111 Z2464 111) 112),Z3413⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3724,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),Z1890,(R Z2748 u125 125)⟩,⟨⟨(R Z468 u90 90),Z3901,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1263 u90 90),(R u121 Z2100 121),Z2857⟩,⟨⟨(R u6 Z650 6),(R Z3983 u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,(R u111 Z2304 111),Z3246⟩,⟨⟨Z900,Z4066,Z900,Z900⟩,Z1715,(R u57 (R u50 Z2497 50) 57),Z3498⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u70 Z1938 70),(R u50 Z2766 50)⟩,⟨⟨Z510,Z3919,Z510,Z510⟩,Z1349,Z2156,Z2904⟩,⟨⟨(R u7 Z697 7),Z4008,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1560 u63 63),(R Z2355 u48 48),Z3318⟩,⟨⟨Z935,Z4087,Z935,Z935⟩,Z1758,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z947,Z4104,Z947,Z947⟩,Z1775,Z2594⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3803,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2777⟩,⟨⟨Z522,Z3928,Z522,Z522⟩,Z1365,(R Z2166 u122 122),Z2909⟩,⟨⟨(R u71 Z723 71),(R Z4013 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,Z2361,Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3627,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z995,Z4126,Z995,Z995⟩,(R (R Z1824 u44 44) u52 52),Z2679⟩,⟨⟨Z391,Z3837,Z391,Z391⟩,Z1163,(R u111 (R u71 Z2002 71) 111),Z2810⟩,⟨⟨Z565,Z3946,Z565,Z565⟩,(R Z1451 u61 61),Z2251,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),(R Z4032 u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u112 (R u111 Z2415 111) 112),Z3378⟩⟩,⟨⟨⟨Z162,Z3707,Z162,Z162⟩,⟨Z1035,(R Z4157 u63 63),Z1035,Z1035⟩,Z1851,(R Z2721 u61 61)⟩,⟨⟨Z433,Z3875,Z433,Z433⟩,(R u57 Z1225 57),(R u57 Z2070 57),Z2843⟩,⟨⟨Z625,Z3970,Z625,Z625⟩,(R u32 Z1482 32),(R u112 Z2267 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u50 Z854 50),(R Z4052 u90 90),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1687,(R u112 (R u111 Z2470 111) 112),Z3436⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3746,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),(R Z1902 u69 69),(R u50 Z2754 50)⟩,⟨⟨Z481,Z3906,Z481,Z481⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2109 121),Z2869⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1529 u90 90) u96 96),(R Z2327 u125 125),Z3292⟩,⟨⟨Z913,Z4073,Z913,Z913⟩,(R Z1742 u114 114),(R u57 Z2506 57),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z4110,Z952,Z952⟩,Z1786,(R Z2617 u52 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3818,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),Z1952,Z2787⟩,⟨⟨Z528,Z3932,Z528,Z528⟩,(R Z1373 u123 123),Z2170,(R u57 Z2927 57)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z4017,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,(R Z1582 u96 96),(R u112 Z2367 112),Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3642,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z4130,Z1001,Z1001⟩,Z1832,Z2683⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,Z2014,Z2819⟩,⟨⟨Z578,Z3950,Z578,Z578⟩,Z1457,(R u112 Z2255 112),Z3097⟩,⟨⟨(R u1 Z811 1),Z4037,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1647 1),(R u111 Z2422 111),Z3385⟩⟩,⟨⟨⟨Z188,Z3713,Z188,Z188⟩,⟨Z1045,(R Z4161 u63 63),Z1045,Z1045⟩,Z1866,Z2729⟩,⟨⟨Z442,Z3881,Z442,Z442⟩,(R u57 Z1232 57),(R u57 Z2078 57),Z2847⟩,⟨⟨(R Z632 u69 69),Z3974,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1490,Z2276,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u50 Z863 50),(R Z4058 u90 90),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1698,(R u112 Z2480 112),Z3446⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3775,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R u50 Z2758 50)⟩,⟨⟨Z490,Z3910,Z490,Z490⟩,Z1322,Z2126,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1535 32),Z2336,(R u112 Z3298 112)⟩,⟨⟨Z924,Z4078,Z924,Z924⟩,Z1746,(R u121 Z2531 121),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z977 u28 28) u52 52),Z4114,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1797,Z2630⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3825,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R Z2800 u114 114)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3936,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1411,(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u32 Z751 32),Z4022,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1589 32),Z2372,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,Z4136,Z1013,Z1013⟩,Z1839,Z2693⟩,⟨⟨(R u65 Z412 65),Z3861,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1193,(R Z2035 u48 48),Z2834⟩,⟨⟨Z590,Z3958,Z590,Z590⟩,Z1466,Z2259,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z834 65),Z4043,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1670 65),(R u111 Z2434 111),Z3403⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3719,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4165,Z1057,Z1057⟩,Z1883,Z2739⟩,⟨⟨Z451,Z3898,Z451,Z451⟩,(R u121 Z1258 121),(R u121 Z2093 121),Z2854⟩,⟨⟨(R u6 Z644 6),Z3980,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1496 32),(R Z2298 u47 47),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z896 u90 90) u114 114),(R (R Z4062 u63 63) u90 90),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R u50 Z1705 50),(R u57 (R u50 Z2490 50) 57),Z3472⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3782,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z2762⟩,⟨⟨Z504,Z3916,Z504,Z504⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2141 u44 44) u58 58),Z2897⟩,⟨⟨(R u7 Z688 7),Z4005,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),Z2348,(R u112 Z3307 112)⟩,⟨⟨Z929,Z4084,Z929,Z929⟩,Z1752,(R u50 Z2548 50),Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,Z4120,Z986,Z986⟩,Z1803,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u111 (R u71 Z1993 71) 111),(R Z2805 u114 114)⟩,⟨⟨Z556,Z3941,Z556,Z556⟩,(R (R Z1424 u90 90) u96 96),(R u111 Z2209 111),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u112 Z778 112),Z4028,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 (R Z1608 u28 28) 32),(R u112 (R u111 Z2411 111) 112),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1847,(R Z2697 u114 114)⟩,⟨⟨Z425,Z3866,Z425,Z425⟩,(R Z1213 u96 96),(R u112 Z2054 112),Z2838⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),Z2263,Z3178⟩,⟨⟨Z845,(R Z4047 u63 63),Z845,Z845⟩,(R u65 Z1679 65),(R u112 (R u111 Z2465 111) 112),Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3733,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1069 6),Z1892,(R Z2750 u125 125)⟩,⟨⟨(R Z472 u90 90),Z3902,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1274,(R u121 Z2102 121),Z2858⟩,⟨⟨(R u6 Z651 6),(R Z3984 u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1506,(R u111 Z2306 111),(R u111 Z3247 111)⟩,⟨⟨Z902,Z4067,Z902,Z902⟩,Z1720,(R u57 Z2499 57),Z3500⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2767⟩,⟨⟨Z512,Z3920,Z512,Z512⟩,Z1350,Z2158,Z2905⟩,⟨⟨(R u7 Z703 7),Z4009,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1571,(R u112 Z2356 112),Z3319⟩,⟨⟨Z937,Z4088,Z937,Z937⟩,Z1760,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,Z4107,Z948,Z948⟩,Z1777,Z2613⟩,⟨⟨Z315,Z3805,Z315,Z315⟩,(R u7 Z1126 7),(R u70 Z1949 70),Z2781⟩,⟨⟨Z525,Z3929,Z525,Z525⟩,(R Z1370 u123 123),(R Z2167 u122 122),Z2910⟩,⟨⟨(R u71 Z726 71),(R Z4014 u63 63),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1578,Z2363,Z3326⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3632,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z4127,Z998,Z998⟩,(R (R Z1825 u44 44) u52 52),Z2680⟩,⟨⟨(R u65 Z396 65),Z3839,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1168 32),(R u71 Z2003 71),Z2812⟩,⟨⟨Z574,(R Z3947 u90 90),Z574,Z574⟩,(R Z1453 u61 61),Z2252,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4033,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u112 (R u111 Z2416 111) 112),Z3380⟩⟩,⟨⟨⟨Z163,Z3708,Z163,Z163⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,Z1852,(R Z2722 u61 61)⟩,⟨⟨Z434,Z3876,Z434,Z434⟩,(R u57 Z1226 57),(R u57 Z2072 57),Z2844⟩,⟨⟨(R Z627 u69 69),Z3971,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1485 32),(R u112 Z2268 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z856,(R Z4053 u90 90),Z856,Z856⟩,Z1693,(R u112 (R u111 Z2471 111) 112),Z3437⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3749,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R Z1904 u69 69),Z2755⟩,⟨⟨Z484,(R Z3907 u90 90),Z484,Z484⟩,(R (R Z1292 u28 28) u58 58),Z2112,Z2875⟩,⟨⟨(R u70 Z670 70),Z3994,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1530 u90 90) u96 96),Z2329,(R u112 Z3293 112)⟩,⟨⟨Z916,Z4074,Z916,Z916⟩,(R Z1743 u114 114),(R u121 Z2525 121),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z4111,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1789,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3820,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),Z1958,Z2788⟩,⟨⟨Z529,Z3933,Z529,Z529⟩,(R Z1374 u123 123),(R (R (R Z2191 u44 44) u47 47) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z4018,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,(R Z1583 u96 96),(R u112 Z2368 112),Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3644,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,(R Z4131 u63 63),Z1002,Z1002⟩,Z1833,Z2690⟩,⟨⟨(R u65 Z408 65),Z3858,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1178 32),Z2017,(R Z2831 u63 63)⟩,⟨⟨Z579,Z3951,Z579,Z579⟩,Z1459,(R u112 Z2256 112),Z3098⟩,⟨⟨(R u65 Z824 65),Z4038,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),(R u111 Z2424 111),Z3386⟩⟩,⟨⟨⟨Z189,Z3715,Z189,Z189⟩,⟨Z1048,Z4162,Z1048,Z1048⟩,Z1869,Z2730⟩,⟨⟨Z443,Z3895,Z443,Z443⟩,(R u57 Z1234 57),(R u57 Z2080 57),Z2849⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u32 Z1492 32),Z2283,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z866,(R Z4059 u90 90),Z866,Z866⟩,(R u50 Z1699 50),(R u112 Z2481 112),Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3776,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R u6 Z1920 6),(R u50 Z2759 50)⟩,⟨⟨Z493,Z3911,Z493,Z493⟩,Z1336,Z2135,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3998,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1536 32),Z2337,Z3301⟩,⟨⟨Z925,Z4079,Z925,Z925⟩,Z1748,(R u121 Z2532 121),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4117,Z981,Z981⟩,Z1798,Z2632⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3826,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R Z2801 u114 114)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3937 u63 63),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1421,(R (R (R Z2195 u44 44) u47 47) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R Z761 u48 48),Z4023,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1590 32),Z2374,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z4137,Z1019,Z1019⟩,Z1841,(R Z2694 u114 114)⟩,⟨⟨Z417,Z3862,Z417,Z417⟩,Z1196,Z2043,Z2835⟩,⟨⟨Z596,Z3959,Z596,Z596⟩,Z1468,(R u112 Z2260 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z835 65),Z4044,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1673 65),(R u112 (R u111 Z2462 111) 112),Z3408⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3721,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),(R Z4166 u63 63),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1884,Z2745⟩,⟨⟨Z454,Z3899,Z454,Z454⟩,(R u121 Z1260 121),(R u121 Z2096 121),Z2855⟩,⟨⟨(R u6 Z647 6),Z3981,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1497 32),(R (R Z2299 u47 47) u61 61),(R Z3210 u122 122)⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4063,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R u50 Z1707 50),(R u57 (R u50 Z2493 50) 57),Z3488⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3783,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R u6 Z1925 6),(R u50 Z2764 50)⟩,⟨⟨Z506,Z3917,Z506,Z506⟩,(R (R Z1346 u28 28) u59 59),(R Z2142 u58 58),Z2900⟩,⟨⟨(R u7 Z691 7),Z4006,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1545,(R Z2351 u48 48),(R Z3312 u96 96)⟩,⟨⟨Z931,Z4085,Z931,Z931⟩,Z1754,(R u50 Z2551 50),Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z988,Z4121,Z988,Z988⟩,Z1812,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3830,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2806⟩,⟨⟨Z561,Z3942,Z561,Z561⟩,(R (R Z1427 u90 90) u96 96),(R u111 Z2214 111),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z786 u96 96),Z4029,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 (R u111 Z2412 111) 112),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,Z4154,Z1031,Z1031⟩,Z1848,(R Z2699 u114 114)⟩,⟨⟨Z427,Z3868,Z427,Z427⟩,Z1216,Z2060,Z2839⟩,⟨⟨Z612,Z3967,Z612,Z612⟩,(R Z1479 u125 125),Z2264,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z847,(R Z4048 u90 90),Z847,Z847⟩,(R u65 Z1681 65),(R u112 (R u111 Z2466 111) 112),Z3422⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3735,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),Z1895,(R Z2751 u125 125)⟩,⟨⟨(R Z473 u90 90),Z3903,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1275,(R u121 Z2104 121),Z2859⟩,⟨⟨(R u6 Z653 6),Z3986,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,(R u111 Z2313 111),(R u111 Z3257 111)⟩,⟨⟨Z903,Z4068,Z903,Z903⟩,Z1721,(R u57 Z2502 57),Z3501⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2768⟩,⟨⟨Z516,Z3921,Z516,Z516⟩,Z1351,Z2161,Z2906⟩,⟨⟨(R u71 Z717 71),Z4010,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1572,(R u112 Z2357 112),Z3320⟩,⟨⟨Z939,(R Z4089 u63 63),Z939,Z939⟩,Z1763,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z4108,Z950,Z950⟩,Z1778,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3806,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1950 70),Z2782⟩,⟨⟨Z526,Z3930,Z526,Z526⟩,(R Z1371 u123 123),(R Z2168 u122 122),Z2911⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z4015,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1579,Z2365,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4128,Z999,Z999⟩,Z1828,Z2681⟩,⟨⟨(R u65 Z399 65),Z3840,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1172 32),(R u111 (R u71 Z2004 71) 111),Z2813⟩,⟨⟨Z575,(R Z3948 u90 90),Z575,Z575⟩,(R Z1454 u61 61),Z2253,Z3095⟩,⟨⟨(R u1 Z804 1),Z4034,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,(R u112 (R u111 Z2418 111) 112),Z3382⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,⟨Z1041,Z4159,Z1041,Z1041⟩,Z1854,(R Z2725 u61 61)⟩,⟨⟨Z437,Z3877,Z437,Z437⟩,(R u57 Z1229 57),(R u57 Z2074 57),Z2845⟩,⟨⟨(R Z628 u69 69),Z3972,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2269,Z3198⟩,⟨⟨(R u50 Z858 50),(R Z4054 u90 90),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1695,(R u112 Z2472 112),Z3439⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3756,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1905,Z2756⟩,⟨⟨Z486,(R Z3908 u90 90),Z486,Z486⟩,(R (R Z1293 u28 28) u58 58),Z2117,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3995,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1533 u90 90) u96 96),Z2334,Z3295⟩,⟨⟨Z919,Z4075,Z919,Z919⟩,(R Z1744 u114 114),(R u121 Z2528 121),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4112 u63 63),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1794,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2793⟩,⟨⟨Z532,Z3934,Z532,Z532⟩,Z1409,(R (R Z2192 u44 44) u47 47),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z739,Z4020,Z739,Z739⟩,(R Z1584 u96 96),(R u112 Z2369 112),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z4134,Z1003,Z1003⟩,Z1834,Z2691⟩,⟨⟨(R u65 Z409 65),Z3859,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1181 32),Z2023,(R Z2832 u63 63)⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,Z1460,Z2257,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4039,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1659 1),(R u111 Z2425 111),Z3388⟩⟩,⟨⟨⟨Z190,Z3716,Z190,Z190⟩,⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1875 u5 5),Z2732⟩,⟨⟨Z446,Z3896,Z446,Z446⟩,(R u121 Z1255 121),(R u57 Z2081 57),Z2850⟩,⟨⟨(R u6 Z635 6),(R Z3977 u63 63),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1493 32),Z2285,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z892 u90 90),(R Z4060 u90 90),(R Z892 u90 90),(R Z892 u90 90)⟩,(R u50 Z1701 50),(R u112 Z2487 112),Z3470⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3778,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),(R u6 Z1921 6),(R u50 Z2760 50)⟩,⟨⟨Z496,Z3912,Z496,Z496⟩,(R Z1343 u28 28),(R (R Z2138 u44 44) u58 58),Z2891⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,(R u32 Z1537 32),Z2339,(R u112 Z3302 112)⟩,⟨⟨Z926,Z4080,Z926,Z926⟩,Z1749,(R Z2537 u114 114),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4118,Z982,Z982⟩,Z1799,(R Z2641 u123 123)⟩,⟨⟨Z368,Z3827,Z368,Z368⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R Z2802 u114 114)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3938 u63 63),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1422 u90 90) u96 96),(R u111 Z2203 111),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u112 Z769 112),Z4026,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1595 32),(R u112 (R u111 Z2409 111) 112),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z4138,Z1022,Z1022⟩,Z1844,(R Z2695 u114 114)⟩,⟨⟨Z421,Z3863,Z421,Z421⟩,Z1202,(R u112 Z2048 112),Z2836⟩,⟨⟨Z599,Z3960,Z599,Z599⟩,(R Z1476 u125 125),(R u112 Z2261 112),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z837 65),Z4045,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1675 65),(R u112 (R u111 Z2463 111) 112),Z3412⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3722,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),(R Z4167 u63 63),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1886,(R Z2747 u125 125)⟩,⟨⟨Z460,Z3900,Z460,Z460⟩,(R u121 Z1261 121),(R u121 Z2098 121),Z2856⟩,⟨⟨(R u6 Z648 6),Z3982,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1499,(R (R Z2302 u47 47) u61 61),(R u111 Z3245 111)⟩,⟨⟨Z898,Z4065,Z898,Z898⟩,(R u50 Z1710 50),(R u57 (R u50 Z2496 50) 57),Z3491⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,(R u70 Z1935 70),(R u50 Z2765 50)⟩,⟨⟨Z507,Z3918,Z507,Z507⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2143 u44 44) u58 58),Z2903⟩,⟨⟨(R u7 Z694 7),Z4007,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1546,(R Z2353 u48 48),Z3317⟩,⟨⟨Z933,Z4086,Z933,Z933⟩,Z1757,(R u50 Z2560 50),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,(R Z4122 u63 63),Z990,Z990⟩,(R (R Z1820 u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3833,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u111 (R u71 Z1999 71) 111),Z2807⟩,⟨⟨Z563,Z3944,Z563,Z563⟩,Z1428,(R Z2220 u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 (R u111 Z2413 111) 112),Z3375⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,Z1849,Z2700⟩,⟨⟨Z428,Z3873,Z428,Z428⟩,(R u57 Z1220 57),Z2064,Z2840⟩,⟨⟨Z616,Z3968,Z616,Z616⟩,(R Z1480 u125 125),Z2265,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z849 50),(R Z4049 u90 90),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u65 Z1682 65),(R u112 (R u111 Z2467 111) 112),Z3432⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3737,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),(R Z1900 u69 69),(R Z2752 u125 125)⟩,⟨⟨Z474,Z3904,Z474,Z474⟩,Z1277,(R u121 Z2106 121),Z2862⟩,⟨⟨(R u70 Z664 70),Z3987,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,(R u111 Z2315 111),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z905,Z4071,Z905,Z905⟩,Z1724,(R u57 Z2503 57),Z3505⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3792,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u70 Z1944 70),(R u50 Z2770 50)⟩,⟨⟨Z519,Z3922,Z519,Z519⟩,Z1353,(R Z2164 u122 122),Z2907⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1573,(R u112 Z2358 112),Z3321⟩,⟨⟨Z942,Z4102,Z942,Z942⟩,Z1768,(R (R u50 Z2566 50) u58 58),Z3570⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
