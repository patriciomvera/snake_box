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
private def s2476097 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 7896134315035445444742) (lf 1071983720075411622)) (node (node (lf 9961593105864873607174) (lf 1089543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 1712335) (lf 140203773452495)) (node (node (lf 118209782210711) (lf 12483436602) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 1540278906820018198) (lf 17114718399)) (node (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (lf 140200551833775) (lf 16980353181) (lf 3162407))) (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (lf 128105521160359) (lf 128107668906183) (lf 1925227)) (node (node (lf 1187977) (lf 14228168788) (lf 1187977) (lf 1187977)) (lf 7583703087) (lf 16174948553) (lf 141303419347153)) (node (node (lf 119309428007061) (lf 16644186232) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 136903762043033) (lf 3219847)) (node (node (lf 10625473221738958618640) (lf 131955623329876) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5033730115) (lf 17114554527) (lf 3244337))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 14161240211) (lf 1187847) (lf 14161240211) (lf 14161240211)) (lf 1499315) (lf 14295916691) (lf 15168323762)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 1558296054712647754) (lf 3178765)) (node (node (lf 12013854883) (lf 17047437402) (lf 12013854883) (lf 12013854883)) (lf 46734412128323) (lf 876643) (lf 3408193))) (node (node (node (lf 9887797121271134814212) (lf 3424633) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 13758980293) (lf 13503521126143398363182)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 12684927125) (lf 119311307530389) (lf 1153058409375531192)) (node (node (lf 10805813403) (lf 116560447045686) (lf 10805813403) (lf 10805813403)) (lf 16980091037) (lf 12839352759550854397980) (lf 3408153)) (node (lf 56628003282983) (lf 1630279) (lf 23891558436) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 8486322024707362447494) (lf 1646665) (lf 136904835915977)) (node (node (lf 1302663) (lf 1187973) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 1695943) (lf 9372026984762097385646)) (node (node (lf 7896026205551422750854) (lf 14228267092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530070) (lf 14430134423) (lf 17249067261)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 1144019321196298398) (lf 1794255) (lf 3326247))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 131407546245347)) (node (node (lf 1204243) (lf 14630821978) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 6107603027) (lf 9445818464107210014896)) (node (node (lf 7969822190145161576584) (lf 2080913) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576115755) (lf 136903762026697) (lf 3318163)) (node (node (lf 725166411895472272) (lf 119861129461846) (lf 725166411895472272) (lf 725166411895472272)) (lf 13624713411) (lf 1810649) (lf 3424567))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 129207314768067) (lf 1135039063399415980)) (node (node (lf 46731190542357) (lf 11275395112) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 14698569923) (lf 3080313)) (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 14698569931) (lf 3293453)) (node (node (lf 2751766563) (lf 138553901154406) (lf 2751766563) (lf 2751766563)) (lf 5167980613) (lf 6913024067) (lf 3522881))) (node (node (node (lf 1286277) (lf 3539321) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 15906513101) (lf 132507192090831)) (node (node (lf 47830836387863) (lf 16643981319) (lf 47830836387863) (lf 47830836387863)) (lf 103366039732372) (lf 119311307415701) (lf 208915598639164)) (node (node (lf 10805813397) (lf 128655075131446) (lf 10805813397) (lf 10805813397)) (lf 4228341807) (lf 14832853197) (lf 3522841)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 1892455) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 44535120437257) (lf 136905372803241)) (node (node (lf 1695903) (lf 11275378728) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 62127843434569) (lf 202317723713584)) (node (node (lf 18143619751945) (lf 14630920282) (lf 18143619751945) (lf 18143619751945)) (lf 12416639145) (lf 119311441764553) (lf 141304224751857)) (node (node (lf 1302683) (lf 131954818023496) (lf 1302683) (lf 1302683)) (lf 4228259873) (lf 2089175) (lf 3457321))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 8560262142083443769480) (lf 1071986469458690218)) (node (node (lf 82814444134824463330082835) (lf 15704563818) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1080961229026328720) (lf 5839151171) (lf 9445818463007429755056)) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (lf 11584825526706189451290) (lf 14564270233) (lf 3449251)) (node (node (lf 3422855203) (lf 136353804124246) (lf 3422855203) (lf 3422855203)) (lf 14161600707) (lf 1777873) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 3391859) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703019) (lf 1053962173398212802) (lf 1957999)) (node (node (lf 117108257235091) (lf 12483354682) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 51132995625029) (lf 141303956185305)) (node (node (lf 6241361947) (lf 126455112319016) (lf 6241361947) (lf 6241361947)) (lf 8389107741) (lf 1810525) (lf 3244303)) (node (node (lf 11342749859) (lf 138554169589866) (lf 11342749859) (lf 11342749859)) (lf 112713432342723) (lf 15772475619) (lf 3227973))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 2080903) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 990910679573217428) (lf 141304224522429)) (node (node (lf 14832345237) (lf 17047142454) (lf 14832345237) (lf 14832345237)) (lf 34638576148527) (lf 139103053766869) (lf 3522847)) (node (lf 100616656707747) (lf 98531217785703672605851654) (lf 1612345298024710182) (lf 3277139)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 1333091880732508168) (lf 1477224663142137864) (lf 1117024664621465768)) (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 16040583343) (lf 132505178595529) (lf 141303419363565)) (node (node (lf 1261025489527668744) (lf 15704662122) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297257) (lf 16711885015) (lf 1157564759124410608)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 175926021586976) (lf 14698602703) (lf 3244331))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 58829979607107) (lf 139104396091627)) (node (node (lf 14161191059) (lf 16912449541) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 102157552558725185994768402) (lf 203416228479026)) (node (node (lf 102815008792731) (lf 126454038577176) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 1794139) (lf 3383707)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 8338874188302428700867) (lf 17248788641) (lf 3277117))) (node (node (node (lf 368645) (lf 3539315) (lf 368645) (lf 368645)) (lf 4094009381) (lf 5436448837) (lf 62129856897103)) (node (node (lf 117108525703317) (lf 14362402902) (lf 117108525703317) (lf 117108525703317)) (lf 12685041813) (lf 1531274456545771540) (lf 140754200363224)) (node (node (lf 4093878293) (lf 138549740404776) (lf 4093878293) (lf 4093878293)) (lf 16980091067) (lf 68725718605901) (lf 3178773)) (node (node (lf 1368103) (lf 17047617648) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 15772442787) (lf 3342663))) (node (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (lf 4228259887) (lf 7449747535) (lf 131407411994831)) (node (node (lf 100615985504407) (lf 11275477032) (lf 100615985504407) (lf 100615985504407)) (lf 1396146124410372118) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 14832804045) (lf 3178789)) (node (lf 127005875314855) (lf 127008023060679) (lf 1071984270166999238) (lf 3473749))))) (node (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (lf 6715398561535624495238) (lf 8486430125394151096454) (lf 136905372803303)) (node (node (lf 1302673) (lf 1106053) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 13893198023) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 13422362641) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841239) (lf 188022327394326) (lf 140754603065534)) (node (node (lf 4228112407) (lf 138550948364346) (lf 4228112407) (lf 4228112407)) (lf 140200551833759) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (lf 128105521160357) (lf 128107132035269) (lf 1630363545429098570)) (node (node (lf 1319057) (lf 14362001413) (lf 1319057) (lf 1319057)) (lf 3288703017) (lf 8855378520966094717072) (lf 141303419347121)) (node (node (lf 6789122479188201341064) (lf 16912449553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 14564368585) (lf 3227907)) (node (node (lf 10805829789) (lf 136353669906516) (lf 10805829789) (lf 10805829789)) (lf 6644342851) (lf 17114521807) (lf 3162419))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649251) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 7748434236364146507923) (lf 1105937) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532083) (lf 14698602707) (lf 2039929)) (node (node (lf 120409073901723) (lf 17046896664) (lf 120409073901723) (lf 120409073901723)) (lf 855786745484361882) (lf 1558296054712647706) (lf 3195149)) (node (node (lf 15235080355) (lf 128658296356966) (lf 15235080355) (lf 15235080355)) (lf 5167947843) (lf 811075) (lf 3440961))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 14832738507) (lf 13503516619794991923246)) (node (node (lf 30238247673875) (lf 15704342535) (lf 30238247673875) (lf 30238247673875)) (lf 103366442500260) (lf 121510330785941) (lf 2072701)) (node (node (lf 10537361557) (lf 117659958689846) (lf 10537361557) (lf 10537361557)) (lf 1135011022429847708) (lf 12839492372788972978204) (lf 3424537)) (node (lf 56628540153895) (lf 47833655337027) (lf 195719646969892) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 44535120453701) (lf 136904835915945)) (node (node (lf 1433735) (lf 10200743941) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 16040714439) (lf 1974385)) (node (node (lf 1253401) (lf 14362001425) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 14430036119) (lf 141304358969585)) (node (node (lf 1319071) (lf 119860189937736) (lf 1319071) (lf 1319071)) (lf 1144019321196232862) (lf 2089179) (lf 3375401))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 131407546245291)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 5704933443) (lf 8892402629997261095088)) (node (node (lf 7969822190145161560200) (lf 92369177608216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051498) (lf 119311307448473) (lf 3326211)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (lf 14161584323) (lf 1810641) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 981897982156300482) (lf 1080994218401956012)) (node (node (lf 10182728842672787832836) (lf 12214255623) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388643) (lf 14698569875) (lf 3080313)) (node (node (lf 981886983952629915) (lf 116559507521576) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107771) (lf 14698569883) (lf 3326221)) (node (node (lf 3020202019) (lf 17047535718) (lf 3020202019) (lf 3020202019)) (lf 5704851525) (lf 6913024035) (lf 3547567))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 14832738501) (lf 132507192090799)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 103366442385556) (lf 121510330671253) (lf 208915598639164)) (node (node (lf 12684894365) (lf 131953610063926) (lf 12684894365) (lf 12684894365)) (lf 4228341791) (lf 16980353243) (lf 3195163)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 1612349146651181126) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 1477224663142154308) (lf 132506789159081)) (node (node (lf 1695919) (lf 12214255621) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 62127843418185) (lf 1657386792661942320)) (node (node (lf 1261025489527685140) (lf 15435874321) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12416639129) (lf 136903762043093) (lf 17249050873)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (lf 1441185969645944864) (lf 1761439) (lf 3506473))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 8560262142083443753096) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 5839151123) (lf 811091)) (node (node (lf 50031738740763) (lf 116558433779736) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 16711884953) (lf 3482023)) (node (node (lf 2886000675) (lf 138552827412566) (lf 2886000675) (lf 2886000675)) (lf 15235342531) (lf 2105561) (lf 3391803))) (node (node (node (lf 237585) (lf 3424627) (lf 237585) (lf 237585)) (lf 3020251173) (lf 1679437) (lf 62129856929895)) (node (node (lf 117108525670547) (lf 13422878792) (lf 117108525670547) (lf 117108525670547)) (lf 12685090995) (lf 46734814781461) (lf 141303956185273)) (node (node (lf 2214830101) (lf 128654135607336) (lf 2214830101) (lf 2214830101)) (lf 11658900734477227884572) (lf 51133398294605) (lf 3293455)) (node (node (lf 11611185315) (lf 17047568490) (lf 11611185315) (lf 11611185315)) (lf 117111478853827) (lf 15504007363) (lf 3293509))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 1695823) (lf 140203907735759)) (node (node (lf 47832447049751) (lf 10200743953) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 972894631594852500) (lf 140754468831452)) (node (node (lf 14832607389) (lf 109963645616186) (lf 14832607389) (lf 14832607389)) (lf 34638576148511) (lf 121510733455517) (lf 3178785)) (node (lf 127004935774371) (lf 127007083520195) (lf 1612349146650951718) (lf 3375445)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732491784) (lf 128106595147973) (lf 1080992019110232232)) (node (node (lf 270353) (lf 13422362629) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 16174948559) (lf 141303419363561)) (node (node (lf 101715094462613) (lf 16107044881) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 14564384921) (lf 3162371)) (node (node (lf 2214846493) (lf 119860995244116) (lf 2214846493) (lf 2214846493)) (lf 175925887369248) (lf 17114554583) (lf 3309867))) (node (node (node (lf 1237127) (lf 3211631) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 12175256455500821782594) (lf 132507057873101)) (node (node (lf 10403111059) (lf 16912523388) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 14430150867) (lf 1859795)) (node (node (lf 120407194837147) (lf 128653061865496) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 51133398278219) (lf 3178761)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 1613893) (lf 1153042465383121056) (lf 3309887))) (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (lf 11068316686594672508964) (lf 6241787981) (lf 62129856897071)) (node (node (lf 14295441557) (lf 14630469639) (lf 14295441557) (lf 14295441557)) (lf 12685090981) (lf 1531270608053633044) (lf 140754200363192)) (node (node (lf 6241361941) (lf 17047027752) (lf 6241361941) (lf 6241361941)) (lf 139100906021037) (lf 68725718605853) (lf 3195157)) (node (node (lf 30239321546787) (lf 138555109113976) (lf 30239321546787) (lf 30239321546787)) (lf 954873085387358340) (lf 1053968771877191842) (lf 3375433))) (node (node (node (lf 647185) (lf 3539325) (lf 647185) (lf 647185)) (lf 7449485359) (lf 5302214727) (lf 131407411994799)) (node (node (lf 118209782161559) (lf 12214255633) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 47834326425623) (lf 139104060407996)) (node (node (lf 2214846487) (lf 126456320278586) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 16980353237) (lf 3195173)) (node (lf 100617059360931) (lf 127007486173379) (lf 1071984270166999206) (lf 3490133))))) (node (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (lf 8486285992611741450374) (lf 8486466157489772093574) (lf 132506789404873)) (node (node (lf 1433745) (lf 1187845) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 1695947) (lf 8855513644349823500462)) (node (node (lf 7895918115861830975622) (lf 13422960712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 1540278906820018198) (lf 141304359002361)) (node (node (lf 10551816850933027127318) (lf 17047175226) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 860289795624386718) (lf 139103053717661) (lf 3227943))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 128107668906181) (lf 1630363545429098538)) (node (node (lf 1450129) (lf 14362386518) (lf 1450129) (lf 1450129)) (lf 7583703085) (lf 1728595) (lf 141303419117745)) (node (node (lf 7969714099905612644488) (lf 16912621692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424628641944) (lf 16711885013) (lf 3260675)) (node (node (lf 10805829785) (lf 138552693194836) (lf 10805829785) (lf 10805829785)) (lf 5033746499) (lf 17114521759) (lf 3359031))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 1466531) (lf 14430134467) (lf 3080313)) (node (node (lf 120409073868947) (lf 100066832859176) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 1558295504352788506) (lf 3244301)) (node (node (lf 8338730055520019054755) (lf 131956831289446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5704818755) (lf 811043) (lf 3473729))) (node (node (node (lf 1417361) (lf 3473785) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 15906480331) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 15704580202) (lf 47830433718291) (lf 47830433718291)) (lf 103366442500244) (lf 117112149942421) (lf 25502392412)) (node (node (lf 12684861595) (lf 119858981978166) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 12839492372788570325020) (lf 3473689)) (node (lf 56628540137507) (lf 56629748359235) (lf 195719646969892) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 1695879) (lf 10201636888) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 1958095) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 14362484822) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 972895731106496662) (lf 17249067257)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 1144019320927797406) (lf 1794207) (lf 3408169))) (node (node (node (lf 1613957) (lf 3506535) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 130307900137643)) (node (node (lf 3422724115) (lf 15436128358) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (lf 11584834534455804051482) (lf 136903762026649) (lf 3350935)) (node (node (lf 2617548835) (lf 128657222615126) (lf 2617548835) (lf 2617548835)) (lf 15235326147) (lf 2105565) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3506545) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 1053955576194228418) (lf 1135037413930401964)) (node (node (lf 10182981046450943836164) (lf 12214919222) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12282388627) (lf 8043744303020015894674) (lf 3080313)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 14698504347) (lf 3162383)) (node (node (lf 3020234789) (lf 131957099724906) (lf 3020234789) (lf 3020234789)) (lf 5704884293) (lf 7181459523) (lf 3178821))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 15906480325) (lf 140203907735783)) (node (node (lf 30238650327059) (lf 16912539772) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 990910679573217476) (lf 208915598639164)) (node (node (lf 14832378013) (lf 136351656640566) (lf 14832378013) (lf 14832378013)) (lf 4228309039) (lf 14832853149) (lf 3244315)) (node (lf 88859811120685952352403462) (lf 56630687948871) (lf 1612349146651181094) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 1333091880732508196) (lf 1477220814650114056) (lf 136904835670185)) (node (node (lf 927837191354318982) (lf 12214902838) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 12396576851988690042896) (lf 1657386792661942320)) (node (node (lf 1261021641035644936) (lf 15436226662) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711622839) (lf 119311441764505) (lf 17249050865)) (node (node (lf 1302679) (lf 138551887888456) (lf 1302679) (lf 1302679)) (lf 175926021685296) (lf 2089167) (lf 3522857))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 58829979623499) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 16643981317) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 6107586627) (lf 811059)) (node (node (lf 50031738707987) (lf 117657945423896) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 136903761928345) (lf 3514795)) (node (node (lf 3422871587) (lf 17047404630) (lf 3422871587) (lf 3422871587)) (lf 14161633475) (lf 2105553) (lf 3440955))) (node (node (node (lf 368657) (lf 3473779) (lf 368657) (lf 368657)) (lf 3288703013) (lf 5167996997) (lf 62129856929871)) (node (node (lf 14295408787) (lf 14228185172) (lf 14295408787) (lf 14295408787)) (lf 12416606373) (lf 51132995510293) (lf 141303956054201)) (node (node (lf 4093911069) (lf 131952670539816) (lf 4093911069) (lf 4093911069)) (lf 12685107373) (lf 68725718605909) (lf 3326223)) (node (node (lf 11611218085) (lf 136355548954736) (lf 11611218085) (lf 11611218085)) (lf 117111747289283) (lf 15504007331) (lf 3162439))) (node (node (node (lf 918828892453732484) (lf 3441021) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 5436465227) (lf 140203907735727)) (node (node (lf 87421443301523) (lf 10201735192) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973036711974) (lf 990909030104334484) (lf 140754468831420)) (node (node (lf 8117414157133615939732) (lf 116560715481146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11732412989545260630046) (lf 139103053766861) (lf 3211553)) (node (lf 100617059377319) (lf 118211393167559) (lf 128108608643271) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 110514274869385) (lf 1117020816129196200)) (node (node (lf 401425) (lf 13422862408) (lf 401425) (lf 401425)) (lf 1450033) (lf 14027432137) (lf 132507192074449)) (node (node (lf 101715094462601) (lf 16107315312) (lf 101715094462601) (lf 101715094462601)) (lf 12416524441) (lf 136903762043081) (lf 3187075)) (node (node (lf 2214846489) (lf 126458065109076) (lf 2214846489) (lf 2214846489)) (lf 1597507) (lf 14698602655) (lf 3457325))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 12175328513094859710530) (lf 132507057873069)) (node (node (lf 14161207443) (lf 2080773) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 14698586323) (lf 1859763)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221098) (lf 51133398278171) (lf 3211529)) (node (node (lf 15235063971) (lf 136354072559706) (lf 15235063971) (lf 15235063971)) (lf 46734143692867) (lf 1859683) (lf 3350935))) (node (node (node (lf 630813) (lf 3375481) (lf 630813) (lf 630813)) (lf 11879686315) (lf 6241755205) (lf 61030076833871)) (node (node (lf 14295474325) (lf 14630838362) (lf 14295474325) (lf 14295474325)) (lf 12685090965) (lf 12544200348022960848916) (lf 140754200232120)) (node (node (lf 6241624093) (lf 102266795671606) (lf 6241624093) (lf 6241624093)) (lf 139100906021021) (lf 68725718556749) (lf 3227925)) (node (node (lf 56627600613411) (lf 17047683192) (lf 56627600613411) (lf 56627600613411)) (lf 954875284410613892) (lf 6644342821) (lf 3408201))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (lf 3154468903) (lf 7449731143) (lf 140203773485263)) (node (node (lf 118208171532435) (lf 12215001142) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 188022327492678) (lf 1153060608667254972)) (node (node (lf 4228128799) (lf 128655343566906) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 14832803997) (lf 3227941)) (node (lf 127005338427555) (lf 127008023044291) (lf 1044962122311188646) (lf 3539285))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322021408760414342) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 1695889) (lf 1089553) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 16040714443) (lf 9372026984762365821102)) (node (node (lf 7896026205551489900678) (lf 14227767313) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530086) (lf 14564384979) (lf 141304359002353)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 1144019321196298414) (lf 1794263) (lf 3309863))) (node (node (node (lf 1122437) (lf 3408231) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 128106595131529) (lf 1630361895557480490)) (node (node (lf 1712273) (lf 14630469637) (lf 1712273) (lf 1712273)) (lf 7583703081) (lf 5839167571) (lf 9445818464107210014928)) (node (node (lf 7969822186296669536392) (lf 2080785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 14564368537) (lf 3293443)) (node (node (lf 10805813401) (lf 17047388244) (lf 10805813401) (lf 10805813401)) (lf 13356277955) (lf 1144034166482518174) (lf 3408183))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 129207314800843) (lf 1135039063399416012)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 14430134419) (lf 3080313)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 14832853195) (lf 3260685)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 7181492323) (lf 3506497))) (node (node (node (lf 1679505) (lf 3506553) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 14027432133) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 16107233392) (lf 30238650343447) (lf 30238650343447)) (lf 101167016476820) (lf 121510599237781) (lf 25502392380)) (node (node (lf 14832345243) (lf 126456051843126) (lf 14832345243) (lf 14832345243)) (lf 4228341815) (lf 14832853205) (lf 3490073)) (node (lf 56628540203047) (lf 47834058006599) (lf 23891312676) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 44535120453641) (lf 136905372803273)) (node (node (lf 1433759) (lf 11274616837) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 1712209) (lf 202317723713616)) (node (node (lf 18143619768329) (lf 14630469649) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 14564384981) (lf 17249067249)) (node (node (lf 12819095707) (lf 128656283091016) (lf 12819095707) (lf 12819095707)) (lf 4228358193) (lf 1761487) (lf 3424553))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 8560262138234951729288) (lf 1071986469458690250)) (node (node (lf 3422740499) (lf 15704342533) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 32437673631771) (lf 102264782405656) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455803985946) (lf 16711885001) (lf 3416479)) (node (node (lf 2885984291) (lf 131955757547606) (lf 2885984291) (lf 2885984291)) (lf 13624729795) (lf 1810593) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3359091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 1053962173398221003) (lf 1135039063399170220)) (node (node (lf 10268876947) (lf 12482723847) (lf 10268876947) (lf 10268876947)) (lf 12550824099) (lf 1744981) (lf 3080313)) (node (node (lf 1946378261) (lf 119858042454056) (lf 1946378261) (lf 1946378261)) (lf 8389107757) (lf 990912328639266970) (lf 3211535)) (node (node (lf 10773096719422698307588) (lf 136355146301546) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926090784102505085681668) (lf 7181459491) (lf 3195205))) (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 15906611405) (lf 132507192058063)) (node (node (lf 47830836371475) (lf 2080775) (lf 47830836371475) (lf 47830836371475)) (lf 34638307680295) (lf 8117540287063797563540) (lf 141304224653501)) (node (node (lf 12684861589) (lf 138550679928886) (lf 12684861589) (lf 12684861589)) (lf 4228309023) (lf 121510733455565) (lf 3522845)) (node (lf 96218610196643) (lf 98530627489893313900199942) (lf 13208364209366475784230) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 1333088032240467976) (lf 1477224663142154248) (lf 1117024664621465800)) (node (node (lf 1187857) (lf 12482723845) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 12396716465226540220432) (lf 202317723467824)) (node (node (lf 1261025489527685128) (lf 15704342545) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107875993) (lf 14564384969) (lf 17249018097)) (node (node (lf 1564831) (lf 17047289928) (lf 1564831) (lf 1564831)) (lf 175926021685280) (lf 2089119) (lf 3162411))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 58829979639883) (lf 1071985919098699946)) (node (node (lf 12013707411) (lf 16644087928) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 6107586579) (lf 679987)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 9150562459341049888920) (lf 3547567)) (node (node (lf 6644097059) (lf 126458467762266) (lf 6644097059) (lf 6644097059)) (lf 15235375299) (lf 17248788697) (lf 3522875))) (node (node (node (lf 630801) (lf 3506547) (lf 630801) (lf 630801)) (lf 4094042157) (lf 6241755211) (lf 62129856929839)) (node (node (lf 10537345173) (lf 14362001415) (lf 10537345173) (lf 10537345173)) (lf 12416606357) (lf 1531274456545771588) (lf 136904835801273)) (node (node (lf 6241394717) (lf 136350717116456) (lf 6241394717) (lf 6241394717)) (lf 12685107357) (lf 51133398294557) (lf 3358995)) (node (node (lf 774711505958748292) (lf 138554572243056) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747322053) (lf 15772442819) (lf 3293511))) (node (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (lf 3288719399) (lf 5436465223) (lf 140203773485287)) (node (node (lf 100615582834835) (lf 11274616849) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711958) (lf 990910679573102740) (lf 140754468700348)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 139103053766813) (lf 3277089)) (node (lf 127005338443943) (lf 127007486189767) (lf 128108608643239) (lf 3424597)))) (node (node (node (node (lf 73733) (lf 3457381) (lf 73733) (lf 73733)) (lf 97318121824393) (lf 114912455614601) (lf 1117024664621220008)) (node (node (lf 663569) (lf 14227767301) (lf 663569) (lf 663569)) (lf 3288719401) (lf 16174948557) (lf 141303419347177)) (node (node (lf 101715094446217) (lf 16643981329) (lf 101715094446217) (lf 101715094446217)) (lf 16711622825) (lf 119311441666201) (lf 3195139)) (node (node (lf 2214830105) (lf 128657088397396) (lf 2214830105) (lf 2214830105)) (lf 4765294659) (lf 17114554575) (lf 3211569))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 12013756563) (lf 2080901) (lf 12013756563) (lf 12013756563)) (lf 11289668611578869858322) (lf 14295916739) (lf 1728691)) (node (node (lf 120409073885339) (lf 136349643374616) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221082) (lf 51133398212635) (lf 3227913)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 4899512387) (lf 843875) (lf 3375425))) (node (node (node (lf 630829) (lf 3408249) (lf 630829) (lf 630829)) (lf 11611234469) (lf 14027432139) (lf 61030076833839)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416491669) (lf 1531274456545656852) (lf 136904768684216)) (node (node (lf 85837127663781805736280084) (lf 109963377180726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980091053) (lf 68725718556701) (lf 3277077)) (node (node (lf 30239724216359) (lf 17047715964) (lf 30239724216359) (lf 30239724216359)) (lf 954875284611965060) (lf 23891558468) (lf 3424585))) (node (node (node (lf 647199) (lf 1105925) (lf 647199) (lf 647199)) (lf 7449468971) (lf 14027448519) (lf 140203773485231)) (node (node (lf 118209782145171) (lf 12482723857) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 188022327492630) (lf 17249067199)) (node (node (lf 2080595991) (lf 131953878499386) (lf 2080595991) (lf 2080595991)) (lf 140200551866527) (lf 16980353229) (lf 3309861)) (node (lf 127005875298467) (lf 127008023109831) (lf 1071984270166769830) (lf 3359063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ba4f0c0fb0a19 0x21724f1c3ad0752 0x1ae4363884f10fa 0x279e398887493cb) (w 0x1d3c04049e98dca 0x1c7c436874e93d7 0x79c4f6c0070102 0x18fc03a49ef83ca)) (q (w 0x21ac3f449f18c82 0x27d642e86c493e7 0x27e63ff89f78e72 0x17824f9c9f30f2d) (w 0x21f43d249fb838e 0xbd44ffc85d13fb 0x21ac38d4a018d96 0x1d02501c0070fd2))) (q (q (w 0x281e38d8a0590d6 0x282e0038a0980c2 0x17b2506c71b000d 0x1c843a14a0f8ca6) (w 0x28463a7874380c2 0x18dc137846500e9 0xd744f84a138c62 0x285e2ba8074942b)) (q (w 0xbda50cc5d10d81 0x1ccc40f4a1b81d6 0x136250fc5df143b 0x212c4154a21818a) (w 0x27ba512c7ab1447 0x217a513c0f301e2 0x1bca514c81b10e6 0xa6404a4a2b88ca)))) (q (q (q (w 0x20c643e8830945b 0x17043114a2f90de 0x3140e382e89463 0x1fd440d84db0bc6) (w 0x28d62e086249467 0x28b251bc2470c6d 0x9d411b4a2d8916 0x1c7c2e1800684eb)) (q (w 0x118c5154a398e42 0x28ae25486b888c7 0x1b7251dc0d509e1 0x28fe3868a3d8a66) (w 0x178a520c5bf0bc1 0x21f44124a438796 0x171c32e85ea948b 0x1aec2864a4787da))) (q (q (w 0xfe4304851d0bfa 0x292e38b86d89493 0xc541854a4d8c06 0x19b43574a4f8582) (w 0x12ec288850c94a3 0x295625484da94a7 0x12bc52bc3ed09f9 0x296e1fc85fc94b3)) (q (w 0x1ccc52ec8650d9d 0x1f8a530c7e114bf 0x297c3c847e38e6a 0x294e1fc8a5294bf) (w 0x298e302866d0bfd 0x1ec2532c2b30d71 0x216c3c247b18e72 0x1f8442588648f0b))))) (q (q (q (q (w 0x29a62df85e294cf 0x2184535c863108d 0x29be51486ca94db 0x291442e4a718bc6) (w 0xc7c36f4a738bd6 0x29de43987f494eb 0x29e640f884b0ff1 0x1cd43fd4a7b89b6)) (q (w 0xb04188830a8ff7 0x29fe42f86c894fb 0x2a0e3fa8a818e5e 0x85a542c9f70f49) (w 0x223c011801f14be 0x2a263978826950f 0x2956012802114a9 0x217c545c87310e1))) (q (q (w 0x2a3e36786e9151b 0x13b2548c66d0e05 0xc445434a9387aa 0x2a563998790950f) (w 0xc2254bc34b0dd1 0x136a54cc2c1062a 0x7e44554a9b894e 0x85c20a888f07d2)) (q (w 0x1fd4397878d0fba 0x227c44d84a709b6 0xc5436e85250a5e 0x8c010801f149e) (w 0x8454d488f804a 0xd6419f489b804a 0x2a7630182049537 0xcfa3b5c86d0ed5)))) (q (q (q (w 0x185453a4a9f8586 0x1cc443086c69543 0x1f0a552c7c31547 0x2182553c86110c6) (w 0x21f43df4aa98e62 0xf5c27647bf8f4a 0x2ab630786d89557 0x219c557c8170ecd)) (q (w 0x2ace32280749563 0x1b7255ac8731035 0x180c36c4ab7862a 0x2aee38688bc9573) (w 0x29f255ec2950129 0xfe42fc4abf83f2 0x2b0e55a878c9583 0x223e52781d9111d))) (q (q (w 0x2b16164837b067d 0x17c2563c1f90bf5 0x2b2e1f48ac98b7e 0x2aca566c5bf0bd5) (w 0x8c5344ab38c86 0x29ec5214acf804a 0x1e3e431878e9487 0x2b223cac7370f29)) (q (w 0x27d64fa8739104a 0x1b7a568c1450685 0xe9c2014ad3862a 0x228c2c888bc95ab) (w 0x2b3e56788aa95af 0x224c0708abb111d 0x1d52447cad701d6 0x2a1a396c0810e5a)))))) (q (q (q (q (q (w 0xb04187830903b2 0x2a1e1a586e68eab 0x171c55dc3e90bd5 0xe042ca809495b3) (w 0x1d54442887f0706 0x223c45a80e1117a 0x1d5656b80eb1126 0x86a447ca451031)) (q (w 0xc8451e4ad7854e 0x2b6e43e87fe947b 0x13f2401c8631005 0x7641854add8ffe) (w 0x2b8644d88a295bf 0x1fe4399881f0bc5 0x2b9619086da95c7 0x1802573c3210db9))) (q (q (w 0x7fc1854ae987c2 0x2bb642587e095d7 0x226a577ca8309b5 0x7c41854af19506) (w 0x2bc6578889e95e7 0x285a57ac3f70bf1 0x10c08c4a178aee 0x2be633886ae95ef)) (q (w 0x193257dc46b07b9 0x2bf623780750b02 0x2bfe33881fd0bf5 0x2aca580c1f90455) (w 0x2c0e37b86f50b0a 0x2c161d4846107b9 0x1a3f2c86b0fc9 0x10d45054a07940e)))) (q (q (q (w 0x150409881350872 0x2c1e11882350a86 0xf2c2ef8a7909ad 0x2c26540887094f3) (w 0x27a440e4b0b8dca 0x1362587c5df161b 0x1b92588c8670ff6 0x13f2589c72f10e2)) (q (w 0x1c745064b1587d2 0x2c5e53d85de941b 0x177a58cc27f046d 0xf2c2ef4b1b94de) (w 0x2c7e3628920963b 0x17e2590c74100c1 0x1c1c5284b238c1a 0x2472528c0a7014a))) (q (q (w 0x194432987030e0e 0x2c9e0e38a40964b 0x2ca61058019080d 0x1b2c49083190a3a) (w 0x17bc412873910ba 0x8b432881d907c2 0x184c3578227085a 0x2840438085118a)) (q (w 0x17be2f480a7014a 0x1844595c31f0459 0x27ba596c0a50142 0x221404b80e301ce) (w 0x143c48640e39182 0x17ac598c3e9165f 0x1bdc27382e89667 0x20c1c283590586))))) (q (q (q (q (w 0x2c9449444e7810a 0x139e0e3831109ce 0x1932592cb310be1 0x2ccc32886ad09ce) (w 0x29c052806700ca 0x1b2c42e8739104a 0xf2c4848b2d1242 0x71c1dd85ef120a)) (q (w 0x2c92273c9190b82 0x2094273822503b2 0x284365885d0e72 0x24245968921014a) (w 0xeec2f789050796 0x139e48c85c1038e 0x17b42f7c9f71049 0x170427385de93ef))) (q (q (w 0x24a2273c81b1232 0x2ca2273c4e70e1e 0x89c116842d0632 0x214462851d0c2a) (w 0x29c05280a1010e 0xf2c2928908964b 0x2c94596c9051653 0x452592c3bb0bd2)) (q (w 0x1c02483cf018e 0x38c38d873d0fa6 0x23f438e87210e52 0x1de43bd877f11ea) (w 0x8940e7831d0622 0x1164205847704aa 0x1a440ec81ad073e 0x1d9c2f685eb0d1e)))) (q (q (q (w 0x1cc439a8825108e 0x217443088670e72 0x177c59289210d8a 0x221405280a1012e) (w 0x83440d81c71182 0x1704273891d0ca6 0x1d6406640e39232 0x139e08b871d033e)) (q (w 0x1c206871b022a 0x1adc0d882b90a02 0x24341df80eb05f2 0x149c287890511ea) (w 0x242446088850a46 0x188c58c86268e7b 0x1c6c3cb80070742 0xae40e787790e3a))) (q (q (w 0x1aaa58cc1b1056a 0x1943368a510c9a 0x294605380a500ce 0x129c592c0eb0a01) (w 0x10b447a890d07c2 0xf2c48285310a2e 0x1ffc3b3873d8e7a 0x219c39c87350f4a)) (q (w 0x7e447e86cf10ba 0x284303822703b2 0x24541dd80a7014a 0x1cf2598c1c701c6) (w 0x294050822703b2 0x1cf61dd81c7014e 0x1c9c0f587290f0d 0x12cc17b80070502))))))) (q (q (q (q (q (q (w 0x1ca646088850d6e 0x28160308a050f01 0x95413d815303d6 0x1a5c3478115022e) (w 0x1ca4280840b081a 0x23044428097035a 0x95434b440d81d6 0x1adc2808b190816)) (q (w 0x2434075840d05f2 0x2424293850f11ea 0x241458e83c9077e 0x2304442873d0c1a) (w 0x834419881b0b82 0x1ce43ff87a5122a 0x2184398884710ba 0x1b1443387350ece))) (q (q (w 0x1ca61f08500881b 0x1cf612c82550729 0x1c7a508ca110101 0xc441124b1990da) (w 0x247420688fd03f2 0x246405280a11662 0x10360718915038e 0x24a2598c5c10bbd)) (q (w 0x206c5984b3394a2 0x2caa206c40d1232 0x245420689210c16 0x71c05280a101c6) (w 0x1036535876281c7 0x1ae2535c7050de5 0xd644808b2b856a 0x31c0648a0a966b)))) (q (q (q (w 0x2cde4608885012e 0x28436b87290859 0x14a448484a7014e 0x2cee29789049673) (w 0x1b9c4924b299652 0x136c06282e6967b 0x2cfe2e084a714ca 0x24642e08b290bbd)) (q (w 0x84c08c4b299036 0xf342ef4b418736 0x24125a2c5c11687 0x17c25a3cb1d0a2e) (w 0xeec27a4b4983c6 0x24642e08b469697 0x206c4868b2f1212 0x1bf638a86fc965f))) (q (q (w 0xc4c1748b3511f9 0xaf435c4b358242 0x2d361a286e6968f 0x2a406f8b4f85d2) (w 0x1d0438e871b000e 0x2cdc26c855f00c2 0xf14482853111ea 0x18c44485df163a)) (q (w 0x17044608885012e 0x2d464848b45094e 0x1d04030819f1681 0x1354003871b0e3a) (w 0x23044428097078a 0x1bca5a0c1c9039a 0x2d042ef4b538e2a 0x1d9c43087310f86))))) (q (q (q (q (w 0x23d436588670e6a 0x1ae415e8345166a 0x2d4449283591202 0x24242538a65168a) (w 0x248459785c110a2 0x23e40e681c91652 0x1fd440d887101c6 0x2cda5aac919038e)) (q (w 0x2d1459884d9078a 0x155c2a78910966f 0x1c6c38e874100c2 0x2e405a8007089a) (w 0x37c1e280170152 0x15445aa82e91466 0x249459a88f5166e 0x19c031888916a2))) (q (q (w 0x23044428097010e 0x17042538a65038e 0x2cbc40d8909168a 0x38c47c81cd0392) (w 0x24643fa885110e2 0x1f0c3b38b409467 0x218443387310e6a 0x23d406f80a90d96)) (q (w 0xd1448284d90a62 0xb9c17183cb018a 0x2d145328a33167e 0x18c4448909094e) (w 0x1fd40e389190b82 0x38c47c88511036 0x28ce5948921165e 0x464003819f1411)))) (q (q (q (w 0x148c4828043077e 0x7344608885012e 0x1afc27a4a098392 0x12cc5a34b3785ce) (w 0x36c50488f4967f 0xeec22e8b37018a 0x42259bc551038e 0xb9c09182c70582)) (q (w 0x28404188c501b6 0x2cdc2ef4b418146 0x219c39a8767167e 0x2cf41ac89010d96) (w 0x214440d89190b82 0x28cc594892110e2 0xd1407188f9165e 0x3ac1b382f6966f))) (q (q (w 0xacc16088fd168f 0x105c22c8a0896a3 0x202504c043082a 0x7643a78219053e) (w 0x1c38f830b0e42 0x23f450483e307ce 0x454082817b01d6 0xb9c06280d50232)) (q (w 0x148c482804316a2 0x23141ac8901167e 0x230444280970106 0x1ce43d281c90b82) (w 0x1ccc3f0879110ba 0x219c39a876710ca 0x13e45a088f50d96 0x1bac492471f838e)))))) (q (q (q (q (q (w 0x24641a28b370e3e 0x38c47c887110a2 0x28cc5978b291242 0xbe410881148e3f) (w 0xb0406288fd01d6 0x1c7c17182eb0566 0x1ce439a87a50ece 0x23d4365885d10ce)) (q (w 0x38c47c81c71682 0x2ca44908b2f09f2 0x148c482471f9466 0x1d3e08a87218086) (w 0x177c372845d00c1 0x28323c8c5c106a2 0x1c845194a098962 0x1e42390c0e311f2))) (q (q (w 0x177c37383bf140e 0xf8c20a47918b82 0xf242ef4a07877e 0x1c743a08061166f) (w 0x1c7650380070e36 0x4640cf8523120a 0x3143a780e50e42 0x17044608885012e)) (q (w 0x7240e6881b1232 0x219439987e11466 0x1b2c43387350ece 0x248459780e311f2) (w 0x139c38d47219652 0xbe4003874f0422 0x23f425884b301d6 0xba415982c114ca)))) (q (q (q (w 0x170446088850e42 0x72442881c71232 0x1ce43d28a33099e 0x219c39a876710ba) (w 0x2cbc07188f90d96 0x1052273cb291242 0x13ec10885711696 0x244417b82f5124a)) (q (w 0x12cc25783670f22 0x1afc1618a651202 0xba447e89050566 0x23d406d83130a56) (w 0x2304442809709ce 0x206c0e389190b82 0x7240e6887110a2 0x217439c87a51466))) (q (q (w 0x1b2c43287330fc2 0x2cbc07188f90e3e 0xe52273cb291242 0x24041b382f5041e) (w 0x71c59a83590d6e 0xc4c47e82d3068a 0x1ce43d285c1167a 0x218439887c310ba)) (q (w 0x245238dc3450d96 0x1c0c328866d0bda 0x83c494891d0e0e 0xe5c1cd8365054e) (w 0x2414021871c8e43 0x221404b819f0a46 0x71238ec5c11182 0x1c74390474183fe))))) (q (q (q (q (w 0x24941ac8901167e 0x73440d85c10dce 0x217439c88250392 0x1f8443087310f86) (w 0xd1436588650e66 0x1c7c273871b11ea 0x2ca44908b2f1466 0x214443880e311f2)) (q (w 0xfa42f840e39232 0x1c6e54080e289cf 0x1c7618a82c105c5 0x245238fc9e71039) (w 0x1844305891d141e 0x284112822d03b2 0xad417b4721814a 0x1c6c28c89208e63))) (q (q (w 0x1d9e38f86e68e9f 0xd6449287918bbe 0x1f8648c85c1068a 0x206e08a80431675) (w 0x1f841dd8b391659 0x3ac40d80c505d2 0x71c161874f121a 0xc7c47c88010ec2)) (q (w 0xc8447a831511fa 0x1c6c49080e30e5e 0x1f8628c890c8e9f 0xd9c15a82f701d6) (w 0x23f447a874f1202 0x1cbc3d383150642 0x1d3e38d892101c6 0x48c47a8b510fc1)))) (q (q (q (w 0x23f41b382f701c2 0x28417382b30582 0xe4a091c1c70146 0x2a72109c1190426) (w 0xa9c06f891d002a 0x84c08782190a4a 0xd941c587050db6 0xd8c527830903b2)) (q (w 0x3ac17188fd068a 0x42c40d8b5101c2 0x231403280631112 0x24340e380850106) (w 0x240409180c50a32 0xf2c58b421391f2 0x242448284a70fc3 0x84c47a852d0a6a))) (q (q (w 0x48c0628519121a 0x17040e387211202 0xc241bd89288247 0x206c07080eb11fa) (w 0x1464486853311ea 0x48c16182e7018a 0x24843a7872111f2 0x1e9c3e088270e36)) (q (w 0x38c39787610f1a 0x38e48c85c1038e 0x129c1e58a7b0bc9 0x14bc29289051212) (w 0x84e40c85e08247 0x1b022f2c7370f91 0x29bc2f047218bb6 0x24643a7c5c10e6f)))))))) (q (q (q (q (q (q (q (w 0x1f262e085e08ec3 0x243240dc0e31232 0x1bda091c5190246 0x7fc30048618ad6) (w 0x28ce25389e493cf 0x24642e080e30245 0x29ee25384d88247 0x2482540c31f0db5)) (q (w 0x31407187610246 0x1d861f48adc8247 0x17ac41287390425 0x180c328891507d2) (w 0x29c05286b10d5a 0xcdc0a34a9d8b82 0xeb400b854f0d82 0x13d437b83d90752))) (q (q (w 0x1c2c54e864d0ae2 0x19c03280631112 0x48c07189190106 0xc645804a9d920a) (w 0x135a56ec0a50142 0x2cb61e58b29894e 0x14bc29289051212 0x19432586f30aa2)) (q (w 0x1ccc3fc86d100ce 0x2a7448846d1903e 0x129425384af1212 0x180c48289150ec2) (w 0x206439c86d10c1e 0x38c48c85c10bc2 0x15542c589108da3 0x129c1e584d70ec3)))) (q (q (q (w 0x1ccc3fc85251212 0x1b4449285e1103e 0x2cec48c85c101c6 0xf2c26b46d19252) (w 0x2a761538690903f 0x129c1d68a650d81 0x10b448483dd0756 0xf841f489050a52)) (q (w 0x1abc48a86510bd6 0x19c444870b14a2 0x24a405380a50142 0x206439c884f104a) (w 0x170407186d10bc2 0x18e435646d19232 0x294605380a50cce 0x13fa532c9f909fd))) (q (q (w 0x2a0c53d4b2f81d6 0x2ce656d885c966b 0x299259dc3cb1209 0x201c27f4a65894e) (w 0xf8421547358e6a 0x78c26b85f10776 0x28430489150b7e 0xa9c10c4b3d814e)) (q (w 0x2cf440f8904967f 0x1ccc3f9882b0db2 0x13fc3ff88050e72 0x23f447a88f901d6) (w 0x129c55b8321063e 0x243448485510b5a 0x2cea399c5ad0dba 0x135c1f083bb0856))))) (q (q (q (q (w 0x1cbc3ff87f509fa 0x1b2442e885f0e72 0x2842d487331242 0x24342538551014e) (w 0xf7421647339212 0x23140338889080e 0x2cee05380a1010e 0x2cf6400887310a1)) (q (w 0x2d0600a80170bb5 0x213e39c884f0d71 0x2d2e40388170f59 0x2d462df81e50bd9) (w 0x1b2a5aac5d10c5d 0x218c4144b119622 0x1ea643187a89053 0x1ae42f68a8910a1))) (q (q (w 0x78c2f64a8983c6 0x182428e843096af 0x1fd440f4b5987f2 0x180c357472f8e5e) (w 0x1fd605380a50e22 0x24a25adc52115cd 0x1cce3998b5d8b22 0xc925a0cb410d81)) (q (w 0xc941734b5f81b6 0x2d8e328870296c3 0x2d8c3484b6586ca 0x176451b4b6386ca) (w 0x194c2e385ea946f 0x2da62bd873296cf 0x2c2a5b5c7950435 0x36c0954b6d8aa2)))) (q (q (q (w 0x2dc643e884296df 0x24925b9c5bf1691 0x2c2c4904b759616 0x2da45b6892496ef) (w 0x2dee2578b2e96f3 0x159c573891111ea 0x21bc39c87ff0a4a 0x24845ae890d0e66)) (q (w 0x2da449286e516f2 0x2ada39cc5ad0aa2 0x2de449087330a4a 0x1cce2d6873911fa) (w 0x1b0239cca2f0c49 0x20ac2f54a2f8582 0x20ae27e88051096 0x29cc3624b6987d2))) (q (q (w 0x2de61f4850094e7 0xbd23a8c7510101 0x17ca5bec2f7144e 0x1c6c3e442f385e6) (w 0x1cbc42f471b9232 0x642664b7f8d8a 0x19dc40d4b81802a 0x2e161f48acc9707)) (q (w 0x2dfa541ca8309ad 0x212c4244b878952 0x2e260f985fa9093 0x2ddc5c5c70d1251) (w 0x2e3e42487c4971b 0x20125c8c3590709 0xf2c2094b939446 0x2e562df8b1c8827)))))) (q (q (q (q (q (w 0x1eba5cbc0bf028d 0x2a1417d47af8f96 0x1f7e43187de950b 0x20723b1c8630ec5) (w 0xb24360481d90c6 0x1a3c58988449733 0x135c4f487f69627 0x1aba5cdc3cb13d3)) (q (w 0x218c3fb4b9d8e2e 0x2e7e15386968fef 0x135a5d0c37b061d 0x21ac41c4ae395c6) (w 0xa401684f49073 0x1ae459e84fc9747 0xa40b78ab2974b 0x17ac44785de974f))) (q (q (w 0x11361d4844c911f 0x1d3250fca1f10a9 0x2cf4597474d90d6 0x5942a74b2b9656) (w 0x16fc2e089c2967b 0xf2c50f8a2a9753 0x12ec28984f0943f 0x2eae28c86d89457)) (q (w 0x13ca40fc4a9103d 0x1aba5d6c029005a 0x1c0a5d7c2ab0cea 0x2af25d8c67506fa) (w 0x214435c4abd807a 0x2ece3088a8090a3 0xad45dac36705e9 0x29e62df8a78976f)))) (q (q (q (w 0x37a5dcc34b12f9 0x2eee17382e302de 0x13f25dec70b0db1 0x160403a4bbf88ee) (w 0x160c03a4bc18afe 0x2ce42814bc38b0a 0xe1a5e2c3e90d8a 0x192a1c3c389011e)) (q (w 0xc3a1c4c07100de 0x7e41834bc783fe 0x179c2e183ce9793 0x21ac3ea4bcb8bc2) (w 0x2d060608b408fab 0x191e32380730c91 0xd0c19e81651425 0x2f36070830c8c93))) (q (q (w 0x1a443738a8b1089 0x2f462df85ec979f 0x266a5e9c6b30a01 0x2dc44124bd5895e) (w 0x2dc6247842a904b 0x28d25e9cbd30bd5 0x130c3604bd7845e 0x2f6e161833c97b3)) (q (w 0xcf25eec2470679 0x21c43734bdf84be 0x3ac499487190e6 0x2f8e125833c97c3) (w 0x2f9630a85350dc1 0xcf23e7c86d0f9d 0x9dc17a4be7848a 0x216c3e84be984f2))))) (q (q (q (q (w 0x1f4e40a87d28fa3 0x1aba58ccb19000d 0x217a5f5c6a908d2 0x2fbe3638bed90e2) (w 0x13f2551caa3108d 0x20543a44bf1895e 0x1744300474980c2 0xa1414182f497e7)) (q (w 0x2f4e1f48bd297eb 0x18ba5fbc2630495 0x1d340404bf9887e 0x18ec31e80748e9b) (w 0x2ff6257899897f7 0x20ca5ffc191067d 0x12c095483390e6 0xfe428b84289803))) (q (q (w 0x20de42588369807 0x18ba602c04b0861 0x301e22385d10cf2 0x2f22604c3ff0c01) (w 0x9741584c0b8592 0xadc0e785e084bb 0x1ca42ff4c0d8d6a 0xbec17b81d90d6e)) (q (w 0x217443e87a50ffe 0x2c12394c0eb0d92 0x118422647a5805a 0x75e01581d6889b) (w 0xf621efc02d07bd 0xb41ee43d9805a 0x81601e820487bb 0x81a105c03d0415)))) (q (q (q (w 0x2941584207807a 0x42601d81088563 0x822101c03d0405 0xec0834209807a) (w 0x41601d8104820f 0x28b2081c03b0205 0x94413a47ff807e 0x13e01c804e84eb)) (q (w 0x6a2026c0390099 0x29415741a98146 0x37e01480de855f 0x142251c0a70945) (w 0xb41ed40518072 0x100e01f840287b7 0x1002202c03f0809 0xfc2034401807e))) (q (q (w 0x28b60168afa880f 0x294256ec60b15b9 0xfc56a4a518e0e 0x976052825c95ab) (w 0x122065c0210195 0x27c24b4049803e 0x11600f8044892f 0x1252023c01f008d)) (q (w 0x941e74495813e 0xfc601b83f0879f 0x7b21f7c03707dd 0xd40f441ed806a) (w 0x7ae01a81ea83d3 0x3320e7c023039d 0x26c0d040cd8042 0xaa604e82a88343))))))) (q (q (q (q (q (q (w 0x2a6a57dc5d515fd 0xb2c5e34a9b8586 0x2c161918be495ff 0x2d025e3c65315b1) (w 0xd44f740bf817e 0x289e0198a2693df 0x287a447c5bf111d 0x1c8c0034b418b82)) (q (w 0x1c9639280068e47 0x1a393c727000d 0x1d1c03040078e56 0x1d163a280608e57) (w 0x202030c74b00c1 0x1d5c05840818ea6 0x57e3b7815e8163 0x96a0c2c7710309))) (q (q (w 0x1e8c15f425b8f3a 0x12e63f884b8857f 0x1ae23a3c8550d71 0x215c35c474b90a6) (w 0x1ae642c86b88ea7 0x201a12dc84b04b5 0x205c4074757902e 0x1da63e587688edf)) (q (w 0x57a3b8c7cb0f6d 0x1f2c0c2415f8f96 0x1e7643e880a830b 0x1eca058c87d0161) (w 0x21cc40647a390e6 0x1ede43988508f67 0x1e023a5c8630e95 0x21ac3cb478190d6)))) (q (q (q (w 0xafe43582be8f2f 0x1dea3adc86d0eb5 0x216c39f477b90da 0x1d7642d875c8e7f) (w 0x1c8a3bec85b0ef9 0x20f4392472390b6 0x1cae41e872a8e4b 0x1c9a3e5c8150fad)) (q (w 0x20540404727902a 0x1e263de87888103 0x182003c7bd000d 0xec00d40618f7a) (w 0x236046801a8077 0x6a3dec87f0035 0xe400d402f805e 0xf601e801a8073))) (q (q (w 0x6a01fc03f0035 0x22c00d40898112 0x1f5e461801a8117 0x6a3f8c8c50035) (w 0x234400d480791ba 0x2036464801a9017 0x6a407c8e10035 0x234c00d4815918e)) (q (w 0x20f6472801a902f 0x6a425c8f10035 0x23b400d485191d6 0x2156466801a90a7) (w 0x6a42bc8d50035 0x239c00d485991b2 0x3e00780948037 0x252008c0110129))))) (q (q (q (q (w 0x220c04a40138026 0x1260188048812b 0x11a022c0310089 0x26402440318062) (w 0x11604c8044808f 0x13a018c0990061 0x9c0264049804e 0x13e0138050809b)) (q (w 0x1ef2028c28704b9 0x2204017425d803a 0xe60138038805f 0x1fc23dec8870fad) (w 0x222404a47d79112 0x1fc64548806812b 0x2032403c8991015 0x22b4407480b9122))) (q (q (w 0x203e4468814901b 0x20f240ac89d102d 0x22fc42548179162 0x212e45b8850907b) (w 0x2152428c8bb10a5 0x228442b4853912a 0x215e452885890ab 0x290200dc8b30035)) (q (w 0x1efc1ca4859839a 0xd9c0f182f510b7 0x98c31b4863856a 0xd9c1ca486b8c5e) (w 0x21ce30486de90db 0x9ac0eb487d8a52 0x220e17382e510ff 0x21ac32748a981aa)))) (q (q (q (w 0x13ec17c48bb8c5e 0x78c27dc7b70be2 0xf430048c38b7e 0xa417548c5807e) (w 0x1c40a348c78056 0x1804210861e9193 0xb1c45444218bf6 0xf5445d48a9802a)) (q (w 0x3fc18448cd8752 0xb1c26086c091a3 0x13e050804e91a7 0xb1436081bd05c5) (w 0x23660ca810891ab 0x41246ec3d70855 0x175c36048e1832a 0xb1436048e5897e))) (q (q (w 0xa417348e78bb2 0x2dcc4b848eb8056 0x205a476c95b1396 0x2ea42ef48f19662) (w 0x2f9659889d296e7 0x188a607c191028d 0x12242034c118ca6 0x305624284509827)) (q (w 0x1432083c195020d 0xee260bc03f0076 0x92260cc489090a 0x121460dc63710d6) (w 0x2fec3174c1d8126 0x91c5fd8630983f 0x308e0fe86009843 0x309614982970389)))))) (q (q (q (q (q (w 0x522613c0430435 0x3ac2814c298322 0x30b65f7884a9857 0xe52617c2470c91) (w 0x10c2618c3670696 0x18ca619c4810912 0xad417a423d847a 0x30de25784fe986b)) (q (w 0x26aa3b5c76b13d5 0x16fc3db4c398b7e 0x16fc4ce4c3b90be 0x30fe1e684d6987b) (w 0x11ec1f880070fb1 0x76410c447b806e 0x1dae3b581368fb3 0x1e744188b070c49))) (q (q (w 0x26dc33b89b8960f 0x267a620c5bf0b82 0x16fc2e0899d0cee 0x218e15388629887) (w 0x4c00780110fe1 0x182436c49119222 0x311e1b38970988b 0x1b72624c1351415)) (q (w 0x31362968c4b8636 0xd1c151823104b5 0x17043db425b839a 0x31462458400989f) (w 0x2da2629c2a70729 0xa9c34a4c558b8e 0x12d409989ec98af 0x1f543e64c59896e)))) (q (q (q (w 0x8640d681ec8f9b 0x3ec18441ed8436 0x7840ee89ec8fab 0x31763298a9c98b7) (w 0x317e48988df1421 0x1c8a630c5130db1 0x12b45064c63896e 0x1fdc26b4c658956)) (q (w 0x2bb43b24c678796 0x1acc26985e298d3 0x31ae33285f889a7 0x2cf2636c553187d) (w 0x11b41ec80750752 0x2e8c27884f50a52 0x2cf613784bd0ae2 0x118c2a780b5181d))) (q (q (w 0x2e8c59e816f00ea 0x1bdc379826f097a 0x12142264b3d8ae2 0x31be4f886f49747) (w 0x862638c0430831 0x3c01e4c738086 0x129c27f4c758026 0x31e62e089ac98ef)) (q (w 0x179a63dc51d1889 0xf0426b4c7d8796 0xa0c10a43c18956 0x17044e74c7f84f6) (w 0x26404e821a9903 0x147c1fc850c9907 0x84e42782128a3f 0x922642c4a71369))))) (q (q (q (q (w 0x171451c4c87837e 0x2c841e08b189473 0x10521e0c0c9018e 0x32408c4c898796) (w 0x323623e84fc9917 0x12e2647ca230e8d 0x452000c001000a 0x16010801f0eaa)) (q (w 0x12e605584b309fd 0x202a3aac0111095 0x1cac4084c918022 0x9e410c45618ac2) (w 0x28060f18a0084f3 0x240a649c045082d 0x30d264ac3e1082e 0x27fe0f186c713fe))) (q (q (w 0x153a64bc2010c01 0x10c20a4c998322 0x2ba60ec8ae89937 0xb2c64ec5d90d81) (w 0x3286249868e993f 0x328e26582cd0d81 0x21ca607cc0f0a9d 0x129c27e48738a6a)) (q (w 0x12bc3db4ca587c2 0x1f6e56d87da994f 0x13c2654c4b109f9 0x16fc4e54cab8a2a) (w 0x12ec28884ec995b 0x32c61f18ca8995f 0x1f3c3a181cd1795 0x32ce23083d88f9f)))) (q (q (q (w 0x7742f64cb58752 0x78c61a41dd8b96 0x32e615e832c996f 0x9ee13d82830431) (w 0x282a65dc34d0dcd 0x150409a81310aa6 0x1843f74cbd8a8a 0x171c3db4cbf892a)) (q (w 0xc639d80309983 0xce01b80330a01 0x15ec661c4bb09e1 0x29c39985ba998b) (w 0x5a42dd40a38146 0x33261e58b30998f 0x332e04f809d0d29 0x136a666ca1d0e8d))) (q (q (w 0x163c63a4ccf818a 0x1fa424a4cd18b26 0xebc241840099a7 0x31a66348c7099ab) (w 0x335e25e856709e1 0x128a644c0431911 0x120423386d90846 0x1c4c2bd84f70b76)) (q (w 0x336e150839499b3 0x15023b8c77110f5 0x1a5a66ec86f0f3a 0x140266fc09f013a) (w 0x94c11c4ce19006 0x1c5437b4ce3835e 0x339e254854299cb 0x27c04c84191205))))))))) (q (q (q (q (q (q (q (q (w 0x14342448ad48833 0xa401684f699d3 0x33b633285fa99d7 0x33be00880130075) (w 0x306a678c3d7195d 0x171c5074c1b8d7a 0x7e418c8228941f 0x12c41f1850099e7)) (q (w 0x33d60c681028963 0x13b267bc8250d21 0x33ee25d8cf98a1e 0xc1a67ec4590929) (w 0x17446354cff862a 0x333666685de98d7 0xcf2680c455079d 0x5bc66c4d0386f6))) (q (q (w 0x62c0d44cd982d6 0x1d42348d058b76 0x1bcc37b826f19b2 0x116c65f4cd98af6) (w 0x1b9c3728351069e 0xd440cf839a9a0f 0x12543e787ea9a13 0x342e55a88448f9f)) (q (w 0x2a7c1a0829117ed 0x9f40d9823697ef 0x343e551868e9a1b 0xd0a688c34b10c5) (w 0x250a689c33f04c2 0x1edc3d34d1581d6 0x3466257874a9a2f 0x346e43a881d0bbd)))) (q (q (q (w 0x10c268ec3a7080d 0x345c17b4d1f8942 0xd8403a4d2186ce 0xfb44f64d2386be) (w 0x11fc2034d2587d6 0xe4417d4d278762 0x1da43d78219022e 0x2c944028809152a)) (q (w 0x78c07583e90086 0x14045c985f09a53 0x34b606d82e49a57 0x3c43914d2f8642) (w 0x34c60f185c905f2 0x1bb2661c50f1985 0x313c4584d33869e 0x215459e87f09a6b))) (q (q (w 0x1d5c5978c77095e 0x2407582f70f5a 0x2226444800d0016 0x222469bc59110ad) (w 0x34005800906ce 0x1c1444c88950566 0x34e6242854e9113 0x282a69dc84f10dd)) (q (w 0x231a69ec3cd078a 0x1a4161832106c6 0x185436f406b80d6 0x34fe3048400918f) (w 0x1c0a6a0c5fb0c02 0xb044294d438cee 0x2c0048b2f1a8b 0x1fcc6a3cadb001a))))) (q (q (q (q (w 0x352625383cb09ae 0x352e38985a90db9 0x223418d88d90249 0x9c36b85af1a92) (w 0x246a585510052 0x16be452857b1142 0x1c4c2d785a90db1 0x16ac609842a8b5f)) (q (w 0x31140168027001a 0x242d788150a5e 0x16be389800d0016 0x1c4c2d782d30ded) (w 0xb0c44488be85a7 0x14cc4078d4505da 0x2438982d30dba 0x2c92169c00d0016))) (q (q (w 0x16fc1f487530eae 0x206456d8b2e8b5f 0x15745054889894e 0x136c59480c9018e) (w 0x171444485e7039a 0x182c4058ccd0b86 0x241e585af115a 0x2204006800b003a)) (q (w 0x1fcc2d7c4a7110e 0x228444e84a71a8e 0x1b6c36e85250a5e 0xb0444a88a50566) (w 0x2c00682d310a2 0x19ec10148898012 0x22b440b85f90bfa 0x14bc44e8d290b82)))) (q (q (q (w 0x225445286bd0dae 0x3400580091016 0x205430488ac91b3 0x2c00485af0b7e) (w 0xf8446c86d9001a 0x214425386b90a02 0x2c004831f05a6 0x1e9c53b87af001a)) (q (w 0xd9c17b87ad0eae 0x3ac16188991112 0xacc45282c1112a 0x1ae62928bac8b5f) (w 0xa9c43648898d7e 0x16bc38688be90db 0x22322d7c8891142 0x1ae16985af00d6))) (q (q (w 0xb4e2e185c51415 0x1fc22d7c6b309b5 0x146436f48898b0e 0x304e2da86d891b3) (w 0x28326a3c2a70429 0x1f026a4c5c30b8a 0xa9c6188d4b90e2 0x164445f4d4d8696)) (q (w 0x80a035c06b1a9f 0x35462fc85fd0ce2 0x212a6a9c57b09e9 0x240358d558d8a) (w 0x27926abc00d0016 0x329c3f84d59895e 0x242d285a1114a 0x1b1c42f800d0016)))))) (q (q (q (q (q (w 0x203404a88b10b8e 0x19b433a86730cce 0x24035884b0566 0x168645f800d0016) (w 0x12bc14886371a69 0x16543f880950896 0x217c2c888a50b16 0x34005806d0012)) (q (w 0x1c0c0cb82b30d7a 0x1c3c6ab85a1117e 0x1686122863080db 0x2292036c06d117d) (w 0x2c2c42848b189fe 0xa427a85510af6 0x1ac42586bf005a 0x1ae006800b0012))) (q (q (w 0x12b445f85911161 0x217456d806b1142 0x353c42b48b19aae 0x24006800b01e2) (w 0x2c0048d451162 0x2aa46ab48b1801a 0x201a653ca8710ea 0x2c4288ca70586)) (q (w 0x1a42653c009001a 0x329a69ac2a117ea 0x2d446924ca78e12 0x13fc27e880d01e6) (w 0x22943f884a90d06 0x16442c588a1012a 0x220400e806b0b2e 0x2c00488b1110e)))) (q (q (q (w 0x2fa42468651001a 0xacc38186510d22 0x288c424806d0036 0x217456d89fd10ca) (w 0x3400580091aae 0x3ac69b406b994e 0x22c6006800b0012 0x22325f4c5950129)) (q (w 0x89417b88b1063a 0x1b400d82a71122 0xd9417a81d9053a 0x355c42e89fd0566) (w 0xac006800b0012 0x22c40d04ca7804e 0x5ec0aa874d0ee6 0x1a5c1cc839508f2))) (q (q (w 0xbdc6538d350d22 0x27f42f2806b06ca 0x219442e88691092 0xacc44388811aae) (w 0x2c004806d0036 0xcd4124406b801a 0x1ae03588be80db 0xcd60ae815914f5)) (q (w 0xe5c0ab815314f5 0x116c59448b1866a 0x5541ca4ca788b2 0x1ac6a241558732) (w 0x1ae004800d0016 0x2a2632985c71511 0x2fba4fbc1e313ed 0x16f43db4d37868a))))) (q (q (q (q (w 0x27926a7c6c11a8b 0x1ebc17c4d578b82 0x10ee1d0843a9ab7 0x2eb26aec55d0dc9) (w 0x1cac3dc4bad8976 0x1b2459c85008f73 0x358638986f69abf 0xd0a6b1c5131759)) (q (w 0x25661480950526 0x13ba6b2c7090e05 0xb4014850f0976 0x359e30586de89df) (w 0x4226b4c5bf1019 0x2ce458a4d6b830e 0x35be2c588be9adb 0x2a9c1cb4d71899a))) (q (q (w 0x162c6144d738d92 0x9141be83429853 0x165c2c580949aeb 0xd9c38188070b2a) (w 0x34005800906ca 0x25644a806b00d2 0xd0a6bbc2990719 0x7dc2ff4d79848a)) (q (w 0x22b452688b29af7 0x202c1ca81e3054e 0xb9c174831f068a 0x3400580090056) (w 0x35f644a806b0052 0x35fe254855509b1 0x3400588571112 0x12a46a748898012)))) (q (q (q (w 0x2c00485870fe2 0x228442f806b001a 0x94465e4d4f975a 0xcac0db83a30a7e) (w 0x136c3f887b7065a 0x353c25284c309b2 0x222442883591132 0x1ecc42b8bad1142)) (q (w 0x3ac0868a770f46 0x494367880f10be 0xd141cb83950332 0x74004802b05d2) (w 0xa4013800d0016 0x38403588871102 0x66644a82f705ea 0xbd40cc8d7d116d))) (q (q (w 0x1c4455c4199912a 0x170c29f8cbc836f 0x86c12987b709ae 0xa9c196832b0796) (w 0xd640db88990036 0x1fdc4438881003a 0x1ecc3d187c30f1e 0x10c17483450f82)) (q (w 0xc7c4058321101e 0x1ac014802b05ce 0x12a4006800b0012 0xe8e2aa86e8836f) (w 0x161c3f881b710a2 0x29245d6889d1142 0x78c07588ad10ae 0xd14405880f03b6))))))) (q (q (q (q (q (q (w 0xb9c174831f0642 0x3400580090056 0xbdc070806b0052 0x2a2c44a82f503b2) (w 0x2aa46aa81990f82 0x2c00481990f86 0x183c40a4199801a 0x358c45283e90db2)) (q (w 0x240058ab9101a 0x2d0c3a141b7801a 0x17c42f6847d13d6 0x14fe4438881003a) (w 0x17c429f81b710a9 0x1c5c55c880d0b7e 0x6740cf88b31afa 0xe5414f82a70546))) (q (q (w 0xd14405880f072e 0xb9c174831f0642 0x1f0c43486c7116e 0x1ea43d78ab51446) (w 0xac0cc87a70f56 0xa4006800b0012 0x1c3404a419980d6 0x25445f41b7917e)) (q (w 0xac5a740958332 0x217c545806b0052 0x6dc4258a498d8e 0x2d3e006800b0012) (w 0x1a41a28c29153d 0xd9c40388bf06ca 0x24006800b112a 0x1c245a788509853)))) (q (q (q (w 0x24006800b012a 0x222204ac199117e 0xbec1cb80eb021a 0x2b9c6be8345101e) (w 0x22dc38681b705d2 0x1ea455485e50d8e 0xac43a887b0fee 0xa4006800b0012)) (q (w 0xba20ccc89500d6 0x6643748889868a 0x66603580290056 0x2d3e40780eb05f5) (w 0x22dc0db83211afa 0x1ea455485e50d8e 0xd14374887510f6 0x2eb417382e9114a))) (q (q (w 0x24015819910aa 0x1ac014800d0016 0xd641744199912a 0x1ac014802b175b) (w 0x15542c587f0997b 0x6642a88ceb1142 0xad44038cbd10a2 0x2c0068895012a)) (q (w 0x146404ac8bf0012 0x33ae1b28a908333 0x1eb46a7c75718ed 0x17fc2ca84009aab) (w 0x22846aa82fb03b2 0x3ac67585250a5e 0x22543368199114a 0x203c04a86d70daa))))) (q (q (q (q (w 0xa401582e70642 0x34004800b00d6 0x22742538d288333 0x2254292852f1142) (w 0x203c18f880b012a 0xa401582e70642 0x2c0cc880d00d6 0x215a0ccc00d0012)) (q (w 0x2540cc86d58a32 0x66600680090016 0x22fa675c0eb18ed 0x352c1ca41998332) (w 0x201c65e88511a97 0xba41a28895056a 0x202c0cc801b054e 0xa401582e7063e))) (q (q (w 0x34005800900d6 0x358c42d82f69ac7 0xba41a2889501d6 0x6c1538321101e) (w 0xb9c18f880b0332 0x2403580290056 0x25436a800d0016 0x6dc006800b0012)) (q (w 0x2c0048c2d0333 0x201c65e8851001a 0x2c006889506ce 0x2c720dbcc290012) (w 0x282a2d7c3cb0b5e 0x16bc44e46d5877a 0x215c28785171142 0xc7440780eb021a)))) (q (q (q (w 0xe541cb82a71122 0x29dc4fe85e505ee 0x217c42e8869156a 0x22643678345056a) (w 0xac65e82e705d2 0x225404a806b0052 0x240cc884b036e 0x2142086c00d0016)) (q (w 0x664425810d1492 0x436006800b0012 0x1ac014802b1111 0xbd40d6872290b7) (w 0x12b425584d30e8a 0x137c26b81530d6e 0x221c440801d0796 0x27f442f8a77156a))) (q (q (w 0x179442d839710ba 0x6dc44a86c910d2 0x2c00481991096 0x149c44644ab801a) (w 0xc92269c095033e 0x9dc154820d0a4e 0xb9c0868199012a 0x1e7c03580290056)) (q (w 0x221c00e84d30e86 0x137e65e885089a7 0x6dc61a88070dd2 0x21744fe885f1516) (w 0x240cc884b0d92 0x227644a800d0016 0xe5425584d310a9 0x1b2443485e5072e)))))) (q (q (q (q (q (w 0x212c42d889d036e 0x3400580090332 0x201c5f784de8957 0x21744fe81b7186a) (w 0x240cc884b0d92 0x137e44a800d0016 0xaa4450820f18f9 0x55c3a1879f09a6)) (q (w 0x434443801d0956 0x9dc1cb885f156a 0x179442d839509be 0x66442586c910d2) (w 0x6dc006800b0012 0x22b430382268957 0x9541518a411122 0x43445980270056))) (q (q (w 0xe5414e885f156a 0x6dc36488690bca 0x212c42d84df03b2 0x3400580090332) (w 0xaa43c287a089a7 0x6b410785bf03d6 0x12ac1e485e70bbe 0x43426f827709a6)) (q (w 0x216c1ca885f156a 0x212c36488690bca 0x3400580090332 0x184c11342a9836e) (w 0x2d82255c0270056 0x1ac014802b0a56 0x1eda269c199012a 0x252256c2b9095a)))) (q (q (q (w 0x2cbc44a44df8a2e 0x14c44464517894e 0x2b6c26988a10a2e 0x205426f88a510ba) (w 0x212c04a86c90552 0x3400580090332 0x76418e8b4e812b 0x25430984ab045a)) (q (w 0xaa440a84df114a 0x179442d8395053a 0x1b2442e886913fa 0x6dc44a80270056) (w 0x664425810d1166 0x256006800b0012 0xcb2086cb4b0a01 0x1a420ccc2bd06d6))) (q (q (w 0x81418741b78ca6 0xe041c18be88553 0xa5410244ab812a 0xef61de84da89a7) (w 0x18ba26fc28b0561 0x182c6794517891a 0x1e8638986f28f3f 0x1b72446c06b11d5)) (q (w 0x225629288918e1a 0x178a44ec37b0e05 0xc3a450c3bf0b86 0x40415448b38202) (w 0x254035800b011e 0x155427788548203 0xcfc1a286e90aa2 0x2144362885f1516))))) (q (q (q (q (w 0x1ac18a8cbd1096 0x2c3f8888d012a 0x4040a48009001a 0x1a600480690bd2) (w 0x254034837b117d 0x67c064815e80d3 0x1c8c3a285570262 0xf341e2884f057a)) (q (w 0x221c440801d0952 0x215425d8d528203 0xa45f788510202 0xc4c40785bf005a) (w 0x212c362886910ba 0x244468095062a 0x72442d800d0016 0x2ad452088590bbe))) (q (q (w 0xc5442586c510be 0x254006800b0012 0x1862080c5bf111a 0x57e215842f0942) (w 0x1fc403481011131 0x3400580091016 0x3222034c8bf0b36 0xa7c29f410187d2)) (q (w 0x316c10b8219039a 0x46407480e5033e 0x221c440801d022a 0x129c26d83c50b7e) (w 0xb4013815e8553 0xa8c0e68214804f 0x2234189809482bf 0x4cc1b5818489df)))) (q (q (q (w 0x14fe0748c76830b 0x1d0a2cdc315116d 0xaa406483c10aa6 0x78410889eb0e9a) (w 0x7344438881003a 0x4441cc42a98392 0x349414f82850432 0x221c440801d018e)) (q (w 0x216c15e832a8223 0x283444c828504fe 0x1d0c5908cbd13d6 0x35fc2ab855310a2) (w 0x17b41f5811114f6 0x295c29f82a913ea 0x288c56d8aaf0bca 0x219c4348a770f46))) (q (q (w 0x1b1442f886510ba 0x7340e483151096 0x74277880f1482 0x223404a88871102) (w 0x2c004880b0b7e 0x1a445284af001a 0x2194367859a803b 0x223404a8a950223)) (q (w 0x7450e811084ff 0x76446809504fe 0x15442bd86e910a1 0xac17484f5068a) (w 0x24035802d0052 0x217c545800d0016 0x215435c884b0d8a 0x246b787f1003a)))))))) (q (q (q (q (q (q (q (w 0x35c200ec00d0016 0xf8440a80270a46 0x217456d84fd162a 0x2c004884b0d8a) (w 0x1a445285e9001a 0x25418a801d094a 0x223404a8311111a 0x9e29786d8803b)) (q (w 0x634082402d8e26 0x4461a786e680d3 0x223404a83151859 0x34005800910a2) (w 0x1ac014802b1112 0xae38387028053 0x74456866d0956 0x2d941ca401d8052))) (q (q (w 0x1c2400d82a7153a 0x17944328849003a 0xc4440586cf10d2 0x2c00483151096) (w 0x254014885b001a 0x1682004c8bf111a 0x3112005c5d10cf6 0x183c013400d8a5e)) (q (w 0xa60758112803b 0x734035c1c91415 0x9fe07484fe812b 0x1ae520885900d5) (w 0xaa625086050859 0x75a1e0c7090de5 0x12ae17282e9063e 0xd84277c7090ded)))) (q (q (q (w 0x2f0400487d713e2 0x166e00487d70c82 0x19062e886770c01 0x5222cdc59b1079) (w 0x97c12446b982ce 0x22062bd8b5290b7 0x20f2443c165028d 0x98403648898782)) (q (w 0x22262bd888880db 0xf5c446c2d909e9 0x226613786bf0c96 0x15ec44486f70b36) (w 0x17f46b448a58d16 0xfc1dd84250bbe 0x22b600486bd007a 0x1afc2bd80dd09e1))) (q (q (w 0x22fe5378b30916f 0x205c37b87131096 0x22dc55989f11132 0x13b41dd846d07b2) (w 0x15ec44486bf0fae 0x23ae2d988b78012 0x2234524c46d07b1 0x23ac37b88890d7e)) (q (w 0x27c444c488d8af6 0x109427a8ba702de 0x1f5c47586f7111a 0x22dc2bd88890d7e) (w 0x17bc5e348998012 0x22b42da842c91d7 0x2294362885f156a 0x2234294884b0072))))) (q (q (q (q (w 0x2401f8899116e 0x2e9c35086f6914b 0x2ad445684f5085a 0x229400d86c510be) (w 0x226444685291096 0x1f5c444857b116e 0x2435f803f0072 0x22264fc84fc8d43)) (q (w 0x27c2446c0091429 0x2450948998012 0x1d60048074914b 0x2aca456c009142d) (w 0x2457e48b78012 0x284e0048b0293e3 0x2fea50ac0091775 0x243244a178012))) (q (q (w 0x29be0048bc08c93 0x2312559c0091785 0x2401f48c58012 0x2bf60048c16807f) (w 0x23201ec0090079 0x2401d408d8012 0x22600480888077 0x22a581c009183d)) (q (w 0x24617408b8012 0x2d860048c20969f 0x33625b2c00918e9 0x246374ba78012) (w 0x2f060048cee9777 0x348a5e1c00919a1 0xe7c65440098012 0x2fee1528a1097d3)))) (q (q (q (w 0xb9c60bc0b91429 0x152428384cc983f 0x1b041da80b909c2 0x32dc4bb44e18c6e) (w 0x3ac49c45079356 0x141c17a82f703c6 0x3086470830e8a93 0x30a62198d27085d)) (q (w 0xc1c18581930209 0x3c4074c2d8d7e 0x30be47a80110026 0x34e2637c0bd11c1) (w 0xadc3914c75897a 0x8c2f34c89895a 0x2140044ca9804a 0x18c4462844300da))) (q (q (w 0xb1c16285d10c5e 0x24221863480db 0x19ec494883d0492 0xd642e8806d0cee) (w 0x1b616382c506be 0x2144948b911a85 0x1b437788990106 0x1b61b082e70582)) (q (w 0x80c65bc6070c9d 0x11941d785f90c02 0x231416082c31836 0x306e16385d1058a) (w 0x2ed64c18bb512dd 0x44007801310a5 0x7dc2fd4cbd91fa 0x1bda66cc60719a3)))))) (q (q (q (q (q (w 0x2792677c89906c2 0xd7445b4cf38952 0x1daa691c6f70de6 0x15142a0818102a2) (w 0x22dc1ad86f482a3 0x606691858114de 0x318a3b5c2bb0f6d 0x5cc03a4c63896a)) (q (w 0x144c2764d2788de 0xedc60a4d398976 0x1b1c5368690876f 0xc840264c15854e) (w 0x182c53a4d53863e 0xb3c16888529ac7 0x35be39688409ad3 0x1d26b8c26f00e9))) (q (q (w 0xb8c6bec35506ae 0x5bc6b84d818586 0x18d26b8c2e705c6 0x5c06f4d83848e) (w 0xc2c26983089b0b 0x32ce4f18cb289a7 0x1b6a5edc35917b5 0x25726c3c6110632)) (q (w 0x34742194d898696 0x36c2784d1d8862 0x363616186c09b17 0x24226c7c095042d) (w 0x1e9c50d4d918aaa 0x16444864d938f6e 0x1fd633687f49b2b 0x20026cbc3ad1491)))) (q (q (q (w 0x13f42ef8d99956a 0x129c6cdc3e90796 0x14bc6ca8909120a 0xeb41ec4d9d8a4a) (w 0x36860a2854e9b3f 0x28a6d1c3ad07b9 0x38c2f04da59716 0x29ae53589249b4f)) (q (w 0x29aa6d4c5191b49 0x369c50e88770dce 0x48c25583451252 0x19c2e885d50c96) (w 0x1ccc35e85bd00ca 0x24a2535c68b1b4a 0x24546d285bd1b3a 0xecc2164a6b94d6))) (q (q (w 0x162c4884b3b9676 0x175c3eb4da78aaa 0x13d409180d50bb2 0x17443018b329b57) (w 0x2e72599ca6b123a 0x1ac25cec0a7014a 0x1b445ce86290e2e 0x29c0528da9121a)) (q (w 0x18a6535891d1b4a 0x23d2368c4a716d1 0x1464299890d0202 0x16f42ef88210fc6) (w 0x36941e58b33122a 0x2474314861111f2 0x183c59d462994d6 0x368c31489050a3a))))) (q (q (q (q (w 0x29c05080671212 0x2ccc535891d1b4a 0x2c6a314cda50a4a 0x18a449083bb0b7a) (w 0x176406a87d694d7 0x2cce55a85de9637 0x162c2918d911221 0x1b1442f8a8b0dca)) (q (w 0x24840428083010e 0x18a45bb4b3b8c52 0x13d42e8812296d3 0x155458a8909122a) (w 0x2b6c2c58911095e 0x164448686c510ba 0x21c59d890516d2 0x248435d80850106))) (q (q (w 0x1d8458541238c52 0x1aec09184ed1212 0x2402091c6291242 0x29ac0914b3b952e) (w 0x29ae6b686c48247 0x1ab2091c1231251 0x148c6cf4b698b66 0x2e762ac86e496ef)) (q (w 0x48a6b6c1450681 0x6741cb41238e66 0x1ccc6d584ec9b23 0x19c5bb8da58d76) (w 0x18a445f892096ef 0x2c6c48c8da50776 0x36941d68b7709e2 0xe5258dc7330d76)))) (q (q (q (w 0x23d41a2827f17f6 0x136c22e80cf05c6 0x25c44280c514f6 0x22c425386bd1182) (w 0x1f5c1738b1b1212 0x1c6c32d83650bae 0x874110891d0612 0x17b4102820b0c26)) (q (w 0x1af404281d90386 0x217c53b8ab50bd2 0x2b6c52b88690bca 0x219451184a710ba) (w 0x248458d89090d8a 0x13ba105c5bd0c52 0x21404183111722 0xe3409189250e66))) (q (q (w 0x21404182250622 0x252110c0a50142 0xd9411088f91162 0x24344608097110a) (w 0x2c6c48483c5079a 0x175c3eb80a9038e 0x24a2110c0e30bb2 0x2cbc47a471b8e12)) (q (w 0x2940508225063a 0x1b14253885d15b6 0x248458d8909121a 0x294449447d78c52) (w 0x48c49287d70c32 0x38c0e386290bd2 0x2904110830f11fa 0x2ad435e85bd0bbe))))))) (q (q (q (q (q (q (w 0x21a42f2885f14ee 0x82c31489210d8a 0xecc203420b921a 0x2c6c63b89088443) (w 0x10b4215820b01c2 0x19c6d180a70142 0x2434362885d15b6 0x88431489211636)) (q (w 0x2412105c0870bd2 0x217456d820b162a 0x242448684a70d8a 0x82e31489211636) (w 0x28521d9c3b30805 0x82a201c2e70166 0x16f439b420b96ba 0x174407186291242))) (q (q (w 0x28a105c20b122a 0x48c492820b0e36 0x82e39986f28247 0x2b6c597831511f9) (w 0x1b02314c4a71032 0xc54160806d182e 0x20c2f381c71722 0x220a036c123010a)) (q (w 0x3145f982c103fe 0x136c30583e111fa 0x1fec36d84fd165e 0x2064410862915b6) (w 0x24546a1867700da 0xf2c2e085bf1232 0x243448484a711ea 0x2e04441406d920a)))) (q (q (q (w 0xb0426d86c1018a 0x18a45c887fb15ba 0x192c2ef8d431042 0x20c03280670796) (w 0x24342538123010a 0x18a648287f51212 0x1b43148d9d1229 0x23d4494858b0dee)) (q (w 0x1464292852f0a66 0x1b610587330146 0x18643608311183d 0xf8452882c1085a) (w 0xeec0e380e311fa 0x177c5208b2f09fa 0x217c42e8ab515b6 0x28447a85370d96))) (q (q (w 0x29c2c880a30246 0x21c2c58911095e 0x24846ca8083010a 0x28648a85bf00da) (w 0x2842988d9b1209 0x244425780a31212 0x20c04280870b16 0x28648a85bf1b2a)) (q (w 0x2842918a6b1209 0x162c48884af0146 0x36540418085010e 0x2860368921122a) (w 0x2e42071cb630729 0xb9a105c0850106 0x7e464381d709c2 0xdec0ff82fd0602))))) (q (q (q (q (w 0x350c33b8bf30416 0x206c091808500ca 0x2ad456d84fd07c2 0x284365885f10ba) (w 0x12bc03689210146 0x214043858b1222 0x1ccc37b8d950106 0x286124863680db)) (q (w 0x1b638d806d1251 0x2432105c34f0729 0x2e3449242fd96ba 0x10c56b430180da) (w 0x1b46d3892489c3 0x14de0418085010e 0xd2c5f743018602 0xc0618089288c53))) (q (q (w 0x95e37382570d21 0x24a238dc34f17dd 0x132436047338b16 0xe340df83428faf) (w 0x206e0708a988feb 0x4b41a28ac51675 0x1d844888ce70746 0x21404180870b16)) (q (w 0x2a2c494806d124a 0x23d459788fd0f66 0x2b6c42f82fd094e 0x129c397412d90ba) (w 0x24041bd8a988e5f 0x319c43a4919952e 0x13fc47e80e11232 0x1d843978801165e)))) (q (q (q (w 0x1b4492852f120a 0x28c17e84a711ea 0x4b458f89290602 0x24142538b7e825b) (w 0x28c29989210a62 0x4b629b8d95025a 0x2a0a17ec73b1925 0x1b45ba4301894e)) (q (w 0x4b6096870d1242 0x2fea29bcb830c01 0x1d84096472f8542 0x1b7a096c06d124a) (w 0x4b449447618636 0x15741e384d6825b 0xd442af86e8878f 0x29460c184fe9233))) (q (q (w 0x156447c80431b1d 0x1b9c65b81d902ba 0x1ab435786010dca 0x39448a83e10cda) (w 0x13fc58a84fd1962 0x21745458a9515b6 0x19c362885f10ca 0x29404b8065110a)) (q (w 0x149c47a81231182 0x14944908523120a 0x1b449280a70b4e 0x2140438911095e) (w 0x28c287890d0106 0x2cfa032c12d1212 0x7640fc88f90086 0x2ad4091853680cf)))))) (q (q (q (w 0x241458a891510be 0x2b6c27e83e10a46 0x149449086c510ba 0x24340428911095e) (w 0x143c04380830b4e 0x19c09689090146 0x2cbc58a88fd122a 0x219442e8a9515b6)) (q (w 0x12bc032891d0d8a 0x21404180871222 0x148c482852711ea 0x143c48685251242) (w 0x1ccc09689090146 0x234c0a4833e80cb 0x2a2c37383450586 0x1bfc2c586c510be))) (w 0x48c04180631252 0x2494032812d1212 0x194386892100da 0x639252))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14757800630218742456355),(2,18790686725),(3,15089733908562725355524),(4,139101912670352),(5,1062978720179380399),(6,140754200355017),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,140754200436937),(19,140754200363209),(20,10330568524683647590420),(21,1148557009375576254),(22,139104932921545),(23,106663500726279),(24,213310087823369),(25,188022327492615),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,145138219417609),(35,145140367032329),(36,109961364504713),(38,92369178460297),(39,13423149193),(40,16107577515),(48,15089778950057228369924),(49,1532049),(50,2097297),(52,963855542610223250),(53,59152735088804767226433648645835374596),(54,2072721),(58,112161730035856),(64,14942214005766452543494),(68,106663500832914),(69,106664373272722),(70,113812473921682),(74,1541626550355567458638367574507524),(80,589330491430581521023703023778),(88,124824616366432827151122451),(95,128658296758419),(101,1243008891927830546),(102,1243039678521843730),(111,954848893111279762),(113,111232982473814758109184048),(128,99135717629538678218235929),(129,819742003801809042),(130,963857191877664914),(131,117659959230615),(132,963870386419851410),(134,1400667318371532822),(136,25502392365),(168,470965917450381615364382445435432260993030),(170,175926021586973),(175,162730741145638),(192,1153060609002528912),(194,15975290227836303171606),(204,11584825526704914251795),(208,1297054836638056472),(212,88521290514584),(219,1657386792460804144),(231,1315075283132653602),(235,94569275629730),(238,1612349146650714147),(244,10846928735012546469922),(245,10847144907794660253730),(246,732949363068065809792615391240),(257,819750800968704162),(258,1035923583082487970),(259,1035927981128999074),(260,1035927981531660455),(261,1441220604396437549),(265,53881573097508),(272,1035952723227951303),(286,8781713157803979694253),(299,14021182889409192509485),(301,1914088669464338473),(302,106663500726277),(314,1342104578082299938),(316,10920756244253853925384),(317,1333126515751460872),(319,1540278906819698713),(340,8892371085556134215816),(343,97318457409704),(344,131953275027628),(351,14351828127814655426578),(361,245135098992517561557031370756),(377,108202919603114775992000535),(382,117277905927059490474360856),(384,544986138285875268),(410,1531271707766530077),(451,139650796044470),(452,131957302050973),(465,1711436583985127484),(473,1035952722691031239),(475,128658095947979),(478,12544168821175697825812),(480,140204713017564),(483,12544348966810664149065),(487,11953868503918762827842),(492,112163609419970),(493,116561655931074),(494,116561924366530),(495,116561924391109),(503,12027664488512367419458),(504,12027736546106405347394),(512,963883583378350274),(513,7822248247451828027543),(514,1035945575865450695),(515,1035945575865442498),(518,3023129),(521,1477227412391010374),(524,180333329285137),(528,614090803816416128959495078054),(541,12175256455500821782597),(550,128656686538949),(561,140754468577483),(573,252562438029986288850331385860),(586,1513254010252525640),(587,1513271052884099148),(593,1080978823360118984),(597,9187325323305381281940),(598,1878054926387961875),(600,1540278906216013846),(604,188022326992915),(617,69520023853916902279889046),(623,131954214576300),(624,10920981438528873594905),(627,13208332681419566948390),(631,140204712886460),(637,8458651263486426389876372696088614),(643,767592345487607791976542822441),(651,1062978719843999946),(655,8523364151435908554902),(671,1540278907021025305),(676,6288116494234483329109414207963177),(688,230284051237417362433687814148),(717,9335119983614356635794),(720,8781713157805590405295),(727,1603468390025469972),(754,3547457),(759,2941049),(788,8389599291),(800,1148547113099509926),(803,138554573168874),(804,589330491430527478378198810768),(848,9335011874682304741522),(860,995415375020777618),(872,4058747620859629445193),(874,115708633899865784369771796588578694283268),(894,1139543212715376828),(909,8389599277),(910,136901815623844),(911,3121509),(912,8634112169872106864802),(913,14647012050793696116740),(914,14794586003383372529668),(915,14942159955973048942596),(916,589329584920319404785757773849),(917,14794631044877875544068),(918,15089787958356128956422),(919,2292105426830165765949484571869188),(920,1396149973305188374),(922,235851083300886),(923,8120975396),(924,1715931938349137962),(926,175926021562405),(927,3252489),(928,69823804835322751310135459),(929,14499483139698522718212),(930,14610163604140780027908),(931,233103042428978),(932,14942204997467551956996),(933,231453774987314),(934,14351918195407746891782),(935,8121049124),(936,14610172612439680614406),(937,235302065684530),(938,614080526323379183558149144696),(939,3514711),(941,3219733),(942,3252501),(944,1121523865061089433),(945,3449113),(947,23958888508),(948,3547417),(949,1878054926186668067),(951,3514715),(952,3121467),(957,3219749),(958,3252517),(960,3186983),(962,3252519),(964,3350823),(967,3449129),(968,68726053961788),(970,3547433),(971,3186987),(974,3383643),(975,9187518980837935972488),(976,139104932954332),(977,3416379),(978,14228742341),(980,3449143),(983,3547447),(984,3383611),(985,3416411),(987,229254751731762),(988,11695578040494670872580),(990,106663500726289),(991,2629943),(996,23891632164),(997,3318087),(998,2679109),(999,59152349735405326306478496473038323716),(1000,3252549),(1001,3318085),(1002,7932955736791659724953),(1003,124259512377522),(1004,1333157302144147464),(1005,2810185),(1007,3449161),(1008,441399498230013972),(1009,3514697),(1010,3187019),(1016,981891382267494490),(1018,5152195083914909636979437472039066),(1019,3449173),(1021,3514709),(1023,1076469725167599760),(1025,3449175),(1027,873800593164091450),(1029,873790697559441448),(1030,1035934577795940454),(1031,873787398353469464),(1034,900826588974825544),(1035,1053948976305422442),(1037,136901949841431),(1038,3449189),(1039,1531274456948449353),(1042,3023207),(1044,3449191),(1045,4058747620859629420614),(1048,3383659),(1049,3416427),(1051,3481963),(1052,3187055),(1054,139650997174418),(1060,3481969),(1061,1116999371088609400),(1063,227055728476210),(1064,1135013769598091388),(1065,873798394140835894),(1066,954869784503271508),(1067,963876983758012502),(1068,195719982325801),(1069,837765199679496354),(1072,140754468692156),(1073,4169428064409286533161),(1077,1071985919098699949),(1078,11806425146921314607145),(1080,27985420348),(1081,1121523314298650777),(1086,1121523315104096440),(1087,103915124465826),(1088,139104396083413),(1089,828760199246659732),(1091,851282594758877330),(1092,66526292623430),(1094,9335119983614021296272),(1095,60480052314180),(1096,140204444418232),(1098,140204444393656),(1100,1139541013624488080),(1101,186922815889413),(1102,1153061708312830135),(1104,195717969240100),(1106,71939757254702510428618896),(1108,117110337765523),(1110,1139532216457855120),(1112,12545227169837714227229),(1113,7932955736241568268447),(1115,1139543212781961360),(1117,76171182144862937689981130),(1119,8121049156),(1121,1032550203062307902870994173993),(1122,8781690634857503539346),(1123,1121515067961442473),(1124,923340188796805266),(1126,623994324130717185556929355971),(1128,7932955736791659724947),(1129,15168348307),(1130,115461338890403),(1132,136904768676024),(1134,65289853509026811628535944),(1136,117657945956498),(1138,129206912049330),(1139,15772303523),(1141,4464621031426389368905),(1142,13209012797537443446854),(1144,13135135729457506172996),(1160,981897980142665818),(1164,208915598581789),(1264,7969961829224420925593),(1265,1071986469458452675),(1266,66527030820914),(1267,8781690634857772146851),(1268,563000536661114948),(1269,14462598659850004201478),(1270,1582191371073917402547305542893572),(1271,2089281327771555914135819929124868),(1272,1067481769379725456),(1273,2761003),(1274,66527366266918),(1275,4464607518428148195369),(1276,2809977),(1277,23892107362),(1278,3383607),(1279,4464575970688150986793),(1280,4464575970687882510377),(1281,12433402761948549922820),(1282,10883921301251450601476),(1283,1477228511432826888),(1284,117571246064808974679588868),(1285,1541626551262151142884897198227460),(1286,14351864145614343290884),(1287,1612350796187099174),(1288,1582216129875072045039775274549252),(1289,9445872508950462038160),(1290,7822248247451828027538),(1291,1085497818096042128),(1292,129208120131762),(1293,11437373172956055093273),(1294,3481957),(1295,441402796966223922),(1296,1531305793096949842),(1297,3481959),(1298,2941239),(1299,2089303614319446410256819423412228),(1300,3088741),(1301,1121517267924459668),(1302,121510263562434),(1303,15168323767),(1304,199018987479114),(1305,544989436820758578),(1306,199018987479082),(1307,1071985917487964323),(1308,1769969080590188548),(1309,990910679573217427),(1310,17181909145),(1311,140204444156057),(1312,23891599396),(1313,29621818896386251586568212),(1314,3383655),(1315,1612347497383649359),(1316,130305551278274),(1317,136905372795096),(1318,136905372786904),(1319,136901479940246),(1320,1540278906819960863),(1321,1040449725718405270),(1322,186923084324869),(1323,1540287703248683087),(1324,1540287703517159503),(1325,8560329705974398525606),(1326,3473529),(1327,2433145),(1328,2695289),(1329,9408924972109151125670),(1330,66526292647958),(1331,3088713),(1332,195719982514212),(1334,3088753),(1335,139103053381776),(1336,66527030706212),(1337,544996034964373574),(1338,136904768684201),(1339,3416405),(1340,463921344858964041),(1341,1531274456680013844),(1342,100616656699542),(1343,3407993),(1344,140754200363177),(1345,544986138151632964),(1346,544969643463589910),(1347,25502392379),(1348,34156102471260893316792361),(1349,3416445),(1350,3121529),(1351,68727597662268),(1352,1153061708514517182),(1353,8117540287063797637315),(1354,3481897),(1355,208915598639163),(1356,136901949841558),(1357,139100973129882),(1358,202317723713577),(1359,104466222637210),(1360,136903694819497),(1361,3022969),(1362,2629753),(1363,3088705),(1364,3449209),(1365,8117540287063797637321),(1366,1153058409979510985),(1367,3514649),(1368,3088665),(1369,1139532216055201936),(1370,3416421),(1371,140754200232119),(1372,1153058409979633880),(1373,13208364209366475923529),(1374,927846537807249552),(1375,127005875314838),(1376,8781695141208057897161),(1377,2924841),(1378,1148521271623344282),(1379,8781695141208057634985),(1380,196819494158374),(1381,1612345297286537254),(1382,196819964190790),(1383,23892639749),(1384,8080529691030267969683),(1385,136904768684215),(1386,1035941177416278213),(1388,13208364211565834723401),(1389,3383639),(1391,828762948696719399),(1392,186931338715141),(1393,3615976216347537866788),(1394,140754200363161),(1395,140754200232089),(1396,1071983720074371111),(1397,8523224525002509672598),(1398,3481929),(1399,544982289659494420),(1400,116556353429509),(1401,6789226075724801400982),(1402,8781695141208057831625),(1403,10330505466592283009044),(1404,77380144830941916288123055),(1405,1085495069048692899),(1406,7969961829224152318098),(1407,1040435979809480854),(1408,70126220762173494508462216),(1409,72846562340430664325890192),(1410,1153058407294771353),(1411,562164749208792875881827476606088323842052),(1412,3121273),(1413,8389599324),(1414,23958888540),(1415,68726054158404),(1416,544986138151632916),(1417,563012083211010128),(1418,1540287703248683081),(1419,441399498229973012),(1420,14499438098204019703812),(1422,195719647109193),(1424,14315015698961427202052),(1425,8781690634857973596329),(1426,12617964804669589348377),(1427,23892107367),(1428,1531274456680013892),(1429,3615953696698589962265),(1430,1531274456680013897),(1431,1540278906819895321),(1432,23891632196),(1433,27985199172),(1434,544986138285875220),(1435,195719647043657),(1436,3088727),(1438,77380587629354282248519824),(1439,1333127614860410888),(1440,481935193612558386),(1441,195719647109197),(1442,195720251088973),(1443,11437373171306787651609),(1444,13208332681418425950249),(1445,2810167),(1446,25502916733),(1447,589330491430527478378198753424),(1448,1612349146650828835),(1449,139104396083420),(1450,1071986469458731210),(1451,13208364209366475661353),(1452,9187518998432739565704),(1453,140754200223897),(1455,9150544428997608276117),(1456,596759038692807993911825105040),(1458,7600842276523591581840),(1459,1612350796187099206),(1460,8892402629996254462128),(1461,1950085029682249736),(1462,14832083065),(1463,7969952807728964640904),(1464,7969898772232433369169),(1465,195728775102532),(1468,12618036865013211799574),(1469,1540281106178695193),(1470,421967250557172199599835663569578553819140),(1471,544986138151632969),(1472,981902380739748003),(1474,1612349146651091017),(1475,544986138554310729),(1476,8781695141208057520291),(1477,17249018001),(1479,3023169),(1481,2941271),(1482,195719982653513),(1483,837767947586076827),(1484,124258908332215),(1485,563000536661114953),(1486,208915598630989),(1487,202317723467817),(1488,9408681751339450286230),(1489,15705137349),(1490,441400597741617202),(1491,633901773859764857423128625296),(1492,15705358435),(1493,140754200363223),(1494,1139513522008653972),(1495,77380661380308926557708457),(1496,1153061708514156719),(1497,140754200436905),(1498,93701049016916505224691750),(1499,170428262178854),(1500,1053944575775555645),(1501,9445872505650249171088),(1502,1148554810352271576),(1503,1540278906820108367),(1504,7600842271575050961040),(1505,968369588604780688),(1506,544992185599729686),(1507,13208377722364716834889),(1508,8523251547150365376681),(1509,107606351814205915311407108),(1510,855785096552431639),(1511,563012083210747952),(1512,196819964190758),(1513,108211478923908318168162326),(1514,981901272838471763),(1515,199023081144427),(1516,124259512541362),(1517,139100973129898),(1518,8670825501939333480611),(1519,7010609527555859259557),(1520,7822104082230603603991),(1521,579413369298807706251911594146),(1522,195730117312580),(1523,8670825501939333480623),(1524,188022327386179),(1525,9445818464106941358256),(1526,25301065788),(1527,8389599292),(1528,188022595969094),(1529,1071985919434211494),(1530,1396176911071592495),(1531,71637488735172820901052570),(1532,8781713157805590569165),(1534,963886874597425235),(1535,855787295844221087),(1536,65289410679062857581273236),(1537,8560329699926614810820),(1538,70125667467947571359850649),(1539,1062978720179642575),(1540,8781690634858913194150),(1541,8523251548799699968169),(1542,107605171091967062931996676),(1543,66499000698575874298183826),(1544,13355951674954393337930),(1545,136904768684241),(1546,66528037683241),(1548,1017928978399789251),(1549,623993719630913892841420079276),(1550,8781708649256885633186),(1551,7822369847941241536664),(1552,64684541936387269961384082),(1553,8781690634857772081315),(1554,8818561578617231671459),(1555,10920801280799883427865),(1556,574473699433001614905490047112),(1557,1540278906014588953),(1558,64685316704144714168991890),(1559,927837191354384408),(1560,1441220604195168304),(1561,1044953874698936456),(1562,1396149973305188390),(1563,188022595969046),(1564,126458199302230),(1565,207264854720562),(1566,126458065084500),(1567,1531274456545771597),(1568,1148549311249539162),(1569,1148549310846885972),(1570,1153058409308422345),(1571,139650191056955),(1572,123875410563966681466545386598760192196612),(1573,1153058408301519001),(1574,1153058408100192409),(1575,229255355711538),(1576,1076477972109123778),(1577,1441214007326769193),(1578,4058765638006917972041),(1579,1657386792661942313),(1580,15121652085187000624538223610226065412),(1581,17115392637100354808231985657279463428),(1582,1657386792460804137),(1583,4665206772184756009858194104090628),(1584,1153058409375523029),(1585,14647124667723489001476),(1586,14351949740946371952644),(1588,10367430497531695800345),(1589,1085496718383702214),(1590,1531273906789957709),(1591,117661905387671),(1592,12101424440460393652249),(1593,10920801280799883444249),(1594,990912328840634522),(1595,188022327517206),(1596,128657222557782),(1597,1153058409308414153),(1598,195718774595620),(1599,1333126515751460900),(1600,136355146301539),(1601,162730472669201),(1602,139652338720851),(1603,837765199746654375),(1604,8458747758735757983043034493796356),(1605,10330559504839807803400),(1606,1540292101295194191),(1607,197368914526258),(1608,510089935508051612032952303656),(1610,12101964941685715771400),(1611,8781690634857772146863),(1612,990912328639266975),(1613,12101392913613734617113),(1614,129206710583459),(1615,129206710624419),(1616,1657386792661917769),(1617,124259512279187),(1618,188029843726421),(1619,1531271707766693965),(1620,2916357),(1621,8117535783464169840788),(1622,17047535715),(1623,990910129817329860),(1624,188022327418947),(1625,8781713157804047007941),(1626,13624737989),(1628,11584834534455803854867),(1629,208915598368813),(1630,927841590474686518),(1631,200569863221943472370722406404),(1632,1878059875398467634),(1633,120960709206164),(1634,1139529467410686100),(1635,9445723876418527666325),(1636,195720251088969),(1637,202317723713553),(1638,53881573244978),(1639,1531305792627163204),(1640,8781695141208057569449),(1641,1747441190875791432),(1642,117661368910023),(1643,120411020501140),(1644,8892402627248079102121),(1645,1441214007326769199),(1646,1715922041670615114),(1647,24696987665),(1648,1896063277382287382),(1649,1342130966160039973),(1650,139104395952316),(1651,1558296054712672282),(1652,69521204589670402100863126),(1653,1540278907021221913),(1654,8892389116999288766630),(1655,9445872506752915439760),(1656,990910129817362633),(1657,544989437089194034),(1658,819740354534367378),(1659,197369921388592),(1660,990910129817403588),(1661,120960709206212),(1662,1513254010252492869),(1663,1121500773102272678),(1664,11953868503369007013954),(1665,9408686257138436554922),(1666,9445723876418527658136),(1667,114852564914242654587453444),(1668,1441220603456757785),(1669,3023205),(1670,1342104577746755623),(1671,66528037683280),(1672,4612194981814089474089),(1673,855786745484386458),(1674,1143997874074738711),(1675,170980635459634),(1676,1896069325300359218),(1677,25569280068),(1678,574473699433001613256558190728),(1679,8892375597402300137608),(1680,3615931166055800913942),(1681,9445872508950931792016),(1682,17115575191167699038926681480905146372),(1683,1067474620406661264),(1684,31133049957880832020783129),(1685,31133455808773400576704534),(1686,959370087072415897),(1687,1121513417821536409),(1688,540419908344620273069980401755046931382276),(1689,208915598639149),(1690,13578199816260813209647),(1691,12684599417),(1692,1121517267924459716),(1693,209463542431794),(1694,1724175665335251888982071854546948),(1695,75264229494198190269325506),(1696,616566079173800140566827647142),(1697,1153061708111863998),(1698,229263408775218),(1699,1333127614860410916),(1700,1751954682080706564),(1701,68723637977136),(1702,563012079788154921),(1703,235851083325462),(1704,596757225156504625426975752354),(1705,136901613977737),(1706,170979897286678),(1707,66527634800690),(1708,544989437089210418),(1709,1950088878576943126),(1710,208915598581837),(1711,544983389171138582),(1712,139104932823228),(1713,136904701575337),(1714,140204713033918),(1715,1121523315305283753),(1716,873801144262352950),(1717,963870386621178002),(1718,8080520683831013228691),(1719,13540261456164526620678),(1720,8744675526429327523984),(1721,66524614721568),(1722,9408897926320587399322),(1723,1144045709810909342),(1724,8670825501388973662362),(1725,8781695141206178521257),(1726,112162871140496),(1727,1531292598890307604),(1728,918837140670152848),(1729,8707921672961711890595),(1730,954870333856481429),(1731,1153058409979240617),(1732,837769594638147638),(1733,990910679573217433),(1734,15168323771),(1736,1441185969645805593),(1737,29621892683356498238521369),(1739,130307363242181),(1740,2924887),(1743,124808261599429),(1744,8117553796212875288723),(1745,124808798503109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476097,get4 s2476097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a032cb8b00c9 0x2fbc490406782ae 0x18c480834b00ca 0x1bca031c06d124a) (w 0x6e40eb40658c72 0xd140e382e280db 0x170437385e10107 0x21e1608cfe810b)) (q (w 0x2cca04bc34f0e85 0x29642f80a38b7e 0x198a053c7b71001 0x6b42f041239ade) (w 0x1e546a3412d8b8a 0x36c60045379046 0x1cc2399c31d0a56 0x36c174473186ce))) (q (q (w 0x230607882f8910b 0xd4a47ac2470c61 0xd6437d43538f72 0x23e60dd81d68f73) (w 0x2e6a47ec849173d 0x356c4174901894e 0x7060e08202905f 0x36c482c31d05cd)) (q (w 0x24361a5886c9213 0x2854201801509a5 0xc4c18549158582 0xc1a48ec2c101f6) (w 0x112a490c2c906f6 0x6e42fe43b5876a 0x24a625d86c0924b 0xc1c1a283650729)))) (q (q (q (w 0x1ff2535c2c105ca 0x445b247698ed2 0x2af60318abc8ffb 0x3c00980111189) (w 0x2ec0344ad780c6 0x2b7657a8ad680d3 0x4400780131019 0x11fc2194af580c6)) (q (w 0x2ec67a4b1b885e 0x216e0dd885a963f 0x340a59dc28f190d 0xe846804b5d8592) (w 0x2d962878cc496c7 0x308a5bac5d91b05 0x19c466c4b778baa 0x2e2e2468c1c9707))) (q (q (w 0x317a1d2c3a508f5 0xeb4466447b9156 0x2e363298c54919b 0x349201ac03518b5) (w 0x8c04a4037806e 0x2e4635a8c88812b 0x23423e7c09f0f9d 0x18845b948d1859a)) (q (w 0x1ff603187fc96e7 0x64c3ff4bfb852e 0x3076145822a982f 0x10bc218846707b9) (w 0x4c00788509847 0x13fa62ac0630022 0x19fc3814a27944e 0x7d41834c5b8702))))) (q (q (q (q (w 0x319e6478b6698bf 0x107620e841f08e1 0x2f0220fc5bf0bbd 0x51a5e0c063001e) (w 0x34ec3724c878176 0x323e2538a789913 0xf2c447c3e9111d 0x32de5458a869927)) (q (w 0x8a204bc09713d5 0x8bc3124cc583e6 0x33d61f0882a99b3 0x22207ac0f50111) (w 0x303469a40fd81fa 0x2c843a2874d0efa 0xd3c152839499ff 0x7a43c087789a03))) (q (q (w 0x288c54e8bd1039e 0x4b413e82a51092 0x1d3c5e886910c4a 0x288c42485bf0ca6) (w 0x30ee61d86c484fb 0x313a681c2b51aad 0x5a40d44d25856a 0x321e0c68c869a8f)) (q (w 0xc3a6adc0170209 0x183452d4d6f81fe 0x120c1d7844a94b7 0x2f1c5c985029b07) (w 0x33bc3794b9387d2 0xa441244d8f80c6 0xd9c5be4d958bb2 0x18bc6ca863296fb)))) (q (q (q (w 0x3c00988069b2b 0x9226cdc0630022 0x367631a862f0526 0x18c00780130b35) (w 0x15e42be80749b4b 0xa5c1014da780c6 0x2ffe0cb8bfe9b53 0x17ea6d5c0b30205)) (q (w 0x18c18585fd182e 0x18c0098c90982f 0x18c44c86309923 0x9bc13682ea9b5b) (w 0x36c60b983629b5f 0x36ce69682e704d6 0xbe26bec0631af9 0x29144fe8b490d6a))) (q (q (w 0x41e28581069b6b 0x36de3818bfb061d 0x1d5603180130ea9 0x1bd46dcc26d05d1) (w 0x36ca6ddc0630012 0x13c26d9c31301b6 0x5ac0b68d2d0d7e 0x1454279416d81b6)) (q (w 0x15bc03a4dbd8976 0x17fa6dfc0630ae6 0x3c0098011007e 0x17fa6e0c0630ffa) (w 0x63c35c4dc387ee 0x223235cc341067a 0x18c44c488d80c6 0x229603188a49133)))))) (q (q (q (q (q (w 0x1ffa03ac06300e9 0x18c02447ff80c6 0x136031804c8093 0x22da456c0631159) (w 0x18c4f848b780c6 0x284e0318a1293e3 0x192250bc063142d 0x18c537464980c6)) (q (w 0x2ace0318ab294df 0x3a009c0630025 0x18c008400f80c6 0x2c0e0318b028023) (w 0x2d825a7c063169d 0x18c59e4b6180c6 0x2e9e0318ba6967b 0x2f0a5ddc0631775))) (q (q (w 0x18c0044bc380c6 0x348e0318d228013 0x33ba0c0c0630301 0x18c6c04cef80c6) (w 0x35c60318d709b03 0x349a6a9c0631aa5 0x1ce4373406380c6 0x1c540c047398b82)) (q (w 0xb8c5af82e88303 0x26d41ac84ee96bf 0x12fc42b823f1566 0x42693c4bb0982) (w 0x1d340bb8dc58b2a 0x195c2f082591642 0x242c46b88a3135e 0x26b42e0885f156a)))) (q (q (q (w 0x1c0c1bf8dc49b8f 0x194421b8dc70e1e 0x1894313855b0ab2 0x349c4d986e70dca) (w 0x91c4d685c1136a 0x12f44d4822f0486 0x12ec26084bf10ae 0x1b1c42f88331516)) (q (w 0x149c1dd84f69a4f 0x71c0e883250bce 0x5240b182e905ca 0xd0419e8b5d031e) (w 0x1b9c37283450aa2 0x12fc42b84bd0d7e 0x2ad436184bb0982 0x349c363885f1516))) (q (q (w 0x12f435c84ee9b8b 0x26cc1ac84c10d7e 0x26d425d8d271b8a 0x10d45084d278976) (w 0xd741ad80749b8b 0x1afc06e82e89b8f 0xd040c781489b93 0x9343a086849b97)) (q (w 0x258c3818c25091a 0x25dc1b28367136a 0x1d063418702849b 0x1afc0e9835f05d1) (w 0x37360ff89aa984b 0x22dc2c2800919c9 0x258a440c8810c86 0xb6c170886d14d6))))) (q (q (q (q (w 0x179427782a7068a 0x25dc36389b510d2 0x6e444089af1a4e 0x7444a681d31566) (w 0x12ec26084bf10ae 0xc1c1898c2094d7 0x30861b2836712c6 0xc4417380db1859)) (q (w 0xad41538963129a 0x8bc610832b072a 0x215c35d86bf038a 0x308625d84c1097e) (w 0xd1417484e309dd 0x12ec4bb86bf1842 0x258c13e8dcc9843 0x26b42e0884f056a))) (q (q (w 0xba427186fb1132 0x215c35f84a51b92 0x20cc55a885d10ca 0x1e8c43485e51842) (w 0x13044bb86c710be 0x22044d78a6b097e 0x253213ecd270976 0x30d4153896303e2)) (q (w 0x1c246c7824d01c6 0x2acc0ec89af12ee 0x308413e834506be 0x1e8c42489fd0bca) (w 0x217c432885d10d2 0x215c35f86bb0d8e 0x349c44089af14d6 0x93625d84bf0982)))) (q (q (q (w 0x26d213ec22f0389 0xf02126c4bb049a 0x18a44d948818af6 0x12ec6938977049a) (w 0x17ec62885fc849b 0x190e321800894d7 0xb8a610c6f70de6 0x160c0044c5183a2)) (q (w 0x2ef2672c6f50de6 0x3392693c5290c1e 0x13ba321ca130c86 0x14d430d44ef8af6) (w 0x2cea509cae515ce 0x373635d863710d6 0x2f026e7c1f90615 0x19ce5d887030ce6))) (q (q (w 0x20f26e8c4a71abd 0x1aaa6e9c2c7058a 0x75c1754dd58556 0x376622980949baf) (w 0x376e34086831781 0x37761008381060d 0x13c2546ca8d152d 0x10026efc5271b4e)) (q (w 0x80456e447f88fe 0x2ac408a4de18bf6 0x75a558c0430d9e 0x285406f8de380de) (w 0x17542e9803a942b 0xb041888c5e9bcb 0x8a413282b09bcf 0x4442b42b18456))))))) (q (q (q (q (q (q (w 0x6a26f4c013001e 0xa9c5e74deb82d6 0xb041888bc89bdb 0x37c63be87449bdf) (w 0x1abc3538269055d 0x322e0cf8c8a84d3 0x12340cb82990021 0x37d6009883c9be7)) (q (w 0x123414c8df7801e 0xa2c3564df9832e 0x37f61fe86009bf7 0x22ca6f9cdf31bf1) (w 0x37f401d48b38706 0xc3c6b78ddb1bca 0xff401f48b39166 0x370e3408dc29bcb))) (q (q (w 0x37e62d985ad09d9 0x37f61c083830025 0xcb2015c6750055 0x8046b747718ee2) (w 0x2dda6b7c2cd001e 0x80418788b30a16 0xb2c6f286009167 0x35bc10088b30d7a)) (q (w 0x1a82459c5a50b46 0x190a350c2cd0596 0x4c46244d6f8e0e 0x37fe30f85fe9893) (w 0xdd26dec0db1b79 0x75417543758f76 0x145628a8d8a8f77 0x15544f44e01849a)))) (q (q (q (w 0x381635e82e69c07 0x3312703c2bd109d 0x12a44d44cc583a2 0xba2704cb2909ae) (w 0x11342a74dd39ba6 0x2eb263ac4bd18ea 0x191437a4bad8586 0x171c6334e0b86be)) (q (w 0x37de0088df698cf 0x17b2706c5930b1e 0x2f42707c1e10cbe 0x15544db45ef8bde) (w 0x17046664e119392 0x1d42228b029c27 0x38564f782f49607 0x1b0270bc45b0ac1))) (q (q (w 0x17045384e19897a 0x38763a789d09c37 0x287443286c513b9 0x38862ea86c09c3f) (w 0x2dd470fce1f17c9 0x389618f8c509c47 0x389e4bb84a712e9 0x38a64cf85c71339)) (q (w 0x2742715c5c70bd9 0x10942784e2d9662 0x272c27389969c5f 0x58c0a344e7936a) (w 0xe0c1c080109c63 0x153c35f81c49c67 0x4455e81470522 0xf6a71ac197002a))))) (q (q (q (q (w 0x29c44ee4e378032 0x2f3a538c1c71752 0x38e615386530696 0x272c4c289d313b2) (w 0x1c4c71dc95b13be 0x18543078387156e 0x18bc2c58b7714e2 0x1c471a80110532)) (q (w 0xeec1ee87a5032e 0x38dc20d84250032 0xa443184a718b12 0x1c46074e358532) (w 0x29c435d83dd0f4a 0x283a538c019002a 0x2f940f18819148a 0x272c4e989d912e2))) (q (q (w 0x386c4ee4c0f92b6 0x17540e281c713a6 0x386e12182cf0c12 0x388a71bc8bf13a5) (w 0x38f60cb801106fa 0x38f430a860f181d 0x2af41be83771c36 0xf6c5ba81970022)) (q (w 0x162400c83bb0f4a 0xdfc0084a7194e2 0x90c0e24e1b86fa 0x1c471783d89c7b) (w 0x5463a81471c62 0x23c53884bd0032 0x38fe2ec8e349c5f 0x20743e44e2f9c5e)))) (q (q (q (w 0x2e4e0758b929c83 0x273c4b689b1127e 0x390e4ea89c71326 0x25744b48e391289) (w 0x65c71780109c73 0xeec70f4e2f8b12 0x65c008837d1c8b 0x2352723ce2f0b12)) (q (w 0x119c1ec48d58da6 0x9c2724c60f0d5a 0x186c1eb807503a6 0x6446a8e491c4a) (w 0xa4414c8e471c42 0x12f409f82cf0516 0x65c0088c750666 0x38fc717858914e2))) (q (q (w 0x23562c481970022 0x29c6038807306c5 0x38be211846707bd 0xf6c1ef80171191) (w 0x391e38f8a869c7f 0x392626484cb0115 0x1ab430786ff1c3d 0xa2c14c8e2f0776)) (q (w 0x2a1a356c08f1c7e 0xeb43604e4b90ee 0x2d418981269c9b 0x5840d48147190e) (w 0x109471787190b76 0x1e942a78e3f084e 0x185471d4147870e 0x38fc0a384278c12)))))) (q (q (q (q (q (w 0x39242a7858b011e 0x2d471841478f4a 0x182430a8c0e9c63 0x153c3568146981f) (w 0x51e3d288d51c92 0x51c72286ff0de5 0x2fc44386fa8d5b 0x23c71f86ad0c12)) (q (w 0x2354724854f028e 0x23241ee40bf8f4a 0x2320a3c013001e 0xe2a356c4c90996) (w 0x2fc464c1970b16 0x20645228bc6817f 0x2f944da89cb132e 0x22a71dc9d313b2))) (q (q (w 0x153c0a283391c9a 0x2fc3d288d51c92 0x39460f18a0e9c9f 0x185400d8c9115ea) (w 0x1b143aa860f0c12 0x206450e8a4510ca 0x3c1ed881711e2 0xdec2cf8cbd0026)) (q (w 0x37da2cfc1970776 0x167c7224e538b12 0x153c19c86c09cab 0x183c1ed84c9075a) (w 0x2fc7278e550f4a 0x132c41e4e5791aa 0xf6c30485db1732 0x39642648e4c9cb3)))) (q (q (q (w 0x39362cf8e550592 0xf6a72cc00f0035 0x4a607c3bb181e 0x395c7268c0f0b12) (w 0x65c46a859f1caa 0x260205fce4f017e 0x4122cfc97d117e 0xe9c2004c0f8176)) (q (w 0x393e7188c749c9b 0x335a5b4c5b116d1 0xa2c5b48c751c62 0x65c2c5838b0532) (w 0x393c2784b69817e 0x106e20d8e4c9c9f 0x335c55f84250c3d 0x31d40458e310176))) (q (q (w 0x22a726c6010ba6 0x10941e984f101aa 0x106c25e8e4d0c2e 0x14947274e4d8126) (w 0xa545b485871c9a 0x23541c583870532 0x162c05f8197097a 0x2da644789ca870f)) (q (w 0x394a173c2c105cd 0x3862726c37706f6 0x162c1c6808b075a 0x51419c81971c9a) (w 0x2fc1c388d518ea 0xce60498384817f 0x389c4bb8b2f125d 0x24cc5c989a0870f))))) (q (q (q (q (w 0x26644b08987133a 0x144454b93933e 0x171c329882a800b 0x26d44e583e9094e) (w 0x222e4e9899713b2 0x141e4b185071299 0x26d2726c68715ad 0x265c4ec89cb11d6)) (q (w 0x132c6d04e4f93a6 0x395600784851b43 0x33de153865319ed 0x395e14c823d1b29) (w 0xf7435d80731b39 0x1e940a380130a9e 0x368c0398d94828f 0x395c0a38b8b091a))) (q (q (w 0x28ea0a3c7a5032e 0x278c659808b084a 0x51c25e82991cae 0x51e46488d5017e) (w 0x232614c89e30115 0x18cc35d833b0a9d 0x12346fa433b8c5e 0x3684464833b0e02)) (q (w 0x2fc46a87a5032e 0x35f41a049e3828e 0xcec35e8145088a 0xa641488e351192) (w 0x23260a380bf11aa 0xcee65a8df30675 0x235419d83d31079 0x51c4648e55017e)))) (q (q (q (w 0x2fe2c589e3032e 0x33320a3cd7d05d1 0x183c213433b856a 0xf7c1dd858b1c3e) (w 0x2fc2b580bf08d6 0x392c50e8b72884f 0x16f43008ba89193 0x278e14c8dfa91ab)) (q (w 0x109e05f8567084d 0x27244ed89ff12b1 0x4a4ffc98312de 0x28b46d180191716) (w 0x395c0cb856708d6 0x109e21380bf0a8e 0x275a5c5c31305cd 0x26544d989c9178e))) (q (q (w 0x3ac4974cb393a2 0x367617b8d9592ee 0xba26d1c31105cd 0x26ca6f9c17102e6) (w 0x2f026fac9a5094e 0x28b405f4dfb8326 0x51e16181469c97 0x2fe05f85671c95)) (q (w 0x392e235856707b9 0x39561d684c91b19 0x27fa05fc427017e 0x109e4c1896f06ce) (w 0x27fe4ef8b0d17c9 0x4ac4548d6b024d 0x35ae2c58e449153 0x395e36085f7061d)))))))) (q (q (q (q (q (q (q (w 0xc446d1821d0619 0x38c272dce570c3a 0x7ec5e04e5d8322 0x397e18483070076) (w 0xc3c183831318dd 0x19945aa4e618d7e 0x153a731ccb50c3a 0x176401d4e659cba)) (q (w 0x399e28686c101fe 0x39a663a8e5d09e1 0xba2735c2c51c41 0xb8a111c2e50446) (w 0x7dc3004e6d83aa 0xc5c60741f78d06 0x303e0fa8307061e 0x1a22737c58b1c3d))) (q (q (w 0x32b42ef4e71811e 0x1b1442f8ab5195b 0x18c414786009ce7 0x106c6fb85d10cf6) (w 0x35ac2c585870b12 0x18bc14986348837 0xeec73989dc9ad7 0x106e2c6858b0836)) (q (w 0xea73ac3251105 0xe1c4ae4e778166 0x2b5c5bb88c4870f 0x39ee15a87b69cf3) (w 0x2a0a73ec2b512d9 0x25aa541caef02b6 0x37c40e74e7f86ce 0x1afc0fd830e9be3)))) (q (q (q (w 0x257c58a89669d03 0x258c1b385069d07 0x12e4065450792ee 0x1ff4740803c8973) (w 0x24e2742c6bf061e 0x2e5a743c9ab165e 0xc441714e8982ca 0x111c28b4e8b8582)) (q (w 0x321664289a68a2f 0x3a364c28a8713bd 0xea747cc471309 0x2f041864e918176) (w 0x55c1cd430d8ffa 0x3a562938d8a9d27 0x2eda350c6a10d81 0x2a343624e9783c6))) (q (q (w 0x153c64c8b96951b 0xc8406f4b978d7e 0x259a74cc2e905c6 0x6f44414e9b86ce) (w 0xb0418a82e70d82 0x1b4c18d8d04837b 0x256c68889709d3b 0x3a7e4c289cb13b2)) (q (w 0x31d422680911c61 0x269a226c4bd1cca 0x218c4b8488b9116 0x26144e589d912b6) (w 0x161c6428ccc90c7 0x272c4b885bf056a 0x132c72f4c75930a 0x654643854f0b12))))) (q (q (q (q (w 0x31d474e8b970612 0x28b42c580bf0776 0xf7403887a51c5e 0x106c1ed8609084a) (w 0x239c0458df687bb 0x162c226858d0b12 0x335c06a84bd1c96 0xf7620d83dd0a4a)) (q (w 0x277a20dc201060d 0x3994278444d9d3e 0x38f40084c75897a 0x274c3298dec990f) (w 0x277c4e589d912b6 0x162c711883c9c5f 0xf743d28da10776 0x38f63b38b729c63))) (q (q (w 0x90c1a1854b0d81 0x392e16185d50022 0x90c19e83451c5d 0x20f45ba85891bee) (w 0x1ee4161858b0b1a 0x183c30a86091b42 0x2fc3d283db1c62 0x20f2718ca2d07ba)) (q (w 0x1d419e823f0b16 0x185c74ec3d71afa 0x3a7e06a80dd0586 0x1d419e823f1079) (w 0xb0c74e4ea19afa 0x12f427880d501ba 0xcf416e82249d3b 0x4412181ef0556)))) (q (q (q (w 0xc320f7c2c303a2 0x2f1407588530622 0x22c407880d10ae 0x16240f7884b102a) (w 0x18740248c990b0e 0x362c74f8e9d196a 0x7be25e84f101aa 0x1d419e82411cdd)) (q (w 0xb0c1dd83d71afa 0xc3625e84f101ba 0x17540e881f3190d 0x162430ec83d0586) (w 0x32d430f8c990b16 0x12f427880d5061a 0x2fc1ee8e3103de 0x392e2c48e4a861b))) (q (q (w 0x215c42980eb1561 0x212c40a880f1016 0x161c4708e571c96 0x18143038cb51932) (w 0xb0c05f81ef061a 0x3540628d8b07ba 0x7be71884bd09e2 0x214c42b80eb1789)) (q (w 0x212c40a880f101a 0x396c1dd858b1c46 0x3a5465a8da111c2 0x109427482c30a1e) (w 0x38c425e83dd03de 0x187430f430d817e 0x181c7318e1e89d3 0x1624186858b09d2)))))) (q (q (q (q (q (w 0x32d464c8da10776 0x12f40f7842507ba 0xf5c75041ef9c62 0x1c5c71d430d8586) (w 0x119c41e8b751a0a 0xc3465a83d90b0e 0x12f474a83dd0776 0x35406e80bf0b16)) (q (w 0x38c40f7852519ae 0xc34710883c861b 0x149466b858b01aa 0x38c425e81ef0586) (w 0x21dc37341ef87ba 0x35f45ef8146861b 0x7bc23584eb1b7e 0xf7405f82c31c62))) (q (q (w 0x7be1238342817f 0x39321eece8312c5 0x1096045808d0112 0x26d44b88d291285) (w 0x13a64e5895b132e 0x42275c23f0389 0xb3c2ea8c8703fa 0x122424686008c3b)) (q (w 0x203e16886c0901b 0x277a425c1430685 0x7ba42bc9d31c7a 0xb3c5ee41ef859e) (w 0x2f7e3858bb097bb 0x326428b8d6b0025 0xeb472285178992 0xcf2643c0bf0752)))) (q (q (q (w 0x162c6434dbf9afa 0x277c1a58856990f 0x17043c84857930a 0x387e2e089d08f23) (w 0x2fa711ce3f0a9d 0x16340094e319caa 0x12343434e3b8b12 0x13242928e689c7b)) (q (w 0x388e0478e229c7f 0xeec711860910ad 0x38fc71d83a90992 0xea41d68517190e) (w 0x256228bce31017e 0x162c28b4857953a 0x1b0419b88868a2f 0x145c37d854f1932))) (q (q (w 0x5c26483a9075a 0x35ac71d4517817e 0x2fc1d685170a8e 0x151e38f87c8817f) (w 0x162c2a883bb13fd 0x145c2b58517017e 0x145e5128e96817f 0x274c4b889851ca2)) (q (w 0x18d2443c9cb12b6 0x78c4b04c8784c2 0xb0c74c4e239296 0x78c7154e319afa) (w 0x25344d589ad12c6 0xd04148824a9c77 0x1e140f64e3f953e 0x2f9e71a8be69c8b))))) (q (q (q (q (w 0x35a22d0c66b0b41 0x3c3aa4d698592 0x35b61688d6c8eab 0x392e1bc83770021) (w 0x39364ca83e91365 0x105420b8459092d 0x9e60f082789cab 0x395639687ef1ca9)) (q (w 0xbce1f482f317a5 0xea72bc5c90bd5 0xd2c6f64e5b81ee 0x2ad454580849bdb) (w 0x157c19a86e8810b 0x23e612f88f89cc7 0x1ba2105c2a30415 0x217c545835100ce))) (q (q (w 0x11c2033c8690bca 0x2437d42a38ad2 0x39a623b85ea8dd3 0xe62648c00f1921) (w 0x2d3a737c09b013a 0x1bda5a7c5d9059e 0x7541384e9d8012 0x3a7e1aa82ad0482)) (q (w 0xcaa750ca97100d 0xb0c1714ea38576 0x3a7a752c35503aa 0x1acc1e34e9f8c7a) (w 0x11e42094ea7966e 0xfa4615441388fa 0x242c1f484169857 0xe6a754c09f0132)))) (q (q (q (w 0x37a755c09b013a 0x8ec19e4ead802a 0x3abe0628a7a8477 0xd02758c291067d) (w 0xb3c2754eb3859e 0x31947038a0c89d7 0x362a703cb2118cb 0x17640e24eb58a56)) (q (w 0x3ae612381c49d6f 0x158e03088130ac5 0xc7406b81a71801 0x226437d48138a62) (w 0x3aee2df87369803 0x15d62ba8dc70de9 0x1bda6b6c2411ad9 0x15de44c8577111a))) (q (q (w 0x1a42446c49d0855 0x212432d8bd104ee 0xe0438142779446 0x213a75fc6751d7b) (w 0x36da760c5f105e2 0x240a339c37b0ce6 0x13ea761c9131d52 0x288c42f81e3056a)) (q (w 0x13ee42e89fd10ca 0x1c0a339c2c90ce5 0xb046d94ec58cea 0x3a5c5128b489b67) (w 0x25fa763c3e9144b 0x64c0944ec9950e 0x9841b141898312 0xad45be4ecb914a))))))) (q (q (q (q (q (q (w 0x30462e38c1096fb 0x25cc4bb88eb12f9 0x1a12766c97b12fe 0x412767c091011e) (w 0x7547454ed18626 0x3b561b38cbc9da7 0x2d9a76bc45d0bbd 0x24419c4b6787da)) (q (w 0x26ac32989ae8673 0x3b6e1af8ed29db3 0x24ea76ec7970ef1 0x254a76fc9ad1436) (w 0x3b864e189691d2e 0x27144b58e9712a9 0x25fc54e894692ab 0xa8432d8bce9dc7))) (q (q (w 0x2a1c1b387709dcb 0x210a3b8c2b50696 0x3ac17c48439062 0x2564763896e9dcf) (w 0x40a763c983132a 0xf2c4644ee9802e 0x134c2eb8e769193 0x239c16081bd0d82)) (q (w 0x6e401e4eeb862a 0x71c5214c2d985a 0xf2c17282e3018a 0x132461689149487) (w 0xc5477585330996 0x29dc6674c2d956e 0x312e2998c4a999f 0x36c190852d1151)))) (q (q (q (w 0x71c06282e69153 0x391e7238b949ddb 0x1252777c2b512bd 0xaf45cf83c51406) (w 0x1d2c4248cad1686 0x196443a8877103a 0x23bc4d38ded150e 0x6ac4ec895b117a)) (q (w 0x129426584c9107a 0x252a501c5bf1dd6 0x20945ab4cad9bda 0xf2c19d4eeb953a) (w 0x269c72389968677 0x3bc62978ab69c8f 0xba228bc51716ad 0x265a133c26504ce))) (q (q (w 0x293a779c9a70796 0x4472c4ef58076 0x159c29284ec9cb3 0x2fe05f8ef7897a) (w 0x39c277cc65313a5 0x323c4c84e718122 0x37a77dc9af1342 0x22b461040b7816e)) (q (w 0x3bc2456c7111c16 0x2dc1714ef18e26 0x271205bc26d1b5e 0x58c06f4efb9df6) (w 0x345c74b40df816a 0x1c3436c4efd856a 0x2d1e15a8b469dff 0x2612780c3150db5))))) (q (q (q (q (w 0x18d2781c52f1dfe 0x1b8242dcd6b10b6 0x14cc3b04f058646 0x28262598a088ec3) (w 0x1b7a5f0cbe11331 0x11943254f078a42 0x321459589709e13 0x3c2e4da89851286)) (q (w 0x26644998b4712c1 0x3a1e74389669e1b 0x38aa787cba90f6d 0x27aa32fc65f03ce) (w 0x9bc0314e2b8cb2 0x14262848c6e80c7 0x10ea19bc3371d11 0x1644706443b88aa))) (q (q (w 0x2d862ec8b6088ab 0x279a637c4f91c01 0xb1471249e78baa 0x36960088da49c03) (w 0x2fda706c5c71c1d 0x78c6da4bf78586 0x36ee0398dba9b6b 0x303a459c6831165)) (q (w 0xb0c71f4c0f811e 0x30366548c0c9c1f 0x2f2a5d3c525174d 0x27c6834bcb9952) (w 0x1f3e65487ce9a0f 0x33fa035cca900d5 0x3c470a4cff9952 0x360a70ac2f701e6)))) (q (q (q (w 0xa4431b8e3508ca 0x65c55e860115ae 0x162c2e885950e06 0x3082712c6770e1a) (w 0x382e38a8e0b14de 0x2e9a459c3811165 0x172c6984ba78e26 0x14c42508c049a63)) (q (w 0x38fe41b8746980b 0xb2c7198e810d81 0x194c4cf4e338022 0x4c00888149d03) (w 0x1c2c7624815801e 0x3b1659789709d13 0x18447824f119286 0x3b1e76389b29e0b))) (q (q (w 0x2532744c3811d11 0x2d2c5a34d119a22 0xe046f34b4b965e 0x3c5606288829e27) (w 0x269a614cc290d81 0x3a5c4ad4f178b16 0x2b943db86110f4e 0x1c5c4b88f0b056a)) (q (w 0x23244e94e97894e 0x183c61689df132e 0x1c5c74b8f011b0e 0x1b9a464cf170b16) (w 0x25c41a582b51a76 0x280c7174c2d93be 0x391c204852f1542 0x30b42c589df0696)))))) (q (q (q (q (q (w 0x3c5c253858b1192 0x23262c589b50b7e 0x3bc44438b051e15 0x2ea438989d91116) (w 0x22b42b587131b1e 0x162c4e5858b1192 0x222c2c589849117 0x14d430786de9117)) (q (w 0x1f5e2eb87d68a6b 0x1a422bac5750de5 0xfac72b48ad8542 0x280e153895a9193) (w 0x2e82582cd130495 0x4c5e08cbd1ad2 0x209454e4ba18ffa 0x25c44ad8ef91ca2))) (q (q (w 0x3bd2412c9d913a6 0x30b665187d7007a 0x272a651c4451af9 0x215c4eb4825904a) (w 0x344e15c872290af 0x25bc3298eeb12b1 0x1c2c5d94d6993a2 0xec01e830a8e17)) (q (w 0x361e55e830a8077 0xf7a2bac5770ae9 0x3ec57943df88da 0xb241bb8c5e8aef) (w 0x10bc1d68c2295e7 0x293c55e8a989847 0x38be1908f0698bf 0x32724aac95512fd)))) (q (q (q (w 0x328c3194c9d859e 0x391e75883409947 0x41c00780c305ba 0x327401f81450b3a) (w 0x8aa083c4c30586 0x1f52115c2ab03ea 0x361e07d831b1b0e 0x2842463c51d118d)) (q (w 0x284645788e3122e 0x193a72bc2970c6d 0x275a74bc07100de 0xc6c0344d699ad2) (w 0x3a1635f8e5f1d0a 0x2e522bac7130ae9 0x32144cb8b151b32 0x36664d389cb136a))) (q (q (w 0x1aba758c2c31c8d 0x18445254ef58516 0x1abc2d886d89e0f 0x38c61368e309e17) (w 0x3a62785c7171e15 0xcf409f814511f2 0xa6a78bc2c3153e 0xb44568429b845e)) (q (w 0x3a1464e808a95a3 0x9143eb8343028a 0x3a1604780930592 0x394e1bb83791ca5) (w 0x3c6671a858d0719 0x366478dc52f1541 0x110432382a29e3b 0x37dc72f8e8507a2))))) (q (q (q (q (w 0x1b420180f70b12 0x3c5c6be8355093a 0x3bc416183070612 0x16347298d99062a) (w 0x171c312406d9e3a 0x2d3c3eb883c81ef 0x256c2df8eeb0ca2 0x11146d089cb13b2)) (q (w 0x35f4412856912e2 0x1b478e82c31e2e 0xa446518e468547 0x16242c68df71aee) (w 0x17642eb883d028a 0x18da3ebc2c31e32 0x28dc148883d0bae 0x16346d08d77071a))) (q (q (w 0x38c2651c569088a 0x35f4327806f1ada 0x1f5e2ba87d71946 0x1c4c2b583590ded) (w 0xa8c3eb88249947 0xe32036cf1d00da 0x2ab2151cd771dea 0x3664297806d0e2e)) (q (w 0x28fa036c5871116 0x162c03647d78642 0x17ec24585fc80db 0x121c24185f89117) (w 0x17f45fd85f8947f 0x39e40df884a955b 0x212c6e04d6d8c02 0x7f62fd81fd037e)))) (q (q (q (w 0x17f2425cc7d131d 0x203a6ccc03d007e 0xa64343480f8996 0x2af43ff85fa9c63) (w 0x132c6cc4e53955a 0x8fc1a04e5f8992 0x121c24189e69cf3 0xf2c2e08b169d0b)) (q (w 0x2f3c1a28f169deb 0x1324265880b054e 0x212e3e4884a9e2f 0x3c66120863d0c61) (w 0x276478eca9d12b5 0x152c0ff87f49e3f 0x24c04886bf0d5a 0x1b045cc81c08d5b))) (q (q (w 0x12342fc860b0d5a 0x1b4049880d0912 0x16a42d686d88383 0xa3c14985fa8b53) (w 0x1fd666489968d5b 0x2074790c9a713a6 0x16c46094f2390ea 0xa3414485fa8b63)) (q (w 0x2c165828342851b 0x304e4ef8f230dcd 0x194478b8c2d0719 0x2144044801b0c16) (w 0x392472f8425118a 0x132c26486bf00da 0x10045bb48c59b1a 0xd0c72982990c12))))))))) (q (q (q (q (q (q (q (q (w 0x35025bbc0110486 0xd0c0f781bf0d0e 0x23145bb808f032e 0x1afc26484c30a96) (w 0x23160e0806d1b1a 0x371c19b84410a9d 0x1094389856b10c2 0x15d4036880f0d82)) (q (w 0x109219bc8c50b1a 0x203c19b84c90aea 0x35b219bc06d118a 0x7bc34381fd1a7e) (w 0x152c5bb808f032e 0x641678e2117b2 0x1b40e0880f066e 0x122424685f88383))) (q (q (w 0x19c41468f0a83df 0x7f630181ef0026 0x366400786ad15a1 0x180c0f78e5303fa) (w 0x7f603681c10b1a 0x7f457d858d0021 0x1b40e0860303de 0x7f647c83408383)) (q (w 0x2c1219bcafb0021 0x1096047808905a2 0x10a401c87a51b41 0x354c21944898862) (w 0x122401f8da11746 0x17542e9852f0dbe 0x7042d885a90ba2 0x2b44045448980da)))) (q (q (q (w 0x2b422a5ce3d0526 0x37042ff808b051e 0x38c42ff454b8a96 0x1224200854b157a) (w 0x17542e985870b12 0x122603681c10ba2 0x152e2ea85d31079 0x15ac6e384631b41)) (q (w 0x17441a28c130e26 0x3c723806d0382 0x70435e854b028a 0x162403684890c12) (w 0x15d61c68b048913 0x152e036854b0381 0x3c568828715f1 0x1c5c2c482a30a96))) (q (q (w 0x1b424486030b62 0x1b7c08e804c850f 0xfe428e8c230a1a 0x1c5c780411d8d76) (w 0xa1c03684890c06 0x50c0cb8424850f 0x174c2ea85d1050e 0x33220e0c06d0382)) (q (w 0x162c0e042879a16 0x10961be87408547 0x3702244c32110e5 0x19ec31b454b8cda) (w 0x25f41e58e128d0f 0x1e964ba8e2712e6 0x1b62407ca151105 0x305c5e448618e26))))) (q (q (q (q (w 0x3342462c1f90632 0x180c2a54a158cf6 0x3ac4178b488a97 0x2722417c3e903c6) (w 0x1adc6944ad19d8e 0x365c31b4b77905e 0x2f2665a8633196a 0x1e9a294c5291541)) (q (w 0x13ca438c34b10e2 0x2af460e4c1381a2 0x366a60ec339070a 0x16fc5bb4c239daa) (w 0xdbc01b8d2a985b 0x342e2a884f099a3 0x3882694c069061d 0xe043a04d3f8596))) (q (q (w 0x35b62e986c09a83 0x51c1aa825f0681 0x2d1c4b74d998586 0x368655e86409b37) (w 0xcf26e0c6291391 0xb3c00882431c36 0x29605286c48487 0x8b615681d50459)) (q (w 0x286c4f7c36f13dd 0x1adc25986590be2 0x2c942588bd30d66 0xc225e9c3e901d6) (w 0x37044bd4e1b8626 0x265456589b29c63 0x10b6026842c9597 0x36e271ec6271359)))) (q (q (q (w 0x8ea724c6e90012 0x2b344e4423b86fa 0x36e60318db89d8f 0xc3a76acb0f1305) (w 0x7ee1c081fb0596 0x370a785c04b044d 0xeb41ed4dc383f2 0xf6e3068d7a875b)) (q (w 0x385214dc29d0535 0x12ce25986b713de 0x27be18a82c11bb9 0x35ee4d18bef1349) (w 0x3c5e1e280950f91 0x2852791ca8712e9 0x2f42792c5d10c16 0x29f46484f278cb6))) (q (q (w 0x3ca61a3874294fb 0x1cbc3a183470729 0x12cc5134f2b9cde 0x2df21f6c3eb07da) (w 0x217451189fd1192 0xc3a259c6cf10ca 0x289e16083071da2 0x3b466af82f10be1)) (q (w 0x264a796ccc912e5 0xf2c5774f2f8796 0x17540f9888a9e63 0x3cd611b86269e67) (w 0x25a279bcf2d12f9 0x13fa79cc97d06ce 0x386a79dca0d01e2 0x28d270dc2c101f2)))))) (q (q (q (q (q (w 0x195c1198a9d1086 0x3cf60f38bd09087 0x1a443478ca70e5d 0x1a4244dcccb1136) (w 0x1f2c3bf4f3f854a 0x3d0618e82e28f97 0x220a125c25f0495 0x3c01d425f8baa)) (q (w 0x2c8201dc3831bfa 0x6fc1014dfd9e76 0x3d0e15a8c3a9e77 0x3a8279ec65b1e79) (w 0x1d5c2804b099612 0x2f840868f0c9d43 0x4364cc897512c2 0x3a625f0c3af0801))) (q (q (w 0x32b44d24e999be6 0x366e6cd8940995b 0x2a027a2cce110e9 0x2d9c6834f478c16) (w 0x21946878a8b1446 0x172c6fe4b6790be 0x3d262538a330b92 0x2e7a7a5cb1d1329)) (q (w 0xfac7684f4d9a0e 0x1d147a48b910d6a 0x3b465458919094e 0x1cbc3a686570d21) (w 0x3c00888169e93 0x357476848178026 0x2194511885f1516 0x3b46366885d15b6)))) (q (q (q (w 0x2cc27a7c48f173d 0x3b4278bcb451e2e 0x1ff453e4ed18e36 0x4c72c4a7d9782) (w 0x3b2e0b78eca9cb3 0x268a656ccad1341 0x11d43114f2f9e5e 0x5f40bd82f69ea3)) (q (w 0x37413680749ea7 0x3d5616182e51b02 0x1bcc7abc57f0011 0x27027acc7130dea) (w 0x5b40954f5b8952 0x4ae06e83210a5a 0x5b625f84c11079 0x179c592840b0d2d))) (q (q (w 0x1e3c55a8adb108e 0xa9c613878d0f16 0x2b40ac8a0a8f17 0x1bcc23485ba82b3) (w 0x269c7798b16907b 0x5c0844a0b990a 0x7440f88228984f 0x12a425389a88453)) (q (w 0x271c50789ce9ebb 0x321426d4f5f93aa 0x2cec72b4f61934e 0x3bb677684da9caf) (w 0x1eda7b1c06319c9 0xd6c5374f658b9e 0x37c21adc6f50de6 0x1a440968255041e))))) (q (q (q (q (w 0xe7c1f7420f9482 0x3d9e292886087df 0x20a440187a917a5 0x346668c89c09ed3) (w 0x304e29684c11825 0x13c400b858307b1 0x40e0ca8dab0206 0x33a27b5c31f0db9)) (q (w 0x1d2674c5130976 0xb3c73c4f6d9cda 0x3dbe2a88d389cf3 0x40e25d81030a19) (w 0x33a456a80911b55 0x2eae38b8baa95ab 0x30d2146c28d15f1 0x3d745ea4c47988e))) (q (q (w 0x33a6337826897ab 0x27fa7b8c3cb1c11 0x13347104f738aaa 0x250c5a58984899b) (w 0x25c44da8c851eeb 0x26e477a898a9eef 0x3bd64d48bd51336 0x136c7bcc3cb1329)) (q (w 0x2eac2664f7b9afe 0x1b642928015058a 0xbea266c6030e2e 0x13327becc351b2a) (w 0x17f43378bfb0b1a 0x133630185d50bf2 0x257c4b783cb0f21 0x384a3c8c96112d2)))) (q (q (q (w 0x32144e98985056a 0x3d744cc4f7f9de6 0x3dfc3c84bd597aa 0x14bc2928c6b1e02) (w 0x180c5d587170db2 0x25d471387e08f23 0xd2c4ef4f5d92e6 0xd1417480c51eba)) (q (w 0x14942978bab0f22 0x354435e85bd0db2 0x1c5c7808a81099a 0xa541c247918c06) (w 0x19b438185ff0b2e 0x1c5c7808e0b0f22 0x80c2ff47918c06 0x3d76301866d17be))) (q (q (w 0xa541478beb1b7d 0xa262ff82030512 0x282a6dfc1910b4d 0x64c04480c3018a) (w 0x19c46df8b050aea 0xa8c7ae82890cde 0x16f435d86bd0f22 0x2eac63584cd1aa2)) (q (w 0x14942978a811e02 0xa2630187170db2 0x100423f809319d1 0xcf40c78d7688ff) (w 0x16c435844cd8682 0xb540eb826704da 0x11fc14486db05be 0x2a045d586d90a5e))))))) (q (q (q (q (q (q (w 0x249216ac6030e2e 0x11fc14482d50baa 0x1b642978a811756 0x25ba144c6030e2e) (w 0x1f6c20a42d59b12 0x26cc7bc8043164a 0x25044ac896f134a 0x162c5ea42df932a)) (q (w 0x16c4146447f990a 0x180c33685fb0406 0x36347bf428d8e2e 0x1b64292852f12e2) (w 0x174c1468d510762 0x3c0454082890032 0xa363018bab0e2e 0x17ec10186ad0c6d))) (q (q (w 0x35441d7828d0cca 0x2a0414480190ba6 0xa2630187171e02 0x22dc6f9816703f9) (w 0x1c4469183590dea 0x2cc40741fd8586 0xd9454f40b39106 0x15d60dc80b2851b)) (q (w 0x360c31745b19532 0x2702356cc6b0cca 0xd2479446b18546 0x1e462928cd68e23) (w 0x1f6e487858b124d 0x11ac1d48c8700e9 0x5ce03181730bae 0xea621b865d0c45)))) (q (q (q (w 0x19764b88f751369 0x2ab2407cda90bf9 0x25ba487c50b032a 0x24965da8983056a) (w 0x65408285091475 0x28ae2358a2a8a13 0x28ee03782411b59 0x2372556c57b09e1)) (q (w 0x183c68f48dd893a 0x2a2c4248f4c9757 0x2bf25dac7a70f56 0x14bc5d54afd8976) (w 0x144c57e4bab902a 0x2f043fe8a4e95fb 0x19442478268990b 0x30bc0f18bd118e2))) (q (q (w 0x32f41448ae515ea 0x324442a83cb190a 0x29140098011001e 0x135c3fc8aed0fe6) (w 0x215425483cb0aaa 0x2b960088013001e 0x3c5728e0b10a1 0x1b2572c0110026)) (q (w 0x3c57287f10512 0x1c5c5d980130022 0x28940fe88068fe3 0x21442c88de907d2) (w 0x18446488c85197a 0x1fc43018af50b7e 0x37dc0098011001e 0x28962aa8a7883fb))))) (q (q (q (q (w 0x1b448884a903fa 0x21543f8860315ea 0x7f60098011001e 0x8345bb88a9185d) (w 0x37a46428cbd0072 0x4400981fd15fa 0x7f62a58af5001e 0x16fc0fe870b1015)) (q (w 0x2bd400780110026 0xe45d58df70a96 0x44009800f007e 0x152e2c88df683fb) (w 0x2f043f8ca4f10a5 0x4c008800f0ffa 0x1b942a885ba95cb 0x2e9c1748c551a8e))) (q (q (w 0x38c42a848f068a 0x21343e38cc9173e 0xb0c39a882110f2 0x1e2c0e38b4b100e) (w 0x3114617881501d6 0x190440b8ae50fae 0x12bc386803f0ffa 0x152c6f4858b1222)) (q (w 0x4c0fe801b054e 0x33423e3c011001e 0x6c435a82b906da 0x1eb410a82f905f6) (w 0x97439a81e30f26 0x162c48884af0f7a 0x6c2a58de9054e 0x44007801303fa)))) (q (q (q (w 0x30ba3c9c7c715ea 0x1c343c980eb15ce 0x1ff43f8854b1bd2 0x4400780131782) (w 0x1e4c7b5880a8f27 0x1c340098011001e 0x2c9405188008f27 0x3d1c57a83e90796)) (q (w 0x37a45e08c5f197a 0x12c46ec40a38a96 0x32456d8807028e 0xad415c81c7018a) (w 0xf2c3c58b171032 0x205c2e08cc91682 0x32446168af50c82 0x317c65e80eb0146))) (q (q (w 0x1ef40178bc10ffa 0x1c340fe801b007e 0x37a42c58911095e 0x3c29288550a96) (w 0x14cc61780110026 0x37dc3c9852f102a 0x19042e088168147 0x4c007803f0ffa)) (q (w 0x184c21841fd8022 0x2fbc3aa454b8942 0x2e74590478b8146 0x1d343c5834f06a2) (w 0x1ff43208af514b2 0xfc3de825d005e 0x24440088013001e 0x2b6c42f8a8b0b16)))))) (q (q (q (q (q (w 0x1d546fb86c510ba 0xd5c5f1478b8146 0xb0c582814900de 0x1e2c3c9c011001e) (w 0xd945d0836d06de 0x2bd23c5cdf70b16 0x308a3e3c1fd0b7e 0x8343c587f194fa)) (q (w 0x2bd40fe89e48f17 0x5240b387b883fb 0x3c3c98a9b0b36 0x21443f880130022) (w 0x4c008800f0f16 0xd946fb858b041a 0x166e2c88de882cf 0x30ea0b3cdf702ce))) (q (q (w 0x1d542c589110952 0x12a40fe8df70146 0x1d546fb858b1222 0x5fc08b41fd8146) (w 0x4dc0658047033a 0x28343b6875f0e76 0xe841e58b910e4a 0x135c2a18541029e)) (q (w 0x219c53b87b3155e 0xadc58886c910be 0xbc19381fd0572 0x4c008800f04ba) (w 0x162c48884a9041a 0x4de05187551bee 0x4dc40382b503f9 0x4de009800f0022)))) (q (q (q (w 0x4dc0bfca7d10a5 0x8340098011001e 0x44007817e826f 0x201a0bfc20d0026) (w 0x1bdc40b83591a06 0x28c3aa817f1b1e 0x214438485510952 0x162c48881370aaa)) (q (w 0x37dc0088013001e 0x4dc6b78854826f 0x37dc0098011001e 0x4dc2bd885482ff) (w 0x7f6008800f0026 0x37dc09b84ef10a9 0x1c96008800f0026 0x205c25784370a81))) (q (q (w 0x20446c78de90aca 0x1cac39787090b22 0xe5c152819f033a 0x1ef412e802f072a) (w 0x59c6fb858b1222 0x44009800f026e 0x149c09345658dc6 0x1594617831d01b6)) (q (w 0x1c941a2800908a6 0x4dc42a80391782 0x21a42f2885f0f66 0x4c0bf801b0d8a) (w 0x28c3aa8011001e 0x30343db403983fa 0x2e8455a820d026f 0x1d143be8a87100e))))) (q (q (q (q (w 0x19c3de86e50ab2 0x9745f7834f02ce 0x2a2c2c88de9095e 0x28c3aa86c510be) (w 0x4c007803918aa 0x37dc2c589110022 0xe43e38df68073 0x59e4fc8b788073)) (q (w 0xdc506803104f1 0x2a5417980eb01e2 0x17242f981dd15b6 0x1ad417c82f50306) (w 0x78c4328a230bda 0x1d42018c85d13fa 0x2b6c52c84fb1a62 0x30d41b88373056a))) (q (q (w 0x166c42e89fd03c6 0x32443de825d005e 0x1b142c589110072 0x4440380a30eaa) (w 0x1d520bfc013001e 0x3c00880a31612 0x6743a641dd8026 0xc4c14f8b21185e)) (q (w 0xec1ca83970416 0xd2c51382c106ca 0x29640ee85590ab6 0x5fc42985911bd2) (w 0x97401787fd100e 0x4c008800f0f7a 0x162c48880391922 0x21a42f2885d15b6)))) (q (q (q (w 0xee05187550d8a 0x1c241e08f570de9 0x30846f988b682ff 0xacc62e8e590e0e) (w 0x290440b81c71982 0x2194424817f1b4a 0x1d5401c8c910d8e 0x1baa0eecab50146)) (q (w 0x2d0c26b83c502b2 0xea0fec5551afe 0x2d345af403b9742 0x7f442a803b05da) (w 0x97401781c70392 0x21645458a770f7a 0xacc55a80391922 0x24440ee8c550f6e))) (q (q (w 0x3c05185bf0b16 0x2ad452080130022 0xec257859a8077 0x28c3aa86cb10be) (w 0xee6fb858b1222 0x2ac20eec0431ca9 0x1edc61781fd815e 0x28346318e95018a)) (q (w 0x1d1442a83bf05d2 0x72447883451642 0x5742aa81c7039a 0x1f2459b86e70aa2) (w 0x1ef412e802f0dca 0x23542c58911102e 0x2b5c35e86bb0c82 0x1b2c42f8a8b156a)))))))) (q (q (q (q (q (q (q (w 0x2bd453188150cda 0x4c007803f0076 0x32443fe8df70022 0xbe05187550072) (w 0x190c2a8881f10a9 0xbc42887071842 0x2054365885f14ee 0x1ff4051875514c6)) (q (w 0x3c01f803b15ea 0x162c48880110026 0x1e4c611402f9bee 0x162c5e08365061e) (w 0x2bd43fe8df70c82 0x4c007803f0076 0x55465f42798022 0x37fc35e840904f2))) (q (q (w 0x194432a845915ae 0x9741538a9d173e 0x179443288490f7a 0x17840e68b3110d2) (w 0x1d54365885f156a 0xbc00d85c10146 0x1ff46fb8641102e 0x3c01f803b15ea)) (q (w 0xe464880110026 0x2a7432a8f48801f 0x4637386e502ba 0x26244988b4b12bd) (w 0x33244b4401392e6 0x24b419d892e8037 0xec42fe402f9266 0x372c5ed403994d6)))) (q (q (q (w 0x2a7a01dc2c306b2 0xb0c0a48e47071a 0x5c40dd84aa84bb 0x98c55980751d32) (w 0x1bdc23782c30d72 0x12aa13cc3590dea 0x36ea0b8c06f02e2 0x2eec03a8bf7016a)) (q (w 0x11bc161801502e2 0x5c61ac86f50dee 0x9e42c585710381 0x1c4c1ac86f702e2) (w 0x9e6049838c82e3 0x1c0a14fc46d09d9 0x2682179c339091a 0x175c225433b9d02))) (q (q (w 0xf0431886330afe 0x9842b586670b2a 0x19453786390dea 0x1bdc2c08bba80cb) (w 0xdce1c1800e86e3 0x3a1e0c51910c1 0x370c00744ab8b2a 0x28d227dc3810706)) (q (w 0x20cc50786530366 0x6ce4328a2310be 0x2ab22b2c4a91911 0x80a2c0c0db0a4e) (w 0x331c682459b8372 0x14c4025854a8b93 0x1c8c21c81508a97 0x1f520a8c2b70572))))) (q (q (q (q (w 0xad44b146438626 0x2d1c49c46b992ee 0x24e2383c97b12ce 0x17042df893b1c4a) (w 0x1d562e88cec8e4b 0x3a3b6c45b173d 0x26f2338c6710cde 0x27023c5c9a30aaa)) (q (w 0x1ef64d387938aaa 0x7e43e3c6070ea9 0x1fc62c68d828fab 0xa323fec5d11705) (w 0x1ad437382f5068a 0x250c1598908851b 0x26d42578b250f6e 0x16341f083fd1382))) (q (q (w 0xeec0e3816d0772 0x2c742ef85e1134e 0x2b6c3e381d9051a 0x217455a8a8b13fa) (w 0x92409c86cd10be 0x1f544b885d10032 0x1ff400789970c7a 0x126c250863913be)) (q (w 0x1aa43168a170d5e 0x5d2316c6650c0e 0x269c6d380d3169a 0x2a2c4fe828d163a) (w 0x1b3442f885d156a 0x7cc59d803d0272 0x17ec0d189df03b2 0x1f544b885d10c5a)))) (q (q (q (w 0x1ff400789970c7a 0x1aa450b84a10c72 0x181c33286af0936 0x34e3f88c6a807b) (w 0xf433285d10c6e 0x1abc24d87fd001e 0x181c33289dd17d6 0x30c43df8c46807b)) (q (w 0x1a9c22f80d2851b 0x126e33285d10c5e 0x285c1ab8c1b17fd 0x277c14689850936) (w 0xa744b881d90cca 0x2cec22f8dc6851b 0x18c431786a70df2 0x1744146863914de))) (q (q (w 0xaac15686070cca 0x17442fd87d5007a 0x3a146c6650c0e 0xf4155828d03de) (w 0x1ab201ec6070ba2 0x301c03886070ba2 0x269a146c2ab001e 0x34c317445f8aaa)) (q (w 0x19942e88071051a 0x34546af40d38c0e 0x100425784330a62 0x2445e183e1136a) (w 0x18bc23084430bf2 0x25c430381f3043e 0x270403a82ab0faa 0x19942e880d31606)))))) (q (q (q (q (q (w 0x174430385fb055a 0x2fe4007421f8cca 0x17440698075043e 0x1a8c15582ad0cca) (w 0x18a44c240d38d4a 0x5ac0b0833f043f 0x3744d3428d93be 0x1b941a2855502ea)) (q (w 0x2a2c4ef89c117de 0x1aaa155c6c910be 0x153a156c6650b6a 0x4e4155413b8276) (w 0x7cc2e886370492 0x311a09cc13b0346 0x1fc409c413b90e2 0xb4414682aa8273))) (q (q (w 0x16241fd803f027a 0x17e409c800f071a 0x261431e8a170cca 0x2e0c0f982ad0276) (w 0x1d540ec80d30ba2 0x25c438a89df0c0e 0x1554585403f8faa 0x270409ec9a70273)) (q (w 0x5b64ef8e5f02da 0x7cc0b68b6d007d 0x277c30385d10eaa 0xfe4ee803d0e2a) (w 0xfc31d849f0d55 0x19944ee803d01a6 0x1b944ef403d8c0e 0x234045800e807f)))) (q (q (q (w 0x2dc32540898112 0x1324044408b8712 0x65c55e408d8996 0x3a05bcde50c02) (w 0x712069c6790cf6 0x19e4050416d83e6 0x307a050c5d10126 0x9b40eb428d8d7e)) (q (w 0x28b42d5842a8557 0x3742be84f0855b 0xfee487850c85a3 0x11862e983fd0b1e) (w 0x126e1f983d30851 0x1b522bec2471d65 0x135c1e380c9018e 0x21a1e3c4a91afe))) (q (q (w 0x134c0478193040a 0x3a102c2c1062a 0xdf400744d38b4a 0xe2437a45a586fe) (w 0xcf40c7838c8c5b 0x3c4c051463d8682 0x293a351c5950b2e 0xdc2352c1d901c2)) (q (w 0x83a353cd8f1eae 0x49a354c5530aae 0x1ab6296832101b6 0x13ca36ac3771af1) (w 0x35f416e84f108d6 0x76459f46f98d76 0x17ec3e784110f7f 0x195434b85550ab2))))) (q (q (q (q (w 0x2a7459886e50ca2 0x14dc52047c7854e 0x1f560cb800e8a6f 0x131e26384c50111) (w 0x2d40b185990291 0x63c2d1800e8fe3 0x1ff619e83410c7a 0x1f5404885a30719)) (q (w 0x175c04480b5067e 0x91c17484c70d82 0xb0c18a87fd11f2 0x63c3f8800e867f) (w 0xb9447c833d0682 0xcfe161833f05c6 0x2d40b1858704b9 0xcf41bb837d011e))) (q (q (w 0x9761618e47048a 0x41c039844b0479 0x14340eb82ab0bae 0x24c1618c9d0d82) (w 0x18dc232844a820f 0x1314261838d8c62 0xa8c22544c38d76 0x175c2898073047a)) (q (w 0x1b0408381d70556 0xba417284c3193a 0xddc14c8b1f04ba 0x24c1228e47067a) (w 0x3022083c33f0586 0x345c61a423d8cf2 0xb0c1a0425d856a 0x2c641e18742867f)))) (q (q (q (w 0x9e604882788787 0x3c7c4ad8479173d 0x17140f547f18d16 0x39a434747fd8b7e) (w 0x337437248078cb2 0x20463898c4a9017 0x19a6334866b001d 0x1a7434d818b0b75)) (q (w 0x46405580cc8cd7 0x13844ec40cd822e 0x1494525469b8e2e 0x642ea8a6a8d3b) (w 0x205e7508752902b 0x186a40fc597001d 0x207a426cf011de2 0x21466a0881f8b2a))) (q (q (w 0x35e06b831305c9 0xb1616282c70111 0x363c1b880631eb1 0x1a8e351884c858f) (w 0x2292316c3610c59 0x203c2fc484d8ca2 0x1bf62bd86fc901f 0x172c3db81b50be1)) (q (w 0x214e1e58e028b97 0x25244a5894f12b2 0x2d40b1803a90ab 0xb0c1ac8bad0682) (w 0x58e18f82e48077 0x25d21a0cf5b134d 0x21c64bd897314f2 0x207a45bc1970e05))))))) (q (q (q (q (q (q (w 0x30c044402b8056 0xac75f83728187 0x12bc4e0402b8b2a 0x12bc4b248d5936a) (w 0x20bc4db48f192c6 0x262c4a7893712ca 0x243e35b86b3095e 0x40c0ca8dab09e5)) (q (w 0x3afc40f41038a1a 0x25267058ba69223 0x296a4fcc4371b89 0x2a244b04a2783e6) (w 0x26844a5899f133a 0x19f433f800e945b 0x24dc50f89309497 0x298e2df8a1e94b7))) (q (q (w 0x82213cc2790985 0x2ec0a444c3852a 0xa4c5ae834306ba 0x123476786851b6e) (w 0x2ee164837b0e06 0x1a1665187131679 0x1194325826f1ac1 0x19723d0c7a11c16)) (q (w 0x12942c4858d18be 0x38842ea8bd911c2 0x1e842c581c1172e 0x35b232ec68500da) (w 0x2e5c32e80890992 0x1a14036858b0382 0xe2437444c98f42 0x382c264865d80e2)))) (q (q (q (w 0x6f42c38f768993 0x1bdc1378f091cca 0x7047a384cb0de6 0x1a14036858b0992) (w 0x384a0dec7131c16 0x11fc4b882b51de6 0x28f20e0c9d3130a 0x6f62b581bd0e26)) (q (w 0x358c30585b31501 0x359a265c06d0993 0x1b9a191c52d0646 0x151e4e989df0a8e) (w 0x1b7a342c7670bcd 0x2fc18f84cb0a4a 0x1ba626581bd0c8e 0x149438b831f0dc1))) (q (q (w 0x132e37486110996 0x2bfa370c1971ca5 0x2da285cde50a16 0x361c3ff82cb059a) (w 0x14844f083ff032e 0x142e468850a816f 0x65c05b86bd1b0d 0x14844f083ff0a16)) (q (w 0x2bac26340b78636 0xc6c07d80b70d7e 0x362c2dc8b6e816f 0x276207dc3210a42) (w 0x16145dd43ff8fae 0x2c9c0e2450b8dee 0x2334524862e8a43 0x36c5c54585996a))))) (q (q (q (q (w 0x304c6de81088b73 0xc842968b6f030e 0x3ec5ad41098d5a 0x3ee02788a90976) (w 0x34c46468bf50ea1 0x2d2407986b30d6a 0x288c4fe8adb1b6a 0x61e432885d0062)) (q (w 0x1acc37284d10bbd 0x3c33c8adc89a3 0x1d9e25388888d5b 0x2672356ca150d59) (w 0x1a6c4a147a19c22 0x1ffe2978b1a8d37 0x222646988e50111 0x1c34381867f103d))) (q (q (w 0xdfc1be84aa9153 0x26ac688897691a3 0x234e4d789631366 0x12ae62d83830955) (w 0x13fc58a80eb1261 0x24f2470ce871d06 0x5842be49e187fe 0x3cc63b416182d6)) (q (w 0x25d419d8cac82d7 0x13844e24a6b933a 0x25464a88939131a 0x522082c0150209) (w 0x5c0a44015802a 0x2a60548088802f 0x22205ec0bd0111 0x2d40444149859a)))) (q (q (q (w 0xb362608088816b 0x22205cc0b90111 0x51404440c18182 0x33e0678088828b) (w 0x222068c0d10111 0x50404440ff81fe 0x22606a80888283 0xb3206ac2cb0291)) (q (w 0x162c6204149897e 0x130633b8b54859b 0x1b52321c2c10c85 0x131423046d58592) (w 0x35e16080d688c3 0xea22bbc2cb0aed 0x35473343a98b8e 0x29f62df8eea81ab))) (q (q (w 0x201a0acc02102b1 0x13e447048078b7e 0x2ee2c580ba91c3 0xb7a540c5bf1ad1) (w 0x17c10742df9bea 0x7fc0a486c0841f 0x1c1438145f78bee 0x2ace2c784a2953f)) (q (w 0x39da1d9c5f50765 0x7aa56bc5d30baa 0x316c40f4add8f0e 0x2c42575c70915cb) (w 0x16d45ac4af58192 0x1474550804d18f6 0x24740fa8bc28a3b 0x2bf60e68c7c9543)))))) (q (q (q (q (w 0x251c3d286150b51 0x25f44bd8a890b22 0x25e44ba84a912fe 0x1fec59447a58b16) (w 0xf2c41089771513 0x2c0e4b98f2d0b22 0x1ae44168d951a9d 0x25ec3d28b570b22)) (q (w 0xc7c4a38b03001a 0x1f5c38e808b12ba 0x15ec031826d12ea 0x1c242a889f108de) (w 0x19444be85c11c16 0x1d044bd408b9eb2 0x25dc649881f0e02 0x25d4297851912e6))) (q (q (w 0x1f5c23489491a0a 0xe2404586f70012 0x382c38486511eb2 0x14bc55a8f2c8117) (w 0xe1c41e89751002 0x243eb8deb1292 0x1c2445b897d0dee 0x2a7c40f83810b22)) (q (w 0x2a2441047a58116 0x27c64b98f2d0796 0x20b43eb8757070d 0x25ec4a3865316ae) (w 0x25d44f8800d0c2a 0x1e942a8857b0b52 0x16441c0897712ba 0x17040458a9f103e)))) (q (q (q (w 0x382c4bf870912fa 0x1b145148f2c8117 0x22c4c0897d12ea 0xa9c3bc8c0c870f) (w 0xefc0718a0d04aa 0x17944ae85df0572 0x21a44288ab51092 0x3b340d8885f10ca)) (q (w 0x17043a78d570d8a 0x225c4678e0b12fe 0x25e4257870912fa 0x26044b989770b16) (w 0xe1c27783450116 0x16a656d8b7a870f 0x2eba1c3c591070d 0x5543a147a58c26))) (q (w 0x12543a087eb06ca 0x19545cf897b08b2 0x73442485e50ca6 0x1cdc4328869182a) (w 0x23fc2cf86c70b82 0xa9c4c0897d112e 0x382c204870912fe 0x4f8c08b070e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14757800630218742456355),(2,18791727109),(3,15089733908562725355524),(4,16980213949),(5,1062978720179380399),(6,140754200355017),(7,13825851550),(8,4338012231458949414606538594071917519848914948),(9,64684910884781741117685832),(10,981874339568910491),(11,981891931754954907),(13,13135135722855268425782),(14,140754200436937),(19,140754200363209),(20,10330568524683647590420),(21,1153061709319905463),(22,139104932921545),(23,524942798422912760669062897688),(24,7646740798518372369754638820360196),(25,188022327492615),(26,2089281327771039405301756061679620),(27,2089303612203088261587729672962052),(28,70126220951341723637317798),(29,1139530565042913444),(30,9372063014658963726505),(31,208924256993372),(34,145138219417609),(35,145140367032329),(36,13423018121),(38,11275534473),(39,13423149193),(40,16107577515),(48,15089778950057228369924),(49,15906611389),(50,1153061709319905515),(51,207266330951709),(52,117658147291287),(53,7220792857520113186820513750712326),(54,136904634491092),(58,13691617436),(64,14942214005766452543494),(65,101167015632933),(66,1878102211629654123),(67,136901949841574),(68,117111008805013),(69,9408979025202498715706),(70,14698569890),(74,188186834760201105790816354310),(75,20770769650273719131777556246398287876),(80,71032915230477703850590370),(81,136903023509662),(82,8121016388),(83,188572821504050),(84,13020446739),(88,124824616366432827151122451),(89,64079857643127574895984791),(90,106663500800149),(91,1121523315238166681),(92,116011497177237),(93,633902378470248627224138178743),(94,116011497177239),(95,1121526065225490645),(96,116011497177243),(97,63475763668198435427893396),(101,1243008891927830546),(102,84634990354072692666343432),(103,106663500783765),(104,959373384130699413),(105,131407411994782),(106,71032361864188688435003575),(107,103366375219353),(111,116558635663509),(113,111232982473814758109184048),(122,873787398823288983),(123,1630363545429139498),(125,9187437925391364587673),(126,968380583385489559),(127,968380584794800279),(128,99135717629538678218235929),(129,5131984484808465964665015606100120),(130,963859941059395735),(131,75264303209102596143120536),(132,9187437923192341209224),(134,529902416745590867123740753990),(136,25502392365),(142,616564265785075222772851482792),(145,274854729019061305799199555590),(149,1121513415740956808),(150,23891075107),(155,1032549597935292788155946991656),(156,68727597654101),(157,9371765713300070260774),(158,1144030861974249563),(160,873801142920011931),(162,986394983572717723),(163,112162736734356),(164,14295916706),(168,297102274976549676070476648937060568542410028840173572),(170,175926021586973),(172,1541626556400713137611967782060038),(175,162730741145638),(176,1058448727709327517),(177,1121499673255026836),(179,4464575984433589985302),(181,1540278907021221919),(182,69823804812800355059663011),(184,16980582587),(185,1058467421688979645),(191,17114833132),(192,16980517051),(194,15975290227836303171606),(195,7646723462521491906673767409041412),(196,7969853728537095381128),(204,11584825526704914251795),(208,1297054836638056472),(212,88521290514584),(217,1697919189107138595),(219,1657386792460804144),(222,139104932937947),(224,76775423585642330577125558),(231,1315075283132653602),(235,94569275629730),(238,446469076174420962374633225212215601266694),(244,10846928735012546469922),(245,10847144907794660253730),(246,732949363068065809792615391240),(247,127558852821199),(251,9408879933363896836265),(253,1148518522038804630),(254,36572699497683416791547923),(257,819750800968704162),(258,9187514477238241476767),(259,1035927981128999074),(260,1035927981531660455),(261,1441220604396412969),(263,61151708623732728287013357033615392772),(265,53881573097508),(271,139650460000377),(272,1035952723227951303),(273,1049442079217098900),(276,8560118013149324796040),(277,72846340749794557503545480),(278,8892375579808234807432),(285,9408686257138100986029),(286,8671010170416655884454),(289,9408767322481753350302),(293,1053937981793280162),(294,117112149319766),(299,14021182889409192509485),(301,1914088669464338473),(302,3615931167705336832038),(303,8523418180336242458772),(307,97868414558356),(308,77380144857964063808143528),(314,1342104578082299938),(315,233653805047855),(316,628945479714178354659320053930),(317,1333126515751460872),(318,8338730053320861573163),(319,1540278906819698713),(323,202867076669513),(324,16712081639),(326,954879131828650136),(333,8781505959233354866731),(335,8744747601617900683469),(337,136903896236219),(340,8892371085556134215816),(341,130303403532450),(342,66801121482021739639095432),(343,97318457409704),(344,72544109294885952004866184),(351,14351828127814655426578),(354,1589427),(355,140754468937963),(358,140203772371034),(360,118761551708317),(361,245135098992517561557031370756),(362,1135009372893061174),(367,5111697122537483046544695589044294),(371,101167352021140),(377,1153061706232447158),(382,117277905927059490474360856),(384,544986138285875268),(390,28455182396),(401,1121523315103834265),(410,1531271707766530077),(411,8892375605648972603550),(412,113812272791734),(413,8855491114249071943764),(415,103366643761306),(416,139652608196691),(425,307032101584110996091390001156),(429,140754468831419),(440,140754468823228),(441,1148531167496429742),(442,14905252970223303507998),(451,9408979016953879806010),(452,131957302050973),(454,71939757254718455763452074),(465,1711436583985127484),(466,30830375736082308503060484),(468,1630361895893164111),(470,124808798470341),(473,1049463521573142727),(474,981900731069595851),(475,128658095947979),(478,12544168821175697825812),(480,139104932921559),(481,7971157823259966379557825250639876),(483,3791296840221634264565139832245526067243171844),(487,11953868503918762827842),(492,112163609419970),(493,8781690621113876734121),(494,103371644043204984465670198),(495,130306356609221),(502,6937351638406278129091736837947396),(503,12027664488512367419461),(504,12027736546106405347394),(509,574474002033400409435856814278),(511,136905305038960),(512,963883583378350274),(513,7822248247451828027543),(514,1035945575865450695),(515,1035945575865442498),(518,3023129),(521,1477241706377764937),(524,180333329285137),(525,8523251547150365376687),(526,71334740848004541286244489),(527,23891599428),(528,614090803816416128959495078054),(530,1153061707843068079),(531,76171477256712379035877500),(534,70125372288515545213763736),(541,1486237360290619461),(550,76776087785532469097709736),(554,1761454),(559,1144030861974020187),(560,1044962121640239299),(561,140754468577483),(573,569483248557709473859642834972),(575,14363033683),(580,136904701452441),(586,1513254010252525640),(587,1513271052884099148),(589,70126220906305177406480579),(593,1080978823360118984),(597,1153061708111536311),(598,1878054926387961875),(600,1540278906216013846),(601,20106804756345199368739488912499589124),(604,12618815987745122615317),(608,1148547663124029642),(609,1035932929870856359),(611,14430134434),(612,16711999657),(613,136904902926505),(614,76775607935975732257636522),(616,1711563579859837011),(617,140202162634926),(623,131954214576300),(624,10920981438528873594905),(627,108208232837444331050385446),(628,628943061087708304366296563794),(629,8338770589565932830883),(631,140204712829116),(637,77077581330124838779936937),(643,93700237486280254487330902),(644,8117540287613754343575),(645,1153060608600088764),(650,990910129817403545),(651,4058747620857750151209),(654,1121523315238314136),(655,8523364151435908554902),(656,107602736675757516567896167),(660,136903493492905),(666,1121528811856789657),(667,508963385493471268),(671,1540278907021025305),(675,1144052859521171492),(676,6288116494234483329109414207963177),(677,1085478024403820697),(688,230284051237417362433687814148),(689,307037240588836579333829165060),(690,4612127421774512693298),(698,524942193812501096297558900887),(699,7932928714643200041113),(702,1058449279075770522),(704,139102516822169),(706,623994324130717185556929380549),(717,819750800968704165),(719,1117021362931138618),(720,8892393622247847714991),(722,140201558532283),(724,1860036679722000409),(727,1603468390025469972),(728,41376521710114312966717713053755154584),(732,117110270623897),(740,9445723876418527625365),(741,15386196902770717016099),(754,3547457),(759,66527836299302),(763,8597223186972844376231),(782,8523323606392395554974),(788,8389599291),(790,1153060608935805085),(798,76773726363573865208463530),(800,1148547113099509926),(801,118210252169369),(803,138554573168874),(804,71939757254703061325463722),(814,1139542662825345181),(815,1612347497383387183),(820,132507192090782),(821,8892407131946815783071),(824,132507192058014),(825,77380661380294631497326750),(834,68724040630308),(835,8671010170415783207082),(845,732938186112922831984206880804),(846,136905372795093),(848,9335070431924901658807),(849,77380661434361470082924727),(850,136901478899735),(851,17181941995),(852,500954797045618510128984542468971662802948),(854,71032952232065437472727198),(856,1144051208778375258),(860,963872587053187123),(872,4058747620859629445193),(874,1058448729051619482),(880,1044962122311254207),(884,1121528264315855017),(892,8375794704094321926329),(894,1139543212715319484),(899,93700237360177263883894871),(901,140204444623017),(904,14499483149046451929092),(909,8389599277),(910,136901815623844),(911,3121509),(912,8634112169872106864802),(913,14647012050793696116740),(914,1148554804378492952),(915,14942159955973048942596),(916,589329584920319404785757773849),(917,14794631044877875544068),(918,15089787958356128956422),(919,2292105426830165765949484571869188),(920,170428262178838),(921,959377232891216025),(922,235851083300886),(923,8120975396),(924,563010433741979690),(926,175926021562405),(927,3252489),(928,1153061707843092655),(929,14499483139698522718212),(930,14610163604140780027908),(931,233103042428978),(932,14942204997467551956996),(933,231453774987314),(934,14351918195407746891782),(935,8121049124),(936,14610172612439680614406),(937,235302065684530),(938,1085496718383702182),(939,3514711),(941,3219733),(942,3252501),(944,136904768413849),(945,3449113),(947,66526292648006),(948,2793753),(949,1878054926186668067),(950,1657386791521067049),(951,3514715),(952,68723436609562),(957,3219749),(958,3252517),(960,3186983),(962,3252519),(964,3350823),(965,9150566961835326505053),(967,3449129),(968,136903896244372),(969,1144034160508903509),(970,3547433),(971,3186987),(974,3383643),(975,9187518980837935972488),(976,9298194960924904570973),(977,3416379),(978,77380661380295731948413097),(980,3449143),(983,3547447),(984,3383611),(985,3416411),(987,229254751731762),(988,139104060407995),(989,846777896626626708),(990,1144034166347636829),(991,1333157306506223624),(995,34714767708336750579346995862575158112743128899612),(996,23891632164),(997,2679077),(998,2679109),(999,881438698402126525439001567260),(1000,3252549),(1001,3318085),(1002,13825990830),(1003,17114800281),(1004,1333157302144147464),(1005,737297),(1007,3449161),(1008,441399498230013972),(1009,3514697),(1010,3187019),(1016,1657464312124285007),(1018,1603421118743273557),(1019,3449173),(1021,3514709),(1022,1324112719359836199),(1023,9187523497633850622088),(1025,3449175),(1027,1657521483037859919),(1029,563000537063768138),(1030,127008761307302),(1031,70126220951332925597876386),(1032,139104932520089),(1033,110512261275801),(1034,8560329699376321839267),(1035,3615953696699328118806),(1037,136901949841431),(1038,3449189),(1039,2089134),(1042,9372026982013318119592),(1044,3449191),(1045,4058747620859629420614),(1047,255045269985431156882185461785),(1048,3383659),(1049,3416427),(1051,3481963),(1052,3187055),(1054,9445872497405791412384),(1057,508965585724760105),(1060,3481969),(1061,1603410123626815524),(1062,8670987632074533601391),(1063,227055728476210),(1064,140754603008183),(1065,562999986905301065),(1066,76170370371010858811277352),(1067,13577938677308997992558),(1068,195719982325801),(1069,8707921672961711882405),(1072,139104932921560),(1073,76775645018614514270404668),(1077,1071985919098699949),(1078,11806425146921314607145),(1080,69521056948150616625659962),(1081,1121523314298650777),(1086,1121523315104096440),(1087,103915124465826),(1088,140204713017557),(1089,828760199246659732),(1090,959370086669648025),(1091,76775423657685629755785329),(1092,1058470171541651618),(1093,1044962122311262374),(1094,7969916788280345002120),(1095,495452589698654276),(1096,140204444418232),(1098,140204444393656),(1100,139104127639708),(1101,61151384105179069270170928944595042310),(1102,1153061708312830135),(1104,195717969240100),(1106,8781708649255677542556),(1108,140204444573886),(1110,202317723713583),(1112,12545227169837714227229),(1113,1148544913002389679),(1115,140754603065503),(1117,76171182144862937689981130),(1119,8121049156),(1120,11437373169107428753427),(1121,1032550203062307902870994173993),(1122,75264192600716638376313001),(1123,1121514518205628585),(1124,1612349146651091011),(1126,76171182144862936817508547),(1128,17114325179),(1129,623994323835474682793088581718),(1130,139652608213075),(1132,136904768676024),(1134,7969952819276588564616),(1136,103371643980144692064608338),(1138,129206912049330),(1139,15772303523),(1141,4464621031426389368905),(1142,13209012797537443446854),(1144,981902378725433398),(1146,8781713157805590405283),(1148,11476992165),(1150,233653804859433),(1152,563000536795357257),(1154,801733653411602580),(1156,959364588507529369),(1158,11806479219253901189161),(1159,569518311907961300728798699603),(1160,140754603090103),(1162,69521056876091378421235864),(1164,208915598581789),(1166,118209782268057),(1168,1148520721666203814),(1170,11438116335072815579174),(1172,124259244089522),(1188,139104932765848),(1192,732933047292525086691809869860),(1194,93700606493219322716291184),(1264,136905304703000),(1265,9445818463005819003055),(1266,66527030820914),(1267,1071983718196240547),(1268,563000536661114948),(1269,14462598659850004201478),(1270,1582191371073917402547305542893572),(1271,1148554809680781487),(1272,77078356106878486051242025),(1273,2761003),(1274,66527366266918),(1275,4464607518428148195369),(1276,17780270328602092265278209970992627716),(1277,23892107362),(1278,3383607),(1279,1144052859521433668),(1280,4464575970687882510377),(1281,139649251942449),(1282,10883921301251450601476),(1283,1477228511432826888),(1284,14351958748145626693636),(1285,9371909876326364626964),(1286,14351864145614343290884),(1287,1612350796187099174),(1288,579387977797812130688010534940),(1289,9445854494003337429145),(1290,8671014676765800259753),(1291,132507057873052),(1292,129208120131762),(1293,11437373172956055093273),(1294,3481957),(1295,441402796966223922),(1296,1531305793096949842),(1297,3481959),(1298,4612149939222491054153),(1299,8523413693780588830883),(1300,3088741),(1301,9187446939738988650644),(1302,4868357730335843326791920290250802),(1303,15168323767),(1304,199018987479114),(1305,544989436820758578),(1306,199018987479082),(1307,1071985917487964323),(1308,1769969080590188548),(1309,9335124487216131694765),(1310,17181909145),(1311,1044962122311262411),(1312,23891599396),(1313,56826302725401311772819529),(1314,3383655),(1315,1612347497383649359),(1316,130305551278274),(1317,140203773485214),(1318,136905372786904),(1319,136901479940246),(1320,1540278906819960863),(1321,1040449725718405270),(1322,186923084324869),(1323,1540287703248683087),(1324,1540287703517159503),(1325,65893836551227798976872472),(1326,3473529),(1327,2433145),(1328,2695289),(1329,463920795103076402),(1330,66526292647958),(1331,3088713),(1332,195719982514212),(1333,623994323983120707270722519124),(1334,3088753),(1335,16980353196),(1336,138552223965370),(1337,544996034964373574),(1338,136904768684201),(1339,3416405),(1340,463921344858964041),(1341,1531274456680013844),(1342,508967237945057321),(1343,3407993),(1344,76171182126819398229393511),(1345,544982289659494429),(1346,544969643463589910),(1347,25502392379),(1349,3416445),(1350,68727597662267),(1351,68727597662268),(1352,1153061708514517182),(1353,8117540287063797637315),(1354,3481897),(1355,208915598639163),(1356,136901949841558),(1357,139100973129882),(1358,202317723713577),(1359,1148557009912447166),(1360,968374536541323417),(1361,3022969),(1362,2629753),(1363,3088705),(1364,3449209),(1365,8117540287063797637321),(1366,1139529467276443796),(1367,3514649),(1368,4464440851152175808532),(1369,1080982122096328904),(1370,3416421),(1371,140754200232119),(1372,1153058409979633880),(1373,13208364209366475923529),(1374,113262516822174),(1375,127005875314838),(1376,8781695141208057897161),(1377,2924841),(1378,1148521271623344282),(1379,8781695141208057634985),(1380,196819494158374),(1381,108208158978402740492623910),(1382,196819964190790),(1383,23892639749),(1384,5111736737223203106542903112990818),(1385,136904768684215),(1386,41376886855392946000530453952975798421),(1387,127008827957397),(1388,13208364211565834723401),(1389,3383639),(1390,14905428604010761609250),(1391,828762948696719399),(1392,186931338715141),(1393,3615976216347537866788),(1394,140754603040951),(1395,140754200232089),(1396,1071983720074371111),(1397,140204713009335),(1398,3481929),(1399,544982289659494420),(1400,116556353429509),(1401,842274297670394025),(1402,4464526443738176921625),(1403,10330505466592283009044),(1404,77380144830941916288123055),(1405,1085495069048692899),(1406,1603328201487392809),(1407,1040435979809480854),(1408,70126220762173494508462216),(1411,562164749208792875881827476606088323842052),(1413,8389599324),(1414,23958888540),(1415,68726054158404),(1416,544986138151632916),(1417,563012083211010128),(1418,1540287703248683081),(1419,441399498229973012),(1420,14499438098204019703812),(1422,195719647109193),(1424,14315015698961427202052),(1425,8781690634857973596329),(1426,12617964804669589348377),(1427,23892107367),(1428,1531274456680013892),(1429,3615953696698589962265),(1430,1531274456680013897),(1431,1540278906819895321),(1432,23891632196),(1433,27985199172),(1434,544986138285875220),(1435,195719647043657),(1436,3088727),(1437,102266125508775),(1439,1333127614860410888),(1440,481935193612558386),(1441,195719647109197),(1442,195720251088973),(1443,1396163717200535577),(1445,391858251517845529),(1447,1071985916682657955),(1448,1612349146650828835),(1449,139104396083420),(1451,13208364209366475661353),(1452,9187518998432739565704),(1454,1148521271623344298),(1455,74961259975859206551306404),(1456,8892402629444485013660),(1457,1459212463790161989),(1458,139102651064468),(1459,62642404902180262689626678928813391876),(1460,9371981877837726031940),(1461,1950085029682249736),(1462,14832083065),(1464,7969898772232433369169),(1465,195728505659460),(1466,1062978718233223331),(1468,12618036865013211799574),(1469,1540281106178695193),(1470,51509674140279809521450803599419424772),(1471,544986138151632969),(1472,981902380739748003),(1474,1612349146651091017),(1475,544986138554310729),(1476,8781695141208057520291),(1477,100616321048724),(1478,4169446102449175281737),(1479,3023169),(1480,1032561981787847661557481783300),(1481,4868357730335917248893802712858708),(1482,195719982653513),(1484,124258908332215),(1485,563000536661114953),(1486,208915598630989),(1487,202317723467817),(1489,15705137349),(1490,441400597741617202),(1492,15705358435),(1494,139100771614868),(1495,77380661380308926557708457),(1496,1153061708514156719),(1497,140754200436905),(1498,93998594670005489399832580),(1499,170428262178854),(1500,1053944575775555645),(1501,1153060608599883932),(1502,1148554810352271576),(1503,1540278906820108367),(1506,544992185599729686),(1507,13208377722364716834889),(1508,1071985917353828522),(1509,13135540992945058021412),(1510,855785096552431639),(1511,563012083210747952),(1513,487341180215430467547065320298431920603140),(1514,119861130461267),(1515,199023081144427),(1517,139100973129898),(1518,1058450378654703779),(1519,1148554810351902895),(1520,963883583579685063),(1522,195730117312580),(1523,71335294344894647226482863),(1524,188022327386179),(1526,25301065788),(1527,8389599292),(1528,188022595969094),(1529,1071985919434211494),(1530,1396176911071592495),(1531,8744810636617775857818),(1533,131405465313438),(1534,963886874597425235),(1535,103366643826847),(1536,1139539913106489500),(1537,8560329699926614810820),(1538,8892375589155761365145),(1541,8523251548799699968169),(1542,13135396861812385611816),(1543,64684541936387270565503131),(1544,1630365194696581194),(1546,66528037683241),(1547,574474002033287802400930152614),(1548,1017928978399789251),(1549,623993719630913892841420079276),(1550,574461911299320603914576052360),(1554,1139526715812634772),(1555,963877534856102039),(1556,4706088548777537578829441123369096),(1557,12618036865012607672345),(1558,3800421132487614603289),(1560,1441220604195168304),(1561,1044953874698936456),(1562,1396149973305188390),(1563,188022595969046),(1564,126458199302230),(1566,126458065084500),(1567,1531274456545771597),(1569,1148549310846885972),(1572,15121510078609214046209153087049875460),(1574,1153058408100192409),(1575,229255355711538),(1576,846777896962171043),(1577,1441214007326769193),(1579,1657386792661942313),(1580,15121652085187000624538223610226065412),(1584,1153058409375523029),(1585,14647124667723489001476),(1586,8377598313280522735265044985069572),(1587,4169446102448839639090),(1588,10367430497531695800345),(1590,1531273906789957709),(1591,990910129816936569),(1592,12101424440460393652249),(1593,10920801280799883444249),(1594,8117553799512148492474),(1595,188022327517206),(1596,128657222557782),(1598,195718774595620),(1599,1333126515751460900),(1600,136355146301539),(1601,162730472669201),(1604,563003835665760306),(1605,1261054626854281224),(1606,1540292101295194191),(1607,463921344993206345),(1609,495452589698752585),(1610,12101964941685715771400),(1611,8781690634857772146863),(1612,990912328639266975),(1613,12101392913613734617113),(1614,129206710657187),(1615,129206710624419),(1616,1657386792661917769),(1618,188029843726421),(1619,1531271707766693965),(1620,2916357),(1621,8117535783464169840788),(1623,990910129817329860),(1624,188022327418947),(1625,886441239310459122617369034876),(1626,13624737989),(1627,27985420347),(1628,11584834534455803854867),(1629,208915598368813),(1632,1878059875398467634),(1633,120960709206164),(1634,8560329682881567023240),(1636,195720251088969),(1637,202317723713553),(1638,53881573244978),(1639,1878082963934691396),(1641,1747441190875791432),(1642,117661368910023),(1644,1630397080735146082),(1645,1441214007326769199),(1647,24696987665),(1648,1896063277382287382),(1649,1342130966160039973),(1650,140754468831445),(1651,1558296054712672282),(1653,1540278907021221913),(1655,1153060608734486748),(1656,990910129817362633),(1657,544989437089194034),(1658,7342299593926838509650),(1659,1616854395814469673),(1660,990910129817403588),(1661,120960709206212),(1662,1513254010252492869),(1663,33618507613225017479224233736771504560341063434246),(1664,1441220607819104301),(1666,9445723876418527658136),(1667,14020088490508136546308),(1668,1441220603456757785),(1669,972894631594459229),(1670,1342104577746755623),(1671,66528037683280),(1673,119988322814695694584037380),(1676,15533302544222139375666),(1677,25569280068),(1678,574473699433001613256558190728),(1680,3615931166055800913942),(1682,1878059873988993079),(1683,1148554810352115913),(1684,64684541936387269961408664),(1685,31133455808773400576704534),(1686,959370087072415897),(1687,1121513417821536409),(1689,208915598639149),(1690,13578199816260813209647),(1691,12684599417),(1692,1121517267924459716),(1693,209463542431794),(1694,1724175665335251888982071854546948),(1695,127007687368867),(1697,1153061708111863998),(1698,229263408775218),(1700,1751954682080706564),(1701,68723637977136),(1702,563012079788154921),(1705,16711622793),(1706,170979897286678),(1707,66527634800690),(1708,544989437089210418),(1709,963877533245440151),(1710,208915598581837),(1713,136904701575337),(1714,140204713033918),(1717,1062978719843958959),(1719,140204713058517),(1720,1067465274222330020),(1721,66524614721568),(1722,9408897926320587399322),(1725,1135043459766976572),(1726,13691756731),(1728,112162736898212),(1729,119860459299015),(1730,954870333856481429),(1733,990910679573217433),(1734,15168323771),(1735,140754468823260),(1736,1441185969645805593),(1737,29621892683356498238521369),(1738,7896044216645155479575),(1739,130307363242181),(1740,918837139931873428),(1741,93701048998885614041096251),(1742,767587508751158529750370541618),(1743,124808261599429),(1744,77077692010592030286143646),(1745,100616656683156),(1747,14832804012),(1749,819742003801809045),(1751,130304477339796),(1752,1135028614817333420),(1753,9298154425777735000217),(1755,633902376736029476273035395222),(1756,1067474619668471956),(1757,1153060604774555796),(1760,1135033558055567419),(1764,959382731724456093),(1766,8781708641010212880551),(1767,8523224525002509721750),(1768,544983389372465174),(1769,1144020970597810324),(1770,72846562344937562890952873),(1771,6936804528615503184020),(1773,1148549312122437783),(1774,9408879910273146044591),(1775,959382180894810260),(1776,71939646596776409353871518),(1777,92370051023005),(1779,104465886994601),(1781,103914654646424),(1782,563012083210739753),(1783,127006345191593),(1784,188180185631299740482142339076),(1788,141301540077764),(1789,113262516879511),(1790,3813545860838553627137867842359012137675833348),(1792,136901815509155),(1794,124806919127188),(1795,4605237288308995768375330607679298245719277572),(1796,12544767872495180750916),(1797,2072817),(1798,1612347497383321641),(1799,8633923006041897058458),(1802,51509674140279809521464314400583319556),(1803,230284051237439880431824666628),(1804,124259512524978),(1805,104465886863513),(1806,1135035757280305188),(1807,138554169589859),(1808,127007687327907),(1809,7822239234750920949799),(1810,140204444573927),(1811,963886880972759098),(1812,1053968770869780564),(1813,970579147049783329211019296774),(1814,1603420021513486404),(1815,136904768675993),(1816,1135033562417799270),(1817,77077359856596066097152150),(1818,1062978719843868847),(1819,139653681193028),(1820,579412160151541565204149887030),(1821,886435798775245876927977603158),(1822,109416420715174638480080938),(1823,199567937781810),(1824,28253708324),(1825,5030631863655118161280866647736440),(1826,983013855466622432636825837576),(1827,846779546229661850),(1828,9335043405377187455124),(1829,927846539149631651),(1830,9298122893429356421191),(1831,76775645036653104183443577),(1832,13208377722364716572713),(1834,54500619650197871383622213826284421126),(1835,71032730740510171787002023),(1837,873798943896707223),(1838,12483518613),(1840,963886331486199974),(1841,14021056788617881100317),(1845,15503868067),(1846,846777896962203817),(1847,21475344401),(1848,1144046262788341919),(1849,139653412757572),(1850,74960116232682942630133908),(1851,106663500767381),(1852,846779545894019226),(1853,1878054926186668087),(1854,1116992771199557683),(1855,1080963973643755579),(1858,1040445327000658083),(1860,1148554810351870127),(1861,103366375317668),(1862,208924256993466),(1863,139650460467263),(1864,106663500800151),(1865,1441203012076175389),(1866,120960574963865),(1867,138554573168797),(1869,1035927976698961979),(1870,140754468700364),(1871,1085496715363328169),(1873,11584834534455803985955),(1874,102816686645417),(1875,13135613073079688339529),(1876,1477298332434505745),(1877,21475328017),(1878,954852741670437013),(1879,1531305793096966229),(1880,103366643802266),(1882,990909030104375449),(1883,8670771448846790983843),(1884,71032730672951778725888163),(1885,8121016356),(1886,1153061708312797359),(1888,1022646675111050293410137563159),(1889,1477307135977652241),(1890,12618716960784082681881),(1891,13209003790334295916614),(1892,1711499812279394416),(1893,76171108344370893684162709),(1895,1080995317913796767),(1896,2535600813079015836401664679526404),(1897,103366375350441),(1898,9297996736562549260346),(1899,195719647174733),(1900,8855473100950074122326),(1901,139100503253161),(1902,2449701),(1903,767593554413274295213503209522),(1904,93700385132288238238384187),(1905,13577884604426655481914),(1906,563012082740985903),(1907,11437373169107428753433),(1908,878301993499820183),(1910,102765483893268071521484837),(1911,900819985864548403),(1912,139104932667575),(1913,139652205445189),(1914,70730204191758825997156372),(1915,136903896244420),(1916,1144042955796766823),(1917,72544035643038538788634716),(1918,3800470677031586553897),(1919,140204444549336),(1920,140754200363191),(1921,1121523864054480954),(1922,9445854494552153727129),(1923,136905372663977),(1925,70125113921492577663877273),(1926,93699647181460495489728571),(1927,1878129702909657138),(1928,12618716960788444799058),(1929,140200014897321),(1930,828760199246659605),(1931,881445649872996602568316682246),(1932,8892402629447102455981),(1933,16711753897),(1934,1657464312124285038),(1935,1657464316956573806),(1936,1603421121025835208),(1937,1711484419116605524),(1938,1121525515335098537),(1939,1612350795918204966),(1941,534977052211652088029986547066041373081604),(1943,1117009269243183173),(1944,544982289659535380),(1945,1044962121035882659),(1946,7342970121127700349940783689072674),(1947,13135135732757651169338),(1948,1053944579600760895),(1949,819750801170038951),(1950,1612350795918270511),(1951,202317723713581),(1952,846774597823266969),(1953,544992185264070711),(1954,1715919292287467542),(1955,140754200354985),(1957,13135216797546783195221),(1958,940945655644488522878473805828),(1959,202324166189097),(1960,13355938164155175542863),(1961,1396146124410331167),(1962,8744716069821761413304),(1963,16980353213),(1964,16980582636),(1967,108208011521562439939194918),(1968,12544930002089819013140),(1969,1153060607660564669),(1970,1878059873988919331),(1971,139104932921557),(1972,8539174248719281661762457749815300),(1973,140754200232105),(1974,7527118359970459230364),(1975,1121514519011033181),(1976,12544767872495180750921),(1977,76776087758453140596891716),(1980,1135017065582338117),(1981,102767992727026588422127636),(1982,93699647064350406463643686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4424a89f304e9 0x20cc42483a9146a 0x217c43281b308b2 0x26042cf86c71a1e) (w 0x6ce4be897f0ca6 0x162c4bc874112f6 0x1ca4785892e8753 0x6cc0e3897b0c1a)) (q (w 0x2af4145895d0e6e 0xea41b287010702 0x1c244f889470b82 0x382c204858b12f2) (w 0x25f41c3859112ee 0x23c049808b1302 0x1204251408b903e 0x12a42aa88708367))) (q (q (w 0x12a453c43a992ea 0x33bc045448192ea 0x1c1424085510de6 0x25ec4b983a91306) (w 0x22a1d4c06d12f2 0x2572240c7050d4e 0x194c4a38a7d062a 0xae404a44a392fa)) (q (w 0x25742c881550a92 0x1f5c18a83651482 0x22a440e87a90bca 0x21d443d83cd078a) (w 0x251c58784a3054e 0x7430a897f0dca 0x233c297870d0db2 0xea44bd85bf11fe)))) (q (q (q (w 0x25d424089830aaa 0x2242240c06d12f2 0x26141d484810a5e 0x29640748e548753) (w 0x12bc3ee88010a02 0x3d8c6c7448187d2 0x1f5c4c2450b8a16 0xd945da8f7c8b3f)) (q (w 0x164453e88a90cb2 0x25fc30d84a30812 0x22542928eff112e 0x26142cf89491306) (w 0x251c4ae81e30752 0x30b44ae44a392f6 0x1bce6938e8912e6 0x1c342928ab70945))) (q (q (w 0x207a251c3a9130a 0x16444bb84a30de6 0x26144a383a912f6 0x2252251c59f125e) (w 0xea44c284a3063e 0x120670684808753 0x452251c5911309 0x31c2cfc4db0ed2)) (q (w 0x124c04a46f381ca 0x2bb42708a0718e2 0x6f2382c043152a 0x154c4c189791b1e) (w 0x252394c5510aba 0x25dc47f88cf0962 0x2bf416985e28963 0x12c4270878d156a))))) (q (q (q (q (w 0x167c0ad8705100a 0x25fc44b88ff119e 0x24bc02186f30512 0x389c1e583a9147a) (w 0x56e3948977099e 0x8644418ccf0f19 0xb0452781d903fe 0x384075895d062a)) (q (w 0x28f4497804302b6 0xa9c4bb84cf1c4e 0xea4144897f128e 0x2ba420a415b8796) (w 0x1c344c242d38432 0x56e4b9815b0963 0x56a2cfc2c50d81 0x56e25183a90992))) (q (q (w 0xea40ad86091e05 0x128e5b5882282b7 0xb4468284671565 0x132629284bb1a72) (w 0x3142478c690229 0x10c16884f11a0a 0x1c42338d048e0b 0xeec38284bf07b2)) (q (w 0x1d9424788fc8e0b 0x31406e81151a0a 0x13246ca870509ee 0x251c07d892f0086) (w 0x3436c89730c16 0x1494526897f0aa2 0x25741d4815b12ea 0x1c1647380888db3)))) (q (q (q (w 0x286236cc4b10db1 0x12c455b47298976 0x56c4ba85250db2 0x64e0c9810482b7) (w 0x17dc258c307149e 0xb0469c84ed0292 0x36c22fbcad3062a 0xb9417386f103a6)) (q (w 0x138e160814909c6 0x34fc36085d30111 0x138c27986d98582 0xea418a8ab70bee) (w 0xb040ff84b08de3 0x149437844b1862a 0x13dc27184f28de3 0x1bc42968c4d01b6))) (q (q (w 0x1c4c53844e3862a 0x13c135812b00ea 0xc8c62685b91a5e 0x4ae18a887d0582) (w 0x642588a2b07b1 0x9ac43e8d6303ae 0xc5417382c105ca 0x37bc26f8b008de3)) (q (w 0x144c258887f0c16 0xb94173826b0de2 0x12427182890582 0xea418a887d0256) (w 0x144c27286d88a27 0x2612271c3a909c6 0x6741cc4513912a 0x12bc39a476586de)))))) (q (q (q (q (q (w 0x25e42c889771b2a 0x1cd64ae8e8f0b16 0x2c3c5ac86b51b39 0xea4249845912e6) (w 0x2cfa3b4c48f02b6 0x1d0c02189eb03be 0x1cd410587690f9e 0x2e7c68484790eca)) (q (w 0x1ea442485e51dc6 0x21e443d881d0f1e 0x233c372887510ee 0x133c0ad889711fe) (w 0x25fc153892f12ba 0x354c2718983128e 0xea41448513063e 0x122407d420b9292))) (q (q (w 0xea4271820b0646 0xea471283868417 0x14945264323930a 0x138e2998860870f) (w 0xc8e430852f0645 0x21d440e800d1e6d 0x26143868e250dca 0x82c4ba815b0752)) (q (w 0x3b52191c3231306 0x38944be808b0b82 0x18244b983cb02b6 0x82c4ba83a90646) (w 0xb04462415b930a 0x1c4c353420b8c16 0x36389800c8647 0xc1a1d4c52709ed)))) (q (q (q (w 0x12ac3814513982e 0x11ae23583d88957 0x1cd6748818d002d 0x63639a818d0029) (w 0x3d9239ac7171899 0x15545c34769856e 0x17fe55e85fe90e3 0x21e63878bb1103d)) (q (w 0x85a269c5a309a5 0xc4c6964217812a 0x17c414185ea90fb 0x33c72d812690ff) (w 0x14c46028433074e 0x224602582290942 0x9fa44acbaf103d 0x9cc40f4897895e))) (q (q (w 0x14b478280fa918b 0x14d2296c7170e6a 0x1a72296c52d0642 0x2ef44b845358c22) (w 0x21e416a469d8a4a 0x1cd63718a8b0dce 0x1cd4240c8270901 0x258c4b8858b12ca)) (q (w 0x259c46588fb0d16 0xeec7b747358086 0x2ad454585df0dca 0x1cd42c88970919f) (w 0x24b434e860f12be 0x10c240469d870e 0x14d434e89448903 0x2b1a296c9690a5a))))) (q (q (q (q (w 0xe9428245358c16 0x14bc30a8efe874b 0x1c34212881e8d3b 0x26a423f8a24884b) (w 0x262429289990b16 0x213a39ac5190a5e 0x332404388190d72 0x26cc0b88a9f052e)) (q (w 0x11fc4d585c70e6a 0x14944cc852f1312 0x1cd64548519135a 0x31e46648b071031) (w 0x56c54f89b30aaa 0x11fc39a84250d06 0x262446b88a31216 0x26642c589a90a5e))) (q (q (w 0x22a428c89ad0a4a 0x1fe450e8cc88e6b 0x1554451c3cb1c12 0x26a4297898911fb) (w 0x26b429289990b16 0x1d0440f49f18a32 0x207a4f9c70d0e83 0x26cc7058ed90e6a)) (q (w 0x22a428c89ad13e6 0x28ae5ef881e8e6b 0x27cc4d58a250e69 0x162c4c489a91332) (w 0x1464292847f0a5e 0x120453b8f708e6b 0x232c4b289610aaa 0x25bc4af892d11f6)))) (q (q (q (w 0x1d5c47044819c16 0x120415a8a3d8ea6 0x17a40ad847f0b16 0x17a451e44818b8e) (w 0xad43858944947b 0x11fc2408a3d02b6 0xb042d844818b8e 0x207a2d8c915010e)) (q (w 0xc542d886110456 0x14bc29980490a4a 0x16c62aa8c8e8457 0x184654c85751229) (w 0x14cc297822b0901 0x17a439a85190a4a 0x12063868a908457 0x14bc4c68ba9143d))) (q (q (w 0x14944ce858b136e 0x21a50fc4811152 0xad44b383150c22 0x8ac3858a1f0566) (w 0x12040ad85330a4a 0x263c2d8899e8457 0x8ac4e889c31372 0x14942c58e0b0902)) (q (w 0x8ae39a88a90a5e 0x120654f86510da1 0x12044eb85551df5 0x1cd428c85e90b8e) (w 0x14944d088a9139a 0x14bc4c8858b1376 0x264445189cc8903 0x2712308c9bb0aaa))))))) (q (q (q (q (q (q (w 0x1c3411584810e82 0x12065d48b2a8457 0xa5c240808712cd 0x272449c8a9f103e) (w 0x1464292847f0a66 0x27cc0ad87351152 0x2e4c64980128903 0x194440f8297010e)) (q (w 0x11fc2978533153e 0x1a2c45485190a4a 0x1cd424089f30456 0x140440d896e8da3) (w 0x33041f48757056a 0x27444ca8827105a 0x27cc24086d11966 0x1464292847f0a5e))) (q (q (w 0x1a2c0ad87351152 0xe8c4dc44818456 0x20145458a23141e 0xd1427f8a6b1002) (w 0x8146ad8e7705ca 0x384201821d0372 0xc541608a9903b2 0x1c342c580871e02)) (q (w 0x1464292847f0a66 0x1b8c115868b1152 0x6e639a85e90902 0x8161e3834d0dd5) (w 0x24ec2aa83e90b96 0x22bc4dc898f133e 0x2a2c53b88e3122e 0xe8e4028a231002)))) (q (q (q (w 0xe8c5e38eef1981 0x238440088051446 0x14cc2c585e90372 0x1464292847f0a5e) (w 0x8ac0ad87351152 0x27bc40f41b98902 0x26344988b2f12be 0x149423f852f0a66)) (q (w 0x8ae0dc87350a32 0x2a64201821d0ae9 0x21c78083150582 0x155415a8964810f) (w 0x17041e588a3199a 0x12040ad858b1e1a 0x14cc28c847f010e 0x1e9c115870d0a4a))) (q (q (w 0x8745a38968843b 0x1cd4043815b1152 0x1e9c38685250a66 0x24dc47e8932843b) (w 0x162c115821d1276 0x14cc28c84811152 0x1e84102421d8a4a 0x244c4db899d1272)) (q (w 0x56a102c6e31156 0x146423f821d1a4a 0x33244b0422b8a4a 0x21c297822b12be) (w 0x2ad438685250a66 0x15545964087843a 0x8ae4dc898f133e 0x162c10e8a77010e))))) (q (q (q (q (w 0x1cd445485250a5e 0x29dc11540878902 0x173c3b5421d9002 0x27cc4c688df040a) (w 0x200453b8a8b043a 0x14bc299858b010e 0x22a428c852508fe 0x6e4240815b0e6a)) (q (w 0x3060608720810f 0xcf40b28017002a 0x207c14982c30686 0x10943818a2b1d9e) (w 0x1c342c588a9010e 0x39ea0dcc8d1010f 0x56c28c852508fe 0x257a102c8010372))) (q (q (w 0x2ad41028961163a 0x16fc292852f1002 0x14cc297847f11c2 0x1e82102c5190a4a) (w 0x3c3c70485511b1e 0x1c1a10ec99d14ee 0xf2c15a821d0f4e 0x8144c6899d12ce)) (q (w 0x14bc299870d0b16 0x6e40ad852508fe 0x39ec4af42058a32 0x8ae2aa8a96843b) (w 0x8141d1c381103d 0x382c3514205810e 0x28944d943c78e1a 0x14bc4c4847f078e)))) (q (q (q (w 0x14944cc858b1352 0xf1e28c82051356 0x26a42978a631311 0x26ac29289990b16) (w 0x8140dc83c70d72 0x1c9401742058a32 0x11fc29785331262 0xf1e0dc85190a4a)) (q (w 0x389428c89f11365 0x378c6c24403840a 0x1b04441828d0172 0x21543e08c52851b) (w 0xb7c1a58611196e 0x1802086c15b021a 0xce41c28abd0d06 0x3d1c08683e10b2e))) (q (q (w 0x6e41028e250512 0x14bc23f808706ca 0x1c3428c85250a66 0x2cac4b042df8b16) (w 0x31400987e1005e 0x56c23f86d704be 0x4e35e85bd1e8e 0xbe2cb87010bfd)) (q (w 0xba1c2c2b51435 0x4341f082df0026 0x11fc299858b0672 0x21c1b285190a4a) (w 0x14bc3868f470372 0x81471282890806 0xbe115815a8027 0x21d40178e1f1e95)))))) (q (q (q (q (q (w 0x3dec3fc87f7143a 0x32dc3c68b3e805f 0x24cc4d0894b0086 0x56c01789a5130e) (w 0x293c06281d91dea 0xb0425880b31106 0x14cc2c58013062a 0x6e428c852508fe)) (q (w 0x14bc3868f471c4a 0x364a009c2050512 0x24cc4b085c1056a 0x11fc4cf88511332) (w 0x3ac6aa8a1a805f 0x25427040b3856a 0x1e547048a070aa6 0x32406387fb0fc6))) (q (q (w 0x170458b88211046 0x25141e5801b0086 0x23ec465896912d6 0x162c059895f12ca) (w 0x1bdc1a2886c8037 0x1fec2f28e090aa2 0xf2c66488211046 0x26b44b1894d135e)) (q (w 0x2ce2c5801b1312 0xa2423f852f078e 0x38947a38013005e 0xd940dc815b040a) (w 0x14642928533010e 0xe8c04340138e1a 0xd943a040138026 0x22dc75e800e810f)))) (q (q (q (w 0x2344381410d8b2a 0x8162578b4a8373 0xa9c4a283851255 0x1ea42f28955072a) (w 0x2a1c1a5887510f6 0x38e2115c6e311a6 0x3a6c73f88a906ce 0x8ae0ad822b06ca)) (q (w 0x12bc67589491459 0x26e44d6893b13a2 0x1eb451187571ca2 0xad42c585490f56) (w 0x12bc6c942df82b6 0x253c495894d070b 0xad42c582df0747 0x162c1d143c782b6))) (q (q (w 0x4c36e831f0fae 0x7140a444038e1a 0x13dc27682d70d76 0x26fa16bc5ab0846) (w 0xb1c4d9894116f6 0x100c2a487ad0eae 0x8ac1b2858b078e 0x7430487d70b22)) (q (w 0x2adc77f86dd063e 0x6e40ad82b50026 0x26ba1e3c5bf0e1a 0xf1c4dd89e1070a) (w 0x742c8858b0b7e 0x6e40ad82b506ca 0xb1c78743c78e1a 0x1c1c4e484af0f4e))))) (q (q (q (q (w 0xad41e389b71356 0x1644115815b0b16 0xc7c00e86090fae 0x4c55b8eff0dba) (w 0x1a4a1e3c70d0372 0x333442383bb16e2 0x61440444038e96 0xdc0ce889701d2)) (q (w 0xf8420182bd0576 0xb1c4b486531056 0x25bc47885bf054e 0x25ac4a2892d12c6) (w 0x259c4b288fb1126 0x354c0ad858b078e 0x1644115881f04e6 0xc7c00e86090fae))) (q (q (w 0x4c55b8eff0dba 0xb7a1e3c70d0372 0x25644eb896f06ce 0xf1c4548a9f1392) (w 0x7430485910456 0x2adc3eb81b902b6 0x4c36e831f1dfe 0x4c410b42df8e1a)) (q (w 0xcb425a84b70086 0x242c46b8935166e 0x1e8c54a89a91312 0x1e9c3d5890f156a) (w 0xad40f185491dfa 0xd2c1b385bf0bd2 0x382c1b38ad10746 0xad42f485bf0c36)))) (q (q (q (w 0x81449c421782b6 0x56c2c589b71356 0x1edc3e0890c840b 0x2d2c392892b13c2) (w 0x35344d743a3856a 0x35344a743c7929a 0xf1c1d184af1376 0x85c102828902b6)) (q (w 0x3bfc36e831f0b16 0x6e455b82df0fae 0x26fa1d1c70d0026 0x2f544a489b3095e) (w 0x2d2c4a043c78b16 0x2d2c3928a5a8807 0xad42018949005e 0x162c10b82051c4a))) (q (q (w 0xb7c77f86dd063e 0x56c1b38013156e 0xe8c1e3870d0372 0x2cc01744038fae) (w 0x100c49a89b31292 0x56c1b383a3078e 0x85c1028e250512 0x1b7418f82df0b16)) (q (w 0x4c3eb8ab71dfe 0x2582017c70d0372 0x252416383650036 0x6e40ad8e0b153e) (w 0xb7c47886dd063e 0xbc4b187d7125a 0x162c3868013156e 0x389408089668037)))))))) (q (q (q (q (q (q (q (w 0x228c3fc896915da 0x25941e585551652 0x258c496895f0b16 0x11e43f584968167) (w 0x2cdc50384171632 0x20044028ab515da 0x13f441582bd0576 0x1a2c2df83e9174a)) (q (w 0x56c712861b12ce 0x232c4498eff0372 0xc7c4a2804311e2 0x24b416f895f0dba) (w 0x2adc2c589630fae 0x816017870d0026 0x2cdc0f68d091409 0x20743c7825b0bca))) (q (q (w 0x9cc43a887710f6 0x17a440f82a7150e 0x14b42e0861b12d6 0x2cc4b0820512d2) (w 0x24b4021801b12de 0x257c47d8893128a 0x1f5c0dc815b005e 0x1b7418f8eff156e)) (q (w 0x164416f870d0026 0xbe14c8dfa8037 0x27244ac85bf0a2d 0x15544b040b392de) (w 0xb5c682420592ca 0xd5416d83571b4e 0x3bfc3eb82c3067a 0x1c0438680130dba)))) (q (q (q (w 0x6c40f8293052e 0xab620382ac842f 0x37ac00b849d0b76 0xcf41a18d7d06ae) (w 0x85c3eb8d530586 0x16542cb85910b16 0x207c14986830e02 0x1c3400986dd0036)) (q (w 0x24031883c842f 0x1c1c1f08c6685af 0x38ec4aa8ee10772 0x333451187a70776) (w 0x1afc15987470f6e 0xab46c28db90d7a 0x1bdc537857f089e 0x3d6431681a905ae))) (q (q (w 0x8ac1e380b31292 0x162c3eb8ab71aa6 0x16542cb85910ca2 0x19fc3418ba90cea) (w 0x1b7434e801b103e 0x85c0ad870d0026 0x6a6341881e8167 0x6c30d8675103d)) (q (w 0x1b7418f8eff0166 0x6c0d4870d0026 0x6e32d8e2a8027 0x256a059ccf7178d) (w 0x85e4ef89711a9a 0xffc009860b016e 0x146457387131c5e 0x15dc550422b82b6))))) (q (q (q (q (w 0x272c53189c0855b 0xab44b882b5132e 0x8ac30d806d134e 0x38bc190801302b6) (w 0xb5e2aa8b0e8457 0x272c77989c10b7e 0x4c4d382df93be 0xa8c28c8ae70e26)) (q (w 0x9e45a743a38456 0x9e66c684c7048e 0x164c00743c78ba2 0xf1c1ffc67b0cf2) (w 0x270205bc0b70026 0x277c4d38ef31ee6 0x8ac15183a3016e 0x146457387130026))) (q (q (w 0x12ec2d68d8a816f 0x2de28c8ae7016e 0xb142c783b30d81 0x167a115c4bb074e) (w 0x8ac6fc43a387fa 0x85c4ec422b8976 0xff671080888767 0x12ec2bc83d909e6)) (q (w 0x100e28c8461058a 0xb1420183fd1985 0x146411584bb08c2 0x34e456a8cc287fb) (w 0x2b4c53a88248807 0x41a212c0130a32 0x15e422684251afa 0x2b4c53a83fd0806)))) (q (q (q (w 0x146405b80130456 0xf5407f422b8e26 0x8940ea81d100ea 0x8960fa8de70516) (w 0x106c56b802f0c01 0x2b4c112861b0402 0x330c6d583150582 0x164c2d68df9001e)) (q (w 0x124115850d0b1e 0x146425d82d1016e 0x3ba41ec84f2805f 0x146428685931b56) (w 0x17d41d142258976 0xc7c2bc861b044a 0x318436e84c9156e 0x12ec05b8519005e))) (q (q (w 0x1a343ec8600805f 0x71c534422b8ca2 0xff670c82a28747 0x13b2201c60d158d) (w 0x164c774441b8d7e 0x109628c84c50a1a 0x6f415183b302b5 0x191c05f858b0dd2)) (q (w 0x52436c40bf837a 0xc542dc84b105ce 0x207401785e1038e 0x1b944ff88751de6) (w 0x272c2e0860913be 0xb9e4e989d91df2 0x367c3c687dd05a5 0x220c04483bb07aa)))))) (q (q (q (q (q (w 0xc5425885f7010a 0x194429282a70582 0x3be44e589df13a6 0x265c4ad804313b2) (w 0x12c478a444f9286 0x282c16083150903 0x276477c89cb089e 0x3a32227c9d30b82)) (q (w 0x28744e088770546 0xbc4d38cc90aaa 0x125e4cb89df13a6 0x290c50e83450619) (w 0x265c4d3847f1992 0x151a186c9d30b82 0x21f42dc8345038e 0x113c18d82c1061a))) (q (q (w 0x277c1738551092e 0x3be44e586090c16 0x194c4e842e793b2 0x272a186c9c913ae) (w 0x1824329831b8026 0x132600989d2898b 0x4c4ec44c5898a 0x3be2262c4c50a1b)) (q (w 0xc6e286831b0026 0x33228bcef91395 0x1d7c4f5852d833a 0x34240e6872b0e86) (w 0x20743b185e50f92 0xf241e5887510f6 0xa9c2e08b0f0dca 0x1d8c06645478086)))) (q (q (q (w 0x67402187650f86 0x34bc3af89eb1286 0xd143958743134e 0x1b94373855b0aaa) (w 0x265c49388bd11de 0x2c944a140cd8026 0xbc08489b511aa 0x2e7c4d383bb0816)) (q (w 0x200c4248cc91662 0x265c43a8877103a 0x332084c01312e2 0x1b943738559069e) (w 0xa9c4c282c30212 0x256c4e083b312e2 0x13c32a865705ce 0x4c262860b0992))) (q (q (w 0x277c00989d90636 0xb9c05f404f8026 0x2522027c04f0b16 0x145c304860b01f6) (w 0x70205fc04f13b2 0x10946e940cd82e2 0xf8406281c7068a 0x2c5c0ad84e110da)) (q (w 0x250c0218171082a 0x1e542f280cd016e 0x332441088230fc6 0x2fc4d383411de6) (w 0x182c4ad804f037a 0x145c2e08609132e 0x2fe4b889d313b2 0x1202084c8111291))))) (q (q (q (q (w 0xb0455b8b170a32 0x269c1a08ef3062a 0x2fc38988110212 0x145c30586090b82) (w 0x13c0de89d913a6 0x2fe0748184809f 0x178a027c013009d 0x42655a8a771dda)) (q (w 0x6162e985d50111 0x2b020e0c3fd0f22 0x13c1e0411d823a 0x195c24b854685cf) (w 0x249c45e88ef0caa 0xc7c4ad899713be 0x132417383211286 0x194418f811d0a1a))) (q (q (w 0x330a08ec04f0636 0x2b045298ad70b5a 0x194408e8c61005e 0x13ca08ec31b009e) (w 0x4c08e42e788d6 0x97a08ec04f11b2 0x1af42ea85d30112 0x26d47738970882b)) (q (w 0x11ae04482e4884b 0x1af4183826509bd 0x14d40fc83191602 0x6f44ef42658f3e) (w 0x13ec6f741bd8b16 0x1d9404b86e68633 0x33204bc7c310ea 0x340278f67023a)))) (q (q (q (w 0xbb400989df0636 0x347808970801b 0x4c02789df0e26 0x3a342aa86b0801b) (w 0x124132844e819b 0x3c04569852f0b6e 0xc6c02786510ec2 0x25c400686e3023a)) (q (w 0x1e4468c42658026 0x16f42ea85d30112 0x1ea421281d90bf6 0x1b7c1908943136a) (w 0x2702227c0130a4a 0x56c16180130382 0x22468586e48383 0x120635d85d50ba6))) (q (q (w 0x1eac55a8a950f8d 0x17ec0ec84250f4e 0x243468481c10902 0x113c3e1884710ea) (w 0x29d44ad82a705da 0x149436f83211286 0x4744e9800d04ca 0x1944027850d0636)) (q (w 0x338404b444f8026 0x3ac372855b0ab2 0x23bc2fc83e11e8a 0x256c1538927117a) (w 0xc844a180eb14ea 0x1adc4da85250dbe 0x99422782b50382 0x274c32b8655001a))))))) (q (q (q (q (q (q (w 0x13c286811d0026 0x390204bc31b0ca2 0x2246e98875038e 0x17542e986f90902) (w 0x113c15a815b012e 0x3413285250dbe 0x4c027831b13a6 0x12246848942812f)) (q (w 0x2a448089971e2e 0x249c47785d50ba6 0xc6c08e89d3136a 0x15541538875103a) (w 0x24340ad82a31382 0x994286887b0bca 0x4c04b89a7001a 0x123c02084328153))) (q (q (w 0x1a5c59f83bb0a5e 0x24042e08b0f132e 0x212443a878f0026 0x17ec0ec82a710ee) (w 0xa8c4e085550152 0x9944da890d02b6 0x143418d89d3001a 0x269c08e8651009e)) (q (w 0x21ec2f28013012e 0x358c29787f48083 0x21d440e804112b6 0x25c4d3831b13a6) (w 0x33401f40418026 0x25c4d38041009f 0x36009800d0dc6 0x10637184cf009d)))) (q (q (q (w 0x2b6c2718f011e21 0xd044cb8cc91032 0x26d44e98713099e 0x381a016c02d0782) (w 0x8d422b84390aae 0x28d451884d70462 0x206441088310ff6 0x22f44778cc90796)) (q (w 0x5c40ad85c1124e 0x18547788886809f 0x5c402789970c12 0xb44ec800d13a6) (w 0x6f44ef89c10682 0x27b2016c4cf0082 0x269a020c0e901ca 0x1494573802d1292))) (q (q (w 0x13e389802d134e 0x25c450682b90e95 0x2c842b084390a76 0x3b5c51883150392) (w 0x207441980850f92 0x256c78f8847108a 0x249c45e88ef001a 0x3a3416185c1005a)) (q (w 0x1b9c1a786e502ba 0x25e02789df13a6 0x272c4da88271575 0x358c4cb802f010a) (w 0xb0c04b8529063e 0x269c292800d1d1a 0x277c4e985c1005a 0x3c6c4cb402d809e))))) (q (q (q (q (w 0x13e4da89cb178e 0x269a042c52f1ac5 0x2144cb8cc90a4a 0x20a440e804f1ac6) (w 0x274c01689d910ea 0x332401789a6809f 0x274c02788c7132e 0xc7c0168875103a)) (q (w 0x21654e89d8809f 0x2124006804f1e3d 0x72016c02d10ee 0xddc007401d8e2e) (w 0x17ea027c33d06f2 0xcf4266863d052a 0x18d4243844a812f 0xf847a240a98c62))) (q (q (w 0x2e042aa880f007e 0x26d407589df134e 0x3364e084a512e2 0xd141ab884d179d) (w 0x3344448247012e 0x56c1618d8d07fa 0x2b4c4a18217054e 0xb42e884890a3a)) (q (w 0x14bc304886113be 0x7600e89d912b6 0x222412388a50af9 0x22417440cd8586) (w 0x47616185d90df2 0x2d3c066818f0029 0x7120b8c2c31112 0x22241238b4f0986)))) (q (q (q (w 0x47616188e5023a 0x20742f28d0900d5 0x21ec1e683c50572 0xfc5878c8910ea) (w 0x23bc4e083410aaa 0xa9c4ef85bf124e 0x250c08e806d134e 0x11340168a130dba)) (q (w 0x14dc0e38a7d0ca2 0x2adc4b881e313b2 0x341201fc95b1396 0x14bc01f406b8af2) (w 0x183c01682c7003a 0x4bc1974027804e 0x1d343a1823906d6 0x12543f487eb0f2e))) (q (q (w 0x177c34b81c908b2 0x21243d88a4110b2 0x21dc4378659103a 0x2a1c6f68ee510ea) (w 0xa9c2df815b0696 0x66c1a8839a807f 0x1fa43f5874d0e86 0x1fc432d8459092a)) (q (w 0x21242f280850d2e 0x22f4477887710f6 0xa9c4ef89cb124e 0x30a2042c95b13b2) (w 0x1ffc21781070442 0xb8c36983211aa6 0xeec04286e7068a 0x290442c85df038e)))))) (q (q (q (q (q (w 0xfc16185bf0a5e 0x277c4ec802d0c42 0x22f4493895b0812 0x9c38b871311de) (w 0x3d3200ec01d1396 0x2ad443b88450fe2 0x102445e801d143a 0x276438989df12b6)) (q (w 0x2da200ec0270e2e 0x9145e486510cf6 0x3632013c3bb132e 0x174431a8a49097e) (w 0x2f24328888f1396 0x26d465a83bb132e 0xfe00e802d005e 0x524042c5d11b19))) (q (q (w 0x4760168107848e 0x223c32888cd0111 0x524278811d1396 0xfc12082471b4e) (w 0x1b8c292802f136a 0x1a2c016801d132e 0x164c4da403f8776 0x155433c8901001e)) (q (w 0xf7c4e08d6b0c5e 0x269c15182df075a 0x265c3718cb5007e 0xfe345802d003a) (w 0xa8c1a088531381 0x1a2c4cb802f134e 0xd1402784cc823b 0x222412382a7179e)))) (q (q (q (w 0x1a2c016895b0586 0x1e4c480412f8ca2 0x4bc0c7c9a70546 0x174433c811d136a) (w 0x743458997005a 0x269c15182de825f 0x4bc2468688837b 0x3ec274412f8d16)) (q (w 0x2354292801d15a6 0x186c0de8ef7005e 0x6f6371801d0d16 0x1bc123864f0151) (w 0x5c444488e500e2 0xb43718ef70586 0x1bc33d812e80df 0x174408e89b5031e))) (q (q (w 0x265c016803f037a 0x18ca01fc01d0d16 0x35c41158d8304c2 0x10c6d3857905c6) (w 0x2e7c4a185f7038e 0x21242e8812b0d36 0x21dc328861b0f1e 0xc541608ab710ea)) (q (w 0xecc5438ded15a6 0x265c4ad86e3005a 0xfc0ad801d0d16 0x18ca037cef70a4a) (w 0x29c41b182611ae2 0x4ac37882e301ba 0x1a14328861b038e 0x37b456983150582))))) (q (q (q (q (w 0xeec65a83b30696 0x1b8c016852500de 0x56c00e868b12b6 0x1744169406f807e) (w 0x194430d878f0fbe 0x2a1c6f68ad310ea 0x250c02183b3054e 0x1a2c016899712b6)) (q (w 0x74779815b0dc6 0x1a2c00e80b70a32 0x1c747658b8a8153 0x37b43428651038e) (w 0x3bcc0ad83b30696 0x2704036802d0ba2 0x269c4da89010aaa 0x256c01f806f0152))) (q (q (w 0x1a2c371801d132e 0xb04258828c816f 0xd34342411d862a 0x171450680951642) (w 0xad466686f30b86 0x250c021811d12e2 0x270403685d1016e 0x24042af85550aba)) (q (w 0x3bcc05489b508fe 0xfc0ad806f134e 0xb449388bd11de 0x74345899712b6) (w 0xfc19189de807f 0x109201fc68b005a 0x34ac40486b50f5e 0x3ac1f481e3164a)))) (q (q (q (w 0x20ba037c9b512e2 0x26d403786b30d6e 0xa244ec406f92e2 0x16fc57140a9807e) (w 0xc5448a8ef3038e 0x1b403789c10aaa 0x11fc4a180a91396 0x265c4ad85190a66)) (q (w 0x276470589df003a 0x265a054c9a7007e 0xd044e5801d14f2 0x277c03689c10aaa) (w 0x269c01f89d91c16 0x276438b80a91572 0x127c03540a9807e 0x23b4467882680d7))) (q (q (w 0x16fc035822507c2 0x250c03784bb05a2 0x14944e58ab701f6 0x1c5c4ef80a9070e) (w 0x265c01f89d91c16 0x140200ec95b003a 0x291456d84e70d4a 0x265c4da89cb07d2)) (q (w 0x25ac5a389ae807f 0x2c345a1406b927a 0x9ac0b7807480df 0x2de06884f28153) (w 0x28c43138657046d 0x1d143cd87230742 0x213a068c5c10e92 0x4762e280fb8576))))))))) (q (q (q (q (q (q (q (q (w 0x4ae1f887cd079d 0x4be3628a6d0d2d 0x222005c00b001d 0x1174375417191ca) (w 0x7062e8820a837b 0x247c105c013124d 0x7be0f786e0842f 0x88647488b513d9)) (q (w 0x161c05180271369 0x32d42c48c751932 0x159c292801d0996 0x72013cef7097a) (w 0x72051c5251e0e 0x8ae29282259ed6 0x21bc7b4803f12e1 0x16fc45e892710ea))) (q (q (w 0x276446a860b1396 0xbc4da8997004e 0x58a01fc0a3003a 0x380416188e50112) (w 0x1b9c5438345130a 0x58e051802d003a 0xacc06d81c71209 0x207468c89431482)) (q (w 0x26d40b18875007e 0x182c01789cb0b7e 0x277c01380a3003a 0x7453a822b0e26) (w 0x1c4c16f40278a4a 0xbe013806d134e 0xbc2d882c713bd 0x269c03689c1005a)))) (q (q (q (w 0xfe4e58997004e 0xfc036c7171765 0xbc112403f803a 0xbe01f89b50a32) (w 0x7401785331ac5 0x63c09d8984807f 0x146415889b503b2 0x3c9430589971ac6)) (q (w 0x1a2c01681c112e2 0xfc024801d005e 0x1b6a013c9df004e 0x1b44ec402d8e26) (w 0xbc305802d004e 0x3c6c00e831f003a 0x369c555401d803a 0x15643a4402780ea))) (q (q (w 0x282016c6e50ab6 0xec4200848310d6 0x105a017c6c1098e 0x4bc48d403f94c2) (w 0x16bc481860500db 0x36c483809d013e 0x29dc557811911e6 0x1b2c42f8867156a)) (q (w 0x28606280990136 0x3aaa051c3d309e5 0x180209dc6c7154e 0x27c3328605192a) (w 0x249a0b1c5d10132 0x63e16283f30c82 0xba40e0c3450275 0x58c30f818f044b))))) (q (q (q (q (w 0x284365886515da 0x86464181d9038e 0x1b0c106809d0132 0x2863638865152a) (w 0x720b1c40d0231 0x27c20b83e10c82 0x337a0c7c9030132 0x246c0c787df108e)) (q (w 0x28448f86090c06 0x1e3c4238696831f 0x27c0c781d90432 0x180c48d809d0132) (w 0x1062050c0a1123e 0x63e48183cb14c2 0x2a5410c81d90ea9 0x26405086c710ca))) (q (q (w 0x28604e820b123e 0x212405086971235 0x27404f86c710ca 0x45a050c20b123e) (w 0x464479411781d6 0x9861a28eaa8457 0x39bc1778cf30fb5 0x984171831311f6)) (q (w 0x46447980db120e 0x2a5455785e50432 0x1b14432886710d2 0x27404c809b0b82) (w 0x14c03b80a11422 0x15403d805700f2 0x1a52112c225018a 0x241c48d800d050e)))) (q (q (q (w 0x21cc06d82891206 0x284404e809f0642 0x15c03c805300ee 0x89448f805500f6) (w 0x26c0b142618142 0x98447980c50132 0x1a2c0068cca82c7 0x984144891a84c3)) (q (w 0x247c050816304c3 0x21241304163844a 0xba41a28eab0f8a 0x284112891f02c6) (w 0x1e3455a87c882c7 0x14c03b8a111906 0x15403d805700f2 0x58e0508163038e))) (q (q (w 0xe62112c3d309d9 0x27404d8367154a 0xb0447d82c311fe 0x2e3c1cc426182c6) (w 0x27404d83671996 0x247c144891b001a 0xb0447f88fb04c2 0x360b180a10586)) (q (w 0x8aa050c1e311f5 0xba417180c50626 0x4ec4338345155e 0x247c04c809b0d8e) (w 0x320c0e382c10416 0x82c52f891e8277 0x86409d80a082c7 0x11ec04e809902c6)))))) (q (q (q (q (q (w 0x1ec0298057001a 0x3603b807900aa 0x36c48481d51bbd 0x4ee1f08dd08143) (w 0x396c24e83d10856 0x204c093807501c2 0x7540e885310096 0x63e0c7890682c7)) (q (w 0x242c0c781631715 0x241c00688f7055a 0x27c448806c82c7 0x82e00688f7013a) (w 0x82c10cc61300d9 0x3447b809d013e 0x23dc16080a1031e 0x7440a4420b801a))) (q (q (w 0xec4217422b9212 0x12c11480cf0756 0x58c0c785310432 0x27404f820b0456) (w 0x58e00688f70582 0x27404f8aa30d29 0x28611580a08417 0x46406281c105c9)) (q (w 0x26c3678867155e 0x3447b83110132 0xc440b188f30582 0x45a08cc00d11ee) (w 0x46447d80990136 0x27404f806c8137 0x23fc43c8926822f 0x23ec04e8c3102c7)))) (q (q (q (w 0x22520e0caa50232 0x12840e089230e2a 0x45c00688f70c26 0x174c05b4117924e) (w 0x1b205bc8150bfa 0x23cc29380b70c0e 0x105c04d83bb07c2 0x2bb455784191d86)) (q (w 0x63c364886510ce 0x23dc04e8099013e 0x45c48184f9001a 0x181c105891a80db) (w 0xf8430085fd0ca2 0x1b435d800d11ee 0xe635d8038801b 0x26404f800d007d))) (q (q (w 0x3aa2006c1171206 0x13e4006847b14c2 0x1dc02b805300aa 0x45c481807b00f2) (w 0x242c2c88926801b 0x194c687400d801a 0x21944248cde807f 0x2edc0b140538d8e)) (q (w 0x340ec811911f6 0x246c363885d13fa 0x30fa006c21700a6 0x13c31e40538aba) (w 0xb9202ac08f0122 0xc4455f8c1715ae 0x15e16081f91bde 0x181457c828b1521))))) (q (q (q (q (w 0x1de15b8d1280db 0xce3658b390065 0xb141608c27024d 0x284025831d034a) (w 0x23ba03cc0db0e66 0x19c46f0407b8026 0x2662c888ee8123 0x12bc03d803311d1)) (q (w 0x162c46d809911ae 0xd64277403391de 0x14ac06d80a280f7 0x1ab204cc2c50d7e) (w 0x260204dc60d0ba2 0x3bf44b6409d9cfa 0x1b2a04fc98112ae 0x3401983e9030e))) (q (q (w 0x2de33384aa8147 0x45e1858193060d 0x10b204fc09f138d 0x16fc04f41198a62) (w 0x3401a4127938e 0x58e0068b20806b 0x1d120c3c00d0e85 0x34030418f801a)) (q (w 0x64e006874880c3 0x2020e0c00d0e55 0x1cb2040c033001a 0x1d32105c033001a) (w 0x1d4210bc00d0066 0x27aa10cc033001a 0x2832114c033001a 0xcc39142618066)))) (q (q (q (w 0xcc0068c5884cb 0xa260198b18850f 0x1c9a003c033000d 0x342b0428d8066) (w 0xab60198a388547 0x25201bc00d006d 0x2e4204ac033001a 0xcc63142c78066)) (q (w 0xb7e006835285a7 0xc56006803319fd 0x312218dc0331a91 0x2df218fc033001a) (w 0x158a190c00d0066 0xcc6324323801a 0xcc006872e8683 0xd4e0198a08869b))) (q (q (w 0x2f4a1b1c00d1c29 0xcc7684387801a 0xcc44d43a1801a 0xcc00684b2875b) (w 0xece0198f2a8763 0xf06019800d1bf9 0x37c21e8c00d07d9 0x347b443df801a)) (q (w 0xcc006801087db 0xcc00681dc8023 0xcc0068d3c83bb 0x34019812287e3) (w 0xcc00681588247 0xcc006803082b3 0x3401983c28063 0xff600686a88787))))))) (q (q (q (q (q (q (w 0x542200c00d0e21 0x83a0a8c00d0066 0xcc4fc420f801a 0x3400d440d801a) (w 0x34020401b8066 0x3470b40418066 0x3401980d08833 0x886006822081a3)) (q (w 0x1da006c00d0059 0x9840b1402d8066 0x1de38389aa8067 0x10964db8b151315) (w 0x288c216cec10a01 0x10be42e8adb10ca 0x3ada226c09d109d 0x196c456444f848e))) (q (q (w 0x27742f789ca88af 0x12060ae82a288f7 0x18d2241cd7d1c8d 0x14ac27b44898bb2) (w 0x3be0778260892f 0x12ae11982350081 0x326a06cc0d902e9 0x127c238417587c2)) (q (w 0xdce1c08372893f 0x52425d81ff0071 0x8ae35f822a8963 0x1a82259c31f0659) (w 0x19e431b44bf8962 0x13260ec8bb6898b 0x13c2262c5d10989 0x34a456244cb8112)))) (q (q (q (w 0xc743dd44df86f6 0x138e160887c89c3 0x32aa273c1d11b45 0xb2c08b44e98976) (w 0x5c64738170822f 0xb2e11982310819 0x49227dc6450df9 0x10b207ac1a501ea)) (q (w 0x49635b8a4515b6 0x7a610c878503d1 0x10b66c78f571775 0x72286c2a71a95) (w 0x6e44e045198026 0x2a1c54e89790ca2 0x212442f8a8b137e 0x26f44dd86c710ca))) (q (q (w 0x259228ec94f0a32 0x4343f5840110da 0xec328849512f2 0x2e7c6648b450caa) (w 0x26e41368263153a 0x1bdc37a837114de 0xd14071403b914e 0x179428e89c10076)) (q (w 0x21944348ab51092 0x266c15386c710be 0x26ec4a78519137a 0x146436289bc8077) (w 0x19b4036826886e3 0x184c44842698c0a 0xfdc24c84308a3b 0x1b1c51485e68933))))) (q (q (q (q (w 0x13c2294c1c70a4b 0x36c6f5452f8d76 0x9bc03a883d0316 0x5be377857b02de) (w 0xfa456481d90a41 0x2b72137c6bf0d76 0x9843bc4521851a 0x6360b2818c8a67)) (q (w 0x3cea29ac37b169d 0x369c27b4537851e 0x15266cb86c08a8f 0x158624a80610fdd) (w 0x2ca2227c1f1089d 0xca2b1c3cd0aa6 0xaec21c84350462 0x20c442786230c4a))) (q (q (w 0x172423381b28aeb 0x119e1a087e88367 0x134a2bbc8b309a5 0xa5c5a7459f9762) (w 0x81e10382090986 0x3e60d280f90251 0x97a055c0ab05ed 0x4a62ea85d3019e)) (q (w 0x3aea104ca3f17c1 0x155449b425f8e7a 0xd3c0b142979266 0xbde23c86e7042e) (w 0x68417b828318e5 0x2a5442f8a8b054e 0xef2261c6c710ca 0x1adc15c82c70196)))) (q (q (q (w 0x1d74261819d1ea6 0x3d340c3818f0eea 0x2a2c53b8555114e 0x340442e89fd10be) (w 0x11e422d839902aa 0x17941538a9d173e 0x1b1c432884910d2 0x151421c8662858f)) (q (w 0xbec35b802d03c6 0x1f40bd81791ea6 0x63c41c87750986 0x266c7a68163030e) (w 0x116c23c82c7113e 0x5541cc8a9d173e 0x1ecc54582a71a02 0x27f4432884910be))) (q (q (w 0x1b1c43485e510ba 0x2a2c17b8b9e82f3 0x1b1c432884910be 0xef62c889a8858f) (w 0x266c23e87bd0ece 0xb1e14282c688fb 0x7e00f80230435 0x2f145ca85911331)) (q (w 0x217c55a82a703da 0x16ae3638865152a 0x26a22d8c6431331 0x140c2d885550c86) (w 0x16ac021840f052e 0x2e7c7a681630f02 0xe6c3de8205069e 0x1fc0c1817d06de)))))) (q (q (q (q (q (w 0x2b6c42f8a8b058e 0x7c43485e510ba 0x21243b682a7152a 0xa141b286c710ca) (w 0x103e1a88e92858f 0x219442482c71539 0x1b1c43485e5081e 0x29941de42c7854e)) (q (w 0xa3c40f43bd8aaa 0xc4c5ae837b060e 0xef44ba83078582 0x6740bd87bd052e) (w 0x1fac23c84950986 0x81454e8b9f0eea 0x5e41a2834b030e 0xb1c1ca8d010732))) (q (q (w 0x179400f876d081e 0x21944348849152a 0x2a1200fc6c7054e 0x5f41cd417983c6) (w 0x2fbc4de417d872a 0x162c4ad42058a32 0x21d43754297929e 0xb0450c42c78e96)) (q (w 0x130e0c286c0877b 0x3682009c01312e1 0x21e41f0819705e6 0x258c1ee84fd1a86) (w 0x2b6c387858b11e2 0x4c4b686cf10ba 0xb52179c50f0a46 0x172c02043dd8372)))) (q (q (q (w 0xfa452c8b7904ee 0x1efc21045039446 0x140c4b386770ba2 0x258c4788043140e) (w 0x148c287892d12be 0x2a545768adb0a4e 0x1b1442f886510ba 0x8342c589651126)) (q (w 0xbcc4b5801312da 0x2b2443f81e885e7 0x172c52c84218b7e 0x21740748a2315b6) (w 0x1b1c0b3885f10ca 0xbcc2c588f112ca 0xfa4496801312da 0x143c4b1852312be))) (q (q (w 0x1c242bd8cee85e7 0x140c543896e8a07 0x6e2281ca8b12ba 0x140e33b85030b66) (w 0x17446a1881f1c6a 0x18c4083895c8b57 0x174433b8503150e 0x16ac384896f1516)) (q (w 0xbcc4b386cf10be 0x2222083c01312da 0x149c08342f3858a 0x12ac7518040820f) (w 0xd944ae84ff1962 0x194464687030372 0xe5a020c7091126 0x12441a6819f010e))))) (q (q (q (q (w 0xa84020868f1942 0x2f1c44b896701c6 0x21245118adb0bca 0x219442e88690f46) (w 0x259444986cb10be 0x4c4b6892d0b16 0x25a427783450e12 0x23c44b18527020e)) (q (w 0x1064af858b0a1e 0x1a3c34884910699 0xf72043c8930ca2 0x156c2ac80870b66) (w 0x21242c589651616 0x217c54586e710ca 0x4c4b6896f0d8a 0x323432b8228810f))) (q (q (w 0x2b6c44b808681c7 0x25ac02086c510ba 0x257c4b2801312da 0x143c4b18527125a) (w 0xaf42ba40418b16 0xf745f740878f6e 0x1c3c009896d0cda 0x291456c896712de)) (q (w 0x25a44af850f12c6 0x1046b78041020e 0x4c363896c87bb 0xf74281c85d0957) (w 0x1b3c53381dc87bb 0x17c442781b503d2 0x20441f866107d2 0x231456d8c8d148a)))) (q (q (q (w 0x140c56d88970b82 0x23c4020868b07ba 0x149c287892d12c6 0x25a4009896d12be) (w 0x4e2c58965020e 0x4a083c08106e9 0x52426540138a46 0x39c42438bfa836b)) (q (w 0x305a0f4c6350c62 0xb3c75c4305860a 0x136c54180ca86eb 0xf760798a648197) (w 0x132e4e5858b136d 0x32ec3b6840f0545 0x133c54588490bca 0x7c42f886510d2))) (q (q (w 0x229c1538a8f0d8e 0x103e1a58519137a 0x136e28c86291379 0x2bcc40f45038b16) (w 0x2efc68745ab8622 0x16c642e8adb191a 0x25e44a785ab1381 0x1b1442f8a8b150e)) (q (w 0x2c2a2d5c519137a 0x26f426785ab003e 0xb442745ab8a32 0x2ea2dbc3c50bba) (w 0x1c2457581b90352 0xfc476b84808177 0x6c415c8b0b0bbe 0x2ad412c88a70d6a)))))))) (q (q (q (q (q (w 0x14644de86c710be 0x1edc26884808353 0x229c37285c11dae 0x7aa0dcca8b156a) (w 0x1e2417a876d025a 0x20ec420836f030e 0x172669a86630246 0x71c1068b5f003d)) (q (w 0x178476b801f87be 0xbb42e486b5056e 0x2194424885f156a 0xd441a2885d13fa) (w 0x2c2c3668bed069e 0x189c0d782368b93 0x58c3cb87e50876 0x2cc42e0865708ba))) (q (q (w 0xbd22e7c6e50f92 0x1722096c12d056e 0xd441a782c30b9e 0x229c314897917da) (w 0x217c4198a8b156a 0x172628c89bd0d9a 0x1b9c2f0815d0351 0x2a2c55a86b51616)) (q (w 0x14644de86cd10be 0x2e7c23c85c88353 0x1b344328849153a 0x1a5a2e7c519137a) (w 0xe3c1b7869105ee 0x29042e781eb05ea 0xbb40c38783003e 0x27f40d48d35156a)))) (q (q (q (w 0x574432884910ba 0x1b9c1a783451616 0x1b3442f8a8b0586 0x14644de862912f2) (w 0x11cc1da401f914e 0x26e42e486c11176 0x16fc2e082cd1a1e 0x114c76b845b0b7a)) (q (w 0x1a2c58582c3003e 0x217c55a89790dc6 0x26f431489c10d9a 0x91440f41a98a32) (w 0xb0c44441eb8c92 0x4b41c786ed08fa 0x1a5c2e881a90356 0x172432a84791372))) (q (q (w 0x2a2c55a862912f2 0x27f4432884910be 0x14644de86cd10ba 0x19dc0f542cd936e) (w 0x1b9a17bc2c30ba2 0x2a2c55a812d071e 0x1b3442e89fd10be 0x7a1dac519137a)) (q (w 0xed43478b0b08b6 0x219442482cd0d22 0x7e28c89bd0d9a 0x26f2166c36f0451) (w 0x1a5a1dac51914ba 0xd441c7818708b2 0xbd41b7801b040a 0x29045a889fd0396))))) (q (q (q (q (w 0x79415b885d083e 0x1b1c50e88491446 0x229c1da801f0352 0x6d200fc519137a) (w 0x1b2a0d4c1491526 0xa643ea41cb885e 0xfac4fe8320840b 0x29cc687885d08ee)) (q (w 0x229c6f389650d9a 0x26f460a894f0b8e 0x2b6c1e842998a32 0x21742f78a7313fa) (w 0x25e405d837112ca 0x171c4d488a70532 0xa664dd8519137a 0x26fc4758b670d8d))) (q (q (w 0x26ec4db89b90532 0x26a433a86830cfe 0x229c4e08591103e 0x8143288519137a) (w 0x207c4e04205891a 0x11410885e08533 0xf9c27e84170d66 0x984132873b0432)) (q (w 0x32c4357848f025a 0x19c0d08d72808b 0x1dcc70589bf0696 0x2edc45381db04c2) (w 0x1cc407880f3168e 0x26f44bc885d13fa 0x11e417e40678a32 0xfa41b181e506a6)))) (q (q (w 0x181c4db8425170a 0x3c40228067129e 0x2d1c3988cb101e6 0x288c4fe8adb176e) (w 0x219442e8ab515da 0x229c20486cb10be 0xad4145827306ca 0xdf44bc838112ca)) (w 0x270437f85911352 0x14644de82050532 0x8b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14757800630218742456355),(2,18791727109),(3,1842008533760098308),(4,16980213949),(5,8707921675710759395486),(6,14943574136288721600516),(7,13825851550),(8,64641419521852573970057645351766310916),(9,1148537216286769206),(10,981874339568910491),(11,981891931754954907),(13,1765473183786131486),(14,2081017),(15,981853445827543095),(19,7969952822025367421084),(20,10330568524683647590420),(21,1153061709319905463),(22,1787965339641208836),(23,4827795387311366601524139315839138),(24,113945317246293609883705348),(25,22972025741072761161400324),(26,255039224581425708654999519236),(27,255041944849009797557095907332),(28,8560329699377060315302),(29,9445813949510855229530),(30,9372063014658963726505),(31,544997684500291664),(32,77077876414986221023313974),(34,1085487369782247497),(35,145140367032329),(36,13423018121),(38,11275534473),(39,7600905337914900496554),(40,16107577515),(41,1531292598487629901),(42,9371792768990681841823),(43,1044962119760928937),(48,1842014031989407748),(49,15906611389),(50,1153061709319905515),(52,117658147291287),(53,93700606421159527641382971),(54,77380661380308376802107567),(55,563003835665784909),(58,13691617436),(59,93700237486280254487199846),(60,7969957327274262208665),(61,140204712829115),(64,222656339492894),(65,101167015632933),(66,129208120131771),(67,69294386187834199039426096137224028164),(68,117111008805013),(69,1148557008905388090),(70,14698569890),(72,72846340961487381234901150),(74,2804202359321729925138),(75,5152306513329557561975853075021994),(76,117111478706329),(77,1058472919515340958),(78,1116994974384062515),(79,614087779583185000446676451410),(80,117109935120537),(81,36573806464475020149465092),(82,8121016388),(83,188572821504050),(84,112162870960277),(85,11437260579116744351763),(88,124824616366432827151122451),(89,4169446102449175207977),(90,106663500800149),(91,1153061708514549943),(92,116011497177237),(93,1148557009308049591),(94,116011497177239),(95,130869577672550628622327833),(96,8634112161074939969691),(97,63475763668198435427893396),(101,841882647060106913235037519890),(102,71939757254715705709002906),(103,106663500783765),(104,492747644817365372364481719842048137379844),(105,131407411994782),(106,71032361864188688435003575),(107,103366375219353),(108,66498779238544706291056793),(111,116558635663509),(113,970648358126779305362058788894),(119,117571245988247781886844932),(122,65289152325561135817457800),(123,1630363545429139498),(124,7969822202789947973768),(125,1860040527677186083),(126,968380583385489559),(127,968380584794800279),(128,99135717629538678218235929),(129,5131984484808465964665015606100120),(130,963859941059395735),(131,2877975834164675854366),(132,126037305920856830161600580),(134,140754603065527),(136,25502392365),(139,7896035226495579611288),(140,70125704361435718779175080),(142,227054654545955),(145,4095654622004349616158),(146,124825391345890243392233523),(147,74961887156150512749838418),(148,8523418180336242458777),(149,252565158334463871949644275778),(150,1603451895807402019),(151,66528037437488),(155,1032549597935292788155946991656),(156,68727597654101),(157,896282852139376662),(158,1144030861974249563),(160,873801142920011931),(162,986394983572717723),(163,112162736734356),(164,14295916706),(168,4427168890484417618371198310510226615405232132),(170,175926021586973),(172,22972025817643301749407765),(173,16711630906),(175,162730741145638),(176,1058448727709327517),(177,1747438439814627332),(179,4464575984433589985302),(181,1540278907021221919),(182,69823804812800355059663011),(183,9335119973170271461525),(184,1058463024514744469),(185,1058467421688979645),(186,12101960368816050741273),(188,4464575970687882436630),(190,175925887369247),(191,17114833132),(192,16980517051),(194,127008828465301),(195,1769956437951479812),(196,7969853728537095381128),(198,119859452272791),(199,1783467236833591300),(201,1823999633479925764),(204,11584825526704914251795),(208,1297054836638056472),(212,990910679573176482),(217,633897843780831858414933180565),(218,990910679573086370),(219,1657386792460804144),(220,1032507883833344099625524936748),(222,1711436583045472316),(224,1805985234970443780),(229,36573806514022314444111927),(231,1315075283132653602),(235,94569275629730),(238,6652907672143294846633571762028569),(244,628946084214071732561583095975),(245,77077802709081865632309426),(246,732949363068065809792615391240),(247,127558852821183),(251,9408879933363896836265),(253,1148518522038804630),(254,36572699497683416791547923),(257,819750800968704162),(258,16040804442),(259,8671005645374336860327),(260,70126220951341723100446919),(261,224855362748446),(263,7464808181607999058473310184767492),(265,53881573097508),(267,213860246470686),(268,217708537167902),(270,126037896212163589038473275),(271,139650460000377),(272,614054530138126393590352691218),(273,1049442079217098900),(274,8117540287063797604547),(276,215509513912350),(277,117112149713049),(278,8892375579808234807432),(285,9408686257138100986029),(286,8671010170416655884454),(289,9408767322481753350302),(293,1053937981793280162),(294,117112149319766),(299,14021182889409192509485),(301,1914088669464338473),(302,3615931167705336832038),(303,1441218408124760109),(304,1751936541212688388),(306,1787965338231652356),(307,97868414558356),(308,77380661380308376802107560),(311,886472670311569679483516149833),(314,1342104578082299938),(315,233653805047855),(316,76775571254178210016354486),(317,1333126515751460872),(318,8338730053320861573163),(319,1540278906819698713),(323,225330175238654026754770034692),(324,1769950939722170372),(326,1823994135250616324),(331,11275026472),(332,14631157850),(333,8781505959233354866731),(335,8744747601617900683469),(337,28110846098317549125206020),(340,8892371085556134215816),(341,130303403532450),(342,216060678782980),(343,97318457409704),(344,72544109294885952004866184),(351,14351828127814655426578),(354,1589427),(355,4612127421773908508722),(357,264946674236744958718098243588),(358,1765453939111026734),(360,118761551708317),(361,1787979085415464964),(362,1135009372893061174),(363,563003835598676036),(367,37479504587904174327562244),(371,66801121486530287203008660),(377,1058470171541782690),(379,1148547113099444411),(384,544986138285875268),(386,574474002033287802400930152599),(387,1148521271623344281),(390,9298240005718479437935),(394,500954801041260622132185604226164587741212),(396,9408884439712504668329),(397,213861655527428),(399,225328059175747842285173432324),(400,767553957406875633022946172932),(401,37480131907816965250711556),(410,1531271707766530077),(411,8892375605648972603550),(412,113812272791734),(413,8855491114249071943764),(415,103366643761306),(416,1022656044101626310457158811652),(422,34155032438489284604035076),(429,140754468831419),(440,25234718810),(441,140201558532279),(442,8670987630974753603747),(450,29622040279827086051786777),(451,59489890163016414495491372106742177796),(452,131957302050973),(454,71939757254718455763452074),(464,37783396438941595500732420),(465,195724143550532),(466,56826565841011078619315151099922628612),(468,990909029164458132),(470,7464768567526741854268912224682012),(472,299614738767522564064554704900),(473,65304815943805186527097967171147628548),(475,128658095947979),(478,129208120131767),(480,56826261592485809730557618176326336516),(481,118779507625996565514174468),(483,76775571254180958795423926),(487,11953868503918762827842),(492,112163609419970),(493,8781690621113876734121),(494,544983389372342303),(495,22971214066320769101824004),(502,1042379669033115437226862518276),(503,12027664488512367419461),(504,25692219515670119061798916),(509,574474002033400409435856814278),(510,61151708623732728287229558406856892420),(511,131407411994839),(512,1769956439092584452),(513,8781690634857973473449),(514,1035945575865450695),(515,1035945575865442498),(518,264946674236686412472698241028),(519,8043343428219233067049),(521,1477241706377764937),(522,1040456322788032680),(524,28110846098320297904275460),(525,990910679573102771),(526,71334740848004541286244489),(527,23891599428),(528,886396200846194710691126198302),(530,103371644061219376801177682),(531,76171477256712379035877500),(534,140754468823196),(541,1486237360290619461),(550,124830741298040616528920658),(551,71031291808899631072706723),(554,1761454),(555,202317723656239),(559,1144030861974020187),(560,1044962121640239299),(561,140754468577483),(563,1022640328065971320277887631364),(565,7859186777094421364898),(573,1144050660229890086),(575,14363033683),(576,28110846098317550266187780),(577,918837140267589786),(580,1062978718233084067),(586,1513254010252525640),(587,8117526769666905809044),(588,72846340961481884079562888),(589,70126220906305177406480579),(591,8892393614000101343428),(593,1607811458002092040),(597,25234423862),(598,1878054926387961875),(600,8560329698827304501431),(601,427409774362777320231329489211355457404932),(604,12618815987745122615317),(607,626467786099353760272100114615),(608,1148547663124029642),(609,1040448626005262485),(610,1058472919918264490),(611,14430134434),(612,170435509968951),(613,15435874394),(614,76775607935975732257636522),(616,1711563579859837011),(617,17114521774),(621,119855156772923),(623,631414104503711368321770504344),(624,846771849044107412),(625,117110606323865),(627,100616656674964),(628,990910129816936596),(629,8338770589565932830883),(631,140204712829116),(637,1139543211171610797),(641,140196121886779),(643,93700237486280254487330902),(644,8117540287613754343575),(645,140754468823253),(646,563012079989522473),(649,70126220951325229083672742),(650,990910129817403545),(651,1144042963648520303),(652,249),(654,8892235968220457410713),(655,8523364151435908554902),(656,252559716987521837669936152580),(658,8120729636),(660,11073953860),(662,84634990354072142910529544),(663,1022438076189417620),(665,1319590976985120772),(666,9408911463508352622755),(667,100067035119783),(671,1540278907021025305),(675,972894630655131796),(676,1067468573831110834),(677,1085478024403820697),(688,24483625881584896529629188),(689,1531273906924200013),(690,4612127421774512693298),(698,68623626612401474069734359949862125572),(699,140203236450487),(702,1058449279075770522),(704,139102516822169),(706,623994324130717185556929380549),(717,819750800968704165),(719,1153061708514386107),(720,8892393622247847714991),(722,140201558532283),(724,1860036679722000409),(725,8043604643596234080341),(727,1603468390025469972),(728,13909390029260159860815),(731,1022658461473636684649176801284),(732,117110270623897),(741,15386196902770717016099),(754,3547457),(782,8523323606392395554974),(788,8389599291),(790,1153060608935805085),(798,76773726363573865208463530),(800,1148547113099509926),(801,118210252169369),(803,138554573168874),(804,71939757254703061325463722),(814,1139542662825345181),(815,1612347497383387183),(820,132507192090782),(821,8892407131946815783071),(824,132507192058014),(825,77380661380294631497326750),(834,68724040630308),(835,8671010170415783207082),(851,17181941995),(860,963872587053187123),(874,1058448729051619482),(892,8375794704094321926329),(898,1058463024514875541),(909,8389599277),(911,3121509),(916,1058472920455225522),(920,170428262178838),(923,8120975396),(924,563010433741979690),(926,175926021562405),(927,3252489),(928,140754603008190),(931,233103042428978),(933,231453774987314),(935,8121049124),(937,235302065684530),(941,3219733),(942,3252501),(946,1441182120549802009),(948,1878059873988960291),(951,3514715),(952,68723436609562),(957,3219749),(958,3252517),(962,3252519),(965,9150566961835326505053),(971,3186987),(974,3383643),(977,3416379),(978,77380661380295731948413097),(980,3449143),(984,3383611),(985,3416411),(987,229254751731762),(988,139104060407995),(996,23891632164),(997,2679077),(999,881438698402126525439001567260),(1000,3252549),(1001,3318085),(1019,3449173),(1022,1324112719359836199),(1025,3449175),(1027,1657521483037859919),(1029,563000537063768138),(1030,127008761307302),(1033,110512261275801),(1034,8560329699376321839267),(1035,3615953696699328118806),(1038,3449189),(1039,2089134),(1044,3449191),(1049,3416427),(1051,3481963),(1052,3187055),(1057,508965585724760105),(1060,3481969),(1061,1603410123626815524),(1063,227055728476210),(1067,13577938677308997992558),(1068,195719982325801),(1069,8707921672961711882405),(1073,76775645018614514270404668),(1077,1071985919098699949),(1078,11806425146921314607145),(1080,563016479982395465),(1084,17114734779),(1088,140204713017557),(1090,959370086669648025),(1092,1058470171541651618),(1093,1044962122311262374),(1094,7969916788280345002120),(1098,9445881516150992011433),(1099,1540281106178498585),(1100,139104127639708),(1102,1153061708312830135),(1104,195717969240100),(1110,202317723713583),(1112,12545227169837714227229),(1119,8121049156),(1120,11437373169107428753427),(1121,1032550203062307902870994173993),(1122,2089007),(1124,1612349146651091011),(1134,7969952819276588564616),(1138,129206912049330),(1139,15772303523),(1141,4464621031426389368905),(1144,981902378725433398),(1146,8781713157805590405283),(1148,11476992165),(1152,563000536795357257),(1158,11806479219253901189161),(1160,140754603090103),(1164,208915598581789),(1166,118209782268057),(1168,1148520721666203814),(1170,11438116335072815579174),(1172,124259244089522),(1192,732933047292525086691809869860),(1265,9445818463005819003055),(1266,66527030820914),(1267,1071983718196240547),(1268,563000536661114948),(1274,66527366266918),(1275,4464607518428148195369),(1277,23892107362),(1278,3383607),(1280,4464575970687882510377),(1281,139649251942449),(1287,1612350796187099174),(1290,8671014676765800259753),(1291,132507057873052),(1292,129208120131762),(1296,1531305793096949842),(1297,3481959),(1299,8523413693780588830883),(1303,15168323767),(1304,199018987479114),(1305,544989436820758578),(1306,199018987479082),(1307,1071985917487964323),(1309,9335124487216131694765),(1312,23891599396),(1314,3383655),(1315,1612347497383649359),(1316,130305551278274),(1317,140203773485214),(1320,1540278906819960863),(1321,1040449725718405270),(1322,186923084324869),(1323,1540287703248683087),(1324,1540287703517159503),(1330,66526292647958),(1332,195719982514212),(1335,16980353196),(1336,138552223965370),(1339,3416405),(1340,463921344858964041),(1341,1531274456680013844),(1342,508967237945057321),(1343,3407993),(1344,76171182126819398229393511),(1345,544982289659494429),(1347,25502392379),(1349,3416445),(1350,68727597662267),(1351,68727597662268),(1352,1153061708514517182),(1354,3481897),(1357,139100973129882),(1358,202317723713577),(1364,3449209),(1366,1139529467276443796),(1367,3514649),(1368,4464440851152175808532),(1370,3416421),(1374,113262516822174),(1375,127005875314838),(1377,2924841),(1380,196819494158374),(1381,108208158978402740492623910),(1382,196819964190790),(1383,23892639749),(1387,127008827957397),(1389,3383639),(1391,828762948696719399),(1392,186931338715141),(1394,140754603040951),(1397,140204713009335),(1398,3481929),(1399,544982289659494420),(1400,116556353429509),(1401,842274297670394025),(1402,4464526443738176921625),(1403,10330505466592283009044),(1405,1085495069048692899),(1407,1040435979809480854),(1413,8389599324),(1415,68726054158404),(1416,544986138151632916),(1417,563012083211010128),(1418,1540287703248683081),(1422,195719647109193),(1425,8781690634857973596329),(1427,23892107367),(1432,23891632196),(1433,27985199172),(1434,544986138285875220),(1435,195719647043657),(1437,102266125508775),(1440,481935193612558386),(1442,195720251088973),(1443,1396163717200535577),(1447,1071985916682657955),(1448,1612349146650828835),(1449,139104396083420),(1451,13208364209366475661353),(1454,1148521271623344298),(1455,74961259975859206551306404),(1456,8892402629444485013660),(1457,1459212463790161989),(1458,139102651064468),(1462,14832083065),(1465,195728505659460),(1466,1062978718233223331),(1468,12618036865013211799574),(1469,1540281106178695193),(1471,544986138151632969),(1472,981902380739748003),(1474,1612349146651091017),(1476,8781695141208057520291),(1477,100616321048724),(1478,4169446102449175281737),(1482,195719982653513),(1484,124258908332215),(1485,563000536661114953),(1486,208915598630989),(1487,202317723467817),(1489,15705137349),(1492,15705358435),(1494,139100771614868),(1499,170428262178854),(1500,1053944575775555645),(1509,13135540992945058021412),(1510,855785096552431639),(1511,563012083210747952),(1514,119861130461267),(1515,199023081144427),(1517,139100973129898),(1518,1058450378654703779),(1522,195730117312580),(1523,71335294344894647226482863),(1524,188022327386179),(1527,8389599292),(1528,188022595969094),(1529,1071985919434211494),(1530,1396176911071592495),(1531,8744810636617775857818),(1533,131405465313438),(1534,963886874597425235),(1535,103366643826847),(1536,1139539913106489500),(1537,8560329699926614810820),(1541,8523251548799699968169),(1542,13135396861812385611816),(1543,64684541936387270565503131),(1544,1630365194696581194),(1546,66528037683241),(1548,1017928978399789251),(1549,623993719630913892841420079276),(1550,574461911299320603914576052360),(1554,1139526715812634772),(1557,12618036865012607672345),(1558,3800421132487614603289),(1560,1441220604195168304),(1561,1044953874698936456),(1562,1396149973305188390),(1563,188022595969046),(1564,126458199302230),(1566,126458065084500),(1569,1148549310846885972),(1575,229255355711538),(1576,846777896962171043),(1577,1441214007326769193),(1579,1657386792661942313),(1590,1531273906789957709),(1591,990910129816936569),(1593,10920801280799883444249),(1595,188022327517206),(1596,128657222557782),(1598,195718774595620),(1599,1333126515751460900),(1600,136355146301539),(1604,563003835665760306),(1605,1261054626854281224),(1606,1540292101295194191),(1607,463921344993206345),(1611,8781690634857772146863),(1614,129206710657187),(1615,129206710624419),(1618,188029843726421),(1619,1531271707766693965),(1620,2916357),(1623,990910129817329860),(1624,188022327418947),(1626,13624737989),(1628,11584834534455803854867),(1632,1878059875398467634),(1633,120960709206164),(1634,8560329682881567023240),(1636,195720251088969),(1638,53881573244978),(1641,1747441190875791432),(1642,117661368910023),(1644,1630397080735146082),(1645,1441214007326769199),(1649,1342130966160039973),(1650,140754468831445),(1651,1558296054712672282),(1656,990910129817362633),(1658,7342299593926838509650),(1660,990910129817403588),(1661,120960709206212),(1662,1513254010252492869),(1664,1441220607819104301),(1666,9445723876418527658136),(1667,14020088490508136546308),(1668,1441220603456757785),(1670,1342104577746755623),(1671,66528037683280),(1677,25569280068),(1678,574473699433001613256558190728),(1680,3615931166055800913942),(1682,1878059873988993079),(1685,31133455808773400576704534),(1689,208915598639149),(1690,13578199816260813209647),(1691,12684599417),(1693,209463542431794),(1698,229263408775218),(1707,66527634800690),(1708,544989437089210418),(1709,963877533245440151),(1710,208915598581837),(1714,140204713033918),(1719,140204713058517),(1722,9408897926320587399322),(1725,1135043459766976572),(1726,13691756731),(1728,112162736898212),(1730,954870333856481429),(1734,15168323771),(1735,140754468823260),(1736,1441185969645805593),(1737,29621892683356498238521369),(1740,918837139931873428),(1741,93701048998885614041096251),(1743,124808261599429),(1745,100616656683156),(1747,14832804012),(1751,130304477339796),(1753,9298154425777735000217),(1755,633902376736029476273035395222),(1756,1067474619668471956),(1757,1153060604774555796),(1760,1135033558055567419),(1764,959382731724456093),(1766,8781708641010212880551),(1767,8523224525002509721750),(1770,72846562344937562890952873),(1771,6936804528615503184020),(1773,1148549312122437783),(1774,9408879910273146044591),(1775,959382180894810260),(1779,104465886994601),(1781,103914654646424),(1782,563012083210739753),(1783,127006345191593),(1788,141301540077764),(1794,124806919127188),(1797,2072817),(1798,1612347497383321641),(1799,8633923006041897058458),(1805,104465886863513),(1806,1135035757280305188),(1807,138554169589859),(1809,7822239234750920949799),(1812,1053968770869780564),(1814,1603420021513486404),(1816,1135033562417799270),(1817,77077359856596066097152150),(1819,139653681193028),(1822,109416420715174638480080938),(1823,199567937781810),(1825,5030631863655118161280866647736440),(1826,983013855466622432636825837576),(1827,846779546229661850),(1828,9335043405377187455124),(1829,927846539149631651),(1830,9298122893429356421191),(1831,76775645036653104183443577),(1835,71032730740510171787002023),(1837,873798943896707223),(1838,12483518613),(1840,963886331486199974),(1841,14021056788617881100317),(1845,15503868067),(1846,846777896962203817),(1849,139653412757572),(1850,74960116232682942630133908),(1851,106663500767381),(1852,846779545894019226),(1858,1040445327000658083),(1861,103366375317668),(1863,139650460467263),(1866,120960574963865),(1867,138554573168797),(1870,140754468700364),(1871,1085496715363328169),(1874,102816686645417),(1875,13135613073079688339529),(1878,954852741670437013),(1879,1531305793096966229),(1880,103366643802266),(1882,990909030104375449),(1885,8121016356),(1886,1153061708312797359),(1890,12618716960784082681881),(1891,13209003790334295916614),(1892,1711499812279394416),(1897,103366375350441),(1899,195719647174733),(1901,139100503253161),(1902,2449701),(1903,767593554413274295213503209522),(1906,563012082740985903),(1913,139652205445189),(1918,3800470677031586553897),(1926,93699647181460495489728571),(1929,140200014897321),(1932,8892402629447102455981),(1934,1657464312124285038),(1936,1603421121025835208),(1937,1711484419116605524),(1939,1612350795918204966),(1943,1117009269243183173),(1944,544982289659535380),(1945,1044962121035882659),(1946,7342970121127700349940783689072674),(1948,1053944579600760895),(1950,1612350795918270511),(1951,202317723713581),(1952,846774597823266969),(1953,544992185264070711),(1958,940945655644488522878473805828),(1959,202324166189097),(1960,13355938164155175542863),(1961,1396146124410331167),(1962,8744716069821761413304),(1967,108208011521562439939194918),(1968,12544930002089819013140),(1974,7527118359970459230364),(1980,1135017065582338117),(1982,93699647064350406463643686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476097 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b44a78a01136d 0x1144c584a10f4a 0xdf44b28979056a 0x26f44e086ff0702) (w 0x11614c83650a32 0x314c1a284ef0075 0x26fc36388690bca 0x26f44dd820d081e)) (q (w 0x2f54627403b8a32 0x14c421680791372 0x27f45a389371026 0x1b1c4df885f10ba) (w 0x25e415a89a9003e 0xc82033c519137a 0x21945118b850cb2 0x846363885d13fa))) (q (q (w 0xa2e252858117a9 0x13f41f08d4503ed 0x24dc10889b70516 0x27f456d8b471962) (w 0x26fc42f885d1316 0x253c00f86c700ce 0x25944bc82b50076 0x1bfc1c0837d1352)) (q (w 0xa641b288a70b22 0x14644de80451376 0x6341a1403b9382 0xa6a022c2c9009e) (w 0x2edc618832b03b2 0x2702033c2b50696 0x17445cc418d8b22 0xec1028d6483ef)))) (q (q (q (w 0x7c4df42119382 0x7e4b289bb0422 0x270440f82051d79 0x1c6c0dc4211803e) (w 0x91435b89b90dce 0xc3c070804509fe 0x26fc54389790592 0x2a2c56d82110e12)) (q (w 0x26a4363885f10ba 0x165428c89bd031a 0x7c4e0881f0402 0x3af44e041b98076) (w 0x304423a8d068423 0x229c4dc803f11d6 0xfe4df8519137a 0x16ac05a84f11335))) (q (q (w 0x91432486bb0bae 0xb2401f85350daa 0x2a2c419850312f2 0x1c244df86c910be) (w 0x26dc10885b30b5a 0x26a401d82050372 0x14644de89bb031a 0x7e00f89c1103e)) (q (w 0x19cc4df84db12f1 0x1c3c2cb85950056 0xd9c033402b803e 0x21744fe885f0f46) (w 0x25e201fc8690bca 0x1b3401f806790f2 0x259440f803b040a 0x146400f89bd0056))))) (q (q (q (q (w 0x27f45db8066807f 0x26dc0f1837110ba 0x12843d2806d129e 0x259400f870f103e) (w 0xa2c49b40678056 0x2a444db84251856 0x259400f870f0076 0x26a4033898b0056)) (q (w 0xfc4df401f831a 0x1b2442e8adb003e 0x6d200fc519137a 0x2702015c149044a) (w 0x1c3c134401f803e 0x329c097403b8942 0x19e0c18c76807f 0x8640c1c2bd04c9))) (q (q (w 0x2c7439e8560831b 0x39c08941b98bc2 0x9045374113833a 0x91c11e804e840b) (w 0x174404284c703fe 0x1bbc6e440858582 0x91426942119132 0x1774577422596ba)) (q (w 0x35c7b6423d8d66 0x2aa06bc2c10012 0x176447a40ab815a 0xa2e63f812284d3) (w 0x13a14cc6571159 0x18d4318863d090e 0x10d4019429b97ce 0x744ee40338872)))) (q (q (q (w 0x56e0ad8980803b 0x30a17ac3bb08e1 0x35f47aa42fd8666 0x239464e80fe8643) (w 0xdd2199c4bb0592 0x29c27f43538bb2 0x11bc14f40a7895e 0xd8e31584cc853f)) (q (w 0x92a1b8c02d031d 0x34ec54341bb8376 0x4a21bac5bf0497 0xb2c31141298d7a) (w 0x162c00f42cb8c4a 0xe3e15a8d208703 0x6ce28c87190365 0xb240e18e4b061d))) (q (q (w 0x13c28786f88387 0xddc184830f051e 0x70c0618141001e 0x50625d8b990592) (w 0x273c09a81310065 0x70e28c88b51302 0x135c26c80c907e1 0xf461dd8b32876b)) (q (w 0x14643c589e91345 0x276c39c89ce881f 0xa4c02244178a32 0xb242c5889d1b6e) (w 0xa4e047809306f6 0xdec022828f1cc1 0x26ca212c58b0126 0xd146bd8bef14ca)))))) (q (q (q (q (q (w 0xb24189850909be 0x16b4147892101c2 0xdec02282930b66 0x146440f858b0126) (w 0x103c17a8d7c885b 0xb24189850909be 0x7c4d884af1242 0x10b44ed85190b16)) (q (w 0x191c21286c1076e 0x21e42d685b50b66 0x11414782930592 0x207c2c5809306f6) (w 0x5a022c5910a32 0xcf41a180c102ca 0xc3c0fd828f0402 0x162c40f808f008a))) (q (q (w 0x3d7a022c37b0592 0x14644148aa90d8e 0x2de38780b68183 0x26c44c98c8f1345) (w 0x2c5435c41fb8a32 0x21743db821d15b6 0x2de44b9428f90be 0x3df435c82b505e2)) (q (w 0xa4e4fe8adb109e 0x2744d88d93127d 0x16fc149885d0d8e 0x14f419642938a32) (w 0xd2c42f8a8f0f46 0x26c44d989770d96 0xbc628c86b7095e 0x257425585bf051d)))) (q (q (q (w 0x1b2a149c2f10526 0x23c44ae85bf051e 0x72a147c51912da 0x1ae44f241cb87d2) (w 0x25cc10e8a7e85e3 0x11fa10ec2f10396 0x16fc10e84a51d2a 0x2282178c28f0526)) (q (w 0xbd63cb826119c6 0x58c0d082510725 0xcb409882f50ee6 0x20643da8b370656) (w 0x79407980f10f82 0x1edc427874b03ce 0xd2c2df825d071e 0x264c4c089db095e))) (q (q (w 0xbc445a809d1362 0x7c149810b051e 0xb1a0f3c5190b16 0x276c257834b0b7e) (w 0x146404e89b11302 0xa4e2df8d58851f 0xa4a163ca8d1365 0x16fc10e42f1856a)) (q (w 0xb1e17882c6843b 0xb1c4bb84af0439 0x25bc546895c843b 0x1544147821d058f) (w 0x162c00f862103ce 0x14c468e41e78b22 0x250410ec6130096 0x16fc77e8d9312b2))))) (q (q (q (q (w 0xad425085e9151a 0x285c4f1428f858e 0x14c42dd81a7103e 0xbaa0d3c4a10e1e) (w 0x1b1c42f8ab5164e 0x207c0b487a5064a 0x16ec682818b1bd6 0x5a628c84a10e1e)) (q (w 0x27f478685551b35 0x5a429186cb10ba 0x12bc1478551034e 0x79c2c8858b003e) (w 0xd942ca85a500ca 0x207a0c5c0b70e1e 0x1ae4500894d0f4a 0x12842c8818b12c6))) (q (q (w 0x16542d2806503ce 0x62e05b870f06ca 0x69c4ba852302d1 0x162c00f85510aaa) (w 0x1944c180b703ce 0x16542d2818b0e1e 0x217c54586e506ca 0x1940c589830d9a)) (q (w 0x5a638785950b4a 0x1e9c5a3821d127d 0x12bc2df87b7013e 0x25b404e89b11302) (w 0x1940f384a102d2 0x7c2f485950b4a 0x1c3c2c880b70b16 0xe3204fc51906ca)))) (q (q (q (w 0xa443208687075e 0x17440cb881f157a 0x17141e041698b16 0x37044e3418b8b86) (w 0x2dc19c816912f6 0x21e428c809f0cce 0x1963878064813f 0x19404f870f0e05)) (q (w 0x3d0c4b740658cce 0x12bc644409f9392 0x5a610485f8816f 0x6d2093c519024d) (w 0x65e0a4808905ce 0x69e699871f10b1 0x187a0f3c5190c31 0x146430b42098a32))) (q (q (w 0xa4628c89c6851f 0x268a163c519127d 0x14644d842e78a32 0xbd628c899285e3) (w 0x275219cc51913b5 0x14644b643438a32 0xe4e28c89ce871b 0x255a1d7c5191169)) (q (w 0x146438c43b78a32 0xc9628c83248783 0x390a207c51916bd 0x146421344258a32) (w 0x10b628c8f2e884f 0x320201ec5190079 0x1464110442f8a32 0x27628c809c8443))))))) (q (q (q (q (q (q (w 0x113221ac5191ce9 0x146423d444d8a32 0xf6032803c88b7 0x289a237caf1075d) (w 0x1c2408644758baa 0x11de2c18cf0821b 0x237223dc5d11429 0xb24027447d8a46)) (q (w 0xc663068318809f 0x2ea243c6050931 0xb3c22740bb90f2 0x35e18980d6859f) (w 0xce2227c6c70039 0x1cc6cc44998d8a 0xf7e01183de8957 0xf0a1f8c02507e1))) (q (q (w 0xc4c28e4025804a 0x46608c84288787 0x1e2095c39f0255 0xc0c18240798a62) (w 0x9e29180268607 0x72182c3731b6d 0x387419c44299c6e 0x140e718829089b7)) (q (w 0x137a284c6cd05cd 0x393c00e44df8592 0x5be0b784ee8a33 0x83a04fc09f0671) (w 0x1adc0a8405980b2 0x83e25e801e82a3 0x7a046c08d003d 0x112400f4445888a)))) (q (q (q (w 0x12f62cc801e8893 0x7a223c447003d 0x15a400f451d8ace 0x159e2b5801e8a7b) (w 0x7a2b4c56d003d 0x162400f456b8b0e 0x161e2c6801e8adb 0x7a2c4c59d003d)) (q (w 0x15c400f44418882 0x50e0a1801e8ae3 0x7a09fc13f003d 0x15cc00f454d8a9a) (w 0x15be2b7801e8ae7 0x7a0a2c145003d 0x14e40a5401f8a9e 0x114629c84508297))) (q (q (w 0x2e02225c5390895 0x14e400b454f8a72 0x5629c8014802f 0xc0a29cc5390b4d) (w 0x1cc72442ff85fe 0x2fe0ce80be80e7 0x2202092c6b50249 0x12ec081416f82de)) (q (w 0x16602d80588207 0x62a0a8c2b502a1 0xa54321418b8d66 0x7fc2894295923a) (w 0x12bc12e43038baa 0xbc41c6815b085e 0x217c043885c84bb 0x66c01985448a27))))) (q (q (q (q (w 0x94411a86b7057a 0xcbc1968395072e 0x72a0cdc36b0266 0x2fa40774251895e) (w 0x12bc3bc821709fe 0xcbe23d881e81df 0xc4c72d8dcf0251 0x4a62ea85d30582)) (q (w 0x2f608b80bd0615 0x7a185c7090e81 0x6440a5447b9cba 0x162425e800e8297) (w 0xba418888f8897b 0x2f6c54d80df05ca 0x6ec02a454586b2 0x391c0dd408f811e))) (q (q (w 0xb8c06f81bb867e 0x2a42a3458985ca 0x5c05a40a984d6 0x10c42458d1c816b) (w 0x14f42b480748917 0x3ee07d83408a8f 0x27622c5c70f1221 0x146c230458d8a2e)) (q (w 0x111e223862e8a37 0x166607980f10441 0xf7a05bc0b705e1 0x177c2f385c504b2) (w 0x169e22280748b3b 0x18ba2d5c62f1e32 0x19e422345a78b4e 0x161c00744478ba2)))) (q (q (q (w 0x17262ea8b888b6b 0x112622485d70c5d 0x4fc2248b610289 0x15962aa85648893) (w 0x11aa2e7c4450c69 0x11ae35e85d90bae 0x174e1628c510111 0x70c1a48cb90441)) (q (w 0x188c1d782cb086e 0x56c1c986250466 0x28dc038844a8387 0xb32038c01916c2) (w 0x16cc27842cb86da 0xd32225c20f059b 0x7fc08b45dd833e 0x17be11585808bc7))) (q (q (w 0x174c03a83d51bf1 0x15c41ac8ea50dee 0x45a2b8c0dd041e 0x524115811783e2) (w 0xd6423d41f18976 0x1b02231c6f708c6 0x125a2fac2c103e2 0x12ec28a449787ae)) (q (w 0x143c1c282f08a2b 0x17de1b382c71a0a 0x11a42fb80db0751 0x1974004809d08da) (w 0x13bc03d87090116 0xe046b7857b1102 0x1ee1c6842f003a 0xea6472870505d1)))))) (q (q (q (q (q (w 0x1306260867702d1 0x12ec28788e70351 0xb940e883248bef 0xb1460080dd05d2) (w 0x1c2400e45ff8032 0x292203dc07b0a16 0x6a403a46038756 0x23c00b85708c13)) (q (w 0x74417285d31c1e 0xb041888edb1d16 0x13bc00e457189de 0x183e0e88e8a8c17) (w 0x143c14f817f0039 0xa4214fc0090976 0x165c5c683051bb6 0x1c2408684af091a))) (q (q (w 0xa7c178801d0702 0xd0c1c982c105ea 0xa7e03d8e0b0c16 0xf5c27b816f0039) (w 0x182c004829f0a46 0x2bac00e416f8af6 0x30a03dc07b02de 0x3fc1fa81410296)) (q (w 0x1444472870501aa 0x5c45b240c38582 0x125a06ac2c10976 0xe9c08140ff81b6) (w 0x143c27686fb1492 0x40e03d8c6f0976 0x13da0a0c06b12fd 0x36c29385810c06)))) (q (q (q (w 0x4bc32a834c8297 0x44c0cf84111a1e 0x2eb40628029022a 0x2abc39881c7130a) (w 0x3ac1e4874f13fa 0x274c4da885d10ce 0x22f44cb89d90852 0x52c36789711286)) (q (w 0x40c03d86fb1c16 0x61425886c08053 0x71c74582e90412 0x274c2e085190bc2) (w 0x382c367885f156a 0x40e01482c100f6 0x40c25d854919f5 0xa601482c10df6))) (q (q (w 0x16c41df82990319 0x217471b8d57023a 0x274c36788651092 0x261444b84af13b2) (w 0x144a18997136a 0x21744338adb155e 0x13bc01441038d9e 0x17fc0a482cc8053)) (q (w 0x142c0a58c0101ba 0x254208ac0290df6 0x642ec84bf1d76 0x71c18882090556) (w 0x45416082e905ca 0x52c3678865152a 0x18e460080dd00f6 0xa62bd80290df6))))) (q (q (q (q (w 0x13b408ac3bb1c6d 0x15400a820f02df 0x64162823f1cf2 0x16c4095850082e3) (w 0x250c4ec897101d6 0x133c42e8adb0852 0x63607781ce8257 0xc414c8ebb1e7e)) (q (w 0x10a44ec89710b1a 0x17a452c800513a6 0x4ac4248adb155e 0x1b1c432885d10ce) (w 0x114c252820f049a 0x10240b8864b004e 0x148c01581ab01ba 0x15ec3dc81810052))) (q (q (w 0x542b6417180f6 0x8fc73c8055009e 0x3847258afe80ab 0xf840f3850107ee) (w 0x11f4252824d0866 0x192c013846d08d2 0x1b3c42e8adb00aa 0x6040b88571009a)) (q (w 0xb1406e807b0f72 0x15ec291802b0032 0x2e8c27640558052 0x5b20b8c20f08f6) (w 0x5b600c82c5030a 0x16344c28a590761 0x32a403b89b512e2 0x217455a89fd15b6)))) (q (q (q (w 0x98c0b686cf10be 0x1540b886fb03a6 0xb140e9840f00f6 0x15ec291802b0032) (w 0x63203bc4fb0052 0x25c42c680310e7a 0x1475d841f04ee 0x2abc2f2814114b2)) (q (w 0x17a455a89fd15b6 0x219442e886710d2 0x934363812b10be 0x9c7058453094a) (w 0x102403d807700ea 0x5c401581ab01ba 0x3a3c2bd80290a46 0x1164669403180aa))) (q (q (w 0x16c44218b9f042e 0x256c4c28897095e 0x2f944a189b513b2 0x2ad44248adb13a6) (w 0x1b3c42f886510ba 0x5c40188e0b0c1e 0x15ec291802b00aa 0xc6014840900f6)) (q (w 0xa42bd8115195d 0x1bea018c03100f6 0x30941eb8e0b0c96 0x148c01584f109ee) (w 0xa401880558af6 0xc406d80548063 0x12d414640318052 0x1f4c5b18541096e)))))))) (q (q (q (q (q (q (q (w 0x17842ef81cf0efe 0xc6277803080ab 0x13a03bce850989 0xeec29441159866) (w 0x148c55684f70422 0x1bec285802900f6 0x15ec0188c0101ba 0x5c42d984628053)) (q (w 0x112c2368ce48063 0x4ae107858309ea 0x1ec081820f0062 0xa4004858306b2) (w 0x2d9416c84c28063 0xc601480310976 0x143c27683bb0851 0x160c01885190976))) (q (q (w 0x1142018c0290012 0x643778471090a 0x12740d4820f1a0a 0xd7c1eb8523004e) (w 0x5b6004858306c2 0x5c64c28b471369 0xa40b68e0b0061 0x111423d812a8063)) (q (w 0x242c18359041e 0x250c0b889708303 0x17dc367885d13fa 0x242c1835900f6) (w 0x188a018c0290062 0x58c2e682170caa 0x4cc098831f081a 0x3b7c11a82310466)))) (q (q (q (w 0xd9c15a832b065a 0x20cc4fe8ca90282 0x217c42e8ab50f46 0x3414020850f0d9e) (w 0x142c234816d0116 0xd1403d870902fe 0x160c229836106b2 0x35bc1c080290012)) (q (w 0x39ac28c40318062 0x60423d84410112 0x160c1ac820f0256 0xf9c5f840418012) (w 0x217456d8997136a 0x6742ee412b8d9e 0x4ac0a0c395072e 0x1402089d91286))) (q (q (w 0x219c4348aaf0bca 0x114c1a2807b0d9e 0x5ba0b8c0290012 0x1ec25d850f01aa) (w 0xa400485830062 0x106020802881ab 0x48c1f488590841 0xe440cf81630d22)) (q (w 0x60c198416f842e 0x73c11c81311142 0xe6c15282a7069a 0x4743bc879b02de) (w 0x12bc10b80810432 0x265c4da836b06d2 0x2ad442e812b130a 0x288c424885f0f46))))) (q (q (q (q (w 0x1b3c43485e510ca 0x2abc00289d91286 0x40c31086cf10ce 0x1ec06a81710082) (w 0x242298359068a 0x382c01882ed0052 0x7fc0df81e8800b 0x382c31f82dd017a)) (q (w 0x6a427b86bb11ca 0xf5c291802702da 0xd841af800508ee 0xb0401480090b06) (w 0x39dc27a40058062 0x2fec7308d5b020a 0x16542cb8373060a 0x5fc086846d0b22))) (q (q (w 0xb0400485830e12 0x2060d883de8083 0x1205ec3110be9 0x1601480310082) (w 0x122459d881510c5 0x38da018c2091c6e 0x32d401885b910b6 0x13dc2978b530776)) (q (w 0x149c2f7814b0352 0x36c1af8359068a 0x1ec0028c6f01fe 0xc601480090b06) (w 0x3fc018814b02fd 0xa40048583000a 0x32d46cf8634800b 0x265c13789ca8013)))) (q (q (q (w 0xa6123804f00ee 0xc622481430cd1 0x18ba020c445003e 0x2cc203dc5d70886) (w 0xa0422d40d58822 0x4c666a8a368207 0x336a0a1cba913c9 0x37c5fb414b86d2)) (q (w 0x3bcc71b40df9d5a 0x5be321854482db 0x5c600e800502d9 0x29920c0c55715e9) (w 0x3d4c114418382f6 0x77c1cc84910802 0xad41538c5710da 0x1ad458e418d976e))) (q (q (w 0x77e44c85a6837f 0x7a624a834d0d2d 0x3a108c4a918d9 0x19e42da42338daa) (w 0x3ac400742398cf6 0x161c2b6835d027e 0x77e2e88a3b03be 0x2fd211fc15f05bd)) (q (w 0x17a40b58123037e 0x27f442f8ab50c42 0x2bb4209885d15b6 0x26d473986c510ca) (w 0x20e433141bf934e 0xa0632883c684df 0x39ca14fc15505bd 0x144b881bf0502)))))) (q (q (q (q (q (w 0x225c3ad84b8837f 0xa0633181231076 0xb9401483110555 0xd643dc83bd175a) (w 0x288c55a80298592 0x3144da81bf10ca 0x217c53b8ef31ec2 0x11fc5bf85510d8a)) (q (w 0x39cc4cb8005134e 0x212155c0051de6 0xaac739808586b2 0x265c0028ef3037e) (w 0x19c20f8122837f 0xaae14289a7136a 0xeb20efc23903bd 0x2194424812b02d6))) (q (q (w 0x217c53b885d15b6 0xa44b8412b8d8a 0x15444e581df0256 0x2dfc5418b85018a) (w 0x2ad423f89b51ec2 0x2194511885f14ee 0x3bcc4d389970d8a 0x9e2014c1bf000a)) (q (w 0xd6416187b906c6 0x144d38b7f0aa2 0x17442b584a9010a 0x265c0148005134e) (w 0x3bcc4ec81711ce6 0xf740914029800a 0xe2095c2b517ea 0x2340ff84e70412)))) (q (q (q (w 0x88c1044039877a 0xbc31885f90dde 0xef4039854f0492 0xa041398d8f0582) (w 0x104c09589710072 0x219457686210ca2 0x261442e8adb13fa 0x2a0c4da85d10bd2)) (q (w 0x29dc7798f61018a 0x2dfc2a886c510be 0xbe4cb89a708fe 0x2794065831b0eb1) (w 0x2ac362885f14ee 0x21744fe82b5168e 0xa941ef40738d8a 0x2ad460a869118fa))) (q (q (w 0x84454188651092 0x11fc08e885f14ee 0x269c362885d130a 0x1cc4b880390197) (w 0x26d47b080c5005e 0x217c53b88bd08fe 0x269c4ec89970d8a 0xbe4c280051de6)) (q (w 0x20ec07682ad1639 0x1cc45fa86630246 0x1ce20985e9056a 0x7fc27382090bf5) (w 0x3142e883bd098e 0x25c42b584a91e62 0x22f4310865100e6 0x2194576885f156a))))) (q (q (q (q (w 0x265c362885d13fa 0xbc4c28005134e 0x1482039c1710052 0x279405585c31a6a) (w 0x12a40c68f31023a 0xad45db856b0422 0x212442f8a77117a 0x179442e89fd10ca)) (q (w 0x17f2055c6c510d2 0x8244ad894302ea 0x131c0ff84e7123a 0x17444cb82c11432) (w 0x15ac2548f31018a 0x1cc055897101db 0x2bb40b885e9005e 0x27644cb86c510ca))) (q (q (w 0x26140028ef3134e 0x147798e730052 0x2ad420982aa805f 0x2b6c4328aed10be) (w 0x32c4d386c510ba 0x18847b080c50072 0x265c362885f14ee 0x3a3c0028ef313b2)) (q (w 0x2194576817101da 0x3bcc4d389970d8a 0xa40178e8f000a 0xbe254856a8053) (w 0x1477980291ce5 0x131c12384cc8053 0xd640428d8d04f2 0x17ea01cc5d10586)))) (q (q (q (w 0xa400e40738992 0x1ee4102829a8053 0x7a2042c2c306b2 0x329421540ab8fd2) (w 0xc744ad8b9f091e 0x37c090811f0776 0x2b6c5d682e31662 0x21740e38ab51092)) (q (w 0x1b143a7885f10ca 0x274c4d389d9136a 0xe241ac82c30052 0x3aba065c01d000a) (w 0x71c42f8bad14ee 0x269c4da874f0d8a 0x154400e800513a6 0xd6a065c0cb0f72))) (q (q (w 0x5ba076c7b90b5a 0x18340eb411f8586 0x11b42b58c03002a 0x9b40478075093a) (w 0xe241ac82c30376 0x1874263408f81da 0x46c2c9858f0a3e 0x23c5d682e301be)) (q (w 0xd6416180ed0712 0x73c3e583ee811f 0x16454e85eb100e 0x6b455a88491446) (w 0x38dc22d885f10ca 0x170400e86c70e6e 0x272c4ec851713a6 0x1024002808f01bf))))))) (q (q (q (q (q (q (w 0x23e06584f90052 0x4bc5cf82a5039d 0x125432a8f508197 0xd043bc87e90196) (w 0x21245f28b45078a 0x217415d8ab51066 0x1d3c6ab885f10ca 0x11fc4c285c10d8a)) (q (w 0x22f44e989a713b2 0xa42048005003a 0xf6c22a40cb811e 0x46e233849481db) (w 0x2e7a076c3f901d9 0x217442481c90236 0x1cdc1e283cd10ca 0x170445e8e370d8e))) (q (q (w 0x3b44ad89d913a6 0x102432885170caa 0x256a08dc9d913a6 0x21246018a9d0c1a) (w 0x343c1dd8865091e 0x102471b80df0d8e 0x261408d89d909f2 0x23c065801d134e)) (q (w 0x3a047c029000a 0x391c5ff80cb8ada 0x159c600813f01bf 0x107a08dc3590586) (w 0x4861148187079a 0x177c2f385c5039d 0x22c41d9805f079a 0x9642f0416f8ef6)))) (q (q (q (w 0x55435a82df02e3 0xa841b68bf5072a 0x77c0b582110246 0xc9c31086e30bd2) (w 0x4940b5803682eb 0x28cc25682b7031b 0x6b656d801d117a 0x5d44e585bf0cb6)) (q (w 0x27f453b8ab5117a 0x60c1cc417595b6 0x314a033c0670307 0xa1414188b1047e) (w 0x256c15380670246 0x17440ef84030422 0x22f431086e30bd2 0x6fe3288327003a))) (q (q (w 0x77e1ac89fb1d15 0x85c08388b10155 0x8444ad82a700ce 0x16fc32d811b03be) (w 0x5d44b881bf1396 0x11fc45e8409191a 0x212442f8a77156a 0x217456d8865152a)) (q (w 0x269c36288690bca 0x46e193801d136a 0x17440a688990109 0x5d62d883ac810b) (w 0x217c53b816b010a 0x217456d88651092 0x144ec89a70d8a 0x3cf40d641bf803a))))) (q (q (q (q (w 0x11fc0df89cb0b7e 0x21744328a2310be 0x744da89a70d8a 0xa404789d90236) (w 0x26c50141ad800a 0x5d400e817700ce 0x217c53b8029010a 0x217456d88651092)) (q (w 0x269c36288690bca 0x19e00e800513b2 0x2ad42df81df12e1 0x3c7400e86c510be) (w 0x46c0d680671396 0x212423f808f0052 0x27644da86c510ca 0x482033c01d000a))) (q (q (w 0x4ac1ee8bf504be 0x3a3c4b888b1056a 0x2164c2801d117a 0xc8c18f82bd0161) (w 0x43c1e283cd07e2 0x3144a18f61166a 0x72417182e90626 0xe640af8345038e)) (q (w 0x9ec0a58c7f1162 0x11fc45e83690506 0x219454a8a7710ba 0xb0415388690bca) (w 0x26d44d386c510be 0xfc20040b1803a 0x48c331817d1076 0x100c4ad82a70162)))) (q (q (q (w 0x188437185e90ba2 0x179442f8a77117a 0x11fc646865110d2 0x269c362885d15b6) (w 0x101a01fc01d136a 0x1ec238842b087e 0x35c025857f093a 0x322c44c89430a62)) (q (w 0xeec1e680ab029a 0x1cfc0b780470556 0x102400d8219042e 0x29dc55a88bd0c42) (w 0x2abc432884910be 0x194443485e510ce 0x217456d847f191a 0x744da89a70d8a))) (q (q (w 0x83401f89cb0cb6 0xf3407d816280f7 0xc4408483c50163 0xdac458825f0b7e) (w 0x217423f88bd00f6 0x21a42f2885f14ee 0x744da89a70d8a 0x1ee4c2803f1396)) (q (w 0x85c090805f0155 0x54c0ab8b3480bf 0x60a07dc3490736 0xa9c07d805f06d6) (w 0x272c32d807b12b6 0x10246468085007e 0x11fc45e86210052 0x212442f8a77156a)))))) (q (q (q (q (q (w 0x217456d89fd10ca 0x269c36288690bca 0x7400289d9136a 0xf741d6403f930a) (w 0x7474789711162 0x35c025888c80f7 0x2b344a183e10a62 0x37bc02389cb1916)) (q (w 0xa9c10c895b0e7e 0x3ec1dd836506d2 0x10241d68a831162 0x2c40844047803a) (w 0x16fc464825f0622 0x30544ad809b1396 0x11c0bb836b1162 0x11fc45e802900f6))) (q (q (w 0x288c424885f14ee 0x219c557885d10ca 0x269c36288690bca 0x7400289d9136a) (w 0x23c033803f130a 0x26d4362847f0b62 0xfe00e800513b2 0x11e1fc8c9708a9)) (q (w 0xe60478039007d 0xf142a1814f09b9 0x6c02f82890aae 0x217c3d98a77156a) (w 0x196425488651092 0xc74089894280cf 0x27ec5d682e3018a 0x219c557885f156a)))) (q (q (q (w 0x5ec1cc407b86b2 0x1ec4ad82a702f2 0xacc15b806706de 0x179442f87b7095a) (w 0x16fc25488bd10d2 0x1b1c4328a231e7a 0x25c44d3856b0812 0x144ec80391396)) (q (w 0x3d0203dc029007e 0xed44a1835913f6 0x1edc25682b307fa 0x16fc25488bd14ee) (w 0x212442f8ab500b2 0x2d5c5a8895b10ca 0x27644b8807b08b6 0x269c36388651446))) (q (q (w 0x16fc01f856b000a 0x115201cc0391396 0x1401c811f06ee 0x17440234039807e) (w 0x1ee1fc8bf2808f 0x1ea017c02f0f6d 0x16fc017407b87fe 0x2edc0ec807b1396)) (q (w 0x27f442f8971056a 0x23c01f86c710ba 0x261400289a70052 0xffc023402f8072) (w 0xd241ef8a40808f 0x97c1cc8397054e 0x29dc55a819d0422 0x1b1c43485e510be))))) (q (q (q (q (w 0xa541c5407b86d6 0x5dc03d89430c86 0x4743db82bd00ce 0x22f4363885d10be) (w 0x12a432d85bf130a 0x269c4ec84090ad6 0x11c4e58039000a 0xa4047803f005e)) (q (w 0x250c1fe83b480cf 0x4743db82bd123a 0x22f453b885d0952 0x2ad402c85bf130a) (w 0x764432884910be 0x272c033845b0ad6 0xe44d3802f008e 0xfc00286c713b2))) (q (q (w 0xa600e8029011e 0x267a017cca70ac1 0x10c13d40398b82 0xc7c2ab8ce6807f) (w 0xa2023c3c507e2 0xa1408140299c16 0x206202cca51020e 0x177c15e85570aea)) (q (w 0x171c5a083cb14f2 0x7342f040678952 0x8ec537407b8b82 0xd6416186f7103e) (w 0x11fa042c0290e12 0x22c15a8d570b22 0x144cf8961010a 0x5405a40858052)))) (q (q (q (w 0x36e45ed833f06fe 0xb0c37b8a6f04c6 0x5fc384838106b2 0x2734692896a811f) (w 0xf1414480e28137 0x2cc428982bd0d72 0x2ad42e08d570336 0x47456d87b30f46)) (q (w 0x21a42f284a910ba 0x1b2442f8a7714aa 0x16c415283148163 0x26b4436839502d6) (w 0x179405889691e72 0x26c42489fd15b6 0x219442e8869156a 0xd1425486c910be))) (q (q (w 0x155c2a986f70b22 0x18b4047808b0aa2 0xe040428e0b0e12 0x11e434840b18052) (w 0x98415280ab025e 0x53c09a8133063e 0x135c1088ce7078a 0x1ecc04d8849023a)) (q (w 0x219442e802114ee 0x2dfc3648b1110be 0x23c04580b10952 0x21470587090c5a) (w 0x982010c0290702 0x1de41a482170332 0x8d40e783df063e 0xa6422c8439086e))))))))) (q (q (q (q (q (q (q (q (w 0x28c43128a9d1e7e 0x1e8c41988491662 0x1b1442f8865156a 0x2684621874f1a1e) (w 0x19441c0889f133e 0x24f40e38b8a810b 0x13641da8737018a 0x1edc02d8557057a)) (q (w 0x4744e685c1010e 0xe0453b8a550952 0xaf41e28532810f 0x1d3c6ab8b31039e) (w 0x2ea418c898e8137 0x2882058c5e118fa 0x71c1ef8da30aae 0xa9404d89530162))) (q (q (w 0x295410884a9153a 0x47404386910702 0x217455a8a771092 0x12a4362885f10ca) (w 0x2163288381010a 0x434185868106e5 0x84042810c810f 0x14316808f0116)) (q (w 0x1a9c0148e0b0e12 0x6e2010c0290e12 0x2161b68bf50d6a 0x2140918b9500bd) (w 0x16c41d6834d0d2e 0x29dc55a84a902d6 0x27f4432884910be 0x21a42f2885d15b6)))) (q (q (q (w 0x26e25683f08117 0x2aa058c5b70431 0x984152834702fa 0x107c055c3c507e2) (w 0x12c0c48c1c816b 0x267a06bc60d063a 0xcec4fb40fb9aae 0x40e4ce894b1c52)) (q (w 0x2682084c7090d4d 0xc2a087c94b182a 0x1c24316808f01ae 0x14c401481091c16) (w 0x3bc11881ce81af 0x2d4420f80f70bc2 0xa4452c865f0ca6 0x20041d7820d01ae))) (q (q (w 0xb1c3a58835104e 0x56c3db87a7168e 0x206466482f5071a 0x18b4047809d109e) (w 0x10bc1c084a90e12 0x4241c98e0b0686 0x8400282e70052 0x3334078804681af)) (q (w 0x30d41c781db04b6 0x1dbc2b180d7076e 0x1d4c3a387a70fe6 0x2741b387b7109e) (w 0xe4c217808f02b6 0x1c2470581090c5a 0x1417384a9075e 0x841c680290702))))) (q (q (q (q (w 0x35e25185e0811f 0x23e010808f05e1 0x165440f83731bcd 0x462078c02901df) (w 0x3a74236849d19ea 0x10bc38482f10952 0x19c17a80f103ce 0x56c1c0810d0ca2)) (q (w 0xe4c0bf82910176 0x141d782e70212 0x23c0438e0b0042 0x2e451740218052) (w 0xc4c7568d850bb6 0x18c1368dbb05c6 0x21c316802114de 0x1c24705817f0212))) (q (q (w 0x23c1608029000a 0x142c88028800b 0xb0c1928588800b 0xa60db83928043) (w 0x2ff2031ce3f0c49 0x12ec26140678952 0x23e0818960810f 0x277a05cc5230865)) (q (w 0x1b440f40bb800a 0x3c638784a100db 0xc609f8a170061 0xbc2037c55d00dd) (w 0x100c2bb82f51202 0x1419c83810aaa 0x3b5c12c82a28207 0x189a084c15d0bc2)))) (q (q (q (w 0x10443e7410d8a76 0x44420c8b9e8227 0x19c2088c6e702ba 0x2e207eca5301fa) (w 0x3b205cc6050942 0x128424d847501fa 0x2a076c6070a46 0xfe41fd400b888e)) (q (w 0x2c2a07ec4bb0b1e 0x16444d941198ab2 0x16940f5411b800a 0x4ae306832e823f) (w 0x7e4490831709bd 0xcc3cb8f348267 0x5c4373413582c6 0xdec6078d74827f))) (q (q (w 0x18ec020414f903e 0x144c140418ade 0x55e002895882a7 0x193a0afc0050c8d) (w 0x14326416f800a 0x5d600289b282e3 0x27220bcc0051329 0x144eb417d800a)) (q (w 0x60e00289a482ff 0xce20c4c0051281 0x144b74199800a 0x6b600289d08337) (w 0x22e20dbc0050781 0x1449241b9800a 0x77e0028c1a837f 0x109a0f4c00514e1)))))) (q (q (q (q (q (w 0x1471641eb800a 0x88e0028498840b 0x2a0211cc0051b65 0x1442b423b800a) (w 0x92600284da847f 0x3b1a130c0050a05 0x145654263800a 0x9ce0028e1e84db)) (q (w 0x3de213cc00505a9 0x142c24281800a 0xa6e002830c852b 0x3a5a150c0051c99) (w 0x140d942a3800a 0xaae00284168367 0x27a022c0050089 0x15b41194005800a))) (q (q (w 0x225204fc5870062 0x8ce38786130942 0x58a156c87902b5 0x128410e42c9973a) (w 0x78413d85f2843b 0x6a0eec1dd0086 0x7945a882f901ce 0x32e2c380ca81cf)) (q (w 0xb1a0f0c0f3186d 0x8da13dc2f1112e 0x194c07b865f16a2 0x7446d38608846f) (w 0x87c05d41d583aa 0xb56291802a859b 0xba16ccae1113d 0xdac6c842dd8b62)))) (q (q (q (w 0x25dc128897285c7 0x3bc543825192ba 0x217c54582330b22 0xb340328ba90702) (w 0xd1420742f98d8e 0x2ad452086e7038e 0x162c16643059516 0x1edc15983048617)) (q (w 0x2ea41c08507095e 0x21744fe82cd00ca 0x164417c830b10be 0x25d217cc6c7059a) (w 0x2a2c182ca870272 0xe04185c6cb10be 0xbe617c830d859a 0xbe617c862912f5))) (q (q (w 0xfa452c889703b9 0xad4149811a83bb 0x54c1c080ef0336 0xa4e17c817d059a) (w 0x66c77e84af0235 0x171c0a983810b16 0x55c1668065035a 0xa4e17c817d0526)) (q (w 0xf7a17cc1391341 0x201c520813f1e9a 0xc5e567897b0b7e 0xc5a08bc311022d) (w 0x288c4248ec9150e 0x156c2ac8ab510ca 0x6ac20482cd0702 0x2a2c372855105aa))))) (q (q (q (q (w 0xc5e14986c710be 0x1ae4bf859100d5 0x13dc0f483ab07b1 0x149c06d84e31d2a) (w 0x217c5458ec8863f 0x2bda191c2930d8e 0x85c4a380c5033a 0xd140b18e8b05d2)) (q (w 0x115c373813f038e 0x25cc2df88071482 0xb04567897b125e 0x212418f8323150e) (w 0x219c55788651446 0x156c2ac8551156a 0x1b1c42f8a8b0dca 0x67618b82cd0702))) (q (q (w 0x13dc1dd80a504c1 0x33e2130c52701b6 0xe1c12883bb049a 0x24bc4b985bf014a) (w 0xa4c035838112f6 0x1b9c13c8a87059a 0x154418b819d04c2 0x27f456d8acf0dca)) (q (w 0x217455a8a8b1446 0x1ae363885f10ca 0x29637285551e45 0x7aa035c06b0619) (w 0x1644166419d8142 0x29a41dd80a883d7 0x217c0e381e9156a 0x67436385b909c6)))) (q (q (q (w 0x14c4035817d0132 0x16c0238a828133 0x47451982bd016a 0x296425785bf0ac6) (w 0x21242f280a995b6 0x21a455a8a770f66 0x88c42f886510ba 0xe0420480990306)) (q (w 0x5f40a9817f0372 0x7ac0ba8293059a 0xc4c56f409980d6 0x5f4002826d0582) (w 0x288c1c08175095e 0x59c36780e110ca 0x5d4257809902f2 0x54c166838103d6))) (q (q (w 0x3c9a002c06b02fa 0xd61f58037006a 0x97c0aa8025083d 0x6c0ec830f06ca) (w 0x14041318ac901c2 0x2ad40dc82a7006a 0x2b6c4328a2310be 0x1b3c43485e510ba)) (q (w 0x3b4a012c17d0582 0xb44013814b068a 0x108418881f1006e 0x279415e802502ae) (w 0x21740dc85bf023a 0x21a42f288651446 0x148c0cd817d0d9e 0x217456d8a59095e))))))) (q (q (q (q (q (q (w 0xe040be817f0d9e 0x2d1c1c08869017e 0x624367885d13fa 0x26405481828133) (w 0x29dc3d988490bca 0x219442e8869156a 0x6e420486cf10be 0xa4c0bf817d02a6)) (q (w 0x7ac0ba82cd0702 0x108204cc06b000a 0x172c0cd817d004a 0x3ac5118adb14b2) (w 0x219442e80e501d2 0x5fc367816710be 0xb341c084af0526 0x5e4002818902ea))) (q (q (w 0x1ac0be80990542 0x68c29c400583d6 0x148c2508d050b76 0x6540f78afe804b) (w 0x181416a85d5066e 0x19c46ea800e80d7 0x18142e482d48133 0xabc57d82d48153)) (q (w 0x126c16282671b4e 0x36c25086050a46 0x21d4554844e816b 0x364072c3450dce) (w 0x369c07f80750322 0x39444240d9834a 0x3645b682d503a6 0xb1405a86ab0ce2)))) (q (q (q (w 0x128430285230936 0x369c07f8074816b 0x26406780f481b3 0x152c662848707e6) (w 0x1814298831d0096 0x11b40b840998942 0xc74025822d0866 0x1b2067c4a10a62)) (q (w 0x14250821f0e1e 0x39629180fc80db 0x2c8c2e483f305e5 0x3a630685d10cee) (w 0x279c08283f71c65 0x19dc2e8888909c6 0x165c18280f58582 0x217c54586e7068a))) (q (q (w 0x87c2c883810d8e 0x11940b740fd800a 0x23e40e986310c6e 0xb143738345081e) (w 0x1b942a882d50032 0x3a4363885f1516 0x1433b85d100da 0xe0418580fd043e)) (q (w 0x12bc2d840e9843e 0x10244bb89471e9a 0x141c085910632 0x2ad465488651092) (w 0x1b1c42f8a8b1d92 0x2a2c543806d043e 0x2f5a036c6c710be 0x172416281c50ca2))))) (q (q (q (q (w 0x642ea81f303a2 0x1b9c2a88bb90056 0x217c54588330dca 0x1430686c70a46) (w 0x106c20740fd81d2 0x2cc43e483bb038e 0x2ee42918551156a 0x2fbc585885f068a)) (q (w 0x1b407480fd0d8e 0xe0410f406d861a 0x25cc438897481d3 0x416032821e81fb) (w 0x145466181b309d9 0x24a20b3c4bb0a1e 0x5be14a850f0836 0x5bc07eca8701f9))) (q (q (w 0x1b942a880e90ba2 0x1b4363885f1516 0x87c0028677020a 0x25740f0831482df) (w 0x25dc38d84af0b62 0x2b6c4fe88651092 0x1b942ac855b10ba 0x2a2c764816f01d2)) (q (w 0x414363885f156a 0x174410680bd150e 0x14363885f1516 0x395c0ef8a1882e3) (w 0x5a42608dcd10d6 0x1b40b882090bf6 0x1433b81050ba2 0x2a2c07e816f043e)))) (q (q (q (w 0x1b407486c710be 0x3f63e4897c81d3 0x2bc4428ab1125d 0x9946ab82b3015a) (w 0x7240c783bf05a6 0x3f41a78b31038e 0x15642ad8973128e 0x32a410f83811616)) (q (w 0x1b9c5dc8345156a 0x1b4363885f1516 0x217c5458a8701d2 0x4344f2406d8d8e) (w 0x17041ef81b1035e 0x2ee40ae80fd0e36 0xe04585855917de 0x8344198ab5043e))) (q (q (w 0x1b1c42f830d00da 0x217c5458a8701d2 0xc6401d406d8d8e 0x1fbc67e88be8077) (w 0xdac1b4820b0246 0x165c07a40ad88f2 0x1f3c0c18459040a 0x5541a28347005e)) (q (w 0x2e7c23c80ad072a 0xec0bf823f054e 0x21242f2857702ea 0x21944348ab514ee) (w 0xc640ab86c710be 0xbe0dc85e90812 0x18941428c8d0cc1 0x67c1cb403b8652)))))) (q (q (q (q (q (w 0xec39e818f0692 0x9942dc883b0312 0x60c15e81c70512 0x35642f083c9077e) (w 0x6b41398b31163a 0x6e42f4868b00ca 0x12bc08e8adb1066 0x21a42f2857702ea)) (q (w 0x21741c0885f156a 0xee01781790d8e 0x48c10c80d51c89 0x8fc1b482a7173e) (w 0xd945288def02ae 0x2a5442482ed0bd2 0x16c442e8adb10ca 0xe04257803b02fe))) (q (q (w 0x217c55a857702ea 0x2b601781790d8e 0x2b5c12481c71c09 0x14041f0860117e6) (w 0x2afc1c180e11bb6 0x12bc18881f91bde 0x31cc0d040e98702 0x7b203ec07d0506)) (q (w 0x1e1c03e866301aa 0x1840c987771082 0xd1c1cc84930382 0x314c1538b9f0692) (w 0x2b40748157047e 0x12bc01d817f0b62 0x2b6c2f2857702ea 0x21a455a8849152a)))) (q (q (q (w 0x1b1c42f886510ba 0x17a4176802f02f2 0x2fc2017c3810372 0x6fc0ec864107c2) (w 0x7ac0ba8d5904e6 0x1b1c42e89fd15b6 0x14017819b056a 0xb341c0806d02a6)) (q (w 0x2b3c61e8108800b 0x26450b80ce805f 0x1cda01dc6071026 0x134a036cbef0106) (w 0x1f62d183731bce 0x27d425683e50129 0x2ad40f185bf14d2 0x18ec2e740838796))) (q (q (w 0x91c2be85d91afa 0x2b60e882ce8133 0x330204cc0310131 0xf7c4c7898d0362) (w 0x1cdc09f8b1d09a2 0x2ad45d4802f00de 0x217c54586e502ba 0xbfa017cbef0d8a)) (q (w 0x181c6058abf0252 0xf0c04f802f063a 0x1416180a1041a 0x15ac2b6821c805f) (w 0x1114241403b8076 0x7e046801f0196 0x3a7c01880990a8e 0xe4084406f8586))))) (q (q (q (q (w 0xdc44f2408d9952 0x135411e825912be 0x134442583cb078a 0x15745f7815d0b3a) (w 0x2a2c65486e5011a 0x2fbc362885f156a 0x1bc16180a1041a 0x2ec017803b000a)) (q (w 0x1416180a1027a 0x514255402f8176 0xf4c03a814703a6 0x3ad427985730ade) (w 0xee06d820f0a56 0x244067c3791c35 0x138a048c6050252 0x26400f40d59a6e))) (q (q (w 0x72479a401f8062 0x2f9439b8e0d0876 0x20cc002832713a6 0x21642df88651446) (w 0x27c362885f156a 0x64c52b87e70f36 0x2464029885900c2 0x269c23f89b51396)) (q (w 0x2a2c56d8acf12b6 0x217c42e8ab514ee 0xbc2b580910d8a 0x7a029c0050076) (w 0x1da404d401f8586 0x2f9426885c100f6 0x1865458ab513a6 0x151c6be8241067d)))) (q (q (q (w 0x246018801f0a7a 0x269c4b8891900c2 0x1b2442f8a8b12b6 0xbc002803b00a6) (w 0x9ac1ab80d88077 0x1409e85b909c6 0x23e404b40538076 0x3fc2978d7d028e)) (q (w 0x25e06d85310586 0x25c6d38db90169 0x14c00282c30c0a 0xe8a029c0db005e) (w 0x3fc27b81470776 0x1544372409781b6 0x2ad454580970133 0x14c363885f1396))) (q (q (w 0xec09e8531000a 0x2ad404f8f208077 0x1406a86c510be 0xeec34240538076) (w 0x9ac1a28da709ee 0x149c2dc84e3038e 0x21c44d3409781b6 0xec0298097132e)) (q (w 0x14741078e9480a7 0x29245ba8be48137 0x5241dd8cb50756 0x149c04c8e9509ee) (w 0x2a2c55a800501b6 0x26601d86c710be 0x285c2e886650b55 0x7c04185691396)))))))) (q (q (q (q (q (w 0x2f9448c81391d4e 0x265c77989a712e2 0x29dc545809912b6 0x14c363885f156a) (w 0x2ec01780050076 0x7e2a3801e805f 0xbc01dc8790009 0x2b241cf8094805f)) (q (w 0x388c3e48b730572 0x252c4b0899d133e 0x156c55a87b71446 0x217c43285550ab2) (w 0x14e5d486c71616 0x1b02041c8071e99 0x13a204cc2c3041e 0xd4a04fc0db16da))) (q (q (w 0xb2c09640b583a6 0x4fc403818707be 0x2a2c4248a2313fa 0x219442e8737156a) (w 0x142461e899d10be 0x156c44f89a112c2 0x35601785550ab2 0x16444d340e99616)) (q (w 0x2c2c2b5809f0aaa 0x3d601782f8813f 0x28ca07ec02f13b1 0x16fc520825f0102) (w 0xc9c2d884cb00b2 0x2b6c55a84a7000a 0xcd443485e510ba 0x2a2c6ae8bef14ee)))) (q (q (q (w 0x27c4da86c510be 0x28410689a70702 0xe0407e80050586 0xb0c050813c80b3) (w 0xbb402c80ef000a 0x11bc1d084ca81df 0xe0402c89b5134e 0x1416180a1013e)) (q (w 0x83405080ef01d2 0x221202cc0050586 0x2a2c37383450a52 0x1b1c27b885f0776) (w 0x141618b0b0aa2 0x20a074c52701b6 0x3f42658297172a 0x2ad454588491446))) (q (q (w 0x11bc362885f10ca 0x27c1c089b5134e 0x4f2041c0e900b2 0x5a077c08301d2) (w 0x396c36a830702ca 0x386c5258535103e 0xc4c022837b0612 0x28c3e740178586)) (q (w 0x2ad442486970cb2 0x227c4cc899d12c2 0x217c43282a7021e 0x3542ac855b0aaa) (w 0x3bc00b8b0b0d8e 0xbc002808301ea 0x1660748059013e 0x146f783770195))))) (q (q (q (q (w 0xe0407e408380b2 0x26c1c089a68147 0x27f41ee831481ab 0x1c6c2d88ab51092) (w 0x219442e855d0abe 0x11fc3628b0b10be 0x28c06a8971136a 0x83404d8381013e)) (q (w 0x212408840838106 0x2c2c42f88651516 0x26c44f894b0d8e 0x375a06ac0a30106) (w 0x314181800b1b5e 0x10242d7820902da 0x29dc5458d07068a 0x4bc5f785b1156a))) (q (q (w 0x11fc22782a710be 0x35414b89b5117a 0x27c01782c30146 0xc4c041809b0702) (w 0x2e0028059019e 0x3234042862104dd 0x30545cf806102c6 0x26d423f855f069e)) (q (w 0x1b9c6ae829712e2 0x17a405180d51616 0x2a2c55a838100b2 0x2b6c4fe88651092) (w 0xb6443485e510ba 0x2c363885f14ee 0x2e04f809b0106 0x174433b82691111)))) (q (q (q (w 0x25c09e40598586 0x20e0058005002e 0x2c04f81391331 0xc6c3fe88c0810b) (w 0x2ad460689e51a6a 0x21744fe88651092 0x217c54586e7069e 0x5ec27f40978d9a)) (q (w 0x11e416583990342 0x25c54e82a7173e 0x212404f80670216 0x179442e8adb10ca) (w 0x1df40c3816310d2 0x7043bb818f0f0a 0x217c54586e7069e 0x11bc07a81190d9a))) (w 0x20c4b08b0b0ab6 0x2c07480850272 0x17 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14757800630218742456355),(2,1523833),(3,1842008533760098308),(4,8707921660866949849258),(5,10268680313),(6,14943574136288721600516),(7,13825851550),(8,64641419521852573970057645351766310916),(9,1148537216286769206),(10,734173611150237787),(11,1148520721598849115),(13,1765473183786131486),(14,2080888),(15,1085496715363319898),(16,70729982713722606068236440),(18,42540448193910233209007449168290185307),(19,959382182841122972),(20,13577857546541316497456),(21,990910679573143714),(22,1787965339641208836),(23,16174489721),(24,1085496715363180634),(25,264946674236677399775751061508),(26,487303126865527955935888018761431965122564),(27,255041944849009797557095907332),(28,128657088340052),(29,17114734713),(30,132506923622569),(31,10920972431330021548057),(32,72846451560878234374987866),(34,140203437547703),(35,57490956727444322620101977985633107972),(36,13423018121),(38,11275534473),(39,927844889882189994),(40,16107577515),(41,4746653363752345965221751930183762),(42,484619581594138019214602515676169163259908),(43,1044962119760928937),(44,9408902456312050917563),(47,500954797045601173527714870967246501675012),(48,1032518768187191901400890417180),(49,4058765635257803096106),(50,17114734827),(51,117661971996755),(52,117658147291287),(53,72846304018452491424833719),(54,828760196360642658),(55,1085496715363295322),(56,72846562340419668203036763),(57,93700532715274969096347703),(58,13691617436),(59,8671010159969147633827),(60,963887431735910553),(61,195720250761257),(62,140202162446505),(64,2804134806976788209692),(67,1040449725718216853),(68,117111008805013),(69,513165916182386205762586349162603858853892),(70,107603031976742746952728637),(71,594281949503887124852529635412),(72,132506923262042),(74,2804202359321729925138),(75,529528217980598470657624612296060939075588),(76,124259109658714),(77,14295441498),(78,102266796179507),(80,117109935120537),(82,1711484419116605531),(83,441402797100253206),(84,72846562322412968020091049),(85,33618105931664286496322934818005399045341037346820),(86,1058448729051570339),(88,68623119490258335372828330798369456132),(89,4169446102449175207977),(90,1058448728380457123),(91,64682143575886925763665970),(92,8892371092153405309064),(93,2080892),(94,124259109626025),(95,15975290243231277899801),(96,1896147400223670310),(97,4766898635458083695459913528737883),(101,1425498),(102,71939757254715705709002906),(104,492747644817365372364481719842048137379844),(105,131407411994782),(107,441379154513133576),(108,959377233092509849),(111,846779546229489754),(113,970648358126779305362058788894),(114,8560329705974398623945),(115,7951591023395503586659571220111385),(118,8892371093253722284201),(120,140203907670217),(123,1630363545429139498),(124,7969822202789947973768),(125,8634031056143163998258),(128,99135717629538678218235929),(129,631421359645224686820703273045),(131,2877975834164675854366),(132,107598013926424692627316740),(134,109411734719759611035541546),(137,7220745817310220496394651571552265),(138,574469467639113534706432688264),(139,963870936913961112),(140,68727597654093),(141,17113776214),(142,227054654545955),(143,77077802709081866706051250),(144,7220792860240639025337993458319364),(145,4095654622004349616158),(146,15237474523479162675251),(147,8486340043503918055506),(149,1148547113099534505),(152,71939757200665364160536739),(153,77077544360068350601519273),(154,4036580538071973786103896169822395683838246916),(155,1032549597935292788155946991656),(156,68727597654101),(157,896282852139376662),(158,1144030861974249563),(159,1711563579859943469),(160,792315780175081872368882360324),(161,1053968764762734642),(162,873801142919979098),(164,14295916706),(165,1441214007192543279),(167,77077691934020390253641897),(168,65969957269495988018261555272701296644),(170,175926021586973),(171,11275305000),(172,22972025817643301749407765),(173,12483231802),(175,16108069098),(176,1058448727709327517),(177,1747438439814627332),(179,9372026974315730346184),(181,1540278907021221919),(185,1058467421688979645),(186,14362312790),(188,13422788680),(190,15436054630),(191,16107143280),(192,4464521940138549551129),(193,14228095060),(194,127008828465301),(195,1769956437951479812),(196,10201563160),(197,846780910995311342739739869188),(198,562203296739513763229722237431357458497540),(199,1783467236833591300),(201,1823999633479925764),(203,972894630923747490),(204,1015928),(205,12214829110),(211,563006584444526633),(212,990910679573176482),(214,15704490090),(218,990910679573086370),(219,17249059056),(220,1015813),(221,8633923006042299736218),(222,1711436583045472316),(224,1805985234970443780),(225,33069976080143050255253520412621774968399576973342),(229,36573806514022314444136503),(231,1315075283132653602),(234,972894628843135132),(235,94569275629730),(238,487341180580966929187847308135758572101657),(243,131957033582760),(248,959382731456176297),(251,1058472920119468215),(253,7896161336627907321948),(254,36572699497683416791547923),(257,819750800968704162),(258,195728774234180),(259,8671005645374336860327),(260,131957033337000),(263,14295916634),(264,186923084324941),(265,53881573097508),(267,213860246470686),(268,217708537167902),(272,36270652577777240387076114),(274,9408897941714421375159),(276,215509513912350),(277,117112149713049),(281,140203907424425),(283,7343118731659176033138053482995756),(284,995412628120985753),(285,8855491097760222904423),(287,1657456615542980718),(289,9408767322481753350302),(292,15704490020),(293,563003834994483250),(299,14021182889409192509485),(301,1914088669464338473),(302,579420622779915867842576629798),(305,1612415118758232134),(308,1071986469458370723),(314,1342104578082299938),(315,233653805047855),(317,12618536800308528111647),(318,8338730053320861573163),(319,1540278906819698713),(320,109959484973125),(323,225330175238654026754770034692),(325,732894054859608582372001611806),(326,1823994135250616324),(327,131957033582792),(328,15436021862),(332,202317723689007),(333,1080992568865423471),(335,6490678105270155553665856026542084),(336,963880279742406727),(337,16108069021),(340,8892371085556134215816),(341,1053908290884829226),(342,140203906760762),(344,72544109294885952004866184),(351,14351828127814655426578),(354,1589427),(355,10201530392),(356,117279824591115033359122436),(360,118761551708317),(361,1787979085415464964),(362,120960574890146),(363,563003835598676036),(366,4204153274048900502449117835242149120745635844),(367,37479504587904174327562244),(369,1441184870067068953),(371,14228062292),(376,14362280022),(378,13422755912),(379,1148547113099444411),(382,4259786395235275114704986659012756),(384,544986138285875268),(394,500954801041260622132185604226164587741212),(396,1148544912062865577),(399,8117526769116479152281),(400,1067470223366906040),(402,101717040758936),(409,8670938105673913131159),(410,1531271707766530077),(415,103366643761306),(417,16107110512),(422,34155032438489284604035076),(425,1058448727910678691),(442,563006583773552690),(448,2089050),(450,29622040279827086051786777),(454,12214796342),(455,441397847418920982),(457,15704457322),(466,56826565841011078619315151099922628612),(468,8670929096825458016420),(470,7464768567526741854268912224682012),(471,983045),(475,11275272232),(487,11953868503918762827842),(488,27986010210),(495,2804103279580172009500),(502,1042379669033115437226862518276),(514,1035945575865450695),(519,7859159752197719523492),(522,1040456322788032680),(526,71334740848004541286244489),(527,23891599428),(530,594281949503896141948328804472),(534,116561655300165),(535,15704457315),(538,6715416575933798350996),(550,15237848374478392541266),(552,1053955576127045723),(554,1761454),(559,1144030861974020187),(560,1044962121640239299),(565,1058470721297547448),(575,14363033683),(576,28110846098317550266187780),(579,8892371093803075444872),(581,591805464962424588981524570248),(586,1513254010252525640),(589,70126220906305177406480579),(591,8892393614000101343428),(601,427409774362777320231329489211355457404932),(606,14429831258),(614,76775607935975732257636522),(616,1711563579859837011),(624,846771849044107412),(629,8338770589565932830883),(646,563012079989522473),(653,1044962121572966553),(658,8120729636),(660,11073953860),(662,84634990354072142910529544),(667,100067035119783),(671,1540278907021025305),(678,13624369242),(689,1531273906924200013),(690,563003835598676018),(693,1761370),(699,140203236450487),(709,17114734775),(716,297131906443057227474093228055),(717,819750800968704165),(718,13134424091440370221084),(719,1153061708514386107),(720,8892393622247847714991),(722,140201558532283),(724,1860036679722000409),(728,13909390029260159860815),(731,1022658461473636684649176801284),(732,117110270623897),(740,1071984270166532259),(745,7859186777094421291157),(753,8523359633541422145688),(754,3547457),(798,76773726363573865208463530),(800,1148547113099509926),(815,1612347497383387183),(820,132507192090782),(821,8892407131946815783071),(898,1058463024514875541),(909,8389599277),(916,1058472920455225522),(923,8120975396),(933,231453774987314),(935,8121049124),(942,3252501),(946,1441182120549802009),(952,68723436609562),(958,3252517),(962,3252519),(974,3383643),(980,3449143),(984,3383611),(985,3416411),(987,229254751731762),(996,23891632164),(999,881438698402126525439001567260),(1000,3252549),(1019,3449173),(1025,3449175),(1027,1657521483037859919),(1029,563000537063768138),(1030,127008761307302),(1035,3615953696699328118806),(1038,3449189),(1039,2089134),(1044,3449191),(1049,3416427),(1051,3481963),(1060,3481969),(1063,227055728476210),(1068,195719982325801),(1084,17114734779),(1090,959370086669648025),(1092,1058470171541651618),(1093,1044962122311262374),(1099,1540281106178498585),(1121,1032550203062307902870994173993),(1122,2089007),(1124,1612349146651091011),(1138,129206912049330),(1148,11476992165),(1158,11806479219253901189161),(1192,732933047292525086691809869860),(1266,66527030820914),(1267,1071983718196240547),(1277,23892107362),(1278,3383607),(1287,1612350796187099174),(1291,132507057873052),(1297,3481959),(1306,199018987479082),(1312,23891599396),(1314,3383655),(1315,1612347497383649359),(1323,1540287703248683087),(1324,1540287703517159503),(1330,66526292647958),(1339,3416405),(1341,1531274456680013844),(1342,508967237945057321),(1345,544982289659494429),(1347,25502392379),(1349,3416445),(1354,3481897),(1358,202317723713577),(1367,3514649),(1368,4464440851152175808532),(1370,3416421),(1375,127005875314838),(1377,2924841),(1380,196819494158374),(1383,23892639749),(1389,3383639),(1394,140754603040951),(1398,3481929),(1401,842274297670394025),(1405,1085495069048692899),(1413,8389599324),(1415,68726054158404),(1417,563012083211010128),(1425,8781690634857973596329),(1432,23891632196),(1434,544986138285875220),(1442,195720251088973),(1443,1396163717200535577),(1447,1071985916682657955),(1469,1540281106178695193),(1482,195719982653513),(1484,124258908332215),(1485,563000536661114953),(1487,202317723467817),(1492,15705358435),(1509,13135540992945058021412),(1510,855785096552431639),(1511,563012083210747952),(1518,1058450378654703779),(1522,195730117312580),(1527,8389599292),(1535,103366643826847),(1542,13135396861812385611816),(1548,1017928978399789251),(1558,3800421132487614603289),(1564,126458199302230),(1566,126458065084500),(1577,1441214007326769193),(1579,1657386792661942313),(1596,128657222557782),(1604,563003835665760306),(1614,129206710657187),(1615,129206710624419),(1620,2916357),(1633,120960709206164),(1636,195720251088969),(1638,53881573244978),(1644,1630397080735146082),(1660,990910129817403588),(1664,1441220607819104301),(1666,9445723876418527658136),(1667,14020088490508136546308),(1668,1441220603456757785),(1670,1342104577746755623),(1677,25569280068),(1685,31133455808773400576704534),(1707,66527634800690),(1709,963877533245440151),(1726,13691756731),(1728,112162736898212),(1745,100616656683156),(1747,14832804012),(1764,959382731724456093),(1774,9408879910273146044591),(1775,959382180894810260),(1782,563012083210739753),(1783,127006345191593),(1798,1612347497383321641),(1822,109416420715174638480080938),(1827,846779546229661850),(1841,14021056788617881100317),(1845,15503868067),(1846,846777896962203817),(1851,106663500767381),(1866,120960574963865),(1871,1085496715363328169),(1874,102816686645417),(1890,12618716960784082681881),(1897,103366375350441),(1899,195719647174733),(1902,2449701),(1906,563012082740985903),(1929,140200014897321),(1932,8892402629447102455981),(1936,1603421121025835208),(1945,1044962121035882659),(1950,1612350795918270511),(1951,202317723713581),(1958,940945655644488522878473805828),(1959,202324166189097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476097 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20e00282c30141 0x2ea042c0170175 0x21404fc00b0702 0x2ea042c00b000a) (w 0xdc09240a38016 0x1e40c68182819f 0x213c0bc82b70572 0x6e42df8f3d0396)) (q (w 0x2194511819b02fe 0x214363885d15b6 0x2c0ba84af005e 0x16440514079813e) (w 0x81414c80b08147 0x5fc0dc81ad0492 0xa04541808a8163 0x16c405886210256))) (q (q (w 0x20c0c1856302d6 0x1e4257817d0176 0x6e404f80a302ea 0x29dc55a819b02fe) (w 0x2b6c432884910be 0x2c04286c710ba 0xa7c6294079805e 0xa9c0dc8005064e)) (q (w 0x20e005802f02fe 0x22e42c841f08b2 0x7241b782b90069 0x290404588c31592) (w 0x288c0cd81b903c6 0x11e4051817513fa 0x21944248b9f047e 0x179403c815702fe)))) (q (q (q (w 0x217c55a885d10d2 0x2c042802f0d8e 0x17040a8884e806b 0xdb41b781230432) (w 0x1164089408b8702 0x22140e385250436 0x55454a82c3099e 0xd40458c53068a)) (q (w 0x2ec0028381095e 0xa9c55a80a302ea 0x212411f8b9f08f2 0x217442f87b310ca) (w 0x21a42f281b90336 0x1e40ab80850d8e 0x27e017800b02fe 0x20c31081cd0515))) (q (q (w 0x60c2b1816b0162 0x12bc01a808b013e 0x28c0ba80bb0702 0x55c11f8b9f08f2) (w 0x2a5456d85e500f2 0x2ad453b87b31092 0x217c432885d10d2 0xbc0bf81b90d8e)) (q (w 0x2e00580850336 0xbf2017c06f0009 0x175c23583090e0a 0xc440568b990666) (w 0x53a01ac4bb0586 0x1e6002806f8586 0x20e2ce83bb19f1 0x70400081b10f6d))))) (q (q (q (q (w 0x178409f8ed707be 0x2a2c373815d156a 0x217c1e884ec8003 0x21658586c70aa2) (w 0x18da04fcba90a1e 0x16f426680a38a9a 0x12f40008e47048a 0x1427c820d0586)) (q (w 0x654586e7068a 0x83400085590105 0x2ad456784bb099e 0x217c54586e702ba) (w 0xd458585510d8e 0x164425d809f000a 0xf54221849e8003 0x3742e98a1700ea))) (q (q (w 0x369c5f7834505ca 0x1474f82c30622 0x12bc3be8136806b 0x26d44b8818f0b7e) (w 0x272c56786e7069e 0x15642ad8ab51516 0xd43638b0b10be 0xd6000820d005e)) (q (w 0x239464e814501bd 0x27e00282c3041e 0x110c1dc8c190809 0x3742e9807507aa) (w 0x3b4c172846b05aa 0xb0c18881f1015a 0x25c4ec40ad800a 0x1df43c280ad12e2)))) (q (q (q (w 0x15641a7818f02c6 0x2ad4567809f095e 0x15440ae885f068a 0x26d458586c717de) (w 0xd6000820d006a 0x213c08484af1369 0x4fc2f083df0362 0x2b3c373815d1dae)) (q (w 0x217c42e8ab51516 0x2ea426786c71616 0xd6000820d006a 0x24d44d780e71355) (w 0x213c04284af0026 0x61c0d581b10292 0x2c2f0813f07be 0x2c2c2ad855913fa))) (q (q (w 0x1c6c0c540138702 0x4c2df8c3912ce 0x2b6c4328a231516 0x2c2c2ad855910ba) (w 0x217c55a8acf0702 0x14032806f0d8e 0x4e01a8001041a 0x213c257853b1c79)) (q (w 0x4fc1ef81b1035e 0x1be2ad85590bc2 0x217455a8a8b1066 0x2ea43638b0b10be) (w 0xe04000820d0026 0x15543724001806a 0x1b1c42f8a8b0ad6 0xd60008013934e)))))) (q (q (q (q (q (w 0x29941bb81f51799 0x3b1400283110196 0x269c2538b0b0aaa 0x217456d8943136a) (w 0x400580350d8a 0x1cdc04089e4806b 0x8944b0408188fe 0x6c442780e700ce)) (q (w 0x4fc1a2818707be 0x2a2c51189fd0dce 0x219442e855b156a 0x464585873710be) (w 0x268461e899d0d96 0x2c002889f1266 0xd40328381041a 0xd41c081390002))) (q (q (w 0x27e03786e4810b 0x8da056c03b0069 0x25841a781930f36 0x227c4d0899d133e) (w 0x15542ac88331446 0x2c2c0ae885f10ca 0x1140568bef0d8e 0x401a8381010a)) (q (w 0x22000c005064e 0x6a401580750482 0x35f472384bc8013 0x12ec16180410062) (w 0x30c4728196806b 0x12ec00282c3193e 0x1684170863c810b 0x242ec8353048e)))) (q (q (q (w 0x2c2c2a88cc309da 0xb4450b8085040e 0xb0c25d80350a1e 0xea2004c0050002) (w 0xc46be833f11f2 0xc6161820f0082 0x9a4334866b0915 0xd629184a10056)) (q (w 0x250c4da81dd132d 0x16ea020c00b12b6 0x35f40b081150d3e 0xd4123863b142e) (w 0x10429184a10056 0x2bb454a804d0aa2 0x272c56d88651446 0x1a2c00586c710ba))) (q (q (w 0x1400480010062 0x18ec190402b9616 0x15440208035015b 0x272c01583251616) (w 0x288c56d80090062 0x219442e8a9515da 0x2c000804d0d8e 0x4c004c68b000a)) (q (w 0xd604880048057 0x217c04a8ab50bc1 0xf341e280c9018e 0xc0459a86cf0b7e) (w 0x272c4a189b50aaa 0x2c00089a712b6 0x26004802b006a 0x16fc37381091615))))) (q (q (q (q (w 0x2b3c54584cf1396 0xae362885f156a 0x216408082dd173d 0x398c4ad89cb13b2) (w 0x2b3c01589a7094e 0x29dc545884915da 0x1b1442f8865156a 0x250c000856b136a)) (q (w 0x9a01ac00b0012 0x15440b382d5016a 0xb4404282071616 0xd400284bb0a1e) (w 0x61a020c0090002 0x2a7408c801b1a12 0x272c4ec82a710b2 0x1044da889712b6))) (q (q (w 0x212456d85e5159e 0x219442e8869156a 0x250c00086c710be 0x4f401a800b0012) (w 0x9fc1144009806a 0x15747068a57030e 0x250c4e9847f136a 0x15ac4d3895b1396)) (q (w 0x2ad45118adb159e 0x217c432885d02ba 0x1b2c5858bef069e 0x24000800b0056) (w 0x2bc55883ce8037 0xb4c09a81430006 0x250c4e981c91c1a 0x1f44062895b1396)))) (q (q (q (w 0x288c0c782e90bbe 0x71c0118ab51066 0x15642ad8345069e 0x2fbc39b885f10ca) (w 0xc9c26786cb1616 0x400580050586 0x4f400d80091752 0x27ec20740038036)) (q (w 0x2ad45d482c30013 0x217c54586e7068a 0x400280450d8e 0x1b200dc00300ca) (w 0x167c0334023864a 0x11400d80530e1e 0xe04000800500ca 0x5241d4401b8006))) (q (q (w 0xb0c207837b17ba 0x2f2c20489508057 0xd3c0c787d11482 0xd1401581c70016) (w 0x2c2c37385590ab6 0x2ad45458a95159e 0x133c362885f10ca 0x1400183810002)) (q (w 0x1d7429640358036 0x63c7a684110452 0x107c5cf8277030e 0x26744a5834f100e) (w 0x156c2aa89a11266 0x2b3c58586e70ab2 0x2a2c4248a23155e 0x217c4328867156a))))))) (q (q (q (q (q (q (w 0x400580350d8e 0xd600d80030702 0x155455a8009011d 0x1b1c585834510be) (w 0xd45d4804517de 0x400282c30036 0xc2000c0030702 0x2001c005005e)) (q (w 0x121c0384009807a 0x3c646d3852305aa 0x279a00dc5d10cca 0x1ca42e888890262) (w 0x110c6c0402f8586 0x9a421a81d70112 0xc9400282c30c5e 0xbc19280ad0016))) (q (q (w 0xc004804d0036 0x17443328f190016 0x7a001c0050002 0x142e886651e32) (w 0xe001813d0002 0x32a4240845d17c9 0x217c5858ab5069e 0xc004c6c517de)) (q (w 0x1394238401b899e 0x1a6406e802700ea 0x9422882e909d6 0x7440f985d5068a) (w 0x2a416a86e70cde 0x2c2c42f85511516 0x148c25086c70936 0x2c00282c301da)))) (q (q (q (w 0x2bec22a401f8c0e 0x181c2878461032e 0x26d40c5806e804b 0x156c2ac834f12e2) (w 0xd1465486e500ae 0x2ad4545883315b6 0x1b1442f885d17de 0x181c00d801f004a)) (q (w 0x7e0018001041a 0xeec0358529081d 0xb0c29180b9090e 0x15440268001000a) (w 0x2a2c37383451616 0x2c00f86c710be 0x13b41dd8be4804b 0x2ad42a884bb0a1e))) (q (q (w 0xc58586c710be 0x2540ac81fc805f 0x1f241df8d570392 0x26d44e98be5095e) (w 0xd3c4ad8943132e 0x6c2ac8025005e 0x2ad454586e702ba 0x7c3638b0b10be)) (q (w 0x20200dc0030016 0x15ac1a789d30b82 0x834046855d02ba 0x2a2c3728bef156a) (w 0xc00d86c510be 0xaa4057813a803f 0x1f241dd81b1057e 0x2f9423f80611aae))))) (q (q (q (q (w 0x1344ad89b513a6 0xc9c00f834f02c6 0x2342ae815d000a 0x32a454586e517de) (w 0x6c362885f156a 0x15ac001800b0002 0x1b1442f8ab51e42 0x1b9422f80030036)) (q (w 0x6c362885f1516 0x142e880988007 0x7c40fb401b8002 0x225c18a401f8622) (w 0x26d44b884af0b62 0x1b9c4ec834f1286 0x27f456d855b0ab2 0x2c2c55a8a8b1092))) (q (q (w 0x1b1c42f886510ba 0xc005820d003e 0x1416180010e52 0xb6c027401f8036) (w 0x7fc2f1807706a6 0x17440058889048e 0x9600282c30e52 0xbe12c828b04ad)) (q (w 0x225c017818b0045 0x2a5456d8bef0b62 0x15642578a8b1092 0x217c432885d0ab6) (w 0x250c4da89d912e2 0x1b1c585895b117a 0x1ca400d801f004a 0x2c00282c30c42)))) (q (q (q (w 0x6e00180010bd2 0x2600d84cf0011 0x156c2ac8ab50105 0x2c2c5f7885f0aa2) (w 0x83400484bb0d8e 0x274c2e0806e803f 0x217455a8a8b1066 0x7c3638b0b10be)) (q (w 0x7e004801b041a 0x34140c2842301c9 0x330c0b384ed05a2 0x6dc58585510a1e) (w 0x12ec00180010016 0x960438cc28047 0x2a74257889701c5 0x250c4da89d313b2))) (q (q (w 0x32a41a7818712b6 0x156455a884915b6 0x217c432885d0ab6 0x2c3638b0b17de) (w 0x7c004801b0006 0x4e00980098046 0x2bcc00785d11019 0x141888def06f2)) (q (w 0x6ec175401b83f2 0x39dc00d86e7068a 0x45c03483791ab6 0xb0c1888abf1bde) (w 0x391a00dc00b000a 0x34c06582450146 0xb0c5f7834517fe 0x4f400280010ba2)))))) (q (q (q (q (q (w 0xd3c18a401f8012 0x27644b8827f0b62 0x15742688943136a 0x21944248ab5011a) (w 0x21741068adb13fa 0x1b940ae80130036 0x2a2c001801f0dce 0x400486c510be)) (q (w 0x155401c40038016 0x7c3728003013e 0x2ad442e820d0026 0x1b1442f88331516) (w 0xb0c06f40038012 0x8041bb830e8027 0xb0c00980690196 0x842b580050016))) (q (q (w 0x1b9c1a28003000a 0x1b1442f8a8b003e 0x117c00580010012 0x1b1442f8a8b0dca) (w 0x2601d80038012 0x334009c37f0029 0x19dc44482a3169e 0xe0416185d100b2)) (q (w 0x24ec5bd89688037 0x2ad403785c118f2 0x2b6c42f88331516 0x941c086c710ba) (w 0x1140058b0b0aa2 0x400180090036 0x52200fc0050586 0x1b0406e833d0026)))) (q (q (q (w 0x105417288f90376 0x7c1068325081e 0x2c1618bef068a 0x2400d80450702) (w 0x4e00280030002 0x2664099809712c1 0x14106859100ce 0x61c3c18163068a)) (q (w 0x4641a7818f0efa 0x2fbc1a8889f0702 0x198c01f8f4c803f 0x252c5cf8a9d08f2) (w 0x2a540c3883b003e 0xd3c08c8a8b1092 0x217c4328bef06a2 0x1b1444f89331342))) (q (q (w 0xe042f486210272 0x2c00080130006 0x6bc08640018012 0x20cc60681cf01f6) (w 0x267c3a789610072 0x32a42aa800d0efe 0x1b1c42f8a8b156a 0x2fbc0228b0b069e)) (q (w 0x4c00180050702 0x1d94008401f8002 0xd3c164801f054e 0x24cc4d0899f12c2) (w 0x17942aa85591952 0x57455a8a8b1092 0x217c43288691616 0x402286c717de))))) (q (q (q (q (w 0xc1c080130012 0x2ec000c00b000a 0x2600288790007 0x3cf415b82b9019d) (w 0x12bc44b819b13ca 0x6e42c8817500f2 0x217456d88651446 0x5fc00581890d8e)) (q (w 0x2ec1c0817d0b7e 0x73a008c0010012 0x66c0f28d0d1dba 0x3cfc5078a351482) (w 0x440d6829b008a 0x2ad40028327041a 0x288c424885f1066 0x5f40bf86c710ca))) (q (q (w 0x4600080090176 0x2d3c2d685b30369 0x2394572837b0ca2 0x148c21840138586) (w 0x315c1f082a1091e 0x2194511884904c6 0x55c0be817f0d8e 0x79c005804d0002)) (q (w 0x49200fc0090022 0x8640cd802d07d6 0x279400f865b0026 0x5d4257889714b2) (w 0x2b6c0dc80050b22 0x2c0c486c710ba 0xe040be85bf02fe 0x4e00080090176)))) (q (q (q (w 0x4400980450475 0x4002817d0176 0x2dec0ba40118012 0x6c022819b0b22) (w 0x2b6c00880030702 0x1400486c710ba 0x46000800b0312 0x4e0cf83350735)) (q (w 0x2c0c4853f0235 0x862c88002803f 0x17a011c4a90301 0x29645ca83ad0cb6) (w 0x6e4010801f02ea 0x21944248a77156a 0xe04011885d15b6 0x60c362885f02fa))) (q (q (w 0x240bf800b0312 0x7e00080110006 0x1d940a082a505bd 0x5d42bb819b06de) (w 0x6e4193807f0a7e 0x6241c08023000a 0x231409140218016 0x21240dc834d0d22)) (q (w 0x18842f4802310ca 0x29dc108801f0042 0x21a42f2838110be 0x624362885d15b6) (w 0xc004817f0016 0x8600080110306 0x17440108473023d 0xc00282c30cee)))))))) (q (q (q (q (q (q (q (w 0x195424a401f803e 0x1fb412a86910d2e 0x6c42db82b901a2 0x8146648d570336) (w 0x7c0d680450492 0x6e400283270046 0x2174004817f0952 0x21944248833156a)) (q (w 0x1b1442f8a770422 0x440c1800b0312 0x600183810002 0x41d740038332) (w 0x13cc0b984e0800b 0x149c74a8ddf058a 0x2606d822b0142 0x2e0018d1b150d))) (q (q (w 0x3362008c0010039 0x1644008401f906e 0x1bac2a88e948043 0x56c437822b0696) (w 0x162c43c844d024e 0xa4403283930b8e 0xe0401082f1095e 0x8e00080030022)) (q (w 0xab2012c58b0021 0x8c16380eb071e 0xe0401082f1095e 0xa4403283930b8e) (w 0x40088025071a 0x2d1415e80468047 0x96c3ce811d1662 0x21dc437881d0e96)))) (q (q (q (w 0x171c1a586eb10ea 0xc0028555095e 0xc63728002805f 0x166401b836f05f5) (w 0x17c415c82b7078a 0x1d2c598865f148e 0x21d440e87a91052 0x1141c681e30062)) (q (w 0x171c1db802f02b6 0x155425782910726 0x4002838105ce 0x15540fd82330006) (w 0xa44032802305ce 0x441c0802105e2 0x2da011c0030002 0xacc16285510a36))) (q (q (w 0x240508e95085e 0x8c303822b0136 0x12ca017c0010006 0x1ed443a81bd077e) (w 0x84c3a58ccd039a 0xbc412e84af03b6 0xd9c01783b70b22 0x162c17a838d013a)) (q (w 0x8c0ad834b01e2 0x44032842f0702 0x21e40008003000a 0x164417840238022) (w 0x2741b38385005f 0x8c163887902b6 0x44032842f0702 0x8e0008025071a))))) (q (q (q (q (w 0x10bc0ad809d0495 0xd600080030063 0xde00083810039 0x4403288790061) (w 0xb9c01b84a9004a 0x8e00180010046 0x9601180010685 0x11cc023805b0155)) (q (w 0xaec424879d0bca 0x21ec00783cd057a 0x2c1ba887710de 0x56c05282e701f2) (w 0x5c050804b0a62 0x102414885bf0582 0xbc42578f130622 0x1400e838100fa))) (q (q (w 0x3e0018001004a 0x20a442488070441 0xaec77280bf073a 0x21d443b887b057a) (w 0x32241a2815b0112 0x39b47528da30dca 0xb5401381d50aa2 0xb0429181f105a2)) (q (w 0x12bc18882910b7e 0x45c163838105e2 0x9400e807d001e 0x882018c0030002) (w 0x14fc52b81b1018e 0x200c13b8a4114f6 0x21dc1e2881d0fee 0x15943728b0f10ea)))) (q (q (q (w 0xb1c01882e70aaa 0x1f417884af001e 0x741c082910b7e 0x3e00180250002) (w 0xeec4248f4f0865 0x11c173403190ee 0x2e7c0e384590b72 0x21243ce8a4110b2)) (q (w 0x21bc15e82bb103a 0x2c1ba887510ee 0x16fc00b815b150e 0x12bc00783b70522) (w 0x741c0802105e2 0xc01280050002 0x2a1c018800a8073 0xb52018c003004a))) (q (q (w 0x1b941a2855117ba 0x1f3a01dc0030dce 0x201c5cf8d0908b2 0x20a442485e50bbe) (w 0x21d443b887b103a 0x56c022837b0076 0x7426785230062 0x79c20482910b7e)) (q (w 0xe4163804d054e 0x94001800f076e 0x482018c0230002 0x1794009853f14ae) (w 0x20743fb880304ee 0x69c43a887710f6 0xc417385550dca 0xbc42578039058e)))))) (q (q (q (q (q (w 0x3c1db82a70042 0x9400e83810522 0x3e0008003000a 0x2a2c1bd8a8702b5) (w 0x2b2407088270612 0xbc425783e91a56 0x12415881d90b22 0xa442df82c10142)) (q (w 0x3c14782f50702 0x400e8f130622 0xb5a009c0230006 0x400182e7085a) (w 0x5c11c831e8063 0x2fc11040178702 0x3b941df8659057a 0x2c6f6837510f6))) (q (q (w 0x7242578a870696 0x16fc153804301ae 0xc01280010522 0x41c401827a8073) (w 0x2f3c28688750cb2 0xac1a28ee50dce 0x35c0e3803902b6 0xe4c00b82c70086)) (q (w 0xa9c01082f10166 0xbd40188013076e 0x742df8381001e 0x9400082ed0522) (w 0x6bc143400f8006 0x1ec452088070656 0x3b9440e88291092 0xdd443a887710de)))) (q (q (q (w 0x2a1c1a583670ee2 0xe34148815b013a 0x1400e8381001e 0x4e0008003004a) (w 0x9c0ea83550751 0xae29182c305a2 0xdfc15180150199 0x1aec1c08b4f04d2)) (q (w 0xea01cc0230292 0x17b42d288271516 0x76401c86510cfa 0xac0a481d106a6) (w 0x4c14885bf003a 0x1dfc606402b8002 0xbbc680800d1032 0x34ac3e18875024a))) (q (q (w 0xbd41f483ed102e 0x2416380eb0056 0x16fc007838d041a 0x8417884af0522) (w 0xc002801d0702 0x852015c001004a 0xb1a01dc5e11586 0x9c74a82f5185a)) (q (w 0x35f41aa83570af2 0xe401d81c7081e 0xa9c53e81e30ca2 0x84178802b076e) (w 0x16fc00e800f071a 0x400982c30522 0x7c43b402b804a 0x1a3c14e8d0704e2))))) (q (q (q (q (w 0x209c42288070052 0xe4c329815f0b7e 0x4c1aa82910056 0x40128003000a) (w 0x343bf401f8046 0x2ad454587b7181a 0x754013824f003e 0xbc425785bf05a2)) (q (w 0x148c204801d0702 0x194c53e83b70042 0xe34148802b0726 0x40018005001e) (w 0x2914464400d804a 0x17841098819005a 0x15641a7818f07be 0x16fc37286e70ab6))) (q (q (w 0xac1c9865314fa 0x12bc007838d0522 0x741c0802105e2 0x940008003000a) (w 0x76413e80f6803f 0x21d443b80c1106e 0x5240d581d1003e 0x194c53e83b70d76)) (q (w 0xe34148802b0726 0x8c00780130586 0x109200fc0250002 0x84050801f001a) (w 0xe4c3298a7d076e 0x3c1c682910056 0x401280130586 0x12a42a0400d8046)))) (q (q (q (w 0x8da00fc0030aaa 0x7c21e86531e7e 0x1e743cd87e7100e 0x1c4148849106e) (w 0x21d443b886f051a 0xae415b83c5079a 0x15542b28b0f0dca 0x4c193800d05ce)) (q (w 0xa4400e85bf0702 0xc012800f071a 0x17a4003c0050002 0x3e5cd82f4801b) (w 0x21d43d48b47005d 0xe3400482c7150e 0x1c00885d1017a 0x1ca004c0030002))) (q (q (w 0x1744081838d0c1a 0x1c00080110cee 0x1b9443a87a9001e 0x2417384a90aaa) (w 0x4008838102b6 0x4ac00840098006 0x12a42aa800f000e 0xe04004801b05ce)) (q (w 0xc00080070022 0x377440f40098046 0x3e00382c10626 0xb1c171814b0245) (w 0x243423c838d001e 0x21ec42485e5173e 0x2a1c1a58ded10ee 0x4400483b70c42))))))) (q (q (q (q (q (q (w 0x4012800d02b6 0x4417b800f8006 0xa8c00a4013800e 0x14dc1018631067e) (w 0xdf433b83810ba2 0xdec286834506fe 0xedc0098365001e 0x401180110012)) (q (w 0x560018025000e 0x190444583f70411 0x3c00985a5002a 0x8c00485d10022) (w 0x41c94009800e 0x166c207400f8012 0x24c1fb8b230c02 0x175410b81770486))) (q (q (w 0xb0c02282d50592 0x15442ad8345069e 0x2a1c37286e702b6 0x1c32b86550ca2) (w 0xc01b800f0022 0x940008009000a 0x342422c81868027 0x1ec1538b9f0452)) (q (w 0xc6416383b7017e 0x19540ad80350b72 0x212417884af0cae 0x2cc443d85e510ee) (w 0x21d440e87c9038e 0xc00280210026 0x401b800f004a 0x560048011000e)))) (q (q (q (w 0xcc0688ed71015 0xdc59884af085e 0x9400780050006 0x36200dc0090002) (w 0xb1a00ec88506aa 0x5341a8801d0282 0x4012800500ba 0x18342e4401d8006)) (q (w 0x7346d383b705aa 0xae400e801b049e 0xc9c022838d0116 0xacc0e381b1002a) (w 0x20dc3ce85e50f92 0x21bc43d881d0e96 0x12bc009887510ee 0x1944217802105e2))) (q (q (w 0x4400080070caa 0x3c0048005001a 0x29a009c025006e 0x10bc59883bf005a) (w 0x1401b82f105ea 0x560048001001e 0x213c28283e30059 0x3cc00a881915b6)) (q (w 0x58c0c7838d042e 0x156c2ac834f008a 0x2a1c37286e702b6 0xbd432b8655085e) (w 0x4c01082f1095e 0x440008037000a 0x9400780030012 0x16e413d8220802b))))) (q (q (q (q (w 0x19540ad8035057a 0xdc17884af0cae 0x9400780090002 0xe342cc84fe8037) (w 0x6c41df801b008a 0x1d2c3e48b31038e 0x5443a881d1006 0xbd401082f1095e)) (q (w 0x195c32a842f0026 0x240088001006e 0xeda009c025001e 0xaf418c8047039a) (w 0x40d8815b013a 0x440038005006e 0x16641d2801e802b 0x54022838d0572))) (q (q (w 0x15940d8802105e2 0x200c25486570caa 0x332417a886f0f3a 0x21d440e87c9168a) (w 0x155458783c50dca 0x3400982e7085e 0x440008037000a 0x3c01280030012)) (q (w 0xedc18c8034801b 0x12bc006815b1bda 0x1c004802105e2 0x9400180010022) (w 0x3445984013806e 0x2f3c40e8833069e 0x2a741538847108a 0xae415b8327001a)))) (q (q (q (w 0x15642ad8045071a 0xc012800f000a 0x440048001006e 0x10746e48074802b) (w 0x1441558227068a 0x17f42758451045e 0x7cc0e88f33038a 0x39ac00a83b70c1a)) (q (w 0x154416a80190baa 0x4c161800d02be 0xdc01180090002 0x3cfc02a4019800e) (w 0x2074424879d153a 0x1b9443a887710de 0x3421782b70032 0x1141c684cf0812))) (q (q (w 0x9400280370026 0x4400080090006 0x6bc54e83de8033 0x211c2ad85590037) (w 0x1d2c644821304a6 0x34217801900c6 0x9401082f1095e 0x401b8003001e)) (q (w 0x16dc3cc40198012 0xc9c0228275071a 0x1a4451a81af0026 0x207442488370f92) (w 0x2c3c43a887710de 0x6417385550dca 0xbc4257800d085e 0x4400080050042)))))) (q (q (q (q (w 0xc00780250012 0xd940e14005806e 0x8d441b87b1017e 0x21ec1df8def0462) (w 0xedc155887710de 0xd2c543800b058e 0xbc400680171bda 0x10bc018802105ea)) (q (w 0xdc004815b000a 0xc003800f0002 0x12bc01a8011004a 0x401b802105e2) (w 0x16a401b40078012 0x4fc1ef87c88017 0xb1c005881910de 0xadc00a83b70142))) (q (q (w 0x10bc018802105e2 0x1141c682c3000a 0xc2ac855b000e 0x2401b8001001e) (w 0x211c00d40078022 0x18c3a5821304a6 0x10bc2ad8559000e 0x8417884af001a)) (q (w 0xdc001800f004a 0x13f2003c0090002 0x2c3c43a840b1006 0xbd400386e51626) (w 0x8417884af000a 0x9401b842f001a 0x480010006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h54 h58 h59 h61 h63 h64 h90 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476097 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,Z942,Z1794,(R Z2646 u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3897,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u111 (R u71 Z1993 71) 111),Z2849⟩,⟨⟨Z519,Z3988,Z519,Z519⟩,Z1359,(R (R Z2194 u44 44) u59 59),(R u111 Z3257 111)⟩,⟨⟨(R u7 Z700 7),Z4087,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1578,(R u112 Z2371 112),Z3498⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3782,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z986,Z1833,Z2700⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3918,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1172 32),(R u112 Z2054 112),Z2899⟩,⟨⟨Z569,Z4010,Z569,Z569⟩,(R u90 Z1417 90),Z2259,Z3320⟩,⟨⟨(R Z761 u48 48),Z4119,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u1 Z1647 1),(R u111 Z2424 111),Z3547⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,Z1039,Z1883,Z2788⟩,⟨⟨(R u65 Z412 65),Z3940,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 (R u90 Z1246 90) 121),(R u121 Z2100 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z618,Z4030,Z618,Z618⟩,(R Z1479 u125 125),(R (R Z2297 u47 47) u61 61),Z3372⟩,⟨⟨(R u65 Z832 65),(R Z4139 u63 63),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1698,(R u57 (R u50 Z2493 50) 57),Z3615⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3860,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R u70 Z1938 70),(R Z2831 u63 63)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R u90 Z1312 90),Z2147,(R Z3103 u123 123)⟩,⟨⟨(R u70 Z661 70),Z4066,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1526 90),(R Z2351 u48 48),Z3433⟩,⟨Z905,Z1746,(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,Z949,Z1799,Z2681⟩,⟨⟨(R u71 Z308 71),Z3902,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u111 (R u71 Z2002 71) 111),Z2857⟩,⟨⟨Z526,Z3994,Z526,Z526⟩,(R Z1371 u123 123),(R u111 Z2209 111),(R u112 Z3293 112)⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1583 u96 96),(R u112 (R u111 Z2410 111) 112),Z3506⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,Z1846,Z2727⟩,⟨⟨Z368,Z3922,Z368,Z368⟩,Z1186,(R u57 Z2070 57),Z2907⟩,⟨⟨Z578,(R Z4014 u63 63),Z578,Z578⟩,Z1439,Z2263,Z3326⟩,⟨⟨(R Z786 u96 96),Z4123,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u65 Z1673 65),(R u112 (R u111 Z2462 111) 112),Z3575⟩⟩,⟨⟨⟨Z164,Z3829,Z164,Z164⟩,(R Z1051 u69 69),Z1895,(R Z2801 u114 114)⟩,⟨⟨Z434,Z3946,Z434,Z434⟩,(R u121 Z1255 121),(R u121 Z2107 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4036,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1484 32),(R u111 Z2313 111),Z3378⟩,⟨⟨(R u50 Z849 50),Z4156,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u50 Z1705 50),(R u57 Z2502 57),Z3619⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3864,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2835⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,(R (R u90 Z1320 90) u122 122),Z2158,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4072,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1536 32),(R u112 Z2357 112),Z3439⟩,⟨Z919,Z1754,Z2594,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,Z1812,Z2691⟩,⟨⟨(R u71 Z312 71),Z3906,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z2017,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z538,Z3998,Z538,Z538⟩,(R u90 Z1403 90),Z2251,Z3301⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z4109,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,(R u32 Z1595 32),(R u112 (R u111 Z2414 111) 112),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1013,Z1850,(R Z2748 u125 125)⟩,⟨⟨Z391,Z3930,Z391,Z391⟩,(R Z1213 u96 96),(R u57 Z2078 57),Z2911⟩,⟨⟨Z590,Z4020,Z590,Z590⟩,(R Z1453 u61 61),(R u112 Z2267 112),Z3333⟩,⟨⟨(R u1 Z800 1),Z4129,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1681 65),(R u112 (R u111 Z2466 111) 112),Z3589⟩⟩,⟨⟨⟨Z190,Z3835,Z190,Z190⟩,(R u6 Z1060 6),(R Z1904 u69 69),Z2806⟩,⟨⟨Z451,Z3952,Z451,Z451⟩,(R u121 Z1261 121),Z2122,Z3095⟩,⟨⟨(R u6 Z642 6),Z4042,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1497 32),Z2329,Z3385⟩,⟨⟨(R u90 Z873 90),Z4160,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1720,(R u121 Z2525 121),Z3635⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1952,Z2839⟩,⟨⟨Z490,(R Z3978 u63 63),Z490,Z490⟩,Z1336,(R Z2166 u122 122),Z3200⟩,⟨⟨(R u70 Z677 70),(R Z4076 u63 63),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1545,Z2361,Z3467⟩,⟨Z926,Z1769,(R (R Z2618 u52 52) u59 59),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1825 u44 44) u52 52),(R Z2695 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),Z2043,Z2887⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4006,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1410,(R u112 Z2255 112),(R Z3312 u96 96)⟩,⟨⟨Z739,Z4113,Z739,Z739⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u111 Z2419 111),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1869,Z2781⟩,⟨⟨(R u65 Z403 65),Z3935,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1232 57),Z2086,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z609,Z4026,Z609,Z609⟩,Z1466,Z2276,Z3341⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1687,(R u112 Z2477 112),Z3602⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3841,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1074 6),(R u6 Z1918 6),Z2812⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,(R u90 Z1301 90),(R (R Z2140 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4046,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1514 90),Z2337,Z3412⟩,⟨⟨Z898,(R Z4164 u63 63),Z898,Z898⟩,(R Z1742 u114 114),(R u121 Z2532 121),Z3651⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3878,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u7 Z1968 7),Z2844⟩,⟨⟨Z506,Z3982,Z506,Z506⟩,(R (R Z1346 u28 28) u59 59),Z2170,(R Z3208 u125 125)⟩,⟨⟨(R u7 Z688 7),Z4081,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1572,(R u112 Z2366 112),Z3488⟩,⟨Z933,Z1780,(R Z2641 u123 123),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,Z945,Z1795,Z2678⟩,⟨⟨(R u71 Z301 71),Z3898,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z2850⟩,⟨⟨Z521,Z3991,Z521,Z521⟩,Z1360,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4088,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1579,Z2372,Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3783,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z992,Z1837,(R (R Z2721 u54 54) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3919,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1174 32),Z2060,Z2900⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,Z1421,(R u112 Z2260 112),Z3321⟩,⟨⟨(R u112 Z769 112),Z4120,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u1 Z1650 1),(R u111 Z2425 111),Z3553⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,Z1041,Z1884,Z2793⟩,⟨⟨Z417,Z3941,Z417,Z417⟩,(R u121 (R u90 Z1249 90) 121),(R u121 Z2102 121),Z3052⟩,⟨⟨Z622,(R Z4031 u63 63),Z622,Z622⟩,(R Z1480 u125 125),(R (R Z2299 u47 47) u61 61),Z3373⟩,⟨⟨(R u65 Z834 65),Z4153,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u50 Z1699 50),(R u57 (R u50 Z2496 50) 57),Z3616⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3861,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R u70 Z1940 70),(R Z2832 u63 63)⟩,⟨⟨Z477,Z3969,Z477,Z477⟩,(R (R u90 Z1317 90) u122 122),Z2150,Z3158⟩,⟨⟨(R u70 Z664 70),Z4067,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1531 u96 96),(R Z2353 u48 48),Z3434⟩,⟨Z907,Z1748,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,Z1800,Z2682⟩,⟨⟨(R u71 Z309 71),Z3903,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u71 Z2003 71),Z2859⟩,⟨⟨Z527,Z3995,Z527,Z527⟩,(R Z1372 u123 123),(R u111 Z2214 111),Z3295⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z4104,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,(R Z1584 u96 96),(R u112 (R u111 Z2411 111) 112),Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3789,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,Z1847,Z2730⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R u57 Z2072 57),Z2908⟩,⟨⟨Z579,Z4015,Z579,Z579⟩,(R Z1450 u61 61),Z2264,Z3327⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,(R u65 Z1675 65),(R u112 (R u111 Z2463 111) 112),Z3577⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,(R Z1053 u69 69),(R Z1900 u69 69),(R Z2802 u114 114)⟩,⟨⟨(R Z442 u26 26),Z3949,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u121 Z1257 121),(R u121 Z2109 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z630 u69 69),Z4037,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1485 32),(R u111 Z2315 111),Z3380⟩,⟨⟨(R u50 Z852 50),(R Z4157 u63 63),(R u50 Z852 50),(R u50 Z852 50)⟩,(R u50 Z1707 50),(R u57 Z2503 57),Z3620⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3866,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u70 Z1949 70),Z2836⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,(R (R u90 Z1321 90) u122 122),Z2161,(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨(R u70 Z673 70),Z4073,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1537 32),(R u112 Z2358 112),Z3443⟩,⟨Z921,Z1760,(R (R Z2615 u52 52) u59 59),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,Z963,(R (R Z1820 u44 44) u52 52),Z2692⟩,⟨⟨(R u71 Z313 71),Z3909,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),Z2023,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4003,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u90 Z1404 90),Z2252,(R u112 Z3302 112)⟩,⟨⟨(R u71 Z729 71),Z4110,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R Z1608 u28 28) 32),(R u112 (R u111 Z2415 111) 112),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,Z1851,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3932,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,Z1457,(R u112 Z2268 112),Z3335⟩,⟨⟨(R u1 Z804 1),Z4130,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1682 65),(R u112 (R u111 Z2467 111) 112),Z3591⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3837,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),Z1905,Z2807⟩,⟨⟨Z454,Z3956,Z454,Z454⟩,(R u90 Z1296 90),Z2126,Z3096⟩,⟨⟨(R u6 Z644 6),Z4043,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1506 u26 26),Z2334,Z3388⟩,⟨⟨(R u90 Z876 90),(R Z4161 u63 63),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1721,(R u121 Z2528 121),Z3639⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1958,Z2840⟩,⟨⟨Z493,Z3979,Z493,Z493⟩,Z1339,(R Z2167 u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4078,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1546,Z2362,Z3469⟩,⟨Z928,Z1775,(R (R Z2619 u52 52) u59 59),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z977 u28 28) u52 52),Z1828,(R Z2696 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3915,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u112 Z2045 112),Z2890⟩,⟨⟨Z556,Z4007,Z556,Z556⟩,Z1411,(R u112 Z2256 112),Z3317⟩,⟨⟨(R u32 Z742 32),Z4114,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u111 Z2420 111),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3820,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R Z1874 u5 5),Z2782⟩,⟨⟨(R u65 Z405 65),Z3936,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨Z610,Z4027,Z610,Z610⟩,Z1468,Z2281,Z3351⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1693,(R u112 Z2487 112),Z3611⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3854,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1079 u54 54),(R u6 Z1920 6),Z2813⟩,⟨⟨(R u90 Z463 90),Z3961,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1306 90),(R (R Z2141 u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),(R Z4047 u63 63),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1516,Z2339,Z3413⟩,⟨⟨Z900,Z4165,Z900,Z900⟩,(R Z1743 u114 114),(R Z2537 u114 114),Z3652⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3879,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u7 Z1971 7),Z2845⟩,⟨⟨Z510,Z3985,Z510,Z510⟩,(R (R Z1347 u28 28) u59 59),Z2185,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4084,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1573,(R u112 Z2367 112),Z3489⟩,⟨Z935,Z1784,(R Z2642 u123 123),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,Z947,Z1797,Z2679⟩,⟨⟨(R u71 Z302 71),Z3900,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R u111 (R u71 Z1999 71) 111),Z2855⟩,⟨⟨Z522,Z3992,Z522,Z522⟩,Z1365,(R (R Z2196 u47 47) u59 59),Z3291⟩,⟨⟨(R Z709 u47 47),(R Z4089 u63 63),(R Z709 u47 47),(R Z709 u47 47)⟩,(R Z1581 u96 96),Z2374,Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,Z1839,(R (R Z2722 u54 54) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3920,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1178 32),Z2064,Z2905⟩,⟨⟨Z575,Z4012,Z575,Z575⟩,(R Z1426 u96 96),(R u112 Z2261 112),Z3323⟩,⟨⟨(R u112 Z772 112),Z4121,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u1 Z1653 1),(R u111 Z2427 111),Z3572⟩⟩,⟨⟨⟨Z162,Z3827,Z162,Z162⟩,Z1045,Z1886,Z2794⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,(R u121 (R u90 Z1251 90) 121),(R u121 Z2104 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z625,Z4033,Z625,Z625⟩,Z1481,(R (R Z2302 u47 47) u61 61),Z3375⟩,⟨⟨Z840,Z4154,Z840,Z840⟩,(R u50 Z1701 50),(R u57 (R u50 Z2497 50) 57),Z3617⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3862,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2833⟩,⟨⟨Z478,Z3970,Z478,Z478⟩,(R (R u90 Z1318 90) u122 122),Z2152,(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4068,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,(R Z2355 u48 48),Z3436⟩,⟨Z913,Z1749,(R (R (R u50 Z2566 50) u54 54) u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,Z951,Z1803,Z2683⟩,⟨⟨(R u71 Z310 71),Z3904,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R u111 (R u71 Z2004 71) 111),Z2869⟩,⟨⟨Z528,Z3996,Z528,Z528⟩,(R Z1373 u123 123),(R Z2220 u123 123),(R u112 Z3296 112)⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1585 u96 96),(R u112 (R u111 Z2412 111) 112),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3791,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,Z1848,Z2736⟩,⟨⟨(R u1 Z376 1),Z3928,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1202,(R u57 Z2074 57),Z2909⟩,⟨⟨Z580,Z4017,Z580,Z580⟩,(R Z1451 u61 61),Z2265,Z3328⟩,⟨⟨(R u1 Z795 1),Z4127,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1676 65),(R u112 (R u111 Z2464 111) 112),Z3578⟩⟩,⟨⟨⟨Z188,Z3831,Z188,Z188⟩,(R Z1054 u69 69),(R Z1901 u69 69),(R Z2804 u114 114)⟩,⟨⟨(R Z446 u26 26),Z3950,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u121 Z1258 121),Z2112,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z633,Z4038,Z633,Z633⟩,Z1490,(R u111 Z2317 111),Z3382⟩,⟨⟨(R u50 Z858 50),Z4158,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u50 Z1710 50),(R u57 Z2505 57),Z3632⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3868,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),(R u70 Z1950 70),Z2837⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,Z1322,(R Z2164 u122 122),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4074,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1539 32),(R u112 Z2359 112),Z3445⟩,⟨Z924,Z1763,(R (R Z2616 u52 52) u59 59),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z973 u28 28) u52 52),(R (R Z1823 u44 44) u52 52),Z2693⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R Z2033 u48 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4004,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u90 Z1405 90),Z2253,(R u112 Z3304 112)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z4111,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 (R u111 Z2416 111) 112),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1860,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3933,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,Z1459,Z2269,Z3337⟩,⟨⟨(R u1 Z806 1),(R Z4131 u63 63),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1684 65),(R u112 (R u111 Z2469 111) 112),Z3593⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3839,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u6 Z1912 6),Z2809⟩,⟨⟨(R u90 Z457 90),Z3958,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u90 Z1297 90),Z2135,Z3097⟩,⟨⟨(R u6 Z647 6),Z4044,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1512 90),Z2335,Z3390⟩,⟨⟨(R u90 Z882 90),Z4162,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1724,(R u121 Z2529 121),Z3642⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3876,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u7 Z1962 7),Z2841⟩,⟨⟨Z501,Z3980,Z501,Z501⟩,(R (R Z1344 u28 28) u59 59),(R Z2168 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,(R Z1560 u63 63),Z2363,Z3470⟩,⟨Z929,Z1777,Z2623,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z981,Z1829,(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3916,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u112 Z2048 112),Z2891⟩,⟨⟨Z561,Z4008,Z561,Z561⟩,(R u90 Z1415 90),Z2257,Z3318⟩,⟨⟨(R u32 Z745 32),Z4117,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1640,(R u111 Z2421 111),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R Z1875 u5 5),Z2783⟩,⟨⟨(R u65 Z409 65),(R Z3937 u63 63),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1235 57),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,(R Z1476 u125 125),Z2283,Z3352⟩,⟨⟨(R u65 Z828 65),Z4137,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1695,Z2488,Z3613⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3858,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),(R u6 Z1923 6),Z2818⟩,⟨⟨(R u90 Z466 90),Z3962,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u90 Z1307 90),(R Z2142 u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4063,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1517,Z2346,Z3415⟩,⟨⟨Z902,(R Z4166 u63 63),Z902,Z902⟩,(R Z1744 u114 114),(R u50 Z2551 50),Z3653⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3881,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u7 Z1977 7),Z2846⟩,⟨⟨Z513,Z3986,Z513,Z513⟩,Z1353,(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z694 7),Z4085,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1575,(R u112 Z2368 112),Z3491⟩,⟨Z937,Z1786,(R Z2644 u123 123),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,Z1798,Z2680⟩,⟨⟨(R u71 Z303 71),Z3901,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R u71 Z2000 71),Z2856⟩,⟨⟨Z525,Z3993,Z525,Z525⟩,(R Z1370 u123 123),(R u111 Z2197 111),Z3292⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1582 u96 96),(R u112 (R u111 Z2409 111) 112),Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3786,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,Z1841,(R (R Z2725 u54 54) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3921,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1181 32),(R u57 Z2067 57),Z2906⟩,⟨⟨Z577,(R Z4013 u63 63),Z577,Z577⟩,Z1428,(R u112 Z2262 112),Z3325⟩,⟨⟨(R u112 Z778 112),(R Z4122 u63 63),(R u112 Z778 112),(R u112 Z778 112)⟩,(R u65 Z1670 65),(R u111 Z2434 111),Z3574⟩⟩,⟨⟨⟨Z163,Z3828,Z163,Z163⟩,Z1048,Z1892,(R Z2800 u114 114)⟩,⟨⟨Z425,Z3944,Z425,Z425⟩,(R u121 (R u90 Z1252 90) 121),(R u121 Z2106 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1483 32),(R u111 Z2304 111),Z3376⟩,⟨⟨Z845,Z4155,Z845,Z845⟩,Z1704,(R u57 Z2499 57),Z3618⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3863,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2834⟩,⟨⟨Z480,Z3972,Z480,Z480⟩,(R (R u90 Z1319 90) u122 122),Z2156,(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4071,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1535 32),(R u112 Z2356 112),Z3437⟩,⟨Z916,Z1751,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1806,Z2690⟩,⟨⟨(R u71 Z311 71),Z3905,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z2011,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z532,Z3997,Z532,Z532⟩,(R Z1374 u123 123),(R u112 Z2250 112),(R u112 Z3298 112)⟩,⟨⟨(R u71 Z726 71),Z4108,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1589 32),(R u112 (R u111 Z2413 111) 112),Z3510⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,Z1004,Z1849,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3929,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1210 u96 96),(R u57 Z2076 57),Z2910⟩,⟨⟨Z583,Z4018,Z583,Z583⟩,(R Z1452 u61 61),(R u112 Z2266 112),Z3331⟩,⟨⟨(R u1 Z798 1),Z4128,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1679 65),(R u112 (R u111 Z2465 111) 112),Z3579⟩⟩,⟨⟨⟨Z189,Z3833,Z189,Z189⟩,Z1057,(R Z1902 u69 69),(R Z2805 u114 114)⟩,⟨⟨(R u90 Z450 90),Z3951,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u121 Z1260 121),Z2117,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4039,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1496 32),(R Z2327 u125 125),Z3384⟩,⟨⟨(R Z866 u26 26),Z4159,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1715,(R u57 Z2506 57),Z3633⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u70 Z1951 70),Z2838⟩,⟨⟨Z487,(R Z3977 u63 63),Z487,Z487⟩,Z1333,Z2165,Z3199⟩,⟨⟨(R u70 Z676 70),Z4075,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1540 32),Z2360,Z3458⟩,⟨Z925,Z1768,(R Z2617 u52 52),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),(R Z2694 u114 114)⟩,⟨⟨Z315,Z3911,Z315,Z315⟩,(R u71 Z1155 71),(R Z2035 u48 48),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4005,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1409,(R u112 Z2254 112),(R u112 Z3307 112)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),(R Z4112 u63 63),(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 (R u111 Z2418 111) 112),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1866,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3934,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1231 57),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,Z2273,Z3339⟩,⟨⟨(R u1 Z808 1),Z4134,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u65 Z1685 65),(R u112 Z2473 112),Z3596⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3840,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u6 Z1914 6),Z2810⟩,⟨⟨(R u90 Z459 90),Z3959,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1298 90),(R (R Z2138 u44 44) u58 58),Z3098⟩,⟨⟨(R u6 Z648 6),Z4045,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1513 90),Z2336,Z3401⟩,⟨⟨(R Z894 u114 114),Z4163,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1730,(R u121 Z2531 121),Z3649⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3877,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),(R u7 Z1965 7),Z2843⟩,⟨⟨Z503,Z3981,Z503,Z503⟩,(R (R Z1345 u28 28) u59 59),(R Z2169 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,Z1571,Z2365,Z3472⟩,⟨Z931,Z1778,Z2624,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z983,Z1832,(R Z2699 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3917,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1168 32),(R u112 Z2051 112),Z2896⟩,⟨⟨Z567,Z4009,Z567,Z567⟩,(R u90 Z1416 90),Z2258,Z3319⟩,⟨⟨(R u32 Z751 32),Z4118,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1644 1),(R u111 Z2422 111),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,Z1881,Z2787⟩,⟨⟨(R u65 Z411 65),(R Z3938 u63 63),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1237 u26 26),(R u121 Z2098 121),(R u121 Z2944 121)⟩,⟨⟨Z616,Z4029,Z616,Z616⟩,(R Z1477 u125 125),Z2285,Z3353⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u50 Z1696 50),(R u57 (R u50 Z2490 50) 57),Z3614⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3859,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2819⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,(R u90 Z1309 90),(R (R Z2143 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z656,Z4065,Z656,Z656⟩,(R u90 Z1525 90),Z2348,Z3417⟩,⟨⟨Z903,(R Z4167 u63 63),Z903,Z903⟩,(R Z1745 u114 114),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3654⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3896,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),(R u71 Z1991 71),Z2847⟩,⟨⟨Z516,Z3987,Z516,Z516⟩,Z1354,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u111 Z3247 111)⟩,⟨⟨(R u7 Z697 7),Z4086,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1576,(R u112 Z2369 112),Z3495⟩,⟨Z939,Z1789,(R Z2645 u123 123),Z3716⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
