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
private def s2226271 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131956831289446) (lf 286739) (lf 286739)) (lf 3288719403) (lf 132505178595529) (lf 210015244501054)) (node (lf 47832446984211) (lf 136351858475176) (lf 977398781112287384) (lf 3260715)) (node (lf 2214846491) (lf 5570601027) (lf 193520355475536) (lf 3342687)) (node (lf 10846928735012546469922) (lf 7969930299079227113608) (lf 7584194637) (lf 126454038577176))) (node (node (lf 630813) (lf 7583703087) (lf 14295916739) (lf 3416479)) (node (lf 1253401) (lf 855787295844221082) (lf 121510733373595) (lf 3473719)) (node (lf 14966579351) (lf 5704818755) (lf 15504007331) (lf 3457383)) (node (lf 1333091880732508196) (lf 120410416439491) (lf 17114734767) (lf 139649252048936))) (node (node (lf 3422773267) (lf 3959840803) (lf 121510599237781) (lf 3244303)) (node (lf 1269787) (lf 4228341807) (lf 6241820701) (lf 3211591)) (node (lf 6644129827) (lf 56630151028807) (lf 128108608643239) (lf 3482023)) (node (lf 10994736874783114616866) (lf 13758980293) (lf 202317723467824) (lf 131953878499386))) (node (node (lf 1946361877) (lf 1396149973036711958) (lf 122609976533143) (lf 3277083)) (node (lf 2214830107) (lf 140200551866527) (lf 8523603999) (lf 3375445)) (node (lf 3020234789) (lf 1035941177416278210) (lf 1080992019110232232) (lf 3187075)) (node (lf 4094042157) (lf 14966989007) (lf 3080313) (lf 136353669906516)))) (node (node (node (node (lf 1597603) (lf 131957099724906) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 5839167571) (lf 17114587327)) (node (lf 100615985504407) (lf 94902964506261946789871642) (lf 52233044189259) (lf 3178801)) (node (lf 2080595991) (lf 13356277955) (lf 193520221159456) (lf 3473761)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 132507057873069) (lf 139648178307096))) (node (node (lf 1679533) (lf 11216124826914795126824) (lf 14430134419) (lf 3547567)) (node (lf 1261025489527668744) (lf 1548349) (lf 999920078253867210) (lf 3522875)) (node (lf 270367) (lf 11953868503918762827842) (lf 7315431461) (lf 3391851)) (node (lf 128105521160357) (lf 1053955576194228418) (lf 17114685647) (lf 119858981978166))) (node (node (lf 10403094675) (lf 12550824099) (lf 972894631594852500) (lf 3195157)) (node (lf 50031738707987) (lf 4228309023) (lf 121510666338460) (lf 3424585)) (node (lf 12013838499) (lf 12027664488512367419458) (lf 136905372803303) (lf 3424627)) (node (lf 129205167038635) (lf 14832738501) (lf 17248952497) (lf 117661166649416))) (node (node (lf 10182981046451145187346) (lf 105015777091735) (lf 999917878962077846) (lf 3227943)) (node (lf 6241394717) (lf 1144019321196298414) (lf 69825364418591) (lf 3490133)) (node (lf 11275640994) (lf 44535120453701) (lf 1630362445917470762) (lf 3383707)) (node (lf 7315365933) (lf 1695947) (lf 141303956185273) (lf 126458199326806)))) (node (node (node (node (lf 145138219417609) (lf 136355548954736) (lf 145138219417609) (lf 145138219417609)) (lf 11745452199) (lf 6107619411) (lf 17249059056)) (node (lf 118208171532435) (lf 105016045559963) (lf 12765570287955625000986) (lf 3391797)) (node (lf 10805829787) (lf 14161600707) (lf 811075) (lf 3391845)) (node (lf 127005338427555) (lf 58829979639883) (lf 16175161575) (lf 116559507521576))) (node (node (lf 1695903) (lf 131953275027624) (lf 1744981) (lf 3227913)) (node (lf 119309428007063) (lf 4094124061) (lf 999919527894007962) (lf 3440961)) (node (lf 10805821596) (lf 112163609419970) (lf 195720318058532) (lf 3195245)) (node (lf 8560118005452542083208) (lf 7315497035) (lf 1144046262452797646) (lf 136351656640566))) (node (node (lf 12013756563) (lf 3422855189) (lf 52232641470535) (lf 3375385)) (node (lf 120407194837147) (lf 69823216705591) (lf 6376087639) (lf 3195211)) (node (lf 15235080355) (lf 118210990497987) (lf 136904835915945) (lf 3252619)) (node (lf 129205167022243) (lf 1695823) (lf 203416228479026) (lf 136352864600136))) (node (node (lf 116558702772373) (lf 828762948696850582) (lf 119311441764505) (lf 3408169)) (node (lf 10537361557) (lf 4228358193) (lf 122610245099679) (lf 3424599)) (node (lf 30239321546787) (lf 1477224663142137864) (lf 15772442827) (lf 3506559)) (node (lf 12684992683) (lf 1712209) (lf 140754200363192) (lf 1753174)))) (node (node (node (node (lf 11275534473) (lf 139654620758136) (lf 11275534473) (lf 11275534473)) (lf 1433767) (lf 6107586579) (lf 3195139)) (node (lf 963857191877664914) (lf 105015911276699) (lf 122610379350227) (lf 3522869)) (node (lf 10671579287) (lf 8338874188302428700867) (lf 6913024035) (lf 3539301)) (node (lf 1035923583082487970) (lf 12175328519692063703115) (lf 17114734823) (lf 128654135607336))) (node (node (lf 1812111379) (lf 417827) (lf 1531274456545771540) (lf 3293453)) (node (lf 7969822190145161576596) (lf 12685099164) (lf 6241869853) (lf 3490115)) (node (lf 2885984291) (lf 1630279) (lf 1612345298024710182) (lf 3375473)) (node (lf 25841543503907) (lf 6241755205) (lf 1144046262184165550) (lf 116560715481146))) (node (node (lf 1677893651) (lf 1387141673934684180) (lf 119311441748167) (lf 3490073)) (node (lf 120409073901723) (lf 105015911309487) (lf 6376054863) (lf 3211601)) (node (lf 1351717) (lf 127008023060679) (lf 132506789159081) (lf 3449251)) (node (lf 1417261) (lf 5302214727) (lf 15168323762) (lf 119860995244116))) (node (node (lf 30238650343447) (lf 136901614297257) (lf 136903762026697) (lf 3522857)) (node (lf 12684861589) (lf 175926021586976) (lf 140202699579551) (lf 3359067)) (node (lf 56628540153895) (lf 128106595147913) (lf 7584194667) (lf 102264782405656)) (node (lf 12684992677) (lf 62127843418185) (lf 2089087) (lf 136354072559706))))) (node (node (node (node (node (lf 141841429446674) (lf 136354877866086) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 131955422773452) (lf 17249067231)) (node (lf 47832447049751) (lf 136351858475160) (lf 1117012018828214424) (lf 3309867)) (node (lf 2214846487) (lf 5570617411) (lf 193520355475488) (lf 3375457)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 7584194605) (lf 128653061865496))) (node (node (lf 147339658756124) (lf 3288703017) (lf 14295916691) (lf 3449251)) (node (lf 18143619768341) (lf 855787295844155546) (lf 122610245066907) (lf 3506487)) (node (lf 14966841503) (lf 5167980613) (lf 15772442819) (lf 3506535)) (node (lf 1333088032240467976) (lf 129207314800843) (lf 17114685671) (lf 102266795671606))) (node (node (lf 5570256915) (lf 12550856883) (lf 121510330671253) (lf 3293455)) (node (lf 32437539397651) (lf 4228341791) (lf 121510733455565) (lf 3227975)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 15638257863) (lf 3506545)) (node (lf 102816082665643) (lf 14832738507) (lf 1657386792527724592) (lf 136351925076026))) (node (node (lf 46731190542357) (lf 1396146124410372118) (lf 999917878962176198) (lf 3359011)) (node (lf 1946378261) (lf 140200551833775) (lf 69825364451415) (lf 3391829)) (node (lf 335909) (lf 1035945575865450695) (lf 1117020816129196200) (lf 3219847)) (node (lf 7315267629) (lf 1712335) (lf 3080313) (lf 1736788)))) (node (node (node (node (lf 13020446866) (lf 136355146301546) (lf 13020446866) (lf 13020446866)) (lf 4228243495) (lf 6107603027) (lf 140754602934462)) (node (lf 118208171548823) (lf 11584834534455804051498) (lf 51133398278219) (lf 3244337)) (node (lf 4228112411) (lf 13624713411) (lf 1859683) (lf 3490145)) (node (lf 127005338443943) (lf 1663051) (lf 131957302051020) (lf 100066832859176))) (node (node (lf 13691617436) (lf 132503030849705) (lf 14698569923) (lf 3383707)) (node (lf 101715094462613) (lf 499771) (lf 999920078253867162) (lf 3350935)) (node (lf 2214830105) (lf 117111478853827) (lf 195720318304324) (lf 3441003)) (node (lf 6789194545579406164104) (lf 1053962173398212802) (lf 17114685615) (lf 126456051843126))) (node (node (lf 10403111059) (lf 12550824083) (lf 990909030104334484) (lf 3227925)) (node (lf 10404224882845128286226) (lf 8523341879) (lf 121510666272924) (lf 3457353)) (node (lf 15235063971) (lf 12027736546106405347394) (lf 132506789404873) (lf 3473779)) (node (lf 102816082649251) (lf 15906480325) (lf 811091) (lf 126457259802696))) (node (node (lf 117108257235091) (lf 105015642841239) (lf 999917328870719638) (lf 3309863)) (node (lf 4093878293) (lf 1144019321196298398) (lf 105785658223678075989245982) (lf 3539285)) (node (lf 11544076450) (lf 1477224663142154308) (lf 13355929156955920744490) (lf 3408255)) (node (lf 90673421238059478307651620) (lf 14966972615) (lf 141303956054201) (lf 128657222615126)))) (node (node (node (node (lf 145140366901257) (lf 1966192) (lf 145140366901257) (lf 145140366901257)) (lf 12819226795) (lf 5839151171) (lf 17249009904)) (node (lf 118209782145171) (lf 103916399648923) (lf 12765570287955624935450) (lf 3424565)) (node (lf 10805829783) (lf 15235342531) (lf 811043) (lf 3424613)) (node (lf 127005875298467) (lf 58829979607107) (lf 17114734827) (lf 117659019165736))) (node (node (lf 1695919) (lf 1466419) (lf 46734814781461) (lf 3178765)) (node (lf 101715094446217) (lf 499757) (lf 1810525) (lf 3506497)) (node (lf 10805805208) (lf 116561655931074) (lf 1892455) (lf 3244397)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 1144046262452797614) (lf 1490998))) (node (node (lf 14161240211) (lf 169328817618980) (lf 1540282755446358086) (lf 3408153)) (node (lf 120409073885339) (lf 69823216705583) (lf 6376087631) (lf 3244363)) (node (lf 12013887651) (lf 127007083520195) (lf 128108608430249) (lf 3375481)) (node (lf 837765199746654370) (lf 5436465227) (lf 1859795) (lf 1638472))) (node (node (lf 1237015) (lf 855785096552431766) (lf 136903762043081) (lf 3424553)) (node (lf 12684861595) (lf 4228259873) (lf 140202699612367) (lf 3473751)) (node (lf 56627600613411) (lf 128106595147973) (lf 129207851638955) (lf 3539327)) (node (lf 11879686309) (lf 5436465225) (lf 140754200232120) (lf 139652339056726)))) (node (node (node (node (lf 13423018121) (lf 2080894) (lf 13423018121) (lf 13423018121)) (lf 1564847) (lf 102157552558725185994768402) (lf 3219847)) (node (lf 963870386017198226) (lf 105015911211163) (lf 122610379350219) (lf 3359031)) (node (lf 12819095707) (lf 1613893) (lf 7181459523) (lf 3359079)) (node (lf 1035927981531660455) (lf 120410416455883) (lf 16175128783) (lf 131952670539816))) (node (node (lf 5570207763) (lf 417811) (lf 1531270608053633044) (lf 3326221)) (node (lf 7969822186296669536392) (lf 12684984476) (lf 51133398294605) (lf 3178821)) (node (lf 2886000675) (lf 47833655337027) (lf 1612345298024710182) (lf 3408241)) (node (lf 58827831877675) (lf 7315497029) (lf 1974385) (lf 117660227125306))) (node (node (lf 46730922074131) (lf 169328817504276) (lf 122610110881943) (lf 3522841)) (node (lf 120409073868947) (lf 105015911309471) (lf 8523604055) (lf 3342673)) (node (lf 2751766563) (lf 127008023044291) (lf 136904835670185) (lf 3473785)) (node (lf 3288703019) (lf 6375989323) (lf 2039929) (lf 126458065109076))) (node (node (lf 47830836387863) (lf 136901614297241) (lf 119311307448473) (lf 3162411)) (node (lf 14832345237) (lf 175925887369248) (lf 1004422578034032798) (lf 3391835)) (node (lf 56628003266595) (lf 128107668906181) (lf 62129722712109) (lf 109961363914776)) (node (lf 15906349229) (lf 7583965261) (lf 25636626526) (lf 1785946))))) (node (node (node (node (node (lf 1335443) (lf 1884262) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 131955422773448) (lf 17249067199)) (node (lf 10256777031044749778962) (lf 136351858360472) (lf 1794139) (lf 3457325)) (node (lf 4228128799) (lf 6644392003) (lf 1585318752055590944) (lf 3408225)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 13429734148749316948012) (lf 131951596797976))) (node (node (lf 1417373) (lf 7583703085) (lf 14698602707) (lf 3482023)) (node (lf 1261025489527685140) (lf 846779546229620890) (lf 122610245001371) (lf 3522871)) (node (lf 8191210140627843104918) (lf 5704851525) (lf 15772442787) (lf 3539303)) (node (lf 1333091880732491784) (lf 129207314768067) (lf 15772475599) (lf 109963377180726))) (node (node (lf 82814444134824463330082835) (lf 12282388643) (lf 990910679573217476) (lf 3522835)) (node (lf 50031738724379) (lf 8523341883) (lf 121510733455517) (lf 3342663)) (node (lf 11208532131) (lf 56630687883331) (lf 15638257831) (lf 3359091)) (node (lf 102815948431523) (lf 14027432133) (lf 17248952553) (lf 1523770))) (node (node (lf 5704458261) (lf 11437260579116744491030) (lf 999917878962176150) (lf 3162407)) (node (lf 2214830101) (lf 140200551833759) (lf 52232909938719) (lf 3424597)) (node (lf 368677) (lf 1035945575865442498) (lf 1925227) (lf 3416479)) (node (lf 4094009381) (lf 13893198023) (lf 3080313) (lf 139652204838996)))) (node (node (node (node (lf 1122313) (lf 1917034) (lf 1122313) (lf 1122313)) (lf 11142112670088899674150) (lf 5704933443) (lf 141304358969585)) (node (lf 118209782161559) (lf 11584834534455804051482) (lf 51133398278171) (lf 3309873)) (node (lf 6375596059) (lf 15235326147) (lf 843875) (lf 3514795)) (node (lf 127005875314855) (lf 50033081294923) (lf 131957302050988) (lf 102265856147496))) (node (node (lf 148439304618014) (lf 132503030833321) (lf 14698569875) (lf 3178761)) (node (lf 101715094462601) (lf 4094124077) (lf 999920078253801626) (lf 3375425)) (node (lf 270365) (lf 117111747289283) (lf 195720318304292) (lf 3457387)) (node (lf 8560118009301034123428) (lf 5436448843) (lf 17114652879) (lf 128655075131446))) (node (node (lf 12013723795) (lf 837769598262853778) (lf 990910679573102740) (lf 3277077)) (node (lf 10404368998033204142098) (lf 8523341871) (lf 121510263619740) (lf 3490121)) (node (lf 11476983971) (lf 12027736550504854511682) (lf 132506789404841) (lf 3506547)) (node (lf 129204361715875) (lf 15906611405) (lf 811059) (lf 128656283091016))) (node (node (lf 85772108734610) (lf 855785096552530086) (lf 119311441764553) (lf 3326247)) (node (lf 6241361941) (lf 1144019321196232862) (lf 122610245099727) (lf 3359063)) (node (lf 11544101029) (lf 1477220814650114056) (lf 1630362445917274154) (lf 3441023)) (node (lf 11879686315) (lf 1695943) (lf 136904835801273) (lf 131955757547606)))) (node (node (node (node (lf 145140367032329) (lf 139654083887216) (lf 145140367032329) (lf 145140367032329)) (lf 1433771) (lf 5839151123) (lf 3162371)) (node (lf 118209782210711) (lf 103916399583387) (lf 12765561280206010400794) (lf 3473717)) (node (lf 12819112095) (lf 14161633475) (lf 7181492323) (lf 3457381)) (node (lf 127005875364007) (lf 12175256455500821782594) (lf 16175161551) (lf 119858042454056))) (node (node (lf 13825851550) (lf 450611) (lf 51132995510293) (lf 3195149)) (node (lf 6789122479188201341064) (lf 499741) (lf 6241869909) (lf 3522881)) (node (lf 1335331) (lf 116561924366530) (lf 196819494387782) (lf 3342701)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 1080992568866095278) (lf 139650191573046))) (node (node (lf 7748434236364146507923) (lf 169328817618964) (lf 1540282755446358038) (lf 3424537)) (node (lf 102815008776339) (lf 69823216705567) (lf 8523604059) (lf 3342667)) (node (lf 15235113123) (lf 118211393167559) (lf 136905372803273) (lf 3408249)) (node (lf 1053937981860438178) (lf 5436465223) (lf 1859763) (lf 139651399532616))) (node (node (lf 30238247673875) (lf 855784546461073558) (lf 119311441666201) (lf 3457321)) (node (lf 14832345243) (lf 175926021685296) (lf 140202699612319) (lf 3490135)) (node (lf 30239724216359) (lf 110514274869385) (lf 1062978719843958954) (lf 92369177608216)) (node (lf 12685025453) (lf 7583965263) (lf 136904768684216) (lf 126458467762266)))) (node (node (node (lf 13423149193) (lf 1450033) (lf 14430150867) (lf 3227907)) (node (lf 963870386419859607) (lf 102816351084699) (lf 122610379350171) (lf 3408183)) (node (lf 14966579355) (lf 4899512387) (lf 15772475619) (lf 3408231)) (node (lf 1035927981531652258) (lf 120410282221763) (lf 16175128751) (lf 136350717116456))) (node (node (lf 1812127763) (lf 3959873587) (lf 1531274456545656852) (lf 3162383)) (node (lf 7969822190145161576584) (lf 1564735) (lf 51133398294557) (lf 3342661)) (node (lf 3422871587) (lf 56629748359235) (lf 1612345298024710182) (lf 3441009)) (node (lf 58827831861283) (lf 7315628109) (lf 202317723697232) (lf 126456320278586))) (node (node (lf 46731190509587) (lf 1499191) (lf 119311441649815) (lf 3195163)) (node (lf 837756402579759250) (lf 140200551866551) (lf 6376054815) (lf 3227987)) (node (lf 303139) (lf 127008023109831) (lf 1117024664621465800) (lf 3506553)) (node (lf 3020251173) (lf 6375989319) (lf 3080313) (lf 128657088397396))) (node (node (lf 47832447000599) (lf 136901614182553) (lf 136903762026649) (lf 3195179)) (node (lf 14832607389) (lf 4765294659) (lf 1144036915261587614) (lf 3490139)) (node (lf 56628540137507) (lf 128106595131529) (lf 7315742797) (lf 116558433779736)) (node (lf 8707709976289488486564) (lf 7583965257) (lf 25636626494) (lf 139652607492186))))) (node (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 1728595) (lf 141304358756543)) (node (lf 118207768879251) (lf 1531963) (lf 52233044189267) (lf 3457327)) (node (lf 6375612447) (lf 97322144410151951708749891) (lf 193520355377184) (lf 3440993)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 132507057873101) (lf 1245208))) (node (node (lf 1679517) (lf 7583703081) (lf 14430134467) (lf 3514795)) (node (lf 1261025489527685128) (lf 855786745484361882) (lf 120410684874907) (lf 3391803)) (node (lf 2214846489) (lf 5704884293) (lf 1053968771877191842) (lf 3359083)) (node (lf 128105521160359) (lf 981897982156300482) (lf 15772475567) (lf 116560447045686))) (node (node (lf 10134659219) (lf 12282388627) (lf 990910679573217428) (lf 3178773)) (node (lf 50031738740763) (lf 4228309039) (lf 121510666338508) (lf 3375433)) (node (lf 11476967587) (lf 56630687948871) (lf 1044962122311188646) (lf 3391859)) (node (lf 129204227498147) (lf 14832771277) (lf 17248952529) (lf 139650460008506))) (node (node (lf 5704491029) (lf 101717107957927) (lf 972895731106496662) (lf 3211559)) (node (lf 4093911069) (lf 860289795624386718) (lf 69825364418639) (lf 3473749)) (node (lf 95119098552483) (lf 1646665) (lf 1630362445917470794) (lf 3359103)) (node (lf 7315234853) (lf 14966972619) (lf 141303956185305) (lf 119861129461846)))) (node (node (node (node (lf 40134926082057) (lf 139653681234026) (lf 40134926082057) (lf 40134926082057)) (lf 1450159) (lf 5704933395) (lf 17249059064)) (node (lf 100615985488019) (lf 105016045559987) (lf 12765570287955625001034) (lf 3375413)) (node (lf 6375858207) (lf 13624729795) (lf 876643) (lf 3375461)) (node (lf 100617059360931) (lf 58829979623499) (lf 131957301805228) (lf 109962437656616))) (node (node (lf 1433759) (lf 131953275027628) (lf 8043744303020015894674) (lf 3211529)) (node (lf 119307280507017) (lf 4094124077) (lf 990912328639266970) (lf 3408193)) (node (lf 270361) (lf 117111747322053) (lf 195719646969892) (lf 3178861)) (node (lf 8560081976655523119240) (lf 5167996997) (lf 17114652847) (lf 131953610063926))) (node (node (lf 14161207443) (lf 4094058533) (lf 1761367) (lf 3211543)) (node (lf 102815008792731) (lf 8523341855) (lf 1826911) (lf 3162443)) (node (lf 12013854883) (lf 113812943986883) (lf 136904835915977) (lf 3539315)) (node (lf 129205167055019) (lf 8707854109071898132676) (lf 679987) (lf 131954818023496))) (node (node (lf 116558702747794) (lf 855785096552530070) (lf 136903762043093) (lf 3375401)) (node (lf 6241624093) (lf 1144019320927797406) (lf 140202699612375) (lf 3408215)) (node (lf 1368103) (lf 1477224663142154248) (lf 1630361895557480490) (lf 3473791)) (node (lf 11611234469) (lf 1827023) (lf 140754200363224) (lf 136353804124246)))) (node (node (node (node (lf 110512261243017) (lf 2031736) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 6107586627) (lf 3187075)) (node (lf 819742003801809042) (lf 105015911276715) (lf 12765570287405265141786) (lf 3506485)) (node (lf 14966595743) (lf 15235375299) (lf 6913024067) (lf 3506533)) (node (lf 819750800968704162) (lf 12175328513094859710530) (lf 16175161519) (lf 126455112319016))) (node (node (lf 1204243) (lf 483379) (lf 1531274456545771588) (lf 3244301)) (node (lf 7969714099905612644488) (lf 12685099180) (lf 6241869901) (lf 3547567)) (node (lf 2617548835) (lf 116561924391109) (lf 196819494387750) (lf 3285391)) (node (lf 1400875) (lf 7315529805) (lf 1144046262452601006) (lf 109963645616186))) (node (node (lf 1220629) (lf 169328146415636) (lf 1540282755446259734) (lf 3473689)) (node (lf 120407194820755) (lf 69823216672815) (lf 6376087583) (lf 3178833)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 136905372803241) (lf 3424633)) (node (lf 1053944579064422562) (lf 6376005711) (lf 1728691) (lf 117661971955796))) (node (node (lf 47830433718291) (lf 101717107875993) (lf 136903762043033) (lf 3506473)) (node (lf 10805813397) (lf 175926021685280) (lf 140202699579599) (lf 3539287)) (node (lf 56628003282983) (lf 128107668906183) (lf 1941613) (lf 100065759117336)) (node (lf 15906250925) (lf 5436448841) (lf 1153058409375531192) (lf 128657491050586)))) (node (node (node (lf 368669) (lf 3288719401) (lf 14698586323) (lf 3326211)) (node (lf 963870386419851410) (lf 855787295844221098) (lf 121510733439131) (lf 3424567)) (node (lf 12819095703) (lf 46734412128323) (lf 15504007363) (lf 3424615)) (node (lf 1384489) (lf 129207314784459) (lf 17114734799) (lf 1376296))) (node (node (lf 5570224147) (lf 3691405347) (lf 121510599237829) (lf 3211535)) (node (lf 7969822190145161560200) (lf 4228341815) (lf 6241820749) (lf 3162439)) (node (lf 3422904355) (lf 47834058006599) (lf 15638257891) (lf 3457393)) (node (lf 10994520702001000833058) (lf 14027432139) (lf 202317723697200) (lf 128655343566906))) (node (node (lf 5704425491) (lf 1396149973036711974) (lf 122609976631447) (lf 3244315)) (node (lf 981871590655615122) (lf 140200551866543) (lf 8523604047) (lf 3342675)) (node (lf 3020234789) (lf 963883583378350274) (lf 1117024664621465768) (lf 3539321)) (node (lf 3288703013) (lf 14027448523) (lf 3080313) (lf 131955623329876))) (node (node (lf 47830836371475) (lf 101717040758936) (lf 136903761928345) (lf 3244331)) (node (lf 1302559) (lf 5033730115) (lf 6241787937) (lf 3318163)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 7315742765) (lf 119856968712216)) (node (lf 1433647) (lf 12396716465226540220488) (lf 210015244501054) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a40ec18d0a8d 0x61c2a3481f811a 0x1d143b487529043 0xb2411c5d10bbe) (w 0x1d8c31f48258c7e 0x209e001802d0c32 0xc62414c17d02fe 0x118a1a7c34f0742)) (q (w 0xb442fe482b86b2 0x20762ea881c905b 0x20be1d184f30951 0x20c631587530bb9) (w 0x1d4c419c7690d35 0x18ca41ac5e304be 0x20de01186150ec2 0x20ee03388398006))) (q (q (w 0x20f629183a50ae9 0x18d230ac6150005 0x18fc30dc0230c36 0xc0b288368c6b) (w 0x20de31586e08c7f 0x1bb241fc51d0bb1 0x5e412f4841906e 0x211603e82609087)) (q (w 0x12aa423c6250e29 0x1d04390484981b6 0x20a2426c6a11097 0x1d52427c0830102) (w 0x214e38888518eca 0x21562eb82930955 0x215e38d87690cdd 0x86c01a48598342)))) (q (q (q (w 0x1c9e3b4872690b7 0x21760c385510a8d 0x217e28785790ad1 0x21862d783ed0069) (w 0x1aea431c3ed10b5 0x6fa432c6cf0ec2 0x28c13048678402 0x1ab434f825505ee)) (q (w 0x1db431586230d1e 0x1192434c2350ece 0x1742435c41d08de 0x1434296486d8816) (w 0x21c6192852e90df 0x1a3c439c7690e35 0x8d40bc82570a76 0x1a0639b868090eb))) (q (q (w 0x214434846618cc2 0x119a428c5e30e6f 0x1b0a43bc41d08da 0x1d643b646c38ea2) (w 0x14d243dc6f110f3 0x1d6c2f2487d868e 0x189c366487f8c4a 0x21fe43f86748d9b)) (q (w 0x19a2440c35910ed 0x143429746698ea2 0x221631087111107 0x11aa443c5e30eaa) (w 0x1d6439e488989de 0x214c2f1488b8eae 0x14d44398752911b 0x22463b48766911f))))) (q (q (q (q (w 0x17942fe88938ea6 0x225642386948bcb 0x1d9437148978a5e 0x226e38686969133) (w 0x227e12b889d8dd2 0x228638a87410dcd 0xce423348a38876 0x189e31386e8914b)) (q (w 0x1782453c8930bc1 0x1b8c31088a98eaa 0x1a6631486989157 0x68a456c4f108d5) (w 0x133c232487f90fe 0x22c6419868e915f 0x12c2459c41d08cd 0x19d245ac4ed0746))) (q (q (w 0x102421d46758c4a 0x18ac39c85be916f 0x1d9c2ff48b98ece 0x224c2ff48bb8c56) (w 0x22ec34748938bc2 0x19763b1865c917b 0xb2c45fc23504bd 0x188c3ab85de9183)) (q (w 0x188c3ab48c38d62 0x1a6c3b486ac918b 0x23262aa85ee918f 0x1962465c8790bf9) (w 0x1d9438846598e1a 0x233645385fa8e23 0x1abc348c7650d21 0x23462a485ee919f)))) (q (q (q (w 0x1c1a469c8370ecd 0x1b9428488d58c46 0x236610b803491af 0x1c0a46dc6910ca5) (w 0x237e2fd88dd9122 0x136c2ff48e18a06 0x2396286853691c7 0x239e1a1850d0a75)) (q (w 0x14ba474c50d0a69 0x17f43b3862b0e1e 0x23b6448870e91d7 0x19e2339c7590ce5) (w 0x36c15346798c52 0x23c6184836091df 0x10ea27fc4ff06e1 0x1d9438248f38b9e))) (q (q (w 0x235c21e48f58dc6 0x23de06d84b091af 0x23e638d87690d8d 0x17ea47dc3fd0a0d) (w 0xd0c29a48fd87ae 0x1842480c51511ff 0x21cc38749038aae 0x241e11381a4920b)) (q (w 0x114a376c7690dd9 0x1d6437849099082 0x242e43d84528de3 0x24361a184db11c6) (w 0x136c487c2cb0bfd 0x244e0b782709223 0x1b9c31287150a5d 0x1c5616585fc8c4b)))))) (q (q (q (q (q (w 0x140a48ac2d111c5 0x64c138491789a2 0x1b2e3a086ca9233 0x9c248dc8ab0875) (w 0x11c4459491d830a 0x247e2e588709167 0xcd2490c00f0151 0x6340d949238792)) (q (w 0x1360268096924b 0xada493c41f0955 0xcd215bc2b9004a 0x1b3a15cc30b0782) (w 0x225429646cf8ec2 0xe4c1c788389253 0x123c06280c91257 0x24b60dd81bd0922))) (q (q (w 0x10da45ac4251169 0x2286192852b1142 0x10e2497c06504a9 0x114a498c75d0c4e) (w 0x185c30a49338686 0x185e451852a8c2b 0x14aa49ac88d0a55 0x19421c4937864a)) (q (w 0x18ce31980229273 0x24ee032812f0149 0x24f611b82ab04a5 0xbda49fc12f014d) (w 0x250e09789418556 0x22da418c8310e35 0x18412a48b780ca 0x4a416482f8928b)))) (q (q (q (w 0x15a41d88394928f 0x8d413043b18ade 0xb2616480830adf 0x25260f281df05f5) (w 0x7944a5c1df05e9 0x18d631a802c83cb 0x4ac052494d825a 0x4bc17d494f80c2)) (q (w 0x18663b1861892a3 0x143c4a9c5790a55 0x255e11e85d092ab 0x1a6e34d87690ca1) (w 0x143c2be83270a55 0x1034207883892b3 0x14ea4aec4c112b7 0xc6c225495f82f2))) (q (q (w 0xafc13049618966 0xcec1b6496380fa 0xff42e1433b863a 0x259e1fe85bc92cb) (w 0x1d124b4c23d04c1 0x102c436843b106e 0x21b626d85fa906f 0x1ad24b5c3a9095d)) (q (w 0x1dcc17b86298c52 0x25b629385d88d6b 0x25be49b83251145 0xbda4b8c88d0a59) (w 0xea42584973825e 0x25de287852c92eb 0x25c24bcc4091045 0x49c283497b8a1e))))) (q (q (q (q (w 0x25f62048438824f 0x9c24bfc88d10e1 0x1bb4347498184f2 0x26160a585d89307) (w 0x10da4c3c4d10a01 0xc9421b49898812 0x263611385be9317 0x11524c1c98304a9)) (q (w 0x4bc281498f80fa 0x1b8c31087051323 0x95a310c06512fa 0xce41c046e382c6) (w 0x2426484897c9327 0x178428188d50ead 0x210421b48d5825e 0x10241a1832508a6))) (q (q (w 0x1bbc3b287469083 0x140038526932b 0x18ac3a285d08a4f 0x1bd438686a28c57) (w 0x265e155828c8d47 0x2666286817d0a6d 0x10da498c9310bc5 0x21c24cdc7710c4e)) (q (w 0x26760b18253112a 0x1db44cfc7590e3d 0x1a7e3ac869e9343 0xff428049a38eda) (w 0x269e0bc8536934b 0x17d24d4c06504ad 0x15dc29549ab88e6 0x26be3b685fa935b)))) (q (q (q (w 0x14ba311c71f0c46 0x58c43749b182c6 0x26d629385d89367 0x22ca4dbc31b0891) (w 0x15c4db48b3811a 0x26e619c8534936f 0x22924ddc23504a5 0x145429a48a580e6)) (q (w 0x26fe0b18252937b 0x1ce24e0c6110bdd 0x1d9e3b387398ed2 0x1bb438149c38b7a) (w 0x1c06d8974938b 0x271e20e882a92eb 0x140a385c70d0e15 0x4bc28448dd91ba))) (q (q (w 0x14d24e5c3fd1393 0x1bcc390c7410e42 0x273e1a189cd88a6 0xb2447c88f0bb9) (w 0x213c12f46418c82 0x2421749d184c2 0x1a8c130442f800a 0x1a8e03e898f0596)) (q (w 0x274e1a1890b0bf5 0x23a24eac57912ed 0x22ac21b49d78686 0x276616285fc9157) (w 0x1ba6374889b04a9 0xdaa44dc41d08c5 0x1cfa4edc34307fa 0x27762e0873f8e82))))))) (q (q (q (q (q (q (w 0x9b24e1c9c30bf5 0x26842ff49df857a 0x1d224f0c8e91343 0x21e62e885fb10f2) (w 0x1bca4f1c24d0bb1 0xaf42fe49e59096 0x27a6192843c93cf 0xa9a4f5c05101b9)) (q (w 0x1adc35245738ae6 0x271e23689c68d4b 0x1dba364c7590d91 0x1d6432a47218e42) (w 0x1c343b885fa8cab 0x1d6438949ed8dea 0x27be11389508e27 0x1b924f8c2430bb1))) (q (q (w 0x90c13a46e58eb2 0x170e11385c293e7 0x14b24fac0a312f9 0x189421b49f78b06) (w 0x27e611b82528c4b 0x26562e8899508a5 0x27ee29a89050a55 0x94a4fec30b0751)) (q (w 0x1d8431e4895912a 0x143428787fe8c7b 0x12b418a83a893ff 0x22544d943158956) (w 0x13e4305489582c6 0x11bc2234a0185ca 0x8d43d14a03883a 0xc943124a05846e)))) (q (q (q (w 0x11cc4644a0782c6 0x262e205898a9193 0x1d163b4874512ad 0x97a3a3c7470ba1) (w 0x282611e8957857e 0x17ba450c50d1141 0xf542294a0b8c1a 0x1c7a506c4d90a0e)) (q (w 0xbc174471f9196 0x48c43542e985d6 0x64c13a42eb823e 0x283e0c6826c9197) (w 0x26d235fc7610d7d 0xa42c649b580a6 0x10443ec458b8b16 0x1c6e39c871a8b1b))) (q (q (w 0xfc41c047398b7a 0x119a3ecc31b0672 0x74414f4a1186a2 0x285626a88cc9427) (w 0x285e2ad84730bed 0x140a50cc4db1199 0x11fc05e4a1b8966 0x53414f4a1d802e)) (q (w 0xce41c34a1f829e 0x51c0b54a2187e2 0x124078806e9447 0x156c23f85f6944b) (w 0x289e2e7898e8bef 0x97a514c1cf053d 0xa515c2050406 0x172c29546198c32))))) (q (q (q (q (w 0x138c2088452945b 0x8c37f8638945f 0x28c61f885068c73 0xaa31ec63d0059) (w 0xa822c3c5870b12 0x1d943944a33823a 0x1a4e3ac86928e53 0x118a396c7410e59)) (q (w 0x1d9c2fe4a35884a 0x1d643b688e28ecf 0xa415d47578eae 0x28e607e84cd146f) (w 0x219a4fec3c113f9 0x7bc511486783b6 0x2176290885c83df 0x232a50ec27d1439))) (q (q (w 0x9f42fb48cb848a 0x14f628a853c8bef 0x26d24bac42d12e9 0x14344fd405180a2) (w 0x187630e8002936b 0x8a001c61f0005 0x18ec011461f8c6e 0xb6321802c8047)) (q (w 0x50a022c6450089 0x1a140f541438cc6 0x836343820c83d7 0x106a183c6b9060d) (w 0x1b7c20d46378dba 0x18ee3a585d08837 0x1742321c7490ba1 0x1d3c2e846458e9a)))) (q (q (q (w 0x7ae3a081ea8ba3 0x1bd2106c7410419 0x1c3437e46638e1a 0xc1e38683068d0b) (w 0x1aa232dc6b70cb5 0x1adc02246878d6e 0x1aa63b486f8808b 0x1a9a0a1c7690285)) (q (w 0x1d9437d46a78eca 0x1ae63b287468d6f 0x1992321c7590c85 0x1d8433d46658ec2) (w 0x19263b186488cf7 0x1b4233ec7630cf9 0x1d8c39846d18ec6 0x18c63a886308dbb))) (q (q (w 0x1872325c7510c95 0x1d4431b461d8ea2 0xb637f802c8c6f 0xa336c6ab0cd9) (w 0x1aac01140038d56 0x1aae46382f48047 0x8f415f817904be 0x1bd61d283188dbf)) (q (w 0x17d237cc237137d 0x37237dc4790a9e 0x24c13746fd804e 0x112407d84448dff) (w 0x1cc6090809e8e1b 0x2623a0c32b0701 0x148c2ec47478242 0xbc27e47498842)))))) (q (q (q (q (q (w 0x1d361f785b90e97 0x1d3e1fe800f06dd 0x14aa3a8c2d10bfd 0x243c3d147598a1e) (w 0x1d8e08e80dc8ec3 0x1d843b2c2c50bfd 0x1da628a85368ec3 0x55a4dfc3eb06c9)) (q (w 0x115a4fdc2150432 0x25443ba4a2380fa 0xfec1fa86349477 0x2c1898466947b) (w 0xf841f58386947f 0x13dc27c803487c3 0x112418484669483 0x1fcc26887fc9487))) (q (q (w 0x135426d87e6948b 0x1be2522ca45148f 0xf4c41346f98556 0x144428985010072) (w 0x1c2c21c8491091e 0x1d7444c86b70d72 0xb4c2ee84b50eaa 0x2092169c5ff05aa)) (q (w 0x22f437c42d58cba 0xabc41c43d3858a 0x292630e86d2917b 0x12fc525c327086d) (w 0xabc30a8633149b 0x1444289806700be 0x1a4435c825713f2 0x1e52527c2371132)))) (q (q (q (w 0x1b12528c7fd07a6 0x294e1a586c58006 0x1be252ac6910df1 0x295e11b85d10d32) (w 0x17c5294a598816 0x143421b897d064a 0x22f2529c5130a22 0x27e406280c9075a)) (q (w 0x1aa434c8491091e 0x144c52986e10dd6 0x58c2058a590a22 0x1c14229850107aa) (w 0x102c25a8a550dde 0x22f635c876a875b 0x1dac3b24a538ea2 0x7ae2bf81ea94ab))) (q (q (w 0x1e7a52cc2370d71 0x1f8c3f887fb075a 0x1b7e11386de875b 0x58c2f08a4f0ea9) (w 0x1fc426887fa949f 0xeb63e283ad14b7 0x11e452ec54f0bdd 0x298615f87b494bf)) (q (w 0x187a531c3d31035 0x1a412a4a658c96 0x31406486150c8e 0x1a9c314828d12e6) (w 0x1db43b587730d26 0x144c16282ab11c6 0x299e11b84310a22 0x1e8453386b914a9))))) (q (q (q (q (w 0x2956208823714c6 0x298e23e827b0be5 0xab411181bb03d5 0x15242f8416182c2) (w 0x7ae52a8a508377 0x7ac3f983d30f25 0xb143ab41eb948a 0x214437c42238bbe)) (q (w 0xa1c0f583ac8eaf 0xeb61f6835e83d7 0x21e2428c76b0bf5 0xb4413048798a2a) (w 0x1a4325865e94a3 0x38401c8101019a 0x954146897305ee 0x192e11382f481c3))) (q (q (w 0x295603284b50871 0x1f32533c8f5086d 0x1702534c80907fa 0x31c4134a6b844e) (w 0x94a536c419082e 0x29c61578a6f82be 0x1402539c08d04dd 0x29de25b8a7587ee)) (q (w 0x209a53cc2ab04a9 0x1ae253dc17702e6 0x146e28d8a7d882e 0x11c453fc08d08c9) (w 0x26dc12b4a81883a 0x26de38886910a5e 0x26da541c00f127d 0x11bc2f74a8582c6)))) (q (q (q (w 0x1fec26a83d2950f 0xaac51d4a899036 0x1e2c0c0827b0406 0x119c333807314a2) (w 0x14d40ae83390c32 0x267c4db86290ed2 0x1db43b587730d3e 0x21e42fd8419082e)) (q (w 0x11bc2878237083a 0x15e41fe89c29477 0x2974468878f0f36 0x11bc2f98a3b0f2e) (w 0x1e5426a8a150f3a 0x1e3e40d81eb1512 0x1a40e086810c99 0x1e2c0ef8a2b02ba))) (q (q (w 0x9ec17a89f904aa 0x1dd415582370be6 0x19342f0879c8c9b 0x314064877508e2) (w 0x18a4146828b12e6 0x1a4c34f88c50d4e 0x17fc3b6876b0ee6 0x1e5426a82c50556)) (q (w 0x8dc40d843103d6 0xbf41a6464d8f1e 0x1ea413d877e869b 0x20cc357826112e6) (w 0x1be4155868f0d22 0x17cc4358073058a 0x133c26a87f908de 0x1cd2340c3d3046e)))))))) (q (q (q (q (q (q (q (w 0x1a0239ac5850046 0x206c0f5864d0eae 0x1a0620c861c8c9b 0x1dfe267807310d5) (w 0x21413d82610f15 0x186423b864f0be6 0x31c0a083050eea 0xa2c24789730192)) (q (w 0x1a9c35b8629051a 0x1dac3b9869f0c86 0xb1415585ff0eda 0x102c26a8237089e) (w 0x31e3ca8791096a 0x229c26a840b05a5 0x1e443ca80c70f3a 0x12fc53a40c7846e))) (q (q (w 0x103420786148283 0xc1634986f885a7 0x227c49c47758eda 0x22c437c478f80ca) (w 0x1dd63ba89d88f2b 0x95c2e584330a5d 0x1e5e11b8a708867 0x1e7626084bf0c35)) (q (w 0x19340f58775018d 0x89c2a48814818f 0x1abc28682f5100e 0xaac34786910c56) (w 0x9ec3da82bf0df2 0x1e2423b85ef0be6 0x1e8411b81630f1e 0x1dd63f284b50816)))) (q (q (q (w 0x102c3ba8a4f1031 0x31c3d087e50ffa 0x1dca063c64d03d6 0x12ec52541eb8d0e) (w 0x1dd61f389fc8c9b 0x8dc16282ab01c1 0x1dac353876d0d26 0x14c2070c7730c52)) (q (w 0xfec2de478f82c6 0x3842fe47a98b02 0x3c1b840e1858a 0x1214070881a8ff3) (w 0x80416a47fd818e 0x95417a8039019a 0xb14155828d0516 0x1a9c3b68693046e))) (q (q (w 0xb563b986290ed6 0xac4403c06704a9 0x4b4281489f846e 0x4a417b48b18982) (w 0x102422a49c38556 0x25cc46782549457 0x11cc1c4497380ca 0x292e23f8a5c9477)) (q (w 0x1faa527c16f0ed1 0x19840e04a518a1e 0x11cc52e4661819a 0x103418f843694bb) (w 0x103c02f8930863f 0x1e7418f861d14e3 0x18f432088250c66 0x1e74193843c94eb))))) (q (q (q (q (w 0x2a2631e88250c66 0x17843aa889914e9 0xc9448f843694eb 0x11d41ac8466923f) (w 0x914123800a9517 0x1ba6374897c951b 0x25ca3f9c4090fe5 0x1cc4574a8f8556)) (q (w 0x1a743b582610bfe 0x22bc04687b2915f 0x133c212847708ca 0x224447185ff0fe2) (w 0x1be4548c68f0d22 0x8dc3ab8817058a 0x1e7418f47578f3e 0x2094320861d0c66))) (q (q (w 0x13fc490431f8c7a 0x1940078325123e 0x189c34a86cb108e 0x186227fc6970cb2) (w 0x24e448fc40d081e 0xb145474a938f3a 0x1ff440d87570f0e 0x28aa063c237018e)) (q (w 0x1434438475789b6 0x18cc02e86188ffb 0x24c421b83270642 0x18f4412879d123e) (w 0x2a5e0ae891e952b 0x10e254cc84b0c75 0x29fa54dc40f00be 0x20e254ec42508ee)))) (q (q (q (w 0x29940344a9f82b6 0x236e46d80a894cb 0xcfe1f9833f06dd 0x336084803d0199) (w 0x1b8a084c1791069 0xfce2f087550d22 0x2512371c237151d 0xdc2158c2370562)) (q (w 0xd36007836f069a 0x20d6078804900d9 0x140a4a2c18f04d9 0x12ba547c507076a) (w 0x3c1b64aa1823a 0x2a8e062849086db 0x914552c5250bb1 0x26940748506954f))) (q (q (w 0xb144a14aa987fa 0x2a8e25c8aa29557 0x1762459c3391165 0x25f2556c42d048e) (w 0x31a557c4c100ce 0x2a8425440c78c1e 0xc241b983308c1f 0x136c54e87f09543)) (q (w 0x1d8c2574ab1899e 0x10c424280e09567 0x185428d81c081c3 0x191e03486470cf6) (w 0xb14325c2ab0c95 0x32410f8646956b 0x2aac17a815b018a 0x9543cb828b051a)))))) (q (q (q (q (q (w 0x1a4c353862913f2 0x17fc3b6876b0ee6 0x1fec26a82c50556 0x31611b843101c2) (w 0x1094064c4731055 0xc143588aaa81c3 0xa36360834882b7 0x114a047c08f04dd)) (q (w 0xb5441643058812 0x2a44558889f0f66 0x135427084df0ff6 0xb14371878707a6) (w 0x31c11b80c50fc6 0x1bb436340c58f3e 0xb562098452818f 0xf4e1a087210bf5))) (q (q (w 0x104e20e841f1489 0x140a323c0570895 0x10da076c12d01da 0xeec2de47218816) (w 0x31c1b5479787f6 0x1a60978068818f 0x206a415c6310c3d 0x20d4225489f818a)) (q (w 0xcc2548c4ab148b 0x14da558c30b0782 0xbe20b9c51902e6 0x27d45154ab7825e) (w 0x25124fac6f10dca 0x15242fa4945848a 0x14d42e584529573 0x1b6a55ec3431577)))) (q (q (q (w 0x18b40094abf8046 0x211c31d4ac18c7a 0x1db428786429587 0x2b1e47685fa958b) (w 0x227421d4ac992aa 0x27560b189d4913b 0x2b2e4cf86f11579 0x1bda566c6270c89)) (q (w 0x702567c0a70cb6 0x9520e0c13903ba 0xa2a39bc5e10e6e 0x102c24841c18382) (w 0x119c1f588f095a3 0x2b5600b838495a7 0x2b5e0c682790361 0x98e130820b04c5))) (q (q (w 0x2b661ee810f1049 0x147c56dc5210015 0x2b7e08c809695bb 0x2b8628982390d71) (w 0x18fa4efc16f13bd 0x8e4321463f82ba 0x2b0c2954ae38a26 0x2b9e1d7832895cb)) (q (w 0x14b4574c5cd04a5 0x143c56189d495d7 0x2bbe388873a95db 0x4ec0df4af1931a) (w 0x222c2ef4207840e 0x7c41534af38b7a 0x13645114af58542 0xd9618483649447))))) (q (q (q (q (w 0x209a57bc40b14a9 0xe2257cc345068e 0x23e41b74afb8aaa 0x14ee4f2853a95fb) (w 0x4c257fc16512ed 0xf9c2574b01822e 0x44458084aa9607 0x20e2582c5d70262)) (q (w 0x19c583c3270642 0x2c2654d816502ba 0x140a585c55b0be9 0x260c4c74b0d91ea) (w 0x6824c1c40900ca 0x9f42f94b0f844e 0x95c2e5889c9623 0x22760b1832510e2))) (q (q (w 0x13fe0b184ff04ad 0x2c4e28885130c29 0x2c562a3859d032d 0xbda359c6cd0d65) (w 0xa8a461c12f1186 0x25c258bc123023a 0x58c4bd4b1982c6 0x2c6e095850892f7)) (q (w 0x17f258ec2cb04bd 0xacc12942d785ae 0x137c2fd4b1f82ca 0x2c8e23a84649643) (w 0x3be07780eb12f9 0xbdc07480e512f9 0xed44c440e581de 0x39c17a40e98766)))) (q (q (q (w 0x139c30040e785f2 0x139e16189c2876b 0x11524e1c4f50951 0x143c41140838106) (w 0x2c9e17f8394964b 0x32a594c41f0895 0x19427f4b2b8072 0x2cb610a82a689ff)) (q (w 0x17d24c7c4d1131d 0xafc4a04b2f8aa2 0x201e15a88069283 0xa9a54fc15f153d) (w 0xbba598c1cf05be 0xf7429a4b338436 0x2cde4158010966b 0x184a59cc1cf054d))) (q (q (w 0x16643094b3b8b26 0x252c1294b3d8c16 0xacc537494b8566 0x2cfe1fe85c094df) (w 0x18344684b41844e 0x2d0e10182f491a3 0x2d1609e813704a5 0x1ae25a1c20b1685)) (q (w 0x8640cc4b478476 0x85e10b81989693 0x12a22e2c5c50c15 0x154456b4b4b87de) (w 0x2d3615e826e95af 0x2d325a7c4e30bfd 0x138c22a4b4d80e6 0x2d4e0b781b096a3))))))) (q (q (q (q (q (q (w 0xbd2489c0731225 0x14442974b55843a 0x17344384b57863a 0x2d4244ec163113a) (w 0x8dc44a4b518822 0x139451548958556 0x13c42324b5980f6 0x1044268845296b7)) (q (w 0x96a5aec34309a3 0x22725afc2b302ca 0x26244ec3251146 0x19444e48a38232) (w 0x2925b0c409113b 0x8e412b4b6380fa 0x7a430f4b6582ba 0x8ec077852d0c3a))) (q (q (w 0xc8412b825b0b9a 0x102421d816316ca 0x115408380a481df 0x5dc29b410780f6) (w 0xd141cc830696cf 0xc8431f4b6990fa 0x11ec05b463f864e 0x2db623d806c96d7)) (q (w 0x25525b7c4e30bf5 0xf2c198488d911a 0x2dc607c806c8797 0x25f25b9c8311201) (w 0x3d41514b099612 0x18bc00a4b7581fa 0x2d945af80a91526 0xb52549c065025e)))) (q (q (q (w 0x89431a42d585fa 0x13e027874696ef 0x19c45888f512f9 0x107c581892692fb) (w 0x1f144ab87b29607 0x1a4c574852e96f3 0x105c3404b7b8e26 0x107423784448d03)) (q (w 0x20e611d883896fb 0x2aee43986ed1575 0x9245bfc24b0015 0x2e0e0e885749703) (w 0x85e138821704dd 0x17c25c2c5790acd 0x2e262ab8b8784f2 0x24a60b189290df1))) (q (q (w 0x2e2e1c383650711 0x2d3a5c6c16f0a8d 0xf2a5c7c411117a 0xc3419843cb861a) (w 0x16f4577852a9723 0x12ba5c9c3fd064a 0xc3419a4b9581b6 0x1d5438889b0972f)) (q (w 0x2afc1ff49b18bba 0x2e6606d82a4957f 0x214e2ee88530a5d 0x69e13a81a704dd) (w 0x25ba5cdc57912e1 0x89c17d496f80ca 0x2e7e1d284a8973b 0x16f25d0c2cb1089))))) (q (q (q (q (w 0x8c3804ba387ae 0x241e00789068e03 0x21225d2c2cd0bf9 0x13a422a4849885a) (w 0x10ac2ec44e980f6 0x2ea620488aa974f 0x17d25bbc22116ed 0x2b2c3b64bab84f6)) (q (w 0x18be3ce862e9597 0xd825d6c47108c9 0x13544874baf861e 0x2ece14e85d89763) (w 0x17f23b3c7671319 0x1c7c29b4bb58ede 0x2ede165850d02f2 0x27c25dcc5830c65))) (q (q (w 0x5b40ab4bbb884a 0x138416785fe977b 0x2f060f08228977f 0x2f0e1de83b70a11) (w 0x2f160f181e905f5 0x25925e3c2cf11c5 0x1cfc0d287f90a52 0x1c1c38486730d92)) (q (w 0x4bc11383fd0a0e 0x1940544bc9801e 0x28b651684369797 0x21125e6c00700d9) (w 0x82c4724bcf846a 0x143c5cd4bd18bfa 0x144c09b852c9737 0xbec1028228826f)))) (q (q (q (w 0xd1c511420585ee 0x1a4457545138c7a 0xafc4b44a238e22 0x2f4e0c2826c92d3) (w 0x28b644c87111459 0x1b2444c4251111 0x21ec4714bd5800a 0xb741364bd788ae)) (q (w 0x17b405b4bd98486 0x2f6e00781a48bdb 0x253222cc4590bdd 0x279c136494d8252) (w 0x2f7632d86ea93cf 0x1f8c40d87570fe1 0x228e02588a28eaf 0x2eba56fc04b15bd))) (q (q (w 0xbfc5734baf87ca 0x2e0e2928b8295cf 0x2e1251fc5d3147d 0x10845214b858a1e) (w 0x3162fc80c49487 0x131e26380270991 0x13262d880330b65 0x1bfa2d8c0f10055)) (q (w 0x15fc57f45b3848e 0x260e11a89828dff 0xd257fc09508c9 0x47c4314bdf8432) (w 0x2f8e371878697c3 0xe141c383c50669 0x1f4c2fb878697cb 0x86c2da4be78f3e)))))) (q (q (q (q (q (w 0xff4063893297d3 0x31e2048343064a 0x192e37c88cf0c95 0xd1c1a286a513a1) (w 0x265620489950ba2 0x9b25f5c0f90575 0x2c3449c4bed8312 0x2a644de4b0d825e)) (q (w 0x2fbe04584649533 0x12a407a83c90999 0x100a5f8c2b90962 0x13321efc3df077e) (w 0x12c425480f5078e 0x57441d43c787be 0x14342954bf3881a 0x2fde5f0860a97eb))) (q (q (w 0x13325fcc04b01b9 0x3d406e4bfb804a 0xb9a5fec4b10952 0x58c3c64bff823e) (w 0x300e1e183a89803 0x28f2602c3eb11b1 0x232c0054c078252 0x8f41324c0981ae)) (q (w 0x47c02a426585a2 0x30360b788e49817 0x1254247810d1655 0xfe4191836a821b) (w 0x6f60de8a4887f3 0x24da24ac35508c5 0x4645fc4a498a1a 0x2fe604982749657)))) (q (q (q (w 0x186402e80c30089 0x279422b40458c36 0x21b202ec3431202 0x2742061c84b0ede) (w 0x8540e949e5857e 0x130c25741d38aea 0x30464d088e4981f 0x17542a38219032d)) (q (w 0x6841788252832f 0x20cc33c869904be 0x58c297870f0e32 0x28ca609c1790a1a) (w 0x11c04b4a338246 0x305e07a8b2a982b 0x109425888890952 0x151a60dc3e91833))) (q (q (w 0x25a5f0c27117c2 0x3076231846b08ea 0xe0c1bf847f0031 0x10a404b4c1f8a9e) (w 0x308e16588149843 0x13cc612c4f50069 0x30a60fc816a984f 0x30ae26284c30055)) (q (w 0x59443781e904a5 0x3ac1dd861e83d3 0x30b612982570a5e 0xd2617c5250015) (w 0xa7a618c5950b2e 0x5c458e4c33838a 0x138c4e74171847e 0x273e0c982ee847f))))) (q (q (q (q (w 0xd21c7c38f0c69 0xeb42a341cd839a 0x2ade1138ab6875b 0x261a311c6230ed1) (w 0x261e25a832514ce 0x299e23c85551415 0x17d261ac1850015 0x30de2ad847904f2)) (q (w 0x6261cc46f1135 0x94a61dc27b04f2 0x2a61ec2f5119e 0xaa61fc42b085a) (w 0x310625480d3073e 0x12aa621c41f124e 0x12d44984c419882 0x63413849318816))) (q (q (w 0x311e2cf8034988b 0x5240d74c498b42 0x16bc01a4c4b829e 0x9b2627c5ad189b) (w 0x21fa628c19505c6 0x147c005487f801e 0x6c40f9822e98a7 0x184c3054c558366)) (q (w 0x166c2ce803498af 0x169c2d2803498b3 0xe061f1838098b7 0x31761f7812310b5) (w 0x317e16c82db0069 0x2a630c095189d 0x2241394c6386b6 0xd4c40e4c6585ca)))) (q (q (q (w 0x624139481d8aa6 0x1124386806c98cf 0x31ae172803498d3 0x57430a4c6d85c6) (w 0x1256236849498df 0x16b4638cc6d0c15 0x31d627c8c4c98e7 0x91c01a819517f1)) (q (w 0x191e259864697f3 0x1d3e3c3874f1025 0xa9c51981f103a9 0x2bc20f8c11d0486) (w 0xbe263bc9d50af2 0x4bc59b4c07980e 0x15c39b4b37825a 0x27f42574c798896))) (q (q (w 0x10da63dc41f1606 0x21c454d843d17e6 0x2a6628a8a9897e7 0x23925cfc42b173d) (w 0x13145014c7d9062 0x464025809e98ff 0x47c08c82a69903 0x204c446880c9907)) (q (w 0x2e0c643c817190b 0x12a2644c31b0572 0x13cc645c41f07d2 0x8d40844c899912) (w 0x323620f85d88213 0x2ef2647c6290e31 0x156c2e9829b0336 0xa425484ad0a9e))))))))) (q (q (q (q (q (q (q (q (w 0xcc19a82b90666 0x13cc64482dd0492 0x2ef62798c8b0012 0x32263f689550fd5) (w 0x204c40d8ac91019 0x324628788529917 0x12a4649c4cf1915 0x2e6c4064c959706)) (q (w 0x5644098817192f 0xa6c264854502ae 0x174c5c18249095a 0xc6c5de82b9192a) (w 0xc6c15c8b831926 0x17f440c4c93977a 0x211c448875b0bba 0x14842ec4c998e1e))) (q (q (w 0x2ef418d8c949937 0x3222649cc93083e 0xc6c6434c8989b6 0x324e64983a3192b) (w 0x2012264cb830991 0x188e40d880d0c46 0x21b264ec2490bb1 0x20342bc852b11da)) (q (w 0x23b6409881b0fe2 0x153c2644c9f93fe 0x2ef400482b90666 0x66c0ab4ca19926) (w 0x201406189008337 0x328e40d87f1101a 0x3296019823103f9 0x329e40d84db0fe1)))) (q (q (q (w 0x1e7c3d982351825 0x26146524c13900a 0xcc4015855b130b 0xa6c00484a90736) (w 0x107c581829101a6 0x32961248c931942 0xaa651cca30fa5 0x328c2ad832f130a)) (q (w 0x329427683e71706 0xa44069829b177a 0x328420f8c9b1606 0x20624c2c2491926) (w 0x14dc402481990a6 0x206c5da8bbd9096 0x92415e815702de 0x23ac40c4bb593fe))) (q (q (w 0x12b414d8bb502b2 0x174c5c189ff057a 0xc6c199854b1696 0x244c282b90b3e) (w 0x1554199481987de 0x20664c280091032 0x206c475c5e5102d 0x26142cf8bb5857a)) (q (w 0x32862ee88169927 0x23162ff876d118a 0x329640d84cf057a 0x1f4c3f888ff1009) (w 0x206c2ff876d133e 0x15244ff8555057a 0x12a427684cf1706 0xcc41e0859f083e))))) (q (q (q (q (w 0x26140048c930aaa 0x13cc25648199032 0xae401380dd05da 0xc40048005066a) (w 0x1e124c2c8190066 0x1fb2649c7df116e 0x1e12654c7df0812 0x1ba655c7c10dc6)) (q (w 0x2ee05d80bd01ee 0x203207bc0090661 0x111a656c81312aa 0x3c407b8caf86f6) (w 0x12a4581839b01ba 0x2064018800509e6 0x1f1207bc985083e 0x3c406e4985913e))) (q (q (w 0x32ce01982ec9963 0x206407b8cb58062 0x48c08d84ac81ef 0x3dc15c885b1033) (w 0x224e449881a996f 0x204a65cc817099e 0x32b265dc80d0af2 0x206c2ff876d0e26)) (q (w 0x32fe1708034997b 0x72c0ab4cc185be 0x331665783309987 0x9a613486110be5) (w 0x331e091811b124d 0x20344028b730fe1 0x1f402e4b738fa6 0x20143f887870f66)))) (q (q (q (w 0x216a02ec7d3101a 0x3de07b8cb7198e 0xcca65bc2491935 0x1bf2664c3730612) (w 0x1bf61998337000e 0x1f14665c6f90f3d 0x9a422d84fc999b 0x204a134c02f0066)) (q (w 0x17624a9c80d12a6 0x32c2667c00b061a 0x231440d4cb18092 0x203428788ec918b) (w 0x13cc61f84a891db 0x206417682b9006a 0x334607b821b0572 0x12bc06d8299199d))) (q (q (w 0x334415c80f7187e 0x334e14c85d899a3 0x331266ac16903f9 0x107c25483c10616) (w 0x334463d811b1962 0x12c04c4cc58c12 0x3366184835e99af 0x331466dc21b05d9)) (q (w 0x2a662ccd1198e 0x13b401a4cdd8126 0x3386185800a99bf 0x333a462c2bd1189) (w 0x31ec06d8299083e 0x33166688cc501ee 0x25e2667c03305cd 0x8dc4cb49798a2a)))))) (q (q (q (q (q (w 0x334606287c4932f 0x11ac231847715bd 0x2e562168b9499c7 0x12a21f3c03507ce) (w 0x2d2a672c84919c2 0x206410d8035187e 0x32c465748198572 0x107c25484ab1562)) (q (w 0x107c4178034995f 0x3dc6628819198e 0x206466382ed0436 0x12aa40cc21b01ee) (w 0x20be08d800b085a 0x331e2aa854f0b71 0x2a673c3ef0069 0x33ae5cf8ce99092))) (q (q (w 0x3de40c8cc501ee 0x2a40cc4f30069 0x317407b4cc58656 0x3d408d80dc81ef) (w 0x33be388895299db 0x1f8c3f88ba9102d 0x33b421584b09753 0x33c615c8923000e)) (q (w 0x17743f089890fdd 0x1c5c42386270eb6 0x13cc63689e299e7 0x33d62158009000e) (w 0x13f4233826b0bb1 0xbb417481230066 0x33d667a81230856 0x13f2135c26b05d1)))) (q (q (q (w 0x33d42584cb39966 0x1c215837b19da 0x33244918b97066e 0x332607b83c90572) (w 0x12c267aca8d0bb1 0x33de018811b13fa 0xd267ccced0961 0x149c67c4cfb99ee)) (q (w 0xb9c67a85ad07d2 0x205c67788a899eb 0x86c67a8cfa99fb 0x332420f8cf701ee) (w 0x1c1858cf899eb 0x332420f80f719ea 0x204c36f879e99eb 0x1b7e3e287b3100a))) (q (q (w 0x33e267ac60919e9 0x107c5588331000e 0x33d467b82ec99f7 0x33fe10d8cc9083e) (w 0x33fc2678cf51189 0x2e441358c8c918b 0x23142338cf50aaa 0x2a84664841f087e)) (q (w 0xba2135c0f70792 0x119c01a826b04d2 0x107c1e48aa109da 0x3dc67a8cc9087e) (w 0x32cc4628cff0246 0x9a667a8cff0246 0x9ae09184ed10b5 0x23161e48cfb066d))))) (q (q (q (q (w 0xd2659c59304d1 0xb941718cc98b52 0x33ee02a800a99eb 0x205c3c382ab1185) (w 0x2ffc08a80b70f8a 0x230e15e821b05ce 0x2ffe3e282ab0dbd 0x33d4461855b0a9e)) (q (w 0x110c1be837b1966 0x3dc13488c519e2 0x2c12380549187 0x336c553811f0236) (w 0x110c19588c305d2 0x3dc4628cf1083e 0x31b4173426984d2 0x48c176812309e6))) (q (q (w 0x2a134c2690436 0x240440242e982ae 0xbb640687d30fe2 0x1fc2461ccb506c1) (w 0x1f1a462c7e30812 0xe9467c4cb3913e 0x1eea65ac42b000e 0xfbc2dc4cf190da)) (q (w 0xa5c14781fc99f3 0x15d41d185b8851f 0x3da14bc21b0392 0x13bc51a4cff9246) (w 0x152c2ac8c129a03 0x8c414785d89a07 0x27fc67e428f85be 0x341e2a98cc91a0b)))) (q (q (q (w 0xb7416f8d03051e 0x14fc2af428f85c2 0xa3c6818d071a13 0xa3e16e82e105be) (w 0x341c6848c9d02d1 0xc6c198828f1a06 0xb7c615841f0792 0x33fc13482e105ba)) (q (w 0x218c680428f81ee 0x340e124816899ff 0x2942147c28f1769 0x206c6458cfd09b6) (w 0x2ed6124800a94a3 0x33da683cb810bb1 0x15641984cf78246 0x342e2fe881a9a13))) (q (q (w 0x311e16f82e1188d 0x12c2686c1c90ae9 0xaf46238cb919a6 0xc34185842b04d2) (w 0xb7c40c4cb9851e 0x16fc4094819994a 0x329629587110e76 0x10ac67b881917e1)) (q (w 0xd240cc269051e 0x343e16f8cd38b5a 0x9ae215826b08c5 0xa6c258812319cd) (w 0xc2c21585750436 0x32646444ce7861a 0x343c1358c8b1036 0x206421f832b0aba))))))) (q (q (q (q (q (q (w 0x3dc15e831b1972 0x10ac6738cf70612 0x1fb2135c269051e 0x1554198428f9926) (w 0x33bc3b58d0a9033 0x304a644c9ff057a 0x156c2a78c8905ba 0x2064134831b0662)) (q (w 0x322607b83c904d6 0x30e2649c2990961 0xb846644c9999be 0x23dc0054cb985be) (w 0x86c66383ef11ef 0xe8c62f8c12998f 0x32e414b8525198e 0x107c615855b0a9e))) (q (q (w 0x9a418d83350662 0x3dc1e4826b1032 0xfbc64940f79912 0xc2c10d80350bb2) (w 0x339c2158cf7061a 0x1e1a07bc26901ee 0xd2134c7c51286 0x167c4e1826b8b42)) (q (w 0xa5e55883310792 0x26c640b89b10f3d 0x15644e1c9ff0636 0xa5e2cc82971913) (w 0x12a4657803113f9 0x26c64ff89b09927 0xccc2a58caf8ab2 0xa5e18d8297083e)))) (q (q (q (w 0x23ac663c2c50f89 0xcc41e484a891d7 0x23ac40d4cdf9562 0x143c2974297852e) (w 0x1eca475c7bf1802 0x17ea673c7c505a2 0x233440b4cef9122 0x343e2678d0b9036)) (q (w 0x32c2688c19504e9 0xb443d34d13823a 0x201449987d29a2b 0x164c14b4d178fe2) (w 0x346e07b85c49a33 0x12ba68ec5910ac5 0x30ba68fc4a91a26 0x348623385d90126))) (q (q (w 0x1f0c60088870f79 0x152c18d8887913e 0x300668c82971a3a 0x34241e0860f1861) (w 0x221a600c2971802 0xf241988d090a96 0x300668c831b1802 0x152c2ac8593110d)) (q (w 0xc6c600841f0666 0x221e64a8297852e 0x111a600c3e913f9 0x324e6498c7b1a26) (w 0x15d430781cd03a5 0x248c19a82b90052 0x2612689c51d0b4a 0x221c14b855f0b46))))) (q (q (q (q (w 0x169c08e80349a33 0x2ac41988cdf181e 0x344e2a985a51a26 0x348e14b80f718ad) (w 0x55a692c13116d5 0x286440d4d2782ce 0x226c40b8a198fe2 0x15745f8837306f6)) (q (w 0x221c68c8d131a46 0x22dc3c34373852e 0x309a45bc7f10fc6 0xdcc4438d138b56) (w 0x1eaa1b9c3731a1e 0x15d23a8c7bd0ea2 0xfbc25647ab842a 0x261268cc0dd039a))) (q (q (w 0x315a691c5a30aa6 0xc469185b909ea 0x15d43d581d31a32 0xccc15c80270052) (w 0x107c2168923066a 0x3dc44383730ba6 0x8f435141d3852e 0x1e9a1b9c409052f)) (q (w 0xafc3d746a3857e 0x175c4fd8c3e910f 0x175c0c782749a33 0x34a6068802a9a47) (w 0x78e2e081e30b79 0x2a695cc010959 0x6aa691c0351a46 0xba2141c01b0506)))) (q (q (q (w 0x7360e682e997be 0x33c25a5c3a31695 0x1fcc3f24cf193b2 0x48408c84ac8fe7) (w 0x34be16287bc9a5b 0x1f1a456c4251159 0x12c0054a6194c2 0x34c606287be8097)) (q (w 0xd82699c0c50f81 0xb143db4d3587d6 0x9b405582749a6f 0x204c4ed87d28157) (w 0xd824edc8050fe2 0x282269ccd0107da 0x88c3f84a0982f2 0x27aa111c7c51036))) (q (q (w 0x27ae2eb84af0c1e 0x204c3cf8af112a5 0x1be269dc9ff1976 0x1e7c2868163112e) (w 0x225e2ad87c5100a 0x34f60e9831b0666 0x225a69fc5ab0069 0x14244bc1d30636)) (q (w 0x13cc3b180350b56 0x337c0138c0f09ea 0x225c20f8ab10662 0x14fc2ec48979a7a) (w 0x9c1e4841f13d6 0x153c55883310666 0x32c244bc1d3112e 0x347c63d89fd0062)))))) (q (q (q (q (q (w 0x156c4c249eb883e 0x225c0e98333181f 0x1e7c5db87b29963 0x225c4c24d3d900a) (w 0x111a6a0c1d30ab6 0x12a26a1c41f1a3e 0x107c6a1846f0e9a 0x350455883310792)) (q (w 0x35060e98cb1112e 0x1423a5c0330e95 0x183c3b184fd0b2a 0x350c23784a9095e) (w 0x206455880270792 0x107c44b8d410aaa 0x262658c1d31962 0x31dc3c64d2d9a5a))) (q (q (w 0x34c644f8d311a66 0x74c65885511309 0x1eac2dc41d3912e 0x34ce5c1800a9963) (w 0x2032661ccc30069 0x13d46954d418a1e 0x2dcc40b4d2b81b2 0x35160e882a69a87)) (q (w 0x1eba6a3c7290ad1 0x25ec4064c239846 0x8d4576497b8f3e 0xc6c6998c8695db) (w 0x321e15c842d03a6 0x352620f83330a96 0x1e7a643c41f190d 0x32241994d4b82c6)))) (q (q (q (w 0x34cc6a48c87083e 0x107c15c842d03a6 0x32262a78332990f 0x182c27989fb0b69) (w 0x276c47c82ec93f7 0x203442f828e9a67 0x1c3c38b87270c4e 0xa7c29580bf036e)) (q (w 0x27ec2f482bb0262 0x175c2e98cbb0016 0x107c216806f084a 0xc6c69589ff02da) (w 0x9c64481d301ee 0xdf41bd83350052 0x107c199855b0aaa 0x1324005406f990e))) (q (q (w 0x155415c842d03a6 0x321c644806f0666 0x2e0c61f406f883e 0x74c20f82b900de) (w 0x330c0c8803480df 0x2c1f782490a42 0x2e5430784a902da 0xccc15c80290aa6)) (q (w 0x64603781d3066a 0x2a147c8b90bf5 0x64463d80db196e 0x32420c8c06f03a6) (w 0x92c2ec44c99a96 0x1bc45cc00b0e4f 0x27ee0c881d30a3a 0x347263dcb950015))))) (q (q (q (q (w 0xa9a643c54b0a9a 0x9240e8803501b2 0x6442d285a713f6 0x1eb20c8c1d301ee) (w 0x34c01549fb8596 0x322625484ab0782 0x339468ec77518f5 0x309a695c1d300de)) (q (w 0xc6c6424d498b42 0x9b40d481569a9b 0x352c29741a9830a 0xc6c6578cde9a9f) (w 0x32be64a819100de 0xaea4e1c1911385 0x32bc3ba84af01a6 0x342401481d300de))) (q (q (w 0x350a6a8cc951386 0xa7c0e5803509da 0x3dc4e185591aa2 0x32540c88d2b0492) (w 0x74c65787750c1e 0x30bc174419180de 0x364424885503f2 0x2ed414f42e98392)) (q (w 0x31041d181c905d2 0x3dc42484a90956 0xba60c8806f03a6 0x35124e1c12100a9) (w 0xa542ba4c2f8492 0x270c1f34caf895e 0x73c01580f90016 0x30bc5bf82a70392)))) (q (q (q (w 0xa821f3ccaf094a 0x270e63d84a516fe 0x34ae17481d301ee 0x34ac509c2491425) (w 0x34ae0c881d301ee 0x15ce2ea84a50ae5 0x12946174d4598f6 0xf041f344a59706)) (q (w 0x12946958d45195e 0x1bc0e980f705d2 0x2ecc2ba41918322 0x74c50989c285d3) (w 0x3dc5098ce901ee 0x15cc45c43c183a6 0x3dc0e984a500de 0x3dc0e984a518f6))) (q (q (w 0x2c29281cc87cf 0x215406c81f90746 0x212425484ab1882 0x1bc0e983c107ce) (w 0xf060aa85d8839b 0x1dd463d8249053e 0x32241248c3287cf 0x74c07b83e719ca)) (q (w 0x66a1f3c1cd00de 0x1c4c4a9419b93e2 0x206c252c5fb0eda 0x28dc19848b993fe) (w 0x2ae0558c129387 0xdec2ad844716e2 0xcd24e1c31b1386 0x17640a889c3146e)))))))) (q (q (q (q (q (q (q (w 0x64407b8d1d1936 0x12bc14980d3172a 0xf9c03781cd0eea 0x54405549c383a6) (w 0x156c223819b16e2 0xcc66f82b906f6 0x27f414a8c9b03f2 0x12ac6728c8910aa)) (q (w 0xf9c4e188490952 0x74c07b831b039a 0x2b92037c19100de 0x1eac01a40ab846a) (w 0x646215860f1696 0x20320cdc90f0f65 0x7362a688170992 0x343c30784f304d5))) (q (q (w 0x3254037842b0616 0x1bc185830d0322 0xae610a81d4852b 0x205a1bdc50f1725) (w 0x212c52742238446 0x10ac14a84a887cf 0x12ba14ac06f0616 0x268448044c98dfa)) (q (w 0x1f4c40287f1198e 0x155c609454d901a 0xa544f8831b0a92 0x1bf6037842b061a) (w 0x215619b80271565 0x324a2a6c54d1035 0xc2c18681910dfa 0x15324d0c06f0856)))) (q (q (q (w 0x133c4d0846f1a92 0x64437e85490aaa 0x1bc1858295061a 0x1db438988ea9343) (w 0x2152475c5fb113e 0x155421580071342 0x1bc18586fd052a 0x1f745b087828dfb)) (q (w 0x1f363e687990fd6 0x21563ac878f0f31 0xa4c681820f03f9 0x22e24d0c1c30bb2) (w 0xcb401589a10aa2 0x206a196c30d0636 0x1c4c42a48b99a7a 0x206a42accbb0eda))) (q (q (w 0x215642a89a18bf6 0x154465149c3899e 0x1f8a527c55b1427 0x2ace40687d306f6) (w 0x293c4e1c31b1385 0x10ac307803509da 0x153c69d4a4f8616 0x32f45598c229697)) (q (w 0x9e45f64b619976 0x270c2ad8b610486 0x3dc18d8a4f065a 0x133c1868191052a) (w 0x10ac25780d30dfa 0x34ca196c06f0616 0x13fc3c349c38aa2 0x293e3e987e30f3e))))) (q (q (q (q (w 0xc6c5a585af0ac1 0x2d2c2ad89c29697 0x13cc4e1c4ef006a 0x64414a831b065a) (w 0x10ac30786fd061a 0x206a196c06f0616 0x1d8c63f8a131a62 0x16da3b1c4af1a3e)) (q (w 0x13c464c4a1387de 0x1c19587629697 0xd23b1c30b0856 0x23b45b0c4ed09e2) (w 0xbc26448ed8636 0x32ec55988128993 0x1d8c60784c89567 0x64414a842b11da))) (q (q (w 0x1bf4037830b061a 0x13d44e1432d865a 0xa5418d832d09e6 0x1bc185830d0322) (w 0x9ec69641918dfa 0xc2c0c884a8852b 0xa9a037c06f0856 0x2bd20c8c249038a)) (q (w 0x30ac0e2c19116fe 0x74c1e48335093a 0x343a196c06f01ee 0x1eac1f7803509ea) (w 0xcb4037849b061a 0x1bf61f784fc8993 0x309a3b1cd491a1d 0x133c64588ed8b5e)))) (q (q (q (w 0x132418d87630aba 0x2ea2196c32d0656 0x1bc19684b30636 0xcb42778d0a865b) (w 0x2b2c3de432d899e 0x227c67887b70f76 0x133c41e81c91966 0x30ac2ab88190a92)) (q (w 0xcb41e48555066e 0x27c460944c980de 0xc6c264854d0ec7 0x2e442a48499099e) (w 0xcb41e485550aae 0x23ac40d44c980de 0x13c464c87ab0ec6 0x2e4419b8d490992))) (q (q (w 0x15542ab85491542 0x126426783c90636 0x1266196806f0936 0x3dc264c1c503a5) (w 0x1d322a6c06f093a 0x2694409474d8932 0x33c43b8870b0fa6 0x1e845e487889033)) (q (w 0x206640c88150faa 0x13f40908117016e 0x12cc41e83ef0392 0x110c21f8499099e) (w 0xcb43a68551003a 0x1bc615854d0656 0x15363a584991426 0x153419b854f19f1)))))) (q (q (q (q (q (w 0xcb403783c90e96 0x9f405c454d8932 0x133c2b08b0100ba 0x2bd412582430e62) (w 0x92c2ea8d0d198a 0x34ca398caf50322 0x225c19580350b56 0x127424d831b0e62)) (q (w 0xcb427a84f301ee 0x30ac22184c5087e 0x1cc624c854d00de 0x204c3a6cbc90f0d) (w 0x1cc2475c7d30f3e 0x153427984f5189a 0x1f8c4c487f08e63 0x32ec29587170c4e))) (q (q (w 0x153c01a87ab13fe 0xc6c3988b97066e 0x1bc24d83c90966 0x13d4279832d0932) (w 0x2774384454d8a9a 0x1e4c4d283fd044e 0x1f72398c7ed0f92 0x12923c8c79118ee)) (q (w 0x129640d89ff099e 0x1eac252855110a9 0xc6c5508b911696 0x126424d84cf0792) (w 0x1bc196854d09de 0x129419584c8894b 0x1bc24e80f71856 0x13264268a08894b)))) (q (q (q (w 0x129403783c9066d 0x2e5c6588d3a8f93 0x12943e4855b0a9e 0x12642a684ef09da) (w 0x1bc24d83c90636 0x153c19b432d865a 0x15d425081c48933 0x36c00544a59856)) (q (w 0x17542928af50a9b 0x129661581c9094a 0x64457a824b19c1 0x12944d847c98962) (w 0x3dc18d81d31a12 0x88a42ac06f0792 0x350c186830b1a1a 0x1bc61588550656))) (q (q (w 0x2154550846290ab 0x10fc20f832d0792 0x1294682485580de 0x21542ae832b03a6) (w 0x215603780f70636 0x315c42a832d1a35 0x215619680f710aa 0x107c18d87631309)) (q (w 0xf242aa85571722 0x20f23b1c85500de 0x327c61584a50392 0x30e43b180f70636) (w 0xcb403783c91542 0x32c465144a590aa 0xcac25880dd0062 0x74c003830b061a))))) (q (q (q (q (w 0x1d8c262841f094a 0x1bc1e48aa11872 0x34ca252c855065a 0x2ac45c884b105d2) (w 0x9bc60947638636 0x4c405f8cd7176a 0x156c0e280db01b2 0xc6c3b1837d0656)) (q (w 0x110c262843f083e 0x182c2f485c51856 0x2a8461c84a501ee 0x2154196806f0792) (w 0x275c47c89da838b 0x1fc43e9880506fb 0x30e40e288970656 0x215425285c51542))) (q (q (w 0x1bc1e480f70636 0xcb45f841c5865a 0x1bc1e483350856 0x7320e2c1c5066b) (w 0x7360e2831b190e 0x2b6a252cd0d14a1 0x36c0e684a5061a 0x118c615831b0962)) (q (w 0x1bc1e48aa1087e 0xcd420f81c5065a 0x73425087c8839b 0x3dc19a841f1856) (w 0x88a0e6c06f065a 0x2cac00380dd115a 0x10ac18584b101ea 0x7340e983c91542)))) (q (q (q (w 0x12c20e6c32d00de 0x10ac0e9c03501b2 0x182c2e286128447 0x3de07b832d039a) (w 0x20340e6c50f1949 0xa7465d81fd043a 0xc6c1748d030526 0x12c461585510a92)) (q (w 0x2e442ec8ab1065a 0xf2424c841f0a9e 0xa4e0e280f700de 0x15242598ca71031) (w 0x44405b8aa11872 0x10fc198800701ba 0x12c41498b2b0886 0x131420f8ab1065a))) (q (q (w 0x7403783c90932 0x71407b854f0aa2 0x204c11381cc80df 0x168c65d880d0f3e) (w 0x15442a4831b00de 0xaea037c1c501ee 0x4243d940f783f2 0x426402879f102e)) (q (w 0xd20e6c02917f5 0x2bd461542938742 0xba65d7846a853b 0xa9a185c21b1451) (w 0xd3c005432d8bae 0x3f41e184cc866b 0x2bd415084b11856 0x20321a7c0db1092))))))) (q (q (q (q (q (q (w 0xce44de4499937a 0x34c1ce802a894b 0xe7621584ab0952 0x16e23b1c3510631) (w 0x7440ab83a30432 0xfb465847c99706 0x2e6240cc3a50632 0x36401a48558496)) (q (w 0xa641d084b0912f 0x1f4c1a187f091f3 0x270e1d48b949363 0x29124eecc2b124d) (w 0x1192509c9dd1856 0x106a1bbc46b06ee 0x267c4de441b8006 0x28a65d183dd0e7a))) (q (q (w 0x16f2522c5170a69 0x2a528c80914d2 0x28d2534c09306a2 0x1af41944a3588da) (w 0x29ec48f8b469543 0x17f41ee810f15b2 0x1d4c4488755119a 0x212c0b985350a6e)) (q (w 0x212c5b385df0eb6 0x1c4429783210eb6 0x2b2e0b185df0eaa 0xf7422883030691) (w 0x114409e86b888a3 0x190433586c30302 0xf74166810f005a 0x22444de85fd0e2a)))) (q (q (q (w 0x1d543ad87531096 0x2c9a228c5df18fa 0x4b428446c387b6 0x26b40e24adb8f3a) (w 0xef429541c58636 0x5de0bb88e4935b 0x29237ac5230de9 0xffc28440a580e6)) (q (w 0x14241d98bf49603 0x1d54388812f1786 0x2b2a1d9c75d0e16 0xffa565c7e30a1a) (w 0x2b2c3cf4b478dae 0x2d2e1ea85349597 0x329a565cacb1009 0x14d419c84cf146a))) (q (q (w 0x212c28685631596 0x233440285dd0eb6 0x148c1d287628ac7 0x28d66158c428ec7) (w 0x20941ff81290a09 0x20941ff81269597 0x49e011861b0db6 0xd236dc24b069d)) (q (w 0x22d415384f1039e 0x109406d824b069e 0xf5436c8aca96ff 0x205a565c5010c36) (w 0xedc1b845638ac6 0x5bc63e4b978022 0x59c12481571733 0x30346934ba38a4a))))) (q (q (q (q (w 0x72400585250492 0x7345cf8849100a 0x225c2e984b09753 0xe7c2ba85950b2e) (w 0x16542cb8222912f 0x21545da4597874a 0x2ece06980fd054a 0x165c5d988970999)) (q (w 0x302c01a4897899e 0x2c5d9c24b069e 0x3ec06984b10746 0x2fee2128ca6976b) (w 0x2ed4266839f11ed 0x225c0e881cf17f6 0x310244bc4cf0b2e 0x212c5d4889717f6))) (q (q (w 0x158c26785dd0eb6 0x1ac0ce8282912f 0x86c6188bb305b6 0x215425881f90746) (w 0x2c06d824b069e 0x8b40e4841f0b2e 0x7245d184cf146a 0x225c40284cf146a)) (q (w 0x1f8a0cec5630ab2 0xd3e40287d31492 0x165e2ee87550e22 0x6742bb8589146a) (w 0x67626785630ab2 0x2e5a44bc01106e1 0x18b421e858500ca 0x226451686cb0e66)))) (q (q (q (w 0x103c206861d05a6 0x22ac0ae87550eb6 0x1434192897f0bba 0x103640287d30fc6) (w 0x12ac2548b2b05d1 0x15640e68ca7084a 0x940ce84cf0ac6 0xe944dc8318881f)) (q (w 0x2a340d447338a46 0x71c2fe82bd19ce 0x20b43d941a98a4a 0x230c0d341c78f8a) (w 0x71c049824708d6 0x224439981a90016 0x17743ad87531096 0x107c4028ca70a1a))) (q (q (w 0x133c2b18559081e 0x2ca20d3c06f033a 0x2774254839f0b62 0x16120d4c41f1856) (w 0x18ac16983bd0e5e 0x79c11b815d081a 0x1d543a98711069e 0x1f14286897f0bba)) (q (w 0x6a440287d30fc6 0x158c2ac819f0b76 0x1bc0ce8565099e 0x2ac4594419d834e) (w 0x30ac4ee84a901e2 0x158c2ac8597083e 0x161c2c48577099e 0x77429640f1833a)))))) (q (q (q (q (q (w 0x60416882070afe 0x1b4433483b10276 0xcf408786410cfa 0x17f410583dd15b2) (w 0x212c4488769137a 0x1d6c3a987110e52 0x20343e985dd0eaa 0x15640cf8485100a)) (q (w 0x3c607889ff0ac6 0x10f421b806712b5 0x1c4444c8bf28277 0x2eb4141419d864a) (w 0x3c60788816834f 0x17ea0d4c2510875 0x2f4a078c8a701e2 0x3c440b41c7848a))) (q (q (w 0x79e060899681e3 0x1c4435c8a970a5d 0x6744ae86b88417 0x1c9a0cec23702ba) (w 0x10cc35c42d18a4e 0x12b219ec7110d22 0x8dc315434f8716 0xf7610982a08763)) (q (w 0x18f436c81291601 0x206a206c6330c36 0x27643e240f181e2 0xc2e0fc830a881f) (w 0x1d8c00581350301 0x109440686db0cd6 0xaf416582cd005a 0x2c842708ca708a2)))) (q (q (q (w 0x14341b385fb0bca 0x103c2fd84cf18fa 0x1d4c3888891038a 0x67c28685dd0eaa) (w 0x157c2ae8817100a 0x1112078c81b01e2 0x2964428413588f6 0x14aa219c409081f)) (q (w 0x1146286886f0c7e 0x17f2256c5cf100d 0x17c31f45638d6a 0x18f416481808b0f) (w 0x14a421d45898cca 0x165e5b2825705a6 0x18ca2d8cb690c29 0x165c31945e58562))) (q (q (w 0x80c2df45978b02 0x80e425873f11ca 0x1bd2332c3250fa5 0x164c078466b8856) (w 0x1b661bb82e88d6b 0x1f4a37ac12f16c5 0x187a397c80511fe 0x1b6425847338afa)) (q (w 0x1b66277811f0236 0x167c2e285a1006a 0x20b620f876389de 0x17743ad884b0e5d) (w 0x27fc078882d0fe2 0x1564665482d8d6a 0x17743aa8691105a 0x10943b1482d8f8a))))) (q (q (q (q (w 0x2a5407f826a8ec7 0x9045b381610b3e 0x1564315887d0f3e 0x1d8c3f8872f0812) (w 0x20143e2880d0fc6 0x1d6c3a988991096 0x3c441685dd0eaa 0x278a0b0c6b513fe)) (q (w 0x9060038009062e 0x1ecc3f886f50f0d 0xa7624e829c84d7 0x5840788c470b89) (w 0x58640b80f11a92 0x12c22acc24b0539 0x44401a45c58786 0x1ad621686da8c57))) (q (q (w 0x1bd617086db8016 0xd0c504884d12bd 0x20b664b88128e5f 0x1fc43d984090e89) (w 0x184a3a2c7c50fc6 0x5c4c9484d82c2 0x19b633686d490a3 0x160c4b881df0b7d)) (q (w 0x47c05e4045808a 0x8f44f240bd822a 0x218c60d803483bf 0x230e10d84250db2) (w 0x1ea459382ff0379 0x1ca439f85670ad2 0xdc67e87550eb6 0x12a407a80dd0bba)))) (q (q (q (w 0xfa465d880d0962 0x121401883d10b52 0x6f620f87c51026 0x77a17fc46d1a01) (w 0xbfc3f88347068a 0x212c41985350672 0x2014286875b0ea6 0x6f463887b30bba)) (q (w 0x584426855d01e2 0x6f6402850d0f8a 0x9740c0866d164d 0x1d1410181370ace) (w 0x32ec4068cad1832 0x12141e885a907d2 0x14d419c88e51026 0x182a0efc50d1096))) (q (q (w 0x11441242ff9186 0xd144278a2b09ba 0xbfc3f88409068e 0x1ecc11e899902fe) (w 0x239429a81df18e2 0x1cfc42586ed0f52 0x1d4c3af87110e52 0x1f8c2ee87550eb6)) (q (w 0x20143e2850d037a 0x157c0cf80f11026 0x159a022c84d02c2 0xfb460d40f18a2a) (w 0x77e28a83b0837b 0x1576018802f0b69 0xfb41f483190015 0xee61dc89ac8abf)))))))))) (q (q (q (q (q (w 0x19b63d389390eed 0x1982426c3390cd5 0xbd417b82010202 0x80604880348203) (w 0x1c1d080dd0961 0xc466740dd8062 0x19861f483a88743 0x200465481df1011)) (q (w 0x230e679845083bf 0xd3a47bc0670b0d 0x1cb44cb80f10182 0x8dc2e8863b0d0e) (w 0x11602288168183 0x2a6a1a7c2bf0dc5 0x2be441286ff0f3a 0xb0c38786e1068e))) (q (q (w 0x3041d88a990582 0x3062bc850d046e 0x1a1e2548c170961 0x256e30581bd17d1) (w 0x1f4c3cf872f0f65 0x20143f889ff0f8a 0x167c2d0803505ca 0x1554306860b0ec6)) (q (w 0x1a1a397c0450aae 0x257e231895d975e 0x25a4bfcd150f71 0x257461c4993800e) (w 0x26124aec41f10d6 0x1cbe39780450aae 0x257e212895f08c9 0x227a0a2c1450015)))) (q (q (q (w 0x1f1439785930aae 0xc941be472f808a 0x269a1bec7f10fa6 0x269a4d6c98d0e36) (w 0xc943ea44c98992 0x1b642d4885a9373 0x257c2f3860b12b6 0x216e57e85348db3)) (q (w 0x1144af85e712b5 0x182c1d08be893cb 0x19ac06e83628743 0x28d61be87e286c7) (w 0x1b8a1e6c3cd0b1d 0x206c3c3858f998e 0x11dc524c7c50fc6 0x1cbc51a895f14b3))) (q (q (w 0x2a5e4c280450ab6 0x12ac2548baf19c5 0x25445604ad9884a 0xb0c16081a510fa) (w 0x30f433a884b0d5e 0x89c15586950d22 0x352c28682370df2 0x1f14409879f0fe2)) (q (w 0x2b0651a83670ab6 0x179c57cccf50c15 0x279602289e512be 0x2c2f482e31289) (w 0xd541a88bf7006a 0x11cc049809508c6 0x11421289e506ee 0x1143978ac106ef))))) (q (q (q (w 0x1cbc51a4945952e 0x5e43ca8b7893cb 0x156c3e2879f0f66 0x2514502804513ca) (w 0x109436c80448f2b 0x1b642ad8bfe8db3 0x2a5c4a287950db3 0x23a23cac72f008a)) (q (w 0x206c3f883430186 0xc744e840c38fa6 0x9643238508863b 0x16f40f18529166e) (w 0x1cf40e289db07f2 0x1c4434886cd0e16 0x216c38e8723133e 0x67c20f82ab13ae))) (q (q (w 0x8dc1a1850d0ac2 0x1e541fe87f10f8a 0x9663e9872f1026 0x5bc3c38c650069) (w 0x6844a885e90b56 0x19d435785a90c16 0x1a543488cbb057a 0x225411382ab187a)) (q (w 0x2ffc11b88130df2 0x26143e2879f1a96 0x11439782590ab6 0x1143ca895d04b3) (w 0x1fcc045181e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(17,224855228514332),(22,222656339492894),(34,9150634525731852083386),(37,106663500800151),(38,819753549076562071),(39,1004420378809008279),(40,128658296758419),(46,70730646913609996749176926),(52,10182981049200192692242),(55,129758010237125),(65,12617996332616565317663),(71,7010591510958326407315),(82,1261090910939324436),(85,486442641329258551),(93,65289816507423682427240584),(94,7969853728537095381128),(96,302207300037804950733141920710560034807842),(97,139652339662951),(98,11275329595),(99,4169428083102863499337),(100,9187519002281500098761),(102,1270064574820999191),(110,67103463608385938268831900),(112,9187519002281768575177),(114,12545227169837714227229),(115,175926021586973),(116,1531271707766693965),(118,193520354959381),(119,881516078029444208515036291092),(120,1630362445917511754),(123,12684927132),(128,435579043755315770397467999636953747382290),(131,103373488145590321424834580),(132,1117019163640266814),(134,7018411948854286449054533474811925),(147,58488303677168211638218353363164299289),(154,8117526774615044030617),(155,195720317820963),(157,102762089251000796739633186),(160,1585318751585804361),(161,124825206662251983023669283),(162,106663836426386),(173,69822948122649),(176,1117025214377279707),(184,1396185707164540963),(185,196819493920803),(187,196819493969961),(200,855786745148760218),(203,70126220825223339737153698),(205,210018935758942),(206,1032471614582876513919088033829),(211,2765594611086946122866445938797927947406966934),(212,12544168821175362150437),(221,1153058409979633848),(222,9408839397120100917434),(224,6369414459848860486064506487029797),(226,13135131245652913725538),(227,855785096552456355),(230,14832795821),(233,67103463608385388982788270),(239,1022611016633013156889496518715),(241,202317723467821),(242,175926021562405),(243,172633727942715),(244,1603450799047196717),(245,3137851),(247,1400997),(248,579423343010606505986220114079),(256,968387181260497043),(257,1914091971288031279),(258,96725281694003295951323168),(259,1342104577746755623),(261,15386354526009097224242),(262,15680011712221449371686),(267,69520023853916902279889046),(273,67103463590368790980288686),(287,38387195243446457565069385),(288,945867535265775798),(300,70428415494745583982690407),(305,1396146124410445846),(306,11437553315291882373142),(308,175934343938110),(309,1261125555622969364),(321,614078712491936917093268881560),(326,14462634706242028232770),(327,572019282331549744),(329,986399931912011934),(330,5050864751123136243077158024700050),(331,38386863152508585210470425),(334,67405768890801585246396594),(344,169328750338073),(347,1548474),(348,128654404575394),(356,170430141227039),(360,1053968770736283795),(361,213860716535842),(362,1540282755446251587),(363,210015244181551),(372,69521425950599286816833686),(373,1121514519010992287),(374,1612417324895879368),(383,633902377732333821681674674362),(386,1540282755446382662),(387,129660910084843282132140099),(389,8670811985642087882917),(394,70730351792736862132076698),(398,6287802019077125217254670468571186),(399,6896229738623997239905925789351954),(406,950363987530563738),(410,559615094194180651796669939858),(413,1477228511432826888),(414,1878054926387920932),(415,1477228511835529224),(422,6653437517734143567478510691098649),(423,46733204054041),(433,319903644713798186420075828836850340413596),(434,1035945575865442501),(438,12101392913613734617113),(441,38386863152510234477912089),(443,5172608730578448435384084707360951),(445,508966138702110793),(446,8855473100956046778453),(448,7969925795479599743112),(455,264946674347497482404600463388),(462,8191345281054673428652),(464,633902377990606257510365479094),(470,70126220951341722899071142),(472,227055728476219),(473,1697913690542153753),(474,1720444882483011646),(476,195719647174733),(480,115460667695267),(483,8855437074908613066961),(485,130307363242181),(486,131957301944492),(489,4685936919366223913033),(494,6936818042713390014618),(495,16107839691),(496,8560293671679284551816),(499,233657428959335),(505,66523809259540),(508,76775386764217276029157479),(518,7139685506862359799936136750923804),(519,572011035054719035),(521,139652272644191),(525,27204004159657837334904850),(535,981902380739748003),(537,4685914399168594092091),(552,13134568225871510077458),(556,9445854489604284637383),(586,8191322759759008489673),(588,196828285689926),(594,196825936912487),(598,169330495610909),(611,14832845012),(612,463924641648795689),(616,188022595969094),(627,21475319839),(628,12618144951404268347417),(639,382846103856685081),(649,963220717522024027257361907737),(653,1878059874593038386),(659,128658297348243),(669,1544791303614152742),(670,1612347497383510054),(678,986394983572717723),(684,67405768890801585246396563),(686,131957100691615),(687,8338874191051073274002),(689,69823149604896),(695,170428463505430),(697,71032767728592055201939643),(707,382843903960907797),(708,963211045525130762520407367714),(709,16108069098),(710,981901272838471763),(711,837739355384012825),(715,6896781870461943915546205235675156),(728,321051448387298352630479249333389951625947232837320722),(729,968378385838825619),(737,1657386792527724585),(738,8191349784655307579546),(744,237501088940082),(754,14316060551669243805721),(758,616564566319127896384810942600),(763,1153058407294771353),(775,990912328639266975),(778,213859441066002),(779,3984938119419493122068),(780,216058464321554),(781,216059135492124),(782,218257487577106),(783,217708402933788),(784,423388948346871833),(785,1144042963648364582),(786,3615976216347537866788),(787,3514709),(788,3547457),(789,113261375922331),(791,145691532501036),(792,3252489),(793,213310356422684),(794,2878034374362090684444),(795,119989208398040966321684498),(796,222656205258780),(797,233103042428978),(798,213860246470686),(799,382843903960907794),(800,217708537167902),(801,231453774987314),(802,235302065684530),(804,3219733),(805,62126568202281),(806,1531273906789957709),(810,3449113),(812,3514649),(813,3547417),(814,3219739),(816,128656552321218),(817,3514711),(818,13422469189),(820,3252519),(821,1058466322244468931),(822,102766516906469433939738678),(825,3449129),(826,3481897),(828,3547433),(829,3186987),(830,3219755),(832,218259165700130),(834,3514715),(835,8191340772507713486999),(840,3416373),(841,3449141),(844,3547445),(845,2547993),(847,3449143),(849,954863182198333499),(850,3547447),(851,3416379),(852,3383643),(853,170978219360304),(857,2695489),(858,999919526551707795),(859,3416411),(860,229254751731762),(863,3187015),(865,12175278980096028401733),(866,179774580604946),(868,3449161),(869,3481929),(870,3514697),(871,3187019),(872,3219787),(876,42374193279917149987221690447635628214),(877,8191340763710815166626),(878,3219821),(879,8855473085561676562492),(881,46733405413401),(882,3449173),(884,3394592769463409852436),(886,3383639),(888,3449175),(890,77077212341196320501153951),(892,20670013481),(893,1121523315104096440),(894,139652943757470),(895,23891632173),(896,192969391308828),(901,3514721),(902,972894631594852509),(904,3416421),(905,3449189),(906,25636626487),(909,3023207),(911,24093122622),(912,1531274456948449348),(915,124258908332179),(916,3416427),(918,3481963),(919,8892380108699918360762),(920,72543445284153588930281558),(921,1783485383003439132),(922,4132561623149539852316),(923,66524480421908),(924,197369921372240),(927,3481969),(928,65289853509024612403929224),(930,15237974491765063204962),(931,1004420374849577106),(932,129206912049330),(933,139652943757487),(934,684609272076116009),(935,12102145059831818010665),(936,115460902113240587350884446),(939,1540370724900470806),(940,195720318378052),(944,1720477324451766366),(945,9408924973210609082583),(946,210015244501051),(947,572019282331287593),(948,196819762864166),(954,128657827389637),(959,1121514519010205719),(967,195720318058537),(968,1053958872312455252),(971,202317723443269),(974,216060276678700),(980,24696987725),(981,1062978719843958959),(996,345766766418777594156807606696867746054307),(998,70730056608792437849260138),(1004,7969898738139854856261),(1017,1144031967324389459),(1020,12101424440460393652249),(1022,1603338097897578532),(1027,169330495340573),(1036,42207857228854686786719678553407389891),(1038,8523301092793580413097),(1039,7969961829224420925593),(1040,8560329705973257412771),(1041,66527030820914),(1042,215509513912350),(1043,2877989338365145890834),(1044,31132717844420014532444178),(1045,145690391314460),(1046,131957099798564),(1047,67103500542399335240056991),(1048,2941049),(1049,3383607),(1050,10403119253),(1051,3615971712746970824724),(1052,2804202364819757875228),(1053,25692477869171840758489106),(1054,1062978719374139562),(1055,129208120131762),(1056,3800452668132514504777),(1057,11437445230550093021225),(1058,11437373172956055093273),(1059,3481957),(1060,999920078253678739),(1061,3481959),(1062,1058466322110242887),(1063,31133049939862585220587543),(1064,65289669010055927191248967),(1065,66527030706212),(1066,986391685037899923),(1067,2941225),(1068,1616818657256849444),(1070,1121523314097201315),(1071,199019188805674),(1072,140203236319390),(1073,13356228766),(1074,2711877),(1075,1342104578082299938),(1076,1724912746170343449),(1077,1121518367436087446),(1078,25636626519),(1079,195720318345252),(1080,1603335349118509092),(1081,3383655),(1082,31133455732197361558257684),(1083,968391031363518614),(1084,4685954936513512489010),(1085,3137879),(1086,1612345298024849487),(1087,4464440851153048338457),(1088,1040449725718405270),(1089,195719982514212),(1090,229255087161380),(1091,1080963973643755579),(1092,1148538315932745878),(1093,3088753),(1094,66528037658692),(1095,66527366496326),(1096,3383679),(1097,139646097670206),(1099,99141657449598617896943640),(1100,3416405),(1101,999917878962200774),(1102,382851053202513945),(1103,17047027771),(1104,3984960641266122113097),(1105,117658147291287),(1106,972895731105456151),(1107,3137657),(1108,3407993),(1109,544986138151632964),(1110,986406529182982294),(1111,1030031402612741356131510050866),(1112,193520355418141),(1113,968391030155190343),(1114,1058466323385409690),(1115,1531341535278465092),(1116,139653413257384),(1117,227057674731582),(1118,210563054059570),(1119,170428463505446),(1120,170432825581606),(1121,41210408829906794972063232209105158162),(1122,14363033683),(1123,2629943),(1124,1153058409979502793),(1125,1040435979809480854),(1126,8523817054),(1127,2629941),(1128,1148554810352263384),(1129,3137877),(1130,66526762467353),(1131,3394583759515912765460),(1132,113262516822174),(1133,1391629878721413128),(1134,210562785706016),(1135,23690469470),(1136,69825297350688),(1137,210015244443710),(1138,24025817126),(1139,1612345297286537254),(1140,24025817158),(1141,1080973873007231070),(1142,140203236516059),(1143,8080529691030267969683),(1144,1035941177416278213),(1145,1531270607113969684),(1146,2892117),(1147,46733874995221),(1148,549711573879897606298606723251),(1149,1585329197550215200),(1150,210015244394575),(1151,1612345298024849481),(1152,1612347497383649353),(1153,1157564758922961065),(1154,2941285),(1155,10920981438528873594905),(1156,28413151353713250492006420),(1157,1724930340168548422),(1158,4685936913318104604734),(1159,210015244501047),(1160,210015244443703),(1161,828762948695810071),(1162,1720444882482847799),(1163,1585317652476911648),(1164,8523224525002509672598),(1165,544982289659494420),(1166,6789226075724801400982),(1167,216059739791394),(1168,10330505466592283009044),(1169,121510263562434),(1170,70126220762173494508462216),(1171,999920078253891738),(1172,59380205051945),(1173,32342123319906909152313362),(1174,856686849419560108617013616683),(1175,1387155418501234713),(1176,66526561083412),(1177,12618036868861838114889),(1178,66527702040644),(1179,1603340847549161545),(1180,1531274456545771545),(1181,153937332346902),(1182,20670013476),(1183,153933305790472),(1184,175925820317728),(1185,175926021677081),(1187,175925551824927),(1188,175924880646176),(1189,1441321209710395437),(1190,351322555464122401),(1191,153933574250518),(1192,175925887369241),(1193,1603413424443506756),(1194,195720653922372),(1195,1396148323769270310),(1196,195720251088973),(1197,5192928280499046461524916219601082),(1198,616563660990087993334540337338),(1199,69521425968616984666505402),(1200,959382179283705925),(1201,11437373171306787651609),(1202,1657386792527667248),(1203,202317723697225),(1204,170428262178838),(1205,579422437386256546727319847066),(1206,8634112169872106864802),(1207,3984938119419493163033),(1208,66527702040612),(1209,382840057213894681),(1210,70730351788226115544768659),(1211,195720318378020),(1212,4464594007628528132146),(1213,128654135730284),(1214,423388948346871837),(1215,7822257256847622438975),(1216,9187302805307043135638),(1217,3468379745758248099865),(1218,17047175336),(1219,3357699281317467390025),(1220,1531274456680013892),(1221,1531274456948449353),(1222,202317723697193),(1223,12617982821817683206169),(1224,193520355475481),(1225,878301993499820183),(1226,255045270243748640802382209074),(1227,172627486793754),(1228,196819494035491),(1229,1724929240522702916),(1230,3615944684551599964201),(1231,3449191),(1232,25637666910),(1233,3137847),(1234,1585329197550370889),(1235,1612345298024587305),(1236,1387155417830031385),(1237,1121523864994128056),(1238,4169450606049540628521),(1239,28186763358),(1240,117661166788679),(1241,195720318345257),(1242,59380540686404),(1243,126038486647647109917327396),(1244,1144024264971296837),(1245,169328817659940),(1246,196819762864198),(1247,1035950524204638402),(1248,1144051210657792216),(1249,579422437386238531228627591315),(1250,2892119),(1251,1040453574143418569),(1252,193520221159449),(1253,1585329197415997465),(1254,3800470683630535589958),(1255,76775312801574203954585758),(1257,4685936917166730920009),(1258,195720653922345),(1259,196819494297673),(1260,25636626491),(1261,12102145102722234908740),(1262,999919528095088794),(1263,828762948696006695),(1264,572013783833690174),(1265,8338874179505261658258),(1267,14094141235262794285183),(1268,1531274456545697812),(1269,70730278001253668527489173),(1270,23019380830),(1271,1441214007192395801),(1272,124258908332215),(1273,855786745819873430),(1274,127242910916704578211946521),(1275,1603343596327903268),(1276,169328817692708),(1277,1053942376886517823),(1278,128656686538949),(1279,15705358435),(1280,1153061706769293471),(1281,1121517267924459668),(1282,12483739699),(1283,3615976216347537907753),(1284,1396172513293557801),(1285,1148554810352271576),(1286,12988048106798344429600),(1287,8523251547150365376681),(1288,7969961829224622350486),(1289,67103463621898386485379224),(1290,8523817051),(1291,9445854480257496055977),(1292,17047404665),(1293,193528878317600),(1294,9187383865151929393302),(1295,855787295844130979),(1296,8560262138230790037575),(1297,229255422640164),(1298,14228349077),(1299,12617996332614753345561),(1300,4169450608248899756111),(1301,1540282755446382614),(1302,1878060424416108612),(1303,1540300897656692806),(1304,193528073011232),(1305,1004406083547447455),(1307,13758865564),(1308,14832795837),(1309,75264192528649149941842056),(1310,4169328977519896150044),(1311,8375794705192021311634),(1312,140202699579566),(1313,7969961830873486770324),(1314,196819494158403),(1315,119861129764959),(1316,139652205330584),(1317,1153058409308299417),(1318,186922681647181),(1319,954873083440857138),(1320,13577884630817082015850),(1321,38387010757986372278476850),(1322,1531273906789957657),(1323,53881573171241),(1324,9372067505063109230778),(1325,14631485535),(1326,1153058409308414153),(1327,1153058409308397769),(1328,1144016572148334655),(1329,1153058408100192409),(1330,25390246315180194898550802),(1331,1148554810352115913),(1332,7933005284633897877655),(1333,202317723467817),(1334,27506124907062259125338139),(1335,169328146489385),(1336,66526628192275),(1337,7932955736791659724953),(1338,299607182058628102668637421596),(1339,1585318751988457545),(1340,169328750510100),(1341,31132717844412317951049746),(1342,1878054926790713394),(1343,8191327264458147291289),(1344,999917329071923353),(1345,1261048030589820950),(1346,126038486647647109917327401),(1347,1153058409375523029),(1348,841824919265624663074185379860),(1349,8523364151435908554902),(1350,13020618931),(1351,193520355352608),(1352,67103500542409781875867800),(1353,102770059122647514673905689),(1354,841835799856399728057218514974),(1356,481941790480973874),(1357,186923151433747),(1358,9187478468235586101401),(1359,2804202359321729925138),(1360,15052921508301967499330),(1361,12765570287405265018909),(1362,129206710583459),(1363,129206710624419),(1364,1585329197550215197),(1365,175930383753241),(1366,124259512279187),(1367,186922815889437),(1368,13624737989),(1369,131957100544200),(1370,1441221707330707497),(1371,1441214007326613529),(1372,1121528813870317752),(1373,1860043277261791302),(1374,13209409044479757443145),(1375,33852911673072115048087580),(1376,616566683710514938575165276263),(1377,196269402898482),(1378,210563658039346),(1379,23958904926),(1380,572019282264440900),(1381,58488303677172442878587018309305466908),(1382,187473309876274),(1383,1544752266052026376),(1384,12765570287955625025562),(1385,569519823655680271254642270358),(1386,70125667436420724566597785),(1387,9187518980837935972488),(1388,616563660990092499133325181110),(1389,14500726155739155234845),(1390,15504007314),(1391,100065961246871),(1392,27985068067),(1393,28253503523),(1394,486442641329258546),(1395,1459212463790161989),(1396,169331434946596),(1397,1603450799382822948),(1398,508965587268329513),(1399,3023205),(1400,196270409744425),(1401,66528037666896),(1402,855786745484386458),(1403,186923084324889),(1404,1153061708111790263),(1405,75264524574546076341141640),(1407,8191327264458147291295),(1409,990912328840634522),(1410,990912326558556316),(1411,3136257265096450080786),(1412,12544200349122673811493),(1413,1121515067961442473),(1414,423388948212629529),(1415,1333127614860410916),(1416,1153058408301404313),(1417,26106159122),(1418,596757225156504625426975752354),(1419,1004406083547381919),(1420,66527702040617),(1421,1585317651738239001),(1422,1396185707164614694),(1423,20669939757),(1424,25636626511),(1425,8191322758109136625814),(1426,66527634800690),(1427,12175256455500821782597),(1428,990912328840544404),(1429,102265051635863),(1430,855786745484402842),(1431,1121523315305283753),(1432,9408897926320587399322),(1433,139650796011678),(1434,1612345298024915023),(1435,342297763620593673),(1436,8670825501388973662362),(1437,141304358961387),(1438,1148554259925287102),(1439,202317723410480),(1440,202317723410473),(1441,175925887361063),(1442,169328817528867),(1443,14315177848892333588552),(1444,126455112851618),(1445,1612345298024800335),(1446,828762948696006679),(1447,1720444882751512638),(1448,1540300897656692758),(1449,8560118005452407636007),(1450,175933739221052),(1451,195717969240100),(1452,12617982821817884336153),(1453,8080646800015889784982),(1454,1540287703517159497),(1455,20669898772),(1456,122610245099694),(1457,10330568524683647590420),(1458,20669816852),(1459,1612345298024521769),(1461,64382716206256697879199880),(1462,8006846305221964112018),(1463,210015244476503),(1464,103914050592914),(1465,1053968771004825721),(1466,995399983804268701),(1467,4169315483214023999516),(1469,231451761541156),(1470,1121517267924459716),(1471,8670956121172135600275),(1472,13020651699),(1473,1062978718233223331),(1474,199019188805706),(1475,1153058409375260841),(1476,1153058409979240617),(1477,574473699433001613256558190728),(1478,1044962122311188519),(1479,4685914397519326462002),(1480,124808261599429),(1481,508966138098131017),(1482,990912328102273171),(1484,11208171623),(1485,66528037658660),(1486,1441214007192395808),(1487,1058467972988494019),(1488,11437553330685045260313),(1490,25636626479),(1491,124259512377522),(1493,1121523865061089433),(1495,126457461932231),(1496,210015244476471),(1497,4503237213224084261271893775122579),(1499,69825901027369),(1500,1747458785142210588),(1501,1017933926738911415),(1502,233661656743974),(1503,25636626463),(1504,11216124833512066236456),(1505,193521361985568),(1506,175929175679008),(1507,210015244443679),(1508,508958439838654489),(1509,1261054627055607816),(1510,107212853936277),(1511,1396163717401862169),(1512,1720571878760570927),(1514,89620667891861),(1515,4685896380920652873750),(1516,1148520721666203814),(1517,10920801280799883427865),(1518,2793753),(1519,13825794206),(1520,574474002033287802400930152614),(1521,83568588472379),(1522,70125667485961969869537416),(1523,1153058398636671000),(1524,1080992568866095295),(1525,12684984469),(1526,7010591510958326538409),(1527,8191327264458147094681),(1528,999919528028291269),(1530,195720318345284),(1531,1153061707239186583),(1532,69823399110542519071654035),(1534,67103463608383188885553298),(1535,1080990366889853096),(1536,15705137349),(1537,1053963822665654466),(1538,1004412131129745566),(1539,792315780285699278718835720220),(1540,571994493996662073095202496662),(1544,572013783833624614),(1545,126456052383812),(1546,819742003801809045),(1548,77077212341207866380173498),(1550,549710364954050971720331018386),(1551,75264155603631956639121576),(1552,7933050311282644942999),(1553,1144046258962169919),(1554,1148540515224502446),(1555,140202699612334),(1556,12684927138),(1557,121510733455532),(1558,980556116875652175360547979300),(1559,1058450378587398298),(1562,873798944366583954),(1563,1121513418693992617),(1564,1121518367436087494),(1565,136901614297225),(1566,279256165601640484),(1567,14698569890),(1570,8523224525002509721750),(1572,17114734750),(1573,8560095491302897246344),(1574,140203236376734),(1575,17114652830),(1576,9408879910273146044591),(1577,127008828047506),(1578,72544109294885952004866184),(1579,1148554260529266878),(1580,16175128734),(1581,15772475550),(1582,1827007),(1583,113262516986039),(1584,1148544913002389655),(1585,1040449724778561682),(1587,7010591510958125162646),(1588,7969952822025031712914),(1589,1148531167496429742),(1590,140201558532279),(1591,213859441090578),(1592,1153061707239243959),(1593,1153061707843354807),(1594,1148544913539522766),(1595,7584178217),(1596,66498779337643686885818418),(1597,8117553791814291906722),(1598,8121016358),(1599,9187464955237546303636),(1600,117659959255191),(1601,842270998262964375),(1602,131957099798596),(1606,124259512524978),(1607,2924865),(1608,66527634685988),(1612,75263712913305982071062686),(1613,127007687327907),(1614,124258908332195),(1616,3080440),(1619,17047404639),(1620,1080981572541087827),(1621,8855274908481676288062),(1622,195729177788484),(1625,139650460352638),(1626,71032583252144118314819770),(1627,127007687401635),(1628,140203504689339),(1629,16108044397),(1631,1148531167496462510),(1632,140201558532283),(1633,559611164336586053228418064542),(1634,959377234770280594),(1635,12483289151),(1636,140203504550046),(1638,20671053992),(1640,12483625087),(1641,140203236114590),(1642,71333560125763489681965218),(1644,963883583378350277),(1645,139650796044446),(1646,968380584794800279),(1647,8191340772507579359426),(1649,75263823593768775060996251),(1650,67103500542408131735937186),(1651,102266796236863),(1653,8670969634721742938274),(1654,995400533492850834),(1655,27717001310),(1658,140203504689335),(1659,8634062630276407222431),(1660,1144046262184304814),(1661,63475763668198435427893396),(1663,9408825884671951233182),(1664,1148538315999994054),(1667,124258908389563),(1670,8707921672961711890605),(1672,8523251546600273993878),(1673,140203504951515),(1675,12618608891992795234386),(1676,1017933926470377636),(1680,581897108391433735659549286578),(1681,522472963416333114554352582802),(1682,527423211087881405179851079816),(1683,68310876628332994337489059),(1684,986400480124199067),(1687,1035930177400258623),(1690,1035950523265114306),(1691,900822188578897983),(1692,77077507489113596361244866),(1694,126456052383871),(1695,140203504812190),(1696,1917027),(1699,1878060425422848042),(1700,140203907604699),(1701,1376293),(1702,131957100421241),(1703,195724344836164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2226271,get4 s2226271 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2226271 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9641fc83770db1 0x2542022c72f008a 0x89c3c3874f0d66 0x1aac45f42599026) (w 0x116022880486ef 0x295a1fcc5790ecd 0x2b3421b46478a1a 0x1ace44f87bc8d57)) (q (w 0x1b6669b86e30ef5 0x1e22397c8d313d1 0x1d3e3ea87a109fe 0x1e343d18bb70d65) (w 0x308c65546b3913e 0x198425847678fbe 0x1202330c007085a 0x1faa05ac5f3016a))) (q (q (w 0x1e1a3c6c79318ee 0x1ecc3f88ca706e6 0x1de426d862086e7 0x1e4e1628be28ef3) (w 0x1f4a3c4c6e30f11 0x1f8c3f88ca71082 0x188631087868f2b 0x206a3eac7f1194e)) (q (w 0x1f8c44f827d0f26 0x12cc3ca47938f8a 0x1f543f1479588fe 0x17d23cac7950966) (w 0x9f444f485b808a 0x216e3ca87c510b6 0x1f143f183731035 0x32cc3bc87ba86e7)))) (q (q (q (w 0xdcc2fa8279113e 0x12cc3f1804510b6 0x17d21b9ca590f2a 0xdce02283730f26) (w 0x11dc3bcc27d0be9 0xdce1b988048f27 0x10ca3cac1f90055 0x206c3f88ca70a1a)) (q (w 0x216e40287c50fc6 0x22bc25586a703cd 0x1e1c54e84770f66 0x206c66382370dc6) (w 0x10941b987c50fc6 0x329c21941e790b6 0x12c21b9c81b0fe2 0xd408d811f05d2))) (q (q (w 0x2f9a174c42508e6 0x1a944eb88451412 0x8f431d85d11096 0x31c43f887b30812) (w 0x27fc3e288050fc6 0x282c17482bd0b26 0x182c2cf85a1008a 0x16d20f3c1e70c1a)) (q (w 0x157c0058539109a 0x91c0b7818917e2 0x1e7c2ea85d71896 0x874113826f04e6) (w 0x2a417d8073001a 0x212c32c86af1276 0x1ecc34a86970d22 0x4bc15e82bf04aa))))) (q (q (q (q (w 0x1f8c02286e300ca 0x8dc40288130a1a 0xdf22afc7c50556 0x1746402847708fe) (w 0x17d42e8855f0f0d 0x157e3f181e7008a 0x9e43578b9d0f3d 0xafc12a87b30d22)) (q (w 0x8dc09786e300ca 0x9ec36f46a58556 0xaac352878704fa 0x157c352c8130f8a) (w 0x2d4a0f3c1e70fc6 0xfc41bf455f82b2 0x8f44b148458672 0x1e7c6a58874909b))) (q (q (w 0x8943ce485b8f66 0x1abc50682fb104a 0x1a5c34886ed0e16 0x1ba416182c10d1e) (w 0x4bc03286e3125e 0x21d615582370812 0xba21bbc22706ed 0xba6305859f0b42)) (q (w 0x1f8a2b1c12f0ac5 0x231c5e746a58d4a 0x15e45c948959286 0x1f3c27f879a918f) (w 0x29a423148d38f0a 0x265a497c47308ca 0x7ae16289d903d6 0x20043ff88c70f95)))) (q (q (q (w 0x67443849458fb6 0x17f43b6876b0e26 0x14345c985810b06 0x20320cec6d9058a) (w 0x205c40287f112f2 0x114236cc7e3046e 0x17c52681e90e6a 0x1a442048255100e)) (q (w 0x20143f887111132 0xaac40b85e10eaa 0x1f8c2b285bb046e 0x1b643e2473583ce) (w 0x1b663e2873503ce 0x16c239ac17f0ed1 0x161c01186330daa 0x102452681e902ba))) (q (q (w 0x15e422845b180be 0x302403c8111006 0x201c0008a9b0966 0xec4370870f1022) (w 0x2abc20488030a2a 0x202c28a83b10dc2 0x1f843f784091006 0x13641cc40c183ce)) (q (w 0xc1e331830708a6 0xd1418387230a69 0xc1e31986cf0c2a 0xc1c2c084bf1185) (w 0x27e40b2815d0b0e 0xaac11b840904aa 0xe665a18536860f 0x139c2c186330c7a)))))) (q (q (q (q (q (w 0x1abc228887d149a 0x1a44423884b0c4e 0x102418386950d2e 0x80c54443078556) (w 0x2a22294c1650a52 0x14a443785830732 0x1abc43e843b09ce 0x1a44423884b0c4e)) (q (w 0x17c12a86950d2e 0x1fbc2048803060e 0x204415582370fc2 0x14da183c565090a) (w 0xb8c62a452982f6 0x1ba22c3c1c7030a 0xc1a313c0670982 0xaac06086270a1a))) (q (q (w 0x200c3f087ef046e 0x1852060c6d903ce 0x186c31988250a52 0x13e22f804e860f) (w 0x346222fc3af164d 0xebc36145298ba6 0x198e20e84948c4f 0x306234bccb5173d)) (q (w 0x240cb46c389de 0x1b661248cc2832f 0x27aa374c123105d 0x30fc19a482f8886) (w 0x230e260897c866b 0x261a0f8c02f03e1 0x36c5d949518812 0x165e2c1859692c7)))) (q (q (q (w 0x34920f8c12303e1 0x3043e14979802e 0x59443740c183ce 0x19c21c47c38b06) (w 0x19c260843892fb 0x265e3858a1a930f 0x27462aa847f1415 0x206a4ebcd490181)) (q (w 0x133c4eb87f10866 0x10ce3e280c10fc6 0x1fc440988750f0d 0x1f4a43ac4330fc6) (w 0x1b7c06385d11616 0x2cda063c8130d4a 0xaac06346a59296 0x2b042e885f4818f))) (q (q (w 0x21d43f880c704f6 0x30421987e3099e 0x48408b8a1c8183 0x5c2ad83e109fa) (w 0x3043e240c788fe 0x143440240c1900a 0x319a060c8170182 0x1a6c5b1443384ee)) (q (w 0x294a36fc12f109a 0x7440054875847a 0x240ea494b874a 0x3ec4b1894b0752) (w 0x28e40e684cd054a 0x36425584b10786 0x8d44ca494b805e 0x1f8c3d98ca70596))))) (q (q (q (q (w 0x159a4cac7f1100a 0x1b4c30f83950afe 0x15fe22983450c3a 0x18342d08cbf0c15) (w 0x3042d0859f184a 0x15542fa49d78bb6 0x148c5d349e588fe 0x9ec4f287d293d3)) (q (w 0x329c3f887d51082 0x2d7c21a88b693cb 0x18cc62f826f04f6 0x8ec03983450c2a) (w 0x2b8c321875708a6 0x102437286930de2 0x12fc121850d0fe2 0x26544f289af0fc6))) (q (q (w 0x143440d85db0182 0x1fc465388c3100a 0x15245bc9d70fc6 0x92c5198af517d6) (w 0x1bc4394857e935f 0x1db43b582390476 0x165440685fb10f2 0x12144ca89e5097e)) (q (w 0x2014286881b07a2 0x1fc465388c30812 0xf4645b89d70fc6 0x20e225fc1cd0799) (w 0x2b8c32187c3149a 0x17ec3b687130dca 0x230c4e683450a1a 0x1024286881b194e)))) (q (q (q (w 0xd14194457f9026 0x143447f85350f52 0xd1c2c486ba9073 0x143429a85371072) (w 0x20e61d282228b13 0x11fc43cc55b0ef1 0x13d441c86f4916f 0x36461788ff805e)) (q (w 0x1e1c2e88ad4932b 0x1e7c54983390ab6 0x254c4ea89bd0636 0x2014409850d101a) (w 0x1954372871306ce 0x26522e8c99f0d26 0x279601a89d785c2 0x1da24f5c5a90b56))) (q (q (w 0x1b842b58873040e 0x230c4c386170c4e 0x28f433e86d100ce 0xfd42868409104a) (w 0x14dc48284508c2f 0x15ac0df82070002 0xd1434186d5072a 0x230c4e686390046)) (q (w 0x8841fa861709ba 0x1ea42df85bd044a 0x32ec2e8872b0e7a 0x14341be89eb101a) (w 0x20143f188130812 0x30414384850fe2 0x1f8a103c3d10bb6 0x81c3f888050afe))))))) (q (q (q (q (q (q (w 0x1a4c549420787a2 0x2ab21bec6e50caa 0x1ce448043958a4e 0x2bc44d943d187fa) (w 0x8ec15a8c3c88a3 0x18f430a8023059e 0xbf419486bb0d7a 0x2d9c474887d02e6)) (q (w 0x1434389899f0a5e 0x11442c18581044e 0x15ae1218980859f 0x141c30082f30b81) (w 0xbce3b6873d0e0e 0x137c4128adb16ed 0x170411082f309c2 0x140a2bfc7070e7a))) (q (q (w 0x8d4321412b8256 0x13d4170860a8ba3 0x185e480880c8bb7 0x69231cc5db0069) (w 0x18b4319801302be 0x57e1a28a448027 0xbe20d2c24304d9 0x75236ac2c70442)) (q (w 0x265401a472b95ea 0x203239cc5ab0b52 0x240640987d307a2 0x13d437a4905900a) (w 0x1eac67c8bf09303 0x206621583a51032 0x24224f5c5950069 0x26b43cf49098812)))) (q (q (q (w 0xaf460849ad8f66 0x287656689389413 0x574008862f0275 0x1b94364887106e2) (w 0x16042c1857f0e26 0x4ee19283fd1726 0x204c50b850d0fa6 0x9f430888051036)) (q (w 0x9c2317c19f0142 0xb6c45a8a3591b2 0x2c2d980db0126 0x2eec13c89e90a4a) (w 0x23cc2cb4a458486 0x13042bf86e50d26 0x2e4c46b85810b06 0x17ba260c32507fa))) (q (q (w 0x1f4c239857f8ab6 0x1434032812f0982 0x201440d88130f0e 0x165e103862f0c22) (w 0x18be53984ed18bd 0x235e1218a9d04f6 0x24bc5b082d916fd 0x16e2479c4250016)) (q (w 0x2e0c0b683a30616 0x81c40c88f30f92 0x1494479430b8486 0x13043e9830b0a46) (w 0x235c3c38065025e 0x1e7c28684510aee 0x201440d88131172 0x2a72185c2070b2e))))) (q (q (q (q (w 0x23448e44c18c5e 0x16e60fd82ba8b2f 0x5b2107c20f0365 0xc2c3f1416d83f2) (w 0xc2e56f84b083f3 0x10942318465061e 0x1a8639f86a08c5f 0x158a3bbc93b0eed)) (q (w 0x3e403845638596 0x24c16c80550542 0x1c606d842511ae 0x1eba049c8df0a0d) (w 0x1e2a3e4c7ad0af2 0x1e2e3d687af18ee 0x20543d08c77101d 0x90c16c8bec901f))) (q (q (w 0xe141868be49033 0x28fc0a88274861b 0x1e463c887de91e7 0x11741898c350ad5) (w 0x15ae4ff894488bb 0x1e7a48ec279142d 0x2516406881318ee 0x18441038ab3123a)) (q (w 0x18442bf491d83f2 0x12aa50bc1f91566 0x2b7c51fc4b11806 0x247450b88b894a7) (w 0x285e0ea82a2923b 0x7e448e84731565 0x1b8c3de41f9840e 0x9ca371cd2f0f02)))) (q (q (q (w 0x9e4585491d99b6 0x17ca52cc47314af 0xd40c4891d08b6 0x79c27884ed04f2) (w 0x2614308820703f2 0x143409d445b83f2 0x1e9248ec7b70277 0x794080413b8276)) (q (w 0x26ec4cc812d007a 0xa2c09d894112d2 0xf616282ab03d6 0xf2080cb370a0d) (w 0x1a7c4cf86a70c52 0x1db43b587730d26 0xf6502891d0eca 0x22fc2738b431049))) (q (q (w 0x1dcc105869f0c52 0xc941e9876d0ed6 0x1ebc3e787650a1a 0xf43e088870556) (w 0x504352403d940a 0x1c2c314850706e2 0xc941fe86930d92 0x1f2c3b687710ee6)) (q (w 0xf43a88d2f1002 0x10c20d403d940a 0x5f40f589e10606 0x1ee42868c11081e) (w 0xf43ed897f0f4e 0x1c2c0808370807b 0x1dc436485810b06 0x143448782f31726)))))) (q (q (q (q (q (w 0x1edc3d1832507fa 0x10e3b386e3033a 0x1f1c53087890fc9 0x159401e881a8203) (w 0x67c22780a11566 0x1f8c0cf8042807b 0x79c267845b007a 0x206c242820703f2)) (q (w 0x10e2ad8792807b 0x25fc3be89430f71 0x50616582608277 0xce423380730eee) (w 0x281409d86e311d2 0x195434f899f0c52 0x4042fd876d0ee6 0x109401e84730086))) (q (q (w 0x7e40f384cf040e 0x7e4359403d88b6 0x7e4659803d08b6 0xf14201403d807a) (w 0x1e1a021c387070a 0x2ebc1854101825e 0x4ee212846308ca 0x1194317835514a5)) (q (w 0x6ba0cec42508c6 0x8ac4d4816f02b2 0x1e1c01a8235117e 0xb2c3f1869f0d26) (w 0x2f2a0f2c76d0f66 0x19543f18787025e 0x90c26041eb8eda 0xf9c0d241f984f2)))) (q (q (q (w 0x17f449d82bd0cae 0x1cc3f18787101a 0x11740fc842508d6 0x9e42fa8a450a4e) (w 0x81c5dd803d0aae 0x9e440c8b60834b 0x1f8c49d87868417 0x7e40d2876d0caa)) (q (w 0x1094105846b00e6 0x17d4522852708ba 0x2eec01e855704f2 0x2a920d2c805040e) (w 0x79448741f98492 0x1cbc2fe41e58f66 0x1ecc3e980650596 0x13c40f2420b8f0e))) (q (q (w 0x12cc56c84cf09da 0xf42ab82070416 0x81c3c987e30036 0x6960d2803d0aae) (w 0x7963c385630f65 0x21520d2c1a51035 0x2445bf89eb0426 0x1094232862f0016)) (q (w 0x82c26786008417 0xdf44b9876d0552 0x1e1c3d982350596 0x25c508420b8fc6) (w 0x7e410542138016 0x67c2128793148a 0x155c0d2847306ce 0x17ea105c207007a))))) (q (q (q (q (w 0x52c0d7800d03d6 0xd40c185d90456 0x13b427882130492 0x295c168819d099e) (w 0x69423984250f26 0x82c103803d0aae 0xc9460941839036 0x60c46b87e30fa6)) (q (w 0x173c44e41a5840e 0x1e1c527879f0fa6 0x8d427f41eb8fc6 0x60c0d281ea8417) (w 0x2c0388b60834b 0x10940fc89e9125e 0x28ea038c243040e 0x12a45f883a9077e))) (q (q (w 0xa7c4798a3908c2 0xd440058c5f02aa 0x1c418682d106aa 0x10941218bbb1876) (w 0x11cc01e85550bea 0xa92038c207034a 0x60c45c41a587ba 0x1e4c524407180e2)) (q (w 0xf410389850aae 0x155c3c9403d80e2 0x60e3fe880480e3 0x23413d8a3514e5) (w 0xa2e2398b0a8457 0x204c3e9850d1725 0xbce018894a858b 0xc417089950ab9)))) (q (q (q (w 0x15ac16287e28607 0xd42d582c59976 0xf427781e70606 0x16a4162430d840e) (w 0x17ba162c03d061a 0xb14306876305d2 0xb16103803d09de 0x2f6400c85e91475)) (q (w 0x8ae239822b14ae 0x2b62fa80ad0711 0x2fa174c9ad1025 0x2b41bc85e9144a) (w 0x34c098822b012e 0x2c12482a717e2 0xb7c35a8bdf042a 0x18341e38303006a))) (q (q (w 0x11941aa835117ee 0x79c16284731a02 0x81c212803d09de 0xbc0188838807b) (w 0x1ad4617800a815b 0x2a05fc0ad01b2 0x21240e581c3073a 0x70c19684aa8387)) (q (w 0x81e12588ee83cf 0x1e7a115c2351179 0xb16402881308a2 0x204c3cf83f91019) (w 0x14542b4430d9036 0xde61f2837e865b 0x2a1bec3ed0a8d 0x151a1dfc35f10ba)))))))) (q (q (q (q (q (q (q (w 0x242c48843c597be 0x1e941bd87ac87bb 0x136c1ee437b8f4e 0xf9e3eb87e50f4e) (w 0xdec2048ac51221 0x1f343a788d30f1a 0x212456e437b8f22 0x169c01a43f9807a)) (q (w 0xf420dc0bf081f 0xa7c1e7879488a3 0x70c29480d3094e 0xccc2ec85b703ce) (w 0x62c2a3445b9702 0x17b405a418b8aa2 0x62c00e819706f6 0x3646408a25006a))) (q (q (w 0x12ac0128233160a 0x10ac1ce89f10bb2 0x32ec308803d08b6 0x2d620284510b16) (w 0xd7c187842b0951 0x8642db40b5816a 0x3dc14f418b8a8e 0x14a40f381c301a6)) (q (w 0xd4c5c085d90b6e 0x114405a854f0316 0x114455940b5807a 0x127c59685b681ef) (w 0x62c1a98b810bb2 0x2d407b854f0836 0xf435a8add007a 0x9b41f48294816b)))) (q (q (q (w 0x12a207bc1931196 0xcc018842b0526 0x79e2d28ab28387 0x1e6210cc03d016a) (w 0xa4e40489fb06ee 0x1ae43f6876b1221 0x8d4149850f0af2 0x2aa14ac80f0f92)) (q (w 0x203c3c582930a1e 0xaa460f831b052a 0x101c07b8a1f10ba 0x70c2548b810016) (w 0x5bc1f483571092 0x153c1f185a506fa 0x2ae05a803d0432 0x3de61f8bf10669))) (q (q (w 0x2442e8923183d 0xf8c05586b501ee 0x2d401e821906ae 0x147c29086da8157) (w 0x338a055c03d0156 0x17644f8824918c6 0x109442484ab15ba 0x133415c8b74816b)) (q (w 0x2c63183190786 0x106c07bcc9d039a 0x1ad456e8bf1016a 0x70e01e80ab084a) (w 0x2b740e185a501ed 0x109405a86b517e2 0x1e1a055c03d0156 0x329c3f887b31306))))) (q (q (q (q (w 0x1ecc576879e816b 0x2b7401e40f79026 0x36451c82a28387 0x151c2ce8bdf03aa) (w 0x8660e6803d0a92 0x3641e2830f0015 0x88a149c4a90956 0xa4c10c830f0b3a)) (q (w 0x152420d800b0856 0x49210cc6b5007a 0xc5204dc09b0266 0xa8415d802701fa) (w 0xd42c880d915ea 0xf410c82490b3a 0x1fc41ee87b28267 0x101c10cc81b194e))) (q (q (w 0x2b742cd8132852b 0x2ae05586b5007a 0x1e82099c42d0e4d 0xae640a87b506ee) (w 0x258a15dc21b0b6d 0x2c07d824b034a 0x28e41e183a5099a 0xf1219ac4ab0962)) (q (w 0x10b419a437790c6 0xcd606c80ad0016 0xbcc258830f1701 0xcd40c58c3f01b2) (w 0xbce055803d06ee 0x86c07d89630015 0x12ac1e183a5099a 0x20f207dc0ab0962)))) (q (q (q (w 0xa6c0058b9f097e 0x30fc05580fb01b6 0xf4179854f1566 0x1a7c45f87b281f7) (w 0x5bc15c85fd0eda 0xf9a15cc54710ba 0xce41af847f016a 0x109420380090572)) (q (w 0xaa4308803d0bde 0x92415e81d1054a 0xf41bb80d918be 0xf41bb894b0576) (w 0x2d605580fb0492 0xa942a2816d02ad 0x9240e8840f01b2 0xf405a855101f6))) (q (q (w 0xf405a854f1566 0x3ee2e28974816b 0x14740e183f901b6 0x2d601e80b50ba6) (w 0x4cc2ec88f90015 0x4ce05580b5187e 0x64c1be854f03cd 0xc4055803d05de)) (q (w 0x4ce09980b50066 0x13340ea80fd10a9 0x12c41e181cd02af 0x147400580db1092) (w 0x4cc2e9851f0a42 0x2d601e80b50066 0x165401e833506ed 0x190a099c03d0a92)))))) (q (q (q (q (q (w 0x1fc43b684091a82 0x22b43f1881b0bfa 0x8cc125800b061e 0x4cc15e894b0962) (w 0x15241bb811f01b2 0x166c05a80ab007a 0x4ce01e80b5187e 0x5b605a85910079)) (q (w 0xc540e1c027146d 0xce410c41e79472 0x79c152814d0a8e 0x109420380d902da) (w 0xf42a483771296 0x2ac62f80b50492 0x273c1be416d8266 0x4cc2ce816d0062))) (q (q (w 0xf405a85490156 0x36c07d88488157 0xcc1cd8156816b 0x212405a84b1039a) (w 0x148428e8add01b6 0x2ae01e80ab0ba6 0x206c3d982cb0619 0x4ce1f780aa81f7)) (q (w 0xa9a0abc3531565 0x8665c0816d8e56 0xd406c812302ae 0x55e01e81330156) (w 0x8541bb820718c5 0x62c0ab802f0e96 0x55e09980ab007a 0x1f8c19b80c70fa9)))) (q (q (q (w 0x19ac30784b30792 0x26ba063c4f1074a 0x65a0c5c1210246 0x26e2063c03d018e) (w 0x22643b684370bf6 0x102422986ef0de2 0xd4c240827d0e62 0x133c3f180c70672)) (q (w 0xe9430784b309e2 0xf430885ef0be2 0x183c51c82a10486 0x48c0c5800b074a) (w 0x31e0ab80ab01b2 0xf141bb8b7f18c5 0xf40ab80c709fa 0xf12063c1330156))) (q (q (w 0x2aca0abc4fd18c6 0x65e01e80c70a9e 0x12fc03785430cd5 0x62c00583a50c1e) (w 0x65c2d3803501b2 0xf409980ab018e 0x30fc063c03d196e 0x72c10d82a6832f)) (q (w 0x30bc2db41cb806a 0x65c0e5802f0246 0x2ac06385d70946 0x32a422940c78266) (w 0x1c0ab41338fda 0x81a0abc54907de 0x55c0058035042a 0x55e2a483ef06ee))))) (q (q (q (q (w 0x1db434f88c10f65 0x151c0b7881b0bf6 0x55c0f88549099e 0x65e01e80ab018e) (w 0x73451c81d5162d 0x2c0cb830f0c1e 0x55c01780d90316 0xf40638c3f0156)) (q (w 0x62e16587b282af 0xf4063859102ad 0x28e40e1896a82af 0x5342a38339052a) (w 0x28cc1538c2f1196 0x13c406c81230242 0x24124859d006a 0x31c2a483ef02ae))) (q (q (w 0x862063c0ab007a 0xbbc0b64157805e 0x1db434f856e832f 0x70c51c89c28397) (w 0x36c0cb8033034a 0x148428f85d515ba 0x65e01e80c70a3a 0x2b7401a82d917f1)) (q (w 0x31c05586fd09da 0x55a0cbc197007a 0x14740cb80d90246 0x2ac063851f0a42) (w 0x313c01e40ab807a 0x1f4a0cbc0ab018f 0x231a10cc79f04b2 0x1d343e942598a1e)))) (q (q (q (w 0x73450b42958f3e 0x260421584ab03ce 0xb8427a802f0062 0x79c15041cd81b2) (w 0x3642d181cd0492 0x65c01884f505c2 0x3720cbc03d0156 0x37625884a901ea)) (q (w 0x63413c8be1141d 0xae62c5806e81eb 0x17cc2f884790ac1 0x11e42bf42bb84fe) (w 0x2ab415d805d05df 0x182c27784cf0a4e 0x133c277805c8577 0xa8e5b882a280bb))) (q (q (w 0xb1202ec05d0c15 0x9cc13c82f39976 0x182c277874700ba 0xbc10d8bdf0576) (w 0x162c0378c6880bb 0xaec02e84790bde 0x112202ec21b083e 0x86e2f7841f0572)) (q (w 0x17423e8b1105e5 0xaee1e5806e80bb 0x28fa02ec5a100b9 0x182408d84b10482) (w 0x3094305424185ce 0x18e402e841f0482 0x352430542e780ba 0x16d402e82e718d6))))))) (q (q (q (q (q (q (w 0x1c6c5a0405d80ba 0x204c3cf87d305da 0x17bc2f8847904f2 0x218c64c83a1008a) (w 0x167c01880330c16 0x5a2173c05d09e6 0x162c11881fd0296 0x11e448287f082d3)) (q (w 0x2c4210dc8350436 0x5a410d82ed88fa 0xa4414d8cbb0bb2 0x12c461582e70532) (w 0x218c1f48c990952 0xcc279859f0c16 0x17620f805d0062 0x13bc17f41698b26))) (q (q (w 0x5a45ff421b950e 0x1ce402e8cb902d3 0x30920b4c05d02d2 0x16ac67a860b0b52) (w 0x1fc20b4c05d02d2 0x1f143d987870dbe 0x1e1c44a87f08523 0x17214cc7c50f66)) (q (w 0xaf414c429b9a26 0xbb410d829b0c16 0x2714283421b82d2 0x16ac2ed8cc88537) (w 0x309c02242e780ba 0x86c2d582790be2 0x17602e816905ce 0x32ec4ff82e91009)))) (q (q (q (w 0x1ecc15f829882d3 0x1ac224421b8f8a 0xb9e301805c8533 0x83e01a8bdf041d) (w 0xfa4258805117f9 0x146022820f0b52 0x98434f86b11281 0x1e1c11e82bf025e)) (q (w 0x21ac03987c50f66 0x2ffa174c2e70436 0x17d413e805d0c1a 0xba4173804508fa) (w 0xba601888fe85cf 0x240217fc30919bd 0x183440287f11976 0xba4664430d80ba))) (q (q (w 0x107c174c5ab03f2 0x9ac02c8828862b 0x20cc32c88e50592 0x1c5c1a2834710e6) (w 0xc6c4a989b50e1e 0x5a443c8c690f0e 0x14543d98cbb05a2 0x11e43f88805101a)) (q (w 0xc54306841f061a 0x16f219ac05d05ce 0x26f44cf873d1976 0x201440687d307fa) (w 0x21e40b443379026 0x30e419c8337033a 0xc5419a84ef08de 0x5a602e860d05ce))))) (q (q (q (q (w 0x9cc13682470e8d 0x13d430380350312 0x107c509418989e6 0x17d4301804485cf) (w 0x5a4174847d04f6 0x11219ac41f00ba 0x2a19bc5610312 0x31b40288a8d011e)) (q (w 0xb9c01283630b52 0xcd419b801b0b0e 0x174306841f05d2 0x10fc5cf405182d2) (w 0x17d4028841f19be 0x107c1748335066e 0x14602e860d02d2 0x20d455685710961))) (q (q (w 0x107c0b4844918d2 0x8661558218811f 0x86413c818900a1 0xd0c0b4860d066a) (w 0x1f143f887d3100a 0x14602e830d062a 0x27c45ec81511691 0x30dc1624189808a)) (q (w 0x183465d816900a2 0x180c0c4421980ba 0x107c61b84790bea 0x62602e816900a2) (w 0x23c1c28007137d 0x107c10c847918d2 0x1742f4827b00a2 0x23e0b481891876)))) (q (q (q (w 0x1f12174c3650085 0xba2186c79f0c96 0x17a461d808f0b52 0x14423c82190312) (w 0x1460b4805d0c1a 0x25744f883131a71 0x30e42378169083e 0xbca047c05109de)) (q (w 0x23c4978c37154e 0x18340b4805109de 0x27c2028c41f00ba 0x176028841f0a7e) (w 0x20343e2850f1251 0x17d465d805d0f3e 0x14423e8ab9165e 0x3144451816c80bb))) (q (q (w 0x27c4121852104de 0x1504138408f85ba 0x31a41238aad008e 0x14420f85f50892) (w 0x1442f38c7282d3 0x8660c68c548313 0x326a0ebc1d719a9 0x75c17342f3848a)) (q (w 0x162c10c8231056e 0x16bc0c485f10c1a 0x62620f805105e6 0x6220ebc6030be1) (w 0x23c00d816911da 0x17620f805100ba 0x2ae4047c2b90be9 0x10fc47684a882d3)))))) (q (q (q (q (q (w 0x14402e8ab102d2 0xb8c688405d883e 0x198427984f5006a 0x130c41a8247008e) (w 0x144222844918d2 0x31cc0284169883e 0x17ac2d685af184a 0x5a613d805102d2)) (q (w 0x147c5c884c318f5 0x107c02882f313e2 0x17a42a341899562 0x31b42ec860b04ce) (w 0xbfc66f851f01ba 0x5a40c488ed1562 0x168c02e8051083e 0x2cbc4a2405d80a2))) (q (q (w 0x376028847d1572 0x1e1c55b8c8f13a9 0xaf4409879f101a 0x2cbc20f8c690d6a) (w 0x5a606e80511572 0x26e17080d90135 0x110402a4189989e 0x36c37a809d1092)) (q (w 0x15620f80070496 0x147c2d684c50525 0x61c02a800b0312 0x15442f8860d18aa) (w 0x27602885af083e 0x25120c4c5ad0c71 0x37400d8169013a 0x276028859900ba)))) (q (q (q (w 0x1420b4c55103ad 0x27604e81d791da 0x934005851f0bb1 0x91e26788ea8433) (w 0x91a126c12d1479 0x18340dd416982d2 0x213435085bc8377 0x1f4c3e2878707fa)) (q (w 0x32ec40987b30fe2 0x6ec02e80dd048f 0x5a204ec09d00a2 0x11f421f84a90376) (w 0x6ec20f8ab1011e 0x622047c09d00a2 0x1442d7808f0bd6 0x2f3c34d826a813b))) (q (q (w 0xaf43d987f10f0e 0x15c02e8c690d6a 0x107c0eb809d0892 0x8d44db873a81bb) (w 0x352c1fe85c30a1e 0x1ecc3e9879f101a 0x32ec06e827d1026 0x107c047805d013a)) (q (w 0x91a06ec0510b32 0x5a606e805d08fa 0x23ac2a886030bdd 0x6260b48051099e) (w 0x31a441a8007147d 0x112402881890b5a 0x31320c4c41f02d2 0x7f41188033005e))))) (q (q (q (q (w 0x86464d81530292 0x62413e806b056e 0x1114224858b1856 0x174028841f02d2) (w 0x1442cc80dd011e 0x162c03783c4811f 0xf1206ec4c31722 0x336406e8b9518a6)) (q (w 0x32dc55884f309ea 0x23c15c841f00a2 0x337c2d6822281bb 0x14420f80dd0b5e) (w 0x274468808f1562 0x147c4f1409d80a2 0x75c66f80070012 0x23c02e8051083e))) (q (q (w 0x309c41c405d813a 0x16ac12585a90016 0x14420f883f03f2 0x1442d1805c811f) (w 0x23c05a800a80bb 0xd6c1ae841f196e 0x27602884ef1872 0xea451f80271655)) (q (w 0x2742d180dd8d0e 0x21ac61c835d06b6 0x14420f805d09de 0x100c1a9837e80bb) (w 0x107c22284c30016 0x107c05a809d998a 0x32dc04781d70b5a 0x1442a78a67083e)))) (q (q (q (w 0xa42047c05d08f2 0x100c1c48c3b0166 0x111422484c300ae 0x86a059c479083e) (w 0x4442a38375016e 0x148464d82f3029e 0x3744fe809d17fa 0x2cc417832b147e)) (q (w 0x11e420f854f0df6 0x27406b8c4c813b 0x1bec059832b147e 0x107c2a78a67011e) (w 0x16b40eb805d00a2 0x23e02885a300a2 0x17404784ef138d 0x184c31c405180a2))) (q (q (w 0x14402ec5ad0b5e 0xb7c2ac800a811f 0x2ce2bc8af2813b 0x159a088c6911999) (w 0x1ca439f8a510a1e 0x32ec65087550eb6 0x204c5c2880c8293 0x1f4a0a9c729029f)) (q (w 0x1cfc409816992ce 0x32ec40b85dd0eb6 0x1eca0c4c59900a2 0x22a20ddc7f1109a) (w 0x622088c8170222 0x35c51f41898b46 0x7f658c879e83af 0x1f1210cc56f0f65))))))))) (q (q (q (q (q (q (q (q (w 0x18a413442239286 0x27fc49a42318ebe 0x20441e88802848f 0x2dcc3e887ef1016) (w 0xaac63c424b9976 0x2aec3a94267846e 0x1fc43e985dd0686 0x13bc0c484cf100a)) (q (w 0x522134c051102e 0x14420f84a90716 0x364624414984d2 0x107c13484ab04d7) (w 0x99c3e241498292 0x12a4558841f0292 0x2bd20a4c41f04d2 0x2dca133c24304d6))) (q (q (w 0x11c4185426b8312 0x218c67f83e908d6 0xc0c30582dd17d2 0xa46028841f0c26) (w 0x118c14180b10359 0xce40b7879f08d6 0x172429a8769134e 0x1454028841f0c16)) (q (w 0x2c63d98189100a 0x8b40b78073034d 0xaf408488bf0ade 0x1440b0841f0162) (w 0x18da058c7b30312 0x25c461686b90076 0x2c40ac825716ae 0x10c424287b3046a)))) (q (q (q (w 0x1c4428a844f03b2 0x1d6c42587550d22 0x20142f187531066 0x99a01dc7d30312) (w 0xec40640b185ba 0x62413582910162 0xee13481491856 0xf5c1fb870109d5)) (q (w 0x1c2c314850909ce 0x1cdc3ae875f00c2 0x8dc2f0812f11aa 0x1f4c3e287870556) (w 0x121401d895f08e2 0x12cc13481890bf2 0x9ac2278c2b03b2 0x184c4ad403b8292))) (q (q (w 0x52602888168213 0x136418e403b8076 0x20cc3f889db0f66 0x17743ad86cb0ea6) (w 0x6b62d5803a834f 0xec116c5a913c9 0x332401d4267835a 0xafc0d341ad835a)) (q (w 0x2be43d98237157a 0x1d6c42587f10f8a 0x20142ee87530dda 0x99c02886130076) (w 0x69e3e9818904d2 0x1a5c08f83611159 0x16a40d681a70c16 0xec0c480510c26))))) (q (q (q (q (w 0x2a420c4c26704d2 0x35c25841a7883e 0x1f41318512835b 0x6242c9803a84cf) (w 0x1f4c47387f08077 0xee01d81488313 0x107c2228b6d1651 0x9a605988128293)) (q (w 0x1aec135cc6f1059 0x1d5435c83010652 0x10541fd85dd190a 0x203440987f104d2) (w 0x27fc2ee87550d72 0xa0e1d887c484d3 0x9a2148ccbb12f5 0xa8a134c7c5046e))) (q (q (w 0x1114594847b106a 0x85401d8609083e 0xa8e1ec845e8527 0xd9c218829304d1) (w 0x35342d7803b09de 0xa4c10382688527 0x182427783670862 0xa4e10a85af0076)) (q (w 0xce442585351009 0x2c2ef83190eb6 0x81c14e81910baa 0x126c24e8c2b083e) (w 0x27fc1b3843104d2 0x30ac0c8809c840f 0x81c1958269093a 0x13bc1b384310526)))) (q (q (q (w 0x16bc10a803b0c12 0x2b9c432845e813b 0x13cc04e80348323 0x276028881709ea) (w 0x212401d8d4d0291 0x107c04e84ab01a6 0x2014428849881a7 0x20c44ff8cbb03fa)) (q (w 0x130c23d80330806 0x34e047803b01a6 0x5c2da83ed0701 0x11ec4ff8cbb03fa) (w 0x34e04780d30076 0xd2420a8059020d 0x1aec35f826b0c7a 0x196424c82fd0652))) (q (q (w 0xfd41fd884b0dda 0x1d6c3a9875d02fe 0x178463e8af3111a 0x204c3c388050f66) (w 0x10c4083ccbb101a 0x34c047803b06ce 0x23c16e8c56811f 0x74a047c09d00a2)) (q (w 0x107c2d78c010b5a 0x274047831b048e 0x23e02888171976 0x11b423d800500a9) (w 0x4d40d340558076 0xec04e80d3883e 0x1446768c56826b 0x52609a809d011e)))))) (q (q (q (q (q (w 0x16bc0a480d719a5 0xe2c0a988a88293 0x27420f81490962 0x5242ae8bfc8293) (w 0x54e20f808f013a 0x10c41488979020d 0x35c024839506ce 0x107c258868702a6)) (q (w 0x1314047809d0076 0x28fa024c149026a 0x9a2083c3e5061e 0x1284083837f08da) (w 0x524022804907be 0xec1b3841f0862 0x205c09a808f013a 0x14440b8d4d00a2))) (q (q (w 0x203407888048093 0x2766898048811f 0xea09ac5ab0091 0x52604e80d381a6) (w 0x20120a9c22d0091 0x7f642581a791d2 0x205c103c5dd0eb6 0x100c1bf8339048f)) (q (w 0xe8c5fe4269808a 0x54c134826b8062 0xec028841f08f6 0x4d402485a30986) (w 0x8b20a9c09d0292 0x1792134c049026a 0x1e1c3d982670f52 0x281440987c50fe2)))) (q (q (q (w 0x1cfc41986ed100a 0x1d543ad87530d22 0xa4640b82678bba 0xce4335800b154e) (w 0x76401a80ff048e 0x1442d181351856 0xec236826904d6 0x12404e815318d2)) (q (w 0xa620a9c149083e 0x2ab4148424788f6 0x3fc06b84b10ae2 0x30ac0ec85a9006a) (w 0x54c1238135045a 0x5242d1841f0076 0x5260288049013a 0x1254236820108c9))) (q (q (w 0xec20f81530292 0x1f120a4c09d026a 0x168c02441538376 0x80669f80488377) (w 0x1c44116c50d1a9d 0x91e40285df0eaa 0x11ec1748017102e 0x2772134c0450636)) (q (w 0x3fc133426b9a52 0xa46197826b03b2 0x14423d8bef04d1 0x8044eb809d0376) (w 0x107c024803b0292 0x118c19c820684d3 0x205c134829108da 0x8044eb800b154e))))) (q (q (q (q (w 0x6ec1958049083e 0x14401d8149013a 0x2e2a100c0490b52 0x5c1334207802e) (w 0x76421f82e9048e 0x3fc06b826b0956 0xcbc20f85a9006a 0x80418a8817008a)) (q (w 0x6ec18d803b0092 0x4d40288149013a 0x15c40d6803481af 0x4d406b8aad0b52) (w 0x2741008049083e 0x11940488d3e81af 0x107c06b849508da 0x27410080490076))) (q (q (w 0x309c048c5a10093 0x63c1228274813b 0x152c0b040d785c6 0x34e04e80d281ff) (w 0x1d4c41981530f0d 0x67209ac8170bbe 0x4d40a4c03b08da 0x54e2008378826b)) (q (w 0x12a425580d9006a 0x216c4024161883e 0x27c05c418f93fe 0x63c24a828100ae) (w 0xdfc00b833906ae 0x4c401a84010712 0x2c4262841f08f6 0x24423d81611856)))) (q (q (q (w 0x12401d805101fe 0x54c258409f813a 0xdfa05ac0b501b6 0x12c430581070b8e) (w 0x2d404f80d905c2 0x12407f841f08f6 0x27e04e80510076 0xec20f80550169)) (q (w 0x26c01a40558092 0x2c40a480550b3e 0x27c06984c51856 0x14401d804901fe) (w 0x12c202ac091013a 0x904305409b820e 0x44400b83890b8e 0x12407f841f0b3e))) (q (q (w 0x154048809d00a2 0x44204fc03b08f6 0x2c62008389002e 0x16642e382070221) (w 0x2c401a82e50c16 0x12407f809f1502 0x154048809d00a2 0x4d204fc03b08f6)) (q (w 0x1032058c051013a 0xb041d984d90562 0x1f143f8880511aa 0x8c4348870b0f0e) (w 0x205c2ee87550eba 0x2d42368afe816b 0x2c42cc859f006a 0xec1b38051083e))))))) (q (q (q (q (q (q (w 0x24404e80490b76 0x30ac0ec84b300aa 0xd202ac09f01a6 0x167c0e9409183ae) (w 0x12420f8c010b42 0x2daa04fc055013a 0x61413a4017802e 0x2c00b80b1151a)) (q (w 0xd4088809119ee 0x167c25886870c56 0x27c4178c010b42 0x2740248051083e) (w 0x164c01d80550656 0xa8c3ac40178092 0x16bc125403b8ada 0x10d4648404989de))) (q (q (w 0x1622028c16301de 0x26cc5cd888d02ba 0x1563eb87db0af2 0x19ec36781bf0075) (w 0xc14557803b8c66 0x1d4c37687291132 0x15e44ac86ff050e 0x5742ee87550e22)) (q (w 0x1afc1a440919736 0x2cc45883f50c66 0xc8404887e9137a 0x1c444aa86ff12b2) (w 0x1c2c3ad884b0eaa 0x1c4402a85dd0eba 0x1d6c425873f0eaa 0x2462ee87531066)))) (q (q (q (w 0x18d403f8ae10c29 0xd1c52683450c66 0x10241828a2b0f86 0x1f743f587ff155e) (w 0x1d5444c87110122 0x1fe2ee87530dda 0x1e6c21982c90f5d 0x18cc02887850c7a)) (q (w 0x1bfc565812700e6 0x2abc526845510fa 0x1fb440488010266 0xb7c03f87df1952) (w 0x226438889ff03fe 0x1d6c42587550d22 0x1c2c3a986ed1066 0x1da2028c5dd0eba))) (q (q (w 0x1ef433380810302 0x261c1d8879d0c7e 0x1bb42048a2b1612 0x8dc53c407f82ba) (w 0x1bfc03f87bb11ee 0x1d4c5cd895513aa 0x1d5434888990e22 0x1542ee875b1096)) (q (w 0x1cfc3aa871113fe 0x1d4c419875b1096 0x16c439b40558bba 0x24f455782ab046e) (w 0x1f743f587ff0f7e 0x226438889ff00aa 0x1d6c42587550d22 0x1f0202ac5dd0eba))))) (q (q (q (q (w 0x1d4c028805503be 0x133c24281ff0bba 0x16bc0248367002e 0x401d404989de) (w 0x1ca440386ff12b2 0xee40885790e22 0x5bc42789f30f61 0x1c74515876900e6)) (q (w 0x27341a283470dde 0x273401d84090a2a 0x230c20481ff090a 0x1f8426784ef0fde) (w 0xa1c4018515002e 0x12440580c105be 0xee00b84ef0b5e 0x2592024c0170fc5))) (q (q (w 0x16bc01e405195de 0x168401d801700ab 0xa2201dcc270b56 0x1fe15682f503b6) (w 0x2463a98d410e89 0x315a041c4dd0105 0x186a04ec03b05be 0x27e4ac86ff155e)) (q (w 0x1d4a04ec5a10139 0x10242ee89ff0506 0x1242d7809d0b56 0x24604885dc8163) (w 0x205a03fc0cd00fd 0x16bc08440b18162 0xec04e80b10fe2 0x5c02a85ab0b42)))) (q (q (q (w 0x276192891a80ab 0x2dda058c4d90609 0x2d62df85bd01d2 0x306112857b0b7d) (w 0x301a058c3470161 0x166402e40cd81ce 0x209202ec0170122 0x2c40418735013e)) (q (w 0x1c444028409101a 0x1d5444c875b1096 0x1ecc2f087530dda 0xa8202ec05d0092) (w 0x1fc2048c0d905c2 0x79c048405d80ba 0x184c2cf803501b2 0xec16e82430c16))) (q (q (w 0x17602e801700aa 0x17743a98d410761 0x12402e87c50812 0x1f4a024c8170fe2) (w 0x154664405d84b2 0x24601d8049017e 0x16a40488055197d 0x250c3be40918092)) (q (w 0x34e2d18048813f 0x20432e807f063d 0x9840bf817d104a 0x8f415f895701ca) (w 0x18a43d980b10106 0x226435388330dda 0x17843aa87530ebe 0x20143f187c50812)))))) (q (q (q (q (q (w 0x24424280d30fe2 0x2cec305407f802e 0x12403f8c6b0107 0x1242d4803b00aa) (w 0x2451f4049902e 0x5c01a80d9039a 0x12421280550076 0x46c04d888880ff)) (q (w 0x5a2048c425023e 0x32ec2ee875b0e7e 0x24459e40b19026 0xec0248055006a) (w 0x20144ff888e81a7 0x1e1a06dc0d30672 0x1d740068659127e 0x22c24185df0706))) (q (q (w 0x22b42318c0100e6 0x11400b80db0d86 0x34c2da85c700fe 0x109401a80910c16) (w 0x116024803b00aa 0x27a03fc08b1645 0x168c02240918d46 0x18a415e8222813f)) (q (w 0x1fc2ef87870ebe 0x1a5c04f888906c2 0x114041811f13ae 0xec2128055006a) (w 0x1fe2d680458092 0x2c2041c3ed0089 0xc41688c1d0b3e 0x1094041807f008a)))) (q (q (q (w 0x1142d480490076 0x20e2cf861280ff 0xec03f82dd0c16 0x6f4022407f808a) (w 0x11603f803b0092 0x205a024c0d9147d 0x1541204045808a 0x11400b80c680ab)) (q (w 0x27e13c81ea80ff 0x176409805d1019 0x5c022860d1565 0x31e45b89448163) (w 0x2c40cb80d38436 0x36e022860d002e 0x2a3440e8353183d 0x147c07a8c1e81cb))) (q (q (w 0x28fa074c54f06a6 0x39407480dd1812 0x2fc41e380db0062 0x5c0cb803d0076) (w 0x2c4022860d00fe 0x3d44a240dd8c0a 0x3742e985d701b6 0xf430680b10a9e)) (q (w 0x152058c045002e 0x2c4305803105ca 0x1140cb807f0076 0xefc4a24055802e) (w 0xc402a842b085a 0x11401e859900fe 0xb942cc80d3002e 0xf401d80b10c16))))) (q (q (q (q (w 0x11403f8017032e 0x16640648ab280ab 0xf401d8055084a 0xf42d18017008a) (w 0x182a00bc045002e 0x40c130403b85ba 0x10444c74045820a 0xdc459b850880ab)) (q (w 0x1b9c44c86cb0e0a 0x5e442c89a680ff 0x1084211800a8163 0x36e25a87fa81a7) (w 0x37620584090fcd 0x36e06e80db0871 0x39627d801709f9 0x154407a40e98242))) (q (q (w 0x17c207fc51d01df 0xad431941038aa2 0x12d43f141058c2a 0x12e409541078ff6) (w 0x4462e383888213 0x2ee205dc08d0175 0x34d423341278b02 0x31a4023800710d6)) (q (w 0x30e2095c41d0892 0x4c6018812111e2 0x11bc20e8ad310d5 0x4d60988c148267) (w 0x1a7c3b0877f0281 0x50635688910d62 0x206c35688910335 0x1a7c3b6819a8293)))) (q (q (q (w 0x8740d7816f163a 0xb2c12b82f902b2 0x1e1c3d9812f046a 0x15c0a4881b0036) (w 0x22440cd881a8293 0xcc20a4c1490d1e 0x31a40368309004e 0x133c61c886b008e)) (q (w 0x9e237841d0292 0x290c04b812108c5 0xf2419880070612 0x107401384470892) (w 0x504555402788de 0x206c3c387b30f8a 0x243c16581ca808f 0x5065ee80a880db))) (q (q (w 0x1f5a0a4c0dd0b19 0x2cca06ec14901ba 0x46e152829f0236 0x3763f9801701b9) (w 0x4bc26a88dd1761 0x1e1c3d9881b0ff6 0x54e1848b148293 0x1b120b0ca271741)) (q (w 0x1fe41a6807505fa 0x1b24053817106de 0x3c09786550d3e 0x54e28f815280eb) (w 0x1db434f86f102c1 0x1ecc40d8ca71222 0x13543fd41618f0e 0x1cfc59f41699036)))))))) (q (q (q (q (q (q (w 0xff409785090e12 0xe442b34171844e 0xf140908466831f 0x4841e2419b87de) (w 0x1c843fd419d88c2 0x5843f841ad8cca 0x1ecc11a804682c3 0x6ee2cc8160808f)) (q (w 0x271c03984cf00d9 0x282c40d80271102 0x15243d981bb08de 0xd402681a4804f) (w 0x119c27884ed15be 0x1db42fe41a588c6 0x206c16588c10d3e 0xd5409d41bb8f66))) (q (q (w 0x25c09941bd87d6 0x73c42a8c690426 0x6940de81f9006a 0x13c405f41cb883a) (w 0x7d40d740bf85d6 0x4cc0e283750056 0x1cc2248c7f08ce 0x1a7c12a856f00ae)) (q (w 0xbdc35887130d26 0x72c15481c31852 0x1ecc11a82cb017e 0x10740fc850d0a66) (w 0x12dc1c68492817f 0x197c320861f0196 0x1a0403c82b3056a 0x1b443486b7007e)))) (q (q (q (w 0x5a45d888af0d72 0x8d440d82cb0ff6 0x17640a581ae807f 0xbe41248375043a) (w 0x18a40de800b06c2 0x1c440d28309038a 0x22bc1548c690ee6 0x2fc0f282d10bfa)) (q (w 0x5bc0be817f007e 0x107402382870376 0xb2c3c38161025e 0x14cc3d982351036) (w 0x240c2fa403f8a1a 0x2fe13e8b11008f 0x9c308403f807e 0x2cbc2a8827d0bde))) (q (q (w 0xfe01f8805004f 0xa541fe84df00e9 0x2adc52e86b10fa6 0x206c16588130c22) (w 0x14cc3cf844f0f0e 0x1d413f8ab880eb 0x5843d9803f1172 0x1d60838148807f)) (q (w 0x1d40a4c0ab1491 0x11c2f9403f807e 0x102c4cd8bb0808f 0x104427189d28297) (w 0x2d4427189ec82fb 0x6ee0f681ae834b 0x14da0dec1f7045d 0x7162e6823b14f6))))) (q (q (q (q (w 0x72e1d683110a8d 0x10a0e6c8f51315 0x153c4e381cf87c2 0x1dea0e9c46f06b2) (w 0x102c11f41d7864a 0xb8c1728cd283b3 0x94c0758a6483b7 0x60ae800116ca)) (q (w 0x77e5a7887b16a1 0x12ba057c0af0035 0xfbc1e240d181a2 0x119c0ce846283cb) (w 0x59c0dd8d26833b 0x3154017820e82cf 0x79e28b8a7c8377 0x7b62d68c750c15))) (q (q (w 0x1fea0fac40b1619 0x24b443341f78816 0xe5c2bc828f10be 0xf6430e867f0da6) (w 0x1ca4568848f0082 0x17ec09e876b0d6e 0x102c47288e90c86 0x14341908327133e)) (q (w 0xd741f78c388083 0x81e16c8b388403 0x84e21484270015 0x15d210dc22b121d) (w 0x1f8a10ec5d307d2 0x104420587f1150e 0x11cc10984648447 0x8c65a585bc8457)))) (q (q (q (w 0x44e08a811304e9 0x96c11d82b5160d 0x4565af825716ca 0x8f600485210759) (w 0x141a11fc16b0361 0x9064e5812f0912 0x1574072c3ef01c9 0x2d2413a42478c16)) (q (w 0x11a40188c208493 0x73e0e7804308c6 0x16a42d58a010069 0x75e0eb877c8497) (w 0x2d945af810504b5 0x313c045827e820b 0x180c2fa846918c2 0x29742a783590c22))) (q (q (w 0x66c064425588e6 0x326239854f06b2 0x1f6a0a5c4b50295 0x24ca0cdc7f50816) (w 0xe3a12dc3430a76 0x233c4fc42618722 0x2463dc82ab0122 0x99e3c08a550fe9)) (q (w 0x9a63c18af70fed 0x99c25a88f51395 0x20043ed819b0f96 0x1f720cdc7810fea) (w 0x116442e426784d2 0x7aa134c2130aa2 0x1814134826b883a 0x17602e809084d3)))))) (q (q (q (q (w 0xac02e80cf054d 0x6bc1e7815903de 0x218411783ab0b16 0x59c19985af0b46) (w 0x154442e818701ea 0x109c10985d70ba6 0x18342d684050036 0x7b420e8425098e)) (q (w 0x1f4a02ec26b04d2 0x204c3c3879f02e2 0x10940838213030a 0x246305860d083a) (w 0x9b2067c5a91a7d 0x10742eb8091013e 0x13dc0278d228123 0x10a4213809109f2))) (q (q (w 0x1e1c58687e28123 0x10942678407020e 0x83c0f5409f883a 0x179c2f5801b005e) (w 0x15d401483a681eb 0x5340da81bd045e 0x16d40f581bb028a 0x6c2f585e701ea)) (q (w 0xd3c3e240f58c1a 0x5163c387b30fc6 0x25c56f855d185e 0x182c30680f508d2) (w 0x84c2e98361013e 0x10742128429084e 0x174204bc09100ba 0x66c37282670a2a)))) (q (q (w 0x1e1c4e587d2813f 0x59e38380f59026 0x27c3364171820e 0x183408381710dca) (w 0x25c27b860b0b52 0x107421284070122 0x24e43f1405d80ba 0x1940eb40918f0e)) (q (w 0x24204bc439086e 0x41c20381670dca 0x51204fc425083a 0x27c2cf8c6d1982) (w 0x1e7a02ec41d00ba 0x27e3f187d3113a 0x3be2eb85d301dd 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93090387505631892080975896),(1,224854557343762),(9,960730933800335960648701935640),(11,2089179),(17,224855228514332),(19,76775977064527935424610473),(22,222656339492894),(29,1153061707239088311),(30,136904634491092),(31,1144051209046769816),(32,8539208914063286591853024137355333),(33,72544109439018734414512264),(34,1396146124410331167),(35,1144051209046786217),(36,579423041849166354041236054175),(37,106663500800151),(38,819753549076562071),(39,122609707712663),(40,1607847196626591792),(42,1540281106178695193),(46,9408960992110748172440),(52,10182981049200192692242),(54,69825297047574),(55,129758010237125),(56,1121528812796190873),(58,1144034166348103832),(63,844302915038301849454167556136),(65,141304358961359),(71,1630431723404492874),(72,1531340431739813970),(73,69825297252384),(75,102766516987534227232432210),(77,8634076146023964139674),(78,544982289659535380),(79,954873083440283673),(82,1261090910939324436),(85,1144051209248342203),(86,8670969634170376511647),(87,119310434623625),(88,3800470662187441266724),(89,66528037658704),(90,7464768567526668067292617386475548),(93,534855084556336815274430972040),(94,7969853728537095381128),(95,1144051209046663321),(96,202317723689005),(97,139652339662951),(98,11275329595),(99,1121528264315707545),(100,9187519004480523354313),(102,96718234898156650234232876),(103,17114685598),(104,8117553796212875059357),(105,14295916706),(107,1148518522038804630),(109,1531343734435389460),(110,117661972283475),(112,9187519002281768575177),(114,14967029918),(115,175926021586973),(116,122609909481623),(118,193520354959381),(119,1121523314969731241),(120,1630362445917511754),(122,1585399023652765788),(123,1080963977402212434),(125,1144046262452404392),(127,9187537021625664159913),(128,1245217),(129,1153058409308160169),(130,11363536659263063752722),(131,14631469149),(132,1585318751988064281),(134,7018411948854286449054533474811925),(136,77682376285837326774993032),(137,824256599485063327),(138,1387155419105099796),(141,9371792768990950342826),(147,213312839983132),(149,616563660768709048951132160152),(152,616563660731806546457431105687),(153,75264118741675603815604374),(154,41376886855392946000521438505370574997),(155,195720317820963),(157,569519521534910338388012220568),(160,1535745066797269000),(161,124825206662251983023669283),(162,116560716284056),(164,1144051209248342168),(165,572007186159927351),(167,199027712671818),(169,596757225156374019388514566306),(171,70729318639943150436868250),(173,69822948122649),(175,196819494297667),(176,139652339515544),(180,17047437407),(182,70729171052474814881349786),(185,196819493920803),(187,196819493969961),(190,572013783632502857),(193,1603407916885942308),(196,1612406327765426214),(197,12214853695),(199,13355929156955920883791),(200,3320792278522405650501),(203,136903896236219),(206,574474002033400409435856814278),(210,69825095983126),(211,24026857542),(212,12544168821175362150437),(214,1531343733495922773),(224,6369414459848860486064506487029797),(225,1679549),(226,108202661236105553545338910),(227,855785096552456355),(229,70126220951341723637317798),(230,1589821252104265801),(231,4868352774344556582668953011290248),(233,75264487748615772428640392),(236,38387195243446457565093961),(237,140203236253879),(239,572007186294095894),(241,202317723467821),(242,8560329705974935371934),(243,1878057675569782834),(244,1603450799047196717),(248,8634080632029593223327),(250,423388948615307289),(251,14630428755),(252,129206710657187),(254,28523151430),(256,1121523315238412495),(257,1914091971288031279),(258,96725281694003295951323168),(259,8670811988391068295322),(261,382846104192229401),(262,15680011712221449371686),(265,14430134434),(267,69520023853916902279889046),(268,170436516626454),(269,572011035054719031),(270,1062978718837366954),(273,1153058409374507091),(277,9187478466035623149718),(278,195724344877124),(280,111234383782268798545707087),(286,8560329699376321839267),(287,70124486714179673029623944),(288,106389641500119577322397721),(291,77380661375806427918680254),(292,69520245214845786794508438),(293,1153061708111732919),(294,4169328977519896174622),(298,9187559539625948684456),(300,62129588314185),(301,31133455840301347552960550),(304,32342123319908009335046172),(305,1396146124410445846),(306,11437553315291882373142),(325,1121514518205628585),(326,14462634706242028232770),(330,900812294652305502),(331,38386863152508585210470425),(333,188572553052192),(334,67405768890801585246396594),(349,1049463522445557957),(354,131956831748204),(359,8539208914063286560323427423821860),(361,213860716535842),(362,1540282755446251587),(363,210015244181551),(374,1153058408100077721),(375,1153058408100339881),(377,127007687368867),(386,1540282755446382662),(387,59485042142223985992118412634090602514),(390,102265856598078),(406,1630362445917511722),(413,1477228511432826888),(414,1878054926387920932),(415,1477228511835529224),(438,12101392913613734617113),(441,1144031959673643067),(443,8560329705973794463902),(460,13209309965288223506479),(472,227055728476219),(473,1697913690542153753),(474,1720444882483011646),(476,195719647174733),(480,115460667695267),(486,131957301944492),(489,4685936919366223913033),(505,66523809259540),(521,139652272644191),(535,981902380739748003),(594,196825936912487),(598,169330495610909),(612,463924641648795689),(616,188022595969094),(628,12618144951404268347417),(653,1878059874593038386),(670,1612347497383510054),(678,986394983572717723),(687,8560118005450527793189),(695,170428463505430),(697,71032767728592055201939643),(711,837739355384012825),(715,64986552030362042941857945),(729,968378385838825619),(732,15906349212),(737,1657386792527724585),(763,1153058407294771353),(775,990912328639266975),(778,213859441066002),(779,1612417316372013129),(780,216058464321554),(781,216059135492124),(782,218257487577106),(783,217708402933788),(784,684598826581549141),(785,1144042963648364582),(786,3615976216347537866788),(787,1486240109874995269),(788,3547457),(792,3252489),(793,213310356422684),(794,2878034374362090684444),(797,233103042428978),(798,213860246470686),(800,217708537167902),(801,231453774987314),(802,235302065684530),(803,56630352240681),(804,3219733),(806,1531273906789957709),(810,3449113),(812,3514649),(813,3547417),(817,999917329072120009),(818,13422469189),(820,3252519),(825,3449129),(826,3481897),(828,3547433),(829,3186987),(830,3219755),(832,218259165700130),(834,3514715),(840,3416373),(841,3449141),(844,3547445),(847,3449143),(851,3416379),(852,3383643),(853,3615976216347537866802),(859,3416411),(860,229254751731762),(869,3481929),(870,3514697),(872,3219787),(874,1441214006856900640),(876,68311909709049317496742046),(878,3219821),(882,3449173),(884,8117553787416043864223),(886,3383639),(888,3449175),(892,20670013481),(895,23891632173),(901,3514721),(902,972894631594852509),(904,3416421),(905,3449189),(906,25636626487),(911,24093122622),(916,3416427),(918,3481963),(921,1783485383003439132),(927,3481969),(928,65289853509024612403929224),(932,129206912049330),(939,1540370724900470806),(954,128657827389637),(956,1121523865060974745),(967,195720318058537),(971,202317723443269),(980,24696987725),(981,1062978719843958959),(993,195720653889581),(1004,7969898738139854856261),(1020,12101424440460393652249),(1038,8523301092793580413097),(1039,7969961829224420925593),(1040,8560329705973257412771),(1041,66527030820914),(1042,215509513912350),(1043,2877989338365145890834),(1045,145690391314460),(1049,3383607),(1051,3615971712746970824724),(1053,25692477869171840758489106),(1055,129208120131762),(1056,3800452668132514504777),(1057,11437445230550093021225),(1058,8560262138234816569415),(1059,3481957),(1061,3481959),(1062,1396163717200535577),(1065,66527030706212),(1067,2941225),(1071,199019188805674),(1073,13356228766),(1075,1342104578082299938),(1077,1121518367436087446),(1078,25636626519),(1079,195720318345252),(1080,1603335349118509092),(1081,3383655),(1082,4685914399168258334775),(1083,968391031363518614),(1085,3137879),(1086,1612345298024849487),(1087,4464440851153048338457),(1089,195719982514212),(1090,229255087161380),(1093,3088753),(1096,3383679),(1097,139646097670206),(1099,99141657449598617896943640),(1100,3416405),(1101,999917878962200774),(1103,17047027771),(1104,3984960641266122113097),(1106,972895731105456151),(1107,3137657),(1109,544986138151632964),(1110,986406529182982294),(1111,1030031402612741356131510050866),(1113,968391030155190343),(1114,1058466323385409690),(1115,136902687924377),(1116,139653413257384),(1117,227057674731582),(1122,14363033683),(1124,1153058409979502793),(1125,1040435979809480854),(1126,8523817054),(1130,66526762467353),(1132,113262516822174),(1133,1391629878721413128),(1135,23690469470),(1136,69825297350688),(1137,210015244443710),(1138,24025817126),(1140,24025817158),(1147,46733874995221),(1149,1585329197550215200),(1150,210015244394575),(1155,10920981438528873594905),(1156,3468402264857574424596),(1158,4685936913318104604734),(1159,210015244501047),(1161,828762948695810071),(1162,1720444882482847799),(1163,1585317652476911648),(1164,8523224525002509672598),(1167,216059739791394),(1168,10330505466592283009044),(1170,70126220762173494508462216),(1171,999920078253891738),(1173,32342123319906909152313362),(1175,75263823593768775262331042),(1176,66526561083412),(1177,12618036868861838114889),(1179,1603340847549161545),(1182,20670013476),(1183,153933305790472),(1184,175925820317728),(1186,16108044456),(1187,175925551824927),(1188,175924880646176),(1190,351322555464122401),(1191,153933574250518),(1192,409875400551432265),(1193,1603413424443506756),(1196,195720251088973),(1200,959382179283705925),(1202,1657386792527667248),(1203,202317723697225),(1204,170428262178838),(1206,8634112169872106864802),(1207,3984938119419493163033),(1208,66527702040612),(1211,195720318378020),(1214,1531274456545771549),(1218,17047175336),(1219,186922681647133),(1220,1531274456680013892),(1222,202317723697193),(1224,193520355475481),(1225,878301993499820183),(1227,235860075986976),(1228,196819494035491),(1230,3615944684551599964201),(1231,3449191),(1232,25637666910),(1233,3137847),(1234,1585329197550370889),(1235,1612345298024587305),(1236,1387155417830031385),(1237,1121523864994128056),(1240,117661166788679),(1241,195720318345257),(1242,59380540686404),(1243,126038486647647109917327396),(1246,196819762864198),(1248,1144051210657792216),(1251,1040453574143418569),(1252,193520221159449),(1253,1585329197415997465),(1254,3800470683630535589958),(1256,1148554810352017561),(1258,195720653922345),(1260,25636626491),(1262,999919528095088794),(1263,828762948696006695),(1267,14094141235262794285183),(1268,129207314702514),(1270,23019380830),(1271,1441214007192395801),(1272,124258908332215),(1274,127242910916704578211946521),(1275,1603343596327903268),(1278,128656686538949),(1279,15705358435),(1281,1121517267924459668),(1282,12483739699),(1283,3615976216347537907753),(1284,860257354729111590),(1285,1148554810352271576),(1286,12988048106798344429600),(1287,8523251547150365376681),(1290,8523817051),(1292,17047404665),(1293,193528878317600),(1294,3615976216347537719321),(1295,855787295844130979),(1296,8560262138230790037575),(1297,229255422640164),(1300,4169450608248899756111),(1302,1878060424416108612),(1303,1540300897656692806),(1304,193528073011232),(1310,4169328977519896150044),(1312,140202699579566),(1315,119861129764959),(1317,1153058409308299417),(1318,186922681647181),(1323,1121515067961434281),(1324,1121514518205620393),(1325,14631485535),(1326,1153058409308414153),(1327,1153058409308397769),(1329,1153058408100192409),(1333,202317723467817),(1334,27506124907062259125338139),(1335,169328146489385),(1336,66526628192275),(1337,7932955736791659724953),(1338,299607182058628102668637421596),(1339,1585318751988457545),(1341,31132717844412317951049746),(1343,8191327264458147291289),(1344,999917329071923353),(1345,1261048030589820950),(1346,126038486647647109917327401),(1347,1153058409375523029),(1349,8523364151435908554902),(1350,13020618931),(1351,193520355352608),(1353,102770059122647514673905689),(1354,841835799856399728057218514974),(1356,481941790480973874),(1357,186923151433747),(1359,2804202359321729925138),(1360,15052921508301967499330),(1361,12765570287405265018909),(1363,129206710624419),(1364,1585329197550215197),(1370,1441221707330707497),(1373,1860043277261791302),(1375,33852911673072115048087580),(1377,196269402898482),(1379,23958904926),(1380,572019282264440900),(1383,1544752266052026376),(1387,9187518980837935972488),(1390,15504007314),(1391,100065961246871),(1392,27985068067),(1394,486442641329258546),(1395,1459212463790161989),(1396,169331434946596),(1397,1603450799382822948),(1402,855786745484386458),(1403,186923084324889),(1405,75264524574546076341141640),(1409,990912328840634522),(1411,3136257265096450080786),(1414,423388948212629529),(1415,1333127614860410916),(1417,26106159122),(1419,1004406083547381919),(1420,66527702040617),(1421,1585317651738239001),(1422,1396185707164614694),(1423,20669939757),(1424,25636626511),(1426,66527634800690),(1431,1121523315305283753),(1432,9408897926320587399322),(1434,1612345298024915023),(1435,342297763620593673),(1440,202317723410473),(1442,169328817528867),(1443,14315177848892333588552),(1446,828762948696006679),(1448,1540300897656692758),(1450,175933739221052),(1451,195717969240100),(1452,12617982821817884336153),(1453,8080646800015889784982),(1454,1540287703517159497),(1455,20669898772),(1456,122610245099694),(1463,210015244476503),(1467,4169315483214023999516),(1469,231451761541156),(1470,1121517267924459716),(1472,13020651699),(1473,1062978718233223331),(1474,199019188805706),(1475,1153058409375260841),(1476,1153058409979240617),(1478,1044962122311188519),(1479,4685914397519326462002),(1480,124808261599429),(1484,11208171623),(1490,25636626479),(1493,1121523865061089433),(1496,210015244476471),(1502,233661656743974),(1503,25636626463),(1504,11216124833512066236456),(1505,193521361985568),(1506,175929175679008),(1507,210015244443679),(1508,508958439838654489),(1510,107212853936277),(1512,1720571878760570927),(1514,89620667891861),(1515,4685896380920652873750),(1516,1148520721666203814),(1517,10920801280799883427865),(1530,195720318345284),(1531,1153061707239186583),(1538,1004412131129745566),(1546,819742003801809045),(1557,121510733455532),(1559,1058450378587398298),(1563,1121513418693992617),(1564,1121518367436087494),(1565,136901614297225),(1566,279256165601640484),(1567,14698569890),(1570,8523224525002509721750),(1580,16175128734),(1581,15772475550),(1582,1827007),(1583,113262516986039),(1585,1040449724778561682),(1590,140201558532279),(1592,1153061707239243959),(1601,842270998262964375),(1606,124259512524978),(1608,66527634685988),(1613,127007687327907),(1619,17047404639),(1622,195729177788484),(1627,127007687401635),(1629,16108044397),(1635,12483289151),(1640,12483625087),(1646,968380584794800279),(1650,67103500542408131735937186),(1651,102266796236863),(1653,8670969634721742938274),(1655,27717001310),(1661,63475763668198435427893396),(1667,124258908389563),(1670,8707921672961711890605),(1675,12618608891992795234386),(1680,581897108391433735659549286578),(1694,126456052383871),(1696,1917027),(1699,1878060425422848042),(1701,1376293),(1703,195724344836164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2226271 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3204fc09f0f0d 0x1f8c083878702d2 0x17420e8425080e 0x8d41658c3c80bb) (w 0x10a413d80ba82cf 0x7205dc477083a 0x175c13d80bb0b2e 0x275202ec05d0426)) (q (w 0x146113857900a2 0x1f1205dc279165d 0x5c66a087e306e6 0x5aa0a4c0170291) (w 0x5ae56b892503e6 0xf400b86110205 0x2d6a0c2c14904fa 0x5c421284770116))) (q (q (w 0x5c055818518b2 0x2cba055c149007a 0x5c623e814984fa 0x5c5978279004d) (w 0x11bc0b040278156 0x5c40c68017030b 0x5aa0c3c0270156 0x5840b5c55104f2)) (q (w 0x154400b8187047a 0x9c23c801b08de 0x642013c0ab02e2 0x23e04785bd07fa) (w 0x1c744cf87290e7a 0x30e419c88e9136a 0x10c424284cf1452 0x61e4098805101a)))) (q (q (q (w 0x1ca439f8231011d 0x1db43b5876f133e 0x201440685fb1592 0x61c653408f9026) (w 0x206c2188485011e 0x1844543408f802e 0x32ec4ff808e830f 0x1de2047c0270156)) (q (w 0x1064551419188fa 0x1854011886709ae 0x1aec35e867b0c7a 0x6be09183768337) (w 0x6d663184611195 0x207c53f812310c5 0x16cc0da41bb88ee 0x11dc53f881f0376))) (q (q (w 0x246410941b584f6 0x9ec04681b50bae 0x6761ad819c836b 0x324043c08715b9) (w 0x143454240c99516 0x11f42fa41bb846a 0x9c40a88216837b 0x184452541518baa)) (q (w 0x1fc414b878683af 0x7ae40d87c50f66 0x1fc20c5c18b1035 0x20143fd87d302fa) (w 0x5a44d0417d9036 0x7be0c585fc83db 0x11d4234420f9036 0x21fc3e9421786aa))))) (q (q (q (q (w 0x1404c422f8f3e 0x1600280de8133 0x2a003c00701bd 0x14c0054037806e) (w 0x1ae035800a80a7 0x2a32005c0d50015 0x90c10340d5903a 0x81e109892e81bf)) (q (w 0x55a11ecc3f19c9 0x9142cb400b8016 0x63e28a818e82af 0x34820a9c00902a5) (w 0x136c5eb4267951a 0x8c6286823084d3 0x10e2135c3fd1025 0x143412d41418282))) (q (q (w 0xa0606985d884ff 0x170a141c12118b5 0x39c066863d024e 0xcf2066c227128e) (w 0x95a073c5cb0b9e 0x2baa144c23b00be 0xa3e2c182b302ca 0x894516873b12c9)) (q (w 0x2b82112c3250b06 0x11a148c15d01ce 0x277c13f404784f2 0xc6c095427f921a) (w 0xa5e3068b888527 0x267c22b89130a79 0xa662fd876d0de2 0x3fa151ccdd0265)))) (q (q (q (w 0x47c04c42ad81aa 0xdc403280108133 0x18cc1de83b7087a 0x5940ae82d30c5a) (w 0x172c429893702c6 0x2cd42fd4011864a 0x49c0b285308563 0x46400342b78c66)) (q (w 0x464002404b8096 0x41c420404b8096 0x174c41082128233 0x22c04381e48573) (w 0x21e15c846708c6 0x33ea0f2c0650281 0x6ec34e42b98a9a 0xb265fb8462857f))) (q (q (w 0x1152168c3c91721 0xb6620884e500f6 0x317c01a8c831195 0x34c5c181d107d2) (w 0x147412189f10b4e 0x14e029896c85bf 0x20143cf850d0991 0xcc422442e38f66)) (q (w 0x2032172cc151326 0x1f12173c81310be 0x32340cb42e9832e 0xd642e3838685d7) (w 0xbfe190852e85eb 0x29cc62f8c5d042d 0x15ca10bc243011a 0x12bc58180350dd2)))))) (q (q (q (q (q (w 0x2a9c675854d01be 0x90c4f4841f13e2 0xc0e5678b508603 0xc2e5e3887b09d1) (w 0x11bc50182d10891 0x1c1407a42d1883a 0x7dc04b40f59132 0x25e08380f50fc6)) (q (w 0x258207ac27b0379 0x2a43fc89cb00ae 0xff432c86cd0e16 0x1e1a0dec00f025e) (w 0x35450741f7916e 0x209a06ac1db04f2 0x1c720edc07b00ee 0x317c14f41bb8376))) (q (q (w 0xe9a0e1c1c3061f 0xbaa188c57507d2 0x8740e142eb8486 0x1d2406981d10622) (w 0xb920e1c9f10486 0x11bc61c84670242 0x104c0de421d883a 0x6f64838bc90cee)) (q (w 0xc6c28088450609 0xb3438f42e59312 0x2134174417782ee 0x1db40d2869f0ff6) (w 0x1ecc3f885fd00fa 0x1122174c7870316 0xe9467d430580d6 0x30fc07e80f901a2)))) (q (q (q (w 0x2ce1fa80b281a3 0x3e61fa84d30a01 0x30fc11e8775095d 0x8f62a682a481fb) (w 0x2a6c4558987160d 0xa962ee87551132 0x11320d7c3ef035d 0x28bc3f843118636)) (q (w 0xa0c23343138ff6 0x72a141c35b08c6 0x20ac00a41cb8ba6 0x55e13b8156862b) (w 0x154c1ac8475010d 0xa9c08e80e4810f 0x9c404c826c81cb 0x3504332852e8133))) (q (q (w 0x1c2c172411d8fc6 0x1a0425c861e85cb 0x282218cc4970926 0xc76138826f02de) (w 0xe7c61780d10055 0xae06c82a115ea 0x36415383c10015 0x2e0401880490246)) (q (w 0xac307400b883e 0x107c0918121053a 0x582015c00b1702 0x33ec220806b08ca) (w 0xb6c08f841f03f2 0x277457a80170016 0x36401589271702 0x205c0c588928017))))) (q (q (q (q (w 0x5b2015c017194e 0xbc015824305b6 0xae005800901b2 0x72468681fb162d) (w 0xe94291860f1856 0x126005841f015a 0x1d4c419818b0431 0x22b403988170bbe)) (q (w 0x26c18b89f1002e 0x107c0158b610962 0x12400580d9005e 0x2d8404d8c388057) (w 0x2fc6a5409b883e 0x1124349805704ae 0x62c2ff847d0eda 0x2b640d8ca702c2))) (q (q (w 0xc5c4f882810466 0xc420f84b113fa 0x26c00b800b0012 0xbc06c80490056) (w 0x7c423e81608063 0xc400b802b0136 0x2402480d9005e 0x9f400e40bf8016)) (q (w 0xcac22180b70172 0x111205bc161015a 0x8cc05f80b701fa 0x45c09081f102da) (w 0xac04d80310246 0x364017841f002e 0x26024800b0012 0xfa005c12916ed)))) (q (q (q (w 0x268c58e402b9416 0x64c0e540319762 0x2092024c0d3083a 0x30dc00d409b8da2) (w 0x5e401840b782d6 0x2e627b86628063 0x98205fc3fd0481 0x4ca068c12d0252)) (q (w 0x280c5be8057014a 0x3f60988132814b 0x4ca04cc2450131 0x19a40c04117826a) (w 0x4fc106411f8c82 0xa6c4994121827a 0x2df438684ca8253 0x2da098c41d08de))) (q (q (w 0x280a05bc0ef05e6 0xb9208bcb7d022e 0x6ca099c6e50de2 0x2b9a09ac1b103e6) (w 0xcb43d485bf0336 0xc35e413f81e2 0xc550417995ce 0x173411c823b0a5e)) (q (w 0x64e02b83108007 0x20ea0cdc0170ff5 0x3cc025405f80be 0x1ecc36a863c8363) (w 0x5431482790c5a 0x135c0a086eb0516 0x19457b8a5b09a6 0x41c3f1840b161a))))))) (q (q (q (q (q (q (w 0x67c1b380170ff6 0x168c12c880c802b 0x50640987d30fc6 0x1440d9c5a31019) (w 0x1f4c0a081710f3e 0x7f437940519026 0x1fec3f889b116ba 0x1f4c0288805002e)) (q (w 0xd4045886a8283 0xf343d585a91482 0x4c45be80290786 0x3f40674029802e) (w 0x149403540298052 0x50401482d10a46 0x129461c402980a2 0x14140ff80d08117))) (q (q (w 0x12cc04584cf1482 0x21bc18d81dd16fa 0x1c2c0a7885f12a6 0x1d0c389899f0e52) (w 0x32ec2de873d0e76 0x145440980170ff6 0xa43e9826b101a 0x2732045c051100a)) (q (w 0x296c3f889b10822 0xa440685150116 0x14440280170ff6 0x1cfc5a0807e8053) (w 0x228411286e70b02 0x9ac3e981ad0cca 0xa43f1840b020e 0x1f4c40980170ff6)))) (q (q (q (w 0x68a014c051100a 0x2012028c79f1a96 0x2fc5c2407f8b46 0x1cec3a187290e16) (w 0x1fc4068cbb0b7a 0x1e1c13580170ff6 0x1fe40987d30052 0x22e52d81290fe1)) (q (w 0x16ac01a80fd0255 0x33e2378cbb0b52 0x30e455383090545 0x133c0a7811716fa) (w 0x272c28380bf0966 0x1cec3a187290e16 0x1fec20e80cf0b7a 0x204c3e9878704d6))) (q (q (w 0x25c080807f0a66 0x22a04bc0170052 0x40404b87f10822 0xa413580170ff6) (w 0x792014c07f0fa6 0x2814355407f801e 0x1fc3cf82970cca 0x1f8c23b87870202)) (q (w 0x2a1c11185ef020e 0x18343e980170ff6 0x20142c9880d0a2a 0xb8a03fc0290b32) (w 0xb843e2807f0aae 0xd4520860b18e2 0x18342cc859f0b42 0x191c3e2407f8052))))) (q (q (q (q (w 0x212c2c986168117 0x16644028d170de6 0x1fec2088a5b0052 0x1f4c03f87f1002e) (w 0x156c323879e8053 0x1fc400b87fb0822 0x1fe014854f100a 0xfbc0e880e90491)) (q (w 0x90c01d824701ca 0x156c03f87c505ba 0x1fe014854f0aaa 0x156c03f824b1289) (w 0x170203fc0290aaa 0x1cf429785390fb2 0x19bc339871110e6 0x640b78b0f0ce2))) (q (q (w 0x89c286821717b2 0x170412682fa812f 0x1a54348873f0d5e 0xaac37c82c30582) (w 0x160c04b87c5061a 0x89c2a78805058a 0x17a42f385551026 0x156c3cf8d4b00fe)) (q (w 0x3cc2dc40978052 0x10bc50f8c2f0386 0x2f640cc8525154e 0x22c2d5801705ba) (w 0x1fc2f4855b0f3e 0x1fc400b87fb0822 0xa42a78805012e 0xa42aa855b128a)))) (q (q (q (w 0x14346a580b080ff 0x89c3d9808b900a 0x89c04540978f3e 0x22e3cf87b31026) (w 0x156c2aa807f0a9e 0x292c014407f8052 0x1f8c52d87f10c42 0x5c52f8a5d020e)) (q (w 0x168c4a240b18052 0x183406a8944817f 0x1ae2067c0290162 0x15411a86ef1a82) (w 0x10443c380cf0f66 0x168c00b87fb0fe2 0xd643018c38819f 0x34400a825481a3))) (q (q (w 0x18344098029019e 0x33e05881010f0e 0x2c430688b7017d 0x31a058c029019e) (w 0x251205fc02913a2 0x4fa063c07f1416 0x1a144cc82310182 0x1cec396820305fa)) (q (w 0x2a643228ae50e3a 0x30628686b90c76 0x266411886190519 0x33e38e873b11d2) (w 0x3c442f813902f1 0x1c4439489b712a6 0x1434227841d019e 0x8d44098cbb101a)))))) (q (q (q (q (q (w 0x10443f840cf8862 0x30420b8419019e 0x1ecc00a82350862 0x32ec08080c704f2) (w 0x1fec50585f51026 0x1fc0148367002e 0x1e1c40680b1100a 0x37458640c1817e)) (q (w 0x11e452d81070fc6 0x2fc3c380c108e6 0x2fe01480170bf2 0x36c5ac80630169) (w 0x1c2437286f10e7e 0x1e1c1a389910e0e 0x11fc4e681070fc6 0x296c01487fb08f2))) (q (q (w 0x2c440287f1002e 0xa452b82c4816b 0x37405a40c18162 0x17e4060847308f2) (w 0x2014409850d0052 0x1c740d340b58162 0x10c6a58339136e 0x11cc05c8c371876)) (q (w 0x102c3f887e31356 0x1fec20385cf0822 0x143403f8029002e 0x14e2060c0b1100a) (w 0x9d40b781a110ae 0xce41a88461151a 0x2a9c6368043040e 0x30ec239841d0172)))) (q (q (q (w 0x1a6408a40b99356 0x24403286250dd6 0x89c05c81070fc6 0x9e43c3879f1a96) (w 0xa400b89ab04f6 0x201440980bf0a1a 0x2e6060807f0162 0xc1a063c47f1755)) (q (w 0x36c5ac806300b6 0x1c1c37286f1133e 0x27341a383451322 0x1fc452d81070fc6) (w 0xce42d4804280b7 0x11e461b89cd0032 0x1fc4063878700b6 0x160406080b914b6))) (q (q (w 0x5c3fd80b50b06 0x2fc286807f0052 0x10e05888051026 0x4043e18315014d) (w 0x2c4402802906ce 0x269c084805b8142 0x212c32d87070f52 0x1bdc37887110e7e)) (q (w 0x15403e86ef0de6 0x5c3fd8a5b0fe2 0x1ecc05888050a1a 0x1944419896880ab) (w 0x3459880a70f8a 0x29040398adf009a 0x226c43b81cf09f2 0x16a006c4730142))))) (q (q (q (q (w 0x141c51e8079151e 0x1ecc00b87fb0212 0x1cc4a7861a809b 0x134c26b822b104a) (w 0x1343d481f9099e 0x1f0c36a89410f8a 0x196438586290e7a 0x1c8c392899f0e22)) (q (w 0x3419c81a70e3a 0x67c3d980170ff6 0x25c03f8015083a 0x4040588029100a) (w 0x10c02a80a1017e 0x22dc045400d9026 0xa4021800d0f0e 0x3605f85930162))) (q (q (w 0x560cb858f0f89 0xa608381691349 0x3440d80150fc5 0x342dd8610802b) (w 0x20142c88d408087 0xae2018c031171e 0x54c0398b8100d6 0x329c65b80ad00da)) (q (w 0xc43fd841f089e 0x1f143cf818b046a 0x17bc0218813113e 0x11f4006881b0f66) (w 0x15615f8842809b 0x1fec20f804d100a 0x206c02188130062 0x17bc006818b0f3e)))) (q (q (q (w 0xc63d9823508fa 0x672021c23500a9 0x142c3e28d070402 0x22bc34889b70df2) (w 0x1fc420e8043100a 0x62c6a582350062 0x1e7c23e800d1036 0xe424840318f66)) (q (w 0x1bc58987fb148e 0x1e3c2bb81270506 0x111c22484b30636 0x26dc12b85cb00ae) (w 0x206c38886910d6e 0xe62a48813001a 0xa0c3f883b50199 0x1cec3b58b0f02ea))) (q (q (w 0xad401c86710d5e 0x14740b38d070566 0x62c07d822719a2 0x352c006881b08fa) (w 0x1e7c01885491026 0x46a01cc7b3046a 0x33440b381d10552 0x34c07b880d044e)) (q (w 0x204c01c84070bae 0x1ecc3cf85491a96 0xc6018800d1036 0xc6018800d1171) (w 0x3d400685490c21 0x1db201cc03114c6 0x15544098b6f059e 0x10e006881b06ce)))))))) (q (q (q (q (q (q (q (w 0x1044021827f0fa5 0x1e7c40d87f1148e 0x10e00687fb100a 0xfac138812311b1) (w 0x29fc40f808d14e6 0x11f42188043083a 0xe4018827b01ea 0x344c240439a96)) (q (w 0x1d245538304809b 0xaec6538299101a 0x3440d85551362 0x1fc440280f508fa) (w 0x107c4f88151011a 0xe402682430086 0x298c308803104f6 0xbb2018c00d0062))) (q (q (w 0x340c885570c22 0x133c09d40318062 0x23a4391870b0a02 0x12cc261821d0672) (w 0xc440983fd022e 0xd9c40280c308de 0x11bc0234039801a 0x10c2b089c08087)) (q (w 0x34061846f0072 0x269a01cc367100a 0x1fc2021c50d0376 0x27bc45a86b1059e) (w 0x8f406f82a9006a 0x30ac29181c90a9a 0x206c0fc830113e2 0x3401887870862)))) (q (q (q (w 0x90c004841f100a 0x261402187b3128a 0x204c402879f1a96 0xe43e98479083e) (w 0x18441774009801a 0x3401c87d30012 0x11bc023803e8013 0x24018800d02fa)) (q (w 0x15bc45288e8806b 0x1fc434f899f080e 0x2e3c3b6876b0d72 0x1ecc0c5820f046a) (w 0x206c01a8479186e 0x243fd88050a1a 0x1d041334035801a 0x26342e08cbb07e2))) (q (q (w 0x133c2fd876f0e7e 0x34f400c83391136 0xd43cf8813044e 0x206c3e984790062) (w 0x7b201cc41d001a 0x692021c84b0ede 0x1fc443e815f03b6 0x10c47481730072)) (q (w 0x1fec28680310f0e 0x206c402800902ee 0xe601a879f001a 0xd9c0be8561030d) (w 0xd4004800d0072 0x184452f82948013 0x244098031033e 0x58201ac00d194e))))) (q (q (q (q (w 0xc40068611170e 0x99428e8b8c8073 0x1fec19c869f011e 0x24540ef82690eda) (w 0x3440d87c519ce 0xe2021c7b30aa2 0x2401a879f0aa2 0x1f4c6a581bc806b)) (q (w 0x1e7c0188787001a 0xc400c81d31026 0x61a01cc0350012 0x2401a80390aa2) (w 0x6140154009801a 0x242a48031001a 0x14ba01ac25d0057 0x115c283850b06d2))) (q (q (w 0x1c44376870705d6 0x194c32886550ff6 0x3440d893f0606 0xbc44714039801e) (w 0x19d4448825317b6 0x194c32b86510d22 0x112c25988e080ab 0xc6c02a892100ae)) (q (w 0x329c3e980490a5e 0x206c080819f1a96 0xd43d98549001a 0xc43c387f10012) (w 0x186c10f882480ab 0x2a3c0768bdb14de 0x19e434c8921067e 0x1c6432c86cd0e16)))) (q (q (q (w 0x27c202dc00f0e2e 0x16c02a40638a16 0x329c3e9803900f6 0x1fc4080819f1a96) (w 0x56c3e2804900c6 0x1e1c006881b0a92 0xd43d980090062 0x18446d810480ab)) (q (w 0xb7c40686ff0c3e 0x14b430e83230aee 0x352c0808b570a5e 0x206c0ad87c5033e) (w 0x3c01a87b3001a 0x8e456380310f0e 0xe403b806300aa 0x352c08087d30092))) (q (q (w 0x15240ad87c5033e 0x206c65380350f66 0x1e1c00487f1001a 0x18f45a340398062) (w 0xfc414d82d48093 0xc6c1dd8afb0006 0x1734563852f0a5a 0x2c4c297400386ce)) (q (w 0x16457d86330636 0x94c12b83f1056a 0x1a3c2838a8f14de 0x23f402440558e06) (w 0xc67780548093 0x1fc401c84790862 0x206c0808d4b194e 0x240cf8019001a)))))) (q (q (q (q (q (w 0x122001c0310f0e 0xa01cc507151e 0x3440d8ca7158e 0xb440d782748007) (w 0x1cc02b816f08ca 0x19e4541892100a2 0x40438b87190cb2 0x206c0ad87c50486)) (q (w 0x1f4c007841d001a 0x67c00c8a8705ea 0x1ecc001846f0a92 0xc43c38009006a) (w 0x194c34881048093 0x2f345ea8921006e 0xc8c224870d00ae 0x1245ab852f0636))) (q (q (w 0x2a1c03182f50fa6 0x1f14001846f083a 0x1ecc0808d4b02b6 0x206c0cf8019006a) (w 0x15240188787001a 0x2dc01540038012 0xc3cf402b8062 0xd0c01c40038056)) (q (w 0x224455d870b178e 0xae26d870f0e2e 0x2457d831b0459 0xc400c8003100a) (w 0x2a40c9836c806b 0x3c55d86510d8e 0xfc401a87d31362 0x113c28185070966)))) (q (q (q (w 0x2014080881b09b6 0x34023879f0006 0xac46f80310f0e 0x404023879f02ee) (w 0x201400485bb0062 0x3440d84db0006 0x29ec54f81a28057 0xcec03b807b01da)) (q (w 0x1b1c5478a830152 0x2aec381866f0ca2 0xde09784db001e 0x1fec4718301198d) (w 0x96c42584110ede 0x113c28686230312 0x1f4c006881b09b6 0xc402802b08f2))) (q (q (w 0x26409a823e8073 0x1c8a024c279089e 0x5bc0c48039132e 0xdc3cf85570092) (w 0x6c0048787025e 0xf4c22789b10062 0x3440d84db0a1a 0x201401584790fa6)) (q (w 0x286c052402b8006 0x1db43b886550e16 0x404001881b0bf6 0x1e1c01587f1001a) (w 0xa4c1b640378062 0x1e7c23780310f0e 0x1b2c19c87d30006 0x21ac039893f0cae))))) (q (q (q (q (w 0x3c01b84cf1872 0x1e7c01887870fa6 0x1fc4237800d008e 0xc6c442400f8056) (w 0xce40d381110e3a 0xc400c84cf1872 0x352c00188c9100a 0x3400480470aaa)) (q (w 0x28c401a403788de 0x1c7439187110e16 0x3402380310202 0x69c5108092806b) (w 0x206c2aa8037006a 0x11c01880190202 0xc237800d0012 0xe01587f1001e))) (q (q (w 0xc018800d02c1 0x34001803e8013 0xe004803108de 0xf428688370ff5) (w 0x2600187e3100a 0x206a007c00d007d 0x1fec3f186650296 0x1ecc0068003007a)) (q (w 0x41c0e680288033 0x2ad42c888128053 0x2dec6a0802b8d62 0x1f8c33282ab133a) (w 0x1f4c006881b0006 0x1ecc3e28163046a 0xa43f140318032 0x3504561811c8053)))) (q (q (q (w 0x65c0a587fa806b 0xc3f186650062 0xc6006881b0f66 0x6401881490f3d) (w 0x41c355400f801e 0x1f8c0138d410033 0x1ecc11a85910006 0xada013c003118a)) (q (w 0x1c0c5898a4d1552 0x22ec040870f0dc2 0x1f14673804310ea 0x9ac4a887fb032e) (w 0x1f4c40d80271026 0x1fc43d987e30cca 0x11dc6538003118a 0x462013c00f001a))) (q (q (w 0x329c0138805007a 0x1f8c00684770fe2 0x9e00787d30006 0xc01381970289) (w 0xa601488128063 0x34013803100e9 0x82c3c340278006 0x1f8c3d980270f3e)) (q (w 0xd2018c7d30006 0xa46a58591046a 0x1fec0838841100a 0x1f4c01387b30fc6) (w 0x329c00188c50fe2 0x3c018800d08ee 0x9c006889e801f 0xc00781970f8a))))))) (q (q (q (q (q (q (w 0x40c2c88610801f 0x9e01e82790156 0x206c1558b7b0055 0x1f1401e87e30cca) (w 0x9c3cf8d4b032e 0xae0068003001e 0x1e1a018c8c50069 0x1a6401881b51352)) (q (w 0x352c015811d0e32 0x65c3e28237004e 0x3400187e3007a 0x8dc00c402b801e) (w 0x35043fd840b0cca 0x6600187e30056 0x211c472855f0305 0x1b84373855710e6))) (q (q (w 0x1944b7843b1976 0x102c33287870036 0xc3f1802b0ff6 0x201400782791a82) (w 0x133c18e40318fa6 0xc423b808d14fe 0x20140ec87f100ba 0x1f4c00187e31036)) (q (w 0x3504006802b0ff6 0x9e400c87c50486 0x2bc0b54031801e 0x2ec0778c451936) (w 0x1f1412182790062 0x281a00cc00f0032 0xac3fd840b020e 0x1f8c00c879f1a82)))) (q (q (q (w 0x1fea00cc7d30006 0xc3e9802b0052 0x9140b54031801a 0xaf45aa403581fe) (w 0xde13c826d0356 0x93c01b816f0a6d 0x60c286823302b2 0x18a401a88050012)) (q (w 0x1b9c3758873108e 0x27c032843b0dc2 0x19943e987870036 0xac3fd840b001e) (w 0x2600c80030fc6 0x5a442080710fe1 0xc3f1800d020e 0x6e004802b0fa6))) (q (q (w 0xc07f88050052 0x3401587fb0fa6 0x2012014c00f0032 0x291c08388410b22) (w 0x1f4c006881b0fe2 0x6401580030fc6 0x9c405e8c048057 0x234539881f14fe)) (q (w 0xc4015805d08ee 0x2413d8029003a 0x90c0264009801e 0x2012004c00f0012) (w 0x2401885910036 0x8cc18e40098032 0x3e40d850d0c86 0x2ec19085111a9d))))) (q (q (q (q (w 0x11fc00788050696 0x241b387e304f6 0x1c4c0068003118a 0x10ec05182f8801f) (w 0xb343218121160e 0x1dc5bb88251626 0x6631986e50616 0x1ecc0408b130435)) (q (w 0x18cc00c8787001e 0xc46288130fc6 0x1dcc314876f148e 0x1bc45a880730626) (w 0x343fd881b0eda 0x1242007c6c10fe2 0x1b9425e843901c6 0x663b586b70eda))) (q (q (w 0x6e19384bb1311 0x14aa00ec7c31025 0x741a583210a22 0xd9c360800f0b06) (w 0xc4c38988130012 0x206c52380190de2 0x1db4372801b118a 0x1f8c3f8800d0ff6)) (q (w 0x17dc080400f8006 0x1e7c25a85030c22 0x3c30d8583131a 0x1dbc39f88130012) (w 0x291c00c87710e16 0x1b9400d88c51036 0x1fc400687fb0eda 0xba2007c0030fc6)))) (q (q (q (w 0x3440d82ad116e 0x1e7a00cc0090006 0x20140a7801914d6 0x3c1a383d507b2) (w 0x1bc4394873f0626 0x206c3b6876b0ede 0x3e3f88813001a 0x343fd8b6f1035)) (q (w 0x1ecc6a0821a8033 0x1fc400780188037 0x1db40998770801f 0x11fc4fa87868033) (w 0xc3f180190a06 0x1dc4385876d0012 0x65c0138cd0803b 0x9c0eb81ea804f))) (q (q (w 0x206c4628009194e 0x3c0cb803d001a 0x2452c800f8006 0x1db42058642804f) (w 0xf40f6850d0ff6 0x3400187e3100a 0x9e01387b3046a 0x220a014c61114b9)) (q (w 0x1db46a587130082 0x5a401387fb020e 0xa4402803d03da 0x3440d8813001e) (w 0x3e00480030fc6 0x24411a80c70f65 0x2400785550006 0x42c19081c4804f)))))) (q (q (q (q (q (w 0x2c842ff84911106 0x224443986a9108e 0x206c01386e10dce 0x41c3f187fb0816) (w 0xc01e800d02d2 0x85a013c163100a 0x1e1c2ff818b04f6 0x9c3218a1d0eda)) (q (w 0x1434004881b130a 0x1f8c3fd840b100a 0xf40068169020e 0x7da013c79f0006) (w 0x102c0048027161a 0x5a408387e30ff6 0x9e001803d001a 0x9e41378243198d))) (q (q (w 0x62c15e800d1036 0x743ab88e300e6 0x3c2aa881b13da 0x340b481070012) (w 0xc01387f1007a 0xd1c27481c48053 0x1b8448488730dda 0x1e1c0488065143a)) (q (w 0x90c5a6402b8fc6 0x1ecc3ab88e304f6 0x1f1410d89ed003a 0x1894190802b113e) (w 0x206c014879f1a96 0x1434004800f0aaa 0x41c3fd840b100a 0x1fc401e800d02d2)))) (q (q (q (w 0x7600187e3004e 0x1fec083816903e9 0x3400187e3002a 0x6600c8b6e802b) (w 0x742c881b50035 0x1e1c006881b001e 0x41c00c401b802a 0x3143e281970ff6)) (q (w 0x15543f1801b0fe2 0x3440d800f0006 0x2400a878708fe 0x101c06488c4801f) (w 0xe00e80090006 0x133c0b480e1194d 0x3600e8009001a 0xc00688b7001d))) (q (q (w 0xe00480150f0e 0x135c412808504c5 0x432004c64f09a6 0x12dc4e4400d872e) (w 0x8d4131400f87f6 0x662d58a40802b 0x6e0bf82c704bd 0x3c40c78393027d)) (q (w 0x9e0d8829e803b 0xc3c014c1b1054d 0x3cc002402b8486 0xc611d861c800b) (w 0xfcc12980eb024d 0x20fa01ac1631632 0xa450f40378486 0x12dc2494029829a))))) (q (q (q (q (w 0x4b400540398632 0xf600188168017 0x8e40a1403f8bc2 0x185428c817b0372) (w 0xffc4a486d70c7a 0x20144998345157e 0x134428380770b32 0x18a416c8455141a)) (q (w 0x12e425b86ed0e16 0x23543a9875d0ebe 0x10440808a5b0bc2 0x1e1c3f880170ff6) (w 0x10600188170b76 0xc40b8b9904e9 0xa7c00282a68087 0x9402540059906))) (q (q (w 0x2512012c16d03aa 0x2ef43ad40478b32 0x11c40b89ff0bbe 0x90c16e827502de) (w 0x10c40240478006 0x90c16e8275031a 0x940134043808e 0x20c36c402582da)) (q (w 0x35046a340278006 0x32ec2ef8755101a 0x9c04a803d0082 0x140aa81b7028e) (w 0xec12180170052 0xb740e38277009e 0x15a458c8798804f 0x27fc2ef87550e52)))) (q (q (q (w 0xc2cf8cbb102e 0xa1404486d90b5a 0x176401381b7028e 0xa45ec800502aa) (w 0x5c16e8043004a 0xaa002c0030486 0xcc16e8017042a 0x3cc0034025800a)) (q (w 0x65414f82a700a6 0x9413a80d70422 0x90c00b8005005e 0xc309400585ba) (w 0x240658492800f 0x12dc1d983af128e 0x197c345861f0452 0x6c20c86810c32))) (q (q (w 0x5740b286b903ce 0x20cc35b82351632 0x14b43af86290ea6 0x1d543888bf50a1a) (w 0xc14240098bbe 0xd6c62e846a8007 0x6346228273151a 0x9dc04681570426)) (q (w 0x6e117803c802f 0x1fea012c41f0ff5 0x3643fd402789e2 0x611c80008053) (w 0xff42838a770015 0x134c25c86348057 0x2cdc47d850909ae 0x29ac1b7836b0f2e))))))))) (q (q (q (q (q (q (w 0xff42e0822103c6 0x2f0c25c8b76805f 0x1e5c44b40338a12 0x18c4019800b025e) (w 0xd0401584d70c82 0x16f42e08221005e 0xe62005c3fd14d6 0x6c3c3402b8a2a)) (q (w 0xbe0138c588037 0xce3d980050f89 0xee2ee888b12cd 0x1192020c4d71049) (w 0x12e448b40438592 0xad40934047825a 0x12e0ae88528093 0x72026c4b91635))) (q (q (w 0x8e4018401d82ba 0x13e205864c8063 0x1465bb81270b7d 0x226435c81a910e1) (w 0x1245a240538e22 0x18f401a811f026e 0x177c3aa86910e22 0x12609e8180806b)) (q (w 0x15617c8bc105ed 0x15e20584bd12f9 0x24f202cc6ff0c65 0x16e11b82ab0382) (w 0x2efc59082911529 0x1a441478899174a 0x12b44c3405d8e22 0x1664ac805880c3)))) (q (q (q (w 0xb44a6868d00a9 0x10ec1288c9080ab 0xb4c35c823b160e 0x1bfc44c850f0522) (w 0x15202cc71100b2 0x209202ac4df09c2 0x2c841488823123e 0x17843a988910eaa)) (q (w 0x59417f40638a1a 0x18c3208a750062 0x1d5438882b10522 0x1d4c448875b1096) (w 0x18e030850d0bc2 0xe2020c4d30081 0x123424583b90002 0x15c02c4001890e))) (q (q (w 0x21400a40659132 0x140a00ac64f104a 0x186400a84d7008a 0x1341fe8328802b) (w 0x1a0430a861f0d76 0x146c0078b250832 0x10640008014801f 0x8d428d8b250822)) (q (w 0x1bfc28786b70d22 0x1c442bc897702ba 0x10401c40018166 0x106430c8a6d1256) (w 0x137c4664015882e 0x1064c380588073 0x1af430a83290095 0x2032011c0230c66))))) (q (q (q (q (w 0x17843aa88990082 0x17a020c5910b9e 0x2934589801303c2 0x39c14480670a22) (w 0xfcc129833d1352 0x22643cf8d4b0522 0x1d54348875b0cea 0x329c67740138bc2)) (q (w 0x1f12022c5e10ea6 0x2a4c3c3404b846e 0x4c50c819f010e 0x1a4444c83670082) (w 0x17843ae86590eaa 0x2e945df80628027 0x1a4444c881b100a 0x17843a988910eaa))) (q (q (w 0x143d940138026 0x350435c82350096 0x4c0cd85930816 0x4e3f185e10eaa) (w 0x17342888b1f00bd 0x4404e8a4d00a6 0x1f4c33280610522 0x1d5434888990e22)) (q (w 0x4c2f0875b0d96 0x32008c03d0fc6 0x1874157865f0da6 0x23dc19089f715d2) (w 0x3e453888ab054a 0x24c402b8065009e 0x2264388840b096a 0x3614886b70d22)))) (q (q (q (w 0x340cd805d1035 0x1d4c44887551026 0x4401f875d0e16 0x206a006c03d0fc6) (w 0xbc4e34011942a 0x19f40df85688027 0x1bfc01c815d104a 0xbe6a0880d0a5a)) (q (w 0xc00d816f13cd 0x133c53f40039a96 0x224400188cd08e2 0x7bc12185df0ea6) (w 0x1f1400680250026 0x177c3a98891113e 0xe4098011008a 0x4e3e288a713b1))) (q (q (w 0x9c16d81130249 0x31641218029012a 0xb5c02a401b831a 0x6c3d9818b121e) (w 0xba00dc19f0afa 0x203437f801b174a 0x1ca43888013050e 0x2efc3af86290eaa)) (q (w 0x16442ee87531122 0x204c0018011008a 0x331c02d40039036 0x43c04d40118f8a) (w 0x17f410483db0c4e 0x32b41738b850bf6 0x7ba009c5bb101a 0xb43418011006e)))))) (q (q (q (q (q (w 0x15945908ba5177e 0x1a9c39488910026 0x1d543a987110d22 0x285401280030bbe) (w 0x204a001c81b001a 0x8d401940118b32 0x1d543a986b90762 0x4600880028027)) (q (w 0xc3cf89d50365 0x442ef87550e22 0x5c00087b28037 0x104400787f10f0e) (w 0x4c37f815d0b9e 0x35044068cad0a5a 0x1c442dd819b1976 0x1c2c3a988330eaa))) (q (q (w 0x6c2d185df0eba 0x44001800d0862 0xe340868a8003 0x1c543d988b311d1) (w 0x1d4c448875b1096 0xee41d987870bbe 0x20943aa87110c36 0x2f4428682b1177e)) (q (w 0x1d4c448875b1096 0x1a45e2400f8bbe 0x7a45af8a230476 0x10c400782b302ca) (w 0x18a43aa86910e22 0x2efc41286490ebe 0x212c5e8850d0562 0x177c3a988910eb6)))) (q (q (q (w 0xc417e89bc801f 0x26cc44182530b0a 0xad4096820502c6 0x1a44388801f0042) (w 0x19043af86290eaa 0x18f434488250dba 0x2f4428682b1177e 0x1d4c448875b1096)) (q (w 0x21b43f840118bbe 0x22442dd8011001e 0x3440d85df0ea6 0x1e1a007c001100a) (w 0xad4540804913de 0x329c0c582cb006a 0x17f429b8051099e 0x19a440988cd0f52))) (q (q (w 0x2f445df863d0c82 0x206c006850d0562 0x22443ad884b0e7e 0x177c3af86290ea6) (w 0x3e0008805001e 0x543408733031d 0xaac49e802b02ba 0x187c4cc86808023)) (q (w 0x143d980090afa 0x1a442dd80110f8a 0x1d6c42587290d6e 0x203437f875f0c52) (w 0x4c20887550e22 0x66c2ef850d0b26 0x5740018228800b 0xac12982fb02c6))))) (q (q (q (w 0x173c00282b5025a 0x18a440680130dfe 0x1d7c38886911096 0x66c2ef87550eb6) (w 0x3c2c985bb0a1a 0x25c401d801c8007 0x32ec656880d0406 0x1cfc39486b70a1a)) (q (w 0x1c4440987c30eb6 0x10a002c5df0eaa 0x2620e846d0032 0x1ae411d87a90045) (w 0x11c2688411068a 0x2c3e980090fe2 0x204c3e18005000e 0x1cfc36586ed0e16))) (q (w 0x1d6c3a9875d0e22 0x143400185df0eaa 0x3c0cd800d0862 0x1e8001100a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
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
  have good : Claims4 f s2226271 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1113 7),Z2043,(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨Z490,(R (R Z1423 u90 90) u96 96),(R Z2271 u112 112),Z3522⟩,⟨(R u7 Z688 7),(R u1 Z1649 1),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3757⟩,⟨(R Z919 u3 3),Z1847,(R u50 Z2765 50),Z4026⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1172 32),(R u121 Z2098 121),Z3331⟩,⟨Z527,(R Z1477 u125 125),Z2311,Z3577⟩,⟨(R u71 Z730 71),(R u50 Z1701 50),(R u121 Z2529 121),Z3789⟩,⟨(R (R Z973 u28 28) u52 52),Z1889,(R u119 Z2841 119),Z4047⟩⟩,⟨⟨(R u1 Z385 1),(R u57 Z1234 57),Z2156,Z3385⟩,⟨Z580,(R u32 Z1536 32),(R u48 Z2342 48),Z3644⟩,⟨(R u1 Z811 1),Z1752,Z2624,Z3830⟩,⟨(R Z1027 u5 5),(R u70 Z1938 70),(R (R (R Z2884 u52 52) u55 55) u64 64),Z4086⟩⟩,⟨⟨(R u26 Z433 26),(R (R Z1345 u28 28) u59 59),Z2214,Z3446⟩,⟨(R u6 Z635 6),Z1576,(R u48 Z2392 48),Z3707⟩,⟨(R u50 Z858 50),(R Z1795 u67 67),(R Z2696 u114 114),Z3866⟩,⟨(R u6 Z1071 6),(R u71 Z1993 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4158,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u57 Z2067 57),(R u119 Z3257 119)⟩,⟨Z506,Z1449,Z2278,Z3545⟩,⟨(R u7 Z697 7),(R u65 Z1670 65),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3761⟩,⟨Z929,Z1851,Z2783,Z4031⟩⟩,⟨⟨(R u70 Z279 70),(R Z1186 u8 8),(R u121 Z2106 121),Z3339⟩,⟨(R (R Z553 u28 28) u44 44),Z1481,(R Z2323 u125 125),Z3596⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1715 u2 2),(R u50 Z2560 50),Z3803⟩,⟨Z992,(R Z1901 u69 69),(R u119 Z2846 119),Z4068⟩⟩,⟨⟨(R u65 Z399 65),(R u121 Z1260 121),(R Z2167 u122 122),Z3413⟩,⟨Z599,(R u32 Z1540 32),(R (R Z2378 u112 112) u126 126),Z3654⟩,⟨(R u65 Z826 65),(R Z1768 u3 3),Z2678,Z3837⟩,⟨Z1039,(R u70 Z1949 70),(R u119 Z2894 119),Z4103⟩⟩,⟨⟨(R Z443 u2 2),Z1354,(R Z2221 u123 123),Z3501⟩,⟨(R u6 Z648 6),(R Z1582 u96 96),Z2401,Z3713⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1800,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u6 Z1077 6),(R u119 (R u71 Z2000 71) 119),Z3096,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4162,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1148 71),(R u57 Z2076 57),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨Z513,Z1457,(R Z2299 u61 61),Z3564⟩,⟨(R u71 Z714 71),(R u65 Z1681 65),(R u57 (R u50 Z2496 50) 57),Z3776⟩,⟨Z937,Z1866,(R u119 Z2833 119),Z4037⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1214 u72 72) u96 96),Z2117,Z3353⟩,⟨Z563,(R u26 Z1487 26),(R Z2328 u125 125),Z3616⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1742 u66 66) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3811⟩,⟨Z1001,(R u6 Z1915 6),(R u119 Z2853 119),Z4074⟩⟩,⟨⟨(R u65 Z411 65),(R u26 Z1277 26),Z2181,Z3432⟩,⟨Z610,Z1547,(R u48 Z2383 48),Z3663⟩,⟨(R u65 Z834 65),Z1774,Z2682,Z3854⟩,⟨Z1048,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4110⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R Z1372 u123 123),Z2253,Z3509⟩,⟨(R u70 Z664 70),(R u32 Z1589 32),Z2421,Z3719⟩,⟨Z900,(R (R Z1825 u44 44) u52 52),(R u119 Z2738 119),Z3885⟩,⟨(R u70 Z1091 70),Z2011,(R (R Z3100 u122 122) u123 123),(R (R Z4130 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4166,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u119 (R u71 Z1155 71) 119),(R u57 Z2083 57),Z3319⟩,⟨(R Z522 u67 67),Z1466,Z2303,Z3570⟩,⟨(R u71 Z723 71),Z1687,(R u57 Z2503 57),Z3783⟩,⟨(R Z947 u67 67),(R Z1876 u5 5),(R u119 Z2837 119),Z4043⟩⟩,⟨⟨(R u1 Z373 1),(R u57 (R u26 Z1225 26) 57),(R (R Z2140 u44 44) u58 58),Z3378⟩,⟨Z576,(R (R (R Z1530 u90 90) u96 96) u126 126),(R u48 Z2333 48),Z3629⟩,⟨(R u1 Z798 1),Z1746,(R (R Z2617 u52 52) u55 55),Z3826⟩,⟨Z1005,(R u6 Z1923 6),(R u119 Z2857 119),Z4079⟩⟩,⟨⟨(R u26 Z424 26),(R (R u26 Z1294 26) u58 58),Z2198,Z3437⟩,⟨Z622,Z1571,(R u48 Z2387 48),Z3690⟩,⟨Z845,Z1780,Z2692,Z3861⟩,⟨Z1057,(R u7 Z1971 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4114⟩⟩,⟨⟨Z480,Z1410,Z2263,Z3515⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2427,Z3733⟩,⟨Z907,Z1835,(R u50 Z2754 50),Z4018⟩,⟨(R u70 Z1100 70),Z2023,Z3211,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4155,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),(R (R Z2061 u72 72) u112 112),(R u119 Z3245 119)⟩,⟨Z493,(R (R Z1424 u90 90) u96 96),(R Z2275 u112 112),Z3524⟩,⟨(R u7 Z691 7),(R u1 Z1655 1),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3758⟩,⟨Z925,Z1848,(R u50 Z2766 50),Z4027⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u32 Z1174 32),(R u121 Z2100 121),Z3333⟩,⟨Z528,(R Z1478 u125 125),Z2315,Z3578⟩,⟨(R u71 Z732 71),(R u50 Z1705 50),(R u121 Z2531 121),Z3791⟩,⟨(R (R Z975 u28 28) u52 52),Z1892,(R u119 Z2843 119),Z4063⟩⟩,⟨⟨(R u1 Z386 1),(R u121 Z1255 121),Z2161,Z3388⟩,⟨Z586,(R u32 Z1537 32),Z2360,Z3645⟩,⟨Z814,Z1754,(R u119 Z2626 119),Z3831⟩,⟨Z1032,(R u70 Z1940 70),(R (R Z2885 u52 52) u64 64),Z4087⟩⟩,⟨⟨Z434,(R (R Z1346 u28 28) u59 59),(R Z2217 u123 123),Z3477⟩,⟨(R u6 Z638 6),Z1578,Z2394,Z3708⟩,⟨(R u50 (R u26 Z860 26) 50),(R Z1797 u67 67),(R Z2697 u114 114),Z3868⟩,⟨(R u6 Z1073 6),(R u119 (R u71 Z1994 71) 119),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z4121 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4159,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1127 7),(R u57 Z2070 57),(R (R Z3260 u123 123) u125 125)⟩,⟨Z507,(R Z1450 u61 61),Z2281,Z3547⟩,⟨(R u7 Z700 7),(R u65 Z1673 65),Z2488,Z3762⟩,⟨Z931,Z1852,(R (R Z2800 u114 114) u126 126),Z4033⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1196,(R u121 Z2107 121),Z3341⟩,⟨Z556,(R u32 (R u26 Z1482 26) 32),(R Z2325 u125 125),Z3613⟩,⟨(R u48 Z752 48),Z1721,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3805⟩,⟨Z998,(R Z1904 u69 69),(R u119 Z2847 119),Z4071⟩⟩,⟨⟨(R u65 Z405 65),(R u121 Z1261 121),(R Z2168 u122 122),Z3415⟩,⟨(R Z601 u5 5),(R u32 Z1541 32),(R (R Z2379 u112 112) u126 126),Z3656⟩,⟨(R u65 Z828 65),(R Z1769 u3 3),Z2679,Z3839⟩,⟨Z1041,(R u70 Z1950 70),(R u57 Z2926 57),Z4107⟩⟩,⟨⟨Z451,Z1360,(R Z2222 u123 123),Z3505⟩,⟨(R u6 Z650 6),(R Z1583 u96 96),Z2408,Z3715⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z1820 u44 44) u52 52),(R Z2723 u55 55),Z3882⟩,⟨Z1079,(R u71 Z2002 71),Z3097,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4163 u62 62) u126 126),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),(R u57 Z2078 57),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨Z516,Z1460,(R Z2300 u61 61),Z3566⟩,⟨(R u71 Z717 71),(R u65 Z1682 65),(R u57 (R u50 Z2497 50) 57),Z3778⟩,⟨Z939,Z1869,(R u119 Z2834 119),Z4038⟩⟩,⟨⟨(R u71 Z313 71),Z1216,Z2126,Z3372⟩,⟨Z567,(R u32 (R u26 Z1492 26) 32),Z2329,Z3618⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z1743 u66 66) u114 114),Z2594,Z3813⟩,⟨Z1002,(R u6 Z1918 6),(R u119 Z2854 119),(R (R Z4075 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z412 65),(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨Z616,Z1549,(R u48 Z2384 48),Z3665⟩,⟨(R u65 Z835 65),Z1775,Z2683,Z3858⟩,⟨(R Z1051 u69 69),(R u7 Z1962 7),(R u121 Z2942 121),(R (R Z4111 u62 62) u126 126)⟩⟩,⟨⟨Z474,(R Z1373 u123 123),Z2257,Z3510⟩,⟨(R u70 Z667 70),(R u32 Z1595 32),Z2422,Z3721⟩,⟨Z902,Z1828,Z2745,Z3886⟩,⟨(R u70 Z1095 70),(R u48 Z2016 48),(R (R Z3101 u122 122) u123 123),Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4167 u62 62) u126 126),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u119 (R u71 Z1156 71) 119),Z2086,Z3320⟩,⟨(R Z524 u67 67),Z1468,Z2304,Z3572⟩,⟨(R u71 Z726 71),Z1693,(R u57 Z2505 57),Z3784⟩,⟨(R Z949 u67 67),Z1880,(R u119 Z2838 119),Z4044⟩⟩,⟨⟨(R u1 Z377 1),(R u57 (R u26 Z1226 26) 57),(R (R Z2141 u44 44) u58 58),Z3380⟩,⟨Z577,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2334,Z3632⟩,⟨(R u1 Z804 1),Z1748,(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨Z1013,(R u6 Z1924 6),Z2859,Z4080⟩⟩,⟨⟨Z425,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2203,Z3439⟩,⟨Z625,Z1572,(R u48 Z2388 48),Z3696⟩,⟨(R u26 Z847 26),Z1786,Z2693,Z3862⟩,⟨(R u6 Z1060 6),(R u7 Z1973 7),Z3052,Z4117⟩⟩,⟨⟨Z481,Z1411,Z2264,Z3517⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2430 u112 112),Z3735⟩,⟨Z911,Z1839,Z2757,Z4020⟩,⟨(R u70 Z1103 70),(R u48 Z2025 48),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64),(R (R Z4138 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4156 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R (R Z2062 u72 72) u112 112),(R u119 Z3246 119)⟩,⟨(R Z496 u3 3),(R (R Z1427 u90 90) u96 96),Z2276,Z3531⟩,⟨(R u7 Z694 7),(R u1 Z1659 1),(R (R u48 Z2459 48) u64 64),Z3759⟩,⟨Z926,Z1849,(R Z2777 u62 62),Z4028⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1178 32),(R u121 Z2102 121),Z3335⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1479 u125 125),Z2317,Z3579⟩,⟨Z735,(R u50 Z1707 50),(R u121 Z2532 121),Z3792⟩,⟨(R (R Z977 u28 28) u52 52),Z1895,(R u119 Z2844 119),Z4065⟩⟩,⟨⟨Z391,(R u121 Z1257 121),(R Z2164 u122 122),Z3410⟩,⟨Z590,(R u32 Z1538 32),Z2362,Z3651⟩,⟨(R u65 Z821 65),Z1760,(R u119 Z2627 119),Z3833⟩,⟨Z1035,(R u70 Z1944 70),(R u119 Z2890 119),(R (R Z4088 u62 62) u126 126)⟩⟩,⟨⟨(R u26 Z437 26),(R Z1348 u59 59),(R Z2219 u123 123),Z3498⟩,⟨(R u6 Z644 6),Z1579,Z2395,Z3710⟩,⟨(R u50 (R u26 Z863 26) 50),(R Z1798 u67 67),Z2700,Z3875⟩,⟨(R u6 Z1074 6),(R u71 Z1997 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4122⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4160 u62 62) u126 126),Z141,Z141⟩,(R Z1132 u55 55),(R u57 Z2072 57),Z3295⟩,⟨Z510,(R Z1451 u61 61),Z2283,Z3550⟩,⟨(R u7 Z701 7),(R u65 Z1676 65),(R u57 (R u50 Z2490 50) 57),Z3763⟩,⟨Z933,Z1854,(R (R Z2801 u114 114) u126 126),Z4034⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1202,(R u121 Z2109 121),Z3351⟩,⟨Z561,(R u32 Z1483 32),(R Z2326 u125 125),Z3614⟩,⟨(R u48 (R u32 Z755 32) 48),Z1724,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3806⟩,⟨Z999,(R u6 Z1909 6),(R u119 Z2849 119),Z4072⟩⟩,⟨⟨(R u65 Z408 65),(R Z1263 u90 90),(R Z2169 u122 122),Z3417⟩,⟨(R Z602 u5 5),(R u32 Z1543 32),(R (R Z2381 u112 112) u126 126),Z3658⟩,⟨(R u65 Z830 65),(R Z1772 u3 3),Z2680,Z3840⟩,⟨Z1043,(R u70 Z1951 70),(R u57 Z2927 57),Z4108⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R Z1370 u123 123),Z2251,Z3506⟩,⟨(R u6 Z651 6),(R Z1584 u96 96),Z2419,Z3716⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R Z1823 u44 44) u52 52),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u70 Z1086 70),(R u119 (R u71 Z2003 71) 119),Z3098,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4164,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u119 (R u71 Z1152 71) 119),(R u57 Z2080 57),Z3317⟩,⟨Z519,Z1462,(R Z2301 u61 61),Z3568⟩,⟨(R u71 Z720 71),(R u65 Z1684 65),(R u57 Z2499 57),Z3780⟩,⟨Z942,(R Z1874 u5 5),(R u119 Z2835 119),Z4039⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 (R u26 Z1220 26) 57),Z2135,Z3373⟩,⟨Z574,(R u32 (R u26 Z1493 26) 32),(R u48 Z2330 48),Z3619⟩,⟨Z792,(R (R Z1744 u66 66) u114 114),(R (R (R Z2615 u52 52) u55 55) u59 59),Z3817⟩,⟨Z1003,(R u6 Z1920 6),(R u119 Z2855 119),Z4076⟩⟩,⟨⟨Z417,(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨Z618,Z1550,(R u48 Z2385 48),Z3670⟩,⟨(R u65 Z837 65),Z1777,Z2690,Z3859⟩,⟨(R Z1053 u69 69),(R u7 Z1965 7),(R u121 Z2943 121),Z4112⟩⟩,⟨⟨Z477,(R Z1374 u123 123),Z2258,Z3512⟩,⟨(R u70 Z668 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2424,Z3722⟩,⟨Z903,Z1829,(R Z2751 u125 125),Z4015⟩,⟨(R u70 Z1097 70),(R u48 Z2019 48),(R (R Z3102 u122 122) u123 123),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1163,(R u121 Z2093 121),Z3321⟩,⟨(R Z525 u67 67),Z1471,Z2306,Z3574⟩,⟨(R u71 Z727 71),(R u50 Z1696 50),(R u121 Z2525 121),Z3786⟩,⟨(R Z950 u67 67),Z1883,(R u119 Z2839 119),Z4045⟩⟩,⟨⟨(R u1 Z379 1),(R u57 Z1229 57),(R (R Z2143 u44 44) u58 58),Z3382⟩,⟨Z578,Z1534,Z2336,Z3641⟩,⟨(R u1 Z806 1),Z1749,(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨Z1022,(R u6 Z1925 6),(R (R (R Z2880 u52 52) u55 55) u64 64),Z4084⟩⟩,⟨⟨Z428,Z1322,Z2205,Z3443⟩,⟨(R Z627 u69 69),Z1573,(R u48 Z2389 48),Z3701⟩,⟨(R u50 (R u26 Z854 26) 50),Z1789,(R Z2694 u114 114),Z3863⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4118⟩⟩,⟨⟨Z484,Z1421,Z2265,Z3519⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),(R Z2433 u112 112),Z3739⟩,⟨Z913,Z1841,(R u50 Z2759 50),Z4021⟩,⟨Z1105,(R u48 Z2028 48),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1122 7),Z2064,Z3247⟩,⟨Z504,Z1428,Z2277,Z3540⟩,⟨(R u7 Z695 7),Z1661,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3760⟩,⟨Z928,Z1850,Z2782,(R (R Z4030 u62 62) u126 126)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1181 32),(R u121 Z2104 121),Z3337⟩,⟨(R (R Z552 u28 28) u44 44),(R Z1480 u125 125),Z2320,Z3591⟩,⟨(R u48 Z746 48),(R u50 Z1710 50),(R Z2537 u114 114),Z3801⟩,⟨Z986,(R Z1900 u69 69),(R u119 Z2845 119),Z4066⟩⟩,⟨⟨(R u65 Z396 65),(R u121 Z1258 121),(R Z2166 u122 122),Z3412⟩,⟨Z596,(R u32 Z1539 32),(R (R Z2376 u112 112) u126 126),Z3652⟩,⟨(R u65 Z824 65),Z1763,(R Z2644 u123 123),Z3835⟩,⟨Z1037,(R u70 Z1946 70),(R u119 Z2893 119),Z4089⟩⟩,⟨⟨(R u26 Z440 26),Z1350,(R Z2220 u123 123),Z3500⟩,⟨(R u6 Z647 6),(R Z1581 u96 96),Z2399,Z3712⟩,⟨Z872,Z1799,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u6 Z1076 6),(R u71 Z1999 71),Z3095,Z4123⟩⟩⟩,⟨⟨⟨⟨Z161,Z4161,Z161,Z161⟩,(R u119 (R u71 Z1146 71) 119),(R u57 Z2074 57),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨Z512,Z1455,(R Z2297 u61 61),Z3563⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),(R u57 (R u50 Z2493 50) 57),Z3775⟩,⟨Z935,Z1860,(R (R Z2805 u114 114) u126 126),Z4036⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1213 u72 72) u96 96),Z2112,Z3352⟩,⟨Z562,(R u26 Z1486 26),(R Z2327 u125 125),Z3615⟩,⟨(R u48 (R u32 Z758 32) 48),Z1730,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3810⟩,⟨Z1000,(R u6 Z1912 6),(R u119 Z2850 119),Z4073⟩⟩,⟨⟨(R u65 Z409 65),(R u26 Z1274 26),Z2170,Z3424⟩,⟨Z609,(R u32 Z1544 32),Z2382,Z3661⟩,⟨(R u65 Z832 65),Z1773,Z2681,Z3841⟩,⟨Z1045,Z1952,(R u57 Z2928 57),Z4109⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R Z1371 u123 123),Z2252,Z3508⟩,⟨(R u6 Z653 6),(R Z1585 u96 96),Z2420,Z3718⟩,⟨Z898,(R (R Z1824 u44 44) u52 52),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u70 Z1089 70),(R u119 (R u71 Z2004 71) 119),(R (R Z3099 u122 122) u123 123),Z4129⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4165 u62 62) u126 126),Z187,Z187⟩,(R u71 Z1153 71),(R u57 Z2081 57),Z3318⟩,⟨(R Z521 u67 67),Z1465,(R Z2302 u61 61),Z3569⟩,⟨(R u71 Z721 71),(R u65 Z1685 65),(R u57 Z2502 57),Z3782⟩,⟨(R Z945 u67 67),(R Z1875 u5 5),(R u119 Z2836 119),Z4042⟩⟩,⟨⟨Z368,(R u57 (R u26 Z1223 26) 57),(R (R Z2138 u44 44) u58 58),Z3375⟩,⟨Z575,(R (R (R Z1529 u90 90) u96 96) u126 126),(R u48 Z2331 48),Z3620⟩,⟨(R u1 Z795 1),(R (R Z1745 u66 66) u114 114),(R (R (R Z2616 u52 52) u55 55) u59 59),Z3823⟩,⟨Z1004,(R u6 Z1921 6),(R u119 Z2856 119),Z4078⟩⟩,⟨⟨Z421,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨Z619,Z1552,(R u48 Z2386 48),Z3689⟩,⟨Z840,Z1778,Z2691,Z3860⟩,⟨(R Z1056 u69 69),(R u7 Z1967 7),(R u121 Z2944 121),Z4113⟩⟩,⟨⟨Z478,Z1409,Z2259,Z3514⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2425,Z3724⟩,⟨Z905,Z1833,Z2753,Z4017⟩,⟨(R u70 Z1099 70),(R u48 Z2022 48),(R Z3103 u123 123),Z4135⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u32 Z1168 32),(R u121 Z2096 121),Z3327⟩,⟨(R Z526 u67 67),(R Z1476 u125 125),Z2309,Z3575⟩,⟨(R u71 Z729 71),Z1698,(R u121 Z2528 121),Z3787⟩,⟨Z951,Z1886,(R u119 Z2840 119),(R (R Z4046 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z383 1),(R u57 Z1231 57),Z2154,Z3384⟩,⟨Z579,(R u32 Z1535 32),(R u48 Z2340 48),Z3642⟩,⟨(R u1 Z809 1),Z1751,(R u119 Z2621 119),Z3829⟩,⟨(R Z1025 u5 5),(R u70 Z1935 70),(R (R (R Z2881 u52 52) u55 55) u64 64),Z4085⟩⟩,⟨⟨(R u26 Z431 26),(R (R Z1344 u28 28) u59 59),Z2209,Z3445⟩,⟨(R Z628 u69 69),Z1575,(R u48 Z2390 48),Z3706⟩,⟨(R u26 Z856 26),(R Z1794 u67 67),(R Z2695 u114 114),Z3864⟩,⟨(R u6 Z1069 6),(R u71 Z1988 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4119⟩⟩,⟨⟨Z487,(R (R Z1422 u90 90) u96 96),Z2269,Z3521⟩,⟨Z686,(R u1 Z1647 1),(R u48 Z2450 48),Z3756⟩,⟨Z916,Z1846,(R u50 Z2760 50),Z4023⟩,⟨Z1110,(R Z2034 u8 8),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
