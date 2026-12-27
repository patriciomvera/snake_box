import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (lf 286739) (lf 3691421747) (lf 123710025195727) (lf 12214255621)) (node (lf 270353) (lf 106115557138605) (lf 141303956185305) (lf 14630469649)) (node (lf 972861642219094152) (lf 7969930299079227113608) (lf 3162395) (lf 15704997946)) (node (lf 3557072931) (lf 990910679573102740) (lf 3359063) (lf 3557072931))) (node (node (lf 303109) (lf 11363464594523139899412) (lf 8302034753247350751392) (lf 1916933)) (node (lf 10403094675) (lf 1153027620096835744) (lf 17249050861) (lf 12886147096)) (node (lf 2214830101) (lf 6241755205) (lf 3211569) (lf 136352864600136)) (node (lf 127004935774371) (lf 136903762026649) (lf 3440993) (lf 127004935774371))) (node (node (lf 110512261243017) (lf 12282282134) (lf 127558852591782) (lf 1572871)) (node (lf 117108525703317) (lf 5167980613) (lf 3350935) (lf 123156577386536)) (node (lf 2080595991) (lf 53331750395977) (lf 3309885) (lf 138553498501216)) (node (lf 128104984289445) (lf 53332555817037) (lf 3424627) (lf 128104984289445))) (node (node (lf 1679517) (lf 103366643761306) (lf 8389501005) (lf 10200743953)) (node (lf 100615985488019) (lf 127007083520195) (lf 3244303) (lf 102266795671606)) (node (lf 123708011454621) (lf 745555) (lf 3490121) (lf 123708011454621)) (node (lf 7315365933) (lf 105181121517887267174711324) (lf 3441021) (lf 7315365933)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 123160269275294) (lf 1572869)) (node (lf 1319057) (lf 139101174472861) (lf 16712007896) (lf 1884177)) (node (lf 50031738724379) (lf 8560262142083443753096) (lf 3178785) (lf 14228652116)) (node (lf 3557138469) (lf 990910679573102740) (lf 3490135) (lf 3557138469))) (node (node (lf 1351813) (lf 12617949348) (lf 811075) (lf 16912449541)) (node (lf 46730922074131) (lf 6644342851) (lf 141304224555201) (lf 123155503644696)) (node (lf 6241361941) (lf 13758980293) (lf 3424565) (lf 15436775508)) (node (lf 127005875298467) (lf 136903761928345) (lf 3375461) (lf 127005875298467))) (node (node (lf 368657) (lf 31339772715033) (lf 136904835915945) (lf 14228185172)) (node (lf 7822122132367603810436) (lf 112713432342723) (lf 3514795) (lf 138549740404776)) (node (lf 10805829783) (lf 12396644407632368042000) (lf 3350935) (lf 16644915320)) (node (lf 1044931881915941000) (lf 68725718605909) (lf 3375481) (lf 1044931881915941000))) (node (node (lf 148436083146758) (lf 68723570860085) (lf 663601) (lf 12080021521)) (node (lf 18143619768341) (lf 1035941177349128326) (lf 3490067) (lf 119858981978166)) (node (lf 8265006124671624773776) (lf 51132995625029) (lf 3244363) (lf 8265006124671624773776)) (node (lf 12685025453) (lf 139103322218715) (lf 3383707) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 33538661834773) (lf 193520556802080) (lf 14227767301)) (node (lf 1543675923) (lf 483359) (lf 2072763) (lf 16643981329)) (node (lf 10404368998033204142098) (lf 1679437) (lf 3227943) (lf 1917120)) (node (lf 99517413531813) (lf 188021991850006) (lf 3440987) (lf 99517413531813))) (node (node (lf 319495) (lf 103366241058964) (lf 195720318304324) (lf 10200743943)) (node (lf 46731190542357) (lf 13356277955) (lf 141304157438144) (lf 138548666662936)) (node (lf 12684861595) (lf 14832738501) (lf 3359031) (lf 123159932829786)) (node (lf 8486322024707295297670) (lf 1794139) (lf 3506533) (lf 8486322024707295297670))) (node (node (lf 630813) (lf 66524279119913) (lf 136355080093864) (lf 1884167)) (node (lf 2080579607) (lf 918844288368394372) (lf 3178765) (lf 109963242962996)) (node (lf 999887088878043286) (lf 941365585509941392) (lf 3342661) (lf 999887088878043286)) (node (lf 1417261) (lf 53332555767885) (lf 3473785) (lf 1417261))) (node (node (lf 1302663) (lf 68723570810909) (lf 679987) (lf 12482723857)) (node (lf 10330428900450345598984) (lf 1477224663142154248) (lf 3277077) (lf 136351656640566)) (node (lf 6644080675) (lf 1531274456545771588) (lf 3211601) (lf 6644080675)) (node (lf 11879702695) (lf 123709890928845) (lf 1089553) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 33538661720085) (lf 141302345474265) (lf 15033171973)) (node (lf 1812127763) (lf 106115489988768) (lf 2072701) (lf 92369177608216)) (node (lf 1286173) (lf 7315497035) (lf 3506473) (lf 119860189937736)) (node (lf 1324080283297005574) (lf 136904298930389) (lf 3342685) (lf 1324080283297005574))) (node (node (lf 1368199) (lf 11437233557518980268054) (lf 195720318058532) (lf 12080021511)) (node (lf 83418980732527781374738436) (lf 4899512387) (lf 3219847) (lf 12886278184)) (node (lf 14832345237) (lf 14966989007) (lf 3391803) (lf 138553095848026)) (node (lf 10920724715757726105608) (lf 14967087323) (lf 3457393) (lf 10920724715757726105608))) (node (node (lf 1679505) (lf 1531963) (lf 893005) (lf 16643981319)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 3293453) (lf 15436513332)) (node (lf 10625473221738958618640) (lf 696403) (lf 3375433) (lf 10625473221738958618640)) (node (lf 4094042157) (lf 68725987057693) (lf 3219847) (lf 4094042157))) (node (node (lf 1695919) (lf 106115557187757) (lf 25233924152) (lf 13422362641)) (node (lf 119307817394327) (lf 128107132035271) (lf 3408153) (lf 116560715481146)) (node (lf 11476983971) (lf 1531274456545656852) (lf 3424597) (lf 11476983971)) (node (lf 1369121227708629008) (lf 139103322218653) (lf 11274616837) (lf 1369121227708629008))))) (node (node (node (node (lf 548883) (lf 3959857203) (lf 123710025195679) (lf 12214902838)) (node (lf 401425) (lf 106115557138589) (lf 140754200363224) (lf 14630920282)) (node (lf 972865490711134344) (lf 8560226109437932765320) (lf 3195163) (lf 136351925076026)) (node (lf 29140078370853) (lf 120960776315028) (lf 3408215) (lf 29140078370853))) (node (node (lf 565253) (lf 11363464596172608667668) (lf 9445746397716005126304) (lf 1917061)) (node (lf 10403111059) (lf 1597507) (lf 1153060608667254972) (lf 109961363914776)) (node (lf 4093911069) (lf 7315497029) (lf 3309873) (lf 138551887888456)) (node (lf 100617059377319) (lf 136904298930377) (lf 3473761) (lf 100617059377319))) (node (node (lf 6198790635083801870468) (lf 12282282134) (lf 127558852591782) (lf 1572999)) (node (lf 117110136316053) (lf 5704851525) (lf 3416479) (lf 15436415016)) (node (lf 253979) (lf 5436448841) (lf 3162431) (lf 1917158)) (node (lf 792726454291169416) (lf 68725987057755) (lf 3506547) (lf 792726454291169416))) (node (node (lf 1679533) (lf 1548349) (lf 8389500973) (lf 10201735192)) (node (lf 711652314142883974) (lf 127007486189767) (lf 3260687) (lf 12886392886)) (node (lf 123708011454617) (lf 680003) (lf 3539273) (lf 123708011454617)) (node (lf 11879686315) (lf 105181121531399715324264476) (lf 3473789) (lf 11879686315)))) (node (node (node (lf 1597573) (lf 3959840803) (lf 122610177917086) (lf 1572997)) (node (lf 1450129) (lf 9298023808194401632412) (lf 140754200363224) (lf 1884305)) (node (lf 50031738740763) (lf 181424519471170) (lf 3211553) (lf 14631305306)) (node (lf 88253503491431971867082756) (lf 5570617367) (lf 3539287) (lf 88253503491431971867082756))) (node (node (lf 1613957) (lf 12617949332) (lf 811043) (lf 16912523388)) (node (lf 29139004465171) (lf 5033746499) (lf 141303956119745) (lf 15436283928)) (node (lf 6241624093) (lf 14027432133) (lf 3473717) (lf 15705210964)) (node (lf 127005875364007) (lf 1117015867454554312) (lf 3391845) (lf 127005875364007))) (node (node (lf 630801) (lf 66524279136297) (lf 128108608430249) (lf 14630469639)) (node (lf 7822230220957683957892) (lf 117111478853827) (lf 3547567) (lf 100067638165556)) (node (lf 14966595743) (lf 114912858317001) (lf 3547567) (lf 16913350780)) (node (lf 32438613270563) (lf 51133398294557) (lf 3408249) (lf 32438613270563))) (node (node (lf 1302673) (lf 68723570860077) (lf 202317387923504) (lf 12080783412)) (node (lf 31338296188951) (lf 1646665) (lf 3178773) (lf 123157516910646)) (node (lf 1335331) (lf 51132995624981) (lf 3260747) (lf 1335331)) (node (lf 12684992677) (lf 123709890977949) (lf 1105925) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 29140480991253) (lf 1585320401323032608) (lf 14228168788)) (node (lf 1812111379) (lf 450591) (lf 1925339) (lf 16644186232)) (node (lf 837756402579759250) (lf 5436448843) (lf 3408169) (lf 16644571256)) (node (lf 774711505958748292) (lf 22951804950) (lf 3490139) (lf 774711505958748292))) (node (node (lf 581639) (lf 1499191) (lf 195720318304292) (lf 10201653272)) (node (lf 46732801155093) (lf 13624713411) (lf 3162371) (lf 98967321215016)) (node (lf 10805813397) (lf 15906611405) (lf 3178809) (lf 15436824666)) (node (lf 1384489) (lf 1558296054712647754) (lf 3285391) (lf 1384489))) (node (node (lf 630829) (lf 66524279119897) (lf 128108541313192) (lf 1884295)) (node (lf 3691192343) (lf 954873085387358340) (lf 3195149) (lf 116560312827956)) (node (lf 1318945) (lf 1008921229322190992) (lf 3211591) (lf 1318945)) (node (lf 3020251173) (lf 68725987057749) (lf 3506553) (lf 3020251173))) (node (node (lf 1695879) (lf 11658617006051033448476) (lf 203416228479026) (lf 12483436602)) (node (lf 10330428900450345582600) (lf 1477224663142137864) (lf 3162391) (lf 138550679928886)) (node (lf 6644097059) (lf 1531274456545771540) (lf 3342673) (lf 6644097059)) (node (lf 11745452199) (lf 139103322218709) (lf 1187973) (lf 11745452199)))) (node (node (node (lf 1089541) (lf 11363464596172608782372) (lf 141302345474257) (lf 15033475168)) (node (lf 5570224147) (lf 140750441906352) (lf 208915598770268) (lf 98966247473176)) (node (lf 2214830107) (lf 5436448837) (lf 3162411) (lf 123158724870216)) (node (lf 1324087979878400006) (lf 123709622493337) (lf 3318163) (lf 1324087979878400006))) (node (node (lf 1630343) (lf 1499302) (lf 128108608413863) (lf 12080701492)) (node (lf 99516071190675) (lf 46734412128323) (lf 3227907) (lf 109962437656616)) (node (lf 14832607389) (lf 13893198023) (lf 3440955) (lf 15436873824)) (node (lf 10920724719606218145800) (lf 999920078253801626) (lf 3482023) (lf 10920724719606218145800))) (node (node (lf 1417349) (lf 4094124059) (lf 892973) (lf 16644104312)) (node (lf 87421443301523) (lf 4899528771) (lf 3326221) (lf 15704948788)) (node (lf 10625756950164884652048) (lf 6107603027) (lf 3408201) (lf 10625756950164884652048)) (node (lf 7315267629) (lf 68725718556749) (lf 3375485) (lf 7315267629))) (node (node (lf 927837191354318982) (lf 106115557187741) (lf 25233924152) (lf 13422960712)) (node (lf 119307817394325) (lf 128107132035269) (lf 3424537) (lf 119859250413626)) (node (lf 1351717) (lf 119311307415701) (lf 3473749) (lf 1351717)) (node (lf 106114751783081) (lf 139103053717709) (lf 11275378728) (lf 106114751783081))))) (node (node (node (node (lf 9518817198302440767492) (lf 3557187619) (lf 123160269373646) (lf 12482723845)) (node (lf 663569) (lf 139101174472885) (lf 17181909224) (lf 15033171985)) (node (lf 972865490711117960) (lf 8560262138234951729288) (lf 3244315) (lf 138550948364346)) (node (lf 3020234789) (lf 118761551593620) (lf 3424599) (lf 3020234789))) (node (node (lf 1122437) (lf 103915996881045) (lf 9445746397715736690848) (lf 16643981317)) (node (lf 1220629) (lf 4765294659) (lf 141304224751841) (lf 116558433779736)) (node (lf 6241394717) (lf 7315628109) (lf 3375413) (lf 119860995244116)) (node (lf 127005338443943) (lf 123709622395033) (lf 3490145) (lf 127005338443943))) (node (node (lf 7379454313395251101828) (lf 31339772813353) (lf 15503769766) (lf 13422362631)) (node (lf 117110136348821) (lf 5704884293) (lf 3449251) (lf 15704850472)) (node (lf 253975) (lf 6510223437) (lf 3277119) (lf 16644882552)) (node (lf 1044928033423917192) (lf 53332555816989) (lf 3539315) (lf 1044928033423917192))) (node (node (lf 918828892453732484) (lf 33539064504365) (lf 893009) (lf 11274616849)) (node (lf 819742003734659206) (lf 127007486173379) (lf 3293455) (lf 109963377180726)) (node (lf 7084274890716363292816) (lf 679955) (lf 3162443) (lf 7084274890716363292816)) (node (lf 11611234469) (lf 123709890978005) (lf 3506557) (lf 11611234469)))) (node (node (node (lf 1204359) (lf 1482805) (lf 1843297) (lf 13422362629)) (node (lf 1712273) (lf 9298010295745849426076) (lf 2072811) (lf 1916945)) (node (lf 50031738707987) (lf 113813212455107) (lf 3277089) (lf 15033958496)) (node (lf 99517145063587) (lf 22951903302) (lf 3359067) (lf 99517145063587))) (node (node (lf 73735) (lf 12148048020) (lf 7315677253) (lf 1187847)) (node (lf 46732801122323) (lf 6644359235) (lf 141304157634784) (lf 15704719384)) (node (lf 10805813403) (lf 14832771277) (lf 3506485) (lf 136353669906516)) (node (lf 6715398561535624495238) (lf 1008925627771322520) (lf 3424613) (lf 6715398561535624495238))) (node (node (lf 237573) (lf 66524279136281) (lf 136904835670185) (lf 14630838362)) (node (lf 1237015) (lf 117111747289283) (lf 3383707) (lf 102266661453876)) (node (lf 10671579287) (lf 123709085573321) (lf 3195205) (lf 138555109113976)) (node (lf 163830185680930) (lf 68725718605901) (lf 3424633) (lf 163830185680930))) (node (node (lf 1433745) (lf 68723570860061) (lf 811091) (lf 12214255633)) (node (lf 31338296188949) (lf 44535120437257) (lf 3195157) (lf 15436529718)) (node (lf 2617548835) (lf 46734814781461) (lf 3342667) (lf 2617548835)) (node (lf 15906218149) (lf 121510733455565) (lf 1089543) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 33538930286629) (lf 193520556703776) (lf 14630469637)) (node (lf 3422724115) (lf 174826241572894) (lf 1925307) (lf 16912449553)) (node (lf 981871590655615122) (lf 5167996997) (lf 3424553) (lf 16913006716)) (node (lf 810742502000967812) (lf 188021991850006) (lf 3195229) (lf 810742502000967812))) (node (node (lf 1122439) (lf 3825655831) (lf 195719646969892) (lf 11274616839)) (node (lf 46732801187861) (lf 111063963566275) (lf 3187075) (lf 100066832859176)) (node (lf 12684894365) (lf 14027448523) (lf 3211577) (lf 15705260122)) (node (lf 10920724719606218145828) (lf 1558296054712647706) (lf 3408241) (lf 10920724719606218145828))) (node (node (lf 9887797121271134814212) (lf 66524279021593) (lf 136355079848104) (lf 1916935)) (node (lf 3691175955) (lf 954875284410613892) (lf 3244301) (lf 119858847760436)) (node (lf 53328528793625) (lf 1008921229322158224) (lf 3227975) (lf 53328528793625)) (node (lf 7315234859) (lf 53332555767837) (lf 3539321) (lf 7315234859))) (node (node (lf 1433759) (lf 11658900734477227884572) (lf 2039929) (lf 1572881)) (node (lf 88520954929301) (lf 128106595147973) (lf 3227927) (lf 12886425658)) (node (lf 11208532131) (lf 1531270608053633044) (lf 3375445) (lf 11208532131)) (node (lf 1450033) (lf 123709890928797) (lf 10200743941) (lf 1450033)))) (node (node (node (lf 73733) (lf 11363464596172608782356) (lf 123709890896033) (lf 1884165)) (node (lf 82814444134824463330082835) (lf 140750441906336) (lf 208915598770236) (lf 100065759117336)) (node (lf 1946378261) (lf 6241787981) (lf 3195179) (lf 15436677192)) (node (lf 96218610196643) (lf 136903762026697) (lf 3375457) (lf 96218610196643))) (node (node (lf 40134926082057) (lf 1499286) (lf 15571148998) (lf 12482723847)) (node (lf 117110136283283) (lf 5704818755) (lf 3260675) (lf 116559507521576)) (node (lf 2214846487) (lf 14966972615) (lf 3195197) (lf 15705309280)) (node (lf 10920724719606218129416) (lf 1810525) (lf 3359091) (lf 10920724719606218129416))) (node (node (lf 1679493) (lf 3959840795) (lf 8389501005) (lf 16912449543)) (node (lf 100615582834835) (lf 1468213065706651654) (lf 3162383) (lf 136351522422836)) (node (lf 106113677910169) (lf 5704933443) (lf 3424585) (lf 106113677910169)) (node (lf 4094009381) (lf 68725718556701) (lf 3391869) (lf 4094009381))) (node (node (lf 1187857) (lf 139101174472891) (lf 25233924152) (lf 14227767313)) (node (lf 720660063086346376) (lf 128107668906181) (lf 3490073) (lf 123157785346106)) (node (lf 29139809902627) (lf 121510330671253) (lf 3490133) (lf 29139809902627)) (node (lf 106114751766697) (lf 9298167940976811278492) (lf 12080021509) (lf 106114751766697))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 123160269373598) (lf 12483338298)) (node (lf 1187977) (lf 139101174472877) (lf 17181909208) (lf 15033573472)) (node (lf 1269787) (lf 8560262142083443769480) (lf 3277083) (lf 13423345736)) (node (lf 3557105701) (lf 120960574849172) (lf 3473751) (lf 3557105701))) (node (node (lf 1220741) (lf 103366241058964) (lf 9445746396616225063072) (lf 16644087928)) (node (lf 29138736029715) (lf 5033730115) (lf 141304224751809) (lf 119856968712216)) (node (lf 4093878293) (lf 14027432139) (lf 3391797) (lf 123159530176596)) (node (lf 127005875314855) (lf 136904298930329) (lf 3514795) (lf 127005875314855))) (node (node (lf 237585) (lf 66524279136309) (lf 136904835915977) (lf 14227767303)) (node (lf 6641530511650192507012) (lf 97926090784102505085681668) (lf 3482023) (lf 136350717116456)) (node (lf 10805829787) (lf 6510223433) (lf 3309887) (lf 16913318012)) (node (lf 1044931881915957384) (lf 51133398294605) (lf 3252619) (lf 1044931881915957384))) (node (node (lf 253969) (lf 33539064504349) (lf 892977) (lf 11275477032)) (node (lf 1253401) (lf 927851487757353094) (lf 3326223) (lf 116560447045686)) (node (lf 8264866511433774596240) (lf 1744981) (lf 3195211) (lf 8264866511433774596240)) (node (lf 11879686309) (lf 123709890977997) (lf 3539325) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 33538930286643) (lf 193520556802128) (lf 13422862408)) (node (lf 1204243) (lf 483383) (lf 2072795) (lf 1917073)) (node (lf 10404224882845128286226) (lf 1053955576194228418) (lf 3227941) (lf 1884352)) (node (lf 99517413499043) (lf 22951903254) (lf 3391835) (lf 99517413499043))) (node (node (lf 188423) (lf 103366241058964) (lf 6644342821) (lf 1187975)) (node (lf 29139004497941) (lf 6644392003) (lf 141304157634752) (lf 136349643374616)) (node (lf 10537361557) (lf 15906513101) (lf 3522869) (lf 138552693194836)) (node (lf 8486285992611741450374) (lf 1117012018828214424) (lf 3457381) (lf 8486285992611741450374))) (node (node (lf 368669) (lf 31339638497305) (lf 136355080093896) (lf 15033171975)) (node (lf 1677910035) (lf 117111747322053) (lf 3227913) (lf 12886376500)) (node (lf 14966579351) (lf 123709085556937) (lf 3227973) (lf 14966579351)) (node (lf 1053937981860438178) (lf 68725718605853) (lf 3449251) (lf 1053937981860438178))) (node (node (lf 1695889) (lf 68723570810925) (lf 811059) (lf 12215001142)) (node (lf 10330428896601853558792) (lf 1477220814650114056) (lf 3227925) (lf 15704965174)) (node (lf 2885984291) (lf 51132995510293) (lf 3178833) (lf 2885984291)) (node (lf 11879702699) (lf 121510733455517) (lf 1187845) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 33538930286613) (lf 1585320401323032608) (lf 14630821978)) (node (lf 5570207763) (lf 141300197728417) (lf 1794235) (lf 16912621692)) (node (lf 981886983818403986) (lf 6241755211) (lf 3457321) (lf 116561655005256)) (node (lf 1368103) (lf 123709622493385) (lf 3277149) (lf 1368103))) (node (node (lf 1237127) (lf 3691405335) (lf 1603340847549022244) (lf 11275395112)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 3195139) (lf 102265856147496)) (node (lf 12684861589) (lf 14027448519) (lf 3359035) (lf 136354072559706)) (node (lf 10920688686960707141640) (lf 1558295504352788506) (lf 3441009) (lf 10920688686960707141640))) (node (node (lf 1286289) (lf 11511308765289750265880) (lf 1024109) (lf 1917063)) (node (lf 3691241495) (lf 954875284611965060) (lf 3260685) (lf 123157382692916)) (node (lf 53328528777241) (lf 1008921229187940496) (lf 3342663) (lf 53328528777241)) (node (lf 3288703013) (lf 68725987057741) (lf 3187075) (lf 3288703013))) (node (node (lf 1695903) (lf 106115557187765) (lf 3080313) (lf 1573009)) (node (lf 119307280507029) (lf 119311039013063) (lf 3277079) (lf 109963645616186)) (node (lf 11476967587) (lf 12544200348022960848916) (lf 3391829) (lf 11476967587)) (node (lf 3288703017) (lf 139103322218701) (lf 10201636888) (lf 3288703017)))) (node (node (node (lf 172037) (lf 11363446580124630417428) (lf 9445746397716005191888) (lf 1884293)) (node (lf 10134659219) (lf 140750441808032) (lf 208915598639164) (lf 102264782405656)) (node (lf 6241361947) (lf 7315529805) (lf 3309867) (lf 15705112648)) (node (lf 100616656707747) (lf 119311307448473) (lf 3408225) (lf 100616656707747))) (node (node (lf 79791760533807327459983364) (lf 12282282134) (lf 15571148966) (lf 12483354682)) (node (lf 99516339658901) (lf 46734412161093) (lf 3326211) (lf 119858042454056)) (node (lf 270367) (lf 1712209) (lf 3277117) (lf 136354475212896)) (node (lf 97318121824421) (lf 53332555817045) (lf 3391859) (lf 97318121824421))) (node (node (lf 1417373) (lf 11584825526706189451290) (lf 8389500973) (lf 16912539772)) (node (lf 100615985504407) (lf 113812943986883) (lf 3211535) (lf 138550545711156)) (node (lf 106113677893785) (lf 5704933395) (lf 3457353) (lf 106113677893785)) (node (lf 7315234853) (lf 105180088500219139439820828) (lf 3416479) (lf 7315234853))) (node (node (lf 139273) (lf 103916399665309) (lf 25233924152) (lf 14228267092)) (node (lf 972865490711134356) (lf 128107668971721) (lf 3522841) (lf 15436562490)) (node (lf 2751766563) (lf 120960776315076) (lf 3539285) (lf 2751766563)) (node (lf 797232803100295312) (lf 9298154428528259072156) (lf 12080685108) (lf 797232803100295312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3e37182470d9d 0x2243a8c1030cc5 0x17a42e44753810e 0x1d5623984790b7a) (w 0x126c3abc4c50bc1 0x1d6e26f80688eb3 0x1a425b85d909bd 0x172423b475d800a)) (q (w 0x14c23afc581099a 0x175c26845318bd2 0x143b0c0550966 0x12ce25980048ec7) (w 0x154269c4b909a5 0x142a26fc4df0ecb 0x6243b047678bb2 0x13342ba4761800a))) (q (q (w 0x1dae25b80048ed3 0x16ba3b4c7690b01 0x177c2e5476d898e 0x123b8c5ab0edf) (w 0x1dce25c84b70852 0x86a3bac2c30869 0x149a3bbc20304d2 0x1de623e876f8ede)) (q (w 0x8fa3bdc35b06e9 0x15523bec197019a 0x1dfe27085558b8e 0x1e0626385d108fd) (w 0x145a2b0c4c90ac1 0x7c10f47818f02 0x1e1610187838042 0x121229bc4cd0a6d)))) (q (q (q (w 0x171c2884787894e 0x1e261e1849e8a23 0x1e2e2e685cf0b6d 0x156c3c6c5df0aed) (w 0x15f42d3852c8f1f 0xdd43c9c21f0f23 0x16bc2dd857a8f2b 0x129c24345af86ea)) (q (w 0x15f6264857c8f2f 0x1e662ef8527043d 0x7c3cdc47d0b96 0xa1c032479d8042) (w 0x130c2e5847a850f 0x132c297479f8aee 0x14be3c081b88997 0x1dea11fc1a7047d))) (q (q (w 0x127a3bdc023003e 0x1e061e184c30bba 0x172c3d0c5df0bb9 0x1e9623f849f0f47) (w 0x12123d3c177039d 0xb341bf47a98892 0x131e26385168f57 0x7c28bc35906e9)) (q (w 0xa1414e47ad8046 0x140e2ec85028f5f 0x14023d8c44d0911 0x13142e645018bae) (w 0x1ed6167837e8f67 0x174c27ec5a709f9 0x1ee62ef85aa8f6f 0x8c00e834705e5))))) (q (q (q (q (w 0x1ef62ef85268f77 0x132626485d308f5 0x105c3dfc4c50b41 0xde61bc83470af2) (w 0x10fa27cc7bd09f1 0x1eb430847c1834e 0x1f163ab85788f87 0x8f23abc7570a51)) (q (w 0x34c30087c7819a 0x1f2e11e86008f93 0x14523e6c5af0ee9 0x115c24d45158b9e) (w 0x1eee2ad87ba8f9f 0x1f462bb85df0b3d 0x129c31483d306f1 0x18221bcc023003e))) (q (q (w 0x1e523e9c6190956 0xd1c20a479586b2 0x1a426084e68fab 0x139e13b82288983) (w 0x14223ebc1fb0531 0x1e6a279c4f30bae 0x1e6e010801f0402 0x16523ecc4570939)) (q (w 0x176429e47678ece 0x138c2d985448a7b 0x18722a2c069052a 0x112430e47db888e) (w 0x15dc26187ba8fbb 0x1efc20747df8f5a 0xf4c3f0c3470af2 0xea4308860d0f5a)))) (q (q (q (w 0xde430847e38742 0x40c08081530186 0x1f743ed860d008a 0x186431487e30912) (w 0x17ac00d84ab094e 0x1f242fa80cd0bde 0x17a42c043798c12 0x17ae3b4838c8b03)) (q (w 0x184430687df0c31 0x17d41d083a9074e 0xde43eec4870f92 0x1f7e2e7858486f3) (w 0x7c10087990f75 0x177c28947998042 0x18343cc87ca8f77 0x18a43f184890fb6))) (q (q (w 0x17d40668609094e 0x1f4c1bc85fd0f92 0xde631287dd0c4a 0xde406682350f95) (w 0x18363c685ca86f3 0x11123ccc2d90889 0x16ec2af47cb832e 0x1f4e3d984768abf)) (q (w 0x130c3edc5cb08ed 0xdd43f1c5770fbb 0x18443f187ac8fcb 0x1e6e123879a8fcf) (w 0x149a3f4c77108ed 0x11b43ba45278f76 0x1fae171843c8f77 0x40a3f6c2850455)))))) (q (q (q (q (q (w 0xcc416a47ef82c6 0xa1e14482868fe3 0xb52144c1750459 0x15923f9c2b30652) (w 0x1f742ee45658bae 0x16b23fac49b0fbb 0xdca3fbc4310eb2 0x12ca3fcc5d30afa)) (q (w 0xb0c21844b3896a 0x1fee0598372896b 0x1ff60e381a70cdd 0x11ea3ffc7590b99) (w 0x134402a480184a6 0x200e057821c89a3 0x1daa26fc4df00d1 0x12da25cc4b9057a))) (q (q (w 0xf4c24d44b78bb2 0x20161b184b28ed7 0xe1a403c2c10861 0x95423f4809877a) (w 0x20361a3846a9017 0x178426285ad0865 0x16a62d48432898b 0x172c26185ab0865)) (q (w 0x12a433b45ab88f6 0x1d561ac8754901f 0x22c043824d0ff9 0x20461ac83728ffb) (w 0x103a3f4c7e90ee9 0xd641b84813868e 0x205e1618370902b 0x13261c784c90b11)))) (q (q (q (w 0x172240cc0d3071d 0x61c10f481b8b02 0x207e40b867a903b 0x17322f5c5eb1021) (w 0xee420545cd8f7e 0xdc21dcc06f00d6 0x16fa3dfc38d0ed2 0x11ca410c5830bbe)) (q (w 0x11f2266c4cd0b7a 0x1fe605985bd8ff2 0x11da411c48d0d1d 0x209e40988258b9a) (w 0x205a3bfc77f00d1 0xe122bbc4c30aee 0x167a414c0a5056e 0xa7c33b482b8f42))) (q (q (w 0x20be3ff8478905b 0x1ffa418c0c30209 0x20ce23c87ff88ae 0x130e26185dd0935) (w 0x127a41ac5810b39 0xd8440c483784d2 0x16962d385a49073 0x1ff612a87fd0ccd)) (q (w 0x22433b84a7053d 0x14340ac483b8116 0x20f603484e30b66 0xff241fc2ab0615) (w 0x210602b80591046 0x20b604580891059 0x11da20cc8410832 0x138403448418ffe))))) (q (q (q (q (w 0x11dc2bb85ca89c3 0x11dc30683708aef 0x210e2dd85b88c1b 0x211634984ab0ced) (w 0x211434b83bd1081 0x15c02c83fd084a 0x10641dc808d0112 0x124c34740579046)) (q (w 0x1066091841087fb 0x13ea2aec5cf0ab9 0x173c2d644fb8b9e 0x1316262849a8b5b) (w 0xb0c1b887590af1 0x15e62e785788eb3 0x1a5a3acc4570eb1 0x3a440848478f9e))) (q (q (w 0x212e101821a9093 0x36427185b309ed 0xac1c3484d80d2 0x20841c6484f804e) (w 0xacc187482188e6 0x13762eb84dc861f 0x1bec40bc35b102d 0xe12428c6f90dee)) (q (w 0xbba429c0270056 0x16fc239478f8f1e 0x215606f823c8b7f 0x8b411481370191) (w 0xfdc1fc806490af 0xf6420c849e87ef 0xe4a1fcc5e10b42 0x1caa20cc47b1036)))) (q (q (q (w 0x69c11d4859891a 0x10e421482c690b7 0x9dc14c485d8866 0x218624a872a90bf) (w 0x122a431c3610e49 0x98c24e4865889a 0x58c1d2810290cf 0xd3c21048698082)) (q (w 0x177c2ee849c90d7 0x21be1e1849a90db 0x219a438c2d90879 0x10407e487388ae) (w 0x28409780ca90eb 0x173c2c2838e90ef 0x15362ec854c8b0b 0x14822a7c5c70a9d))) (q (q (w 0x134e0fc805509a6 0x1ca225bc4b70009 0x16ec2d145218892 0x54c23584150b72) (w 0x16e614d829d03ea 0x1f622ddc3c30e49 0xe322eec5df0bba 0x166c26c487986c2)) (q (w 0x4a410e44d980aa 0x2bc138821c90f7 0x21f6138849e815f 0x54c20a487f87b2) (w 0x1a2440c1f5053e 0x75c10d44dd89ba 0x21b42e541d783b2 0x2216096829c9107))))))) (q (q (q (q (q (q (w 0x412294c5cf0a51 0x220c23d48878082 0x222602081029107 0xc3a3f9c02b0fe5) (w 0x9c43b430f8652 0x64e014819290ef 0xb5a0cac0290329 0xac16842d78056)) (q (w 0xb5601582d485a3 0x6c20d7c039035d 0x2240b441b18072 0x39601b80e482d3) (w 0x38a0d6c0390359 0x2240b340e3806e 0x10e01a804282cf 0x7fa0b2c08902c9))) (q (q (w 0x9c06541ff8116 0x32601380c88197 0xd42063c027018d 0x2341a94351811a) (w 0xd5e046835686a7 0xb4a01ac0350089 0xec17340458056 0xb9e01d82e885a7)) (q (w 0x1fc2174c08d06a9 0x7c05b43558056 0xfe00e803e816f 0xb1a1a4c0850691) (w 0xcc16e42c78046 0x66e018819a85bb 0x3620ccc0310331 0x840c540d9805e)))) (q (q (q (w 0x7e604181f88317 0x56a05cc01f0171 0x2040ac415b8102 0x1fc612987f882b3) (w 0x12262c4570989 0x12f400244bb8976 0x1625f8004897b 0x15225fc4d700a9)) (q (w 0x136c02a44d589aa 0x135e271806880ab 0x272034c4e500d1 0x1704239409d89d2) (w 0x138e2e1847289b7 0x1622239c5c508e5 0x169c2c944e58b4e 0x2762d3809c89d3))) (q (q (w 0x163227fc54b09fd 0x177c29c454b8bd2 0x16262ef858e8a73 0x136a2c6c5df0b7d) (w 0x175c28d44db8b9e 0x150e2eb85428a37 0x1472276c5d909d9 0x17642b3451d8bb2)) (q (w 0x163e2ec85948acf 0x13ba267c5c7099d 0x171c27a44ef8b8e 0x143e2e3850e89eb) (w 0x15aa25dc5c70975 0x16cc25e456b8b66 0x12fe2d984be897b 0x1a226bc5b309ad))))) (q (q (q (q (w 0x152400240698b36 0x1562a48054800b 0x6201bc0370031 0xe400c407380e6) (w 0xee01d80188073 0x62038c0710031 0x193400c45498c5e 0x165631f80188b27)) (q (w 0x622cdc6370031 0x18cc00c45a78ca6 0x16fe31d80188b67 0x622e0c6570031) (w 0x197c00c45c38cb6 0x171e32180188b8b 0x1ea00cc6490031 0x3c03d400d801a))) (q (q (w 0x46008807a801f 0xfe03f802d007d 0xd2021c0250085 0x17cc2a44035804a) (w 0x152630b859280f7 0x166a2c9c6070b29 0x187c2d345958bf6 0x169e2fb85b28b37)) (q (w 0x17022d9c5ff0b7d 0x189c2e145bf8c46 0x170e31585c48b83 0x622e2c60b0b8d) (w 0xf0c37d40198c26 0x111c24445c78dfa 0x126a2ebc39d0b9f 0x7ac0c945c78b8e)))) (q (q (q (w 0x2f42ecc22d0456 0x17a60c387768bbf 0x17ce01d80390889 0x127230bc0610225) (w 0x115c2f486238eae 0x4c2ef462f84d2 0x18ce06180fe8bbf 0x9a436b83c30da9)) (q (w 0x171e2e387cf093a 0x1b1c381862f0db9 0x18ee04380348c6f 0x38a31fc2cb0601) (w 0x1dc2024643829e 0x9c1164405880e 0xa3c37744078052 0x1bd414786e28c93))) (q (q (w 0x192632487008c9b 0x194e12a803d0379 0x195e126824b0d31 0x195c35a82550d39) (w 0x196e06983928caf 0x197e06282830455 0x5543abc34509bd 0x1abc208840f02ae)) (q (w 0x189439f86590d22 0x1cfc1e187368ff3 0x223612d83b49117 0x172c3de85890436) (w 0x80c0c383bf08f6 0x1b2c374835904a2 0xa3c37386eb0d6a 0x1acc12386b4911f)))))) (q (q (q (q (q (w 0x92c12886ca9123 0xefc44648919122 0xd6410181870436 0x1ae4367870d0e16) (w 0x172c3de85890e12 0x944367489388f6 0x224e44988958d72 0x225e20883d109bd)) (q (w 0x225c398835b071d 0x226e1b0838e9133 0x90406688990e4a 0x6f40cb803100fe) (w 0xa6c0a981f5036a 0x98c1338265053a 0x174426381870436 0xa442e985a50b02))) (q (q (w 0x1ef43c282030b92 0x2da44cc47b0b96 0x24c074875b09da 0x10441da838f0242) (w 0x1b541df835b06e6 0x1b4c36b86390cd2 0x227e215875c913b 0xdc41b982a70122)) (q (w 0xefc1d9838f0b1a 0x199431a86bf06c2 0x1e1444c86c10d7a 0x1694148889d0406) (w 0x1e343de85890b02 0x11ec2e585c90ba6 0x42c44e48939126 0x16242c085a5076a)))) (q (q (q (w 0x172c2e485d30f1a 0x1b541df835b08ee 0x226612886d30dae 0x10a421580930eb9) (w 0x163444ec373076a 0xefc2e5878d0b12 0x17e4332829108ee 0x1afc10183610c6a)) (q (w 0x226436086bd0d66 0x140c3ad48939126 0x504450c10f1133 0x104409080931147) (w 0x16941b983b5071e 0x174c3c685890b02 0xd6c23b85cb0b92 0x18f433886fb077e))) (q (q (w 0x224e44986fd0df2 0x13341d984290615 0x212c18885250a96 0xa742b38263050e) (w 0x80c20881530eb6 0x223442542878522 0x16842cf85290b12 0x15e42c84287850e)) (q (w 0x46c09083b506e6 0x104426b850d02b2 0x2272452c35b077e 0x167c2bc84db0b12) (w 0xa1c12788a50b42 0xd6c1df81870522 0x14240ac42878406 0x1b741438712913b))))) (q (q (q (q (w 0x1a4439b87030e9a 0x1a4c39f86c70cb2 0xa1e39686250c4e 0x9943b148939126) (w 0x22a61df8810914f 0x223a44fc429113d 0x2b4451488f9126 0x20441da838f016a)) (q (w 0x17243c685890b02 0xefc1ad84770b96 0x18f433886cd0df6 0xa1c44786fd0df2) (w 0x223e1628370850f 0x123439a489387a2 0x1212455c7391147 0x142ab48ad888e))) (q (q (w 0x22c601988af85ba 0x564185856b0a19 0x16042ce84110ad7 0x2b408588b1071a) (w 0xb0c16280b50166 0xed41d984290856 0x16343bd83711022 0xd6c101878d0b12)) (q (w 0x12fc28648b3877e 0x2cc13288b582b2 0x204442581090626 0x15f426583b50766) (w 0x136c27184730b22 0x2140c3835b0406 0xb0c05688ae88e7 0x10a401983711022)))) (q (q (q (w 0xc4c45348af8856 0xecc4258109021a 0x15fc2a584cb076a 0x10a421588af0aea) (w 0xcc0c3835b08e6 0x13cc06c4313810a 0x4f4084810d02b2 0x15e445784da88e7)) (q (w 0x93c23983b50b22 0xde409e8313048a 0xe341c7840f0822 0xefc45985830b3e) (w 0x1cf2189c35b0406 0x13ce3a08473891a 0x1ad2189c4750626 0xe3c14780cd047a))) (q (q (w 0x1aea453c35b0b06 0xdc416186c3115a 0x1b041df88a70f1a 0xc4e455835b0626) (w 0xc2c16083190871 0x216439743199162 0x1b2a189c31310b3 0xe3c14780cd047a)) (q (w 0x229e369835b0b06 0x12da456c42b1161 0x9743ad858d0856 0xed415e810b021a) (w 0x229c3c6858906e2 0x19a436a83bf06b6 0x1b4c36b85fd0c72 0xaf416e43138626)))))))) (q (q (q (q (q (q (q (w 0xefc428837105d6 0x1be437d835b0dfa 0x26408d810e914f 0x15e445348b1827a) (w 0x141c45883b50b22 0x4f426084d70aae 0x167c1c6838f0822 0xefc338863d0b06)) (q (w 0x1be437e86fb06b6 0x81425d85048b23 0x22b40a0858d021e 0x22820a0c38d071e) (w 0x16042ce8411027e 0xaf405a80ad0282 0xdc440883b505d6 0x16443c6858910a2))) (q (q (w 0x1b3437d83bf06b6 0x1be4302863d0ce2 0x50614383130dfa 0x44006800f0a91) (w 0x20420a42878d06 0x1dfc16e4313810a 0x111c24145058066 0x18f624686488b23)) (q (w 0xe3c3e3868384b2 0xeda3bfc3610b06 0x123438848518132 0x564127884a914f) (w 0xedc20a88ad84b6 0x15b4286830b068e 0xc4c28284c109ae 0xf041e285810b3a)))) (q (q (q (w 0x1bba458c0330522 0x1f1c1c748b3891a 0x61c1b088b1116f 0xbc2341c6830852) (w 0x1ab401e88b1868e 0xe841ce848d0e3e 0xe342c3855f090e 0x12ca341c3610d06)) (q (w 0x2e41d084eb0c62 0x212c00f824f090e 0x424086825b0442 0x1ef42c48683076a) (w 0x80c1b083670efe 0x13ae2158429030e 0x144c2cf88810379 0xed419284d08d07))) (q (q (w 0x29c2dc84b304ce 0x87c131826504b6 0x1a0c3de85891096 0x1ac41a3824f007a) (w 0x121c2eb83a10e46 0x1a5431487470e2a 0x10a421584eb0cba 0x13ae0c3820306c2)) (q (w 0x212c048824f0171 0xf0426882650442 0x22b22dcc203078a 0x16e41da84110212) (w 0x135c26e84f10a1a 0x16e60a283130066 0x1394274838f06f2 0x138c410859d0a4a))))) (q (q (q (q (w 0x11d41b384eb099a 0xde60c3820306c2 0x1b12275c3a1090d 0x1dfe3648683891a) (w 0x123436d437986f2 0xde4456c6df1103 0xe3a1bcc8ab09e6 0x16941c685b98b72)) (q (w 0x174c3de85890b02 0x11e445cc5cb0b92 0x12343a4862104a2 0x22ee0c3846d06ce) (w 0x1a0a45ec48d0e91 0x22ee23988a31176 0x208245fc25108f1 0x1334292859d0b72))) (q (q (w 0xd8427184e909ca 0x61c45f86250406 0xd8426685c906ce 0x11dc36344e38406) (w 0xd8426685c909c6 0xa4426f44e38406 0x22ec27188a289cb 0x22e2239c88108e6)) (q (w 0x1b241b088bf030e 0x1d0436f874d0c52 0xd9c1bc84730e72 0x1c7a0a0c2590282) (w 0xefc1b94379891a 0x138e3e8837088e7 0x66a274c3470e3d 0x5b60de81bb02da)))) (q (q (q (w 0x16e613281830435 0xf041a0c341081d 0x22e60ac84169043 0x22ee344865109bd) (w 0x23061ae835f0965 0x93c05987930ff5 0xed412d821c8f27 0x15d42bf854b0996)) (q (w 0x80c12780b30ff6 0x1d9212dc3bf06b6 0xdb421a457f8782 0x230e10f836d88da) (w 0x9442dcc2030b71 0xf541e88764918b 0x23261e3888e918f 0x2d405684b309a2))) (q (q (w 0x231410f84290856 0x172c3c687bd0b1a 0x193c101818708f2 0x9441ad86850c32) (w 0x1542cc83e09197 0x1a542088415063a 0x1df407743e18c52 0x23360c384388b33)) (q (w 0x233e0c387791095 0x124c3a548d184c6 0x235601e82f291a7 0x73412f80930221) (w 0x6e246bc5030a3a 0x3401c47cb8f96 0x123c46948d98022 0x2d410e41418282)))))) (q (q (q (q (q (w 0xe3a46dc20304ce 0xb0c21c48dd86b2 0x23862cf881291bf 0xdc2471c4dd0a11) (w 0xdc215dc35d0576 0x6d23ddc2c30f76 0x7dc0da48e58336 0x6d6266842b0336)) (q (w 0x239e03f80830379 0xc601680310371 0x225e4718159112d 0xb74471c2c306e9) (w 0x155c27a80d9015a 0xe3a27ac4c109c2 0x16a2474c3590ebe 0xab427a45a9899a))) (q (q (w 0x23ae148884c89eb 0x12da476c1f5053d 0x1fec1aec35d06be 0x10ac0cd48ef918e) (w 0x1dce215877291e3 0x133421a820b0971 0xaec25b44b98ee6 0x2c405482bb89a2)) (q (w 0x23cc1ae85bc91e7 0x23ce26e875b118e 0x1d6a47ac757081d 0x1a4415dc4dd0576) (w 0x5f4056847b0cb2 0x236c2dc8783043a 0xa4410182691096 0x17843d985290af2)))) (q (q (q (w 0x56247bc3d3106e 0x7a4284828d0232 0x54c14e829f09ba 0x1a4438981198822) (w 0x23dc128824f0cb2 0xf4c41b85e50b4a 0x1426148849904b2 0x44447bc1cd04bd)) (q (w 0x2b426885010a36 0x236c10e832502fa 0x20dc24e88c51096 0x172c3d087bd0a72) (w 0x11e4128820304d2 0x1864342873f04a2 0x140614883b10a12 0x1b1c1e987dd106d))) (q (q (w 0x17a2280c5010d82 0x146e2f085098a52 0x23e61e985e9906e 0xe3c189802f11d5) (w 0x61c11080ad06b2 0x1f7c294828f0406 0x9a42f285a50bc2 0x23e412783d3106e)) (q (w 0x6040c482ba91f3 0x212c46d821d015a 0x17e433282910406 0x6041ae42bb8c6a) (w 0x95c05987fb0442 0x80c26e875b0a66 0x18d42fc866508ea 0x15e429488f90576))))) (q (q (q (q (w 0x9a41e988370bc2 0x137a15dc28f0522 0x124c39e48f988c6 0xaee0a085010576) (w 0x14061af80ad06e5 0x44247dc17d06b9 0x80c46d821d015a 0x61c05a822091fb)) (q (w 0x240612888ce91ff 0x1042481c0ad0441 0x1de44624905827e 0x241e23187648ef3) (w 0x12fc04985070221 0x242610185b9043a 0x172c3de85b909bd 0x2641c7490b88f6))) (q (q (w 0x1604088809986ca 0x16e40ea852504be 0x80c44c875b0eca 0xec40eac53b0522) (w 0xf5c134849d10fe 0x106432c4899906e 0x189220cc033005e 0x80c20c88990f3a)) (q (w 0x2266148890a8f3b 0x136412f851f0399 0x212c2dc890902fa 0x242e24987489213) (w 0x243613488cf0d21 0x25e04b8091071d 0x14243ce490f8172 0x235c3ad479d921a)))) (q (q (q (w 0x1e7628d879c91af 0xa4410187831211 0xf5c134887f0a76 0x75229dc5e1106e) (w 0x241a0eac3b10c22 0xf5c134849d10fe 0x13ac2fa4909906e 0xa443ad81d51212)) (q (w 0xf5c134849d10fe 0x18c20eac5e1106e 0x754486c64709d6 0xa44484875a83ab) (w 0x743e480ee9213 0x1f26484801d803e 0x2446019802f0725 0x160427e81d50f92))) (q (q (w 0x178429d85250a5a 0x6ea0eac5090762 0x13ec28a80f10efa 0x13ac33083130b42) (w 0x1fc041867d0cda 0x1e7414781d50102 0x12741eb890683ab 0xfe43ad8509906e)) (q (w 0x189414882690bc2 0x23e229dc6910cb2 0x189447c47c98522 0x241e12886910cb2) (w 0x243c489c1830441 0x1d6c48ac4ed0eca 0x12741eb8906922f 0xa44134883710fe))))))) (q (q (q (q (q (q (w 0xf5c1ec8916920f 0x179448bc5a50232 0x14ec29487df120e 0xa4410182690932) (w 0x1c4c34886590c4a 0xaec0ea8251049e 0x2e2483c14104b2 0x135c46b84f10002)) (q (w 0x24660c3822091af 0x242248dc45710b9 0x247633e8611121a 0x179429487df122d) (w 0x96448e89178bc2 0xa4410182690932 0x1c2433e8611121a 0x242248ec1d5049e))) (q (q (w 0x882484c5f50cc2 0x245c484491f921e 0xe8433086a10bea 0x9a424c8259090e) (w 0x242648682910406 0x754483891d049e 0x137a0eac2bb0282 0x127442583d703be)) (q (w 0x1e843de883710fe 0x1994134847b0b96 0x77e14886350bf2 0xe4c1c6809b01b1) (w 0x17e433288f88137 0x12741eb887f0c6a 0xa443ee8269106e 0x1994134850881b3)))) (q (q (q (w 0x74c0e645098bf2 0x29c088825f02de 0x14a429b884b043a 0x9a428485e10bb6) (w 0x14a41fc416f8406 0x147c0b788f9815e 0x135c034875b0a0e 0x5be31a86650406)) (q (w 0x1f521a0c3d70681 0x62411040ed81da 0x16941a0876501da 0x14242f085e50a52) (w 0x1d6c2fc820304d2 0x1042076c6350cca 0x55c284c5e50b4a 0x5bc07683d910fe))) (q (q (w 0x13ac1ce86990d76 0x1af406c86c7090e 0xec40a0829103aa 0x1e6c30040ed8576) (w 0x75613488ce82df 0x16e40ed85270379 0x12fc2cb451f8306 0x13e4079452787be)) (q (w 0x149c0928129015e 0x20dc24e83250a3e 0xf428d820304d2 0x13ac1ce86a90e36) (w 0x18640ea873f090e 0x1aa2057c7270d0a 0x944127873f09d6 0x3b43608727015e))))) (q (q (q (q (w 0x2be15d83b10282 0x2272076c2af0eb9 0x104415dc4dd0242 0x18bc0a044f98626) (w 0xecc0b880ec8f37 0x3b61ad80ad09b6 0x1a6420880e91135 0x1b1c07686bd09d6)) (q (w 0x1694425821d08f6 0x14a43ef87b30a96 0xa442f085db0bca 0x18d435f83c3106e) (w 0x1e6c36086650bf2 0x2bc101814104d2 0x5c61e985ba81db 0x192c34081190e15))) (q (q (w 0x103c18d856a8b77 0xabc08483710822 0xd6c26d83b3076a 0xabe2bc82910406) (w 0x19f432381190e11 0x152c2d285bb055e 0x20dc2f085db0bca 0xa4412c849902e2)) (q (w 0x17942d28118855f 0x19643488713106e 0xa4412c84991116 0x9441278141015e) (w 0xd9c484431b81da 0x2bc0a082af0636 0x227a157c0ed049e 0x152c1da831b821a)))) (q (q (q (w 0x20dc2f085db09b6 0x13ac39383c906b6 0x1a14398873f0d52 0xa44157864f0c32) (w 0x94405782030282 0x462157c0ed049e 0x4622b5c35b0ff6 0x1b0431a866504a6)) (q (w 0x3ac44d41198d72 0x1b1c27586990822 0x16942b586bd0232 0x179435c85790fbe) (w 0xf0c41b82910bc2 0x1b0433286350d7e 0x50424c80ed055e 0x1b6a057c0af04b2))) (q (q (w 0x118426f40eb8926 0x16ca076c26b04da 0x19ac0068011001e 0x97444f84da8233) (w 0x176c2a583b5021a 0x3b424f42af8bc2 0x1272076c2af0b8e 0x15ae135846388c6)) (q (w 0x16ee148875b0eca 0x103c135831f09bd 0x171e148849f0936 0x1d6a075c0af01d5) (w 0xd84076479b8522 0x18e42fe82590522 0x1b5c36a83c30cd2 0x2be0a080af01d6)))))) (q (q (q (q (q (w 0x236a075c2510ef1 0x3b6128847b0ede 0x20720a0c5cd117d 0xd143b24779814a) (w 0x104420781590a16 0x174c3de85a50f0a 0x3ac07688bf0b96 0x242c076c29104a2)) (q (w 0x1a440a083128a17 0x124c39541418a16 0x1b120a0c1410a17 0x5060a0889d8926) (w 0x23cc017802d01dd 0x13f43c2821f02fa 0x172c2e9878d0f7a 0x93c101880101d6))) (q (q (w 0x13ec2d0489f8166 0x20403f841701e6 0x1ef440e4417810a 0x80c40084fb8b96) (w 0x200a40ec0b3049e 0x227a401c20304ce 0x227e12780b3082e 0x14a4477817d043d)) (q (w 0x39c3fc85a10af2 0x189412780b3082e 0x13c08847f98cb2 0xd7429b81cb04be) (w 0x16e43c9852506be 0x140c3fc82650306 0x227c31286590f36 0xa4410180b3082e)))) (q (q (q (w 0x200c47a435f849e 0x172c2e987bd0b4a 0x191c396880101d6 0x93c1af86110cfa) (w 0x9943ab435f8522 0x169446d821d081e 0x2cc2e585d30f7a 0x1b1c35e82531002)) (q (w 0xd7c33285f90c6a 0xec410181410522 0xc4c20c88968283 0x174c3de85a50f0a) (w 0x94407588bf0b96 0xd1c282435f8522 0x16941c68415055a 0x14b42c084cd082f))) (q (q (w 0x1632296c2910a4a 0xe3c2c187938ee6 0x14b411080ad11d6 0x9940c1815906b2) (w 0x1d6c26b88c70a1a 0xd7c31286590d22 0xa44147820307aa 0x5643ab841486bf)) (q (w 0x21ee133887a8ff3 0x1ef42d288c50ff2 0x135c2e585d30a1a 0x191c396825108f2) (w 0x80c1af86110cfa 0xd740da435f8522 0x6d632c86250396 0x97c088800111c9))))) (q (q (q (q (w 0x14942638537036a 0x60c0fb85b90a56 0x140c463851104ca 0x1964348875b09c2) (w 0x80c1ea881d0c4a 0x93c148828f0762 0xc9419088cc8003 0x200c3ad81118eca)) (q (w 0x3ac2e587b90f7a 0x19f4323872d1002 0xd7c12780010c22 0x14e412f40018522) (w 0x212c47e85cb03a6 0x6d6132820308f6 0x174c2c68581082d 0x11dc14885cb0b92))) (q (q (w 0x135c286815906b2 0x72e33282910c6a 0x94c400876f0369 0x1d6c28188c70396) (w 0x18d436386bd07aa 0xa4400086650bf2 0x610183b10282 0x3b42e985a50625)) (q (w 0xc5418540ed917e 0x16241b883b30552 0x16842cf857909b6 0x159c0a0c35b114a) (w 0x1964348879b036b 0xa4410180ed0e6e 0x1cdc128889881db 0xf4430a864b0d02)))) (q (q (q (w 0x3b607683bf07aa 0x1fe427c82670439 0xa4426b850d0406 0x191c33e86110397) (w 0x74c1e2857e83a7 0x174c3de85a5118a 0x94423c879b0b96 0x19f4323872d0e4a)) (q (w 0x1cda076c0ed0c22 0x103a0e9c25b103a 0x1e6c3b287570782 0x174c3de85a51006) (w 0x1c9440080eb0b96 0x184433e86470e5a 0xa44076824f03a6 0x159c3f8814081db))) (q (q (w 0x1af41ad83bf0f36 0x199431a86bf0d8e 0x80c000829101da 0x123c46587308003) (w 0x22fa076c7270d82 0x3b439f414189f6 0x21ea000c0010e82 0x1de41c140ed8406)) (q (w 0xb4458864483a7 0x14343fc42a98066 0x72e0e584d701da 0x99c07684f90439) (w 0x72a1aec2910406 0x44420741cb8522 0xc4c14887570f36 0x16943dc80eb0832))))))))) (q (q (q (q (q (q (q (q (w 0x1ef440187850ba6 0x44612888010b96 0x16341c684290a09 0x172c148820306c2) (w 0x169418985c90b02 0x72a1afc8010ba6 0x16943c288c50626 0x11e42e585d30f7a)) (q (w 0x44608882510832 0xd8c2c682ad0719 0x10420e5c0cf096e 0x22641e08417907a) (w 0x174c3de85a506ba 0x94414888bf0b96 0x13ee3ab88b88833 0x1392088c1110d05))) (q (q (w 0x234c39c835f1042 0x174c3de85a51006 0x197440080eb0b96 0x1b2412886290d2a) (w 0x20f41f0435f8222 0x174c3de85a506ba 0xa4423d80eb0b96 0x106412886950cba)) (q (w 0x1a5431486c906be 0x41b381110cba 0xe3c08688ea8003 0xf043ef8589076a) (w 0x1fe43b285a10b3e 0xa4426b850d0f36 0x16241db40eb86c2 0x43404b830b0b06)))) (q (q (q (w 0x60c11080b90006 0x3ac296805304ca 0x159c276828f0406 0x14340ac83610f36) (w 0xeda075c29109ae 0x22f43a641118616 0xc5c1db40018002 0x4241da4183876a)) (q (w 0x600084f2862f 0xd1c40981250829 0xd7e45f874c86bb 0x21f0c3c5062d) (w 0x75600081df03aa 0x754000825101b1 0x36448086c081b3 0x17a206cc00104d2))) (q (q (w 0x1cfc363879d1116 0x14a43ef891483ab 0x9a4101853b0eb6 0xd9c34886590c4a) (w 0x1cfc1ec83d70522 0x436381d5049e 0x13e448c41df81b2 0x169414886590406)) (q (w 0x20dc2f085e50a52 0x1cfc127826903be 0x364363800103aa 0xdcc47d879a83bf) (w 0x80c14884f90442 0x1a4432c86250e7e 0x1784294857904d2 0xf4c41b85e50b4a))))) (q (q (q (q (w 0x93c0ef872d0e7e 0x406c86c703aa 0x36625388d28003 0x36606c848f0e29) (w 0x75610182651225 0x36600080d9015d 0x16842ae82c111a9 0x61c3e541df9042)) (q (w 0x131c2af82f105b2 0xcdc1a942658a56 0x5560aa84de8833 0x229a292c4151042) (w 0x14ae0578001094e 0x93c40185b90ec9 0xd1c0ef82650a5b 0x1d1c2eb8723007a))) (q (q (w 0x18a434a865d0f36 0x152c2ce41df849e 0x1c8c07583e106ba 0xd9c3a385d706c2) (w 0x77c31486950cba 0x406c852b0e72 0x7dc28f846a81b3 0x16842db8813118e)) (q (w 0xafc46a40eb868e 0x3ac294855d0a5a 0xd1c01e824f0f36 0x10541ae815881d7) (w 0xab416e4159868e 0x9961d485ce83bf 0xa4412d81b50eb5 0xefc32086750406)))) (q (q (q (w 0x129c24787090e16 0x2364070823c836b 0x6a40d585c301c3 0x10f421f82e105c6) (w 0x96e34b862b088e 0x136c46e84f50719 0x5642d085790fbe 0x96c39180eb06b2)) (q (w 0x1bcc26b87470a1a 0x1974101828f0522 0xe32075c6290d2a 0x96e16c815986b2) (w 0x3640da80eb0e5d 0x1ae206cc001015e 0x2bc06c86c9094e 0x93c31740d98002))) (q (q (w 0x1f620dac0d901d7 0x247a1f0c2690bc2 0x1e6c2768367030e 0x167a27ac2690406) (w 0x147e189845710da 0x169440981871235 0x1441ec887f0bca 0x1e6c27a854d009a)) (q (w 0x16b41b382690a3e 0x1361f087df0a52 0x7321f0c2690fb1 0x46c110825f02fa) (w 0x46e02782030242 0xbc41c985810ab1 0x19441328645068e 0xcc017802d0c62)))))) (q (q (q (q (q (w 0x29448c404d809a 0x73604287568243 0x406c81b50099 0x6d6415840e809b) (w 0xa3c28288eb0729 0x204209425f8522 0x8411044f5810a 0xd8c1c64505803e)) (q (w 0x14ae41482208a3f 0x184433e86470f91 0x20dc24e83d707a6 0x80c12788f904d2) (w 0x139228dc24f0a36 0xf4c27a453987ae 0xf6429c453b8cfa 0x11940c3885c8a73))) (q (q (w 0x204c028811b0826 0x14742a6850d09f6 0x1414148879b09ae 0xa4420b40518406) (w 0x16b429c805111fe 0x178429485050a6e 0x14ec2ed820304d2 0x1461f085e50b4a)) (q (w 0xf4c3cd84ed121d 0x14402781d509f2 0x17843ef85290522 0xf842f285a50a76) (w 0x8841b68394809f 0xcc0178647030e 0x14a43ef85ad009e 0xf8410182690bc2)))) (q (q (q (w 0x13606c804d0a36 0x13e1e1889d0d7d 0x204c35d85d70d85 0x13c41b85e50b4a) (w 0x13e026800101b2 0x1b0c223825b0879 0x1f7c2d288130d76 0xf4c41b85e10bca)) (q (w 0x364026804f0d7a 0x129c386404d8002 0x14607586c0809f 0x16b4294852b1199) (w 0x61c22b849d0bc2 0x80c02886a90742 0x13c3a082690d82 0x14600080af009a))) (q (q (w 0x12741ed83dd0f91 0x9a426585e7106e 0x61c481877281b3 0x193c1ac84db01d7) (w 0x17843cd87270c32 0x193c10180d907c2 0x9a436086850c32 0x4057804f0e82)) (q (w 0x6028804d0e4e 0x2402027c2db0a3d 0x61442e405184d2 0x220208dc54d0eca) (w 0xca416841d58002 0x75436f425b8566 0x12b405741d58002 0x126a057c1d50932))))) (q (q (q (q (w 0x104e20783299056 0xb8417180e10071 0x10fc21e81a90356 0x19ac2ff86d9088e) (w 0x2372070c28f0d96 0x105e3ef85791092 0x1f3a070c0e10da1 0x19a42fe856b0a72)) (q (w 0x7dc23544f98c72 0x139428dc45f09f7 0x210c2d2835d0682 0x17f427c85e30bca) (w 0x3841a386690c72 0x1acc36b81d5015e 0xf640aa40018002 0xd1c4098341082a))) (q (q (w 0x386136849e815f 0x117424d415587b2 0x55426881d587ae 0x29c3b943418ad6) (w 0x61c22c821f0866 0x1974101852d09f3 0x1ee412886290d2a 0x234414c452b8f7a)) (q (w 0xfc0b1816d03ea 0x1444263852b0d62 0x13842e585d1099e 0x1d3412884790f36) (w 0xbac254865d0d2a 0x6e229cc28f0522 0x116401f843311e2 0x233c13384e509f2)))) (q (q (q (w 0x1ef426388c5030e 0x174426785110f72 0x11e43cd84e10b96 0x225430486750c82) (w 0xbac10185390e26 0x1392133c28f0522 0x1c4a27cc79b09f2 0x99c000453984a2)) (q (w 0x16340b981b884cf 0xbc40e5838b02fa 0x14b40ad834301e2 0x944101803d1006) (w 0x115421e40f18f7a 0x135c27b809b05b2 0x1a5432e82910137 0x1d6c28680f10e8e))) (q (q (w 0x1034147829109ae 0x1d3431486950cba 0x157c26385cb0e46 0x13f42e485810ba2) (w 0x12a40b9c35f0ba6 0x135c28680f082fb 0x160427e82910f36 0x190438384c70abe)) (q (w 0x17242e986090cea 0x3c623c85cb0ba2 0xa3c148809b0e1d 0x11e407885c90b02) (w 0x103438986750c82 0x4133817d0a72 0xe5c1f981d28137 0x191c27c40f18406))))))) (q (q (q (q (q (q (w 0x61c473821f0166 0x200c10187830b72 0x1ef426380f1049e 0x11e42e585d10f72) (w 0x5f600088bd049e 0x58c46782630539 0x1e6a0dcc2510d4a 0xdb405680310972)) (q (w 0x6e40c388e7043e 0x1ef4263878301e2 0x172c2e885c90f72 0xc6101825108f2) (w 0x3c616284591199 0x43408483c70ec5 0x22f20dcc3b70766 0xc60be80010062))) (q (q (w 0xfc0b188ed02d9 0x133c288852b0d62 0xa3c14884e10eb6 0x9442e585d1098e) (w 0x197434a874d06be 0xbac04d80010062 0xcc01783908063 0x2240468424807f)) (q (w 0x5f645387148137 0xee421340318062 0x26e04d8089011a 0xd843ad80970f25) (w 0x1cd432a868d043e 0x1e0c247848d030e 0xa4412882030f7a 0x11e42e485810b96)))) (q (q (q (w 0x239a04bc8bd04a2 0x25c0b941cb830e 0xc63bf80310002 0x25e25583a3090d) (w 0xdd20b9c399090d 0xb0c3ca41d38f22 0x1cac133c24f0166 0x61c1d383990d5a)) (q (w 0x12ac101871f090e 0xdb6255848686bf 0xd7e04b848d06bd 0x1ac439782670e45) (w 0xdb41d383990746 0x80c000835f030e 0x1332018c17d0062 0xf941c142678ee6))) (q (q (w 0x99e133875a86bf 0x1dfa1c5c3590d79 0x42405c40318062 0x11e431b40b9821a) (w 0x42612c84cb0baa 0xee62ed854b0765 0x1392090c12106bd 0x2462212c3cd079e)) (q (w 0x109225cc2690406 0x160c3d088370ad6 0x29407f80cd071e 0x48439b83610972) (w 0x196431282690406 0x94412786af0d22 0xf6c27241218c5e 0x20dc2b583dd099f))))) (q (q (q (q (w 0xe54156825e89ef 0x13dc2f087df09b6 0x414475803505d6 0x80c25c80a5015a) (w 0x914090872d06b2 0x1a4432c86930c4a 0x18bc128824f0d5e 0x132c2f387d8806b)) (q (w 0x1abc0b18269006a 0xc43178251049e 0xb40b640358002 0x119c26a84e50a22) (w 0x20dc24e80ed08ba 0x172c2e887a1098e 0x1e0c147826908f2 0x1c4c33a85b90406))) (q (q (w 0x1612076c5390212 0x13dc05685e111d6 0x3641ac828f0972 0x93c357839b0e5a) (w 0x1a4432c86250c5e 0x4076803500a2 0xbb40db40358062 0x14c0fb82c708d6)) (q (w 0x1444055819b11ae 0x1d6c270854d0ee6 0x80c11085050a2a 0x10a421588cd0a52) (w 0x1462d681870866 0x2ae32084ab1219 0xabc05c83210221 0x1d6c02884ed0ace)))) (q (q (q (w 0x152c29b85e31086 0x80c11085050bb6 0x10a423688cd0a52 0x17842d681870866) (w 0x214041846a80a3 0x9a422b80ab00a2 0x18bc127828f0522 0x10ca028c5e31086)) (q (w 0x1d6c0c3845701d6 0x14a428285ad0522 0x14410182690bc2 0x11b41ca405187c2) (w 0xbc0c384570866 0x1f7c2d680510066 0x11aa028c3e10bc2 0x21404180ab88ae))) (q (q (w 0x178c42180510173 0x13fc2c5405187c2 0x4028803481b3 0xd6426440358062) (w 0x3ae3ee83e080a3 0x15e447140ed8d8e 0xd6405984f70bc2 0xe8c34c86bd0d76)) (q (w 0x3b41b683a70732 0x18d42fc86650d72 0xc60008031006a 0x41201ac35b0769) (w 0xbcc33c40ed82c6 0x2372084c08500fe 0xac1c44121819a 0x4401b416d804e)))))) (q (q (q (q (q (w 0x69c0e24221801e 0x10ac102858c84bf 0xabe1378462855b 0x5921c4c1810ec1) (w 0x11bc10d414b8296 0x14a4231c433072b 0x46c2b844678b5a 0x30c115411b8692)) (q (w 0x20643b487fa8973 0x13342ed44c986b2 0xb1415e87628997 0xca6194881289db) (w 0xd6416187e106e1 0x13e63e8841089ef 0x17418284190611 0x187a015c02b004a))) (q (q (w 0x178424e405d888e 0x876311821c8833 0x141621184810841 0x1d8a06cc0d901dd) (w 0xdd2295c4290856 0x11b40e9452d88da 0x61c1618775043e 0x10a421584b283a7)) (q (w 0x3c429587748a73 0x61c2f885ed0036 0x14ae0c385aa81e3 0x1e342c6842d06e1) (w 0xdbe1b7821e885b 0x126a29dc8cd030e 0x62216c7a1085a 0x1c1de83d3109e)))) (q (q (q (w 0x12722bfc00b0012 0x68c12045858fba 0x162e13488828483 0x16e609581271021) (w 0x9c0148285045d 0x173e26685c8845f 0x175625f853f04e5 0x127a2f3c3d31081)) (q (w 0xa3c30145e98fba 0x9407646038c0e 0xf6c24d40ed804e 0x13de1df84f68c0f) (w 0x14fe13a84bf0a7d 0x186a311c4910b85 0x206c1c8457f8afe 0x18be225859a8c57))) (q (q (w 0x2400384950b7d 0xc8424d46318016 0x180a31ac461119a 0x6b422246038c62) (w 0x3b402e802a8c63 0xe9c076402b8752 0x18de1e9881481db 0x1222325c48f0b85)) (q (w 0x52407246838892 0xd6c1e483728d33 0x1b5e1e4849e8d77 0x12d6161852d0969) (w 0x170a296c0f901c5 0x17fc117822710e6 0x1d861ac83908eaf 0x216c2ca82510ead))))) (q (q (q (q (w 0x1c014861f0c16 0x180c013800b0012 0x1c42d859a8eaf 0x1d8e301800b0012) (w 0x94014844904bd 0x2412fc59b0c06 0x183a3b4c00b000e 0x1ee401583d30f76)) (q (w 0x188c076861b0f1a 0x3b430d804d0b26 0x93c0c385c50bee 0x101c2d987630b2a) (w 0x1c00587570c4e 0x48411e402b8012 0x160c090c603009b 0x1f7c090402b8056))) (q (q (w 0x214a015c02b0bc2 0x97c2fd41218742 0x4842d3824f04bf 0x2400384070b66) (w 0x216c30145938016 0x101c2d982510bf6 0xac00c85930b82 0x166c0058009000e)) (q (w 0xae0058009000e 0x16fc2c9c48d0b85 0x2b405a80f08b83 0x61c3ba846d06ea) (w 0x116c2e1822f0b66 0x2c004800708ae 0x219c2e145c58586 0x23342ff822f044e)))) (q (q (q (w 0x1c01482c30b8a 0x182c013800b0012 0x172c3d0878d0f72 0xa62117c02b08fe) (w 0x6ac2fb81ff01f2 0x12cc0b6823b014e 0x20cc26883bd047a 0x17b402d801b055e)) (q (w 0x101c2d986030be2 0x98c00480070016 0x86c10f8593024e 0xb0430f846f0856) (w 0x182c21c84330572 0x61c0d987bd0f42 0x6420385b30b7e 0x11fc2e587b9045e))) (q (q (w 0x2c00480070056 0x2c00485c0814f 0x10a421a416d800e 0x115c0b6422f8572) (w 0x166a053c60f014e 0x17ec15cc1c5034e 0x240038029014e 0x29e30180250016)) (q (w 0x122c14f81490a59 0xb641c842c1800e 0x11b42f0843d0fbe 0x61c2bf84c50936) (w 0xb0425580cd08ae 0x187c11d81ab03fe 0x1da42ca823d00b6 0x170c30184070b66)))))))) (q (q (q (q (q (q (q (w 0x24005860b0f0e 0x29e0538627000e 0x61c0e9846f0ee9 0x184c059825f03a7) (w 0x101c2d984ab02e6 0x1c00480ed0b4e 0x15f428b425f8016 0xb0c059825f0b62)) (q (w 0x12ac2d381730c26 0x101c2d9860f01da 0x3b600480070016 0xefc1e9864b0a91) (w 0x2b422d80f084bf 0xb0c0e988cd016a 0x15f412f837081e3 0x16541ac80f10b62))) (q (q (w 0x101c2d982c30ed2 0x186c00480070016 0x5240ff829e81e3 0x16c00380e300ea) (w 0x214c2408769047a 0x3b407880190242 0x180c0058009000e 0x29c307860b0056)) (q (w 0x180c42d84548033 0x6600c80a70c3e 0x2400380290571 0x9630180250016) (w 0x10a42a8853b058d 0x14ac466805508de 0x89c2d982af0c6a 0x4ac3dc87a10f7a)))) (q (q (q (w 0x20cc44185cb04c6 0x9c00d802908fe 0x64175802b0be2 0x1c2ca816d08ae) (w 0x237200dc00b0012 0xf4c24d85e10fbe 0x7fc16084ab0c36 0x8f411d80cd0356)) (q (w 0x189c02e85d70c26 0x16c22b861f0036 0x5b400c860b0c06 0x6c31780248037) (w 0x640058009000e 0x261e7849e800f 0x74a005c3a30905 0x38a00cc2c30b5e))) (q (q (w 0x12ac0b9401b829a 0x660598018804b 0x87a013c3a30b21 0x1352014c181040a) (w 0x16e421984bb03c2 0x87c111846f040e 0xdd40c38029057a 0x3441c7402986b2)) (q (w 0xb1415e83888057 0x16e2f9859a80ab 0x16fa02ec2850535 0x1c02d40a7891a) (w 0x3b6098811280b7 0x192078c5cf08ed 0x1c42b4065800e 0x5b600383f68243))))) (q (q (q (q (w 0xea113c0070be5 0x1c01c403b800e 0x1ce00380728073 0x1c201bc007006d) (w 0x1c46c4071800e 0x1e003822084bf 0x103a110c2a50a3d 0x10e2152c34507a2)) (q (w 0x134215cc0230042 0x9a413782950a86 0xd1623088068583 0x22821c4c1a5087d) (w 0xedc1d98143023e 0x43c105858c823f 0x1d6c28384bb0ee6 0x24c08e84d709c2))) (q (q (w 0xe462c480350286 0x125c0a3812d0225 0x9b4268412d8776 0xf4624d849f08ba) (w 0x3221fbc2dd0719 0x1e9c1144407802a 0x98414c849503de 0x17c115812f0266)) (q (w 0x22c044885e8907 0x10d4237821e8917 0x135e0618382898b 0x4640e382510ccd) (w 0x394061807b0352 0x198c0818105013e 0x1b4035806f0ffa 0x1ee0458089010e)))) (q (q (q (w 0x22e04480870205 0x199c21a817f0eb9 0x196c3378243034e 0x3340a2808b0cc6) (w 0xe4c236836506c6 0x17243dc8581071a 0xb5403d847b0b96 0xc2416c82b1056e)) (q (w 0x1f42f78059060e 0x1a2c316808d010e 0x115c246869680b3 0x17bc3ad87730862) (w 0x1a3c15b862d00fa 0x22e21d824280f7 0x19bc045807b0601 0x21c06980d1019e))) (q (q (w 0x1d4c066868b011a 0x11dc2e587b9019a 0x5fc25b407b80b2 0xb7415b8553086a) (w 0x11b41b283630602 0x1ec1c9838f05b2 0x172c2e487b90b02 0x16422584770cce)) (q (w 0x23404385ef05d6 0xa1a02cc68b0c5a 0x160444d807b87fa 0x1ac03784770b92) (w 0x27c072408b80da 0x22a08cc1050206 0x1d420bfc66f0f8e 0x224043817f01a6)))))) (q (q (q (q (q (w 0x126a045c08b019a 0x115c3fb40d38792 0x11dc3b8843482ff 0x8b404f81208487) (w 0xfa61f4805686c7 0x108c035806f0815 0xfa404680890847 0x1a5a1f4c80f091e)) (q (w 0x1a5a21dc3e90ffe 0x145e1ac83e90eb2 0xc1c15b82d90f7d 0x11dc34983a30612) (w 0x21e1ac808d010e 0x11dc34984470d15 0x10ec28b867b010e 0x10ee0ec846a810f))) (q (q (w 0x15bc22f8349093a 0xac3ad84dd0eca 0x17bc04583af05d6 0xd9c206862d00fa) (w 0xf6c1ee83590cc6 0x11d41f48697010e 0x174442185cb0f42 0x211423b85c90b02)) (q (w 0xafc1b84087905a 0xf7424f43af87b6 0xfa423086968a2f 0x26c25586928a3f) (w 0xebc33d83a500b2 0x21c1f4869706b2 0x126c2f085790cee 0xfa434b83db0a3e)))) (q (q (q (w 0x12ac045869280b3 0x160a04dc6770136 0xe9440f44c38986 0x19ca28fc0870136) (w 0xabc2b5866b0916 0x14b60a2838e8917 0x1a4c23b85c90b02 0x14ee043809b074e)) (q (w 0x147c1ee848b09bd 0x164316807d0bde 0x19dc23b85cb0f42 0xe9c34983e90d2e) (w 0x1e3429d80870136 0xe9c34984770b96 0x1661ac80870136 0x16433f83e500ad))) (q (q (w 0xff404680890846 0x15ac21283d080af 0x13740348547052a 0xa1c1b0802b1032) (w 0x1ac2f7806f07fa 0x1e84316807d00da 0x11dc2e485810b96 0xe6c33183e90d2e)) (q (w 0x19dc25586930116 0x15e02c867f00ae 0x7240e381750329 0x21e22d84d080b3) (w 0xe32044c1750325 0x22e1ac83d30986 0x104448284170575 0x17942bc85a51022))))) (q (q (q (q (w 0x115c1e9849b0bc2 0x18b403e883b0d2e 0x19fa03ec0570d0e 0x1f6345807d0bae) (w 0xca403dc3c300f5 0x20b4253869708ae 0x19dc036806b00de 0x15c343807d0cf6)) (q (w 0x1e84411884680fb 0x1a5c02b868700f6 0x1ac036806f1046 0x15e03e86930fb6) (w 0x1ae16183d302fd 0x1b600981750241 0x1be3dc87bd08c5 0x1ee1cf80c3110d))) (q (q (w 0x64a03ec2630b09 0x33444d408d82ee 0x5de1ac87588137 0x8720cac0c30459) (w 0xf0c207421d84d2 0x97e007825e850f 0x34008800f044d 0x28c00d429580ae)) (q (w 0xaee3f582948037 0x20f2194c61d1175 0x94429543e98102 0x108e106803087fb) (w 0xc202ac02100a9 0x9c416040318366 0xc6615583188583 0x46a0dcc35b0371)))) (q (q (q (w 0x834018411b810a 0x122e1ac88ae88c7 0x97a261c1710935 0x1040e4425f80ae) (w 0xc1c19582d48a3f 0x68c11d452b860a 0xcd419383528a77 0x1c9c1e48730866b)) (q (w 0x34003417182e2 0x28c089400780ae 0x132e265849a8a87 0x7122a3c1ab0475) (w 0xf43c745498342 0x15be20b84108aa7 0x1c22bec0010d99 0x11b43ac457f81b6))) (q (q (w 0x1b2a2c9c17f0b23 0x4cc0b24595849a 0x150e0a6854282cb 0x1922cdc01501c5) (w 0xfd602b83f107ea 0xa2a2d3c0bf0455 0x12e209dc1eb0276 0xfb403245af826a)) (q (w 0x11021f6c05707de 0x34008800f0076 0x175212fc05704be 0x15c03243ef83c2) (w 0x10e02b804280cb 0x420b6c05702d9 0x15c006401180ae 0x3e02b800e801b))))))) (q (q (q (q (q (w 0x15e39f83bf0e6d 0x9e613d827900c9 0x15ac21284dd07a1 0x9ee2e587a10522) (w 0x103a212c4470f0d 0x11061df82c309c6 0x107a271c19f0071 0x16f20a5c4270296)) (q (w 0x1922d8c35b077e 0x11da2d9c2830502 0x7fa2dec3590c56 0x216c35e45bf83e2) (w 0xe0a2e0c6e70e52 0x7fa2e1c39b07ea 0xf429745c583ce 0x1edc07745cf84aa))) (q (q (w 0x17b612a803d08fe 0x64a2f7c7a110dd 0x32609080c900be 0x70a090c50f09a9) (w 0x644118450f83f6 0x15260c685488be3 0x17ce03285b30b4d 0xb2418183270569)) (q (w 0x184031828c864f 0x53405180e4851b 0x17ee18e85268bef 0x8a22ffc3590df1) (w 0x4bc08946038b66 0x3140c78064825f 0x437f460b8c06 0x184e01886dc8c1f)))) (q (q (q (w 0xa2a30dc4570e95 0xb5a145c06100c6 0x185a30fc2fb0656 0x185e02282d7002a) (w 0x412311c0010de9 0x189e05180e3025e 0x1c4a050c0a1025d 0x1124318412f8e9e)) (q (w 0xbd415882d28c57 0xeec050838285a7 0x18be22487428c5b 0x1b7a00ec01d0be9) (w 0xc638286c90062 0x17d638186130d8d 0x8aa309c4450e85 0x9a436746318b66))) (q (q (w 0x192e3cf88148c6b 0x196e37c84230da5 0xd52331c3590e5d 0x61c36f466787ca) (w 0x10840a3862c8cd7 0xa3c37941478776 0xbec20f466f8e0a 0x1a64080441f85fa)) (q (w 0x1a339c1050bbe 0x1b9a29dc23d0a76 0xa241134677851e 0xbd42ec8013088a) (w 0x192233dc45108aa 0x89e22282270352 0x8f4324467f85ea 0x19ec33f809f0d0f))))) (q (q (q (q (w 0x192233dc45508a2 0x100c20082950356 0x19fe00087008357 0x1fcc1dd85430d0d) (w 0x111433d867f0356 0xd5422a82f508a2 0x89a16ac2d500c2 0x115417a84510bbe)) (q (w 0xbd633f822785aa 0x4c04f823d0359 0x58403c8163018e 0x107c210830f095e) (w 0x6ac17d82fd028e 0x1922063c45108aa 0x199c1af80c70476 0x115417e822705ea))) (q (q (w 0x112c3a140c785aa 0x6ae19882d102c3 0x19220b0c1610089 0x89e22781ad90b6) (w 0x8f411d809f09c5 0xe0c380828f0dda 0x58411382fd0896 0x89e0c8822882c3)) (q (w 0x31e06381ab02c1 0x58637f828f0dd9 0x6ae12382530d39 0x31a16ac3d30e75) (w 0x27c01b40c78926 0x1f94094860c85eb 0x486090818a861f 0x1a12063c48f018d)))) (q (q (w 0xbec210418b8626 0x4c444242fb85fa 0x53c0a683ba8263 0x107e051803686bf) (w 0x138e38084230db5 0x1d2c39e86370e55 0x177e1cd84d68a87 0x1d1a31bc0df000d)) (q (w 0xdb216ac72905aa 0xce4316467b874e 0x1b3a1a8c35100ee 0x124c324467f8846) (w 0x1a3e24987428d17 0x1160638045088e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123157383282747),(2,15089733908562725355524),(3,113261375897751),(4,1711436583984922653),(5,1153058409375604937),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,25692699261632521009700889),(13,10403119255),(14,153941828894725),(18,136904298897601),(19,1153058409308496073),(20,3969995480534465426223052429172059877222170628),(21,188021991530521),(24,1135009372759720060),(26,1558296054712672282),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,22951903239),(33,11275534473),(34,8597169143228499771578),(38,22952730709),(39,22951829571),(40,66526158192662),(42,210470662604424519479910858758),(43,9150593986731289845845),(44,8560099994902725992584),(45,13020446866),(46,1153060605781254320),(50,13691617436),(52,222653118021638),(53,563003836001329225),(54,954862638013374616),(55,15385070979222629425188),(56,106663500832914),(57,113812473921682),(61,7859218298442515480729),(62,103912238424172),(67,14315164335341316472836),(68,94569275646117),(69,563009333559468102),(70,94569476980901),(75,136904298799297),(76,22951452691),(77,22952468571),(78,129660319644891343849947155),(80,102265185853589),(83,139101241360530),(85,202318528774192),(87,7139717694814353882759804888334340),(91,10182836931263069331474),(92,24697085969),(99,9150634519682860204218),(100,64079746917623837158973586),(101,954862087519248530),(105,1711436585126027349),(108,12654718649889257062408),(112,1711436584052023325),(113,86871620378770),(114,100066162565266),(117,68727597391925),(118,851282594758877330),(120,66527030820914),(132,180333329285137),(136,104584258657626723084419098),(140,7969813182946242404488),(141,59152836550375828698344973576712716292),(143,856682013273478709391755706374),(144,1541591888941272553707278082113540),(150,8191345281055142977682),(151,1116998272919437369),(152,140750441652379),(157,9298154414233064259749),(160,4464364296557258154004),(163,4564091872698069279833707603640506),(165,633893310309008307953239031960),(170,1711436584387567645),(172,22951927878),(173,1297089471455674396),(176,15436562614),(178,864779649745617045),(179,1008894837821505688),(180,1008911880453079196),(182,139103322218668),(183,100063678734341),(184,1008926177526521949),(185,140754200305877),(187,68725651447881),(190,1572988),(191,68726054158404),(193,1558295504352813082),(197,23624155153),(201,94569275629730),(202,117110136406169),(204,161630893957154),(205,161631833481250),(213,819738703185780789),(214,128658364121257),(215,1035923583082487970),(216,1035927981531652258),(218,209463475404880),(220,470965917511218938237023897426234808778756),(229,1333096279584350225),(230,29319439696369576591802372),(233,107597534220988089853354004),(234,208915598680141),(235,11363446580124630523949),(239,179227039694919),(252,167129056116776),(255,97318457409704),(270,37782916625420250870333460),(272,22951796803),(275,103366241132713),(279,195717969240100),(287,127005875314838),(288,100617059377302),(289,66527030706212),(301,13624737989),(303,1044962120968814750),(306,136904701452441),(307,1022563257273835732221212803076),(316,112163139592379),(317,113945870594557229861486596),(323,1585335794821455952),(324,99517010829460),(325,1135019818925662394),(326,1135019818724311220),(330,127007418859678),(338,193520556744781),(340,180333329522695),(342,229253677752355),(343,208915598319661),(348,23891640325),(349,1044962120633270430),(352,309507981662663747190615310340),(355,11953868503918762827842),(360,112163609419970),(361,128106930692293),(362,1135033564968681565),(363,116561924391109),(366,179225227747394),(371,126457663250626),(372,123159329751240),(378,106663500767381),(381,70428231027305395770663072),(391,544982289659494429),(393,23623114769),(395,12765561280206010277917),(396,881513047118640349058556903428),(397,245139633017752450774780133380),(403,8560212598639050645640),(404,1035869698690105372),(410,15034097867),(416,117279824591118332900540420),(418,1603350193397932105),(420,1513262256791060552),(424,4462672395830428003358662666551482),(425,123159329751244),(426,121510263562434),(427,123159329734856),(430,193520556646429),(431,990912328102043799),(433,954862637811957911),(438,136904298922177),(439,762599174861357561160967536676),(444,16980181064),(452,127558852403369),(453,116559507513384),(456,69287875487303055677959244275553189892),(458,11363640238757300838436),(471,12544348966810664149065),(476,1715922041670615114),(488,960756323050418865124969414660),(496,208915598368821),(500,148635282256887814),(502,121510733455532),(503,269893900405549592242462785540),(506,123709890928812),(507,1540410298459553858),(508,230905831235613),(510,544994935116832809),(514,15034212570),(515,954870333856481429),(521,563009333559525456),(523,1896066026362380313),(524,230905831325756),(527,106663500800151),(529,11274772533),(530,1139547610426187969),(534,15385147558010427162674),(541,1657384041869451309),(544,3579078224600491491401),(561,3959857193),(563,15532644931812305838116),(569,12544222869319834026004),(577,869298094726357149),(581,102762347536947974068674564),(601,14351864145614343290884),(602,13135613063733839470612),(603,14499438098204019703812),(604,117110606307481),(605,14647012050793696116740),(606,14794586003383372529668),(607,14794631044877875544068),(608,224852141277190),(609,14020507397294648033377),(610,107605761446326966176481300),(611,3481897),(612,414377898653687833),(613,4612172461069388365874),(614,227055728476210),(615,2535531482995616464509883178336260),(616,14315015698961427202052),(617,22971398551777553571512324),(618,14610163604140780027908),(619,990910679572979865),(620,14942204997467551956996),(621,231453774987314),(622,213857024999430),(623,22971214021279823817654276),(624,217705315696646),(625,128655344173224),(626,22971767486652429887389700),(627,106115422920868),(628,128656283017297),(629,140754200207513),(630,1724175665335251888982071854546948),(631,3252501),(633,15033401440),(634,193520556802065),(635,53332421550153),(636,187473242849312),(637,1657384041869320233),(638,3514649),(639,3547417),(640,1531274456545533971),(641,3219739),(642,75264229467180991491211424),(644,209463475404832),(645,14698578004),(647,7121231435306550722696),(648,3252519),(650,3449129),(651,1711436583582269469),(653,1657393387718156329),(654,3219755),(655,8560194570494699405465),(656,1121524414548353108),(658,479133691360027615064497722907722682253316),(659,1947341606001797778061369811271684),(660,3449141),(661,70125667485961969869537416),(662,22951903263),(663,4464364289959383040008),(664,3383607),(667,3383611),(668,1751954682080706564),(669,113261979967646),(670,3219773),(671,307032101584110996091390001156),(673,12544921005886487035972),(674,261238467214835718),(675,15503646895),(676,8560329681232299581576),(677,3383643),(678,3219781),(679,3252549),(681,12581008259530182959129),(682,3252551),(686,3449161),(687,3481929),(688,3514697),(690,3187019),(691,3219787),(693,208915598368813),(695,15533743830464765534233),(699,544986138151632969),(700,3449173),(702,1008908583193346100),(703,873787398823288983),(704,3383639),(706,68727597793340),(708,3416411),(709,4612231013359887515701),(710,229254751731762),(711,3219805),(712,563004385421598793),(713,563000536661041220),(714,6715425557287482589209),(716,84631559133578041212698632),(717,107212988154007),(722,3514721),(723,103366241001625),(724,486442641329111076),(725,544994935116857380),(726,3449189),(727,959366237238042777),(728,4464548965035050205204),(729,112163139592373),(732,186922681475101),(733,940872211592922793061147262980),(734,66526158307350),(735,97318323159207),(736,116553870131240),(737,1013427025690697876),(738,97318457376933),(739,63145469517478319017857425612845662212),(742,3088737),(743,4464440851153048338457),(746,188185324230183448801647394820),(747,136904701550793),(748,99517077930132),(750,27985420348),(751,1013430876733087897),(755,68727597703253),(756,68727597662268),(757,414377900465766420),(758,4464440851152175808532),(759,1878069771338784859),(760,846776247359185044),(761,918840439003775129),(762,1116994974250238072),(763,12215083159),(765,1947341606001797800579367948124164),(767,116560715472954),(769,112163139526820),(771,1711436585125978189),(773,7859231815839272689813),(774,544986138151632964),(775,1035951072081248424),(777,15705096358),(779,7822320315492702863515),(781,16913350765),(783,128107333427397),(785,1008911882130981032),(787,65288857168648207588319368),(789,75264229494189392565485730),(790,549711876443434445575661502622),(791,136904903041193),(792,112163139526804),(793,7969952806079697199254),(794,864790092890742843),(795,927842140230459543),(797,13423149193),(798,16980066486),(799,65289853509024612403929224),(801,122605748281490),(804,15704998070),(805,544986138151518264),(806,12886425782),(809,89464975092337560468619289),(811,819747501359702073),(813,954865387664900180),(815,117110941851805),(817,138552693194835),(819,1013431426891686082),(821,1135006070465699877),(823,138550948839548),(825,534854478986608844492051218568),(827,116560447045691),(829,136904298733721),(831,105565197238331),(833,136904701575337),(835,15704998038),(837,14698365110),(839,1884379),(861,1531292598890307604),(875,1711436583985127484),(938,544989436686303282),(940,563000536661114953),(941,215506292441094),(942,19948530537356279131717636),(943,2809977),(944,188022193176598),(946,14499483139698522718212),(947,2859297),(949,1711436585126076501),(950,3481957),(953,1769969080590188548),(954,1603335349118509092),(955,11363757331797856657444),(957,186923084324869),(958,12281241623),(959,11275305000),(960,1878069770600538172),(963,139104932921537),(964,1711436584387829820),(965,3088753),(966,3416405),(971,139104932790465),(972,15503507527),(973,215508238598150),(976,3416445),(977,3121529),(978,563016480049299512),(980,140754200354985),(981,990910679573176515),(982,22817710085),(983,1153060605781254304),(984,136903694819497),(985,3449209),(986,990910679573176521),(988,3416421),(989,13135613054937746448420),(990,3416373),(992,127558852468905),(993,22818750469),(994,3121493),(995,1499159),(998,29621818896386251586568212),(999,25502392412),(1000,2892117),(1001,3448953),(1002,193520556646432),(1003,869298093920952480),(1004,25502392380),(1005,3407993),(1006,3121273),(1007,3449175),(1009,2793593),(1010,544982289659494420),(1011,14228070405),(1012,544989436686442532),(1014,139101174407316),(1015,8302007716801951219848),(1017,14228742341),(1018,68727597793372),(1021,12544200348022960726041),(1026,14351940706808008589316),(1028,117111142907997),(1029,206716306530329),(1030,1657384043010400304),(1032,186923151433748),(1033,193520556802121),(1034,186923151433796),(1035,1531274456948449353),(1042,2891897),(1043,66526963793993),(1045,3121505),(1047,563016481123303480),(1048,7969952806079697199240),(1049,68727597662264),(1050,2892119),(1052,188022595706905),(1055,181424519471175),(1056,8389599324),(1057,3481969),(1062,16321605477540953080332294),(1064,12765556771658043416595),(1066,12282224793),(1068,14228095060),(1069,15503646889),(1070,881511234947454604767563907076),(1071,869297544567849120),(1072,14228611156),(1073,119860995194963),(1074,1153058408301666473),(1075,208919893876844),(1076,8301940162808614428822),(1077,68010268698602297154412704),(1079,1711436585126076507),(1080,15571148871),(1081,25502916733),(1082,7416352313939464470676),(1083,116560313409685),(1084,22951977030),(1086,1711436584051974173),(1087,1711436584387518493),(1089,563016481123041336),(1091,7969898756287098986644),(1092,7969898756287098986646),(1094,12765561280206010294331),(1095,1531274456545771597),(1096,819754099503210553),(1097,1531277205324841037),(1098,864790095776915513),(1101,22951976982),(1102,14698217512),(1105,16980328538),(1107,2072768),(1108,1531277205727518740),(1109,14630748250),(1110,12080611380),(1113,16980033590),(1114,188180185373013794954013704196),(1115,22952730706),(1120,14351949740946371952644),(1121,881506398395621404264207106084),(1124,1531273906789957709),(1126,1603340845535633449),(1129,16913227900),(1134,22951927830),(1135,1603340846676647972),(1136,228704928890953),(1139,1333096278779002897),(1140,8120868886),(1147,777516411858655131224070438938),(1154,193520556802079),(1160,2801671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5401285470c99 0xcac0a384010806 0x1a3c223825b05a2 0x31c02286670732) (w 0x38e1af80e2828f 0x2f426b82958d0e 0x1a2a333c3830926 0xdec11680890476)) (q (w 0xcc403184490cce 0x226223825b05a2 0x8f411d81a905e9 0xdee1c184930c92) (w 0xa740ff807502cd 0x12041d086230536 0xcc4044828d06f6 0x1124168806100c6))) (q (q (w 0x1140a3868f088e 0x1f92022c48f018e 0x1e342a14061814a 0x2263a484770b96) (w 0x12e2063c3d30e55 0x125c022414784ee 0xa3633586c8808b 0x1b9a1bdc6430479)) (q (w 0x14ec32446438496 0x1922228c49308a2 0x44228853b8a8e 0x114624984010806) (w 0x113e22781ad08a9 0x113c044c2cb0111 0x11415b849308a2 0xa52228c48f092e)))) (q (q (q (w 0x28430b83830736 0x199e1af8686852b 0x124c24b8015052a 0x4b417d82b30776) (w 0x113a14ac0150566 0xa540448493092e 0xadc2288493091e 0x13ac1bd4089808a)) (q (w 0x1b6c46686c4852b 0x5c315874285f7 0x31c39e437b8562 0x1bac1e986e6818f) (w 0x10042018010889f 0x114611586228807 0x120407184d709c5 0x114c3158295047a))) (q (q (w 0x5c00a82cb0c5e 0x150a071c2b10566 0x98c24e85e10af2 0x138c03181930452) (w 0xadc3a5861b05ae 0x111c0d7823a852b 0x6be00b837b052a 0x38e20180e30c5e)) (q (w 0xa56317853b08a5 0xbf4223836d0e1d 0x1d420480e3052a 0x124c04480e300f2) (w 0x1082071c497008a 0x114214ac39906a2 0x3b431684810262 0x44e1dd81130142))))) (q (q (q (q (w 0x1d41af823d0c55 0x8aa089c4530226 0x44a076c0a101da 0xb2c16682950c5e) (w 0x125c00a812d0562 0x1412089c2b3002e 0x185a096c12d0c3e 0x1d40d741318cce)) (q (w 0x1134223860f01da 0x125c089812d0262 0x124c24780e30776 0x11400a82b30112) (w 0x1d2c3fa8748808b 0x111c16b40898c36 0x1c9c1a3871681c7 0xef4249808881db))) (q (q (w 0x138a044c48f008a 0x5c24984970bb2 0x112407182d106fa 0xcc43478089088e) (w 0x92c3704045808a 0xf942ef40898d6e 0x94412a869a81c7 0x1b4c12386e68227)) (q (w 0x1b4412386e4825b 0x6be06e80368263 0xa561ee83db09a1 0xb1a158c2550d59) (w 0x118421842b38aa2 0x16e424f42c5858a 0x79404642c787ba 0xb5e09f8414811b)))) (q (q (q (w 0x10c217ec2710a2d 0xf740704351864a 0x15ac0aa84e481c3 0xdee109837486bf) (w 0xd161a2846d075d 0x4221d7c2130fc9 0x1632084c67d0586 0x100e3dc87bd1186)) (q (w 0x180a228c3590dcd 0x135a282c0650322 0x4d411544d7873e 0x67428741338266) (w 0x6761a4843a826b 0x70a113c22700c9 0x1520e1c1eb03d2 0x18d424e4055815a))) (q (q (w 0x10ee063874a83d3 0x1f3a287c1fd0531 0x19c42ea451785aa 0xd4619083508a77) (w 0x1b7202ac0b500a9 0x19dc37c4245848a 0xe60ba80388a87 0x8a4052817b0f99)) (q (w 0x19ca2a8c2c30456 0xdfa2dcc0c30742 0x1142efc3e50732 0x185e43b80fc8c1f) (w 0x1aa026c04d02c1 0x1f7c026406b8b22 0x1d1c39485170bc2 0x661278018809b)))))) (q (q (q (q (q (w 0x1212005c4ab0015 0xd9440245178956 0x876101821c86cb 0x189a2c8c3bf081d) (w 0x181429d461f829a 0x188e15c885c8a77 0x46a220c3590881 0x1eb4014411b8572)) (q (w 0xe4600f83908053 0x120a189c3130b8d 0xa0c2d3427f84fe 0xf462b583d08507) (w 0xdca1c8c35b0721 0x20ac4094483816a 0x136247804c8b4f 0x7240e281f10361))) (q (q (w 0xf540ab84108393 0x7c611082dc82af 0x1daa110c3590bd5 0xb5422b88110f8a) (w 0xb56394873b0e8e 0xd4a026c4970099 0xf5618383050656 0x137a2e3c1a3038d)) (q (w 0x17ae31086550d1a 0x10f2313c3350569 0x237c38f433b8676 0x18b625387a88c57) (w 0x136a172c2e50569 0x84e2d684370426 0x137a21bc3a30911 0xcf421e462f87ba)))) (q (q (q (w 0x199e228838c8c6b 0x1c7a064c0c90bb1 0x57414c466b82ee 0x1b7c1fe86c88ce7) (w 0xad617082b48d0f 0x6ae0d585950d35 0x19922cac4570d91 0xfa20e5c6690396)) (q (w 0xfc208813d01d2 0x16941fc881111ba 0x174c3d9878d0b02 0xf4c1ac85cb0b92) (w 0x3a6104842c807f 0x1d82104c2c30fc9 0x73a345c033005e 0xa541e841cf83ca))) (q (q (w 0x210439741e58ad6 0x11e42ee85ca852b 0x177622e860687a3 0x181e35c82550d41) (w 0x1a4e381821d0db9 0x3141d085af0209 0xc9e17083268b5f 0x1a5e06d815d10e9)) (q (w 0x1a66173801501c9 0x3940c6819f0389 0x1a6234ec037033f 0x1a660d8807900ea) (w 0xcac2d985f100c9 0x221c183830502be 0xefc39c45f18082 0x23a43a2474f82e2))))) (q (q (q (q (w 0xea41cf87518e52 0x5c424f4753819a 0x1d5c44d87388eaf 0x172c2e487a10b02) (w 0x210444d87368ec3 0x5c43ab85e10fbe 0x1d5c23b874c8eaf 0x18d41dd47578ec2)) (q (w 0x3340fd8757000e 0x18d4256829e8c6b 0x8ac3f9844b04c6 0xdc34b80a30fda) (w 0xe941d482c90662 0x1042a480f9073e 0xde07b87530896 0xb8c051c34b0605))) (q (q (w 0x18d60df8442853f 0x36c038829905c2 0x3e411887d7000e 0x1d4c22580410a92) (w 0xc9c038475781ee 0x7ec0e3476181b6 0xdc14f4763834a 0xde3a9844b0082)) (q (w 0x16cc3f684ad0541 0xa8431a82308543 0x1c17180370b66 0x3dc07c83a50752) (w 0x1043a9844b0ec6 0x1d5c3b085b2806f 0x112c2a4803700ee 0x19201bc0410ea6)))) (q (q (q (w 0xcac07bc5b30a1e 0xb8405f8307060a 0x36c0ae8071110e 0x112c0208549006e) (w 0x2ec3e080e481b7 0x36c00382e30be2 0xdc020844b0ec6 0xbd416480f681b7)) (q (w 0x3940fd85c681ef 0x3dc18282df000e 0x2fc07a819f05ea 0x39601b80410176) (w 0x71c0c681a30d31 0x36c02081fb0a3e 0x1d4207ac0370be2 0x7240c88065059e))) (q (q (w 0x1a74184801301ba 0x3d400382df066e 0x221c2f8815f0f62 0xdc066804101ca) (w 0x124431e400781b6 0x3343d8875081cb 0xdc0ae80db00f6 0xa141144007800e)) (q (w 0x210207ac18d00f7 0x1cfc3a080f782e2 0x226c41a859081f3 0xd643a78372833f) (w 0xa640e082288393 0x16f43a242a1850a 0xcc431842f58e52 0xcae061838509ae))))))) (q (q (q (q (q (q (w 0x3343a84037806e 0xdc06d8007089a 0xde0af8886800f 0x189c18040db817e) (w 0xa143f782270592 0x2ec06d80f5014e 0x89e02080070202 0xb7c008824101c9)) (q (w 0x2ec07a80a702ba 0x1c44480410202 0x4d40074227844e 0x5c43974135831a) (w 0x1e342d281c90822 0x722120c5cb0ba6 0x726396805709f2 0x3e40e4824108ed))) (q (q (w 0x30c05287ef0393 0x22240a980410202 0x9063d88227000e 0xcde0c881fd0a3d) (w 0xb8c183834b00ca 0x36e06d80410896 0x1fbc08080c30099 0x90406d80070082)) (q (w 0xb8405282d481b7 0x36c0ae81350076 0x2ec3f780c3044e 0x1c44480410202) (w 0xf5422681c88077 0x1d8c008852a826b 0x10408080c30896 0x36c003888902ba)))) (q (q (q (w 0x13409a41c98076 0x89c06d803b0392 0x222405280c302a6 0x1c02081010fde) (w 0x2fc0af88748077 0x6fc339404d800e 0xe7c1d282d4817f 0xb7c05140db8076)) (q (w 0x21ba051c2c90022 0x1d3422b80570a12 0x15e07c872d0e6e 0x104209ac1710821) (w 0x4d43978739077e 0x15c23b85d30b4a 0x21d40a9868f01f2 0xec1d483a5073e))) (q (q (w 0x15e06d80a5000e 0xe43eb80bf0145 0xa1401d80bb01f6 0x19402081c700ae) (w 0x1fb4026851f0322 0x45c0a8403980ae 0x28c2478491080a 0x2ec07d80f5014e)) (q (w 0x7f40fd80650fda 0xe9400380410072 0x1e02b804d0076 0x1c3f680fb0541) (w 0xcda003c03b00ae 0xc9a01cc0070896 0x19402080070896 0x97a01dc04d0072))))) (q (q (q (q (w 0xa7c01d805780e2 0x10422585490ec6 0x13401c8065000e 0xb2403980568077) (w 0x15243b1803b0896 0x19400380410896 0xaea01cc04d0072 0x1d8c01c80bb0d2e)) (q (w 0x1e00380410896 0xe34426800305b9 0x13042ab835911ba 0xee1b088b68073) (w 0x1ce43a083bf0e5d 0x1164043404d82e2 0xf0c2d3886e80af 0x1c541e4870880e3))) (q (q (w 0x21e1ac886280e7 0xdd4051c2c30e45 0x113c37940a78d76 0x176404f80c8817f) (w 0x3260d4823a813f 0x119c20c40db8326 0x25604a842c81eb 0x2dc10885390b19)) (q (w 0x134425f84f1012a 0xdc40f081270646 0x1e341ad86d70936 0xe8c43240958f42) (w 0x1342c940f98956 0x45e39282c30e72 0x27a09ac4950df5 0x54611d823d0352)))) (q (q (q (w 0x16a0afc3f110d5 0x360078011001a 0xe32007c3e90821 0x461b0811f107e) (w 0x86c09381e10a7d 0x115c4374171843e 0x7f63e888168393 0x23da108c2c30d45)) (q (w 0xfb426b421b821a 0x1c4424a864c844f 0x316062814a8483 0x14120a5c1e303fd) (w 0xa3c37e425f8cbe 0x70414d429f8dd6 0x6fc21f41c1850a 0x128411481c10536))) (q (q (w 0x124432441bf850a 0xa860f681928383 0x59a164c1490841 0x1f1435d41338266) (w 0x3b4143416781a6 0x1d0a076c7270e4a 0x10ac0cc42d5892a 0x12241d184b08333)) (q (w 0xee424d42dd890a 0xcf40a7800c85bf 0xcde0a88542864f 0xcf614284a90945) (w 0x109a108c2110d49 0x226a1a5c163074a 0x8ea1dcc5e10fbe 0x37408a43e98b7e)))))) (q (q (q (q (q (w 0x98424b8855047a 0xa641f4805f03c6 0x1adc24a86c481bb 0x1f520f1c6b30846) (w 0x4ca1f4c4770b9a 0xfb611e87af0292 0x101635f835b0d79 0x1066399835b0e51)) (q (w 0x1c8c36f80190d91 0x6b200cc6b10e5e 0x1c420d6c68f092e 0xe84341442d8a2e) (w 0x12861d08488889f 0x12c610081870b51 0x167c1fc8293001d 0x16e2278c78d0af2))) (q (q (w 0xda421844f98c76 0x10821b4c46d0936 0x2222210c163074a 0xe2415d4505819a) (w 0xe261e987fa8577 0x1a8435c82490dc5 0xb9e00b82e68493 0xd6c1e382bf0c19)) (q (w 0x4e0098114857f 0x32a08ac0150229 0x23c02d4015802a 0x2ee05d805a811f) (w 0x122a02dc0bd00b5 0xd1c3a040bd8f5a 0x11b423884028197 0x1e3404a86ba8807)))) (q (q (q (w 0x192c191849a812b 0x11ec2e587a107b6 0x116c0c288de8647 0x60420182ac8917) (w 0x147e1d487968807 0x9a295c4930df5 0x1c02013c6f50956 0x14fe1e4852b8a56)) (q (w 0x1c142a4c48d0e01 0x14aa29fc53f0aaf 0x164e2ab86fd0786 0x14fe29f86f902e6) (w 0x164c29f84ab0de9 0x5a4252828a8a7f 0x20c406f8065052e 0x18ec08081eb0b5e))) (q (q (w 0x13ac06181950972 0x5a62eb844f0742 0x14fc38281b50f9d 0x6d637b86fd068e) (w 0xa5e227826509f1 0x1bfc01285d70369 0x1bd20dac6f50a92 0x14fc3ac44a58f0e)) (q (w 0x6d437c86f70bfe 0x111c25245498aae 0x1bf2252c6ff0a92 0x99434f86f90ade) (w 0x16942f086ff0a92 0x14fc22b849b0bca 0x9c0da84a50e0a 0x2102013c6ff0a92))))) (q (q (q (q (w 0x10bc1b741b58792 0x11dc3d182fc86df 0x15c0c4843885fb 0xc08844a589a2) (w 0x16241b080110132 0x462e485810b96 0x26620f814d0229 0x26604c814d0025)) (q (w 0x7cc0bc81cf09cd 0x8f411d809904c2 0x9a04cc27704fe 0xf2404a41118002) (w 0x53609280f2812b 0x1e920bcc3cf10f9 0xac31741cf87b2 0xd640bb83db0916))) (q (q (w 0xe8c369869b0da2 0x17f41b68025074e 0x1f7c33f86690c72 0x108c35985e10b5a) (w 0x2a429c402b804e 0x16b42bc843106ea 0x9b426786d283e7 0x7a424e87cf004a)) (q (w 0x19a4000802b0ad6 0x115c21185fd0c72 0x1d2a015c0270062 0x1df42e741e9892a) (w 0x112c3e043a38bda 0x143c0d181c2883f 0x1e840e441a3801a 0x70e1a382870b3e)))) (q (q (q (w 0x1492267c4470e85 0xf24335435d86ba 0x1cf41b683990e56 0x1d2c39a871f00e2) (w 0xdb630d84cf0e22 0x169440681f7015d 0x143e2f185e51086 0x149620a81530539)) (q (w 0x210c40681f50535 0x127413185250b46 0xe8435687110a1e 0xef4063837f0902) (w 0x186c20684e90826 0x1a343108655008a 0x112436284cf0e3e 0x1161b687430e96))) (q (q (w 0x16b40f9848b09a1 0xf6c1ee85bb0bc2 0x5de161817706b2 0x1b1434686210caa) (w 0x7ce24b80270e3e 0x7cc356867b0e21 0x11439e860f0e56 0x186c26784490e96)) (q (w 0x1102022c74306da 0x138a0f9c73d09d2 0x83424887430892 0x19ec0f9436d808a) (w 0x1c7c022848f0e6a 0x7ce3888743088e 0x6dc388817b00f5 0x11a416c8613032e)))))))) (q (q (q (q (q (q (q (w 0x144c2ad82f305de 0x1ab401e82c3008a 0x1b14223871f03e6 0x13520dbc7430892) (w 0x12ec1b880b1078e 0xdd4214842b0152 0x1ee43c6858d0916 0x1c7c35682c3036e)) (q (w 0x188434687350d8a 0xdb436d81f30caa 0x111c2248045091e 0x1c42054c72b0e86) (w 0x111c38f8551050a 0xdb436d846f0e86 0x2a639580a9008a 0x11424783610e69))) (q (q (w 0x12441f684e28163 0x13ac22481c1004a 0x2a40228711094e 0x1e1c054c7430162) (w 0x21c417840b18e22 0x13a438f80a90e86 0x70621d806a836f 0x7ce0fb845f1019)) (q (w 0x16dc0f985a3015d 0xf40db855f0aba 0x1a3431086550e3e 0x2be35680b10e96) (w 0x119420b85e10ed5 0x1daa0dbc40f0822 0x6dc2cf87a10c36 0x1d2c1ce872b0876)))) (q (q (q (w 0x2a4244840d0162 0xbce0d68734836f 0x1bbc2d087df1072 0x6dc05786c510b6) (w 0xbca1b6c6ad0e86 0x2bc362836d050e 0x2c43a581b709d2 0x10b439e40af8d5a)) (q (w 0x1cf2057c0a9015e 0xea41d3871f0382 0xd9c05780b10e96 0x1caa058c0a90912) (w 0x2a405780b10942 0x176253805c8153 0x2be06880cf0eb9 0x1e603c80750815))) (q (q (w 0x1caa058c06d013d 0xcda067c7350792 0x29402684950442 0xb6403685d90926) (w 0xea43c3843d087e 0x5820dbc0a90912 0x2c411e4161892a 0xea40db81610476)) (q (w 0x1712058c0a90912 0x1ebc114813300ea 0x129c28f805d050a 0xddc049877280bb) (w 0xaf4185407582fe 0x1d6c2b38075062a 0x126c2f085790286 0x176c2a583b508ae))))) (q (q (q (q (w 0x194403ac49b05be 0x1064399861d0d12 0x1343a3868f08ae 0x111c347805d0e52) (w 0x1c3c02ec0970162 0x17422382dc812f 0x118c37d4097812e 0x3ca058c6bf0daa)) (q (w 0x8f2091c123024e 0x13320b0c5470c6e 0x11aa0bfc42b0416 0x18ca0dbc4770f16) (w 0x115c0db41c1873e 0xb763d083e0850f 0xb7e03283f50f69 0x1a52179c8790e71))) (q (q (w 0x124c3404337891a 0xe861ba835b06db 0x19d414282870d29 0x5ec1148083010a) (w 0x174426381cb11ce 0xe82143c1b308f2 0x1984061867d0586 0x158c3c684ff01e6)) (q (w 0x29403f80810ab6 0xbc63cc82f08103 0x19e403f80850102 0x239c223817b045a) (w 0xbc2040c2870d22 0x21404085190ac2 0x1a44223867900fe 0x2ac34a4081850e)))) (q (q (q (w 0x6ec28a85b7091a 0x1fc0428081032e 0x1254338407f8106 0x16dc05c83368103) (w 0x6cc03f81cb0a2a 0x19e41cc810880ff 0x121c25586748173 0x11ac2db855d0172)) (q (w 0x20c042844708ae 0x19f41e4836c8173 0x127424d82630972 0x178c421846a8213) (w 0x115c04180850212 0x95412886610cd2 0x1a5403f80b90d22 0x13d41e1836c80ff))) (q (q (w 0x1a1423b85d30b4a 0x7241b640b98d2a 0x115c40685b50f42 0x2e434884470cf2) (w 0x20c34a807f0d0a 0x210c055407f891a 0x21428b818b0b46 0x58c41840838106)) (q (w 0xb6443c836c810b 0x11dc2e48581087a 0x1fc33a80830d22 0x19c2f5848d0d2a) (w 0x1fe024804b008e 0xca2041c2cb06fd 0x124023804b00fe 0x6442e1407f80ce)))))) (q (q (q (q (q (w 0x202055c0c3032a 0x216c336868d051e 0x12c194807f0cca 0x11e0338049008e) (w 0x2222024c3db111d 0x1bea025c15d0afe 0x19e37c87050dae 0x1ee43c687bd0051)) (q (w 0xe341108583078e 0x27c11e4029808e 0x35411b826680ff 0x206023858111ba) (w 0xbbc2ac85810d15 0x191c01680330586 0x157c17582a8805b 0xcc01783930b0e))) (q (q (w 0x193c0128640805f 0x103a016c02d005e 0x19741e9808b08ca 0xcc320859d094e) (w 0x111c24285d70c8e 0x193c328802d0c8a 0x191422386410016 0x2442005c651005a)) (q (w 0x2442005c00b0b02 0x2e00586590ebe 0x160a016c39b0109 0xb3c1c2402f8f02) (w 0x2161cf832a8067 0x172c3d085950939 0xa14364826308ee 0x1014239409f800e)))) (q (q (q (w 0xcf205cc6bd0d7e 0xdcc36086c9077a 0x1afc35e80b90d76 0x22743f18109880a) (w 0x27c04282290542 0x27c11580a5000e 0x17e404a86be8317 0x646023800b0d7a)) (q (w 0x1d6c2b9819d0ec9 0x210c2c0852d0982 0x11dc24e85d10b92 0xf6c1e9838b0b2a) (w 0x1af42fc82eb07ba 0x2c02387a10932 0xe2c07486b6832f 0x39c0c88197092e))) (q (q (w 0x3a600386bd0d6a 0x1f6a0c8c2351135 0xd2a074c08501d2 0xcbc19986c10952) (w 0x123c00381090172 0x19423b85cb0f1a 0x8a414180a5031e 0x62c07486c90fda)) (q (w 0x27e0038085013e 0x2e60b184a90f5d 0x30c25c82810b85 0x1604296803881d3) (w 0x1b9c22884770b92 0x1d2084c0470016 0x2c1e4835b08ae 0x3a40844075808e))))) (q (q (q (q (w 0x27c12580e705d6 0x39c17581088317 0x1ba4017889a8213 0x1bac0e08227019a) (w 0x1bcc14082630316 0xbe04f824b050a 0x62c13180bf0bd1 0x27c12582850de6)) (q (w 0xef42848788831f 0xbc1c086e902a6 0x63c06182cf044e 0x16cc14282810de6) (w 0x92c0c586eb04c6 0x2943f6402f813e 0x1e3404a83730de6 0x180407384770b96))) (q (q (w 0xd6c0c586eb077e 0x2c04f824b0dce 0xdca0cbc4b9008e 0x2fc11580a508a2) (w 0x123c125878d0dce 0x65c37484770b96 0x92c0c5802f0972 0x123c379402f813e)) (q (w 0x65c3748477007e 0xbc1cf86e7031e 0x27c125818b0dd6 0x16c405c86ea805f) (w 0x1fb425c80a50dce 0xa14017848f0dd2 0x1b9c01f847a813f 0x1bcc01784b90dd6)))) (q (q (q (w 0xbc3d28263013e 0x2fa01fc09f0de6 0x27c01f83bd09ae 0x2fe28d8764807f) (w 0x42601f80e30211 0x1ba41e480e90dcd 0xfc04f86f30212 0x180419184e4807f)) (q (w 0x172c3d0849b03c2 0x1e9413686e708f2 0x1512084c0470016 0x12e422881090a5a) (w 0x160401f87a504c6 0x27c37984790b92 0xfe023800b005e 0x15cc1a482c7017d))) (q (q (w 0x1be419184c10eb6 0xa3c38286050d6e 0x210c2e587a10f1a 0x2c02384790ba2) (w 0x1c17584970526 0x38c206803f005e 0x226c37d409f891e 0x1c1205fc581051e)) (q (w 0x150c14786fb0d76 0x2fc06680ff014a 0x2fe2e485cb0f1a 0x1cbc4198495019d) (w 0x1eb41498080819f 0x1e3404380cf0016 0x2fc23c85c90b96 0xfc01780cf88f2))))))) (q (q (q (q (q (q (w 0x16cc25c809f02c6 0xfc406740e3874a 0xe940b1803f005e 0x33e05c80e3013e) (w 0x3a423c885f017d 0x33c210807903fe 0x2e40718063069e 0x1c0b183a5013e)) (q (w 0x17ca03cc03f005e 0xce1cf80c30066 0xa6c131827700cd 0x19e23a84ad051e) (w 0x1304152856d0021 0xa7c37d86f90526 0x11c2e985a5051e 0x1244008c4790016))) (q (q (w 0x11e42e587a100ce 0x12541da873480cf 0x9842488107009a 0x9dc0ff858903de) (w 0x11e400880670b96 0xbc0038033010e 0x139a019c079007e 0x12e4008806703ce)) (q (w 0xfc01780330502 0xfe4007401180f2 0x123c008400f8016 0x1cbc149800e8067) (w 0x1eb404040678e4e 0xa4c2e5878d06b2 0x19c005847b0b92 0x11ec2e985a50f66)))) (q (q (q (w 0x39c01984930876 0x4403c803f005e 0x89c14084b8805f 0x52a008c011005e) (w 0x112c15d402f83de 0xfe02384d08067 0x1352033c0470ec9 0x11c26c4079808e)) (q (w 0x2e602384be813f 0x1a6005804700d1 0x2fe023800b09b9 0x33e005804709c1) (w 0x38e00580470eb5 0x12ea074c00b0965 0x2c25b41078016 0x52e00584bc8213))) (q (q (w 0xc4a002c00b0009 0x2c0e6418b8016 0x2c02384de831f 0x6760238526832f) (w 0x6ee023800b09c9 0x70600580470f35 0x23020e5c00b0ee5 0x11c0dc41cd8016)) (q (w 0x11c1a041b98016 0x7fe02382c083df 0x47e0058047023d 0x9ea110c04707dd) (w 0x14e2113c0470016 0x11c2ea42358016 0x11c0058054846f 0x11c005835e80ab))))) (q (q (q (q (w 0x9ee02384d284cf 0x792141c00b06c9 0x11c09041e5808e 0x5c602381708243) (w 0xa1e005804709d9 0xe600580470071 0xa7e00580470721 0x13c202bc04700ad)) (q (w 0x11c2a242a58016 0x11c1ae42a98016 0x11c28742bb8016 0x2c0bb42c18016) (w 0x11c2524177808e 0x2c02380ae858f 0x2c0238094815f 0xbbe02385fa812b))) (q (q (w 0xbc600580470635 0xa2023c0471169 0x2c04040298016 0x20606c889a8017) (w 0x141a06cc0e9007d 0x168400740e98296 0x1b1c12286f0801f 0x91c377414b9122)) (q (w 0x672122c7490db6 0x2a43a443138256 0x128c1fd825e8637 0xe0a194c285037e) (w 0x1554067432b80b6 0xcce25383ec865f 0x5940a4c1490479 0x536094814c82cb)))) (q (q (q (w 0x1c2a035c06b0e31 0x9a0b9c1730956 0xcde0548495051e 0x216c39943418dd2) (w 0x127a1a0c3410697 0x1dac1c4818b0442 0x55c4518739009a 0x1e343d085a11126)) (q (w 0x185446e85830fbe 0x1a9c2068367010e 0x55e39982650f8e 0x228c1b3840d022d) (w 0x1aa08bc1570e32 0x10340268341012e 0x2f2035c73906ce 0x22c25884c9054a))) (q (q (w 0x21c03584570daa 0xd0435f8739009a 0x45c3748367081a 0x5a427c406b9146) (w 0x7bc14880be8117 0x9c04586a70582 0x1ac39286bf0c2a 0x228c39c873308ae)) (q (w 0x1cd424a87190682 0x1ccc03587250bae 0x2f624a873480d7 0x1ae1a0806b0162) (w 0x1afc30a81771155 0x1c6405e80270682 0x17438541178e4a 0xd0405881170682)))))) (q (q (q (q (q (w 0x19ec385405d817a 0x1ac398805d0d4e 0x2c622b88aa80bb 0x1cc4058817300b9) (w 0x79c0e3405d80d6 0x37c444406b838a 0x2f612881408163 0x81c21a80050565)) (q (w 0xda002c46f040a 0x2d406c40378182 0x154c1ba40b5815a 0x1d04026881281b3) (w 0x45e24a803081bf 0x50623a84950635 0x30c2ec82890475 0x5ce0a3808a82af))) (q (q (w 0x5cc01584950089 0x1c542508747088e 0x1142278746808b 0x5ce24a866e808b) (w 0x116c27d41778466 0x1f7c42185a10576 0x1c8c065803b0b0e 0x1740bb86f30bae)) (q (w 0x11435887410c52 0x124c3a384750636 0x19ba022c4750636 0x114364885b0282) (w 0x9438a40458e8e 0x7f406f4045808a 0x6b2065c72f009a 0x7a433740df8926)))) (q (q (q (w 0x6b633d871482ef 0x8f20e2c85b0e8d 0x71e0bb804506c6 0x41c0dc85690631) (w 0x10ac047854b0eda 0x101c2ba857b05b6 0x9c1ba80d90aa2 0x29411281d100be)) (q (w 0x3242ec8193092a 0x1741ad80a30c52 0x11439786b111a6 0x1d1c42d86c90e46) (w 0x71c0bd81770e96 0x17c0e2801880bf 0x234c02e835b02ee 0x32a00cc0450e5e))) (q (q (w 0x234c02e8019035a 0x99400cc0450e46 0x111c21e405f8e8e 0x198c127802905b2) (w 0x1ac405986c900ba 0x25c36f872f00be 0xa63a380450032 0x20541b982bd053d)) (q (w 0xbca02fc5830f1a 0x1343a3805f10e2 0x1c54014844d01f2 0x198c00c872f00ba) (w 0x25c0154029808a 0xa400c849701be 0x12340544019808a 0x6ea015c0190053))))) (q (q (q (q (w 0x474087404584da 0x54c07f404d8126 0x8c00f8376811f 0x1f3c2f0857900ea) (w 0x32e341870e8167 0x1c4206cc49300b9 0x124c05440df8926 0x21c1e480b281f3)) (q (w 0x2ce1b380f900ba 0xabc01f40ff8e12 0x174c2d28904821f 0x1a60348522823b) (w 0x5de0cd851100f1 0x66e0b1827701b9 0x88200dc01b04c1 0x126c24f818b063e))) (q (q (w 0x16842f083f9081e 0x6b6059802a8317 0x1c406c41b98dce 0x9437584570dde) (w 0x22cc37940718dc6 0x175c372807101b3 0x7161d6879680e3 0x1c637680710371)) (q (w 0x3e3d9811d001d 0xb2208ec11d0551 0xc8c0cb41b9829e 0xdd418780b6832f) (w 0x14606b8050816f 0x29410c82310da9 0x5ec24e84b504c6 0x115c3dc87a10f1a)))) (q (q (q (w 0x57c035806481af 0x58c020844b006e 0xd2c35f40378736 0x1cdc12386e904a2) (w 0x574058415f80ba 0x57e0af86d48163 0x71e126834b0dd1 0x12e20f7c05d0e6e)) (q (w 0x1a9a0fec15f10e6 0x172c3d081fd03de 0x7be02e873708ee 0x1740f780f70e6d) (w 0x1c2c00386a681ef 0x7be02e8737049a 0x1e841fc856b0375 0xc4423b85cb0f66))) (q (q (w 0x51c25c86fb0b66 0x1c2c35387310c2a 0x1c920ddc05d0e6e 0x1afc12a81bb0bce) (w 0x17439b873101ee 0x66c37440f782be 0x95412586a70e16 0x7f602e87370d7e)) (q (w 0x8160af80f70696 0x115c06b87b911bd 0x7bc38c84770b96 0x17439b82050dd2) (w 0x35e0af80f703fa 0x2fa0e3c1c70d4d 0x115c0f283690a5a 0x17243dc87a10b02))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc30a84770b96 0x35e06b86fb00ba 0xcaa0f2c0bf03c9 0xe6c0e341ef8f56) (w 0x35c392805d0e6e 0x1f411441c781ee 0x71c1f881ef031a 0x35c392870b04be)) (q (w 0x115c02e873701ee 0x55c374407d82be 0x1afc12a824b0d4e 0x57c06b872500fa) (w 0x18ea03ec05d0e6e 0xe6c4188381059e 0xfd42d981630186 0x5340ce40d78502))) (q (q (w 0x194c24e87a503b6 0x174c3d084c709fa 0x202c01e85cb0ba2 0x5ec1c183970e32) (w 0x17439b8615045a 0xfd4206836700fa 0x56a07bc6a70622 0x1e9409283df0ece)) (q (w 0x13f407980ef01a2 0x1c64405803d0ba6 0x1f402e8737072e 0x672068c40d06ce) (w 0x3cc2b587a5024a 0x172c2e987a109fa 0x1cdc30a880b007a 0x10341b3807d00ba)))) (q (q (q (w 0xdfc16787190622 0x1a9c07b80a501a2 0xfd418886fb01ae 0x98c14085b304ee) (w 0x1ed438c40d78d7e 0x1a9c02e87370746 0x143207bc3f102f6 0x76409e815b0172)) (q (w 0x194c077812301e6 0x17442e984c709fa 0x34438c803d1016 0x185418880f7072e) (w 0x103403e805d0e6e 0x1662068c17b0d4e 0x174c01e85cf09fa 0x1f41cb847f0e32))) (q (q (w 0x1cda077c05d0e6e 0x20ca079c05d0746 0x1c64165837f077a 0x182c02d80ef01e6) (w 0x1a9c052817b01a2 0x35c25c822b0452 0x1afc03e805d0e6e 0xa640a4813281a3)) (q (w 0x3be0c981e701af 0x3de11280d101ce 0x3de07b81750475 0x16cc24f82cf1011) (w 0x1e8407b822b04c6 0x1cdc03e847b0b96 0x21cc11440f780ba 0x11ec2e587a101ee))))) (q (q (q (q (w 0x3de02e873700fa 0x180c37d831104cd 0x172c3d0861509ce 0x17439b807d08f6) (w 0x13f409181ce8267 0x5da091c47b0ba6 0x5ac22b888303b2 0x1cdc03e86150326)) (q (w 0x8cc188806300ba 0x11ec2e884c70ca6 0x4cc0bd852f0246 0x1afc07b8719007a) (w 0x1cdc03e80d10e62 0x294079412380ba 0x5ec09185b30456 0x1afc07b87190266))) (q (q (w 0x3440dd80d10e62 0x26624a809881a3 0x3ce02e84790e6d 0x1c942e587a103c9) (w 0xa4442d80d108f2 0x17439b807d0c2a 0x1bea02ec8ab0e66 0x3ca02ec05d0132)) (q (w 0xb7409a407d80fa 0x1f639c807d0b96 0x4d2041c0830655 0x2440844099851e) (w 0x17404c86e88123 0x11c20a405d8e6a 0x228c03e4047831e 0x1c2c39a805d0daa)))) (q (q (q (w 0x11b421787e480bb 0x266013870280fb 0x34600c80b30e51 0x172079c49700b9) (w 0x175c38740f78926 0x177c12d83ba8247 0xf34022413387ca 0x1163e7849d0ad6)) (q (w 0x17444d85830f42 0x187c2cd814f0266 0x16c0b2823d019a 0x22c12480c90bb2) (w 0xac30484570cfe 0x114c31d8141004e 0x4ce09183990912 0x20206fc0df00b9))) (q (q (w 0x176411e80a5019a 0x37c14780710192 0x19fc04586a1007a 0x4cc38386b90e1e) (w 0xf60918141004e 0x1c2401e83990195 0x44201ec02b0166 0xf438640818282)) (q (w 0x22e247805c807b 0x1c1a065c169052d 0x175c24680190386 0x3e4388805d007a) (w 0x123c07f80188247 0x13dc38440ff8246 0x174091803d0e0e 0x21c41c6413381fe)))))) (q (q (q (q (q (w 0xf41df844700be 0x3fc02e8123010e 0x1c3c09187090266 0x17e19b8070807b) (w 0x17bc02e84930e3d 0x8f404d805c80e3 0x160c38f8493010f 0x6402f845700e2)) (q (w 0x72c265407186f2 0xed40e0810d04ba 0x115c0e485db0a96 0x9c1b083c30c3a) (w 0x1a3a04dc0190282 0x26c02e40ff8bae 0xe742eb879701fe 0x1cea038c03d00e2))) (q (q (w 0xe7401e84870956 0x9438d409b8bae 0x1c601e80710136 0x504013885b0001) (w 0x25a04dc447086e 0xf4212809b10b6 0x25c01480d0812f 0x8aa04bc07100be)) (q (w 0x6b438b409b81f6 0x1ca2038c071012e 0x1cec0d6803d004a 0x1b6416e88e0812f) (w 0xf0c0388141004e 0xa400c805d012e 0x9401e40298d1e 0x17a04bc1410222)))) (q (q (q (w 0x25e014809710b6 0xb742cf850b01d9 0x9c00c80b30da6 0x25c03882eb0282) (w 0xa4316808081a3 0x196a040c03d01a2 0xf425580290f52 0x20401580970166)) (q (w 0x148428b40298282 0x20601580b3007a 0xf433d806d0475 0x19ec03f406d8052) (w 0x1b40148081007a 0x50401580b30a86 0x142c0e1805c80db 0x20603680710e4e))) (q (q (w 0x20400c83330a85 0x1b4014803d0282 0x1c417581c48103 0xf404080b30032) (w 0x20ac076408180da 0x2cc22b87270986 0x1b403882eb0032 0x1eba036c0a90926)) (q (w 0x1e5c25380810136 0xf4014806d050a 0x1cec0e1807080db 0xac01e806d004a) (w 0x1c6347805c8057 0x82c057402b8056 0x9c3ef84db1136 0x18642ec805b0546))))) (q (q (q (q (w 0x1741b086a910b6 0x32401e802501f2 0x1b401481410196 0x178402240818056) (w 0x186407c805d004e 0x123400c814108ae 0xf403680250152 0x226c21580ae812f)) (q (w 0x1aa404b87df0102 0xa8c07c805d0c32 0x216c01285d900b6 0x50406580c9007a) (w 0x9603680290056 0x1e22014c0f9010d 0x160c3d08589111a 0x50401383610052))) (q (q (w 0x123400c80250786 0x17c07c805d0152 0xe1c26b82d08033 0x9e24a8098804b) (w 0x1d12014c01908a9 0x64357402b8032 0x17e00c86dc807b 0x1c82036c0190e59)) (q (w 0x643a640818032 0x25e00c84ac810f 0x1c4a04dc0190de1 0x6431240a98032) (w 0x2ce00c873e815f 0x12ba065c0190d8d 0x641d540d18032 0x3e600c85f481db)))) (q (q (q (w 0x1a4a07dc01905e9 0x640a540ff8032 0x44600c812e821b 0x1b3200cc0190489) (w 0xeec02e4123892a 0x3343cc8392825f 0x17242c081a7047e 0x2254088870f08ee)) (q (w 0xb7424687148267 0x4d424a86f4826b 0x1b3c38884770b96 0x2260448098826b) (w 0x202096c12d00d9 0x1f9c05740818262 0x4f60b780ae8263 0x4820a0c477010d))) (q (q (w 0x8c14341218042 0x2d600f80b48293 0x21a0a5c39705bd 0xa54036414d8d0e) (w 0x56e1f2805c82af 0x1720afc3e700b9 0x100402e416587d6 0x4561d8811480bb)) (q (w 0xffa009c3b10025 0xd6c05341698762 0x5ae237836e814f 0x422085c10b05e1) (w 0x93c01e410981aa 0x57c0b28064807b 0x596079809882bf 0x5be106825103c5))))))) (q (q (q (q (q (q (w 0xd84296832f07ed 0x16842c880f682eb 0x33446e87df0032 0x16942c8812e8033) (w 0x11dc08085d310ee 0x1040fd805905fe 0x342048063065a 0x6ac099835305d2)) (q (w 0x103419a8019021a 0x4ba02cc12d067e 0x10541de81530c2e 0x18e0968591081e) (w 0x4340d58041104a 0xcfc20683350032 0x40602c8339025a 0x4bc43b808f07d1))) (q (q (w 0xcb42e985a50b22 0x3b4040835708ee 0x6402c83390202 0xcd419f812d0356) (w 0x15e44544019881a 0x29443b85a1025e 0x16609680fd00c6 0x3342fb819f025d)) (q (w 0x16609681ab00b2 0x164407b843d0e85 0xbdc17f87d30b42 0x10402c814f1112) (w 0x5741a982e9065a 0xcfc19a801900ee 0x4340d5840d0266 0x7c405b4019825a)))) (q (q (q (w 0x91c06a84ef0aaa 0x23741ac8039019e 0xcc376405982b2 0xdf400a83548067) (w 0x10421083010272 0x5b42134015874a 0x5a40af40638952 0x6e401b81390662)) (q (w 0xc2408c8063064e 0x112c3b1806b060e 0x58c08287ef0dda 0x46201bc3a50082) (w 0x1040d082e10096 0x1bb4031c3a502c6 0x1040b18105002a 0x53c08c4015874a))) (q (q (w 0xe943f78163002a 0x43408880370082 0x69437640158356 0x4b422887e4806f) (w 0xc1402582b70596 0x294376844b0342 0x58c01b800d020a 0xe9404d8015069a)) (q (w 0x12e08680410222 0x12c03182e70361 0x26c00a834d006e 0x4b201bc10d0222) (w 0x1ac03280c10b7a 0x33408282d905f2 0x26c00a834f0fde 0x1041d2811102c6))))) (q (q (q (q (w 0x112c2214015821a 0xdc08680150dda 0xadc0308874802b 0x6446e8303019a) (w 0x112c020812d08a2 0x1bac23b85c90b02 0x26c0d58015021a 0x46403b83d48033)) (q (w 0x540208019073e 0x26c0d5810d0896 0xe4c1cf8504802b 0x160400a82d90cce) (w 0x6ac08684770b92 0x43200ac6ed0136 0x44400a815d0066 0x161200ac09b0356))) (q (q (w 0x6604d86f308ae 0x98c00c827d0c79 0x1f6437940198222 0x3e1e1800e8067) (w 0x11a01bc06903f1 0x7d40db845b08b2 0x54c092813f0532 0x16941a388270faa)) (q (w 0x44437584770ba6 0x20436582530c02 0x11e04d8019002a 0x12e04d87dd055d) (w 0x514236809d0469 0x7fc219803f0286 0x85c10a820f04e2 0xd0c3dc87a10066)))) (q (q (q (w 0x11dc0db85cb0ba6 0x1bcc22b809b0c02 0x12a40fa86f30096 0x11c0b1829d0532) (w 0x1b2c0d581110032 0x5600a80810136 0x1e8413d81d90939 0x21042e583d907ae)) (q (w 0x661a38477036e 0x9a019c28f046d 0xa4c0714027851e 0xc6a025c067008f) (w 0x7740904061891a 0x18e21884390856 0x3ca035c28f0029 0x11dc2e485810322))) (q (q (w 0x54123806b0d9a 0x54013831a80d7 0x4c079401580d6 0x165a009c27704c2) (w 0x9741da40278172 0x614311406b88e2 0xc155811e80ef 0x2063f4871e8007)) (q (w 0x242047c35b1191 0x13c46e820902fe 0x1dd2048c58106b2 0x1ee43c6858d06f6) (w 0xd6c1e58482813b 0x2e609e85fc816f 0x7c01084c50bf9 0x13401a401f8046)))))) (q (q (q (q (q (w 0xd6c3c6858906e6 0xaf415680e90043 0x14043c6835b06e2 0x1f410f40358f1a) (w 0xca406d404d816a 0x7b43a188a700f6 0x12a41f9833d00f6 0x1f607288a7091a)) (q (w 0x306248885b09c5 0x1d0c03e80e5091a 0x324150407d891a 0x36e453807b037e) (w 0xcf40b681e70535 0x12a4072807b01b6 0x1bba06dc8a7050a 0x1cac1ad852d0016))) (q (q (w 0x17242c080b90116 0x1f406d801508fa 0x3542de400b891a 0x33c2aa810703be) (w 0x1443aa84030852 0x124427140518402 0x22e1ac86d280fb 0x123406d80c10015)) (q (w 0x8d2005c48d0e86 0x2e61ba82c7015a 0x82060c11303c5 0xefc14980470a06) (w 0x11b410440218b96 0x1d0a040c71f0102 0x35624680e510b6 0x35a03ec48d00fa)))) (q (q (q (w 0x35414285470b8a 0x394453807d00f6 0x2e24687430016 0xe2040c0810e55) (w 0x1c042e485810522 0xbac24884770e56 0x1fb405282330102 0x39c246807b02f6)) (q (w 0xa14072800b0972 0x702005c8a700fa 0x75c13d40398122 0x1ee1a38201036e) (w 0x1a7a005c00b00c1 0x1be2030c6e11072 0x1cbc22b858b10c2 0x2542e5407d8016))) (q (q (w 0x160429681968103 0x2d2048c47b0b92 0x8bc1ca832503c2 0x74c46687750f76) (w 0x100c00586c9051a 0x1e343dc87230146 0x11da04ac00b0f7a 0xebc12140818102)) (q (w 0x73407882070292 0x1ee417e82c5007e 0x11dc2e587a1055e 0x35623f85cb0806) (w 0x43a06bc00b0e8d 0x2b43d0809d046a 0x15dc10485cb07b6 0xd64161847705fa))))) (q (q (q (q (w 0x27606b861d0e3a 0x2b6137818901e9 0x36e005885b0de5 0x10ac21480490099) (w 0x352026c46f08da 0xabc02687b9003e 0x172c3c687bd0f42 0x1f4369401f88f6)) (q (w 0x14b40f28122809b 0x16042fe86df0db6 0x17243d0808b0016 0x45a03ec4770b96) (w 0x7c005874b10b6 0x1eb402886f28117 0x7c00585cb0f1a 0x14623d82eb0116))) (q (q (w 0x2fc078816b058d 0xa4c100828f006a 0xd6c3de87b90de6 0x1e343bd80b7011e) (w 0xd6005847b0b96 0x5ba028c05100f9 0x242045c01510b6 0x22c028408f86b2)) (q (w 0x36c04a405180fa 0x8cc23c85cb003e 0x1d2c01a80f68123 0x1f4048801f0016) (w 0xd603e808b00a2 0x1f5a00fc01f01ad 0x340d18065026e 0xadc180834d069e)))) (q (q (q (w 0xd6407d87e505b2 0x10444380cd014a 0xe940b180b110d2 0x540b782530d56) (w 0x1f400f803500fa 0x27403e400d806a 0x3609a800d006a 0x2f41858093076d)) (q (w 0x94412385c0803f 0x34369804d0083 0x10401a804c801b 0x1d1c01ac0350da6) (w 0x179c39d40418016 0x1ca401a800d0082 0x10ac05a400d806a 0x154233843304de))) (q (q (w 0x15e40248371057a 0x34c0b385e10b5a 0x59201ac35b0792 0x106005808707c2) (w 0x1541b580b90425 0x16b422b8777043a 0xf741ed85290af2 0x12402a88148093)) (q (w 0x3cc04c80ff0eee 0x1042f085790a52 0x17c22b8035015e 0x34036800b010e) (w 0x21c0578074806b 0x106006806d0016 0x10442d80f301f1 0xac01a800d002a)))))))) (q (q (q (q (q (q (q (w 0x7740ce400d801a 0xd6095843306a2 0x11ac0de82ed0235 0x1ee40ee81f70872) (w 0x174426388430b96 0x7241e6823708f2 0x1e8424e812b044e 0x20cc22b84790b96)) (q (w 0x1b7c2fe80f70083 0x1acc36d800b06ce 0x1b6a024c85b001a 0xa3c139404d81ee) (w 0x14f42c783df00a6 0x146095829301c6 0x153c0ee81f30c45 0xa4c00080cf046e))) (q (q (w 0x1ee4028840d07ae 0x17f402085d11086 0x1e8422b849d0256 0x20cc35984790b96) (w 0x341b3800b0dbe 0x8e2000c0490d96 0x1444185819910a2 0x38c06785670396)) (q (w 0x11b423784290526 0x162422b81dd0b56 0x11e42e485310b96 0xf340198833079a) (w 0x172c3d0849d0256 0x156419845708f2 0x38c0ee854d0c45 0x641eb82930066)))) (q (q (q (w 0x127409587b900a2 0x115c23c85cb0f42 0x40d980551066 0x1b7c2fe80490d96) (w 0x6005800d06ce 0x88a013c02707c5 0x18a401381290256 0x118c13a40278016)) (q (w 0x49c314809f0a82 0xc541d940338016 0xe00181748093 0x1421a82a70765) (w 0x5c4013846f08e2 0xbac206845908b6 0xca002c00b0c52 0xef41fa81d10092))) (q (q (w 0xadc05e80a50702 0x2334037846d08de 0xe5c1b38005029a 0x16243de8423001a) (w 0x1ee400086c9051a 0x1600584790b96 0x188c235818703f1 0x148c2b8854f0692)) (q (w 0xf3404f806700f2 0x1ee422b88330572 0xabc0bc85d11086 0x9e23c85cb0f42) (w 0x40068367000a 0x5ca002c2eb081a 0x2c3a5800510b6 0x341b382eb004e))))) (q (q (q (q (w 0xaa2002c40d0002 0x14b444d80e30212 0xc2019c361055a 0x19ba018c00b03d2) (w 0xcc0668259047e 0x2c314804f1136 0x17242c085cb0002 0x1423c87230062)) (q (w 0x13c01940058016 0x11bc00f82348063 0x61c1fe822f08da 0x172c3dc82b90b12) (w 0xc200fc56508f2 0xd9c22b80270572 0x17242c087b9081a 0xc623c85cb05ba))) (q (q (w 0xce22e83cd105d 0x1400080310019 0xc642d86ee800b 0xe1b0800310f1) (w 0xa024c00b022d 0xbac20f86f3051e 0x1ec37940038016 0x4fc05f805710b6)) (q (w 0x209c1f483c50782 0x1240d980030e46 0x1ef42c485810e96 0x1d0423c85cb0b92) (w 0x2c00280010c52 0x9e0e480268007 0x9c01f801f0d81 0xabc22b82b90392)))) (q (q (q (w 0x172c3dc87a102f2 0x1baa00fc4790066 0xabc033885b008e 0xf3c2e586190f42) (w 0x20cc23c80330786 0xd9c0028003003e 0x1d2a001c001001a 0x7e07b80058016)) (q (w 0xc8417d40278006 0x1f643e782b90626 0x1ee400683670c36 0x11e42e587a1055e) (w 0x420680f70016 0xb5a024c0270006 0x61c31185eb068e 0x174c2d287b90d8a))) (q (q (w 0x172c3d0887f055e 0xf5c03c854f08f2 0x1cf43e782b910fe 0x1ee400683670c36) (w 0x11e42e587a1055e 0x2c0248001004e 0x12400180f68093 0x7e414980688093)) (q (w 0xc742358031009f 0xae415787d90626 0x17443dc87a11086 0x6cc41984790b96) (w 0x341b3800b0c36 0x12401380030002 0xc600180f7081a 0x11b4235852d006d)))))) (q (q (q (q (q (w 0xd622b803505de 0x38c0a28283071d 0xfc2a786230302 0xd40ea807900ce) (w 0xabc0d9836705d6 0xd622b849d04e2 0x216c235804f0dd5 0xabc22b81b305de)) (q (w 0x216c02386e4806f 0xdc0ea801900ce 0xabc24e8271006a 0x1e8442185810572) (w 0x172c2e885c90f72 0xd9c22b883308f2 0x9c02480310366 0x600680010006))) (q (q (w 0x1bfa001c00b0e8e 0x11e42e582dd05aa 0x600080030db2 0xe23083d7105d) (w 0x1ac200cc00b0e45 0x2c04340278016 0xd600580968063 0x18a201bc00b01a1)) (q (w 0x2c145403f8016 0x126005866e808f 0x55a027c00b0281 0x2c05140518016) (w 0x19600580a680af 0x4ea034c00b00e5 0x2c30d406d8016 0x75443f80668017)))) (q (q (q (w 0x147410d406f855e 0xd8426d81c10396 0x3d429b818101ee 0xf8413485e10bb6) (w 0x2b405780990406 0x4018805f08ae 0x1ce000831b092a 0x2203ac3c30239)) (q (w 0x5141c9400984da 0x2fc03785e10fbe 0x17a037c5330a6a 0x1bf201ec113007a) (w 0x3ac37f407580ea 0x1e606b82d50db2 0x1ee07181d500cd 0x1e403ec08b0001))) (q (q (w 0x216c24a857c810f 0x400a80790db6 0x216c03c408b810e 0x12740ee86528123) (w 0x1082049c45f03ee 0x58404ac05d069a 0x42c265409782b6 0x19c1e6818300d6)) (q (w 0x14e029807680d7 0x14c03583cf062d 0x17842ed85ad0a96 0xa44071854d008a) (w 0xd84175845706ce 0x1e40458015012e 0xb3c18682b4808b 0x3740d48279035e))))) (q (q (q (q (w 0x1b3411e823b02c2 0x17f403c8015008a 0x22c060816303c6 0x160444d804c808b) (w 0x40c23b80cd0b92 0xe6c0b180450c76 0x244006808b0182 0x60008015010e)) (q (w 0x1e4000807d1159 0x1ba015c02b0003 0x69c12b844505b2 0x8cc05780310366) (w 0x11424a80f8808b 0x2cc02f80e70636 0x403980150056 0xf442d80ca808b))) (q (q (w 0x540158045007b 0x52022c00100e6 0x136015807310b6 0x6bc166830d05c9) (w 0x8ec11e82790352 0x13407c80dd02c2 0xac022800102c6 0xf40068073002a)) (q (w 0x40158073002a 0x405481350003 0x62a006c20d0003 0x89c23c40158786) (w 0xae37f80710c3a 0xf600083970105 0x52015c02b01ad 0x18041134015801a)))) (q (q (q (w 0x1bac3008014808b 0x14e1e1870c809b 0x65425c81eb0b85 0x1f3a02fc0010186) (w 0x3242ec406b80a6 0x12e413183d080df 0x89c37c40738002 0x115c41783c900ef)) (q (w 0x1e343e180f700f3 0x31a03ec4790b96 0x115c41783bd012a 0x44015816100e6) (w 0x184411340838002 0x11e441783c90e02 0x1cc03e84570106 0x1d400e822680e7))) (q (q (w 0xa7203ac5d309fa 0xc04041c41b083a 0x16c1be828105c2 0x32401e85d907ea) (w 0x11e407b8075072e 0xac42d80430466 0x1e423d40758002 0x174c27e801d01ee)) (q (w 0x1d6039807508f6 0x1e614881e50ced 0x184022c28f0089 0x1cc23c85c90b02) (w 0x1bf203ac0f700ea 0x21e3d98015044e 0x17242c0822700c1 0x8a401e80ee80c3))))))) (w 0xf444178263077a 0x115c03980c910b6 0x1d432480010056 0x117))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,180),(1,563016480384983096),(2,1917052),(3,905329640121639065),(4,1711436583984914461),(5,1917037),(6,53),(7,1697925785505718296),(8,7416460412427028340857),(9,58337570693934427034337436),(10,1891580569482649604),(12,13422788680),(13,846779545692602519),(14,153941828894725),(15,1015898),(16,13909281930774340649015),(18,66498779310620993637261460),(19,10201563160),(20,15638003880),(21,126456320434232),(22,8301994206004948181128),(23,11879669928),(24,1015928),(25,563016479982329912),(26,2105568),(27,2105536),(28,15237555587173145075716),(29,22952730715),(30,1013430876733251746),(31,1015813),(32,309521583185074165830969008132),(33,11275534473),(34,1697957123466158139),(35,112712828297402),(36,12483739772),(37,342303811202940932),(38,15496273928296501829686),(39,3080316),(40,14227832916),(41,1008911878036627547),(42,309521583184948064491646812164),(43,109959484973125),(44,846853750030362262903133028376),(45,959373385405841557),(46,123710025097306),(47,15101239449),(48,113948121507212923123752964),(49,881445951772531728233001189404),(50,1531333830576349204),(51,1769956437951479812),(52,116561118208091),(53,1711491016589025371),(54,995401083450245285),(55,1040432131384606868),(56,1884250),(57,60755643716601219635945528),(58,71031808362774086307225656),(59,113949080755904308841185284),(60,14020480359204208992260),(61,114852564986281554109235204),(62,8670924580027462787128),(63,7822243745501736616088),(64,4612231004015783247876),(65,1013431426220564668),(66,959377234502000793),(67,13909853940156503646212),(68,837769597523804217),(69,64382716354893625846341688),(70,11476992165),(71,37783396357859757026148356),(73,940923894979771485599757049881),(76,12483231802),(77,12214796342),(80,102265185853589),(85,1013427026294808729),(87,983045),(93,873797844385079445),(98,42539859952037036697843554679585439893),(99,1053965472335110237),(100,15503646883),(107,1884284),(108,12214829110),(109,127004935422006),(110,58337607614451319378804889),(111,1572954),(112,1711436583582261277),(121,1531994),(123,1925210),(138,878288799226093659),(151,999920077112557658),(152,1736709),(163,959372836052836505),(165,1013427027637010588),(168,8523350625792277414040),(170,1711436584387567645),(176,127007418933401),(190,1572988),(201,94569275629730),(202,117110136406169),(205,68009198638809090744451225),(206,237712598388891330329757057028),(218,68727597654101),(219,66527701893168),(224,3211323),(242,14020088492705884389380),(249,13577366641534864564265),(264,954873082366435352),(275,1697925785102802948),(283,22971841336692315527544836),(288,1573046),(303,959378883769442473),(317,2804125799777533394948),(319,106115422920861),(344,1053925883809046569),(348,23891640325),(351,544985588395778121),(361,128106930692293),(391,544982289659494429),(397,1917048),(413,127558852665547),(418,13135613073079688339529),(420,1513262256791060552),(465,55312820688220437656838164),(476,25569222678),(488,68727597400120),(581,1603328201487392809),(604,117110606307481),(611,3481897),(633,15033401440),(638,3514649),(661,12482986042),(662,22951903263),(669,56217854791930927072509980),(683,12483264570),(693,208915598368813),(704,3383639),(706,68727597793340),(748,99517077930132),(750,208915598581837),(771,864783497633407033),(774,544986138151632964),(789,13135135732752416677924),(797,13423149193),(799,65289853509024612403929224),(801,7822239208911122407465),(804,15704998070),(806,12886425782),(811,819747501359702073),(815,117110941851805),(959,11275305000),(966,3416405),(976,3416445),(985,3449209),(988,3416421),(993,22818750469),(999,25502392412),(1004,25502392380),(1047,563016481123303480),(1052,188022595706905),(1056,8389599324),(1057,3481969),(1066,12282224793),(1068,14228095060),(1069,15503646889),(1072,14228611156),(1075,208919893876844),(1135,1603340846676647972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471401 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1caa048c0c70f9d 0x1c04135812b011e 0x13f400e87cf0fb2 0x11ec2e587a10ba6) (w 0x1ce03a808b00e6 0x3141c0407581be 0x111417182d305f2 0x127413184b9087e)) (q (w 0x6a41cb803708ae 0xef403a806b007a 0x11e42e587a10f9e 0xde000802b00e6) (w 0x1c22035c0730de9 0x4ac035826b011e 0x172c3d0882f093a 0x1ee415c807308f2))) (q (q (w 0xdc22b84790b96 0x18a01bc0730482 0x1be42ee806b8586 0x126c24e812b0dee) (w 0x1b82039c457001a 0x114006860500aa 0x216c0d980f708f2 0x89c11b40458056)) (q (w 0x98c114819303a2 0x115c417849d079e 0x1764061801d0066 0x172c3d080f70192) (w 0xac23c85d309fa 0x76000800d008a 0x182019c4570571 0x115c24e82630972)))) (q (q (q (w 0x172c3d087b90066 0x3dc00e800108f2 0x184403b401d80fa 0x1ab41d186c4808b) (w 0x8ac0bd80a50e3e 0x12e4030c0010452 0xac324885b0002 0xdc00e83d104c6)) (q (w 0x1c7c1a2806a80eb 0x1ae00684570e56 0x284115407d8366 0x215419d805d025e) (w 0x202ec00102c2 0x1e4064805d00fe 0x98c015807d0052 0x1e3441783bd0256))) (q (q (w 0x1ee438084570572 0x172c3d0809107a2 0x7403a803708f2 0x741e48044803b) (w 0x115c417847900ea 0x21c0078618803b 0x1adc049853a8053 0x7a015c00d0dee)) (q (w 0x160401d401f803a 0x12400f84790b92 0x954354401d803a 0x934354401f8d82) (w 0x92c37540378dd6 0x9542fc403b8d82 0x1163d9800f002a 0x17634f824d0dc1))))) (q (q (q (q (w 0x1d6373824d0d49 0x30c2ec80170049 0x12e40ca806d008e 0x5e000801d0c0e) (w 0x1b12012c0ab0001 0x11dc02280f70562 0x1dfc12a8026808b 0x7e00f8045008f)) (q (w 0x11c005886700c1 0x11dc01c85c88017 0x36412680268073 0x1dfc12580d8804f) (w 0x18612686e4808b 0x1874038801501ad 0x216c39d84770f66 0x3c126804c802b))) (q (q (w 0x3da007c0f70f66 0x11dc32480e70052 0xda026c0150092 0x11dc324804d001e) (w 0x3e00a801d0092 0x18743a1822701ed 0x5606b86ff08ee 0x7201bc29103c9)) (q (w 0x216c00a404d80ba 0x674188825e802b 0x9b413582b9044e 0x172c42085850f72) (w 0x9c026845708ee 0x103400e8367004a 0x960008015001e 0x126c00483cd00cd)))) (q (q (q (w 0x38403540098ad6 0x89c07b872b0fb2 0x1e343d080730066 0x6cc23b85cb0f72) (w 0x1240008007004a 0x1841084049802a 0xf6c3dc80630586 0x21042e5858507ba)) (q (w 0x1d4013847708ae 0x15c41a4405d801a 0xae413d8067036e 0xf741ed87b904d6) (w 0x21042e582eb0b0a 0x13423b805d08ae 0x94024802700ea 0x6cc007840d002a))) (q (q (w 0x214000400f803a 0x11dc0148070804b 0x1bc000402781ce 0xcc2b5807a8053) (w 0x22401d81550522 0x1ee406180270052 0x7423b85cb0f42 0x35a013c001001e)) (q (w 0x30c01380450052 0x9e000800f003a 0x18ec013802d0001 0x1b0a012c00f004a) (w 0x18fa013c6ab04aa 0x52c14082e10106 0x432f8397007a 0x89c015869e8053)))))) (q (q (q (q (q (w 0xcc2c283cf079a 0x2c07b84571082 0x17443dc87a1098e 0x16c01484770b96) (w 0x9c00f80c90bb2 0x9432b80470086 0x2e000800f003a 0x14aa00fc0f70e55)) (q (w 0x1f0c3d0801f006e 0x2c23b85cb0f1a 0x7c0408076803f 0x11dc2e5878d0f86) (w 0x16200fc0e70016 0x1e342c082910072 0x216402785cb0b92 0x2c00f803f0aae))) (q (q (w 0x9a00fc01d01ce 0x7400f865702a2 0x2e000800b001e 0x1932007c6430d79) (w 0x2c00b800b002a 0x14b40f2852a802b 0x1e842c087cf00d2 0x4c41ac85cb0b92)) (q (w 0x54384817d08ee 0x8c040400b8016 0x3cc00540158c1a 0x7624a800a802f) (w 0xf6c11b81dd0c55 0x1f3c3ec82b907ba 0x1ee43d0801d08ae 0x218412c84770b96)))) (q (q (q (w 0x34003800b028e 0x116c025401f8002 0x5ec06b88df01b6 0x19418780a50462) (w 0x1e34079835b057e 0x9dc23b85cb0f72 0x7c00c8057007e 0x2c0a38861000e)) (q (w 0x45405d40078002 0x98400980f30456 0x37414d815d005e 0x4e000827704fe) (w 0xc1ec82370b09 0x1c9c02881f308ae 0x184435e800f0e2e 0x1744421800b04b2))) (q (q (w 0x5a001c00d08ee 0x4c0088003036a 0x1c0058147006a 0x3c02040038002) (w 0x6d400686110d7a 0x51c001819b002e 0xe00080070016 0xd4010801301b1)) (q (w 0x216412c84f3009e 0x2c0038003028e 0x12a007c001002e 0xafc18787b90916) (w 0x11e400c80570b96 0x66c022801101b2 0x216400b835b001e 0x1c001803f0efe))))) (q (q (q (w 0xe000800b028e 0x1e384835b0029 0x1e843e7800300a5 0x3e00b84770b96) (w 0x1c001805f00d1 0x5c001805f01ce 0xe001817d001e 0x2003c2770001)) (q (w 0x3402a40018452 0x360068040801f 0x3ca008c01d0e85 0x1ad2009c861036a) (w 0xc32b800d001e 0x11e42e587b90066 0x1bba006c0030cae 0x17242c086ad1072))) (q (q (w 0x216c00b800308ee 0x1c42007c011003a 0x23400d4011803a 0x2c0038001047a) (w 0x3c008800d0006 0x2c0098367002e 0x400e80048003 0x2ba001c0310003)) (q (w 0xa3c04d40058002 0x2406683b8800f 0x26422b81c1047a 0x1c0008003000a) (w 0x125400080f70132 0xc000831a8007 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h47 h50 h52 h56 h58 h59 h61 h63 h64 h92 h107 h114 h120 h125 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u23 := (R u55 (R u31 (R u7 Z1130 7) 31) 55)
  have u95 := (R u31 Z1534 31)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1220 57),Z2410,Z3909⟩,⟨(R u7 (R u6 Z317 6) 7),Z1518,Z3095,Z3997⟩,⟨(R Z577 u92 92),Z1847,Z3441,(R Z4085 u53 53)⟩,⟨(R u50 Z854 50),(R Z2165 u105 105),Z3716,(R u50 Z854 50)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1294 u58 58),Z2483,(R Z3929 u53 53)⟩,⟨(R u65 Z399 65),(R Z1639 u92 92),(R u125 Z3186 125),(R Z4019 u32 32)⟩,⟨(R u6 Z644 6),(R u6 Z1923 6),Z3546,Z4110⟩,⟨Z928,Z2265,Z3760,Z928⟩⟩,⟨⟨Z187,(R (R (R Z1373 u92 92) u95 95) u123 123),(R (R Z2643 u113 113) u119 119),(R Z3953 u32 32)⟩,⟨Z460,(R u50 Z1705 50),Z3328,Z4040⟩,⟨(R u7 Z697 7),Z2022,Z3603,Z4145⟩,⟨Z990,Z2331,Z3837,Z990⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1475 u89 89) u95 95),(R u50 Z2770 50),Z3979⟩,⟨Z512,Z1775,Z3385,Z4063⟩,⟨Z781,(R u57 (R u43 Z2076 43) 57),Z3658,Z781⟩,⟨(R u6 Z1077 6),Z2354,Z3876,(R u6 Z1077 6)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1229 57),(R (R Z2433 u107 107) u127 127),(R Z3913 u32 32)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1523,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4003 u51 51)⟩,⟨Z590,Z1851,Z3469,(R Z4091 u32 32)⟩,⟨(R u50 Z863 50),(R Z2169 u122 122),Z3722,(R u50 Z863 50)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 (R u50 Z2496 50) 57),Z3935⟩,⟨Z425,(R u1 Z1650 1),Z3306,Z4024⟩,⟨(R u6 Z651 6),(R u70 Z1938 70),Z3566,(R Z4117 u51 51)⟩,⟨Z939,Z2269,Z3775,Z939⟩⟩,⟨⟨(R u6 Z256 6),Z1383,Z2682,Z3958⟩,⟨Z469,Z1720,Z3337,Z4046⟩,⟨(R u71 Z717 71),(R Z2033 u39 39),Z3613,(R Z4159 u53 53)⟩,⟨(R Z1003 u92 92),Z2335,Z3858,(R Z1003 u92 92)⟩⟩,⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u23 23) u39 39),Z1488,(R u56 (R u55 Z2869 55) 56),Z3983⟩,⟨Z528,(R Z1798 u107 107),Z3408,Z4068⟩,⟨Z789,Z2122,Z3665,Z789⟩,⟨(R u70 Z1097 70),Z2358,Z3881,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1275,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3917⟩,⟨(R u1 Z370 1),(R u63 (R u31 Z1550 31) 63),(R u125 (R u121 Z3138 121) 125),Z4009⟩,⟨(R Z602 u5 5),Z1905,Z3501,(R (R Z4097 u32 32) u53 53)⟩,⟨Z882,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3737,Z882⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1321 u92 92) u122 122),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3943⟩,⟨Z434,(R u65 Z1670 65),(R (R Z3314 u120 120) u127 127),Z4030⟩,⟨(R u70 Z667 70),(R u70 Z1949 70),Z3572,Z4132⟩,⟨Z950,Z2276,Z3782,Z950⟩⟩,⟨⟨(R u6 Z262 6),Z1390,(R (R Z2695 u114 114) u120 120),(R Z3967 u51 51)⟩,⟨(R u43 Z481 43),(R Z1742 u114 114),Z3372,Z4051⟩,⟨(R Z735 u95 95),(R Z2060 u120 120),Z3641,(R Z735 u95 95)⟩,⟨Z1057,Z2340,Z3862,Z1057⟩⟩,⟨⟨(R u71 Z308 71),Z1500,(R u57 Z2928 57),Z3987⟩,⟨(R Z552 u44 44),(R (R Z1824 u44 44) u52 52),Z3417,Z4074⟩,⟨(R u1 Z802 1),(R (R Z2138 u44 44) u58 58),Z3690,(R u1 Z802 1)⟩,⟨(R u71 Z1142 71),Z2366,Z3901,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1286,Z2473,Z3923⟩,⟨(R u1 Z379 1),(R (R Z1634 u92 92) u95 95),Z3158,Z4015⟩,⟨Z633,(R u6 Z1915 6),Z3514,Z4104⟩,⟨(R (R Z921 u23 23) u51 51),Z2261,Z3749,(R (R Z921 u23 23) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1346 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3947⟩,⟨Z443,(R u50 Z1696 50),Z3320,(R Z4035 u32 32)⟩,⟨(R u70 Z677 70),(R u71 Z1993 71),Z3591,Z4138⟩,⟨(R Z975 u52 52),(R u125 Z2305 125),Z3829,(R Z975 u52 52)⟩⟩,⟨⟨(R u70 Z273 70),Z1428,(R u56 (R u50 Z2765 50) 56),Z3973⟩,⟨Z495,Z1746,Z3378,(R Z4057 u51 51)⟩,⟨(R Z760 u32 32),(R u57 (R u43 Z2067 43) 57),Z3652,(R Z760 u32 32)⟩,⟨(R u6 Z1071 6),Z2345,Z3868,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1509,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3991⟩,⟨Z560,Z1831,Z3433,Z4079⟩,⟨(R u65 Z830 65),(R (R Z2143 u44 44) u58 58),Z3710,(R u65 Z830 65)⟩,⟨(R (R Z1184 u23 23) u32 32),Z2371,Z3905,(R (R Z1184 u23 23) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1223 57),Z2412,Z3910⟩,⟨(R u7 (R u6 Z318 6) 7),Z1519,(R (R Z3099 u122 122) u123 123),Z3998⟩,⟨(R Z578 u92 92),Z1848,Z3443,Z4087⟩,⟨Z856,(R (R Z2166 u105 105) u122 122),Z3718,Z856⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1295 u58 58),Z2485,(R Z3930 u53 53)⟩,⟨(R u65 Z405 65),Z1640,(R Z3210 u122 122),Z4020⟩,⟨(R u6 Z647 6),(R u6 Z1924 6),Z3550,Z4111⟩,⟨Z929,Z2266,Z3761,Z929⟩⟩,⟨⟨Z188,(R (R (R Z1374 u89 89) u95 95) u123 123),(R (R Z2644 u113 113) u123 123),(R Z3954 u32 32)⟩,⟨Z463,(R u50 Z1707 50),Z3331,(R Z4042 u51 51)⟩,⟨(R u31 (R u7 Z700 7) 31),(R u56 Z2023 56),Z3606,(R (R Z4153 u51 51) u53 53)⟩,⟨(R Z998 u92 92),Z2332,Z3840,(R Z998 u92 92)⟩⟩,⟨⟨(R u70 Z279 70),Z1481,(R u50 Z2771 50),Z3980⟩,⟨(R Z522 u107 107),Z1778,Z3386,(R Z4064 u32 32)⟩,⟨Z784,(R u57 (R u43 Z2078 43) 57),Z3660,Z784⟩,⟨(R u70 Z1086 70),Z2355,Z3877,(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1234 57),(R (R Z2434 u107 107) u127 127),(R Z3914 u32 32)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1531,(R (R Z3103 u92 92) u123 123),(R Z4004 u51 51)⟩,⟨Z596,(R (R (R Z1875 u5 5) u39 39) u53 53),Z3470,(R Z4093 u32 32)⟩,⟨Z866,(R u43 Z2185 43),Z3724,Z866⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z1318 u89 89) u92 92) u122 122),(R u57 (R u50 Z2497 50) 57),Z3936⟩,⟨Z427,(R u1 Z1653 1),Z3309,(R Z4026 u51 51)⟩,⟨(R u6 Z653 6),(R u70 Z1944 70),Z3568,(R Z4118 u53 53)⟩,⟨Z942,(R Z2270 u107 107),Z3776,Z942⟩⟩,⟨⟨(R u6 Z257 6),Z1384,Z2683,Z3961⟩,⟨Z472,Z1721,Z3339,Z4048⟩,⟨(R u71 Z721 71),Z2038,Z3620,(R Z4160 u53 53)⟩,⟨Z1009,Z2336,Z3859,Z1009⟩⟩,⟨⟨(R u71 Z301 71),Z1490,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3984⟩,⟨Z533,Z1799,Z3412,Z4069⟩,⟨Z792,Z2124,Z3666,Z792⟩,⟨(R u70 Z1100 70),Z2359,Z3896,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,(R (R Z2459 u47 47) u64 64),Z3918⟩,⟨(R u1 Z373 1),(R u63 (R u31 Z1553 31) 63),(R u125 (R u121 Z3148 121) 125),Z4010⟩,⟨(R Z627 u69 69),(R u6 Z1909 6),Z3509,(R Z4099 u32 32)⟩,⟨(R Z894 u114 114),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3739,(R Z894 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1322,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3944⟩,⟨Z437,(R u65 Z1673 65),Z3317,Z4032⟩,⟨(R u70 Z670 70),(R u70 Z1951 70),Z3581,(R Z4134 u51 51)⟩,⟨Z951,(R (R Z2297 u47 47) u61 61),Z3823,Z951⟩⟩,⟨⟨(R u6 Z263 6),Z1391,(R (R Z2696 u114 114) u120 120),(R Z3968 u51 51)⟩,⟨(R u43 Z484 43),(R Z1743 u114 114),Z3373,Z4052⟩,⟨Z739,(R Z2061 u120 120),Z3644,Z739⟩,⟨(R u6 Z1063 6),Z2341,Z3863,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1502 u32 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3988⟩,⟨(R Z553 u44 44),(R (R Z1825 u44 44) u52 52),Z3422,Z4075⟩,⟨(R u1 Z808 1),(R (R Z2140 u44 44) u58 58),Z3696,(R u1 Z808 1)⟩,⟨(R u71 Z1148 71),Z2367,Z3902,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1291 u58 58),Z2475,Z3924⟩,⟨(R u1 Z383 1),(R (R Z1635 u92 92) u95 95),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4016⟩,⟨(R u6 Z635 6),(R u6 Z1918 6),Z3517,Z4105⟩,⟨(R (R Z924 u23 23) u51 51),Z2262,Z3756,(R (R Z924 u23 23) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z1370 u89 89) u92 92) u95 95) u123 123),Z2630,Z3948⟩,⟨Z450,Z1698,Z3321,Z4036⟩,⟨(R u70 Z679 70),(R u71 Z1997 71),Z3593,(R Z4141 u51 51)⟩,⟨(R Z976 u52 52),(R Z2324 u105 105),Z3830,(R Z976 u52 52)⟩⟩,⟨⟨(R u70 Z275 70),(R u31 Z1431 31),(R u56 (R u50 Z2766 50) 56),Z3974⟩,⟨Z501,(R u43 Z1748 43),Z3380,(R Z4058 u53 53)⟩,⟨(R Z763 u32 32),(R u57 Z2070 57),Z3653,(R Z763 u32 32)⟩,⟨(R u6 Z1073 6),Z2346,Z3873,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1510,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3992⟩,⟨Z566,Z1837,Z3434,Z4081⟩,⟨Z845,Z2158,Z3712,Z845⟩,⟨Z1194,Z2372,Z3906,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1225 57),(R (R Z2429 u107 107) u127 127),Z3911⟩,⟨(R u7 (R u6 Z319 6) 7),Z1520,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3999⟩,⟨(R Z579 u92 92),Z1849,Z3445,Z4088⟩,⟨(R u50 Z858 50),(R (R Z2167 u105 105) u122 122),Z3719,(R u50 Z858 50)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1312,Z2486,Z3933⟩,⟨Z421,(R u1 Z1644 1),Z3302,Z4021⟩,⟨(R u6 Z648 6),(R u6 Z1925 6),Z3563,Z4114⟩,⟨Z931,Z2267,Z3762,Z931⟩⟩,⟨⟨Z190,Z1377,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3955⟩,⟨Z466,(R u50 Z1710 50),Z3333,(R Z4043 u53 53)⟩,⟨(R u31 (R u7 Z703 7) 31),(R u56 Z2025 56),Z3610,(R Z4155 u51 51)⟩,⟨(R Z1001 u92 92),Z2333,Z3841,(R Z1001 u92 92)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1486,(R u56 (R u55 Z2862 55) 56),Z3981⟩,⟨(R Z526 u107 107),Z1784,Z3388,Z4065⟩,⟨Z786,(R u57 (R u43 Z2080 43) 57),Z3661,Z786⟩,⟨(R u70 Z1089 70),Z2356,Z3878,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1269,Z2435,Z3915⟩,⟨(R u71 (R u70 Z345 70) 71),Z1532,(R u125 (R u121 Z3136 121) 125),(R Z4005 u53 53)⟩,⟨Z599,Z1879,Z3472,(R Z4094 u32 32)⟩,⟨Z873,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3733,Z873⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1319 u89 89) u92 92) u122 122),(R u50 Z2547 50),Z3940⟩,⟨Z431,(R u1 Z1656 1),(R (R Z3311 u120 120) u127 127),(R Z4027 u53 53)⟩,⟨(R u70 Z661 70),(R u70 Z1946 70),Z3569,Z4120⟩,⟨Z945,(R Z2271 u107 107),Z3778,Z945⟩⟩,⟨⟨(R u6 Z258 6),Z1385,Z2693,Z3962⟩,⟨Z474,Z1724,Z3341,Z4049⟩,⟨(R u71 Z723 71),Z2042,Z3633,Z4165⟩,⟨(R (R (R Z1027 u5 5) u23 23) u53 53),Z2337,Z3860,(R (R (R Z1027 u5 5) u23 23) u53 53)⟩⟩,⟨⟨(R u71 Z302 71),Z1491,(R u57 Z2926 57),Z3985⟩,⟨Z539,Z1812,Z3413,(R Z4071 u51 51)⟩,⟨(R u1 Z795 1),Z2126,Z3670,(R u1 Z795 1)⟩,⟨(R u70 Z1102 70),Z2360,Z3897,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3921⟩,⟨(R u1 Z376 1),(R (R u31 (R Z1555 u23 23) 31) u32 32),(R u125 (R u121 Z3149 121) 125),Z4011⟩,⟨(R Z628 u69 69),(R u6 Z1912 6),Z3510,(R Z4100 u32 32)⟩,⟨(R Z896 u114 114),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3743,(R Z896 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u31 Z1328 31),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3945⟩,⟨Z440,(R (R Z1687 u105 105) u113 113),Z3318,Z4033⟩,⟨(R u70 Z673 70),(R u71 Z1988 71),Z3582,(R Z4135 u53 53)⟩,⟨(R Z973 u52 52),(R (R Z2299 u47 47) u61 61),Z3827,(R Z973 u52 52)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1395,(R (R Z2699 u114 114) u120 120),(R Z3969 u53 53)⟩,⟨(R u43 Z490 43),(R Z1744 u114 114),Z3375,Z4054⟩,⟨Z746,(R Z2062 u120 120),Z3645,Z746⟩,⟨(R u6 Z1067 6),Z2342,Z3864,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1505 u32 32),Z3052,(R Z3989 u32 32)⟩,⟨Z554,Z1828,Z3425,(R Z4077 u32 32)⟩,⟨(R u65 Z821 65),(R (R Z2141 u44 44) u58 58),Z3707,(R u65 Z821 65)⟩,⟨Z1163,Z2368,Z3903,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1292 u58 58),Z2476,(R Z3927 u51 51)⟩,⟨Z391,(R (R Z1636 u92 92) u95 95),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4017⟩,⟨(R u6 Z638 6),(R u6 Z1920 6),Z3519,(R Z4107 u51 51)⟩,⟨Z925,Z2263,Z3758,Z925⟩⟩,⟨⟨Z161,(R (R (R (R Z1371 u89 89) u92 92) u95 95) u123 123),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3951⟩,⟨Z457,(R u50 Z1701 50),Z3323,Z4037⟩,⟨(R u7 Z691 7),(R u71 Z2002 71),Z3599,(R Z4142 u53 53)⟩,⟨(R Z977 u52 52),Z2329,Z3833,(R Z977 u52 52)⟩⟩,⟨⟨(R u70 Z276 70),(R u31 Z1440 31),(R u56 Z2767 56),Z3975⟩,⟨Z503,(R (R Z1769 u39 39) u51 51),Z3382,Z4060⟩,⟨Z771,(R u57 Z2072 57),Z3654,Z771⟩,⟨(R u6 Z1074 6),Z2348,Z3874,(R u6 Z1074 6)⟩⟩,⟨⟨Z315,Z1511,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3993⟩,⟨(R Z574 u92 92),Z1839,Z3437,Z4082⟩,⟨Z847,Z2161,Z3713,Z847⟩,⟨Z1200,Z2379,Z3907,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1226 57),(R (R Z2431 u107 107) u127 127),Z3912⟩,⟨(R u71 (R u70 Z342 70) 71),Z1522,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4000⟩,⟨Z580,Z1850,Z3446,(R Z4090 u32 32)⟩,⟨(R u50 Z860 50),(R (R Z2168 u105 105) u122 122),Z3721,(R u50 Z860 50)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1316 u89 89) u92 92),Z2487,Z3934⟩,⟨Z424,(R u1 Z1647 1),Z3303,Z4023⟩,⟨(R u6 Z650 6),(R u70 Z1935 70),Z3564,Z4115⟩,⟨Z933,Z2268,Z3763,Z933⟩⟩,⟨⟨(R u6 Z255 6),Z1379,Z2681,Z3957⟩,⟨Z468,Z1715,Z3335,Z4045⟩,⟨(R u71 Z714 71),(R u56 Z2028 56),Z3611,(R Z4156 u51 51)⟩,⟨(R Z1002 u92 92),Z2334,Z3854,(R Z1002 u92 92)⟩⟩,⟨⟨(R u7 Z285 7),Z1487,(R u56 (R u55 Z2863 55) 56),Z3982⟩,⟨Z527,(R Z1794 u107 107),Z3390,Z4066⟩,⟨Z787,Z2117,Z3663,Z787⟩,⟨(R u70 Z1095 70),Z2357,Z3879,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1270,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3916⟩,⟨Z368,(R u63 (R u31 Z1547 31) 63),(R u125 (R u121 Z3137 121) 125),(R Z4006 u53 53)⟩,⟨(R Z601 u5 5),(R Z1901 u69 69),Z3491,(R (R Z4096 u32 32) u51 51)⟩,⟨Z876,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3735,Z876⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1320 u89 89) u122 122),(R u50 Z2551 50),Z3942⟩,⟨Z433,(R u1 Z1659 1),(R (R Z3312 u120 120) u127 127),Z4029⟩,⟨(R u70 Z664 70),(R u70 Z1947 70),Z3570,Z4121⟩,⟨Z947,(R Z2273 u107 107),Z3780,Z947⟩⟩,⟨⟨(R u6 Z261 6),Z1389,(R (R Z2694 u114 114) u120 120),Z3963⟩,⟨(R u43 Z478 43),Z1730,Z3353,(R Z4050 u32 32)⟩,⟨(R u71 Z730 71),Z2048,Z3635,(R u71 Z730 71)⟩,⟨(R Z1053 u69 69),Z2339,Z3861,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z303 71),Z1499,(R u57 Z2927 57),Z3986⟩,⟨(R Z551 u44 44),(R (R Z1823 u44 44) u52 52),Z3415,(R Z4072 u53 53)⟩,⟨(R u1 Z798 1),Z2135,Z3689,(R u1 Z798 1)⟩,⟨(R u71 Z1139 71),Z2362,Z3900,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1281,(R (R Z2461 u44 44) u64 64),Z3922⟩,⟨(R u1 Z377 1),Z1629,(R u125 (R u121 Z3150 121) 125),Z4012⟩,⟨(R Z631 u69 69),(R u6 Z1914 6),Z3512,Z4102⟩,⟨Z898,Z2260,Z3746,Z898⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u31 Z1334 31),(R (R u50 Z2566 50) u58 58),Z3946⟩,⟨Z442,Z1693,Z3319,Z4034⟩,⟨(R u70 Z676 70),(R u71 Z1991 71),Z3589,Z4137⟩,⟨(R Z974 u52 52),(R (R Z2302 u47 47) u61 61),Z3828,(R Z974 u52 52)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1400 u32 32),(R u56 (R u50 Z2764 50) 56),(R Z3970 u53 53)⟩,⟨(R u43 Z493 43),(R Z1745 u114 114),Z3376,Z4055⟩,⟨Z752,(R Z2063 u120 120),Z3651,Z752⟩,⟨(R u6 Z1069 6),Z2343,Z3866,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z312 71),Z1508,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3990 u32 32)⟩,⟨Z557,Z1830,Z3427,Z4078⟩,⟨(R u65 Z824 65),(R Z2142 u58 58),Z3708,(R u65 Z824 65)⟩,⟨(R u56 Z1176 56),Z2369,Z3904,(R u56 Z1176 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1293 u58 58),Z2482,(R Z3928 u51 51)⟩,⟨(R u65 Z396 65),(R (R Z1638 u92 92) u95 95),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4018⟩,⟨(R u6 Z642 6),(R u6 Z1921 6),Z3524,(R Z4108 u53 53)⟩,⟨Z926,Z2264,Z3759,Z926⟩⟩,⟨⟨Z163,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3952⟩,⟨Z459,Z1704,Z3327,Z4039⟩,⟨(R u31 (R u7 Z694 7) 31),Z2011,Z3602,Z4144⟩,⟨Z978,Z2330,Z3835,Z978⟩⟩,⟨⟨(R u70 Z277 70),(R Z1453 u61 61),(R u56 Z2768 56),Z3976⟩,⟨Z506,Z1773,Z3384,Z4061⟩,⟨Z777,(R u57 Z2074 57),Z3656,Z777⟩,⟨(R u6 Z1076 6),Z2351,Z3875,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1513,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3994⟩,⟨(R Z576 u92 92),Z1842,Z3439,(R Z4084 u51 51)⟩,⟨(R u50 Z849 50),(R (R Z2164 u105 105) u122 122),Z3715,(R u50 Z849 50)⟩,⟨(R Z1212 u120 120),Z2380,Z3908,(R Z1212 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
