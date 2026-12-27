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
private def s2471441 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452267) (lf 51133398294605) (lf 15436144742)) (node (lf 1695919) (lf 103916399665309) (lf 60480052543558) (lf 138550545711156)) (node (lf 50031738724379) (lf 113812943986883) (lf 6577340466) (lf 50031738724379)) (node (lf 810740302977712260) (lf 16040845519) (lf 3342663) (lf 810740302977712260))) (node (node (lf 1122437) (lf 3557187619) (lf 139103053766869) (lf 13422960712)) (node (lf 10134659219) (lf 106115691372703) (lf 128108541313192) (lf 126456320278586)) (node (lf 10805813397) (lf 128107132035269) (lf 8389492828) (lf 10805813397)) (node (lf 127005875298467) (lf 696403) (lf 10200743941) (lf 127005875298467))) (node (node (lf 7379382255801213173892) (lf 103366241058964) (lf 123160269275294) (lf 102264782405656)) (node (lf 117110136316053) (lf 4765294659) (lf 892973) (lf 128656283091016)) (node (lf 14966841503) (lf 113813212455107) (lf 3326211) (lf 14966841503)) (node (lf 1044931881915941000) (lf 990910679573102740) (lf 14630469637) (lf 1044931881915941000))) (node (node (lf 1679533) (lf 33539064487979) (lf 9445746397715736690848) (lf 119858042454056)) (node (lf 1253401) (lf 97926090784102505085681668) (lf 7449960495) (lf 16644833376)) (node (lf 11476967587) (lf 15906513101) (lf 3244315) (lf 11476967587)) (node (lf 4094009381) (lf 136904298930329) (lf 10201653272) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 1450033) (lf 53332555767885) (lf 2031751)) (node (lf 401425) (lf 139101174472877) (lf 128108608413863) (lf 116560447045686)) (node (lf 10404368998033204142098) (lf 927851487757353094) (lf 17181909208) (lf 10404368998033204142098)) (node (lf 56628003282983) (lf 5436465225) (lf 3195229) (lf 56628003282983))) (node (node (lf 1105927) (lf 1482805) (lf 123709890928797) (lf 15033171985)) (node (lf 46730922074131) (lf 860289795624386718) (lf 495455339820105770) (lf 13423345736)) (node (lf 14832607389) (lf 119311039013001) (lf 1153060608667254972) (lf 14832607389)) (node (lf 8486322024707295297670) (lf 679955) (lf 12080021509) (lf 8486322024707295297670))) (node (node (lf 630801) (lf 252231819058266134) (lf 6510313504) (lf 119856968712216)) (node (lf 1237015) (lf 5570617411) (lf 138554371817676) (lf 123159530176596)) (node (lf 10625473221738958618640) (lf 129206509461699) (lf 3260685) (lf 10625473221738958618640)) (node (lf 58827831861283) (lf 990910679573102740) (lf 15435874309) (lf 58827831861283))) (node (node (lf 647185) (lf 279255615845777434) (lf 811075) (lf 16644374568)) (node (lf 31337759301641) (lf 117111747322053) (lf 131407344877774) (lf 138553901154406)) (node (lf 29139809902627) (lf 8707854109071898132676) (lf 3277089) (lf 29139809902627)) (node (lf 12684992677) (lf 1794139) (lf 12080701492) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 68725987057693) (lf 10201735192)) (node (lf 1450129) (lf 9298023808194401632412) (lf 127558852591782) (lf 128655075131446)) (node (lf 6241361947) (lf 43985364631620) (lf 2072811) (lf 6241361947)) (node (lf 56628540203047) (lf 6510223437) (lf 3285391) (lf 56628540203047))) (node (node (lf 581639) (lf 270246767524986900) (lf 139103053717661) (lf 15704662122)) (node (lf 46732801155093) (lf 141300197728433) (lf 893035) (lf 15436611686)) (node (lf 279240771163602966) (lf 8560262138234951729288) (lf 141303956119745) (lf 279240771163602966)) (node (lf 252224121671548936) (lf 50583239802948) (lf 12482723845) (lf 252224121671548936))) (node (node (lf 1286289) (lf 12752183446) (lf 141302345490649) (lf 16644243480)) (node (lf 3691175955) (lf 13624729795) (lf 7449960551) (lf 138552693194836)) (node (lf 123708011454617) (lf 7315497035) (lf 3211535) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 123709622493385) (lf 2031621) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 33539064504349) (lf 6913024035) (lf 12886376500)) (node (lf 88520954929301) (lf 954875284611965060) (lf 7382859856) (lf 88520954929301)) (node (lf 3020234789) (lf 14027448523) (lf 3309867) (lf 3020234789)) (node (lf 3288719403) (lf 14832853195) (lf 1572871) (lf 3288719403)))) (node (node (node (lf 73733) (lf 797232803100295312) (lf 105181121517887267174711324) (lf 12080783412)) (node (lf 3422724115) (lf 4228341807) (lf 128108608430249) (lf 109963645616186)) (node (lf 6241624093) (lf 128106595147973) (lf 1925307) (lf 6241624093)) (node (lf 100617059377319) (lf 941365585509941392) (lf 1105925) (lf 100617059377319))) (node (node (lf 1630343) (lf 12617949348) (lf 123710025195727) (lf 16912621692)) (node (lf 99516071190675) (lf 1153027620231151776) (lf 8389501035) (lf 116561655005256)) (node (lf 10671579287) (lf 58829979623499) (lf 3187075) (lf 10671579287)) (node (lf 128104984289445) (lf 121510599237829) (lf 13422362629) (lf 128104984289445))) (node (node (lf 1417349) (lf 31339772813337) (lf 123709890896033) (lf 102265856147496)) (node (lf 100615582834835) (lf 5704818755) (lf 7449927727) (lf 16644784218)) (node (lf 2886000675) (lf 14027432139) (lf 3277077) (lf 2886000675)) (node (lf 3288703019) (lf 119311307448473) (lf 139271) (lf 3288703019))) (node (node (lf 1433735) (lf 68723570810909) (lf 6577225764) (lf 123157382692916)) (node (lf 720660063086346376) (lf 6912811079) (lf 7248412720) (lf 720660063086346376)) (node (lf 99517145063587) (lf 13893198023) (lf 3178821) (lf 99517145063587)) (node (lf 11879702695) (lf 53332555817045) (lf 14228185172) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 68725718605909) (lf 15704342535)) (node (lf 927837191354318982) (lf 106115557138605) (lf 60480052543526) (lf 102266795671606)) (node (lf 50031738740763) (lf 127007083520195) (lf 141303956185305) (lf 50031738740763)) (node (lf 810742502000967812) (lf 8781650092566125297862) (lf 3162443) (lf 810742502000967812))) (node (node (lf 1220741) (lf 3959873587) (lf 121510733455517) (lf 14227767313)) (node (lf 10403094675) (lf 864796144299327662) (lf 136355079848104) (lf 128655343566906)) (node (lf 12684894365) (lf 128107668906181) (lf 8389492796) (lf 12684894365)) (node (lf 127005875364007) (lf 6107603027) (lf 10201636888) (lf 127005875364007))) (node (node (lf 7379454313395251101828) (lf 1499191) (lf 122610177917086) (lf 12886147096)) (node (lf 117110136348821) (lf 5033730115) (lf 8389501005) (lf 16644636744)) (node (lf 1318945) (lf 129206509478091) (lf 3178765) (lf 1318945)) (node (lf 32438747504683) (lf 120960776315028) (lf 14630821978) (lf 32438747504683))) (node (node (lf 918828892453732484) (lf 279256166205636650) (lf 9445746396616225063072) (lf 123156577386536)) (node (lf 18143619768341) (lf 112713432342723) (lf 7449927759) (lf 138553498501216)) (node (lf 11476983971) (lf 14832738501) (lf 3277083) (lf 11476983971)) (node (lf 11611234469) (lf 136903761928345) (lf 11274616839) (lf 11611234469)))) (node (node (node (lf 1335431) (lf 26941189365801) (lf 68725987057749) (lf 16912449543)) (node (lf 663569) (lf 139101174472861) (lf 130857454854342) (lf 119858981978166)) (node (lf 837756402579759250) (lf 1035941177349128326) (lf 16712007896) (lf 837756402579759250)) (node (lf 56628540153895) (lf 6510223439) (lf 3277149) (lf 56628540153895))) (node (node (lf 73735) (lf 33538661834789) (lf 139103322218701) (lf 15033573472)) (node (lf 46732801122323) (lf 141300197744829) (lf 15906726059) (lf 14228652116)) (node (lf 2214846491) (lf 8560262142083443769540) (lf 141304224751841) (lf 2214846491)) (node (lf 1384489) (lf 6107586627) (lf 12080685108) (lf 1384489))) (node (node (lf 368669) (lf 279253416822489110) (lf 53332488618016) (lf 123155503644696)) (node (lf 1677910035) (lf 6644392003) (lf 138554371817644) (lf 126458065109076)) (node (lf 106113677910169) (lf 1053955576194228418) (lf 3293453) (lf 106113677910169)) (node (lf 10994520702001000833058) (lf 671814) (lf 15436128358) (lf 10994520702001000833058))) (node (node (lf 385055) (lf 855787295844155546) (lf 811043) (lf 138549740404776)) (node (lf 18143619751945) (lf 918844288368394372) (lf 131407344877742) (lf 16644915306)) (node (lf 2751766563) (lf 1695823) (lf 3162411) (lf 2751766563)) (node (lf 15906218149) (lf 50583642456138) (lf 12214919222) (lf 15906218149)))) (node (node (node (lf 1597603) (lf 11215841098488869093392) (lf 68725718556749) (lf 11274616849)) (node (lf 1712273) (lf 9298010295745849426076) (lf 130857387475110) (lf 16644489270)) (node (lf 2214830101) (lf 40136872591368) (lf 2072795) (lf 2214830101)) (node (lf 96218610196643) (lf 6510223433) (lf 3252619) (lf 96218610196643))) (node (node (lf 1122439) (lf 252230719546621972) (lf 8265136760400524181660) (lf 2031633)) (node (lf 46732801187861) (lf 141300197728417) (lf 8389501035) (lf 15705047146)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 141304157634784) (lf 10805829787)) (node (lf 252227970163572744) (lf 50583239802900) (lf 12483338298) (lf 252227970163572744))) (node (node (lf 1417361) (lf 12282282134) (lf 141302345474265) (lf 138548666662936)) (node (lf 3691241495) (lf 111063963566275) (lf 909419) (lf 123159932829786)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 3244303) (lf 8264866511433774596240)) (node (lf 1053944579064430763) (lf 136904298930389) (lf 2031749) (lf 1053944579064430763))) (node (node (lf 1433745) (lf 68723570860085) (lf 7315677253) (lf 109963242962996)) (node (lf 119307280507029) (lf 1630279) (lf 7382859824) (lf 119307280507029)) (node (lf 3557105701) (lf 14027448519) (lf 3211569) (lf 3557105701)) (node (lf 3288719399) (lf 14967070875) (lf 1572999) (lf 3288719399)))) (node (node (node (lf 172037) (lf 864788446912544912) (lf 123709890978005) (lf 12215001142)) (node (lf 1812127763) (lf 4228341791) (lf 136904835670185) (lf 116560715481146)) (node (lf 10805813403) (lf 119311039013063) (lf 1794235) (lf 10805813403)) (node (lf 127005338443943) (lf 1008921229322190992) (lf 1089543) (lf 127005338443943))) (node (node (lf 40134926082057) (lf 12617949332) (lf 123710025195679) (lf 92369177608216)) (node (lf 117110136283283) (lf 1153027620231053472) (lf 7315742765) (lf 119860189937736)) (node (lf 12819095707) (lf 58829979607107) (lf 3195139) (lf 12819095707)) (node (lf 792726454291169416) (lf 119311307415701) (lf 13422862408) (lf 792726454291169416))) (node (node (lf 1679493) (lf 31339772715033) (lf 9445746397716005191888) (lf 12886278184)) (node (lf 100615985504407) (lf 5167980613) (lf 909391) (lf 138553095848026)) (node (lf 3422871587) (lf 13758980293) (lf 3211543) (lf 3422871587)) (node (lf 7315234859) (lf 136903762026649) (lf 1187847) (lf 7315234859))) (node (node (lf 1695879) (lf 11658617006051033448476) (lf 59380205125668) (lf 126455917625396)) (node (lf 972861642219094152) (lf 6912794691) (lf 811091) (lf 972861642219094152)) (node (lf 99517413499043) (lf 16040714443) (lf 3227973) (lf 99517413499043)) (node (lf 12819243183) (lf 53332555817037) (lf 14630838362) (lf 12819243183))))) (node (node (node (node (lf 1335429) (lf 16040452263) (lf 68725718605901) (lf 15704580202)) (node (lf 1187857) (lf 106115557138589) (lf 56631426072614) (lf 12886392886)) (node (lf 50031738707987) (lf 127007486189767) (lf 140754200363224) (lf 50031738707987)) (node (lf 1368103) (lf 1712209) (lf 3244363) (lf 1368103))) (node (node (lf 1351813) (lf 3959840803) (lf 123709890928845) (lf 14228267092)) (node (lf 10403111059) (lf 864796144299327646) (lf 1925227) (lf 16644522042)) (node (lf 12684861589) (lf 119310502109321) (lf 8389361724) (lf 12684861589)) (node (lf 6715398561535624495238) (lf 745555) (lf 11274616837) (lf 6715398561535624495238))) (node (node (lf 237585) (lf 279253966913945638) (lf 1843297) (lf 109961363914776)) (node (lf 6641530511650192507012) (lf 5570601027) (lf 8389500973) (lf 138551887888456)) (node (lf 53328528793625) (lf 120410282221763) (lf 3195149) (lf 53328528793625)) (node (lf 58827831877675) (lf 118761551593620) (lf 15033171973) (lf 58827831877675))) (node (node (lf 253969) (lf 279256166205636634) (lf 843875) (lf 126455112319016)) (node (lf 13745439023113) (lf 117111478853827) (lf 131407411994831) (lf 128658296356966)) (node (lf 93469629776035) (lf 15906480325) (lf 3178785) (lf 93469629776035)) (node (lf 11879686309) (lf 1008925627771322520) (lf 11275395112) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 3288719405) (lf 53332555767837) (lf 16912539772)) (node (lf 1187977) (lf 139100905971885) (lf 130857454854310) (lf 123157516910646)) (node (lf 981871590655615122) (lf 1646665) (lf 140754200363224) (lf 981871590655615122)) (node (lf 56628003266595) (lf 53331750395977) (lf 3342685) (lf 56628003266595))) (node (node (lf 188423) (lf 33538930286613) (lf 139103322218653) (lf 15436226662)) (node (lf 29139004497941) (lf 141300197744817) (lf 1071986469458493610) (lf 14631305306)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 141304224751809) (lf 2214846487)) (node (lf 26940786663461) (lf 6107586579) (lf 12214255621) (lf 26940786663461))) (node (node (lf 630829) (lf 105015642742935) (lf 6510215200) (lf 126454038577176)) (node (lf 2080579607) (lf 13356277955) (lf 130307833036972) (lf 128657088397396)) (node (lf 123708011454623) (lf 5436448843) (lf 3326221) (lf 123708011454623)) (node (lf 10994736874783114616866) (lf 671766) (lf 15704342533) (lf 10994736874783114616866))) (node (node (lf 647199) (lf 1548349) (lf 7181492323) (lf 100067638165556)) (node (lf 144128933447761928) (lf 954873085387358340) (lf 131407344681134) (lf 138554169589866)) (node (lf 3557072931) (lf 5436465223) (lf 3195179) (lf 3557072931)) (node (lf 15906349229) (lf 50583642456090) (lf 12482723847) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 68725718556701) (lf 11275477032)) (node (lf 1204243) (lf 1564735) (lf 136904835915977) (lf 138550679928886)) (node (lf 6241394717) (lf 43985364631560) (lf 2072763) (lf 6241394717)) (node (lf 100616656707747) (lf 114912858317001) (lf 3187075) (lf 100616656707747))) (node (node (lf 1237127) (lf 270245118056103956) (lf 9298167940976811278492) (lf 2031761)) (node (lf 83418980732527781374738436) (lf 869299194305052832) (lf 7315742797) (lf 2031808)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 141304157438144) (lf 10805829783)) (node (lf 97318121824421) (lf 46734747664404) (lf 1572869) (lf 97318121824421))) (node (node (lf 1679505) (lf 104465886920854) (lf 123709890961569) (lf 98967321215016)) (node (lf 84022336846697872777953286) (lf 1613893) (lf 909415) (lf 126458467762266)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 3260687) (lf 8265006124671624773776)) (node (lf 1053944579064422562) (lf 123709622493337) (lf 16912449541) (lf 1053944579064422562))) (node (node (lf 1695889) (lf 68723570860077) (lf 7248560196) (lf 116560312827956)) (node (lf 119307817394327) (lf 4899528771) (lf 60480387940400) (lf 119307817394327)) (node (lf 3557138469) (lf 14966989007) (lf 3277117) (lf 3557138469)) (node (lf 4058562945784431853606) (lf 999920078253801626) (lf 13422878792) (lf 4058562945784431853606)))) (node (node (node (lf 303109) (lf 3691421747) (lf 139103322218715) (lf 12483436602)) (node (lf 3422740499) (lf 106115691405495) (lf 136355080093896) (lf 119859250413626)) (node (lf 10537361557) (lf 119310502125705) (lf 138554170359994) (lf 10537361557)) (node (lf 127005875314855) (lf 1008921229322158224) (lf 1187845) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 12148048020) (lf 123160269373646) (lf 98966247473176)) (node (lf 99516339658901) (lf 1153027620096835744) (lf 1024109) (lf 123158724870216)) (node (lf 12819095703) (lf 12175256455500821782594) (lf 3219847) (lf 12819095703)) (node (lf 1044928033423917192) (lf 121510330671253) (lf 14227767301) (lf 1044928033423917192))) (node (node (lf 1417373) (lf 31339638497305) (lf 8302034753247350751392) (lf 109962437656616)) (node (lf 711652314142883974) (lf 5704851525) (lf 909359) (lf 126458870415456)) (node (lf 3422904355) (lf 15906480331) (lf 3162395) (lf 3422904355)) (node (lf 4094042157) (lf 136904298930377) (lf 1105937) (lf 4094042157))) (node (node (lf 1433759) (lf 106115557187765) (lf 7248314404) (lf 128654940913716)) (node (lf 972865490711134344) (lf 6912860231) (lf 811059) (lf 972865490711134344)) (node (lf 99517413531813) (lf 14966972615) (lf 3342661) (lf 99517413531813)) (node (lf 11745452199) (lf 68725987057755) (lf 15033171975) (lf 11745452199))))) (node (node (node (node (lf 1597573) (lf 16040583343) (lf 68725718605853) (lf 2031623)) (node (lf 270353) (lf 139101174472885) (lf 131407277777063) (lf 109963377180726)) (node (lf 10404224882845128286226) (lf 127007486173379) (lf 17181909224) (lf 10404224882845128286226)) (node (lf 56627600613411) (lf 53331750412361) (lf 3342667) (lf 56627600613411))) (node (node (lf 1613957) (lf 3959840787) (lf 139103322218709) (lf 14630920282)) (node (lf 1220629) (lf 864796144299262110) (lf 495455339820105802) (lf 138550948364346)) (node (lf 14832345237) (lf 128106595131529) (lf 141304224522429) (lf 14832345237)) (node (lf 8486285992611741450374) (lf 680003) (lf 11275378728) (lf 8486285992611741450374))) (node (node (lf 368657) (lf 279253966913945622) (lf 6510313552) (lf 116558433779736)) (node (lf 7822122132367603810436) (lf 5033746499) (lf 8389500973) (lf 119860995244116)) (node (lf 53328528777241) (lf 120410416439491) (lf 3244301) (lf 53328528777241)) (node (lf 58827831894059) (lf 120960574849172) (lf 15033475168) (lf 58827831894059))) (node (node (lf 385041) (lf 270248416591036442) (lf 876643) (lf 128654135607336)) (node (lf 31338296188951) (lf 117111747289283) (lf 131407411994799) (lf 16644882534)) (node (lf 1351717) (lf 15906611405) (lf 3211553) (lf 1351717)) (node (lf 12685025453) (lf 1117015867454455960) (lf 12080021511) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 3288719401) (lf 68725987057741) (lf 10200743953)) (node (lf 1319057) (lf 139100905971869) (lf 1071984270166769830) (lf 126456051843126)) (node (lf 1946378261) (lf 44535120453701) (lf 140754200363224) (lf 1946378261)) (node (lf 56628540137507) (lf 5436448841) (lf 3318163) (lf 56628540137507))) (node (node (lf 319495) (lf 270246767524986916) (lf 139103053717709) (lf 15704342545)) (node (lf 46731190542357) (lf 141300197744801) (lf 1941613) (lf 15033958496)) (node (lf 2080595991) (lf 8560226109437932765320) (lf 141304224555201) (lf 2080595991)) (node (lf 216195324652584968) (lf 1744981) (lf 12214902838) (lf 216195324652584968))) (node (node (lf 9887797121271134814212) (lf 12752183462) (lf 53332488618016) (lf 128653061865496)) (node (lf 3691192343) (lf 13624713411) (lf 1957999) (lf 16644735060)) (node (lf 106113677893785) (lf 5167996997) (lf 3162383) (lf 106113677893785)) (node (lf 837765199746654370) (lf 573462) (lf 15704563818) (lf 837765199746654370))) (node (node (lf 9961593105864873607174) (lf 33539064504365) (lf 6913024067) (lf 102266661453876)) (node (lf 252219172996677640) (lf 954875284410613892) (lf 7315529777) (lf 16913465468)) (node (lf 29140078370853) (lf 5302214727) (lf 3244331) (lf 29140078370853)) (node (lf 8707709976289488486564) (lf 14967087323) (lf 12483354682) (lf 8707709976289488486564)))) (node (node (node (lf 1089541) (lf 106114751766697) (lf 105180088500219139439820828) (lf 12080021521)) (node (lf 1812111379) (lf 4228341815) (lf 136904835915945) (lf 12886425658)) (node (lf 6241361941) (lf 43985364615176) (lf 1925339) (lf 6241361941)) (node (lf 127004935774371) (lf 123709085556937) (lf 3219847) (lf 127004935774371))) (node (node (lf 1368199) (lf 103915996881045) (lf 9298154428528259072156) (lf 16912449553)) (node (lf 83418980840616371454885892) (lf 1153027620231151792) (lf 7315742765) (lf 16913006716)) (node (lf 12819112095) (lf 1663051) (lf 3162371) (lf 12819112095)) (node (lf 128104447402149) (lf 414377900465750036) (lf 1572997) (lf 128104447402149))) (node (node (lf 1286277) (lf 31339772813353) (lf 141302345474257) (lf 100066832859176)) (node (lf 87421443301523) (lf 4899512387) (lf 7449927759) (lf 128657491050586)) (node (lf 2617548835) (lf 7315628109) (lf 3227925) (lf 2617548835)) (node (lf 1417261) (lf 136903762026697) (lf 16912523388) (lf 1417261))) (node (node (lf 1302663) (lf 68723570860061) (lf 7248560164) (lf 119858847760436)) (node (lf 119307817394325) (lf 5302198343) (lf 7382630448) (lf 119307817394325)) (node (lf 95119098552483) (lf 16040730831) (lf 3350935) (lf 95119098552483)) (node (lf 11879702699) (lf 1810525) (lf 14227767303) (lf 11879702699)))) (node (node (node (lf 565253) (lf 3959857203) (lf 121510733455565) (lf 1573009)) (node (lf 3422773267) (lf 106115691372719) (lf 136355080093864) (lf 123157785346106)) (node (lf 12684861595) (lf 119311039013061) (lf 2072701) (lf 12684861595)) (node (lf 127005338427555) (lf 1008921229187940496) (lf 1089553) (lf 127005338427555))) (node (node (lf 6198790635083801870468) (lf 103366241058964) (lf 123160269373598) (lf 100065759117336)) (node (lf 117108525703317) (lf 1597507) (lf 893005) (lf 126457259802696)) (node (lf 14966579351) (lf 12175328513094859710530) (lf 3227907) (lf 14966579351)) (node (lf 1044931881915957384) (lf 120960776315076) (lf 14228168788) (lf 1044931881915957384))) (node (node (lf 1679517) (lf 1531963) (lf 9445746397716005126304) (lf 116559507521576)) (node (lf 819742003734659206) (lf 5704884293) (lf 7449960551) (lf 128657893703776)) (node (lf 11208532131) (lf 14027432133) (lf 3195163) (lf 11208532131)) (node (lf 7315267629) (lf 123709622395033) (lf 10200743943) (lf 7315267629))) (node (node (lf 1695903) (lf 139101174472891) (lf 1892455) (lf 16644472884)) (node (lf 972865490711117960) (lf 98531217785703672605851654) (lf 679987) (lf 972865490711117960)) (node (lf 774711505958748292) (lf 16040714439) (lf 3162439) (lf 774711505958748292)) (node (lf 12819226795) (lf 53332555816989) (lf 15033491552) (lf 12819226795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f2378c0c10789 0x154403746f382f2 0x14ec2cb85508deb 0x64437bc00100de) (w 0xd1c1694191831e 0x14dc2ca8542868f 0x237cc001009e 0x134424145378a6e)) (q (w 0x151629e85448df7 0x15462a886fd809e 0x91a37fc18b0489 0x29c1d94701819e) (w 0x34c06881908e07 0x1c1610380828323 0x1c1e0cb84970921 0x1c2623384b10951))) (q (q (w 0x15e2382c37f0e09 0x72a2c1c5830b2a 0x11a400041cb83e2 0x14020f8c53d0a76) (w 0x119423b453b8746 0x1c2e16e84788a7b 0x1c3610f8273045d 0xed2387c2870579)) (q (w 0x61412947118746 0xbf41e547138b5a 0x16e417c83128e2b 0x7400d82328627) (w 0x1c6629685068e2f 0x149238dc46508f1 0x14b4284471d87fa 0xa2614480628e3f)))) (q (q (q (w 0x1c4e06480cf0e25 0x1c42390c19d04a5 0x1412388c01f0036 0x9442d647238a62) (w 0x1c9e0b081d08e4b 0x1692394c4970a0d 0xe841da41b18362 0x1cb600f801b0e57)) (q (w 0x5fa397c2870571 0xaf40af81b703ca 0x5c14382530472 0x8ca398c52d0a0e) (w 0x1cc42d48733843e 0x14f2398c01d0036 0x740ce85c9097a 0x7400c82530362))) (q (q (w 0x16c42e887310baa 0x16b40a18725053a 0x39c38980cf0b6a 0x165c2af40e78192) (w 0x157e24d850a8363 0xefa2aec5950ab9 0x80c041471385d2 0x1cc60ce848c8e4b)) (q (w 0x3ba39ac29d04a1 0x120a077c0190036 0x11f239bc46509aa 0x16d429685d5097a) (w 0x172239cc01f003a 0x64394849b0626 0xf5c189473b803e 0x8e411e8285018e))))) (q (q (q (q (w 0x11fc0d3800f02be 0x166400f8019002e 0xc5c277847c8627 0xc4c2e484950b72) (w 0x141c39d85a5035e 0x9442848185053e 0x7c00e801904a6 0x169439d8506835f)) (q (w 0x3840d785a904ba 0xc4e2328484835f 0x1354277c4650901 0x1ce40d785b48e77) (w 0x39c06785ad01de 0x7438d40e78192 0x39c2e840ef803e 0x6be25e852081cf))) (q (q (w 0x17222d6c1b50471 0x14c42da45c981de 0xe4c22647398b8a 0x1cfe13e82388e7b) (w 0x12023a0c4bd0a45 0x3f23a1c46d05f2 0x1cb42de47458286 0x39c2d0872d87b6)) (q (w 0x12542e447478a12 0x16e41c983168b93 0x7c00c850b0b92 0x1ce407385a10e5a) (w 0x17262e887470ba2 0x8ea396c4fb0e15 0x54407e4739850e 0x1d261b182ee8e8f)))) (q (q (q (w 0x6fa144c28b0511 0x57c11e428b833a 0xb3c1ad82ee8e97 0x5cc12e82328e9b) (w 0xce437c474f8162 0xfac08081050676 0x7160e281c907da 0x148219cc2dd08e9)) (q (w 0xbe41e5433b8972 0x14de29c85368ea3 0xe8429cc0b10765 0x150e2a1804e8ea7) (w 0x8c23aac0b10e55 0x126c0e04757815a 0x13c23acc091011a 0xf4c315875b8726))) (q (q (w 0x1d6431082dd0c4a 0x13440b384750c6a 0x1d6631884670962 0x11d22a8c55100dd) (w 0x1d7e233875d8962 0x18b431a84970381 0x59c048808d0eb2 0x148c13682388eb3)) (q (w 0x1d8e11185008ec3 0x8f23b2c4b90a45 0xa1c30f4767814e 0x5cc30c81670472) (w 0x1d823b4c7590c2a 0x18c43b486390972 0x18540b9861902ce 0x102c29047598eb2)))))) (q (q (q (q (q (w 0x1dae1d385368ed3 0x13ca3b6c39309f1 0x119c23b41ad835a 0x1dc6297861e8edf) (w 0xeca3b9c1a10925 0x12c423b47758742 0xcba3bcc4670eef 0x234145477b85e6)) (q (w 0xe4c223477d8122 0x1e061d083b08eff 0x1e0e3ac87790c61 0xf323c2c2dd0761) (w 0x12bc23b4787819e 0x1e260b98232895f 0x1d403883ef0885 0x1e2e1d0875087df))) (q (q (w 0x1c3a3c6c18b0c29 0x120a387c091011e 0xb541e2478f8316 0x11b42404791814e) (w 0xa7430e479389a2 0x1e5e06080fe8f2b 0x1e1a3ccc2730a49 0xf6c3cb479b874a)) (q (w 0x91a3cec08f011a 0xf323cfc2970446 0x1e8e06487a1874a 0x15542c885690291) (w 0x1dfc310455580de 0x18ac1fb863507ae 0x10ce02880550866 0x13ba2a9c55300dd)))) (q (q (q (w 0x14443c147a585f2 0x15431a83d3086e 0x13c2219c43300a2 0x14c430f443789a6) (w 0x146430e47a78c6a 0x10d43d384608f53 0x24c047805100aa 0x14021f7c43307de)) (q (w 0xe940e2443388ca 0x176c042859d0952 0x18c426984b108ce 0xfdc28a85110c3a) (w 0xce21f7c3ef0c4e 0x1eae2328461897a 0x8ea3d6c4bd09e1 0xbe439d47af8176))) (q (q (w 0x18e41fb81ae8f63 0x1ed60c284848f67 0x11da3dbc0e30ee9 0x59c29e47b98982) (w 0xbe416e83108f77 0x144c3d947bd8726 0x87c11747b387de 0x8c01383c68f7f)) (q (w 0x1b641eb86ba8f83 0x1f16167834a8f87 0x1b922a7c5950a9d 0x1a0a3e3c46508ce) (w 0x1e123e4c21f043a 0x1a6c34c869d0746 0x8c01383c48f97 0x1c9601b87248f9b))))) (q (q (q (q (w 0x8f411c8125018d 0x1f46155824e8f9f 0x1f4e226836d0795 0x10b6215842d00c5) (w 0x10c6218842f00c5 0xa8e152807d0545 0x93a152c5110d99 0x16542bf47d5833a)) (q (w 0x132403084ca8aff 0x132e28c86cc8993 0x14323ebc3a50d8d 0x46c0a947d98936) (w 0x12c426547db8266 0x1f760b381c08997 0x191a3efc3e30a15 0xff429047e1819e))) (q (q (w 0x1f9612c82488fc7 0x3e23f3c2f30915 0x126c3ef40f9807a 0x1fa625886cc8fbf) (w 0x15ea3f5c49b0a0d 0xb842a3857b8b26 0x15142b947ed809e 0xcea109c213009e)) (q (w 0x146436386cd07fa 0x14c436886c90a36 0x33c3f245458a5a 0xff43634573843a) (w 0x1fbe1d283ca8fcb 0x152e027858f0a95 0x8c22c7c1170461 0x1492056c0ad04f2)))) (q (q (q (w 0x1ba3f8c41104f2 0x46c15c406f8a9e 0x1fce01e80fe8a9f 0x1b3a3fac7870c8d) (w 0xc3c27845458a8a 0x119426a84750e76 0x1fac35c430f8996 0x1b2c3678545061e)) (q (w 0xc3c2a28728861f 0xf407e430f8d9e 0x132e013874c81fb 0x1f6a2a2c35b0f89) (w 0x940c0474d811e 0x5fe012817e8303 0xbc20c1c0250305 0x9c17542f1804e))) (q (q (w 0xbbe01382ee85d7 0x6a20d3c037034d 0x23c0aa41a9806e 0x86e048821a82ab) (w 0x69206fc03501bd 0xd406e41a5806e 0x1c1601c870481bb 0x72a0a9c08f02a5)) (q (w 0xcc02041cb83b2 0xfe019803e8083 0x31a10cc0910431 0x8c06240c78046) (w 0xe660498398818b 0xe7a1cdc0930735 0xcc021439f8126 0x10e01382ec8067))))))) (q (q (q (q (q (q (w 0xc2a176c0390611 0x24c1ce43098072 0xe7601387488617 0x1c3a3a4c4970ef9) (w 0x7c170470f8a5a 0xbfe01882fe85c3 0x2da06ac02d01a9 0x6c05a40b78036)) (q (w 0x2d604381488037 0x6420a4c4d10e85 0x14fc0004191805a 0x62a080008a7f) (w 0x13a2a0c549009d 0x153402745478a8e 0x15262ca856a809f 0x16222a6c5970ad9))) (q (q (w 0x164c2ab456b8b2e 0x14fe2c9853e8aaf 0x22a0c5910a81 0x15dc02740018aee) (w 0xd601a8014809f 0x5203dc07b0029 0xa400a456d8b32 0xde01b80148053)) (q (w 0x5201cc0390029 0x1e400a407780ee 0x15de2ee801480f3 0x522c4c5fb0029) (w 0x179400a45918bde 0x165630080148b27 0x522cbc5e10029 0x17d400a45998bd2)))) (q (q (q (w 0x178630280148bbb 0x522f2c6090029 0x183400a45e98bfe 0x17ae2f580148bdf) (w 0x522f9c5f30029 0x2404140158bf2 0x2e00580828013 0x102006c00d0105)) (q (w 0x8401f40418042 0xce0108032807f 0xa2041c0170ad9 0x167c2bb40298b36) (w 0x15de2e185888adb 0x164a2c4c5b30b21 0x172c2ca45918b4e 0x16562d185968b27))) (q (q (w 0x17722cbc5ab0b31 0x173c2f045998b76 0x17762e985e48b9f 0x17ba2f0c5c70bd1) (w 0x16bc2f545d78bae 0x17a62db85f28bcb 0x14f200ac5bf0029 0x125428545eb82e2)) (q (w 0x5fa2f9c3d70bdf 0x17d611e823b03d2 0x5cc38645f98176 0xe401b84928bf7) (w 0x180602f810a8bff 0x1a2a2fcc00f0bf1 0xca302c649019e 0xca304c0ff064e))))) (q (q (q (q (w 0xb941964033811a 0x1c3609f80dc8c1b 0x1d0e03d80770881 0x10f621f807f0879) (w 0x10fe01280230479 0x11d23bec46708e9 0x1f6e3e387c58972 0x1a123fbc4d1094d)) (q (w 0x11b437d47f9852e 0x1fee1ba830a8df7 0x5920cfc19f0925 0xf3a100c201040a) (w 0xa1411d47fd819e 0xe2c2a847ff8186 0x159405a438b8722 0x43c05885370206))) (q (q (w 0x11ac1f68449012e 0x40e28083b308d2 0x1612400c26f0df1 0xb7c1d848038a7e) (w 0x14dc2a188058812 0x11ac05980ab04de 0x140411987bf08d2 0x144436b4807843e)) (q (w 0xe8428084671013 0x1602405c21f0db6 0xc41b782ff0002 0xb7405583cb0b03) (w 0xfac232846908d6 0x140438883b10eea 0x1c461fc83a3043e 0x15a605a85410ad1)))) (q (q (q (w 0x140423385110dbd 0x1c44371880d843e 0x11f2388c80b0746 0x160419f82db06a2) (w 0x119c152435186de 0xa9636383a50a02 0x1c4610f87110da2 0x202e06482510cd9)) (q (w 0x203e232846b0b01 0x151c19f84bb0bd5 0x89429f85810b0a 0xf2c1b7880f0a02) (w 0xb7c16c8101020a 0xec41f683eb05ba 0x185c33b83f90746 0x195433c85a90bce))) (q (q (w 0x15822f5c7110cea 0x140408382210a7e 0xf2c1e6880f025e 0xc3416c80b30156) (w 0xec43ba83ed07d6 0x1a741fc83a30f96 0x1a6c2d885ed0cde 0x1402083c5eb0d3e)) (q (w 0x2c2bb4221843e 0x1586313800d0012 0x19e22d8c4670a01 0x1f1a2f5c6e3101a) (w 0x21c22645ed8a22 0x125428246278116 0x1aca3e5c3d70e23 0x1444348480d8a22)))))) (q (q (q (q (q (w 0x204e288864e9023 0x204240ac3db0a11 0x94440a88130f0e 0xe941e680c908ce) (w 0x32c40087be9023 0x194c1e6880184ba 0x182c31b85d5102a 0xe94234846b1022)) (q (w 0x14041fd83ff02e6 0xd42408c21f074a 0xc42e481051006 0xf2c1e683ed07d6) (w 0x11ac2348465074a 0x2044280835188ce 0x200e10f83a502e6 0x204623385110ccd))) (q (q (w 0x87c401866b0a02 0x41437c4803874a 0x119c288867c820b 0xf34111880a902f) (w 0x200c34088170a02 0x20544094803874a 0xc42e4880108ce 0xfec1e583cd0c4e)) (q (w 0x11a41d2835107fe 0x1404408817308d6 0x7d2405c3a5043e 0x151c10584e1038e) (w 0xbd417b853f0aa6 0xf5c0c280cd0ce6 0x19f428482530c7a 0x179c2d48511102a)))) (q (q (q (w 0xfec0fac0c90c2e 0x4040fa420b87fe 0xfac22383ed069a 0x88c113866d0416) (w 0x14041e583cd044a 0xe944058655102e 0x205432941f5852a 0xffc1fd88010417)) (q (w 0xf34234846b06a2 0x19ac10f81730a02 0x1a0430586370baa 0xe942f5880303ea) (w 0x89e0b9877883eb 0x19dc36d85110dae 0x11220fac1f50cc2 0x144437540e381c6))) (q (q (w 0x14021a8c467069b 0x154e10f84e1874a 0x1bbc33f83510db2 0x41e12f810703ea) (w 0x1b020fac20f09ed 0xdfc17643518a22 0x200623685008bd7 0x8ba401c3930d81)) (q (w 0x111a405c26f02de 0xfee1fd8811871a 0x8ca227c0b5089d 0x10da3c8c4790f22) (w 0x205e25888138726 0x14fa404c8090db5 0x10244084819875a 0x202e10f880a9037))))) (q (q (q (q (w 0x6ca403c173100d 0x50c07582bd0412 0x13c2c6841881d7 0x112422683530367) (w 0x143a1a9c5d50c6e 0x194c1ed83c50c12 0x19ac31c814301d6 0x9c41378353014e)) (q (w 0x87c3df823304da 0x19ac36886b702e6 0x3ac12e820a81d7 0xfa428986d10cd6) (w 0x5cc3df40eb820e 0x8ce0b9847c8417 0xd4e25f839109e1 0xc5a2c6c5170dd9))) (q (q (w 0x25c08446098076 0x6c42a681cd04ce 0x3400480368363 0x3ac28986ee84cf) (w 0xe841e640eb820e 0x13c4107838a8a9b 0xf8c388481d89e6 0x208626986b2903f)) (q (w 0xec2411c2dd08f9 0x1baa396c2dd0e5a 0xb741da482588ce 0x20a62898106904f) (w 0x175431b860b100d 0x1b12403c66b0742 0x14241f183a1104e 0x8b640386ef045a)))) (q (q (q (w 0x102429f84c10a8d 0x1cb423e846b08d2 0x175431b860b0a02 0x8d405980ab05ba) (w 0xf8c1d086c502e6 0x1bbc116821f0a12 0x2c4399422d8cd6 0x194c399c17304ba)) (q (w 0x3ac414866b045a 0x8b626986de81d7 0x41c07585130dc5 0x7c623581f081d7) (w 0x1a02403c4d30cf9 0x3ae08380eb0a26 0x1b84083c40b0f31 0x1d9428b86de9053))) (q (q (w 0x41e075810704e6 0x422415c4c70df9 0x8c42a080970ac6 0xf32416c21f1016) (w 0x177a04dc3a90136 0x20aa2efc5f7102a 0x20ae3cc8523081e 0x2d400d83a90fa5)) (q (w 0x15042b386f50ab2 0x5cc26382350dfa 0x97431986070ba2 0x20be1c3844c8c0f) (w 0x20c62b386f5016a 0x181a0b7c16f0469 0x1e643f88523081e 0xa6414d821f04e6)))))))) (q (q (q (q (q (q (q (w 0x3ac08385fb0c0f 0xea406a83ce9067 0x2d422687d306da 0x1bf42ad85670dea) (w 0x1fc4291840f098e 0xa6414d82730f32 0xa5c31185bd0bbe 0x20c206ac5fb04ba)) (q (w 0x148c20784c70dfa 0xa6c13987990fe2 0x19142d0860f0532 0x177c28483db07ae) (w 0x17ec41980d504ba 0xf3a06ac10701d6 0xe1c118831501ca 0x9cc41540e585ee))) (q (q (w 0x2b42adc5a50c26 0x87c13980e50dea 0xf3a072c5e30c26 0xbdc1c3831501d2) (w 0x183e207881081d3 0x184c074855b0de9 0x197407287f10bc6 0x142440a83d70c76)) (q (w 0xa6406a865f0cd2 0x35608380eb0536 0xf3c1e682c90a7d 0x42411a812f02d2) (w 0x15742ac809b0036 0x3962a185410a8e 0x148c132840f098e 0x17ec12e87990fe2)))) (q (q (q (w 0x9cc2de86230bee 0x732074c3e9043e 0x20b42b8806b0966 0x98c0b486270a96) (w 0x202c38b87bf04ca 0x9cc3cc8523081e 0x1ae1f487f1043e 0x6a097c00b0bb9)) (q (w 0x155c0b98235012e 0x6e2e886330a8e 0xf6c31385a101c9 0x76c00d85df0a12) (w 0x1e643f88523081e 0x98c1f4821f04e6 0x3a4035825d04ca 0x1642035c21f04e6))) (q (q (w 0x4ac39e40978016 0xf5c32e809b0212 0x15042b186690a12 0x994131840f03b6) (w 0x16943cc87f10a46 0x354035865f0c26 0xfa410f80eb04e6 0x15042c5406b820e)) (q (w 0x202c05680d5882e 0x9cc3cc852306ae 0x1b8440a864b043e 0x2b636486290b8a) (w 0x97437088150c95 0x992056c6c9015a 0x2b433140e58222 0x41c1f480eb00d6))))) (q (q (q (q (w 0xe1c17b831480d7 0x13c2ec8000815b 0x1e62000c33f0b0e 0x17ec07540e987fa) (w 0x198c0748660820f 0x1ac07581070223 0x4ae20587e4820f 0x205432443878f32)) (q (w 0x1b242018798882f 0x1b4c370864b102a 0x1b6420b83868a97 0x3ac12e854b01d2) (w 0x3ac088810700d6 0x2c2cb406b80d6 0x3a630c8009001a 0x19e4083c40b035d))) (q (q (w 0x9d426385228223 0x105e035867e870f 0x14241eb877f0ce5 0xa6c14c86f4898f) (w 0x7d626e81f48a97 0x26c05b45598726 0x3340a2813101da 0x155c2a585590dea)) (q (w 0x2b41c386fd0a8e 0x14241eb86730076 0x179c2d488150c7a 0x98a04dc6750c2e) (w 0x2de13a852303b6 0x131c20784110135 0x19d433c8655082e 0x1ae03580eb0222)))) (q (q (q (w 0x1bf204dc0a70f11 0x9c43ab40eb86a6 0x73413440ed843e 0x87c138858e8223) (w 0x73604d83c28263 0x1bf405a838d0899 0x18241aa844683b7 0x5cc2328790871b)) (q (w 0x113e1c5844e882f 0x6ca263c10107d9 0x45422641b386ae 0xf1a08ac3930efe) (w 0x111c16a83f70136 0x155e12e83930c12 0x14440b987790dd5 0xffe1ff84c68ab3))) (q (q (w 0x131e37785590cd1 0x181a2acc5fb0cd1 0x19a42ac86e1075e 0x6c132455b898e) (w 0x1fc4207855b016e 0xebc139821f0f32 0x131c2ac86e104ba 0x20a4367401b8cd2)) (q (w 0xbaa00dc4c70036 0x1b12132c2cd0632 0x1ba437e85f3071a 0xe2c26d84d50a96) (w 0x18dc30582990536 0x20740d98446871b 0xebc076838b071a 0x87c38b82990536)))))) (q (q (q (q (q (w 0x3b631b860b1016 0x17cc362811503b5 0x152c03786e90aca 0xa6414d84db09aa) (w 0x20720edc6370c16 0x1c5c098838d8366 0x6c2098c80b043e 0x9b411887bf02d2)) (q (w 0x50c37e82b5096a 0x13dc22585670412 0x1c5c1c5844f103a 0x82a0b4c80b043e) (w 0x76c098816904e2 0xa541f483af01da 0x87c38b82990536 0x1adc31b860b1016))) (q (q (w 0x5ba076c01b0a26 0x1b12098c21f04de 0x17cc20c81698efe 0x1ba4025804d0ad6) (w 0x136c26a81db0a96 0x18dc30583e9075e 0x29c098404b8baa 0xebc1fb838d0786)) (q (w 0x3ac2b3404d87d2 0x175431b860b089e 0x130427940eb84ba 0x13407541318422) (w 0xf6c2ea86370c16 0x136098825d0ca6 0x1b142f9871b0dd1 0xf1422582d50726)))) (q (q (q (w 0x8d405381170226 0xf6c10f804d04e2 0x12c0b9825d0ca6 0xa64076825d0a26) (w 0x1632025c01b0536 0x9740e6404d89a6 0x17cc20b86e881d7 0x97407583f702d2)) (q (w 0x15e41d4853681d7 0x11e4160818705c2 0x1cec1a987370a02 0xc342f986e908ca) (w 0x3b62ea860b075e 0x13c40d9827101c9 0x3b436283930efe 0x87c026813102e6))) (q (q (w 0x175431b83e9075e 0x12e00d804b0a26 0x1542072c3730735 0x11341fd80ed828a) (w 0x5cc3bc880c8227 0x1ac00d852d022f 0x5161d284328263 0x3ae10f83d701d5)) (q (w 0x87c07585570d89 0x17cc0a286e881d7 0x12c098821f0db6 0x3243a241458036) (w 0xe4c1d283cd089a 0xf6c0a280330d8a 0x1b6c00d80eb0ca6 0x17ba025c04b0262))))) (q (q (q (q (w 0xfe408140eb87c6 0x16d42f881038746 0x144c10f86ab0d5a 0xe841e541318a5a) (w 0x11941d08500828b 0x5a610f80eb0dd2 0x1bf4418812d0a99 0x1134206820f0422)) (q (w 0xe4c3bf881b09ee 0x194c02681690d8a 0x175431b860b0e66 0x13408186da809b) (w 0x1b442ea860b043e 0x6c035804b0262 0x19ac296865a8097 0x12e00d806b0096))) (q (q (w 0x12c026c2730e81 0x84426284f28097 0x4c629686ae8207 0x12c098804d0dc5) (w 0x19fc00dc01b00d6 0xb3c1ad82ea8263 0x11c40c3848282d3 0x4c4296867082df)) (q (w 0x1ae00d806b0d02 0x38e3ba80e30a99 0xbcc2f981450ce9 0x135433d84950916) (w 0x41c33a41b1899e 0x6b429e41b38be6 0x15320d6c737097a 0x6b433d41cd8f6e)))) (q (q (q (w 0x6c633981b10366 0x1dfc1fe85170ced 0x113420880ec8367 0x76e1c9877f0c1e) (w 0x6c426981b30cf9 0x6c41c987ad0cf2 0x6c09886790caa 0x9dc292406b80d6)) (q (w 0x130c29041318822 0x4c42a181b1881e 0x12fc11941b3870e 0x144c2e1420b85be) (w 0x8d616e875e8463 0x9c6045808909ed 0x14c414ac3dd0a11 0xa6e1e985088533))) (q (q (w 0xb0605882dd0e55 0x1b321b9c5310a11 0xf4c113864f0e9e 0x87c288837307c2) (w 0x1b4416086c48717 0xf841e983dd0ca6 0x131c035838b06e6 0xb0408b86b68583)) (q (w 0xb0620d83c2822f 0x16c21c5c52b0a11 0xe2c1e9865f0742 0x19ac10f85110cce) (w 0x13403584c7022e 0xe362988814822f 0xfb21fdc2f70795 0x54407f44118746))))))) (q (q (q (q (q (q (w 0x112e064854c882f 0x113e005800d0069 0x84a238c19d0379 0x7841aa81f30232) (w 0x1484291827109e6 0x11d40778737035a 0x135423284bd0a7a 0x2c00485e081df)) (q (w 0xd3c17041198c56 0x7861668308835b 0x7ce146828f00c5 0x1dba109c0c10475) (w 0xe843c3417582ea 0xa3e1d08784851b 0x39619880e50669 0xc26013802100b6))) (q (q (w 0x3fc07d813502a9 0x12fe0778592896b 0x12542e544c7892e 0x152e1e987cc8a7b) (w 0x1172263c4c7022d 0x1be22abc45f0a06 0x86a2acc46908d6 0x940de81c103f2)) (q (w 0x14da2adc0590042 0x1c2a2b1c46908d6 0x166c00b820b0ab2 0x11da00bc1730b3e) (w 0x11cc1d8416b82d6 0xf1a105c5210a02 0x1f0400a44738842 0x1400183f70816)))) (q (q (q (w 0xa7c12a4559800e 0x10fc2d542558332 0x94143823e8acb 0x15d413d423f8046) (w 0x34c1e6427b8a82 0x15ae161833c81a7 0x10fc2cb85590f31 0x1c00280030b8e)) (q (w 0xf8420b45718b66 0x8412c85a30ba6 0x8420b45758046 0xc26344178046) (w 0x14341148007000a 0x1c042ca44c78a62 0xc263858787c2 0xa5c1118007000a))) (q (q (w 0x1400185dd0aea 0x16bc2b88565000e 0xc2c344c78b66 0xa5c1118007000a) (w 0x165c2ba871f0b66 0x140018007047e 0x3ec0a580de8acb 0x8c010800301fe)) (q (w 0xa5c11187008ae3 0x8c42eb45758b66 0xc0028007098e 0x161e1fc828e8463) (w 0xf8c1ed85bb0b7e 0x171c11885a30ae2 0x1c26385d70aca 0x8c62d78003000a))))) (q (q (q (q (w 0x165c11882590ae9 0x131c2eb85af047e 0x17740018005000e 0x8c600380050006) (w 0x8e013802308e5 0x171a013c5150bad 0x69424944738ab2 0x131e2698708834b)) (q (w 0x6f40c280cf0491 0x8740108025092e 0x2c43c4455984b2 0x15642c8821d04b2) (w 0x1cfc2cb80ef0b96 0x1c01282310ba6 0x15662d780050006 0xc2429ec0ef0a79))) (q (q (w 0x105a184c3e3082e 0x102c2e3841787c2 0x12f423a84fb0f0a 0x168c18485bb05ba) (w 0x10d22acc5d30ab2 0x152c02b805b0a36 0x156400a87c10a3e 0xc00382310ba6)) (q (w 0xc1188027000a 0x142a02bc007000a 0x4d406f405b892e 0x10d628885ce8463) (w 0x37202bc0570b6d 0x80c0d3454b81ea 0x15960fd821a8ab3 0x84012849708e1)))) (q (q (q (w 0x12c421a402180ae 0xb74012c5d708ea 0x119424d85bb0f56 0xc00280210b26) (w 0x1c642eb4435800e 0x10d42c9855b01de 0x1c00280030faa 0x16ea238c0570ba6)) (q (w 0x171c184840b0e5a 0x12c2c48027082e 0x17a42d184170b8e 0x11c42c8825d02e6) (w 0x1c2e9843f0b2e 0x6a013c0050006 0x164412e85a3082e 0x165c2968507086a))) (q (q (w 0x140018007087e 0x173c28b85768097 0x9cc3cc87650806 0xa742d9804b0bae) (w 0x174c21f859700ae 0x9c0028003000e 0xf6c3e640278b6e 0x14b407785d68097)) (q (w 0xc2600380050006 0x175c01187ef0aed 0xf5c2dd82f901de 0x1400180070f9a) (w 0x169c011c0210b26 0x165c025859504ba 0x1c0028003087e 0xc01380150bba)))))) (q (q (q (q (q (w 0x141a013c007000a 0x842c983098612 0x10d600380050006 0x143415d81350a95) (w 0x11cc0d744718006 0x68c10c84710a62 0x16418485cb049e 0x17ec2c48735053a)) (q (w 0x165c21a8591004e 0x1c642eb8057087e 0xc00280070b6e 0x13f438543098ba6) (w 0x9221ac1730f12 0x842c984650f56 0xb7421a85a7004b 0x14c414d85bf0162))) (q (q (w 0x105c2ca843f0b2e 0x16ec0038003000a 0xc0038024882f 0x5a012c2dd000a) (w 0x8cc05980ab0982 0x942c882dd086a 0xc003843f0b2e 0xc0114017800a)) (q (w 0x372011c007000a 0x93c12980258542 0xaea055c0570006 0x93403e81350432) (w 0x15c02c800301ba 0x1cd400d85b28167 0x140c01180ab0166 0x5c00a804b0f9a)))) (q (q (q (w 0xc21f8597082e 0x9c02b8007000a 0x177418485bb0b6e 0x5e00380050006) (w 0x2ac2c480b30e69 0x14b428483e3022e 0x5c02b85d30936 0xc003823f0b2e)) (q (w 0x1772011c5b7000a 0xc2eb80230e32 0x8e2db8007000a 0x11c429887690b8d) (w 0x1cd412781a30432 0x16fc2fd8589053a 0x10fc29e85f30b2e 0x12f407785cb0ba6))) (q (q (w 0x1c00280030b22 0x16dc013805700b2 0x12fa00bc023002e 0x1c00280030042) (w 0x1400180170bba 0x1492001c023000e 0xe943a84005880e 0x5e1ee8504800f)) (q (w 0x10d2010c5310535 0xf7438840238162 0x12e14e87d4804f 0x164a02bc0cd0799) (w 0x16626784d50bfe 0xaa2055c1210475 0xa1c15b40b38a2a 0x2ae14380aa8347))))) (q (q (q (q (w 0x68c03b80790165 0xdc01a82530006 0x141c2ee40b38006 0x8e40f282190372) (w 0x2cc143800300f2 0x16600180588167 0x17720d1c1e3039d 0x42a059c0b30a5a)) (q (w 0x102c3f6423f823e 0x14843f882c5081e 0xc03142c58a02 0xa26001828880c7) (w 0x10b2184c0030f9d 0xc218440f8006 0x10b600185fe882f 0xda01cc0030071))) (q (q (w 0xc03d40378006 0xd6001803480f7 0x1d0a03bc00300ed 0xc03c44318006) (w 0x99e001826680f3 0x7ca21ac003089d 0x2340dd40038006 0x1024223408d8122)) (q (w 0x242ca41f38722 0xe46308800b001a 0x102600f801d08f9 0x146c099811b0215) (w 0xeac40c411b87ea 0xd9c09480628757 0x130c13b8542887f 0x942227c5210a4a)))) (q (q (q (w 0x129a238c2530ab2 0x1c9c11c44738962 0x9ac15a851903ee 0x17411d811d0242) (w 0x3bc31c41f7853a 0xccc0f08334897f 0xcd606083c283c3 0x186a261c1850921)) (q (w 0x141610e821f0f2a 0x14f631887590eed 0x11d22a5c4030a41 0x12e423b4559897a) (w 0x8f405083088ab7 0xfbe20e83ee8ae3 0x117c03880750885 0x144c1f78093011e))) (q (q (w 0x1e5415d40938ee2 0x2440478749022e 0x1d4039807101d2 0xaf4136874087df) (w 0x1e9c048808f0c3e 0x1582049c0930c72 0x59c11c441d8a2e 0x11dc2bac26d0887)) (q (w 0x162625c84670eca 0x119428485110a79 0x187c07786390a5a 0x9fc08b861c8a7b) (w 0x3a4048808f057a 0x1d403980710e1e 0x18b430f852d0e52 0x41c31c427f8a7a))))))))) (q (q (q (q (q (q (q (q (w 0x9fe049862b04fe 0x14f613f85f30c49 0x18b4077871f0c71 0x189430f83d70a7a) (w 0x14b425f453d84fe 0x163628484bf8c3e 0x6a42b9808d0f19 0x23631680730c36)) (q (w 0xfd428083a50ac1 0x1cd415d810b0a0a 0x4c1678183011a 0x3a406283c705d6) (w 0x1cc029805100aa 0x11043d98091011e 0x374049861100ea 0x94a046c3db00e2))) (q (q (w 0xaf413e82a90f6a 0x23c03980710576 0x1c406e808d0122 0x18b431082f907b6) (w 0x144414982bc811b 0xbac1e380bb0a32 0x16343c1808d0022 0x1543168465097e)) (q (w 0x244047805300a2 0x9fc31287b30c3e 0xe4c18a40518a7a 0x188439486150076) (w 0xf6c30880510a7a 0x9fc31280930c56 0xff420e878280a7 0x14c29686390efe)))) (q (q (q (w 0x187c039807100ea 0x24c315853d0c42 0x12f4267875a80a7 0x14b428186390916) (w 0x188430f80930c56 0x9b411740558a7a 0xfbc30d821d057a 0x1ca430a817304ba)) (q (w 0x3a402982f300aa 0x23c039807100ea 0x1844028861f0122 0x14e13f862507b6) (w 0x1dfc28b83fd0ac1 0x1884039807100ea 0x18e4049862b0a7a 0x1e0c30f80530e1e))) (q (q (w 0x1db40ee81da80a7 0x1d6c26d84dd0a46 0x18ac2ed80850b3a 0x184429686390126) (w 0x12f413f86250f3a 0x188430f852d0c72 0x6c3d440558a7a 0x3a4049850b092e)) (q (w 0x18c403a807300e2 0x18e425e875b09a6 0x14c284852d00aa 0x187c049862b00a2) (w 0x6e31a853d0c42 0xc22028c21d0491 0x1fca029c00f02be 0x148a02ac3d90182))))) (q (q (q (q (w 0x30411e407184e6 0x1d61fe844680e7 0x99a042c54d0da1 0x6c392408d8016) (w 0x34005842c811f 0x17a2048c01b0012 0x6c0058009001a 0x2400685928127)) (q (w 0x68a062c01b0016 0xb0c0d6416182c2 0x6b6165880e8347 0x11ca0eec2c70b01) (w 0x21c2aa422f88ce 0x9261148116810f 0x13aa08bc1ab022d 0x5d2133c4e90102))) (q (q (w 0x12943ed41758976 0xb0e114811684ff 0x232165c12b0a41 0xfbe102808d8036) (w 0x70220ec03d037d 0x4f43824473807a 0xccc1af82ee8977 0x242eb44bf8662)) (q (w 0x13a600d800b001a 0xe6a275c199049d 0x1b4a282c37106b2 0x4ae09586c90806) (w 0x10d600d80090869 0x19b229ec1730cb1 0x1f122aac66f0446 0x65c0de456188ce)))) (q (q (q (w 0x608780008ae7 0x1e12087c06b0cdd 0x16362ac858189f6 0x92e14b82230495) (w 0xc4222fc14108bd 0x372188c38f05b6 0x204176838f8022 0x10a4031458f80fa)) (q (w 0x1232214c01b084a 0x6c12984910976 0x6c00680968977 0x164e205833a812f) (w 0x16560f681eb0481 0x4a60f481290521 0x165e1be83810ee5 0x4be00d800d025d))) (q (q (w 0x84a2adc4670ab5 0x107c031459b8246 0x123a211c01b0846 0x24006800b0072) (w 0x18a2cec01b011a 0x6c02040638036 0xfe00d803e8083 0x103a144c01b0511)) (q (w 0x6c20b440f8036 0x3600d800c882f 0x2a004c01b0011 0x6c001400b8036) (w 0x6e00d843e8007 0x12a221fc29d049d 0x1242130c50104c2 0x8e22cfc48d0bd6)))))) (q (q (q (q (q (w 0x125438c45a182f2 0x16961fc84468b47 0x169e24d83d70a15 0x141c28483e30941) (w 0x16be05f80628b57 0xa16142828300c5 0x16ce1ea84290785 0x5fa2dbc1e50431)) (q (w 0x16ee18480c700ba 0x6fc0de81e50435 0x49e09380c68437 0xd041c1835f05a5) (w 0x139c27284348683 0x16fe21a825289cf 0x170e150808f053e 0x1f520e9c21703a5))) (q (q (w 0x8540dd45c78976 0xf1c07983be8b97 0x40608081048ba7 0x15ca082c17d0481) (w 0xd64169457382f2 0x118a1acc2e3065e 0xa4a2ecc35f06c6 0xec2149c05f00c2)) (q (w 0x1d7c37645db8816 0x1b3c2ed86e08bbb 0x177e3ae86ec8bb7 0x178637681490dd1) (w 0x1b122f1c7c70ab1 0x17a62f185e18bc2 0x9fe375827f0ddd 0x158637585610ddd)))) (q (q (q (w 0x9fa2f5c7c708f1 0xfd213fc5170a26 0xaa416a827f0b2e 0x4c177805f0216) (w 0x20403f84cb001e 0x15642ef427f8a36 0x144c2f7c7c70bbf 0x9fc2f8c4950a2e)) (q (w 0x9fe00982d50086 0x8e22fbc3a10d35 0x11b436545fb850a 0xabc22e45ff8d9a) (w 0x52433942af88b6 0x196222dc67b0cfa 0x1c625e80710466 0x145c28985970bd1))) (q (q (w 0x17c1ad810b07ea 0x4c00782d505d6 0x1fc28d80810552 0x5940e981ba86b7) (w 0x181e03586a683a7 0xfd2307c11d0215 0x165e3b9859706f6 0x17ec061817b00c5)) (q (w 0x5dc2d780dc8c23 0x3c0ca825303a6 0x1ac07786a082ef 0x842d7c60703a7) (w 0x18442898177093e 0xf0c30785970786 0xa9c040807f001e 0x145c03f80810552))))) (q (q (q (q (w 0xc8c193831905d2 0x5de28d827f06b6 0x2c04781ff02c9 0x50409d83f483ff) (w 0x17aa0ffc1ff04ff 0x45c33f435b82ce 0x12f425886ec893f 0x4c176819e8b2f)) (q (w 0x67a2f5c177040e 0x17ae10385eb0632 0x151416a835b03fd 0x7fe28b85eb02ee) (w 0x4ec1fa85170a89 0x7fc00545eb8282 0x7ba0bbc1770bd6 0xb3402141ff82f6))) (q (q (w 0x18414846078632 0x46c22e461180be 0xc841af82f08c27 0xbc400886008643) (w 0x1ac34b46158086 0x186e29a85088c33 0x177a30ec0a504a5 0x1f1c28985df85aa)) (q (w 0x181c10182070926 0x37430780fe8c3f 0xe842ed4621814a 0x183a2edc6cf0dde) (w 0x164c370460f8146 0x10e436786eb0dde 0x164c04785be8b27 0x43a2c9c1410552)))) (q (q (q (w 0x1c43a0826d0472 0x17742f7849702fe 0xbc400680610872 0x5dc2c982d50086) (w 0x187c26583f50282 0xb541fa85930be2 0xbba038c61f0996 0x43e00680090c02)) (q (w 0x94c052811b0c41 0x4ec1548267090e 0xc9c087838307e6 0x4ec1f986150646) (w 0xc8430384cb00e2 0x173a038c5130c3e 0x43e00680090ebe 0x7ba09dc4970349))) (q (q (w 0x146c03841418302 0x1bb426f86e880e3 0xb3430e80388303 0x3720d2c49d0926) (w 0xf6c12981ef814a 0xfce16682ec85df 0xc8c15182ef0349 0x12741f98492834b)) (q (w 0x8f226fc3230547 0xbb4149849306b6 0x47c085801105d6 0xf6c281874d057a) (w 0xf0c19182d509be 0xa4e2a283f50c1e 0x69414983d30545 0xfd430783c30646))))))) (q (q (q (q (q (q (w 0x81c10181fb0a8a 0x1c40bb808100fa 0xa4e03f85ea834b 0xfca151c0810881) (w 0x124c2f143198632 0xc6416a835b8bba 0xa9c10382030102 0xa8c15444df8526)) (q (w 0xfd430783c28547 0x16fe16a85608b27 0x121c1c1835f073d 0x164c177808d0912) (w 0x16fc24a816907ea 0x11c2177c29f0526 0xbbc2f744878142 0xdc415742ef85aa))) (q (q (w 0xabe14985930a8a 0xfd40f787210939 0xc8c1ea84a302d2 0xa4c1778021055e) (w 0x1ac29e866e83df 0x11f40b38239055f 0x10c2177c597092e 0x17a4172849b090e)) (q (w 0xf0c28482ab05de 0xbbe0f782d50ac2 0x11f40b3823d055d 0x125c2f442af8b2e) (w 0xeec2b082af06e3 0xabe16a82ef0646 0x7bc1578439021d 0x43e14982d5053e)))) (q (q (q (w 0x16fa0f7c2930546 0xaa40d281ef0042 0xa4c0bb84df021e 0x1c628d851300e2) (w 0x43e2fb87870c81 0x1b3435c81490d95 0x19ac08b86808293 0x183c1fa41178d4e)) (q (w 0x1a9424f866882ef 0x2462768090834b 0x1b9a0f7c39f0705 0x1c2149c6ef01de) (w 0x1f1c23a40718a2e 0xabe25c86b28547 0xfdc37785970a41 0xbbc24a85ee85df))) (q (q (w 0xb54038836305e2 0x80c1ad42ef8a26 0xbbc21082d5040e 0x80e038836304ca) (w 0xbbc16a84210ac1 0xa1411d426580e2 0x1a8c3ed86a686b7 0xaac0a0438380d6)) (q (w 0x125c28485f5055a 0x4c30d85ef03aa 0xef420d82d505d6 0xbbc1dc84210846) (w 0x994101807106c6 0xe0c1ad861a8283 0x9940a0849b092a 0xef420d836305aa))))) (q (q (q (q (w 0x1c417784210772 0x506139867080e3 0x1902038c51700e1 0x92433a41d5819e) (w 0xe8436842038d36 0x1c628d807084cb 0xbbe26a84d30dc9 0x1a021c1c41b0739)) (q (w 0x4cc2c9439d82e6 0x3ea099c3f508ba 0x8c607f85f90462 0x15521cfc2970d11) (w 0x7fc03b43b98f92 0x30c05d828500c6 0x10ec21c800a83ff 0x67e216819f0c26))) (q (q (w 0x1ada216c7c70bbd 0x121e358843181de 0x19ea244c17d0471 0x127e350849d809a) (w 0x128e27480ef0189 0x16fa26fc40b0db9 0x28401a44e98a2e 0x43e08786828a7b)) (q (w 0x13a22a2c2230d25 0x9cc33a44e98a26 0x47c2a745558d36 0x13dc0ef84f08a9f) (w 0x4fc09c83f483bf 0x1a7c205869a827f 0x29401a45618d4e 0x1a8c124867c8b7f)))) (q (q (q (w 0x137e26f86e88b9f 0xf841b945df8d96 0x1fc1ba85928bc7 0x1fc30743758732) (w 0x17ae12486708733 0x17c616a85170bdd 0x10e2748043092a 0x11f2300c0ef0d61)) (q (w 0x67c03c820102ce 0x10ec04885970176 0xb0428b81330872 0x1df42e7409187a6) (w 0x145c2cb8497033f 0x10e418c80910403 0x5a4175835f0266 0xe0c1e985f1092a))) (q (q (w 0x246274804305aa 0x24427483230c35 0xad40ff81528267 0x18c11c81e303ca) (w 0x1c41e183350186 0xba414283230122 0x128a0b4c1330086 0x79603c807b00ee)) (q (w 0xef4211824102f6 0x126c14285f902d2 0x4cc02182e909d2 0x244274849b0b5e) (w 0x10c28b85e88087 0xeec11d404385aa 0x5a609f80dc8267 0x7fe3a0857508f9)))))) (q (q (q (q (q (w 0x1b1437688130dc5 0x145c2cb81ff0583 0x67a0ffc49505aa 0x7fc28b819f8b2e) (w 0xb540488043092e 0x1b32021c51309d2 0xf8418440918816 0xc2613e821283ff)) (q (w 0x19aa021c51b0085 0x134c2794319873a 0xe761d088008707 0x9422bac28d0c85) (w 0x119c37645e98e1a 0x17a640a85e88bf3 0x8ce3be82330ccd 0x8ce119877d0cf9))) (q (q (w 0xb34009813b0859 0x24604886de885b 0x102e346840b0d11 0x10e621c843b0019) (w 0x13b221dc23b0c31 0x204c34f46078702 0x165c03585cf0d32 0x140c0b483350c27)) (q (w 0x128409d85e904a2 0xb5417283710c0e 0xb3416780130022 0x5fc3b045e98872) (w 0x165c178861300c2 0x93a2eec2d50bba 0x177424a81a7834e 0x17ba216c013085a)))) (q (q (q (w 0x17a421685dd892e 0x10e616a84390c0e 0x80435b85890d65 0x125c24345e98942) (w 0xb5414d85310bd2 0x1f4040844105ca 0x7fc1b945e98872 0x8e4100419f833e)) (q (w 0x12840bf819f0c22 0x125c151419f80c2 0x165c16a82f1033e 0x12541b98486833f) (w 0x4c008819f0646 0x165c160419f8bd2 0x1f40cf844083ff 0x13a403884390102))) (q (q (w 0x67e28d80430a2e 0x8061e9837508b9 0x164c281854f0875 0xfd4085860f047e) (w 0x4ee128813a8217 0x1fc03e813f09da 0x8ea085c4a10216 0x42a11fc60f047e)) (q (w 0xb94173820106e2 0x4408d82cd05aa 0x42e16780130a36 0x46e08d83210aad) (w 0x13b42ee813b0941 0x185403f807d027e 0x1f4216413b85aa 0x125413385af047e))))) (q (q (q (q (w 0x42c08d813b0936 0x144c0cf83f50a36 0xb3c16684e90a2e 0x1c402180110026) (w 0x1c624a82f08087 0x42e36483930d71 0x184a08dc5130be1 0x4c28b851b0bea)) (q (w 0xbac1de84210836 0x13a424a849700e2 0x10e02183630236 0xefc1e380c107cd) (w 0x4ee20d83be80e3 0xf1a097c009025d 0xbe4362413f8846 0x4fe061813e833f))) (q (q (w 0x150a100c46f0901 0x1a5a11fc4150826 0x2ec1e342678ff2 0xb362e182508547) (w 0x156a130c2610ec9 0xf4409d417382e6 0xc401784848277 0xb3e1ab8474805f)) (q (w 0x25a173c36d0901 0xbf424040978012 0x54415e42eb89c6 0xbf617c87fc85e3) (w 0x17ea08cc00d0231 0x13aa190c06302fa 0x3bc368429f853e 0x484091823a8647)))) (q (q (q (w 0x48e0c985ca8243 0x108a0c9c48900c5 0x8ac16243578b2a 0x1eec0dd42c58a46) (w 0x1bec1c181850412 0x144c14941bb8962 0x17602e813e86db 0x1ae209fc1410a45)) (q (w 0x1bb20a0c6cb0f4a 0x85c15a43718122 0xef62ef81ae86eb 0xb3a20ac46d0fed) (w 0x14e431f42cf86aa 0x18a1aac6890cda 0xd2a08fc1e9023e 0xe7c34d442d86f6))) (q (q (w 0x8e40b3870a873f 0x10ee1f085088873 0x8c606083db0461 0x1a52220c1670ecd) (w 0x1176064818504a6 0x135404287370f1e 0x1e2c362446f88ca 0x126c237866a890b)) (q (w 0xdb407786d1090a 0x138e1b986b688df 0x1bea274c53d0be9 0xefa275c253030a) (w 0x178220dc41b07a6 0x12022a7c51701de 0x79416982f305de 0x1f1c1f8823902f6)))))))) (q (q (q (q (q (q (q (w 0x107c21882850846 0x10c1df83c50176 0x12841eb85170992 0x153a0bdc46f06da) (w 0x5ee1b6817b0936 0x79607784850da1 0x45a1f8c7b10d89 0xfc220fc17b01de)) (q (w 0x126c0f2446f81de 0x13220f2c36d083e 0x16bc09d80430a2e 0x7940bd846f0936) (w 0x97431f413b86da 0xef4374417b84ae 0x145c2c486e483cb 0x1d921dec13b0dd2))) (q (q (w 0x19ec28b86e504e6 0x4ec37486a1077a 0xef6283813b8a26 0x8ea20fc5170d45) (w 0x31a237c4ff0e06 0x47a051c0a3023a 0x28c11d823d0c22 0x1cdc111845c823b)) (q (w 0x11941d08501010a 0x47e07786a70da2 0x79222ec58108c1 0x3bc36e411f823e) (w 0x97401144618dc6 0x196432086990047 0xbcc1c2832a84bb 0x120619186ca8657)))) (q (q (q (w 0x47c30085310779 0x14c41f0850e877b 0xef61de86b6890b 0x141a00bc531002d) (w 0x4ec1de84ff8a62 0xf84285411f823e 0x143e1d4876a877b 0x1d6a2a7c2b10381)) (q (w 0x144c08f45578962 0x13640c68482823f 0x1bf42a186f50a6e 0x6e0f6801a831b) (w 0xefa1a7c34f0ad5 0x9c440e44218842 0x7de14081f689b3 0x982140c387089d))) (q (q (w 0x7416242618966 0xb160058014803b 0x24006800b0b31 0x2400682c4889f) (w 0xc8e2898322858b 0x120a2b5c1850e6d 0x2141e582fb0322 0x135434a83a10e2a)) (q (w 0x3bc36885d50c6e 0x165c3b445818a26 0xc8c28984610a2e 0x164e2b582528647) (w 0x160419180850192 0x144c0f240858a26 0x7962328085810a 0x1b2c26f820b0dd1))))) (q (q (q (q (w 0x13ec27e851303ca 0x7e40d44085810a 0x10c20f2c1c1037a 0x1a520fcc6b10a26) (w 0x51c224420b81de 0xbec1004147881a 0xc8e25886908403 0x103635886fb0d65)) (q (w 0x10c635e82350dbd 0xccc198835f0735 0x6660cc81be8737 0x1734301862f0aa1) (w 0x19ec077868089bf 0x165628282d28b03 0x1932105c20b0d1d 0x146c08f459981de))) (q (q (w 0xb1401180e8823f 0x8e1c88097089e 0xda204bc5750d09 0x11b425440e9868a) (w 0xe462cc8652858b 0x124220ec49b0839 0x1242236c2ed006e 0x122a1bfc48d06fe)) (q (w 0x11b21bcc37b06f2 0x11b624b82ed0e0e 0xfbe24883ef0915 0x15d6285831d037d) (w 0x13b22ccc4d30d99 0x816248848b040a 0x14822e5c8230d81 0x1ca22eec6ed06e2)))) (q (q (q (w 0xc1c1a345df8a5a 0xdc01c8490868f 0x17a616e877c8bc3 0x17be23384d3094d) (w 0x1b022f8c2270cb9 0x156c2e5460789a6 0xdf41c0848a8b97 0x25e04b86aa86fb)) (q (w 0xfba1c0c5bb0be9 0x1b021f7c37905a2 0x171a147c4d3051e 0xf5c3ec45bb833a) (w 0x1bc4021850a8b8f 0xcd4060835707b6 0x67410d435787b6 0xb46168848a8437))) (q (q (w 0x1bb2307c75b0d51 0x614189422f845e 0x184e18182d28627 0xd3e0d18583069d) (w 0x160e37684150dd1 0x1b22277c4ef0dd1 0x1d8c34946158eea 0x187623387628c33)) (q (w 0x1aa230fc2350d31 0xb743614621846a 0x187e30f86a28c47 0x12de25b821109e5) (w 0xa020e8c1e303a1 0x1b120f1c387047e 0x12542cb85f90672 0x188c367423f8da2)))))) (q (q (q (q (q (w 0xf6c2cd80fe8673 0xeac06a40ff8186 0x8ac13c85010a8e 0x119c19d8765059e) (w 0x3562ad816d02ea 0x3e20b6c30306b1 0x6f2115c0d70296 0x9e606f8179032a)) (q (w 0x18a167c54d0d9d 0x53c1af8285020a 0xf43f983330662 0x6fc04782b486b3) (w 0xeae040807d042a 0x6fc15a824d0351 0xfe436d41a98756 0x1ce4149424d8256))) (q (q (w 0x188e1f180f30b37 0x1896377812b0a49 0x189421a837d07e9 0x14cc15d4625842a) (w 0x18940df819b0552 0x132c24c826d04fa 0x36405287390476 0xb8c1b180350456)) (q (w 0x3d41ec83df07c6 0x188c24c803d0ae6 0xe54197403581e6 0x6d424840a5860a) (w 0x1dc15a830301b3 0xeac21a80d7027a 0xf42b980f50482 0x6d607986230932)))) (q (q (q (w 0xaa606b816d00ed 0x66e0cd8215037d 0x126401e80350149 0x14cc15e40358c46) (w 0x90215dc2850e72 0xd414282bb01b2 0xf7c1f18435060a 0x12640cd80f301ea)) (q (w 0xa1201ac03d0c46 0xd403f81b50552 0xf431184990ae6 0xa141ba8062806b) (w 0x2f4199833106be 0x52c03b87f30606 0x15cc01a80d7027a 0x37a06bc499007a))) (q (q (w 0xccc05c83770e62 0x35c21a830506b2 0xd401e84990336 0x18c10b81a881af) (w 0x36629e82e3050a 0x10d406f82150331 0x14f406c83310602 0x2e405e80f104f2)) (q (w 0x36606b8035007a 0xd406c855f0b35 0x157c16740d981ae 0xd40a580550192) (w 0xa1c11c403581b2 0x1b6206cc17900ab 0x9341d940df8f42 0x32406f40f18742))))) (q (q (q (q (w 0x35c01a849b06da 0x35e0a787f2806b 0x165419640df817a 0xa1c3a3819305c6) (w 0x2e406f80d90166 0x3ce01e803501f6 0x1b3c1d086190d49 0xadc29685110f8e)) (q (w 0x85418182870a2a 0x52c180800d04aa 0x2e406080d90166 0xd407e803d01f6) (w 0x107439d86e681eb 0xc0c17980f5011e 0x52c180800d042a 0x2e406c80b301fa))) (q (q (w 0x3cc01a803d01f6 0x5e4091800a811f 0x1b8407886ce81b3 0x304053874701e3) (w 0x23c01a803d01f6 0x85c23940f38abe 0xe5403180f582fa 0xf424c83050666)) (q (w 0x30404240df81be 0xd401e874701f6 0x118206fc0f301be 0x50c0f08385089a) (w 0x52c06c80390606 0x2e43a3808f01be 0xd407e803d01f6 0x3c624d80f081e7)))) (q (q (q (w 0xe4181808501e6 0x23c06080a70e8e 0x3f40a580df01b2 0xd401e80fb0172) (w 0x366078839a8073 0x12640cd800d097d 0x52c01e80fb0182 0xe406f803501fa)) (q (w 0x3c404280d881e3 0x30404780df0072 0xf407d8747014e 0x53c07c4039806a) (w 0xa4a01ac035017a 0x1f8a042c03907c6 0x2e4059408f897a 0xc6c282823b05a6))) (q (q (w 0x2f614383df063e 0x144437581bb0dcd 0xe41f1803d010a 0x21424c80f4810b) (w 0xc0c171832e81b3 0x2f439c80b90166 0xf424c85730072 0xd406c8063010a)) (q (w 0x21424c816c8167 0xd406c8063007a 0x133c10484f2817b 0x175c2ce81bf097a) (w 0x2f401bc077006e 0x12642b9819b014a 0x3640318085007a 0xda05ec0b3006a))))))) (q (q (q (q (q (q (w 0x2f424c82e300f6 0xf424c85730336 0xd406c8063010a 0xf642ed40378166) (w 0xe41ef83e30166 0x8ac00480a505aa 0x12640cd80370172 0x21401a80d900c6)) (q (w 0x85c0c14035807a 0xd2a01bc1bf037a 0x11041da403986f2 0x29624b85ba810b) (w 0x149c00182e90791 0x1b42001c2130182 0x4ac36d86e307f2 0x130410684f88167))) (q (q (w 0x21c05a85670dfa 0xe4c08a844d025a 0x1adc20186aa816b 0x2f61d087d68173) (w 0x1b1c36b85e90d75 0x37e16e86c481b3 0x3c636d84b90dad 0x167a079c4670d65)) (q (w 0x102c34a40138026 0x17d4050838081eb 0x5a413f825081f3 0x14c41ee87d881fb) (w 0x1b6c059858c8247 0x3e2095c6c705ba 0x4b612782510342 0x201430480b50a99)))) (q (q (q (w 0xa41d082dd07f6 0x341c9856d0106 0x10620a5c00b0012 0x12f42a087a10b16) (w 0x13c408a8447016a 0x20c01481df06a6 0x2400683930ada 0x240a580590016)) (q (w 0x15a205ac00b001a 0xc4408a882f03be 0x16405a806d05ee 0x241c9856d0106) (w 0x3b205ac00b001a 0x13dc08a844d041e 0x2b430482db03be 0x15b4041802900b2))) (q (q (w 0x2c004800d0726 0x1642014c0b50076 0x34186802908da 0x312014c00b0012) (w 0x1792014c0290f62 0x1194241819104a6 0x10d40468715079a 0x24006856d0106)) (q (w 0x108202cc2010016 0x15dc1eb84a30236 0x241d083a5002a 0x11fc02c800b001a) (w 0x178202cc029089e 0x1640624083892a 0x34014844f0106 0x31426a80090016))))) (q (q (q (q (w 0x2c004800d0106 0x312014c029089e 0xe841ee844f0ea2 0xa408c83d3002a) (w 0x56005800d0012 0x3400580090bc2 0x125c1c08022801b 0xf841ee800d002a)) (q (w 0x464005800907a6 0xdcc08c40098052 0x4bc04980090052 0x2e16e86448013) (w 0xf1a006c4970491 0x8ec1ad801b06ca 0x1b643cd8692802b 0x1e4004401b8ca2))) (q (q (w 0x1ffc190402380f6 0x16628b801a8053 0x145c3f78605079d 0xb4c17984c90b76) (w 0x84c014836506ba 0x8e03b802280f3 0x6a03bc29f0035 0x240a682b50542)) (q (w 0x13241f3851700ee 0xefc18384970372 0x8c30982d300f2 0x8e410980bb02f2) (w 0xd941b3835d0476 0x170c3ea40778052 0x125c2a7850680f3 0x1ec02c84c880f7)))) (q (q (q (w 0x30411b804100f2 0x184c1698015060e 0xa41b2835d0046 0x12ac264401580ee) (w 0x540cb817902ca 0xa41b283670546 0x125c289801a802b 0xae200dc2870426)) (q (w 0x166297814d08be 0x2402c871900e1 0xc1c03c801b0336 0x8c30982d30082) (w 0xa1c11c821302f2 0xd841b382a3002a 0x26014836506ba 0x5634583f90d19))) (q (q (w 0x13b200dc0a10049 0x5fa012c48d06fe 0x134c327405983d6 0x1de090815280e3) (w 0x11c403e813d034d 0x2363bf86be8107 0x24e36280ef0d7d 0x2b628a87630d31)) (q (w 0x6dc15b801b04a5 0xa1c39c82390372 0x1af434383e10d52 0x3241e6401b8a06) (w 0x125c08f80bd04a6 0x504413801a816b 0x8f4053851105de 0x2f42228253036e)))))) (q (q (q (q (q (w 0x125c1e98243023e 0x15c40db80b48037 0x6e1e983e10036 0x2b605e80ad0d0d) (w 0x1f1c21c8287012d 0x47c1f080ad0292 0x6c28887c707a6 0x7140e5401b892e)) (q (w 0xcfc25883830e12 0xdbc29f856f0b0a 0x10441f58271013e 0x1cec280802f02b6) (w 0x7c1d1873709aa 0x25e23282d905be 0x15941038575091d 0x15c409e817d054e))) (q (q (w 0x126c39087d5033a 0x204153409f81d6 0xb9c278407f80fe 0xf7429a408189ae) (w 0x1264056c5070a16 0x316295843a816b 0xae415e81fb0431 0x46606483ce81db)) (q (w 0x14a208dc0c909d5 0x4be14381218a5e 0x118a005c00b0c8d 0x1da0a0c15107be) (w 0x4d6128872f026a 0x52633982350ce9 0x1a6c34485ff0ec5 0x1a443c3864e8297)))) (q (q (q (w 0x53e1d2861c829b 0x56e35d83a30d71 0x1a6a0b2c42b0511 0x1f41f7416d84ba) (w 0x5e61bd84ed085a 0xe60bc82d10071 0x5e6085859909e1 0x5e20bfc8170d31)) (q (w 0xf7402041798fd2 0xa140f385350382 0x144c030817d0472 0x47c02d84970a0e) (w 0x8bc26986ec8307 0x73432941918e82 0x18543a084490da2 0x64419b836907ee))) (q (q (w 0x10419483250992 0xa44031853100f6 0x8f413680a7024a 0x141c289851b0472) (w 0x60c08f805b092e 0x496132876280f7 0x1d042fc81838d2a 0xaac3ea810f821e)) (q (w 0x141c29a851b04da 0x646289811f092e 0x7c0ee87fd0c8d 0x98423d81c90742) (w 0x119c26984c70bde 0x7e2cb85210122 0xc3400f85f90249 0x16c289847f07ca))))) (w 0x47c03d8167012a 0x3f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,144292685089085652270550895188233391587332),(1,77682818935635852498739353),(2,68725584134173),(3,6912958537),(4,8744797139563191902377),(5,954873082366435352),(6,1121524415822520373),(9,1044962120566096035),(10,8265123229802445840438),(11,1121523865665216705),(13,626472924107869597340326600873),(14,20771378177042071702229884386209472528),(15,338960121915933451433731639005083335090231),(16,136904298897601),(17,13020446866),(18,1053969871657091238),(19,1153058409308496073),(20,959378883769442473),(23,6913015815),(25,13423149193),(26,905329640121639065),(27,70124818791601796820517000),(28,1053969871657337035),(31,11275534473),(32,13423018121),(33,129758010237125),(37,1040437629345521833),(38,8389091381),(39,15089778950057228369924),(40,252231819259592726),(41,954862638013374616),(42,139101174407332),(43,5503180825),(44,130303403532450),(45,136904701575337),(46,986405429537317021),(49,13691617436),(53,123157383282747),(55,14351918195407746891782),(56,128653061906456),(57,117110136406169),(58,68725987041360),(59,1008905833139126424),(60,1040444776573755561),(63,113812339941562),(64,59380540915791),(65,1035928530884771999),(66,815198267301724197),(67,23575750731575332442406918),(70,1035937872303890524),(71,8389402715),(72,8634085149369223168093),(73,138553901776968),(75,463921345261641797),(77,671067134360961065),(79,5050891983687900676736241783709865),(81,116558635663509),(82,136904701305001),(85,1139516820744839325),(86,1135044010865926336),(89,1135030266031145053),(90,9298280536463912730793),(91,562984042241605677),(92,1135023667215573083),(94,14631469139),(98,139104932864153),(99,954848893111279762),(105,5503377439),(106,309517352129172953714269405188),(107,65289410719595254026281108),(108,8634058127776492126298),(110,86871620378770),(111,1135017065582338117),(113,53332488658969),(114,70125962651883197200629896),(115,1677910021),(116,71334740911058234872725699),(117,136904701452441),(118,9445602263833010045088),(119,1024103),(120,1135035763588440154),(121,15705047139),(122,9298167936026592124982),(124,7822234731155253559447),(126,66499000662536630106783890),(127,9187437914944326279304),(128,15121510078609214046209153087049875460),(129,68726859079721),(130,846776247359185044),(131,8389402709),(133,1008922878185996369),(135,76170960666813521875632188),(136,6044420523917053431987282521636890),(137,1081710018204156610516576569942370576830087172),(138,6510157853),(139,1135009372759720060),(140,1237062),(141,100612495433751),(142,76170148920002286040866968),(143,136904634491092),(144,9335115474518916210876),(145,1121520015763841193),(147,995412076083191954),(148,9298154414233064259749),(149,9298167939327140249673),(150,69823288358016634351583384),(151,9335115474518916210869),(152,68725986779165),(153,977398230349742261),(154,633901772937215970259500441752),(157,128108541468858),(159,864790092891127867),(160,77379554481075717200683161),(162,696390),(163,53332018438169),(164,954873084245794868),(165,70730646904595100912484434),(166,1053942378564239442),(167,58829979476023),(169,1008894837821505688),(170,1008911880453079196),(173,981901280421765192),(176,102266259726501),(178,1139534415615500477),(180,8117553791811473039506),(181,59380204904483),(182,64080447974966729948741685),(183,60480052076579),(185,68726657818665),(186,7181082669),(187,67103500542403732950990997),(188,1053965472335724628),(189,819738698890780713),(191,900822187236925498),(192,1135035764393869423),(193,9298113876334496989243),(198,1148621781373674685120958898268555015952056324),(200,616564869989694582607674941592),(205,8560329687829772050568),(207,1135017065582485575),(209,1459212463790161989),(210,136351925567656),(214,3652793136153727483908),(215,1024092),(216,8389402701),(217,14315236404482306867204),(229,1342104578082299938),(232,1053937981793280162),(233,8486511182489587089533),(234,837753097467387927),(237,20771155021011575448179024976809082884),(241,14315236397885237100548),(242,70126183859670450447859848),(247,589327166737026156099416948934),(248,1769969080590188548),(249,6510256205),(250,5369094185),(251,869297544702107805),(252,15436832960),(255,1135035763991838844),(256,7382818883),(257,954865387664900180),(258,1053969871657353414),(261,138553901629494),(265,117110606307481),(269,70126220798202291393208456),(272,53881573171253),(275,7181082665),(278,128657893744736),(280,75263491403740715653734536),(281,1053941280126369860),(287,76171514168240766776410236),(292,11274772533),(293,32439284318230),(304,4612181473216848085051),(306,138552693194835),(307,105565600006207),(317,188185324230183448801647394820),(320,14315236401733527797764),(324,139101912703165),(325,8560329682332281020552),(326,5704704025),(327,1053952271417311317),(329,16913465574),(330,140754200305865),(332,136904298799297),(333,140754200305877),(335,106115154436265),(337,990909029164687507),(338,1139530566719930418),(343,128655746375789),(352,9298212978621143810156),(353,3959857193),(354,495455339820146730),(357,981901275388805217),(358,113262651170966),(368,11953868503918762827842),(373,6913015887),(374,113263121064130),(375,15705358447),(376,9445746381770938777753),(382,56629748228121),(383,12027736546106405347394),(388,959372836052836505),(389,123159329751240),(391,954869236425367636),(393,11208024134),(396,1135006073419169829),(401,128655075156022),(405,8560262138234816569415),(410,990910679572979865),(412,136353670561861),(413,8389484636),(416,8781650092016235233475),(419,1040451924338966723),(422,16980574314),(423,3320792278522405650501),(424,139101643554888),(425,7382769741),(426,64079783865149678521303094),(427,1121516718034165913),(440,9298212978621948969053),(441,136904298922177),(444,127558852665547),(446,127558852796623),(449,7248633904),(451,8389091373),(453,139104932864216),(454,1121520016569147545),(455,107212988154007),(456,138553901383704),(460,113811936993429),(462,58830784995378),(463,954865387798429759),(476,102266796671027),(478,136904768757913),(504,138551887888487),(505,113263121064133),(509,5503574089),(511,436899197137412125),(516,884741),(518,128658297061414),(519,139103322218668),(522,59380809392202),(523,139103053717676),(525,1121520016971964612),(527,120409006358586),(529,121510733455532),(532,123709890928812),(536,1053965471529566293),(537,6912884786),(539,7248633936),(540,846776242325332041),(541,140754200305817),(542,15034212570),(543,106115422937254),(545,12617949221),(549,1237077),(557,1053968770065137716),(558,68725651447881),(560,138553901973600),(567,846776241922678835),(568,1035928530884771990),(576,138553901875284),(578,1121523865665151129),(579,16913318080),(580,103366241132713),(590,1035926878731157563),(591,1035930180957216870),(599,15905603620),(602,67707815756635976940814472),(603,60480320544809),(605,1044962119962255526),(609,127558852591655),(612,16913375466),(620,2231332480768244012570899055165444),(623,579387977797812130688010534940),(624,6577414194),(625,1135044010396287100),(627,1076489519061254295),(628,873797844787806359),(631,1135033558256959558),(639,136904768757953),(647,1751945887061426180),(667,14351864145614343290884),(668,414377900465627161),(669,53882177364018),(671,14647012050793696116740),(673,14315015698961427202052),(674,136351656140851),(675,14610163604140780027908),(676,3186987),(677,68726725238869),(678,696342),(680,1582216129875072045039775274549252),(681,53882177151029),(682,7822257255747976593469),(683,60480320970825),(684,8389410884),(685,8389484580),(686,3186971),(687,136903694819497),(688,9298167936026860560442),(689,1751954682080706564),(692,188180185373013794954013704196),(693,1368167),(697,8560329681232299581576),(701,3252549),(703,3187015),(704,138553901613108),(705,9298212981914578288714),(707,53332421550153),(708,12147728491),(711,900829338626359447),(713,12282151015),(715,16913350765),(716,128657088438356),(720,103366241099939),(721,1139547610426187969),(722,53332421550160),(723,136903493492905),(725,1153058409240920217),(726,846776247627620519),(727,9298194964221695262888),(728,7181320242),(729,1013427025690697876),(731,97318457376933),(733,127558852468905),(735,106663500800151),(737,113262651236535),(739,1153058408100339881),(740,188421),(741,8633977015148269445156),(743,1053944579467051114),(745,990909029164458135),(748,9445746394416463519904),(750,9298212978621948985450),(751,1139547610426122409),(753,136904298733721),(757,105565197238331),(758,16980426851),(760,900812291632070709),(761,136904701550793),(762,99517077930132),(763,116560715472954),(764,138554169589859),(765,112163139526820),(768,15436611709),(770,981884784526180375),(771,128656283131976),(774,65289853509024612403929224),(775,900825485973225569),(776,1135019818925662394),(778,1008922871206739988),(781,1135044010329178304),(783,1053952276450418746),(784,109964048556117),(889,99517145047188),(890,14462598659850004201478),(891,1582191371073917402547305542893572),(893,7181492262),(894,14499483139698522718212),(895,3800308533151081578537),(900,7382851626),(905,990910679573176521),(906,6912884815),(908,139104932921537),(909,6912770084),(910,68725987041340),(911,139104932790465),(912,127005875314838),(913,1121523865665339585),(916,140754200354985),(922,106115422937238),(923,843814),(927,106115422920868),(928,1024060),(933,99517010829460),(937,50583239565337),(938,46733808017433),(941,60480388079689),(943,876612),(944,99516809191532),(945,53881573171255),(948,68726725288021),(950,59380138057776),(953,1071983718196240547),(954,6174711828),(957,8560226109437798056007),(958,7248633924),(959,6510313545),(960,6174711876),(962,50583239802953),(963,5503377433),(965,6912909385),(968,65289853013548929068187684),(969,7181492294),(971,7969952806079697199240),(973,6107357209),(975,32439351566358),(976,745494),(977,1237083),(978,7382818889),(983,117110606307475),(984,843849),(988,6577037348),(990,56631359086665),(993,981904030073307208),(995,15705358435),(997,1153058409308397769),(1000,1157531219791372454),(1002,127006345191593),(1006,1044931881915711525),(1007,136902687924377),(1008,954846689523851287),(1009,68726725288027),(1011,130857454854215),(1012,128657088421972),(1013,140754200109225),(1015,745542),(1018,954846689524072503),(1021,123160269299912),(1022,4698071065),(1023,117110941851805),(1024,58830784970802),(1025,1053952271081807953),(1026,53332018872397),(1027,128654940954676),(1028,119855089795162),(1033,59380809343049),(1034,140754200207513),(1035,7181443145),(1039,1153058409308299417),(1040,15705047151),(1041,59379332751396),(1042,16644915299)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471441,get4 s2471441 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471441 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5407a833b0d21 0x15840d7407b8a26 0x144c03d801f0d4e 0x8ec05087210a36) (w 0x81200fc11f0322 0x4741fa837905da 0x11441ee84530a62 0x146c2898011003e)) (q (w 0x47c02d84970a0e 0x1ee1a28038803f 0x8c03d811d07e9 0x114c29880410ae6) (w 0x146c289845107ba 0x47c02d84970a0e 0x8ec136810e812b 0x146c28980a18b76))) (q (q (w 0x28e051811f092e 0x17c06386f30045 0x47c24b803900f6 0xfd409380a08073) (w 0x47c24b851b0146 0xe600f80390a26 0xc7418185730045 0xe41be820507ca)) (q (w 0x125c02d801f012a 0x17dc29c401f823e 0xe6320866f0ac2 0xe413987690cf1) (w 0xe608785970aaa 0x1a5a02fc4ff1041 0x1ca408f407b827e 0x17e40c186a6812b)))) (q (q (q (w 0x146c28980a50072 0x254298801f023e 0xe62988728803f 0xb7404ac0f308e9) (w 0x144c2cb86ab0d52 0x144c00f80b5003e 0x98436f401f823e 0x1da41d0822d0d3e)) (q (w 0x119c2ee40a182f2 0x146c0ff85970142 0x47c24b84850a26 0x47c00f80eb003e) (w 0x1ca41de85348143 0x7c08f84970a26 0xf6c02d401f8142 0x28e06780508143))) (q (q (w 0x1adc157851b00f5 0x4c01b407b8a26 0xa5c28d81d48027 0xde10e824500a2) (w 0x14634888130d0d 0x144c2cb83d7006e 0x18a42fe80d4806f 0xebc01b86df0b8a)) (q (w 0x1d6c33c403787a6 0x191205ac8070ce6 0x14412c864f1026 0x964346405187ae) (w 0x2d401b80510c96 0x144c2cb83d307ae 0xdc1c186ec806f 0x61428985970412))))) (q (q (q (q (w 0x284020807b0026 0x7c02d849707ae 0x165c2fc8476806f 0x1a4402880a2818f) (w 0x156c1e986df0c9e 0xf4c1eb80c7016a 0x7040b385130b2e 0x1ec0098185006e)) (q (w 0x16c1eb80a10082 0x4c0ce8497003e 0xf5c020849700f6 0x4e00f80a100b6) (w 0xde14582ad0fa9 0x9615885ad0049 0x18c1a3830b01d1 0x8ec21180c30776))) (q (q (w 0x1463d7817d0046 0x14413687410581 0x14d40cd80250382 0x141c2b985970992) (w 0xf5c1e980410026 0x144c24b80a100b6 0xe4c1a74013803e 0x1d7c040858309e2)) (q (w 0xfa437481810dda 0x7c012c513075e 0x4c23085970f8e 0x165c29140518a26) (w 0x146028851304da 0x10c03dc3d30a15 0x132400f80510836 0x1ec00f40518a26)))) (q (q (q (w 0x146c1cc83f480f7 0xd1407487fb0616 0xf1c02e802300c6 0x5f421181330546) (w 0x17602084c903ca 0x3f43fd873502ed 0x8c1a280e902d2 0xa421183bb0176)) (q (w 0x17411c817d0476 0x14d428585a706ae 0x7c03d84c90026 0x141c02885a10a26) (w 0x165c3e3802480a3 0x127a012c51308c2 0x24c17787a50a36 0x144012850b07ae))) (q (q (w 0x144c00f801300f6 0xbbc3ad8092804b 0x106c23080518b2e 0x9424d80430a26) (w 0x4c00f85130992 0x1761ed850a804b 0x12d203dc3d70c35 0xeb41ff40818182)) (q (w 0x152429b804f0396 0x1c7a027c5790afa 0xcc11840a387b6 0x30e0fd85b6816b) (w 0xae2063c20f09e5 0x194a061c2bd0186 0x3ce34a80e98f0e 0x190c32d825b0d09)))))) (q (q (q (q (q (w 0x1b6c00386c481eb 0x1ec435d40fd8dd2 0x37208ec6d5021f 0x3c08640dd801e) (w 0x46008810c801f 0x27a011c0bb0045 0xbc0c6409f8b4e 0x2ee1c986e2805f)) (q (w 0x43626081711045 0x1c7a092c78b0d31 0x49434d412787c6 0x49635086970532) (w 0xe8c099c0970761 0x1a6c350816987f2 0x47c34e81250d3e 0x1a641eb8508824b))) (q (q (w 0x144435184b10eb6 0x135409286970a5a 0x5de35080ef0d4e 0x49434b83d30e3d) (w 0x3bc35381770d3e 0x144c34e41258d42 0x1a5c298802682ef 0x1a7c27f869682f3)) (q (w 0x5b42f186968303 0x19bc0c08497092a 0x5b634f83af024a 0x100c34e85170c3d) (w 0x1a8c23384388303 0x6043538511050e 0x5e40b686990d2e 0x15820b6c1250d3e)))) (q (q (q (w 0x5b422283f902ee 0x12cc409416d875e 0xff434e841f02ef 0x4920bcc6990d3e) (w 0x5e40b6869b0be6 0x14440bf86a282f3 0x1f2c0bc86a70d3e 0x1a5c0bc86a70a5a)) (q (w 0x5e60b6869b024a 0x5b60b6869b0536 0x5e40b685310d2d 0x5e6010869682db) (w 0x3720bfc44308f9 0x93c1298181827a 0x111a0c6c1a10307 0x64634f839302da))) (q (q (w 0xacc0aa852b0c21 0x3fc3cb80db00c6 0x84c01980fb03d2 0xf6c40a80c100e6) (w 0x1a9a06dc5f30142 0x1a6207dc16d035e 0x5e409285f30322 0x5e607580b482ab)) (q (w 0xf4c39141918142 0x65e38c86968327 0x1a642fb816d0f09 0x65a0aac1550d36) (w 0x3ec0928155092a 0x16fc09c801081f7 0x4409c800e8023 0x58c0e8873e801f))))) (q (q (q (q (w 0x93c007826b03fa 0x9f40fb829d0e6a 0x4603580fa801f 0x158a092c0430835) (w 0x78c23a83b50152 0x19cc09cc3a105ba 0xf841ee86750c7a 0x1ac09f83730042)) (q (w 0x9242d485e70c2e 0x45e07d8117097a 0x5ec31e825b0cd9 0xbcc261824a827f) (w 0x8e20b1c0cf02ab 0x1d20b6c2870186 0x145c2cb417b8726 0x66626a86e8832f))) (q (q (w 0x2020cdc49505dd 0x44a040c3db01fe 0x100c14740ff822a 0x1b7c1b983d30b32) (w 0x134c37686d70fc6 0x44e2cb819b1042 0x76c0a181d701d9 0x2084291826d089a)) (q (w 0xefc28183db00e2 0x200c22383f70122 0x13240218597088a 0x1b0431785cd0c06) (w 0xbbc37684970336 0x10e08984db09ba 0x18bc2e686030271 0x24628d80fb0d82)))) (q (q (q (w 0x24432785e30d65 0x10c36f81250b32 0x165c264819b0dda 0x1da021c4d30226) (w 0x24609a816d0542 0x3b611688030b49 0x134c17784970b9d 0x44e02182290a2a)) (q (w 0x144c36b85e301d9 0xbbc24a84d30086 0x10042a340ed9042 0x2a429f83b1015e) (w 0x4341da846908d6 0x1b0432782dd0a02 0x173431786d70cce 0x144c07684d30c06))) (q (q (w 0xbbc24a84970086 0xa1c41040ed8b32 0x21423c41258872 0x12540928606810b) (w 0x44c40384fd05de 0x3b62cc80ed0086 0x144c1d284d30dad 0x20540a641138086)) (q (w 0x2442e741258a5a 0x134c09280210a2a 0x20842968815092e 0xbbc08980ed0086) (w 0x3b641087190087 0xbbc26787e70629 0x134c40186070086 0x4961b8845c8227))))))) (q (q (q (q (q (q (w 0x4d610884c50ed9 0x1c4303803b0225 0x16641b880e28077 0x111426980ed07ae) (w 0x1b5a071c0430a16 0xec3338075004a 0x3b437680e31006 0x1b7a012c07109a6)) (q (w 0x10c269802500be 0xf840928606804b 0x134c07686ed07c6 0x10c28583af004a) (w 0xec02e85988077 0x54a012c043004a 0xadc15e81370156 0x1bda01dc52d050e))) (q (q (w 0x1aa02fc0cd0196 0x37427440718a62 0x8e4155850880eb 0x11c4029815f07ae) (w 0xe3c03a40ab84a6 0x3e203ac2a10156 0xcac0a240ab80a6 0x38e3c082d5088e)) (q (w 0x148436d81690dd1 0x165c24084610166 0xdc2089c11f01db 0x4962cb85210b12) (w 0x15c0a384b709b1 0x1bb413286e30ca6 0x1754305866b0da2 0x3ac2cb8025024a)))) (q (q (q (w 0xf2a02bc7190226 0x122c1798517017a 0x1b4404786c68227 0x2cc05e83b30c2a) (w 0x9b429280f2824b 0x2f409280a70476 0x170c09641378166 0x4b428b8136825b)) (q (w 0x15c38c811309ca 0x82a02bc50b07c6 0x2ac12841138f0e 0x2f40898075049e) (w 0xf8c02b811f0722 0x16da02bc7190a16 0x5b411c807700fa 0x49c03ac03b050e))) (q (q (w 0x47c07680778a5a 0x203ec057092a 0x5c4163836f0132 0xedc1f683eb06a6) (w 0x25c38d84ef02de 0x6641d184650a02 0x175433586db0dd2 0x2cc03e84a5035e)) (q (w 0x47c03b848108c2 0x614c8057092a 0x12540564057890e 0x9202bc0570002) (w 0xb0c34e407d8a2e 0x51204bc6610cee 0x1e7a04cc3eb035a 0x96431d40ab84b2))))) (q (q (q (q (w 0x2b6114813f0cae 0x1c4a076c52b0a0d 0x1b6a089c0630852 0x139c12941278fde) (w 0x12f427c41378926 0x144431b80890116 0x51e0a887968287 0x22404584b109e9)) (q (w 0x11403284df004a 0x11c034804900ce 0xefa022c6330286 0x1444012404785ca) (w 0x5f42d9404989ee 0x12ea032c0c100e6 0x19e0ce87d50932 0x11400c802b0aa1))) (q (q (w 0xae07c84708033 0xb6018802d079d 0x6ba018c3d5028d 0x151435240698806) (w 0x93c21d81808113 0x37c23c408b84a6 0x199207cc6d10bf2 0x150a0a1c25b01de)) (q (w 0x11437e4147808a 0x57e022854682a7 0x1be022802d00dd 0x5be01680450de9) (w 0x21a0b8c02d0a7d 0xb40f84087805a 0xb402281da82fb 0x66e02281b28303)))) (q (q (q (w 0x4020d0c0450501 0x72080c02d008a 0x11413d401d808a 0xbe022802e834f) (w 0x3520d4c02d0a1d 0x13a06ac045005a 0x3fa027c02d008a 0x4e207fc02d008a)) (q (w 0x17a09cc045005a 0x15a2016c02d008a 0x48c02b4045808a 0x9426986ea80bf) (w 0x6ce1ec83c0835b 0x6d60e381c90059 0x4120dbc0230785 0x41606084170a4e))) (q (q (w 0x169c1eb80030b55 0x8c041838e8007 0xec0dc80908107 0x482048c0550a5a) (w 0xbcc1e741218512 0xbc0b387b88373 0x2a405780cd047a 0x201438a82d9014e)) (q (w 0xe843c087750a9a 0x1d4c33b84650b82 0x177c356402f8daa 0xbe0d786db005e) (w 0x3b43f5801b0a11 0x1b6c01786d30a56 0xbe3a98677035e 0x1b6c077805b0da9)))))) (q (q (q (q (q (w 0xe2c017864907c2 0x2a6017864907c2 0x1b4c39487bd0da9 0x19243ef86bb0152) (w 0x14b435640af805e 0x4aa057c0af01db 0x2a605480af075e 0x192405487df0d75)) (q (w 0x3b436d402f805e 0x1aec3e1855e8153 0x3b60d780a8815f 0x171c087412b8a0e) (w 0xbc36380ed021f 0xbe09584970daa 0x3b614d85310d59 0x6e4245412b8da6))) (q (q (w 0x125c25e875b099e 0x2bc09586050152 0x169c08e40a981c2 0x86a054c0a9015f) (w 0x1f5401b828b03f6 0x10405480af092e 0x1ca4054c0e10b4e 0x1b54054810e823b)) (q (w 0x28405740a9823a 0x1b6a054c0a90c92 0xe435640af81de 0xbc05980af0daa) (w 0x1e9435d402f8152 0x1ca424d80430daa 0xbc29687190a22 0x145404b402f8d5a)))) (q (q (q (w 0x24438c4039805e 0x1b6c05981ae8087 0xe4054c3af088a 0x1ab403b86ba8073) (w 0xbc36b80250aae 0x2a401c8511088a 0x142440987c28073 0x14b428886d70962)) (q (w 0x2a601c86c70d5a 0x2d2057c1770dad 0x604324410f81b6 0x7d426d8135021e) (w 0x1b1c33085c10eb6 0x3bc36a84bd0072 0xe4c01780a90db6 0x1aec05785190d76))) (q (q (w 0x1b5401c86c70be6 0xe605486db01de 0x198428c81730dad 0x19dc05486db005e) (w 0xbc01c80970072 0xbc11386608073 0x17c06c40a98dae 0x2a433b86ad0042)) (q (w 0x145401c86d301e2 0x137406340a98a32 0x1b6c28880d8815f 0x2a407d85c10272) (w 0x1ab2063c6c70d76 0x25c063802f0002 0x1ab2017c0a9005e 0x1b4c01786490bc6))))) (q (q (q (q (w 0x12c4404402f8072 0x3b40174097897a 0xbe01c86d3012e 0xd4c279804f0345) (w 0xe62688415058a 0x1dfa027c0bf01ad 0x2a637180978166 0x25e371811f012d)) (q (w 0x1a9c3c885190bf1 0xf6c35b881500e2 0x87433582570632 0x2fe34a81790d02) (w 0x31e374818b0e6d 0x2fe3358695017e 0x35e374856b087d 0x84c2fa874b0fa1))) (q (q (w 0x205406b85af0182 0x43a06bc0bf0042 0x1e8401740d98612 0x324078c51b01db) (w 0x125406c81170e6a 0x1adc05f805d01ae 0x1ba43ef83f0817f 0x1ba205fc0bf0142)) (q (w 0x4ea06bc30d07e2 0x24c1eb850b0a36 0x169c07e40d781ae 0xb43d040d981ae) (w 0x6240c382eb0402 0xbc06c866b0e6e 0x1ba40cc846501ae 0x35e05f86530baa)))) (q (q (q (w 0xfec108820f01fd 0x36601783a509ee 0x36437181970eb5 0x17542f986c50176) (w 0x2fc32986e301ae 0xe9405f80e881b3 0xd040f740e9805e 0x17d416680230692)) (q (w 0x3243b987350022 0x17cc09387a105e6 0xbc21e80e90d2a 0x3640d684cf0356) (w 0x3640d6851701ae 0x125c01b40d98d6e 0x3ec0aa83ce806f 0x33c0788695092e))) (q (q (w 0x169c02080370d2a 0x36433586b70e52 0x2fe06b80bf0ca6 0x2fe05f80210d6d) (w 0x25a06bc11904a5 0x2fc02d85090a62 0x6ac250850a812f 0x19ac04b86b681b3)) (q (w 0x2a204bc6c501b2 0x2fc36283e909c6 0x34c08a801881b3 0x7d40868805062e) (w 0x8fa00cc6e30176 0x36436d80bf0a2e 0x143204bc0970a16 0x3ec1148071001a)))))))) (q (q (q (q (q (q (q (w 0xe8c0cf83ca801b 0x1b44374811f005e 0x13fc35b4071817e 0x145c00f40bb892e) (w 0x1c605d8070803f 0x1c405480bf003d 0x7fa038c6c5017e 0x99407940bb8a2e)) (q (w 0xfec00c40d9817e 0x19ac06c83e104ca 0x1b1434a809700e2 0x6605f86d101be) (w 0x2ec038c5e30d6d 0x17d405383b4812f 0x99404b80a7831a 0x47c00c86d101be))) (q (q (w 0x47c00c80a5017e 0x145c07c4097817e 0x2fc04b801f0632 0xe8c2328084812f) (w 0x2fc36886e901be 0x29a042c097005e 0x25c01783a301be 0x21405280bf0da2)) (q (w 0x2c41da40198032 0x37c32980190d02 0x1b4404b802f0746 0x1c40544019817e) (w 0x2fc36280970032 0x10fc11080fa8033 0x1ba4232818b0d2a 0x1a043358265103e)))) (q (q (q (w 0x6435b80bf00ae 0xbcc0a24071830a 0x5a437484950922 0x61403885310dc6) (w 0x2fc00c802f0da2 0x3ac00c40718d6e 0x21439b86e8810b 0x5c092407180e2)) (q (w 0x1adc24a80bf0032 0x1b4403886530162 0x2fc00c80570d02 0x1a543d18592802f) (w 0x19ac00b86e9018e 0xf8c0714017805e 0x29434a828d0ca6 0x1b8c05981690dd2))) (q (q (w 0x1adc00b849b0246 0x2fc00c86d1005e 0x7c02b8116802f 0x5c00c80718a36) (w 0x14ac14a4017817e 0x14ac14d4019802e 0x21431086aa810b 0x19f2042c5110d66)) (q (w 0x144416e87550292 0x29e40086be812f 0x87c2f883a30e52 0x14ac04b86730d82) (w 0x25e289802f0a22 0x25c327800b0ebd 0xa92005c511018a 0x3ec0058675043e))))) (q (q (q (q (w 0x2e295829b0a26 0x25e06285b10299 0x63422a8059025d 0x15400d84a102da) (w 0x13fc1b980c50a56 0xc8c0b388228037 0x88c02a86890d0e 0x8405e801b012e)) (q (w 0x144c28880fb0016 0x145400b8019010a 0x145400b400b802e 0x6e289802e8033) (w 0x100c1d187850d79 0x21628b843080b3 0x1c40428059005d 0xba02cc51f075e))) (q (q (w 0x41c02c807180d2 0xe143bd814480b3 0x157c02b4085888e 0x2a628d8070812f) (w 0x3ea013c0270b01 0x48c01380b18492 0xf7404b80a90a62 0x9e28f83af00b2)) (q (w 0x2c428f805b090d 0x1641ee80a9004e 0xf7404b80270ce2 0x9e28f83af00b2) (w 0x45a02cc517005d 0x7c03840978152 0x7e28f8097075e 0x12f42e581670ec1)))) (q (q (q (w 0x1c428b801f004e 0x9e0b88584803f 0x54a038c01f0d55 0x25e2e086c70826) (w 0x101420185bd02a5 0x14b43424097812e 0x2a6344801f0d2a 0x1a341c985a50035)) (q (w 0x1a2400f86950016 0x14241f1801b8d0e 0x2c640a80a98152 0x41416a85590d29) (w 0x1a3c2328335078a 0x30405883db00b6 0xc10540b18152 0x2a40588179016a))) (q (q (w 0xf6c38f820a8163 0x1a42059c0a90d0a 0x2c43368657044e 0x2d428c800c816b) (w 0x1a1405483db0166 0x82a006c0b10cda 0x1a1438f800d00b6 0x1a3a006c0a907b6)) (q (w 0x1c6424d86870f62 0x1a14344801f0d2a 0x169c3d886868153 0x1a12054c0a90d1e) (w 0x2c00f86890326 0x1a12058c0a9092e 0x1a22059c6950bbe 0xba05ac01f0b4e)))))) (q (q (q (q (q (w 0x1a1c3f1875b00fa 0x2c434684bd016a 0x1a4203ec0a90166 0x1f8c02c40a982ee) (w 0x8434684bd0152 0xc8c40940598d0a 0x1a54054c5110d22 0x1a14010868d00b2)) (q (w 0x1c7a02cc5f30d0e 0x342d180b187ca 0x7c00586950d0a 0x1a1a02cc0590d12) (w 0xd52054c68d0152 0x541d1807d00ee 0x3408f868b0036 0x1a2400f86950016))) (q (q (w 0x1a3a006c68500b2 0x1a1200ac05901de 0x6e00a86950e3e 0x2c00d83d70151) (w 0x3600680150d2a 0x6da00ac02f0db1 0x9c19e401b808e 0xbe07d86a4804f)) (q (w 0x212023c01f0031 0x1661fc878105aa 0x5c00f830f0d55 0x89c32f40778a2a) (w 0x145400b801f0d9a 0x3c05c407780ee 0x540d780770cea 0x146c28a8017003e)))) (q (q (q (w 0x7c240400f8a32 0x5fc1194077802e 0xefc29182d504da 0x29425e81af07ee) (w 0x8428c860107a6 0x1f8c357400f801e 0x3e00a800f097a 0x3c39a80c901d9)) (q (w 0x1182007c51b0032 0x178c3fa407d8fc6 0x145400b81770d92 0x2f428c86cd0d72) (w 0x216007800d0a36 0x1b32054c51500ad 0x19d432f8519044e 0x1aac18780850152))) (q (q (w 0x33c0784047808e 0x3c00687e30c96 0x16c1e984bd0142 0x4c00a8515002e) (w 0x52009c519008e 0x162400b40858a36 0x5425e87e30dbe 0x145400b85190a36)) (q (w 0x16d408181a68153 0x148c20284070cb6 0x5c114825f035e 0x2a40108013004a) (w 0x21428c8515008e 0x2a628a8017097a 0x19c42da80d50d65 0x2c22280a9075e))))) (q (q (q (q (w 0xf02059c519008e 0x35416a86670136 0x102429083f70466 0x18f204dc21d075e) (w 0x26e00a809b0f36 0xe3405940ad815a 0x4fc32a40b3808e 0x34059809b015a)) (q (w 0x11140548013001e 0x1464023800b07a6 0x5cc331400f8a36 0x5c04786df0cf2) (w 0x3c05480130a2a 0x62007c0850a32 0x1f4007c00f097a 0x840428017097a))) (q (q (w 0x3c00b801f0902 0x3c30040138a2a 0x2a007c0190026 0x145c00a40138c02) (w 0x147c2f984868033 0x11ac28040478016 0x25203ec02d044a 0x5420d82d50a2e)) (q (w 0x1f204ac00b097a 0xfec3f787a105ea 0x25400780fb074a 0x17ac057810f0c86) (w 0x1aa432d8601097a 0x2c00780fb0b6a 0x16c0094047808e 0x7c355804707a6)))) (q (q (q (w 0x3c00840138016 0x16e00986ae808f 0x11c203ec5130029 0x1aa2041c5f50106) (w 0x25602d86b3102e 0x36c0c8409b8be6 0x5c0bd86a88153 0x5402d85f30a22)) (q (w 0x1f2c307409b8136 0x144c2cb80250a6a 0x26c28b801300b6 0x1c603880168137) (w 0x1aaa056c09b0a26 0x26c02d86a90b0e 0x3ac059c0ad002a 0x16c24a8058816b))) (q (q (w 0x1d8a02cc0ad002a 0x342e480d10132 0x16401f809f0f42 0x5405e805b07f2) (w 0x2d400780fb015a 0x1aac04d80b3061a 0x4a41e440598136 0x3c1938213047a)) (q (w 0xf6c02e80130102 0x1c35440818182 0x1643588517002a 0x3418980d68133) (w 0x190c35482fd05f2 0x144403d409b8d62 0x196a03dc0990026 0x88c07a86b10dfe))))))) (q (q (q (q (q (q (w 0x3c13380fb001a 0x1ec28880708133 0x1ee02c809880e3 0x1ec2d380bd0295) (w 0xfa40388059001e 0x1b3408d87a080f7 0x26603d80710b4e 0x93c09e80dd0105)) (q (w 0x1f1c241818504a6 0x1aac038802500b2 0x7e203dc07b0132 0x5a402d408380b2) (w 0x20c00a807b002a 0x26a03dc0590d62 0x3203dc07b00b2 0x1c404a40838ec6))) (q (q (w 0x6142258252812b 0xe8c3b1800d081a 0x3ec08f80150d56 0x16403887c7001e) (w 0x1c4001808080e3 0xe03d8059012a 0x1ac2009c013008e 0x29435840598142)) (q (w 0x1ec435440718026 0x1c603880130b4e 0x4a03dc0030ce1 0x10cc3584081814a) (w 0x47c05e807b043e 0x1c400780fb0102 0x9bc0e1826280e3 0x34c1fd8045010e)))) (q (q (q (w 0x16d41dc83a103e6 0x113408a826701c2 0x19c43ef86a90726 0x3c07d80130006) (w 0x116038800d00b6 0x144c02c80070029 0x1f7c35480450d56 0x3c07d804d002e)) (q (w 0x4e00186710026 0x19c400780ab01f5 0x1c400680cf0006 0x422001c0130c86) (w 0x56417f826900da 0x15742bf81a9031e 0xea41d3819b0262 0xa5c1e7824b079a))) (q (q (w 0x1e8400a8513002e 0x169c32285b9019e 0x4e00780fb0446 0x96c007879f01f5) (w 0x4c32e8645019e 0x50c3cf4045801a 0x3c07d8391019e 0x1c7c00685f3002e)) (q (w 0xc009804507ae 0x1c7400a4013801a 0x74c109835704da 0x111400780eb0936) (w 0xc02e80a3002e 0x19cc0548092808b 0x28c00b804d008a 0xc00780fb0026))))) (q (q (q (q (w 0x5428b86c08027 0x19cc25e87e30b12 0x5c00780fb0492 0x1ca40208036808b) (w 0x24c02280030142 0x177c2f840378026 0x87c05386730006 0x5404883a50ce6)) (q (w 0x144c05183510e32 0x111400780fb006e 0x5a009c0030026 0x4ec2854037811e) (w 0x1061eb800f0be6 0x1c7c02080370029 0x4e001801307ae 0x142438f853108c1))) (q (q (w 0xde2f983d70006 0x4c01b80210d79 0x2c03540138006 0x3c04180fa806f) (w 0x1dc2f6811f017a 0x1162d180028083 0x6a4170815708f5 0x92c25e82c909f6)) (q (w 0x191c3f083cf0f0e 0x57c0a380eb0af6 0x1b2409880b70362 0x3c07d82970446) (w 0x166009801f0b7a 0x164091805f0405 0x1040228017003e 0x4c001800f001a)))) (q (q (q (w 0x3ec02686748083 0x11600b801f001e 0x15a02cc0030b46 0x12542d180590b76) (w 0x1c6403b40578006 0x16602b80030936 0xda000c0030002 0x3c07d80770a3e)) (q (w 0x10402c80570002 0x56c09940018026 0x1af4289801507f2 0x1ae400f80170016) (w 0x8ea01bc0130002 0x5b41f2804181ee 0xa1c01b86bf092e 0x2c29687190a12))) (q (q (w 0x435c801f002e 0x1aa01bc0030026 0x2c00b80030bbe 0xdc00986b9003e) (w 0x15e00780fb0002 0x15c35f84650441 0x144c0ad80370ce6 0x435c801f002e)) (q (w 0x600780fb0026 0x1ec4007849d01f5 0x154a009c0170002 0x5400780fb0f8e) (w 0x4186851108b6 0x12c427840138026 0x3ec026845a806f 0x5c000830d001e)))))) (q (q (q (q (q (w 0x4c28b80130a26 0x18f40b187fc8027 0x4c00780fb009a 0x44010800280af) (w 0x15c00b4011801e 0x125c05285df001a 0x4c00180110142 0x15e3cd864a8023)) (q (w 0x11a022c0110089 0xc02280130bbe 0x4c3948202808b 0x4400f80030a62) (w 0x4600780450016 0xc27f84970901 0x4e005801f0a3e 0x178c29880530115))) (q (q (w 0xaa022c0110006 0x4400980030bc6 0x25c0d0402b808a 0x9dc13a806f02de) (w 0x543d08523019a 0x162436640458b7a 0x2bc02280478a2e 0xac09684bd06d6)) (q (w 0x178c323800f01f6 0x4c32f80110006 0x91a015c00b003e 0xe7c11187e104b6) (w 0x4c32f802b001a 0x2c2f1801f0c8e 0x2e001800f01f6 0x52009c0470021)))) (q (q (q (w 0x4364801302f6 0x82402440138016 0xc00980170076 0xc34005810b0022) (w 0xc3405840138002 0x4c00f80170002 0x1b22009c00b0006 0x5c00f84bd0596)) (q (w 0x1d6c01285170016 0x2c00084bd0d92 0x1b3200fc017003e 0x1b2428887e91026) (w 0xae00f800b0002 0x14b4009804102d9 0x4400f82870e3e 0xfe404640138006))) (q (q (w 0x125c21c84650dba 0xa1c00a802b0026 0xc3400f85130e32 0x2c00180110002) (w 0x2c01080428017 0x2009c0030022 0x145c028401f8f62 0x418680210dba)) (q (w 0x7c00185130016 0x1b740bd80008057 0x7c001800b0042 0x9401b86e48077) (w 0xe4c01d80170a22 0x2c010801f0dba 0x5200fc0010006 0x1d6a00fc01f0056))))) (q (q (q (q (w 0x5c25e8001004a 0x1b7a015c5170a26 0x5c01585170b12 0x2c00180210a26) (w 0x4c28e402b8022 0x2c007801f0152 0x3ea009c02b0022 0xac00a800f029e)) (q (w 0xdc009800c806f 0xc00580210dbe 0x5c2cb87e28027 0xac00a80030a5a) (w 0x8403a40378026 0x3c00f80a90006 0x1d6a01dc0110016 0x4c012803b0b2e))) (q (q (w 0xdc39480370002 0x1f8c00b4013803e 0xac00a80130a22 0x4c2888017097a) (w 0xb40be816a804b 0x32c06680af02de 0xe943d084bd07f6 0x942e2864b0cc6)) (q (w 0x144400b802b002a 0x42fa8023057e 0xc00980a50042 0x7c00780a9031a) (w 0x15a000c00b0022 0x7c0548021004a 0xac00a8011001e 0x400680030016)))) (q (q (q (w 0x1942001c6e70003 0x433f400b8002 0x3e00086ce801b 0x1bba008c0010d85) (w 0x434940138002 0x5e00086ea802b 0x174200fc0010d69 0x437040218002)) (q (w 0xae0008668804b 0x692016c0010699 0x414940378002 0x10600083388077) (w 0x222021c0011049 0x1c2400b40018002 0xf64027404585de 0x1261e88112808f))) (q (q (w 0x5a027c0e70369 0xf6438940518962 0x15e042802e80a7 0x166297840f08c5) (w 0x16e10b81ed05e1 0x16c266836100b1 0x1660a884c90a5e 0x16e00987e30049)) (q (w 0x13c202ec5210025 0x103a02fc38909b6 0x14bc1788529042e 0xf542ec83be80d7) (w 0x5c028843680db 0x1be00883930a22 0x5940a083970511 0x52035c52f00d6))))))))) (q (q (q (q (q (w 0x89c10e802b0096 0x12e110802f0a02 0x10bc40b80530021 0x14ec007402d805a) (w 0x1c60ca818280a7 0x1d606082e90365 0x4400b88170049 0xbec0ae802680ef)) (q (w 0x20140a282c5094e 0xe742a68715013a 0x4ba013c0250042 0x8e41fb8167095e) (w 0x7c143850108de 0x164036812080f7 0x109c00f852f02a2 0x1ac288805880db))) (q (q (w 0x145401b4059803e 0x33c3d0807c806f 0x20600a806b8016 0x1b2020c04108e9) (w 0x144021804107aa 0x1b604080418a22 0x20403683df00b1 0x1e8416b804e80b3)) (q (w 0xe9423a83fb0952 0x5c02181ad00fa 0xbc005851100a2 0x19c02080110a2a) (w 0x1bc012404180b2 0xd4005404f8082 0x153402580cf001a 0x5400f800f0742)))) (q (q (q (w 0x85c3ee847a806b 0x11c072806305aa 0x1ac01e802d07b2 0x126400a8025003e) (w 0x14400b8043006a 0xb6020804f0a22 0xb4288806700ed 0x5a4013402d8082)) (q (w 0x1ec0064027804a 0x3c1d08053043e 0x119428a802f00fa 0x5c013802d0006) (w 0x3c1d0851100a2 0xb400184d508ca 0x76417d8038804f 0x1e4c3af838302b2))) (q (q (w 0x943d886fb008a 0x5c02880030042 0x1c0248010806b 0x3414384890ffe) (w 0xd428a802f0442 0xc232807d074a 0x9c1d7801f005a 0x11da001c0370a22)) (q (w 0x59c28880510086 0xe00f800300aa 0xc009804d00ad 0x4c00684bd0a96) (w 0x4a003c00f0006 0xc01d40138006 0xb60018128804f 0x17201ac00300b5))))) (q (q (q (q (w 0x1d6c00e40038006 0x5d425e84770efa 0x4c026802e803b 0x6b400e4037801a) (w 0xdc28c80170086 0x76012800d0026 0x5a01bc519006d 0x1c1d7803701aa)) (q (w 0x111400680130042 0x9dc0024007803a 0x1c1e8801a800b 0x10a403a8062801b) (w 0x1cc038401b800e 0xd0c2568161039e 0xa7c01484e500c2 0x26003800900f2))) (q (q (w 0x1a00ec213000d 0x10140a9402980ca 0x161c38521000a 0x30a018c031000d) (w 0xc0c306845708b2 0x12421282830bf6 0x1c3ff83d1001a 0x84c01685d2801b)) (q (w 0x1a016c00700e6 0x1ffc00340378bea 0xee2c480068073 0x1a01ec073000d) (w 0x12f400940078046 0x2600480268047 0xa9c1f9802d0b1d 0x4f409b800900fe)))) (q (q (q (w 0x19c39087d5033a 0x23c0094009804e 0xa43cd800a805b 0x2400a802d004a) (w 0x152c00740098032 0x4c00c80230012 0x7a400d40098a32 0x1a00dc03d003a)) (q (w 0x63401f8037001a 0xe401680250036 0x442003c0270012 0x9d40a381010a92) (w 0x101c202846908d6 0x2bc00184e10a46 0x1c00a8001052e 0x12f4004802b094a))) (q (q (w 0x4c0108019005e 0x140b74001803e 0xc400587a1019a 0x8425e8035005e) (w 0xac02f80af0026 0x40198011097a 0x7c00980190012 0x3c03480188003)) (w 0x5c28c80130002 0x401d80128003 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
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
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2471441 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1152 71),Z2334,Z3968⟩,⟨(R u71 Z313 71),Z1513,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4061⟩,⟨Z590,Z1773,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z590⟩,⟨(R Z895 u114 114),(R u71 Z2004 71),Z3651,(R Z895 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1225 57),Z2361,Z3992⟩,⟨(R u65 Z396 65),Z1566,(R (R Z2696 u114 114) u120 120),Z4084⟩,⟨(R u70 Z670 70),Z1837,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z670 70)⟩,⟨Z939,(R u57 (R u43 Z2067 43) 57),Z3903,Z939⟩⟩,⟨⟨Z189,(R (R Z1321 u92 92) u122 122),(R (R Z2433 u107 107) u127 127),Z4018⟩,⟨Z463,(R u1 Z1644 1),(R u56 (R u50 Z2766 50) 56),Z4108⟩,⟨(R u71 Z732 71),Z1879,Z3327,(R u71 Z732 71)⟩,⟨(R Z1003 u92 92),(R Z2165 u105 105),Z3921,(R Z1003 u92 92)⟩⟩,⟨⟨(R u70 Z279 70),Z1433,Z2486,Z4039⟩,⟨Z527,Z1715,(R u63 Z2821 63),(R Z4144 u60 60)⟩,⟨(R u65 Z824 65),(R u70 Z1947 70),Z3445,(R u65 Z824 65)⟩,⟨(R u6 Z1074 6),Z2268,Z3944,(R u6 Z1074 6)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1163,Z2340,(R Z3974 u60 60)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1522,Z2630,Z4066⟩,⟨(R Z602 u5 5),(R Z1794 u107 107),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z602 u5 5)⟩,⟨Z905,(R u56 Z2017 56),Z3743,Z905⟩⟩,⟨⟨Z88,Z1269,Z2368,Z3999⟩,⟨Z425,(R Z1586 u127 127),(R (R Z2722 u61 61) u181 181),(R Z4090 u32 32)⟩,⟨(R u70 Z679 70),Z1843,(R Z3210 u122 122),(R u70 Z679 70)⟩,⟨Z950,(R u57 (R u43 Z2080 43) 57),Z3907,Z950⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1346 u59 59) u155 155),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z4023⟩,⟨Z474,(R u1 Z1655 1),(R (R Z2800 u114 114) u120 120),Z4115⟩,⟨(R Z760 u32 32),Z1890,Z3376,(R Z760 u32 32)⟩,⟨Z1022,(R Z2169 u122 122),Z3927,Z1022⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1454 u61 61) u157 157),(R u57 (R u50 Z2496 50) 57),(R Z4045 u60 60)⟩,⟨Z535,Z1730,(R (R Z2853 u120 120) u127 127),Z4156⟩,⟨Z847,Z1952,Z3472,Z847⟩,⟨(R u70 Z1100 70),Z2276,Z3948,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z1176 56),Z2345,Z3980⟩,⟨(R u71 (R u70 Z344 70) 71),Z1531,(R (R Z2644 u113 113) u123 123),Z4072⟩,⟨(R u6 Z642 6),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u125 (R u121 Z3136 121) 125),(R u6 Z642 6)⟩,⟨Z916,(R u56 Z2025 56),Z3823,Z916⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1292 u58 58) u154 154),Z2374,Z4006⟩,⟨Z437,Z1628,(R u56 (R u50 Z2754 50) 56),(R Z4096 u32 32)⟩,⟨(R (R Z709 u47 47) u143 143),Z1849,Z3309,(R (R Z709 u47 47) u143 143)⟩,⟨(R (R Z975 u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3911,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z271 70),(R (R (R Z1371 u89 89) u92 92) u123 123),Z2467,(R Z4029 u60 60)⟩,⟨(R u43 Z490 43),(R u65 Z1679 65),(R u56 Z2807 56),Z4121⟩,⟨Z784,(R u6 Z1915 6),Z3384,Z784⟩,⟨(R Z1053 u69 69),Z2260,(R Z3933 u60 60),(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z301 71),Z1487,(R u57 Z2503 57),(R Z4050 u32 32)⟩,⟨Z554,(R Z1745 u114 114),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z554⟩,⟨(R u50 Z858 50),(R u71 Z1988 71),Z3524,(R u50 Z858 50)⟩,⟨(R u7 Z1113 7),(R u125 Z2310 125),(R Z3953 u32 32),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1212 u120 120),Z2354,Z3984⟩,⟨(R u1 Z376 1),(R u63 Z1549 63),Z2683,Z4078⟩,⟨(R u6 Z653 6),Z1828,(R u125 (R u121 Z3149 121) 125),(R u6 Z653 6)⟩,⟨Z929,(R Z2060 u120 120),Z3896,Z929⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2410,Z4012⟩,⟨Z450,(R Z1636 u92 92),(R u50 Z2758 50),Z4102⟩,⟨(R u71 Z723 71),Z1860,Z3318,(R u71 Z723 71)⟩,⟨Z990,Z2154,Z3915,Z990⟩⟩,⟨⟨(R u70 Z275 70),Z1378,Z2476,Z4034⟩,⟨Z503,(R u50 Z1701 50),(R u56 Z2813 56),(R Z4137 u60 60)⟩,⟨(R u1 Z804 1),(R u70 Z1935 70),Z3417,(R u1 Z804 1)⟩,⟨(R u6 Z1060 6),Z2264,Z3939,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z309 71),Z1500,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4055⟩,⟨(R Z574 u92 92),(R u43 Z1754 43),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z574 u92 92)⟩,⟨Z873,(R u71 Z1997 71),Z3632,Z873⟩,⟨(R u71 Z1142 71),Z2330,Z3958,(R u71 Z1142 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1153 71),Z2335,Z3969⟩,⟨(R u71 (R Z314 u69 69) 71),Z1518,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4063⟩,⟨Z596,Z1775,Z3095,Z596⟩,⟨(R Z896 u114 114),Z2005,Z3661,(R Z896 u114 114)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1229 57),Z2362,Z3993⟩,⟨(R u65 Z399 65),(R Z1582 u127 127),(R (R Z2699 u114 114) u120 120),Z4085⟩,⟨(R u70 Z673 70),Z1839,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z673 70)⟩,⟨Z942,(R u57 Z2070 57),Z3904,Z942⟩⟩,⟨⟨Z190,Z1322,(R (R Z2434 u107 107) u127 127),(R Z4019 u32 32)⟩,⟨Z466,(R u1 Z1647 1),(R u56 Z2767 56),(R Z4110 u60 60)⟩,⟨Z739,Z1881,Z3372,Z739⟩,⟨Z1006,(R (R Z2166 u105 105) u122 122),Z3922,Z1006⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1450 u61 61) u157 157),Z2487,Z4040⟩,⟨Z528,Z1720,(R u63 Z2823 63),Z4145⟩,⟨(R u65 Z830 65),(R u70 Z1949 70),Z3446,(R u65 Z830 65)⟩,⟨(R u70 Z1089 70),Z2269,Z3945,(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1164,Z2341,Z3975⟩,⟨(R u7 (R u6 Z319 6) 7),Z1523,(R (R Z2641 u113 113) u123 123),Z4068⟩,⟨(R Z627 u69 69),(R Z1798 u107 107),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z627 u69 69)⟩,⟨Z907,(R u56 Z2019 56),Z3746,Z907⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1274,Z2369,Z4000⟩,⟨Z431,Z1617,(R u125 Z2735 125),(R Z4091 u32 32)⟩,⟨(R u7 Z688 7),Z1846,Z3302,(R u7 Z688 7)⟩,⟨Z951,(R u57 Z2081 57),Z3908,Z951⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1348 u59 59) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4024⟩,⟨(R u43 Z478 43),(R u1 Z1659 1),(R (R Z2801 u114 114) u120 120),Z4117⟩,⟨Z771,(R Z1901 u69 69),Z3378,Z771⟩,⟨(R Z1025 u5 5),(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3928,(R Z1025 u5 5)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1475 u89 89),(R u57 (R u50 Z2497 50) 57),Z4046⟩,⟨Z538,(R Z1742 u114 114),(R (R Z2854 u120 120) u127 127),(R Z4159 u60 60)⟩,⟨(R u50 Z849 50),Z1958,Z3517,(R u50 Z849 50)⟩,⟨(R u70 Z1102 70),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3950,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1184 u32 32),Z2346,Z3981⟩,⟨(R u71 (R u70 Z345 70) 71),Z1532,(R (R Z2646 u113 113) u123 123),(R Z4074 u60 60)⟩,⟨(R u6 Z644 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u125 (R u121 Z3137 121) 125),(R u6 Z644 6)⟩,⟨Z925,(R u56 Z2028 56),Z3854,Z925⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1293 u58 58) u154 154),Z2377,(R Z4009 u60 60)⟩,⟨Z440,Z1629,(R u56 Z2755 56),(R Z4097 u32 32)⟩,⟨(R u71 Z714 71),Z1850,(R (R Z3311 u120 120) u127 127),(R u71 Z714 71)⟩,⟨(R (R Z977 u52 52) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3912,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u70 Z272 70),(R (R (R Z1372 u89 89) u92 92) u123 123),Z2473,Z4030⟩,⟨(R u43 Z493 43),(R (R Z1687 u105 105) u113 113),(R u63 (R u56 Z2808 56) 63),Z4132⟩,⟨Z787,(R u6 Z1920 6),Z3385,Z787⟩,⟨(R Z1054 u69 69),Z2261,(R Z3934 u60 60),(R Z1054 u69 69)⟩⟩,⟨⟨(R u71 Z302 71),Z1488,(R u50 Z2547 50),Z4051⟩,⟨Z557,Z1746,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z557⟩,⟨(R u50 Z860 50),(R u71 Z1991 71),Z3546,(R u50 Z860 50)⟩,⟨(R u7 Z1116 7),(R u125 Z2318 125),(R Z3954 u32 32),(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1213 u120 120),Z2356,Z3986⟩,⟨(R u1 Z379 1),(R u63 Z1550 63),Z2693,Z4079⟩,⟨(R u70 Z661 70),Z1830,(R u125 (R u121 Z3150 121) 125),(R u70 Z661 70)⟩,⟨Z931,(R Z2061 u120 120),Z3897,Z931⟩⟩,⟨⟨Z161,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2412,Z4015⟩,⟨Z457,(R Z1638 u92 92),(R u50 Z2760 50),Z4104⟩,⟨(R u71 Z726 71),Z1869,Z3319,(R u71 Z726 71)⟩,⟨(R Z998 u92 92),Z2158,Z3916,(R Z998 u92 92)⟩⟩,⟨⟨(R u70 Z276 70),Z1383,Z2482,(R Z4035 u32 32)⟩,⟨Z506,(R u50 Z1705 50),(R u63 (R u56 Z2814 56) 63),Z4138⟩,⟨(R u1 Z806 1),(R u70 Z1938 70),Z3424,(R u1 Z806 1)⟩,⟨(R u6 Z1067 6),Z2265,Z3940,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1502 u32 32),(R (R (R u50 Z2566 50) u58 58) u178 178),Z4057⟩,⟨(R Z577 u92 92),(R u43 Z1760 43),(R u57 Z2926 57),(R Z577 u92 92)⟩,⟨Z876,(R u71 Z2000 71),Z3635,Z876⟩,⟨(R u71 Z1144 71),Z2331,Z3962,(R u71 Z1144 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1155 71),Z2337,Z3970⟩,⟨Z315,Z1519,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4064 u32 32)⟩,⟨Z599,Z1778,(R (R Z3099 u122 122) u123 123),Z599⟩,⟨Z898,Z2011,Z3665,Z898⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z1234 57),Z2366,Z3994⟩,⟨(R u65 Z405 65),(R Z1583 u127 127),Z2700,(R Z4087 u60 60)⟩,⟨(R u70 Z676 70),Z1840,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z676 70)⟩,⟨Z945,(R u57 (R u43 Z2076 43) 57),Z3905,Z945⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1344 u59 59) u155 155),Z2435,Z4020⟩,⟨Z468,(R u1 Z1649 1),(R u56 Z2768 56),Z4111⟩,⟨Z746,Z1883,Z3373,Z746⟩,⟨Z1013,(R (R Z2167 u105 105) u122 122),Z3923,Z1013⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1451 u61 61) u157 157),(R u57 (R u50 Z2490 50) 57),Z4042⟩,⟨Z529,Z1721,Z2844,Z4153⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1950 70),Z3469,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1095 70),(R Z2271 u107 107),Z3946,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z1167 56),Z2342,Z3976⟩,⟨(R u71 (R u70 Z342 70) 71),Z1525,(R (R Z2642 u113 113) u123 123),Z4069⟩,⟨(R Z628 u69 69),Z1799,(R (R Z3103 u92 92) u123 123),(R Z628 u69 69)⟩,⟨Z911,Z2022,Z3749,Z911⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1281,Z2371,Z4004⟩,⟨Z433,Z1622,(R Z2749 u113 113),(R Z4093 u32 32)⟩,⟨(R u7 Z691 7),Z1847,Z3303,(R u7 Z691 7)⟩,⟨Z952,(R u57 Z2083 57),Z3909,Z952⟩⟩,⟨⟨(R u6 Z263 6),Z1365,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z4026⟩,⟨(R u43 Z481 43),(R u65 Z1670 65),(R (R Z2802 u114 114) u120 120),Z4118⟩,⟨Z775,(R u6 Z1909 6),Z3380,Z775⟩,⟨(R Z1027 u5 5),(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),Z3929,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 Z296 7),Z1481,(R u57 Z2499 57),Z4048⟩,⟨(R (R Z549 u44 44) u140 140),(R Z1743 u114 114),(R (R Z2856 u120 120) u127 127),Z4160⟩,⟨(R u50 Z854 50),(R u7 Z1965 7),Z3519,(R u50 Z854 50)⟩,⟨(R u70 Z1103 70),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3951,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,Z2348,Z3982⟩,⟨Z368,Z1534,Z2681,Z4075⟩,⟨(R u6 Z648 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u125 (R u121 Z3138 121) 125),(R u6 Z648 6)⟩,⟨Z926,Z2038,Z3866,Z926⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1294 u58 58) u154 154),Z2379,(R Z4010 u60 60)⟩,⟨Z443,(R Z1634 u92 92),(R u56 Z2756 56),(R (R Z4099 u32 32) u60 60)⟩,⟨(R u71 Z717 71),Z1851,(R (R Z3314 u120 120) u127 127),(R u71 Z717 71)⟩,⟨Z978,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3913 u32 32),Z978⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1373 u92 92) u123 123),Z2474,Z4032⟩,⟨Z495,Z1693,(R u63 (R u56 Z2811 56) 63),Z4134⟩,⟨Z789,(R u6 Z1923 6),Z3386,Z789⟩,⟨(R Z1056 u69 69),Z2262,Z3935,(R Z1056 u69 69)⟩⟩,⟨⟨(R u71 Z303 71),Z1490,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4052⟩,⟨Z560,(R u43 Z1748 43),(R (R (R u56 Z2883 56) u64 64) u184 184),Z560⟩,⟨(R u50 Z863 50),(R u71 Z1993 71),Z3602,(R u50 Z863 50)⟩,⟨(R Z1132 u151 151),(R Z2324 u105 105),Z3956,(R Z1132 u151 151)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z1220 57),Z2358,Z3988⟩,⟨(R u1 Z382 1),Z1561,(R (R Z2694 u114 114) u120 120),Z4081⟩,⟨(R u70 Z664 70),Z1834,(R (R u125 Z3155 125) u127 127),(R u70 Z664 70)⟩,⟨Z933,(R Z2062 u120 120),Z3900,Z933⟩⟩,⟨⟨Z187,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2429 u107 107) u127 127),Z4016⟩,⟨Z459,(R Z1639 u92 92),(R u56 (R u50 Z2764 50) 56),Z4105⟩,⟨(R u71 Z729 71),(R Z1874 u5 5),Z3320,(R u71 Z729 71)⟩,⟨(R Z1001 u92 92),Z2161,Z3917,(R Z1001 u92 92)⟩⟩,⟨⟨(R u70 Z277 70),Z1389,Z2483,Z4036⟩,⟨(R Z522 u107 107),(R u50 Z1707 50),(R u63 (R u56 Z2815 56) 63),Z4141⟩,⟨(R u1 Z809 1),(R u70 Z1941 70),Z3441,(R u1 Z809 1)⟩,⟨(R u6 Z1071 6),Z2266,Z3941,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z311 71),Z1508,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4058⟩,⟨(R Z578 u92 92),(R u43 Z1763 43),(R u57 Z2927 57),(R Z578 u92 92)⟩,⟨Z882,(R u71 Z2002 71),Z3641,Z882⟩,⟨(R u71 Z1148 71),Z2332,Z3963,(R u71 Z1148 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1156 71),Z2339,(R Z3973 u60 60)⟩,⟨(R u7 (R u6 Z317 6) 7),Z1520,Z2627,Z4065⟩,⟨(R Z601 u5 5),Z1784,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z601 u5 5)⟩,⟨Z902,Z2016,Z3670,Z902⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1235 57),Z2367,Z3998⟩,⟨Z421,(R Z1584 u127 127),(R (R Z2721 u61 61) u181 181),Z4088⟩,⟨(R u70 Z677 70),Z1841,Z3200,(R u70 Z677 70)⟩,⟨Z947,(R u57 (R u43 Z2078 43) 57),Z3906,Z947⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1345 u59 59) u155 155),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z4021⟩,⟨Z469,(R u1 Z1653 1),(R u50 Z2771 50),Z4114⟩,⟨Z752,Z1889,Z3375,Z752⟩,⟨Z1019,(R (R Z2168 u105 105) u122 122),Z3924,Z1019⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1453 u61 61) u157 157),(R u57 (R u50 Z2493 50) 57),Z4043⟩,⟨Z533,Z1724,Z2845,(R Z4155 u60 60)⟩,⟨Z845,(R u70 Z1951 70),Z3470,Z845⟩,⟨(R u70 Z1097 70),(R Z2274 u107 107),Z3947,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1170 56),Z2343,Z3979⟩,⟨(R u71 (R u70 Z343 70) 71),Z1526,(R Z2643 u113 113),Z4071⟩,⟨(R u6 Z638 6),Z1800,(R (R Z3104 u92 92) u122 122),(R u6 Z638 6)⟩,⟨Z913,(R u56 Z2023 56),Z3756,Z913⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1291 u58 58) u154 154),Z2372,Z4005⟩,⟨Z434,Z1623,Z2753,(R Z4094 u32 32)⟩,⟨(R u7 Z697 7),Z1848,Z3306,(R u7 Z697 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z2117,Z3910,(R (R Z974 u52 52) u148 148)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4027⟩,⟨(R u43 Z484 43),(R u65 Z1673 65),Z2806,(R Z4120 u60 60)⟩,⟨Z777,(R u6 Z1912 6),Z3382,Z777⟩,⟨(R Z1051 u69 69),(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),Z3930,(R Z1051 u69 69)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1486,(R u57 Z2502 57),Z4049⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1744 u114 114),(R u56 Z2875 56),(R Z4165 u60 60)⟩,⟨Z856,(R u7 Z1971 7),Z3521,Z856⟩,⟨Z1105,(R u125 Z2305 125),Z3952,Z1105⟩⟩⟩,⟨⟨⟨Z35,Z1200,Z2351,Z3983⟩,⟨(R u1 Z373 1),(R u63 Z1547 63),Z2682,(R Z4077 u32 32)⟩,⟨(R u6 Z651 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u125 (R u121 Z3148 121) 125),(R u6 Z651 6)⟩,⟨Z928,Z2048,Z3868,Z928⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1312,Z2380,Z4011⟩,⟨Z446,(R Z1635 u92 92),(R u56 Z2757 56),(R Z4100 u32 32)⟩,⟨(R u71 Z720 71),Z1852,Z3317,(R u71 Z720 71)⟩,⟨Z981,(R (R Z2142 u58 58) u170 170),(R Z3914 u32 32),Z981⟩⟩,⟨⟨(R u70 Z274 70),Z1377,Z2475,Z4033⟩,⟨Z501,(R u50 Z1696 50),(R u56 Z2812 56),Z4135⟩,⟨(R u1 Z795 1),(R u6 Z1925 6),Z3415,(R u1 Z795 1)⟩,⟨Z1057,Z2263,Z3936,Z1057⟩⟩,⟨⟨(R u71 Z308 71),Z1491,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4054⟩,⟨Z566,(R u43 Z1751 43),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z566⟩,⟨Z872,(R u71 Z1994 71),Z3613,Z872⟩,⟨(R u71 Z1139 71),Z2329,Z3957,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1223 57),Z2360,(R Z3990 u32 32)⟩,⟨(R u1 Z385 1),Z1565,(R (R Z2695 u114 114) u120 120),Z4082⟩,⟨(R u70 Z667 70),Z1836,Z3158,(R u70 Z667 70)⟩,⟨Z937,(R Z2063 u120 120),Z3901,Z937⟩⟩,⟨⟨Z188,(R (R Z1320 u89 89) u122 122),(R (R Z2431 u107 107) u127 127),Z4017⟩,⟨Z460,Z1640,(R u56 (R u50 Z2765 50) 56),Z4107⟩,⟨(R u71 Z730 71),(R Z1875 u5 5),Z3321,(R u71 Z730 71)⟩,⟨(R Z1002 u92 92),(R (R Z2164 u105 105) u122 122),Z3918,(R Z1002 u92 92)⟩⟩,⟨⟨(R u70 Z278 70),Z1428,Z2485,Z4037⟩,⟨(R Z526 u107 107),(R u50 Z1710 50),(R u63 Z2817 63),Z4142⟩,⟨(R u65 Z821 65),(R u70 Z1944 70),Z3443,(R u65 Z821 65)⟩,⟨(R u6 Z1073 6),Z2267,Z3943,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z312 71),Z1511,Z2594,(R Z4060 u60 60)⟩,⟨(R Z579 u92 92),Z1769,(R u57 Z2928 57),(R Z579 u92 92)⟩,⟨(R Z894 u114 114),(R u71 Z2003 71),Z3642,(R Z894 u114 114)⟩,⟨(R u71 Z1150 71),Z2333,Z3964,(R u71 Z1150 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
