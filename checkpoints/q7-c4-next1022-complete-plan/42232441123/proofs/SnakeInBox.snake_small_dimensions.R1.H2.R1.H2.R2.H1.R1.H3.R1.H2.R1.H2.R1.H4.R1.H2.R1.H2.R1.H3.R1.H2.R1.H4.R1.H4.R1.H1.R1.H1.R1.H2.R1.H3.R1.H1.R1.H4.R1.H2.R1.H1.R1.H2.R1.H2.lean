import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2268668 : Store4 := (node (node (node (node (node (lf 155655) (lf 56630687883331) (lf 25502392380) (lf 117659019165736)) (node (lf 1812127763) (lf 12396576851988690042896) (lf 3195163) (lf 1812127763)) (node (lf 3557105701) (lf 6376087631) (lf 3539307) (lf 3557105701)) (node (lf 3825639465) (lf 130857723322570) (lf 196615) (lf 3825639465))) (node (node (lf 1105927) (lf 5436416009) (lf 140203773386943) (lf 17046683700)) (node (lf 10330428900450345598996) (lf 1531270608053633044) (lf 3391803) (lf 10330428900450345598996)) (node (lf 10994736874783114616866) (lf 140202699612319) (lf 3539321) (lf 10994736874783114616866)) (node (lf 8389107771) (lf 139104127639757) (lf 15435874311) (lf 8389107771))) (node (node (lf 1417361) (lf 129207314800843) (lf 3350935) (lf 138551887888456)) (node (lf 2214830101) (lf 122060287959190) (lf 3178833) (lf 2214830101)) (node (lf 3288719403) (lf 7181492323) (lf 57349) (lf 3288719403)) (node (lf 69823216705583) (lf 16040911055) (lf 1187898) (lf 69823216705583))) (node (node (lf 1433735) (lf 6376005711) (lf 3260687) (lf 128657491050586)) (node (lf 4228112407) (lf 122060556427466) (lf 3391835) (lf 4228112407)) (node (lf 3288703017) (lf 130857387475110) (lf 14228168788) (lf 3288703017)) (node (lf 6644359235) (lf 130857723101360) (lf 11274616856) (lf 6644359235)))) (node (node (node (lf 1597573) (lf 127007083520195) (lf 140754468831420) (lf 136350717116456)) (node (lf 29139004497941) (lf 6107603027) (lf 3309867) (lf 29139004497941)) (node (lf 127005338443943) (lf 8523604055) (lf 3482023) (lf 127005338443943)) (node (lf 66524279119913) (lf 130857655943338) (lf 425991) (lf 66524279119913))) (node (node (lf 581639) (lf 119311039013061) (lf 140203706269886) (lf 14630469690)) (node (lf 32437539397651) (lf 118761551593620) (lf 3350935) (lf 32437539397651)) (node (lf 3020251173) (lf 1004422578034032798) (lf 3391869) (lf 3020251173)) (node (lf 68723570860077) (lf 1135037413930401964) (lf 16644104312) (lf 68723570860077))) (node (node (lf 1679493) (lf 1679437) (lf 3514795) (lf 126458065109076)) (node (lf 12684861595) (lf 136903762043093) (lf 3391829) (lf 12684861595)) (node (lf 7449600047) (lf 6644342821) (lf 1089553) (lf 7449600047)) (node (lf 4228358201) (lf 140203773485287) (lf 14362001425) (lf 4228358201))) (node (node (lf 1695919) (lf 7449731143) (lf 3227925) (lf 128658296356966)) (node (lf 12819095703) (lf 121510733455565) (lf 3375457) (lf 12819095703)) (node (lf 797232803100295312) (lf 6912811049) (lf 14630821978) (lf 797232803100295312)) (node (lf 13624729795) (lf 811091) (lf 14227767320) (lf 13624729795)))) (node (node (node (lf 73733) (lf 118211393151171) (lf 69826438225983) (lf 13422362676)) (node (lf 10470203524) (lf 5839151171) (lf 3309873) (lf 10470203524)) (node (lf 792726454291169416) (lf 69825364451415) (lf 3506547) (lf 792726454291169416)) (node (lf 8120639513) (lf 7315742765) (lf 13422362631) (lf 8120639513))) (node (node (lf 1630343) (lf 1663051) (lf 17249050873) (lf 16912449594)) (node (lf 10404224882845128286226) (lf 12617996332616565440534) (lf 3522881) (lf 10404224882845128286226)) (node (lf 11879686315) (lf 23623090256) (lf 3506557) (lf 11879686315)) (node (lf 68723570810925) (lf 69826438324271) (lf 17046757502) (lf 68723570810925))) (node (node (lf 918828892453732484) (lf 13758980293) (lf 3178765) (lf 139652204838996)) (node (lf 14832607389) (lf 136354006221000) (lf 3539285) (lf 14832607389)) (node (lf 11745452199) (lf 1603340847549022244) (lf 11274616837) (lf 11745452199)) (node (lf 1441185969646010416) (lf 140203773452495) (lf 15435874321) (lf 1441185969646010416))) (node (node (lf 401425) (lf 13893198023) (lf 3227927) (lf 136355146301546)) (node (lf 270365) (lf 139103053766813) (lf 3514795) (lf 270365)) (node (lf 1387141674136010772) (lf 1925227) (lf 16643981317) (lf 1387141674136010772)) (node (lf 5704818755) (lf 141303956054201) (lf 15704342552) (lf 5704818755)))) (node (node (node (lf 1122437) (lf 7896134315035445444742) (lf 1720444884026638398) (lf 15435874356)) (node (lf 10256777031044682629126) (lf 1744981) (lf 3473717) (lf 10256777031044682629126)) (node (lf 1400875) (lf 122610245099727) (lf 3408249) (lf 1400875)) (node (lf 1414164371814563866) (lf 8389500973) (lf 14362001415) (lf 1414164371814563866))) (node (node (lf 900799099506311300) (lf 12175256455500821782594) (lf 3219847) (lf 119860189937736)) (node (lf 1286173) (lf 122610110881991) (lf 3162443) (lf 1286173)) (node (lf 11879686309) (lf 843875) (lf 3408255) (lf 11879686309)) (node (lf 4228341807) (lf 17114718443) (lf 11275477032) (lf 4228341807))) (node (node (lf 9961593105864873607174) (lf 14832738501) (lf 3326221) (lf 136353804124246)) (node (lf 4228128799) (lf 1558297154224275530) (lf 3473751) (lf 4228128799)) (node (lf 16040583343) (lf 15973802150) (lf 475141) (lf 16040583343)) (node (lf 1441184869865881632) (lf 17248936113) (lf 16644186232) (lf 1441184869865881632))) (node (node (lf 1712273) (lf 16040714439) (lf 3424537) (lf 139654620758136)) (node (lf 1351717) (lf 1135028616763637916) (lf 3359083) (lf 1351717)) (node (lf 1368215) (lf 13355938164705535475786) (lf 17046741118) (lf 1368215)) (node (lf 117111747322053) (lf 16711876792) (lf 11274715176) (lf 117111747322053))))) (node (node (node (node (lf 286727) (lf 56630687948871) (lf 141304224653533) (lf 119858042454056)) (node (lf 1220629) (lf 14027448521) (lf 3244315) (lf 1220629)) (node (lf 3557138469) (lf 8523604059) (lf 3211631) (lf 3557138469)) (node (lf 3825639449) (lf 130857723322538) (lf 1105944) (lf 3825639449))) (node (node (lf 73735) (lf 119310502125765) (lf 140754603065566) (lf 13422362682)) (node (lf 10330428900450345598984) (lf 186922681532436) (lf 3440955) (lf 10330428900450345598984)) (node (lf 129204361732267) (lf 140202699579599) (lf 3187075) (lf 129204361732267)) (node (lf 33539064504365) (lf 139104127639725) (lf 15436144742) (lf 33539064504365))) (node (node (lf 1679505) (lf 129207314768067) (lf 3416479) (lf 139651399532616)) (node (lf 4093911069) (lf 118761685827734) (lf 3260753) (lf 4093911069)) (node (lf 4228259887) (lf 6913024067) (lf 1105925) (lf 4228259887)) (node (lf 17114325167) (lf 16040911023) (lf 13422960712) (lf 17114325167))) (node (node (lf 1695879) (lf 7449747535) (lf 3293455) (lf 136354072559706)) (node (lf 10671579287) (lf 122060556427418) (lf 3440987) (lf 10671579287)) (node (lf 11215841098488869093392) (lf 991335) (lf 14362001413) (lf 11215841098488869093392)) (node (lf 6644392003) (lf 1153052362329948336) (lf 426008) (lf 6644392003)))) (node (node (node (lf 1597575) (lf 118211393167559) (lf 140754468700348) (lf 138549740404776)) (node (lf 46732801155093) (lf 5704933443) (lf 3178801) (lf 46732801155093)) (node (lf 15503532199) (lf 8523604047) (lf 3359091) (lf 15503532199)) (node (lf 66524279119897) (lf 1941613) (lf 1105972) (lf 66524279119897))) (node (node (lf 1122439) (lf 936859236700815496) (lf 141304359002361) (lf 15435874362)) (node (lf 50031738724379) (lf 120960574849172) (lf 3408193) (lf 50031738724379)) (node (lf 7315234859) (lf 1144036915530088606) (lf 3416479) (lf 7315234859)) (node (lf 68723570860061) (lf 1957999) (lf 16912449543) (lf 68723570860061))) (node (node (lf 1417373) (lf 5436448843) (lf 3547567) (lf 128657088397396)) (node (lf 14832345243) (lf 136903762043081) (lf 3424597) (lf 14832345243)) (node (lf 11879702695) (lf 892997) (lf 1187973) (lf 11879702695)) (node (lf 4228358177) (lf 131407411994831) (lf 14362484822) (lf 4228358177))) (node (node (lf 927837191354318982) (lf 7449862223) (lf 3277077) (lf 136354877866086)) (node (lf 14966579351) (lf 139103053766869) (lf 3408225) (lf 14966579351)) (node (lf 1387141674337476644) (lf 991305) (lf 15435874309) (lf 1387141674337476644)) (node (lf 111063963566275) (lf 24831082578) (lf 14362001432) (lf 111063963566275)))) (node (node (node (lf 172037) (lf 127007486173379) (lf 210015244632158) (lf 14227767348)) (node (lf 1237015) (lf 5839151123) (lf 3375413) (lf 1237015)) (node (lf 828755251310133384) (lf 69825364451407) (lf 3539315) (lf 828755251310133384)) (node (lf 16711622825) (lf 68726792478797) (lf 13422878792) (lf 16711622825))) (node (node (lf 40134926082057) (lf 58829979623499) (lf 3162371) (lf 17046683706)) (node (lf 10404368998033204142098) (lf 1540282755446358038) (lf 3547567) (lf 10404368998033204142098)) (node (lf 11611234469) (lf 23623090208) (lf 3539325) (lf 11611234469)) (node (lf 68723570810909) (lf 69826438291535) (lf 196625) (lf 68723570810909))) (node (node (lf 385031) (lf 14832738507) (lf 3195149) (lf 119861129461846)) (node (lf 1302559) (lf 136354006204616) (lf 3359063) (lf 1302559)) (node (lf 12819226795) (lf 7449927751) (lf 11275378728) (lf 12819226795)) (node (lf 1441185969646010400) (lf 140203773452463) (lf 15436226662) (lf 1441185969646010400))) (node (node (lf 663569) (lf 14966972619) (lf 3277079) (lf 138554169589866)) (node (lf 270361) (lf 139103053717709) (lf 3375461) (lf 270361)) (node (lf 11363464596172608667668) (lf 61030211084363) (lf 16644087928) (lf 11363464596172608667668)) (node (lf 5704851525) (lf 17181909208) (lf 16643981336) (lf 5704851525)))) (node (node (node (lf 1220741) (lf 8486430125394151096454) (lf 141304358887647) (lf 15704342580)) (node (lf 14429708439) (lf 186922681647172) (lf 3506485) (lf 14429708439)) (node (lf 58827831877675) (lf 140202699612375) (lf 3424633) (lf 58827831877675)) (node (lf 1548349) (lf 16980484331) (lf 14362402902) (lf 1548349))) (node (node (lf 368669) (lf 12175328513094859710530) (lf 3227907) (lf 126457259802696)) (node (lf 2214830107) (lf 122610110881943) (lf 3244363) (lf 2214830107)) (node (lf 12685025453) (lf 876643) (lf 3441023) (lf 12685025453)) (node (lf 4228341791) (lf 16040943823) (lf 426001) (lf 4228341791))) (node (node (lf 1302673) (lf 15906480325) (lf 3162383) (lf 138552827412566)) (node (lf 6375612447) (lf 1558297154224275482) (lf 3490135) (lf 6375612447)) (node (lf 8781505959783715651750) (lf 130857387475110) (lf 1089594) (lf 8781505959783715651750)) (node (lf 1597507) (lf 17248919761) (lf 16912449553) (lf 1597507))) (node (node (lf 1543675923) (lf 16040845519) (lf 3490073) (lf 139654889193596)) (node (lf 29139809902627) (lf 1135028616360984732) (lf 3391851) (lf 29139809902627)) (node (lf 12819161239) (lf 13355938164705535475754) (lf 139271) (lf 12819161239)) (node (lf 918844288368394372) (lf 2072701) (lf 11274764328) (lf 918844288368394372))))) (node (node (node (node (lf 548871) (lf 98531217785703672605851654) (lf 141304224522429) (lf 126455112319016)) (node (lf 29138736029715) (lf 941365585509941392) (lf 3277083) (lf 29138736029715)) (node (lf 11544076420) (lf 6376087583) (lf 3285391) (lf 11544076420)) (node (lf 8120639541) (lf 1071986469458493610) (lf 11274616839) (lf 8120639541))) (node (node (lf 188423) (lf 119311039013063) (lf 140754603065534) (lf 14227767354)) (node (lf 10330428900450345582600) (lf 120960776315076) (lf 3473723) (lf 10330428900450345582600)) (node (lf 11678351531) (lf 140202699579551) (lf 3219847) (lf 11678351531)) (node (lf 33539064504349) (lf 16980484301) (lf 15704580202) (lf 33539064504349))) (node (node (lf 1286277) (lf 981897982156300482) (lf 3449251) (lf 117661971955796)) (node (lf 4093878293) (lf 122060220711062) (lf 3342673) (lf 4093878293)) (node (lf 7449485359) (lf 6913024035) (lf 1089543) (lf 7449485359)) (node (lf 17114325151) (lf 17114718415) (lf 14227767313) (lf 17114325151))) (node (node (lf 1433759) (lf 5302214727) (lf 3326223) (lf 138553095848026)) (node (lf 12819095707) (lf 120960977551514) (lf 3490139) (lf 12819095707)) (node (lf 11879702701) (lf 843849) (lf 14362386518) (lf 11879702701)) (node (lf 13356277955) (lf 140753461969072) (lf 475160) (lf 13356277955)))) (node (node (node (lf 13020217476) (lf 127007486189767) (lf 139104060407996) (lf 139649252048936)) (node (lf 46732801187861) (lf 5704933395) (lf 3244337) (lf 46732801187861)) (node (lf 15503581351) (lf 8523603999) (lf 3391859) (lf 15503581351)) (node (lf 3825541145) (lf 8389501035) (lf 475143) (lf 3825541145))) (node (node (lf 1237127) (lf 972891882211819656) (lf 17249067261) (lf 15704342586)) (node (lf 50031738740763) (lf 1761367) (lf 3440961) (lf 50031738740763)) (node (lf 3288703013) (lf 1144036915530023070) (lf 3441021) (lf 3288703013)) (node (lf 4094074925) (lf 69826438324327) (lf 16912539772) (lf 4094074925))) (node (node (lf 1679517) (lf 7315497035) (lf 3383707) (lf 136353669906516)) (node (lf 12684861589) (lf 136903762026697) (lf 3473749) (lf 12684861589)) (node (lf 12819243183) (lf 565285) (lf 196613) (lf 12819243183)) (node (lf 4228325409) (lf 140203773485263) (lf 14630469649) (lf 4228325409))) (node (node (lf 139273) (lf 14966989007) (lf 3293461) (lf 138553901154406)) (node (lf 14966841503) (lf 121510733455517) (lf 3440993) (lf 14966841503)) (node (lf 1387141674337476628) (lf 991273) (lf 15436128358) (lf 1387141674337476628)) (node (lf 1613893) (lf 2039929) (lf 14630469656) (lf 1613893)))) (node (node (node (lf 303109) (lf 127008023044291) (lf 210015244632126) (lf 14362001460)) (node (lf 47830836387863) (lf 6107586627) (lf 3391797) (lf 47830836387863)) (node (lf 828759099802173576) (lf 69825364451359) (lf 3252619) (lf 828759099802173576)) (node (lf 1414164371881812010) (lf 68726792478765) (lf 14227767303) (lf 1414164371881812010))) (node (node (lf 79791760605864921497911300) (lf 58829979639883) (lf 3187075) (lf 116561655005256)) (node (lf 120407194837147) (lf 1540282755446259734) (lf 3227975) (lf 120407194837147)) (node (lf 12684992683) (lf 193520355377184) (lf 3359103) (lf 12684992683)) (node (lf 12684984476) (lf 13503516619794991923246) (lf 1187864) (lf 12684984476))) (node (node (lf 647175) (lf 15906480331) (lf 3260685) (lf 126458199326806)) (node (lf 2214846491) (lf 1794139) (lf 3408215) (lf 2214846491)) (node (lf 12819226791) (lf 13208364209366475784230) (lf 425989) (lf 12819226791)) (node (lf 1441185969645944864) (lf 9372022478413690945710) (lf 15704662122) (lf 1441185969645944864))) (node (node (lf 1187977) (lf 16040714443) (lf 3375385) (lf 139653681234026)) (node (lf 2885984291) (lf 139103053717661) (lf 3457381) (lf 2885984291)) (node (lf 1515687) (lf 59930564976683) (lf 16912449541) (lf 1515687)) (node (lf 5704884293) (lf 17181909176) (lf 16912449560) (lf 5704884293)))) (node (node (node (lf 1351813) (lf 1646665) (lf 141304358887615) (lf 16643981364)) (node (lf 117658348609670) (lf 186922681647124) (lf 3522869) (lf 117658348609670)) (node (lf 58827831894059) (lf 122610245099679) (lf 3449251) (lf 58827831894059)) (node (lf 4094124085) (lf 15906726093) (lf 14630469639) (lf 4094124085))) (node (node (lf 9887797121271134814212) (lf 120410416455883) (lf 3260675) (lf 128656283091016)) (node (lf 1946378261) (lf 122609976533143) (lf 3260747) (lf 1946378261)) (node (lf 15906250925) (lf 811075) (lf 3506559) (lf 15906250925)) (node (lf 8523341883) (lf 16040943791) (lf 1187892) (lf 8523341883))) (node (node (lf 1695889) (lf 5436465227) (lf 3211535) (lf 139652339056726)) (node (lf 2080595991) (lf 1558297154224209946) (lf 3539287) (lf 2080595991)) (node (lf 1450033) (lf 15503769766) (lf 13422862408) (lf 1450033)) (node (lf 5033730115) (lf 140753462198480) (lf 16912621692) (lf 5033730115))) (node (node (lf 1812111379) (lf 1712209) (lf 3522841) (lf 1812111379)) (node (lf 3557072931) (lf 1826911) (lf 3441003) (lf 3557072931)) (node (lf 104465954029718) (lf 13355938164155175485482) (lf 1105937) (lf 104465954029718)) (node (lf 1630279) (lf 25502392428) (lf 109962437656616) (lf 1630279))))) (node (node (node (node (lf 9518817198302440767492) (lf 118210990497987) (lf 140754468831452) (lf 128654135607336)) (node (lf 46732801122323) (lf 5839167571) (lf 3162411) (lf 46732801122323)) (node (lf 11745435815) (lf 6376054863) (lf 3309935) (lf 11745435815)) (node (lf 31339638497305) (lf 129758144315562) (lf 11275395112) (lf 31339638497305))) (node (node (lf 319495) (lf 114912455614601) (lf 140754602934462) (lf 14362001466)) (node (lf 1269787) (lf 120960776315028) (lf 3522875) (lf 1269787)) (node (lf 1417261) (lf 1144036915530088654) (lf 3375485) (lf 1417261)) (node (lf 68723570860085) (lf 16980484269) (lf 16643981319) (lf 68723570860085))) (node (node (lf 1417349) (lf 1053955576194228418) (lf 3482023) (lf 119860995244116)) (node (lf 10537361557) (lf 119311441764553) (lf 3375445) (lf 10537361557)) (node (lf 7449468971) (lf 7181459523) (lf 1106053) (lf 7449468971)) (node (lf 139650795946142) (lf 17114718383) (lf 14228267092) (lf 139650795946142))) (node (node (lf 1695903) (lf 7449731147) (lf 3178773) (lf 139652607492186)) (node (lf 14966579355) (lf 122060489179290) (lf 3318163) (lf 14966579355)) (node (lf 11879702697) (lf 843817) (lf 14630469637) (lf 11879702697)) (node (lf 13624713411) (lf 140753327751344) (lf 13422362648) (lf 13624713411)))) (node (node (node (lf 1089541) (lf 127008023060679) (lf 2089087) (lf 475188)) (node (lf 83418980732527781374738436) (lf 6107619411) (lf 3260721) (lf 83418980732527781374738436)) (node (lf 1384489) (lf 52232909938767) (lf 3424627) (lf 1384489)) (node (lf 8120639529) (lf 7315742797) (lf 1105978) (lf 8120639529))) (node (node (lf 1368199) (lf 972891882211803272) (lf 17249067257) (lf 16643981370)) (node (lf 50031738707987) (lf 1540282755446358086) (lf 3506497) (lf 50031738707987)) (node (lf 4094042157) (lf 1144036915261587614) (lf 3473789) (lf 4094042157)) (node (lf 8389107765) (lf 69826438324303) (lf 17046683655) (lf 8389107765))) (node (node (lf 1679533) (lf 5436448837) (lf 3211529) (lf 138552693194836)) (node (lf 14832345237) (lf 119311374647496) (lf 3490133) (lf 14832345237)) (node (lf 16040468655) (lf 7315431461) (lf 1089560) (lf 16040468655)) (node (lf 4094107681) (lf 140203773485231) (lf 14630920282) (lf 4094107681))) (node (node (lf 270353) (lf 16040730831) (lf 3211543) (lf 139653412798566)) (node (lf 270367) (lf 139103053766861) (lf 3490145) (lf 270367)) (node (lf 1387139475112755220) (lf 598057) (lf 15704563818) (lf 1387139475112755220)) (node (lf 46734412128323) (lf 25233924152) (lf 15435874328) (lf 46734412128323)))) (node (node (node (lf 565253) (lf 127008023109831) (lf 210015244501054) (lf 14630469684)) (node (lf 10256524826167014998022) (lf 6107586579) (lf 3424565) (lf 10256524826167014998022)) (node (lf 828759099802157192) (lf 69825364418591) (lf 3375481) (lf 828759099802157192)) (node (lf 1414164371881811994) (lf 8389501005) (lf 14228185172) (lf 1414164371881811994))) (node (node (lf 756683911430455428) (lf 58829979607107) (lf 3195139) (lf 117661166649416)) (node (lf 10604478619) (lf 12617996332616565440534) (lf 3342663) (lf 10604478619)) (node (lf 15906218155) (lf 23622975520) (lf 3383707) (lf 15906218155)) (node (lf 1564735) (lf 16040943847) (lf 11274616849) (lf 1564735))) (node (node (lf 647215) (lf 15906513101) (lf 3293453) (lf 128657222615126)) (node (lf 2214846487) (lf 50033349713947) (lf 3424599) (lf 2214846487)) (node (lf 16040452263) (lf 15973802182) (lf 1089588) (lf 16040452263)) (node (lf 1441185969377509408) (lf 16040960177) (lf 16643981329) (lf 1441185969377509408))) (node (node (lf 1450129) (lf 14966972615) (lf 3408153) (lf 138555109113976)) (node (lf 6644129827) (lf 995415378645057692) (lf 3457383) (lf 6644129827)) (node (lf 12819308711) (lf 61030076801067) (lf 16912523388) (lf 12819308711)) (node (lf 117111478853827) (lf 140754200232120) (lf 17046683672) (lf 117111478853827)))) (node (node (node (lf 1613957) (lf 5436416069) (lf 141304358756543) (lf 16912449588)) (node (lf 18143619768341) (lf 1531270608053633044) (lf 3359035) (lf 18143619768341)) (node (lf 58827831861283) (lf 140202699612367) (lf 3506553) (lf 58827831861283)) (node (lf 4094124077) (lf 15906726061) (lf 14630838362) (lf 4094124077))) (node (node (lf 1286289) (lf 120410416439491) (lf 3326211) (lf 136352864600136)) (node (lf 4093878299) (lf 122060287959238) (lf 3342667) (lf 4093878299)) (node (lf 15906349229) (lf 811043) (lf 3539327) (lf 15906349229)) (node (lf 8523341855) (lf 17114718439) (lf 475153) (lf 8523341855))) (node (node (lf 1302663) (lf 5436465223) (lf 3244303) (lf 126458467762266)) (node (lf 6375596059) (lf 122610379350219) (lf 3359067) (lf 6375596059)) (node (lf 3288719401) (lf 130857387475110) (lf 14227767301) (lf 3288719401)) (node (lf 5033746499) (lf 140753462198448) (lf 17046839422) (lf 5033746499))) (node (node (lf 5570207763) (lf 5436448841) (lf 3162395) (lf 5570207763)) (node (lf 29140078370853) (lf 6376087639) (lf 3457387) (lf 29140078370853)) (node (lf 1515577) (lf 131407546245323) (lf 1187975) (lf 1515577)) (node (lf 56630687899719) (lf 208915598770236) (lf 116559507521576) (lf 56630687899719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c33ec10b06b9 0x1a06222852c8cff 0x1172341c45d00b1 0x1c02c84370a4a) (w 0x1a1e10782be8d0b 0xb82344c1af07fd 0x142345c241063e 0x13021d0c3a30742)) (q (w 0x12e625c83a38a46 0x108a1d1c3a308b5 0xe9c028468d8856 0x10cc29184508d1f) (w 0x1a348c007007a 0x10e422944338866 0x114e22e8439807a 0x1022349c42d080d))) (q (q (w 0xbbc0284695885a 0x1a6622684c68d2f 0x134a34dc3b90849 0x111c27a46998d32) (w 0x1a7e21684248d3b 0x146227bc50909ed 0xf1421146a18a56 0x109a352c42d0d47)) (q (w 0x95420346a7885a 0x1aae21784228d53 0x13e2356c15900d5 0x1abe29384f98a6e) (w 0x1ac619d838d06f1 0x1ab2359c3b70711 0xb2416046ad84f2 0x1aa612986a88d6b)))) (q (q (q (w 0x125235bc1a702d5 0xefc1f246a18d42 0x1aee16382c28d73 0xaba35ec289053d) (w 0xc3e147830f0406 0x117c25ac5150969 0x135c28e853a8d7f 0x1b0e10786ba8d83)) (q (w 0x1b1600a801302dd 0xb1224fc44d093d 0x14dc29a46c78636 0x1262365c5170d93) (w 0x14ac26444998d3a 0x1b36278849a8d3b 0x1b460b786cf899e 0xfba369c449099d))) (q (q (w 0x14641f746cb8d96 0x132436bc4430dab 0x1276225849c8db3 0x125236dc24305cd) (w 0xc0c20b46d78dae 0x1b7e16583f28dbb 0xb241f946e1885e 0x5c00986bc8dc7)) (q (w 0x1b9616483f88d7b 0x1b9e22185290801 0x1464374c52b0a51 0x1bb61df84248dd7) (w 0xa7a377c1a10801 0x14d420b429f850e 0x1bce24986f1889a 0x1174240c5250901))))) (q (q (q (q (w 0x105222ec0590166 0x11fa37ac41704d6 0x111428d447f8a46 0xd561d683548def) (w 0x147c37cc4f108f5 0x1bf629584948df7 0x12aa131c2630825 0x1b142aa46ff8dfa)) (q (w 0x29423b8443092a 0x155224ac0130022 0x13b224ac4950306 0x132c19b8445888a) (w 0x1c0e0bf83f48e03 0x1252382c15500d5 0x1b24274449581e6 0x1c2610783568e0f))) (q (q (w 0x105a385c3d10845 0x42c1ac470d8612 0x1c4634084ca8e1f 0x1a3a340c681092d) (w 0x1a0420043a5874a 0x1c4e0c983f88d1f 0x13aa38ac3b30825 0xa8a38bc4c90a56)) (q (w 0x110423247018e02 0x4c151444180b2 0x9841314017802e 0x98e29b84d284c3) (w 0xaba232c51d09ad 0x7fc184870d0d82 0x1c6e0d784008e33 0x1c7622685350e19)))) (q (q (q (w 0x153238fc3b90d55 0xefc1ac4495892a 0x1c860c283ee8a9b 0x1c8e1e2828307c9) (w 0x17f234bc2f10d2d 0x1812392c36506ce 0x1c96392863b06de 0x1c9e0c380330149)) (q (w 0xf9a394c36f0b85 0x10402180790752 0x1cb61e183e48e57 0x19c2397c10b0229) (w 0xce419d866b076e 0x1cce17a83a48e63 0x1a4239ac40b0812 0x2ac05782370466))) (q (q (w 0x46c08f82db05b2 0x118c2738506846f 0x5b239bc059076a 0x1dc39547398116) (w 0x1cee1c683fc8e57 0x10ca39ec1ff055d 0x7b41154433886a 0xdac2e1443583fa)) (q (w 0x1d06045829c8e7f 0x172c2da8743850e 0x62c1f747458596 0x1146228803c8e8f) (w 0x1e403b842d0d71 0x1d2e0ce816a8e93 0xd8c2e9474d830a 0x16d4045829e8e9f)))))) (q (q (q (q (q (w 0xb2c2de85c70b96 0xd342ec85c3059a 0x5b214fc36306ca 0xe34344434d8112) (w 0xdec12682388d13 0x132414f423986fa 0x1d241d483e0849b 0x1dc0218041077e)) (q (w 0x114c02c429f80f2 0x10de292843688a7 0x1dc03a810b0221 0x93612685d301f2) (w 0xb242e181f30b8d 0x10c41f345258596 0x1d4e1c683fe8ea3 0x16f23aac43107e9))) (q (q (w 0x9343abc5b90202 0x1d661b685d8849b 0xfba148c2910865 0xdb42dc811702fe) (w 0x146407c807700ea 0x45a3adc24d0886 0x1d7603b80750326 0x45e03b8075022d)) (q (w 0x4043afc1930b71 0x1d8e07980a08ec3 0x1d6c2ec87610b79 0x1d6c08b87568eb7) (w 0xc2420940f981f2 0x112e22584b0822f 0x1772258c53f03a6 0x1dc1c5838d0ea2)))) (q (q (q (w 0x91c173475180f2 0x1d6e0c883ee8eaf 0xff23b0c3ab0825 0xfbc28c84430a52) (w 0x113427483328ecb 0xa723b4c5350ecf 0x1d4397476b850e 0x16e43b6c19300ee)) (q (w 0x170c1b2836f0ba6 0xb343b585c68edf 0xabc21a83508ee3 0x113422384d309ea) (w 0x1d443b884c7099a 0x175419d807900ea 0xb342e3828701f2 0x3e63b785df0612))) (q (q (w 0x10d62e983670ebd 0x3e4217829f07ea 0xa7e143829a81f3 0x104c1d483ab07c1) (w 0x1dc02180410862 0x7cc14d43a980f2 0xee41cd83e2888f 0x1cfa266c07900ee)) (q (w 0x6742e044f5845a 0x8be11785c28e7f 0x13ac3afc0f30665 0x22c3b584c90886) (w 0x1dbe080816e8993 0x1dc62e384c90b69 0x16f2269c76709a5 0x1d9e2e582fd0ee2))))) (q (q (q (q (w 0x111619984450a35 0x146e0c880f307de 0xefc3a747718b6a 0x1dd60c885b48ee7) (w 0x16d43bbc08b0b79 0x3e621584cd01f2 0x7cc15786990535 0x1432266c28703fe)) (q (w 0x5b234cc4d50a56 0x133c224849b0e7e 0x16f40bf87450116 0x11262e385b5059e) (w 0x1cfe021803f05f5 0xa6a36cc6d90539 0xfe23a2c53d0da6 0xb2c11647798596))) (q (q (w 0x1dee03c8075041e 0x16e235fc6bf00b1 0xd8c1b685d30e5e 0x1dc03a83ef02fe) (w 0x93429283508efb 0x10c419d875107e6 0x13cc28b877d0bb2 0x14d429c844d0886)) (q (w 0xf9420183e0849b 0xeac201c07900ee 0x177c12684438826 0xd8c2ec424d8baa) (w 0xf9c2e9843109e7 0x1e403b8403076e 0x1d9c17e824d0736 0xc6c17b424d8e7e)))) (q (q (q (w 0x10c01f8767049a 0xbe421686e3049b 0x149601f80430636 0x14942ec87490e9d) (w 0xfc021831b05f2 0x72e0e583328a4b 0x5aa39fc1b70849 0xbac19647518202)) (q (w 0x1d9e126805d00b6 0x10043bec6e909d5 0x6f42e0477f8666 0x149c2268535082e) (w 0xbf42de81af0802 0x11362ef87670bba 0xdac11745258a4a 0x16e2117c07900ea))) (q (q (w 0xbac194453586da 0x1494126805d00b6 0xf941dc872a80bb 0x174126c07900ee) (w 0x1dc42ec405d889a 0x113417e805d085e 0x11360d3840080bb 0x13ba292c6af06f5)) (q (w 0xc0c22146af89e2 0x1d7c27784f10a7a 0x100a221c5b50606 0x110e22185df0ee6) (w 0x108c1df83650ba5 0x1d9e16685c30856 0x1dc63b6836f0b71 0x14f420187610bbd))))))) (q (q (q (q (q (q (w 0x7fc15784db09e2 0xbfc3b387710ba6 0xb242e185cb051e 0x17422185d9059a) (w 0xfc02182f705f2 0x117c02c44438b9e 0x1d860ce816c88bf 0x14ac08c84a10329)) (q (w 0x1d9e0de84148233 0x133e26786cd02d9 0xe341f083b70ba9 0x1b3603c80770716) (w 0x1dc601f804305f1 0x1dce22183f30862 0xeb41f1839b0ba9 0x175603c80770756))) (q (q (w 0x1dcc3c0c74f0bb1 0xabc0fe84f48f07 0x104c29d851d09ae 0x100c3a483ab0bbe) (w 0x1e0c221807900ea 0x1dc42e782ff051e 0x108a03ac7730bb2 0x135e2168403877e)) (q (w 0x85410781fb045d 0x1e0c03a85cb057e 0x110c02e854b0086 0xa8a03ac7730bb2) (w 0xfc05b422f83e6 0x15fc006405b80b6 0x13d610a84438a96 0x13c423d87770141)))) (q (q (q (w 0x1d6c0c880f30a3e 0xbac2e380930b6a 0x13d43a740a180ea 0x172c02e80a1058a) (w 0x14a436683fc8143 0x17743a785190a56 0xb1c343447b87de 0x2843ba847a8aff)) (q (w 0x13d421a83f88143 0xbec16482bf0592 0x176402e803f0086 0x1762021c5cb0142) (w 0xb9a21ac0a107e6 0x10c421a447b83d2 0x10e05085d90086 0x10d602d847b0885))) (q (q (w 0xfca23cc51d08f1 0x17421a447b8856 0xd942e1443580ea 0x176402182cb09eb) (w 0x174a021c5cb0142 0xb140bc804306ba 0x10e02e85cb086a 0xbac218844907e9)) (q (w 0x1cac02182ad00ea 0x13c429e83a88143 0xc24079833309de 0x5e62da842f0bbe) (w 0xfca050c0430142 0x10e050804302f2 0xb9a050c51d0995 0xd5a02dc24300b6))))) (q (q (q (q (w 0x16c2214179876e 0x10e021807500ba 0x25c230850508e5 0x7c155405b80b2) (w 0x1a64157405d8036 0x3341d2407587d6 0x79c12342ad8036 0x10d60c983f48753)) (q (w 0xb92224c52308b5 0xcec334445b8192 0x16a403544738672 0x71419284268997) (w 0x1a6609d81b489df 0x1b3620383e701a2 0x18a4223c289088d 0xaa2395c6250c46))) (q (q (w 0xfca3a4c01b003e 0x5dc1af4771885e 0x135c21282b907ea 0x10bc36f8725077e) (w 0x5de217843508f6 0x1c9223dc02f0e09 0x14341f547058dbe 0x95e12b82848a1b)) (q (w 0x6d23b9c1a10c59 0xbcc0284775809e 0x30c199477785ea 0x30e29684ed0802) (w 0x1e0e07480ed0d69 0x4fc06486a900a1 0x102c3c2c2e305c2 0xd8c324478785d6)))) (q (q (q (w 0x1e2e14786468f13 0x10a237dc6fb0145 0xe8c02c478d8636 0xeb420943a38502) (w 0x14ac29483fe8f1f 0x10de21b80068a53 0x115a3c8c28f055d 0x5b222bc03d09ce)) (q (w 0x1002044c0890366 0x112402c41b38366 0xe741cf80508893 0x14a62948518873b) (w 0x125a27dc52b09f5 0x1bdc1f744978a3a 0x14a629483ee8f27 0xf9a27fc50909fd))) (q (q (w 0xf92137c3df04de 0x74a284c27b04da 0xea23cac0f30306 0x7408243a984a2) (w 0x7ee00f81fa8f2f 0x1ab204ec02d0139 0xac01c46ad8062 0xde01580368073)) (q (w 0x2420b4c07702d1 0x1e414240918036 0x86e018821a850b 0x95a10cc0310431) (w 0x4cc082425780f2 0x460088034820b 0x81201ac0730501 0x9404b42058052)))))) (q (q (q (q (q (w 0x2660128098812f 0x58a047c013011d 0xd041aa407180e2 0xa0621d800682c7) (w 0x1a1aac43d000d 0x115401e4007887e 0xf622c803c8877 0x16221ec46100b1)) (q (w 0x142c1f5405988c6 0x115628783ea887f 0xfaa22cc51107d5 0x13c426d43eb8a26) (w 0x118e27884e488c3 0x129a23ec4b308f9 0x14dc26f44a78966 0x10fe29b843e8967))) (q (q (w 0x1382250c52b0941 0x14ac28644db8a56 0x115628e845489bf 0x11a2243c523090d) (w 0x145423844698a2a 0xa0628a828088e3 0x12f2247c505091d 0x141426144bd8a0a)) (q (w 0xd5628283548987 0x10f221dc5050875 0x139c236443d8a0a 0x166273805888db) (w 0xf2003c4a9000d 0xb4006403d8952 0x18e031800c805b 0x32254c5430019)))) (q (q (q (w 0xac00640218042 0xbe017800c8057 0x32018c0310019 0x184006405f80be) (w 0x13862be800c80c3 0x32272c59f0019 0x161c00644e78b1e 0x14162d1800c89e3)) (q (w 0x32285c5830019 0x164c006450d8b16 0x14462d2800c8a1f 0x32289c5b10019) (w 0x16b400645158b52 0x148e2cb800c8a3b 0x1aa006c59b0019 0x151c035400b8016))) (q (q (w 0x1b4011801080d7 0xe600c80388023 0x41201bc019006d 0x3c254401d803a) (w 0x862a28020801f 0x138200cc0190055 0x152c035402b8a92 0x4162b484e480d7)) (q (w 0x13c2254c55b09cd 0x15b428244e18aa6 0x139e2a7850a89cb 0x143a278c5570a19) (w 0x15bc28845058aba 0x14362bc85128a17 0x1472287c5730a29 0x158429145118aee))))) (q (q (q (q (w 0x362b2800c8a27 0x1456079818d03b1 0x14761c081370711 0x1ada291c1810ea1) (w 0xbc1b0452b8202 0x33c15245378062 0x1d7c2f240cf8552 0xcac03383268a87)) (q (w 0xcae07380b6864f 0x105a2a2c38d0ce9 0xb41614547837a 0x18c19445498062) (w 0x1474092454b80be 0xdb430645698712 0x8a611483e08adf 0x15ce13682770459))) (q (q (w 0x15de19183250015 0x199a091c1230709 0x194a2bec65d05fe 0x15f62be83030612) (w 0x151a291c19d0a45 0x160e1f785170d92 0x161e0c781850bf1 0xcfc34245838b06)) (q (w 0x163e24086828b17 0x148a2c9c36d0bf5 0x1a422cbc1bd0de6 0x15bc33c459b8346) (w 0x168e045876e8b3f 0x164c2cf857d0b05 0x18bc2cb861c8b07 0x15f42cf85830c12)))) (q (q (q (w 0x195c1e486548b07 0xce419d82ff0b27 0x191c17f86448b4b 0x185c17f86148b53) (w 0x16c61b686008b5b 0x12ee11d82810975 0x160a379c36d0bf1 0xd9c3354583884e)) (q (w 0x1e660fa829a8edf 0x21c0d1843308a2 0x5ac19e833f011a 0x1a7437e84df02de) (w 0x199c2cb86028f37 0x1c0c3cd479d8afa 0x16642e485630f3f 0x1e8e2cb865c8f43))) (q (q (w 0x12de1028007096d 0x148a3d2c02904ca 0x127429147a78dfa 0x1ea614483eb87d6) (w 0x1dac0f98087096d 0xcf419c80290536 0x92c2cd44b7867e 0xb640b580ab015e)) (q (w 0x1344259849d05b6 0xcf419f84b7098e 0xa408082890f52 0x12540c0807304be) (w 0x135427582af0662 0x1e8c125c2890f4e 0x137c29c459b8afa 0x1ea629c85468f47)))))))) (q (q (q (q (q (q (q (w 0x137c14d83490f3d 0x15442c287a90d3a 0xa242cd860d0b6e 0x1e921a4c57d0f3a) (w 0x165c2ff459b86de 0xd262be83490ca2 0x137c19c833f0f49 0x137c19f84368f3b)) (q (w 0x104c0e082670d06 0xabc230853d082e 0x7c405680af0f3a 0xa6c16d82d903e6) (w 0xa243d4869d09b6 0x16242dd86170c2a 0xd2431086130aaa 0x2ec05843498afa))) (q (q (w 0xd23cfc0d70102 0x1cac14d821d03ea 0x1e7c16d84e30142 0x110421e84c5090a) (w 0x104c12f80d70292 0xacc1988333082e 0x13542758539055e 0x18a414485bf0b1a)) (q (w 0xa0424140d78c4a 0x11063ce82ae84bf 0x99c0a4858f0161 0x105c209833301b2) (w 0x1184131853d09d2 0x7c404680870882 0x1dac16d82d9043a 0x1a7426d872b0536)))) (q (q (q (w 0x18a4313828901ae 0x15642c685bf0c1e 0x15f41a486250c66 0x13e411b837a8693) (w 0x109c1a444618966 0x99425b43498b06 0x136c35e82af05b2 0x14e4050846508aa)) (q (w 0x1832132c2870a76 0x99613284170496 0x7cc0f8807b0f39 0xabc15982d9096f) (w 0x119426d829b0ed6 0x105c29d85390142 0xa1c13286210aaa 0x1e6c0c385ec84cb))) (q (q (w 0x185c20b81010a72 0x159c2ce85cd0c06 0x99614382650cce 0x40414487a10a71) (w 0x18043298615082e 0x9962be82650cba 0x19442ff85970c25 0x1102132c57d04ca)) (q (w 0xb6410e81f1010e 0x1194395829f0ed6 0xa2429d869d09b6 0x18a4313841701ae) (w 0x189431985590c1e 0xdb433140d78afa 0x1962220c60303e3 0x12dc14d44f98b62))))) (q (q (q (q (w 0x136c35e829d05b2 0x160e1b6864c896f 0xacc25b85b18bfe 0x110427c828f055e) (w 0x14ec29c80a108ca 0x35c132859f082e 0x22c2f040d78afa 0x11061438265853a)) (q (w 0xcec30283c90c0d 0x1b4c22044b78672 0x182c34684b708b2 0x178a220c2870496) (w 0x186a04fc29d013e 0xce419d86190792 0x1cae36984588d7b 0x13ac1598333013e))) (q (q (w 0x1af426f828709aa 0xa1c220861f0d1a 0x197c1e48660813f 0x1a341f583390676) (w 0x180c30b84418cca 0x17aa04fc287013e 0x164a35ec29d0116 0x131c21f83390676)) (q (w 0x185434682890d7a 0x27e04f865b0ca6 0xcec32483c90c95 0x1a341f585938672) (w 0x1914309864f051e 0x27e04f85ff0c8e 0x108a3cec36d0c09 0x1c8225bc24b096e)))) (q (q (q (w 0x12dc3cfc43f0a2e 0x92e143824b0c12 0x12de1f7879b0a31 0x198c3cdc1010312) (w 0x159c2ce85cd0c06 0x92e143824b0acf 0x17e42e6c36d0c39 0x12da125c24b0f43)) (q (w 0x18540c481010512 0x158c2e485990ca6 0x92e12586590c02 0x146426f85930845) (w 0x1934147818907de 0x17fc32386450c26 0x41204fc09f0496 0x180a125c5cf0016))) (q (q (w 0x110614382ff0882 0x169421f84c70d79 0x196c329868d0512 0x1e6a220c5ad0882) (w 0x18042b185c90b32 0x12de14482ff0cb2 0x12dc32982870acd 0x27c2d484410b5a)) (q (w 0x12142618034813f 0xbfc27585428883 0x179225bc6290c4e 0x12dc34e829d0116) (w 0x183c31286290512 0xd240db80d7013e 0x1cc0378334813f 0x9a435f820481af)))))) (q (q (q (q (q (w 0xd2601481c10826 0x190c25bc2cd07e5 0xcf419c836f0692 0x13ac06b80e10a72) (w 0xa3c26a82b3055e 0xd2614783eb0f4e 0x2b421b846f012d 0x5ac0cb807b030e)) (q (w 0x1254205819b02e2 0x128415782b30052 0x14ec29c849708ca 0xcf4080828f0e1a) (w 0xe6c2034097867e 0xcec04b867508df 0x1254057859a812f 0x136c15782db05b2))) (q (q (w 0xa3c29d853908ca 0x130e19f833d0672 0x4d416c8231070d 0xe8424984090966) (w 0x15e433a87770a46 0xbd402184c3082e 0xfac147833b012e 0x130c22a4097851e)) (q (w 0x25c33d870d0a76 0x178204bc28f0692 0xd2629f844b0f2a 0x18340de819d0e1a) (w 0x2bc3484097812e 0x1abc3af85e287d7 0x159e386853d0987 0x25e04b8621037a)))) (q (q (q (w 0x199c30185970c2d 0x165c30a4097812e 0x15f404b865d0c02 0x6f438e8516812f) (w 0x165c304858707de 0x148c35087208b27 0x164c33c860d0b37 0x25c27c87a10afa)) (q (w 0x120a04bc327013e 0x27e059808f08d2 0x74c05d807d01aa 0x3560b681970f2a) (w 0x1e54193c44b0a7d 0x34417b44838e1a 0x8de11b819485ef 0xcc2271c4a309c6))) (q (q (w 0x3fc0b544f98d5e 0x9fc19841a38346 0xd1c14a84de84ff 0x15bc37186788b27) (w 0xdc2b945a5812e 0xc0c37186628ae7 0x169404b836d0b2e 0x3ac2b9832c8b4b)) (q (w 0x1814163857f0d86 0x18241b583630bfa 0x25c2d285b90dc6 0x169614b82808ae7) (w 0x15cc2fc86e30b99 0xd2420b4573812e 0x162a1a4c1bd033a 0x2b40f181c104ce))))) (q (q (q (q (w 0xb6420b8413015e 0x12cc364843f05b6 0x15442db8265098e 0xc0c2ff82890b0a) (w 0xdbc31c41c18c06 0x165c18183f30596 0x198c181859683c7 0x1b443a041e383c6)) (q (w 0x15460c382658116 0x7040f1836d0381 0x17da04bc573012e 0xa2430681010aa2) (w 0x15cc04b86670ca2 0x706253853e812f 0x7d4057825d0975 0xcec16d82d90662))) (q (q (w 0x1abc14d833d067e 0x14f4050845509b6 0x151c144853b0a72 0x185c18185890aaa) (w 0x15cc04b86210c26 0x1440f3845a812f 0xaac166825b03f6 0x4fc175805d054e)) (q (w 0x1aa419582e483c7 0x1e1c0f180cd00a2 0x102c203813f00ba 0xfc0da41e385d6) (w 0xbac2058407027e 0xcae13983a8827f 0x27a09fc13f03c5 0x125c291409f80fa)))) (q (q (q (w 0x102c3c28406867b 0x6f43ca85e888b7 0x12b41d284090336 0xbf422d82f1067a) (w 0xcf62e385610b2e 0x117a25dc1870bd1 0x2ec0af808f08d2 0x7443ca81d300fa)) (q (w 0x117205dc16d032e 0xcf42ff445d828e 0x78c328413f827e 0x182a09fc13f0bbe) (w 0x67406a41e38b2e 0x128429d8497037a 0x35629f844b0a72 0x78c18486e30cb5))) (q (q (w 0x25c09f864f0cf6 0x116c17e8546827f 0x78e175805d0b72 0xcf629d85870f25) (w 0x1d420f1c60903c6 0x66c29d8469892e 0x1e1a2a8c2eb0816 0x15442a382fd0eb2)) (q (w 0x78c175840700ba 0x2ea0f1c1e30302 0x16c205dc1bd033a 0x2ea0f1c59f03c6) (w 0x148437e84a10896 0xdb433b40bb8a32 0x141c1da45518c16 0x5b405e81968a0f))))))) (q (q (q (q (q (q (w 0x162e005802e8ae7 0x25c09f81e30aa1 0x2cc0a0858e827f 0x6540b681d100fa) (w 0x125c0de819d032e 0x112c29c84a10a76 0x2340b641e38a7e 0xa1c22a458f834a)) (q (w 0x121424780708b53 0x5b402b807d0166 0x6740f181d1032e 0x112c29c84a1037a) (w 0x14ec24b858f0a7e 0x67407781d280af 0x123e14382b283c7 0x5ac0f1810300ad))) (q (q (w 0x6f42c285b705aa 0x112c29d8497033a 0x15c20a45b18a7e 0x16142db82d5037a) (w 0x116c34b8127061a 0x16e42a9834905fa 0x1e5437f816c80af 0x6742f085538116)) (q (w 0x1c0c1a480570822 0xa2c1a3845480af 0x1726045854e868f 0x1d2a2e6c10100ad) (w 0x1d9c29d85cf892e 0x6d420545cd8b9a 0xfc02080430d23 0x173c29d8546807f)))) (q (q (q (w 0xf7a021c0570202 0x101c17881b50276 0xe92354c3ab0812 0xbc40ce87950a9e) (w 0x65c05382e28d7b 0x12b435e840b0336 0x104435485cf0946 0x40401f804305fa)) (q (w 0xfe38180570b9a 0x65c0ca808708b9 0x1bf4250858f02da 0x105c28c830d0616) (w 0x6742d883ef082a 0x16dc2c28609037a 0x984198404385aa 0x65c22e819480af))) (q (q (w 0x16041f785190942 0x10a130c5f30b66 0x17ca021c03f0202 0x5ac24e852107de) (w 0x6742a9803f0086 0x1bdc2514043837a 0xa2c0f7829a8b63 0xa3404386d883df)) (q (w 0x173e19d86708b9b 0x624354c1870be5 0x17f235ec043007e 0x62c2f045fd86d6) (w 0x10c35e86090d7f 0x1b7c321403f807e 0x5b424d86f90e4e 0x6742fb808b01e6))))) (q (q (q (q (w 0x1af6267876a8087 0x1af20b0c16108a1 0x19742fb808b033a 0x18341b686790086) (w 0x1af6143865c8087 0x10a368c19d0aa5 0x25c01f860d0302 0x7bc228403f827e)) (q (w 0x10e224845f0502 0x25e145828d086d 0x6f436841ef8e82 0x1b662fa8281830e) (w 0x4fc01f860b0cf6 0x4fe184848e807f 0x3cc247c6af0665 0x185418485668e07))) (q (q (w 0x159e1b786110dbe 0x159a38ec33b0c35 0x17e4379861d037a 0xfe01f85678c42) (w 0x10c02bc30b00ad 0x14aa021c5b30b02 0x1134296852b892e 0x1c9e13482ae8de7)) (q (w 0x1d2e14680870539 0x5c414e80fb012d 0x10a3a8c0b3011a 0x68c0b680fb0116) (w 0x51c24b816b0b1e 0x1d2c20b830d082a 0x12143a840438142 0x5c23a8c43d0d06)))) (q (q (q (w 0x16043a84759811a 0xb5402181870b66 0xc3420a8147092e 0x2843a584170616) (w 0xa7407a80968087 0x1214059808d02e2 0x16dc2c2843d0d06 0xb5400b874b0086)) (q (w 0x1abc29684970142 0x6540a381970a62 0xc3420a81a7093e 0x149c36484170616) (w 0x21c0b84017889a 0x48401d80ff0166 0x65c0ca80f706ee 0x149c24b8455093e))) (q (q (w 0x14ac29d403b8a5a 0xfc0de80168087 0x3fe0c385f6802f 0x5c1bbc60d0de6) (w 0x2041594017807e 0xb242f5452b8526 0x1d461d6866a8e97 0x14643c2c6e90899)) (q (w 0x123c298478787de 0x216042845c8f37 0x5b40cb8195082a 0x149c24b849f0d92) (w 0xc340d3844d0a5a 0x1a0404447a58616 0x17a43d280898366 0x171416a8043082e)))))) (q (q (q (q (q (w 0x127c2b940438b2a 0x6cc2968527092e 0x10e25d80428367 0xfda0d9c1a70365) (w 0xfde18485f30e96 0x12ee20b87850a71 0x5fc0c4818707ee 0x1172021c0430de6)) (q (w 0x65c0ca841500fa 0x125c24f86c902da 0xc2c226852d0a4e 0x16142db81a7061a) (w 0x17821fbc4bb0366 0x6f402183f70306 0x5e00b82d5007e 0x1834021c6f3007d))) (q (q (w 0x20405943f7802e 0x14cc226408181ba 0x3fc1fb40dd893a 0x1a00bc0170c1a) (w 0x8ec25f803d0af6 0x12ee18184ba87ef 0x10c2b9c603037a 0x15cc0c08017007e)) (q (w 0x183200bc017007e 0xdda021c0ff0de6 0x13c200bc03f002e 0x74a01fc5bd0016) (w 0xdde0d080ff81e6 0x1bbc299844b0bc6 0x6342f14573837a 0x1ba437745738ae6)))) (q (q (q (w 0xe641ff457b8a72 0x5e00b85668b6f 0x6a41ff812b0329 0xfbc350858e8257) (w 0x9820d4c5f30312 0x17cc0c485cd033a 0x6a4185830d05aa 0x151c2c181bd082a)) (q (w 0x11e427641a98bc2 0x1bc0368337014a 0x6941a6406d80e6 0x193405d874684c3) (w 0x61c14085c50b2a 0x1d8205dc30b061a 0x1d1c04585190dfa 0x2ec30485ff0316))) (q (q (w 0x198a05dc1a90a8e 0x151c18186030b36 0x37c22e40bb8176 0x5b40cb8195010e) (w 0x6a61b685e0810f 0x6f4140c19d032d 0xbac171834d814e 0xbf405d836d0c06)) (q (w 0xfbc28c84a10606 0x11762a881a90316 0x65c23cc4a10955 0x17cc2b3c19d0f2a) (w 0xbac17180a7037a 0xc0c22e86770cc6 0x24205dc0bb05fa 0x4341b0445d818e))))) (q (q (q (q (w 0x166e08683588b07 0xd5a05dc0bb0a8d 0x2ac16d45bd842a 0x1bdc3a381a88b9b) (w 0x60406a41a98a76 0xb543d3c6090ec3 0x6a605d81a90532 0x1c4047846d0921)) (q (w 0x4b405580af0282 0x65c0ca81d102da 0x161c0de819d0e9a 0x14e4250853b092e) (w 0xdb4301853f0896 0x1bdc0d487470532 0x1e52096c0bb0a76 0x11b60de81a9833a))) (q (q (w 0x165e09685970c11 0x165c181812d0f4d 0xfba096c0bb0532 0x125c2d145978b0e) (w 0x182432685f30a76 0x1aa405d812d067a 0x2ee05d833d0c12 0x2ea096c7930a59)) (q (w 0x62435f433d8f0e 0x1bcc3044189867a 0x62430480bb0d52 0x62600b84310177) (w 0xcf6171845d054d 0x9840b680850329 0x12b425584970942 0x61c0ce846d0ace)))) (q (q (q (w 0x10542ed85ab05aa 0x17d420b830d0dea 0xb540de81890ec2 0x164c09040858532) (w 0x23c23384870866 0x159e25984e884c3 0x2ac057815f04c1 0x65c23681d101f6)) (q (w 0x5ac0b681a3032a 0x14fc24b84a10896 0x60420b853b0a72 0x199418181bd033a) (w 0x2140c485ab0aea 0xb2c34340858532 0x10c436c864e82bf 0x21605d8017010a))) (q (q (w 0xb2419e41898692 0xc24301860105d6 0x182c0c482fd0606 0x1b4205dc0bb010a) (w 0x68e2f081898306 0x2140de80bb0bfe 0x4c00a8170810b 0x12ec3b084168027)) (q (w 0xdda05dc299037a 0x11340c385330896 0x5b404f819682e3 0x14b42938497093e) (w 0x5c40c081b3089a 0x2ec181830d037a 0x27e04281a70532 0x1b62e2808b00d9))))))))) (q (q (q (q (q (q (q (q (w 0x1ce205dc68102d9 0x16543d24171830e 0x61c03680890976 0x22606e817080db) (w 0x25c05980fb0eb1 0x1224242803b051a 0x4c02c843d0d06 0x51c0cb852d092e)) (q (w 0x16cc293849f032a 0x35420b40138b02 0x2240c384bb00da 0x1b62f4803b834e) (w 0x1bd420a80df0025 0x127c3648197082e 0xec036844d0a4e 0x69c04f81bd0976))) (q (q (w 0x1e142554013810a 0x6f42f0818306ee 0x68a009c013010a 0xa9201dc5ff037a) (w 0x3c4199406d858e 0x226009859e810b 0x22204fc0f3011d 0x4c00b867b0862)) (q (w 0x3563cd844c8113 0x4c30680430111 0x2260de80fe8087 0x1e8206fc45d0555) (w 0x9440fd40ff8086 0x10c407f414783ce 0x5e02180170c3e 0x184207fc1ab0801)))) (q (q (q (w 0x15ec20b417186de 0x15cc00b4187837a 0x5e02186210bf2 0x1312021c1a50eb1) (w 0xd0426f41a3807a 0x6ce0c187388357 0x79e05780ab011d 0x48607a81290241)) (q (w 0x22c3a386a102d9 0x94614482da8253 0xd62130c3130825 0xc4c38a433d876e) (w 0xd26005802c8627 0x44e08581930225 0x10f60b686cf0539 0xcfc26f4489834e))) (q (q (w 0x6c60d885b6867f 0x1a1225dc2890e81 0x1d22100c2010406 0x10ac34844c58592) (w 0xb92023c047008a 0x6242a7457384e6 0x24278855b037a 0x11c2bc805d0ac2)) (q (w 0x15ee21f8526808f 0x242cfc6ef0951 0x2843a0854e8b47 0x13c42b086ef0a5a) (w 0x11c288855b0012 0x2402e8561050e 0x39417340478aca 0xf1c1e2824700d6))))) (q (q (q (q (w 0x124355871f084e 0x2dc173405d8012 0x19c18f855b84e2 0x241df83570432) (w 0x9dc2ad45b7808a 0x241ab821900ce 0xedc285455b808a 0x14e437483fd071a)) (q (w 0x15e42ad83ab022e 0x156e2b280090b6e 0x15742ad836509c9 0xbec3a482cd0012) (w 0x11402483fb05f2 0x10bc02e4045808e 0xc2417f8579020a 0x1aa024c00905fa))) (q (q (w 0x5d41ae405d8386 0x64c08084e080d7 0x2427384f104ca 0xbe62b0828702fe) (w 0x1aa2adc7170665 0x1cf4157856d03fa 0xf2c0ba835883fb 0x15b4285806b0432)) (q (w 0x135426f83390676 0x4142ae828f03fa 0xbe41758749059a 0x1142888049008e) (w 0x1442023c5650012 0x11c00480450eaa 0x125c29685a2808b 0x15842e481af02da)))) (q (q (q (w 0x139a023c045098a 0x11e00480470306 0x1344110847d0149 0x22c07982a30e02) (w 0x5fc2ae84e703e6 0x15841f983f50596 0x10c40048045098a 0x155c00480470a22)) (q (w 0x12b437b875a808b 0x412023c0f303a6 0x2415582eb0606 0x139a00dc01f0036) (w 0x11428781850252 0x12a200fc00909e2 0x24278801f033a 0xbf428d84e6803f))) (q (q (w 0x24022850f084e 0xbf428d854e8093 0x11428783c50846 0x1240e2805d0012) (w 0x105c00d85108093 0x145c37486c90802 0x6740de83ef0a32 0x24022850f030a)) (q (w 0x15e400dc0090952 0x13c400f85130092 0xedc38440498012 0xfbc375871a80bb) (w 0x13c40fec18502eb 0x10b428880450a1e 0x12a2004c0490012 0x6c2ab4045837a)))))) (q (q (q (q (q (w 0x5aa004c0090af2 0x158200dc103035a 0x4a2004c009003e 0x6ec0f1401f8316) (w 0x4a621f85168093 0x6b6144808b0911 0xffa0f1c3af0891 0x133c3a140bb8176)) (q (w 0x14b438d42218116 0xbe60b684970547 0x143a1e5c1af0116 0x1ba438d448986c6) (w 0x133e084835e898b 0x12aa2a7c2890539 0x1ba425545578dce 0x36406d84168abb))) (q (q (w 0x36e17e842681b3 0x158612083bb0701 0x159614782ff0565 0xf822b6c311082d) (w 0x10522bcc27d02ba 0x86c16245a3875a 0xa3c17f82ae8b6f 0x1ada340c1ff0b93)) (q (w 0x3f40b740dd81ba 0x13941db835a8d0f 0x24017803106c6 0x1a46184833086b7) (w 0xd82099c1330249 0xce420984e50756 0x146428b84df0d92 0x61400683ef051e)))) (q (q (q (w 0xcb42878303058a 0x1cd434a84310a1a 0xbc016803100c6 0xbac082844300be) (w 0x1152278c00909e2 0x139427186a18682 0xbfc35384d7036e 0x3c006854b051e)) (q (w 0x2408280210056 0x1aec14286cc8a97 0x66c01680310a96 0xe1c28584a9080a) (w 0x9142218777026a 0x2403182f305d6 0x128426d8236880b 0x34147870d0a72))) (q (q (w 0xcb418181bd058a 0xe1c28584050a1a 0x3c0cd81350952 0xb401880210056) (w 0x414221877700be 0x18c17982eb048a 0x2da007c4f10012 0x64402340218192)) (q (w 0x1434287804509ce 0x103434984310336 0x1cca007c00f080e 0xae004800f0886) (w 0x3a022c3110825 0x334205822d07b6 0x7ec15380310032 0x3c01582a504b6))))) (q (q (q (q (w 0x3c22183a50012 0xd94282400f8012 0xbc018835d09ca 0xb34244402b8012) (w 0x3c1ae84e50056 0x3e004802f0062 0x2940f7844f0021 0x4604580f30d0e)) (q (w 0x142015c0090741 0x2434b402f8012 0x14600483a4808f 0xe72082c0090e69) (w 0x243bb41ef8012 0x8de0048536845b 0x1522018c0090061 0x24031425b8012))) (q (q (w 0xb6004802c80c7 0x18202fc00900bd 0x242c540618012 0xcb6004845a85e7) (w 0x139a004c0090691 0x12121a4c5b50016 0x1daa1cec23b097a 0xe8604680850e2e)) (q (w 0x16921d2c57305c5 0xdc11543db852a 0xabc1348204806f 0x14d2102c3090826) (w 0x1e8c2b6422b8216 0x3e42e54269851e 0x68c01a40f982ee 0x16e2060c0c10347)))) (q (q (q (w 0x90c17044058e1e 0xffe0d083fe8887 0x1ae2227c26b0e4d 0xaca22dc07900ee) (w 0x86a070c41701c2 0x10c42ea421b83d2 0x122600b85c08567 0x170a1e5c1830795)) (q (w 0xdac2dc85d30cfe 0x16e225ec36d06c6 0x17643b6877b0e52 0x1e5c3ae44e7897a) (w 0x139c2e983670b72 0x10602084bd0bb2 0x16d40798769022d 0x12f602085cb0612))) (q (q (w 0x1012273c3090991 0x4bc038440586da 0x12f41d58404825f 0x10162ec874f0bb2) (w 0xff2244c40f0911 0xf841c583330efa 0x1db42e982b30bba 0x12241d5807900ee)) (q (w 0x3cc18484bd080a 0x1042e540778b6a 0x15342ef404180ee 0x10bc22d40778082) (w 0x1da03cc0410bbe 0x1de03c85d90456 0x9342ef40798f02 0x177c03c842f0082))))))) (q (q (q (q (q (q (w 0x3e43b840798082 0x174c27980410bbe 0x1e62e3807900ee 0x177c2e9877109e5) (w 0xb3427940418082 0x174c27a85d30082 0x1c2020c07900ee 0x1de0e981d90286)) (q (w 0x1c3203cc1a70175 0x5aa07cc2b50d82 0x11f426841438dfa 0x936020847a8457) (w 0xace020800b046d 0x1016020800b09c9 0x49210dc2710435 0xf241b0412582a2))) (q (q (w 0x4e207801282a3 0xbca100c0290401 0xf2c2f542f38082 0x11ee04d82c088b7) (w 0x17d20abc15705e5 0xd9c30544898312 0x1040058510897b 0x13961b2864089a3)) (q (w 0x108a278c3cf0849 0x13c21e6c323079a 0x60c3b144f18386 0x156c3a044f38116) (w 0xf2c2f744f581e6 0x10400445358c32 0xbee02582fa8013 0xb9c17080cb016d)))) (q (q (q (w 0x152608085fa8a6f 0xa1c2a5c57b07f9 0x94e12982468a9b 0x1cda2adc3650c21) (w 0x104c16c814904ce 0x15b636484b3082e 0x183a2b9c3670bf1 0x14e420c458b8a8e)) (q (w 0x1b243b3441989be 0x16d600b860e8b4b 0x31410183990345 0xff4200869103ea) (w 0x1abc14f876b055e 0x14f405084650dd2 0x1334143853b0a72 0xdac30841a38612))) (q (q (w 0x13361b18618853f 0x16e60e281c3007d 0x2da2e0c1910bc5 0x7a412240e381c6) (w 0x2c254424584e2 0xba417245c38082 0x172e06580e28b8f 0x174e17386c705c2)) (q (w 0x2c27045d584ea 0xac1c144e18082 0x10401b402b8082 0x1042bb850e806f) (w 0xc7c19084ca8bb3 0x10426545dd8082 0xbb4174802e8997 0x8341af45df8082))))) (q (q (q (q (w 0x4a609483ee841b 0x104017467f850e 0x1a1e02086ac805f 0x11a01cc0410071) (w 0x10402840478082 0x416020810480a3 0x7ba156c0410559 0x10411641ef8082)) (q (w 0x15de0208576845b 0xcb2005c0410015 0xd8c3ce40418082 0x1d60ff8074865b) (w 0xcec3a9838d0a49 0x114e11984528a4b 0x149a348c3d30849 0xb343b845a58b4a))) (q (q (w 0x1aa616687128d2f 0xcca356c2c9057d 0x1abc1f7870d039a 0x149c29886f70d92) (w 0x1c3235bc3090a5a 0xc240e481cf0ed2 0x1abc0e5870c8393 0xfbc28b851f0d92)) (q (w 0xc2435b84010392 0x72e1d881e28393 0x220e7c5770589 0xdda0f1c3d107a6) (w 0x2621bbc1a10aae 0x2c006407b80f6 0x26610a8030801b 0xf941ee813d02d1)))) (q (q (q (w 0x155e005850c827b 0x8320f1c09b03c5 0x8440e7420d87a2 0x82433e41cf8016) (w 0xaa406780908423 0x70c0e2800a819f 0x19f61e3869e8aef 0x18c0e7817b06c1)) (q (w 0x71420e80990566 0x264162417b8386 0x100c0bd842903c6 0x73e0e182b282f7) (w 0xc8c19283bf084a 0x2641b041e382f6 0x106c1598099821a 0x436192832303c6))) (q (q (w 0xdb42fe41e382f6 0xfae05583ea86c3 0x5b2201c3c90851 0x106e15580830dae) (w 0xe961d283a905c9 0x7e289801f0691 0x195220ec3090cb1 0xc2432d45fd8612)) (q (w 0x1d44338469f8cf6 0x189c14386248d6f 0x192c1a086488d73 0x1afe00b86308d77) (w 0x17fa360c0c7016d 0x6bc29446cd86ce 0x187c291860a8d9f 0xd9433746d18c62)))))) (q (q (q (q (q (w 0x1b6600b86248daf 0x183a37ac1e50431 0x65c31747018a92 0x32c07280b68e2b) (w 0x3941d482e68e2f 0x1c5c173472780ce 0x1ca600b86328e2f 0x187238bc2430e2d)) (q (w 0xe02399c62f089a 0x189a210c2df0842 0x3b43934735822e 0x100439d87728e4f) (w 0x1ce60de862c8e6f 0xb8239ec1bd0c61 0x9660a381fb04b2 0x1d1e31f836f0c11))) (q (q (w 0x1c323a4c0e70d81 0xb923a7c6570e72 0xea23a8c2e10e92 0x10a4170875584ea) (w 0x1d761b1866c8eb3 0x18823b0c3630809 0xc243134763830a 0x1cd63b387348ed3)) (q (w 0x19e235ec6bd0ca1 0x6f4315441d883a 0x5f23b6c3ad0ed7 0x1ce23bbc2f30012) (w 0x188a3b6c4170eda 0x6bc307477b837a 0x1c6c307477d8342 0x1bba3c0c4010342)))) (q (q (q (w 0x148c30c45a58b4a 0x19c36047878c0a 0x17ec1b3862a8f27 0x1e7607985ee8f37) (w 0xf8e136827b07c5 0x1e8631f83650cd5 0x17fa0adc10702b5 0x104a3d2c6130202)) (q (w 0x1ce43ca476d8eda 0x19cc2f8861b0ee6 0x1e9e19d86728ee7 0xbea3d5c1af0c39) (w 0x8fc00542fb809e 0x1ebe16882a48f5b 0x2600580090b6d 0x1a8a10dc21b0589))) (q (q (w 0x177c17145b7863e 0x1ec42ef80de8f63 0x32e06582e68f63 0x18623d9c7670c1d) (w 0x1ba439d46898d12 0xcc409380c08e77 0x306023829d0666 0x91a3dac6ef0c55)) (q (w 0x41c17947b780c6 0x1cc03783368f73 0x1ce184863680df 0x7460ce818503a1) (w 0x48e0f783bd0245 0xab406483a50555 0x414237840700a2 0x1bbc2fa43a585d6))))) (q (q (q (q (w 0x61430c47bb8bca 0x12c625885a28f7b 0x1efe005859f0a21 0x13423e0c36d09c1) (w 0x70c21247c3838a 0x2dc00587568f8b 0x1f1e143843e8eaf 0x132a3e4c2d10551)) (q (w 0x1f2e0e281c30b6e 0x15823e6c3b90845 0x10b43e6456183de 0x1584065868a8f9b) (w 0x39436040cb8482 0x1dda2b0c2e30556 0x1f2c21247cf878e 0x109c0ac87c28fa3))) (q (q (w 0x1476120851c8f87 0x91a13cc2790ba9 0x13cc2f2427584ea 0x18022eac6250c1e) (w 0x181c1a085ff0f8e 0x16a432c46058c0a 0xb842e582e68b53 0x1d3c1d687348b97)) (q (w 0x1f1e1b786008e6b 0x17c03180610ead 0x1f5639e81888fa7 0x193c33d85f50c3e) (w 0xd9431147d78c62 0x1f6e1b385fa8fb3 0x11b2395c72b0535 0xdbc30647dd864e)))) (q (q (q (w 0xc240c347df8c86 0x193c32886450fc3 0x1e042ae846c8fc7 0x19443f2c5e90c26) (w 0x13242f247e78c9e 0x1154143845a8fd3 0x17d222dc7810a5a 0x116c32d869f0992)) (q (w 0xf2c1b285e68fd7 0x19ec39e84888fdb 0x1cf63f387ed0913 0x18c43f6c3cb0bc9) (w 0x1cf639e86250fdf 0x18923f1c7e30c49 0x64c00b47e78fce 0x1f9e3f387ef0fe3))) (q (q (w 0x1fbe30a87e10c3d 0xf2c31047eb8fd6 0x1fac3f9c67b0bee 0x162a3f5c7e30672) (w 0x179418481a30992 0x16fc31386330c62 0x68e3f187eb0ab2 0x68c165873d0ab5)) (q (w 0x68c3f883f88347 0x156c3f3860e8ab7 0x19220d1c1a307f2 0x68c33685358a6a) (w 0x156e3d185468347 0xb9a39ec6b10c95 0x1cf41408231014e 0x14bc27f86250c26)))))))) (q (q (q (q (q (q (q (w 0xd2224fc527093e 0x127c0e285b90796 0x714006449f836e 0x3a410d82e68e7b) (w 0x26165800901ca 0xeac38f849f0e6d 0x109c2db86ab078e 0x1aac3e181a3085e)) (q (w 0x68e0d1842f0b6e 0x86e2fd836f0c45 0x6f423683270e19 0x191432886130bd2) (w 0x1af43508674864f 0x14b429386c90e6a 0x11343888742893f 0xa4c14846a18bde))) (q (q (w 0x1ecc2d287ec8523 0x1b242258773075a 0x1fcc3c085270a66 0x1fcc32845a58a6a) (w 0x16dc1e380088e1b 0x12c2004c423084e 0x192c0d081bd01e6 0x14d42d286250bd2)) (q (w 0x11fc05944238e1a 0x12c621f849288ff 0x142c0ce834102da 0x101428982870116) (w 0x71400683490b86 0xfd40bf85b90aee 0x5640bb87cd0b6e 0x68c346842b084e)))) (q (q (q (w 0x14d621880408857 0x9be1f3826f0509 0x11c02884090276 0x17922dbc2ef05e2) (w 0x1894313860f0442 0x144204819b002e 0x5fc21a853505e2 0x10ac0d1843107ea)) (q (w 0x1b7c2db804085e3 0x1060d1843105e2 0xa020d1c47309bd 0x7060de87670382) (w 0xbc6308846d0bcd 0x1dec30881890bcd 0x14d637587208857 0x16de21687cb0d4d))) (q (q (w 0x1a9a346c3630cd1 0x1d5a39ac6a50b72 0x14ac12f4773838a 0xd1438a80850102) (w 0x1284357813f0686 0x14e429e846508aa 0x6740de85470a76 0x187433c841d050e)) (q (w 0x169c335864d0cb2 0xd8c33740858ae2 0x3be07783328687 0x110a1a2c57b0899) (w 0x12c091457b8e2e 0x174e18d85d28247 0x154a38bc31f0195 0x9ac04345538306))))) (q (q (q (q (w 0x460c18010810f 0xa023d1c08d0539 0x6cc2f941bb8376 0x674143843f0926) (w 0x10431786590c9a 0x1ece020866b0672 0x1e540db87cf0849 0x181421785e90326)) (q (w 0x112c22d81a10a46 0x14b42938533092e 0x1f0e18f83210e6e 0x127e3e1849f0e6d) (w 0xee421285770a25 0x127c18f845b085e 0xbf40c3865088b7 0x1f0e0c3865c893f))) (q (q (w 0x127c3e182870689 0x1fa222dc2fd08b6 0x116c313862505fa 0x10c421a86cc88b7) (w 0x1cfa24fc45b0c9e 0x13440ce8553078e 0x10bc21a46cd8bea 0x6cc29185e08e7f)) (q (w 0xd9c30241b3833a 0x1e64060460588de 0xabc06b82030c0a 0x126c13186d30d5e) (w 0x1cfc14381b30926 0x3062178495043a 0x17ac33e81b70aa5 0xb3c3b840d7801a)))) (q (q (q (w 0x1b340ce80d70182 0x10bc190831f05fa 0x3063d9845b093e 0x5c06bc4310869) (w 0x116c06084890407 0x189a060c7b3093e 0x3042f286250992 0x1412060c7b305fa)) (q (w 0xf1c212445b8016 0x2c2894489885e 0x127e0e18488892b 0x1416190831f080a) (w 0xbf4282855b0cdd 0x195432482870c56 0x1092060c7b30182 0xee4237839b0842))) (q (q (w 0xf7a210c42f08e6 0x19b212bc3e504ae 0x1954324862b0d42 0x3dc12f43df8672) (w 0x6540f0852b0102 0x128409f82af032e 0xe8429d853908ca 0x1084337876b0a8e)) (q (w 0x195431583df033a 0xce42d086490ad6 0xbf416a80c107d2 0x10b43e840818f66) (w 0xd1433b85dd078e 0x1ecc16a8085050e 0x20432686590c5e 0x206040866b0672)))))) (q (q (q (q (q (w 0xc7c01f85b90911 0x1882042c0410642 0x21604282030fde 0x1ddc083809d02f9) (w 0x204042409d883e 0x1872042c0810c1e 0x14e2040c0850102 0x90c1c440858e76)) (q (w 0x3de38d867a8183 0x1e3a09fc3ed0101 0xb8a0f0c3350e0e 0x182101c2e704a6) (w 0x71c0a981590182 0x30615d87b902fa 0x178a0a9c42b0c45 0xbf43af41598112))) (q (q (w 0x94e1c6861a82fb 0x184a12fc2cb0e25 0x169421185e90306 0x4d41c342af8fae) (w 0x11bc204804705be 0xfe215dc4310736 0xc7418c81930182 0x1b6400b87ec8183)) (q (w 0xaec06086bf0b6a 0x1c12020c13f0082 0xabc09f843101ae 0x1ed433640418082) (w 0x59c08381148183 0x71e0e38776822b 0xb6018802d0589 0xabe22d836f09c1)))) (q (q (q (w 0xc6c217800907e5 0xd5a004c13f0082 0xb209fc35d02ae 0x1a1c1ac402d8016) (w 0xd5a0abc13f049a 0xd6215dc27704f6 0xd5a0a5c14f0296 0xd5a0a7c3d10426)) (q (w 0x84e1e980610412 0x1c2a16ac3bf0565 0x1e1c3154389863e 0x10d434b87248743) (w 0xf7e07e829087a3 0x96200cc00b0031 0xc8400541e583ca 0xc8404e43e9863e))) (q (q (w 0x6042f0409d863e 0x107e0e1842887f3 0x1eda1e8c42f07a1 0xfd2210c5370f5a) (w 0x70c3484423885e 0x13c02587728857 0x10ac1c487b1084e 0xc84157404b87a2)) (q (w 0xfc41c4842b0096 0x12e0c983d1019e 0x160a067c1e500d5 0x7ee0fd83e907a6) (w 0x7ec02680b70b8d 0x33c18f83210dea 0x108c1e8804b028e 0x90c24f85688097))))) (q (q (q (q (w 0xf4402583c9046e 0x2de1df86aa8097 0xd5a067c21906ad 0x39410182e703d2) (w 0x13407141fb8852 0x38e2e582470406 0x38c201878302ad 0x1ad43568217042a)) (q (w 0x1a5c1e8804b0636 0x19c41c686768097 0x55e1b0874681c7 0xd6210ac2810c61) (w 0xe92084c3d30212 0x1cdc3684219885a 0x55a11bc6fd0dd2 0xc8418f82b30212))) (q (q (w 0x10a20abc3bf0096 0x51c2b08389877e 0x1f221e9c15705c2 0x12c17380e50d82) (w 0xd7a1f8c1570852 0x70c08582b304e2 0x19c0fd44e18852 0x7ec27083f083f7)) (q (w 0x161c36a43f182ae 0xfc411bc747046e 0xefc1e982eb0096 0x7941df835687e3) (w 0x33a0f2c15707e2 0x55c201857b0e2e 0x1082067c1e50792 0x73c0abc31b00d2)))) (q (q (q (w 0xefc3c683d305d2 0xc6c1df81fb019e 0x158420141cf819e 0x18c40d4861e83cb) (w 0xf4e09883e083f7 0xba40f782850706 0x9640f282ed0bbe 0xc6c201857b0792)) (q (w 0x33e06781cf0e2e 0x73e0ce81850835 0x7961b186890cd1 0x33c1b1836b0c75) (w 0x33e067804b0f42 0x85610a85b10e41 0x1e5212cc3650c7d 0xfc630e871508f2))) (q (q (w 0xb8a1e9c3d30709 0x110c02f40df81be 0x24604882aa8837 0x7aa026c04d03f2) (w 0x93c19844218412 0xcec1ef843e8887 0x18640e7862a87bf 0x35607980d488f3)) (q (w 0x80e13881e90405 0x14da10ac2150c3d 0x11e2270c0670482 0x59c0ad447986c6) (w 0x17cc0c1807882b7 0x1874317867701c6 0x91c0f4858308f2 0xaac04180c705ca))))))) (q (q (q (q (q (q (w 0x33c0258091009a 0x1361e3831f0432 0x7aa03cc42100c1 0x44403083e1044e) (w 0x41c0ad801d026e 0x5941e3832d0386 0x3542f9401d80f2 0x7430e862f0cee)) (q (w 0x12c2ef821905fa 0x76067804d05be 0xe341a4818b0d9d 0xfa4268850b007e) (w 0x864025801d0bba 0x182200ec321063e 0x792026c32d0ede 0x18203cc5190dd2))) (q (q (w 0x74067809183ee 0xd8c16a8404803b 0x12c00e80c78bba 0x37c00ec321063e) (w 0x37e1e3841e81ab 0xfc42f94107803a 0x80c17341378f56 0x596085820c82b7)) (q (w 0x112c3dd873703f5 0x59e28c85210dd2 0x17cc399855d0351 0x62e30e862f0cee) (w 0x5940f2c3630f79 0x59c0c583ef0b2e 0x6dc0e281e98eae 0x12c10c801d019e)))) (q (q (q (w 0x35417482ed020e 0x7960f283ee83d7 0x146437487370eb9 0xf7c24541fb83ca) (w 0x149c25580dd00ee 0x1ccc39d818301e6 0x19dc32c87ab0be6 0x169c338861d0c5e)) (q (w 0x13408781fb0ae2 0x134163847a809b 0x10a41df83c50eae 0x864067804b03d6) (w 0xba41768107003a 0x13606a85df024e 0x165a06ac2150ced 0x79206ec16502ce))) (q (q (w 0x35409b80dd00f2 0xea40538759036e 0x12c00e82e105c6 0x1e60268219019e) (w 0x10a40db872703d1 0x7403c82ed083e 0x1340fc804b0432 0xbb43e94079819e)) (q (w 0x7403c875505c2 0x33c02681f903ee 0xacc3b084ca803b 0x1d441218060809b) (w 0x170a03cc01d0556 0x1e42ee803f039e 0x1e60258321063e 0x4cc09881110f81))))) (q (q (q (q (w 0xe142ee82f30032 0x177c16f81ef0246 0x741dc807905da 0x66190831f0096) (w 0x177203cc0cf0122 0x7dc025801d06b6 0x6603c80cf0032 0x6400e83b9083d)) (q (w 0x1a2c025804c80f3 0x641dc841b00f2 0x14d43df404d803a 0x9041e94091807e) (w 0x24426540d58506 0x177c17681ef01aa 0x1e402682190772 0x12e00e804b019e))) (q (q (w 0x62a026c1c50851 0x1340254079836e 0x6600e83b90032 0x8da00ec33b087d) (w 0x84c08481c30cfa 0x13637587368097 0x3ec04780f300ed 0xa4c148816b02da)) (q (w 0x11442358491087e 0x112c061843b08ae 0x1bdc1ca83930dfa 0x14a428c85170a42) (w 0x193c0d781850e42 0x165432586bb0c26 0x1462048c55f0b8a 0x10b43e240cf8346)))) (q (q (q (w 0xd0421f40d5878e 0x186c226867281bb 0x1ba406080dd0c5a 0x1f1206ec5190a2e) (w 0x165c1f7817f013a 0xbf4048828701ba 0x12c18d8081078e 0x17aa048c01901aa)) (q (w 0x12c04080910a36 0x12e18d82fd0032 0xd7c12b82250e59 0x10bc0aa814d07e6) (w 0xf1c02580090912 0x166a025c31f0032 0x17ba025c04b079e 0x2041b180918a36))) (q (q (w 0x6417e831b0096 0x16e012805a8097 0x12c18f8321018d 0x27416a8008813b) (w 0x6418f83210096 0xb4a04ec4d70097 0x37a063c2c1041e 0x33c39040d58096)) (q (w 0x6432482870e6a 0x71424a40cf8096 0x1cd206ec6a70d4a 0x35406e82870f3e) (w 0x33c1a080190096 0x15dc285409d813a 0x1cf2067c6a70d4a 0x33c04e86a70d4a)))))) (q (q (q (q (q (w 0x12c2db80d50096 0xacc0a78062813b 0xefc0258429038a 0x2743ae80cf81aa) (w 0x37606781e5009a 0x187438d801d0a4d 0x193433b8671050e 0x27400c80dd0cb2)) (q (w 0x2761dc8428803b 0x100c1e481c50565 0x37e092835881bb 0x37404e81c50ec1) (w 0x27602580d5003a 0x904359851d01bd 0x12c065809c81bf 0x35406e409d803a))) (q (q (w 0x12c00c809d0102 0x2041e480df003a 0x7600c801d013a 0x3a4072815b0d8d) (w 0x35401683890103 0xc204ec04b003a 0xb0400c82d3040e 0x354016809b0d8e)) (q (w 0x1a92016c01d0096 0x174a018c02d0096 0x19c10b8157047a 0x6dc0b381e480cf) (w 0x1e3401884e100ce 0x12c00e802d04f2 0x92412e83a280cf 0x2d4079802f066e)))) (q (q (q (w 0xb8417385f305f6 0x1494358811d0462 0x175c2d3804b06ca 0x14bc27f81a101a6) (w 0x18bc37785310d5e 0x6401880670cee 0x1e341d5809d0cd6 0x35402584cb0102)) (q (w 0xc60338671003a 0x19c10582170f41 0x143a040c01d0062 0xc404085d3047e) (w 0xb200ec067003a 0x76025801d09c2 0x17c1088209006d 0x640678008805b))) (q (q (w 0xf1c3e24019803a 0xc6005850a803b 0xde20181c301b9 0x12e33683630ced) (w 0x19e14482870ca5 0x2061948019065d 0x8ba04ec1af05f1 0x28432885f70116)) (q (w 0x32e1b58678816b 0x1e2a067c22b0149 0xe3433040d580ce 0x151433d40dd8cca) (w 0x354033864481bf 0x61a033c6bd0032 0x13c0b440d58606 0x13e429e40e5850a))))) (q (q (q (q (w 0x3ee0a9864281d3 0x3ae15e80eb027d 0x14b438d81770c81 0x6431c84bb0142) (w 0x3ee30885e701f6 0x39612b80e50279 0x41e1f78185007d 0x14440bb82210019)) (q (w 0x92c25481ad033a 0xd240c1800b0032 0x139c01f4109807e 0x144c08485570692) (w 0x1b7c15741118016 0x71c0c98111001a 0x42600585130212 0x42421883cb09a1))) (q (q (w 0xd2401f800b0a26 0x44600984a88213 0x442091c2c904b5 0xfc2ab81c70326) (w 0xbfc03a41118016 0x101422d8341051e 0xb5434b80310496 0x204088871f0032)) (q (w 0x2c0848123001a 0xc61448264801b 0xfc0ce800f003d 0x34265800b0952) (w 0x1464374859e801f 0x2c00784d1020e 0xa6a005c00d0996 0xc0c2a3400d8886)))) (q (q (q (w 0x5ac0d987a4801f 0x10fc249801f833a 0x714005403f80ce 0x104c0a4841680eb) (w 0x7140b2800a820f 0x133c00541098386 0x4461918325041e 0x48e1e183c10015)) (q (w 0x5e2098c10b0679 0xdfc1ab4133848a 0x18c030800a826f 0x31c162405f80be) (w 0x954122813680c3 0xb0c07582be80c7 0x4de388854e818f 0xe7209fc3250015))) (w 0x14f84ba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,136904634491092),(5,13825851550),(6,12988039103447581737037),(7,210015244476475),(8,56498437496288963642952000015119204356),(9,92367500042293),(11,17047027771),(12,2089179),(13,169328549208109),(14,17181958319),(15,11364149204889022955573),(16,12684869787),(21,1139541563380416668),(22,1040445876622360735),(23,13691617436),(24,3357690258173347528729),(26,1513254010252525640),(27,1148547113099706574),(28,1638537),(29,7822176161813196349480),(30,15089778950057228369924),(31,529902416081255849202572263477),(32,1144051209986597076),(33,11363577187812560371741),(34,1720444884026613847),(35,139103053766828),(36,1441184320110108703),(37,138555109982332),(38,25301958781),(40,16980484252),(43,210030344265807),(44,14942214005766452543494),(45,23575750718061234689818640),(46,129208120172745),(47,194),(48,9150625514134081011862),(49,1067482319807004875),(51,117661972283475),(53,15503769785),(54,990910129817329860),(55,2883601),(56,1369121227842879528),(57,963880279943667784),(58,140201558532270),(59,96725281459813916304801824),(60,138555109662840),(61,1252047977422446613),(64,122609909481630),(66,25703719019),(67,234990830374753901008364076009824521238251360695222278),(68,11806488197316097802265),(71,10182981046451145187346),(72,126451958202462),(75,14499523693536048365572),(76,130857387614383),(78,68723235266580),(79,10182981049200192692242),(80,3449173),(90,15533302540925483425845),(91,140204444541150),(93,4612172440176251281428),(96,208924122595430),(97,230905831211037),(99,1040450275608477894),(101,139654620758089),(103,12580931677442910879752),(106,69827377717307),(107,16980582569),(108,210015244001311),(109,140754602672223),(110,1135035763588440154),(111,1144052859521712237),(112,115465033918152339079446559),(113,1135043461243666541),(114,9445804935713725464744),(116,25703465040),(117,1040454123899175063),(119,23623090207),(123,1711507513289982005),(124,4685896380920652873750),(125,1121514518137708616),(127,208915598368797),(130,140754468643004),(131,210015244501039),(132,1148544912062931113),(134,140203236516055),(136,77077802691065819533222057),(137,1121523312151003272),(138,101166815191176),(139,210015244632151),(140,1878095057018912827),(144,1342130966160039973),(145,16040911006),(146,11544125607),(148,66527030820920),(149,14020939695025891532845),(150,25569468472),(151,1369127825113989160),(152,15772475561),(153,1058472920656478411),(155,209463072694292),(158,1153052360450621608),(159,1148540514956066990),(161,1878034033720860708),(163,13624737989),(165,15503597743),(167,10441334571815429300290),(168,1148547113099509926),(169,109959686299720),(172,11806488197316097802292),(175,1121523315708190921),(176,117268608628417157407047684),(177,13208440772759499882534),(180,97318457409704),(184,13422198825),(186,68727597367349),(187,140204713124055),(189,140203236507863),(190,23624146969),(195,69827377741883),(196,382840057146810393),(209,229263879749714),(212,1441185969578876953),(213,229255355883602),(214,37782289553216984526004249),(216,208915598319661),(221,1414162722144378906),(224,572017629775437850),(228,69827377963095),(229,117572721930475793989894150),(232,11806461176817845182512),(240,4685954936513512472608),(241,17114652887),(242,25234817145),(243,83419239239165634297397269),(248,136354072313897),(254,8389599285),(256,2089303612203088261587729672962052),(258,7748727318113949533057877208006722),(264,127007083487401),(269,13423149114),(276,8781713147908308115632),(278,139103053717676),(279,186922681573396),(284,7343049350197241128486661276581930),(294,113262516822174),(296,1558297154224300058),(297,128651249950772),(300,136352864600167),(303,136903627710633),(304,1720444884026613839),(305,3383639),(308,572011034853433406),(311,1153051260670771376),(314,1076488967493869762),(319,193520355352649),(320,1414164371814653978),(335,13422764084),(337,28186746933),(342,139104127262869),(349,15503974607),(362,1148544912398336158),(376,1441261840444751931),(379,995415378645057725),(391,1540287703517159503),(393,1720444883556851791),(403,1144031967324045371),(405,128657827389637),(414,15772475558),(415,27985068067),(417,139653412798585),(418,563003834994483253),(419,231454378991683),(422,1414215503668797493),(426,14794586003383372529668),(432,13423149177),(443,562984042241654809),(464,169340227092582),(466,140754468692181),(468,128656686538949),(485,68725181423641),(486,1153061708111732943),(488,140204444532949),(493,14647124667723489001476),(497,1153051261945897136),(501,15121510078609214046209153087049875460),(507,17613853160288775911932482322849480708),(508,92362802372632),(511,208915598770235),(524,4685968444563615531070),(526,1144050659156230239),(529,17114800312),(533,140754603008175),(537,14351864145614343290884),(538,17181909161),(539,14499438098204019703812),(540,14499483139698522718212),(541,14794631044877875544068),(542,3136315820689175519252),(543,27716763730),(544,1274563230001889352),(546,25300811808),(547,186923084324937),(548,14351918195407746891782),(549,3547457),(551,1540292101295194191),(552,14315015698961427202052),(553,145655974592827369775372087065332959723524),(554,28253634642),(556,28723396690),(558,1269909),(559,14610172612439680614406),(560,4605253625684767295239665535438140985753780228),(561,3514715),(562,3449175),(564,1896048432230342697),(566,1441221703706779673),(567,140754468823260),(568,3252503),(569,15705358435),(574,3547417),(575,14351972229807048187922),(576,3219739),(577,4685864841978694770713),(579,3186987),(583,28790472736),(587,3449141),(588,2924853),(590,3547445),(591,17114800303),(592,3416379),(595,3547451),(600,20737441874),(601,3383643),(602,3252551),(603,140754200207561),(604,2761035),(605,1531273906789720089),(606,138549740404839),(609,28790472756),(610,27985420341),(612,423386199433322521),(614,15436030004),(617,23019110432),(619,140204712976606),(621,3416411),(623,27985199186),(625,571692156758392074483943356579327481266180),(626,138551887888487),(631,140754602877087),(632,140754603040943),(633,1261054628464893974),(634,423385099720368153),(635,3481959),(637,3416427),(639,3481963),(643,14905469169396917846062),(644,140752455327920),(646,17047240830),(650,1441184869328953369),(653,8120942617),(657,169328750534697),(661,1540282755445907475),(673,23623090234),(675,210015244501051),(676,92362869481509),(677,68726725296210),(678,563009333626593365),(679,186923084324884),(680,138555109474428),(686,3121473),(690,188022595969046),(691,2892123),(692,130857655943342),(694,68623971410890065106101430615932010502),(695,139649252049017),(697,11275132980),(700,130857722060849),(702,139652608213087),(703,1040453574143418569),(705,130857387475119),(709,210015244501044),(711,11363577187812761837597),(713,229255355785283),(721,1720444883825385534),(724,15533275520426828382293),(726,119861129502772),(730,17047027764),(734,130857387614403),(736,8120639540),(740,188022595969094),(742,12765570287405265018909),(743,136355146301539),(746,153945855442966),(748,9408956492909435535480),(766,1035945570563047519),(831,544989436820758584),(832,1540287703517159497),(833,14462598659850004201478),(834,1582191371073917402547305542893572),(838,128658296479850),(839,20737663036),(841,140204713017564),(842,140204713017532),(843,140204444393673),(844,12685025436),(845,140754603040958),(846,3416405),(847,1144052858179518559),(849,140754602934479),(850,140204712902863),(851,140204712902846),(852,136903493492905),(853,140204444598494),(855,3514721),(857,129208120066218),(859,9150639029325103300719),(860,117661971931194),(865,1040449725718405270),(866,169328549208069),(868,3383679),(869,25703686200),(873,3514709),(874,27918278712),(875,139653412798537),(877,1058467972921188506),(878,210015244476478),(879,140754200223945),(880,140204444410057),(881,140754200223957),(882,136903627808952),(883,27985420348),(884,3416445),(886,140754603008190),(887,25502392379),(888,227057674731582),(889,562982392772861993),(891,3449209),(892,3514649),(893,13909097250749998612488),(894,3416373),(895,2629941),(896,11274764325),(897,28790472729),(900,130857387614409),(902,139654889898110),(903,15973802153),(904,3121493),(905,16711876777),(906,11585672236972045205530),(908,4685936913318104604734),(909,25502392373),(910,15704285236),(912,25233924149),(913,1153061706232570032),(914,15436677288),(916,17047027838),(917,53881774686276),(918,1153048512159940783),(919,1040432680804884616),(920,136355481845859),(923,25503285373),(924,128651384143935),(927,17114800297),(928,1531270608053510169),(929,1531271707766464537),(930,210562181644356),(932,14966546581),(933,1121515618521759768),(934,1387175209643450404),(935,1720503714878316650),(937,208915598762044),(938,131407344656581),(941,25233924121),(942,138553901154425),(943,23623090201),(945,139646433435705),(946,68727597793336),(947,210015244632123),(948,117656267776058),(949,126452360855615),(950,1720503715952058462),(954,13758865564),(956,136903627710648),(957,109959686193215),(958,1024061),(959,68725785460768),(960,3113085),(962,229256563482677),(964,126458065264724),(967,1720444883825385566),(968,1540282755714834502),(969,13892804757),(971,1409189),(973,15436415034),(974,15435874337),(977,1531270608053510173),(979,138554169589859),(980,228706942173243),(981,136347831435325),(983,9150575970139999109316),(995,117659019165769),(1002,76167012667209447230578713),(1003,139654889898108),(1004,13422616634),(1005,11275132986),(1006,1724948480231120921),(1007,139651399876734),(1008,69827377684539),(1010,954832948380205115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2268668,get4 s2268668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2268668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa2432d86e30c9d 0x2d43214155851e 0xeec1de800a816b 0x1d4c2ae81d882af) (w 0x4c4397867502ba 0xe40d780f30dae 0x1aa40c9867b0c86 0x1cba0adc18301ae)) (q (w 0x10d40c983d90072 0x42c1ac835d0412 0xd7410486430196 0x10220aec50d0216) (w 0x18820b2c40705ee 0x18542d683090032 0x5e6277800a82cf 0x151a0c5c3cd09e2))) (q (q (w 0xe3430340e981d2 0x57c13d80c68367 0x1dd2063c2cb041e 0x1ac020415f81a2) (w 0xb3411281650032 0xbc09d83e704de 0x3441fa83f302be 0xbe21884070812)) (q (w 0x17ea020c0fb0c69 0xee1b785f90076 0x5dc16580410fbe 0x48a020c3a7045a) (w 0x89411183e5005a 0x1092016c2cf00d6 0x135c391800b01da 0xb2035c01d077e)))) (q (q (q (w 0xfd41f9822d0082 0xb601783a70862 0x19242f784c90ca9 0x178426485fe8083) (w 0x15f402083670c02 0x11c39282cb0b6a 0x10c41f983a7045a 0x3b60168041805e)) (q (w 0x124a07dc5090d49 0x19a431583a108c2 0x15ac2e885a10cbe 0xfc2b9415f88e6) (w 0x57c0dbc7db02cb 0x1a9c21282fd0756 0x5fc023838b038a 0x103c033839b08e6))) (q (q (w 0x1aaa023c3a7045a 0x11c0058081078e 0xb4076817701f6 0x64c21883f5005e) (w 0x102016c43107ea 0xbc1d381690296 0x5a2020c0d7005a 0x104212814d086a)) (q (w 0xe9c218802d07ae 0x564307402d805e 0xdbc23685e08083 0x112c020821b05e2) (w 0x15f420b817f0a7e 0xaec0724041881e 0xd440f682aa808f 0x11c26b40ed8202))))) (q (q (q (q (w 0xcec33a801d077e 0x1264076404788e6 0x404205819b02d6 0xefc39240ed82e2) (w 0x740b480fb01ca 0xe2c02380ed0c1a 0x5fc15683a70736 0xbc20583f3059a)) (q (w 0x35c218802d07ea 0x3b60de8628808f 0x145413f81cb02c1 0x12b4276853b008a) (w 0x15642fd85e508d2 0x6fc30785bf0b1a 0x1f1c39c877b037a 0x1042be877b01da))) (q (q (w 0xb241668047081e 0x66c05c839b074a 0xbc028802d0816 0xfcc1fa817f01ae) (w 0x4c31640418862 0x18d2023c71d0676 0x10406b803b02a6 0xb3c0bb87de8077)) (q (w 0x10c41f980d70076 0xcec01f403b8082 0xfe31086750c66 0x197c2f780310c91) (w 0x17fa018c3670202 0xc42f086030976 0x7e00f849b0da6 0x11cc00f81650c31)))) (q (q (q (w 0x7c0db862a803f 0x740b4806b08e6 0xe9c1cd803f0032 0xec165804102fe) (w 0x10c41fa802f07e6 0x12c40b9401f81ae 0x18942a485e50116 0x103c00b860f0d72)) (q (w 0xec165801f008e 0xfd41f9817f0082 0xb4205819b01ae 0x7e218802f0736) (w 0x11b2016c4bb0bd5 0x114a017c5230dfe 0xc8c3514031846a 0x60c0c685f88077))) (q (q (w 0xfc1fc85e2807f 0x3dc3888740807f 0x4dc38d40418bee 0x1ae00c870c808f) (w 0x3b62f4854d0bd5 0x1b241e583090b15 0x3ec1e5861481f7 0x3ec193862481f7)) (q (w 0x1d3c19d838d01da 0x1f5c39b85270d92 0x1ae00f806b0032 0x44c39781390f2d) (w 0x64c3bc803901db 0x1c22035c00900d6 0x64c07640c7818e 0x3b638982cd0072)))))) (q (q (q (q (q (w 0x1a3c0b540fb80d6 0x4de07985f48227 0x4e633282ff0cb5 0xe020a5c21100bd) (w 0xc2407c41538792 0x21e2c7808681f3 0x18aa067c0cf0539 0x364199415986c6)) (q (w 0x28415140d9861a 0x18cc370862682bf 0x11020b0c30305fe 0x3bc19880b104ba) (w 0xb6c16c807d017a 0x7cc0fa862302c2 0x12cc357854f0536 0x14b429385310142))) (q (q (w 0x11220b0c6250512 0x1b8a0b2c26b028a 0xc0c3138633085e 0x1794079833305fe) (w 0x1abc05084470c4a 0x14b41b5862f0a62 0x5c609880fa82d3 0x18bc0b881690c51)) (q (w 0x1e020b4c62306d6 0x18c4004862902c2 0x134c3404161803e 0x1aa43ec417785fe) (w 0x58631581610f36 0x14cc00f87810c61 0x71e0fb805e836f 0x20c10d82cd0552)))) (q (q (q (w 0x7c318877d02e6 0x17943078183093a 0x5a20b9c1b70e02 0x5cc0b087810d52) (w 0x183a0b0c01f0c62 0x18c40b086250796 0x11a0b0c5e5003e 0x6fc20b40478116)) (q (w 0x1fc04f4169862a 0x27e1c685f080ff 0x5ce305818d0be9 0x5cc0d9818d013d) (w 0x6de1c6863c82e7 0x195a0dfc38d0c95 0xc5c07041cf871a 0x48c2de805e81c3))) (q (q (w 0x7ae00b816083d3 0xf740e2826d05a9 0x10ac1df80b70dda 0xb2438941c5885e) (w 0x27c0d681bf03db 0x11cc1df870e83df 0x1004296828f08aa 0x7ce1fd801901ba)) (q (w 0x7be0f78183013d 0x69c0f781f3039d 0x69e1fd801901ba 0x7bc06e81ed00d5) (w 0x69c06f87e1039e 0xe34334406b87f6 0x5cc37981b281bf 0x94a035c3fb00d6))))) (q (q (q (q (w 0x26c0f4417383fa 0x94c03581608137 0x1ac1b680e280d7 0x6dc1fd814b0366) (w 0x48c126835e8297 0x52c1b580e2834f 0xd7a035c3fb00d6 0xdb4038414b8216)) (q (w 0x37e03580de80e3 0x6ca09fc323027d 0xd9406f41b386ce 0x3740238252839f) (w 0x38c03582990012 0x6ca023c3fb02e6 0x73c0db80df0d52 0x5cc0718047037e))) (q (q (w 0x17ba023c09f07f6 0x186432f8649035a 0x11240e5826080d7 0x4c4337409f82d2) (w 0x3a06ec56f06c6 0x4442bf40df8fba 0x3cc0c680a28223 0x19ec0d7811282e7)) (q (w 0x18840808181003e 0xc1407741ad8c1a 0x6ce00c859c81df 0x6de2d385710d09) (w 0x2d4296801f01ed 0x10431040b58c42 0x2d416580d700ce 0x1882020c1ad0ca2)))) (q (q (q (w 0x6b402085f702b6 0x10438981ac8083 0x10406e86788083 0x190c02080ca80cf) (w 0x32e0c885b2816b 0xfbc28f86af00dd 0x7c2eb40cb8196 0x131427540cb8196)) (q (w 0x16ec06585db00de 0x32e00f866280df 0x35e396814d0dd9 0xc2401280290569) (w 0x160206ec0190b5e 0x37423284ed0ebe 0x37600c85af0612 0xfda07bc3630b4d))) (q (q (w 0x10041cc8397017e 0x16ac16c82db07fa 0xc0008541003e 0x136c3748055000a) (w 0x136427b816309aa 0xa3c0128311056e 0xa401380dd0b3a 0x1d042c0400181ee)) (q (w 0x164434b85890b2a 0x1a7400085af06ca 0x3dc17f82b709aa 0x167414780250052) (w 0x97c2c2400181ba 0x16641b283670b22 0xfba000c0f70002 0x8c01280f30df6))))))) (q (q (q (q (q (q (w 0x1600e813e8007 0x16841b780c70b21 0x1c4c2c240278002 0xf2c2c44027804e) (w 0xb242c085ab0b2a 0x16ba013c01f004e 0x1d4c1da40bf8366 0x6c421c81af0a06)) (q (w 0x9fc08b80c30b12 0x119437484ed0a76 0xa418482b509aa 0x15402980250a82) (w 0x1664000801f0b56 0x28a000c06f004e 0xac426e847d01e6 0x5fc14782ff0b02))) (q (q (w 0x16bc00c84230b3a 0x8c01280290002 0x1602000c0270b32 0x94354858502e6) (w 0x11d400085910046 0x9427985808003 0x1624000859508ea 0x159418480be8003)) (q (w 0x16640128029056a 0x60008263004e 0x42d381910005 0xdac32040018b02) (w 0x8e03784508007 0xf2012c06f0871 0x1bc21d402780de 0x403780588053)))) (q (q (q (w 0x1bc0008448807b 0x4037845e80a7 0x4037868280ab 0x28e000843280b3) (w 0x2fe037800109c5 0xd52061c001086d 0x400340c78002 0x1bc0008086800f)) (q (w 0x25e0008096810f 0xf6a06ec06f0401 0x1bc2b640f78002 0x1bc0e541178002) (w 0x1bc1f5413f8002 0x4008414d8002 0x16e037805a8023 0x56e037800102c9))) (q (q (w 0xc603780010061 0x6000806f013d 0x8a037c06f036d 0x11fc011405380a6) (w 0xbfc00c8662813f 0x18820b1c659083a 0x3c2fd41658b16 0x70c03a41ad8c1a)) (q (w 0x6be0dc803080eb 0x1aac072826d0279 0x12d402a40e5885e 0x47408d80308363) (w 0x5cc03d80a48063 0x3aa03dc0f3031a 0x1c242bf86c30782 0x1a40328080814b))))) (q (q (q (q (w 0x1a61b1865e80cb 0x272075c0f30efd 0x1d0c329877902fe 0x199204ec08b02be) (w 0xfb404e811b8196 0x8bc0af811a813b 0x22c1f6809d0c72 0x46e1e58664813b)) (q (w 0x2762f6809d0c2d 0x64c372857d0665 0x14c435785ed01e6 0x7c21786650e36) (w 0x10d430b809d0c8e 0x191a0afc1eb013b 0x1a5c1f680cb0236 0x180c1b786390bda))) (q (q (w 0x27630b809d02be 0x4f2065c60303e2 0x15206bc3bf01ae 0x6f4134405588e2) (w 0x4f617a80508237 0x27202ac05500f5 0xc2417f80410032 0x18020afc65700f7)) (q (w 0x1d4213417380f6 0xddc2f5418d8d46 0x640f541b380f6 0x59c0168644836f) (w 0x1e0429680a100f6 0xb621a81b7013a 0x18dc0dc803300a9 0xc1418081b30e96)))) (q (q (q (w 0x131423b82cd00f6 0xfcc21a803f02e6 0xfe0b0809d005a 0x64020836f00e5) (w 0xfcc1668167007e 0xb621a8173005a 0x6402080850b45 0xfc07d85fc807f)) (q (w 0xfe0af80190082 0x29c2b483ab0381 0x17c36d824302ce 0x58400c804105fa) (w 0x1aa401c8115007e 0x640208161037a 0x5c400440398326 0x59a01cc039007f))) (q (q (w 0x6402081610026 0x10bc2be40138072 0x1bb2009c02d0026 0xae40d3402d885e) (w 0xb4355803b064a 0xb621783bf07e6 0xcc067808b0c3d 0x1cfc305403382fe)) (q (w 0x193c2fa81370066 0x274371815507ea 0xce21786410032 0xefc05b806501c9) (w 0xe41b4866c8073 0x1cfc30586410066 0x17d4264861e8067 0x1b7c32781390cb6)))))) (q (q (q (q (q (w 0x10bc0198019096e 0x193c3ea81608067 0x8a02ac0330cf6 0xbc3184023827e) (w 0x19ec076860b0c3e 0x12f2017c5f50066 0xce017866d0e26 0x19b401982cd09c9)) (q (w 0x41c02c402f805e 0x15430f403382d2 0x2c2017c5f5005e 0x5a02ac07d017a) (w 0xfe14c8161007e 0x274181818702c1 0x14c201fc041007e 0xecc01940738986))) (q (q (w 0x127c01d817880f7 0xee01f842f007e 0x1bbc19c834500e5 0x274144816100d6) (w 0xec14c80130032 0x10bc1fa817f007e 0x1cfc06b403b807e 0x9f401d803f085e)) (q (w 0x4c29886af0662 0xff41c581c480d7 0x1ae01d803f00d6 0x43401f803b02f6) (w 0xee01d803f00d6 0x1abc28b86c901b1 0x8cc16c403f8a3e 0x1ce01e849080d7)))) (q (q (q (w 0x1f632682890355 0x1bb40a5827700e9 0x1a92042c4d7077e 0x4f403a808b87c6) (w 0xb62058c22d0276 0x118c05f85cd035e 0xa3c2b8845908aa 0x2c2ec80d30cb2)) (q (w 0xd04045801d0d4e 0x36c335869b0ce2 0x49c09d80b10dda 0x198c0cd813d045a) (w 0x2fa00ec62f0032 0x7f4326408b88aa 0x6442f640b18c9e 0x1a9c3528074816f))) (q (q (w 0x198c28d85ec817b 0x198a05fc2fd013a 0x137a067c09d016e 0xfbc33140d38526) (w 0x9c40a940d9813a 0x19841c5803702a2 0x1464374875307fe 0x199406781a101b2)) (q (w 0x32a01bc62909ae 0xde05f80370216 0x199a05fc42d0dd9 0x2743318069006e) (w 0x56c2458070806f 0x2240eb819f028a 0xfc0de85ed01e6 0x151c3b385210896))))) (q (q (q (q (w 0xdc1f785170d92 0x198c05b809d0cc6 0xcc201bc629013a 0x34c06e4069806a) (w 0x6e0c2801a80e3 0xc0c20983ab06b1 0x145c364810b02ba 0x104c03d876a8113)) (q (w 0x23a03dc3030dba 0x1dc0b680f301e2 0x11ac03d8633033a 0xa5c24680c3018e) (w 0x1bf414480f7052a 0x112c28b86c90a32 0x1dac36e407b8a42 0x1ec21f83390cde))) (q (q (w 0x6b404485170d92 0x5408180fd0202 0x561f785170d92 0x18ba03dc0410cf1) (w 0x3cc2f4408982c2 0xce1898032811f 0xc61bd803106f1 0x17a407980130665)) (q (w 0x58437785310d5e 0x6401b409d8076 0x1dfc17e818c816f 0x17a4079842f0efa) (w 0xfb401b80d500f6 0xbc01d800902c2 0x30e1e88009803e 0x1e143d440cb83d6)))) (q (q (q (w 0x9fc04f40cf82c2 0x25407f812b032e 0x3e437484a10d5e 0x14e429e81770526) (w 0x6f4079871903fe 0x178c308861502ca 0x4c06785550c32 0x58438986a90592)) (q (w 0x32c020802f0efa 0x2600f80090186 0xec0b087e501da 0x5c020801f005e) (w 0x1cfc01c401382c2 0x4c21786970dc6 0xb404e40398012 0x24009801f005e))) (q (q (w 0x53416e40098072 0x7e0de84828027 0x1702016c3ef00f5 0x4dc199402f830a) (w 0xee00485508073 0x5f400480790851 0x1eac37384eb0be6 0x2421683b90cee)) (q (w 0x1e600482588083 0x3440da81350055 0x1a54216846f0772 0x794020402b8736) (w 0x62c1fe852d0dee 0x24015804b0716 0x58c0d080ea8097 0x2433b862f0be6)))))))) (q (q (q (q (q (q (q (w 0x14b437b81e4812b 0x2543ae809507fa 0x12e1c5802b0096 0x18c19e81250d65) (w 0x12e00c839f0096 0xcf4092804f0265 0x54c1dc83830032 0x1040c5404b8096)) (q (w 0x1ba41b180c08083 0x12c02081e50a32 0xbfc04840418056 0x13e004866b0caa) (w 0x14ac22c846305b5 0xd8c04a4063851e 0xac0258041009e 0x17ca00cc019006e))) (q (q (w 0x2433b861d0796 0x19aa015c0090c9a 0x242f940418012 0x13e004861c8097) (w 0x1962048c0090c99 0x2416840958012 0x27e0048676813b 0x15c2060c0090ce1)) (q (w 0x2430440c38012 0x33e00487308197 0x1eba068c0090e29 0x243d540d38012) (w 0x36600485a881ab 0x173a06dc00901c5 0x2403740dd8012 0x186004806080df)))) (q (q (q (w 0x2c2071c00902c5 0x2403e40b18012 0x76004801c80fb 0x762004c0090d6d) (w 0x3cc0c883350af2 0x3ae173803681cb 0x1aa076c76300f5 0x90c01b406b8512)) (q (w 0x3ee18c803681f3 0xda07fc31d006d 0xbac01b410b85de 0x4561718036821b) (w 0xda092c2e1006d 0x10b4042403785ca 0x10b400280bc810b 0x4ae266804e800b))) (q (q (w 0x137c14781e30c29 0x4ac05b80190e3a 0x4ae027802f0daa 0x30419d834b0e55) (w 0x252099c0b7051e 0x4ce06d8133000a 0x244082801d0d25 0x36c1c5842d0266)) (q (w 0x4de29c800e8267 0xb7405680ab00a5 0x2ae1d783b106e6 0xb6408f82950025) (w 0xb5c0cc401386fa 0x136c18180aa8273 0x136c19d80128157 0xe3c1c880ab09f6))))) (q (q (q (q (w 0x1ec18180c30182 0x4e420c40138266 0x1284055801306ea 0xe441c7833b0186) (w 0x1ec0de83030182 0x4cc03d81370266 0x60438780ca8027 0x4c04440ab809e)) (q (w 0x8a406486988027 0xcac0a38755022a 0xdc07380208197 0xaac15380cb024a) (w 0x452010c10d081a 0x39e19583a90f26 0x4de0928749006d 0x66c025801f009d))) (q (q (w 0x1ec04480ff012a 0x2c15c8582803f 0x9cc00f81230102 0x7c22e8114803f) (w 0x8409b80e7054a 0x65a00fc10d081a 0x86044819b014e 0x3cc0ea857903c1)) (q (w 0x112c03283d50096 0x30402085a30a7e 0x19617e807b037a 0x9cc03282c700f1) (w 0x39c1528021022a 0x14e4250819b026e 0x6f406080410b46 0x342010c07b0112)))) (q (q (q (w 0xa9c0658037014e 0x14e425080210556 0x6f400f80410b46 0x434206819b0112) (w 0x4cc03d838b0026 0x4e06d80910182 0x12a00fc4a70331 0x10a010c1bd0312)) (q (w 0x28424b82a1069e 0x3ec0054065811a 0x1bc4274400b81fe 0x1ec0de804b0ebe) (w 0x47c03740798266 0x12841468195023a 0x14ec29c8455068e 0x2063b381bd033a))) (q (q (w 0x1bc01280fd0085 0x3aa065c0c300b2 0x6641be80a70462 0xcec004808081f7) (w 0x1ec185830d0182 0x2ac21e4009809e 0x1bc08581db04ea 0x29c054811501d6)) (q (w 0x9404681a501a2 0x47408f8059012e 0x1be02780c10186 0x65407d81a50045) (w 0x30c25184fd00de 0x32a011c04f0182 0xec422a8347051a 0x25a037c4970676)))))) (q (q (q (q (q (w 0x94032804301fa 0x12fc11c4025892e 0x3f4252800709fe 0xcec0d28043032a) (w 0x1402003c28b051a 0x121411c80b3003e 0x1c0138029097e 0x115419d828d0516)) (q (w 0x1bc0128059023a 0x240de8023092e 0xc0c186830b009e 0xcec061807905fa) (w 0x1ec06d8391071e 0x22400980c10266 0xb642b38332800f 0x81422781b08013))) (q (q (w 0xa3c022810701c2 0x7e07c83808027 0x1dea011c0cf0705 0x9636586dd06d6) (w 0x9e09b80e70549 0xa9a014c3030825 0x51c1c34027804e 0xaac0a380368087)) (q (w 0x59201bc0cd0192 0x46a022c6150622 0x1ec04a808901ba 0x43404e802680b3) (w 0x4d402180d280cb 0xe6c2068037036a 0x9201bc065021a 0xdc02c8025805e)))) (q (q (q (w 0xfc09380528087 0x314206822d00ae 0x540b5816f0336 0x1dec0a4841104fe) (w 0x1abc36280290dba 0x145c28f86fd0d92 0xbc14f83ef0a32 0xfe021839b006e)) (q (w 0x9a429c81190045 0x38c0ce81bd0a8e 0xfc02780950112 0x8e01b80430736) (w 0x67428c80150285 0x1ec07686330e42 0x8e01b80230c42 0x49422e81470555))) (q (q (w 0xeac2c14037822a 0x145c364876d0826 0x43401382b907de 0x9e017800b05fa) (w 0xe6c206819b01c9 0x151c2f2810d02ae 0xdc01382fd01fe 0x1abc28b86c9021a)) (q (w 0xfbc290844b0a3e 0x12ba011c02f0046 0x224079846d091e 0xbf4011804b009e) (w 0x94011c10d006e 0x13c06f804a804b 0x60c02540278112 0x8c0128026806f))))) (q (q (q (q (w 0xf42834023816a 0x9e19c8070804b 0x1ca201ec1df05b1 0xd3408a403f82ba) (w 0x10e17e81670ed2 0x43402185470a85 0x1b24250851f0d5e 0xbc1f785190a2e)) (q (w 0xf401380128087 0x189c2e4828f067e 0x104426d854702d2 0x1b7401486c50292) (w 0x1b241318043008a 0xfbc28c85170dfa 0x4e0178023043a 0x9e08681c700d9))) (q (q (w 0xa61b1805d0c31 0xf601180270025 0x10e01786cb02c9 0x151c1d5870902b1) (w 0x4c01e83030826 0x164c09040138046 0x79c23384870146 0x65407a80af0282)) (q (w 0x1d3414081d102da 0x1d6c2f281bd033a 0x1bdc250844b0d8a 0x14ec29c853f092e) (w 0x10c01782990026 0x12a009c03d0606 0x6740de80950906 0x9c009804f0112)))) (q (q (q (w 0x11b402540278046 0xc0c20b853f0896 0x13c04481bd004e 0xc1c03940138026) (w 0x6a419980770372 0x1240ce85f701e6 0x1abc394810f0cba 0x6c290844b0a3e)) (q (w 0xb428c86fd00f6 0x9e07686210c66 0xb1c15380150219 0x20c03d874d004e) (w 0xb428c86fd02da 0x3b43108633033a 0x35a009c0230026 0x214376807504da))) (q (q (w 0x4c00ac42d017a 0x9e078807e8047 0x674290844b00ed 0x11ac01383ef091a) (w 0xa5407e80f7018e 0x6c3a6816d052e 0x2dc14c86fd09be 0x564095819d06da)) (q (w 0xfbc28c86fd0d8a 0x4c00c812b08e6 0x6ea00dc023005e 0xd4c018402d815a) (w 0x13f405c8791005a 0x115402884d50946 0x74147869309be 0x1c06082fd012a))))))) (q (q (q (q (q (q (w 0x6405e8005020a 0x8c0208339085a 0x4ac00d80c30112 0x35a009c013016e) (w 0x2fc08480750506 0x7604387668037 0x8e0eb812f03a5 0x12a01ec2890f45)) (q (w 0x84044404389ea 0xdb400885ea8043 0x59c184856306d6 0x1be428c86fd0d3a) (w 0x191401783ef0a3e 0x182022c3090026 0x11400982fd0136 0x18404985d4808b))) (q (q (w 0xdb43ce80228093 0x122c1f785210896 0x1a341d683b1027e 0x8e017830d0822) (w 0x1b2420a83630ed5 0xbc01183ef0a2e 0x151c3124023808a 0x11600985170d92)) (q (w 0x114028c02f07dd 0x1c0c28f40458046 0xbc33f862680a7 0x145c36485470676) (w 0x8c28b86c90e9e 0x12404c800a80af 0x8c00984130756 0x1b2437c854700ae)))) (q (q (q (w 0x8c02285170a3e 0x14c2f7400b80a2 0x1a3428b86c90f1e 0x2c0f280230016) (w 0x4c04784448017 0x1a742238068808b 0x1ac28f86af0a32 0x41d784c1008a)) (q (w 0x41c209851909b6 0x45a000c5170d92 0x4325828906c6 0x2c0b480230026) (w 0x942000c5170d92 0x2e26d829d00aa 0xfc000c00100a1 0x13a000c0010686))) (q (q (w 0x86048807b0042 0x13a000c0010026 0xa2403d83030086 0x1d1436e40238122) (w 0x1a74005403f8512 0x7341f7400b8512 0x2c27585190666 0x1b7401981690902)) (q (w 0x4c400b400b8606 0x400986250f12 0xedc00f805e802f 0x742a3401f8736) (w 0x7c30c862b033a 0x145c37e84a10d92 0x401783ef0a32 0x56200bc363002e))))) (q (q (q (q (w 0x400b81bd003e 0x4c010800100ce 0x45c007800a802f 0x146c2f4401d8606) (w 0xa2400e401f8606 0x145c3648169003e 0x41b8801307de 0x4c43c4401d802e)) (q (w 0x99c004401f8bfe 0x104c00581cd004a 0xa240b486dd020e 0x53c02a40098606) (w 0x944077833103ba 0x3414e829b05b2 0x14f405084db0d5e 0xa24004853b0a72))) (q (q (w 0x12e401a40098606 0xb640ee825d0476 0x14e4127821f09b6 0x6f400780e9007e) (w 0x7c14483030012 0x5c00083710026 0x2004c01d031e 0x5c011800900ce)) (q (w 0x21432440018026 0x41b683630bfe 0xf401840098026 0x128c27e84c7005a) (w 0xa2406180d9087e 0x21400d83608017 0x68a006c001085a 0x405b82890032)))) (q (q (q (w 0xbc00683ef0a32 0x5400040098012 0x2dc009807c801b 0x64060800d0082) (w 0x22a007c0090002 0x16c0ce800b0292 0xc3c03185650112 0x1404a80e30992)) (q (w 0xce414480c30256 0x304003800d0082 0x13ac07784d50032 0x24400080b7001e) (w 0xc000c0090026 0x26000803a800b 0x1852005c037009d 0x1d9402381c90052))) (q (q (w 0x4095861f0c42 0x43c00885f4801b 0x3410e85750012 0x1be428c86fd0d3a) (w 0x5d400083ef0a3e 0x2c4309400d801a 0x360178001001a 0x1464374871b0009)) (q (w 0xbc006829f07de 0x178a002c0010056 0x17e4098804d0eb6 0x36000861f06da) (w 0x1c8428f86af0071 0xc00080a50d3e 0x5d4000800d000a 0xa3c0944003801a)))))) (q (q (q (w 0xdac32081110cb6 0xefc00c87a70012 0x400180b7000a 0x4b400c87368013) (w 0x19b2001c0090006 0x186436a8001098a 0x27a001c00306c6 0x6a402540018002)) (q (w 0x43c281bd0956 0xc03d804f0112 0x119c01380768013 0x3f407b80a3091a) (w 0x2ec08981010206 0xa5c14a844b01aa 0x37439b854b0a66 0x1414c8019000e))) (w 0x2405b804f0186 0x2a000c0030002 0x1005e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h76 h89 h91 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have good : Claims4 f s2268668 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1760,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4038⟩,⟨(R u1 Z379 1),(R Z2034 u56 56),Z3443,(R u1 Z379 1)⟩,⟨(R u50 Z860 50),(R u48 Z2384 48),Z3809,(R u50 Z860 50)⟩,⟨(R u32 Z1386 32),(R (R Z2747 u113 113) u125 125),(R Z3943 u76 76),(R u32 Z1386 32)⟩⟩,⟨⟨Z88,(R u52 Z1818 52),Z3257,(R Z4062 u90 90)⟩,⟨(R Z550 u44 44),(R (R Z2142 u46 46) u58 58),Z3591,(R Z550 u44 44)⟩,⟨(R Z1027 u5 5),Z2424,Z3864,(R Z1027 u5 5)⟩,⟨(R u32 Z1485 32),Z2787,Z3967,(R u32 Z1485 32)⟩⟩,⟨⟨(R u70 Z272 70),Z1892,Z3328,Z4111⟩,⟨(R u6 Z644 6),(R (R Z2219 u105 105) u123 123),Z3689,(R u6 Z644 6)⟩,⟨(R u7 Z1113 7),(R u57 Z2499 57),Z3895,(R u7 Z1113 7)⟩,⟨Z1549,(R u120 Z2838 120),(R Z3988 u93 93),Z1549⟩⟩,⟨⟨(R u71 Z309 71),(R u7 Z1967 7),Z3386,Z4135⟩,⟨(R u7 Z703 7),(R (R Z2323 u105 105) u125 125),Z3735,(R u7 Z703 7)⟩,⟨(R u32 Z1174 32),(R (R Z2646 u113 113) u123 123),Z3918,(R u32 Z1174 32)⟩,⟨(R u1 Z1656 1),(R u120 (R Z2908 u116 116) 120),(R Z4015 u76 76),(R u1 Z1656 1)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1775,(R (R Z3206 u122 122) u125 125),Z4045⟩,⟨Z433,(R u57 Z2070 57),Z3524,Z433⟩,⟨Z931,(R u48 Z2388 48),Z3830,Z931⟩,⟨Z1390,(R (R Z2752 u113 113) u125 125),(R Z3947 u90 90),Z1390⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1836,(R (R Z3263 u123 123) u125 125),(R Z4081 u93 93)⟩,⟨Z586,(R (R Z2167 u105 105) u122 122),Z3613,Z586⟩,⟨(R u6 Z1063 6),(R Z2430 u112 112),Z3874,(R u6 Z1063 6)⟩,⟨Z1490,(R Z2804 u114 114),Z3974,Z1490⟩⟩,⟨⟨(R u70 Z276 70),Z1905,Z3337,Z4117⟩,⟨(R u70 Z667 70),Z2252,Z3708,(R u70 Z667 70)⟩,⟨(R u7 Z1130 7),(R u50 Z2551 50),Z3901,(R u7 Z1130 7)⟩,⟨(R u32 Z1588 32),Z2843,Z3995,(R u32 Z1588 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1977 7),Z3415,Z4153⟩,⟨(R u71 Z729 71),Z2360,Z3758,(R u71 Z729 71)⟩,⟨(R Z1210 u96 96),(R u52 Z2657 52),Z3922,(R Z1210 u96 96)⟩,⟨(R u65 Z1679 65),(R u57 Z2926 57),(R Z4021 u76 76),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1783,Z3231,(R Z4051 u90 90)⟩,⟨(R (R (R Z468 u73 73) u76 76) u90 90),(R u57 Z2078 57),Z3550,(R (R (R Z468 u73 73) u76 76) u90 90)⟩,⟨(R Z1000 u116 116),Z2394,Z3840,(R Z1000 u116 116)⟩,⟨(R u32 Z1394 32),(R u50 Z2760 50),Z3955,(R u32 Z1394 32)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1852,(R u120 Z3301 120),(R Z4088 u93 93)⟩,⟨(R Z601 u5 5),(R Z2192 u44 44),Z3619,(R Z601 u5 5)⟩,⟨(R u70 Z1086 70),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3878,(R u70 Z1086 70)⟩,⟨Z1499,Z2821,Z3978,Z1499⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u70 Z1938 70),Z3372,Z4122⟩,⟨(R u70 Z679 70),(R (R Z2274 u76 76) u112 112),Z3715,(R u70 Z679 70)⟩,⟨(R u71 Z1148 71),(R (R u50 Z2566 50) u58 58),Z3905,(R u71 Z1148 71)⟩,⟨(R (R u32 Z1609 32) u64 64),Z2849,Z4003,(R (R u32 Z1609 32) u64 64)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u71 Z1997 71),Z3425,Z4159⟩,⟨(R u48 (R u32 Z755 32) 48),Z2365,Z3763,(R u48 (R u32 Z755 32) 48)⟩,⟨(R (R Z1294 u25 25) u58 58),Z2700,Z3933,(R (R Z1294 u25 25) u58 58)⟩,⟨(R u50 Z1701 50),Z3097,(R Z4027 u76 76),(R u50 Z1701 50)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1794,(R (R Z3237 u59 59) u61 61),(R Z4057 u90 90)⟩,⟨(R Z500 u27 27),Z2117,Z3568,(R Z500 u27 27)⟩,⟨Z1004,Z2419,Z3859,Z1004⟩,⟨(R (R Z1454 u25 25) u61 61),(R u50 Z2771 50),Z3959,(R (R Z1454 u25 25) u61 61)⟩⟩,⟨⟨(R Z189 u76 76),(R Z1874 u5 5),Z3320,Z4104⟩,⟨Z633,Z2201,Z3661,Z633⟩,⟨(R u70 Z1095 70),(R u57 (R u50 Z2490 50) 57),Z3882,(R u70 Z1095 70)⟩,⟨(R u32 Z1536 32),(R u120 Z2834 120),Z3982,(R u32 Z1536 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u70 Z1949 70),Z3380,Z4129⟩,⟨(R u7 Z694 7),(R (R Z2297 u46 46) u61 61),Z3721,(R u7 Z694 7)⟩,⟨(R u71 Z1156 71),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3911 u93 93),(R u71 Z1156 71)⟩,⟨(R (R u32 Z1613 32) u64 64),(R u120 Z2894 120),Z4010,(R (R u32 Z1613 32) u64 64)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u71 Z2003 71),Z3434,Z4166⟩,⟨Z845,(R Z2379 u112 112),Z3801,Z845⟩,⟨(R u91 (R u89 Z1362 89) 91),(R Z2721 u61 61),Z3938,(R u91 (R u89 Z1362 89) 91)⟩,⟨Z1730,(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4032 u90 90),Z1730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1763,Z3198,Z4039⟩,⟨Z421,(R u120 Z2043 120),Z3445,Z421⟩,⟨(R u50 Z863 50),(R u48 Z2385 48),Z3820,(R u50 Z863 50)⟩,⟨(R u32 Z1387 32),(R (R Z2748 u113 113) u125 125),(R Z3944 u76 76),(R u32 Z1387 32)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1827,(R (R Z3258 u123 123) u125 125),(R Z4078 u93 93)⟩,⟨(R Z552 u44 44),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3593,(R Z552 u44 44)⟩,⟨Z1034,Z2425,Z3866,Z1034⟩,⟨Z1486,Z2788,Z3968,Z1486⟩⟩,⟨⟨(R u70 Z273 70),Z1895,Z3331,Z4112⟩,⟨(R u6 Z647 6),(R (R Z2220 u105 105) u123 123),Z3692,(R u6 Z647 6)⟩,⟨(R u7 Z1118 7),(R u57 Z2502 57),Z3896,(R u7 Z1118 7)⟩,⟨(R u91 Z1578 91),(R u120 Z2839 120),Z3992,(R u91 Z1578 91)⟩⟩,⟨⟨(R u71 Z310 71),(R u7 Z1968 7),Z3388,Z4137⟩,⟨(R u71 Z723 71),(R (R Z2325 u105 105) u125 125),Z3737,(R u71 Z723 71)⟩,⟨(R Z1186 u56 56),(R u52 (R u50 Z2649 50) 52),Z3919,(R Z1186 u56 56)⟩,⟨(R u1 Z1659 1),(R u120 Z2909 120),(R (R Z4016 u76 76) u90 90),(R u1 Z1659 1)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1777,(R (R Z3207 u122 122) u125 125),Z4046⟩,⟨Z437,(R u57 Z2072 57),Z3545,Z437⟩,⟨(R u91 Z933 91),(R u48 Z2390 48),Z3833,(R u91 Z933 91)⟩,⟨Z1391,Z2753,(R Z3948 u90 90),Z1391⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1848 u116 116),Z3291,(R Z4084 u93 93)⟩,⟨Z590,(R (R Z2168 u105 105) u122 122),Z3615,Z590⟩,⟨(R u6 Z1067 6),(R Z2431 u112 112),Z3875,(R u6 Z1067 6)⟩,⟨Z1491,Z2806,Z3975,Z1491⟩⟩,⟨⟨(R u70 Z277 70),(R u6 Z1909 6),Z3339,Z4118⟩,⟨(R u70 Z668 70),Z2257,Z3710,(R u70 Z668 70)⟩,⟨(R u71 Z1142 71),(R u52 (R u50 Z2553 50) 52),Z3902,(R u71 Z1142 71)⟩,⟨(R u32 Z1590 32),Z2844,Z3996,(R u32 Z1590 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u7 Z1978 7),Z3417,Z4155⟩,⟨(R u71 Z730 71),Z2361,Z3759,(R u71 Z730 71)⟩,⟨(R (R Z1291 u25 25) u58 58),(R u52 (R u50 Z2661 50) 52),Z3927,(R (R Z1291 u25 25) u58 58)⟩,⟨(R (R Z1687 u105 105) u113 113),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R Z4022 u76 76),(R (R Z1687 u105 105) u113 113)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1784,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4052 u90 90)⟩,⟨Z474,(R u57 Z2080 57),Z3563,Z474⟩,⟨(R Z1001 u116 116),Z2396,Z3841,(R Z1001 u116 116)⟩,⟨(R u91 Z1410 91),Z2761,Z3956,(R u91 Z1410 91)⟩⟩,⟨⟨Z161,Z1860,Z3317,(R Z4089 u93 93)⟩,⟨(R Z602 u5 5),(R (R Z2193 u44 44) u59 59),Z3620,(R Z602 u5 5)⟩,⟨(R u70 Z1089 70),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3879,(R u70 Z1089 70)⟩,⟨Z1500,Z2823,(R Z3979 u76 76),Z1500⟩⟩,⟨⟨(R u7 Z293 7),(R u70 Z1940 70),Z3373,Z4123⟩,⟨Z686,(R (R Z2275 u76 76) u112 112),Z3716,Z686⟩,⟨(R u71 Z1150 71),(R u52 Z2600 52),Z3906,(R u71 Z1150 71)⟩,⟨(R (R u32 Z1610 32) u64 64),Z2850,Z4004,(R (R u32 Z1610 32) u64 64)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u71 Z1999 71),Z3427,Z4160⟩,⟨(R u48 (R u32 Z758 32) 48),Z2372,Z3775,(R u48 (R u32 Z758 32) 48)⟩,⟨(R Z1295 u58 58),Z2703,Z3934,(R Z1295 u58 58)⟩,⟨(R u50 Z1707 50),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4029 u76 76),(R u50 Z1707 50)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1795,Z3245,(R Z4058 u90 90)⟩,⟨(R u91 Z519 91),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3569,(R u91 Z519 91)⟩,⟨Z1013,Z2420,Z3860,Z1013⟩,⟨Z1481,(R u120 Z2781 120),Z3960,Z1481⟩⟩,⟨⟨(R u6 Z261 6),(R Z1875 u5 5),Z3321,Z4107⟩,⟨(R u6 Z635 6),Z2203,Z3665,(R u6 Z635 6)⟩,⟨(R u70 Z1097 70),(R u57 (R u50 Z2493 50) 57),Z3883,(R u70 Z1097 70)⟩,⟨(R u32 Z1537 32),(R u120 Z2835 120),(R Z3983 u90 90),(R u32 Z1537 32)⟩⟩,⟨⟨(R u71 Z301 71),(R u70 Z1950 70),Z3382,Z4130⟩,⟨(R u7 Z695 7),(R (R Z2299 u46 46) u61 61),Z3722,(R u7 Z695 7)⟩,⟨Z1158,(R (R Z2643 u113 113) u116 116),(R Z3912 u93 93),Z1158⟩,⟨Z1640,(R u120 Z2899 120),Z4011,Z1640⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z2004 71),Z3437,Z4167⟩,⟨Z847,(R Z2381 u112 112),Z3803,Z847⟩,⟨(R u91 Z1365 91),(R Z2722 u61 61),Z3939,(R u91 Z1365 91)⟩,⟨(R Z1742 u114 114),Z3158,(R Z4034 u93 93),(R Z1742 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1769,Z3200,Z4042⟩,⟨Z424,(R Z2059 u112 112),Z3446,Z424⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),(R u48 Z2386 48),Z3823,(R (R (R Z896 u81 81) u90 90) u114 114)⟩,⟨(R u32 Z1388 32),(R Z2750 u125 125),Z3945,(R u32 Z1388 32)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1830,(R (R Z3259 u123 123) u125 125),(R Z4079 u93 93)⟩,⟨(R Z553 u44 44),(R (R Z2164 u105 105) u122 122),Z3594,(R Z553 u44 44)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2427,Z3868,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,⟨Z1487,(R u120 Z2793 120),Z3970,Z1487⟩⟩,⟨⟨(R u70 Z274 70),(R Z1900 u69 69),Z3333,Z4113⟩,⟨(R u6 Z650 6),(R (R Z2222 u105 105) u123 123),Z3696,(R u6 Z650 6)⟩,⟨(R u7 Z1120 7),(R u57 Z2503 57),Z3897,(R u7 Z1120 7)⟩,⟨(R u91 Z1579 91),(R u120 Z2840 120),Z3993,(R u91 Z1579 91)⟩⟩,⟨⟨(R u71 Z311 71),(R u7 Z1971 7),Z3390,Z4138⟩,⟨(R u71 Z726 71),(R (R Z2327 u105 105) u125 125),Z3739,(R u71 Z726 71)⟩,⟨(R u120 Z1193 120),(R u52 (R u50 Z2650 50) 52),Z3920,(R u120 Z1193 120)⟩,⟨(R u65 Z1670 65),(R u120 (R Z2910 u116 116) 120),(R (R Z4018 u76 76) u93 93),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1778,(R (R Z3209 u122 122) u125 125),Z4047⟩,⟨Z440,(R u57 Z2074 57),Z3547,Z440⟩,⟨(R u91 Z942 91),(R u48 Z2392 48),Z3835,(R u91 Z942 91)⟩,⟨(R u32 Z1392 32),(R u50 Z2758 50),(R Z3951 u93 93),(R u32 Z1392 32)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1850 u116 116),(R u120 Z3292 120),(R Z4085 u93 93)⟩,⟨Z596,Z2170,Z3616,Z596⟩,⟨(R u6 Z1069 6),(R Z2432 u112 112),Z3876,(R u6 Z1069 6)⟩,⟨(R u32 Z1492 32),Z2817,Z3976,(R u32 Z1492 32)⟩⟩,⟨⟨(R u70 Z278 70),(R u6 Z1915 6),Z3341,Z4120⟩,⟨(R u70 Z676 70),Z2263,Z3712,(R u70 Z676 70)⟩,⟨(R u71 Z1144 71),(R u52 (R u50 Z2557 50) 52),(R Z3903 u76 76),(R u71 Z1144 71)⟩,⟨(R u32 Z1593 32),Z2846,Z3997,(R u32 Z1593 32)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1993 71),Z3418,Z4156⟩,⟨(R u71 Z732 71),Z2362,Z3760,(R u71 Z732 71)⟩,⟨(R (R Z1292 u25 25) u58 58),(R u52 (R u50 Z2662 50) 52),Z3928,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1693,Z3052,(R Z4023 u76 76),Z1693⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1786,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4053 u90 90)⟩,⟨Z481,(R u57 Z2081 57),Z3564,Z481⟩,⟨(R Z1002 u116 116),Z2398,Z3854,(R Z1002 u116 116)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2762,Z3957,(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨Z164,Z1866,Z3318,Z4102⟩,⟨Z610,(R (R Z2195 u44 44) u59 59),Z3645,Z610⟩,⟨(R u70 Z1091 70),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3880,(R u70 Z1091 70)⟩,⟨(R (R (R Z1528 u90 90) u93 93) u96 96),(R Z2829 u56 56),(R Z3980 u76 76),(R (R (R Z1528 u90 90) u93 93) u96 96)⟩⟩,⟨⟨(R u7 Z294 7),(R u70 Z1941 70),Z3376,Z4126⟩,⟨(R u7 Z688 7),Z2276,Z3718,(R u7 Z688 7)⟩,⟨(R u71 Z1153 71),(R Z2620 u59 59),(R Z3907 u90 90),(R u71 Z1153 71)⟩,⟨(R (R u32 Z1611 32) u64 64),Z2858,Z4006,(R (R u32 Z1611 32) u64 64)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u71 Z2000 71),Z3432,Z4161⟩,⟨(R u1 Z798 1),Z2374,Z3780,(R u1 Z798 1)⟩,⟨(R u91 (R u89 Z1350 89) 91),Z2710,Z3935,(R u91 (R u89 Z1350 89) 91)⟩,⟨(R u50 Z1710 50),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z4030 u76 76),(R u50 Z1710 50)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1799,Z3246,(R Z4060 u90 90)⟩,⟨(R (R Z522 u73 73) u76 76),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3570,(R (R Z522 u73 73) u76 76)⟩,⟨Z1019,Z2421,Z3861,Z1019⟩,⟨(R u32 Z1482 32),(R u120 Z2782 120),Z3961,(R u32 Z1482 32)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1880,Z3323,Z4108⟩,⟨(R u6 Z638 6),Z2214,Z3666,(R u6 Z638 6)⟩,⟨(R u70 Z1099 70),(R u57 (R u50 Z2496 50) 57),Z3885,(R u70 Z1099 70)⟩,⟨(R u32 Z1538 32),(R u120 Z2836 120),(R Z3984 u90 90),(R u32 Z1538 32)⟩⟩,⟨⟨(R u71 Z303 71),(R u7 Z1962 7),Z3384,Z4131⟩,⟨(R u7 Z697 7),(R (R Z2300 u46 46) u61 61),Z3724,(R u7 Z697 7)⟩,⟨Z1163,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3916,Z1163⟩,⟨(R u1 Z1647 1),(R u120 (R Z2906 u116 116) 120),Z4012,(R u1 Z1647 1)⟩⟩,⟨⟨(R u1 Z373 1),Z2011,Z3439,(R u1 Z373 1)⟩,⟨(R u50 Z854 50),Z2382,Z3805,(R u50 Z854 50)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z2726 u61 61),Z3941,(R (R u91 Z1373 91) u123 123)⟩,⟨Z1746,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4036,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1774,(R (R Z3205 u122 122) u125 125),Z4043⟩,⟨Z431,(R u57 Z2067 57),Z3517,Z431⟩,⟨(R u91 Z929 91),(R u48 Z2387 48),Z3824,(R u91 Z929 91)⟩,⟨Z1389,(R (R Z2751 u113 113) u125 125),Z3946,Z1389⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1832,(R (R Z3260 u123 123) u125 125),(R Z4080 u93 93)⟩,⟨Z580,(R (R Z2166 u105 105) u122 122),Z3596,Z580⟩,⟨Z1057,(R Z2429 u112 112),Z3873,Z1057⟩,⟨Z1488,(R u120 Z2794 120),Z3973,Z1488⟩⟩,⟨⟨(R u70 Z275 70),(R Z1901 u69 69),Z3335,Z4114⟩,⟨(R u70 Z664 70),Z2251,Z3707,(R u70 Z664 70)⟩,⟨(R u7 Z1126 7),(R u57 Z2505 57),Z3898,(R u7 Z1126 7)⟩,⟨(R (R Z1584 u93 93) u96 96),(R u120 Z2841 120),Z3994,(R (R Z1584 u93 93) u96 96)⟩⟩,⟨⟨(R u71 Z312 71),(R u7 Z1974 7),Z3412,Z4139⟩,⟨(R u71 Z727 71),(R (R Z2328 u105 105) u125 125),Z3756,(R u71 Z727 71)⟩,⟨(R u120 Z1196 120),(R u52 (R u50 Z2651 50) 52),Z3921,(R u120 Z1196 120)⟩,⟨(R u65 Z1673 65),(R u120 (R Z2911 u116 116) 120),(R Z4020 u76 76),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨Z35,Z1780,Z3211,(R (R Z4049 u90 90) u93 93)⟩,⟨Z443,(R u57 Z2076 57),Z3548,Z443⟩,⟨Z951,Z2393,Z3837,Z951⟩,⟨(R u32 Z1393 32),(R u50 Z2759 50),(R Z3952 u93 93),(R u32 Z1393 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1851 u116 116),(R u120 Z3295 120),(R Z4087 u93 93)⟩,⟨Z599,(R (R Z2191 u44 44) u59 59),Z3618,Z599⟩,⟨(R u6 Z1071 6),(R Z2433 u112 112),Z3877,(R u6 Z1071 6)⟩,⟨(R u32 Z1494 32),Z2820,Z3977,(R u32 Z1494 32)⟩⟩,⟨⟨(R u70 Z279 70),(R u6 Z1918 6),Z3352,Z4121⟩,⟨(R u70 Z677 70),(R (R Z2271 u76 76) u112 112),Z3713,(R u70 Z677 70)⟩,⟨(R u71 Z1146 71),(R u50 Z2560 50),(R Z3904 u76 76),(R u71 Z1146 71)⟩,⟨(R u32 Z1599 32),Z2847,Z3998,(R u32 Z1599 32)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u71 Z1994 71),Z3424,Z4157⟩,⟨(R u48 (R u32 Z749 32) 48),Z2363,Z3762,(R u48 (R u32 Z749 32) 48)⟩,⟨(R (R Z1293 u25 25) u58 58),(R u52 (R u50 Z2663 50) 52),Z3930,(R (R Z1293 u25 25) u58 58)⟩,⟨Z1698,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4026 u76 76),Z1698⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1789,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4054 u90 90)⟩,⟨(R Z495 u27 27),(R u57 Z2083 57),Z3566,(R Z495 u27 27)⟩,⟨(R Z1003 u116 116),Z2401,Z3858,(R Z1003 u116 116)⟩,⟨(R (R Z1451 u25 25) u61 61),(R u50 Z2770 50),Z3958,(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨(R Z188 u76 76),Z1869,Z3319,Z4103⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R Z2196 u59 59),Z3651,(R (R (R Z627 u69 69) u73 73) u93 93)⟩,⟨(R u70 Z1093 70),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3881,(R u70 Z1093 70)⟩,⟨Z1534,(R u120 Z2833 120),Z3981,Z1534⟩⟩,⟨⟨(R u7 Z297 7),(R u70 Z1947 70),Z3378,Z4127⟩,⟨(R u7 Z691 7),Z2294,Z3719,(R u7 Z691 7)⟩,⟨(R u71 Z1155 71),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3908 u90 90),(R u71 Z1155 71)⟩,⟨(R (R u32 Z1612 32) u64 64),(R u120 Z2889 120),Z4009,(R (R u32 Z1612 32) u64 64)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u71 Z2002 71),Z3433,Z4165⟩,⟨(R u1 Z811 1),(R Z2377 u112 112),Z3789,(R u1 Z811 1)⟩,⟨(R u91 Z1353 91),Z2713,Z3936,(R u91 Z1353 91)⟩,⟨Z1721,(R (R Z3101 u122 122) u123 123),(R Z4031 u76 76),Z1721⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u52 Z1811 52),Z3247,(R Z4061 u90 90)⟩,⟨Z528,(R (R Z2141 u44 44) u58 58),Z3589,Z528⟩,⟨Z1022,Z2422,Z3863,Z1022⟩,⟨(R u32 Z1483 32),(R u120 Z2783 120),Z3962,(R u32 Z1483 32)⟩⟩,⟨⟨(R u70 Z271 70),Z1889,Z3327,Z4110⟩,⟨(R u6 Z641 6),(R (R Z2217 u105 105) u123 123),Z3670,(R u6 Z641 6)⟩,⟨(R u70 Z1103 70),(R u57 (R u50 Z2497 50) 57),Z3886,(R u70 Z1103 70)⟩,⟨(R u32 Z1544 32),(R u120 Z2837 120),(R Z3987 u93 93),(R u32 Z1544 32)⟩⟩,⟨⟨(R u71 Z308 71),(R u7 Z1965 7),Z3385,Z4134⟩,⟨(R u7 Z701 7),Z2304,Z3733,(R u7 Z701 7)⟩,⟨(R u32 Z1168 32),(R (R Z2645 u116 116) u123 123),Z3917,(R u32 Z1168 32)⟩,⟨(R u1 Z1653 1),(R u120 (R Z2907 u116 116) 120),Z4014,(R u1 Z1653 1)⟩⟩,⟨⟨(R u1 Z377 1),(R u48 Z2022 48),Z3441,(R u1 Z377 1)⟩,⟨Z856,(R u48 Z2383 48),Z3806,Z856⟩,⟨Z1375,Z2729,Z3942,Z1375⟩,⟨Z1754,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4037,Z1754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
