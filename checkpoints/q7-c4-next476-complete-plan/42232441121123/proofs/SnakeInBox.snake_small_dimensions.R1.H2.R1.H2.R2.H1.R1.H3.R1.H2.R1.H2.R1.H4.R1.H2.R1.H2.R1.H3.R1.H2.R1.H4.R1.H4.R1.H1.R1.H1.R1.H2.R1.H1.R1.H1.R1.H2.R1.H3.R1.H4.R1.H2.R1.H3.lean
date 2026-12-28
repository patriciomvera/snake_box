import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2475947 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (lf 15637717129) (lf 58829979607107) (lf 110621361574202983892762670)) (node (node (lf 1695879) (lf 16912539772) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 1745091) (lf 140203773386943)) (node (node (lf 18143619768341) (lf 139651399532616) (lf 18143619768341) (lf 18143619768341)) (lf 855787295844155546) (lf 139103053766869) (lf 3178789)) (node (lf 86441664369572614550798358) (lf 13356277955) (lf 1612345298024710182) (lf 3539285))) (node (node (node (lf 73733) (lf 10201636888) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 5436448837) (lf 7315529777)) (node (node (lf 1812111379) (lf 14630920282) (lf 1812111379) (lf 1812111379)) (lf 12617810068) (lf 14832803989) (lf 3318163)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 8523604047) (lf 3227955)) (node (lf 270367) (lf 918844288368394372) (lf 61030076801067) (lf 3490145))) (node (node (node (lf 1630343) (lf 15704563818) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 5436465227) (lf 141303956054201)) (node (node (lf 10182728842672787832836) (lf 119856968712216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101167352037526) (lf 122609976533143) (lf 3293453)) (node (lf 120409073868947) (lf 69823216705567) (lf 1004422578034032798) (lf 3473729)) (node (lf 11476983971) (lf 127008023060679) (lf 8389501035) (lf 3457387))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 14966972615) (lf 141304224522429)) (node (node (lf 47830836371475) (lf 109963645616186) (lf 47830836371475) (lf 47830836371475)) (lf 16711622809) (lf 52232909840411) (lf 3277079)) (node (lf 14832378013) (lf 4228358177) (lf 6913024035) (lf 3408201)) (node (lf 12282290339) (lf 128106595147973) (lf 138554371571884) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044936279761125512) (lf 120410416455883) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 10201735192) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 1761427) (lf 140203706269886)) (node (node (lf 10330428896601853558792) (lf 128657088397396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094124077) (lf 139103053717661) (lf 3326245)) (node (lf 14966595743) (lf 1630403) (lf 127558852591782) (lf 3473751))) (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 129204361715875) (lf 14027432139) (lf 202317387923504)) (node (node (lf 3422773267) (lf 15704662122) (lf 3422773267) (lf 3422773267)) (lf 31339772698647) (lf 52232641372183) (lf 3449251)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 52232909938719) (lf 3424567)) (node (lf 88521290514576) (lf 47833655337027) (lf 13355929156955920744490) (lf 3391845))) (node (node (node (lf 13490135177) (lf 16912523388) (lf 13490135177) (lf 13490135177)) (lf 11611234469) (lf 5302214727) (lf 140754200232120)) (node (node (lf 10537345173) (lf 138548666662936) (lf 10537345173) (lf 10537345173)) (lf 3825655833) (lf 136903762043081) (lf 3244303)) (node (lf 1286173) (lf 105015911309471) (lf 6376005665) (lf 3391811)) (node (lf 1315075282931302404) (lf 7896134315035445444742) (lf 7315742797) (lf 3375473))) (node (node (node (lf 918828892453732484) (lf 14228185172) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 1712209) (lf 140754468700348)) (node (node (lf 84023517438318590189256710) (lf 126456320278586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94902964506261946789871642) (lf 190221619118106) (lf 3424537)) (node (lf 8117414157133615939732) (lf 1441185969646010400) (lf 7315431461) (lf 3162443)) (node (lf 15503646887) (lf 128107668906181) (lf 7449960527) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 57349) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 129206509461699) (lf 1144045712696983758)) (node (node (lf 401425) (lf 12483436602) (lf 401425) (lf 401425)) (lf 3959840787) (lf 1744981) (lf 17249042680)) (node (node (lf 119307280507029) (lf 119861129461846) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860061) (lf 1826911) (lf 3309863)) (node (lf 12819095703) (lf 46734412128323) (lf 16712016103) (lf 3391835))) (node (node (node (lf 1105927) (lf 14228168788) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 14027432133) (lf 3080313)) (node (node (lf 1220755) (lf 16912621692) (lf 1220755) (lf 1220755)) (lf 34638307581975) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 138554169589866) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341883) (lf 69825364418591) (lf 3391803)) (node (lf 2885984291) (lf 56630687883331) (lf 130307900137643) (lf 3359079))) (node (node (node (lf 630801) (lf 1187847) (lf 630801) (lf 630801)) (lf 12685025453) (lf 7449731143) (lf 25502392428)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515703) (lf 119311307448473) (lf 3424531)) (node (lf 4093911069) (lf 140200551833775) (lf 193520355377184) (lf 3293509)) (node (lf 1417381) (lf 1646665) (lf 8389500973) (lf 3482023))) (node (node (node (lf 647199) (lf 14630838362) (lf 647199) (lf 647199)) (lf 12819243183) (lf 5436448841) (lf 210015244632158)) (node (node (lf 118209782161559) (lf 139650460008506) (lf 118209782161559) (lf 118209782161559)) (lf 11584825526706189451290) (lf 122610379350171) (lf 3162395)) (node (lf 4228128799) (lf 1597507) (lf 1603340847549022244) (lf 3293515)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 7449927727) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 1187845) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 1053955576194228418) (lf 1144045712428351662)) (node (node (lf 1450129) (lf 14228267092) (lf 1450129) (lf 1450129)) (lf 12684927125) (lf 186922681532436) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107373) (lf 6376087583) (lf 3244331)) (node (lf 1318945) (lf 5704851525) (lf 1925227) (lf 3375457))) (node (node (node (lf 581639) (lf 14630821978) (lf 581639) (lf 581639)) (lf 3020251173) (lf 15906480325) (lf 25233924152)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 14564384919) (lf 3178765)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 8523341871) (lf 140202699612319) (lf 3350935)) (node (lf 3422904355) (lf 118210990497987) (lf 129758144315562) (lf 3506535))) (node (node (node (lf 630829) (lf 10201653272) (lf 630829) (lf 630829)) (lf 15906349229) (lf 14966989007) (lf 208915598770236)) (node (node (lf 30238650343447) (lf 128655075131446) (lf 30238650343447) (lf 30238650343447)) (lf 16711622839) (lf 977398781112287384) (lf 3277077)) (node (lf 12684861595) (lf 1144019321196298398) (lf 811075) (lf 3227975)) (node (lf 56628540137507) (lf 12101424440460528091144) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 1433745) (lf 15704580202) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 114912791167120) (lf 1720444884026638398)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399583387) (lf 14967070923) (lf 3440925)) (node (lf 6375596059) (lf 5033746499) (lf 61029808136231) (lf 3391829)) (node (lf 15637880999) (lf 8560262142083443753096) (lf 61030076833871) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 828759099600830600) (lf 12175256455500821782594) (lf 140203773485287)) (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 401455) (lf 1745043) (lf 140754603065566)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 103366643761306) (lf 139103053766861) (lf 3195173)) (node (lf 10805829787) (lf 13624713411) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 172037) (lf 12214255621) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 7315529805) (lf 202317522370640)) (node (node (lf 3422724115) (lf 15435874321) (lf 3422724115) (lf 3422724115)) (lf 103366442385556) (lf 14295802005) (lf 3326211)) (node (node (lf 17044376608787) (lf 138553095848026) (lf 17044376608787) (lf 17044376608787)) (lf 16980091053) (lf 8523603999) (lf 3277107)) (node (lf 2214830105) (lf 954873085387358340) (lf 13355938164705535475786) (lf 3514795))) (node (node (node (lf 1122313) (lf 16643981317) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 5436465223) (lf 136904835801273)) (node (node (lf 10268876947) (lf 126454038577176) (lf 10268876947) (lf 10268876947)) (lf 855785096552431766) (lf 999917878962077846) (lf 3326221)) (node (lf 837756402579759250) (lf 69823216672815) (lf 1144036915530088606) (lf 3506497)) (node (lf 93469629776035) (lf 127007486173379) (lf 7315742797) (lf 3506539))) (node (node (node (lf 1417373) (lf 13422362631) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 16040714439) (lf 139104127525053)) (node (node (lf 47832446984211) (lf 116560715481146) (lf 47832446984211) (lf 47832446984211)) (lf 16711622809) (lf 190221820584010) (lf 3326231)) (node (lf 12684861589) (lf 4228325425) (lf 7181459523) (lf 3424585)) (node (lf 15503515811) (lf 128107668906183) (lf 1957999) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 1044936280432230536) (lf 129206509478091) (lf 140203773485231)) (node (node (lf 1187857) (lf 12214255633) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 1794243) (lf 141304359002361)) (node (node (lf 10330428900450345598984) (lf 136353669906516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4094124061) (lf 995415378645057692) (lf 3162407)) (node (lf 10671579287) (lf 1663171) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 1220741) (lf 13422362629) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 13758980293) (lf 811059)) (node (node (lf 10109040946669330530323) (lf 16643981329) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 34638307680295) (lf 188022797295686) (lf 3482023)) (node (node (lf 50031738740763) (lf 138553901154406) (lf 50031738740763) (lf 50031738740763)) (lf 4228341815) (lf 69825364451407) (lf 3506487)) (node (lf 88521156264080) (lf 47834058006599) (lf 13355938164155175485482) (lf 3424613))) (node (node (node (lf 7379382255801213173892) (lf 17046683653) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 6375989323) (lf 136904768684216)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 8120639543) (lf 119311441666201) (lf 3260687)) (node (lf 2214830107) (lf 140200551866551) (lf 23623090256) (lf 3490115)) (node (lf 11611185315) (lf 8486430125394151096454) (lf 1024109) (lf 3408241))) (node (node (node (lf 253969) (lf 14362001415) (lf 253969) (lf 253969)) (lf 7449468967) (lf 5436465225) (lf 139104060407996)) (node (node (lf 84023517546408279781031942) (lf 128655343566906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11584834534455804051498) (lf 1558297154224209946) (lf 3473689)) (node (lf 1302559) (lf 1441185969645944864) (lf 195720318304324) (lf 3195211)) (node (lf 100617059360931) (lf 128106595131529) (lf 7449960495) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (lf 58826892337187) (lf 129207314800843) (lf 1144045712696983726)) (node (node (lf 663569) (lf 13422362641) (lf 663569) (lf 663569)) (lf 11289668611578869858322) (lf 22817710148) (lf 3162371)) (node (node (lf 119307280507017) (lf 126458199326806) (lf 119307280507017) (lf 119307280507017)) (lf 8389107757) (lf 6376087639) (lf 3326247)) (node (lf 14966579351) (lf 5167947843) (lf 15638257865) (lf 3440987))) (node (node (node (lf 73735) (lf 14362001413) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 14832771277) (lf 25233924152)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 102815008792731) (lf 139653681234026) (lf 102815008792731) (lf 102815008792731)) (lf 4228309039) (lf 122610245099727) (lf 3440955)) (node (lf 3422855203) (lf 56630687948871) (lf 130857723322570) (lf 3408231))) (node (node (node (lf 237573) (lf 1105937) (lf 237573) (lf 237573)) (lf 15906250925) (lf 7449862223) (lf 208915598770236)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 136903762026649) (lf 3522835)) (node (lf 4093878293) (lf 140200551833759) (lf 23622975520) (lf 3342661)) (node (lf 1368103) (lf 44535120453701) (lf 8389501005) (lf 3506545))) (node (node (node (lf 647215) (lf 15435874311) (lf 647215) (lf 647215)) (lf 16040468655) (lf 663629) (lf 210015244632126)) (node (node (lf 100615985488019) (lf 116561655005256) (lf 100615985488019) (lf 100615985488019)) (lf 11584834533905444192282) (lf 14832853195) (lf 3195163)) (node (lf 6375612447) (lf 4765294659) (lf 195720318058532) (lf 3342667)) (node (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 8523735119) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 1679437) (lf 7449976913)) (node (node (lf 1712273) (lf 14362001425) (lf 1712273) (lf 1712273)) (lf 12617973924) (lf 186922681532436) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 139652339056726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107357) (lf 6376054863) (lf 3260715)) (node (lf 2214846493) (lf 5704884293) (lf 59930565173323) (lf 3408225))) (node (node (node (lf 1122439) (lf 15435874309) (lf 1122439) (lf 1122439)) (lf 4094009387) (lf 15906611405) (lf 25233924152)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579116744491030) (lf 14967038151) (lf 3195149)) (node (lf 102815008776339) (lf 8523341855) (lf 140202699579599) (lf 3375425)) (node (lf 6644129827) (lf 127007083520195) (lf 130857655943338) (lf 3359083))) (node (node (node (lf 9887797121271134814212) (lf 12214255623) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 13893198023) (lf 208915598770236)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 1117012018962530456) (lf 3162391)) (node (lf 14832345243) (lf 1144019321196232862) (lf 811043) (lf 3293511)) (node (lf 56628540203047) (lf 1477220814650114056) (lf 138554371817676) (lf 3473779))) (node (node (node (lf 1695889) (lf 16643981319) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 114912656949392) (lf 141304358887647)) (node (node (lf 7896026202252887867526) (lf 128656283091016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015911211163) (lf 14967070875) (lf 3490077)) (node (lf 4228112407) (lf 6644359235) (lf 1612349146651181126) (lf 3424597)) (node (lf 15637733513) (lf 1663051) (lf 61030076833839) (lf 3441021))))) (node (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (lf 1044936280432230564) (lf 12175328513094859710530) (lf 131407411994831)) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 401453) (lf 1794263) (lf 140754603065534)) (node (node (lf 31337759301653) (lf 119860995244116) (lf 31337759301653) (lf 31337759301653)) (lf 104466155389082) (lf 139103053766813) (lf 3227941)) (node (lf 10805829783) (lf 1614019) (lf 130857454854342) (lf 3408215))) (node (node (node (lf 303109) (lf 12214902838) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 7315497029) (lf 202317522370608)) (node (node (lf 1812127763) (lf 15436226662) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 990910679573102740) (lf 3350935)) (node (node (lf 50029859676187) (lf 139652607492186) (lf 50029859676187) (lf 50029859676187)) (lf 16980091037) (lf 52232909938767) (lf 3359031)) (node (lf 270365) (lf 954875284410613892) (lf 13355938164705535475754) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 16644087928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234853) (lf 6376005711) (lf 140754200363224)) (node (node (lf 10537312403) (lf 128653061865496) (lf 10537312403) (lf 10537312403)) (lf 104465886920854) (lf 136903762043093) (lf 3162383)) (node (lf 981871590655615122) (lf 69823216672799) (lf 1144036915530023070) (lf 3522881)) (node (lf 1351717) (lf 127008023044291) (lf 7315742765) (lf 3285391))) (node (node (node (lf 1679517) (lf 13422878792) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 16040845519) (lf 140754468831452)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 1558297154224209946) (lf 3375385)) (node (lf 14832345237) (lf 4094107681) (lf 7315677253) (lf 3457353)) (node (lf 12282355879) (lf 119310502125705) (lf 7449960551) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 1044936280432214152) (lf 129206375243971) (lf 140203773452495)) (node (node (lf 139273) (lf 12215001142) (lf 139273) (lf 139273)) (lf 3691405331) (lf 1794195) (lf 17249059068)) (node (node (lf 10330428900450345582600) (lf 138552693194836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8389107771) (lf 1135028616763637916) (lf 3211559)) (node (lf 12819095707) (lf 1613893) (lf 130857387475110) (lf 3539287))) (node (node (node (lf 1351813) (lf 13422862408) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 14832738507) (lf 24831082546)) (node (node (lf 10134659219) (lf 16644186232) (lf 10134659219) (lf 10134659219)) (lf 34638307680279) (lf 188022797295638) (lf 3514795)) (node (node (lf 50031738707987) (lf 139653412798566) (lf 50031738707987) (lf 50031738707987)) (lf 4228341807) (lf 69825364451359) (lf 3522871)) (node (lf 1335331) (lf 56630151028807) (lf 131407546245323) (lf 3457381))) (node (node (node (lf 237585) (lf 17046741118) (lf 237585) (lf 237585)) (lf 15906218155) (lf 7449731147) (lf 1153058409375531192)) (node (node (lf 14295441557) (lf 102266795671606) (lf 14295441557) (lf 14295441557)) (lf 66524279136281) (lf 136903762043033) (lf 3293455)) (node (lf 1946378261) (lf 140200551866543) (lf 23623090208) (lf 3178821)) (node (lf 1351843) (lf 8486466154191170060422) (lf 893005) (lf 3441009))) (node (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (lf 7449600047) (lf 663631) (lf 2089087)) (node (node (lf 100615582834835) (lf 136351925076026) (lf 100615582834835) (lf 100615582834835)) (lf 11584834534455804051482) (lf 14967087323) (lf 3490073)) (node (lf 2214846491) (lf 1441185969377509408) (lf 195720318304292) (lf 3244363)) (node (lf 127005338427555) (lf 128107132035209) (lf 8523735143) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 1089543) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 129207314768067) (lf 1076488969238724782)) (node (node (lf 1187977) (lf 13422960712) (lf 1187977) (lf 1187977)) (lf 12685090981) (lf 22817710100) (lf 3187075)) (node (node (lf 119307280490633) (lf 128657222615126) (lf 119307280490633) (lf 119307280490633)) (lf 8389107741) (lf 6376087631) (lf 3162411)) (node (lf 14966841503) (lf 5704818755) (lf 16712016073) (lf 3490139))) (node (node (node (lf 188423) (lf 14362386518) (lf 188423) (lf 188423)) (lf 1417261) (lf 15906513101) (lf 25233924152)) (node (node (lf 1237139) (lf 17046839422) (lf 1237139) (lf 1237139)) (lf 11437260579666835947542) (lf 14967054551) (lf 3211529)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 4228309023) (lf 140202699612375) (lf 3522875)) (node (lf 2886000675) (lf 98530627489893313900199942) (lf 130857723322538) (lf 3424615))) (node (node (node (lf 368645) (lf 1187975) (lf 368645) (lf 368645)) (lf 12684992677) (lf 14027448523) (lf 25502392380)) (node (node (lf 30238247673875) (lf 119858981978166) (lf 30238247673875) (lf 30238247673875)) (lf 16711622839) (lf 136903761928345) (lf 3178773)) (node (lf 10478020867438799962132) (lf 860289795624386718) (lf 843875) (lf 3162439)) (node (lf 30239724199971) (lf 40136939708425) (lf 8389500973) (lf 3359091))) (node (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 663625) (lf 210015244501054)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559979) (lf 14832853147) (lf 3244315)) (node (lf 2080595991) (lf 5033730115) (lf 1892455) (lf 3440973)) (node (lf 11208532105) (lf 8560262138234951729288) (lf 8523735087) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 5167996997) (lf 7449976881)) (node (node (lf 1204243) (lf 14362484822) (lf 1204243) (lf 1204243)) (lf 12617973908) (lf 14832836821) (lf 3260675)) (node (node (lf 7969822190145161576584) (lf 126458467762266) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091067) (lf 8523604055) (lf 3309867)) (node (lf 2214846489) (lf 97926090784102505085681668) (lf 59930565173291) (lf 3440993))) (node (node (node (lf 1237127) (lf 15436128358) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 8707854109071898132676) (lf 141303956185305)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 104465954168998) (lf 14967038103) (lf 3244301)) (node (lf 120407194820755) (lf 69823216705591) (lf 140202699579551) (lf 3408193)) (node (lf 11208532131) (lf 118211393167559) (lf 1941613) (lf 3391851))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 14966972619) (lf 141304224653533)) (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 1515673) (lf 1117012018962432152) (lf 3211543)) (node (lf 10805813397) (lf 1144019320927797406) (lf 7181492323) (lf 3342663)) (node (lf 10846928735012479320070) (lf 1477224663142154248) (lf 138554371817644) (lf 3506547))) (node (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 1761493) (lf 141304358887615)) (node (node (lf 7896026205551422750854) (lf 136352864600136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104466222637226) (lf 14698504347) (lf 3490079)) (node (lf 6375596055) (lf 6644392003) (lf 1612349146651181094) (lf 3473749)) (node (lf 12416491657) (lf 58829979623499) (lf 69826438291535) (lf 3473789))))) (node (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (lf 1044931881714614408) (lf 12175328519692063703115) (lf 131407411994799)) (node (node (lf 1695919) (lf 10200743953) (lf 1695919) (lf 1695919)) (lf 97318457409680) (lf 1761475) (lf 140754602934462)) (node (node (lf 10330428900450345598996) (lf 126458065109076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1548349) (lf 139103053717709) (lf 3309861)) (node (lf 12819112095) (lf 13624729795) (lf 130857454854310) (lf 3424599))) (node (node (node (lf 565253) (lf 12482723845) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 12249124497688531386436) (lf 202317522141232)) (node (node (lf 3422740499) (lf 15704342545) (lf 3422740499) (lf 3422740499)) (lf 31339772796967) (lf 1761367) (lf 3416479)) (node (node (lf 32437539397651) (lf 128658296356966) (lf 32437539397651) (lf 32437539397651)) (lf 1135011022429847708) (lf 69825364451415) (lf 3408183)) (node (lf 270361) (lf 1630279) (lf 13355938164705535279146) (lf 3375461))) (node (node (node (lf 9740205138888510980100) (lf 16912449541) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315365933) (lf 7449747535) (lf 140754200363192)) (node (node (lf 14295408787) (lf 136349643374616) (lf 14295408787) (lf 14295408787)) (lf 1515577) (lf 119311441764505) (lf 3211535)) (node (lf 981886983952621714) (lf 105015911309487) (lf 1144036915261587614) (lf 3547567)) (node (lf 3020202019) (lf 127008023109831) (lf 8389501035) (lf 3342703))) (node (node (node (lf 1679533) (lf 14227767303) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 8781650092566125297862) (lf 140754468831420)) (node (node (lf 84022336846697872777953286) (lf 119859250413626) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 32439015923739) (lf 190221820583962) (lf 3408153)) (node (lf 14832607389) (lf 1441185969646010416) (lf 6644342821) (lf 3490121)) (node (lf 15503581351) (lf 128106595147913) (lf 8523735147) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 129207314784459) (lf 140203773452463)) (node (node (lf 270353) (lf 12482723857) (lf 270353) (lf 270353)) (lf 3959840803) (lf 981902380739608722) (lf 17249059064)) (node (node (lf 84122774184073) (lf 139652204838996) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860077) (lf 1135028616360984732) (lf 3227943)) (node (lf 14966579355) (lf 4899512387) (lf 136904835915977) (lf 3359067))) (node (node (node (lf 1613957) (lf 14227767301) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 15906480331) (lf 2039929)) (node (node (lf 10403094675) (lf 16912449553) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 188022327394326) (lf 3547567)) (node (node (lf 10404224882845128286226) (lf 136355146301546) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341791) (lf 69825364418639) (lf 3359035)) (node (lf 2617548835) (lf 56630687899719) (lf 131407546245291) (lf 3506533))) (node (node (node (lf 368657) (lf 139271) (lf 368657) (lf 368657)) (lf 11879686309) (lf 6375989319) (lf 2072701)) (node (node (lf 14295474325) (lf 109963377180726) (lf 14295474325) (lf 14295474325)) (lf 8120639513) (lf 136903762026697) (lf 3326223)) (node (lf 2214830101) (lf 140200551866527) (lf 193520355377184) (lf 3195205)) (node (lf 11611185315) (lf 8486466157489704943750) (lf 892973) (lf 3457393))) (node (node (node (lf 647185) (lf 14630469639) (lf 647185) (lf 647185)) (lf 91277957943850287122169894) (lf 5436448841) (lf 69826438225983)) (node (node (lf 100615985504407) (lf 138550948364346) (lf 100615985504407) (lf 100615985504407)) (lf 11584834534455803985946) (lf 122610379350219) (lf 3522841)) (node (lf 2214846487) (lf 1441184869865881632) (lf 195719646969892) (lf 3260747)) (node (lf 127005875298467) (lf 8560262142083443769540) (lf 7449927759) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 139269) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 981897982156300482) (lf 1144045712696787118)) (node (node (lf 1319057) (lf 14227767313) (lf 1319057) (lf 1319057)) (lf 12685090965) (lf 186922681532436) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11658900734477227884572) (lf 8523604059) (lf 3195179)) (node (lf 8191210140627843104918) (lf 5167980613) (lf 136355080093896) (lf 3318163))) (node (node (node (lf 319495) (lf 14630469637) (lf 319495) (lf 319495)) (lf 3288703019) (lf 14832738501) (lf 25233924152)) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (lf 11437233557518980268054) (lf 14564384967) (lf 3227913)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 8523341879) (lf 140202699612367) (lf 3277117)) (node (lf 3422871587) (lf 98531217785703672605851654) (lf 1071986469458493610) (lf 3457383))) (node (node (node (lf 368669) (lf 10200743943) (lf 368669) (lf 368669)) (lf 15906218149) (lf 14027448519) (lf 208915598770236)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 12416639129) (lf 1117012018962530504) (lf 3195157)) (node (lf 10537361557) (lf 1144019321196298414) (lf 876643) (lf 3211591)) (node (lf 56628003266595) (lf 1477224663142154308) (lf 139104127639757) (lf 3391859))) (node (node (node (lf 1302673) (lf 15704342535) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 114912791199888) (lf 1720444884026638398)) (node (node (lf 118209782210711) (lf 119860189937736) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559963) (lf 121510733373595) (lf 3277083)) (node (lf 4228112411) (lf 6644342851) (lf 61029808365607) (lf 3375445)) (node (lf 15637733541) (lf 8560262142083443769480) (lf 69826438324327) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 10200743941) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 7315497035) (lf 7449747505)) (node (node (lf 1543675923) (lf 14630469649) (lf 1543675923) (lf 1543675923)) (lf 12349374612) (lf 14564368533) (lf 3293443)) (node (node (lf 7969822190145161560200) (lf 128657491050586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021037) (lf 6376054815) (lf 3457327)) (node (lf 2214846489) (lf 117111747322053) (lf 61030076801099) (lf 3473761))) (node (node (node (lf 1368199) (lf 15704342533) (lf 1368199) (lf 1368199)) (lf 4094042157) (lf 1695823) (lf 141303956185273)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 104465954168982) (lf 14430036119) (lf 3260685)) (node (lf 120409073901723) (lf 69823216705583) (lf 1144036915530088654) (lf 3440961)) (node (lf 11476967587) (lf 127007486189767) (lf 893035) (lf 3441003))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 16040714443) (lf 141304224653501)) (node (node (lf 30238650327059) (lf 139650191573046) (lf 30238650327059) (lf 30238650327059)) (lf 2039993) (lf 1794139) (lf 3227927)) (node (lf 12684894365) (lf 4228358193) (lf 6913024067) (lf 3375433)) (node (lf 10847144907794593103878) (lf 1477224663142137864) (lf 130307833036972) (lf 3539315))) (node (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 1794261) (lf 141304358756543)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 999920078253801626) (lf 3522847)) (node (lf 6375858207) (lf 11880144576919061954627) (lf 13208364209366475784230) (lf 3490133)) (node (lf 15637880997) (lf 58829979639883) (lf 69826438291503) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa7a49dc2c70535 0xb2c31c493d819a 0x24fe0e6829e8c73 0x120424180cd003a) (w 0x250e0f185889283 0x251624384890039 0x1f8a4a3c3830b65 0x18b431987d5100a)) (q (w 0x252e35487fa9293 0x1b1c03a494d8ca2 0x1a5c3f986c6929f 0x76c4a8c00900ea) (w 0xcf4339495383b2 0x17642eb806892ab 0x25663d8857a92af 0x256e35887e30c61))) (q (q (w 0x7142b6495d8f06 0x2586402872492bf 0x258e31b82b30fc6 0x16c34987f10d71) (w 0x1a4c00449658012 0x25a62f2857c92cf 0x25ae02d86990d75 0x10bc034496d8d8e)) (q (w 0x25be2da85bb04b2 0x1a24b8c32112ad 0x122c00e49738a06 0x1ac44ac4975891a) (w 0x25de358877692b3 0x25e635387790929 0xad24bdc9770f05 0x1aac3d6497d81ba)))) (q (q (q (w 0x12524c0c56b12ff 0x1f443db49838172 0x3940718952930b 0x1ea43fc87e4930f) (w 0x262e21786649313 0xb1415e82db01f1 0x263e1138304931b 0x2224c8c1d30385)) (q (w 0x20143dd499384fe 0x168a4cac7f50f77 0x16224cbc5570b8e 0x16924ccc1e30b22) (w 0x16ea4cdc5570b7e 0x118c044499d845a 0x118c4c9499f8c1e 0x1da43f8874c9327))) (q (q (w 0x268e12e821a9343 0x1a6434b85590011 0x262e216898a934b 0x15ba4d3c5550ad9) (w 0x20143d849a98732 0x1bdc3e2871a9357 0x26b62c785888e37 0x12aa4d7c2d50581)) (q (w 0x26ce29289b18766 0x26d641583af07b5 0x20223acc7e10eb1 0x26e63c389b78fd2) (w 0xecc25584530af5 0x1d9e35687669377 0x1f8c31d49bd87b6 0x1cba4e0c6b1137f))))) (q (q (q (q (w 0x1f8438749c38d62 0x27162aa856e8e1f 0x18dc3f286a70f52 0x15ea4e3c027004a) (w 0x1fa43e649c9875a 0x26ac3f149cb8fce 0x200a4e7c57b139b 0x274e3f189d1900a)) (q (w 0x27562f6863b0ce6 0x1d7a4ebc2df0c95 0x17b41ef867313a2 0x1fe43bc49d988ea) (w 0x1df24eec76113b7 0x125c4efc7ad0fa2 0x1f563ea862c93c3 0x1ab43bf49e38d62))) (q (q (w 0x279e16882c093cb 0x18d24f4c9d30c69 0x27ae3bc86a70fca 0x1eca4f6c5170ce9) (w 0x27be3d4857d0d4e 0x27c60138023092d 0x192a4f9c4c50c91 0x1fdc32a49f5898a)) (q (w 0x1fe43fb49f78d4e 0x19524fdc7e513f3 0xb5415f49fd861a 0xebc0f4883a93ff) (w 0x1f243124a0187b6 0xbfa501c8030d62 0x200c33a4a05863a 0x11443384a078d62)))) (q (q (q (w 0x274c33a4a098956 0x172c4d34a0b8c6a 0x283e3f986f2941b 0x284603a81310d8e) (w 0xc1c18682ff104d 0x125c23e882e9427 0x1a9c3bc80270046 0x114c3394a158dce)) (q (w 0x28540864a178cea 0xb240d380230042 0x16544eb4a159046 0x1bc63f886f09433) (w 0x1cea50dc6a90fcd 0x20ca50ec725100a 0x1e8c3764a15942a 0x18d408687ed143f))) (q (q (w 0x288e3fc87a89443 0x9c010847507bd 0x27a64f48670944b 0x289e35687ed0c69) (w 0x111c3384a298dda 0x28b616a86489457 0x200a517c5170a99 0x19d424d897792ee)) (q (w 0x8c23e882f0a2e 0x1ab43ff4a31804e 0x126c3bfc77f0caa 0x211c23e830d105e) (w 0x8c518884b0d16 0x1aa43ce4a31804e 0x28d63bd85531467 0x20bc415849b08ea)))))) (q (q (q (q (q (w 0x8c51684c50992 0x9ec0444a37804e 0x69c5188a369473 0x1bcc098812f1066) (w 0xa9407586dd0d32 0x5d40008811142a 0x1e62075c84300a6 0x28de3388a3193a2)) (q (w 0x3ac51dc32913fd 0x3ae50a80d31086 0x288250ac1e913cd 0x200a510c0230042) (w 0x28fe3398a3d92b6 0x1612510c2cf1441 0x69c5104a418782 0x1a0a075c0eb1487))) (q (q (w 0x291e29d8a458c1a 0x14bc29382631421 0x440886750ce6 0x209a508c053102e) (w 0x211c509830d0696 0xdb4508884b0d16 0x19d2508c12106d2 0xd2c17f4a138a3a)) (q (w 0x1654500882a9493 0x844d782d50c8e 0x7a42c34a01804e 0x1d945088a009497) (w 0x1aa435588030e7e 0x1b9437486eb0d62 0x28460118021021a 0x15f2526c3af0955)))) (q (q (q (w 0x1532527c5550bda 0x200c35887990a3a 0x294e4f8882e94a3 0x26d2528ca511425) (w 0x15542c049b5899e 0x20ec41583af14ab 0x295e0e981e90b2a 0x17b452cc5550af5)) (q (w 0x69c52880ea94b7 0x2976289854c94a3 0x1b1c34c86f30262 0x1e641b5828300ea) (w 0x205c00088110e76 0x252c3bd400180a6 0x1bce3bf89f080a7 0x12ac4ba8513106d))) (q (q (w 0x20bc267882b075e 0x1ec452b89d70de6 0xc3400086b10f06 0x20ec0448827087e) (w 0x7840f283530696 0x211c4d789ff03d2 0x2064409801f0d16 0xebc4de87b88003)) (q (w 0x1654415877f94ae 0x26bc0f486471076 0x204616380270042 0x2844528884b0002) (w 0x208c0d3817501a6 0x34c51d80eb01ba 0x607580dd1046 0x3ae01380251389))))) (q (q (q (q (w 0x18c43f286a70f52 0x288442148179076 0x26a2000c1a70002 0x7bc4a249bd93c2) (w 0x27443d349c59076 0x28462fe867093c3 0x20ca510c75f07b5 0x1de424d4a3b88fa)) (q (w 0x69c08686e70d4e 0x294601380230042 0x154252bc2d50c95 0x29444174a5f8a22) (w 0x172c3284a3b9476 0x1aa4530c7fb14a3 0x1d845124a638ef6 0x26bc0f0894494cb))) (q (q (w 0x204c00f82c91046 0x9c01089d894cf 0x1de43fc879a93b3 0x28d651a849a94d3) (w 0x28ea535c0eb1075 0x28ee41980d314ce 0xd2c423830d104d 0xda4509884b0d16)) (q (w 0x1ac440189ff0652 0x1ba4354873f0dca 0x69c0108023021a 0x1eb40754a679046) (w 0x29be28984e694db 0x1bac35587651401 0x69c0118021021a 0x37441180d314ce)))) (q (q (q (w 0x20143af410d9476 0x1dfc41d46eb8f62 0x8450c85911056 0xb1c32589af004e) (w 0x27c44da882e8eff 0x200c358875f0eee 0x841a5884b1426 0x28824dac329004e)) (q (w 0x1602500c0270042 0x1cbc3d882ed0c56 0x20ac1d78a010d62 0xc34379882f099e) (w 0x1bce19489b5104e 0x1ac4267877714a5 0x284c4ec88031056 0x1bcc423868b1096))) (q (q (w 0x74c0f4883b0652 0x1bce3bf89ff135e 0x2042397c4750aa1 0x4069810d0de6) (w 0x651d80dd1046 0x4361b6861f0aa1 0x1a9603a86a50d9d 0x210a367c4451455)) (q (w 0x205a000c0011486 0x172c32946f383d2 0x20461d7857a8eff 0x1bcc4f348178aba) (w 0x19cc355880a8de7 0x20ec07585ed0f5a 0x27bc07549b58b22 0x20ec15885550bda))))))) (q (q (q (q (q (q (w 0x2712158c591136a 0xca42ca882b13b2 0xac441189ff135e 0x192c0698813003e) (w 0x440f82e1099a 0x298c4f842b19066 0x1a2c23e8847105e 0x133432482b11096)) (q (w 0x20cc000881f05c2 0xf64254854a8563 0x1de435387610f36 0x20bc41589f108ea) (w 0x8432584d309aa 0x440f82e1004e 0x3ac5118a6487b3 0x164450c883b1056))) (q (q (w 0xac615883d90c7a 0x27c43bc86a714c9 0x134c26a882f1056 0x207c17082b10c92) (w 0x28cc2a542b18002 0x1e0a1ecc4750ef6 0x1aac53644a9900a 0x1e1a3b0c9f10efa)) (q (w 0x26e425549b58fd2 0x276619b8674938b 0x2762158c2b11085 0x27443fa49ef8a3a) (w 0x12aa510c6511403 0xb02515c6b10f06 0x1eb42b74a3b83a6 0x191a521c77d0d56)))) (q (q (q (w 0xb843244a5385c2 0x299e0e9858694cb 0x207a536c3370ce5 0x20ba538c00105ba) (w 0x1a9c3bc89f11282 0x204c00f86350fca 0x29c41588001103e 0x29c64ed87e49283)) (q (w 0x1632539c33d1425 0x7bc1604a75874e 0x29e60e9858c94ef 0x19d23b2c7d10ec9) (w 0x1f943184a7b947a 0x125c3bc8a7d8d4e 0xb2c379882294ff 0x1bce158894101a6))) (q (q (w 0x18c24a0c1e10581 0xefc2c24a819312 0x25ce28289729507 0x2a1648d84c5121d) (w 0x105a543c4370749 0x7a4105498b9316 0xe0c21583a49513 0x1da63f887689517)) (q (w 0x259233bc3310ced 0x4a4096840107fa 0x85410c84e709c6 0x262c2798664951b) (w 0x277c249498b8716 0x2a461cc856b151f 0x1fda549c3f31129 0x25343d54a9594fa))))) (q (q (q (q (w 0xe6454cc56b152f 0x2a764f284949537 0x2a743f64a9f8ffe 0x2a862e38650953b) (w 0x86a4b3c69512cd 0xe642b54aa384ce 0x82c0f4888c954b 0x2aa64a687e6954f)) (q (w 0x1612555c6b900b5 0x16fc5524aad8b26 0x2ac64c3888c955f 0x2ace2f181d30af9) (w 0x7ce0f9801b079d 0x254a55ac2df0419 0x206404580d501b2 0x11f444e4ab790a2))) (q (q (w 0xa3406c89509573 0x22c15982b90366 0x223255dc8511032 0x256c3d84abd85a2) (w 0x1a5438081c892b7 0x2b0623f8898957f 0x100a561c5f714d9 0x16ae2d585a5083e)) (q (w 0x8341f982d903e5 0x21542648595040e 0x26404a807b00f2 0x25643e441f38136) (w 0x25661d784750c46 0xe6444c84c5113a 0xe342ba81f3112a 0xe7405d810883e7)))) (q (q (q (w 0x1ad43a88009008e 0x1a643508ab70d26 0x1c1c444888d0d2a 0xb7416887010e06) (w 0x8f410182c70392 0xdcc21083d30886 0x188c31281d3035e 0x1f34376857d0af6)) (q (w 0x1ac435486ad0f62 0x18c43f187e70fda 0x22c2b581f3115a 0x214440c8099012a) (w 0x150234cc7a9038a 0x179434c46a18a02 0x1a6645485570b7e 0x1bb6121823d06dd))) (q (q (w 0xdd42d18aa30b51 0x1a4c38a80091547 0xa340e487010d2a 0x12ba349c1b30512) (w 0x164c1f98ab7874e 0x26c04a80ff09ba 0x25d2562c89d0c5e 0x215440e820303c6)) (q (w 0x228416e8099012a 0x2b1444484ad0a26 0x8f41b34ac5913a 0x33426b4ac78486) (w 0x25410681170b26 0x1d2564c099012e 0x2b2e0d2896d92da 0x178c30f8a5f0d11)))))) (q (q (q (q (q (w 0x18bc16e8ac894bf 0x2b1406e888901a6 0x18c43f186b10f06 0x229444e81c5071a) (w 0x77c55f870a958b 0x18a4311823d04c6 0x81c2c9889508ea 0x26404a81d3035e)) (q (w 0x22940e288511032 0x69c1b74abf8ad2 0xb74121823d1112 0x206416382b70d26) (w 0x1a4c15b4ac990a2 0x131c11e8889059a 0x2a9423a88990c52 0x2b241068593112a))) (q (q (w 0x206404c8095157e 0x1ea40e2855710a2 0x1c942b488a50f7a 0x1f3439f87e30d62) (w 0x1a4e31887e70d52 0x207410181e31289 0x71404c809510aa 0x16c0d18a5e928b)) (q (w 0x1d436286950d72 0x22d455d80d90652 0x17a42f385eb1112 0x11d444c8623098e) (w 0x22c5528397071e 0x15a42ab88511032 0x1e743f186b10e4a 0x18c43f386a90f9a)))) (q (q (q (w 0xf041f94695847a 0x1ae604d80950b26 0x1c3434bc7f30d2d 0x6bc0ef80d50012) (w 0x131c34a85eb1112 0x11d444c86290c46 0x1ae444a8aa5071e 0x2b143498945058e)) (q (w 0x18c43f386a90f9a 0x1ea42ab88511032 0x15a62b4838d114a 0x80a349c3290589) (w 0x15a444681e905a2 0x7144548099012a 0x15aa2b4c699114a 0x1ae62ab86958b7e))) (q (q (w 0x1ae24a2c5e30b09 0x15a62b488a90f52 0x131444a83991131 0x164455a4a5f8992) (w 0x1a644528569115a 0x15a60e28099012a 0xa6a34cc6651161 0xa243164ab5860e)) (q (w 0x2afe2e386529577 0x1b92562c0b9053d 0x15aa564c725100a 0x17262ab85c90736) (w 0xad23eac2890fa9 0xf6a566c0dd0656 0x15aa1d4c38f0752 0x17dc2be4acf872e))))) (q (q (q (q (w 0x2540f4820295a3 0x29f42b44ad38132 0x2b5623a862894fb 0xa6a56bc4750c45) (w 0x252c3d54ad985aa 0x16444b488a49297 0x254101820d03a6 0xa2415a4adb8132)) (q (w 0x252e4a58abe95bb 0x22b256fc3a70b11 0x1a52570ca7d05be 0x125c3be86ab0f5a) (w 0x155c0e28ada95c7 0x14e029865895b7 0x29f44568ae115b5 0x22a42b486a70f66))) (q (q (w 0x14e02984948ad3 0x179c56dc51d0ce1 0x2b962fb857a95c3 0x200c35887a70ad9) (w 0x1abe357874495cf 0xda23a2c2cf0c6d 0x2bae1988ae9834e 0x27b2576c4951131)) (q (w 0x155c2b64aef8662 0x2bce0d3872e95e3 0x2bd62f38ae70ce1 0x15b257bc1ef0b19) (w 0xb345534af99502 0x2a9e04c8095058e 0x15a44588a970ad9 0x191a54bc8a90aae)))) (q (q (q (w 0x2a7c3284afb85be 0x2bf6183866a953f 0x1a0a54eca9d0c61 0x2c062888aff8bc6) (w 0x2bd62ab85bf15e9 0x50a581c3a707e5 0x179c3384b05891a 0x25416c8a88960f)) (q (w 0x178c2bd4b098132 0x22c42e38a969617 0x18542768682952f 0x142c1cc88950b1e) (w 0x18402e84910926 0x1df431e807b00f2 0x152a586c7ad0d56 0x2c4623a8b0f8a26))) (q (q (w 0x133c28088951142 0x1a9c3cd8b0d1132 0x1842ef86650f52 0x124a586c63d00be) (w 0x16fc2b64b138732 0x22a42ab8b0d162b 0x2a5c4544b0d8ad2 0x147457a4a97961a)) (q (w 0x22a454b88b515eb 0x15a457a4a978ad2 0xd5257ac8b51152 0x1e403b831d145a) (w 0x1ec4c585b2961b 0x12b4513878a9317 0x215405a80f8944f 0xfdc44a4b1780ee)))))))) (q (q (q (q (q (q (q (w 0x2c6e06e84ac9633 0x1dc02e80b70289 0x2c7e05c829c963b 0x1f8a590c9eb0929) (w 0x13b42854b238952 0x47a276c06100ba 0x215407c80fd05a6 0x2c9604b809500ee)) (q (w 0x1e6c593c1a70a99 0x1ac43cc854c9653 0x69c2568b2b8f06 0xc1c32a4b2d81ba) (w 0x28ce51987e6965f 0x69c31a8b318a9a 0x2c8259ac2cf1667 0x2ce61638b378172))) (q (q (w 0xb1c167811d1111 0x124a59dc097012a 0xe644bdc4ab12f6 0xc1c58f4b3d875e) (w 0x1e143fc87d6963f 0x1e2c3d1872a967f 0x2b5435687d29683 0x15540ec857c8d5b)) (q (w 0x20344f284928fa7 0x2d163f487b49687 0x1fa43944b479012 0x2d2623a854a8e53) (w 0x2d2e1708b271111 0xfda5a6c4c90c95 0x2541e0858f0992 0x28cc3184b4f8136)))) (q (q (q (w 0xfda5a8cb491467 0x26c04a8b538b2a 0x1a9c3bc8b1296ab 0x1aa4404867096af) (w 0x17b433846a98f6a 0x2d6617f88908f6b 0x29925adca3d0ce1 0x12142854b5d899a)) (q (w 0x2d861c683f096bf 0x15325b1c47d09d9 0x33408f4b6586c2 0x1ab635687a096cf) (w 0x1f3c355879f0a95 0x2da606681188d57 0x2dae2f2855d0af5 0x3c45b6c2db0239))) (q (q (w 0x1e6a5b7c097012a 0x153432a8b7193f2 0x2dd606989fe96e7 0x17b45ad4b778652) (w 0x2dee500865496f3 0x1954183830d16b1 0x1ac43fa8a5096fb 0x20143e446b19006)) (q (w 0x188c5c0c80316ff 0x2e16315857c9707 0x2aa25c3c9ab0fe9 0x2e263198aa98b96) (w 0x2d8c03d80770a8d 0x1ec03b86a09717 0x1942350cb6309da 0x1e625c6c6a70fee))))) (q (q (q (q (w 0x1fdc5be4b8f8952 0x29444584b7d8d4e 0x2c925c9c6a11723 0x223444480ed019a) (w 0x2c9616582cf1676 0x2e56030805d0a19 0x225444484d11649 0x14445a88b350c6a)) (q (w 0x1a9c3f28b6309da 0x12b2592cb930fee 0x133c5324b5181a6 0x11d40d388951112) (w 0x1a9c3cd854b0a9a 0x22b427685110fee 0x1a844588a51164a 0x133c1708b668d4f))) (q (q (w 0x11d40d388951112 0x25c04a854b0a9a 0xb842698b668fef 0x1e6a5b3c097012a) (w 0x13c445887f716fa 0x1dc353867f0a82 0x2e2c5b1851100f6 0x13b459288ad0d42)) (q (w 0x13c64fd865a89db 0x2252350c9950b49 0x11fc28746a787e2 0x174286806100ba) (w 0x1e8c3d0450d80c2 0x2c96518854c8fef 0x2c9a5b1c2cd0c75 0x144c5934b7d8f3a)))) (q (q (q (w 0x2e4e0d385529717 0x1edc2bd4b9788ea 0x2e6625587890fa2 0x12742854b9b875e) (w 0x18c224ec05d00c2 0x2aa431849cf939e 0x1b263648074973b 0x2e7e15a89870565)) (q (w 0x22a42df8a7d15e1 0x18c45ab87e494fb 0x5c00d848e96af 0xebc4e286709743) (w 0x16fc5784ba38bda 0x2e9630188a90ad2 0x22945d3c3af14b1 0x2ea634185e3174a))) (q (q (w 0x27ae1cc89eb0925 0x124a5d5c3310ce5 0x1a1a538c63114e2 0x2eb63458667161a) (w 0x12aa5d7c7d10f9d 0x2c7417f4bb1874e 0x2c7619483311122 0x2d66194833116b1)) (q (w 0x192a5d9c1e30b0d 0x4845ac4bb58b22 0x1e4440684e71426 0x1e6c3d087f90f46) (w 0x2c7450947a18a2e 0x22545d88b5496b3 0x20243f487871692 0x198424e87a116b2)))))) (q (q (q (q (q (w 0x228434588b50a2e 0x2d1c33a47a1972a 0x1e8455c4b5994b6 0x2ec62c886448f43) (w 0x188c23a8b531129 0xe9c40587d10f9e 0x22942f68b590cea 0x2c7404d80951762)) (q (w 0x228428b86670b7a 0x69c1718888963b 0x19245a9c2c706d2 0x276440188050e76) (w 0xc1c516888d066e 0x2c764508517163a 0x18b433889b70fb1 0x2c724dbc5550bda))) (q (q (w 0x2c765ca87a1093a 0x154a5accbaf0e81 0x1f3c0d387d10f3e 0x11d417186231112) (w 0x19143248595112a 0x2ec42de8bac9763 0x2c7445a86830bc6 0x2e5424e84ed0f42)) (q (w 0x2c7618e83548f43 0x1e224e0c9c10f61 0x34c5b44b95930a 0x2df43c18889095a) (w 0x1f9c3f187e9100a 0x25c04a85130c62 0x1e8445688a1093a 0x174030850b1572)))) (q (q (q (w 0x11d41cc83d6893b 0x2da61cc849a8f43 0xdb25bec6030d05 0x2c2c3414bad8c3e) (w 0x2c2e52d88b50aaa 0x22325dbc5cb0c45 0x1cb25dcc88901e2 0x121444e472d8e8e)) (q (w 0x1fa43b14bbb893a 0x1ba63f486e88ec7 0xc741aa868715e9 0x199c03c807705aa) (w 0x191c02f80610bbe 0x2bd65dd8a9709da 0x161433883a71389 0x22d430b851d0bce))) (q (q (w 0x1e403d8af50d16 0x2a5e5dd8a971152 0x1e2c3d1880d0ce1 0x2ef63f487aa95eb) (w 0x2c6254bca970a19 0x1e642558b49074e 0x200c3f488050f0e 0x179c28e86711012)) (q (w 0x254322868b116a 0x2a5c2868bbb0136 0xe645604a979152 0x1fec3f487ab0ad6) (w 0x155c458849d0ca2 0x2a4444c4ac18b7e 0x155c2df8ac10a02 0x22a454b858f112a))))) (q (q (q (q (w 0x14745a44a97893a 0x1a2c5be4ac1916a 0x1fe43cd8ac11633 0x22641cc84930ef2) (w 0x2eec24e84ed0a02 0x2b062c78895152e 0x188c5dfcb8d0f95 0x2b06560850c9783)) (q (w 0x2536249894d0ef5 0x1fa43bd4bc38732 0x2f0e2e58bc2978b 0x8b42dc86630605) (w 0x2d241d38a928cc7 0x20143c387990956 0x25440488030fd2 0x7bc4c64a938136))) (q (q (w 0x29cc33a888d0652 0x1dc45a851d1526 0x12345dd8ac1094e 0x1404030848b074a) (w 0x13cc27a86631122 0x143440e885512ea 0x143458c8a97093a 0x22d2331ca9709da)) (q (w 0x26362f185ed0d06 0x2541d383af0d4d 0x1a2c34146a78136 0x2a5e08084949527) (w 0x40406981171111 0x12b42a68b4b0172 0x1dec3c38799092a 0x202440187e9100a)))) (q (q (q (w 0x17b43388097012a 0x140444c88b50a3a 0x198c452850d093a 0x1654323477b9776) (w 0x1a2c5d4478796a6 0x1a2c58547ab8f56 0x13b433188a50a1a 0x2b062e7856c9007)) (q (w 0x200c1d3859507e5 0x1eac44a809b012a 0x14342768bbb0ef6 0x140444c8493071a) (w 0x1e1a3d5c49d0a1a 0x22541f98643163e 0x12541d383af071a 0x1cfc2aa857b0926))) (q (q (w 0x200e345809b012a 0x1eaa585c1c5134d 0x140444c88030fd2 0x198c452898d1776) (w 0x1a2c27686870652 0x1eae24e850d0ef6 0x15b42b581c503e5 0x1e1c18386670b7a)) (q (w 0x1eb42aa8ba9112a 0x1df43fc87d10e7a 0x26345dd87ab0ef2 0x1a1c1948663114a) (w 0x14343bd868b09da 0x15b40e2829a83e7 0xc1c33385bd05be 0x124c1cc88950f0e))))))) (q (q (q (q (q (q (w 0x1ea43bc873b0aaa 0x1ecc3d887f9100a 0x2294280889903e6 0x13b434383290cc6) (w 0x14343bd868b093a 0xf5c4ee849283e7 0x11d41d783990ef7 0x199c2de8bb08f0f)) (q (w 0x1a2c343898d161a 0xe9c5aa47ab914a 0x17b459e8b99112a 0x13b43d588b50a3a) (w 0x127428685011132 0x22942aa81f31776 0xd2c16241f38cc6 0xfc424583ce8cc7))) (q (q (w 0x29c41c68399112a 0x26c04a885500f6 0x12ba3d5c575094e 0x1eac44c47ad81a6) (w 0x200e52184928f57 0x26363f986d70181 0x17b416b8ab10af9 0x147425680d3022e)) (q (w 0x25c04a808b1032 0xec41d9855510a2 0x18c43f587d10f6e 0x45a521c0b9115a) (w 0x25c04a80d305ba 0xa143144ab18172 0x69402d8b0d8b9e 0x2c6604588190a92)))) (q (q (q (w 0x90c1b583290d11 0xdbc163829e963f 0x71458f805b02a6 0x154c30d861f134e) (w 0x1b1c3f986bb1632 0x20642f185f100ea 0x1fe43d488510116 0x1fac3e887cf0fca)) (q (w 0x1f9c3f4879d0e7e 0x25d235dc0b90c62 0x215416e8203039a 0x74c04c8095103a) (w 0x12b428f86bb0afa 0x1edc1d985551562 0x290c45a87eb0fa2 0x1f943fc8779092a))) (q (q (w 0x136c538839b0c62 0x226427688ad0f56 0x7cc24e8501094e 0x7cc456895d1776) (w 0x1b2c3e286e08d77 0x147c363c07501ce 0x12ac1358987013e 0x15ec4dd8581095e)) (q (w 0x1de43db8783092a 0xe543fc87d1100a 0x29c43f287eb0fc6 0x136c07f86bb0c62) (w 0x22c40c85550f56 0x129c0f988ad10a2 0x2eec24e85011132 0x197427985b28d77))))) (q (q (q (q (w 0x13b453e86030d06 0x13b624e81f3115a 0x53c1db898d0ead 0x152c2a6809f0886) (w 0x214440c84ab095a 0xe9c3d646e181fe 0x22d427683f10232 0x125405c86e10a3a)) (q (w 0x1ea43bc879d0f06 0x1fe43f48805112a 0x1f8c1c68399072a 0x18c453887e50fce) (w 0x22b404d8097012a 0x1274280889903e6 0xfe2276c8a51776 0xe6426d88950b26))) (q (q (w 0x25453884ed071a 0x140444c84a70136 0x22b424e88a51776 0x143424ec6bb03e6) (w 0x1436348868289db 0x1aee3168b3f0955 0x1b12370c9810fb5 0x2cfc58d46c58fe2)) (q (w 0x155c49347799576 0xe2c20c47a98aaa 0x21f4044441989fe 0xd4c29e86868f57) (w 0x1b86370862c8f5b 0xe6440147b78732 0x200e01f8a388fcf 0x25d624989dd07b5)))) (q (q (q (w 0x18b23eac8050fa9 0x1c9c3ebc7f90fae 0x263619582b29303 0x155454849dd8512) (w 0x290e18688ea9473 0xa7c14d816301a1 0x17942e086229523 0x6541ad4ab188ea)) (q (w 0x2c6622184aa9577 0x7f60ff81fd07f1 0x2c7e284850700d1 0xd5a59fcb8312a9) (w 0x177a1abc3590106 0xb121acc06500c6 0xcf41764b4b83de 0x7a415e4b538512))) (q (q (w 0x1d563f8875496ab 0x176e2ed80670bb9 0x177603a86c50d65 0xc1417e815912dd) (w 0x194c4fc87ca9753 0x15542be4bb18c4a 0x1ec65bf87b09777 0x172c5d84b7f8c46)) (q (w 0xa040e982029763 0x18942be81c5178f 0x8b417e4bc98ada 0x2f3628b8b5a9797) (w 0x19325e7c5f70ce1 0x2d6a5e8c5950992 0x178c3444b5b8a3a 0x2f56301868897a7)))))) (q (q (q (q (q (w 0x8125ebc9b91635 0x37445e4bd983a6 0x12426a811c97b7 0x178c1d3858497bb) (w 0x2f8611882fc97bf 0x45a5f1c1c105f9 0x13543264be58092 0x16fc4844be78b2a)) (q (w 0x1d3e3f9874e97d3 0xaca5f5c22b05f9 0x1d425f6c26104be 0x1a5c00447518f2e) (w 0x2fbe4fc87848d2f 0x1f3e3e787d10f3d 0x2e0e23a8b8315b5 0x1b025f8c5270955))) (q (q (w 0x19d2360c05b0f2e 0x9ac1594bf38a46 0x14443434bf584da 0x2fe6126823097ef) (w 0xbf2362c6c500e9 0x63c17f4bfb844a 0x1ef63fc87bc831f 0x18d25fec049023d)) (q (w 0x1f443e044f189e2 0x2ffe51885508f83 0x16ca600c41308cd 0x258a601c4130c0a) (w 0xf1c2c6496383a6 0x282e28b8a0a980b 0x18ac14581c90ad9 0x30260e88230980f)))) (q (q (q (w 0x2adc2c54c0b839a 0x1e0c606c2b903a6 0x18d43f188050e4a 0xbc545472581ba) (w 0xe8601783a08f07 0x6a21d2c02f0749 0x26414341a9812e 0x3f601e80fc850f)) (q (w 0x3e207dc03d01f5 0x1044c940f9807a 0x268e11b89a29327 0x6aa025c03b0095) (w 0xac06841ab812e 0x11de04d847681a3 0xe8a23dc09b08f5 0x1041e543a3805e))) (q (q (w 0xf3602083cc8797 0xf3a1e4c0410791 0x26c23c43cf8082 0xbe0178a8688f3) (w 0x2dba543c5911611 0x8c0604a8b899a 0x11e01080468183 0xe72022c0210089)) (q (w 0xe41db439d804e 0xed601c83b4876f 0x77a0eec03703b9 0xd407341df806e) (w 0x72601281c881cf 0x267a074c03501d1 0xb8c5ee499f8082 0x2dbe1718be69613))))) (q (q (q (q (w 0x262a40bc5e5102d 0xdc4a9498b8d16 0x261e01a898692a7 0x22166c2cd0e49) (w 0x1a74004469b8d36 0x1a7e34f80088d3b 0x16a004c6a30011 0x1af402d46a38d7e)) (q (w 0x16e361805a8d7b 0x1d235fc6cb00e9 0x1b4c05540758d9a 0x2ae36880aa8d87) (w 0x552365c6f902a9 0x1bf40c041558df6 0x60637f81808d9b 0xa4a137c71f04dd))) (q (q (w 0x1c8c14946d18e42 0x1b4e3a5837e8527 0x109a1bfc74906fd 0x1f6c31644278eea) (w 0x1bee3ec862c8df3 0x18b237ec7dd0c59 0x1f44137462d8fbe 0x1bfe3d1878a84df)) (q (w 0x55238fc7a30f29 0x1e8c36641558f46 0x1b4e3d186d28d9b 0x1cd2377c7470ddd) (w 0x1d1c36147218e8e 0x6063a381808d87 0x1cc2391c8050f1d 0x1fe43c847258ff2)))) (q (q (q (w 0xdfe3fc837e8e63 0x1bea055c7e90155 0x1fc436d46fb8fd2 0x1c2e3f8870a8db7) (w 0x1b5a38ac7f10e29 0x1fcc38146d78fe6 0x1c5e3f987168e07 0x1ada39ac7f30ed5)) (q (w 0x1f8436f46b78fc2 0x1c163f087048dbf 0x1b4234dc7e10d35 0x1f143b746d18fc2) (w 0x1a763e2869c8e8f 0x1afa351c7c50d45 0x1e5c3ad46bf8f8a 0x1d2e3cb87708e93))) (q (q (w 0x1d234fc7970d3d 0x1ce438940758f2e 0x1b8e39c86e28e27 0x22384c7390e11) (w 0x1ce402d40098e72 0xf601e801c80b7 0x72040c0810039 0xc400e47399026)) (q (w 0xee01d801c8063 0x7201fc03f0039 0x1f400e40418082 0x1fe03f801c80fb) (w 0x723adc8530039 0x21c400e476b90aa 0x1dc6430801c8edf 0x723bac8750039))))))))) (q (q (q (q (q (q (q (q (w 0x219400e478b90b2 0x1e4643c801c8f1f 0x723cac8850039 0x220400e479790fa) (w 0x1f1642e801c8f47 0x723e8c8690039 0x44044401d90da 0x4e00980888023)) (q (w 0x11a00ac0150111 0xcc02240478066 0x11e0468046808b 0x12a022c08d0089) (w 0x7c39c404b8052 0xc640a8030803f 0x1d6a01dc0290075 0x20743b540899036))) (q (q (w 0x1d6e41c876e8e73 0x1dd23b5c8290ee1 0x20843c5476f907a 0x1dd6416878e8ee3) (w 0x1e523c5c8410f21 0x21143cb478f909a 0x1e5642487a28f23 0x1f423cbc8250f89)) (q (w 0x20d400e47a39062 0x16cc12685ba803b 0x1f462c7864a8f8b 0x1f142f047d9899e) (w 0x15543eb47db8b66 0x10401f858c8fbb 0x1f8603281428fbf 0x1fa646080dd11a9)))) (q (q (q (w 0x151a3f8c19301f1 0x14fa3f9c08100fa 0xa7a29fc543010a 0x151a2a1c02d0056) (w 0xcf433a47f98106 0x204e2ab856a900b 0x276446648158f16 0x1ea42e3856a9037)) (q (w 0x20a64098932903b 0x24b4416c5e50b45 0x171c49948319266 0xcc433a48299052) (w 0x2b4240dc81b106b 0x2ac445d48398aba 0x1f14117483d9186 0x2106043845d0b76))) (q (q (w 0x70a422c1ed0b19 0x1692424c27904fa 0x213648a89130bca 0x214e475832b05d9) (w 0x2156239846d12d9 0xfda42cc22d1751 0x16da22cc45908c2 0xa24159421f843e)) (q (w 0x246c28989248b6f 0x145c28e891090bb 0x101242ec85d10c3 0x302432c94f0e6a) (w 0x240a434c94f0dae 0x244a436c9050a26 0x1f743f248718aaa 0x21d62aa89068fbb))))) (q (q (q (q (w 0x1d7243cc39b0925 0xe422483b70012 0x22063eb880690fb 0x1b7c3644885900a) (w 0x15542ad887c95a3 0x2f7616d86469753 0x1c8c3dd8a8d0b49 0x2474301891e981f)) (q (w 0x2422608c5550aae 0x15542ab89070c06 0x44009875a9827 0x23aa450c8a1002a) (w 0x15542ab88e90c06 0x2f9e16d8be6982b 0x305e049808f0aa1 0x237a60cc58f0c89))) (q (q (w 0x11d41ee4c1b8656 0x1a5c36e80e6983b 0x30860968964983f 0x308e26982db0c91) (w 0x1532612c69d0db1 0x118c1e44c278202 0x30ae19e82b49853 0x2d225cdc55d1735)) (q (w 0x28dc5a44c2d971e 0x2a341754a378bda 0x152a617c7330f26 0x29a42494c318fee) (w 0x30d623a88fa9867 0xafa61bc7550e99 0x11bc2a54c3981e2 0x30ee234854a88df)))) (q (q (q (w 0x30f6451887312d9 0x124a61fc4c50c89 0x199a620c399178a 0x11cc3114c4392ae) (w 0x4401f4c458b9a 0x6942a64c47802a 0x312e2b186fa9893 0x245260cc4d51831)) (q (w 0x1c6c10e4c4d8aae 0xe642b9471b8262 0x2224545889c989f 0x1b3c2a54a8b911a) (w 0x2fd456880e88d9f 0xe442494ad1856a 0x2aac1cd849a8723 0x155c497449b8d8a))) (q (q (w 0x314e4ae84ac98a3 0x2aaa62ac1c1045d 0x1b14364869b0722 0x316628e87b498af) (w 0x269262dc51d0959 0x1cd44a749a58ab6 0xf6e1cc83da98bb 0xe5455580bd0d2d)) (q (w 0x253c59084930736 0x14843674c5f8d8a 0x14bc4e28a108d9f 0x318e22884aa98c3) (w 0x1be2504c52f1411 0x168410e4c65930a 0x319e05284ac8b43 0x8c01080010211)))))) (q (q (q (q (q (w 0x131426988be8213 0x31ae04f84ac98d3 0x1922636c0130f21 0x2940984c6f89a6) (w 0x213c0044c7182ea 0x213e202877300b6 0x2ba2639c5ed120d 0x27e44fe4c75861a)) (q (w 0x31e62ea865298ef 0x2d4a615c2891855 0x1141ee4c7b98e2 0x31fe39282f098fb) (w 0xe40198c1d10c5 0x320622883d6983b 0xaf2641c5851225 0x7c42c64c8583d6))) (q (q (w 0x322639884ea990f 0x152a645c12909cd 0x173c3124c8d88e6 0x32462aa86fa991f) (w 0x2db2649c7230f31 0x1f425b6c0f1099a 0x1d5c1da47d189aa 0x325e2c78a40992b)) (q (w 0x12c43c487651839 0x3266254875e983b 0x23da42ac09310a9 0x11fc42e4c9b9692) (w 0x27c0744c9d88fa 0x158e2b1869a993f 0x328623984250c45 0x5ce2a581730aa5)))) (q (q (q (w 0x1af264ccc9907ad 0xebc1eb4ca38d6e 0x329e14882ec994b 0x12b2654cb710ca1) (w 0x26d43fb8495184e 0x20244068cab978a 0x2f1454b84ac995b 0x16f43354a97936a)) (q (w 0x32c62ae87d6995f 0x12ba659c5e70ce5 0x1ae265ac039006a 0x2443134cb78732) (w 0x2ebc3114cb98126 0x1ae44f08b069977 0x2c1c2f68926997b 0x26d45264cbf8ce2))) (q (q (w 0xe1c22d83c89983 0x331614183669987 0x2002663c9e50df9 0x1c8c2714cc98e42) (w 0x32ec3fe4ccb8fea 0x6c411c821c999b 0x2341ef8892843b 0x5401e4ccf8126)) (q (w 0x15744b44cd18026 0xad413482b692d3 0x334e0bf894e856f 0x18343444cd5889e) (w 0x1ec43124cd78a76 0x172c1348261149e 0xf4c54c4cd98bda 0x17b42aa85cb0c46))))) (q (q (q (q (w 0x33564b58cd487a7 0xf4c66dc5cb177d 0x1b0438381c887a7 0xdcc28e83b499bb) (w 0x1a943ae8a99089e 0x5fc2aa85cb1972 0xf4c01c867319b2 0x17b43588671089e)) (q (w 0x335601c8cd487a7 0xf4a66cc2d50579 0x18921e9c5cb177e 0x27e43e6865306be) (w 0xf4c2bd87b3168a 0x15542f686b10ce6 0x10741ce435f8b96 0x2b41a480f887a7))) (q (q (w 0x2efe16a89af057a 0xad415b83350d89 0x338651187ca99bf 0xbfc181827717f1) (w 0x188c4e5863299c7 0xbfc12583049397 0xebc1fa890099cb 0xe041e74ce7874e)) (q (w 0xc8c192806899d3 0xec41d9895099d7 0x1bae37583dc99db 0x12bc5cacb950b01) (w 0x33c618382a099df 0x196a679c0cd0539 0x33de2ea8cf58626 0x1fd267cc51d1035)))) (q (q (q (w 0xe544b24cfb93c6 0x16543254cfd8736 0x32a66548b4899ff 0x34063ff87f7164d) (w 0x340e3ff87f71725 0x1634682c58f0791 0x180c3424d078b0e 0x342e5188b489a13)) (q (w 0x6a2616cc2d1499 0x61608f811b030a 0x259a686c52713b1 0x1cf2687c5590ab6) (w 0x1d9c3a149f793ee 0x1cfc50d87448e87 0x45a688c1a706d2 0x124a689c0d30332))) (q (q (w 0x34564ed87d70aca 0xaca68bc9f90ca2 0x8ac2da4d19866e 0xd0c5fa86729a37) (w 0x347654a86528687 0x189268fc30d0ca5 0x19c2690c28317ea 0x1252691c5f30a42)) (q (w 0x53c24a4d2582a6 0x124a693cd2506d2 0x5441b34d298842 0xd045f9415186da) (w 0x2fce28886888683 0x278c3f14d2b8652 0x34be07284ac9a5b 0x100a698ca950ca9))))))) (q (q (q (q (q (q (w 0x1a8c39b4d3386ea 0xca409082fe8e6f 0x34d628b867509ce 0xad269bcb23095d) (w 0x4ba69cc34501b2 0x5f433a4d3b8142 0x266a1a2c345056a 0x9e41824d3d8bce)) (q (w 0x35062898b1a9a7f 0x1a6a6a1c9fb0c71 0x14443414d45872a 0x14bc1d584aa9a8f) (w 0x8ac1a683048a5f 0x352e13f835c9a93 0x1126a6c44f0af5 0x79c2c54d4f9946))) (q (q (w 0x354e23a86269aa3 0x27ba6aac9d113dd 0x1fdc5cb4d579012 0xb416f829e9ab3) (w 0xb1c2a14d5b8056 0x357e1ca84929abb 0xac0168cf10ca9 0x358618e82a099e3)) (q (w 0xda26b1c02b005a 0x26d46064d658652 0x27dc1b44c0d8e52 0x35a6310836e9acf) (w 0x18e43f289f919e1 0x358c6ad87910f2a 0x34412832b0ed6 0xa82678c00b001e)))) (q (q (q (w 0xae26b1c02b005a 0x45c10180d303a6 0x6640d3882105ba 0xc1c1b383690502) (w 0x1fbc4b086af1ac6 0xa401686390fc6 0x33c44128d5d0056 0x340058d5b0f22)) (q (w 0xa343eb400b801e 0x3e16882bc801b 0xa6134825f06cd 0x1a22015c32915d1) (w 0x9c4143402d8696 0x182429b86889043 0x33c628984ac904b 0x1a126adc5270ce9))) (q (q (w 0xa0c42a4d5d8696 0x35ae29384ac9ac7 0xfca51dc0d31475 0x17dc3394d6d88d2) (w 0x35c64da8c5a9adf 0x19526b9c0f70589 0x27444f64d75862a 0x18c26bbc6310fc6)) (q (w 0x14a42564d799a5a 0x4ac19781809af7 0x35ee06d8d7a8303 0xebc6bec5130955) (w 0x150c168800a9aff 0x150e3038d1a8017 0x12b268dc0dd020d 0x152a6c0c4af089e))))) (q (q (q (q (w 0xcec33c4d838a3a 0x11d459f4d858a62 0x16543b787750bda 0x2814105876b0b22) (w 0xa1c16f829d02ae 0x1fc01d878f06ba 0xc942ec85bd00fa 0x26bc3cb873912ae)) (q (w 0x361e005803d007e 0x5946c4c2df0539 0x361c34586691b17 0x2c39c8957064a) (w 0x324265811a9b0f 0x3943b8801d05ba 0xa143ba885501b2 0x7c4e5862508ea))) (q (q (w 0x52401e803b0062 0xb2c31987eb175e 0x36424d4d8d8016 0x69c37685f1020e) (w 0x32406787710f46 0x17bc0e282a10172 0x7c2c6876f134e 0xfc02080310112)) (q (w 0x288c2f183250292 0x1fb450f87e513b6 0xb2c31987ef0d5e 0x1ce44ab85bd0016) (w 0x3660058d870f22 0xb3c14e80c90ee1 0xf44f3449b858e 0x337a6c7c00b007e)))) (q (q (q (w 0x1b046c68707180e 0x11b414182851556 0x3644e58625188a 0x22400f8d8f0f2e) (w 0x255c0a485bd0062 0x288c6c387910e72 0x25843f58baf0fca 0x36631d800b0fc6)) (q (w 0x36266fc6030b19 0x1ce44ab83250936 0x3660058d870f22 0x51224dc44519a5) (w 0x9241174cd382b6 0x36360ac81429b0f 0xa1a688c2cf1a21 0x10ac20b425184a2))) (q (q (w 0x364626881188857 0x19c26c9c5571af1 0x32ec3f54d958a4e 0x10e621c83a09b2f) (w 0x22924adc95b102d 0x2c4b84d998b26 0x255e005895692e3 0x1a24b7c00b12dd)) (q (w 0x2c4b940698016 0x2a460058a9092e7 0x1f7a58fc00b163d 0x2c02047df8016) (w 0xfe005803e8083 0xf2040c00b0101 0x2c03e403d8016 0x1fce00587f280fb)))))) (q (q (q (q (q (w 0x216203fc00b00fd 0x2c62348598016 0x310e0058c42988f 0x33aa668c00b19a1) (w 0xc1c1b7400b8016 0x22842898b3299d7 0x1e403b807b08fe 0x12ac28988a09667)) (q (w 0x1e403b807b08fe 0x36761b984aa9b37 0xda26cfc28512d9 0x18ec3f786af15fa) (w 0x368624e82cf034e 0x368e5a287cd15ad 0x2c45484da58afa 0x178c6d24da7853e))) (q (q (w 0x123a6d2c5bd0aaa 0x2c424f84f9096a 0x8bc14f85bb0716 0x17c18e8b1d03c2) (w 0x2a4c342807900ee 0x178433481f70c86 0x18f402f80610bbe 0x165444a8da503e6)) (q (w 0x123e0e98591114a 0xaf4160819101f1 0x12d62398d82893f 0x4c00a80110ee1) (w 0x2d43f847719112 0x10143a386f69b4b 0x36a653484948e8f 0x36ae06380cf0289)))) (q (q (q (w 0x255415985e314f1 0x262435c4a79867a 0xa2c34d4dad8c66 0x942b94daf801a) (w 0x263446e4025804e 0x543cb4db191de 0x36ce44680130022 0x161a6dac5d3159d)) (q (w 0xc943344db783ce 0xa3c3eb4db992ae 0x1bdc34d89a5025e 0x9b435f86c9129e) (w 0x11340bb80a1029a 0x1cc427184e70cea 0x10ec0b3806882ef 0x12342458796889b))) (q (q (w 0x139c38f880c8d7f 0x36f62c889d69b77 0x1a23e3c6a50f8d 0xc6c0344dbf84b2) (w 0x370e14d8dc18632 0xa7c14d81631b7d 0x371611685b89b7f 0xbf26e3c5bf0b45)) (q (w 0xb643234dc9863a 0x373618688cc9b97 0x356c5e6826d19d9 0x228406d80d7035a) (w 0x12046cd84ad0e72 0x206403d848308fe 0x2144045807900ee 0x18c43f184a913a2))))) (q (q (q (q (w 0x37461c283a49b9f 0x374e03084ab0d4e 0x18c43f184a91b9e 0x34c2518d909b9f) (w 0x293425686a7112a 0x374c04b80951b36 0x1f8c2548dcf1112 0x1f8a6c8c51d0c62)) (q (w 0x120c39c4dcf9456 0x25c169811c9ba7 0x14746294dd5812a 0x47405680fc9baf) (w 0x74c2c44dd9823e 0xa4e34e82929bb7 0xca406981e90589 0x274428e8dd70cea))) (q (q (w 0x364445286310fc6 0x1f8c4e889d9111a 0x37626c8c51d0c62 0x375e04b809500ee) (w 0x25f26eec8811ab5 0x15aa6efc7d70e4e 0x11d41cc862319c2 0x2ad60e28ab499c3)) (q (w 0x15a645485691629 0x253258acb450af5 0x172c54c494d8b82 0x37862e3856c9533) (w 0x15ba6f1c1410605 0xafa4c4c6311312 0xd9a6f2c2c503f2 0x16f430e866b060e)))) (q (q (q (w 0x37a612083669bcf 0xdaa574c2cf15d1 0x2b45484deb8c3a 0x35a42a84ded853e) (w 0x37be2df8af89ad3 0xb2c59d82cf1771 0x2ee618e8cae9677 0x32be2c681f90b09)) (q (w 0x1e403b8a871639 0x37ce11785ba9be3 0x188a6fac5e71755 0xa82222c44508a6) (w 0x28226fbc48901a2 0x318a504c4a913a2 0x14c42564c6388a6 0x704182453181b6))) (q (q (w 0x16f42d94df986ba 0x174414286249bf7 0x367e1418d9e8ba3 0x37f6428808b1032) (w 0x1e126ffc2db0c95 0x7a42c64e01971a 0x105c4ce87389c07 0x18423f84830902)) (q (w 0x149c5264e0580f6 0x38262c98aa69c0f 0x1542705c4cf1431 0xcdc0d38a070f32) (w 0xb8c6eb4a078a3a 0x2274503888909a6 0x382c44a847508fa 0x16442c24a07911a)))))))) (q (q (q (q (q (q (q (w 0x178c45283a71c1b 0x12a433c8a4d0956 0x124a707c51d13a2 0x22541cc8e0f0eee) (w 0xcdc1718dd709aa 0x281c44c889d111a 0x2c6c4da8d569baf 0x14746eb88891aaf)) (q (w 0x301a6ebc88d113a 0x37f435e8d390e0a 0x11cc236823f0c42 0x31242a8836906da) (w 0x2ef439487f70d5e 0x2764404880d101e 0x69c19b808b1032 0x13244eb4d398592))) (q (q (w 0x2282707c5951bfb 0x34e4708c517090a 0x223403c807700f6 0x31541014d399bae) (w 0x16d43358299063a 0x33842de85bf1152 0x229430c85ed0aaa 0x28643468591112a)) (q (w 0x133408f8a6513ae 0x375c69c888905c6 0x1ec0f98a071132 0x25c04a807900be) (w 0x2902503c66d0132 0x17b44528d398b26 0x27ac44a86730bc6 0x27ae31987e313a2)))) (q (q (q (w 0x178c2f68aad1149 0x12ac33c84d7074e 0x27ac44e851d1b22 0x1f8c25489d10922) (w 0x2ae24f5c8ad0c66 0xcdc4f5889913de 0xb2c31987e313a2 0x27ae4468a07115a)) (q (w 0x27621e5c3870795 0x36465108a078a2e 0x375e246848b0e71 0x15b2709c5cf1555) (w 0x171c2ab8abf156a 0x2a1c51f88ac956b 0x28bc4504e1593d6 0x1e403b807b090a))) (q (q (w 0x19cc40687f7145f 0xa942538a8b034e 0x385e51f88ad13d6 0x27ac62d80d3135d) (w 0x2d142be81d3113a 0x147433c8809136a 0x28fc4568e17113a 0x28fe70a88a50aaa)) (q (w 0x385645085170ce1 0x227454581a7145d 0x22742428e14945f 0x1dc03d8adb1517) (w 0x2dd462d4e1580f2 0x20344da87f7145e 0xca41528e151012 0x2a2a517ca3f13d6))))) (q (q (q (q (w 0x1e403b807b16b6 0x22b431887e313a2 0xe9c7014a2f945e 0x1f8c254851d0956) (w 0x27ac51785e30c62 0x178c69c4a3f915a 0xcec33a4a8b945e 0x1fb25bac52316b7)) (q (w 0x22546acc6311ab2 0x22b451f889d1516 0x2e416981169c07 0x2da44f58097012a) (w 0x385631887e513b6 0x226270bc2d3057d 0x222407884c71c2a 0x27ac54588951c06))) (q (q (w 0x380e51f889d115a 0x313c70ac62b1a29 0x225270cca231352 0x320270cce191a72) (w 0x8f456a446b88d6 0x11ac3628aab048a 0x2a2c44a839908de 0x22c40c8c491c32)) (q (w 0x1d945d787e510a2 0x18c43f687f70fd6 0xcec517866f0bc6 0x22c23e88988117) (w 0x22e51f889d115a 0x1ec0458e110ce9 0x1f8c4e8807900ee 0x28fc44e88ad0c62)))) (q (q (q (w 0x22240788dd48117 0xce4131836d034e 0x22747018b3b0116 0x18c43f786af147e) (w 0x22e4568a2f13d6 0x154a235c31312d5 0x91c1b7466f8846 0x17b451748198482)) (q (w 0x2dd2045c08b114a 0x29c2428c7e313a2 0xcec5094a3f8736 0x2a1c2f688a49517) (w 0x320624083c89677 0x27ac5178b3b0115 0x27ae5a386788117 0xe8625284810741))) (q (q (w 0x1f942aa8a230ad5 0x2cee0e28af8945f 0x17fc33982691775 0x375606e8ab884d3) (w 0x22726f7c5571bdd 0x1f5c3c24d9b9b36 0xf042c985889c07 0x38661c683f89c23)) (q (w 0xe9c1e084af1139 0x29f45b086b89c37 0x2542c686031152 0x2d8604588b50136) (w 0x2d8470d80d313cd 0x1f943f18a230952 0x382454388ad0c6a 0x18025b0ca87115a)))))) (q (q (q (q (q (w 0x6bc2b646018f8e 0x1c0c0e447c78ab6 0x366e23e8d9a9c13 0x262a70ecb010aa1) (w 0x16fc45888a90c06 0x22c45a85bd0b96 0x177c6f88d089317 0x18434586690cca)) (q (w 0x13b404588b500be 0x105a6f8cd59115a 0xe1c1e48e1f890a 0x18430185b30b0a) (w 0xe6454c4e2180f6 0x320603d8c809c47 0x15a408380b90741 0x188c3e68bbd0dd2))) (q (q (w 0x37464085850bc6 0x388c44c847d113a 0x178471088a90aae 0xb244c58df11162) (w 0x69c2c88a87111a 0xf4423a8d59115a 0x22c45a805f00c2 0x155c54c43a189da)) (q (w 0x2541fc838d1152 0x191434588b10136 0xe8444a858f099e 0x3152276c08b116a) (w 0x180c2da85871c0a 0x191434585e109da 0x17c030858f099e 0x225404588b500f2)))) (q (q (q (w 0x33c445044ed8742 0x12a423e847f113a 0x22346ea8b630fc6 0x22b403c807700f6) (w 0x12046e944ed89da 0x22542768b6103de 0xe941fc44ed8742 0x161452083bb09b6)) (q (w 0x15a604d809500c2 0x1a2c70d8e011161 0xb7c446864701ba 0x2d3c44e858f150e) (w 0x22d44c583a1112a 0x37441f9498b8116 0x26c04a80611316 0xe8444a858f09da))) (q (q (w 0x29f470c86b89317 0x22a431a87e51446 0x25455385690c06 0x22c45a80ff0136) (w 0x22b427683a1112a 0xe8444a85931316 0x1ec1c483ce8743 0x1a244ce835489db)) (q (w 0x12ec20b873913ce 0xee42428489097e 0x1e403b807b00c2 0x2a921dcc08b116a) (w 0x1ec44a83cb1bf6 0x13b41dc88a50aaa 0x15ec0e985e51152 0x26142aa83a70b02))))) (q (q (q (q (w 0xe8445286310fd6 0x315410343b99132 0x7142da866b063a 0x2a944d488a90b7a) (w 0x17c44a8597155e 0x155404c809500f2 0xe84452862f093a 0xcac55e8a90840f)) (q (w 0x8bc6d08017037e 0x22a418e85b51122 0x17c2de85bf0cd6 0xf2e24e80ff00f2) (w 0xc74117801b1c3d 0x18433585b50b66 0x12fe03c805f00f6 0xc1c32f802b0d09))) (q (q (w 0x136c53e84bf1bee 0x15ac0e2838d07e2 0xee410383cb134e 0x3fc04d809500ba) (w 0x22c45a849d0aaa 0x18c43f786af0c5e 0xae44c83a1114a 0x136c3aa84a70769)) (q (w 0x8f40e483f10e02 0x22541c6839508da 0x15ac31186250f8e 0x26c04a89a7154a) (w 0x22645d7862f01fe 0x15542bd83a71776 0x229431887eb130a 0x18842a942078742)))) (q (q (q (w 0x19ac18381a706de 0x1fdc24e82070b7a 0x178c3f786af0fda 0x2ae2015c6310056) (w 0xae167802b1666 0x123c4d784b9162d 0x1924164888d040f 0x1a2c07f82c70c8e)) (q (w 0x28b410386468773 0x22c45a80ff05aa 0xb7c5e88894840f 0x25f4311889d08ea) (w 0x1cfc3a08729175e 0xcac34283690bc6 0x81c4468b1d0512 0x1e403b831d1122))) (q (q (w 0x19a41dc83070b7a 0x22d424e868b0cca 0x81e45681a70116 0x1fdc70e402b8056) (w 0xebc2c087b91b46 0x297c44a889d08ea 0x191c32481d30b2a 0x26404a82df0406)) (q (w 0x69c04588b50aaa 0x172c2b58a0d038a 0x22942aa802b1162 0x2e7445843b98742) (w 0xee4456802b0797 0x18fc2448a908773 0x226454d889507f2 0x26c04a8a5f08fa))))))) (q (q (q (q (q (q (w 0xe84452855501fe 0x366a04dc38d038a 0x160454887b90dfe 0x18f40e980b10d4e) (w 0xb7c1068203053e 0x71407f8099012a 0x1a4404d889d071a 0x28342aa856b0772)) (q (w 0x229401588b10b96 0x16541fc402b8742 0xe865f9854c8137 0xac4bf87fd1721) (w 0x1fac31882068773 0xae1dc802b12fe 0x22946848ad31639 0x2a946278555038a))) (q (q (w 0x177c334807900ee 0x16f416e805f00c2 0x22c45a849d0cca 0x17e540802b1112) (w 0x12b44528ba51a8d 0x1f8c2aa8a230952 0x7143188af90fca 0x131c069889d127a)) (q (w 0xb74066811f022e 0xac4448097012a 0x22d424e86650b7a 0x22b402f88990116) (w 0x13440668bfc80bf 0x7346eb406185ba 0xcac56e4207853e 0x33c410388a08773)))) (q (q (q (w 0x34c2658207913a 0x1dc03d8be5023e 0x222416e809500f2 0x12a44c180970056) (w 0x18ec3f287e313b6 0xac44480611132 0x2e454e43f1812e 0x18c45918cf087f3)) (q (w 0x73444e8dd71142 0x2f9414f80d301e2 0xfc4165888d07f2 0x1ec16e80611132) (w 0x222404b807900ee 0x78415e40618056 0x123e4ed849287e3 0x22b402f80611129))) (q (q (w 0x16d202fc8ad0796 0x3345764061845a 0x1a4402f43cb8172 0x12e62ee804480bf) (w 0x222218bc737062d 0x225225fc02b05ba 0x16f45b489a71b32 0xa64263c66b1132)) (q (w 0x45c0e280b9019a 0x74c069820b0406 0xcac14482b3056a 0x222404c8097012a) (w 0x276c511849d0056 0x18c43f189610fca 0x17c45682cb097e 0xc7406684c689db))))) (q (q (q (q (w 0xad406981170172 0x12740158889012e 0x25843f289db1446 0x22b416586310fc6) (w 0x82c276889100be 0x26425f8203038a 0xc7433544c7812a 0x18ac5dc856c8ad3)) (q (w 0x51224ec05f093a 0x281414e80af1bae 0x1dc02e831d039a 0xca402ec4bf00be) (w 0x80c0e2849d098e 0x1f945118099012a 0x224425f88ad0c62 0x17414d409989da))) (q (q (w 0x12fc02f8329063a 0xa6a02ec4ed1122 0xacc24e81c5063a 0x224404c81d300ba) (w 0x25843f28a2309da 0xb2c25f86310fc6 0xa7202ec05f115a 0x18c43f289db0796)) (q (w 0xac44488ad097e 0x34c078820680bf 0x1dc03d8299022e 0x12a404b809500f2) (w 0x22b425f86310fc6 0x174446802b1112 0xf2c14f405d80be 0x276c015888900ba)))) (q (q (q (w 0x12fc45686310fca 0x1a2c2e588b080bb 0x17e02e808b116a 0x16f402f85cb0d31) (w 0x229202fc05d03e6 0x135444a8a390b22 0x2d9c5298a651132 0x17c02e802b1112)) (q (w 0x22645e1889480ef 0xac44484d309aa 0x155454d407980ba 0x164444a88a500f7) (w 0x2264170864b0b2a 0x1e402f802b1112 0x17403b868b1162 0x1745b3808b116a))) (q (q (w 0xa7a015c02b1112 0x17e066805d85ba 0x1ffa03bc5211421 0xb0203cc7fb1956) (w 0x284a045c0f105a6 0xaf204ac4b11372 0xe2c20b40978696 0x7ce0d08aca8133)) (q (w 0x12aa103c33d0b6d 0x1bbc3c043cb8a36 0x4c623449d820e 0x12fe01588028963) (w 0x4400a80130fbd 0x180c2da44c78056 0x1a6654184c689db 0x1dba353cbc3119d)))))) (q (q (q (q (q (w 0xac0098011002a 0x1ce60df8d868e6f 0xf4a3a0c27518a9 0x24c24d43d386ea) (w 0x1e062ae8ae48937 0x2ea2401c4651081 0xde443e437d86fa 0x21f62ab8dc69083)) (q (w 0x2e6a444c83b1879 0xe4676488d8bca 0x22563158dae9123 0x184630880870c25) (w 0x37da309c5991039 0xa2453c481d88fa 0x12c601584b09133 0x714506489d84fa))) (q (q (w 0x22a60c88992914b 0x23e2456c2710415 0x443ca48b19c46 0x22d60158013002a) (w 0x1a1249ec27f0c29 0x1824341498b8c16 0xd444c54a418a76 0xec43968b9e9317)) (q (w 0x297e35d862d0766 0x2daa53cc1e50579 0x10a423b4a7d98ca 0xa041024a8388aa) (w 0x15aa102c1c503a6 0x446684a878aaa 0xcac63a4a9b8056 0xb240854aa78592)))) (q (q (q (w 0x18c2874aaf834e 0x2ae60c883548a1f 0x172c55eccfb0ca1 0x34142c34acb8aaa) (w 0xc442a4815495a7 0x100c09680bd1916 0x1c5c39a86971346 0x11b412e8855129e)) (q (w 0x18941ca81b10472 0x2a642e4856d0c46 0x2ef43ff85c70aae 0x1fd43918baf0ff6) (w 0x1ff43e0899b132e 0x11ac4a741559542 0x11ae0f182088473 0x2b765d58a011a3d))) (q (q (w 0x2b961cc8c331691 0x2bb619e82890575 0x18dc58bc2891a59 0x138c0bc8d3a9667) (w 0x12426d4b4f89d2 0x2d8e1f783f316c3 0x34825b3cc770fc9 0x1af43628705180e)) (q (w 0xe5c1eb4b919556 0xa141b3439788e2 0x7225cdc31308e3 0x155c6964ba583b2) (w 0x1f763ee86309753 0x3025dcc2891b25 0x183c3444bd1984a 0xf2400c80f897e7))))) (q (q (q (q (w 0xb12612c083010e 0x49c3614c3d81ea 0x49e4b58697017a 0x8c2361c5910b0d) (w 0x105a208c01b0822 0x2e8a623c45b070e 0x202c62c4c558a3a 0x36e43324c59930a)) (q (w 0x2c6214c658056 0x31de01585030a0a 0x2e7a640c277045d 0x32ae1958b9f8596) (w 0x4c00880150ed5 0xa146474ced8056 0x16cc13c822e991f 0x5406c4d058b72))) (q (q (w 0x19e269dc02b0022 0x27ac5274d47866e 0x326425749eb8bda 0x63e0ca818e9933) (w 0xd3417e82790d11 0x162445485869ab3 0x13fa454c02b0582 0xbdc0348973081e)) (q (w 0x361e0158321063e 0x366601589570b69 0x37026cdc167064d 0x2d9c3194da18056) (w 0xb126d7c2cb1b47 0x37063428db9913a 0xac29b85390f55 0xac00a8c6c8f57)))) (q (q (q (w 0x371e12b82a098db 0x3746015800b0cce 0x33ca6e9c5571bc1 0x73401e4dd582be) (w 0x375e2408483053e 0x5400980410b15 0x378601584b10022 0x334a6f8c3bf0b15)) (q (w 0xc0c17e8cd3831a 0x25c601589709bef 0x25ba4abc02b12ad 0xac034496f8056) (w 0x264e015899280d3 0x267a025c02b0095 0xac4b9499f8056 0x2c7e0158b1e92e7))) (q (q (w 0x4200ac02b0029 0xac00940118056 0x216601588588027 0x3342621c02b1885) (w 0xac0054cd18056 0x370e0158dc28017 0x11326dfc02b1b7d 0x91c6f4402b8056)) (q (w 0x127c0668dd6889b 0x120400e81e10582 0x37a6163847d0906 0x11f46f482cb11a5) (w 0x1a826fdc6331bd3 0x155c350cabf0b8e 0x19b464e8670957f 0x37ec3f189d10bce)))))))))) (q (q (q (w 0x120400e822d122a 0x22fa700c47d0906 0xc7414d82dd166a 0x120c240801d037e) (w 0xb5c3f84e0588fa 0xd2c04b8689058a 0x17ac28c89508fe3 0x16f422985a90802)) (q (w 0x234c14685691c0a 0x21ac41985e30fe2 0x1f943de81ad1136 0x380448d81c1041e) (w 0x24444f18221163e 0x155c6fd87e308fe 0x120400e822d122a 0x1ef44cd847d0906))) (w 0x24541078dfb0fca 0x120c240801d045a 0x7f188fa 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(4,15089733908562725355524),(5,16980213949),(6,229254751510547),(7,12752183462),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,963876983758012502),(15,106663500726277),(18,23891640325),(20,1441184869865873447),(21,130306960498860),(22,1148548761762881719),(23,121510263562434),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,17716936713),(35,17717329929),(37,13423018121),(41,563009332753956884),(45,15089778950057228369924),(46,11007107220),(47,14295531673),(48,1071986469458370723),(52,13691617436),(58,14942214005766452543494),(59,210015244574799),(60,1715923140913831961),(61,563009333962121289),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(69,118209782268057),(74,4685896380920652873750),(75,1148520721666203814),(76,119860593524939),(77,9187451440589568508040),(85,15532383704339938705427),(96,1243008891927830546),(104,954848893111279762),(108,9335119983614356635794),(115,10256632915856673923090),(116,10256777031044749778962),(117,23891599365),(124,963857191877664914),(125,963870386017198226),(126,963870386419851410),(132,153935386189829),(134,106397278542245781333016608),(147,39556270272407705249198692711207071965139292962820),(168,1441185969377509405),(170,309518259229370525263004221444),(185,23622975519),(187,567654461237064957555437865859968378388484),(192,130869688371029469389119510),(194,7969822187946138304648),(199,122608164495519),(212,10805821596),(213,10805805208),(228,160531650748450),(238,1324087980348203042),(239,1324114368627269666),(249,193141617416390632146481496068),(254,7969930299079092805797),(258,1044936271908364325),(259,11437553315291949621286),(270,1342130966160039973),(271,8781713157803979694253),(284,20770769650273719131777556246398287876),(296,12685025454),(308,1720571878760570927),(311,128452426897000134244384806),(323,11879694508),(329,163425616602532670644250787844),(344,8053252101),(347,11437233557518980341782),(358,589329584920319404785757773849),(395,307032101584110996091390001156),(416,210015244214303),(417,115463853326510728799469615),(418,115463853326510728799469599),(427,139650796044470),(428,15906717853),(431,8523849831),(446,3652793136153727483908),(447,15385025950923876761667),(456,186922681606211),(459,180325074935878),(462,11953868503918762827842),(464,1585407272540422176),(465,116561655931074),(466,116561924366530),(468,1477228511432826888),(474,12027664488512367419458),(475,12027736546106405347394),(476,1396148323836420118),(484,963883583378350274),(485,188022327468102),(486,1035945575462789314),(487,1035945575865442498),(489,1459212463790161989),(492,22884892745),(493,1477227411921223688),(504,104465954168995),(508,10000212053),(520,7637866384454172639403),(524,70730351792736862132076698),(531,15495751454661412470852),(533,981897982089142466),(540,130305551278274),(546,202317388046415),(550,1441211808303480877),(556,8560293671679284551816),(565,8560329682881231478920),(567,193520355352649),(568,1441185969646010413),(571,14027440332),(572,14027440328),(573,14027423944),(583,27985092676),(589,14462675240287337824262),(590,12580931677442910896148),(591,7896035226495579521170),(596,3383639),(600,113261375971486),(602,193522570027085),(604,23575750718061234219982854),(607,113262516822174),(611,1071983718733037726),(630,1148547663124029610),(632,563016481123041336),(646,1148556460089524446),(647,1135028616360984749),(663,1540300897388191817),(664,1540300897387798553),(671,139652943790294),(673,1062978720179380399),(689,119989835645858775448993796),(692,139104060407995),(720,90069069184355891866329122),(725,7343049350197241128486661276581930),(731,11437260581316170539046),(740,195720251088973),(744,202318529019949),(749,16913375466),(750,9777125665127778091014),(768,2555858464789129534723152861593606),(776,139654017663206),(777,1603407919570575428),(790,28991832114),(796,25233924151),(817,1148520721598955670),(823,193521361985568),(827,1720444884026638395),(841,100616455241791),(842,195720251195460),(843,14499438098204019703812),(844,8781695141206379839646),(845,14647012050793696116740),(846,14794586003383372529668),(847,14942159955973048942596),(848,4612181473216847904810),(849,14794631044877875544068),(850,15089787958356128956422),(851,900819989421531190),(852,197370860912734),(853,24763940944),(854,194071050657840),(855,3547457),(856,3137661),(859,3252489),(860,23891632196),(861,441404446367858738),(862,14610163604140780027908),(863,120408738381878),(864,14942204997467551956996),(865,136905171460262),(866,14351918195407746891782),(867,1582161660512826952449269436645382),(868,14610172612439680614406),(869,15495535255487798001684),(870,129660762420795607546544150),(871,210030344265807),(872,14646976032994008252434),(873,15827747808692906000451),(875,3219733),(877,3186967),(879,3252503),(880,59380205125682),(881,3350807),(884,3449113),(885,1616836251590639624),(886,1441182670104338464),(887,3547417),(888,3186971),(889,188421),(892,28454961202),(893,28253634610),(894,28723396658),(895,3514711),(897,3219749),(898,3252517),(900,3350821),(901,3186983),(903,3252519),(905,3350823),(906,3186987),(907,3219755),(909,17614096474918247351157474233877225490),(911,3514715),(912,3547451),(913,3383643),(914,3416379),(916,3449143),(918,3547447),(919,193520355319840),(920,3416411),(922,3219787),(923,1035941175671111782),(924,102266259726501),(928,102266125508775),(929,2695489),(930,25233924121),(931,10441334570166161858626),(932,3318087),(933,3318091),(935,3219781),(936,3318085),(938,3187015),(940,3252551),(941,981891382267494490),(944,6912909317),(945,3449161),(946,3481929),(947,3514697),(948,3187019),(949,873800593164091450),(951,1035934577795940454),(952,927837191354384408),(954,900826588974825544),(956,3615985224644760625177),(957,382849953691123780),(959,25502392380),(960,1612358492768493638),(961,14228742341),(963,56630687998025),(965,1053948976305422442),(967,1144020968852832382),(968,1116999371088609400),(970,1135013769598091388),(971,873798394140835894),(976,180325611806790),(977,954869784503271508),(980,15705358435),(981,9408956492909703970936),(982,1153061706769293471),(984,3023207),(986,210015244574814),(987,486442641530626098),(989,3383659),(990,3416427),(992,3481963),(994,130857655943341),(995,195720317820963),(999,3023201),(1000,1121523314298650777),(1001,1612349146650828835),(1002,227055728287799),(1003,27985199154),(1004,1121523315104096440),(1005,1135037963753324746),(1006,8121016370),(1007,1071983717927633042),(1008,923340188796805266),(1011,53881774612516),(1012,8043600154838470156311),(1016,9335011870833476837462),(1017,9371950409822120460434),(1019,3514721),(1020,1144036915261587631),(1025,1058468521871622306),(1026,1720444882952609847),(1032,13208364209366475923529),(1033,195720318378052),(1034,107603031895715890569510980),(1035,1612347497383649353),(1036,1441211807900737568),(1037,1720477324451766366),(1038,968377284984799384),(1040,12819243180),(1042,1148547112294277310),(1044,13135225823437870047300),(1046,13355929156956256485450),(1048,896345363866272971666406260810),(1050,210015244501051),(1052,1612358492768493606),(1054,111229661807623287214006296),(1056,30830375736082308503060484),(1058,1071983718196175011),(1060,131403384914083),(1062,896339319089528878440542552106),(1063,17613853160288775911932482322849480708),(1064,25301082143),(1065,777497073694332478412865028122),(1066,24482445145825900224364548),(1068,1071985916682657955),(1070,139652608213087),(1072,119861129764959),(1074,2150128559605563465813169839144966),(1076,1582141848636421320928960001998854),(1078,981902380738797652),(1080,126458199302230),(1082,126458065084500),(1084,22817710157),(1086,199018987479114),(1088,25703497778),(1090,4685914399166714798130),(1092,569483248557709473859642834972),(1094,481941791286419529),(1096,2089303612203088261587729672962052),(1098,126045163706887432245919748),(1100,945879890288338208386951086135),(1102,131405465313438),(1104,981897980142665818),(1106,195724143730791),(1108,8560329686730864517286),(1110,8560149538896874881160),(1112,8486403062558190485589),(1114,1135020367473262716),(1181,12617809977),(1182,1076488969238724799),(1183,12349366420),(1184,101167352012950),(1185,127558852591779),(1186,127558852591727),(1187,1071986469458452675),(1188,66527030607922),(1189,196271215042620),(1190,68726658080836),(1191,14462598659850004201478),(1192,1582191371073917402547305542893572),(1193,2089281327771555914135819929124868),(1194,1720444884026351671),(1195,139104127639708),(1196,4058770141607283581001),(1197,544994385696841801),(1198,2809977),(1199,195724143591522),(1200,3383607),(1201,6161757490262521077810),(1202,1541626551262151142884897198227460),(1203,14351864145614343290884),(1204,196819762864166),(1205,14499483139698522718212),(1206,1582216129875072045039775274549252),(1207,1071985916615409820),(1208,1139541013624758459),(1209,139103053766828),(1210,382846105199083528),(1211,3137877),(1212,27985092628),(1213,423386199433461828),(1214,93694961032856553415655449),(1215,3481957),(1216,20871659570),(1217,22818234453),(1218,3481959),(1219,2089303614319446410256819423412228),(1220,66527030706212),(1221,1153061708111470767),(1222,11437247068867953836070),(1223,855786745282977946),(1224,93469495549991),(1225,131404995747998),(1226,3121515),(1227,1630371791967707210),(1228,136904701427875),(1229,199018987479082),(1230,1071985917487964323),(1231,1148549312122773662),(1232,2711877),(1233,1342104578082299938),(1234,1769969080590188548),(1235,195720318345252),(1236,1603335349118509092),(1237,3383655),(1238,1121523314298765478),(1239,136901479940246),(1240,1540287703718486095),(1241,1540287703517159503),(1242,3449175),(1243,69825901346866),(1244,3137879),(1245,13209409044480025878607),(1246,3615944684552136720404),(1247,27649843256),(1248,24093073464),(1249,3383611),(1250,210562785665094),(1251,66527366152197),(1252,13208364209366475857993),(1253,544996035299770424),(1254,3088743),(1255,544996034964373574),(1256,3383679),(1257,3137913),(1258,572023680042254392),(1259,16712007896),(1260,210015244501047),(1261,3416405),(1262,1396148323836420134),(1263,2924885),(1264,3137893),(1265,27716763698),(1266,3514709),(1267,12282282134),(1268,572023680512278584),(1269,572013783833624614),(1270,210015244476478),(1271,210015244443703),(1272,22817710085),(1273,1153058408234655928),(1274,1121523864994226360),(1275,21542969404),(1276,3416445),(1277,3121529),(1278,25502392379),(1279,136901949841558),(1280,3137917),(1281,210563859578928),(1282,139100973129882),(1283,210015244476471),(1284,227057674674255),(1285,572023679236948024),(1286,195721459195940),(1287,3219739),(1288,1720444883556876367),(1289,210015244443710),(1290,15503646870),(1291,210015244378174),(1292,16711876809),(1293,3449209),(1294,2629943),(1295,3514649),(1296,25703719020),(1297,3416421),(1298,22012305413),(1299,544987237797265430),(1300,18858582072),(1301,227055460081734),(1302,140754200232119),(1303,207265190436932),(1304,3137889),(1305,2891897),(1306,382849953355268116),(1307,69825901346889),(1308,59380540809289),(1309,101167350997015),(1310,3137657),(1311,8120868941),(1312,1153061708111732943),(1313,1053944575775555645),(1314,1153061707843354831),(1315,1153061707843297487),(1316,1148521271623344282),(1317,130857454854327),(1318,1540287703718486089),(1319,196821105041446),(1320,3113085),(1321,140754200363161),(1322,196819494158374),(1323,136904768684215),(1324,196819964190790),(1325,196821105041478),(1326,193520154107936),(1327,140212620121136935216862573005727053430788),(1328,3440765),(1329,2793597),(1330,140754200232089),(1331,130857454854183),(1332,2892117),(1333,23892639749),(1334,210015244632119),(1335,190221619224602),(1336,8120868932),(1337,1720444882482847799),(1338,130857387212871),(1339,1040432681274597526),(1340,104465954169007),(1341,69827109306430),(1342,481941791554715698),(1343,66526158290964),(1344,2924665),(1345,1712331),(1346,9372067505057135509588),(1347,195720318345284),(1348,8560329682882506653832),(1349,210015244443679),(1350,7017978670444999372165796690182148),(1351,23958560836),(1352,954864287079399570),(1353,1148557009912447198),(1354,3121273),(1355,15532581896262875619353),(1356,8389410884),(1357,113261375897751),(1358,8120868884),(1359,68726725189652),(1360,25502392427),(1361,60153611234756722313873060126095933474),(1362,1603340847549161545),(1363,1441220604195168281),(1364,3088509),(1365,14315015698961427202052),(1366,130857387499718),(1367,1261038133911404552),(1368,1657393389530570825),(1369,1612420069446180962),(1370,1711563583819587691),(1371,188029843726358),(1372,860289795624386711),(1373,1144036913717919918),(1374,68726725296178),(1375,563010433741979690),(1376,195719646781476),(1377,1720444883825385527),(1378,12349374485),(1379,1441185969377484837),(1380,2547993),(1381,8389451826),(1382,93694961019345754533543961),(1383,1603340847549096009),(1384,28317832031714857941190544562782150670487830790150),(1385,616566079173746092972782928038),(1386,202317387866160),(1387,202317522370633),(1388,136901815623844),(1389,210015244632151),(1390,572025879535648827),(1391,127558852329543),(1392,210015244607575),(1393,481939041903214612),(1394,6308929609),(1395,210563725279268),(1396,1441218405373280281),(1397,11806488197316097802265),(1398,11437553315291882373142),(1399,210015244476475),(1400,195720318378020),(1401,193520355319833),(1402,188574767890526),(1403,1071983718196240547),(1404,66527702040612),(1405,17181909224),(1406,139104060407869),(1407,140754602934383),(1408,140754602025055),(1409,8560226109437798056007),(1410,986390583580000411),(1411,210015244607582),(1412,1121506818872516758),(1413,195724143591527),(1414,24696717357),(1415,193520154107984),(1416,193520154107977),(1417,22817710153),(1418,1896075923175522374),(1419,207264518987831),(1420,1540282755446349903),(1421,1540282755446136857),(1422,9334912792741924946078),(1423,139103053717676),(1424,66526158192660),(1425,3088727),(1426,25703464992),(1427,23623090201),(1428,27918057497),(1429,23019110432),(1430,51682885427225),(1431,25502916733),(1432,25300811808),(1433,544989434941472823),(1434,8120942617),(1435,81921737138232),(1436,101714825781333),(1437,90717830348898),(1438,463922444504834121),(1439,4685968450060233957431),(1440,2810167),(1441,25703391300),(1442,3449191),(1443,3137895),(1444,23623090249),(1445,1040435979809480854),(1446,1121523864994128056),(1447,104582487770191247712682005),(1448,188026622558295),(1449,11585127268431583174682),(1450,127006345199799),(1451,8120868937),(1452,3023169),(1453,210015244501023),(1454,140754200223897),(1455,995413729377616028),(1456,9150562459341049897097),(1457,614088385079247605873489002692),(1458,193520355237949),(1459,25301065787),(1460,186922681573396),(1461,196819762864198),(1462,9187446923243293974664),(1463,140754200109209),(1464,3121505),(1465,68725785460768),(1466,25636626463),(1467,136901479096343),(1468,69827109380190),(1469,25703718972),(1470,1153061708111864030),(1471,197369720045648),(1472,3137905),(1473,572017633064050761),(1474,1612349146650796070),(1475,3121511),(1476,8389599288),(1477,193520154107929),(1478,27985420396),(1479,2892119),(1480,275402814367532537542466506481567670014818725994217476),(1481,23622975513),(1482,1544791303614152742),(1483,23622918169),(1484,4058747620860099223622),(1485,1441220604396503085),(1486,1024121),(1487,3456780219553411529659257856720847195212922884),(1488,119861130461347),(1489,572013783833829449),(1490,10773362440047520178213),(1491,1612349146651091017),(1492,25300918322),(1493,210015244632123),(1494,11806416151267133292576),(1495,3481969),(1496,68726859202608),(1497,130857454854307),(1498,136904701575352),(1499,202318529019984),(1500,66527634612279),(1501,196819964190758),(1502,3449189),(1503,75263528319747960587092117),(1504,68726859595856),(1505,8389304393),(1506,3449173),(1507,828752500516855847),(1508,7464813206813130008360567620558946),(1509,1058450378654703779),(1510,69827109437531),(1511,1720444883825385566),(1512,163418362088262686699541282820),(1513,140202632265839),(1514,1148547113099706558),(1515,1724930340168327193),(1516,1044936280432214055),(1517,7822104082230603603991),(1518,1153058409375260825),(1519,127558851878983),(1520,70729171056983362311127202),(1521,855787295844130979),(1522,7416419867933875028116),(1523,1153058407294886041),(1524,128657088421972),(1525,1058450378654703791),(1526,11437233557518980358191),(1527,3121495),(1528,1540300897656692806),(1529,1148544913472209071),(1530,11437481256048577101871),(1531,140754602672223),(1532,1067481766225600674),(1533,1058450378654703789),(1534,7969898764533436194964),(1535,210562785607712),(1536,71939757236704607144108230),(1537,1062978720179642575),(1538,1071983719337287846),(1539,107605171330660042675683332),(1540,1053937981793280162),(1541,128654538793125),(1542,8539483772722273414750446920589334),(1543,562164749229097570219685734293766425067524),(1544,1148549311249539162),(1545,1148549310846885972),(1546,1148549309102055482),(1547,23623090193),(1548,1153058409308299417),(1549,1144014369366466619),(1550,7379121015682247081991),(1551,1338772741642229448518014897012740),(1552,123875410563966681466545386598760192196612),(1553,1153058408100192409),(1554,7896107292886314451095),(1555,1585318747558830101),(1556,1076477972109123778),(1557,11437553315291949621270),(1558,56631157776457),(1559,571692156758392068439240467021339339833348),(1560,28790472784),(1561,23690125380),(1562,128656283091025),(1563,2679109),(1564,968378385838825625),(1565,23624032350),(1566,968378385771577491),(1567,1153058409375523029),(1568,28253528137),(1569,1153060608599883932),(1570,24696963149),(1571,119860459299015),(1572,23623090205),(1573,231454378844210),(1574,128657222557782),(1575,1603340846676647972),(1576,136355146301539),(1577,66526762426390),(1578,69825901289545),(1579,3791242392715865111832347824879312316426928132),(1580,197370860855383),(1581,188025011888150),(1582,12212095882857438904326),(1583,3791291394540425290104393029911012724640366596),(1584,572013783364001862),(1585,188023938146383),(1586,140754468823260),(1587,1540282755445907475),(1588,1121515618521759768),(1589,1540282755445858323),(1590,9150512897751291936888),(1591,1153058408100200601),(1592,1270064574820999191),(1593,1035944471051493460),(1594,11806479191216354689049),(1595,1153060608600154331),(1596,208915598377005),(1597,6369374852115496924540640952549399),(1598,12102253106640456302616),(1599,15384854805890357084186),(1600,860289794953273506),(1601,8781695131860329087062),(1602,855785096552505507),(1603,1071983718196240559),(1604,1878052727767515162),(1605,1558297154224087069),(1606,23623090253),(1607,24696963117),(1608,28253675570),(1609,2892123),(1610,14462634706242028232770),(1611,1121527164602867913),(1612,3210093796932524212246),(1613,1585386929024385114),(1614,17047396447),(1615,10256777031044749778965),(1616,202317522116677),(1617,9777116656828877504516),(1618,12101528030949210136644),(1619,11584834534455803854867),(1620,68726725263433),(1621,3456780219553411529659257746040382752955613188),(1622,1724930340168572953),(1623,130857387475129),(1624,229255355883570),(1625,210015244607550),(1626,22951944199),(1627,195720251088969),(1628,24696963089),(1629,233653603762256),(1630,69826169782340),(1631,1720503715952058462),(1632,1896072074280755273),(1633,117661368910023),(1634,1441185969646010415),(1635,22884925490),(1636,3121467),(1637,209463274070090),(1638,209464347951184),(1639,180333329285137),(1640,927837191354376338),(1641,995415377235370130),(1642,1927017100693637863179502787624964),(1643,1148544913002586302),(1644,136901949841574),(1645,3022973),(1646,22971214052808320549519364),(1647,1148547113099509926),(1648,495455339216019529),(1649,8744810636617775857818),(1650,104466155413658),(1651,5152306508794978699555850066518087),(1652,1035945575865442501),(1653,1441255788365873184),(1654,927843789497942074),(1655,3800470679781103681558),(1656,188022595969046),(1657,117110606332057),(1658,208915598770221),(1659,25502392365),(1660,1720477324451766359),(1661,25569280050),(1662,1724175665335251888982071854546948),(1663,136903694819512),(1664,25569247257),(1665,25569132569),(1666,8707921659766498492578),(1667,75264413961638927364800678),(1668,1153061708111863998),(1669,25703465033),(1670,1720444882751512631),(1671,1751954682080706564),(1672,66524614721561),(1673,6789090951241090211863),(1674,229255489953842),(1675,229256563695666),(1676,11437553313642615029798),(1677,84628017358724685541613588),(1678,68727597793340),(1679,208915598770235),(1680,111232612872291133767958575),(1681,25636626511),(1682,186922681475101),(1683,12545227168736659046429),(1684,186922681638989),(1685,140203705229375),(1686,25300844594),(1687,1540282755446136863),(1688,8389599292),(1689,12175256455500821782597),(1690,14094870821151811035227),(1691,207263780880406),(1692,130857387614409),(1693,76473302905775407435628702),(1694,199020128329770),(1695,1076464777096978586),(1696,1540281106178695193),(1697,25569468471),(1698,119989023854011543407607812),(1699,1720444884026638391),(1700,1148547110146531482),(1701,1144045709810909342),(1702,13208364209366475989071),(1703,22971214012270425539682308),(1704,1071984270166769839),(1705,202317522083888),(1706,227057674674231),(1707,572008835561480217),(1708,1148539963388158127),(1709,1720444882751512638),(1710,1153061708312830135),(1711,22817710147),(1712,139100771614868),(1713,24482555826290342481674244),(1714,1441256888146001952),(1715,562984042308763680),(1716,106397278533238581944057888),(1717,1540300897656692758),(1718,8560194582591139020881),(1719,1720444883825385534),(1720,231455721185302),(1721,968378385771577503),(1722,25502392349),(1723,69827109281854),(1724,8120975410),(1725,1540281106178498585),(1726,188022595969094),(1727,1540287703517159497),(1728,188022327468054),(1729,193522570027088),(1730,1720444884026581023),(1731,76473229060259465408258235),(1732,16711647380),(1733,136904030257309),(1734,851282594758877330),(1735,106664910143634),(1736,572025879401291831),(1737,8121049138),(1738,1720444884026613847),(1739,207265324695632),(1740,1139541563380416668),(1741,1135028614817333420),(1742,1540282755446251587),(1743,193141617527008043445176549380),(1744,13691756731),(1745,68727597391928),(1746,122609909039255),(1747,116560581918872),(1748,23690125332),(1749,981901827359596693),(1750,66527634686008),(1751,68727597391927),(1752,767598993546580010801077567526),(1753,927841590474686518),(1754,1603350193397932105),(1755,130857454854319),(1756,8818471513222290849942),(1757,210562785697818),(1758,16711999704),(1759,130305819607204),(1760,77380661222659848177696918),(1761,112162736898212),(1762,1062978718233223331),(1763,130304745775252),(1764,139100973129898),(1765,140754200363191),(1766,837769594638147638),(1767,207264250781766),(1768,1153060606519386260),(1769,195721459228708),(1770,959367886505484441),(1771,117110337626260),(1772,534854781291855223646099546248),(1773,127558852591655),(1774,4685914397519326462002),(1775,29621892593281207156228121),(1776,8781695141206715383966),(1777,986391685037899923),(1778,128105856819350),(1779,96723400612524579241836600),(1780,117106109235257),(1781,11806416166660296114208),(1782,954864287079399575),(1783,8121049124),(1784,8781695141206782714022),(1785,71939757146614470372851874),(1786,210015244607547),(1787,8154442768665032343698),(1788,628930063954438724548272832666),(1789,206722481201238),(1790,136904768676041),(1791,1121523865061089433),(1793,23019143218),(1795,12618144960200965808201),(1796,216056987951138),(1797,16711852233),(1798,136905171460294),(1799,16711868617),(1800,127008023060646),(1801,14315164335341316472836),(1802,229255490068565),(1803,104465886814358),(1809,68726054101065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475947,get4 s2475947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc4700caa11231 0x120400e822d122a 0x1f944fc847d0906 0x27e452847f19bf6) (w 0x2aa65548dfa9c0b 0x19f44ce83fb09d1 0x19a4090814506b2 0x24446fb83030cd6)) (q (w 0x120400e834f08fe 0x1cc418e847d0906 0x2aa448c8dfb0fca 0x24646e4847d0fe2) (w 0x2aa623e87f11552 0x17dc0c58b4b1225 0x21641908915028a 0xca42f182fd060a))) (q (q (w 0x27644f6867111a6 0x120c240801d10ba 0x11f448d847f1222 0xca464e86749c33) (w 0x246432a830705fa 0x27443f289f91c32 0x246c3f88dfb0fc6 0x17823f8c47d1552)) (q (w 0xcdc4694aa9885e 0x38661fe896c9bf7 0x386e190831f00d1 0xbf4181834f0289) (w 0x387e06782a09c3b 0x3886181818d0289 0x22fa712c60f0d09 0xb1c167829f019a)))) (q (q (q (w 0x12040e6801c9c4f 0x234a714c47d0906 0x38ae194832b001e 0xb4414f80cd093d) (w 0x38ac175828911a6 0x120400e81c3041e 0x1a22716c47d0906 0x20c42482770a82)) (q (w 0x9344ab8233010e 0x387c15084a10cd6 0x11fc0e18e2d060e 0x23942418481003a) (w 0x7844694e2d88fa 0x38c60e985b71c5f 0x38b4718832b1c5d 0x1f943f1872512c2))) (q (q (w 0x2394714801d0c66 0x11f424084830fe2 0x389e23e8e269c5b 0x282a716ce291c5a) (w 0x38a423f89111c4e 0x2394716891b0662 0x199a505c47d0fe2 0x8a40094e27849a)) (q (w 0x1fc46d188e49c53 0x11f46f48a0b1232 0x161c61485888fe3 0x30a60e6829a9417) (w 0x20e26f4c5bf1229 0x2592354c5f70d52 0xa3c1488311061e 0x2fca187c2f305de))))) (q (q (q (q (w 0x92c119431186a2 0x25960e1829b1073 0x38b61cc8c33161d 0x199c33285070015) (w 0x127c0f0803e9c5f 0x38ce16788c49c63 0x38d616782cb116d 0x295a71bc2d11b7d)) (q (w 0x38ee2ca8e39899e 0x1dba5fdc31f17f5 0x1d023b7c48b091a 0x284a71ec5bb0f8a) (w 0x32414e4b6596ca 0x34de69b86309c7f 0x3906306860f1535 0x390e0f883510579))) (q (q (w 0x29e222bc4570791 0x18243444e4585a2 0x82412782869c8f 0xc1c151424f8416) (w 0xc344fb8c749c93 0x392e348868693ef 0x72726c30b10a9 0x393e00a80110026)) (q (w 0x1f2728c2d116a9 0xd4c5a584870912 0x181454d4e5381ee 0x121c3c74e558c0e) (w 0x543c74e578912 0xf142c64e598022 0x396e3ac86bc878b 0x35ca72ec89d0b11)))) (q (q (q (w 0xf1401e4d7386a6 0x35cc1628c3d1c82 0x35ce07b8e40987b 0x397e1a980ef0585) (w 0x37c2730c1e91c21 0x3cc1624df18c1a 0xd4c00a40f386a6 0x7941624e6386a2)) (q (w 0x332666482ec9ccb 0xb1461e84c11089 0x1e0c1f944c183e2 0x30860948c20987b) (w 0x353e0d281a71a9d 0x278a733c1d10545 0x7342354e698522 0x39ae2e58af888d7))) (q (q (w 0x396253ec55d14f9 0x5f40854e598026 0x2eea0cfc19f0a9a 0x155c37049c19382) (w 0x2cc07e4e6d8b7e 0x62c18240fd8316 0x254c1594e6f8322 0xc8619080689ce3)) (q (w 0xe8c21883e108cd 0x70a739c47f074a 0x13fc17d829b03f2 0x14dc23f81cd0f06) (w 0x13fc23f87829ceb 0x39d629b8e7505ee 0xbde27f82f70cd5 0xbdc2048e1b0cd5)))))) (q (q (q (q (q (w 0x240c4a689148813 0x39e62ca83a29cef 0x24ba73dc6b91229 0x20a273eca71129a) (w 0x1df44e8897f0cea 0x32f448448298eee 0x32f44984e7f921e 0xb740684e819272)) (q (w 0x15ca741c29b0542 0x2b6c4874e858b96 0x3a143d38a8f13a2 0x37bc4984e779cee) (w 0x71473b89351d0b 0x178c30885830386 0x102427f8e7305f6 0x1e0c00d84851b8a))) (q (q (w 0x39fa204c38d1cea 0x1992739ce811cfa 0x14447398e778d1e 0xe343c18dc50812) (w 0x27842b544099cea 0x147448b4e738cea 0x102623f84089cff 0x3a066e2861108cd)) (q (w 0x3a1e497894d1215 0x2b82744c493121d 0x3a224e9c63113a6 0x172c19488291ce6) (w 0x2b82414c7a90a22 0x24c42df856b13c2 0x20a42b489391232 0x163c74085330f52)))) (q (q (q (w 0xe8c2188dc507c2 0x6c1c683a50f06 0x24b2204c4091cea 0x14ce4808933111a) (w 0x246a414c83d1189 0x147448945338a66 0x24e428e8918907b 0x39ce16f829a93c3)) (q (w 0x1022614c2df1851 0x29c4487440988fe 0x242a740c9371ceb 0x286c745c6310926) (w 0x3a3633a8809178a 0xd6c747c53709fd 0xe943c180650286 0x21c042801b002e))) (q (q (w 0x157448344098812 0x15742be4e919212 0x205c3d88ab09d27 0x2ac635c89308f63) (w 0x50a204c47f0811 0x21c1ad4e9582ae 0xd440094e97810a 0x9dc0e14e9986a6)) (q (w 0x13fa74dc013097e 0x3a6c74ec195031a 0x10262048783039a 0x3a6e13f82770b69) (w 0x19d433985ed1079 0x3a8671a86329d3f 0x3a8e2e585bf1261 0x3a961a6834f0025))))) (q (q (q (q (w 0x1022753c2270385 0x2ef46e9440988fe 0x3aae34686489d53 0x3ab61f083810745) (w 0x3abe0328067064d 0x1fa34ac6951261 0x24d2758c48b091a 0x2bc74a4e879d0e)) (q (w 0x3ace33f86649d2b 0x3ac275ac6b91265 0x155c7114eb78812 0x243c49989011272) (w 0x443f083a49d73 0x2a3c30947e1802a 0x1a043d1878b0b1a 0x5400884bf116a))) (q (q (w 0x202547ce8f09fe 0x2a3a75dc48b091a 0x1e0c75d838d0fc2 0x1e0c74e8ead06b6) (w 0x1f8475984fe951f 0xd6c3c18e9d1d76 0x3a742048eb7151e 0x165463647e18f06)) (q (w 0x20544bf87eb0c62 0x22d41d1878b0b8e 0xe3475d80150022 0x1e3a40ac7831d3a) (w 0x12343b7879506be 0x3adc2048814951f 0x121424687f2902b 0x199433f84090916)))) (q (q (q (w 0x1f843c1881505ee 0x1f8616e829c85ef 0x20564758dad11d9 0xf22759c0b301f1) (w 0xbda1c0c3e10702 0x74473942f788fe 0x3ade043835487c3 0x3af64728b1b1171)) (q (w 0x23a2084c109103d 0x185c2634ebf8bda 0x1e4453d878e9d83 0x2d1e5a38d6e8f1f) (w 0x3412761c27f0b65 0x1e0c00a83a500ce 0x1e0c74e8ec31d76 0x24d41af89289d87))) (q (q (w 0x11fc7614ec5926e 0x1f2761c40905ee 0xbec2dc4ec7891a 0x251c03f4ec989fe) (w 0x163c30c494784fe 0xe8c040878f1d97 0x1a0423280150a22 0x123476489470b66)) (q (w 0x102419487831d3a 0xbde23f8ec305ee 0xba204cda10541 0xa24370478f8916) (w 0x27943f58e8a928f 0xbda745c7af12fe 0x28b217bc47f0f1e 0xb4c14f478f8d1a))))))) (q (q (q (q (q (q (w 0x3b2653888e29d87 0x24aa766c27f0d05 0x24c447f8919102e 0x239406e88b89d9f) (w 0x3b4e168829e9da3 0x59e0b281670541 0xa8414d82d301a1 0x3b5e0c88a9a9dab)) (q (w 0x300629b86091801 0x24ba76cc2250b71 0x3b6e7458a710d72 0x3a2c76d86b91211) (w 0x17b42f389269d17 0x19545508a429db7 0x214e42988d89dbb 0x369276fc501005d))) (q (q (w 0xcc44754ee185a6 0x3b9619888ee9dc7 0x3b9e477833d11b9 0x4466884b10589) (w 0xf40f58a9a99a3 0x284a774c2bf057a 0xaf2775c9151dc6 0x2372770c2c51dc2)) (q (w 0x293447f4eed8656 0xa82777c9191256 0x70403e4ef19d2a 0x4f60c5813d058a) (w 0x16d2779c2230b71 0xcdc4664ef59c52 0x3be634886849def 0x242277dc1d10535)))) (q (q (q (w 0x288c55888131cfa 0x39f674386310fca 0x79e30781e70b19 0xaf416282d71d65) (w 0x39f2668ccd103ca 0xe3423f8e7d9d46 0x3bf604186189d67 0x87a77fc1cb0385)) (q (w 0x9e42dc421f8c16 0x119427f4f018b66 0x3b9a781c1431c52 0x1f8c4e88673173a) (w 0xcf47464f058c62 0x3c144768e7f11b6 0x4f427f4e819d02 0x11fc3018e811dc2))) (q (q (w 0x392a740c5e3090a 0x21474086190a72 0x3c0468281c11e06 0x19403385b30b72) (w 0x123401783a50f06 0xbdc1c68eb308fe 0x2a1c0d38d689d03 0x35a671a88d7116e)) (q (w 0x2332056c0ad0079 0x1f8c7504e8d9d7a 0x3af6005866a9d67 0x21143ef4f01881e) (w 0xa243eb4f05898e 0x288c3d48d691e0f 0x34c08c8de51d1a 0x1fdc3578e7b095a))))) (q (q (q (q (w 0x1fb43f78a230952 0x35a631887e50fc6 0x1b84746c28911b5 0x24bc3d585bf1c8a) (w 0x3ba46ec4f0991da 0x3c246b480d1052e 0x19ec0d48f050f52 0x121417b838d0a6e)) (q (w 0x19ac18386651d5a 0x14441d183eb07d2 0xe94032814309fe 0x11fc3c18edf091a) (w 0x3b7c332868f1d02 0x3c0c68241439d02 0x3b7c0a185b30b72 0x1943c1848d1d02))) (q (q (w 0x50e23f83a500ce 0x2624178859d10a5 0x18ac4c442978e4a 0x155c2df894685e3) (w 0x1676476892f11b6 0x288c17882970ae5 0x18c471a87e5102a 0xa5414c811f0b3a)) (q (w 0x160c5a581c3038a 0x4840c1818b0c2a 0xe3429c84ff0d12 0x19ac183878305ee) (w 0x8cc04283eb07d2 0x1f473b808300ce 0x11fc1d283a30286 0x8ce7408edf091a)))) (q (q (q (w 0x1f9214bc32b11a1 0x234214cc63118fe 0x3b2414c828914e2 0x25f4394873285e3) (w 0x236c144832b05d2 0xbc44768917118e 0x4f410182c705ba 0x14e427f82510242)) (q (w 0xc1c24282f7071a 0x3b7c1d183eb0cd6 0x123403e81c1041e 0x1e0c11985b90e72) (w 0x50c0418e8108fe 0x3a0476f86650d1e 0x8ce4248eb08287 0x241c4818a4d11e5))) (q (q (w 0xbde14486ba85e3 0x235a1d2c1eb0589 0x235a1f4c8cf194a 0xfa21f5c8cf149a) (w 0xfa646788d308ea 0x167623a83af0ef5 0x90631382410c45 0xb1425883a5007d)) (q (w 0x245458d88c48ef7 0x244c58d88c29093 0x251e168829a90a7 0x13fa4c4c51d11c9) (w 0x39fc49b4c7f8316 0x31fe0c98c7e994b 0x23c2682c33111d1 0x2cc01e4c1b9836)))))) (q (q (q (q (q (w 0x1dee246877a8167 0x34126b4c5c10c49 0x2a6c1614e778bee 0x39dc7714e7f8962) (w 0xcc44704e778cea 0x3ab628e8a4c9d03 0x18c2764c0ef1535 0xb840684b6796ce)) (q (w 0x239276fc2a10536 0x238447488e30b3a 0x50e73c81428b3b 0x50a73cc32b11ad) (w 0x155454c414388fe 0x3c260f882bc9e07 0x4a3fcc0870ff1 0x25344934ea79d4e))) (q (q (w 0xcdc46d4f0b920e 0x184e4a586129e1b 0x1e522b9c1c50ae5 0x39f24a5c791173a) (w 0x15a41c6894b1b8a 0x16540a18783091a 0x3a9a017c02f0746 0xba0a1c1cd03c6)) (q (w 0x8b4182402f88fe 0x39f63de85a49297 0x3b0224ec0dd0939 0x3a9e03f808100fa) (w 0x3b0623084650b19 0x280e58385e71405 0x2362787c13f0609 0x184c49a4f11866e)))) (q (q (q (w 0xbe42dc4613925e 0x3c4e62c881085f3 0x24cc47d89151db6 0x276446c4f15924e) (w 0x338278ccb071e2f 0x16fc78dc5570bce 0x39de73b86709e3b 0x24c26c6cd8d1de1)) (q (w 0x3c6c4864ef18aae 0x3c6e751893111fe 0x2d22017c48b005d 0xf42614f1f8fee) (w 0x3bb44774f218082 0x1e2c2ae8f129ddb 0x1cdc7278edb0eea 0xf342338e590026))) (q (q (w 0x11d447943cd8c22 0x3c4e03f86148c23 0x2332791c4f519c9 0x23ac47888e91586) (w 0x3c961988c1a9587 0x2402793cbbd0f39 0x1e044974d539aa6 0x9dc1184f299252)) (q (w 0x143a795c2ff0606 0x44636450f80ce 0x3cb6510867298db 0x104c2da827d0c31) (w 0x18666e2822d0386 0x3cbe47f83af1231 0x339418c81411da9 0x3c3449b4f3180c6))))) (q (q (q (q (w 0x3cce76d86729e1b 0x31f265dc4751975 0x2d143c04c7d8d6e 0x1e06222844f0f9a) (w 0xf279ac55f0af5 0x1f0440540ed81da 0x2b0e5d58ac29e6f 0x238a79ccc350c45)) (q (w 0x27e455a4f3b9756 0x112c6994ab59446 0x3cfe0d285529e7b 0x3d061cd85d30ad5) (w 0x16027a1c40f0879 0x1a27a2c039006e 0x35d44b54f47844a 0x3d262908523129e))) (q (q (w 0x3d2e049808f0aa5 0xbfc17e81391e8d 0x3d1c5fd83209e8f 0x3d1e221857a8643) (w 0x3d36047809106d9 0x31b27a7c1a10a9d 0x245a7a8c349068e 0x2c9c4634f53890a)) (q (w 0x3d5e4fe876a9eab 0x23a27acc9fd11c1 0x1141ef4f5b93fa 0x226c1d783dc9ebb) (w 0x23d2046c093011a 0x69c0604f5f8a3a 0x3c0678085b29ec3 0x13fa7b1c01701a1)))) (q (q (q (w 0x9dc17f4b05960a 0x3d9e2078da09ecb 0x39d232cc5bd0cb1 0x259a73ac9010732) (w 0xd7c48c4e699cd2 0x3dae1af890c9ed3 0x57e0ae815f0539 0xca419b800f11b9)) (q (w 0x293c0e985ed0ce6 0x1fac3f1898513a2 0x24aa7b6c35f0c62 0x3db67628f6d173a) (w 0x254a7b7c22d0385 0x12347184f71801a 0x2de44954e318916 0x1dfc05c8e4896f3))) (q (q (w 0x27e423f890f092a 0x39ac3f281c513b6 0x24e476282dd0c62 0x39267b6892d0aaa) (w 0x2e447b9c2d111bd 0x2e4183851f0546 0x12544dd877f166a 0x212c4598d751e82)) (q (w 0x155473581c51106 0x1fac4c28baf13b6 0x33d43f184a912c2 0x288c4fc85cb059e) (w 0x243a67ac6310fca 0x121448d8cf508fe 0x24b47628e491196 0x319267acf6d1272)))))))) (q (q (q (q (q (q (q (w 0xca46e44c7798ee 0x27447998ac31c93 0x251c1268ea10fc6 0x25cc00581d10cce) (w 0x39ae63b8edb0a06 0x1f847b6c0c912ad 0x3dde18e85691eeb 0x70a7bacf750cd5)) (q (w 0x55c06c84ff0b62 0xa6c15081f9018a 0x122c0328ebd064a 0x1f8c4e88ac2818b) (w 0x74431889471b86 0x2b0e28189730016 0x262673b8bab1311 0xc7431887e313a2))) (q (q (w 0x31dc16e8ac30cd2 0x19a418e89889587 0x18c43f189d11cd6 0x1a3c63b8edb1586) (w 0x31da4c4ccf5090a 0x2c77d4ac38d1e 0x33d416e850312e6 0x3de634786689cd7)) (q (w 0x2ef45a28baf1791 0x23b45d588091016 0x16fc7358f79063a 0x155467a8ac3125e) (w 0xb744c489290bda 0x33d25e4c5970092 0x1d2c3834ac39586 0x110c3a5c1c91a66)))) (q (q (q (w 0x168c3118421158e 0x15ac2b68f290fa6 0x2d143de8baf0d5e 0x201c405880f177a) (w 0x3c341648d6f1012 0x24a42f6855511b6 0x38c2735c92f0b7e 0x39ac1688f29890a)) (q (w 0x2f2446384df1586 0x29b446649899312 0x155457c4a6d9756 0x2b6e56d89029587) (w 0x2f262818e1b0ccd 0x19a24c8c20f1321 0x255c2828e6b92e2 0x147c07286cc9ef3))) (q (q (w 0xed4091819b066a 0x259c36286c103ba 0x1c04383870b0eaa 0xa1423681af0392) (w 0x2dac4b483950506 0x3ad42e486250c46 0x37bc5118baf130a 0x18c43f287eb0fda)) (q (w 0x212c459847f121e 0x17942df89371106 0xf443478c771266 0x26244968cf50b2e) (w 0x186c0b9894e8247 0x97c31241738be2 0x26145d785f11776 0x97e59a87708337))))) (q (q (q (q (w 0x3a9400a80110f45 0x2d9c3b546cd869e 0x24644fe88e48e17 0x2d9e29a86829313) (w 0x1fa67acf5911fd 0x346a7acc34d10b2 0x231446c8f7b834e 0x3dfe1a988b49efb)) (q (w 0x3b727c0c3510d09 0x2e9c4794f83952a 0x24527c2c9071206 0xabc4f14f7d9efa) (w 0x178c0164f878b02 0x228c04688929f13 0x23ac58b88d8811b 0x147c4a94f8b8c62))) (q (q (w 0x2c5658a87fa9f1b 0x3e3e032843b1609 0x1f5647787d511b9 0x1892389c7130ee5) (w 0x49c2e78af9047a 0x61c0c8811c824f 0x25bc12583269f23 0x39fc0778de49f27)) (q (w 0x32ae1448caa9bcb 0xecc73fc3b1130d 0x1f6e20987da9f2b 0x3e5e34886830245) (w 0x3dfe343827f1efd 0xa940ee87131a65 0x1f540cd87c70b46 0x182475189311562)))) (q (q (q (w 0x178c5dd84df087e 0x253a389c555130a 0x261c256851f024e 0x121448c83b30762) (w 0x237414487d303b6 0x2eec2bd87131efe 0x12a428685e3188a 0x288c3de8baf130a)) (q (w 0x1f943f587e30fde 0x155423f890d0c62 0x21fc457892b11de 0x1a440918b9d108e) (w 0x1c4e5c38bba824f 0x20b27ccc4130f89 0xd4c725482d8aba 0x23944ad88ea9f37))) (q (q (w 0x18527cec8e911c2 0x18527cfc0850106 0x363411984ff08be 0x3e8e16980f89f43) (w 0x25cc33081d1128d 0x3e9e2aa89489f4b 0xcac6d94fa991d2 0x25cc27987c49f57)) (q (w 0x3640e680c49f5b 0x12347d68f0112ae 0x1c6a7d7c1270916 0xd9c1b4825d02da) (w 0x1ce41258e828e37 0x141427985d90b72 0x3ec623f848d12e6 0x12141688de51c61)))))) (q (q (q (q (q (w 0x76c00688909c63 0x2eec2bd816b035a 0x33b4472876b119a 0x209c474888f182a) (w 0x103c5824c158bc6 0x34ec3358ebd064a 0x26ec62f4fb38026 0xcac71588d710b6)) (q (w 0x23444458241065a 0xa64315828905de 0x80c16382dd0212 0xfb4090820f0e82) (w 0x3d0c27f85b908d2 0xc1c1918251081e 0x255c741802f1d7a 0x1f40d681cd018a))) (q (q (w 0x38c460a8fb302d6 0x287c7d88c770cfa 0x1c945d789850952 0x1fac3f187ed13b6) (w 0x121424686310fca 0x165c093848b08fe 0x3ebc30586090bc6 0x56403442998246)) (q (w 0xd4c3444c1584aa 0x3e2e3d48f8a9c57 0x3ada7d7c3510d11 0x147c2564eb7810a) (w 0x25a44dd8c5f130e 0xe542f287d30336 0x23ac46688e50b7e 0x217c474888f11c6)))) (q (q (q (w 0x1f944ed80270f52 0x1f8c25487eb130a 0x3dec45c4fb18c62 0x244a7bdc8cd11ca) (w 0x3ed643e8fb38bca 0x3a0a7dbc2cb11b1 0x25cc28281d10646 0x7340f089649f73)) (q (w 0x25967d78d8f05a2 0x1ae41658ac71f61 0x288c47588cd1bde 0x18c43f786af0fca) (w 0x266c0e689909b1f 0x235c35f85e512d2 0x363c7c587d70512 0x1ea4344832912ca))) (q (q (w 0x26143f287bd0916 0x121424686310fd6 0x3aec7894d8f88fe 0x3e82789c48d0916) (w 0x3e7c7898f8b839a 0x123423f8fb91b1e 0x49e14c81270246 0x231214cc1a71189)) (q (w 0x2ec26c7c91512fa 0x1bea7d0c2830be2 0x3ee646d8fb18512 0xc3468f832b1991) (w 0x3144ab4cc98512 0x3eb43c88f01039a 0x49c7cb848b091a 0x1c2638481c89f2f))))) (q (q (q (q (w 0x11043a54fbb8ee6 0x2834311882d0842 0x2ef45d787c10432 0x1ff430986a1050a) (w 0x347c1868bb10ff6 0x24a42f28555126a 0x1f22309c92f0b7e 0x3a0a350c6250f76)) (q (w 0x25cc28286610396 0x15f44c8899a8e97 0x1f5c37c87b30f82 0x25940e688db0512) (w 0x48c245848d0f22 0x24a42f288ed0aaa 0x25960938f97125e 0x347c3fd8f9b1f71))) (q (q (w 0x155447689350b96 0x182c3048c6d1252 0x264609389650246 0x25cc27985d91de5) (w 0x231c394897c9763 0xba416382dd0e66 0x83c0e081210406 0x3d0c2dc84ff07da)) (q (w 0x944144832b081e 0x236c0178ebd060e 0x31471889571d06 0x2ec463b81cd0cfa) (w 0x121424689170f22 0x182c4c8848b08fe 0x165c47681230c12 0x389a017c12712ca)))) (q (q (q (w 0xd540f08eff1072 0x1d2c0e586870466 0x3e2c246847f12e6 0x3e7c309848d1e26) (w 0x23b409184df005e 0x243a017c965024e 0x2452062c9090bee 0xfa093c91b0bee)) (q (w 0x7144de41cb837a 0xe6414e829b0172 0x17de0e28ac487db 0x2ef45e28a0d092a) (w 0x2f1a309ca510ff6 0x295456a81c50086 0x2d145d78a0d07ba 0x1fec3fe8bbd0ec6))) (q (q (w 0x11d42e583af1a3e 0x2596309874b91e6 0x23d448185cb00f5 0x16724b2c2df12ca) (w 0x259447188e10732 0x23fa2cec02f0b2a 0x16544b2c9190f0e 0x1676017859d121a)) (q (w 0x16724c8c35f11e1 0xe64480459d890a 0xf44d749bd921e 0x26d47568902958b) (w 0xca45a38968978f 0x2d1e4d789ff03a6 0x240a375c6eb0af5 0x1ec648488f30f62))))))) (q (q (q (q (q (q (w 0x24ca713c4c50f1d 0x24f2718cedb0bca 0x3ab634386831d6e 0x17822cec47f0b39) (w 0x21477e4eff8876 0x3c4e2f689389dfb 0x24aa3a5c74b11c5 0x165447c89071786)) (q (w 0x167623f802f0b3a 0x3e2e4048bbd134d 0x2e9a7cbce9d1609 0x3d0c75e4c5998b2) (w 0x175c5858e369e87 0x21c23c8f430b7a 0x26bc66c819106b6 0x2ef45a2857d03a6))) (q (q (w 0x3e942f68bab1012 0x3e5a585c55518ee 0x2c19289ff081e 0x11d464c83ed01a6) (w 0x24044878399075e 0x2cf21f6c5551236 0x239447188e10a3a 0x16541f68b0b1933)) (q (w 0xbc63b8fa505be 0x165424583a30b3a 0x243a1f6c485005e 0x23d2585c90119c2) (w 0x3e1465b8f5f095a 0x20245de89b5168a 0x2d1c0698c991756 0x1ea478a85bf1616)))) (q (q (q (w 0x12141f68b0b9c62 0xfa21f6c02f0b2a 0xfa63b183991f62 0x233c78acf950959) (w 0x3ac1f48f5f11ea 0x2347c2857b0afa 0x2ef43b189b5168a 0x17b42aa8bab1012)) (q (w 0x239462c88e0811b 0x243a046c5ed011a 0x23448d89010f0e 0x66408b88c287d3) (w 0x2e402180d30206 0x125c1ef8c5b0aa2 0x2f143b189b50fee 0xe6423a8809101a))) (q (q (w 0x23e4489883d1d3e 0x24b41988595090a 0xb541f688e9120e 0x10c6894103805e) (w 0xfb662d85510172 0x1fdc24b83df10a6 0x20345e28763136a 0xe6423a8a131012)) (q (w 0x23e4489883d067a 0x23a4483892d11ae 0x165416f848507d2 0x124a081c02f0206) (w 0xfb41ef4c59998e 0x1d8c4da87f7092e 0x95c33343ed978a 0x1d8e28189730016))))) (q (q (q (q (w 0x1a1c33283591f2d 0x251c7564cc78d16 0x331c28187630016 0x2a4c63b893d08be) (w 0xbc663c68b0d0e 0x3162017c1030b3a 0x11fc01741038732 0x40e2aa8102805f)) (q (w 0x192a2cec9830539 0x3ab62668d1385c6 0x3e16057815701a1 0x122c24f81cb1521) (w 0x954034449f891a 0xa7c7578c149f2b 0x192a60acf85053a 0x12345484f9789aa))) (q (q (w 0x1fec5de8a0d038a 0x241c18685cb0ca6 0x32443fd4f9b91c6 0x3e6e3098f9a9f63) (w 0x2da64d485f716d1 0x1a5c08586b5008d 0xe54146828b0dd2 0x294454c8abd0ff6)) (q (w 0x3740d3807b0aaa 0x172c42f88270592 0x2d3424f407b91ca 0x2a9c23a88d711f2) (w 0x20043fb86af0aa6 0x294446181a70ffe 0x1ad60178f9b11d2 0x1334483874b1205)))) (q (q (q (w 0x3e6e017864b09aa 0x3e6c3098bc311f1 0xbc32586b509aa 0x13544b2461385be) (w 0x328a35ac92b099a 0xda469380470612 0x287c39f88790216 0x1c9c395872913b6)) (q (w 0x25f406e83d11947 0x22bc423891912ca 0xcac144892b034e 0x127c46e49658592) (w 0x1ad4464848512ca 0x2434477802f0c96 0x2b32309c2df0c26 0x243a566c2890592))) (q (q (w 0x28745664f6b9ed6 0x240c46888bd18ea 0xa5c46888bd0592 0x31d619588b6943b) (w 0x240a7cdceb70d11 0x1bc40984bdb97b6 0x331e66386129f73 0x2bea7dec5bf19c1)) (q (w 0x1e1c4804fbf805e 0x3f06487891b125a 0x230c45b8e7f1775 0x12ac158846d034e) (w 0x316c6c18c170a9a 0x20245a289b50a3a 0x39fe5d5880d0fee 0x25ca24fc2d5093d)))))) (q (q (q (q (q (w 0x8221f0c66107c2 0xf843094fc383a2 0x3e5c1f443e19f7e 0x10bc2ef4fbf85c2) (w 0xa244c08acc9f8b 0x246c47888cb11be 0x13fc7c28d889f8f 0x184c1f0866b1f8a)) (q (w 0x22f456688d09f93 0x66c4a74fcb9206 0x236434b85310b7e 0xa241478291116e) (w 0x26d41d983b10df6 0x296c01c8bbd01d6 0xb2457540eb968a 0x3aa298c8d3117e))) (q (q (w 0x235a075cbaf1972 0x3ac41e8fcd90a6 0x3f24183853101d7 0x202c40789b50d5e) (w 0x3f1c76d8bab1012 0x2b82298ccc70f52 0x2334475851d17ae 0x3aa7e4c8e51172)) (q (w 0xb7c5ec40eb936a 0x202c0758913149e 0x94c5d58809168a 0x14c40338ebd04ae) (w 0xbc7e38edb1f92 0x184c66387a907c2 0x339a075c485093e 0x29f41c684d50092)))) (q (q (q (w 0x246c2df86e107d2 0xa2449689330aba 0x3aa129c8f111be 0xf860178cc71f7e) (w 0x201c298c7a90fad 0x23a446b8bab0512 0xbc1298edb07c2 0x12e2129ccc701d6)) (q (w 0x147c3e68d530506 0x14cc3758b450a36 0x15741d7881708ea 0x22cc49989010bca) (w 0xf8648d892d1106 0x241c4938fbd11f1 0xf8476d87a91616 0x94c16d864b09aa))) (q (q (w 0x3ac07f8cc7005e 0x3ae01780eb1d5a 0x2b3416480dd1945 0x212c4788c1b11be) (w 0x127c129c1a71166 0x331c465890f1236 0x12e61708f9687c3 0x3f0401783d107c2)) (q (w 0x17b473f43e1998e 0x234c1448c908a67 0x17b45d588090a66 0x20244da88528a67) (w 0x14cc74f883d11ae 0x2f5c6a346eb9e4a 0x22e446685ed0a3a 0x127c37588e911ca))))) (q (q (q (q (w 0x12e41f08cc70c5e 0x127c3754b0b805e 0x127e66383e10c5e 0x103c582808508f1) (w 0x197c00583251e86 0x3e942458f750746 0x31dc64c849f011a 0x184c07583e11616)) (q (w 0x20241f6880c811b 0x11d474f839905c2 0x341441e88f9093e 0x23447489071226) (w 0x2eaa046c3e11616 0x121404640eb9462 0xf8628e8bce811b 0xfb62fd81db1d25))) (q (q (w 0x127e19c85ff0cf1 0x1b4c255851b080d 0x17bc4a744078dfe 0x17c4014857c8c27) (w 0x17c40eb857c8da7 0x28c60d0854c83af 0xd441274b058a3e 0x18a2585c3f103c2)) (q (w 0x8f412286ed0a92 0x189c2a4836c8ddb 0x317c196828317af 0x276c635851f02e6) (w 0x12a43f58baf0fca 0x1abc3f687f70fc6 0x173c00186310fde 0x253c0eb896697b3)))) (q (q (q (w 0xaa62fc96b1556 0xe0c215402b84b2 0x10ae25e8da48707 0x104225ec41d1a65) (w 0x107479e4411810e 0x32661728f249923 0x38c2651c4a70fe1 0x182c7ac4cc78aea)) (q (w 0x33e61728cf899cf 0x1dea682c0131a75 0x15840eb477b8916 0x34ce0338dd083af) (w 0x353a260c60f0981 0x63409e40218042 0x301e0128c06827b 0x3792630c3b318c1))) (q (q (w 0x8c0bb4d3b85ba 0x5de0128b908047 0xad407280e31ce1 0x3a6c2178c469723) (w 0x163426382770b76 0x291c341853d097e 0x2d9e3018b671a12 0x82260c3510981)) (q (w 0x391469d4021811e 0x122c24687909a77 0x353e1d886ba9a8f 0x19226a9c5951b95) (w 0x369616c8d5309b2 0x1f226e8c5e51211 0x17942df86231456 0x38c600987a29bcb))))))))) (q (q (q (q (q (q (q (q (w 0x1dd2738cb3d119d 0x39fe00880150026 0x2c22792c5e51f79 0x11642a381930312) (w 0x62626a80490b2a 0x116600880151c61 0x38c64658b1b11bd 0x39fa500ca011009)) (q (w 0x26444774f3d967a 0x21f42e484029323 0x3d6626a8a189e87 0xb743a54f97943a) (w 0x1d2e4818a1d1f2e 0x28761a88c851d61 0x11643a58c8585aa 0x1d2e04685390a6e))) (q (q (w 0x23cc30883af1bc9 0x165457d4de59206 0x31dc4848de51f2f 0x14443a5890d0d16) (w 0x624375474b811a 0x20d44048bc711e6 0x33625e3c90f0a22 0x14444f58bc703a6)) (q (w 0x1fe455d890f0662 0x26ba3a5c08d0e96 0x27f25e3ca9b0962 0xa246f2c9e30fea) (w 0x22dc68089fc9f7f 0x3efe50c84d51f7e 0x1aec3fa83af19e9 0x30b44674cf593c6)))) (q (q (q (w 0x2d2267accf50512 0x33d447a898916e2 0x25944644cf59f7e 0x17724b2ca1909aa) (w 0x2b342f780450342 0x1e745cc83dd0aa2 0xebc23a87650e5a 0x23fc3c4878d136a)) (q (w 0x237412d89651dde 0x2464457887f116a 0x1b5406045dd99ea 0x15344b381a712cb) (w 0x3674148828f1892 0x27c42498495196a 0x2f144da86fb0fee 0x33d64fe87fb0ffe))) (q (q (w 0x2cbe4fc8b2f0b39 0x144467a4eef93b6 0x32147274fbf811a 0x14dc29c85dd1f7e) (w 0x22d27dfc08d0a22 0x14442ee8fbf190a 0x177604685390a6e 0x2d0658d8b411599)) (q (w 0x12b4642c98712d1 0x353c1d987850f66 0x23ec1448a7d0fae 0x2cf473888931056) (w 0x31dc16f86470b2a 0x3c947cb88f494fb 0x29f653e8c77122a 0x369469d83511e79))))) (q (q (q (q (w 0x29f43458dcb1aa6 0x144429b85390d16 0x36961a88e449a77 0x1a2c53e8d3b1c9e) (w 0x144429b85390bba 0x94c46545dd811a 0xfa41e881890a66 0x94e046874b0bba)) (q (w 0x246c375818907d1 0x1d2c2ee808d04a6 0x94e6b888088313 0x27fc0c98ebb1535) (w 0x1fe455d82d907e2 0x1d2c0c485dd011a 0x23bc03d88b88313 0x3e5c50c868b09aa))) (q (q (w 0x23944718b3d11c2 0x1ee466808d0a22 0xecc1d889870af9 0x26d45a28c5b0956) (w 0x17b419b86791012 0x1444466807b11e2 0x23944478827011a 0x14e450e8cec80f7)) (q (w 0xfa616a808d0a6e 0x316c3c48985149d 0x33644ff81d301a6 0xfa43fc88f11576) (w 0x2340c488e500f6 0x16fc3db88f880f7 0x31dc532892709aa 0x33d4461892b0d16)))) (q (q (q (w 0x244c46b82891682 0x14dc29c87371b4a 0x241c474808d0a22 0x27fc78388d68313) (w 0x201c4da8c5b01a6 0x24b455d88351012 0x244c47481890ff2 0x1ee046851100f6)) (q (w 0x6263458c770f51 0x21a21f4c55500f5 0x153404f846d034e 0x12b46248b050a96) (w 0x2f144da87f7092a 0x24ac7ad87fb0ffe 0x96c0c488a310e6 0x144429b85390e6e))) (q (q (w 0x1bd41848c7a8313 0x156c687869b1556 0xdec4ff88d701c6 0x12ac25a8c4901a6) (w 0x26d439287f718b6 0x20d44048807101a 0x6243fc892d1576 0x20ec451891311d2)) (q (w 0x1ec1f48873120e 0x1ee046851109be 0xe5434b8fa1129d 0x1bec2498291051e) (w 0x146c28f87fb178a 0x210c1868cf513fa 0x245c494887b1156 0x23603d890b11da)))))) (q (q (q (q (q (w 0x17c44d381c71121 0x261c62f8bbb0b9e 0x12b462480e501c6 0x25fc4c283b310f2) (w 0x1aec4f286ff0fee 0xa2437e86f91a9e 0x12b451d89688313 0x1bf437c86ff130a)) (q (w 0x31247b0854c87d3 0x2f143fb84950a67 0x12f443e87bf0f86 0x1a6c36a876d1d16) (w 0xfa4148828f12ce 0x2e641d983b105a2 0x62446d892f0bca 0x245c42188ab10f6))) (q (q (w 0x115471e43e99216 0xd4c33e84b11802 0x34c16082bf04f6 0x1aec37f83a7095a) (w 0x7346a344558dfa 0x125405c85dd853e 0xec40d38c1e8dd7 0x12b42558b050a9a)) (q (w 0x1ddc4ed84a90f36 0x21ec421890b0dd6 0x1d2e476828f0522 0x1ede6a3835307e1) (w 0x104c3c88e991dd1 0x1edc74a84ff091a 0x11522eec48b0bba 0xb4463b88db0e96)))) (q (q (q (w 0x21ec0c488db07d2 0x24d448b88431156 0x24a4476890b011a 0x1baa0c4c4df00f6) (w 0x1cb456688c705ba 0xa2437e862d13ca 0x3d0a1f4c8ed11b6 0x25fc3e0819b18ba)) (q (w 0x1baa22ac5bf0bca 0x3a2c1ca84550efa 0x24a443d88ab09be 0x147c28d892f1216) (w 0x3e942ee4455922e 0x14441f4845518ee 0xb4403d890b122e 0x24d448b818907d2))) (q (q (w 0x23603d890b011a 0x13bc4b9865d043d 0x2b345648d1a8313 0x23210fc1a70592) (w 0x23603d89290aaa 0x8441b581a11121 0xc2463882ef046e 0x259c34d8aab0dea)) (q (w 0x21e43eb8291051e 0x242c43d88ab1086 0x2f1426f83b10e4a 0x1fdc624880f0d5e) (w 0x26d42558c5b101a 0xcc441a88071012 0x245c49b8ca51252 0x23b4494808d0aaa))))) (q (q (q (q (w 0xa24442407b80f6 0xbbe1af88dc811b 0x19c419485e310b1 0x143c77f43e98cea) (w 0x1b146478aaa88ab 0x202425a849f1b0a 0x2e641d9879d0f9a 0xec41ce449f8aaa)) (q (w 0x1554408857b188a 0x17761a686cc89df 0x1824366c99d1d75 0x10542dd46eb8826) (w 0x1056305822b19ce 0x3b1a3a5c5951a25 0x4fc4a587918916 0x10540a08d488f6f))) (q (q (w 0x1f0e1a787b6882b 0x33ba3fccbc90cc9 0x21a601c8035006e 0x3e32442c2830c49) (w 0x36045dd83950176 0x2d142b58d1b1636 0x3745de86e9136a 0x2fc24e84948dd3)) (q (w 0x12760d38b0510aa 0x179423a8b7f102d 0x28ee021810a943b 0x25aa53ec3af0f41) (w 0x305c24f4abb9e7e 0x68c2a6449f8f3a 0x2b2616c8f288347 0x2d663128b5906dd)))) (q (q (q (w 0x2f2629c834f0d0d 0x189a600c3b11e69 0xdb260fc4751b3e 0x8c262ec3330506) (w 0x31f43644c7b99ca 0x198c6d94c7d8eca 0x158a331c4b11536 0x12f42d385a30376)) (q (w 0x147c36486a50ee6 0x13dc18045638a36 0x1a409c8f2a8603 0x1ec448644f79b42) (w 0x287449847b1920e 0xfc5624c8f91fe 0xd72562c48d0916 0x28142458eb11d8e))) (q (q (w 0x25cc7bb8ce59f0a 0xc7416f81d1053a 0xb846724ce7958a 0xc746738d610536) (w 0x122c5474ac5958a 0x2a3e317807b158a 0x2a3a562c31d1851 0x14c35a4ce5839a)) (q (w 0x339e7b5890680a7 0x2a4405c805314c9 0x39cc16f8307053e 0x339430c8ce70b7a) (w 0x2a3c00b8ac50d1a 0x22c2029c62f00f6 0x136435a8fc106be 0x339c16f8f970c92))))))) (q (q (q (q (q (q (w 0xb7c2ca824e8c33 0xfc3d187870eea 0x122c20a876f0076 0x14c317807b091a) (w 0x4c75287b68d6b 0x1bac35a88b1882a 0x1ad6317807b00a6 0xf32547c1a71195)) (q (w 0x122c75884fb1eb2 0x10d4317807b027e 0x3cac2b4842f1f0a 0xa740e8897309ee) (w 0x1ec18e82df1ce6 0xf3624686b50c5e 0x1862548c9d11e65 0xf3430cc68d0f52))) (q (q (w 0x73c76f43cd8d6a 0x339600b850512e6 0xf343178ac500f5 0x3b7a1e6c6b50c32) (w 0x25cc3b1824d1bc6 0x1a2c333866906b2 0x3aec6684619863a 0xd2c4ff83051cde)) (q (w 0x3cc23b1c62f00f6 0x39143b182310492 0x1d8e317807b0696 0x552668c28d0d35) (w 0x2ad42f2879b160a 0x28e4647889311f6 0x1e7424e8552991f 0x2d643748283050a)))) (q (q (q (w 0x237446482c9034e 0x12764348761115e 0x28345dd82050c49 0x1ff45de8b45175e) (w 0x81624e865b0ff6 0x14443578d650d11 0x196c1648b2d1002 0x24c4462829911b2)) (q (w 0x135410285e30bca 0x21a464785951432 0x3172102c2df0ec2 0x146c36482c9034e) (w 0x214c582869b1186 0xa341458a1909aa 0x23e44da87f70d5e 0x1fec3ff8801157a))) (q (q (w 0x3c2c5508399072a 0x228c49388d71256 0xc1c102883b10e6 0x1ea41e686191d46) (w 0x816317807b0d6a 0x3b3c5508a0d124d 0x2f144d5897f0ff6 0x2e424a87770efa)) (q (w 0x3e140d48b09053a 0x3cac032813f01fa 0xa740e281d109ee 0x18643b182051ce6) (w 0x1ad4317807b079a 0xb2451d40fd85be 0x2344140820b17b6 0x2b2431281a703a6))))) (q (q (q (q (w 0x1ecc3e588bd12d2 0x286455a84d50dce 0x24343d885e50b2a 0x186475189071212) (w 0x1ad4317807b079a 0xd2c1f8449d85be 0x127407e8c29040a 0xf34317807b05be)) (q (w 0x8163fb8b0481fb 0xf362018c911361 0x351224ecb850565 0x1bec249828d0516) (w 0xb2407444f7978a 0x15c60e2857081d3 0x266c194820f1b91 0x15b43d387bb1522))) (q (q (w 0x157416a829b038a 0x2b9a32dc5bf063a 0xcdc7398d6f038a 0xc742df865b11a6) (w 0x49c48d862f00f6 0x244c02989150aba 0x244c48d8f6901fa 0x1e44727405381fa)) (q (w 0x196e37581279162 0x6c47dd46b5882a 0x1744416899b0806 0x2ebc3e08395141a) (w 0x2a64239846d177a 0x38045e087fb0ffa 0x18647518fb31232 0x14c2aa86b5122a)))) (q (q (q (w 0x137c07e89031226 0x1252029c62f00f6 0xc0476c40fd92ee 0xf401f82c08603) (w 0x18667bc87f88807 0x1324322c5950c89 0x1b9e07889408d6b 0x2362029c48500a5)) (q (w 0xd1c53c46e98b7e 0xa6461a85508ec3 0x1e4616c8cfe8ec7 0x23423d8c4b1049d) (w 0x24aa3fcc8bd0592 0x1654756486994a2 0xfd421884769163 0x3d9418143f787ee))) (q (q (w 0x11de7ad892a8863 0x25b24a0c4c919fd 0x25b641f8877114e 0x1782062c0c5120d) (w 0x235a4bbc06500c6 0x230a177c8df05de 0x3da448949b186be 0x26464c888e89477)) (q (w 0x1234113848b00fd 0x832548c30514f3 0x15742d24ab584a2 0x2b9e4d888c89593) (w 0x2f1c584c2d90ec1 0xf2401f858896b3 0x161c2318588970b 0x117c22d858488c7)))))) (q (q (q (q (q (w 0xf244cc8b84978f 0x22742c24b858b22 0x3c8c4b94c8f8b12 0x344e16c8b5499ff) (w 0x103c33582f909fd 0x82a17cc3210bae 0x50a69dc64b07ca 0x78c2c386170106)) (q (w 0x123417c848b1d4e 0xc020a1c0530b22 0x25cc2828957044a 0x50a17cc5031c36) (w 0x704787414399fe 0x3782180c58d1e0a 0x161c0f681c11e1e 0x35162f3890883db))) (q (q (w 0x116473f8bc31169 0x351e1e48f050c0e 0x4a6a4ce5d1e09 0x352402088590c0e) (w 0x1edc2458d470b1e 0x3e526b2c48d00a6 0x4e427e82fd087a 0x185c5488a790466)) (q (w 0x14c75383a30602 0x35942ed848d0916 0xf2223cc4790286 0x11e623c84fd8916) (w 0x16242c2827d0c2d 0x29e414a82fc84fb 0x3a9c0f686170466 0x163c323827d0776)))) (q (q (q (w 0x1a340298d6508f2 0x351a119c143091a 0x14c3db8543002a 0x263c30b4479891a) (w 0x122c753830109ea 0x123423c84fd00a6 0xc060a1823308aa 0x5400980411a91)) (q (w 0x11e624687b70a86 0x7b427a8d3f0c2d 0x11e413e83bb1d4e 0x8cc22a83010b1e) (w 0x50e0a1848d00a6 0x181424588590101 0x2b140404233891a 0x14a180c143091a))) (q (q (w 0x368461444799332 0x11e422b845b087a 0x2041d183010bb6 0x14c24682330916) (w 0xbe422a42338286 0x2afc79c42f99806 0x83c0e0858d0bc6 0x13d417f8305060e)) (q (w 0x2ebc246848b0102 0x3c6c75186510ffa 0x33fc02982f91d72 0x2f0c69e89088603) (w 0x70466c8f191ebe 0x10427a8305041e 0x1f044e883010786 0x3c6c32887fd0fea))))) (q (q (q (q (w 0x33fc2468ea31d72 0x50c029823305f2 0x122c4cc80808467 0x14c11983bf091a) (w 0x351a0a1c4850286 0x1043ef8d491d96 0x8ce24580531d62 0xbe601f80410b11)) (q (w 0x6ac0cb43018916 0x18fc16043a381f6 0xfc03e861906ba 0x122c758803d1d4e) (w 0x255a01ec48d0602 0x8b433583030272 0x19ca01fcd871762 0x16fc2ab85a31e6e))) (q (q (w 0xc7418143018bce 0x50c01e83bf8382 0x9fc30b443d80a6 0x12fc09f843c88af) (w 0xf401f84570b0e 0xefa21ec14300a6 0xf24782858d027e 0xfc22b843d0b1e)) (q (w 0x123401e801b090a 0x161a01ec14300a6 0xfe64784bf1326 0xefe245848d05f1) (w 0x1234242807d0465 0x3a9a01ec03d0916 0x14c01e848b091a 0x3a7401585b8807b)))) (q (q (q (w 0x4fc11683031ece 0x2eca119c053007e 0xf4029823308ae 0xf602985910286) (w 0x88418142339d76 0x117c22d8af68443 0x7bc2c88462887b 0xf4043808506ba)) (q (w 0xf60a1823300a6 0x50e20986051339 0x37e2119c5e711f5 0x21475d84fb03de) (w 0xf40298ec1010e 0x13d663d830488f3 0x123424587f30079 0xf2442244fd890a))) (q (q (w 0xc1401f827f0b1e 0x341a2a1c013044e 0xc144a581c10c2e 0x13f42a18083032a) (w 0x14c245848509f6 0x161201ec479007a 0x234a23cc46108ca 0xcdc46e44fd8956)) (q (w 0x176e04184f48a87 0x185e30683c30b09 0x185c01f8bf30029 0x18fe01e805305f2) (w 0x14c231c1e308c5 0x2fca31fc63f0026 0x155c7de47df869a 0x6a24c7c78b0fe7)))))))) (q (q (q (q (q (q (q (w 0x164431f415f82be 0xf402987df091a 0x3ac400a82f88c7f 0xf431f853700a6) (w 0x3a9430781ec9327 0xb7c69d41ed8026 0x2b1617087d094f3 0x14c0f6848d1325)) (q (w 0x164401e863f0a6e 0x183c42241ed80a6 0x18fe00d80130792 0x176a4c9c2d51c85) (w 0x2e122edc13f069e 0xc6c66c83a3158a 0xbfc18284850382 0x2f5424685db0036))) (q (q (w 0x21429c834f027e 0x7b6029803d03da 0x2d522edc6070b75 0x31ee0f482d91152) (w 0x36da3edc6050fb5 0x2dfc40846078c0e 0x191626786449023 0x1542532c4d314c9)) (q (w 0x12fc4564b7f971e 0x33b225fceb706aa 0x1e6c2a948ad9f56 0x5401d4c8f88ea) (w 0x2ef45064cff8022 0x14dc29c80149a0f 0x33a667483f69a77 0x3e6a69fc1e9049d)))) (q (q (q (w 0x6941b44d478c1a 0x359663a88b89a93 0x35be49785c71269 0x35c629b8539098d) (w 0x36162df8d970c61 0x14326cbc60f1b6d 0x9647e24de38c1e 0x390e6d7892a9bf3)) (q (w 0x367a517ca2f0c61 0x262c46b4e458342 0x390e47487371c86 0x23922afc55f1a9d) (w 0x1c145d24d4f974e 0x353e6a788e09cbb 0x2e923e1c7c318d9 0x17944b48625047a))) (q (q (w 0x3a56210854a9ce3 0x371a6dbc5931b6d 0x12f2753cebd0016 0x346a4d0c3d31342) (w 0x1dfa68dc1a70592 0x169a4cac5a3132a 0x87c4634ecb841e 0x39961a88e649d9f)) (q (w 0x19425c3cb8714a9 0x2c562e58555162a 0xe926e3c02b1b8d 0xd3c34443a586a2) (w 0x37c60f48df09db3 0x20c043803f17a9 0x13ee27d8a909dd3 0x242c5a48f27196d))))) (q (q (q (q (w 0x164c6a84a91925e 0x261c16288da9aa3 0x12b44b480d303a6 0x22ac42187850f66) (w 0x15745cc83b10766 0xd3427d4f0b8bca 0x12ac1d381e689f7 0x18c43f184a91e1f)) (q (w 0x2b5472285509e33 0x3c62722c4750756 0xd447704f198a22 0x3c1c4698f1b83e2) (w 0x239431887e5189a 0x3c6627d85351e32 0x12ac1d388451d61 0x1aec1d38d509e47))) (q (q (w 0x3c6c46d46bb8512 0x144454888fd0d76 0x24bc2ab89170c1e 0x3c6429a84fb11da) (w 0xa1438446bb88fe 0x13bc31287c70ea6 0x37bc35c85e512d2 0x288c48489070b7e)) (q (w 0x1fac4c28baf0fca 0x26ec64244ef8c62 0x20b2384c8e9119a 0x2446b8773079a) (w 0x1f5c1488289051e 0xf3665a87bd0e12 0x1ae41ca84fb1cca 0x1ea426f85c90b7e)))) (q (q (q (w 0x305c3f589851446 0x276c4f887ed0fee 0x13bc25680d30fca 0x18c43f184a90a22) (w 0x2be2384c6bb08fe 0x317c44885cf038e 0x2a461d880e501c6 0x21e45488da511b1)) (q (w 0x1c244938c491376 0x27c425584ad196a 0x276c3d4825b09de 0x12a43f589850fca) (w 0x1fb43fb8c170fc6 0x11fc28886bb0c62 0xed41428e5a8e13 0x16fc1ca846d0c4a))) (q (q (w 0x31245b58d85188a 0x24547d98e7b1e4a 0x1c2448988331206 0x2ebc4c287f7182e) (w 0x1f943f587ed1446 0x11fc28887a90c62 0x29fa384c5350d76 0x1d6406083b71b3a)) (q (w 0x12ac4a786c90dae 0x38c0728b1b196a 0x18c43f184a9095a 0x25a459a88c28daf) (w 0xafc16282d303a6 0x34c3f5898506a2 0x18c43f184a9095a 0x14d427d807a94ff)))))) (q (q (q (q (q (w 0x13ee35d870908fe 0x3e5a35dc5911b2d 0x1aec02947098d16 0x3b7227dc47f09f6) (w 0x12ac4c446bb93f6 0x1f943f189f90952 0x3124582823893f7 0x32162aa8cf48473)) (q (w 0x245c55089f91e15 0x373a6a8c92f126a 0x11fc29a89030a22 0xa5c16585b69b2f) (w 0x337c64381d311a2 0xe9c6cb4dcf8c16 0x18c43f189611b9e 0x11fc27d841511c6))) (q (q (w 0x182c2888f229b2f 0x373e27d87e30952 0xe9c3d0859311e9 0x16dc0e98cdf0b0e) (w 0x1fac3b282cb0656 0x396e29a87e312c2 0x396c46981f11dc1 0x182c20a8dcf11ca)) (q (w 0x31da0f8c4fb0a6a 0x365c27d81f10cfe 0x3c3c48b41f18c62 0x1e8447e4d978952) (w 0x79c1d386070b26 0x14d42888d970ebe 0x7c427d847f1216 0xc345f7865283cf)))) (q (q (q (w 0x245c47689350956 0x16f41d389fb0c62 0x342413d8e9b19be 0x105428881e70d22) (w 0x28aa0f3c4fb0a6a 0x76407180e51122 0x1f8c4b085b7056a 0xa5c16582890c76)) (q (w 0x7c644b882f11a2 0x123424581eb01b1 0x182c29a8f011dc2 0x7ae4c5818906a2) (w 0x240c20a88e303e2 0x11fc288825b0a6a 0x11fc0f3807b120e 0x1d7e27d84150a6a))) (q (q (w 0x22442b0828b1291 0x12b416580e301ca 0x23a447288cd0956 0x3a5466e4561904e) (w 0x28ae4d38a87158e 0x15ec51581891bcd 0x31240ec8c770aaa 0x20cc165832b0b6e)) (q (w 0x288c25584fd1226 0x25843f589850fca 0x305c2b087ef0d5e 0x1f8c25487ed0fee) (w 0x13ec20a807b0c62 0x11fc288853504b6 0x11b422889ca89fb 0x21e42de8e450dae))))) (q (q (q (q (w 0xb2c63b81891e02 0x2ebc305825b11ae 0x276c4f880390fd6 0x1fdc2888c490fca) (w 0x16ea36bc6310fda 0x32ac35f8e2909f2 0x27c436b83b30762 0x276c30585390a6e)) (q (w 0x305c2b089610fca 0x1f8c25487ed0fee 0x13ec20a807b0c62 0x11fc288853504b6) (w 0x16f451544f98072 0x76463b81891e02 0x3124165832b0b6e 0x13e4489883311a6))) (q (q (w 0x25843f28a230c16 0x305c2b087ef0d5e 0x1f8c25487ed0fee 0x13ec20a807b0c62) (w 0x11fc288853504b6 0x79c3af81eb09fa 0x7c4471418989f6 0x8e463c41eb9206)) (q (w 0x2c142a58e9510aa 0x27c44778c490926 0x13e64fe88dc8473 0x27c460b82391956) (w 0xe44c483b30762 0x276c4fc89610fee 0x1f943f187ed13f6 0x262c72181eb0c62)))) (q (q (q (w 0x235a11cc25b0d22 0x234a23bc4771a86 0x8e227ec9891a86 0x1ec0c485370a72) (w 0x14d427d841503ce 0x12b20c4c47f0a22 0x1fac4c289bb1522 0x18c43f184a90956)) (q (w 0x8e62c8860683cf 0x11fc0c4805309f6 0x13ee01a86c68313 0x378465b85931cfd) (w 0x11b414281768d8f 0x16fc2e48d850c4a 0x22401886c70bc6 0x12c40208cdf0f16))) (q (q (w 0x288c69d80110026 0x25843f58baf0fca 0x3943f687f71892 0x18d43f184a9095a) (w 0x11fc22c85110596 0x14dc29a8e4f1b66 0x164c1f941778a72 0x5de0bb87aa8d8f)) (q (w 0x35c433d86811b81 0x5dc29c85371536 0x17c45dd41778312 0x276c2aa88791522) (w 0x18c43f589850fca 0xecc1d880e512a6 0x1fdc0188c4901c6 0x12a425684ab0fda))))))) (q (q (q (w 0x14d472785110fc6 0x11643188089003e 0x14dc008801308fe 0x14e46d98d3b0a72) (w 0x12c44f346d78a6e 0x14e436b875f9536 0x14dc29c87370a6e 0x5de0c487ab02ee)) (q (w 0x39fa1f9cc3b07e5 0x1dc42f18c190fe6 0x36cc1aa8b410d0a 0x116429a8e4f0a22) (w 0x337c3c581ed19da 0x12c4020847f00a6 0x14e429b80110026 0x5dc34581891a76))) (q (q (w 0x6242588a9b135e 0x14d60bb85370a72 0xe343fb858f07e5 0x2f0c4a687ff1cfe) (w 0x1e2c29a88b51542 0x1040bb805319be 0x12c400880130076 0x14e40c484591a76)) (w 0x5de23f85110a6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(4,15089733908562725355524),(5,16980213949),(6,229254751510547),(7,12752183462),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,963876983758012502),(15,106663500726277),(16,41784394915849),(17,69293757475227655951591536359859421190),(18,23891640325),(20,1441184869865873447),(21,15906611389),(22,1148548761762881719),(23,1049465171914481850),(24,106663500726279),(29,106663500726409),(30,1144051209248342203),(31,1044962120968954014),(32,109414427410578),(34,17716936713),(35,17717329929),(37,13423018121),(41,136904634491092),(45,15089778950057228369924),(46,11007107220),(47,14295531673),(48,1071986469458370723),(52,13691617436),(58,14942214005766452543494),(59,210015244574799),(60,1715923140913831961),(61,8486488679886760657016),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,106663500726289),(69,118209782268057),(70,572011035054530615),(74,4685896380920652873750),(75,1148520721666203814),(76,119860593524939),(77,9187451440589568508040),(85,15532383704339938705427),(86,106663500767381),(89,106663500800151),(96,1243008891927830546),(98,9371999958215322099796),(104,954848893111279762),(108,9335119983614356635794),(115,10256632915856673923090),(116,84023517559932823028293650),(117,194072326029371),(118,873798943896707223),(121,1148518521434792083),(124,963857191877664914),(125,963870386017198226),(126,25703391252),(129,56630553681970),(132,153941828894725),(134,106397278542245781333016608),(145,1144050660432199899),(147,631420452508084087529856680022),(158,8080547703229284343963),(161,8671010166567828152483),(168,1441185969377509405),(170,309518259229370525263004221444),(175,12349350046),(179,14832402589),(185,970651380367532356241274830854),(187,17114587355),(192,130869688371029469389119510),(194,7969822187946138304648),(199,122608164495519),(205,233653469503535),(207,12987768866575594233864),(209,193520354959385),(212,10805821596),(213,10805805208),(228,160531650748450),(229,106663836426386),(235,196819493969955),(238,1324087980348203042),(239,1324114368627269666),(243,1349335297131223837002359021502850161583374340),(245,4340960597979880243876541974085678),(246,136903896236219),(248,4300321482722260504304796622610478),(249,193141617416390632146481496068),(254,7969930299079092805797),(258,28790415391),(259,11437553315291949621286),(270,1342130966160039973),(271,391845606865444884),(272,846779545894019226),(281,1053952272491208776),(284,136904970133679),(288,202317522141229),(295,1044936280298012808),(296,12685025454),(297,210565000257558),(303,7600842271575117865054),(308,1720571878760570927),(311,128452426897000134244384806),(318,9371999959316109574342),(323,11879694508),(329,163425616602532670644250787844),(331,954863182198333499),(332,128653061865505),(344,8053252101),(347,11437233557518980341782),(358,589329584920319404785757773849),(375,1144052859253735478),(376,103371644043211582743494740),(379,3615985224645498855479),(380,1044962120163410066),(384,69826169618494),(391,427415423581759406123752360328824545656836),(392,1148544913472151727),(395,307032101584110996091390001156),(400,9335110967619680190651),(416,210015244214303),(417,115463853326510728799469615),(418,115463853326510728799469599),(427,139650796044470),(428,15906717853),(431,8523849831),(446,3652793136153727483908),(447,15385025950923876761667),(448,1049456374747553989),(449,119860593516741),(456,186922681606211),(459,180325074935878),(462,11953868503918762827842),(464,1585407272540422176),(465,4503224827778176739569775680880786),(466,1148518522038804630),(468,1477228511432826888),(474,12027664488512367419458),(475,12027736546106405347394),(476,1396148323836420118),(479,127558852763810),(482,1071983719337189542),(484,963883583378350274),(485,188022327468102),(486,171561829816731900677697257148953888980341622360505880225329053700),(487,1035945575865442498),(489,1459212463790161989),(492,22884892745),(493,1477227411921223688),(496,1720444883825385559),(500,14094370921041806483550),(501,103371643980144688172294198),(502,1612347497383387183),(504,104465954168995),(507,8560262140983932141704),(508,10000212053),(513,873799495061880978),(515,71286544731608229067593521115293057091),(516,112162736734356),(520,932356736383549611),(522,1148547112294113455),(524,70730351792736862132076698),(531,15495751454661412470852),(533,14966522007),(536,103366643802266),(540,130305551278274),(542,1040445327000658083),(546,202317388046415),(550,1441211808303480877),(554,138554371711188),(555,1144045712696787135),(556,954876382378442836),(561,127558852665507),(565,1044962119492329608),(567,193520355352649),(568,1441185969646010413),(571,9298194943330705416294),(572,127558852796623),(573,14027423944),(583,27985092676),(589,14462675240287337824262),(590,886458763938100011655152197670),(591,8518926503552940556715351997464580),(596,3383639),(600,113261375971486),(602,193522570027085),(604,136904768561305),(606,1486237360290619461),(607,70124745031655347157450888),(608,9408879931715770310831),(611,1071983718733037726),(630,1148547663124029610),(631,8634112170966718799956),(632,563016481123041336),(634,8633932013241286017178),(635,127254089670633742439333892),(636,1711506409080184886),(637,193134968324319696343904960528),(638,9298122885736667488342),(646,1148556460089524446),(647,138553297895597),(663,1540300897388191817),(664,229263879749682),(665,1585418807747452946),(671,139652943790294),(673,1135007170179334207),(687,463922444504686642),(688,56829162303908552030749927674357334032),(689,33067701232617360569971961121351311009860139663364),(692,139104060407995),(696,1603372184301748292),(697,195724143591492),(718,186929594695765),(720,90069069184355891866329122),(725,7343049350197241128486661276581930),(731,11437260581316170539046),(740,195720251088973),(744,202318529019949),(749,1058472919582498986),(750,9408794353975390855252),(763,12348334101),(768,2555858464789129534723152861593606),(771,129208187412655),(776,116561655005265),(777,118478825963314075041660934),(779,1148545463832142019),(780,1153060608600137915),(790,28991832114),(796,25233924151),(799,77077544360078247078420638),(802,140754200207561),(812,208923115102268),(813,77077691956553232065871958),(817,9408767321931125080118),(823,193521361985568),(827,1720444884026638395),(841,100616455241791),(842,13135216816238480867396),(843,14499438098204019703812),(844,8781695141206379839646),(845,14647012050793696116740),(846,14794586003383372529668),(847,14942159955973048942596),(848,199568743301168),(849,14794631044877875544068),(850,15089787958356128956422),(851,900819989421531190),(852,572015983461122086),(853,24763940944),(854,194071050657840),(855,3547457),(856,3137661),(858,140754200223945),(859,3252489),(860,23891632196),(861,207273646833789),(862,14610163604140780027908),(863,120408738381878),(864,14942204997467551956996),(865,136905171460262),(866,14351918195407746891782),(867,8523332621290513662088),(868,14610172612439680614406),(869,15495535255487798001684),(870,8781708645408595067067),(871,210030344265807),(872,14646976032994008252434),(873,108210667235641126965149743),(877,3186967),(879,3252503),(880,59380205125682),(881,3350807),(883,968375087236669593),(884,128655075156022),(885,1148547112294277307),(886,13578244842361549332517),(887,3547417),(888,3186971),(889,188421),(892,28454961202),(893,28253634610),(894,28723396658),(895,3514711),(897,3219749),(898,3252517),(900,140204713124041),(901,7158174459200237707385),(903,3252519),(905,209464347910182),(906,3186987),(907,3219755),(909,3568263526443546791099684667418792828747341842),(911,3514715),(912,3547451),(913,3383643),(914,3416379),(916,3449143),(918,3547447),(919,193520355319840),(920,3416411),(922,3219787),(923,1035941175671111782),(924,102266259726501),(928,102266125508775),(929,2695489),(930,25233924121),(931,10441334570166161858626),(932,3318087),(933,136903694819481),(935,3219781),(936,3318085),(938,3187015),(940,3252551),(941,981891382267494490),(943,113261980008606),(944,102816686727343),(945,12987561780165693227102),(946,3481929),(947,3514697),(948,3187019),(949,873800593164091450),(951,126458535362662),(952,927837191354384408),(954,900826588974825544),(956,3615985224644760625177),(957,8080601750273908785302),(959,25502392380),(960,4685959442312767201359),(961,14228742341),(963,56630687998025),(965,1053948976305422442),(967,1144052860529082551),(968,136903694819511),(970,1135013769598091388),(971,873798394140835894),(976,180325611806790),(977,954869784503271508),(980,15705358435),(982,1153061706769293471),(984,8560217092891218264200),(986,210015244574814),(987,1058466321707524255),(989,3383659),(990,3416427),(992,3481963),(993,631424382107316163431516979320),(994,130857655943341),(995,195720317820963),(999,3023201),(1000,1121523314298650777),(1001,1612349146650828835),(1002,15238145614256983212130),(1003,27985199154),(1004,1121523315104096440),(1005,9298217486070337626316),(1006,8121016370),(1007,1148544913472184495),(1008,12617719956),(1011,53881774612516),(1012,8043600154838470156311),(1016,14295179350),(1017,60480320872521),(1019,3514721),(1020,954863186761908281),(1025,1058468521871622306),(1026,1720444882952609847),(1032,33249445000046867095617609),(1033,195720318378052),(1034,9150639005131887558712),(1035,1612347497383649353),(1036,1441211807900737568),(1037,1720477324451766366),(1038,968377284984799384),(1040,12819243180),(1042,1148547112294277310),(1044,111229809516710255802687512),(1046,1630362445917511754),(1048,896345363866272971666406260810),(1050,210015244501051),(1052,1053946229137195179),(1054,1035945570563047519),(1056,30830375736082308503060484),(1058,1071983718196175011),(1060,103371791617131180762841143),(1062,896339319089528878440542552106),(1063,17613853160288775911932482322849480708),(1064,25301082143),(1065,103371644043178590817992759),(1066,24482445145825900224364548),(1068,1071985916682657955),(1070,139652608213087),(1072,119861129764959),(1074,2150128559605563465813169839144966),(1076,208924122595430),(1078,981902380738797652),(1080,126458199302230),(1082,126458065084500),(1084,22817710157),(1086,199018987479114),(1088,25703497778),(1090,202317522370607),(1092,569483248557709473859642834972),(1094,481941791286419529),(1096,2089303612203088261587729672962052),(1098,126045163706887432245919748),(1100,945879890288338208386951086135),(1102,131405465313438),(1104,981897980142665818),(1106,195724143730791),(1108,8560329686730864517286),(1110,7600896327966262542399),(1112,136903627710617),(1114,1135020367473262716),(1181,12617809977),(1182,1076488969238724799),(1183,12349366420),(1184,136903627710648),(1185,127558852591779),(1186,127558852591727),(1187,12617965732),(1188,66527030607922),(1189,1058450378587398298),(1191,14462598659850004201478),(1192,1582191371073917402547305542893572),(1193,2089281327771555914135819929124868),(1194,1720444884026351671),(1195,139104127639708),(1196,4058770141607283581001),(1197,544994385696841801),(1198,2809977),(1199,195724143591522),(1200,3383607),(1201,6161757490262521077810),(1202,1747412050193326098),(1203,14351864145614343290884),(1204,196819762864166),(1205,14499483139698522718212),(1206,579387977797812130688010534940),(1207,1071985916615409820),(1208,1139541013624758459),(1209,139103053766828),(1210,382846105199083528),(1211,16913375389),(1212,27985092628),(1213,423386199433461828),(1214,93694961032856553415655449),(1215,3481957),(1216,20871659570),(1217,22818234453),(1218,3481959),(1219,2089303614319446410256819423412228),(1221,1153061708111470767),(1222,11437247068867953836070),(1223,70729318513819817391857737),(1224,1144052859253768250),(1225,1148554809680781487),(1226,37782990633100968016298044),(1227,1630371791967707210),(1228,136904701427875),(1229,199018987479082),(1230,1071985917487964323),(1231,1148549312122773662),(1232,3320792278522405650501),(1233,1342104578082299938),(1234,1769969080590188548),(1235,195720318345252),(1236,1603335349118509092),(1237,3383655),(1238,1121523314298765478),(1239,136901479940246),(1240,1035911485702774808),(1241,1540287703517159503),(1242,3449175),(1243,69825901346866),(1244,3137879),(1245,13209409044480025878607),(1246,1144030867007455301),(1247,27649843256),(1248,544996034964029478),(1249,3383611),(1250,210562785665094),(1251,66527366152197),(1252,13208364209366475857993),(1253,544996035299770424),(1254,3088743),(1255,544996034964373574),(1256,3383679),(1257,69827109412951),(1258,572023680042254392),(1259,16712007896),(1260,210015244501047),(1261,3416405),(1262,1396148323836420134),(1263,2924885),(1264,1144052858179518559),(1265,27716763698),(1266,3514709),(1267,12282282134),(1268,572023680512278584),(1269,572013783833624614),(1270,210015244476478),(1271,210015244443703),(1272,22817710085),(1273,1153058408234655928),(1274,1121523864994226360),(1275,562984042241654809),(1276,3416445),(1278,25502392379),(1279,136901949841558),(1280,1715941283325239351),(1281,572016533485371440),(1282,139100973129882),(1283,210015244476471),(1284,227057674674255),(1285,8560329699376322068646),(1286,195721459195940),(1287,3219739),(1288,1720444883556876367),(1289,210015244443710),(1290,15503646870),(1291,210015244378174),(1292,16711876809),(1293,3449209),(1294,486447590541025353),(1295,3514649),(1296,25703719020),(1297,3416421),(1298,22012305413),(1299,544987237797265430),(1300,18858582072),(1302,140754200232119),(1303,66527702081604),(1304,23623090207),(1305,2891897),(1306,382849953355268116),(1307,69825901346889),(1308,59380540809289),(1309,1135033564296896598),(1310,3137657),(1311,8120868941),(1312,1153061708111732943),(1313,1053944575775555645),(1314,1153061707843354831),(1315,1153061707843297487),(1316,1148521271623344282),(1317,130857454854327),(1318,1540287703718486089),(1319,196821105041446),(1320,3113085),(1321,140754200363161),(1322,196819494158374),(1323,136904768684215),(1324,196819964190790),(1325,196821105041478),(1326,193520154107936),(1327,140212620121136935216862573005727053430788),(1328,3440765),(1329,2793597),(1330,140754200207513),(1331,130857454854183),(1332,2892117),(1333,23892639749),(1334,1720477324451766382),(1335,190221619224602),(1336,8120868932),(1337,1720444882482847799),(1338,130857387212871),(1339,1040432681274597526),(1340,9187523494335181357222),(1341,69827109306430),(1342,1477237308465520713),(1343,631418940022468308816219586647),(1344,2924665),(1345,1712331),(1346,9372067505057135509588),(1347,195720318345284),(1348,8560329682882506653832),(1349,210015244443679),(1350,7017978670444999372165796690182148),(1351,139648178307105),(1353,1148557009912447198),(1354,3121273),(1355,15532581896262875619353),(1356,8389410884),(1357,113261375897751),(1358,8120868884),(1359,68726725189652),(1360,25502392427),(1361,60153611234756722313873060126095933474),(1362,1603340847549161545),(1363,1441220604195168281),(1364,138554371563692),(1365,14315015698961427202052),(1366,130857387499718),(1367,1261038133911404552),(1368,1603420021513486404),(1369,1612420069446180962),(1370,8560140531697553014920),(1371,188029843726358),(1372,860289795624386711),(1373,118789948645294962523635716),(1374,68726725296178),(1375,563010433741979690),(1376,195719646781476),(1377,66527702081572),(1378,136904701452441),(1379,1441185969377484837),(1380,13355938164705535516714),(1381,8389451826),(1382,1396163717200535577),(1383,1603340847549096009),(1384,28317832031714857941190544562782150670487830790150),(1385,616566079173746092972782928038),(1386,202317387866160),(1387,202317522370633),(1388,136901815623844),(1389,14094276359191110991956),(1390,572025879535648827),(1391,127558852329543),(1392,210015244607575),(1393,481939041903214612),(1394,6308929609),(1395,1135033560136146968),(1396,1441218405373280281),(1397,11806488197316097802265),(1398,11437553315291882373142),(1399,210015244476475),(1400,195720318378020),(1401,193520355319833),(1402,188574767890526),(1403,1071983718196240547),(1404,66527702040612),(1405,17181909224),(1406,139104060407869),(1407,140754602934383),(1408,140754602025055),(1409,8560226109437798056007),(1410,23623032863),(1411,210015244607582),(1412,136901748514991),(1413,9408884413872773292168),(1414,24696717357),(1415,193520154107984),(1416,193520154107977),(1417,22817710153),(1418,68726859554886),(1419,207264518987831),(1420,1540282755446349903),(1421,1540282755446136857),(1422,9334912792741924946078),(1423,139103053717676),(1424,66526158192660),(1425,3088727),(1426,25703464992),(1427,23623090201),(1428,27918057497),(1429,23019110432),(1430,51682885427225),(1431,1878187973939273813),(1432,25300811808),(1433,544989434941472823),(1434,8120942617),(1435,81921737138232),(1436,101714825781333),(1437,90717830348898),(1438,463922444504834121),(1439,4685968450060233957431),(1440,423386197688508441),(1441,25703391300),(1442,3449191),(1443,9187302789911061291111),(1444,23623090249),(1445,1040435979809480854),(1446,1121523864994128056),(1447,104582487770191247712682005),(1448,188026622558295),(1449,11585127268431583174682),(1450,127006345199799),(1451,8120868937),(1452,1121509569463771294),(1453,210015244501023),(1454,140754200223897),(1455,995413729377616028),(1456,9150562459341049897097),(1457,614088385079247605873489002692),(1458,14094897809208229158973),(1459,1153061708111864023),(1460,13135613105516153839689),(1461,196819762864198),(1462,9187446923243293974664),(1463,140754200109209),(1464,3121505),(1465,68725785460768),(1466,25636626463),(1467,136901479096343),(1468,9298194910891220082782),(1469,25703718972),(1470,1153061708111864030),(1471,188572553052192),(1472,3137905),(1473,572017633064050761),(1474,75264155630656303316615314),(1475,209463877877798),(1476,8389599288),(1477,193520154107929),(1478,27985420396),(1479,2892119),(1480,421967250557172199599835668075929242042372),(1481,23622975513),(1482,1544791303614152742),(1483,23622918169),(1484,4058747620860099223622),(1485,1441220604396503085),(1486,1024121),(1487,3456780219553411529659257856720847195212922884),(1488,119861130461347),(1489,572013783833829449),(1490,10773362440047520178213),(1491,1612349146651091017),(1492,25300918322),(1493,210015244632123),(1494,11806416151267133292576),(1495,3481969),(1496,1139539913173852323),(1497,130857454854307),(1498,136904701575352),(1499,202318529019984),(1500,66527634612279),(1501,196819964190758),(1502,3449189),(1503,75263528319747960587092117),(1504,68726859595856),(1505,8389304393),(1506,3449173),(1507,127558852665547),(1508,1153061707037761695),(1509,1058450378654703779),(1510,69827109437531),(1511,1720444883825385566),(1512,163418362088262686699541282820),(1513,140202632265839),(1514,1148547113099706558),(1515,111232981816201248160284720),(1516,293340278440524678360640316006430200568456279251533828),(1517,7896161310237211942935),(1518,1153058409375260825),(1519,127558851878983),(1520,70729171056983362311127202),(1521,855787295844130979),(1522,7416419867933875028116),(1523,1153058407294886041),(1524,128657088421972),(1525,1058450378654703791),(1526,11437233557518980358191),(1528,1540300897656692806),(1529,1148544913472209071),(1530,11437481256048577101871),(1531,140754602672223),(1532,1067481766225600674),(1533,1139539911093215405),(1534,7969898764533436194964),(1535,210562785607712),(1536,1612349146651091011),(1537,1062978720179642575),(1538,1071983719337287846),(1539,13135396890949712240684),(1540,1053937981793280162),(1541,128654538793125),(1542,8539483772722273414750446920589334),(1543,562164749229097570219685734293766425067524),(1544,1148549311249539162),(1545,1148549310846885972),(1546,9298113878537547243672),(1547,23623090193),(1548,1153058409308299417),(1549,1144016572148334655),(1550,7379121015682247081991),(1551,61146719064304150249773517953772339204),(1552,15121510078609214046209153087049875460),(1553,1153058408100192409),(1554,7896107292886314451095),(1555,1585318747558830101),(1556,16711647395),(1557,11437553315291949621270),(1558,56631157776457),(1559,571692156758392068439240467021339339833348),(1560,28790472784),(1561,23690125380),(1562,128656283091025),(1563,2679109),(1564,968378385838825625),(1566,70125519893996081396629640),(1567,1153058409375523029),(1568,28253528137),(1569,1153060608599883932),(1570,24696963149),(1571,119860459299015),(1572,23623090205),(1573,231454378844210),(1574,128657222557782),(1575,1603340846676647972),(1576,136355146301539),(1577,66526762426390),(1578,69825901289545),(1579,3791242392715865111832347824879312316426928132),(1580,53881774571570),(1581,188025011888150),(1582,1441182670775509024),(1583,32702247757060326469492569090925101119817442705412),(1584,69825901289551),(1585,188023938146383),(1586,140754468823260),(1587,1540282755445907475),(1588,1121515618521759768),(1589,1540282755445858323),(1590,1117005968963780728),(1591,1153058408100200601),(1592,1270064574820999191),(1593,1035944471051493460),(1594,819738699293483032),(1595,140754468823259),(1597,136904768807095),(1598,70616860061982659489127308120679383046),(1599,990912328102043799),(1600,860289794953273506),(1601,8781695131860329087062),(1602,4612149940871892738107),(1603,1071983718196240559),(1604,1878052727767515162),(1605,1558297154224087069),(1606,23623090253),(1607,27917885472),(1608,1486240109874995269),(1609,2892123),(1610,14462634706242028232770),(1611,1121527164602867913),(1612,139650191056955),(1613,1585386929024385114),(1614,17047396447),(1615,10256777031044749778965),(1616,202317522116677),(1617,14430150777),(1618,1144050659156230239),(1619,11584834534455803854867),(1620,68726725263433),(1621,421970241644703555866608611577192878489604),(1622,1724930340168572953),(1623,130857387475129),(1624,229255355883570),(1625,210015244607550),(1626,22951944199),(1627,195720251088969),(1628,24696963089),(1629,233653603762249),(1630,69826169782340),(1631,1720503715952058462),(1632,1896072074280755273),(1633,117661368910023),(1634,1441185969646010415),(1635,139653681111143),(1636,563009331009085466),(1637,209463274070090),(1638,209464347951184),(1639,180333329285137),(1640,119988322814695694584037380),(1641,995415377235370130),(1642,1927017100693637863179502787624964),(1643,1148544913002586302),(1644,136901949841574),(1645,3022973),(1646,22971214052808320549519364),(1647,1148547113099509926),(1648,495455339216019529),(1649,8744810636617775857818),(1650,76473745564589931057610915),(1651,1144052859253981268),(1652,574473699433001612156710985864),(1653,1441255788365873184),(1654,927843789497942074),(1655,3800470679781103681558),(1656,188022595969046),(1657,117110606332057),(1658,4612127422873755885627),(1659,25502392365),(1660,1720475121737195579),(1661,25569280050),(1662,1724175665335251888982071854546948),(1663,927837191622869129),(1664,25569247257),(1665,25569132569),(1666,9335119983615162040478),(1667,231455587098660),(1668,1153061708111863998),(1669,25703465033),(1670,1720444882751512631),(1671,1751954682080706564),(1672,66524614721561),(1673,136904701362359),(1674,229255489953842),(1675,229256563695666),(1676,11437553313642615029798),(1677,1261055728110739476),(1678,68727597793340),(1679,208915598770235),(1680,111232612872291133767958575),(1681,25636626511),(1682,186922681475101),(1683,12545227168736659046429),(1684,186922681638989),(1685,140203705229375),(1686,25300844594),(1687,1540282755446136863),(1688,8389599292),(1689,140754468315284),(1690,14094870821151811035227),(1691,66526292525078),(1692,130857387614409),(1694,199020128329770),(1695,8560329682882506637448),(1696,1540281106178695193),(1698,1053958869560975444),(1699,9408879931165477650614),(1700,1441185969646010397),(1701,1144045709810909342),(1702,13208364209366475989071),(1703,108206756962795046262595642),(1704,623996741834687866835976380510),(1705,140754200109239),(1706,227057674674231),(1707,572008835561480217),(1708,1148539963388158127),(1709,1720444882751512638),(1710,1153061708312830135),(1711,22817710147),(1712,139100771614868),(1713,24482555826290342481674244),(1714,837769596450103320),(1715,562984042308763680),(1716,1657393389731930160),(1717,1540300897656692758),(1718,8560194582591139020881),(1719,1135043461243666541),(1721,9408915964910835785879),(1722,25502392349),(1723,69827109281854),(1724,8120975410),(1725,1540281106178498585),(1726,188022595969094),(1727,1540287703517159497),(1728,188022327468054),(1729,193522570027088),(1730,66527836332112),(1731,76473229060259465408258235),(1732,16711647380),(1733,136904030257309),(1734,837759701248860306),(1735,6288126397753543026389018359554098),(1736,572025879401291831),(1737,8121049138),(1738,1720444884026613847),(1740,1139541563380416668),(1741,1135028614817333420),(1742,1540282755446251587),(1743,193141617527008043445176549380),(1744,13691756731),(1745,68727597391928),(1746,17114259631),(1747,116560581918872),(1748,23690125332),(1749,981901827359596693),(1750,66527634686008),(1751,68727597391927),(1752,767598993546580010801077567526),(1753,927841590474686518),(1754,1603350193397932105),(1755,130857387499695),(1756,8818471513222290849942),(1757,210562785697818),(1758,16711999704),(1759,130305819607204),(1761,112162736898212),(1762,1062978718233223331),(1763,130306960367764),(1764,139100973129898),(1765,140754200363191),(1766,837769594638147638),(1768,1053958868487168084),(1769,195721459228708),(1770,959367886505484441),(1771,117110337626260),(1772,534854781291855223646099546248),(1773,127558852591655),(1774,4685914397519326462002),(1775,29621892593281207156228121),(1776,8781695141206715383966),(1777,9408974521052914499759),(1778,68726053888050),(1780,128657222639702),(1781,11806416166660296114208),(1782,954864287079399575),(1783,8121049124),(1784,9408884439712907468983),(1785,71939757146614470372851874),(1786,210015244607547),(1787,8154442768665032343698),(1788,130307833028797),(1789,963870384338944063),(1790,136904768676041),(1791,1121523865061089433),(1792,1711506411228061782),(1793,23019143218),(1794,3416189),(1795,12618144960200965808201),(1796,216056987951138),(1797,16711852233),(1798,136905171460294),(1799,16711868617),(1800,127008023060646),(1801,14315164335341316472836),(1802,229255490068565),(1803,104465886814358),(1804,145655974592827369775372087065332959723524),(1805,139101912670395),(1806,77077064627628292944658578),(1807,117110606168221),(1808,65893504672012992762839186),(1809,68726054101065),(1810,1153061707843092655),(1811,9372081033454177394871),(1812,1058459173606678686),(1813,1148548761762848927),(1814,409875400551432265),(1815,140754468831445),(1816,103372529342778942411227223),(1817,1053925883809447993),(1818,100065759666233),(1819,130305819599012),(1820,1121523864859910327),(1821,136903493492919),(1822,1071985917487956135),(1823,103366442328217),(1824,1148549312122437783),(1826,4103816252048744044422775254609060318289117188),(1827,1148547112495603902),(1828,139100771663935),(1829,1148556460089393342),(1830,200564724659903718100427653124),(1831,963883581633183830),(1832,15503704247),(1833,1148544913002389663),(1834,1076489519061254295),(1835,139652406460542),(1836,1144027566728003710),(1838,14647178695526526017573),(1839,9408668240539762811033),(1840,127008023060663),(1841,1148531167764930743),(1843,103366442459284),(1844,1022656044101540738214270124036),(1845,9445872506752915439803),(1846,7181205554),(1847,102815747006615),(1848,911232078548280378273810538533),(1849,16711647396),(1850,9371900862525074251861),(1851,14094366441083222614110),(1852,1035927976698961979),(1853,1603410124566347844),(1854,15385080012813586153514),(1855,927851486079336520),(1856,900822188578897983),(1857,954866486102687890),(1858,1135035757280305188),(1859,9298276034514290409540),(1860,1531363525510807620),(1861,136355147055172),(1862,1116992771199557683),(1863,9408830389920309264538),(1864,1053968770869780564),(1865,1612349146919657510),(1866,193520355352645),(1867,139651869827258),(1868,1148531167496429731),(1870,990912328102305951),(1871,1720501515855061054),(1872,206720401080441),(1873,16913350765),(1874,1148531167496462499),(1875,1139531665695416468),(1876,231455587131428),(1877,1144052860529082552),(1878,136904768675993),(1879,138552223965370),(1880,14698274978),(1881,226511610380409),(1882,1603421121025130564),(1883,113812272791734),(1884,9372081025207638753406),(1885,14698537122),(1886,139104060408012),(1887,1035930177400332346),(1888,127008559980710),(1889,100616321048724),(1890,1144052860462088312),(1891,120409543688351),(1892,927842140230459543),(1893,13356212885382383886410),(1894,1153061707239121071),(1895,74959009166785204535615508),(1896,7896044216645155479575),(1897,12282265748),(1898,7822266264599116611730),(1899,113262516879511),(1900,1148548761762881695),(1901,128658296529007),(1902,208922914275453),(1903,9187433415193459392658),(1904,1004420377399976102),(1905,1053944575909773375),(1906,1135009369202589759),(1907,9297996782744386895935),(1908,9408897951063156179119),(1909,14094366432287129591914),(1910,1135009372893577279),(1911,229260523446357),(1912,138554169589859),(1913,1062978718233108643),(1914,8781713157804248031390),(1915,837769594772381754),(1916,1148556460089524414),(1917,12617973933),(1918,139654017630367),(1919,138554371711148),(1920,9335124487766491758811),(1921,8389451844),(1922,71939609590682877617750162),(1923,229254751543351),(1924,1040435979876753583),(1926,1144050657008746559),(1928,1053942376886517823),(1929,1144052852139614311),(1930,6936839128509930887525012957429764),(1931,14094366414690983952478),(1934,69826169708617),(1935,28790472777),(1936,8191327264457073377426),(1938,481941791554838601),(1941,8633923006041897058458),(1942,572025879535648830),(1943,9298122893429356421191),(1945,1720503715952058430),(1947,3137899),(1949,14094267337698205089876),(1952,1603350193397997645),(1953,7343113789570314768062400013385794),(1954,196819494387719),(1955,13208364209366475874383),(1956,63140905975316892338747881808950509572),(1957,2883601),(1958,175926021652497),(1959,193520355377183),(1960,9150512907099087233144),(1961,136354139668566),(1962,1585403418477789278),(1963,14020399296612423319677),(1964,16711753881),(1965,1711494314721255526),(1966,12102253106640456286232),(1969,954852741670437013),(1974,1139541013624463509),(1975,1058448727910678691),(1976,69288098611137740185799565884786868228),(1977,139650392899638),(1978,1139539913106489497),(1981,693311106394170870723267461140),(1982,693317152056286612000097107988),(1983,633902378433350628878411292796),(1984,1153061708312797359),(1985,128655343722617),(1986,116558635663509),(1987,124834799207891880714362903),(1988,1148539963321016431),(1989,210563725320228),(1991,71637046152936537535758494),(1992,7969853728537095381128),(1993,9298230999066229555356),(1995,17181909193),(1996,1071985918628978861),(1998,70730646913609997017358394),(1999,131407344877727),(2000,68726389440559),(2001,7896039730094670012562),(2003,66527366152242),(2004,8486340009961430908978),(2006,1139541563380834523),(2007,1148548761762848943),(2008,25569321010),(2009,1035945569489346646),(2010,13356478654934936109130),(2011,1053942376483864633),(2012,14351972229807048187922),(2017,1044936280230903944),(2021,93699647181460495489728571),(2022,103371644043195086847918174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16342458db70791 0x129c13d860f010e 0x25aa0c4c17717e6 0x173c57c43f38612) (w 0x21e44d2896b0dda 0x1fac5d787e513b6 0x14d631a87ef0d5e 0x367c4b5830906cd)) (q (w 0x8dc17445379e9a 0x253a29cc30906ce 0x32d46938f4d0a6a 0x276c25486af13e2) (w 0x18d43f287e30fde 0x14d628d851f0596 0x21e436bcd270a6d 0x1f943f789db0d5e))) (q (q (w 0x1eae277890a8ddb 0x25360c4847f082a 0x7ac7d7860b09dd 0x5dc48384a704b6) (w 0x25340c4847f1216 0x27ee5418c3c9313 0x12434482dd097d 0x32ac02283a911e6)) (q (w 0x3ebc4688fcb159a 0x1f8c305876512c2 0x20c31887ab0fd6 0x1adc483882f094e) (w 0x96c433851f0d92 0xbc4c4851b112e 0x6244a688e302ee 0xea623f890b008b)))) (q (q (q (w 0x26144b08c011955 0xb2c31d87eb0fc6 0x26260bb8688929b 0x9e46e44a2b869a) (w 0x158a515c34d1456 0x235c7d78a7f0bc6 0x16fc29882890522 0x228c49388e90d72)) (q (w 0x27c43de8a2304b6 0x12a465a87e513b6 0xf32548c6310fc6 0x3c54374856b0b92) (w 0x12a451184ad14fe 0x1f944ed89f10fc6 0x2dac1d889690f52 0x2ebc2f28cb9130a))) (q (q (w 0x7721e6c6310fd6 0x37bc2df87c71ce2 0x147c03a87070e22 0x17944b48cb9079a) (w 0x1f945d78a2304b6 0x5dc54889bb196a 0x1ea43f184a909be 0x1ec31887eb130a)) (q (w 0x11fc25381891456 0xd446dc4a7f8752 0x79c06988d91f5e 0x20c04384ad1892) (w 0x27c43f687f704b6 0x12a465a87e513b6 0x1bb20f3c8a70fc6 0x27c47db88d90656))))) (q (q (q (q (w 0xb125f7c7e513b6 0xd4461dc2bd1f46 0x2fbc7d7848d113a 0x21e40f3851f129e) (w 0x26ec53f88a711d6 0x21c0bb84df1522 0x1f944ed825b0106 0x12a465a87eb130a)) (q (w 0x28ac03d86310fc6 0x1ea423f84a70752 0x1b5c4a741e78312 0xb7410546d793e2) (w 0x189c47c82810092 0x1b5c23683ab08a2 0x39407185350956 0x263415a88c303a6))) (q (q (w 0xb2c1958289159a 0x228c47488d710f2 0x1fac5d787e513b6 0x32d43f786af12c2) (w 0x82e31887e30952 0x18a41c6846916c5 0x367c4b585cf0ad6 0x155443c8b05129e)) (q (w 0xec41d98cab07d6 0x12ac6248561074e 0x1fac5d78a23005e 0x27c43f687f712c2) (w 0x12a465a87e513b6 0x182c7d786310fc6 0x6241d4807b02ee 0x114612d847f094e)))) (q (q (q (w 0x22544488395080d 0x3ea400684078516 0x23342aa88790596 0x14d22b0c9db13e2) (w 0x146c1958cab000a 0x38d402484be94ff 0x1a2419486d7058e 0x29fc43c8a7d119e)) (q (w 0x1a9436487730ac2 0x20c228851f0a36 0x25843f587650fda 0x276c4f887ef0d5e) (w 0x1f8c2548cb50fca 0x3ebc2cc820b0c62 0xbc03d81e70c16 0x6241d48a2b02ee))) (q (q (w 0x137c12d847f094e 0x18c43f687f71e96 0x129c0c48a2b00f6 0x123461d418988fe) (w 0x235c144853083cf 0x3b7477887d48753 0x11463f287e313f2 0x12fe0c481771bc5)) (q (w 0x24c2548c51f1a5d 0xd347254b638efe 0x24ac550892697df 0x2fbe0bb8bee987b) (w 0x90c57c4c798312 0x27c46928aab048e 0x90e31887e513b6 0x2342022c47f0089)))))) (q (q (q (q (q (w 0x158c1e64cab9b5e 0x23bc34a85e50522 0x288c12d8931115e 0x32d44ed89f10f7a) (w 0x1f5c75187e30952 0x194431887e50f52 0x1f944fc88691d46 0x15543ea43cd8c62)) (q (w 0x1f8c3f289f910d2 0x182c7d78b9d0c62 0x31e40c484df079a 0x11602284bf02ee) (w 0x14e21e6c4510c61 0x12f4416445198e2 0x1ff435287c10ee6 0x2a842e0851b0a3e))) (q (q (w 0x21ec2538d511d0e 0x158e49a892f1156 0x2a4436488910795 0xa3414589b509ee) (w 0x35bc5508abd0ff6 0x1574455887b1086 0x158a34ac935125e 0x24a403d8415069a)) (q (w 0x129c0c484bf008a 0x11612d847f09be 0x34b20c4ca2b17dd 0xb2c1448635189a) (w 0x23945f9835111a6 0x105678388d284b7 0x245431887e50aba 0xd440f344bf9226)))) (q (q (q (w 0x26144b481d3097e 0x96c48986310fd6 0x20c0bb891511ca 0x79e2428189008a) (w 0x21c12dc5930791 0x9ec245858d090a 0x79c3058bf31dd2 0x397435e44bf82ee)) (q (w 0x2a1c57c839b158e 0x3bd46cc85bd0292 0x20cc04180871c52 0xcac2aa82cb1136) (w 0x27ec5b083ee8ac7 0x3ac23c1c7831506 0x258435782b30ac6 0x1f943f187ef1446))) (q (q (w 0x18c4144832b0596 0x240c47288d31226 0x11fc3058faf008a 0x5dc25f818903ce) (w 0x121427e44bf890a 0x79c3058faf008a 0x6260bb8189097e 0x1160c480451ea5)) (q (w 0x3ac42c3858f0c7d 0x14c3078083010e 0x14c5f9827b08fe 0x12140bb847f008a) (w 0x4c4c78e7e808b 0x23f20c4c459002a 0x4fc50241e78732 0x11423f8189097f))))) (q (q (q (q (w 0xe3423486c68ac7 0x1e2c2df8dad1396 0x4c3318cff0596 0x178c636899f002a) (w 0x11425f860f8c1a 0x307c1d58e7a8c7f 0x32e451283990f42 0x12342f185628757)) (q (w 0x158e0bb86890c1a 0x12340bb863f0d11 0x346c45e45638ac6 0x358414d80b905ba) (w 0x37bc3f681c5143e 0x240c48488d10c62 0x3e1231fc31d1216 0x7fc100829d1bb2))) (q (q (w 0x4e40a081a91d06 0x233c68d88ba8353 0x287c7be8cb711ea 0x7fe3f287ed1446) (w 0x24bc0f3855715c5 0xb1c16e81ff0c62 0x302c6b0829b0172 0xc7431f81a90606)) (q (w 0x135c2b1834f008a 0x118c75d41a988fe 0x1142b1834f1bc2 0x440c441a98352) (w 0x6a42f1860d03ff 0x158c1a7804508fe 0x1142c986988353 0x135e59b8d6088c7)))) (q (q (q (w 0xc746f781c51276 0xd3c23181a88c7f 0x4430744638ac6 0x1140d484630c1a) (w 0x22ea0d4c563069e 0x12fc3314463834e 0xa94016834b0c1a 0x6a60bb80450352)) (q (w 0xefa25fc5e91b09 0x21aa2b1c5931766 0x1b1e01c80351a6e 0x1f56475832b11b1) (w 0x16fc6c28d630c49 0x24245dc88d090d3 0x2ea43c5498f91c6 0x33b414482cb0c6a))) (q (q (w 0x36cc00880150026 0x17ac631894e944b 0x276c693886912d6 0x1f8c25487eb175e) (w 0x16fc01285c91e9a 0x37bc56387e51446 0x21a631a87ef0d5e 0x1b1c434841511c9)) (q (w 0x18d43f2816b0aae 0x351c51286890652 0x169a20ac04502ee 0x1dcc0e484bd0362) (w 0xa0c36486a50e0a 0x1b1c312846d047a 0x37bc6d68d851972 0x2ebc3f287bd0b7e))))))) (q (q (q (q (q (q (w 0x10542f186350fd6 0x351c512816b09be 0x2ad220ac04502ee 0x233c14d80490b26) (w 0x7143f28a23154a 0x1ba42ab8def0c62 0x10541638e350596 0x318c36b4415808a)) (q (w 0x169e144832b17ea 0x1242c982dd049d 0x74c2d383ab11f6 0x21e41598d8f1a4e) (w 0x1d944b084a90d5e 0x1fbc51189db175e 0x18d43f287eb0fc6 0x23647db832b0512))) (q (q (w 0x21dc453891511d6 0x263c512816b082a 0x6a40bb8d47008a 0xf2c36b43ab88fe) (w 0x168c10b82191082 0xad42d380e30b4a 0x18b4357872d0656 0x1efc37e86ff13ca)) (q (w 0xefa20ac2890df6 0xb1c024859308d6 0x32dc46388fd082a 0x27944bf8acd10f2) (w 0x18b437e86f90e5a 0x5ac14485570b7e 0x245c49788db11da 0x21ec4558c6d1216)))) (q (q (q (w 0x15d402283ab1086 0x11fc0d481771a8e 0x259c0718d808353 0x94410143ab8d8a) (w 0x251c1688ded021e 0x43e50a81e91da6 0x43c20ac1cd1d75 0x43e0d4804508fe)) (q (w 0xe401a84af10d5 0x1cb61a98e508b4f 0x1d7a434c0ef1c2d 0x6a4022810f0e5a) (w 0x12b40b78550821f 0x1fdc3f184a90a3e 0x277c2e441a98fda 0x2fc24a472d90f2))) (q (q (w 0x28960ed8bba931f 0x18943118d291b3d 0x135a515ccb913e2 0x2cea26bcdef038a) (w 0x135c165893b0dd2 0x11fc27787a9063a 0x171431244d7821e 0x3b6472745c5850a)) (q (w 0x1d24383493b8c2a 0x32dc1ca8e71076a 0x2dac73d85bf1bde 0x2ebc4c2893b087e) (w 0x18c43f287eb1446 0x135c48188d31226 0x43c23f804502ee 0x1cc28d81f089af))))) (q (q (q (q (w 0x238c46885e5129a 0x20bc44b8867120e 0x1f941d488e880e7 0x39c46f741f18c62) (w 0x76c4a787030b7e 0x26144dd89691522 0x32e42ae87e30952 0x18c43f58baf0bca)) (q (w 0x1a6c3b68f428753 0x23343eb8291051e 0x157460089bb0752 0x12a44f881f10bca) (w 0x288c4ed87bd130a 0x1b1c3f287eb0fc6 0x34b2039c0730c62 0x244c14486310aba))) (q (q (w 0x135c03988e511a6 0x1ce087847f09be 0x1f5c0068879080d 0x229c43b883f0f52) (w 0x1b2439a89db124e 0x137c2f881f1929e 0x1fb449388a710ee 0x1f8c2548a910fca)) (q (w 0x101e23f89090c6a 0x1f94453887703e1 0x1f8c2548a910fda 0x76c199849c83e3) (w 0x249c26f840703e2 0x1f8c4b087eb130a 0x7c623f89090c6a 0x7c41e5c3b30795)))) (q (q (q (w 0x249c31a87e30952 0x1cc48a88d91f6e 0x3b646364073821e 0x260c6b041f18c2a) (w 0x15742df856d038a 0x276c494847f1216 0x101e23f807b1446 0x253c31185c312d5)) (q (w 0x17942e283ed10aa 0x2e446058e48893b 0x52404e828d1d06 0x1f4c600849d1122) (w 0xc742f28b6b07da 0x1e143d987cb1522 0x21ec42184070e4e 0x24a446d892f1156))) (q (q (w 0x1ec0f8843f122e 0x114087807308fe 0x105414d440782ee 0x7c420382c7063a) (w 0x1cc03d804502ee 0x3022039c10f08fe 0x50461d8ed50382 0xc746e48a050272)) (q (w 0x4e6016834b1f3e 0x43c022817708fe 0x38ac39b414180e6 0x147c36441f18c2a) (w 0xedc7a184ab0bd6 0x2434d87570ee6 0xa4414783950d2e 0x20ec29886b9196e)))))) (q (q (q (q (q (w 0x288c49388731146 0x2eb40d444078f7a 0x1b5c3f786af0342 0x1fbc35787e513b6) (w 0x1f8c25484068353 0x23a426f86310fca 0x7c421f847f120e 0x136a0f8c177008a)) (q (w 0x1dd41fb840305a6 0x33fc020878b12b6 0xd4c74c8e630022 0x772203c6150d12) (w 0x1c343b985ab042e 0xa4414786970012 0x11fc08784ee882b 0x105620a89e2893b))) (q (q (w 0xfbc192811101a1 0x11a44a38ed313ce 0x1ae46c281c5071a 0x3e7423f8def091a) (w 0x30041d381d3082a 0x15742f28b6b12d2 0x1f8c3638177005e 0x1fac4c287bd1446)) (q (w 0x18c43f289db13e2 0x44626f82a5087e 0x135e3448ab31875 0x38cc0248b0b1d75) (w 0x10fc2f881a9058e 0x1fb20d4c8a70c62 0x2e43f04205840a 0xa6424a830709df)))) (q (q (q (w 0x8146cf836d06ce 0x27c43f786af1a4e 0x1f944ed8879114e 0x12412742058c62) (w 0x8141638e330a63 0xca40d4857d03a6 0x29f443c88fb09ae 0x1b1c04287a9091a)) (q (w 0x26143b287e513b6 0x44447586310fd6 0x114203843f093a 0x43c0a0802f03e2) (w 0x446039847f02ee 0x6a630a8e2b1c9d 0x20cc73d83950829 0x10fc48a855d10d6))) (q (q (w 0x1ef44c289690352 0x1f943f587e31446 0x3ecc48988e50c62 0x5040888903122a) (w 0x11fc022817709be 0x44603982a5021e 0x43c03d81770271 0x44423f804500e6)) (q (w 0x4430781fe80e7 0x291423f80451792 0x1a440bb86830bc6 0x1cc1e6810f80e6) (w 0x2a841d488dc8223 0x4e631887e513f2 0xc4c7a0819b12d9 0x24c45b18b05062a))))) (q (q (q (q (w 0x30f436389bb0272 0x288c75187a90f56 0x1fac4c287e513f2 0x1fb43fb87e30952) (w 0x11fc03981110c62 0x44470089148223 0x1cc31887e513f2 0x25f407180c08223)) (q (w 0x1af436c8895056a 0x21e467b83950d46 0x349c09cc9f913b6 0x6a61a58e4a8283) (w 0x7c6088807302ee 0x1a442868a451efd 0x3e0c039811102ee 0x300420a420583e2))) (q (q (w 0x1f8c3de89851d26 0x179421f87e50fd6 0xa9428686150c62 0x24ac2ae887f108e) (w 0x24640f888ef1262 0x1140398111040a 0x1aea088c4df02ee 0x100a088c11103e2)) (q (w 0x7c61a98e630022 0x1942088c1110c61 0x81649a89f91ade 0x534050821917a1) (w 0xa2417682eb1896 0x21ec42188db159a 0x18342864219922e 0x125410c835318da)))) (q (q (q (w 0x1fec3fa8bc51386 0x43c476830d13fa 0x24bc4858e4b0652 0x4441028727126a) (w 0x5dc022847f00e6 0x1db425e8996821f 0x2f1427b87c10926 0x2a842fd87fb0ffa)) (q (w 0x24d443d88430d2a 0xf2c26f892f0aba 0x245c10287851252 0x43c088890b00e6) (w 0x6a446d420588fe 0x444087807b040a 0x1ce039817708fe 0x1a6c1d580e3056d))) (q (q (w 0x23aa087c6bd1556 0x3aea088c8d90512 0x180c1a784c70286 0x104c366414397aa) (w 0x11fc76c84590353 0x1162102c177008a 0x81430485dd0f6e 0x1dba102c04508fe)) (q (w 0x50c39b8413133a 0x8d44b942199db2 0xd9c68283170cd6 0x2a440448d271b3e) (w 0x5443c83cb0596 0x1146d98ea50022 0x27c4254864f05ca 0x6a40bb8d870652)))))))) (q (q (q (q (q (q (q (w 0x1f8c36386890432 0x1f944ed87ef0d5e 0x1cc10280450c62 0x1dba0d4c1771db2) (w 0x86639b813f1296 0x2242aa8f711775 0x5400983cb1522 0x276c4f88db30022)) (q (w 0x8643db82b79802 0x8660bb80450286 0x8641a782b70e6d 0x1fac3f189850952) (w 0x1140a186310fca 0x18242f1820502ee 0x13fa0a1c0730352 0x198c4b9840f027e))) (q (q (w 0xd2c4128bfb0642 0x50c093413f854a 0x1140bb813f0dd6 0x2e7445a412780e6) (w 0x1cc3db8045104a 0x7c09c413f824e 0x4c00a80890062 0x1f8c4b08b210022)) (q (w 0xca43f786af1a4e 0x1f944ed84930596 0x22d423f85dd0c72 0x49c0228db3069e) (w 0x1cc375813f069e 0x20943db8662824f 0x196a09cc2a50696 0x1cc0228139024e)))) (q (q (q (w 0x49c37587c2824f 0x23ca093c073008a 0x4e61bf8783071e 0x43c37b81310a71) (w 0xa2415a80e30d3a 0x349c39288791abe 0x235c73c82cb13b6 0x276c4f888a311d2)) (q (w 0x1b2439a85608263 0x4fe1958333129e 0x76c2bc8a7f0955 0x1fb409f85b7129a) (w 0x1f944ed89f112c2 0x18c43f184a90796 0x3eb478041438596 0xf9c08c80c912ae))) (q (q (w 0x16342c383c907c6 0x25847e5898d03a6 0xa2416586350fc6 0x2ae423f88d111c6) (w 0x3a7208cc355030e 0x15dc09c41a99f5a 0x224428d894d130e 0x76c0ec80e303d6)) (q (w 0x1f8c4b0898d056a 0xf3c483863b0fca 0xb2c1448119005e 0x225c43388e311a2) (w 0x122c194847f105e 0xd540d483fb02d6 0x1cc4c48045024e 0x3db4150411982ee))))) (q (q (q (q (w 0x12347d681cb0cd6 0x37409cc00b1172 0x96c66f81d30572 0xb2c31a87e312c2) (w 0x2fb45fa8bd683d7 0x16341d384ab0a6a 0x263415a81d301c6 0x1fac5d781eb0512)) (q (w 0x1abc3f184a912c2 0x7ae16586350fde 0xb340e985b70271 0x1f8c4b081eb0b0e) (w 0x1afa09cc2cb0c6a 0x1cc66f81eb83c6 0x6a4207813904b6 0xca402283550916))) (q (q (w 0x46403981271312 0x8140f58586840b 0x103c24583290272 0x11409383550352) (w 0x4e603981191312 0x23a453e878311c1 0x4c40d6876e83d7 0x1141aa816b09be)) (q (w 0xb2c7a681eb0286 0x6a40b583290b32 0x1fac3b286c7005e 0x1abc3f184a912c2) (w 0xd5431887e50fde 0x49c0398177008a 0x233a0f5c4df08fe 0x7ac46b8a7d0f06)))) (q (q (q (w 0x11fc31887eb0eca 0x1cc02283550352 0xf3c0938177005e 0x262424581190272) (w 0x15ec1d9894c8233 0x238c46889071826 0x178c417889710ce 0x18c43f589850c06)) (q (w 0xa345cf413988fe 0x30045dd813f12a6 0x1f9444788e90796 0x25843f589850fda) (w 0x18c43f184a91522 0x82c0ea8130827f 0xcac4c68f4d0286 0x1fbc35789610596))) (q (q (w 0xa243f184a91522 0x1f944ed89f1027e 0x6b435f41318c62 0x1b1c364870f03ba) (w 0x125209fc16b1116 0x1bb46938c5f17b2 0x1f8c25483cb13e2 0x15543f589851802)) (q (w 0x173c3f289db10f2 0x38d20a1c7ef0d5e 0x66c0a182c70a62 0x233c0e9813f065a) (w 0xf2c5d38bbb02d6 0x222c46b88cd1b66 0x178c2cc84df0262 0x12a43f58985005e)))))) (q (q (q (q (q (w 0x4e436386310fc6 0x4643018045024e 0x131a08cc07302ee 0x4c65ea860306a6) (w 0x4e62dd87c51901 0x33fc4fd8a7d1cfd 0x1fac3b2813908b2 0xd4c1e787370c62)) (q (w 0x11fc344848b1d32 0x5dc0228131005e 0x4f44ab85b88273 0x2ec43b74135826a) (w 0x3af209ac13509fe 0x4f620785ad09e6 0x4c439b848b026a 0x1dea09ac177008a))) (q (q (w 0x31fa09fc0451536 0xb1403e813d1762 0x178c5dd81d301e6 0x4e409a848b027e) (w 0x18c43f58985024e 0x31da079c0730232 0x4e407981358cfa 0x3ce03981270232)) (q (w 0x74c2c6825b0b0d 0x180c24582cb131a 0xba208cc8e50512 0x83c2d7812115fa) (w 0x7345d881c309fe 0x1e0c344848d003a 0x122c1e78b5711ea 0xb2c195898d03a6)))) (q (q (q (w 0x1c9447282891206 0x258408c802f0fca 0x234c23f86310fc6 0x3cc0bb8073024e) (w 0x1e0c09a81a8803b 0x122c1e78b5711ea 0x258408c802f003a 0x1cc0bb86310fc6)) (q (w 0x114727847f1206 0x7609380f311a6 0x178c5dd81d3001d 0x261472783530d12) (w 0x4c448986310fd6 0x1cc0bb8045003a 0x3634747400f81e6 0x16ec24689730e72))) (q (q (w 0x104c30480851f32 0x1cc093800f003b 0x504249400f808a 0x2c844ed89610d5e) (w 0xb2c3f287e30fde 0x223c47788cd0c72 0x1432079c82710be 0x3c03981770c06)) (q (w 0x243465588e28233 0x1b14121877e826b 0xe6c1e580f30666 0x1f8c53889f90952) (w 0x18e40b585550fca 0x223c47788cd19da 0x114462b40f390be 0x7644a780e3141e))))) (q (q (q (q (w 0x3d3469382b503b6 0x2a44144832b131a 0x27c427c85a70796 0x1c944b084a90d5e) (w 0x1f8c3f789db13f2 0x13e209cc6350fca 0x3cc09c82cb152a 0xa243ee40f3826a)) (q (w 0x13f40798476826b 0x4e62f88a2481e7 0x11426f811901e5 0x3ce23f800f024e) (w 0xd4c45a80110e15 0x49c725848b1d32 0x5dc02280f3001e 0x46605c8be481e7))) (q (q (w 0x3c07986090a19 0x3b3a007c07302ee 0x255c0b480b90192 0x103c0058fad1e02) (w 0x180c47689170352 0x2f54636818d030e 0x114348813111b6 0x3c03d86030d06)) (q (w 0x1cc093817708fe 0x3e3c00e85e081e7 0x2142098c031f32 0x3c03d860301e6) (w 0x5dc23f8073024e 0x3a72007c485008a 0x7633286691bf2 0x29142458f970791)))) (q (q (q (w 0x5dc3458053090a 0x622039c47f001e 0x1ee00884b1135a 0x178c3458a45008a) (w 0x14c0bb8a930c06 0x1ce039847f001e 0x744b9832319c9 0x1a1c245848d00fa)) (q (w 0x5dc54986030d16 0x1cc23f800f00a6 0x18344cf807a803b 0x1140bb86890bc6) (w 0x1ce007847f00a6 0x1b0a03dcbc311c1 0x1234263808103de 0xd5433e80530916))) (q (q (w 0x3c0f6804500e6 0x163c01f40f388fe 0x291434185e303fe 0x11fc029804502ee) (w 0x1ce0798073001e 0x14c245848d1709 0x3c039808508fe 0x49e3088bc081e7)) (q (w 0x3b7a09ec3870791 0x158c079413f82ce 0x506007847f00a6 0x65c03281610831) (w 0x50e04280fb0746 0x2b140a182df1829 0x19f402980f302ee 0x74039848d0282))))))) (q (q (q (q (q (q (w 0x1ce23f800f03da 0xefc03981ef19b1 0x3cc2c781410cfa 0x1ce007847f00a6) (w 0x2bea0a0c59115f5 0x14c03980f30b1e 0x1ce242800f08fe 0x11fc0f68d4700a5)) (q (w 0x3cc1e48e0c81e7 0x14c03986030916 0x3ce23f800f02ee 0x104c6018f8f0fb5) (w 0x50e5ea813106a6 0x143c22a87410b69 0x18c12c8ede8313 0x7040de85b50bc2))) (q (q (w 0x3a74763840f091a 0x3cc2c785870312 0x740a183550916 0x14c0398bd50c06) (w 0x3c0f6804502ee 0x18e2007c48508fe 0xaca00ec57b139a 0x4c3c5404594ce)) (q (w 0x1a1a039c0150022 0xd4409840f38696 0x182c7d7413197aa 0x5de14689668287) (w 0xad20c4c2c9118d 0x21f20b8c17102de 0x3c47341a98bce 0x7fe23f803c83d7)))) (q (q (q (w 0x816253885d1659 0x1a2105c1ff1835 0xa746e180cf04ae 0x19bc1ea85728433) (w 0xb7c29b80470546 0x253c18381530d6e 0x12bc62e83690d92 0x1bfc3fb873f0216)) (q (w 0x146c28f8a23143e 0x1c9c39587290172 0x23c4566821f1682 0x220c425820b03fe) (w 0xb240d380dd1166 0x24920ffc8df1196 0x1324029891b161e 0x14a105c7911c76))) (q (q (w 0x154a121c2df176a 0x1e6c1ef82598042 0x96e3be89db0eca 0xade48d885d1859) (w 0xb842698dd5023d 0x78410442cd819e 0x28ec48d4209839a 0x48e007812285d3)) (q (w 0xc864948969125d 0x151a1bfc43b0a15 0x29521c3c541001e 0x248a1d1c631139a) (w 0x125a1d4c91914ba 0x3e440af43ab8bee 0xf365a889fe877f 0x2e821eac59118f5))))) (q (q (q (q (w 0xefc08f43e789be 0x192c0fb8201057a 0xb6c06684d300be 0xefe2c88646823f) (w 0xa6a015c02b1c5d 0x33720e5c4870396 0x269c31287c7047a 0x103e1b983b4880f)) (q (w 0x384a209cb4111bd 0xb7c32444158b9a 0x3bec0344419898a 0x115628b891c88a3) (w 0x2d2222cca5b11d1 0x145c46a44778a2e 0x127664c85b6892f 0x2352263cb27117d))) (q (q (w 0x2d0447844d7866e 0xe6447f44f39196 0x13f63f4891089f3 0x13fe2db8ed10571) (w 0x143e60d8c991ded 0xc0c17e818d1a95 0x14d66e688dc8a63 0x33e229cc55711b1)) (q (w 0x281a2a0c8df164a 0x69c28b8547964a 0x232446e89391246 0x158e1cc89748ac3) (w 0x355a2b9c01b1415 0x15e647285778a3a 0x16ae49c89e11aad 0x123417c81e31415)))) (q (q (q (w 0x16ac46e45ad8916 0x246c10288ca8b57 0xd8433a420591be 0x16ac46443618caa) (w 0x170e59688ca8b57 0x17760d38c330a99 0x178649c85171245 0xfca2fbcb13119d)) (q (w 0x274440d43f38616 0x2a8448f45fb8fea 0x196e618880c8c1f 0x144c46f800f11a9) (w 0x112c20246958a3a 0x1405084e909ce 0x227c00788b2800b 0xffc2fc85a28d77))) (q (q (w 0x237c279891a8bf3 0x1afe5e1892289e7 0x11d41cc8c330aa5 0x61c0af46c3834e) (w 0x1b361708b6d1872 0x2372011c0230ce1 0x1b5e6d888ef0512 0x2462375c4f90925)) (q (w 0x1bb623e85ab8b56 0x158637682430ac1 0x1bb672784850eb5 0x2cb237bcb43140d) (w 0x12142a246ff8a26 0x540208a9b0986 0x2cba385c0110026 0x1c363ce879b178a)))))) (q (q (q (q (q (w 0x6640d3811d0ee1 0x1a2c45a870d0a9a 0x1e8c288803b0c92 0x2a6c261870b08fa) (w 0x4c00a80110082 0x1cae4d787968e17 0x2bea385c2df0e15 0x190e38586430c82)) (q (w 0x44321803b0f61 0x96a321c013002a 0x124c2e787498b9a 0x1cdc1cc875b9472) (w 0x39fc23a847d0f46 0x4c00880150992 0x190e32185910e16 0x4400a83d1170a))) (q (q (w 0x26d43ce854a8e17 0x3c45085131afe 0x1cdc23a86431c9e 0x315472c476f8e16) (w 0x393c38587370ede 0x261c395470b8c86 0x26d425685550afa 0x12c43388c611012)) (q (w 0x54044801f1536 0x300428e80130022 0x20245a286431c9e 0x393c72c851d0ce2) (w 0x163c17c476f8c86 0xbe43b7873685f3 0x4c00a870b1cfe 0xbe439b85ed0022)))) (q (q (q (w 0x4c00880151cb2 0x1caa17cc70b1cfe 0x12c426a8771165a 0x144c3858e7f1536) (w 0x443218e4f1142 0xbe400780150026 0xbe42ca83f685f3 0x4400a80410076)) (q (w 0xbe63858e7f0026 0x2bd21fbc5271745 0x31b2321cd6b0a4e 0x1ca385c2f90c62) (w 0x1042588cdf0aae 0x1cae00980150022 0x19aa3b7c75f0f2d 0x145c376477592ae))) (q (q (w 0x1a4c3cb46ed8a3a 0x2a6c25889d90cea 0x274400a80130022 0x4c00886ed0fc6) (w 0x31b2349c70b002a 0x1942376c2f91a62 0x2aac09084e9083e 0xc1c189831505fe)) (q (w 0x1cdc4d986c50dda 0x7c01884b119be 0x5400880410112 0x27e400788a10026) (w 0x1f8c25487e50e62 0x31b43498e590c62 0xc6c5f0404185f2 0x4427a814500c6))))) (q (q (q (q (w 0xcd4020841f8026 0x3c19486630666 0x1cda020c6931cb2 0x1bb63eb872b0aaa) (w 0x104385c75f1159 0x5140ad85688083 0x4420f8a0501b2 0x1c2c06cc0150026)) (q (w 0x4c00880410f2a 0x1a4c72c800f002a 0x3c06c40418652 0x1a4c72c870b0652) (w 0x31b402087f081b3 0x112c274404185f2 0xcd409086c509ce 0x109417f8aab0666))) (q (q (w 0x124c18383130cc6 0x19546ba8f570ca2 0x27e439880410f46 0x22d431887e513b6) (w 0x7c018832901b2 0x5400980110112 0x3c45082f918da 0x1f5a020c6931cb2)) (q (w 0x112c44a84050b36 0x1bc43b48b4f06ea 0x91c2128aab0d7a 0x27f432886550cc6) (w 0x12542498d751eae 0x1f944ed89f90e62 0x22400f80310c62 0x31b400a80130022)))) (q (q (q (w 0x396400788a105f2 0x7c18b40d98d26 0xb2c59081530112 0x22540ea82b2883f) (w 0x1bd4507869b129e 0x13a45a780a102f2 0x124c3988391083a 0x69c3b841d593b6)) (q (w 0x8fc1b683918fc2 0x7522cdc3070082 0x7c018841f0a2a 0x5400980110112) (w 0x1f8c4b080d90082 0x2c840a986350fca 0x228417c8c6d0596 0x166c3498e59001e))) (q (q (w 0x1fbc3578b210172 0xbe463682cb0c6a 0xc741c841d585ca 0x1e5402081d506d2) (w 0x4c00a801101b2 0x1fbc3578b210172 0xbe463682cb0c6a 0x1cdc28a895281b3)) (q (w 0x27c3eb872b06ee 0xee414485b702fa 0x258424980d90ed6 0x18d43f287e313b6) (w 0x22400f82cb1642 0x228417c8c6d0082 0x443498e59001e 0x443b78013002a))))))))) (q (q (q (q (q (q (q (q (w 0x97a06cc0150026 0x345c3ca831d0fc2 0x2c8431a80b90fca 0xb2c06c80130022) (w 0x5f600a82f918da 0x11c0ce81750215 0x1b64359812f0182 0x225434e89670dea)) (q (w 0x138c0a683750732 0x1cc450f849309ce 0x18d43f287ed13b6 0x5f4146828b1642) (w 0x4400f803105ca 0x3c45080150026 0xb2c06c86931cb2 0x1f92018c2f918da))) (q (q (w 0x31b416586350dda 0xa243498e5905f2 0x4400980310ed6 0x4c008876f002a) (w 0x12841504031802a 0x2c7c0e8832301b3 0x5401887a302fb 0x1fc20cec0130022)) (q (w 0x251c3b88db31a82 0x22840e8832300be 0x12a401887a3001e 0x1a4c72c86310fc6) (w 0x31b40098011002a 0xc2c66e41d585f2 0x2b1c2db83690f8e 0x1dc41638db3034e)))) (q (q (q (w 0x1dac02f8203128e 0x37bc70e841b038a 0x1cc5fc83590bbe 0x12c433585bd1a0a) (w 0x3c044803b003e 0x288c01887a30082 0x1abc3f189610fca 0x1a4c72c86310fde)) (q (w 0x31b40098011002a 0x754143819d05f2 0x31b40208ae8803f 0x57c08b404185f2) (w 0x1043b882dd019a 0xec54d801f060e 0x1fbc35780310f46 0x4c00880150c62))) (q (q (w 0x22d2008c2f918da 0x27e432880110b96 0xbe463686310fca 0x23ea008c011116a) (w 0x7ec04540138b7e 0x162200acead0d9a 0x2c4a00fca0b0712 0x8c46e4403194d2)) (q (w 0x338c0a28083031a 0x86406380cf0bae 0xb7c6148efb053a 0x38846e4403b863a) (w 0x1ce024809a8083 0x1ca044c4950c21 0x10cc2a5808909aa 0x8c47ba8069086e))))) (q (q (q (q (w 0xc0c21881bf0492 0x2e414d84e70242 0xc74170829d0192 0x201c3988809178a) (w 0x22a039c80d0fee 0x2412044c2e10396 0x2e4039809b892a 0x224345807390ba)) (q (w 0x33cc0f6829d0186 0x20245e282e1063a 0xc0c1a4814482bf 0x5120cec31d1b92) (w 0x19e20e5ccd310d2 0x178c0e582ff0652 0x255c7ba840d0b66 0x21740af8b090462))) (q (q (w 0x6fc201868b0112 0x30c0ce824900d2 0x32414d8cf303da 0x57e18e82e1053a) (w 0x24040cec4751c59 0x246c48789251eb2 0x7b4044815f0397 0xb8414e80c319e6)) (q (w 0x72a044c68b063a 0xb8418e8cf303da 0x30a472b415f8d16 0x10618e80408397) (w 0x1a2c18e81cb02bd 0x1f42a28f2082bf 0x7b426684870102 0xb8414e80c319e6)))) (q (q (q (w 0x1fc03e82f88397 0xd7417f41d58102 0x1ca0fdc1450862 0xa6c0df868b0396) (w 0x33cc0f680c30082 0xc74170829d0192 0x178c3388809178a 0x8c44ab840d0b66)) (q (w 0x72c42e81fb0106 0x1a4345808902be 0x1040df81d50492 0xa6c67981ed0192) (w 0xc74170829d0186 0x199c21d866880e7 0x104124806900e6 0xa740f680c90186))) (q (q (w 0xc741708cf30536 0x9346c5806880e7 0x199c334843b1bee 0x2bc6994089863a) (w 0x362c621806919c6 0x199c334843b002e 0x140401e415f863a 0x57c044800f0397)) (q (w 0x3622044c31d0cd2 0x3620afcd8b01a2 0x37dc0af8b1f0492 0x1a2c039831d0396) (w 0x2bcc47c40d98112 0x11fc01d415f9186 0x235a01dc0d90ad2 0x230c49689130aee)))))) (q (q (q (q (q (w 0x17b415786428397 0x23044f585551bba 0x3f46ad41fb8aee 0x190a07ec1fb11aa) (w 0x24144688bdb0bda 0x170c46f40fd81fa 0x3f60e5885d01fa 0x234c48d8f8b140d)) (q (w 0x3f60e580fd1222 0x72e0e28bb5090e 0x121c1c4858501f9 0x7140f681cb0c7a) (w 0x1fdc58740fd8652 0x82a0e5cd5b101a 0x21744f5890f1b52 0x24740e58c8283f7))) (q (q (w 0x11a423d81fb125a 0x119c0e981f703d2 0x121c1c48bbf0a7e 0x75407e834916b2) (w 0x16bc11685b10652 0x1941ac830305fe 0xa7405c80d11f0a 0xec0f682df0536)) (q (w 0xc7406c85690b7a 0xee044868b00e6 0x1ce4628b2d11b1 0xa72044c57711a9) (w 0xc746c440d985aa 0x72e1cc88ba81fb 0xee01d80b101f9 0x1a1a07ec08706b9)))) (q (q (q (w 0x75675b868508ca 0x224a0fdc3530021 0x82e44388ab16de 0x2f0210cc2d911b1) (w 0x9b433a424988ea 0x1d042dd425f8ce2 0xd4c6f8801084db 0x27146ad428786a2)) (q (w 0x26e46b5435d8a4e 0xb4c61c43919ab6 0x239414488d28807 0x235c56688c2883f) (w 0x149c491447b91d2 0x10a621485b28963 0x13722cdc9bd1d11 0x4226ec4a508fa))) (q (q (w 0x1f603e808100fe 0x29ea03fcdef123d 0x122c03e40818652 0x1baa2e1c48d0b63) (w 0x7dc2c64663978a 0x18442a546938b0a 0x1bb628b89008d9b 0x37ca385c5171401)) (q (w 0x337a395c0870c0a 0x2312136c60304da 0x194239bc8cb0bce 0xcfc339475f9996) (w 0x8b4181433f8bfe 0x2f1424a82f08bff 0x2e3c526476b936a 0x2414481876f9622))))) (q (q (q (q (w 0x14f4008477191e6 0x291c3438e250a7b 0xd3c1a680108ef7 0x1dee523877b0f07) (w 0x1d1a3c5c3590ccd 0x2c142a5812f0882 0x1e562f68d948e8f 0x28dc3cbcae511f1)) (q (w 0x23fc1af88f88f47 0x101a3d1c7a30f57 0x2a344d144078b9e 0x10142df8a031336) (w 0x112434d87190eda 0x139c2718cb90152 0x202c39887bd175e 0x3d1433881b7100e))) (q (q (w 0x293c2f68a5b0df6 0xe541cd8027168a 0x12471847b18aaa 0x1e462ca879107ea) (w 0x2fc0e28ac10d79 0x1e4426a88cb053e 0x250448d84ab074e 0xe3401389b5177a)) (q (w 0x125405c88b30736 0xec4784791978a 0x1bec051869b051e 0xe5401387911106) (w 0x240416f8bc5092a 0xe642aa868b0f62 0x9fc53c858a8f23 0x6440e8835b1042)))) (q (q (q (w 0x285472881e91bda 0x13cc2c5cac50b2a 0x1ede3e889410076 0x1e745e287910925) (w 0x3d6446581a70a9a 0x1edc029892d124a 0x7fa3c8c2df0922 0x217402987d10b16)) (q (w 0x246c01d84910f22 0x243a0ffc2df1282 0x1de20ffc1ff1c16 0x133c029885d0aaa) (w 0x193449688cb11be 0x7fc1df8b6f1aa6 0xec4a088f11236 0xada0ffc59505be))) (q (q (w 0x144c3f442b780a6 0x1f23c8c4ab095e 0x105a244c489090e 0x1ede2da85bb085e) (w 0x30123e1c487090a 0x117c2dc47db8c0a 0x26042db47dd8b6a 0xe4c4b545b78512)) (q (w 0x21407e43938d2e 0x17bc7a3862281fb 0x206e34686468fd3 0x24943288b711621) (w 0x164475648259272 0x22861708e3e912b 0x3e7c456c465070d 0x22d634586870d0a))))))) (q (q (q (q (q (q (w 0xa7249dc00f0a15 0xe1a4adc0c905a6 0x2164244496d832a 0x94e1298ae092eb) (w 0x29044c587ad0021 0x196e32d88348f5b 0x1e2a4bec0d3168d 0xdfc333478b864a)) (q (w 0x1ab45cb437f8cd2 0xcbc1848e4c8d5b 0x3a046594981865a 0x72c45e498991f6) (w 0x2bc0ab80408397 0x10618e8d610606 0x240c4688e910ef1 0x281c48f40af91c6))) (q (q (w 0x654341477991b2 0x104c465498d8d0a 0x145c482441391e2 0x16de19585b6932f) (w 0x28b20f8ce9903e1 0x2e54526499f89b2 0x118457b49ad875e 0x6541c381d51006)) (q (w 0x200e684860316fa 0x9dc643813d0bb5 0x9de1ff8e18827b 0x2e5a2edc1e31c21) (w 0x25fc65b49b394d2 0xf1c57b49b98efa 0x182c00843c79d32 0x38a43e149c58c12)))) (q (q (q (w 0x2e5c47f49cd8912 0x2b9c46549fb9192 0x266425b8bb49403 0x2e3c58d4a0b8912) (w 0xb8c1df4a258aa2 0x240450e892c945b 0x24fe16f893e943b 0x291e03283591d79)) (q (w 0x291c068893f0b61 0xb645da40d188fe 0x299e6598eea8b63 0x15e645c85791199) (w 0x14a068c48d01a1 0x39b253cc47f158a 0x23c446f8289137a 0x3c744674a7b9266))) (q (q (w 0x3c744704a7d91a2 0x44453e828911c6 0x245428e865a8223 0x299a53ec8eb186a) (w 0x44428785571102 0x3c01e8a7b14fa 0x121423f80d114f2 0xf2422b8f048223)) (q (w 0xb0415e80ef1d2e 0x122c246807d03de 0xb6c029800f007a 0x34453c8111002a) (w 0x73c03e403d88fe 0x11fc245848d027e 0xf601e89730646 0x1644068c68d15f5))))) (q (q (q (q (w 0xf4007805301df 0x134c1718bb48223 0xc8e34a88d2827f 0x115e01e800f01dd) (w 0x24ca245c68d187d 0x3c40d448d943a 0x1eaa34ac2df007a 0x3a8c2468edb1706)) (q (w 0x123423e82e8891b 0x1a542ca800f007a 0x14a088c4570222 0x1464645445788fe) (w 0x1c54362805b1346 0xfa02dc74d0ea6 0x29dc244403f832a 0xf2246c2db01e2))) (q (q (w 0xc9414e469598ee 0x19a42848c428e2b 0x25c458f86648a13 0x192a18fc509063e) (w 0x334761481b89a6 0x88c3ee84169103 0x141c58f85d91de6 0x1d541db45078902)) (q (w 0x9b63e2826c92e3 0x1a6600886050d31 0x1a3460c49738c0e 0x299e2938dfa943b) (w 0x120e241848100f9 0x243447189f71179 0x246454f890294ef 0x29ee19589f694f3)))) (q (q (q (w 0x12b452680dd1175 0x23221f5cfcd07d6 0x150c49c4a7d834e 0x19c441a8ebe8a87) (w 0x23fc1fb891894ff 0xfde49c892b1246 0x2a0e49185131231 0x50a546c5291a5d)) (q (w 0x50e0438083070e 0x130a54ac42114e1 0x3e21dec3bd0996 0x5c0a340f9802e) (w 0x5e00b8144828f 0x51207dc01901f5 0x27403e40198032 0x2d605a807c813b))) (q (q (w 0x1f2058c0b100f9 0x30c03e40b7816e 0x3d607a807c8187 0x1f209dc13b00f9) (w 0x31c03e4137826e 0x31e0078c1080fb 0x16ca0a2cbb10b85 0x51428344c38c06)) (q (w 0x141e24285ac828b 0x48a2d6c55d0bf1 0x180c13641238222 0x17e62ab8f2484db) (w 0x25224ec2a50939 0x15543f440958a3a 0xfae25383ea8fd3 0x101a2c5ce3b0b15)))))) (q (q (q (q (q (w 0x3d1462f405980b2 0x2a6e0f78482880f 0x241a54fc68b0d09 0x2a9647c892b1c46) (w 0x2392559c71103bd 0xce43394ab588fa 0x2fc5904ab98bea 0x4bc0388404959b)) (q (w 0x171c27384e3000a 0x1da437884e306ea 0x109444782471556 0x19540a984930ca2) (w 0x2b52002c827092a 0x173c142848f0f96 0x98c36240718732 0x7ac478424788a6))) (q (q (w 0x109628b8a7e83d7 0xfd46748087049d 0x353c02484d50b2a 0x238a127c2e311d2) (w 0x22c423e88e11882 0x293c1d381d3049e 0x20245a285ed08b2 0x23c422b88e7084a)) (q (w 0x11f4471424f91d2 0x23846bf8b1311ca 0x23a45e289b51eb2 0x23bc530845711ce) (w 0x23940ce88e287eb 0x3d645ae8c6f11c2 0xb8c1fa824f0d16 0x238a1fac45711ce)))) (q (q (q (w 0x23841fa88b90d86 0x2392413c70908b3 0x135426488b91716 0x29443ff87f71432) (w 0x239c41388ef08b2 0x1e4528445980a6 0x116412740798a26 0x2f143d88492904f)) (q (w 0x1e5628b87951012 0x15343cc89d114fd 0x209c45c8517034e 0x14c473845911e2) (w 0x69c12788b888b3 0x19c440687f70a9a 0x23a447885170bda 0x93c23f88e6849f))) (q (q (w 0xac632424f88b2 0x2cac6bf402b8a12 0x25b2413c5130a13 0x178c341868503aa) (w 0x12bc3c489851a9e 0x23a44728ed1075e 0x191447088cd07ea 0x116420c8459049e)) (q (w 0x1fdc5cb88e08833 0x23bc52887ff1c16 0xfd445c84190d16 0x23ba20cc24f08b2) (w 0x23ac4fc8a510056 0x144c6bf888d0f0a 0x239c32484c511ca 0x38ec47082d9001e))))) (q (q (q (q (w 0x25b65b88b96911b 0xfd447788b914a2 0x38ec470888d0d16 0x23a422c824f0832) (w 0xfd65c78d7e849f 0x2f144fc87310009 0x165a4879d0f36 0x106628b8b250849)) (q (w 0x18a42fa86c50829 0x109623a8d9f183e 0x3e222cc5231e9d 0xaf44d780f98322) (w 0x11f42418a9b111b 0x73c6cd4a6185aa 0x128414e829f0cc2 0x298412741cf8906))) (q (q (w 0xb540f7888c8943 0x73c25246618906 0x12842698c23019a 0x208454441cf85aa) (w 0xa7c12a85911ca2 0x1f6409f804b053a 0x73c251824f05aa 0x15dc37f81ea839f)) (q (w 0x233445c8ab503d7 0x108440941cf839e 0x253c189860112d6 0xdb462e836f066e) (w 0x4fc0e74255888e 0x144c00241cf849e 0x23bc346800f11ce 0x1e62002c1cf11c6)))) (q (q (q (w 0x1a2c4788d831aaa 0x23944708475000a 0x93c7568a53158a 0x281c24288e6800b) (w 0x23845cb879913a2 0x1a2c47885790992 0x22e4152864b0c8e 0x2392223c2df000a)) (q (w 0x1600288b903d6 0x73c4718e0f00f5 0x164422388ef000a 0x2d9c4014005849e) (w 0x141ea88cc80f7 0xb6c3e84005849e 0x7ae1d38d7c839f 0x3532127c52d16b5))) (q (q (w 0x5ca223ca110bfa 0x5ce2f7861b1576 0x152c2a6842303e5 0x2cc0c5801883e7) (w 0x2cc0c580168167 0x134c16681848167 0x250c2444185819a 0x108e5a58488859b)) (q (w 0x14f2250c2e11035 0xb4c67944a38a76 0x1604135857a8a5b 0x15e623e88d28a7b) (w 0x167e3af859f1579 0x292a2fecb811b29 0x210425948038b22 0x250e78388ce911b)))))))) (q (q (q (q (q (q (w 0x184a508c27f1dad 0x55c05946138be2 0x24b44de8f029497 0x34f44984a539272) (w 0x1a141a684a294c3 0x309c6784a9b8d06 0x11fc0f64ab58a26 0x2b8e20284e29577)) (q (w 0x149629285290d91 0x362294c5931511 0x1a346e54ae7860e 0x2bd65cb890095d3) (w 0x125432a80b915cd 0x2bf6702879a95cf 0x24aa58dc3991025 0x17944984b2b9e26))) (q (q (w 0x1e44614b2f9256 0x23e42f288fa9677 0x25b64b686509687 0x1fdc588847d1225) (w 0x247455286510ffe 0x2cbc5a18ea30f52 0x2d1e23e8914954b 0x1fec6e889b51afe)) (q (w 0x179448f86511c46 0x3a8c5a18b2f154a 0x48e2ca81230f52 0x612552ccc71259) (w 0x1644091418585c2 0x2d3e6a088ce8247 0x267a5a8c5911549 0x10ac4d7499f8d16)))) (q (q (q (w 0x17944d6891496b3 0x367c06d8180935b 0x1cc45d78c8b15aa 0x57c3cd879f0f4a) (w 0x247448988c3034e 0x26b441d88a310e6 0x7dc71b841b1686 0x38bc2de8b5903a6)) (q (w 0x354c2c8899f0f52 0x2a4c2518511007a 0x10fc54f834b000a 0x1a2c4c68f810022) (w 0x241a0c0c5e30246 0x11d448e89131c5a 0x37443c389149147 0x2d0c451899f8bca))) (q (q (w 0x308c2c88123007a 0x3e04251818117ce 0x2d44091868b1526 0xec0ea41818bc6) (w 0x263454983870d16 0x178c5a881d58d16 0x1222451c1810246 0x228c25184bb108a)) (q (w 0x48c2f18b511526 0x57c2f287628977 0x1ea44d487af0fee 0x374448348459686) (w 0x80c0e288451147 0x1444025847d05be 0x128c138827b0976 0x178c5a88a9f1526))))) (q (q (q (q (w 0x1a2c5ae85950246 0x3ada25dcb510246 0xe1c0c08a9f0076 0x1a2c4c68a930976) (w 0x6065a885e30246 0x196a25dcc351c59 0x179c48f8517186a 0x60476d858f007a)) (q (w 0x48e091803b000a 0x288c4ed83ab0add 0xeae2f3891e8303 0x1e644e883d51e2d) (w 0x3b6c14c85170a9a 0x15be01e83ab0bce 0x325c3bc8d0b0465 0x145c2f385e3091a))) (q (q (w 0xf41d58edb0ade 0x39443284e2908b 0x1cc43fb8e951b3a 0x203437b8391136a) (w 0x23647888809100e 0x145c45388770ef2 0x73c25d82328def 0x15bc42289150dee)) (q (w 0x17d42f38edb1a8a 0x73e01e83ab0be6 0x2d1a119c1230942 0x1cdc40188d90aee) (w 0x19b42f181cf0466 0x3b6a0e7c5e71db6 0x19b40e7868d0282 0xca43fb83a0839f)))) (q (q (q (w 0x25044b68b428467 0x179446185c105be 0x1ffc78f8b428743 0x244c32884d50a26) (w 0x48c1708ead0c96 0x73c552800f123a 0x29221d5c9270b82 0x139c47483070242)) (q (w 0x27e43988d1f0cae 0x1bfc2a688d70f36 0xe840d389130a26 0x24742e083ab1186) (w 0x73c552800f124e 0x245410c89408743 0x15343578513154e 0x1452186551002))) (q (q (w 0x2e5c47d8299123e 0x73c552800f15fa 0xdb210cc5e5118a 0x236419486af0592) (w 0x194401686891002 0x153430f861b0a22 0x2bf40d385e30aa6 0xa660e78aa50bca)) (q (w 0x192c4cf84d511f5 0x23141708ead1036 0xa662f281230532 0x228c7ac8bc31685) (w 0x48c14c82190942 0x1a2c57d42198742 0x8640918b2f0533 0x27ea10cc1cf154a)))))) (q (q (w 0x2f143cd87fb0ca2 0x12dc32543a193b6 0xb7c09185e30b0a 0x118454943ab8432) (w 0x12de0e78eb88943 0x12dc01e8e2d1249 0xeac48d8475121e 0x289225bc1cf1202)) (w 0x237c088891b10ba 0x4fc46581a71006 0xeac23a82190bc6 0x12de25b81cf1202)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,16711630906),(4,15089733908562725355524),(5,16980213949),(6,229254751510547),(7,2089179),(8,13825851550),(9,128656283115592),(10,136903627563161),(11,981874339568910491),(12,981891931754954907),(14,4464607518428148318263),(15,1044962121505898662),(16,41784394915849),(17,8458710629299623767830211793649670),(18,23891640325),(20,1441184869865873447),(21,140754468823253),(22,1148548761762881719),(23,1049465171914481850),(24,23690125385),(29,16980582587),(30,139104932937947),(31,1044962122109927615),(32,1139530565042913444),(34,767594764003532456677125578802),(35,17717329929),(37,13423018121),(41,136904634491092),(44,7464808180701046178133228709347332),(45,31608596902251279906180149597785447089935535357956),(46,11007107220),(47,14295531673),(48,1071986469458370723),(52,13691617436),(56,5704851501),(57,8633895965198249607255),(58,14942214005766452543494),(59,210015244574799),(60,562999987039543321),(61,1153061708111863994),(62,117111008805013),(63,1053962167693033508),(64,105011884269662),(68,8043600141094574809113),(69,118209782268057),(70,572011035054530615),(74,572004986129989654),(75,1148520721666203814),(76,119860593524939),(77,1531343734301212692),(78,13020446739),(85,15532383704339938705427),(86,106663500767381),(87,4746653364357915760769616652697625),(88,13020446869),(89,119857237680279),(90,13020446871),(91,13020446875),(96,1243008891927830546),(97,106663500783765),(98,9371999958215322099796),(99,140203772371034),(104,139654890201320),(108,136901815623828),(115,10256632915856673923090),(116,84023517559932823028293650),(117,194072326029371),(118,873798943896707223),(119,139654890201319),(121,1153061707239088311),(122,968380584794800279),(124,963875334557728919),(125,963877534856052887),(126,139651869827254),(129,56630553681970),(132,153941828894725),(134,106397278542245781333016608),(135,2096685877392175790293575382164770596470628303190481747972),(136,16712024283),(140,7416419867933875027989),(143,136903493345433),(145,136904903041135),(147,7822320275905183580244),(152,9408897950512796254391),(154,66527366176823),(155,873801142919995547),(156,196819494035503),(157,873801142920011931),(158,4827795387310923906688518142222511),(159,136904701550745),(160,17181909223),(161,1148547111958536367),(162,1139539913173803171),(163,981886984288190619),(168,1441185969377509405),(170,309518259229370525263004221444),(175,12987543765767183712350),(179,14832402589),(184,11437233557518980227103),(185,7139683036121138299726051246391300),(187,117570471175466436234625028),(190,16980353237),(192,1878102206260617284),(194,136903493099656),(196,1116976278525124663),(199,122608164495519),(205,233653469503535),(206,50033618231369),(207,12987768866575594233864),(209,193520354959385),(212,199020128329802),(213,10805805208),(228,160531650748450),(229,954873082366435352),(231,136904902172783),(234,9408979025202767380662),(235,196819493969955),(238,1324087980348203042),(239,1324114368627269666),(243,1117002666804420677),(245,188029843759191),(246,136903896236219),(248,9408767324130819629230),(249,7139678079826586862338417946050564),(253,1148531167496429742),(254,7969930299079092805797),(255,1144053410284773502),(258,9371927891823178219646),(259,11437553315291949621286),(260,1044936280901968008),(261,1152987480136548369),(268,136904903016559),(270,1342130966160039973),(271,391845606865444884),(272,846779545894019226),(281,1932184443846909984),(284,136904970133679),(288,202317522141229),(289,136903896269012),(291,117572131562575955409108998),(292,68726859595849),(295,210015244476447),(296,12685025454),(297,69826169724950),(298,17879147430219820314308886251447854690195784974919614718853124),(300,1585311054400159753),(301,12581039788026445201452),(303,210015244501039),(308,1720571878760570927),(310,9408897950511454011578),(311,128452426897000134244384806),(315,17780270328602092265278209970992627716),(318,9371999959316109574342),(323,9408884439712504733879),(329,163425616602532670644250787844),(331,954863182198333499),(332,140204713124072),(344,8053252101),(347,628948804075710351098220699721),(358,127558852731078),(372,1144052859253997654),(375,1144052859253735478),(376,103371644043211582743494740),(379,3615985224645498855479),(380,136903023509662),(384,69826169618494),(391,427415423581759406123752360328824545656836),(392,1148544913472151727),(395,307032101584110996091390001156),(399,1153060608600088763),(400,13208985778141923311654),(401,117659958763574),(415,1720444883556589615),(416,210015244214303),(417,115463853326510728799469615),(418,115463853326510728799469599),(427,139650796044470),(428,15906717853),(430,572007186294161470),(431,8523849831),(432,14095023909999875964961),(446,3652793136153727483908),(447,9445872496306011209884),(448,1049456374747553989),(449,119860593516741),(451,122609909481630),(456,572007186294095894),(457,7971157823259966379557825250639876),(459,180325074935878),(462,11953868503918762827842),(464,1535866024821457004),(465,66527366266918),(466,1148518522038804630),(468,12987642854858751442976),(469,136904902893679),(474,12027664488512367419458),(475,12027736546106405347394),(476,1396148323836420118),(478,8191322756459869184150),(479,140754200355000),(482,1071983719337189542),(483,77077802691061419875950755),(484,963883583378350274),(485,188023401275471),(486,12618694447190434889815),(487,1035945575865442498),(489,1459212463790161989),(490,16711999671),(492,22884892745),(493,1477227411921223688),(496,1720444883825385559),(499,117661972586587),(500,14094370921041806483550),(501,103371643980144692064665687),(502,1612347497383387183),(504,104465954168995),(505,14499483149046451929092),(506,1589827299418234953),(507,76776087740489877633433724),(508,10000212053),(513,118210252169369),(515,3991973603156778133482979625357068007790215172),(516,112162736734356),(519,12027664488512367419461),(520,932356736383549611),(521,76773652554063076068671575),(522,1747456580682645508),(524,1035930177400168480),(527,963872587053187123),(529,1040449724174753942),(530,61147063865267412328170725057044201476),(531,15495751454661412470852),(532,1071986469458550989),(533,14966522007),(536,103366643802266),(540,130305551278274),(542,1040445327000658083),(546,202317388046415),(547,14094924830806597451855),(550,1441211808303480877),(552,112162804007068),(554,1035947769586303071),(555,16711991515),(556,193522569969695),(561,109961363914785),(565,1044962119492329608),(567,193520355352649),(568,1441185969646010413),(571,193522570059849),(572,127558852796623),(573,93700237360177263883894871),(577,1745058),(580,1761442),(581,9372081033455318261973),(582,1121523315238166681),(583,27985092676),(587,981884782848499766),(589,14462675240287337824262),(590,11438125272444625674278),(591,8518926503552940556715351997464580),(592,9408979025202767323335),(593,140202699579566),(596,3383639),(600,9298140867695691423831),(602,193522570027085),(603,1144051210254876783),(604,136904768561305),(606,1486237360290619461),(607,66527634784335),(608,9408879931715770310831),(609,1148547663124029642),(611,1585384726779904086),(619,981884782848458815),(622,74961518342876125981769876),(630,1148547663124029610),(631,12617719829),(632,563016481123041336),(633,76774685589762096732553310),(634,8633932013241286017178),(635,127254089670633742439333892),(636,1135017065582338117),(637,193134968324319696343904960528),(638,8043744286523381202967),(639,767587508751158529750236323878),(643,127558852763848),(644,3800452667582758592544),(646,1148556460089524446),(647,139650460467263),(658,119687161433097691044380678),(660,8523301086746266435720),(662,117110606323865),(663,1540300897388191817),(664,9372022453122037629098),(665,1585418807747452946),(666,1135009372893061174),(667,534977051501762795910669878080344730681348),(668,128655075074102),(670,1612345298024710191),(671,139652943790294),(672,76773504583757980559130656),(673,1144052856032034879),(675,572008835829915680),(687,463922444504686642),(688,76776087826057168893968508),(689,46734143701000),(692,139104060407995),(696,1603372184301748292),(697,8560329699376321839267),(699,69824827285529),(700,117110202875958),(709,76775977064519687275479223),(717,1531363525511413886),(718,186929594695765),(719,37783027526589115167105074),(720,90069069184355891866329122),(723,22952984583),(725,9372081014210508816508),(726,13355929156956256428111),(728,136904701575351),(731,441385202833874982),(737,1794210),(738,202317522362413),(740,195720251088973),(744,202318529019949),(749,127008023060643),(750,51682751315993),(752,1144052858447954015),(763,1531333836683255862),(764,58830784995401),(765,1715973724824395870),(766,1661898088870797399),(767,1058449279075770522),(768,2555858464789129534723152861593606),(771,129208187412655),(775,1711496515891994714),(776,116561655005265),(777,14462747309973788819462),(779,1148545463832142019),(780,1153060608600137915),(790,28991832114),(796,25233924151),(799,1139513518182981717),(801,572017631923200022),(802,140754200207561),(812,208923115102268),(813,69825297252411),(816,9187518997883319148696),(817,1896153995010867285),(823,193521361985568),(827,1720444884026638395),(841,130857387475109),(842,140754468937947),(843,14499438098204019703812),(844,8671014676764122529950),(845,14647012050793696116740),(846,14794586003383372529668),(847,14942159955973048942596),(848,199568743301168),(849,14794631044877875544068),(850,15089787958356128956422),(851,900819989421531190),(852,572015983461122086),(853,24763940944),(854,59378527240217),(855,3547457),(856,3137661),(858,140754200223945),(859,3252489),(860,23891632196),(861,8456454161),(862,14610163604140780027908),(863,1135026958905286729),(864,14942204997467551956996),(865,5704851481),(866,14351918195407746891782),(867,14362288135),(868,14610172612439680614406),(869,15495535255487798001684),(870,1585383630489501780),(871,210030344265807),(872,14646976032994008252434),(873,108210667235641126965149743),(875,93701049016916505224740902),(877,3186967),(879,3252503),(880,59380205125682),(881,3350807),(883,968375087236669593),(884,128655075156022),(885,1531362425193857109),(886,1144024262890971208),(887,3547417),(888,3186971),(889,188421),(892,28454961202),(893,28253634610),(894,28723396658),(895,50033617985561),(897,3219749),(898,3252517),(900,140204713124041),(901,1715941283123912759),(902,194076151357525),(903,3252519),(905,209464347910182),(906,139100570230932),(907,3219755),(909,3568263526443546791099684667418792828747341842),(911,3514715),(912,3547451),(913,3383643),(914,3416379),(916,3449143),(917,71032915230477703850590370),(918,7181344845),(919,193520355319840),(920,3416411),(922,3219787),(924,102266259726501),(928,102266125508775),(929,2695489),(930,25233924121),(931,479135186802387433974197980284826299883538),(932,12581170394614662201388),(933,136903694819481),(935,3219781),(936,3318085),(938,3187015),(940,3252551),(941,463917496232648772),(943,563009333358190666),(944,102816686727343),(945,12987561780165693227102),(946,3481929),(947,3514697),(948,3187019),(949,127247928980600508943941652),(951,463922444773285961),(952,65894353330333916787884116),(954,1139539913106489500),(957,1153061707843297467),(959,25502392380),(960,4685959442312767201359),(961,140201558532283),(963,56630687998025),(965,140754468815005),(967,1144052860529082551),(968,12618554831201859461190),(970,572013783632502869),(971,1035937872303865941),(976,180325611806790),(977,9298194951023595602005),(980,15705358435),(981,1135033563357372488),(982,1153061708111732919),(984,127244128451356887637205061),(986,210015244574814),(987,8781708644858772078762),(989,3383659),(990,3416427),(992,3481963),(993,1071985918360535210),(994,130857655943341),(995,195720317820963),(999,3023201),(1000,1121523314298650777),(1001,1612349146650828835),(1002,1053944579600760895),(1003,27985199154),(1004,1121523315104096440),(1005,1058472920455176358),(1006,129758144356522),(1007,1148544913472184495),(1008,12617719956),(1011,53881774612516),(1012,1657521482702315599),(1016,14295179350),(1017,60480320872521),(1019,3514721),(1020,954863186761908281),(1025,136905171460279),(1026,1720444882952609847),(1032,33249445000046867095617609),(1033,195720318378052),(1034,9150639005131887558712),(1035,1612347497383649353),(1036,1441211807900737568),(1037,1121523864859771033),(1038,968377284984799384),(1040,12819243180),(1042,76776087686396097455644745),(1043,463920795237294112),(1044,111229809516710255802687512),(1046,1630362445917511754),(1048,896345363866272971666406260810),(1050,210015244501051),(1052,1053946229137195179),(1054,1035945570563047519),(1056,30830375736082308503060484),(1060,103371791617131180762841143),(1062,896339319089528878440542552106),(1063,17613853160288775911932482322849480708),(1064,25301082143),(1065,103371644043178590817992759),(1066,24482445145825900224364548),(1068,1071985916682657955),(1070,139652608213087),(1072,119861129764959),(1076,104465886863513),(1078,981902380738797652),(1080,126458199302230),(1082,126458065084500),(1084,22817710157),(1086,199018987479114),(1088,117110270623897),(1090,202317522370607),(1092,569483248557709473859642834972),(1094,56826565858343750326584993234978750468),(1096,2089303612203088261587729672962052),(1098,136904701567129),(1100,945879890288338208386951086135),(1102,131405465313438),(1104,136901815410841),(1106,195724143730791),(1108,8560329686730864517286),(1110,131406606549150),(1112,136903627710617),(1114,77078356174458872433131710),(1181,1148539415243096220),(1182,1076488969238724799),(1183,16711442580),(1184,136903627710648),(1185,15385485377461375533115),(1186,127558852591727),(1187,12617965732),(1188,66527030607922),(1189,1058450378587398298),(1190,20106804756345199368739488912499589124),(1191,14462598659850004201478),(1192,1582191371073917402547305542893572),(1193,2089281327771555914135819929124868),(1194,1720444884026351671),(1195,139104127639708),(1196,4058770141607283581001),(1197,103366375219353),(1198,2809977),(1199,195724143591522),(1200,3383607),(1201,6161757490262521077810),(1202,1747412050193326098),(1203,14351864145614343290884),(1204,196819762864166),(1205,14499483139698522718212),(1207,1071985916615409820),(1208,14352026299393808851010),(1209,1058473471284682910),(1210,1071985918360404155),(1211,16913375389),(1212,27985092628),(1213,423386199433461828),(1214,9187302777265335361559),(1215,3481957),(1216,2988656300256535822340),(1217,22818234453),(1218,3481959),(1219,2089303614319446410256819423412228),(1220,14094366424590548197448),(1221,1153061708111470767),(1222,140754603065503),(1223,186922681212953),(1224,1144052859253768250),(1225,1148554809680781487),(1226,37782990633100968016298044),(1227,981901275522916436),(1228,136904701427875),(1229,199018987479082),(1230,1071985917487964323),(1232,3320792278522405650501),(1233,1342104578082299938),(1234,1769969080590188548),(1235,195720318345252),(1236,1603335349118509092),(1237,3383655),(1239,136901479940246),(1240,1035911485702774808),(1241,22884720665),(1242,3449175),(1243,69825901346866),(1244,187473913880649),(1245,13209409044480025878607),(1246,1144030867007455301),(1247,27649843256),(1248,544996034964029478),(1249,3383611),(1250,140203773485214),(1251,66527366152197),(1252,13208364209366475857993),(1253,544996035299770424),(1254,1071985918360535198),(1255,544996034964373574),(1256,3383679),(1257,69827109412951),(1258,572023680042254392),(1259,16712007896),(1260,210015244501047),(1261,3416405),(1262,1396148323836420134),(1263,2924885),(1264,1144052858179518559),(1265,27716763698),(1266,3514709),(1267,12282282134),(1268,572023680512278584),(1269,572013783833624614),(1270,210015244476478),(1271,210015244443703),(1272,22817710085),(1273,1153058408234655928),(1274,1121523864994226360),(1275,562984042241654809),(1276,3416445),(1277,1585405620722532476),(1278,25502392379),(1279,136901949841558),(1280,1144052859253489688),(1281,572016533485371440),(1282,139100973129882),(1283,210015244476471),(1284,227057674674255),(1285,136904701567160),(1286,195721459195940),(1287,3219739),(1288,131405465510039),(1289,210015244443710),(1290,15503646870),(1291,210015244378174),(1292,16711876809),(1293,3449209),(1294,9372081033455251038361),(1295,3514649),(1296,25703719020),(1297,3416421),(1298,3468379743009133297689),(1299,544987237797265430),(1300,18858582072),(1301,7464768566619973693570594738765830),(1302,140754200354969),(1303,66527702081604),(1304,23623090207),(1305,2891897),(1306,382849953355268116),(1307,69825901346889),(1308,59380540809289),(1309,1135033564296896598),(1310,3137657),(1311,8120868941),(1312,1153061708111732943),(1313,1053944575775555645),(1314,1153061707843354831),(1315,139103926190237),(1316,1148521271623344282),(1317,119857170538645),(1318,1540287703718486089),(1319,196821105041446),(1320,3113085),(1321,9372081023008615497854),(1322,196819494158374),(1323,136904768684215),(1324,196819964190790),(1325,196821105041478),(1326,193520154107936),(1327,140212620121136935216862573005727053430788),(1328,13356577745123197026346),(1329,2793597),(1330,140754200207513),(1331,7896026188505233973311),(1332,2892117),(1333,23892639749),(1334,1720477324451766382),(1335,190221619224602),(1336,8120868932),(1337,1720444882482847799),(1338,130857387212871),(1339,76170148892961990068650040),(1340,9298122900025352306708),(1341,562982392772878361),(1342,138548666662945),(1343,1720501513976012894),(1344,2924665),(1345,1135026967227105375),(1346,9372067505057135509588),(1347,195720318345284),(1348,8560329682882506653832),(1349,210015244443679),(1350,1540281106178695199),(1351,139648178307105),(1352,188022327271455),(1353,1148557009912447198),(1354,66526158397517),(1355,15532581896262875619353),(1356,8389410884),(1357,1153061708313059515),(1358,8120868884),(1359,1148557009912447166),(1360,25502392427),(1361,60153611234756722313873060126095933474),(1362,1144042963648626799),(1364,138554371563692),(1365,14315015698961427202052),(1366,130857387499718),(1367,1261038133911404552),(1368,1603420021513486404),(1369,1819510327638024226),(1370,12988048108997702787093),(1371,188029843726358),(1372,25636626479),(1373,16711901371),(1374,68726725296178),(1375,563010433741979690),(1376,195719646781476),(1377,66527702081572),(1378,136904701452441),(1379,1441185969377484837),(1380,13355938164705535516714),(1381,8389451826),(1382,544982287914344473),(1383,1603340847549096009),(1384,28317832031714857941190544562782150670487830790150),(1385,616566079173746092972782928038),(1386,202317387866160),(1387,202317522370633),(1388,136901815623844),(1389,14094276359191110991956),(1390,572025879535648827),(1391,127558852329543),(1392,210015244607575),(1393,856754247476734489161519169602),(1394,6308929609),(1395,14021056856794044801109),(1396,1144052860529213623),(1397,11806488197316097802265),(1398,11437553315291882373142),(1399,210015244476475),(1400,195720318378020),(1401,193520355319833),(1402,1585406720233947161),(1403,1071983718196240547),(1404,66527702040612),(1405,17181909224),(1406,2891901),(1407,140754602934383),(1408,140754602025055),(1409,8560226109437798056007),(1410,23623032863),(1411,210015244607582),(1412,136901748514991),(1413,9408884413872773292168),(1414,24696717357),(1415,193520154107984),(1416,193520154107977),(1417,22817710153),(1418,68726859554886),(1419,207264518987831),(1420,1540282755446349903),(1421,1603340848153141321),(1422,9334912792741924946078),(1423,139103053717676),(1424,66526158192660),(1425,3088727),(1426,25703464992),(1427,23623090201),(1428,27918057497),(1429,1144052859253260399),(1430,51682885427225),(1431,1135035764393869423),(1432,25300811808),(1433,544989434941472823),(1434,8120942617),(1435,81921737138232),(1436,101714825781333),(1437,69518843001045619871244373),(1438,463922444504834121),(1439,4685968450060233957431),(1440,423386197688508441),(1442,3449191),(1444,23623090249),(1445,1040435979809480854),(1446,1121523864994128056),(1447,103370537094385444057579545),(1449,11585127268431583174682),(1450,127006345199799),(1451,8120868937),(1454,140754200223897),(1455,995413729377616028),(1458,14094897809208229158973),(1459,1153061708111864023),(1460,13135613105516153839689),(1461,196819762864198),(1463,140754200109209),(1464,3121505),(1465,68725785460768),(1466,25636626463),(1467,136901479096343),(1468,9298194910891220082782),(1469,25703718972),(1470,1153061708111864030),(1471,188572553052192),(1475,209463877877798),(1476,8389599288),(1478,27985420396),(1481,23622975513),(1483,23622918169),(1484,4058747620860099223622),(1485,1441220604396503085),(1486,1024121),(1488,119861130461347),(1490,10773362440047520178213),(1491,1612349146651091017),(1493,210015244632123),(1495,3481969),(1498,136904701575352),(1499,202318529019984),(1500,66527634612279),(1501,196819964190758),(1502,3449189),(1504,68726859595856),(1505,8389304393),(1506,3449173),(1507,127558852665547),(1509,1058450378654703779),(1510,69827109437531),(1511,1720444883825385566),(1513,140202632265839),(1514,1148547113099706558),(1518,1153058409375260825),(1519,127558851878983),(1521,855787295844130979),(1522,7416419867933875028116),(1524,128657088421972),(1525,1058450378654703791),(1528,1540300897656692806),(1529,1148544913472209071),(1530,11437481256048577101871),(1531,140754602672223),(1534,7969898764533436194964),(1535,210562785607712),(1539,13135396890949712240684),(1541,128654538793125),(1542,8539483772722273414750446920589334),(1543,562164749229097570219685734293766425067524),(1547,23623090193),(1550,7379121015682247081991),(1552,15121510078609214046209153087049875460),(1553,1153058408100192409),(1554,7896107292886314451095),(1556,16711647395),(1557,11437553315291949621270),(1559,571692156758392068439240467021339339833348),(1563,2679109),(1564,968378385838825625),(1569,1153060608599883932),(1570,24696963149),(1571,119860459299015),(1572,23623090205),(1575,1603340846676647972),(1576,136355146301539),(1577,66526762426390),(1578,69825901289545),(1579,3791242392715865111832347824879312316426928132),(1580,53881774571570),(1581,188025011888150),(1582,1441182670775509024),(1585,188023938146383),(1586,140754468823260),(1587,1540282755445907475),(1588,1121515618521759768),(1589,1540282755445858323),(1593,1035944471051493460),(1594,819738699293483032),(1595,140754468823259),(1598,70616860061982659489127308120679383046),(1600,860289794953273506),(1602,4612149940871892738107),(1604,1878052727767515162),(1605,1558297154224087069),(1606,23623090253),(1607,27917885472),(1608,1486240109874995269),(1609,2892123),(1610,14462634706242028232770),(1613,1585386929024385114),(1614,17047396447),(1615,10256777031044749778965),(1616,202317522116677),(1617,14430150777),(1618,1144050659156230239),(1619,11584834534455803854867),(1620,68726725263433),(1622,1724930340168572953),(1623,130857387475129),(1624,229255355883570),(1625,210015244607550),(1626,22951944199),(1627,195720251088969),(1629,233653603762249),(1630,69826169782340),(1631,1720503715952058462),(1632,1896072074280755273),(1633,117661368910023),(1634,1441185969646010415),(1636,563009331009085466),(1638,209464347951184),(1639,180333329285137),(1640,119988322814695694584037380),(1642,1927017100693637863179502787624964),(1643,1148544913002586302),(1644,136901949841574),(1645,3022973),(1646,22971214052808320549519364),(1647,1148547113099509926),(1648,495455339216019529),(1649,8744810636617775857818),(1651,1144052859253981268),(1653,1441255788365873184),(1655,3800470679781103681558),(1656,188022595969046),(1657,117110606332057),(1658,4612127422873755885627),(1659,25502392365),(1661,25569280050),(1662,1724175665335251888982071854546948),(1664,25569247257),(1665,25569132569),(1667,231455587098660),(1668,1153061708111863998),(1669,25703465033),(1670,1720444882751512631),(1671,1751954682080706564),(1672,66524614721561),(1673,136904701362359),(1674,229255489953842),(1676,11437553313642615029798),(1677,1261055728110739476),(1678,68727597793340),(1679,208915598770235),(1680,111232612872291133767958575),(1681,25636626511),(1682,186922681475101),(1683,12545227168736659046429),(1685,140203705229375),(1688,8389599292),(1690,14094870821151811035227),(1692,130857387614409),(1695,8560329682882506637448),(1696,1540281106178695193),(1698,1053958869560975444),(1700,1441185969646010397),(1701,1144045709810909342),(1705,140754200109239),(1708,1148539963388158127),(1709,1720444882751512638),(1710,1153061708312830135),(1711,22817710147),(1712,139100771614868),(1714,837769596450103320),(1715,562984042308763680),(1716,1657393389731930160),(1717,1540300897656692758),(1718,8560194582591139020881),(1721,9408915964910835785879),(1723,69827109281854),(1724,8120975410),(1725,1540281106178498585),(1726,188022595969094),(1727,1540287703517159497),(1732,16711647380),(1736,572025879401291831),(1737,8121049138),(1738,1720444884026613847),(1742,1540282755446251587),(1743,193141617527008043445176549380),(1744,13691756731),(1745,68727597391928),(1746,17114259631),(1747,116560581918872),(1749,981901827359596693),(1754,1603350193397932105),(1757,210562785697818),(1758,16711999704),(1759,130305819607204),(1761,112162736898212),(1762,1062978718233223331),(1763,130306960367764),(1764,139100973129898),(1765,140754200363191),(1769,195721459228708),(1771,117110337626260),(1773,127558852591655),(1775,29621892593281207156228121),(1778,68726053888050),(1780,128657222639702),(1781,11806416166660296114208),(1783,8121049124),(1786,210015244607547),(1790,136904768676041),(1791,1121523865061089433),(1793,23019143218),(1794,3416189),(1795,12618144960200965808201),(1796,216056987951138),(1797,16711852233),(1798,136905171460294),(1799,16711868617),(1802,229255490068565),(1803,104465886814358),(1805,139101912670395),(1807,117110606168221),(1811,9372081033454177394871),(1812,1058459173606678686),(1814,409875400551432265),(1815,140754468831445),(1817,1053925883809447993),(1818,100065759666233),(1820,1121523864859910327),(1821,136903493492919),(1822,1071985917487956135),(1824,1148549312122437783),(1826,4103816252048744044422775254609060318289117188),(1827,1148547112495603902),(1829,1148556460089393342),(1832,15503704247),(1833,1148544913002389663),(1834,1076489519061254295),(1839,9408668240539762811033),(1840,127008023060663),(1841,1148531167764930743),(1843,103366442459284),(1844,1022656044101540738214270124036),(1845,9445872506752915439803),(1847,102815747006615),(1849,16711647396),(1850,9371900862525074251861),(1851,14094366441083222614110),(1852,1035927976698961979),(1853,1603410124566347844),(1854,15385080012813586153514),(1856,900822188578897983),(1858,1135035757280305188),(1861,136355147055172),(1862,1116992771199557683),(1865,1612349146919657510),(1866,193520355352645),(1867,139651869827258),(1871,1720501515855061054),(1872,206720401080441),(1873,16913350765),(1874,1148531167496462499),(1875,1139531665695416468),(1876,231455587131428),(1877,1144052860529082552),(1878,136904768675993),(1879,138552223965370),(1881,226511610380409),(1882,1603421121025130564),(1886,139104060408012),(1888,127008559980710),(1889,100616321048724),(1890,1144052860462088312),(1892,927842140230459543),(1893,13356212885382383886410),(1894,1153061707239121071),(1897,12282265748),(1901,128658296529007),(1902,208922914275453),(1904,1004420377399976102),(1905,1053944575909773375),(1906,1135009369202589759),(1907,9297996782744386895935),(1909,14094366432287129591914),(1910,1135009372893577279),(1911,229260523446357),(1912,138554169589859),(1916,1148556460089524414),(1918,139654017630367),(1919,138554371711148),(1924,1040435979876753583),(1926,1144050657008746559),(1928,1053942376886517823),(1930,6936839128509930887525012957429764),(1941,8633923006041897058458),(1942,572025879535648830),(1943,9298122893429356421191),(1945,1720503715952058430),(1947,3137899),(1949,14094267337698205089876),(1952,1603350193397997645),(1954,196819494387719),(1956,63140905975316892338747881808950509572),(1957,2883601),(1960,9150512907099087233144),(1962,1585403418477789278),(1964,16711753881),(1965,1711494314721255526),(1966,12102253106640456286232),(1969,954852741670437013),(1975,1058448727910678691),(1977,139650392899638),(1978,1139539913106489497),(1981,693311106394170870723267461140),(1986,116558635663509),(1987,124834799207891880714362903),(1988,1148539963321016431),(1993,9298230999066229555356),(1995,17181909193),(1999,131407344877727),(2000,68726389440559),(2003,66527366152242),(2008,25569321010),(2010,13356478654934936109130),(2011,1053942376483864633),(2012,14351972229807048187922),(2017,1044936280230903944),(2021,93699647181460495489728571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475947 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ee2f188030431 0x15be47a8af3117d 0x1fdc5cb813f117d 0x23d448c8aa10ffe) (w 0x34ac6064657922a 0x11ac24146f7895a 0x48c10c873785be 0x13644eb47798096)) (q (w 0x1de61d581230ef2 0x2412422cafd1621 0x1de4422813f1786 0x211610c84b7001e) (w 0xa2c4da88410955 0x167c3af87fb051a 0x17042cfc5130ca2 0x23ec41588cf11ee))) (q (q (w 0x12ec0078575108a 0x2432422c219096e 0x23fc170881b1c5a 0x211447f84751246) (w 0x12ec0ea800f0ef2 0x178c09183ab096e 0x206e5e189028ef3 0x1de447a89190cae)) (q (w 0xeac25b84bb03aa 0x24620eac5e30432 0x232225bc8f51036 0x248c46e8ac50dfe) (w 0x2a7a25dc21903aa 0x104a32bca93007e 0x73c42e8ac50076 0x104e0ea83ab0432)))) (q (q (q (w 0x2a7c0ca8479070d 0x12ec20987799526 0x178c09182190756 0x3c01e89388827) (w 0x7540ff89388977 0xa1c728481b839e 0x12ec209881b108b 0x75410c81cf0246)) (q (w 0x22dc6808aa08827 0x1f7a25dc8d90646 0x206e0438083070e 0x170440f859f1181) (w 0x1bda2cfc073165a 0x8cc60646f7936a 0x247c55087fb0ffe 0x3c06e81a70dfe))) (q (q (w 0x1bde37b87fa8467 0x8ca143c2871a25 0x167c28988c10592 0x15d42f18f590976) (w 0x3c20983d10756 0x48c10c81d5050e 0x48c209864f01a2 0x187c28c82548467)) (q (w 0x1abc05f8553098e 0x200453c8bbd0fee 0x240c32887fb0ffe 0x22fc0d382c91c16) (w 0x21ac419889b0aea 0x244448a85c10c9e 0x8647ac891b001e 0xeac11981cf03aa))))) (q (q (q (q (w 0x95414388d284ab 0x246c0ea82190246 0x75611983ab039e 0x246c0ea87791231) (w 0x73c09185e30466 0x3aa2091c3ab0432 0x34fa0e7c7fb038a 0x7564018a8904e6)) (q (w 0x35e06d80d712a1 0x4210cc47f1249 0x8ce17e8349068e 0x105a12ac5fd0c4d) (w 0x9ce2da85b908be 0x120c116896f0bfd 0x104e0c68016868f 0x86215bc2b71259))) (q (q (w 0x341c3fd4219904e 0x299c26b44bb94a2 0x17841af891c8b3f 0x167c33945fd8a2e) (w 0x17ec528459f8ce2 0x1de600d82728bf7 0x21967848ec9057d 0x1a6a332ce6b0cc9)) (q (w 0x1b0435e871d1546 0xb747c246bd8aae 0x370c020830308fe 0x1a412b8dc7049a) (w 0x1e2c33386690876 0x1063478599063a 0x156c194847119f9 0x16f40ad856d140a)))) (q (q (q (w 0x3584333837f038a 0x22cc4258883063a 0x1abc3f28a2314e2 0x2c8405c86330fde) (w 0x1f84547424d921e 0x281411f832906da 0x193c459884b062e 0xdfc0ad830705ca)) (q (w 0x2c8405c824d060e 0x1fbc4ed86af10f2 0x243c33286330fca 0xdfa0adc619063e) (w 0xc7414e88cb0192 0x310a064c2c7059e 0x1f820a4c149063a 0x56c05d88cb063a))) (q (q (w 0x12540a480b90192 0x24dc31887e513b6 0x24cc30c831f121e 0xa7a020c68f0082) (w 0x2e46c982891ee6 0x16fc2ab8af9038a 0x52623684be8193 0x24cc48780c91539)) (q (w 0x1a3c49b8c7708fe 0x278a064c04111e2 0x138a0adc55b051e 0x21746be8c6b06fa) (w 0x8fe492884b1236 0x8fc126c5db0911 0xf443eb8555125a 0x12543f184a90e62)))))) (q (q (q (q (q (w 0x32431887e513b6 0x113c271423f926e 0x28c2227c3b50892 0x14f449644718a32) (w 0x1454227894f1cc2 0x22cc441885d0a26 0x11c4299892507a2 0x2434b86d50eba)) (q (w 0xa241488e6911be 0x12540ad823f0c56 0x1cc44c287f7072a 0x1f8c3f68a7113b6) (w 0x220c31887e50fd6 0x23c406489251096 0x16a020c9370082 0x171431283d30f8e))) (q (q (w 0x3a4c0cd8c451336 0x220c4968aa51062 0x155c2df88b31096 0x8fe4c28baf1266) (w 0xedc25fcc370739 0x35f474a8d9d0a67 0x15d423e891b10ba 0x1ef425487f7047e)) (q (w 0x1fac3f187ed0e62 0xf4431881490fca 0x24cc4878937124a 0x243c0158a811d6a) (w 0x32434789370082 0x2bd402f88ca8083 0xac4998def038a 0x1a3c31887ed0fee)))) (q (q (q (w 0x243a064c9370082 0x24dc02080c91cea 0x24e45ce89368083 0xdd420240418082) (w 0x11b428a854a8193 0x138c1be84aa847f 0xfe23c803e8c33 0x11e643d884312a1)) (q (w 0x19964808b971195 0x141e02985910a0d 0x246c2838b111249 0x141e4808665099a) (w 0x141c3ce8bc50b35 0x14c57482048a0f 0x132426a81ff01de 0x2a12102c5070b2a))) (q (q (w 0x133c48084910432 0x134c46581a7125a 0x21742844219840a 0x12c39b4507924a) (w 0x164410284cf09a6 0x1e6c57a42058432 0x28644de849313b6 0x24b210cc90f040a)) (q (w 0x16542c88901167a 0x86610c88ca8a13 0x86417182051769 0x24040ff868c8b37) (w 0x2174284864d056e 0x814121890f1236 0x90e2cd821905c6 0x90c171894114a5))))) (q (q (q (q (w 0x1d6a10cc59b0432 0x7fc48089bd08ea 0x243c2cd892d0432 0x862121c47d0433) (w 0x5dc46f42b788fe 0xf4c0d98e3b0e9a 0x2af454c890106ea 0x209442e84bb0ebe)) (q (w 0x24e42e582b7124a 0x864248884b1106 0x24b42aa82431236 0x17c42f78c7c82ef) (w 0x2e640d081a70f12 0x249442e85071afe 0xebc23a88831166 0x7fc480847f1236))) (q (q (w 0x24b410c855502ee 0x5de1028dbd0486 0x194c0e283071ce5 0x7fe3d387f50ada) (w 0xf2422d87c50e55 0xb02102c4890712 0x18a210cc58d1caa 0x24404985cb19b6)) (q (w 0x24404982548487 0x1a2c45942558bda 0x141e5198f4a856f 0x17c284c1cd0905) (w 0x42e514810a8b37 0x1936289851d0d75 0x7a472885931151 0x305a35dc2d10ccb)))) (q (q (q (w 0x4dc034472b8a26 0x141c16f88aa826f 0x90c14c88ae8e6f 0x141c45585911166) (w 0x15dc0ea888a8487 0x1f64443889b0096 0x22ac2c8813f08fa 0x284a0eac2430a0e)) (q (w 0x23c049864d17fe 0x333c3a1836c8eb7 0x222c44383990592 0x25041ea88951126) (w 0x223c198875b1136 0x1cdc0ea88970076 0x141c4558091011e 0x22ac2c880d10486))) (q (q (w 0x246121866d0a0e 0x24c0eac25b1625 0x90e1cc804f00a2 0x96e28389411155) (w 0x225c12d82431125 0x141c45582df08fa 0x106415b820a8487 0x144444808f0f0e)) (q (w 0x1b4027806f009a 0x225c121889b00d6 0xec0488053113e 0x354a105c5071156) (w 0x222c44988b30d16 0x23c37f87870832 0x1bc02680511112 0x227c035806d009e))))))) (q (q (q (q (q (q (w 0x22ac01d809100a6 0x90c44d820b0a0e 0x954444420b912e 0x1bc02680510122) (w 0x226c035806d009e 0xfd439542558486 0x22cc34586451126 0x222428388ab04aa)) (q (w 0x1bc02680510122 0x226c035806d009e 0x227a105c20b0486 0x22ac105825588ae) (w 0x22aa105c0910a0e 0x96e048850704aa 0x96c7ac88271125 0x222428388ab011e))) (q (q (w 0x1bc02680510122 0x226c035806d009e 0x225a12dc8870486 0x27e44498e3b15ce) (w 0x1e743cd8827178a 0x1934512854f1116 0x141c455808f0126 0x13402880911112)) (q (w 0x1ac036804f00de 0x82c45782431136 0x22ac048825504b6 0x382c3d5404d8a0e) (w 0x19c3a0404f82ee 0x232437f891880a3 0x195a035c92311ba 0x1e12036c5850942)))) (q (q (q (w 0xe9c3c8806f9c0a 0x1b400788bf1192 0x16142c381e30912 0x23e2c886031006) (w 0x1a641a789f70009 0x2f541948b9711ea 0x1bfc57e84c70a22 0x161c11c81e30912)) (q (w 0x23c16485910c06 0x19442de84c28123 0x27e439884e307f6 0xc8c0d3854d0f36) (w 0x161c0f184890122 0x23c2c886031006 0xb2437b8a508123 0x24448884fd11aa))) (q (q (w 0x161c0f18489001e 0x23c2c886031006 0x248c37f88dc8123 0x3c04780911232) (w 0x200c2c381e30912 0x23e2c8860300da 0x2a0c48684f912f5 0x1bc25540919232)) (q (w 0xbd405887e080df 0x445e386170b76 0x1bc2888bd5069e 0x161c0f18585074e) (w 0xe9c04884b70c06 0x1f4400786030b0a 0x78c244813f00da 0x180c17182390b0e))))) (q (q (q (q (w 0x812048c08f0b22 0x161c0f185850fa2 0x23c17185910c06 0x7b4536408f8122) (w 0x1a9c46e40918b3e 0x255419186708127 0x1be03784b68163 0x1a2102c4b11231)) (q (w 0x89409d8133081a 0x1da420a420b845a 0x13946248a2b080a 0x276c39887f70f9a) (w 0x144c3d987b9168a 0x32243c24239809a 0x261c39a84ad080a 0x8e409c8bbb129e))) (q (q (w 0x106c2aa8b990766 0x144c421887b00d2 0x7e41f74239809a 0x385c16282bf09b6) (w 0x1e1c47e823911b6 0x242c2448389122e 0x166458f8433086e 0x19ac494806906e2)) (q (w 0x2f54007816b1242 0x178c112818b0242 0x16cc0c786870d16 0x2f2c09d813312ae) (w 0xd3c17f82fd0416 0x7e609987748277 0x72c47b8b4f11e9 0xb4426d81fd0732)))) (q (q (q (w 0x2e46b0829d09de 0x1f944ed8493092a 0x122431887e30952 0x29bc48141cb9796) (w 0xbfc09081cb120a 0x122431887e50e62 0x2c7c21984371796 0x1a1c345813b03f2)) (q (w 0x4cc034818f001e 0xd3c17e822505fe 0xd6c13f813c8267 0x171c202413b9d2e) (w 0x334209ec3750e6a 0x2c8c65a418f8516 0x155467741cb8c6e 0x7e601b80350072))) (q (q (w 0x21ec01b80390745 0x25bc1168f9283fb 0x21fc5c38a508473 0x90e01b80390d16) (w 0xec4058bab10bd 0x17b4527887f130a 0x90c441803706be 0x90e242886e806f)) (q (w 0x1b9a01bc03703f9 0x69c085425585ae 0x219a085c033006a 0xb7c43189f307b6) (w 0xdc01980390d6a 0x1d9c0fc886b03fa 0xde2aa8f450f72 0xeac433808f0915)))))) (q (q (q (q (q (w 0x16442e582491786 0x7e643f803710e6 0x218c0fec3c10599 0xdc439859103f2) (w 0x2b9423e886683f3 0x7e434588830a2e 0x7e4707886283f3 0xdc43981410486)) (q (w 0x21bc2898c1c83f3 0x21ac01a8039001e 0x3072121c3d103f2 0xf4401a80390a3a) (w 0x7e443582431106 0x3bc01d858a8487 0x218c2c782d5050e 0x96e01b88730486))) (q (q (w 0xd60198035155d 0x216c01a8ac510ad 0x218c01b887304b6 0x169a01ac6e50486) (w 0xd601a84a903f2 0x129c01a86c710f5 0xe42b1886283f3 0x21ac12688670066)) (q (w 0xce01b887303f2 0xe642b82cf0215 0xd443d80f10d8d 0x285401a887b0072) (w 0x21ea01bc03710e6 0x21aa01cc0350396 0xb2c019803908fa 0xd443d803710b6)))) (q (q (q (w 0xbcc11d85a08067 0x29438e87d716a6 0xd142298ad100ea 0x201419e8c2b0686) (w 0xcc392828912aa 0x164c4b94035809a 0x16ec22e87b6806f 0x42e74688ec8073)) (q (w 0x3e616080f90579 0xa4a0a3c18d028d 0x2d145d341cb8066 0x8ee2bb88ba83f3) (w 0x261a121c04d12a5 0x134555425b809a 0xade026896a8527 0x1a8a166c04d0d81))) (q (q (w 0x13403a433d809a 0x13435240758066 0xcc36243438066 0x1343644345809a) (w 0x1344a7435f8066 0xcc4b343718066 0xeae019869a8747 0xf6e0268033185d)) (q (w 0x1a721f7c0330d2d 0xcc00443f58066 0x10ce019869e8013 0x10de019804d15a1) (w 0x2692229c03310a9 0x13466a448b8066 0x12c602688908943 0x303a24dc0330935))))) (q (q (q (q (w 0xc5a26dc033009a 0xcc0aa4317809a 0xcc52f4155809a 0xcc68744e5809a) (w 0xcc0268c2089df 0x134019830e89fb 0x1340198f48861f 0x158e0198e688a0f)) (q (w 0x1686019804d1b3d 0x127a27bc03309ed 0x134203449f8066 0x13ee02684fa880f) (w 0x25322d3c0331455 0x391231bc033009a 0x315a322c04d0066 0x14da326c033009a))) (q (q (w 0x13408745378066 0x13478a410f8066 0x1a5e0268cdc8caf 0x1a66019804d19f9) (w 0x180602680330c01 0x8e019804d0045 0xe4e02680330725 0x260220ac04d0829)) (q (w 0x1341f9469b8066 0x166026805887e7 0x91e0268033048d 0x1096019804d0849) (w 0x9de026803304ed 0x16e019804d00b5 0x184e019804d0c25 0x7ce019804d03e5)))) (q (q (q (w 0x5ce026803302e5 0x35e019804d01ad 0x1496019804d0a49 0x1a7602680330d79) (w 0x63a026c04d08f1 0xd1414940338066 0x15ac1228696831f 0xa4a122c3991352)) (q (w 0x8ec47a44798746 0x11ee23d89128477 0x296234bcf87095d 0xa4a34fc7d30962) (w 0x1a8e0d281a11f72 0x3294289800f1241 0x42c4f146a5922e 0x1ad62f888848d4f))) (q (q (w 0x1af609185e7125d 0x1ef42bd84491059 0x19c44048807168a 0x15ee2ae85ed0f02) (w 0xe8a360c4d10949 0x1b161a280e181c2 0xdba363c1a10b41 0x1b262d0836d0d36)) (q (w 0x2b52065c0cb02d1 0x1f343ce872f0d8e 0x7ee1a881fa82d3 0x235a2b9c1e30ae5) (w 0x1b96461891d0dfe 0xdc2373c73506e1 0x375c08d46f787e6 0x33416e84d10092)))))))) (q (q (q (q (q (q (q (w 0x4476686868237 0x1aac56b44d1870e 0xb7473346ab88ea 0x1cde0e68ed28e57) (w 0x1a2c268893d1319 0x1f3c56b4743916a 0x2e5a3b3c15f0eb7 0x23d456b87818f9e)) (q (w 0xd6a3c5c4cf18d2 0x2a7c0bb47b99dfa 0x10123e2c5e30bda 0x18240fd47cf8dce) (w 0x170435548258f72 0x209e48e89270a26 0x9da418c5131181 0x68a13bc217042a))) (q (q (w 0x1a5a0d1cc8b1926 0x77234bc9ab0952 0x9ba425c35f0e1e 0x1c520dcc1b70372) (w 0x20c1c3426f82ca 0x2dfc5264387810e 0x1a0c41286868e2b 0x11d438a48259316)) (q (w 0x2df401f8d0890ab 0x215e0798824807f 0x2ca242dc64f0d7d 0x132442e82df1dde) (w 0x217e42d88f71432 0x147c28d8c5d06bd 0xb2459684f70d5e 0x23542ab87fb1002)))) (q (q (q (w 0x23c422891f14a2 0x69c2648911106e 0x23dc50c859510be 0x4e425844f790b6) (w 0x101c46a8791038e 0x2e405d80bf1da6 0x3d0424a8395038a 0x26d45a28a87134e)) (q (w 0x3fc41b8bbd178a 0x146c28f85550b96 0x33dc18a8452838f 0x1fec2a986b50efe) (w 0x147c0e3879d0f9a 0x71e2e581a7106e 0x141a589b50799 0x2c9c67a88d50f3a))) (q (q (w 0x24742aa81c7165a 0x1324488885f09ee 0x71e42d88f71432 0xa7c20381c51581) (w 0x2e405d80bf01b6 0x12b443c89bb072a 0x155441b8493092a 0x2d144da8bc5177a)) (q (w 0x25045b488f6879b 0x2ef45e283cd1222 0x326a1e6c55505be 0xf343ce82df1282) (w 0x20d40bb44f7923a 0x1e1c47b8f970d16 0xf3440484f71222 0x71c491803b000a))))) (q (q (q (q (w 0x1c2447b43cd923a 0x248c253878710ba 0x13de1e6891d038e 0x9145dd81d911a9) (w 0x17345de8b45104a 0x33843ce80bf123e 0x69c5cb8a350bf2 0xe6448e8555106e)) (q (w 0x1a2c54985e308ea 0x14440e389230076 0x24444a088f7079a 0x2e5a122c2df09ee) (w 0x9140bb85ed01d6 0x13dc488894111ee 0xec00282df123a 0x2442075c1c71246))) (q (q (w 0x23dc264858b0112 0x2ed434581770d86 0xec16f80eb0282 0x2442044c1c71246) (w 0x28b45ae891d0f0e 0x2244608f5911ee 0x33842e681d481d7 0x11d41cc85550bda)) (q (w 0x21741ec41c780e2 0x71c48e88950926 0xe64075868b02ee 0x2244608f5911ee) (w 0x3d6447b40eb8d7e 0x22604488c101d6 0x172c6548b0112b1 0x3ae62a81770aaa)))) (q (q (q (w 0x247c09185bf12b1 0x155407589230056 0x27cc1df8911123a 0x241470588f705be) (w 0x229410640eb8112 0x1ab464782811446 0x18f4460804b034e 0x248c2e582df09a6)) (q (w 0x23dc62a81770d16 0x3ac04489051c16 0x1dfc18a82b6838f 0xa1451189f91b6a) (w 0x172c0d386ad191e 0x334100805c83ab 0x192c0ea88c1030a 0x204428f8613038e))) (q (q (w 0x1a2c49185cb1952 0x20dc2aa8c5502ee 0x23dc23a80eb05be 0x17604489051c16) (w 0x323c04789f90c1d 0x23dc07581a70d1a 0x247409f88c11c16 0x193c044890500ba)) (q (w 0x5dc42e865a80bb 0x248c01d868b000a 0x382c47b847500ba 0x24440758089120a) (w 0x176044890508fa 0x12aa044c93f0905 0x17cc1b840eb97be 0x75611c8488838f)))))) (q (q (q (q (q (w 0x806333835906fd 0x8e602e86311241 0x916189881909e1 0x145c430847d1209) (w 0x189402d83d28503 0x17944168ac9188a 0xc560048752856f 0x4760c1818b0239)) (q (w 0xb020c1ca511231 0xf3616b837f81da 0x1d321ecc5ed08a9 0x66c74a839d0d8a) (w 0x1fb43fb87eb145e 0x165447a44558c62 0x182448a85c10492 0x1a0c1a785e309a2))) (q (q (w 0x17428985110d0e 0x333468f44d3801e 0x23d423a8aff0b96 0x17428985110b2a) (w 0x134e2698005001e 0xba27bcabb10b9 0x217428884f70b22 0x3c02e402f89a6)) (q (w 0x134e28e851302ee 0xbc57d44f7922a 0x33242708994805f 0x2aca270c30d0aae) (w 0x134c489451b8866 0x183e67d8d1e8a3f 0x3c017864f0d19 0x200c33e82c28d0f)))) (q (q (q (w 0xa1c69f804b0226 0xb6418881e90b62 0x73c55041138b22 0x1a1c42e808f09ee) (w 0x12c705886c839f 0x9444c1820d022a 0x206c0e7829b053e 0x13843fd8005178a)) (q (w 0x13dc09185c71542 0x21740898323011e 0x275c16f8511005e 0xbe343805d0b22) (w 0x4562be85d11749 0xc15d80e90565 0x3a60e48c07174a 0x8f4314854906d5))) (q (q (w 0x1a2419480e90626 0x155428881150bc6 0x2d143948bbd0976 0x1b7c40086af0ff6) (w 0x2ebc35a835f0e0a 0x147c32781830ffa 0x146442e85cb005e 0x3a6343805d0a2a)) (q (w 0x8d42e88f89064d 0xca417541158c9e 0x73e0168689000a 0x178c124844f0afd) (w 0x6cc3e381b1039e 0x58c08a81c9000e 0xc8c56c8ed3060e 0xd7c382875901d2))))) (q (q (q (q (w 0x2ebc4e187230d6a 0x1ff43fa8bbd168a 0x60c2e584bb0ff6 0x193c28885190a2a) (w 0x1554343805d10ba 0x174289802f0a3e 0x292c4ff40078d0e 0x14074c34b1492)) (q (w 0x456183830d01b2 0x12ea06cc0e901b1 0xbc28f8007038a 0xbe0ac80b2800f) (w 0x1e72074c71706e1 0x48c3f941638cc6 0x23fc486808f1262 0x10c0c241cf827e))) (q (q (w 0x35fc3c4876507ba 0x3c02e89191e5e 0x23fc0e7892b08ea 0x1c43a4404388fa) (w 0x23fc37584f91472 0x23fc021890d08ea 0x24aa021c1cf1256 0x1e043114185811e)) (q (w 0x11d40c281231d46 0x61647f80431192 0x73e54187151231 0x11f4486816313f5) (w 0x3c53e81cf0086 0x61447f804308ea 0x1720b1c5950087 0x1aa0c2c00f0dfe)))) (q (q (q (w 0x58c707800f108a 0x1ae0218ac50086 0x73e0b184b90085 0x1f4c3f485c5056d) (w 0x1f2c3e0819b0e3e 0x1be437e86e10f66 0x3252106c5550fae 0x29643e987e907de)) (q (w 0x275a11ac7b30f96 0x2fc2d3425182c6 0x26d45d784951af6 0x2c9c3ce879f178a) (w 0x2e6448688c90766 0x10c02e84cf09aa 0x24ac48c800f1506 0x58c52b42bb80d6))) (q (q (w 0xb0c26482ba8587 0x1ac49585550086 0xb0e16a8b4c8577 0x37fa189c1630086) (w 0x2ec203444f89aa 0x2d1424a8d7b017e 0x2c9c3ce8bc5136a 0x24345cc83b30762)) (q (w 0x38e448c8a83108e 0x1734189844f1192 0x3c02e82bb0b9e 0x24ac2aa81630086) (w 0x61448c42bb80d6 0x37f2189c8dd030b 0xaec189804302c6 0xaec25c88c88577))))))) (q (q (q (q (q (q (w 0x61215dc1630086 0x73c46482510992 0x36220c2c04311ba 0x2fc2d0810519d6) (w 0x21e42568d7b0172 0x2f144da86af092a 0x24341d4879d0f4a 0x29f415d85ef108e)) (q (w 0x24ac007805d1506 0x61422788c91232 0x38e4021816300d6 0xb0c0218163030a) (w 0x10e0b18043030a 0x2992035c5e11691 0x1582082c0430d1a 0x10c1fb84c50f1e))) (q (q (w 0x13a0b1c457020a 0x13e021816307a2 0x10c3468dcb0b55 0x376c5764163820a) (w 0x25440483a70e52 0x24e40028ee714e6 0x25646e85910086 0x13e027859102c5)) (q (w 0x158426280430f1d 0x13c26281050086 0xc6018806a809f 0x13c47f890d09be) (w 0x342c539406b8086 0x121448c893913c2 0x7b4002804311fe 0x23740358923009e)))) (q (q (q (w 0xc6018890c80d7 0x1ac02783d500a5 0xb6434683be80d7 0x2c4c486410580a6) (w 0x61616c8da682c7 0xdc20e7c1e11edd 0xc2127c24f04be 0x10c02788ff00d6)) (q (w 0x12540a684e68063 0x201c3988809178a 0x1a345b78a7c80d7 0x20343fb80310a9a) (w 0x9460218939040a 0x365446e83d51655 0x10c02e893913b2 0x24e4102891904a2))) (q (q (w 0xe5401142058086 0x276c4048493092a 0x252011c785136a 0x237450e88c901ba) (w 0x10c48c8031020a 0x13c10281ed00a6 0x11e2018c0311c1e 0xa3c20083fd042a)) (q (w 0x1eec4f185a30b4a 0x13e0ae81aa8087 0x25645d81031179 0x354184830b0c99) (w 0xad41b48471047e 0x1e6c4f281db03b2 0x1bf42db87270e7a 0xa2415285551286))))) (q (q (q (q (w 0x20ac0d382c90656 0x5dc376854681ab 0x35447c81410d16 0x27dc01881a70d86) (w 0x201206ac2c90656 0x342082c517164a 0x233a068c5950c9e 0xd842a6415d940e)) (q (w 0x276c5e2879b0ff6 0x5dc28b815d1626 0x121447a415d8d62 0x7b42878a131786) (w 0x1244358815d00ba 0x4ba068c0d102ee 0x342097c0a1029a 0x25043d1415d87aa))) (q (q (w 0x574029805d0a2e 0x5dc327849105aa 0x2cf43cb415d81a2 0x316a0d5c64f0f56) (w 0xca44ff80d30046 0x1c06881771d3e 0xba4248805300ba 0x3d645008cad0c9e)) (q (w 0x1c32782e90356 0x193c077817702ba 0x312405080c081a3 0x1fdc24a84e7164e) (w 0x1fd43ff8bc50e46 0x954244415d8ff6 0xa7c5de895e8357 0x294405c87fb05aa)))) (q (q (q (w 0x6ac32783a1092a 0x1eb42e587a90992 0x2c2c244420581a2 0x6ac264804b0c7a) (w 0x81606882050c82 0x7dc4d7848701e9 0x125405c8ed30e6e 0x45432a87fb178a)) (q (w 0xb6432580d1001e 0xcb40dc4205840a 0xe8c09784050bd6 0x1b543788769068a) (w 0x5b41ba815d0b42 0x124c11f8e950296 0x1ff45b989f1092a 0x1ffc3fb87fb178a))) (q (q (w 0x1c8c27380a909c6 0x1fd44f186550fea 0x17410280070caa 0x26ba0a5c0d1001e) (w 0x34c05c8ed303ee 0x21c452b84ad092a 0x1fec4da8bc50296 0x52e10280070caa)) (q (w 0x34408ac00f0229 0x4f40cd414b8296 0x5bc07384fb0dba 0xf2c63584e3083a) (w 0x1dac3918493095a 0x1ff43fa8bc5136a 0x124432a8b730ff6 0xa94068800f00ba)))))) (q (q (q (q (q (w 0x23d447c80ff000e 0x8140a584d51786 0x66a08ac0d1022a 0x12b427d88c30b96) (w 0x8fc050816d152e 0x1254273854d098e 0x2f144da87230fee 0x1fec3fe87f50ffe)) (q (w 0x814003811514a2 0xa94068800f00ba 0x22ec2c78286822b 0x1fec08a8475152e) (w 0x131c2a5854d01a2 0x4f63ff87f7000e 0x36439c84ed1db9 0xc1c2de899315b2))) (q (q (w 0x3c09e86550ca2 0x122206cc11501a2 0x180c5ea813d878e 0x7ec306813c8297) (w 0x35cc0fd842282db 0x4f4344416f8c1a 0x45406c813d82de 0x1304251416f81a2)) (q (w 0x34406c816f03ef 0x1a2406840d9822a 0x344089811482df 0x3440b781fb148a) (w 0x7ec432416f822a 0xb6c068816f0c1a 0x397a0b7c11501b2 0x19ec4568bdd0b06)))) (q (q (q (w 0x5bc401848d05b6 0x366068811501b2 0x1be248864f00dd 0x1fdc36a8b4912e1) (w 0x1ffc0ae844906f2 0x172c528806f0ebe 0x17475680070aea 0x2b142c880d1001e)) (q (w 0x5be2c881fc822b 0xcf20fec2df1415 0x1b644cd83a30426 0x57405080730daa) (w 0x131c6248e9506ea 0x27c424a849309ce 0x2f143e087230fee 0x1fec3fe87f50ffe))) (q (q (w 0x172c0918a510ebe 0x1c06c800f00ba 0x344047811503fa 0x1464202875e8143) (w 0x8d43b983710bca 0xe6c00483ef0fd2 0x2ebc0cd828d072a 0x2af454c81b3168a)) (q (w 0x12ec3fd87fd13f2 0x4565288bc30b96 0x18c18c84130441 0x81662485a682bb) (w 0x131c2348b030955 0x3ec05642138a96 0x13e0278f85032e 0x312463583750e8d))))) (q (q (q (q (w 0x124c27184e7098e 0x26d439187f7092a 0x1fec3fa87ff178a 0xc1c6d086550836) (w 0x2e46c440ad85ca 0x3d640568a63092a 0x1c007805d0b32 0x55403940ad81a2)) (q (w 0x2f1426389f108e2 0x29443ff87f70ff6 0x344007805d1eb2 0x2b409180d9000e) (w 0x1ff40cd835e80e7 0x29442e58acb0066 0x1bc049882b0762 0x2d2411f8471096e))) (q (q (w 0x17416f870d0f2e 0x3640508007001e 0x1244039864f01a2 0x1ce1448aca80df) (w 0x2cea03cc079116d 0x12da039c07900e6 0x12443278797190a 0x284003806f000a)) (q (w 0x1cc00240799eb2 0x17406c80a100de 0x1ce03c80d1001e 0x131c049cb7113f9) (w 0x1bc002807900e6 0x155408a406f800e 0x1e6707806e80e7 0x2f0c47c882b00e5)))) (q (q (q (w 0xfd436c40ad919e 0x2f0c05640fb8182 0x344007805d00f2 0x1bc25380a101b2) (w 0x48c3898a5080df 0x28604f82b480f3 0x1db2056ca211ab5 0x2b0a068c4050756)) (q (w 0x128a06cc44d158e 0x1a2c5ae41158c16 0x856483806f1256 0x24ac3cb868b16dd) (w 0x241c10a806f0a3e 0x34c6788916842b 0xb745fe8be50996 0x8d6507812e8443))) (q (q (w 0xada128c6fb07b5 0x382c46842878b5a 0x23c75542b580de 0x2c4445b8c6905c6) (w 0x1ffc09187f7172e 0x23443278a510492 0x17215dc5cb00de 0x1bc46882bb08fe)) (q (w 0x35fc2bc42bb919e 0x235452887fb136a 0xaec46b82ef001e 0x233c03788d10c9e) (w 0x14c24b8a368577 0x196a161c8df11ae 0x121446f84750646 0x237434581ed119a))))))))) (q (q (q (q (q (q (q (q (w 0x234403787d1119e 0x29a42fb42db85c2 0x11d416d84970a96 0x237c17087d1119e) (w 0x234403788dd0d16 0xb0c7ac88ce85b7 0x1bc46e868b05b6 0x1a5402e42db91a2)) (q (w 0x237423a88d31c5a 0x133446788d100de 0xb8416d864909aa 0x226066808885b7) (w 0x26cc2fb42db85b6 0xb6c45b8595119e 0x237414c82c285c7 0xa66468806f05c6))) (q (q (w 0x1a2c20c832309e5 0x275c57d803b0992 0xb6c45b81a711ba 0x14c46a806f05c6) (w 0xa6614c88cf11a2 0x69c7058855119d 0x11f4469832311ae 0xa6616d88b70532)) (q (w 0xad415d42c383fa 0x1a2c2a088cc856b 0x234c19181410076 0xad446e81a70586) (w 0xa6616d88b70532 0x2cd215ac8590905 0x114c2a842bb8646 0x161c0f184828587)))) (q (q (q (w 0x1f5c148804285b7 0x3a5422a853285c7 0x288c3fb86b906e6 0x18c40d987e50fda) (w 0x278c3748def0292 0x236424888230a72 0x12a46be8cf107a2 0xa6446d800f11aa)) (q (w 0x2272174c32311a6 0x16e42da8efd08be 0x12bc06e883085df 0x18d43f184a90956) (w 0x272a189c47f0fe2 0x2ebc63184451632 0xc663f184a90fd6 0xcf602e8b9d1241))) (q (q (w 0xe542b3803313c5 0x20dc62482c286c3 0xdd601782fc8587 0xace3e3828b0565) (w 0xdc21d0c6911a11 0x166c46043a9866a 0x1743198920878f 0xfde21a842887eb)) (q (w 0x442058411026d 0x4de11582250416 0x8cc017c02f0609 0xb2c72888d48417) (w 0x3582115c05d1242 0x55c6b044119f0a 0x5ec0bf84ac8833 0x8b43ed823282f7))))) (q (q (q (q (w 0x1a42119c48903de 0xb140c58a49063a 0xb4306801103d2 0x1743ef834b01e6) (w 0x18340fd8e5081e7 0x251c0e2807e883b 0x24840d38369060e 0x2adc57b442380ba)) (q (w 0x244416080d301da 0x108c460808b05a6 0x1abc20e86890652 0x3b63f187ef0952) (w 0x10a673183c30b19 0x16ec32f8739128d 0x337c286845b0986 0x10a40fd80ed16fa))) (q (q (w 0xfd420e868906a2 0x2e82076c0f300ba 0x10a41e681cd1102 0x7c446080f10c1a) (w 0xb3c11583110582 0x17449080ed058e 0x2bdc1e640ed83d2 0x7ec34084610852)) (q (w 0x7a4167822b1182 0x3ce076805d1242 0xb4c0f4842906fd 0x1fbc35784231182) (w 0x118403d8af707ea 0xd2c0fd86810cfe 0x7c607980ed0652 0x144415f80d3144d)))) (q (q (q (w 0x3cc07681f71222 0x7c60f8805d1242 0x3b42888b3107e9 0xb4c46081a701e6) (w 0xcf449140ed83e2 0x7c60f18cde81e7 0x21644ce8ea508b6 0x87c3f8422b8c06)) (q (w 0x17449080cd1182 0x239c07688d50172 0x3b04714421f8456 0x8ae01c81950382) (w 0x24843f88c9d144d 0x34c15e82c700ba 0xc7a188cb4b03de 0x29cc3f843518d1e))) (q (q (w 0x1f8c02e892113a2 0xd4447389210c6a 0x235419e892300ba 0x235416589250622) (w 0xc4602e89210622 0xd4602e82cb1241 0x1fc464e80d318a5 0xd4446a81ef0582)) (q (w 0xdfe02e8921058e 0x1f8c4e88a130fe1 0x2484492837f0c6a 0xc46188832900ba) (w 0xf8c25241f183e2 0x10b40e08587043e 0x311c3db83c90706 0xc44301801b08b6)))))) (q (q (q (q (q (w 0xc4c0c380ca86ff 0x5144ab865f06aa 0x235402e892106a2 0x51c26183a701da) (w 0xdfc2dd8229133a 0x180c23e8b7d03e2 0x1745be86910622 0x180c00d822b0622)) (q (w 0x197477f40cb8622 0x130c1f1821f094a 0x128c1bf83c90702 0x88c66f85871d82) (w 0x342401c81c10452 0xc4430180cb17aa 0x17c46040cb8036 0x144425189111682))) (q (q (w 0x64c16288d5037e 0xe40e082290022 0x17e42c88e70036 0x17c0a3c47d0a7d) (w 0x255c32f8e1e80bf 0x51c34280f3030f 0x6fc02f845d0b66 0x151201cc01b0072)) (q (w 0x248a02fc4651dfa 0x17c33d833d0056 0x5a01cc0390196 0x8b46e4405f82b2) (w 0x74c0e681c2828f 0x261434485e31776 0x17449086310fd6 0x64e065891d0072)))) (q (q (q (w 0xb1c1a883f111a9 0xc1c369884a83e3 0x5ac5dd86370cd6 0x38a42f185af1376) (w 0x6b441b8e470d12 0x261448880390aaa 0x1abc3f184a90fd6 0x248423e86310fde)) (q (w 0x239c065891d00ba 0x64c1118b1f028e 0xa0441a403983e2 0x51e31987e313a2) (w 0x32c49287b51239 0x8e43f189d10072 0xe60798039193a 0x17449082cf078d))) (q (q (w 0x7340c3866a8197 0x166c4608d11060e 0x248401c832918ca 0xe6079814500ba) (w 0x70a065c0cb0c69 0x205c0e989a11d96 0x1f943de85e51d26 0x239a0c3c7eb130a)) (q (w 0x247c02e89211772 0x33468d88c08327 0x23540c98d610172 0x7140c3891d01da) (w 0x1fc2df81490d72 0x1fc401c891f0922 0x1f94511805d1242 0x61e11c87ed143e))))) (q (q (q (q (w 0xca426b80d31695 0xf8433a84ad123a 0x32a0c9c9d10952 0x249464e81930fc6) (w 0x1fc401c891f030e 0xe6079805d1242 0x32e244822d0fb9 0xe720c3c9630fb5)) (q (w 0xe424141939d2a 0x7c606687e08073 0x158a10fcd251209 0xfe43f04229872a) (w 0x248401c8905060e 0x56c114422b80ba 0x18841b541818302 0x30419681a50aa6))) (q (q (w 0x26ec1f786d506e2 0x24440ad8181160a 0x28c18e81ab11ce 0x12543eb83950b3a) (w 0x3b448e85550926 0xcf4165892311aa 0x3fc4928837058e 0x26143f289db0456)) (q (w 0x1fdc3f184a90fd6 0x18c43f786af0fda 0xe402e8921120a 0x6840bd83688453) (w 0xa413189c08503 0x11346938293068a 0x14445e9402986ce 0x34c0e984ad1382)))) (q (q (q (w 0xa419482bf057a 0x21e441b89bb0502 0x3b448e805d1242 0x694131818e8053) (w 0xd9c226843f0342 0xca40fd89c106d2 0x2444045840303a6 0x3b4169891d0052)) (q (w 0x1744908879106e 0x98e34c8a708053 0xa061b4844d034a 0x154c1ca83ef0935) (w 0x98c0d28c4914e2 0xa2c14083330b9e 0x1f5c01488d5001a 0x276c1158925106e))) (q (q (w 0x12a43f589850fca 0x1abc3f687f70fc6 0x248448286310fde 0x3854114803900ba) (w 0xe448286310fca 0x1a8a014c05d1242 0x29411b871b0b92 0xbb417582b3034a)) (q (w 0xcac1dc836906ce 0x25e2052c2cb0512 0x2b0c0e28ec30172 0x235449280ed123a) (w 0x25843f786af014a 0x1f9451187250fc6 0x241411580290c62 0x20dc02e89210072))))))) (q (q (q (q (q (q (w 0x292405982be814b 0x8a6169834b12b6 0x18c43f289db0b39 0xb7402e8921120a) (w 0x248c05288e7063a 0xe411580291a3a 0x239a014c05d1242 0xdc02281330656)) (q (w 0x31c07688d50b26 0x1fc48e88f70c56 0x24945618c4f15f2 0x25843f28a23059e) (w 0xa446087450fc6 0xe4482805d1242 0x71459b82a0808b 0xa446082cf008a))) (q (q (w 0xe4482805d1242 0x1a6c10f8316808b 0x154c310836f06da 0x20dc02285cd1032) (w 0x1f944ed81a7059e 0x1fbc35787ed0fee 0x248401488c10e8a 0x116327803900ba)) (q (w 0x160416180bf0941 0xaf406981d3020e 0x155414282d1057e 0xcac46a80ed123a) (w 0x106c1308329065e 0x2c1b7836911ce 0x20dc0228307063a 0x26140d382cf124a)))) (q (q (q (w 0x1fb43fb8a1f0fd6 0x23043a287ef0d5e 0x241402e89210052 0x2e2449140458072) (w 0x248401488c1059e 0xef2014c04500ba 0x100c0fd80f10a76 0xa42488146808b)) (q (w 0x10da03fc05d1242 0x285c14480350006 0xd62ba83d88007 0x2474052c1ef0911) (w 0xc46a808b006a 0x258442887e51182 0x21741988a131756 0x18d43f189d1106a))) (q (q (w 0xa4336805d1242 0xa4c1cd848e8007 0xdb4184830b048e 0x20dc00181a715d6) (w 0x21443f289050662 0x20d45d587ef0d5e 0x1fc31a87e313a2 0xe02e89210052)) (q (w 0xd6005895b08a1 0x274441a848910b9 0x217412a866d0fc6 0x8e43f189d1106a) (w 0xb2c16788d51182 0x19b402e89210006 0x276c04d40038052 0x14b405c82390fca))))) (q (q (q (q (w 0xc473831d053a 0xae203fc0f305a6 0x1b6c1a28c9f04d6 0x28605180a08137) (w 0x28406081531a91 0x285c590809b0daa 0x1abc5ba89ef0ce6 0x1f8c3f789d112c2)) (q (w 0xb2c01489050c72 0x135c01c805d1242 0xa407f807f11aa 0xdb430f855280ff) (w 0x1fbc3fb86af0137 0x248416786350fda 0x1942060c1a700ba 0x19ca063c5070cde))) (q (q (w 0xa403f88c10182 0x3e140c58daa8183 0x1fc168829d057e 0x281418e802909ae) (w 0x304194800311ce 0x31c2a6400393a2 0x27e43fb86af048a 0x18d43f287ed0fde)) (q (w 0x30419c80031246 0xb3c014883713a2 0x23040d3805d1242 0x230416789bf00fe) (w 0xe02e892100fe 0x11e2014c5eb1109 0x24da02ec40107fa 0x14476407f82ee)))) (q (q (q (w 0x68419d83688183 0x3b601d8030818f 0xe3410940f380de 0x2f144da87f70926) (w 0x41e6ca8809101a 0x16545a68795098d 0x5dc28b82d91eb2 0x128c6788902828f)) (q (w 0xc2be85e3005a 0x25c0e98b0903da 0xafc0698d13120e 0x241c2aa82d90696) (w 0xc4037834b1a26 0x1a341df8ce682a7 0x1fec4da8b4502a6 0x1bc2e582d90ca2))) (q (q (w 0x23d20a9c03b0062 0x19c20c5c90315ca 0x26d44e88bf117be 0x1b2109c79d0f32) (w 0x41c263406d8c06 0x308c4f98660820f 0x193c0a982d50d1a 0x1fdc67884c6843f)) (q (w 0x8ae404880d136a 0x8e60a9864f1c4d 0x27446b58b771d3d 0x15343ce8799136a) (w 0x26c40d382391476 0x54c2fe868d1846 0x87c327800302ee 0xbc5f1421f81da)))))) (q (q (q (q (q (w 0xd2c66c802f8382 0x87c1a589ff043e 0x54c23f81530906 0x7064e28d4a82a7) (w 0x138a10fc6590061 0x87c6e283fb000e 0x19cc40389f90e62 0x178c0e0834f02ee)) (q (w 0x17fc183831b068e 0xca40a9848308fa 0x11fc001803b0062 0x8e6345831e843f) (w 0x9161a7834d05f1 0x1edc07e823912ed 0x9cc0c681530382 0x11fc240841300ca))) (q (q (w 0x636241821f05f6 0x380c25641c1856a 0x1c7c3ff8a50843f 0x1c6e283fb09d6) (w 0x48423f803908fa 0xc40c684831296 0x1fd439184e6848f 0xc1c12385bd0ca6)) (q (w 0x11fc01c894b0242 0x2f2c23e8031000e 0x201a123c18d0906 0x37142cf83fb1912) (w 0x8e44ab8177193a 0x252c0ac8121048e 0x11fc01c84831796 0x6340e085e308fa)))) (q (q (q (w 0x1824122403982a6 0x70656983ce831b 0x27e411cca510061 0x5dc4cb89d9100e) (w 0xe40f681530532 0x91e01d803100de 0x3e5a11cc03b0471 0x3834233876b0cfe)) (q (w 0x9140c6806907ee 0x48418182ff044a 0x1fec3fa872309ce 0x30c1c4838b0472) (w 0xc450829d0172 0x22f41708ba1048e 0x54c14c8903165a 0xc403781ed000e))) (q (q (w 0x23ca0c6c0390076 0x2cb445e8b111eb2 0x1bc00382991206 0x19543ff87f702a6) (w 0xec018818d060e 0x63601c81ed0006 0xec0188fb10ca9 0x8e60478246844b)) (q (w 0x6840d2839306e1 0x20043578d67158e 0xdcc01942458caa 0xcd4155835f14aa) (w 0x894145828d048a 0x2a1c25d8139105e 0x2d142e587e9177a 0x19543fe8baf0ff6))))) (q (q (q (q (w 0x54c11c89070532 0xec018806f0072 0x2b5c2f181d4844b 0xa6c458831b11e6) (w 0x71411282c70ff2 0x8e448385cb0976 0x54c32a87fd175e 0xec018806f031a)) (q (w 0x71473941d58072 0xc1c01d80310976 0x57455441d583aa 0x25d42448061133a) (w 0x6340ea89070c06 0x1bc01c81ed048e 0x22f201cc03b0062 0x240c0038b2d1eb2))) (q (q (w 0x170412488f302de 0x24240a982990246 0x57607980ed0072 0x155c2df8cbb0df1) (w 0x5be09188c51176 0x15bc0c6c5bf0eb5 0x21220eac91511ea 0x8964da86fb0aae)) (q (w 0x152c2a6847508c5 0x1c5c6879b0473 0x382c01884c50b96 0x57409f803b1b7a) (w 0x91623f800282bb 0x48c479824901d9 0x383c076c03917d2 0x23e2123c47d01e6)))) (q (q (q (w 0x230c5d78f5915ae 0xa6465f85771016 0x16fc091891302a6 0x91c28f8039124e) (w 0x29941f5425582ba 0xc43e6868b136a 0x54c47c882715ae 0x147c01c81231226)) (q (w 0x986007815d048e 0x54c267874b0dc9 0x3c0ae82471226 0x984317825500fe) (w 0x1fc01c89270b7e 0x9560ae82550c5e 0x98601c803b1d45 0xfaa074c0e90435))) (q (q (w 0x382c0ff84a90b36 0x91c01d8031000e 0x9840ae87a902a6 0x174414341ff8072) (w 0x1f040cd87230f8e 0x1e454c87cb177a 0x1fec3fe87f50492 0x1ea40188183171a)) (q (w 0xc091849102ba 0x245412a811104c2 0x91c0ff88330072 0x67407641838076) (w 0xf440c181ed0006 0x1c8c5cd82b681db 0xaac15381db0f82 0x1cf43e583ff0516)))))))) (q (q (q (q (q (w 0x2a6403c87fd0fea 0x3b45c6875f041a 0x172c091886d1542 0x1ea40a982990062) (w 0x242441781ed0006 0x240c0ae89070072 0x3cc01d82470306 0xee2aa8de48073)) (q (w 0xefc089867b1005 0x2a84018407985b2 0x1d8c6ca807f0d16 0x20240a08e0b0246) (w 0x1e144da89f90f3a 0xc269862f19e2 0xa24705816e81db 0x37401c80050532))) (q (q (w 0x129c33080ed0532 0x129c33040dd827e 0x17ec0bb40ed827e 0xc4076803909a6) (w 0x1092047c0dd011e 0x8ec237852f1522 0x3504645881f1c16 0x26d43988baf0fee)) (q (w 0x2024403880b101a 0xac345817714e6 0x134c2538005011e 0x3740018039027e) (w 0x23e23f80ed0532 0x170c25583a71331 0x1441a8809136a 0x134c00781770072)))) (q (q (q (w 0x4841b28b5281bb 0x181444e8207032e 0x1400f858503a6 0xd5c29f81990072) (w 0x1ca41ae83a70532 0x164440387251012 0x20d440687f70a9a 0xe4406984d3000a)) (q (w 0x129c01c83d50a1e 0x374001868b02ee 0x8441af401f958a 0xbac0dd83ab09fa) (w 0xd9425a828916a6 0x81c00f827d087e 0x15342c8858903a6 0x39439487250fee))) (q (q (w 0xdec1d382b101c6 0xe444048807101a 0x143c41a808d06ba 0x1a2c0bb83d50532) (w 0x134c01c80050c5e 0x7e51680dd0006 0x23c00f84d91b79 0x3ac08340ed894e)) (q (w 0x134c25380230426 0x31d41ed40eb8b1e 0x2d04112881f118a 0x80414c83070512) (w 0x1fc345806d1b96 0x14269862f01d6 0x129c047801f0072 0x1b606e80030b1e))))) (q (q (q (q (w 0x201c04687310c31 0x19c414c82b101c6 0x5dc2c580231ad6 0xf9432389450d16) (w 0x134c317806d05be 0xe400280dd0006 0x3b42c789d707a2 0x372c345858a80db)) (q (w 0x22f45a0829905aa 0x14076858f00da 0x23c00f84d30072 0x3bc03c8fca803f) (w 0x1fdc58888f3158a 0x27f43fd87ff0e52 0xc00f803100de 0x14253808f01ba))) (q (q (w 0x29ec14c401f8072 0x22fc3ec82c705aa 0x7c01c80051206 0x383c562803100de) (w 0x1414b8a7680db 0x1e6018806f0072 0x22f414b87f913ed 0x3ab41ea82df13ea)) (q (w 0xc40378039000a 0x24c2b7408f8b22 0x23c4818007027e 0x14018806f00da) (w 0x120a036c01f0072 0x23e2c88e0b0ae6 0x1a2c0bb85c310c1 0x62c2c885730282)))) (q (w 0x24e00f808f00da 0x3760d38b2513b1 0x69c62e86f715d5 0xeec0e040eb8592) (w 0x24444c81d30bc6 0x1cec39489d1093a 0x5dc01c80050e7e 0x918532))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1677910021),(1,1785946),(2,16711630906),(3,136903559979103),(4,1842008533760098308),(5,16980213949),(6,229254751510547),(7,2089179),(8,13825851550),(9,128656283115592),(10,136903627563161),(11,981874339568910491),(12,981891931754954907),(14,4464607518428148318263),(15,16711999575),(16,41784394915849),(17,1544804497485422677),(18,23891640325),(20,202317388144687),(21,140754468823253),(22,1148548761762881719),(23,8043636202882110611607),(24,16913473660),(25,1787965339641208836),(26,1139522868260298905),(27,129208120058014),(28,2039995),(29,68726389432370),(30,139104932937947),(31,1153061708111872231),(32,17047683198),(33,68623626614880074489694202843883520004),(34,1148536115969843353),(35,17717329929),(37,13423018121),(38,614054530138126393590352691218),(39,4503224834427563998941505794539669),(40,112712425496743),(41,136904634491092),(44,911231467370733176041653895172),(45,471004797551800011190476262536428080349188),(46,264946674236677399775751061508),(47,981888633555632283),(48,1071986469458370723),(52,13691617436),(53,1724930340437008413),(54,16913473767),(55,16711131221),(56,5704851501),(57,37782732302111196672614404),(58,222656339492894),(59,210015244574799),(60,9298280526017276870712),(61,1153061708111863994),(62,117111008805013),(63,17046683768),(64,105011884269662),(68,16711852185),(69,118209782268057),(70,572011035054530615),(71,136904701558997),(72,53340425679473039850916402562057289784),(73,136904701558984),(74,7822320290748120317976),(75,1148520721666203814),(76,119860593524939),(77,12987949040799339446304),(78,13020446739),(80,11437260579666835709971),(82,127008022913191),(85,15532383704339938705427),(86,4686036004055382941758),(87,4746653364357915760769616652697625),(88,14094276342698436575291),(89,119857237680279),(90,13020446871),(91,13020446875),(96,12483231802),(97,106663500783765),(98,9371999958215322099796),(99,1441221703773913119),(100,12175328513094859710533),(101,1062978719105802427),(104,262466865186226009009591304196),(106,75263011378514449240875033),(107,215425143324316055107249823748),(108,11806461199358034903085),(110,69825297047577),(112,117571245988247781886844932),(115,10256632915856673923090),(116,23576193511987594215571486),(117,6490685533515370675580034145787908),(122,968380584794800279),(124,7896035226495579611288),(125,19948530528352378747502596),(126,139651869827254),(129,56630553681970),(130,572007184414990368),(132,153941828894725),(133,1116994974384062515),(134,106397278542245781333016608),(135,31243054231884714816414943071674862451413695561732),(136,16712024283),(138,1148549312391405783),(140,7416419867933875027989),(141,14295834777),(142,7969822189595540005000),(143,136903493345433),(145,16712024175),(147,7822320275905183580244),(151,1270046982769172501),(152,9408897950512796254391),(153,9408979017502830321823),(154,66527366176823),(155,8670884048183659610267),(156,196819494035503),(157,5152313940969350606445128260706462),(158,1148544913472413879),(160,17181909223),(161,1148547111958536367),(162,1139539913173803171),(163,871586563633837115326262370389),(164,8121049167),(165,9408897950512796328119),(168,1441185969377509405),(170,4612181473215975243780),(173,27716444195),(175,12987543765767183712350),(177,1531362425999163465),(179,14832402589),(180,1039902277465188234317653049348),(182,1148544913002455223),(184,11437233557518980227103),(185,106389567794220720227450884),(187,17047691390),(189,188022327336991),(190,16980353237),(192,1032566828707277965287399841796),(194,1121512867730063512),(195,4766938250143692696617084873269298),(196,1116976278525124663),(197,963886881912373334),(198,194071185154121),(199,23576857594774246886965252),(201,106397426039631680457187394),(205,233653469503535),(206,50033618231369),(207,12987768866575594233864),(209,423388396711551001),(212,199020128329802),(213,14429905049),(220,128452426897001783578976291),(227,1765480880367058974),(228,160531650748450),(229,19949416089176351397003268),(231,1058448729051529379),(234,70730056554722850148958294),(235,196819493969955),(238,1324087980348203042),(239,1324114368627269666),(243,1117002666804420677),(245,188029843759191),(248,14295728281),(249,106389493939676685070073860),(251,1148544913539522743),(252,1896075923175432265),(253,140201558532279),(254,16711999703),(256,9445872505102507081916),(258,7464798346694225061106255915499550),(260,1044936280901968008),(261,65894058083342404176658583),(266,9408961000357152104550),(268,71032915189935411398230174),(270,1342130966160039973),(271,441404446367694870),(272,846825947688327992734024400987),(276,9408821365677281960089),(277,14131169814350966513686),(281,8671010164367529828535),(282,1769946541407297557),(284,193527469506654),(285,7896107267044569317431),(287,23623065679),(288,202317522141229),(289,255039224581488759049782706180),(290,1744986),(292,68726859595849),(294,15503909065),(295,14463967798671241338958),(296,2170460492251543017517603065577476),(297,69826169724950),(300,1585311054400159753),(301,255041945107354298127053152260),(303,210015244501039),(308,1720571878760570927),(310,9408897950511454011578),(311,139103053480093),(315,264946674236744958718098243588),(323,275403362832059955023611245855209997268512488519122948),(329,1747438439814627332),(331,954863182198333499),(332,16711598134),(345,107605835413450544845873187),(349,963870383936028697),(358,1823999633479925764),(365,130857454854357),(369,69294386187834501602953923266483552260),(372,1022615550104764653604370300982),(375,9372008968164564353191),(376,103371644043211582743494740),(379,3615985224645498855479),(384,69826169618494),(391,6368986123528471680339460973871108),(393,7858997589068780863543),(394,1463706165060976644),(396,13909390026511380766776),(400,13208985778141923311654),(401,117659958763574),(415,1720444883556589615),(416,210015244214303),(417,224855362748446),(418,213860246470686),(419,8781708642108717629594),(427,139650796044470),(428,15906717853),(431,217708537167902),(432,124836237972848892841336836),(440,215509513912350),(442,8043636202882311872663),(446,3652793136153727483908),(451,14967029935),(459,180325074935878),(462,11953868503918762827842),(464,9408974521053183008958),(465,1751936541212688388),(466,1148518522038804630),(468,1765453939111026734),(469,1787965338231652356),(474,12027664488512367419458),(475,12027736546106405347394),(476,1396148323836420118),(478,8191322756459869184150),(482,1071983719337189542),(484,963883583378350274),(485,188023401275471),(486,873798944165216409),(489,1459212463790161989),(496,1720444883825385559),(499,117661972586587),(500,14094370921041806483550),(501,103371643980144692064665687),(502,1612347497383387183),(503,1769950939722170372),(504,104465954168995),(505,1769956439092584452),(513,118210252169369),(515,487301465229098893247434036298470215794692),(516,112162736734356),(519,12027664488512367419461),(520,9335007367233379983512),(522,213312570884100),(524,1139513521069072539),(527,963872587053187123),(531,15495751454661412470852),(533,14966522007),(536,103366643802266),(537,1823994135250616324),(540,130305551278274),(542,1040445327000658083),(546,202317388046415),(547,14094924830806597451855),(555,16711991515),(556,193522569969695),(565,1044962119492329608),(567,193520355352649),(568,23623065631),(571,193522570059849),(573,93700237486280254487199846),(577,1745058),(580,1761442),(581,216060678782980),(590,11438125272444625674278),(591,1039908020453239814052166991876),(593,140202699579566),(596,3383639),(600,255041944849009797557095907332),(606,1486237360290619461),(607,12064548968361020137538),(609,1148547663124029642),(616,1153061706702373022),(617,16710885463),(621,8376907545761727842981900785770500),(622,74961518342876125981769876),(626,2089330853836788761867025092329476),(631,213861655527428),(632,563016481123041336),(634,8633932013241286017178),(636,1135017065582338117),(637,23576045938027306682605586),(638,225328059175747842285173432324),(639,767587508751158529750236323878),(643,940872817863775675576148656132),(644,1745061),(647,139650460467263),(653,30830043577577799233454084),(655,1121522765414580319),(658,1783477685348655150),(660,8523301086746266435720),(662,117110606323865),(664,9372022453122037629098),(665,252565158334463871949644275778),(666,1135009372893061174),(667,65304815857148778797689194101604581380),(670,1612345298024710191),(673,1144052856032034879),(687,463922444504686642),(689,124835942883488859645296644),(692,139104060407995),(695,12987471708173145718870),(696,1603372184301748292),(701,572016533485445199),(709,76775977064519687275479223),(717,1745049),(720,2878034376010418585604),(723,911226631667477257515941740572),(731,441385202833874982),(737,1794210),(738,202317522362413),(749,127008023060643),(750,51682751315993),(764,58830784995401),(767,1058449279075770522),(768,38085258972482823352860702),(771,129208187412655),(775,563009333626363954),(776,116561655005265),(777,215511728971806),(779,1148545463832142019),(790,28991832114),(796,25233924151),(799,1139513518182981717),(801,572017631923200022),(802,61151627481710076994043219903246467076),(811,846782120179434922793580683268),(818,127007083397303),(827,1720444884026638395),(841,130857387475109),(843,15237474529527617601591),(844,25692219515670119061798916),(846,492746814049868006792061154962635462164484),(847,7261375016048990631702390764617732),(848,199568743301168),(850,136353804124255),(851,15238127599858473697378),(852,572015983461122086),(853,60480388055113),(855,3547457),(858,202317388111919),(859,3252489),(860,23891632196),(861,15503794359),(862,128651384258671),(864,8117526769666905809044),(867,2878034376010619912196),(868,53170762899716148597516642848210124804),(869,15495535255487798001684),(870,1585383630489501780),(871,210030344265807),(872,14646976032994008252434),(875,93701049016916505224740902),(881,3350807),(883,181974409265182),(886,1144024262890971208),(887,3547417),(889,188421),(892,28454961202),(893,28253634610),(894,28723396658),(897,3219749),(898,3252517),(901,1715941283123912759),(903,3252519),(907,3219755),(911,3514715),(912,3547451),(913,3383643),(914,3416379),(916,3449143),(917,103365704097940),(918,7181344845),(919,193520355319840),(920,3416411),(922,3219787),(923,12282257556),(924,102266259726501),(928,102266125508775),(929,77078356174458872433131726),(930,25233924121),(935,3219781),(936,3318085),(938,3187015),(943,563009333358190666),(944,102816686727343),(945,12987561780165693227102),(946,3481929),(947,569512869970561311659520671817),(948,3187019),(951,463922444773285961),(952,65894353330333916787884116),(954,1139539913106489500),(956,8707921668563799457955),(957,1153061707843297467),(961,140201558532283),(963,56630687998025),(965,75263639121826081699364950),(970,572013783632502869),(971,1035937872303865941),(976,180325611806790),(980,15705358435),(982,1153061708111732919),(984,127244128451356887637205061),(988,9372022476212050280622),(989,3383659),(990,3416427),(992,3481963),(993,1071985918360535210),(994,1139547607673987175),(995,195720317820963),(999,32039412254177979615526942),(1001,1612349146650828835),(1002,1053944579600760895),(1003,27985199154),(1005,1058472920455176358),(1006,129758144356522),(1008,12617719956),(1011,53881774612516),(1012,1657521482702315599),(1016,14295179350),(1017,60480320872521),(1019,3514721),(1020,954863186761908281),(1033,195720318378052),(1034,9150639005131887558712),(1037,1148544912935313583),(1038,968377284984799384),(1040,12819243180),(1044,111229809516710255802687512),(1050,210015244501051),(1052,1053946229137195179),(1054,1035945570563047519),(1056,30830375736082308503060484),(1058,1148545463832092855),(1062,896339319089528878440542552106),(1063,17613853160288775911932482322849480708),(1065,103371644043178590817992759),(1067,9445881512852323025079),(1068,1071985916682657955),(1070,139652608213087),(1072,119861129764959),(1076,104465886863513),(1078,981902380738797652),(1080,126458199302230),(1082,126458065084500),(1084,22817710157),(1086,199018987479114),(1088,117110270623897),(1094,56826565858343750326584993234978750468),(1100,945879890288338208386951086135),(1181,1148539415243096220),(1184,136903627710648),(1185,15385485377461375533115),(1187,12617965732),(1188,66527030607922),(1189,1058450378587398298),(1195,139104127639708),(1198,2809977),(1200,3383607),(1202,1747412050193326098),(1204,196819762864166),(1208,14352026299393808851010),(1210,1071985918360404155),(1211,16913375389),(1213,423386199433461828),(1214,9187302777265335361559),(1215,3481957),(1218,3481959),(1220,14094366424590548197448),(1222,140754603065503),(1223,186922681212953),(1224,1144052859253768250),(1229,199018987479082),(1233,1342104578082299938),(1235,195720318345252),(1242,3449175),(1243,69825901346866),(1244,187473913880649),(1248,544996034964029478),(1249,3383611),(1250,140203773485214),(1251,66527366152197),(1252,13208364209366475857993),(1254,1071985918360535198),(1255,544996034964373574),(1256,3383679),(1257,69827109412951),(1258,572023680042254392),(1260,210015244501047),(1261,3416405),(1262,1396148323836420134),(1263,2924885),(1264,1144052858179518559),(1265,27716763698),(1266,3514709),(1267,12282282134),(1268,572023680512278584),(1269,572013783833624614),(1270,210015244476478),(1272,22817710085),(1276,3416445),(1278,25502392379),(1279,136901949841558),(1280,1144052859253489688),(1281,572016533485371440),(1282,139100973129882),(1283,210015244476471),(1284,227057674674255),(1286,195721459195940),(1288,131405465510039),(1290,15503646870),(1293,3449209),(1295,3514649),(1297,3416421),(1306,382849953355268116),(1308,59380540809289),(1310,3137657),(1311,8120868941),(1312,1153061708111732943),(1313,1053944575775555645),(1315,139103926190237),(1319,196821105041446),(1320,3113085),(1324,196819964190790),(1325,196821105041478),(1326,193520154107936),(1328,13356577745123197026346),(1333,23892639749),(1334,1720477324451766382),(1335,190221619224602),(1336,8120868932),(1338,130857387212871),(1342,138548666662945),(1343,1720501513976012894),(1347,195720318345284),(1349,210015244443679),(1350,1540281106178695199),(1352,188022327271455),(1353,1148557009912447198),(1354,66526158397517),(1356,8389410884),(1357,1153061708313059515),(1358,8120868884),(1359,1148557009912447166),(1360,25502392427),(1366,130857387499718),(1368,1603420021513486404),(1370,12988048108997702787093),(1372,25636626479),(1374,68726725296178),(1375,563010433741979690),(1376,195719646781476),(1377,66527702081572),(1378,136904701452441),(1379,1441185969377484837),(1380,13355938164705535516714),(1382,544982287914344473),(1383,1603340847549096009),(1386,202317387866160),(1387,202317522370633),(1389,14094276359191110991956),(1390,572025879535648827),(1391,127558852329543),(1392,210015244607575),(1393,856754247476734489161519169602),(1394,6308929609),(1397,11806488197316097802265),(1399,210015244476475),(1400,195720318378020),(1404,66527702040612),(1407,140754602934383),(1410,23623032863),(1411,210015244607582),(1414,24696717357),(1415,193520154107984),(1416,193520154107977),(1417,22817710153),(1418,68726859554886),(1419,207264518987831),(1421,1603340848153141321),(1422,9334912792741924946078),(1423,139103053717676),(1424,66526158192660),(1427,23623090201),(1429,1144052859253260399),(1430,51682885427225),(1431,1135035764393869423),(1433,544989434941472823),(1434,8120942617),(1436,101714825781333),(1438,463922444504834121),(1439,4685968450060233957431),(1440,423386197688508441),(1442,3449191),(1444,23623090249),(1450,127006345199799),(1451,8120868937),(1454,140754200223897),(1455,995413729377616028),(1458,14094897809208229158973),(1459,1153061708111864023),(1461,196819762864198),(1465,68725785460768),(1466,25636626463),(1468,9298194910891220082782),(1469,25703718972),(1476,8389599288),(1478,27985420396),(1481,23622975513),(1483,23622918169),(1484,4058747620860099223622),(1486,1024121),(1493,210015244632123),(1495,3481969),(1499,202318529019984),(1501,196819964190758),(1502,3449189),(1504,68726859595856),(1505,8389304393),(1506,3449173),(1509,1058450378654703779),(1510,69827109437531),(1511,1720444883825385566),(1524,128657088421972),(1525,1058450378654703791),(1528,1540300897656692806),(1529,1148544913472209071),(1530,11437481256048577101871),(1531,140754602672223),(1539,13135396890949712240684),(1541,128654538793125),(1554,7896107292886314451095),(1556,16711647395),(1557,11437553315291949621270),(1564,968378385838825625),(1569,1153060608599883932),(1570,24696963149),(1572,23623090205),(1575,1603340846676647972),(1576,136355146301539),(1580,53881774571570),(1582,1441182670775509024),(1586,140754468823260),(1587,1540282755445907475),(1589,1540282755445858323),(1593,1035944471051493460),(1600,860289794953273506),(1605,1558297154224087069),(1606,23623090253),(1608,1486240109874995269),(1614,17047396447),(1616,202317522116677),(1617,14430150777),(1619,11584834534455803854867),(1620,68726725263433),(1623,130857387475129),(1624,229255355883570),(1625,210015244607550),(1627,195720251088969),(1630,69826169782340),(1632,1896072074280755273),(1633,117661368910023),(1634,1441185969646010415),(1636,563009331009085466),(1643,1148544913002586302),(1647,1148547113099509926),(1648,495455339216019529),(1649,8744810636617775857818),(1656,188022595969046),(1657,117110606332057),(1665,25569132569),(1670,1720444882751512631),(1674,229255489953842),(1676,11437553313642615029798),(1677,1261055728110739476),(1680,111232612872291133767958575),(1681,25636626511),(1688,8389599292),(1690,14094870821151811035227),(1692,130857387614409),(1696,1540281106178695193),(1698,1053958869560975444),(1705,140754200109239),(1708,1148539963388158127),(1710,1153061708312830135),(1711,22817710147),(1712,139100771614868),(1714,837769596450103320),(1716,1657393389731930160),(1718,8560194582591139020881),(1723,69827109281854),(1724,8120975410),(1725,1540281106178498585),(1726,188022595969094),(1736,572025879401291831),(1737,8121049138),(1738,1720444884026613847),(1742,1540282755446251587),(1744,13691756731),(1745,68727597391928),(1746,17114259631),(1747,116560581918872),(1754,1603350193397932105),(1757,210562785697818),(1759,130305819607204),(1764,139100973129898),(1769,195721459228708),(1775,29621892593281207156228121),(1778,68726053888050),(1780,128657222639702),(1781,11806416166660296114208),(1783,8121049124),(1786,210015244607547),(1795,12618144960200965808201),(1796,216056987951138),(1797,16711852233),(1799,16711868617),(1805,139101912670395),(1815,140754468831445),(1817,1053925883809447993),(1818,100065759666233),(1822,1071985917487956135),(1824,1148549312122437783),(1827,1148547112495603902),(1829,1148556460089393342),(1832,15503704247),(1833,1148544913002389663),(1847,102815747006615),(1851,14094366441083222614110),(1852,1035927976698961979),(1853,1603410124566347844),(1854,15385080012813586153514),(1856,900822188578897983),(1858,1135035757280305188),(1861,136355147055172),(1866,193520355352645),(1867,139651869827258),(1871,1720501515855061054),(1872,206720401080441),(1873,16913350765),(1875,1139531665695416468),(1879,138552223965370),(1881,226511610380409),(1886,139104060408012),(1889,100616321048724),(1890,1144052860462088312),(1897,12282265748),(1901,128658296529007),(1904,1004420377399976102),(1905,1053944575909773375),(1906,1135009369202589759),(1909,14094366432287129591914),(1910,1135009372893577279),(1912,138554169589859),(1916,1148556460089524414),(1926,1144050657008746559),(1928,1053942376886517823),(1941,8633923006041897058458),(1942,572025879535648830),(1945,1720503715952058430),(1947,3137899),(1949,14094267337698205089876),(1960,9150512907099087233144),(1962,1585403418477789278),(1964,16711753881),(1965,1711494314721255526),(1966,12102253106640456286232),(1969,954852741670437013),(1978,1139539913106489497),(1981,693311106394170870723267461140),(1986,116558635663509),(1995,17181909193),(1999,131407344877727),(2000,68726389440559),(2003,66527366152242),(2010,13356478654934936109130),(2011,1053942376483864633),(2017,1044936280230903944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475947 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c5de848b0ae1 0x28d4027879d0176 0xe6c2e68c290aa6 0x3ac1b8830708e6) (w 0x2140488c5d15d6 0x1484291803d006e 0xb2406e851110c2 0x22fc14c8357034e)) (q (w 0x240c0498ac50b16 0x5043458177011e 0xe4002883305be 0x168a00fc01f00da) (w 0x7a027c5a504ee 0x1fdc11c401f83fa 0x11dc001406d901a 0x1e5a047c03d0026))) (q (q (w 0x20244da82f10f2a 0x145c01c8a7f0316 0x3d6400a811f02ee 0x5600f84570006) (w 0x23443a85550f2d 0x145c00a82990112 0x7c22b8f590006 0x24601c800502ee)) (q (w 0xc3a049c1a50d8d 0xca438b8129043a 0x146434483710b42 0xe3c049854f0a22) (w 0x36d42f185ef15aa 0x3e845db85cb1532 0x1fdc3088875141a 0x1ffc5de8baf1386)))) (q (q (q (w 0x27f43fd87fd0fea 0x241c41788f3061a 0xc00f803100de 0x37601c8005001e) (w 0x3b6483886d0ee1 0x117401a85d70b65 0xe1c26880ef86aa 0x178c3e28aff131a)) (q (w 0x1a2c5ae82e10072 0x3bc00840f38122 0x3be1c381950d02 0x87c09c80e30d3d) (w 0x271414487b302d6 0x215c34182991286 0x20ac3458039000a 0x96c5dd41078aaa))) (q (q (w 0x250c14487b3043e 0x2a7c4e288690532 0xecc1d8810701de 0x20ac2aa80f31732) (w 0xc10a818b0ede 0x3c00f8039000a 0x37434582e116ba 0x3162077c5990122)) (q (w 0x23d44388399083e 0x3bc28884d310ae 0x3743458b5d01da 0x2440078599003e) (w 0x2260448f590072 0x36fc125877900f9 0xe475783270902 0xa7c14d80cf001e))))) (q (q (q (q (w 0x1203ec2df0a12 0x1c5bd8039106a 0xc4186807d02ee 0x1f623e8039000a) (w 0x20cc45f8c4501d5 0x1426985210a46 0x7e42b740918072 0x1abc23d85ed0122)) (q (w 0x203c3948baf0fee 0x3a7c404880b101a 0x7c14c850f0476 0x15ba048c03902ee) (w 0x20244068cc10fee 0x3e424140dd94fe 0x37474089eb03a6 0xe40bb82df193a))) (q (q (w 0x224015868b0122 0x1fdc0af801f00fa 0x7c64e8a7f101a 0xac34581770112) (w 0x382c23e803900fa 0x69c003854c8057 0x27f43ff87f7117a 0x25040378039000a)) (q (w 0xb544a0407d8062 0x175c04c85ba8123 0x369c0e8874105de 0x27fc0f28e970f72) (w 0x29fc11580d313ce 0x354c345817710ba 0xc044807d0122 0xe400f802b00a6)))) (q (q (q (w 0x1b453f409185aa 0xc0bb85170072 0x1eb426c406d80a6 0x184468140998c92) (w 0xc40378a51117a 0x22403680990d16 0x24416a801f0056 0x1e403787f88123)) (q (w 0x21d44f140798062 0x22f44798b970f32 0xe400282990512 0xac044801f0122) (w 0xe406a80048133 0x25446140d58532 0x25406a8098812b 0xc04882990512))) (q (q (w 0xac0298039000a 0x214a04ac01f0112 0x217404680230aaa 0x25047cb868b02ee) (w 0xe400282c70ff2 0x24403c82990006 0xac02980950112 0x90c4614023803e)) (q (w 0x8fc050810106ee 0x124c24e8c2b02e2 0x1ca43fb849513e2 0x19d4404880d178a) (w 0x143c28b808d020a 0xa64144868b02ee 0x1e47cb8039000a 0x8c04a80890122)))))) (q (q (q (q (q (w 0x7c01580530006 0x377c707890280f3 0x1e445e829710ea 0xa6414480950046) (w 0x14044802b0122 0x2ba011c01f0072 0x382c4a088bd10da 0x8c00f803905be)) (q (w 0x25f4321402b89be 0x1a2c4818177018a 0x354c4a0890900fa 0xb54011801f1c16) (w 0x7c22b402b8056 0x1a2c058817680f3 0x202416f8f971282 0x1414c82890df6))) (q (q (w 0x48c00f87a90072 0xc015806f0062 0x51a03ec02300f2 0x5dc53f880d0fee) (w 0x354c4a0868b10ba 0xc4001801f0072 0xac03e82d500de 0x136a015c0790006)) (q (w 0x2c9c3cc81230b7e 0x2504029851f0006 0xe400282d51c16 0x249c461883b0f52) (w 0x1e600f80230056 0xb7c4a08ddf1225 0xb2401c80050512 0x230c03c82991cf2)))) (q (q (q (w 0xe400287a90056 0xa015c023003e 0x1efc0274079801e 0x1f610f86fb01b6) (w 0x1f242b685c50391 0x10cc02187070f4e 0x68c03e828f0522 0xec445d882b11f6)) (q (w 0x142698b99075e 0x1e2a021c7a90072 0x1d9c47c407d8246 0x16f403e84d30086) (w 0x1a2c32484d91c5e 0xac007800305be 0x1f60118123003e 0x1e6c3e58b271051))) (q (q (w 0xc40038ea3171a 0xac011801f00fa 0x218401e803080fb 0x381c0af4007800e) (w 0x4c021403d83aa 0xc01e88f911ea 0x26d401581230222 0x39dc40687f71012)) (q (w 0x1f401c8177000e 0x1b2003c023003e 0x16fc355403d88fa 0x1e62021c8f31212) (w 0x20ac47d8b2709b6 0x4a036ca391176 0x143cb806d15ca 0x10c00187a90072))))) (q (q (q (q (w 0xac091801f0222 0x263c02740438046 0x1e9c3d787bb13ca 0x22ec41588fb0ada) (w 0x1f9c009406d99c2 0x2c740c281c500da 0x2fdc1008f9f04fe 0x1bc018868b1526)) (q (w 0x1ea40918039000a 0x14642888007007a 0xc00f802b0086 0x2e4a01ec0230222) (w 0x184448488bd031a 0xac091803d11e6 0x1e003847d0046 0x1bc093402b8b36))) (q (q (w 0xc609180311d46 0x54376808d0531 0x1c01c800502ee 0x14c01187a90006) (w 0x81201ec01f0056 0x1e643e48777160a 0x23d421f84d309b6 0xf43458b5d0e86)) (q (w 0x23cc41588fb0026 0x1ea40918039000a 0x7c02980030062 0xf601180070056) (w 0x3b43c385f91229 0x8c345821516ba 0x7c0158053000e 0x2cfc3fb808e8087)))) (q (q (q (w 0x145c33b8299101a 0x140218177002a 0xc01881230072 0x8c015801f00a6) (w 0x3d64003803d08ea 0x13f42754005800e 0x560fb813c800f 0x4e44b487cf09c5)) (q (w 0xaa43d9871f0736 0x1bf42728c5901ca 0x157c2aa821f0fae 0x8e0028040803f) (w 0x24bc096812900b9 0xae002884311da 0xe82018ca7d0a99 0x1477c4039800a))) (q (q (w 0x16d409b85b2807b 0x10e09c869e8083 0x39bc17e805f0609 0x8c403180b280a7) (w 0xb4415f405d89ea 0xdd2036c34b00bf 0x1a4202ec4f500ba 0x3bc473e406f800a)) (q (w 0x18cc27887e51262 0x24d455f892e80fb 0x3a8c03e4089800a 0x1940ab840880fb) (w 0x17402981bf0166 0x196007834b00da 0x10ac01685e300f9 0xb1c029820f05a6))))))) (q (q (q (q (q (q (w 0x25c03282ff060e 0xd2c036805d005e 0x128c770407d801e 0x1f404485e3005a) (w 0x174029820f005e 0xbfc183806d001e 0xb2017c34b00ca 0xd2c1058279070e)) (q (w 0x1224017800f010e 0xd2c007820b044e 0x62029c02f010e 0xbf418280b702b2) (w 0x14c16283a504ea 0xd2c007802f0106 0x38d40c488da8033 0x156c087402f800a))) (q (q (w 0x4d446e40538ab2 0x19fc5f5405d9256 0x25746be40658946 0x147aa406d9232) (w 0x1bf438f84e680fb 0x22625680a718ce 0x13ea046c40509d1 0x12b463589d904be)) (q (w 0x26d44e88a09092a 0x1fd40d381a1178a 0x23e32a8b730ff6 0x145c048c4850005) (w 0x25e0028596812b 0x231a04cc0051251 0x1448540af800a 0x2ce00289168163)))) (q (q (q (w 0x24d205bc00511f9 0x1446d40c5800a 0x36e002892e81ab 0x210a06ec0050d1d) (w 0x1440a40eb800a 0x3be0028ec481db 0x3c32079c0051d15 0x147a84101800a)) (q (w 0x41e0028e4a820b 0xc82087c00503cd 0x146284111800a 0x136002804c8227) (w 0x1372085c0050215 0x14353411f800a 0x49e00286a48247 0x312002c0050441))) (q (q (w 0x3cdc4cd413596f2 0x3b6c04c80db179e 0x4f61b2854c826f 0x14a47e1882116a9) (w 0x4fe024859303d2 0x36a0a0c9c701d5 0x3edc06d41479c66 0x5160a2848282a7)) (q (w 0x21120abc2d10411 0xb4c01a41598b26 0x57631880c4806b 0x35a0afc0270d31) (w 0xdcc29940018002 0x52e0fb814a81af 0x312007c00f0451 0x174062416b9d0a))))) (q (q (q (q (w 0x1b603680c480bb 0x127a02ac05500b1 0x8dc02d40598bda 0x14e315805280b7) (w 0x5be2e085e50491 0xa0b8c5c30005 0x140400141778a06 0xe28280028307)) (q (w 0x5a0c2c4df082d 0x137c285401789be 0x10603080408313 0x1a5a0c5c0671d4d) (w 0xbc7bd418d8c56 0x15602b8054832b 0x16a02bc51d00b1 0x9ec201405984ba))) (q (q (w 0x11bc049405b8116 0x962045c4750aa2 0x9041ee83d71942 0x32847ae419788ea) (w 0x1adc2a98093034e 0xeb4045851906be 0x11d43138283032e 0x32c3c18bca8117)) (q (w 0x105456a40cb8912 0xfbc0eb83428347 0x6ee1da87570eba 0x2f41a184150335) (w 0xed40dd875d0eaa 0x2c84538839508e2 0x1fb43fb87eb130a 0x186c2a541bf8c66)))) (q (q (q (w 0x184c3a78193150e 0x68e0a881a28327 0xdc427187350191 0x32621081a10a92) (w 0x18ac2d482e709d1 0x139a0e0c7bd0e62 0x1d7437180e718ce 0x382073c443076e)) (q (w 0xd1429284ad1b3a 0x24ea070c7010e0a 0x320475e848300c6 0x1174723840b087a) (w 0x18e30185b50986 0x4c40c280511dc1 0x52c1c5806303f6 0x130c03c807b00de))) (q (q (w 0x1ba028c6030b6a 0x35741a58041140a 0x1062de860300a2 0x394c00840639d46) (w 0x1ee0fb8cd717e6 0x4c607c80b50581 0x39a0e8ccf1117d 0x29745878d9d0342)) (q (w 0x2ad42568d7d1622 0x3cc24a8de90a26 0x1f9439889db054a 0x1fb43fb87e30952) (w 0x15d403c8be90c62 0x10424180f380f6 0xa5441c81c283ab 0x5f45f9866b0ad2)))))) (q (q (q (q (q (w 0x7540f782bd1dc2 0x18c02085bd01e6 0x16fc06d406380f6 0x18e020806300f7) (w 0x12a467880d31429 0x1e46f486310fc6 0x18c020807b02da 0x1a40b38ebc8083)) (q (w 0x16cc39c82230816 0xb40fd87dd0912 0x17a016c4a30d12 0xb44e2867d01ee) (w 0x16fc0a3402d8f5a 0x251c0e6848880bf 0x12247b1873680c7 0x18e031832508fa))) (q (q (w 0xef45f48b570025 0x18c079c0f108fa 0x1ec251868903f6 0x1ea031c5bd005a) (w 0x2c4c00940f381e6 0x6fc4e7401397d2 0xf4402f85bf124e 0x288c4ed8a6b0026)) (q (w 0x1ec3d486310fca 0x10fc079847d17d2 0xb403185e30c2a 0x128c25385bd00f2) (w 0x3a8c03787ac8027 0x2732009c0410026 0x18e04180870c16 0x1a009cda50025)))) (q (q (q (w 0xec40ad8c8b109e 0x1f5c49388eb014e 0x144c2df85cf0b9a 0x12a46be8cf10e62) (w 0xafc0fd834b087e 0x12a467880d30de6 0x1ea403c87e50fc6 0x1ec1698631000f)) (q (w 0x1ec02f863a8107 0x17c168800680bf 0x1040098de90106 0xb040fa8116800f) (w 0x12b405c80d31d86 0x1f8c4ed84a9092a 0x13f2020c2d30fca 0x1cc43eb84e7051e))) (q (q (w 0xec41ca897a80bf 0xfcc09583708107 0x63a043c2eb05e6 0xa72079c1a50342) (w 0x28147c280f785a2 0x10c46054117863a 0x36ec338416d8606 0x994074418f8a2e)) (q (w 0x18540fd868881d3 0x3c424483bd074a 0x3e147b18f2a81e3 0x75600d84888387) (w 0x4620ebc5e30b65 0x466256849501a6 0x31405b81271951 0x394071804c83b7))))) (q (q (q (q (w 0x71e2fa81c681cb 0x2be200fc3b3003d 0x3120f2c0b110ea 0x329c02641e7953a) (w 0x13c1ff802b0616 0x169410b85a301d6 0xae06080db00f6 0x7b625485130cad)) (q (w 0x27220fac3330751 0xba0fbc5550bde 0x9c41ad41f98b36 0xfc416082030322) (w 0x37433441fb83c2 0x166c0f080f883fb 0xb1c07cc47d0906 0x1b020fcc1f903c3))) (q (q (w 0x35dc46541ff873e 0x7ee0e681fa8403 0x3040d2804f0489 0xc1c18e8369018e) (w 0xe72063c33701d6 0xdb440982b300b2 0xffc1fe81a7172e 0x33439540598802)) (q (w 0x60c58f8059015e 0x124406e80c70cd2 0x19b408980eb03f2 0x1ca45de830100f6) (w 0x20343fb87311012 0x1ef44cd880f0d5e 0x35419b8cb3100e 0xa8202cc6bd01b6)))) (q (q (q (w 0xc7405c80c78a12 0x2d0437780c11a36 0x2cc0938d410f1a 0x1e406a80af08fa) (w 0x1662cd805900fe 0x175c06785090811 0x60e18e85690eea 0x47e08f83850871)) (q (w 0x2bc05981271681 0x3540c180c108fa 0x166c02c814500b2 0x3e616880f880b3) (w 0x18c016405980b2 0x18e06681fe805b 0x301a0a2cdf511c9 0x72c38082ad158e))) (q (q (w 0x35e46ce80a70746 0x1d8c2ab881315f2 0x1fc40d68cf10a26 0x1f8c25482e50906) (w 0x1fbc35787ed0fee 0x18ec3f28a23004a 0x7e40f885bd00f2 0x60e0fe866b00b2)) (q (w 0x204c73d85130ec5 0x1fb43fb87e51446 0x5a406b41ad8c76 0xfac74a8c8b0aea) (w 0x1fc418c85131afa 0x47c05c8195035a 0x12a43988a1b0922 0x1fb43fb8a1f0fc6)))))))) (q (q (q (q (q (q (q (w 0x18ec3f28a23004a 0x1640fc859b0b7a 0x60c0fe866b00f2 0xb44098416988fa) (w 0x6e241801b03de 0x120c00d809702ad 0x5a4296847d0096 0x33c2cd811e8037)) (q (w 0x6e00d87750cd6 0x80446f8d411235 0x246a04bc50f13da 0x6a08fc5130a2e) (w 0x47c2a5401b82fa 0x4c60be81fc823f 0x2b7a0abc31305d1 0x164c241815703c6))) (q (q (w 0x1eec537884c82af 0x346c48a41698e46 0x4840b44183918a 0x16f46e482ff041e) (w 0x168c13380e082d3 0x1d441e98fb50b52 0x10fc56381c90e0e 0x5a419487830566)) (q (w 0x60c2b589610f76 0x16f451180250952 0x9603c80b90f52 0x2be40128b330329) (w 0x1fb43f78a1f0d5e 0x16f43d4863b0fca 0x12440ab80b91d66 0x3acc17483d103f2)))) (q (q (q (w 0x3e4098801b00b2 0x31c0be847d0cd6 0x19ac0c585de804b 0x940be80cd00c6) (w 0x33c063401b8036 0x239200dc01b0eea 0x6a012c8b91a82 0x25c122401b82fa)) (q (w 0x18d43f189d10952 0x16400d831d08fa 0xcac012406383f2 0x13fc1578d78804b) (w 0x22dc45f81d100a6 0xa140d381a1034a 0x1abc084836706d2 0x1fbc4b084a9143e))) (q (q (w 0x14e75087e30fda 0x1f8c25480250575 0x11f40298d651d42 0x1640fc806300f2) (w 0x2c20d831d060e 0x6e2cd80f90036 0x4fa012c0e91335 0x10342d9405385ae)) (q (w 0x18e0d28a5c80b3 0x43204bc5cd159d 0x288c0c9817b0342 0x1abc3f687f70fca) (w 0x12a425583b10fde 0x3ca063c6350fc6 0x15342a5823f08e6 0x635a8000819b))))) (q (q (q (q (w 0x7dc067c0f30aa5 0xa1a04bc475012e 0x17c404b40e195ae 0x3312045c5550116) (w 0x3e146714097865a 0x5fc01240e99ec6 0x2c1c65985e7088a 0x3ce2018116804b)) (q (w 0x26242f38cb71e75 0x1f8c4e887e51446 0x43651e8f3a8213 0x4ea098c48b038d) (w 0x4ee7288a150322 0x14dc1b4814f1641 0x1f944ed887907e6 0x4fe31987ef0d5e))) (q (q (w 0x122407e822d0f85 0x105431240fd92ea 0x55e1a2814f8b42 0x27720b4c31d0465) (w 0x8b4298417b8596 0xc740b480fd0912 0xa6c16e80e881fb 0x3c42074c31d1ac2)) (q (w 0x5a600d832901e6 0x6c19480f30201 0x2eac02988b881e7 0x6dc0ee417d94da) (w 0x62e1e0858c8307 0x64e295844909c5 0x6c48489d31205 0xc740fe41958046)))) (q (q (q (w 0xa8459c8dbe834f 0x65403482571c36 0x1a60d383590876 0x1a40cac31d0ccd) (w 0x10ec5af406981ba 0x1a400d8359034e 0x512034c0dd032a 0x28f40118eeb15c2)) (q (w 0x4366a2810c828b 0x6a20cac9ed0121 0x145c07681a7897a 0x1cd42f38b071756) (w 0x3b65ba8ab906e2 0x20fc771813f11d5 0x2dd455c837101da 0x6b63f287bd1a46))) (q (q (w 0x4262f3817d0211 0x4240a981ab028d 0x18c400d81ad059e 0x1a4011810d028a) (w 0x22e2034ca3d0036 0x29b419482cf0806 0x179c65980ed1756 0x1f1c01240ed9a46)) (q (w 0x2b8441e8de90afa 0x288c3d489e90b8a 0x26145d787e50f7a 0x1f8c4e88bab0fd6) (w 0x312402b40259db6 0x15e48a89270a3a 0x946f483630c49 0x3b6c02b867315c2)))))) (q (q (q (q (q (w 0x27443f58baf1436 0x29ac3f687f70fc6 0x8c03487e51446 0x288c0d386b8804b) (w 0x348c1b887350f7a 0x27443f28b751572 0x5a479940578fc6 0x1f8c4e88bcd00ae)) (q (w 0x8c0348edb004a 0x15c07688ea80af 0x1a476d8bab004a 0x27443f287bd0046) (w 0x2da012c6310fc6 0x2c43f98057849a 0x2b8405986bd0036 0x1a6012802301b6))) (q (q (w 0x31243eb80a702bd 0x2c4059812704a6 0x57c2918c48814f 0x7542ed809d009a) (w 0xe540d88441014e 0x15b42e280290c46 0x2c43f980b71026 0x1fdc3de85a30b4a)) (q (w 0x202c4068bbd175e 0x44c0348809100e 0x36c35e807b0036 0x29a034c023004a) (w 0x20340da82850fee 0x4dc5018cbd100e 0x2cc09383e10d52 0x36c04c855d00f6)))) (q (q (q (w 0x2eac07980c0813b 0x1a404e86bd1e66 0x29e00d8023004a 0x6c42078e090ead) (w 0x15b45b58ac90b8a 0x2d143de8baf1026 0x2024403880b177a 0x15ec04e84a7014e)) (q (w 0x1ec00d80b10fe6 0x2642ae80230d7a 0x9601280db00d2 0x1a66248c8d0525) (w 0x5c204ec0a50315 0x238c18e83e91a6a 0x14743f288350e62 0x3462052c9030c62))) (q (q (w 0x1c0c3888c0703be 0x116414281c700ea 0x17d42f9847515aa 0x3f447140a78596) (w 0x8c00d83c11132 0xacc05340ed804a 0x11641a281a30c3a 0x1abc07688f30c22)) (q (w 0x288c5d789610fee 0x1fac3f187ed0fde 0xcdc16586390fca 0x17d42f9882f0aea) (w 0x6c0118025014a 0x6ac5cb88bc814f 0x27447987ed0fee 0x29c46886310bc6))))) (q (q (q (q (w 0x6c0128023014a 0x3cec07e8ada814b 0x94011801b014a 0x5dc0058c42814b) (w 0x93a001cc650006 0x145c54e84e7046a 0x1cc40018b7515de 0x17cc005c6310fca)) (q (w 0x29401280dd0046 0x8c5e68002814b 0x28f4052802501ba 0x1fdc367800a814b) (w 0x18c43f187ed13a2 0x2c6398bcc8017 0x374011801b0006 0x3942005c0a5004a))) (q (q (w 0x281c06a86750652 0xc28b85ed0132 0x5940b08004814b 0xfec05785b312ae) (w 0x2c4c2718b27016e 0x2f144da87310fee 0x2944048807101a 0x37463280030a2e)) (q (w 0x8c2f1801b0162 0x302052c0250016 0x365433b80b301fa 0x37401280030a2e) (w 0x6e2053c00b0046 0x32442086fb0672 0x8fc63385a106fa 0x47c5f8854d0926)))) (q (q (q (w 0x2cc035887908e2 0x1fdc4da880b01d6 0x20245e28b13101a 0x201c39884e309ce) (w 0x2dc12680b10a2e 0x29c4048bc51626 0x166406e80230006 0x2c00d80b1004a)) (q (w 0xa035c575014a 0x9406e80230a2e 0x9406e8002814f 0x5341bc884e8007) (w 0x311402a81b70326 0x293c52d849909c6 0x2d143d88731175e 0x63c0548bbd178a))) (q (q (w 0x26dc40488071016 0x8c05380030ce2 0x2c407580250b32 0x1ac04c80a50036) (w 0x30c14f40038016 0x966af80328017 0x1ae0d2830b06d1 0xd140a08a3f0525)) (q (w 0xbb4096851a814b 0x23ea04bc289012e 0x15b462787a902b2 0x6c1ac80e8814f) (w 0x19c16e81c28153 0x2a42b481671276 0xc18e8d610536 0x2c5c47140678036))))))) (q (q (q (q (q (q (w 0x155c6f781c500ce 0x6c318890911a2 0xd7a054c63f00cf 0xd84064c02908e2) (w 0x1ae405488cd0292 0x288c3f18def0b7e 0x1fb43fb87eb175e 0x1f944ed806713e2)) (q (w 0x2a600180790c62 0xd0c0128d151a41 0x13a420287730eda 0x35841ca816d0242) (w 0xc7405c8a71047e 0x54c4758a9d08e2 0x2ebc39880a911b2 0x1fdc3f189610fd6))) (q (q (w 0x19c4f888790fda 0x1e431887e513b6 0xeac06440a98006 0x8fc2df8d930522) (w 0xdc206eca71072a 0x4fc68a80e99a42 0x54c3ea84710512 0x56c11f80dd11b2)) (q (w 0x19c4f880a905ca 0x1fac5d787e513b6 0x1fb43fb87e312c2 0x19e00180790c62) (w 0xc741a5800f022d 0xe72007c0030036 0x1d4c28c81a10e5e 0x10041f7800906e2)))) (q (q (q (w 0x56c14881c107fa 0x52441780791b26 0x1ae43f687f70fc6 0x2ebc01487e51446) (w 0x242447186310fd6 0x28c36840a9800e 0x52454e80c90366 0x17ac2d240a395e2)) (q (w 0xffc1f78371042e 0xa4423881c10802 0x1c15280a302b6 0x2ebc3de8a230fc6) (w 0x27c43f687f70fd6 0x1f942ab87d713b6 0x28e054863100f2 0x2e476981c5014d))) (q (q (w 0x1f9451180a3153a 0xc00380a90c62 0x1e033800f0036 0x12240de84190bfd) (w 0x10a033c31d0fb6 0x38c01b8907018e 0x2a445a48cf10d9a 0x20bc03c89030a26)) (q (w 0x1fac4c288d10596 0x1fb43fb87e30952 0x255c06540438c62 0x1946ac801100ce) (w 0xc7409989c51536 0x79415981c880cf 0x33c31081508147 0x1c0405185cd082a))))) (q (q (q (q (w 0x3640668519068a 0xca403389070272 0x271454d80650d12 0xb2c417831d0266) (w 0x1fac4c287e51446 0x1fbc35787e312c2 0x1fb43fb8079047e 0x6c00180070c62)) (q (w 0x4cc00d88d10086 0x10e18e8003000e 0xc740018133006d 0x23d40f58cae8147) (w 0x4cc4e280790146 0x169a053c003063a 0x3484031823f0c02 0x15b4561862b10e2))) (q (q (w 0x25c403440a988e2 0x8fc2e785131afa 0x2702034cb571226 0x35f458781ed0c36) (w 0x5cc00e40c78952 0x31c11f85cf037e 0x2d5c054856500d2 0x27c443c84a912c2)) (q (w 0x101a00ec493072a 0x312463585551582 0xc8c46988d7047e 0x71416380a7003a) (w 0xe5405c8d61053a 0x27c4249849508e2 0x261425487f710f2 0x1fb451189db175e)))) (q (q (q (w 0x18c43f287eb0fc6 0x2d5c18e85990cda 0x10c001800700f2 0x18ac24580e8803b) (w 0x16f406540698ada 0xb1c050843f00d2 0x273a050c0b9053a 0x155456180d902e6)) (q (w 0x11c405088d7037e 0x358414e81c5058e 0x1fdc35784950172 0x288c4ed8baf12c2) (w 0x1fb43f780270736 0x10fc3f287eb0fc6 0x44194863114e2 0x1940338d590d12))) (q (q (w 0x271400e84a71536 0x1e45ab831d0266 0x760218003000e 0x65c1cb8bf5010d) (w 0x62c3e188f3041e 0xe9c6be8903030e 0x8fc30181d319be 0x12a43fb890702f6)) (q (w 0x1c945d7876512c2 0x1fac3f187ed1f4e 0xb2c19582890fca 0x20bc46888e30c62) (w 0xd841af402780f2 0x1db4097808c8087 0x1f5c14480250dea 0x12544f888790e62)))))) (q (q (q (q (q (w 0x964ed8493072a 0xd1430080bd029d 0x15942b38d2100d2 0x15d411f80250c56) (w 0x21e451185990cda 0x276c24a849313e2 0xb2c001807908e2 0x27c184815e80cb)) (q (w 0xcac035815b012e 0x2584474817b0772 0x92034c2cb072a 0x19411f80690aaa) (w 0x1fac5d787250b32 0x1fbc35787e312c2 0x1fdc238849513e2 0x1f944ed84930fda))) (q (q (w 0x9600180790c62 0x2cd46248c6b01f5 0x34e2032c32311a6 0x184c52c40698c06) (w 0x1f5c14883ef0376 0x129c03488d70aaa 0x233411f815b00ca 0x11c41ca8025119e)) (q (w 0x1fdc4f88493092a 0x1fb44ed89850952 0x18c43f287eb0fc6 0x9c001807916ae) (w 0x7400180070036 0xe2c05a8a14803b 0xf9c2ec822f0b76 0x1e400d860300a2)))) (q (q (q (w 0x960018143001e 0x4b4239837901a1 0x35f4537854b09c6 0x20bc481815b0a26) (w 0x251a013c23f0952 0x241c561865f038a 0x1eb40a58013005a 0x1fb439887f7004e)) (q (w 0x238c31887e50fc6 0x1c2cc80790036 0x9e00e800f0006 0x33c45878ab501cd) (w 0x14648985131afa 0x2ad40cc80411171 0x12a4472851314ba 0x12543f687f70fc6))) (q (q (w 0x6ea020c7e513b6 0x184c29e814f00c6 0x1f5c14883ef06e2 0x11c402885550ac6) (w 0x21e4254873116ae 0x124c1ca849513e2 0x1460ad823f13b6 0x3c15280250082)) (q (w 0x1f8c3f58985175e 0x18c43f287ed0fee 0xc03c8007003a 0x197c07b4025804e) (w 0x2e401287ad005a 0x18c43f289db092a 0x740018007004e 0x2c40ce80b2800f))))) (q (q (q (q (w 0x1c00180790036 0x185c3c18dc8803b 0x1f8414d80c31816 0x9616e831d1036) (w 0x1e6c1c68d6d161d 0xbdc3eb8c59074e 0x44c01280c10216 0x12416e859308d6)) (q (w 0x2cb4057801d016e 0x6c05880d5024e 0x1c059800300f2 0x16d42178184804b) (w 0x2c05187391c7a 0x161c55680850776 0x9430180370c0e 0x12416e859308d6))) (q (q (w 0x2cb4057801d016e 0xc03c80d5024e 0x269a005c0070166 0x2e40e2849513be) (w 0xc743f0829b003b 0x26416e801b0162 0x4f42724025800e 0x48c19582510f32)) (q (w 0x36c01280c10216 0x2cb405780eb00f6 0x1554001807901aa 0x30a013c0070132) (w 0x9bc0c481cd00b2 0x1f8414d85bd138a 0xc7401281331eea 0xb7400180790036)))) (q (q (q (w 0xcac00f82f68083 0x9c02080c10216 0x3ac00580990aaa 0x3540938b2d015e) (w 0xc03c801b0162 0x2da005c0070166 0x2cc03c8159033a 0x2c001801b0162)) (q (w 0xa40ab401f800e 0x1e643e484711892 0x1cb45cc84db0766 0x1e42aa80eb0bca) (w 0x2013c0db00f6 0x56c67883cb0b9e 0x1e644da805f175e 0xe6c3ce879b0f3e))) (q (q (w 0x155404185dd164e 0x2f144da81188003 0x18941fd81d680b3 0x1643c987cd09c6) (w 0x153411f81990126 0x1e400d80b101d6 0x322c4b2405f8006 0x1cc40c084950112)) (q (w 0x1e6c3cc8bc5136a 0x1e4c57140658f3a 0x66420a80590ed2 0x31242a6823f00be) (w 0xd420d85d700ca 0x9c2cc8001015e 0x3c06080eb05a2 0x2dc2aa80830016))))))))) (q (q (q (q (q (q (q (w 0x49c00f8099167a 0x2c4059800300f2 0x2c4a000c0070036 0x2c400080571372) (w 0x2e00380db0036 0x9b42e683fb084d 0xf7c2a983a70042 0x2f143b2879b0f42)) (q (w 0x11d4038877d13b6 0x34e405b810f1626 0x400580670c06 0x1c001801b0162) (w 0x20740b28a468017 0xc7424481cd1ac2 0x2c03d8001004a 0x154015401f800e))) (q (q (w 0x155408885e503b2 0x30419580db0132 0x2ec12185b68043 0x35407580af005e) (w 0xe542388020804b 0x1f243d987c10e42 0x18b462c87a70f32 0x42c0918cb10df2)) (q (w 0x6c05880db003e 0x155406a800300f2 0x7e003800b0132 0xc742ff81cd0821) (w 0x2c00d80410912 0x269a010c01f0002 0x8740cc8a591bd6 0x1c741f98005076a)))) (q (q (q (w 0x21c05c80250eba 0x12541a1807506e2 0x1ddc09c8471047e 0x1ccc39f879d0f0a) (w 0x261405b839b072a 0x1bec3eb89e312fe 0xcac37c810318b2 0x166401080c10216)) (q (w 0x2c04c8555003e 0x425380eb01aa 0x1e400d80070162 0x744a340058006) (w 0x1a82005c2d1053a 0x1b2a00ec04f0b42 0x4a44c780bf178a 0x11c411f801c803f))) (q (q (w 0x1e6c1718798803b 0x128c078401d803a 0xc2c00f80af00b6 0x1794396801d034a) (w 0x2dc2aa80eb01b6 0x7603c80991472 0x1eb4016865f0015 0x3c04c80c1003a)) (q (w 0x2c400280150026 0x4001801b000e 0x49c04780b28003 0xe000807f018a) (w 0x112c648817f0dcd 0x6a45838cb304ca 0x44988ab114c2 0xdc1a78038800b))))) (q (q (q (q (w 0x447740078002 0x3e00089188017 0x24e2009c00111fd 0x4495401b8002) (w 0x86000890c803f 0x1ba012c0011191 0x406240278002 0xb600088dc8057)) (q (w 0x211a01ac0011261 0x436b40378002 0x13e0008ee48083 0x2ac202ac0011d45) (w 0x407740578002 0x16e000815c80b3 0x5aa02fc00113c1 0x408340658002))) (q (q (w 0x1a60008ef080cf 0x13e2037c0010a69 0x42a140718002 0x20e0008a7c80f7) (w 0x2cba042c0011401 0x459540878002 0x23e0008976811b 0xc2049c00102c5)) (q (w 0x401c40318002 0xf6000803c8073 0x17200cc0010031 0x4036405d8002) (w 0x27e0008eec80db 0x4d2050c0011321 0x40f340a38002 0x600081da814f)))) (q (q (q (w 0x2a6c3c1811500cd 0x5e427140679482 0x441e182188153 0xe00180b08023) (w 0x2d60598d7b015d 0x86a033c02700cd 0x170456483ed0fa6 0x368c47840bb8bca)) (q (w 0x194428381f2817f 0x1fac4c28269088e 0x1fb43fb87e313a2 0x27e432885d30baa) (w 0x3d6c05f85550fca 0x1f9451189f914d6 0x36405240bf8c66 0xd0403b804f00d6))) (q (q (w 0x1fbc4e886af067e 0x6c01086310fc6 0x328c05f801f0016 0x274402f8834809f) (w 0x2c00d86330fc6 0x2382027c04f017e 0x4a035c8e31636 0x11402840778126)) (q (w 0x46c010805d054a 0x22a022c00b00f2 0x1140098475161a 0x2ebc3b289850fee) (w 0x1fac3f187ed1446 0x13c03c86330fca 0x1465c4801f006e 0x3e401682891f4d)))))) (q (q (q (q (q (w 0x1765c4800b003e 0x8fc2a98a950d91 0x1740108471131e 0x276c3fb86af0106) (w 0x18ec3f287ed0fde 0x2e2401b800b004a 0x13e027807900a2 0x1462c9860305b5)) (q (w 0x1aa02ec02716cd 0x27e43298a43061a 0x17a035c5cb1446 0x274400d8835012a) (w 0x2e2400586330fc6 0x12c0fd80f48117 0x7a450a81ab078a 0x29d4257409385a2))) (q (q (w 0x28541a980d31c82 0x5400781e91ca2 0x5631987e30952 0xa2402e8d930069) (w 0x13c0458015005a 0x12aa02ecb890016 0xe9c20a8d210a4a 0x337c18584ef0756)) (q (w 0xee40e9809701c6 0x1a42ac8041013e 0x174007894902b6 0x2ebc4b084a90d5e) (w 0x1fac3f187ef0e4a 0xb414486330fca 0xdc0278575002a 0x22c03c8b890016)))) (q (q (q (w 0xb2c0378d308017 0xb2c01640158016 0x2c00ac0150083 0x30e41948194809f) (w 0x3a7c011800b058e 0x18c419887e313a2 0x1aa011c0a10046 0x17631887e50276)) (q (w 0x28442c683890791 0x7a47288a151d2e 0x13c01181ab00a6 0x13e16780848047) (w 0x2c01181e1005d 0x13c163866480d3 0x1ae0058023005e 0x30940e2821900c9))) (q (q (w 0x12c049820300ba 0x6441ad827100d6 0x394450a8e971422 0xbc163804f03d2) (w 0x8e034800b0046 0x26143fb8a510089 0x1f8c3f689f9175e 0x56431887e50fd6)) (q (w 0x294403b40238046 0x18c43f289db13f2 0x2c00a80230b36 0x2c1678024802b) (w 0x73a005cb9d002a 0xd244344015839a 0x1e0c08e894a8047 0x12240308609138a))))) (q (q (q (q (w 0xf2017c2dd0092 0x641a58869138a 0x180c0308482807b 0x1260408e50808b) (w 0x23400f81831775 0x1c42b2805313c6 0x2ae41af870f14e2 0x26144e88a091516)) (q (w 0x3c02d87eb0fc6 0x166c01082a50122 0x12e5ce80790036 0x3c29380490145) (w 0x2c01e801b0356 0x126025803d973a 0x2eec56181af03b9 0xa945ce808d003e))) (q (q (w 0x441e640498092 0x1240f480230ec2 0x1c3c169800b002a 0x1455c8a8b06be) (w 0x288c3de898513a2 0x1f943f587e31412 0x6c048800f00b6 0x1601e8b9d00f2)) (q (w 0x276c69c8ca300ed 0x275400f86730bc6 0x274403c801b00f6 0x10431987e50fc6) (w 0x276402f8b9d000a 0x274401680790036 0x1402086330fc6 0x281c00d4011973a)))) (q (q (q (w 0x27445ce8015805a 0x132c01740238fc6 0x328c0108a7100e2 0x18cc00880230016) (w 0x1540028b9d0082 0x12c40c6402f8b7a 0x278c145828d151a 0xb401b85550272)) (q (w 0x1f8c25487eb130a 0x3c00280410c66 0xa8a01ec011173a 0x330c05c82f50d26) (w 0x8401c84950b6a 0x11400386030986 0x8c017803d003e 0x276c00585bd00aa))) (q (q (w 0x1402086330fca 0x8e00882dd173a 0x18cc3f189d10029 0x445ce80050082) (w 0x7d456381c8802b 0xa2c21983ef0e0e 0x2a1c4f1800d072a 0x288c2aa87e9134e)) (q (w 0xbe013877a801b 0x8400a800d003e 0xb401b800b1946 0x26145d787e30fca) (w 0x18cc3f786af0fd6 0x8c5ce80050082 0x144c0318644801b 0x368403680130836))))))) (q (q (q (q (q (q (w 0xdc0058cf30236 0x1fb43fb87eb175e 0xb7400280410c66 0x3400780230022) (w 0xa40214015973a 0xdc01a806500ae 0x1c58980128073 0x8454683190072)) (q (w 0x343400f801b002a 0x8c006800f007a 0x288c016800b0022 0x1fac5d787e513b6) (w 0x18cc3f184a913a2 0x165ce80050082 0x21641a3834f002d 0x1143018483011e))) (q (q (w 0x145c018400780f2 0xca4728807a801b 0x1fb43fb800c8023 0x1401282cf0c66) (w 0x2e74122801b173a 0x4e6a0802c801b 0x234338847d00bd 0x18cc3f189d10036)) (q (w 0x560028025059e 0x19c00780f90025 0x1e400280250016 0xa43e380e08027) (w 0x21c02b85c512d2 0x124401b803500aa 0x1f943de87311446 0x18cc3f58985175e)))) (q (q (q (w 0x7c0028025059e 0x4c5ce801500f2 0xb3c31987e30952 0x2e7400a8005004a) (w 0x35043bd800e8027 0x640168079004e 0x12a4009800d000e 0x2c16786330fc6)) (q (w 0x1e5ce8005004a 0x234622898f029d 0x26c339400d806e 0x348c1a2800d0022) (w 0x276c167808316ea 0x1fdc3f58baf0fca 0x2ae43f786af0fda 0x943a287e313a2))) (q (q (w 0x6c0038021000a 0x2ad4007400d973a 0x1e40058067014e 0x1fdc3f184a9001a) (w 0x1c01086310fda 0x3e0028b9d004a 0x17a42f5819f06bd 0x8f435980470c4a)) (q (w 0xd84146869d0746 0x364c01681b3072a 0x1540328057196e 0x2b3400780350032) (w 0x1f8c01b800b05ca 0x1fac5d787bd1446 0x21e43f687f7143e 0x9431887e513b6))))) (q (q (q (q (w 0x2e740038021000a 0x2e7401282cf001a 0x1e0158005800a 0x1f2005c00501d5) (w 0xa006c005024e 0x1fc059812716ca 0x42c6f24003800a 0x1400381130182)) (q (w 0x103c1b984be801f 0x2c5454c846d08e6 0x2c00380731782 0x6400e80c08023) (w 0x16407c87ad0162 0x1c00280270b96 0x22407f84fa8027 0x343f48cf1160a))) (q (q (w 0x1ad400980b3024e 0x26d45a28baf0fee 0x29443fd87fd0ffe 0x2642aa85cb054a) (w 0x1c002805900f2 0x304085803a801b 0x14003800d0132 0x1402c80670027)) (q (w 0x46c59680ae802b 0x3406a8001024e 0x1c00280b30b96 0xc5200ac015002f) (w 0x5bc008401b851a 0x15542e5800d01aa 0x2642f2805900f2 0x36c2538005000e)))) (q (q (q (w 0x4600b8005002a 0x2ea00ac0a909d1 0x5420285e50b8a 0x1c743b987e9009a) (w 0x2ebc3e0819b0e46 0x1fd42198009168a 0xe541cd87fb0ffa 0x2a64328828d0516)) (q (w 0xb9400880b1157a 0x172c2aa80790026 0x3406a809900b2 0x260058005000e) (w 0x172c003400d8aea 0x4e52880068023 0x1ffc4e887f70005 0x91404880130fea))) (q (q (w 0x140828e508007 0x4c430740178012 0x2b74664812b025a 0x294200ec0070016) (w 0x7200fc0070e16 0x4407c80d50216 0x14060800300fe 0x865e180b6803b)) (q (w 0x1400480b10d76 0x7c06a4023800e 0x1fc060801d0046 0x2ca00ec0050006) (w 0x5c19487db015a 0x140088e5103d2 0x35200bc009000e 0x4400e80171b22)))))) (q (q (q (q (q (w 0x1c002807f0006 0x4423e8000802f 0x24002801700a2 0x164c013803e803b) (w 0x2c40108009002e 0x5e0038005003a 0x7600b800501b5 0x1fd44e885170cf1)) (q (w 0xc72883290ca2 0x24002807f0d7a 0xe00b8011000e 0x1fc35e81011e59) (w 0x5c00380110006 0x7e03c8003800a 0x29bc25981750689 0xf4c39180d70e9a))) (q (q (w 0x1fd454c878507fa 0x49c5508b8d0ebe 0x2cc2f585e90226 0x1c00e800d003e) (w 0x11f400b80050022 0x132010c49107a2 0x3c1488881016a 0x7c2f585e90182)) (q (w 0x8e00e8017000a 0xcc07285250959 0xe3c011801901aa 0x374c40981c50366) (w 0x1fec5de89b50df6 0x2dc23e80b30026 0x17ac2f481130042 0xc0058005003e)))) (q (q (q (w 0x1c008801d002e 0x2404e810a8027 0x2dc2f1802f000a 0x2ef40898abd196e) (w 0x4c0588a510ff6 0xc00480050022 0x86003801d002e 0x2400281590215)) (q (w 0x223400a40238006 0xa34072835f0a4a 0x8c00c80d506c2 0x2af40d980210166) (w 0x1c8c4da85eb0bd2 0x374c65b80b70fea 0xe5452887fb177a 0x4c05881131532))) (q (q (w 0x1400f800b001a 0x4400380170006 0x14640aa400d803a 0x74003800b003e) (w 0x44c3fa80c109b6 0x11f40588a51001a 0x4400e800b000a 0x4e00b8007003e)) (q (w 0x37c09280bd0155 0xcc03a82cd0866 0x86c06a871d0e32 0x6c41ff82e50032) (w 0x21f412e823d0026 0x1f046e98d691336 0x10841ca8bbd175e 0x2f0454c87fb0ffa))))) (q (q (q (w 0x44c23e80b114a2 0x14005801f001a 0x1c00e80170006 0x56400740138022) (w 0x260018009002e 0x10041e9828b0035 0x49c3af8a99157a 0x2c06a80130226)) (q (w 0x44003801f003a 0x2400c8017000a 0xc00b83d10922 0x3541b08718801f) (w 0x2417280191346 0x374c6b4899b0362 0x1fd45de8baf0f82 0x294454c87fb0ffa))) (q (w 0x34089800f0162 0x5c00180050016 0x2001c007003a 0x4400280030026) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h84 h90 h105 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475947 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z993 84),Z1869,Z2832⟩,⟨⟨(R u71 Z310 71),Z3976,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R u121 (R u105 Z2098 105) 121),Z3257⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,(R Z1478 u125 125),Z2361,Z3488⟩,⟨Z709,(R u65 Z1670 65),(R (R Z2618 u52 52) u59 59),Z3715⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3904,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,(R u6 Z1918 6),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z373 1),Z3998,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u105 Z2150 105),Z3326⟩,⟨⟨Z580,Z4137,Z580,Z580⟩,Z1517,(R u48 Z2390 48),Z3557⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1742 u114 114),Z2713,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),(R u7 Z1962 7),Z3097⟩,⟨⟨(R Z442 u26 26),Z4023,(R Z442 u26 26),(R Z442 u26 26)⟩,(R (R Z1372 u89 89) u123 123),Z2214,Z3378⟩,⟨Z625,Z1550,(R Z2430 u112 112),Z3617⟩,⟨(R u65 Z830 65),Z1780,(R u56 Z2755 56),Z3806⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),(R u71 Z2002 71),Z3200⟩,⟨⟨Z487,Z4078,Z487,Z487⟩,(R u90 Z1417 90),Z2291,Z3427⟩,⟨(R u70 Z674 70),(R u32 Z1590 32),(R u57 Z2503 57),Z3653⟩,⟨(R u84 Z926 84),Z1828,(R (R Z2805 u114 114) u120 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1001 84),Z1880,Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3980,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),(R u121 (R u105 Z2106 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z551 u44 44),Z4118,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1483 32),Z2374,Z3496⟩,⟨(R u71 Z721 71),(R u105 (R u65 Z1681 65) 105),(R (R Z2644 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1043,(R u70 Z1935 70),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z385 1),Z4006,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1330,Z2188,Z3333⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,Z1534,Z2395,Z3575⟩,⟨(R (R Z789 u96 96) u112 112),Z1748,(R Z2725 u61 61),Z3776⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3936,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u70 Z1089 70),(R u7 Z1971 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u90 Z459 90),Z4030,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u32 Z1381 32),Z2257,Z3385⟩,⟨Z633,Z1572,(R u48 Z2444 48),Z3623⟩,⟨(R (R Z866 u20 20) u26 26),Z1794,(R u50 Z2759 50),Z3826⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3958,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),Z2011,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,Z1449,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3434⟩,⟨Z682,(R (R u32 Z1610 32) u64 64),(R u50 Z2560 50),Z3661⟩,⟨(R u84 Z933 84),Z1839,(R u56 Z2809 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,Z1890,(R Z2853 u120 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3988,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1235 57),Z2117,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,Z1491,Z2382,Z3505⟩,⟨(R u71 Z729 71),Z1698,(R u84 Z2682 84),Z3735⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R Z1053 u69 69),(R u70 Z1944 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4012,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1339,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨(R Z602 u5 5),Z4160,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1538 32),Z2401,Z3591⟩,⟨(R u1 Z798 1),Z1760,Z2736,Z3784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3940,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u7 Z1977 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z469,Z4066,Z469,Z469⟩,(R u90 (R u84 Z1403 84) 90),Z2264,Z3405⟩,⟨(R u6 Z647 6),Z1578,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3639⟩,⟨(R u90 (R u84 Z882 84) 90),Z1799,(R u56 Z2768 56),Z3830⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3962,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u56 Z2023 56),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z510,Z4089,Z510,Z510⟩,(R Z1453 u61 61),Z2306,Z3441⟩,⟨(R u7 Z694 7),Z1640,(R (R u50 Z2566 50) u58 58),Z3668⟩,⟨Z942,Z1847,(R u56 Z2813 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R Z1901 u69 69),(R Z2857 u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3994,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1312 90),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3320⟩,⟨⟨Z575,Z4130,Z575,Z575⟩,(R u90 Z1512 90),(R u48 Z2386 48),Z3521⟩,⟨Z739,(R u50 Z1707 50),Z2700,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R u70 Z1950 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z421,Z4018,Z421,Z421⟩,(R Z1347 u59 59),(R u105 Z2200 105),Z3372⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,(R u32 Z1543 32),Z2424,Z3613⟩,⟨(R u1 Z809 1),Z1774,(R (R Z2751 u113 113) u125 125),Z3791⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3944,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),(R u71 Z1993 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,(R u84 Z1410 84),(R Z2271 u112 112),Z3417⟩,⟨(R u70 Z667 70),(R Z1583 u96 96),(R u57 (R u50 Z2496 50) 57),Z3645⟩,⟨Z913,(R Z1821 u44 44),Z2788,Z3837⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3970,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R (R Z2062 u112 112) u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1462,(R u105 Z2313 105),Z3454⟩,⟨(R u7 Z701 7),(R u1 Z1653 1),Z2613,Z3708⟩,⟨(R u84 Z986 84),Z1851,Z2818,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z998 84),(R Z1874 u5 5),Z2843⟩,⟨⟨(R u71 Z311 71),Z3977,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u56 (R u32 Z1172 32) 56),(R u121 (R u105 Z2100 105) 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R (R Z1479 u89 89) u125 125),Z2363,Z3489⟩,⟨(R u71 Z714 71),(R u65 Z1673 65),Z2627,Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,(R u6 Z1921 6),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4003,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u90 Z1321 90) u122 122),(R u105 Z2152 105),Z3327⟩,⟨⟨Z581,Z4138,Z581,Z581⟩,(R u90 Z1525 90),(R u48 Z2392 48),Z3559⟩,⟨(R u48 Z752 48),(R Z1743 u114 114),(R Z2721 u61 61),Z3763⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z3098⟩,⟨⟨(R u90 Z450 90),Z4026,(R u90 Z450 90),(R u90 Z450 90)⟩,(R Z1373 u123 123),(R Z2221 u123 123),Z3380⟩,⟨(R Z627 u69 69),Z1552,(R Z2431 u112 112),Z3618⟩,⟨(R (R Z840 u89 89) u113 113),Z1784,(R u56 Z2756 56),Z3808⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3955,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u71 Z2003 71),Z3204⟩,⟨⟨Z490,Z4079,Z490,Z490⟩,(R u84 Z1421 84),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3430⟩,⟨(R u70 Z676 70),(R u32 Z1592 32),(R u57 Z2505 57),Z3654⟩,⟨(R u84 Z928 84),Z1833,Z2806,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1002 84),Z1881,Z2847⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,(R u57 Z1231 57),(R u121 (R u105 Z2107 105) 121),Z3291⟩,⟨⟨(R Z552 u44 44),Z4120,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1484 32),(R Z2377 u112 112),Z3498⟩,⟨(R u71 Z723 71),(R u105 (R u65 Z1684 65) 105),(R Z2645 u123 123),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3915,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨⟨(R Z391 u41 41),Z4009,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1333,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3335⟩,⟨⟨Z596,Z4156,Z596,Z596⟩,(R u32 Z1535 32),Z2396,Z3578⟩,⟨(R (R Z791 u96 96) u112 112),Z1751,(R Z2726 u61 61),Z3778⟩⟩,⟨⟨⟨Z189,Z3937,Z189,Z189⟩,(R u70 Z1091 70),(R u7 Z1973 7),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,(R u32 Z1382 32),Z2258,Z3386⟩,⟨(R u6 Z635 6),Z1573,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3629⟩,⟨(R u84 Z872 84),Z1795,(R u56 (R u50 Z2764 50) 56),Z3827⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3959,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u48 Z2016 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,(R Z1450 u61 61),(R (R Z2302 u41 41) u61 61),Z3436⟩,⟨Z686,(R (R u32 Z1611 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3663⟩,⟨Z935,Z1841,(R u56 Z2810 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1011,Z1892,(R Z2854 u120 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3991,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1237 u26 26),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3317⟩,⟨⟨Z562,Z4126,Z562,Z562⟩,(R u32 Z1496 32),(R u48 Z2383 48),Z3506⟩,⟨(R u71 Z730 71),(R u50 Z1699 50),(R u84 Z2683 84),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1054 u69 69),(R u70 Z1946 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1344 u59 59),(R (R Z2196 u41 41) u59 59),Z3351⟩,⟨⟨Z609,Z4161,Z609,Z609⟩,(R u32 Z1539 32),Z2419,Z3593⟩,⟨(R u1 Z800 1),Z1763,(R (R Z2747 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3941,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),(R u7 Z1978 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,(R u90 Z1404 90),Z2265,Z3410⟩,⟨(R u6 Z650 6),Z1579,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3641⟩,⟨Z898,Z1800,(R u50 Z2770 50),Z3831⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3967,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),(R u56 (R u48 Z2025 48) 56),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,(R Z1454 u61 61),(R u105 Z2307 105),Z3443⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩,⟨Z950,Z1848,(R u56 Z2814 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),Z1905,(R u56 Z2862 56)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3995,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3321⟩,⟨⟨Z577,Z4131,Z577,Z577⟩,(R u90 Z1513 90),(R u48 Z2387 48),Z3522⟩,⟨(R u48 Z743 48),(R u50 Z1710 50),Z2706,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1065 6),(R u70 Z1951 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z425,Z4020,Z425,Z425⟩,(R Z1348 u59 59),(R u105 Z2207 105),Z3373⟩,⟨Z618,(R u32 Z1544 32),Z2425,Z3614⟩,⟨(R u1 Z811 1),Z1775,(R (R Z2752 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3949,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u71 Z1997 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z481,Z4074,Z481,Z481⟩,Z1411,(R Z2272 u112 112),Z3422⟩,⟨(R u70 Z668 70),(R Z1584 u96 96),(R u57 (R u50 Z2497 50) 57),Z3649⟩,⟨Z916,(R (R Z1823 u44 44) u52 52),(R (R Z2800 u114 114) u120 120),Z3839⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3973,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R (R Z2063 u112 112) u120 120),Z3245⟩,⟨⟨Z524,Z4108,Z524,Z524⟩,Z1468,(R u105 Z2315 105),Z3456⟩,⟨(R u7 Z703 7),(R u1 Z1656 1),(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨(R u84 Z987 84),Z1852,Z2819,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z999 84),(R Z1875 u5 5),Z2844⟩,⟨⟨(R u71 Z312 71),Z3978,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u56 (R u32 Z1178 32) 56),(R u121 (R u105 Z2102 105) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z530,Z4114,Z530,Z530⟩,(R (R Z1480 u89 89) u125 125),Z2365,Z3491⟩,⟨(R u71 Z717 71),(R u105 (R u65 Z1675 65) 105),(R (R Z2641 u113 113) u123 123),Z3718⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,(R u6 Z1924 6),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4004,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1322,(R Z2169 u122 122),Z3328⟩,⟨⟨Z584,Z4139,Z584,Z584⟩,(R u90 Z1526 90),Z2393,Z3572⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1744 u114 114),(R Z2722 u61 61),Z3764⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3934,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u6 Z1076 6),(R u7 Z1967 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u90 Z453 90),Z4027,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R Z1374 u89 89) u123 123),Z2252,Z3382⟩,⟨(R Z628 u69 69),Z1553,(R Z2432 u112 112),Z3619⟩,⟨Z845,Z1786,(R u56 Z2757 56),Z3823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3956,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u71 Z2004 71),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1428,(R (R Z2298 u41 41) u46 46),Z3432⟩,⟨(R u70 Z677 70),(R u32 Z1599 32),(R u50 Z2547 50),Z3656⟩,⟨(R u84 Z929 84),Z1834,(R u56 Z2807 56),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1003 84),Z1884,Z2849⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3986,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1232 57),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z553 u44 44),Z4121,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1485 32),(R Z2379 u112 112),Z3500⟩,⟨(R u71 Z726 71),Z1693,(R (R Z2646 u113 113) u123 123),Z3724⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3916,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,(R u70 Z1940 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z396 65),Z4010,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1334,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3337⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u32 Z1536 32),Z2398,Z3579⟩,⟨Z792,Z1752,Z2729,Z3780⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3938,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u7 Z1974 7),(R Z3103 u123 123)⟩,⟨⟨(R u90 Z463 90),Z4063,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1385,Z2259,Z3388⟩,⟨(R u6 Z638 6),Z1575,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3632⟩,⟨(R u90 (R u84 Z873 84) 90),Z1796,(R u56 (R u50 Z2765 50) 56),Z3828⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3960,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u56 (R u48 Z2019 48) 56),Z3211⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,(R Z1451 u61 61),(R u105 Z2303 105),Z3437⟩,⟨(R u7 Z688 7),(R (R u32 Z1612 32) u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3665⟩,⟨Z937,Z1844,(R u56 Z2811 56),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3897,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1013,Z1895,(R Z2855 u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3992,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u90 Z1306 90),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3318⟩,⟨⟨Z568,Z4127,Z568,Z568⟩,(R u32 Z1497 32),(R u48 Z2384 48),Z3517⟩,⟨(R u71 Z732 71),(R u50 Z1701 50),(R u84 Z2693 84),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,(R u70 Z1947 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4014,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1345 u59 59),(R u105 Z2197 105),Z3352⟩,⟨⟨Z610,Z4165,Z610,Z610⟩,(R u32 Z1540 32),Z2420,Z3596⟩,⟨(R u1 Z804 1),Z1768,(R (R Z2748 u113 113) u125 125),Z3787⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3942,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,(R u90 Z1405 90),Z2269,Z3412⟩,⟨(R Z656 u46 46),(R Z1581 u96 96),(R u57 (R u50 Z2490 50) 57),Z3642⟩,⟨Z909,Z1803,(R u50 Z2771 50),Z3833⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3968,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),(R u56 (R u48 Z2028 48) 56),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z516,Z4103,Z516,Z516⟩,Z1456,(R u105 Z2309 105),Z3445⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),Z2594,Z3674⟩,⟨(R u84 Z980 84),Z1849,(R u56 Z2815 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),(R u6 Z1912 6),(R u56 Z2863 56)⟩,⟨⟨Z368,Z3996,Z368,Z368⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u105 Z2144 105),Z3323⟩,⟨⟨Z578,Z4134,Z578,Z578⟩,(R u90 Z1514 90),(R u48 Z2388 48),Z3524⟩,⟨(R u32 Z745 32),Z1715,Z2707,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1069 6),Z1952,Z3095⟩,⟨⟨Z428,Z4021,Z428,Z428⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2209 105),Z3375⟩,⟨Z619,Z1547,Z2427,Z3615⟩,⟨(R u65 Z821 65),Z1777,Z2753,Z3803⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u71 Z1999 71),Z3198⟩,⟨⟨Z484,Z4075,Z484,Z484⟩,(R u90 (R u84 Z1415 84) 90),(R Z2274 u112 112),Z3424⟩,⟨(R u70 Z670 70),(R Z1585 u96 96),(R u57 Z2499 57),Z3651⟩,⟨(R Z919 u20 20),(R (R Z1824 u44 44) u52 52),(R (R Z2801 u114 114) u120 120),Z3840⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3974,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u121 (R u105 Z2093 105) 121),Z3246⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2320 105),Z3465⟩,⟨(R u7 Z704 7),(R u1 Z1659 1),(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨(R u84 Z991 84),Z1860,Z2823,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z1000 84),(R Z1876 u5 5),Z2845⟩,⟨⟨(R u71 Z313 71),Z3979,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1213 u96 96) u120 120),(R u121 (R u105 Z2104 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z550 u44 44),Z4117,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1481,Z2372,Z3495⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,(R Z1926 u46 46),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4005,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1324,Z2170,Z3331⟩,⟨⟨Z586,Z4153,Z586,Z586⟩,(R Z1531 u96 96),Z2394,Z3574⟩,⟨(R u48 (R u32 Z758 32) 48),Z1746,(R Z2724 u61 61),Z3775⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3935,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u6 Z1077 6),(R u7 Z1968 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u90 Z457 90),Z4029,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1375,Z2253,Z3384⟩,⟨(R Z632 u69 69),Z1571,(R Z2433 u112 112),Z3620⟩,⟨(R u50 Z852 50),Z1789,(R u50 Z2758 50),Z3825⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3957,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),Z2005,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,Z1445,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3433⟩,⟨(R u70 Z679 70),(R (R u32 Z1609 32) u64 64),(R u50 Z2551 50),Z3658⟩,⟨(R u84 Z931 84),Z1835,(R u56 Z2808 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,Z1886,Z2850⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3987,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1234 57),(R u105 Z2112 105),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z555,Z4122,Z555,Z555⟩,Z1490,(R Z2381 u112 112),Z3501⟩,⟨(R u71 Z727 71),(R u50 Z1696 50),Z2681,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3917,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),(R u70 Z1941 70),Z3052⟩,⟨⟨(R u65 Z399 65),Z4011,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1336,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3339⟩,⟨⟨(R Z601 u5 5),Z4159,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1537 32),Z2399,Z3589⟩,⟨(R u1 Z795 1),Z1754,Z2730,Z3782⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3939,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u7 Z1976 7),Z3158⟩,⟨⟨(R u90 Z466 90),Z4065,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u32 Z1394 32),Z2263,Z3390⟩,⟨(R u6 Z644 6),Z1576,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3633⟩,⟨(R u90 Z876 90),Z1798,(R u56 (R u50 Z2766 50) 56),Z3829⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3961,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1132,(R u48 Z2022 48),Z3231⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,(R Z1452 u61 61),Z2304,Z3439⟩,⟨(R u7 Z691 7),(R (R u32 Z1613 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3666⟩,⟨Z939,Z1846,(R u56 Z2812 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R Z1900 u69 69),(R Z2856 u120 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3993,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1307 90),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3319⟩,⟨⟨Z574,Z4129,Z574,Z574⟩,(R Z1506 u26 26),(R u48 Z2385 48),Z3519⟩,⟨Z735,(R u50 Z1705 50),(R (R Z2694 u114 114) u120 120),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1060 6),(R u70 Z1949 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4017,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1346 u59 59),(R u105 Z2198 105),Z3353⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,(R u32 Z1541 32),Z2422,Z3602⟩,⟨(R u1 Z806 1),Z1769,(R Z2750 u125 125),Z3789⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3943,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,(R u84 Z1409 84),(R Z2270 u112 112),Z3413⟩,⟨(R u70 Z664 70),(R Z1582 u96 96),(R u57 (R u50 Z2493 50) 57),Z3644⟩,⟨Z911,(R (R Z1820 u44 44) u52 52),Z2787,Z3835⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3969,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),(R (R Z2061 u112 112) u120 120),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,Z1457,Z2311,Z3446⟩,⟨(R u7 Z700 7),(R u1 Z1650 1),Z2607,Z3707⟩,⟨(R u84 Z981 84),Z1850,Z2817,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z1034,(R u6 Z1915 6),(R u56 Z2869 56)⟩,⟨⟨(R u1 Z370 1),Z3997,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u105 Z2147 105),Z3325⟩,⟨⟨Z579,Z4135,Z579,Z579⟩,Z1516,(R u48 Z2389 48),Z3540⟩,⟨(R u48 Z746 48),Z1730,Z2712,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1071 6),Z1958,Z3096⟩,⟨⟨Z434,Z4022,Z434,Z434⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2211 105),Z3376⟩,⟨Z622,Z1549,(R Z2429 u112 112),Z3616⟩,⟨(R u65 Z824 65),Z1778,(R u56 (R u50 Z2754 50) 56),Z3805⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),(R u71 Z2000 71),Z3199⟩,⟨⟨Z486,Z4076,Z486,Z486⟩,(R u90 (R u84 Z1416 84) 90),Z2276,Z3425⟩,⟨(R u70 Z673 70),(R u32 Z1589 32),(R u57 Z2502 57),Z3652⟩,⟨(R Z921 u20 20),(R (R Z1825 u44 44) u52 52),(R (R Z2802 u114 114) u120 120),Z3841⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3975,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u121 (R u105 Z2096 105) 121),Z3247⟩,⟨⟨Z527,Z4111,Z527,Z527⟩,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),Z3467⟩,⟨(R u7 Z706 7),(R Z1661 u41 41),(R Z2617 u52 52),Z3713⟩,⟨(R u84 Z992 84),Z1866,Z2824,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
