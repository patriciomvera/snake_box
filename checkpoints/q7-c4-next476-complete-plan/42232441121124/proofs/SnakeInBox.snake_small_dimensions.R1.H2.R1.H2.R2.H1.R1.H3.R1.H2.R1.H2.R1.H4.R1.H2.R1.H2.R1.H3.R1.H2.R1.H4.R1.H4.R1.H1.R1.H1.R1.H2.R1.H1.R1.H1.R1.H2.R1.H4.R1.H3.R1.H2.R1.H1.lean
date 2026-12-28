import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2466443 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 13422862408) (lf 548869) (lf 548869)) (lf 127005875314855) (lf 111063963566275) (lf 6376104017)) (node (node (lf 1695889) (lf 14362484822) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 128107668971721) (lf 7584194667)) (node (node (lf 100615582834835) (lf 136351925076026) (lf 100615582834835) (lf 100615582834835)) (lf 12685058213) (lf 7583965263) (lf 2039989)) (node (lf 6375612447) (lf 104466155389082) (lf 1117012018962432152) (lf 3195163))) (node (node (node (lf 73733) (lf 17046741118) (lf 73733) (lf 73733)) (lf 252224121671548936) (lf 954873085387358340) (lf 7315431461)) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 120410416439491) (lf 131957302050988)) (node (node (lf 101715094462613) (lf 139652204838996) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 6107586627) (lf 753724)) (node (lf 10805772432) (lf 4094074909) (lf 122060556427418) (lf 3211569))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 127007083520195) (lf 15503769766)) (node (node (lf 46731190509587) (lf 128654135607336) (lf 46731190509587) (lf 46731190509587)) (lf 7583703087) (lf 14027432139) (lf 69826438291535)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 14832804037) (lf 17249009904)) (node (lf 3020202019) (lf 69823216705591) (lf 6241820749) (lf 3178833))) (node (node (node (lf 1679505) (lf 17046757502) (lf 1679505) (lf 1679505)) (lf 129205167022243) (lf 44535120437257) (lf 61030211084363)) (node (node (lf 6641530511650192507012) (lf 109963377180726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 5302214727) (lf 132507057856721)) (node (lf 6241624093) (lf 1531963) (lf 122060287959238) (lf 3326221)) (node (lf 30239321546787) (lf 4094107681) (lf 8523604047) (lf 1106053)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362386518) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 5167947843) (lf 6308986912)) (node (node (lf 113261375783046) (lf 15436226662) (lf 113261375783046) (lf 113261375783046)) (lf 11879686309) (lf 8560226109437932765320) (lf 7315742797)) (node (node (lf 819738705199775878) (lf 119860189937736) (lf 819738705199775878) (lf 819738705199775878)) (lf 279253966913945638) (lf 101553901283135817486237712) (lf 17249018089)) (node (lf 4228112407) (lf 499771) (lf 51133398278219) (lf 3227941))) (node (node (node (lf 1122437) (lf 1187975) (lf 1122437) (lf 1122437)) (lf 97318121824393) (lf 47833655337027) (lf 7248314404)) (node (node (lf 3422740499) (lf 128653061865496) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 981897982156300482) (lf 69826572574827)) (node (node (lf 119309428007063) (lf 131955757547606) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136309) (lf 51132995625029) (lf 69826438225983)) (node (lf 3422855203) (lf 103916332548252) (lf 1810525) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 14362402902) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831861283) (lf 118211393151171) (lf 136904835915977)) (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (lf 91882494582086001678942224) (lf 14027432133) (lf 110621361578709332567638062)) (node (node (lf 102265051635858) (lf 139654083887216) (lf 102265051635858) (lf 102265051635858)) (lf 101717107974313) (lf 1761367) (lf 3219847)) (node (lf 3557105701) (lf 69823216672799) (lf 121510666338508) (lf 3318163))) (node (node (node (lf 1417373) (lf 11275477032) (lf 1417373) (lf 1417373)) (lf 1053944579064422562) (lf 43985364615176) (lf 495455339820105770)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 7449731143) (lf 141303419314385)) (node (lf 12684861595) (lf 279256166205636650) (lf 122060220711062) (lf 3260687)) (node (lf 56628540153895) (lf 34088887386144) (lf 52232909938719) (lf 1187973)))) (node (node (node (node (lf 1204359) (lf 15436128358) (lf 1204359) (lf 1204359)) (lf 8486322024707362447494) (lf 5704851525) (lf 843875)) (node (node (lf 401425) (lf 16107315312) (lf 401425) (lf 401425)) (lf 15906218149) (lf 1663051) (lf 7584194605)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 105015777091751) (lf 1080978823360118928) (lf 16712016057)) (node (lf 2214846489) (lf 4094124077) (lf 423388948615217178) (lf 3211559))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 101716168319113) (lf 56630687899719) (lf 60480052543526)) (node (node (lf 3025491222364862709779) (lf 98967321215016) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 6241755211) (lf 62129856897071)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136297) (lf 50583239802948) (lf 69826371108926)) (node (lf 3615787041520735256611) (lf 4228341815) (lf 51133398294557) (lf 3162439))) (node (node (node (lf 7379454313395251101828) (lf 15436144742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 7896134315035445444742) (lf 136905372803241)) (node (node (lf 83418980840616371454885892) (lf 117659824472116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833321) (lf 15906480325) (lf 62129856946257)) (node (lf 1946378261) (lf 136901614297257) (lf 423386199232135190) (lf 3211529)) (node (lf 99517145063587) (lf 140200551866543) (lf 1826911) (lf 3285391))) (node (node (node (lf 253969) (lf 12215001142) (lf 253969) (lf 253969)) (lf 4094009387) (lf 114912455614601) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 139650191573046) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 14027448519) (lf 1085497268139327664)) (node (lf 14832378013) (lf 105016045559979) (lf 136903762043081) (lf 3195157)) (node (lf 88858040197222780681601030) (lf 4765294659) (lf 69825364418591) (lf 11275378728)))) (node (node (node (node (lf 1597587) (lf 16107217008) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 117111478853827) (lf 7181492323)) (node (node (lf 1450129) (lf 17046839422) (lf 1450129) (lf 1450129)) (lf 3288719403) (lf 120410416455883) (lf 892973)) (node (node (lf 252219172996694036) (lf 126458065109076) (lf 252219172996694036) (lf 252219172996694036)) (lf 104465954168982) (lf 5704933395) (lf 1153058409375531192)) (node (lf 2214830105) (lf 499765) (lf 122610379350171) (lf 3195179))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 128105521225897) (lf 98530627489893313900199942) (lf 15571148998)) (node (node (lf 84672462880915) (lf 116559507521576) (lf 84672462880915) (lf 84672462880915)) (lf 855780697969082534) (lf 7315529805) (lf 61030076833871)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 8120639541) (lf 14832836821) (lf 17114579134)) (node (lf 93469629776035) (lf 4228309023) (lf 761941) (lf 3342663))) (node (node (node (lf 368669) (lf 16107233392) (lf 368669) (lf 368669)) (lf 129205167038635) (lf 8486466157489704943750) (lf 1117024664621465768)) (node (node (lf 117108525670547) (lf 131953475846196) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 5436465227) (lf 62129789829168)) (node (lf 4093911069) (lf 1116994424628740264) (lf 122610110881991) (lf 3195149)) (node (lf 810740302977712260) (lf 139650796011694) (lf 6376087583) (lf 3187075))) (node (node (node (lf 385055) (lf 13422960712) (lf 385055) (lf 385055)) (lf 7315267629) (lf 128107132035269) (lf 129758144315562)) (node (node (lf 47832447049751) (lf 119859250413626) (lf 47832447049751) (lf 47832447049751)) (lf 252230719546621972) (lf 14966972615) (lf 811059)) (node (lf 8117414157133615939732) (lf 104466222637226) (lf 136903762026649) (lf 3211543)) (node (lf 100616656707747) (lf 3615931174303144902723) (lf 140202699579599) (lf 12214902838))))) (node (node (node (node (node (lf 286739) (lf 14227767301) (lf 286739) (lf 286739)) (lf 100617059360931) (lf 1613893) (lf 6376103969)) (node (node (lf 1433735) (lf 14630469649) (lf 1433735) (lf 1433735)) (lf 11611234469) (lf 119311039013001) (lf 893035)) (node (node (lf 118207768879251) (lf 139650460008506) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163456660) (lf 5436448841) (lf 1745077)) (node (lf 2080595991) (lf 1548349) (lf 1117012018828214424) (lf 3277083))) (node (node (node (lf 172037) (lf 139271) (lf 172037) (lf 172037)) (lf 252227970163589128) (lf 954875284410613892) (lf 7248560196)) (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 129206509461699) (lf 130307833036972)) (node (node (lf 119307280507029) (lf 119861129461846) (lf 119307280507029) (lf 119307280507029)) (lf 3825655861) (lf 6107586579) (lf 7248511036)) (node (lf 1335331) (lf 103916399665325) (lf 999920078253801626) (lf 3309873))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 118211393167559) (lf 136905372803303)) (node (node (lf 46732801122323) (lf 131952670539816) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 13758980293) (lf 69826438291503)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 121510330671253) (lf 3162371)) (node (lf 3557072931) (lf 69823216705583) (lf 6241820701) (lf 3211601))) (node (node (node (lf 1286277) (lf 10200743953) (lf 1286277) (lf 1286277)) (lf 837765199746654370) (lf 43985364631620) (lf 61030211084331)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 6375989323) (lf 141303419347153)) (node (lf 3394471143134332141588) (lf 34638710399027) (lf 122060287959190) (lf 3162383)) (node (lf 56627600613411) (lf 4094042145) (lf 8523603999) (lf 139269)))) (node (node (node (node (lf 1204357) (lf 14630469637) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 5704818755) (lf 51683221176352)) (node (node (lf 1187857) (lf 15704342545) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 8560262138234951729288) (lf 7315742765)) (node (node (lf 963853893275631750) (lf 126457259802696) (lf 963853893275631750) (lf 963853893275631750)) (lf 279253966913945622) (lf 132505178595529) (lf 17249018073)) (node (lf 6375596055) (lf 33539064504365) (lf 51133398278171) (lf 3309861))) (node (node (node (lf 1220741) (lf 10200743943) (lf 1220741) (lf 1220741)) (lf 128105521160359) (lf 56629748359235) (lf 1892455)) (node (node (lf 5570224147) (lf 131951596797976) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 1053955576194228418) (lf 62129856929871)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655849) (lf 51132995624981) (lf 8523726942)) (node (lf 2886000675) (lf 103916332482716) (lf 6241869909) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 14630469639) (lf 110512261243017) (lf 110512261243017)) (lf 10994520702001000833058) (lf 127007486173379) (lf 136904835915945)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 14832771277) (lf 110621361578709332299202606)) (node (node (lf 119857237680274) (lf 139654620758136) (lf 119857237680274) (lf 119857237680274)) (lf 101717107974297) (lf 47834326425623) (lf 3227907)) (node (lf 3557138469) (lf 96114251522628260181950494) (lf 121510666338460) (lf 3162479))) (node (node (node (lf 1679517) (lf 12080021521) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 114912455614661) (lf 495455339819909162)) (node (node (lf 30238247673875) (lf 128655075131446) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 7449862223) (lf 141303419314353)) (node (lf 14832345243) (lf 279256166205636634) (lf 119311441764553) (lf 3293455)) (node (lf 56628003266595) (lf 34088618950688) (lf 69825364451407) (lf 10200743941)))) (node (node (node (node (lf 1335431) (lf 15704342533) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 5704884293) (lf 876643)) (node (node (lf 663569) (lf 16643981329) (lf 663569) (lf 663569)) (lf 15906349229) (lf 12175256455500821782594) (lf 7584194637)) (node (node (lf 13745439023113) (lf 139651399532616) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091735) (lf 5839167571) (lf 16711884985)) (node (lf 2214846489) (lf 4094124061) (lf 414381199000682522) (lf 3227943))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (lf 128105521160357) (lf 47834057990211) (lf 56631426072614)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 7315497035) (lf 69826572574799)) (node (node (lf 7969822190145161576584) (lf 131956025983066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 50583239802900) (lf 141304358756543)) (node (lf 11208532131) (lf 4228341791) (lf 6241869901) (lf 3211591))) (node (node (node (lf 237585) (lf 15704342535) (lf 237585) (lf 237585)) (lf 129204361732267) (lf 8486430125394151096454) (lf 132506789159081)) (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 15906611405) (lf 62129856946225)) (node (lf 4093878299) (lf 136901614297241) (lf 51682885648406) (lf 3227913)) (node (lf 99517413499043) (lf 140200551833775) (lf 6376087639) (lf 3309935))) (node (node (node (lf 385041) (lf 12482723857) (lf 385041) (lf 385041)) (lf 7315234859) (lf 128107668906183) (lf 15839617226)) (node (node (lf 47832447000599) (lf 109963645616186) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 14966989007) (lf 1153054011597390000)) (node (lf 12684861589) (lf 105016045559963) (lf 119311441666201) (lf 3227925)) (node (lf 88859811084653856798556166) (lf 5033730115) (lf 122610245099727) (lf 12080021509)))) (node (node (node (node (lf 1597603) (lf 16643981317) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 117111747289283) (lf 6913024035)) (node (node (lf 1712273) (lf 92369177608216) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 252215324504653832) (lf 128657088397396) (lf 252215324504653832) (lf 252215324504653832)) (lf 101167352037526) (lf 6107619411) (lf 7315628093)) (node (lf 270365) (lf 499757) (lf 121510733373595) (lf 3260715))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 98531217785703672605851654) (lf 15571148966)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 6241755205) (lf 61030076833839)) (node (node (lf 10404224882845128286226) (lf 131956831289446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 121510599237781) (lf 141304358969585)) (node (lf 1351717) (lf 8523341879) (lf 6241820701) (lf 3162443))) (node (node (node (lf 9887797121271134814212) (lf 16643981319) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082649251) (lf 1646665) (lf 1117020816129196200)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 5436465223) (lf 62129789599792)) (node (lf 6241394717) (lf 1116994424628740248) (lf 122610110881943) (lf 3244301)) (node (lf 810742502000967812) (lf 4228358177) (lf 6376054863) (lf 3219847))) (node (node (node (lf 647199) (lf 14227767313) (lf 647199) (lf 647199)) (lf 4094009381) (lf 114912455598217) (lf 15772237994)) (node (node (lf 84022336846697872777953286) (lf 126456320278586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270245118056103956) (lf 999913480378728646) (lf 679987)) (node (lf 2214846491) (lf 104466222637210) (lf 136903761928345) (lf 3227927)) (node (lf 127004935774371) (lf 13356277955) (lf 122610177982670) (lf 12482723845))))) (node (node (node (node (node (lf 548883) (lf 14228168788) (lf 548883) (lf 548883)) (lf 127005338427555) (lf 4899512387) (lf 6241787937)) (node (node (lf 1695879) (lf 14630920282) (lf 1695879) (lf 1695879)) (lf 12684992683) (lf 8560262142083443769540) (lf 7315742797)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 7583965261) (lf 16644735156)) (node (lf 4228112411) (lf 4094124085) (lf 1794139) (lf 3178789))) (node (node (node (lf 303109) (lf 1187847) (lf 303109) (lf 303109)) (lf 252227970163572744) (lf 954875284611965060) (lf 7248560164)) (node (node (lf 5570207763) (lf 119856968712216) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 129207314800843) (lf 131957301805228)) (node (node (lf 101715631349911) (lf 126458199326806) (lf 101715631349911) (lf 101715631349911)) (lf 31339772813353) (lf 102157552558725185994768402) (lf 7248511036)) (node (lf 2617548835) (lf 103916399665309) (lf 120960977551514) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 14228185172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 29139004497941) (lf 136350717116456) (lf 29139004497941) (lf 29139004497941)) (lf 7583703085) (lf 14832738507) (lf 110621361578709332567834670)) (node (node (lf 120409073885339) (lf 139653681234026) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 14295802005) (lf 3187075)) (node (lf 29140078370853) (lf 69823216705567) (lf 121510733455565) (lf 3342673))) (node (node (node (lf 1417349) (lf 10201735192) (lf 1417349) (lf 1417349)) (lf 1053937981860438178) (lf 40136872591368) (lf 59930565173291)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 7449731147) (lf 141303419347121)) (node (lf 10805813403) (lf 33539064487963) (lf 118761685827734) (lf 3211535)) (node (lf 30239724216359) (lf 34088887451696) (lf 52232909938767) (lf 1187845)))) (node (node (node (node (lf 1335429) (lf 14630821978) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 46734412161093) (lf 6308888608)) (node (node (lf 139273) (lf 15704662122) (lf 139273) (lf 139273)) (lf 15906250925) (lf 8560262142083443769480) (lf 925805)) (node (node (lf 963870386017198214) (lf 128656283091016) (lf 963870386017198214) (lf 963870386017198214)) (lf 252231819058266134) (lf 132505178579145) (lf 17249018041)) (node (lf 6375858207) (lf 33539064504349) (lf 423388948615282762) (lf 3326245))) (node (node (node (lf 1351813) (lf 10201653272) (lf 1351813) (lf 1351813)) (lf 128104447402121) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 1679437) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 139652339056726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655833) (lf 46734814781461) (lf 8523726910)) (node (lf 3422871587) (lf 103915929829532) (lf 761947) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 14630838362) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736874783114616866) (lf 127008023044291) (lf 128108608430249)) (node (node (lf 83417800140907063963435012) (lf 109963242962996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849709) (lf 15906513101) (lf 110621361574202983892762670)) (node (lf 1286173) (lf 136901614297269) (lf 52232641372183) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 105015911309487) (lf 121510666272924) (lf 3211631))) (node (node (node (lf 1679533) (lf 12080783412) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 128106595147973) (lf 486447590205374506)) (node (node (lf 47830433718291) (lf 131953610063926) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 4058707078566841499718) (lf 1153054011597586640)) (node (lf 10805813397) (lf 279256166205571098) (lf 136903762043093) (lf 3326223)) (node (lf 56628540137507) (lf 32989107322912) (lf 69825364451359) (lf 10201636888)))) (node (node (node (node (lf 1597575) (lf 15704563818) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 97926090784102505085681668) (lf 811075)) (node (node (lf 1187977) (lf 16644186232) (lf 1187977) (lf 1187977)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 7584194605)) (node (node (lf 31337759301653) (lf 117661971955796) (lf 31337759301653) (lf 31337759301653)) (lf 105015642742935) (lf 6107603027) (lf 141303956185305)) (node (lf 270367) (lf 4094074925) (lf 423388398255423514) (lf 3309863))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 128104447385737) (lf 56630687883331) (lf 60480052314150)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 5436448837) (lf 69826572574767)) (node (node (lf 7969822190145161560200) (lf 136354072559706) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639465) (lf 46734747664404) (lf 17181958366)) (node (lf 11476967587) (lf 8523341883) (lf 6241869853) (lf 3227975))) (node (node (node (lf 368657) (lf 15704580202) (lf 368657) (lf 368657)) (lf 102815948431523) (lf 8486466154191170060422) (lf 136904835670185)) (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328720) (lf 8707854109071898132676) (lf 62129856716849)) (node (lf 6241361947) (lf 101716973658265) (lf 47834259308566) (lf 3260681)) (node (lf 99517413531813) (lf 105015844192430) (lf 6376087631) (lf 3342703))) (node (node (node (lf 647185) (lf 12483436602) (lf 647185) (lf 647185)) (lf 3288703013) (lf 119310502125705) (lf 15839617194)) (node (node (lf 47830836371475) (lf 116560715481146) (lf 47830836371475) (lf 47830836371475)) (lf 270246767524986916) (lf 13893198023) (lf 1153054011328954544)) (node (lf 14832345237) (lf 103916399583387) (lf 136903762043033) (lf 3277077)) (node (lf 88859811120685952419553286) (lf 5570601027) (lf 140202699612375) (lf 12080685108)))) (node (node (node (node (lf 873787397950718084) (lf 16644087928) (lf 873787397950718084) (lf 873787397950718084)) (lf 252227970163589156) (lf 117111747322053) (lf 7315677253)) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 120410282221763) (lf 132507057873069)) (node (node (lf 252219172996694024) (lf 131955623329876) (lf 252219172996694024) (lf 252219172996694024)) (lf 855785096552431766) (lf 5839151171) (lf 884828)) (node (lf 270361) (lf 499741) (lf 122610245001371) (lf 3309867))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 98531217821735768159698950) (lf 127558852591782)) (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 7315497029) (lf 69826438324303)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 14564368581) (lf 17249059064)) (node (lf 29139809902627) (lf 8523341871) (lf 761933) (lf 3195211))) (node (node (node (lf 1286289) (lf 16644104312) (lf 1286289) (lf 1286289)) (lf 129204361715875) (lf 44535120453701) (lf 1117024664621220008)) (node (node (lf 117108525703317) (lf 139650057355316) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 6376005711) (lf 62129655382064)) (node (lf 4093878293) (lf 1116994424628641944) (lf 119311441649815) (lf 3260685)) (node (lf 810742502202318980) (lf 4228325409) (lf 8523604055) (lf 1105925))) (node (node (node (lf 9961593105864873607174) (lf 14228267092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 128107668906181) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 128655343566906) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 270246767524872212) (lf 1712209) (lf 6577340466)) (node (lf 2214846487) (lf 855787295844155546) (lf 1117012018962530504) (lf 3277079)) (node (lf 100617059377319) (lf 13624713411) (lf 139652943790286) (lf 12483338298))))) (node (node (node (node (node (lf 548899) (lf 14362001413) (lf 548899) (lf 548899)) (lf 127005875298467) (lf 46734412128323) (lf 6308986960)) (node (node (lf 1695919) (lf 15435874321) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 7969930299079227113608) (lf 7315742765)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680279) (lf 7583965257) (lf 2039929)) (node (lf 6375596059) (lf 4094124077) (lf 52233044189259) (lf 3195173))) (node (node (node (lf 565253) (lf 1105937) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 1630279) (lf 6577225764)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 129207314768067) (lf 62129856929895)) (node (node (lf 119307817394327) (lf 128657222615126) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813337) (lf 1744981) (lf 2089087)) (node (lf 2885984291) (lf 103916332548268) (lf 122060489179290) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 14362001415) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 127008023060679) (lf 132506789404841)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 7583703081) (lf 15906480331) (lf 110620845065368920025317422)) (node (node (lf 120409073868947) (lf 136355548954736) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 990910679573102740) (lf 3195139)) (node (lf 3020234789) (lf 69823216672815) (lf 121510733455517) (lf 3227987))) (node (node (node (lf 1679493) (lf 11274616849) (lf 1679493) (lf 1679493)) (lf 1053944578930204834) (lf 43985364631560) (lf 495455339820105802)) (node (node (lf 7822230220957885309060) (lf 119858981978166) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 6375989319) (lf 132507057660081)) (node (lf 10537361557) (lf 2287666513556575436826) (lf 999917878962077846) (lf 3244303)) (node (lf 56628003282983) (lf 34088887451680) (lf 69825364451415) (lf 1089553)))) (node (node (node (node (lf 1597573) (lf 15435874309) (lf 1597573) (lf 1597573)) (lf 8486322021408760414342) (lf 5167980613) (lf 6174670880)) (node (node (lf 270353) (lf 16107044881) (lf 270353) (lf 270353)) (lf 12684992677) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 963870385950048390) (lf 131954818023496) (lf 963870385950048390) (lf 963870385950048390)) (lf 279253966913847318) (lf 941365585509941392) (lf 16712016089)) (node (lf 1318945) (lf 4094124085) (lf 423388948615282714) (lf 3162407))) (node (node (node (lf 1613957) (lf 11274616839) (lf 1613957) (lf 1613957)) (lf 128104984289445) (lf 56630151028807) (lf 60480052543558)) (node (node (lf 5570256915) (lf 139648178307096) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 5167996997) (lf 62129856897103)) (node (node (lf 7969822190145161576596) (lf 126458467762266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639543) (lf 51132995510293) (lf 8523595838)) (node (lf 6644129827) (lf 1564735) (lf 6241869909) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 15435874311) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736881380318609451) (lf 127008023109831) (lf 136905372803273)) (node (node (lf 83418980732527781374738436) (lf 116560312827956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849705) (lf 14832738501) (lf 1974385)) (node (lf 2214830107) (lf 101717107875993) (lf 51682885648454) (lf 3178761)) (node (lf 95119098552483) (lf 140200551866551) (lf 121510263619740) (lf 3244399))) (node (node (node (lf 918828892453732484) (lf 12214255633) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 119311039013063) (lf 495454789460115498)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 14027448523) (lf 1153054011597586608)) (node (lf 12684894365) (lf 270248416591036442) (lf 119311441764505) (lf 3178773)) (node (lf 56628540203047) (lf 1597507) (lf 69825364418639) (lf 11274616837)))) (node (node (node (node (lf 1335443) (lf 16107044869) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 112713432342723) (lf 811043)) (node (node (lf 1319057) (lf 17046683665) (lf 1319057) (lf 1319057)) (lf 1433647) (lf 12175328519692063703115) (lf 893005)) (node (node (lf 18143619768329) (lf 119860995244116) (lf 18143619768329) (lf 18143619768329)) (lf 104465954168998) (lf 5704933443) (lf 141303956185273)) (node (lf 2214830105) (lf 4094074909) (lf 122610379350219) (lf 3162411))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 101716705222793) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 6241787981) (lf 69826438324327)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 50583239688212) (lf 17181958334)) (node (lf 11476983971) (lf 4228309039) (lf 6241820749) (lf 3260743))) (node (node (node (lf 630801) (lf 16107044871) (lf 630801) (lf 630801)) (lf 129204227498147) (lf 8486466157489772093574) (lf 1117024664621465800)) (node (node (lf 99516339626131) (lf 128654940913716) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026295952) (lf 1695823) (lf 62129789829200)) (node (lf 2214830101) (lf 136901614182553) (lf 51682885550102) (lf 3178765)) (node (lf 774711505958748292) (lf 139650796044462) (lf 8523604059) (lf 3252619))) (node (node (node (lf 385031) (lf 13422362641) (lf 385031) (lf 385031)) (lf 4094042157) (lf 128106595147913) (lf 129758144315562)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 270246767524986900) (lf 14966972619) (lf 811091)) (node (lf 14832607389) (lf 105015911211163) (lf 119311307448473) (lf 3162391)) (node (lf 96218610196643) (lf 5570617411) (lf 140202699612367) (lf 12214255621)))) (node (node (node (node (lf 1089541) (lf 17046683653) (lf 1089541) (lf 1089541)) (lf 216195324652584968) (lf 918844288368394372) (lf 7315677221)) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 129207314784459) (lf 131957302051020)) (node (node (lf 252219172996677640) (lf 136353669906516) (lf 252219172996677640) (lf 252219172996677640)) (lf 104465886920854) (lf 5839151123) (lf 884796)) (node (lf 10805805200) (lf 4094074925) (lf 122060556427466) (lf 3178801))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 118210990497987) (lf 127558852591782)) (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 7315628109) (lf 69826438324271)) (node (node (lf 10404369013426501156891) (lf 139653412798566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119897) (lf 14564368533) (lf 17249059056)) (node (lf 2751766563) (lf 8523341855) (lf 761885) (lf 3342667))) (node (node (node (lf 1417361) (lf 17046683655) (lf 1417361) (lf 1417361)) (lf 129205167055019) (lf 44535120453641) (lf 1925227)) (node (node (lf 117110136316053) (lf 102266795671606) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 7449747535) (lf 141303419347177)) (node (lf 6241361941) (lf 1116994424494424216) (lf 122609976533143) (lf 3293453)) (node (lf 1368103) (lf 4228259873) (lf 6376054815) (lf 1089543))) (node (node (node (lf 1433745) (lf 14362001425) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 128106595131529) (lf 7584194667)) (node (node (lf 84023517546408279781031942) (lf 131953878499386) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12685090997) (lf 5436465225) (lf 2040021)) (node (lf 4228128799) (lf 103366643761306) (lf 1117012018962530456) (lf 3162395)) (node (lf 127005338443943) (lf 13624729795) (lf 139652943757518) (lf 13422362629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253619783391191 0x19ca4a7c3431165 0x1d9403e495187fa 0x1d1c3ed876492a7) (w 0x7bc4aac00900fa 0x1284200495783da 0x256e223856092b3 0x1a344aec3990e3d)) (q (w 0x25862fb859e92bf 0x1f643e04963894a 0x6ec31249658ec6 0x1f643ab49678cfa) (w 0x2402d874312d3 0x25b6253867892d7 0x30c3a1c7430011 0x1a9c318496f8e8a))) (q (q (w 0x16c3a4875892e3 0x6e23b2c76512e7 0xadc0dc49758376 0xa4c263806e92ef) (w 0xc224bcc6750cf6 0x3cc185497b83d2 0x25fe0a385a092fb 0x260607c80f712ad)) (q (w 0x19ba4c1c4c70b49 0x1cec39a466f8c26 0x261e341895c930b 0x262630986830ccd) (w 0x224c5c2610cf5 0x1d263a487470c2a 0x189a4c6c6110c49 0xe3c17a498f8822)))) (q (q (q (w 0x1f443cd499185b6 0x192431e479b8f06 0xd3418d4993888e 0x265e2b58564932b) (w 0x146c2f284370a9d 0x1ed63eb87b48bcb 0x10dc2a784eb0c5d 0x266e22389969333)) (q (w 0x2676012802305f1 0x189a3c9c7d70f25 0x9c012899f8c22 0x268e217862e9343) (w 0x15a24d2c5ad0e41 0x1ab439649a78bea 0x26ae1a4831a9353 0x16824d6c5d70e5d))) (q (q (w 0x174439749af8bea 0x26ce2dc85369363 0x17cc4dac4a50b4d 0x26e61c48720936f) (w 0x9c01185130a69 0x153c274872a9377 0x26fe346898c937b 0x1cb23c0c7db0f01)) (q (w 0x1dfa4e0c72f09d6 0x137c395477f8fb2 0x27162f0860d1387 0x1fca4e3c4270c5d) (w 0x272e19b89c98e02 0x13e44e6c2b70111 0x158c2b2831b0632 0x8c010811e939f))))) (q (q (q (q (w 0x274e10089aa93a3 0x18e24e8c34513a1 0x6744e849d5888e 0x275e2fc873493a3) (w 0xdea4ecc5dd0e5d 0x80431d49db879e 0x1844356863093bb 0x2786308863293bf)) (q (w 0x1ab44f1c6110c5d 0x279e4d0880e93cb 0x1caa4f4c5e10e61 0x51c1c049eb8d82) (w 0x27be0ce811e93db 0x27ba4f8c68d0e39 0x11a24f7c0230042 0x272c4f749f38c0a))) (q (q (w 0x27be0a385a69397 0x27d628d85d30b1d 0xdaa4fbc5070c19 0xebc4ec49f9871e) (w 0xfac36a860c93f7 0x1d343b649fd8e62 0x8c4d9474d80fa 0x13744e1476d804e)) (q (w 0x272c4e8881a9367 0x272e10089e69387 0xe244e8c68d0e3d 0x2806218862e93ff) (w 0x272c4d54a038c32 0x28161dd872e9397 0xbf2503c3991349 0x1fcc1cc80250046)))) (q (q (q (w 0x282e40d87011413 0x206a506c5dd1409 0x15d44e749c99392 0x1fac07487e50fba) (w 0x26ec40149cf9386 0x273c40386ff141f 0x272419083230fee 0xc6a4e4ca0b1036)) (q (w 0x26ec40349cf83be 0x28461dd872c9417 0x284e381876d1005 0x204a50ac29f07d5) (w 0x174c3044a178d06 0x286e0ef86409433 0x1fca504ca131411 0xd0c3f74a138672))) (q (q (w 0xcbc4e587f6943b 0x1fde4e48a0901d2 0x284a4e5c1f90635 0x28744e48a090fee) (w 0x28123fbc9c91412 0x80418d49c98ba2 0x284e322863a9413 0x159250ec4470ac9)) (q (w 0x1bdc4c74a1f8ade 0x288e22286389443 0x28962b1846f0ad1 0x18e2513c4cf0845) (w 0x113c31c4a29889a 0x28b6102863a9457 0xe9a517c2010485 0x108a1d3c3a900d2)))))) (q (q (q (q (q (w 0x1eea1d4c3fd0986 0x1f243e947bb8fb2 0x28c603e86c70ed6 0x1c72519c4110c45) (w 0x32417b4a358d02 0x28e61cc8720946f 0x153a51dc6830e39 0x1d143a14a3d8862)) (q (w 0x19341a388688e87 0x28fe2dc871c8e8b 0x290e4468a418d06 0x144c522c0c90a65) (w 0x29265198878948f 0x292e121820110e1 0x21f4381898710d9 0x16a521c88d1486))) (q (q (w 0x193431c47578eae 0x14542d58530949b 0x144c2ee854e949f 0x294e33f8a3294a3) (w 0x2956064819d0231 0x47252bc3391321 0x3a42b44a59833a 0x29761c283e694b7)) (q (w 0x1b5a52fc19d0c19 0x3cc1864a618a0e 0x9ec13a83ec94c7 0x16c4b4878e94cb) (w 0x299e13a83e492d3 0x66c3b2c76500f9 0x3140cc811894d3 0x1d1e3ed874694d7)))) (q (q (q (w 0xc7a536c0090f22 0x19fc3114a6f875e 0xeec1874a718c26 0x29d617086fc94e7) (w 0x22c05f80c712d5 0x1c7a53bc8250fca 0x86c08f4a798d06 0x1a14209862294f7)) (q (w 0x14644b546858c26 0x16e43914a7d8a2e 0x2a060f4863294ff 0x3cc541c3b10615) (w 0x2a1e3418722950b 0x188a544c51d0e85 0x1adc3184a8b881e 0x2a3e2188632951b))) (q (q (w 0x26404a83510489 0x2a4e28386dc9523 0x1caa54ac2c710f2 0x1adc3174a978bba) (w 0x2a6e0ce83e69533 0xed44d64a9d876a 0x2a8625585a6953f 0x1892551c4ab0b3d)) (q (w 0x81c31e4aa58c26 0x2aa61038640954f 0x292a555c5130df9 0x26404a83210666) (w 0x2ab60c9860c9497 0xc6a557c5130a65 0x174439a4ab186a2 0x2ad61d7872e9567))))) (q (q (q (q (w 0x28ba55bc6a90e55 0x2ae604c809506a2 0x14c255dc5d30c0d 0x16e42984abd8a26) (w 0x2b062088530957f 0x154a561c2c70db1 0x184c5294ac581e6 0x2b1e289855294a7)) (q (w 0xbe2564c19d0c11 0x1c044364acb8392 0x2b3e1638222959b 0xbf2568c1c9133d) (w 0xe0c3904ad38392 0x2b5e099886495ab 0x25c04a8321068a 0x2b6e2898a3c95b3))) (q (q (w 0x2b7630881ed0c61 0x2b7e030805d0b9d 0x2232570c1050265 0xbd2571c6a90ce6) (w 0x141c3034ae58392 0x2ba60f4863095cf 0x1232575c0c905f1 0x25422386490ae2)) (q (w 0x19f43114aed8136 0x1bd2578c6f315df 0xdec43a4af38c86 0x2bde0e4898c95eb) (w 0x2be61ac80df06b9 0x287a57dc3db0c11 0x17d42e64afd820a 0xbd257fc05d00c2)))) (q (q (q (w 0x18643174b0185b2 0xd4c0994b038d4e 0x2c1604b8095020a 0x1caa56fc6ff15bd) (w 0xe3c3904b078d5a 0x2c2e2d489f09613 0x19f4586c73d0de5 0x26c04c871d161f)) (q (w 0x224457f8adf0b52 0xe2457a4aff9616 0x17fa57ac7210706 0x2c4e57f8b118102) (w 0x2c5632286111111 0x1bcc58bc67d0e39 0x2c662d4809b0132 0x1ccc2fd859915e9))) (q (q (w 0x2bfc2d480811632 0x2c2c4484af59626 0x3a42a94af595ea 0x2c2e074855695ff) (w 0xc2a589c68d0c45 0x121c43c4b1981d2 0x640a38aa09637 0xd1c5258868963b)) (q (w 0x2c7e35b872a9497 0x183a590c5d71591 0x2c962838b23833a 0x1f2593c4310aa9) (w 0x260418447678ece 0x19fc5524b298616 0x278e21889e29657 0x18ea596c3b50e59))))))) (q (q (q (q (q (q (w 0x19f43784b2f83f6 0x158a598c09b0132 0x106422c4b339632 0x20a4040848d091e) (w 0x1cb259ac09b012a 0x10442314b37875e 0x28ca59dc5071673 0x2cfe3088b3d8d1a)) (q (w 0x1b5a5a0c3bb10e1 0x4144384b438d1a 0x2dc5504b4590ca 0xca41854aa18032) (w 0x5643044b4785b2 0x26433e86f29693 0x1c0c2e74b4b8136 0x1842d48a3910da))) (q (q (w 0x15ac4ad4b4d80ba 0x2d3e2898ac092b7 0x2c6a5a8c6111625 0x26c04a84270862) (w 0x2d4e2d489b89637 0xc7a5aac2c70db9 0xb6c17a4b57879e 0x2d6e1d7873896b3)) (q (w 0x3ec3b487d10ef9 0x1f643e54b5d80fa 0x2d7e3a087348f97 0x12aa5b0c5d30a9d) (w 0x1f643b14b6387fa 0x184430989388ec7 0x2d9e42e808896cb 0x2da616d82d911bd)))) (q (q (q (w 0x1bd25b5c5151581 0xf4439b4b6d859e 0x273601f89cc96df 0x28ca5b8c3b10611) (w 0x13342874b738c22 0x2dde1c488fc96eb 0x1a9c5bcc6810dad 0x136c2a74b7b8a0e)) (q (w 0x123a5bec5db0c1a 0x1bc2118c2330462 0x1cba119c45109e2 0x1c825bfc3c90be2) (w 0x2e062df8b499692 0xc5a5c1c4310aad 0x185420a4b858402 0x1ec25c3c6250c52))) (q (q (w 0x1d8c3cf47b18fb2 0x1b43504b8980fa 0x5a44bc469f8d3e 0x18c2350c38106f2) (w 0x146c48b49798c22 0x2e36346891c9717 0x1c7a5c7c4a30801 0x13f42434b918706)) (q (w 0x17d439c4b93884e 0x2e5e0dd82f4972b 0xde25ccc5d10e55 0x175c3954b9b84c2) (w 0x25964b2807c973b 0x1c625cfc5d7163d 0xc325d0c6550ae2 0x16b438e4ba38652))))) (q (q (q (q (w 0x12c2bd8132974b 0x2ea60db8378974f 0x4aa5d5c68d1721 0x6d40ed4bad8096) (w 0x2d40b380e4975f 0x19542bd87189763 0x1eae3ed87aa9767 0xde25dac6fb1589)) (q (w 0x97c1bc4bb78706 0xa7414d83089773 0x1eb63eb87ac9777 0x2ef602d84150eb6) (w 0x109c39585d10ad1 0x2f062d4859e977f 0x1c723a3c7470011 0xc9c1864bc38b7a))) (q (q (w 0x245a5e2c2d901e6 0x1a0438f4bc78b5a 0x2f2e37b86229793 0x1d7e02d87c90ebd) (w 0xbda5e6c15f05ed 0x1cba062c0c50742 0x2f461e48bcf8bc6 0x2f4e15582a90611)) (q (w 0x16fc5eac3a10e41 0x1a5c34c805a97af 0x2f6e30986c697b3 0x1d663ed875917b1) (w 0x1c823b1c76300f9 0x1a740374bd982be 0x146c48a4bdd8d36 0x2f8612882b897bf)))) (q (q (q (w 0x4d25f1c6710b49 0x129427d4be58096 0x2f062528bc097cf 0x167a5f4c4a50ce5) (w 0x1b41d64beb894a 0x2fbe0bb85cf17db 0x2fc60ce833707cd 0x1be417181cd0c49)) (q (w 0x7440ea826497e7 0xea601783a897eb 0x2ec25b1c4c316c5 0xb40ec4bb18056) (w 0x75e01681d683b3 0x10920edc02d03b5 0xbc20f4425805e 0x108e0178422883f))) (q (q (w 0x84a106c03f0419 0xfc1074213807e 0x67e04b819e841f 0xb520eec02d03b9) (w 0xac07342d58132 0x43e01e810e81cf 0x842105c03f0415 0xf40864211807e)) (q (w 0x42e01e810a821b 0x13a084c03d0211 0xec026404f8076 0x68604b81a0809b) (w 0xb4a16bc09905ad 0xac07242d38132 0x38e01580e281cb 0x1442070c02b01c1)))))) (q (q (q (q (q (w 0x26c28745118136 0x14601d80508a1f 0x114a210c02f0841 0x10422b44538082) (w 0x1156020845488af 0x1162228c04108a1 0xbc51344598082 0x2ae63258ab8944f)) (q (w 0x2dd2582c5751609 0xa0c5d74b758136 0x33601180cc975f 0x1422024c0210091) (w 0x8402245098126 0x860108046808b 0x10ea023c0270829 0xe421e44158072))) (q (q (w 0x10e601c84388877 0x7c20fac03703e9 0xdc0f941f1806e 0x3ee01a80fa83e7) (w 0x73207fc03501fd 0x8c06841cd804a 0x33e01180ce81a3 0x3f2164c0910591)) (q (w 0xd5c5d340fd806a 0x2e9e1ab8bb2887b 0x29aa501c6a71405 0x1041194a6b866e) (w 0x255e01b89568467 0x224c0c0351301 0x1d7402d40098e96 0x1d6e3ad805a8e97)))) (q (q (q (w 0x1f202dc76100b5 0x1dac03e475d8ed2 0x14963e3852480fb 0x1e3a3b0c7d90eed) (w 0x1f643cb47698fb2 0x1dc63ed87708ed7 0x1e623bbc7db0f0d 0x1f6c3de47878fb6)) (q (w 0x1d4e3eb87528f1f 0x1dea3b9c7d70ee5 0x1f5c3c4477b8fae 0x263eb80088f13) (w 0x1d52292c7d70a49 0x1f443db47558fa2 0x1d2e3e8874a8f2f 0x1f23aec7d10eb9))) (q (q (w 0x1e9c3c6407d8f92 0x16e3d3805a8f1b 0x7201ec03d0039 0x1f7400e4085810a) (w 0xc6018801c8f33 0x7201dc03b0039 0x10400e403f807e 0x20e041801c8083)) (q (w 0x723d3c8270039 0x213400e47b79052 0x1f1e41e801c8f7b 0x723e4c8310039) (w 0x20b400e47d190a2 0x1f6641a801c8faf 0x723edc8410039 0x218400e47dd90aa))))) (q (q (q (q (w 0x20a642e801c904f 0x72416c8390039 0x212400e4831908a 0x7642c801c906b) (w 0x222008c0110111 0x5404440138026 0x2263f08088802b 0x112024c0330091)) (q (w 0xcc01040458066 0x12604680488043 0x82022c08d0089 0xa40274021811a) (w 0x136014804c809f 0x2eba028c02900a1 0x7c3cc47e1805a 0xc63ef80308f33))) (q (q (w 0x1e9a01dc0290075 0x1fa43db47a78fce 0x2263f480888f6f 0x1f1a3dec80d0f79) (w 0x1fc43e447c78ffa 0x1f4640887d08f93 0x1f623ebc7ed0fad 0x20043ed47d98fea)) (q (w 0x1f7640a87dc8fb7 0x20a23f4c821104d 0x1fe4416480d903a 0x20a64028830904f) (w 0x72416c8091069 0xb645f9401d9032 0x20d60e3898c9063 0xb841d8832b12f5)))) (q (q (q (w 0x6741a083ec9073 0x19cc143867a907b 0x211625384009083 0x21261d8832b07c9) (w 0x213616d833515c9 0x165c2e3884100dd 0x21560e4899090a3 0x216633988410d49)) (q (w 0x2176020803f0c81 0x1972430c06b0291 0x2ebe31d864108e6 0x19d25d9c5ad0f79) (w 0x17144284bf38502 0x3cc473485195ea 0x21544644af5914a 0xd04195889e97ef))) (q (q (w 0x22cc196889a97f3 0x2540284bf997f2 0x2fee20c848680a3 0x19ca5fec41d090d) (w 0x2142ff4bff8dbe 0x300e1e0872e9803 0x301634686831281 0x1f74603c6130c45)) (q (w 0x302e50288de9813 0x188a606c38914f1 0x30465b28c0f8d06 0x199a609cc071289) (w 0x2adc4754c158d4e 0x1a0c4a24c1791da 0x1cba609cc131833 0x302e6058c1b876a)))))))) (q (q (q (q (q (q (q (w 0x1162546c6191519 0xf42b24c1d89f2 0x191431c4c1f8082 0x308e5ee86729843) (w 0x30961308bdd0ce9 0x23aa613c2050c81 0xcc444d4c298d06 0xd1c44f43338666)) (q (w 0x155a199c3331166 0x29e43ee4c2b81e6 0x23f41d8836a985b 0x14142808764985f) (w 0x30ce13086a09863 0x123261ac38907c9 0x5261bc4f309f2 0x94c33b4c398bf2))) (q (q (w 0x30f617083089877 0x30fe49685d3126d 0x30fc2eb85dd1245 0x21361c2884c987f) (w 0x310645883291165 0x3104198833d1191 0xd0c19c88b09883 0x27142db87649887)) (q (w 0x1e044a94c458c12 0x234c2e988d0988f 0x312e30886fc9893 0x14c2626c6111231) (w 0x1d9a627c5b70826 0x1a1c41a4c518ef6 0x29c0a7813a98a7 0x311c09d414f82fa)))) (q (q (q (w 0x315616d86fc988f 0x5400880130f79 0x23c3064885910a 0xec44784c578126) (w 0x316e053859498b3 0x1d5a62ec50708cd 0x1dcc3ad4c5f897e 0x318e30986fc98c3)) (q (w 0x1d92632c3b513b1 0x1bf2633c3c50786 0xcd41f24c698c32 0xaf43b24c6b858e) (w 0x31be2d5853298db 0x2a32638c2c70db5 0x71417a4c7383d2 0xc621c5c38b18eb))) (q (q (w 0x140c3034c77820a 0x31e627e86068a07 0x31ee0f381e312a9 0x15bc63ec1050ac5) (w 0x32060218a5898ff 0x320e443884f0ec9 0x32163b3877b01fd 0x2b02291c5230011)) (q (w 0x140a643c5150b56 0x14643a14c898b6e 0x14b43134c8b8a2e 0xb6c1c5452d8dee) (w 0x16ec2db89728717 0x323e25a860e991b 0x2d8a648ca9f11a5 0x7243144c9389ee))))) (q (q (q (q (w 0x325e0e48b58992b 0x326634785050dad 0xfa64dc04308d1 0xbda64ec0150022) (w 0x16ec5a44c9f8196 0x328e0ca83e69943 0x95c33a4ca5870a 0x329e309892684af)) (q (w 0x1e6e09e879b0499 0x2202654c4110c51 0x2c164388865160a 0x3f2655c9b30c0d) (w 0x31461858bd318a2 0x101e28b84070a61 0x32b628c80c30a65 0x1d5c64684070012))) (q (q (w 0x32be3b1876712a6 0x1d5c64684130a6d 0x1d5a658c76312a6 0x14cc29b8c8b0826) (w 0x32d615287649967 0x32de14f82a90439 0x28862088a210a61 0x32e604680910449)) (q (w 0x32ee103844f1939 0x327250ec5731439 0x32ec10385690be6 0x28760828a1c997b) (w 0x2fc265fc5131259 0x841104cc1870a 0x1d6c3a1875303c6 0x330e06580c30eae)))) (q (q (q (w 0x101a662c1b704c5 0x1d9c0048757191a 0x1d1a663c76312a6 0x2914664c5170a32) (w 0x17745634ccb991a 0x1d2630b8748999b 0x1d1a667c4470c81 0x2fc668c757080e)) (q (w 0x33242994cd3818e 0x1d8c4a98c8d19a6 0x335632289d499a7 0x1d1a66bc41108c9) (w 0x104c20587570182 0x323466485330a62 0x2362664c76312a6 0x235a66cc8d70d52))) (q (q (w 0x33444a94cdb8c26 0x17846554cd18ec6 0x33762dc8b089957 0x27aa66fc69712d5) (w 0x17bc4de4ce18bde 0x325e19e8c96937b 0x1d5a671c77f0ead 0x5fc3044ce58d32)) (q (w 0x147c053855299cf 0x33ae0de896a99d3 0x182a1c5cb590716 0x19941264ced9366) (w 0x33be27f860c8ccb 0x154a678c003019d 0x22ea679c09f0a3e 0x33d62e885dd18fe)))))) (q (q (q (q (q (w 0x155c2a780ab01f5 0x140e2de850299ef 0x203267ccc61019d 0x9f465a4cfb8026) (w 0xb6c5ac83690e5a 0x33f637f88c4996b 0x2c2438f85bd1969 0x20bc3f78867071e)) (q (w 0x1cbc2f085e317ae 0xcfc67a889a996b 0x1f2267accfd1882 0x33d43974cfd8026) (w 0xed442688b9196a 0x176c4a94cb599ba 0x5fc08e4cf5831a 0x10b42334cff8312))) (q (q (w 0x1bfc4a54d0189fe 0x32d442a88c69a07 0x60c053813c9a0b 0x341419e8d02814f) (w 0x337465a88c71242 0x32d62d68b088307 0x25ca5e3c5b9178d 0xf0c681c9530d2e)) (q (w 0x6fc53e85309a0b 0x341e51084110d2e 0x1f62684c5b91371 0x21b400880150026) (w 0x2a6e1c48a9a9a17 0x2cca686c4c10a1d 0x232462082e10782 0x1774468856f18fe)))) (q (q (q (w 0x1a6438f4b338ba2 0x25cc688c3911a1f 0x233c5998c1a9a27 0x2cce44e88db1a12) (w 0x21ac41987f31a09 0x2332682c5e10bc6 0x2354111895b0086 0x345614f86c30552)) (q (w 0xe4c682872d1a06 0x1fcc390871d0722 0x22c41a3886b1066 0x23442f085e30ba2) (w 0x344c4a94d038bba 0x21ac41987f30786 0x344e1a38d149a0b 0xda41b682e90279))) (q (q (w 0x25cc1c8871f04e6 0x1cb468989530f02 0x340c2de85bf1a0a 0x178c2f085dd11a2) (w 0x21ac41987f30ba2 0x1d921b6c8b10b0a 0x3640bc4d038972 0x2ccc1b68c1a9a0b)) (q (w 0x236c46e8d09119e 0x1bfc467436d8306 0x20d2689cd091667 0x344c1b64d158d32) (w 0xf0c4a9436d8306 0x9cc1b443c3878a 0x3242689c3910e3e 0x60e0c188dd06da))))) (q (q (q (q (w 0xdb6049808f0c1d 0xbe2648c2470ce9 0x109c23341bd837a 0x346625f89729a2f) (w 0xe3616d838d1799 0x3825e6c4e908c5 0xc5a68dc167016a 0x12443394d1d8406)) (q (w 0xdc0e482209a3f 0x8243204d218066 0x183425b86089a47 0x2b9c0ad860c9a4b) (w 0x1dac1264d278a0e 0x34ae3b980ce9a53 0x34b61fd846d083d 0x31aa697c1490b49))) (q (q (w 0x19244ea4c6b870a 0x34ce289854e9a63 0x4c4099816d033d 0x27461c789d09a6b) (w 0x153a69bc0931861 0x16e41b64d398a3a 0x6bc3324d3b90f6 0x1996308893e835f)) (q (w 0x182269ec09f01f9 0x34e269fc19b02be 0x14542984d418852 0x141425e86d69a87) (w 0x351e3a9875a9a8b 0x325a6a4c43108c5 0x175c4694d4b871e 0x353e261841e9a9b)))) (q (q (q (w 0x78c3184d5187fa 0x6fc6694d538c36 0x355e2b98c7c9aab 0x35661a0819d07d5) (w 0x1c7a6adc5b913e1 0x357e1c88d5d8d2a 0x35865c085030ead 0x1c826b1c7ad0eb5)) (q (w 0x2cca6b2c5bf0726 0x1bdc2a74b338b72 0x1a3c64a4d678c5e 0x25bc3ab4d698826) (w 0x35ae02d87c492df 0x35b601c80350aa9 0x1cb265cc1c91971 0x24436d4d6f8d6a))) (q (q (w 0x1ab449c4d718126 0x24126b9c72b156e 0x7245954d758862 0xffc27a84509aef) (w 0x35ee3a486fc9af3 0x10c66b4d7d92a6 0x360607e830a9aff 0x1b726c1c77f014d)) (q (w 0xa944a94d858d1a 0x362634688c29b0f 0x9be0d3826f0499 0x163a6c5c337019d) (w 0x17ac3954d8d8a2a 0x23423488769b1f 0x14743a34d918126 0x17ae2f589ea9b27))))))) (q (q (q (q (q (q (w 0x365600980150079 0xbda4b8c61912e1 0x9026cbc0bd05be 0x15526ccc20106a2) (w 0x254a6cdc51d0852 0x367e2738d9d831a 0xbda6d0c5f90e71 0xa9c4ef4da3871e)) (q (w 0x58413b89729b4b 0x1b5c22e86229b4f 0x117635686110d1a 0x10e26d4c9731b3d) (w 0x188c27383f10bba 0x1a346b8874d0f72 0x1cb46d2818d0c22 0x1cac273845d0072))) (q (q (w 0xe46d4445d8d5a 0x1ab422e862e8f73 0xb7437e445d8c22 0xe7c6874d718c2e) (w 0x5dc262806e9a1f 0xde26d2c5a10b4e 0x1be417a4da9879e 0xe740cb83ec9b57)) (q (w 0xa840d5824a9b5b 0xdec14283808543 0xe0414283ac9b5f 0x11661fd8458850b) (w 0x25526d8c1450b49 0x123a6d9c435086e 0x1a43514db58c9e 0x72c5524db780d6)))) (q (q (q (w 0x1a641cd87249b73 0x36f627b85a49b77 0x1c826dfc5131589 0x1a3400e4dc18b72) (w 0x104c205896a9b87 0x18cc0788c7a9b8b 0x37260cf81349b8f 0x21226e5c5e71409)) (q (w 0x1bdc29a4849858e 0x373e19b87d69b9b 0xb526e8c2c70439 0xb41208245055e) (w 0x1d0a6e9c0650052 0xb4a6eac6150c2e 0x20226ebc63b055e 0x63c0954dd9958e))) (q (q (w 0x37226eec0e91bb7 0x377e031802b0052 0x20426f0c1c90c49 0x7245524de3888e) (w 0x1bf430e8530954b 0x379e29782f89bcb 0xc226f4cde50e39 0x4b43f64deb8776)) (q (w 0x37be0ce87d69bdb 0x1cb26f8c25f0ce9 0x183a6f9c3c717a6 0xe3c38f4df58a0e) (w 0x37e61c4871e9bef 0x37ee41685f50f79 0x1acc6fec5e10e55 0x5840ae8aae9bff))))) (q (q (q (q (w 0x56c0ab8aae9c03 0x2af2701ce0107ce 0xf92702c4b5096e 0x27a2703c3eb02b2) (w 0xcfc51b49e98d66 0x2f3e1e28bce9c13 0x376607481051bb1 0x422652c3b31949)) (q (w 0x167c5d94e0b8ade 0x3c006800b0b52 0x14542898dfa9c1b 0x37ee007800d0016) (w 0x154a707c0c91b45 0x177c6734e1181f2 0x36cc30d86fc99cf 0x385612f80889c27))) (q (q (w 0x139470bc3f30925 0x386e2e0871c9c33 0x4dc1bd4e1d8d2e 0x175c397858f075e) (w 0x47c23085089c3f 0x103c25b84629c43 0x389626b8e149c47 0x1c72713c0a10275)) (q (w 0x1a5c64a8e298976 0xc2c0c5872e9c57 0x32402343c98792 0x38b63d4874f0042) (w 0x1c82717c6bd0ec5 0x38ce1c18e318b52 0x2b2a71ac20b0c81 0x176c6774e378192)))) (q (q (q (w 0x38ee1cc8a369c73 0x1c9430784dd1a05 0x1f9c3ef801f1592 0x38946164d03833a) (w 0x340c2de897312a6 0xedc1dc87c706f2 0x2fc453283af0762 0xe6406283ad05ea)) (q (w 0x1f7c0328063003e 0xb6419182eb0fce 0x3400587f9033a 0x174c56240c5801e) (w 0xbc01585469a07 0x38f6005810e9c4b 0xec452e4e3f8a92 0x10b42a74a5d8646))) (q (q (w 0xe5c64f45ef8bde 0x33ae0e28cea993f 0xc8c1dc80f90615 0x9941bf4e4185b2) (w 0x39161cc83e49c87 0x391e12f83d10701 0x7ca724c25f0cf5 0xacc33a4e4b8f26)) (q (w 0x393e2dc8a389c9b 0x2c640964e51900a 0xb64191802b0052 0x2c6606287ed0ff2) (w 0x2d6c58c856f1ca1 0x18c0cf80c50fda 0x394e273862e9633 0xe026a3cd470089)))))) (q (q (q (q (q (w 0xc8c5414e5584be 0x16ac51c4e5785b2 0x2c642fa87bd1cb3 0x396e005800f001a) (w 0x19c2b785cd0a8d 0x1736031802f0056 0x17d42e68e5b1009 0x173606287ed1632)) (q (w 0x2f4439689c118a1 0xb643f387df195a 0xe5417b4b198a92 0x31444a980c3191a) (w 0x3143f387df003e 0xc8c16c8bd30776 0x1cb44e08b190ff2 0x1524062832317a2))) (q (q (w 0x173441087f90776 0x2c662d48a388b9b 0x20a42b78bd38a8e 0x3c006800b0b9a) (w 0x3143f6802f0056 0x32b60cf812c8b9b 0x18c01580290ade 0x63c71f812c9cb7)) (q (w 0xc8c015802907ce 0x173440480c50fda 0x38fe1c287f90762 0x1d5472ec0451a01) (w 0x33c3b787750ec6 0x27c10b87559776 0xbdc61e830b07ca 0xf9c0cd819516b2)))) (q (q (q (w 0x20a471f85771002 0x2c1d8838519ba 0x1f9c3ef800f001a 0x3143f682d90646) (w 0x85e3fc85cd1012 0x1f7c17b875507c9 0x3dc72080c50fce 0x1fe416c83230616)) (q (w 0x149c1cc85cd1012 0x38fe0cd83e68eab 0x67c0954e5f872e 0x1d5410a83591cc3) (w 0xa418580e91cbe 0xb6417580630056 0x1fe419180c50fda 0x397e2e887388eab))) (q (q (w 0x7843a3851f0aa6 0x1f7c00f830d1b36 0x1734404832305b2 0x398e3aa83af0ff2) (w 0xa473180e91cc1 0x3143f680630056 0x398e175821506b2 0x10b471c8ddd0aad)) (q (w 0xd647318cf512a6 0x1f7c0158029042a 0x3143f682eb0fce 0xedc2e688091c82) (w 0xb22731c7f90eaa 0xbdc1f6815f1bea 0xbda02cc059072e 0x1640678df58732))))) (q (q (q (q (w 0xbda732c7710a4e 0x399e0cd83db019e 0x399c71c8b891cc9 0x149c3f387df0ee2) (w 0x1d4472e89529713 0x2e263f387df1712 0x176c2188e4b0ecd 0x3dc18685530aaa)) (q (w 0x398c5c480030a3e 0x15dc4008755076e 0x1fb416c87e70fbe 0x20241918e41018a) (w 0x2c23aac7f90b9a 0x299417a4b898186 0x7c3018c8d072a 0x255c20a4e398fce))) (q (q (w 0x2e2471c8abd07e2 0x1e043b3813f0f6a 0x15542e98cf50bb6 0x1f7c00f830d158e) (w 0x327c2898e410fce 0xc8c16c85cd1012 0xebc72f413f8ff2 0x38e60ff863e9713)) (q (w 0x122427e85b90c0d 0x392e01780290c9a 0x109c7258e130fa1 0x4fc07b8b890a9e) (w 0x85c3f387df003e 0x2c40285131c82 0xb64404800f001a 0x1d542be845b0ff2)))) (q (q (q (w 0x299c17a413f8b9a 0x29b40f94217872a 0x176c2a78db30866 0x1f9c3ef801f195e) (w 0xe6417a44338a26 0x85c21981a514cf 0x4fc185830901ee 0x1d544028c9f1c82)) (q (w 0xc8c16c85cd1012 0x391209fc7f10ff2 0xb6409f83b71776 0x31d209fc7f90646) (w 0x37745634433872a 0xac01485db16fa 0x2e243034a6d8a26 0x25cc0f08e050612))) (q (q (w 0x7c4a98caf191a 0x327c72087e70fbe 0xb642e688090866 0xc225bec7f90646) (w 0x2df41db8b8983ca 0x4fc10a835914da 0xb641758755100a 0x202419180c50fda)) (q (w 0x38f209fc7f90b9a 0x4fc65687558b9a 0x1fb4031802b0052 0x18c0cf413f818a) (w 0x4b4389812a94db 0x1fb401580290eaa 0x31609f8a6d018a 0x3144108a0d0ff1))))))))) (q (q (q (q (q (q (q (q (w 0x31ba062c5cd1012 0x3184066413f8a2a 0x380c55e8aaf0826 0x1f9c00f80f301ee) (w 0x37b22e6c0c50ff2 0x158c2e8819f1592 0x16e46dd85cd105a 0x340058703100a)) (q (w 0x18c0158029001e 0xc2c07480c50fea 0x1c0440e45cd8ff2 0x2df62d787208eab) (w 0x1fd43fc832f0ea9 0x17362e68755818a 0xeec4108dfb1bd1 0x20142dc87f90b9a))) (q (q (w 0x1ce406287f50e06 0x17341dd8821075e 0x102c29845cd8ff2 0x1a5c3ad800918c3) (w 0x1c8438e839d0736 0x1bec3f387df003e 0x1fe42e682e305ca 0x1f5c079830e8b9b)) (q (w 0x31d6381882898df 0x3c006800b0b9a 0x20122e6c0c50fea 0x16a47128cad8b72) (w 0x370463a45cd8b9a 0x3c00680c50fea 0x10c42844caf8016 0x16e472f86089bbb)))) (q (q (q (w 0xeec41083af07b6 0x32bc38188050ff2 0x2012657c0c50fea 0x3143fa87031ab6) (w 0x10446e68a329bdb 0x32b63818cac9b9b 0x37ee38e80c50fea 0x381630784dd0a11)) (q (w 0x332709c19d1592 0x144c5578de505ca 0x384c3f685731012 0x1fe42e68ded0fb6) (w 0x1dcc38d8703100a 0x1a5c4b987c30eb6 0xe7400f839b1bf6 0x3400780c50fea))) (q (q (w 0xc22712c7e70016 0x1bec2968c8b034a 0x389420885370a62 0x37ec38d86970eae) (w 0x1c0c402839d0736 0x1fd43f387df003e 0x1fe43aa8caf018a 0x31438187f49c4b)) (q (w 0x390671287209c7b 0x201410c841113e5 0x37b414d8e3d0592 0xf9c0ad89730f42) (w 0x32bc71283e504f2 0x390425f801f0eaa 0x136c3b14e4b8fce 0x86c15e846908ca))))) (q (q (q (q (w 0x242028627039a 0x5f437c82e505c6 0x1e24725830f0612 0x56c25f875b0eae) (w 0x1f7c00f82791c82 0xf9c1f280c50fce 0x1d5465787f91c4a 0x8fa10dce250e3e)) (q (w 0x3906014802d0ca6 0x392e17285190df9 0x3dc3f685731059 0x1d54172830b01d6) (w 0x3c006800b0b9a 0x37ba72eccaf0ff2 0x3c006800b0ae6 0x317c66845cd8b9a))) (q (q (w 0x155427381e10ec6 0x3cc0c88ac5061e 0x1d543f387df003e 0x6462898caf0ff2) (w 0x102c11081e10011 0x8406685350c42 0x1f7c00f87530ee6 0x66c0c88513018a)) (q (w 0x1f2415e8e3d100a 0x1f6c72e85cd1012 0x37ec1f282790436 0x1d546578e2507ce) (w 0x3c006800b0ff2 0x12e425f86068323 0x6443b3875b0bb6 0x1f2415e819b032a)))) (q (q (q (w 0x9e43f387df003e 0x173440483e51bf6 0x38941f3821b0fb6 0x32bc007800d0016) (w 0xd5463741918eaa 0x194c720824503be 0x1f6c2e688090322 0xf941f382bb0436)) (q (w 0x1fd4014802d1c4a 0x32bc3fc8755018a 0x340058ded1032 0xa6c1f240c5801e) (w 0x86e4b481f08323 0x17360d681a505e9 0xc7a0c8c2a70321 0xadc106475583be))) (q (q (w 0x25a61e980888ff3 0xb5262fc3cf0e71 0x60439742d58562 0x17dc39c4c6f82fe) (w 0x1c7c33e8672995f 0xb5411d4cd1894a 0x15526f6c201170a 0x113c4048def8a26)) (q (w 0xc6c32080e9084e 0x376c1f44dfb818a 0xac01483af062a 0xe0c6e043e9818a) (w 0x31271ec3031c4b 0x32bc70a4e418632 0xce471e87f49c2b 0x38f6190802b005a)))))) (q (q (q (q (q (w 0xa4016864b1b31 0x2cfc4004d99818a 0x1f443288655003a 0x3c005800d1b32) (w 0x1f745f487bc9b33 0x28e433e86830b5e 0x1c043ec808912ba 0x7f4006800b001e)) (q (w 0x38f440e8321062e 0xcd43e44e5d818a 0x207438087d91cba 0x34005800f1c7a) (w 0x90418a8e609cbb 0xcdc3f887ed1b32 0xa40168e5d066a 0x1f6406280630056))) (q (q (w 0xc8471e881d0e02 0x3666006800b001e 0x2c9a71ec5b91579 0x4144048b278a26) (w 0x3976062831901d2 0xac01485791b91 0x1c043ec8dcf00c6 0xc84007800d0016)) (q (w 0x1c0c19c87d88af3 0x36644148579101a 0x15e6007800d0016 0x1d9c00483990b99) (w 0x15542ef85db0a3e 0x4ac0748d9b1706 0x278431782a914da 0x15bc40088090862)))) (q (q (q (w 0xac014801f0aee 0x1f642bc87e70fbe 0x34005800f0e06 0xac0148dc90c22) (w 0x174c2a94d9980c6 0xf3c4104d9b8a36 0x1f2442687c713b2 0xc541f282bb0476)) (q (w 0x34005802d075e 0x15e40628029001e 0x82466880889b93 0x29e43ee8dc9062e) (w 0x3a46cd87bd0732 0x15bc4048a6d0256 0xa46cc88111bbe 0x1c0c3ec80c50056))) (q (q (w 0x3346006800b001e 0x366600585490215 0x52441085a9135d 0x2c1b083b51372) (w 0x383451c4dc980c6 0x97c04484a50be6 0x1f746e487c706f2 0x340058a7917e2)) (q (w 0x28e26e4c399001e 0x18c1d68dc91766 0x2c00787d900ca 0x20b43eb8dc9801a) (w 0x343818cd11b32 0x2fc26e7c00b001e 0x1f646e783af0732 0x3466887d70e06))))) (q (q (q (q (w 0xc626e7c00f0016 0x3141cc83e7075e 0x1f640ce8dcf0af2 0x3466887d70e06) (w 0x1cba668c00f0016 0xefc3b24dcf8bce 0x38361e787369bbf 0x398671d86fb1489)) (q (w 0x1c043ec8cd11ca1 0x3946006800b001e 0x3982731c1950ec9 0xb46f64e618b72) (w 0x37b606280650052 0xf9c3f6818f1759 0x1ff416d8385146e 0xc544ef8821079e))) (q (q (w 0xebc16a823b03be 0x1940158029005a 0x1b3c6f687d1018a 0x28de007800b001a) (w 0x376404485f90215 0x277c41087390ba2 0x31400581df03fa 0x195c51b8e41062e)) (q (w 0x20140628ded0fa2 0x340058e5119a2 0x28de3678579001e 0xc5c1e68dfb0111) (w 0x213410e87c703be 0x1f2432c81c9058e 0x201406286cf146e 0x340058e5119a2)))) (q (q (q (w 0x25ba51bc579001e 0x12fc29a8c9f0866 0x1bdc37c86170c2a 0x10444c78a21192a) (w 0x7243f387df003e 0x10cc0648cc292df 0x1f9c3ef801f05f2 0x9e411244338392)) (q (w 0x7c0648e2d1986 0x104c0e487e70fbe 0xe5c3ad4bad8816 0x245d682fd072a) (w 0x10cc16f82dd0e86 0x2bdc4cf84130816 0x25bc3ed86450fa2 0x3400f800b0392))) (q (q (w 0xe563f387df001e 0x322c25f8c9f0ead 0x7c29a85370df6 0x119264fc7e70fbe) (w 0x1d443a180450856 0x1f7c00f89730eae 0x1d3c0224cc38fce 0x12fc20384690e86)) (q (w 0x3240658cc30972 0x9f40e18c9f0186 0x10443088623131e 0x194c32388010fa2) (w 0x28dc40c83950fe2 0x334440287df003e 0x15e4007800d0016 0x334471288048197))))))) (q (q (q (q (q (q (w 0x32c3fa8303072b 0x2052065c02d0056 0x29543eb44078d06 0x3400580e9020a) (w 0x154a51bc0c5001e 0x3a44e74a558bce 0x273e062855513c2 0x174441083cd0e71)) (q (w 0x3a46ec8ccd0112 0x142c2bf8a6d0256 0xac01484890916 0x152440280c5005e) (w 0x824222808894db 0x330e07488110636 0x29b42138555139e 0x394428980cb018a))) (q (q (w 0x273a536ccd1100a 0x90410087d10862 0x29b4400896f0fe2 0x15e406280290a26) (w 0x1f640658cd1100a 0x3c016802b0606 0x29b61ca800d0016 0xbcc3f683e91cb9)) (q (w 0x70c0e58c9f0192 0xaec3088a33131e 0x90410082450fa2 0xb4208896f0fe2) (w 0x20142bc80c50052 0x3c006800b19a2 0xf3404442f38196 0x28dc18c43e9818a)))) (q (q (q (w 0x33444028579018a 0x142c2218488946f 0xbcc3ed8a3707d2 0xc0c3ec8a6d105a) (w 0x34005802d072a 0xbc0158029001e 0x144c4e743958196 0x110c22288090fa2)) (q (w 0xa42858489084e 0x2c6688805005e 0x28de065800f001a 0xac01683ab0605) (w 0x3121d5c06500c6 0xaec1f2496992d2 0xebc64b87f1048a 0x20342bc8029005a))) (q (q (w 0x1f641c280cb1ca2 0x34005800f0756 0x7f40444a6d8ffa 0x29b418b884d0fe2) (w 0x31417987db146e 0x2c00783ab0fb2 0xe561ca87fd001a 0x109c4f28cc30aa9)) (q (w 0x2c1ca801d018a 0x2014289800f001a 0x18e440843ab99a2 0x122427e8c710d5a) (w 0x20b23f8c02f0052 0x109c1d589e51bc6 0x746e987c90fe2 0x3400580cb072a))))) (q (q (q (q (w 0x77c4f043ab801e 0x111c4b487d1062e 0x3400584270886 0x2d6a3f8c0c5001e) (w 0x14443eb8d5909e6 0x1fc4244848b0ae6 0xb1c017802900ce 0x3c006800b003a)) (q (w 0x19dc1e782628fe3 0x21c27984ef0e72 0x14440628065001a 0x1b7433e867f0fba) (w 0xa4033848909fa 0x2c00e82c7005e 0x25a24f2c00f001a 0x3a44088319088a))) (q (q (w 0x27942138555139e 0x20843f888090a26 0x334440280c50756 0x32c1ca8dd30f92) (w 0x32e007800d0016 0xbcc3fa8bab0605 0xe5400e80cb1002 0x3c006800b005a)) (q (w 0xb743a1402b8056 0xb63ef801f05be 0x32e20286150c4d 0x263a179c6b70e59) (w 0xe560e48acb0df2 0x16821d5c51b14a9 0x393410647f18292 0x273e22e801c92d3)))) (q (q (q (w 0x1c824f2c5ed0e5d 0x1d5a51bc3831766 0x7c25e840b005a 0x28dc1bd4a558fce) (w 0x52c005800f001a 0x25ca51bc00b00c6 0x188c38e839d0976 0x1f9c00f871f106a)) (q (w 0x16d43904a6d8c22 0x2082638c39d1757 0x28dc1d783cf135a 0x3c00687bd018a) (w 0x31c0b14a378016 0x1d6c2d88139032e 0x102c37e82e90012 0x1f7c00f85150826))) (q (q (w 0xd2c3eb8c750fce 0xac007800d0016 0x4e63fe80c50c22 0xb9c37e851518e9) (w 0x2c42687f50272 0x1ff4308800f001a 0x1c0c52788048273 0x1f243de8a370272)) (q (w 0x4e6007800d0016 0x4e43eb82791079 0x31442687f50696 0x28dc3fe8df90056) (w 0x3c006800b0f92 0x4e651b87fd0712 0xf9a0b1c84d0ff9 0x1f5c2fa819d16b6)))))) (q (q (q (q (q (w 0x4e40b187f50696 0x2c01580c50f92 0x1ff41c4800f001a 0xe2454e41978af2) (w 0x16c40cb88208b63 0x58c3fa834b0fae 0x1f2401585790ffa 0x314007800d0016)) (q (w 0x3141e78b9482c7 0x295209cc13902c6 0xbf417c827f072e 0x58e0e48af7133e) (w 0x16c640281978192 0x31f42b4857308a5 0x1ff6062800f020a 0x4744b982191b59))) (q (q (w 0x29b407486990d2e 0x1cac0ef8d9f063e 0x674318862f0e5a 0x22414b87fd0fae) (w 0x15e43f387df003e 0x3400587c90c22 0x4e441080c5001e 0x36b43ac47fd8c56)) (q (w 0x79c6cf821914da 0x18bc396872b023a 0x4143eb819d0c62 0x21c106831f01d2) (w 0x1f9c3ef801f0ffa 0x1f24308862b0af2 0x314007800d0016 0x15a210cc1391042)))) (q (q (q (w 0xac10c8313138e 0x20845cc80c50c22 0xe743b242198272 0x36ec39085e30972) (w 0x32b4564860f0e3a 0x2c1a587d7033a 0x1f7c007800d003e 0xc4e01580c50fce)) (q (w 0x102c5d6802d0865 0x25bc016c163097a 0x41472d8805133e 0x3143838de106be) (w 0x724308802b0af2 0x1b0c36083130fb2 0x1f2409c88210432 0x58e007800d0016))) (q (q (w 0xd4c37f85b10fad 0xc4c3ec8163103a 0x15e410c86c30d82 0x3400587c90056) (w 0x4e441080c5001e 0x58e2188d7e8273 0x188c2598661092d 0x254c20583f90f1e)) (q (w 0x3c407681e718f6 0x7c2aa89e10c5e 0x18444cc87e70fbe 0x3c006800b0f92) (w 0x86609c88090a26 0xc4e16181c70439 0x7244cf898f0059 0x3141a587d91bc2))))) (q (q (q (q (w 0x1f24308802b0af2 0xb6007800d0016 0x10ce07885e9158d 0x16c6015870306bd) (w 0xbd45eb82df19f1 0xe6434b869905fa 0xd2c3ec81c915ee 0x1f9c00f85b10222)) (q (w 0x1f240158579018a 0x2c007800d1052 0x3400588290dfe 0x65c3eb45b1801e) (w 0x3141a683530fb2 0x2c3e4802b0af2 0x65e2d8800f001a 0x122c32c86e90e69))) (q (q (w 0x208410c8427090e 0xa42e885dd0ba6 0x149c2bf862b005e 0xb43eb81630fb6) (w 0x4e440485b1032e 0x3c005800d0f92 0x153c5c9860c8433 0x6740b187db0432)) (q (w 0x65c01687d70afe 0xa42d885270a26 0x3400587c9005e 0xb609c8809001e) (w 0x4e60ef80e9063d 0x3664218875513c1 0xe645f883af1012 0xd243ec834f0fae)))) (q (q (q (w 0x3c062802b005a 0x58e400800d0016 0x58a0cbc4530ad1 0xe645f883af1b92) (w 0xd243ec834f0fae 0x3c062802b005a 0x37220b1c00d0016 0x1f641cc8bf1075e)) (q (w 0x866006800b001e 0x17442ee87391041 0x109c24484fd0c1a 0xc7c0ef822b13c2) (w 0x1f5c0ce802f0052 0xac062802d069e 0x3664007800b001a 0xebc0b182191012))) (q (q (w 0xd3c3eb839917e2 0xac01683490fb2 0x3c006800b018a 0xb628d8b608053) (w 0xd7a017c5791cc1 0x191c4ee41638dfe 0x1a3440c81630433 0x2044015895d018a)) (q (w 0x20a408882eb0052 0x2c007800d005e 0x58e1cd871e805f 0x32b439045b18d32) (w 0x183a330c02f0fea 0x1bc427e819d195a 0x1fd401488110c8a 0x20643228dd7005e)))))))) (q (q (q (q (q (q (q (w 0xd24032867d0d1a 0x314015802f0fea 0x341c3ed80291022 0x1f9c3ef801f0e36) (w 0xe742d883490f92 0x34007802b018a 0x198438188050016 0x32b438e802f0fea)) (q (w 0x385200fc02f0fea 0x1c7a017c0c5079e 0x276c0a5802f080e 0x18c1d683991b52) (w 0x203452b87c700ca 0xd3c3e481c906a6 0x7c3f6834b0fb2 0x3c00680c50056))) (q (q (w 0x19f44ae402f8016 0x311a203c67300cb 0x16342ca84d702be 0xef433984910952) (w 0x1f7c033872f077e 0x28c3de8a570fce 0x378433e86fb05fa 0x15e40e482f50df2)) (q (w 0xbc410834f0f92 0xd4c406834b0fb2 0x314015801f0fda 0x175c007800d0016) (w 0x1ef401788210706 0xbe005800f001a 0x18c017814b06f5 0xd4c4068a570f8e)))) (q (q (q (w 0x1f641a787c90392 0xac00f87ed0696 0x2c007800d018a 0x2fa46f88088805f) (w 0x1f1c017895d0cfa 0x7241a9880d14ae 0xd2c3ec834f0f92 0x314015801f0fda)) (q (w 0xbe005800f001a 0xfa432084f5080d 0xa4408802f0622 0xd4c4068a570f8e) (w 0x1f641a787c90392 0xac00f87ed0696 0x2c007800d018a 0xbe3418de08053))) (q (q (w 0xa440a80638c26 0xd2c1a787d90f92 0x2c015801f0fda 0x2e062800f001a) (w 0x462006c0c90729 0xb7417c400f81e6 0x2d5c3e3401f8386 0xf416c82db104e)) (q (w 0x25aa014c00b007e 0x19e0e3802b837e 0x2260f38cb70c61 0x254c10e827912e5) (w 0x20d401540c598f6 0x224062402b931a 0xae30880670056 0x266421a849707f1))))) (q (q (q (q (w 0x52e1cc8724818b 0x1f42188c5dd0c0d 0x36721f4c6ad10ba 0xca4580440789ba) (w 0xfa600583e88af3 0x4b20b4c1690291 0x131c25545958aee 0x1c962f3872a8cc3)) (q (w 0xfd42de85b91779 0x1d5637e871d17ae 0x1d660bb816b06f9 0x2f72037c00b00dd) (w 0x2c35047bd8016 0x1f7e005885c8d43 0x307a020c00b0081 0x2c01f47e78016))) (q (q (w 0x2160058084807f 0x214201ec00b0079 0x2c61147ed8016 0x1ff60058c008feb) (w 0x30ca041c00b0105 0x2c61248018016 0x20260058cbc900b 0x32ea408c00b1939)) (q (w 0x2c6ca48158016 0x2e0058da49033 0x1d9240ec3f11a71 0x5cc0704821858a) (w 0x14142db8310906b 0xb6419183088623 0x214616c8c4a8b6f 0x4c00a80110fad)))) (q (q (q (w 0x36f42d047d790ca 0x25be30f8daa90bb 0x271e72582e30011 0x28de22082070081) (w 0x18e2527c4410081 0x18a251bc63b146e 0x254a52ac027004a 0x1cb44e08c6f053e)) (q (w 0x2a7630183e694db 0x544134b618e42 0x2e4e43880130022 0x182427f81590ec9) (w 0x2a2a5ccc5030c0e 0x7fc31d4a8b8d2e 0x4ea5eec647175b 0xb9c37e4c018f06))) (q (q (w 0x1e0c00487490276 0xaac3ae876712a6 0x13940c280a102a2 0x5462c68d8d0e5e) (w 0x1ba290c5210a45 0x371a291c4d302ee 0x1b0437b851d0a3e 0x307e6b3854f0aae)) (q (w 0x1a82611c3d10e71 0x1ba4bbc29112ee 0x19e2612c3a3074a 0x1fe418c4c3384c2) (w 0x25446a747f98636 0x312e33f8666988f 0x224263dc38911bd 0x10c443c89df0ca6)))))) (q (q (q (q (q (w 0x116424749df93c2 0x1be417c4c9d891a 0x1c0c4364c9f8c4e 0x1b0c6738764995b) (w 0x33844ec86990d2e 0x1f945c0871d152e 0x32ee2ee88250116 0x21a45ff8653188d)) (q (w 0x224437986f1111a 0x117433e86830392 0x100c68586230c4e 0x1fc04085470e06) (w 0x311e308809b0132 0x14c42d5859f1109 0x153c58d84030752 0x1fc040887d0a26))) (q (q (w 0x2e0c284860c997b 0x1f144a9818918de 0x2764361805b12e6 0x11745c0869719c2) (w 0x188c313827d152e 0x1844412808b0fca 0x346c2d088849987 0x2c6c2a787030a36)) (q (w 0x32f46238cc30806 0x152403f80810bfe 0x1cf2623c1110e4e 0x6243b34cc38e4e) (w 0xaa436089d90012 0x18cc6b3851f0a3a 0x22c3f2854f0aae 0x70c4b54cd1904a)))) (q (q (q (w 0x14745c086990d2e 0x342c31186270a3e 0x3a438184030aa6 0x1f94040812d0a8e) (w 0x25c04a808b00fe 0x2bc44484cf9904a 0x1cac58d86ad0806 0x184404d80990aae)) (q (w 0x277c4c0887095e3 0x189c0e48869069e 0x2c6c43c8403166a 0x334421a8431086e) (w 0x3a40998321003e 0x2ec06f8d0b15e2 0x219465e8cc319f2 0x1fc3f28707188e))) (q (q (w 0x18ac04b80950116 0x1c9c04085ff0c22 0x32ea4efc5dd0a92 0x2d024efc9df0b52) (w 0x25409680d5146e 0x1acc4a94af1812e 0x6fc37887471122 0x21a431186270cfa)) (q (w 0x30ac438831f0402 0xaac0c48af110ca 0x3a4395872f075e 0x155c37b851f0a3a) (w 0xfec20184230a9e 0x184246848f084e 0x26404a808b0fca 0x177444488250136))))) (q (q (q (q (w 0x6fc4aa4af193be 0x1cac31386b50d66 0x22c3f286f70a3a 0x1d245894b1b904a) (w 0x1f9435a86b312a6 0x100c39588250116 0xc7a59ac6451122 0x121a5a0c637156a)) (q (w 0x3b44388b41166a 0x26c04a80f301e2 0x3b607488890bba 0x100c59ac1c9193d) (w 0x2d041a584871a16 0x21a404d807f0102 0x4b405d81330c9a 0x342a5a0c095012e))) (q (q (w 0x14d443e80df166a 0x2ec03f80811636 0x342c00f87469637 0x1ad435980df12a6) (w 0x153c289872b10fa 0x100c40e8487084e 0x21c407c80f71636 0x219409680bb1682)) (q (w 0x1fc3f2808101da 0x26c04b80950116 0x193443485dd104a 0x3a444486451122) (w 0xc841a38ad681db 0x25c04a80e901da 0x2224578864d10d2 0x6fc3a340ed93be)))) (q (q (q (w 0x105420187b30c4e 0x147c28e86b3090e 0x154c39584270dee 0x21a444880ed0aae) (w 0x1774578864d0c8a 0x26c04a87e508b6 0x3b64ef8889104a 0x100c31381c91959)) (q (w 0x2b2e19e8aca95af 0x151c38180bb1a16 0x2d3403f808115ae 0x8045d1887095af) (w 0x1c0c3208d0b03be 0x2b5c434807f0102 0x109c37b86fb10fa 0x17742ab8553158e))) (q (q (w 0x43a56bc9df1112 0x2bc609a81330166 0x146c4428b110b3d 0x109c22883ff0a9e) (w 0x2045a685dd0c72 0x2224393854900fe 0x21a2588c0ed13be 0x77c10089730626)) (q (w 0xebc155831f12a6 0x22c3f2872f0e56 0x21c423484b7104a 0x45407980f10226) (w 0x2ec0af812d10ca 0x10442f785310a6a 0x3a404b80950a26 0x456381887c8227))))))) (q (q (q (q (q (q (w 0x3b443c8ad70226 0x2c6e4ef88890bba 0x1f9407b83071af5 0xb7c17c4b35904a) (w 0x2419e81c9013e 0x342c1008d7110d2 0x2cd44388b1b0c82 0x254c3b384270852)) (q (w 0x1f9404085ef0a9e 0x624412808b00fe 0x2b5c397872b0556 0x22242ee80ed10f2) (w 0x2ec2a342f993be 0x189c19f8403003e 0x1d1c3bd81c319ee 0x22c3f289530ece))) (q (q (w 0x2ec5654429904a 0x100c323854710d2 0x137c35984631122 0x20458d8d0b0852) (w 0x1cac155818900fe 0x21e4089887d0e5e 0x2c445a685dd01da 0x1bec37b89df1112)) (q (w 0xbe42a5851d0a3e 0x3b62ee8a0515ae 0x4ca089c2dd0379 0x6f604b80950696) (w 0xbe604b809515e1 0x1422214c1470b49 0x35ac284454b8f86 0xb7412781b08bdf)))) (q (q (q (w 0x1d6c3ab80090ed6 0x277e412808b0fca 0x2b2e1d08bd905f9 0x2b5e3a18bd70ead) (w 0x1c72588c5b30e39 0x1dcc0664b1b8d2e 0x2d063418624966b 0xc625d1c14706fd)) (q (w 0xf925ecc31f0456 0xefc7174c4784f2 0x1cbc3958757077a 0x2b641a28b449977) (w 0x7246854ad9865e 0x32f60d187b6968b 0x167a661c049023d 0xeec4be4cd1894e))) (q (q (w 0x137427586d699f3 0x32f62538cbc9a73 0x185c2e0827b14ed 0x1c7c38e86290c2a) (w 0x29de2088a331b9a 0x353e1de86c30e59 0xef46b5c3bf12a5 0x154a6bdc8250116)) (q (w 0x35726bfc0f10be2 0xf1c3964d958736 0x26457943c78d6a 0xb044104af38136) (w 0x3666197830e9043 0x4d409980b301c9 0x367604b809500ba 0x10362e0840d0a61))))) (q (q (q (q (w 0xe746cfc5c30e41 0x1cbc0c485529b4b 0x2b3e0218ace9b5b 0x36f60ef820110d2) (w 0x190431c82010cb9 0x1d163a28a4a9b8f 0x2224213864b0c71 0x21e42ee8a3d0a9e)) (q (w 0x144c1ab82f90af6 0xbe637f887d1102 0x144c17c8ac510c9 0x21f443888810bba) (w 0xe5c56642f98dfe 0x254c646860f1862 0xf9c1f582770582 0xcb450285e10bc6))) (q (q (w 0x209404587e5033a 0x1bfc43e88710776 0x15d43808d9c872f 0xbe41cb886506ae) (w 0x9f464642f98dfe 0xfdc0658a330a62 0x104404587e50c2a 0xe5c4d4843a872f)) (q (w 0x1143a787510f62 0x141c208846908c6 0x6544fe439793d2 0x27521fbc3bb0bc6) (w 0x1ab4444843b8c9a 0xe5c43c872d13fb 0x22221cbc2150a92 0x15f421386ad149a)))) (q (q (q (w 0x144c076854f0e62 0x149c1cb88810bba 0x11468b4397912a 0x1d8c2e8874f0ac2) (w 0x21e45e88a050a0e 0x2834440856f13fa 0x854412808b0d6a 0x1cb443283bb13d2)) (q (w 0xe5e1dd839710fa 0x18923a7ca1110e1 0x7cc3a489fd834a 0x20c41858deb01d6) (w 0x1e4c3a786ad0da6 0x1d8c3b389530f0a 0xf9c1f582770582 0x27a41cb819d07ee))) (q (q (w 0x1f9417c8895065e 0x21c41dd88250116 0x1bfc43e42f9842a 0xfde39e86f4872f) (w 0x1c9c04d80990c8e 0x26c04c83f68da7 0x1e161ff845287ef 0x98a4f4c5d71409)) (q (w 0x1fc02f87b7028e 0x5c13081489497 0x1682526c05d1496 0x19d42538a4d1392) (w 0xe6c1ce87569393 0x2f44502876316c2 0xfdc32988791516 0x222430886c10d86)))))) (q (q (q (q (q (w 0x209404587e50da6 0xcbc38383bb0e4e 0x21c417c88910e9e 0x19f44ae8acc8da7) (w 0x1b4c44a86510de2 0x26c04c82f91122 0xe6c63683ea85f3 0x27040b085bd0c06)) (q (w 0x1c7438f8bd1140a 0x209404587e50cfa 0xbe4434832b0776 0x1c0439e460390e2) (w 0x1c9c04d80990de6 0x1b4e4ae886d0c06 0x2d3456189c915c5 0xbe443486d31122))) (q (q (w 0x21c44f488850c06 0x2b0a369c07f0102 0x190c39e474f8d52 0x1adc37886f31112) (w 0x1cb4393809b0132 0x1b4c446874f1122 0xbe443488710776 0x1e142b042f98c06)) (q (w 0x221444085d10b3e 0x193c4f48a0d140a 0x1cf438a8adf0c86 0x1a3444886f10de6) (w 0x1fc040860305f2 0x21c4393809b0132 0x180e3088ae885f3 0x2cc2369c5ad1475)))) (q (q (q (w 0x1d3e34688910c86 0x1c0443e8e4f1a15 0x272603f80810dfe 0x290a562c1dd0371) (w 0x222410387b7094e 0xeb256fc1df12f2 0xbfe02f805d05fe 0x19bc44684a71499)) (q (w 0xc5c17f8379048e 0x167c0a3849115be 0x17442eb88850b42 0xebc5a6807f0102) (w 0xbe439683b510ea 0x2d2c4ae42ff8e56 0x15f4381873d1a16 0x1fc04083f70c8a))) (q (q (w 0x225407685490e4e 0x33dc2138dc68cdf 0x4440ca87670ef6 0x116c28385810c1a) (w 0x152418288250116 0x1d440104adf9122 0xb1c189822312e6 0x19340ef88690686)) (q (w 0x153c21386390c82 0x21f42898ca10622 0x22c3f288650aee 0xc4643c80ed0bba) (w 0x30c43d5827b170d 0xfac0b083bf1af6 0x141436a86d107da 0x2b242bf860d0a4e))))) (q (w 0xc44088819d068a 0x224435986b515be 0x15242ee80ed0cde 0xbfc412808b0fca) (w 0x188c89505f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696116740),(5,8191340760960827867280),(6,3136275286093304504345),(7,3209985700643312181268),(8,113261375807632),(9,113261375938704),(10,113262785314960),(14,1080970574069645424),(15,30789882634260),(16,145140366901257),(20,9408713264989821378611),(21,1148594558451811162241908863297452767048679428),(22,6107619398),(23,58830449188905),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,11953868503918762827842),(36,145140367032329),(38,92369178460297),(39,109961364504713),(40,13423149193),(44,6166033275682760529081994142023709),(45,15089778950057228369924),(49,7181082665),(50,1941557),(51,1541626550355567458638367574507524),(55,112161730035856),(62,14942214005766452543494),(65,106664373272722),(66,113812473921682),(68,3800470662737129971748),(83,1270064574820999191),(98,54832805016591036930521666209578516547),(101,4899495972),(102,10182836931263069331474),(103,10182981046451145187346),(104,10182981059645553156114),(112,810733705035423890),(113,954848893111279762),(114,954862087519248530),(115,954862087519273109),(118,972857242628857943),(125,10256632915856673923090),(126,10256777031044749778962),(127,10256777044239291965458),(132,100065759912082),(133,117657945956498),(134,117659959230615),(135,117659959222418),(137,252230718942634004),(138,12147892308),(156,104465885880343),(159,6107602964),(165,7248511029),(167,1270046982970499095),(168,1416248421097902623652373158106904877449920516),(177,884781),(180,103916332343442),(193,139650057699387),(200,32989107314727),(203,69521425950597087592202390),(207,1319068),(208,1319064),(215,10994750414719189090347),(222,7969817698090406297745),(230,10773132750418941878306),(235,94569275629730),(236,98967322140834),(237,98967590576290),(238,98967590600869),(248,10846928735012546469922),(249,10847144907794660253730),(250,10847144912193109426215),(261,819750800968704162),(262,1035923583082487970),(263,1035927981128999074),(264,1035927981531660455),(265,1035927981531652258),(267,279253966779727917),(268,132506654793897),(269,12628761323979081256974991411682344964),(280,65289669010055928265121957),(281,596758434119163686108693807280),(299,129758144077987),(311,1342130966160039973),(322,7010614031155620708506),(336,1342104577746755623),(356,11216124826914795126824),(361,97318457409704),(362,131954214576300),(363,131953275027624),(377,69826169856062),(380,12215001215),(383,9731825774),(392,1117019710912716887),(393,30789345812518),(409,819747501359702073),(438,753681),(453,847518162059437576351500300422174919658356740),(454,418867204697006109),(458,3136275286093304504340),(459,16711295060),(467,12685099188),(468,14228742341),(469,69825095983126),(481,118479416146543790858043398),(483,69826572116015),(484,571987942693027871),(500,7158066364011812626543),(507,1144050660969087121),(515,118478235568433871456436230),(518,46734747738185),(522,12027736546106405347394),(527,112163609419970),(528,116561655931074),(529,116561924366530),(530,116561924391109),(532,990912328102273171),(537,409875400551030809),(540,12027664488512367419458),(541,127008023060649),(542,9187383865151929393302),(552,963883583378350274),(553,1035941177416278210),(554,1035945575462789314),(555,1035945575865450695),(556,1035945575865442501),(558,8523751527),(641,6308864073),(644,12396716465226540220488),(647,114912791199944),(648,131955422773452),(656,14647124667723489001476),(657,1067474620406661264),(658,119989208398040966321684498),(662,46734814511125),(677,14462751801482010001480),(700,544968543952085028),(714,64382716206256697879199880),(728,45),(731,34088551882790),(742,270246767524896803),(754,56630956449871),(757,69825901322319),(759,2271830445472209030954462866440196),(769,60480052191273),(816,1067481768373346498),(818,139653412798563),(834,7181344845),(847,16108069098),(848,1058450378587455632),(873,876635),(914,69826371084375),(929,14351864145614343290884),(930,8523301065301627969561),(931,14499438098204019703812),(932,1769969080590188548),(933,14794631044877875544068),(934,15089787958356128956422),(935,136904700993645),(937,3252489),(938,2190742895205290982783951424323588),(939,14315015698961427202052),(940,995399983804268701),(941,14610163604140780027908),(942,14794640053176776130566),(943,14942204997467551956996),(944,3186967),(945,14351918195407746891782),(946,1582216129875072045039775274549252),(947,14610172612439680614406),(948,3186983),(949,3186987),(950,696325),(952,3219733),(953,3252501),(955,3219749),(957,3252503),(959,3186971),(960,3219739),(962,1035941177617612999),(963,3219755),(964,3252517),(966,3350821),(967,3219787),(969,3252519),(971,3285319),(972,106663500726277),(973,17614096474918247351157474233877225490),(979,106663500726289),(982,3252549),(984,3187015),(986,3252551),(987,106663500726417),(988,1927017100693637863179502787624964),(989,3187019),(990,1085497818096042128),(995,873800593164091450),(996,873790697559441448),(997,3187055),(1000,1035934577795940454),(1003,113261375848472),(1004,873797294629208116),(1005,900826588974825544),(1006,1053948976305422442),(1007,127006613454994),(1008,12080996517),(1011,972895730032459922),(1012,1144020968852832382),(1014,1058468522811416789),(1016,8191345281054069194898),(1018,1085496716369821840),(1019,188421),(1020,8486331036854419472534),(1022,9371950409822120460434),(1024,1058450378587398288),(1026,8892389092255713165456),(1028,571994494771393794046346576016),(1030,1116999371088609400),(1032,927837191958446224),(1034,69823399079013472785457296),(1036,927837190884573328),(1038,51682885541955),(1040,2292105426830165765949484571869188),(1043,873798394140835894),(1044,954869784503271508),(1046,963876983758012502),(1048,88255569576313871021703172),(1050,851279295821291666),(1052,56628808704041),(1054,32988570394649),(1056,15772237997),(1058,1058466322244468931),(1060,508939747201572905),(1062,3959857193),(1064,56630352207925),(1066,32439351549993),(1068,131957167587530),(1070,120960977592474),(1072,112712425365650),(1090,119860593279066),(1190,100067638714425),(1191,819747499278802998),(1192,129758144274627),(1193,14462598659850004201478),(1194,1582191371073917402547305542893572),(1195,2089281327771555914135819929124868),(1196,986402131136774339),(1197,1040453574143418569),(1198,884789),(1199,925749),(1200,1148538865957069002),(1201,1148547112361484495),(1202,12433456811741953523718),(1203,15906152546),(1204,8707921675158453280930),(1205,1541626551262151142884897198227460),(1206,1062978719374139562),(1207,490946789235949621),(1208,62129588461606),(1209,14499483139698522718212),(1210,93469629767717),(1211,586854609913043118387526656144),(1212,7382818854),(1213,3800308533151081578537),(1214,3210012722792375926809),(1215,999920078253678739),(1216,2089303614319446410256819423412228),(1217,1067474072664383642),(1218,140204444623070),(1219,876597),(1220,7382851658),(1221,129206173786275),(1222,7248601124),(1223,53881774612516),(1224,32439351549988),(1225,1121523315238314150),(1226,1121496924677259414),(1227,968391031363518614),(1228,463924643528065103),(1229,1040449725718405270),(1230,30789882757125),(1231,6912770084),(1232,843781),(1233,495452590436900937),(1234,745532),(1235,1148538315932745878),(1236,69826572509246),(1237,824258248953872534),(1238,8523571262),(1239,1148538865957134490),(1240,14966317118),(1241,8523489359),(1242,1058467972921286810),(1243,1058466323385409690),(1244,753723),(1245,5839167493),(1246,69824827506767),(1247,7584145444),(1248,8523472958),(1249,204805),(1250,8523472928),(1251,982954013011416257030707527684),(1252,2039953),(1253,828762948092846230),(1254,113262516822160),(1255,8855310942778535436391),(1256,7583785013),(1257,1040432131384615062),(1258,127558852731081),(1259,140754602877135),(1260,8523538494),(1261,1148521271623344282),(1262,127558852468905),(1263,13246040661210146656997880473526958129418976067602),(1264,6912786470),(1265,60480052453449),(1266,69825095778335),(1267,1884165),(1268,8523571255),(1269,69825901346895),(1270,986392784549527699),(1271,999919527357014163),(1272,925788),(1273,418874902083543048),(1274,50583642497050),(1275,62128715800608),(1276,279255616047169562),(1277,12818833495),(1278,59380204888099),(1279,925755),(1280,495452590436966473),(1281,508965588677877833),(1282,8523595831),(1283,745525),(1284,1040432681274646678),(1285,14361993221),(1286,8523538487),(1287,14227791877),(1288,8523726903),(1289,132506654941350),(1290,499933647257067552),(1291,15704367109),(1292,50583642497056),(1293,15503769639),(1294,1040449724912951449),(1295,968391031161823382),(1296,50583239729188),(1297,127558852665545),(1298,999917328803635350),(1299,121510263562434),(1300,127558852731075),(1301,127558852731087),(1302,127558852403363),(1303,70126220762173494508462216),(1304,2271904730338006148787891343589382),(1305,59380205264969),(1306,7584178268),(1307,1044962120633344146),(1308,753717),(1309,876636),(1310,463922444504809545),(1311,884821),(1312,876629),(1313,1917073),(1314,414377900465627161),(1315,414379000178581529),(1316,900799647315673173),(1317,8080547696631610564753),(1318,8670956109625988178065),(1319,1040442028197167250),(1320,69824827531334),(1321,62129588314185),(1322,884741),(1323,66524413337636),(1324,30788003479560),(1325,122060220710935),(1326,32439284441120),(1327,6308888601),(1328,62129789829193),(1329,3209985700644520247321),(1330,30789345779744),(1331,30789882757156),(1332,1582216129875072058551673668288516),(1333,29139004497942),(1334,118479416074478498493890566),(1335,100616455241791),(1336,7584178244),(1337,571987942692929558),(1338,53881573171255),(1339,653081325301473305),(1340,876604),(1341,16926769440191959816937492),(1342,1724210337328127398455371941068804),(1343,7248453692),(1344,463924642386993193),(1345,265743168031834134),(1346,3209999211993493815321),(1347,7181402172),(1348,117571246064808974679588868),(1349,6577299529),(1350,69826169856038),(1351,463924643527991334),(1352,9187523484437563342993),(1353,62129655324720),(1354,900799647651299369),(1355,8523726935),(1356,572015983461154886),(1357,34088820342809),(1358,427893096052129848),(1359,8523571259),(1360,70730351788226115544473747),(1361,70730351792736862132076738),(1362,59380808982569),(1363,1044962120432017571),(1364,127006882062499),(1365,53881908928562),(1366,51682415468569),(1367,50583374045204),(1368,1121496923871953046),(1369,17181958239),(1370,12818833502),(1371,69826572542046),(1372,1121523313090568337),(1373,50583642497104),(1374,50583374045252),(1375,5704925252),(1376,50583239802953),(1377,62129789829161),(1378,6641602579141110317219),(1379,51682885672982),(1380,6308986905),(1381,30789882642461),(1382,16711295028),(1383,4169292954220234063897),(1384,56629412667433),(1385,270246767524913172),(1386,1548380),(1387,1541626553982603198920884796571652),(1388,972895726743789625),(1389,463922444504834121),(1390,60480052191267),(1392,65289927187904618030112904),(1394,270246767524986921),(1395,62128715956297),(1396,495452590436704297),(1397,3136198723250170396697),(1398,1121523315238314129),(1399,15905603652),(1400,65289890294415920855195784),(1401,1153058409979633809),(1402,8043600154838470156311),(1403,59380540547113),(1404,9150544428997608276117),(1405,51683221037117),(1406,968391031162069145),(1407,83019436843090),(1408,270246767659229220),(1409,62129588461638),(1410,1121476027580071960),(1411,69826572509278),(1412,6174498869),(1413,83019436843078),(1414,9372063014659030646960),(1415,9372063014657151336557),(1416,7248502861),(1417,7584104516),(1418,1085495616790995043),(1419,1941596),(1420,1810485),(1421,753741),(1422,70730351788226115544768659),(1423,69826169856094),(1424,69825163124761),(1425,6174670873),(1426,62128581582873),(1427,463918596079820822),(1428,140210792108072183817460617516317384163332),(1429,7584178212),(1430,8523726907),(1431,127558852354211),(1432,132506721591405),(1433,136901278015540),(1434,14646948997100780822546),(1435,12818833518),(1436,46734613487686),(1437,62128111820870),(1438,62128984334409),(1439,62129319878729),(1440,7181451300),(1441,7584202832),(1442,927840490962100261),(1443,544969643463712790),(1444,6308986909),(1445,140753662779501),(1446,1810577),(1447,50583374045257),(1448,7584145476),(1449,1810491),(1450,62129655382057),(1451,1148520721598955670),(1452,270248416993779748),(1453,17114579007),(1454,1582161660512826952449269436645382),(1455,140204377506014),(1456,52230963560504),(1457,128656686538949),(1458,15705358435),(1459,1117005968963666040),(1460,102266795630643),(1461,50583642480713),(1462,9445818460806795616425),(1463,140754602647727),(1464,265743168031834150),(1465,59380540809289),(1466,130306155331784),(1467,128655343566909),(1468,62129789821008),(1469,62129588461641),(1470,6107603004),(1471,69824827285535),(1472,770077),(1473,463922444504735766),(1474,1040435979876753577),(1475,97926976263849039387459588),(1476,2287648496959042740265),(1477,981901272838471763),(1478,131955623305300),(1479,1058459725174702275),(1480,1548396),(1481,113261912899638),(1482,140202431144126),(1483,743126927623495730),(1484,15620295112913981012012008994230026244),(1485,1058450378654703779),(1486,8523726939),(1487,69826169856091),(1488,9445854480257496055977),(1489,986391685037899923),(1490,884827),(1491,1153058407294771353),(1492,855787295844130979),(1493,6107398173),(1494,127558852403369),(1495,9150666051478663528614),(1496,116560313409685),(1497,981891382267494493),(1498,423386197420040217),(1499,104466155388989),(1500,1058450378654703791),(1501,252231819058356271),(1502,1703910595355922394420617379184644),(1503,968356391780466759),(1504,1058467972921286749),(1505,884813),(1506,391843407708078105),(1507,14631469149),(1508,7584178236),(1509,7248437316),(1510,499943544405434436),(1511,8523309087),(1512,8523276319),(1513,972894630654935093),(1514,6174449693),(1515,434205),(1516,1049443179064270998),(1517,110620845065366720800735278),(1518,132506654728361),(1519,963886874597425235),(1520,7010605017908716609702),(1521,8744815157811736830106),(1522,65289410679062857581273236),(1523,8670969634171249090758),(1524,129758144454863),(1525,1058467972988494031),(1526,112712626897052),(1527,121510263496884),(1528,34088887427097),(1529,129758144110765),(1530,8633891473697612832933),(1531,6715425523202555035689),(1532,100066833662009),(1533,65289853509024612403929224),(1534,65289853509026811628535944),(1535,1157557611157856458),(1536,14757656484240582467602),(1537,69825297080375),(1538,16108044397),(1539,7248633924),(1540,8633950013894020661316),(1541,102266796236894),(1542,876603),(1543,7181451332),(1544,128658296365124),(1545,139653681233988),(1546,4169450608248899780682),(1547,8855491097757471195190),(1548,139653681234029),(1549,8523595835),(1550,1035950524204638402),(1551,21103583754033739709358545163446697988),(1552,132506654941382),(1553,140202632241327),(1554,918838240383246480),(1555,127006881996963),(1556,128655075156022),(1557,423386198426705945),(1558,1053948976305422396),(1559,70729023113665776215015450),(1561,1062978718233223331),(1562,34088820342832),(1563,8560293671679284551816),(1564,9408843898519362584720),(1565,1062978718233125037),(1566,279255616248537126),(1567,139652608213087),(1568,819754099503210553),(1569,98967321780281),(1570,172879062548905932294271903834125014974468),(1571,490926448270835757),(1572,981902378591313972),(1573,508967238213845066),(1574,126458065084500),(1575,5704925261),(1576,1237808428613900994150928904167164654137769990),(1577,58830784667689),(1578,53881573171253),(1579,770065),(1580,1144014369366466619),(1581,3468397758508429402131),(1582,62127306489864),(1583,140202632241335),(1584,50583239802947),(1585,7181320242),(1586,8523538491),(1587,21103076649220553042591711637287256068),(1588,58830784970802),(1589,508940846713184297),(1591,8523096095),(1592,745501),(1593,572015983460802601),(1594,873797844385022036),(1595,968378385838825625),(1596,14026522716),(1597,102266795696182),(1598,999917878961954969),(1599,999917329071923353),(1600,328793561875292182),(1601,4665206772184756009858194104090628),(1602,1744480360882367976155257424183302),(1603,6107603017),(1604,51682751389769),(1605,14351949740946371952644),(1606,14499559723433250127876),(1607,50582702825504),(1608,15839617067),(1609,128657827389637),(1610,59378191736873),(1611,544968544220520489),(1612,7584202829),(1613,360328106927792153),(1614,574473699433001613256558190728),(1615,306275564543836180),(1616,6308929565),(1617,34088887451679),(1618,32439351549983),(1619,128657222557782),(1620,59379332751396),(1621,8523579471),(1622,14295375924),(1623,140202431078590),(1624,14124629597067598885097520321049706500),(1625,1866192146642070714119598897152004),(1626,6107390005),(1627,499930348118155300),(1628,30789882683409),(1629,2576130967244730079436896624230404),(1630,8670956114572112699427),(1631,1144031961552691283),(1632,34088820318233),(1633,79791760677935711219032084),(1634,837765199746654375),(1635,115708965659177771275718529090860410257412),(1636,1724197948860790897544003651158020),(1637,7971197440061675567766457911656452),(1638,69824827531286),(1639,127008023060646),(1640,1058467972988494019),(1641,14124629597067599032680482858759929860),(1642,132506655056073),(1643,46734143701000),(1644,8855491096657959706676),(1645,128654940856372),(1646,5704736821),(1647,2210946068182656266875156490665988),(1648,69825901289551),(1649,10441199443482421362692),(1650,14315164335341316472836),(1651,50583373864991),(1652,51682885197843),(1653,12629004730224578821920678820347691012),(1654,572008835897221152),(1655,51682348703776),(1656,10182981050299704344597),(1657,51682885148691),(1658,118478235595455469220659206),(1659,84023812842954239150112792),(1660,4685864838679824318489),(1661,74961001748459372187615352),(1662,62266837830572705741668392),(1663,283757564930498568),(1664,47834058006536),(1665,409875400349900825),(1666,66498779238544706291056787),(1667,18112597634724885920214129524126826500),(1668,696379),(1669,113261778681908),(1670,114912791191752),(1671,434221),(1672,483373),(1673,34088820293677),(1674,6912581673),(1676,118780983586204341577580548),(1677,98966449619093),(1678,855785096552505507),(1679,15839617099),(1680,30789882683399),(1681,127006882062511),(1682,6308864032),(1683,62128715800605),(1684,14352044296198253010978),(1685,14647093112288856678418),(1686,128106796474565),(1687,8117553791813754781842),(1688,136904701567177),(1689,51682885673030),(1690,972878684850667656),(1691,279798931323641768027426439172),(1692,62129655504975),(1693,1736721),(1694,10256777031044749778965),(1695,6308470805),(1696,51682885574723),(1697,50583642480708),(1698,62129789575237),(1699,188180185631259202587132502020),(1700,463918595744276548),(1701,66524413337641),(1702,981883683336871988),(1703,8523669551),(1704,13624737989),(1705,60480052076579),(1706,115708965659177773391596976844540945154052),(1707,999917328266616985),(1708,34088082022425),(1709,925781),(1710,7583793197),(1711,7583785005),(1712,14315096779698712215556),(1713,11990725945674023698436),(1714,483357),(1715,495452590168531014),(1716,508953492304863273),(1717,118479416146543789985628166),(1718,5839142919),(1719,69826572173359),(1720,5503361059),(1721,1053968765165641822),(1722,7822320263809011974215),(1723,62129588052009),(1724,117661368910023),(1725,1765490777045712959),(1726,1663350721258835474842090330963972),(1727,572004986935042073),(1728,5638722814242337950353095494139922),(1729,1751949734949642263),(1730,7583957040),(1731,118478825850722435089956870),(1732,131952670515240),(1733,83418980863148113956872210),(1734,423388948615307290),(1735,69826371084367),(1736,13422329873),(1737,118780171884423603854295044),(1738,925741),(1739,270246767524782099),(1740,544969643463589910),(1741,6107619350),(1743,5704744989),(1744,140202162643134),(1745,265743167897616404),(1746,696349),(1747,118780393213842136464752644),(1748,1148521271623344298),(1749,445889352217042980),(1750,572008835561701407),(1751,104466155413658),(1752,990912328102273181),(1753,17115575191167699038926681480905146372),(1754,75264524574546076341141640),(1755,15906717853),(1756,59380808982573),(1757,753709),(1758,571983612667958660980403535897),(1759,423386199433338905),(1760,696380),(1761,1080970574069645421),(1762,1724175665335251888982071854546948),(1765,69825095983159),(1766,59379332751380),(1767,69825095983166),(1768,508937546970218532),(1770,1751954682080706564),(1773,6789090952341407989793),(1774,831929560123145891236308156487),(1775,21103076649220552562976365720838914052),(1776,59380205002793),(1778,490942942623186994),(1779,28110661563311823107014692),(1780,50583239802930),(1781,571987942693027878),(1783,47834460635158),(1784,129758144192687),(1785,571987942693027887),(1786,30789882757140),(1787,7248240693),(1788,884795),(1790,8523726927),(1791,8523751503),(1792,47834460561437),(1793,391859900986621981),(1794,101553901346193908850819104),(1795,34088618950685),(1796,4464494904794943995929),(1797,8006855319020033466514),(1798,140754602647735),(1799,3136212235698521391129),(1800,423386199232012319),(1801,12396716471273719922713),(1803,12175256455500821782597),(1804,12175351037690066329669),(1805,7248453709),(1806,696397),(1807,6936818014670272815186),(1808,55829847653411938870977346793097076756),(1809,51132458672198),(1811,10404224882845128286229),(1812,7248388165),(1813,5167816745),(1815,963155738054457713162245505030),(1816,1810492),(1817,1810621),(1818,8523287574847268651170),(1819,3136198723250170437657),(1820,1044962120431952041),(1821,382836758209249305),(1822,5839167556),(1823,34088887451677),(1825,70729097265496320885670042),(1826,34088618991664),(1827,1148547110146531482),(1828,129206173786287),(1829,53881774465043),(1831,696373),(1833,495452590437032015),(1834,1058450378587496602),(1835,32439284441110),(1836,6107602997),(1839,17114316895),(1841,1582216129875072058550574156660740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466443,get4 s2466443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c10e83bf1aa9 0x1ad41a282c71ab2 0x21940ef88690d66 0x1904326889110fa) (w 0x275466a856b0ae6 0x209404587e5088e 0x5844b9450585fe 0xf9c7118da68cdf)) (q (w 0x1ca4213895307d6 0x183430786410bc6 0x1acc35a85071b7a 0xbfc412808b0fca) (w 0x321236ac19d05f2 0x1cba3d5c8250116 0x2b8e2f18adf877e 0x2852618c5e119dd))) (q (q (w 0x2b8c61887ab077a 0x10c08f811d013e 0x22441fb864710d2 0x1c9c0ce83450daa) (w 0x21e417c82ff060a 0x225418888810a0a 0x2ec2dc8cb28f57 0xe0c436834b0606)) (q (w 0x381c0dd81c9037e 0xd0c1898cb707ca 0x22441fb864710d2 0xef435a829f0552) (w 0x1c9c412808b0fca 0x21f444a82f905fe 0x22043d588650ade 0x178c3b34c318622)))) (q (q (q (w 0x185c39789c10012 0x72406186270196 0xd2c1a78d0b10d2 0x1f9404080bb0256) (w 0x25c04a808b00fe 0x31b620882f9104a 0x263c2f1827d1961 0x16ec37b872f1382)) (q (w 0x31b46e685370a6a 0x1044412808b0fca 0x31141ef821c98db 0x342c43483130392) (w 0xc841a5834f03be 0xefc6508319063e 0x30c463683af0e52 0x2194082856f10fa))) (q (q (w 0x20428288790f56 0x2094045807f0fca 0x220444a82f905fe 0x41c05c45058622) (w 0x98425387b71496 0x2ec44286750ce6 0x379429a888d0b56 0x1bdc37c86130cfa)) (q (w 0x204208898f1952 0x374443447ab80fe 0x1904326889103be 0x21e422389d519aa) (w 0x6fc66447ab8f56 0x77c43486b30626 0x3354320864d1122 0x22c3f2844713aa))))) (q (q (q (q (w 0x2f32525c2ff104a 0x2a4c5ed4bcd89fe 0x1d5c13e82751466 0x2f343a687630faa) (w 0x292c43c84111912 0x22c3f28ca10f56 0x1ca417c862b104a 0xed443a83bf05fe)) (q (w 0x292e5a588908f57 0x1cf4685895d12be 0x2043d5887d0e06 0x141456c872700fe) (w 0x1eae1888881112a 0x1b54549c2770591 0x21e41f583e70086 0x3a4223819d023a))) (q (q (w 0x31f42b1856110ca 0x17442f1807d0f46 0x22c3d5872f1382 0x141456c82f9104a) (w 0x1b561888881112a 0x41465b81bd1689 0x674323886510d2 0xa7c44883eb07ee)) (q (w 0x2b6436a83bd0d6a 0x20418888810a0a 0xbfc17c872700fe 0xe6417e4311912a) (w 0xd3c68588690392 0x4b409981bd0176 0x25c04a807f0102 0x32846448972812f)))) (q (q (q (w 0x31b413e87291af6 0x21e443e898f1466 0x22c3f285730ade 0xbfc36186c10c22) (w 0xbe408283111112 0x4b456c8096825b 0x25e44a82f9020a 0x183a096c39b12e5)) (q (w 0xfb20dec4bf0972 0x1d8a282c27904fe 0x26458746d595c6 0x1ab444887270136) (w 0x1eae188888905fe 0x6743068d3f1c41 0x20940458ae312ca 0xbfc36186c10d5a))) (q (q (w 0x188c04b8865068a 0x222430888950f56 0x1b543ab49658622 0x209404587e512ca) (w 0x299417f86c30d82 0xd140ce87ab131a 0xc44444809710ca 0x57453d46d5912a)) (q (w 0xf9c3d187570592 0x1ca403e876307d6 0x22c3f286d50bc6 0x1b0c36086ad104a) (w 0x1eac4c68a6505fe 0x25c4328345033a 0x1b5644a83111112 0x188c36a84bb191d)))))) (q (q (q (q (q (w 0x25c432819d0f56 0x25e18888890c22 0x21f436ac513189d 0x33dc21888790aee) (w 0x65443287670ef6 0x20940458d25033a 0x21a41a183128f57 0x18b421888790ca6)) (q (w 0x1d8c3bd875719ee 0x66c0ce81950ece 0x18b6412808b0fca 0x1dec3e28ddd19ed) (w 0x209404587670e9a 0x29ee1df89d892cb 0x1eac316860d12ca 0x224439383f701da))) (q (q (w 0xbfc36086c30d5a 0xc4444482f9060a 0x25c44085dd112a 0x1f0453d876292cb) (w 0x4442c0845b0a12 0x1eac316860d12ca 0x25c44085dd01da 0xbe418288250116)) (q (w 0x22441fb86c30d82 0x222439382ff0d5a 0x123204bc8950622 0x15ec3278db508b2) (w 0x1bfc43e8adb10f2 0x20431586ad1122 0x152417f809b012a 0x18e2076c0970bba)))) (q (q (q (w 0x2b0421388790c92 0x21f428985b914a2 0x25c07688890dfe 0x21f42dc860881db) (w 0x3b4432819d0bba 0x27da076c0970dfe 0x259c3784311833a 0x184444886511522)) (q (w 0xfde55c88890d5a 0x2244316c6430c71 0x326c2328507084e 0x34c443c80430822) (w 0x25c0768b051102 0x1bc23d5c2f9060a 0x28cc33e86f30e12 0x2244308809b0132))) (q (q (w 0xbfc3d588890d5a 0xfec2114965812e 0x15c43278db5091a 0x1ab4448896510f2) (w 0x18443e87ab1112 0x25c17f809b012a 0x21a437f80ed1102 0xbfc04b83f7012e)) (q (w 0x25e04d809905f2 0x188a076cbcb0a61 0x266c44042f98c22 0x220217fc0e901e6) (w 0x174421384471856 0xc2c1d787390c82 0xfde0ef80971132 0x109c22385551101))))) (q (q (q (q (w 0x77c1fb86fb0c82 0x333c44043f7865a 0xfde1fb81df01e6 0x19d23d5c6490c75) (w 0x167c25586a5149a 0x366c2e888850b42 0x111c22088810aae 0x17c0408061084e)) (q (w 0x21a24b2cb4d00fe 0xfac43682c71356 0xf3c43a8cc1033a 0x2594074831f075e) (w 0x226450988910c82 0x1eac44a8745012e 0x77c1fb8871058f 0xf3c54d887487ef))) (q (q (w 0x77c1a48317075e 0x1d1604b8899068a 0xebc1e78cc110e9 0x6741cc83e68f57) (w 0x1d6c0e5862692cb 0x1f943068d2508c2 0x35144b949678116 0xfb453284630592)) (q (w 0x295c27584e709ba 0x6341e5807d070a 0x1d243cf87a512ce 0x1e443ca87690f26) (w 0x2f44b282a703ea 0x3a408c811d14d6 0x1f940ce87ab063e 0x77c31588250116)))) (q (q (q (w 0xd141fb8879060a 0x1d1468580971132 0x466040807f10d2 0xf3c1f3838910e9) (w 0x474074831f075e 0x22641a281df033a 0x21e408c8043012e 0x3174448411987ee)) (q (w 0x190431d84270c86 0x2ae4434804303be 0xfdc43c8119112a 0x7d62838b788233) (w 0x18ec3258a9510d1 0x22441fb874f03be 0x1f3433783e68797 0x34e439c86cd075e))) (q (q (w 0xb14306860f0ba2 0x18ac04587e5033a 0x103c36e88990cbe 0xcb436b82a908c6) (w 0x141c0ef8641084e 0x21e408c88711122 0x27f2337c09707ee 0x29342d046cd8c2e)) (q (w 0xffc22884a90bea 0x19bc33e86730cea 0x19045a6808100c2 0xfdc0ef80971132) (w 0x7340cc80588cdf 0x1ddc4b9879f1062 0xaa40f987910ed2 0x1b5c36e86cd04ea))))))) (q (q (q (q (q (q (w 0x19bc446867f1656 0x197410a8463081e 0x1f9444885070796 0xfdc43c862b0116) (w 0x18ec08c8871065a 0x1660ef8641084e 0x1f9407780eb12a9 0x101452c88250116)) (q (w 0x10c233846509fe 0x191c43481e103ca 0x190431d842700b2 0xcb41fb887903be) (w 0x2bca02cc11910e2 0x341c38e41198e76 0x22c3f280c70b72 0x7244368115104a))) (q (q (w 0x10c189811f0442 0x22541a2819d00b2 0x66604b88990232 0xc343ab80eb0e85) (w 0x103c37c8617073a 0x18a431280cb0e3e 0x3ae412808b0fca 0xd6c3818a7710f9)) (q (w 0x58c07581bb048a 0x191c4ee8b3110e2 0x22541a2819910d2 0x44404c80950232) (w 0x3ae02c80971132 0x1d040ce8ab30c19 0x1c1c28380971132 0x2b3a08cc0eb1122)))) (q (q (q (w 0x51c4d741638682 0x331422887b70952 0x18ec31c83ff03f6 0x20403086750ce6) (w 0xe5a0ccc07f00be 0x6644468613167a 0x58c434864b0d4a 0x3ac4488119112a)) (q (w 0x226402f806108b6 0x3ae02c8b4d012e 0x174c28d85ad0b19 0x15ac24888851102) (w 0x11045fd8401094e 0x25403f80810832 0xe0c4ed41198136 0x33140db820b0e3e))) (q (q (w 0x1a342548675149a 0x193444888590d4a 0x18431c8c210c82 0x226403f805f0102) (w 0x2e20b1c119012e 0x25fc0a385d11616 0x28dc434885510ea 0x66631d8b4d0402)) (q (w 0xbfc13ac2d90619 0x21d42fd8c5e85ff 0x21a429f88550332 0xb1c31b8201091e) (w 0x111c44082ff10e2 0x26c04a8163084e 0x2264075887900b2 0x1c0c685833f012e))))) (q (q (q (q (w 0x1bfc44a808100fe 0x185c30a8cde82c7 0x2b2c31386291a1e 0x1edc434809d0392) (w 0x1f9416382070402 0x3ac43c88250116 0xbfc4384199867e 0x4640b184030332)) (q (w 0x2043818d0b067e 0x3ac43c805900fe 0x32b208cc6ff112a 0x164438832d05fe) (w 0x1bc20b1c0eb10f2 0x1894448867d0c8a 0x184c04d80991aee 0x21a43818d0b0392))) (q (q (w 0x22340b182c70402 0x21e403f80810232 0x108c247411981d6 0x18e44ea84410afe) (w 0x18604d809500c2 0xafc29985bb13bd 0x1be437d82db05be 0x2bac10e840b04ee)) (q (w 0x7246b48c9f05fa 0x193432288691122 0x444383833f00c2 0x324075887900b2) (w 0x290c32f811910fa 0x2bac37c8624812b 0x46443e833b0392 0x58e04a88950e9e)))) (q (q (q (w 0x21a455c8bc510e1 0x2254576888102c6 0x3ac43c8059012a 0x4440304059959a) (w 0x16408c80eb10f2 0x1866ad887c80b3 0x16432288910232 0x330a02cc0eb10f2)) (q (w 0x332c66987510326 0x1f9457b898d0396 0x32400f88250116 0xa6c00fc0591112) (w 0x28cc36b86d90a02 0x16444489790c22 0xe646cb8ad6812b 0x209404587e5066e))) (q (q (w 0x3bc0f8863281d7 0x64c023811d07e2 0x1ac43578763003e 0x70c3088623104a) (w 0x1ebc3ab8769137e 0x25cc3a8804900b6 0x2f5c3f2808b1a1e 0x1644448af7067e)) (q (w 0xfc4023401f8d1a 0x1ebc00f80950c5e 0x188c04587e500b6 0x2f5c68786110d1a) (w 0x7e02c8889067e 0x16f400f840501d5 0x342c68781c30296 0x188c4df807f0102)))))) (q (q (q (q (q (w 0x16444486110d1a 0x18437f8703112a 0x2af42b08880803f 0x116c20887850b06) (w 0x36944b987c31c26 0x1a5c3398ac90ba2 0x223451f867d0d32 0x22c3f280811476)) (q (w 0x16e400f80590222 0x26437a404990fa 0x193c52440618136 0x12439d8b4b00c2) (w 0x222430880971132 0x21f400f889100b2 0xa743d082c88093 0x1861f383ed12e6))) (q (q (w 0xf9c1f6829d0591 0x1e840ce8399012b 0x2f5c4ae869712e6 0x342c19f81c90396) (w 0x20437f8703112a 0x7c045807f0fca 0x2d2c31240998092 0x3ae2ce837a8137)) (q (w 0x16b443a8739110a 0x21c451c89910f56 0xbac1d683990af2 0x1fc02f805d0102) (w 0x22343398cad068a 0x2254312867d0d06 0x12404c809b0e76 0x25c44c801f1122)))) (q (q (q (w 0x7e02c88890c22 0x292a024c68d15ed 0x7e418b40598d1a 0x25e4ae8d0a80bb) (w 0x26602c807f0102 0x1c7404dc5b90229 0x16604c8059022b 0x1c7c1cc811510d9)) (q (w 0x19d208acb310133 0x1dd4067411984c2 0x1d2c16f85b902c7 0x2b2c17a82fd0e42) (w 0x1a6400f808b0fca 0x1144f941998d2e 0x25cc3d18751012a 0x1f943908bd70ebe))) (q (q (w 0x1a5c34c801f0116 0x21a432988790c42 0xce41cc81990392 0x224408a8099112a) (w 0x66603f80811a16 0x6ec29b80bb0605 0x1c0c43e898f0822 0x184404d87210706)) (q (w 0x194c1aa888910f2 0x66444881150c8e 0x22120f8c01f10ca 0x4fc3ab8c8b197a) (w 0x21f42dc8da50a66 0x20405d80df01a6 0x2094045807f0fca 0x88203fc01f10ca))))) (q (q (q (q (w 0x3340f485370c42 0x2c543228e4b1112 0x21f468388790042 0xc0c1a5870310e2) (w 0x9843ba875103ae 0xe7443a874b12e6 0x1f9439089b90706 0x19d4412808b00be)) (q (w 0x1fc43482eb0dbe 0x4545ff801f10ca 0x1a6434b8683111a 0x7c404d80590132) (w 0x21a200fc1991122 0x225400f834303e2 0xbdc04f80ce803f 0x1d0202fc329061a))) (q (q (w 0x7e02c801f0d9e 0x7a02cc1b503ad 0x17844f5401f9392 0x4141a5831a80ff) (w 0x22e1e783168103 0x2c0204cc19514d1 0x37e1cc809b8646 0x273208ac0131021)) (q (w 0x80449e4199803e 0x4c3ef41f1918a 0xafe00f8011002a 0xafa163c0b70215) (w 0x543e842ff9446 0xc4e00f80130022 0x1e121cbc0b70211 0xacc66243cb89ea)))) (q (q (q (w 0x6be13981ae87ef 0x2a62139c093080d 0xcdc71d44078c32 0x11963098c4a881f) (w 0x383a337c80f1905 0x1c9c0c1474585b6 0x1da601c8db28e9f 0x271a033c02500cd)) (q (w 0x1ac2e547858df2 0x59c03745c98b92 0x1a1c6dc45cb803e 0x1e5632f8c108f23) (w 0x1d3a3d2c32d19f1 0xcec71b474f85d6 0x1eae5e3871c8677 0x2e4c01f803d063d))) (q (q (w 0x7c61c80130022 0x45600f81148f6f 0xc6a3f2c04b0485 0x443f388190e26) (w 0xf4c0cc8013002a 0xac41214811803e 0x19f43398c04904b 0x1234264842290cb)) (q (w 0xb644be48698916 0x21c6221856090db 0x1a8243ac3d30e6d 0x4c2350c01f04be) (w 0x67c0d0816d0096 0x21f60fe831690f3 0x5ac440c4cf0b9d 0x22261d485a70b3e)))))))) (q (q (q (q (q (q (q (w 0x130627784c10a21 0x167c0b584cb0b9d 0xde2446c4c10b4e 0xec1e8889184b6) (w 0x22660a588cc912b 0x226459f814b119d 0x52c46a48998d1a 0x243a44cc68d1132)) (q (w 0x24ec48e895596e6 0x226637f87011132 0x110c21f88951031 0x5244328899091e) (w 0x2dc0b585a917de 0x222444685a70b3e 0x158c38486ff0e02 0x204468e4895803e))) (q (q (w 0x7c40c87e70212 0x7c00888189133 0x1a3451c88d89033 0xad440c49658e3a) (w 0x2a6a4b3c7390cea 0x2274465832d0762 0x1c044b249af9192 0x5224b2c6ff178e)) (q (w 0x1a3447f49c7816e 0x273634688d89393 0x13144eec0690b9d 0x5c11e85a103b6) (w 0x1c0444c804d072e 0x1cd438687090dfe 0x15841ff84f50ac6 0x259c2554899803e)))) (q (q (q (w 0x6e40ee806d0522 0x2264081804b0fce 0x204440c82b50562 0xffc24787390332) (w 0x223444a84f50796 0x1cd438489651112 0x1bfc38085610ac6 0x22360b581489023)) (q (w 0x22ca44ac5a70b3e 0x72445a489997ee 0x16e44f888d892cb 0x259e37f8701119e) (w 0x23224efc4c50955 0x235a4f9c8cb05c2 0x28d446b49f79476 0x28d6253845093fb))) (q (q (w 0x6e251bc613181d 0x306c4654a43840a 0xaac2728a309493 0x1396397872b0b1a) (w 0x51c03789770105 0x7c253849f028a 0x1d5c3b5824a9497 0x9745258674949b)) (q (w 0x12942538d0b0fb2 0xeb41bc4a51828e 0x16bc2cf88d294cb 0x1c0437f88cf0b52) (w 0x1bfc52088ce94d3 0x13e40cc4a6b8e02 0x254a53bc63b0c72 0x12444c4412d825a))))) (q (q (q (q (w 0x2a563808b329523 0xf2a54cc2090c75 0x91c3344ab38ae2 0x2b362138d329573) (w 0x29da567ca950e39 0xad46854a778c86 0x235c339867509ee 0x1cdc58b870114d6)) (q (w 0x259e54a89670e76 0x8f2056c0ad0275 0x60c32886ef0e1a 0xacc156825f1196) (w 0x1f8434688d912ce 0x235c567867d0cea 0xb4a4b3c70114d6 0x259c6854ad78502))) (q (q (w 0x2b3c33e867309ee 0x259e3808a6b11ae 0x235446e845d11b1 0x2a5654a89f095b3) (w 0x233a575c1831195 0x235446686ff16e6 0xf2c3394aed8e02 0x29ac46b89670ac2)) (q (w 0x19cc46b4af38e02 0x3432580c70114d6 0x2c043768b0589de 0x19f4579870f0e16) (w 0x1c0454a88d915da 0x1bbc1568d0a95db 0x2a5446c864f0e1a 0x259c2b885610886)))) (q (q (q (w 0x29ac46b867d0cea 0x8f40c14af38e02 0xacc15688cb1603 0x2bcc3f08d0b04be) (w 0x29ac46b89850cea 0x1c0454a88d90c9e 0x259c2b885610886 0x29a438e4af38cfa)) (q (w 0x16844694a6992ce 0x1bbc3868b009617 0xab44658a690ce2 0x1f84685825f0566) (w 0x235c54a88d9130a 0x1c364b3870114d6 0x1c72534c35717c9 0x2bcc6fc4b018b52))) (q (q (w 0x2944005837e961f 0x1a6c2548b0f1196 0x235c33a867b0d3a 0x10fc579870d14d6) (w 0x193c4b385610886 0x15c43808a9511b2 0x132386caed003e 0xdea11bc01f046e)) (q (w 0x234c33988cb14a2 0x54433e838306c6 0x2abc38e87210816 0x184441986fd157a) (w 0xebc2ee85b90a26 0x21ac46a8a9713b2 0x237437f88cf0fe6 0x259c54a88d9130a)))))) (q (q (q (q (q (w 0x1c344688a6b11ae 0x34cc46741518e02 0x190c31c84270dfe 0x1c0454a88d902a2) (w 0x2f743508aea86c7 0x259c4c281991a16 0x28ac53588d70c76 0x2364321836311a2)) (q (w 0xd8e0a88701152a 0x342a386c5b9162d 0x2b3c33e86750566 0xd8c2ee88d11456) (w 0x18ec4b3898511ba 0x5443218a6b11ae 0x5463808a9511b2 0x1d0c41883f11501))) (q (q (w 0xe6c3af87570f16 0x12ec17182e50b7e 0x1e546348a3b14f2 0x234a1b1c6110d06) (w 0x1e2e5d2871d1782 0x1d2c2c681871801 0x234c0a685ad0b26 0x1244252849b00de)) (q (w 0x1a6433a867304b2 0xb943c5867d0d2e 0x7c1b0886b0fe6 0xd8c46b86fd1063) (w 0x184443587f31066 0x36405c436391aa 0x128c03787d912cf 0xddc12c82610936)))) (q (q (q (w 0x1e2c33e86750ce6 0xe6c4b54a51803e 0x29e425d83f50b7e 0x294446b87951476) (w 0xc2c0f680e90156 0x23541b186fb0612 0xebc43587f31066 0xd8e0a888db065e)) (q (w 0x262433682a50d95 0x167c4b984910f9a 0x16f42df839b11a6 0x28ec53c8ba50b52) (w 0x21ac3f986130d06 0x1f3637d88308d97 0x190431d84f517fd 0x235c3e6830903be))) (q (q (w 0xf541b1862b0d96 0x54446d8305065e 0x1cd43678727075e 0x234a1b1c4d7010e) (w 0x235c2d485ad12c6 0x232c1c489b914f2 0x1c141b188c9079e 0x61c713436382a2)) (q (w 0x2c2a365c5930b1a 0xdac2d485ad026e 0x232c17083891372 0xebc1e983d11192) (w 0x1f341b18d0a8f9b 0x6440d58d2886c7 0x12fc0aa86810eae 0x357c61e836b06d2))))) (q (q (q (q (w 0xe2417089b91bf2 0x5441b187408f9b 0x7b40e643638e6a 0x3034465483183d2) (w 0x2342528cd0b07a2 0x19f46fc4a6b8a9e 0x232c52888d70cea 0x294668582b507a2)) (q (w 0x17dc469867d1749 0xd8c52884f70ce6 0x2b3e57f831a952b 0x2a54576c6d311ad) (w 0xd8c52885f711a6 0x1f9632987e494a3 0x1d9254ac6b711ad 0x9ec2de8af38bc6))) (q (q (w 0x1c744e0872f02c2 0x19d433e898d0e3e 0x333c46a82f311ae 0x20cc14b82b7056a) (w 0x23741d7886b0fe6 0x237257fcd0b14a2 0xdfa585ca5113f6 0x2c2c4684b0f828a)) (q (w 0x9ec5794aff95fe 0x1afc3128a8b02c2 0x184c53c86831476 0x2c5629c85a09617) (w 0x292c4b983911195 0x16f446989530b42 0x1fcc41985d70bc6 0x58414b85d110d6)))) (q (q (q (w 0x19f438f871d0b52 0x342c15a86750cf6 0x27043978b0b11ae 0x21ac3f988330e5a) (w 0x233452888dd075e 0x2c2c4664aff95fe 0x167c27a8b319842 0x1fcc4198a3b0b52)) (q (w 0x174457f84d710d6 0x236417988d50e5e 0x23741d7872d0d52 0xebc3978d4d14a2) (w 0x3532599ca5111ba 0x2ccc46b8673094a 0x23741d7872f15fe 0x1e2c57f4b3394a2))) (q (q (w 0x19f41d7872f0ba2 0x1e2e52888dd1666 0x21ac3f988331661 0x23543978aff09ae) (w 0x235c35488d905e6 0x23741d7872d0f16 0x373c4694b3194a2 0x113c27a88d10b3e)) (q (w 0x235c17988d51662 0x19f438e85a90f16 0xebc39785d11666 0x1e2e57f8a5111ba) (w 0x21c22880190215 0x2cc6083831e95ff 0x2cce00d84a304c9 0x12a627a83ff0951))))))) (q (q (q (q (q (q (w 0x1fd259ec2b504c5 0x1dc43bc47f5803e 0xec41978b28968b 0x4400a87c69697) (w 0x16925a6c01f0026 0x1e143ad4bc18b8a 0x10bc27f8466978b 0x2f360b589c69797)) (q (w 0x2f6e00f801519f9 0x15842b485730211 0x2fde1d887cc97cb 0x2fee3038d3f0bdd) (w 0x300614982910605 0x1f32607c01f1849 0xeec4a447cd865e 0x7c2fb8b669823))) (q (q (w 0x7c00a8cfa96cf 0x30ae1a78c76984b 0x2d02618c28f03b5 0x49418f4b418c26) (w 0x17140374125862e 0x2b82622c01f0b8e 0x11140cc4ae1869e 0x18fa625ca130c72)) (q (w 0x540098c5d8082 0x31a600f81150022 0x31b632284450c7d 0x72c4c6827f05e9) (w 0x9640a2806e931b 0x320e00f837906f6 0x13a037c01f00dd 0x7c026404f803e)))) (q (q (q (w 0x1ef600f87bc809b 0x5261cc01f1871 0x7c0084015803e 0x4e00f80128023) (w 0x2012400c01f1001 0x7c4044805803e 0x205600f88149013 0x148a005c01f0015)) (q (w 0x7c4bb4523803e 0x25de12a8378803f 0xcac17181e11bd5 0x311e13f8c468657) (w 0x28c639689c11461 0x42a642c3431175 0xf3c045831f069e 0x323e3468ba49913))) (q (q (w 0x4a64dc20707b1 0xec43e6425d84ba 0x327e02684868f9b 0x227a55dc5ab1575) (w 0x346244fc345065e 0x28e413c8a6d02b6 0xe6472283e712ba 0x51424f806e82b7)) (q (w 0xa5213cc5a10b3e 0x164a536c6eb0dbe 0x2bec4ec4cad8b5e 0x2bee2ee85b90e42) (w 0x1bc2658c6bf1c5d 0x30e42b44cb3859e 0x8241e983169873 0x330e2788450997b))))) (q (q (q (q (w 0x331631d820905fd 0x46e1a380430235 0x21f2665ca791219 0x27c07f4cd38692) (w 0x82440a856899bf 0x44009882c99df 0x440204cf9802a 0x2e1267dc44d089e)) (q (w 0x2ae41bc4cfd8692 0x341e25386729573 0xb4a68bc7890eb5 0x346637a86ed051a) (w 0x1fa268ec1070ad1 0x1902694c011002a 0x1ed43ad4d31889a 0x113c1e682be9a8b))) (q (q (w 0x2cc4698803c9a9b 0x11340204b31863e 0x542248c389aab 0x35a61e980149873) (w 0x2526bbc1fd063d 0x35ee0ce839912be 0x2f226cbc56b10e1 0x1dfc09d4bc9871e)) (q (w 0x369e18a86409b3b 0xc7c598855f184d 0x17e408a4b318412 0x66c0ce8d469b67) (w 0x14c428a89229a8f 0x2d8c2d24db5957a 0x4c6944db990ba 0x79c35d86309a53)))) (q (q (q (w 0x72419a82209b7b 0x372605b810e9b8f 0x2c3a6e6c2b707b1 0x1a6c3de8dcf981e) (w 0x127c3fa4dd18cea 0x19ca6ebc06f1ba7 0x5cc1bf4dd989a6 0x29c446b4ddd828a)) (q (w 0x30144ae4de391b2 0x37ee2fb87349bdb 0xb644bd4e078e82 0x17dc1d4859e9c1f) (w 0x249a703ce070dfe 0x247270ac92914e2 0x189a710c91b14e2 0x1cbc6094e238c26))) (q (q (w 0x389e2e883af1c4b 0x381c2018c330b3e 0x230c55288d89c5b 0x177470a4aa59282) (w 0x38be1d78e251826 0x38ba71bc5dd1255 0x11f42b084a50806 0x167400d8499083e)) (q (w 0x381c42e8e2d09ea 0x24b471e89209c0f 0x38be6f681509c5b 0x38ee49d8431121d) (w 0x39064a485dd1251 0x24fc722c04911b9 0x17744924e4d918e 0x101a72dc45d1ca3)))))) (q (q (q (q (q (w 0x24ec4a089291c76 0x35cc6094e5d9292 0xb4c5864d739cba 0x39960dd86269cc3) (w 0x17dc7304e678372 0x132432980870b3e 0x108c1d4842100da 0x2482734ce070036)) (q (w 0x193c2104e6b957e 0x39a6703801b1cd2 0x8441bb84031ccd 0x107c322865316ca) (w 0xf3c4b089630932 0x84642e80870036 0x24f242ecb650c4d 0x235a733c94305e6))) (q (q (w 0x1e54445885302b6 0x399c621885d004a 0x100c3818c13075e 0x129420f86450ca6) (w 0x84400d859f0932 0x389a733ce071cd2 0x30cc2018e070422 0x2302108ce6709ee)) (q (w 0x189c3ca88d70392 0x842733cb651c0f 0x168a108ce690dfe 0x1ac0a483d70bee) (w 0x6c00b84230752 0x1582734c211010e 0x23d2736c47d08da 0x2462737c8f70a26)))) (q (q (q (w 0x24a2738c91b0c32 0x22aa739c91d0a26 0x39d647f88d91982 0x4c4099816d01c9) (w 0x235c50188cc82db 0x107a73bc8d511a2 0x1a0c64a4e798036 0x37dc64a88b49cf7)) (q (w 0x39f6322864d180a 0x399a73fc2db13f1 0x30143114e818ca6 0x39f474087409d07) (w 0x1c0c37f83630e6a 0x258c2cf84991cf2 0x39a410884030bee 0x24fc547891286c7))) (q (q (w 0x59c0a44a8f925a 0x23ec22e88fe9cd3 0xbc47e4e799206 0xf5a017c74f116a) (w 0x8441b18e7d810e 0xd8e1e980128423 0x3992742c0171a5d 0x1ac7424e6596ca)) (q (w 0x3a1600d84230752 0x3942743c2b50ce9 0x1cbc3968e410d5a 0x1cbc71189449d13) (w 0x96c2e881b90376 0x25d64ba885c9d17 0x3a364a28a711291 0x17447124e8f8e5e))))) (q (q (q (q (w 0x6641e88e8a9d23 0xea4619859f0026 0x3a1410883af0806 0x3a2e1e880129d0b) (w 0x25d2749c25b0371 0x1ac20f846d184e 0x5c2018db90292 0x3a1c15a82b70036)) (q (w 0x25724bac2110026 0x1cbc46e8e959832 0xf441d787030ba2 0x8445b1859f0026) (w 0x2bda4bac9751d0a 0x2374463893f1832 0x4c74389749d0b 0xfec21042118422))) (q (q (w 0x1324379497588da 0x11e426484249d2f 0x109400c88609d33 0x11744a34e9b8842) (w 0x24fc60c8b729d3b 0x1c7a74fc9211226 0x1cbc74f4ea1980a 0x193c399873c9d47)) (q (w 0x3a6c1588e990de6 0x3a964ba86409d37 0x3a94753cb651d05 0x39a2752c2b70806) (w 0x3a6c7524e69816a 0x3a6e1d485a50b3e 0x25144898a531291 0x60c47a4ea59242)))) (q (q (q (w 0x4443084229d53 0xea44b085a5002a 0x3a8a74dce9b07ae 0x2172751c5d10c82) (w 0x1744747485d8c8a 0x1bc14a81bb10ba 0x25d42018ea3082e 0xce419188ee90bb)) (q (w 0x51442e80829d47 0x16942cf814706e6 0xadc1e882b50562 0x3a6c1d48211075e) (w 0x1f743418c0890bb 0x54755c0111d37 0xea420189611d5b 0x100c748859e9d5f))) (q (q (w 0x217475783a9075e 0x100c712485d8422 0x38d63258e349d5f 0xa52758c7e70ff9) (w 0xe9c14a4eb383b2 0x1bac32981d91d6b 0x1c0c37f873516be 0x214134814300de)) (q (w 0x130c1fe8087083e 0x36e4108859f16c6 0x13242874eb790ba 0x29c447f4eb988f2) (w 0x30146fb4ebb91fa 0x100c3818de31d76 0x3ae475682b10de6 0x100c75b85f70e66))))))))) (q (q (q (q (q (q (q (q (w 0x232a756c85d0422 0x60c47e88b500c6 0x3ade1fd845080c7 0x3af60438b630b3d) (w 0x3ae437986ff0e79 0x3ab41eb82b1010e 0x100c7474ebf90ba 0x11b475b4ec18ba2)) (q (w 0x3af475f8ec09d87 0x3ab675683af07ae 0x388a75ec4490081 0x1f9a711c8cb12ca) (w 0x17cc75fc0150022 0x2a5654a88d49d83 0x250c4a38bc911b5 0x25944654bc99202))) (q (q (w 0x2d8c1fe80849d8b 0x17441d78eae9d8f 0x1c0c6854eaf879e 0x258400a8e9a9d93) (w 0x1bcc32b4e9b87a2 0x3ae437f8ecb8e7a 0x20c1fd84190c82 0xf646e680870562)) (q (w 0x167c2018eaf1d36 0x8446dc81471d8e 0xf5242ec85d1d5a 0x1a0447f4e9b810e) (w 0x270c3f54ead91fa 0x236c16d836a8fd7 0x336446e49c39202 0x15842ba839699b3)))) (q (q (q (w 0x2dec49f4eaf8ad2 0x3b364a289131292 0x3b3e00884f70851 0x3b1e4bf8ec70b3d) (w 0x19ca768c72f0fd1 0x3a7449e4ed38752 0x3a1c42e4e9d9296 0x1f240e48ec89dab)) (q (w 0x188c346801d0ca6 0x3b5e00a80110c4e 0xe3c33a824706d1 0x44381878b0052) (w 0xebc4b18b4d002a 0x3b54108885d1da6 0x4276cced507ae 0x17447684beb97d6))) (q (q (w 0x3b4e769885c9da3 0x9e476dc2590ce9 0x3b7e42e8ed91dbb 0x3b5a726ce4d1291) (w 0x354432083130c22 0x17dc3398ec30332 0x217410884030bea 0x3b5e7698edf1daa)) (q (w 0x1694770c3770cf1 0x10647684ee39aa2 0x217410883af1dc6 0x3b6476f8ed51d9e) (w 0x1c72108ced71da6 0xac4379885d980a 0x169c39985f7002a 0x3b4600c888d0b52))))) (q (q (q (q (w 0x64446c88d0b4d 0x844769c3a9144e 0xebc2018ed11d22 0x8445138e990752) (w 0x540098eaa9d23 0x8442a08e909d57 0x8442a08ed29d23 0x3b4e2cb86729da3)) (q (w 0x3a4674882111da2 0x236273bce7711b1 0x3b4658489fd93fa 0x3ab67688ead0e39) (w 0x248446e8a45115d 0x3b460c18902948b 0x223600c84a71119 0x169a76aca9711ed))) (q (q (w 0x2af44144ed786ee 0x3b7e51382109db3 0x2f9a771c5f50ac1 0x150476f4be78bee) (w 0x17d439a4edf8422 0x3b060098ec09dcb 0x24e44608e0f11d5 0x3ba6329841e9dcf)) (q (w 0x13ea589cb131291 0x3bae1e880150bee 0x3bac20189511c4d 0x3b7c1fe83fb1d32) (w 0x842713c8891d22 0x52108ce270a82 0x3a461e88e278bee 0xa52721c3cd1c85)))) (q (q (q (w 0x107a76fc2b50562 0x15042114eeb8c9e 0x1adc4a04eed899e 0x1aa449c4eef9276) (w 0x2dda777ceef0d5a 0x388a778c7211476 0x2ddc6174e23981a 0x26bc5b48e2311d6)) (q (w 0x1c0c1ac853d15e2 0x4413382b90412 0x17dc09b8149002e 0x1b45e086eb033e) (w 0x1cdc5ca873900d6 0x354420f842100a2 0x388e20186450c8e 0x23dc47d843113c1))) (q (q (w 0x30bc4754ef391e6 0x2da47798389181a 0x67c779c12b135e 0x8ac11681fd0e06) (w 0x99c16782b903be 0x271c2fa80170022 0x167c09b8e690292 0x1b42678bc112c2)) (q (w 0x107c210865b00d6 0x3bd61088e231aa2 0x2ddc77bcdc11235 0x100c3818ef98f2a) (w 0x3bf62018e669df7 0x388c77a86531df6 0x206418f4e238422 0x52277dc1151deb)))))) (q (q (q (q (q (w 0x17dc7554eff8022 0x3c0e1da88fc9e03 0x354420f84cf0b3d 0x3c1e38180629e0b) (w 0x3c1444486531c46 0x23ac6148c069e13 0xf0451b88fc9e17 0x2e046334f0d9e16)) (q (w 0x23f4493893919c2 0x9413e879510a6 0x364439786270c46 0x3c343974f0f96ca) (w 0xcbc75188c89e1b 0x1cbc3ca8f029e23 0x3bfc6bb8f0c9e07 0x3c1c3238f0f0be6))) (q (q (w 0x1ac2568bc1138e 0x354420f84211826 0x39825e0c5d10806 0x15942ff8f0d810e) (w 0x1694035806d138e 0x3c1c51384230752 0x11f423684790ca6 0x3c2471182111782)) (q (w 0x388e104831e9783 0x191439b8d5117fd 0x27ce5b489f29e0f 0x7b45b4c7431ac1) (w 0x3c3e6a886729e13 0x325c4064f139782 0x3c563e487c70712 0x5e41fb81250341)))) (q (q (q (w 0x25a477a412580d2 0x4946eb825704a6 0x16743818545074e 0x1cdc5ff86750752) (w 0x3c4c32989630e72 0x4961088bc11e0e 0x23ea541ca831131 0x31045418ec5133e)) (q (w 0x297446d4a8393e6 0x3a4541890111de 0xd640c781a10262 0x95c78a87d894bb) (w 0x5e40868dd70172 0xe9c1ac8a5d15e2 0xea42ce87030a8a 0x11fc20186730e72))) (q (q (w 0x11f42368ee30ca6 0x8445e08f071e26 0x352c6854125824a 0x445ed8b4d184a) (w 0x2a0e108873894bb 0x1692092ceed0249 0xb3415c4ef59cd2 0x29741568b0c9e0f)) (q (w 0x19d425283a90e06 0x2f0478784790ce6 0x130c3394125824a 0x4965e081251dd2) (w 0xdba23cc25d0ce9 0xeec46f4b0d871e 0x3c4e3a087369783 0x3c567468eef0e55))))) (q (q (q (q (w 0x246a78bc45d11d9 0x188c60386f7157e 0x3aea78ccc050806 0x3aee2018c051bf2) (w 0x7fc3204f1b824a 0xc7c1a782c69e3b 0x3c860fe8f1f862e 0xacc15f4efb9df6)) (q (w 0x3c8e5f486410cea 0x49432e865908da 0x19347874f259e36 0x3ca6346893a9e4f) (w 0x4c5a689d10039 0x2352795cbeb1a16 0x274647d893b13a2 0x189c31486111e51))) (q (q (w 0x3cb612986749e53 0x23fc797cb0911b1 0x3ca60dd8f289e63 0x20c12e81f70372) (w 0x3ad2799c1431e56 0x3ca479582cb04a6 0x3ad60928f1b0806 0x6e2794c19f0b29)) (q (w 0x3ad40374f2b839e 0x167c2d084a51e66 0x222420e8eed0e06 0x3c9479386570806) (w 0x7275ac1251e36 0x2d46189801316a2 0x2d42776c4790105 0x7dc0dc4b518022)))) (q (q (q (w 0x4941088f129e67 0x94c79980829e6b 0x4c4e78d289e6f 0x199458949cf8626) (w 0x273e00889ce8ccb 0x273a589c72b0cc9 0x3ad479a85f31dda 0x49478d8f251e4e)) (q (w 0x23ec60188e89e73 0x23b460188fe9e77 0x1994601cf3b0d5a 0x100c79c81071626) (w 0x3ad479a85650ba2 0x3c9c32b846d08fa 0x4960928f1b1e4a 0x3cd40928be90bfd))) (q (q (w 0x1902092cf1b1d6a 0x29c447646658566 0x2cc01e4b1391d6 0x3c6e61387de9d6b) (w 0x57c2984f25857e 0xec44714f358a6a 0x3cf61d888ec9e73 0x245268bcd170399)) (q (w 0x20e44774f3f8b72 0x3d0648088c5127a 0x1a40a1808304c5 0x1bc7968efe9e87) (w 0x24127a2c6751e86 0x3d1e48c8915147a 0x20a27a4c203063d 0x23a27a5c013157e))))))) (q (q (q (q (q (q (w 0x2a026a4c8e11a92 0xd640954a818862 0x23942838d489e9b 0x26743f94d4991c2) (w 0x3d3e796806e933b 0x9327a8c0110286 0x9361b7836b0546 0x27c217842b12ad)) (q (w 0x16942fb8b628547 0xce446e4f538b42 0x3d5e2ee88f69eab 0x3b527acc25d0371) (w 0x300c3954ed5965a 0x32fe65f89209807 0x23ea71bce371295 0x16e447a4f5b876a))) (q (q (w 0x316662c89029ebb 0x23627afc0b70079 0xc723a7c8ff0e9e 0x246a7b0c1151032) (w 0x24627b1c9271c7a 0x3d8c35b89251c7a 0x48418f4f658e56 0xe644654121862e)) (q (w 0x28e44654f678712 0x2e627b4c7210712 0x20e44714ce799ce 0x16e448c4f6b9172) (w 0x22e402488ce9edb 0x1c042dc8919123a 0x1243808f688093 0x494210864f0caa)))) (q (q (q (w 0x1082024c1250dfe 0x3dc63248f6f8dfe 0x23c2024c1250092 0x240c49f88c71072) (w 0x20e67348db8824b 0x180a722ce45118d 0x2144e746038d5a 0x396c6b94f738106)) (q (w 0x17fa6b9cc131cba 0x3a4c0094e5b810e 0x3a4e1dd88ee9cbb 0x22e448d8c7311c5) (w 0x353c3b24c739232 0x20c0428b509eeb 0x3ddc6198ea69eef 0x1241d484290806))) (q (q (w 0x14dc0ae87209ef3 0x145c28c80671ef7 0x18442dc8f4b0c4e 0x20c01887a7010a) (w 0x3d2e41487c90fa2 0xe0c77bca791ded 0x4c12d8f7d86f2 0x194c7a58c3312c2)) (q (w 0x108c25684211ef2 0x1241d484030852 0x80c72e4f7f8422 0xabc3794f818026) (w 0x1cf478680131cba 0x3e0e35b8a969e1b 0x30cc0368e651e19 0x10a421184ad1e96))))) (q (q (q (q (w 0x3de43298f7f0806 0x12474c84210752 0x397418083789ccb 0xc06009820504b6) (w 0x3a664148d5b0039 0x3c3674186131ec5 0x3c342b085f30601 0x39943228e991866)) (q (w 0x8441d484290806 0xc064ba84210092 0x39964148e3d1059 0xc0274cc5b91235) (w 0x11f421043018e02 0x1972180ca270602 0x1c0c1804a279cc2 0x3d2e13083808603))) (q (q (w 0x23a27bcc5b91239 0x30444764f7f8776 0x1f243468c949823 0x250a7c2c7d9003a) (w 0x29c43ee4f878f2a 0x89c15c4f89803a 0x1f2473d87dc9f17 0x17dc7924e7b8fb2)) (q (w 0x397410280129f1b 0x3a3c5388c109cbb 0x250c70488a89d1f 0x378c58982d91d1e) (w 0xe0c0cf8359026a 0x38843208aa91752 0x3947c68f890ba2 0x11fc32684290b3e)))) (q (q (q (w 0xea44ba806b08fa 0x84420184230842 0x3e2223ec0490602 0xe0c75049758806) (w 0x9546f1c3791627 0x51432e841d00de 0x13e43204e099b72 0x4c12d8de29c43)) (q (w 0x193478281fb1c42 0x36e40a389751c12 0x11f6024821108fa 0x17d47618f1b1e01) (w 0x3544214840312c2 0x100c73d4de38c8a 0x23ac0e485789c13 0x3a3e4a188d71182))) (q (q (w 0x364e4a9851f1b25 0x397404384c9144d 0x382420f806d03ba 0xc0432384291bc6) (w 0x11f43228f051aa2 0x2e54228447d8092 0x2fa41088f2308da 0x378e4bf8f84944f)) (q (w 0x1fa41f4c3e90e55 0x378c2e88ecf003a 0x1246f883010806 0x11f4793847d144e) (w 0x378e3228f0e944f 0x37c46f18013144d 0x11f6024847d17d2 0x1ba513c3bb11d5)))))) (q (q (q (q (q (w 0x16842618de3828a 0x3d947164e098b3e 0x25d2761c5d10be6 0x3c024bacc930852) (w 0x324c21480830806 0x1fa2787c0491d8e 0x1f443ee8f0f163e 0x3b1c2e88c930852)) (q (w 0x3a0a787c47d0092 0x3c6e23e8b650806 0xae410187951d1d 0xde41c183ad059a) (w 0x5142018f0104b6 0xc041088a831ea6 0x3c6c0248f0f08fa 0x7dc16782b89507))) (q (q (w 0x35444b0801304b6 0x84478d8a830ca6 0x3c32541cf0f0092 0x261c4a14f018be6) (w 0x3a047824f0d91b6 0x3c6c23e83010806 0xc0423e8efc9e0b 0x3c8e3ca89449dfb)) (q (w 0x28f46b080ab0e85 0x249c4868b831a82 0x1a6442989391026 0x3c9e38f8d910d06) (w 0x16947a9c1450759 0xc040248f051926 0x3c6c77e8ee900da 0x249c673890c9ecb)))) (q (q (q (w 0x1a6438d802510a6 0x188c31387950556 0x3c9c5b28d910e56 0x4c2f98c131c4a) (w 0x194c7b2837904b6 0x68c10884031dfa 0x3c6c23e8a831e1e 0x2a0e0248f050ba2)) (q (w 0x339e4a18b1f1279 0x1e7c712c19b0129 0xce41df87630cde 0x2b443e44efd909e) (w 0x122782c7d90fa2 0x3b3a76eca831dba 0x19e2787c1471c8e 0x1fa278dc5a506ea))) (q (q (w 0x3b3c3e8801d160e 0x3d2c2e8838104be 0x19ca793cf1b0b3a 0x2a0c024821101d6) (w 0x1ac6e94f659dba 0x97c7678f049ba7 0x100c78d859d0702 0x30cc2ce8f4a9e0b)) (q (w 0x11f41808f049e97 0x1245418edd1e96 0x3c6a782cf650422 0x3d947828ee90986) (w 0x3dda774c0491506 0x100c7a58f271e1e 0x84476e8ee91eca 0x11f6541847d0092))))) (q (q (q (q (w 0x100c1808ad10fb1 0x19443e486430fa2 0x1243278d510852 0x8440248b9b08fa) (w 0x10a47b88f729507 0x1245cd847d01d6 0x28f2075ca830422 0x3992541c6330dee)) (q (w 0x3ac2fa8f0f0dfe 0x1245cd847d0806 0x130c64140eb8422 0x12410880eb0b3e) (w 0x130e3278f6e81d7 0x11f41d4c6ff0751 0x3ae07580491e36 0x399600e86811811))) (q (q (w 0x35cc5b286551c0d 0x4c27c85f30c82 0x25d45d4837904b6 0x1cda261c4030986) (w 0x1f7473286558e76 0x25d4448801292eb 0x324c21484c30bee 0x25dc70444c38806)) (q (w 0xc0410884c31d8e 0x130e075847d0092 0x16940a28bed1dd5 0xc0423e84c31926) (w 0x100c78a80eb0092 0x11f40758f710ba2 0xc0639d8b6e81d7 0x3ac261c7090e6d)))) (q (q (q (w 0x167a075c47d0422 0x3ae23e80eb0752 0x24744768dbf1155 0x3a5c03743a99252) (w 0x2814475447d84a2 0x25de27986f292eb 0x546b9c25106f1 0x1bc20d87049b7f)) (q (w 0x106c168806e9c13 0x39962018ec312ee 0x5475c82cf0de5 0x19cc0a2865b1cca) (w 0x3b0e07583fd0b4a 0x3b1e4bb828106f1 0x19cc2018e811d85 0x303a740c0eb07fa))) (q (q (w 0xb3c23e83791d2e 0x84432d8e65002a 0xa044bb80149ccb 0x1bc607837904a2) (w 0x8447408e65082e 0xff42d28673028a 0x3b1c00a4e6581d6 0xb3423e82949d03)) (q (w 0xabc3204e979d02 0x3a5c7044ec38de6 0x382274bc01b03b2 0x1bca704c9770516) (w 0x3824037828b1d72 0x51432382111d2e 0x399407583fd0b4a 0x5141088e9717da)))))))) (q (q (q (q (q (q (w 0x191c07583fd0b4a 0x3a041324e099cca 0xab423e4e818036 0x3a061bc8e8108fb) (w 0x3a5e00a82d312ed 0x3a5a4a7c32f129d 0x303c1d184c91d86 0x39943238e091d02)) (q (w 0x16940a283fb0422 0x382607583fd0ce6 0x39961288f8b0529 0x249a740c79511ad) (w 0x243448d893915b6 0x3b760fe82b89d8f 0x3ba636387cb1ac1 0x3c52704c73d1c11))) (q (q (w 0xff433985d10806 0x3042775ce0901d6 0x3c163978975156e 0x174478282011c41) (w 0x100c1088e8d1b7e 0x106c03784190cba 0x2e466028b91028a 0x9443828c0f06f1)) (q (w 0x3c0400a821100de 0x3c147464dbf8806 0x105c32e870519fa 0x38247758b911b7e) (w 0x5142e882110806 0x3ac1fe86730b4a 0x36fe15782949723 0x1dcc29280f300bd)))) (q (q (q (w 0x1bf425f815f0eb6 0x27c16c871f0e42 0x364416c82f704ea 0x189c78880251e16) (w 0x77c0fe8f871d02 0x399415c8383181e 0x1bc165826b04a2 0x149c20c841b0cb6)) (q (w 0x17e5b283ef0806 0xb3414a8c0f0e09 0x3b1a292c06f04a2 0x149420b8e098f2a) (w 0x2d9402f86270376 0x3a3a02fc5d10806 0xde41c18c0f146e 0x3df432384030836))) (q (q (w 0x17c32082b30412 0x541fd82110b0a 0x19cc5c885f50bee 0x3ac1fe85a5028a) (w 0x105e78e865c80bf 0x17c78c84190cae 0xfec5c885f7002a 0x17e07583fd0ce6)) (q (w 0x149646781c91171 0x3c8a32bc66504c9 0x2e462e884031e06 0x3a5c0438eb91d85) (w 0xfec5c886470e7a 0x169400c814900d2 0x3ac02f83fd0ce6 0xff402f86731d76))))) (q (q (q (q (w 0x2ddc7474b9181d6 0x8242018703146e 0x3bca51bc65b0c82 0x8b40fe83031b92) (w 0xae40ef82270456 0x109451b8647059e 0x191477c4227826e 0x84420182270832)) (q (w 0x1ac0b48ef507f6 0x524034826702ca 0x19cc02f80190b4a 0xff400a85f50036) (w 0x3c4c5c885f701d6 0xc6202fc2111722 0x1a0c47e416986be 0xff402f859e844f))) (q (q (w 0x1adc4ba405f81d6 0xc0400a422b8e56 0x1bfc02f435f8bee 0x21c3848e9692eb) (w 0x299251bc6510bfe 0x54384870108fa 0x5141088a370be6 0x3ac1fe835f0b4a)) (q (w 0x193c4ba842500da 0x1ac697435f80be 0x644ba842508fb 0xff41af805f0c9e) (w 0x34454435f81d6 0x243446088d71236 0x301c64a88c0801b 0x25d460388d692eb)))) (q (q (q (w 0x28de2dc88e292eb 0xd7c3398e2f00bd 0x5202fc0eb07fa 0x17c2cf435f8be6) (w 0xe0202fc0eb07fa 0x36bc62240eb84aa 0x133c21183fd8b32 0x12602f82110092)) (q (w 0x122211c54100bd 0xdec77c404992a2 0x84420184250c8a 0x173c0bb80490b32) (w 0x84602f84cf0846 0x2172267c17f1731 0x12402f85a90422 0x17e1598dbe8093))) (q (q (w 0x846020803d0acd 0x246a532c28b0571 0x28e446b4b91957a 0x4c76c8cf89a5f) (w 0x2e465c889269b7f 0x3162746c0511e99 0x17c1064e97876a 0x3ae61cc88da80bf)) (q (w 0x12621180491111 0xeb2211c3311c1d 0x204c0ad428f851e 0x56a707c88b10a6) (w 0xbcc443884f101e 0x383e3968a951c1e 0x99275dc9bd0cdd 0x3b0e1bd837f056a)))))) (q (q (q (q (q (w 0x3b662d384c5181e 0x2772707cc431c1d 0x128400a49dd80da 0x128625080849dd7) (w 0x1c84304826b099d 0x65a267c5a9188a 0x15a20cbc0151032 0x37c40cb4ef38796)) (q (w 0x3a1c5dc4ef997d2 0x3c0e0088c249e03 0x36bc782c00b06f5 0x2ae61c18ab89e23) (w 0x31140bb84c50b9d 0x25fc6d7837b0b4e 0x12740374f15828e 0x3c662d0859f028a))) (q (q (w 0x25fa78dc43f0801 0x3c0a76cc1471db2 0x3b9c46b4f239d0e 0x3d3615c80129e4f) (w 0x342a7b2c3cd0025 0xc4c6128bdb0846 0x12844b044239726 0xebc1e884228943)) (q (w 0x3096767897e8847 0x20a7b7c5b91209 0x3dde2ce8f718802 0x108a7c2c4ab0851) (w 0x108e1e783d10022 0x252a7c3cc450b41 0xa1c1bc4e939d26 0x30443568f7e9f13)))) (q (q (q (w 0xdfa608c72f0e56 0x4dc4e14f8d8ce2 0x6060c0811c9f1f 0x3e461c782db06d1) (w 0x169a0c0c18b0301 0x11cc2b14f9382d6 0x36c1814f958ad2 0x3e66080803c9f2f)) (q (w 0xcce1908f970665 0x226a596cb2d11e9 0x47244dc343068a 0x2a442cf4f9781d2) (w 0x2352548ca3b0b52 0x14bc17e4f9b930e 0x381c1cc81c90a5f 0x235c460891b1a5e))) (q (q (w 0x1a0c55c4f9d96ca 0xebc5b2806314f2 0x3e747cd86b71c1e 0x15ac2b040639886) (w 0x3e762e88a909573 0x3e6c7cfc6b70e56 0x254c67089269f43 0x57c2a389730ad6)) (q (w 0x16a420182fd0176 0x343c71583990392 0x34bc7038d4f077e 0x204c49c88d71182) (w 0x18c7d0888b10a6 0x383c6218b650cb6 0x139c0c68cc880c7 0x1cac3178d530e5a))))) (q (q (q (q (w 0x1d5617687549c1f 0x1e447038b4114f2 0x174455c4fa18d06 0x2ae6395862f084e) (w 0x20747d1c7af008d 0x5843dc4fa580b6 0x353c179827b0976 0x1e5451d8a79080e)) (q (w 0x138c70b42f39682 0x1afc1c4824a9f4f 0x1efc7d389890cda 0x5843af805b0f3a) (w 0x29e413d81bf0976 0x221c5a087951476 0x183a7d4c683101e 0x3eb66468fab8336))) (q (q (w 0x3ea65b285851f51 0x71c25d81611975 0x2d043ca8a3b14f2 0x3ea4407884f110e) (w 0x383a7cfcf9f117e 0x204c429888b0e52 0x222c5794e0f9236 0x27046d2881310a6)) (q (w 0x104c34b862295e7 0x34547078af29f53 0x2bce48d8fa91a9e 0x38062e18e010e41) (w 0x2d94460870315e5 0x18e7cf893900c6 0x162579cda51bbd 0x66c30542838506)))) (q (q (q (w 0x383e4b985090b7e 0x2bbe2018aef0091 0x254c2848c6f0c19 0x3ebe02d89730f8a) (w 0x3ebc58dc5bd1635 0x116c7d8cd151702 0x27ac40988531116 0x18c49c872b0d86)) (q (w 0x196c3678f9f1182 0x367e1d08d9e80c7 0x32e27cfc49f09a9 0x3ed64358fb3867a) (w 0x3ede01c80370c65 0x38a634b8e2905f1 0x1ba7dcc39d1c7d 0x12fc3114fbb84b2))) (q (q (w 0x3efe6078c829f7b 0x79e0f386c312f1 0x3f062df839d0e41 0x17842f1895312e6) (w 0x18447db89a11f87 0x3f1668a8e2903ce 0x11e41084fc79a76 0x158c221843f020e)) (q (w 0x14243074fc98ac2 0x3f363e081591f97 0x28fc6a786991f85 0x20bc43388b91c52) (w 0x7e3cfc70fde 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696116740),(5,999919526484476058),(6,579420018833505913784975048760),(7,3209985700643312181268),(8,13825851539),(9,13825851555),(10,13826023598),(14,1080970574069645424),(15,71637525624150771287539875),(16,145140366901257),(20,9408713264989821378611),(21,1148594558451811162241908863297452767048679428),(22,6107619398),(23,8633913988394261430325),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,11953868503918762827842),(36,129758010237125),(38,11275534473),(39,13423018121),(40,13423149193),(44,94569476980901),(45,15089778950057228369924),(46,855785096552456355),(47,584377218714082317750443999394),(48,18610733552688431046819396696963940356),(49,42208019500510614272180448061062897785),(50,1941557),(51,188186834760201105790816354310),(55,13691617436),(62,14942214005766452543494),(63,8523669583),(64,968374537346662553),(65,106664373272722),(66,113812473921682),(68,3800470662737129971748),(69,1148520721666203814),(74,91882494631631095138156576),(75,113261778681964),(76,193141617416390632146481496068),(77,32989040255012),(83,1270064574820999191),(86,10404224894390134603803),(98,54832805016591036930521666209578516547),(101,4899495972),(102,10182836931263069331474),(103,10182981046451145187346),(104,10182981059645553156114),(111,3691421732),(112,810733705035423890),(113,954848893111279762),(114,954862087519248530),(115,954862087519273109),(117,855786745148760218),(118,59379802611780),(125,10256632915856673923090),(126,10256777031044749778962),(127,10256777044239291965458),(132,100065759912082),(133,117657945956498),(134,117659959230615),(135,117659959222418),(137,252230718942634004),(138,13825851559),(140,129758144192675),(141,4464440851152175808532),(144,855784545655660693),(146,9371981919625544007806),(150,1582216134408617655570929517903876),(156,104465885880343),(159,6107602964),(165,7248511029),(167,1270046982970499095),(168,2039860),(173,38385682421260333545996292),(177,14757773576731113988114),(180,74960411403112717592232086),(182,534854176828936405283429826696),(192,427872753006354440),(193,139650057699387),(200,32989107314727),(203,8486502191234996043950),(204,13825990823),(207,1319068),(208,1319064),(215,1342132618984276011),(222,7315496992),(230,10773132750418941878306),(235,94569275629730),(236,98967322140834),(237,98967590576290),(238,98967590600869),(243,69825900961833),(248,9150409311109021220904),(249,10847144907794660253730),(250,62129789821001),(261,819750800968704162),(262,1035923583082487970),(263,1035927981128999074),(264,8191327264457073377426),(265,1035927981531652258),(267,279253966779727917),(268,132506654793897),(269,12628761323979081256974991411682344964),(275,128655343591482),(277,1053942376886493278),(280,65289669010055928265121957),(281,596758434119163686108693807280),(283,101716705083529),(294,737844302162181460226912567322),(299,129758144077987),(302,129206442090659),(311,1342130966160039973),(313,14462675240287337824262),(314,252231819259592726),(316,8670969634721742938284),(321,11476992165),(322,7010614031155620708506),(327,103915929772188),(336,1342104577746755623),(337,17115291237435968183102322621240442884),(351,15503835310),(355,117658147291287),(356,11216124826914795126824),(361,97318457409704),(362,131954214576300),(363,131953275027624),(377,69517920582777691124662276),(380,7248601156),(383,127558852616366),(384,1148554810351902895),(392,62128715800601),(393,126457663045734),(405,69822679687203),(409,465520467574573498580266328121),(413,382835108740407321),(431,1004423127856865454),(433,1148531167496429731),(438,753681),(453,847518162059437576351500300422174919658356740),(454,418867204697006109),(458,3136275286093304504340),(459,100065961246871),(467,12685099188),(468,72543445338204484932599902),(469,69825095983126),(481,118479416146543790858043398),(483,69826572116015),(484,571987942693027871),(485,126457461932231),(500,7158066364011812626526),(507,102266125508775),(510,8228243272802927886523),(515,69826169856070),(518,46734747738185),(519,46732801359897),(522,12027736546106405347394),(523,74962256302728109610287279),(527,112163609419970),(528,116561655931074),(529,631424381922790167652928487592),(530,116561924391109),(532,990912328102273171),(537,409875400551030809),(540,12027664488512367419458),(541,127008023060649),(542,9187383865151929393302),(552,963883583378350274),(553,1035941177416278210),(554,1035945575462789314),(555,1035945575865450695),(556,1035945575865442501),(558,8523751527),(562,62129789821002),(572,129758144348323),(574,8117553793464096211090),(592,9408830389920308936850),(596,119860459299015),(608,16107839691),(609,140204444557502),(615,36724365758652369890631842208868777988),(626,172882053737965714429857608114666477846534),(641,6308864073),(642,59927142178848),(644,12396716465226540220488),(647,114912791199944),(648,131955422773452),(656,14647124667723489001476),(657,130306960498860),(658,954862088324022309),(662,46734814511125),(663,28110661563314022331621412),(677,14462751801482010001480),(700,544968543952085028),(714,64382716206256697879199880),(728,45),(731,34088551882790),(740,14832845012),(741,112161730027669),(742,270246767524896803),(754,56630956449871),(757,69825901322319),(759,2271830445472209030954462866440196),(769,572019281995685929),(790,136905372786886),(810,140204444623038),(811,8634116666873188016290),(816,1067481768373346498),(818,127006881996971),(823,569483248557709473859642834972),(834,7181344845),(847,16108069098),(848,129205368479919),(869,698225990808482368784529850389),(870,7248076835),(873,876635),(874,5839167565),(902,1941589),(914,69826371084375),(929,14351864145614343290884),(930,382838407678042137),(931,14499438098204019703812),(932,1769969080590188548),(933,14794631044877875544068),(934,15089787958356128956422),(935,8855274923878597517424),(937,3252489),(938,17946565797521744026127546047703154692),(939,14315015698961427202052),(940,995399983804268701),(941,14610163604140780027908),(942,14794640053176776130566),(943,14942204997467551956996),(944,3186967),(945,14351918195407746891782),(946,1582216129875072045039775274549252),(947,14610172612439680614406),(948,2089303612203088261587729672962052),(949,3186987),(950,696325),(952,3219733),(953,3252501),(955,3219749),(957,3252503),(959,3186971),(960,3219739),(962,119989023840512291612180484),(963,3219755),(964,3252517),(965,12819267636),(966,3350821),(967,3219787),(968,7181082669),(969,3252519),(970,15435915332),(971,3285319),(972,106663500726277),(973,17614096474918247351157474233877225490),(978,572004985123258393),(979,106663500726289),(981,14631469164),(982,3252549),(984,3187015),(986,3252551),(987,77077249216676666681966646),(988,1927017100693637863179502787624964),(989,3187019),(990,132507057873052),(995,873800593164091450),(996,873790697559441448),(997,3187055),(998,4464621005034888495108),(1000,1035934577795940454),(1003,113261375848472),(1004,873797294629208116),(1005,900826588974825544),(1006,1053948976305422442),(1007,127006613454994),(1008,12080996517),(1010,72845197051658138817970329),(1011,972895730032459922),(1012,1144020968852832382),(1013,1245189),(1014,1058468522811416789),(1016,8191345281054069194898),(1018,132506923384988),(1019,188421),(1020,8486331036854419472534),(1022,9371950409822120460434),(1024,129205368479907),(1026,1085496715363246236),(1028,69823546725023656499798166),(1030,1116999371088609400),(1032,77078208559971686550274263),(1034,8523364145387386814631),(1036,13825851543),(1038,51682885541955),(1040,2292105426830165765949484571869188),(1042,70124745022643199228035208),(1043,873798394140835894),(1044,954869784503271508),(1046,963876983758012502),(1048,88255385108873683681992741),(1050,851279295821291666),(1052,8634067138823836876949),(1054,32988570394649),(1056,15772237997),(1058,1058466322244468931),(1060,508939747201572905),(1062,3959857193),(1064,56630352207925),(1066,32439351549993),(1068,131957167587530),(1070,16108044380),(1072,112712425365650),(1074,16107782253),(1076,70125667485961969869537416),(1078,3210012722792375951385),(1080,999917878962151625),(1082,140754602614959),(1084,7969898764534040240278),(1086,855785096552505513),(1088,121510263562396),(1090,119860593279066),(1092,122060489261253),(1094,8670969635271498817722),(1096,855787295844196515),(1098,999919527357005970),(1100,6715425583126140092470),(1101,92369178271801),(1103,100065759666233),(1190,100067638714425),(1191,100066833408057),(1192,129758144274627),(1193,14462598659850004201478),(1194,8855337936885958631509),(1195,2089281327771555914135819929124868),(1196,986402131136774339),(1197,1040453574143418569),(1198,884789),(1199,925749),(1200,1148538865957069002),(1201,1148547112361484495),(1202,837761893560393765),(1203,959353042628690067),(1204,8707921675158453280930),(1205,1541626551262151142884897198227460),(1206,1062978719374139562),(1207,490946789235949621),(1208,62129588461606),(1209,14499483139698522718212),(1210,1053941280126369860),(1211,9445818463006825767088),(1212,7382818854),(1213,3800308533151081578537),(1214,3210012722792375926809),(1215,999920078253678739),(1216,2089303614319446410256819423412228),(1217,1067474072664383642),(1218,140204444623070),(1219,876597),(1220,7382851658),(1221,129206173786275),(1222,463901551501918253),(1223,53881774612516),(1224,32439351549988),(1225,1121523315238314150),(1226,1121496924677259414),(1227,968391031363518614),(1228,463924643528065103),(1229,1040449725718405270),(1230,98959805005829),(1231,6912770084),(1232,843781),(1233,495452590436900937),(1234,745532),(1235,1148538315932745878),(1236,69826572509246),(1237,824258248953872534),(1238,8523571262),(1239,837769598329880628),(1240,14966317118),(1241,8523489359),(1242,1058467972921286810),(1243,1058466323385409690),(1244,753723),(1245,5839167493),(1246,69824827506767),(1247,7584145444),(1248,8523472958),(1249,74960263815616336570581018),(1250,8523472928),(1251,102265051635863),(1252,131953878474810),(1253,828762948092846230),(1254,131953475821620),(1255,9372026979812684349614),(1256,1080990366889836646),(1257,1040432131384615062),(1258,127558852731081),(1259,140754602877135),(1260,8523538494),(1261,1148521271623344282),(1262,14832795821),(1263,1053963822665654466),(1264,6912786470),(1265,60480052453449),(1266,69825095778335),(1267,1884165),(1268,8523571255),(1269,69825901346895),(1270,986392784549527699),(1271,999919527357014163),(1272,925788),(1273,102266796671027),(1274,50583642497050),(1275,128654940799028),(1276,279255616047169562),(1277,12818833495),(1278,1080992565509718068),(1279,925755),(1280,495452590436966473),(1281,508965588677877833),(1282,8523595831),(1283,745525),(1284,1040432681274646678),(1285,14361993221),(1286,8523538487),(1287,14227791877),(1288,8523726903),(1289,132506654941350),(1290,499933647257067552),(1291,15704367109),(1292,50583642497056),(1293,15503769639),(1294,1040449724912951449),(1295,968391031161823382),(1296,50583239729188),(1297,127558852665545),(1298,999917328803635350),(1299,1053942376886517823),(1300,127558852731075),(1301,127558852731087),(1302,127558852403363),(1303,70126220762173494508462216),(1304,2576143350272859703850055873200134),(1305,59380205264969),(1306,71032472540147332377280711),(1307,116560447119414),(1308,753717),(1309,876636),(1310,463922444504809545),(1311,884821),(1312,876629),(1313,1040427732599865507),(1314,76774611775747709710598226),(1315,414379000178581529),(1316,837768495261007924),(1317,586854611093760847591421329563),(1318,1541606744826354489052078899593220),(1319,1040442028197167250),(1320,140200551809076),(1321,62129588314185),(1322,884741),(1323,66524413337636),(1324,30788003479560),(1325,122060220710935),(1326,9150512904349838327976),(1327,6308888601),(1328,62129789829193),(1329,3209985700644520247321),(1330,7010614024558081294502),(1331,30789882757156),(1332,75263602169766953224446100),(1333,7896017163163164786740),(1334,77682376290325531360313508),(1335,100616455241791),(1336,7584178244),(1337,571987942692929558),(1338,53881573171255),(1339,1121528813870375103),(1340,876604),(1341,8523538463),(1342,1724210337328127398455371941068804),(1343,7248453692),(1344,3800470679781305147433),(1345,3800452665382795788326),(1346,3209999211993493815321),(1347,7181402172),(1348,117571246064808974679588868),(1349,6577299529),(1350,69826169856038),(1351,76775276011683138864168998),(1352,122060488425579),(1353,11216124833512066236456),(1354,8634112153374935605300),(1355,8523726935),(1356,127558852468911),(1357,34088820342809),(1358,427893096052129848),(1359,8523571259),(1360,70730351788226115544473747),(1361,70730351792736862132076738),(1362,8855491096660711178348),(1363,1044962120432017571),(1364,127006882062499),(1365,53881908928562),(1366,51682415468569),(1367,50583374045204),(1368,1121496923871953046),(1369,9187514495933093601479),(1370,12818833502),(1371,69826572542046),(1372,64987622022555069882097762),(1373,50033618231376),(1374,50583374045252),(1375,5704925252),(1376,50583239802953),(1377,62129789829161),(1378,6641602579141110317219),(1379,51682885672982),(1380,6308986905),(1381,30789882642461),(1382,109407715909717),(1383,6789226069122697846866),(1384,56629412667433),(1385,270246767524913172),(1386,1548380),(1387,97318457401512),(1388,1144046262183952436),(1389,463922444504834121),(1390,60480052191267),(1391,8523595807),(1392,65289927183393321821347976),(1393,1040415),(1394,270246767524986921),(1395,62128715956297),(1396,495452590436704297),(1397,1144016572014460980),(1398,128654940790836),(1399,128107803091042),(1400,65289890294415920855195784),(1401,21103218631043467917922916497484726276),(1402,8043600154838470156311),(1403,59380540547113),(1404,9150544428997608276117),(1405,8523538517),(1406,968391031162069145),(1407,7896107292886314451095),(1408,1810540),(1409,62129588461638),(1410,14027415752),(1411,69826572509278),(1412,6174498869),(1413,2576140874694754405648567940202500),(1414,265741518428782618),(1415,986391685037899933),(1416,7248502861),(1417,16108044477),(1418,999919528363860122),(1419,1941596),(1420,1810485),(1421,77),(1422,70730351788226115544768659),(1423,69826169856094),(1424,69825163124761),(1425,6174670873),(1426,62128581582873),(1427,463918596079820822),(1428,140210792108072183817460617516317384163332),(1429,7584178212),(1430,954865384107655252),(1431,127558852354211),(1432,8523400182980968636591),(1433,7637866384454172639403),(1434,14646948997100780822546),(1435,12818833518),(1436,46734613487686),(1437,62128111820870),(1438,860289794953273506),(1439,62129319878729),(1440,876580),(1441,7584202832),(1442,2285845),(1443,544969643463712790),(1444,6308986909),(1445,164713781164942721221413779886719528648708),(1446,113262181335098),(1447,50583374045257),(1448,8855473096557598195780),(1449,1810491),(1450,62129655382057),(1451,1148520721598955670),(1452,270248416993779748),(1453,17114579007),(1454,1582161660512826952449269436645382),(1455,140204377506014),(1456,52230963560504),(1457,128656686538949),(1458,15705358435),(1459,9408956492909703970936),(1460,1906727261937892175623328725254148),(1461,50583642480713),(1462,9445818460806795616425),(1463,140754602647727),(1464,265743168031834150),(1465,59380540809289),(1466,130306155331784),(1467,128655343566909),(1468,62129789821008),(1469,62129588461641),(1470,6107603004),(1471,69824827285535),(1472,770077),(1473,463922444504735766),(1474,1040435979876753577),(1475,97926976263849039387459588),(1476,2287648496959042740265),(1477,981901272838471763),(1478,131955623305300),(1479,1058459725174702275),(1480,8634040113371674280004),(1481,113261912899638),(1482,140202431144126),(1483,743126927623495730),(1484,15620295112913981012012008994230026244),(1485,1058450378654703779),(1486,8523726939),(1487,69826169856091),(1488,9445854480257496055977),(1489,986391685037899923),(1490,884827),(1491,1153058407294771353),(1492,855787295844130979),(1493,6107398173),(1494,127558852403369),(1495,9150666051478663528614),(1496,116560313409685),(1497,981891382267494493),(1498,423386197420040217),(1499,104466155388989),(1500,1058450378654703791),(1501,252231819058356271),(1502,1703910595355922394420617379184644),(1503,968356391780466759),(1504,837769594772381754),(1505,884813),(1506,14124589081769318474011136740628152324),(1507,14631469149),(1508,9150666053125850693752),(1509,56630151028744),(1510,121508518387863),(1511,8523309087),(1512,8523276319),(1513,972894630654935093),(1514,6174449693),(1515,434205),(1516,1049443179064270998),(1517,927837192025423912),(1518,132506654728361),(1519,963886874597425235),(1520,7010605017908716609702),(1521,8744815157811736830106),(1522,8191322753161133211794),(1523,9408897943914786971846),(1524,129758144454863),(1525,8670969634721742831763),(1526,112712626897052),(1527,121510263496884),(1528,34088887427097),(1529,129758144110765),(1530,8633891473697612832933),(1531,4169229903826390220804),(1532,100066833662009),(1533,18611098715296109563894988303579086852),(1534,65289853509026811628535944),(1535,1157557611157856458),(1536,1067454278904684692),(1537,8855473085561676226654),(1538,16108044397),(1539,7248633924),(1540,8633950013894020661316),(1541,102266796236894),(1542,876603),(1543,112162871140533),(1544,9372026979811073187934),(1545,139653681233988),(1546,4169450608248899780682),(1547,8855491097757471195190),(1548,139653681234029),(1549,8523595835),(1550,1035950524204638402),(1551,21103583754033739709358545163446697988),(1552,132506654941382),(1553,140202632241327),(1554,990912327095533715),(1555,127006881996963),(1556,128655075156022),(1557,968378385771602073),(1558,1053948976305422396),(1559,70729023113665776215015450),(1560,103915929772194),(1561,1062978718233223331),(1562,34088820342832),(1563,8560293671679284551816),(1564,1148536115567116438),(1565,1062978718233125037),(1566,279255616248537126),(1567,139652608213087),(1568,819754099503210553),(1569,98967321780281),(1570,121510733455532),(1571,59927544922157),(1572,981902378591313972),(1573,1085495069048905919),(1574,126458065084500),(1575,5704925261),(1576,1237808428613900994150928904167164654137769990),(1577,58830784667689),(1578,53881573171253),(1579,770065),(1580,1144016572148334655),(1581,3468397758508429402131),(1582,8560329688378923827346),(1583,140202632241335),(1584,50583239802947),(1585,7181320242),(1586,8523538491),(1587,21103076649220553042591711637287256068),(1588,127558852657326),(1589,508940846713184297),(1590,1085494517682479270),(1591,8523096095),(1592,745501),(1593,70730646904592900950057044),(1594,873797844385022036),(1595,968378385838825625),(1596,14026522716),(1597,102266795696182),(1598,999917878961954969),(1599,999917329071923353),(1600,328793561875292182),(1601,8670956115124821655739),(1602,963862687354896441),(1603,6107603017),(1604,77076917049169904550592658),(1605,14351949740946371952644),(1606,14499559723433250127876),(1607,925787),(1608,15839617067),(1609,128657827389637),(1610,59378191736873),(1611,544968544220520489),(1612,7584202829),(1613,9371986425973413568675),(1614,574473699433001613256558190728),(1615,65289669010057028514939032),(1616,6308929565),(1617,34088887451679),(1618,32439351549983),(1619,128657222557782),(1620,59379332751396),(1621,8523579471),(1622,409874300838428698),(1623,140202431078590),(1624,117572721930475793989894150),(1625,8892393620597372215465),(1626,6107390005),(1627,499930348118155300),(1628,30789882683409),(1629,2576130967244730079436896624230404),(1630,1148544910922014895),(1631,1144031967324389459),(1632,34088820318233),(1633,963885232645791938),(1634,127558852616375),(1635,115708965659177771275718529090860410257412),(1636,1724197948860790897544003651158020),(1637,128656282812476),(1638,69824827531286),(1639,127008023060646),(1640,1058467972988494019),(1641,855784546662473897),(1642,132506655056073),(1643,46734143701000),(1644,9372026982009962094644),(1645,128654940856372),(1646,5704736821),(1647,10256777044239291965461),(1648,69825901289551),(1649,10441199443482421362692),(1650,14315164335341316472836),(1651,9150639029325103300702),(1652,51682885197843),(1653,12629004730224578821920678820347691012),(1654,572008835897221152),(1655,8523395679380871372950),(1656,10182981050299704344597),(1657,51682885148691),(1658,118478235595455469220659206),(1659,84023812842954239150112792),(1660,117661570023510),(1661,1040449724778660002),(1662,1040435979809628329),(1663,283757564930498568),(1664,47834058006536),(1665,409875400349900825),(1666,66498779238544706291056787),(1667,129758144454851),(1668,696379),(1669,113261778681908),(1670,114912791191752),(1671,434221),(1672,483373),(1673,34088820293677),(1674,6912581673),(1675,1541591888941272553707278082113540),(1676,9445818460806795608232),(1677,98966449619093),(1678,999917328065290387),(1679,15839617099),(1680,30789882683399),(1681,127006882062511),(1682,6308864032),(1683,62128715800605),(1684,139651802579070),(1685,14647093112288856678418),(1686,128106796474565),(1687,128654940913756),(1688,127008023011494),(1689,51682885673030),(1690,972878684850667656),(1691,279798931323641768027426439172),(1692,62129655504975),(1693,1736721),(1694,10256777031044749778965),(1695,6308470805),(1696,51682885574723),(1697,50583642480708),(1698,12064512921968861904900),(1699,22971214066318568870453252),(1700,69521130735124713849782326),(1701,66524413337641),(1702,8523364145387923792055),(1703,8523669551),(1704,13624737989),(1705,60480052076579),(1706,1040449724778561682),(1707,999917328266616985),(1708,34088082022425),(1709,925781),(1710,7583793197),(1711,7583785005),(1712,14315096779698712215556),(1713,11990725945674023698436),(1714,483357),(1715,495452590168531014),(1716,1148531167764930743),(1717,118479416146543789985628166),(1718,5839142919),(1719,69826572173359),(1720,5503361059),(1721,855787295844196525),(1722,7822320263809011974215),(1723,855784546259771542),(1724,117661368910023),(1725,11215872627534551384089),(1726,1663350721258835474842090330963972),(1727,572004986935042073),(1728,5638722814242337950353095494139922),(1729,1751949734949642263),(1730,7583957040),(1731,118478825850722435089956870),(1732,131952670515240),(1733,83418980863148113956872210),(1734,423388948615307290),(1735,69826371084367),(1736,13422329873),(1737,1764775157139967436087975380828164),(1738,925741),(1739,999917329072120009),(1740,544969643463589910),(1741,6107619350),(1742,14351828114618972332050),(1743,5704687645),(1744,140202162643134),(1745,265743167897616404),(1746,696349),(1747,1040440378393026711),(1748,1148521271623344298),(1749,445889352217042980),(1750,572008835561701407),(1751,104466155413658),(1752,990912328102273181),(1753,1148540514955804839),(1754,981902372685652036),(1755,15906717853),(1756,1053963273782206618),(1757,753709),(1758,481941791554527273),(1759,529902417483514685366440001604),(1760,696380),(1761,1080970574069645421),(1762,1724175665335251888982071854546948),(1763,29139809910792),(1764,117659959255191),(1765,69825095983159),(1766,139650796011687),(1767,8080592741425252483229),(1768,8892389109849510027434),(1769,132506923524301),(1770,1751954682080706564),(1771,1085496717510803612),(1772,129207449002186),(1773,6789090952341407989793),(1774,986391134141128853),(1775,21103076649220552562976365720838914052),(1776,59380205002793),(1777,986400481130938523),(1778,490942942623186994),(1779,28110661563311823107014692),(1780,50583239802930),(1781,571987942693027878),(1782,16108044341),(1783,47834460635158),(1784,129758144192687),(1785,571987942693027887),(1786,30789882757140),(1787,7248240693),(1788,884795),(1789,140754602909903),(1790,8523726927),(1791,8523751503),(1792,5839167517),(1793,391859900986621981),(1794,101553901346193908850819104),(1795,8634112153377686962244),(1796,70730646913616595026427972),(1797,8006855319020033466514),(1798,140754602647735),(1799,65305140459887800652382482131455180804),(1800,423386199232012319),(1801,12396716471273719922713),(1802,1080992567791370308),(1803,12175256455500821782597),(1804,12175351037690066329669),(1805,7248453709),(1806,696397),(1807,6936818014670272815186),(1808,127008559980710),(1809,1040435979809579158),(1810,91882494631631095138156573),(1811,1148540515224412334),(1812,843853),(1813,5167816745),(1814,1144031967324389444),(1815,16712073450),(1816,1810492),(1817,1810621),(1818,75264229494189392565485730),(1819,1144050659156230239),(1820,1044962120431952041),(1821,8855473093253559672903),(1822,5839167556),(1823,34088887451677),(1824,1144046261109653599),(1825,579413671530262612657850040474),(1826,9371756729744812286055),(1827,1148547110146531482),(1828,129206173786287),(1829,53881774465043),(1830,9372026979810939306110),(1831,696373),(1832,1035945570563047519),(1833,495452590437032015),(1834,1058450378587496602),(1835,32439284441110),(1836,6107602997),(1837,139652943757487),(1838,1040444776170946723),(1839,17114316895),(1840,628948502250182894058537844904),(1841,1582216129875072058550574156660740),(1842,4787225603951014456996153972334761),(1843,1053968768722862148),(1844,12483518613),(1845,1144030862041038916),(1846,1049460773398061253),(1847,963886880972759098),(1848,1053968770869780564),(1849,1080981572541087827),(1850,8855274923877523652670),(1851,72544183289049822015160372),(1852,1144046262184001594),(1853,70729318594896708802592836),(1854,139651869827258),(1855,34088820318234),(1856,1053968768722042932),(1857,131957099610180),(1858,9371999958213175083134),(1859,129758144225455),(1860,9372026979813220671550),(1861,1148531167496462499),(1862,5030532812734094794273749453684884),(1863,74962034712087604405026876),(1864,9408843900718385979579),(1865,1144050657008746559),(1866,139653681233973),(1867,1144016572147818555),(1868,128657088397405),(1869,113812272791734),(1870,1144050660901961848),(1871,9371999958215322828926),(1872,16108044348),(1873,136351656124469),(1874,9372026982012110307454),(1875,131957100691524),(1876,9371900854832117121108),(1877,128656686301252),(1878,1080992565913092188),(1879,9187478466035421986971),(1880,9371950410921632088210),(1881,584364524697841972512619298978),(1882,106663500767381),(1883,963883583378350277),(1884,136351522422845),(1885,38217880997402060284530815499711528988),(1886,968387732694122642),(1887,972895730837864610),(1888,8228234263954540052654),(1889,8633923006041897058458),(1890,837768498012176421),(1891,70730646913616595026526302),(1892,117111814209588),(1893,628948502065701954619470053552),(1894,9372026982013318267006),(1895,8228238769201555554451),(1896,1144016572014461054),(1897,1062978719642788059),(1898,117660227461230),(1899,8191340768108928786603),(1900,579423041849062757504434585747),(1901,129758144192685),(1902,7010587003510207103145),(1903,8707723493685574607012),(1904,8707921659766834159771),(1905,1148538315999994054),(1906,140754602909911),(1907,579425458335557315676288254005),(1908,152464945569209933507054428774230420226052),(1909,120410147938478),(1910,8707921661966058643602),(1911,1080992568865448047),(1912,15704997980),(1913,8486502191234794717334),(1914,990912328102264981),(1915,15705210940),(1916,584378731421104042651023900859),(1917,7896134309536813359259),(1918,172118034830680989650301610536262697911851453956554768),(1919,927843789497925787),(1920,1062978717293699247),(1921,136353267695736),(1922,8191340761511590461594),(1923,8892186423676082929830),(1924,140211955081156445484528077969202564087812),(1925,128655074820150),(1926,136355146793080),(1927,77077691974570931257827475),(1928,999919526551707802),(1929,140204377505982),(1930,999919526551707795),(1931,1080963974650716214),(1932,8191345281054673428652),(1933,968384984049549507),(1934,127006881996969),(1935,7896062248093545185435),(1936,7896062248093947863195),(1937,9150648039278439293048),(1938,1040444776909389970),(1939,579425458335611392959630000184),(1940,64382716188242299369717896),(1941,779216205366214819),(1942,129758144094381),(1943,1080962874132365371),(1944,1080966177230815324),(1945,788223404620939427),(1946,46734747664413),(1947,71031550027285117208395922),(1948,954863182198333499),(1949,8486340043501166444638),(1950,1080963973643755579),(1951,117661972013142),(1952,9150620990741029388408),(1953,66195846798365096429199515),(1954,4787230564476547950081058637365403),(1955,69521130789177803707940946),(1956,855784546259722390),(1957,71335294331400890976002211),(1958,7600914339065968771235),(1959,1062978718367342748),(1960,71335294313379346580201619),(1961,8080525187430774833307),(1962,1144013269855313977),(1963,963872583362273338),(1964,1058459173271142563),(1965,1035930177400258623),(1966,116560715554874),(1967,106663500800151),(1968,927845989192491182),(1969,1053959974776815684),(1970,927846539149631651),(1971,12483723325),(1972,12483723356),(1973,7822239234750920949819),(1974,126458065109085),(1975,116561655078984),(1976,7453376426268763111570),(1977,9372026979811878781074),(1978,21103583714416332946942206356913963012),(1979,552187453515696958486411960466),(1980,131955623329885),(1981,50583239688221),(1982,1053958873789456554),(1983,1035927978377003071),(1984,927844339857784995),(1985,69826169856087),(1986,579422437386238531228627591315),(1987,999919528095088794),(1988,1067457577909444781),(1989,70426939548029912150778021),(1990,8744815148463807750298),(1991,74960263815635581916397628),(1992,34088820318250),(1993,999920628009615517),(1994,1049460773398061206),(1995,680074332206211080),(1996,873798943896707223),(1997,126455917666406),(1998,120403906093151),(1999,71335294317890093301997764),(2000,38884584276626822141839201893320097796),(2001,15052921508301967499330),(2002,15620193728105178049105099686127206404),(2003,12175278980096028401733),(2004,6577365069),(2005,6174670877),(2006,118780098083942008430395396),(2007,1416249782227086316529644372479594900614070276),(2008,172882053677098673741832679852437097463812),(2009,66524010586129),(2010,98964167008273),(2011,6913015815),(2012,4161208349),(2013,1058458075168858268),(2014,53882311516228),(2015,8670956115124821647541),(2016,29),(2017,314465484770814726244317315076),(2018,572013783900561424),(2019,954855488502947935),(2020,71335294326895643759026359),(2021,101553901332675413387313184),(2022,960675323802956535058378760221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466443 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221c3b18fcd0cdd 0x57453e4fcd909e 0x6fc31085370a62 0xa74153821c94fb) (w 0x229a10eccb70e5a 0xcc41a388e91aae 0x1a647e68a7d043a 0x17842f187210d2e)) (q (w 0x24642dc8e51147e 0x221c427880f117e 0x196c22d86cf1f8e 0x12d417c429d8ba2) (w 0xa9e0ce81bd0c1e 0x19da53ece2915e5 0x32de73086f3055a 0x254c3b187c11c1d))) (q (q (w 0x38a44f5872f077e 0x3edc0f38c570b62 0x196c22d86cf1342 0x14226abc611053a) (w 0x35946334e0f8f82 0x27ac34c8fae9f8f 0x2e047148a3f1a9e 0x1fbc41788671172)) (q (w 0x196c22d86cf1aae 0xa2c1694d57853a 0x3f363798675055a 0x142420984b90c45) (w 0x181c63787630f82 0x136c31747c18c12 0x3f460088bda9f9f 0x25bc0e4852f0c4d)))) (q (q (q (w 0x303c38f872111aa 0x1cbc1d78c830706 0x14be1a18c1b11f6 0x3f4e34c82ab1f5d) (w 0x3f4a297c52f1231 0x28fc395872f1956 0x12426a85a91702 0x12b434d849f0a1a)) (q (w 0x221c22d86cf0a5e 0x22fc48c880f109e 0x18c32d829d1aae 0x14be76d8c44853b) (w 0x9e412b815b0fb1 0x1c0c2978cd112fe 0x355e031829d0ba2 0xfac60783af1905))) (q (q (w 0x3f1404780911f6a 0xfaa7e2c34300c6 0x232a7e9c08f0122 0x3f4c381818302b6) (w 0xd0c3088fb71342 0x1ca455c8ed49fab 0x196c14e8fc51faa 0x353c7e14ab98c22)) (q (w 0x1fbc76ace290b62 0x2ae655c8867105e 0x143420e85c509a9 0x23527e2c69b093e) (w 0x3f0c6418e2b181e 0x221c6ab83af077a 0x16c41a1880f109e 0xa747e28ab9117e))))) (q (q (q (q (w 0x2d826abc65b00c6 0x355c47d8f5b0712 0x3f1455c88bf0686 0x355e32d8063053a) (w 0x3e1c2e58e6d0a8d 0x15ac6ab869d188a 0x3f142e88ab91ca2 0x172e32d8063053a)) (q (w 0x31143908259176d 0x3edc7d84ab98b52 0x1b0436189a11f6a 0x184422d87030e56) (w 0x355e5eb8764976f 0x56c71483bf0b62 0x1cac45886c10d86 0x20bc43387031886))) (q (q (w 0x172c3f7cbb70fde 0x2ede367865b053a 0x2ec2a384811f99 0x2ae41cc82fd1906) (w 0xcf439783af0e7a 0x60c46a88fb0392 0x1245db88bf0e06 0x196c031829d1f8a)) (q (w 0x378445a40638b96 0x1fbe3f7865a8903 0x1c0c3f7895d11a9 0x1b3c2e580630cfa) (w 0x129c78d4063853a 0x172e6228278853b 0x173c12b897f1019 0x254c4b9814d00de)))) (q (q (q (w 0x224c42d881b0d86 0x24023f7cfbf166e 0x3ea43f78b379372 0x16e42f085e3053a) (w 0x247c02486111c6e 0x20323f7c5d11a2a 0x2cdc5dbcc33028e 0x16a471b829d0b4e)) (q (w 0x1fbc24f850d09aa 0x182a14ec0490ba2 0x182e4a98509032a 0x127c286873d196d) (w 0x1fbe55a8fbf00da 0x1fbc59bcd091201 0x196c48f88c5053a 0x11a14ec063127a))) (q (q (w 0x142455647ef903a 0x10dc3174aad92a6 0x1f145564c338d82 0xa72556c05b12e6) (w 0x26c477429d8e06 0x2bce1de8af28137 0x26dc1c0825f0021 0xa743824cb7828e)) (q (w 0x17cc6f88f029cdb 0x19da78dc56b1f92 0xf3478184a51dae 0x2004683880c9daf) (w 0x3b5e76b8f151f63 0x25dc33b82811cc1 0x17fc39e84a50a16 0x240478d8ed71cb6)))))) (q (q (q (q (q (w 0x39b475c884d0136 0xa7446288db0392 0x3e7204dc65b00c6 0x339c49e89430d6e) (w 0x182a04dc0630136 0x181c4b984db0f86 0x247a26dcca1053b 0x236a305c67d147e)) (q (w 0x24f4305870315ee 0x18c04d867d118a 0x9640ea829480c7 0x4a04dc3a305a2) (w 0x393c414460b9be2 0x33444bf82570fb2 0x1ba4bbc9dd0136 0x1e9c76a4ce79b9e))) (q (q (w 0x127c33c4dcf828e 0x3b2a730cce70cf3 0x169a736c4a50a1e 0x1bc7368ecb828a) (w 0x127c6e785a69daf 0x26842e889771dae 0x18c32986111f6e 0x17444bb8e6104c2)) (q (w 0x5d41814dcf80c6 0x375a76bc06f181e 0x8e476b8f1b80d6 0x17444bb8dcf045e) (w 0x37c400a422f80c6 0x8bc13c423997d2 0x18c2e889770472 0x5140bb837e845f)))) (q (q (q (w 0x373c33c85ce9b9f 0x4451c87d88cf3 0x16a42d384a51b9f 0x70c6644f9d828a) (w 0x178c4c78d4f1a1e 0x20a43ed87a70bc2 0x127c2d381470fb2 0x98412f8f9d0b9e)) (q (w 0x26842e882390cf2 0x20a233cc6111f6e 0x19e413c4cc98b72 0x194c2e88977045e) (w 0x3be4728422f80c6 0x17440318653045e 0x19e65eb8f74845f 0x1e9c2f085e31c52))) (q (q (w 0x25de3ec80310f32 0x1cf477cc50f0de5 0x25dc0a385a7094a 0xb44036826b0472) (w 0x95c2e885cb0136 0x182a4bbc5d10b96 0x25fc2cf87d1094a 0x25dc46a8a390b52)) (q (w 0x194c11785cb0136 0x8be2e8823900c6 0x19f438e85a904f1 0x8be2e8822f0d3a) (w 0x23ca305c9b90f8d 0x26e447d49779372 0x3ed62d48f689f3b 0x1b43298e6d0b3d))))) (q (q (q (q (w 0x17444ee806305a2 0x21cc33c88fa9cdb 0x19e63fd88cb1076 0x21ac3f988331ee9) (w 0x19e4584839311aa 0x1c7434b85e10bc6 0x9ac2d487030e42 0x1fc21c9c22f1cda)) (q (w 0x3cb45f547f180d2 0x174411783930fe2 0x1fc625387f48727 0x20ec4398ed511f5) (w 0x2fa423c4e6d8ff6 0x21ec4018ed49f93 0x26e42dc89191086 0x1d5a7e6c22f1cda))) (q (q (w 0x3d0c33a4fd59a1e 0x167c24f806f1f92 0x3f346838c451f0e 0xe4e1c9822f0ba2) (w 0x2464421887b1ee9 0x17842f185b90b7a 0x39b438f871d0722 0x19e2736c14d14aa)) (q (w 0x17842f185bd1a1e 0x1c7c38e83891196 0x19f41178e6d0e06 0x12aa117c3930f7a) (w 0x167c7758393810a 0x75414a825504a2 0x7564bf806d0746 0x246c43d880305e5)))) (q (q (q (w 0x3b5449c42f39232 0x29043b6888b10a6 0x355a179c22f05e6 0x242a3b6c5e10bc6) (w 0x1af4443884f1616 0x1a0c5488a550d6e 0x343c3b64b0b8ba2 0x38a46a7870311ae)) (q (w 0x222c42988131272 0x8bc03186531616 0x2edc2d3422f85e6 0x26e34e809a85e7) (w 0x29f23b6cf6f0f81 0x3c6c7df47c18d32 0x26c117872f075e 0x306c4794b0b80c6))) (q (q (w 0x2c2c11780630ca6 0x355e60d88f4976f 0x1f0630887c11465 0x34447e34e6d8e5e) (w 0x1cbc62b8e6d11ea 0x38a44d08d4f1f6e 0x8bc3088bb713d6 0x3d6c3974bb79616)) (q (w 0x2c2e585822f176e 0x1f023b6c76d1209 0x377a3e0c72f13d6 0x1f044678b811a1e) (w 0x27ac3978c570eda 0x38a44d08d4f1f6e 0x1db630886530d9e 0x103654586f70819))))))) (q (q (q (q (q (q (w 0x1b1c27484df1671 0xaac20687570f96 0x343c6cf872b0e5e 0x203c485891911aa) (w 0x70c12647c1910e 0x1e1c0af815505f6 0x344439783c318ce 0xb6c1c78e291612)) (q (w 0x2c2c3b687c082ab 0x8bc03186530d9e 0x1b0c7d743c38cbe 0x21dc41f89eb0e56) (w 0x38a46878bd70ffe 0x8bc3678703119a 0x18c329890b0786 0x21fc21884668edb))) (q (q (w 0xf0a3c3c093011a 0x36c43f847c18e06 0x315c3ec84cf094e 0xefc3b144cf9f6e) (w 0x2c2e68787f19ac2 0x26847db89eb099e 0x315c40082ab0c22 0x1cbc1d78cb70e56)) (q (w 0x3344724835e976f 0x2edc3e884a718cf 0xebc55c8801196e 0x259c0374bb78e5e) (w 0x2e0c6d7849f01d2 0x133c46881470852 0x3edc4f58b0b075e 0x200415586111342)))) (q (q (q (w 0x1cbc1d78ab918ae 0x35ec67b44cf8e56 0x1d8477e87a109d2 0xe6419c83bf12e6) (w 0x140c5c08d61060a 0x23544928f7f1a1e 0x315c5db84cf101e 0x1b3c395872f0556)) (q (w 0xf0c1178063042a 0x19e2267c7c10eda 0x29240aa8d0f077e 0x3edc4f58e290e06) (w 0x197c7ad86111342 0x8bc1e18c570e5e 0x31146d84155899e 0x203434e87bd094e))) (q (q (w 0x3092267c8011f62 0x32dc6d78e5b188a 0xebc26781471e2a 0x5541e1822f0e5e) (w 0x19e638188da8787 0xf0c480822f1835 0x9ec38f415582aa 0x1fc41e1c6990c4a)) (q (w 0x222c4298813121a 0x1cbc4f586b70d86 0x32ea3b6cb650e56 0x24e45c08a8b0786) (w 0x221c427880f1216 0x18c3298b650eda 0x3642031c155045e 0xefc33741558822))))) (q (q (q (q (w 0xa863b582a0845f 0xdea3b6c7bd1875 0x2c3c0a287c1856a 0x203615686f28fe3) (w 0x34a43f4825f1745 0x12944f749679f92 0x8e47e489670fd2 0x339c33885a692cf)) (q (w 0x1ef40b58a3911ba 0x16a44b384d30d3a 0x27be60c871c92cf 0x27bc4dc89671205) (w 0x1ef47e449678b52 0x1fa4130837f028a 0x293255cc97f19a2 0x16f435d8b0b834e))) (q (q (w 0x12444c4866d0c4a 0x184440f88970b3e 0xe6c4a28361127e 0x27bc60c871f02c2) (w 0x18c4b38ab900c6 0xdbc1d9813c93df 0x69c5dbc3691573 0x248265dc00305ce)) (q (w 0x240c4dc8d118b72 0x9326d8c0631b23 0xb6c17b8d7b19e2 0x1c0c46e8f55192e) (w 0x25cc3b587730f42 0x4dc6b287570eb6 0x1a646d885270b42 0xe246fc8a790d2e)))) (q (q (q (w 0x225c4b389ef1206 0x259e031894b103e 0x1fa64bf8fc90fd1 0xe0c53c894519a2) (w 0x27bc33e8a7e93df 0x27be1c189211c66 0x1a7411c8e310fd1 0x29e44a289ef0b96)) (q (w 0x1c0c1d347e98706 0x18c4b387e91b62 0x9540e98a6c8fd3 0x18bc27384da92cf) (w 0x6547e549ef8d72 0x1d5c4b987630f86 0x75c0da8e6099e3 0x75e35d8a4c836b))) (q (q (w 0x3f3a526c42713c1 0x25cc3e1850909be 0x16e465086071b63 0x207c44b89211f52) (w 0x1832718c5d10c22 0x6742de85bf1b62 0x2ec5e94db19592 0x23741cc81c905fa)) (q (w 0x36c445787030aee 0xd0c5778d151c62 0x252c40f88970d9e 0x1fa42e8893f0c22) (w 0x196c22d8063118e 0x2b2e5658bbc9b63 0x1dcc5dec5190199 0x36ec3ad8e6b0a6e)))))) (q (q (q (q (q (w 0x32842088a391592 0x207c44b89210b72 0x184454587031c63 0x38ce2e886531226) (w 0x1943798d0d0ced 0x17cc69482cf04be 0x39261cc8a79128a 0x35042e6851f16d1)) (q (w 0x39244968a8f147a 0x23747aa83991a1e 0x217c40f88971c66 0x252c49f86110e7a) (w 0x17446d886531226 0x33a547c0630fd2 0x35ec37e82f7014a 0x1c0c46e8f5505b6))) (q (q (w 0x1d6c4b987730f42 0x2e041c48df90d32 0x38c42938a8f1206 0x1fa42e8881f112e) (w 0x18444a58a8b042a 0x36c43298913127e 0x1174494406380c6 0x2a3e22e891c8fd3)) (q (w 0x29f26d8c9b91141 0x1ab4361888f0786 0x2684308872b0e5e 0x205c42b8ed513d6) (w 0x246253ec45d111e 0x2a3a718c93b1ab6 0x29f60318e3114fa 0x16c45eb8d4f1bbd)))) (q (q (q (w 0x3b54714815b13d6 0x215c38188d90672 0x215e22e888f102e 0x16f436b86b51f85) (w 0x1a342d8871d0c02 0x377e407884f110e 0x16f42df86b5045d 0x1c743958dff0e5e)) (q (w 0x24ec6ef868d0b62 0x18c74e8a7d10ae 0x215e13081b8845f 0x1a343818a3f1241) (w 0x8bc031894914fb 0x37fe38189209bbf 0x1a346ef895d11b9 0x18e11780631292))) (q (q (w 0x172a117c7550e3d 0x255c18647559082 0x6626efc555086a 0x31f40408c770be6) (w 0x392619c88d49c67 0x2f8e0a28be3161d 0x212730c6fb0a65 0x9845874e6b828e)) (q (w 0x232c19f88a0961f 0x8440818f949cdb 0x2fea108c5f50ae6 0x315c4d08d151332) (w 0x104c2058bc497f7 0x1e9c3e4897b1a2a 0x36fc3e880310f32 0x441d783331726))))) (q (q (q (q (w 0x5dc7828c5f0422 0x165c253859b029a 0x19d43398dd704c2 0x16a40318df117d2) (w 0x84632989dd036a 0x1ce41a58e8707a9 0x165c0ba81770606 0x19d43398dd700b2)) (q (w 0x194c4ee80630422 0xcce2bf84868423 0xd722cdc9dd1bad 0x5ac0bb8ed713b6) (w 0x18c0da859b00d6 0x2cf20dac65313ba 0xc0c1ae873906c6 0x19d433980590b2e))) (q (q (w 0x166c0ba817717d2 0x18c3298211036a 0x40c01e405993ba 0x4d4095857d036b) (w 0x5c418181d1046a 0x341c2cd817502ee 0x2b243eb417186aa 0x2c9c3ed42118ba2)) (q (w 0x445c98cf901e6 0x65c00a87d70626 0x276c1308be91da6 0x5ac0bb8ce71c8e) (w 0x25ee4ee859b00d6 0x23da593cb3d0e71 0x10444bb4bc59536 0x1ce41d78bc5157a)))) (q (q (q (w 0x2c9c0e883030642 0x19cc22985971dc6 0x5d40bb8be90cea 0x25ec6838db10b36) (w 0x16432d81710b06 0x1664ee85a900c6 0x540b8c0111051 0x391c5f48b0f02eb)) (q (w 0x23d42cd816b02ee 0x3a2c0ba416b9372 0x18c02c816a82eb 0x127c33940598b52) (w 0x9646e8416b80de 0x1e14594416b82d6 0x102c6dd89990eb6 0x20b46df85130826))) (q (q (w 0x332430889a7065e 0x1e9c01e8041104e 0x20a43e880310f32 0x98461284a5094e) (w 0x391c4ed83af0ce6 0xe940a28fbf19ce 0x5ac035814d00d2 0x182a0b5c05900c6)) (q (w 0x166e00885839992 0x2fa43398f2d094e 0x95e0b58dd704ae 0x2e5460e86e90665) (w 0xcce03187390e6e 0x25ee79f89b911ed 0x2464587cf6b11e9 0x3a4080897b158e)))))))) (q (q (q (q (q (q (q (w 0x16842e885f50172 0x1a41318f430106 0x341c02c8fc901b6 0x95c031867502d6) (w 0x1a459e833281b7 0x36c7e4804d0cb6 0x5ac12b8d070092 0x35d448c40db8cea)) (q (w 0x3a44bd8ac70aae 0x168405c85d10bea 0x160c06b8f430b06 0x19d406d86531f92) (w 0x18c0b582571a0e 0x18445fd405980b2 0x36fc55784b50a26 0xc4c30388290f92))) (q (q (w 0x17d4748801119f2 0x16a439a8dfb0ba2 0x391c1308be30d9e 0xe940a28fbf19ce) (w 0x36e34d869d0f7a 0x40638e8df91eb9 0x5ae39b8dfb06c5 0x196c22d80db0201)) (q (w 0x18c02c86df0cfa 0x20a456d87da81b7 0x3a440088cf90626 0x3b9439a8dfb0ba2) (w 0x3efc6738e4704c2 0xc0a12bc653028a 0x97459e4263846a 0x1cd46fd85970cf6)))) (q (q (q (w 0xcce34e86df0e6e 0x160a1d2cf6f12ed 0x160e06b8ef5094e 0x2c9e5c18ac71231) (w 0x4c61aa82630261 0x6840bc859d0cf5 0x174459380e90262 0x25ec39b8735167a)) (q (w 0x3d62098c5831dca 0x11545f387370332 0xe0c098801b03a2 0x95c19983a50e3e) (w 0x19f406d86530afa 0x1a6c34e87bd0dc2 0x18c02c86df1dca 0xa457240598e06))) (q (q (w 0x4c602c870481b7 0x3be212bc9b911bd 0x17dc287426385a2 0xe6406d43338e6a) (w 0x341c7e487d90f92 0x3b6c62282791e1e 0x4c402c80631886 0xe9676d85ca81b7)) (q (w 0x147c17a81a516d1 0x343c3088d410c66 0x28f419c83990052 0xc43cc882d0862) (w 0x1f6c22ac7d90fa2 0x315c2978f0f1a0e 0xe942e885f51f92 0x4c402c80db0ca6))))) (q (q (q (q (w 0x1647da83a580c6 0x15f67e48f448a5f 0x14bc66889630b42 0x4c47e283a500c6) (w 0x165c61d8a5c8b07 0x29b2370c5f7188a 0x15dc0d047c984a6 0x50c06c854702f2)) (q (w 0x20c3e4806f0fa3 0x1b846838a5d1f8a 0x160c2fb8fc903b2 0xe9c09880490ca6) (w 0x160e0318059074a 0x20b600880150c15 0x258c2d08f9f0af9 0x124031852f19a2))) (q (q (w 0x20b2297c3a50dd2 0x16a462285971876 0x147c3a1457d8bee 0x343c6b08ae58386) (w 0xce44c88d41147a 0x33e43ed80310f32 0x445a68d0b0626 0x1f241298f8a964f)) (q (w 0x49c05c47c98dd6 0x3642a381790b02 0x20c3e4806f0286 0x341c7cf8b27024f) (w 0x1ccc7e48c570afa 0x14bc2e885f70bea 0xe941d385830cb6 0x12402c80630dd2)))) (q (q (q (w 0x18c39a83a58262 0x1b8432982628a5f 0x98e2fb8dd3188a 0x1bcc1678c57164d) (w 0x1cda2bec65b0a1e 0x375a2c1c3a71dbe 0x341c04185830fa2 0x29747e481d9074e)) (q (w 0x3b94024857d0ca6 0x3f242fb85d11ba6 0xe9429782631a0e 0x98e03180590262) (w 0x171419982d10de5 0x1e9c22a4333988a 0x17447878fc90fb6 0x194c1998d070e6a))) (q (q (w 0xe94772826301b6 0x36e098805900c6 0x2d346858d4b17b5 0x257446541318022) (w 0x19f402c82639bf2 0x2004041433381b6 0x129c04b83a587a2 0x172c4b185a51e1e)) (q (w 0x1a7433e80590b8e 0x1ef4199814500c6 0x3a446e7445581b6 0x165c39b898b07a2) (w 0x52a297c5f70b52 0x5468580131992 0x1cd42fb852f1e1e 0x2dbc33e805908aa)))))) (q (q (q (q (q (w 0x18c06d86df0666 0x36e2d48ef080b3 0x23f2199cf951de5 0x294422ace7f130e) (w 0x168409b8739075e 0x18c02c80db0a5f 0x674007457d8e06 0x1b8645488eb0b07)) (q (w 0x3bc47ae8c0d1d31 0x15f602c857d0f93 0x295c6b08d4115c9 0x204c47e8927147a) (w 0x1a6449c88d710a6 0x1c6c62b8ccb0d06 0x23f23e8cef104c6 0x9c46588731f42))) (q (q (w 0x2d6446b4a519c0e 0x37e41c486830c42 0x194c6218e0714a2 0x1c0c5b287d108b6) (w 0x15f42fa85d100b2 0x15f602c87c900c6 0x3bc42d487030a5d 0x1bf42e68d928a5f)) (q (w 0xb6c19c8385194a 0x294651d8d2e8fa3 0x2942370c6e1124d 0x16a402c8a5d8e06) (w 0x4441cb8c3895cb 0x308c76c8ec30fba 0x14640d180cd18be 0x14dc1c18c8b0ee6)))) (q (q (q (w 0x1d5c3ad8f630a62 0x3ea46d284110e42 0x204c48d890d1b76 0x2c9e175888b10a6) (w 0x2c9a594c1ed0611 0x2b944ee8a511476 0x15f402c8b650b52 0x317c7054ae580c6)) (q (w 0x2f2a199c3330ac2 0xaa404a86c91a8e 0x25cc31987cb0f42 0x16fc4f184310eae) (w 0x2a2c6878a51124e 0x204c48683990672 0x1c9c49c88d71116 0x196c10a8b650d9e))) (q (q (w 0x1d5c1508632812b 0x16fc218839b0cda 0x23445458a790d06 0x2354466886b0fe6) (w 0x254150ca3b130e 0x167c24883cb0666 0x25fc1b0805916ca 0x1c14031857d15ca)) (q (w 0x65c24c8ce6812b 0x16842cf83d106ee 0x3a645934333972a 0x1e24418863293c7) (w 0x246443d875b0862 0x9c208816104f6 0x29e45a08a371516 0x3dbc79f88318f2a))))) (q (q (q (q (w 0xccc4f18b279476 0x254175870303aa 0x1645b2865b15ca 0x15f462f86df0dd6) (w 0xe6474741d580c6 0x2c2a4f1c8d70667 0x19b413d86bb10d6 0x261c01384bb02c2)) (q (w 0x29e43418b411522 0x12445b28e071f36 0xd8451d85a90b3e 0x14924f1cc5f13c6) (w 0x278a572cb411482 0x1642be81d50ca6 0x277476c4b0b80c6 0x110c5f2801712fe))) (q (q (w 0x2e547ca83d11032 0xedc3dc4b3d98be 0x18cc2a6830f1b4a 0x2abc68a81e917f6) (w 0x3a641978fa90a26 0x246c46088eb124e 0x2d9449c888b1026 0xebc7e9875e8f73)) (q (w 0xa9412587390f3a 0x167c248866d034e 0x58434183611522 0x16a453c8b4104f6) (w 0x12ec51b832f1476 0x317c3ca8a3b004e 0x1c0c59e87b900c6 0x75422d86531616)))) (q (q (q (w 0x1645b286cf18be 0x12aa0eac0630afa 0x16940358c890032 0x206462283ad0566) (w 0x2f646d7837b0702 0x147c78442a59df6 0x343c6a08a3d0c66 0x243447589270862)) (q (w 0x24e446b88531026 0x25a585cc5716ca 0x29e434183831cca 0x255c3194b3d8cb6) (w 0x169459e8de296d3 0xa842d4849109aa 0x2c2c02483611476 0x2d94031865b054a))) (q (q (w 0x207434b8aca8543 0x381c68a895d0392 0x222c40988c1124e 0x310c5b2893911ae) (w 0x23443d687ee854b 0x381c62b8fa10eb6 0x58453c8b4104f6 0x381c53c89a10976)) (q (w 0xa9451d8b651f36 0xa8422d8653054b 0x1ba42be80590a4e 0x17dc2e886df0dd6) (w 0x18c0ea87330bea 0x10444ae88ce8543 0x29447b78e090d06 0x3a6451c47ef9d8e))))))) (q (q (q (q (q (q (w 0x194c5728acb91ae 0x174402c82a10fde 0xa8603181d50bea 0xe0c4188efb06f5) (w 0x28ec53c8f6f1e7e 0x2d9432d8ec705d6 0x144c5fd8aae8fdf 0x23044938e991f52)) (q (w 0x20c65b289391236 0x1eec3348e190cd9 0x9ec1bc8757048e 0x9c25d838302c2) (w 0x1e5453c86831682 0x194c4188ae59476 0x1c0c62b87ef08b6 0x17dc2fa87330542))) (q (q (w 0x18c2c281d50ba2 0x15f402c8b650d9e 0xa867068b0a83ab 0x17dc3418b6f012d) (w 0x16404a85d10542 0x18c0ea8ee50afa 0x15f402c89e2812b 0x25e04a865300c6)) (q (w 0x116c04b85d10549 0x2543298ee50a4e 0x25e02c806303aa 0x104459c86011721) (w 0x24344938ec70862 0x1cd2150c9391236 0x33c2152c06303aa 0x32846de8c5313de)))) (q (q (q (w 0x201c42388bb0d0a 0x3e923f7c925122a 0x1e444cf819b096a 0x233c29286090c0e) (w 0x22c43c889728a4b 0x5f4284802b0f86 0x102c304860702ae 0x2abc55e899919e6)) (q (w 0x14943428513158e 0x310c5078c571f6e 0xa5c26d854e8a4b 0xc4c3c886850a26) (w 0x149442788d51232 0x136e62b87ef141e 0x20a40148de71cf5 0x4c00a8bdb0392))) (q (q (w 0x16a45b78ecf1a16 0x2b2c62185f709b6 0x194c3678b650ba2 0x25c152809508b6) (w 0x754772857d00b2 0x25e381809580c6 0xbac5b28e0d164d 0x25c150857d012a)) (q (w 0x16403181d51dca 0x1b3c62f87b8812b 0x754772857d00b2 0x194c22d809700c6) (w 0x174441842a1812a 0x3b9402c86cf0542 0x116c04b806303aa 0x245204ac0950ca6))))) (q (q (q (q (w 0x309466441d59482 0x16a41e88e911d16 0x17dc2c28a3b15ca 0x25415285d118ae) (w 0x15f404b805916ca 0x1e1c43b405980c6 0xebc7c74095910e 0x17d45ca85a10e06)) (q (w 0x4dc5ad89c2812f 0x49a150c5a10e06 0x3e7c3298703074e 0x49e37486df0092) (w 0x49c462884d0cf1 0xa843998b671f92 0x26e42d48d07012e 0x250c36f89010712))) (q (q (w 0x3c8a04bc06300b2 0x18c2fb8df90cfa 0x19f4648412780b2 0xa861c48df906d2) (w 0x25c39a81270e6d 0x16448080631286 0x164480838914f2 0x25c6e0891e812f)) (q (w 0x25e02c89010712 0xbca093c7bd17d1 0x28ea11cc4a50472 0x2bdc46242a58b52) (w 0x29b44b381cf11b6 0xdcc1bb849900de 0x16842cf84a1028a 0x250c34182a512fe)))) (q (q (q (w 0xf4478186df0472 0xa961d189668473 0x16404b82391279 0x29044a1423980c6) (w 0xe8e252875485e7 0x12940938f9312c5 0x3c0c11c8dfa89b7 0x164031809707a2)) (q (w 0x3c3a11cc0630e72 0x2d9c1e884cf07fa 0x37c436f8b6e899f 0x224c2c28ae48a4b) (w 0x250c1e8893d0c22 0x25c11c8b670a4a 0x2d3202cc05900c6 0x169a04bcd0b071e))) (q (q (w 0x134c2cf4239898a 0x15f602c87408a4b 0x376233cc9c90e39 0x29d44764755893e) (w 0x4c6e147879ce6 0xe244e447b98022 0x37e23f7c71d0e42 0x2d2a418cb4d0f72)) (q (w 0x2c042cf496785c2 0x1cd403149c3980a 0x129442c40638afa 0x210625288408afb) (w 0x20a4f1c6191829 0x327a4f7c4791ea2 0x13142d04a758afe 0x2a8605b8aa10b4e)))))) (q (q (q (q (q (w 0x2352565c3b11725 0x12ec7de4b018c22 0xa640bd879a9617 0x2d320bdc3e507ce) (w 0x1ce214ccd0b14ae 0x160c450479b87a6 0x24a22c1c8df11ee 0x23aa593c9250d4e)) (q (w 0x2cac47f4b39865e 0x2d2e62a88d8967b 0x2f16493897d1151 0x169a3c6c78d0399) (w 0x24825e5c59f179a 0x237235bc91b0d6e 0x10446034a95952a 0x2f667ae8f68979b))) (q (q (w 0x261432887010306 0x1c040314bdb80c6 0x2f960d9803e97c7 0x2f6e03186ff17b5) (w 0x11744908b3f1225 0x24842088912967f 0x11744aa8a8e97cf 0x291c45749559d9a)) (q (w 0x1a925fdc921125a 0x30144aa4c1589a6 0x1d3e3a7894892ab 0x30e63a7845d1c89) (w 0xf2192c32510a9 0x3aba42ac5691a3a 0x30ee2d0859f0796 0x314e47f8f791e5d)))) (q (q (q (w 0x27fc7ae814b1195 0x2f6c0a5cc530d1a 0x2bdc45c49ff97c6 0x440b64bdb919e) (w 0x3db45844be39032 0x18c37f89fe98a7 0x244c65f8ac080c7 0x32260c188fa93ff)) (q (w 0x2374463833b115d 0x3224301874e8677 0x180e0c188b511be 0x22c23fcc1070ff1) (w 0x283446f4c899586 0x237264fc8f71206 0x3ed2660c8af1982 0x103c4574d2f8e02))) (q (q (w 0x35d616d840e9a8f 0x2d605a816701c5 0x38e4908e4f11b9 0x3e720b3c5b91ed1) (w 0x4dc4fc4d939eda 0x233c16d83b50b42 0x1c04697816711ea 0x2372071c70101c6)) (q (w 0x261407141679a8e 0x27e64af891c81c7 0x229a071c0e30295 0x23ec48c88d51aea) (w 0x38e38080e28297 0x228a547ca8f1241 0x238c451832d1536 0x3a6c39c4a9b9e72))))) (q (q (q (q (w 0x123424784591a5f 0x35d60dd83029a8f 0x2a22534c57b14d1 0x1dfc09e4a898a3e) (w 0x36fe1da8e749b7b 0x2ace2b18ab30ad1 0x242a6e1cb650df9 0x7d649d893903ea)) (q (w 0x9326dfcdbf11fd 0x38940674dcf8142 0x70c544876f0f3e 0xb6c19c8c97131a) (w 0x1e7e28f8a57070a 0x376616d8aab1255 0x378e1de86c30e61 0xfe42a785db092d))) (q (q (w 0x125e357895287f3 0x7ae35881eb0c61 0x379e2ef81950c11 0x3826047809107d9) (w 0x1d0a1d9c3b31945 0x25cc3ab895303d6 0x148e149852283d7 0x2cca651c4af1c2d)) (q (w 0x12bc7d34b33810e 0x382e1b08e96895f 0x44a40ac2091029 0x22346684113867a) (w 0x223616d8b0c867b 0x38ca3b6c0690ed9 0x8244044b0d8696 0x385e16d8da29013)))) (q (q (q (w 0x20e2625c6451895 0x17dc26d48398a86 0x1ee600a87b889b7 0x1eda00fc261003d) (w 0x19c452547b78bf2 0x273e00a89ce9497 0x2d425c3ca55170d 0xcdc6bd4e19802a)) (q (w 0x2e6662b8b989af7 0x1f42556cc571559 0x131c25447d1806e 0xafc15a867b1d0e) (w 0x1cdc4eb81990c82 0x145465649d79dca 0x2cc61e98b30995b 0x3a223fcc0170ff1))) (q (q (w 0x12c7944e338e4e 0x8be012822e9c8b 0x38c48f8cdd1201 0x5ac6b481709ccb) (w 0x2e9c5ed416b90ea 0x1bbc37a867d16ea 0x5c43288b0e82e3 0x5ac54d83d50562)) (q (w 0xbac66e873b0e6e 0x306c490416b8bee 0x2f640b58cdd0ba2 0x5ae66e89f905d6) (w 0x39940b58f5d1471 0x5c6009882882d7 0x4400a80130fb5 0x2a6e29582f68fb7))))))))) (q (q (q (q (q (q (q (q (w 0x5c6008801502e1 0x5ae0b58c5311f5 0x1bba207c40f0fad 0x2522587c6f516ea) (w 0x37644804b758d1a 0x24f4308816b123e 0x247a0b5c15102d6 0x5ae0b58b37966e)) (q (w 0x91412082af0425 0x193c2bd88688427 0x103c60e8adb0fb6 0x4c67c803b0052) (w 0x441898171002a 0x1cec6fd89850ba2 0x544383816b0602 0x238c5068920881f))) (q (q (w 0x19f46f84bd9922a 0x231c7428af717b7 0x5bc3f84af7927e 0x2f6c5b9416f833e) (w 0x5bc53489131d3e 0x2abc5fd80bb15ee 0x24844968d290b72 0x544383816b127e)) (q (w 0x28345c94a69881e 0x2fbc3f84bdb99f2 0x37c434e87bd04f2 0x23a47c188ea84f3) (w 0x2fee2898dc305b2 0x2fec629cf3f1471 0x29a45ed827917b2 0x1c1c0b5840f02a2)))) (q (q (q (w 0x2f66727892094d3 0x206467c89fb063d 0x1adc54b49fb822a 0x314c5edce4f1232) (w 0x29a45ec89fb04f2 0x103c0a8870702d6 0x49a4fdc40f0bfe 0x3a62093c4a51d96)) (q (w 0x544534ca39130e 0x1c1c0b5812717b3 0x100c55e4bfb93f6 0x244c2bd864f090a) (w 0x32fc2dc8adb148a 0x174449f8921125a 0x2f6c0328be8948b 0x27ec27984f9148a))) (q (q (w 0x314c0a8840f17f6 0xf44350440f82a2 0x29164ee8c1493f7 0x27e6727840f13f1) (w 0x2f6e49c89fb0625 0x18bc64c8435008d 0x5d2500c6111402 0x3054770417587a2)) (q (w 0x12944b085a713ba 0x19ea5fdc5f7195e 0xe9612f83a5094e 0xe961d281471c8d) (w 0x342a4fec5b913f9 0x23744fe83a517f6 0x235446788d908ba 0x103c383816b13f2))))) (q (q (q (q (w 0x1cc41ef86da881f 0x3eb441043df8c1a 0xf7c2f185e112a6 0x2e4a160c6db0582) (w 0xf7e08a881916ae 0x1b6e3528c151305 0x2462398c75500dd 0xe940094755951e)) (q (w 0x27e617280089307 0xa0a207c701081d 0x26dc229428397ea 0x27f608181470aca) (w 0x298434786910581 0xfc18d42c18a0e 0x27f47b9468f807a 0x2114268842493fb))) (q (q (w 0x2ec40b7812f0abe 0x291466885a506be 0x272a212c4a71a0e 0x1c3408c49cb820a) (w 0xd5c21289fd14c3 0x1b6a212c40f0aea 0x3a1c5d189fd8526 0x159440c8a8f84be)) (q (w 0x32dc0a389b708a6 0xa4c1d64b579ee6 0x341c5228c669763 0x45418d4bf5894e) (w 0x2e8a60ac107079a 0x305410987e11862 0x51c4db87130e1e 0x29847b98b57196e)))) (q (q (q (w 0x103c212804f17ea 0x29147808818884b 0x2a3c0084c3197de 0x2a3e65b8147136e) (w 0x3d2a629c1090ac5 0x13441184c679d0e 0x6e463386a5099a 0x17cc00981f71e56)) (q (w 0x2a3c3f3826118a6 0x2e9c5d0835117ea 0x1cfc20784250ae2 0x9865fa840e8463) (w 0x10962b083cb0b3d 0x2d5a266c29103b9 0x2986207826114c2 0x26dc61d8c310ad1))) (q (q (w 0x30425abc40f028e 0x30547268b570ba2 0x51c4db871308a6 0x29845fa8231196e) (w 0x292c0cb4231881e 0x29142d0859f094a 0x319a530c40f0232 0x1c362f980130e1a)) (q (w 0x2fd41188f7314c2 0x292c2d04231881e 0x206408c8a450b3e 0x3dcc386856310e2) (w 0x8c42b88a8f04c2 0x8c63808755081e 0x3b02130c3cd10f9 0x454558470d8be6)))))) (q (q (q (q (q (w 0x15a22adc5f30ab6 0x3bbc0fa487d9f2e 0x2e820facea512aa 0x301451f495586a2) (w 0x314a118c2310eaa 0x292e2b188711542 0x16820b3c2d902cd 0x22824efc5a713be)) (q (w 0x36fc0c188f30622 0x237416d833a94c3 0xcee53089031242 0x4141a987f902d9) (w 0x167436d47f9961a 0x3a1c33d823b0522 0x13c18b82b50562 0x7d40fe831b020a))) (q (q (w 0x17cc1a88955139e 0x1cfc207823101c6 0x1c043fc833a83eb 0x8c407185d1081e) (w 0xcea4aac1f500a2 0x8c407185d10e02 0x103c4aa857503ea 0x159423b87188677)) (q (w 0x15c408283530ff2 0x11dc61c814a88ef 0x1cfc0fa833b0e02 0x23ca0a5c231081e) (w 0x1fec41d88730582 0x23fa0facc1b0d5a 0x355c79d81f51836 0x240c62c8cc083eb)))) (q (q (q (w 0x24fc59f89488583 0x38c2e8814b03ea 0x1cfc5d341f58462 0xcec60182c08677) (w 0x38c2e881f50e02 0x180a0fac14b0462 0x7d40a582310e02 0x7d40a58231024a)) (q (w 0x122c2648510824b 0x3dfc397414b891a 0x59c46e41f58456 0x8c62dc8a5082cf) (w 0xb061a882610ab5 0x65a19dc7c50a11 0xb043864477824e 0x3af2160c35104c2))) (q (q (w 0x7e42d38199028e 0x2ac42b48ab30632 0x8c2264c2c106a2 0x98438082c108ee) (w 0x156e207812506a2 0x156c48d86b71521 0xd4413082c108ee 0x24e22adc40f024a)) (q (w 0x156c48c85659482 0xd4413082c108ee 0x84a2adc125081e 0x9e423b41db83b6) (w 0x5c40328df088ef 0x1ade2f98e4f0c07 0x103c0a8871988ee 0x23846148b728e7f))))) (q (q (q (q (w 0x1bf454d87208ff3 0xc8e16c83990646 0x23a23fccb650ff2 0x1fe65b287f90646) (w 0x5443fc89871235 0x1c042ad81250e7e 0x1cfe0b388f08ab7 0x25562dc8a391191)) (q (w 0x21c440c49cf940a 0xd4416084c904c2 0x6643f242c18ae2 0x17cc5f186a1059e) (w 0x21c45f144c98096 0xd5c02584c904f2 0x158a264c5710e02 0x9e613c88711032))) (q (q (w 0x17442f989cf0c05 0x1c040a882c104f2 0x103c092855b0ae2 0x273e34188d68c07) (w 0x16e44aa832313ed 0x8ac48c432396ca 0x7dc3f2422b8646 0x40c40c87e7059e)) (q (w 0x15842b18357087e 0xc8e2b88a4b10e2 0xacc0818ddd01c9 0x5bc3f2843d026a) (w 0xd5c0258be3059e 0x8aa072c5710e02 0x180c16083230ba2 0x103c092855b0e02)))) (q (q (q (w 0xb04264873e826b 0x103c092855b0e02 0x392115c1351242 0x23c419181670be6) (w 0x4d4490822b0582 0x494207855b0e02 0x4d61d7815a81cb 0x1a3a0b3c3cd0d41)) (q (w 0xd7c00980110e26 0x11dc2f981670e1a 0x4945ec8701081e 0xb0657b8d288457) (w 0x1c6474f87f918e5 0x103c0a887010456 0xdfa115c0e5024a 0x1c3413c43238f82))) (q (q (w 0x103c2b88a6902ce 0x1c040a881250456 0x3a141188c7286af 0x15c4072812504f2) (w 0xd5c380840f0456 0xb0435b81f4824b 0xd5c09285d10be6 0x103c07281510e02)) (q (w 0x4967278ea881cb 0x16e40facac91b61 0xb3c0fe82428457 0xb061eb8f6084f3) (w 0x1f2416080651d0d 0xd4416081fd062e 0x103c07280e30be6 0x544072812502a2))))))) (q (q (q (q (q (q (w 0x32447c840e38e02 0x3da433e8f5d1c16 0x38c0a887c912ba 0x15a2071c0e50e02) (w 0x1d9201ec041007a 0x39640988531116 0x17d4408870b1dc9 0x49439d8ee4824b)) (q (w 0x23a2071c40f01c6 0xf9a092c8f11e2e 0x257473b42c198de 0x229c22e88aa86af) (w 0x103e3f4892486bf 0x96c1288f190105 0xac437a443d92fe 0xa1c5d8837e88ef))) (q (q (w 0x156e6b9806e8993 0xb4c140828b06f1 0x1ade3418a268c07 0x2e8a385c6190cd1) (w 0x11dc1ec4713850e 0xe041458f5288ef 0x121238ccf4d06f2 0x13d431c473f89ea)) (q (w 0x1f0659d890c8ecb 0x31a2006cbf90019 0x27fa3f2c63b040a 0x243a3e0c7c10d52) (w 0x1f063e08929169e 0x24843f4c6a91235 0x3c923e0c7c1123a 0x200402047f988a2)))) (q (q (q (w 0x3c540718cd11e4a 0x37c400a87f89023 0x37b2438cf1501c6 0x2172408c1511022) (w 0x20442d48a4510e2 0xde41478a429023 0x18e421e84410082 0x5143808f15057e)) (q (w 0x38c40886491e22 0x18e412d8a4e90e3 0x21c45f78379057e 0x1c0478a88110c92) (w 0x2004042481181c6 0x305a400c97f19a2 0x167a438c8e50bba 0x21c24aac0871dd6))) (q (q (w 0x32a448648719422 0x21c44ae8cd893ff 0x3a9460280e31552 0x1bc12a8f7c944f) (w 0x13d426a85a3028a 0x25fc0428a271986 0x200434f89550842 0x29145f442559022)) (q (w 0x95638082548843 0x9542d4842110b9 0x1d942cf42559022 0x95432482fe8843) (w 0x956408808701c6 0x35542b0870f0c71 0x10f41bc828f1cba 0x16843808145057e))))) (q (q (q (q (w 0x2aa401e443d92fe 0x10f422789551d5e 0xf221ec97f0b42 0x37c42d1c0150026) (w 0x195c3ac48019e2a 0x355420084c50b9e 0xafa32bc9dd0fbe 0x195c3808bef1122)) (q (w 0x222421e8a451002 0x1d6607182551e2a 0x15d4084870f154d 0x2fa42b085690cae) (w 0x29144448759089e 0x38c12a843d1e2a 0x10f6225895884ab 0x195e07187df1112))) (q (q (w 0x102316c62d01c5 0x1d662cf863907fe 0x1bc2400c03f18b9 0x173c15784d30996) (w 0x542d381450c76 0x20043ac862d07fe 0x1f9478a80e30c86 0x1d6607186430c5b)) (q (w 0x180c11987011761 0x2ea41c081450c86 0x112c04281fb036e 0x21c31d82ff0c72) (w 0x3c5407186430eb2 0x28ac316423384aa 0x38c12a86430466 0x95615b86408467)))) (q (q (q (w 0x38c301c1990c75 0xf43fc462d8466 0x291474380110eb3 0x8cc2d385a1094e) (w 0x25b23fcc0e30c92 0xddc3ac8cd1148a 0x192411987f9028e 0x95471a475981c6)) (q (w 0x2fbc2558e4307fe 0x169c2d084c513ba 0x1c04119862d0eb2 0x1f0443844c581c6) (w 0x3c642138d550b52 0x1f7c1e68edf0c82 0x51c1b982bf0332 0x192c38081d9098a))) (q (q (w 0x1d64752869f0466 0x1316071862d0c92 0x4c72e84cd1be1 0x192c26280e30e02) (w 0x2a8a266c0e30c5a 0x39740ee806d13ba 0x133400d80e30e02 0x38c316864b098a)) (q (w 0x8e611c8b1c898b 0x2fa42528a450b3d 0x27745f78e42899b 0x133432b814712fe) (w 0x1314380808707b2 0x13d455444cd8466 0x27741bb8ac48c5b 0x192c380859f0b4e)))))) (q (q (q (q (q (w 0xf64103862d0c76 0x1314043823301c6 0x12944c544c5899a 0x9940bb8ba2899b) (w 0x180a0bbc9dd0b9e 0x131411980e30c86 0x169c2258e6a8eb3 0x190c3ac87650c72)) (q (w 0x2fb23acc0e3098a 0x326c31d47c180d6 0x190c1198759145a 0x25fa119c0e3098a) (w 0x216211cc1470472 0x27fa262c7df094e 0x1a7433a47599682 0x1fa448e47f984b2))) (q (q (w 0x20465898ba88fd3 0x2e8a0e9c1d319cd 0x30944ee8bef04ca 0x1a7c024843d0ffa) (w 0x3ac23fec5f3010e 0x29142688c25087a 0x1c3c3fe8be910b2 0x13e431c84f7010e)) (q (w 0x13de07187010466 0x133410383d91021 0x8cc710808709ee 0xacc31d44f781c6) (w 0x2046157863a8ffb 0x21c607184f7057d 0x1ff430189ed1aa9 0x38c31c88711cb6)))) (q (q (q (w 0x18e2438c4f70466 0xc8a448c5ff1aaa 0x97c33d859d13fa 0x16741c049559be2) (w 0x27b4041840113fb 0x38c119866504aa 0x5cc09980e684ab 0x2e4388816f0646)) (q (w 0x15646aa855f028e 0x8cc2ff82bf04aa 0x192c028870109ee 0x1a7c02480e30c92) (w 0x255415f40e790e2 0x38c27b823301ce 0x4c4aa8dec81cf 0x8cc27b80e702a2))) (q (q (w 0x4ce27c863881cf 0x190c09980191121 0x13de3fe89ec84ab 0x180c12a88010022) (w 0x8cc07386430266 0x190c09987e501c6 0x39e11980e301ce 0x8ce3e08bef1f09)) (q (w 0x1bc212ac2090c7d 0x112c31c45598a46 0x21c630187388e23 0x39c07188010e22) (w 0x13343b289c29123 0x1336448801301c6 0x169c252849902ed 0x5c0a3897f0022))))) (q (q (q (q (w 0xafa0bbc0e71846 0x38c0738c230cae 0x1c2439a465782ee 0x39c6118177099a) (w 0x20c2208638899b 0x200600a88009123 0x38c40083a51c5d 0x200607384cd0bee)) (q (w 0x200400883d109ed 0x13342fb80e30fca 0x10432044f781ce 0x23324aac015022a) (w 0x1d6445bc8b70392 0x228a3accc0514a6 0x343ac89050622 0x1c5c380816d0752))) (q (q (w 0xf441d287370e2a 0x1442fb85d112aa 0x38c27b86490c96 0x39c26685f5021e) (w 0x4c2288c26801b 0xf44261416d8036 0x19240b6800d0022 0x13342fa85f709ee)) (q (w 0x1cda006c0e701c6 0xf7c65e83118e2e 0x38c40086570bee 0x39c00683cf060a) (w 0x22c188863a8753 0x8ca103c3cf040e 0xf7c65e83a5069a 0x51c0bb837b0bee)))) (q (q (q (w 0xf3c10383a90032 0x39c071800d060a 0xc046fd8c68801b 0x38c00686430e76) (w 0x129c44a400d81ce 0x5de1ff863881cf 0x26d2103c4510c71 0xb2c15c42338bee)) (q (w 0x664412425384a6 0x2282165ce9b07aa 0x27cc47b88df12fa 0xc465658b4c8603) (w 0x1d5c1d4c1c31511 0x342c0a382328987 0xea119c3a50fb2 0xe8a266c011002a))) (q (q (w 0xe9468584f78bee 0x1c5654487568caf 0x228222cc4590295 0x18b41c94717833a) (w 0x3aca1c9c8951dd6 0xf4c711426984d2 0x25fc29d80b88eb3 0x11a29dc147021a)) (q (w 0x385a230c4b508c2 0x2dbc6344327864e 0x81e2fb82068fb3 0x12ac4ef806b138d) (w 0x226446f48019796 0x22661cc8c2c904b 0x389c00889559a16 0x17dc3a087d8936b)))))))) (q (q (q (q (q (q (w 0x15641be49c38dfe 0x166412882cd0a1e 0x250a1becc450b8a 0x143c37845598d06) (w 0xde40a28bb10f82 0x1c0c3fe88110702 0x270c3ec8c690e66 0x1bfc5af47d98bee)) (q (w 0x1c4a4ffc7d91387 0x82c16886f10526 0x169c27784f50c7e 0xcca149c085028e) (w 0x1e2c0fd83339476 0x3114149863b0e06 0x1c442108c690b52 0x317c4ff873918d2))) (q (q (w 0xa4e37f87d91846 0x3c4a210ceb70c71 0x1c4e37f871187a2 0x72c5dd86ab1cc5) (w 0x349c30680290652 0x342c58586dd0dae 0x2b9c309867f0e06 0x1e6401885071656)) (q (w 0x1f6c00e87dd0f4e 0x2d9c71383df0022 0x17dc0b685d10e26 0x2e0438a41cb8dfe) (w 0x1c565448d608daf 0x72e37f81cb16bd 0x18dc0a28be100dd 0x12420085a509aa)))) (q (q (q (w 0xffc33283808fb3 0x1b7c37487d90b3a 0x3a4471387370dd6 0x1f02332c1cb0526) (w 0x10a419184ab0e06 0x199415f8083028e 0x1002332c5f702da 0x1b7c15c80490c6e)) (q (w 0x389c39b8251059a 0xf441fe42519d22 0x4451d87dc87fb 0x31142cb825107fa) (w 0x17dc0b686650b52 0x29b2128c2930396 0x1264320806f17ca 0xddc77582bf09ea))) (q (q (w 0x16844bf814506e6 0x10f400a46658b3e 0x1c0c199878a887b 0x19942d48c5f0c8e) (w 0xa4c39c87350dfe 0x72e0e582511846 0xafa128c33313ed 0xe8c15f42938bee)) (q (w 0x72c1d282930667 0xe8e4ae878a8397 0x1bfc60287031e26 0x1f662d4885c8ccb) (w 0x37dc47e89651679 0x23bc19288da92cb 0x99a192c8c51202 0x169415c814900d2))))) (q (q (q (q (w 0x27de00c83ff0c6e 0x1c6c4ffca791d1d 0x289e6918ef104c6 0x1bfc375873313ee) (w 0x59474646eb8c8e 0x16942a381490b02 0xadc32083ff1dea 0x1bac43a8737021e)) (q (w 0x17dc0b681cb0e06 0x1bfc33280190c8e 0x36e46db81488dd7 0x6437589f78092) (w 0x191c51346eb8396 0x1bfc33281cb0e06 0x1bae2fb86eb08a2 0x1bac5b387030261))) (q (q (w 0x191c2fb81cb0dfe 0x4c60e580db0cca 0xd642c081650255 0x151c0a48dc90e06) (w 0x3bd42d283fb0412 0x640bb86390c76 0x72c095c20700a2 0x4c463486ff175a)) (q (w 0x4c60e580db0bee 0x14ba0bbc4550f15 0x180a098c1310396 0xf52103c59f0eca) (w 0x13d431f43fb975a 0xfec1e9820118d2 0x34bc30143fb8e72 0x105c31c44558e72)))) (q (q (q (w 0x129c23e84c4882f 0x1bfc20b84510032 0x4c43f682930396 0x1cda23ec5f702da) (w 0x131633d8bff056a 0xacc39b86df0ce9 0x129c22886410332 0x2f7409584c5898a)) (q (w 0x17dc14987ed08fa 0x4ae09881cb0dfe 0x136c22881990c81 0x4ac39c833d1386) (w 0x270a095c1310396 0x2c52098c12b0bea 0x15a42b0856f072e 0x308c62f82bf089e))) (q (q (w 0x22820e5c12b0bea 0x257438d8e7f17e2 0x1c0c3c5856f1de2 0x354409b8e690a8e) (w 0xebc2fa859f0b42 0x11f60e5812b172a 0x113440085390ac5 0x2e540cc85f50c82)) (q (w 0x34bc68e83928a5f 0x14bc2fa8087089e 0x4ac0e5847d0b8a 0x17d461183328397) (w 0x1b7c4f782be8667 0x167c2d08207093e 0x81e26d8739067a 0x16a41c9c7031ed1)))))) (q (q (q (q (q (w 0x4c42fa8333040e 0x4ae09581cb13ae 0x17d43818c0506ad 0xe3c46a41318256) (w 0x203c44387cc8397 0x96c7458378840f 0x2a0446043338026 0x2b9449c8927121a)) (q (w 0xccc0ed83578846 0x315c5b2806d0f82 0x91414886f088fb 0x2d941ab824585a2) (w 0x1bc23e850f18ae 0x261c464435788fa 0xc8a1abc35711d6 0x13c26680d51eee))) (q (q (w 0x16747b8826488fb 0x1e2a297c37b06f2 0x3542978e911132 0xccc23e835706b6) (w 0x1614035806d0f82 0x4c402c85f708ae 0x4ac2e885f50dfe 0x1ccc5d88f8888fb)) (q (w 0xb4429ccb0f0de2 0x1744037835700a2 0x389c25540518a1e 0x5140b985a50646) (w 0xb441ac41738bee 0x5cc03780510a72 0x1642c2847d0a1e 0x17dc37f81310e06)))) (q (q (q (w 0x14ba028c12b0bea 0xccc1e88323028e 0xccc4da81738bee 0xd5e2fb806d0f82) (w 0x12ac1c082ad1c4d 0x1bc437685a50e66 0x17dc03786a3028a 0xb4440c8e8c88fb)) (q (w 0x1a429c819f059a 0x16041ab850f08fa 0x17dc22b80510a8e 0x1c0c098812b00b2) (w 0x5ca028c5f50dfe 0x14e20b9c06d0f82 0x143c23e8069059a 0x14418283df02e6))) (q (q (w 0x4ac02c85f708ae 0x17d437f87030262 0xccc3ca87dc80a3 0x5ce201841b0f82) (w 0xbe41abcf9b1271 0x389c16686f10cfa 0x5cc287806f083e 0x4ac37f80590bee)) (q (w 0x1c0c0a284030262 0x1446498db90852 0x5ce3818f0c80a3 0x106e4a682f7139d) (w 0x37d220fc68304c5 0x23f446b82db0672 0x1e7c62a452f883e 0x214c49388fd11ae))))) (q (w 0x1604088841f1272 0x14bc01180bb0a8e 0x14e65b285270e06 0x359c3e884df08c5) (w 0x23f446b843113c2 0x24e44458927121a 0x2d942978023083e 0x107e29c84030e06))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,14647012050793696116740),(5,999919526484476058),(6,136903896236219),(7,3209985700643312181268),(8,13825851539),(9,13825851555),(10,13826023598),(14,1080970574069645424),(15,8744815139666842198179),(16,145140366901257),(20,9408713264989821378611),(21,1148594558451811162241908863297452767048679428),(22,6107619398),(23,8633913988394261430325),(24,106663500726279),(29,106663500726409),(30,999917327796682898),(31,106663836401810),(32,109414427410578),(34,145138219417609),(35,11953868503918762827842),(36,129758010237125),(38,11275534473),(39,13423018121),(40,631420150424230165208574263483),(44,1117025214377279707),(45,15089778950057228369924),(46,855785096552456355),(47,584377218714082317750443999394),(48,18610733552688431046819396696963940356),(49,1049465171914481850),(50,1941557),(51,188186834760201105790816354310),(55,13691617436),(62,14942214005766452543494),(63,8523669583),(64,968374537346662553),(65,106664373272722),(66,113812473921682),(68,3800470662737129971748),(69,1148520721666203814),(74,126458200129553),(75,927843789900726333),(76,193141617416390632146481496068),(77,8892389092256921264297),(83,1270064574820999191),(86,10404224894390134603803),(90,116558635663509),(98,54832805016591036930521666209578516547),(101,4899495972),(102,10182836931263069331474),(103,10182981046451145187346),(104,10182981059645553156114),(109,15705284794),(111,3691421732),(112,810733705035423890),(113,136904634491092),(114,579387977797812130688010534940),(115,8670969634170376503442),(117,855786745148760218),(118,59379802611780),(125,10256632915856673923090),(126,10256777031044749778962),(127,10256777044239291965458),(128,14228602988),(132,100065759912082),(133,117657945956498),(134,117659959230615),(135,117659959222418),(137,544964694721716244),(138,13825851559),(140,129758144192675),(141,4464440851152175808532),(144,855784545655660693),(146,1144046262183968822),(147,8892389111500925165755),(149,1148544913271070920),(150,1582216134408617655570929517903876),(152,77077876491552913522073800),(153,127558852796623),(154,57730893611823982583005188),(156,104465885880343),(159,6107602964),(165,72544109439018734414512264),(167,1270046982970499095),(168,2039860),(170,109956867629073),(173,38385682421260333545996292),(177,14757773576731113988114),(179,129205167120559),(180,74960411403112717592232086),(181,8486488679886760657016),(182,1040449175492821155),(183,120409074032801),(184,116562058395732),(185,136355147063416),(186,9408794353975390855252),(187,8633936516291559407642),(189,144294678647088453969743795054987790475282),(192,427872753006354440),(193,139650057699387),(200,32989107314727),(203,8486502191234996043950),(204,13825990823),(207,1319068),(208,1319064),(215,1342132618984276011),(218,968380583385440407),(222,7315496992),(229,1035926877187317819),(230,10773132750418941878306),(233,66196215737755668342677667),(234,117661972127830),(235,151103151426616674620679737151574912401412),(236,98967322140834),(237,4706088536082561941140490478174344),(238,98967590600869),(243,69825900961833),(245,10323003935430875534498645089957017381335975641092),(248,9150409311109021220904),(249,10847144907794660253730),(250,102264782700636),(259,8486047271590558130231),(261,819750800968704162),(262,1035923583082487970),(263,1035927981128999074),(264,1004415978279469148),(265,574473698252265855907775398024),(267,279253966779727917),(268,132506654793897),(269,12628761323979081256974991411682344964),(270,571987942156083236),(275,128655343591482),(277,102264782700629),(279,267424669824864621921466359824),(280,15704948821),(281,631420452507994005091478945844),(283,101716705083529),(284,8634076146023695605907),(290,72846340857881498182033544),(294,737844302162181460226912567322),(296,9150639002940381397084),(297,8670825494791568302246),(298,1044962120432017583),(299,102266795950134),(302,129206442090659),(304,842274297670394025),(305,12483723372),(308,39216972425023949205077171292744253602),(311,1342130966160039973),(313,14462675240287337824262),(314,252231819259592726),(316,72846340749794557503545480),(321,1053941830285353125),(322,7010614031155620708506),(327,103915929772188),(329,1148544913539555502),(332,7600896326866750611492),(334,1248969692575340761729498305158251585948663812),(336,129196777496626),(337,17115291237435968183102322621240442884),(338,77682376290324982141395107),(339,56631023476761),(351,15503835310),(352,571991241563504671),(355,117658147291287),(356,11216124826914795126824),(357,70124745031655347157541000),(361,97318457409704),(362,131954214576300),(363,131953275027624),(377,136355146301525),(380,7248601156),(383,127558852616366),(384,529894558580180412243697418296),(392,927843790034944063),(393,126457663045734),(401,103366643802266),(402,9150422830158267613304),(403,265742618141597716),(405,69822679687203),(409,1148531167295135907),(413,15053047611840715653192),(414,1058467972921188538),(427,128658296963174),(431,1080990364607701016),(433,1148531167496429731),(438,753681),(446,328070753847187018647241839318549872992431),(453,847518162059437576351500300422174919658356740),(454,418867204697006109),(457,14295711836),(458,3136275286093304504340),(459,100065961246871),(465,12819267692),(466,1148547112294113455),(467,12685099188),(468,117571246064819421315121156),(469,69825095983126),(473,32989308715039),(481,802861),(483,69826572116015),(484,571987942693027871),(485,126457461932231),(495,1148531167227920438),(500,7158066364011812626526),(507,102266125508775),(508,54832805004209218575325648462906163267),(509,77077581330136384457359529),(510,77077249243705412815380655),(515,69826169856070),(518,5704884297),(519,1080990368768450646),(522,12027736546106405347394),(523,9150666051477522923695),(525,579410951151723296298000334868),(527,2765610947133002806784084991491276542990598190),(528,8560329699376724771013),(529,631424381922790167652928487592),(530,69521425973122233628549320),(532,990912328102273171),(537,409875400551030809),(540,12027664488512367419458),(541,127008023060649),(542,1040451923600761006),(552,963883583378350274),(553,1035941177416278210),(554,9408884439713913979062),(555,1035945575865450695),(556,4868352778575833903359497019629704),(558,8523751527),(560,11953868506667340546057),(562,62129789821002),(571,77380624486820779138736310),(572,129758144348323),(574,347128061999388572161764619729994503381164),(576,6862945459537556488245),(587,970579147049783329211019296774),(592,9408830389920308936850),(596,119860459299015),(599,1486240109874995269),(608,16107839691),(609,14457038082340969068441912090527055876),(610,42374031008260920417884470719788155055),(612,8744598963036303360154),(614,113261375930505),(615,5172628540037113112642078031437944),(621,1148550411903000783),(626,172882053737965714429857608114666477846534),(635,9408897943915122516155),(641,6308864073),(642,59927142178848),(644,12396716465226540220488),(647,114912791199944),(648,131955422773452),(656,14647124667723489001476),(657,15906611389),(658,1067475172176011466),(662,46734814511125),(669,4503237215339999710603413199978643),(677,14462751801482010001480),(684,136355146301549),(685,7527127369369341255836),(690,128658296324181),(700,544968543952085028),(702,1080993117883719884),(705,64684394357916779757895700),(714,64382716206256697879199880),(717,7822347335441199775906),(721,999917328602087570),(728,45),(731,34088551882790),(740,14832845012),(741,8670969634171584471212),(742,270246767524896803),(754,56630956449871),(757,69825901322319),(759,2271830445472209030954462866440196),(769,127558852657343),(773,873800593164091484),(790,1040445327000658083),(810,140204444623038),(811,77077691956552682310107188),(816,1067481768373346498),(823,569483248557709473859642834972),(828,131953878335546),(834,7181344845),(839,873799495061880978),(847,16108069098),(848,129205368479919),(859,1053942376886542399),(869,698225990808482368784529850389),(870,7248076835),(873,876635),(874,5839167565),(875,1906761929398107536298709671264260),(877,1080994217395060890),(880,70730056473658056587542548),(901,495455339820146730),(902,1004423127924138158),(904,1148554260528980143),(905,1148549860670529711),(906,1906761929397996855834267413954564),(907,102264782405665),(908,542280003897311733915718041763),(914,69826371084375),(920,1058467423165186204),(927,70125667467950870230540484),(929,14351864145614343290884),(930,382838407678042137),(931,14499438098204019703812),(932,1769969080590188548),(933,14794631044877875544068),(934,15089787958356128956422),(935,9372026955621683495024),(937,3252489),(938,1144046262184214612),(939,14315015698961427202052),(940,1148544910854840470),(941,14610163604140780027908),(942,14794640053176776130566),(943,14942204997467551956996),(944,3186967),(945,14351918195407746891782),(946,127558852665547),(947,14610172612439680614406),(948,2089303612203088261587729672962052),(949,3186987),(950,1085496716369977517),(952,3219733),(953,3252501),(955,3219749),(957,3252503),(959,3186971),(960,3219739),(962,119989023840512291612180484),(963,72543445338204482248130619),(964,3252517),(965,12819267636),(966,15089670863666976956450),(967,3219787),(968,7181082669),(969,3252519),(970,15435915332),(971,3285319),(972,106663500726277),(973,140202632208559),(978,572004985123258393),(979,106663500726289),(981,14631469164),(982,3252549),(984,3187015),(986,3252551),(987,9408843898519027040310),(988,131955221184621),(989,3187019),(990,132507057873052),(992,13758865588),(995,873800593164091450),(996,15705211066),(997,3187055),(998,4464621005034888495108),(1003,113261375848472),(1004,16108044509),(1005,113263120859208),(1006,1053948976305422442),(1007,127006613454994),(1008,12080996517),(1010,127558852657315),(1011,972895730032459922),(1012,8855491114250145751124),(1013,1245189),(1014,1058468522811416789),(1015,16107651164),(1016,986391685037940893),(1018,132506923384988),(1019,188421),(1020,132506923262125),(1022,127558852403371),(1026,1085496715363246236),(1028,8523382168581989261462),(1030,9445818463005818871979),(1032,127558852419759),(1034,1040449724778733735),(1036,13825851543),(1038,51682885541955),(1040,2292105426830165765949484571869188),(1042,6863008549519455879222),(1043,873798394140835894),(1044,954869784503271508),(1046,927843789497974876),(1048,1080977173287223470),(1050,851279295821291666),(1052,8634062631925674623125),(1054,32988570394649),(1056,129207314800813),(1058,1058466322244468931),(1060,508939747201572905),(1062,3959857193),(1064,56630352207925),(1066,8191322751511597342882),(1067,1058448727910678691),(1068,131957167587530),(1070,16108044380),(1072,112712425365650),(1074,16107782253),(1076,70125667485961969869537416),(1078,3210012722792375951385),(1080,1148545463832264910),(1082,140754602614959),(1084,7969898764534040240278),(1086,67103315980307128996012040),(1088,121510263562396),(1090,119860593279066),(1092,122060489261253),(1094,32439150133274),(1096,8560329692227818504338),(1098,999919527357005970),(1101,92369178271801),(1103,100065759666233),(1115,900818892795478053),(1190,100067638714425),(1191,100066833408057),(1192,129758144274627),(1193,14462598659850004201478),(1194,70729761379811470490222738),(1195,2089281327771555914135819929124868),(1196,986402131136774339),(1197,1040453574143418569),(1198,884789),(1199,925749),(1200,1148538865957069002),(1201,1148547112361484495),(1202,8855491099959246028853),(1203,20106662739861172024098361800296284164),(1204,8707921675158453280930),(1205,1541626551262151142884897198227460),(1206,1062978719374139562),(1207,490946789235949621),(1208,62129588461606),(1209,14499483139698522718212),(1210,1053941280126369860),(1211,109963645780040),(1212,7382818854),(1213,117661972774998),(1214,3210012722792375926809),(1215,999920078253678739),(1216,2089303614319446410256819423412228),(1217,9408897943914652590243),(1218,140204444623070),(1219,876597),(1220,7382851658),(1221,129206173786275),(1222,463901551501918253),(1223,53881774612516),(1224,32439351549988),(1225,1121523315238314150),(1226,1121496924677259414),(1227,968391031363518614),(1228,463924643528065103),(1229,1040449725718405270),(1230,98959805005829),(1231,6912770084),(1232,843781),(1233,495452590436900937),(1234,745532),(1235,1148538315932745878),(1236,69826572509246),(1237,824258248953872534),(1238,8523571262),(1239,837769598329880628),(1240,14966317118),(1241,8523489359),(1243,1058466323385409690),(1244,753723),(1245,5839167493),(1246,69824827506767),(1247,7584145444),(1248,8523472958),(1249,140203840487637),(1250,8523472928),(1251,102265051635863),(1252,131953878474810),(1253,7932928714643200041113),(1254,131953475821620),(1255,128654940938292),(1256,1080990366889836646),(1257,1040432131384615062),(1258,127558852731081),(1260,8523538494),(1261,1148521271623344282),(1262,14832795821),(1263,8634076146023695663258),(1264,6912786470),(1265,508966138702258250),(1266,69825095778335),(1267,1884165),(1268,8523571255),(1269,69825901346895),(1270,986392784549527699),(1271,584378731015203607187629138075),(1272,925788),(1273,102266796671027),(1274,50583642497050),(1275,70730757621106483138085010),(1276,119988322814695694584037380),(1277,140203504656559),(1278,8228234256806036594858),(1279,9150639002940381397052),(1280,97927160848398211208609861),(1281,508965588677877833),(1282,8523595831),(1283,745525),(1284,1040432681274646678),(1285,14361993221),(1286,8523538487),(1287,14227791877),(1288,8523726903),(1289,132506654941350),(1290,499933647257067552),(1291,15704367109),(1292,50583642497056),(1293,15503769639),(1294,1040449724912951449),(1295,968391031161823382),(1296,50583239729188),(1297,127558852665545),(1298,999917328803635350),(1300,127558852731075),(1301,127558852731087),(1302,127558852403363),(1303,70126220762173494508462216),(1304,2576143350272859703850055873200134),(1305,59380205264969),(1306,71032472540147332377280711),(1307,116560447119414),(1308,753717),(1309,876636),(1310,463922444504809545),(1311,884821),(1312,876629),(1313,1040427732599865507),(1315,414379000178581529),(1316,837768495261007924),(1317,579423041849193380587272323224),(1318,13355507750),(1321,62129588314185),(1322,884741),(1323,66524413337636),(1324,30788003479560),(1325,122060220710935),(1326,15705219164),(1327,6308888601),(1329,3209985700644520247321),(1330,7010614024558081294502),(1331,30789882757156),(1333,7896017163163164786740),(1335,100616455241791),(1336,7584178244),(1337,571987942692929558),(1338,5030567484123171598338974484332696),(1339,1121528813870375103),(1340,876604),(1341,8523538463),(1342,139650124464241),(1343,7248453692),(1345,3800452665382795788326),(1346,3209999211993493815321),(1347,7181402172),(1348,14351958748145626693636),(1349,6577299529),(1350,69826169856038),(1353,11216124833512066236456),(1354,9371999958213174616116),(1355,8523726935),(1356,127558852468911),(1358,427893096052129848),(1359,8523571259),(1362,8855491096660711178348),(1363,1044962120432017571),(1365,53881908928562),(1366,152462120391747042126262166423945588293636),(1367,50583374045204),(1370,12818833502),(1371,69826572542046),(1372,5719862356479637961961729977188370),(1373,50033618231376),(1374,50583374045252),(1375,5704925252),(1376,50583239802953),(1377,62129789829161),(1379,51682885672982),(1380,6308986905),(1382,109407715909717),(1383,6789226069122697846866),(1384,56629412667433),(1385,270246767524913172),(1386,1548380),(1387,97318457401512),(1388,1144046262183952436),(1389,463922444504834121),(1390,60480052191267),(1391,8523595807),(1392,65289927183393321821347976),(1393,1040415),(1394,69520245232821147942993936),(1395,62128715956297),(1396,495452590436704297),(1397,1144016572014460980),(1398,128654940790836),(1399,128107803091042),(1400,65289890294415920855195784),(1401,2576076493047298329823473377001476),(1402,8043600154838470156311),(1404,9150544428997608276117),(1405,8523538517),(1406,968391031162069145),(1407,7896107292886314451095),(1408,126455917600820),(1409,62129588461638),(1410,14027415752),(1411,69826572509278),(1412,6174498869),(1413,6577430605),(1414,8080646800014078025881),(1415,9445818460806661603504),(1416,7248502861),(1417,16108044477),(1419,1941596),(1420,1810485),(1421,77),(1423,69826169856094),(1424,69825163124761),(1425,6174670873),(1426,62128581582873),(1427,8855473100950074122326),(1428,3800308533151081578531),(1429,7584178212),(1430,954865384107655252),(1431,127558852354211),(1432,9408879931715770310831),(1433,932356736383549611),(1434,14646948997100780822546),(1435,136353670447224),(1436,1053942376483864633),(1437,62128111820870),(1438,1080966172331425828),(1440,876580),(1441,7584202832),(1442,2285845),(1443,544969643463712790),(1444,6308986909),(1445,8855247864892739960891),(1446,113262181335098),(1448,8855473096557598195780),(1449,1810491),(1450,62129655382057),(1452,270248416993779748),(1453,17114579007),(1454,1582161660512826952449269436645382),(1455,140204377506014),(1456,52230963560504),(1457,128656686538949),(1458,15705358435),(1459,9408956492909703970936),(1460,17115798315011754492918573829604900868),(1461,50583642480713),(1462,9445818460806795616425),(1463,140754602647727),(1464,265743168031834150),(1466,139654083887213),(1467,128655343566909),(1468,62129789821008),(1469,62129588461641),(1470,6107603004),(1471,69824827285535),(1472,770077),(1473,463922444504735766),(1474,1040435979876753577),(1475,11953976594708134690852),(1476,2287648496959042740265),(1477,981901272838471763),(1478,131955623305300),(1479,1058459725174702275),(1480,8634040113371674280004),(1481,113261912899638),(1482,140202431144126),(1483,743126927623495730),(1484,1906774305775632447755372191596548),(1485,1058450378654703779),(1486,8523726939),(1487,69826169856091),(1489,986391685037899923),(1490,884827),(1493,6107398173),(1494,127558852403369),(1495,9150666051478663528614),(1496,130304812941468),(1497,981891382267494493),(1498,423386197420040217),(1499,698225385201770832913307500562),(1500,1058450378654703791),(1502,83419017873729301931819029),(1503,968356391780466759),(1504,837769594772381754),(1505,884813),(1506,579420621525194965370460889138),(1507,14631469149),(1508,9150666053125850693752),(1510,59380809244745),(1511,8523309087),(1512,8523276319),(1513,972894630654935093),(1514,6174449693),(1515,434205),(1517,9408875418768414425190),(1518,132506654728361),(1519,963886874597425235),(1523,1144030867007455301),(1524,129758144454863),(1525,8670969634721742831763),(1527,121510263496884),(1528,34088887427097),(1529,129758144110765),(1531,4169229903826390220804),(1533,77077876496054313656377531),(1534,65289853509026811628535944),(1535,1157557611157856458),(1536,1067454278904684692),(1538,16108044397),(1539,7248633924),(1540,8633950013894020661316),(1541,102266796236894),(1542,876603),(1543,112162871140533),(1544,9372026979811073187934),(1545,139653681233988),(1548,139653681234029),(1549,8523595835),(1550,1035950524204638402),(1551,21103583754033739709358545163446697988),(1552,132506654941382),(1553,140202632241327),(1555,127006881996963),(1556,128655075156022),(1557,968378385771602073),(1559,70729023113665776215015450),(1561,572013784102264911),(1562,34088820342832),(1563,8560293671679284551816),(1566,279255616248537126),(1567,139652608213087),(1568,819754099503210553),(1569,98967321780281),(1570,121510733455532),(1571,59927544922157),(1572,981902378591313972),(1573,132506654941375),(1574,126458065084500),(1575,5704925261),(1576,1237808428613900994150928904167164654137769990),(1578,53881573171253),(1579,770065),(1580,1144016572148334655),(1581,3468397758508429402131),(1583,140202632241335),(1584,50583239802947),(1585,7181320242),(1586,8523538491),(1588,127558852657326),(1589,508940846713184297),(1590,1085494517682479270),(1591,8523096095),(1592,745501),(1594,873797844385022036),(1595,968378385838825625),(1596,14026522716),(1597,102266795696182),(1598,999917878961954969),(1599,999917329071923353),(1600,328793561875292182),(1601,8670956115124821655739),(1602,963862687354896441),(1603,6107603017),(1604,6641584533402626654260),(1605,14351949740946371952644),(1606,14499559723433250127876),(1607,925787),(1609,128657827389637),(1610,59378191736873),(1611,544968544220520489),(1612,7584202829),(1614,574473699433001613256558190728),(1615,1144031965580017722),(1616,6308929565),(1617,1486237360290619461),(1618,32439351549983),(1619,128657222557782),(1621,8523579471),(1622,50033483923482),(1623,140202431078590),(1624,117572721930475793989894150),(1625,8892393620597372215465),(1626,6107390005),(1628,30789882683409),(1629,85232590967013040254640156),(1630,1148544910922014895),(1631,1144031967324389459),(1634,127558852616375),(1635,115708965659177771275718529090860410257412),(1636,954869784503271517),(1637,128656282812476),(1638,69824827531286),(1639,127008023060646),(1640,1058467972988494019),(1641,855784546662473897),(1642,132506655056073),(1643,46734143701000),(1644,9372026982009962094644),(1645,128654940856372),(1646,5704736821),(1647,10256777044239291965461),(1648,69825901289551),(1649,10441199443482421362692),(1650,14315164335341316472836),(1652,51682885197843),(1653,12629004730224578821920678820347691012),(1654,572008835897221152),(1655,8523395679380871372950),(1656,152461788084748095897293940472179914227716),(1657,51682885148691),(1658,118478235595455469220659206),(1659,84023812842954239150112792),(1660,117661570023510),(1661,1040449724778660002),(1662,1040435979809628329),(1663,283757564930498568),(1664,47834058006536),(1665,409875400349900825),(1666,66498779238544706291056787),(1667,129758144454851),(1668,696379),(1669,113261778681908),(1670,114912791191752),(1671,434221),(1672,139652204839005),(1673,34088820293677),(1674,6912581673),(1675,1541591888941272553707278082113540),(1676,9445818460806795608232),(1677,98966449619093),(1679,15839617099),(1680,30789882683399),(1681,127006882062511),(1682,6308864032),(1683,62128715800605),(1684,139651802579070),(1685,14647093112288856678418),(1686,128106796474565),(1688,127008023011494),(1689,51682885673030),(1690,972878684850667656),(1691,279798931323641768027426439172),(1692,62129655504975),(1693,1736721),(1694,10256777031044749778965),(1695,6308470805),(1696,51682885574723),(1697,50583642480708),(1698,12064512921968861904900),(1699,347126566536738914800173618847833730236552),(1700,69521130735124713849782326),(1701,66524413337641),(1702,8523364145387923792055),(1703,8523669551),(1704,13624737989),(1705,60480052076579),(1708,34088082022425),(1709,925781),(1710,7583793197),(1711,7583785005),(1712,14315096779698712215556),(1713,11990725945674023698436),(1714,483357),(1715,495452590168531014),(1717,118479416146543789985628166),(1718,5839142919),(1719,69826572173359),(1720,5503361059),(1722,846777897163325477),(1723,855784546259771542),(1724,117661368910023),(1725,1369123426731884569),(1726,1663350721258835474842090330963972),(1727,572004986935042073),(1728,5638722814242337950353095494139922),(1729,1751949734949642263),(1730,7583957040),(1731,118478825850722435089956870),(1732,131952670515240),(1733,83418980863148113956872210),(1734,423388948615307290),(1735,69826371084367),(1736,139652205330558),(1737,126458065797222),(1738,925741),(1739,999917329072120009),(1740,544969643463589910),(1741,6107619350),(1742,14351828114618972332050),(1743,5704687645),(1744,140202162643134),(1745,265743167897616404),(1746,696349),(1747,1040440378393026711),(1748,1148521271623344298),(1749,445889352217042980),(1750,572008835561701407),(1751,104466155413658),(1753,1148540514955804839),(1754,981902372685652036),(1755,15906717853),(1756,1053963273782206618),(1757,753709),(1758,14351972229807048187922),(1760,696380),(1762,1724175665335251888982071854546948),(1763,29139809910792),(1764,117659959255191),(1765,69825095983159),(1766,139650796011687),(1767,6044420523312590522178867751460883),(1768,8892389109849510027434),(1769,132506923524301),(1770,1751954682080706564),(1771,1085496717510803612),(1773,6789090952341407989793),(1775,1148606809614184701784756247753686521835814916),(1776,59380205002793),(1777,69825901346863),(1778,490942942623186994),(1779,6174728223),(1780,50583239802930),(1781,571987942693027878),(1783,47834460635158),(1784,129758144192687),(1785,571987942693027887),(1786,30789882757140),(1787,7248240693),(1788,884795),(1789,140754602909903),(1790,8523726927),(1791,139650124464212),(1792,5839167517),(1793,391859900986621981),(1794,101553901346193908850819104),(1795,8634112153377686962244),(1796,4026990609),(1797,139650191056955),(1798,140754602647735),(1799,14315177848892333588552),(1800,423386199232012319),(1801,12396716471273719922713),(1802,1080992567791370308),(1803,32439351549972),(1804,1080990368231964740),(1805,7248453709),(1806,696397),(1807,6936818014670272815186),(1808,127008559980710),(1809,1040435979809579158),(1810,91882494631631095138156573),(1811,1148540515224412334),(1812,843853),(1813,5167816745),(1814,1144031967324389444),(1816,131956832108646),(1817,1080990368768450622),(1819,1144050659156230239),(1820,1044962120431952041),(1821,8855473093253559672903),(1822,5839167556),(1823,34088887451677),(1824,1144046261109653599),(1826,64382716246790743994318996),(1828,1035926878462722105),(1829,53881774465043),(1831,696373),(1832,1035945570563047519),(1833,495452590437032015),(1834,1058450378587496602),(1835,32439284441110),(1836,6107602997),(1838,1040444776170946723),(1839,17114316895),(1840,50583239548948),(1843,1053968768722862148),(1844,12483518613),(1846,6862999526923884249145),(1847,963886880972759098),(1848,1053968770869780564),(1849,1080981572541087827),(1852,1144046262184001594),(1854,139651869827258),(1855,34088820318234),(1856,1053968768722042932),(1857,131957099610180),(1859,129758144225455),(1863,74962034712087604405026876),(1865,1144050657008746559),(1866,139653681233973),(1868,128657088397405),(1872,16108044348),(1873,136351656124469),(1875,131957100691524),(1877,128656686301252),(1878,1080992565913092188),(1882,106663500767381),(1884,136351522422845),(1885,38217880997402060284530815499711528988),(1887,972895730837864610),(1890,837768498012176421),(1891,70730646913616595026526302),(1892,117111814209588),(1896,1144016572014461054),(1900,579423041849062757504434585747),(1902,7010587003510207103145),(1907,579425458335557315676288254005),(1908,152464945569209933507054428774230420226052),(1909,120410147938478),(1910,8707921661966058643602),(1912,15704997980),(1914,990912328102264981),(1915,15705210940),(1917,7896134309536813359259),(1919,927843789497925787),(1921,136353267695736),(1923,8892186423676082929830),(1925,128655074820150),(1926,136355146793080),(1929,140204377505982),(1930,999919526551707795),(1934,127006881996969),(1935,7896062248093545185435),(1936,7896062248093947863195),(1938,1040444776909389970),(1939,579425458335611392959630000184),(1941,779216205366214819),(1942,129758144094381),(1944,1080966177230815324),(1945,788223404620939427),(1946,46734747664413),(1947,71031550027285117208395922),(1948,954863182198333499),(1950,1080963973643755579),(1951,117661972013142),(1952,9150620990741029388408),(1955,69521130789177803707940946),(1956,855784546259722390),(1959,1062978718367342748),(1962,1144013269855313977),(1963,963872583362273338),(1964,1058459173271142563),(1966,116560715554874),(1967,106663500800151),(1969,1053959974776815684),(1970,927846539149631651),(1971,12483723325),(1972,12483723356),(1975,116561655078984),(1978,21103583714416332946942206356913963012),(1980,131955623329885),(1981,50583239688221),(1984,927844339857784995),(1985,69826169856087),(1990,8744815148463807750298),(1992,34088820318250),(1994,1049460773398061206),(1995,680074332206211080),(1996,873798943896707223),(2001,15052921508301967499330),(2004,6577365069),(2005,6174670877),(2009,66524010586129),(2010,14832582836),(2011,6913015815),(2012,4161208349),(2013,1058458075168858268),(2015,8670956115124821647541),(2016,29),(2017,314465484770814726244317315076),(2018,8892389109851255054537),(2020,129758144454819),(2024,113261375979560),(2025,4161208337),(2026,14315015703909229527044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466443 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c5a68c0d0fb9 0x107c14b8e270022 0x17d42fb85d10256 0x14409886cf0dfe) (w 0xdf2028c6ff02e6 0x1d8a1bec5f707a2 0x358435c86bb1bce 0x1e6401887a71ace)) (q (w 0x1f6c00984310fba 0x389c1898cf90022 0x107e2fb85f50ba2 0x16a420f837d1de1) (w 0x1640288c4504d6 0x146098812b0dfe 0x2c2c35581951041 0x349c5bc86dd0c1a))) (q (q (w 0x24ec283867f15ce 0x203c427890b1272 0x270a098c09516ca 0x194378437d80a2) (w 0x1ce4158878b083f 0x167c0438d0d0e06 0x4ac37f805900a2 0x14439c452f86fa)) (q (w 0x160600989548a73 0x2624336816103ad 0x26847938a790d06 0x94404a8b0b06ae) (w 0xe8a0ebc94d16ca 0xb440e782950cfa 0x1bc0d1826b03ae 0xddc2c084990942)))) (q (q (q (w 0x317c29c83af06e6 0x25fc1b0812b0922 0x14bc2d08eeb028a 0xdf438180510b3e) (w 0x1c6c20d41d78dfe 0xe8e4f98ef104c6 0x1c0c29c83af02ed 0x75c02885a1026e)) (q (w 0x257438d83e482ef 0x3bc473f8e6d03af 0x1e2c35186f10576 0xebc2d081370e06) (w 0x2e5462f89c700d2 0x20641cb849909de 0x5dc21285690ade 0xf2c297837d00b2))) (q (q (w 0x4ac37f859f0b42 0x16a452e405180a2 0xa2c5d1405180a2 0x169c27786f10502) (w 0x21f20bbc1470472 0x5ca145c42708be 0x236a028c0510dfe 0x15646fb41739472)) (q (w 0xf2e6ca81ea86fb 0x2da220dcd4911d9 0x2ac07c86f709be 0x350451e84631ace) (w 0xbda212c4311706 0xe1423185b70546 0x395c2838ca50762 0x109449488f711a2))))) (q (q (q (q (w 0x25344f9899d0836 0xd2c18c42a3812a 0x1bdc0ca83ca8837 0x153c6a086af0c1a) (w 0x27c0af85bd1ace 0xa46fa850715ce 0x742188b830672 0x342c3d387990062)) (q (w 0x443ed831319f2 0x17441d289831c4e 0x23a21e5c5f70bea 0x23ec189820710ea) (w 0x19f474342079276 0x2382212c2631062 0x23cc3ed87cd10ea 0x137e3ff890f10ee))) (q (q (w 0x115c42284250e6d 0x1442fb87410796 0x109637f85f50256 0xa8c43a8e271061) (w 0x81c26f85d10806 0x1442fb87410796 0x109437f85f50256 0x3cc02242a38e06)) (q (w 0x357c4b987510616 0x2c2475185bd0b7e 0xec4449881b11b6 0x85438188ef05c2) (w 0x119c3a088751e82 0xe9421885071202 0x2d9c49e892b128e 0x4ac02882a31222)))) (q (q (q (w 0x1c52022c6ff0bea 0x1c7c319827d034a 0xe6417a8a3d0dee 0x1e6401884310672) (w 0x33e468580290f4e 0x260c00887db0626 0x343465942a3874a 0x325c33e88bf0ce6)) (q (w 0x23ec0e583131bee 0xab437843cb91aa 0x109633986751a1a 0x28f4261cd0f0985) (w 0x359428187990062 0x4467c8d0b0532 0x19f47e48425169a 0x25422b884504c6))) (q (q (w 0x109214cc0590796 0xa643ed82630cfa 0x211438182a300b2 0x1bfc2fa84570ba2) (w 0x1442fb80450256 0xe9471382a28533 0xa8e2fb85f50ba2 0x341c1e5c67d04c5)) (q (w 0x1dfc65d874288af 0x140c04e827d0eae 0x3f240418a571a82 0xc4c131867d1702) (w 0x249446a88fb0396 0x203c42788871216 0x310c1f641cb8b0a 0x32cc38d86050576)))))) (q (q (q (q (q (w 0x118c27e8f690de2 0x118a26fc67d0862 0x25cc4a984ff085e 0x295c19c827d194a) (w 0x211c47b88d11aca 0xa5c28184df100e 0x2232217c09504c6 0x1e743c1826f027a)) (q (w 0x9f4679875f0e96 0x25dc52b82f70b7a 0xb6c13183b31702 0x23344798339070a) (w 0x10bc3ff8877120e 0xe1632f8585052e 0x9f4302838b00c1 0x295c2318d410a06))) (q (q (w 0xbdc04f8b81105a 0x2e0c19c82db0e3e 0x1e9c3cc80310862 0x4c67c8d0b012e) (w 0xe145a680110fb6 0x174415184570396 0x1bfc02c86cf0bea 0x1442fb80450256)) (q (w 0x23ea030c2990806 0x1c0c03040979bf2 0x534261862480c3 0x1094545867d0f7a) (w 0x216c40d86110dfa 0xb6c488892b1126 0x16449e890111b6 0x2d9c26785f50e06)))) (q (q (q (w 0x17dc022812b00c2 0x2d7c022c6ff00a2 0x1ee46fb40618dfe 0x172a095cb4d1a16) (w 0x144022814d8ff2 0xa661e58e868397 0x4c5a680290541 0xcf43c582990022)) (q (w 0x1840e58739075e 0x258a022c051008a 0x1840e580451f6a 0x151a022c70300a2) (w 0x156a028c0d50aee 0x1e4411740618fe2 0x1e9c022845b1a16 0x4471387dd0c26))) (q (q (w 0x302438185f70026 0x743ee867f1656 0x1c4c71380110026 0x13424440d58bee) (w 0xf4c78941cb8cb2 0xe441cf88ca8547 0x3ab475085bf0eb6 0xfd462b80470f5a)) (q (w 0xe1674180270dfa 0xe121c5c66d124d 0x19621c8c9f308b6 0x307424284870096) (w 0x1bdc4b28a6a87eb 0x309c21385270722 0x3014102863b0c9a 0x127404183f50723))))) (q (q (q (q (w 0x13042bb85d1095a 0xacc5898294884b 0x76432c8641055e 0xffc24284870096) (w 0x1094255806f0036 0xa5626085770d3e 0xfc32c83ff0909 0x48410481fd0406)) (q (w 0x374260829507a6 0x1bfc2bb85471dea 0x3542fb85f5008a 0xe445b28384852b) (w 0x5242d2849d0106 0x116c293806b095a 0x1002157c9f30ba2 0x11cc31d43918882))) (q (q (w 0x20c7928205084b 0x3bd42a38391085f 0x227453188c888af 0x31044f9896511a2) (w 0x130e3208f1d03be 0x11422b84ab07fe 0x137e60285f70bea 0xe1675685bd0709)) (q (w 0xabc26f850796ca 0x11422d852713e6 0x17d414a80d50ba2 0x25944b888d6855f) (w 0x77c0fe8aa513a2 0xabc1e9831f1c46 0x3542fa82950216 0x28b47534295980a)))) (q (q (q (w 0x100c20c89f70106 0xa5606a8045052a 0xabe25d84b50c0d 0x329c2a784270985) (w 0x27cc60283850dee 0x18ec2398546896b 0x388c1048d231d6a 0x116c29384b507a6)) (q (w 0xe1415189f288e7 0x149c028847316ca 0x1744022845b0dfe 0x6400b80d50bea) (w 0x30144ba4385852a 0x27cc25a850688e7 0x12d41e98f20896b 0x50c05b84731c8a))) (q (q (w 0xe1420188391b72 0x11422d8527052a 0xa5606a85f50ba2 0xa521c2c3ff1839) (w 0xea462a42958e06 0x11c3d48ec90c26 0x2cac311881d055e 0x1e64018867f0c26)) (q (w 0x33e45a6801d0fba 0xa5471380110026 0x11422d852701aa 0x1f642fb85f50ba2) (w 0xea65728bda852b 0x1bfc14a80d51791 0xcb400740d58e06 0x3544e1400f833a))))))) (q (q (q (q (q (q (w 0x15ac2bb853a81ab 0x3c4684295808a 0x8ba007c89d1192 0x386430889bf1a1e) (w 0xc4c022845b0f72 0x195a117c0d5074a 0x190406a822f0e06 0x44020801d0f4e)) (q (w 0xe944c18e27022a 0x290a117c5f701aa 0x1bc12e84790522 0x374253849f0fbe) (w 0x15dc028854708ae 0x11ce253839088af 0xacc3fe864d175d 0x12d677a867b0a8e))) (q (q (w 0x43469182090849 0x109629f842f0172 0x1f7c03486db08f1 0x368c2c140e181c2) (w 0x3e4f9894d001e 0x240447783271159 0x2cc3ac800f11b6 0x10942a380bb01c2)) (q (w 0x1bfc22b84b50b3a 0x11cc11785f70bea 0x1c0c02280d50526 0x3861e98d768167) (w 0x3bd425384c107e9 0xc02193c5770a8e 0xebc3c58ea31c2e 0x38406c806f04a6)))) (q (q (q (w 0x8b47ac8eb50106 0x121c24281cb046a 0x129c24f84c1070a 0x17dc05d853f1dea) (w 0x11411780b3064e 0x36606a86ff0bea 0x1bc0e781f71eb1 0x1694253849f0106)) (q (w 0x129c77641cb8292 0x1ac03488590d4a 0x13041c28488839f 0x72c2d28659009a) (w 0x3c4a116c1cf0292 0x2e42ce867b056a 0x35437f85f5021a 0x17dc06c822d0546))) (q (q (w 0x17d411780b3064e 0x4ac37f804501aa 0x2ce381822f0bee 0x236a06cc5f70255) (w 0x352095cea3129a 0x2ce4e180b30fda 0x2252116c35b0479 0x13dc008422f894a)) (q (w 0x1f7c2368a2c846b 0x94e2fb8f250526 0xc9e2fb83a516a1 0x39121fac2f913a1) (w 0xa440348f371032 0x106402486590d4a 0x19f41fa4291883a 0x116401d825d0cea))))) (q (q (q (q (w 0x14f42fb85f50522 0x106412983270a8a 0x3540598403008a 0x13422c425d8dfe) (w 0x3640e781cb0cb2 0x150429e832704ba 0x1bfc2fa85f704a6 0x2cc20c840301aa)) (q (w 0x3cc72b40d9808a 0x229c46a88e911f6 0x9020e5c2f9124a 0x3645af41cf86b6) (w 0x7244e640d98dfe 0x94e17c86271b12 0x6643018d2d0c81 0x1243fe867484bb))) (q (q (w 0x27cc18688248523 0x7fc10483251882 0xa3414382b903be 0x97612e82910d4a) (w 0x2bbc129804b1939 0x43420189d10c22 0xa8c29e841d0a22 0x167405c80e904ba)) (q (w 0x441d2854510b2 0x35437f85f50bee 0x36402280b3083a 0x2ce38186ff16be) (w 0x20a06ac2cf1db9 0x3661c88a13040a 0x77c31988870751 0x184147823f021b)))) (q (q (q (w 0xb3c0258c9d0a1a 0xf442fb80450b0a 0x1642fa80dd0a7e 0x94e5b280b30dfe) (w 0x1d6c46b81c51181 0x32e443341c595ca 0x1eb40e2425d90d6 0x189412880470b7e)) (q (w 0x19f45b28e0714aa 0x253412e84ad09aa 0x1bc1ba8a64838b 0x2bc423881c500c2) (w 0x1614129820f15f2 0xf44022845b0a4e 0x167406e853f02de 0x5be21386ff0bea))) (q (q (w 0x16140b7810d0241 0x109c5b283d10bee 0x167400d83ef0802 0x2b92086c6ff1e1a) (w 0x2d944a68e8f04ba 0xa3c0258f8102df 0x3074199848b0706 0x164786810d0106)) (q (w 0x1bfc2c2859d01b2 0x17dc2fa80b3008a 0x43606e853f07a2 0x37408682850645) (w 0x20d4191410d87a2 0x362086c10d1a36 0x3662178c2107fe 0x3c1a122c24503b5)))))) (q (q (q (q (q (w 0x514030806f06ea 0x11d4122820f038a 0x6c1f7840108de 0xf4422d85270b0a) (w 0xd6c2ce80b300b2 0x6e02285770dfe 0xe0c38c81f702dd 0x6c041833304b6)) (q (w 0x36437f83d10b0a 0x2cc2fb810d0a8e 0x3bec0b4401b808a 0xf442fb86ff0036) (w 0x4342a385770216 0x27fa00dc5f5008a 0xc7c241835b0426 0x96c3f082b308fa))) (q (q (w 0x36bc1c083830f82 0x42c1e8801b0646 0x36402c85f50aee 0x1142fb810d0a8e) (w 0x1bfc78680b30dfe 0x191410288908037 0x2ec1d140619426 0x90a06cc5770a8e)) (q (w 0x1bc424181db03ee 0x43616780691b6e 0x71611e87e10571 0x57c3a58aad02c5) (w 0x2c2c274898d02c7 0x26bc7db89e10c62 0x25344ce8ef106ae 0x1bf400780a518ae)))) (q (q (q (w 0x2db20edcb6513e6 0x90c0e284830e66 0x1c6c17a41c5859e 0x399c13189af0c42) (w 0x76c0ef81c51de2 0xd6c00780bb0a8e 0x149c4f9894d01b2 0x1744367804508b6)) (q (w 0x1bfc02c85f5052e 0x17c03740d98166 0x12140ec849d0dc6 0xe14101803f03fa) (w 0x151c77a80dd0242 0x3840b4403f8aee 0x1cdc01f810b00bf 0x17d402286ff07a6))) (q (q (w 0x240201fc0b3074e 0xfc06c88db06fa 0x11403080590036 0xff400dc0b30dfe) (w 0x39141ac812e807f 0xd3c025827880c3 0x6c01f80da81c3 0x6c71385808037)) (q (w 0x11ec578401b8bee 0x80c0fb86f106b2 0x67c38c8049059a 0x51412d8bb1075a) (w 0x17d437f83d10666 0x1142bb80b30bee 0x16540258358807f 0x4862bb810f025e))))) (q (q (q (q (w 0x59409080e11ccd 0x20e44fb8149145a 0x100c37f85f5007e 0x11420c80830166) (w 0x250a01fc01b1b72 0x80c0fb816f14f2 0xe0c14787191cba 0xf44199814504b6)) (q (w 0x36e437f85f70b0a 0x3c2c38d8c2e8243 0xd5c77882f90f2a 0xf4c7a4416593e6) (w 0x4844fb8a2d02ca 0x100c2fa803f0216 0x4dc02284190106 0x3aa01fc01b1b72))) (q (q (w 0x31142cc8ef107a2 0x1064041803f0b52 0x100c75580450036 0x2b9200dc5f70036) (w 0x1c0c00d403f98ae 0xdec3e084aa8037 0x640a3842907a2 0x19f423786f081d7)) (q (w 0x3c05d82630a8e 0x3643228c211022 0x3ac02280510166 0x17d42fb801b0022) (w 0x22b47518a8481b3 0x236c480892b11de 0x1bfc4f980d90243 0x3ac02280510bea)))) (q (q (q (w 0x3662fb801b0022 0x13202fc3d300bd 0x3074133848901aa 0x1094036850d00b2) (w 0x3ad42d285470956 0x3641e9805f058e 0x6400b85f50dfe 0x3ac02280510166)) (q (w 0x1462fb801b0022 0x17dc00883fd01b5 0x146381801b00a2 0x11ec06cc3cb0de1) (w 0x1bc166859508fe 0x191402c4169883a 0x308423580d882df 0x67c0b4805f02ca))) (q (q (w 0x3bd437f840302de 0x3ac05b81371926 0x36e40a1806f059a 0x440228051083a) (w 0x6e05985f70036 0x14206cc04b047d 0x6e381801b0a82 0x3a8c13186831dcd)) (q (w 0x6433086f080a3 0x43416581490906 0x151c2bb835b00a2 0xf4c1e88c4b1cd2) (w 0x1ce41d782b10f16 0x1140b7859f0b42 0x6c05980870dfe 0x36c00d8c228033)))))))) (q (q (q (q (q (q (q (w 0x15dc03040198032 0x15ac5254051833e 0x142c39f4061808a 0x13342868bfc81b7) (w 0x36c00984ab0082 0x3ae2cf897f1dd6 0x942086c0150b01 0x434285848f0096)) (q (w 0x3ac62f85a90aee 0x1bfc0b780190aee 0x3ae00d80b3008a 0x8e40a380db0b4d) (w 0x5bc2bb80eb01b7 0x6c37f80450166 0x1ebc7e9805a81d7 0x278417c83f1008e))) (q (q (w 0x1fac2df85bd06ae 0x1bc40ef867d1472 0x9ac02682d11e56 0x13d4751806f0912) (w 0xddc28584990942 0x1ce408683af0f16 0x116c2938c5f05fe 0x5144bf859f01d6)) (q (w 0x5bc00d80190b42 0x3ae02280b30dfe 0xa1c1bc8a390f15 0x94416886f11762) (w 0x16a40b7810d0a16 0x36a086cc450b8e 0x36e0598045052a 0x317c06d80190219)))) (q (q (q (w 0x2cc0b7801b01d6 0x151a06dc6ff008a 0x1ce2075c5771cd2 0x36c00c810d87aa) (w 0x8a418d41498036 0x1bc4244823705a6 0x36dc255850b09ea 0x107a035c06b00d2)) (q (w 0x12240b2c04d05a2 0x142c24c84f500de 0x1e2c775806b1dfe 0x15ac16380190e72) (w 0x167c0758d1b0a8e 0x2cc37f816f01b6 0x52400d85a1008a 0x16a406d8ef08033))) (q (q (w 0x12c73340198032 0x2f12035c577091a 0x189c46b86e105e2 0x2d944a68f0b0f2a) (w 0x23bc751886c81b7 0x36c46d892b115a 0x365c0358739075e 0x2d8c27a87650a16)) (q (w 0x1bfc059816f0b3e 0x1ae02280190806 0x43a075c01b18be 0x52662f8f15172a) (w 0x372408784c902ed 0x5241e888191b2e 0x43e62f80b3008a 0x5ca0a4c2ff0089))))) (q (q (q (q (w 0xebc1e8814901b6 0x43c02880610e72 0x16a42e38c450a86 0x6c0b78c5f01d6) (w 0x6420186ff0166 0xbfc7334061808a 0x5bc2bb848d0096 0x21c27a84030dfe)) (q (w 0x167c5b180b30a16 0x36e022801b0032 0x1232035c01b00d5 0x1bc29e878b02ca) (w 0x75c74040eb883a 0xb4c0fc831b0642 0x50c37880850576 0x3bc407580691b6e))) (q (q (w 0x1ac39c83af1446 0x142c6cb80db058e 0x16845b184f5010e 0x1bfc00d816f0b3e) (w 0x2cc02284190806 0x3bc200cc01900c2 0x1c0c00c85a900c2 0x6e08e88628033)) (q (w 0x13f42bb8a5f0fad 0x133402084890916 0xe944c182351c4e 0x114059816f0032) (w 0x1862fb85d10dfe 0x1ae37282ad0ce9 0x3743de8f2d1bad 0x2cc02285770a8e)))) (q (q (q (w 0x3760a18d0481b7 0x5e42ce83cb0ce5 0x4841d3800f0176 0x374085805f13e6) (w 0x1841d385f50dfe 0x3e00c80db0342 0x3c02fc7bd1e9d 0x2cc02280191f8a)) (q (w 0xa8418f8310801f 0x20640098b4d0052 0x389c68581150022 0x17dc00c8733001e) (w 0xebc15040dd80c2 0x4c5a680290e6e 0x3c7138d0b0022 0x1842fb801901ba))) (q (q (w 0x312007c0190fda 0x1d5c3dd87431512 0x1a6469f8cf30386 0xbe417b85790d2e) (w 0x1844014832f0732 0xc4c3cc80310f4e 0x8cc1ef8c6919f2 0x133c1d28983046a)) (q (w 0x5bc00c865f0b0a 0x17d42e886ff0166 0x3c20c84030bee 0x3761e58061808a) (w 0x13f40bc818f0c19 0x5bc06e86f113de 0x106437f85f70ba2 0x3c2a28061074e)))))) (q (q (q (q (q (w 0x1147e2805f00d6 0x1cda035c0b30032 0x18400c806b0532 0x70c36b86fc80c3) (w 0xbe431386970d32 0x1e6401887a70c22 0x4c67c83130052 0x5bc6858c690022)) (q (w 0x2cc2fb85f50ba2 0x3c20c84030dfe 0x165c3b6400f808a 0x2cc0078061188a) (w 0xc02007c7030032 0xebc3c58df71d46 0x15ac4f787390cfa 0x3f1437f80db0a8e))) (q (q (w 0x2cc3cd8087008a 0x3c2d08e6919a2 0x21c2030c019074a 0x12c0e5406b810e) (w 0x20c6a38f5903ba 0x50c33e86e3056e 0x27bc39a873900d2 0x21c7e2853d00be)) (q (w 0x1e6c0b7806b074a 0x3c2d0801919a2 0x18420186ff0166 0x6ec4cf40db808a) (w 0x20c33e8f59012e 0xadc15880b70de2 0x15845ca856308d6 0x18420180db0ad6)))) (q (q (q (w 0x1140b7806b010e 0x168466880b30dfe 0x1c0c00c83a5001e 0x1842e3805e80c3) (w 0x11405980191f8a 0x1ce40e7842280bf 0x168462f814500a2 0x454022816f18d2)) (q (w 0x2ec17a81bb0076 0x4c014881905ee 0xce41cc8beb19a2 0x3c0598f031a16) (w 0x644b186ff00be 0x2d345ad8e7e808b 0x342c2d08137008a 0x644b1805f001e))) (q (q (w 0x53405940458e06 0x642d4800f1ed2 0x2462007c703008a 0x245448e89051406) (w 0x294c45b8b2a8033 0x1460078704808b 0x318a02fc64d1c71 0x19fc6fc40618a26)) (q (w 0x34da04bc00f11ea 0x19c5aa81c701ea 0x23cc205805f116a 0x19fc5298a710d0a) (w 0x22ca059c297167a 0xba417080670eb2 0x29c434286fd0816 0x105c02f86131656))))) (q (q (q (q (w 0x35b44dd8ca10166 0x3a469984270a26 0x25c2e88c57158e 0x3c2fa897b0e22) (w 0x286c184405f8e22 0x23b479e832f05c2 0x2b1c21380e90eb2 0x247449488ff1a66)) (q (w 0x17d438885d100be 0x2fdc475405f801e 0x2b1c07487591672 0x204c4a0892711fa) (w 0x174402f8c571236 0x17e388800f0bea 0x3c02f8711166d 0x2604162821a80bf))) (q (q (w 0x25c456186d90d9a 0x38ec21a867f0d4e 0x2b1c65086851332 0x268400c85131a66) (w 0x315c5b281311d8e 0x1ebc162878c8033 0x280456186d90d9a 0x2cac53886a712e2)) (q (w 0x246c48e89190cfe 0x1441758a41012f 0x1892059c05f001e 0x7ac3b486910382) (w 0x36e21a80f901ee 0x19642bf804d0295 0xf4c18c8cd30696 0x266462780db11d6)))) (q (q (q (w 0x2cc4a089391942 0x2b1c6b6842701d2 0x25c28989bb1a66 0xbac14b85f70032) (w 0x17d462b8b6500a2 0x6600785d100be 0x1b6421c82c51a89 0x326433f840b0a02)) (q (w 0x2dec6508b0316f2 0x249c4948b271c2a 0x644928807122a 0x17c00785d118ae) (w 0x192c5d640198bea 0x233c42688b9009b 0x25e1a68cbc80bf 0x38c47a870100bd))) (q (q (w 0x17e0078019001a 0x1202022c04d0089 0x232c309867f009a 0x232442688b28167) (w 0x234463588ba81bb 0x27cc06e83b100c2 0x1924059804d1532 0x3402f8701008a)) (q (w 0x6400780e30bea 0x213402688c0808b 0x11438088fd11ae 0x3c00c800d01c6) (w 0x25043098b4a808b 0x11473988ff0e02 0x64007800d0bea 0x3dc17280b08033))))))) (q (q (q (q (q (q (w 0x19c09b8a8919e6 0x2a2c6a0837b1ac2 0x2e041c1827b037e 0x184c341871f0c4a) (w 0x246c48288b911c6 0x200c43d8843122a 0x100415989fc808b 0x332a02fc0830c82)) (q (w 0x2ec1c185350822 0x17c0a380b906f6 0x2b1c69980e9084e 0x12402fc5130ba2) (w 0x1145b7816d0dbe 0x17dc00c8bdd07a2 0x12600785d10bea 0x5b4024842100bd))) (q (q (w 0x645ee83d1008a 0x3c2e885f50bee 0x1262fa800f03aa 0x243474c84111721) (w 0x2f741e880450092 0x3c2e885f50032 0x12653c891a808b 0x1d641a58aff1a45)) (q (w 0x114104808b00a2 0x303447a40458bea 0x1143e4405f9236 0x131c2144045801e) (w 0x303c28686f10a46 0x51c4f6837b055a 0x303447b406187a2 0x3082058cd33124e)))) (q (q (q (w 0x25ea058c0b1084e 0x2c402f40b39a66 0x5bc516889100c2 0x642e88051008a) (w 0x2b92022c00f0bea 0x14643d891b1ce2 0xf4400780450b0a 0x1865208ec680bf)) (q (w 0x3c2fa80450ba2 0x360c6b0405f80be 0x198c34586fb06de 0x359c5c0871f1e8e) (w 0x24141c48b830862 0x245448d891911ea 0x17c030880310f6 0x3c2e885f5008a))) (q (q (w 0x10d43a1405f8b0a 0x3ea46dd829c80c3 0x315c01f8e991942 0xa5c4dd8d331ada) (w 0xf44028851316ca 0x11436785d10b0a 0x3c00c805f08b6 0x249c30c8ae4807f)) (q (w 0x161401f892510fe 0xfe1e880450bea 0x1464a18a41123d 0x147c5448249176d) (w 0x18202fc77f0df6 0x1bf42a782e905ce 0x1a2c344875700be 0x23d41c48b811bf2))))) (q (q (q (q (w 0x210c48d8e711232 0x4b202fc80310f6 0x1862dc8ca11bce 0x16e471e8a87055e) (w 0x10dc4dd8039052e 0x2c468488fc8163 0x17c0598d9318ae 0x3c01f85d10b0a)) (q (w 0xfc4bd80450bea 0x195201fc5f5001e 0x6401f80e314ee 0x1e1c47f4019801e) (w 0x1161978c3c807f 0x348c0ef88e31e72 0x37e447a405f8c82 0x19f421380b30163))) (q (q (w 0x1cdc15b8e870c82 0x17d41d285d10e82 0x114205cc019001e 0x17c68382b31426) (w 0xe2438f867d0cea 0x17dc2fa800f11ea 0x3084262405f874a 0x3762fb85f50c72)) (q (w 0x174400780b300bd 0x37421383a50bea 0xe9405c8b370032 0x259a02fc00f0032) (w 0x359c2a786af0a3a 0x7b407b80f90ed2 0xcbc1708c3d0616 0x21ec40188e31e72)))) (q (q (q (w 0x4e431940b99086 0x33cc5ae40dd8aae 0x247405c88f481d7 0x1846ae40b9922a) (w 0x379c30382af1a6e 0x23fc7ae8ca11c7a 0x28dc4dc40619376 0x184085c96701eb)) (q (w 0x10dc21a89bb18ae 0x2e4059803912f6 0xa5c3a08875040e 0x6ac674817a80c3) (w 0x344c1b4836b187a 0x3ce419782e11f72 0x245447a88e30712 0x1d34157833a8173))) (q (q (w 0x10c471e8de70c0e 0x23ec7ae80b3086e 0x42a087c83b10e6 0x10dc21a89bb18ae) (w 0x43c6c980b30072 0x2e44bd86cf052e 0x1bdc06e410b8cbe 0x24541e985d10a9e)) (q (w 0x58a06ec00f0bea 0xce417b899104fa 0xaa087c38905b6 0x334c45c83430766) (w 0x20a404e810f119e 0x16f433e8d071f92 0x10c45c089b91bf2 0xe2406e8437086a)))))) (q (q (q (q (q (w 0x210c48a891911ea 0x1b3c14b880310f6 0xe940b5810b07a6 0x3c2e885f50032) (w 0x379c075409d8b0a 0x2cc21b8aaf158e 0x3d7456488731076 0x37600487ce8167)) (q (w 0x2746c98d090165 0x1842c2810b060a 0xe9402f816b0bee 0x17442fa82970032) (w 0x641d2897b001e 0x28d202fc00f0bea 0x180c320867b0c92 0x17dc2fa82b7056a))) (q (q (w 0x238a030c00f01c6 0xe9447a83891092 0x195448e804d1172 0x17c071801900c2) (w 0x2134467409d801e 0x23d445c809d012e 0x3c071804d074a 0x23ca04bc01900be)) (q (w 0x23fc31c864915ce 0x342447b8f5d159a 0x38c0308655012e 0x17d400c83a500be) (w 0xa4c00cc00f0ba2 0x36c358897880bf 0x255c2898611189e 0x3dc21b843501f2)))) (q (q (q (w 0x342c4d58fd080c3 0x18240ab8060812f 0x1865578ac71a66 0x1f6c2018c790911) (w 0x1642898adb0a62 0xc401d8061003a 0x4402087a70f32 0xc4c00781710026)) (q (w 0xf7c6848b4c80c3 0x174402f8cc900c2 0x17d467c800f02e2 0x640098e270022) (w 0x1904071405f8bee 0x44009804100be 0x17dc00c8e27022a 0x9b41b34019801e))) (q (q (w 0xfe202fc38707ca 0x3dc31989570816 0x177c30885130a9a 0xb84150804880c3) (w 0x27647a88e30712 0x21c0358a130989 0x308c3e48739056e 0x3c2a4801916be)) (q (w 0x36e2ef8e108167 0xf44075c0190e71 0x43e00c8b5e81f3 0x42c090c32f16c1) (w 0x1f244718f390712 0x161447a810f0f36 0x6407c8549001e 0x356c01f412d8166))))) (q (q (q (q (w 0x38c43cd85490c22 0x2cc00c80f9001e 0x1846ef403f825a 0xcbc06087bf0f0a) (w 0x237c678874d0ece 0x26ec4dc8dbb10e6 0x144c6b685df0bb6 0x104c20885b9155e)) (q (w 0x42c6c98e3d0816 0x1b3c3cd87c90cbe 0xa5c2c2812d007e 0x6407c8549001e) (w 0x29c02f403f8166 0x247c1d282f280bf 0x1524059803f02d6 0x39c041403f801e))) (q (q (w 0x3c07c87c880c3 0x2ce00787c8814f 0x1ae03586df1d0d 0x289430781030e2d) (w 0x1bc40308d0d09fa 0xac40438fc90ce6 0x3c0318f5d162e 0x645ca873500d6)) (q (w 0x2dc5a985a08183 0x1bc40308d0d144a 0x37e433e8fc90ce6 0x18c15880870182) (w 0x25ec5ca873500d6 0x3c053810f007e 0x115201fc01901f2 0x1ce439a83d30e12)))) (q (q (q (w 0xfc0718019001a 0x92c336403f801e 0xd46f7884680c3 0x176c69940638072) (w 0x6439a406b886e 0x26246c3866c814f 0x1efc5448ca301b6 0x25cc02d87570346)) (q (w 0x16a42de897f0942 0x28ec3098c070736 0x200c2c280490d06 0x3c48d884310f6) (w 0x5d41978fb909ae 0x1ce41d7800f11c6 0x2de52080498032 0xc2c4be80f70199))) (q (q (w 0x1d2c3ad87750f0a 0x144c6278dbb0816 0x28e4073ce030183 0x23ac59c8f63155e) (w 0x26ec05b888b1d32 0x6439c83af00c6 0x249a024c00f0092 0x3c02489151482)) (q (w 0x317a024c00f0f92 0x2582024c0490032 0x12405940b787f6 0x3e6008868e8093) (w 0x126024800f00a1 0xc43cc8e4f0181 0x4400980150f4e 0xebc70185130a66))))))))) (q (q (q (q (q (q (q (q (w 0x3c0ba8e3d065e 0x4400a80131992 0x3ac007803f1726 0x14426d8b5e80a3) (w 0xf7a028c0490032 0x30618283cf195e 0x169c4ee81450e61 0x33e4081c4a512c2)) (q (w 0x6400780c100a2 0x3c0a028c049007e 0x6400780510206 0x82a028c049007e) (w 0x114433a8641036e 0x30632286470dbe 0x253418485b904ad 0x39c71e410393e6))) (q (q (w 0x3d7446f832f0a66 0x144c3fd883b10e6 0x39c02280f481cf 0x18ec0ef810305d6) (w 0x1d0404e897b0182 0x1ce439a83af067a 0x144024803f0032 0xe240904045801e)) (q (w 0x2e447a88e31e72 0x1e0402f8cc6813b 0x7bc0f6895301ee 0x2dc47e98e030616) (w 0x1ac06d82e10762 0x144c4dd80f500c6 0x17c19780f480bf 0x25ec6c9809d169a)))) (q (q (q (w 0x197c01f8585008a 0x11600780510092 0x1ce419e83630b35 0x124022800f00a2) (w 0x18ea022c019007e 0x19ec4208bff07ee 0x50c3fa405f894a 0x276252822f0b4e)) (q (w 0x6402287350e82 0xafa022c0510092 0x3c022816b007e 0x2cec48f40b980a2) (w 0x109c2228911001e 0x19ec4a383f70c82 0x2e4252884100be 0x144022816b0e6a))) (q (q (w 0x11600c800f0092 0x27c2024c0110b45 0x122028c8ff1eba 0x17e022803f0032) (w 0x99476c8bef1745 0x3c042897f13ba 0x2a05cc03f0032 0x48c152830306e6)) (q (w 0x42431c87050252 0x2e400b86410366 0x10f44d3856116be 0xfc6d0844f1bf6) (w 0x11400c888900be 0x278448c400b801e 0x30431985648183 0x1c140e881b903be))))) (q (q (q (q (w 0x173c26986f105a6 0x27740a283770172 0x2d7c2cf85a700b2 0x13d422484f1172a) (w 0x11401f8019084e 0x2c5b2800f00be 0xc0c14181d28017 0x132c27d4059981e)) (q (w 0x48c02c84990b3e 0x2e400b81090252 0x17c01f870512b2 0x15844d3800f1112) (w 0x2e02280190016 0xddc04287bd12d9 0x2fec4c58145028e 0x2c25289b7195e))) (q (q (w 0x317c02f8045001e 0x274059400b8032 0x2c00c805f16be 0x4443084aa8017) (w 0x11616b8268802f 0x34071864b016d 0xe9c0224059801e 0x50c03780590e02)) (q (w 0x167c00b80850932 0x1a7c007800d0b42 0x2c39d885c802f 0x5c3168362808b) (w 0x10f402285a90b3e 0x1cec07180191112 0x3401f80eb07aa 0x5e053800f0016)))) (q (q (q (w 0x15f2022c3ff08a1 0xafc2528be90a4a 0x640718017130a 0x2e007800b007e) (w 0x25a007c6931c35 0x1bba00bc819022a 0x22b200cc69d17e6 0x5f4185403f865a)) (q (w 0x1aa4232405982fe 0x25e1758f6880bf 0x276051815d12d5 0x248a053c40f1259) (w 0x14ca059c5150a26 0x17fa05bc0b3178e 0x2e2a05cc5fb0016 0x1a0c49840c18166))) (q (q (w 0x31647058bc081b7 0x304059891481cf 0x30665f800b0167 0x2062075cbb50f49) (w 0x2c06d40f598da 0x1b416941039832 0x2c47341098a1e 0x42e2ee85d311e2)) (q (w 0x3634087c4e30929 0x1600280a1195a 0x1bf2050c0a31bd1 0x28406682ef1baa) (w 0x12f43ab874b0eea 0x1c74298827f02ba 0x225a050c51516fa 0x3b2090c8830016)))))) (q (q (q (q (q (w 0x31c29941238822 0x2c3c0848d188253 0xf601e8cf88213 0x4439789d90ba2) (w 0x3e2096c0150026 0x1a3a07cc0150026 0x54009801106a6 0x38343a287c68263)) (q (w 0x5400980110e76 0x342c09887d7066e 0x4e640c8115132a 0x5400885ab1051) (w 0x291c07188850026 0x4c00a80111052 0x265468580411e4a 0x4c43eb8819022a))) (q (q (w 0x50e00980150022 0x264c0a4c3950fb5 0x4441480c9022a 0x342c3eb8013002a) (w 0x524685414b9fa2 0x3f4440c8115132a 0x4c00a80111052 0x15c42fe85608293)) (q (w 0x33e40a580e30292 0x32419b80410286 0x265468581310fae 0x3e41a88819022a) (w 0x5400888290272 0x15b43f340c98026 0x32637f80c881f3 0x38a098c57110d1)))) (q (q (q (w 0x4402081150c7a 0x20a209cc013002a 0x540098011190e 0x342a09cc139110a) (w 0x20a42088ad10e02 0x190c18986511fa2 0x5400980110272 0x3cc66641398dfe)) (q (w 0x10401d81308287 0x193c00980150022 0x21a2098c1390fb6 0xec09c87db0c9e) (w 0x4c00a80110082 0x2c68188848077 0x15ec3eb81431a52 0x1f6c41485130076))) (q (q (w 0x4c00a80110272 0x1bfc0648b9319f2 0xec07c81308077 0xee00a80130022) (w 0x2c92064c0131d7d 0x31a407188850b56 0x3e4414803b003a 0x1f6c00980150022)) (q (w 0x3242ba87d70ae2 0x72064c0c90e1e 0x54008803b07d2 0x32467c85dd0026) (w 0x1ee45d2401d9a52 0x7400588850076 0xee00b8826803b 0xf62e885dd0079))))) (q (q (q (q (w 0x28143978a6f104d 0x4c0088819022a 0x4c008803d002a 0xce40ad403d802a) (w 0x16d42d98ce48193 0x1e9c3cc87210e3e 0xf4694800b110a 0x3e60088013002a)) (q (w 0x16cc2c984b30e39 0xe741bd8757026e 0x1d8c07c83830736 0x45432083130bca) (w 0x1043d387990062 0x146c00980150022 0xf4694800b110a 0xebc1ef83b70772))) (q (q (w 0xc4a07cc03d1a52 0xa437e82bf0c22 0x4407c8311002e 0x146c10a80150026) (w 0xf4694800b110a 0x2ecc1088048802f 0x440208819143e 0x33e40058013002a)) (q (w 0x5e01e8d29002e 0x1d8c6c684e31959 0x1d5c1db83b9026e 0xe6c1ef84bd06f6) (w 0x182c38e85310706 0x14542d78b7d1b4a 0xc41d780171052 0x4c00887a70f32)))) (q (q (q (w 0x34a40058885002a 0x14546f44017807a 0x70c29086fc8093 0x16cc17a896f0eb6) (w 0x28e41cc895d1f72 0xc419c8029042e 0x18c207cc7a70f32 0xf941648191053e)) (q (w 0x7bc27586c88263 0xfcc319862f0b1a 0x1bf4172874307e2 0x1e240e685210c4e) (w 0x2ca209cc6110f96 0x1f1c1ef813905c6 0x184409883890e36 0x25cc3d086410626))) (q (q (w 0x1a0c346875b0eae 0xc408a8697188e 0x85402087a70f32 0x44009801501f2) (w 0x34a400588851f72 0x5c00e8f03007a 0x34a40058885174a 0xcbc01d4131807a)) (q (w 0x4c00880f90262 0x85400e8f03002a 0xf4694800b110a 0x2ecc3054017802e) (w 0x2c00a80130022 0x188404e87228077 0x4fc7d485310816 0xf7c01d403d8b5e))))))) (q (q (q (q (q (q (w 0x6fc01e8c748077 0x34543d387990062 0xa468580171fa2 0x184400588850dfa) (w 0xa600a80130022 0x13a41f880dd0d91 0xb94171808913c2 0x184419881e915d2)) (q (w 0x2d044cf89bf0076 0x3f443cc80310052 0x184437e8727002e 0x4c008801d1e06) (w 0x2ecc5644029802a 0x65c2e88a1f0fae 0x20a402089970c56 0xa428d8cf90a2a))) (q (q (w 0x221400a80130022 0x18d2014c8190016 0xee4f586c109ce 0x14c46ac82c31919) (w 0x3f43ed856b1052 0x1d1c3be842b07e2 0x33e44a9875d0ace 0x17442a6818b0d86)) (q (w 0x281401d872d0c66 0x37ac37c86fb05ca 0x7a41dd832b061e 0x1e9c3cc80311032) (w 0x4c00a80110082 0x3f441a180291a52 0x5e00e8f03002e 0x29bc014812d1a51)))) (q (q (q (w 0x206408a8017104e 0x4600a80130022 0x4600882bf0625 0x4e39582ab0e5d) (w 0xd401b8275106d 0x41443c8ae0802b 0xd2c63b40178096 0xa606c822c803b)) (q (w 0x248a018c6470415 0xbc768403b8016 0xf625b8b54805f 0x2482020c4451841) (w 0xb8c6e240d98b5e 0x3e65f38e2c81bb 0x1bb433984ef0021 0x191c39e86ef059e))) (q (q (w 0x4b65d28936822b 0x19f409684a50021 0x237423b8fbe825b 0x191c373871f0732) (w 0x2e9449b869b0e7a 0x4c608a867d0432 0xe6446e83d91f7d 0x24dc33d825f0e3e)) (q (w 0xb645cb4139974a 0xc8c46e80290706 0x2c140968dd103fe 0x4c437a81390ce2) (w 0x51434d873d0c8e 0x252c1978ba5126e 0x1ef433e821911e2 0xcbc4784029822a))))) (q (q (q (q (w 0xa46fc8902825b 0x42014c1150cfa 0x18e2041c0850106 0x20a042c4c70952) (w 0x4208accd112fe 0x338c0a7413187a2 0x50e1ec83788273 0x242a0a4c3af1709)) (q (w 0x39520a5c90f08ba 0x174c57a4163879a 0x25ca0b2c54f0aaa 0x7ca0b4c7470812) (w 0x3420b5c6110c2e 0x34608e811f013e 0x1bc206bc0d70105 0x2c46e416d85a6))) (q (q (w 0x234462485dd02df 0x1bf40d6863282e3 0x1a0c46041738c36 0x348c022867a82eb) (w 0xd7c4574177856a 0x5fe5e38a3882f7 0x2372085c10b11c9 0x1bfc071418b8776)) (q (w 0x65e51c815081c7 0x67e03c807b0d8d 0x18220d5c00b1265 0x376a0acc15902c2) (w 0x6ac72041b38176 0x188a0d5c5490ba6 0x6e637b871d0a52 0x23220e0c5131379)))) (q (q (q (w 0x51c041418b8316 0x34e0698082828f 0x20a083c1070105 0x8c04e40838282) (w 0x5063938c10813b 0x5a05bc527016d 0x25a00bc34f0ae6 0x285439640978b72)) (q (w 0x8ac0ce8af31f86 0x1a6400589031956 0x14540dc8fa911f2 0x1fec439883b0dee) (w 0x38120e2c1110b72 0x4442dc822b033a 0x1a640e5c9730f86 0x31c208871d0d1a))) (q (q (w 0x7142998c4f0a62 0x73e2dc87fb10e6 0x15cc22986370211 0x174415b833d0ad2) (w 0x20400e8105161a 0x2bec57988f70e5e 0x2fa4481873d1956 0x1fec439883b0016)) (q (w 0x36ec51d88fd0e0e 0x1a5c4e4867d0b72 0x74e050813e8213 0x20ec0e9810911f1) (w 0x22842dc87fb10e6 0x25c46581cf0e3a 0x22d41a185b911be 0x2bcc7e1872e812f)))))) (q (q (q (q (q (w 0x2c4818cab1a9e 0x8640e988fb11f2 0x1c744e486970d32 0x16e43fd88731076) (w 0x272409188f28213 0x16e431d86470c9a 0x10440e541238402 0x7142998531018e)) (q (w 0x18447d487fb10e6 0x23ec38e86990d1a 0x25c08481230b72 0x25c084834511be) (w 0x31bc304409791be 0x31fc47b41098bc6 0x23d2091c5d10bba 0x72e04b81c58726))) (q (q (w 0x31fc2b78e230e19 0x23ec67b88f7020a 0x1de44a989eb09d2 0x4c39583af077e) (w 0x1c7c34c80c912e6 0x1fec439883b0732 0x16fc2de87031196 0x2c48188a10246)) (q (w 0x23d40e585ad11f2 0x35aa091c8df012e 0x20ec2e8872f13d6 0x1fec4b9800b1206) (w 0x19f44b441cf90e6 0x7f445a802f1bc2 0x23ec30888cb0406 0x33447ac810683ab)))) (q (q (q (w 0x1a4005802f03ba 0x35ea017c5a1138e 0x75418f802f042a 0x232c0058d0f010e) (w 0x2c7a017c8fb0c22 0x12944a988fd0bc6 0x240c439883b09ae 0x167c0178b4d0016)) (q (w 0x240c47d8d4f039e 0x2c68789730f42 0xbe43987fb1196 0x2d34227862d10a9) (w 0x2d32034c59f1dd6 0x1902034c0690be6 0x157432041cf8abe 0x16846a88d1b0a8e))) (q (q (w 0x8240e7895b0b3e 0x44401780691c46 0x20ec09a402f8e06 0x2c48187fb10e6) (w 0x4d60ce89c480d3 0x267c20a41cf92a6 0x2a2422f84610386 0x35fc30685570a3a)) (q (w 0x1ec0c980f119fe 0x17744ec8013039e 0x1eb4034802f11ee 0x25cc3ab875b0f66) (w 0x240c091833f1a1e 0x16f42df88f90016 0x232c0e585a90b5a 0x20ec04b88f50e06))))) (q (q (q (q (w 0xbe46f87fb10e6 0x1bfc47a8e4f02a1 0xbc04bc90100d3 0x3c61de872c805f) (w 0x38a47ba41238d6a 0x4a62e181288327 0x1409d807b0929 0x1628a858f0b1a)) (q (w 0x4ee46f80e70b6d 0x1c7c5c381611ac5 0x1fec43989c90cf2 0x1b400584a88397) (w 0x19d40ef83f70276 0x19f431d86390ce6 0x3d9c53c895d11fa 0x1b618287031196))) (q (q (w 0x36ec0e980bf01b9 0x16bc09f8de91b6a 0x1fec439883b11f2 0x2bec48140dd9b4a) (w 0x37647b80dd0016 0x23d209dc4270059 0x1b60368e6f01ba 0x22d47628e2b0395)) (q (w 0xba06ec8cb1a1e 0x1d6a036c9d500da 0x1c7402487850d32 0x31c2988c4f0816) (w 0x1fec439883b0a66 0x14ca024c5ab0a2a 0x1fec439883b0142 0x23d402485150b5a)))) (q (q (q (w 0x23e42d68393005e 0x1c0c47a40498016 0x343c34c88cb147e 0x25cc2df8faa8143) (w 0x1d343e285090142 0x353c5e8807f12a6 0x21cc41d845d1c52 0x124481802f0ff6)) (q (w 0x1b447d804988b6 0x26fc176871e80db 0x2b7a050c6110dfa 0x191402841cb8bda) (w 0x149c036804911f6 0x23d438180dc80a3 0x23ec326864500a2 0x12622d806d0092))) (q (q (w 0x240c01783bb0191 0x20ec2d688f90016 0x1c0c46587fb10e6 0x714034890111ea) (w 0x14636089a2805f 0xbc20885c31ef5 0x237a036c04911e6 0x69419083491bd6)) (q (w 0x2418188b51206 0x1d6c0dd80670016 0x2ec296838311f2 0x145428b85190d32) (w 0x3b429b87210df6 0x1fec439883b0a62 0xbc206841100da 0x149c7ae804911e6)))))))) (q (q (q (q (w 0xbc2938705005e 0x1b04729402f80d2 0x12e404c404993d6 0x1bb2036c6070c12) (w 0x22a204cc6450a16 0x5442ac40dd8d06 0x3b60ba8343066a 0x246a0ddc6831219)) (q (w 0x1a0c49341c58d06 0x7562f88dac839f 0x396341869901c9 0x1a0c34c88131dd1) (w 0x1b3c07281891706 0x1cac009872f180a 0x1c0c06f89ce83af 0x1dec08b862101f6))) (q (q (w 0x1a643ad8d0108c6 0x10b4409851f0aae 0x26cc35e89bd138a 0x1cac2df81d700f6) (w 0x1c6c77b84bf18ae 0x32ac0eb407b8bba 0x315c5c0850300f6 0x1f94083407b8bba)) (q (w 0x41a08bc44d089e 0x16bc0e941d79452 0x76e341893883b3 0x30120eec5f30021) (w 0x16e456441eb8432 0x266c2b481c50ba2 0x75c2238a1d01ba 0x30143228447154e)))) (q (q (q (w 0x7ce6108c0483af 0x15420fbc7e51f31 0x277c06d85d30a36 0xb1c07481cf0172) (w 0x109c222844103ee 0x75c602864503e6 0x16c7d1862683e7 0x147434c869700ce)) (q (w 0x315c01a80ab0dee 0x34cc5c085570a9e 0x36c0058c190bba 0x7ac0ba802d0fd6) (w 0x109c0dd81d7039e 0x273c067811283ef 0x1de41a587710e8e 0x62407d851d0632))) (q (w 0xebc01a80ab0fee 0x34cc5c085570a9e 0x2c60c85dd13b2 0xc142ac802d01b6) (w 0x2d8222 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,3680006813881617355401532201734463058608357397),(4,14647012050793696116740),(5,2089179),(6,136903896236219),(7,7583998029),(8,1687726),(9,8523595823),(10,100059316658183),(11,968384433085554841),(12,1153054011530477741),(13,5608062417580499017736),(14,968378385771700377),(15,8744815139666842198179),(16,145140366901257),(20,76775940216086230847529086),(21,1148594558451811162241908863297452767048679428),(22,5030616992958001449763284303003689),(23,1523770),(24,72846377854951337586122914),(29,140202094575702),(30,508966137762521129),(31,1116976278525124663),(32,132506654990537),(34,963883583579685063),(35,11953868503918762827842),(36,69825901379663),(38,136904701239465),(39,13423018121),(40,572013784102199369),(44,252231819058225183),(45,15089778950057228369924),(46,855785096552456355),(47,69826572542026),(48,6044425489279064998303697939562530),(49,14361993223),(50,1941557),(51,188186834760201105790816354310),(52,16711630906),(53,56630687998031),(54,2211015407333589478103674322468868),(55,13691617436),(61,1053912139108638793),(62,14942214005766452543494),(63,8523669583),(64,968374537346662553),(65,873801142919995547),(66,1067480670539563211),(68,3800470662737129971748),(69,1148520721666203814),(74,126458200129553),(75,12483231802),(76,9445818463007362638025),(77,8892389092256921264297),(78,1541626556400713137611967782060038),(80,508966138433650741),(83,1144046262184230998),(86,10404224894390134603803),(88,116560715677780),(89,119861130461267),(90,116558635663509),(91,119861129420820),(92,14967029966),(96,117661972283475),(98,54832805016591036930521666209578516547),(100,38387859164082629037309956),(101,4899495972),(102,10182836931263069331474),(103,10182981046451145187346),(104,683368291194011359987143745544),(105,873797844385079445),(106,8892186428074263658665),(107,873797844385112213),(108,1144030862041129051),(109,128657491075162),(110,128653061890072),(111,3691421732),(112,72846340826355751168843929),(113,16711991515),(114,70726182188986430866571292),(115,139650460467263),(117,572008835561480217),(118,128654135631929),(120,8523726895),(122,8892371085554523357335),(124,1144031967324995710),(126,10256777031044749778962),(127,10256777044239291965458),(128,14228602988),(129,128651317059674),(131,968380584794800279),(132,8523579423),(133,117659958763574),(134,1148539963253899438),(135,12175328522440708546626),(138,8670969634721742938274),(139,8560329699926010683543),(140,129758144192675),(141,4464440851152175808532),(144,8456454161),(145,8523751471),(146,1144046262183968822),(147,8892389111500925165755),(148,46734747344921),(149,136351657132089),(150,1144014369366941753),(152,140201558532283),(153,127558852796623),(154,8523472921),(156,1541606744221485683317299665305604),(157,13355409495),(159,6107602964),(160,1080990366620967006),(161,9371792768990950310058),(163,986394983572717723),(164,1040432681274646591),(165,1080990367828926536),(166,8892389111500925214907),(167,1270046982970499095),(168,2039860),(170,109956867629073),(172,6308732957),(173,38385682421260333545996292),(177,1058448729051619482),(178,8043600154838268788806),(179,129205167120559),(180,7971157823259966379557825250639876),(181,1324112719359836199),(182,72846488539933673122005160),(183,120408603869236),(184,117659824545844),(185,56630352330787),(186,128654135631912),(187,581901641826345789072336150703),(189,1144046262183723032),(191,14631469109),(192,427872753006354440),(193,139650057699387),(197,1144014372990345268),(200,32989107314727),(201,2576121058887531863265068537921540),(203,2039900),(204,13825990823),(207,13503521126143666995231),(208,1319064),(213,131948912304215),(215,1342132618984276011),(217,6789090952340601839637),(218,968380583385440407),(220,7248453715),(221,128656283115592),(222,7315496992),(224,69824827531343),(226,128657088421972),(229,8523571231),(230,10773132750418941878306),(231,128657222639702),(233,27808651541377049696452612),(234,69824827506719),(235,8634116676220983107693),(236,3357690240578678210564),(237,128658296381542),(238,122610245099694),(243,69825900961833),(245,1053969318680010861),(248,9150409311109021220904),(249,8634116668523193491565),(250,102264782700636),(251,70730683739534801895268424),(261,819750800968704162),(262,1035923583082487970),(267,279253966779727917),(268,132506654793897),(270,571987942156083236),(275,128655343591482),(280,15704948821),(294,737844302162181460226912567322),(298,1044962120432017583),(304,842274297670394025),(311,1342130966160039973),(313,14462675240287337824262),(316,72846340749794557503545480),(325,549710360194214470123518165017),(339,56631023476761),(351,15503835310),(352,571991241563504671),(355,117658147291287),(361,97318457409704),(362,131954214576300),(383,127558852616366),(401,103366643802266),(405,69822679687203),(438,753681),(453,70730056140361996006146090),(454,418867204697006109),(459,100065961246871),(469,69825095983126),(481,802861),(483,69826572116015),(484,571987942693027871),(515,69826169856070),(525,855784546662293654),(537,409875400551030809),(540,12027664488512367419458),(541,127008023060649),(587,970579147049783329211019296774),(599,1486240109874995269),(626,172882053737965714429857608114666477846534),(641,6308864073),(642,59927142178848),(656,14647124667723489001476),(662,46734814511125),(677,14462751801482010001480),(684,136355146301549),(728,45),(740,14832845012),(742,270246767524896803),(754,56630956449871),(757,69825901322319),(759,2271830445472209030954462866440196),(769,127558852657343),(823,569483248557709473859642834972),(848,129205368479919),(859,1053942376886542399),(869,698225990808482368784529850389),(870,7248076835),(873,876635),(874,5839167565),(901,495455339820146730),(914,69826371084375),(929,14351864145614343290884),(931,14499438098204019703812),(932,1769969080590188548),(933,14794631044877875544068),(934,15089787958356128956422),(935,9372026955621683495024),(937,3252489),(938,1144046262184214612),(939,14315015698961427202052),(941,14610163604140780027908),(943,14942204997467551956996),(944,3186967),(945,14351918195407746891782),(946,127558852665547),(947,14610172612439680614406),(949,3186987),(953,3252501),(955,3219749),(957,3252503),(959,3186971),(965,12819267636),(967,3219787),(969,3252519),(971,3285319),(981,14631469164),(982,3252549),(984,3187015),(986,3252551),(987,9408843898519027040310),(989,3187019),(990,132507057873052),(996,15705211066),(997,3187055),(1010,127558852657315),(1012,8855491114250145751124),(1013,1245189),(1015,16107651164),(1019,188421),(1020,132506923262125),(1026,1085496715363246236),(1028,8523382168581989261462),(1030,9445818463005818871979),(1034,1040449724778733735),(1038,51682885541955),(1054,32988570394649),(1064,56630352207925),(1067,1058448727910678691),(1068,131957167587530),(1070,16108044380),(1074,16107782253),(1088,121510263562396),(1101,92369178271801),(1103,100065759666233),(1191,100066833408057),(1192,129758144274627),(1193,14462598659850004201478),(1198,884789),(1199,925749),(1209,14499483139698522718212),(1210,1053941280126369860),(1212,7382818854),(1219,876597),(1223,53881774612516),(1228,463924643528065103),(1231,6912770084),(1234,745532),(1236,69826572509246),(1237,824258248953872534),(1238,8523571262),(1240,14966317118),(1241,8523489359),(1244,753723),(1246,69824827506767),(1248,8523472958),(1250,8523472928),(1253,7932928714643200041113),(1255,128654940938292),(1257,1040432131384615062),(1260,8523538494),(1261,1148521271623344282),(1264,6912786470),(1265,508966138702258250),(1266,69825095778335),(1267,1884165),(1268,8523571255),(1272,925788),(1273,102266796671027),(1274,50583642497050),(1276,119988322814695694584037380),(1277,140203504656559),(1282,8523595831),(1283,745525),(1284,1040432681274646678),(1285,14361993221),(1286,8523538487),(1287,14227791877),(1288,8523726903),(1289,132506654941350),(1291,15704367109),(1292,50583642497056),(1294,1040449724912951449),(1296,50583239729188),(1301,127558852731087),(1303,70126220762173494508462216),(1304,2576143350272859703850055873200134),(1305,59380205264969),(1307,116560447119414),(1308,753717),(1309,876636),(1310,463922444504809545),(1311,884821),(1316,837768495261007924),(1318,13355507750),(1322,884741),(1323,66524413337636),(1324,30788003479560),(1325,122060220710935),(1331,30789882757156),(1337,571987942692929558),(1338,5030567484123171598338974484332696),(1340,876604),(1341,8523538463),(1342,139650124464241),(1343,7248453692),(1345,3800452665382795788326),(1348,14351958748145626693636),(1349,6577299529),(1350,69826169856038),(1353,11216124833512066236456),(1354,9371999958213174616116),(1355,8523726935),(1356,127558852468911),(1358,427893096052129848),(1359,8523571259),(1365,53881908928562),(1367,50583374045204),(1370,12818833502),(1371,69826572542046),(1372,5719862356479637961961729977188370),(1373,50033618231376),(1374,50583374045252),(1375,5704925252),(1376,50583239802953),(1379,51682885672982),(1380,6308986905),(1383,6789226069122697846866),(1385,270246767524913172),(1386,1548380),(1387,97318457401512),(1388,1144046262183952436),(1390,60480052191267),(1393,1040415),(1397,1144016572014460980),(1398,128654940790836),(1401,2576076493047298329823473377001476),(1405,8523538517),(1406,968391031162069145),(1408,126455917600820),(1410,14027415752),(1411,69826572509278),(1412,6174498869),(1413,6577430605),(1416,7248502861),(1420,1810485),(1421,77),(1423,69826169856094),(1424,69825163124761),(1425,6174670873),(1430,954865384107655252),(1431,127558852354211),(1432,9408879931715770310831),(1433,932356736383549611),(1434,14646948997100780822546),(1440,876580),(1441,7584202832),(1442,2285845),(1443,544969643463712790),(1444,6308986909),(1450,62129655382057),(1452,270248416993779748),(1453,17114579007),(1456,52230963560504),(1458,15705358435),(1461,50583642480713),(1466,139654083887213),(1467,128655343566909),(1470,6107603004),(1471,69824827285535),(1472,770077),(1473,463922444504735766),(1474,1040435979876753577),(1475,11953976594708134690852),(1476,2287648496959042740265),(1478,131955623305300),(1479,1058459725174702275),(1484,1906774305775632447755372191596548),(1485,1058450378654703779),(1486,8523726939),(1487,69826169856091),(1490,884827),(1493,6107398173),(1500,1058450378654703791),(1502,83419017873729301931819029),(1503,968356391780466759),(1505,884813),(1507,14631469149),(1510,59380809244745),(1511,8523309087),(1512,8523276319),(1513,972894630654935093),(1514,6174449693),(1515,434205),(1518,132506654728361),(1519,963886874597425235),(1523,1144030867007455301),(1528,34088887427097),(1529,129758144110765),(1536,1067454278904684692),(1538,16108044397),(1539,7248633924),(1541,102266796236894),(1543,112162871140533),(1545,139653681233988),(1548,139653681234029),(1549,8523595835),(1551,21103583754033739709358545163446697988),(1553,140202632241327),(1556,128655075156022),(1557,968378385771602073),(1561,572013784102264911),(1562,34088820342832),(1563,8560293671679284551816),(1567,139652608213087),(1569,98967321780281),(1571,59927544922157),(1574,126458065084500),(1575,5704925261),(1576,1237808428613900994150928904167164654137769990),(1579,770065),(1581,3468397758508429402131),(1583,140202632241335),(1584,50583239802947),(1586,8523538491),(1591,8523096095),(1592,745501),(1595,968378385838825625),(1597,102266795696182),(1598,999917878961954969),(1599,999917329071923353),(1600,328793561875292182),(1601,8670956115124821655739),(1602,963862687354896441),(1603,6107603017),(1604,6641584533402626654260),(1605,14351949740946371952644),(1607,925787),(1610,59378191736873),(1615,1144031965580017722),(1616,6308929565),(1617,1486237360290619461),(1621,8523579471),(1624,117572721930475793989894150),(1626,6107390005),(1634,127558852616375),(1639,127008023060646),(1642,132506655056073),(1643,46734143701000),(1644,9372026982009962094644),(1645,128654940856372),(1646,5704736821),(1647,10256777044239291965461),(1648,69825901289551),(1653,12629004730224578821920678820347691012),(1654,572008835897221152),(1655,8523395679380871372950),(1657,51682885148691),(1658,118478235595455469220659206),(1661,1040449724778660002),(1662,1040435979809628329),(1663,283757564930498568),(1668,696379),(1671,434221),(1672,139652204839005),(1674,6912581673),(1675,1541591888941272553707278082113540),(1679,15839617099),(1680,30789882683399),(1681,127006882062511),(1682,6308864032),(1685,14647093112288856678418),(1688,127008023011494),(1689,51682885673030),(1690,972878684850667656),(1691,279798931323641768027426439172),(1692,62129655504975),(1693,1736721),(1694,10256777031044749778965),(1696,51682885574723),(1697,50583642480708),(1701,66524413337641),(1702,8523364145387923792055),(1703,8523669551),(1705,60480052076579),(1714,483357),(1719,69826572173359),(1720,5503361059),(1722,846777897163325477),(1724,117661368910023),(1725,1369123426731884569),(1726,1663350721258835474842090330963972),(1727,572004986935042073),(1728,5638722814242337950353095494139922),(1730,7583957040),(1733,83418980863148113956872210),(1735,69826371084367),(1736,139652205330558),(1737,126458065797222),(1739,999917329072120009),(1740,544969643463589910),(1741,6107619350),(1742,14351828114618972332050),(1743,5704687645),(1746,696349),(1747,1040440378393026711),(1748,1148521271623344298),(1749,445889352217042980),(1753,1148540514955804839),(1757,753709),(1758,14351972229807048187922),(1760,696380),(1762,1724175665335251888982071854546948),(1763,29139809910792),(1765,69825095983159),(1766,139650796011687),(1767,6044420523312590522178867751460883),(1769,132506923524301),(1770,1751954682080706564),(1776,59380205002793),(1777,69825901346863),(1778,490942942623186994),(1779,6174728223),(1780,50583239802930),(1781,571987942693027878),(1784,129758144192687),(1785,571987942693027887),(1787,7248240693),(1788,884795),(1790,8523726927),(1791,139650124464212),(1792,5839167517),(1793,391859900986621981),(1794,101553901346193908850819104),(1796,4026990609),(1798,140754602647735),(1799,14315177848892333588552),(1801,12396716471273719922713),(1806,696397),(1807,6936818014670272815186),(1808,127008559980710),(1809,1040435979809579158),(1810,91882494631631095138156573),(1812,843853),(1813,5167816745),(1814,1144031967324389444),(1816,131956832108646),(1817,1080990368768450622),(1819,1144050659156230239),(1823,34088887451677),(1828,1035926878462722105),(1829,53881774465043),(1832,1035945570563047519),(1836,6107602997),(1839,17114316895),(1840,50583239548948),(1852,1144046262184001594),(1854,139651869827258),(1855,34088820318234),(1859,129758144225455),(1865,1144050657008746559),(1866,139653681233973),(1868,128657088397405),(1872,16108044348),(1873,136351656124469),(1882,106663500767381),(1884,136351522422845),(1885,38217880997402060284530815499711528988),(1912,15704997980),(1915,15705210940),(1935,7896062248093545185435),(1944,1080966177230815324),(1945,788223404620939427),(1946,46734747664413),(1951,117661972013142),(1962,1144013269855313977),(1963,963872583362273338),(1966,116560715554874),(1967,106663500800151),(1970,927846539149631651),(1971,12483723325),(1972,12483723356),(1975,116561655078984),(1980,131955623329885),(1985,69826169856087),(1990,8744815148463807750298),(1992,34088820318250),(1994,1049460773398061206),(1995,680074332206211080),(1996,873798943896707223),(2004,6577365069),(2009,66524010586129),(2011,6913015815),(2012,4161208349),(2013,1058458075168858268),(2015,8670956115124821647541),(2016,29),(2017,314465484770814726244317315076),(2025,4161208337),(2026,14315015703909229527044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466443 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb41a986030631 0x7ac0ba8c050c8a 0x7dc0f981d7039e 0x392016c1bb084e) (w 0x42055c3e5057a 0x6ec322802d04aa 0x1040dd402d980a 0x372016cc05005a)) (q (w 0x10607481051902 0xefc2d68cab01c9 0x4c281872f01b6 0x348c2e881dd1702) (w 0x5d407680410ad2 0x80431f40fb805a 0x348c3db41138c8e 0x3ec60c80410ad2))) (q (q (w 0x3b40ba802d060a 0x3062020cc050226 0x20246d980db135a 0x15a41d786411a46) (w 0x3062020c0411b4e 0x174400885f90e5e 0x12fc16080e481f7 0x3ee477889c10e36)) (q (w 0x18ec602864701da 0x8241e983cd1832 0x113c00883af052e 0x12fc05541bb8082) (w 0x2ae7788fb90e36 0x6040abc15701c9 0x2704397811d0972 0x5d4021811b08ce)))) (q (q (q (w 0x190c32380dd0ab2 0x3a408b81050642 0x4418f8317052e 0x109c0168c05102a) (w 0x6060dd8041089e 0x33fc25c89b302ad 0x10c08d8467023a 0x191c06e855902ea)) (q (w 0x45c08283210c86 0xc7c18b829701d2 0xb460288150022 0x6ec020844f084e) (w 0x2cc43db40418302 0x10460c8739060a 0x16b477840418376 0x45e00580db18be))) (q (q (w 0xd2c18c80e91b35 0x2b2451c80dd139e 0x36c02081cf0b5a 0x37608b85d10016) (w 0x3bc40be871b07cd 0x3b405585e90aa6 0x44a055c51b02ea 0x4426b80ab0276)) (q (w 0x3741d783d3079e 0x73c602800b01b6 0x1bfc00640ab8082 0x306403d802c801b) (w 0xb602081cf0156 0x14c34188531461 0x301436785e301ca 0x37cc4e0872f0d2e))))) (q (q (q (q (w 0x89c17083c10c56 0x712020c02d1852 0x16b4081407b83a6 0x30a41978ef10082) (w 0x13642c84041805a 0xa5c19180e5026e 0x1bec5c440ab8d2e 0x1244323858d02ea)) (q (w 0x113c27d80e50c72 0x2ac00880fb09ae 0x182427e819507b6 0x301419786970c0e) (w 0x30a4390839d0706 0x2c06d85ad005a 0x1fdc03d40ab8082 0x5d40f28d990e06))) (q (q (w 0xebc1b686390c8e 0x308c15f844f0e72 0x10451c89cf0ba2 0x17540728077180a) (w 0x30a42d68721073a 0x36c05585d9005a 0x5d203bc6970016 0xaf427e86f10c8e)) (q (w 0x6741f5860f0576 0x1ce407283af00ee 0x2ac2e885d50bb2 0x301419786970cfa) (w 0x36c2d68721073a 0x1de005802d1852 0x18242c787f70271 0x73c2e9851b1b36)))) (q (q (q (w 0xdb413f839d00ee 0x2c06d85ad0e42 0x10602083610d2e 0x446cc844f14b5) (w 0x174407282970552 0x3ee439689c1039e 0x1adc5068bd1140a 0xcbc34b80411832)) (q (w 0x8c2016c02d1852 0xb42ac81c50e02 0xb601685590dfe 0x16d45ea404183b6) (w 0x1d5c1b28d9c80ef 0x1bf42c7817d0152 0x154c0ac860906da 0x17e4008407b8a36))) (q (q (w 0x1c8413f807a8153 0x38a03dc5d30b5a 0x39640e240ab805a 0x273c05580db0dfe) (w 0x1c0c4e740ab8e02 0x18cc154862e81bb 0x17442ec828b01ca 0x6745918ac909fe)) (q (w 0x1045b28697068a 0x2ac2ac802d0b5a 0x74c38181c481c7 0x3edc1b6839d01c6) (w 0x1ec4e781cf0e42 0x285c34b85ad1472 0x36c016804116ca 0x3f0407240e38016)))))) (q (q (q (q (q (w 0x2d94028869701db 0x38c60c8d4f005a 0x1c6c29840fb8082 0x306457180fa8207) (w 0x2b8c07640e381c6 0x1046a7869700fe 0xe745d580da81db 0x3ee0768c190016)) (q (w 0x1cc30785050bdd 0x67456485d501ca 0x1a5c60286cf068a 0x16b407d80e3142e) (w 0x3b460c800b01b6 0x36c2d68ac90bb2 0x38e0768c190016 0x44e0548d970021))) (q (q (w 0x36c2d68a3901b9 0x3760768c190016 0x1c4039807501c9 0x3740e240e58d2e) (w 0x2c06d8a1703b2 0x1047db80ed1832 0x3ec072802d16ca 0x2ac2ac404181c6)) (q (w 0x125a020c0410157 0x62c39640db8d62 0xf4405440dd8e4e 0x363a071c7350e6e) (w 0xc6e740e58d66 0x32c46c740ed819e 0x28ba07dc1cb0ec6 0x28ac00841178c9a)))) (q (q (q (w 0x136325804d0237 0x18ea079c0f30755 0x4de1bc8143056e 0x4e60ce83410239) (w 0x34443808a3911b9 0xfcc365413b8dfe 0x1d2c3ad87830012 0x1384273858c8287)) (q (w 0x257c46e41578872 0x4ea0acc94914fa 0x2c42541758016 0x6066c2888e82fb) (w 0x23c1c7833907d9 0x1bfc44941bb8122 0x337443d81bb038b 0x91c33a80408377))) (q (q (w 0x25741da867d1f22 0x75e5e38b08839f 0x5d20edc0790279 0x5d637f81d7039e) (w 0xce417b8d7b01d9 0x1d6c3d0879d0ee6 0x12fc2dc89730ebe 0x37dc3908d0f14f2)) (q (w 0x24d44058d4b17ae 0x6ec1c782db196a 0x3e420ebc00b02ea 0x76c0d741e584de) (w 0x4f40c28f911cfe 0xb6c29580c30dfa 0x367c1c787211bee 0x1e74076824d0b5e))))) (q (q (q (q (w 0x1d2c3af87830eea 0x6ec16d8d0f1ae2 0x57c6fb84bf0046 0xe3c17d838f0e42) (w 0xb6c6fb80410cbe 0x216c6ea8fd48187 0x1bf4061833f017a 0x8c5ac81750376)) (q (w 0x1c840af8df7097e 0x2f616d838f05f6 0x6ec3ba8d0f0e95 0xe3c3908df7097e) (w 0x2f429580a51b16 0x1c840af802316b2 0x29616d838f05f6 0x4f403c818503c9))) (q (q (w 0xb6c53c824d015e 0x1d7c3ce874b0f06 0x1c8425f81bb004a 0x2946fb827d071e) (w 0x39fc0d3858b00f3 0xe3c39080a51f22 0x1c847aa838c815f 0x5d44a5838f05d6)) (q (w 0x2ae205ec1d7039e 0x2bc03c8003034e 0x1d2c30f87830dfa 0x37dc390827d097e) (w 0x6ec1c782db134a 0x1e605e80a5004a 0x1c741ce86970ebd 0x16cc3af40a58e42)))) (q (q (q (w 0x1822052c0a50b6a 0x13a421c40af9c0a 0x2f66a981e313c2 0x21ec34684111929) (w 0x192437f888f10ee 0x224a061c1510c86 0x21da061c0c31f66 0x21ac381887b02aa)) (q (w 0x19140c040c38186 0x30e04880930186 0x1bbc00c82ad05a5 0x77c31d40198cea) (w 0x23410f40ed8446 0x18ec0ef81c90122 0x4f6380886b0186 0xd0c04680c301d9))) (q (q (w 0x30e048813d1126 0x3822076c0410e39 0x382209ec399066a 0x4f40a841558732) (w 0x6162d6836c8303 0xc7c1a580e90035 0x21bc1f583af062e 0x23c11181df03d2)) (q (w 0x30c3378091011a 0x15403a805300ae 0x4f4435807100e6 0x6e0c088930686) (w 0xf5a061c5dd0c19 0x220c2e885a9022a 0x222c4d6860d06da 0x1c9c0478093151a))))))) (q (q (q (q (q (q (w 0x7f40ef801d075e 0x80433783211396 0x218c19c886b0102 0x219c197886f068a) (w 0x1d402980570036 0x456038807300aa 0x24c08a80c310fd 0x174c30640c3811e)) (q (w 0x30c090808f0126 0x31fc5e3836c822b 0x7404083d31b66 0xd14431811510fe) (w 0x225c005833910d6 0x30e197886f0186 0x23c04a8f9713a5 0x30c00d8867011a))) (q (q (w 0x1044234409590c6 0x189a08ac08d0126 0x10e400383f1039a 0x1ddc3a4879713c2) (w 0x26ac3bc877d03be 0x208c3f1854901fe 0x274c33782eb060a 0x15c00d886701d2)) (q (w 0x1cc02a807500a6 0x1774090401b80e2 0x21fc62b85d300ab 0x47c08e80bf0036) (w 0x218c061808d011e 0x15e381887a8037 0x1ce100864d0c75 0x6e22d801b00ad)))) (q (q (q (w 0x34404f8b4501fd 0x4542a4811f023a 0x14c00d8877012a 0x30c0468071011e) (w 0x6e43182eb060a 0x21ec43f8abb00a9 0xfac1d78703003a 0x24404780930c1a)) (q (w 0x55200dc01b0186 0x6e00d886b0186 0x3f4a029c08300dd 0x6c43783bb0186) (w 0x6c0c281208037 0x2f1a00dcd3b038a 0x5d451c8069001a 0xf5a006c6ff02a2))) (q (q (w 0x35f202ace7d02ee 0x7043978013060e 0x15e00d8ac701ee 0x2962034c2e313f1) (w 0x3eda038c033006a 0xcc6e340758c22 0x20e3808833006e 0x213c041804d105d)) (q (w 0x5f442f404d80ea 0x23609c882a8107 0x155c6cd85dd0105 0x20e42380350072) (w 0x18c421404d809a 0x16ac425408f8a92 0x2b0441f40918016 0x244005884b0a2a))))) (q (q (q (q (w 0x23c423843b1086 0x52049c075109e 0x212a00ac8370652 0x210c048800b16d6) (w 0xd450e808c812b 0x20fc03a884f0066 0x20bc0478847012a 0x188438e408f8126)) (q (w 0xdc01982210a62 0x244005884b0a2a 0x20bc04788370662 0x210c026885b0126) (w 0xcc01c8cd6811f 0x217c01a8a728073 0x15a201bc037011e 0x442278da71362))) (q (q (w 0x1d442783af079a 0x24400e808c8123 0xcc047885f006a 0x232048c037106e) (w 0x33ba019c033006a 0x213c0198081020a 0xed439785d100ea 0x24441d8037106e)) (q (w 0x20ca019c08f10be 0x216c1a180331a42 0xce4218063009a 0x18c21d8039107d) (w 0x20bc4218075109e 0xd1403840338066 0x41404140359056 0xd6026885b006a)))) (q (q (q (w 0x13442d833900e1 0x20ac1a78a08806f 0xd44e98833006e 0x20ca01ac075109e) (w 0xd0c0198d210e06 0x13442d8035105e 0x56026885b002a 0x5441987030065)) (q (w 0x34c0da812e802b 0xb6016871c8067 0x10d47d484950b19 0x34cc30885e70b5e) (w 0x4c0e5874d0f7e 0x5467085e7163e 0x6c3ab40358036 0xe600d8972806f))) (q (q (w 0x16a026c01b0eb5 0x6c3af405b8036 0x1c600d874a80c7 0x1d600a801b00f9) (w 0x1f600a801b0e99 0x20e00d80150ec5 0x23600a801b0ecd 0x23e00a801b12a5)) (q (w 0x22048c0150e85 0x543a34009802a 0x5400d8cf48127 0x5400d8c50812b) (w 0x34600a8d368187 0x322a069c0150e91 0x5413940f7802a 0x6c00a802a81ff)))))) (q (q (q (q (q (w 0x5400d80668057 0x45600a8b9880cf 0x47600d8015183d 0x1392090c0150a41) (w 0x32c2097c0150036 0x56a09ec0150036 0x28c20a8c01b002a 0x3f0a0aac01b002a)) (q (w 0x2bca0adc01b002a 0x2a220bac0150036 0x6c68b4177802a 0x5400d8dc482fb) (w 0x6c00a80c88303 0x5400d809c8193 0x6c00a8cea813b 0x6c00a8168830b))) (q (q (w 0x5400d81d282d3 0x6c00a8192835f 0x5400d80da8327 0x5400d80fa81b7) (w 0x5400d806c81f7 0x5400d81d880db 0x5400d81428377 0x6e00d80a48287)) (q (w 0x1a202bc01500ad 0x20c01b4015802a 0x296048803680d3 0x706468851b11a5) (w 0x7164978a3d1211 0x66c0ca8dbd006d 0x174c0058934839b 0x2a320e7c92b1c6e)))) (q (q (q (w 0x74e35686d90536 0x161c01c80010925 0x1c740b082710962 0x1ab44f1870b0e3e) (w 0x63403e87bf011e 0x655b81d31352 0x43568d390e55 0x74e52488dc8003)) (q (w 0x23a0ecc3d30021 0x6ac49441db8f1e 0x21e043816c8357 0x12520b6c5f91b2d) (w 0x337c08f41db83b6 0x47e0ce83410272 0x65a068c0d116a9 0x23a09cc6ff178e))) (q (q (w 0x141438f41978d66 0x30dc05c41e38736 0x904144824283cb 0x189c2018bd283d7) (w 0xe6417e8dab0176 0x29c647803a83e7 0x18c3d1403b9252 0x80e2248b8e83ef)) (q (w 0x383a102c04112b9 0x215a103c9b30106 0x6740dd420983f2 0x2cc4054420f8c12) (w 0x84e2dc80ec8423 0x86e33a8ad70de5 0x11210fc09f0615 0x10d40ed40458eca))))) (q (q (q (q (w 0x79c6198d7f0b1a 0x4762f38611023a 0x20a0edc3bb11c5 0x24ea110c1cb0bd6) (w 0x36ac6f0422392be 0x89e1cc81c9066a 0x20f42a782bd0129 0x242c2b5892517e2)) (q (w 0x24067840507e2 0x13448c85470ee6 0x57c0c0840302d2 0xb7416f86270176) (w 0xbd46d582fd0df6 0x16a440783990d32 0x89c25f83350392 0xeec54e8a04812b))) (q (q (w 0x27c69540cf865e 0x85c5a38bf1009a 0x27e19782d905ee 0xf9a01ec6930079) (w 0xc2202cc3b900b2 0x3b20b4c1ef076e 0xc5431d41ef8b5a 0x26f436a8068842f)) (q (w 0x14d479a80cc844f 0x24fc005892e8453 0x8b629387aa8457 0x40e11686210205) (w 0x3f45e38e5f1591 0x37ac1d783b9126e 0x3dc0d28309061a 0x40c37d85130a32)))) (q (q (q (w 0x149c40580370ec2 0x24d41ce832f04f6 0x2afa081ce1d0272 0x9f401b862101ee) (w 0x15ac2a3422d9016 0x189c06584031212 0x174462f8c3e845f 0x8bc1f889230a9e)) (q (w 0x239c01b80910c4e 0xb6416e85a9097e 0x1c8438f80bb0df6 0x202c6d582fd05ea) (w 0x23e2117c9171a1e 0x4e449a8c5f14ae 0x59440e85d1187e 0xfc4491851d0aee))) (q (q (w 0x32c48486150c4e 0x1b34171830882cb 0x24d419c88d28463 0x1240c942338272) (w 0x1c0c11942358c22 0x2ec6ba852c846f 0x2ba05dc5310a6e 0x2ec02d84110f8a)) (q (w 0xc841c1839d07c2 0x1c7434686970e42 0x2f1c119880b1b76 0xe205dc237122e) (w 0x2ccc02942338d2e 0x97c12c80110936 0x8de7dd867480a7 0x6260c4818d158d)))))))) (q (q (q (q (q (q (q (w 0x234c4dc8703178d 0x317c47c818d83ae 0x3a420d88a483af 0x245c5e38ac71592) (w 0x84449185d10e06 0x63447c83cf03ae 0x2b4c679822e8473 0xc7c10088bd0392)) (q (w 0x63447c83cf0176 0x234c0bf85270732 0x174410889230472 0x86445e422f83ae) (w 0x1cdc17a81850e82 0x154c37d851f0a3a 0x16fc2de822f01d2 0x23e41e780bb1016))) (q (q (w 0x8e44698399031a 0x174410889230272 0x8e44698a3903ae 0x63638188d2830b) (w 0x36a462f825f0151 0x84621d890883af 0x67e2f1819f0e55 0x7cc023856b02c9)) (q (w 0x24d419c81c9133e 0x59648485270272 0x1bf4117c2df0011 0x44a062c177018a) (w 0x1884062892313f6 0x22942bb81f30386 0x23e430881651af6 0xdc19c895d00f2)))) (q (q (q (w 0x18c3d1804d0f5a 0x16f4687805b0f7e 0x24245eb880b1472 0x4e449a817f1262) (w 0x19146f882fe818b 0x24cc062892f0227 0x24244ae867d12be 0x316498807911f2)) (q (w 0x1b3c21686c509d9 0x2a43a084ff1246 0x1cdc04787d30ba2 0xedc03180390e72) (w 0x27c02c827d075e 0x239c24882d901be 0x24bc0c286731be2 0x1e447c89371016))) (q (q (w 0xce433e89310732 0x29206fc139126a 0x18cc17a85cd04fa 0x10c437b86fb0a3e) (w 0x2a449181c51a82 0x116c19c880b0ba2 0x29609c89350c56 0x317c4738b5b013d)) (q (w 0x149c03c88f91016 0x16f42df839902fe 0x59609c89351472 0x23e40b28df10149) (w 0x16f42df893100f2 0xe6438f867d1472 0x16fc2de80df018a 0x261c0628a390e3e))))) (q (q (q (q (w 0x24dc1cc817f0a4e 0x892062c18d014b 0x2884057802107c6 0x840df822c8043) (w 0x1f1402687530176 0x202c1ce869700b6 0x27429940df8736 0x1c7434b80f71bd2)) (q (w 0xcc21f848a813b 0xc06680b70ae6 0x194c0c7809d0346 0x102c48480af0096) (w 0xdc49984030822 0x16c3e2804d0ee6 0xe6c405839d0d2e 0x1c7406f88bd06aa))) (q (q (w 0xe469811113e2 0xc2988bbd0a6d 0x1c7434b804d0ee6 0x202c5e3839b073a) (w 0x294001c111122e 0x6241f34033818a 0xa7c4bc409d832a 0x380c01b80830322)) (q (w 0x2b1a05bc3e5188e 0xebc18c80e91cbe 0x202c4cc809d016e 0x2760c2892f189e) (w 0x6540cd829f00d1 0xf9c1f28c4709ae 0x77c1d781d912f2 0x2744918081003a)))) (q (q (q (w 0x202c0c2834b125e 0x1dcc114409d989e 0x66c05bc04d0302 0x37e62783e7188e) (w 0x183c205809301fd 0x66c65085bb1e6a 0x37c1db8699016e 0x2744738e4b05c6)) (q (w 0x24dc4058c4f0dfa 0xcc08880a511a6 0x24e05d80c5122e 0x24bc45e898f0421) (w 0xc340f681e1034a 0x1343bd800901fa 0x7447380590d32 0x166088880b075e))) (q (q (w 0xc2c47383cf0039 0xdac3bd88f901fa 0x311c0ca81cd009a 0x234c405805907ce) (w 0x146437d8111014a 0x2cc6d285170a26 0x245c01980bb0126 0x379202cc937018a)) (q (w 0x16437b86f9178e 0x29fc34b80c5122e 0xce06289170066 0x239c05781031441) (w 0x1a5c02d8c5f0f8a 0x2b2438e88f90ba2 0x78c4dc89f10e42 0x24dc4058bc71b4a)))))) (q (q (q (q (q (w 0xcc452819d068a 0x31448b8139126a 0xe245b0872e8067 0x16601983b50176) (w 0x24e1da8a9d1835 0x1c0c5e380030e41 0x1464061400385d6 0xc3a04ec5331cc2)) (q (w 0x1d840418d3d0552 0x2ce051821e814b 0x2cc066815d1c7d 0x2f0a052c0a50ede) (w 0xa7c059c15b037a 0x202c5b0839b07d6 0x4e449a83450066 0x2294397872d033a))) (q (q (w 0xda05bc0330006 0x20c0598b811a4a 0xef44e281e30167 0xcc4058ae3016e) (w 0x67409c8935068a 0xc7a001c003114a 0x4142b48d4d102a 0xc51c88d2816f)) (q (w 0xc4c388d28177 0x1bbc3228b048187 0x1fe433982d30436 0x24bc062c2191be2) (w 0x56c041872b0d82 0x2b8c1de867d006e 0x239c0a8895d0b62 0x202c2df85bd019e)))) (q (q (q (w 0xe6401987270e7a 0x257c499805911f2 0x234c19c80c31262 0x2ec09c89350006) (w 0xce59a804c8007 0x19aa02cc0390a95 0x1dac3dd824b1946 0x30e09d894a8177)) (q (w 0x97c6f880850cf5 0x3360058002810b 0x269206fca9f0005 0x31c0c040fd9ece) (w 0x35207fc5310a66 0x49a06ac25f079a 0x1f43ea410383ba 0x19d4029867280fb))) (q (q (w 0x2c0f7800280a7 0x2c5d28002824f 0x4ee00687408273 0x128c27a81b50ad1) (w 0x46412f80110152 0x5760bc823682a3 0x3444f803f11dd 0x59634b807a807f)) (q (w 0x5fe05487331771 0x4e2042c0850235 0x26e4017411b8cfa 0x2c381802f978e) (w 0x4e6005800301fa 0x3f600580fd0005 0x2692022c0450c71 0x190410589db0706))))) (q (q (q (q (w 0xc02286471af2 0x14c6f886730016 0x11608d81390232 0x11408d81130271) (w 0x317c0188640808b 0x1140548cfb010a 0x2c09c81191be2 0xe0c0ae40318236)) (q (w 0x3ad41ea849b0e42 0x13ec25181071ebe 0x6840088bc70b92 0x3e542b085730ad6) (w 0x196c05487390016 0x2a40864045801a 0x7646cb802e810b 0x196c0228119010a))) (q (q (w 0xc408d800b0dd2 0x3405487390e6a 0x1162778086805f 0x2165e3870301f9) (w 0x46c33987f90089 0x1ce401781390262 0xa04043402f8152 0x13c432d86770de2)) (q (w 0xc408d844309ea 0xbe0178011001a 0x116017811b1d0d 0x27844bc84e900d9) (w 0x22d446f869903d2 0x26e438e87fb11f6 0x212043c2970b5a 0x740fa40858016)))) (q (q (q (w 0x174404380851ed2 0xc018802f0e72 0x11435080450016 0x2b540bf402f805e) (w 0x317c06a80a8808b 0x384c0d74085805e 0x1c0c47a85151582 0x26e41ce80390f86)) (q (w 0x16b44d286990d2e 0x2c00189e7174a 0x21e07e80310d9e 0x2b744f084e90d91) (w 0x1bf40b4812103da 0x23340b688ce8153 0x189c06581310816 0x540bf817d0e72))) (q (q (w 0x1343e980a905c6 0x1fcc58086970036 0xe0c1cc839d0736 0x2c00187270cbe) (w 0x2c0018ba5134a 0x2a650388c88037 0x2a400d8a0711a9 0x34095800b0006)) (q (w 0xbc10a80310d9e 0x6e043808501c6 0x1bc0d080d702f1 0x14c1b8849b02a2) (w 0x1ce408c86750ce6 0x26c00585c90bf2 0x46c043801b005e 0x4c40228738805f))))))) (q (q (q (q (q (q (w 0x80a022c00b178e 0x38c022802f12a2 0x6c381811b010e 0xbe34b8ba48037) (w 0x11600585ad0005 0x28e44688b0102c9 0xc4f38045174a 0x6c01887030016)) (q (w 0x164c0c380ac808b 0x1dfc68f80858b1a 0x1a5c30880370dfa 0x279c4dc871d0182) (w 0x2f1c390839b073a 0x24642e9820e810f 0x279c5e38087124a 0x21e00580030e4e))) (q (q (w 0x201a04dc0591645 0x2a60138803157a 0xc400d8045010d 0x144c01a401b8236) (w 0x2b8c097801b0186 0x6c061865f0d9e 0x3efa018c5130b72 0xd60068eb9156a)) (q (w 0x11657180130105 0xc6e08dd30069 0x73c4dc80970062 0x16e400d80c31256) (w 0xda018c00d123e 0x345a4881b1b76 0x320c0178002806b 0xd42568dc10706)))) (q (q (q (w 0x1cbc1d78cab008a 0x6c06189b9012e 0xbe006891f0b72 0x56c14b81030021) (w 0x1c8404b839b1636 0x247c2dc881b1372 0x30c2eb80030062 0xbe017800d0036)) (q (w 0x1972018c1d11e65 0x3449e4035801a 0x2b600688ac810f 0x247a06ac00d11b5) (w 0x3449540d7801a 0x40e006870481fb 0x251a086c00d0e79 0x344a14113801a))) (q (q (w 0x4be006881a8237 0xd72098c00d1189 0x340f84139801a 0x5760068ea282a3) (w 0x3a4a0b2c00d1d71 0x3453a4169801a 0xa6006802882db 0x4aa0bcc00d039d)) (q (w 0xd3c18d400d801a 0x2efc203412b820a 0x3e0c468417f820a 0x2c7aa8a9502fe) (w 0xd1444e8e49001a 0x2e7c7aa417f91ae 0xc46b8e49024e 0xb545c2417f82fe))))) (q (q (q (q (w 0x45e100811703d6 0x74c2e88c7d02e1 0xa0c2c00b001a 0xf7430485ad029a) (w 0x5c457d89d9119e 0x3400b88d103ca 0x3d54621804b0ca6 0x233a0a6c17f0036)) (q (w 0x61406f418795f6 0x6c7aa814d1196 0x61c46840df82fe 0x3d5406f85730aee) (w 0xa06fc17f0036 0x6cc50c414d8b4e 0x15dc46785ab155e 0xc846cd80e91a6a))) (q (q (w 0x310c1a2889d0096 0x3d520bfc00b0006 0x37c46c817f160e 0xd1444e854902e2) (w 0x310c00682011c92 0x23342188a8282ff 0x77c1008e4902fe 0x15240b88c43001a)) (q (w 0x7044ec816e82ff 0x3a418e8a3d075e 0x1cba0b7c5491706 0x7040058f550292) (w 0x526621800d0642 0x5242a980e91411 0x1524621800d0642 0x15240b8816f11aa)))) (q (q (q (w 0x2272074c00d0642 0x3462183450256 0x3d544d680028293 0x4142b48db303ba) (w 0x5be621800d03fa 0x5bc2138b010c65 0x4145048e49075e 0x77c1908345113a)) (q (w 0x22746158c43001a 0x310c0068149068a 0x23440bf80e88293 0xc8456740e98292) (w 0x34468817f02e2 0x2e0a4800b0382 0x282408b827901e9 0x2c1c46c40f58c9a))) (q (q (w 0x3d5407a8e4901be 0x3a4466804b0016 0x524468817102fe 0x341908345113a) (w 0xa005c3391886 0x66409540df8b3e 0x193408b40e99856 0x414504404b8096)) (q (w 0xa600d802881eb 0x38207ac34f01e9 0x940be40e18ca6 0x45e0138180804b) (w 0x1205ec0070179 0x8c0a140058b5e 0x50e24f80028257 0xa0a4c4a70005)))))) (q (q (q (q (q (w 0x1294001416f8be6 0x5160a2800282fb 0xa0bfc59d0005 0x51c00141818b8e) (w 0x6162d08002828f 0x2001c5a50005 0x46402940018d02 0x21637d808480a7)) (q (w 0x46604082b70039 0x61e066801b03dd 0x3320c4caed0199 0x62400d88d9191e) (w 0x6362d789b88313 0x4c208bc0bf022d 0x3540ae83350432 0x5be0b7801082bb))) (q (q (w 0x39f43f28d31020d 0x33f44e986470402 0x414711816e831f 0x1af46fe4191816e) (w 0x2b8c4e0808e8337 0x68e39686bf0343 0x6120d2c49101bd 0x51400141af828e)) (q (w 0x6d60be86728367 0x18a430b827b0049 0x50c03741bd8c46 0x65a0e0c6730ff2) (w 0x52433941978d6a 0x7144028146838b 0x1af424941c5828a 0x37a0e6c66d0cd2)))) (q (q (q (w 0xcbc08541cf82fa 0x1c9c073872f02f2 0x8ec15883d68217 0x231a02ec1f900ba) (w 0x319445a41d38686 0x1720ecc3431176 0x336406e405d83a2 0x12e1a7804a81bb)) (q (w 0x7760a181c50005 0x3419a81510115 0x189a045c1890642 0xb7411741518386) (w 0x1f603e86c683c3 0x15a02ac05519f9 0x284447140578a26 0x12fc55e41e58fd2))) (q (q (w 0x2a4c1f341e9897a 0x184c48d41eb87d6 0x7ce323821a83e3 0x5560e58df302a9) (w 0x15a20fac2191885 0x20408281df149a 0x7e6103860c83bf 0x184c34381c70c49)) (q (w 0x3dc4c780bc838f 0x145c01b80670f62 0x4640b740bd8a32 0x27a447141fd83be) (w 0x1bec6308014840f 0x82e28a8bde802b 0x2adc02f85d10349 0x2364428893a80bf))))) (q (q (q (q (w 0x73c00841a591da 0x22108c16f041f 0x6ba004c04d0196 0x89a0d7c0df0292) (w 0x1ef40e2421f83aa 0x2a40dd41c5828a 0x11c0a842258b5e 0x16c01b87af0122)) (q (w 0x2b2023c51d0a3e 0x26cc5a14091866e 0x33b20a8c08f032e 0x1c84009807d07b6) (w 0x175c5ce89ad0da6 0x420cbcae30b5a 0x104113cdf1036a 0xef405d42298cfa))) (q (q (w 0x25d40cd81a3027a 0xdc01c8ae311ae 0x2c6c3f9871d0b7e 0x6fc5a040bb8b62) (w 0x66e45888d70176 0x66c3c581c506f5 0x65c114871f0706 0x2374315818315d6)) (q (w 0x60e46c821911b2 0x1acc01b86010089 0x32242d88b55007a 0x58446e87f31162) (w 0x60c4f8868d0e3e 0x72c01c8150807b 0x16cc2d88123008b 0x97c108419b8fe6)))) (q (q (q (w 0x1e2c1bd83791e3e 0x66c7b3805f11ae 0xe0c0b0803d0402 0x1a344f885a90e3e) (w 0x65a01ec8dd0306 0x83a0c1c8dd0c56 0x37cc4f981c10302 0xdc3e586c7052e)) (q (w 0x19f402086830d2e 0x14a0cbc1030c56 0x8420cdccdb0f7a 0x6840b880bb052e) (w 0x5140cd8b0b0072 0x37e42d48f67030a 0x17440cb871d0e3e 0xcac39689c11f72))) (q (q (w 0x60c0c585b1140a 0x232446e87f311b2 0x281205dc8b1007a 0x1a344f88b550c02) (w 0x232446e88b10176 0x9431240bb807a 0x6140a2819b1616 0x8c46fc85a91196)) (q (w 0x27042e881970e3a 0x3ee42d88a050e5a 0x62c46c88c90fe6 0x85401e88dd0306) (w 0x1ca462d41718176 0x12540b58309061a 0x2343c780d30f26 0x1be430a83c902a2))))))))) (q (q (q (q (q (q (q (q (w 0x2d0431286d90dee 0xf1c346827b04ee 0x16cc02289f10b66 0x1c7c0b083c701ca) (w 0x1ba022c9f10d1a 0x5140a38053003e 0x61410781430292 0x3747b385d101be)) (q (w 0x16a438f8045140a 0x5c4367868d13e2 0xf446480bb042a 0xbf200fc7f311ba) (w 0x3ea01ec15f02c2 0x7a037c13d01e2 0x72c037408d940e 0x754009807c80df))) (q (q (w 0x146c2f38725137a 0x34e58286728177 0x86a06ec1490cf5 0x643228b05101a) (w 0x19f402086750ce6 0x7c086895d01e3 0x56c40e892881f7 0x134108862703c2)) (q (w 0x37c46d582f5043a 0x1a6434b85a9007a 0x2574390867d0082 0x1d3c46181c90732) (w 0x23400f80fb102e 0x3ee08680f0807b 0x5267ab82191815 0x14c0c080b90309)))) (q (q (q (w 0x3e32029c0990382 0x6040d981450706 0x14c33e87bd0e3e 0x335403c8149040a) (w 0x26606986ec80a7 0x434029820500ca 0x23400f81030c8e 0x2e4107403d807a)) (q (w 0x1040da8df10422 0x24c38f88ff0cfa 0xf41cc87210b52 0x2e1a01ec08d003e) (w 0x38ac02687ad01f6 0x231c0e48d0f17ae 0x252400f81030a4e 0x11a029c03d103e))) (q (q (w 0xe8437e8a3b0b7a 0x1c7c30982d9073e 0x1044a288f1125a 0x14c014821919aa) (w 0x7c081852708b6 0x14e01e881f1292 0x32c02681e114cd 0x207c46381c91c56)) (q (w 0xa474a408d9a1e 0x14c4898bd7011a 0xf600f803d1292 0x7a029c6931621) (w 0x33200fc03d12be 0x7e00f8189140e 0xda01ecccf0069 0x3892046c22118e2))))) (q (q (q (q (w 0x8d403a839d0f46 0x1d630880491a9e 0xefc7dc81f703d5 0x18441e1807518de) (w 0x28203acd4f1c52 0x3aea049c1a50d1a 0x1c6c08a40a183aa 0x11c4ae8b41033e)) (q (w 0x1bdc03187d30026 0xdc0bb81c305ea 0x1bec5c08d0f1636 0x2c6c68780130142) (w 0x203c72889251702 0x2860be814c808f 0x3f0411a40cb82de 0x34e30883c315c6))) (q (q (w 0x23c41c083af013d 0x240c1cc816304be 0xc0be801100f2 0x240c2d485ad038a) (w 0x2f5c58d8a391d2a 0x279c06988dd00f2 0xe00f81030a4e 0x30ac3378135114d)) (q (w 0x343c57183af077a 0x33c06488bf11d2 0x2c6c39080950b7e 0x24fc0238399101e) (w 0x149c367800311aa 0x64a001c01f0206 0x1245718d0f17ae 0x279c56c81590c22)))) (q (q (q (w 0x2b64111801f0006 0x61c001c01f0006 0x6c4155824e808f 0x70c0f68add0612) (w 0x24c47686fb0242 0xe0c3ce892903ae 0x1c84026806300f6 0x2c6c5d28c8f1e62)) (q (w 0x18441e180790b5a 0x197c0c480cd00ee 0x279c00180cd03de 0x3b2023c01f008e) (w 0x16b44f8893b0036 0x7c00180cd008e 0x7e34c82328007 0x11e06a8079012d))) (q (q (w 0x343c58d8bd70071 0x2b8c03f8de3011e 0x71458c818480ef 0x4bc03b85d10bae) (w 0x257203dc0d50186 0x21c023807b0156 0x7ca03dc00301aa 0x37c43398099160a)) (q (w 0x46c66a806500ff 0x1ec03c8a79012e 0x434001816501aa 0x19f406280aa80cb) (w 0x306c0b4809712ba 0x5e408680c313b2 0x5e403b808701fa 0x30c06a812f00ca)))))) (q (q (q (q (q (w 0x257c08940658006 0x196001806501aa 0x323c0894079830e 0xc03280cd00f2) (w 0x35945e782348007 0x2e005800280cb 0x13e419a80e90261 0x40c0488c7f15fa)) (q (w 0x2c06a8003001a 0x354097807680f3 0x2c04381790186 0xce4001407780f2) (w 0x1ee0c3807680f3 0x574001800d03ea 0x286203dc00300f6 0x21e4fa8d9b029e))) (q (q (w 0x2b7418680ef01b5 0x14c034409183da 0x43c002406981ca 0x22ac07988ec8127) (w 0xf144f240959252 0x1dc03c8188812f 0x44c4af818880f3 0x1de03b807900f6)) (q (w 0x2dc0c883cd02dd 0x11e005804680f3 0x30c1d781790e5d 0x3d4023808b170a) (w 0xcd419b8131015a 0x3540018321001a 0xe03b862b0016 0x1c0c001400b85d6)))) (q (q (q (w 0x11e00f808e801b 0x4047ae815b00d9 0x1a646a7804900ca 0x184408080498d2e) (w 0x344f38d931b22 0x1b6505880280cb 0x1de47a8bcd11e5 0x19400d812700c9)) (q (w 0x22e0dd88a280f7 0x334047c5ad0fdd 0x19603d80650133 0x1ee40b81bb1239) (w 0x19204fca3f1145 0x2fcc16940ab99aa 0x191410c8a990dde 0x34080867d0f92))) (q (q (w 0x30d2056c10d00ca 0x39c08686ef0576 0x2de080867d193e 0x1914056800d0156) (w 0x284a055c18700ca 0x16bc05840ad8402 0x30e3468f788163 0x2ac3f780c58202)) (q (w 0x85c4e940ab801a 0x2cbc67d40c9970a 0x33e323863917ba 0x864323800d016e) (w 0x20205bc065019a 0x34e001801d0332 0x33408680f10201 0x2de03280b7001a))))) (q (q (q (q (w 0xa062c00d0189 0x3143f7405580aa 0x1a3452a40b7816e 0x23cc64388f4818b) (w 0x13ac14f807c81ab 0x2cb41da8c1b07ca 0x26e404b85af0e36 0x1b3c32f80650c56)) (q (w 0x2ac00680d51bf2 0x6344904065816e 0x2ac00680d500ca 0x2da032c01b016e) (w 0x1da032c065011e 0x10438f8b770712 0x194055800d00ef 0x1f604a894880cb))) (q (q (w 0x1a2047c513043d 0x2c438e40958396 0x13c02e8106812f 0x8044e980f51a62) (w 0xca027c0030692 0xf0c72585371f52 0x23c45f389210c22 0x2c4f3893f1a22)) (q (w 0x231c1a388ae8067 0x4641eb801c80bb 0x228a055c003003b 0x2ac1a288a11a12) (w 0x122055c00d00ca 0x3644080806d0c22 0x12600680ab1b26 0xc032801d1135)))) (q (q (q (w 0x1b60ec8064803b 0x1b2055cafb1171 0x1c8200ec1d3003a 0x1941978c7b146e) (w 0x126024806d801a 0x34a058c18f0005 0x2c444d8c771cfa 0x2c602480650642)) (q (w 0x2aa05bc6470191 0x32140e987030686 0x2c403280490432 0x33c4a740b18006) (w 0x4b4024810b00ca 0x244a024c0650162 0x6f438f40b18296 0x24ec00784110d1a))) (q (q (w 0x77c718400f8016 0x174471980030092 0x39e40ac83b50e5e 0x1da064c00d0092) (w 0x12c006805580aa 0x1b402480c901ea 0x1b61a2817a8097 0x12c01f804900e6)) (q (w 0x13c02a407780ca 0xfc024806d00ee 0x12600680650096 0x194024801d129d) (w 0x1264f8807a803b 0x12e29880270375 0x332027c0990039 0x6c020801d012e))))))) (q (q (q (q (q (q (w 0x76027801d001a 0x7e2027c0c5102d 0x38a41ee83bf077a 0x24642ee80750e5e) (w 0x1564018921122a 0x3bdc34d85a903b9 0x741c18c0f0e42 0x174405040658006)) (q (w 0xdec1d7872f0022 0x84c036c01d038a 0x28c59a407780ca 0x37a45578c4f009a) (w 0x30438e8e010d32 0x279c03b892d1a22 0x1bb203bc00b0222 0x74607850d0d36))) (q (q (w 0x1dc02a40978006 0x1b3c00b80ad01c2 0xc381845b042a 0x10ec506891480ef) (w 0x238c19780751232 0xc38182151006 0xc8c1ec837a8133 0x1dc056c0650143)) (q (w 0xc00e81c50e06 0x8c40128b40818b 0x3a642d8832f0776 0x3b42e185c1146e) (w 0x1b3c04c80c50082 0x2c03b8703042a 0x25c05040c58006 0x360204bc01d038a)))) (q (q (q (w 0xebc0ca85130a32 0x541bd80af1bd2 0xe0c0e287790f86 0x3b434b801f009a) (w 0x1c746d28dbb0e42 0x34444788921025a 0x1c0c03b80c5103e 0x74367811108b6)) (q (w 0x56c5c040158006 0x2b8c6a7819300ef 0x24642d88b1b00a2 0x1464f38905189a) (w 0x7140b1806500d9 0x7441044065803a 0x2dc028406d8006 0x3dbc74c86131466))) (q (q (w 0x194001804101da 0x3e40fe822a8143 0xd5400680a10432 0x2b2050c003002a) (w 0x92056c01d038a 0x8c43098b411616 0x28dc74c832f0776 0x1c7c076839d0736)) (q (w 0x2b4057c00b0082 0xa41ce8032818b 0x2f9c4908c131b82 0x54050800d018a) (w 0x2da00ac2150222 0x152019c00306aa 0x4440198017044a 0x1c0c22d82150d9e))))) (q (q (q (q (w 0x12a02ac003002a 0x44404c804b8a2a 0x248204cc6cf0b5a 0x15404c881f0376) (w 0xc00a81110e06 0x12c028892080ab 0x444019800d0b5a 0x142019c055002a)) (q (w 0x12c33e807f80fe 0x44400e8ba5015e 0x342d6810d042a 0xce02a80150066) (w 0xcc2d6804b1bfd 0x5600180150222 0x345458d80770469 0x22e448c8ae303ce))) (q (q (w 0x2ac45d403393ce 0x1de2dc803280ab 0x19146624099801a 0x19407680990143) (w 0x2b41094099801a 0x1afc03040ab8066 0x281450884af0462 0x18c3df879d0776)) (q (w 0x301c58583c300b6 0x58400e836114aa 0x3a64030c6130e3a 0x25c38e8063946e) (w 0x2ac07886450e3e 0x540068099129e 0x12c0194097821a 0x3405085ad0222)))) (q (q (q (w 0x2661ce82348067 0x4444f381bb040d 0x19f400c80408143 0x340508645174a) (w 0x43400a80970066 0x6fc07b85308033 0x1d443e180210c42 0x1c846d2801f006e)) (q (w 0x3444490871d1b76 0x3400fcb1b103e 0x44400c88c703a6 0x84a00cc0150d9e) (w 0x7a010c05100ca 0x7e08888c703a6 0x2454571813d152d 0x2a2c5198079006e))) (q (q (w 0xe6c7b781610c26 0x3b477b8e9914aa 0x7403280210082 0x5400c800d003e) (w 0x18c77b40218d9e 0x253c05680f1005a 0x3400f80210156 0x5600a810d0d9e)) (q (w 0x19f4020807f1241 0x342d68ba50096 0x740868019002a 0x79c04640158222) (w 0x200c45c89191a2a 0x26200cc5af0b66 0x245200fc9190396 0x52010c8e31b96)))))) (q (q (q (q (q (w 0xd2c0014015830e 0xce1a48002805b 0xa025c1d10005 0x300400140518102) (w 0x1e667e800280c7 0x9203fc9d30005 0x2c05240258016 0xc601880028017)) (q (w 0xa040c1190005 0x2c40b7800f03be 0x1c841ce80170102 0x33400687550b72) (w 0x272001c215002a 0xcbc1dd872d0016 0x6dc33a400b8222 0x1440408003041a))) (q (q (w 0x32ac33e800b024a 0x16e442e81090e3a 0x152406681590eaa 0x1a2001c00d002a) (w 0x2e9401183bd0d2a 0x1cbc5c0807b0212 0x5643aa85d7027e 0x38c2d680150222)) (q (w 0x4ec00e800d0006 0x12cc0384003802a 0x54c3c1827f0b1a 0x21c39085d30a36) (w 0x16b401d8ba513ea 0x2e00a801d06c2 0xc3aa8afb014d 0x33400a8159001a)))) (q (q (q (w 0xc054800a801f 0xe006800f0b5a 0x3a64225806d1f31 0x6ac35489f10c82) (w 0x564008872f0e5a 0x98410083af079e 0x7403c807f01ea 0x34001802d002a)) (q (w 0x15a44d881588017 0x41440a83af079e 0x5400e805118ee 0x89c602400f805a) (w 0xe6c06840178cfa 0x17744ec8013077e 0x1c747bc8f3f02c2 0x15402780170e3e))) (q (q (w 0x5409d8e0d02b2 0xc005800d001e 0xe0c70f400b803a 0x4ec70681590e42) (w 0x82c2d68015003a 0x34001800f0016 0x3e00b801c8017 0x51c1bf4013802a)) (q (w 0x97c1c1803101ba 0x85405782110e3e 0x3340ac801d0016 0x3400a85a90026) (w 0x4dc6e6803c8047 0x3a64108825f0d42 0x8c38f805f0706 0x56400e800b0006))))) (q (q (q (q (w 0x3de42d48013019a 0x76a001c00d002a 0x2dfc507872f00ae 0x28dc0018f3f0bba) (w 0x3340ac800d0016 0xe009871d002a 0x16b400a81110091 0x64a001c003001a)) (q (w 0x92005c93b0d32 0x448d40138352 0x24fa000c9191242 0x1d200ac9250176) (w 0x16241c54023868a 0x6a40d386fd0a36 0x16cc31283c3004a 0x32c008402d8b6a))) (q (q (w 0x714056803b82c6 0x248201ec01d001a 0x125404240499642 0x1e0c6f4840b00a3) (w 0x12f402d80710f7e 0x12428a8d431b4a 0x16b45d2872104fe 0xc045801d06c2)) (q (w 0x2484011891880ab 0x135c4f380548047 0x7401982610022 0x15601e865f001a) (w 0x8e00180231145 0xb8c0ab863311d1 0x187420581ad0f6a 0x3fc0268ac11bd2)))) (q (q (q (w 0x350c6d280bf097a 0x1c7413f81bb027e 0x8c2d7851516fa 0x1b3c01e805513ce) (w 0xf62a4800d042a 0x5140a388810405 0x44036803b0422 0x20a01dc03304c2)) (q (w 0x72c01b800b0246 0x4a413f8b75097a 0x14545be871d1a86 0x4426b803b0b5e) (w 0x1d5400e803304c2 0xf44f3817b001a 0x1b44307403b8006 0x1784396819d0016))) (q (q (w 0xeec0618da50bc6 0x5ec3aa8b750282 0x1d5451f81250006 0xec01e89e7001a) (w 0x185c4cc809a8077 0x36ec6278ac1022e 0x344471685330252 0x30449f88af125a)) (q (w 0x279c367802300ca 0x85400680030076 0x142738050807b 0x5cc6f487bf0f06) (w 0x4ac02d8071000e 0x14c438e80bf097a 0x540458da50736 0x82c2d7813f16fa)))))))) (q (q (q (q (q (q (w 0xc4f3801d06c2 0x1401e80ac800b 0x197c10a86cf0046 0x16006803b13ce) (w 0x5d40478d6f0015 0x7a413f8a7b137a 0x279c38e872116ea 0x16e43aa8e010a26)) (q (w 0xec00280a70eaa 0x4c37e4005801a 0x6e462783c30c4a 0x1c7c011800b82c2) (w 0x3410a871d13ce 0x4e0028b650082 0x4750800b0e39 0x1045b280130d9e))) (q (q (w 0x60068215000a 0x24410581d711c5 0xe401281a90dfa 0x16d438f83c30706) (w 0xd1402989f10c4a 0x24745c68c4d1232 0xc00e88031146 0x400d80cd042a)) (q (w 0xfcc0494005801a 0x1c43df87830d96 0x4fc38e84bd00b6 0x14c41ce839b004e) (w 0x16bc00e83610e42 0x197c002800b8a2a 0x3b2002c001019a 0x49a009c041005a)))) (q (q (q (w 0x2aa000c001000a 0x16006800100ca 0x183c56084dd00b1 0x6741538da5017a) (w 0x34446dd86111592 0x2484463893f115e 0x152400686cf000a 0x56000800313ce)) (q (w 0x16b400580490115 0x6406c401b8006 0x2c00f89208033 0x6438e872104fe) (w 0x197c00089e7002a 0x28c0154015801a 0x379c1538aab0816 0x2abc6d2861100d6))) (q (q (w 0x22bc4968d111c5a 0x1449088c7127e 0x226c4f3800d002a 0x11a002c0010006) (w 0x189404484330bca 0x102c06380bf00ce 0x2af455786110826 0x22bc02e892d0b5e)) (q (w 0x2484463881f127e 0x47200fc0030002 0x22e448a8e290032 0x2c40188a31232) (w 0x54002820b003e 0x197c0008003001a 0x353c091893a800b 0x2b8c0f189c50166))))) (q (q (q (q (w 0xc0bd8159033a 0x1400089e71136 0x1dc38e40058006 0x1c7468880010082) (w 0x60028041001a 0x2c5c64005830e 0x3400ccba5002b 0x1400080cd0cbe)) (q (w 0x2b2000c001024e 0x22002c0010432 0xb944828a8b004a 0x55466a86f905c6) (w 0x76c01085b11f72 0x1fac002800b11c6 0x85410c8029007e 0x3432f86cf0c56))) (q (q (w 0x2b2002c0030002 0x3c438e8d1100ca 0x14000800d021a 0x197c00687eb0036) (w 0x69c0e640058006 0xdc01287bb000e 0x2d04309827b1616 0x10452a8e991a22)) (q (w 0x3b410a800782c2 0x104006871f0013 0x2b8c08f401b800a 0x152466a8f6f0086) (w 0x26f46518666803f 0x3cfc53d8177027a 0xdc3bc87bb003e 0x71c0df8b0b0072)))) (q (q (q (w 0x184c603809f00c2 0x3a6468880071682 0x1c7c076816114aa 0x140208001001a) (w 0x6e001801b1136 0x248448d806f006d 0x6c2d985af0736 0x1c7c52a80ed02c2)) (q (w 0x160028041001a 0x369a00dc1230129 0x1e41308011089e 0x400e803300fe) (w 0xc8c6988146803f 0x8440ff825f0062 0x1c7c38e83830b52 0x86000801d001e))) (q (q (w 0x248448e804511c5 0x13c32f80210016 0xfc10a8005001a 0x3a82010c01f0006) (w 0x340768005000e 0x16bc0f28920800f 0x7c01080ed000e 0x1e10a800d000a)) (q (w 0x35e44328ba50299 0xb1c03986411c42 0xcc03f82610022 0x46100801d0006) (w 0x7e02581fb10ad 0x5e00e8005002d 0x3cfc51b80eb013d 0x6bc010c5d102b2)))))) (q (q (q (w 0x4400b871d0b52 0x140068003000e 0x7e00e8001003e 0x31c41cd801b1241) (w 0x5403e800b0e3e 0x44027865f003e 0x4002800d000e 0x24750400b8006)) (q (w 0x2600680050016 0x2400985af03e1 0x854003800b01da 0x59c1084007801a) (w 0x74007871d0b52 0x5fc7ca80348013 0xc8c33d8137072e 0xe0c2d4821104be))) (q (w 0x24007871f0e3a 0x740038003000a 0x13440b640098002 0x5f427984f910b2) (w 0x7400180b9044e 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1884281),(1,1253497),(2,17047625849),(3,17047036025),(4,1144043512397766746),(5,4868360204100375635329300271407194),(6,213),(7,131949516398682),(11,139646097793114),(12,1080980466922504283),(14,1523833),(16,5152326317951891875056864346341469),(23,132506923466872),(26,131957033337000),(47,990861744594051162),(49,130304477339796),(90,116558635663509),(92,14967029966),(102,2089050),(107,14228062292),(111,122060556288090),(118,1917020),(137,16107110512),(147,2089194),(153,127558852796623),(156,101717040758936),(161,129206375243866),(172,17047617662),(194,122060555894874),(195,2089201),(215,8670969634719595249754),(231,1058467972988395610),(263,1058467972988125274),(265,1917013),(1311,884821),(1485,1058450378654703779),(1607,925787),(1784,129758144192687),(1868,128657088397405),(1970,927846539149631651),(1980,131955623329885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2466443 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x6bc0e78f651735 0x2c01a81328023 0xe0c2d480110172 0x4007871f0e3a) (w 0x18c3524001803a 0x37c05a8df10286 0x740018185041e 0x1c742d480030042)) (q (w 0x240008139002e 0x1c001800d000a 0xe647891c8003 0x3432f80190001) (w 0x17c7bc4001800a 0x142d481591d32 0x1e006800101da 0x3b400385af0005))) (q (q (w 0x6002800d0002 0x197c00c4003830e 0xc0068001019a 0xc09380008007) (w 0x35c01782128003 0x44a001c001001a 0x28fc34680030002 0x800d01ae)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h79 h114 h119 h122 h123 h125 h126 h188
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
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466443 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3916,(R u1 Z7 1),(R u1 Z7 1)⟩,Z933,(R (R Z1687 u105 105) u113 113),(R u48 Z2437 48)⟩,⟨⟨(R u71 Z303 71),Z3996,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1086 70),Z1842,(R u62 Z2755 62)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,(R u122 Z1313 122),(R u48 Z2019 48),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u7 Z695 7),(R (R Z1480 u89 89) u125 125),(R Z2274 u112 112),Z3443⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3938,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z975 u52 52) u148 148),(R Z1743 u114 114),(R u50 Z2560 50)⟩,⟨⟨(R u1 Z373 1),Z4018,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),Z1889,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1375,(R u57 Z2081 57),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z790 u79 79) u96 96) u112 112),(R u62 Z1500 62),(R (R Z2325 u105 105) u125 125),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,Z1775,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z428,Z4043,Z428,Z428⟩,(R u32 Z1172 32),(R u70 Z1935 70),Z2823⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,(R u32 Z1392 32),(R u122 Z2160 122),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R u50 Z852 50),Z1547,(R u62 Z2346 62),Z3689⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3978,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1048,Z1812,Z2703⟩,⟨⟨Z468,Z4065,Z468,Z468⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2897⟩,⟨(R u6 Z653 6),Z1428,(R (R Z2217 u105 105) u123 123),Z3380⟩,⟨Z900,(R u32 Z1599 32),(R u48 Z2390 48),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z942,(R u50 Z1699 50),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u79 79),Z4004,(R (R u71 (R Z314 u69 69) 71) u79 79),(R (R u71 (R Z314 u69 69) 71) u79 79)⟩,(R u70 Z1095 70),Z1848,(R u62 Z2761 62)⟩,⟨⟨(R Z521 u79 79),Z4104,(R Z521 u79 79),(R Z521 u79 79)⟩,(R (R Z1344 u59 59) u155 155),Z2034,(R u122 Z3089 122)⟩,⟨(R u7 Z703 7),(R u62 (R u32 Z1485 32) 62),Z2281,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3942,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z983,Z1748,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z382 1),Z4027,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),(R Z1900 u69 69),Z2808⟩,⟨⟨Z563,Z4128,Z563,Z563⟩,Z1379,Z2122,Z3231⟩,⟨(R u1 Z800 1),(R (R Z1530 u96 96) u126 126),Z2329,Z3632⟩⟩,⟨⟨⟨Z164,Z3960,Z164,Z164⟩,Z1022,Z1783,Z2681⟩,⟨⟨Z437,Z4048,Z437,Z437⟩,Z1186,(R u70 Z1944 70),Z2830⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4164,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1403,Z2170,Z3320⟩,⟨(R u50 Z860 50),Z1553,(R (R Z2376 u112 112) u126 126),Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3982,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z474,Z4071,Z474,Z474⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2902⟩,⟨(R u70 Z667 70),(R (R Z1450 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),Z3386⟩,⟨Z907,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2395,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z949,(R u50 Z1707 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4008,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1102 70),Z1852,(R u50 Z2766 50)⟩,⟨⟨Z527,Z4110,Z527,Z527⟩,Z1353,(R Z2061 u112 112),(R u122 Z3093 122)⟩,⟨(R u32 Z745 32),(R u62 Z1490 62),(R (R Z2300 u61 61) u173 173),Z3500⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,Z991,Z1754,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z391 u137 137),Z4032,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1144 71),(R u6 Z1914 6),Z2813⟩,⟨⟨Z577,Z4135,Z577,Z577⟩,Z1384,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z814 u145 145),(R u32 Z1535 32),Z2336,Z3642⟩⟩,⟨⟨⟨Z190,Z3968,Z190,Z190⟩,Z1032,Z1794,Z2691⟩,⟨⟨Z446,Z4053,Z446,Z446⟩,Z1202,(R u70 Z1950 70),Z2862⟩,⟨(R u6 Z638 6),Z1410,(R (R Z2192 u44 44) u171 171),Z3352⟩,⟨Z873,Z1575,Z2382,Z3823⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3986,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1065 6),Z1832,Z2736⟩,⟨⟨Z481,Z4076,Z481,Z481⟩,Z1277,(R u71 Z1991 71),(R Z2908 u119 119)⟩,⟨(R u70 Z674 70),Z1456,Z2257,Z3413⟩,⟨Z919,(R u1 Z1644 1),Z2401,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3932,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,Z1721,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4014,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1113 7),Z1880,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4117,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2074 57),(R Z3103 u123 123)⟩,⟨(R u48 Z752 48),(R u62 (R u32 Z1494 32) 62),Z2306,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z995,Z1768,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4037,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1158 u119 119),(R u6 Z1921 6),Z2818⟩,⟨⟨Z590,Z4153,Z590,Z590⟩,(R u32 Z1388 32),(R u122 Z2155 122),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R u32 Z1540 32),(R u62 (R u48 Z2341 48) 62),Z3651⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3972,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1039,Z1798,(R Z2695 u114 114)⟩,⟨⟨Z454,Z4059,Z454,Z454⟩,(R u57 Z1220 57),(R u7 Z1962 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z647 6),(R Z1423 u96 96),Z2201,Z3373⟩,⟨(R Z895 u114 114),(R (R Z1585 u79 79) u96 96),(R u48 Z2386 48),Z3866⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3992,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),Z1837,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z493,Z4081,Z493,Z493⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨Z682,(R (R Z1476 u89 89) u125 125),Z2265,Z3424⟩,⟨Z926,(R Z1661 u161 161),Z2425,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3917,(R u1 Z15 1),(R u1 Z15 1)⟩,Z935,Z1693,(R u48 Z2439 48)⟩,⟨⟨(R u71 Z309 71),Z3997,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1089 70),Z1843,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,(R Z1316 u89 89),(R u48 Z2022 48),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u7 Z697 7),Z1481,(R Z2275 u112 112),Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3939,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z976 u52 52) u148 148),(R Z1744 u114 114),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z376 1),Z4021,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),Z1890,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,(R u32 Z1376 32),(R u57 Z2083 57),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z792,Z1512,(R Z2326 u125 125),Z3550⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,Z1002,Z1777,Z2678⟩,⟨⟨Z431,Z4044,Z431,Z431⟩,(R u32 Z1174 32),(R u70 Z1938 70),Z2824⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,(R u32 Z1393 32),Z2161,Z3317⟩,⟨(R u50 Z854 50),Z1549,(R u62 Z2348 62),Z3690⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3979,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1051 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2704⟩,⟨⟨Z469,Z4066,Z469,Z469⟩,(R u57 Z1231 57),(R u7 Z1973 7),Z2899⟩,⟨(R Z656 u142 142),Z1429,(R (R Z2219 u105 105) u123 123),Z3382⟩,⟨Z902,(R u32 Z1601 32),(R u48 Z2392 48),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u50 Z1701 50),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z315,Z4005,Z315,Z315⟩,(R u70 Z1097 70),Z1849,(R u62 Z2762 62)⟩,⟨⟨(R Z522 u79 79),Z4107,(R Z522 u79 79),(R Z522 u79 79)⟩,(R (R Z1345 u59 59) u155 155),Z2043,(R u122 Z3090 122)⟩,⟨(R u7 Z704 7),Z1486,Z2283,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3943,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z986,Z1749,Z2594⟩,⟨⟨(R u1 Z383 1),Z4028,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2809⟩,⟨⟨Z574,Z4129,Z574,Z574⟩,(R u32 Z1380 32),Z2124,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z804 1),(R (R Z1531 u96 96) u126 126),(R u48 Z2330 48),Z3633⟩⟩,⟨⟨⟨Z187,Z3961,Z187,Z187⟩,(R Z1025 u5 5),Z1784,Z2682⟩,⟨⟨Z440,Z4049,Z440,Z440⟩,Z1190,(R u70 Z1946 70),Z2831⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4166,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1404,Z2185,Z3321⟩,⟨(R u50 Z863 50),Z1560,(R (R Z2378 u112 112) u126 126),Z3818⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3983,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1826,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,Z1269,(R u7 Z1978 7),Z2903⟩,⟨(R u70 Z668 70),(R (R Z1451 u61 61) u157 157),Z2251,Z3388⟩,⟨Z911,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2396,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u50 Z1710 50),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4009,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1103 70),(R Z1874 u5 5),(R u62 Z2767 62)⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,Z1354,(R u57 Z2067 57),(R u122 Z3094 122)⟩,⟨(R u48 Z746 48),(R u62 Z1491 62),(R (R Z2301 u61 61) u173 173),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,Z1757,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z396 65),Z4033,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u6 Z1915 6),Z2814⟩,⟨⟨Z578,Z4136,Z578,Z578⟩,Z1385,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u65 Z821 65),(R u32 Z1537 32),(R u62 Z2337 62),Z3644⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3969,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1034,Z1795,Z2692⟩,⟨⟨Z450,Z4054,Z450,Z450⟩,(R Z1210 u96 96),(R u70 Z1951 70),Z2863⟩,⟨(R u6 Z641 6),Z1411,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3353⟩,⟨Z876,Z1578,(R u48 Z2383 48),Z3824⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3987,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1067 6),Z1833,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z484,Z4078,Z484,Z484⟩,Z1286,(R u71 Z1993 71),(R Z2909 u119 119)⟩,⟨(R u70 Z676 70),Z1457,Z2258,Z3415⟩,⟨Z921,(R u1 Z1647 1),Z2419,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3933,(R u65 Z33 65),(R u65 Z33 65)⟩,Z963,Z1724,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4015,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),Z1881,Z2782⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4118,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2076 57),(R u62 Z3178 62)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u62 (R u32 Z1496 32) 62),Z2311,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,Z1769,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z421,Z4038,Z421,Z421⟩,Z1163,(R u6 Z1923 6),Z2819⟩,⟨⟨(R Z601 u5 5),Z4154,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,Z2156,Z3295⟩,⟨Z845,(R u32 Z1541 32),(R u48 Z2342 48),Z3661⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3973,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1041,Z1799,(R Z2697 u114 114)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u57 Z1223 57),(R u7 Z1965 7),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z648 6),(R Z1424 u96 96),Z2203,Z3375⟩,⟨(R Z896 u114 114),(R u32 Z1590 32),(R u48 Z2387 48),Z3868⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3993,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),Z1838,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,(R (R Z1294 u58 58) u154 154),(R Z2005 u119 119),(R u57 Z2928 57)⟩,⟨(R u7 Z688 7),(R (R Z1477 u89 89) u125 125),Z2269,Z3425⟩,⟨Z928,(R u65 Z1670 65),(R (R Z2430 u79 79) u112 112),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3918,(R u1 Z16 1),(R u1 Z16 1)⟩,Z937,(R u50 Z1696 50),(R u48 Z2450 48)⟩,⟨⟨(R u71 Z310 71),Z3998,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1091 70),Z1846,(R u50 Z2759 50)⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,Z1322,(R u48 Z2025 48),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨(R u7 Z700 7),(R u32 Z1482 32),Z2276,Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3940,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z977 u52 52) u148 148),(R Z1745 u114 114),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z377 1),Z4023,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),Z1892,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z559,Z4126,Z559,Z559⟩,Z1377,Z2086,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z795 1),Z1513,(R (R Z2327 u105 105) u125 125),Z3609⟩⟩,⟨⟨⟨Z162,Z3958,Z162,Z162⟩,Z1003,Z1778,Z2679⟩,⟨⟨Z433,Z4045,Z433,Z433⟩,(R u32 Z1178 32),(R u70 Z1940 70),Z2828⟩,⟨⟨Z616,Z4161,Z616,Z616⟩,(R u32 Z1394 32),(R u122 Z2163 122),Z3318⟩,⟨Z856,Z1550,Z2360,Z3696⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3980,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1053 u69 69),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2707⟩,⟨⟨Z472,Z4067,Z472,Z472⟩,(R u57 Z1232 57),(R u7 Z1974 7),Z2900⟩,⟨(R u70 Z661 70),Z1434,(R (R Z2220 u105 105) u123 123),Z3384⟩,⟨Z903,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2393,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,Z1704,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4006,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1099 70),Z1850,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R Z525 u79 79),Z4108,(R Z525 u79 79),(R Z525 u79 79)⟩,(R (R Z1346 u59 59) u155 155),Z2049,(R u122 Z3091 122)⟩,⟨(R u7 Z706 7),Z1487,(R (R Z2297 u61 61) u173 173),Z3496⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3944,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z987,Z1751,Z2613⟩,⟨⟨(R u1 Z385 1),Z4029,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),Z1905,Z2811⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,(R u32 Z1381 32),Z2126,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z806 1),(R (R Z1533 u96 96) u126 126),(R u62 (R u48 Z2332 48) 62),Z3635⟩⟩,⟨⟨⟨Z188,Z3962,Z188,Z188⟩,(R Z1027 u5 5),Z1786,Z2683⟩,⟨⟨Z442,Z4051,Z442,Z442⟩,Z1193,(R u70 Z1947 70),Z2832⟩,⟨Z633,Z1405,Z2188,Z3328⟩,⟨Z866,Z1571,(R (R Z2379 u112 112) u126 126),Z3820⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3984,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),Z1828,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z478,Z4073,Z478,Z478⟩,Z1274,(R Z1979 u167 167),(R Z2906 u119 119)⟩,⟨(R u70 Z670 70),(R (R Z1452 u61 61) u157 157),Z2252,Z3390⟩,⟨Z913,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2398,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z951,Z1715,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4010,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1105,(R Z1875 u5 5),(R u62 Z2768 62)⟩,⟨⟨Z530,Z4113,Z530,Z530⟩,Z1365,(R u57 Z2070 57),Z3095⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1492 32),(R (R Z2302 u61 61) u173 173),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3948,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z993,Z1760,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z399 65),Z4034,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2815⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,(R u32 Z1386 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u32 Z1538 32),(R u62 Z2339 62),Z3645⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3970,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1035,Z1796,Z2693⟩,⟨⟨Z451,Z4057,Z451,Z451⟩,(R Z1213 u96 96),Z1952,Z2869⟩,⟨(R u6 Z642 6),Z1415,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3355⟩,⟨Z882,(R (R Z1581 u79 79) u96 96),(R u48 Z2384 48),Z3825⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3988,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1069 6),Z1834,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨Z487,Z4079,Z487,Z487⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1997 71),(R Z2910 u119 119)⟩,⟨(R u70 Z677 70),Z1462,Z2259,Z3417⟩,⟨Z923,(R u1 Z1649 1),Z2420,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z973 u52 52) u148 148),Z1730,(R u50 Z2547 50)⟩,⟨⟨Z368,Z4016,Z368,Z368⟩,(R u7 Z1118 7),Z1883,Z2783⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4119,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1373 u123 123),(R u57 Z2078 57),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u62 (R u32 Z1497 32) 62),Z2317,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,Z1772,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z424,Z4039,Z424,Z424⟩,(R u32 Z1168 32),(R u6 Z1924 6),Z2820⟩,⟨⟨(R Z602 u5 5),Z4155,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u122 Z2157 122),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨Z847,(R u32 Z1543 32),(R u62 (R u48 Z2343 48) 62),Z3663⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3974,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1043,Z1800,(R Z2699 u114 114)⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z650 6),(R Z1426 u96 96),Z2205,Z3376⟩,⟨(R Z897 u114 114),(R u32 Z1593 32),(R u48 Z2388 48),Z3896⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3994,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1076 6),Z1839,Z2753⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,(R (R Z1295 u58 58) u154 154),Z2011,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u7 Z691 7),(R Z1478 u125 125),(R Z2270 u112 112),Z3427⟩,⟨Z929,(R u65 Z1673 65),(R (R Z2432 u79 79) u112 112),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3919,(R u1 Z17 1),(R u1 Z17 1)⟩,Z939,Z1698,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z313 71),Z4003,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),Z1847,(R u50 Z2760 50)⟩,⟨⟨Z516,Z4103,Z516,Z516⟩,Z1334,(R u48 Z2028 48),Z3052⟩,⟨(R u7 Z701 7),(R u32 Z1483 32),Z2278,Z3489⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3941,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,Z1746,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),Z4026,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1895,Z2807⟩,⟨⟨Z560,Z4127,Z560,Z560⟩,Z1378,Z2117,Z3211⟩,⟨(R u1 Z798 1),(R (R Z1529 u96 96) u126 126),(R (R Z2328 u105 105) u125 125),Z3613⟩⟩,⟨⟨⟨Z163,Z3959,Z163,Z163⟩,Z1004,Z1780,Z2680⟩,⟨⟨Z434,Z4047,Z434,Z434⟩,(R u32 Z1181 32),(R u70 Z1941 70),Z2829⟩,⟨⟨Z625,Z4162,Z625,Z625⟩,Z1395,(R Z2165 u105 105),Z3319⟩,⟨(R u50 Z858 50),Z1552,Z2362,Z3701⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3981,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1055 u69 69),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2901⟩,⟨(R u70 Z664 70),(R Z1449 u157 157),(R Z2221 u123 123),Z3385⟩,⟨Z905,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2394,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,(R u50 Z1705 50),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4007,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1100 70),Z1851,(R u50 Z2765 50)⟩,⟨⟨(R Z526 u79 79),Z4109,(R Z526 u79 79),(R Z526 u79 79)⟩,(R (R Z1347 u59 59) u155 155),(R Z2059 u112 112),(R u122 Z3092 122)⟩,⟨Z739,(R u62 Z1488 62),(R (R Z2299 u61 61) u173 173),Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3945,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z990,Z1752,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z386 1),Z4031,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2812⟩,⟨⟨Z576,Z4134,Z576,Z576⟩,(R u32 Z1382 32),Z2135,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z811 1),Z1534,(R u62 Z2335 62),Z3641⟩⟩,⟨⟨⟨Z189,Z3967,Z189,Z189⟩,(R Z1028 u5 5),Z1789,Z2690⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,Z1196,(R u70 Z1949 70),Z2859⟩,⟨(R u6 Z635 6),Z1409,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨Z872,Z1573,(R (R Z2381 u112 112) u126 126),Z3821⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3985,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1830,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,Z1275,(R u71 Z1988 71),(R Z2907 u119 119)⟩,⟨(R u70 Z673 70),(R (R Z1453 u61 61) u157 157),Z2253,Z3412⟩,⟨Z916,Z1640,Z2399,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1720,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4013,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1110,(R Z1876 u5 5),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2072 57),Z3096⟩,⟨(R u32 Z751 32),(R u32 Z1493 32),Z2304,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3949,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z994,Z1763,Z2630⟩,⟨⟨(R u65 Z405 65),Z4036,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u6 Z1920 6),Z2817⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,(R u32 Z1387 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u65 Z830 65),(R u32 Z1539 32),(R u48 Z2340 48),Z3647⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3971,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1037,Z1797,(R Z2694 u114 114)⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,(R Z1214 u96 96),Z1958,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u6 Z644 6),Z1421,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3372⟩,⟨(R Z894 u114 114),(R (R Z1584 u79 79) u96 96),(R u48 Z2385 48),Z3854⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3991,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1071 6),Z1835,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z490,Z4080,Z490,Z490⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1999 71),(R u57 Z2926 57)⟩,⟨(R u70 Z679 70),Z1468,Z2264,Z3422⟩,⟨Z925,(R u1 Z1655 1),Z2422,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3937,Z35,Z35⟩,(R (R Z974 u52 52) u148 148),(R Z1742 u114 114),(R u50 Z2548 50)⟩,⟨⟨(R u1 Z370 1),Z4017,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1886,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4120,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2080 57),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R Z789 u79 79) u96 96) u112 112),(R u62 Z1499 62),(R (R Z2323 u105 105) u125 125),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,Z1774,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z425,Z4042,Z425,Z425⟩,Z1170,(R u6 Z1925 6),Z2821⟩,⟨⟨(R Z604 u5 5),Z4157,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1391,(R u122 Z2159 122),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨(R u50 Z849 50),(R u32 Z1544 32),(R u62 (R u48 Z2345 48) 62),Z3670⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3977,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1045,Z1806,Z2700⟩,⟨⟨Z463,Z4063,Z463,Z463⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2896⟩,⟨(R u6 Z651 6),(R Z1427 u96 96),Z2214,Z3378⟩,⟨Z898,(R u32 Z1595 32),(R u48 Z2389 48),Z3897⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3995,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),Z1841,(R u50 Z2754 50)⟩,⟨⟨Z500,Z4086,Z500,Z500⟩,(R u122 Z1308 122),(R u48 Z2016 48),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u7 Z694 7),(R (R Z1479 u89 89) u125 125),(R Z2272 u112 112),Z3441⟩,⟨Z931,(R u65 Z1679 65),(R (R Z2433 u79 79) u112 112),Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
