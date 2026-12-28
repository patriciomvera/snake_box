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
private def s2466443 : Store4 := (node (node (node (node (node (lf 548869) (lf 252230719546621972) (lf 6376087631) (lf 15435874321)) (node (lf 29139004497941) (lf 4094074925) (lf 129758144315562) (lf 126458065109076)) (node (lf 4093878293) (lf 127007083520195) (lf 8523726942) (lf 4093878293)) (node (lf 216195324652584968) (lf 5839151123) (lf 3178833) (lf 216195324652584968))) (node (node (lf 1220741) (lf 101167352037526) (lf 6308986960) (lf 98967321215016)) (node (lf 47832447000599) (lf 8523341879) (lf 69826572574827) (lf 128658296356966)) (node (lf 1564823) (lf 1663051) (lf 3178761) (lf 1564823)) (node (lf 129205167038635) (lf 423386199232135190) (lf 11274616837) (lf 129205167038635))) (node (node (lf 368669) (lf 8120639513) (lf 6577225764) (lf 119858847760436)) (node (lf 252219172996694036) (lf 34088618950688) (lf 62129789829168) (lf 252219172996694036)) (node (lf 11476983971) (lf 6241755205) (lf 3178773) (lf 11476983971)) (node (lf 15906250925) (lf 1117012018962530456) (lf 15436128358) (lf 15906250925))) (node (node (lf 1543675923) (lf 279256166205636650) (lf 136904835915945) (lf 116560715481146)) (node (lf 1270064576834273307) (lf 5704884293) (lf 1745077) (lf 1270064576834273307)) (node (lf 30239724216359) (lf 7449731143) (lf 3260715) (lf 30239724216359)) (node (lf 11879678120) (lf 6241869909) (lf 14227767303) (lf 11879678120)))) (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 8523604047) (lf 17046683665)) (node (lf 83417800140907063963435012) (lf 499741) (lf 7584194667) (lf 139652204838996)) (node (lf 12684861595) (lf 126457260597442) (lf 17181958366) (lf 12684861595)) (node (lf 97318121824421) (lf 51132995625029) (lf 3162479) (lf 97318121824421))) (node (node (lf 188423) (lf 3825655861) (lf 6174670880) (lf 117659019165736)) (node (lf 10256777044238822162438) (lf 69823216672815) (lf 69826572574799) (lf 131957099724906)) (node (lf 1318945) (lf 129206375243971) (lf 3178765) (lf 1318945)) (node (lf 3288703019) (lf 122060287959238) (lf 12214255621) (lf 3288703019))) (node (node (lf 1679493) (lf 136901614297269) (lf 60480052543526) (lf 136351522422836)) (node (lf 119307817394325) (lf 3615931174303144902723) (lf 141303419314385) (lf 119307817394325)) (node (lf 2751766563) (lf 13758980293) (lf 3162391) (lf 2751766563)) (node (lf 4228259887) (lf 51133398278219) (lf 16107217008) (lf 4228259887))) (node (node (lf 1812127763) (lf 104466222637226) (lf 136904835670185) (lf 128655343566906)) (node (lf 120409073885339) (lf 1630279) (lf 17249018041) (lf 120409073885339)) (node (lf 56628540203047) (lf 5436465225) (lf 3309873) (lf 56628540203047)) (node (lf 3557187619) (lf 6241820749) (lf 15704342535) (lf 3557187619)))) (node (node (node (lf 1597603) (lf 252231819058266134) (lf 69825364418639) (lf 102264782405656)) (node (lf 99516071190675) (lf 103916399665309) (lf 7584194637) (lf 131955757547606)) (node (lf 14832607389) (lf 43985364631620) (lf 17249059064) (lf 14832607389)) (node (lf 6789194545579406164104) (lf 50583239802900) (lf 3252619) (lf 6789194545579406164104))) (node (node (lf 79790579942186610048679940) (lf 66524279136297) (lf 811043) (lf 131952670539816)) (node (lf 14429659287) (lf 17114325175) (lf 69826438324271) (lf 139654083887216)) (node (lf 10805805208) (lf 128656552321218) (lf 3293453) (lf 10805805208)) (node (lf 4094042157) (lf 119311441764553) (lf 13422862408) (lf 4094042157))) (node (node (lf 112161730035844) (lf 101716973658265) (lf 15571148966) (lf 117659958689846)) (node (lf 7969822190145161576596) (lf 1613893) (lf 1153054011597390000) (lf 7969822190145161576596)) (node (lf 3557105701) (lf 14832738501) (lf 3162395) (lf 3557105701)) (node (lf 4228243495) (lf 423388398255423514) (lf 17046741118) (lf 4228243495))) (node (node (lf 5570256915) (lf 1548349) (lf 61030211084363) (lf 116561655005256)) (node (lf 120409073868947) (lf 56630151028807) (lf 7315628093) (lf 120409073868947)) (node (lf 127005875298467) (lf 132505178579145) (lf 3342661) (lf 127005875298467)) (node (lf 3691405331) (lf 761885) (lf 11274616849) (lf 3691405331)))) (node (node (node (lf 172037) (lf 101717107859607) (lf 17114587351) (lf 128653061865496)) (node (lf 99516339658901) (lf 1564735) (lf 132507057873101) (lf 128657491050586)) (node (lf 1826977) (lf 7969930299079227113608) (lf 3195139) (lf 1826977)) (node (lf 1400875) (lf 990910679573102740) (lf 139269) (lf 1400875))) (node (node (lf 109962438189188) (lf 66524279119913) (lf 7315677221) (lf 102266661453876)) (node (lf 118209782145171) (lf 4094107681) (lf 110620845065368920025317422) (lf 118209782145171)) (node (lf 3422855203) (lf 7315497035) (lf 3244303) (lf 3422855203)) (node (lf 7315365933) (lf 136903762043033) (lf 14362386518) (lf 7315365933))) (node (node (lf 139273) (lf 1531963) (lf 136905372803303) (lf 131953610063926)) (node (lf 1269787) (lf 5704818755) (lf 679987) (lf 1269787)) (node (lf 774711505958748292) (lf 5302214727) (lf 3227941) (lf 774711505958748292)) (node (lf 3288719401) (lf 122060489179290) (lf 12080021511) (lf 3288719401))) (node (node (lf 29138736029715) (lf 33539064504349) (lf 486447590205374506) (lf 131954818023496)) (node (lf 4093878299) (lf 56630687948871) (lf 7248511036) (lf 4093878299)) (node (lf 26940786663461) (lf 5704933443) (lf 3342663) (lf 26940786663461)) (node (lf 33538661834789) (lf 121510733455517) (lf 13422362641) (lf 33538661834789))))) (node (node (node (node (lf 286739) (lf 270245118056103956) (lf 8523604059) (lf 15704342545)) (node (lf 46731190542357) (lf 4094074909) (lf 15772237994) (lf 128657088397396)) (node (lf 6241361941) (lf 127008023060679) (lf 8523726910) (lf 6241361941)) (node (lf 252224121671548936) (lf 6107586627) (lf 3211601) (lf 252224121671548936))) (node (node (lf 1351813) (lf 855785096552431766) (lf 6308986912) (lf 100066832859176)) (node (lf 47832446984211) (lf 8523341871) (lf 69826572574823) (lf 131956831289446)) (node (lf 1826967) (lf 12175256455500821782594) (lf 3211529) (lf 1826967)) (node (lf 129205167022243) (lf 51682885648406) (lf 11275378728) (lf 129205167022243))) (node (node (lf 9887797121271134814212) (lf 66524279021593) (lf 7248314404) (lf 126455917625396)) (node (lf 252219172996694024) (lf 32989107322912) (lf 62129789599792) (lf 252219172996694024)) (node (lf 93469629776035) (lf 7315497029) (lf 3195157) (lf 93469629776035)) (node (lf 15906349229) (lf 1117012018828214424) (lf 15704342533) (lf 15906349229))) (node (node (lf 1812111379) (lf 279256166205636634) (lf 128108608430249) (lf 117660227125306)) (node (lf 10537361555) (lf 97926090784102505085681668) (lf 16644735156) (lf 10537361555)) (node (lf 56628003282983) (lf 7449862223) (lf 3309867) (lf 56628003282983)) (node (lf 16107577516) (lf 51133398294557) (lf 14362001415) (lf 16107577516)))) (node (node (node (lf 1204357) (lf 34638307680279) (lf 52232909938767) (lf 92369177608216)) (node (lf 83418980732527781374738436) (lf 4094074925) (lf 893035) (lf 119861129461846)) (node (lf 10805813397) (lf 1646665) (lf 17181958334) (lf 10805813397)) (node (lf 101716705222823) (lf 51132995624981) (lf 3285391) (lf 101716705222823))) (node (node (lf 319495) (lf 66524279136309) (lf 843875) (lf 119858042454056)) (node (lf 10268893331) (lf 12819325111) (lf 69826572574767) (lf 136355146301546)) (node (lf 2214830105) (lf 129207314784459) (lf 3195149) (lf 2214830105)) (node (lf 4094009387) (lf 122060287959190) (lf 12214902838) (lf 4094009387))) (node (node (lf 1417373) (lf 101717107875993) (lf 56631426072614) (lf 139650057355316)) (node (lf 119309428007061) (lf 13624713411) (lf 1153054011597586640) (lf 119309428007061)) (node (lf 3557072931) (lf 14832738507) (lf 3211543) (lf 3557072931)) (node (lf 7449485359) (lf 423388948615282762) (lf 16643981317) (lf 7449485359))) (node (node (lf 3422740499) (lf 104466222637210) (lf 1117024664621465800) (lf 131953878499386)) (node (lf 12550627475) (lf 47833655337027) (lf 16712016089) (lf 12550627475)) (node (lf 88859811084653856798556166) (lf 5436448841) (lf 3350935) (lf 88859811084653856798556166)) (node (lf 3557187603) (lf 761941) (lf 16643981319) (lf 3557187603)))) (node (node (node (lf 106663500726404) (lf 279253966913847318) (lf 140202699612375) (lf 116558433779736)) (node (lf 117108257235091) (lf 851282596235411612) (lf 7584194605) (lf 136353804124246)) (node (lf 1319067) (lf 40136872591368) (lf 17249009904) (lf 1319067)) (node (lf 8560081976655523119240) (lf 46734747664404) (lf 3187075) (lf 8560081976655523119240))) (node (node (lf 79791760533807327459983364) (lf 3825639465) (lf 7181492323) (lf 136350717116456)) (node (lf 118209782161559) (lf 139650796044470) (lf 69826438291535) (lf 139654620758136)) (node (lf 1335331) (lf 1679437) (lf 3326221) (lf 1335331)) (node (lf 7315267629) (lf 119311441764505) (lf 14227767301) (lf 7315267629))) (node (node (lf 385041) (lf 1116994424628740264) (lf 127558852591782) (lf 119858981978166)) (node (lf 7969822186296669536392) (lf 4899512387) (lf 1153054011328954544) (lf 7969822186296669536392)) (node (lf 3557138469) (lf 5436465223) (lf 3195163) (lf 3557138469)) (node (lf 7449468967) (lf 122060556427466) (lf 139271) (lf 7449468967))) (node (node (lf 3025491222364862709779) (lf 4094124085) (lf 495455339820105802) (lf 119860189937736)) (node (lf 1286173) (lf 56630687899719) (lf 884828) (lf 1286173)) (node (lf 100066833784994) (lf 14027423944) (lf 3162439) (lf 100066833784994)) (node (lf 3959840803) (lf 6241820749) (lf 12080021521) (lf 3959840803)))) (node (node (node (lf 303109) (lf 105015642742935) (lf 6376104017) (lf 131951596797976)) (node (lf 1237015) (lf 4228341815) (lf 132507057873069) (lf 131956025983066)) (node (lf 1269911) (lf 8560226109437932765320) (lf 3219847) (lf 1269911)) (node (lf 10994520702001000833058) (lf 1761367) (lf 1089553) (lf 10994520702001000833058))) (node (node (lf 237585) (lf 66524279119897) (lf 7315431461) (lf 109963242962996)) (node (lf 14429905047) (lf 4094042145) (lf 1974385) (lf 14429905047)) (node (lf 2886000675) (lf 5436448837) (lf 3260687) (lf 2886000675)) (node (lf 11879686315) (lf 119311307448473) (lf 14630469637) (lf 11879686315))) (node (node (lf 270353) (lf 34638710399027) (lf 132506789404873) (lf 136351656640566)) (node (lf 50031738724379) (lf 46734412161093) (lf 6577340466) (lf 50031738724379)) (node (lf 1368103) (lf 6375989323) (lf 3211559) (lf 1368103)) (node (lf 7583703081) (lf 1810525) (lf 12214255623) (lf 7583703081))) (node (node (lf 46730922074131) (lf 4094124085) (lf 130307900137643) (lf 139651399532616)) (node (lf 2214830101) (lf 98530627489893313900199942) (lf 7248511036) (lf 2214830101)) (node (lf 26940786663433) (lf 5704933395) (lf 3162443) (lf 26940786663433)) (node (lf 33538661834773) (lf 121510263619740) (lf 14227767313) (lf 33538661834773))))) (node (node (node (node (lf 548883) (lf 270246767524872212) (lf 6376054863) (lf 16107044881)) (node (lf 46732801155093) (lf 499765) (lf 1941613) (lf 131955623329876)) (node (lf 6241624093) (lf 127008023044291) (lf 8523595838) (lf 6241624093)) (node (lf 252227970163589128) (lf 6107586579) (lf 3342673) (lf 252227970163589128))) (node (node (lf 1613957) (lf 104465886920854) (lf 51683221176352) (lf 102265856147496)) (node (lf 10256632912558071889926) (lf 69823216705591) (lf 62129856897103) (lf 136354877866086)) (node (lf 1827007) (lf 12175328513094859710530) (lf 3227913) (lf 1827007)) (node (lf 102266125508770) (lf 47834259308566) (lf 12080021509) (lf 102266125508770))) (node (node (lf 1286277) (lf 101717107974313) (lf 1892455) (lf 128654940913716)) (node (lf 252219172996677640) (lf 4765294659) (lf 62129655382064) (lf 252219172996677640)) (node (lf 1351717) (lf 7315628109) (lf 3227925) (lf 1351717)) (node (lf 3288719403) (lf 1794139) (lf 15704563818) (lf 3288719403))) (node (node (lf 3422724115) (lf 279256166205571098) (lf 136905372803241) (lf 119859250413626)) (node (lf 12550643867) (lf 117111478853827) (lf 2039929) (lf 12550643867)) (node (lf 56628540153895) (lf 4058707078566841499718) (lf 3178801) (lf 56628540153895)) (node (lf 3691421747) (lf 6241869901) (lf 14630469639) (lf 3691421747)))) (node (node (node (lf 1335429) (lf 279253966913945638) (lf 69825364451415) (lf 98966247473176)) (node (lf 83418980840616371454885892) (lf 4094074909) (lf 7315742765) (lf 126458199326806)) (node (lf 12684861589) (lf 44535120453701) (lf 17114579134) (lf 12684861589)) (node (lf 97318121824393) (lf 46734814781461) (lf 3309935) (lf 97318121824393))) (node (node (lf 581639) (lf 3825655833) (lf 876643) (lf 126455112319016)) (node (lf 118207768879251) (lf 140200551866551) (lf 69826438324327) (lf 139653681234026)) (node (lf 270365) (lf 129207314768067) (lf 3244301) (lf 270365)) (node (lf 7315234859) (lf 118761685827734) (lf 12482723845) (lf 7315234859))) (node (node (lf 1679517) (lf 136901614297257) (lf 128108608413863) (lf 102266795671606)) (node (lf 6789122479188201341064) (lf 13624729795) (lf 1153054011597586608) (lf 6789122479188201341064)) (node (lf 29140078370853) (lf 15906480331) (lf 3227927) (lf 29140078370853)) (node (lf 4228243499) (lf 423388948615282714) (lf 16644087928) (lf 4228243499))) (node (node (lf 5570224147) (lf 103366643761306) (lf 1117024664621465768) (lf 136351925076026)) (node (lf 14698111123) (lf 56629748359235) (lf 16712016057) (lf 14698111123)) (node (lf 127004935774371) (lf 7583965257) (lf 3178821) (lf 127004935774371)) (node (lf 3959873587) (lf 6241820701) (lf 17046683655) (lf 3959873587)))) (node (node (node (lf 1089541) (lf 105015777091751) (lf 14967070935) (lf 119856968712216)) (node (lf 99516339626131) (lf 103916332482716) (lf 893005) (lf 139652339056726)) (node (lf 1319063) (lf 43985364631560) (lf 3162371) (lf 1319063)) (node (lf 8560118005452542083208) (lf 50583239688212) (lf 3219847) (lf 8560118005452542083208))) (node (node (lf 79791760605864921497911300) (lf 3825639449) (lf 6913024035) (lf 139649252048936)) (node (lf 12282159251) (lf 4228358177) (lf 69826438291503) (lf 12282159251)) (node (lf 2617548835) (lf 5167996997) (lf 3162383) (lf 2617548835)) (node (lf 4094009381) (lf 136903762043081) (lf 14228168788) (lf 4094009381))) (node (node (lf 647185) (lf 1116994424628641944) (lf 127558852591782) (lf 126456051843126)) (node (lf 7969822190145161576584) (lf 46734412128323) (lf 811091) (lf 7969822190145161576584)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 3277083) (lf 88253503491431971867082756)) (node (lf 7449600047) (lf 122060556427418) (lf 10200743943) (lf 7449600047))) (node (node (lf 84672462880915) (lf 4094124077) (lf 495455339820105770) (lf 126457259802696)) (node (lf 2214830107) (lf 47834057990211) (lf 884796) (lf 2214830107)) (node (lf 126455112851618) (lf 5839167571) (lf 3227975) (lf 126455112851618)) (node (lf 3959840787) (lf 6241820701) (lf 12214255633) (lf 3959840787)))) (node (node (node (lf 565253) (lf 104465954168998) (lf 6376103969) (lf 136349643374616)) (node (lf 30238247673875) (lf 8523341883) (lf 130307833036972) (lf 136354072559706)) (node (lf 1564827) (lf 8560262138234951729288) (lf 3227907) (lf 1564827)) (node (lf 10994736874783114616866) (lf 52232641372183) (lf 10200743941) (lf 10994736874783114616866))) (node (node (lf 368657) (lf 3825541145) (lf 7248560196) (lf 116560312827956)) (node (lf 1253401) (lf 34088887451696) (lf 62129856946257) (lf 1253401)) (node (lf 3422871587) (lf 6241787981) (lf 3293455) (lf 3422871587)) (node (lf 12684992683) (lf 136903762026649) (lf 14630821978) (lf 12684992683))) (node (node (lf 401425) (lf 33539064487963) (lf 132506789404841) (lf 139650191573046)) (node (lf 1270046982634954770) (lf 5167980613) (lf 2040021) (lf 1270046982634954770)) (node (lf 30239321546787) (lf 7449731147) (lf 3227943) (lf 30239321546787)) (node (lf 91882494582086001678942224) (lf 6241869909) (lf 12482723847) (lf 91882494582086001678942224))) (node (node (lf 46731190509587) (lf 4094124077) (lf 15839617226) (lf 117661971955796)) (node (lf 4093911069) (lf 98531217785703672605851654) (lf 2089087) (lf 4093911069)) (node (lf 26940786647049) (lf 6107619411) (lf 3195211) (lf 26940786647049)) (node (lf 270246767524986916) (lf 1826911) (lf 14362001425) (lf 270246767524986916))))) (node (node (node (node (lf 548899) (lf 846777897163456660) (lf 8523604055) (lf 16643981329)) (node (lf 46732801187861) (lf 499757) (lf 7584194667) (lf 136353669906516)) (node (lf 3394471143134332141588) (lf 117661167575234) (lf 69826371108926) (lf 3394471143134332141588)) (node (lf 252227970163572744) (lf 1744981) (lf 3318163) (lf 252227970163572744))) (node (node (lf 73735) (lf 1515577) (lf 6308888608) (lf 116559507521576)) (node (lf 10256777027746147745798) (lf 69823216705583) (lf 62129856897071) (lf 139653412798566)) (node (lf 999903581619568790) (lf 12175328519692063703115) (lf 3260681) (lf 999903581619568790)) (node (lf 128654404575394) (lf 51682885550102) (lf 12080685108) (lf 128654404575394))) (node (node (lf 1417349) (lf 101717107974297) (lf 60480052543558) (lf 131953475846196)) (node (lf 119307817394327) (lf 5033730115) (lf 141303419347177) (lf 119307817394327)) (node (lf 29139809902627) (lf 14027432139) (lf 3277077) (lf 29139809902627)) (node (lf 3288719399) (lf 52233044189259) (lf 16107044869) (lf 3288719399))) (node (node (lf 5570207763) (lf 270248416591036442) (lf 132506789159081) (lf 126456320278586)) (node (lf 14698127515) (lf 954875284611965060) (lf 17249018073) (lf 14698127515)) (node (lf 56628540137507) (lf 1712209) (lf 3211569) (lf 56628540137507)) (node (lf 3959857203) (lf 6241869853) (lf 15435874311) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 279253966913945622) (lf 69825364451407) (lf 100065759117336)) (node (lf 86321931657363) (lf 103916399665325) (lf 925805) (lf 128657222615126)) (node (lf 14832345237) (lf 44535120453641) (lf 141304358969585) (lf 14832345237)) (node (lf 128105521160359) (lf 50583239802948) (lf 3342703) (lf 128105521160359))) (node (node (lf 40134926082057) (lf 8120639543) (lf 811075) (lf 128654135607336)) (node (lf 12282175639) (lf 17114325179) (lf 69826438324303) (lf 136355548954736)) (node (lf 270361) (lf 119860459299010) (lf 3260685) (lf 270361)) (node (lf 3288703013) (lf 122060220711062) (lf 12483338298) (lf 3288703013))) (node (node (lf 1679533) (lf 136901614297241) (lf 15571148998) (lf 116560447045686)) (node (lf 7969714099905612644488) (lf 111063963566275) (lf 1085497268139327664) (lf 7969714099905612644488)) (node (lf 3020234789) (lf 15906513101) (lf 3277079) (lf 3020234789)) (node (lf 7449468971) (lf 414381199000682522) (lf 17046683653) (lf 7449468971))) (node (node (lf 3422773267) (lf 104466155389082) (lf 1925227) (lf 139650460008506)) (node (lf 14698373275) (lf 47834058006599) (lf 16711884985) (lf 14698373275)) (node (lf 127005875314855) (lf 101553901283135817486237712) (lf 3227973) (lf 127005875314855)) (node (lf 3691405347) (lf 761933) (lf 10200743953) (lf 3691405347)))) (node (node (node (lf 73733) (lf 105015777091735) (lf 17114587355) (lf 126454038577176)) (node (lf 117108525670547) (lf 103915929829532) (lf 892973) (lf 126458467762266)) (node (lf 1564833) (lf 43985364615176) (lf 3187075) (lf 1564833)) (node (lf 8560118009301034107016) (lf 14832836821) (lf 1089543) (lf 8560118009301034107016))) (node (node (lf 110512261243017) (lf 8120639541) (lf 7315677253) (lf 100067638165556)) (node (lf 14429642899) (lf 4228325409) (lf 110621361578709332567834670) (lf 14429642899)) (node (lf 2885984291) (lf 6241755211) (lf 3211535) (lf 2885984291)) (node (lf 7315234853) (lf 119311441666201) (lf 14362001413) (lf 7315234853))) (node (node (lf 1216014783430656006) (lf 1116994424494424216) (lf 15503769766) (lf 128655075131446)) (node (lf 7969822190145161560200) (lf 5167947843) (lf 811059) (lf 7969822190145161560200)) (node (lf 99517145063587) (lf 7449747535) (lf 3195173) (lf 99517145063587)) (node (lf 1450033) (lf 120960977551514) (lf 11274616839) (lf 1450033))) (node (node (lf 1220629) (lf 499771) (lf 495455339819909162) (lf 128656283091016)) (node (lf 1946378261) (lf 56630687883331) (lf 753724) (lf 1946378261)) (node (lf 1384489) (lf 6107603027) (lf 3260743) (lf 1384489)) (node (lf 1482805) (lf 121510733455565) (lf 12482723857) (lf 1482805)))) (node (node (node (lf 1122437) (lf 104465954168982) (lf 6241787937) (lf 139648178307096)) (node (lf 47830433718291) (lf 4228309039) (lf 62129856929895) (lf 139652607492186)) (node (lf 1826971) (lf 8560262142083443753096) (lf 3350935) (lf 1826971)) (node (lf 10994736881380318609451) (lf 51682885648454) (lf 10201636888) (lf 10994736881380318609451))) (node (node (lf 630801) (lf 8120639529) (lf 7248560164) (lf 117659824472116)) (node (lf 18143619768329) (lf 34088887451680) (lf 62129789829200) (lf 18143619768329)) (node (lf 3615787041520735256611) (lf 7315529805) (lf 3326223) (lf 3615787041520735256611)) (node (lf 12685025453) (lf 1117012018962530504) (lf 15435874309) (lf 12685025453))) (node (node (lf 663569) (lf 2287666513556575436826) (lf 136904835915977) (lf 109963645616186)) (node (lf 1270064574820999186) (lf 5704851525) (lf 2039989) (lf 1270064574820999186)) (node (lf 56627600613411) (lf 6375989319) (lf 3162411) (lf 56627600613411)) (node (lf 132503030833321) (lf 761947) (lf 13422362631) (lf 132503030833321))) (node (node (lf 46732801122323) (lf 4094124061) (lf 15839617194) (lf 119860995244116)) (node (lf 6241394717) (lf 118210990497987) (lf 69826438225983) (lf 6241394717)) (node (lf 252227970163589156) (lf 5839151171) (lf 3342667) (lf 252227970163589156)) (node (lf 270246767524986900) (lf 6376087639) (lf 14630469649) (lf 270246767524986900))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad611782370c6d 0x15a35bc23f0c45 0x165429b46b98a6e 0x1aee00480570a32) (w 0xea235ec16702d2 0xa1427a46bf8606 0x14a2361c48f0d83 0x2402185150b26)) (q (w 0x145628a80088d8b 0x14aa363c51700fe 0x1b26021852b8a36 0xd3402845378a6e) (w 0x70e23f84830386 0xf521a6c0a1041d 0x1064286448381e2 0x1422366c2af0d97))) (q (q (w 0x122c36046cf8a1e 0x146421780088da3 0x10ac21f451b8a36 0x1b5616f84408da7) (w 0x1b5e0f3827b03f9 0x15862aa858b0ac1 0xe7a36cc3b10759 0x102e1be840b05f2)) (q (w 0x111a2bac5910ae9 0x1b6e17c839f06c6 0x157236cc3030db1 0x10ac220455d8b22) (w 0x1b7e00e801b0dbb 0x13da178c2f1088d 0x104c1d746e187be 0x1b9612282208dc7)))) (q (q (q (w 0x1412373c415075d 0xc141d746e98806 0x1bb61f583948dd7 0xe4a377c27709ed) (w 0x1bc600e801906ea 0x1bce1cf83610a01 0x154a37ac48f0da5 0xd8c28145538b2a)) (q (w 0x164c2a846f78a0a 0xd5e1ab85008aa3 0x111a37cc409084e 0x137c2d246fb85d2) (w 0x87a37fc2350dfb 0x312380c3ab024a 0x1b92381c019002e 0x904381470582de))) (q (q (w 0x1c1e181844e8e07 0x1412381c12f0e05 0xab41354709880e 0x1c360b784508e17) (w 0x1c3e21584a30891 0x111a388c42b0895 0x1b7c2df47138856 0x1c5625985008dbf)) (q (w 0x31238bc0f104dd 0x123c2794719825e 0x6400b87188e37 0x107e20f83168e3b) (w 0xf3237fc6ff0e39 0x98a38ec37d07fe 0x147c29f471f84f6 0x64376451f80ae))))) (q (q (q (q (w 0xd541ab453f803a 0x1bfc38185ca86af 0x1bfe0b786de8ddb 0x1c0e13b848f09e9) (w 0x141237fc6ff0dc9 0xa1437047218542 0x6c00c82048e47 0x137c392c5a5050a)) (q (w 0x101c39047278b96 0x1bf637e85ca8e53 0x167404d83b90e01 0x1bc42d943b98dda) (w 0xee42db84dd0e03 0x1bf411382290b52 0x8821dcc7270b96 0x1bc42db46fd82b6))) (q (q (w 0x1cae15085028e4f 0x14fe270853f0b65 0x170a396c1cb0581 0xffc211472f8916) (w 0x14fe29f87248e63 0x1682392c2370b49 0x1bfc2d44733847e 0xee429f809b045e)) (q (w 0x1ccc1dc853f0e4a 0x8821dcc3b90a7e 0x116c228453f82de 0xeb618183ac8b53) (w 0x1b5237fc117043d 0xc14227472589aa 0x15ee2c9857a8e67 0x12e429e85870b19)))) (q (q (q (w 0xb7c21e473580ae 0x1ce604281fe8e6f 0x13ca39dc28509ed 0xbcc1cf473d8916) (w 0x145628b85148e7f 0x122c28bc3eb09e5 0x1d0e04283908e83 0xe3a294c5290085)) (q (w 0x3023a2c37707ba 0x1b5a060c085025e 0x4bc0614747846e 0x1d2e13982be8e93) (w 0x1d360da81af0585 0x15a3a7c1af0579 0x1d4609685378a6e 0x156c28cc5950a31))) (q (q (w 0xa84109455b8012 0x1d5624584f48ea7 0x1d5e1bc837b0d89 0x145227cc3eb09f1) (w 0xb7421e475986fe 0x1d6e256844885bb 0x111a3aec4070a01 0x4bc15f475f895a)) (q (w 0x1ba23b1c29d0ec3 0x5c42294765853a 0x1d9e1ba84da88a7 0x14023b4c3750721) (w 0xffc210476b8942 0x1dbe1ba838e8edb 0xe3a3b8c3eb071d 0x76c260477385be)))))) (q (q (q (q (q (w 0x1dde05083a28eeb 0x108a3bcc3750745 0x544102477b825e 0x1dfe13884f68efb) (w 0x1e0621581670891 0x7f23c1c0b301a9 0x544369478582a2 0x1e2615a84228f0f)) (q (w 0x14023c5c1e503f9 0x9ec27b478d8946 0x1e4624284f28f1f 0x14023c9c09b041d) (w 0x100c3bd4795895a 0x1e6609784288f2f 0x140a29cc53900ad 0x5b4228479b853a))) (q (q (w 0x1e4e3c983aa8f3b 0x1e7e215848f0e6d 0x83a3d0c48f097d 0x108a3d1c1e50456) (w 0xec435f47a581fa 0x1e9e1ed86ee8d7f 0x7f23d4c1db0989 0xa6428647ab83ce)) (q (w 0x16262c985888f5b 0xe7a3d7c5130a11 0x164c29a47b187fe 0x10ac21686a08a6b) (w 0x1ed609083ae8f67 0x1ede0f381e50c99 0x8323dcc3770ee5 0x10ac39b47bb8536)))) (q (q (q (w 0x1efe1a783728f7b 0xe7a3e0c2770cd1 0x1f0e202842706a6 0xfc43d2c7a509ed) (w 0x1f1e0b882248f8b 0xb8a3e4c16f0439 0x1f2e21f8443085e 0x15922b9c5930ae5)) (q (w 0x70a2b2c0570a6a 0x42613782690212 0x19fa0e1c42b0891 0x123c34247cd86fa) (w 0xba41b383188f9f 0x1f4e209850c8fa3 0x9a23eac3fd0a01 0x100c28047d78346))) (q (q (w 0x1e5620187948fb3 0x3323edc3df09e5 0x13643bb47dd806e 0x7240e3820c8fbf) (w 0x15be2c8856e8fc3 0x14ae021852b0acd 0xba428083fd075d 0x146628c80088fc7)) (q (w 0x134a3f2c3ef09e5 0x19fa1a7c4cd069e 0x135421e47e787be 0x10c2c385308fd3) (w 0x1fae08181fe8a63 0x206040828d03fd 0x1fb60ea81d30419 0xfc43f7c28d09ed))))) (q (q (q (q (w 0x14d629a80568fe3 0x1fce24c849b00a1 0x9aa3fac37d0cf9 0x62422847f7823e) (w 0x1fe602782968313 0xafa3fdc11107f6 0x5623fec12f046a 0x9417341598046)) (q (w 0x22600c808885cf 0xdba01ac0170069 0x5c018436f80be 0x5e00b80328063) (w 0xbf2019c01d05c5 0xb417d42e3805a 0x5ae015816a85f7 0x2a2052c0290149))) (q (q (w 0x6c0aa40a98052 0x23600c808c82ab 0x772045c0190115 0xa405341dd80ba) (w 0xbf601586bc814f 0x10a004c51d0011 0x14b4021451d8a5e 0x10e29980428a5b)) (q (w 0x15a297c53b00ad 0x164c2a440578a7a 0x14ee2c9855e8a67 0x155a29ec5950a85) (w 0x16542be45438b2a 0x14962c885248a93 0x15322a2c5910a89 0x16442ac454d8b22)))) (q (q (q (w 0x262c880088aaf 0x15da293c58b0a4d 0x162c28e45598b16 0x14be2c5852e8a3b) (w 0x10a02bc58700ad 0x9c01a40438ad6 0xc60138030806b 0xd200bc027002d)) (q (w 0x164018403580b2 0x5e02c80168063 0x4a01cc01f0071 0x16bc009455f8b7a) (w 0x15de2d180128ad7 0x4a2bec5c10025 0x169c00945878b3e 0x16462d880128b17))) (q (q (w 0x4a2c9c5cd0025 0x16e400945958b6a 0x1af62e480128b7b 0xb0a3ffc14f0da5) (w 0x1e12400c12f047a 0x1b5a3c2c1e70466 0xf7c2af46d782a2 0x20160dd847e9007)) (q (w 0x201e30a80a10ca5 0x1aa2404c2a50a09 0x10f2354c48f0916 0x1c84326480b885a) (w 0x203e13b8754901b 0x11ca408c80b0d59 0x122c356449f893e 0x1412408c8111027))))))) (q (q (q (q (q (q (w 0x20364068815853a 0x113a3adc4330eb5 0x1fcc23f481788b6 0x122c32b48198346) (w 0x4260d181089037 0xa6c40ec2770579 0x20860f6820c903f 0x208e34a83ff0d3d)) (q (w 0x208c20184070d15 0x1e1613987849047 0x188e310822b0c45 0x188c11882390c6d) (w 0x8fc11b86208c47 0x19041ff863e904b 0x20a621584da904f 0xe3a415c42b0d01))) (q (q (w 0x14e2416c3e905c2 0x3d406e482f8a9a 0x16c21340f580d2 0xa6c32e483180be) (w 0xf4603483d09067 0x14b241ac3450a51 0xa7438448378a8a 0x20ee1ee83909073)) (q (w 0x87a41ec14d03f9 0xdac210483f8166 0x58c0af86ba86d7 0x210e05983aa9083) (w 0xbc3a448458766 0x18042f38536908f 0xe161c280089093 0x212e1bb83dd0ee5)))) (q (q (q (w 0x21361bc837b0a29 0xe3626a838d0881 0xfa61f683e90d91 0x110a427c7650c81) (w 0x5443d5485182a2 0x215604381fe90a7 0x67242bc3ed0f49 0x10822b0c0df0ac2)) (q (w 0x20bc053485986ae 0xe3a417c20f0fda 0xe4216ac37905aa 0x2442dc37b00fe) (w 0x1ae429483e905aa 0x14da42ec5350a72 0x74c0bf41cf839e 0x1c941c7485f8396))) (q (q (w 0x3641ea472585be 0x16402e818690c3 0xeb61db83ac90c7 0xdd434a48658166) (w 0x57c00b818290cf 0x14a429685150a4a 0x692434c08700fe 0xfa416a41a58282)) (q (w 0x1ae429c80090a52 0xdec28c486b8a6a 0x10c428d486d86f2 0x14a416a85188a37) (w 0xb7c436838e90df 0x21c622d870690db 0x1ae2439c2df0625 0x2162437c53510de))))) (q (q (q (q (w 0xfac3c748598812 0x1bce20886f290eb 0xe8a429c23910a5 0x1b1243bc38100d2) (w 0xd5c2124879828e 0x21ee1b48426884b 0x21f603083810745 0xff420388450c51)) (q (w 0xe7c03680a490ff 0xfbc1b54881874e 0x220e41b808a86d7 0x98428181b7039d) (w 0x18ca0e7c1e70f56 0xfbc0e7488589ba 0x17c413d878f09ea 0x10243f885d70b42))) (q (q (w 0x21fc30541cf8a0a 0x141444286230476 0xa743c28627039e 0x101435c41cf90ea) (w 0xda417783148b43 0x221626e86b290ff 0x1b5e0e786d70c69 0x2212034c06901bd)) (q (w 0x18d434486d70472 0x1e3a0e7c875039e 0xfac3f346d787be 0x1ae424a86c88fcf) (w 0xe3a443c2a7110b 0x12540a487578eae 0x1bba444c72505be 0x9dc3b0488b87d6)))) (q (q (q (w 0x22361a383728ec3 0x1e4a447c4cb08fa 0x18dc31181ed054a 0x101c31f83b3108a) (w 0x125c27a462387fa 0x2246364827d0f27 0x222c31e86231029 0x221a311c60d0c92)) (q (w 0x10242f985d90b4a 0x1afc017863a910f 0x12d40e98643030a 0x140c44286bf8396) (w 0x13cc13e827f110e 0x17cc2ec85a509ee 0x10241fe86210486 0x1ae2442c4070c7e))) (q (q (w 0x17642d282a71122 0x90c35f48878be6 0x9940fa80de8d7f 0x9f427a81ad04c2) (w 0x1afc35c85530d92 0xfbc1f888870a06 0x1024203863f110a 0x17cc2ec85a507fa)) (q (w 0x14da132c621078a 0x99440a46bf867e 0x192c445863d0c46 0x18f2132c1cf0c92) (w 0x2216445862389ba 0x992443c4970ffd 0x982132c1cf110a 0x6b613e84f5035a)))))) (q (q (q (q (q (w 0x73c3258265109d 0x17c02d8428839f 0x213e0cc847e84cb 0x1b220a3c1470401) (w 0x9e43f54885868a 0xc8423e427983ce 0xac0a881828fd7 0xcf42114891804e)) (q (w 0x15140454893884e 0x225e1ba839e912b 0x99244cc37f073d 0x29a44dc5fb07d6) (w 0xbac44c489d80c2 0x22861bb838e913f 0x1122451c27b10a5 0x1c6a452c43502be))) (q (q (w 0x124c27a48a787d6 0x15bc296427d84fa 0xfc413f84f69153 0x188e1f586229157) (w 0x22b622384d5073d 0x1612363c6c70a51 0xa41d248af8086 0x54443148b1805a)) (q (w 0x22ce255850290c7 0x17426142a7854e 0xb3418344c380be 0x1ae428d84da916b) (w 0x22e60178872916f 0x131245dc0a7041d 0x8d404544c5891e 0x22fe1bb83cc917b)))) (q (q (q (w 0x17e2460c40f0a01 0x230e02f8059062e 0x652207c40f0e29 0xe92462c16f049a) (w 0x1c3a175c37f05d6 0xc3421e48c783a2 0x128c215848f097e 0xb1420382fa861b)) (q (w 0x147c2bc843d06be 0x231c215848f0986 0xd7c186802d0a06 0x128c22384a30a02) (w 0x7a426d430d8856 0xa2c3c944c38862 0x4441a580508af3 0x7f23c9c3d507b2))) (q (q (w 0x6f413748c789ae 0xbe435d41bd84d6 0xa1c27d46bb85ee 0xfac27b48c9892e) (w 0xb8416c86c49197 0x233e420844a919b 0x34e06b811501a5 0x145206bc2350b0d)) (q (w 0x33208ac42f0862 0x34a468c09b0252 0x10fa469c021003e 0x10dc1c748d582a2) (w 0x236627988d789b6 0x167a46dc2a10419 0x4bc2c348dd819e 0xaa43f6850291bf))))) (q (q (q (q (w 0xdb61b6842891c3 0x13d2471c27b09e9 0x104c2af48e584ee 0x102428048e78b7a) (w 0x23ae1db83aa91d3 0x23b608281010ed1 0xafc07f80fb0ed1 0xcf43b740fb91da)) (q (w 0xdd447348ef8676 0x3c006800b06ee 0x1aec21a84da91cf 0x23ce163832291e3) (w 0x125447ac3f309e5 0x23e606c826a91ef 0x13ca47dc06301b9 0x125442888fd8682))) (q (q (w 0x5c042803291ff 0x14d22b6c56d0a42 0x101443d4901895e 0x240e142873890f7) (w 0x13ec21483550d7d 0x166c2cb80150ef6 0x3bc40146bf825e 0xa7c2b5826b0d7e)) (q (w 0x1ff43a682990536 0xa14040829703fa 0x8a40fb8047008a 0x2c2d5812f03ca) (w 0xe62040c00f001a 0x15aa35fc0250042 0x48414d880384d6 0x2c04d811b041e)))) (q (q (q (w 0x794114800f001a 0xa6c3a549058b56 0xa0c42a474b8452 0x5360a6887890ab) (w 0x5aa43cc2850579 0xfac39d49078aba 0x21b2485c5b51213 0x152c0fe820d026a)) (q (w 0x16c42da885b014e 0x26c06783b70766 0x165c010801f002a 0xe6c040859f03ca) (w 0x29a436c5ab0452 0x6bc03083e90a96 0x7f40ff82bd10da 0x26c06783b30b6a))) (q (q (w 0x8400f8015041e 0x16ac0f282290b36 0x6be1cd80810b3e 0x9aa436c35f088d) (w 0xf7439d490d852e 0x140c37b882e921f 0x7942cd859710b6 0xa040ff485b8736)) (q (w 0x20bc35c807f07d2 0x2042cd8597002a 0x8a40f287ed0542 0x140c37b885b0b56) (w 0xa841cd80810452 0x1cea3f6c5d10b56 0x24461cc885b87b6 0x244e06781190755)))))))) (q (q (q (q (q (q (q (w 0xece010801f0766 0x2c400f80211225 0x200a489c0810b3e 0x2c15f874b04e2) (w 0x16ac114800f001a 0x11c022890c9007 0xabc3f6491583ee 0x2c41d985b5122a)) (q (w 0x157a3f6c0810b3e 0x16c43f680ef1096 0x2c41d985b5076e 0x2c040859f1226) (w 0x6ba3f6c00f001a 0xa6c139874b0252 0x6be2d587ed0b5e 0xafc0948905019d))) (q (q (w 0x167c1148021003e 0x9cc2d5829b0102 0x11c02282590526 0xc443f429383ee) (w 0x151c29a85270e97 0x149e3f0808b0a82 0x83c15e806102f2 0x4b43d581ff1042)) (q (w 0xa4c1dd85b1057e 0xa6c13988750b2a 0x165c007800d0016 0x167c0f282290b36) (w 0x16ac0d785b90102 0x7fc29382bc82f3 0x28c040859b0b2e 0x16ac0f28229041e)))) (q (q (q (w 0xe1c14281af0b72 0x149e09682be8527 0x44c40147ed8506 0x334401c129022e) (w 0x1fb4149817704a6 0x8400f820f0136 0x2042cf81e503ee 0x1432149c5ab0452)) (q (w 0xe041d187ed87fa 0x844175815d0a32 0x8a40f28597002a 0xa642d581af0b72) (w 0x44c48642eb8526 0xbac04d80cd0227 0x11c0228021003e 0xa4c14c80810b3e))) (q (q (w 0x3c00681790ad6 0x7dc0bb82530016 0x21ec46883a685d7 0xbac2d086b905de) (w 0x8400f817704a6 0x167c0fb859b0b2e 0xa7c0d785b90102 0x772175c5ab0526)) (q (w 0x7fc161810306da 0x7fa020c0410506 0xe1c020808b050a 0x22c0ff40418a7a) (w 0x1021b6c12d056a 0x14f41b6887b0aca 0x1061c3859b0b2e 0x104291874b0d71))))) (q (q (q (q (w 0x14e2020c59b0b2e 0xe9420282f3120e 0xe0405182110746 0xa7c17580410006) (w 0x165c1dd85b10526 0x2042cf81e50b36 0x16ac0d785b90452 0x1ce03f80728083)) (q (w 0xfa4140874d03f9 0xa4e2cd8015083a 0x1dbc16282fd05c5 0x3842ba80730526) (w 0x168420285530a72 0x8443bc83a507fe 0xdd42cd8597002a 0x7940d785b910aa))) (q (q (w 0x1fb2039c5ab0452 0xfac21040e18532 0x7c231831b06ce 0x23c42be4293804a) (w 0x3841cf82e90526 0x165c00a80730146 0x16d41ba81790b36 0x16e4007800d0016)) (q (w 0xefc18585ab03ca 0x7f2039c1af0082 0x5aa149c2810e9e 0xe7c35d82f50ab6) (w 0x165c00a885d080a 0x7f2171c3750b36 0xb8c09a82eb850a 0x83c10680a30526)))) (q (q (q (w 0x1042da885500e6 0x8a40f281af0b72 0x21e2039c5a30b56 0x794039829f0fc2) (w 0x20f2039c5ab0452 0x23443bc42e38502 0x8400f84050f86 0x38421042f586ea)) (q (w 0x1b240ae88ef041a 0x5435c885d07d2 0xb8c42a859b0b2e 0x8a40f281af0b72) (w 0x58410640e18b56 0x94c17a80e1053e 0x1042da807302ee 0x2042cf81e503ee))) (q (q (w 0x16ac0d785b90452 0x26c40180ce8083 0x8a4010801f041e 0x16ac040859f03ca) (w 0x11414b890480e7 0x33a070c1f7008e 0x1cc14c80e10226 0x114010801f0082)) (q (w 0x2042cf81f7008e 0x3c00681790ad6 0x45c08940418016 0x332039c047008a) (w 0x7c07080cf09de 0x1cc040859f0042 0x340bc856b0082 0x1060fb800b001e)))))) (q (q (q (q (q (w 0x1042e887290b55 0x20ea020c1af0b72 0x20dc044407386ee 0x3ec3b7876905c2) (w 0x166c00a80a10146 0x2372040c0410b56 0xeac1fe81190ef6 0xfac46480810b7a)) (q (w 0x3400584e10b6a 0x169c010801f001e 0x16ac107809b0082 0x33e26f85cc8103) (w 0x33a070c3e109ed 0x1042d385ab045e 0x2362040c081019f 0x20415085d111ce))) (q (q (w 0x13842da83eb0b56 0xa6428680410b4e 0x16ac04082a10ba2 0x44e16c838e8103) (w 0xa1c24a852d0012 0x5427b84f30512 0x7c426c859b0b2e 0x2062d5808103de)) (q (w 0x5862c380a10425 0x2040bcc4e10b29 0x169c007800d0016 0xfac2da40818082) (w 0x2041ed86bf035f 0x169c46581788103 0x2c007800d0082 0xfac3f6842284a7)))) (q (q (q (w 0xa842e88299056a 0x94c27085b50b56 0x16d2129c0410b4e 0x1042d384e1114e) (w 0x6be27081ae85eb 0xdb627980410b4e 0xefe214835506dd 0x2221f4c12f0ef6)) (q (w 0xdd43b488d703e2 0xfa42cf83b70b72 0x16ac04082f50b22 0x151427884e10b6a) (w 0x125436485830a5a 0xa2400a828706da 0x3400780410b4e 0x8321f4c59b0016))) (q (q (w 0x13641c6884d026a 0xfa416f8395071e 0xdb427884950a52 0x13842da8289050e) (w 0x169c2cd8597002a 0x16ac06782530082 0x10427085a687d3 0x156e1f484f689df)) (q (w 0x16d40bd82df083d 0xbd40e384ef03ba 0xafc07f86c90ace 0x94c1f482bd0366) (w 0x156c1a28015019e 0xd4c29a417b8b36 0x5f40ec83170626 0x24169844102aa))))) (q (q (q (q (w 0x83426b81f103de 0x14b4294855702f6 0x6cc2ad80ff068a 0x1042cd8597002a) (w 0x16ac1f482bf057a 0xfa427a80cf04a6 0x8c233819282f7 0xdec26d417d803e)) (q (w 0xedc2de419383e2 0x83c04e80a30b3e 0x2c04080cf03e2 0x94c2d5800f001a) (w 0x2c1db88de813b 0x206040800f001a 0x57429a883510dd 0x1ddc10983a506be))) (q (q (w 0x166c2cb80150142 0xdd412985ab019e 0x60c0ae800886a7 0x2241c9843b05b2) (w 0x542928545002e 0xd4c1ba80410b2e 0x76427785b5025a 0x27404085b90aee)) (q (w 0xaf40d9817b0b22 0x94c1f482bf06da 0x3400585ab019e 0xd14210409d801e) (w 0x14e42968405067e 0x15dc0ec812d013a 0x6cc2cd8597002a 0x2042dc82bd06da)))) (q (q (q (w 0xfa415f817b0b22 0x94c007800d0016 0x9440b0409d819e 0x119c0be819702b6) (w 0x164404085b9013a 0xaf415f81d702f6 0x169c00f802307d2 0x94c2d580cf0082)) (q (w 0x3400582f50b92 0x71c15e4041801e 0x4f409a81fc8103 0x2060e88080813b) (w 0x892067c1750449 0xab4286416182b6 0x5bc0f1819082f7 0x94e1ba83a482fb))) (q (q (w 0x81c17ac2711195 0xdb610f804086a7 0x8c11b83530b4d 0x23121a9c2270042) (w 0x10400f802308c2 0x1af43cf85b087d3 0xfa42be846508d2 0xfa6007800b001a)) (q (w 0x8d420fc0af0b3d 0x3c26f858b0082 0x89c10f800d0016 0x118602083530b9a) (w 0x65410d81170199 0x8d42d1859f07d2 0x7c01184610466 0x137c2c580410042))))))) (q (q (q (q (q (q (w 0x3c11383530b9a 0x1dba1a9c00d0016 0xef406943e987d6 0x162c06b8021003e) (w 0x3c006800b09be 0x8dc2c540d3844e 0x1654069859309c2 0x3c006800b06a6)) (q (w 0x10406386fe81a7 0xdf41ff83a2818f 0x31c05780cc81af 0x8400f88d3018f) (w 0x1e3c2d743538082 0xa5c1ea826b07b6 0x48408d80d70abe 0x162c02380450246))) (q (q (w 0x26c006800b001e 0xef405d85bc877b 0x2c007800d09c2 0xa6410f44618082) (w 0x34c0208285057e 0x13842c5812f08c2 0x2c00683530b0e 0x10342824353801e)) (q (w 0x240c26c874288c3 0x162c1a9890a88cb 0x34005800f09be 0x11961f5846488d3) (w 0x11c00f802302f9 0x4a43ee417d8082 0x9cc39c82bf0b3e 0x174415685af03ce)))) (q (q (q (w 0x6440ad821b0e1e 0x7c011829903c6 0x15f402080470042 0x2c00684bb02fa) (w 0x48c2864191801e 0x8740ad870f0ba2 0x15f4235819106da 0xd4c2da804102fa)) (q (w 0x3c006800b08d2 0x8720bec4bb01a6 0x5fc2b5815b0556 0x15dc0a881db0f0a) (w 0x34005804102fa 0x1b1a0bec0d3001e 0xd141c9885505c6 0x135426b8431085e))) (q (q (w 0xb7c36a872510a2 0x5442cd8597002a 0xb8c04288688323 0x166c2cb80150402) (w 0x6cc0c341db82a2 0x54042856d10d2 0xb840a8859b0b2e 0xa0c29641e385b2)) (q (w 0x240f182050502 0x76c0f581e90a2a 0x1e1c36e82e105b2 0x6442c8845b0afa) (w 0x3400a800b02a2 0xb8e2cd8597001e 0x21341a288550a51 0x541c9839509b2))))) (q (q (q (q (w 0xc4a1b6c59b0b2e 0x148c28a803105da 0x165c00a86c90a52 0x148401842ed8b36) (w 0xd1416a83170a2a 0x21404382ed067e 0x6dc0a5836d00fe 0xb7c215843d0daa)) (q (w 0x119c22e85b10afa 0x5f42e482e30b46 0xd4c2da8597002a 0x34c007800d0016) (w 0xd4c17a85b48063 0xc42d38207010f 0x161a018c0230042 0x2c04d80b30182))) (q (q (w 0x306020800f001a 0x1bf20bec40d0745 0x1041d287110136 0xc7406383c085ab) (w 0x1040128021003e 0xaac10f40c78736 0x31c17483a50136 0x11a41ba80310082)) (q (w 0xb52063c3530b6a 0x6540b7857d05e6 0x31c2d881910b46 0x34c020801f06ea) (w 0x162c01883530b6a 0x3c0118021040e 0x31e043800d0016 0x87a0cac2ab0081)))) (q (q (q (w 0x16d406980410182 0x31c2de819506a6 0x8c04382070b16 0x84007800d0016) (w 0x8c14a8206810f 0x8602380450042 0x168c0cb81d70579 0x7c011829910a6)) (q (w 0xc4234859301a6 0x3c010858b04e6 0x8e2d7800d0016 0x87c0ff8085083d) (w 0x16d406980410046 0x162c13981e706a6 0x34005800f0042 0x1452010c0870b5e))) (q (q (w 0x165c00a81eb03d2 0xb4c21784408047 0xd9c0eb84ce8063 0x3061be817c810f) (w 0x10400680bb019d 0xb640118528818f 0x33e2cd80150686 0x13da063c445018d)) (q (w 0x65e144817d87ce 0xa6415686e90ba1 0x342af8041018e 0x41a139c00b001e) (w 0xf8c06d812b0106 0x136c0fa80090a5a 0x541bb82e105b2 0x161c0bc859b0b2e)))))) (q (q (q (q (q (w 0x3c006800b048e 0x16bc020842b0042 0x136c1bb817881b7 0x1e142d380db03e6) (w 0x10ac007800d0016 0x1d142da40db8b5e 0x157c13980db09c2 0x3c006800b0aee)) (q (w 0x161c0d9880081b7 0x1e142d3824701b6 0x16bc47280210082 0x34005857704e6) (w 0x9cc2d78277001e 0x41e3c285ae81b7 0x104c09787ad057d 0x41c2d382470b0e))) (q (q (w 0x84020857701b6 0x9dc007800d0016 0x1d8a0bcc0d30b5e 0x5e42e841f584ee) (w 0x169c123858703ea 0x8406985af020e 0x3c006800b0aee 0xab43e941078082)) (q (w 0x36e06d81070082 0x8040dc8283019d 0x5443c386dd040a 0x16d4083c085019f) (w 0xebc1db830882f3 0xeba0fac0b31086 0x8406382170df6 0x17443ea80410856)))) (q (q (q (w 0xa2429b40c781b6 0x13cc46484f7067e 0x161c09781af0852 0x3400a800b048e) (w 0x1042cd8597001e 0x8c0ed42178042 0x33c1a182d903c6 0x16d436e8191019f)) (q (w 0x235412b80b30766 0x84069804109ca 0x85c2c581510856 0x174406384b50966) (w 0x34005857701b6 0x5e42c34191801e 0x6442e6824f09ba 0x12d425982170b16))) (q (q (w 0x15dc01080d3018e 0x104007800d0016 0x22e2063c0db0ba2 0x11c419340db85e6) (w 0xb242a4843d0672 0x58c42086b905b2 0xe943888447013e 0x1b6c2cd8597002a)) (q (w 0x3400585770856 0x31c2dc8375001e 0x1b7436a80ce813f 0x91c2c588d502a2) (w 0x10ac01080d30082 0x3c006800b0aee 0x842708256819f 0x1fc40f5888282f3))))) (q (q (q (q (w 0x125424b820503fa 0x162c0a88787050a 0x540bc80bd048e 0x8406980410b36) (w 0x3c00685950aee 0x2c2ca84dd0016 0x161a0bcc00f001a 0x924127858b020e)) (q (w 0x15dc01080d30082 0x5e4007800d0016 0x11b42648508820f 0x27c1748319063a) (w 0xff420383ff0ba2 0xf042228025003e 0x161c06d8591070e 0x16e40bc8107019e))) (q (q (w 0x2c0068577018e 0x1f44213409f801e 0x36c2c8809f073e 0x33c2c383c1025e) (w 0x5e41c38375020e 0x2c2bb8025003e 0x31c2dc800f001a 0xbcc0b08710813f)) (q (w 0x1ff414c85b9077a 0x162c1258587050a 0x104010809f048a 0x16c4006800b001e) (w 0x105418483ae818f 0x10422280c70176 0x10541d540c7801e 0x33e02083b10176)))) (q (q (q (w 0xff4203850d0ba1 0xba418d8367084e 0x8940ad818f0e22 0x161c0978025003e) (w 0x84020809f0496 0xef4007800b001a 0xa6406380cf0b72 0x92c2c382850ffa)) (q (w 0x8404f82450b16 0x3c006800b0082 0x914391858a803f 0x157c0108041013e) (w 0x2c007800d003e 0x961be87b0803f 0x31e14081530409 0x14a401a812b0189))) (q (q (w 0xb7c16c80230a42 0x5426c839305c2 0x1c62011c0850b36 0xb7c3648523006a) (w 0xd62cd801505c2 0x52c01a836d0879 0x31c01188550856 0x16d40698177010a)) (q (w 0x162c1258587003e 0x104010809f048a 0x804005800f001a 0x16d404280c70046) (w 0x9142c3858b003e 0x2c04f81770496 0x34c020800f001a 0x34c232401f8042))))))))) (q (q (q (q (q (q (q (q (w 0xd626e82568047 0xd4042c45d0e19 0x1b04020848f0b92 0x7dc00f85c10042) (w 0x340118595017a 0x13d2011c00b001e 0x13da01ac497050e 0x27e01185a7035e)) (q (w 0xd9c09781af0851 0x7c2e0845b099e 0x17240f080230b4e 0x9140238485091e) (w 0x10401080230b4e 0x5427888890b22 0x9142bb859b0b2e 0x840208289006a))) (q (q (w 0x16d4005800d001e 0x8c2d3809f09c2 0x8c2d381af09e6 0x7e24286c0802b) (w 0x162c024832f08fa 0x8400a859f048e 0x2c007800d0082 0x8c077890c8047)) (q (w 0x1d1c2b58047008a 0x15dc0a8824f0b26 0x167c123858b0496 0x340208021002a) (w 0x15ac0ca800b001e 0x54412785930e8e 0x91c2c5824b0aee 0x10401080150b3e)))) (q (q (q (w 0x8e005800f001a 0x1714216848b11a9 0x92c2c585770046 0x8400a859f048e) (w 0x104007800d0016 0x3605d821e8017 0x53c007c1490d89 0x58c42f8448802b)) (q (w 0x5fc0d986c88043 0x3a011c8410d72 0x8a007c6d30ffe 0x10ac00a800f0042) (w 0xbdc19382c8801f 0xa1427d40238db6 0x1161aa86b88083 0xcba009c00b0025))) (q (q (w 0x103428040478692 0x14600580508093 0x42204fc00b0fe5 0x2c40c40c78016) (w 0x2e0058792819f 0x832069c2c51131 0x20a206dc1e50452 0x7bc004410783ca)) (q (w 0x6c22141098326 0x72c35c412b803a 0xafa0a9c5030dee 0x5e627b8161883a) (w 0x108c1b480fd0a6d 0xb720c7c36b0842 0x7cc26d4191892a 0x1554004851b01ba))))) (q (q (q (q (w 0x75429785390d72 0x14141ae806301ee 0xe1207bc3cb117e 0xe0446741958706) (w 0xe7c25984d506fe 0x9fc29441af915a 0x76e27984f70922 0x78e147829100a1)) (q (w 0x19320f9c48708e5 0x7a40a3420184ee 0x85e2c1836e828f 0x13ca124c8af06dd) (w 0x1254279425787ca 0x9fe2a2808884e7 0xaf2140c48b087d 0xcb41e942838366))) (q (q (w 0xb56150834c851f 0xb761aa8363097d 0xb8e15184b50a05 0xaa625582a90a05) (w 0xb6e1f982db071d 0xa24176c3f509ed 0xc4e29581dc85eb 0x10fa18cc4630e0d)) (q (w 0xb34184431b826a 0xd4e20187208693 0x10a21aec3df0e79 0xb0a1b3c345067e) (w 0x20b21b6c1b30372 0x1fa41c7438386ea 0xece215843c870b 0x84218dc4310635)))) (q (q (q (w 0x7240ee43bd83ca 0x11fa0eec2bf0586 0x102438a43e38346 0x2cc12382208827) (w 0x107e156821c883b 0x112614282290f15 0x1a92049c09300e9 0x112232c63302de)) (q (w 0x10cc3af404580be 0x7ce21681f288d3 0x73a235c5bf1091 0x6c00a446d89fa) (w 0x42626b8108802b 0x11b216ac22d05a9 0x1f9c279446d83ee 0x121e086829688e3))) (q (q (w 0x12fe116829b0ec1 0x132631b860d0c72 0xfea277c48f0cd5 0x544312404b8096) (w 0xfac38d864689f7 0x148626e84df0c7a 0x18da295c34b0661 0x18e2297c63903da)) (q (w 0xf4c320455b902a 0x137431e83db07c2 0x1d0431e455f89be 0x188a2b2c4df09ba) (w 0x3b403a456b89be 0x15ac279456d816e 0x143c092850a8aef 0x1bc06e450f8a42)))))) (q (q (q (q (q (w 0x87c390863680df 0x143c32583fd09d2 0x13a626f8123024a 0x4942b5877f04d5) (w 0x202431c4521823e 0x192c1fe85210afb 0x782287c4df0a1e 0x93426685218376)) (q (w 0x143c31b821f09da 0x494323812309d2 0x15dc242848f08fe 0x93626f85650c8a) (w 0x190c325830d0c8d 0x13b62b5871a89d3 0x18f2287c1cf0c71 0x190c31d84dd0f7a))) (q (q (w 0xd2423e456b89be 0x1594322824d0752 0x11f4322458789be 0x132a2c5c4df0aca) (w 0x13ac273858b111a 0x191c2b584850b0e 0xeaa275c4df09da 0x15ae12683b50162)) (q (w 0x2dc00981a30991 0xeac2b286450176 0x11fc2b584df049a 0xbfc26f85650c8a) (w 0x121412683b50752 0x13262af84f28753 0xf842afc3d50c81 0x18f408d84f307b6)))) (q (q (q (w 0x9341d584df09ba 0x161e1ed84f28ad7 0x13ac1da83a90ad5 0x18e4077826a8753) (w 0x3dc138825b0c82 0x1dbc3b484f705b2 0xdd421585d909b6 0x1c2414c840707d6)) (q (w 0x16942f986430eba 0x1b3c32584dd0c7a 0x18fc12684ed0c8e 0x18f207bc4df0752) (w 0x113c17484dd112e 0x13b432380f708b2 0x31c2be425b89be 0x2dc09086370026))) (q (q (w 0x1b3c32583ab0176 0x11642278305049a 0x191c2b2864501ee 0x137c12d863f09da) (w 0x18f41f587908753 0x139c44784df09ba 0x96c31f88710752 0x3dc22c85650c8a)) (q (w 0x96e26f84ed0c8e 0x9ac1d4c12100e9 0x3bc1ea800b021e 0x694197801300a2) (w 0xb341a381410376 0x93423e847f099a 0x1594322844f08a2 0x13b432380f708b2))))) (q (q (q (q (w 0x12142c343b589be 0x13ac07383d489d7 0x113c12682cd065e 0x126404f80f708b2) (w 0x159432284ed0c8e 0xed424284c909be 0x5b40e743b5849a 0x101c31f856d0026)) (q (w 0x11ec087826d0c72 0xf641ea800b059a 0x192c201864101ce 0x1144227824d0d9e) (w 0x132c04f849b04b6 0x191407b8459076a 0x137c27686470aca 0x2de05b801281cf))) (q (q (w 0x15dc242847f0282 0x101c31f83050756 0x192c12d80e709ce 0x1144227824d0d9e) (w 0x3dc22c85650c8a 0x39e26f84ed0c8e 0x157a07bc8fb079d 0x98c1ed83df01b2)) (q (w 0x18e40f682770dde 0xa6415782b10c6e 0xd74322424d824a 0xed608e83d484b7) (w 0x9b2264c4ad0c89 0xe5c1ea44e781d2 0x100c31f86410756 0xff4090811d080e)))) (q (q (q (w 0x93432582990a0a 0x13ae07384e3072f 0x152a197c2cd065d 0x4943fb44ed8a7a) (w 0x159615086b08abf 0xa022b5c24b107d 0xfdc0284281885a 0x92c3c143f787f2)) (q (w 0x68407480508aef 0xa0a2bec26904d6 0x1bdc39a42838372 0x8fc31445878a06) (w 0x164624787da8b17 0x183a2c9c3dd0ed9 0x22122cac241045e 0x1cec0d9815301fe))) (q (q (w 0xa1443c82bf0d82 0x3a4195805081ff 0xf3a0a9c3d507a6 0x1e2438441b387c2) (w 0x165e20383eb09ee 0x81a2cdc4b11201 0xf6c430415982b2 0x2a22cfc6ef04c6)) (q (w 0x9143e445a380c2 0x155e2ab852c8b4f 0x134c26581c103c1 0x16ae18280128383) (w 0x16be15880af0445 0x4bc14286c303b9 0x16d62a880dc8b63 0x1dbc1c783770d15))))))) (q (q (q (q (q (q (w 0x27c0f184e68b73 0x1a4a273c47f0932 0xfa434445bd880e 0x101c34845c18d2a) (w 0x101c34645c58d62 0x198c1ba86608b93 0x17460f3871e8b9b 0x19bc333830d0cd5)) (q (w 0x171425185c88c1f 0x1b022e2c5050a06 0x13c14a46239026 0x1aa427a4295809a) (w 0x8dc114865a8d77 0x132626486428453 0x167227dc4fb0c71 0x1aa4279459d8dda))) (q (q (w 0x1afe09283d88d7b 0x4a363c11d07b1 0x48408e86d380ea 0x1b1e19686c68ddb) (w 0x1bee27b873d0f81 0x14ba37ec8cb0d05 0xa84326452f8f6e 0x1c3618686588dff)) (q (w 0x191a076c0ed0025 0x1c66335870f8f1e 0x1cd61c98103071d 0x55239cc29b0c9d) (w 0xfac33e45578aae 0x98c0e6819c8e83 0x8dc325419d84ce 0x1d0e2038662839b)))) (q (q (q (w 0x1aca3a2c8670d11 0xfac33045bd8b7a 0x1d36419866e8e97 0x11b6335846d0c8d) (w 0x1d3e13b82850c71 0x13dc13b873b0c71 0x1d861f586808ebf 0x14da3b1c2a10cb5)) (q (w 0x40427b476d85c6 0x1d5437e4777872a 0x12b6256875c8dfb 0x9ba3bfc3eb0d05) (w 0xfac34247838346 0x1e1e15086548f0b 0x195a2b2c5650cb1 0x4b40ee46578542))) (q (q (w 0x112c26a873e83bb 0x1ade11786b68f13 0x18ba3c5c48b0cd1 0x19123c8c80b10a2) (w 0x193a3c8c7911016 0xd44173479387d6 0xd4639d864485cf 0x19223cfc29d0e99)) (q (w 0x3bc1ec47b1850a 0x1ef6379846a8f6f 0x9aa025c04f0095 0xfea005c1bd0016) (w 0xf641fb81110696 0x3c424181bd04d6 0x1f461f586708f87 0x1e1a3b1c7630d65))))) (q (q (q (q (w 0x141428085650946 0x1e1e23d826c8acb 0x1f5613d81e704c1 0x1fa61fa83f30a51) (w 0x182a3cdc79b0cc1 0x30a305c23f0482 0x15c401947f38136 0x1ffe1ad88f28fef)) (q (w 0x14da401c12d0851 0x180e2e185e90c06 0x202617084950879 0x20661fa88ed09ed) (w 0x9ca414c2f50a6d 0xa34176427387de 0x20ce11c886285db 0x20d6016802b0895))) (q (q (w 0x20de24a88fd0765 0x10f241dc2890a4d 0x78c2be483d868a 0x58c25a81c29083) (w 0xfc414484f682c7 0x102435c86c91093 0x7240e8817e90a7 0xeca0bfc85f0a06)) (q (w 0x4bc1b384290676 0x7462c0836e8393 0xcee02d805d0581 0x19b20a9c3f702a5) (w 0xbe422343b39116 0xa8c41443f78966 0x1ede19687b68b03 0x1421d4c3a90f85)))) (q (q (q (w 0x197a414c32b021e 0x1bbc33348558dde 0x217e1ed875e90bb 0xb6a430c5790a51) (w 0xc5216dc19109aa 0x17c02c85fd05e6 0x10fc0da84f490c7 0xb7c4614867892e)) (q (w 0x99e06f826690d3 0x1bbc437c3eb0d11 0xba438848798cde 0x220e1bd808890f7) (w 0x1a12442c30d0d21 0x1bbc3084889861a 0x1a8c45386809133 0x50e0d18142914f))) (q (q (w 0x123c27085170d11 0x22be2708688915b 0xe9417b82fd0421 0x230e20a88429173) (w 0xe42462c2370c85 0xac428648cf89b2 0x2b6056801291a3 0x234e3a086ef0cc5)) (q (w 0x237627988e50e95 0x193242ac7d110a9 0x1b4433448df8dde 0x143414c824d0ba2) (w 0x1dfa126c3d501b2 0x174637d874b101e 0x1bec1ed84e10499 0xd4639e8350849b)))))) (q (q (q (q (q (w 0x180630088630bf1 0x23941308485109d 0x1f0c009480f84ee 0x13bc279484f855e) (w 0x13dc13b84ee90c7 0x10cc24f48e789e6 0x23b62158642893f 0x15821a0c3411079)) (q (w 0x192a0e2c2bd038a 0xb7c40544c98992 0x20f63a5875e8ac3 0x23be34482df0cf5) (w 0x1c3a236c46d0d61 0x18e2387c66b0f0a 0x123c381874b0082 0x1dd431047038e1e))) (q (q (w 0x19bc394864c8e1f 0x137c42f47758cc6 0x1a24484864a91e3 0x23f61f5875e91f7) (w 0x1c7a3b0c76110b9 0x79c14e83d501b2 0x23c447e86610c7a 0x1b3c26f88fb09be)) (q (w 0x1a2206cc4df0e06 0x51410346cf9112 0x1c7e1c087588e07 0x6723acc55101bd) (w 0x12d4283488980c6 0x101419344b58546 0x1ae2164c2c9073e 0x1741614327894a)))) (q (q (q (w 0xb2c02344a580b6 0xb2e19a88f2808f 0x1ffa1cbc4e1072d 0x9643cf4335866a) (w 0x51e11c81468a0f 0xea211cc12b0f95 0x8d42d843a981e2 0x63e418818e8b63)) (q (w 0x6ca3cfc4190a11 0x13f42e241b386ee 0x76e13e81da8b8b 0x36434388750cd9) (w 0xff440a868881b3 0x7dc41e841710ea 0x1efc26640d981b2 0x123c35847bf89a6))) (q (q (w 0x36606c80e68f97 0x36606c83b30d0d 0xece19681a30025 0xecc1988011034d) (w 0x9b408783a90663 0xd2c3fd804b07f6 0x36407783d507b2 0x1d4198434b89ca)) (q (w 0xf5c14b804d021a 0x4943fd826f037a 0xd2c2af811f0246 0x213a03ac4e501b2) (w 0x3bc3c184170f6e 0x6f40d3411f855e 0xa5e3678680834f 0x22198c1a309cd))))) (q (q (q (q (w 0x137c03a41f183e2 0xd2e3f983ae80eb 0xea61ec852b07a9 0x19121a8c3eb06a1) (w 0xa6407f46cf8916 0xfac3bd88988ff7 0x1f0c3c180128fff 0x19523e1c7b701de)) (q (w 0x186a386c65d0e1a 0x1a3241ec617061a 0x6fc134484f910a 0x195a0ddc1e10376) (w 0x10cc23a41bf8916 0x195e25086828867 0x1fe2005c0ef0015 0x126c23f404d809a))) (q (q (w 0x195c34247f98342 0x69e0d3826e8caf 0x2e20b82af0015 0x1eba137c48b0d55) (w 0x19a2442c41709ba 0x2c12648f18eaa 0x13843af424d882e 0x23ee27882bc91e7)) (q (w 0xc3e174830f0695 0x54a1a5c247043d 0x93420b81538ff2 0x47442f83d4849b) (w 0x1434442824d082e 0x1a3a126c4e1082e 0xc04167485f88f2 0x23f616683a8910b)))) (q (q (q (w 0x240611486b50c91 0x17ba47ec8fd07b1 0x2ac04949038186 0x2ae3aa86828127) (w 0x1982482c22f1041 0x1e4c377490791ca 0x4ec43b81c49217 0x6b413082631042)) (q (w 0x1ce411781ed1076 0x19f4330864f04ee 0xaf40d4825e8277 0xb6416441a984ea) (w 0xe74051844b05fa 0x2aa0d6c42b06ea 0x193c13b81ed101e 0x8bc0bc40ab8cc2))) (q (q (w 0x4240d688b8838b 0x14e4117807d0afe 0x17dc32685370a3e 0x101437886ef1192) (w 0xfac3b483751162 0x1f61f482d905c2 0x167a034c0690351 0x198432781ed04ee)) (q (w 0x1e9c1ea41a9849a 0x97e0cd8478835b 0xb401482530bc5 0x986202889684a7) (w 0x98213ac0af0695 0x28c044426185f2 0x151c084820f069a 0x232416c851d0a5a)))))))) (q (q (q (q (q (q (q (w 0xb2607d8375105a 0xbe6126800b0ba1 0x11fc22b814102e5 0x116c22e84c7060e) (w 0x8341f588de85fb 0xfa2183c52f0d6a 0x193411783910592 0x16b42ee85f70e96)) (q (w 0x241448542c986ea 0x56c18381f70592 0x2ac46982fd08a2 0x142414c86c70a26) (w 0x2c17c84170a1a 0x9dc0e240ab849a 0x4ec330864f0e72 0x1b2403e88568277))) (q (q (w 0x2424164829f0d72 0x1dbc17088c904c2 0x17742fb874b0c9a 0x1a4435407d8b5a) (w 0x59c35c80a30aa6 0xcec07d820f02d2 0x9840f6829b0f76 0x1a6378890b04a6)) (q (w 0x1f4034822f1215 0x2ac46987610276 0x2c17c846f078a 0x1a620b88d1049a) (w 0x1f613e87e903b5 0x2c126806901b1 0x47447e86e28017 0x1d2c38d40698242)))) (q (q (q (w 0x1a43e940ab8cd6 0x199a034c00b082e 0x2c447540d98e26 0x232416d87568277) (w 0x16b42ee85f705be 0x16ac09988550dde 0xfec079810f0ada 0xf5419583db0352)) (q (w 0x1ebc43886e307b2 0x234414c8121023a 0x2c08f824d0a1a 0x14da0b4c069082e) (w 0x1c44464836303a6 0x17742fb87ff0392 0x6b20e2c59d1132 0x6b620b850d023a))) (q (q (w 0xba40d681c501b1 0xa640d4876107b6 0x48437183090276 0x3cc08f86c702d2) (w 0xf541ec832b07f6 0x105c034850d023a 0x105c468824d0016 0x1a638d86848017)) (q (w 0x1d206cc0ef0751 0x23d2005c00b049a 0x2014266411f8922 0x8b430e41698936) (w 0x6b625081f28353 0x1b120e2c1f70ebd 0x1a520edc0650202 0xdd434541f3909e))))) (q (q (q (q (w 0x1f9c1c8422d86ee 0x121c135424d845a 0x8b43e641bd837a 0xa6e245869884fb) (w 0xb263a685070dfd 0x8b613e822d0cf9 0xb5213ec7450016 0x100c14d42d58fbe)) (q (w 0x204c005829a85f3 0xdcc02781e085fb 0x19740058652860f 0xc921a6c40707fe) (w 0x6cc45f835b86b6 0x2362002c00500c6 0x45426d406380ca 0x151c031808903f6))) (q (q (w 0x4041a185290a3a 0x384279838f0372 0x2c304406386ee 0xb7c1c241b38bfe) (w 0x1efc18381c083f7 0xc1e11b80fe8383 0x14121cec37711b1 0x176a1e2c50103aa)) (q (w 0xef6014802b077a 0xdc42181190aed 0x1016123883e87d3 0x1ea220bc00b0d15) (w 0xf84344433d867a 0x126e0f788cc890f 0x133c250c34708f9 0x23bc2e044c78932)))) (q (q (q (w 0x94404c87dc8a0f 0xa14097864b0c3e 0x48408b82bd0582 0xecc02340998532) (w 0x1a241dd80930732 0x192c09789090c3e 0xa4408681110586 0x39404c826b04e2)) (q (w 0x132c23f847d111a 0x1974359822f03ae 0x13340ef8051010a 0x19ba049c45d0a22) (w 0x24a04cc65d103e 0x75c11780990942 0x117435984cb099a 0x24e28880850cba))) (q (q (w 0x4a04cc7db0d3d 0xaf414c80c70e2e 0xcb4273864b050a 0x266242847b0132) (w 0xa1432586bf1081 0x126404c80c789ea 0x8bc3ed869f01d2 0x1214042865d0d66)) (q (w 0xc4a04cc093013e 0x1042bc87e107de 0x11ec273864b03ca 0x3cc25d86090b9e) (w 0x8bc3ed869f013e 0x26406384850d66 0x5dc3ed869f01d2 0x126424280850cba)))))) (q (q (q (q (q (w 0x1972020c093013e 0x23943374099845e 0x10604984850082 0x9b2049c1250f69) (w 0x120c00940c78346 0x25c00940f3851e 0x9b408e8268812f 0x19e41868674821b)) (q (w 0xe941ff88068223 0xb5c3644269873e 0x10c40b5428f8a32 0x184046416b8856) (w 0x4a046c0c3018a 0x2c3254095812a 0xa4631f8827080e 0x10d426d813d0895))) (q (q (w 0xc4e245862e85af 0x187a05ac0b50025 0x1f9c39d43a5907a 0x1d626e80748767) (w 0x192a1a6c34d0ca1 0x1cec07344358542 0x3f408284228907 0x13cc1c4843c81fb)) (q (w 0xdd4379438989aa 0x10d621a86368943 0x4a078c0f10025 0x23c00940918122) (w 0x2e605c8012811f 0x4a075c0eb0025 0x3ac0d3401381c6 0x76e00c81da81c7)))) (q (q (q (w 0x932273c4fd0ac9 0x4c369424d870e 0xfa205ac0b50027 0xfac0e243e9876e) (w 0x214c3968502838b 0x21643ff812f0b02 0x199424b800b0cde 0x13541bb83891012)) (q (w 0xfac2d685f70bba 0x4bc1df4509817a 0x160c05e83eb0ffe 0x123c24b85378d92) (w 0xe3c04182df09e6 0x17dc2848391105a 0x7022a9c3eb0b5a 0xebc1db8309089a))) (q (q (w 0x2cc46183fd0d8e 0x198c282841d080a 0x144442c85970b02 0x17dc2ee800b0cde) (w 0x1cf433484e50b5a 0x125427783eb1192 0x139603180728613 0x177427283090cc9)) (q (w 0x18441f585ad0bee 0x71431c855309e6 0x189411f83eb0c9a 0x16044298504838b) (w 0x2c337885905c6 0x21427286670cca 0x13cc2778495092e 0xfac2d685f70bba))))) (q (q (q (q (w 0x13bc0fd865e8613 0xfac228845d08c6 0xb7c29b41fb82de 0x14241c8838f0106) (w 0x10ac40485ad0bee 0x199c2798497091e 0x71418481fb07d6 0x71418482410c9a)) (q (w 0x211433141c58c9a 0x19820fdc3fd080e 0x14260e2830991e6 0x220433184151089) (w 0x14042a586b906c2 0x13d424b86c9078a 0x16b42fb85dd050a 0xfc41f784e10c72))) (q (q (w 0x2c337861103f6 0x198428483df0cca 0x1ae20fdc64d038a 0x177433382e30826) (w 0x2c2bc86c90cde 0x14de2fb85ad0c72 0xebc3e3830501d9 0x14dc20a83d50176)) (q (w 0x17743fd453789c2 0x2c33785ad0bee 0x159609786f88aa7 0x198c20383c50d72) (w 0x15e436485530a6e 0x2c33781fb0476 0xf7c1f783f10cca 0x138431c850907b6)))) (q (q (q (w 0x17dc2ee81c50cc2 0x39a0e2c64d0b5a 0x7ee26e86611212 0x7160e285098cda) (w 0x12ac29bc2a30a05 0x15b641b876c8aa7 0xddc1e6800501b9 0x193416480da800b)) (q (w 0x8e408288a881b7 0x17dc277886309ea 0x2c19740dd8b5a 0x56c0d280db009e) (w 0x1144227847d08fe 0x1d543608669090a 0x82427086390e9e 0x139403d849a809f))) (q (q (w 0x1cc46c85b91192 0x17dc2ee866507c2 0x19ba06dc2f50b5a 0x198c06d800b0b2e) (w 0x13e02785cd0cc2 0x189427d88ff01b9 0x71206dc6390af2 0x14b2027c707009e)) (q (w 0x13cc1ce8109092e 0x20c1c7882d05b2 0x16b42fb85dd0722 0xe4206ec3dd06ee) (w 0x16b42fb85dd00c6 0x198406e837707be 0x19941ef88f3038a 0x138433040638016))))))) (q (q (q (q (q (q (w 0x15e424b86390a2e 0x1b241f8880281bb 0x147c2c2836f01ba 0x20dc17184130d72) (w 0x16b42fb85dd061a 0x18e18580630cde 0x13d2027c04f0cce 0x10ac26d86f503f2)) (q (w 0x199c22d80aa81bb 0x2ae1c3804f00c6 0x2ac33084e101b5 0x18c333846308b6) (w 0xc1a027c30b009e 0x2c33781c50542 0x17dc2ee83df0cca 0x198427086390b5a))) (q (q (w 0x18e18481fb0cda 0x1dda055c4b305e1 0x197c03182df07ea 0x236c32640db809e) (w 0x19bc09a8227048a 0x2c00482070c4a 0x19942968145002a 0x125c03b838d04e2)) (q (w 0x13641bb837906f6 0xe3c1c2839509ee 0x36c2d685f70bba 0x197c03182db05be) (w 0x18c1c3874b009e 0x7ec031838709c6 0x1c54259886c809f 0x108c19f875080c7)))) (q (q (q (w 0x122c30c40db8842 0x8cc073826e8213 0x19da0a2c313047e 0x122c34141a58916) (w 0x7e6245868e838b 0xb6e24584970c05 0x112436742f1878a 0x2fc21d80a509c2)) (q (w 0x14b443f83110a9a 0x170c1c083a7092e 0x12bc37986f905de 0x14041f882f106ae) (w 0x13c437e83451062 0x216417840bf880e 0x101c3e2836b017e 0x2e639980b8817f))) (q (q (w 0xa6a184c3e109c9 0xa6a188c00b0dc2 0x1a8219fc6d700ea 0x214354436f8916) (w 0xff41f5877a870b 0x42436c83af038a 0x114c05c830310ca 0x2e6354845b0606)) (q (w 0xe821cec8170d51 0xea414d83ff06fa 0x46c04d81f90246 0x2e41ce82e90602) (w 0x10c3fb8440873b 0xdfc24b8495002a 0x20c4014806d09aa 0x225c3e283a7073e))))) (q (q (q (q (w 0xa6c0058813080e 0xe1418980250b3a 0xba40d280b903f2 0x1b3c04581468743) (w 0x152c123853d0a32 0xee4052837f043e 0xe7c14c802900da 0x1c2444b87c5074e)) (q (w 0xa6c0058813080e 0x2f4104826f004a 0xcfc15581fa804b 0x137c12786cf043e) (w 0x7e41c28313004a 0xba41d0839d0172 0xea414d4025834a 0xac408e881308c2))) (q (q (w 0x7e410f8299024a 0x1152036c39d0172 0x76416d40a5842a 0x104441d8147857a) (w 0x13c44788815053a 0x204a10ac6fb068a 0x1bec27882150622 0x7e41c281450626)) (q (w 0x1b405280e30172 0x94354845b08a6 0xc0440b4025834a 0x960d280250d52) (w 0x26c05988470211 0xf7c42c82da80db 0x1f141e2836b0536 0x1b41d783fd082a)))) (q (q (q (w 0x2960128313028a 0x2e622e816f08a9 0x204c0368419075d 0x5141898025014a) (w 0x1b3a036c6a90172 0x29626f81fb067e 0x1bec37b834505b5 0x1aa422e81451076)) (q (w 0x70405285108173 0xc2c354845102de 0x29615882ab004a 0x2e40ec88fb0df5) (w 0x29422e8313028a 0xa6415882ab1026 0xd140a340a58d52 0x1bdc37d883b09e2))) (q (q (w 0x5bc189821f044e 0x2e605280bb044a 0xff405c80d905f1 0x2e603683050a0a) (w 0xbc0c280870629 0xa7407188f0810f 0x42420286cf050a 0x89c3548485010e)) (q (w 0x2ec112815b043e 0x1f1c05c82e9004a 0x8940b78313089a 0x1b418280a50176) (w 0x1b4365881280db 0xf7c37d406d814a 0x21e005829b02f6 0x91c10f809b01ad)))))) (q (q (q (w 0x1dec39d81090d9e 0xa6c03681f907be 0xac404383fd0016 0x204c05f8024810f) (w 0x9603681f9010e 0xec24585e90b0d 0x125435484bb05b6 0x1254178406d8dee)) (q (w 0x1114470806c810f 0x206c3c581ed054a 0x2164043406d804a 0x21e20183df0f8a) (w 0xf34157827111f1 0xffc1be86fb09ee 0x204c005829b07be 0x72c16d40a58e52))) (q (q (w 0x1be441d82c10a06 0x1e2c3668813037e 0x8bc24a84bf025e 0x9440d80a503f2) (w 0x1b9c18280d88173 0x21c390829b07fa 0x42405886cd1026 0x206c05281f90172)) (w 0xf7c17e4087804a 0x206c11786fb00da 0x12c087004a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,449219581772658368579288598844538410467349),(4,14647012050793696116740),(5,2089179),(6,118210252177591),(7,140209296686012104765858006526542892548100),(9,873787398689046676),(10,188186834760201105790816354310),(11,145140366901257),(15,1941557),(16,3800470662737129971748),(17,54832805016591036930521666209578516547),(18,128658363588717),(24,4899495972),(25,11953868503918762827842),(26,45),(28,13423149193),(32,76775940216086230847529086),(33,15089778950057228369924),(34,1765463286167748614),(35,14631395525),(36,69826371084375),(37,14832795821),(38,13758865588),(39,1523770),(40,13691617436),(43,1824000733125672966),(49,69825901379663),(52,131955623166036),(55,1270046984178466843),(57,6107602964),(58,2040027),(62,14315182354689708654596),(64,32989107314727),(66,132506654793897),(68,10182836931263069331474),(69,10182981046451145187346),(70,683368291194011359987143745544),(71,873787398689071253),(72,873797844385079445),(73,14430027967),(74,873797844385112213),(75,959373384130732181),(76,1144014369366941753),(78,270246767524896803),(79,132507057873052),(83,1252047977019793426),(84,1252047979033059346),(85,572013784102199369),(86,968380583385440407),(90,873798943896739988),(91,118210520432791),(96,69825095983126),(99,1058449279075770522),(103,1085496715363246236),(105,51682885541955),(107,6107619350),(109,2211015407333589478103674322468868),(110,508966138433650741),(112,6107603004),(115,2039860),(117,106665178579099),(118,120409543688347),(120,986394983572717723),(121,8670969634721742938274),(122,1270046982970499095),(123,698225990808482368784529850389),(125,391859900986621981),(126,6308732957),(127,38385682421260333545996292),(131,56630352207925),(134,12617998506),(136,1080990367828926536),(137,50583239802947),(138,1751954682080706564),(143,7583998029),(149,884741),(157,122060220735641),(161,1058448727910678691),(166,12629004730224578821920678820347691012),(169,8892389111500925214907),(170,10773132750418941878306),(172,56826302738952798155849876),(176,427893096052129848),(177,69825900961833),(180,1153054011530477741),(181,1324112719359836199),(188,52230963560504),(189,140202632241335),(190,6107398173),(191,571987942156083236),(196,1044962119022616741),(199,232760535373002007782638010372),(200,6577299529),(201,53881774465043),(202,14647124667723489001476),(203,745501),(206,737844302162181460226912567322),(211,1053946778960019610),(212,1116976278525124663),(214,69826572542026),(215,2576121063724821741865056178585604),(217,8456454161),(221,104466155446440),(222,855786745618448533),(225,7382818854),(226,128657088421972),(228,56631023476761),(230,1144013269855313977),(231,139650057699387),(232,14315177848892333588552),(237,1541626556400713137611967782060038),(238,91882494631631095138156573),(241,112162871140533),(248,119988322814695694584037380),(249,1144046262184230998),(250,8486502191234190598297),(252,128657222639702),(256,102266795696182),(267,14462751801482010001480),(276,136351656124469),(278,119861130461267),(284,11953976594708134690852),(292,2271830445472209030954462866440196),(294,119861129420820),(297,14361993223),(299,7248502861),(301,128654940790836),(303,6044425489279064998303697939562530),(304,56630687998031),(306,753681),(307,698225385201770832913307500562),(308,8043600154838268788806),(311,136355146301549),(313,77),(314,104465887043737),(316,418867204697006109),(318,117661972283475),(319,14646948997100780822546),(320,876580),(321,59927544922157),(327,7971157823259966379557825250639876),(328,117659824545844),(329,279253966779727917),(330,13758865594),(331,1144046262184214612),(333,128657491075162),(339,69826572148783),(340,69826572116015),(356,139650460467263),(357,1486237360290619461),(362,572008835561480217),(363,56630352330787),(365,8633567161741507674140),(366,62129655504975),(369,8523669551),(371,121510263587013),(373,30789882757156),(374,5704687645),(378,696349),(381,12027664488512367419458),(387,38387859164082629037309956),(388,3357690240578678210564),(390,8523751527),(391,549710360194214470123518165017),(396,127008023060649),(397,7248076835),(403,118478899786350504053964806),(407,119860459299015),(408,8892389109849510027427),(410,1486240109874995269),(413,4161208337),(414,508966137762521129),(416,6577430605),(420,126457461932231),(421,855784546662293654),(422,117659958763574),(423,1153054011328929968),(424,15704948821),(425,8523571255),(427,8523489359),(429,12175328522440708546626),(430,876635),(435,7315496992),(438,59927142178848),(439,128658296381542),(449,5839167565),(452,7248453715),(454,46734814511125),(459,14295752756),(466,1144046262183723032),(470,1040449724912705686),(473,14631469109),(474,122060556427455),(478,100059316658183),(479,101553901346193908850819104),(482,8523595823),(488,3468397758508429402131),(497,129758144192675),(500,968384433085554841),(507,572013784102264911),(514,968378385771700377),(517,56630956449871),(519,69825901322319),(521,8523669583),(523,140202094575702),(526,968374537346662553),(527,1148520721666203814),(530,572008835897221152),(537,495455339820146730),(538,1144014372990345268),(548,3691421732),(562,9150409311109021220904),(564,69826169856070),(565,69516998114954769758257180),(566,9372026955621683495024),(568,14631469164),(577,2039900),(579,1144030862041129051),(591,508966138702258250),(592,69824827531343),(594,4026990609),(598,69826169856087),(602,69825901346863),(609,5503361059),(610,7583957040),(611,1085496718383489200),(612,9371999958213174616116),(626,27808651541377049696452612),(627,1080990366620967006),(628,1144046262183952436),(629,12819267636),(630,2285845),(636,7248453692),(643,1144031967324995710),(644,12483231802),(647,1144016572014460980),(650,14351864145614343290884),(651,884821),(652,14499438098204019703812),(653,1769969080590188548),(654,14794631044877875544068),(655,1842015131635154950),(656,11879669928),(658,3252489),(659,34088887451677),(660,14315015698961427202052),(661,128657693171906),(662,14610163604140780027908),(663,102266796671027),(664,14942204997467551956996),(665,3186967),(666,1751943139087745030),(667,8523726895),(668,1783468336479338502),(669,3186987),(671,1040432681274646678),(673,3219749),(674,3252501),(676,3219787),(678,3252503),(680,3186971),(681,8523751471),(683,1541591888941272553707278082113540),(684,3285319),(685,837768495261007924),(686,3252519),(687,14966816955),(688,59380809244745),(690,8523472921),(693,968378385771602073),(694,314467902696231915802157170692),(695,3252549),(697,3187015),(698,3252551),(700,434221),(701,3187019),(702,8670956115124821655739),(704,2576076493047298329823473377001476),(708,3187055),(709,963862687354896441),(712,925787),(713,50033618231376),(714,100065759666233),(715,8523538517),(717,14352138907528783331334),(718,1245189),(720,14462675243584731611142),(721,1252047979033059349),(723,1040435979809628329),(724,132506654941350),(727,1148519072331514009),(728,1369123426731884569),(730,1751932142763597842),(734,1144050659156230239),(736,1144031967324389444),(738,1080990368768450622),(740,1035945570563047519),(744,15705211066),(768,126458200129553),(773,92369178271801),(775,1144046262184001594),(785,139653681233973),(811,8855491114250145751124),(852,16108044397),(859,100066833408057),(860,1765453937969856518),(861,16108044348),(862,16108044380),(864,884789),(865,925749),(868,14499483139698522718212),(870,17114521787),(871,128654940938292),(872,876597),(873,873787398487720084),(874,53881774612516),(875,6107390005),(877,463924643528065103),(878,6912770084),(879,1884165),(880,745532),(882,824258248953872534),(884,8523571262),(885,1040453574143271062),(886,106665447014548),(887,753723),(889,69824827506767),(891,8523472958),(892,8523472928),(894,15705210940),(896,14227791877),(897,846777897163325477),(898,1040432131384615062),(900,8523538494),(901,1148521271623344282),(902,1144046262183968822),(903,6641584533402626654260),(904,6912786470),(908,1080966177230815324),(909,925788),(910,50583642497050),(911,14351958748145626693636),(912,8523595831),(913,745525),(914,50583239729188),(915,14361993221),(916,8523538487),(917,8523726903),(919,15704367109),(920,50583642497056),(921,127558852731075),(922,46734747664413),(923,59380205264969),(925,753717),(926,876636),(927,463922444504809545),(928,117661972013142),(929,963872583362273338),(931,66524413337636),(932,30788003479560),(933,116560715554874),(935,12483723325),(937,571987942692929558),(938,876604),(940,1751949734949642258),(941,69826169856038),(942,8523726935),(944,126458065797222),(945,1144050657008746559),(946,8523571259),(947,53881908928562),(948,50583374045204),(949,69826572542046),(951,50583374045252),(952,5704925252),(953,50583239802953),(954,1144031965580017722),(956,51682885672982),(957,6308986905),(958,270246767524913172),(959,128657088397405),(960,60480052191267),(961,1058450378587398298),(962,131955623329885),(963,8744815148463807750298),(964,3800452665382795788326),(966,69826572509278),(967,6174498869),(968,1053941280126369860),(969,116560447119414),(970,69826169856091),(971,69825163124761),(972,6174670873),(973,954865384107655252),(974,127558852354211),(975,17181958359),(976,7584202832),(977,544969643463712790),(978,6308986909),(980,62129655382057),(981,270248416993779748),(982,17114579007),(984,136351522422845),(985,15705358435),(987,1058467972921188539),(988,50583642480713),(990,4665268676440681187076515563929628),(992,128655343566909),(993,1058467972921147579),(994,770077),(995,1040435979809480854),(996,1040435979876753577),(997,139654083887213),(999,131955623305300),(1000,116561655078984),(1002,34088820318250),(1003,1058450378654703779),(1004,8523726939),(1005,884827),(1006,60755311598650549368701076),(1009,968356391780466759),(1010,884813),(1011,14631469149),(1013,15839617099),(1014,17114316895),(1015,6174449693),(1016,434205),(1017,680074332206211080),(1018,963886874597425235),(1020,132506923262125),(1022,34088887427097),(1024,32988570394649),(1028,6577365069),(1029,7248633924),(1030,102266796236894),(1032,139653681233988),(1033,139653681234029),(1034,8523595835),(1035,132506654941382),(1036,5839167517),(1038,34088820342832),(1041,139652608213087),(1042,98967321780281),(1044,8670965130571285889173),(1045,126458065084500),(1046,5704925261),(1047,151099661696032836200064563493669404016646),(1048,770065),(1049,66524010586129),(1050,6913015815),(1051,843853),(1052,8523538491),(1053,4161208349),(1055,968378385838825625),(1057,999917878961954969),(1058,999917329071923353),(1060,29),(1061,6107603017),(1062,14351949740946371952644),(1064,59378191736873),(1065,314465484770814726244317315076),(1067,6308929565),(1068,8523579471),(1069,1810485),(1070,126456320278620),(1071,70730056140361996006146090),(1072,14315015703909229527044),(1074,1040449724912951449),(1075,802861),(1076,109956867629073),(1079,139652204839005),(1080,132506655056073),(1081,46734143701000),(1082,5704736821),(1084,139652205330558),(1085,13355507750),(1086,51682885148691),(1089,83419017873729301931819029),(1090,1040442578087477443),(1091,6912581673),(1092,6044420523312590522178867751460883),(1093,696379),(1094,14027415752),(1095,9445818463007631278280),(1096,30789882683399),(1097,6308864032),(1098,14647093112288856678418),(1101,1736721),(1102,1252047977019793429),(1103,51682885574723),(1104,50583642480708),(1105,66524413337641),(1106,60480052076579),(1107,131956832108646),(1109,483357),(1110,139650124464241),(1111,139650124464212),(1113,69826572173359),(1114,117661368910023),(1115,203045742341166433202855788548),(1117,688320656035441644330211803154),(1118,83418980863148113956872210),(1120,69826371084367),(1122,1035926878462722105),(1123,445889352217042980),(1124,753709),(1125,696380),(1126,1724175665335251888982071854546948),(1127,50583239548948),(1130,59380205002793),(1131,490942942623186994),(1132,50583239802930),(1133,571987942693027878),(1134,14228602988),(1136,571987942693027887),(1137,7248240693),(1138,884795),(1139,16107651164),(1140,8523726927),(1142,126455917600820),(1143,1144030867007455301),(1147,696397),(1151,5167816745),(1152,136351657132089),(1153,5608062417580499017736),(1155,116560715677780),(1159,6107602997),(1160,972894630654935093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466443,get4 s2466443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc0e284df06a1 0x9413784dd004a 0x1fba036c36f004b 0x9742da408787ce) (w 0x136c1e6806b0a52 0xdf41d180fd04ca 0xffc1ef84f70372 0x137448781c480d7)) (q (w 0x137c36780750536 0x2e627086ce814b 0xb6c22581d3088d 0x1dec1b483fd061e) (w 0x1254120812f0f32 0x941ef806d0f66 0x71205fc0a504de 0xa2405f84e509c2))) (q (q (w 0x7e427b883504ca 0xf7c39d806b0d9e 0x1b43d9872f092a 0x2fe005829b004a) (w 0x125406cc84905b5 0xb8c01287b30156 0x2fe03680bf1026 0x362071c4f1071d)) (q (w 0x1b417184950826 0xa240be829a81b3 0x3f606c88130016 0x14c214836d0491) (w 0x4bc3bd840105b6 0x125435484bb0482 0xf7c07e80bf0e5e 0x364409800b0536)))) (q (q (q (w 0x42620c813a817f 0xa6c1ef873b0171 0x2e606c88130016 0x1254029805505b5) (w 0xc2405c81c48277 0x204c005829b0e5e 0x1ecc036883501b2 0x2fc07e813b004a)) (q (w 0x296052826e80db 0x129c193406d80da 0x2fe25488c08173 0x36604580031111) (w 0x3f629a859b1181 0x30209dc0950da5 0x8f406140a18142 0x1cec32540c1825e))) (q (q (w 0x51626e886f09be 0x3da009c0b70025 0x14b42aa8009058e 0xd7c1e541478a3a) (w 0x192a0bec2fb06b2 0x69635888ad0d86 0x10720dfc00b0289 0x2c2f241c182ea)) (q (w 0x7b62628604838b 0x16c13d82370585 0x137430341f980ba 0x21d42fd81f903f7) (w 0x66423f806c83f3 0x1b0414e84850faa 0x8563f3878e8333 0x137410a8199037d))))) (q (q (q (q (w 0x7fc2d880d8837f 0x159c2b18545046e 0xfac36485310a5a 0x13dc2bc8755068a) (w 0x16ec45187f111c6 0x9ec0f386d70d3a 0x85600581bf03f2 0xf84176807f01bd)) (q (w 0x151c2b180d9033a 0x130c28e85310aaa 0x640fc81e70af2 0x13dc08188e3068a) (w 0x11bc13d820304f6 0x1fe0f388e300da 0x1e42f5811510c1 0x7e426d807f0476))) (q (q (w 0xd1400c87ab037e 0x80c27b810311c6 0x147203cc1e704f6 0xd140fc85470af2) (w 0x22f413d84f711c6 0x1eac03c838b00ce 0x80c27b81030032 0x37a033c1e704f6)) (q (w 0x79c3aa819d00e2 0x14c42b1851d0aaa 0x13dc1a281f90036 0x19c47181b704f6) (w 0x13dc0e6827880e3 0x6fc359827b03ee 0x99a03cc2150332 0x136c0388003026e)))) (q (q (q (w 0xd1428e84390aaa 0x1b8447184f7036e 0x6c0fc827b03ce 0x108a033c07900ce) (w 0xd8417d4071877e 0x1e6452815f0e22 0x17ec24782df10a1 0x117c26e86050bf2)) (q (w 0x181a03fc0e708b2 0x17e203fc07f1066 0x17cc27085fb10d2 0x116c0f6407f80fe) (w 0x1fe02e805f00fe 0x366266816903c1 0x37e0c2815b08a1 0x54402e80590301))) (q (q (w 0x17cc03f845102b6 0x1fc06f411589be 0x454303823f00b2 0x1b4279407f80ba) (w 0xa1411984a481bf 0x57e14284a4822b 0x9920b4c11501cd 0x26c481418187be)) (q (w 0xa6410e8225048e 0x56c0b285f50582 0x17402c805b030a 0xec01f807f08d6) (w 0x17cc029803d00aa 0x5a4303823f022a 0x456203842680ff 0x17fc1fe83db0769)))))) (q (q (q (q (q (w 0x17c374842704ca 0x17cc202829900b6 0x17d412085ef046e 0x4542fe4165845e) (w 0x45602d805f02ca 0x16c02f83ff084d 0x9920b2c1150366 0x17f420c88450fce)) (q (w 0x2c12085ef02ca 0x8bc2fa81150c12 0x18043f98704822b 0x1fc2f8805900b6) (w 0xc5a0b2c5ef022a 0x5a602c805f05be 0x1c16281550881 0x146c2ac871105f6))) (q (q (w 0x152c2a7815b0a86 0x16641cd80a90dca 0x11ac0fb82090ba6 0x1fc2f8809b0e0a) (w 0xf402a803b007e 0x101c0d9403d80a6 0x17f441883ff007f 0x314061807b007a)) (q (w 0x17bc08a805900b6 0xf427085fa807b 0x13b4054403d8616 0x314061808d00c2) (w 0x17e40b281690736 0x16402d803b007a 0x17bc0fb8209022a 0x17f42c9803e8077)))) (q (q (q (w 0xa6427084050bf6 0x16c02f84270582 0xee01d811500ba 0xec2f9811502bd) (w 0xf608d82248077 0x17d415081150675 0x6040d9403b8076 0xee44d81fb0076)) (q (w 0x39c39d80750fcd 0xca4028403f89ba 0x68c0d080eb01ca 0xf1410588b680a7) (w 0x1de405184a10a0a 0x7bc0f840558076 0x9c014874880b3 0x176215883480b7))) (q (q (w 0x176439180750bc9 0x7142f6405f89be 0x1fe06085d480eb 0xe9c06b840700e9) (w 0x1d62f18029005a 0x2361cd82530bc1 0x28e00583dd0bc9 0x17941bb87730bbd)) (q (w 0xc642f080a30016 0x1742f3808d0bc6 0x176c11583bc8153 0x2c3dc85e48187) (w 0x1fa072c5e10146 0x179c013802910ca 0x178c07285df00ba 0x23605485d7011a))))) (q (q (q (q (w 0x60c1c7843b09e5 0x17941bb802b004e 0x176c11880a30016 0x17ac05485d7011a) (w 0x21ca046c5e100be 0x1d4a016c027005a 0xac04685ed0052 0xaac202807e8057)) (q (w 0xac2ed80270052 0x9c014807e8147 0xc1404880cc804f 0x5c41d781170072) (w 0x2cc202824710ca 0x179c0bb8027083a 0xa7428283fd00ba 0x28c2ee802b0bb6))) (q (q (w 0x1762013c08d0bda 0x17ac11f80271122 0x9e2f0825300be 0x94c18c802d0bbd) (w 0x175c2f0805d0bce 0x90402d4027804e 0x2cc03a40298baa 0xa602f85eb0052)) (q (w 0x17c2f5823700b5 0x1754125853e8057 0xa438285d90056 0x1762014c05d0bce) (w 0x8fc013889109c2 0x17c2f580290bae 0xa602f85eb0186 0xa42ec84e1004d)))) (q (q (q (w 0x24405680d0804f 0x9601284f28053 0xae316830d0c61 0x1b22016c03b0a51) (w 0xec29640398076 0x10e01d804280b7 0x147202ec03b0a61 0xec02b405f8076)) (q (w 0xec28f4057804e 0x9c29a4075804e 0xec29c407f8076 0xec35c408d804e) (w 0x9c28a40a3804e 0x2601380088153 0x1682061c0270a31 0x20ba066c0270076))) (q (q (w 0x146a068c0270076 0x9c42640e5804e 0x116013804481cf 0x3e01d8027001d) (w 0x56013803b0029 0x6ba08ac027031d 0x65208dc03b004e 0xec2cd4155804e)) (q (w 0x9c07f415f804e 0x9c42940ff8076 0xec2c041658076 0x9c38f4169804e) (w 0x1f601d807c8303 0x23320c1c03b0aad 0xc1a0c2c0270076 0x76a0c7c03b004e))))))) (q (q (q (q (q (q (w 0x5320cac0270076 0xa3a0a6c03b004e 0x15b20ccc03b004e 0x2e20cec03b004e) (w 0x3f205cc0270076 0x36a07ec0270076 0xc2206dc0270076 0x51a0d7c0270076)) (q (w 0x15201dc0270076 0x9c02c4055804e 0x16603f802c804f 0x19ca0a3c0a90059) (w 0xb20d9c6970e7e 0x1a720dfc12d0eb2 0x1a4c2de83ff0016 0x69e15581a6838b))) (q (q (w 0x128c26081c70eb5 0xe40008322838f 0x4140d58337078e 0x127c21984f509e6) (w 0x1d42bf80a30946 0x1402000c76b038e 0x600084a305ba 0x1b4a0d5c55b0c95)) (q (w 0x152405141c78432 0x168c06241db864a 0x306097823d0182 0x120a062c2cd08f9) (w 0x28a0f3c4dd0fce 0xdb427a41ed8952 0x46406a41f1850e 0xb4448840d58246)))) (q (q (q (w 0x81446380770882 0x164420b41f9850a 0xc7a0fdc69103e6 0x1b02101c46706e2) (w 0x1fc0e8420980da 0x3ac13541d186ae 0x42e08581308417 0x4c6211812f035d)) (q (w 0x134210cc3eb01bd 0x83a10ec47f0a42 0xbdc0ed422b80c2 0x46c0b183f70796) (w 0x193a08dc40d0856 0x103c03f41db8542 0x3ce19880f28463 0x235211dc6c30d45))) (q (q (w 0xa140a88233118e 0xe7c0ec80cc847b 0x19d41d8868d1002 0x2404582d3058a) (w 0x16c34083990a8a 0x40c0c282d10332 0x7a40f5844100ee 0x7f4463820509b2)) (q (w 0xf6c2df8285092e 0x8f41a2823302a2 0xa840b087208117 0x18444a40cd845e) (w 0xa4c3d187fd00b6 0x18611781e503fe 0x37a0ccc4910679 0x86c22841d987be))))) (q (q (q (q (w 0x1bcc1c1805883ff 0xe4c39a80888437 0x1a9c0058696847b 0x93e1c384708493) (w 0x38e127843b01c5 0x29c3f387ed0ef5 0x84446d82990d3e 0xdec0738135041a)) (q (w 0x14cc07184d906ea 0x6d41c385bb005a 0x79c34e8289045e 0x39c3b840e391ee) (w 0x16ec0db802d0876 0x19cc1d88398849f 0x94e220803105a2 0xe7c1fe817b1045))) (q (q (w 0x110412982c50d16 0xd14329802d0152 0x13640f281e907b6 0x7f427b84f500ee) (w 0x15e42dd88c7040a 0x1d1c33242538cfe 0x208c0f3869d02f6 0xeec13480d307fa)) (q (w 0x1104162868b06fe 0x9760188673085e 0x99618d81ef0419 0x79c34e82370c81) (w 0x10ac031819c84cf 0x9be270826684d3 0xe5403b87030719 0x16140384077871e)))) (q (q (q (w 0xae403b804305be 0x13dc11382710512 0x2324279848f092a 0x19fc3f382670b76) (w 0x1fc03e407784de 0x125401c407d854e 0x1bbc27087e684cf 0x199410ac2150c82)) (q (w 0xd2c30a426f82f6 0x1f9c3bc877b0136 0x1a2c1fe84e10cfe 0x1994156826f0832) (w 0x21f41294279842a 0x5bc31581510efa 0x19941568077044a 0xecc1c38285042a))) (q (q (w 0x106434582790c82 0x18aa129c26f07fa 0x7f40a68513010a 0x13641c0837f0a16) (w 0xfbc129809b0746 0xab403b85bb07e2 0x190414282150cca 0x106434581e704f2)) (q (w 0x190439d826f07fa 0x1384320414d84f2 0x94e20c817a842b 0x19ca137c7d70415) (w 0xec412e42798632 0x54436e81f90066 0xe1c0f3869d046e 0x7ac004425d8ce6)))))) (q (q (q (q (q (w 0x60401184db03d7 0x8c084868a8047 0xeec0fc814b0876 0x10ac12e85b10c2a) (w 0x15bc01682370d82 0x15fc02e856900b6 0x1cec1f785790086 0xecc33987f10b76)) (q (w 0x9ba011c1e70d3a 0xabc180832f009a 0x1a5c22d847d089e 0x1214361869b0046) (w 0x19940fb86730d82 0xd92011c69900ce 0x1a2c25d82ef096e 0xff420c851306d2))) (q (q (w 0x143428580a30b1a 0xa6414f805d0072 0xc842248061036e 0x1a5c0a6847d0ca6) (w 0x1a64142869f0b76 0x4260f3869d090a 0x7f404e81b7028d 0x135426c83810896)) (q (w 0x1a2c0d9889f05e6 0x8dc2dd83fd0832 0x79c34e84450616 0x194c3d68060813b) (w 0x19c33285bb02f6 0xfc414283b3070e 0x79c34e873b07de 0x1cec1f783f1013a)))) (q (q (q (w 0x424011828509ea 0x1cec27a83f107de 0xecc1c386d10046 0x854011c69f050a) (w 0x5c15d818680c3 0x93a00bc72500e2 0x149403b80170292 0x1254021858500b6)) (q (w 0x27614385bb0512 0x39c46c81950721 0xc72084c4f3092a 0x9341db802905fe) (w 0x42409980030112 0x1c401b84670252 0xb4416f82d90ce6 0x16c2a2802d0d36))) (q (q (w 0xa2424a80430b0a 0x18ac12882870b76 0x2f438d84f3013a 0x220c1ca40038c82) (w 0x16c2a28003071e 0xa1c14484f3092a 0x2f433f85bb0fce 0xa603080230007)) (q (w 0x1fc04081cb0385 0xaf414180fb005a 0x26c3f687788103 0x1b6c0408299043e) (w 0x53434b882d0b76 0x1a2c15884048103 0x8f2040c2470102 0x27602d81850a8a))))) (q (q (q (q (w 0x20b415f8283025a 0xb64061804481f7 0x215c1f687350852 0xa7c24b809d025a) (w 0x194c0c981ef01f6 0x16ec41684db0102 0x2f401186410d3e 0x1dc030867f0052)) (q (w 0x18ac36a8278808b 0x59c0ae81350d2e 0x153400480a70422 0x1014329849700b6) (w 0x2605e85bb0532 0x83c32982ad0809 0x98c2a68665014e 0xafc14181bf00b6))) (q (q (w 0x8c32085bb0012 0xdd41bd84d9017a 0x11411682f506f2 0x18433f802900ee) (w 0x1f9c46b40098d3e 0x19fc00484d509ae 0xa427c849500c2 0x1c92004c0610cfe)) (q (w 0x1614329807101c6 0xff424a804302f6 0x13dc3bd84f30cca 0xbd40f886ef0e36) (w 0x90434f85bb0fce 0x1a740048615025e 0x26030867f03ce 0x1dc13b81790a09)))) (q (q (q (w 0x2052011c009053a 0x13da014c29d02c2 0x7dc27087e70006 0x233c1bd80d08007) (w 0x74c10940458722 0x186299807f113a 0x149a038c0650455 0x150403880890202)) (q (w 0xd9c3f2406180c2 0xb040e5807182ca 0x242dd8179050e 0x4bc0f3869d0482) (w 0xc30a85050a06 0x224c01640778012 0x1c603f80710f8a 0x1dc15186f903e2))) (q (q (w 0x1a7412080090b76 0xc30a812f03ce 0x32c07581c68007 0xaac41f82250f8e) (w 0x2cc42183af060a 0xc39d864080ef 0xc36886408103 0x133422d888c8113)) (q (w 0x1fe423e81e1043a 0x12cc34b809d810a 0xb40b2807f0a02 0x1b0401a82a3090a) (w 0xfbc066865301fe 0x13f428885bb07e2 0x8c33282850012 0x22434c86c30d36)))))))) (q (q (q (q (q (q (q (w 0x1a740018641046e 0x16a001c08103ce 0xe410b400984fe 0x66c16584768047) (w 0x1aca040c53b0af6 0x2c0014089828a 0x30e3b28002814f 0x612065c74f0dc1)) (q (w 0x3461c783910106 0x4841ec88290da5 0x1d42c740e3824a 0x23e04786d280eb) (w 0x14e23f805308f9 0xa075c1bb099d 0xa07dc00b03b2 0x144a080c00b0fb6))) (q (q (w 0x6a432d4109807e 0x1aa094c03f0b2a 0x1214080412d892a 0x1f9c377804e8203) (w 0xc065800b09c2 0x22d422740cb8016 0x1c2c13886e08267 0x117445a845702e6)) (q (w 0x11f400580030266 0x40406583e300a6 0x4d604887dc8267 0x62c27082030782) (w 0x3ac0918119031a 0x1434263804d068e 0xabc023832f0416 0x16a422d88170602)))) (q (q (q (w 0x32c1f1847d0016 0x1b34099803f0202 0xabc06540478196 0x2172026c4190a1a) (w 0x12543ed40cb87be 0x2c1ef800281d7 0x18fc476812c8233 0x1b7c08c87db0e76)) (q (w 0x11c270800b0006 0x1bc1e74119809a 0x136c2a887eb00df 0x9f424a842b005a) (w 0xa2436f86ef09e6 0x4b63f384f7050e 0x1a3434083ff0261 0x13f436f87e7025a))) (q (q (w 0x16da096c00b0006 0x4c600e85b30ede 0x11c02681190259 0xf1403f40478202) (w 0x172c464802c809b 0xa03fc03f0f4a 0x232c138857d01d6 0x2164026807f0666)) (q (w 0x1bbc28485050532 0x1a1c1f580470112 0x1edc071407f807e 0xcc402587c301de) (w 0x1bbc324850901e6 0xff434383eb0e76 0x11c04484030006 0x1a92025c07f007e))))) (q (q (q (q (w 0xfc30e407f807e 0x3ae01f864881c7 0xf0a079c03f0d0d 0xfc3494101807e) (w 0x4b601f84e28233 0x1aba099c03f0a21 0xfc3554145807e 0x53601f85ca828f)) (q (w 0x9520aec03f0c65 0xfc2324161807e 0x5e601f822882e7 0x1d8a0bdc03f0f61) (w 0xfc0204185807e 0x61e01f81c48083 0x23a01fc03f1201 0x92c110408f815a))) (q (q (w 0x1f8c23440ad8166 0x12b431f418b8166 0x2c0e684c90316 0x90430688c5007e) (w 0x1e540e6418b8c8a 0xc32288c501f6 0x210c148418b8316 0x2c01f81ab07fa)) (q (w 0xf7c0a98002831b 0x1c2431e82b70846 0x18fc06a82910b2e 0xdc01f822707d2) (w 0x62c02381cd104a 0x3562cb863c806f 0xdc31c818d0185 0xde0c58047039a)))) (q (q (q (w 0xedc1dd80d50c7d 0x62c02381cd006e 0x30e1ec8002806f 0x8dc01f82ab0355) (w 0x2bc11385af0446 0xfc11b82410c1a 0x26c158821e815f 0xc01f822701ae)) (q (w 0x1e340e6400b8016 0xa4401b86470016 0x2314120860d0736 0x2e412803f02de) (w 0x2c31d82f30f11 0xfc0ad816f118a 0x2e1cd8291104a 0x209412080ad0c19))) (q (q (w 0x1ba40014037807e 0xebc20c8415039a 0x112a04dc03f0166 0xa6404d82e911da) (w 0x1834059853f118a 0xfc0ad82270482 0x904306856b104a 0xde412803f006e)) (q (w 0x18fc148800b015d 0xa005c237006e 0x4942b5403787a6 0x2b6059853e8137) (w 0x2b2020c0470081 0x6c0c140ad8496 0x1e600380788037 0xea002c3e10009)))))) (q (q (q (q (q (w 0xcac001403b8032 0x3561968002815f 0xa0a9c4150005 0x3a400140ef81de) (w 0x60e1fc800281d3 0xa078c0f10005 0xf5400140ed81da 0xe1eb80028317)) (q (w 0x1ba000c4890001 0x11c0ec406f89b2 0x96c053418d814e 0x191c2c880a6832b) (w 0x1bba0cac195008e 0x2140ae419b87c2 0x5e607581790466 0x1da05dc0bb0e09))) (q (q (w 0x12bc474407782a6 0x12c437b80a28353 0xc8401b41ab8a06 0x30c295818a8367) (w 0x6ee078818a836f 0xa0dfc1bd0da5 0x6d400d41c381d2 0x71621e84430862)) (q (w 0x1fe4028c0af00a1 0x12ac0f641c788fa 0x74e06a847c839b 0x3a40e980cf01e1) (w 0x3c60578480819f 0x11e423a84af0645 0x79e172888483c3 0x14140c3822f0699)))) (q (q (q (w 0x18d20f6c4fd0592 0x20e431241f9847e 0xa101c23f0c52 0x79a105c0af019e) (w 0x5cc20f41e781aa 0x654113803f0466 0x83e0a5844082e7 0x12e20f4c1e903d5)) (q (w 0x484382407580ea 0xdd402a41eb8b4e 0x195c395864e80ab 0xd0c1a2876e8427) (w 0x85e2168682842b 0x209210fc45d0439 0x21ec1d74221810a 0x56e20e80b302b6))) (q (q (w 0x10fa0e8c1d1084d 0x53e216848d029e 0x15cc07386d500f1 0xdec1bc802d002a) (w 0x88e0a9815a80f3 0x9a114c3530c9d 0x1fd2013c4d90226 0xff40d9411386ee)) (q (w 0x1a8a0d6c76b035a 0x41e32c8647020e 0x31606a80c5059d 0x54c0d9c0ef0315) (w 0xdc06a81ba8457 0x3a404f80ce806f 0xf8409881ae8377 0x2a4019820e845b))))) (q (q (q (q (w 0xe04021802d0ae2 0x8d4071403386fe 0x7341ab87a08153 0xad421241cd8146) (w 0xd7427b83c500ea 0xf7c20187d90dd2 0x71c0e980b4841f 0x33c1cb8783037a)) (q (w 0x2d6096848500da 0x6ac0af82a30101 0xe432287910352 0x169427983f1005a) (w 0xa02040c03504e6 0x188432280810292 0x13ac0dd826a8103 0x2d427a82710102))) (q (q (w 0x11140e7850f041e 0x191c04286470c96 0xb420d804c8103 0xd43d481990952) (w 0x192c2d286210e1e 0x1c6c24784f5020a 0xe40e6404d8102 0x13ac01e826a816b)) (q (w 0x9c4026816f0e9e 0xf6040848f09ea 0x1363258445041d 0x14bc0e381830365) (w 0xb42c484b911c2 0x1214036848b092a 0xa42040c12d088a 0x13d41ed874f0456)))) (q (q (q (w 0x20ec1fe808109e6 0xd439085030dee 0x1694323804d086a 0x13601e86370c96) (w 0x1c6c3d4841b0e41 0x192c310804d091e 0xf42040c03d0c6e 0x5ac106821109fe)) (q (w 0x1524072855d064a 0x135c21781cd011a 0xa0421f84c109aa 0xaa424781b50362) (w 0xf9405a871b07ca 0x13d408282a9017e 0x6ca046c71b091e 0x234390874f07fa))) (q (q (w 0x123c38d83db09ea 0x18dc0408177009a 0xf62d2864b007a 0x13608181050409) (w 0x2060af853701f9 0x1d205ac7230079 0x103402486f3078a 0x223410e404986fa)) (q (w 0x1b423e80d908b6 0x4cc36080cf890a 0x34c34840e5807a 0x8ac22081e902ca) (w 0x231c0fe817f00b6 0x125c24a83db009a 0x54414286c109ee 0x3942e3846d0c62))))))) (q (q (q (q (q (q (w 0x33a026c0b5007a 0x21440640d38266 0x48c36940e58e86 0xf8c0c1818b012e) (w 0x14e0f381c700a6 0x70c07482710f0d 0x121404f84f50306 0x19c072820900a6)) (q (w 0x7c447405390e2 0x117409980530412 0x13405a803d025a 0x89409181b280a7) (w 0x19ac32c829902de 0xf6c01480cd01fe 0x14c2e3828509ee 0xa602680b5007a))) (q (q (w 0x16c2b780d30471 0x5442bc87f111fe 0xf409683870c6a 0x13601485cf0d62) (w 0x136c39e83ef0065 0x10b40f2828b051a 0x1ab432e869509ea 0x104042887100da)) (q (w 0x4b41c3830b009a 0xa42e786b1007a 0x16c0f482ea809b 0x18d40a888ff0062) (w 0x188a018c5790b9e 0x19ec3f880310082 0xf401486b1009a 0xc624882568053)))) (q (q (q (w 0xa601486c30079 0xa40ca8723014d 0x8c40cb802c8053 0xa242b481dc807b) (w 0x18c171826900ae 0x13621588670856 0x14e083848f01b9 0xcc36084f10229)) (q (w 0x52c0fe84d5078a 0x15e4139802d0302 0xf143de84d90f8a 0x1a343e282730af2) (w 0x9a2019c5bf0b92 0x15e21588671092 0x48c0928783037d 0x6ec001818b01aa))) (q (q (w 0x188c33783db07be 0x15c32580670e76 0x185a001c0290dbe 0xa8c2b5846b0aca) (w 0x18b432a85790532 0x22c1f880cd031e 0xa142df827309ee 0xc32186a70066)) (q (w 0xe014812d070e 0x18c2bc87f10339 0x1b7c27481a50856 0x13a411d80290006) (w 0x634001c0290006 0x4fc0ea819e8067 0x52c0b38781041a 0x14c32c84d902aa))))) (q (q (q (q (w 0x1ac2b1869104a6 0x164438c805b00ba 0x19c1ef82730fb6 0x29c043842b10ce) (w 0x29c0ec846f032a 0xa401986df0006 0x1a8c02380de8067 0x29c01983df0e36)) (q (w 0x99a001c0290006 0x19c2844029892e 0x1fc401c403381d6 0x12d4051857904e6) (w 0x216c0c540538826 0x14c1fe84030376 0x15e0758089029a 0xcc02b80a50d81))) (q (q (w 0x15e00180eb00fe 0x11f4447888d043d 0x51c438801f00cf 0x5ec07580570eaa) (w 0x29200fc1330006 0x14243608485013a 0x2243848815030a 0x1fc08c81870266)) (q (w 0x53400f818700a6 0x7e001808901d6 0x7c07586c30289 0x15e0c6801f8006) (w 0x29c02b85910289 0x6da001c003003e 0x7e07781a70022 0x9a2006c2ab0019)))) (q (q (q (w 0x2c00140579156 0x8cc04d815c8017 0xfc09680a9108a 0x1ae00580eb0006) (w 0x224075814d00a5 0x1ac005807f030e 0x1ae11b800280a7 0x88403fc18d00a5)) (q (w 0x1fc0bc8003007e 0x3d4398407f8006 0x1e02043c71d01ae 0xc402c408b8172) (w 0xd6c0024059817e 0x186c0508658812f 0x1ac0ca409b8d22 0x1b0c0ca406b80a6))) (q (q (w 0x14c035807f028a 0xce005803280a7 0x22414c81870a09 0x2b401981730f92) (w 0x8cc11a815d01c6 0x3ac0018227007e 0xe02984450016 0x1384001400b83ee)) (q (w 0xfe01480a28067 0x23743a5816501b5 0xb8c031805380ae 0x237402bc495092e) (w 0x1b7c3b088790856 0x1c9c2d940638066 0x19842b0865e80d7 0x11c07d806280ff)))))) (q (q (q (q (q (w 0x6bc309408980c6 0x2861ef88e6813b 0x22403180a3814e 0x171c0d7868480c7) (w 0x29628b86128113 0x362054c87100c5 0x12142e8845b010a 0x4cc031803311ba)) (q (w 0x13340eb881c815b 0x12143ba82c90266 0xcc05480b591ba 0x634031845b015a) (w 0x2b60b785a88153 0x1e1205cc3e1120d 0x33646e80bf891e 0x2a601980a911ce))) (q (q (w 0x34e3e481ff0e09 0x49c36980c90215 0x54c05b80ed0756 0x2d422e87330f3a) (w 0x21422e82b30066 0x1bb205ac063014e 0x101420e81710122 0x33c46e40b78006)) (q (w 0x2d401980a70266 0xcc06640b580c6 0x3360f580028193 0x2d605a80c911cd) (w 0x1e7439980950025 0x4e001809f08ba 0x198204ac48f0255 0x1d204fc65f1096)))) (q (q (q (w 0x205415e83630396 0xf84278879b053a 0x11bc03184450dde 0xcc04f88e50976) (w 0x1a22031c0b50152 0xcc04f80630336 0x18e02380b50152 0x18e03180a10169)) (q (w 0x13d43e0827700fd 0x18c054803300da 0x1d604d86b080c7 0x13ca03fc3750435) (w 0x2ec001409b8172 0xe544048008813f 0x1a2421588670326 0x1a9c437865d11de))) (q (q (w 0x187a004c00b0dbe 0x30a050c6350486 0x54c1d7811d0692 0xc1f484050166) (w 0x184444586128153 0xcc03180a90482 0x1ac21580568153 0x2a43b0887911ba)) (q (w 0xb8c02940578066 0x21e424b8495081e 0xcc36f80cb0136 0x4940fa405380ae) (w 0x182c0e084050022 0x18a008c00300c6 0x165c31340578406 0x7e4008805680d7))))) (q (q (q (q (w 0x189a008c06300a6 0x1e4c27b4053847e 0xcc031822f0402 0x2da008c01100af) (w 0x20fc09280b30dd6 0x89c04f860b0153 0x34a04fc01100c6 0x8fc03540b388ba)) (q (w 0x2142c581f909c2 0xc04f80630022 0x27e09d800280d7 0x18c35b831903d9) (w 0x77c009849c816b 0x11741b984d30996 0xd3c0c482068027 0x1e740488013052a))) (q (q (w 0x89c001845d0e66 0x18c35b812900c6 0x4409981ed016a 0x46031806b0132) (w 0x13d2009c1110cf5 0x47c16f848f038a 0x229a035c00b0d46 0x1714001801102b6)) (q (w 0x69414e850507fa 0x33401980110c1e 0x9041d2405780ae 0x15c0948011019a) (w 0x8fc015405780c6 0x24611f86308057 0xdd4379807d009d 0x14c048858b0e02)))) (q (q (q (w 0x4402b81f90066 0x89c01580a900c6 0x1adc0fc860b0022 0x222008c06300ae) (w 0x740d7402b8e36 0x28c008404f871e 0x4404d80a680a7 0x44019804700da)) (q (w 0x2542e3401180a6 0xadc15181d080a7 0x101c0268505106e 0x16cc344867d0d02) (w 0x12641ed820a80af 0x9c40f184f70dfa 0x9aa031c0030022 0x1f600881bb0556))) (q (q (w 0x132a048c0630432 0x440f183710932 0x24402b40958006 0x5dc25d83e9015a) (w 0x26e00184e10616 0x1a0418c87290cf9 0x16cc327822f009a 0x28e00184e102ee)) (q (w 0x30c09080d50269 0x18c1358125022e 0x440dd84e104a2 0x126407840a98006) (w 0x2b60d180c703c6 0xc00881bb0152 0x99400d82808153 0x1dfc01a822f0542))))))))) (q (q (q (q (q (q (q (w 0x37c1fa83f30f26 0x12ec05180a900da 0x2c04d84e102ee 0x27c0e340a98006) (w 0x30c09080d508f6 0x2d6136826b024a 0x2b400881bb012a 0x25600180110376)) (q (w 0xa641ba837b1175 0x152c013826b11b2 0xa402d82710376 0x232427b80df092a) (w 0x1a2404c84f305ea 0x2a42e7886f0cba 0x4405e84e10136 0x5943e240278006))) (q (q (w 0x2ac171819d0133 0x20ac340803504e6 0x1f201ac6df0ce2 0x2cc01a407d80c6) (w 0x1f443bf842d0e6e 0x1f4001806d01be 0x141c11182488137 0x944019809b010a)) (q (w 0x2d2042c003004e 0x18e00881bb00c6 0x18c00181bb0159 0x6a04dc01100c7) (w 0x99421682810682 0x1e4c3bf822f0542 0x13d406f8289050e 0x26c054c00b00da)))) (q (q (q (w 0x10414480088157 0x23bc34488111196 0x9c04280330156 0x2ca004c177017a) (w 0x15a013c00304a2 0x2f401383e9045a 0x138418581770976 0x13a020c0030012)) (q (w 0x2f4051804f86ee 0x1a2202bc4bb07be 0x10402b85cf035e 0xc00480bd09c2) (w 0x13c01a86888083 0x2f4013803307be 0xd2013c0410012 0x13c242805780ce))) (q (q (w 0x5dc05e87db0152 0x9c01983df0266 0x22ba013c0410012 0x2f401383df009e) (w 0x9a2004c0030012 0x58c44382730132 0x9e36f86270d02 0x157c00f404187d6)) (q (w 0xcc03e86fd04e2 0xaac13a401f8022 0x9c04d821880cf 0x994258825e804f) (w 0xa84390872b066a 0x10c02e857f0ac6 0x4ac405834110ce 0x13cc082801104b2))))) (q (q (q (q (w 0x1e4c3bf805d885a 0x13d404a84f3010b 0x1adc01380cf08b6 0x4cc0048033003e) (w 0xc0338010803f 0x256144826880cf 0x2f436f81af0451 0x121406c806c8133)) (q (w 0xcc04c845b0fb6 0x4cc004801f00ce 0x524073838e803f 0x148c2c180170876) (w 0x13dc17a8029005a 0x21bc34484f31192 0xcc00bc2730b9e 0x2f400f863503f2))) (q (q (w 0xd200fc0090976 0x7e400b40298122 0x1d7200bc0bd0c6a 0x1dc016867d02be) (w 0x41421681910e6e 0x1dfc09582870fa2 0xa403680df0dfa 0xcc00b801100fa)) (q (w 0xa625d8009003e 0x33c01280850df9 0xa401386b70136 0x4cc25d8033002e) (w 0x15c34440098012 0x1f6c027848500da 0x7c004803307be 0xf2004c0bd0266)))) (q (q (q (w 0x189c340888702c6 0x5e1f083e50b66 0x2200fc0950d01 0x9140014009831a) (w 0xa60ab8002804b 0xa01ac1e30005 0x169c001403d883a 0x6e005801a809f)) (q (w 0x18202bc1590005 0x56c001400b8016 0xfa4009815300d6 0xa5c1f584f70512) (w 0x5dc00480a70066 0x140c00580448007 0x2e05e822f0542 0xc0ba814108fd))) (q (q (w 0x1214005870d007a 0xfac35e84f310b2 0xe6c05381a5052e 0x162001c0330012) (w 0x1f6c00c82a30926 0x1cc28287c50112 0x2f40d282970806 0xcc001879f0012)) (q (w 0x17a001c0090212 0x15540dc83cb0672 0x13dc1ff837d01f2 0x7ec3ed871d010e) (w 0x24008825907be 0xa5c2cb81f28027 0x240d280330006 0x4c40094019814e)))))) (q (q (q (q (q (w 0xcc00c83df0006 0x216400586508007 0x2403480670b2e 0x31c047400b8066) (w 0x314057803507f6 0x2c41d682e70186 0x2fc005822b02a6 0xc24286a901de)) (q (w 0x29c0d280110066 0x8ac00840038012 0x1540ed400b87b6 0x1d0420387010a0a) (w 0xcc03387930016 0x13cc00480a7034a 0x2f401540038006 0xc01983df0012))) (q (q (w 0x1a8c24b819c8007 0x2e09c801a8013 0x1a0434480010d05 0x1a3402486a68003) (w 0x66120804c8027 0x136c1be83c910bd 0x219c00d8139026e 0xae1f383e5087e)) (q (w 0x18a006c0250019 0x1a22012c0110066 0xc9403740358f2e 0x1a2400c8680807b) (w 0x3600680108033 0x6600180190c25 0x7bc0be844b0ca9 0x10dc16c813d0aea)))) (q (q (q (w 0x34402d877311b2 0x228417a807b0686 0x13cc0dc81af00e6 0x641f0837701c2) (w 0x12ec012800d0dbe 0x1161cd803302ee 0x4bc00484bd0851 0x2fc17a84090a06)) (q (w 0xa5c3e584e70542 0x145c3868003074a 0x11436f8033052e 0xd7c01e4045801a) (w 0x23642bf8555000a 0x10c02f800705ae 0x13cc03d83430076 0x27417a8287071e))) (q (q (w 0xf8403980e10026 0x1b7c00882590226 0x12ec00c80630006 0x1b7c23781770022) (w 0x22002c033008a 0x1bcc0b4807f1166 0x13dc3e582150372 0x20641ba86df09e6)) (q (w 0x7cc14b83eb052e 0x160198045000a 0x219c21f800b09b5 0x260828389105a) (w 0x13cc36f84f50032 0x1ecc036803302ee 0x24279400b800a 0x2c25d80010d76))))) (q (q (q (q (w 0x5dc002806d0f66 0x94c32740018066 0x4e426d808b0226 0xf9c43380390036) (w 0x1a04018871b087e 0x16cc34287cf1056 0x11c05381770022 0x25a002c0330002)) (q (w 0x15fc2aa80f7058e 0x13cc1a1804300be 0xa24143801d00e6 0x4412c84f7071e) (w 0x14004c37707c2 0x1600080a708de 0x2e036802b01bd 0x6000800501f5))) (q (q (w 0x8a002c033004e 0x1e4214877306aa 0x1dec09781c905ea 0x187c43788c90856) (w 0x1434486350d4e 0x1b7c1cd80330976 0x272009c0010006 0xc1ef8009006a)) (q (w 0x5e00b84868033 0x6e4004801f0d11 0x4c00b84f309ee 0xcc23780010dbe) (w 0xb64032800e8027 0x10ac13081c90ece 0x21bc2e0876905ea 0x18d4353861f0d2a)))) (q (q (q (w 0xcc00980050d12 0x4001860b0dbe 0x84205803e800b 0x20c03d8015087e) (w 0x1da421582e105b2 0x28434a83e10ede 0x18d42e786a70c3e 0x3e00180010d12)) (q (w 0x19f441b80170235 0x242d986810c4e 0x4c0028113001e 0x1623780010066) (w 0x1c417185530d45 0x69409781f10df2 0x1b7c3058003074a 0x1600180050002))) (q (q (w 0x4036804109e5 0x1b401984f310de 0x160c68001800a 0x1f6c007c0090f9d) (w 0x29c23780330027 0x407d80050002 0x167400c80248003 0x16001846f0066)) (q (w 0x15ec003813703c1 0x6d41a0802d0036 0x1dfc4378281085a 0x1e082806d0256) (w 0x13d400ac0df02ee 0x5e002806d0066 0x21c43e8802f0181 0xb2c23940198736))))))) (q (q (q (q (q (w 0x1d040c0815f0de6 0xb42a5857b0032 0x53c0a483410072 0x10b440580a500ba) (w 0x1dfc43780070502 0x13d406f81050256 0x1403680010066 0x5e00180170c16)) (q (w 0x1a2434180810059 0x5c1f283e1050e 0x13d409580df020a 0x16002806d0066) (w 0x9aa00bc55300b1 0x13dc1d582710242 0x2fc08080ef02a6 0x8aa00cc0030022))) (q (q (w 0x6400dc4f307b6 0x7600080110632 0x1a24342808d0c9d 0x14c237801d0012) (w 0x4a40bb80050066 0x1aea00ec00d0006 0xcc06f8005000e 0xf841098688800f)) (q (w 0x3400e80df000e 0x1e0bb8033000a 0x3600882ab009d 0x76014816d0285) (w 0x2bc06a809f07f5 0x9ac01b80c30242 0x2fc27b82710abe 0x74002803301de)))) (q (q (q (w 0x29200fc0110002 0x6943a0879305aa 0xf6c01b802187fa 0x1c006801f09e6) (w 0x7400280330006 0x1a2200ec0110002 0x13d40cb8287002e 0x7400780750012)) (q (w 0x1c006805308de 0xc00080050066 0x2400a86ba8013 0x85a006c033000a) (w 0x37c006800b07c2 0xcc0bb80070012 0x9c4049826a800f 0x2fc27b80ef0606))) (q (q (w 0x6c00080110032 0x60088033000a 0x9ac13880bf09ed 0x2600880ef0556) (w 0x2e01b82ab0fad 0xf6c005855f0021 0x2427a84f304e2 0x43c02840098022)) (q (w 0x68401b80570186 0x9c4086855f018e 0x4407780bf09ee 0x14019800902c2) (w 0x42003c0070006 0xf6c00180210366 0x4004800709e6 0x1a12000c033000a))))) (q (q (w 0x4c00040038b22 0x6002803308de 0x6943bf81ad0f09 0x406f800507b6) (w 0xf8400140078066 0xcc00080df000e 0xe0c68001800a 0x4053846f0025)) (q (w 0x2001c0030066 0x862000c00301f6 0x401980f30096 0xc00081448007) (w 0xcc0798517091e 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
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
  have good : Claims4 f s2466443 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1293 u58 58) u154 154),(R u48 Z2384 48),Z4003⟩,⟨Z433,(R u32 Z1492 32),(R (R Z2751 u113 113) u125 125),Z4117⟩,⟨(R u6 Z650 6),Z1775,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z650 6)⟩,⟨(R (R Z974 u52 52) u148 148),(R u57 Z2080 57),Z3689,(R (R Z974 u52 52) u148 148)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1372 u89 89) u123 123),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z4032⟩,⟨Z484,(R u32 Z1541 32),Z2808,Z4153⟩,⟨(R u79 (R u71 Z729 71) 79),Z1852,Z3351,(R u79 (R u71 Z729 71) 79)⟩,⟨Z1039,(R (R Z2192 u44 44) u171 171),Z3905,Z1039⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1394 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4054⟩,⟨(R (R Z550 u44 44) u140 140),(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z550 u44 44) u140 140)⟩,⟨(R u65 Z830 65),(R u6 Z1923 6),Z3412,(R u65 Z830 65)⟩,⟨(R u70 Z1099 70),(R Z2272 u112 112),Z3928,(R u70 Z1099 70)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1450 u61 61) u157 157),Z2682,Z4079⟩,⟨(R (R Z604 u5 5) u15 15),(R u50 Z1710 50),(R u122 (R u121 Z2982 121) 122),(R (R Z604 u5 5) u15 15)⟩,⟨Z903,(R u7 Z1977 7),Z3522,Z903⟩,⟨(R (R (R Z1210 u72 72) u87 87) u96 96),(R u62 Z2335 62),Z3957,(R (R (R Z1210 u72 72) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1322,(R u48 Z2390 48),Z4013⟩,⟨Z442,(R u62 (R u32 Z1497 32) 62),(R u62 Z2755 62),Z4122⟩,⟨(R u70 Z667 70),(R (R Z1795 u67 67) u103 103),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u70 Z667 70)⟩,⟨Z978,Z2122,Z3818,Z978⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1376 32),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z4038⟩,⟨(R Z500 u15 15),Z1552,Z2814,Z4158⟩,⟨Z739,Z1884,Z3372,Z739⟩,⟨(R u6 Z1060 6),(R (R Z2217 u105 105) u123 123),Z3909,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z276 70),Z1405,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4060⟩,⟨Z566,(R Z1661 u161 161),Z2902,Z566⟩,⟨(R u50 Z849 50),(R u70 Z1938 70),Z3422,(R u50 Z849 50)⟩,⟨(R u7 Z1118 7),Z2281,Z3932,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1476 u89 89) u125 125),Z2693,Z4085⟩,⟨Z616,Z1746,(R u122 Z3091 122),Z616⟩,⟨Z916,(R u48 Z2016 48),Z3550,Z916⟩,⟨(R u57 Z1225 57),(R u48 Z2340 48),Z3969,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1346 u59 59) u155 155),Z2399,Z4018⟩,⟨Z450,Z1513,(R u62 Z2767 62),Z4128⟩,⟨(R u70 Z679 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z3313 u96 96) u112 112) u126 126),(R u70 Z679 70)⟩,⟨Z998,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3854,Z998⟩⟩,⟨⟨Z162,Z1384,(R u57 (R u50 Z2497 50) 57),Z4044⟩,⟨(R u79 Z507 79),(R u79 Z1579 79),Z2821,Z4164⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z1901 u69 69) u103 103),Z3378,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1071 6),Z2251,Z3916,(R u6 Z1071 6)⟩⟩,⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z1415,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4067⟩,⟨Z576,Z1693,(R Z2909 u119 119),Z576⟩,⟨(R u50 Z860 50),(R u70 Z1949 70),Z3441,(R u50 Z860 50)⟩,⟨(R u7 Z1127 7),(R (R Z2302 u61 61) u173 173),Z3938,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z386 1),Z1481,Z2703,Z4102⟩,⟨Z625,Z1752,(R u62 Z3178 62),Z625⟩,⟨Z939,Z2049,Z3641,Z939⟩,⟨(R u57 Z1232 57),(R u62 (R u48 Z2345 48) 62),Z3981,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1356,(R u79 Z2427 79),Z4027⟩,⟨Z459,Z1534,Z2782,Z4135⟩,⟨(R u79 (R u71 Z721 71) 79),Z1847,Z3319,(R u79 (R u71 Z721 71) 79)⟩,⟨Z1004,(R Z2165 u105 105),Z3899,Z1004⟩⟩,⟨⟨(R (R Z190 u67 67) u72 72),Z1390,(R u50 Z2548 50),Z4049⟩,⟨Z516,(R u32 Z1599 32),Z2829,Z516⟩,⟨(R u1 Z800 1),(R u6 Z1915 6),Z3385,(R u1 Z800 1)⟩,⟨(R u6 Z1077 6),Z2259,Z3920,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1428,Z2678,Z4073⟩,⟨Z580,(R u50 Z1701 50),(R u57 Z2928 57),Z580⟩,⟨(R Z894 u114 114),(R u7 Z1971 7),Z3491,(R Z894 u114 114)⟩,⟨(R u32 Z1168 32),(R (R Z2328 u105 105) u125 125),Z3947,(R u32 Z1168 32)⟩⟩,⟨⟨Z424,Z1487,(R (R Z2725 u61 61) u181 181),Z4109⟩,⟨(R u6 Z641 6),Z1763,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R u6 Z641 6)⟩,⟨Z952,(R u57 Z2072 57),Z3651,Z952⟩,⟨Z1274,Z2362,Z3991,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1294 u58 58) u154 154),(R u48 Z2385 48),Z4005⟩,⟨Z434,(R u32 Z1493 32),(R (R (R Z2752 u113 113) u119 119) u125 125),Z4118⟩,⟨(R u6 Z651 6),Z1780,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z651 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R u57 Z2081 57),Z3690,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1373 u123 123),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z4033⟩,⟨Z490,(R u32 Z1543 32),Z2811,Z4154⟩,⟨(R u79 (R u71 Z730 71) 79),(R Z1874 u5 5),Z3352,(R u79 (R u71 Z730 71) 79)⟩,⟨Z1048,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3906,Z1048⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1395,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4057⟩,⟨(R (R Z552 u44 44) u140 140),(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z552 u44 44) u140 140)⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1924 6),Z3413,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1103 70),(R Z2275 u112 112),Z3929,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1451 u61 61) u157 157),Z2683,Z4080⟩,⟨(R u79 Z607 79),Z1715,(R (R u122 (R Z2998 u114 114) 122) u126 126),(R u79 Z607 79)⟩,⟨Z905,(R u7 Z1978 7),Z3524,Z905⟩,⟨(R (R (R Z1213 u72 72) u87 87) u96 96),Z2336,Z3959,(R (R (R Z1213 u72 72) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1334,Z2393,Z4015⟩,⟨Z443,(R u62 Z1499 62),(R u62 (R u50 Z2758 50) 62),Z4123⟩,⟨(R u70 Z670 70),Z1799,(R (R (R Z3259 u119 119) u123 123) u125 125),(R u70 Z670 70)⟩,⟨Z982,Z2124,Z3823,Z982⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1379,(R u57 (R u50 Z2490 50) 57),Z4039⟩,⟨(R u79 Z501 79),(R u79 Z1572 79),Z2815,Z4159⟩,⟨(R u32 Z751 32),Z1886,Z3373,(R u32 Z751 32)⟩,⟨(R u6 Z1065 6),(R (R Z2219 u105 105) u123 123),Z3910,(R u6 Z1065 6)⟩⟩,⟨⟨(R u70 Z277 70),Z1409,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4062⟩,⟨Z569,(R u65 Z1673 65),(R Z2906 u119 119),Z569⟩,⟨(R u50 Z854 50),(R u70 Z1940 70),Z3424,(R u50 Z854 50)⟩,⟨(R u7 Z1120 7),(R (R Z2297 u61 61) u173 173),Z3933,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z382 1),(R (R Z1477 u89 89) u125 125),(R Z2694 u114 114),Z4086⟩,⟨(R u79 Z618 79),Z1748,(R u122 Z3092 122),(R u79 Z618 79)⟩,⟨Z921,(R u48 Z2022 48),Z3613,Z921⟩,⟨(R u57 Z1226 57),(R u62 (R u48 Z2341 48) 62),Z3973,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1347 u59 59) u155 155),Z2420,Z4021⟩,⟨Z451,(R Z1528 u96 96),(R u62 Z2768 62),Z4129⟩,⟨(R u79 (R u71 Z714 71) 79),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z3316 u96 96) u112 112) u126 126),(R u79 (R u71 Z714 71) 79)⟩,⟨Z1000,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3866,Z1000⟩⟩,⟨⟨Z163,(R u32 Z1386 32),(R u57 Z2499 57),Z4045⟩,⟨Z510,(R (R Z1582 u87 87) u96 96),Z2823,Z4166⟩,⟨Z792,Z1905,Z3380,Z792⟩,⟨(R u6 Z1073 6),Z2253,Z3917,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1423 u96 96),(R (R Z2644 u113 113) u123 123),Z4068⟩,⟨Z577,(R u50 Z1696 50),(R Z2910 u119 119),Z577⟩,⟨(R u50 Z863 50),(R u7 Z1965 7),Z3443,(R u50 Z863 50)⟩,⟨(R u7 Z1129 7),(R (R Z2323 u105 105) u125 125),Z3939,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z391 u137 137),(R u32 Z1482 32),(R (R Z2721 u61 61) u181 181),Z4104⟩,⟨Z633,Z1754,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z633⟩,⟨(R (R Z945 u67 67) u87 87),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3642,(R (R Z945 u67 67) u87 87)⟩,⟨(R u57 Z1234 57),(R u62 Z2346 62),Z3983,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1365,(R u48 Z2437 48),Z4028⟩,⟨Z474,(R u32 Z1535 32),Z2783,Z4136⟩,⟨(R u79 (R u71 Z723 71) 79),Z1848,Z3320,(R u79 (R u71 Z723 71) 79)⟩,⟨(R Z1025 u5 5),Z2170,Z3901,(R Z1025 u5 5)⟩⟩,⟨⟨(R u6 Z255 6),Z1391,(R u50 Z2560 50),Z4051⟩,⟨(R u79 Z519 79),(R u32 Z1601 32),Z2859,(R u79 Z519 79)⟩,⟨(R u1 Z804 1),(R u6 Z1918 6),Z3386,(R u1 Z804 1)⟩,⟨(R u70 Z1086 70),Z2264,Z3921,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1429,Z2679,Z4074⟩,⟨Z590,Z1704,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z590⟩,⟨Z898,(R u7 Z1973 7),Z3500,Z898⟩,⟨(R u32 Z1181 32),Z2329,Z3949,(R u32 Z1181 32)⟩⟩,⟨⟨Z425,(R u62 Z1488 62),Z2736,Z4112⟩,⟨(R u6 Z644 6),Z1768,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u6 Z644 6)⟩,⟨Z957,(R u57 Z2074 57),Z3661,Z957⟩,⟨Z1275,(R (R Z2381 u112 112) u126 126),Z3993,Z1275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1295 u58 58) u154 154),(R u48 Z2387 48),Z4007⟩,⟨Z437,(R u62 (R u32 Z1494 32) 62),Z2753,Z4119⟩,⟨(R u6 Z653 6),Z1786,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z653 6)⟩,⟨(R (R Z976 u52 52) u148 148),(R u57 Z2083 57),Z3696,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1374 u89 89) u123 123),(R (R (R u48 Z2459 48) u64 64) u176 176),Z4034⟩,⟨(R Z495 u15 15),Z1547,Z2812,Z4155⟩,⟨(R u79 (R u71 Z732 71) 79),(R Z1875 u5 5),Z3353,(R u79 (R u71 Z732 71) 79)⟩,⟨(R (R Z1051 u69 69) u87 87),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3907,(R (R Z1051 u69 69) u87 87)⟩⟩,⟨⟨(R u70 Z274 70),Z1403,Z2594,Z4058⟩,⟨(R (R Z553 u44 44) u140 140),(R u1 Z1644 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z553 u44 44) u140 140)⟩,⟨Z845,(R u6 Z1925 6),Z3415,Z845⟩,⟨(R u7 Z1113 7),Z2276,Z3930,(R u7 Z1113 7)⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1452 u61 61) u157 157),Z2691,Z4081⟩,⟨(R u79 Z609 79),Z1721,Z3052,(R u79 Z609 79)⟩,⟨Z907,(R Z1979 u167 167),Z3545,Z907⟩,⟨(R u57 Z1220 57),(R u62 Z2337 62),Z3961,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1344 u59 59) u155 155),Z2394,Z4016⟩,⟨Z446,(R u62 Z1500 62),(R u50 Z2760 50),Z4126⟩,⟨(R u70 Z676 70),Z1800,(R (R (R Z3263 u119 119) u123 123) u125 125),(R u70 Z676 70)⟩,⟨Z983,Z2126,Z3824,Z983⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1381 32),(R u57 (R u50 Z2493 50) 57),Z4042⟩,⟨Z504,Z1573,Z2817,Z4161⟩,⟨(R u48 (R u32 Z755 32) 48),Z1895,Z3375,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u6 Z1067 6),(R (R Z2220 u105 105) u123 123),Z3911,(R u6 Z1067 6)⟩⟩,⟨⟨(R u70 Z278 70),Z1410,Z2630,Z4063⟩,⟨Z574,(R u65 Z1679 65),(R Z2907 u119 119),Z574⟩,⟨Z856,(R u70 Z1941 70),Z3425,Z856⟩,⟨(R u7 Z1124 7),(R (R Z2299 u61 61) u173 173),Z3934,(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1479 u89 89) u125 125),(R Z2695 u114 114),Z4087⟩,⟨(R u79 Z619 79),Z1749,(R u122 Z3093 122),(R u79 Z619 79)⟩,⟨Z928,(R u48 Z2028 48),Z3632,Z928⟩,⟨(R u57 Z1229 57),(R u48 Z2342 48),Z3977,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨Z35,Z1353,(R u79 Z2421 79),Z4023⟩,⟨Z453,(R (R Z1531 u96 96) u126 126),(R u62 (R u50 Z2770 50) 62),Z4131⟩,⟨(R u79 (R u71 Z717 71) 79),(R (R (R Z1824 u44 44) u52 52) u164 164),Z3317,(R u79 (R u71 Z717 71) 79)⟩,⟨Z1001,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3868,Z1001⟩⟩,⟨⟨Z164,(R u32 Z1387 32),(R u57 Z2503 57),Z4047⟩,⟨(R u79 Z512 79),(R u32 Z1590 32),Z2824,(R u79 Z512 79)⟩,⟨(R u1 Z795 1),(R u6 Z1912 6),Z3382,(R u1 Z795 1)⟩,⟨(R u6 Z1074 6),Z2257,Z3918,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1426 u96 96),(R (R Z2645 u119 119) u123 123),Z4071⟩,⟨Z578,Z1698,(R u57 Z2926 57),Z578⟩,⟨Z866,(R u7 Z1967 7),Z3446,Z866⟩,⟨(R u7 Z1130 7),(R (R Z2325 u105 105) u125 125),Z3943,(R u7 Z1130 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u32 Z1483 32),(R (R Z2722 u61 61) u181 181),Z4107⟩,⟨(R u6 Z635 6),Z1757,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u6 Z635 6)⟩,⟨(R (R Z947 u67 67) u87 87),(R u57 Z2067 57),Z3645,(R (R Z947 u67 67) u87 87)⟩,⟨(R u57 Z1235 57),(R u62 Z2348 62),Z3985,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1370 u89 89) u123 123),(R u48 Z2439 48),Z4029⟩,⟨Z477,(R u32 Z1538 32),(R (R Z2804 u114 114) u126 126),Z4137⟩,⟨(R u79 (R u71 Z726 71) 79),Z1849,Z3321,(R u79 (R u71 Z726 71) 79)⟩,⟨(R Z1027 u5 5),Z2188,Z3903,(R Z1027 u5 5)⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1392 32),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4052⟩,⟨Z527,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2862,Z527⟩,⟨(R u1 Z806 1),(R u6 Z1920 6),Z3388,(R u1 Z806 1)⟩,⟨(R u70 Z1091 70),Z2265,Z3922,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1434,Z2680,Z4076⟩,⟨(R (R Z601 u5 5) u15 15),(R u50 Z1705 50),(R u122 (R u121 Z2975 121) 122),(R (R Z601 u5 5) u15 15)⟩,⟨Z900,(R u7 Z1974 7),Z3501,Z900⟩,⟨Z1186,(R u48 Z2330 48),Z3951,Z1186⟩⟩,⟨⟨Z428,(R u62 Z1490 62),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4113⟩,⟨(R u6 Z647 6),Z1769,Z3211,(R u6 Z647 6)⟩,⟨Z963,(R u57 Z2076 57),Z3663,Z963⟩,⟨(R (R Z1291 u58 58) u154 154),Z2382,Z3995,(R (R Z1291 u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1316 u89 89),(R u48 Z2388 48),Z4009⟩,⟨Z440,(R u62 (R u32 Z1496 32) 62),(R u50 Z2754 50),Z4120⟩,⟨(R Z656 u142 142),(R (R Z1794 u67 67) u103 103),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z656 u142 142)⟩,⟨(R (R Z977 u52 52) u148 148),Z2117,Z3756,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1375,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4037⟩,⟨(R Z496 u15 15),Z1549,Z2813,Z4157⟩,⟨(R u79 Z735 79),(R Z1876 u5 5),Z3355,(R u79 Z735 79)⟩,⟨(R (R Z1053 u69 69) u87 87),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3908,(R (R Z1053 u69 69) u87 87)⟩⟩,⟨⟨(R u70 Z275 70),Z1404,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4059⟩,⟨Z560,(R u1 Z1647 1),Z2896,Z560⟩,⟨Z847,(R u70 Z1935 70),Z3417,Z847⟩,⟨(R u7 Z1116 7),Z2278,Z3931,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1453 u61 61) u157 157),Z2692,Z4084⟩,⟨(R u79 Z610 79),(R Z1745 u114 114),(R u122 Z3090 122),(R u79 Z610 79)⟩,⟨Z913,Z2011,Z3546,Z913⟩,⟨(R u57 Z1223 57),(R u62 Z2339 62),Z3967,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1345 u59 59) u155 155),Z2396,Z4017⟩,⟨Z448,Z1512,(R u62 (R u50 Z2764 50) 62),Z4127⟩,⟨(R u70 Z677 70),Z1806,Z3295,(R u70 Z677 70)⟩,⟨Z986,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3825,Z986⟩⟩,⟨⟨Z161,(R u32 Z1382 32),(R u57 (R u50 Z2496 50) 57),Z4043⟩,⟨(R u79 Z506 79),(R u79 Z1576 79),Z2820,Z4162⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1900 u69 69) u103 103),Z3376,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u6 Z1069 6),(R (R Z2222 u105 105) u123 123),Z3912,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1411,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4066⟩,⟨Z575,(R (R Z1687 u105 105) u113 113),(R Z2908 u119 119),Z575⟩,⟨(R u50 Z858 50),(R u70 Z1947 70),Z3427,(R u50 Z858 50)⟩,⟨(R u7 Z1126 7),(R (R Z2301 u61 61) u173 173),Z3937,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1480 u89 89) u125 125),Z2700,Z4089⟩,⟨(R u79 Z622 79),Z1751,(R u122 Z3094 122),(R u79 Z622 79)⟩,⟨Z933,Z2034,Z3635,Z933⟩,⟨(R u57 Z1231 57),(R u62 (R u48 Z2343 48) 62),Z3979,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1354,(R u79 Z2424 79),Z4026⟩,⟨Z454,(R (R Z1533 u96 96) u126 126),(R u62 (R u50 Z2771 50) 62),Z4134⟩,⟨(R u79 (R u71 Z720 71) 79),(R (R (R Z1825 u44 44) u52 52) u164 164),Z3318,(R u79 (R u71 Z720 71) 79)⟩,⟨Z1003,(R u122 Z2155 122),Z3897,Z1003⟩⟩,⟨⟨Z187,(R u32 Z1388 32),(R u50 Z2547 50),Z4048⟩,⟨(R u79 Z513 79),(R u32 Z1593 32),Z2828,(R u79 Z513 79)⟩,⟨(R u1 Z798 1),(R u6 Z1914 6),Z3384,(R u1 Z798 1)⟩,⟨(R u6 Z1076 6),Z2258,Z3919,(R u6 Z1076 6)⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),(R Z1427 u96 96),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4072⟩,⟨Z579,(R u50 Z1699 50),(R u57 Z2927 57),Z579⟩,⟨Z873,(R u7 Z1968 7),Z3489,Z873⟩,⟨Z1163,(R (R Z2327 u105 105) u125 125),Z3945,Z1163⟩⟩,⟨⟨Z421,(R u62 (R u32 Z1485 32) 62),(R (R Z2724 u61 61) u181 181),Z4108⟩,⟨(R u6 Z638 6),Z1760,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u6 Z638 6)⟩,⟨Z951,(R u57 Z2070 57),Z3647,Z951⟩,⟨Z1269,Z2360,Z3987,Z1269⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1371 u89 89) u123 123),(R u48 Z2450 48),Z4031⟩,⟨Z478,(R u32 Z1539 32),Z2807,Z4139⟩,⟨(R u79 (R u71 Z727 71) 79),Z1851,Z3328,(R u79 (R u71 Z727 71) 79)⟩,⟨(R Z1028 u5 5),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3904,(R Z1028 u5 5)⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1393 32),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4053⟩,⟨Z532,(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z532⟩,⟨(R Z814 u145 145),(R u6 Z1921 6),Z3390,(R Z814 u145 145)⟩,⟨(R u70 Z1097 70),(R Z2270 u112 112),Z3927,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1449 u157 157),Z2681,Z4078⟩,⟨(R (R Z602 u5 5) u15 15),(R u50 Z1707 50),(R u122 (R u121 Z2976 121) 122),(R (R Z602 u5 5) u15 15)⟩,⟨Z902,(R u7 Z1976 7),Z3517,Z902⟩,⟨Z1202,(R u62 (R u48 Z2332 48) 62),Z3955,Z1202⟩⟩,⟨⟨Z431,(R u62 Z1491 62),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4114⟩,⟨(R u6 Z648 6),Z1774,Z3231,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R u57 Z2078 57),Z3670,(R (R Z973 u52 52) u148 148)⟩,⟨(R (R Z1292 u58 58) u154 154),(R u48 Z2383 48),Z3997,(R (R Z1292 u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
