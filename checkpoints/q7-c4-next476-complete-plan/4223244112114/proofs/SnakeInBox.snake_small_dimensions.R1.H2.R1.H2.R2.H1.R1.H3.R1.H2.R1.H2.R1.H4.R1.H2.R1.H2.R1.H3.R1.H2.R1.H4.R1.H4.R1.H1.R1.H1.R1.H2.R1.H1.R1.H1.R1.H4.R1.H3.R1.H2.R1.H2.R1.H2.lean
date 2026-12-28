import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 548883) (lf 1053937981860438178) (lf 1712209) (lf 3277077)) (node (lf 1187857) (lf 101167217803412) (lf 14899962058) (lf 1884165)) (node (lf 7969822190145161576584) (lf 1135012671697289372) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 8265006124671490523280) (lf 12027628456416746422278) (lf 9445818464107210014896) (lf 15436824666))) (node (node (lf 565253) (lf 4228243499) (lf 8855378520966094717072) (lf 3260715)) (node (lf 10403111059) (lf 8120639529) (lf 6510338139) (lf 12080701492)) (node (lf 6241361941) (lf 106115691405487) (lf 1925227) (lf 128654135607336)) (node (lf 3557138469) (lf 128107132035269) (lf 1153058409375531192) (lf 16913350762))) (node (node (lf 79791760533807327459983364) (lf 62126769446957) (lf 50583239688212) (lf 3178833)) (node (lf 99516339658901) (lf 106115288604825) (lf 123160269275294) (lf 16643981319)) (node (lf 6375596055) (lf 9445602264933327044768) (lf 1135039063399416012) (lf 109963645616186)) (node (lf 127005338427555) (lf 120410416439491) (lf 141303956250817) (lf 127005338427555))) (node (node (lf 1679533) (lf 3557187619) (lf 136903762026697) (lf 1089553)) (node (lf 1253401) (lf 12953542829) (lf 1153045214564843680) (lf 14228267092)) (node (lf 53328528777241) (lf 5167980613) (lf 132507192058063) (lf 136352327729216)) (node (lf 8560081976655523119240) (lf 1062963875027697860) (lf 3178761) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 11611234469) (lf 62127843418185) (lf 3211553)) (node (lf 663569) (lf 30789681332246) (lf 122060489179290) (lf 16107044869)) (node (lf 10404224882845128286226) (lf 35738356244511) (lf 136904835915977) (lf 123155503644696)) (node (lf 2886000675) (lf 927851487757353094) (lf 9445818463007429755056) (lf 16913219674))) (node (node (lf 1613957) (lf 7449600047) (lf 5704933443) (lf 3211569)) (node (lf 46730922074131) (lf 66524816023605) (lf 6510338079) (lf 12886007872)) (node (lf 10805813397) (lf 35738356162593) (lf 131407546245323) (lf 102266661453876)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 901214) (lf 99517413531813))) (node (node (lf 7379382255801213173892) (lf 91882494649641645356941328) (lf 14497259668) (lf 3277149)) (node (lf 6641530511650192507012) (lf 864792845361676440) (lf 53332622934048) (lf 10200743953)) (node (lf 10805829783) (lf 6644359235) (lf 1135039063399170220) (lf 15436562490)) (node (lf 1384489) (lf 1679437) (lf 1157563659344150720) (lf 1384489))) (node (node (lf 647185) (lf 417811) (lf 123709622395033) (lf 12080021509)) (node (lf 252215324504653832) (lf 12550840477) (lf 811043) (lf 15033573472)) (node (lf 87046200935750735069642768) (lf 112713432342723) (lf 1080995317913600174) (lf 128656283091016)) (node (lf 1400875) (lf 6375989323) (lf 3195149) (lf 1400875)))) (node (node (node (lf 1335443) (lf 1450157) (lf 123709085573321) (lf 3195173)) (node (lf 1712273) (lf 4362543157) (lf 51133398294605) (lf 2064389)) (node (lf 120409073868947) (lf 532543) (lf 136905372803241) (lf 16912678936)) (node (lf 1351717) (lf 44535120453701) (lf 6577340466) (lf 136354475212896))) (node (node (lf 319495) (lf 16040452267) (lf 679955) (lf 3178821)) (node (lf 46732801155093) (lf 66524816023593) (lf 6376087631) (lf 15033171975)) (node (lf 2214846491) (lf 35738289045536) (lf 130857655943338) (lf 119858847760436)) (node (lf 810742502202318980) (lf 1663051) (lf 7382745150) (lf 810742502202318980))) (node (node (lf 630801) (lf 132504104607919) (lf 6375923735) (lf 3309935)) (node (lf 1677910035) (lf 34638576115739) (lf 123710025179297) (lf 12080021521)) (node (lf 14966579355) (lf 111063963566275) (lf 7584211023) (lf 16912957498)) (node (lf 252224121671548936) (lf 6241755205) (lf 3195139) (lf 252224121671548936))) (node (node (lf 1695889) (lf 29140480991253) (lf 1117015867454554264) (lf 12885991488)) (node (lf 119307817394327) (lf 12953493677) (lf 802852) (lf 15704662122)) (node (lf 123705863954585) (lf 918844288368394372) (lf 7584202832) (lf 119860995244116)) (node (lf 129204361732267) (lf 7449862223) (lf 3326221) (lf 129204361732267)))) (node (node (node (lf 1089541) (lf 3288719403) (lf 132505178579145) (lf 3227943)) (node (lf 3422724115) (lf 4362543145) (lf 12839366271999406669852) (lf 10201653272)) (node (lf 1946378261) (lf 4228341807) (lf 1117024664621465768) (lf 116559507521576)) (node (lf 3557072931) (lf 43985364631560) (lf 17249018089) (lf 16644882552))) (node (node (lf 1368199) (lf 8781505959783715651750) (lf 51132995510293) (lf 3195211)) (node (lf 99516071190675) (lf 136902151184565) (lf 123710025195727) (lf 15704342535)) (node (lf 2080595991) (lf 17248559289) (lf 139104127639757) (lf 131953475846196)) (node (lf 10846892702916925472774) (lf 120410416455883) (lf 141304224686305) (lf 10846892702916925472774))) (node (node (lf 1417361) (lf 7084346957107568115856) (lf 6308806678) (lf 3219847)) (node (lf 253975) (lf 12819325083) (lf 141302345375905) (lf 12885426193)) (node (lf 1318945) (lf 46734412128323) (lf 13503521126143666798638) (lf 123158187999296)) (node (lf 101716705222793) (lf 15906480331) (lf 3260675) (lf 101716705222793))) (node (node (lf 1433759) (lf 29140413874196) (lf 423388948615282762) (lf 14630469637)) (node (lf 6789122479188201341064) (lf 16980123805) (lf 16040927463) (lf 16644186232)) (node (lf 123708011454621) (lf 1630279) (lf 141303419363561) (lf 131955623329876)) (node (lf 129204361715875) (lf 16040714443) (lf 3260687) (lf 129204361715875))))) (node (node (node (node (lf 9518817198302440767492) (lf 1053944579064430763) (lf 62127843434573) (lf 3195163)) (node (lf 139273) (lf 4228276247) (lf 14899962010) (lf 1884293)) (node (lf 7969822190145161560200) (lf 1135012671294636188) (lf 136905372803303) (lf 102264782405656)) (node (lf 2617548835) (lf 113812943986883) (lf 8892402629997261095088) (lf 128657491050586))) (node (node (lf 1122437) (lf 7449468971) (lf 8855446076609906966672) (lf 3309867)) (node (lf 84672462880915) (lf 8120639513) (lf 6510338139) (lf 12482723847)) (node (lf 10805813403) (lf 106115691405471) (lf 60480320979018) (lf 131952670539816)) (node (lf 88253503491431971867082756) (lf 128107668906181) (lf 17249050861) (lf 136355548954736))) (node (node (lf 79791760605864921497911300) (lf 62126769446953) (lf 119311307415701) (lf 3178845)) (node (lf 117108525703317) (lf 136902151184553) (lf 122610177917086) (lf 16644104312)) (node (lf 6375858207) (lf 4765294659) (lf 1135039063399415980) (lf 116560715481146)) (node (lf 1035920284480454790) (lf 129207314800843) (lf 141303956119745) (lf 1035920284480454790))) (node (node (lf 918828892453732484) (lf 3557187603) (lf 119311307448473) (lf 10201636888)) (node (lf 18143619768341) (lf 12953542813) (lf 1153045214162190496) (lf 14630469649)) (node (lf 53330676293661) (lf 5704851525) (lf 132507192058031) (lf 16913006656)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 3211529) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 1417387) (lf 62128917192777) (lf 3244321)) (node (lf 1187977) (lf 34088618868758) (lf 53332555817045) (lf 16107217008)) (node (lf 10404368998033204142098) (lf 4362592315) (lf 136904835915945) (lf 15436283928)) (node (lf 11208532131) (lf 1035937878814244998) (lf 811091) (lf 15436873824))) (node (node (lf 1105927) (lf 11879702695) (lf 5704933395) (lf 3244337)) (node (lf 46732801122323) (lf 31339638497305) (lf 6510338127) (lf 13422878792)) (node (lf 1319069) (lf 292768064398032928) (lf 130857723322570) (lf 105565196386356)) (node (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 901182) (lf 6641602578041397330052))) (node (node (lf 7379454313395251101828) (lf 132503030849709) (lf 14295793812) (lf 3342685)) (node (lf 7822230220957683957892) (lf 1116998273120764072) (lf 53332622835744) (lf 10201735192)) (node (lf 14966595743) (lf 13356277955) (lf 1957999) (lf 128655343566906)) (node (lf 26940786663461) (lf 5167996997) (lf 1157561459784024256) (lf 26940786663461))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 136904298930329) (lf 12080685108)) (node (lf 252219172996694024) (lf 16980074677) (lf 7181459523) (lf 1884177)) (node (lf 87046201075363972919820304) (lf 117111478853827) (lf 1080995317645164718) (lf 131954818023496)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 3244301) (lf 10994520702001000833058)))) (node (node (node (lf 1597587) (lf 1417381) (lf 132505178595529) (lf 3227941)) (node (lf 1204243) (lf 3825639465) (lf 51133398294557) (lf 2064517)) (node (lf 837756402579759250) (lf 4362592303) (lf 132506789159081) (lf 98967321215016)) (node (lf 29139809902627) (lf 40136939708425) (lf 2040039) (lf 16913268832))) (node (node (lf 581639) (lf 12819226791) (lf 6107586627) (lf 3227975)) (node (lf 46732801187861) (lf 66524816023577) (lf 6376087583) (lf 15033491552)) (node (lf 2214846487) (lf 292768064398032928) (lf 139104396091627) (lf 123157382692916)) (node (lf 1368103) (lf 12175256455500821782594) (lf 141304224751857) (lf 1368103))) (node (node (lf 630789) (lf 106114751766697) (lf 6308905030) (lf 3342703)) (node (lf 2080579607) (lf 34088820293674) (lf 141302345490641) (lf 12080783412)) (node (lf 14966579351) (lf 1613893) (lf 7584210991) (lf 109964048269376)) (node (lf 252227970163572744) (lf 414375151351185476) (lf 3219847) (lf 252227970163572744))) (node (node (lf 1302663) (lf 30789882757156) (lf 1117012018828214424) (lf 13422862408)) (node (lf 119307280490633) (lf 12953493661) (lf 6577225764) (lf 16107044881)) (node (lf 123708011454623) (lf 954873085387358340) (lf 7584202800) (lf 123159530176596)) (node (lf 129204227498147) (lf 14027448523) (lf 3162383) (lf 129204227498147)))) (node (node (node (lf 73733) (lf 3288719399) (lf 132506252353741) (lf 3309863)) (node (lf 1812127763) (lf 4362543129) (lf 12839366271999406604316) (lf 11274616839)) (node (lf 6241361947) (lf 4228341791) (lf 1080992019110232232) (lf 119858042454056)) (node (lf 29140078370853) (lf 43985364615176) (lf 17249018073) (lf 2064614))) (node (node (lf 1630343) (lf 1450033) (lf 50583239802948) (lf 3244363)) (node (lf 117108257235091) (lf 101716973658265) (lf 123710025195679) (lf 15704580202)) (node (lf 4228112411) (lf 12953460897) (lf 139104127639725) (lf 136351522422836)) (node (lf 96218610196643) (lf 120410282221763) (lf 141304224686273) (lf 96218610196643))) (node (node (lf 1679505) (lf 8855301943827497320592) (lf 123709622493385) (lf 1105925)) (node (lf 87421443301523) (lf 12550758555) (lf 1153045214564909264) (lf 12886089792)) (node (lf 35736342749209) (lf 5167947843) (lf 132507192090855) (lf 15436611648)) (node (lf 128104984289417) (lf 14027432133) (lf 3293443) (lf 128104984289417))) (node (node (lf 1695903) (lf 30789882642452) (lf 423388948615282714) (lf 14630821978)) (node (lf 7969714099905612644488) (lf 16980025517) (lf 15638257831) (lf 2064401)) (node (lf 123708011454617) (lf 4899528771) (lf 132507192074449) (lf 136353669906516)) (node (lf 129205167055019) (lf 14966972615) (lf 3293455) (lf 129205167055019))))) (node (node (node (node (lf 1204357) (lf 3020251173) (lf 53331750412361) (lf 3277083)) (node (lf 270353) (lf 34088618967078) (lf 122060489179290) (lf 15704342533)) (node (lf 1269787) (lf 1564735) (lf 132506789404873) (lf 105563317338136)) (node (lf 2885984291) (lf 127007083520195) (lf 9445818464107209818288) (lf 131956025983066))) (node (node (lf 1220741) (lf 4228243495) (lf 696403) (lf 3326251)) (node (lf 1220629) (lf 35737953542185) (lf 6510338127) (lf 12483354682)) (node (lf 10537361557) (lf 105015844126878) (lf 60480320978986) (lf 136350717116456)) (node (lf 99517145063587) (lf 8560262142083443769540) (lf 17181941996) (lf 16913399920))) (node (node (lf 110512261243017) (lf 91880723694654925561987088) (lf 14497259716) (lf 3195229)) (node (lf 117110136316053) (lf 136902151184537) (lf 1843297) (lf 2064391)) (node (lf 3468267126628559306774) (lf 5033730115) (lf 1080994218401956012) (lf 119859250413626)) (node (lf 1035923583082487942) (lf 129207314768067) (lf 141303419248833) (lf 1035923583082487942))) (node (node (lf 253969) (lf 483379) (lf 136903762026649) (lf 11274616837)) (node (lf 31338296188949) (lf 16980123835) (lf 876643) (lf 14630920282)) (node (lf 53330676293657) (lf 5704884293) (lf 131407411994831) (lf 123158724870216)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 3227913) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 15906218155) (lf 101553310987325458780586000) (lf 3277089)) (node (lf 1319057) (lf 34088216215574) (lf 53332555817037) (lf 16643981317)) (node (lf 120409073885339) (lf 4362592303) (lf 128108608430249) (lf 128653061865496)) (node (lf 11476967587) (lf 1035941177349128326) (lf 811059) (lf 128657893703776))) (node (node (lf 73735) (lf 12819243183) (lf 745555) (lf 3309873)) (node (lf 29139004497941) (lf 66524279119913) (lf 6510338079) (lf 14228185172)) (node (lf 1286293) (lf 35738289111088) (lf 130857723322538) (lf 109963242962996)) (node (lf 774711505958748292) (lf 8560262142083443769480) (lf 770110) (lf 774711505958748292))) (node (node (lf 237585) (lf 106114751783081) (lf 118761551593620) (lf 3318163)) (node (lf 1237015) (lf 1116998273120665752) (lf 53332488618016) (lf 11274616849)) (node (lf 10671579287) (lf 13624713411) (lf 7584211051) (lf 131953878499386)) (node (lf 26940786663433) (lf 5436448837) (lf 3162371) (lf 26940786663433))) (node (node (lf 1302673) (lf 3959840787) (lf 136903761928345) (lf 12483338298)) (node (lf 252219172996677640) (lf 16980074669) (lf 6644342821) (lf 1884305)) (node (lf 123705863954589) (lf 117111747289283) (lf 1974385) (lf 136352864600136)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 3260685) (lf 10994736874783114616866)))) (node (node (node (lf 1597603) (lf 15906218149) (lf 132506252353743) (lf 3162407)) (node (lf 1543675923) (lf 3825639449) (lf 53332555767885) (lf 1187847)) (node (lf 1286173) (lf 4362592287) (lf 136904835670185) (lf 102265856147496)) (node (lf 2751766563) (lf 43985364631620) (lf 2031846) (lf 15705358442))) (node (node (lf 1122439) (lf 16040452263) (lf 1744981) (lf 3342663)) (node (lf 83417800140907063963435012) (lf 66524279021593) (lf 778319) (lf 1884167)) (node (lf 4228128799) (lf 35737886392352) (lf 132507057873101) (lf 15436513332)) (node (lf 2751782947) (lf 12175328513094859710530) (lf 141304224751841) (lf 2751782947))) (node (node (lf 630829) (lf 132503030833321) (lf 6308904982) (lf 3252619)) (node (lf 204823) (lf 34088820293658) (lf 123710025113761) (lf 12482723857)) (node (lf 14966841503) (lf 46734143692867) (lf 7449960527) (lf 116561118134336)) (node (lf 97318121824421) (lf 14027432139) (lf 3227907) (lf 97318121824421))) (node (node (lf 1433735) (lf 30789882757140) (lf 1117015867454455960) (lf 14227767301)) (node (lf 119309428007061) (lf 16980123829) (lf 6577225764) (lf 16107315312)) (node (lf 106113677893785) (lf 954875284410613892) (lf 62129789599792) (lf 15436775508)) (node (lf 129205167038635) (lf 14966989007) (lf 3211535) (lf 129205167038635)))) (node (node (node (lf 172037) (lf 4228259887) (lf 132506252353737) (lf 3162411)) (node (lf 10134659219) (lf 8120705081) (lf 12839352759550854397980) (lf 11275395112)) (node (lf 2214830101) (lf 516143) (lf 1117020816129196200) (lf 123156577386536)) (node (lf 3020234789) (lf 119311039013063) (lf 16712016089) (lf 131957099724906))) (node (node (lf 40134926082057) (lf 62126769446959) (lf 50583239802900) (lf 3293515)) (node (lf 117108525670547) (lf 136901614280873) (lf 123160269373646) (lf 16107044871)) (node (lf 6375596059) (lf 17248559281) (lf 139104396091597) (lf 16912908340)) (node (lf 127004935774371) (lf 129206375243971) (lf 141304224555201) (lf 127004935774371))) (node (node (lf 1417373) (lf 434227) (lf 136904298930389) (lf 1089543)) (node (lf 83573018345606) (lf 104466155389082) (lf 1013431976446263456) (lf 13422362641)) (node (lf 53330676293663) (lf 5704818755) (lf 132507192090831) (lf 128655746220096)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 3318163) (lf 6789194545579406164104))) (node (node (lf 1695919) (lf 12416622741) (lf 423388398255423514) (lf 15033171973)) (node (lf 7969822190145161576596) (lf 16980025501) (lf 16040911015) (lf 2064529)) (node (lf 7084274890716363292816) (lf 5302198343) (lf 141303419314353) (lf 16913170516)) (node (lf 129205167022243) (lf 16040845519) (lf 3326223) (lf 129205167022243))))) (node (node (node (node (lf 1335429) (lf 3288703013) (lf 53331750395977) (lf 3178785)) (node (lf 401425) (lf 34088618967062) (lf 14698496154) (lf 15704563818)) (node (lf 17044376608787) (lf 4362592315) (lf 132506789404841) (lf 116558433779736)) (node (lf 3422855203) (lf 127007486189767) (lf 9445818464106941382832) (lf 136354072559706))) (node (node (lf 1351813) (lf 7449468967) (lf 6107603027) (lf 3178801)) (node (lf 29138736029715) (lf 35737953542169) (lf 794719) (lf 12885426183)) (node (lf 1286299) (lf 1581121) (lf 58830449360938) (lf 16912810024)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 7449862207) (lf 16913465464))) (node (node (lf 6198790635083801870468) (lf 91882494582086001678942224) (lf 118761551593620) (lf 3244381)) (node (lf 117110136348821) (lf 136901614182553) (lf 53332622934096) (lf 2064519)) (node (lf 10805829787) (lf 5033746499) (lf 1135037413930401964) (lf 123157785346106)) (node (lf 1035923583015338118) (lf 1053955576194228418) (lf 1157563659344281824) (lf 1035923583015338118))) (node (node (lf 385041) (lf 417827) (lf 136904298930377) (lf 11275378728)) (node (lf 252219172996694036) (lf 12550840493) (lf 811075) (lf 15033171985)) (node (lf 87045020344130017658339344) (lf 97926090784102505085681668) (lf 131407411994799) (lf 15436677192)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 3178765) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 114912858317001) (lf 3178789)) (node (lf 1450129) (lf 1515577) (lf 53332555816989) (lf 16644087928)) (node (lf 120409073901723) (lf 4362592287) (lf 136905372803273) (lf 136349643374616)) (node (lf 93469629776035) (lf 1646665) (lf 679987) (lf 131956428636256))) (node (node (lf 188423) (lf 12819226795) (lf 680003) (lf 3350935)) (node (lf 46731190542357) (lf 66524279119897) (lf 778331) (lf 14630838362)) (node (lf 1302559) (lf 35738289111072) (lf 129758144315562) (lf 116560312827956)) (node (lf 810742502000967812) (lf 8560262142083443753096) (lf 7382745150) (lf 810742502000967812))) (node (node (lf 368657) (lf 132503030849705) (lf 6376022039) (lf 3285391)) (node (lf 1677910035) (lf 1531963) (lf 141302345490649) (lf 11275477032)) (node (lf 12819095707) (lf 13624729795) (lf 62129856929871) (lf 136351925076026)) (node (lf 26940786647049) (lf 6241787981) (lf 3187075) (lf 26940786647049))) (node (node (lf 1433745) (lf 1482805) (lf 1117015867454554312) (lf 12885426181)) (node (lf 119307280507029) (lf 16980074653) (lf 802884) (lf 15704342545)) (node (lf 106113677910169) (lf 117111747322053) (lf 62129856716849) (lf 16913072200)) (node (lf 102816082665643) (lf 7449731143) (lf 3293453) (lf 102816082665643)))) (node (node (node (lf 873787397950718084) (lf 1941677) (lf 123709085556937) (lf 3211559)) (node (lf 1812111379) (lf 8120639541) (lf 53332555767837) (lf 1105937)) (node (lf 2214830107) (lf 516155) (lf 1117024664621465800) (lf 105564391079976)) (node (lf 29140078338083) (lf 40136872591368) (lf 2039929) (lf 16108011632))) (node (node (lf 1237127) (lf 16040583343) (lf 46734814781461) (lf 3162443)) (node (lf 83418980840616371454885892) (lf 106115288703145) (lf 778271) (lf 1884295)) (node (lf 6375612447) (lf 106115691323553) (lf 132507057873069) (lf 128654940913716)) (node (lf 3154452519) (lf 12175328519692063694914) (lf 141304224751809) (lf 3154452519))) (node (node (lf 9887797121271134814212) (lf 132504104607913) (lf 5503500310) (lf 3187075)) (node (lf 188435) (lf 279255615845777434) (lf 141302345490593) (lf 12483436602)) (node (lf 8191210140627843104918) (lf 4899512387) (lf 7449960495) (lf 119859653066816)) (node (lf 128104984289445) (lf 13758980293) (lf 3252619) (lf 128104984289445))) (node (node (lf 1695879) (lf 252230719546621972) (lf 1794139) (lf 14228168788)) (node (lf 101715631349897) (lf 16980123821) (lf 557092) (lf 16643981329)) (node (lf 123705863938201) (lf 954875284611965060) (lf 7583957040) (lf 128657088397396)) (node (lf 102816082649251) (lf 14966972619) (lf 3244303) (lf 102816082649251)))) (node (node (node (lf 303109) (lf 7449485359) (lf 8265082710607389065360) (lf 3195179)) (node (lf 10403094675) (lf 3825541145) (lf 1826911) (lf 12080021511)) (node (lf 6241394717) (lf 516127) (lf 1117024664621220008) (lf 15436415016)) (node (lf 3557105701) (lf 119311039013061) (lf 16711884985) (lf 136355146301546))) (node (node (lf 79790579942186610048679940) (lf 35737416605737) (lf 46734747664404) (lf 3342667)) (node (lf 117110136283283) (lf 136901614280857) (lf 123160269373598) (lf 16107233392)) (node (lf 4228112407) (lf 17248559265) (lf 139104396091565) (lf 105565599039546)) (node (lf 127005338443943) (lf 129207314784459) (lf 141303956250849) (lf 127005338443943))) (node (node (lf 1679517) (lf 3959857203) (lf 123709622493337) (lf 1187845)) (node (lf 86871553228934) (lf 12953542837) (lf 1153045214564909216) (lf 13422960712)) (node (lf 35736342732825) (lf 46734412161093) (lf 132507192090799) (lf 131954281152576)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 3350935) (lf 8560118009301034123428))) (node (node (lf 927837191354318982) (lf 12148056213) (lf 122610245001371) (lf 15033475168)) (node (lf 7969822186296669536392) (lf 864793395117523100) (lf 15503777959) (lf 92369177608216)) (node (lf 8265006124671624773776) (lf 5302181955) (lf 132506789224625) (lf 123159932829786)) (node (lf 837765199746654370) (lf 8781650092566125297862) (lf 3178773) (lf 837765199746654370))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x494089806d00c5 0x1caa3d4c025013e 0x1aa3d5c297053a 0x19642fa47ad8bea) (w 0x1ebe001806b0ba2 0x16aa1e0c3c106a1 0x14e403147b1862e 0x195c2f347b38a76)) (q (w 0x1ede02b85cd0f6b 0x173400147b98006 0x1ef62e780ab0f77 0x15c2f4c5d30bd1) (w 0x63a3e0c5f50f7f 0xf6403142338466 0x1f0e2968531042e 0x1eda3e2c2ef0f65))) (q (q (w 0xa1a3dbc0030342 0x44424147c781aa 0x1f2e1ec85a48f93 0x14923e6c4e50a45) (w 0x7f429847cf89ca 0x18dc32b86308fa3 0x174427380028c63 0xd8c27947d38ba6)) (q (w 0x181432786208fab 0x1f5e213843e8c43 0x9da319c6550c65 0x18623ecc01f003a) (w 0xbdc03147db8caa 0x1f7625185ac85ef 0x1f5a3efc49f0b59 0x11123ebc021003a)))) (q (q (q (w 0x109421f47e186da 0x1f96010801d0fc7 0x16a23f3c2570681 0xfbc2d447e98aa2) (w 0x129c2d647eb88a6 0x180e32c86028fdb 0x17d6035810b0bea 0x1fbe2d683f10b55)) (q (w 0x18a3f8c36f0889 0xf9c2d447f38a7e 0x1fde3f286748feb 0xb723f9c53d0fe5) (w 0x97413b47f98222 0x1ff62c7843e8ff7 0x17f23ffc40b0995 0x1fd22fec06b0bbe))) (q (q (w 0x743fd47f587ca 0xc442d647fb803e 0x1a02401c4a71003 0x16aa402c68d0b26) (w 0xc5c3f648078622 0x202e2a585a89013 0x4023fdc2970ff5 0x18a406c2c102f6)) (q (w 0x169429f853d05f2 0xbde17c82f6901f 0xdd2407c5bb101d 0x18da408c34d07ae) (w 0x193432846378cae 0x194603585590bf6 0x9d2409c36309dd 0x173c3dd48158162))))) (q (q (q (q (w 0x205e11181ea8f77 0x206621280b10879 0x9ca40dc5e700ad 0x207e154881d84be) (w 0x9d2410c0b10fc5 0x9741434823815a 0x209e2058570904b 0x2da414c0d50511)) (q (w 0x173c36d815f0bfe 0x173415b80e901d6 0x115c00186d30726 0x163c0c3826904ba) (w 0x1b2c1ab80d50512 0x197c22d845f0dbe 0x2de370828f0d2a 0xd1429188170a4d))) (q (q (w 0x173c2e6861d0006 0x99413481a30c1e 0x177c31f4187830e 0x12ac25186250766) (w 0x8840f583450796 0x16ac3d88205030a 0xade29285230b52 0x161c2dd88030db5)) (q (w 0x23c37e82b70a96 0xade37884e50122 0xde421280d508ad 0x1b7c23483a90d96) (w 0x1ba405bc0b706c6 0x7840f381b3056e 0x244047808b0a0e 0xade0c886ed06a6)))) (q (q (q (w 0x7840f381b3016d 0x644048808f0116 0x177430d40b786a6 0xc11285db0372) (w 0x197c2c78431050e 0x1ed430a45258d2a 0x87c08e81b900ae 0x15c407480eb040e)) (q (w 0x115c1c883930aee 0x197c04081830a4a 0x15da1c9c0d50d2a 0x115c0c38391040e) (w 0xe4c144858f04ba 0x117c36582a301aa 0x204c1b083570dc2 0x197c05b850d0dbe))) (q (q (w 0x1bb40e484e50d2a 0x1b4c17a86fc816f 0xa2414e82970db6 0x129c22a43918b1e) (w 0x1b6a1c8c6e90722 0x1b4c10382df065a 0x97414181870dae 0x72434a865f04ca)) (q (w 0x31413a86d2830f 0x1434052846f0727 0x23404581e701f2 0x1f040354525811e) (w 0xb0418886da8a4f 0x13940c382850a4a 0x35436580cd0b2e 0x11ba0c3c1910722)))))) (q (q (q (q (q (w 0x3e4369850d018a 0x61c147829703ce 0xe4406680d50d96 0x644047808d0116) (w 0xc3c0a241878b2e 0x58c06b81070952 0x17dc02b800300d6 0x174c2eb85e70ba2)) (q (w 0x185430b86190b9e 0x81c10f854f0372 0xb042bb85710db6 0x11d41b083570816) (w 0x7840ee850d0dbe 0x2040c381b30306 0x1a5432f808f0116 0x165c37681c90322))) (q (q (w 0x174205bc0b70dd2 0x2b407341078cb2 0x2dc37a414582be 0x13ba05bc6f1056e) (w 0xade378818789ca 0xc4414240b7816e 0x149612e88288723 0xaf416386d30d96)) (q (w 0x7840f381b3051e 0x1bb405b86f90a16 0x2de0c8808f0116 0xa7c285c0d501d5) (w 0x179c02b81610d96 0x10c400185cd0b9e 0x1ba434a865f0102 0x58623286cb08ba)))) (q (q (q (w 0xbac36b82650b21 0x13940b0829f8dfa 0x1b4c0ca819d0de2 0xf41ab8361033e) (w 0xd8c37084650d96 0x16920b0c0b70d9e 0x2bc3dc45d18b66 0x1a5432f80810152)) (q (w 0xc13485908ba7 0x15c2f385cf0b9a 0x10942e9843d092e 0x1ba4365836506ba) (w 0x1184233846d0dc2 0x197c04081610dbe 0x67437884e50d2a 0x58605b86cf032a))) (q (q (w 0xada0cac0a50501 0x73c076416182c2 0x73e15a8165066a 0xade272836509dd) (w 0x65417a81cf0db5 0x73e1a9844a832b 0x13943708425053d 0x2dc367819f0da6)) (q (w 0x314140429f8de2 0x6560c881948b9b 0xa0405280d501d1 0x1ba422d86df007a) (w 0x173436582b5032a 0x1bf40c8819f0da6 0x58437c80b70d9e 0xdec1cb4161853e))))) (q (q (q (q (w 0x73c277419586ae 0x1b4c14f816104fa 0x139405b86cf033e 0x102c2bb40b78de2) (w 0x73e132828682c3 0x153414fc4a70b51 0x173e27284f08b9b 0x1f722e9c4250879)) (q (w 0x15342d445d78616 0x177e21285908bbb 0x13c22f3c5930dd9 0x16b22ffc4e5016e) (w 0x109421d460f860a 0x18661b1843a8c2b 0x115230ec2430ae5 0x1394409462581aa))) (q (q (w 0x1bb621284548c7f 0x16423dac19f04ed 0x14ac37847c184ba 0x67c13948178a9a) (w 0x20ae20584c69053 0x1612416c0b104ed 0x974139482f9016 0x20ce2b5852a9063)) (q (w 0x13ba41ac0cd050d 0x644279483786a6 0x20ee18b85ac9073 0x1bc22fbc5f700d5) (w 0xc2c2d545ff8bfe 0x20f62a585aa8de3 0x205a41fc54b0a55 0xd8c1ca48178a96)))) (q (q (q (w 0x14b2421c40b1083 0xa5c14348458a96 0x11441cc484784ba 0x212e12185769093) (w 0x213601280290895 0x213e012812d0fe5 0x17ca1e3c34d078d 0x97c2c845f38cae)) (q (w 0x214609384868caf 0xbfa429c4e50f29 0xc1c14248558422 0xf7420f485784ca) (w 0xf8e1f18452883f 0x1d1c121830b0659 0x16b242cc71d0f1e 0x217618f885b896e))) (q (q (w 0x18a22cc0d508b1 0x120410b81270f96 0x1742a2485f8906 0xc5c16a486180be) (w 0x1842a1486384ca 0x49c3e145418a82 0x14d4295454385ba 0x171420e858690cb)) (q (w 0x21a6216877090cf 0x402435c4a30b51 0x3e2436c04508da 0x494065486f808a) (w 0x11b42d04871813e 0x86c14248738a2a 0x17a43144875843a 0xa2f4c24500ae))))))) (q (q (q (q (q (q (w 0xf742c34107820e 0x10b422948778b02 0x19342f74879895e 0x12b42d645ef80ae) (w 0xa1243ec31f10f7 0x1aa43fc229044e 0x81c13945f38be6 0x14d429b80629103)) (q (w 0x220e20d84e08a6f 0x40a0f7c1ef0471 0xa543e34885808a 0x22261e183fe910f) (w 0x222e1e185650a55 0x138426d817b08e5 0x223e2a685aa911b 0x13c2448c0450201))) (q (q (w 0x224e2c682670346 0xf1a408c0291021 0x9443843c787ae 0x6ae01381aa90e3) (w 0x6ba0d6c0270359 0xa41bb41af804e 0xdc6014837086ef 0x71a1bac02906e9)) (q (w 0xe40e141c78072 0x5fe046817e8387 0x96a0d8c0270361 0xdc06f425b811e) (w 0x71601c81c481bf 0x12206ec03701b9 0x2340c04049806a 0x11e01a80468303)))) (q (q (q (w 0x9620bec08d02f9 0x940654259811e 0x32601280c88197 0x108a210c0910841) (w 0xd402544238122 0xdce01483728097 0xe221c5c03b0715 0xec1c643898076)) (q (w 0x107e048841e871b 0x10a05ac01d0169 0x6c01f40438036 0x6e00d8040807f) (w 0xd9a020c0890819 0xcc1c043678042 0x6e601881b88703 0x9120d1c01f0345))) (q (q (w 0x2140b44245810e 0x5ae042816a82d3 0x9220b3c08502cd 0x21c1234249810e) (w 0x1036163886c848f 0x512436c2c710e5 0x17540014145854e 0x17662ec80028bab)) (q (w 0x15a001c5db0005 0x17ac02b45db8bda 0x15e2f880568bd7 0x1aa2f6c5f900d5) (w 0x1964308406b8bf6 0x17e632c861e8be3 0x19122fdc6590c71 0x19542f246118cb2))))) (q (q (q (q (w 0x184e32a86128bcb 0x17622eac6550ba9 0x193c2ed45d98c9e 0x17b632785ec8bb7) (w 0xa30fc64d0c79 0x193403540038c9a 0x15e317805680d7 0x5a01bc037002d)) (q (w 0x196c00b407780ee 0xae01580168c5f 0x5a01ac035002d 0xec00b40398072) (w 0x1ce03980168077 0x5a03ac075002d 0x1abc00b46398d2e 0x191635280168c7b))) (q (q (w 0x5a326c69d002d 0x1a6400b464f8d6e 0x196635080168cab 0x5a32dc6ab002d) (w 0x1b0c00b46978d76 0x1a7635980168d33 0x5a350c6c7002d 0x1ab400b46a58d52)) (q (w 0x5e35f80168d53 0x1fa005c00b00fd 0x3c03f400d801a 0x10e0168042801f) (w 0x6a01fc02d007d 0x20c021401b805a 0xfe041803e805b 0x12200dc0830035)))) (q (q (q (w 0x8c02340438046 0x126011804a808f 0xaa025c0190c5d 0x8c01a402b8cba) (w 0x1fe3308638806b 0x1912317c67b0c79 0x199c32646398cda 0x1916341864e8c7b)) (q (w 0x1962326c6630ca9 0x19cc32d464f8cd6 0x196634386968cab 0x1a7232dc68f0d31) (w 0x1a4c350467b8cfe 0x1a4e33886a48d0f 0x5a34bc6770d51 0x97444940178d16))) (q (q (w 0x6ae10481aa8d33 0x826295820d0a61 0x1a7612f82a51051 0x6b614082130359) (w 0x44a0c6c18d0355 0xa6c37f41ab80be 0x22c02446a18532 0x1dc03984c08093)) (q (w 0x12fc03d84bc8d4b 0x9c0128280897b 0x1aa603c84c0897f 0x1962355c3fd0ad6) (w 0x200439f46ad830e 0x1ace42984ee8d5f 0x1aba35bc1510225 0x8240ff46af9076)))))) (q (q (q (q (q (w 0x82603e83f70a62 0x14b235dc5370a55 0x1d3a35fc1fd0a6e 0x8d40c746c39076) (w 0xe8c2c146c78462 0x7f42a1439f873e 0xfd41fd83ac9053 0x224e132828490e7)) (q (w 0x225625384af0efd 0x225e15082970e25 0x226638b82ad0e55 0x226415882a90e25) (w 0x226e30187ac9133 0x20ea44ec0b10f69 0xd9421d489f912a 0x164c38f48a1892a))) (q (q (w 0x169417c87b29147 0x226e44d8108914b 0x3c005800d0c5d 0x13942c846e58dca) (w 0x22404284ca914f 0x22ae2c9879a9153 0x149a456c42d0b21 0x13c2457c31b0632)) (q (w 0x13ac0f648b1833e 0x22d618b82869167 0xcb245bc2c50b41 0x9ca45cc243054a) (w 0x90c19648bb8336 0x1c9445c87a2917b 0x123420384c69173 0x13ac2198590880f)))) (q (q (q (w 0x1bac35a85268867 0x22fe18585ac8dd7 0x10dc27948c18e56 0x230e13b84378b16) (w 0xab445dc25f1175 0x125c24a87be918b 0x231e2a687b0892b 0x1cb2464c5570b55)) (q (w 0xd3442848cb86c6 0x11841ef837100c6 0x85c42684490896 0x233604f86b690a3) (w 0x4b403187cb090e 0x85c426885f10a2 0xfdc1e348518b4a 0x217e42f85a4919f))) (q (q (w 0x112a2fac2230be9 0x1f2c1ef8487119a 0x2072466c2f905ee 0x67c27b48d1833e) (w 0x235615688d091a7 0x235e007800b0071 0x97c46cc0b304e9 0x23760ae832e91b7)) (q (w 0x1d7a0f9c1f30a59 0x7b246fc75d0a9a 0x13da310c10b0c42 0x164c34148e186c6) (w 0x10a41ac843a91c7 0x10ac055843c86b3 0x12541ac85d511cb 0x17cc2fb87ad1036))))) (q (q (q (q (w 0x42c11182d686b3 0x17642ea86050bee 0x23a6272879e91cf 0x74e041808703a5) (w 0x41a475c363087d 0x1e32476c4290856 0x239a477c78f0a9a 0x12dc2c884e909ce)) (q (w 0x1e32473c3f1084a 0x19fc0cf88a50b9e 0x1a743ac48f18dd2 0x20243c9871d11e2) (w 0x23ce25386ec91e3 0x1eb23e9c4e90fa5 0xd741f483b30bf6 0x61c15b85230bba))) (q (q (w 0x1ce439b84e50a9a 0x1a7c23b880f114a 0x1cac369866b0da2 0x1cf418d83190616) (w 0x1ce2291c7330fda 0x1cda47ac7370a9a 0x233442f48f789ca 0x127c46088cd8b4a)) (q (w 0x1cf4291872f10be 0x227c478866b0da6 0xfbc2294523859e 0x1fae25a87ea913f) (w 0x132213cc0b304f1 0x22ec3df44c9826a 0x254218845491e3 0x23ee006865a91f3)))) (q (q (q (w 0x42a47ec00d0c79 0xdf41cc48ff8c06 0x26c0854405880a 0x3432741398272) (w 0x2406369800b001e 0x1cca481c35f0735 0x99445a49059012 0xc6c18c87ac916b)) (q (w 0x208e12f8822920f 0x24260f6818903a1 0x242e3d685f903d9 0x17d2486c7d30b21) (w 0xb5416980ab027a 0x9d22fac25f04ea 0x322487c449014a 0x1832488c125013e))) (q (q (w 0x59e0b389138bda 0x15c248ac151090d 0x22cc2c849178812 0x113c0da85f9020e) (w 0xa1416b87ad01ae 0xc5c3d8887f050e 0x97c25b84b5118a 0xab4373867d0d62)) (q (w 0x127c24181050e3a 0x20243c8883b112a 0x20ac08f84ca8d63 0x2cc2e948b38816) (w 0x24542404919892e 0x246e35b8486922b 0x23c248ec09705ad 0x1aba478c2ab1046)))))))) (q (q (q (q (q (q (q (w 0xd241c0491f859e 0x248647685908693 0x2162491c42f08a5 0x16dc2d98759054a) (w 0x1ac43c9871d059e 0x5a2291c8090a46 0x29422546b19226 0x21661bd89228e3b)) (q (w 0x120c489c9110895 0xd341eb83709247 0x2412493c445124b 0x154c2d545238a46) (w 0x13c405387d2920b 0x1d82494c19f04ee 0x24a43d648b99172 0x1bec362825f096e))) (q (q (w 0x17d2494c2ad0d22 0xb5a495c2ad11b6 0x120c082819f1212 0x1e242f285f90036) (w 0x12dc25785f70f5a 0x1b1424f838f04be 0x24a446282ad0df6 0x1fbc2d5854d0aa6)) (q (w 0x16f43d387a5062e 0x242646a87a2918b 0x1d52494c45b121d 0x22f436c86a71256) (w 0xc5c12f89291172 0x16ac25784b51212 0xa943b048b9862e 0x231445c82a5855a)))) (q (q (q (w 0x22ba45cc5231076 0x3aa457c5a7122e 0x23c40b584091092 0x154c2f687ad0c1a) (w 0x12dc25a88af0b56 0x3ae411803d1176 0x5ae3fa83ed0731 0x1bec36284c501d5)) (q (w 0x10821ccc2ad0d22 0x120426e83c3077e 0xd7c46947f588be 0x1fd43be88db0f7e) (w 0x15342a987a10f5a 0x12bc3c483170b56 0x1bec36284b7096a 0x22ec3d2876f0d22))) (q (q (w 0x1c440bd849f055a 0xe663b7883b0732 0xc9c2de87a70f4a 0x7b4219810a8feb) (w 0x1eb408386230c0a 0x464111806b0bda 0x16ac0c9813d012e 0x9d416a82d30fde)) (q (w 0x1d7c18588bb103e 0x1e8c35e86890de6 0x22ba111c2a504be 0x1a9c3a9803d02d6) (w 0x1d4a0b5c30b0db2 0x22f436c86a701d6 0x22ec3ec882302d6 0x88c152825f098a))))) (q (q (q (q (w 0x5ae22f890e81d7 0xd7c21f80ab11cd 0x1d5421288db0f7e 0x12dc25787ad02d6) (w 0x1a9c36c825f0fb2 0x16ac3a987050aa6 0x22ec18b88bd0fde 0xa9448f822301d6)) (q (w 0x148c45c87f501d7 0x1de446687848447 0x1a2c37a8425085a 0x1fd61a981868867) (w 0x206a457c36511a5 0x22ec46d82770f7a 0x97c13c47bd84be 0xb3c46a86c284f3))) (q (q (w 0x234c1b287bc8d87 0x67c2c884e709d2 0x10cc3c288cd0ef2 0x1af412f82cf095e) (w 0x1a2c37a86f30d12 0xaac4164433855a 0x137c0bd82ab8e1e 0x11a415546bd833e)) (q (w 0x23343bd819f0d7a 0x1a3c24f84af0f0e 0x20ec46a87a70df2 0x88c12f8523059e) (w 0xaac15288d08557 0x1e94219883a854b 0x24427142ab8f46 0x113433b4433811a)))) (q (q (q (w 0xe5235ec0250052 0x67c0e947bd86be 0xc6618c890483a7 0x20b604480870ae9) (w 0x22943cf854d0ae1 0x1e1c466888d0802 0x1be4347849f095e 0x148c16786c311aa)) (q (w 0x10041cc87a68803 0x88c29183270556 0x148c15280eb054a 0x13b413c849a81d7) (w 0x2ac472843f06ca 0xc643d686110fa6 0x233438c84250b22 0x12dc25a84af0e36))) (q (q (w 0x1b34393825f059e 0x1a6c33386650d9e 0x9e632080408447 0x13142de82231075) (w 0x3ac39187270a46 0x68409e890a8447 0x207c16982d50332 0x16ac3f7854d04be)) (q (w 0x1c5c18585ad0632 0x1a6c39287230446 0x1e52075c0eb0d9a 0x67c2e7413d8bba) (w 0x138c1fa84208447 0xa4c46842a589be 0xe6648687ac8557 0x2052200c21705fd)))))) (q (q (q (q (q (w 0x5ec26f42a7854e 0x3ac15588a28843 0xaae20483d281d7 0xf4e04480870aed) (w 0x7b60c2820503d9 0x11ea332c09d0191 0x106c271447b884e 0x1a6e21688a68d1f)) (q (w 0x1132361c4b10b51 0xda014c0250052 0x9d2226c00d001e 0x115a053c0a704c6) (w 0xa2238dc42f06f6 0x1642451c287044a 0x1eda45cc4e904c2 0x2c33d47b78332))) (q (q (w 0xd9a45dc6e9001a 0x52c0be43678796 0x23160a384dc917b 0xc0a468c20b05b9) (w 0x138a46ac2dd0416 0xd2c1c648e7883a 0x23c6058843e8697 0xbb417783df00c5)) (q (w 0x242e42889098b4a 0x18a487c3df0b49 0x151a17dc2fb05fa 0x5fa48fc05f00ba) (w 0xfdc24349298296 0x24b621286249257 0x1ee61b2835d0f71 0x2002497c5330a55)))) (q (q (q (w 0x162c21f4931895e 0x139c27487ba9267 0x10e621c8276926b 0x14b2426c84d0d2d) (w 0x21fc2d5493783f6 0x6841394939863a 0x24f625a87e89277 0x24fe11e887f0ae5)) (q (w 0x15444a0c4ab0b51 0x47c08e85d29287 0xf3c30a4945865e 0x11a407d4947879a) (w 0x2526012802302f6 0x252e2a884b50b5d 0x115243dc31b10f5 0x12a4264494d81b2))) (q (q (w 0xece1a283b28953 0xc5c264c2650f8d 0x25462c98644929f 0x33c3d687d31241) (w 0xa140c1814110fe 0x20ec2d587ef050e 0x198432e801904ee 0x2c4151831704ca)) (q (w 0x1c002865b0c9e 0x2434382f50012 0x144268005000e 0x1af2067c009000e) (w 0x24003869708be 0x1fb433f46bd800a 0x19ca35ec3170d7a 0xa1c066894911c2))))) (q (q (q (q (w 0x19fc18b8265033e 0x193c14b86bd1012 0x33c331865b05ea 0x1400380090d0e) (w 0xb0441a80f88d7b 0x19fc0bd86bd0cce 0x33c14b86631012 0x238c32d82f50c9e)) (q (w 0x19b413283170d0e 0x8c0048007000a 0xb9434340cf804a 0x33c0048007000a) (w 0xa1c0a085ac819f 0x17ca41ac31f0d7b 0x66c3df484d8aaa 0x24862a687ce8337))) (q (q (w 0x25262e0850f0b41 0x254e21684a10c49 0x9744aac3110f8d 0x33c33889578522) (w 0x40c0a480de92b3 0x94011800501fe 0x198c22f80288293 0xc44197402992b2)) (q (w 0x33c188867092b7 0x19c4148895a92bb 0xcba4adc159019e 0x6e24afc291060e) (w 0x9cc2fb81830fb6 0x115422b812f07da 0x33406f88a30512 0x8c002895b01f6)))) (q (q (q (w 0xa44330865d004a 0x198c12e80cf0ce2 0xa433b842512b2 0x198c0a482cb0392) (w 0x4be13780cf12b2 0x5263df89471205 0xfb625a837d08a5 0xe5c1e7819b007d)) (q (w 0xd541bd8615072a 0x5220cdc6610032 0x41c0c98197007e 0x198432e80190336) (w 0x52613a82730156 0x17ac083819704e5 0x35c1ca835f06aa 0xdf4229845707ca))) (q (q (w 0x5242f085e50be6 0x1094330865d0032 0x4bc23488d90ce6 0xa433b89590cc6) (w 0x33c338829104ba 0x114c1f288408327 0x19740c987ad06fa 0x11a433984250cc2)) (q (w 0x19dc4ac8663025e 0xc3c35e41938052 0x66e12e8291032f 0x182430585e50291) (w 0xc3443a833302d2 0x19cc46c819b0326 0x19c4148812f08d2 0x2564331825d019e))))))) (q (q (q (q (q (q (w 0x25440148677098a 0xa60048007000a 0x9cc097c2070659 0x33c40186708293) (w 0x1932014c0290cfe 0x56407d819381aa 0x240038005065e 0x33c33880250046)) (q (w 0x12fa0acc287019a 0x66e014866b051e 0x1a1a0acc95d02b2 0x994186c63905d6) (w 0x24014866b02b2 0x204a0acc005000e 0x64a187c3631266 0xcb412186670576))) (q (q (w 0xa043368265050e 0x19ac012802705d6 0x19c44ae819b0052 0x240038005019e) (w 0x2400380050d0e 0xa140c185d48327 0x10ac21484370bd6 0x110421d811d0b1e)) (q (w 0x198432e801906c6 0x19c40cd895d065e 0x10140b44355819e 0x7240e682cd01c2) (w 0x17cc3048629048e 0x197400c881b0f7e 0x64c47180cf0cc2 0x9c014866b0502)))) (q (q (q (w 0x117c33141cd804a 0x19c40b1815f0cfe 0x19fa1afc159019e 0xb3422f81cd02ba) (w 0x19c410d82470392 0x64c4718159019e 0x9c014866b0502 0xd7c3df8629004a)) (q (w 0xc32012c6610032 0x2574014866b1126 0x2400380050336 0xd5401286968053) (w 0x66c4ae832f065a 0x1401480cf0ce2 0x23820e6c009000e 0x9412386770396))) (q (q (w 0x73408f87bf0c52 0xcbc0c986610032 0x257419680290436 0x660cd80cf0ce2) (w 0x199c341850703c1 0x1a2c0118027047e 0x2574196823b0326 0x6cc0cd80cf0ce2)) (q (w 0x1f6c31540258052 0x60c0e581b9048e 0x9400c836109ee 0xcb40c980290436) (w 0x66c067867112ba 0x9c28981e08033 0x14cc2c140238046 0x156c2808687073a))))) (q (q (q (q (w 0x1a0c27285050cb2 0x8c31e81cb09e2 0x64c34580290366 0x25740ac832d0476) (w 0x19540cd80cf0ce2 0x2400280070032 0x89410d832c800b 0x4d409b85ac800f)) (q (w 0x12041fe852a8013 0x8e21284568033 0x1152012c4af0b59 0x139c2794027895e) (w 0x16343ea402986ae 0x9a067c19f0f6a 0x12842294027885a 0x68413d4135885a))) (q (q (w 0x64e25785dc82b3 0x16820cdc567126d 0x2c406741cd8a22 0x6641308276819f) (w 0x8962de88a48437 0x34c22a813701cd 0x4de2ad850081a7 0x8fe1b2835d0f6d)) (q (w 0x16ba186c4a7098d 0x6e21aac4b7062a 0x8920c4c2d70312 0xa5c4184225800a) (w 0xd5e251883a85af 0x3ea1afc4af0b51 0xdc4225436188c6 0xe561ef837086f7)))) (q (q (q (w 0x1eca1cbc0050f89 0x143e1439d800a 0x18e0028062880b 0xbda214c005101d) (w 0x143f942f7800a 0x10de00285368857 0xea220c0050a85 0x1401c403b800a)) (q (w 0x1de00280768073 0x1ca01bc005006d 0x1435d4073800a 0x12fe00286a48943) (w 0x20a203ac00500e9 0x1435f44c7800a 0x150e00288a48a6f 0x235a305c0051199))) (q (q (w 0x1442f4629800a 0x1136002844c8c57 0x242217dc00505f5 0x14485465d800a) (w 0x19861208526800b 0xa12331c12d0191 0x1932333c25d0522 0x1b2c006800f0016)) (q (w 0x19b649584828cd7 0x19c6010801f09ed 0x19ce20e85c509c5 0x1fbc004821f0f59) (w 0xbf41ce421f8b56 0x1694177842a85fb 0x4ec08d889a8cef 0x164208dc47d08f2)))))) (q (q (q (q (q (w 0xafc023413b84d6 0x3940b4467f857a 0x3961968331023a 0x1102198c21d1209) (w 0x85629482150466 0x16a422983ef0701 0xfbc3284233894e 0x23cc212813f08a6)) (q (w 0x18a294c229094e 0xba40314683842e 0x4b434142e785ce 0x7f429742e98502) (w 0x1a2e17c839c8d07 0xeba352c2570b01 0x9da1a5c3ad0696 0x112235dc4f30b1a))) (q (q (w 0xbac48846bd818a 0x16402d84830f52 0x40c04e80de80b3 0xa0c486409d8202) (w 0x1a5432f810381ae 0x29422346bf8f5a 0x1ece08884868f53 0xabc40a80b10ff9)) (q (w 0x16f440086da8f6f 0xcbc4a286b08f87 0x1a5404085a70aa6 0x1ac23e2c4b5096e) (w 0xcb41978945047a 0xdea3f9c6950102 0x137402d845b00b2 0x68a02cc08d0122)))) (q (q (q (w 0x13bc3db84f709d2 0x1efc02c86e106ca 0x90c10f815f0be2 0xacc196832f0482) (w 0x1a54040865f0d96 0x13742ff8817078a 0xe6a02dc08d0122 0x181c01f80e50ade)) (q (w 0x17cc158843f0bc2 0x12dc3e28363084a 0x11a422f86df0dc2 0x1a54040805b01c2) (w 0x13742de86db098a 0xfc40468091093e 0x1b5a02dc5530b4e 0xbd417586db117e))) (q (q (w 0x394410890081cb 0xd8c037806d00e2 0x24404684e1093e 0x11ac36584670dbe) (w 0xdee219845d0dc2 0x154c2a8813f0d7d 0x1a5404085a90b5a 0x3b235fc42508aa)) (q (w 0x41c08f85e3005a 0x86c1ae823f033e 0x2c440c843f04f6 0x1b7c23486cb01a2) (w 0x109434a80810cbe 0x2dc29986f4805b 0xb41b184f70d7e 0x127c21984550b4a))))) (q (q (q (q (w 0x1094048808d09c2 0x12641a982aa81a3 0x294056844b0bd6 0x191c37080810cbe) (w 0x34c2a987ac815b 0x2b413a858f0b52 0x1bd431d87e9076e 0x148429981070baa)) (q (w 0x197c05b81990342 0x29c42c86950102 0x116c36586df1062 0x131406886e108be) (w 0x11dc2d2849f0866 0x1384038806d0986 0x1b4a056c091011a 0x138424f80ad01ca))) (q (q (w 0xc3a056c091011a 0x1bb406680f9014a 0x1b7c370808d0116 0xa8c365846908be) (w 0xdec37c80ad051e 0x23421984e1093e 0xf1424040ad8122 0xb60168144816f)) (q (w 0x8fa068c5a30159 0x1edc1c7827b005a 0x1b2c23980a70162 0x10d434a80810cbe) (w 0x1b5c17589010552 0x137437a805b0de2 0x3440468091093e 0x16e43e184af0dca)))) (q (q (q (w 0x1be4038806f00da 0x2b42de86db0b6a 0x38418887f2805b 0xbac48082a9005a) (w 0x34402d86f10dae 0x12dc2de86db098a 0x12bc37286f5096a 0x1f0c036806f00e2)) (q (w 0x2b42da86f90b72 0x12041e28058805b 0x17fc01686e108be 0x1b403884af0dca) (w 0x1f0c24f84dd00de 0xb60468091015a 0x1661f283f10ae1 0x16aa02dc3f1113d))) (q (q (w 0x1bf2048c553063a 0xc1441e402d805a 0x2b611e8660814f 0x216a068c29d0515) (w 0x4fc22a40d3862a 0x3b638e827481cb 0xe4a08fc25d04e9 0x200c3744145814a)) (q (w 0x14cc2d2421b805a 0xaae2518800851f 0x16b2187c54d0c39 0xdee256831d862a) (w 0x3221c9c25d1139 0x97444343b78026 0x86c17a86da8867 0x67c16b44558dfa))))))))) (q (q (q (q (q (q (q (q (w 0xb04261c6cf0933 0x1154480821b0db6 0x1be4038806f00da 0x51407c45a38bce) (w 0x7740d98289019a 0xb5c0c8819f0d9e 0x23c046808b04ba 0x115448085e70df2)) (q (w 0x168c038806f00da 0x24042f386f9052e 0x1c4037806d08aa 0x139435f85288117) (w 0x2043f685a90b22 0xb437484a70d2a 0x1bb43f68283084a 0x1b8401686e9094e))) (q (q (w 0xb9436d408b8116 0x23636b86fd0436 0xb437484ab1075 0x1f6c09c8188811f) (w 0x21fc3d685f70c06 0x1ec414388930946 0x1a5404083171076 0x208c43d825f0392)) (q (w 0x1b422a8901055e 0x22c365807100de 0x179c37c808d011e 0x2404261802d0dd2) (w 0x1c4037806d08aa 0x13c2016c5e70df2 0xa22036c4e90306 0x874123406f84ba)))) (q (q (q (w 0x2212038c32f066a 0x20615d8463018a 0x14b2045c307039d 0xc44333408d83fa) (w 0x4e615d8280811f 0x516058829504e9 0x224a064c0110191 0x343144189862e)) (q (w 0x2c0078692839f 0x191210dc02d001a 0xb4006800b001e 0x91e1a28366843b) (w 0x1baa104c3fd0411 0x2140b342898d02 0x3ae13780ea82cf 0x18a11fc01f047d))) (q (q (w 0x1aca16bc02d024a 0xa6c4aa43458a42 0x73e01681ce86cf 0x1140f24455846a) (w 0x130e02281e68957 0xeac1d683db06e9 0x1a1a2d1c38d0a53 0xb4006800f0016)) (q (w 0x17fe40884808bcf 0xfce1f983d50845 0x1136016800b0899 0x1ca2301c19f0e29) (w 0x119c26d462984ca 0xfac328463b883a 0x16b42d484790452 0x11e60de81e287d7))))) (q (q (q (q (w 0xa32323c0db00e5 0x2212146c31704ca 0x114238465f858e 0x184c34c893e88e3) (w 0x17ae40d85eb0be6 0x12aa330c14f0905 0x55433044ab8a26 0xb0c2e081cc8cc3)) (q (w 0xb417e85a4839b 0x2c007863885fb 0x7fa333c02d001a 0x1a4e297852b0462) (w 0x1a56016800f11f9 0x1afe016839d0a59 0x1d7a173c02d05cd 0x3c47d46cb8622))) (q (q (w 0x84c0d746cf805a 0x3401d85008da7 0xb40e7800b001e 0xe5e01683968daf) (w 0x10121cec02d0739 0xb40314405805a 0x10e016804280c7 0x10a2023c02d008d)) (q (w 0xb417b4429805a 0x10ae016842a85ef 0x10da36dc02d109d 0xb42204437805a) (w 0x3e016800e8883 0x32005c02d0015 0xb4250400d805a 0x131e01684c68943)))) (q (q (q (w 0x150a29bc02d0a6d 0xb43054543805a 0x1b7e01688508c17 0xbea315c02d0c55) (w 0xb432e42fb805a 0x1601680048cbb 0x19da112c02d0449 0xb41744677805a)) (q (w 0x19fe016867e85d3 0x1a2a10ac02d0429 0x6d41c8402d805a 0x19420dac29904ce) (w 0x19da328c5ab0fde 0xbb4031468b8b72 0x18a374c2ef0dc3 0x32171c2e305c2))) (q (q (w 0x11c1d341f983f2 0x1bae2a886c2874f 0x1bd62d2853d05f5 0x136a101c20b0405) (w 0x1c1237cc4e3117a 0x18a37ec2a3053a 0x120c240810d077e 0xbcc17880628e2b)) (q (w 0x1c764a387bc85e3 0x160a3dec5571099 0x117c22447c3849e 0xad401e80e88f8b) (w 0x78c107825a807b 0x4ac0be40e983ca 0x8b61168584841f 0x111212dc24d03b9)))))) (q (q (q (q (q (w 0x18b403842b5899e 0x1fa640883a880e3 0xd4223cc1a508f1 0xf561b483a907aa) (w 0x1fce33683c7090d 0x1ff612b850703c9 0x37a347c5c50d1d 0x1cda050c14d0142)) (q (w 0x61c3d0414d830e 0x20560c38776901f 0x13ca27dc4fb031d 0x173c3d0481789ca) (w 0x169417285ca9033 0x20a624f860e9047 0x88c39c484d8902 0x1e42391c79d0e46))) (q (q (w 0xb64336484f894e 0x21460e2818e85b3 0x129c3c7485b80fa 0x21d6253878a90bf) (w 0x1e5a43dc4a70f25 0x17242c2413d827a 0x14142ca45c984b2 0x1cdc0cf8720910f)) (q (w 0x13ce42984f3068a 0x121a44dc7df0901 0x541ba805f0226 0xb6403d88110022) (w 0x227e2128778913b 0x19b2451c3a30891 0x441b8805f0226 0x229603d82d9002a)))) (q (q (q (w 0x1d22092c1250225 0x49422448bd8a46 0xe8c03d80110cda 0xb6616c889d114a) (w 0x22760aa814f0909 0x8be11b822f0a59 0x226e18288111135 0x2132452c1f7031d)) (q (w 0xdc2466c2d9078e 0x235e287858507b6 0x1984006822f1199 0xf6c1bb42d985b2) (w 0x4c0d548cd8742 0x492471c37306ee 0x6ac1ba4125813e 0x6ae243800f0016))) (q (q (w 0x1d8247dc1870e95 0x5a47ec7ab0522 0x228c1b849038016 0x49424083d7069a) (w 0xc143ef87f3029e 0x10cc388414f9136 0x180c394489b8e7a 0xf1c1a680768c07)) (q (w 0x1fcc088884d120b 0xb520a7c14f05b2 0x3ac3a4484d84be 0xfdc3d949098e6a) (w 0x241424043f78016 0x8dc29549058f92 0x6ae40881aa9217 0x242c0d582090901))))) (q (q (q (q (w 0x228a0d5c811113a 0x12042418925024a 0x6ac33088290413 0x15aa0d5c2d9029e) (w 0x14b216cc50f0a12 0x53c38a81f5014e 0xc92053c8290356 0x8dc116414f80fa)) (q (w 0x226435087608357 0x8de0c78074845b 0x53a350c0d50e05 0x10943be414f80f6) (w 0x227628983709053 0x1e52451c50f06e1 0x205a3cac7970a9a 0x1ec1e3490b833e))) (q (q (w 0x17fc486c4810412 0x44e00581128bff 0x1d72495c19f0e79 0x1202499c74b0616) (w 0x113c2c8493f924a 0x99441d88b512a3 0x25660c3879e92ab 0x1d4247dc31711f5)) (q (w 0x23ec2d6495b862e 0x17fc24f835311f7 0x23ee24f88fa8bff 0x11244aec1510249) (w 0x24cc3f649618fe6 0x97431449638f1a 0x27c0f980728c53 0x2596241820905ae)))) (q (q (q (w 0x121c35b80110d25 0x14742ad852a8d6f 0x25742434967924a 0x2f403a49698902) (w 0x1d624b5c06303fe 0x221c4b3496d853e 0x1adc49f48878bfe 0x144c02f806107ae)) (q (w 0x17fe2ff8887113a 0x14b235bc1530145 0xc4439f488783f2 0x12ec25c800c913b) (w 0x204447d848092df 0xfe41e3497186a6 0x25864b0890c87f3 0x17fc28f83a312e2))) (q (q (w 0xdcc286859492e3 0x25cc47d890c92e7 0x1a4a486c97106a6 0x184297891503f2) (w 0x25c644583751022 0xdbc22484f912c9 0x147c28c83a312e2 0x13da4b9c90d0bfe)) (q (w 0x18a4bac5230c06 0x31c27c84bf03e6 0x25cc4ba8449017e 0xe8c4b8836f06a6) (w 0x24342ff851f0a32 0x159c0a881128a33 0x24fc295848700be 0x1434445892506e2))))))) (q (q (q (q (q (q (w 0x259403c856a8227 0x12041e184490412 0x3fc160817e92cb 0xa5c13a436186c2) (w 0x25d641d874892e7 0x243428c81130b29 0x120410488108a33 0x7c44b5844892ef)) (q (w 0x25e62b388870a5a 0x25e433383170fbd 0x44c28f83a306de 0x25dc25c85ff12e2) (w 0x14ba089c90d0a32 0x25aa118c52b0462 0xefc443852d03e2 0x874224880b0462))) (q (q (w 0xe8c10e82311022 0x127c25c81130a2e 0x17fc486851912ee 0xe8c1d088c48227) (w 0x44c25d893f0906 0x24b438741138a32 0x1466183875483e3 0x10ea0f8c1f10ef5)) (q (w 0x3e2090c43f0242 0x1f6433442cb8596 0x1f66312870a8bff 0x14b422a82370ad5) (w 0xf0c25c8480846f 0x221e253874688ab 0x6211bc1f9046d 0x17743a640198786)))) (q (q (q (w 0x1af2462c83b0e96 0xc2c3a9490d88be 0x1a7439a496b8e82 0x20ca34ec71f0eb6) (w 0x49238fc2310032 0x1fcc1e3883380f6 0x14243cd497192d2 0x1be24bbc11306e6)) (q (w 0x1af41d089798b32 0x25dc22e8449018e 0x25dc1b782f10226 0xe8608985151212) (w 0xe84484c92512d1 0x44c4bb845d0892 0xe8428789088743 0x44c4bb845d0892))) (q (q (w 0xe8428489088743 0x44c4bb845d0892 0x12fc35581f28743 0x18c05f83a112ca) (w 0xdbc1d18449018e 0x25dc224897112ee 0x14541d088bd0746 0x25a422443a18226)) (q (w 0x22f6492859d0a13 0xe8608989770742 0x22f2354c07d0d51 0x44c4bb83a10a1e) (w 0x16921d0c1130b26 0x44c1d088bd8b32 0xe86452800c8227 0x229608784bb0909))))) (q (q (q (q (w 0x1612484c6830c89 0x341d086c70456 0x25de27c852a92cb 0x7dc4bdc4f90471) (w 0x203a4bec00d0382 0xbac1a986870d06 0x25fe08988110f66 0x260625c84cf12c9)) (q (w 0x145c4c1c36f05cd 0x93c13e81dc930b 0x19140d2800d0376 0x10c49f89150972) (w 0x26144c189250a3a 0x93e22480bf0d7a 0x9f60d281bd0741 0x24fc48a84b90d0e))) (q (q (w 0x2fc4c189250a3e 0x25fc175824f0892 0x94437c49858226 0x12e44be800d0afa) (w 0xf606a803c8afb 0x196c32a864d0c7a 0x24fc48a83db0afa 0x1414283892506e2)) (q (w 0x44c053824f130a 0x2fc06380a50d7a 0x1d72127c97f0892 0xbac3cd457d9002) (w 0x61c3ae464d8226 0x63a32dc5ad0622 0x147c0d281bd05b6 0x25f403b84c092fb)))) (q (q (q (w 0x24fc4928915090e 0x44c32680bf1306 0x93e4bf8449049e 0x1da4386803d0e41) (w 0x259c2838959030e 0x19344c1824f0a0e 0xd4c22486bd014a 0x196201ec11312fe)) (q (w 0x9f40c385a9107e 0x205c3d0424f8a3e 0xb3213ec9810322 0x259c13e81ad05be) (w 0x12e42ca824f0a0e 0x1ecc1758353121a 0xdc41ed8925122a 0x44c221893f093e))) (q (q (w 0x93e4bf803d0746 0x20e428e813908e9 0x147a13ec90910a6 0x69409c451d8b92) (w 0x130403e82df0a3a 0x2454175847509f2 0xf6c127827d0d0e 0xdc449f87b300c2)) (q (w 0xf41d18443124a 0x44c175897f06a6 0xf6c16f8978807b 0x2434089898306e2) (w 0xf422e8449018e 0xb7c12c413992fe 0xff4288859911ae 0x18448a84c100fa)))))) (q (q (q (q (q (w 0x2494341813d06e2 0x4e44c1893f093e 0x12fc01e811312fe 0x4e40898983127e) (w 0x164c4bf8449017e 0xf601e859d007a 0x1d6a09cc1fd05b9 0x1714446424f8622)) (q (w 0x12fe2a687a484fb 0x147632788d30c79 0x19622e4c92b0e4d 0x18f6327863d1216) (w 0x7061d081c10019 0x12e41d0c823101d 0x12040d886ad0382 0x18428687b3122a))) (q (q (w 0xd4c1ba83731022 0x1ab21b9c113007a 0xbb4407464d86a6 0xd4c28f836f00c6) (w 0x25ea327c7f3021a 0x340e081f703ae 0x24fc1d081bd0972 0x444326864f0a1a)) (q (w 0xd4c1b987f3021e 0x18f20ebc113014e 0x126439041f786a6 0x203a1b9c79f0e6e) (w 0xb6c27d43a186a6 0x1ecc03081b103ee 0x141c49283710fe6 0x44c01e81d70a0a)))) (q (q (q (w 0x7de405852a83af 0x112227dc7c90a39 0x20440fa8063025a 0x13e40fb852d07ae) (w 0x147c1d184fb093e 0x75c089803d06a6 0x1434492897683ef 0x259a0fbc1d703ee)) (q (w 0xb7227dc5050a0e 0x7dc0fe800d021e 0x75c445819b09f6 0x18a0ebc113014e) (w 0x120424183d7021a 0x13ee429883683ef 0x20543db81870e19 0x2840a680fb03e2))) (q (q (w 0x14760eb84fa83e3 0x191426386c70019 0x75c05387c90426 0x120c08784810786) (w 0x193e28e81130e2a 0x1a1e24382db0a5d 0x4b432286b707ed 0xb740fa81fb00c6)) (q (w 0xf5c343847f0272 0x44c053864f0d0e 0x24920ebc51d03ae 0x4b446a42d985b2) (w 0xb8c1d1844907ef 0xf5c23f8811124a 0x1a1c0538113007a 0xe8e0eb88bd0226))))) (q (q (q (q (w 0xf0c03a82d90a59 0xb640e0823685b3 0xf5c45183c30226 0x1c5408782db0426) (w 0xe8c3e484810906 0x19320e0c1d70226 0x259211bc8cf0f66 0xc0c0d8885b0b82)) (q (w 0x140c451806107b6 0xb6c08689150a22 0x75c11b88cf090e 0x4f40e08113007a) (w 0x75c0e08593093e 0x214201ec1d7117a 0x84c03e893f0a2a 0x7dc1e382db0b26))) (q (q (w 0xf42408483120a 0xf60eb81130382 0x245400c8231001d 0x44e12785ac8033) (w 0x9641fa83fd0b09 0xa8438b41b1801e 0xc443b041c1853a 0x15f42ee86ca83af)) (q (w 0x8de24f81f78b5a 0xf41a680190741 0x121c08686e104b3 0x13ea16cc03d069a) (w 0xe8e01e834d0032 0x1c621fac36d0dc1 0x1bfa23fc72f033e 0x1caa27dc19f0f6e)))) (q (q (q (w 0x11fc27d851d8622 0x1c3a23fc5ad102e 0x1dec392873b019e 0x3ec116847f0eda) (w 0x127c23780a106e6 0x24a402480130196 0x141c345810d05ca 0xbac00c83530746)) (q (w 0x121c086825907ea 0xf416c8369069a 0x8e40ed81f0819f 0x169426784d709f2) (w 0x145c28f81bf05d6 0x245425c800f093e 0xfd417580130196 0xda406782db06a6))) (q (q (w 0x6416c8487021a 0x964053803d069a 0x32e12c80cf1046 0x32c1a6801911f5) (w 0x1e82065c353007a 0x32c24040cf89ca 0x7ba065c03d069a 0x18c0e1857f0af6)) (q (w 0x5422e836d09c6 0x70e2df85030a22 0x70c466859d09c5 0x12ec25c800f0b7e) (w 0x70e1a68487021a 0xdb4031824b105d 0x94441741ef8b7e 0x1f8c3ba41f18b7e)))))))) (q (q (q (q (q (q (q (w 0xc0c15f81ad014a 0xddc03081f102fa 0xd4c0e184d503de 0x1444287849f002a) (w 0x121c08680a70a06 0x12e400780cb069a 0x1422053c03d0976 0x238c24341ad88ba)) (q (w 0xd3425d850f035a 0x169401e80cb014e 0x15f2053c0cb0b7e 0xb8c281849f068a) (w 0xdb4065801906a6 0x13ca0d6c03d069a 0x64288835305be 0x32c281803d069a))) (q (q (w 0x1f42cc81b08387 0x29c0e185110982 0x18401e834d122a 0x32c28781ad06ee) (w 0xddc02f891a814f 0x640538960835b 0x32c2ce803d069a 0x32c2878013035a)) (q (w 0x29e01e834d014e 0x127c09ec5930279 0x61c4698720835b 0x29c0d6414d829a) (w 0xf41a680190196 0xf601e834d0902 0x1222024c0490595 0xc0a053c00f021e)))) (q (q (q (w 0x31423a40cb8426 0x24da0d6c4450896 0x2c36741b18abe 0x14b411a856a8387) (w 0x1a0c0fe818f0786 0x7c63ca85aa83df 0x2112116c4b70b61 0x8e616985ab03d2)) (q (w 0x1cb2125c2970e5d 0x12ec2414251852e 0x1d0c378875484b3 0x51c091817c857f) (w 0xb2e1f483b28247 0x1a5216cc5b90de9 0x21c19943458016 0x2bc073434d810a))) (q (q (w 0xdb6212872e81cf 0x112a1b9c03f0735 0x204c3b34377924a 0x9c6138843e8747) (w 0xf9e1f783e71081 0x1cca1f7c8c10e51 0x2132237c74704be 0x178c1b94105820a)) (q (w 0x11fe461859086e7 0xe9a244c00f1175 0x112a1d3c4d102f6 0x10ac36d81270fe6) (w 0x1af2268c28f0b4a 0x1b6c2d244d788c6 0x13e620b84da89e7 0x126a27dc1fd031d))))) (q (q (q (q (w 0x96a02bc0570c96 0x6a403141bb8376 0x3040bb888484b7 0xe32284c4690576) (w 0x8e21dcc3b90776 0x1cd211cc30b04be 0x1cfa28bc75b0552 0x44a2bdc7b1100e)) (q (w 0x15fe38a857d893e 0x112a2c2c4630889 0xbec1ef83d912d2 0x182a2ccc5a505d6) (w 0x4cc0b4459d85ca 0x16c624d86148267 0x6211fc0ab047d 0x4942254019878a))) (q (q (w 0x3b2104c2090906 0x36442345e384ba 0x101410583008c17 0x182630481688603) (w 0x14aa0ffc20b03fd 0x4c4310464b877e 0x1886196832f0432 0x1d52326c12700c5)) (q (w 0xa743ae464f8bbe 0x8fe059823e8d07 0x25d2149c2930e75 0x62c01c468790ea) (w 0x1a7634e87488d2b 0x1112356c00d1205 0xd8c3b546b788ba 0x18aa35ec4ef0ef2)))) (q (q (q (w 0x1874395462b8b6a 0xa6c3e3461d8e26 0x1c1c28c86cf84ca 0xa5438245198eaa) (w 0xc1c36746e18522 0x16fc20e84da8d9f 0x103426c83ae8dff 0x20440508467008a)) (q (w 0x22da206c4810906 0x1bfa383c5c308d6 0xa6c380471988ce 0xb1c2d046e18dc2) (w 0x11b432f476788d6 0x1ede1ec85448cbf 0x1a1a3f1c8530b21 0xcd2315c79b0c56))) (q (q (w 0x2372343c085010e 0xb0426143098612 0xece1e583b28987 0x23f21c4c3fb0711) (w 0xf2c16547f384de 0xf2e19386e08597 0x18ea10ac1fd0429 0x13541d3463b8b82)) (q (w 0x13563388698874f 0xd8210fc087043d 0xfc42fa436188c6 0x17ae33885ea87e3) (w 0x10f21b0c04506c1 0x125c21e45f58166 0x3432a44978166 0x252232ac00b001e)))))) (q (q (q (q (q (w 0x160234cc2c508da 0xd2a20fc587083e 0x10740e68047808e 0x119c47346e188ce) (w 0xb2616485a09017 0x205616185150b41 0x1d6240bc92d0e15 0x127c4ba482f9002)) (q (w 0x8ac0e3462b8c56 0x1e620f1c1e703c6 0x19fc1a5422b8c56 0x16fc233841d0b42) (w 0x20de12e85de8cff 0x16a4182854b098d 0x12a43f648398b5a 0x29e1e280a68953))) (q (q (w 0x20fe3c584a70225 0x802420c10d05b9 0x1e542d7420191a2 0x211613485d48b5f) (w 0x20fc2cb82e50455 0xe5c2d2422b8f36 0xc0e10b830290a3 0x20922d7c24f0b5d)) (q (w 0xa6438948258522 0x18fc3c642918522 0x22d444e485b8eca 0xf6c211488b850e) (w 0x78a211c3ad0756 0x1bbc293488d835e 0x1522293c6850d72 0x5f235cc05f00ba)))) (q (q (q (w 0x138426d88a508d6 0xbbc37483dd0f96 0x5f62da85a505ca 0x29e03c807b014d) (w 0x43c3e4813900e5 0x43c12c40a7814e 0x96605b86448273 0x3410a821303dd)) (q (w 0x120422a871504b2 0x93c0f841ef8f92 0x51612e8144842b 0x8ac241810f03dd) (w 0x5ec23580fc83df 0xf6403140fd858a 0x7bc42983a284b3 0x16d442841ef8eea))) (q (q (w 0xf662be81ee8747 0x27428d81db0681 0x1c1c162817b08d6 0xc8421287d90b86) (w 0xf6424f821d0eea 0x8ac0f784b90976 0x5b446a41db8c56 0x3763e480dd02ae)) (q (w 0x5b625c84bb0439 0x76c115868b0f35 0x7be48f830283b7 0x12e42c3833709c1) (w 0x76c31542c5882a 0x63442080ca83b7 0x29e25d80a68197 0xbbc37484170df1))))) (q (q (q (q (w 0x5f20c6c4670b6a 0x25bc0e3416d82da 0x1d9c16380e9081a 0x3a61158515008a) (w 0x19141c1883d1111 0x63a181c4110972 0x1f2418181fd0196 0x7c4053821d0972)) (q (w 0x5b407481c5049e 0x372074c1db0456 0x3760c684bb021e 0x12e4208820f09b9) (w 0x3a423380dd043a 0x16ba06ec22b03b6 0x16d40be8851093e 0x136404e40e98456))) (q (q (w 0x1143b382c70696 0x131a0b6c4670a2a 0x2dc03a80cb0d8e 0x44c24f81f10f92) (w 0x8ac074816d049e 0x37403c807d03b6 0x93c2198734816f 0x1e6a05bc0b70e16)) (q (w 0x7c4065c22b0746 0x15fa05bc0b7060a 0x2dc10a82e700c2 0xb2407b880a816f) (w 0x7640f7858881bb 0x12e41a580dd0a1e 0x1684345841d0e32 0x119c05b850f0b7e)))) (q (q (q (w 0x32e065822b03b6 0x32c33f84b90dfd 0x76c23380b70a1e 0x13e417140b78456) (w 0x76c05b84670b86 0x3f440b40cb8456 0x1fe406f82dd10e2 0x127c25c821d03f6)) (q (w 0x8ac3ba80a70196 0x105c17140a7816e 0x2054383804681bb 0xe9a023c5c308ce) (w 0xb8c1f084e30772 0x12e406e8047007a 0xb9405385410196 0x170c0ed8467102a))) (q (q (w 0x136a023c22b016e 0xc8410e84b90822 0x76c23380470646 0xb7c11580b70b86) (w 0x12e431d4047816e 0x11c34c850f0dc2 0x18ac11581db016e 0x16fc2888766808f)) (q (w 0x2de2a68776814f 0x1d943b585cd0ed1 0x3762a687cc8197 0x1cbc39b863f0e59) (w 0x2de05b877881d3 0xb7207bc593008d 0xc443b140fd8402 0x5f63e587b282db))))))) (q (q (q (q (q (q (w 0x112a0c6c5670a61 0x7162cc80050cc6 0x14c2002c0050889 0x215c3ac41d9924a) (w 0x1cf4458872683b7 0x7c6430840083df 0x782100c15d0159 0x6a40f3420f8086)) (q (w 0x117c210421584aa 0xb261c28350858f 0x91e12386310765 0x224216ec5851245) (w 0xa8c38043038582 0x1eac39d4337852e 0xabc292434b8fe6 0x1b32157c7110e7a))) (q (q (w 0x1dca0e9c6d103a6 0x7c42d2435190b6 0xe0e409876a83e3 0x1d1a1d1c4e50cad) (w 0x80426541db83b6 0x806205837d02c2 0x1cd43a4825f0fc5 0xd34056832c86fb)) (q (w 0x1fa21d9c945074f 0x11c41d243b987e6 0xe9640883f30772 0x15c21ecc3630ed9) (w 0xe8c32c43e18a9e 0x343338901084a 0x8a1f9c00b001e 0x2b2019c033005e)))) (q (q (q (w 0x1f942b98571128e 0x9042b94401905a 0x10462728836881b 0x71a20ac2970e71) (w 0x1ac4199418b8316 0x15c220bc243036e 0x19621f1c05907c6 0x1086007800b001a)) (q (w 0x10ce38181450e51 0x11ae09881170d61 0x1c3a238c00f0d59 0x1324382429b8536) (w 0x13661ec877a8993 0x167226dc31f0c15 0x104439c44f98b7a 0x1402287c79d0ef2))) (q (q (w 0xdfc229451b8366 0x41c035842f094a 0xdfe0dc86170c36 0x21ba252c38507a9) (w 0x792292c0db02de 0xdc34a886f0676 0x1652298c2c1008a 0x4c06f45418cbe)) (q (w 0x8d443b8423071a 0xeb2009c1c700fa 0x6fc27f81cf081e 0x4e02280f10026) (w 0xffc24f895b0b59 0x73c43b83a5081e 0xb7c0df84fd09fe 0xbcc1b082f510da))))) (q (q (q (q (w 0x5ec0b7833f0026 0xbc414081a503aa 0xcfc43685950582 0xea41ef839e8027) (w 0x73c1a0840f0b8e 0xf542988525064a 0x15040df84fd09fe 0x4c32f888508d2)) (q (w 0xbc417a804503aa 0xb0414081a505be 0xea42b283a08027 0x3c61c3840f0a02) (w 0x113406d84a5006d 0x69417882f501e2 0xcec07c824d0502 0xb04022801303ca))) (q (q (w 0x79419e886d0b2a 0x4e16080450026 0xeb41d583db05e1 0x1e22078c045006f) (w 0x23cc3c541c78916 0x118c23480cd0eea 0x14340778012819b 0x103c1d440cd819a)) (q (w 0x9340f240ef870e 0xe1401b41bf837e 0x11e406680db00e6 0xde28682c1008a) (w 0x3c206dc0b901bd 0x6fc01b844d070e 0x33416080450a1a 0x36e06d8012806f)))) (q (q (q (w 0xdc022827f03c5 0xb0406d816f110a 0x542d140df819a 0x1ec0b7808101be) (w 0xdc066804501b6 0x10940e3843c80f7 0x33628a85948103 0x221201bc03700f6)) (q (w 0x1ee16080c102ea 0x3206dc22b0b29 0x130206fc1a50376 0xc0c0b78045101a) (w 0x2043be40f1806e 0x21cc28680cc8103 0x1e4a066c04501e2 0x29440680818102))) (q (q (w 0x11416080ff018a 0x130a078c2f5006e 0x18c0ddc1a904a6 0x14341c383ad081e) (w 0x36a03dc07b008a 0x1ec01b8045101a 0x294040407b81e2 0x37c01d834f0902)) (q (w 0xbd4066807b02de 0x3fc05c880d018a 0xdc18180450582 0x6fc0078528819b) (w 0xb0407f80c50a1a 0xdc181816f008a 0x20203dc0cd00f6 0x31417a807b01b6)))))) (q (q (q (q (q (w 0x11407f880d014a 0xe203dc0370582 0x106425583a906d2 0x18c160804504ae) (w 0xe61608045042a 0xb04060817510dd 0x11b42ca4081806e 0xef429540c180f6)) (q (w 0x30428681ba819b 0x11a41dc82c881b7 0x114060850d08c6 0x152c14f40df80f6) (w 0x3c633d80730dae 0x1ec23480ef01be 0x1142868479037e 0x36c03180c10582))) (q (q (w 0x1dc07840df8102 0x3c207fc50d06d2 0x3fc07780df070a 0x11e40df807b08d2) (w 0x30416080450a1a 0x1ee04080db00c6 0x143403d80b90025 0xf7c2c140138182)) (q (w 0x1ee20c80ef0ac2 0x2e401c83850d29 0x1ec0e7816f01f2 0x4c12b87fd0986) (w 0x6fc23c80db00c6 0xdc04080c10a1a 0x6ba009c2c1008a 0xb043fe84c3037a)))) (q (q (q (w 0x84c022801304ae 0x130201bc2570986 0x51c0bf403982a6 0x1094434407b8256) (w 0x30618887568103 0x10fc06dc3630edd 0x224c350828a81bf 0x3c618b889c81df)) (q (w 0x200207fc4250ee5 0x1d1a0a3c76310f6 0x5be3ac87090d9e 0xbda0bac45d0891) (w 0x119c40a417f87be 0x2bc21e41af8b86 0x62e0c581e6815f 0x6ee21784eb0b21))) (q (q (w 0x59a0dfc4990689 0x1c5426586e512a6 0x5c2a8840b1166 0xac32a81bf0a0e) (w 0x136c005800d001e 0x97425385a910fe 0x22c20b3c2971006 0x1eb413b88f90fa6)) (q (w 0x5c1a28551033e 0x21fc0b385050a1a 0x1fc025802b0b52 0x974005800d001e) (w 0x59e14b84db094e 0x73c2ca84c10a02 0x2c007800d0076 0x1afa0dfc5970912))))) (q (q (q (q (w 0x86a02ec05d03ea 0x164c10e41c79002 0x8a408187ac83ab 0x942d48027027e) (w 0x1fc025802b0fd6 0x10b4006800f0016 0xfcc34b4103895e 0xbd411284f905ca)) (q (w 0x4fe007800d0016 0x179a09bc507026d 0x2c081862f027e 0x219a081c00d001e) (w 0xeb209fc2570a26 0x3e20f1c41d0a26 0x64405281dd0676 0x19ac160827304ea))) (q (q (w 0x3c01a844d039e 0x240412e800b001a 0x13040fa8166806b 0x73c10e85010882) (w 0x34007800b0076 0x40c24481d50386 0x18e43e383050a96 0x3c005800d1012)) (q (w 0x3e6081848904ba 0x87423885070a01 0x152c07c84210a9a 0x3c005803b039e) (w 0xa7c24440f9801a 0x240401a80f90206 0x7540e18901052e 0x40c4048488806b)))) (q (q (w 0x3e416f863881f3 0x3c006800b006a 0x141c41e8500806b 0x3c005803b039e) (w 0x1c5431740f9801a 0x18e424f84af05da 0x152c2b486f10b52 0x2c01d81cf0a02)) (w 0x40e10d800d001e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,9445872513348911431893),(3,35737886384167),(4,270367),(5,113261375897747),(6,113261375938718),(7,113262785314974),(9,905329640121639065),(11,1080970574069645424),(12,129758144454851),(13,145140366901257),(17,5704826902),(18,745534),(19,745494),(20,4899495972),(21,106663500726279),(22,139104127639745),(25,696327),(26,927847637788729502),(27,72846340961473636802568345),(28,123160269275287),(29,109414427410578),(30,129758010237125),(31,145138219417609),(32,12396644407632502292552),(33,13423018121),(35,136904634491092),(36,5030532815756409343310322390450324),(37,106663500726277),(43,237712598388855283939478208516),(44,7584079951),(45,7449755727),(46,1139541563380555949),(49,13691617436),(53,14942214005766452543494),(54,319523),(55,30789882658838),(56,122105640144514822642663456),(57,106663500832914),(58,106664373272722),(59,113812473921682),(61,123158188531867),(63,106663500726289),(64,14631469139),(69,35738087784470),(70,1071986469458370723),(71,4362510374),(72,925743),(78,7969822190145497145480),(80,1269911),(83,1121528813467279513),(86,18776927656597554358921924727409786884),(87,414377900465430553),(90,10182836931263069331474),(91,1080992567657357396),(96,119859653066815),(100,810737553594581141),(101,1080992568463392840),(102,1071986469458518211),(103,16913350755),(104,544971293200793622),(105,532511),(109,138551887568965),(110,7584178250),(111,1135017062965067796),(114,51682549948447),(115,3136198711703888928790),(116,1053958874460487732),(117,131952670105653),(118,959374476527968306),(119,837753097735831590),(120,12886425663),(123,16711901396),(124,72846303955380653681524798),(126,8633932013241286017178),(127,123159530176595),(129,626470203987908991827177750686),(130,85216312385589),(131,14499438098204019703812),(137,15436611678),(141,127961291594075644193300841144209903845382),(143,3758530580),(144,46734747664413),(145,105563922063512),(146,102265185853589),(151,292768064398008357),(153,10625756950164750401559),(154,6510305350),(155,8892389116447317893286),(156,123709756498079),(157,53881573171235),(158,136905305702494),(159,8892402623947866644649),(162,5704687641),(163,16913268928),(164,2398355983549021437997),(166,128654941421636),(167,13893099706),(172,30789882716180),(176,62128917127216),(180,10625756950164884652056),(181,8301994184006326198322),(182,16913006655),(183,1008911882130751584),(186,136904298897556),(190,9445872496855297253523),(191,139104127328449),(192,1008911880453062808),(195,876612),(196,3959881766),(197,574473698252238837059125829768),(198,1058472919582498986),(201,7584178267),(202,4899495944),(203,35737886408735),(205,1062978720179380399),(209,10773132750418941878306),(213,9445818463005819003055),(214,9150593983987880329397),(215,1121520015763841193),(216,1085497268340482223),(218,4362412067),(220,1324083581899038754),(221,7181197362),(223,39549299795517509540864408675836436533),(224,105564391546937),(225,1117005968963780728),(226,77380587629354282248241298),(227,927847088032825438),(230,1121528812863496361),(231,113261375971486),(233,98967321247761),(234,136903023509662),(235,136352327729215),(236,1071985917353828522),(237,8265006138411358552102),(241,72846082639502610793832584),(246,1342130966160039973),(247,138550546071650),(248,77380587588830130530107572),(249,1071986469458256035),(251,131957100380254),(252,1058459173606678686),(255,102266259726498),(256,153823748644447769285148617247410628902916),(257,128655344124075),(260,8597182657876746256542),(263,70125077028004430244774040),(266,72846340749793457857699976),(269,927847088032825408),(270,126457663045790),(271,1765445142078300166),(273,7181082665),(274,139103993340097),(278,7382482975),(279,129758144225455),(280,129758144315567),(281,1468226810340245570),(283,131957100634304),(284,1062978709038260277),(287,25692219556204164505796614),(290,11215908654132681343016),(291,3320792278522405650501),(292,11216124835161333661736),(293,954862085169905721),(295,15436611647),(296,900818889641361465),(300,130305752400028),(301,918833841128644764),(312,3136315825087020687397),(316,14315105791298295660616),(318,614091105568215146606508966081),(324,69516112662215539636289564),(326,3959734294),(327,140754468872427),(328,98967321321529),(329,1116991671687913513),(333,1116976278525190201),(335,901217),(338,77380107905920324871979168),(339,382841706011574297),(341,6510305345),(343,1135006072345403430),(346,1157548814259364036),(347,7181344845),(351,954868686601961556),(354,5192893617573409751573961408782527),(355,9445746397715535241369),(356,1040442578087477443),(357,1486240109874995269),(363,112161730027669),(364,139104395993269),(366,8191340774156913901748),(369,13691789499),(371,13691740341),(372,1067465274222354596),(376,13691789493),(379,16980213953),(381,16980213941),(382,140754468823221),(384,9298230999066430881948),(385,65289410719595254227607702),(388,436884901942722591),(390,6510313552),(391,62129588150313),(396,7583785007),(398,6308765727),(408,7583703087),(411,98966248038457),(418,927837192025522216),(420,1468227909583437895),(421,136352328220729),(422,35738289111057),(424,1053965472335724640),(426,7382507551),(427,6510305339),(428,1081701851094536381957766235719026983231864836),(431,901211),(435,4362485785),(438,116560312819764),(440,112163609419970),(441,14462607681895216250904),(442,116561924366530),(443,117111613096084),(445,6510092319),(446,1053968769125613650),(447,16117822538780864359883541703590723588),(448,1468216364308684866),(449,1080973869248692309),(452,122608969900226),(453,126457260597442),(456,35737886408742),(457,382836758209175577),(458,130305551278274),(459,139104127639739),(460,1663350721258835474842090330963972),(462,139104127639708),(463,72846562344929316084162736),(465,58829375496245),(467,18776927656597554838654365334486695940),(473,18777069638419865214200294628879548420),(475,878300893853974677),(480,986402131136774339),(483,128656686538949),(485,98966247579705),(489,925713),(492,1117002666804420677),(496,62129588273231),(497,62129789616207),(499,61028600242249),(501,2271892347310466959826367002312710),(502,5503574089),(503,864793395116884020),(504,151101157320973956529585083268699386937350),(506,9335011876332646129820),(507,76169411041232688092758165),(508,131407344656581),(512,279807697474833153467206565894),(514,130857655681180),(515,436900847008981065),(518,62129789476909),(520,7181344821),(522,1080962874736508985),(523,10322925855597931044170927991308217985349032476678),(527,633898146676441619514552549552),(528,1053955574180593770),(532,16980517057),(533,139104396091548),(537,837768496938655802),(539,132507057873052),(540,28110661563311823107014692),(554,129207717552335),(556,6308806681),(565,237708063293524586463538315270),(567,1008908583192756275),(568,1080977171944816752),(572,70126220762172394527023240),(573,423388948615307290),(575,3615944675205281366052),(580,1008919577906888800),(586,118780540864369113610452996),(587,436895898602479645),(592,1085498367852232860),(596,6510313503),(606,15034212570),(607,138554572136555),(611,1071985916682657955),(612,7084234306636361457720),(616,1153060609002791125),(618,160532120567848),(619,117111478722713),(620,1117009269243183173),(621,8120606751),(633,140754468872341),(637,1058448727910678691),(644,8301940156211544694937),(645,30788473266184),(647,1080992567657922672),(651,1035933479492067385),(652,954868684320047163),(653,1071984270166769703),(654,105565196378164),(657,123157383282747),(659,579387977797812130688010534940),(667,8892402629444485013660),(673,140754468823233),(701,12886425710),(728,105180088486705591241703452),(740,138550546071589),(742,7584178273),(743,876580),(744,139104932995308),(745,6174711828),(746,14647012050793696116740),(747,53332421386299),(748,14794586003383372529668),(749,14794631044877875544068),(750,7584178270),(751,6577365042),(753,117111142154293),(754,3252489),(755,138552290951326),(756,1541621601013594069809542570573828),(757,153820591362847167424425154577499483668486),(758,14794640053176776130566),(759,14942204997467551956996),(760,3219749),(761,14351918195407746891782),(762,414377900465627165),(763,14610172612439680614406),(764,3219755),(765,3219787),(766,15089787958356128956422),(767,98959805005829),(769,837768498012176421),(772,14462679717496471388184),(775,1564766),(776,3219805),(777,3252517),(778,6174711876),(780,50583239802953),(782,7084360464603955445812),(783,3318091),(784,144294678707940634540855947847929140830226),(786,6308904985),(788,12483723315),(791,981891382267494490),(793,3252551),(795,3187019),(796,873800593164091450),(798,70729318594896708802592836),(799,7181344841),(803,873787398823288983),(805,1071986469458632909),(806,13691617435),(807,954868680696004658),(808,33853833938201710994522118),(810,927851486079336520),(813,128655746121796),(814,140754468511931),(816,14698406047),(817,98966248267922),(818,810733705035440277),(822,14698537114),(824,5),(825,8892344072204908503200),(827,140754468872379),(833,1053947874042003513),(835,4362534929),(837,139104395993275),(839,8892344072205176938656),(841,8707921659766498492578),(843,954869784503271508),(845,7181393970),(846,1035933479895204008),(850,77380144857966264442167465),(852,15034212527),(853,1080995317645312223),(855,12886425694),(857,15705358404),(859,136904298897604),(860,138554573168797),(861,306275564543836180),(862,1080980472224153698),(863,1139541563380416668),(865,7382720591),(867,131403384914083),(869,131954281152575),(871,4362559513),(873,12080947362),(877,139104396091541),(879,9445872513348911407290),(884,16980213947),(885,7584047183),(886,6308929558),(888,7382507579),(890,140754468872373),(894,105563317805113),(906,1058467972921122988),(909,4899495958),(910,46734412161094),(911,8855500134100697309386),(913,1080992565510340720),(947,9445854489604955381913),(970,131957100691567),(980,118761551593493),(982,14462598659850004201478),(983,1582191371073917402547305542893572),(984,901179),(986,252230719546662932),(987,1080994218401947820),(988,1724175665335251888982071854546948),(989,14351864145614343290884),(990,14352066847730554765318),(991,14499483139698522718212),(992,6577340469),(993,72846562344937562890952873),(994,123709353566356),(996,122060489056403),(997,140754468577483),(998,7382851658),(999,7382851626),(1000,1071985917487964323),(1001,1769969080590188548),(1002,53881774612516),(1003,6107602949),(1005,3252519),(1006,6510305342),(1007,1826878),(1008,118761551667395),(1009,128658296160306),(1010,696325),(1011,77380144655278989221634208),(1013,671823),(1014,794686),(1015,647230),(1016,118761551667401),(1017,136352327213109),(1018,1613931),(1019,1736709),(1021,8120606725),(1023,508960090515644448),(1024,770113),(1025,794689),(1026,983045),(1027,901185),(1028,794683),(1029,9445854494552757969056),(1031,16913350724),(1032,14228742341),(1033,6577365065),(1036,16913350692),(1037,14315015698961427202052),(1038,32439351549988),(1039,544971292999589924),(1040,46733808017433),(1041,9335169525961855860923),(1042,35738289086486),(1043,62129789739081),(1044,16913170515),(1045,508960090515800137),(1047,123158187999326),(1048,3758530596),(1049,113811936993429),(1050,3758506015),(1051,6577365045),(1052,129205166956638),(1053,770107),(1054,1957950),(1055,15436873920),(1057,508960089911664710),(1058,14647012060140618694660),(1059,66524614664214),(1060,427885949964443656),(1061,62127776210985),(1062,34088820318234),(1063,136354475212895),(1064,140754468823227),(1066,864793395117564060),(1067,35738087784486),(1068,6308831299),(1070,31),(1071,131956428636255),(1073,483354),(1074,1085498367852257482),(1077,7382769755),(1081,8560293671679284551816),(1082,15436873823),(1083,9445818464106941358256),(1084,745542),(1085,16913268831),(1086,794655),(1087,61026653847599),(1088,252230719546728493),(1089,9445818456959444689056),(1091,123157785337914),(1093,864793386795024406),(1094,574473698252256850358123643016),(1095,7584178238),(1097,34088820342822),(1098,15034171487),(1099,98967321780281),(1100,864790095776915513),(1101,138550545940542),(1103,131955623329875),(1104,53332018872397),(1107,7181320242),(1108,6510329873),(1109,2064633),(1110,6577414194),(1111,46734411997225),(1112,6577102889),(1113,508960090515644445),(1114,3959881750),(1116,5503361059),(1119,6308765755),(1122,131957100331102),(1123,7584178235),(1124,7181156399),(1125,900818887225417780),(1127,128657827389637),(1129,4563836969),(1132,382836758209249309),(1133,382838407678042141),(1135,1080992566315180096),(1136,5704851492),(1138,50583239565331),(1140,136355146301539),(1141,46734747705364),(1142,14499523693536048365572),(1143,1080992568462663776),(1144,382851052867067929),(1146,1080992565509873716),(1147,128654940856372),(1148,6308405267),(1151,14499546182396724600850),(1152,927840490963058740),(1155,14462598669197799194630),(1158,123709353795737),(1159,140754468577477),(1160,98966449619093),(1161,959374484850303128),(1162,14698496159),(1163,62129789575241),(1164,53332018634781),(1166,2287662005008608698387),(1168,7584178218),(1170,13624737989),(1171,118761551651016),(1175,1139543212849717450),(1176,745537),(1177,1053947878404079679),(1178,1751954682080706564),(1180,3758506031),(1181,30789882757165),(1182,925775),(1184,7382769743),(1185,7584096335),(1186,382841706615603229),(1187,5704917069),(1189,7583948862),(1190,6308904991),(1191,3959881753),(1192,53882445512727),(1194,6577152056),(1195,4362510361),(1197,16912957503),(1198,122608030015637),(1199,35738087759904),(1201,1053965470993432682),(1205,900825491073204287),(1206,123158188113984),(1208,1053962722549907605),(1209,66524010659860),(1210,15436562526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c0b3c3111079 0x7d629c864a83bb 0x1a5c228871d0765 0x12dc31c8209116a) (w 0x7d40e386e9093e 0xac49e80250c5e 0x86c188829d0096 0x70c007800d0016)) (q (w 0x223c210404b83aa 0x143432a81dd0096 0x2c07c80170206 0x86c188800f001a) (w 0xd62f3821d006a 0x46c22983470769 0x1a5a025c42d095e 0xb64268863d06c6))) (q (q (w 0x1fb431784890b72 0x11c42828655004a 0x201c2a5854d0a02 0xc4401a803b0842) (w 0x73c006800f043a 0x1ba40ff40f98016 0x14b4295862f077e 0x140428f8533004a)) (q (w 0x3400783110076 0x3e410e800b039e 0xe3c0b381d5006a 0x1ba424f82088207) (w 0x9431781f5038e 0xec403854b0a02 0x340078311064e 0x3e410e800b039e)))) (q (q (q (w 0x624367841682cf 0x1ba425384b70c72 0x154431781f5038e 0x141400b8025128a) (w 0x1fc015854b0a02 0xd1415883270076 0x3e40e78311006a 0x19540ea81c3043a)) (q (w 0x2c0b386970206 0x5e403800d001e 0x148c31c805d037d 0x86c17a8901044a) (w 0x2c007800d002e 0x152c01a81d50386 0x153421484708057 0x5c10d802b0842))) (q (q (w 0xbd411189008057 0x5c10d8035068a 0xbb438a8894806b 0xac2d4849f044a) (w 0x5c10d80350842 0x5c3d88638802f 0x3c006800b0056 0x31c224400b8bce)) (q (w 0x11241ef82d6801b 0xf7c222400f888a 0xae42e185a0802f 0xd616087e68057) (w 0xee2d482290b59 0x176234804503c5 0x1fe41d844f1169 0x31e483822d0f59))))) (q (q (q (q (w 0x138426f841d08e5 0x158c2b0800a81f3 0x10c0c581e48207 0xc0a0b3c51108ca) (w 0x112a0c4c17b08d2 0x12bc41d418b87be 0x1dc03a800a837f 0x1de06a802680eb)) (q (w 0x77a039c07300e9 0x1ca03ac50704ae 0xaac3c040bd817a 0x71e0aa800a8387) (w 0x73e083835b0f7d 0x2a0eac4e90371 0x13020eec55d0abe 0x16d43b341df87fa))) (q (q (w 0x1da44b5888e83c7 0x12cc16541f58ed6 0x7ac311861f00d6 0x12bc31241ff87d2) (w 0x83a104c7010e62 0x70c3c540a7814e 0x146a0e1c5930eb6 0x132439f420f86f2)) (q (w 0x87621987428437 0x8ae27a881d1195 0x1d7438682a70eed 0x13ba116c8f709ca) (w 0x8ec19580850f72 0xa1c0d9809b014e 0x61410282d51126 0x1464019822b0322)))) (q (q (q (w 0x17fc10e822d05a6 0xce078821b0c52 0x223204dc0a300e5 0x11940218395002a) (w 0x1124230844b0b3e 0x51438240158b26 0x20401982090796 0x45410e85190386)) (q (w 0x164c023842b05f2 0x1bd429f86db002a 0x174429985b30cee 0xcc0f181c28067) (w 0x164c023842b05f2 0x1bd429f86db002a 0x70a019c5d10b66 0x5402380331016))) (q (q (w 0xbe437a853f0b26 0x10ac2d9812b0db6 0x164c34e40158ba2 0x16cc17c86f50cee) (w 0x5600a85d10856 0xce3ab830b0e89 0x11a051c4f30891 0x5428185b309a2)) (q (w 0x140c288869c814f 0x4ae2d98677002a 0x97409585430fc5 0x4ae2d980150a06) (w 0x140c053842d0f01 0x1fb43bf40a7802a 0x140c0958734828b 0x16cc37a80a7002a)))))) (q (q (q (q (q (w 0x1ba40be81c4802b 0x29e07b800508ca 0x1aa4260866101f9 0x4ae08887c90cda) (w 0x11141a985930d65 0x198c008812a82fb 0x5f423287f50896 0x4605385b505d6)) (q (w 0x1e3400a84a70279 0x4600880a70b6a 0x1b7c4b8859b0891 0x9fc17f40a78022) (w 0x1b7a095c12d0426 0x29c22280110b36 0x1f420f401181ee 0x170412b846102ce))) (q (q (w 0x1f628882c3039a 0x217c41d82e50e99 0x1faa053c7a5098a 0x59438840f7884a) (w 0xa9209ec7930ec6 0x364376416582f2 0x24e049807282fb 0x1ca04fc09f00e5)) (q (w 0x2e403941118222 0x2ee05d80728173 0x1282039c0bf00e5 0x236c1f840bf8ab6) (w 0x71614c84168387 0x78e3c9840b0f49 0x13c42778199039d 0x186c0dc41cf8fa6)))) (q (q (q (w 0x162c2c7847e840b 0x98c05582768413 0x154c18985aa8437 0x8ae0d08830843b) (w 0x22e2049c3bd0125 0x1692104c1990412 0x16d422e844502fe 0x8b62c9874882ff)) (q (w 0xd211ac4ed0871 0xc7201ac17b0b8a 0x18a44b9423b8966 0x936394822d0e9e) (w 0xdca129c58b1025 0x1541e781cf11a6 0x9fe0d084f684e7 0x12dc4a642819036))) (q (q (w 0xa9e0818582854b 0x1e8201ec03d0d6d 0x16aa15cc7a51242 0xd0c27742d78a3a) (w 0x115c3d6810705e7 0x9a411387eb10ba 0x6d4145858d0b1e 0x1b44334869f06ce)) (q (w 0x35416b872b0a3a 0x1cac14887130e02 0x17cc3de86c28523 0x23bc3d843038476) (w 0xc962c98794863b 0x11a195c7f50889 0x93c0124005800a 0x1b1c2b5433b8f02))))) (q (q (q (q (w 0x111406183f4867f 0x4b403143418892 0x13a409d43438426 0x245426084808277) (w 0x8c41df82e2868b 0xd3e28386a48463 0xd6e360868d0f5d 0x1b7a1b0c45b0ce5)) (q (w 0x1fc4031436990a2 0xf0c0d8800a86e7 0x91619882448363 0x1bca158c2b10d0d) (w 0x164c37b438d87a6 0x1bdc15681d2872b 0x74e36881c90b26 0xac436c82f50df5))) (q (q (w 0x11120e9c1d3072a 0x74c14442b186d6 0x13c034804d00a2 0x13820e9c06500ce) (w 0xc14178841b0fbe 0x5ec1c685c5006a 0xa7436886c90db2 0x74c36682970546)) (q (w 0xb7c40486d48743 0x1b421d0c3a10dce 0x1b621d0c3a1052e 0x22a21d0c3a1053a) (w 0x142c36443a5894e 0x1b340418085006a 0x1b641c683a103a6 0x1f3429343a98622)))) (q (q (q (w 0x13c2ba86f30362 0x194028804d0112 0xec4043806900ce 0x21e2408483021e) (w 0x120404382e104b1 0x169c3718483021a 0x1b9c265849f0946 0x22418886d90752)) (q (w 0x2142854087810a 0xd32042c3a10106 0xd41c641b18742 0x6c436c80850d92) (w 0x1b9a042c1d30d9a 0x21c0428259874a 0x21e0d886d8810b 0x141c08185c50589))) (q (q (w 0x1b8c1e986f304b2 0x74c3668595004a 0xc84191800b0b2e 0x21418281b10db2) (w 0x1b9c09f838c810b 0x1b343d888090a96 0x21c04286d503a6 0x21e04286d5062e)) (q (w 0x20c04488491169 0x1b7418b83a10b5a 0x20e04286d5010e 0x62404e8153058d) (w 0x21602282c102f6 0x1a414480830729 0x134028806500ce 0x6f4369404d809e))))))) (q (q (q (q (q (q (w 0x13e19e81e503ce 0xe62028c4a70e65 0x3dc2d6803b0506 0x19602686ed01ae) (w 0x12033c2671089 0x16023845d0b6a 0x342034c5930d69 0x1b04018802f0622)) (q (w 0xbc146406980d2 0x1a9c17286a30062 0x1df2017c6c500d2 0x17343bc40318ba6) (w 0x20e132874e80d3 0x1e6a043c15103bd 0x59a044c593002a 0xb0c12b855f08c2))) (q (q (w 0x3a03ec07d039a 0x249438f84870a76 0x441b4859b088a 0x3e2c98047002a) (w 0x1f4422583c1013d 0xd1435583fb07be 0xefc24387150e3e 0x164c02382e300c2)) (q (w 0x2744048748813b 0x3e00788aa813b 0x1d62008c0111155 0xb8c1164153894e) (w 0x164c41f41678a46 0x164c16f89748313 0x6c62c9878b094e 0x4403e809d0f15)))) (q (q (q (w 0x6c40b38593008e 0x11c00784610fe2 0x27a007c1890b26 0xefc1fb8343067e) (w 0x1c7c11782310a5a 0x2240ba80050032 0x11c09c800b03f6 0x18a03ec59308aa)) (q (w 0x1f404ec3df042e 0x1cd4075822d025a 0x164c02386b702ea 0x7ca04fc00f0112) (w 0xefc03181a7067e 0x27400c871f00e6 0x1adc0ba809f001a 0x164c22a804708ba))) (q (q (w 0xc0204ec00f0112 0xefc0d282e7067e 0x6438f802b00e6 0x11540ba8005007a) (w 0x11c22e800d0112 0x96c17440198b26 0x3415e801907be 0x164c023845d0d6e)) (q (w 0xf7c10b85488033 0x164c02386b7000a 0x1d6a002c00f0112 0x249411681af0472) (w 0x1cd4002871f00fa 0x1adc044809d0032 0x442c98047001e 0x3e026881a800b))))) (q (q (q (q (w 0x17ba008c04d0f7d 0x1342ed4019809a 0xbc026806a8057 0xbc02685ec807b) (w 0xbc02685fc808f 0x13401785f280d7 0xbc02685f680fb 0xbc02687ac8113)) (q (w 0x27e01787ba813b 0x41a075c02f0ba9 0xbc2ec4107805e 0xe01780028273) (w 0x59e017804d06b1 0x5d6026802f0385 0x12520c4c02f0fa5 0xbc47641af809a))) (q (q (w 0x70e017821e8363 0x46e017804d0235 0x736017804d07d5 0x74e026802f0bd5) (w 0x796017804d0f79 0x19420f9c02f1269 0x15a10fc04d005e 0xbc11f4057809a)) (q (w 0x134056422f809a 0x1342f440ad805e 0x8e601784008463 0x806026802f0401) (w 0x716026802f0389 0x11aa11fc02f074d 0xdfa12cc02f009a 0x12a12dc02f009a)))) (q (q (q (w 0x31a025c04d005e 0x7fa063c04d005e 0x73a0ffc02f009a 0xc0a0e7c04d005e) (w 0xa02141c02f009a 0x1341394281809a 0x1341ad4273805e 0x1960178064809b)) (q (w 0x22aa017c02f00cd 0x5c031406782fe 0x164c033833a802f 0x164c19d4067800a) (w 0x27c007417f800a 0xb9417a837c813f 0x89400280670102 0x19e2c9817f1156))) (q (q (w 0x20618b82e50459 0x542d585430649 0x181200ac0810b6e 0x5408940818272) (w 0x1403388950b26 0x560758088800b 0x1c92002c0051155 0x1cda033c8970526)) (q (w 0x2b20bfc79f052e 0x1f413c415d82ba 0xa262fd809c84f3 0x222149c0730891) (w 0x121444a42bd8c66 0x191c07d42c3893e 0x154404e40fb82e2 0x13040a5810082e3)))))) (q (q (q (q (q (w 0xeb201cc8730072 0x1ed2080c3870826 0xa743af414b855a 0xe0018204855b) (w 0x27e05580b3013d 0x272102c5f90139 0x7ca162c23b0076 0x124430a42c791f2)) (q (w 0x4a40c0430186ca 0x60612084d48253 0x42604b81190211 0x2d605a81390c01) (w 0x1e6208cc095050d 0x443044303800a 0xdbc05e80628643 0x225205ec4450892))) (q (q (w 0x1bb216ec49f05ba 0xa1e06c82870286 0x1642191c05b07c5 0xbe1ae84ed005e) (w 0x60c0e5800704b5 0x9d442b832d11f2 0xa7433c8309103e 0x143c3830704ca)) (q (w 0x4e430641cb8e8a 0x60c06b811d0266 0x215c045895f0d9e 0x16e414787830376) (w 0x207c33c81cb0efe 0x1e1c154825f04ea 0x4ce3a28789000a 0x4740e1809711fd)))) (q (q (q (w 0x12dc196832f109a 0x97c13a83270066 0x143c382a90e8a 0xce3c282cf0266) (w 0xac023840307c1 0x864310810b0c0a 0x21340c28131012e 0x52440f867905a6)) (q (w 0x9d408e8033065a 0x1e1c154832f04be 0x6e2015c307000a 0x99c142403380da) (w 0xa5c3c3409780da 0xbc2085c731000a 0x4c60bd845f0d1e 0x14ba099c7e10525))) (q (q (w 0x18400b844507ae 0x52617a87888273 0x173a0bcc179086d 0x6242c84183833a) (w 0x1e220cec0d7089e 0x3b43b841bb844a 0x9d42788353045e 0x6ec3c184e5030e)) (q (w 0x524398874504be 0x6ec0a4810a8377 0x24e2085c78905ca 0x220c17b414984ba) (w 0x5a419741bb8b8a 0x72e16c87308387 0x8662c084d30b05 0xa4a117c3410175))))) (q (q (q (q (w 0xac405e425b8562 0x1d1401581ca817b 0x1d5c3c287890d16 0x47419041cb8216) (w 0x9d40cb83c901c6 0x209412e86e9065e 0x111c1a0837081c7 0x47602f845f0186)) (q (w 0xac11580e30e89 0xa743c484c50cf2 0x1d5c00287870622 0x45c056402b8216) (w 0x218c13287ef106a 0x1d141e4832f065a 0xac39882eb05f6 0xa7418881cb0f12))) (q (q (w 0x1d5c00287870cf2 0x98c46c402b8216 0xf441ae800f01d6 0x38e2e98159087e) (w 0x15a085c12f09e1 0x10fc21d80ab04e6 0x45e1b1825311e2 0x23aa097c2a90456)) (q (w 0xaa446c80b30b1e 0x516015814482b3 0x1dfc17288090e89 0x41a015c7890056) (w 0xb1c3214095812a 0x68424e827709e2 0x98c075419780aa 0xac06081448397)))) (q (q (q (w 0x26604c81188057 0x1122060c2a91275 0x8b43a74119845e 0x8b61ff800a828b) (w 0x622111c2230eb9 0x88c38b422f81ae 0x7ae10281ea8447 0x194a0aec16302b9)) (q (w 0xa6c3b0416380d6 0x10a102c0050dfa 0x1652021c1e10582 0x1438741e1800a) (w 0x98e002873a84a7 0x11d213ac0050ef5 0x143b64293800a 0xac600287a68537))) (q (q (w 0x1e7a163c0050f45 0x142e54307800a 0xc8600287608613 0x1c92192c0050f21) (w 0x14166433b800a 0xcf60028822859b 0x9f219fc0050fe5 0x140d6427d800a)) (q (w 0x75e00281d6835b 0xf62024c0050091 0x1426c4341800a 0x3e600280f88687) (w 0x1321a2c00511d1 0x14041404d800a 0xd36002884e8107 0xd2a033c00500cd)))))))) (q (q (q (q (q (q (q (w 0x140bf434b800a 0x5fe240802a800b 0xa6a125c24b04e9 0x1a0c183425184a2) (w 0xd6e28b830286b3 0x2012156c2ad058d 0x141408043698ff6 0xde28680368203)) (q (w 0xdca04fc01d013d 0xabc158437188b6 0x28e2dc80a2855f 0x592115c2a90455) (w 0x19c40e7416580be 0x13e19c804e839f 0x522042c4630109 0xf441394149852e))) (q (q (w 0xaa61df802a84e7 0xaa19cc3c50055 0x12e401543738786 0xdfe25d802a86fb) (w 0xaa1c3c3bb0055 0x434015410f821e 0x446088802a821b 0xaa1c6c4830055)) (q (w 0x11dc25e402b890e 0x37e21380de872b 0x92211ac58d0469 0x14c1394245848a) (w 0x28e22f80a280a7 0x5de0bb842b0b49 0x92614e82990675 0x19a139c6470015)))) (q (q (q (w 0x41a14cc337006a 0x101c0ae439981ae 0x5760b0840b0996 0xe320b0c203031d) (w 0x1fc207ec0fd0d52 0x49c42a420388c6 0xfe41c682fb073e 0xe7e46783d7124a)) (q (w 0x233c1e388330719 0x5fc4ae802a8743 0xd3e2dd834e874b 0x1ba21d3c5551281) (w 0x8840f543a98792 0x95c021807483d7 0x1d614a82528087 0x40a14ac3050069))) (q (q (w 0xec141417382e6 0xeae088838c8507 0xa94119805b0579 0xaf6216835f0076) (w 0x6ea1d6c5bd09c5 0x106c0a781ab038e 0xbdc17c82e50856 0xdcc295414f8b8a)) (q (w 0x6ee14b873c8357 0x81c1e783310461 0x13dc09085710ae6 0x92c1b184250c2a) (w 0x7241a5832708be 0x71e03382970cd2 0xeb40b283dd00c5 0x89447a41658b7a))))) (q (q (q (q (w 0x5ec10b8165038e 0x94414b84150696 0xb447a41c78376 0x105412881bb104e) (w 0xd2c14b81c70e66 0x81e016834a838f 0xa5c26280510bb9 0x15141ee83ac84a3)) (q (w 0x1ccc0bd8469042e 0xd2c103800504a2 0x1cf40e38297082a 0xb415841c7852e) (w 0xcaa103c34b038e 0x1f04212827508c6 0x98c1038005068a 0x6840084207838e))) (q (q (w 0xd141ce811511c2 0x117c125834309de 0xc940bd821702ca 0xb1c402840b0812) (w 0x71c103829b04c6 0xb41a241658696 0x15dc0d08244805b 0x189c0b2802d09e2)) (q (w 0xac4163807d013a 0xc9c03381c904c6 0x24f442e834b038e 0xb60e382c70122) (w 0x13606c80d70099 0x36600581f90319 0x1d619b807504c5 0xac40b2c2f90855)))) (q (q (q (w 0x6ec1a58075005a 0x1d41a5802d02ca 0x5ec0a7873c805b 0xa5c03a834b0532) (w 0xb94404872882cb 0xd2c0b287330e7a 0x217404e4165852e 0x7a435f418d81ee)) (q (w 0x1ec416980050a96 0x18a43948317118e 0xd2c17b805f05ca 0xa5c39e8165082a) (w 0x13e0278084800b 0x21629582a900c5 0x16a20b2c5650355 0x6ae048887d02e2))) (q (q (w 0xb8a0b8c55302e1 0xac20ddc52b0552 0xd5c0a241c7800a 0x13140e3802d067a) (w 0x231c0a241e9800a 0xac043817e83f3 0x7e418382a90a56 0x131419e81e905ee)) (q (w 0x14163802d0696 0x54406c4087838e 0xaa4349802b02fe 0x16f42d240d982ca) (w 0x21c192802d0696 0x13a043c005038e 0xc92027c50d008a 0xce42954165853e)))))) (q (q (q (q (q (w 0xd40a782b083d3 0x21c033807502f6 0xac203ac0050696 0x19c1a58303069e) (w 0xb60028087005a 0xb42a5807502c9 0x14dc0884005800a 0x9d2016c10d03d2)) (q (w 0x19e183829b0c7e 0x5fc1c687cb0c99 0xb2203ac5a5042e 0xb9406c408786d6) (w 0x17e030805f073a 0x112c26783d702fd 0xf5c15a40d98892 0x364488802b071a))) (q (q (w 0x3960a180e4829f 0x6b42d283df05f5 0x59648684d70612 0x5ee12481c10641) (w 0x6b61a6829d02a5 0x243417580f10b5a 0xbac1d241f9840a 0xc2417e42078f96)) (q (w 0x94615483a48497 0x7da031c13300c5 0x64c3a64133895e 0x12bc01288bf1266) (w 0x1d740c9875e83ef 0x237c2d441f783ee 0x23bc3784297917e 0xe8422242998e8e)))) (q (q (q (w 0x233c1c6429b874a 0x364487429f8056 0x1e40b040d98896 0x1cc07781250366) (w 0x4ac2678387071a 0x36414d83a5040e 0xbac07881f903ee 0x1122039c2d905f6)) (q (w 0x1fb40b740798536 0x1ce17580f100e6 0xbac15483a501b1 0x3c401240d985f6) (w 0x1cc06c82eb01df 0xaa43ef817e81b3 0x1cc17d82eb01e2 0x12cc003821e824b))) (q (q (w 0x1f7435781db0eb2 0xbac0fc812501e2 0x364184856d0a42 0x1d32003c07305fa) (w 0x94422440738616 0xb4423e40d980f2 0x4ae4868006824b 0x5860bf849f0d5d)) (q (w 0x364225853d073e 0x1c06282eb02ca 0xbac078802505f6 0x5440ee852a800f) (w 0x14e4154817f0056 0x1c17e8309004a 0xbec09582eb01e2 0x3161858746800f))))) (q (q (q (q (w 0xaa06cc1eb0f9d 0x53c3e5865d1226 0x24441bb412b8dd2 0x1abc24f838d02fe) (w 0x4cc0a7c0070256 0x12c049852a82a3 0x8a40b888390bf6 0xd7c25782a50a96)) (q (w 0xf241678521085a 0xe5c01286cb0dd6 0x5440a780ef0dd2 0x127c01280748097) (w 0x16e434580f10b5a 0x4ac357404b8096 0x1124488838d093e 0x24e025845b000e))) (q (q (w 0x4b417680c90179 0x12c22d80ef0892 0x5fa025c0070126 0x4cc2228925046e) (w 0x4e2049c04b08be 0x1ba422f811903fa 0x249c0bf40bd823a 0x3c4357849f004a)) (q (w 0x24c025845f017a 0x2f6492852e8127 0x24e04980a30095 0x1ba2051c8f505ad) (w 0x96416a41198406 0xcbc1268629043a 0x1f1410180a50dd2 0x1cac39c851d1296)))) (q (q (q (w 0x3840038005098a 0x5aa08ec04b0126 0x1408e81190c52 0x466049804b000e) (w 0x16e420e817709c5 0x12c22f80930232 0x112c492802a8097 0xfba049c12d024e)) (q (w 0x8dc03a4119895e 0x4cc025830910a2 0x476025830910a2 0x1aba095c00703e1) (w 0x49c22589250586 0x4ac2d2839d025a 0x47608e804b0612 0x112c22280c30525))) (q (q (w 0x142061c10d053e 0x47c28e41278bc6 0x6f4280411f8b5a 0xd2c093811e8257) (w 0xd2c08f4127814a 0x49c492817f093e 0x49e0258007014a 0x12408985070255)) (q (w 0xe2424f81df0142 0x5fc03d810f0222 0xa4c492829f07ea 0x30c09384490896) (w 0x126003804b023a 0x941af85a70cb5 0x29408f407b86a6 0x124012835f0b4e))))))) (q (q (q (q (q (q (w 0x112a050c0070696 0x12602480a100f6 0xb6016810f03b9 0x8b203dc2a90056) (w 0x76405f81fb0716 0x11140ab892507b6 0x4a448883b70cca 0x28626380bb0526)) (q (w 0xe2c04d83ff04e5 0x76405f81fb05b6 0x112c149892507b6 0x131c06680a10892) (w 0x941af83050a96 0xbbc03d839500f6 0x1c02485330dd2 0x3b2024c11d0096))) (q (q (w 0x1abc028888704be 0x12c1a580790886 0x24940b04079800e 0x1e602480790896) (w 0x180c394834b04f5 0x10142bc81e70a46 0x29414980f301ea 0x84c05e844b088a)) (q (w 0x24c17f88550416 0x12c003828f0a66 0x3bc03c8049023a 0x3143ac40498092) (w 0x1ba41b782dc80f3 0x1ec3744093800e 0x1ee42883090a66 0x112c48880c901f9)))) (q (q (q (w 0x1ba4177836f0406 0x24c307807b000e 0x20ba03dc04b0092 0x46a049c35f0b4e) (w 0x8cc000c001068e 0x3943f580890c66 0x169c21688790137 0xd7c04982cf0452)) (q (w 0x12c024838f004a 0xc2c082407b80f6 0x1440a98887071a 0x12c00386af093e) (w 0x21e19c808680a3 0xaf2028c07b00a1 0x10b402d80018002 0x8a42d388bf026a))) (q (q (w 0x22431983488127 0x4d4216805b0b22 0x24c39f825f0636 0x941af80790452) (w 0x1241c780510232 0x1e003804b00f6 0x1de2024c2610395 0x362025c7770326)) (q (w 0x223c2a680590286 0x204c3bb40518bba 0x66435e80510ed2 0x4ba02cc4f10342) (w 0x1d743b4877702b2 0x1642c684e50bfe 0x4203dc0e90696 0x1d7416280c111b2))))) (q (q (q (q (w 0x139418084af01ee 0x12c3eb80590b1a 0x19c074834b00f6 0xb3c262800705d6) (w 0x1e7427280588023 0x6840cc805080b3 0x19e39784e509e2 0x1ee00384e50d79)) (q (w 0x7d42a6863f057d 0x1ee008800700f6 0x622049c493015d 0x204c0f6858d123a) (w 0x27431180a191c2 0x1094069843f007a 0x1a141b187ef043a 0x1d2c3bb89330eba))) (q (q (w 0x4403d87690f3a 0x58c2ac4011800e 0xa1c057c87f00f7 0xe0c2c685ab0177) (w 0x1dac3bc889f07da 0x4400382ad0a42 0x14841f3807a817b 0x126a05fc7790ed6)) (q (w 0x48402386490752 0x227c1f6861506be 0x1de426283630ef2 0xc5418980bf0ed6) (w 0x2fe0038011017a 0x2f605f80730179 0x5fc05fc2a90dd1 0x2c1cb819a8183)))) (q (q (q (w 0x30e060837f06fa 0x164406b818902e1 0x99445a807f01a6 0x19d401280c30e86) (w 0x212062c29d0eea 0x6244094085873a 0x1fdc21288eb0132 0x943ef80c08193)) (q (w 0x36625b817c819b 0x752074c29d0191 0x215c2ef8945038a 0x1d0413286cf053a) (w 0x5c404487db01d2 0x33406985530aa2 0x68a066c007098a 0x102424d40e99096))) (q (q (w 0xd8c30c839b0242 0x1c06680c481db 0x15da05ec011017a 0xe32056c041015a) (w 0x159c2b2800b021e 0x2f605e85aa818b 0x1594062837f0015 0x2f618880bc819b)) (q (w 0x17e406080a10e7d 0xa942a98171093e 0x9447585ab0b5a 0x1d7c3378521084a) (w 0x192050c0070eaa 0x19bc2d380ef884a 0x3ce18f80070eaa 0x16a424f835f0181)))))) (q (q (q (q (q (w 0x252060c0a101e6 0x216437688eb0276 0x19bc2d38171084a 0xc6c3af80070eaa) (w 0x184448b849a812b 0x18541af80c70242 0xc641b18425127a 0x284060873f012a)) (q (w 0x1c3aa875f098a 0x25600880bd0ea6 0x30a050c29d10ad 0x75414640bd804a) (w 0x874044804d0fb6 0x139c274814501a6 0x72449e832109de 0x139c02688b48183))) (q (q (w 0x24f40bd84ef09d2 0x2f406081450632 0x1c16382750682 0x25418180950022) (w 0x164413887d48023 0x2540eb8010817b 0x25632080ac8023 0x73a060c32304f1)) (q (w 0x1f407180b30156 0x82406981710112 0x8ac21285530aa2 0x2dc47a834b018f) (w 0x19c3bb40b78fee 0x8f44a380c080cf 0x10942b9857106aa 0x143c1c780b700ce)))) (q (q (q (w 0x9840d08050816f 0x1cac21288a70b9e 0x143c05b87550eba 0x30641b8274816f) (w 0xb3c05b834504c6 0x15c2578282816f 0xbac05b4057801e 0x3ce00884c5000e)) (q (w 0x88c120820900a1 0x1462a6861d0ae6 0x1634274809f04ed 0x22c40cf88af06ba) (w 0x1cdc390814d0456 0x226403380510eba 0xc1c187833a80a3 0x14639180510642))) (q (q (w 0x1bc41ae85570029 0x12d4135826d09de 0x13942d68591096e 0x1de444f874d00e6) (w 0x1c3af86890f3a 0x18dc165406781e6 0x10432080dd03ee 0x61c2b883e5079a)) (q (w 0x15ea020c54d0b52 0x3a427b40f58a9a 0x8fc02a8365128e 0x2741ac85f1128a) (w 0x3dc09d84b70632 0x1d2c49984250b5a 0x3d4342875d0eee 0x3cc003806704de))))) (q (q (q (q (w 0x212c12081a280cf 0xe8c3a640e98aee 0x3d63ce889f0e72 0x3f607a838f0081) (w 0x16b425781750de1 0x1cdc3a589330696 0x1d7207ec0fd0eee 0xe3c07a80fd0082)) (q (w 0x44262800700ce 0xc4c012404181e6 0x1e5c29080c300f6 0x1e5a02dc05b01a6) (w 0x227c02d835f0186 0x30a02dc041000e 0x1c3ba80679262 0x1cd41ad80c681e7))) (q (q (w 0xbac07980670d02 0x16e403805b0082 0x12bc033c2a501dd 0x1094337875b0186) (w 0x10402d80070eaa 0x30c0eb802480b7 0x16e02d80410606 0x1cc10f82270141)) (q (w 0x1ce06985210e9a 0x1fc045822f0b21 0xa743fb807f84ca 0x34c0b880070e86) (w 0x13bc27480e88117 0x2b41b2894709ee 0x1fdc07889450143 0x19040b885f1000e)))) (q (q (q (w 0x13142a9855100fa 0x22c0698011071e 0xbea056c04100e6 0x282030c08500c2) (w 0x12050c07d0c82 0x2b4050811500c2 0x152c1c784c50116 0x17c42a985510fee)) (q (w 0x44020807302e2 0x1d0a045c0d3000e 0x9bc1a580c700fe 0x10403981710116) (w 0x24c400387f701a6 0x31c050407380b6 0x12d42a985a7128a 0x193a03fc1710be2))) (q (q (w 0x19bc13288b5045e 0x193c1a381248117 0x9443c83490702 0x2863aa8425095e) (w 0x704102850900c1 0x18d4050808b0696 0x154c152817100d6 0x1d7c39f84250aa2)) (q (w 0xe3c00380730eaa 0x152c02d80410022 0x132035c05b0af6 0x4ec2c8888b09ce) (w 0x9d42128083028a 0xb1c2a98551000e 0x8142848248809b 0x13419f826300c2))))))))) (q (q (q (q (q (q (q (w 0x5141858011004a 0x16c020854b0642 0xc840a286f100d6 0x1caa008c05b00d6) (w 0x1063aa875d0822 0x1d2026c68b0021 0x1abc257849f0b72 0xe32008c04d0022)) (q (w 0x34c057404d8246 0x1d5202dc629000a 0x15ec3f7805b0176 0x87a02dc629000a) (w 0x1ae11d80619272 0x1ce21384930be9 0x1c3bb80690ee5 0x129c10040698022))) (q (q (w 0x16445089191086 0x16621283510196 0x8ac191885d03a5 0x2dc28788a11232) (w 0x1041b4842500b2 0x1440e480a3000a 0x237c4b64041859e 0x1c175804080a3)) (q (w 0x125a020c0690022 0x82404e81670362 0x8ac10e837b1286 0x217c14b874c80b3) (w 0x14414c89630b9a 0xc1a020c0110082 0x4419282c70b9a 0x3240c640418082)))) (q (q (q (w 0x19f407f82a500fe 0xa7418885530ee6 0x1e3c0038759105e 0x31404240518022) (w 0xd7c07b8239022a 0xbb42d4849f062a 0x1442d580790b56 0x1c3b987590082)) (q (w 0x14640180110f1e 0x19a2034c1af0999 0x1aec334407f86d2 0x76010801d003e) (w 0x19bc0a9842500cd 0x14400880070eaa 0x104008824a803f 0x16400f87968043))) (q (q (w 0x1e2c34087750e6a 0x4400f80210696 0x7e00f875b000e 0xd3400f88010641) (w 0xd3200fc011003e 0x2c40e140218022 0x177c13080e3128a 0x181c175834b0e66)) (q (w 0x155c0f285a70112 0x13943b987590cfa 0x12dc25a800701fe 0x2cc2d840418022) (w 0x192402480e306ba 0xea4023808900fa 0x177c13085ab0626 0x104175834b0e66))))) (q (q (q (q (w 0x13943b987590cfa 0x12dc25a800701fe 0xf2424d40418022 0x3ac1ae82fb0c2a) (w 0x19f42ef826d04d6 0x4427280070ee6 0x2240d689450c86 0x1dcc3ac855703ca)) (q (w 0x4425b84b5000e 0x10403c87470b56 0x11bc2ef40518022 0x1c3b9804100a2) (w 0x443c6801109ca 0x2004020c4af094e 0x16643e80ee80a3 0x1d6400387550cde))) (q (q (w 0x10602880410022 0x14621e810908f5 0x1d5200cc01900e1 0x142033c7730556) (w 0xaa417d4051884e 0x7c020855b125e 0x20ec256806080e3 0x1e63a4829d04ca)) (q (w 0x1abc008807110e9 0x2fc295407185d6 0x10400f85330ab6 0x20c078805a8107) (w 0x7c02085210ada 0xeaa02dc00700e2 0x152c24f81e9011a 0x93c29985ab0b5a)))) (q (q (q (w 0x1c6020801f00b6 0x3c43ad80790f15 0x15b4008805b00e2 0x16e0208521003e) (w 0x16c0eb85ad0042 0x3c43ee87468043 0x16e010801105d6 0x974035c31100d5)) (q (w 0x15b425187590e66 0x732038c0050a42 0x20bc213848b0952 0x15b4038806780ce) (w 0x99403540718a42 0x15b403384a30eb2 0x1f743ac40678a42 0x19e18b8067053a))) (q (q (w 0x19c19085d70649 0x44003807100b6 0x1e010801f0082 0xd7445c808100a1) (w 0x4647284270876 0x1edc17b83a50315 0xb9411285a5042e 0x1a00fc0070b7a)) (q (w 0x1a6c3a5402185ea 0x8940108629037e 0x7e00f800705ca 0x1d2020c2e5000d) (w 0x231424f80070b7a 0x12bc03240518082 0x12c21380e500b7 0x8403f8051004a)))))) (q (q (q (q (q (w 0x16c397401f803e 0x14606b80268097 0x7e0038225003d 0x3ac1a480d70045) (w 0x82427380890c66 0x97406c85df0122 0x6740b84023927a 0x20d441d87b1116a)) (q (w 0xa04017821a80b7 0x27403e80890312 0x2ac0f9402f8b22 0x1961b188eb0502) (w 0x13ba033c31d0e8d 0x2024443406b8312 0x19e00f88c500ce 0x1c63c7805b0e8d))) (q (q (w 0xc040398427005d 0x136c12e80910962 0x1440c488ac805f 0x1e3c053800680a3) (w 0x1440d54075803e 0x1400e86290946 0x25d402f82f680a3 0x1c00f8051110e)) (q (w 0x18a403887ed062e 0x1400f801d0082 0x1d4010804100ce 0x21fc4408230803f) (w 0x102c12e88270aee 0x7c21480068043 0x1f0200fc73d000f 0x7c00380cf1052)))) (q (q (q (w 0x6ec0bc80f88083 0x342028c55b0b8a 0x1cac28e81370366 0x253c39480510522) (w 0x1bb41bc804b093e 0xdb406a845701b2 0x14334872f0e02 0x4fc3b7404b8082)) (q (w 0x1c0a588eb0e4e 0x1c38880b104ba 0x1440b6884680a3 0x1c388882901aa) (w 0x1df402580410ab6 0xd140604041800e 0x4fc1a188208097 0x12c2ad83930676))) (q (q (w 0x9d412989570642 0x106002804104c6 0x12e0bf83390755 0x1c00f80cf106d) (w 0x7440db818c80a3 0x7cc0c485e10036 0x1c9c2e485910436 0x6e003825d0d22)) (q (w 0xe14408886506e9 0x6c022805d075e 0xe3c2828469083a 0x142ad804101c2) (w 0x27a00dc051003e 0x2cc055805304fe 0x22e42c8843f09ce 0x6c3b780db0c2a))))) (q (q (q (q (w 0x104070882904ba 0x1df200dc007003e 0x78400d8041800e 0x43421b802c8037) (w 0x14612e801e805b 0x1c3c9887b00b1 0x14400d85ff00a7 0x1462ad81ba8037)) (q (w 0x14e003869100a5 0x1c3be80050035 0x16600382b08037 0x1c3f280230f49) (w 0xa02011c01b071e 0x4403e8591046a 0x52426d825d1076 0x109c3d2802f0dd6))) (q (q (w 0x1c3eb80730602 0x14011801e8023 0x45c02a80648047 0x20a40088121017a) (w 0x6c00e876f01b6 0x8c00f84c5000e 0x14c0208007038e 0x1c15880070efa)) (q (w 0xfb4114807a8023 0x10b4012835f054a 0xc5c41a80608037 0x8e04b81b8803b) (w 0xbe1b08173027d 0x52c052844b0021 0x7bc27b858d06a6 0x1c00f87270b92)))) (q (q (q (w 0x6e34d801a80a7 0x1c3d2802f0ede 0x6c04d405584ba 0x1f74251842d026a) (w 0x1543c984a31076 0x7c0a4825d0022 0x9200dc00700a6 0x6c02ac00702da)) (q (w 0x13e02780108037 0x17e00385c91061 0x1860dd819b0199 0x7a032c0070f49) (w 0xa54142405f80be 0x23e2033c007055e 0x9dc083803d096a 0x64430b861b0052))) (q (q (w 0x6cc03680430372 0x141c34881c900ce 0x136c003876f04ba 0x443d2802f0292) (w 0x83c22c4029800e 0xbe0038711055e 0xe9c0cc84310029 0x33c3d084f10b22)) (q (w 0xb8a021c0070d22 0x216402180510a6a 0x152c01780370ede 0x1d4442e81490b52) (w 0x141c3c9887b1076 0x1e94003801f04ba 0x6c02f801f0052 0x2544423401b800e))))))) (q (q (q (q (q (q (w 0x1d8c0b6825d1002 0x52410f4029800e 0xa4069816d09ca 0x7c00d80070ec6) (w 0xa618988c88037 0x52a01bc04d09b9 0x234c2c683530f52 0x1c9c008845b03de)) (q (w 0x1c42021c007003e 0x1c021804f00ee 0xe640b8404380aa 0x9445c80e5004e) (w 0x12bc42c842d06be 0x7c0038691004b 0x1c00d80430ede 0x10b40008134804f))) (q (q (w 0xe3c000c7dd0946 0x1dba021c0070f26 0x1a442918043004a 0x20240004025800e) (w 0x12340104001871e 0x1dbc415815d091e 0x154c01281c90002 0x1e4c43586eb0946)) (q (w 0x9c00d801f0d22 0x91c06e4001800e 0x8600387a1101e 0x18417086b9002d) (w 0x116c027889b12b6 0x23a00bc0070022 0xf430d816d0046 0x5c3b1821d01a6)))) (q (q (q (w 0x10d43b7893d0042 0x400d856d003e 0x1c02f81c90022 0xb2c0a18288802f) (w 0x1774447822107d2 0x1e8440782b901ba 0x41a010c0070ada 0x6242788199032a)) (q (w 0x1bc06a80d7007e 0x1f430d85e10066 0x24441a803d013a 0x1c0e4869104ba) (w 0x7c02f8017127a 0xe41d540178036 0x118c02282c11072 0x152c0b6802f12b6))) (q (q (w 0x21c43d87ed0b52 0x8e00387930a1a 0x15dc0cb83290489 0xf4044862d0092) (w 0x1ffc01d88590012 0x129c3f688b3061a 0x78c00389430d22 0x14c0e480230ede)) (q (w 0x10d401080170f26 0x400d856d003e 0x1c3cd80070022 0x2600387508003) (w 0x151a008c0070e4d 0x1c3b74017800e 0x7e00387928037 0x1d8a010c0070e21))))) (q (q (q (q (w 0x1c3d04023800e 0x9e003895a804b 0x21ea017c007101d 0x1c40c4039800e) (w 0xf600380ce8077 0x36a021c0071051 0x1c06f4049800e 0x13e003816c809b)) (q (w 0x4f2028c007028d 0x1c25f4053800e 0x18600382b880bf 0x162003c0070061) (w 0x9bc000c0050002 0x6a40d28062800b 0x116c12d40318002 0x243400040638002))) (q (q (w 0x954106821880cf 0xdc40de8103031e 0x34031837f0062 0x141422d890d006e) (w 0x2a018c001083a 0xa9a005c1030f86 0xdbc174837f0422 0xdc40d382cd006e)) (q (w 0x34031890d088a 0x420e850508b6 0x2c05c80fa801b 0x17423c8101070a) (w 0x141423482bb008a 0x5a005c001083a 0x11410a83af07be 0x420e84690576)))) (q (q (q (w 0x76132801c802f 0x16b201bc26500b5 0x13944aa40458072 0x76004856d003a) (w 0x1940048671006d 0xa74011401d803a 0x16e1518020806f 0x11202ec2a10021)) (q (w 0x55413e4045804e 0xbc420d88770206 0x141c0098131006a 0x16c00085c504ae) (w 0x1740f0801d008a 0x10dc00b4035803a 0x428385090016 0x7401a80368017))) (q (q (w 0x74033805a802f 0xfc0764035808a 0x5c404486110bca 0x12bc25b87b10122) (w 0x6c02185ad01ee 0x24013804100ca 0x72400b80e10026 0x401a8045098a)) (q (w 0x72004c01d00b6 0x7401b800900ba 0x4e00082df0013 0xb401582a905cd) (w 0x4c02840178002 0x2e00581e0803b 0xf4005804909dd 0x7448680170082)))))) (q (q (q (q (q (w 0x4c02a80010012 0x9e033801c8017 0x9415b818300ad 0x13143388009002e) (w 0x2641ae80b48057 0x251401580070c2a 0x6d4020867101c2 0x4c0e080110046)) (q (w 0x740278055000a 0x1601380130016 0xcca000c1a50001 0xcc0b483910302) (w 0x184c3ed860d128a 0x19c04480470082 0x1fbc01c80d31006 0x384027821d1002))) (q (q (w 0x1401b80650046 0xcb2003c1c90026 0x441218023009e 0x140328023000e) (w 0x22002c013006e 0x6f427d4007802e 0x1dc01040018002 0x8403b80068017)) (q (w 0x1c6c0014007800a 0x155c13382690036 0x3541b3828b0062 0x7240278051100e) (w 0x8c15980250ce2 0x840f080070026 0x1c6c00a4003800a 0x1fbc00d855704d2)))) (q (q (q (w 0x201c06a81b506ce 0x44028804f001a 0x4c01180d30006 0x9400280210ce2) (w 0x2a001c1e1000e 0x41a001c003000a 0x163c22b817105e6 0x9a42d5885d0b1a)) (q (w 0x13c1b380d504ce 0x8400980230ce2 0xe0018065000a 0x12402680a900d5) (w 0x10400280210ce2 0x6140ff400b8006 0x9042b78068801b 0xdec04e85ab0666))) (q (q (w 0x14c027821d1286 0x1941598671003e 0x840098023000e 0x560018041000a) (w 0x42d6849f0095 0xcd2000c009009e 0x186404a401782be 0x5c42589470936)) (q (w 0x3dc069807d0c86 0x400882430086 0x1314032821d0ce2 0xacc00381e1002a) (w 0xc02080130046 0x252000c0050042 0x274005838f0126 0x109c375830100fa))))) (q (q (q (w 0x5426280010476 0x19c40038065043a 0x1401080130046 0x62000c0030082) (w 0x19c40ad814101ce 0x3c0af832e800f 0x16b4085800700fa 0x19c40e4804f0fde)) (q (w 0xa415b803d0566 0x140108001004a 0x4c01180030082 0x4c0698022800f) (w 0xacc02789448017 0x10401080130046 0x16a2002c0050006 0xa40f2807d096a))) (q (q (w 0x4c0118001004a 0x14007400b8016 0x1c00881830016 0x9415b86710ada) (w 0xe00180410002 0x3742ee840d0019 0xec02f802f00c2 0x94014800300ca)) (w 0xb3c00980230002 0x590012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h44 h50 h51 h52 h54 h58 h59 h61 h63 h64 h94 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u30 := (R u94 Z1481 94)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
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
  have u62 := (R (R (R (R (R (R Z3180 u30 30) u54 54) u58 58) u61 61) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z1053 u69 69),Z2011,Z3417⟩,⟨Z315,(R (R Z1319 u89 89) u122 122),(R (R (R Z2323 u105 105) u110 110) u125 125),(R Z3927 u51 51)⟩,⟨Z578,(R u94 Z1531 94),(R Z2643 u113 113),Z4016⟩,⟨Z791,(R Z1769 u51 51),Z2907,(R Z4134 u51 51)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1124 7),Z2060,Z3522⟩,⟨(R u65 Z405 65),(R u27 Z1384 27),(R u43 Z2383 43),Z3948⟩,⟨(R u6 Z651 6),Z1562,Z2700,Z4043⟩,⟨(R u50 Z863 50),Z1837,(R Z3104 u122 122),(R Z4160 u62 62)⟩⟩,⟨⟨Z163,Z1178,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3689⟩,⟨Z459,Z1418,(R (R Z2433 u107 107) u127 127),Z3973⟩,⟨(R u7 Z704 7),Z1638,(R Z2800 u114 114),Z4078⟩,⟨Z937,Z1889,Z3308,Z937⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1225 57),Z2263,Z3901⟩,⟨Z527,(R u94 Z1509 94),(R Z2485 u110 110),Z3994⟩,⟨Z752,(R u50 Z1705 50),Z2838,Z4099⟩,⟨Z1000,(R Z1952 u110 110),Z3351,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u70 Z1089 70),Z2023,Z3470⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R Z2328 u105 105) u125 125),Z3931⟩,⟨(R Z601 u5 5),Z1537,Z2681,Z4024⟩,⟨(R u1 Z804 1),(R Z1794 u107 107),Z2911,(R Z4138 u62 62)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1130 7),(R u57 Z2072 57),Z3546⟩,⟨Z425,Z1388,(R u43 Z2389 43),Z3954⟩,⟨(R u70 Z670 70),Z1595,Z2729,Z4049⟩,⟨Z882,Z1848,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z882⟩⟩,⟨⟨Z189,Z1189,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3746⟩,⟨Z468,(R Z1422 u91 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3979⟩,⟨(R u71 Z717 71),(R u1 Z1656 1),(R Z2805 u114 114),(R Z4084 u51 51)⟩,⟨Z951,Z1905,(R Z3313 u127 127),Z951⟩⟩,⟨⟨(R u7 Z287 7),(R u57 (R u27 Z1232 27) 57),Z2267,Z3907⟩,⟨(R (R Z551 u44 44) u140 140),(R u94 Z1513 94),(R u57 (R u50 Z2497 50) 57),Z4000⟩,⟨Z761,Z1720,(R Z2856 u127 127),Z4108⟩,⟨Z1004,(R u7 Z1973 7),Z3373,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 (R u70 Z1097 70) 94),Z2042,Z3489⟩,⟨(R u71 (R u70 Z345 70) 71),(R u27 Z1376 27),Z2334,(R Z3935 u62 62)⟩,⟨Z625,(R u63 (R u27 Z1541 27) 63),Z2691,(R Z4030 u62 62)⟩,⟨Z845,Z1800,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4144⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1152 71),(R u57 (R u43 Z2080 43) 57),Z3632⟩,⟨Z437,Z1393,(R u63 Z2396 63),Z3963⟩,⟨(R u7 Z688 7),(R (R (R Z1611 u30 30) u64 64) u160 160),(R (R Z2752 u113 113) u125 125),Z4054⟩,⟨(R Z897 u114 114),Z1852,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R Z897 u114 114)⟩⟩,⟨⟨(R u6 Z257 6),Z1198,(R u43 Z2188 43),Z3824⟩,⟨(R u43 Z478 43),Z1440,Z2468,Z3983⟩,⟨(R u71 Z727 71),(R (R Z1687 u105 105) u113 113),(R u63 Z2814 63),(R Z4088 u62 62)⟩,⟨(R (R Z975 u52 52) u148 148),(R u6 Z1923 6),Z3319,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z303 71),Z1277,(R Z2272 u107 107),Z3914⟩,⟨Z560,(R u94 Z1518 94),(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178),Z4006⟩,⟨Z772,(R Z1742 u114 114),(R (R (R (R Z2880 u52 52) u54 54) u64 64) u184 184),Z4114⟩,⟨Z1034,(R u7 Z1978 7),Z3380,Z1034⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1113 7),Z2049,Z3501⟩,⟨(R u1 Z376 1),(R u27 Z1380 27),(R Z2352 u62 62),Z3944⟩,⟨(R u6 Z638 6),(R u63 Z1549 63),(R Z2695 u114 114),Z4037⟩,⟨(R u50 Z854 50),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u123 Z3083 123),(R Z4155 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1158,Z2135,Z3663⟩,⟨Z450,Z1414,Z2410,Z3969⟩,⟨(R u7 Z697 7),(R u94 Z1626 94),Z2787,Z4059⟩,⟨(R Z921 u51 51),Z1880,Z3304,(R Z921 u51 51)⟩⟩,⟨⟨(R u70 Z272 70),Z1210,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3868⟩,⟨(R u43 (R u27 Z493 27) 43),(R u94 Z1457 94),Z2481,Z3989⟩,⟨Z739,Z1698,(R Z2829 u51 51),Z4094⟩,⟨Z994,(R u70 Z1941 70),Z3323,Z994⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1294 u30 30) u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3921⟩,⟨Z574,(R u94 Z1523 94),(R u123 Z2625 123),Z4010⟩,⟨Z781,Z1746,Z2890,Z4119⟩,⟨Z1043,(R u71 Z2000 71),Z3386,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1054 u69 69),Z2014,Z3443⟩,⟨(R u7 (R u6 Z316 6) 7),(R u27 Z1334 27),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3928 u51 51)⟩,⟨Z579,(R u94 Z1533 94),Z2678,Z4018⟩,⟨(R u1 Z795 1),Z1773,Z2908,Z4135⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1126 7),Z2061,Z3524⟩,⟨(R (R Z417 u89 89) u105 105),(R u27 Z1385 27),(R u63 Z2385 63),Z3951⟩,⟨(R u70 Z661 70),Z1563,(R (R (R Z2721 u54 54) u61 61) u181 181),Z4044⟩,⟨Z866,Z1839,(R u94 Z3199 94),Z4162⟩⟩,⟨⟨Z164,Z1181,Z2158,Z3742⟩,⟨Z460,Z1419,(R (R Z2434 u107 107) u127 127),Z3974⟩,⟨(R u7 Z706 7),(R u1 Z1644 1),(R Z2801 u114 114),Z4079⟩,⟨(R Z948 u91 91),Z1892,Z3309,(R Z948 u91 91)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1226 57),Z2264,Z3904⟩,⟨Z528,(R u94 Z1510 94),(R Z2487 u110 110),Z3997⟩,⟨Z755,(R u50 Z1707 50),Z2839,(R Z4100 u62 62)⟩,⟨Z1001,(R u7 Z1965 7),Z3352,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u94 (R u70 Z1091 70) 94),Z2028,Z3471⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R u27 Z1347 27) u59 59) u155 155),Z2330,Z3932⟩,⟨(R Z602 u5 5),(R u63 Z1538 63),Z2682,(R Z4026 u51 51)⟩,⟨(R u65 Z821 65),(R Z1796 u107 107),(R u57 Z2926 57),(R Z4141 u51 51)⟩⟩,⟨⟨Z88,(R u71 Z1142 71),(R u57 Z2074 57),Z3547⟩,⟨Z431,Z1389,(R u63 Z2390 63),Z3956⟩,⟨(R u94 (R u70 Z673 70) 94),(R (R Z1608 u30 30) u160 160),(R (R Z2747 u113 113) u125 125),Z4050⟩,⟨Z892,Z1849,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z892⟩⟩,⟨⟨Z190,Z1193,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3749⟩,⟨Z472,(R Z1423 u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3980⟩,⟨(R u71 Z721 71),(R u65 Z1670 65),Z2806,Z4085⟩,⟨Z952,(R u6 Z1912 6),(R Z3315 u127 127),Z952⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z1234 57),Z2268,Z3908⟩,⟨(R (R Z552 u44 44) u140 140),(R u94 Z1514 94),(R u57 Z2505 57),(R Z4003 u51 51)⟩,⟨Z763,Z1721,(R Z2857 u127 127),Z4109⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z3375,(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 (R u70 Z1100 70) 94),Z2043,Z3491⟩,⟨Z368,(R u27 Z1377 27),Z2336,(R Z3936 u62 62)⟩,⟨(R Z627 u69 69),(R u63 Z1543 63),Z2692,Z4032⟩,⟨Z847,Z1803,(R u123 (R u121 Z3027 121) 123),(R Z4145 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1153 71),(R u57 Z2081 57),Z3645⟩,⟨Z440,Z1394,(R u63 Z2398 63),Z3964⟩,⟨(R u7 Z691 7),(R (R Z1612 u64 64) u160 160),Z2781,Z4055⟩,⟨Z898,(R Z1874 u5 5),Z3301,Z898⟩⟩,⟨⟨(R u6 Z260 6),Z1200,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3825⟩,⟨(R u43 Z481 43),(R (R (R Z1450 u30 30) u61 61) u157 157),Z2469,Z3984⟩,⟨(R u71 Z730 71),Z1693,(R u63 Z2815 63),Z4090⟩,⟨(R (R Z977 u52 52) u148 148),(R (R Z1926 u54 54) u166 166),Z3320,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R Z1291 u30 30) u58 58) u154 154),(R Z2273 u107 107),Z3916⟩,⟨Z568,(R u94 Z1519 94),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4007⟩,⟨Z775,(R Z1743 u114 114),(R (R (R (R Z2881 u52 52) u54 54) u64 64) u184 184),Z4115⟩,⟨Z1037,(R u71 Z1988 71),Z3382,Z1037⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1116 7),Z2051,Z3505⟩,⟨(R u1 Z379 1),(R u27 Z1381 27),(R Z2353 u62 62),Z3945⟩,⟨(R u6 Z642 6),(R u63 Z1550 63),(R Z2696 u114 114),Z4039⟩,⟨Z856,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u123 Z3084 123),(R (R Z4156 u51 51) u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1163,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3665⟩,⟨Z451,Z1415,Z2412,Z3970⟩,⟨(R u7 Z700 7),(R u94 Z1627 94),Z2788,Z4060⟩,⟨Z925,Z1883,Z3305,Z925⟩⟩,⟨⟨(R u70 Z273 70),Z1213,Z2260,Z3896⟩,⟨Z501,(R u94 Z1462 94),(R Z2482 u110 110),Z3990⟩,⟨Z745,(R u50 Z1699 50),Z2833,(R Z4096 u51 51)⟩,⟨Z996,(R u70 Z1944 70),Z3325,Z996⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1295 u30 30) u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3922⟩,⟨Z575,(R u94 Z1525 94),(R u123 Z2629 123),(R Z4011 u62 62)⟩,⟨Z784,(R u43 Z1748 43),Z2891,Z4120⟩,⟨Z1045,(R u71 Z2002 71),Z3388,Z1045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u6 Z1063 6),Z2016,Z3446⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R Z2326 u110 110) u125 125),Z3929⟩,⟨Z580,Z1534,Z2679,Z4019⟩,⟨(R u1 Z798 1),Z1775,Z2909,Z4136⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1127 7),(R u57 (R u43 Z2067 43) 57),Z3525⟩,⟨Z421,Z1386,(R u43 Z2387 43),Z3952⟩,⟨(R u70 Z664 70),(R (R Z1586 u91 91) u127 127),(R (R (R Z2722 u54 54) u61 61) u181 181),Z4045⟩,⟨Z873,Z1846,(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4163 u62 62)⟩⟩,⟨⟨Z187,Z1184,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3743⟩,⟨Z463,Z1420,Z2435,(R Z3975 u62 62)⟩,⟨(R Z709 u143 143),(R u1 Z1647 1),(R Z2802 u114 114),Z4081⟩,⟨(R Z949 u91 91),Z1895,Z3310,(R Z949 u91 91)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 (R u27 Z1229 27) 57),Z2265,Z3905⟩,⟨Z539,(R u94 Z1511 94),(R u57 (R u50 Z2493 50) 57),Z3998⟩,⟨Z758,(R u50 Z1710 50),Z2844,Z4105⟩,⟨Z1002,(R u7 Z1967 7),Z3353,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1093 70),Z2033,Z3472⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R (R u27 Z1348 27) u59 59) u155 155),Z2331,Z3933⟩,⟨Z616,(R u27 Z1539 27),Z2683,Z4027⟩,⟨(R u65 Z824 65),(R Z1798 u107 107),(R u57 Z2927 57),Z4142⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1144 71),(R u57 (R u43 Z2076 43) 57),Z3550⟩,⟨Z433,Z1390,(R u63 Z2392 63),Z3958⟩,⟨(R u94 (R u70 Z676 70) 94),(R (R (R Z1609 u30 30) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),Z4051⟩,⟨(R Z894 u114 114),Z1850,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z894 u114 114)⟩⟩,⟨⟨(R u6 Z255 6),Z1194,(R (R Z2169 u110 110) u122 122),Z3756⟩,⟨Z474,(R Z1426 u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3981⟩,⟨(R u71 Z723 71),(R u65 Z1673 65),(R u63 Z2808 63),Z4086⟩,⟨Z957,(R u6 Z1918 6),Z3317,Z957⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1235 57),Z2269,Z3912⟩,⟨(R (R Z553 u44 44) u140 140),(R u94 Z1516 94),(R u50 Z2551 50),(R Z4004 u51 51)⟩,⟨Z769,Z1724,Z2859,Z4110⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),Z3376,(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1102 70),Z2045,Z3498⟩,⟨(R u1 Z370 1),(R u27 Z1378 27),Z2340,Z3940⟩,⟨Z633,(R u63 Z1544 63),Z2693,Z4034⟩,⟨(R u50 Z849 50),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127),(R Z4153 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1155 71),Z2117,Z3651⟩,⟨Z442,Z1395,(R u63 (R u43 Z2399 43) 63),(R Z3967 u51 51)⟩,⟨(R u7 Z694 7),(R (R (R Z1613 u30 30) u64 64) u160 160),Z2782,(R Z4057 u51 51)⟩,⟨(R u27 Z900 27),(R Z1875 u5 5),Z3302,(R u27 Z900 27)⟩⟩,⟨⟨(R u6 Z263 6),Z1202,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3854⟩,⟨(R u43 (R u27 Z484 27) 43),(R (R (R Z1451 u30 30) u61 61) u157 157),Z2470,Z3987⟩,⟨(R u71 Z732 71),Z1695,(R u63 Z2820 63),Z4091⟩,⟨Z978,(R u70 Z1935 70),Z3321,Z978⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R Z1292 u30 30) u58 58) u154 154),(R Z2274 u107 107),Z3917⟩,⟨Z569,(R u94 Z1520 94),(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178),Z4008⟩,⟨Z777,(R Z1744 u114 114),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4117 u51 51)⟩,⟨Z1039,(R u71 Z1993 71),Z3384,Z1039⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u7 Z1118 7),Z2054,Z3517⟩,⟨(R u65 Z396 65),(R u27 Z1382 27),(R Z2354 u62 62),Z3946⟩,⟨(R u6 Z644 6),(R u63 (R u27 Z1552 27) 63),(R Z2697 u114 114),Z4040⟩,⟨(R u50 Z858 50),Z1830,(R u123 Z3086 123),Z4158⟩⟩,⟨⟨Z161,Z1172,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3668⟩,⟨Z454,Z1416,(R (R Z2429 u107 107) u127 127),Z3971⟩,⟨(R u7 Z701 7),(R u94 Z1628 94),Z2793,(R Z4061 u62 62)⟩,⟨Z928,Z1884,Z3306,Z928⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u27 Z1220 27) 57),Z2261,Z3897⟩,⟨(R (R Z524 u91 91) u107 107),(R (R Z1480 u89 89) u125 125),(R Z2483 u110 110),Z3991⟩,⟨Z749,(R u50 Z1701 50),Z2835,Z4097⟩,⟨Z998,(R u70 Z1947 70),Z3326,Z998⟩⟩,⟨⟨(R u71 Z313 71),(R u94 Z1307 94),(R (R Z2302 u61 61) u173 173),Z3923⟩,⟨Z576,(R u94 Z1526 94),(R u123 Z2638 123),(R Z4012 u62 62)⟩,⟨Z786,(R u43 Z1751 43),Z2903,(R Z4121 u62 62)⟩,⟨Z1048,(R u71 Z2004 71),Z3390,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u6 Z1069 6),Z2022,Z3469⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3930⟩,⟨Z581,(R u27 Z1535 27),Z2680,Z4021⟩,⟨(R u1 Z800 1),Z1778,Z2910,Z4137⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1129 7),(R u57 Z2070 57),Z3545⟩,⟨Z424,Z1387,(R u63 (R u43 Z2388 43) 63),Z3953⟩,⟨(R u94 (R u70 Z667 70) 94),Z1587,(R (R (R Z2725 u54 54) u61 61) u181 181),(R Z4046 u62 62)⟩,⟨Z876,Z1847,(R u63 Z3231 63),(R Z4165 u62 62)⟩⟩,⟨⟨Z188,Z1186,(R (R Z2165 u105 105) u110 110),Z3745⟩,⟨Z466,Z1421,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3976 u62 62)⟩,⟨(R u71 Z714 71),(R u1 Z1653 1),(R Z2804 u114 114),Z4082⟩,⟨(R Z950 u91 91),(R Z1901 u69 69),(R Z3311 u127 127),(R Z950 u91 91)⟩⟩,⟨⟨(R u7 Z286 7),(R u57 (R u27 Z1231 27) 57),Z2266,Z3906⟩,⟨(R (R Z550 u44 44) u140 140),(R u94 Z1512 94),(R u57 (R u50 Z2496 50) 57),Z3999⟩,⟨Z760,Z1715,Z2845,(R Z4107 u51 51)⟩,⟨Z1003,(R u7 Z1968 7),Z3372,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1095 70),Z2038,Z3488⟩,⟨(R u71 (R u70 Z344 70) 71),Z1375,Z2333,Z3934⟩,⟨Z622,(R u27 Z1540 27),Z2690,Z4029⟩,⟨(R (R Z840 u89 89) u113 113),Z1799,(R u57 Z2928 57),Z4143⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1150 71),(R u57 (R u43 Z2078 43) 57),Z3613⟩,⟨Z434,Z1391,(R u63 (R u43 Z2394 43) 63),Z3962⟩,⟨Z686,(R (R (R Z1610 u30 30) u64 64) u160 160),(R (R Z2751 u113 113) u125 125),Z4052⟩,⟨(R Z896 u114 114),Z1851,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z896 u114 114)⟩⟩,⟨⟨(R u6 Z256 6),Z1196,(R u43 Z2183 43),Z3823⟩,⟨(R u27 Z477 27),Z1428,Z2467,Z3982⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),Z2809,Z4087⟩,⟨Z963,(R u6 Z1920 6),Z3318,Z963⟩⟩,⟨⟨(R u71 Z302 71),Z1269,(R Z2270 u107 107),Z3913⟩,⟨Z557,(R u94 Z1517 94),(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178),Z4005⟩,⟨Z771,Z1730,Z2869,(R Z4111 u62 62)⟩,⟨Z1032,(R u7 Z1977 7),Z3378,Z1032⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 (R u70 Z1103 70) 94),Z2048,Z3500⟩,⟨(R u1 Z373 1),(R u27 Z1379 27),Z2342,Z3941⟩,⟨(R u6 Z635 6),(R u63 (R u27 Z1547 27) 63),(R Z2694 u114 114),Z4035⟩,⟨Z850,(R (R (R Z1823 u44 44) u52 52) u164 164),Z3052,(R Z4154 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1156 71),Z2126,Z3661⟩,⟨Z446,Z1412,(R u63 (R u43 Z2401 43) 63),(R Z3968 u51 51)⟩,⟨(R u7 Z695 7),Z1621,Z2783,Z4058⟩,⟨(R u27 Z903 27),(R Z1878 u5 5),Z3303,(R u27 Z903 27)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1207,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3866⟩,⟨(R u43 (R u27 Z490 27) 43),(R (R Z1454 u61 61) u157 157),Z2471,Z3988⟩,⟨Z735,(R u50 Z1696 50),(R u63 Z2821 63),Z4093⟩,⟨Z990,(R u70 Z1938 70),Z3322,Z990⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1293 u58 58) u154 154),Z2276,Z3918⟩,⟨Z570,(R u94 Z1522 94),(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178),Z4009⟩,⟨Z778,(R Z1745 u114 114),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),Z4118⟩,⟨Z1041,(R u71 Z1999 71),Z3385,Z1041⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1120 7),Z2059,Z3519⟩,⟨(R u65 Z399 65),(R u27 Z1383 27),Z2382,Z3947⟩,⟨(R u6 Z648 6),(R u63 (R u27 Z1553 27) 63),(R Z2699 u114 114),(R Z4042 u51 51)⟩,⟨(R u50 Z860 50),Z1836,(R u123 Z3088 123),Z4159⟩⟩,⟨⟨Z162,Z1174,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3670⟩,⟨Z457,Z1417,(R (R Z2431 u107 107) u127 127),Z3972⟩,⟨(R u7 Z703 7),(R u94 Z1629 94),Z2794,Z4077⟩,⟨Z931,Z1886,Z3307,Z931⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1223 57),Z2262,Z3900⟩,⟨(R (R Z526 u91 91) u107 107),(R u94 Z1508 94),(R Z2484 u110 110),Z3992⟩,⟨Z751,Z1704,Z2836,Z4098⟩,⟨Z999,(R u70 Z1950 70),Z3328,Z999⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u94 Z1312 94),Z2317,Z3924⟩,⟨Z577,(R u94 Z1528 94),(R u123 Z2640 123),Z4015⟩,⟨Z789,(R u43 Z1757 43),Z2904,Z4132⟩,⟨(R Z1051 u69 69),Z2005,Z3412,(R Z1051 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
