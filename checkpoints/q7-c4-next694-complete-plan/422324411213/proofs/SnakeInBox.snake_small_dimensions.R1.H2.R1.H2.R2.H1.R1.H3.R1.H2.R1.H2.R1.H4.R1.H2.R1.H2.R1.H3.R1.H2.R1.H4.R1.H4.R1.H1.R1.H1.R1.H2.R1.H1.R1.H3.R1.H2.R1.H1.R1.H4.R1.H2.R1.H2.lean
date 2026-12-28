import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912449541) (lf 286739) (lf 286739)) (lf 7315365933) (lf 129206509461699) (lf 131407411994799)) (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 14698569875) (lf 1139544861982818492)) (node (node (lf 4093911069) (lf 138554169589866) (lf 4093911069) (lf 4093911069)) (lf 68723839311917) (lf 17114554527) (lf 3309867)) (node (lf 56627600613411) (lf 5033746499) (lf 61030076801099) (lf 3457387))) (node (node (node (lf 172037) (lf 13422878792) (lf 172037) (lf 172037)) (lf 7449485359) (lf 15906480331) (lf 13577312605488510795824)) (node (node (lf 10403111059) (lf 17046683700) (lf 10403111059) (lf 10403111059)) (lf 104465551376534) (lf 14430036119) (lf 3416479)) (node (lf 1302559) (lf 1135012671898615964) (lf 15772475619) (lf 3277117)) (node (lf 26940786663461) (lf 112713432342723) (lf 8389501035) (lf 3506547))) (node (node (node (lf 9740205138888510980100) (lf 11274616849) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 1712335) (lf 203416228479026)) (node (node (lf 1761431) (lf 131954281152576) (lf 1761431) (lf 1761431)) (lf 16711622825) (lf 121510733373595) (lf 3162383)) (node (lf 10805829789) (lf 12819325087) (lf 1612349146651181094) (lf 3211601)) (node (lf 128105521160357) (lf 118211393167559) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 1679517) (lf 15704342545) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 14027432137) (lf 136905574121656)) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221082) (lf 139103053766813) (lf 3277089)) (node (lf 15235113123) (lf 106115691421873) (lf 136904835915945) (lf 3514795)) (node (lf 102815948431523) (lf 1044949476249747652) (lf 69826438324327) (lf 12483338298)))) (node (node (node (node (lf 1204357) (lf 139271) (lf 1204357) (lf 1204357)) (lf 15906218155) (lf 1053955576194228418) (lf 140203773452463)) (node (node (lf 401425) (lf 138549740404776) (lf 401425) (lf 401425)) (lf 33538661834773) (lf 6241804309) (lf 25636626494)) (node (node (lf 6241624093) (lf 139654083887216) (lf 6241624093) (lf 6241624093)) (lf 95509714830349899919622172) (lf 1810641) (lf 3309873)) (node (lf 96218610196643) (lf 13624713411) (lf 131407546245323) (lf 3285391))) (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (lf 7449600047) (lf 15906480325) (lf 132507192074417)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 8120885321) (lf 3547567)) (node (lf 4228112411) (lf 69823350956079) (lf 15772442787) (lf 3473729)) (node (lf 10920724719606218145828) (lf 112163609419908) (lf 7584194637) (lf 3408249))) (node (node (node (lf 368657) (lf 12482723857) (lf 368657) (lf 368657)) (lf 62126769446957) (lf 16040714443) (lf 1859795)) (node (node (lf 12416376969) (lf 117661166649416) (lf 12416376969) (lf 12416376969)) (lf 34638576050203) (lf 1810525) (lf 3293455)) (node (lf 12953329821) (lf 17114325151) (lf 131407277777063) (lf 3424597)) (node (lf 8560118009301034123428) (lf 127008023044291) (lf 1080994218401956012) (lf 3441023))) (node (node (node (lf 385041) (lf 16643981329) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 1794263) (lf 3162407)) (node (lf 2751766563) (lf 106115557171361) (lf 132506789159081) (lf 3457381)) (node (lf 129205167055019) (lf 1044949476249731208) (lf 69826438291503) (lf 13422862408)))) (node (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 1450129) (lf 13422362676) (lf 1450129) (lf 1450129)) (lf 11363446580124630417428) (lf 565269) (lf 17114710206)) (node (lf 14832345243) (lf 139100906021037) (lf 14765654176) (lf 3424565)) (node (lf 127005338443943) (lf 15235375299) (lf 1071986469458690250) (lf 3408241))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (lf 16040468655) (lf 5436465227) (lf 1085498367919587504)) (node (node (lf 10537312403) (lf 136351925076026) (lf 10537312403) (lf 10537312403)) (lf 1581241) (lf 51133398278171) (lf 3227913)) (node (lf 1319071) (lf 12953575611) (lf 7315431461) (lf 3227975)) (node (lf 10920724719606218129416) (lf 56630687899719) (lf 8389501005) (lf 3539321))) (node (node (node (lf 630813) (lf 13422362641) (lf 630813) (lf 630813)) (lf 91882494649641645491191824) (lf 1712209) (lf 16980582645)) (node (node (lf 101165137297544) (lf 131954818023496) (lf 101165137297544) (lf 101165137297544)) (lf 11584834534455803985946) (lf 68725718605901) (lf 3277079)) (node (lf 3422871587) (lf 35738222010417) (lf 1071984270166999206) (lf 3490135)) (node (lf 1400875) (lf 8486466157489704943750) (lf 62129856929895) (lf 1106053))) (node (node (node (lf 647215) (lf 17046683665) (lf 647215) (lf 647215)) (lf 3557187619) (lf 679955) (lf 139104664527069)) (node (node (lf 837756402579759250) (lf 139652607492186) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 1761487) (lf 3408169)) (node (lf 3557105701) (lf 869299194305118384) (lf 1080992019110232232) (lf 3408231)) (node (lf 1417261) (lf 58829979607107) (lf 132507192090831) (lf 15435874309)))) (node (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 7315628109) (lf 62129856946225)) (node (node (lf 5570256915) (lf 15704342580) (lf 5570256915) (lf 5570256915)) (lf 104465954128038) (lf 5839151175) (lf 3219847)) (node (lf 12684861589) (lf 864795044787617948) (lf 811075) (lf 3359035)) (node (lf 15503515811) (lf 565315) (lf 1071985919098699946) (lf 3359091))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 7449731147) (lf 1085497268139327664)) (node (node (lf 1237139) (lf 117660629778496) (lf 1237139) (lf 1237139)) (lf 2039993) (lf 12765561280206010400794) (lf 3244301)) (node (lf 1302679) (lf 12953575583) (lf 1603340847549022244) (lf 3244363)) (node (lf 128104984289447) (lf 98531217785703672605851654) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 1679505) (lf 14630469649) (lf 1679505) (lf 1679505)) (lf 106114751783081) (lf 14027448525) (lf 136905641238713)) (node (node (lf 50029725442067) (lf 119861129461846) (lf 50029725442067) (lf 50029725442067)) (lf 103916399648923) (lf 14832853197) (lf 3408159)) (node (lf 11476967587) (lf 11806208975238779568160) (lf 136905372803303) (lf 3440987)) (node (lf 10994520702001000833058) (lf 12101424440460528091144) (lf 62129856897103) (lf 11275378728))) (node (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 1532083) (lf 14698602707) (lf 139104597410012)) (node (node (lf 1946378261) (lf 138553901154406) (lf 1946378261) (lf 1946378261)) (lf 68723570860061) (lf 2089119) (lf 3162411)) (node (lf 92370051022980) (lf 869298094524989600) (lf 61030211084363) (lf 3539303)) (node (lf 3288703013) (lf 120410282221763) (lf 132507192058031) (lf 16107044869))))) (node (node (node (node (node (lf 548883) (lf 16912523388) (lf 548883) (lf 548883)) (lf 11879686315) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 128654135607336) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538930286643) (lf 680005) (lf 2089087)) (node (node (lf 6241394717) (lf 139653681234026) (lf 6241394717) (lf 6241394717)) (lf 68723839311901) (lf 17114521807) (lf 3178801)) (node (lf 56628003282983) (lf 6644359235) (lf 13355938164705535475786) (lf 3506539))) (node (node (node (lf 303109) (lf 14362001415) (lf 303109) (lf 303109)) (lf 4228243499) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 118211594469526) (lf 3449251)) (node (lf 2214846491) (lf 1564735) (lf 15504007363) (lf 3350935)) (node (lf 31338833174565) (lf 918844288368394372) (lf 7315742797) (lf 3539315))) (node (node (node (lf 13490266249) (lf 11275477032) (lf 13490266249) (lf 13490266249)) (lf 62125695688745) (lf 16040730831) (lf 2007267)) (node (node (lf 14429642899) (lf 136352327729216) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 14698569883) (lf 3211535)) (node (lf 1319071) (lf 17114325179) (lf 1612345298024710182) (lf 3244369)) (node (lf 101716705222793) (lf 127007486189767) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 1679533) (lf 15704662122) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 132505178579145) (lf 16712007864)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 16980353229) (lf 3178789)) (node (lf 8338730055520019054755) (lf 106115691421857) (lf 128108608430249) (lf 3375461)) (node (lf 129205167038635) (lf 936859236700815496) (lf 69826438324303) (lf 12885426181)))) (node (node (node (node (lf 1335429) (lf 1187847) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 663569) (lf 139649252048936) (lf 663569) (lf 663569)) (lf 29140480991253) (lf 5570600981) (lf 210015244632126)) (node (node (lf 10805813403) (lf 138555109113976) (lf 10805813403) (lf 10805813403)) (lf 106115557187757) (lf 1810593) (lf 3326257)) (node (lf 11342766243) (lf 15235326147) (lf 131407546245291) (lf 3309935))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 15906611405) (lf 132507057660081)) (node (node (lf 3556941843) (lf 126456320278586) (lf 3556941843) (lf 3556941843)) (lf 66524816023593) (lf 991305) (lf 3383707)) (node (lf 10551816850933027127318) (lf 69823350956063) (lf 1053968771877191842) (lf 3522881)) (node (lf 10920688686960707141640) (lf 1630279) (lf 7584194605) (lf 3424633))) (node (node (node (lf 630801) (lf 12483436602) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 1695943) (lf 1859763)) (node (node (lf 828750302433935496) (lf 119860189937736) (lf 828750302433935496) (lf 828750302433935496)) (lf 32439015923739) (lf 6241869901) (lf 3326223)) (node (lf 1581217) (lf 9371810785588751483038) (lf 128108608413863) (lf 3473749)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 1135037413930401964) (lf 3473791))) (node (node (node (lf 647185) (lf 16644186232) (lf 647185) (lf 647185)) (lf 8855301943827497320592) (lf 712787) (lf 208915598639164)) (node (node (lf 102815008776339) (lf 131956025983066) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 1794255) (lf 3211559)) (node (lf 3557072931) (lf 106115557105825) (lf 136904835670185) (lf 3506533)) (node (lf 129205167022243) (lf 1663051) (lf 110620845065368920025317422) (lf 14362001413)))) (node (node (node (node (lf 1597575) (lf 425991) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 7315529805) (lf 9372026984762097385646)) (node (node (lf 1712273) (lf 14362001460) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 6241689621) (lf 3162371)) (node (lf 10805813397) (lf 139100906021021) (lf 1859683) (lf 3473717)) (node (lf 15503532199) (lf 8338874188302428700867) (lf 1071986469458690218) (lf 3441009))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 11745452199) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 85771907383428) (lf 138550948364346) (lf 85771907383428) (lf 85771907383428)) (lf 16711688377) (lf 1558296054712647754) (lf 3293449)) (node (lf 10671579287) (lf 106115691405487) (lf 195720318304324) (lf 3490121)) (node (lf 128104447402149) (lf 56630687883331) (lf 8389500973) (lf 3187075))) (node (node (node (lf 630829) (lf 13422960712) (lf 630829) (lf 630829)) (lf 97318524526761) (lf 62127843434573) (lf 16913465589)) (node (node (lf 101165808402568) (lf 136352864600136) (lf 101165808402568) (lf 101165808402568)) (lf 11584825526706189451290) (lf 68725718605853) (lf 3195163)) (node (lf 3422904355) (lf 35737953509409) (lf 1044962122311188646) (lf 3178841)) (node (lf 58827831877675) (lf 1646665) (lf 69826572574827) (lf 139269))) (node (node (node (lf 9961593105864873607174) (lf 17046839422) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 6107619411) (lf 139104664527037)) (node (node (lf 981871590655615122) (lf 128658296356966) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 2089175) (lf 3424553)) (node (lf 3557138469) (lf 869299194305118368) (lf 1117020816129196200) (lf 3424615)) (node (lf 3020251173) (lf 12175256455500821782594) (lf 132507192090799) (lf 15436128358)))) (node (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719403) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 10134659219) (lf 16107044916) (lf 10134659219) (lf 10134659219)) (lf 104465954128022) (lf 5839052823) (lf 3227907)) (node (lf 14832345237) (lf 1135012671898730668) (lf 811043) (lf 3391803)) (node (lf 15503581351) (lf 5167980613) (lf 1941613) (lf 3391859))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 7449731143) (lf 811091)) (node (node (lf 14429642899) (lf 119859653066816) (lf 14429642899) (lf 14429642899)) (lf 12953526441) (lf 1558295504352788506) (lf 3260685)) (node (lf 1564831) (lf 17114341567) (lf 195720318058532) (lf 3293515)) (node (lf 128105521160359) (lf 113812943986883) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 1286277) (lf 14630920282) (lf 1286277) (lf 1286277)) (lf 132503030849705) (lf 14027448521) (lf 16712106216)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 16980353243) (lf 3522847)) (node (lf 12013838499) (lf 11806208975238779502624) (lf 132506789404873) (lf 3490139)) (node (lf 10994736874783114616866) (lf 128106595147973) (lf 62129856897071) (lf 425989))) (node (node (node (lf 1695879) (lf 109962437656616) (lf 1695879) (lf 1695879)) (lf 1466531) (lf 14430134467) (lf 139104597409980)) (node (node (lf 4093878299) (lf 139653412798566) (lf 4093878299) (lf 4093878299)) (lf 35738221977645) (lf 14698602703) (lf 3195179)) (node (lf 94569074278532) (lf 1597507) (lf 61030211084331) (lf 3359083)) (node (lf 7315267629) (lf 129206375243971) (lf 140203907735727) (lf 16107217008))))) (node (node (node (node (node (lf 548899) (lf 17046683653) (lf 548899) (lf 548899)) (lf 11611234469) (lf 129207314768067) (lf 140203773485231)) (node (node (lf 139273) (lf 131952670539816) (lf 139273) (lf 139273)) (lf 31339638579237) (lf 679957) (lf 25636626542)) (node (node (lf 4093878293) (lf 136355548954736) (lf 4093878293) (lf 4093878293)) (lf 68723570810925) (lf 17114521759) (lf 3211569)) (node (lf 10846892702916925472774) (lf 5570650179) (lf 13355938164705535475754) (lf 3178861))) (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (lf 4228243495) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 109963645616186) (lf 14161240211) (lf 14161240211)) (lf 35737953542185) (lf 712777) (lf 3482023)) (node (lf 4228128799) (lf 35738356244511) (lf 15504007331) (lf 3408193)) (node (lf 31339370061863) (lf 109964384813188) (lf 7315742765) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 426001) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 13893198023) (lf 2007251)) (node (node (lf 14429708439) (lf 138551351017536) (lf 14429708439) (lf 14429708439)) (lf 33539064487979) (lf 14698504347) (lf 3244303)) (node (lf 12953329823) (lf 140200551866543) (lf 128108608643271) (lf 3342673)) (node (lf 128105521225897) (lf 127008023060679) (lf 1135039063399416012) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 16107044881) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607913) (lf 16174948557) (lf 2072701)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 16980353181) (lf 3227941)) (node (lf 1351717) (lf 106115691389089) (lf 136905372803273) (lf 3391845)) (node (lf 102816082649251) (lf 1044945627757707400) (lf 69826438324271) (lf 12885991488)))) (node (node (node (node (lf 1597573) (lf 1187975) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 5167996997) (lf 9372026984762366017710)) (node (node (lf 1187977) (lf 12482723892) (lf 1187977) (lf 1187977)) (lf 11363464596172608782372) (lf 761925) (lf 210015244632126)) (node (node (lf 10537361557) (lf 139654620758136) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 1712289) (lf 3375413)) (node (lf 127004935774371) (lf 13624729795) (lf 130307900137643) (lf 3342703))) (node (node (node (lf 1613957) (lf 15704342535) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 8707854109071898132676) (lf 132506789224625)) (node (node (lf 3557007381) (lf 128655343566906) (lf 3557007381) (lf 3557007381)) (lf 1405189058732695592) (lf 189124053745736) (lf 3178761)) (node (lf 10805829787) (lf 69823216705583) (lf 7315677221) (lf 3547567)) (node (lf 10920724715757726105608) (lf 56629748359235) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 368645) (lf 12885426193) (lf 368645) (lf 368645)) (lf 91880723694654925561987088) (lf 16040714439) (lf 1728691)) (node (node (lf 87970997764232) (lf 126457259802696) (lf 87970997764232) (lf 87970997764232)) (lf 11584834534455804051498) (lf 8389369947) (lf 3227925)) (node (lf 2617548835) (lf 1581121) (lf 131407143526599) (lf 3490133)) (node (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 1135039063399170220) (lf 3539327))) (node (node (node (lf 253959) (lf 16912449553) (lf 253959) (lf 253959)) (lf 1466419) (lf 745555) (lf 1711436585126035516)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 2089179) (lf 3227943)) (node (lf 29140078370853) (lf 106115288670369) (lf 1117024664621465800) (lf 3539301)) (node (lf 837765199746654370) (lf 58829979623499) (lf 132507192090855) (lf 14362386518)))) (node (node (node (node (lf 1335443) (lf 1105972) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 1812111379) (lf 14630469684) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608667668) (lf 1531274456344330260) (lf 3187075)) (node (lf 12684894365) (lf 139101174472877) (lf 843875) (lf 3522869)) (node (lf 11745419427) (lf 1613893) (lf 1071986469458493610) (lf 3457393))) (node (node (node (lf 581639) (lf 16643981319) (lf 581639) (lf 581639)) (lf 12819226795) (lf 7449747535) (lf 1085498367919390896)) (node (node (lf 1237015) (lf 139650460008506) (lf 1237015) (lf 1237015)) (lf 1515689) (lf 1558296054712647706) (lf 3178765)) (node (lf 1302683) (lf 106115691405471) (lf 195720318304292) (lf 3162443)) (node (lf 101716705222823) (lf 56630687948871) (lf 110016824881924623630434348) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 14362001425) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783085) (lf 62127843418185) (lf 2039929)) (node (node (lf 101165808386184) (lf 138551887888456) (lf 101165808386184) (lf 101165808386184)) (lf 105016045559963) (lf 8389369933) (lf 3244315)) (node (lf 6644129827) (lf 96716463925156082222497824) (lf 1071984270166769830) (lf 3359067)) (node (lf 58827831894059) (lf 5436416071) (lf 62129856929871) (lf 1089553))) (node (node (node (lf 1695889) (lf 11274715176) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 6107586627) (lf 139104664395965)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 1761439) (lf 3457321)) (node (lf 88253503491431971867082756) (lf 869299194305052832) (lf 1117024664621220008) (lf 3457383)) (node (lf 4094009387) (lf 12175328513094859710530) (lf 140203907735783) (lf 15704342533)))) (node (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 10403094675) (lf 16643981364) (lf 10403094675) (lf 10403094675)) (lf 101167016493206) (lf 1540278906820018198) (lf 3293443)) (node (lf 14832607389) (lf 1135012671898730652) (lf 7181492323) (lf 3440955)) (node (lf 8486285992611741450374) (lf 598085) (lf 7584194667) (lf 3424627))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14027448523) (lf 811059)) (node (node (lf 1302679) (lf 126456722931776) (lf 1302679) (lf 1302679)) (lf 136902151184553) (lf 14832853195) (lf 3293453)) (node (lf 1297054836638056464) (lf 140200686117039) (lf 1892455) (lf 3342667)) (node (lf 128104447402121) (lf 118210990497987) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 1417349) (lf 15435874321) (lf 1417349) (lf 1417349)) (lf 132504104607919) (lf 132505178595529) (lf 136905574121656)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 14832853149) (lf 3178785)) (node (lf 11476983971) (lf 11806208975238511067168) (lf 132506789404841) (lf 3539291)) (node (lf 102816082665643) (lf 128107132035269) (lf 69826572574799) (lf 1089588))) (node (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 1466515) (lf 14430134419) (lf 139104597278908)) (node (node (lf 6241361947) (lf 131957099724906) (lf 6241361947) (lf 6241361947)) (lf 35738221977629) (lf 17114554583) (lf 3244331)) (node (lf 94569275629700) (lf 4765294659) (lf 59930565173291) (lf 3391851)) (node (lf 4094009381) (lf 129207314784459) (lf 140203773485287) (lf 16643981317))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046741118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992683) (lf 981897982156300482) (lf 140203773452495)) (node (node (lf 270353) (lf 136350717116456) (lf 270353) (lf 270353)) (lf 33538661834789) (lf 6241804357) (lf 210015244632126)) (node (node (lf 6241361941) (lf 138554572243056) (lf 6241361941) (lf 6241361941)) (lf 68723570810909) (lf 1144034166482518174) (lf 3244337)) (node (lf 10847144907794593103878) (lf 13356277955) (lf 13355938164155175485482) (lf 3309933))) (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 14832738501) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023605) (lf 991319) (lf 3514795)) (node (lf 2080595991) (lf 69823350956091) (lf 15772442819) (lf 3440961)) (node (lf 31339370061861) (lf 112163408068740) (lf 8389533805) (lf 3375481))) (node (node (node (lf 237585) (lf 1187892) (lf 237585) (lf 237585)) (lf 62125695672361) (lf 1695947) (lf 2007219)) (node (node (lf 12416458903) (lf 139650862661696) (lf 12416458903) (lf 12416458903)) (lf 34638576115739) (lf 990912328639266970) (lf 3260687)) (node (lf 1319069) (lf 17114325167) (lf 128108608643239) (lf 3391829)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 1135039063399415980) (lf 3408255))) (node (node (node (lf 253969) (lf 16107315312) (lf 253969) (lf 253969)) (lf 7084346957107568115856) (lf 16174948553) (lf 208915598770268)) (node (node (lf 102814874558611) (lf 126458467762266) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 1135028616763637916) (lf 3309861)) (node (lf 29139809902627) (lf 106115557171377) (lf 136905372803241) (lf 3424613)) (node (lf 129204361715875) (lf 1044949476249747592) (lf 69826438291535) (lf 13422362629)))) (node (node (node (node (lf 1204359) (lf 11274616839) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 6241755211) (lf 8855513644349823500462)) (node (node (lf 1319057) (lf 12885426228) (lf 1319057) (lf 1319057)) (lf 11363464596172608782356) (lf 761877) (lf 17114718399)) (node (node (lf 12684861595) (lf 139654889193596) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 14832771233) (lf 3391797)) (node (lf 11745435815) (lf 15235342531) (lf 129207851638955) (lf 3375473))) (node (node (node (lf 73735) (lf 15704580202) (lf 73735) (lf 73735)) (lf 12819243183) (lf 1695823) (lf 1085498367919587536)) (node (node (lf 10182836931262867980292) (lf 131953878499386) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953526441) (lf 1794139) (lf 3211529)) (node (lf 12819112095) (lf 69823216705567) (lf 6644342821) (lf 3211591)) (node (lf 10920724719606218145800) (lf 56630151028807) (lf 68727060930605) (lf 3473785))) (node (node (node (lf 368669) (lf 12886089792) (lf 368669) (lf 368669)) (lf 91882494582086001678942224) (lf 1958095) (lf 134155586912434)) (node (node (lf 101165808402580) (lf 128656283091016) (lf 101165808402580) (lf 101165808402580)) (lf 11584834534455804051482) (lf 6241869853) (lf 3277077)) (node (lf 2885984291) (lf 35738356228145) (lf 1071984270166999238) (lf 3424599)) (node (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 1957999) (lf 1089543))) (node (node (node (lf 385055) (lf 16912621692) (lf 385055) (lf 385055)) (lf 3959857203) (lf 680003) (lf 1711436585126035516)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 1794207) (lf 3309863)) (node (lf 3020234789) (lf 7121298999747529801888) (lf 1117024664621465768) (lf 3359079)) (node (lf 1053937981860438178) (lf 58829979639883) (lf 140203907735787) (lf 14630469637)))) (node (node (node (node (lf 1597587) (lf 12482723847) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 7315497029) (lf 1974385)) (node (node (lf 1812127763) (lf 15435874356) (lf 1812127763) (lf 1812127763)) (lf 12819308711) (lf 1761367) (lf 3195139)) (node (lf 14832378013) (lf 139101174472861) (lf 876643) (lf 3277113)) (node (lf 127005338427555) (lf 5167947843) (lf 1062978719843958954) (lf 3482023))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 5302214727) (lf 1085498367650955440)) (node (node (lf 1252017190627065862) (lf 109964048269376) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 16711622825) (lf 1558296054712582170) (lf 3195149)) (node (lf 12819095703) (lf 12953575599) (lf 195719646969892) (lf 3195211)) (node (lf 97318121824393) (lf 98530627489893313900199942) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 1286289) (lf 14362484822) (lf 1286289) (lf 1286289)) (lf 132503030849709) (lf 12396576851988690042896) (lf 25233924152)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 8389369885) (lf 3277083)) (node (lf 11208532131) (lf 11806208975238779568176) (lf 1071983720075411622) (lf 3391835)) (node (lf 58827831861283) (lf 5436416069) (lf 69826572574823) (lf 1187973))) (node (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 6107586579) (lf 139104127525053)) (node (node (lf 2214830107) (lf 136354877866086) (lf 2214830107) (lf 2214830107)) (lf 68723570860077) (lf 2089167) (lf 3522857)) (node (lf 774711505958748292) (lf 869299194036617376) (lf 1925227) (lf 3506535)) (node (lf 7315234859) (lf 129206509478091) (lf 132507192058063) (lf 15704563818)))) (node (node (node (node (lf 73733) (lf 13422362631) (lf 73733) (lf 73733)) (lf 4228259887) (lf 14832738507) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 16912449588) (lf 12013707411) (lf 12013707411)) (lf 104465954029718) (lf 14430134471) (lf 3350935)) (node (lf 8117414157133615939732) (lf 1135011022429847708) (lf 6913024067) (lf 3522875)) (node (lf 1384489) (lf 630853) (lf 68727060930667) (lf 3473779))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 14027448519) (lf 679987)) (node (node (lf 14429708439) (lf 128655746220096) (lf 14429708439) (lf 14429708439)) (lf 16711688377) (lf 14832853147) (lf 3326221)) (node (lf 10625612834976808796176) (lf 12819325103) (lf 1612349146651181126) (lf 3178833)) (node (lf 128104984289445) (lf 127007083520195) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 1417373) (lf 15436226662) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 16174948559) (lf 16712106168)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844221098) (lf 139103053766861) (lf 3211553)) (node (lf 12013854883) (lf 11806208974138999439392) (lf 136904835915977) (lf 3318163)) (node (lf 129204361732267) (lf 128106595131529) (lf 69826572574767) (lf 12482723845))) (node (node (node (lf 1695903) (lf 119858042454056) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 14698569923) (lf 139104060407996)) (node (node (lf 2214830101) (lf 136355146301546) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 17114554575) (lf 3260715)) (node (lf 1368103) (lf 5033730115) (lf 59930564976683) (lf 3441003)) (node (lf 7315234853) (lf 120410416439491) (lf 131407411994831) (lf 16644087928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x128a488c1930aa5 0x6342a949138182 0xe2c1c48590831b 0x1e643e287a6922b) (w 0x1ef248bc6410cae 0x246e33389198d46 0x1b0a48ec6c300e5 0x1c03986970f6a)) (q (w 0xeec1ff8392923f 0x19a21ddc6450c86 0x24862d383ff85fe 0x192488c64b1221) (w 0x1ad2491c5bf0b7a 0x249602a86930f66 0x24a60568927800e 0x2ac349c693000d))) (q (q (w 0x17442a0492b8d2a 0x15434c86b6925b 0x192361c6c30d6f 0x164c2cc82150842) (w 0x24c61898922925f 0x2492499c4df00c9 0x1a492c00702e6 0x148432749358d2e)) (q (w 0x24e63528768926f 0xcd4170493b8a66 0x24fe3cb8774927b 0x1d944a0c7bb0f51) (w 0x251621086789287 0x131a4a3c64705bd 0x145c2c349498842 0x252e11e80828b0f)))) (q (q (q (w 0x1edc3bdc7c50ef5 0x145c2d08582929b 0x25462f68598929f 0x254e28b859d0b09) (w 0x1a4a5c44d1295 0x255634c86970a32 0x19024a2c41f1289 0x145429a495788da)) (q (w 0x256e1ce853692b3 0xa324aec7c50edd 0x1bfa4afc26f05ea 0x1c3a37fc6d70f12) (w 0x1e9439849419282 0x154a4b0c6c50e63 0x1eb43e44963878a 0x1cce353873292cb))) (q (q (w 0x197a4b3c7650a6d 0x8414849698566 0x25b6137896b8046 0x1bb238cc6ab0e31) (w 0x1e5c3d746ed8f4a 0x25c628a853692df 0x25ce3d486a10eca 0x25d63d587ad0f25)) (q (w 0x1f0a4bbc95d0f4d 0x25ee3d389798f8a 0x24e4389497d8d0e 0xa444c0c53712ff) (w 0x1eec3a349838a2a 0x259e35089668e8f 0x192353c6a70e99 0x1aa438a474d862a))))) (q (q (q (q (w 0x261613283788e2b 0x1dc24b7c96f0de9 0x1eec3dc49878d42 0x1a424c5c7a91313) (w 0xaf432e45f58bea 0x1f143cc498d8ac2 0x1bd24c7c6410e1a 0xbbc33549918d4a)) (q (w 0x265622f86349327 0x1f0c355878f0c39 0x266613c829a932f 0x1a224cdc26506ed) (w 0x1a224cec6ab0f86 0x2674386499f92f6 0x26862d38958933b 0x268e13c830f05c1))) (q (q (w 0x195a369c7b50da5 0x195a4d2c6a30f56 0x1f0c35589a78f4e 0x1eaa4d5c6891353) (w 0x159432d49ad8d46 0x195c2eb897c935f 0x26c62e1806492fb 0x1a124d9c7bb0ec9)) (q (w 0x1eec38749a99352 0x10d621a8684936b 0x20a4dbc3ab0a7d 0xf142a749b98472) (w 0x26f622686369377 0x26624dfc1930aa1 0x175c2a049998662 0x14542a149c18a2a)))) (q (q (q (w 0x271628a853e9387 0x246438849c78bae 0x26c62e089b09393 0x272e012802312e1) (w 0x1d8a4e6c9c90cd5 0x1eb437949cf92f2 0x27462f386848de7 0x270a37bc6a90ded)) (q (w 0x1dbe4d386ab0ede 0x199a4e9c0ef05cd 0x272c3f849d58b4e 0x2766325859293af) (w 0xb3a4edc9cf0d09 0x1a7c36549dd85ea 0x169c334469f80e6 0x14741d8853e8d97))) (q (q (w 0x27864ae876293bf 0xa523a7c7ad0e9d 0x25e43db49e392fe 0x198a4f3c66713cb) (w 0x1f0c34649e98546 0x27ae3b185d70d56 0x14da4f6c5210a9d 0x1da63a586a50ed2)) (q (w 0x27be35087a90cad 0xa724f8c5a10fe9 0x5fc2ab49f38332 0x1c3e4f7870e93eb) (w 0xa724f7c64d0535 0xf0425149f78316 0x18e4118862e8783 0x27ee12d863693f3)))))) (q (q (q (q (q (w 0x195a4fec5cf0d09 0x1a9637a86a50f5e 0x153a37ac50b0199 0x52c06949ff8786) (w 0x13844994a018576 0x19e433d83151267 0x19418b867c9407 0x280c2e185c11266)) (q (w 0x281e2fc8636940b 0xa62504c427074d 0x65c2a84a0b855e 0xc5c3a64a0d8bf2) (w 0x283e0c981cc8e9b 0xa4c15182e906f1 0x17c18d4a118522 0x10741d3431b863a))) (q (q (w 0x1ecc39a431d8712 0x284e4bf85348e6b 0x37c1f883ed124d 0x75c25a84b301b6) (w 0x1d7c3c54a1583a6 0x1e2e03985eb0d92 0x285e299891b0ecd 0x199a50cc2ff0cd5)) (q (w 0x1a543494a1b8b42 0x14ca34ac2730d27 0x246c3d54a1d873a 0x1ad635a80548f57) (w 0xa9c13782eb0519 0x287e2d083fe9237 0x24d2361c6c300e5 0x1a5a34cc6990732)))) (q (q (q (w 0x167429946978f6a 0x19a2510c517126b 0xe7c2994a238b42 0x14ca512c5170b46) (w 0x17842a0439b8736 0x246648c8766944f 0x68430e4a298cda 0x28b648c8a229457)) (q (w 0xec4517c5e10a7d 0x1aa6354872a9463 0x14d2395c5170a69 0x1a863d486a10eca) (w 0x154a3b2c4db0cf9 0x6642ab4a338332 0x28de15b829c946b 0x187251cc5d30d09))) (q (q (w 0x129c4354a3b8496 0x28fe2528852947b 0x2e415c80b301a9 0x23c04680570fae) (w 0x25c2520c857147a 0x5c414a4a4382e2 0x157c1e883e2948b 0x1f5c1d384a510a6)) (q (w 0x23403a880d00b2 0x28fa03ac8570126 0x1643eb83a707d2 0x5c03a8093011a) (w 0x15c3eb80cd0166 0x290442b808f011a 0x14aa03ac857147a 0x1902406c015002e))))) (q (q (q (q (w 0xb3a3ccc6ab0f32 0x13a4273485385d6 0x15e03a805900ae 0x218c02cc5210b21) (w 0x219c2eb85d310be 0x9e417086770c6a 0x173c19183271096 0x1a1434480d707d6)) (q (w 0x1d543e184b50966 0x24415389a70d56 0x11b402b84c90126 0x1aae03a84e910b6) (w 0x212e06082b101a5 0x14da42bc08f011a 0x213a42dc2910922 0x1d442386ab10ae))) (q (q (w 0x25fc4ad46ab90e6 0x1dca42bc171051a 0x218e3e4885f8f5a 0x197a439c9870f35) (w 0x261e328897f8572 0x15e02b86ab10d6 0x14ca355c96100e5 0x1f2434249618b36)) (q (w 0x1a8e3b986a3134f 0x15e03a84f300ad 0x193a03ac17112b1 0x9e416f4773901a) (w 0x174428e853e901b 0x28fe0b8828c947b 0x1ef2520c6f70361 0x29263358a47934a)))) (q (q (q (w 0x1a12525c7ab0cad 0x27943354a4d93ca 0x29463098590949f 0x1f0e3e187c50f1d) (w 0x1eae32b85a70f55 0x195a529c15d03dd 0xbd43354a55854e 0x2966159837694af)) (q (w 0xa3252dc7bd0cd5 0x169c29949cd939a 0x25364a6858494bb 0x18d252fc59f0ccd) (w 0x1dd429f4a618b9e 0x1b1403947758f2e 0x298e2ce872a8d8b 0x1e52532c3270d0d))) (q (q (w 0x1f2c31187958f2e 0x29a635189c694cf 0x190434289650f39 0x29ae28a85d712cb) (w 0x2872536c3230d0d 0x3c2537c5150b4e 0x163c1734a718146 0x29ce2d3861a8b1f)) (q (w 0x1f2a53ac5cf1389 0x1eb43b347758eea 0x29e613c864e94ef 0x14ca3a4c7ad0e91) (w 0x1d9e3d683950ece 0x189252ec51514b9 0x9bc1464a7b8496 0x1b1c3c486d094fb))))))) (q (q (q (q (q (q (w 0x14ca05bc073016e 0x1022368c53f13c2 0x24ec3cf49e18712 0x1b063d986c09277) (w 0xec432088730a7d 0x145428b88f290e7 0x2a061a1869094ff 0x24ee1ce893b12ad)) (q (w 0x255e12d85fb0c6d 0x2a0e2fd83450d21 0x197a4dcc03b1371 0x1e6c3204a858546) (w 0x2a1e328865a8f37 0x2a2645682ef117d 0x2a2e19c80bd0535 0xc62546c59f0c35))) (q (q (w 0x192547c06100c6 0x28ca548c4e309ca 0x6641504a338a4a 0x2a560c982989527) (w 0x171a052c0a50ee5 0x24ba2e2c5c500c6 0x171e17382df021e 0x1dce33489890f21)) (q (w 0x14542a04a978c3a 0x2a6e23386369533 0x198a54ec5b70ca5 0x169c54b4a9f8ad6) (w 0x2a8e22883e29543 0x2a8a552c10b05c1 0x11e43274aa38756 0x2aa61748370954f)))) (q (q (q (w 0x1a12555c1eb05bd 0x10c1f44aad8bc2 0x57c0ae82de955f 0x2ac60ac817a82bf) (w 0xb7a559c30f0cf5 0x1a5c00349d993b2 0x9942b48a9a8d2f 0x2ad60a483749537)) (q (w 0x198a3b9c7730c35 0x109431b4ab78ace 0x167c3344ab98c62 0x1eec3dc86ca9577) (w 0x1543af86bc8f73 0x2af6083828e8d7b 0xb7a360c6c100e5 0x16ec0324abf83c6))) (q (q (w 0x4d41704ac18b72 0x2b1608583729587 0x1c423bec7bb0ef9 0x2b1e14687118f5a) (w 0x3522c6c58d098d 0x1e5c3c04ac98086 0x14842ff85908f03 0x194455947978806)) (q (w 0x18c422186389567 0x113c22086368887 0x2b362db867a9597 0x1a1a55bc2bd156d) (w 0x52c2884acf8f86 0x2b4e1e5855695a3 0x2a5256ac0630641 0x80c1354ad784f2))))) (q (q (q (q (w 0xc76016831c95b3 0x5da4f0c41d13c1 0xac0bc41778056 0x5ee015817a82f3) (w 0xe8a1d4c02d0751 0xb41d343a3805a 0x67601d819c874f 0x9aa0bec02b02f9)) (q (w 0xf44a5426b8122 0x99e04882669297 0x2ca134c09104d1 0x24c23440b38052) (w 0x11601b804488d3 0xf3a1d2c02d0749 0xf41e643cf807a 0xf4601e83d0879b))) (q (q (w 0x2b62504c02d1411 0x81455840918122 0x2be01080ae9563 0x115a020c01f0081) (w 0xd41dc44578116 0xede01a83b68773 0x6120c3c033030d 0x8c0ba41858066)) (q (w 0x936044824c82eb 0x4fa09ec0870279 0x224127413f810e 0x25462908950849f) (w 0x2832128c08904a1 0xac45454a0d8a4a 0x2a4e13d8a929517 0x29256cc2c1153d)))) (q (q (q (w 0x145436840a38146 0x1b4628b893a814b 0x1a34dc69b000d 0x1aec02a40078d3a) (w 0x1ae635c80548d3b 0x1ca02ac6bf00a9 0x1b2403946bb8d8e 0x1afe36c812a80e7)) (q (w 0x1902095c6db0255 0x1e7432046c78f3e 0x1b663d086408d93 0x1d42320c7a30c81) (w 0x1d843ad46db8ec2 0x1c7e396871e8ea3 0x1d52095c72d0255 0x1eec38d472d8f8a))) (q (q (w 0x1d563dd87568e37 0x1b223abc7bb0f35 0x1ecc37446c98f5a 0x1be63d986f88dd3) (w 0x1cda37dc7b50df5 0x1e9435847378f6a 0x1b363d286cc8d63 0x1a6a372c7a50dc9)) (q (w 0x1e2434e469b8f4a 0x1aee3c486ba8d3b 0x1cea359c75f0d65 0x1d7c003473b8ebe) (w 0x1ce3af8072800f 0x152385c7230e15 0xe400d40558e46 0x1ee03d801a8073)))))) (q (q (q (q (q (w 0x6a01bc0370035 0xf400d403b8076 0x1de03b801a807b 0x6a03cc0790035) (w 0x204400d47239032 0x1d7e415801a8eb7 0x6a3b0c8150035 0x20bc00d47899042)) (q (w 0x1e7641f801a8f37 0x6a3cfc8370035 0x207400d47a19076 0x1e96412801a8f47) (w 0x20a00dc8330035 0x44041400f801e 0x4e00980828023 0x102041c7d10105))) (q (q (w 0x112020c085005e 0x8ac0484045804e 0x1eb60158ab08123 0x20a01bc027006d) (w 0xcc44d140838fae 0x1c8e3f087228f67 0x1d7a3adc7d90eb5 0x1f743b0475f8fe6)) (q (w 0x1e263f487888ec3 0x1e723cdc7f70f35 0x1ffc3cf479d900e 0x1e8640187a08f3f) (w 0x1e923d1c7e50f45 0x1fec00d47a58fda 0x1ed60b789588037 0x16620bbc20502ed)))) (q (q (q (w 0x28fa102c5910412 0x257a3ddc26f054a 0x5640bb47c582e2 0x164410285cc82ef) (w 0xf401d85568fa3 0x1fa603080f08faf 0x1f143f6c9c90cd1 0x164a3fbc2f50b4e)) (q (w 0x9a410788118406 0x2066061829a902b 0x221c45887f71139 0x2360468044903b) (w 0x23f2410c5230a9d 0x14ca412c5a70b42 0x20be3cd882b8a2e 0x29fc419c5a10a65))) (q (q (w 0x20ee4158902906f 0x160a41fc13501e1 0x168448149a38ba2 0x289a41dc83b147f) (w 0xe42514a278a3a 0x156c2a74ab1807a 0x166410281ec95b7 0x164256ec081088e)) (q (w 0x2b042c94adf9582 0x65c2ab4ae183d6 0x8dc11d816295c7 0x2b9e0f585c695cb) (w 0x2ba6558838f0945 0x2bae220844b07cd 0x2bb628185050025 0x1eea577c1df0b29))))) (q (q (q (q (w 0xaa444747bb85d6 0xa9c43a4af190f2 0x247a578caf10556 0x1b4c48e4af38a36) (w 0xc9c4ce87ba95eb 0x2bce28c8af2933b 0x19e257bc51511b5 0x25141c98429084e)) (q (w 0x2bee3ab87c695f3 0x248a05bc32d016d 0x2bf633c867d062e 0x161257acaf501c1) (w 0x2bfe396877b142a 0x19ea580c26f0ead 0xee2581c9230e9a 0xcb4342843b0d56))) (q (q (w 0x157c32d43b9806a 0x1aae06f89268877 0x1b0a582c2a90cad 0x1ada583c32f065a) (w 0x2c2629a891d0b46 0x2592585c7c70d09 0x1f324b2c51d0bc2 0x1cd435a4b0d8d52)) (q (w 0x2c461258622961f 0x6c40d7814d030d 0x2c560b6828c9627 0x30414d4b1785e2) (w 0xd5a58dc2b11633 0x17844d44b1d8496 0x60c0c0891e963f 0x2c8e23a87569643)))) (q (q (q (w 0x2c9642e88290d85 0x26aa593caf10cad 0x1a6a594c3270556 0x304067447788ee) (w 0x11bc23886929657 0x18ec2458536965b 0x2c5a598c291165f 0x2cce1548b1784de)) (q (w 0x278259ac5ed0a9d 0x248c33d4b37888e 0x137c2708b029673 0x5c429d4b0395fa) (w 0x5c43878a7c9677 0x145c2f28b088e1f 0x2c260bf81a894fb 0x76c169809501c5))) (q (q (w 0xea59ec6d30df6 0xdd259fc013001e 0x2b41474b418262 0x1b225a1c26f05e6) (w 0x145c46e4b4588d6 0x22fc2e988c0968f 0x38c37f81da9693 0x2d2e2eb88bc8dff)) (q (w 0xb3a5a6c9ad0e39 0x89c0d44b4f81ae 0x145c47f42218442 0x21404481b096a3) (w 0xbc01981ac96a7 0x6641e58b3e96ab 0x2d661e284a296af 0x11ac4724b5b8182)))))))) (q (q (q (q (q (q (q (w 0x2d7e328896896bb 0x152c19b80110339 0x128c14d829d09f6 0x191c3228a8b0182) (w 0x2d8615f84fb8cc6 0x7b205bc32f016d 0x9041bb4b6382ba 0x11bc238869696cb)) (q (w 0x255628d895496cf 0x1e6429b82750d31 0x1cdc48e469992aa 0x22642e9889a96d3) (w 0x2db61cf86c296d7 0x1b1a5b0cb6112d1 0x2d844114b6f927e 0x2b41494b619036))) (q (q (w 0x2dce154870e96e3 0x38a5bac0ab0525 0xa3c34e80950dae 0x3425bbc26f162e) (w 0x15f40ed4b798182 0x2dee2f088f68afb 0x19a25bec1710525 0x443cf4b7f9232)) (q (w 0x2e0e008875a9703 0x38a5bbc12916ed 0x1a2204bc127012e 0x27bc5ad412793ca) (w 0x443b049ef8182 0x211e423800f0026 0xb1c21c8af30d91 0x1cb425a84b301be)))) (q (q (q (w 0x19a2579c7bd0f6e 0x16cc3da4b858b66 0xcbc196891c970f 0x19a40fb82cc9713) (w 0x59c1484b8b85ee 0x9bc1798abc971b 0x2e3e0ca8298957b 0xbc01981710359)) (q (w 0x2e4e0cd85569723 0x131a370c6bb0dc1 0x103c25d4b95826a 0x2c144854b97896a) (w 0x262e4c58a569733 0x1a225cdc83f098d 0x167445f4b9d864e 0x9f413d87a2973f))) (q (q (w 0x2e8e17a86ca9743 0x2e96169816703b5 0xcbc1dc80b70939 0x8c14943b98d12) (w 0x2ddc5d24ba78042 0x27241474b7792be 0x1ee63dc87c69393 0x9bc5bb4ba585ea)) (q (w 0x2dde35e870105ea 0x2dd60b88b7512a9 0x15f23dcc7b90d11 0x1b8409e415582aa) (w 0x1b8617a8b728afb 0x2ea61c4841d0745 0x2562533ca670d0d 0x28ae4e085a71456))))) (q (q (q (q (w 0xbdc2d7c5af0cd1 0x2e3e13d8b8e85ef 0x299e2ef824314cd 0x230a58ec2eb1639) (w 0x153a5d5c2a9054a 0x12ac46a4bad8aea 0x2ca659488c0975f 0x2c343444bb1920a)) (q (w 0x2c761938b1d161b 0x2d5a5d6c5211759 0x2e84150819b09ea 0x12a445c80c10792) (w 0x175c45f88bd175a 0x1a1451c83230b9e 0x195c3d389790d12 0x230c3f2884f116e))) (q (q (w 0x213e5d58bb1163a 0x14425d0c4ab116d 0xc543a68a9108c2 0xc8c0a582b106e6) (w 0xaa44d587fb10ce 0x2e223fdc905120e 0x2cbc0558b550d32 0x17740b88b530522)) (q (w 0x25e44b586890d0a 0x1e9c4d989b51322 0xaa432b87a90f5e 0xba45ba486784de) (w 0x1774158891d06e6 0x1a14191832f065a 0x20d43fe826f0d12 0x2cea5aac14b10d2)))) (q (q (q (w 0x1ad25c4c39f0b52 0x2c5c5a182911256 0xbcc5b8492b84de 0x11442884b7184de) (w 0x91c2d58a910c4a 0x115c533424783e2 0xdcc0c3832300e2 0xa4c12082e90356)) (q (w 0x1a4c02080ab1422 0x1ad435786eb0e82 0xa8c5b882470d6e 0x145428d8b891256) (w 0x1ff413781710a32 0x21a441a886b0ffe 0x1543a242478296 0x1e5412346af88ae))) (q (q (w 0x2d543e487cb0de6 0xf4c4d989b50eae 0x1d06433826f08d6 0xc5c497822b1029) (w 0xdcc47b852106ee 0x173c2eb88ff0562 0x1a243428a390646 0x1b2218bc86b0ffe)) (q (w 0x13a4476846d048e 0x1c443a0879511c2 0x1f1c3e58a770de6 0x219c0a583170f92) (w 0x2c4a123c3d304de 0x1040a582b116ca 0x177436286b10dda 0xc8c197832d0bae)))))) (q (q (q (q (q (w 0x26444bc86890d0a 0x2e6415487af0f4e 0x91c41c886d1216 0x1d5a123c3d30ff6) (w 0x87412843178a3a 0x1ac602081b1035a 0x2a423a0c5d30d0d 0x1fee57e8b39062a)) (q (w 0x1c3c1798b89160d 0x2ccc34486850bba 0x1e9c4d989b512f2 0x1f8c426881b0f52) (w 0x2eac5948b1d0cae 0x241458e88c285e7 0x91e1238bab05e6 0x2342179c14b1095))) (q (q (w 0x219e482884b8956 0x23c04980570a21 0x2c1c179882280af 0x2d0c0b88b8916a6) (w 0x2ccc154826f12d6 0x1a142ee84a7011a 0x26d44c889790d12 0x1ea43d787a71366)) (q (w 0x234a047c2a90cae 0x28460478093894a 0x2844470808d05e5 0xac41b9408f811e) (w 0x5c45a94a118296 0x2ca61ce8a2094cf 0xcb45a1c5df0d0d 0x22c044862296a7)))) (q (q (q (w 0x2d9649c86c696ab 0x213c123808f10cd 0x273c51c408f848e 0x2cfa427ca21048f) (w 0x664433c4f509e2 0xf1429085570336 0x210c2e785d71102 0x13943fd4b998fb2)) (q (w 0x2d6c32287fb95fa 0x11b43ab85151102 0x1a143e384e910fe 0x2bf63ec88431732) (w 0x1d5c53b84831441 0x28e428b87c90f8e 0x129c43e8afd1106 0x115a57ec88504de))) (q (q (w 0x2bf44434b998e7e 0x21ea57ec08f1112 0x23c4438afd0956 0x2eb619389aa95fb) (w 0x221c57e887915e2 0x2d7c483408f811e 0x298e0b88a6295fb 0x52418f8207125d)) (q (w 0x205640a837706e2 0xacc47c82990336 0xc8c2e785d71202 0xb0c34486851472) (w 0x191c321886f1006 0x24ac2af89e89007 0x145428c851b11f2 0x5c4400886d1072))))) (q (q (q (q (w 0xa4415184fa9257 0x11b424588e311de 0x21bc3ab853708d6 0x1294471448b82e2) (w 0x13ee04688d505e6 0x1c445c4848b1256 0x200c3e487c714ee 0x2d7c57e826f12d2)) (q (w 0xa9458e448b811e 0x261c48388c51007 0x215a245c08f0916 0x29dc531486f8a2e) (w 0x27a625288d49257 0x23c24589871111 0x122e1588b2a811f 0x6ba370c6e11209))) (q (q (w 0x224434865712de 0x195c40e41af810a 0x25be16187150f62 0x1c6c52b8abd1679) (w 0x9bc17a828f1312 0x195c0c387a90dd6 0x59c58b8869035e 0x1cb425941af92be)) (q (w 0x13344c54afd8f6e 0x2c1a4c5c8690cae 0x2df2268c4d109a6 0x2c1a58ec2f504de) (w 0x295c17b84d709aa 0x12741c183b89657 0x2cac3de874f0d92 0x35405b804507a6)))) (q (q (q (w 0x177458e80a90156 0x11ac13786850bae 0x10cc04b849c816f 0x69c0ed862305a6) (w 0x1334149826f02ce 0x1af436b8701091e 0x13542cf85dd0d3a 0x19a417b8b2b09ae)) (q (w 0x262438d879514ae 0x1f243e387cb0e9e 0xbd4137846b016e 0x20d443587fd0546) (w 0xcb43fb82a910d2 0x1c543e086ca812f 0x52c3dc82f5012e 0x25e04786e105ea))) (q (q (w 0x2c1c376802f1625 0x2af42d686190d72 0x26244c88a570cd2 0xbd432b87a90f5e) (w 0x2c5c137896b065a 0x207405bc5dd0bae 0x262c0d741678586 0x1a1451c85d702ce)) (q (w 0x59e4b7832d065e 0x16b42cf84cd16ed 0x295c3348869157a 0x26b44c4871b0cae) (w 0x2c5c0b387c90f8e 0xbd4137896f12d6 0xef401d4167865a 0x193413d827d0946))))))) (q (q (q (q (q (q (w 0x304022829b053e 0x1ffc43588e105e6 0xc8c0b382a30552 0xbd437080970f72) (w 0x52c2454097811e 0x1a2405b868482cf 0x213432b87a712f2 0x2ec4401896f1186)) (q (w 0x25e04780971756 0xdcc116820d04d1 0xa640a58377016f 0x230415989690c8e) (w 0xa4a0d3c323064e 0x262452b8171091e 0x1a243e487c70e22 0x69e17a826f034e))) (q (q (w 0x5c42d38b750a69 0x29dc196832f123a 0xbd43de8711174e 0x25e434285dd04de) (w 0x12720d7cba30f6e 0x169c29a8b610c76 0x202c018882702e2 0x29dc40181af006a)) (q (w 0x6be5d187bd0e9e 0x1a14196832f15e5 0x122a1c1c7b712f2 0x52c41182930152) (w 0xc440d849d02e2 0x13342368383006a 0x2e9c3a78803035e 0x9bc17a87bd0e22)))) (q (q (q (w 0x18920d7c1a71746 0xe0e04580890b4e 0x2e8c3df8795035e 0xbd40d387b9034e) (w 0x2e8a04bc08f012e 0x12a443e41a7948e 0x6be046887b05e6 0x220425389ef10f9)) (q (w 0x25e40d786850bae 0x69c1518ba30f6e 0xc9c43c8323110a 0x129c43e41a7910e) (w 0x145c40a8882835f 0x152443d839d0a66 0x2704440855f0336 0x19a43de8a7710be))) (q (q (w 0x191c14c817f0b4e 0x199432f86630c86 0xacc44287d91086 0xc8c1938879034e) (w 0x76a0d3c2f50586 0xa3a1dcc14f03e6 0x2e94344448b9282 0x1b2e1dc82cc8c33)) (q (w 0x25c44281a70c31 0x9440d4408f811e 0x98c31a41a7830e 0x186623684b484a3) (w 0x1c1428d8515034d 0x2cbc34c87570dd6 0x25ac1488b910156 0x1e9c4d989b51322))))) (q (q (q (q (w 0x5c432b87a90f5e 0x185c17882a904de 0xaa43878327065a 0xbc62328510834f) (w 0x144406a84670089 0x83418f811d0232 0x1160a582b106ee 0xcb6271846515a1)) (q (w 0x242c4618a110e9a 0x23c0d387ff10d6 0x197a0d3c3270646 0x238a34cc51106d2) (w 0x1d8c3cc846b05e6 0x5c41ce851512e2 0x159447c808d11aa 0x231415986630ab2))) (q (q (w 0x23c13781a7130e 0x17b42a841a7864e 0x2dcc50888c28dc3 0x69c17a83270646) (w 0x1ee60a580d48e1f 0xc6c19180570089 0xb0c0d386650e1e 0x4c01c4045811e)) (q (w 0x147449641a78022 0x148c292879a8637 0x9341ff81748e1f 0x1adc35e87050dce) (w 0x53420a821d0212 0x19a45aa861d03fa 0x272c4e08a2b0cce 0x26243ca89590a66)))) (q (q (q (w 0x1f1c3e58a7710be 0x175c28a85a70f92 0x1d5a373c5d70d0a 0x2e12382c51b04e2) (w 0x148459a4803860a 0x20560b589249017 0x207628d82710d91 0xb7a421cb650a65)) (q (w 0x18f4146486b8686 0x1c44496c535124b 0x1044357494194ee 0x19a433383030602) (w 0x145c5b28a628823 0x28ec4d987908d5f 0xa940b8894092df 0x25d432b498b85fe))) (q (q (w 0x81c17349758c36 0x5c444549ef85c2 0x28ae53b85329423 0x119c2884af38f7a) (w 0xf461c383d0962f 0x172a58ec46707cd 0x1caa2e5c06100be 0x191c32f472b82e6)) (q (w 0x32e05e80ca9657 0x6a59ac7990f6d 0xe644934b3d8b4e 0x2b45b2c39f16c3) (w 0x2dde2af83cc96eb 0x2cea5bec5510aae 0x1b9c3af4b85873a 0x2e9e3de8668974b)))))) (q (q (q (q (q (w 0x19823f6c7ed051d 0x2e9400d4bb18546 0xa40138b78974b 0x2ece12581a896f3) (w 0x197a5dac64712fd 0x9e43914bb78582 0x260e0b889829773 0x72c0e7822d04d5)) (q (w 0xae02e80270056 0x2eee28c851b0d25 0x1e92041c4f90105 0x1e7c2538bbd96f2) (w 0x340058009176a 0x1a863508656977f 0x119c1f44bc182e2 0x2f160a583789787))) (q (q (w 0x1e6438a84850521 0x145c29a87630eda 0x3325e3c2a902e2 0x119c1f1814b0942) (w 0x12ac25387890f4a 0x1e7c0168029004e 0x340058009176a 0x2f2e24982909793)) (q (w 0x245da86570f3d 0xa8c5e6c00d0016 0xad43ec4bcf977e 0x9e43b087e10f76) (w 0x26d4006800b0012 0x2f243f28bcf0f52 0x7a42c947e1977e 0x1e7c15387dc977f)))) (q (q (q (w 0x340058009176a 0x243f08b3c9793 0x1ee23f0c00d0016 0xa7a5e7c029004e) (w 0x2f3a5e8c18f066e 0x245e487a30546 0x1f725e4c00b001a 0x1f863f0866905ea)) (q (w 0x1f843de89ad1799 0x114431247e19792 0x1f845dc4bc98482 0x24006800b0f42) (w 0xd7408083568fc3 0x1e9406086f48203 0x1e7c0148027094e 0x24006800b176a))) (q (q (w 0xbcc18c867c8deb 0x16c01384a70f4a 0x2ed43cf864700ba 0x1f84006800b0012) (w 0x9a202dc6f504f2 0xf5429f405d8462 0xc3c16f46f58c36 0xdfe1bf83f28fc3)) (q (w 0x1c825dcc2bb179d 0x2f0a184c3090d3a 0x1c862b4802d004e 0x199a2d7c3050b5d) (w 0x16c459d8bc3882a 0x2f4e2f186c0979b 0x254a5eac2330aa1 0x15943314bd78ba6))))) (q (q (q (q (w 0x2e962af8ba497b3 0x3400580090aca 0x13340938a1897b7 0x7a41a282e697bb) (w 0x2f7e0f482e6868b 0xbec14681f906ad 0x2c5617d8b1497c3 0x20a5f1c4cd0cd5)) (q (w 0x2bc24a408389ee 0x89410e835697cb 0x2fa60ce82a097cf 0xdba5f5c2730ead) (w 0x1c925f6c2b10296 0x2a5a5f7c6691312 0x6725f8c24b05fe 0x3044cc4bf38472))) (q (q (w 0x8bc1354bf58562 0x2fe6092868897ef 0x1b0a5fdc44f0b21 0x8ec0414bfd8656) (w 0x16c1a186910532 0x20e22f862e80b7 0x7413982710d25 0x90431947cf8f9e)) (q (w 0x30062f0868697ff 0x1ad2601c6e70035 0x7420b83990f9e 0x134c335401d8faa) (w 0xbf400e47cf8606 0x25c414a82910402 0x5c44d989b500ea 0xbec0b98294803b)))) (q (q (q (w 0x30162ae89be8fab 0xc062d983010cd1 0x2efa603c5fd0d21 0x2ef25dfc5210c02) (w 0x340058009094a 0x1fdc02d8722977b 0x15945ed801b100e 0x1e843318bbd0f12)) (q (w 0x2415c865f0ca2 0x1e2202dc00d0016 0x1f6415b8bbd153e 0x34005800900b6) (w 0x74248897080b7 0x1f9432b87a91366 0x1d6c0b8802705e6 0x129c3d28b79056a))) (q (q (w 0x2c004805b0f3e 0x14341f1401d801a 0x33400e87f3078a 0x129c3c487a50182) (w 0x2402d879f0956 0xa4013800d0016 0x2ee43ec401d805a 0x2415382a90f46)) (q (w 0xaa013c00d0016 0xa943ec87210ad6 0x2ef43c48bcf0fca 0x7415180270ffe) (w 0x1f74006800b0012 0x2e157829e8013 0x360b582710521 0x76157833115ad))))))))) (q (q (q (q (q (q (q (q (w 0x5bc013c169124d 0x60c11085408053 0x6a40fd86b68057 0x9a016cb21123a) (w 0xb2013c9590f6a 0x145401480270056 0xe7c1cc8814804f 0xb6195868a8053)) (q (w 0x2ac202dc0090ff5 0x1f5c3af47218c9a 0xdd23dac5cf0bae 0x243da47d98226) (w 0x1f762e785568f6b 0x1c823f2c10f01e1 0x44417147218012 0x2449847f3823a))) (q (q (w 0x1fee00489228fef 0x1923ffc009125d 0x2449940658012 0x20560048a04900f) (w 0x26c23a6c0090e99 0x2456049238012 0x171e00485c6925f 0x2ba2498c0091521)) (q (w 0x243eb49338012 0xf6004803c8faf 0xea4d8c0091561 0x2403d403b8012) (w 0xe6004803880f7 0x2b7a03bc00900ed 0x2403c4a058012 0x2a460048ae680f3)))) (q (q (q (w 0x2cfa558c00915c1 0x245ab4ac18012 0x280e0048a0295bf 0x2ce2570c0091605) (w 0x240d34ae78012 0x260048866834f 0x2262124c2490d85 0x173c4fa48678ba2)) (q (w 0x195c4a18a2093eb 0x94011853a95d3 0x182419e86909607 0xb1c2c086c89673) (w 0x1cb43de84b50966 0x16c41cd45818f6e 0x2cfe0c885508737 0x29dc38889250a6d))) (q (q (w 0x19e4189892296af 0x3f457a4b798cfa 0x2bd625d84b30252 0x24c449183110cf5) (w 0x3ca5dccb7909ca 0x11d423b4bbd8216 0x10ac08e806488eb 0x2f3e296875688ef)) (q (w 0x19ac2d682f90d69 0x87c5a142f98cce 0x2d0e0f585968b5b 0x2f6e14e8bf30535) (w 0x19725f9c59d0b05 0x284c3dd465d856e 0x1bbc0c24a1382e2 0xf9c1e883e89813))))) (q (q (q (q (w 0x14dc31e829087a3 0x2e361388b8c9817 0xe9a606c0ef098d 0x1efc4904c0f8716) (w 0x13343334c119272 0x30562d38a169827 0xb9260bc5a10a69 0x250c29b4c1981de)) (q (w 0x7ee0fd83569287 0x15d21c7c38f079d 0xf3e2ab854f0376 0x1a1a60dc2ef0cd1) (w 0x2a5260ec3290bd2 0x262c3de4c1f855e 0x9141244c2187fe 0x308e15c86608493))) (q (q (w 0xc0c612c4d70cd5 0x309e30985928607 0x28ea614c5b70cf1 0x1ad2567c5d3159e) (w 0xaac32b4c2b8b56 0x30be1958688985b 0x2a62527ca4f0d0d 0x8962f48687044a)) (q (w 0x14d2618c6510cf1 0xfa20a6c51b029a 0x87c1274c338ad6 0x2ca10fc35906be) (w 0x62c14c424f802a 0x30d60f585928317 0x19a24dbc9b707c5 0xbd43f64c3785ea)))) (q (q (q (w 0x30e600b80f08fdb 0x30ee13c83430531 0x2b0261ec30f0cf9 0x15c4dc4ac18022) (w 0x221c0c988f69373 0x310609c82a0987f 0x3c00980110fad 0x27fe4ff8c4380ae)) (q (w 0x4400780130f45 0x4c3af4c4580ae 0x311e02b8011001e 0x2d8a387c5210e1d) (w 0x7dc0aa4b638466 0x7de13c886a82ab 0x2d0a435c2af17a1 0x14945714b438a52))) (q (q (w 0x24ce324893295c7 0x2b72517c51d145d 0xa9458a4add889e 0x2f4628b8bf2962b) (w 0x2f02592c7f11649 0xcc5904bc18552 0xa601180289643 0x1832022c19f0089)) (q (w 0x2062305c60b0102 0x1694395460d84fa 0x20662bb88368e57 0xb9a04bc19f012d) (w 0xe4150483781ae 0x440078bf38076 0x312602b850515da 0x8ec560c0571581)))))) (q (q (q (q (q (w 0x313602181cc9897 0xe9a627c1371295 0x31461f283e70846 0x191c629c2b90531) (w 0x4c00787a098ab 0x315262bc0570022 0x1a4427b84f91896 0x4ec1a38c5698ab)) (q (w 0x1eea62cc65109ee 0x316462a4c5b931e 0x316615f837298ab 0xd1c62ec6050d21) (w 0x190c0f485c698bf 0xa62630c0570c8e 0x2dbc51e4c63831e 0x226c433889696df))) (q (q (w 0x319628a853290cf 0x319e02b800f034d 0x2302634c0a101e1 0x5c443b4c6b8b4e) (w 0x31be59a866698db 0x292638c56507c1 0x2f62639c39d0762 0x12944484c75857e)) (q (w 0x20ce28b883298ef 0x113c27c85fb108d 0x80c0e1826698f3 0x226431c85f30b2e) (w 0xc7429988190b36 0xf841f382bf072a 0x22442b284670cc6 0x217c29f83ab0762)))) (q (q (q (w 0x226c34287c914ee 0x194444f86430dce 0x70e44b85150b9e 0x2bfc25a88371119) (w 0x226452f87b70e5a 0x8dc30284cd0b4e 0x31e442388951136 0x228427c84ed0d1e)) (q (w 0x191c44b85150386 0x227c42287db1026 0x113c2e7846b0ca2 0x13e430488468387) (w 0x17b444d4837889e 0x199c50d85a71132 0xb7c162888c95ff 0x19a428b82e90d92))) (q (q (w 0x226c412889917ae 0x8dc11e85f90c02 0x133444a84ef108e 0x1f1c4c4877d15fe) (w 0x20dc45086850f92 0x191c2e7844f0386 0x70e2358651113e 0x13ac27789b905bd)) (q (w 0x157c44a888d0aa2 0xba426681d1058a 0x19a43338bd71122 0x1b244c4877d1652) (w 0x28e43e487c714ee 0x169c32386430a2e 0x223a41bc651113e 0x223432c8c1b06e2))))) (q (q (q (q (w 0x7a411a822b0aa2 0x194444f86430466 0x10140cd8b7c95ff 0x19a41748aff0b32) (w 0x227c44d85a70c86 0x13ac27788470ca2 0x66c159829895ff 0x31844468b9d111e)) (q (w 0x1edc4bc86890646 0x13ac277884715fe 0x3e40574aff8c8e 0xfd40018399092a) (w 0x247420586cf0e6e 0xfac09487d10d76 0x12cc25a82290bba 0x25e439686890d0a))) (q (q (w 0x199c3de87b70e92 0x226457f8895099a 0x190c44d85a7106e 0x11ac24b88451026) (w 0xe328889f0386 0x12cc11484390f15 0x25e439686890d0a 0x102e15c8662815f)) (q (w 0x102a367c46718ed 0xe001878b8ab2 0x18dc41bc56518ed 0x191c32c82988c6f) (w 0x306a57fc22d045e 0xb7c3e3888d1312 0x172c2f083210d0a 0x194444f86471132)))) (q (q (q (w 0x2e7263bc59b111e 0x31ee60d8c7993ca 0x166c63b8c61111a 0x95c4478aff0c5e) (w 0x226c12e822f0456 0x2bfe328889f0dce 0x11dc16382e11119 0x1cb42888689096a)) (q (w 0x199c63787b712f2 0x13bc09a8895099a 0x145423586470262 0x1b3c31b820f0b36) (w 0x194444f86e71136 0x15c0e18003112e 0x1ef43b38c7098ef 0x133425286671122))) (q (q (w 0x145422584eb112a 0x1d9e373889b0d9e 0x1d9c423813b18ed 0x18dc57f862f0b36) (w 0x227c373889b0d9e 0x70c00188970ca2 0x225c373889b106e 0xe328889f0006)) (q (w 0x1a4431bc347108d 0xc45084f709f2 0x164c44c40038386 0x26243338a1b0b36) (w 0xc8c11a86890f8e 0x70e328889f0c86 0x18c4447865906e1 0x164c446822b1326))))))) (q (q (q (q (q (q (w 0x2264174889b18c2 0x286c5f1859b0b4e 0x227c26686430cce 0x255463746cf8ca2) (w 0x22342cd82c701be 0x204c3218c610b22 0x194444f84cd0fb6 0x15645ea82e6858f)) (q (w 0x160444d8897111a 0xb1c44c85d30bc2 0xfac06b8129123a 0x1a1425984b50872) (w 0x1edc4bc872d0d12 0x190c26681c30d9e 0x227c42288130c8e 0x15420e1c2190ca2))) (q (q (w 0x4543ff42c78336 0x8cc116837106ee 0x2e7444782b30532 0x318444686470c86) (w 0x54c0ed458180ae 0x1d9e22589b882a7 0x4ec32185510a9e 0x22542748892906f)) (q (w 0x2f56266800315ff 0x31c627980031125 0x31de00184f51125 0x227a63eca4d1435) (w 0x1a325eac65117aa 0x32063ab8c7f8f8e 0x194444f85cf18f9 0x13c44234c8397aa)))) (q (q (q (w 0x31de0018c771126 0x13a444a846d0385 0x320c63b80031126 0xe7405241c39142) (w 0x32162b2840a9907 0x211a0e1cc710385 0x16442c98447046a 0x4ec0e188990c86)) (q (w 0x32260c78a0a990f 0x1a24191858118ed 0x226433387b712f2 0x31c44508bd50386) (w 0x1b3a5eac651113e 0x13a43e388951312 0x226400188930b02 0x321c63888a10386))) (q (q (w 0xe63b8bd50b36 0xa6a2c0c20304cd 0x1b3e32381390276 0x22845eac6e71135) (w 0x180430285f3112e 0x321e3ca861c98e3 0x227c0018c7118ed 0xe0e188990ca2)) (q (w 0x1194498874d0cfd 0x15c318862f04c6 0x31c625588908387 0xde263bc4a71125) (w 0x15a431c4c8b84c6 0x13dc1a48636991b 0x31362b48c4c8c6f 0x31da647c5e11131))))) (q (q (q (q (w 0x191c4dc829d0182 0x4ec1518003113a 0x191406083c09923 0x22746488c770783) (w 0xc44e8c710006 0x3246001889d0cae 0x324e32380e905c9 0x18dc45083230d11)) (q (w 0x18de64887a712f2 0x31a2648c59f1131 0x158c4b14c698266 0x6420081ee92c7) (w 0x11141c684068803 0x14a411a81ec992b 0x1c8a64bc5910b2a 0x15c008800f0026))) (q (q (w 0x164411b81ec8e47 0x4ec5614c998b2e 0x154c62785509587 0x2e0a627c057053a) (w 0x164a5c1c0570026 0x1d6a64dc0570ff6 0xa8264ec5230a4a 0x1e7a64fc6911896)) (q (w 0x1414281801115da 0x9c458a4ca180ae 0x3a58ac6970d6e 0x15c65085050a06) (w 0x15c0098b809943 0x328e15a8b189703 0x245a60bc517182d 0x165248bc26f054e)))) (q (q (q (w 0xf42aa4ca58b6e 0x2b0400780130022 0xf0c2aa4ca780ae 0xa32654c55b0bee) (w 0x32ae0b989590402 0x1fea3fbc0570fed 0x15c3ff47fb80ae 0x19602b80648fff)) (q (w 0x201a4a5c0571295 0x15c40a480780ae 0x1d3602b874c902b 0x24ba491c0571245) (w 0x15c2e3492f80ae 0x24c602b89308b8f 0x4a576c05715d9 0x15c007401380ae))) (q (q (w 0x4602b8010801f 0x2a42502c0571409 0x15c5584a9180ae 0x2b7e02b8ade9563) (w 0x2b82501c0571405 0x15c5734ae180ae 0x69e02b81a695cf 0x16a004c0570011)) (q (w 0x15c5bc405b80ae 0x2ee602b8bb896f3 0x2e0a02bc05708ed 0x16442cb82370be2) (w 0x149c294875a88ef 0x17cc007447788ee 0x25ec5324cad8be2 0x8040fd4caf8cae)))))) (q (q (q (q (q (w 0x32c6198829883f7 0x192659c3ed0d85 0x19265ac3130622 0xb3265bc30d0616) (w 0x2d361938657169a 0x19e265cc6090d21 0x79c0084cbb8c8a 0x32fe52a8892997b)) (q (w 0xbdc26886c105f1 0x177434242f7865e 0x25e45a9899f05ee 0xbde3d487a71312) (w 0x2b4217cc4c90a21 0x14544c744d188be 0x167446e498f8f76 0x237c2eb88da9983))) (q (q (w 0x17843518a269987 0x331e328864e998b 0x2afa32ec56b0cb9 0x12043af4abf8622) (w 0x1f243444cc988fe 0x33360c9829c9997 0x7b25e9c5e517a5 0x7b62ca859102c2)) (q (w 0x9fc13485b703dd 0x4443f982e10456 0x1fce215820f00ca 0x4b414084db01e5) (w 0x19410482e305be 0x10ac3f98375022e 0x1fce11682688413 0x333e15d814b019d)))) (q (q (q (w 0x18ce2f9825b0c65 0xf32668c08d01a5 0x148c01c443f887e 0x167c6434cd38a4a) (w 0x3c00887a4990f 0x181c5694cd58026 0x181e0cc85250022 0x319a372c6e50d71)) (q (w 0x4266bc6010bfe 0x3366227813b047a 0x336e2ce896f0a69 0x337600780130f39) (w 0x307a66fc22f0c69 0x1d3433f4ce1989e 0x3396234851099c7 0x155a673c33105c1))) (q (q (w 0x2340664ce98792 0x33ae1e4803c819b 0x2442676c4a10541 0xa7a677c563077e) (w 0xbd455d4cf1831e 0x33d62fd869099e7 0x30467bc2b1053d 0x3124303872099f3)) (q (w 0x1414304868f15da 0x24cc62147218a06 0x1a441a38607034e 0x181e28185050e42) (w 0x9f40078347193d 0x140c28286070186 0x298c2ce896e8187 0x141606d86aa8a07))))) (q (q (q (q (w 0x181e1538a471241 0x964355c33706ed 0x291e28e8b6e8e43 0x2bb621184270a21) (w 0x13c45b7c01119b9 0x13a44724c4989ea 0x25dc32b4cdd894e 0xa940d649779532)) (q (w 0xff450241ad82e2 0x4641724cfb80ca 0xa8c14e4cfd81d2 0x174c387875e99ff) (w 0x1923dac7b50bae 0x12a44484d018626 0x237c51088dc9a07 0x243c42789009443))) (q (q (w 0x273c2994d05920e 0x2f02684c6891a0f 0x241444d8d0b8a2e 0x2342686c8fd110a) (w 0x193a687c8f50762 0x2f044504d118a4a 0x243c486888b147e 0x2dee5bd88fe9a27)) (q (w 0x20624a1c9430cad 0x23dc4858c01139e 0x16845e049cf91fe 0x23fc419890a9a2b) (w 0x22640b888829a2f 0x29fc68cc5371032 0x240451888f89a37 0x217c68d88d511c6)))) (q (q (q (w 0x237a518c7c914ee 0x14742a04d1d88d6 0x34c08980b29a3f 0x9bc4ee411381a2) (w 0x34864d98d1a93bb 0x22ba086c10d01e1 0x19340b14d238dce 0x26e40788235098e)) (q (w 0x349609d80150022 0x2432693c0190749 0x25e43d786890cae 0x2432694c7631272) (w 0x1a2466e49cf939e 0x34ae29b876312f2 0x5941918a7f139e 0xbbc5504d2d8cf2))) (q (q (w 0x231c484824b0ba2 0x243c47d88b51206 0x15ac0be4d2f9116 0x19145718d2d1a63) (w 0x8f42c884ed098e 0x18c00a801101e2 0xc7409d80611a4a 0xf6c00c8395074e)) (q (w 0x2272692c4eb1a4e 0x8d42c94d27812e 0x1845cd4d2d847a 0x349432483a7063a) (w 0x22e25cdc019002a 0x131a692c87d185a 0x167448342d585aa 0x42699c8251202)))))))) (q (q (q (q (q (q (q (w 0x13ac69ac13b067e 0x7940b14b9b9736 0x34be19b8d2e9a6f 0x24244638c111075) (w 0x20946848c119142 0xf6c1c383a49a13 0x34e6211863487b7 0x34ee1ee84230751)) (q (w 0xe941d480170fd1 0x20ee41d890e9a7b 0x238a69fc4ab119d 0x1b9c4824d41894e) (w 0x351641286689a87 0x351e4808935120d 0x1e21b2c3650a21 0x18d26a4c47f0902))) (q (q (w 0x352e117823d1a76 0x15bc2ab85131a11 0x31a404e80d1056a 0x3414288810b01e2) (w 0x34ec1ed8323072a 0xc742638d3d07be 0x29dc6848d4687bf 0x29fc69786890f92)) (q (w 0xe541ef855f0ad6 0x34f411c823d0646 0x352426384ed00fa 0x27408643df863a) (w 0x352c19b83de813b 0x30e41d3410d9736 0xf7e33f8a8f021e 0x1a0261cc07d067a)))) (q (q (q (w 0x155c3218c0f151e 0x129c4864d0987b6 0x24d44824d4b91ca 0x29dc51084a711fe) (w 0x29fc6a586890f92 0xe5431a8d0909d2 0x8e411e8d3b0646 0x131c0868c39045e)) (q (w 0x24d618e8b9b1a92 0x194405187e50d01 0x1f469e89350abe 0x2e6c6a484c7021a) (w 0xd8c2884935863a 0x34ec08689350cfe 0x3c3f483a6821b 0xd9414e43638026))) (q (q (w 0x11fc24080390076 0x34ec18e84c70c9a 0xd94275836286cb 0x43409d84ed0696) (w 0x195c68b410d9736 0x20ec34487c9135a 0x12ac464434b9a52 0xcfc0864365894e)) (q (w 0x23262538cd48fd3 0x15a41a582ab1705 0x3c6228b81074a 0x24d61ca84eb0026) (w 0x6c14e82a315d1 0xe43cf803b0f36 0x1e6c427801a9873 0x13ac5b78013001e))))) (q (q (q (q (w 0xc8c1ca8331126a 0x99a49ac3430276 0x18c22786350662 0x159c1d283a90026) (w 0x24d409d8d3b0aca 0x34265cd810d0fd2 0xe943d08ba50f39 0x196401c8bda974b)) (q (w 0x9e4263864f01de 0x1e84601879c97b7 0x14ac5ed84811992 0xc741d2855f0ad6) (w 0x345e27580129993 0xd0c49a813b1992 0x1fa40868b9b1a12 0x19fc32282d48fd3))) (q (q (w 0xc7408687e90cf2 0xb562f088f8821b 0x12a445b47e99202 0x323e6478896926b) (w 0x1f7a636cc6d1119 0x2bec600496d92da 0x9bc2358afb8a3a 0x23fc47088f7113a)) (q (w 0x9bc4294d099162 0x240c2cf890890a7 0x35364318a2e9a53 0x353e46b84a511c9) (w 0x343e46f8d0f0939 0x3546453808f1125 0x240c4848cf31141 0x222404b889e99e7)))) (q (q (q (w 0x22826a9c8b3121e 0x349c4434b6b96d6 0x310a693c8b1121a 0x13ac4644d558c22) (w 0x22d4679890e9aaf 0x30362408c0c99e7 0x1e926acc00f088e 0x30026adc79f094e)) (q (w 0x2bbc64b4c0190c6 0x18c64c4aef847a 0x4c26383a70c92 0x325a6aec31d06c6) (w 0x2b742278c0f00c6 0xc7409d8aef1aba 0x242c6a188f6992f 0x9bc2454d43921a))) (q (q (w 0x325c0864d5d8cae 0x13f46ab4c979736 0x1e26afc00f1702 0x131a48ac23d122a) (w 0x16442ca864905ba 0x15942af861285bb 0x35842748d5a9ac3 0x113c00983a500f6)) (q (w 0x303448a82dd0d1e 0x4345cd831d0276 0x199c6a3410d992e 0x242a48ac9b31312) (w 0x285a5cdc8e3094e 0x237250bcd3314fe 0x49c6a54c97894e 0x13a431a8d330cce)))))) (q (q (q (q (q (w 0x8bc11e84c90646 0xd2c0d18d2a9ac3 0x15a447c8889198a 0x242c68285170ab6) (w 0xc8c6b08901121e 0x351c4f588f88347 0x34bc53f8a17120e 0x68c2b2856b0abe)) (q (w 0x4ec68b84c90646 0x282469d839509da 0x136c08684270752 0x305448241a3821a) (w 0x34cc48a49eb9216 0x285e11e8cde922b 0x337e17a82ef111d 0x303c00c8add0025))) (q (q (w 0x2bbc09d84271412 0x68e0d1810d097a 0x357a56ec16300f1 0x11ac4714aef80f2) (w 0x341626e8064981f 0x432695c13718cd 0x34843d4410d9412 0x34be2b483a29a43)) (q (w 0x27aa6afc1e30b2d 0x345a4f5c8ff0a2e 0x68c086813b067e 0x23d42f088fc821b) (w 0x175c2e988f28347 0x286c54441a38346 0x3c0784a898cd6 0x358612e86349a2f)))) (q (q (q (w 0x22fa6b1c171113d 0x273a6b2c8ad064e 0x273e45888c3064e 0x359e45983271189) (w 0x243c41d89191435 0x2b04150483b9206 0xa820d3c00f034e 0x29fc6894d698336)) (q (w 0x206416a86849a27 0x1ea43d389b312f2 0xb561a586571aca 0xdb412e8c670535) (w 0x1f2415189a48697 0x35ae57882d4934b 0x312c34289a5053d 0x35ac12e86350b9e))) (q (q (w 0x26960308c691a2e 0x131a68bc14b162d 0x344c4f083a7134a 0xe5450484ef09d6) (w 0x20642f089da934b 0x269447f890b11ee 0x156c2b483951a26 0x13b408683a507ba)) (q (w 0x193c2a382a0934b 0x27609a809c8a8f 0xf7a4edccdd1219 0x131c09a85110296) (w 0x28241d283dd063a 0x65463343df934a 0x269614d82990072 0x26a458b834b14c1))))) (q (q (q (q (w 0x273a16ac2a305aa 0x13ac4d282d50562 0x15a433c8d1309de 0x28241d28d3b0ab6) (w 0xf7c322864d0902 0xb56086839509da 0x32b42ca8b630541 0x4d441f8a7118d2)) (q (w 0xc740308063098e 0x17b402c4135874e 0x131a02ccba90ae6 0x2bc44d4409d813a) (w 0xb5408681348697 0xf7e05c8038826b 0x15a41d24a618542 0x4d65048134995b))) (q (q (w 0x32f2689c2f505a5 0x165c64c85f109de 0xe9c18e80630b22 0x4d616a81350c92) (w 0x354216ac5ef0d21 0x29c42a34d51894e 0x1842638b9518d2 0x15bc50483a7063a)) (q (w 0x1a122a3c135021a 0x352c683c1a31a0e 0x131c051883e9adb 0xe9418e80610ac6) (w 0x1b9c46040a3874e 0x35c645e88c51adf 0x28e2a38a090145 0xa622a3c6471ad1)))) (q (q (q (w 0x35ce0c78d69856a 0x194c05141a7834e 0x2b8c0be8ae48147 0x13bc2758d551a92) (w 0x1934324856f09da 0x29fc2768d6c9aeb 0xf6c0318d750ac6 0x28c23c83a7074a)) (q (w 0x28e09a83951a66 0x165c5ca8cbd1931 0x28241d3831d00c6 0x184a6b6c5210f2e) (w 0x297400d4d7580fa 0x3c62b8c470022 0x446018b6e94bb 0x300e0078c57188e))) (q (q (w 0x165a6b6cd6d0145 0xc746bbc591046e 0x192c6b94d799806 0x35b42b78c031af2) (w 0x28c276810d09d6 0x32f26b6c4ef026a 0x165c64c84ef089e 0xe9c18e80630b22)) (q (w 0x28e0518d6d0c92 0x18463485470cf1 0x69a1b1c3a706c6 0xd8c030856f14e2) (w 0x13ac4f084c7074e 0x28c5048135021a 0x26e04d8038826b 0x5464c86430cf1))))))) (q (q (q (q (q (q (w 0x18403184c701e2 0x28c50483a7063a 0x122c32b40f1826a 0x3c627780f0826b) (w 0xd8e6218ae30fad 0x28c0788a091975 0x3c637281748147 0x1f62245c4ff15dd)) (q (w 0x2b946a446e58232 0x43c56247d78c9a 0x278617f88a28fb3 0xb4c167822303b5) (w 0x312c56e861283b7 0x43c5384ac58b26 0x2bbe106831e95bb 0x31143918b9d16dd))) (q (q (w 0x2d2e5a588c09933 0x32ee45082a7118d 0x2fea12ac255042d 0x34a460d4bfb8806) (w 0x306e45a890f118e 0x32f645583271179 0xe2648cc911135 0x23c44c4d298142)) (q (w 0x23c44d4d6d915a 0x129c45c4d79915e 0x35f62cf861c9af7 0xa7a6bfc5e11979) (w 0x35926c0cac118ce 0x22726b2c6891afe 0x29944474d7f808a 0x2e745a586849b07)))) (q (q (q (w 0x361e05e8c669b0b 0x278666f89e11119 0x29926c4c4a7114d 0x264a4f2c99313ca) (w 0x2e54538499398f2 0x2a82538c64d098e 0x26043dd4aa18496 0x29424c0c51502e2)) (q (w 0x2692528cd7717f6 0x31a426384eb0902 0xae4538829b0272 0x18418e8a09021a) (w 0xa62051c0a3074e 0x31a615c8a718336 0x1e403d80771805 0x16446bb861298f3))) (q (q (w 0x36365a1807b1b17 0x26a26c7c5ef19f5 0x1f5c6aa4d918556 0x34dc00847d786c6) (w 0x364e6a481ee9a6f 0x356a6cac4a711b5 0x8943614d979686 0x440ca8d369b33)) (q (w 0x2b9411686349b37 0x36426cec0111a6e 0x222447c88c50bc2 0x28b440c4d919216) (w 0xb9c0ae8556945b 0x1fc03e80ed0c22 0x62469b4d9f8a4a 0x168445f4da18022))))) (q (q (q (q (w 0x36960f582e69b47 0x368632686491b41 0x243a6d3c77d0b09 0x35526d4c9070ba6) (w 0x36ae03c807b00ee 0x222444f8d0b1201 0x367c27587d69a17 0x120432686491b56)) (q (w 0x28c08684ed1b2e 0xf6c18e848108f2 0xe942b1817d0ab6 0x8fa3ebc3a700c6) (w 0x36840f28189037e 0x182c27784eb1806 0x15bc2768c791b1a 0x120432480a3021a))) (q (q (w 0x356a0c4c7d7063a 0x36720dfc48108f2 0x8fe326864909d6 0x8fa305cd631111) (w 0x5f469d81bf09de 0xe9c03183a50ad2 0x191433c80a30312 0x17845ab89a68313)) (q (w 0xe920dfc1711756 0x2b94307423f8abe 0x2aea3ebc69109fe 0xb9a4a6c59f129a) (w 0x13ac60181e50986 0x1934051810d09de 0x8fc1d2856518f2 0x19e427684810312)))) (q (q (q (w 0x9fc24541898c8a 0x15241b1448b8c9e 0x193e61c85251a6e 0x193c32586470915) (w 0x213c3ce448b89fe 0x42327c01b0f36 0x9fc2928d37032e 0x193c572c4eb134f)) (q (w 0x30345ca817d0916 0xc741ed80630ac6 0x28c1ca83a7074a 0x174c4cb448b8312) (w 0xaa44a1464f9472 0x1e6c3ad851702e2 0x250e1ca879f0ec2 0xe8c031817d15c9))) (q (q (w 0x2e542ae8c0d1286 0x28c245855b1752 0x1ed44d443a38312 0x250e0868c068917) (w 0x1ed44cbc2a91351 0x1d8400d879d0eb6 0xc746064ae58f3e 0x158c1d24ae595ca)) (q (w 0xe8c4a180a315ca 0x156c2ae805895cb 0x301e07682e680b3 0x2b9413f81eb0022) (w 0xe8c3cb8bbf00b2 0xa7a02cc0a3021a 0xe8e01c803b0546 0xe8c2768b1f0f39)))))) (q (q (q (q (q (w 0x30343cf875f0f36 0x164051810d166e 0x23fc516890a8f2f 0x2c7e2fd8d6095cb) (w 0x4261cc1a30d09 0x356e16f81e509d6 0x15bc13f84eb034d 0x1643cb8b37172a)) (q (w 0x69e0518189021a 0x14da69bc4eb1a6d 0x26cc53f8d190c16 0x26926b0cb270f52) (w 0x5427582f106d2 0x2e5413f830b00ca 0xbc659b84c701d2 0xba41788d6115c9))) (q (q (w 0x58469b42f1872a 0xbc416f815f02ee 0x1643cb827f021a 0x62459b8b95034e) (w 0x28b4487415f8146 0x52c1bb41619206 0x26a4178c2a302ef 0x2b940b086350b9e)) (q (w 0xe54174832104ca 0x131c0748059021a 0x13b40518189166e 0x57c697842300c6) (w 0x9fc0868d5b034e 0x28c59b8b950f2e 0x1784441415f8312 0x323c29b81711102)))) (q (q (q (w 0x1ea44d98a7f0696 0x6fc47b4369964e 0xda444e88ff110e 0xe54174830f13b6) (w 0x28c02c84ed0cfe 0x57e0d38cad02be 0x1d6c593817112e5 0x69e3cf87610ebe)) (q (w 0xa0407783451ab1 0x4e405341bf8a02 0xd1613f8da4814f 0xda626382db0b2d) (w 0x1d843ce85cf132d 0x2e542c884770f3e 0xe8c2454423981a 0xa043cf801b0f3a))) (q (q (w 0x11de6c584c505c2 0xa0416b8079184d 0x122e2eb89a885af 0x1d7c00d879d0746) (w 0x29c6ac45018f3e 0x7a403281190a02 0x2fec16b82e703c6 0x29e1b484c5068a)) (q (w 0x19416bc149162d 0xb8c14081e3034e 0x108c20e84c505c2 0x28c08682d5072a) (w 0x1642b9815f0312 0x1e7c4d88d56834f 0xb8456181e901de 0x4340d3864b05be))))) (q (q (q (q (w 0x69e0af81890146 0x2dba16ac27f1555 0x108e6c78cfb13fa 0x25e4211864b0541) (w 0x1ec1d186570f4e 0x1e7c01d803900f2 0x18c20e8c0d172a 0xb540d38d2f00c2)) (q (w 0x57c0c480a3021a 0x108e18e8368834f 0x163e32584c50b1d 0x192c2c78c0d17e5) (w 0x13141a244238846 0x624211475b9686 0x434051815f0eb6 0x13b423b41a7834e))) (q (q (w 0x69c08680a30eb6 0x108e0af8bfb00b2 0x163c60684ed0a01 0x28c0af875b0846) (w 0x108e02c81a7021a 0xda420e84ed014d 0x26cc33c8a5c814f 0x1ec1d186570f52)) (q (w 0x30345ca879f00f2 0x108c05386430b1e 0x4341ca875b034e 0x57c02c81890146) (w 0x1642b283a480b3 0x157c1408c78814f 0x57e2628ba905c2 0x1640af8c0d1749)))) (q (q (q (w 0x29c08680a305aa 0x1944340415f89da 0x57e02c815f034f 0x30341b4852118f1) (w 0x28c3ad8189063a 0x2dfc2994369821a 0x6c3d085150b4e 0xda44a181bf0ebe)) (q (w 0x29c0af82e9072a 0x30c408680a30eb6 0x14ac5ed415f80b2 0x356a0dfc5590ace) (w 0x2e540df836984fe 0xda466443a3966e 0xda659b8b950746 0x16841d885cf0149))) (q (q (w 0x15643c4875f0d22 0x13b41b443a38aca 0x624051810d034e 0x33220d3c15f00b2) (w 0x20ba0dfcb37037e 0x6c6a2859f1232 0x6fc27e87a50746 0x30341ca879b0f42)) (q (w 0x35146a341bf966e 0x1f243e38a771312 0x29fc0b081a30d0a 0x8fc1ca80a706d3) (w 0x1640d3815f05d2 0x84469883a4814f 0xc8211fc23f0fae 0x190c1d3806312d2)))))))))) (q (q (q (q (q (w 0x13fc0088a83047e 0x16408681bf014e 0xb640748b9505d2 0x6240af8b37098e) (w 0x193a051c0a3034e 0x30c405140a78b3a 0x35dc009405980b2 0x28e23f8b9517f6)) (q (w 0x77411b8d3900c9 0x1104227863482bf 0x18d411685568313 0x194c53c41a78bf2) (w 0x6fe02c847f0716 0x6220afc22b02bd 0x22e20c4c01304ce 0x69c0c4423f8952))) (q (q (w 0x69e0ee82548313 0x6fc03283110cfd 0xe2423f84c701d2 0x19fc0df425580b2) (w 0x13ac6b980128747 0x15cc1d182d9074b 0x2e5408682550742 0x1641c4847f098e)) (q (w 0x19fc18781888747 0x2e541c383a30aba 0x11fc0df8d3b0716 0x16412a80630712) (w 0x8cc11b85568313 0x191c16f81ef0747 0x2e541d2441d8d02 0x15b420e82d90aea)))) (q (q (q (w 0x11fc26383a10312 0xe24051825500c6 0x16400c83870716 0x1a120c4c1bf021a) (w 0x97400941bf9aca 0x231a12ac4eb06ea 0x22d4487816105de 0x20fc03083a882c3)) (q (w 0x11fc1c484c7002e 0x273a177c0590312 0x156c2b481611ad6 0x1f941ca825505de) (w 0x5c41f810b172a 0xe2c051847f098e 0x43402c81890712 0xbbe2758ce482c3))) (q (q (w 0x58417783dd0a21 0x5c41f810b00c2 0xe2423f84c70312 0x221a0b0c4ed00b2) (w 0xbbe4588d091afe 0x131c5ca87e50cfd 0x11fc00b818902c2 0x359a0b0c0590712)) (q (w 0x34ec28841899066 0x173c5188684874b 0x29fc12e86351a9e 0xf74190880c87bb) (w 0xe9428683a900c6 0x13a42b38565072a 0x13b41c58d770ab2 0x131c074815f021a))))) (w 0x4c0b0838908fe 0x57e02c84ef09d6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16712114228),(3,14942159955973048942596),(4,118209178296482),(5,869299193029902486),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,127006546550953),(19,2194800032385321308686015562851482927395126465505192361988),(20,20855925909872747059740678),(21,886454532439454422123831173156),(22,1720444884026400799),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,17717329929),(34,9150157052351189786665),(42,15089778950057228369924),(43,130306960498860),(44,8707912662465063198914),(45,139104597401793),(46,1080995314088116392),(50,13691617436),(57,14942214005766452543494),(58,1603340847884443689),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1085498367919587535),(70,13423149193),(71,1080956278068961333),(72,131954281685163),(73,136352864600151),(75,1080933733517140009),(77,106663500767381),(78,8117553796212875280533),(81,71335294344912241560207555),(82,495455339551440964),(83,69826572542000),(87,562167573919715776909295798469988387520518),(89,10470203538),(91,594269556538370445468379701408),(97,17114652887),(101,828750303037915272),(102,900812295189479572),(120,1541591888941272553707278082113540),(128,11806208975238511067165),(134,1062977619862528191),(137,101165137281160),(147,25569517630),(149,15975159608603635302422),(154,4464382312605236477972),(158,158331889238044),(159,1297071879269629980),(166,195720317820963),(169,10994736877532027912235),(170,1342132618984276011),(175,623994626288376102421997854907),(176,9150648038179867418821),(179,14429986964),(186,10773132750418941878306),(187,106115624272048),(188,11275640994),(189,11544076450),(190,11544101029),(194,1324083581899038754),(195,1324114368627269666),(196,881489477382213941027511238719),(197,855785096216912035),(198,8560329705973257412771),(206,1035923583082487970),(209,1080992568865448047),(211,71333744647255119222907044),(214,10920765254751643549704),(215,117659019452456),(223,14094366441083625750655),(225,9335137999664952705217),(237,6369414459848786694579663816376346),(246,71939794188730202393526444),(251,140200350539946),(253,11806407135271785529389),(258,1071985919098699949),(260,626469296887544765651485155496),(271,6491123774564741343056225133461536),(272,10920972421984172711972),(274,1720571878760570927),(287,963875881494323264),(291,196271349309547),(292,18776927656597554358921924727409786884),(294,11215908654132681343016),(295,10940022933),(296,8892402629995650359469),(298,596753294819276681389723091102),(307,864788446912544936),(308,1080961229026328744),(309,1080969475564880044),(355,1071984270166999215),(362,1058450378654703779),(363,1085488469965807773),(366,589330793994158900944882360507),(375,614088990132462218649193668728),(376,106115624206393),(377,14429986952),(379,7646782895129759473395760938139652),(380,13959954525),(384,208915598417965),(385,208915598417949),(388,2515206977083842388215272709423108),(395,1878059875398467634),(397,1612350796187099174),(398,1663173),(406,139104395829441),(418,1058450378587398298),(421,864783495955685486),(433,589329282504779927391449628818),(434,14362935417),(436,76776087785534671072821308),(447,12175256455500821782597),(449,202318529044497),(455,1035952722691031239),(461,1603350193397932105),(465,1040455772025512107),(467,13691822274),(468,13691846853),(475,12027664488512367419458),(476,1342130966160039973),(477,9039890998249018392771),(480,134704604504265),(486,963883583378350274),(487,614090803816416128958354473145),(488,70126184003807081819349128),(493,15637995717),(495,13020446871),(511,1711436585125814325),(512,7637866384454172639403),(517,2040040),(520,7707625167041441959623966649876484),(538,210015244394575),(541,136905574113481),(543,963885232645791938),(545,1085497268139319472),(555,1513254010252525640),(564,1080978823360118984),(570,14647124667723489001476),(581,572023680713678904),(616,132505916793025),(637,1135017070213529724),(641,4169459615445604016169),(642,15121510078609214046209153087049875460),(675,1103508915050897558),(702,23575750731575332442341382),(704,864788446912536744),(707,1630363545428901930),(710,71637525772793750729613466),(726,1720444884227596335),(727,1711436585461260333),(738,138554573168874),(739,71939757254703061325463722),(741,138554371817629),(762,140203907670206),(771,563016481458626613),(773,138549740404773),(774,118210252177555),(780,190221686366234),(793,72846488553457668425375913),(795,16443236404),(800,237501088940082),(807,572019282331656240),(814,136905573867689),(841,14351864145614343290884),(842,117570471166459236979884036),(843,14499438098204019703812),(844,9187577547976674386109),(845,14647012050793696116740),(846,14794631044877875544068),(847,15089787958356128956422),(848,544994935116857380),(849,24093122670),(850,19932323896),(851,3514709),(852,3547457),(853,869295894964854944),(855,4169446090902021226537),(856,50516668086735677387039559220268965924),(857,3318025),(858,14315015698961427202052),(859,14499483139698522718212),(860,14610163604140780027908),(861,14794640053176776130566),(862,14942204997467551956996),(863,15347970310097510547478),(864,14351918195407746891782),(865,1582216129875072045039775274549252),(866,14610172612439680614406),(867,233103042428978),(868,231453774987314),(869,6369414459848860486064506487029797),(870,3252501),(871,16443179167),(872,486447589735604274),(873,3219739),(876,235302065684530),(877,3514711),(880,8892389116999288766630),(882,869299193499590805),(883,69827377897575),(884,3186983),(886,3252519),(889,3449129),(890,911232071944355007634801967177),(891,3547433),(892,3186987),(893,3219755),(895,17614096474918247351157474233877225490),(898,229253677752355),(901,3350833),(903,127008827916394),(904,3449141),(906,3547445),(908,3383611),(909,3416379),(911,3547451),(912,869295894897696928),(913,927843789497942074),(917,195720250826797),(918,3383643),(920,3252551),(921,3514697),(922,3187019),(923,3219787),(925,3318091),(928,1720444884228071486),(931,3416405),(932,3449173),(934,139101912703165),(935,3449175),(936,3514715),(938,3416411),(939,229254751731762),(941,8707921669112615887011),(946,139104597270716),(947,109414226124958),(948,187473309761572),(951,544992184458739750),(953,4612194985665668710460),(954,1724939137335443526),(957,3383659),(958,3416427),(960,3481963),(964,900826588974825544),(965,16712081639),(970,3481969),(972,227055728476210),(973,1053948976305422442),(974,1144020968852832382),(975,1116999371088609400),(977,873803891698974784),(981,563016481458847800),(982,1400997),(985,139101174456474),(986,7158066364011812626543),(988,106115221323912),(989,1387144423317872681),(993,3137905),(994,11363757331797856657449),(999,1711436583984963613),(1000,76171182144862937689981130),(1002,11363487114170745593876),(1004,869299194036461723),(1006,1040455772025438319),(1008,9334921800491271078058),(1012,9298212981914779746415),(1014,37782916625420250870333460),(1017,1080961228892078247),(1019,1139541013624758459),(1021,139104127639708),(1023,8781708649255677542556),(1025,208915598319661),(1027,139103053766828),(1029,1085496718383702214),(1032,8781713157805590323373),(1034,1139544862318354625),(1036,1603407919570575428),(1038,231452701007907),(1040,1071984270166769859),(1042,131957099831405),(1045,195720318378052),(1051,1103512766160625855),(1053,9372081025201866506308),(1055,102265051635858),(1057,486442641329258546),(1059,113261375897652),(1061,131954818097264),(1063,69826572542020),(1065,11584848046354197815322),(1067,29621376075439943899824169),(1069,107605761581434954997710884),(1071,3449191),(1073,3137895),(1075,1080992568865316916),(1077,106114617516182),(1079,32341459169572859542913065),(1081,33249260510082084213694514),(1124,963883581633183865),(1160,1044962120431984809),(1161,14430126278),(1162,126039814934830801083924548),(1163,4464553463685533098037),(1164,3121509),(1165,11363739320698083385380),(1166,14462598659850004201478),(1167,1582191371073917402547305542893572),(1168,1711436585461358645),(1169,139104396091548),(1170,11363640238757300838436),(1171,1541626551262151142884897198227460),(1172,12629004730225485405573400152579817476),(1173,1896077572711030825),(1174,107605761626473150496022564),(1175,132507057873052),(1176,16980353196),(1177,1022435323785953426),(1178,900825486711251008),(1179,1099007517198532786),(1180,3481957),(1181,486442641933279282),(1182,7121289991998116454554),(1183,3481959),(1184,15532644931812305838116),(1186,139104597156043),(1187,1103486374928408746),(1188,8744747603266966757530),(1189,131404995747998),(1190,37783101322572609528234026),(1191,1630371791967707210),(1192,1085496718316355754),(1193,1630365194897940522),(1194,1769969080590188548),(1195,9408924972659376513193),(1196,195720318345252),(1197,195719647010852),(1198,3383655),(1199,11363757331797856657444),(1200,195728975347780),(1201,8523413693780588830886),(1202,572015983461023794),(1203,229254751617060),(1204,16712106177),(1205,1387139475112869893),(1206,1387210943570026501),(1207,13171484235866900537385),(1208,195719982514212),(1210,4464621033075992297528),(1211,544996034964029478),(1212,3383679),(1213,3137913),(1214,4686017992406457630776),(1215,2040052),(1216,3800335559696916586537),(1217,31132348864501445294366740),(1218,8892199941622528811168),(1219,2072825),(1220,3416445),(1221,15532721519394854182953),(1222,1121530463137570985),(1223,31132865413871204544430121),(1224,3481897),(1225,572025878327337019),(1226,1085498367919382704),(1227,572023680511942697),(1228,106115422945430),(1229,8892199942722040438944),(1230,571992890763812905),(1231,25301082174),(1232,1603350194404778020),(1233,109411956125732189210689610),(1235,8523323606392395554974),(1236,69827109437496),(1237,69827109044280),(1238,3449209),(1239,136905574195401),(1240,968389381626019986),(1241,3416421),(1242,3416373),(1243,886427939687426135477235540066),(1244,113262516822174),(1245,8781695141208057897161),(1246,8892375593004656287920),(1247,1071984270166999209),(1248,1612358493171146790),(1249,196819494158374),(1250,196819964190790),(1251,1612358493171146822),(1252,14056689230934203318292),(1253,23891599365),(1254,37782326334113491792052260),(1256,210015244574799),(1257,8080529691030267969683),(1258,208915598811228),(1259,23892639749),(1260,71939794188723605458084010),(1261,139654621519998),(1262,11585118262331840045082),(1263,13208364211565834723401),(1264,105565599539261),(1265,13171245515396144726036),(1266,4686036005154961498171),(1267,210564866211932),(1268,138551887888471),(1269,76171477301774759427276868),(1270,1071985919501590726),(1271,855786745484386458),(1272,128651249950725),(1273,1040432680939053206),(1274,1040455772024987687),(1275,828760199313776790),(1276,1085497268139327663),(1277,8892402627796626956457),(1278,25637544063),(1279,71939646596776409353797790),(1280,106114214707336),(1281,1139544861982810305),(1282,8892402629447102578844),(1283,8892375605649106927791),(1284,14832672962),(1285,869299193633906854),(1286,1085495069048692899),(1287,8560329682882036834440),(1288,1144006672784990245),(1289,3984938108422833217577),(1290,57491281263333675548262985215131041796),(1291,1085497266528575663),(1292,1711436584052072501),(1293,208915598762076),(1294,195720318304329),(1295,1711436585058705461),(1296,13135162773048992120900),(1297,208915598762044),(1298,23891632205),(1299,1612358492768493606),(1300,1607853793696514108),(1301,231454446207044),(1303,1612358492768493638),(1305,127558852591779),(1306,1071983720075411619),(1307,1121494175092883606),(1308,210015244656747),(1309,13577312605488510672937),(1310,1612350796187099206),(1311,1144042956669296749),(1312,15975132595802635272200),(1313,1603338096756564009),(1314,11363464596172608708628),(1315,4169446102448839639090),(1316,563016480049299512),(1317,563016481123303480),(1318,25569517678),(1319,4686036005154961473596),(1320,628946084214071732561583497418),(1321,1053937981860438183),(1322,206716306726965),(1323,1711436584052023349),(1324,1121502422839460000),(1325,230905831194684),(1327,1711436585461702748),(1328,873802793261252770),(1329,1603343596931948585),(1330,1720444884026400827),(1331,1333096279584350225),(1332,572019282465841222),(1333,572019281995907122),(1334,210019539738734),(1335,1603350194404778057),(1336,1040435979876712623),(1337,1657393389933281360),(1338,196828621234246),(1339,3449189),(1340,134155586912443),(1341,13577312604387119996969),(1342,3969705527226055608408041352943449498923876356),(1343,15705358435),(1344,17114710203),(1345,140203907309743),(1346,16712106041),(1347,16980582632),(1348,14020579443897663463516),(1349,12953469087),(1350,13577366650333441122384),(1351,112712828297402),(1352,71939757254703061325463715),(1353,127006345027734),(1354,1040435979876712617),(1355,4612194985665668546608),(1356,196819964190758),(1357,1085498365570457769),(1358,1117027413937463531),(1359,136902688047273),(1360,4612194985662782865449),(1361,905331286368460871),(1362,7010609527555859161245),(1363,1099002568590942386),(1364,869299194036617277),(1366,210015244607591),(1367,1044949476249731241),(1368,72846562340430663319314588),(1369,1139547610761666747),(1370,869299194305052829),(1371,136905372475561),(1372,1085498367650930864),(1373,1711436585461702716),(1374,11363613216609780801565),(1375,9335110951675620638893),(1376,113261375971486),(1377,103366643826847),(1378,23204014903317512612516392423234927468730744291474),(1379,15532428756830967447588),(1380,905324691513933972),(1381,132506722099376),(1382,1139544862318485692),(1383,38387564223372722646269993),(1384,14765654209),(1385,8781690634858913194150),(1386,1135019818925662364),(1387,1040435980078088361),(1388,16711753897),(1389,8892402627248079315142),(1390,851282596168188059),(1391,8523364145386782777502),(1392,1139544861915701441),(1393,1071983718196175011),(1394,76171477274750962639601724),(1395,1139544861915447452),(1396,544997684500004920),(1397,127557242003592),(1398,13758931104),(1399,1135011022429888668),(1400,105564391546937),(1401,209464213651524),(1402,470965917450381615364382445435432260993030),(1403,126458199302230),(1404,76473561119662243826942147),(1405,4685954936512707018802),(1406,1715922041670615114),(1407,6040502324),(1408,1878054926186668085),(1409,23891640325),(1410,206716306628649),(1411,21103076649220553042591711637287256068),(1412,10921224623563372568612),(1413,27918327918),(1414,21542985790),(1415,12212086874558538317828),(1416,13577312605486631624745),(1417,732949363068074816991870132232),(1418,4382515672016318803437522207894360869488869380),(1419,132505916743840),(1420,118210252177586),(1421,118210453553330),(1422,1085495067035615368),(1423,9408924974858399916207),(1424,2089281327771039405301756061679620),(1425,1878054926790713394),(1426,569483248557709473859642834972),(1427,206721072300153),(1428,195720653922377),(1429,16711614643),(1430,1751945887061426180),(1431,195718640074773),(1432,107605761513880960587153444),(1433,11363739317399145783337),(1434,209463542431794),(1436,140203236270255),(1437,1603340845535633449),(1438,8855310942778535420013),(1439,8781695141208057569449),(1440,869299194305052831),(1441,1062978718233223331),(1442,231453775028274),(1443,128657222557782),(1444,8855491103255029473344),(1445,8855473088856519991360),(1446,314473342382876910356147879978),(1447,11585253370320728318002),(1448,136355146301539),(1449,1720444884227678255),(1450,202317723713553),(1451,15532464787827211018276),(1452,1040449725517078678),(1453,127008023134409),(1454,139652339056723),(1455,16980582593),(1456,1541633978902386855166546592972804),(1457,102266125508775),(1458,170849024859902946555495235588),(1459,1769960285570908164),(1460,12212095882857438904326),(1461,1144046262451822644),(1462,1582198798714522049715926686810116),(1464,1387141124380196893),(1465,544968544220520489),(1466,1399617497595567998504921670402052),(1467,75264229494198190269325506),(1468,1139544862318362811),(1469,9150639029325103300719),(1470,616566079173800140566827647142),(1472,9150512897751291936888),(1473,7600842277073078861864),(1474,1603340845871177769),(1475,1603350193733214249),(1476,1603343594918682665),(1477,114859537981652103437107245),(1478,11363446580124026429460),(1479,104465954103459),(1480,1333096279584350215),(1481,1071983720075411631),(1482,990912328639266975),(1483,1558295504352813082),(1484,1747441190875791432),(1485,138555109851260),(1486,210015244263483),(1487,1053947873505157184),(1488,109964048670784),(1489,1711436585461309493),(1491,230905831325756),(1493,1116998264529788969),(1494,572023677492092984),(1495,138551887888505),(1496,136905574121529),(1497,89464679908407982143356964),(1498,2039987),(1499,16712106153),(1500,139104597450939),(1501,1751954682080706564),(1502,981873240057274514),(1503,1062978720179380399),(1504,544994935116832809),(1505,1711436585125912645),(1506,106115490054320),(1507,4464598513424896770089),(1508,1657439573716639852),(1509,93090719515503320600297508),(1510,14021128846211247677481),(1511,1878060973500547109),(1512,1630365194897940554),(1513,117572721930475793989894150),(1514,1080933737946734644),(1515,1630372891680661546),(1516,136905372541112),(1518,4686035994707789070389),(1519,8670825501388973662362),(1520,792374714829109685930913316909),(1521,208915598630972),(1522,841882645990182238463346311186),(1523,11806208974138999431207),(1524,69520245192325589634400406),(1525,1878054926186618899),(1526,106115624304816),(1527,176480005750844),(1528,37783101322573157069398057),(1530,14429987003),(1531,1080969476504428716),(1532,210015244001311),(1533,1062978719844098255),(1534,172876403910419723494068121908872589918212),(1535,8892402629997261094961),(1536,1616862092395864126),(1537,628949711139081997844359790750),(1538,1085498367583994025),(1539,8080529691030267969695),(1540,1819479540909793314),(1541,107605761446326966176481300),(1542,990912328102273171),(1543,138552827412563),(1544,76775645036632207556321348),(1545,208915598770267),(1546,563012082405703748),(1547,195721459228708),(1548,8080520683831013228691),(1549,940911205944674543591858061438),(1550,1720444883556638767),(1551,1040437629546807465),(1552,563009331411722281),(1553,16712106216),(1554,208915598376989),(1556,1139544862318485724),(1557,117269973957713831009583108),(1558,206716306726953),(1559,210015244263455),(1560,139104932954332),(1561,9187415407943923081352),(1562,8781713157805590405283),(1563,1711436585125765173),(1564,1720507014756221055),(1565,140200283406502),(1566,1139544860908855483),(1567,1116984524862701608),(1568,104465551376543),(1569,8781690634858308944030),(1570,927847088032825408),(1571,1035941175671111782),(1572,139652406558846),(1573,131405465313438),(1574,8892235968219987648678),(1575,70126220951329077441478822),(1576,1044945627757691016),(1577,136901949800614),(1578,140204444655740),(1579,1135020367473262716),(1580,1121502422839558304),(1581,29621708139352918076047401),(1582,140203504681135),(1583,17114685615),(1584,9039976582034362949807),(1585,855785096216961193),(1586,195720318345284),(1587,113261375897751),(1588,1121523313560404143),(1589,1080969472074686528),(1590,102265856147493),(1591,4612172461069388365874),(1592,13422764084),(1593,495455339551580233),(1594,136905372541121),(1595,14362288180),(1597,572025879401078843),(1598,572025879535640668),(1599,228706942304318),(1600,4685968444562810060850),(1601,495455339551465542),(1602,16712081609),(1603,15680295474736330006576),(1604,869299193633956009),(1605,8892199941622528843936),(1606,8892393607402762928297),(1607,1053968765165625396),(1608,1080992561818869812),(1609,9039890987802718191773),(1610,119860459299015),(1611,128657222738026),(1612,115461787647033619474923678),(1613,9335124487216131555484),(1614,1040456319767822376),(1615,9408767323580660957334),(1616,1148554258851151992),(1617,118210252128425),(1618,9335137999664885350570),(1619,8781695141206715383966),(1620,1085494517682479270),(1621,107605761603952953134563373),(1623,4686017990754640027704),(1624,869297544769192102),(1625,145655974592827369775372087065332959723524),(1626,139101912670395),(1627,112163139592379),(1628,140203236245679),(1629,1144019866925080633),(1630,8486367067297953923135),(1631,1693471115756355649),(1632,1053959968133062742),(1633,8855473100951147896918),(1634,69826169856038),(1635,1139547610090717362),(1637,28186763326),(1638,1040432680939102358),(1639,106114214707348),(1640,900821091819454614),(1641,127008827957394),(1642,963883581633183830),(1643,1076489519061254295),(1644,16040583331),(1645,34156213169748530847621156),(1646,139652674601081),(1647,105561505374267),(1648,574474002033296809599849275558),(1649,1139540462862434497),(1650,8855428060561995792544),(1651,869298094726332570),(1652,8781690634858913095846),(1653,1040449724778561682),(1654,968383334043762854),(1655,1040442027928871081),(1656,855785096015585430),(1657,114857324944418279247003774),(1658,140203907334319),(1659,106115624124566),(1660,118210453553318),(1662,8080516175283046555797),(1663,97867676172345),(1664,1139522868595876012),(1665,109959283662900),(1666,121510733381804),(1667,72544183289001987084664900),(1669,9298212947829717934188),(1670,9150666053124642177132),(1671,846823530906843139966814011414),(1672,1099005316765728931),(1673,94905288791508336031121434),(1674,4612231012812748922921),(1675,132505916743873),(1676,107603032057848774280364100),(1677,13135135749249117954116),(1678,131955757547603),(1679,1612349146919657510),(1680,13909899000344919121988),(1681,8855274894738653503546),(1682,13872915419314231648342),(1683,9372063014105919062136),(1684,106663500800151),(1685,113262516879511),(1686,1062978719843868847),(1689,138554573144173),(1690,113262516986019),(1693,15638077637),(1694,900828239852978331),(1695,128656283213930),(1696,138552827412601),(1697,9372081032906099441784),(1698,1711499815500619836),(1700,120410684645538),(1701,139654621479038),(1702,1724948483452756038),(1703,139652339662974),(1704,8855401027966698774649),(1705,9372081028504428544124),(1706,628946084140266739667870007454),(1710,4464382314254705270804),(1711,8707921672961711890605),(1716,104465551401126),(1718,8855491099959246184554),(1719,8855301916336417726528),(1720,9298240003516906070080),(1722,9372026984762097385631),(1723,1062978719843958959),(1724,1080966176425631856),(1725,117660630065216),(1726,13577366650333441122352),(1728,927845989192417438),(1729,14094177233268923392052),(1730,14094393462681389490235),(1731,13825851543),(1732,117660227412026),(1733,628946084214071732561583390922),(1736,623996741687014822960339845227),(1737,8634062630824485150882),(1738,126458199482470),(1740,4259929638372363518329334689455885696635027460),(1741,68311909709055914566508702),(1745,1053947874310463552),(1747,15385080012813586153514),(1748,9372081028500267327595),(1749,628946084140266739667064602770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2423f8d3d098d 0x5840af84ef0aca 0x57e0b08c3100b2 0x1921d2c25d06e9) (w 0xda41d082e9034e 0x2bb20d3c3950ae2 0x69c2af83a90296 0xdc20bcc01902f2)) (q (w 0x220a0d3c2df0456 0xda21d0c82b1676 0x158415e82591552 0x22620bcc39502f2) (w 0x29dc1b4c3a11056 0x243a1d0cd330f92 0x31a461c43dd9822 0x29e432383a107ba))) (q (q (w 0x4c276838b072a 0x11fc1c48b9509d6 0x29fc6838d4e8743 0xe842b585611a66) (w 0x3a40af839502f2 0x58427684e9098e 0x4c1c580a3021a 0x11fc1c48b9509d6)) (q (w 0x13bc009415f80b2 0x42c288417989d6 0x29fc515410b907e 0x34ec08584c68743) (w 0x1641c4847f002e 0x1660b08c3102be 0x35dc0bc410b9412 0x42c1c58059097a)))) (q (q (q (w 0x58613c89ee82bf 0x137403284bf021a 0x9521c4c059084e 0x2624544866b05d2) (w 0x2e6c41d86850f8e 0xe2427684e909de 0xe5412b86350b9e 0x5e40af84c9021a)) (q (w 0x19428585090216 0x42e02c842709ba 0x129c46e884f11bd 0x13a408589eb1076) (w 0x164264839509da 0x12ac466410b82be 0x16426d810a821b 0x57e0b88b568217))) (q (q (w 0x16421385650751 0x24543e342558216 0x157c41d8a7f1872 0xe2c0bc83a91aee) (w 0x109c26483951412 0x9540858059097a 0x9563288a028217 0x16602c84db0215)) (q (w 0x162085caf30cdd 0x109c1d4405989da 0x226450c88be8713 0xf7628783748753) (w 0x2c9a20ec66b1735 0xbfc44e44239a42 0x11de57284279186 0x108e1ca8b9b0846))))) (q (q (q (q (w 0x23dc4438a431139 0x23dc51788fe897b 0x13761088320897f 0xe9227ec99f164d) (w 0xcc467b43a58666 0x14062f98c6089ff 0x1364682450f9a5a 0x163e0078b808a57)) (q (w 0x1ea337c2810f3d 0x279c34343bb8776 0x16442268d8a8ebf 0x1d8623f84050726) (w 0x201a3cbc2811831 0xe4c03c479f8622 0x9e467347a1898a 0xbd413782cc8f4b))) (q (q (w 0x1f9628f853e8faf 0x1f2a406c4a711bd 0x360c446482f8f02 0x20fe25588a49067) (w 0x213e47a8a2711f9 0x29941258c870f95 0x225c50f88bc922b 0x5c424982949287)) (q (w 0x220c1d48d1905fe 0xea653f88bf1132 0xa6415080c907c5 0x289c517817f0756) (w 0x119c27484230927 0x24fc27e83230ae6 0x26d41d489430f5e 0x1ea44c48af11366)))) (q (q (q (w 0x121c0c44423964e 0x9b413c83171512 0x13f421189891366 0x26cc4da83a91286) (w 0x2c9c3d4898915e2 0x6246c889008313 0xea60b88c168313 0xb14446833105bd)) (q (w 0x7443ab826d050e 0x288c1748585090e 0x1df468c8c171436 0x2c2c2d089b31312) (w 0x225a162c5e114fe 0x29fc16288811a2a 0xb142748c96858b 0x265c44f41898312))) (q (q (w 0x6260c488890fd2 0x265a162c5e10695 0x3040d744238bc2 0x5fc4d482a3053a) (w 0x108c35185e1144e 0xa8c4d444238bc2 0x1784513817f0532 0x191c21186370d46)) (q (w 0x6242f082c5102a 0x108e26d867e858b 0x29f405682fd0529 0x26a42f186890656) (w 0x26cc3f8882910ba 0x1e9c4bc87a9136a 0xaa40b888bd0cae 0x311a243c8971102)))))) (q (q (q (q (q (w 0x201c0ee81e10776 0xb8416f80ed01de 0x114455830f0cfe 0x205432386890646) (w 0x1643d38979090e 0xaa42cd85a50cae 0xb1444088971782 0xb160c48a7f0ae6)) (q (w 0x1af45fc82fd06b1 0x16d43c287870d82 0x9cc01341fb83f6 0x1e142da804f1956) (w 0x7ea013c2a90d82 0x265c2f380270656 0x1aa43d38979136a 0x24fc4c8802b0f62))) (q (q (w 0xe645e084170f5e 0x195c3d489b30a6e 0xa42013c1710552 0x1af40568b8d0d2a) (w 0xaa42da87850f0e 0x22b4187867e83f7 0x7ec0f88b33100e 0x105c1cc8027117e)) (q (w 0x1ea44d989b50a6e 0x5c4154859b0cae 0x23cc44c88831782 0xb14430882d0fea) (w 0x29fc30b81890cca 0x10dc587837e804f 0x253c20a81fd0212 0x31f460b88191446)))) (q (q (q (w 0x1df44c487c914ee 0x14ca084c6850f8e 0x150a0c4c39f0b62 0x6060028181076e) (w 0x1620fdc30317f9 0x30920fec39512c2 0xff421642c5860e 0x2cb45f5869a8777)) (q (w 0x1ae41cc872f0302 0xb1429b86b70d6a 0x1ebc49f898902e2 0x26cc0c48b871396) (w 0x150a0c0c5150f52 0x319220ac0350066 0x26244d985b11786 0xff426c842c890f))) (q (q (w 0x78c03244d98b72 0x16d62748d4089fb 0x60e0c185e91531 0x13662dc805909b1) (w 0xb8416f80e909f9 0x18de253885489fb 0x129c47181811125 0x10543d3897913a2)) (q (w 0x195c3d7893f0a2a 0x15cc1e984e90c6e 0x1a562748c768303 0x1a220c0c1810552) (w 0x6ba351c9d1160e 0x99a0c0c18109d2 0x18d42c9822b041a 0x441918a608e5f))))) (q (q (q (q (w 0x17cc625868b02f2 0x1e9c4bc872f0b9e 0x1d343218647164e 0x30a426c84ef09d6) (w 0x16dc26d84670cfe 0x13f455f8d008d17 0x118c26f842c8e5f 0x14fa231c5b707fa)) (q (w 0x3c5c147858866 0x15cc34581808f0f 0x13a46ca4027804e 0xd72013c0270303) (w 0x1e92345c0870112 0xc0240ac0e9061a 0x163a180cb871232 0x250e1a08819867e))) (q (q (w 0x179e2f383b50a7d 0x1ef4665832903f5 0x62448c841c83f7 0x9cc494441d89aa) (w 0x207436482950732 0x7ea494c71116ae 0x145449487c913a2 0x1ff4470846b083a)) (q (w 0x242c28a8869106a 0x2eac18084e9083b 0x242c47b88c3084e 0x9c443889d02e2) (w 0x9740bc866e9253 0xc8c31a875b09fa 0x32dc34286890b9e 0x2d8226cc46709b2)))) (q (q (q (w 0x262425e8273058a 0x1f1c53b881d0d92 0x21a441a87fd0f92 0x12f644e88f70a2a) (w 0x1a2426c80451161 0x2e1c0c484bc808b 0x11ac02287c914ee 0x145444384e911c2)) (q (w 0x23dc494889d1216 0x2a42022c573004e 0x12fa25ec52904fe 0x1ff4084868510c6) (w 0x23dc47f85e110d2 0x12bc4858045097f 0x12441484045804e 0xb740f1880689b3))) (q (q (w 0x163c20185f1194a 0x9e4397813b067e 0x9c022805908c6 0x267444e42dd8ae6) (w 0x221c46182dd1162 0x1d3421142dd804e 0x11402c846305ba 0x206424940458ae6)) (q (w 0x9e423384ef09d6 0x1a143e4885f11ee 0x23fc2f080590ae6 0xb7601388f7008a) (w 0x11416e84e905dd 0x2eac20e4045804e 0x242c4618301084e 0x13a440a889d02e2))))))) (q (q (q (q (q (q (w 0x11449788f7110e 0x242c25784bf004e 0x14ac16b42dd804e 0x24bc4588c7b1186) (w 0x1142cd85730b76 0x12fc01382dd1216 0xb5e01384af1216 0x1f2453b80751139)) (q (w 0x16dc47f85e10d0a 0x221c022859b05ae 0xd92013c02711ee 0x116013856909d2) (w 0x34fa16bc2bb1789 0x13a447042dd8b42 0x15a446984a505df 0x200a013c045004e))) (q (q (w 0x223a022c72b1232 0x62a201c88d173a 0x4246a6418b84f6 0x214446785e10d0a) (w 0x9bc44941098fce 0x32d433f441d914e 0x26d4598875688c7 0xccc1ba44939366)) (q (w 0x77416f44bf996e 0x1cae13787988cdf 0x3202397c23505c1 0x4ec5a0475b84de) (w 0x206625588d6902b 0x276a494c4a711c9 0x190c2874027804e 0x237c37388e28a1f)))) (q (q (q (w 0x58e0f58162929f 0x350c4b0c4e91019 0x350a4b9c0270dce 0x16d601389730b6a) (w 0x9c2da81811a85 0x6060138d4319ba 0x6021ddc4610775 0x9bc5a645b589b6)) (q (w 0x1124309497385d6 0x2441298c9b0b2e 0xa9c44b42538b7e 0x36144574997917a) (w 0x184c6968298933b 0x190c3238bfb1936 0x2e3a4d2c7fb0d02 0x165c224861319b2))) (q (q (w 0x186a309c5290b26 0x25743c8853f1546 0x175c4ac87631366 0xbac6ae49cb8a2a) (w 0x22f444b88ab054e 0xe9c309859b1396 0x640ad80a919fa 0x17c0a3817b01aa)) (q (w 0x6cc0e089a500c2 0x15b402181650f5a 0x15bc0c085b512c2 0xa9c4b9415b804e) (w 0x77c4238723188a 0x94c10b81d103c6 0x29441fe806509de 0x1fec340864309d6))))) (q (q (q (q (w 0x26c0f38ac48367 0x34c06a8c670162 0x1d8427584ef056a 0x16434086430c8e) (w 0x26e0d981470086 0x319c13c833f09f9 0x7f44db41c181a6 0x7020efc5150bae)) (q (w 0x10c27584ef056a 0x77a0e0c14700c2 0x24fc0f3c61b08a2 0x1ea43d789b30f2a) (w 0x29546bd42178bae 0x85c129c4e918ee 0x9c2b6856f0086 0x1c6c5a7811e842f))) (q (q (w 0x195c09a87a90152 0x22ac15382eb04de 0x85c45e8897197a 0x51c04d859b0382) (w 0x15bc4b0815b0366 0x16d40c080270ada 0x3a42c68c928137 0x32d44ce415b8c8a)) (q (w 0x1fdc4ce41b38776 0x26cc4bc81fd0366 0xa9c32b87a90f4e 0x23d4460889b0a2a) (w 0x16d40c080270ada 0xad40e341b38136 0x1ebc49f89c102fe 0x706129820d0422)))) (q (q (q (w 0x32f40fec2a71355 0x352129c8bd112e 0x13f60a38119056a 0x32d412981c10632) (w 0x10c0c080590776 0x6cc04d85b50ade 0x94a0e0c0270ada 0x7042cd87f7042e)) (q (w 0x26e0d9809b0302 0x1e20d9c4230301 0x193413f84c7080a 0x2c42c781e905ca) (w 0x3a408f84eb09de 0x1e540f340b1828e 0x1f243e58a7710be 0x2c44588a65023f))) (q (q (w 0x136c0d9859b0ff6 0x15b42b780430302 0x9c48288f70bae 0xbba058c09b1186) (w 0x29943e486c908d6 0xeec65a88b104de 0x136c2eb851500b2 0x70427e87fa8383)) (q (w 0x227446180b10086 0x15b404d88f7120a 0x26e0c080270ade 0x226c058c2a71351) (w 0x85c0e0c1a31182 0x79e2cd80270136 0x2c645e80b1112d 0x26c0d181b303ce)))))) (q (q (q (q (q (w 0x32d445641b3804e 0x25e40ef8a6508c2 0x1ebc3d389b3127e 0x22fc44c8a550f52) (w 0x10c0c082170b3a 0x15bc04d81c10346 0x2c4013856d0366 0x2c6013809b0346)) (q (w 0x15bc021811f1559 0x167447b81a30ada 0x2c4482809b11fe 0x1c84633409b804e) (w 0x52c50084eb09de 0x2c2a058c2bb0086 0x2c404d411f9602 0x9e013856d0ade))) (q (q (w 0x13843fb815b0cf9 0x1cec384409b8ff6 0x9e01389da8163 0x1872014c0ab0051) (w 0x1e542ed8a99043a 0x2ec01c415b927e 0x149c20280a28073 0x60666f86688147)) (q (w 0x220a0d9c3470d21 0xaa43e241c18f76 0x3c0088b3c83bf 0x2c6058824c83cf) (w 0x4be097813701a5 0x183a09bc51d1345 0x225a10bc07f00fa 0x48c37f42538a2a)))) (q (q (q (w 0xbbe1ab83590436 0x23821dac3b51479 0x2b401443bb968a 0x4c25287888053) (w 0x108e66a8011001e 0x13f646785e111ad 0x23322b6cc8f1141 0x178446e458d894a)) (q (w 0xe7468d45b591ca 0x1bfe25288dc8c27 0x2292384c9e911c5 0x1294468473b894a) (w 0x258669188b48ec3 0x11a24b9c39d11ad 0x174448144698836 0x10ac2e6499d8346))) (q (q (w 0x269603f8d749347 0x26de48385d7121d 0x272e68e86e716b9 0x1a324e7c7b70cd9) (w 0x179c5b88b89160e 0x1dc43e387150ec6 0x11ac58086410f32 0x182c4db826f0a2a)) (q (w 0x241c444890f11c6 0x22cc400883910da 0x279e1378c5a93b7 0x27a6633800f0225) (w 0x29a4f5c59d159d 0x129446f40a78496 0x280e3288ae09403 0x215a515c59d1131))))) (q (q (q (q (w 0x640bd485785ea 0x28c658087c6945b 0x198a521c46b173a 0xacc3314a518582) (w 0x29f62ec891c94bb 0x2a262ed8be70a81 0x2a46043808906bd 0x2ef202bc21500ad)) (q (w 0xb6456e412d825a 0xdfe206837e85b3 0x3122200c0810801 0x14a45584aa989e6) (w 0x2ac60cd8ade9557 0x28d2390c2af0e41 0x9bc6894a358a4a 0x2b3e2e18250958b))) (q (q (w 0x1fb24cec53d1339 0x9ec6cd47ed84de 0x79e00981e695bb 0x300a104c6770411) (w 0xccc0d346778026 0x10460458410834f 0x2aca4cec6171339 0x174c48a42098412)) (q (w 0x16ac0b98958922b 0x2b7e10686349567 0x23144718a43121d 0x4c00887889487) (w 0x12241474789801e 0x2b965188d8495c3 0x22ca576c33d18b9 0x2e7446b4af392c2)))) (q (q (q (w 0x119c4fc4b0f916e 0x169c48449f98aca 0x166c58789f915ca 0x1f1c25281811932) (w 0x290c3cc87570f6e 0x1a6a4fcc46b04de 0xb3414986b9029e 0x11c423784891716)) (q (w 0x1c4436489890e36 0x135c5ce87c90f8e 0x264c19382eb09aa 0x1fac41188b911c6) (w 0x9bc4fc885511ca 0x97419b86e488df 0x34c05c8c670166 0x31d42b3808d01aa))) (q (q (w 0x11c652e814b057e 0x1a8c48446e588de 0x169c41887f910ca 0xb1461b880309aa) (w 0x1d5c3db87c714ae 0x1b9413789cb0f32 0x1a8e27784eb09da 0x198c2b58ab313b5)) (q (w 0x235423889070566 0x11ac3cc8763094a 0x13bc23786a311c6 0x11be13784ed09d6) (w 0x1a663a684250d31 0x348a237c98708dd 0x1a8e39d88b3190a 0x2acc2f3802d16d9)))))))) (q (q (q (q (q (q (q (w 0x29dc42f89790a66 0x175c30d87930f1e 0x2c5c28888af08a2 0x22d442487df102e) (w 0x3d408a873b0b36 0x30c433e82150632 0x228c351865109b6 0x348a016c219116a)) (q (w 0x1d92351c8b308e2 0x194426d82550d32 0x1c8c01686a304ab 0x13bc23788a7116a) (w 0x2942016c4ed09d6 0x2e7445e446f8ace 0x10642ee8b068d33 0x19ac16285af0d12))) (q (q (w 0x20a447a8c37023e 0x2c043e3885d0fe2 0x23ec13787990f6e 0x11ac23888ab05ea) (w 0x95447c411f91b6 0x2c043e38699023e 0x236c45588fb08d6 0x13b427584ef005a)) (q (w 0x1af43808154805b 0x262438d8b8b0fae 0x1a2426a84d70f8e 0x86465e899318f6) (w 0x311c47d88bd11f2 0x13bc28a87f110ba 0x47e31e84ed09d6 0x9563288c2914fd)))) (q (q (q (w 0x23ec0478ad919c9 0xc6408a82550a2a 0x1d946188215151e 0x13ac08f865109b6) (w 0xaf454f411f89da 0x23ec238808f04ab 0x47c28a88db0b1a 0x47e27684eb09de)) (q (w 0xb408f85151155 0x47e15a8cf0805b 0x198215ec34719e9 0x16a422b43198aca) (w 0xc4b4458d8c46 0xc8c2e784bc8b5f 0x19ea25ec6890d0a 0x137c2708cb51246))) (q (q (w 0x1e7c33d469996f2 0x25bc03a46a38cf2 0x1c8e13c8a368dcb 0x6c23c7c0e905cd) (w 0x1ab435a804102da 0x1e7e1d987e482db 0x7ba3f2c2790531 0x130417147f193de)) (q (w 0x17344d189488983 0x25264e4866a90bb 0xa72260c4c11abd 0x26c351496f9372) (w 0x1a8e06089f68137 0xc8242ec21510b9 0x8440be4993842a 0x268e515889a82fb))))) (q (q (q (q (w 0x222c481899d0a05 0x272647d88c71212 0x318a4e5cc01145d 0x31424edc279067e) (w 0x22221c5c3e50716 0x227c46289070a06 0x121414743e59202 0x27e62d0889893ef)) (q (w 0x26c4515c0bb0945 0x18bc1188266946f 0xcfc2804a438c72 0x1cbe39782e48a03) (w 0x2b9612d818f0399 0x30415c896f1631 0x19441048c3c92df 0x20b443086c28413))) (q (q (w 0x17c2e64b0f8fea 0x2f5444f45cd80c2 0xd62598c8971142 0x15c46114b3397f2) (w 0xffc6b788bc966f 0x2d0615c87e4967b 0x236a1d0c39d0741 0x1294467494f929e)) (q (w 0x1c8c4dc829a968b 0x2cda391c279056e 0x2bcc4554b37976e 0x5ee109817a95e7) (w 0x99c101820d05bd 0x13ac27784228427 0x21ce23588728847 0x131a5a6ca770c25)))) (q (q (q (w 0xb6e0f282db1b26 0x274a26ec78f09b9 0x102416d478f8502 0x1b9444442db8a56) (w 0x23e448388c5113e 0x1e5c13f80788813 0x14742c2452b8e5e 0x31846258c528dcb)) (q (w 0x10223cbc33f0c8e 0x1026699890f0fd2 0x194427587970ced 0xadc4ed479789de) (w 0x1f1c4c48b3c8fd3 0x34cc20489c91872 0x13bc33b87970fd2 0x25fc001865109d6))) (q (q (w 0x19de2e78a4e8813 0x16d2391cc670e45 0x1e5e4e185410762 0x1e5c45e8a1f11e5) (w 0x1ef4309876312ba 0x2332309ca7f169a 0x1fa439144fd89fa 0x42608488cc8e47)) (q (w 0xae43f2817f0c25 0x194438480030212 0x108c280833f1a9e 0x13bc3918409095e) (w 0x1024642897f09d6 0x5de11681768213 0x5dc27584ef1b01 0x42419882b30fca)))))) (q (q (q (q (q (w 0x13a4016410989d2 0x13b44bf80030212 0x15442268552805b 0x154c625854e8213) (w 0x1fec0f184c082ef 0x137c65a880709c2 0xd8c0ae8c068813 0x301c65343638aae)) (q (w 0x108e2a8819702ba 0x826328898d0411 0x154a260c6510d31 0x331a01dc03b007a) (w 0x155a26fc4810502 0x20bc34342398472 0x8f430844e18b06 0x26e44a585508a03))) (q (q (w 0x120401d455382ee 0x111451a461388fe 0x18456a44458892 0x154428082de8d33) (w 0x55e13f815702b2 0x5660f185bb0b25 0x1c8e11982370aa1 0x1546118822d0aa1)) (q (w 0x154c6aa827918d1 0x1e5e01684eb09de 0x13bc0bc800f0075 0x1e3c202803c905f) (w 0x263630081e90b32 0x5dc2a9882f0f2e 0x1e5e01684eb09de 0xb9a3f8c7f105cd)))) (q (q (q (w 0x140411c49c984f2 0x1e3c3d089c88473 0x16427583a30472 0x1663cb802d0b8a) (w 0x29e432c833f0fc9 0x13ac6aa80590a96 0x13bc02cc02d0f2e 0x173c0f38bf08473)) (q (w 0x310c62b87870036 0x5e40078c45108e 0x2174295417989de 0x7a42cc84c5080a) (w 0x5e40f3cbbf0c02 0x1e5c2b084eb0472 0x13740ab4239805a 0x444d381e503ce))) (q (q (w 0x108a0abc27f0aa6 0x3b409d83450c22 0x55e13f815700fa 0x7940be8d3505bd) (w 0x55c2b08011134e 0xb4275823904fe 0x34440ab86590d9e 0x13ac016823904fe)) (q (w 0x184c2b0817882af 0x55c275802d1a92 0x157c1e68ae282f3 0x7941738553047a) (w 0x18445be41e58022 0x4ec173834502ba 0x130c0bc81e500fa 0x55c326847f08f2))))) (q (q (q (q (w 0x131a0abc4eb005a 0x1d9465a82d907f2 0x331c6d5865109b6 0x194404d802d09be) (w 0x36aa0bcc15709de 0x19440bc847f0136 0x26e016815709be 0x18442118b7706c5)) (q (w 0x79403e813b068a 0x9fc6888aa70986 0x194426f809b0032 0x26e01684eb02ae) (w 0x55e225844f0a9d 0x172c32d8993128d 0x17e439185510c62 0x15640ab85530026))) (q (q (w 0x3c391878e82f3 0x13042a981790076 0x26c277855902ae 0x2634653403b805a) (w 0x17b440584ef0aa6 0x26c2ac81570076 0x13bc008403b805a 0x15640ab803b141a)) (q (w 0x297401dc02d0136 0x269c0be81a68137 0x1964275827f1aaa 0xec02c827f1a22) (w 0x166016809b0ac2 0x130c6d584eb03c9 0x193423f848108f2 0x82202cc02d00b2)))) (q (q (q (w 0xec01680590662 0x2b0463384fe80b3 0xb450184eb03ce 0x25a202cc03b00b2) (w 0x13bc01d80590c8a 0x2ae428684be80b3 0x26e2fc825d140e 0x55c04d8011105d)) (q (w 0xb402c85590076 0x1dc14087f08077 0x13bc01d405980fa 0xec321865a8077) (w 0x1e7405387a28137 0x148c3878c9d0036 0x251460640a78a4a 0xb6a0bcc4db196a))) (q (q (w 0xcfc34c878f13de 0x1cbc077800f02f2 0x13ac05380ef001e 0x1484291864b0c86) (w 0xb401d809b0ac2 0xec3218968814f 0x156404d40a7814e 0x198204dc02d014e)) (q (w 0xf141c584a30192 0x162053c6490c86 0x148404d80ed0276 0xb401d85230a4a) (w 0x237204dc4ed0077 0x2a52064c5d3168a 0x5e60c982b7189e 0x15520f2c601167d))))))) (q (q (q (q (q (q (w 0x168448541918322 0xd1c08f41e791fe 0xdcc57783768413 0x226c55d889e8473) (w 0x1eac68542d99132 0xd8e3be86e485b7 0x21021c5c04307a1 0x2b921d1c84514ce)) (q (w 0x242a1e8c2b50086 0x158c0c8442388ee 0x11de39587a68323 0x2bc223cc2eb16e5) (w 0x234a25fc2a319e2 0x129c41144c1873a 0x38c0a782d28987 0x24fc1da8410898b))) (q (q (w 0x1ea43d789751312 0x104666f888c876b 0x115c126870b0e89 0x137e22b861a89bb) (w 0x4c00780110f35 0x48c07b857c89ff 0x140622d8aae81ef 0x14ae2dd88110c61)) (q (w 0x22722a9c5d317a1 0x23c22bec8b10fda 0x8bc16f45bb88da 0x23922e5c2670456) (w 0x11ac46c4611929e 0x129c308461388da 0x9e27680268cb3 0x241447b831b11fd)))) (q (q (q (w 0x190c2b081788637 0xbf435a41798c8e 0xa5413986618d26 0x1c3e4da87570e0a) (w 0x19ec33c83111261 0x13d427889b88e47 0x1d96323829d0536 0x5340fc81a101e1)) (q (w 0xeda0a6c9590c3a 0x5c44d041a186fa 0x25020fcc55f11f6 0x258a1bec1710b4e) (w 0x30408943b78326 0x243c5dc88b48227 0x222a3c3c2ff05d6 0x14544ad817108de))) (q (q (w 0x24944ad478f94ee 0x11bc44582a502e2 0x243a3cbc71114ee 0x1e5c17f87870ca2) (w 0x19f42df89308f0f 0x1e5e2b08a508b7f 0x169c47d8b3b1116 0xf4c4b9890914de)) (q (w 0x1e762ac8a5c8f37 0x1e1c3c788c711f6 0x261c3cd890e8f0f 0x30aa3c3ca770f0e) (w 0x12ac486478f8b52 0x154450347878f0e 0x1e6e26688c48aa3 0x23a23d0c4651485))))) (q (q (q (q (w 0x243a3d1c8ef0b42 0x13b430947ed947e 0x32a463347f196ba 0x20be4a08ba69023) (w 0x211e33389191675 0x128a42ec6510cbd 0x55c48cc1770272 0x251e3218645128b)) (q (w 0x2463d68091038d 0x71e02f81e31935 0x3c01e80371639 0x1e224a7c0110026) (w 0x253e2c7894f0956 0x173c2f08a0509fd 0x258e23383e289ff 0x13fc4d4864d19fd))) (q (q (w 0x1844d88c671582 0x2aa462383a7063a 0x1e24499855b12c6 0x253c25384ab19aa) (w 0x3c01e803718ce 0xf62c780110026 0x26c427fc8c90b1d 0x1e26008800f0026)) (q (w 0x2aa43da8cff1351 0x6c3c4864d09fe 0x319c560858f007a 0xae40098011001e) (w 0x4c007803713d2 0x5c4417400f8022 0x4e137898e8023 0xf9a00dc7f70b7d)))) (q (q (q (w 0x1c8a01bc4670ad2 0x83c135401b8036 0x1b142f48540807b 0x9c4139869b1642) (w 0x804184426b8c7a 0x416148828d020a 0x3a100c0431865 0x1de03d807900ee)) (q (w 0x18d41c8845f080d 0x21fa03cc5950ffe 0x2b9a03dc8bb0f76 0x3a146c67d09ca) (w 0xadc44143098692 0xf9e27b800e8723 0x266a27fc4f915da 0x8a434445418576))) (q (q (w 0x2bf460942298d0a 0x16fe2368c6e8b1f 0x9a22f4c043006d 0x148437047898406) (w 0x1ed61e18ada8dc3 0x3a464c74d06e5 0x1b822fcc5f90bee 0xdd2499c1930aba)) (q (w 0x18ba4a7ccb7066a 0x153a4b1c5b908ca 0x174c48245898b12 0x120423f8076931b) (w 0x19412f82d688ff 0x263e09d89b88903 0x3a4cdcceb0aae 0x180400749a7866a)))))) (q (q (q (q (q (w 0x108464a85889363 0x55c0bb44218a42 0x5de2ce897482af 0x25122c4c23d0541) (w 0x2c8a4a2c5230792 0x32542ca451f8a3e 0x26e6382869a8b2b 0x1a124e4c41f1929)) (q (w 0xa2c24a49d38bae 0x29dc3a486c912b6 0x235437388cc93d3 0x2a240c248cd91a2) (w 0x280e0a880f1050a 0x53655985ab0299 0x14dc07882871405 0x53435c8b650dda))) (q (q (w 0x54428a84cb099e 0x5464888ccc81e3 0x2f7a143c56b150d 0x4ec0074911867e) (w 0x11f423d80769407 0x287e2ff8ad2941b 0x28fe2c984490b2d 0xe5e34b83970d6d)) (q (w 0x1e162ec87850c35 0x105c1cc863f0e1d 0x1d429b87d50522 0x5c428a89b3136a) (w 0xbf45b2470f854a 0xa44006829504e6 0x17cc00742fd8faa 0x4c428845f18be2)))) (q (q (q (w 0x87e381821e949f 0x333462780b919a5 0x2e60c9855d152a 0x10fe1e6843f1379) (w 0x3a140c28100ed 0x8bc134470389f2 0x1c0a4dec37306f2 0x1d443c1470389ee)) (q (w 0x1f5433082948f07 0x256c452400d801a 0x13dc118800e8cc3 0x1f5619d84f90d22) (w 0x19e2355c25d0d55 0x232427185c10d9e 0x322a367c14b0672 0x2c5c6684a51862a))) (q (q (w 0x134400780bd0296 0x6ba268c14b0d56 0x83418f82791632 0xdcc1bb811d063f) (w 0x13440a583390d9e 0x52c18f83768d9f 0x19dc31a411d823a 0xc8c19d83611116)) (q (w 0x13241748057023a 0x1b3c007845f09a2 0x476444814b0d56 0x222c43b812714ad) (w 0xdcc191833b0662 0x132443a8889023a 0x24c208ec14b09a2 0x134408e812794a2))))) (q (q (q (q (w 0x23c43b411d8296 0xc7e19d83311116 0xc7c04787e510ed 0x1344348888a89a3) (w 0xc7c106805d0fe6 0x47418f837706e6 0xa6208ec14b10ea 0xb7a18fc2790fe6)) (q (w 0x9e41b7831f0406 0x2bc4151811c863f 0xdbe3738880823b 0xdda268c5a11105) (w 0x1c0a33bc25d067a 0x145c66d42bd857a 0xee341803a8d9f 0x1b3c0b7816903b1))) (q (q (w 0x2f441f7891d0df6 0x28ec3c8877d12a6 0xcac40988450b3a 0x5a628189eb0652) (w 0x22340b4803b1129 0x26b46168503113a 0xee2ce8a3b0f26 0x157c1e2844f1231)) (q (w 0x22d413788a082d3 0x17e44fd800e8a07 0x22ec19388a88d9f 0x21dc13788749233) (w 0x222c00988fa93d7 0x27ee45088b5118e 0x21fa528c17112b5 0x138c3a64a7988da)))) (q (q (q (w 0x1b6613786d89513 0x21d21f7c3ef1965 0x104644d84111542 0x211a550c23d001d) (w 0xdf43de48478b4e 0x2a9e152892105fe 0x44e23e82b90225 0x11f6266839d108d)) (q (w 0x19145db808d0225 0xc4c05080f28227 0x327c11b81f705ce 0x1a4422782170c1e) (w 0x20820fbc2790686 0x149403b42178792 0x1e5c016460f8a46 0x5a60b489ba9043))) (q (q (w 0x222a423c5f90aa9 0x15ac4848b3103f2 0x28cc506816883f3 0x29e2af83c5014e) (w 0x26ee67584a11525 0x252c13d827d1335 0x244c1e5813b12de 0x266e30689ba9297)) (q (w 0x4ec4a5864b12dd 0xae448983cb1336 0x19344f98a0c9297 0x252e15c80c11296) (w 0x266e66582ff158d 0x151630785451455 0x198a05dc0bb19a5 0x2ce4381460f8abe))))))))) (q (q (q (q (q (q (q (q (w 0xae430787609377 0x241a3b0c94b11be 0xb447549f3930e 0x2a4e5ba82949457) (w 0x1c4440e8b5704e6 0x2f8c26687bd139a 0x13dc6254aaf88da 0x30ec1a1869109f2)) (q (w 0xb455788ea89ef 0xbfc15281710602 0x219441887f91136 0x27cc460876111ea) (w 0x954180cad9110a 0x3043b2896893e7 0x3743614aaf857e 0x12d45b88b870312))) (q (q (w 0x1c543b181830bce 0x19043cc87710ea2 0x14541378b010db2 0x1b0e266847302e2) (w 0xa641bb830b0fe5 0x1b0c4b08331063e 0x20c43fc814b1656 0x217448388f510ca)) (q (w 0x237c4848885057e 0x1d8418089f3155e 0x2a2c2278c4a863f 0xcec32382990d22) (w 0x16ba361c2bf0cbe 0x28ac18086c3063e 0x2f7447543018ec2 0x23044848761005a)))) (q (q (q (w 0x2d4687431f920e 0x22bc13c829b1632 0xae418f8323064e 0xc0450c87bd0e9e) (w 0x23ac48384cd08da 0x23044848761005a 0x3043b2431f9136 0x129455788de8d87)) (q (w 0x13cc18088d1063e 0xc7e18088d11402 0x19443b08301166d 0x83c0324301863e) (w 0x10ac1b98371022e 0xc3c61e867b022f 0x16f420480a2841f 0x28403b81ef025a))) (q (q (w 0x83c32189990316 0x1f643c4820300ca 0xc3c0d3837106e6 0x28619887e10f66) (w 0x28e00785ff13fd 0x1da096c27f0501 0xdca0c5c60d0316 0x181438141a78646)) (q (w 0xd241f341ef8d22 0x11b445d420f98be 0xc7e3cd88ba8503 0x3ca00ac01501e5) (w 0x5c05940f3802e 0x2ce13e8076802f 0x1da04fc09f00ed 0x3ac03b40ef81de))))) (q (q (q (q (w 0x1de073807681d7 0x33bc059c27b0165 0x9f613c891081cf 0x1621a4c47b1289) (w 0x9ec351405981d6 0xf9e28a878484f7 0x7da204c0b314c1 0x14c0a641f789da)) (q (w 0x14cc0b58396829b 0x7ba1cbc9550a6a 0x18fc24941ef841e 0x2ac148420f8c76) (w 0x1f74342442b84e6 0x31d439d447b8942 0x22ac30788a48927 0x124e2498961094a))) (q (q (w 0x2a9c455817910ed 0x22cc00188af12c2 0x249433045bd8ca2 0x21dc6368565054a) (w 0x1c442de846f0cc6 0x278450c87bd14ee 0xc15c84931146 0xb2249c6511166)) (q (w 0x22cc26688a90f16 0x11a404e460d8ca2 0x13ac04680d50a22 0xb4322860f0296) (w 0x18342de88a30566 0x1334454802d02f2 0x194445984930992 0x6cc11d8298813b)))) (q (q (q (w 0x191c15987030676 0x21dc56c88a482f3 0x22cc4578aa7094a 0x2740bc82bd1146) (w 0x22c204ec6510006 0xca43434179894e 0x5cc49644698bbe 0x366217dc5ab05f6)) (q (w 0x40c10f4493890e 0xe640568b148207 0x247420b870f0856 0x14540c180750a6e) (w 0x1f7c424881718da 0x26d44d9819f111a 0x87e3d7893f0f52 0x283457181970b11))) (q (q (w 0x3c0608b590c9a 0x65e27a83c509e2 0x113c40a8aa106e9 0x16f61a387028b13) (w 0x5e4453460d8d22 0x19ee4bf866189e6 0x1a8e0a582b106ed 0x19ee33d86510cc1)) (q (w 0x83e0b5820f0e09 0x1ef453b8a6f1149 0x22ac45988af1242 0x22cc553887715b2) (w 0x1b0c32f4715915e 0x1d3e25288a68e77 0x229425284f3114d 0x26bc38a888c8ecb)))))) (q (q (q (q (q (w 0x25a4451867b0eca 0x13cc04e88a68cf7 0x261c459467b8cf6 0x27415c831912c2) (w 0x22ac45384a5114a 0xae439d43198cf6 0x1db218cc3190cf7 0x5a445347159482)) (q (w 0xc644a5874e82d3 0xc6421d873b914a 0x191404e81688e9f 0x1cec2af874f0c86) (w 0x229c0bc809d8632 0x5e62978bca82d3 0xc660b483c5128d 0x274455848b1161))) (q (q (w 0xbfc5f1448b916a 0x27454e862e8a5f 0x25e427a81bf0be2 0xc6427988b50f4e) (w 0x122c457865708ce 0xc64279809d1162 0x122e15886c28633 0xa8c36143198632)) (q (w 0x150218cc3190e77 0xc640b4474f8296 0x198604e86608633 0x2740cf853d0add) (w 0xfac57a456f8632 0x1d5c2e782730b22 0x190c23986850d12 0x122c45347658eaa)))) (q (q (q (w 0x205c1d488ad0eca 0x264449f802b1092 0xaf445a89d10f5e 0x9c45487a712f2) (w 0x31b403a859b0a7a 0x26cc2b78515033e 0xc6415486570f52 0x2bd23b2c09d1162)) (q (w 0x1ce4556868907ea 0x9c413983990d36 0x228c3b281050c7e 0x26d43ef8849102e) (w 0x264449f802b0eaa 0xaf445a89d10f5e 0x9c45487a712f2 0x31b429b84170a7a))) (q (q (w 0x15bc03a8515033e 0xaa432b87a91366 0xae18c809d1162 0x27440158c2f043d) (w 0x25e42b782bd116a 0x22c415486570f4e 0x274c457402b813a 0x1e9c4bc83190ad2)) (q (w 0x41433088b4820b 0xae446802b10ee 0xa8c25386c3114d 0x274458802b0cae) (w 0x22ac0cb81688057 0x14ac5b1402b8056 0x4162f686430dc2 0x274458802b107d))))) (q (q (q (q (w 0x4fe5fc813e8057 0x32320b4cc4f0531 0x2c7c381419784c2 0x98660988e8843f) (w 0xc66694813301e5 0x5618c81330029 0xc662ad845d0c5d 0x168445f82a513f1)) (q (w 0xa9444f441789a2 0x105e20b8889118a 0x3a22ec4a903cd 0x13ea2b7c3370672) (w 0x227c15481e718ea 0x13ee20b8d331112 0x1bfa330c5a1119d 0x198404682f30b42))) (q (q (w 0x27e415481e718ea 0x13ec20b8d3309a2 0x13ee2d088dc882f 0x16cc430849311e5) (w 0x283425146ff8b42 0x16842d98b0e8e73 0x19240c68a0c8ecb 0x2fc05d8156831b)) (q (w 0xe205dc18d0946 0x215a05fc5f9042e 0x26bc4fc866104de 0x261c20b86430a26) (w 0x1684479415789a2 0x18c42218614831b 0xf145198738842f 0x2fa221c8250ab6)))) (q (q (q (w 0xf145198443018a 0x183a05fc8250ab6 0x2dcc45644438572 0x1e161a0805889a3) (w 0x2fc3d9c4a709f5 0x1984221866503ce 0x19940f384a9017f 0xae40a180d28fbb)) (q (w 0x1f7e1e9808d017a 0x1f742fc80bf0f2e 0x13d427d4815904a 0x205641285f9102a) (w 0x30440a8a350e71 0x205e27a800e8e73 0x20dc32d485789e2 0x26ac0f348378ab2))) (q (q (w 0x128414e82a3106e 0xf240598815104a 0xd1c3f6819b0646 0xf2c50187390cca) (w 0x30415048378e72 0xf2405984f51562 0x2e21e4c8370e72 0x301432587dd056e)) (q (w 0xf2427d8815104a 0x20542cd80828e73 0x3a041c8250ab2 0x55c0cd809d0f0a) (w 0xf3451a854f0aaa 0x1f7c00741578ab2 0x20c0ab8523058e 0x2fc1e988250ab2))))))) (q (q (q (q (q (q (w 0x117439c83c9102a 0xf2427d8665017e 0xfd44168b688107 0x12d41c284390af2) (w 0x134c52480fb096e 0x2a0c38140bf808e 0x55e298849481f7 0x12543a589391a35)) (q (w 0x11bc04687b90152 0xe7463a82bf08da 0xf2627487b2870b 0x2a6c3b28417017d) (w 0x12cc2e781290872 0x1a1434482290c32 0x209433289790e5a 0x2fe23684cd0b62))) (q (q (w 0xba41518985082d 0x1edc3d38be30cae 0x119c10f87ed017e 0x19941e487a305ba) (w 0x2fe0a588250b36 0x32320c6c0830319 0x27c437f421f88ce 0x20c53f818d082a)) (q (w 0x87e132821e85bb 0x209463a83850cc1 0x20c01687a3099a 0x2fe33280bf03ce) (w 0x112c0988b2b12dd 0x304489808d01a6 0x2094089846f0572 0x4c625284fb07a6)))) (q (q (q (w 0x14fa1c2c32b1665 0x79a113c543044e 0x4c633281310956 0x2fc6d182a713f1) (w 0x40a1e6c6570793 0xcac3b286c1009e 0xbfc50c8a911996 0x26b42d888250c2e)) (q (w 0x1ec435487a91312 0x6344e88415183a 0x1ebc49f808314fe 0x1e9c4bc80bf1b46) (w 0xf240cf89f9079a 0x2fc1818da28207 0xf261e687a91312 0x1a1c1ae85cf17fd))) (q (q (w 0x274416e832b17f2 0x199408184170792 0x2fc6d1818d0b36 0x25e43d7893f0f52) (w 0xf343d886a90f4e 0x4c4330882508ce 0x30bc3e782dc8207 0x40c01389d10f46)) (q (w 0x1e9c4c4893f12f2 0x19941e687a90f5e 0x368c32a818d0106 0x13cc27d4083817e) (w 0x199404187ed094e 0x198464288248107 0x199404181e70262 0x22dc6108890817f))))) (q (q (q (q (w 0x148c01c410390f6 0x28ec3e186848263 0xb76047888e831b 0xb4409e804f02a5) (w 0x245436e86fb059e 0xd6c360891d01ee 0xc9c1258c2f0bba 0x16bc16e89e10822)) (q (w 0x25e438c86a916a6 0x211440987b70f82 0x2746bc808f10ea 0x3dc4b4818081ef) (w 0x354c2d3808f0006 0x3de6bc809d0d06 0x4f6341894b1661 0x13c4326856f1631))) (q (q (w 0x304179808d16b2 0x227432b8b270546 0x26b43418b31027a 0x13a444a413d8f7a) (w 0x4f444d85a71826 0x54e65c8702827b 0x34aa16ec2b909ed 0xb7c04e435b847a)) (q (w 0x2721aec2e905ea 0x1ef4364826f05ba 0x1fc4699835d0cd2 0x191c328800318aa) (w 0x17ec34784f30d06 0x18143048a7f046e 0xb764bf860d0e06 0x29f21aec6090e05)))) (q (q (q (w 0x169c0c043c98bb6 0x1046553888a879b 0x15c220bc08f0279 0x1ef221cc65b1296) (w 0x2edc21c445d8f0e 0x13de32485448873 0x243c46384111211 0x1b9c55388808823)) (q (w 0x15161d888b689f7 0x26fa2b8c5dd1351 0x218c4e045af8ac6 0x1740d9465b93a6) (w 0x1a8c1b9820d04d2 0x17619d82b10296 0x14da0d9c563141d 0x17b42c942698732))) (q (q (w 0x6e328801a8677 0x20ea330c9b711f1 0x267447d855f12e6 0x26c60d46dd9212) (w 0x133449c88f10f7e 0x240c48489691652 0x157c36e88d7121e 0x1b76484899d11f6)) (q (w 0xc20882f31a9d 0x15842af808d0dba 0x1b76484899d11f6 0x174437fc2dd11f5) (w 0x240a2e8c55f0346 0x157c0d185d105ba 0x1c6616e89088ba3 0x17462af81a30ba2)))))) (q (q (q (q (q (w 0x267238cc1a30e31 0x68c37f473985ba 0x23ea37fc7190e72 0xf5c53d4719933a) (w 0x1efc53b87950a66 0x233a39cc5170f7a 0x36425c43d787ae 0x247439e895507ea)) (q (w 0x20b46178b0f0d3e 0x146431d88610fea 0x134c6178b0e81b3 0x14cc29d816f01b2) (w 0x1cb453d845507ae 0x1edc53b879512f2 0x240c46787bd0f7e 0x177c13088fd05ba))) (q (q (w 0x23a445f89030bba 0x34cc47e89011106 0x133450d40d985ba 0xb7439c88d682df) (w 0x174c44588f102de 0x17442b080d91a66 0x5be18086ff05ba 0x36a40b78b49118d)) (q (w 0x15842e882dd01b2 0x298c5b540d98dfe 0xafc3dc416f9212 0x25cc26684950152) (w 0x5bc3b586a70b76 0x1584046888b11e2 0x36637f80d90ba2 0x304a0b7c3a91135)))) (q (q (q (w 0x23ac0b789390f7e 0x158406c85d3110a 0x36616e86ff1a66 0x36606c82dd1b51) (w 0x220c467847d1131 0x36448088e911fa 0x36637f85610ba2 0x240427684171205)) (q (w 0x240c04d809d0192 0x13b42e8856111fa 0xc02064c6ff01b2 0x13b436e80c90ba6) (w 0x23a2064c98701b2 0x2a1a06cc8eb0ba6 0x174c1c8416f8192 0x2972130c0c90cc6))) (q (q (w 0x2a9c5a443918192 0x5bc48082610722 0xc043418b6b0ba6 0x9864c3890e82df) (w 0xb740648a87121d 0x1e5c208439182de 0x1bfc450866505ba 0x297416e816f0722)) (q (w 0x26c67940c98192 0x199433384cd11e2 0x5be48189090b3e 0x2aa409d845b0a0d) (w 0x18c02f84e70a22 0xde41b989bd045e 0x5be0b7826080bf 0x1042130c2b70d85))))) (q (q (q (q (w 0xde646b88a115b2 0x9541ebca631115 0x240c48488d706f2 0x22840b787bd14ee) (w 0x22840b787bd0f0e 0x228422e816e86f3 0x235c14383d6882f 0x29dc4508379082e)) (q (w 0x2424481816f0f7a 0xd0419f800e82df 0x16ec4fd437985be 0x165c224840687af) (w 0x297420844178b26 0x2284642855f150e 0x1176328805a88ab 0x5244cc80150f49))) (q (q (w 0xba417a805f013a 0xb447884cd0cda 0x169c49c82b30f7e 0x115422e890f03f2) (w 0x102c2b2816f1212 0x6c01683d680bf 0x159402f841102de 0x6e45084550816)) (q (w 0x353a02fc145129d 0x6e00d816f8cf6 0x9c43888a9316ad 0x27343de85b304e6) (w 0xa9417f8a191842 0x2544aa41f982e2 0xfd21ebcc15092a 0x1cdc1eb840d0732)))) (q (q (q (w 0x8a42ee8129123a 0x1ef43a486850d12 0x169c33387b712f2 0x1b9c47743d7896a) (w 0x6429484168817 0x10362b78bec8033 0x21fc44a80971151 0x29c46c3829a812f)) (q (w 0xa840cd88168823 0x157401344178182 0xf7c059829a804f 0x2efc0074017802e) (w 0x13b4410801a88ab 0x139e5068b5a8973 0x2f141bb8057142d 0x26e229dc25d0296))) (q (q (w 0x1d5c40487d30a32 0x55456245bb84de 0x16ec36a86fd01c6 0x1a403380470e36) (w 0x9bc3ab8989186e 0x2ac29682928b77 0x30dc4da87570b76 0x9bc17a84cd1312)) (q (w 0x11ac27488548b77 0x16ee26688590b76 0x11bc52e83cd0ec1 0x16ec52b43cd8ac2) (w 0x1b9c43845619312 0x17464c48ba28b77 0x19b64c489210601 0x1ee4da846f00f5)))))))) (q (q (q (q (q (q (q (w 0x1ec01685210675 0xd344c482f517c6 0x1f5c0e8866d017e 0x26241ff83270b36) (w 0x2cbc149407b8e36 0xcee4da89b302e2 0x23ac19d8ab714f1 0x14543ab828108da)) (q (w 0x1ec17a826f0dce 0xa045f188e68503 0xc02140c98905ea 0x262452e85591746) (w 0x295a140c2810677 0x26243328281063e 0xf3443c428180f6 0x156433182a30f8a))) (q (q (w 0x26d44c48ba31182 0x1ee140802d00f6 0x1ec140833b0059 0xa0603780e280f7) (w 0x23c219dc07b0971 0x262417a82dd17c6 0x2b1203dc33b00f6 0xcee2588475029e)) (q (w 0xcf6348833d0e05 0xf3641a87fd123d 0x2fc23ac5ef0c19 0x1c0a25cc989186e) (w 0x2bb46a245ef8cee 0x19b617a89890972 0xbd44c484b91a89 0x1a4625388d88cef)))) (q (q (q (w 0xcf427c8603001d 0xcf227cc66d0cee 0x169c48246038bfa 0x262425c807b186e) (w 0x30dc1538c6a8cdb 0x2b1411183b88cef 0x1b5617a826f059e 0x1f5a36ecbe311d5)) (q (w 0x1bc19283b98772 0x38c2588bce864b 0x2aec36a8095064a 0x1b5c380831f0dba) (w 0x2af40ff869d0d7a 0x19dc4b5895f051e 0x30dc33584190cda 0x9bc27684b909f2))) (q (q (w 0x26d44c482f50cca 0x2f3a18fc5610e36 0x30dc38d826f0676 0xc964c482f50cd6) (w 0x1f5c4ee828102a9 0x2ac3ab80e30252 0x30dc38d826f0912 0x262416282f50cd6)) (q (w 0x1b5c38081db099a 0x200c382869d0d7a 0x842b0871b04de 0x19ac0838c370832) (w 0xbd4149898905ea 0x30dc05f8577136a 0x19ac244826f1312 0x9bc17a82931312))))) (q (q (q (q (w 0xc9435c4107936a 0x1064011856109a6 0x30dc0ff82f50cd6 0x77a0aac1071312) (w 0x26d45704281936a 0x19ac61b852d0eae 0x9bc083898905ea 0x1d5c2748d1c864b)) (q (w 0x20c40aa88eb0a5a 0x30dc08385d104de 0x1b4596433b9312 0x53c04c84b101c6) (w 0x150419187d713ba 0x14b41928757023a 0x1c6c137814b0502 0x1a7436b86b50676))) (q (q (w 0x19ac20c81ff0ac2 0x8c4c48c3705ea 0x4a41dc406d820e 0x76c04c80e300de) (w 0x1b5c38d826f1446 0x8c35e87010d3a 0xbd433584190ac2 0x41c4c48c3703fe)) (q (w 0x266191874e80df 0x2af414082cf023a 0x19ac19d806d01fa 0x26d44c482f504de) (w 0xc8c11c406d8e36 0x2af416782a30296 0x9bc16180f501fa 0x1c6c4da82f50cca)))) (q (q (q (w 0xa3c244875681eb 0x9bc0b8852d055a 0x1a7438b834d136a 0x7fc2b0806d01ea) (w 0x30dc17a866b0832 0x1b608380231312 0x27740a784b100dd 0x19ac083871b0fae)) (q (w 0x131207ac98905ea 0x206c0aa806f0002 0x1d5c07a832f064e 0x9bc34e852d0dae) (w 0x7fc01185610e36 0xbd43358419020e 0xb144c4806d186e 0x26465d40019312))) (q (q (w 0x19ac07e8abd059e 0x26d44c482f504de 0x242403d890d0e36 0x1b618f85d10002) (w 0x145428f839b124d 0x157447888d711f6 0x8c4d980270ad2 0x7cc47880df107a)) (q (w 0x1f5c4ee8027029e 0x1d3c2b783231596 0x41c2b0871b04de 0x2424132806d00f6) (w 0x9e18f85d10002 0x24340138cbb0649 0x9e18f807b0002 0x243401381df1115)))))) (q (q (q (q (q (w 0x26d403d831f0002 0x9e237801a8003 0x73a036c7970035 0xe540b282011792) (w 0x1b447d8c651342 0x24242b582b70b4e 0x10c3df879514ee 0x20844788be30f7a)) (q (w 0x243c45082ff004e 0x6c12a88c7050e 0x9e6a5801b82de 0xe8a036c25f00c9) (w 0x195c3d78991033e 0x266103893080df 0x173c2cd85931862 0x2240458b550c4a))) (q (q (w 0x1e4c1c1886d051a 0x219429083a30de6 0x67c03788690ab2 0x211206fca8500df) (w 0x37c43480f58552 0xeac4fa406f80de 0x1e441ec81ab0c3e 0x1db44d987330dee)) (q (w 0x169c1ce8b3b0ed6 0x5c4432885110da 0xc2ac855f0ca2 0x37e04480850116) (w 0x21a415486a514cd 0x41e255885081fb 0x1bc29080df10d2 0x129c5ad88548253)))) (q (q (q (w 0x37c43486450252 0x412037c52100de 0x19fc0888647127a 0x3c3a68065159a) (w 0x8ac21e841b04ce 0x1644318862f0a56 0x14842f685b70b26 0x4460bf86e081bf)) (q (w 0x4a6037819f01bd 0x195c3d789910745 0x272207ac19f01ea 0x1a042a78591100e) (w 0xba42cd85cf038e 0x2a443128b551092 0x26d439487930f76 0xe8c37889910de6))) (q (q (w 0x67c044808b108a 0x194409488650a42 0x3d4434845d109a 0x21a43288bb100de) (w 0x1b8207ac06f01ea 0x2140d5412980de 0x10820aac1710112 0x25442c9892f01d2)) (q (w 0x1bc42b0884905ca 0x1484094817f02aa 0x17b442280f510da 0x4378412980de) (w 0x5fc09681551092 0x202c3708951071a 0x5be03780f510da 0xc3442682a506a9))))) (q (q (q (q (w 0x21242e387ff0646 0x1bc44c885610e52 0x21e1748089010e 0x4a4043811102a9) (w 0x21b4037852102de 0x21e2f6884501ea 0x21a404d8be310b1 0x1ebc3788989160a)) (q (w 0x1b840bf81551322 0x1bc07a886d05d2 0x81c03786e116c6 0x2a42043c087108a) (w 0x4464c88729054a 0x2664094c7d90029 0x2c14434809b0566 0x26443d783310f4a))) (q (q (w 0x55437885611092 0x21b403786e102fe 0xbfc088416f81ea 0x5fc0aa816f109a) (w 0x3d4436806f0dc2 0x1f92043c087108a 0xa8c0bf81090ade 0x299c0d5884d1092)) (q (w 0x1e44379898b0ac2 0x148404480850f26 0x21940b885a700de 0x3d44368845010e) (w 0x21c43285a70c4a 0x3d443680890116 0xa945f78a9080df 0x24ac3c9408585fe)))) (q (q (q (w 0x1e7443280c90c42 0x21442680890116 0x19c0378b0f0b42 0x1ac0258069008e) (w 0x21b2037c8450092 0x3f40378085930e 0x1bcc1d1406f908a 0xa9417f8a910e4e)) (q (w 0x2132043c845033e 0x1ee2044c08712d2 0xafc35384950152 0xe744ad808d0ed6) (w 0x14540b8819f07a6 0x11c025806f164a 0x19c034804900d6 0x22c63a88508117))) (q (q (w 0xb442c846d099a 0x21c42680890006 0xb742dd408780de 0x11c025806f164a) (w 0x19c034804900d6 0x3f4042808710ca 0x9e4658406f908a 0x21e02182f2810b)) (q (w 0x129c42a806f1082 0xa9c4224089820e 0x1a2a045c089109a 0x3c08f8323161a) (w 0x13d427984f110e2 0x22c03788410182 0x22631b8089109a 0x3132045c07700c9))))))) (q (q (q (w 0x1c0a07ac2650576 0x3f62b4846712ae 0x2104044879710d1 0x1b9c436410780de) (w 0x197c2b3865110ca 0x210416e88710cc6 0x12c0838b2500de 0x1a4024806b008e)) (q (w 0xadc044886900ce 0x224434806f1082 0x1eb40bd8592808f 0x12e64a87d08093) (w 0x192033c98711d9 0x78c07580e507f6 0x8bc2fa406983d6 0x203a035c55b140e))) (w 0x15942b3881f14a2 0x6f8a2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(1,16712114228),(3,14942159955973048942596),(4,118209178296482),(5,869299193029902486),(6,3434418217380709389604490785230611569684037636),(7,13825851550),(8,4612172440176251281449),(9,3800398610091699773481),(10,119857237680279),(11,855785095143063701),(12,8707921668563799457955),(13,17047691390),(14,127006546550953),(19,17047404670),(20,2545889393294543290374),(21,16443195450),(22,16711991515),(27,1085478024403820680),(28,118210520432791),(29,38387564232379921900978217),(30,1080994215583162542),(32,17717329929),(34,68726657818669),(35,17),(36,1071985919098396834),(37,623994324130717185557264957639),(42,15089778950057228369924),(43,15906611389),(44,8633950029289935356063),(45,139104597401793),(46,140203840250024),(47,918840439406461087),(50,13691617436),(51,139102851629146),(52,8670884048183659585691),(53,9408924972109620912303),(54,918840438735315100),(55,107603585509746314119127047),(57,14942214005766452543494),(58,1603340847884443689),(59,873801142919995547),(60,40047821170884990747089190730161537180),(61,1878137942200246325),(65,128651250049133),(66,106115422945446),(67,118210990448809),(69,7527145383217088184475),(70,13423149193),(71,1080956278068961333),(72,72542633555358405973295240),(73,136352864600151),(75,8855419042365208256602),(76,139103053521067),(77,16711901371),(78,16711630906),(79,106664641708181),(80,9335133471323024982194),(81,71032952232065437472768158),(82,495455339551440964),(83,136904701567177),(87,562167573919715776909295798469988387520518),(88,12212032834112997130280),(89,1589427),(91,594269556538370445468379701408),(92,1085494516138786985),(93,1044962121572991145),(95,15704498285),(97,17114652887),(100,136905305702511),(101,828750303037915272),(102,900812295189479572),(108,8855491117548680634458),(111,9335137998015416819880),(115,127007083356329),(117,873801142920011931),(119,986394983572717723),(120,151404399075434216276332814779799308424236672253120013204962983940),(121,981891931754954907),(122,1085478024068276390),(123,9298280541410708226175),(125,17114734779),(126,140203907424425),(128,11806208975238511067165),(129,7379562412979642007624),(130,74055598840513036239192235),(133,4612172461069388251196),(134,126457259958374),(137,136903627792584),(139,8744752092571600650424),(142,92367097372712),(143,104465350074518),(147,9335137990316217794720),(148,8043649715331400949911),(149,15975159608603635302422),(150,13020651699),(151,105015709786248),(152,1040456322922070167),(154,4464382312605236477972),(155,13355951675504417628234),(158,76171182041243305976504372),(159,14094609578830063738908),(166,61151708623732728287013357033615392772),(168,8560329690579155099798),(169,17114652862),(171,12544276913064916590612),(172,8892402629447102455981),(173,1914091971288031279),(175,15532464787827211018281),(176,104466155413658),(177,71032730672951778725888163),(179,14429986964),(180,8560329705972317962406),(182,528167416438781947352555924246856848244740),(186,10773132750418941878306),(187,4464621033075925188664),(188,93090940984525743198740530),(190,12684951717),(192,1711473419906547771),(193,1612358492499599401),(194,1324083581899038754),(195,1324114368627269666),(196,195721459155021),(197,968380585264742569),(198,4685981961960506794025),(200,8781690621113876734121),(203,8892393607402762903721),(206,1035923583082487970),(208,12027664488512367419461),(209,1080992568865448047),(211,869298094524858431),(214,10920765254751643549704),(215,117659019452456),(217,8523301086745796616328),(223,14094366441083625750655),(224,93095921943215958399606837),(225,9335137999664952705217),(227,9335124487216131694765),(242,8671014676765800259753),(243,1135043461243666541),(246,71939794188730202393526444),(247,2089195),(251,9408979020254696751291),(252,309512817513511648099353804804),(253,69787045954236333768619123329279770628),(254,572023677492117557),(258,1071985919098699949),(260,140199477977238),(263,229251932921891),(265,58035449946521208748359848),(267,628946386445522133719029514414),(271,1085497266058829993),(272,10920972421984172711972),(274,1720571878760570927),(275,1612345298024710191),(276,25636626479),(287,963875881494323264),(291,196271349309547),(292,18776927656597554358921924727409786884),(294,11215908654132681343016),(295,10940022933),(296,8892402629995650359469),(297,15435849780),(298,136902688121001),(304,136905641091241),(307,864788446912544936),(308,195719646961700),(309,3992006271094770016178314993566865554625576964),(317,118209849401507),(318,129205167055002),(326,139104597401788),(350,2089201),(354,208915598319645),(355,1071984270166999215),(362,1058450378654703779),(363,106115489988777),(364,14020660535082455892020),(365,623992508158930120806855573560),(366,2089209),(375,29231214808626033813761762493379106538569716686866),(376,106115624206393),(377,14429986952),(379,7646782895129759473395760938139652),(380,13959954525),(381,107605761648993897411944493),(382,51176677484931045096146877122451914756),(384,16712073328),(385,208915598417949),(388,140201558532270),(395,1878059875398467634),(396,8892402629997193978057),(397,108208011521562439939194918),(398,1663173),(406,139104395829441),(414,17114710209),(418,1058450378587398298),(420,127558852731075),(421,864783495955685486),(429,131405465510039),(430,17114718439),(433,15385080012813586194474),(434,14362935417),(436,1603410121479520324),(439,8486258948471169884200),(444,927844889882149034),(446,127244054709397895025958953),(447,1486237360290619461),(450,115464222261397151128420383),(452,14832697541),(453,70126184003807081819349161),(455,1035952722691031239),(456,1121528264315076719),(459,65305546098163960627262069445190795268),(464,1896144101419352137),(466,8892199941622730186912),(467,13691822274),(468,1603350194001715241),(474,34438026290899751340627831898983020041784114216964),(475,1040455773166575785),(477,15533275520426828382258),(480,134704604504265),(484,118478899786350502980222982),(486,5030334710891531416292169246457872),(487,614090803816416128958354473145),(488,1085495067035426985),(491,3858201803559673249120738788377145802036920324),(493,15637995717),(494,8154402239017366552752),(495,13020446871),(498,76171182126824895787532398),(499,13578415989046484197455),(503,17780270328602092265278209970992627716),(511,1711436585125814325),(512,932356736383549611),(513,1720480623255085108),(516,106665379938466),(517,9298140867694953291866),(518,113262651211952),(520,1040444776372437170),(522,196819494387719),(523,1040449725248553138),(526,117660227125299),(529,76171477274750967471865924),(531,1116998269093740605),(533,1387139475112755219),(538,210015244394575),(540,1121530463741731016),(541,136905574113481),(543,72846340884911893784314032),(545,16711999689),(546,127007486206115),(554,8707921675710759395486),(555,1513254010252525640),(561,1139540462862434491),(564,1720444884227727407),(567,16712081577),(568,1121528812192407710),(570,17114734827),(571,1697910941091848245),(572,544971292999589929),(573,115460939186890864424312959),(574,4612194975217959215145),(575,14698569890),(576,918840439473512604),(579,229256563843149),(581,16443433153),(585,38094646352575030115476774174121510233378448785412),(606,1720504262822486143),(607,7084405504451002966073),(608,136352864600133),(609,14362288135),(616,70729023181245059728580649),(620,11363505128569255116836),(622,1643068319514161015744497386356776),(623,911225422852347127172663181384),(624,38387453542908282603651134),(627,127008023060642),(635,128108608643287),(636,15385733081490006695989),(637,69519433305875823691571253),(638,9371999958214516793416),(639,17114685633),(640,1044948926493917353),(641,139650460008499),(642,15121510078609214046209153087049875460),(647,9039990093386020774063),(663,1711436583984963637),(669,8892326053407815565487),(674,7379562377242963664960),(675,1103508915050897558),(680,8892375605650315149487),(681,1630372891680661578),(694,1144042963648503860),(695,13826007231),(696,572023680713482296),(702,74960263567918360152178708),(704,864788446912536744),(707,1630363545428901930),(708,1076466426431537312),(710,911225422852347127722418962480),(711,4612172457770786373706),(714,71939794188738999694713002),(726,1720444884227596335),(727,1071983720075436201),(730,9371999949412451016790),(734,2089151),(735,4612172461069388439602),(738,138554573168874),(741,58035376159544913910137000),(742,138554573168797),(744,1878069771674017845),(755,13208440770560141221967),(756,132504641650857),(759,1148550409084141728),(760,132507192090782),(764,132507192058014),(769,140203505017025),(771,563016481458626613),(773,138549740404773),(774,2089198),(775,136904701452472),(776,9372081028507381710934),(777,14631485523),(780,190221686366234),(793,72846488553457668425375913),(800,237501088940082),(807,572019282331656240),(812,9372081028507381710969),(813,69826572509222),(814,136905573867689),(816,9372081028507380973679),(823,7010609527555859275949),(829,2040023),(840,119861129715802),(841,14351864145614343290884),(842,14697832500),(843,14499438098204019703812),(844,138552223989949),(845,14647012050793696116740),(846,14794631044877875544068),(847,15089787958356128956422),(848,544994935116857380),(849,12953567408),(851,3514709),(852,3547457),(853,1085473625417834656),(855,4169446090902021226537),(856,50516668086735677387039559220268965924),(857,3318025),(858,14315015698961427202052),(859,14499483139698522718212),(860,14610163604140780027908),(861,14794640053176776130566),(862,14942204997467551956996),(863,15347970310097510547478),(864,14351918195407746891782),(865,16443433144),(866,14610172612439680614406),(867,233103042428978),(868,231453774987314),(869,6369414459848860486064506487029797),(870,3252501),(871,72846340961477485965680798),(872,486447589735604274),(873,3219739),(876,1927594522087743541),(877,3514711),(880,1085496718383702182),(882,13355938164705535516714),(883,69827377897575),(884,3186983),(886,3252519),(889,3449129),(890,911232071944355007634801967177),(891,3547433),(892,3186987),(893,3219755),(897,2089134),(898,229253677752355),(900,138552828035196),(901,3350833),(903,8458019840017839463390751219564548),(904,3449141),(906,13171227496598783426568),(908,9371999958209550753903),(909,3416379),(911,3547451),(912,106114617516192),(913,139104597409979),(917,1860040527677186101),(918,3383643),(919,846779546229661850),(920,3252551),(922,3187019),(923,3219787),(925,16443433017),(928,1720444884228071486),(931,3416405),(932,3449173),(934,139101912703165),(935,132504104714409),(936,3514715),(938,3416411),(939,229254751731762),(941,38387453497858540018556981),(943,4686036005156035461182),(947,109414226124958),(948,187473309761572),(951,544992184458739750),(953,4612194985665668710460),(954,1724939137335443526),(957,3383659),(958,3416427),(960,3481963),(961,2974043),(964,1080961229026320552),(965,16712081639),(967,14315182367881767813124),(970,3481969),(971,16711999657),(972,227055728476210),(973,1135012665455501376),(974,136905372786881),(975,1612349146651091011),(976,72846488539932025062523048),(977,1135035763588440154),(978,106115490078874),(981,563016481458847800),(986,8892402627248079364297),(988,106115221323912),(994,11363757331797856657449),(1002,17114341553),(1008,9334921800491271078058),(1012,136901748449449),(1016,14362329171),(1017,1080961228892078247),(1019,1139541013624758459),(1021,139104127639708),(1025,208915598319661),(1029,1085496718383702214),(1030,131955757621360),(1032,72846303932862655343345815),(1036,139651399532665),(1038,231452701007907),(1040,16711901353),(1045,195720318378052),(1047,4612172440176251281444),(1049,14094177265705657679924),(1055,109963646017594),(1057,486442641329258546),(1059,8892375605648435757214),(1061,131954818097264),(1063,108207716346633456886612006),(1065,11584848046354197815322),(1067,1761454),(1069,107605761581434954997710884),(1071,3449191),(1075,1080992568865316916),(1077,106114617516182),(1079,32341459169572859542913065),(1081,4058747620859629346866),(1124,9334971341736640970912),(1126,9298240003517442941000),(1161,14430126278),(1163,4464553463685533098037),(1164,8043645209528924586047),(1165,11363739320698083385380),(1166,14462598659850004201478),(1168,1711436585461358645),(1169,139104396091548),(1172,139652339056761),(1175,132507057873052),(1176,16980353196),(1177,132506923622569),(1178,900825486711251008),(1179,1099007517198532786),(1180,3481957),(1181,486442641933279282),(1183,3481959),(1184,15532644931812305838116),(1185,1117005970104868984),(1188,37782326334113491792052244),(1189,16711999703),(1190,37783101322572609528234026),(1193,1630365194897940522),(1194,1769969080590188548),(1196,195720318345252),(1197,195719647010852),(1198,3383655),(1201,1085498367852478669),(1202,572015983461023794),(1203,229254751617060),(1204,16712106177),(1206,1387210943570026501),(1208,195719982514212),(1209,139651399532613),(1210,4464621033075992297528),(1211,544996034964029478),(1212,3383679),(1213,3137913),(1214,4686017992406457630776),(1215,2040052),(1216,3800335559696916586537),(1217,31132348864501445294366740),(1219,2072825),(1220,3416445),(1222,9150665994297548857451),(1223,13825990823),(1224,3481897),(1225,1135037411111706780),(1226,1085498367919382704),(1227,1035933475532488761),(1228,106115422945430),(1229,314474551308705530535108558884),(1231,25301082174),(1232,1603350194404778020),(1233,131957099700276),(1234,1144046262788341919),(1235,927847638929727662),(1236,69827109437496),(1237,69827109044280),(1238,3449209),(1240,1076489519061647518),(1241,3416421),(1242,3416373),(1245,17114652865),(1247,1071984270166999209),(1248,1612358493171146790),(1249,196819494158374),(1250,196819964190790),(1251,1612358493171146822),(1253,572015983460925502),(1255,1855551773201891388),(1256,210015244574799),(1258,208915598811228),(1259,23892639749),(1260,71939794188723605458084010),(1261,102816686661801),(1263,13208364211565834723401),(1264,105565599539261),(1265,13171245515396144726036),(1266,4686036005154961498171),(1267,3615931169354604257321),(1268,127243058490654418304270389),(1269,102265856090152),(1270,1071985919501590726),(1271,855786745484386458),(1275,11363568181163262910514),(1278,25637544063),(1279,71939646596776409353797790),(1282,8892402629447102578844),(1284,14832672962),(1285,869299193633906854),(1286,14430134434),(1288,1144006672784990245),(1289,3984938108422833217577),(1290,57491281263333675548262985215131041796),(1291,1085497266528575663),(1292,1711436584052072501),(1294,195720318304329),(1295,8671010170416655884454),(1296,13135162773048992120900),(1298,23891632205),(1299,1612358492768493606),(1300,1607853793696514108),(1302,13087637669),(1303,1612358492768493638),(1304,1724932538856071221),(1305,127558852591779),(1306,130857387475107),(1307,968389381894717602),(1308,210015244656747),(1310,1612350796187099206),(1311,1062978719843999914),(1313,72846488539933674329964712),(1314,11363464596172608708628),(1315,4169446102448839639090),(1316,563016480049299512),(1317,563016481123303480),(1318,25569517678),(1319,14765654175),(1321,1053937981860438183),(1322,206716306726965),(1324,1121502422839460000),(1325,230905831194684),(1326,16712007873),(1327,1711436585461702748),(1329,1603343596931948585),(1330,1720444884026400827),(1332,572019282465841222),(1333,572019281995907122),(1334,210019539738734),(1335,1603350194404778057),(1337,1657393389933281360),(1338,196828621234246),(1339,3449189),(1343,15705358435),(1344,17114710203),(1348,139103053553853),(1349,12953469087),(1350,13577366650333441122384),(1351,112712828297402),(1354,1040435979876712617),(1355,4612194985665668546608),(1356,196819964190758),(1357,1085498365570457769),(1359,136902688047273),(1361,905331286368460871),(1362,7010609527555859161245),(1363,563012080190791721),(1365,8892402629444485013660),(1366,210015244607591),(1367,16711868609),(1369,1603343596663513133),(1370,869299194305052829),(1373,1711436585461702716),(1375,9335110951675620638893),(1377,103366643826847),(1380,905324691513933972),(1381,132506722099376),(1383,9335137999663073337517),(1384,14765654209),(1387,1040435980078088361),(1389,8892402627248079315142),(1390,8338856165655300038814),(1391,8892402629995650326701),(1394,8892375579808369025160),(1396,544997684500004920),(1397,127557242003592),(1400,105564391546937),(1401,9372081028507381481530),(1403,126458199302230),(1404,76473561119662243826942147),(1405,4685954936512707018802),(1407,6040502324),(1408,1878054926186668085),(1409,23891640325),(1410,206716306628649),(1411,21103076649220553042591711637287256068),(1412,10921224623563372568612),(1413,27918327918),(1416,13577312605486631624745),(1417,732949363068074816991870132232),(1419,132505916743840),(1420,118210252177586),(1421,118210453553330),(1427,206721072300153),(1429,16711614643),(1430,1751945887061426180),(1432,1144052859925217332),(1434,209463542431794),(1437,1603340845535633449),(1440,136901949874342),(1441,1062978718233223331),(1443,128657222557782),(1444,8855491103255029473344),(1445,8855473088856519991360),(1448,136355146301539),(1449,1720444884227678255),(1451,15532464787827211018276),(1455,16980582593),(1457,102266125508775),(1458,170849024859902946555495235588),(1459,1769960285570908164),(1469,9150639029325103300719),(1474,1603340845871177769),(1476,1603343594918682665),(1480,1333096279584350215),(1481,1071983720075411631),(1483,1558295504352813082),(1484,1747441190875791432),(1486,210015244263483),(1487,1053947873505157184),(1488,109964048670784),(1489,1711436585461309493),(1493,1116998264529788969),(1494,572023677492092984),(1495,138551887888505),(1497,89464679908407982143356964),(1498,2039987),(1499,16712106153),(1500,139104597450939),(1501,1751954682080706564),(1503,1062978720179380399),(1504,544994935116832809),(1507,4464598513424896770089),(1510,14021128846211247677481),(1513,117572721930475793989894150),(1515,1630372891680661546),(1516,136905372541112),(1520,792374714829109685930913316909),(1521,208915598630972),(1522,841882645990182238463346311186),(1524,69520245192325589634400406),(1526,106115624304816),(1530,14429987003),(1531,1080969476504428716),(1538,1085498367583994025),(1540,1819479540909793314),(1541,107605761446326966176481300),(1543,138552827412563),(1545,208915598770267),(1546,563012082405703748),(1547,195721459228708),(1550,1720444883556638767),(1551,1040437629546807465),(1552,563009331411722281),(1556,1139544862318485724),(1558,206716306726953),(1559,210015244263455),(1562,8781713157805590405283),(1564,1720507014756221055),(1567,1116984524862701608),(1568,104465551376543),(1573,131405465313438),(1576,1044945627757691016),(1580,1121502422839558304),(1584,9039976582034362949807),(1586,195720318345284),(1592,13422764084),(1593,495455339551580233),(1595,14362288180),(1597,572025879401078843),(1599,228706942304318),(1600,4685968444562810060850),(1601,495455339551465542),(1602,16712081609),(1604,869299193633956009),(1607,1053968765165625396),(1608,1080992561818869812),(1611,128657222738026),(1613,9335124487216131555484),(1615,9408767323580660957334),(1616,1148554258851151992),(1617,118210252128425),(1623,4686017990754640027704),(1626,139101912670395),(1627,112163139592379),(1629,1144019866925080633),(1630,8486367067297953923135),(1631,1693471115756355649),(1632,1053959968133062742),(1633,8855473100951147896918),(1634,69826169856038),(1638,1040432680939102358),(1639,106114214707348),(1643,1076489519061254295),(1648,574474002033296809599849275558),(1649,1139540462862434497),(1652,8781690634858913095846),(1654,968383334043762854),(1660,118210453553318),(1665,109959283662900),(1670,9150666053124642177132),(1675,132505916743873),(1679,1612349146919657510),(1682,13872915419314231648342),(1683,9372063014105919062136),(1684,106663500800151),(1689,138554573144173),(1690,113262516986019),(1695,128656283213930),(1696,138552827412601),(1697,9372081032906099441784),(1704,8855401027966698774649),(1705,9372081028504428544124),(1716,104465551401126),(1718,8855491099959246184554),(1720,9298240003516906070080),(1725,117660630065216),(1726,13577366650333441122352),(1730,14094393462681389490235),(1732,117660227412026),(1738,126458199482470),(1747,15385080012813586153514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c2d38b5f1071 0xbc40781ad00ea 0x1be03788310066 0xb441384730939) (w 0xd44e187770db6 0x20d429e80330062 0xa9c4094031894e 0xcc01a876e8113)) (q (w 0x41e1de80b2806b 0x2262b780891035 0x12fc67c822d0d45 0x208c060800f0112) (w 0x208c27884f50062 0x9ea018c0350062 0xc441a4035856a 0x20c2044c65f0063))) (q (q (w 0x20e43318a6f0ace 0x2a7c40f80890ca2 0x1dc44d98031056e 0x297440d4089882a) (w 0x224407806f035a 0x1de44d986f71026 0xcc01784150ee2 0x20a2017c5150062)) (q (w 0x208a018c02f1296 0x207a018c031094a 0xbc41480310886 0x158c1e280ba8063) (w 0x26445c888128067 0xc441a86570f5e 0x1bc154881280df 0x130a037c031106a)))) (q (q (q (w 0x20a4255881f0066 0x203c0188835005e 0x28cc098402f80de 0x158c15783b702a2) (w 0x14ec42b4031878a 0x52c2f7406f88ce 0x1cb451c83d68113 0x163c33387b712f2)) (q (w 0xbc266846d0b4e 0x8ac3c440bb808e 0x4460d386888213 0x1be0a5806f162d) (w 0xf82098ca1f1361 0x285c13341518ad2 0x305c47f41558c6a 0xbc0238a1482df))) (q (q (w 0x69e02386b482f7 0x1ae20d5c0470d6d 0x11c02a41ad808e 0x76e02386bc80ab) (w 0x1ca0efc0470d39 0x1aea039c02f008e 0x1a7a0f9c02f008e 0x1b020ffc02f008e)) (q (w 0x1b12100c047005e 0x2472103c02f008e 0x1a4a115c02f008e 0xbc34d422f805e) (w 0x9ee01786968473 0x2c1a003c02f000d 0x2552140c047005e 0xbc5964287805e))))) (q (q (q (q (w 0xade0178b66855b 0x2be0178047015d 0xbde023802f05ed 0xbfe017804717a5) (w 0x141218fc02f1775 0x7ea192c02f008e 0xa20fdc02f008e 0x922014c047005e)) (q (w 0x5b2124c02f008e 0x11c5b2416d808e 0xbc135433b805e 0xbc17e426b808e) (w 0x11c38742fd808e 0xbc0064355805e 0x11c3c7400d808e 0xbc02380f08707))) (q (q (w 0x536023814c81e3 0xe6e023802f0925 0xe5e023802f072d 0xe8e023802f07dd) (w 0xede01780470791 0xbe023802f03f1 0x69a023c0470799 0x8bc0d341f98402)) (q (w 0x224c23988948773 0xf366d387908793 0x82606082091941 0x23ea1ebc98d11fd) (w 0x199a1ecc90d12ee 0x3241eb43e1817e 0x187410e8a2687af 0xfbe2eb8795127e)))) (q (q (q (w 0x16b411183cd1af9 0x175c1f787cb0e82 0xf5426e43cd8a3a 0x186c0fa8351034a) (w 0x289c33486e50c3a 0x217c4c4877d0f2a 0x1f1c3e5840f086e 0x272c4be84e10f92)) (q (w 0x14742eb86870ebe 0x7d43724351879a 0x26243be824d0cd2 0x193c19587c7034a) (w 0x1c2c34289a9198a 0x175c39f87450402 0x115a0d2c351079a 0x199c09b861b081e))) (q (q (w 0x1f2c4c4877d0f2a 0x175c0d28a390f8e 0x14fc21b8136834b 0x1f243e3885f0efa) (w 0x4de28e85d70d0a 0x1f2c42f87950de9 0x175c0d28a390f92 0x22820d2c1370a3a)) (q (w 0x8045cc41f58806 0xc261a38308849b 0xd4629085ff0b31 0xe8a1e6c13b0ecd) (w 0x19fa0eac1d503a6 0x1bb40c243a38b82 0x11bc4754207840e 0xb7400d88ef0dce)))))) (q (q (q (q (q (w 0xf543cb88e687ab 0xf543288bb687ab 0xfbe2ee822a87ab 0xfca1fdc65500cd) (w 0x1be439a81d9000a 0xc1c1218431034e 0x2aec6be8a73081e 0x1e444a9855314be)) (q (w 0x24e44d9877b0f7e 0x174c53180450ec6 0x6c1ea887f0fde 0x161fd88ef0586) (w 0x289c0bf82b30109 0x257400d879d11ce 0x1447583a90ec6 0xfec47783d510fe))) (q (q (w 0x141ff88ba800b 0x21fc1d489390f7e 0x1e8c47488ef07aa 0x3162002c89507f6) (w 0x4a43d240458296 0x4a615989990662 0x21fc4758aa71176 0x22541fd88ef07aa)) (q (w 0x15642f686308487 0x17c44ca800e87e7 0xfcc0ce82a10266 0xb840f181e90b96) (w 0x100e13c82d505be 0x5540ac864312fd 0xcfc2f8800f08be 0x30842cd84030682)))) (q (q (q (w 0xfec47781291176 0xf5443f8895000a 0x17c00742438486 0x17c431a845f08ca) (w 0x16e419a833306c2 0x51452c405f996e 0x16e423286350be2 0x100e314866286c3)) (q (w 0x974207c19d0109 0x100c4b18aab0ab2 0xf5402f836106ce 0x90c1868cb7000a) (w 0xcc43f986a280bf 0x169c41782a3010a 0x23bc185805f11d6 0x21fc44a817107f6))) (q (q (w 0x17e12182e907aa 0x84c190810f04f9 0x2d02109c279041a 0x43c1a2827d033a) (w 0x166c121821307e6 0x225455388eb1842 0x22ec00283d510fe 0xc861fd88ef00be)) (q (w 0x6400a85f317d1 0x1940f189ef00f2 0x1410983f30642 0x166c13c82430d32) (w 0x21fc55388eb1842 0xfec477889507aa 0x55200cc05f1176 0x17c4007845f15be))))) (q (q (q (q (w 0x166c00c8341067e 0x22ec55388eb1842 0x1444a824300be 0xf5443f83fb11de) (w 0x6c1ea8096800b 0x184a00cc617000a 0x256c3b18799155e 0x14541598bd91196)) (q (w 0xf5443f817111d6 0x1404e801904de 0x17c3ce88e680bf 0x6644a801911d6) (w 0x5c413782a51335 0x6445d8919112a 0x21fc32a806711de 0x1404e801b07aa))) (q (q (w 0x2b2200cc2dd000b 0x82c0e6405f856a 0xf7c14e40678396 0x2ba44844079856a) (w 0x64c67041cd9206 0xee2105c2af01ce 0x52109c0ab015a 0x1bec115410f821e)) (q (w 0xc8606483e48487 0xd8648983ab14d1 0x15622b80550e89 0x10e218fc31f0a6d) (w 0x11bc25288e30d86 0x1d9a1b3c2b911aa 0x2c64489829d025e 0x23438481130182)))) (q (q (q (w 0x44e5da82b906ce 0x4be61782290455 0x8a62e789ed0721 0x27fc34c80eb05c1) (w 0x8a416383bf0096 0x9e425e855f0a42 0x173c33083910646 0x2e7434286891166)) (q (w 0x231416e890f0226 0x9e40bf81688097 0xa942908bb30572 0x22241908d530c16) (w 0x157c46282dd120e 0x1bcc3cb8113113e 0x3142075c04b0f92 0xb040e58067145a))) (q (q (w 0xd52114c56b0086 0x227c190c9710922 0xeac11488890c16 0x23e432d89c702fe) (w 0x1f1c53b885f01d6 0x2004462804b0f92 0xb7448789070226 0xc8c3ad809c8097)) (q (w 0x198428a8299010a 0x303c3078b2b11f2 0xafc16e889f121e 0x3ae0bf81130096) (w 0x8a6089855f14b9 0x243c114865b11f1 0x3ac02582dd120e 0x26c41080f68097))))))) (q (q (q (q (q (q (w 0x12e02582dd121e 0x84c1aa8aaf1189 0x25c45598b890732 0x198458589b30e0a) (w 0x11b4487880111f2 0x222402584e9000a 0xb7444f860b120e 0x160258113014e)) (q (w 0x12c00282610cb9 0x321408940058226 0x8e437e4005800a 0x164c380048097) (w 0xfc41f681d30771 0x1f2423686c8814f 0xf82075c26f14ca 0x382064c0c9149a))) (q (q (w 0xc02070c09501f2 0x294a089cd7109f6 0xc3400a82e70466 0x4a414d82990616) (w 0x8a632382b30662 0x541a2827d0339 0x4a414d8299061a 0x28a094c2b30662)) (q (w 0x173c630841100fe 0x1a2434280c90646 0x6426682dd0036 0x9e42af8c850136) (w 0x25e421d86430572 0x133418089d50f6e 0x1fe642809b0032 0x164417085cd1325)))) (q (q (q (w 0x173c29083eb01ae 0x32425984b50646 0x25e439686890d0a 0x11b433289d50f6e) (w 0x6c04d8019099a 0x44c59840a385ba 0x6c3328c8500fe 0xf40e7407f85ba)) (q (w 0xfac4fe80490b22 0x32425e84b30fd2 0xb0432e80430c86 0x27543db89790e5a) (w 0x6c03f856b0602 0x26c00c84cd08da 0x2cc201ec2dd190a 0x12616e80030876))) (q (q (w 0x2974114855f0251 0xf412a896904f2 0x23c00d403d8136 0x954024807f813a) (w 0x12633282dd007a 0x1fc3e387971b09 0x12400d809d00f6 0x31ea03dc2dd007a)) (q (w 0x1ec44d888f0b4e 0xf404e801b0092 0x2bda01ecc8505ba 0xe7425289e90d86) (w 0x304c3de8797119a 0xc0423684cd0b4e 0x208423782c10032 0xf433282dd0036))))) (q (q (q (q (w 0x62024c97f0006 0xb41b788cd08fa 0xf433282dd0036 0xc04024897f0006) (w 0x66418680168007 0x21419880450f72 0x199415c80f70146 0x25fc32382dd0036)) (q (w 0xc0401e8049011a 0x93c1ef40038006 0x112c1c4811b0726 0x1ee422f8511088e) (w 0x5e0a582bf01a6 0x34c00b813908e1 0x34a00bc14b057e 0x1ef2022c143017a))) (q (q (w 0x2fc1f081030742 0x1fe022850680f7 0x26e2c985810c69 0x51c06a811b0a21) (w 0x20422f809b125e 0x11403d807f0be2 0xb400c84cd0572 0xc33d801705ba)) (q (w 0x190c3228049011a 0xc3c5803d12fe 0x5e03187a08007 0x192425184f1071d) (w 0xf613282d6805b 0x12ca024cacf1261 0x225203dc3ed0996 0x1fe3d485d105ee)))) (q (q (q (w 0x28cc1a48a0d146d 0x6c2051c3c50ab6 0xd7a00fc01f0046 0x6aa011c357024a) (w 0x11b418b40bd89aa 0xe00180048193 0x26cc1aa8ab30425 0x2a8a002c39f0732)) (q (w 0x271c3118395007e 0x217c3ca85370362 0x1f243e58a770de6 0x81a069c5150bae) (w 0x35628a89c3044e 0x312a07bc1e9001d 0x165c2c989a50892 0x44e13f81628207))) (q (q (w 0x23b432b82a71129 0xaf4478411b8032 0x22a43d38979173a 0x6425388ec824b) (w 0x49609286568253 0x4e600c8a5511d9 0x6447682a70249 0x5da092c8eb0586)) (q (w 0x77c0f984530baa 0x86c17780e30dae 0x214c0a78123012a 0x246c38d87ef059a) (w 0x3fc092835717c2 0x9bc3d489b5051e 0x4e43d886a906b2 0xbac00c88ed054e)))))) (q (q (q (q (q (w 0x38e09488d8812b 0x25448c88f109e6 0x7da04ac34d0586 0x3fe0f78a8106ba) (w 0xb7c17383130029 0x3044358856802b 0xa9c45d80e30247 0x6447682a910fe)) (q (w 0x195c47640e3912a 0x28d400441258032 0x4a60a4892e8013 0x287209cc4a911b1) (w 0x195c3d489b3017e 0x145c00c88ed01c6 0x644d588ec829f 0x5de19e88f082c7))) (q (q (w 0x24c20e7c32302c6 0x19fc29085930406 0x175c06c88ef11ce 0x1894311859b0b4e) (w 0x23ac32b87af0f2a 0x77e120801911da 0x14420f9c333134d 0x120210dc9230292)) (q (w 0x139449884e3062a 0x73e07181ce844f 0x96400784f50271 0x23c445488cb011e) (w 0x1f54187845908c2 0x52c35183731192 0x6447688950562 0x1b209cc617039e)))) (q (q (q (w 0x1d3446483710292 0x496071812480db 0x1ea427c8a811151 0x4e44778895024a) (w 0x23c409c840a8453 0x77c1ba424f8452 0x38c2288617039e 0x262433482e911e2)) (q (w 0x4e447782290f52 0x101c07982e283bf 0x19410281e3087a 0x1164212845481e7) (w 0x77c0a4814501e6 0x14842d3866905d2 0x22a43d48989039e 0x4e447787ef00fe))) (q (q (w 0x93c473822911e2 0x23a406c8a8c81e7 0x185c3d7879501e6 0x8a447888ef08a2) (w 0x28e2079c1250272 0x49409cc7a712f2 0x2fb20efc8e902ee 0x9e400e82df0212)) (q (w 0x175c47382e90c2e 0x8164c486690d0a 0x3c1fb84010115 0x1a60f481e300d2) (w 0x25e445485a70409 0x4943d487a700fe 0x77a03fc1cf0fde 0x1fc478408b89fe))))) (q (q (q (q (w 0x215c348407f8116 0x23bc02d81cf18c2 0x22e00c88ed00fe 0x18c64d8b631415) (w 0x25c157806d00c2 0x191c19e88f10116 0x185c0e7805b0c86 0x1a82030c07f11de)) (q (w 0x26a2045c1350052 0x23b40bb809781b2 0x18603086170032 0xaa443f822715a1) (w 0x3cc44a801911da 0x186030807f11de 0x70c671862d07b9 0xdac288407f88ca))) (q (q (w 0x138c23285c10c6a 0x36603088eb0e9a 0x23ac024821b0cfd 0xdd2079c0d900c2) (w 0x3cc03f850d0c56 0x73c03088eb01b2 0xdac17c8a4880ff 0x38c00c88ed0c6a)) (q (w 0x184475807f11de 0x4444a40d985d2 0x4603f88ef01c6 0x73c008874f10fd) (w 0x3642cd806111d6 0x1ea4092401185d2 0x119465b88a90002 0x18447588950022)))) (q (q (q (w 0x23b2008c07f11de 0x36644a8019160a 0x9741d281290c69 0x2814325829881e7) (w 0xdb4032819d07ee 0x3c31a82510632 0x73c0a48145125e 0x1844758a9b08ce)) (q (w 0x149c69482a08253 0x9e43d280690b22 0x4d60bf82d513b2 0x2cec333863d02f1) (w 0x6a409a859b0a6a 0x3cc09483750482 0xea445488e905aa 0x26244da80011322))) (q (q (w 0x3643d487af1366 0x119c54d887f02e2 0x23bc07181cf112a 0x4403088eb00fe) (w 0x9945c2887e81b3 0x166c497814906ea 0x4943d480111366 0x18447580d91196)) (q (w 0x155a079c895039e 0x1a4170812d071a 0x6a4290817f0b22 0x99443f857302e2) (w 0x6431786350482 0x1e92034c9d905aa 0x1194007806501ca 0x1a40f481e308be)))))))) (q (q (q (q (q (q (q (w 0x4407180f313b2 0x445487af1322 0x23ac06c81250f52 0x1fc47781cf00c2) (w 0x53c4744011912a 0x23bc06c88cb0022 0x113c007401180fe 0x23b2030c23d0276)) (q (w 0x38c2e780191352 0x1c0a03fc01100d3 0x4403f88f10bf6 0xac413c841080ff) (w 0x56c058837e81b3 0x2ba42c1861d07ce 0x1e543be8a630b3a 0x26cc55987af127e))) (q (q (w 0xbc2058c6570f52 0x4438182310d1e 0x239c474851d0162 0xd3438186090c0a) (w 0x173c00c88ed112a 0x1fe03f88eb0022 0x1fc47880e31351 0x6447680110b9e)) (q (w 0x1fe04a88948023 0x22ec03f80ff1151 0xed432b40b18022 0x23bc071859f0952) (w 0x23ac47388e90162 0x23642fd86090c0a 0x1a447884f30e06 0x22ec00c88ed0fde)))) (q (q (q (w 0x46a034c5cf0022 0x4445d88f1133e 0x22a2058c3230e06 0x22ec19f807f80fe) (w 0xd2a058c0b10022 0x66c0c788e70bae 0x25a079c01911da 0xa84151801503d2)) (q (w 0x2c413c80f30532 0x23b427988f110ae 0x1fc47580110032 0x11ea00ac0111176) (w 0x25e447385470336 0x195c4d487a70bc2 0x2ee43218c6111d2 0x1a415380951152))) (q (q (w 0x13cc47888570162 0x4445d801911da 0x23a200ac895002a 0x128c66286990b2a) (w 0x6544738379141a 0xa840bf819b0466 0x246413c84f100d2 0x166c058885702c6)) (q (w 0x1ea44c4889507fe 0x38c00888bb0cae 0x5400c88ed11de 0xb9a034c4f311e2) (w 0x1fe13c8379021e 0x1a403f81e9017d 0x24644c4889507fe 0x2c432b81630f52))))) (q (q (q (q (w 0x4445d84f110ae 0x6447684f311e2 0x1a4400a88ef01c6 0x33a2008c01911da) (w 0x2c05980c519ae 0x64c50f856f183e 0x9cc11c400b8a42 0x662948c34802b)) (q (w 0x165c2c9844906f1 0x6e00d890c80d3 0x24da04ac09d1161 0x14a4089409784f2) (w 0x2c612181d8813b 0xb42062c19510ad 0x7542c140e381ba 0x13b400840f38b0a))) (q (q (w 0x44e0e08898821f 0x1e3208dcd71118d 0xc211412583fe 0x327c11b807e8253) (w 0xd0c13c84ed1502 0x1f6381807d0102 0x217c4d686570635 0x24c470407f8006)) (q (w 0x12c416740938006 0x52606d81a6826b 0x15ca0a7c5690715 0xc2ba41638006) (w 0x5e600188f682ef 0x23820cac0031139 0xc469419d8006 0x706001890a8353)))) (q (q (q (w 0x24120e1c0030ca5 0xc47f41cf8006 0x77e00188c283ab 0x221a0ffc0030ff9) (w 0xc5d542058006 0x89e00183ce8437 0x349a114c003187d 0xc6a142318006)) (q (w 0x8de00184268467 0x250a11cc0030775 0xc0f342438006 0x93e0018d0c83cf) (w 0x15f2128c0030981 0xc5a842558006 0x5be001816e84b3 0x822023c003008d))) (q (q (w 0xc1ec42098006 0xe0018b7a84c3 0x47a01cc0390541 0x148c01c427d8182) (w 0xe632585250336 0x9fe06082b50539 0x227c0e082a71189 0x26fc32580b88567)) (q (w 0x32440d242b98aba 0x28bc1d580371136 0x12a442f88910086 0xde44c86850f92) (w 0x81c165849b0255 0xd3c1a981d70d92 0x1ef43e08433043a 0x14fc68f8a97129a)))))) (q (q (q (q (q (w 0x226c16c8c910ee6 0x224407e88990a3a 0x223444c819f13be 0x4ae01b88a100fa) (w 0x1dc44c480830301 0x1f444689e10256 0x2bc41e480371142 0x224c44782b3132e)) (q (w 0x219c07e8d02806f 0x224c57880370ada 0x4d457d40378d2a 0x1f1c13689e50e36) (w 0x9fc191888d13c2 0x63c08f89db0d0a 0x13cc42b8cbb0ada 0x1a5400880370182))) (q (q (w 0x265c57882a31132 0x166201bc88f0566 0x8f432580b3071a 0x63c08f827f046a) (w 0xd4506891310ae 0x2fdc54a40838182 0x64c07381b300ce 0x2cc0308ce880cf)) (q (w 0x64c666829f0c96 0x19c572881080c3 0x47e0738563199a 0x4ae651898f04fd) (w 0x19e021856300cd 0x47a030c0c100c1 0xae208fc1930086 0x18411f41358bf2)))) (q (q (q (w 0x47a0c0c2a315e2 0x22da08fc043008a 0x2bc4151811f0302 0xd1c13e8d7a8303) (w 0x6ce0038c08834b 0x12644b2827304e2 0x283448941d78766 0x75c662421d806a)) (q (w 0x1f8c0cf81a51976 0x22fc10c8181132e 0x2bc4447821d1172 0x8665568cba83af) (w 0x28f449f87cb034a 0x265c45f8af103ae 0x86445f41a58302 0x291a0ebc181132e))) (q (q (w 0xd1c14c847304da 0xa8c0eb84ed0022 0x24fc3e58af1031e 0x6044cb88bf147a) (w 0x22e4083827e83af 0x63c0d283ab03ae 0x20c6bd410795e2 0x41e57888c1020e)) (q (w 0x6a08ec11d0409 0x34fc0ea41a59976 0x86641f809483af 0x5e211acd410381) (w 0x35ec0ef423d932e 0x18615a8060853f 0xf420f2c52103c9 0x148450f42b38ad2))))) (q (q (q (q (w 0xb062fb87b4857f 0xc6202bc057022d 0x9e41bc41178bee 0x4c629081308597) (w 0x82a167c52319d1 0x3ec07f420b8ac6 0x3662b780d881ff 0x67216cc3371911)) (q (w 0x9419d42dd9a4a 0x28613c80a085c7 0x84a03cc0b300f1 0x11b403d40218042) (w 0x84e15382fa80f7 0xbf201dc5d30075 0x2c0c1cb42e7804a 0x7e00f816c85df))) (q (q (w 0x42026c04d0299 0xff4008414d88fe 0xbc6202801082db 0x4217bc4db0021) (w 0x13ac00842f989d2 0xbf6277801085f7 0x42180c3f90021 0x3a400840ed81da)) (q (w 0x3be077801081d3 0x141a008c4c70021 0x13c026430b895e 0x160128004809b) (w 0x116c0488cb50595 0x9602183e308c2 0x22e2027c497053d 0x41e083804f10ae)))) (q (q (q (w 0x24d211fc857047d 0x272c463430d820e 0x20c1918309117e 0x20418688b904fa) (w 0x60445e8af1047e 0x22e211fc107116e 0x8fc1d583b1043a 0x22f45788107116e)) (q (w 0x151445c41078302 0x8fe1d5821d0bd2 0xc8c2f087750d19 0x13cc25f851d118e) (w 0x20c0608857117e 0x41c11f804f1172 0x13e0c08af1117a 0x41e30e84130c45))) (q (q (w 0x6062368b3517c5 0x17411fc7210e05 0x31da02ec2bd0296 0x73a13ec19509e6) (w 0x54a184c1d50b3a 0x2e7c46041538b7a 0x186413a8324861b 0x12ca18ac7550eae)) (q (w 0xc563aa831507e2 0x38e2bd80e305fd 0x12dc06e80db03f1 0x7e62f185e50af2) (w 0xa8c10d82b90409 0x15fc25d42ff832a 0x36c140431785a6 0x19e206dc2d3059a))))))) (q (q (q (q (q (q (w 0x1f404a42818c8e 0x2c611180b085a7 0x1f24166857b0d19 0x12940d442238e3a) (w 0xcdc12e86a28633 0x162218dc85704bb 0x142c284804904c6 0xc5a024c67f1262)) (q (w 0xbec06d82230592 0x2a2c00740db885e 0x191c38f825d01b6 0x19e432086c90ea2) (w 0x254271826f0db2 0x124174830f0e9a 0x65418d819d08d6 0xaf42d185a50036))) (q (q (w 0x7fc2cd81e704b2 0x58404a404983aa 0x15e46408323064e 0x1d6425a84b301ae) (w 0x55c00640db8d92 0xdec14d80210546 0x16409987490e22 0x9c430c800f0eb2)) (q (w 0x35c0f081dd04e6 0xc444f782df032a 0x1240ef81ff0486 0x9b40ea85a50b46) (w 0xb8c3668be4801b 0x16623582ed035a 0x16416880e30291 0x1d643ae87490e3e)))) (q (q (q (w 0x1f1c346857b03f2 0xc54137827704ea 0x36c0068095064e 0x24c42d185a50036) (w 0x79c12c82bd05ee 0x1240ef81d503fe 0x1660ce846b0992 0x254193831518fd)) (q (w 0x147406d85a3001a 0x18d42e785f902f2 0x79c49881f104ae 0x215c27a846d0036) (w 0x166c02c82f909e6 0x1240ef81d503fe 0xb92006c5090992 0xc5430c809501ae))) (q (q (w 0x16623681ff0eaa 0x1f1c3aa807b0629 0x1ee23683270d1a 0xe5412881510409) (w 0x84226849506aa 0x12cc10183f10c6a 0x1f1c3a4875500b2 0x11b40f881ff0f92)) (q (w 0x1e0c30c40598a3a 0x2c406b83f10b0e 0xca419582e1008e 0x9c402c868d0646) (w 0x32d40ca85a304e6 0x36c136807b012a 0x117c21781ff0b36 0xc28e846d03e2))))) (q (q (q (q (w 0x132402481df02f2 0x75415e801b001a 0x79c17b84e31262 0x2c6040885680b3) (w 0x2c406bc4a50339 0x3402c81170352 0x1574133400d8b36 0x17dc31a862f041a)) (q (w 0x33b202cc08108be 0xe41678b930166 0x285c0cd81a901ae 0x290c133855b0c52) (w 0x3a01cc59b0092 0x16401c825b149e 0x166c024800d0cfe 0x152409d8c408073))) (q (q (w 0xe431a86390bf2 0xe62cd800d0502 0x2c615081930199 0x812066c297019d) (w 0xa8c0ca81a910de 0x2c4066829d056a 0x2c60ca826f08ce 0xad454a835b0571)) (q (w 0x81410d886e819b 0x65413780b1019a 0x32d408a8119012a 0x119c23281a900ca) (w 0x1640ea82e90072 0x3414080490cfe 0x279c0ef40398b36 0x157415a81c88163)))) (q (q (q (w 0x96405882050452 0x8441068095032a 0x14f402480390622 0xe6006859b0cfe) (w 0x11b423582f90339 0x2e4a01cc039019b 0x79a067c00f0bf2 0x31c28840398072)) (q (w 0x119c14082a10532 0x119c50b822d018f 0x18d411d80c681b7 0x31e2338a1701b6) (w 0x32d404a89810329 0x77c1028163002e 0x21cc0ce40db82f2 0x147404a826f04fe))) (q (q (w 0x90c6b440e3832a 0x31c0d4828101c6 0x94406d818f0b36 0x5e402481d5018e) (w 0xc2cd800d0cfe 0xe40f382bd0036 0x6ec0de8044822b 0x18d42328cb501c6)) (q (w 0xc0ea8281042e 0x45430a800f0036 0x36c0bc81a9057a 0x79c006867f04a2) (w 0x1162cd80490072 0x4640da81b70195 0x32d403280e30282 0x6e414c40cb841a)))))) (q (q (q (q (q (w 0x2a3c3178341038a 0x36c02280cb08ca 0x5e402481a904a2 0x3414081d50cfe) (w 0x3c00d80030b36 0x79c15e81150c2a 0x15a413340458072 0x119c31a862f041a)) (q (w 0xaf430a80450197 0x79c006867f022a 0xe601c859b0092 0x113c27880cb0125) (w 0x79c33f80390102 0x3600680490b36 0x128c15080c51419 0x3600683088073))) (q (q (w 0x1442022c2a90239 0x85416b40499262 0x109402440c584be 0x52c2e280c50b92) (w 0x1960b680648093 0xb5c33f825f1261 0x1960328590818b 0xfba06dcc1305f1)) (q (w 0x11843a640e38bbe 0x3160628a8915a2 0x45617885270b21 0x3a408a8aab01dd) (w 0x45626685be81df 0x4660a582b1024d 0x1444315845f0819 0x1d340a581190cfe)))) (q (q (q (w 0x9bc0ca4119865a 0x244a093c095023b 0x1914099cc830756 0x3409387230126) (w 0x178449885c30aee 0x340d486d10352 0x65209dc2f70aee 0x343cc876300ea)) (q (w 0x147417b846d0aee 0x170c2338197040a 0x12a0a0c13b1262 0x160c37281d90702) (w 0x25743bd8183145e 0x9c413980750ec6 0x340ff82c3032a 0x49c2f0851d0aee))) (q (q (w 0x119c0cb82050282 0x24c42e181f10276 0x18e410182ca8097 0x49e2ad8467022e) (w 0x4ee2788243082d 0x5e40938319033a 0x1c8c32384e3196a 0x49e02589310b86)) (q (w 0x173c0ef81ff00f5 0x132431c862f04c6 0x24c42e181f105ee 0x15dc12c8127012a) (w 0x284c0ca41418a12 0xc640ce82f303be 0x15742ad8205011a 0x49c04a82590282))))) (q (q (q (q (w 0x15dc006804b02f2 0x1f1c0e983628097 0x1ee193868d00f6 0x161407984cf02f5) (w 0x32043c08759065e 0x340ff86c70d92 0x1612079c46d0aee 0x340ff8583014e)) (q (w 0x1c37740a78aee 0x2e745a48684824f 0x52622283508283 0x40a0abc84f1211) (w 0xa9c027410382ba 0x19e15a806682bb 0x4407780ed0be1 0xeac06a401182da))) (q (q (w 0x3b61d58a7481ab 0x22aa00ac2710029 0x3be3d38979173a 0x195a0b0c9730399) (w 0x26a20b6c15d0272 0x174c255889102ba 0x6940b041839096 0x20aa0b0cd3f0306)) (q (w 0x7540068251048e 0x5860b0801b039e 0x17aa064c0c905f1 0x30401c4125824a) (w 0x1963fd80648307 0xe0c22b82490c49 0x30b4041887a831f 0xd944cf84ab032f)))) (q (q (q (w 0x154311419b82c2 0x17fc17e800e80ab 0x17fc20b41ad8c02 0x92c0b88b08836b) (w 0x21ec57882a11122 0x9e404180c11322 0xc8c25581970f5e 0x212c0b0821906ca)) (q (w 0x20645d0819b064e 0x1664178812c832f 0xc4c07481e90e5e 0xbec0e38065001e) (w 0x19629081ad05fa 0x153c1138ad702ed 0x162c0f4800f078e 0xb8416f80e500ee))) (q (q (w 0x9e43fd87f705aa 0x65c04940778a42 0xf2c00482be825b 0x2619f82430bfe) (w 0x2403b8bbf10ad 0x58409681970013 0x5de041820480ef 0x58403b80830461)) (q (w 0x125203bc12d032e 0x9cc145817101e2 0x1e54354895b1532 0x29dc3a4885f0d92) (w 0x1a1c3e487cb0f9a 0xbe428a85d708da 0x7fc03b8179032a 0x73c00d81a903be))))))))) (q (q (q (q (q (q (q (q (w 0x1de096819704a2 0xeb41388273008d 0x1454052893b075e 0xa840818a0c814b) (w 0x166c0608361005a 0x240bc85d7014a 0x25413c82f9032a 0xc8c19583270652)) (q (w 0x584128812d00ee 0x73c00d81a903be 0x1cfc0c74009832e 0x237c0b68892805b) (w 0x24a403bc4a711ba 0x3c60338204814b 0x75400d81cf0076 0x40e16180a503be))) (q (q (w 0x1d5c41583990029 0xf5c342412d9366 0x28943a184de82c3 0x1f2c53b812d0f2a) (w 0x11ac0b087c90f8e 0x6740bc8195026e 0x75400d81cf07ae 0x40c53f80a503fe)) (q (w 0x129c00640a587a6 0x237a081c009014a 0x2405281031982 0x115c3988742814b) (w 0x8414841038342 0x2e241cc863d0a36 0xda41098bc102e2 0x28e445f88991106)))) (q (q (q (w 0x1e9c4d989b512f2 0x4b65938af10f52 0x77c0ea803b0409 0xb9a01dc24f025a) (w 0x10ac29b82e3015a 0x169428b8171041e 0x26d44d988fd110a 0x155427b8556825b)) (q (w 0x146c28c8020826f 0xf8c1ca85371816 0x4dc2e78b1108a2 0x2ecc0d8817f007e) (w 0x16ac2d4824b02e2 0x2644096859d1106 0x1ebc4d989b50f2a 0x268c5938af10f52))) (q (q (w 0xcc01d800d061a 0x9fa01fc2c3078a 0x5744bb817f04f2 0x68c0e7889b11ea) (w 0x93209bc2c30076 0x25d45748435073e 0x87424f836082c3 0x1f244d68657047a)) (q (w 0xec0b6c1a31872 0x65e51c81d4831f 0x9cc0c28399024d 0x324107815b0a66) (w 0x1f1c3e58a7700fe 0x7fc0cf81970f92 0x215a03fc1d502f2 0x65403f82a313b6))))) (q (q (q (q (w 0xb0c01d8137031e 0x24052803f14fe 0x274419582068077 0x1a1c1078c1d033e) (w 0x68c47a812d02ae 0x25e43d7893f0f52 0x1fe00686570f4e 0x28342788d350071)) (q (w 0xeac13c89130182 0x1fc2ce88f3138e 0x57432b87af127e 0xec006830d1346) (w 0xe600480a5007e 0x186c29f83e70205 0x1e5449f871911f6 0x222c3d7839f0066))) (q (q (w 0x6945e08657039a 0x24242ce85171142 0x125c01c801b1206 0xe600483d3014a) (w 0x6ca01dc2a3023d 0x28c201fc27504ee 0x65404a8a6508d6 0x77c1eb8259033a)) (q (w 0x1de01c802700ee 0x221203fc141115d 0x26b461686570076 0x1fe0d1807f0f92) (w 0x1fc052c15d195d 0x215a03fc89b115e 0xf146b680c98322 0x40e2e781a30ba6)))) (q (q (q (w 0x1d040ae832b02c1 0x49e2ce84691066 0x26b4593803302d9 0x40c1e981270f92) (w 0x294456412780fe 0x1fc08181271132 0x2d2402789a880ff 0xf14064407f80fe)) (q (w 0xbac04581cc814b 0x145c28188a1034a 0x240c48488b50b3a 0xbe203fc07f118e) (w 0x96404a819501d6 0x1fc0ef801b07ae 0xe6004803900ee 0x9ea03bc2fb001d))) (q (q (w 0x5c4215828704d2 0x26d438285af10fa 0x57432b87a91366 0x38c25387eb1126) (w 0x1484032846d185e 0x1962eb8d950b9e 0x19203fc4a7197d 0x2403f87a712f2)) (q (w 0x1a12032c80d0072 0x19403f87a712f2 0x9a40234065853e 0x26d4382842b050e) (w 0x2c4a023c1ff1366 0xa9402386f10082 0x654102824b02e2 0x80437786ad0b5e)))))) (q (q (q (q (q (w 0xf4c617812f00e6 0x148423581cf03be 0x38424a407382f2 0xb41cf84cb172e) (w 0x177407182010da6 0x5c4078407f8bbe 0x11ac0718047808e 0x175c0bc85df0bba)) (q (w 0x6543e3819d039e 0x7c37481868117 0x5c45c481011766 0xcac2d782050496) (w 0x173c0ef83d30116 0x73c2eb81790bbe 0x1f3435486f314ee 0x11ac3e48195103a))) (q (q (w 0x16bc102401f833a 0x1cc0ca801f0436 0x17742ef81790a42 0xe400485cf0bae) (w 0x19400fc19d039e 0xe0c1cf8c6480e7 0x22e11582010356 0x8aa02ac10700a9)) (q (w 0x16ac02a4047808e 0x914080861d00ab 0x11ac02340c98652 0x1aa4064819d0f8e) (w 0x73c3e587950f9a 0x11e1e981ff03be 0x92c0c6810100a9 0x11c1958067040a)))) (q (q (q (w 0x73c0ef81ff07a6 0x1f3435487cb0f2a 0x15610d80f0808f 0x61c02086b30ddd) (w 0x92c0b88bb30362 0x11c0388067040a 0x1f2437981cf07a6 0x1f1c38280550a7a)) (q (w 0x240ef819d08d6 0x1940398685032a 0x165c2938078808f 0x14cc0b2859b013a) (w 0x2441ca831d0a6e 0x86c1028043004a 0x34a012c1950546 0x1bac0c2824b02e2))) (q (q (w 0x1c1411c827304f6 0xeac0bf80250192 0x27144e0879f0bce 0x1aa402381790a2a) (w 0x1f3453b885f0f2a 0x1a143e487c70f96 0x6742358073032a 0x1940ff81df039e)) (q (w 0x9601c800907a6 0x229a023c5af10f9 0xaac0234065973a 0x195c4bd8064808f) (w 0x2429084a7008e 0x11e2e780250072 0xa7c02384a71985 0xb7401d8656808f))))) (q (q (q (q (w 0x229c53287c9135a 0xa9c449403b894e 0x229c46d832712fa 0xa7c01d880d094e) (w 0xee0128009008e 0xfc3ab401f803e 0x5e428a89c10f3e 0x11ac0ff819f00ce)) (q (w 0x1f2442f87c7033a 0xfe0e781df14ca 0x8c401f80710191 0x1e540ff800907a6) (w 0x29943e686a90f96 0x77c0128095003e 0x5a201fc03b039e 0x14842b1819301ce))) (q (q (w 0x2564122858c808f 0x1cfc3778175030a 0x9dc11780070dc6 0x179c3ab8b0104ea) (w 0x14544e0879f009a 0xf4c0cf804702f2 0x217c53b87c703fe 0x29943e587950f92)) (q (w 0xfc1518231039e 0x67404a846b003e 0x24012803b03be 0x14c01640078072) (w 0x9a00fc2010116 0x5c41104007800e 0x294092889b110a 0x1c2e785770a7a)))) (q (q (q (w 0xc82012c0090072 0x20c442889b02e2 0x25e4617802511ea 0x1ebc3d389b31322) (w 0x1c01c86570f52 0x23d2012c9a90ff2 0x25e44e884bd09ce 0x2432b80250f4e)) (q (w 0x22ba012c0070072 0x23044848025175a 0x94153889a804b 0x2e4c42b40259182) (w 0x29b40da4027878a 0x148413c80270b9e 0x2432b87a712f2 0x1252016c039000e))) (q (q (w 0x12cc07c83f50732 0x1fc02884cf096a 0x1d543a383d308da 0x1cdc16187af0f2a) (w 0x25e42348c2f0456 0x26cc4eb85710f4e 0x25e434286570f52 0x15dc01686570f4e)) (q (w 0x1c17c8009004a 0x13d4098402d8072 0x5c45d9817f0aae 0x148401988a11116) (w 0x1ebc4c88025078a 0x2401c80070cae 0x3e424a4033805a 0x9ec2678399096a))))))) (q (q (q (q (q (q (w 0x1d1c4d983b7003e 0x1ebc3ca87a90eaa 0x8a00fc5d908da 0x222c12583550512) (w 0x83c139801f0106 0x1ec435487a90eae 0x145423688050cae 0xbe41e988a10bb6)) (q (w 0x34d4506401f91f6 0x30448984f10542 0x27140bf83ab04f2 0xcc47d801f04c2) (w 0x1ebc49f8025005a 0x2401c80070cae 0x8e2908026803f 0x195c2e785d701de))) (q (q (w 0x195c3d389790d0a 0x2401c8007004a 0x180442b4025803e 0x140c3ab40238046) (w 0xbe43d4851508da 0x7c012802311f6 0x2401c80070cae 0x8c5a589a8803f)) (q (w 0xe4003801f118e 0x20c578401f8012 0x9e0418876804b 0x7c00380250071) (w 0x140b88966803f 0x175c13881771616 0x11b40ca8a6b0a2a 0x8c0bc81cf05f2)))) (q (q (q (w 0x77c0048039000e 0x5da002c01f0036 0xcfc42b40078436 0x4aa004c2791946) (w 0x34427883bd013e 0x30401a8043043a 0x19d4561401f8546 0x2ee432381430a22)) (q (w 0xb042a8800f005b 0xbec17e86ce8067 0x258c2ae809a806b 0x24c433f8cb508ca) (w 0x17b42db8bbf02b2 0x2a3c1d140398a42 0xef41f483a71412 0x119c2b485e90086))) (q (q (w 0xee00284ab11ae 0xfe61480990519 0x812026c6d10351 0x157438e825102be) (w 0x41417582cd0ab6 0x164c04a81d1007e 0x77c2f685210072 0x18ba028c1950b6e)) (q (w 0x6a42e784670ad2 0x1da029c4a50d1a 0x248c33980e90e5e 0x10b2032cbb905fa) (w 0x152c1ed84090602 0x5c56e80cf02aa 0x32d402c817d08ca 0x3014032867f0622))))) (q (q (q (q (w 0x9e417b82fd0bf2 0x2bc202ccbb90c86 0x26ac033c2a30172 0x64c6b4407184f2) (w 0x84173407384f2 0x26d410785370732 0x1ea42d285a31366 0x6bc0b886571782)) (q (w 0x1cc63b8c970a2e 0x1c4191827900ce 0x8427884168043 0x8613c80710646) (w 0x8414f80a31741 0x1554291843e8043 0x119c313862b180a 0x157417b8679006a))) (q (q (w 0xbf42fc40358326 0xd601a8643180a 0x220a033cbc1035d 0x31dc033851709a2) (w 0x19e433e859b05d2 0x7f463b406785ee 0xd4033802b064e 0x19e17c829f0042)) (q (w 0x1a22038c3271b11 0x2d1c4538b010f8e 0x1c423684a71126 0x1414f80670042) (w 0x145c3958c7080e3 0x26d4236883f0226 0x18459387a90f4e 0x1c40518ba10146)))) (q (q (q (w 0x86002802100ce 0xbf417d80c7001d 0x19e17b827900ca 0xd9200bc163002d) (w 0x6fa038c00500ce 0x272a039c7a712f2 0x229c46d83ab064e 0xd9425385e911ba)) (q (w 0x140108073164e 0x118a038c29f00e2 0x1c2039c2f700ca 0x16d44d4407185f2) (w 0x1de01084a711b6 0x1de03b815d18ed 0x19ba03fc4fd1351 0x2a92045c9310cea))) (q (q (w 0x144406389230ce6 0xf04007833f0116 0x2ee427a827908ce 0x84255807f001f) (w 0x145dc80770e76 0x1b24253841c80ef 0x1fe23681bf0f92 0x8f445584770cad)) (q (w 0xc8c0c1408b912e 0x9b451786870756 0x1e9c3ab893f12f2 0x2462f087a90f5e) (w 0x195c0ae801f1121 0x2c04456401f964e 0x7c3d480911132 0x29fc03f84ab0116)))))) (q (q (q (q (q (w 0xacc42b407f88da 0x1fa048c8db0117 0x8603b80710042 0x12ac47280a311ad) (w 0x840028071894e 0x26d44fb875680ef 0x2604241801280ff 0x22d4450803b1116)) (q (w 0x12ac47288d7001e 0x1403b88fb094e 0xd92010c021118e 0x50c42b85f10196) (w 0x19fc65a84650a22 0x1de65e86888077 0x9bc17586cb1235 0x22dc23c887a8133))) (q (q (w 0xfc2ad802b1122 0xe4499859301be 0x842db85ed0a42 0x17c4065403f800a) (w 0x16dc287803a8137 0x78c034403b9772 0xec034c9310cea 0x16dc5dc82790c86)) (q (w 0x224a01dc0050042 0x57432b401f803e 0x9a4135401f803e 0xba403f8171013b) (w 0x229c1468515004e 0x25b44d984a70056 0xc9c04c4027936a 0x1bec0fa815d004e)))) (q (q (q (w 0x1dc60e89d10456 0x1c6c49f8979185e 0x1ea43d787a7136a 0x12ac01f803b0aee) (w 0x12ac253801f0042 0x1d8c386885a803f 0x5c417c846d0e56 0x1454137808310f2)) (q (w 0x228c447804f053e 0xfc01d801f117a 0x222a00fc0210956 0xbe4041846d0026) (w 0xec47288fb116a 0x231c45084a700e2 0x7e0028021003e 0x672010c2790275))) (q (q (w 0x6a400b8c730012 0x9e4033806500e6 0x145c058401782f2 0x11ac0588204804f) (w 0x9640ca819d006a 0x25417c801f000a 0x11ac640402b803e 0x5e428e8327033a)) (q (w 0xc0ca82f904de 0x1df4053403583aa 0x133c13a82770f8e 0x7fc03d8c810d1a) (w 0x75428e8327001a 0x164015403b88da 0x156c019402b800a 0x67425281a908ce))))) (q (q (q (q (w 0x865dc86430042 0x51c2fc89230c5d 0x119c2ad85110286 0xce0ce84a50352) (w 0x1840ca80270409 0x11b401080950066 0x140ea804b0056 0x252010c01f0036)) (q (w 0x340ef8035002e 0x32c33f40178006 0xc2c4918081089e 0x119c288802d028e) (w 0x12c0ce84a50352 0x6c010801703aa 0x6a2013c005003e 0x1914013800f0266))) (q (q (w 0x5e400680051772 0x7c00d80210006 0x3c01d8094801f 0x840bc8003002e) (w 0x7c00d81df000a 0xc9c13780508007 0x17b401c82ff012a 0x1a2007c19503be)) (q (w 0x190c13c80030b6e 0x6a200bc0051772 0x674252802d0136 0x19fc65a846510ae) (w 0x16dc5dc850f002e 0x5e002801f0006 0x1f2400980530409 0x16dc0ce823908d6)))) (q (q (q (w 0x9bc19381790a2a 0x5da010c195012a 0x8417c846d0026 0x3c0bc8017012a) (w 0x77c00d8003032a 0x13cc001c005003e 0x3e38a8534800b 0x4e4a9848d02f5)) (q (w 0x129c4538af7122d 0x54c002829f0fe2 0xc13e868301fe 0x1d643bf8012802f) (w 0x9bc00282391086 0x173c00681d504b2 0x18340f78095039e 0x7fc23680ff057a))) (q (q (w 0xc13e810f002e 0xb8407287fa8007 0xc18783350cfe 0x4e55a87fa800b) (w 0x3da00bc0490189 0x4240094005800a 0x2843f0867f055e 0x16c323830f0662)) (q (w 0x5c1b240138006 0x24c400240178006 0x191c0f98abf0fc2 0x1b2002c00300b6) (w 0x7e23084410ade 0x8600182af0a22 0x7e00182af003d 0x191c32684a115f1)))))))) (q (q (q (q (q (q (w 0x21ac0c5806d0c96 0xabc42b833705b2 0x5e00b80278006 0xc15880a11aa1) (w 0x1a8c05b8cf88057 0x52c15884f10ade 0x5e00180170056 0xd9406286710041)) (q (w 0xc02d814b0916 0x84245802a8043 0x5e001801700b6 0x222c481859d178d) (w 0x122c281804300b6 0x235c4508bf505e6 0xc25384ab11ca 0x1f8200bc0171212))) (q (q (w 0xa010c0030662 0x17400b402b89fe 0xce41bb40178006 0x464001402d828a) (w 0xd6279801a8067 0x5c0d4802701ad 0xf0c22785548073 0x158c0738a0b0ade)) (q (w 0xe600181930072 0x2a640bf8a6d1415 0x25458087710f8e 0x16c05081950c8e) (w 0x175c00182af0a2a 0x11ac0e7803902f2 0xee0138017033a 0x2b4201fc11d01e5)))) (q (q (q (w 0x28404a803f05ee 0xc1578515003e 0x3463981a903aa 0xe40bc85d70076) (w 0x5c013819d039e 0x7c02e801a803f 0x7e01980170006 0x252013c2b100dd)) (q (w 0x1abc395826d0042 0x7c1028a630ec6 0xf5c4a981d1019a 0x75453187630ef6) (w 0x5c0e7801f040a 0x1cac0fb80948043 0x6c01a89bb0fe2 0x96453187630042))) (q (q (w 0x8140e7800303aa 0xcc00b8195003e 0x65400f808e8043 0x5c010802b0036) (w 0x78c51f401f8066 0x1400989310ce2 0xcc00b801f012a 0xc010805b0c86)) (q (w 0xb42a688468007 0x64c10582af1536 0x4d2002c55b04ca 0x4e13282af005a) (w 0x2242002c005023d 0x129c25588930146 0x7e15a8004802f 0x4e0ae80130089))))) (q (q (q (q (w 0x16845e0801f10f9 0xd9464b8235168e 0x21ea010c003094e 0x2fc28b8bc100c2) (w 0x8405188d503ae 0x8600180170956 0x664059814d126d 0x156c56d86e1077e)) (q (w 0x215a015c5ed0a42 0xc7a019c55d03ca 0x2f3421581a705c6 0x26d41078803058a) (w 0x2c143d489b31312 0x24cc43e403582e2 0x8411a87eb006a 0xc25380170026))) (q (q (w 0x1f9c01a887a8073 0xe4051803311aa 0x8400b80130956 0x1ac38140138006) (w 0xc5d7401788ce 0x1cac38687c48043 0xcc402b81168067 0xe668b82b101b2)) (q (w 0x25417a872b139d 0x86c68b80390992 0xa8c0e08005040a 0x124452240058006) (w 0x1ef453b87110a72 0x25401c82370cd2 0x3412c80050066 0x7c10281710382)))) (q (q (q (w 0x160018013032a 0x8dc5f180af0f6d 0x27fc05981211516 0x202c16384cd077e) (w 0x15dc29085ed0056 0x14f430b81c3000a 0x156c235801b0382 0x4c0ce84a50352)) (q (w 0x136429c40058006 0x7e3cc87630e1a 0xbcc266802f03bd 0x184102808d05f2) (w 0x28c00181c103fe 0x160098195000a 0x25412882f50215 0x5c266800d04b2))) (q (q (w 0x14087847501f6 0xc00981c1032a 0xdc1918b1a800b 0x454525875f04da) (w 0x133412980bf191e 0xe6a009c003113e 0x25e44e88c2f0606 0x1e9c2d98989127e)) (q (w 0x195c52587a90f5e 0x223c0128017899a 0x227c17c8013004e 0xc44b88a10fb6) (w 0x4e638800518ee 0x2004444860b0139 0x17a2012c0030a2a 0x96012819f01aa)))))) (q (q (q (w 0x53a013c0030469 0xa7c43e8a9b089e 0x121c4e881fb094e 0x275c40180351b2a) (w 0x26b44d9898912f2 0x119c32b87a90f4e 0xf343a7402b9252 0x114019c5e901ea)) (q (w 0xac013403782ba 0xae0098037000a 0x22cc5fa8c2f1189 0xc4e8826f004a) (w 0xe623682f8804b 0x24fc4bc80250eae 0x1ebc3d389b3041e 0x145401b86570f52))) (w 0x96001890f11f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,253),(2,1974503),(3,8670938094124543713333),(4,14429937833),(5,1058472920455061673),(6,15704457325),(7,32644612943661404952756232),(8,596758434229871177646676074586),(9,139654150955060),(10,1787965339506991108),(11,314474553374925533617559371780),(12,1071986469458370723),(13,17046683768),(14,127006546550953),(15,32644613060759394116321316),(16,13422788729),(17,129208120172745),(18,628946386224075619392050634805),(19,1753212),(20,37936708231189),(21,1144046810866196601),(22,106115221553311),(23,4612100385330790998020),(24,1040449724913033385),(25,132504641609897),(26,4612230984772182417412),(27,1085478019235520565),(28,1761363),(30,132504104698025),(32,17717329929),(34,92367097372725),(35,1058472919515463849),(38,7379238120819914399794),(42,72544072477968890566484021),(43,1067474620675244216),(47,110512261300372),(48,15503909033),(55,1085485721186738360),(58,1603340847884443689),(60,106663970652322),(62,2089147),(63,15385025943226355720242),(65,15772344489),(66,106115422945446),(67,118210990448809),(68,140203907358904),(69,132505581199529),(72,8892366581954559918166),(73,14362935416),(74,12483231802),(75,1099007517198532795),(93,572025879736836100),(94,14499703843019372593156),(95,15704498285),(97,17114652887),(107,14362280009),(109,208921638707308),(113,1765480880501809182),(118,196828622020711),(126,140203907424425),(134,126457259958374),(135,2089050),(136,14094181770408622293119),(141,9372081028507381530688),(143,1040442027727585449),(145,14429986985),(148,9298212981919141789764),(156,207266465587307),(158,76171182041243305976504372),(159,14094609578830063738908),(164,1058472919918002339),(166,14161297498),(167,72846267097939997462438057),(168,8892267502764704694441),(174,105561236906037),(179,14429986964),(183,1603410118593937444),(188,15436021862),(192,563003835598471218),(194,1324083581899038754),(196,195721459155021),(202,983092),(206,14362280022),(211,1747438439814627332),(212,13422755912),(213,1769956437951479812),(224,16912449656),(225,2064629),(231,16107110512),(234,15704457322),(237,1823999633479925764),(239,12885884992),(246,71939794188730202393526444),(253,1039908021006529536375688364036),(255,983045),(258,11275272232),(260,140202162331768),(261,1040455772226986153),(263,229251932921891),(268,13423296570),(269,105556941905961),(271,1085497266058829993),(274,1720571878760570927),(277,215509513912350),(279,1751936541212688388),(280,1144046259231064184),(281,1144052859925217400),(282,16913186940),(283,105561505857597),(284,1896133098921017394),(287,140200685936800),(295,1080992564704575596),(296,13422755909),(298,6862751811351320395796),(300,15704457315),(317,1769950939722170372),(318,2089012),(335,14362869824),(342,213860581916676),(347,216059605172228),(354,208915598319645),(361,17113743418),(362,1058450378654703779),(365,623992508158930120806855573560),(369,310772565826306066),(375,118790096345335697382801426),(380,1761370),(381,1695834),(398,1663173),(434,14362935417),(436,1603410121479520324),(446,127244054709397895025958953),(450,115464222261397151128420383),(467,13691822274),(468,1603350194001715241),(511,1711436585125814325),(519,69520355913327926498885794),(533,1387139475112755219),(538,210015244394575),(564,1720444884227727407),(570,17114734827),(579,229256563843149),(640,1044948926493917353),(663,1711436583984963637),(669,8892326053407815565487),(727,1071983720075436201),(756,132504641650857),(769,140203505017025),(771,563016481458626613),(776,9372081028507381710934),(793,72846488553457668425375913),(812,9372081028507381710969),(816,9372081028507380973679),(849,12953567408),(851,3514709),(853,1085473625417834656),(856,50516668086735677387039559220268965924),(863,15347970310097510547478),(904,3449141),(917,1860040527677186101),(932,3449173),(935,132504104714409),(939,229254751731762),(948,187473309761572),(951,544992184458739750),(957,3383659),(972,227055728476210),(973,1135012665455501376),(981,563016481458847800),(1025,208915598319661),(1030,131955757621360),(1038,231452701007907),(1047,4612172440176251281444),(1061,131954818097264),(1067,1761454),(1071,3449191),(1168,1711436585461358645),(1179,1099007517198532786),(1180,3481957),(1183,3481959),(1184,15532644931812305838116),(1188,37782326334113491792052244),(1208,195719982514212),(1212,3383679),(1217,31132348864501445294366740),(1220,3416445),(1224,3481897),(1232,1603350194404778020),(1238,3449209),(1241,3416421),(1245,17114652865),(1256,210015244574799),(1259,23892639749),(1265,13171245515396144726036),(1269,102265856090152),(1284,14832672962),(1285,869299193633906854),(1288,1144006672784990245),(1292,1711436584052072501),(1296,13135162773048992120900),(1300,1607853793696514108),(1317,563016481123303480),(1325,230905831194684),(1337,1657393389933281360),(1339,3449189),(1357,1085498365570457769),(1363,563012080190791721),(1381,132506722099376),(1384,14765654209),(1397,127557242003592),(1400,105564391546937),(1401,9372081028507381481530),(1407,6040502324),(1432,1144052859925217332),(1437,1603340845535633449),(1441,1062978718233223331),(1449,1720444884227678255),(1451,15532464787827211018276),(1489,1711436585461309493),(1495,138551887888505),(1515,1630372891680661546),(1521,208915598630972),(1530,14429987003),(1545,208915598770267),(1546,563012082405703748),(1552,563009331411722281),(1573,131405465313438),(1592,13422764084),(1627,112163139592379),(1639,106114214707348),(1675,132505916743873),(1689,138554573144173),(1690,113262516986019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xee24b80911101 0x17a44f58bf510f1 0x6143ab876f0756 0x69c0fd86ef055a) (w 0x121c11289d103b6 0xb1401a803b0a2a 0x24fc4bc89d71006 0x26b44d98989041e)) (q (w 0x195c3d487af0f4e 0x14da01dc037000a 0x9cc17180091422 0x22d40d382ad0eae) (w 0x83c0c48803058a 0x1ea44d989890002 0x23ec28a88050cae 0xac01280370076))) (q (q (w 0x22da012c0050026 0x2fd417c8045002e 0x235c4d989d70012 0x1ea400084ab0432) (w 0x48c022401786ca 0x5c32b815d0057 0x941b28021021a 0x8d2009c0050026)) (q (w 0x4c00bc00309e6 0x9f401b8a4a804b 0x43c2668475017e 0xd92012c013004a) (w 0x4e009802509e6 0xc1c26b80ad1291 0xde280814e804b 0x296a01dc26f05a5)))) (q (q (q (w 0x123c145828916ae 0x1da201fc0030382 0x1324102849502e2 0x7ea024cd17043e) (w 0x5fc217854310be 0xad40e5814f0756 0x15a404180430bd2 0x7fc0b28171040a)) (q (w 0x6c0bc85150382 0x14da025c00308ce 0x77c11b804b13c6 0x342d985b10092) (w 0xfc31f81c10b36 0xc0ca81790a2a 0x132468b81de8093 0x1a9c3df849507fe))) (q (q (w 0x124299876b1272 0x5e428a81c1007e 0xfe00181950c7e 0x77c10f86b10409) (w 0x1c444c887bd1432 0xb8c18382950e26 0x185c2cd85b30a62 0x123424883d30382)) (q (w 0x8bc35680150e0e 0x9c413981ff0732 0x5c400740158006 0x1d3c35182050482) (w 0x3e13780950662 0x30841028569006d 0x12b424b800f03be 0x1ab43a980150082))))) (q (q (q (q (w 0xfc1ca8399045e 0x5e428a81c103fe 0x9cc138846707a6 0x312a007c003032a) (w 0xabc505802d1596 0x561988a9b04ca 0x3e0028013001d 0x260c3b184850f31)) (q (w 0xb628a817112e2 0x7b400c814d0021 0x10a429f86330b9e 0x28241d3877100c6) (w 0xe1c0c0812900fe 0xfa41d58237063a 0x15a402185e90066 0x6540e0802d040a))) (q (q (w 0x1400981790a2a 0x46001800f08ce 0x81454d80ed02a1 0x286414881df02e2) (w 0x1e643b887b70e1a 0x120c248848d0eae 0x6540e08011072a 0x4c00281790a2a)) (q (w 0x3e001800f08ce 0x461378bf50129 0xa3c38680390f31 0xf417481670152) (w 0x654008802d040a 0x12940ce81790a2a 0x133401740118352 0x4a404182f9040a)))) (q (q (q (w 0x12940ce801103be 0x7fc00781a904a2 0x4c00281950382 0x5c400f400f8006) (w 0x34087846d0a2a 0x132008c4750076 0xec008820501fa 0x43c23a800d03aa)) (q (w 0x4c0bc8195001e 0x28a40b7400f800a 0x107c2078b43001a 0x14ec02b8373196e) (w 0x704568814b0992 0xa0c14284670546 0xc13780950662 0x342b48014801b))) (q (q (w 0x254136800f000a 0x36009819504de 0x24e417d87bf17c5 0x5e428a81c10a6e) (w 0x53c1f483950006 0x8142b480090086 0xa0c04a800d0436 0x140ca826f050a)) (q (w 0x26233800f0026 0x124414982e90221 0x1e643b1870d0a6e 0x67411c846b0f92) (w 0x14540b8814b00de 0x22400d82a302f2 0x6540028033040a 0x2400782a30026)))))) (q (q (q (q (q (w 0x10c575814e8013 0x86c10285690116 0x140ca84670012 0x215a004c00f0026) (w 0x4a2006c14b0d56 0x12940ce800d000e 0xa8c00481a904a2 0x140098195001e)) (q (w 0x21c09e40058006 0x1444f84a71126 0x1e4508c710006 0x26cc51082bb008d) (w 0xd43d4848d10fa 0x20343f586570f56 0x129c0038005046a 0x123416d40098006))) (q (q (w 0x195c3d489b306d2 0x8c0188d33049e 0x2600280090006 0x64c292852300f1) (w 0x1c00480450416 0x212c2d380da8013 0x1ea44c483650042 0x3600280090cae)) (q (w 0x114007c06106c9 0x260048007001a 0x25e43308685121d 0x3600186570f4e) (w 0x129c5798bf50c21 0x195c3d4800d0002 0x21c32c40118006 0x140048007008a)))) (q (q (q (w 0x2400380110006 0xac0084013800a 0x24003800506ca 0x13cc40640078026) (w 0x5c08784cd0f56 0x8fa004c005000e 0x9f400480450296 0x52469a4007800e)) (q (w 0x25c0a682d503d6 0x13342538afe8013 0x227c002889b0f56 0x47c00740118006) (w 0x1c00882a315e2 0x9c0118bae801f 0x241c32b81391202 0xc002800702ba))) (q (q (w 0x46001800f121e 0x230446f852f05f1 0x1e6c17c4013894e 0x4c30387ab053e) (w 0x57432b87a91312 0x3c00880138006 0x5a007c005000e 0x3c008c27d0026)) (q (w 0x32007c007000a 0x360018b3102ba 0x23d424389d103f5 0x262440188c11212) (w 0x4c303811a8027 0x26cc4bc89d7001a 0x195c3d487a7135a 0x440018b3102ba))))) (q (q (q (q (w 0x1e0028007001e 0x2410283a903a9 0x3600181c1003a 0x304c04a81df05d2) (w 0x262400089210cd2 0x169c0ca81c31366 0x1c0e08005039e 0x1dec5eb40018006)) (q (w 0xb7c3b181d503a2 0xcc413c800d0012 0x2e8c334809505d2 0x2600181c10b4e) (w 0x3410282e906f9 0xc53b81c1003a 0x38c21a8a72801b 0x5cc4a0400f8456))) (q (q (w 0x304c0044011860a 0x6c004c1c10b4e 0x10ac17140138006 0x1afa00ac1711676) (w 0x2d409f832f01ba 0xbbc66786df001e 0x9545a980a90156 0x54102801d012a)) (q (w 0x1e440e085a7032a 0x56001834d0f8e 0xdf412a801d0409 0x169c0ca8307015a) (w 0x5200bc0030382 0x443888a77103a 0x5c0e081950b4e 0x942008c00308da)))) (q (q (q (w 0x17c04940158062 0x8c4054814b02ce 0x169c008800d04aa 0x4c3de801b0382) (w 0x65400281cf0002 0x3600181c3000e 0xbbc1cf80ab0929 0x9ea008c0bd0356)) (q (w 0x9424a82730732 0xadc00884d7015a 0x11a41c2800e8023 0x5cc53b87490022) (w 0x248441787bd02d6 0x1f1c00681df046e 0x7fc00087250f22 0x140e785a7032a))) (q (q (w 0xc003801b0382 0x254289872a8003 0x1e62006c01d0416 0x24a007c2590076) (w 0x2a9c10285af0186 0x180c29085fd03be 0x199c3db846d001e 0x169c000810f099a)) (q (w 0x7040ca8005039e 0x22000c003000e 0x7fc05d40098006 0xc00d81cf0382) (w 0x532007c007000a 0x9e40ea89370332 0x81411883a9010a 0xc15181950382))))))) (q (q (q (w 0x96400580d68023 0x9bc00687990352 0x672005c01d012a 0x18ec2358533002a) (w 0x29dc00780110016 0x70c00487bd0f6e 0x140e785a7032a 0xc003801b0382)) (q (w 0x6a403080d68013 0x65410d8055040a 0x24005c007000a 0x6000800b1376) (w 0x2684014807d04a9 0x305433387bd14ee 0x5e428a85a7032a 0xc0e0810f099a))) (q (w 0x82411c4009839e 0x268403a8285040a 0x169c33387bd14ee 0x43c26681790a2a) (w 0x8cc00480030382 0x1c0ca81cf0002 0x3000a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h64 h76 h90 h91 h106 h111 h112 h114 h123 h125 h128
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u27 := (R u91 Z1322 91)
  have u108 := (R u44 Z2223 44)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3935,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),Z1890,Z2845⟩,⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R u121 Z2109 121),(R Z3209 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4160,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1496,(R u111 Z2424 111),Z3524⟩,⟨Z902,(R u1 Z1653 1),Z2712,Z3806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3956,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R u70 Z1941 70),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z405 65),(R Z4062 u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u91 Z1374 91) u123 123),(R u111 Z2214 111),Z3331⟩,⟨Z686,(R Z1533 u90 90),(R u121 Z2525 121),Z3602⟩,⟨Z952,Z1720,(R u50 Z2758 50),Z3840⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3981,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1163,(R u111 (R u71 Z1993 71) 111),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u91 (R u76 Z510 76) 91),Z4098,(R u91 (R u76 Z510 76) 91),(R u91 (R u76 Z510 76) 91)⟩,(R u76 Z1421 76),Z2311,Z3382⟩,⟨(R u112 Z769 112),(R u91 Z1572 91),(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨Z992,Z1777,Z2793,Z3879⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4005,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R u112 Z2048 112),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4129,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1477 u125 125),Z2365,Z3472⟩,⟨(R u65 Z837 65),Z1615,Z2682,Z3763⟩,⟨Z1035,(R Z1846 u108 108),Z2817,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2850⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4046,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1275,(R u42 Z2124 42),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4164,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1505,(R u112 (R u111 Z2463 111) 112),Z3550⟩,⟨Z925,(R u65 Z1673 65),Z2729,Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3967,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2892⟩,⟨⟨Z421,Z4081,Z421,Z421⟩,Z1390,(R u44 Z2231 44),Z3339⟩,⟨(R u7 Z700 7),Z1543,(R u121 Z2532 121),Z3617⟩,⟨(R Z973 u52 52),(R (R Z1745 u106 106) u114 114),(R u50 Z2765 50),Z3859⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3987,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1178,(R u71 Z2000 71),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z561 76),Z4103,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1442,Z2329,Z3388⟩,⟨(R u112 Z781 112),(R u91 Z1579 91),Z2627,Z3710⟩,⟨Z999,Z1786,(R Z2802 u114 114),Z3883⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4009,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1212,Z2060,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,Z1481,(R u112 (R u111 Z2409 111) 112),Z3498⟩,⟨(R u50 Z849 50),Z1625,Z2692,Z3780⟩,⟨Z1045,(R Z1851 u108 108),Z2824,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),(R u6 Z1920 6),Z2856⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4051 u90 90),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1293 u58 58),(R u44 (R u42 Z2132 42) 44),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z668 70),Z1516,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3566⟩,⟨Z931,(R u65 Z1685 65),(R Z2747 u125 125),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u7 Z1962 7),(R Z2907 u128 128)⟩,⟨⟨(R u76 Z448 76),Z4087,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u91 (R u76 Z1407 76) 91),Z2283,Z3353⟩,⟨(R u111 (R u71 Z721 71) 111),(R u91 Z1561 91),(R u50 Z2560 50),Z3645⟩,⟨(R Z977 u52 52),Z1754,(R u50 Z2770 50),Z3864⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3991,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1187,Z2011,(R u121 Z2973 121)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z4109,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R Z1452 u61 61),Z2337,Z3427⟩,⟨(R u1 Z806 1),Z1598,(R Z2642 u123 123),Z3722⟩,⟨Z1004,Z1798,Z2807,Z3898⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4013,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1225 57),(R u57 (R u42 Z2074 42) 57),Z3201⟩,⟨⟨(R Z627 u69 69),Z4139,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,(R u112 (R u111 Z2413 111) 112),Z3509⟩,⟨(R u50 Z860 50),(R Z1635 u128 128),(R Z2696 u114 114),Z3786⟩,⟨Z1057,Z1869,Z2835,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3952,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,(R u6 Z1925 6),Z2863⟩,⟨⟨(R u1 Z386 1),(R Z4058 u90 90),(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R u91 Z1370 91) u123 123),(R u44 Z2172 44),Z3320⟩,⟨(R u70 Z676 70),(R Z1528 u90 90),(R u57 (R u50 Z2496 50) 57),Z3589⟩,⟨(R u91 Z939 91),(R u50 (R u42 Z1701 42) 50),(R Z2752 u125 125),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),(R u7 Z1974 7),(R Z2911 u128 128)⟩,⟨⟨(R u91 (R u76 Z503 76) 91),Z4092,(R u91 (R u76 Z503 76) 91),(R u91 (R u76 Z503 76) 91)⟩,(R u91 (R u76 Z1411 76) 91),(R Z2301 u61 61),Z3375⟩,⟨(R u111 (R u71 Z730 71) 111),(R u91 Z1566 91),(R (R u50 Z2566 50) u58 58),Z3665⟩,⟨Z984,Z1769,Z2782,Z3874⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3997,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1194,(R u112 Z2039 112),Z3093⟩,⟨⟨Z587,Z4123,Z587,Z587⟩,Z1460,(R u112 Z2357 112),Z3462⟩,⟨(R u65 Z824 65),(R Z1610 u64 64),Z2678,Z3737⟩,⟨(R Z1025 u5 5),(R Z1822 u52 52),Z2812,Z3906⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4035,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2102 121),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u6 Z638 6),Z4156,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1491,(R u112 (R u111 Z2418 111) 112),Z3517⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1639 u128 128),Z2703,Z3792⟩,⟨(R u6 Z1069 6),Z1883,Z2839,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3936,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),Z1892,Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4043,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1270,(R u44 (R u42 Z2119 42) 44),Z3211⟩,⟨⟨(R u6 Z648 6),Z4161,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1497,(R u111 Z2425 111),Z3545⟩,⟨Z905,(R u1 Z1656 1),(R Z2721 u61 61),Z3808⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3959,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1124 7),(R u70 Z1944 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z411 65),Z4077,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1375,(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨(R u7 Z688 7),Z1534,(R u121 Z2528 121),Z3613⟩,⟨Z953,(R Z1742 u114 114),(R u50 Z2759 50),Z3841⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3982,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1170,(R u71 Z1994 71),(R u121 Z2932 121)⟩,⟨⟨(R u91 Z516 91),Z4099,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1428,(R u111 Z2315 111),Z3384⟩,⟨(R u112 (R u76 Z772 76) 112),(R u91 Z1573 91),(R (R Z2618 u52 52) u59 59),Z3691⟩,⟨Z994,Z1778,Z2794,Z3880⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4006,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,Z2049,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z602 u5 5),Z4130,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),(R u112 Z2369 112),Z3488⟩,⟨Z840,Z1616,Z2683,Z3775⟩,⟨Z1039,(R Z1847 u108 108),Z2820,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3940,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1095 70),Z1905,Z2853⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4047,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1277,(R u42 Z2126 42),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4165,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1509,(R u112 (R u111 Z2465 111) 112),Z3551⟩,⟨(R u91 Z926 91),(R u65 Z1676 65),Z2730,Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3968,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2901⟩,⟨⟨(R u42 Z431 42),Z4084,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1393,(R u44 (R u42 Z2237 42) 44),Z3341⟩,⟨(R Z709 u47 47),Z1544,(R Z2537 u114 114),Z3619⟩,⟨(R Z974 u52 52),Z1746,(R u50 Z2766 50),Z3860⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3988,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,(R u111 (R u71 Z2002 71) 111),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z574 76),Z4104,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1445,(R u42 Z2334 42),Z3390⟩,⟨(R u112 (R u76 Z784 76) 112),Z1584,Z2630,Z3712⟩,⟨Z1001,Z1789,(R Z2804 u114 114),Z3884⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4010,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1213,(R u57 (R u42 Z2067 42) 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,Z1482,(R u112 (R u111 Z2410 111) 112),Z3500⟩,⟨(R u50 Z854 50),Z1627,Z2693,Z3782⟩,⟨Z1048,Z1852,Z2829,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3947 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1102 70),(R u6 Z1921 6),Z2857⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4053 u90 90),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),(R u42 Z2135 42),Z3317⟩,⟨(R u70 Z670 70),Z1517,Z2488,Z3568⟩,⟨(R u91 Z933 91),Z1687,(R Z2748 u125 125),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2908⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4088,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u91 Z1408 91),(R (R Z2297 u47 47) u61 61),Z3357⟩,⟨(R u71 Z723 71),Z1562,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3658⟩,⟨Z981,Z1760,(R u50 Z2771 50),Z3866⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3992,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1190,Z2014,(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z4110,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R Z1453 u61 61),Z2339,Z3443⟩,⟨(R u1 Z809 1),Z1604,(R Z2644 u123 123),Z3725⟩,⟨Z1013,Z1799,Z2808,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4014,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),(R u57 Z2076 57),Z3202⟩,⟨⟨(R Z628 u69 69),Z4153,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,(R u112 (R u111 Z2414 111) 112),Z3510⟩,⟨(R u50 Z863 50),(R Z1636 u128 128),(R Z2697 u114 114),Z3787⟩,⟨(R u6 Z1063 6),(R Z1874 u5 5),Z2836,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1113 7),(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),(R Z4059 u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u91 Z1371 91) u123 123),(R u44 Z2179 44),Z3321⟩,⟨(R u70 Z677 70),(R Z1529 u90 90),(R u57 (R u50 Z2497 50) 57),Z3591⟩,⟨(R u91 Z942 91),(R u50 Z1705 50),Z2753,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z504 76),Z4093,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u76 Z1418 76),(R (R Z2302 u47 47) u61 61),Z3376⟩,⟨(R u111 (R u71 Z732 71) 111),(R u91 Z1567 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3668⟩,⟨Z986,Z1773,Z2783,Z3875⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3998,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1196,(R u112 Z2042 112),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,Z1462,(R u112 Z2358 112),Z3467⟩,⟨(R u65 Z826 65),(R Z1611 u64 64),Z2679,Z3739⟩,⟨(R Z1027 u5 5),Z1828,Z2813,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4036,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u121 Z2104 121),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u6 Z641 6),Z4157,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1492,(R u111 Z2419 111),Z3519⟩,⟨(R (R Z896 u90 90) u114 114),Z1640,Z2704,Z3801⟩,⟨(R u6 Z1073 6),Z1884,Z2841,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3937,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),Z1895,Z2847⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4044,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1271,(R u44 (R u42 Z2121 42) 44),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4162,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1499,(R u111 Z2427 111),Z3546⟩,⟨(R Z919 u27 27),(R u1 Z1658 1),(R Z2722 u61 61),Z3810⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3960,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4078,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1386,(R u44 (R u42 Z2225 42) 44),Z3335⟩,⟨(R u7 Z694 7),Z1537,(R u121 Z2529 121),Z3615⟩,⟨Z956,(R (R Z1743 u106 106) u114 114),(R u50 Z2760 50),Z3854⟩⟩,⟨⟨⟨Z190,(R Z3983 u90 90),Z190,Z190⟩,Z1172,(R u71 Z1997 71),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z519 91),Z4100,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1433,(R u111 Z2317 111),Z3385⟩,⟨(R u112 Z775 112),Z1575,Z2623,Z3696⟩,⟨Z995,Z1780,(R Z2800 u114 114),Z3881⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4007,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1207,(R u112 Z2051 112),Z3158⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,(R Z1479 u125 125),(R u112 Z2371 112),Z3491⟩,⟨Z845,Z1619,Z2690,Z3776⟩,⟨Z1041,(R Z1849 u108 108),Z2821,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z2854⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4049 u90 90),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1291 u58 58),(R u44 (R u42 Z2128 42) 44),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u70 Z664 70),Z4166,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,(R u112 (R u111 Z2470 111) 112),Z3563⟩,⟨Z928,(R u65 Z1679 65),Z2736,Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3969,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),Z1952,Z2904⟩,⟨⟨(R u42 Z440 42),Z4085,(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R Z1400 u12 12) u27 27),(R (R u44 (R Z2248 u12 12) 44) u48 48),Z3351⟩,⟨(R u71 Z714 71),Z1549,(R u50 Z2548 50),Z3620⟩,⟨(R Z975 u52 52),Z1749,Z2767,Z3861⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3989,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1184,(R u71 Z2003 71),(R u121 Z2944 121)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z4107,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,(R Z1450 u61 61),(R u42 Z2335 42),Z3415⟩,⟨(R u1 Z795 1),Z1587,Z2632,Z3713⟩,⟨Z1002,Z1794,(R Z2805 u114 114),Z3886⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4011,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1216,(R u57 (R u42 Z2070 42) 57),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,Z1484,(R u112 (R u111 Z2411 111) 112),Z3501⟩,⟨Z856,Z1630,(R Z2694 u114 114),Z3783⟩,⟨(R Z1051 u69 69),Z1860,Z2833,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3948 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R u6 Z1923 6),Z2858⟩,⟨⟨(R u1 Z373 1),(R Z4054 u90 90),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1295 u58 58),(R (R u42 Z2142 42) u58 58),Z3318⟩,⟨(R u70 Z673 70),Z1522,(R u57 (R u50 Z2490 50) 57),Z3570⟩,⟨(R u91 Z935 91),Z1693,(R Z2750 u125 125),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),(R u7 Z1968 7),(R Z2909 u128 128)⟩,⟨⟨Z474,Z4089,Z474,Z474⟩,(R u91 (R u76 Z1409 76) 91),(R (R Z2299 u47 47) u61 61),Z3372⟩,⟨(R u111 (R u71 Z727 71) 111),Z1563,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨Z982,Z1763,Z2777,Z3868⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3995,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1191,Z2023,Z3052⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z4111,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1457,(R u42 Z2346 42),Z3445⟩,⟨(R u1 Z811 1),Z1608,(R Z2645 u123 123),Z3733⟩,⟨Z1019,(R u44 Z1804 44),Z2809,Z3901⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4032 u90 90),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z3203⟩,⟨⟨Z633,Z4154,Z633,Z633⟩,Z1488,(R u112 (R u111 Z2415 111) 112),Z3512⟩,⟨Z866,(R Z1637 u128 128),(R Z2699 u114 114),Z3789⟩,⟨(R u6 Z1065 6),(R Z1875 u5 5),Z2837,Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R u7 Z1116 7),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),(R Z4060 u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨(R u70 Z679 70),(R Z1530 u90 90),(R u57 Z2499 57),Z3593⟩,⟨Z947,(R u50 (R u42 Z1707 42) 50),(R u50 Z2754 50),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R u57 Z2927 57)⟩,⟨⟨(R u91 (R u76 Z506 76) 91),Z4096,(R u91 (R u76 Z506 76) 91),(R u91 (R u76 Z506 76) 91)⟩,Z1419,(R u111 Z2304 111),Z3378⟩,⟨(R (R Z761 u12 12) u48 48),Z1569,Z2594,Z3670⟩,⟨Z987,Z1774,Z2787,Z3876⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4003,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1198,Z2043,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z596,Z4127,Z596,Z596⟩,Z1468,(R u112 Z2359 112),Z3469⟩,⟨(R u65 Z830 65),(R Z1612 u64 64),Z2680,Z3741⟩,⟨Z1032,Z1837,Z2814,(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4038,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u121 Z2106 121),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u6 Z642 6),Z4158,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1493,(R u111 Z2420 111),Z3521⟩,⟨(R (R Z897 u90 90) u114 114),(R u1 Z1644 1),Z2707,Z3803⟩,⟨(R u6 Z1074 6),Z1886,Z2843,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1091 70),(R Z1900 u69 69),Z2849⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4045,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1274,(R u42 Z2122 42),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4163,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1500,(R u111 Z2434 111),Z3547⟩,⟨(R Z924 u27 27),(R u65 Z1670 65),(R Z2726 u61 61),Z3816⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3961,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2888⟩,⟨⟨Z417,Z4080,Z417,Z417⟩,Z1388,(R u44 (R u42 Z2226 42) 44),Z3337⟩,⟨(R u7 Z697 7),Z1538,(R u121 Z2531 121),Z3616⟩,⟨Z962,(R (R Z1744 u106 106) u114 114),(R u50 Z2764 50),Z3858⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3984 u90 90),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1176,(R u111 (R u71 Z1999 71) 111),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z559 76),Z4101,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1440,(R Z2327 u125 125),Z3386⟩,⟨(R u112 (R u76 Z778 76) 112),(R u91 Z1578 91),Z2624,Z3708⟩,⟨Z998,Z1784,(R Z2801 u114 114),Z3882⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4008,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1210,(R u112 Z2054 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z612,Z4134,Z612,Z612⟩,(R Z1480 u125 125),(R Z2380 u106 106),Z3495⟩,⟨Z847,Z1624,Z2691,Z3778⟩,⟨Z1043,(R Z1850 u108 108),Z2823,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R u6 Z1914 6),Z2855⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4050 u90 90),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1292 u58 58),(R u44 (R u42 Z2130 42) 44),(R u111 Z3257 111)⟩,⟨⟨(R u70 Z667 70),Z4167,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1511,(R u112 Z2476 112),Z3564⟩,⟨(R u91 Z929 91),(R u65 Z1682 65),Z2745,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),Z1958,(R Z2906 u128 128)⟩,⟨⟨(R Z442 u12 12),Z4086,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u91 Z1406 91),Z2276,Z3352⟩,⟨(R u71 Z720 71),Z1550,(R u50 Z2551 50),Z3644⟩,⟨(R Z976 u52 52),Z1752,Z2768,Z3862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3990,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1186,(R u111 (R u71 Z2004 71) 111),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z4108,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R Z1451 u61 61),(R u42 Z2336 42),Z3417⟩,⟨(R u1 Z798 1),Z1592,(R Z2641 u123 123),Z3719⟩,⟨Z1003,Z1795,Z2806,Z3897⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4012,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1223 57),(R u57 (R u42 Z2072 42) 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z625,Z4138,Z625,Z625⟩,Z1485,(R u112 (R u111 Z2412 111) 112),Z3505⟩,⟨(R u50 Z858 50),Z1634,(R Z2695 u114 114),Z3784⟩,⟨(R Z1053 u69 69),Z1866,Z2834,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u6 Z1924 6),Z2859⟩,⟨⟨(R u1 Z379 1),(R Z4057 u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1353 91),Z2170,Z3319⟩,⟨(R u70 Z674 70),Z1523,(R u57 (R u50 Z2493 50) 57),Z3585⟩,⟨Z937,(R u50 Z1699 50),(R Z2751 u125 125),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R Z2910 u128 128)⟩,⟨⟨(R (R Z495 u12 12) u27 27),Z4090,(R (R Z495 u12 12) u27 27),(R (R Z495 u12 12) u27 27)⟩,(R u91 Z1410 91),(R (R Z2300 u47 47) u61 61),Z3373⟩,⟨(R u71 Z729 71),(R u91 Z1565 91),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨Z983,Z1768,Z2781,Z3873⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3996,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1193,(R Z2033 u48 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z580,Z4112,Z580,Z580⟩,Z1459,(R u42 Z2348 42),Z3446⟩,⟨(R u65 Z821 65),(R Z1609 u64 64),(R Z2646 u123 123),Z3735⟩,⟨Z1022,(R u44 Z1810 44),Z2811,Z3902⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4034,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),(R u57 Z2083 57),Z3204⟩,⟨⟨(R u6 Z635 6),Z4155,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1490,(R u112 (R u111 Z2416 111) 112),Z3515⟩,⟨(R Z892 u90 90),(R Z1638 u128 128),Z2700,Z3791⟩,⟨(R u6 Z1067 6),Z1881,Z2838,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3955,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),(R u70 Z1940 70),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z402 65),(R Z4061 u90 90),(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u91 Z1373 91) u123 123),(R u111 Z2207 111),Z3328⟩,⟨Z682,(R Z1532 u90 90),(R u57 Z2502 57),Z3596⟩,⟨Z951,(R u50 (R u42 Z1710 42) 50),Z2755,Z3839⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,Z1158,(R u71 Z1991 71),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z507 76),Z4097,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u76 Z1420 76),(R u111 Z2306 111),Z3380⟩,⟨(R Z763 u48 48),(R u91 Z1571 91),(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨Z990,Z1775,Z2788,Z3877⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4004,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R u112 Z2045 112),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R Z1476 u125 125),Z2363,Z3470⟩,⟨(R u65 Z832 65),(R Z1613 u64 64),Z2681,Z3756⟩,⟨Z1034,Z1841,Z2815,Z3911⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4039,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),(R u121 Z2107 121),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u6 Z644 6),Z4159,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,(R u111 Z2422 111),Z3522⟩,⟨Z898,(R u1 Z1647 1),Z2710,Z3805⟩,⟨(R u6 Z1076 6),Z1889,Z2844,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
