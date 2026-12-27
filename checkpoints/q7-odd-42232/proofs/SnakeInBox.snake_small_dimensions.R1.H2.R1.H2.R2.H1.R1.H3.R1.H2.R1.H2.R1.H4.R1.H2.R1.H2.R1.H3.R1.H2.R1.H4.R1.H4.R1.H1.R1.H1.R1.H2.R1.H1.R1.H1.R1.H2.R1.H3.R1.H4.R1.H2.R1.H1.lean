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
private def s2475635 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 17046757502) (lf 548883) (lf 548883)) (lf 3288703019) (lf 114912791167120) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 136901614297241) (lf 121510733373595) (lf 3440925)) (node (lf 7969822190145161560200) (lf 1441185969645944864) (lf 1892455) (lf 3473751)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 69826438324327) (lf 3441023))) (node (node (node (lf 565253) (lf 14630920282) (lf 565253) (lf 565253)) (lf 3288719403) (lf 186922681532436) (lf 3187075)) (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (lf 104466222637210) (lf 6376087639) (lf 3162411)) (node (lf 120409073868947) (lf 4899512387) (lf 16644907238) (lf 3391845)) (node (lf 93469629776035) (lf 981897982156300482) (lf 1144045712696787118) (lf 12483338298))) (node (node (node (lf 79790579942186610048679940) (lf 117657945423896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8781505959783715651750) (lf 14564384967) (lf 3227913)) (node (node (lf 7822122132367603810436) (lf 136354877866086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100906021037) (lf 122610245099727) (lf 3506497)) (node (lf 14832345243) (lf 56630687948871) (lf 129758144315562) (lf 3375473)) (node (lf 127005875364007) (lf 15906611405) (lf 25233924152) (lf 16912523388))) (node (node (node (lf 1679533) (lf 16912449576) (lf 1679533) (lf 1679533)) (lf 12349374612) (lf 136903762026649) (lf 3326229)) (node (lf 7896026202252887867526) (lf 140200551866551) (lf 23622975520) (lf 3490121)) (node (lf 6375596055) (lf 44535120453701) (lf 139104127639757) (lf 3449251)) (node (lf 58827831877675) (lf 16040730831) (lf 25502392380) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 1187880) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1745043) (lf 141304358887615)) (node (node (lf 663569) (lf 139650460008506) (lf 663569) (lf 663569)) (lf 34638710399019) (lf 999920078253801626) (lf 3227941)) (node (lf 50029859659795) (lf 4765294659) (lf 13208364209366475784230) (lf 3391835)) (node (lf 88521290481808) (lf 58829979639883) (lf 69826438291503) (lf 1105925))) (node (node (node (lf 1613957) (lf 15704662122) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 14295802005) (lf 3252619)) (node (node (lf 1269907) (lf 119861129461846) (lf 1269907) (lf 1269907)) (lf 1548349) (lf 6376054863) (lf 3457325)) (node (lf 981886983952621714) (lf 5167980613) (lf 61030211084363) (lf 3539301)) (node (lf 10773096719422698307588) (lf 7315497035) (lf 7449747505) (lf 14228168788))) (node (node (node (lf 237585) (lf 136349643374616) (lf 237585) (lf 237585)) (lf 401453) (lf 14967038103) (lf 3260685)) (node (node (lf 47830836371475) (lf 138554169589866) (lf 47830836371475) (lf 47830836371475)) (lf 1135011022429847708) (lf 140202699579599) (lf 3195205)) (node (lf 12684861589) (lf 118210990497987) (lf 8389501035) (lf 3482023)) (node (lf 26940786663461) (lf 5436465223) (lf 141303956185305) (lf 1187847))) (node (node (node (lf 647185) (lf 14228570196) (lf 647185) (lf 647185)) (lf 104465954168998) (lf 1117012018962530456) (lf 3277079)) (node (lf 31337759301653) (lf 140200551833759) (lf 811043) (lf 3244363)) (node (lf 10805829783) (lf 1477224663142154248) (lf 130307833036972) (lf 3187075)) (node (lf 129204361732267) (lf 14966972615) (lf 141304224653533) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 12483436602) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 1794243) (lf 140754603065534)) (node (node (lf 1712273) (lf 126457259802696) (lf 1712273) (lf 1712273)) (lf 32439015923739) (lf 139103053717709) (lf 3211559)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 128108608413863) (lf 3375457)) (node (lf 2885984291) (lf 120410416455883) (lf 131407411994799) (lf 1187973))) (node (node (node (lf 319495) (lf 16912621692) (lf 319495) (lf 319495)) (lf 7449600047) (lf 1761367) (lf 3416479)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860077) (lf 8523603999) (lf 3391803)) (node (lf 4093878299) (lf 117111747322053) (lf 13355938164705535279146) (lf 3457383)) (node (lf 56627600613411) (lf 14027432139) (lf 1657385143260282928) (lf 14630821978))) (node (node (node (lf 368669) (lf 12482723880) (lf 368669) (lf 368669)) (lf 3959840787) (lf 119311441764553) (lf 3211535)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (lf 8523341883) (lf 1144036915530088606) (lf 3162439)) (node (lf 1302559) (lf 127008023060679) (lf 7315742765) (lf 3391859)) (node (lf 26940786647049) (lf 6375989323) (lf 140754200363224) (lf 10201653272))) (node (node (node (lf 1695889) (lf 15704965226) (lf 1695889) (lf 1695889)) (lf 104465886920854) (lf 190221820583962) (lf 3424537)) (node (lf 10330428900450345582600) (lf 1144019321196232862) (lf 7181459523) (lf 3375445)) (node (lf 14966579355) (lf 128106595147913) (lf 8523735147) (lf 3416479)) (node (lf 102816082649251) (lf 1712209) (lf 140754468831420) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 14228267092) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 22817710148) (lf 17249059068)) (node (node (lf 1812127763) (lf 139651399532616) (lf 1812127763) (lf 1812127763)) (lf 105016045559963) (lf 1135028616763703452) (lf 3424553)) (node (lf 120409073885339) (lf 1630403) (lf 127558852591782) (lf 3490145)) (node (lf 6644129827) (lf 129207314784459) (lf 140203773452463) (lf 1089576))) (node (node (node (lf 1368199) (lf 12215058456) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 188022327394326) (lf 3547567)) (node (node (lf 14295408787) (lf 136354072559706) (lf 14295408787) (lf 14295408787)) (lf 11658900734477227884572) (lf 69825364451407) (lf 3375425)) (node (lf 10478020867438799962132) (lf 1630279) (lf 131407546245291) (lf 3457387)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 811059) (lf 15704563818))) (node (node (node (lf 1417361) (lf 14630469672) (lf 1417361) (lf 1417361)) (lf 12416491669) (lf 119311441666201) (lf 3326223)) (node (lf 118209782145171) (lf 69823216705567) (lf 23623090256) (lf 3375433)) (node (lf 6375612447) (lf 7896134315035445444742) (lf 8389501005) (lf 3252619)) (node (lf 10920724719606218145800) (lf 7449862223) (lf 1153058409375531192) (lf 1491079))) (node (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 8120639513) (lf 122610379350219) (lf 3162395)) (node (lf 7969714099905612644488) (lf 4228259873) (lf 195720318304324) (lf 3490133)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 7449927759) (lf 3539325)) (node (lf 837765199746654370) (lf 663629) (lf 69826438225983) (lf 16644104312))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743953) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020251173) (lf 1761493) (lf 1720444884026638398)) (node (node (lf 139273) (lf 128655343566906) (lf 139273) (lf 139273)) (lf 16711622809) (lf 14967070923) (lf 3490077)) (node (lf 1269787) (lf 1441185969377509408) (lf 61029808136231) (lf 3490135)) (node (lf 270365) (lf 8560262142083443753096) (lf 61030076833871) (lf 3473791))) (node (node (node (lf 1122437) (lf 15435874321) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 14832836821) (lf 3195139)) (node (node (lf 1220755) (lf 136353669906516) (lf 1220755) (lf 1220755)) (lf 855787295844155546) (lf 6376087631) (lf 3195179)) (node (lf 837756402579759250) (lf 46734412128323) (lf 15638249672) (lf 3424613)) (node (lf 1351717) (lf 1053955576194228418) (lf 1144045712428351662) (lf 13422362629))) (node (node (node (lf 79791760533807327459983364) (lf 119856968712216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719401) (lf 14564384919) (lf 3178765)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 139100906021021) (lf 140202699612375) (lf 3522881)) (node (lf 10805813397) (lf 98530627489893313900199942) (lf 130857655943338) (lf 3408241)) (node (lf 819750800901554310) (lf 8707854109071898132676) (lf 25233924152) (lf 17046683653))) (node (node (node (lf 918828892453732484) (lf 17046683688) (lf 918828892453732484) (lf 918828892453732484)) (lf 12617810068) (lf 136903761928345) (lf 3162391)) (node (lf 7896026205551422750854) (lf 140200551866543) (lf 843875) (lf 3539273)) (node (lf 6375858207) (lf 1477224663142154308) (lf 139104127639725) (lf 3473785)) (node (lf 58827831894059) (lf 13893198023) (lf 208915598770236) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 1490961) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1794263) (lf 141304358756543)) (node (node (lf 1187977) (lf 116561655005256) (lf 1187977) (lf 1187977)) (lf 34638710399003) (lf 139103053766869) (lf 3309861)) (node (lf 50031738740763) (lf 5033730115) (lf 1612345298024710182) (lf 3440987)) (node (lf 88521156264080) (lf 58829979607107) (lf 110621361574202983892762670) (lf 1089543))) (node (node (node (lf 1105927) (lf 16643981329) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 121510599237781) (lf 3260675)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 4094124077) (lf 8523604055) (lf 3440943)) (node (lf 1286173) (lf 5704851525) (lf 59930565173291) (lf 3359079)) (node (lf 11611185315) (lf 5436448837) (lf 7315529777) (lf 14362001413))) (node (node (node (lf 368657) (lf 138548666662936) (lf 368657) (lf 368657)) (lf 401449) (lf 14430036119) (lf 3293453)) (node (node (lf 10256524826167014998022) (lf 139653681234026) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1564735) (lf 140202699579551) (lf 3227973)) (node (lf 14832345237) (lf 127007083520195) (lf 7315742765) (lf 3506545)) (node (lf 31338833174565) (lf 6376005711) (lf 141303956185273) (lf 1105937))) (node (node (node (lf 9961593105864873607174) (lf 14362787926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465954168982) (lf 1117012018962432152) (lf 3326231)) (node (lf 10330428900450345598996) (lf 860289795624386718) (lf 7181492323) (lf 3260747)) (node (lf 12819112095) (lf 1477224663142137864) (lf 138554371571884) (lf 3219847)) (node (lf 102815948431523) (lf 16040714439) (lf 141304224653501) (lf 14630469639)))) (node (node (node (node (lf 1597587) (lf 13422362641) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 1794195) (lf 140754602934462)) (node (node (lf 1543675923) (lf 128656283091016) (lf 1543675923) (lf 1543675923)) (lf 11584834534455803985946) (lf 139103053717661) (lf 3227943)) (node (lf 102815008792731) (lf 13624713411) (lf 131407143297191) (lf 3408225)) (node (lf 3422855203) (lf 129206509478091) (lf 140203773485263) (lf 10200743941))) (node (node (node (lf 581639) (lf 17046683665) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 52232641372183) (lf 3449251)) (node (node (lf 10182728842672787832836) (lf 139652339056726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 68723570860061) (lf 52232909938767) (lf 3277117)) (node (lf 2214830101) (lf 918844288368394372) (lf 13355929156955920744490) (lf 3506535)) (node (lf 56628003282983) (lf 13758980293) (lf 1657385143260282928) (lf 15435874309))) (node (node (node (lf 630829) (lf 13422362664) (lf 630829) (lf 630829)) (lf 1378133375235407890) (lf 136903762043093) (lf 3244303)) (node (lf 118208171548823) (lf 8523341871) (lf 1144036915530023070) (lf 3211591)) (node (lf 2214846491) (lf 127007486173379) (lf 1024109) (lf 3424627)) (node (lf 10920724719606218145828) (lf 7449731147) (lf 140754200363192) (lf 327687))) (node (node (node (lf 1302663) (lf 16644489336) (lf 1302663) (lf 1302663)) (lf 1515577) (lf 190221619118106) (lf 3473689)) (node (lf 119307280507029) (lf 1144019320927797406) (lf 7315677253) (lf 3391829)) (node (lf 12819095703) (lf 128107668906181) (lf 7449960527) (lf 3441021)) (node (lf 129204361715875) (lf 5436465225) (lf 140754468700348) (lf 15704342535)))) (node (node (node (node (lf 73733) (lf 14362001425) (lf 73733) (lf 73733)) (lf 15906218149) (lf 22817710100) (lf 17249059064)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 103916399583387) (lf 1135028616763637916) (lf 3457321)) (node (lf 102815008776339) (lf 1663171) (lf 1071984270166769830) (lf 3514795)) (node (lf 11208532131) (lf 129206509461699) (lf 1144045712696983758) (lf 1490949))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 10537345173) (lf 138553095848026) (lf 10537345173) (lf 10537345173)) (lf 12685107373) (lf 69825364451359) (lf 3408193)) (node (lf 10805813403) (lf 56630151028807) (lf 130857723322570) (lf 3285391)) (node (lf 100617059360931) (lf 15906513101) (lf 24831082546) (lf 16643981317))) (node (node (node (lf 1679505) (lf 15435874344) (lf 1679505) (lf 1679505)) (lf 12684927125) (lf 136903762043033) (lf 3178773)) (node (lf 118209782210711) (lf 11732696719070832476190) (lf 23623090208) (lf 3408201)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 8389500973) (lf 3375481)) (node (lf 10920724719606218129416) (lf 14027448523) (lf 2072701) (lf 12482723847))) (node (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 66524279021593) (lf 122610379350171) (lf 3195163)) (node (lf 7969822190145161576596) (lf 11806195463340117327904) (lf 195720318304292) (lf 3359063)) (node (lf 1318945) (lf 7969930299079227113608) (lf 7449927727) (lf 3359103)) (node (lf 1053937981860438178) (lf 663625) (lf 210015244632158) (lf 16912449543))))) (node (node (node (node (node (lf 1204357) (lf 10201735192) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 1794261) (lf 1720444884026638398)) (node (node (lf 270353) (lf 136351925076026) (lf 270353) (lf 270353)) (lf 136351858475160) (lf 14967070875) (lf 3359007)) (node (lf 50029859676187) (lf 1441184869865881632) (lf 1612349146651181126) (lf 3539287)) (node (lf 270361) (lf 1663051) (lf 69826438324271) (lf 3506559))) (node (node (node (lf 1220741) (lf 15436226662) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 14564368533) (lf 3219847)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 103366643761306) (lf 8523604059) (lf 3244331)) (node (lf 981871590655615122) (lf 5704818755) (lf 16644907208) (lf 3457381)) (node (lf 2751766563) (lf 1679437) (lf 7449976913) (lf 13422862408))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (lf 401455) (lf 122610110881991) (lf 3195149)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 16980091053) (lf 140202699612367) (lf 3547567)) (node (lf 12684894365) (lf 98531217785703672605851654) (lf 1941613) (lf 3441009)) (node (lf 1035923583015338118) (lf 1695823) (lf 25233924152) (lf 17046741118))) (node (node (node (lf 253969) (lf 12483739706) (lf 253969) (lf 253969)) (lf 105015777091751) (lf 1117012018962530504) (lf 3211543)) (node (lf 1253401) (lf 140200551866527) (lf 876643) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 12101424440460528091144) (lf 138554371817676) (lf 3506553)) (node (lf 58827831861283) (lf 14966972619) (lf 208915598770236) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 1491089) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 1761475) (lf 140203773386943)) (node (node (lf 1319057) (lf 117661166649416) (lf 1319057) (lf 1319057)) (lf 33539064487979) (lf 139103053766861) (lf 3326245)) (node (lf 50031738707987) (lf 5033746499) (lf 131407277777095) (lf 3490139)) (node (lf 1335331) (lf 12175256455500821782594) (lf 140203773485287) (lf 1187845))) (node (node (node (lf 73735) (lf 16644186232) (lf 73735) (lf 73735)) (lf 4228243495) (lf 121510330671253) (lf 3326211)) (node (node (lf 46730922074131) (lf 128657222615126) (lf 46730922074131) (lf 46730922074131)) (lf 4094124061) (lf 6376054815) (lf 3457327)) (node (lf 2214830107) (lf 5704884293) (lf 13355938164705535475786) (lf 3408231)) (node (lf 94569074278532) (lf 7315529805) (lf 202317522370640) (lf 14362386518))) (node (node (node (lf 630801) (lf 139648178307096) (lf 630801) (lf 630801)) (lf 11879678096) (lf 122609976533143) (lf 3326221)) (node (node (lf 10256777031044682629126) (lf 138555109113976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228341807) (lf 1144036915530088654) (lf 3293509)) (node (lf 14832607389) (lf 118211393167559) (lf 8389501035) (lf 3539313)) (node (lf 22542605918217) (lf 7449747535) (lf 141303956054201) (lf 1187975))) (node (node (node (lf 1302673) (lf 14631223386) (lf 1302673) (lf 1302673)) (lf 101167352037526) (lf 1794139) (lf 3375385)) (node (lf 10330428896601853558792) (lf 1144019321196298414) (lf 6913024067) (lf 3293515)) (node (lf 10671579287) (lf 128106595147973) (lf 1957999) (lf 3375485)) (node (lf 129204227498147) (lf 16040845519) (lf 141304224522429) (lf 14630838362)))) (node (node (node (node (lf 1597603) (lf 13422960712) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 981902380739608722) (lf 140203706269886)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (lf 11584825526706189451290) (lf 1135028616763703500) (lf 3309863)) (node (lf 120407194837147) (lf 1614019) (lf 130857454854342) (lf 3440993)) (node (lf 3422871587) (lf 120410282221763) (lf 140203773485231) (lf 10201636888))) (node (node (node (lf 1122439) (lf 17046839422) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 188022797295686) (lf 3482023)) (node (node (lf 10268876947) (lf 126458467762266) (lf 10268876947) (lf 10268876947)) (lf 8389107757) (lf 69825364451415) (lf 3277119)) (node (lf 4093911069) (lf 954873085387358340) (lf 13355938164155175485482) (lf 3359083)) (node (lf 56628003266595) (lf 14832738507) (lf 202317522141232) (lf 15436128358))) (node (node (node (lf 9887797121271134814212) (lf 14227767336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685090981) (lf 119311441764505) (lf 3260687)) (node (lf 118209782161559) (lf 8523341855) (lf 1144036915261587614) (lf 3227975)) (node (lf 2214846487) (lf 127008023044291) (lf 893005) (lf 3473779)) (node (lf 10920688686960707141640) (lf 6375989319) (lf 140754200232120) (lf 1105960))) (node (node (node (lf 1433735) (lf 16912924796) (lf 1433735) (lf 1433735)) (lf 3825541145) (lf 1558297154224209946) (lf 3490073)) (node (lf 119309428007061) (lf 4228358193) (lf 6644342821) (lf 3424597)) (node (lf 14966579351) (lf 128106595131529) (lf 7449960495) (lf 3473789)) (node (lf 129205167055019) (lf 663631) (lf 139104060407996) (lf 15704580202)))) (node (node (node (node (lf 172037) (lf 14362484822) (lf 172037) (lf 172037)) (lf 15906349229) (lf 186922681532436) (lf 17249042680)) (node (node (lf 3422773267) (lf 119860995244116) (lf 3422773267) (lf 3422773267)) (lf 105015911211163) (lf 1135028616360984732) (lf 3506473)) (node (lf 120407194820755) (lf 1613893) (lf 130857387475110) (lf 3539297)) (node (lf 11476967587) (lf 129207314800843) (lf 1144045712696983726) (lf 1491077))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 1540282755446259734) (lf 3178761)) (node (node (lf 14295441557) (lf 139652607492186) (lf 14295441557) (lf 14295441557)) (lf 12685107357) (lf 69825364418639) (lf 3440961)) (node (lf 10537361557) (lf 56630687899719) (lf 130857723322538) (lf 3309935)) (node (lf 127005338427555) (lf 14832738501) (lf 2039929) (lf 16644087928))) (node (node (node (lf 1417373) (lf 15704342568) (lf 1417373) (lf 1417373)) (lf 12617973924) (lf 136903762026697) (lf 3195157)) (node (lf 6715326495144419672198) (lf 105015911309487) (lf 193520355377184) (lf 3424585)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 8389501005) (lf 3408249)) (node (lf 1400875) (lf 14027448519) (lf 25502392428) (lf 12483354682))) (node (node (node (lf 1695919) (lf 117660227125306) (lf 1695919) (lf 1695919)) (lf 12416639129) (lf 14832853195) (lf 3244315)) (node (lf 7969822186296669536392) (lf 1441185969646010416) (lf 195719646969892) (lf 3408215)) (node (lf 270367) (lf 8560226109437932765320) (lf 8523735119) (lf 3383707)) (node (lf 1053944579064430763) (lf 114912858317001) (lf 210015244632126) (lf 16912539772))))) (node (node (node (node (node (lf 1335429) (lf 327697) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1745091) (lf 141304358887647)) (node (node (lf 401425) (lf 138550948364346) (lf 401425) (lf 401425)) (lf 1531963) (lf 14698504347) (lf 3178789)) (node (lf 50031738724379) (lf 1597507) (lf 1612349146651181094) (lf 3359067)) (node (lf 88521290514576) (lf 58829979623499) (lf 69826438291535) (lf 3539327))) (node (node (node (lf 1351813) (lf 15704342545) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 14832803989) (lf 3227907)) (node (node (lf 1237139) (lf 139652204838996) (lf 1237139) (lf 1237139)) (lf 104466155389082) (lf 6376087583) (lf 3309867)) (node (lf 981886983818403986) (lf 46734412161093) (lf 1925227) (lf 3506533)) (node (lf 3020234789) (lf 5167996997) (lf 7449976881) (lf 14227767301))) (node (node (node (lf 900799099506311300) (lf 128653061865496) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288703017) (lf 14967038151) (lf 3244301)) (node (node (lf 47830836387863) (lf 136355146301546) (lf 47830836387863) (lf 47830836387863)) (lf 16980091037) (lf 140202699612319) (lf 3178821)) (node (lf 14832378013) (lf 98531217821735768159698950) (lf 893035) (lf 3457393)) (node (lf 1035927981531652230) (lf 5436465227) (lf 25233924152) (lf 139271))) (node (node (node (lf 385041) (lf 13423263816) (lf 385041) (lf 385041)) (lf 101717107859607) (lf 977398781112287384) (lf 3227927)) (node (lf 18143619768341) (lf 140200551833775) (lf 811075) (lf 3195211)) (node (lf 10805829787) (lf 1477220814650114056) (lf 138554371817644) (lf 3539321)) (node (lf 10994520702001000833058) (lf 16040714443) (lf 208915598770236) (lf 14362001415)))) (node (node (node (node (lf 1597575) (lf 12482723857) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651620) (lf 1761427) (lf 140754603065566)) (node (node (lf 1450129) (lf 119860189937736) (lf 1450129) (lf 1450129)) (lf 34638576115755) (lf 139103053766813) (lf 3162407)) (node (lf 10404224882845128286226) (lf 6644392003) (lf 131407277777063) (lf 3318163)) (node (lf 2617548835) (lf 12175328513094859710530) (lf 131407411994831) (lf 1089553))) (node (node (node (lf 188423) (lf 16912449553) (lf 188423) (lf 188423)) (lf 7449468967) (lf 990910679573102740) (lf 3350935)) (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (lf 8389107771) (lf 8523604047) (lf 3227955)) (node (lf 1946378261) (lf 97926090784102505085681668) (lf 13355938164705535475754) (lf 3424615)) (node (lf 1368103) (lf 7315497029) (lf 202317522370608) (lf 14630469637))) (node (node (node (lf 368645) (lf 1490984) (lf 368645) (lf 368645)) (lf 3959840803) (lf 999917878962077846) (lf 3162383)) (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 4228341791) (lf 1004422578034032798) (lf 3342661)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 7315742797) (lf 3359091)) (node (lf 31338833174537) (lf 5302214727) (lf 136904835801273) (lf 10200743943))) (node (node (node (lf 1433745) (lf 15436529766) (lf 1433745) (lf 1433745)) (lf 855785096552431766) (lf 190221820584010) (lf 3408153)) (node (lf 10330428900450345598984) (lf 1144019321196298398) (lf 6913024035) (lf 3342667)) (node (lf 12819095707) (lf 128107668906183) (lf 7449960551) (lf 3391869)) (node (lf 129205167038635) (lf 8781650092566125297862) (lf 140754468831452) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 14227767313) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 1744981) (lf 141304359002361)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 105016045559979) (lf 995415378645057692) (lf 3408169)) (node (lf 102814874558611) (lf 13624729795) (lf 130857454854310) (lf 3473761)) (node (lf 3422904355) (lf 129206375243971) (lf 140203773452495) (lf 327685))) (node (node (node (lf 1237127) (lf 10200875032) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 188022797295638) (lf 3514795)) (node (node (lf 10537312403) (lf 128657491050586) (lf 10537312403) (lf 10537312403)) (lf 8389107741) (lf 52232909938719) (lf 3350935)) (node (lf 4093878293) (lf 954875284410613892) (lf 131407546245323) (lf 3391851)) (node (lf 10846892702916925472774) (lf 15906480331) (lf 202317387923504) (lf 15704342533))) (node (node (node (lf 1286289) (lf 14362001448) (lf 1286289) (lf 1286289)) (lf 12685090965) (lf 136903762043081) (lf 3293455)) (node (lf 100615985488019) (lf 69823216705583) (lf 6376005665) (lf 3342663)) (node (lf 4228128799) (lf 127008023109831) (lf 892973) (lf 3506547)) (node (lf 10920724715757726105608) (lf 7449731143) (lf 136904768684216) (lf 1490951))) (node (node (node (lf 1695879) (lf 17047142526) (lf 1695879) (lf 1695879)) (lf 8120639529) (lf 14967087323) (lf 3522841)) (node (lf 6789122479188201341064) (lf 4228358177) (lf 7315431461) (lf 3473749)) (node (lf 14966841503) (lf 128107132035209) (lf 8523735143) (lf 3506557)) (node (lf 129205167022243) (lf 5436448841) (lf 2089087) (lf 16643981319)))) (node (node (node (node (lf 303109) (lf 14630469649) (lf 303109) (lf 303109)) (lf 1433647) (lf 186922681532436) (lf 3162371)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 104466222637226) (lf 1826911) (lf 3522857)) (node (lf 120409073901723) (lf 46734143692867) (lf 136904835915977) (lf 3375461)) (node (lf 11476983971) (lf 129207314768067) (lf 1076488969238724782) (lf 12482723845))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 14967054551) (lf 3211529)) (node (node (lf 14295474325) (lf 128658296356966) (lf 14295474325) (lf 14295474325)) (lf 16980091067) (lf 69825364418591) (lf 3473729)) (node (lf 12684861595) (lf 56630687883331) (lf 1071986469458493610) (lf 3342703)) (node (lf 127005875298467) (lf 15906480325) (lf 3080313) (lf 16912449541))) (node (node (node (lf 1679517) (lf 16643981352) (lf 1679517) (lf 1679517)) (lf 12617973908) (lf 119311307448473) (lf 3277077)) (node (lf 7895918115861830975622) (lf 105015911309471) (lf 193520355377184) (lf 3457353)) (node (lf 4228112407) (lf 1646665) (lf 8389500973) (lf 3424633)) (node (lf 32438747504683) (lf 14966989007) (lf 208915598770236) (lf 13422362631))) (node (node (node (lf 927837191354318982) (lf 119859250413626) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622839) (lf 14832853147) (lf 3277083)) (node (lf 7969822190145161576584) (lf 1441185969646010400) (lf 195720318058532) (lf 3424599)) (node (lf 2214830105) (lf 8560262138234951729288) (lf 8523735087) (lf 3408255)) (node (lf 1417261) (lf 114912791199888) (lf 210015244501054) (lf 17046683655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213a469c27304b9 0x2f413048d584ee 0x1034207801691af 0x236e189853a91b3) (w 0x17043a7877d0eb5 0x18cc3b948dd8b76 0x1aa470c5dd11bf 0x1dac32848e38ca2)) (q (w 0x2396001806b0c46 0x239e2b1856100c5 0x16fa474c72b0a09 0x1bec475c63b0eb6) (w 0x23be0d184fa91db 0x187c478c7690c85 0x1502479c00300aa 0x187c00148f5873e))) (q (q (w 0x23de2b785068c3f 0x191602a86250c89 0xedc03146518ca2 0x23e629e8543043a) (w 0x18a47dc2c311cd 0x104400b48fd891a 0x18ec47448ff8826 0x240631d86f091d3)) (q (w 0x240e31886f30835 0x106c480c9010df5 0x18d43924905886e 0x2426055841a920f) (w 0x1d72485c7490e61 0x17ba486c7210ee2 0xa0406f490f876e 0xa9a488c27104d2)))) (q (q (q (w 0x8fc03f491383e2 0x1cd63be8734922b 0x153429649178eda 0x151c297491989ca) (w 0x7dc2a1491b89ca 0x16641f5807e923b 0x24561f58914923f 0x248637287690d8d)) (q (w 0xa491c22103cd 0x1896312862309ce 0x1502487c3b5121d 0x53424d83b50782) (w 0xa0c2f6825e876b 0x138c27d4925817a 0x24a619584fc924f 0x1462495c77d0e55))) (q (q (w 0x9fc136492d8a3e 0x24c61a08434925f 0x1d6436a49338966 0x1e0249ac6530dab) (w 0x24e637f89378ec2 0xd0421a83d90a09 0x18d43b185c69277 0x1b8631b86e0927b)) (q (w 0x24f60ed893d0d35 0x18ec49fc75b0b8d 0x1a4e3ac86929283 0x13f24a1c7490ec5) (w 0x18c4390894589c6 0x8400f85c50eba 0x252619d8504928f 0x252e3af87610e89))))) (q (q (q (q (w 0x14144a6c92b0eb5 0x25463be877a929f 0x171c2fe89538eb6 0x254436c49558aee) (w 0xfec2bb836b0bfa 0x25663b886f292af 0x1d2437b495b8db6 0x257e20e895d8e4a)) (q (w 0x1d3e31d874f0b75 0x170a4b0c6370df1 0x1d742e1496392a6 0x145a4b2c6f30c62) (w 0x250c34d49678ada 0x25a625285fe9287 0x25ae010801d0839 0x175a4b6c4530ba9))) (q (q (w 0x1dc43b7496f88a6 0x1e5a4b9c75d12e3 0x18d434d41d783ae 0x25de15785e092eb) (w 0x16ba4bcc27f04d5 0x25ee3bd863b0e82 0x17ea4bec2bf0541 0x17fa4bfc43507ae)) (q (w 0x249a4c0c5c312a6 0x1dac33d49838aa6 0x18cc3af85c08cf7 0x1d8435e49858d7a) (w 0x1da433c49878ebe 0x2626319875e8cf3 0x19d24c5c9370bf9 0x3c43b2898d8e36)))) (q (q (q (w 0x1dc4390498f8b86 0xdaa4c9c6db1323 0x8400d899587f6 0x258e4b185fa932f) (w 0x266631b87650b85 0x266e00f801b03ad 0x17524cec3cd0bf5 0x129426d499f84fe)) (q (w 0x178431b87769343 0x18cc38a46f98df2 0x269611d807e9347 0x263a4d3c9510e21) (w 0x1dea4c7c01d0036 0x9e44c749a991d6 0x26ae1a88514931f 0x183a4c7c185131d))) (q (q (w 0x26be26489ad8b2e 0x17fa4d8c9910d2d 0xb8415049b38956 0x24bc0d781d6936b) (w 0x18d434d801f0036 0x7400d80f10ce6 0x19ce19e843483af 0x1a6e27185770a0d)) (q (w 0x142a4dbc96b0f4d 0x138c28249b989c6 0x136a4dec5771377 0x237c37a49bf8942) (w 0x270e13a87969383 0x2716010801f1289 0x23624e3c95f1251 0xbc246cc7b3037e)))))) (q (q (q (q (q (w 0x1c7a4e4c1770476 0x1d8434c49cb92a2 0x27362c385fa8d33 0x271234fc6390d3d) (w 0x9fc2eb49b19362 0x27462a985dc939f 0x274e37a86330ee6 0x265a4eac9790f35)) (q (w 0xb2c4ea49978db6 0x8400d895693ab 0x1bcc3b8871292af 0x276613985d493af) (w 0x1eca4c9c99306d5 0x128423849db938a 0x30c0c281d693bb 0x1df436c41d78f36))) (q (q (w 0xfec26f49df8e56 0x75e4e181d693c3 0x270e18185a909bd 0x18be035862f0cb1) (w 0x1eea32cc3cb1339 0x177a0ebc1d7131e 0xcf4282498f8aa6 0x1ad24f1c4eb133b)) (q (w 0x1eca35ac6550e76 0x266e28f899b1362 0x266c3d1895711b1 0x25e449782cb035e) (w 0x30c3c480190f36 0x1e4c141845b0bae 0x76a46cc7ab03ae 0x274c4b549578496)))) (q (q (q (w 0x185c20187bf0f4e 0x116c2ea88d90f86 0x1eac0eb87930506 0xd9421984d891b3) (w 0x1bcc31886db0e26 0x1e9c3d1896b07f6 0x6c2eb846108c6 0x75c3c982830042)) (q (w 0x10bc1ba804686cb 0x186405e892501fa 0x18ec378896b0f4e 0x1e2400c89b30ef6) (w 0x1e4c14180c30f1a 0x27542fb85c903ae 0x249646c83650186 0x3fc07e8143030d))) (q (q (w 0xba40d7899b008e 0x1f0c3cd8979125e 0x641b285c9124a 0xa0c061878d0f12) (w 0x236646c81d70f26 0x25ac3798631132d 0x118423187a70f46 0xa0c46c85d5124b)) (q (w 0x1bea46cc1d70f26 0x1d8437f49978efa 0x26c649c84349337 0x1eea4eac4ab1366) (w 0xd943d548d991b2 0x75c3c985d708b6 0x279628f89da86cb 0x11c07e80bd136d))))) (q (q (q (q (w 0x18c4379872113ca 0x1e5c12581d50d2e 0x643cd892f035e 0x1e343c4801f0036) (w 0x17240eb87930186 0x23643dd827306ca 0x75622d85d68033 0x27621b2c9510ed9)) (q (w 0x640eb8793124a 0x13f200cc7bb11b2 0x1a5e37b86350e4a 0x17523c4c2830ba5) (w 0x92c49e48d98506 0x643cb801f0036 0x24f64ac875c924b 0x14724dbc1bf04d9))) (q (q (w 0x9dc3cb49d9835e 0x1b7e3a486de8f2f 0x16fa4f3c9a90bfd 0x24924f4c6310eba) (w 0x16fa00cc0190f2e 0x5ac1354797921a 0x27ae1a78514924b 0xcda47ec48f11f9)) (q (w 0x6f428c43bd877a 0x66c133826093db 0xc4c1d9833684cf 0x1b963b486e48627) (w 0x23ca300c2d10c01 0x41c086838b070e 0x7840f2847108de 0x27be4ae841883cb)))) (q (q (q (w 0x20524f8c32b09f2 0x27a43b749f386fa 0x27de2a485dd13eb 0x13e44fcc8e10e45) (w 0x106a4fec32b13f7 0x28063bb89ff92c2 0x17724ffc9ff0ec9 0x188430f4a038a9a)) (q (w 0x257e4af84f88c3f 0x13e2115c22b03cd 0x9ec4044a058656 0x2826470875e940f) (w 0x2812505c64300a9 0x6140754a0d8a8e 0x15b40d78506941f 0x284e201881c9423))) (q (q (w 0x1caa50ac8d71009 0x101440c48eb91d6 0x28665018830942f 0x14d429783a90719) (w 0x16b447487408753 0x133a29ac33d07f6 0x183c2f788e98916 0x14b411585329437)) (q (w 0x23c4347422b8616 0xce421c48f180aa 0x287e2ef8830943b 0x2886104820505f9) (w 0x60c328c65100d5 0x188e3b586229447 0x13e2512c2cb04e1 0x28a62728a278a8e))))))) (q (q (q (q (q (q (w 0x2062515c56d0a29 0x115c22988150656 0x28be2f78830945b 0xafc17886170bdd) (w 0x25e450f806f00da 0x10ac05c82a901be 0x1f3413f826104ba 0x972215c46100da)) (q (w 0x10ac4064a1f8552 0x68c02d80590ad2 0x206451684f70ede 0x2c4479442b8656) (w 0x1f243c68081015a 0xcb4192841b1463 0x11742318819100a 0x69c379842b102a))) (q (q (w 0x177a215c809034a 0x28a44144a338a9a 0x28de0558260946b 0x10ac51a4a39883a) (w 0x744078442b8e42 0x18dc35e8675060a 0x171c3af87650c66 0x13e251ac27b030a)) (q (w 0x153e272854f065a 0x28ee1548a371469 0x28d251ec1a304ba 0x28f44164a358552) (w 0x28e251ec8090856 0x115440a88190656 0x68c51e880508b2 0x281440c4a398de6)))) (q (q (q (w 0x28f622c8455102a 0x138251fc2730b8d 0x18a4329806b07e6 0x57c12180cd0cce) (w 0x98c15482ff060a 0x3c407780ab0126 0x9cc3e48081030a 0x1af438a8675007e)) (q (w 0x1d7c3b286330c6e 0x20b42288815147e 0x18a6402881d1012 0x188407786630199) (w 0xc1432182cf03a2 0x20440c2805505fe 0x28d415f80ad0162 0x1af433a82630552))) (q (q (w 0x1d7c3b286330c6e 0x1f243c68081147e 0x20642a7880504e6 0x69c40e8a390c52) (w 0x10ac41688090346 0x302066c8290e42 0x15c3c880cd0146 0x10ac40e8a390c52)) (q (w 0x1dbc4148a190346 0x206427b8418819b 0x20740668455147a 0x1c84379882909ca) (w 0x188613e880c819b 0x11a420d80ab04c2 0x1bcc40c84310346 0x20b2066c42b019a))))) (q (q (q (q (w 0x235c402842b1476 0x9740d18809019a 0x109406646298346 0x18de19484f8819b) (w 0x3360d180cd04c5 0xc12321c0bd04c5 0x1af40c286638496 0x9cc2e2875f0c66)) (q (w 0x33431088050552 0x2024215882d0c52 0x10ae2c08506819b 0x16da314c9e90199) (w 0xfec2d6466787f6 0x235e13f825c8ceb 0x179446fc8df0e45 0x205422b881c93d3))) (q (q (w 0x16b42fd83fb0956 0x265250cc5470ae2 0x9fc4064995807e 0x28e6314882d146b) (w 0x98251dc1851009 0x9d40784a3d8346 0x3c40e882fa947f 0x9ac165818504ea)) (q (w 0x30c12e880d0552 0x2ac0d18275141e 0x289a520c809147a 0x107437b86350e4a) (w 0x118c40c88150656 0x2ac520880508c2 0x179251ec4e5147a 0x28e451e45e59382)))) (q (q (q (w 0x19bc35d8629105a 0x33641480cd0c62 0x17ea2f2c5e50835 0x1c8c27d466f8956) (w 0x28e63b989c18c66 0x20d451ec5710cdd 0x286441a4a418c2e 0x18ec38f84fa9433)) (q (w 0x18e43614a438ef6 0x291613c85c48c73 0xb44523c18505fd 0x292e20d88189493) (w 0x13ea526c2d112d1 0x269c3004a4f89ca 0x18c439084fa94a3 0x2782529c5c30eba))) (q (q (w 0x290c2fd4a55830a 0x6fc28c4a578ae2 0x296e0df851c94b3 0x13ea52ec79709f5) (w 0x1394066883113f2 0x1bd420d4a5f9052 0x28042ee4a618c66 0x27fe4ff85be9403)) (q (w 0x298e272832b138d 0x286a532c56d0c1d 0x297c2d68a410ada 0x151c218807100da) (w 0x1dec3a18a191052 0x1c7c390863b0c62 0x15a42a383fb09f6 0x2064272805b00b2)))))) (q (q (q (q (q (w 0x205441480cd14c6 0x13942a38a569433 0x290619c837c9437 0x17ea52bc4130245) (w 0x15b42824a638ae2 0x18d437b841a94cf 0x13942a384fb0e4a 0x117440c80cd1052)) (q (w 0x153452f4a199432 0x11dc3074a5f9062 0xcac40a851f0b3e 0x15c20b8419092e) (w 0x1724038806f00b6 0x18d639286350dee 0xfec534c4a109b1 0x122c40a882114d7))) (q (q (w 0x1c4c31a881908ba 0x15a42f787210c62 0x18d62e4805900b6 0x13ea536c32b0831) (w 0x20a427286350a8e 0x297c4144635819a 0x12ac50d46358c6a 0x20a431a88351437)) (q (w 0x33450d4635819a 0x16ba50dc8351052 0x29be4048a5f8496 0x10dc4ccc9990e05) (w 0x1f3405380de94e3 0xe0440a4a7380da 0x29de054812494eb 0x97a53cc06d00ae)))) (q (q (q (w 0x259420d4a7b8156 0x29f64cb875a92cb 0x16c02b8477092d 0x38c13e810088ef) (w 0x22c03687cd01be 0x61426d4a7f811a 0x136a541c7131503 0x2a1637d863b0e22)) (q (w 0x1782543c24b03b1 0x268c3af4a898552 0x170c545c4db1347 0x2a3e13c8a8d830a) (w 0x9cc548c0ab12c9 0x9e407f88049527 0x2a56046808b04e6 0x240621a89010831))) (q (q (w 0x29ea54bc33d0656 0x1dc43a84a7b8552 0x267c4064a998dfa 0x2a763b0872e9537) (w 0xfec26c4a9f8f02 0xa0c54088049543 0x2a9622b85d69547 0xd4428f84570701)) (q (w 0x16fa553c0910116 0x1aa554caa11346 0x1bcc5364935926a 0x1e042fd4aab8c62) (w 0x17ea319c72f0c66 0xa844084aad8aee 0x2ac64d485fa955f 0x125a559c45b11b1))))) (q (q (q (q (w 0xc741bd4ab58816 0x2ae62018476956f 0x136a55dc0bd0509 0x2f40804abd85ee) (w 0x2b0605e80f8957f 0x2b0e2b784eb0a09 0x354562c28101fd 0x1c4a563c08d0116)) (q (w 0x2b2e2f08ac992e2 0x30c4bc4acd89b6 0x2ac2568c2cb159f 0xd942fd4ad38aee) (w 0x2aba56bc5dd15ab 0x2b662f082a9055e 0x1dec31d876d13a1 0x2b6e3be87408c77))) (q (q (w 0x24ac3b64add8ef6 0x28262a98a089257 0x1b426a4adf8b82 0x23a2570cab900e2) (w 0x2ae423b807100da 0x18c43b785dc91d3 0x2b964cb871095c7 0x2b66318876f15b1)) (q (w 0x23a4573c9d11061 0x33c05e8a7e95d3 0x9e454a880d100a 0x16c02b849a94ff) (w 0x201422f8a7e95d7 0x2aa454785c3102a 0x1d7455c8477093e 0x29fe574876f0c62)))) (q (q (q (w 0x2362574c0c3086d 0x61440a880508ba 0x1c4c26c84db07f6 0x11dc24f876f0c62) (w 0x20c44e88a7f105a 0xa0c55f463191d2 0x61440a880508ba 0x22c26c84db07f6)) (q (w 0x118455f476f811a 0x2bb6046808b0506 0x20c43b78ad90e25 0x18c430584cf08f6) (w 0x2ae424f807100da 0x29fc41688e915c2 0x154c27c447788ee 0x18c64b985e688f7))) (q (q (w 0x20523b7c9170a5d 0x101424e48e986f6 0x15c24d805b00ae 0x1c6c38c449b80b6) (w 0x268e4d185c6922f 0x2a024d3c9a709b5 0x1d7c2df4a7f894a 0x1d8438a8a7e9573)) (q (w 0x1c545404a7f9572 0x2b662508a809573 0xfec570c18509c1 0x1d24398850495df) (w 0x2bce21a870115e3 0x268c5504af5867a 0x16c21184969347 0x253c2df442380ae)))))))) (q (q (q (q (q (q (q (w 0x2bde19e8438929f 0x1aa57cca090b7d 0x18a452746538ca6 0x1d72314c8290a8e) (w 0x1052555c5bf1556 0x17ea57dc011002a 0x2bf62bb833d1362 0x20a40668547149d)) (q (w 0xcf44dd4aff8b1a 0x15b457f88251603 0xb442fe4aff8c1e 0x16fc49e84189607) (w 0x2c163a48746927b 0xa82583c3390869 0xb2c168881114f2 0xb2c1688aae94f3))) (q (q (w 0x9d40d68a14955f 0x147c1ac8809002a 0x1e443e680710bae 0x26f250ac27300b2) (w 0x285441285770c66 0x9d44024a158672 0xdec21681011012 0x9cc048808d0116)) (q (w 0x26cc0818aae9613 0x1c6c384878508e2 0x2c2e38987190ee2 0x2c2440a83fb09b2) (w 0x108c201881d142a 0x185c41a84a50bda 0x2c2a50acaeb1042 0x29e44d94b09894a)))) (q (q (q (w 0x172c0808a3a94f3 0x10b4404824b0606 0x234045837b0702 0x2a8440a8b070122) (w 0x1ae42388103155e 0x1dc43be86ff0e12 0x1e043bf877b0ec2 0x17b42118b0914f2)) (q (w 0x208430b8835094a 0x10b65098a1515d6 0x136a50ac24b1011 0x1b0e36186c50e3a) (w 0x16ec2fd89370ea5 0x1afa49bc4e30aee 0x10b454d4a3b960a 0x2504395442d8846))) (q (q (w 0x29e648587009283 0x201421b80c31581 0x1d843be8ab90df6 0x12842df875f0eb6) (w 0x2084211808d0116 0x125c509842d105a 0x17f2211c05700b6 0xcac1b1442d8596)) (q (w 0x108255cc3fb155f 0x163430744218656 0x2bae2d483029583 0x20d42718a670c1d) (w 0x3544064a67937a 0x102c40e4b07900a 0x4d426d4b098846 0x1b763b086dc9617))))) (q (q (q (q (w 0x1e0a586c24b0605 0x1d843384af195e2 0xbac3098a1a961f 0x1bc036827f057e) (w 0x16402d85690be2 0x2c2431a84770ba6 0x17ec19c89b09437 0x168425585710a2a)) (q (w 0x1c450d8617106a 0x2c2431a882900de 0x1c6c3c285fa8c6b 0x1d8439149b18e06) (w 0x18d631a849a9437 0x10d4550833914e9 0x1d843be86ff0e22 0x12ac2fd87810ef6))) (q (q (w 0x174430b88350ae2 0x126c58480910116 0x285a31ac8290c6a 0x1d8439184f90656) (w 0x20c421185dd0ee6 0x206250bc54709ca 0x151c50b848b13e2 0x18d428f881509ca)) (q (w 0x2a8231ac4231052 0x2b0250bc8350956 0x1c4c50b8a758c2e 0xcac20c86f30ee2) (w 0x108c23b848b1032 0x147c40a86351612 0x2c465718742942f 0x285c24d4b138b5a)))) (q (q (q (w 0x106447086f4942f 0x1bd258ac32b11c3 0x154c58a4b178ec2 0x2a8419c89f2962b) (w 0x1df437f8711086a 0x22c3c0877b0ec2 0x6fc48849f38122 0x27cc2ff880d0596)) (q (w 0x10c403688350956 0xcdc2098b09142e 0x23fc245805b0822 0x108c24d87910f9a) (w 0x18d423b849b14ea 0x15dc30788348c6b 0xcf447448ff8ada 0x23a6048808b0672))) (q (q (w 0x183a488c24b0b6d 0x39c20d49f38c2e 0x30c07b8804942f 0x136c55180ab01ce) (w 0x1bfc388841b086e 0x1dec3b0877d0dea 0x1bd6046808b0f02 0x20d425585770bf6)) (q (w 0x126c211848b1032 0x1dee5848635104a 0x61417f82751011 0x1c8c30b8afe94eb) (w 0x126c30b8a669547 0x299e23b8635104a 0x734518855709f5 0x283c28380ef0362)))))) (q (q (q (q (q (w 0x2024271832d04ea 0x1c8c533833f0866 0x118c40281850ce2 0x185c47f8aa3102a) (w 0x209424588190ef6 0x126c23b8b090c6a 0x122c40c84190846 0x29d20e6c4230936)) (q (w 0xdf440285cf14f6 0xcf418e881508c6 0x141420c841b0672 0x24404586bd09c6) (w 0x9740d189268867 0x17c42a2867184fe 0x1c6c3608a750552 0x61440684db0e32))) (q (q (w 0xcf440a8463100a 0x1c8c37f81cd086a 0x122c40c84330ec2 0x18d441288ff1612) (w 0x185c23b86130596 0x736211849b0ef6 0xaa42f8854514dd 0x2054231880514ea)) (q (w 0x1d0c3928aff0867 0x1bdc3b887490d76 0x23fc58481cd0de6 0x184c1658635104a) (w 0x126c3bd861708ee 0x1bfe0d1825c839b 0x1ae420c832b0865 0x1dc43be86f30e82)))) (q (q (q (w 0x20640e6872d0e56 0x18d441288ff0916 0x108c23b86130596 0x73624d877b0c2e) (w 0xcac1b1895b0831 0x2a6a219c3fb067a 0x17a454d47198c2e 0x298c19b882911b6)) (q (w 0x15dc57986f511d2 0x1c6441a85a30956 0x1bc3c8807100b6 0x108c24d848b1032) (w 0x209427181cd1612 0xb8413841cd8c6a 0xdec208835c8c6b 0x24f418e832b102a))) (q (q (w 0x24404587cd00e2 0x10e237ac5010862 0x1bd440c47198186 0x1a5e34b84188deb) (w 0x1c8e3b5865d0165 0x16da392c5010a41 0x18523bdc5570492 0x1c941be48ff8596)) (q (w 0x24f40458091063a 0x20b437a84650672 0x108c24584311032 0x19a2392cb09039a) (w 0x1ac06586550e76 0x8bc04984ad0cd3 0x24ec2858439086a 0x1cc437d841b0a0a))))) (q (q (q (q (w 0x1dc43a4877d0de6 0x16fc3ae87630eb6 0x1bd423480e50e4a 0x20b43e4808109c6) (w 0x122c40c8431039a 0x14ea37acb090846 0x163430785e908fa 0x73441684770c52)) (q (w 0x1c8c36947258846 0x24c1e48133068a 0x10d421b84d909b6 0x1c8e07287c90f1a) (w 0xdec07c83390e31 0x1c8c25588350e4a 0x1c5437d841b0156 0x1df440a87210de6))) (q (q (w 0xcac19287710ec2 0x1d743af875b063a 0x23404585bf127a 0x20640e6882d0122) (w 0x209458484230916 0x1c661658b0c81f3 0x3a425588350c2a 0x10e421a880901ce)) (q (w 0x1bec19c850d0836 0xdec1c186f30d7a 0x1dc43b0877d102a 0xc74195880508d2) (w 0x3e43ae875f0eb6 0x24404585bf127a 0x2c2424588190862 0x7344168423104a)))) (q (q (q (w 0x126c07cc6f508ee 0x11de30e860e8847 0x126e2dd8a990869 0x22fa327c7690c9d) (w 0xe8a379c4e309ca 0x1fa37ac4890636 0x132c30946fb8ff2 0xe44d2472185d2)) (q (w 0x1dc43a885ba8e47 0x1cc627189f08e4b 0x3023a8c2af1105 0x1d7e130825d0292) (w 0xfec2b785490b59 0x26960bb82f092b7 0x9ac136860b1391 0x24940c34a0f889e))) (q (q (w 0x283c2ea49258286 0x35449280ff06e2 0xf2421a49258502 0x299e25484df141f) (w 0x29be249849100c5 0xa7c15282df14ed 0x262e4c5872e94eb 0x29de2dc8af10bf9)) (q (w 0x1dcc38a8b0b0bc1 0xbbc03c82ec94f7 0x17c02e856885db 0x2a660df827085df) (w 0x1cbe3b0872f0a0d 0x13ec27f84e7065d 0x1b463b486d09537 0x15962b280610acd))))))) (q (q (q (q (q (q (w 0x159e035864f0c79 0xa9c14f813f11f1 0x2a8e4b887428c7b 0x141a578c5af0bbe) (w 0x2b6c3954aff89c6 0x2bc256dc5ad0e57 0x15244504b098aa6 0x2c360fb829e9617)) (q (w 0x17ea58cc4a51561 0x12ac5584b1b8b02 0x2c762b686149563 0xa7a58fc58d0c29) (w 0xd942ef4b218422 0x15b419c85149647 0x2c9e0cf829e964b 0x1b22594c5471141))) (q (q (w 0x7d414f46c98ed6 0x1b2e3ac86ca9657 0xa366c70f0d99 0x1ad403546238c46) (w 0x298c1b28a028d6b 0x2cbe4b886fc965b 0x1c5a598c6df06d1 0x10d23a3c7470e92)) (q (w 0x1c3c3254b33896a 0x12c42ff464b80aa 0x2cde24f8612966b 0x1aa59cc21503f5) (w 0x7bc14f464f8c9e 0x2cf60b882a09677 0x227239bc7710e6d 0x18c42e14b3f896a)))) (q (q (q (w 0x1ce63a487388c63 0x14ea5a0c39d07dd 0x14ea5a1c39d0b1e 0x2b742fe4b45873a) (w 0x2d261ab851c968f 0xc4a5a5c4a51301 0x9c0d643138052 0xcce0148332835b)) (q (w 0x71219bc029066d 0x2340c341c58072 0x38e01b80e2830f 0x71a0e1c0390385) (w 0xdc07041c78072 0x37e01b80de81c3 0x245206ec03701b9 0x80449149158076))) (q (q (w 0x62e046818a9247 0x622022c0350089 0x23c1264189811a 0x30601280c0811f) (w 0x11a126c09107fd 0xa419a4047806a 0xd6e01d835a866b 0xd721acc03b06b1)) (q (w 0x244200435d8076 0xa601483bc87ff 0x2ca1dec45b158d 0x6c02040b3803a) (w 0x10e00d80428083 0xd12197c021065d 0xcc1a343458066 0xd0e0198342868f))))) (q (q (q (q (w 0x6da0dcc0310371 0xbc06541b78062 0x6a600f81a88197 0x278a200c03b123d) (w 0x189c001491f8ade 0x18ae31580028c4f 0x152001c62d0005 0x191c02a462d8c92)) (q (w 0x15632680548c8f 0x1aa324c65500d5 0x1a0409c406b8cae 0x4e634181388c9b) (w 0x83a0b2c68502c9 0x1aac119420f8d52 0x8ce35682328cab 0x16ea129c6af04a5))) (q (q (w 0x1d4c2dd46578eaa 0x16ee3ab85ba8d03 0x8ca107c749041d 0x1c6c38142338e92) (w 0x1a1638d870c8d07 0x19da09cc71b0271 0x1df438346778d8a 0x5963be81648d53)) (q (w 0x1c22355c7710d61 0x1d8434046ad8ee2 0x1a3e3b4868e8d03 0x1972350c7690d41) (w 0x1dac351465d8ed6 0x1abe3b586e68d47 0x1a22320c7590c81 0x1d6431346898eb2)))) (q (q (q (w 0x94e3ac82528c4f 0x18aa358c73b0dd5 0x1cec316462b8e76 0x192639d86488c5b) (w 0x1aa362c70f0dd9 0x1adc330406b8e1e 0x19ae35b866a8cc3 0xa346c6b70d19)) (q (w 0x1adc02a40038d6e 0xde01b801680ab 0x5a03bc077002d 0xd400b402b8056) (w 0xe601c8016806b 0x5a01dc03b002d 0x1d400b407380e6 0x1ade3e5801680eb))) (q (q (w 0x5a373c7cd002d 0x1f7400b46eb8fda 0x1c0e3ea80168ddb 0x5a383c7f1002d) (w 0x1f8400b47098fa2 0x1c3e3fa80168e1b 0x5a38dc801002d 0x1ff400b473b8ff2)) (q (w 0x1d4e3ec80168e93 0x5a3aac7e5002d 0x2c03f40178fd2 0x36006807e8017) (w 0x102007c00f00fd 0xb40214041805a 0x10604180408087 0x112021c0830085)))))) (q (q (q (q (q (w 0x8c02340458046 0xae3c5802a808f 0x1ada011c0230069 0x1e4437340358f1e) (w 0x1ade3d886ea80ff 0x1c0a373c7a10dd9 0x1ed438346eb8f32 0x1c0e3ca87088ddb)) (q (w 0x1c3a383c7a50e19 0x1f1438d47098f72 0x1c3e3de873a8e1b 0x1d4a38dc7c10e91) (w 0x1ea43aa473b8f3a 0x5e3d680168e93 0x1d4e26e87470b6d 0xc123aac1a7124d))) (q (q (w 0x150a3abc18504ea 0x175a3acc53b042a 0x1da622e87618a3e 0x98412f82190359) (w 0x15aa3b8c0b90ed7 0x14723bec53b0eb2 0x48a3c5c03b0072 0xdbc292478f80be)) (q (w 0x1dc21b7c5170a3a 0x36413547718022 0x213c13a88388f23 0x11e04580468f33) (w 0x13523d0c17501bd 0x13323d2c07700e6 0x982266c4d100f6 0x1352268c027004a)))) (q (q (q (w 0xfb42d187a980f2 0xfec01f83688f5b 0x1ed627284f88f63 0x1ee6379854d09f1) (w 0x14b23dec7b51195 0x232c46287c18ade 0x1f2e53188708f8b 0x1ef63de854d1195)) (q (w 0x21943e6c2d10bfd 0x10ae275842a8fa3 0x7e23eac3df07fd 0x1f41f285430eb2) (w 0x1f760de851c8fb3 0x1f8611c823d0341 0x1f961fc83f50ca1 0xe023f4c1f70c79))) (q (q (w 0x14fa1efc3df07d2 0x128445e41e983d2 0x12ac45447ed9166 0x1fb63f687f1894a) (w 0x1976471865d0165 0x1fd644e84a11135 0x1b5a3fcc32d0831 0xcc1e783450006)) (q (w 0x200627184e90ffb 0x83a4f1c2810ba5 0x794297420f8aa2 0x22822a8c6a90e6a) (w 0x138c272889f0b1a 0x2c00686b6958f 0x220a410c821001e 0x138c27288810b1a))))) (q (q (q (q (w 0xa0423185d4969b 0x22404284de969f 0x2d4e28f85d096a3 0xfec1b44b5588ba) (w 0x188c33280ca96af 0x2d6e08688f296b3 0x17525aec0c304d5 0x2d862308b5f8502)) (q (w 0xaac12381e1041d 0x39c26d420f834e 0x2d8e125866681cf 0x2bd25b2c3eb06b1) (w 0x18e43c34b6789d6 0x2dae5728aa096d3 0x13625b6c14d092d 0x275c20c4b6f922e))) (q (q (w 0x2dce1fd889296e3 0x1d5a5bac24b0b69 0x1b443634b778496 0x7640c781b896f3) (w 0x3541354b7b83b6 0x2dfe12582fc96fb 0x1b1a1fbc3f709b1 0x6c44724b818c9e)) (q (w 0x15bc52f4b838366 0x208c3f78650970b 0x2e2622985d0970f 0x260616882771301) (w 0x17c22c2c5850bf9 0xfe42d64b8b91ce 0xfc1b54b8d8aaa 0x3c0058038971f)))) (q (q (q (w 0x2e4e0c184da9723 0x22b25cac46316a5 0x115c5a94b9789ca 0x2e6e19584fe9733) (w 0x203440283bd1039 0x2e763898aa0877b 0x106232cc65909b1 0x8bc0e943238646)) (q (w 0x13944634b9f844e 0x20c04381da9743 0x2e961ce85429747 0x2d7a5d3c8ed086d) (w 0x67c0fc4b5f88b6 0x189c1918a0a9753 0x2ab25d5c64f0ca6 0x12ac21b4bad8956))) (q (q (w 0x18962748624975f 0x188a5d8c6af11c5 0x2c40568a0b0646 0xc8e32788e312ca) (w 0xc9450580af0c45 0x238c4b28419065a 0x2c40784bb38c9e 0x19662578658976b)) (q (w 0x25fa5dbc3d70869 0x147c2ec44bd897a 0x26421b45d988c6 0x6c0eb80ec92ff) (w 0x24c21b40ed803a 0x1ddc48b84da9773 0x2ef6006870e9777 0x17525dfc00d0dd5))))))))) (q (q (q (q (q (q (q (q (w 0x12a44714bc188c2 0x2640884bc382c6 0x1f1c001409982b6 0x4461c786ef00aa) (w 0x291a3e3c577113d 0x25c44bb4bc5855e 0x2f262af85de978f 0x1d525e5c2d11789)) (q (w 0x2d5c3ef4bcd8abe 0xd8a5abc033005a 0x6ec13443d787ae 0x2f460e0851c979f) (w 0x1c425e9c10708e1 0x116c5624bd58d52 0x118c3b04ac581aa 0x2f5e28f89aa8ec3))) (q (q (w 0x3f407f8143030d 0x1c0436f8b5697b3 0x265c36c443b8876 0x1f9604487e497b7) (w 0x2f163bc86391789 0x2f7620184050fd9 0x23125efc3fb10a5 0x13c43134be189c6)) (q (w 0xfe41d785ac89e3 0x13640ac84e0875f 0x2f9631c871c97c7 0x2f9e16682cf11c9) (w 0xd8a5f4c6410c8d 0x6c42834beb867a 0x6941914bed89de 0x9d40c283028647)))) (q (q (q (w 0x106c073843697df 0x2fc658b899b122e 0x266c58b8a17086d 0x2fce2ac85dc942f) (w 0x17f25fac1cb05f9 0xbc21c4bf78ae2 0xcac5144bf98066 0xb5c2bf85fc97f7)) (q (w 0x22404385b497fb 0x300658285ac97ff 0x300e51489cb14c5 0x17ec5318577117d) (w 0x1db4354846e980b 0x30262a985b6980f 0x204a605cc010ee9 0x3036044808306d6))) (q (q (w 0x303e006800f006d 0x238a47bc4eb11ed 0x304e1ea8c1182c6 0x305626485970c29) (w 0x89434d872b0b5d 0x8962bb8553045a 0x154c2d6836113f5 0x304a1b0c57709c6)) (q (w 0x154c5884c138c8a 0x6a21b0c361182f 0xd0a345c64b0d16 0x27ec1ea83090956) (w 0x154c5ff862f0dae 0x17f4112816309c6 0x17ec1ea83610066 0x304a112c5770c76))))) (q (q (q (q (w 0x9fc13443618066 0x154c58882249827 0x177c17a85ae844b 0x1cb454e89710e8a) (w 0x18ec2fe82250a0a 0x8962a984e30aee 0xa7a17ac3a7065d 0x2b7452f4c1985c2)) (q (w 0x5fc1824c1b8c02 0x26443a14c1d856e 0x15c427c8a5f183f 0x8dc59c4c2189ca) (w 0x1702611c2a1054a 0x309e2d68c259296 0x30a61508213054d 0xd72615c72d0a0d))) (q (q (w 0xb1c0314c2d8622 0xd044724c2f858a 0xf741ae4c31867e 0xda261ac3191867) (w 0x29e428549df93be 0xaa41314a798872 0x30e605e825e986f 0xad42f34c3b8506)) (q (w 0x1d3c3b64c3d8abe 0xcb419288f2987f 0x1ddc48b8a809883 0x147428f83589887) (w 0x16343084c458a2e 0x2dae5b58672988f 0x40407e8169030d 0x312e11286ec9893)))) (q (q (q (w 0x61a626c24b03a5 0x34e08080fd01a6 0x2912627c6e10d81 0x61417f86bd1312) (w 0x30c0bd80f698a3 0x1c94279841898a7 0x7d429e44f392b2 0x315e15785de98ab)) (q (w 0x31662be84af0bf5 0x106a62dc1370835 0x317662d82ff0266 0xbf262fc3ab0831) (w 0x2cd2630c303026a 0x127c30a42d985b2 0x1d6a631c2cb166b 0xc2c1c64c658e9e))) (q (q (w 0x18b631686b298cf 0x11c416581030541 0x10e2359c4a50bfe 0x70c28e4a7d94fa) (w 0x31ae2b8891a98d3 0xa9a625c51f1895 0x5a40714c6d8472 0x7d417182a682d3)) (q (w 0x31c611f82f298df 0x1412639c2350a79 0x2fa40204c7587aa 0x31de1fd85b497d3) (w 0x245c5774c798496 0x31f613984d098f7 0x30da63fc2bf04c5 0xbf2012c025004e)))))) (q (q (q (q (q (w 0x23c40db40278446 0x9e116802691e3 0x1aea523c2cb148d 0xbf42ef8c3792e2) (w 0x320e11d81c49903 0x1852642c2e10c29 0x10da643c593098a 0x12d42ff4c898942)) (q (w 0x323617086109917 0x1942647c2450fc9 0x12d421b4c9182fa 0x32562c085fc9927) (w 0x31ce0e2823d18e5 0x9c264bc99b175d 0xadc2f04c9981b6 0x327616586129937))) (q (q (w 0x297a632cc650b7d 0x69c0e94c9f960a 0x12dc21b4247848e 0x1ad416d4ca1818e) (w 0x1ad6250843485b7 0x12d45314ca3867a 0x329e0b680de994b 0x171c3b386390cc5)) (q (w 0x1413f870f0dd6 0x9463e8009000e 0x160c284d10f3a 0x1e52003c59118a9) (w 0x1e74268800504fa 0x260d288f2800b 0x2e7c2834025834e 0x81c32244d18366)))) (q (q (q (w 0x1e565c188e303a6 0x2649387550011 0x9400484d10f29 0x12ac26c44d189c6) (w 0x1e76497873a8f2b 0x315600280370072 0x52c63ec1ad04c5 0x97c05d87029953)) (q (w 0x1c0a655c27304f2 0xb2c13e824b17de 0xdc138826d0dd6 0x18e439d80050072) (w 0x1472656c5c70ece 0x32ac6564caf8b1a 0x1c3c03f88e7058e 0x3042655c00518aa))) (q (q (w 0x5040924c118796 0x32c610881f8995b 0x3142659c13f0245 0x13946324c5184f2) (w 0x32de25a85fa996b 0xcca600cc010ec5 0x23ac48f4cb9877e 0x26664cc843491d7)) (q (w 0x239a47dc00511f5 0x1447c48e7800a 0x18e002806291f3 0x1d7a47ec00511f9) (w 0x1431e475f800a 0x29be0028a6e8c7b 0xea3c5c0050f15 0x1401c403b800a))))) (q (q (q (q (w 0x1de00280768073 0x1ca01bc005006d 0x143d24073800a 0x1d600280748f4b) (w 0x2e423f4c0050fd1 0x145c54b91800a 0x303e0028c0e9717 0x2a32002c005185d)) (q (w 0x1c420288210942 0x2082546c06f00da 0x1c420284350942 0x10d2617c06f00da) (w 0x9243284cbb8612 0x984051875e997b 0xe0c61a837e997f 0x9b40b980de986b))) (q (q (w 0xfe43ca4cc184d2 0x3c00587029987 0x1e82381c805001a 0x1ac433f4cc5814e) (w 0x275c20d46b1871e 0x2e405f8124998f 0x27662b689d89993 0x332e2e0890d1451)) (q (w 0x14541a581bf0075 0x7c27f4ccd8a2e 0x3c39d4ccf8042 0x3346406800d0016) (w 0x334e47382c70be5 0x1894087824f0e49 0x194c471867f0c4e 0x25409782310c92)))) (q (q (q (w 0x11c42ff83d302ba 0x18a1e9c6ad08de 0x1cea324c3c1029a 0x16ba33fc4130822) (w 0x335612585c11296 0x335e23886850f09 0x1cfa66cc2830089 0x874031473f8c5e)) (q (w 0xaec15e806299b7 0x336a66fc25d19bb 0x336e130825d0292 0x302670c1f70a81) (w 0x320c1354ce38026 0x151c2964c8384da 0x339e15f829e99cb 0x14ea674c2af10c9))) (q (q (w 0xe0a675c35d062e 0xcda616c381185a 0x57c3294ced862a 0x102403f4cef8c4e) (w 0x23413e80fe99e3 0x265c21b4cf38116 0x27c0714cf58eb6 0x13e267bc10101fe)) (q (w 0xfec19585ad183e 0x33ee0d18a1e99f3 0x238267ec185134d 0x154c4fd48e18a92) (w 0x34062a684fa99ff 0x13f2681c1210549 0xbf2682c5bf121a 0x15142d385f50552))))))) (q (q (q (q (q (q (w 0x341e10382fc8b4f 0x3426130809f0ebd 0x2c1a685c54714b9 0x145254aca9504f2) (w 0x7e42a14b078a4a 0x343e2b88b029a1b 0xf2e1e583d90b59 0x344620780c104c5)) (q (w 0x255e01f827512ad 0x12f64cb89510979 0x10da5dbc3d9176d 0xa9a25fc0c7097e) (w 0x14ea689c2f3033e 0x9242d74d158a8a 0x91465e4d178ab6 0xc9e1938418997b))) (q (q (w 0x208268ccae30df9 0xd6a68dc4a50816 0x104403f435b862e 0x2d1c52f4d1d8826) (w 0x155c5054b478ae2 0x2fbc5d783bc9a3f 0x266c4bc80c30496 0x17f43c087870c72)) (q (w 0x1bc2fb828705e2 0x1702690c80d00da 0x151452f4d2384ee 0x348440882bf0bea) (w 0x20b43c18b050846 0x17f43c089891a46 0x34860cd81ac9023 0x13945198cfb09f5)))) (q (q (q (w 0x2ebc40e4cfb8a9a 0x9b453a80c30816 0x9740d6819b03ee 0x2b9a53ac05900ae) (w 0x17f43bf89711022 0x268441048119012 0x1bc03680710816 0x349625285fa9343)) (q (w 0x6144d04d279042 0x349a4d0c81d077a 0x19bc693c81d0816 0x34a6037806d00e2) (w 0x245c4d08acf175d 0x34a43c087851336 0x2046408880d0596 0x1b40388ab11a4d))) (q (q (w 0x16fc3ad895100de 0x2c1a408c811105a 0x2ac61af84350672 0x764322863f0085) (w 0x202413b824b048e 0x10d419c851d035e 0x2043c68b931986 0x1d6c4cb876312ea)) (q (w 0x15b42df8765122e 0x2ac454784ab1022 0x16fc3ad89970956 0x2ac641688110ada) (w 0x91c0e982d50645 0x15fc13c824b17de 0x20140d788090afa 0x114422c851d1032))))) (q (q (q (q (w 0x1f24040878d06a2 0x1d8c4ba875d12b2 0x15b42df87670c72 0xb542ff43239022) (w 0x1d92567c4b108a3 0xc8c40a85bf18f6 0x2c1e4168ab1103a 0x22c055827d01ed)) (q (w 0x2564210880d011a 0x9aa210c5bf0eba 0x108440c4c7b84fa 0x2c1c40280d508aa) (w 0x20b44068323102a 0x13ca191cab1103a 0x24a45cd84218b72 0x313440444559322))) (q (q (w 0x20541a8851d035e 0x6945d9445588aa 0x6bc404857d048e 0x2043c683510a3a) (w 0x25d43ae89590f92 0x20442b685bf0ec6 0xf5e1f983d6960f 0x282c10582050ccd)) (q (w 0xcac1fb83d70c9e 0x2e4c22a8b07102a 0x1d743e480810f1a 0x1d8c36f8975160a) (w 0x15b42df8765122e 0x82e16a88110bf2 0x2a5410584031031 0x2ac440e882d0646)))) (q (q (q (w 0x82c68d85fe8417 0x2544037806d00e2 0x207441685bf0eb6 0x354679420b9562) (w 0x89c1818185100a 0xc8c54a820b05a6 0x1d9c31c8ab1103a 0x20b4408880d0b7e)) (q (w 0xc8e15a86448417 0xc121ebc3ad09c1 0x20421f9c207041a 0x82c41284558aee) (w 0x1d6c4a88ace8417 0x2ac6196893c952b 0x2092583c2d51365 0x346421a4bb38aee))) (q (q (w 0x155c6484c4d8956 0x199c26f8b931986 0x1c044cd8b050e2a 0x12ac3e480810f1a) (w 0x2024125857f0afa 0x29d23e4c81107f6 0x30c4bc82f1057e 0x1d8440a87c9086e)) (q (w 0x20a4255806f00da 0x115441282810ae2 0x17dc40688110416 0x205428f85148f93) (w 0x154c6268b150672 0x2bb440c87c91062 0x82c2b68455104a 0x2a1421a44559022)))))) (q (q (q (q (q (w 0x12ac28f85150672 0x2044105856d1766 0x1f2622a8805030a 0x76c5c784f70ccd) (w 0x1c5c34c86dd160a 0x92c1fd84df0e2a 0x29d601f8275030a 0x20143e488151012)) (q (w 0x268222ac4ab08aa 0x82c22a86df0e2e 0x2f5c40a832b132a 0xef440e88110ada) (w 0xcda105c20b08aa 0x2eca1dec3810622 0x100c40888190416 0x82e22a881d1012))) (q (q (w 0xcca22aca9f0c05 0x13e2199c42f080e 0x1f263ae84e31322 0x2bfa408c1a314b9) (w 0x26862c485fd045a 0x20725d9c4e51a15 0xc741c14c2f985e 0xd4421c881c989b)) (q (w 0xb2c6094c918672 0x16bc3a6863917de 0x15b42c688290a8e 0x147c40485170496) (w 0x28a2661c20b106a 0x16344148629156e 0x20d4048808b0a3a 0x28541814ab78416)))) (q (q (q (w 0x30c13882cb030a 0x265c31c8ab71922 0x1d743ad87671322 0x281c661882d0b86) (w 0x203450accc3105a 0x9c2661c1af1923 0x18e407780c30e32 0x171c3b28767131a)) (q (w 0xfc13c81af030a 0x1c6666188151012 0x1d1441885531221 0xda424f86dd13e6) (w 0x147419c83fb14ea 0xfc1058835035e 0x205438c882d1012 0x33419947199986))) (q (q (w 0x3c40ed88190156 0x286c5878699141a 0x92c27285b50e8a 0x15b42c6882907f6) (w 0x61413a803f0e32 0x82c41a805b1012 0x33666188150846 0x2032211c01506b1)) (q (w 0x1cfc2c540cd819a 0x1cfe38a8ae08e33 0x63e274818f09f5 0xd82506c403185d) (w 0x4dc194820d0462 0x1d5c5f785b70b6a 0x1d140788b8f06d2 0x1a644c686e10d7e))))) (q (q (q (q (w 0x29d40ec869d12ea 0x1e3413a803f0496 0x2060c283fb0102 0x33fa1b0c40b0741) (w 0x204404478d8656 0x101c6784081819a 0x20544068a15037e 0xef41c140cd8102)) (q (w 0x2a9c28f881d1432 0xef6048808b00b6 0xd2c23483370705 0x22c02d85151356) (w 0x28c3b54a158122 0x145c0df8ccd04fe 0x20440a880d0a3e 0x70c13f876a9433))) (q (q (w 0x14641be8337002a 0x244045806f00b6 0x144c6484aa78a3e 0x16341de80ab154e) (w 0x33410588351432 0x28a21dec081102a 0x1d744c88629189a 0x28542c688290b86)) (q (w 0x394048808b140e 0x20440a820b106a 0x144e1de882d019a 0x1436287850d156d) (w 0x1fa503c05b19d9 0x1fe0df840f081a 0x2856008819b0ebd 0x1bc03f82850386)))) (q (q (q (w 0x22c28e837b08d2 0x324203fca070122 0x2644286807f0a22 0x202413d85c30eba) (w 0x3341de882d0a26 0x1fe0728081102a 0x206038831906b9 0x148419b84410705)) (q (w 0x244045805b0692 0xd6c68a8a04819b 0x20942718071102a 0x15bc4148081019a) (w 0x16f427183390a0a 0x20942df87631216 0x2022040c81900fe 0x20541fd832b171e))) (q (q (w 0x3362df87630dbe 0x14ec189852106f9 0x22c2a285471052 0x9ee2de807f0122) (w 0xafc0fc801506c1 0x16c2fa853d0a76 0xd26037805900e2 0xaa42f58a470c21)) (q (w 0x11a431483491a22 0x13e40d1831d06f6 0x204066827b124e 0x394048808b00ae) (w 0x82c41a80f909c6 0x16fc3b386390b7a 0x15e40c807f104a 0x11a436884310685)))))))) (q (q (q (q (q (q (q (w 0x7240d4837b0d0e 0xc7419283f5040a 0x16b42d7818f102a 0x22c4938a0509f2) (w 0x2c142de80e50122 0x141419c8aff1032 0x16fc3b1890b09c6 0x1382040c07f104a)) (q (w 0xaa40c283050b56 0x3e404085450bea 0x1d9c31c8765122e 0x15e2df80570ada) (w 0x9e402b8a8d1425 0x2062218a7280af 0x148c641845d1429 0x267c2e98081125e))) (q (q (w 0x203403f80e504fe 0x20b410588350c2e 0x106a02bc0570103 0xc941548a310df2) (w 0x117440c825d065a 0x1fc2e985d50a46 0x3e631c8bee819b 0x2f340d28a350199)) (q (w 0x13e44c181a31012 0x138c02b88310aa6 0x20c2066c07f104a 0x334416805715f2) (w 0x172c207875e819b 0x20644fe88150706 0x2440458a2d0806 0x1fc41284e301ca)))) (q (q (q (w 0x283213dc31d0346 0x1af4212899b11d2 0xaa405183050ebe 0x9d451a825d04c2) (w 0x20240c280e50496 0x9ec40e831d0346 0x138c27c80cd0c3a 0x15c41885531306)) (q (w 0x136a02bc07f104a 0x1dd4573407f966a 0x202066c057120e 0x15c48387630b7e) (w 0x256420c4057819a 0x3360fb853c8103 0x9ee05580bd1495 0xae21a4c5670081))) (q (q (w 0x188440242b98c5a 0xafc2fa435b80ae 0xef613d825e86c3 0xef2221c19d0359) (w 0xd6c2df875d12b2 0xef602b8805105a 0xcdc1be8ab70a41 0x347420884650336)) (q (w 0x10e44108339080a 0x30c06a881d1912 0x16c12d80f70202 0x22c037806d00e2) (w 0x1d744c88091011a 0xd6c2df875b132e 0x203402b8805105a 0x9ec130406d877a))))) (q (q (q (q (w 0x256402b880500da 0xd6c41685bf0eba 0x1be0618c8880db 0x20d430b85531061) (w 0x28ba13dc06d0416 0x7342a2827b0aa6 0x2c1448841cd80da 0x2e6c0e8836a84f7)) (q (w 0x2024483866707f6 0x106436d87430dee 0x118c40a832b0102 0x201457688d91032) (w 0x7460e6806d00ae 0x118c40c8b151029 0x1b402b880508c2 0xdec2258cea86b7))) (q (q (w 0x15bc27c8829063a 0x15b428f882509c6 0x1c43338a5f102a 0x16c2b581cd0122) (w 0x23404580ff00b2 0x15c40282830bae 0x92c30b883106b6 0x1b4105883503a2)) (q (w 0x185c41881cd1622 0x1b4105883503a2 0x185c41881cd13f2 0x1b4105883503a2) (w 0x6bc4b340579012 0x16e25789cc80b3 0x1b63b98bf10eed 0x1d7c68480111905)))) (q (q (q (w 0x35413e826c80e3 0x23617082688117 0x1362048c31b0741 0x5f451141cd894a) (w 0xaa416582fc83a3 0x10d2105c25f04d2 0x2ebc458435b8952 0x345c843bd91a2)) (q (w 0x119602b87228897 0x2c007800d0f15 0x294653450d80ae 0x144e2c6853c8a23) (w 0x219a2b3c9eb0a19 0x3c3764621962a 0x18a602b800d0016 0x2ea2316c19d1961))) (q (q (w 0xc2c17a46f9846a 0x1c8e0448c1085eb 0x20023ecc3ed0fb1 0xc343fe430f861e) (w 0x20062728ce48ffb 0x2d9a402c7b3170d 0xc45c148098ade 0x20560198c30901b)) (q (w 0x126200fc01f0049 0x1672012c49500be 0x1ee224ac59b00fa 0x151c61044998a4e) (w 0x112e02b844a8b37 0x5cc48a459d847a 0xe041dc83368f73 0x2c38d481986fe)))))) (q (q (q (q (q (w 0x207602b800d001e 0x1842410c23f0b3d 0x164c30748258b2a 0xb9c41248298992) (w 0xa9c0cf81c4904b 0xf6c1d8824c905b 0x20d627184f89063 0x23a602b800b181d)) (q (w 0x12724b3c0a50245 0x5cc175449d80ba 0x27e661f85dc93d7 0x1f324fec39f06b1) (w 0x135c09c436586ca 0x4340578bd30566 0x1abc3118923071a 0x8843f288e30d46))) (q (q (w 0xc940c8820307ea 0x153c27d85ad0b5e 0x1ddc2a684e519fe 0x1aa458287731436) (w 0x1ce448d89190eda 0x238a09cca030eea 0x2b5450142038646 0x1c943bf86048443)) (q (w 0xc8e0e085168567 0x442302c17d0fc9 0x2dc455046a3825e 0x285c26d4a078656) (w 0x284e5e3875c941b 0x1a1a50cc24905f9 0x2bfc0d481b70d1e 0x924582890b14be)))) (q (q (q (w 0x16bc297818f0452 0x15bc2a38bb315fe 0x8a64858b0509c6 0x259a347c1190549) (w 0x166430a496782da 0x28b600980de9447 0x7ea06cc0d904e1 0xe82517c0150736)) (q (w 0x2bf2518c3e3062e 0x1e0c5d64a358956 0x334c2f74a479216 0x145c54a4b80ae) (w 0x29ce02b848d091e 0x1b9a546c23703f1 0x15c006800b001e 0x14ec11c81f8954f))) (q (q (w 0x115434d4ab78a82 0x2cf2570c57708ab 0x8e430a4ae782ee 0x145a576c2e3053e) (w 0x15c13685190f72 0x15c0078bbe8f73 0x23f41cc8488966b 0xb0c160829900c6)) (q (w 0x239c29e4b3d80ae 0x118c0224b6780ae 0x15c28f837d06f2 0x2e1e0a682c89707) (w 0x15c66e4b918432 0x37620780dc9753 0x9c25d6ca130b81 0x1bea5dfc6110b3a))))) (q (q (q (q (w 0x1bee02b84c5098e 0x2ef602b800f1779 0x17c45f8c21b04c5 0x3402607c057000a) (w 0x51461c4c1189ca 0x3401d851a9843 0x15c225800b001e 0x30c61a7851a985f)) (q (w 0xa9414f816f1959 0x23ee02b88fa987f 0x23e2473c05711cd 0x15c03148f980ae) (w 0x245602b891480c7 0x1002022c0570089 0x15c47e440180ae 0x18f602b863c91fb))) (q (q (w 0x2492537c05714dd 0x15c007492580ae 0x2e02b800a801f 0x1fa2006c0570019) (w 0x15c5c547e980ae 0x1602b80049717 0x336a626c05719bd 0x15c66c4c9180ae)) (q (w 0x15e02b8648994f 0x215a324c20d1a0d 0x1472656c40304ee 0x32c62cb861507d2) (w 0x1dba661ccad0b81 0x1dbe2728a330a9a 0x15c42fb8bdd0bf5 0x22b4661875b12a2)))) (q (q (q (w 0x1024203801703ee 0x5c42864ccd8806 0x15bc4558cb112fa 0x98a658c56d0c2a) (w 0xa5c55dc25d1576 0x6740f88cb105c2 0x5c0fb88ad033e 0x16f42018409080e)) (q (w 0x246c2018ccd1166 0x774661875d0e6e 0x101c00b81f7115a 0x22c2658c4030812) (w 0x22b46588ccd9406 0x1024203801703ee 0x330c3ae89710806 0x334e4b889d09963))) (q (q (w 0x11ca504ca091985 0xbbc304891d070a 0x17d42f98103024a 0x10144548c3f054a) (w 0x1024203801705ca 0x1d7435682bf0806 0x32c450488b11986 0x28244588ce70806)) (q (w 0x22aa504c4031962 0x4942c0816d1532 0xa9c3f482c3115a 0x21ac165856d053e) (w 0x5c3f689690bf6 0x10144548409080e 0x17fa4b4c4031166 0xaa414f82cb17ba))))))) (q (q (q (q (q (q (w 0x25c44b488b10bc2 0x330c3ad89510eba 0x100c50488b31962 0x28261db856a92d3) (w 0x247429e88fb043a 0x330e1c386509963 0x336616182c100c5 0x49266dc0bf04c5)) (q (w 0x184266ec2a502de 0x2f44204cdf8b32 0x3396139827904c2 0x33ae0d582c504c5) (w 0x33aa676c1bf1155 0x13fa678ca6f084e 0xaac50585b70756 0xbf4630864f0b4e))) (q (q (w 0x254431c8bfd0bfa 0x12ec25c8991160a 0x1d743b1875b0ece 0x92c16885c11302) (w 0x82c435498184ee 0x82e125825504b6 0x162c19786cd0e79 0x2e7c1e683fb0756)) (q (w 0x13fc49384e709ca 0x151427d8a5f0b6e 0x25d431c820b0bea 0x1d8c3b38991160a) (w 0x170412581a30eba 0x1eac20b82771302 0x1014454881b0fce 0x66c0d1896910fa)))) (q (q (q (w 0x5c42b81ab14de 0x82e2018409080e 0x9f442b8b771081 0xb2c43582690b17) (w 0xbf412588568d9b 0x1852366c4030d9a 0x1e43f08237099e 0x85447381fd00fa)) (q (w 0x336c13184270bea 0x10140d086cd0552 0x100c2048407002e 0x21ac1148cec8d9b) (w 0x109c2fa88e7115a 0x1d8c00b8cdb04c6 0x18e436687371322 0x10242e0875d0ece))) (q (q (w 0x25a4201820b080e 0x30c135886a8453 0x61417f80eb0596 0x2ac05e82571082) (w 0x21aa366c4030552 0xaa436682610b16 0x1d9c4c686390452 0x100c10585c10eca)) (q (w 0x162e2018ce48453 0x2d2a114c20b0452 0x82c20288a90b16 0x21f411488b305a2) (w 0x32105c40312d2 0x2eb443e422983e6 0x32b410588b112d2 0x1141bd420b8806))))) (q (q (q (q (w 0x145c5b285188b17 0x1cf61258bee8d9b 0x10aa4b4c5471159 0x288a215c5810c66) (w 0x2a8c62b463385ce 0x84c0fe49818cce 0xcac5b88a689697 0x17bc248800496cb)) (q (w 0x9e44234bfd8be2 0x339613c8838995b 0x148a59dc2c11675 0x33b63c488d908c6) (w 0x33ce20884130dd9 0x34062a187590df1 0x16fa55ecabd1365 0x16644744a7d94fa))) (q (q (w 0xb9c1344d078b2e 0xd62688c1c11a17 0x1740d64d1587ba 0x346e3af80c11a33) (w 0x185268ec5930c29 0x349e47482e70b3a 0x184a4c2c9850e79 0xab43f24d298c3a)) (q (w 0x2c00680169a57 0x92c5784d2d801e 0x103420780729a5f 0x34c606d82e91532) (w 0x34ce2c8858f11d1 0x34d6207840d0e19 0x320bfc17f1769 0x2ed61f68177047e)))) (q (q (q (w 0x34de005800f0e19 0x191a69cc3550a39 0x167428c46d58daa 0x32661748c989a77) (w 0x3646838d39006d 0x341a06ccc9904e2 0x3441374d3981b6 0x165c6184d3d85d2)) (q (w 0xba406b82709863 0xb9c174800e9a7f 0x36422687dc9a83 0x212a06cc1c104e2) (w 0x252c5ba444d8f62 0x350e44683fb0b8e 0x70a6a2c31306f9 0x9dc5bf4d478476))) (q (q (w 0x2d6e0838b5a9a93 0xc0a612cc250ccd 0x6145f44d4b8c0a 0x92c6124be98306) (w 0x4343fe4c2584ee 0x353e128874e9a9b 0xc4c29d85471195 0x3469b4d518a8a)) (q (w 0x25064a08afe9a6f 0xa9a6a9c23b05e5 0x1a3a6aac17302da 0xf0429d468f9752) (w 0xb0e16180629aaf 0xcd41dc836d07dd 0x14826acc405066e 0x356e262861d135a)))))) (q (q (q (q (q (w 0x357624482990be9 0x35741c88cd90be9 0x226c47088ac9abf 0x1bdc64f885c9ac3) (w 0x1ca264fc41911c2 0x13e439e8d638c72 0x327c41f8ac710aa 0x33b443a85530ada)) (q (w 0x33846ac851f0c12 0xb2c18e8313066a 0x13146af8d5b05c2 0x22b2563c405002a) (w 0x23844634c9f9452 0x17fc3de4d5b927a 0x1bc437b8951120e 0x229c60188a08f7b))) (q (q (w 0x234460188c89acb 0x35a62728d049acf 0x229a6b5c55309fd 0x1c7c4f789510cde) (w 0x23226b0cd611ad6 0x35844668d6b9766 0x125428781a10346 0x12246ac829d0ada)) (q (w 0x542058ce11abe 0x356618e8ac70626 0x357e6b38d5b1ac9 0x357c6b0c61b0bdd) (w 0xc4c6708d59093e 0x233a6accac7063a 0x1d8c2df88c717ee 0x357e38f890712a2)))) (q (q (q (w 0x35962ff89cb09f1 0x35626b3c4ab115d 0x12541f74d59880a 0x23844514d6d99c2) (w 0x10644534d6f918e 0x16fc4a98a3c9ae3 0x1ef46b28d7092a7 0x1bcc24f85530596)) (q (w 0x13e44e58a3c8f7b 0x234445888c90a8e 0x35962cd88be9397 0x1bcc3de83611395) (w 0xdb428f8d6d0982 0xc4c19a83b919c2 0x2b1c00a831d066e 0x202446244c19ab2))) (q (q (w 0x1cf23dec8991196 0x211451e880996d2 0x2314455885b117e 0x1ef63de88b29397) (w 0x22c2563c4ab1155 0x13026acc8d10956 0x24f445344c1880a 0x16fc20c88a29adb)) (q (w 0x35d626284889ae7 0xc4c02f812305e2 0x1ec00a8011066e 0x141a260c4c100fa) (w 0x1cac4ad4d7789d6 0x28a4464472b923e 0x130223dc47b12b7 0x254464a44c1880a))))) (q (q (q (q (w 0x35ee09e81229af3 0xbc26bec1ab00c5 0x326bfc07b00fa 0x12226c0c2e905ce) (w 0xcd26c1c17702de 0x1cf441c4d85802a 0x13e43948639109e 0x362631c873c9b0f)) (q (w 0x362e37985531b0d 0x362c46485471b0d 0x17bc2908ced0de6 0xb2c6c0860b0fba) (w 0x48c244800d047e 0x102c26a4d878022 0x8fc244853b1b0e 0x17c008800d0246))) (q (q (w 0xc7419b83131b06 0x13046c2836d002a 0x8fc11b853c9b0b 0x17f42bb8ac69b0f) (w 0x359442d4d8b8bfe 0x35e44614d65844a 0x13f46b2871f1192 0x1f740d188770de6)) (q (w 0x8fc17182dd0342 0x47c14e800d08ca 0x33841658d5d0912 0x232c6b488ce9acb) (w 0x217c2cd88c69ad3 0x17fc3c089890b7e 0x147c0d081a31ad2 0x17026b4c1f1093e)))) (q (q (q (w 0x151c4644d7999ca 0x286c23d4d8d8aa6 0x1bcc43b85ff0f02 0xb746b48361093e) (w 0x5dc006846505c6 0xcd4670836d1aca 0x54165831d0626 0x3223dcd850982)) (q (w 0x11ea260c2e305ca 0xfc4c9447b880a 0x359630c85d49327 0xc461b683110669) (w 0xdb602f80610591 0x1d2513ca271191 0x4026b4c4110826 0x361605280df1af6))) (q (q (w 0x35ea6b7cd6f1199 0x182c2f74d7b8142 0x364651488ca9b1f 0x1e326c9c47b1ad1) (w 0x232c44c88d109ca 0x1e3c19b4d95914e 0x12623c7c00f0016 0x1d24384851d13de)) (q (w 0x2c232881d0c1a 0x12666ba8489001e 0x27be208841300ed 0x27bc18e878f0931) (w 0x360c18882f10626 0x363c24444998626 0xc4c6c189ef0f1e 0x11ec6c9849905e2)))))))))) (q (q (q (q (w 0x334224cc3131b06 0xc4c6c182e113de 0x1c246af8a288f1f 0xb2c18e84130822) (w 0x312c3864d5f8f1e 0x104c20883350e36 0x1c6c112870c9897 0x357a6c7c41319e6)) (q (w 0x126423d878f1896 0x104c3d2478f9b26 0x182c23d84110816 0xc4c3c78d5d0bde) (w 0x332c44244998932 0x101424c478f9106 0x312e03e82ea8933 0x2202076c0ed0f25))) (q (q (w 0x168428647938aee 0x1c3c4f3870c9abb 0x325654f8c948e1b 0x2ada6afc23f0a75) (w 0xc4c007833700c2 0xc4c6c18d5f13de 0x233411288c09abf 0x10146af4d93919e)) (q (w 0x1ca6afc47b0932 0xa742a04d978826 0x236c03a4d998912 0x147c2d148db847e) (w 0xcd403b870d1b37 0x18341f6800f093e 0x104c6cc88db0a76 0x11ec16583131b06)))) (q (q (q (w 0x11ee2028d5f0932 0x27ea24ccba904c5 0x1044014470d9b1a 0x25843b18d7291b7) (w 0x11ea393c727120e 0x267a23dc40511b6 0x12ac56b48db8c32 0x27ee13e826092c3)) (q (w 0x183a4c2c2791309 0x5341314ad7847e 0x9f4060414d8296 0x168a6afc26304ba) (w 0x35ce23c853b07da 0x14f42a0839d0b45 0x36766c381ef1b33 0x2d0626285931681))) (w 0x15026cfc4ab1159 0x28a44634da183de 0x22826d1c727127a 0x1c9e3938da31452))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,1062978720179380399),(4,484580037162635844347011856612615077806084),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,188421),(15,188186834760201105790816354310),(17,106663500726409),(18,138553297944788),(19,1441184869865873447),(20,121510263562434),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140366901257),(34,1245321),(35,1638537),(42,15089778950057228369924),(43,130306960498860),(44,127558851878951),(45,210015244574799),(49,13691617436),(53,14942214005766452543494),(54,1715923140913831961),(55,188026622533719),(56,8486457138194748309656),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,1585407272540422176),(64,27985092676),(69,118209782268057),(70,1148520721666203814),(71,1450156),(72,119860593524939),(76,1270064574820999191),(89,1243008891927830546),(96,954848893111279762),(101,1252017190694215698),(102,1071986469458370723),(105,65289927187889774153334920),(108,631421359645211193615417008303),(110,968373986047230103),(111,963857191877664914),(112,963870386017198226),(113,963870386419851410),(115,1585318747558830101),(118,153941828894725),(124,1950092726733447193),(136,17613853160288775911932482322849480708),(156,309518259229370525263004221444),(166,14832402589),(178,124825059142337090847719446),(180,963870386621178002),(191,10330559518033947336712),(195,10805821596),(196,10805821592),(197,10805805208),(199,195720317820963),(212,1315075283132653602),(214,11544076450),(219,1324083581899038754),(220,1324114368627269666),(225,100067236438178),(226,126455515504802),(227,126456052433063),(230,193522570059856),(232,193141617416390632146481496068),(234,1121523864993988761),(235,1677910021),(242,7017978670444999372165796690182148),(244,8781713157803979694253),(257,20770769650273719131777556246398287876),(261,14295179350),(263,1914088669464338473),(272,572025879535640670),(274,8523849831),(276,1058459173606678686),(277,60153611234756722313873060126095933474),(281,128452426897000134244384806),(291,1333096279047479334),(294,14027440332),(297,1787960941326123026),(307,824250551969702036),(317,233653469315113),(345,4685968444563615367218),(348,307032101584110996091390001156),(353,1139522868595876012),(364,210015244214303),(365,311984466277949301900057903110),(374,139650796044470),(375,15906717853),(378,1459212463790161989),(391,3652793136153727483908),(392,128107333345477),(393,14228742341),(401,1071984270166646959),(403,186922681606217),(407,11953868503918762827842),(409,8117540287063394943124),(410,116561655931074),(411,116561924366530),(417,12027664488512367419458),(418,12027736546106405347394),(419,12027736550504854511682),(420,193132550251319538200571092998),(428,963883583378350274),(429,188022327468102),(430,1035945575865442498),(432,139104060407995),(434,209465488687163),(438,138552223965370),(439,1117023564975513766),(468,7343049350197241128486661276581930),(471,202317522116677),(474,9298217480572712231082),(478,12618716999275512823830),(485,202317388046415),(489,567654461237064957555437865859968378388484),(491,193521361985568),(495,8560293671679284551816),(505,1441211807900737568),(507,193520355352649),(511,14027440328),(512,1148549312122773662),(528,229255490068565),(529,963883583378350243),(533,572015983461122086),(534,210019539738734),(537,56630687998025),(541,7379121015682247081991),(545,11544125605),(549,113261375971486),(550,99141215052028059920678953),(552,210015244501023),(554,4685968447312394436646),(562,113262516822174),(571,1148556460089524446),(573,1062977619862528191),(586,139654017663206),(588,112162736734356),(589,441404446367858738),(590,1135028616360984749),(606,227057674674255),(607,1540300897387798553),(608,1148531167496462499),(614,139652943790294),(616,2194800032385321308686015562851482927395126465505192361988),(632,119989835645858775448993796),(633,229255489953842),(646,1071983718733037726),(648,117658147291287),(649,1148547663124029610),(666,4058770141607283581001),(679,195720251088973),(680,562164749229097570219685734293766425067524),(690,16913375466),(691,8781695141206379839646),(706,1720444883825049647),(709,7969930299079227113624),(717,69826169569321),(718,131405465313438),(723,96723400612524579241836600),(733,28723396658),(748,9445854489053589078169),(754,563009332753956884),(768,1720444884026638395),(770,24482445145827549491806212),(783,14351864145614343290884),(784,109963377614933),(785,14499438098204019703812),(786,1769969080590188548),(787,14647012050793696116740),(788,1035941175671111782),(789,14794586003383372529668),(790,102266259726501),(791,15089787958356128956422),(792,563016481123041336),(793,1148544913472151727),(794,1148520721598955670),(795,1603340847549096009),(796,3547457),(797,3137661),(798,1071985916682657962),(800,3252489),(801,117110606168217),(802,14499483139698522718212),(803,14610163604140780027908),(804,1441211808303480877),(805,14942204997467551956996),(806,15495535255487798001684),(807,14351918195407746891782),(808,1582216129875072045039775274549252),(809,14610172612439680614406),(810,126941269622481847776002086),(811,28454961202),(812,210030344265807),(814,1582141848636421320928960001998854),(816,3350805),(817,1441184869865824288),(819,202317387866160),(820,193132549882357634578994298886),(821,3350807),(823,210015244632151),(824,13135203280154790821991),(825,1540287703718486089),(826,202317522370633),(827,3547417),(828,3186971),(829,3219739),(831,14698332322),(832,28253634610),(833,3514711),(834,3514715),(836,3252517),(837,188180185631299740482142339076),(838,3350821),(839,986400481130922141),(841,3252519),(843,53881774571556),(844,3449129),(845,196821105041446),(847,3547433),(848,3186987),(849,144292685089085652270550895188233391587332),(852,3383643),(853,3416379),(854,3416411),(855,3219787),(856,10441334570166161858626),(857,14094870821151811035227),(858,188022595969094),(859,981891382267494490),(865,21542715424),(866,3318091),(868,3219781),(869,3252549),(870,8560329699376322068646),(872,3187015),(874,12064512921968861904900),(878,3449161),(879,3481929),(880,3514697),(882,3187019),(883,873800593164091450),(885,106663500726312),(886,1035934577795940454),(889,15705358435),(890,70730351792736862132076698),(892,102266125508775),(893,9408956492909703970936),(895,12617973797),(897,927837191354384408),(899,900826588974825544),(900,1053948976305422442),(902,1135035757347225668),(903,1116999371088609400),(908,2555858464789129534723152861593606),(909,1135013769598091388),(912,1153061706769293471),(913,14462675240287337824262),(914,27985199154),(915,136355147055172),(917,563008784206323785),(919,1896075923175522342),(920,59380540809289),(922,3383659),(923,3416427),(924,3481963),(925,106664843034770),(926,175926021529625),(927,28186378265),(931,3023201),(932,954869784503271508),(935,27716763698),(936,1053944575775555645),(937,486440442171621408),(938,1603340847884378153),(939,1441184869328953369),(940,130857655943341),(943,954864287079399570),(944,1121523314298650777),(948,1121523315104096440),(949,12349358228),(951,563010433741979690),(952,14295695507),(957,24696717357),(958,1135037963753324746),(964,140754200363161),(965,1071983717927633042),(966,68726054101065),(967,9150639005131887558712),(968,968378385838825619),(969,1035930177400332346),(970,193522570027088),(971,2924665),(972,12215058489),(974,9187352338305404551314),(976,1004420374849577106),(978,9371950409822120460434),(980,1144036915261587631),(982,1144045712428490966),(984,1477220814649892889),(986,195720318378052),(988,8560329686730864517286),(990,76775423657701024126189662),(992,13355929156956256485450),(994,896345363866272971666406260810),(995,1035944471051493460),(996,207265190436932),(997,1720503712730832990),(998,210015244501051),(1000,1720477324451766366),(1002,14966989000),(1004,1058468521871622306),(1006,1071983718196175011),(1008,131403384914083),(1010,24482445145825900224364548),(1012,1071985916682657955),(1014,139652608213087),(1016,119861129764959),(1018,981902380738797652),(1020,22817710157),(1022,30830375736082308503060484),(1024,199018987479114),(1026,569483248557709473859642834972),(1028,210560637804569),(1030,2089281327771039405301756061679620),(1032,90717830348898),(1034,2089303612203088261587729672962052),(1036,70125667485961969869537416),(1038,1135020367473262716),(1040,1076488969238724799),(1042,1153061708111470767),(1044,1153061708111732943),(1046,8486358060651609645210),(1048,1712331),(1050,195720318345284),(1129,12617809977),(1130,12214804537),(1131,136901815623844),(1132,140754200232089),(1133,1144052860529082551),(1134,66527030607922),(1135,3121509),(1136,68726658080836),(1137,14462598659850004201478),(1138,1582191371073917402547305542893572),(1139,139104127639708),(1140,113261375897751),(1141,544994385696841801),(1142,2809977),(1143,195724143591522),(1144,1541577033660801138151178547363844),(1145,1541626551262151142884897198227460),(1146,1062978719374139562),(1147,196819762864166),(1148,1071985916615409820),(1149,1139541013624758459),(1150,139103053766828),(1151,140203706269759),(1152,423386199433461828),(1153,27985092628),(1154,423386199433068564),(1155,3481957),(1156,22818234453),(1157,3481959),(1158,3088741),(1159,140754468577483),(1160,202317387923497),(1161,855786745282977946),(1162,131404995747998),(1163,3514721),(1164,1630371791967707210),(1165,199018987479082),(1166,1071985917487964323),(1167,1612347497383649353),(1168,2711877),(1169,1342104578082299938),(1170,5050896936657500187238431068463253),(1171,195720318345252),(1172,1603335349118509092),(1173,3121511),(1174,1121523314298765478),(1175,136901479940246),(1176,1540287703718486095),(1177,1540287703517159503),(1178,12064521930267762491398),(1179,69825901346866),(1180,3137879),(1181,13209409044480025878607),(1182,8120868932),(1183,27649843256),(1184,544996034964029478),(1185,3088681),(1186,195719982514212),(1187,66527366152197),(1188,13208364209366475857993),(1189,3088753),(1190,3088743),(1191,544996034964373574),(1192,3383679),(1193,69827109412951),(1194,572023680042254392),(1195,1333105624627839001),(1196,3416405),(1197,1603420021513486404),(1198,2924885),(1199,486442641530585108),(1200,572025879535648855),(1201,572023680512278584),(1202,66526158192660),(1203,102265051635863),(1204,128657222639702),(1205,22817710085),(1206,1153058408234655928),(1207,1121523864994226360),(1208,3416445),(1209,3121529),(1210,3481897),(1211,25502392379),(1212,136901949841558),(1213,210563859578928),(1214,139100973129882),(1215,1540282755445907475),(1216,563009331948642352),(1217,195721459195940),(1218,66524614565913),(1219,3088705),(1220,3449209),(1221,197370860912702),(1222,3514649),(1223,25502392380),(1224,3416421),(1225,13171335596735547645977),(1226,1477220814515675161),(1227,3383639),(1228,544987237797380152),(1229,3449175),(1230,13208364209366475923529),(1231,140754200232119),(1232,1720571878760570927),(1233,66526762311736),(1234,1144036913717919918),(1235,25703464992),(1236,3137657),(1237,1071984270166909129),(1238,1153061707843354831),(1239,1153061707843297487),(1240,188574767890526),(1241,210015244443710),(1242,1148521271623344282),(1243,1040432681274597526),(1244,196819494158374),(1245,196819964190790),(1246,196821105041478),(1247,193520154107936),(1248,231454446207012),(1249,106397278542245781333016608),(1250,23891599365),(1251,3615944684552136720404),(1252,1144036913717919911),(1253,76775423657701020904767550),(1254,1720444883556876367),(1255,136904768684215),(1256,3113085),(1257,2793597),(1258,69824827408446),(1259,2892117),(1260,127006881472551),(1261,23892639749),(1262,190221619224602),(1263,1616836251590639624),(1264,193520355319840),(1265,1153058409375260825),(1266,1603418372179566597),(1267,69827109306430),(1268,196271215050812),(1269,860289795624386711),(1270,1044962120431952035),(1271,14698537122),(1272,59380205264969),(1273,1148557009912447198),(1274,3121273),(1275,8389599339),(1276,68726725296178),(1277,100616321048724),(1278,71032472540147332377280711),(1279,8120868884),(1280,68726725189652),(1281,25502392427),(1282,1603340847549161545),(1283,6308929609),(1284,138554371563692),(1285,14315015698961427202052),(1286,15533743828815162548249),(1287,1540282755446349903),(1288,1612420069446180962),(1289,25301065787),(1290,954864287280816280),(1291,15532581896262875619353),(1292,1441185969646010413),(1293,3449189),(1294,188029843726358),(1295,12349374525),(1296,1441185969377484837),(1297,1148544913472209071),(1298,100616455241791),(1299,13135216816238480867396),(1300,23891632196),(1301,127558852591727),(1302,963877533245440151),(1303,7637866384454172639403),(1304,119860459299015),(1305,208915598762044),(1306,69825901289545),(1307,12349374485),(1308,209464213651492),(1309,3023169),(1310,210015244607575),(1311,10330361346455935025160),(1312,8560226109437798056007),(1313,210563725279268),(1314,25233924121),(1315,197370860855383),(1316,11806488197316097802265),(1317,140754468823260),(1318,210015244476475),(1319,195720318378020),(1320,1589840494832894011),(1321,544994935116857380),(1322,193520355319833),(1323,986390583580000411),(1324,1044962120432017571),(1325,1071983718196240547),(1326,66527702040612),(1327,202317522370601),(1328,28253528084),(1329,210015244607582),(1330,140754602934383),(1331,1585455091161882656),(1332,193520154107984),(1333,193520154107977),(1334,22817710153),(1335,139103053717676),(1336,544987237797265430),(1337,1153060608600154331),(1338,51681945788441),(1339,4685968447310783823923),(1340,3800470679781103681558),(1341,230905831211037),(1342,66526292525078),(1343,69827109281817),(1344,23623090201),(1345,27918057497),(1346,23019110432),(1347,1333096278779019272),(1348,25502916733),(1349,25300811808),(1350,860289794953273506),(1351,8120942617),(1352,81921737138232),(1353,101714825781333),(1354,25301082143),(1355,463922444504834121),(1356,1040435979809480854),(1357,881511234947454604767563907076),(1358,3449191),(1359,3137895),(1360,23623090249),(1361,3121521),(1362,1121523864994128056),(1363,927843789497942074),(1364,8120942665),(1365,8120868937),(1366,210015244574814),(1367,1477227412391010374),(1368,8120868941),(1369,140754200223897),(1370,995413729377616028),(1371,8707921659766498492578),(1372,180325611806790),(1373,1117009818194198692),(1374,14094897809208229158973),(1375,7969952807728964640904),(1376,1153061708111864030),(1377,196819762864198),(1378,9187446923243293974664),(1379,1035945570563047519),(1380,3121505),(1381,23690453052),(1382,68725785460768),(1383,25636626463),(1384,136901479096343),(1385,69827109380190),(1386,209465488818270),(1387,1153061707239121071),(1388,193520154107929),(1389,197369720045648),(1390,3137905),(1391,8389599288),(1392,572013783833624614),(1393,27985420396),(1394,2892119),(1395,122608164495519),(1396,188026622558295),(1397,11806416151267133292576),(1398,1148539963388158127),(1399,23622918169),(1400,563010433809088560),(1401,4058747620860099223622),(1402,4058747620860099223625),(1403,1540287703248609302),(1404,1024121),(1405,119861130461347),(1406,572013783833829449),(1407,196819964190758),(1408,1612349146651091017),(1409,210015244632123),(1410,3481969),(1411,210015244443679),(1412,68726859202608),(1413,1053958869426741332),(1414,1058450378654703779),(1415,3449113),(1416,24764194924),(1417,68726859595856),(1418,8389304393),(1419,3449173),(1420,69827109437531),(1421,1720444883825385566),(1422,140202632265839),(1423,1148547113099706558),(1424,855787295844180133),(1425,210564866211900),(1426,127558851878983),(1427,855787295844130979),(1428,128657088421972),(1429,1058450378654703791),(1430,69827377848414),(1431,3121495),(1432,1914073826997092360),(1433,1540300897656692806),(1434,927837191354335272),(1435,140754602672223),(1436,1067481766225600674),(1437,1139539911093215405),(1438,76473229060259465408258235),(1439,8043735249083731468372),(1440,9408897943914786971846),(1441,1062978720179642575),(1442,1071986469458632911),(1443,572016533485109289),(1444,1071983719337287846),(1445,1053946229137195179),(1446,1148549309102055482),(1447,1153058407294886041),(1448,23623090193),(1449,1153058409308422345),(1450,1153058409308397769),(1451,22013345799),(1452,163418362162049664093891117060),(1453,15121510078609214046209153087049875460),(1454,104465954168855),(1455,1153058408234410137),(1456,1153058408100192409),(1457,202317387866153),(1458,409875400551432265),(1459,1139541563380416668),(1460,3137857),(1461,56631157776457),(1462,995415378645057725),(1463,28790472784),(1464,23690125380),(1465,128656283091025),(1466,202317522141225),(1467,175925887311897),(1468,2679109),(1469,732949363068074816991870132232),(1470,968378385838825625),(1471,1441185969646010409),(1472,11990734953972924284934),(1473,9187518994583979081924),(1474,1657384043681734697),(1475,1135028614817333420),(1476,1153058409375523029),(1477,1153060608599883932),(1478,24696963149),(1479,12101424440460393652249),(1480,1135028614817333413),(1481,23623090205),(1482,1153058409308299417),(1483,128657222557782),(1484,1153058409308414153),(1485,1603340846676647972),(1486,27918057545),(1487,10920972421984172711972),(1488,136355146301539),(1489,1333096278779002897),(1490,1071985918628978858),(1491,66526762426390),(1492,13691756731),(1493,3791242392715865111832347824879312316426928132),(1494,68727597391928),(1495,188025011888150),(1496,12212095882857438904326),(1497,8121049124),(1498,131406606360739),(1499,188023938146383),(1500,1540282755445858323),(1501,25569247264),(1502,9150512897751291936888),(1503,77380661222659848177696918),(1504,1153058408100200601),(1505,118478235595455469220659206),(1506,14056981968208919986201),(1507,27985420347),(1508,208915598377005),(1509,11806488233050225704985),(1510,1603350193733214249),(1511,855785096552505507),(1512,1071983718196240559),(1513,1558297154224087069),(1514,2892123),(1515,1121527164602867913),(1516,7969822189045649948808),(1517,2810185),(1518,17047396447),(1519,13422436392),(1520,139653412798563),(1521,23622975519),(1522,2892097),(1523,1582191376212774491127563522457604),(1524,22971214066318568870453252),(1525,12101528030949210136644),(1526,1612349146650714147),(1527,1441185968840581145),(1528,130304745775252),(1529,25502392397),(1530,96716353235677842633973797),(1531,210015244607550),(1532,22951944199),(1533,195720251088969),(1534,140754468831445),(1535,24696963089),(1536,207265324695632),(1537,69826169782340),(1538,1720503715952058462),(1539,209463274070090),(1540,202318528774192),(1541,209464347951184),(1542,180333329285137),(1543,1153060606519386260),(1544,195721459228708),(1545,136901949841574),(1546,1148544913002586302),(1547,3022973),(1548,1148521271623344298),(1549,4685968450061173481513),(1550,11806479187917081387033),(1551,3023205),(1552,959367886505484441),(1553,8744810636617775857818),(1554,66527701835817),(1555,544996035299770424),(1556,104466155413658),(1557,1873557925038669862),(1558,574473699433001613256558190728),(1559,8781695141206715383966),(1560,9408884439712907468966),(1561,1035945576066769090),(1562,70126184012817579273388168),(1563,3121473),(1564,117110606332057),(1565,136903493386393),(1566,25502392365),(1567,8154442768665032343698),(1568,1724175665335251888982071854546948),(1569,25569247257),(1570,75264413961638927364800678),(1571,1153061708111863998),(1572,7969822187946138304648),(1573,932350138709885086),(1574,112162736898212),(1575,2695489),(1576,66524614721561),(1577,6789090951241090211863),(1578,136902218104978),(1579,208915598770235),(1580,25636626511),(1581,186922681475101),(1582,12545227168736659046429),(1583,186922681638989),(1584,1441185969377509405),(1585,140203705229375),(1586,8120975410),(1587,12175256455500821782597),(1588,8781690619463535542434),(1589,199020128329770),(1590,1076464777096978586),(1591,1148547110146531482),(1592,1144045709810909342),(1593,1062978720112107682),(1594,13208364209366475989071),(1595,202317522083888),(1596,202317522083881),(1597,104465886814358),(1598,103365637062804),(1599,139100771614868),(1600,4612172441276031369264),(1601,1035929081647218838),(1602,1148548761762881719),(1603,1148547112294277310),(1604,188022595969046),(1605,1720444882751512638),(1606,1153061708312830135),(1607,24482555826290342481674244),(1608,130305819607204),(1609,1540300897656692758),(1610,1616862092395864126),(1611,231455721185302),(1612,1148536114761744543),(1613,25502392349),(1614,140754602934335),(1615,1603410124566347844),(1616,1540281106178498585),(1617,1540287703517159497),(1618,1720444883825287255),(1619,16711622793),(1620,995398883285942429),(1621,9335119983614356635794),(1622,1053925883809447993),(1623,1148547113099509926),(1624,8781708628914578210979),(1625,851282594758877330),(1626,8121049138),(1627,1720444884026613847),(1628,130305551278274),(1629,1540282755446251587),(1630,193141617527008043445176549380),(1631,116560581918872),(1632,7896035226495579521170),(1633,145655974592827369775372087065332959723524),(1634,122609909039255),(1635,23690125332),(1636,981901827359596693),(1637,66527634686008),(1638,1711506411228061782),(1639,23891640325),(1640,113261912899742),(1641,3416189),(1642,544996035299573801),(1643,210562785697818),(1644,139101912670395),(1645,117110606168221),(1646,65893504672012992762839186),(1647,1153061707843092655),(1648,1062978718233223331),(1649,954870333856481429),(1650,100065759666233),(1651,139100973129898),(1652,102266796220477),(1653,139099832082580),(1654,140754200346777),(1655,12961311753931119622425771929474482180),(1656,139103053717667),(1657,126458535362662),(1658,207264250781718),(1659,534854781291855223646099546248),(1660,495455339216019529),(1661,1711563583819587691),(1662,25703464985),(1663,8389410884),(1664,1071985917487956135),(1665,986391685037899923),(1666,66527030706212),(1667,1148549312122437783),(1668,954864287079399575),(1669,1148519072331587750),(1670,71939757146614470372851874),(1671,210015244607547),(1672,1148544910922014895),(1673,628930063954438724548272832666),(1674,963885232645791938),(1675,202318529019949),(1676,11074289821),(1677,7822248238654929674386),(1678,1148547112495603902),(1679,14315164335341316472836),(1680,11544092837),(1681,25233924137),(1682,210015244632155),(1683,77077212282643476689174679),(1684,1148556460089393342),(1685,200564724659903718100427653124),(1686,963883581633183830),(1687,563010433809088553),(1688,1148544913002389663),(1689,1076489519061254295),(1690,139652406460542),(1691,1144027566728003710),(1692,9408915964910835785879),(1693,8818588629354134683806),(1694,9408668240539762811033),(1695,1148518521434792083),(1696,1148531167764930743),(1697,64684910592008178490605609),(1698,70125519893996081396629640),(1699,105015575634082),(1700,1441218405373280297),(1701,53170762860096022305413001884616146948),(1702,2069031107329636091161573891203076),(1703,227055728287763),(1704,9372017962717220421741),(1705,1144019320927740062),(1706,102815747006615),(1707,1071985918763180234),(1708,1144052858179518559),(1709,1117021358837637188),(1710,9371999958764675776670),(1711,7822266264599116611730),(1712,1144053410217951452),(1713,2924865),(1714,1144052860529082552),(1715,1117010363855863903),(1716,14698274978),(1717,1135035757280305188),(1718,1144030862041358404),(1719,9298276034514290409540),(1720,1531363525510807620),(1721,628944875251336107938226593966),(1722,9408830389920309264538),(1723,1612349146919657510),(1724,206720401080441),(1725,102265185853589),(1726,112161260331164),(1727,139651869827258),(1728,1148531167496429731),(1729,990912328102305951),(1730,4381530368947414688892457042763912),(1731,129758144225455),(1732,238048428498969),(1733,1720501515855061054),(1734,16913350765),(1735,9372081023009085210786),(1736,1603421121025130564),(1737,1144052860462088312),(1738,9372081025207638753406),(1739,120409543688351),(1740,76775497467204114469732522),(1741,76775977100566077822804142),(1742,628944875251336105737189810349),(1743,1053959969072562271),(1744,1062978718233223341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475635,get4 s2475635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x368e2bb8571117d 0x36962f08a030ea1 0x33126d3c48b0051 0xb444414da984fa) (w 0x36b616888869b57 0x4043b8816901f9 0x36be0e0827082d3 0x23a26d8cb691491)) (q (w 0x9ac13480370376 0x9c46d482689b67 0x35ee6bd82629b53 0x474138819f00e5) (w 0x7b42a0411d82da 0x36de30e86109b6b 0x256c3da8d5b1141 0x35bc2df875d1322))) (q (q (w 0x36e620c88a09ab7 0x10146adcd8d1ab5 0x8d42864dbb863a 0x131c3038caf0a7a) (w 0x36f658f8b43188e 0x7a22d1c0790b45 0x89469b41e98b2a 0x15026dfc81d0c52)) (q (w 0x12226e0c53b0472 0x370e091822907da 0x21cc6e2caf910e9 0x36a408e84889b8f) (w 0x67c6e1840b1b8e 0x18429d8541156e 0xa419b831300be 0x11ec6dd84050826)))) (q (q (q (w 0x371e04f80369b77 0x17d26bcc75b1af1 0x372e1cc8dc9800a 0x373628687dd0f15) (w 0xc4426286070a42 0x17c09184890bde 0xc4c6d38413066e 0x17bc30d8dbb080a)) (q (w 0x21c2091cdbb1b4e 0x1aac68282950a56 0x14ae2dc8d04852b 0x2644295829509fd) (w 0x16fc672875d0f1e 0x95412d810110e6 0x143c54c81a10346 0x40c0b3816d0b3e))) (q (q (w 0xc7426384890c2a 0x17d4154831308f6 0x7f403d837506e6 0x1cc6b0807900c2) (w 0x101419b83350246 0x48e6dd8da70826 0xc4423d8dbd0a41 0x17bc30d84050246)) (q (w 0x35a2091cdbb1b4e 0x19cc44541678fc2 0x9c214ac89f1136 0x2fac43743118376) (w 0x19cc437452b90ce 0xfec29547e190ce 0x2152295c86710d6 0x16b25f5c83f16ee))))) (q (q (q (q (w 0xe2103c5b5040e 0x3396138844b0622 0x233a6b0c16d0911 0x5d46b04d679ace) (w 0x36ee16888809ac3 0x3392052c0a5006d 0x23a41374ce58826 0x2df4038426f8896)) (q (w 0x373e06888e89b7b 0x2c0a509ca130b7d 0xd944bb4dd18aee 0x97414180c086cb) (w 0x17c1b68dd384c6 0x1c3434b88a49bab 0x6b40ce85410de6 0x1842098dd50346))) (q (q (w 0x48c18e83370626 0xa42f74dd5880a 0x375e0918617080a 0x375428f84050669) (w 0x374a6eac1231bae 0x1c3443a4dd78826 0x6b40ce85410de6 0xdb430c899f1bae)) (q (w 0x33fa386c06100be 0xc4c3864dd789c6 0xdcc19b8dd5063a 0xdce09183350a3e) (w 0x104c6cd807b1b85 0x370429d8ab70a82 0x370e6e38c828e1b 0x36fa6ecc1c104d1)))) (q (q (q (w 0x36fe03a807700e6 0xdca3d4c07d0f51 0x358406f4373880a 0x229c6a8895e9bb7) (w 0x2ebc4554d51863a 0x1e044cd8a9d0a0e 0x1bcc6a88da3180a 0x127c3d680ab1a02)) (q (w 0x34842448dbd04c2 0x304c0618967035e 0x166c438496792f2 0x259c43b870d109e) (w 0x11ec18e83350a3e 0xb142f785cb1baa 0x17d416380050766 0x10141b98da70246))) (q (q (w 0x1c3c57c871a8247 0xece0cf851c86e7 0xc741b98ce11ab5 0x48c189841306c2) (w 0x1bb46eb871a86e7 0xa7c0ce8dd28ddb 0x230c5c288c88e1b 0x1dd43a1898f10c2)) (q (w 0x363427c89071322 0x338438682a90de6 0x17c1b9851f0dda 0xd8418e8337066a) (w 0x48c23d83130826 0x98c07a825c8247 0x1014014812281eb 0x2ea459084988247)))))) (q (q (q (q (q (w 0x11ee0fb82a686e7 0x14ba331c66310b9 0x15c446846ed8e6e 0x1dc0398d5c8e1b) (w 0x147c19a470f80ea 0x2b566d18ad492cf 0x2c861f483ed0a39 0x25ee531857112f5)) (q (w 0x1502670c11f054d 0x291c4ce429b8536 0x232c44988ad1b46 0x151c4bd4d51917e) (w 0x22fc33988ac9ab7 0x15c467c4d5d9126 0x36f62a38da789ca 0x2322659ccb31af5))) (q (q (w 0x369c4524d7b89ca 0x304a6d3c8c9112e 0x36346d34dd5838a 0x375e52f88609b4f) (w 0x48a6edc2811bb5 0x245c55041238822 0x377e53a884a9bbb 0x222a6f0cba91ba5)) (q (w 0x11fc6144de387f6 0x3d600280f49bcb 0x22626f3c2d110ed 0x8dc0fd4de998ee) (w 0x12726f5c2a1054a 0x2c5de449d80c2 0xb7c16e800c977b 0x225c19e88b09bdb)))) (q (q (q (w 0x37c66d185fc9bdf 0x37ce2fd857710dd 0x31ca0acc15901dd 0x5840ac4df5833e) (w 0x37d40dd8d9882b3 0x13b42824d9998e6 0x33e067803689db 0x20526fac2af1a5d)) (q (w 0x1ce43c14df7818a 0x37ee6a4884e9bf3 0x21ea6fecb730b59 0x9e441b4dff9606) (w 0x30c1364e0184ee 0x26444b88cfa9c07 0x381e1e88c669c0b 0x13e2704c18309c1))) (q (q (w 0x110a705c32d0aba 0xe641e144438422 0xcc018850a9c1b 0x38460f780629c1f) (w 0x384e0d9858915fd 0x12c44718c9b0c89 0x21427044af895e 0xeac41a44b18112)) (q (w 0x26440c283d709c2 0x326e3b289170eba 0xa8414f81191c21 0x384459d82c29c23) (w 0x2cd60058b348587 0x384604280870605 0x30f270ac04303b5 0x141246fcbcd11be))))) (q (q (q (q (w 0x22ba5e6c5870682 0x1a3c0314c3d8816 0x385e1cc85408d1f 0x25dc43c4e198d1e) (w 0x38764bb88809c37 0xda2020c04106d5 0x224041881b067a 0x3886255888c9c3f)) (q (w 0x14ea711c1850165 0x295c2444dcb9b96 0x48e09183c294af 0x2ea2712c2370541) (w 0xb3c4714e278732 0x22641958d6c9c53 0x6b40ce8e189adb 0x353e6a7861e9c57))) (q (q (w 0x2e041974e2d9416 0x38be11288b09703 0x97a718c2251149 0x292a0a2c143028a) (w 0x2ec4734a7394e6 0x38d637988109c67 0x219271bc61b0be5 0x138c52e4e399606)) (q (w 0x38f6337889a9c77 0x38fe2468cd90be1 0x123c720c8fb0be5 0x2f8c4714e4391ce) (w 0x16ba5f1c57b0b4a 0x2c142bd8aff0446 0xe6429d42239216 0x284e50986e69c8b)))) (q (q (q (w 0x391e458897710f9 0x225a724c4c30c1d 0x1fa403a4e1b9c36 0xba440e4e4b85c6) (w 0x393e17386109c9b 0x222a728c9f51b49 0x394e44f889b1602 0x387e4118e1f1025)) (q (w 0x295a72ac24f1c59 0x185272bc05f0782 0xe646ab4e5982de 0x5ac0b980fe9aaf) (w 0x23e410982c89cb7 0x397e1ce877c9cbb 0x8fc7264e618b26 0xe743ac4e4d8c26))) (q (q (w 0x1f0627587c09cc7 0x2d122c5c4690b15 0x1e42cf4b458b26 0x9f406f4e6580f6) (w 0x39a65ba885c9ccf 0x1d6272ac3251ca9 0x295a735c8fd08fa 0x4fc0314e6d8732)) (q (w 0xba430a4e6f8432 0x39ce17386149ce3 0x21ea625c07b1895 0x15bc4554e758836) (w 0x39e60c288469cef 0x214273dc3e70745 0x15ec5844e7d94be 0x355c3be4e7f848a))))))) (q (q (q (q (q (q (w 0x1a340d4477d88fa 0x1d026abc6ef0d1b 0x3a0e2d78e818e6a 0x23f423e85631b69) (w 0x3a1e1c88a569d0b 0x160645985811159 0x271a744c19b0071 0x97c12e80ab0346)) (q (w 0x11840b449c78656 0x36fa0b4c0bd0506 0x10440388cc10336 0x36fe13f8ced0826) (w 0x106c51bc1a3146d 0x9fc746c9831d17 0x1dcc43b8a1b162e 0x3a3e45385530bba))) (q (q (w 0xe7472f805f14ad 0x18543be82e91b02 0x1d242a98df50ada 0x1df6208841310aa) (w 0x1dcc50d8b171d19 0x1df63be8e8d93a2 0x14841128e8f04fe 0x60c5e183009d1f)) (q (w 0x24311824b1726 0x944127880b109e 0xc9454e8e0f0d02 0x21ac2718a1b09f2) (w 0x18e44f28bc39c16 0x1ddc3bc8a1b122e 0xabc62b8e7f0ee6 0x138c74788690aa6)))) (q (q (q (w 0x2e92747c5230a42 0x185412e8d81033a 0x297c4c7856d0552 0x39d25d2c7450ee6) (w 0x286c58b8983146e 0x104c20886e7174a 0x154c432885104fe 0x8942908e8f1112)) (q (w 0x21542b78df48dcf 0x2e9613f8e8d1142 0x21a411182af1785 0x245c31c89e5174a) (w 0x1dd43bb87791436 0x36343798da50ee6 0x2e9629185210dce 0x245c21b815509b5))) (q (q (w 0x12b43b987771336 0x1f6c2b781390bba 0x203c441887d10f6 0x1b9c6c68ba50f3e) (w 0x6bc49788748dcf 0x2a741de869b0186 0x15dc2fd87811336 0x1c21dec8d11ab2)) (q (w 0x304c6d9819b01a2 0x2e9613f8d8112f2 0xe745a28e571cbd 0x1c6c5d2807b0b26) (w 0xef443a84130822 0x225a1dec6e70a42 0x318238dc8b10866 0xc940e58009051e))))) (q (q (q (q (w 0x13ec57f82510a5e 0x1cdc31c8a270a9e 0x1d3450d8a9d0d02 0x92c52f87450e86) (w 0x138c41787fb0f7e 0xef4464856f1b1a 0x1b9c44388a510c2 0x1b9e6c382f0877b)) (q (w 0x36644978c1302e6 0x36661128888968b 0xef26d9cdf510a9 0xcac44c43bd8816) (w 0xdc4974e75914e 0xb2c64a88f69d1f 0x32564978979035e 0x226a4efc9df0a09))) (q (q (w 0x1cae450888b0e56 0x232a748c45311b5 0x2082749cda30ade 0x3a56309860f1896) (w 0x15aa1dec4050779 0x1ec2d14e978782 0x3a662bb88d08b47 0x1d5a74dc2e7179d)) (q (w 0x92c425844d189e 0x2c2e5858db2889b 0x22ac6c58ad1175d 0x1db44cd8951118a) (w 0x102c46189d10ee6 0xef443783bd0a42 0x2e941b68e60989f 0x1dac12f84130822)))) (q (q (q (w 0x106c055886f04fe 0x154c2ee8773162e 0x1c26d9c89f1186 0x21bc730c27f13f6) (w 0x36cc45f8c110346 0x286c58b841b0156 0x154c29085dd0ee6 0xef444f8c4f1186)) (q (w 0x2ec66043bd880a 0x17ac648825f0336 0x2d14655856111ce 0x2d1653984130822) (w 0x2ebc04d8b9311e5 0xcfc4cd8681122e 0x2bcc3c087850362 0xb4458184ab08aa))) (q (q (w 0x1e6c40587d70aee 0x155c2aa84e310ee 0x12ac60d48f390d6 0x21dc4358c4f8aee) (w 0x23ce432884f11e6 0x102c53985cb168a 0x249a6d9c521077a 0x232c2a38a5f183e)) (q (w 0x2d1e2a38b469d3b 0x220c255824b1ab5 0x356e43e888910a2 0x297a74fcbaf1159) (w 0x2ebc42b4ea18a8e 0x24bc0618e9f1d42 0x2a745828507035e 0x2c0c3c087831336)))))) (q (q (q (q (q (w 0x2ac5304ea38de6 0x68c52f8e610e8a 0x229c4658e9d0a8e 0x3a4c6ad8ea310c6) (w 0x36cc290840b14c3 0x36ce10d825c9ab7 0x23ce6ad840b11e5 0x2c026adcd8314ad)) (q (w 0x38346e44a47948e 0x21e42558a969cc3 0x229a74ec87d10f6 0x2232751c89919f2) (w 0x394c5fd8e21086e 0x1e0450d899b153a 0x32540618e9d1606 0x1bcc6a885471d46))) (q (q (w 0xcac2954c959d26 0x2a7472988670dba 0x14ae2bb8b030f02 0x14ac43e8a4710f1) (w 0x10cc453452b8aee 0x291e29588b31132 0x22fc6d185471835 0x216c2058b45158e)) (q (w 0x14841de888104fe 0x21ba6a8c8f3118a 0x314a479cd5111e6 0x2ebc26f80ab007a) (w 0x266c48b841d06d6 0x17c2629cb170dba 0x123447e80050436 0x17bc1778d5a9aa3)))) (q (q (q (w 0x1c2729c6170c26 0x35446768e9504fe 0x184c41083e71ca6 0x23cc30b8a7313e6) (w 0xdea1dec3bd0a42 0x10141de437b8b9e 0x21145e28e1c91e7 0x220446188c51b76)) (q (w 0x394e484825e978b 0x3025e2c2831789 0x1d7a752c0a1027a 0x104c2088cc11d12) (w 0x3aa610c80629d4f 0x97c130836d1cdd 0x2f2c41c4e6f9d4a 0x21dc4bb87790c72))) (q (q (w 0x2f161398bc49797 0x174a755c4630bad 0x2f2a756c61911e6 0x3664139827f0506) (w 0x366613f88749797 0x2f167568bc51796 0x260c0d184130ebd 0x154c2ef87731436)) (q (w 0x3a3443d889f055e 0x22445528ea69797 0x245c27083fb10de 0x274442281850eee) (w 0x21a25e5c8f31796 0x21ec44f872b0efa 0x23cc2eb846308b6 0x2c54448472b978a))))) (q (q (q (q (w 0x2f2c231872b1d1a 0x2f0a395c8f30bae 0x245c31c8223138a 0x1ddc3bc85531436) (w 0x274415787730eea 0x219427188690efb 0x21bc395827f0816 0x1c6a395c72b04fe)) (q (w 0x1c6e461845b08c6 0x1c6c2058ea710e9 0x1cac45288f30bae 0x174a38dc72b1b32) (w 0x38c4453472b84fe 0x2f1662586149787 0x2f2e6e0862d0a81 0x3a52506c4ab1419))) (q (q (w 0x185c2e98a7304fe 0x33e26ccc71b11e6 0x10cc44c4dc18a8e 0x38c645388b3118a) (w 0x12ac26d81851071 0x3a365818785122e 0x291a74ac27f1d4d 0x15a2523c2831d56)) (q (w 0x88c4714ead876e 0x21c431184bf0a8e 0x1a0412782511072 0x27144cd8341067e) (w 0x2a744de80331436 0x21ac4378b0517fe 0x219458187810f06 0x366437988771b46)))) (q (q (q (w 0x291c25fc40b1d2a 0x1c92523c8f31b32 0x291c4374eaf8de6 0x92c1228348948f) (w 0x12a425687451bd2 0xfec3de89df153a 0x15bc275833d123e 0x1ffc41988cb1132)) (q (w 0x22421a4c8b3118a 0x325444f88bf1b82 0x118c1a48da30de6 0x23cc52382810bae) (w 0xd2625f80e51b32 0xd244efc28303a9 0x21da1a4c8f3097e 0x3aaa25fcd991d2a))) (q (q (w 0x23cc25f8a478506 0x3a3225fcd991c62 0x3256437886b0aee 0x291c25f8e9510ca) (w 0x3a5464a4de991e6 0x2d142954c95897e 0x37a474e8c950506 0x1c6c1a48d99097e)) (q (w 0x1e0462987848693 0xfec6c5832b0506 0x36ec5638891192a 0xd24440889f1156) (w 0xd2620584bf1bd2 0x238a25fc4ab1635 0x6d4283452b8af2 0x5f426d41b58af6)))))))) (q (q (q (q (q (q (q (w 0xc1258dc4ad0e37 0x187a5a2c085010e 0x191450588e3036a 0x15e10e805698a7) (w 0x319a224c4491989 0x1f45174c67874e 0x32561d38e06945f 0x3a4a662c4310415)) (q (w 0x16547254d998a02 0x33962088ce49bd3 0x6d21b9c06106e5 0x18460741b589de) (w 0x32c60fb8cb0981f 0x2fa206cc59901b1 0x5bc08e4be98036 0x36160b68d84823b))) (q (q (w 0x249254dcccf1535 0x9dc6a1492588c6 0x2666780089a87 0x28c200ec01d07a5) (w 0x8dc2a18d87076e 0x132c232851d0a1a 0x392462389af0c1e 0xb9c06c43d38b1a)) (q (w 0x2fa60428be881b3 0x3352703c40b1d4d 0x36c6934cd584ee 0x38c61dd824c9a4f) (w 0x1d22724c56f1141 0x343834749801a 0x3702725c00b001e 0x3c3a44e8d8ade)))) (q (q (q (w 0x153c1c647498016 0x2f3c6b44e939002 0x9fc74ec2e71d2b 0x1d24755c8691d4f) (w 0x3ac61a484c7098a 0x2b8443481af1825 0x269445382d1093e 0x3ac61a48eb10f52)) (q (w 0x2ca3bec77d10e9 0x187c0c28eb38cb6 0x9441278b9309b6 0x106420d8bf91976) (w 0x266c340891712d6 0x25dc3b98777162e 0x25c45448e529d6b 0x3ad275bc9591513))) (q (q (w 0x34b275cc349093e 0x131c3be8eb91d4e 0x207275cc349098a 0x13143be8eb91d4e) (w 0x7a3bec349098e 0x153c27d82511726 0x1d2c50d8681122e 0x2bcc52f833f0e8a)) (q (w 0x213c753c5470ade 0x29cc40587d710e2 0x33b47034eb990d6 0x1df430b8eb904fe) (w 0x21d23bec349093e 0x1df443b8eb9844a 0x21dc5a388709d77 0x35ce6b98dca9d7b))))) (q (q (q (q (w 0x35ca627cc4f10ed 0x213c75e8c4f0a8a 0x3aec6f387ad0f52 0x21ac1a48eb10efa) (w 0x30c64b8780989f 0x18645b38a609ae7 0x1e8405d80f3133e 0x714008819f04ce)) (q (w 0x26943d68c1312f2 0x313c1a4877d0f52 0x3a74553477d9d62 0x9fc1a484c5098e) (w 0x1c04485869a94c3 0x25e40d780c3175e 0x1ea444489a51826 0x1df443e886514c2))) (q (q (w 0x2ac3b5477d8692 0x1dcc530cb170836 0x184430b88c312ee 0xb9c5e78c13047a) (w 0x131c314886f04fe 0x227c4408349098a 0x30c4bc886e979f 0x1f343c0899b175e)) (q (w 0x313e3d488c5134a 0x1df44558881179e 0x1bca3bec349093e 0x1df25e7c61714e6) (w 0x61432e4e9d89c6 0x136426d809307ea 0x106c21b8b931636 0x1ddc58b899b122e)))) (q (q (q (w 0x1fbc4618e1d0ee6 0x18a410f8bcf1046 0x313c24f84c5098e 0x3a7444f88ab1102) (w 0xd261a4849f0efa 0xc943118e7f11c5 0x1a0420c8251049e 0x12a42568773162e)) (q (w 0x19761578eb512ee 0x6141c183f109c1 0x9f44248469008a 0x20ac3dd865c8efb) (w 0x221445788c10fee 0x136a32ec3491146 0x217a5e7cb931c46 0x20ac3fb88c71d4e))) (q (q (w 0x3402627c8a3115e 0x18242258b4107b6 0x9b4135823b05d2 0x1a0c19c84370186) (w 0x2d621edc5bb0936 0x2c6c26d833f030a 0x265c3898437086a 0x381a24dc6f112b2)) (q (w 0x98452b8d211a7a 0xb142f680ab0732 0x394c20d82c7000a 0x1fdc3dd88a30936) (w 0x93c1288a7310e6 0x344703449b910a 0x125a0c2e904d6 0x381a5acc2c71cda)))))) (q (q (q (q (q (w 0xf6a711c8e70176 0xf6e53988730936 0xfac38288ff01f1 0x206419c835d086a) (w 0x11442f824b0822 0xf6c13e884908d2 0x313c54b8895077a 0x197446688af10e6)) (q (w 0xd2446088851146 0x104c3d08ce481f3 0x131c37d8e9504fa 0x29cc07c860b098a) (w 0x23344608873189e 0x3e61a488850cba 0x1ce41118bb11d25 0xf6e2a3856f120e))) (q (q (w 0x94454e880d11ed 0xf6c52f86570e8a 0x151c393832510be 0x1eec23688c70ade) (w 0x228c46087f71056 0x126e45784ad0952 0x110c00285eb1c2d 0x195e539826104be)) (q (w 0x110c0d588f51b85 0x23f42f485ed04ba 0x388c2fa46fb94e6 0x195c37d8b4116b2) (w 0x127c43988850936 0x245c3be449b8692 0x297c393874b063a 0x15bc7468547112a)))) (q (q (q (w 0x217c46088a3118e 0x206461983828caf 0x110c34b88f5063a 0x104c6af46978346) (w 0x123c2f485ed0d2e 0xcda34bca73008a 0xf7452b838300be 0x20641ae807b07c6)) (q (w 0x10cc44a86970822 0xef446088af1146 0x195c022834908d2 0xef4439849b04fa) (w 0x197446680f9093e 0x17a40f440f98692 0x3e20f4c47911fa 0x3e61a488c109c6))) (q (q (w 0x77c180817d1029 0xaac04c82930402 0x187c3138a0b0cfa 0x1fe43928251049e) (w 0x228c3fb882b0f76 0x2c5c236833f0d56 0x245c5c987870c72 0x266c21a8baf0f0a)) (q (w 0xb443e6877f0f02 0x22bc4678d671182 0x221446080f909c6 0x15b43f440998692) (w 0x3e62ff85fb0596 0x1c520efc82d04e1 0x127474b4201992e 0x2e3419f832e8527))))) (q (q (q (q (w 0xd26271899d0a0a 0x164c1dec91d13dd 0xe7c2a143dd873a 0xe7e2ca81f51bd2) (w 0x11ec23cc4111b2d 0x484637449b823e 0xb9424d439f873e 0x197671f85ee8caf)) (q (w 0x29e233ec49f1939 0x1a5e019802f0062 0x247a355c2450b5d 0x1bee2b783fb15b6) (w 0x1912382c33d1571 0x155c3f2477d9c12 0x6060c084da902b 0x20662d78a3b0609))) (q (q (w 0x32f40be84ad09bd 0x1e9c4458de30cce 0x184a416c7e3102e 0x1ec247ac4c705ca) (w 0xcfc27647b1867a 0xfec65e85b489db 0x2b6e61481fa933b 0x112c474863519a1)) (q (w 0x14b40cc84f08c6b 0x18bc3778c670a62 0x66625484ad0ca6 0x25ea151c4810545) (w 0xe474744818496 0xbca278c4130822 0x25f42088d691b2e 0x367459d4b419d4a)))) (q (q (q (w 0x2d025acc1ad0436 0x2d6463f825d0506 0x363a5a0c4f1057e 0x16f404c8b410822) (w 0x374c6ce8e2a96b3 0x339c152811911ce 0x30a60fb8011057e 0x254433789271189)) (q (w 0x177c3b9876d1436 0x31c458682a910ea 0x15b43d68489023e 0x151474b83b7123a) (w 0x6ac6df8e2b0d1e 0x30a430c81f70346 0x19be2de809916b2 0x18f23d6cbc3113d))) (q (q (w 0x36fc0e3823b047a 0x30a430c866f0342 0x16f404c8b5903ee 0x13c6278867e8c7b) (w 0xe7c00684c10935 0x18f41ee84f10cdf 0x3782278c5bd0132 0xa94030805d0886)) (q (w 0x368c301463d9bd6 0x86c23f836096b3 0x18f408c8dd3035a 0x16f404c82bf09e2) (w 0x25446f8463d8826 0x22845a388549787 0x12ac5ac4c33914e 0x31be2558df2989f))))))) (q (q (q (q (q (q (w 0x1444221825b0549 0x320c3b58ced1a12 0x31bc43b425b84fe 0x21d42ee876d12a2) (w 0x18f46c6861904b6 0x96e27885bd0132 0x368c5ac89bb158d 0x231456188ca8c7b)) (q (w 0x266c48587810c7a 0xfbc19c84390e02 0x37b424280c30776 0x24bc1b083b70596) (w 0x23f43478ce7054a 0x9740d5819d0336 0xafc278849504fe 0x125612d85bd0132))) (q (q (w 0x339c1658a43189d 0xbbc6e981a3033a 0x4437983610a8a 0x16f404c82bf09e2) (w 0x6ac6e9463d84b6 0x1a3e008848f11fa 0x1254347863d10ed 0x96c2de8099057e)) (q (w 0x2c142ee8dd684b7 0x17ec3bf878312e2 0x12566c68da30956 0x18f65018aa314bd) (w 0x234446588631b32 0x96c6c68495118a 0x340c6e9425b89e2 0xbbc47e8d51042a)))) (q (q (q (w 0xafc30b85f10be6 0x321424f8904892b 0x1dac0e280ab047a 0x25e4061827f011a) (w 0x16f404c825b05c2 0x175c1f08122920b 0xe4423f80f3190a 0xa9c6268071098a)) (q (w 0x67c0cd8267174a 0x25e44828011002a 0x159413f82e1011a 0x16f404c825b092a) (w 0x39e433140f389e2 0x99e61b87568247 0xf6c482c9171635 0x1ddc192808907ea))) (q (q (w 0x280c4708b130eea 0x21d434b88710ade 0x3634236886f0de6 0x16f404c825b092a) (w 0x18f2079c0f309e2 0x228445288550ade 0x12546c680f3113e 0x13c42de809904b6)) (q (w 0xe3464a893081e7 0x38bc6148b4084b7 0x22cc45585bd0132 0x77467343db81e6) (w 0x1cd45e1891b0596 0x9740d184fb0e3e 0x151c15f84eb04fe 0x22cc2de809910d6))))) (q (q (q (q (w 0x22ac1ed88ad0b02 0x22ac4598e2f01e6 0x11e469643db81e6 0x11e61cf83dd0cde) (w 0x246c1c681911aad 0x260c52f8d170f82 0x286c5828739064a 0x1dd467f83f907ea)) (q (w 0x22c46668b130ee6 0x22b424a8d8d1cee 0x22ac1ed84e308f2 0x26423680f31136) (w 0xb2c22a40f38b7a 0x230c2a98a00871b 0xa8c6d043db8f5a 0xdc01c826c8547))) (q (q (w 0x11e6721865c88ab 0x213a079c40b01e5 0x21c2240c8710902 0x3a8442d44958a8e) (w 0x211c53a885c89e3 0x13c445f45819126 0x39e45b984e08c7b 0x39e45b984de8cbb)) (q (w 0x1a5e22b899e8cdf 0x277a38fc9d11185 0x61441b48e18a46 0xdfc1dc824c9263) (w 0x1cbc3b943b98702 0x290e71282a48e5f 0x1edc3f988270ca1 0x2b1e56a85dc8fe7)))) (q (q (q (w 0x2b5602f805d0ad5 0x2d0643a8d2f109d 0x2d6643b8eb910dd 0x22aa5d2c2251089) (w 0x104403a4bc39c5e 0xa9c614c41303e2 0x2c8e59185fe986f 0x46409084431ba5)) (q (w 0x1222627c2a1053e 0x2ea414c8057076e 0x21845a388c898df 0x13ac2974c9791a2) (w 0x340e5d2884a993b 0x36343798a390bcd 0x145c1f585189473 0xf9c1f1851487d7))) (q (q (w 0x14642ce85149a13 0x34be55c88929a2f 0x219c43884e519f1 0x379447e4cf990d2) (w 0x17d414d84889aa3 0xa6e16185610732 0x123c47381ef0545 0xa8e2468cd911fa)) (q (w 0x14746e6819f19c1 0x16846148ce69aaf 0xd643878d571b1f 0x3cc14d84130822) (w 0x67c6708c2e9b3b 0x363c617c517037a 0x367428f84110e1e 0xa6e07984130536)))))) (q (q (q (q (q (w 0x338646584e51d45 0x313a6c7c5711141 0xa6e14d848d19b2 0x1d247258b151039) (w 0x36761ac8dcd0b22 0x3269dcd3b1b99 0x34ec01d87e90b22 0x126c2088d9d0a3e)) (q (w 0x3aa26d0c41301e6 0x464243829f0786 0x168461b8c2902ce 0x3cc38783351aae) (w 0x36842b284130822 0xd626dfc3ff0536 0x36fe6df8dc38822 0x146428a823d0b41))) (q (q (w 0x30a412a829e9bc3 0x1c3c61785a102ce 0x147c2e98de10696 0x18640798da11b7e) (w 0x36720b3c29b0826 0x3cc24d8007001e 0x244c2d04c298826 0x10443878d5708fe)) (q (w 0x104c6148dc301e6 0x244e14d81670526 0x3c006803b1a75 0x1e209849b000e) (w 0x30bc23f8c6d0b41 0x1c6f0834b0e1e 0x59c14989130a3e 0x1e14d841301e6)))) (q (q (q (w 0x163c20887e900ed 0xf9c6ed41678826 0x6fc52d8a9904d2 0x21ac25584808537) (w 0x244e15f8c4e8903 0x367a614cb9b1125 0x25443e585ad0ae2 0x1dd43b683f1160a)) (q (w 0x2ea42f083910786 0x3cc14d8c4f0552 0x36546d385651b1a 0xf0c5d48c4e98db) (w 0x15946368d1507c6 0x104403b83351226 0x1c079841302ce 0x2d0c151829282cf))) (q (q (w 0x15b43b78dfc8547 0xaa40ee819f0a3a 0x1dc23f82a1054e 0x1dd458284130822) (w 0x36546d38d8d0bba 0x244e6a880f30546 0x388458a8c6b1141 0x7740cf8c130f96)) (q (w 0xd4c01d847f054e 0x1db439c89511226 0x36546d385dd0eea 0xa8c6a884131b1a) (w 0x59e00380f302ce 0xefc1b08d8d1681 0x2c9c1548b83066e 0x104c20880770536))))) (q (q (q (q (w 0x163c2b683eb069e 0x59c28f856707c2 0x1c079807d00f6 0x540148b828537) (w 0x159c1f0829b13de 0x3cc0b3851f069e 0x102c003807d00f6 0x34ec6cd8d9c800f)) (q (w 0x3cc6b4803b0f16 0x28f444940298822 0x25844644167911a 0xec28c429b915a) (w 0xcde20882a38072 0x1e2e070818b02f1 0x11e417985cb04d9 0xdc387803900e6))) (q (q (w 0x104c19b84111ad2 0xa9408c88e68073 0x2cf474281f70bea 0x14b46fc85fc866f) (w 0x67c15f82a48f97 0x3cc00380391227 0x2cf611f85a092c3 0x145c232811f12c1)) (q (w 0x3cc01c8337167a 0x47c4894961800e 0x147c1ac8dcd0a3a 0x102c19b8b3d12c2) (w 0x3cc2098039002a 0x245428b4039800e 0xa8a489cd1708ca 0xa248ac4110826)))) (q (q (q (w 0x1044209840b00e6 0x104c38740298072 0xa607980290822 0x389c6c180570a81) (w 0x244c08f81f7054a 0x2dfc431470f81e6 0x18e40918bf712c3 0x177c3b6877912a2)) (q (w 0xa946c68c970552 0x145c1ac819f08c6 0x9cc3878b3d1bc2 0x186420585d10ba6) (w 0xb2c0798913023e 0x1c01480150072 0x8646378e188e1f 0xa94658850f0342))) (q (q (w 0x7dc2058d9d023e 0x540088039000e 0x3cc387851f0052 0xcac5fd8db896ff) (w 0x1dcc7108a1b162e 0xa9415485e11646 0x373428e811f033e 0x369c20583591866)) (q (w 0x2dfc59e8d8d1b2a 0xa400a80110596 0x3cc387851f000e 0xe64f780298072) (w 0x23f466c81eb0549 0xf8c52d41eb891a 0x7ac244470f87ce 0x13ec2728e9e83d7))))))))) (q (q (q (q (q (q (q (q (w 0x17f43c08a1b1336 0x2f6c74f4b2399c2 0x257a5bfc5711a5e 0x2264465832b09ca) (w 0xfbc19c8c3316fe 0xeec0558b230ada 0x33042b480c30202 0x172c2a2821b04da)) (q (w 0x17cc2fa81a30b92 0xa6423f81870342 0x1c3c0f58119053a 0x6fc1f5851f008e) (w 0x1f403d82cb05e6 0xcdc20580110052 0x7ae003803901e6 0x59a14ec58f1239))) (q (q (w 0x2c5c4a884190656 0x369c2ee87730eda 0xa746c68d951866 0x1c3c1f5851f0816) (w 0xb2c07982f3037e 0xa403e807b000e 0x1f2a003c1eb0072 0xa72014c4e50ae2)) (q (w 0x15c44494039873a 0x7ae6088c2882cf 0x344a14eca5f10c5 0x1ec4f78485037e) (w 0x1c0798b2100fa 0x8d411c8516866f 0x257e56d82a68f97 0x104c20887a5000d)))) (q (q (q (w 0xd643ee47a58816 0xa9c489823f0a3e 0x311256dc00d03e2 0xa9c23d819f0b42) (w 0x1e9456d807902ee 0x3cc208840b090a 0x2282003c337000e 0xfb428a43379a5e)) (q (w 0x1e44af47a587d2 0x2c8660f8bfa95b7 0x2c8e2cb83530a29 0x2c8c4898a23001d) (w 0x2c8e00380f30546 0x2dfe08c82991ba5 0x1de44298d891079 0x225a5edc5dd162a))) (q (q (w 0x2faa226c861089a 0x179c3bc863917b6 0x225a5edcd8d089a 0x1dcc19b85e717f6) (w 0x1bdc58b89070dbe 0x244219bcd8d0836 0x22944c785e79546 0x363419b88551bc6)) (q (w 0x2f6c14182610156 0xe45bf82a50552 0xfac0cf819b13e6 0x159c19c86150596) (w 0x3cc00385970a2a 0x288a19bcb23001a 0x13946e04b7f85c6 0x16345fbc70917b7))))) (q (q (q (q (w 0x14343a48e4b0ada 0x2dfc4f78c29801e 0x147c20980f3000e 0x3a9412f4c3381e6) (w 0x46414c818701fe 0x27a40f54299808e 0xa9419c82a9089a 0x68c0cd819d0a3a)) (q (w 0xe400385970ebe 0x5140c3444d81e6 0x38143a18910828b 0x228442a8de3114a) (w 0x3fc0798039089a 0x102c0718299028a 0x18542e485cb1b1a 0x165c4d6803913e6))) (q (q (w 0x147c0238c33001a 0x3cc5bf8413066e 0x3c1514039800e 0xe426280f31ad2) (w 0x166461740e3800e 0x1d8214cc00d0982 0x104c07142a38506 0xe426280f30532)) (q (w 0x307c48840e3800e 0xcde2a38bfb0533 0x21544458a75107d 0x13146b48c28889b) (w 0xe407980e30a3e 0x16643ee49e9800e 0x307e00a800d06b2 0x30a64308ddf112d)))) (q (q (q (w 0x147c60f841313d1 0xe426184c501c6 0xc8a01cc00701e6 0x2c8c26286350b32) (w 0x38e01c800701e6 0x18d468885cb19bd 0x3cc0718c33098a 0x38e003803905c2)) (q (w 0x23428b85cb0c21 0xb8454c81bf1a0e 0x2c8e13f8d1093d3 0xe44f4841301c5) (w 0x2b6a01cc00701e6 0x27a608f80e385ca 0x37f452f8cfb10c1 0x2c5c4838b050ee6))) (q (q (w 0x2b6e6c6841b0dee 0x2b6c450876f1149 0xa8c14182610156 0x67c15e8c130f16) (w 0x102c15481dd033a 0x104c4f482a1054e 0x185458f86170ada 0x131c172811f11ea)) (q (w 0xe607980070072 0x1daa2c8c5910a85 0xc5c68b49e99a36 0x163c72f4adb9a12) (w 0x30ce26289ac985f 0x1382622c46111b1 0x8a627c3fb0e26 0x260a011c00b001e)))))) (q (q (q (q (q (w 0x131c0074c6d9436 0x6146274c6f898a 0x14462888270992f 0x36ba658cd271825) (w 0x165c5e24cc185ce 0x33861ac8514978b 0x2f7e2d68a5f17bd 0x2c1439c89191bf9)) (q (w 0x145267dcda50eea 0x131c2864d07862e 0x30042df4d13898a 0x20044644c018a8e) (w 0x263c48c87509a2b 0x24664b887371a2a 0x16fa68ac21d1d59 0x2c6c32747c98f92))) (q (q (w 0x2aa655488909a2f 0x396268dc04701ed 0x20944374d279cca 0x195c5de4d3b8c52) (w 0x1484022837c8caf 0x35461d584d886fb 0x2fc66e4800517e1 0x248617a892118cd)) (q (w 0x11da6abc1dd0a61 0x24ac4dc4d9b8b2a 0x36764dd88c29257 0x1852188c2e70621) (w 0x247c44f4d9f85ca 0x30da6d0c89b1116 0x9c44394485890a 0x10dc47b80c3035e)))) (q (q (q (w 0x121261bc6fd0e5a 0x36bc434448585c6 0xb9c4344daf8186 0x16fc67a8daf1b73) (w 0x101424f84c31136 0x69c06487e499eb 0xc94428801f1222 0x2ecc2a38a290a9e)) (q (w 0x33044274daf843e 0x1c941928251003e 0x13945d98a290a9e 0x36bc2df875d1322) (w 0x1d8c58289911726 0x25644b58765122e 0x10dc0618bf90eba 0x33062df875b132e))) (q (q (w 0x127c3b2891716a2 0x33d62428cf50b7e 0x36be0e082e71b51 0x33d62618cf510d6) (w 0x10d419c87dd1ad1 0x265c67a88ad1b7f 0x130c24f85bf0eb6 0x36bc4394cf58b32)) (q (w 0x33d667a8daf8986 0x16bc0c7824911e1 0x151c2b788f714be 0x27146d08b930a9e) (w 0x1d744c88aa91aba 0x265c3b1890b160a 0x1d9448b8b510eb6 0x92434648f18b7e))))) (q (q (q (q (w 0x297c2d7818f0d9e 0x28a42b788f70692 0x228444f85471766 0x242c582875d1322) (w 0x1f021a4c5bf0ec6 0xc43786ef04b6 0x21943928251049e 0xdfa12dcbf90e6e)) (q (w 0x9f42908469008a 0x121412d82e704d6 0x151c514831d064a 0x2644379846d0a9e) (w 0x25644b5821f11e2 0x30c21a83390eba 0x265c24f8349086e 0x101426185bf0eb6))) (q (q (w 0x1141dc437f99ea 0x9ac13e852108d2 0x30c1bf887105ce 0x23c421a84370672) (w 0x1d6c4cb821f098a 0x127c67a84c30b7e 0x92436a437f880a 0xc941fa85af0686)) (q (w 0x2b0c6008b8d0a8e 0x39dc64f8e8d1726 0x22ac3d5889b115a 0x242c48b8b5106fe) (w 0x1d8c3b28991160a 0x127c37985bf0eba 0xdfe2618cf5080a 0x6bc47b8a8f1089)))) (q (q (q (w 0xb9c135827104fa 0x10dc06187631216 0x1a362df875b132e 0x101426184850131) (w 0x3aac1bfccf506fe 0xfec19b4485880a 0x1b5643c8851066f 0x213c5fd83fb0531)) (q (w 0xa66591854710ce 0x185c43a8bbb1b49 0x20e40c2891319be 0x127c14c851f0546) (w 0x131c01c84851646 0xdfc20280f3098a 0x3cc59188708533 0xa661bf8299080a))) (q (q (w 0x391a1bfc9731b49 0x1d6c4b88997086a 0x2c6c10144858eba 0x138c75a42039726) (w 0xc9400f8c1091e3 0x280c4b88c3692e7 0x271646388cd115e 0x265c2ca849f1b7d)) (q (w 0x36a2554c2990eb6 0x130c554886b0382 0x2aa43058a729553 0x2aa66d785bf0532) (w 0x10d41578b2f0bbd 0x16fc4578885119a 0x32bc2a28339090a 0x1874623823b1b0e))))))) (q (q (q (q (q (q (w 0x130c1cf849f1552 0x6ec6554aa98532 0x372c6d484130822 0x7a417385950986) (w 0x120c2a141e9904a 0x131c262867f0452 0x7a4597c2990b2a 0x80c5e441e98532)) (q (w 0x2c6c26c8d510fca 0x25ac4438b930832 0x2f264bb88748407 0x391c1a08b510406) (w 0x25644b889170066 0x16fc3ae8765090a 0x18744128d3b10d2 0x7a426284c7043e))) (q (q (w 0xa641cf8aa90132 0x7a6202849f0986 0x32bc2a1851f13f9 0x130c11d82371226) (w 0x3cc2ca84c7098a 0x10144344203880a 0x27f60178668890b 0x70428b85cb1a21)) (q (w 0x3cc1018c470b2a 0xa640f48b2f080a 0x131c2628cd083d3 0x181c3068bbe8407) (w 0x131c26288e91a26 0x2cd214cc1e90406 0x9c2554c4e31d4e 0x2aa43848a730c16)))) (q (q (q (w 0x112c2618d2d093e 0x2c01a802b11d2 0x18d4553800d18de 0x131426387490406) (w 0x13142638629080a 0x2a9a015c1e90532 0xac40e863511e2 0x1d2424f82990c52)) (q (w 0x7a42618d2d080a 0x288a015c4c7098a 0x7a601584051b72 0xce46578cc110e1) (w 0x16fc3ad8997086a 0x8ec5bf88731016 0x7a40158a2305ce 0xa6615586448407))) (q (q (w 0x37ec47187f918b6 0x256431c88651016 0xbc00c875d0ece 0x147419c8a7d0b7e) (w 0x8ec17382cb043e 0xaac17e44c38b32 0x13167088cbd0c8a 0x12b426144c798ba)) (q (w 0x1fe426344c38952 0x1d743b389590c72 0x130c17388729553 0x288c5bf81e90406) (w 0xd2445141e98056 0x130e4188d448407 0x80c2ca8e7310d1 0x2cbe20281e90056))))) (q (q (q (q (w 0xb8c5dfc02b0c29 0x30dc11c8ce6986f 0x15b40cc4c3785c6 0x9444378e730d1a) (w 0x220451485471d5e 0x264410f8823117e 0x1d744ac896b0e6e 0x16fc3ad899717f2)) (q (w 0x13e42a7825a98df 0x265c4c8868d092a 0x1d744ac896b0eb6 0x242c561833f0de6) (w 0x6da12dc5bf0ec6 0x1a542a3818f19aa 0x2ffc12d84ad00d6 0x264410f856f11ee))) (q (q (w 0x24ec5fc875d160a 0x265c236802b18de 0x1d8c48586f30eb6 0x7a461b80990b7e) (w 0x1a3659784050862 0x1a561348e6704e1 0x39cc209859d05ce 0x1f4015868d10e2)) (q (w 0x238a2cec43100f2 0x213a263c96b098e 0x238c32285570eaa 0x2e4c1a087f91636) (w 0x1d9448b8991086a 0x2fe43ae895912d6 0x39cc2df875b132e 0x2cbc04c802b0b2a)))) (q (q (q (w 0x87c202843103d2 0xb2c46a84c68d1b 0x12a443287f90c2a 0x1d9c31c868d095a) (w 0x265c5fc875d12b2 0x39cc43785bf0eb6 0xac04c859d0b2a 0x10c40f48b2f186e)) (q (w 0x245c258821f080a 0x30dc04c85bf0eca 0x1676202843103d2 0x21d2346c4130d29) (w 0x2b0e3ae89711b4a 0x23224fbc9f71141 0xb8c694498f931e 0x230c50188be965f))) (q (q (w 0x16740158b2e986f 0x8341048a5c965f 0x25644b58c5b1416 0x27da104c5bf0eba) (w 0x1674452802b1b36 0x66412d49f7880a 0x221c513856f04a2 0x264410f88c9105e)) (q (w 0x2fe44ac896b0e6e 0x1c946c6875b132e 0x17742df875d0de6 0x1d744b8871f1b1a) (w 0x39cc6e241998b7e 0x167423681990b2a 0x27dc0f4802b165e 0x96e56185be8333)))))) (q (q (q (q (q (w 0x1ce43778c670f81 0x12a425687750c5e 0x27146b78a030a92 0x231c41587f70862) (w 0x2641cf82e3119a 0x16740f481991182 0x87c202846d0862 0x288c173886a8333)) (q (w 0x21ac173868c83d3 0x1d8c48588f7035e 0x22b40f488ab0b7e 0x102c0cc80790056) (w 0x21ec55c887883d3 0x664205886a873f 0xac0f485951ce6 0x7a40cc8c3c83d3))) (q (q (w 0x145c28f8c1e8333 0x166403c807d1ad2 0x288c11d840501e6 0xac202819901e6) (w 0x2fdc72541998816 0x7a63a4800f001a 0x25f22cec49519f1 0x335459a468d823e)) (q (w 0x3c00687090a8e 0x1c7e2cb856d177a 0x7a24e2cc2510a9 0x2a4463f49f78016) (w 0x2ecc0d188d3144f 0x21a44388ac3857e 0x1c7a597c873080a 0x61441e471f8016)))) (q (q (q (w 0x165c346863497ef 0x6645978c8505c2 0x15cc600468d8056 0xbc53e87e6965f) (w 0x323c2d74a7d8066 0x238a60fc5471802 0x307c3228575176e 0x1d8c582895918ba)) (q (w 0x153c708875b132e 0x1d744c88547199e 0x1d9c31c8bb31442 0x29f44358c1f8b86) (w 0x334430a82cb02a2 0x30f60cc802b178a 0x6a463381910a61 0x194c31786890dde))) (q (q (w 0x297c1fa8205048a 0x30045ff8a7d0b5e 0x1cdc2a38bb31996 0x170c3b18b050eba) (w 0x5442368c3d0ada 0x6640158bc519a2 0x1a34434887111aa 0x38b2298c873080a)) (q (w 0x69419282cb18c2 0x1a543fc824b041e 0x1bac2728bb31996 0x25ac5fc80350e12) (w 0x2c007800d154e 0x1d8c3a48d2d0896 0x1d6c4cb875d12b2 0xd62e187670c72))))) (q (q (q (q (w 0x12b436b83450869 0x2fec1928a2100aa 0x2ecc3fc8c5d183e 0x1f6c43e88830f1e) (w 0x25644c8887b0f3e 0x38443ad89970eba 0x1a262e187670c72 0xc0c63085750c09)) (q (w 0x21541258cd51222 0x22842a38bb31442 0x1d8c58287a70fc6 0x18162e187670c72) (w 0x153c46e8a211ca9 0x1d6c2728bb31996 0x31744b58e111322 0x1d744ac87670c72))) (q (q (w 0x10a375ca7d0b86 0x68c0ed8b9f133a 0x9f4320864f04ba 0x211c3238a0b02fa) (w 0x1fe418182a90556 0x92c6a4898518ba 0x29f4375885d0f6e 0xb2c70886890c0a)) (q (w 0x14041e285970c2a 0x2564298868d0056 0x1d8c4ba8b050eba 0x10142e187670c72) (w 0x1a262a38e7c83b7 0xfec5c046eb9106 0x30045c6830b07ea 0x181466582cd1002)))) (q (q (q (w 0x1cdc40b87e31142 0x170c3b18b050eba 0x246c14788dc8c0b 0x170c3ae873709ca) (w 0xbc21c87e6851f 0x15b414748dd8066 0x316c331428f8c2a 0x33542ab87e50306)) (q (w 0xa3c3db885d1cd2 0x2c143ae8959059a 0x5443b386390ec6 0x237417486150ada) (w 0xa3e2e1875b132e 0xfd463381e31761 0x332c60088011236 0x23740a8875d0e6e))) (q (q (w 0x18e4708875b132e 0x31ea331c5c30ece 0x2614423899d81a2 0x1814147866310ba) (w 0xba430a856d0dd6 0x2c140ed803502a2 0x66423685c30ec6 0x1014298868d0056)) (q (w 0x9ac0688836806b 0x9cc30a859704de 0xe441fe83c283b7 0x17b42f5831d10a6) (w 0x9745148bfb000a 0x2ecc3ae81a31322 0x215459a85bf1866 0xba442e8273080a)))))))) (q (q (q (q (q (q (w 0xd413c827703b6 0xd629881990056 0x12b421b815509bd 0x1d9448b875b132e) (w 0xc0c48286c083b7 0x25742a7426f82fa 0xa243ab428f8ff2 0x246c4ce88490e7a)) (q (w 0x1d0c3a687370c72 0xba430a856d14be 0x1312144c24b0a8e 0x2c420d43fd98c2) (w 0x2dec32280430c0b 0x2c5c34c820f17f6 0xff435e86bf1436 0x238c32986410d26))) (q (q (w 0x9be125826f051e 0x78c52f8e811235 0x27ba1fec5470aea 0x271c44a834f14b6) (w 0x198e2cb84051146 0xb1c00285ed1d0d 0xff413782730cc6 0xf142cb8c3311fe)) (q (w 0x139442f8289177a 0x1eec01585010332 0x228c442882b0fee 0xd445788c7080a) (w 0x32f201ac5310d1a 0x25ac2d785ad18be 0x68c513426f97fe 0x125440842899766)))) (q (q (q (w 0x1bcc15f828911a6 0xa2601a84050692 0x14c6124854b0b5d 0x3a4a144c28910d5) (w 0x94412786270dd2 0x13b449d88650e4a 0x25ac437856f09d6 0x256439b890b132e)) (q (w 0x1d743b1875b1322 0x21ac43485bf14fa 0xd4202846d0512 0xd6e1a0835a8513) (w 0xa26439828910e1 0x357c0cf821103f5 0x25f408c81210d2a 0xb8473282bf19ce))) (q (q (w 0xac2028119990a 0x48614480350332 0x152e2cf8e710c51 0x10d42ba84ad0ca5) (w 0x1b4c37783451d26 0xc9431180030c4e 0x28a45fd8251049e 0x1fbc41187b31d5e)) (q (w 0x12b639b8991117e 0x18e40be8aeb03b5 0x1d744ac84c70ece 0x12b20edc7670c72) (w 0x16fc3ae875b132e 0x101444f888108da 0xac0cc854b078a 0x115413e8468895b))))) (q (q (q (q (w 0x1c2447587070772 0x350400580230076 0x167c30a82e91b02 0xa346a481b688ab) (w 0x1a4437783a903c6 0x94412786230006 0x101401a83488753 0x93c5f383a88693)) (q (w 0x1a241d4c74f04a2 0x15bc47b8bff09da 0x1cdc3ad8a7d09d6 0x18e43b1890b160a) (w 0x1d744ac896b0ece 0x152e23683c50b7e 0x16b630a8a110d29 0x76c331c27710b9))) (q (q (w 0x209c2df83c50af6 0x1a26482876483b7 0x1a2426381b310b9 0x1fe441387670c72) (w 0x198c2df875d12b2 0x16b416581db0a0e 0x1ec37984130ff2 0x242c3ae895914fa)) (q (w 0x152c44185bf0ec6 0x66422a83c50692 0xd409088f3095a 0x76e14484050056) (w 0xd262cf8e711a59 0x1eac64f83250751 0x22b427587e71036 0x12b66308d4a88ab)))) (q (q (q (w 0x23dc1a483c508a9 0x264439b890b0c72 0x1d743b1875b0ece 0x39dc455887d0b7e) (w 0x4840ed889b115a 0x10140cc802b08da 0x462090c289006a 0xa2401a80990056)) (q (w 0xd609084050332 0x26b40cc88f50e3d 0xd430e802b0c1e 0x21d208cc03504b6) (w 0x16fc3ae89711406 0x382c11187f28243 0x263c58d82b7056a 0x30dc49d81211192))) (q (q (w 0x26446c686f30406 0x1d8c485875d12e2 0x1d9448b875b132e 0x101401a81190b7e) (w 0x46466688ac8233 0xd42df875d12e2 0x4861708d288233 0x76e08c80350056)) (q (w 0x187423b89ad1c99 0x394401a81190056 0x13b41d4411983b6 0x1cdc48586391aee) (w 0x1d743b1875b0ece 0x167c2df856f078a 0x1fec3df882f08ee 0x221c46488c309d6)))))) (q (q (q (q (q (w 0xd408c88b103b6 0x466236802b0332 0x16fc08c81db06fd 0x2ef42cb84768233) (w 0x464694887305d2 0x76e0158199006a 0x76c04c812110e5 0xd401584050232)) (q (w 0x4665ed8896806b 0x33420edc39d0779 0xd40ed82038332 0x33420edc02b1b3e) (w 0x334212dc1990936 0x164c0cc825b05ca 0x12220edc03503b6 0x18d447e8399023e))) (q (q (w 0xb846438b3b0586 0xd40cc802b03b6 0x321c57c881c823f 0x47c01a849b0332) (w 0x47c1728202823f 0x18d208fc03507ba 0x47c1708c870936 0x195a08fc0350332)) (q (w 0xd40cc811f07ba 0x76e7358dca823f 0x98a101ce6b1b05 0x39ac74485f51c66) (w 0x24c4b2425b8826 0x2aa44c286650196 0x10d421c84a9109e 0x265c3cd87d70672)))) (q (q (q (w 0x96a144c5bf0eb6 0x14946fd858b0552 0xb2c01a8caf080a 0x101418988310822) (w 0x66408f82eb0406 0x235414442c3806a 0x18e443281510586 0x66417585bf0ece)) (q (w 0x121408f8bbf0596 0xaa412d88388513 0x32f418182fd030a 0x1e6c3eb815118ba) (w 0x10d425488d51016 0xa2428b85150672 0x25644cb86390ff2 0x16fc3ae875b0ece))) (q (q (w 0x47c17584110596 0xd42428bbf0332 0x92c0d981d884b7 0x2354427803d098e) (w 0x1c143fc88670986 0x202c437886506b6 0x25d436f89970c72 0x1d8c3ad876712b2)) (q (w 0x10142df8a7d0eba 0xbac10181510596 0xac47980350332 0x121412d835d023e) (w 0x1912101cbbf0822 0x335418285570306 0x63433f425b8496 0x9dc12d4289836e))))) (q (w 0x193c34982090512 0x1d9c31c88e30ca6 0x544405896b14fa 0x16fc3ae89590ff2) (w 0x413 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980213949),(3,1144051209248342203),(4,59152836567704570843141095777907113990),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,188421),(14,69293757475227655951591536359859421190),(15,188186834760201105790816354310),(17,927837191622869129),(18,138553297944788),(19,1441184869865873447),(20,572016533485207614),(21,17114587355),(26,1148554260126589142),(27,106663500767378),(28,136903896236219),(29,109414427410578),(32,99141657449598617896943640),(33,145140366901257),(34,1245321),(35,1638537),(42,15089778950057228369924),(43,15906611389),(44,127558851878951),(45,210015244574799),(49,13691617436),(53,14942214005766452543494),(54,1715923140913831961),(55,188026622533719),(56,8486457138194748309656),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,1585407272540422176),(64,27985092676),(69,118209782268057),(70,1148520721666203814),(71,1450156),(72,119860593524939),(76,8486488679886760657016),(82,106663500800151),(89,1243008891927830546),(96,954848893111279762),(101,1252017190694215698),(102,1071986469458370723),(103,873798943896707223),(105,65289927187889774153334920),(108,9408879931715770310831),(110,968373986047230103),(111,963857191877664914),(112,963870386017198226),(113,9408893422719886155930),(115,1585318747558830101),(118,153941828894725),(121,136904634491092),(122,1139530016427901081),(124,14094370921041806483550),(136,17613853160288775911932482322849480708),(140,9298059801252191887445),(142,8080547703229284343963),(143,1148554259119915195),(144,9408974521052310233271),(145,11806970133056915472440),(156,309518259229370525263004221444),(162,12349350046),(166,14832402589),(172,10330604554030355259400),(178,124825059142337090847719446),(179,1053952272491208776),(180,9187442436137817415816),(191,10330559518033947336712),(192,193520354959385),(195,10805821596),(196,10805821592),(197,10805805208),(199,195720317820963),(204,17114554543),(212,1315075283132653602),(214,11544076450),(218,196819493969955),(219,1324083581899038754),(220,1324114368627269666),(225,100067236438178),(226,126455515504802),(227,126456052433063),(230,193522570059856),(232,193141617416390632146481496068),(234,1121523864993988761),(235,1677910021),(237,1139541563448058075),(239,69520245232862934485647510),(242,7017978670444999372165796690182148),(244,579420019054956917960974942318),(245,107603031922717144818294820),(256,194072325840918),(257,42374274429364115973879583353825337431),(259,202317522141229),(260,298122913963421589864677869473155705585703),(261,14295179350),(263,1914088669464338473),(272,572025879535640670),(273,233653469503535),(274,8523849831),(276,1058459173606678686),(277,60153611234756722313873060126095933474),(281,128452426897000134244384806),(291,1333096279047479334),(294,14027440332),(297,1787960941326123026),(307,1715904446598553625),(311,7464768566619973693570594738765830),(317,233653469315113),(327,7181344845),(329,138554371711188),(330,103371644043211582743494740),(332,118779765956988535008526340),(333,76170960675788280705155178),(334,1657464309305688172),(337,136904701452441),(345,4685968444563615367218),(348,307032101584110996091390001156),(364,210015244214303),(365,311984466277949301900057903110),(374,139650796044470),(375,15906717853),(378,1459212463790161989),(391,3652793136153727483908),(392,1148518522038804630),(393,14228742341),(401,1071984270166646959),(403,186922681606217),(407,11953868503918762827842),(409,8117540287063394943124),(410,116561655931074),(411,58829576937513),(417,12027664488512367419458),(418,12027736546106405347394),(419,12027736550504854511682),(428,963883583378350274),(429,188023401275471),(430,1035945575865442498),(432,139104060407995),(434,69827377741883),(438,138552223965370),(439,1117023564975513766),(441,104466155413652),(445,616564567167862796102271443080),(446,74961887255240151926341784),(454,7047228253789777281062),(463,12102018985438114005050),(471,202317522116677),(473,1071983718196142243),(474,9298217480572712231082),(476,8560262140983932141704),(485,202317388046415),(489,1153061708111864023),(491,193521361985568),(493,9372081023008614694932),(495,8560293671679284551816),(501,127558852665510),(505,1441211807900737568),(507,193520355352649),(510,58827831894057),(511,14027440328),(512,1148549312122773662),(528,229255490068565),(529,963883583378350243),(533,572015983461122086),(534,210019539738734),(537,56630687998025),(541,7379121015682247081991),(545,1400997),(548,14966522007),(549,113261375971486),(550,954873082366640212),(552,210015244501023),(562,113262516822174),(571,1148556460089524446),(572,1153060608600137915),(573,1058450378587398298),(576,1053959972763721836),(578,14698332244),(586,15704965229),(588,112162736734356),(590,138553297895597),(598,6490571638195315222828735581437956),(599,63140905975316892338747881808950509572),(600,2883601),(606,227057674674255),(607,1720444883825385559),(608,1148531167496462499),(609,8560244124936155218056),(610,534977051501762795910669878080344730681348),(614,139652943790294),(616,2194800032385321308686015562851482927395126465505192361988),(630,1612349146651091011),(632,1657451114092388454),(633,229255489953842),(646,1071983718733037726),(648,7896062248093343768728),(649,1148547663124029610),(661,118478825963314075041660934),(664,202317522362413),(666,4058770141607283581001),(679,195720251088973),(680,562164749229097570219685734293766425067524),(690,16913375466),(691,8781695141206379839646),(704,1053952274168889438),(706,1720444883825049647),(712,1058472919582498986),(717,69826169569321),(718,1053958874460504174),(721,139654017630367),(723,96723400612524579241836600),(733,28723396658),(748,9445854489053589078169),(754,563009332753956884),(755,209464213504041),(768,1720444884026638395),(770,186922681212953),(783,14351864145614343290884),(784,109963377614933),(785,14499438098204019703812),(786,1769969080590188548),(787,14647012050793696116740),(788,1035941175671111782),(789,14794586003383372529668),(790,102266259726501),(791,15089787958356128956422),(792,563016481123041336),(793,1148544913472151727),(795,1603340847549096009),(796,3547457),(797,3137661),(798,1657453321168732262),(800,3252489),(801,117110606168217),(802,14499483139698522718212),(803,14610163604140780027908),(804,1441211808303480877),(805,14942204997467551956996),(806,15495535255487798001684),(807,14351918195407746891782),(808,1582216129875072045039775274549252),(809,14610172612439680614406),(810,126941269622481847776002086),(812,210030344265807),(814,1585395725117882474),(816,3350805),(819,202317387866160),(820,193132549882357634578994298886),(821,3350807),(823,12987561780165693227102),(824,13135203280154790821991),(825,1540287703718486089),(826,202317522370633),(827,3547417),(828,3186971),(829,3219739),(830,140754601893951),(832,28253634610),(833,3514711),(834,3514715),(837,188180185631299740482142339076),(839,76473745564589931057610915),(841,3252519),(843,1153058408234557623),(844,3449129),(845,196821105041446),(847,3547433),(848,3186987),(849,144292685089085652270550895188233391587332),(852,3383643),(853,202317522370607),(854,3416411),(855,3219787),(856,10441334570166161858626),(857,14094870821151811035227),(858,188022595969094),(859,981891382267494490),(865,21542715424),(866,3318091),(868,3219781),(869,3252549),(870,8560329699376322068646),(872,3187015),(874,900822187236827194),(878,3449161),(879,3481929),(880,3514697),(882,3187019),(883,9372008968161947238558),(886,15385080012813586153514),(889,15705358435),(890,70730351792736862132076698),(892,102266125508775),(893,486447590541025353),(895,12617973797),(897,927837191354384408),(898,1477237308465520713),(900,1053948976305422442),(902,1144052852139614315),(903,1040445327000658083),(908,2555858464789129534723152861593606),(909,23623090207),(912,1153061706769293471),(913,14462675240287337824262),(914,27985199154),(915,136355147055172),(917,140754200363191),(919,1715931938080702502),(920,59380540809289),(922,3383659),(923,3416427),(924,3481963),(925,106664843034770),(926,175926021529625),(927,28186378265),(931,3023201),(932,954876382378442836),(935,27716763698),(936,1053944575775555645),(937,486440442171621408),(938,1603340847884378153),(939,1441184869328953369),(940,130857655943341),(943,954864287079399570),(944,1121523314298650777),(948,1121523315104096440),(949,12349358228),(951,563010433741979690),(952,14295695507),(957,24696717357),(958,118789948645294962523635716),(964,140754200363161),(965,4503224827778176739569775680880786),(966,68726054101065),(967,9150639005131887558712),(968,968378385838825619),(969,1035930177400332346),(970,193522570027088),(971,2924665),(972,12215058489),(974,9187352338305404551314),(976,1004420374849577106),(978,127558852796623),(980,139652943757487),(982,1144052859253981268),(984,12101528030948740112409),(986,195720318378052),(988,8560329686730864517286),(990,76775423657701024126189662),(992,1630362445917511754),(994,896345363866272971666406260810),(995,1035944471051493460),(996,66527702081604),(997,127558852403371),(998,210015244501051),(1000,1720477324451766366),(1002,14966989000),(1004,1058468521871622306),(1006,1071983718196175011),(1008,12618608884295005880407),(1010,24482445145825900224364548),(1012,1071985916682657955),(1014,139652608213087),(1016,119861129764959),(1017,579387977797812130688010534940),(1018,981902380738797652),(1020,22817710157),(1022,30830375736082308503060484),(1024,199018987479114),(1026,569483248557709473859642834972),(1028,210560637804569),(1030,2089281327771039405301756061679620),(1034,32946217164220663370661892),(1036,4058770117964964692000),(1038,1135020367473262716),(1040,1076488969238724799),(1042,1153061708111470767),(1044,1153061708111732943),(1046,61151627739233642474434901494880370716),(1048,1712331),(1050,195720318345284),(1130,12214804537),(1131,136901815623844),(1132,140754200232089),(1133,1144052860529082551),(1134,22952984583),(1135,68726389317673),(1136,1121522765482492057),(1137,14462598659850004201478),(1138,1582191371073917402547305542893572),(1139,139104127639708),(1140,113261375897751),(1142,2809977),(1143,195724143591522),(1144,4612149940871892738107),(1145,1049465171914481850),(1147,196819762864166),(1148,1071985916615409820),(1149,1139541013624758459),(1150,139103053766828),(1152,423386199433461828),(1153,27985092628),(1155,3481957),(1156,22818234453),(1157,3481959),(1158,3088741),(1159,140754468577483),(1160,202317387923497),(1161,1044962120968954014),(1162,127558852763810),(1163,3514721),(1164,15385719593235207012426),(1165,199018987479082),(1166,1071985917487964323),(1167,1612347497383649353),(1168,3320792278522405650501),(1169,1342104578082299938),(1170,616564567426117206536262721685),(1171,195720318345252),(1172,1603335349118509092),(1173,209463877877798),(1174,1121523314298765478),(1175,136901479940246),(1176,10200875041),(1177,1540287703517159503),(1178,12064521930267762491398),(1179,69825901346866),(1180,3137879),(1181,13209409044480025878607),(1182,8120868932),(1183,27649843256),(1184,544996034964029478),(1185,3088681),(1186,195719982514212),(1187,66527366152197),(1188,13208364209366475857993),(1189,3088753),(1190,3088743),(1191,544996034964373574),(1192,3383679),(1193,69827109412951),(1194,572023680042254392),(1195,1333105624627839001),(1196,3416405),(1197,1603420021513486404),(1199,8633932013241286017178),(1200,11807060190752858931256),(1201,572023680512278584),(1202,66526158192660),(1203,9187528014428355731650),(1204,128657222639702),(1205,22817710085),(1206,1153058408234655928),(1207,1121523864994226360),(1208,3416445),(1209,484582861853278811651903221000348882829318),(1210,3481897),(1211,25502392379),(1212,136901949841558),(1213,572016533485371440),(1214,139100973129882),(1215,1540282755445907475),(1216,563009331948642352),(1217,195721459195940),(1218,66524614565913),(1219,3088705),(1220,3449209),(1221,197370860912702),(1222,3514649),(1224,3416421),(1225,13171335596735547645977),(1226,1477220814515675161),(1227,3383639),(1228,544987237797380152),(1229,3449175),(1230,104465886863513),(1231,140754200232119),(1232,1720571878760570927),(1233,66526762311736),(1234,1144036913717919918),(1235,25703464992),(1236,3137657),(1237,1071984270166909129),(1238,1153061707843354831),(1239,1153061707843297487),(1240,188574767890526),(1241,210015244443710),(1242,1148521271623344282),(1243,1040432681274597526),(1244,196819494158374),(1245,196819964190790),(1246,196821105041478),(1247,193520154107936),(1248,231454446207012),(1249,106397278542245781333016608),(1250,954829648704471113),(1252,1144036913717919911),(1253,76775423657701020904767550),(1254,1720444883556876367),(1255,136904768684215),(1256,3113085),(1257,2793597),(1258,69824827408446),(1259,2892117),(1260,127006881472551),(1261,23892639749),(1262,190221619224602),(1263,136904768675993),(1264,193520355319840),(1265,1153058409375260825),(1266,1603418372179566597),(1267,69827109306430),(1268,954864286945181842),(1269,860289795624386711),(1270,1044962120431952035),(1272,59380205264969),(1273,1148557009912447198),(1274,3121273),(1275,70729982794794545649533038),(1276,68726725296178),(1277,100616321048724),(1278,23575750718061234689818640),(1279,8120868884),(1280,68726725189652),(1281,25502392427),(1282,1603340847549161545),(1283,6308929609),(1284,138554371563692),(1285,14315015698961427202052),(1286,15533743846957104406553),(1287,1540282755446349903),(1289,7158174459200237707385),(1290,954864287280816280),(1291,15532581896262875619353),(1292,1441185969646010413),(1293,3449189),(1294,188029843726358),(1295,12349374525),(1296,1441185969377484837),(1297,1148544913472209071),(1298,100616455241791),(1300,23891632196),(1301,127558852591727),(1302,963877533245440151),(1303,932356736383549611),(1304,119860459299015),(1305,208915598762044),(1306,69825901289545),(1307,12348334101),(1308,9298212981914645004324),(1309,3023169),(1310,210015244607575),(1311,10330361346455935025160),(1312,8560226109437798056007),(1313,103366643802266),(1314,25233924121),(1315,136904768561305),(1316,11806488197316097802265),(1317,140754468823260),(1318,210015244476475),(1319,195720318378020),(1320,1589840494832894011),(1321,544994935116857380),(1322,193520355319833),(1323,67103500542403732950991004),(1324,1044962120432017571),(1325,1071983718196240547),(1326,66527702040612),(1327,202317522370601),(1328,231459547005013),(1329,210015244607582),(1330,140754602934383),(1331,1585455091161882656),(1332,193520154107984),(1333,193520154107977),(1334,22817710153),(1335,139103053717676),(1336,544987237797265430),(1337,140754468823259),(1338,51681945788441),(1339,4685968447310783823923),(1340,3800470679781103681558),(1341,230905831211037),(1343,69827109281817),(1344,23623090201),(1345,27918057497),(1346,23019110432),(1347,1333096278779019272),(1348,1878187973939273813),(1349,25300811808),(1350,860289794953273506),(1351,8120942617),(1352,81921737138232),(1353,101714825781333),(1354,25301082143),(1355,463922444504834121),(1356,1040435979809480854),(1357,107606351922296704683540516),(1358,3449191),(1359,3137895),(1360,23623090249),(1361,3121521),(1362,1121523864994128056),(1365,8120868937),(1366,210015244574814),(1367,1477227412391010374),(1368,8120868941),(1369,140754200223897),(1370,995413729377616028),(1371,8707921659766498492578),(1372,180325611806790),(1373,1117009818194198692),(1374,14094897809208229158973),(1375,7969952807728964640904),(1376,1153061708111864030),(1377,1139513518182981717),(1378,9187446923243293974664),(1379,8634112124237743226974),(1380,3121505),(1381,23690453052),(1382,68725785460768),(1383,25636626463),(1384,136901479096343),(1385,69827109380190),(1386,16913375389),(1387,1153061707239121071),(1388,193520154107929),(1389,1044962120767660190),(1390,3137905),(1391,8389599288),(1392,572013783833624614),(1393,27985420396),(1394,2892119),(1395,122608164495519),(1396,188026622558295),(1398,1148539963388158127),(1399,23622918169),(1400,563010433809088560),(1401,4058747620860099223622),(1402,4058747620860099223625),(1403,1540287703248609302),(1404,1024121),(1405,119861130461347),(1406,572013783833829449),(1407,196819964190758),(1408,1612349146651091017),(1409,210015244632123),(1410,3481969),(1411,210015244443679),(1412,68726859202608),(1413,8634031058343932100667),(1414,1058450378654703779),(1415,3449113),(1416,24764194924),(1417,68726859595856),(1418,8389304393),(1419,3449173),(1420,69827109437531),(1421,23623032863),(1422,140202632265839),(1423,1148547113099706558),(1424,202867076669513),(1425,1148554809680781487),(1426,127558851878983),(1427,855787295844130979),(1428,128657088421972),(1429,1058450378654703791),(1430,69827377848414),(1431,66527634784335),(1432,1914073826997092360),(1433,1540300897656692806),(1434,113261375897640),(1435,140754602672223),(1436,1067481766225600674),(1437,1139539911093215405),(1438,1144045712696787135),(1439,8043735249083731468372),(1440,1135007169038352444),(1441,1062978720179642575),(1442,175925887434769),(1443,69826169520169),(1444,1071983719337287846),(1445,1053946229137195179),(1446,1148549309102055482),(1447,1153058407294886041),(1448,23623090193),(1449,1153058409308422345),(1450,1153058409308397769),(1451,22013345799),(1452,139654890045622),(1453,15121510078609214046209153087049875460),(1454,104465954168855),(1455,1153058408234410137),(1456,1153058408100192409),(1457,202317387866153),(1458,409875400551432265),(1459,1139541563380416668),(1460,3137857),(1461,56631157776457),(1462,995415378645057725),(1463,28790472784),(1464,23690125380),(1465,128656283091025),(1466,202317522141225),(1467,175925887311897),(1468,2679109),(1469,732949363068074816991870132232),(1470,968378385838825625),(1471,1148544913472184495),(1473,9187518994583979081924),(1474,1657384043681734697),(1475,1135028614817333420),(1476,1153058409375523029),(1477,1153060608599883932),(1478,24696963149),(1479,12101424440460393652249),(1480,1135028614817333413),(1481,23623090205),(1482,1153058409308299417),(1483,128657222557782),(1484,1153058409308414153),(1485,1603340846676647972),(1486,27918057545),(1487,10920972421984172711972),(1488,136355146301539),(1489,1333096278779002897),(1490,1035911485702774808),(1491,66526762426390),(1492,13691756731),(1493,3791242392715865111832347824879312316426928132),(1494,68727597391928),(1495,188025011888150),(1497,8121049124),(1498,131406606360739),(1499,188023938146383),(1500,1540282755445858323),(1501,25569247264),(1502,1117005968963780728),(1504,1153058408100200601),(1505,1135033564296896598),(1506,9408879931165477650614),(1507,27985420347),(1508,208924122202171),(1509,1062978718233215141),(1510,13208440770560141221967),(1511,1585418807747452946),(1512,1071983718196240559),(1513,1558297154224087069),(1514,2892123),(1515,1121527164602867913),(1516,7969822189045649948808),(1517,60480320872521),(1518,17047396447),(1519,202323562184812),(1520,139653412798563),(1521,970651380367532356241274830854),(1522,2892097),(1524,342297763620593673),(1525,1441268439192338492),(1526,1612349146650714147),(1527,1441185968840581145),(1528,1139531665695416468),(1529,25502392397),(1530,96716353235677842633973797),(1531,109961363914785),(1533,195720251088969),(1534,140754468831445),(1535,24696963089),(1537,69826169782340),(1538,1720503715952058462),(1539,209463274070090),(1540,202318528774192),(1541,209464347951184),(1542,180333329285137),(1543,140754468315284),(1544,195721459228708),(1545,136901949841574),(1546,1148544913002586302),(1547,3022973),(1548,1148521271623344298),(1549,4685968450061173481513),(1550,11806479187917081387033),(1552,959367886505484441),(1553,8744810636617775857818),(1554,66527701835817),(1555,544996035299770424),(1556,1135017067461705822),(1557,1873557925038669862),(1558,574473699433001613256558190728),(1559,9298217486070337626316),(1560,9408884439712907468966),(1562,70126184012817579273388168),(1563,1711506412571246694),(1564,117110606332057),(1565,136903493386393),(1567,8154442768665032343698),(1568,1724175665335251888982071854546948),(1569,25569247257),(1570,140754200207513),(1571,1153061708111863998),(1572,7969822187946138304648),(1573,113812272791734),(1574,112162736898212),(1575,27917885472),(1576,66524614721561),(1577,32702247757060326469492569090925101119817442705412),(1578,136902218104978),(1579,208915598770235),(1580,25636626511),(1581,186922681475101),(1582,12545227168736659046429),(1584,1441185969377509405),(1585,140203705229375),(1586,8120975410),(1587,1486237360290619461),(1588,8781690619463535542434),(1589,199020128329770),(1590,231455587098660),(1592,1144045709810909342),(1593,1062978720112107682),(1594,13208364209366475989071),(1595,202317522083888),(1596,202317522083881),(1598,103365637062804),(1599,139100771614868),(1600,4612172441276031369264),(1601,1035929081647218838),(1602,1148548761762881719),(1604,188022595969046),(1605,1720444882751512638),(1606,1153061708312830135),(1608,130305819607204),(1609,1540300897656692758),(1610,1486240109874995269),(1611,27917885465),(1612,1148536114761744543),(1613,207264854679577),(1614,13355938164705535516714),(1615,1603410124566347844),(1616,1540281106178498585),(1617,1540287703517159497),(1618,1720444883825287255),(1619,16711622793),(1620,995398883285942429),(1622,1053925883809447993),(1623,1148547113099509926),(1624,631424683859137706774054232215),(1625,837759701248860306),(1626,8121049138),(1627,1720444884026613847),(1628,130305551278274),(1629,1540282755446251587),(1630,193141617527008043445176549380),(1631,116560581918872),(1633,145655974592827369775372087065332959723524),(1634,14430150777),(1635,23690125332),(1636,981901827359596693),(1639,23891640325),(1640,113261912899742),(1641,3416189),(1643,210562785697818),(1644,139101912670395),(1645,117110606168221),(1646,65893504672012992762839186),(1647,1153061707843092655),(1648,71939646596769812619788482),(1649,954870333856481429),(1650,8080601750273908785302),(1651,139100973129898),(1652,102266796220477),(1653,139099832082580),(1654,140754200346777),(1655,12961311753931119622425771929474482180),(1656,139103053717667),(1657,126458535362662),(1659,534854781291855223646099546248),(1661,70729539982823548091465802),(1662,25703464985),(1663,8389410884),(1664,1071985917487956135),(1665,1135033560136146968),(1666,66527030706212),(1667,1071984270166810819),(1668,127558852665547),(1669,1148519072331587750),(1670,71939757146614470372851874),(1671,210015244607547),(1674,130307833028797),(1675,117581022857206630386368518),(1676,11074289821),(1677,7379526379786455924884),(1678,1148547112495603902),(1679,14315164335341316472836),(1680,11544092837),(1681,25233924137),(1682,210015244632155),(1683,9408893446363412684955),(1684,1148556460089393342),(1685,200564724659903718100427653124),(1686,963883581633183830),(1687,12102118064624547569734),(1688,1148544913002389663),(1689,1076489519061254295),(1690,139652406460542),(1691,1144027566728003710),(1692,9408915964910835785879),(1694,9408668240539762811033),(1695,1148518521434792083),(1696,1148531167764930743),(1697,7896107250000998350889),(1699,105015575634082),(1700,1441218405373280297),(1702,2069031107329636091161573891203076),(1703,1022656044101540738214270124036),(1704,193520355352645),(1705,1144019320927740062),(1706,102815747006615),(1707,13356212885382383886410),(1708,1144052858179518559),(1709,67103500542403733286764700),(1712,990912328102043799),(1713,2924865),(1714,1144052860529082552),(1715,1144050659156230239),(1717,1135035757280305188),(1718,9371900862525074251861),(1720,1531363525510807620),(1721,210566611198039),(1722,9408830389920309264538),(1723,1612349146919657510),(1724,226511610380409),(1725,138554169589859),(1726,112161260331164),(1727,139651869827258),(1728,1148531167496429731),(1729,990912328102305951),(1730,534854781365651207139991150728),(1732,238048428498969),(1733,1720501515855061054),(1734,16913350765),(1735,1053958869560975444),(1736,1603421121025130564),(1737,1144052860462088312),(1738,9372081025207638753406),(1739,120409543688351),(1740,139653681111143),(1742,13209003790334295916614),(1745,128658296529007),(1746,208922914275453),(1747,9298212972024074068092),(1748,1004420377399976102),(1749,1053944575909773375),(1750,1135009369202589759),(1752,14130777950603501305881),(1753,130304745865389),(1754,1062978718233108643),(1755,1148556460089524414),(1757,1035930177400258623),(1758,69826169708617),(1763,106663500767381),(1764,139104060408012),(1766,71939609590682877617750162),(1767,927842140230459543),(1768,210015244574779),(1769,9187433415193459392658),(1770,9187514481087538905250),(1771,1657463209659842668),(1772,1040435979876753583),(1774,28790472777),(1776,9371999959316109574342),(1777,116561655005265),(1779,139650191056955),(1782,927846539149631651),(1783,9298122893429356421191),(1785,1720501513707577438),(1786,563010433809080361),(1787,17115575191167699038926685329665687556),(1790,13577857590521580322922),(1791,14094267337698205089876),(1792,10201538617),(1793,101167352037399),(1795,986404878976213144),(1798,71335294317890093301997764),(1799,196819494387719),(1800,175926021652497),(1801,1612358492499599401),(1802,732940295017623062850151153688),(1805,1711506410289184840),(1806,1711494314721255526),(1807,1477307135977652241),(1812,118477608298068373015756806),(1816,15906513102),(1818,1053968767715844204),(1819,1144053410217820348),(1820,1720477324451766382),(1821,66527702081572),(1822,14094276359191110991956),(1824,9445872506752915439803),(1826,1071986469458632909),(1828,1053958868487168084),(1829,927851486079336520),(1831,1153061708312797359),(1833,186929594695765),(1835,71637046152936537535758494),(1837,7969853728537095381128),(1838,9298230999066229555356),(1840,76473266012294959618195652),(1841,1071985918628978861),(1842,131407344877727),(1847,9298113878537547243672),(1849,1148548761762848943),(1850,1144030867007455301),(1852,128653061865505),(1853,1076488967493869762),(1854,1657426924836585530),(1857,199568743301168),(1858,1139539913173852323),(1860,106663836426386),(1861,186929325449253),(1864,9372081033454177394871),(1868,1144052852139614311),(1869,1148519072331587747),(1872,202317522362409),(1874,116558635663509),(1881,1747412050193326098),(1883,229260523446357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c10481b3109d 0x21bc668835b15fe 0x265c3b1890b0ada 0x66424285bf0eb6) (w 0x80e01a82030b1a 0x2c7c2c682e90a19 0x150c3ac8a8c8413 0x130c3828e4a84b7)) (q (w 0x1b7c12d87490046 0xd7431485bf0ec6 0x18542088d8105d2 0x66410488f3080a) (w 0x239c2a040238056 0x33ca08ac115023a 0x45608a84891d0a 0xe6429b847d1b91))) (q (q (w 0x18a42088115023b 0x45601581990412 0x96e0cc88e919c9 0x474144ce851ac1) (w 0x6bc69f827100e6 0x104412d856d15fe 0x242c08f8023022a 0xd410185bf0ec6)) (q (w 0x4543048a72822b 0xd408f82030046 0x215a08ac86b0047 0x20c418983791a86) (w 0x9c4068828908d2 0xce469f8411002e 0x138c57f8505035e 0x18542b6811f11e6)))) (q (q (q (w 0x1d8c4858d2d05d2 0x45410488ab0b7e 0x8c01a802b0332 0x32cc6ba4017880a) (w 0x150c20988fd0c5a 0xe742c9807b1cc6 0xd408f80170047 0x67c0e140178332)) (q (w 0x21944fa8bc8822b 0x284a08ec017023e 0x3604174881d0016 0x5c08f8d290822) (w 0x4760158199023a 0x5c08e859308ed 0x21ca00bc0350056 0x5c04c81990412))) (q (q (w 0xd408f802b080a 0x395c011856a823b 0x1ec1ce8b431cc6 0x5c04c858d023a) (w 0xac2028035023e 0x1cf200bc40b0332 0x20e44278a5f1476 0x34546c14023892a)) (q (w 0x8a01ac5ef0be6 0x2e5416580238ada 0xba44d6841106b2 0x27cc2c684010816) (w 0xac30b861301e6 0x7a204cc405002e 0x476005844b125a 0x15b430b89ad0332))))) (q (q (q (q (w 0x3cc01589f30b1a 0x26604c8405002e 0xd447e82c50d1d 0x184c208841300e6) (w 0xac4f9858d0c2e 0x264202801701e6 0x165c200811c806b 0x66401586150ada)) (q (w 0x26600b840501e6 0x313c19481831059 0x25c467f8b05122e 0x13942b987750eee) (w 0x2294450888b1b4a 0x21ec5858d8d1136 0x4ec6c2411d914a 0x386a08fc4891ab6))) (q (q (w 0x1b7c3b98d2f17f6 0x106c37b8b17120e 0x2e1c12f80ab023a 0x11c136811f093a) (w 0xfac19c85c90b96 0x1dc0df870f14b6 0xac20884130a1a 0xbac304803501e6)) (q (w 0x5c01c81990132 0x147c2b3411d880a 0x664304811d023f 0x26400b840501e6) (w 0x27dc28f8912823b 0xac4d6860f0ada 0x5c20280f30332 0x102c08e40998132)))) (q (q (q (w 0x396c3af40998132 0x145474485c90b96 0x104c1ac80470a3a 0x3cc01586150822) (w 0x5c04c807b080a 0x1d0c67d8dd6823b 0x2c4a09dcd8d1232 0x23220f4c8a51bc6)) (q (w 0xc5c1ac41198232 0x96e0a68dd28407 0x9a2144c56d0b39 0xb0e0df8a590b96) (w 0xa22189cb0b1149 0x104c03983590586 0x3cc08e86090822 0x5c04c807b080a))) (q (q (w 0x98c1b6824c823b 0x106c18e80ab0706 0x36943b98b170832 0x1143af88750b9a) (w 0x3a24434851f0546 0xba420884130a2e 0xd401c802b0c2a 0x47428f809900f6)) (q (w 0x93600b840501e6 0x5e402f81470de9 0x51e03d80e10f16 0x16cc270824b1261) (w 0x106418e838307e2 0x1ddc58b8b05122e 0x21d46d287730eea 0x51c73785cd194e)))))) (q (q (q (q (q (w 0x147c01588690546 0x18242b680f3023a 0x2646c68413049a 0x101400b8039006a) (w 0xa260df8c12828f 0x9343048915028e 0x1014079811d0a3e 0x286c0f5411d802e)) (q (w 0x68c08c8da50ee6 0x360c24e8b8704b6 0x7a4209813b070a 0x264309856d0072) (w 0x47430780351b1a 0x46620280170056 0xba408c8b950045 0x474309860f0596))) (q (q (w 0x26420280f30056 0x3ca011c40b002e 0x2662028039178a 0x31a402380ff1429) (w 0x32bc28a85c90b96 0x27ac175835902d6 0x2c7c20881990132 0x8c2c6860f0072)) (q (w 0x101400b802b01e6 0x2d0c72b8c2e8133 0x2c7c10482e9073a 0xa4c37c853c81ff) (w 0x8746e94119893a 0x66c29e856b00ba 0x365c1cc8413033e 0x147c28b81191b06)))) (q (q (q (w 0x3fc17584110132 0x8c58f858d006a 0xe40cc802b01e6 0x5e2058405002e) (w 0x3c005800d0e11 0xae17086128047 0xd658283f11221 0x15242a789730f69)) (q (w 0x2c7c17382088133 0x4662ca8e7281ff 0x2fea08ec1491cb9 0x1dcc42e88531436) (w 0x200209dcc571bea 0x18240bc41478ae2 0x101400341998c0e 0x34d41d9853c83d3))) (q (q (w 0xce442689df0a46 0x31e455c8b8f0ada 0x233c4598b050dbe 0x106449e8b650dee) (w 0x7ae431889907f6 0x2c1463c856d03b5 0x82637b8d7083b7 0x218c73a889903b6)) (q (w 0x76c0f588bc83b7 0x13820edc8a71cea 0x1c4c1b581eb97d2 0x93637b89590dbe) (w 0xa4e45987ed16d5 0xa0c2308c210201 0xb345f742c3817e 0x2f0c45942438486))))) (q (q (q (q (w 0xc5e1e0849685d7 0xca6267801709a9 0xd262df894d1371 0xd7645889bf1175) (w 0x10d433480010689 0xdae31786d7086e 0xe8a1bcc1750651 0x2b74581437f9a12)) (q (w 0xe8e51b841c873b 0x10ba1d4cae912f1 0x17b400283b38662 0x2bea1decc3b017a) (w 0x15c5fe43dd88da 0xdc61b880468803 0x63c10281c90d15 0x328a0e4c9270b5e))) (q (q (w 0x347a22ac6d9132e 0x129445a44698aaa 0x11f62528aa088ef 0x17ea242c4a510d9) (w 0x2102244c8d11d32 0xcac44b449b9502 0x12a66f38864893b 0xa9414f816f18e1)) (q (w 0x133e6748874898f 0x2e3a26ac4e510e1 0x5436645378dba 0x1dac04f89e88a97) (w 0x24540df86cc813f 0x3424670458b8822 0x28dc078459d9a0e 0x178417b85fe8b5b)))) (q (q (q (w 0x6fc3dc82688c6b 0x6145b884da8caf 0x234425288ba8cc7 0x19fe53688668cd3) (w 0x1f4214cc2ad0531 0xd92344c76d12a2 0x17dc5ee468b894a 0x1a3e20188b28d1b)) (q (w 0x2a1c1b4850318ed 0x1c5c34c86dd160a 0xfc0c284e10e2a 0x1ec2281c24b07f6) (w 0x15dc692445588aa 0x1e12348c86f10ee 0x4c4182469596de 0x5c43646d98306))) (q (q (w 0x1bae25584a110ee 0x11cc23883d1071d 0x20ca000c001012a 0x14b237ac81f002e) (w 0x229a2c1c3890b06 0x1c1605580bd0836 0x2274383cb151175 0xcac5b884e08e13)) (q (w 0x31e238fc18507f6 0x18e43a2873d0bf2 0x29d45c786e30dba 0x5ac0a2474987f6) (w 0x5ae1418ac516fa 0xa0c16180bd01a5 0x264c5fd40d388a6 0x218a3afc32b07f6))))))) (q (q (q (q (q (q (w 0x1b7c3898b8f08fa 0xfec20c86f712b2 0x742fd47b18656 0x106420d8325003b) (w 0x1c4c3888b1712a2 0x12943ef88130e2a 0x20f444c84a51502 0x2e723d9cb991566)) (q (w 0x10644268959094a 0x2acc3d9832b0f62 0x1ece24e84188f63 0xe061dc83e10701) (w 0xf86696840b0d6d 0x1ade02e81ef16cd 0x1c543898b171511 0x23a4225879c8f73))) (q (q (w 0x1e76006800f0016 0x26c2408c4b515f9 0x2ef240ecc93096a 0x17d2413c79d0b7e) (w 0xffc706482d91ce 0x12ac25283e091a7 0x17fc512873a87c3 0x3400588e90896)) (q (w 0xf843ad8951001e 0x209c007800d0016 0x1cee2b08e4487c3 0x1c0a413c42704c5) (w 0x320c165827d130a 0x23a4006844b04e2 0x334459a879d177a 0x9dc5de47038a02)))) (q (q (q (w 0x1432474cb350f3a 0x1d8c5828a5f0ada 0x1e745de88e90b8a 0x34dc65780230a8e) (w 0x1c0c314844b07c2 0x34007800b0076 0x151c449400b966a 0x3e16285f0801b)) (q (w 0x5ac06a8371089d 0x1462011c9df08b6 0x29b201dc6cd0632 0x110c12e43e193ae) (w 0xf7e1ef83b88897 0x2fc286ccdd19cd 0x97412f87710886 0x110c1524519857e))) (q (q (w 0x1dc620d889c8c53 0x14323cec3fb16c9 0x2d4221850d857e 0x30e401c825f0176) (w 0x23a615f828304ba 0x96c0a5819d18f9 0x30fc10a8a6f00c6 0xafc2f885f30782)) (q (w 0x23d602e8ca891d7 0x18c61180a1181d 0xf0400888f51716 0x23fe15f85f10be6) (w 0x5c245c48b000d 0xafc2f988ff11d6 0x23d40608c7c91d7 0x23d612d819d0422))))) (q (q (q (q (w 0x23d45378211104d 0x23a415f848b187e 0x1432108c8eb0c2e 0xd8402e8215080a) (w 0x32e4217448b8422 0x101428b8c2d1992 0x1f471884070806 0x173426382f31aa6)) (q (w 0x5bc13f8ca70b96 0x29544484827854a 0x101466448f5908a 0xa940b7882704be) (w 0xd8430b82bf19ce 0x112a413c8eb0422 0x23fe47582bf0b9a 0x2ce463e80bf11cd))) (q (q (w 0x241615f8235033e 0x239c2b080bf0665 0x21ac29a88668667 0x1ef4379886f1b46) (w 0x14642e589cf0d9a 0x100c20287ed080e 0xd842a286170666 0x172c1c1433391d6)) (q (w 0xeec20280450a32 0xe0e47588e9077e 0x15a405f81f718f9 0x2414199838300c6) (w 0xd8415f882711fe 0xe82199c48b0422 0xbbc179854300fa 0x143400a816f00be)))) (q (q (q (w 0x6b467382a5098e 0xe0e15f821b0886 0x2b843fc85770391 0x2c140768e1f052a) (w 0x2c5c58786dd1336 0x37cc3c087831436 0x30d443b886f0fda 0x145c62a840d062a)) (q (w 0x14e40fb81c30596 0xbbc1528a430542 0x98c6e98ea50256 0x329c2e585cd0706) (w 0x23a415f827304fe 0x8441b085450c2e 0x84647583330072 0x97412f8ea50c51))) (q (q (w 0x23a415f83330422 0x92c13a81d28423 0x23ac30b81e8862b 0xcce13f825e83d3) (w 0xe0e4568b4710ad 0x18402e849717e1 0x84400882bf18fa 0xcac41e41e983d2)) (q (w 0x84405181e88917 0x146603e82f283d3 0x7a6108840903d1 0x184a0a7c189029d) (w 0x626625861107da 0x233a108c2e90015 0x8c42ff45358c22 0x1be42a146298bf6)))))) (q (q (q (q (q (w 0x322c49c8c928d9b 0x209e0cd81c28f7b 0x14ea474c27d16f9 0x100c23543b18762) (w 0x1d4005446b885e 0x22da039c07300ee 0x104403940759766 0x1eca475c41300ef)) (q (w 0x129444c48ff962e 0x1d1e3a385b2920b 0x3432489c21b0ad5 0x32ba48ac07d0b1e) (w 0x6b2366c58d0d9a 0x15c442349198436 0x301c2ee492d909a 0x162416b85fc9263))) (q (q (w 0x24e60fb82a485af 0x320c03c81731ba9 0x378c0e6494d84fe 0xa524aec8a7113a) (w 0x263e4cd8b170836 0x19ca244c4891185 0x226c4c9ca6b15ca 0x2a4d8c88b113a)) (q (w 0x184c66f89c78996 0xb8c00549ef935e 0x26bc4f789f585ca 0x284617785f093ef) (w 0x1ccc06586831911 0x1a0e3228c530cca 0x136408783c70d61 0x15dc65b43c79636)))) (q (q (q (w 0xa7c0b782f28d63 0x281c44842f3854a 0x284e6d9800e8e67 0x248a0e4c5570391) (w 0x151c4bd891b03ca 0x189c35286e9071e 0x11bc5ff809d079e 0x1ab439b8b0508e2)) (q (w 0x17ec0ca877f0f06 0x15dc4de86811c1e 0xcb40108a9d0d36 0xa4a352c4e3064a) (w 0x15140ed429381e6 0x2c145fd89111196 0x218c73a8209120e 0x76e20b835f07f6))) (q (q (w 0xd4402283810a29 0x82628f82a308ae 0x1cf20edc1db1132 0x18e423887570516) (w 0x136c389871d0d5a 0x92c0c288bd0fda 0x21dc13f8e070703 0x2224426841703b6)) (q (w 0x381a4bdc86303d2 0x289e43b8a2584fe 0x2a1a51bc51f17c1 0x10340394a7d835e) (w 0xedc1d0440f881e 0x102c544c53d0a86 0x163c5a44aa7881a 0x14f41f385409553))))) (q (q (q (q (w 0x146603d8518958b 0xa7443183cd1221 0x1a0c2ab8008879b 0x2f4c19f83f904a2) (w 0x1ad41ad8a690e9e 0x1f0c45987ed1636 0x22f446288330ffe 0x241c37886a9132e)) (q (w 0x1a0e4ac87130dee 0x2df404589c90045 0x2bec3b549c98502 0x226451b86830e0a) (w 0x3cc140886301ca 0x272445987ed152e 0x229c0798889118a 0x1c165648a6a8d07))) (q (q (w 0x28de1f481750015 0x105229bc5370e29 0x98403880a3124a 0x2ada20ac0f304fe) (w 0x31e254bc0150636 0xfb4194439d873a 0x184c3088e65156f 0x20fa574c61715c3)) (q (w 0x27bc55982cb0e7a 0x27bc535889a93df 0x27be4458017113a 0x125a05bc0b700e5) (w 0x9f412f4497802e 0x2bf6639827095d7 0x17c2575c0bb15d5 0x1f32585c5ef16da)))) (q (q (q (w 0xe044264b3599fa 0x21e43cc85028703 0x3725a1c83b10a2 0xf7c1dc844f00f6) (w 0xf7e3f4840e81bb 0x20a441287210015 0x1a5634a87cc8e43 0x17c2508c2c71421)) (q (w 0x23e218bc5f3062e 0x2da45f74b498ada 0x34aa5b3c2d1149a 0x2da616682cf0556) (w 0x2dae4288d0f10b9 0x2db643c874910a1 0x142a245c48b107d 0x13be2778725032a))) (q (q (w 0x1d125aecb5d1911 0x12ec64a4b6f9382 0x79c35386c500d6 0x4f4286406b87a2) (w 0xafc63f82a50142 0xf4668d846683cf 0x183a01bc0d7006d 0x21fa06bc61102ee)) (q (w 0x19cc42d450d85a2 0x22b2362c85310ae 0x2272215c8ab0856 0x119c4cf4b71894a) (w 0x1e8400881c49703 0x296a3d0c26b04d2 0xca40c487d907d2 0x311c2c68ac102ee)))))))) (q (q (q (q (q (q (q (w 0x2f4410185908fb3 0xe246614203846e 0x36041ab8a5a846f 0x164c2ca800a8b23) (w 0x103c1148aa69583 0x68410b808e8453 0x2bbc44b408f8482 0x340c42642179096)) (q (w 0x2e7630b83d28483 0x2ec64688b151131 0x2b6a0e3c23b038d 0xf9c2d08e7b00f2) (w 0xd561aa851487cf 0xdfe1f38d0706fd 0x8742f985cb1b65 0x5c1db837f0ad2))) (q (q (w 0x37f210ec40501e6 0x38e43c18b050052 0x1474254856d144e 0x102c0cd8e0706b2) (w 0xe44060807304c2 0x1c6e482c7072a 0x147c2fa8017070a 0x17bc2e5840501e6)) (q (w 0x151c0914029843a 0x289c71c87870c72 0xd6428e856d0f32 0x984205819b1c0e) (w 0xe541c880c100e6 0x5c0038dc9058e 0x3cc28f85f50552 0x8742f785cb080a)))) (q (q (q (w 0x1e6409140298052 0x1e1c39b86391002 0x289c2b68e390efe 0x2c3e581bd011e) (w 0xe1451282ed0f16 0x121c241805f0552 0x8742fa80070816 0xdfc1c8839500e6)) (q (w 0x5c20280f30052 0xce44ea886a8053 0x1e9452b408f9bc2 0x12a4513808f00f6) (w 0x5c003840b144a 0x295a047c40501e6 0x8761ff87d500f6 0x8741e185450901))) (q (q (w 0x147c2058a25144e 0x33ac031808f12ce 0x3cc00a8017000e 0x10140608029080a) (w 0xbbc6e4402980ee 0x218a014c02900be 0x232c42688990ebe 0xcac3a44077914e)) (q (w 0xa62098028811f 0x30620282a301e5 0x21c44348dbd10cd 0xa4060801710ee) (w 0x2d8c44c437f880a 0x1c4e4439190c6 0x2cf46e64395802e 0x9a40688d7f06b2))))) (q (q (q (q (w 0x104c03981bf04da 0x3cc00b80070822 0x3041bf83950502 0x1ca003c4050052) (w 0x1044209825b0356 0x22346de88ac8053 0xb1420280288183 0x284a003c00711fa)) (q (w 0xa616285cf0b92 0x359212dc6eb10d5 0x1014079437f88ba 0x248c2538bd2872b) (w 0x1b3c350864f00aa 0x296420743e78d8e 0x6fc4f4441386a2 0x120613f8c130f22))) (q (q (w 0xa0406a89b7081d 0x173e30b85d08b43 0x97a350ca73000d 0x124c5c546eb858e) (w 0x29bc2f744938be6 0xb0624982c111f6 0x35923a4c46311b1 0xa0423188e905c2)) (q (w 0x1e4623085d68f17 0x5a23ccc0bd13f5 0xe820b4c04701a6 0x158c6da81ed158a) (w 0x1f56203849114de 0x1b3247dc04702d5 0x163c2b346cd8eb2 0x163c1dc45678016)))) (q (q (q (w 0x248e25288428773 0x2d9a4dbc4a510b1 0x216c42289e98496 0x1ca509c881116a) (w 0x226a204c409080e 0x382500c8b11402 0x6144254a27814e 0x2966551866694af)) (q (w 0x2a8e4278b6310cd 0x248e41e89231541 0x1e4e2fd87cd0f25 0x2132244c6690911) (w 0x12844584adb9246 0xca408c4b3d9176 0x24f25b1c07d00f2 0x13241144b678756))) (q (q (w 0x8a2265c44f0996 0x2ef66bf82f1047e 0xd361a68459089d 0x140a22cc2e908c9) (w 0x3924189450384ea 0x2242189c89f10f6 0x2efe42d884512ae 0x4a206fc01101bd)) (q (w 0x4409241298022 0x460088126978b 0x492070c01301c1 0x29c03940138026) (w 0x2860508072814f 0x1ca051c0a300e5 0x2d403940a98152 0x46e08d8072816b)))))) (q (q (q (q (q (w 0x1ca08bc11700e5 0x3a1447540738172 0x4962c6853a8173 0x1f52093c4051c0d) (w 0x102c2c547d58172 0x160e27585828b17 0x349a366c58d0d99 0x176c51c4bc982e2)) (q (w 0x14e02981c89473 0x10220e4ce0f18a5 0x185c3084bd1837e 0x2f9e0cf853c97c3) (w 0x2fa62bf82d30bf9 0x147c1a889cf01b9 0x9825fcc457008a 0x9fc0d188d7023a))) (q (q (w 0x27443b98a1b1306 0x220c2b68617110e 0x55c16d411d8ade 0x9dc1258d49060a) (w 0x614165807e85b7 0x97413e883b130a 0xaa43b289170346 0x348c3b3863905b6)) (q (w 0x1fe3ed880f0bee 0x4d46308c6309b9 0x15542ab85a50572 0x1e7c4e8807f14a6) (w 0x25c413b856d0496 0xb6c3b289170eba 0x221469187670c72 0x138c3ed880f0bee)))) (q (q (q (w 0x1fe2bc857b023a 0x9f406180eb1075 0xae41348271026e 0x12b416d82cb05ee) (w 0x16d45c6855707ea 0x2c144c686391cfa 0x1d943b381af0366 0x348c13b89410ec6)) (q (w 0x1f6c2ed8617110a 0x92c2fb879f101e 0x68c46b8884826b 0x286c4c489831a46) (w 0x39f457887450552 0x1fc09a88870aa6 0x69c5cd407f8496 0xe6410e41358aae))) (q (q (w 0x8766e48e6100be 0x92404087430ccd 0x193a16dc32b0aae 0x1e4a17bc3d9044e) (w 0x238443e4a53894a 0x21e443d88810866 0x20ec38f887a91c3 0x136a38fc87911c2)) (q (w 0x1af438a83030cfa 0x155c0d88c408cfb 0xc9400f8009062a 0x106c20c80b1015a) (w 0x286c58b86990ff2 0x61413a824b0cfa 0x1f6c67688511076 0x220430b879f101e))))) (q (q (q (q (w 0x9fc43241b190f6 0x6142508bba8cfb 0x115c41d887d13a2 0x21f2470c5d508c6) (w 0x118c22b883b15b2 0x39f408e886495b3 0x154c4e88775160a 0x1c7c440867d11c2)) (q (w 0x3cc43f81b1110e 0x128403689d0823b 0x1c6c5c9881480db 0x245c7098e7d0b6a) (w 0x1e0c3c28a9d160a 0x1e4c2bb824b0f02 0x1f6c43e84b510a2 0x2204079887f0f3e))) (q (q (w 0x21920d8c11d1112 0x6c60d8811d1392 0x1e0458b86a50831 0x1e4a38fc4a50d62) (w 0x61426d871112a2 0x22240d8883b094a 0x476079887f023a 0x21442ab8e130fc9)) (q (w 0x5f41fa8cbd0b5e 0x1f6c26d84d90306 0x15dc5c6879f101e 0x1e1448b88811112) (w 0x1e0454e8783160a 0x222425285770bf6 0x101443f41b19102 0x1e820d8c11d0362)))) (q (q (q (w 0x292a3d0c7a9134a 0x1752200c4930802 0x124e08e845d0cfa 0x6c4249807f10c9) (w 0x20ea249c88110a2 0x2e24230887d08aa 0x5a45a144558ba2 0x21e4291845500fe)) (q (w 0x21fc08e88810926 0x1fe42881b1002e 0x4762508a851945 0x6c64e88ac915dd) (w 0x294a22acae51945 0x2192249c4a5134e 0xa8c3d4c417144a 0x5cc06f481580fe))) (q (q (w 0x2696134892f11c3 0x9fc201840917a2 0x17b40d58b86934f 0x1024213825f04c2) (w 0x28964d3807e884f 0x269613f81bf1349 0x109c2174a538812 0x28942308b61017a)) (q (w 0x3440c3442784fe 0x11c07e82c3157e 0x9fc3b48461017a 0x6b420189a4830f) (w 0x9fc130825f0432 0x109c214807f030e 0xa8c0b4442790ca 0x20ec2d0887c8853))))))) (q (q (q (q (q (q (w 0x1b7c3898b8f0f2a 0xfec20c86f712b2 0x109c43d807f0656 0x1141dc4a2590ca) (w 0x168422b835117ae 0x6141b543b98a3e 0x26cc0af862909b6 0x265c3898659175e)) (q (w 0xdae378895912a2 0xdaa542c4ab0832 0x205443f436b8956 0x1bf44cd8781003a) (w 0xfc45c18339086a 0xc7425584e70f2a 0x21f41b5841b150a 0xee43ed880f0a02))) (q (q (w 0x13944418a2510f2 0x109c43d807f10ca 0x26cc3148cee8f2b 0x254425e8baf1772) (w 0x1e5438a87111336 0x21f4255836b0836 0x1f6c51288790772 0x1fc280879f101e)) (q (w 0x13a4432842710f6 0x2144272888309ce 0xba401b897886d7 0x14542b381bf0696) (w 0x219428f83230a2e 0x1fc2728883169a 0x116201bc36b1112 0x32bc5f089f307ca)))) (q (q (q (w 0x274419c88870d9a 0x2c5c36f8773073e 0xdc43c8a6d0dee 0x22242728b4d1106) (w 0x109c43d807f06d6 0xf4c3ec403790ca 0xdac36a888286d7 0x109c43d807f0c2e)) (q (w 0xe7c3c68886873f 0x21e401b842710f6 0x21f42558a06806f 0x222443c842710f6) (w 0x2db441d439f806e 0x1fc432839f0b42 0x21e419580371112 0x2d4a01bc42710f6))) (q (q (w 0x2694530439f8c32 0x136c38a827f17f2 0x109c43d80e5030a 0xee603f803710ca) (w 0xee222cc2810ec1 0x174c22b86170fda 0x116441d851f0bae 0x11b403f8865006e)) (q (w 0x1ea443f43b98cfa 0x1164213887b0772 0xee603f8865006e 0xe7c22b8a0d10f9) (w 0xdc22c883b10f6 0x245c3b9807f10ca 0x221c2a985dd0eee 0x5c44484270772))))) (q (q (q (q (w 0x19f456c85d6873f 0x1ddc48b839f10fe 0xee444385530bba 0xde03f80370a3e) (w 0x31d203fc4bb08a1 0x2f8a1cfc9cd0b0e 0xee62bc85a50efa 0x136426d83ad03a1)) (q (w 0x2940b6801283a3 0x2940b68bc4814b 0x11841618c48814b 0x119428d42c3817a) (w 0x109e54c840e875b 0x271a228c2830f21 0x9f461c44658992 0x142c11785048977))) (q (q (w 0x1c4c13f8eb6845f 0x141622e89ce89cf 0x2e12285c40310d5 0x148c39545878a92) (w 0x28c68c8ce28cfb 0x14aa36ac76b197e 0x4f4052452b8af6 0x1e5663588c88efb)) (q (w 0x183c30882e308c9 0x12840738c888f3f 0x15f425c896281cf 0x1f6620280388f53) (w 0x1ac63588a9f0d35 0x12ce25984b70ca5 0x5c2de82a91c6d 0x85423f82a4896f)))) (q (q (q (w 0x12dc47e861b001e 0x5c2de82a91112 0x11fe1548332801f 0x218a25bc6190e55) (w 0x1c4c56d847d132a 0x106437b89590dbe 0x215429b895c88fb 0x11f623e883f1bc6)) (q (w 0x14de2f080ab08fd 0x205658b89710836 0x222c41e84e71501 0x334c38944e7920a) (w 0x39d41fd81cd10a3 0x115c22d84e708fa 0x114c384447d88a6 0x11f422b888f0bb6))) (q (q (w 0x2ed41f2854288fb 0x320c0fb8ded069a 0x230a273c0d516fa 0x15bc46447099d32) (w 0x345c36348799186 0x12842f2893105ea 0x22d43f7882306be 0x2ac46b82a9002e)) (q (w 0x2492411c27f04c2 0x1d5c422878b8f16 0xaa441188ab0496 0x216c13f88d704c2) (w 0x1de431c8777122e 0x68c437851f13a2 0x33fc3b98a1b1822 0x15cc2ba88c513a2)))))) (q (q (q (q (q (w 0x21e43798da30ade 0x2282411cd8d0a3e 0x1d5c42387990bca 0x235c154885d0496) (w 0x21c413f82610156 0x286c31c84fb0346 0x208c4e887730ef2 0x363428f88790de6)) (q (w 0x22442b788928bcb 0x23f66cc88c49047 0x3042161c2830585 0x2c144888de31d16) (w 0x1dcc3ba8a1b162e 0x11c14182c30bba 0x27441fd85e6920b 0x2a8a4aec83d0bcf))) (q (q (w 0x1d5c0d182a911ae 0x286c58286391822 0x27443b987750ef2 0x2416125890512ba) (w 0x85a49ac4a71269 0x22943a582c3122e 0x225c4f883fb1222 0x363402389051af6)) (q (w 0x245c5778836920b 0x274442a87770586 0x218442984e50f1a 0x17943c6c047120a) (w 0x257652c8a02920b 0x232444985e710b9 0x17966c685e5120a 0x12c41848935068d)))) (q (q (q (w 0x2e3c5ab8a6b1542 0x1ddc36e891706d2 0xfc1fd8a030ee6 0x128453a8862868f) (w 0xb0c426868f0bcf 0x1c45e89f1114e 0x147c44c80470bca 0x232c47e84e50a8e)) (q (w 0x102430b8b808d1f 0xfa4232852314b6 0x185c06b8e4f0016 0x37c497490593e6) (w 0xa403881ad1a42 0x147c13f899f08ba 0x393c23280d7120a 0x17942b689f30c2e))) (q (q (w 0x22ac5b2889e8053 0x22b2482c3fb116a 0x24d62b78e490866 0x17940038823120a) (w 0x245c31c89ee920b 0x2154488874b0e9a 0x185c1fd8b651652 0x8da4b1c9050bca)) (q (w 0x1c4c5e9846f1636 0x1bdc4ac86a9041e 0x1dac055841b0de2 0x224c429888b0aea) (w 0x258c3ef87a31026 0x17942b689f3093e 0x216419b889c92c7 0x27c219bc8b7111e))))) (q (q (q (q (w 0x22b45cb889b0a8e 0x296c19b8963111a 0x2d3c1408b61120a 0x2c01b83e90052) (w 0x1c72782e108ca 0x185c06b8be113e6 0xa62b6868f0bca 0xca430b81e90311)) (q (w 0x241630b80d713e6 0xa42f2856d0d1e 0x111c3ee840e92c7 0x1a3c4f9896308ca) (w 0x21c2223c5e50ada 0x614361468f8ade 0xa4347886e8d87 0x2dcc5b24447888e))) (q (q (w 0x12945b986948d1f 0x147c0038571116e 0x7a401b84471b46 0xe8c27e44478bca) (w 0x22da1d1c99112b2 0x1cf442e45e58ae2 0x1c7431c81e91b56 0x24b473c84a509b6)) (q (w 0x1c2f285710bee 0x15c42d088708fbb 0x59a496cda30fba 0x22b443884590d1e) (w 0x368c6c787dd125a 0x59e00385e50ae2 0x1602347c44708a2 0x179425285050ae2)))) (q (q (q (w 0x1c0b3868f10e2 0x21c20b3c4470ae2 0x111c30c85058e56 0x59e2b881670bee) (w 0x175c22b83471045 0x22d42b98575088e 0x216c0b388fd002e 0x9fc43743478ade)) (q (w 0xd1e2b78845068e 0x12843bb8ddd1045 0x175c45585dd08c6 0x22d4223828313be) (w 0x15240b388fd002e 0x40c4da45e5917e 0x178c23888810552 0x1c4c4b886ad18ae))) (q (q (w 0x22ac25084db10de 0x17944228347030a 0x5c45f88b50a92 0x21721a3c16711fa) (w 0x138431c85a90eae 0x39e43a885e10ef2 0x17962b7884710a2 0x136c24f8c8510e1)) (q (w 0x15bc42881850ada 0x224a347c16711fa 0x1e442eb893508c6 0x211c3a8c28313be) (w 0x1a3e2b784470d1e 0x15bc22387510bc9 0x23d21a3c3470d1e 0x1cf422b86c1122e))))))))) (q (q (q (q (q (q (q (q (w 0x9fc0c4885b0652 0x174c06b884503d2 0x2f8416589f3093e 0x21e430b85d10ada) (w 0x59c47e8347088e 0x21e422386170f12 0x17460b388fd068e 0x21e422386170a09)) (q (w 0x15bc0b388fd068e 0x127c33743478ba2 0x15b430b89f31732 0x14160b388cb068e) (w 0x245c28289d11191 0x141635d86c112e2 0x23245fc81b11125 0x14145f782cb17c2))) (q (q (w 0xd1c2b6885d0496 0xa0c42381671196 0x26bc22283ac8363 0x185c4f98be101ae) (w 0x100c03b43ad8b9e 0x111c2b689ab075a 0x1de141834702ce 0x6c41a38bf90f19)) (q (w 0x85a03bc0770506 0x2c5c38987730bba 0x11042eb41b192b2 0x1dc223856d0a2a) (w 0x59c6ca4077868e 0x1c5b288bc842f 0x22cc1fd88a7042e 0x85e0b3889900ee)))) (q (q (q (w 0x1e421d6c16710ed 0x179c45e44418502 0x21343958619000e 0x22cc10b83ad0882) (w 0x1dc0b384471132 0xd1c5e88516842f 0x146a222c56d088e 0x174c005826507d2)) (q (w 0x2f8430b82e702ee 0x9ec38b450593e6 0x2e4c04a809884f7 0x1aa448b841b08e2) (w 0x1db43bb8a1b162e 0x225c2508a030ee6 0x222c4468853111e 0x26644987df1026))) (q (q (w 0x244228dc54912b9 0x1ab4582846f0a52 0x2cf453587130e2e 0x92c28d88b11176) (w 0x1c14501451b87f6 0x146c42b885910c2 0x228458a88c88a37 0x85c00b80990a36)) (q (w 0x15b42828077088a 0x26610b8347088e 0x146e4468a551081 0x1dd4582891110ad) (w 0x22c41fd85491406 0x210a294c8ad111a 0x245c5358971192e 0x21c22e7c0170eee))))) (q (q (q (q (w 0x26443385cf1406 0x15b44828875042e 0x173e10b809900ee 0x22722e8c85114d5) (w 0x173c2e88169162a 0x219c10b80170132 0x2d9445245d18132 0x22ec44b82830f22)) (q (w 0x173c2e8889707f6 0x85c04c8905002e 0x173e2b6844700ee 0x14a22e8cb151135) (w 0x85c04c89050b9e 0x22c204cc56d00ee 0xca210bc88d0ba2 0x27cc5f081770f4a))) (q (q (w 0x1dc43a83ad0a53 0xeb62b68447068e 0x173e00b800711a1 0x229a2e8c27f0ed1) (w 0x234422c844512f6 0x59c1d68099068e 0xaa45bb8860888b 0x18e420d80ab0666)) (q (w 0xd7438a871d162e 0x179622c884b114a 0x141422c8a570ba2 0x15b42e783ad088a) (w 0x1dc1a38167088e 0x28dc4bc43ad8132 0x18542b685150646 0xc8e1a3856d088e)))) (q (q (q (w 0x182c3ba803507dd 0x1da42e98da50986 0xd3c6188d8d04ca 0xb8417382e90016) (w 0x15b422c80450646 0x176c04c8347088e 0x176c22384b7075a 0x310c5014035875a)) (q (w 0xc8e438825b1072 0x1f403c832916fd 0xeb403b8322888b 0xa8c1a34035806a) (w 0x136a01ac0350132 0x116441b818510a2 0x5c42c84a1109e 0xd1c0b3803510c6))) (q (q (w 0x2dda01ac3ad0132 0x2ac31c83330552 0x1da42ee8a010ef2 0x1164420885704fe) (w 0xd1c2ed854910d6 0xd403b88ad0132 0x26429488b08133 0x111c2b680351166)) (q (w 0xd603b834702ce 0x1fb40d1802300e1 0x286c2a884fb093e 0x1ffc52f87450e82) (w 0x13942a388330f86 0xdc13f8863117a 0x280c2e7402383d2 0x280c46840999196)))))) (q (q (q (q (q (w 0x2264151897a8647 0xd1e465803517b6 0x232c01a802310ed 0x2641918417068e) (w 0x11044d340239196 0x29ac459409990ee 0x31e43a589170806 0x218c00388bd006a)) (q (w 0x26604c851f1132 0xc8e06380c511c9 0x19c204cc099114d 0x20643a282a91436) (w 0x9d40c285470b5e 0x218c465803510ee 0x2134431824b118a 0xef44cf43478132))) (q (q (w 0x22621d6c46110ee 0x22cc3f683ad15ea 0x13ac00380350806 0x2641a388cb118a) (w 0x27444684099914e 0x218a011c0230132 0x2c1446580351d42 0x2a011c0230eea)) (q (w 0x26614f82df05ba 0x10240fb88f91271 0x5be0b78bc485bb 0xb7e13f89a50da9) (w 0x3ba1a3c47f0bc1 0x19dc077c18504ea 0x2eaa1b3c3670dc6 0x24c11681a507b2)))) (q (q (q (w 0x2a1c4ab873d18f2 0x5fc07780f102b2 0x1a7c31c8745026a 0x1b744c889590cee) (w 0x29d45c786db0dc6 0x1f0c3ff83fb1cea 0x229c44c803f1066 0x218c4268275030a)) (q (w 0x76c46240938806 0x31e41c885550772 0x1bdc4ac8b050e26 0x218c41987c30ffe) (w 0x39d420c889905b6 0x229a09acbb1082e 0x11c049813501a6 0x34e02382c28127))) (q (q (w 0x296c3b584110169 0x31e455c856d0672 0x22f437b8b050dbe 0x229c73a8b650832) (w 0x24c459828107f6 0x4d606988631132 0x4d40acc2931189 0x21dc06980931132)) (q (w 0x5fe5ee8a74826b 0x21da0edc89910c6 0x24c0ed815905be 0x24e09a884d1132) (w 0x2ef209acc6d0ee5 0x28544978c1301b6 0x8c4e48403081e 0x24c22b8d6503d2))))) (q (q (q (q (w 0x1a0c1c0402384fe 0x7a401b886301e6 0x32241218df682b3 0x266c31c86b51942) (w 0x136c0edc7150e3a 0x213445e818d030a 0xef42028bdd0812 0x1f0c2ea85d702b2)) (q (w 0x9fc46280931066 0x218c0f480371166 0x118c079838082b3 0x7a401b815908ba) (w 0x566011809310c6 0x3adc3f68a831099 0x359445380f308c6 0x8c0ac88d106fe))) (q (q (w 0x8e43b809304fe 0x21dc13f876905bd 0x82404980230546 0x2742011c0930046) (w 0x2cfc44d4093826a 0x56659688a0826b 0x2b1c45d871f1185 0x1fb46c687ad05d6)) (q (w 0x2744452420981e6 0x25c43c08b170836 0x1fb41ed8aad0efe 0x19a411288b4845b) (w 0x25c3514243894a 0x2e340d3830d079e 0x2fb420f847108de 0x1ab458289451b3a)))) (q (q (q (w 0x2c5c54e86810d4a 0x1e043bf87831436 0x230c384848909c6 0xa4e3df88611176) (w 0x33fc20f80950c49 0xe9c192838e85d7 0x57447186af05d6 0x17ec2ff86290afa)) (q (w 0x1db44a88773162e 0x57623885530bba 0xbae50a8bbd1825 0x384c2c482d31315) (w 0x38e45e3877e86ff 0x8c43a8039006e 0x5e402e818a8703 0xe6424384830ad6))) (q (q (w 0x6f4680853d0ace 0x23ac28b8a27033e 0xbb41c0856d02ce 0x147c1518b99096e) (w 0x186401180f30072 0xbb634489d0837b 0x290c0fa82bd11f1 0x145c1a580a90386)) (q (w 0x18ec2fd434b8a2a 0x8c57d834b0ada 0xa6a1a5c8750fda 0xd2c0b38d8d0442) (w 0x1fb4011887505da 0x2d62110cb59037a 0xa4a110c2210a3e 0x149c0558bbb068e))))))) (q (q (q (q (q (q (w 0x1eb4104822d030a 0x12dc5a7851f0482 0x186401187ed0442 0x267c5ac41bd837a) (w 0x18640de84571732 0x37646e7826a837b 0x88672085ee8413 0x191c353822b0c4d)) (q (w 0x3a115c4e50c96 0x18e44b0400f850e 0xb2c2e08767001e 0x31340f38ce704e6) (w 0xf04031821b042a 0xafc50885f10be6 0x3e30d88cf0a4e 0x13a41658a191881))) (q (q (w 0x15140a084fb12fa 0x31fc2f883170346 0x20cc3e187ff057e 0x18e43ae8991127a) (w 0x259405585c10ece 0x246463f41e7914e 0x17c418b81411272 0x259405581e70552)) (q (w 0x11e416088a70442 0x213405d83168283 0x9cc13c82bf04be 0x4ac15f8b8a83cf) (w 0x97c13e88768443 0x504056884d057e 0x106c11080ab03ce 0x233c2df875d12b2)))) (q (q (q (w 0x232c23c82c1114e 0x1952007c61b001e 0x9c166857503c6 0x1d9c31c8989048a) (w 0x5041e68e288283 0x188c154827312c2 0x93c128826304c2 0x1f0c3ff80ab196a)) (q (w 0x139452e81a31066 0x18e43b18b050a8e 0x2cba0a0c3250ece 0x5044ff41e787ea) (w 0x16fc3ae89911b22 0x29cc20288cb114e 0x3c444861b119e 0x13a4127874e8283))) (q (q (w 0x2ee4187846e8443 0x1f0c45987ed0d6a 0x27640e9422d917a 0x218c14e82770496) (w 0x13d4462822d06a2 0xd7c39284f309c6 0x1d8c4ba8b050d5a 0x256420d875b132e)) (q (w 0x50449e85bf0eba 0x2c4234422d919e 0x22c2b6884d14be 0xd440df8a5b10c6) (w 0x11ba120c8330f86 0xa4e1a183cf07aa 0x231214dc4a70e35 0xa4c4718241045e))))) (q (q (q (q (w 0x1fb425084a3081e 0x22f41af88330ffe 0x196c36b829b179e 0x353c43b80030c46) (w 0x88411685b904a2 0x242c48b83250836 0x24f44ac86ad160a 0x1d743b1875b0eca)) (q (w 0x22f43e187ff0b7e 0x233c00788890282 0xbd40c783e6801f 0x2e3448d85310b5e) (w 0x23f43e28d770446 0x20cc3e187ff118a 0x2c1446584e50a8e 0x2de4197422d9216))) (q (q (w 0x354465d8241868a 0x100c45987ed0d6a 0x265c48b822d0a02 0x1d6c3b286ad0e6e) (w 0x16fc0f3875d0ec6 0x229c46788bd06be 0x10043cb8d911196 0x186c467800f114e)) (q (w 0x151c1c8400f8282 0x1d8c58284011196 0x233c007861b0b7e 0x5046b688a68283) (w 0x233a007c8cf001e 0x3e00788d115f2 0x5062df894b0b6d 0x722116c30b071d)))) (q (q (q (w 0x13620e4c181018a 0x70a149c3f50946 0x1eec472429d8846 0x1d6448a42c18fee) (w 0x103c18c835907c6 0x1474699826c85db 0x21c04481408633 0x50427b841c8283)) (q (w 0x3c440180bd102e 0x1d743b28959131a 0x2e8c04180850b8a 0x261c5a241418156) (w 0x98c15483478b82 0x2e8c0d181410697 0x5062e0876312ea 0xda4371863905f5))) (q (q (w 0xb2c0b983190672 0x304c13f892f0552 0x20c042808911ae 0x204c0d1880b010e) (w 0x5044158ba30a3e 0x14742b68bfe85f7 0x1b843a283690672 0x22417d869d0d32)) (q (w 0x20ac28f88130106 0x17e401142fb8282 0x185c1818bff16a2 0xd6604380850802) (w 0x205c1ac8c09105d 0x1afc3a28c0d0656 0x25d434c86e1122e 0xbec0d781d90d3a)))))) (q (q (q (q (q (w 0x204c04380830112 0x5060a0882b0a3e 0x199a17dc8d71015 0x147c40985531622) (w 0x21c41782771056 0x2d9440d43598282 0x200c16185a1102e 0xe06044881f04ea)) (q (w 0x87447385eb15d5 0x101405c8a7312ce 0x202c1c08411024e 0x147c409804703d2) (w 0x8761ac814104e6 0x20aa0a0c2770281 0x7620a0c141043a 0x25d402ccbff00b2))) (q (q (w 0x9dc2e08763160a 0x7660a080870106 0xb4426e8be51c21 0x17c430b8023094a) (w 0x7a440780850112 0x2e8c0d182fa843b 0x15142db87450d32 0x8760438089043a)) (q (w 0x1afc34c8b0500b1 0x50404380830d7a 0xaa410e86f480b3 0x1641818b4505a2) (w 0x21c04281e9101e 0xe0202cc1d91056 0x118c40980470b16 0x9d42eb88031016)))) (q (q (q (w 0x764415805904e6 0x250c5d140598282 0x305c2db41418b82 0x76604380890aa6) (w 0x200a02cc059105e 0x9dc1a5421d81e2 0xd2e1548b4485f7 0xd2c12e827d1015)) (q (w 0x263431c80f11006 0x2142df87650ece 0x9dc17d80ab0106 0xd459085b485f7) (w 0x1d8405e8813102e 0x1fcc04380890506 0x134033804900ca 0xbec415804b00d2))) (q (q (w 0x151c2d9434b80b2 0x28fa1acc0870112 0x20c0428745161e 0xd2e1a588030156) (w 0x1943f9803506b1 0x1a402680670092 0x1641a583598096 0xd621a5c2fb1056)) (q (w 0xaa45a286bf160a 0xd2c130826304e6 0xbee02c82fb1056 0xd42a38b6f0b61) (w 0xbec0d180870112 0x19402c87f309ca 0x1a402680670092 0x9dc0a040598096))))) (q (q (q (q (w 0x16441582fb0346 0x202c2168c1280b3 0x1d1454e869b035e 0x15dc5ff874112a2) (w 0x1240268059100a 0x194033804b00d2 0x1d2c48b84b08093 0x185c200404b97fe)) (q (w 0x124419804b006a 0x14ea026c1d9105e 0x1d4c2a28b0b121e 0xd44f9849f009a) (w 0x214044804b0ada 0x20cc30b8017010e 0x1260ec882f0092 0x974055827d0439))) (q (q (w 0x1d94154898d04c6 0x20c04285c1068e 0x68c024882b04ee 0x12441582771746) (w 0x25d43b18d228097 0x202a024c0491056 0x18a024c0490096 0x124403404b822e)) (q (w 0x6c01686508093 0x18437c401b8092 0x10d466986fc809b 0x196377838e80b3) (w 0xbca033c059042d 0x1a603c807b0132 0x46c089839700c5 0x21ca041c1f703de)))) (q (q (q (w 0x5b458f88e715fa 0x44c57386130c2e 0x21617282a1161a 0x31fa043c1131059) (w 0x7bc20d80ab035a 0x16fc3ae8959053e 0x277444d4089961a 0xa840818089113a)) (q (w 0x103c2df875d0d5a 0x2140438a6f161a 0xa7c0f782a1002e 0x8fc101408585ca) (w 0x320a043cd7f05e2 0x22613f82df013e 0xc2c357854d071d 0xcc2718a788227))) (q (q (w 0xd2208bc031005e 0x46e3fb80310066 0x50647c81f71cb9 0x185c3fd892b13a1) (w 0x1f6a0ecc0310066 0x242c0f487831606 0x8942bb869b0ff6 0x7660ec87ff0062)) (q (w 0x46a101c40b0fd5 0x25b403841d983b2 0x1f7a10ecab304fe 0x115c0d187e31252) (w 0x9fc4cf821d12da 0x45c3f385010fae 0x383c396899103b2 0x1f7a08bc4e30236)))))))) (q (q (q (q (q (q (w 0x297c333856d17ae 0x92c2ee8775160a 0x1fec2a981170fde 0x100c3f1411b8fa6) (w 0x185c3ff84a5140e 0xa8c3f7411b8236 0x2fe408d87df022e 0x45c3f7811b0fbe)) (q (w 0x766559811b8406 0x100c3f1832b06cd 0x1f7c0ec87cf0fa6 0xbc019811b1732) (w 0x46e08b87ef005a 0x5c3f584a10875 0x46c3f3802f0066 0x12ac21d41d986be))) (q (q (w 0x1ffc1af802f0066 0xce08d87e703b2 0xa8c3e780ef0fa5 0xcc3ef802d005e) (w 0xbe33681170fde 0xbc4cb811b11b9 0xbc13b87f6805f 0x1d8c4ba8a868067)) (q (w 0xc43e9802d0066 0xbc3fb80330b8e 0x110c63f402d8fa6 0x1aa4531815c805f) (w 0x24c42ee876d12a2 0xc6024802d0aa6 0x2272019c6d70689 0xf9454440ef8942)))) (q (q (q (w 0x115c29141178a86 0x2ada08dc5d30baa 0x57630882a702e2 0x76613688e104d1) (w 0x796016804903c9 0x282a101c0491019 0x124322421d8092 0xbee024864685e7)) (q (w 0x18ba02ac04900a9 0x193a1a3c02d0092 0x194a1a4c049005a 0x238a1a5c02d0092) (w 0x187a1acc02d0092 0xb43134367805a 0xe4601686228703 0xa1cbc02d0c55))) (q (q (w 0xb43f24003805a 0x12401680088733 0xeb601687228013 0xf36024802d09a1) (w 0x7e0168049003d 0xf5601680490aa1 0x4e215cc0490571 0x2d6a09cc049005a)) (q (w 0x12ba1ecc02d0092 0x353a1edc049005a 0x12465e43f5805a 0x1244fe441d805a) (w 0x12401689728847 0x9be016826e885b 0x131221dc02d0959 0x1246204441805a))))) (q (q (q (q (w 0xb438c4447805a 0x12400e44798092 0x124234401d805a 0x11fe0168b6888d3) (w 0x14a14cc0490531 0x12403540538092 0xb417b406b805a 0xb411b42f78092)) (q (w 0x1241f342378092 0x12429543e7805a 0x1240e84483805a 0xb41dc41d1805a) (w 0x12419143b98092 0x1240ed4323805a 0xb402484b283b7 0x124016822a890f))) (q (q (w 0x72602481c8805b 0x214a024c0490581 0x215c42c885b1022 0xb061a4821c8457) (w 0xd2a256c3670439 0x15403244af8702 0x1564098830d079e 0x1784238846f0ab6)) (q (w 0x1ab44b88a030bba 0x196225853c80ab 0x359c25080171171 0x15ec3554131915e) (w 0x9ac0d7838c8897 0x28cc466438d84da 0xd42b888c68963 0x12de673887e8967)))) (q (q (q (w 0xd9a262c45f085d 0x1072064c3490192 0x11fc18244d182fa 0x199a26ec41d0606) (w 0x1d1438a89e109a2 0x846173821089d7 0x102420181bf0075 0x13d63a384de89e7)) (q (w 0xca40058ad70c25 0x14a620e88188a0b 0x982295c58f0a85 0x14444da454d8336) (w 0x2464131451185c2 0x156667884088aa3 0x185c282882101ad 0xef467640d795d2))) (q (q (w 0xf543a0450588ba 0x159e2d182f08ab7 0xfba2b5c2d10045 0x162610886090c16) (w 0x16c6039894d1459 0x159e2b385930421 0x8da22ac45514d5 0x6022d9c1e303c2)) (q (w 0x6da0c0cbd317aa 0x8ca0dbc34b0d26 0xca20cbc195032e 0x184a119c07d00f2) (w 0xac412860f0ace 0xea64cd83a88b8b 0x1f322e7cb250869 0x216401b850d1012)))))) (q (q (q (q (q (w 0x1fb42e9861903d2 0x1164421851f0046 0x35cc1c645d184fe 0x15dc0f4827f0f26) (w 0x89445d438d916a 0x8c2e888b5071a 0x14ea1c6c7ed1152 0x28c2b688e70636)) (q (w 0xdc3b5839d0176 0x7a413f82df15f6 0x22a451a88b510b2 0xcac3838c03116e) (w 0x8c3f6838d111e 0x374445a40a3882e 0x2544047888f17f2 0x2164168873d0d72))) (q (q (w 0x27240f480371086 0xe36051802303d2 0x22ec23ec47d11b5 0x28e43680a3071a) (w 0x210c3b4817f111d 0x227442c818704fe 0x155c21d438d8146 0x2c1431c8a5f0b6a)) (q (w 0xdfc58187830f0e 0x1ebc1c688b50aee 0xdc43688590496 0x34a1c6c0230a1a) (w 0x210c2308b61077a 0xe321dec85904ea 0x227443683bd03d2 0x5fc421438d8146)))) (q (q (q (w 0x2d5444780470586 0x22ec11288b50c32 0x22740118859071a 0x4c05a417f8146) (w 0x1a4752813d178a 0x97c12e8443054a 0xaf45a48af080d3 0x92c640425d8552)) (q (w 0x2c4452f438d8aa6 0xef62a98859006a 0x28421dc1ef18f9 0xb2c150829f161a) (w 0xaa431c840717de 0x297c57880370e9a 0x10ea050c24b1bea 0x1fa414f840700e6))) (q (q (w 0x2fbc01b82a90596 0x25c431c89770bbe 0x92c2a987430e9a 0xb740b78b0c8a1b) (w 0x68c13180bf00e6 0xadc17d86cb1536 0x101c20b82a9056a 0x5be13385de80e7)) (q (w 0x1854224897910d9 0x1ca431c8bef0596 0x5bc157803700e6 0x1434488866707f2) (w 0x1ebc42180a10ada 0x92c0bf83bd0aa6 0x110c1da40a190b2 0xdd461d8261085e))))) (q (w 0xa0c23080470f22 0x176c05082c3017a 0x2ac3b840a1877a 0x260c0d18b1704c2) (w 0x2c544478761116a 0x1dcc50d8283113a 0x2862a980a10bba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,104584258725185665296932883),(1,1842008533760098308),(2,16980213949),(3,139104932937947),(4,881445952768691939758376714258),(5,13825851550),(6,128656283115592),(7,17047683198),(8,981886984288174235),(9,981891931754954907),(11,2089179),(12,188421),(13,23576857594774246886965257),(14,126044610579306241390559253),(15,2804202359321729925138),(17,17047691390),(18,138553297944788),(19,1441184869865873447),(20,9187532519125547991151),(21,1153061707239088311),(22,492746814049868006792061154962635462164484),(23,139100771672212),(24,4686035996358801530884),(25,15053002574194771812418),(26,16712024175),(27,16711630906),(28,136903896236219),(29,1044962121505898662),(32,99141657449598617896943640),(33,145140366901257),(34,1245321),(35,1638537),(36,614054530138126393590352691218),(37,7527145383217088184475),(38,112712425496743),(41,911231467370733176041653895172),(42,15385147559110341353476),(43,15906611389),(44,68725785681990),(45,210015244574799),(49,13691617436),(50,1071986469458378936),(51,76170222797058266249281606),(52,9371927890724069531832),(53,2576101250941131395784070798860322),(54,562999987039543321),(55,188026622533719),(56,8486457138194748309656),(57,3969856633202254121505053445670866282279837700),(58,1053962167693033508),(59,136904902893679),(63,210015244476447),(64,27985092676),(65,8670884048183659585691),(66,9408979017502830321823),(67,5152313940969350606445128260706462),(68,9187442435588128784536),(69,118209782268057),(70,1148520721666203814),(71,572003886819516441),(72,119860593524939),(73,8389451812),(76,927844889882189994),(79,954864286945181847),(80,1121516164251361370),(81,1144051209180233813),(82,119857237680279),(83,13020446871),(84,13020446875),(89,1243008891927830546),(90,106663500783765),(91,106663500816533),(92,139103993307355),(96,8634040106776013750357),(100,963143647578591810421214339076),(101,1252017190694215698),(102,1071986469458370723),(103,873798943896707223),(105,136903493484697),(107,77078356174458872433131726),(108,9408879931715770310831),(110,574469468155680921612702646408),(111,963859941059395735),(112,963877534856052887),(113,9408893422719886155930),(115,12988048108997702787093),(118,153941828894725),(119,981901273375367252),(121,136904634491092),(122,1139530016427901081),(124,14094370921041806483550),(127,9408897950512796254391),(136,17613853160288775911932482322849480708),(137,118781573954090989240541253),(138,100067236470951),(139,8781708647608356454570),(140,1148547112495407279),(141,1153058409241305272),(142,463920795237294112),(143,9187550532425754198174),(144,9408974521052310233271),(145,11806970133056915472440),(146,1148547663124029642),(147,120408872771736),(148,981886984288190619),(152,136353804124255),(154,8043744303014377939028),(156,4612181473215975243780),(157,70729539708095724350251067),(160,9298230999066229366940),(162,12349350046),(163,199020128329802),(166,14832402589),(167,66497856766231382523576468),(172,8634031059444450443348),(174,77380661299234236452528298),(178,124825059142337090847719446),(179,136904902172783),(180,1121513418626875545),(181,1121514516997415048),(183,4612172440175714312217),(191,139654688620634),(192,423388396711551001),(195,1121523315103948953),(196,1153061706232447158),(197,10805805208),(199,195720317820963),(203,128452426897001783578976291),(204,77682892826165798889537686),(212,1315075283132653602),(214,11544076450),(216,1535866024821457004),(218,196819493969955),(219,2877899263074399174686),(220,1324114368627269666),(222,1144052860529049801),(225,100067236438178),(226,126455515504802),(227,126456656478375),(228,267919558300848245191616909080548060691799927966326788),(230,193522570059856),(232,106389493939676685070073860),(234,1121523864993988761),(235,1677910021),(236,7896035226495579611288),(237,7159945633243404843426568395235332),(239,69520245232862934485647510),(242,104576031423285594167795716),(243,8121049167),(244,16980582587),(245,12986868157646108950537),(256,194072325840918),(257,255039224581425708654999519236),(259,202317522141229),(260,8523323608043005337753),(261,14295179350),(263,1914088669464338473),(264,140201558532279),(267,1135024768070254678),(270,1747438439814627332),(272,27716444195),(273,233653469503535),(274,8523849831),(276,1071985918360535198),(277,8486484176286327496744),(278,12175328513094859710533),(279,1612345298024710191),(281,14967029935),(283,264946674236686412472698241028),(288,252565158334463871949644275778),(289,9372081023009017552991),(291,1333096279047479334),(294,103063877943512639090294824),(297,1787960941326123026),(301,14362787935),(302,71031365613885923420635184),(311,911226631667477257515941740572),(317,194071050715177),(324,1121523313560445091),(327,7181344845),(329,23623065679),(330,103371644043211582743494740),(332,1769956439092584452),(333,23623065631),(334,64685132308770368278347943),(337,136904701452441),(345,4685968444563615367218),(348,37479504587904174327562244),(352,23576857594774246886965252),(353,136903493099656),(363,1720444883556589615),(364,210015244214303),(365,5704851501),(366,8781708642108717629594),(367,9187518997883252039832),(373,345768261779940919540299452424952306974872),(374,71939757277226557825826978),(375,15906717853),(377,1769956437951479812),(378,1459212463790161989),(379,1751961284318208030),(381,1783467236833591300),(391,3652793136153727483908),(392,1148518522038804630),(393,9298212981920484507732),(394,1333088032240467993),(395,9445872496306011209884),(396,71032915189935411398230174),(401,215425143324316055107249823748),(403,186922681606217),(404,122609909481630),(407,11953868503918762827842),(409,136901815623828),(410,116561655931074),(411,1053962173800841306),(417,12027664488512367419458),(418,12027736546106405347394),(419,224855362748446),(420,213860246470686),(421,217708537167902),(422,8191322756459869184150),(426,1071984270166909123),(428,215509513912350),(429,188023401275471),(430,12987642854858751442976),(432,139104060407995),(434,69827377741883),(435,1751936541212688388),(437,1153061708111863994),(438,138552223965370),(439,1117023564975513766),(440,15637995657),(441,104466155413652),(444,122609909481623),(445,616564567167862796102271443080),(446,74961887255240151926341784),(447,69825900961833),(448,1787965338231652356),(449,1053959969072398398),(454,562984042308763689),(456,1769950939722170372),(458,16711991515),(459,1805979736741134340),(460,2988579729715075710980),(462,572017630715011113),(463,14094924830806597451855),(465,1878102206260617284),(468,15533280010836544045143),(470,1765463286167887918),(471,202317522116677),(472,1071986469458550989),(473,8117540287063462060180),(476,106389567794220720227450884),(483,479135186802387433974197980284826299883538),(485,202317388046415),(486,32705069070835729072779648942522450199650622390276),(488,537330662403524730311199080596),(489,1153061708111864023),(490,8376907545761727842981900785770500),(491,193521361985568),(492,225328059175747842285173432324),(493,940872817863775675576148656132),(494,117661972586587),(495,1071985918360404155),(496,23690125385),(499,471004797551800011190476262536428080349188),(501,127558852665510),(505,1441211807900737568),(506,124835942883488859645296644),(507,193520355352649),(510,58827831894057),(511,14027440328),(512,140754468823253),(516,1745058),(519,1761442),(521,1044962121573015735),(522,5050896940888629875429589170708644),(526,2878034376010418585604),(528,229255490068565),(529,2877899257575834312722),(531,1040449724174753942),(532,1121523315103940761),(533,70730646913569858668642342),(534,7220847336251717979489314869051410),(537,56630687998025),(541,8670816494189249052820),(544,65304815857148778797689194101604581380),(545,1400997),(546,1148544912935313583),(547,25692219515670119061798916),(548,14966522007),(549,202317388111919),(550,954873082366640212),(552,136904768659609),(554,56630956449865),(556,1121523314298642585),(562,140202699579566),(564,213312570884100),(565,74961518342876125981769876),(571,1035947769586303071),(572,38085258972482823352860702),(573,1058450378587398298),(574,76776087826058270620442749),(575,364826208527409156),(576,75264155635163200807690392),(577,215511728971806),(578,119858982281311),(579,1783477685348655150),(580,14094456525173351465084),(581,954873082366435352),(585,1035930177400168480),(586,15704965229),(587,1148539415243096220),(588,112162736734356),(589,1585384726779904086),(590,1135017065582338117),(596,139650460467263),(598,22972025741072761161400324),(599,23576488659887275137712132),(600,14020660539472852377660),(601,128651384258671),(603,9335034390480813768762),(605,117110606323865),(606,227057674674255),(607,1720444883825385559),(608,1148531167496462499),(609,8560244124936155218056),(610,8117526769666905809044),(611,9372022453122037629098),(613,77077802709076369751982230),(614,139652943790294),(615,138550948839485),(616,2878034376010619912196),(618,15704965219),(622,53170762899716148597516642848210124804),(627,581901339631761848417029382297),(629,1039902277465188234317653049348),(630,1612349146651091011),(631,1878197864107655203),(632,1657451114092388454),(633,1044962121438789815),(634,4058770136658272976928),(641,56629748113433),(642,9335174024062381400217),(645,14295679062),(648,77076917053675704140742808),(649,1148547663124029610),(652,139651869827254),(653,12987471708173145718870),(660,18279075635421405565786642239054905348),(661,1058472919918264490),(664,202317522362413),(666,9445849989301513732216),(667,1711504759880392725),(677,8560329699376321839267),(678,101166278271124),(679,195720251088973),(680,130304745685140),(684,16980353237),(685,7484481523201054344328221729185796),(690,16913375466),(691,72241988727621666817368238),(693,139654687350843),(704,1053952274168889438),(705,13355929156956256428111),(706,1720444883825049647),(707,1657393389530570793),(708,77682892686577302802784439),(709,1044962121841442999),(712,77077802691061419875950755),(717,69826169569321),(718,8781695141207252492488),(720,1121523315238166681),(721,139654017630367),(723,96723400612524579241836600),(726,84631596027065089589977096),(728,5050889508412727697095182735564949),(729,264946674236744958718098243588),(733,28723396658),(738,9445881512852323025079),(743,12618617908531926122583),(748,9445854489053589078169),(754,41875732759210351765581506739709116448),(768,1720444884026638395),(770,186922681212953),(784,109963377614933),(788,210015244501039),(790,102266259726501),(792,563016481123041336),(793,1148544913472151727),(794,14095023909999875964961),(795,1603340847549096009),(796,3547457),(797,3137661),(798,1657453321168732262),(800,3252489),(801,117110606168217),(804,1441211808303480877),(806,15495535255487798001684),(811,1044962119492493475),(812,210030344265807),(814,1585395725117882474),(816,3350805),(817,51682751315993),(819,202317387866160),(820,1144052858447954015),(821,3350807),(823,12987561780165693227102),(825,1540287703718486089),(826,202317522370633),(828,3186971),(829,3219739),(830,1153058409241182391),(831,186930399985749),(832,28253634610),(834,3514715),(837,69827377717307),(838,14295228511),(840,1720514711068786779),(841,3252519),(842,69825297252411),(843,1153058408234557623),(844,3449129),(845,196821105041446),(848,140754468937947),(850,127244128451356887637205061),(852,3383643),(853,202317522370607),(854,3416411),(855,3219787),(856,572013783632502822),(857,14094870821151811035227),(858,188022595969094),(859,1139541563380555949),(865,21542715417),(866,12618608891992795234344),(868,3219781),(870,9408897950511454011578),(872,3187015),(876,1441182670305599515),(878,3449161),(879,3481929),(882,3187019),(883,9372008968161947238558),(885,139100570230932),(886,15385080012813586153514),(889,15705358435),(893,486447590541025353),(895,12617973797),(897,113261375897703),(900,1144052859253260399),(902,1144052852139614315),(903,1040445327000658083),(911,572013783632502869),(912,1153061708111732919),(914,27985199154),(915,136355147055172),(917,140754200363191),(919,1715931938080702502),(920,59380540809289),(921,1035937872303865941),(922,3383659),(923,3416427),(924,3481963),(925,1139541563380818125),(926,175926021529625),(927,28186378265),(932,140754200109209),(935,27716763698),(938,1603340847884378153),(939,1441184869328953369),(943,481931894272106521),(944,1121523314298650777),(948,1121523315104096440),(949,12349358228),(951,563010433741979690),(952,1531343734301212692),(957,24696717357),(958,119857170538645),(964,140754200363161),(965,623997044029253791997020545173),(967,9150639005131887558712),(968,1121523864859771033),(969,1720501513976012894),(970,13356577745123197026346),(972,117110270623897),(974,50033618231369),(975,1153061708313059515),(976,628943061419812750287948931224),(978,127558852796623),(980,572023679237087288),(982,1144052859253981268),(984,77380624522849026870829141),(985,1531362425193857109),(986,195720318378052),(988,194076151357525),(990,572007186294095894),(992,1630362445917511754),(995,1035944471051493460),(996,66527702081604),(997,127558852403371),(998,210015244501051),(1000,1720477324451766366),(1002,1139539913173803171),(1004,16711901371),(1008,12618608884295005880407),(1012,1071985916682657955),(1014,139652608213087),(1016,119861129764959),(1018,981902380738797652),(1020,22817710157),(1022,30830375736082308503060484),(1024,199018987479114),(1028,210560637804569),(1034,15534036648009535561813),(1036,4058770117964964692000),(1038,572017631923200022),(1043,100067236438181),(1044,1153061708111732943),(1046,1139539913106489500),(1048,1712331),(1050,195720318345284),(1064,2891901),(1084,1135035764393869423),(1129,584378731052155643230454087876),(1130,12214804537),(1131,136901815623844),(1132,140754200232089),(1133,1144052860529082551),(1135,68726389317673),(1139,139104127639708),(1140,118210252169369),(1141,1794210),(1142,2809977),(1143,195724143591522),(1144,4612149940871892738107),(1145,1049465171914481850),(1146,12987543765767183712350),(1147,196819762864166),(1148,1071985916615409820),(1149,1121514518138511513),(1151,1896153995010867285),(1152,423386199433461828),(1153,27985092628),(1155,3481957),(1156,22818234453),(1157,3481959),(1158,3088741),(1159,140754468577483),(1160,202317387923497),(1161,138554371571877),(1163,3514721),(1164,15906152610),(1166,1071985917487964323),(1167,1612347497383649353),(1168,3320792278522405650501),(1169,12987489722571655471128),(1170,616564567426117206536262721685),(1171,195720318345252),(1175,136901479940246),(1176,563009333358190666),(1177,1540287703517159503),(1179,69825901346866),(1180,1058449279075770522),(1181,13209409044480025878607),(1182,8120868932),(1183,27649843256),(1184,544996034964029478),(1187,66527366152197),(1188,13208364209366475857993),(1190,1121522763334697119),(1191,544996034964373574),(1192,3383679),(1193,69827109412951),(1194,572023680042254392),(1196,3416405),(1197,1603420021513486404),(1199,8633932013241286017178),(1202,66526158192660),(1204,128657222639702),(1205,22817710085),(1206,1153058408234655928),(1207,1121523864994226360),(1208,3416445),(1210,3481897),(1211,25502392379),(1212,136901949841558),(1214,139100973129882),(1215,1540282755445907475),(1216,563009331948642352),(1218,66524614565913),(1220,3449209),(1222,3514649),(1223,127247928980600508943941652),(1224,3416421),(1225,463922444773285961),(1227,3383639),(1228,544987237797380152),(1229,3449175),(1230,104465886863513),(1231,140754200232119),(1232,1720571878760570927),(1233,66526762311736),(1234,9187518997881305718936),(1236,3137657),(1238,1153061707843354831),(1240,65894353330333916787884116),(1241,210015244443710),(1242,1148521271623344282),(1243,119855291031592),(1244,196819494158374),(1245,196819964190790),(1246,196821105041478),(1247,193520154107936),(1248,231454446207012),(1249,106397278542245781333016608),(1250,954829648704471113),(1252,9372067503961651208345),(1253,76775423657701020904767550),(1255,136904768684215),(1256,3113085),(1257,2793597),(1258,69824827408446),(1259,2892117),(1261,23892639749),(1262,190221619224602),(1263,136904768675993),(1264,193520355319840),(1265,1153058409375260825),(1266,1603418372179566597),(1267,69827109306430),(1268,572007184414875673),(1269,860289795624386711),(1270,1044962120431952035),(1274,140201558532283),(1275,1153061707843297467),(1276,68726725296178),(1277,100616321048724),(1279,8120868884),(1281,25502392427),(1282,1603340847549161545),(1283,6308929609),(1284,138554371563692),(1287,1540282755446349903),(1288,140754468815005),(1289,8486484160889943482470),(1290,954864287280816280),(1291,15532581896262875619353),(1293,3449189),(1294,188029843726358),(1295,12349374525),(1296,1441185969377484837),(1297,1148544913472209071),(1300,23891632196),(1301,127558852591727),(1303,932356736383549611),(1304,119860459299015),(1308,1053968765030989860),(1309,3023169),(1310,210015244607575),(1312,8560226109437798056007),(1314,25233924121),(1315,136904768561305),(1316,11806488197316097802265),(1317,140754468823260),(1318,210015244476475),(1319,195720318378020),(1320,1589840494832894011),(1321,9187518997883319148696),(1323,138548666662945),(1325,1071983718196240547),(1326,66527702040612),(1327,202317522370601),(1329,210015244607582),(1330,140754602934383),(1331,1585455091161882656),(1332,193520154107984),(1333,193520154107977),(1334,22817710153),(1335,139103053717676),(1336,544987237797265430),(1337,140754468823259),(1338,51681945788441),(1339,4685968447310783823923),(1340,3800470679781103681558),(1341,230905831211037),(1342,1333157302681018376),(1343,69827109281817),(1344,23623090201),(1348,8781708644858772078762),(1349,25300811808),(1350,860289794953273506),(1351,8120942617),(1352,81921737138232),(1353,101714825781333),(1354,25301082143),(1355,1062978717763453100),(1356,1040435979809480854),(1358,3449191),(1360,23623090249),(1362,1121523864994128056),(1363,1071985918360535210),(1364,1058472920455176358),(1365,8120868937),(1366,210015244574814),(1367,1477227412391010374),(1368,8120868941),(1369,140754200223897),(1370,995413729377616028),(1371,131406606549150),(1372,180325611806790),(1373,1117009818194198692),(1374,14094897809208229158973),(1376,140203773485214),(1377,1139513518182981717),(1378,129758144356522),(1380,3121505),(1381,23690453052),(1382,68725785460768),(1383,25636626463),(1384,136901479096343),(1385,69827109380190),(1386,16913375389),(1390,3137905),(1391,8389599288),(1392,9445881512302567145662),(1393,27985420396),(1395,122608164495519),(1397,103366375219353),(1398,1148539963388158127),(1401,4058747620860099223622),(1403,1540287703248609302),(1404,1024121),(1405,119861130461347),(1406,71335294362910144979026070),(1407,196819964190758),(1408,1612349146651091017),(1409,210015244632123),(1410,3481969),(1411,210015244443679),(1412,68726859202608),(1413,9445872506202018709708),(1414,1058450378654703779),(1415,3449113),(1417,68726859595856),(1418,8389304393),(1419,3449173),(1420,69827109437531),(1422,140202632265839),(1423,1148547113099706558),(1425,1148554809680781487),(1426,127558851878983),(1427,855787295844130979),(1428,128657088421972),(1429,1058450378654703791),(1432,1914073826997092360),(1433,1540300897656692806),(1434,69825297080345),(1435,140754602672223),(1436,1067481766225600674),(1437,1139539911093215405),(1438,1135026967227105375),(1440,1135007169038352444),(1443,69826169520169),(1445,1053946229137195179),(1447,1153058407294886041),(1450,1153058409308397769),(1454,12618428731513885122647),(1455,1153058408234410137),(1456,1153058408100192409),(1457,1148547111958536367),(1458,409875400551432265),(1459,66526158397517),(1461,1720503712999268392),(1464,981901275522916436),(1466,202317522141225),(1467,175925887311897),(1469,732949363068074816991870132232),(1470,968378385838825625),(1471,1148544913472184495),(1473,9187518994583979081924),(1474,1657384043681734697),(1477,1153060608599883932),(1478,24696963149),(1479,12101424440460393652249),(1480,1135028614817333413),(1481,23623090205),(1482,1153058409308299417),(1486,9408979025202566193367),(1487,10920972421984172711972),(1488,136355146301539),(1490,1035911485702774808),(1491,66526762426390),(1492,13691756731),(1494,68727597391928),(1495,188025011888150),(1497,8121049124),(1499,188023938146383),(1500,1540282755445858323),(1503,10921508429511713931300),(1504,1153058408100200601),(1505,1135033564296896598),(1506,981874339568910491),(1508,1148546563276267675),(1509,1062978718233215141),(1510,13208440770560141221967),(1513,1558297154224087069),(1515,1121527164602867913),(1516,7969822189045649948808),(1517,60480320872521),(1518,17047396447),(1519,202323562184812),(1520,1148557009912447166),(1522,2892097),(1523,1071986469458206883),(1524,25636626479),(1525,1441268439192338492),(1526,1612349146650714147),(1527,1441185968840581145),(1528,1139531665695416468),(1529,25502392397),(1530,96716353235677842633973797),(1531,109961363914785),(1532,1121523315238314136),(1533,195720251088969),(1538,1720503715952058462),(1541,209464347951184),(1544,195721459228708),(1545,136901949841574),(1546,1148544913002586302),(1548,1148521271623344298),(1549,4685968450061173481513),(1550,11806479187917081387033),(1554,66527701835817),(1555,544996035299770424),(1556,1135017067461705822),(1557,1873557925038669862),(1562,70126184012817579273388168),(1563,1711506412571246694),(1564,117110606332057),(1570,140754200207513),(1571,1153061708111863998),(1573,113812272791734),(1576,66524614721561),(1579,208915598770235),(1580,25636626511),(1581,186922681475101),(1582,12545227168736659046429),(1584,1441185969377509405),(1586,8120975410),(1587,1486237360290619461),(1593,1062978720112107682),(1596,202317522083881),(1598,103365637062804),(1599,139100771614868),(1601,1035929081647218838),(1602,1148548761762881719),(1604,188022595969046),(1605,1720444882751512638),(1606,1153061708312830135),(1608,130305819607204),(1609,1540300897656692758),(1612,1148536114761744543),(1613,207264854679577),(1614,13355938164705535516714),(1615,1603410124566347844),(1616,1540281106178498585),(1617,1540287703517159497),(1618,1720444883825287255),(1619,16711622793),(1622,1053925883809447993),(1623,1148547113099509926),(1624,631424683859137706774054232215),(1626,8121049138),(1627,1720444884026613847),(1628,130305551278274),(1629,1540282755446251587),(1634,14430150777),(1635,23690125332),(1639,23891640325),(1643,210562785697818),(1644,139101912670395),(1645,117110606168221),(1649,954870333856481429),(1651,139100973129898),(1653,139099832082580),(1654,140754200346777),(1659,534854781291855223646099546248),(1663,8389410884),(1666,66527030706212),(1669,1148519072331587750),(1671,210015244607547),(1678,1148547112495603902),(1680,11544092837),(1684,1148556460089393342),(1688,1148544913002389663),(1692,9408915964910835785879),(1694,9408668240539762811033),(1696,1148531167764930743),(1699,105015575634082),(1700,1441218405373280297),(1702,2069031107329636091161573891203076),(1704,193520355352645),(1706,102815747006615),(1707,13356212885382383886410),(1708,1144052858179518559),(1713,2924865),(1717,1135035757280305188),(1723,1612349146919657510),(1724,226511610380409),(1725,138554169589859),(1726,112161260331164),(1727,139651869827258),(1732,238048428498969),(1733,1720501515855061054),(1734,16913350765),(1735,1053958869560975444),(1737,1144052860462088312),(1746,208922914275453),(1747,9298212972024074068092),(1748,1004420377399976102),(1749,1053944575909773375),(1750,1135009369202589759),(1752,14130777950603501305881),(1755,1148556460089524414),(1757,1035930177400258623),(1763,106663500767381),(1764,139104060408012),(1770,9187514481087538905250),(1771,1657463209659842668),(1776,9371999959316109574342),(1777,116561655005265),(1782,927846539149631651),(1783,9298122893429356421191),(1786,563010433809080361),(1791,14094267337698205089876),(1792,10201538617),(1793,101167352037399),(1802,732940295017623062850151153688),(1806,1711494314721255526),(1818,1053968767715844204),(1821,66527702081572),(1822,14094276359191110991956),(1833,186929594695765),(1837,7969853728537095381128),(1838,9298230999066229555356),(1840,76473266012294959618195652),(1842,131407344877727),(1852,128653061865505),(1857,199568743301168),(1864,9372081033454177394871),(1868,1144052852139614311),(1869,1148519072331587747),(1872,202317522362409),(1874,116558635663509),(1881,1747412050193326098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475635 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad417982310759 0x2a040b78c1d17de 0x284421416f84ea 0x297c48883f902de) (w 0x1de458289170c72 0x1ebc2ee87750eee 0x28642c824b0aa6 0x1c84044cafb0111)) (q (w 0x243c0928ced10da 0x28445d86171616 0x1584002416f82fe 0x5be05088bb02de) (w 0xc5c0a5833310d9 0x22ec30b816f0be6 0x185c200817f0142 0x52e0bf80a11176))) (q (q (w 0x11742298a530a45 0x5be4cf872b16c2 0x22ec0bf861710da 0x1d2442142678142) (w 0xcdc18b82a90eae 0x1d34508863904ce 0x22dc01a85470b5e 0x22ec30b824b0296)) (q (w 0x28642c817f0142 0x52e05085bf1171 0x99e15a83f30c61 0x12943f884031139) (w 0x16bc1f382f4862f 0x15bc3e08c9d171a 0xeb64e888b0866f 0xed62e0890d09fd)))) (q (q (q (w 0x11da1dec0cf04d9 0x32436343e78aee 0x1f241118d51065e 0x16fc3b289170ec6) (w 0x2abc2d28a048193 0x9dc2d3891088ef 0x6343ea83fb036e 0x187423b80ef0812)) (q (w 0x15b430a860f0596 0x8bc24f87ed02c2 0x19cc57b8b011372 0x18e436f8b05067a) (w 0x24ec3ae89910ece 0x265c27187631216 0x21aa077c5bf0eb6 0x284250849f0056))) (q (q (w 0xa46fa4161802e 0x215c43585530b8a 0xa601b85f70a3e 0x29942a98c0b18ad) (w 0x127c014888d07f6 0xdc00b80a10942 0x1f643f6402982c2 0x2234125898082c3)) (q (w 0xdc479851f10ae 0x12ac3f6849f02c2 0xa601485530046 0x128401180170141) (w 0x6de42b81618956 0x96a23bc1611155 0x1862014c0290e56 0xa600b80290bb6))))) (q (q (q (q (w 0x25e2286c3670d0d 0x169e17089b50efa 0xaa41578333006e 0xcce2d383328b8b) (w 0x2922d3c1a30125 0x171412d45d1827e 0x185416584d70602 0x18e452f89110ada)) (q (w 0x17743ba8779160a 0x6dc125849f0aa6 0x1852014c0290fda 0x23fc38a41b78466) (w 0x2c7c5f38d468ba7 0x15142b68339195e 0x244463c83631192 0x241c58286df17f6))) (q (q (w 0x16843d9849d0dee 0x29ac26c88b1093e 0x5c1fd80a10ba6 0x34c4308897114a) (w 0xda401e82c28ba7 0x37bc65187010dbe 0xfec00b80a11162 0x100c44b85d31186)) (q (w 0x2c1463c824c807b 0x1cc416d86f70aaa 0xfec44b87b3093a 0x230c44b803d114a) (w 0x1c4c1dc424d8ba6 0x1cc416d89590aaa 0xf4452824d0f66 0x225c3df85d31186)))) (q (q (q (w 0x1b7c5c78860807b 0x22943d9849d0dee 0x225c01e884b07f6 0x30a42018b3c849b) (w 0xf6126803d002e 0xd74388822103b5 0x28452b88610f7e 0x230c458884b002e)) (q (w 0x93601e851f169e 0x14e40fb837915f9 0x1844570815d07da 0x93444382e10056) (w 0xf434b803d0a3e 0x93617087e882bb 0x6ac2a18a090a79 0x147c12684150886))) (q (q (w 0x164c658826a8357 0x100c0d586070c12 0x172c01e840f081a 0x1e2c42541ab82ba) (w 0x235c13082a916ee 0x286c31c84fb0346 0x36345c287450e9a 0x230c27188611192)) (q (w 0x5742e5803d0a3e 0x2442a041ab8356 0xb2464885930426 0x9840a4836d1cba) (w 0x712048c01711ae 0xedc48942138336 0x304c30485430a7a 0x11ea16dc4430426)))))) (q (q (q (q (q (w 0x2344bc81c5014a 0x984048814905c2 0x52600b82db11ae 0x5742e582db96c6) (w 0x6ae01e851f0356 0xb2c01b828d17e9 0x304c046874f09f6 0x18e447b8c9d035e)) (q (w 0x1d3450d8a9d0e6e 0x2e143a287430e82 0x6ac46480351b1a 0x2184125815d0b96) (w 0xf428f88c309c6 0x35f40d0415d90ea 0x14f40e3839315aa 0x7dc3f4891d1512))) (q (q (w 0x6ae00b840f002a 0x295c00b85e510e9 0x21d20e3c03d17f2 0x71c22e828d939e) (w 0x4520e3c15d007a 0xa8c0e34115846a 0x291c01e41c7807a 0x574146435d82ba)) (q (w 0xd46c68528851b 0x394c05880e90552 0x1fe421b8ca11266 0x2c5c4cd827f0836) (w 0x21d452b8a810e2a 0x117459e88b1114a 0xd74425828d08ae 0xf400b80a10f7e)))) (q (q (q (w 0x2a92074c1c71186 0x9fc0a4428d84fe 0x21d40748b630e56 0x21d4146815d038e) (w 0x2a8201ec15d007a 0x254465b40e98cd2 0x2d8401e861882bb 0x1e0c24441c790ea)) (q (w 0xc8c40e428d9216 0x100c4588bcd09da 0x212c3df828d17da 0x5fc2718709038e) (w 0x2344461839506fe 0x30a20bfc861007a 0x5fc0e3861916aa 0x236a0bfc03d1ab2))) (q (q (w 0x5fc43a8453007a 0x71e07c840882ff 0x3a645283e101d1 0x3444ea83390631) (w 0x6fc134892f0596 0x102c47588b105be 0x3cc01e88d11b4e 0x34643a827f02fe)) (q (w 0xa3603f862906b1 0x5fc44b80d101d1 0x4bc23840d1807a 0x1ab43c08b170836) (w 0xc9400e40e98efe 0x25643c084190836 0x6f200ec6fd1336 0xf6068817f007a))))) (q (q (q (q (w 0xe2c1c381e10959 0x1d3c296852f049e 0x50c0c540d18e6a 0xe0437280008287) (w 0xc7c09b82fb043a 0xc9c20c85e11406 0x64ac89710d5a 0x4de2ed84170379)) (q (w 0x136a0bfc19f1511 0x2c5c38987730c6a 0x12944338a6d12b2 0x22320f0c63b0046) (w 0x12a44d98b150816 0x18ec0f080a30072 0x28e09b8023082e 0x43e04a812f021d))) (q (q (w 0x28c2ed840b08f9 0x30c1008aa0826f 0x15dc4bc88911156 0x7866c585fb0596) (w 0x1dfc4c789710a6d 0x105c01480a30f02 0x176c20b81bd03c2 0x28c09b80290046)) (q (w 0xb2c04f8978837b 0x78613f85ff134a 0xfbc1f887b90399 0x284266839b06a6) (w 0x8240df88eb019e 0x15b40b389791826 0x7842ff85fb0596 0x28c13f80290046)))) (q (q (q (w 0x4de09b8417037a 0x4dc3c088150efd 0x25405940a38146 0x106c2388a811726) (w 0x1ddc58b86a9122e 0xb209bc7730eda 0x11c40f28109020a 0x327409c8191094e)) (q (w 0x81452f885b10ba 0x27942d784fb19fe 0x2c1439c86a907f2 0x1dd43b68b131436) (w 0x1bcc4e885530ee6 0x28c00b80a1006a 0x132c303844e805b 0x139c49280fd06e2))) (q (q (w 0x75422d80d5005a 0x23ec0518b5f0502 0x98450d88ee805b 0x2744055877304fe) (w 0xb42ed81b10836 0x1c842a986f308ae 0x10fc08c41058146 0x68c2e28a390292)) (q (w 0x176c08285cd00e2 0xb40518017082e 0x52474d840e820b 0x1c40d185c51472) (w 0x105c2ed827f133e 0x28c082802d002e 0x15d41668196805b 0xd241b3810f071e))))))) (q (q (q (q (q (q (w 0x107432d86790dca 0x4b40a9830b026e 0x106c20c82931aa2 0x2c5c3ba8acd12d6) (w 0x11bc3bb89170ee6 0x1db43548471013a 0x17843b6874f0bc2 0x5c050802d0052)) (q (w 0xb6c4cf40718146 0x176c03886f304fe 0x1712038c02d0146 0x1c40518105802e) (w 0x4265658aa080e3 0x108c33281130445 0x11bc1d381550196 0x106421b835b1772))) (q (q (w 0x2c5c4cd898f0d52 0x2b343b987750eda 0x5c05084170bc2 0x224407280290146) (w 0x1c42318b15111a 0x1c60518105005a 0x108c42285530445 0x2540a98a17086e)) (q (w 0x11c426d849b0526 0x266c35489170836 0x1dd43b68777162e 0xa403889d10ee6) (w 0x28c00b80a1005a 0x20f419c8b82805b 0xc744cd8a17086a 0xb41fd8b170832)))) (q (q (q (w 0x13641f884db0ee6 0x1ddc48b80290936 0x18b42898da480e3 0x151459188d70666) (w 0x1c42f085dd0552 0x1c601680a3002e 0x2c7c089c591081d 0x165c08941198b1a)) (q (w 0x54e240812d8422 0x165c69c8211084d 0x554089861482ab 0x28c01680710227) (w 0x36606c846482ab 0xb4051807102aa 0x55630a80a280e3 0x162457d8353014d))) (q (q (w 0x2ac0bd83f101ee 0x11c20d84db09b2 0xa0400b8417023e 0x168401482e90422) (w 0x3de03880a3005a 0x3da08fc55317bd 0x1aa448b846f070a 0x1dcc3b68777162e)) (q (w 0xa400b80a113a2 0xb403886330b42 0x8444d680a302aa 0x3de01680a302aa) (w 0x3dc2cb82110411 0xb403882810146 0x278c2878d3c81ef 0x16841408607156e))))) (q (q (q (q (w 0x1c407b861102ab 0x4020b3c0a3005a 0x106c26d80ab02f6 0x1dcc3bb8b17122e) (w 0x14542a985c90bba 0xa04023820907d2 0x59c07b81550052 0x1c42d084590146)) (q (w 0xd409d4101805a 0xdc2ec836b0aa6 0x3dc08082e10c16 0x28c01680710502) (w 0x312c5598328805b 0x149c1e3407182ee 0x2e4c04a83a7006a 0x106c20c8bdf08e2))) (q (q (w 0x2c5c58286a9122e 0x1dd43b68777061a 0x2842ee89310ee6 0x154c07bc0a3002e) (w 0x27dc10b80590203 0x105c2ed8071050e 0x127c5ca802d0146 0x1dd4582811e80b3)) (q (w 0x164532807193a2 0x1c202cc0a3172a 0x15140324071806a 0x1962f085dd0552) (w 0x1943b98b170cfd 0xb42e5807100cb 0x47e05180590c12 0x2bec0cf8357154d)))) (q (q (q (w 0x5c28a85171a8e 0x1824016841700e2 0x16608f80a300b2 0x19e20b85db00cd) (w 0x16208fcafb1a8d 0x311c03840598546 0x3da0aac0590146 0x154c03382170276)) (q (w 0x105c01480350bb6 0x6dc14e40f793be 0x11943e581168277 0x145c3d2813b06aa) (w 0x3dc2c68b1f0a2a 0x28c02c802d002e 0x1c42c6806480b3 0x28c0aa80590b96))) (q (q (w 0x2bec0e14059805a 0x19600b81b70a2e 0x37202cc2a300b1 0x188428f845706a2) (w 0x1c60168059008a 0x1634032811f0a2d 0x10b441b4065802e 0x2e4c04a8d5110e2)) (q (w 0x106c20c84711502 0x286c58b86a9122e 0x27443b9876d0eee 0x28c00b80a100ca) (w 0x105c0388029005a 0x147c310405980b2 0x39e202cc02d00b2 0x1c4c3b984db1406)))))) (q (q (q (q (q (w 0x1960148959162e 0xa6c1498b9304dd 0x1dd43bb8b05122e 0x5c05089d10aa6) (w 0x19603280290146 0x126c1f88a410869 0x15b4032407189b2 0xf0c5d48e5280cb)) (q (w 0x2c5c1c2837506ee 0x5143b9893119ee 0x15944e885530bae 0x399403284630506) (w 0x5c0508417004a 0x28c01680590052 0x25fc1e340258bb6 0x11bc23883ad17e6))) (q (q (w 0x1aa4389877314f6 0x1bc44ac8b17132e 0xa400b80a10836 0xc1c2ed80a3050e) (w 0xa0c3b580ab016a 0x28c00b8afb0a4e 0x3846e34065882e 0x3760a18ea502f2)) (q (w 0x2e4c5dc830b078d 0x106423784710936 0x266c35489170836 0x1dcc3b68777162e) (w 0xaa45d485e1074a 0x37421d40e1850e 0x1940708ae7053e 0x149c01680290142)))) (q (q (q (w 0xb9420b801715f6 0x942ca85930016 0xdec26140258146 0x86c29f88311462) (w 0x98c653806103de 0x2ac18e825f18fa 0x3844e9841b0832 0x105c2938afb00ca)) (q (w 0x28c01480170142 0x4e44384025804a 0x1dcc58b896b0536 0x1964e88777122e) (w 0x30c055817b01f5 0x376644841b09b6 0x28c00b80650141 0x960128035005a))) (q (q (w 0xa1c014810100cd 0x2032c025111a 0x2a744c7805509de 0xad438a87130f56) (w 0x1940848aa10866 0x28c01480170142 0x21bc0128059082e 0x20e2000c059005a)) (q (w 0x23c410b402580da 0xdc20b85db0e66 0x15602c80290002 0x2c5c4cd891701b9) (w 0x274443587730eee 0xb4014828308c6 0x15405180170142 0x284016802480ab))))) (q (q (q (q (w 0x9602a80a3002e 0x126c032cac912ed 0x401b8055004a 0x198409b40018052) (w 0xe3c0f2876e804b 0x25ac15880250dde 0x1dcc58b84190616 0x1563b686a908de)) (q (w 0x13a437283d5071d 0x25ac02a8447043a 0x2c5c20c830b17a6 0x11c4086846f0ee6) (w 0x1bba02ac76d0d52 0x1dc293838f004a 0x11bc185855300aa 0x1db458b86a90832))) (q (q (w 0xa4c1fc89d10ee6 0x5c050885109b2 0x9601b80010146 0x1562b681ab00ed) (w 0x2c1402a8a5f109d 0x176c4e885530eea 0x402c802d0146 0x8c41814001804a)) (q (w 0x16dc2d7827309ae 0x87420e825f0692 0x154c20d87f90156 0x2c5c5828639199e) (w 0x1dcc3ba87791436 0xadc15a89d10aa6 0x28425384a30552 0x9600080a3002e)))) (q (q (q (w 0x154c02ac911109d 0xc142d48b4080cf 0x154c3bc86390bb6 0x17843ba8b0500ce) (w 0x68c493886e80db 0x135c036827304c2 0x2c1450d855300ce 0x2ac2f087730eea)) (q (w 0x402c802d0836 0x942f08773162e 0x2cc1cb865e8003 0x21c14488ea804b) (w 0xe3c1c086e8805b 0x19245108e3a80b3 0x1b62ca846480cf 0x4461861719d9))) (q (q (w 0x1a4c17d4077913e 0x23a444d40878372 0x2ce33d810e8147 0xd426783f900e5) (w 0x297c5bb89110ada 0x154c1af85db0f36 0x1dd458287731436 0x21a44e887790c72)) (q (w 0xcda039c0170002 0x1cc42740dd8b06 0x2c1402a40e19072 0xfec2a989d10eea) (w 0x96c34a405590ce 0x2194205887707f6 0x219c43a86170072 0xa0c43480010ec2)))))))) (q (q (q (q (q (q (q (w 0x13644eb867e81ef 0x219c1fd80f7090a 0x185c43b82830ec2 0x3de434800110ea) (w 0xf2418686d90221 0x16d42ab80950396 0x26f4238846f171a 0x20d427e841f0d36)) (q (w 0x18e41258bed0b36 0x2a7435286ad160a 0x1e1c4278a1b162e 0x1a443c0877f0f06) (w 0x15dc271886d090a 0x21dc07b886f01e6 0x443a879b0c2e 0x1a84050409590d2))) (q (q (w 0x21d41fd886b16ca 0x116c43388690002 0xa0c04a85d508c6 0x25207bcc45012b) (w 0x169c43a40fb88a2 0x5a4437850504c2 0x172c04a80bd0852 0x2d5204ac0f701f6)) (q (w 0x25402a80e10c32 0x15600088690bb6 0x23c4388b9d10ed 0x20243e8408f8ebe) (w 0x20e40f480e18952 0x21dc12d884f012a 0x20e207bc05510ea 0x21dc427809501c2)))) (q (q (q (w 0xa2c5bb40e183d2 0x219423880fb8e7a 0x1c740f486ad0c72 0x25441c8a810e26) (w 0x21d4080c86d109e 0x96c07b801700aa 0x3de04a8bf900ab 0x21d2084c40300a9)) (q (w 0x4244348001011e 0x20e402a80f710ce 0x219a02ac84f012a 0x213c04a88390a06) (w 0x80a047c05510de 0x106c2848325015a 0xce458b8a9d0832 0x27ac39e844f0d7a))) (q (q (w 0x183c53282cb047e 0x127c25384a3166e 0x124c43b81010c2e 0x21b43cd818503d2) (w 0x21d404a883901e6 0x138c42788690002 0x23c22b805510de 0x23c12d8100811f)) (q (w 0x443a805501e6 0x2c1c160408f90d2 0x25c44a88bcd17e6 0x1c4c38882b7153a) (w 0x138c26d8acd0e2a 0x614201886b04b6 0x20e43cd88df06fe 0x154437884f012a))))) (q (q (q (q (w 0x101404740f7811e 0x40424280e08203 0x38607b88750bee 0x7a4200818901ad) (w 0x21dc04780550c2e 0x35e047840301c2 0x614433811d0a15 0x23c04a883900e6)) (q (w 0x21d402a886f109e 0x21dc00b886d01ae 0x96c547405581c2 0x94406840739072) (w 0x324120408f8e4a 0x245c51483091aa2 0x64c3ae87651322 0x12545d981e70b7e))) (q (q (w 0x105c3cd84d50e9e 0x1ad4644835f10e2 0x21cc00b886d132e 0x25612d886b00aa) (w 0x2edc1e58a0f184d 0x1d6c4cb8763160a 0x28457c88b88193 0x35e2e8829e81a3)) (q (w 0x22e2070c61d188d 0xec207bc0a10b82 0x28bc02541018776 0x7bc041800b0726) (w 0x1744153404b83ea 0x2162084c0990107 0x28445c810f84ee 0x25f47528c7e823b)))) (q (q (q (w 0x4f463f411f84fa 0x57c0b18436826f 0x7dc55480988273 0x3a8204cc40f037e) (w 0x9cc2e38763160a 0x21644af816d04d6 0x2c7c45b856d037e 0x2dfc2cb800b05c2)) (q (w 0x4ee05088b9190a 0x5b44da82bf0c39 0x165c005813b04e2 0x2dfc170802b190a) (w 0x11fc5bb402b8142 0x21644218b75130a 0x1664108800b133a 0x22e43d7856d0b2e))) (q (q (w 0x18e43b18b050142 0x1cf442c413b8ece 0x33c50e8a5a8287 0x9f4454826d0186) (w 0xb2c0a188430116 0x265c31c813b0c2a 0xac43f875b0ece 0x35041a9851c819f)) (q (w 0x4ec30a80cf028b 0x474015887f01ee 0x68c50f8d48819f 0x18540e982cb04ca) (w 0x1d9c09d89750c72 0x22e412580f70ec6 0x6bc015887f0142 0x216413b80cf10b2)))))) (q (q (q (q (q (w 0xef2015c0a11172 0x1bfc0e940cf828a 0x21646a4824b0552 0x210c13e80cf035e) (w 0x1d9c4ba86390286 0xfa452d80f70ec6 0xac16582110c1a 0x4ee05088b9023a)) (q (w 0x50e13580c314e1 0xac06c88a9093e 0x4ec05088b9023a 0x127c54580f68277) (w 0x210c0c2811d0056 0x22ea015c13b04fa 0x5c407140f781a2 0x4ee015886c81c7))) (q (q (w 0x22e41058bdd14e1 0x30c13482730142 0x5164368a99037e 0x82c5ee80c3174d) (w 0x9cc43681bf04da 0x82a0aac0a11172 0x170c3ad89511366 0x28445c88bd02aa)) (q (w 0x51609d81450596 0x1c0c0ba827110d9 0x67c0f98145116a 0x13320aac015022e) (w 0x17ac66d41638806 0x184407b816791ce 0x5541f2853b02c6 0x45e00a8117033a)))) (q (q (q (w 0x5561f685a309a5 0x181c06884011175 0x45e08b814502aa 0x339a0aac13f1789) (w 0x80c42c416383ee 0x13b457f815104a2 0x15b4560893b18ca 0x242c27187af0c2a)) (q (w 0x16fc3ad89970ec6 0x22a408b80a11172 0x21fc0a288b50806 0xc5c3e6411782c6) (w 0x5462e0875b12a2 0x51445e8aad1169 0x52c3ad8951022e 0x45e07b811717ba))) (q (q (w 0x341425d81a31575 0x10bc6a4831d0552 0x22e422f80bd10b2 0x261442c41638142) (w 0x3bc44781631086 0xb2c0a288b509c6 0x22e41058403022e 0x18e407b87d50142)) (q (w 0x4742e140ef8ece 0x28445c80ef022f 0x24846ab81a081df 0x15bc6bb891f035e) (w 0x1d8c485875d0e6e 0x4ee09d88b4828b 0x79c51481a3028a 0x22dc20b80750a8e))))) (q (q (q (q (w 0x28445c820b01de 0x1d60a5875d1322 0xb2c43680c31531 0x12fc2ff8437116a) (w 0x45a0a2c951132e 0x22f45ee81450eb6 0x82c07788b700ea 0x2b1203ac0a11172)) (q (w 0xcba077c40f03ee 0x11fc27041179aa2 0x5160c2898516ee 0x147203ac0750811) (w 0x130445a8597069e 0x21640d684b70eaa 0x7fc63f84431a42 0xaac106890910fe))) (q (q (w 0x264406888bb117a 0x22e42e1875d12b2 0x58e03a889d0142 0x8841fa84e30275) (w 0x223c0b182b9043a 0x1ebc040832b064a 0x1d6c3ae80d1117a 0x227405088b90b86)) (q (w 0x316c44e40d180ea 0x5a63ae895902c7 0x25640b487f901a1 0x28445c85c30eba) (w 0xfd2068c075113a 0x43c0684169864a 0x5a2068c0a11172 0xbfa0b4c3a30442)))) (q (q (q (w 0x25020b6c17d0272 0x8741a48027044e 0x9e17e864918ba 0x10dc4a0849f1639) (w 0x9ac13480c3035e 0x24ec0b680270596 0x28445c87f90f5e 0xb02013c02b116a)) (q (w 0xf140be8183044e 0x250417f82fd0c92 0x23a40d782cb0422 0x22d401388a90116) (w 0x1fe43d7802b04fa 0x22f443680a11172 0x242c3ae895901a2 0x18e43ad89970ec6))) (q (q (w 0x22e444e85bf0ece 0x108408e80750142 0x1d444e85bf0eba 0x240a013c0a11172) (w 0x38ec0d189fb0156 0x21b445e802b116a 0x227401385bf0eba 0x9e05088b900ea)) (q (w 0x2bac4da80a504d5 0x4ea015c27d05c2 0x28445c88bd1c76 0x68c548826281a3) (w 0x9c421827901a2 0x1d444e80a11172 0x11fc0b182b881a3 0x13842d583050606))))))) (q (q (q (q (q (q (w 0x1ebc068855507e6 0x1d744ac818504f2 0x1d9c31c8765122e 0x22e40138843148a) (w 0x3462ed80750142 0x3441548b7710b1 0x210c52287670c72 0x34605088b9004e)) (q (w 0x210c13c8adf1175 0x34405088b9004e 0x354264834c804f 0x542068c8e90422) (w 0x28445c8027082e 0x4ee28083e6823b 0x22d40a8c1bf081d 0x210c436808b0276))) (q (q (w 0x25443e687ed1606 0x28445c85c30eb6 0x20209dc0270bee 0xab417b821d065a) (w 0x61452483030556 0x227416887af0276 0x1d9c31c8a950eba 0x1d6c4a887cd1606)) (q (w 0x22e4013811d0b86 0x28445c810f0142 0x1d744ac8770821f 0x97c25d80ab0296) (w 0x9f4087887f057e 0x138207bc86d01ee 0x245c31c83030b52 0x9e42e187650ece)))) (q (q (q (w 0x4760c280a11172 0x4ee1ed83d70bb9 0x3dc421811d0bf9 0x1d4752411d804e) (w 0x25f425b80f7005e 0x474165810f10fe 0x4ec26d402f92a2 0x25c448b863904ce)) (q (w 0x170c3ae87650ece 0x474169802f1176 0x9e401387af12a2 0x210c0c280a11172) (w 0x210c13c893f01ee 0x9e05088b901ee 0xbe1368a151905 0x233a03ac5750d55))) (q (q (w 0xdc44240a18046 0x43e0f4803c81ef 0x1c208ec51f0825 0x266c48b8419063a) (w 0x32dc3c08785162e 0x222c281883e80e3 0x281c446413b90aa 0x2c942fd414b9136)) (q (w 0x1c444cd89511666 0x1c424d41638e2a 0x5b601c8afa80e3 0x2dc4011800102b1) (w 0xe4011803d0002 0x47444f415983d2 0x2c1463c8b851116 0xd42a48a030eea))))) (q (q (q (q (w 0x47600088a110aa 0x40c222816d12bd 0x1aa45c28471113e 0x280c3ba876d160a) (w 0x445080270a92 0xb8408e80290072 0xf4000885502b2 0xaa45f5411d83d2)) (q (w 0x40c44589b508b2 0x245c31c847114d6 0x1db43bb87790d52 0x444d8039004e) (w 0x40e0f4803d0052 0x37520acc5c50bc1 0xb8457d8b630206 0x7a401e8159023a))) (q (q (w 0x17145f541038072 0x18e408184310146 0xe417081590ef2 0x28e0f4803d0002) (w 0xe4081c47d0079 0x1eb20acc1e90146 0x28c0f4803d0002 0xa5c1d4877282db)) (q (w 0x154c154825d0bbe 0x2154140824b00d2 0x564000889b026a 0x7a401e8039023a) (w 0xb7a01cc0a30046 0xe60b6803902b2 0x18645b0896d14a5 0x1a62ed803904fe)))) (q (q (q (w 0x1e0c58285870455 0x8c01384a5180a 0x245c32e85db0206 0x18645b08c050f0a) (w 0x8c01384a50bb6 0xe42ed8e908147 0x324c5688d8a823b 0x1c54388899b12a2)) (q (w 0x61408e8bc309b6 0x90c30c8b61174a 0x176c01380230072 0x2c1431e406980d2) (w 0x301421587830d62 0x223208ec023006a 0x43a09ac85718f2 0xb84144406980d2))) (q (q (w 0x20c593410f80d2 0xb846098083833e 0x2f245e2415980d2 0xc4459381df027e) (w 0xb84087815904e2 0x43e01c840900d2 0x25e20acc4090071 0x9340fb8ac11aaa)) (q (w 0x1a4170810f02b2 0xf201cc039080a 0xe402a406993a2 0x136c1fd8bf68073) (w 0x1014013410f89b2 0x409d889e82b3 0xfc2d6413b807a 0x21145df8275030a)))))) (q (q (q (q (q (w 0x216c023816b04fe 0x1a6458780551122 0xfc39f8844807f 0x22441fd805502d6) (w 0x8f45f0403f808e 0x28446b803d0426 0xb4415482af1826 0x16f439e87570596)) (q (w 0x5b61258039006e 0x46e13f86170235 0x4ea0bac5770739 0x28409dc11b0806) (w 0x16f40b6883d02ea 0x5ac01f8039006e 0x5ac09d4175808e 0x23cc4b7413b808e))) (q (q (w 0x137c24f89b701e6 0x15dc5818785122e 0xfec0c2813b0046 0xdc0ba8853106e) (w 0x11c0b5803f0072 0xa8c282413b84fe 0x16c4641417581a6 0x61c21441778ed6)) (q (w 0x5e42188a5282f3 0x9fc02a418780aa 0x62409380548313 0x3d42a288d28357) (w 0x14544138bdf0b1e 0x175c01d89ed1456 0x23ac00380b90546 0xffc4738e6081eb)))) (q (q (q (w 0x2f6407e807b0176 0x30c02380f50b92 0x10d421b83350672 0x1c53980b90822) (w 0x10c40d582a30312 0x2c143c0899b030e 0xe401b87cd0f06 0x1a40b080170046)) (q (w 0x5843e6877f12e2 0x5c0118039006e 0xdc1b2803c80d3 0x2e6011807b8072) (w 0x11c2e48e5b1339 0x1c539858b005a 0x6ac15180690172 0x10c401c80170312))) (q (q (w 0xb1446b402d82c2 0x239c18d8a971796 0xe43b580bb016a 0x17246f040698506) (w 0x35fc17883391cb6 0x24bc4bc8b330382 0x20743c080c31336 0x11c0348035196e)) (q (w 0xe4016802715f6 0x61c21882a30506 0x2d602a86170046 0x30c58b890907a1) (w 0x1f343de8de30f02 0xdc1b580230d2a 0xb401381610072 0x61c21882a30506))))) (q (q (q (q (w 0x156a05cc0b511b2 0x214c3d18a5f09ca 0x3d63ce800d1126 0x13943a1808f0e81) (w 0x222c4508b2918f2 0xd407a87a710aa 0x3d60b08039006e 0x3d405c836b0ad5)) (q (w 0xe401b817b0306 0xa8c0c3802d004e 0xdac05040b9816a 0x25445e98a4d01ea) (w 0x136c38987110d5a 0xe401b85bd0172 0xa8c016802702c2 0x214a05ac0b5030e))) (q (q (w 0x11c4245832b01f6 0x2c5c35686390832 0x43c38a87130e3a 0xb40138161089a) (w 0x61c05a8039006e 0x58c2e780708173 0x147c0b08431003a 0x185c3958054803b)) (q (w 0x2d42de801d0142 0x11401680270a3e 0x215200ec0b9016a 0x1cac30b802313d2) (w 0x147c00e883f00aa 0x9c01c80370172 0x760c380b5005a 0x29ac44582a317d5)))) (q (q (q (w 0x1ddc3bc89170c72 0xf400082af12ee 0x61c0168027003a 0x1da200ec039006e) (w 0x400e889b0312 0xb61518bf9007a 0x1c602a840b0205 0x5ac038840302a5)) (q (w 0x1c6016804700aa 0xa40bc80650a35 0x401680711136 0x7401c8037007a) (w 0x2bec39d8004805b 0x14f4221806911ae 0x199c2b680350a8a 0x22340bc824b026a))) (q (q (w 0xe72032c8570546 0xce40348a5b0ada 0x223401b80c11572 0xe40bc889b10ae) (w 0x1943a286dd0546 0x19600e802d00aa 0x49c39e87ed0d85 0x15413f80651082)) (q (w 0xe401b85f705a2 0x14b2032c01d10ae 0x152034c52f0b66 0x2f6c446407185be) (w 0x22b444d80710546 0xe41b58035003a 0x16f403280a10c2e 0x5bc02a401d805a))))))))) (q (q (q (q (q (q (q (q (w 0x1940508617003a 0x160200ec02d0b7a 0x72032cbdf0a8e 0x129422640718806) (w 0xf4c01180b58f62 0x74205802717f2 0x1294528810e8173 0x9c05c86170046)) (q (w 0x1c401c80370816 0x30600e802d17f2 0x12943018add00c9 0xdc30b802305a2) (w 0x19600380270072 0x745fc85f70169 0x2840a98054816b 0x1c0138065016a))) (q (q (w 0xb42de8bf90182 0x152032c071003a 0x7403280718b42 0x245c59a892280cb) (w 0xe401b85fb0f0a 0xbb205ac027094a 0x145c1ab840b02fe 0x2f5c01c8a2b06aa)) (q (w 0x150a060c56d006a 0x2ac1c282610886 0x2c5c356841b08de 0x113408787150e26) (w 0x102c0138023094a 0x2f5c20180b90b96 0x194060856d006a 0x100c05c8617003a)))) (q (q (q (w 0xb400e8065006a 0x19605d86ea805b 0x7600e80710059 0xb601c89c900a9) (w 0x31cc4a686e71825 0x5d40328afb11ce 0x1541ca87ed00f6 0xa0c00e8039005a)) (q (w 0x1c7c399402d8046 0x52c3c0899b052a 0x8c25280390f26 0x60c2684065804e) (w 0x227c3fa89b080e3 0x21a40d1809080f7 0x1dc01e80010126 0x7401c8ced0c2e))) (q (q (w 0x10ba03bc02d0506 0xdd461c82611722 0xa0c3c882c30072 0x11c048c0bd08c2) (w 0x1dc1618bc10c2e 0x2b02016c283005a 0x2f940b640478332 0x20f44298867021e)) (q (w 0x1de014801d1326 0x216c4488a751089 0x10942a681d88127 0x9fc29181770bae) (w 0x100c016801d00aa 0x168c30b81488173 0x23e42b3897901be 0x6ec13088d7017e))))) (q (q (q (q (w 0x5dc0ec819b033e 0x100c02a827f133e 0x7401c80b908ba 0x18e45f540b9805a) (w 0x415789770ef2 0x2ee01c8037007a 0xbc06d82eb013d 0x9fc05d80390236)) (q (w 0x2ee01680b9003a 0xb405d80f30111 0xb602a801d0172 0x297c044ca3b02d9) (w 0x20fc42a80350a8e 0x2e6016801d1142 0x5cc20180df02ed 0x141c0d7892f1826))) (q (q (w 0x12943c98781153a 0x7437980390046 0x2ee016803504fe 0x63418583a707b1) (w 0x1024014847108de 0x2fc164840303fe 0x13e40d1826111ae 0x286c3548ccf09f6)) (q (w 0x4142f187730eda 0x2ec30b803d1b1a 0x9fc05c845d133e 0x1bcc01c803700aa) (w 0xe52014c01d005a 0xf3c25740b9803a 0x11c4237810b061a 0x29dc50d86ad13ca)))) (q (q (q (w 0xacc3c0877f04a2 0x8c10f84a50f26 0x5cc08d8aa505e2 0x285460981d90596) (w 0x9fc017809f031a 0x401e803500aa 0x2e40138029082e 0xb43798039006e)) (q (w 0x2242784029803a 0x216c01688bf006a 0x740148845003a 0xa600e802910de) (w 0x185c017c0b50045 0x119c08d802e8113 0xa400e8089133e 0xbe0168035000e))) (q (q (w 0x226014801d0cf9 0x22430b80bb005d 0x284c0168007004e 0xe404486170046) (w 0x1540168007003a 0xa42188076800f 0x2102017c007007a 0x1de44688570a06)) (q (w 0x245c5ef85490cb9 0x4ec35f86c1160a 0xb401a802f00ee 0x1c01e8029003a) (w 0xbe00b802700aa 0xbc01f84770125 0x272a017c029003a 0x7401c803f1b76)))))) (q (q (q (q (q (w 0xbc0118029005a 0x1cac3d088f2807f 0xc4c02a827f0146 0xf4000802d0052) (w 0xbc30c801d0072 0xc4c201803f000e 0x4016801d0072 0x9a003c007007a)) (q (w 0x34c0034029802e 0xfe00e8522805f 0x401e861700c9 0xfc4ef878900f6) (w 0x7401780f3000e 0x8c2528c1a805f 0xc4c59488550c2e 0xb401a8039006e))) (q (q (w 0x3cc013800719da 0x2ebc1c14035803a 0x304c4cd80c30596 0x30140d78781125e) (w 0x129402a89c9023a 0x401e86170046 0xe40798027006a 0x1c00e8ced005a)) (q (w 0x428280908003 0x6003801d005e 0x44a003c3d908e9 0x4007401d81b2) (w 0x8e52b84da801f 0x36da016c00101c1 0x12c29d402f8002 0x55415340358a7a)))) (q (q (q (w 0x32240134037853e 0x355401b4039802e 0x7ec02e80a4807b 0x338c1b9403f92be) (w 0xb84135805d04fa 0x4c07181208097 0x12c0fd829f027e 0x2a644af84090152)) (q (w 0x12e00082e1002e 0x25c44858507186d 0x1bcc2e0875d0ec6 0x230439784b080ab) (w 0x32142b68055118e 0xdc15382a902e2 0x714379819f164e 0x9c40d780170096))) (q (q (w 0x4170826b04e6 0x257c01f80d6806f 0x12e000861c807f 0x1d744648d7b0dd9) (w 0x231a02ac5c10c62 0x19600088cd0ede 0x126202acd8d00a9 0x674052805f027a)) (q (w 0xb8401b803f007a 0x15b402a4077802e 0x77413e8449190a 0xa841548273007a) (w 0xfc041808d00ee 0x15600b82e1006e 0x15b464284651b51 0x774041805500ca))))) (q (q (q (q (w 0xdc00b803f007a 0xb8403b82a10552 0x8e41198c84806f 0x5c03e82e10212) (w 0x4240f8840f006e 0xdc03e82e1002e 0x2a409f8012807b 0xc4411a829f054e)) (q (w 0xdc03c803d04e2 0x2caa009c2e1002e 0x1ad201bc4650c16 0x21ca01ec8b111da) (w 0x1a14238403f8002 0x10dc04d897f0b76 0xf66f7803c80ab 0x10dc5dc86290845))) (q (q (w 0x266c4a884bd0836 0x1db40c2817d162e 0x1962f08acd0ee6 0x129403bc40b004d) (w 0x20e000852080f7 0x2302044c0010a49 0x4424408d8002 0x24e00088a28123)) (q (w 0x225204fc001115d 0x446640a38002 0x2a600088c6814b 0x1eea05ac0010c35) (w 0x442f40b98002 0x30600082848177 0x2aea069c00106dd 0x43c740d78002)))) (q (q (q (w 0x3860008d9281bf 0xdf2071c0010e4d 0x469440f38002 0x3ee000853481eb) (w 0x12207ec0011741 0x423540498002 0x600081308207 0x2a2082c9470171)) (q (w 0x1f542044109995a 0x44e2df80a4821f 0xc8a08dc021088d 0xc24120411d83ae) (w 0x46606c81188243 0x29200bc0170055 0xf4052402b9ad6 0x13e0278052807b))) (q (q (w 0x9a029c8eb004d 0x123c0134127891a 0x4c623683a0804f 0x2f12094c46d0251) (w 0x11b4008413588da 0xd606680348023 0x48a09dc06117e1 0x14402741238212)) (q (w 0x22c11d88e8809f 0x4f646a803e80a3 0xfec26f83f700e1 0xd8c1d781ea827f) (w 0xfec1038b7506d2 0x6141d780408293 0xd2c32084e100e2 0x52419d813f094e))))))) (q (q (q (q (q (q (w 0xfec5ba85b5048a 0x3bc4fa8b0c8083 0x6d41a34071881e 0xd0c36986d70722) (w 0xd1c234822281df 0x3bc36b86d1015e 0x24f4192829b0686 0x245c3b1890b12ca)) (q (w 0x1362057c5c10eca 0x1b2408b88350b4a 0x1abc11641178906 0x5f426b835908de) (w 0xa44239413f8756 0x1cdc35685b90a66 0x32c4bf84708293 0xf241a286d70cd6))) (q (q (w 0x102402e84968197 0xe4c3878a8d1b92 0x14f409283e51a3a 0x1346d4405d8b1a) (w 0x17410880ff0262 0xdac02581190636 0x163429e81250052 0xd44be804a809b)) (q (w 0x16340268c8d05c2 0x1766c680358a8a 0x30545118d310015 0x29c13640d981b2) (w 0x322442040a783b2 0x32ec0be80ca81ff 0x1ad453589bf14d2 0x25a425080e7086e)))) (q (q (q (w 0x1ab44ac80e30836 0x245c3ad89970eba 0xa459485bf0eca 0x1024071c0d90a02) (w 0x2d2c0d0414b806a 0x288c2fa836104aa 0x6fc1348da90ab2 0xd42a280e30296)) (q (w 0x2a202ec0d900ba 0xd402e80d98a8e 0x9f453e80ce80bb 0x26144d188470086) (w 0x18fc52d885d04ee 0x2f4c35a82f30672 0x1d6c3568975132e 0x16fc250875d0ec6))) (q (q (w 0xa42ab855512d2 0x1edc06c812d0596 0xb8444182110b2e 0xd602e80350a8e) (w 0x372200dc4a70035 0x7b41c98063029a 0x2b14207853b0c5a 0x119430a8c850422)) (q (w 0x62c008804680bb 0x67c2a0813100be 0x84c0e2811f002a 0x32644ce80db04d6) (w 0x1742c98ac10c12 0x17620187210052 0x151c423898510b9 0x185416580d9019f))))) (q (q (q (q (w 0x38e2a38e7881b7 0x36a084c5470211 0x36e232854500ba 0xd345948aab0019) (w 0x36c08fc0d50806 0x36423286150422 0x36206dc54500ba 0x29b4006411f823e)) (q (w 0x2bc4a7400d9652 0xd7c0848547117e 0x26444ac89db001a 0x36437985bf0eba) (w 0xf1408f84031652 0x17406d856d0b3e 0x119421885450052 0x36340258720801b))) (q (q (w 0x3601a800d01b7 0x1e403e85950451 0x1f60dd840e80f3 0x185403e844904e1) (w 0x16d203ec05105ce 0x2c1431c830508fe 0x220c3b187670496 0x33c2e087b710ba)) (q (w 0x47e06c80e30a8e 0x47a08dc0ad0235 0x8e46858ce704e6 0x1e403e856d047a) (w 0x34173805101b6 0x2f4c0888006801b 0x220c04d833f0442 0x155c2aa8725117e)))) (q (q (q (w 0x322435684a10a8e 0xb841e289970d6a 0x30c00c826b0422 0x1d743ad89971912) (w 0x16fc003c6f30052 0x171a00cc0d904fa 0x72203ec0d90212 0x211c0af8a67067e)) (q (w 0x155406780e3117e 0x1ad407685470aae 0x263448b82731912 0x1d94003890b132e) (w 0x6403e87630eb6 0xa406c89690942 0x1e01a86f3001a 0x30c4fd821304d9))) (q (q (w 0x265c20d84370156 0x9f43ae875b12b2 0x11c412783d88033 0x240203ec6ad0e4a) (w 0x190a067c33f064a 0x5f416040db857e 0x54404540e38306 0x47e6638a808213)) (q (w 0x98a096c07b0001 0x339c4be8ea50886 0x335c2fd414b857e 0x84430a414d894a) (w 0x103c1a683110b3e 0x27fc05240d581aa 0x138c2bc894882a7 0x57e05a85f282ab)))))) (q (q (q (q (q (w 0x73c38083fb1661 0xcf42718a790872 0x100c32b809f011a 0x1e6425d8219035a) (w 0x9cc13a80890122 0x58605d80a3027a 0x8640028a6f0765 0x1e6405e84bb08be)) (q (w 0x58405d82750122 0x9d405d4161827a 0x348413641638122 0x1e6425d821902d7) (w 0x9cc0b080c302c6 0x12ec7004161827a 0x58e0b0813d000a 0x5b6379800714b9))) (q (q (w 0x8440b688e71589 0x30c16587bd001e 0x564105826d04d2 0x110c0b081a300be) (w 0x195c3cc80611a42 0x2f4139876b0112 0x131202fc13d02c6 0x2f402f80618662)) (q (w 0x58470081630922 0x306060825e80bf 0x3484044854b0359 0x100c05e80db0276) (w 0x4942c6859c82c3 0x25443468600824b 0xaa42598a490d72 0x8d459c416381ee)))) (q (q (q (w 0x144460c82e1164e 0x206423f84f482db 0xb2c6d486150ada 0xc545c2808682df) (w 0x1afc34c8b05041e 0x6340b7873d0d7a 0x6b40d18d21074a 0x61409d82630ad2)) (q (w 0xff412585f50806 0x5c613d84de810f 0xe645bb820f0d7d 0xe620b9c2cf08fe) (w 0x2c3c10780eb018e 0x5cc39e86bd0d7e 0xff404380ab02e2 0x5b407b81810176))) (q (q (w 0x17d4201809f0002 0x2e402f815f0052 0x61406c80a9007e 0x31c0b240878122) (w 0x5cc10783990216 0x2ddc0b886bf0d72 0xa40c080bb07fa 0x100c050809f0002)) (q (w 0xaa415f80f702c6 0x17c0488185010e 0x21e06c80a90172 0x234063c08909e5) (w 0x27c03080a30df6 0x2f425d8403000a 0x364054803f010e 0x2fc08140878ab2))))) (q (q (q (q (w 0x43c2fa882d1972 0xfc04384bb080e 0x42e05a840081d7 0xf8c0794163810e) (w 0x10bc2a180d30262 0x13fc52f831d0ada 0x1af435f8a1b160a 0xfc407b816f0e7a)) (q (w 0x110c0b8824b0a22 0x68c00080bb1a42 0x158405f82630806 0x17d441685450ac6) (w 0x12ec04881850172 0x1720b2c4070052 0x43c0b2405d80f2 0xfc043805f02c6))) (q (q (w 0x1c3c098407981d6 0x66c70140eb8a86 0x1e6413e8409086e 0x266c31c8a490122) (w 0x44d987810f0e 0x2841688403013e 0x46402e410f81ee 0x13422a808c8263)) (q (w 0x43c0148131013e 0x2f4030410f8146 0xb446d889b280c3 0xafc07b82a90142) (w 0x1840488403013e 0x4c600284010bda 0xfc421a833901e5 0x76c35e84df1336)))) (q (q (q (w 0x61405c80bb16ee 0x10240c6808d0122 0x4c40148001009a 0x100c198809f00c2) (w 0x17b42f580f7021e 0x1e415482bf000a 0x17c01f80870802 0x21e3798a5c80f3)) (q (w 0x32946d5410f8a96 0x343c43e41319916 0x35a098c131115a 0x19bc2728a5d0346) (w 0x1d9448b820b0942 0x35e2a280290b8e 0x35c06d81611c69 0x17d42a2807900be))) (q (q (w 0x128433740d782be 0x1d744c887b5193e 0x36e2e38765122e 0x2f4c28084eb0241) (w 0x128435a87e11aa2 0x219406d820b0192 0x265c3568989082e 0x333c3b289170eb6)) (q (w 0x15142e3875d1322 0x34840d1810e8193 0x102467586430112 0x1e402f80c9017a) (w 0x57c2fa85450052 0x23d2064c40301ae 0x128433786c5170a 0x1514014820b018e)))))))) (q (q (q (q (q (w 0x1d6c4cb8763160a 0x17c2e38765122e 0x32425d840300f2 0x42c063c15f0bea) (w 0x1b1461288908193 0x22401d84a11c76 0x82c0b3819b0346 0x171c3ad89970812)) (q (w 0x100403c805f198a 0xa406385f50a8a 0x1294459403b8192 0x156401d40c78942) (w 0x31e06384d88077 0xea064c55902bd 0x1e40648d79012a 0x7f41198632812b))) (q (q (w 0x29c12c81a1042a 0x562048015037e 0x13e418e84251869 0x1d744c880450106) (w 0x5b400a86f30b8e 0xec03c805f012a 0x100c06485f50a8a 0x11606080158ab2)) (q (w 0x34c304806f1531 0x171c3ad89970052 0xefc217820b010e 0x4ec48c85691a42) (w 0x1e402f85f30bea 0x5413181a3000e 0x562ac80c9008a 0x1842fa813b0ad1)))) (q (q (q (w 0xec00a8559017a 0x116387852a802b 0x5441680bf0181 0xa42c680ea80df) (w 0x216c0a288448107 0x20c71d80879102 0x264448b8639199e 0x30643ae87650ece)) (q (w 0x68c22189190b8e 0x3240378263080e 0x20b42a28561017e 0x5403c805f0bea) (w 0x21456086b6802b 0x562ac801480df 0x10bc2a2831d0769 0x117c03c805f0bea))) (q (q (w 0x5405e82630346 0x1ca00ac5590076 0x3a01dc0790806 0x42c4a884030262) (w 0x1e402f85c30eb6 0x1ce0ac8015057e 0x20e6a48c51106d 0x40c12b8b5d0415)) (q (w 0xa400380db063a 0x2562e3875b132e 0x328c41e8b7710a5 0x1584092820b010e) (w 0x22404182cb012a 0x263448b863901da 0x1d6c3b28767132e 0xaa403c805f0b8e))))) (w 0xa40028491057e 0x21e00a803b00e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362280031),(1,1842008533760098308),(2,16980213949),(3,140203437514861),(4,881445952768691939758376714258),(5,13825851550),(6,140202162446445),(7,2080894),(8,837759151358828635),(9,1148556459149582519),(10,16980287676),(11,1148521271623344281),(12,933476309608096609883292098645),(13,235236113404652859406648836105),(14,140203236450487),(15,2804202359321729925138),(17,1585405617501077598),(18,19948530528352378747502596),(19,139103053258842),(20,2089050),(21,138554169589796),(22,1148556459217051838),(23,140204645925054),(24,4686035996358801530884),(25,15053002574194771812418),(26,140203236188269),(27,77682892808186038754705595),(28,188033601822742),(29,139102516592792),(30,9298122893429356421211),(31,1491064),(32,911230266487725534636562522116),(33,145140366901257),(34,8671010159969147633827),(35,77682892826207030642688150),(36,36270652577777240387076114),(37,2105596),(38,9408902456312050696375),(39,13578406980197625995303),(40,118209782341785),(41,1327194),(42,12618014350863969738771),(43,15906611389),(44,262466865186226009009591304196),(45,210015244574799),(46,77078356115912627033137335),(47,16980287545),(48,990909029768831129),(49,13691617436),(50,4686035996358533095484),(51,11806461199358034903085),(52,60149798141751235799932432834730622980),(53,2576101250941131395784070798860322),(54,1148549312391405783),(55,9408979017502830321837),(56,9408902456310976970939),(57,17047724245),(58,202317388144687),(59,1761370),(60,16980287608),(61,14429446239),(62,8458007469383560911994944282263556),(63,210015244476447),(64,27985092676),(65,1441235451762950204),(66,9408979017502830321823),(67,1139528367764734104),(68,1908936),(69,118209782268057),(70,15436021862),(71,69294386187834501602953923266483552260),(72,10201530392),(73,14228062292),(76,8671010164367529828535),(79,14362280022),(80,17046683768),(81,13422755912),(82,16912449656),(84,15704457322),(87,20106662749767110891082485801261924356),(89,1769946541407297557),(90,2105598),(91,106663500816533),(92,983045),(93,983080),(99,1585406721173184592),(101,31608786473560550321319952952419865616743506575383),(102,1071986469458370723),(103,463922444504834115),(104,1148536115969843353),(106,631420150682493587239934025881),(108,15704457325),(110,275403362832059955023611245855209997268512488519122948),(111,1053944571949957176),(112,139654890045560),(113,2878034374362090708996),(115,12988048108997702787093),(116,1724930340437008413),(119,59485042112513424901717863539599884292),(121,8486439133143094558872),(122,140204645793982),(123,12483231802),(124,14094370921041806483550),(125,1153052359242268792),(126,15704457315),(127,12618536800306581405718),(128,130857656000717),(130,6912671749),(132,127008022913177),(136,17613853160288775911932482322849480708),(137,25234997372),(138,12215214247),(139,7221409362239143525608443500576798),(140,1148547113099649207),(141,25692219515670119061856277),(142,26297014565956549695709207),(143,51682750963732),(144,30830707804499984368853061),(145,1441280533820424252),(147,139103053652058),(148,837759151493046363),(150,8523808863),(154,734173611150237787),(155,1139513521069072539),(156,188022327336991),(158,1491001),(159,856686547077375193773863452705),(160,9298230999066229366940),(161,57430765657739269484765240),(163,199020128329802),(164,126034501673480205600514099),(165,1139527266709495960),(166,69826371084314),(167,66497856766231382523576468),(168,127008022913191),(169,138546787295252),(170,196819494232137),(172,1744986),(174,1860056472475099223),(175,139654957072572),(180,1032566828707277965287399841796),(181,828762948294189206),(192,423388396711551001),(197,10805805208),(199,195720317820963),(203,128452426897001783578976291),(212,1315075283132653602),(214,11544076450),(225,100067236438178),(227,14094370935337068257374),(232,106389493939676685070073860),(243,8121049167),(261,14295179350),(263,1914088669464338473),(270,1747438439814627332),(272,27716444195),(274,8523849831),(279,1612345298024710191),(283,264946674236686412472698241028),(291,1333096279047479334),(297,1787960941326123026),(301,14362787935),(326,14463967798671241338958),(327,7181344845),(329,23623065679),(332,1769956439092584452),(333,23623065631),(363,1720444883556589615),(364,210015244214303),(366,8781708642108717629594),(375,15906717853),(378,1459212463790161989),(391,3652793136153727483908),(407,11953868503918762827842),(419,224855362748446),(420,213860246470686),(421,217708537167902),(428,215509513912350),(429,188023401275471),(435,1751936541212688388),(437,1153061708111863994),(448,1787965338231652356),(454,562984042308763689),(456,1769950939722170372),(460,2988579729715075710980),(463,14094924830806597451855),(476,106389567794220720227450884),(486,32705069070835729072779648942522450199650622390276),(490,8376907545761727842981900785770500),(492,225328059175747842285173432324),(493,940872817863775675576148656132),(494,117661972586587),(495,1071985918360404155),(501,127558852665510),(506,124835942883488859645296644),(510,58827831894057),(512,140754468823253),(516,1745058),(519,1761442),(526,2878034376010418585604),(544,65304815857148778797689194101604581380),(549,202317388111919),(562,140202699579566),(564,213312570884100),(572,38085258972482823352860702),(575,364826208527409156),(577,215511728971806),(579,1783477685348655150),(601,128651384258671),(605,117110606323865),(606,227057674674255),(611,9372022453122037629098),(622,53170762899716148597516642848210124804),(646,1319590976985120772),(652,139651869827254),(664,202317522362413),(679,195720251088973),(680,130304745685140),(706,1720444883825049647),(768,1720444884026638395),(770,186922681212953),(795,1603340847549096009),(796,3547457),(800,3252489),(806,15495535255487798001684),(812,210030344265807),(817,51682751315993),(826,202317522370633),(832,28253634610),(837,69827377717307),(841,3252519),(845,196821105041446),(850,127244128451356887637205061),(852,3383643),(854,3416411),(855,3219787),(857,14094870821151811035227),(858,188022595969094),(870,9408897950511454011578),(879,3481929),(900,1144052859253260399),(902,1144052852139614315),(912,1153061708111732919),(914,27985199154),(920,59380540809289),(923,3416427),(938,1603340847884378153),(949,12349358228),(957,24696717357),(970,13356577745123197026346),(972,117110270623897),(975,1153061708313059515),(980,572023679237087288),(986,195720318378052),(995,1035944471051493460),(998,210015244501051),(1012,1071985916682657955),(1020,22817710157),(1022,30830375736082308503060484),(1024,199018987479114),(1036,4058770117964964692000),(1044,1153061708111732943),(1084,1135035764393869423),(1135,68726389317673),(1139,139104127639708),(1140,118210252169369),(1147,196819762864166),(1157,3481959),(1160,202317387923497),(1163,3514721),(1164,15906152610),(1171,195720318345252),(1176,563009333358190666),(1177,1540287703517159503),(1179,69825901346866),(1180,1058449279075770522),(1182,8120868932),(1191,544996034964373574),(1192,3383679),(1193,69827109412951),(1194,572023680042254392),(1196,3416405),(1197,1603420021513486404),(1202,66526158192660),(1205,22817710085),(1208,3416445),(1210,3481897),(1215,1540282755445907475),(1222,3514649),(1224,3416421),(1227,3383639),(1228,544987237797380152),(1229,3449175),(1230,104465886863513),(1232,1720571878760570927),(1233,66526762311736),(1236,3137657),(1245,196819964190790),(1246,196821105041478),(1247,193520154107936),(1248,231454446207012),(1249,106397278542245781333016608),(1250,954829648704471113),(1256,3113085),(1261,23892639749),(1262,190221619224602),(1264,193520355319840),(1267,69827109306430),(1274,140201558532283),(1276,68726725296178),(1277,100616321048724),(1279,8120868884),(1281,25502392427),(1293,3449189),(1300,23891632196),(1310,210015244607575),(1314,25233924121),(1317,140754468823260),(1318,210015244476475),(1319,195720318378020),(1323,138548666662945),(1327,202317522370601),(1329,210015244607582),(1332,193520154107984),(1334,22817710153),(1343,69827109281817),(1344,23623090201),(1351,8120942617),(1353,101714825781333),(1358,3449191),(1363,1071985918360535210),(1364,1058472920455176358),(1365,8120868937),(1368,8120868941),(1370,995413729377616028),(1374,14094897809208229158973),(1376,140203773485214),(1377,1139513518182981717),(1383,25636626463),(1385,69827109380190),(1386,16913375389),(1391,8389599288),(1393,27985420396),(1397,103366375219353),(1398,1148539963388158127),(1401,4058747620860099223622),(1404,1024121),(1409,210015244632123),(1410,3481969),(1411,210015244443679),(1412,68726859202608),(1414,1058450378654703779),(1418,8389304393),(1419,3449173),(1420,69827109437531),(1433,1540300897656692806),(1437,1139539911093215405),(1443,69826169520169),(1457,1148547111958536367),(1459,66526158397517),(1461,1720503712999268392),(1467,175925887311897),(1469,732949363068074816991870132232),(1470,968378385838825625),(1477,1153060608599883932),(1478,24696963149),(1481,23623090205),(1487,10920972421984172711972),(1494,68727597391928),(1497,8121049124),(1500,1540282755445858323),(1513,1558297154224087069),(1524,25636626479),(1525,1441268439192338492),(1533,195720251088969),(1544,195721459228708),(1554,66527701835817),(1557,1873557925038669862),(1580,25636626511),(1584,1441185969377509405),(1586,8120975410),(1587,1486237360290619461),(1599,139100771614868),(1604,188022595969046),(1606,1153061708312830135),(1608,130305819607204),(1612,1148536114761744543),(1613,207264854679577),(1616,1540281106178498585),(1623,1148547113099509926),(1626,8121049138),(1627,1720444884026613847),(1629,1540282755446251587),(1634,14430150777),(1644,139101912670395),(1663,8389410884),(1680,11544092837),(1702,2069031107329636091161573891203076),(1708,1144052858179518559),(1713,2924865),(1732,238048428498969),(1734,16913350765),(1735,1053958869560975444),(1749,1053944575909773375),(1750,1135009369202589759),(1771,1657463209659842668),(1777,116561655005265),(1782,927846539149631651),(1786,563010433809080361),(1791,14094267337698205089876),(1792,10201538617),(1793,101167352037399),(1802,732940295017623062850151153688),(1806,1711494314721255526),(1821,66527702081572),(1822,14094276359191110991956),(1852,128653061865505),(1857,199568743301168),(1868,1144052852139614311),(1872,202317522362409),(1881,1747412050193326098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475635 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xaa43b386390105 0x82a041c079002a 0x171c3b28917137e 0x17c03c80730052) (w 0x1ad465d80ca812b 0x210407f84d70ade 0x6142db85af1452 0x2540ab82f91cf2)) (q (w 0x20c1af8029000e 0x2c143ae86ad1322 0x171c3ad89970ec6 0x17c01d8073010e) (w 0x11c080408380f2 0x322419c80c301e6 0x102410580110d6a 0x20c2008561009a))) (q (q (w 0xcc42e3875b132e 0xafc03c805f010e 0xb1c0c58029000a 0x100c00a803b00e6) (w 0x12844d188668023 0x1cc662886b0052 0x14248801100c2 0xee03c805f002a)) (q (w 0x171c3ad89970071 0x9f40b580c30416 0x44039803b0f32 0x17c03c8015058a) (w 0x56186846e8023 0x18da01cc183137d 0x5f44e1403b8aaa 0x1d744c881170272)))) (q (q (q (w 0x1d9c31c8765122e 0x1d6c4cb8435067e 0xfe407140478b86 0x17e26d84d90526) (w 0x1382030c44b0239 0xec0aa807381c6 0x19d406e403b87f6 0x1042bd803a80f3)) (q (w 0x23a40a5403b89c6 0x21e4d48dfe8107 0x110417f813312c9 0x1d744ac87f90532) (w 0x2562e087670c72 0x103c28c81f7154d 0x11a42d740a787be 0x3061a480bf883a))) (q (q (w 0x131a04cc2bf0131 0x264053840f03ee 0x20c01f4099857e 0xca041c0110596) (w 0x147200ac347002a 0xf3c237403386a2 0x2fa400a40a78972 0x1ab44a884bd160e)) (q (w 0x2b4c3ae875b1332 0x11c200ac5c3096a 0xc941c083d9090e 0x22844a9889a8187) (w 0x57a064c00f0022 0x2a4c64840d3857e 0x18c10d8cd904c6 0x34c17783c10192))))) (q (q (q (q (w 0x32615f85f080c7 0x2ad2031c0b500c6 0x4417780d30782 0x18e05a80c900c6) (w 0x51a043cd8f010d 0x2c0c25280df18ce 0xd64357857114c6 0x220a069cacf17d2)) (q (w 0x34c3db8dab012a 0x31645678be906b2 0x2daa04ac75d0e6e 0x21c2df809504ee) (w 0x26a40088063001e 0x2ec0418b4680c7 0x3c0548a3d013e 0x4b4300408380c6))) (q (q (w 0x3c259808301ee 0x3a8405d408380c6 0x12cc0418783160a 0x18e00780630152) (w 0x14a041c1510065 0x21ec15f80f90d66 0x12ac3ae87cd0d5a 0x1ca043c89b0b7e)) (q (w 0x378c4e285570aaa 0x1d9448b80831116 0x15fc2be856d0f4e 0x3c04388690b7e) (w 0x38f2039c01100c6 0x440398dff0132 0x2e2a039c063001e 0x292c0138127000a)))) (q (q (q (w 0x11c4059828c800b 0x2b3c52684a513fe 0x16fc3ae86ad000a 0x2d4007857d004f) (w 0x12039c07300c6 0x18c05a800f1632 0x9a039c9a900e6 0x1d944a889170cb2)) (q (w 0x2c62013c5bf0eb6 0x4400280270f8e 0x1cc03180b5001e 0xcc0448516804f) (w 0x3242019c40f037e 0x32413e81ad0ac2 0xb2c07b814b1676 0xcc1ee85ff149a))) (q (q (w 0x15dc046856d007e 0xfa019c005094a 0x14ec473805715d6 0x11bc54083850122) (w 0x1dfc3c286ad122e 0x292c00284a50066 0x3c2b68011016a 0x3da019c063004e)) (q (w 0x32dc300809f0132 0x2d40318005094a 0x65a02bc027001e 0x4fc3fe868105a6) (w 0xa4c4bf841d061e 0x31c59984db0832 0x27c07487f90536 0x245c4cd87830172)))))) (q (q (q (q (q (w 0x1e0458b8a6d0f0a 0x1dfc356846f08e2 0xfa039c093094a 0x2a0404880730212) (w 0x129402b8785122e 0x149c05a800f000a 0xcc013801100c6 0x129400240578a02)) (q (w 0x1ce03180b5001e 0x1603180b50009 0x29c097830d0221 0x11bc5c6804f032a) (w 0x2c1434d89bd083e 0x2c5c54e86a50d5a 0x1e0c0a6809d1436 0x17ec49b87810efe))) (q (q (w 0x149c0078073000a 0x4404980b900c6 0x9c02b808d0066 0x60c15682fe800b) (w 0x414558821c801f 0xc9428640278692 0x32d451481a904a2 0x297c124885d1766)) (q (w 0x21a2019c5af12d6 0x15e561804f8022 0x18e03a829b0695 0x15e438805710c9) (w 0x32d4128838100c5 0x24f419282930a8e 0x25ac02b822110e2 0x2c143ae8959009e)))) (q (q (q (w 0x1d9448b875b0ec6 0x15e00280290b7e 0x52a039c6050235 0x4415f82e1002e) (w 0x27841974017800a 0xd6436784a702fa 0xe1c1c583910006 0x32d411082510292)) (q (w 0x1d6c0f387a70052 0x26445148765122e 0x1d8c58280750eba 0x1c450887b0b7e) (w 0x64c04b82528007 0x293c0f389ff00c6 0x78c2ba852e80c7 0xe2c1c4839106b2))) (q (q (w 0x884128829b0292 0x26443ad800700c6 0x245c3b18b050e6e 0x1c944ac896b0eca) (w 0x16fc014875d09ca 0xaa409140638006 0x2e7a043c9fb04c6 0x38ec42e847904ee)) (q (w 0xcc05580870346 0xa6c11089ff0526 0x245c31c80631106 0x26444ac8b0512ea) (w 0x1d8c3ad87650ece 0x17dc00185bf0eba 0x4400280070052 0x6b2001c057002e))))) (q (q (q (q (w 0x4dc49c400787ba 0xafc554840f0336 0xcc47380708067 0x1e7c01b8aed0016) (w 0xce15f80851582 0xa4008806f000d 0x2ac63f82bf000a 0x16fc3ae89590836)) (q (w 0x253a003c04f0006 0x138c71d80670772 0x68c139886f015e 0x106c0558c7f04be) (w 0xcb44ac89170c72 0x1d743b287670042 0xb2c2df893d078a 0xcc57686150016))) (q (q (w 0x1c218879f006e 0x2aac15f80851582 0x13c00280030052 0x2e4c5dc8024800f) (w 0x2e12d886b151e 0x213c239824707b1 0x32bc1c281af027a 0xa443283510d9a)) (q (w 0x3bc24189ba8043 0x138c39282510722 0x2c218802110de 0x219c43282930442) (w 0x106420d829b064a 0x265c48b87f912d6 0x256435689751216 0x1d743b1875b0eca)))) (q (q (q (w 0x140148aab0b7e 0x1c001801110d2 0xc6c05b8550800f 0x158c47381f90a86) (w 0x163402683dd0bd6 0x2d8c00b80290022 0xc3402c400b800a 0x1364237810d07f2)) (q (w 0x88425086b513ba 0xa4c4cb87a71136 0xaac00d80f08043 0x2ac0c28a8f1936) (w 0x98c41f8beb1c02 0x239c0d1812b15d6 0x227c71d844b0bd6 0x1c8408c800d00ba))) (q (q (w 0x245c31c82930042 0x1d9c3568b05131a 0x1d743b1875b0eca 0xa4008887b0b7e) (w 0x5c00280030a4e 0x2c1b5401b800e 0x32a005c017000a 0x1ad46448a6901ce)) (q (w 0x20ea010c8ab0942 0x21f425080e70032 0x1d9448b875b132e 0x663ae89590836) (w 0x8bc05f803901dd 0x9441c883590906 0x8427183f50e4a 0x265c3568aab0536))))))) (q (q (q (q (q (q (w 0xc9420d896b0ff2 0x88414989590832 0x2d8c00580190043 0x1d8c4858b05002e) (w 0x1d743b289170eb6 0xa400180070b7e 0x53a00cc01b000a 0x348448c8c990252)) (q (w 0x158c473826315d6 0x46402e85eb0bd2 0x106c05580190e42 0x6c2df875d12b2) (w 0x5c00280030052 0x1e01f8003800e 0x2b400f89c10e29 0xc9408f81811502))) (q (q (w 0x1c4c02f40198cc6 0x106c37b8959041e 0x9f41ee876b0156 0xff414780190122) (w 0xd401480930172 0x2c05480fd0176 0x3dc00280110002 0x2e0018007002e)) (q (w 0xa6c5c980750181 0xf541a087110e82 0x2e42b7828f15e6 0x2a406c802909c6) (w 0xd6c2ab80608033 0x1f458282211912 0x1c4c38b87111336 0x198c540832d0e2a)))) (q (q (q (w 0x3aca00dc4e3019e 0x5a420d805517a6 0x1c4458b899b0d5a 0x24a00fc7150e26) (w 0x1404f80110032 0x1c00b80f70002 0x66001800b011a 0x297c1c786af0905)) (q (w 0x96385874508de 0x286c4cd80550011 0x30aa004c4e3004a 0x169402f807d0366) (w 0xa4c1fc80090aae 0x7c14d8a691726 0x149c00d809104fa 0x33c27180bb0032))) (q (q (w 0x5c07b800b011a 0x4003809f0172 0xa400880030126 0x10747414009800a) (w 0x2c5c326400b80d2 0x6608386050162 0x2e14d82930015 0x2c389808f0e21)) (q (w 0x14423280d48017 0x60c15680190122 0x2a42b7828f0016 0x1cc405184e30172) (w 0x2dda005c029011a 0xe6414c87551ac6 0x661fc857b0906 0x20643a6847f1b11))))) (q (q (q (q (w 0xa6c270801914be 0x6613a824b030a 0x249c20d81a500e5 0x286c58b80810eaa) (w 0x2ec00c87150e26 0x17ac0958aeb0122 0x2c390805d11ce 0x3400b808d01ee)) (q (w 0x24c05c8007003a 0x1401480110006 0x19404f40038012 0xc05080a50002) (w 0x7dc0228dec800b 0x1612003c053161a 0xc443400985a6 0x4600188608017))) (q (q (w 0x225a00bc0031161 0xc46840198006 0x7e00188c28037 0x212a012c0031149) (w 0xc02540338006 0x11600180a4806f 0x2322025c00310e9 0xc3df404d8006)) (q (w 0x1460018dac809f 0x256a029c0031b19 0xc07040558006 0x166001811280af) (w 0x3a6202ec0031ab1 0xc6eb405f8006 0xae001802a80c3 0x295a031c00301e9)))) (q (q (q (w 0xc43c40658006 0x1be001870880d3 0x1e52038c0030e19 0xc0a040738006) (w 0x2060018ad480fb 0xb2011c0030045 0xc017402d8006 0x4e0018012805f)) (q (w 0x54a01ec0030079 0x1b403140038006 0x18e414879f13ea 0x242002c0050125) (w 0x102036c09f1942 0x18a020c72100d2 0x2eb44444063806e 0x17741ed81d0810b))) (q (q (w 0x1d8c48589a1073e 0x1d9448b875b12a2 0x25c42ee855d0abe 0x387404284e30eba) (w 0x1d744c8897113b6 0x19c01340858b82 0xb6402d8051001e 0x1d9c4a8863905ae)) (q (w 0x6c01285bf0eb6 0x3314042801f0016 0x254402e87cc801f 0x2c00d85c10eb6) (w 0x3222007c00f010a 0x1dac00b819b1c06 0x12c13e80d10f32 0x82013c029017a)))))) (q (q (q (q (q (w 0x9c012804b01a2 0x864cb800b0052 0x641fd877b0075 0x1b7c48589170042) (w 0x1d6c3b28991160a 0xa42e0875d0ec6 0x2b7c00f804f001e 0x1c8403480608043)) (q (w 0x2fa006c037001a 0x884062804706ce 0xe4499833f1942 0x5c64484a10d6a) (w 0x2c14027835f001a 0x245c3ad89970ec6 0xa464d84170eca 0x84019801f0b8e))) (q (q (w 0x3656f800f0016 0x3400c80410079 0x1b7c582804f0052 0x171c3b289170ec6) (w 0x3c56f8037003e 0x1372006cadf0096 0x181414984e116ce 0x19400680250536)) (q (w 0x1d9c4ac89170c72 0xcc2e3875d0eca 0x8456f804f0016 0x172006c00f0052) (w 0x254400d87cd00f6 0x2b7c00585c10eb6 0x11c46a6846e801f 0x5c11084a10d6a)))) (q (q (q (w 0x1d6c3568997003a 0x14041af85c10eba 0x4200ec029009e 0xd400e8019184a) (w 0x2b7c005800d0096 0x9dc008400b801e 0x2e0058af9001b 0xb844ce8ac1005d)) (q (w 0x334204400f8026 0x57400b40198b1a 0x1f4045875b0ada 0x343b58d210b82) (w 0xaf40ac800f0036 0x2f43cc84bb0576 0x76005827d15f2 0x24f419584f71c29))) (q (q (w 0x12f4583834b0c82 0x25445f48077002e 0x92c3b1875b12ea 0x6c00680110b82) (w 0x7401280e50052 0x5a010caf900a6 0x2aac165801511d2 0x1fc1a4846918c2)) (q (w 0x1d9c4a8863917d2 0x17043d4824b0eb6 0x3c00d800d0022 0x14c00e80250042) (w 0x5657c804f0016 0x17c5bd8c250085 0x3400880610496 0x2c1c1a586410d26))))) (q (q (q (q (w 0x2c144ba895117d2 0x1643b1875b097a 0xa400d8077002e 0x5657c801501ca) (w 0x344aa8109003d 0x6c13e8b7d0596 0x7657c800b001e 0x279c00682cb0285)) (q (w 0x6c00e8017096a 0x2be40058015001e 0x3657c804b04fa 0x4d2003c2a9000d) (w 0x2043f482dd05ca 0xa400c858d0812 0x245c2528022801f 0xcc13c85c10eca))) (q (q (w 0x56400d8af9001a 0x100c02e401595f2 0x254400d806f0bf6 0xcc13c85c10eb6) (w 0x63c03c4019801a 0x15429888f700ea 0x13c026805300d2 0x1cdc3568991082e)) (q (w 0x1d8c4858b050eba 0x3401982790b82 0x2be400c8029003e 0x319404d83cc803b) (w 0x32246508933067e 0x5c00886b50072 0x2c64d801d00c6 0x25d43ae8991009e)))) (q (q (q (w 0x1d6c4cb87631216 0x9e42e08765122e 0x7c271800d0066 0x6657c80190052) (w 0x3c00ec0130095 0x2be40058019002a 0x560c8806a801f 0x1bc5c68605017d)) (q (w 0x1c5bb4019809e 0xd2400c804b0022 0x256453f8acf18b2 0x18e43b18b050eba) (w 0x25445f4800b0ece 0x340198a450eb6 0x2be400d800f004a 0x298c2988014800f))) (q (q (w 0x1c402a8073028e 0x1c02680090056 0x264439b8b0512a2 0x29143ae87630eb6) (w 0xcc00582870036 0x5a003c00d15f2 0x2c031800301ce 0x1d6c4cb80070052)) (q (w 0x942df8765122e 0x3457c8033001e 0x1c57c800b003a 0x2e2003c0450007) (w 0x1a2c0ac40098006 0xc00380f70142 0x455e80048017 0x3600180a1013e)))))))) (q (q (q (q (q (w 0xc02007c003007d 0x38c16580f7055e 0x15e41fc80fb191a 0x297c22589110ada) (w 0x1dd43bc8b050c72 0x154c01b89d111be 0x92c02b808d044a 0x2ec0048003000e)) (q (w 0x46001803f0006 0x154c00340158a02 0x664e88006802f 0x1ddc4a889170019) (w 0x56403b80190eda 0x6e58a80a2801b 0x15b409e80830009 0xb441578df5071a))) (q (q (w 0x3dc05085530176 0x4400180070016 0xc00d8092800b 0x160058005000e) (w 0xc05084a5038d 0x2c01880928017 0x154c2528ae30efe 0x1c00480050142)) (q (w 0xdaa002c00d0006 0x2e0028011006e 0x6e008802d0009 0x14f415280810269) (w 0x163401481150386 0xe3415482e505c6 0xb2c00582e1027a 0xc00280bb0036)))) (q (q (q (w 0x22200ec0070022 0x7465783eb069e 0x14005801b13ea 0xc05440058022) (w 0x8dc400400b800a 0xb5415a82b70e6e 0x2d1c584874305a6 0x12cc05d824b1d42)) (q (w 0x1c004800b0142 0x3600680050006 0x56c1a4401b8052 0x48436389dd087a) (w 0x1bf41c382f50d52 0x2b8c498876d19fe 0x15cc07e80011406 0x5400d809f0aea))) (q (q (w 0xc00b80070016 0x105c1af8403000a 0x1e6403680488003 0x15cc07b800f04a2) (w 0x2c001801b0aea 0x76009803e802b 0x68c0c98321002a 0x266c3408c110f6a)) (q (w 0x100c00c87731436 0xc07e80010146 0x5c0058005001a 0x20c01f4001800e) (w 0x28c2b680030022 0x27443b98a1b17f6 0x2c00180010126 0x69c05d4011800e))))) (q (q (w 0x64c07b82510186 0x74004801b0006 0x15d44fc8011013e 0x30442a7876d0d52) (w 0x33fc4e887731436 0xc000809301fa 0x5c0038005001a 0x37d405d40018016)) (w 0x1c001800101ee 0x4c0074001802e 0x680050002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h84 h90 h105 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2475635 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3978,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),(R (R Z2062 u112 112) u120 120),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z315,Z4084,Z315,Z315⟩,Z1411,Z2311,Z3454⟩,⟨Z579,(R (R u32 Z1611 32) u64 64),Z2594,Z3721⟩,⟨(R u48 Z752 48),Z1850,Z2817,Z3883⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3998,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨⟨(R u65 Z399 65),Z4118,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2383 48),Z3517⟩,⟨Z625,(R u50 Z1696 50),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3776⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1900 u69 69),(R Z2856 u120 120),Z3912⟩⟩,⟨⟨⟨Z162,Z4022,Z162,Z162⟩,Z1158,(R u105 Z2198 105),Z3353⟩,⟨⟨Z469,Z4155,Z469,Z469⟩,Z1516,Z2419,Z3618⟩,⟨(R u70 Z668 70),Z1763,(R (R Z2751 u113 113) u125 125),Z3826⟩,⟨Z942,(R u70 Z1951 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3936⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4046 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2265,Z3420⟩,⟨Z524,Z1573,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3658⟩,⟨(R u7 Z704 7),Z1800,Z2787,Z3861⟩,⟨Z1013,(R u71 Z1994 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R u121 (R u105 Z2100 105) 121),Z3246⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4089,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1430,(R Z2326 u125 125),Z3491⟩,⟨Z593,(R u1 Z1644 1),(R Z2617 u52 52),Z3735⟩,⟨(R (R Z790 u96 96) u112 112),Z1866,Z2824,Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4006,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),(R u105 Z2152 105),Z3322⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4123,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1481,(R u48 Z2387 48),Z3531⟩,⟨(R Z632 u69 69),(R u50 Z1705 50),Z2703,Z3783⟩,⟨(R Z866 u26 26),(R u6 Z1915 6),(R u56 Z2869 56),Z3918⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4029,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u56 (R u32 Z1178 32) 56),(R u105 Z2209 105),Z3376⟩,⟨⟨Z487,Z4160,Z487,Z487⟩,(R Z1531 u96 96),Z2425,Z3633⟩,⟨(R u70 Z676 70),Z1774,(R u56 Z2755 56),Z3830⟩,⟨Z952,(R u7 Z1965 7),Z3095,Z3940⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4066 u27 27),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1370 u89 89) u123 123),(R Z2272 u112 112),Z3427⟩,⟨Z530,Z1579,(R u57 (R u50 Z2497 50) 57),Z3665⟩,⟨(R u71 Z717 71),(R (R Z1824 u44 44) u52 52),(R (R Z2802 u114 114) u120 120),Z3866⟩,⟨Z1034,(R u71 Z2002 71),Z3198,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),(R u121 (R u105 Z2107 105) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4107,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1445,Z2372,Z3500⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),Z2630,Z3758⟩,⟨(R u1 Z798 1),Z1880,Z2845,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),Z2170,Z3331⟩,⟨⟨Z434,Z4130,Z434,Z434⟩,Z1490,(R u48 Z2392 48),Z3591⟩,⟨(R u6 Z641 6),Z1730,(R Z2724 u61 61),Z3789⟩,⟨Z902,(R u70 Z1935 70),(R u56 (R Z2882 u52 52) 56),Z3922⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4034 u84 84),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1235 57),Z2251,Z3384⟩,⟨⟨Z506,Z4167,Z506,Z506⟩,(R u32 Z1538 32),(R Z2431 u112 112),Z3642⟩,⟨Z686,Z1780,(R u50 Z2760 50),Z3835⟩,⟨Z963,(R u7 Z1973 7),(R (R Z3099 u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4072 u27 27),(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3434⟩,⟨(R Z553 u44 44),(R Z1584 u96 96),(R u57 Z2505 57),Z3707⟩,⟨(R u71 Z727 71),Z1835,(R u56 Z2808 56),Z3875⟩,⟨Z1041,Z2011,(R (R Z3206 u122 122) u125 125),Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,Z3994,Z35,Z35⟩,(R u70 Z1100 70),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z379 1),Z4112,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1457,(R Z2378 u112 112),Z3510⟩,⟨Z616,(R u105 (R u65 Z1681 65) 105),(R (R Z2644 u113 113) u123 123),Z3762⟩,⟨(R u1 Z811 1),Z1886,Z2850,(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4017 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3339⟩,⟨⟨(R u90 Z457 90),Z4137,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1506 u26 26),Z2396,Z3614⟩,⟨(R Z656 u46 46),Z1746,Z2730,Z3806⟩,⟨(R Z924 u27 27),(R u70 Z1944 70),(R u57 Z2927 57),Z3930⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4039 u84 84),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u90 Z1309 90),Z2258,Z3390⟩,⟨Z516,Z1550,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3652⟩,⟨(R u7 Z695 7),Z1794,(R u56 Z2767 56),Z3854⟩,⟨(R Z976 u52 52),(R u7 Z1978 7),(R Z3103 u123 123),(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4078,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1394 32),Z2304,Z3441⟩,⟨Z575,(R u32 Z1595 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3713⟩,⟨Z735,Z1846,(R u56 Z2812 56),Z3879⟩,⟨(R Z1051 u69 69),(R u56 (R u48 Z2025 48) 56),Z3231,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1063 6),(R u121 (R u105 Z2093 105) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4085,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1417 90),(R u105 Z2313 105),Z3456⟩,⟨Z580,(R (R u32 Z1612 32) u64 64),Z2613,Z3722⟩,⟨(R u48 (R u32 Z755 32) 48),Z1851,Z2818,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4003,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u105 Z2144 105),Z3319⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4120,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1478 u125 125),(R u48 Z2384 48),Z3519⟩,⟨(R Z627 u69 69),Z1698,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3778⟩,⟨Z845,(R Z1901 u69 69),(R Z2857 u120 120),Z3915⟩⟩,⟨⟨⟨Z163,Z4023,Z163,Z163⟩,(R u32 Z1168 32),(R u105 Z2200 105),Z3372⟩,⟨⟨Z474,Z4156,Z474,Z474⟩,Z1517,Z2420,Z3619⟩,⟨(R u70 Z670 70),Z1768,(R (R Z2752 u113 113) u125 125),Z3827⟩,⟨(R Z945 u84 84),Z1952,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3937⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4047 u84 84),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2269,Z3422⟩,⟨Z526,Z1575,(R u57 (R u50 Z2490 50) 57),Z3660⟩,⟨(R u7 Z706 7),(R (R Z1820 u44 44) u52 52),Z2788,Z3862⟩,⟨Z1019,(R u71 Z1997 71),(R (R (R Z3182 u46 46) u61 61) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3985 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),(R u121 (R u105 Z2102 105) 121),Z3247⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4102,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1431,Z2361,Z3495⟩,⟨Z596,(R u1 Z1647 1),(R (R Z2618 u52 52) u59 59),Z3737⟩,⟨(R (R Z791 u96 96) u112 112),Z1869,Z2832,Z3897⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,(R u7 Z1126 7),Z2156,Z3323⟩,⟨⟨Z421,Z4126,Z421,Z421⟩,(R u32 Z1483 32),(R u48 Z2388 48),Z3539⟩,⟨Z633,(R u50 Z1707 50),Z2707,Z3784⟩,⟨(R u90 Z876 90),(R u6 Z1918 6),(R u56 Z2875 56),Z3919⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4030,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u56 (R u32 Z1181 32) 56),(R u105 Z2211 105),Z3378⟩,⟨⟨(R Z495 u27 27),Z4161,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1534,Z2427,Z3635⟩,⟨(R u70 Z677 70),Z1775,(R u56 Z2757 56),Z3831⟩,⟨Z953,(R u7 Z1967 7),Z3096,Z3941⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4067 u27 27),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1371 u89 89) u123 123),(R Z2274 u112 112),Z3430⟩,⟨(R Z550 u44 44),(R Z1581 u96 96),(R u57 Z2499 57),Z3666⟩,⟨(R u71 Z720 71),(R (R Z1825 u44 44) u52 52),(R (R Z2805 u114 114) u120 120),Z3868⟩,⟨Z1035,(R u71 Z2003 71),Z3199,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),(R u121 (R u105 Z2109 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4108,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1452 u61 61),Z2374,Z3501⟩,⟨Z609,(R u65 Z1673 65),Z2639,Z3759⟩,⟨(R u1 Z800 1),Z1881,Z2846,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1132,Z2188,Z3333⟩,⟨⟨(R Z442 u26 26),Z4131,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1491,Z2393,Z3602⟩,⟨(R u6 Z644 6),(R Z1742 u114 114),(R Z2725 u61 61),Z3791⟩,⟨Z905,(R u70 Z1938 70),(R (R u56 Z2883 56) u64 64),Z3927⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4036 u84 84),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1237 u26 26) u27 27),Z2252,Z3385⟩,⟨Z507,(R u32 Z1543 32),(R Z2432 u112 112),Z3644⟩,⟨(R u7 Z688 7),Z1784,(R u56 (R u50 Z2764 50) 56),Z3837⟩,⟨(R Z973 u52 52),(R u7 Z1974 7),(R (R Z3100 u122 122) u123 123),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4074 u27 27),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1375,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3436⟩,⟨Z557,(R Z1585 u96 96),(R u50 Z2547 50),Z3708⟩,⟨(R u71 Z729 71),Z1839,(R u56 Z2809 56),Z3876⟩,⟨Z1043,(R u48 Z2016 48),(R (R Z3207 u122 122) u125 125),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3995,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z382 1),Z4113,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1462,(R Z2379 u112 112),Z3512⟩,⟨Z618,(R u105 (R u65 Z1684 65) 105),(R Z2645 u123 123),Z3763⟩,⟨(R u65 Z821 65),Z1890,(R Z2853 u120 120),(R Z3909 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨(R u90 Z459 90),Z4138,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1512 90),Z2398,Z3615⟩,⟨(R u70 Z661 70),Z1752,(R (R Z2747 u113 113) u125 125),Z3823⟩,⟨Z935,(R u70 Z1947 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4042 u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u90 Z1312 90),Z2259,Z3412⟩,⟨Z519,(R Z1560 u27 27),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3653⟩,⟨(R u7 Z697 7),Z1795,(R u56 Z2768 56),Z3858⟩,⟨(R Z977 u52 52),(R u71 Z1988 71),Z3158,Z3951⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4079,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1395,Z2306,Z3443⟩,⟨Z576,(R u32 Z1608 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3716⟩,⟨Z739,Z1847,(R u56 Z2813 56),Z3880⟩,⟨(R Z1053 u69 69),(R u56 (R u48 Z2028 48) 56),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),(R u121 (R u105 Z2096 105) 121),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4087,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1426 u84 84) u96 96),(R u105 Z2315 105),Z3460⟩,⟨Z584,(R (R u32 Z1613 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨(R u48 (R u32 Z758 32) 48),Z1852,Z2821,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4004,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R u105 Z2147 105),Z3320⟩,⟨⟨(R u65 Z405 65),Z4121,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2385 48),Z3521⟩,⟨(R Z628 u69 69),(R u50 Z1701 50),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3780⟩,⟨(R u50 Z849 50),Z1905,(R u56 Z2862 56),Z3916⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4026,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u56 (R u32 Z1172 32) 56),Z2201,Z3373⟩,⟨⟨Z478,Z4157,Z478,Z478⟩,(R u90 Z1525 90),Z2422,Z3620⟩,⟨(R u70 Z673 70),Z1769,Z2753,Z3828⟩,⟨(R Z947 u84 84),Z1958,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3938⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4063 u27 27),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1353,(R Z2270 u112 112),Z3424⟩,⟨Z527,Z1576,(R u57 (R u50 Z2493 50) 57),Z3661⟩,⟨Z709,(R Z1821 u44 44),(R (R Z2800 u114 114) u120 120),Z3863⟩,⟨Z1022,(R u71 Z1999 71),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3986 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),(R u121 (R u105 Z2104 105) 121),Z3257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4103,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1433,Z2363,Z3496⟩,⟨Z599,(R u1 Z1653 1),Z2626,Z3739⟩,⟨Z792,(R Z1874 u5 5),Z2843,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),Z2161,Z3327⟩,⟨⟨Z425,Z4127,Z425,Z425⟩,(R u32 Z1484 32),(R u48 Z2389 48),Z3540⟩,⟨(R u6 Z635 6),(R u50 Z1710 50),(R Z2721 u61 61),Z3786⟩,⟨(R (R Z894 u84 84) u114 114),(R u6 Z1921 6),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3920⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4031,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),Z2214,Z3380⟩,⟨⟨(R Z500 u27 27),Z4165,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u32 Z1536 32),(R Z2429 u112 112),Z3639⟩,⟨(R u70 Z679 70),Z1777,(R u50 Z2758 50),Z3832⟩,⟨Z954,(R u7 Z1968 7),Z3097,Z3942⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4068 u27 27),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1372 u89 89) u123 123),Z2276,Z3432⟩,⟨(R Z551 u44 44),(R Z1582 u96 96),(R u57 Z2502 57),Z3668⟩,⟨(R u71 Z723 71),Z1828,Z2806,Z3873⟩,⟨Z1037,(R u71 Z2004 71),Z3200,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R u105 Z2112 105),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4110,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1453 u61 61),(R Z2376 u112 112),Z3505⟩,⟨Z610,(R u105 (R u65 Z1675 65) 105),(R (R Z2641 u113 113) u123 123),Z3760⟩,⟨(R u1 Z806 1),Z1883,Z2847,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3335⟩,⟨⟨(R u90 Z450 90),Z4134,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u32 Z1496 32),Z2394,Z3610⟩,⟨(R u6 Z647 6),(R Z1743 u114 114),(R Z2726 u61 61),Z3801⟩,⟨Z911,(R u70 Z1940 70),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3928⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4037 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u90 Z1306 90),Z2253,Z3386⟩,⟨Z510,(R u32 Z1544 32),(R Z2433 u112 112),Z3645⟩,⟨(R u7 Z691 7),Z1786,(R u56 (R u50 Z2765 50) 56),Z3839⟩,⟨(R Z974 u52 52),(R u7 Z1976 7),(R (R Z3101 u122 122) u123 123),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4075 u27 27),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1392 32),(R (R Z2302 u41 41) u61 61),Z3437⟩,⟨Z569,(R u32 Z1589 32),(R u50 Z2551 50),Z3710⟩,⟨(R u71 Z730 71),Z1841,(R u56 Z2810 56),Z3877⟩,⟨Z1045,(R u56 (R u48 Z2019 48) 56),(R (R Z3209 u122 122) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3996,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z385 1),Z4114,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1468,(R Z2381 u112 112),Z3514⟩,⟨Z619,Z1693,(R (R Z2646 u113 113) u123 123),Z3764⟩,⟨(R u65 Z824 65),Z1892,(R Z2854 u120 120),(R Z3910 u27 27)⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,(R u71 Z1155 71),(R (R Z2196 u41 41) u59 59),Z3351⟩,⟨⟨(R u90 Z463 90),Z4139,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1513 90),Z2399,Z3616⟩,⟨(R u70 Z664 70),Z1754,(R (R Z2748 u113 113) u125 125),Z3824⟩,⟨Z937,(R u70 Z1949 70),Z3052,Z3934⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4043 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2263,Z3413⟩,⟨Z521,Z1571,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3654⟩,⟨(R u7 Z700 7),Z1798,(R u50 Z2770 50),Z3859⟩,⟨Z1004,(R u71 Z1991 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3952⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4080,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1404 90),(R u105 Z2307 105),Z3445⟩,⟨Z577,(R (R u32 Z1609 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3718⟩,⟨(R u48 (R u32 Z749 32) 48),Z1848,(R u56 Z2814 56),Z3881⟩,⟨(R Z1054 u69 69),Z2038,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3981 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),(R u121 (R u105 Z2098 105) 121),Z3245⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4088,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1428,(R u105 Z2320 105),Z3488⟩,⟨Z590,Z1640,(R (R Z2616 u52 52) u59 59),Z3733⟩,⟨(R (R Z789 u96 96) u112 112),Z1860,Z2823,Z3886⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4005,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),(R u105 Z2150 105),Z3321⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4122,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2386 48),Z3524⟩,⟨(R Z631 u69 69),Z1704,Z2700,Z3782⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),(R u56 Z2863 56),Z3917⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4027,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u32 Z1174 32),(R u105 Z2207 105),Z3375⟩,⟨⟨Z481,Z4159,Z481,Z481⟩,(R u90 Z1526 90),Z2424,Z3632⟩,⟨(R u70 Z674 70),Z1772,(R u56 (R u50 Z2754 50) 56),Z3829⟩,⟨(R Z949 u84 84),(R u7 Z1962 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3939⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4065 u27 27),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1356,(R Z2271 u112 112),Z3425⟩,⟨Z528,Z1578,(R u57 (R u50 Z2496 50) 57),Z3663⟩,⟨(R u71 Z714 71),(R (R Z1823 u44 44) u52 52),(R (R Z2801 u114 114) u120 120),Z3864⟩,⟨(R Z1025 u5 5),(R u71 Z2000 71),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1079,(R u121 (R u105 Z2106 105) 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4104,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1439,Z2365,Z3498⟩,⟨(R Z601 u5 5),(R u1 Z1659 1),Z2627,Z3756⟩,⟨(R u1 Z795 1),(R Z1875 u5 5),Z2844,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),(R Z2169 u122 122),Z3328⟩,⟨⟨Z428,Z4129,Z428,Z428⟩,(R u32 Z1485 32),(R u48 Z2390 48),Z3557⟩,⟨(R u6 Z638 6),Z1715,(R Z2722 u61 61),Z3787⟩,⟨Z898,(R u6 Z1924 6),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3921⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z4033 u27 27) u84 84),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1234 57),(R Z2221 u123 123),Z3382⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,(R u32 Z1537 32),(R Z2430 u112 112),Z3641⟩,⟨Z682,Z1778,(R u50 Z2759 50),Z3833⟩,⟨Z959,(R u7 Z1971 7),Z3098,Z3943⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4071 u27 27),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1373 u123 123),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3433⟩,⟨(R Z552 u44 44),(R Z1583 u96 96),(R u57 Z2503 57),Z3670⟩,⟨(R u71 Z726 71),Z1833,(R u56 Z2807 56),Z3874⟩,⟨Z1039,Z2005,(R (R Z3205 u122 122) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),Z2117,Z3291⟩,⟨⟨(R u1 Z376 1),Z4111,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1456,(R Z2377 u112 112),Z3509⟩,⟨Z612,(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3761⟩,⟨(R u1 Z809 1),Z1884,Z2849,(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4015 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3337⟩,⟨⟨(R u90 Z453 90),Z4135,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u32 Z1497 32),Z2395,Z3613⟩,⟨(R u6 Z650 6),(R Z1744 u114 114),Z2729,Z3803⟩,⟨(R Z919 u27 27),(R u70 Z1941 70),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3929⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4038 u84 84),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u90 Z1307 90),Z2257,Z3388⟩,⟨Z512,Z1549,(R u48 Z2444 48),Z3651⟩,⟨(R u7 Z694 7),Z1789,(R u56 (R u50 Z2766 50) 56),Z3840⟩,⟨(R Z975 u52 52),(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123),(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4076 u27 27),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1393 32),(R u105 Z2303 105),Z3439⟩,⟨Z574,(R u32 Z1590 32),(R u50 Z2560 50),Z3712⟩,⟨(R u71 Z732 71),Z1844,(R u56 Z2811 56),Z3878⟩,⟨Z1048,(R u48 Z2022 48),Z3211,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3997,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3317⟩,⟨⟨(R u65 Z396 65),Z4117,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1476 u89 89) u125 125),Z2382,Z3515⟩,⟨Z622,Z1695,Z2681,Z3775⟩,⟨(R u65 Z830 65),Z1895,(R Z2855 u120 120),Z3911⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,(R u71 Z1156 71),(R u105 Z2197 105),Z3352⟩,⟨⟨(R u90 Z466 90),Z4153,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u90 Z1514 90),Z2401,Z3617⟩,⟨(R u70 Z667 70),Z1760,(R Z2750 u125 125),Z3825⟩,⟨Z939,(R u70 Z1950 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3935⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4045 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2264,Z3417⟩,⟨Z522,Z1572,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3656⟩,⟨(R u7 Z703 7),Z1799,(R u50 Z2771 50),Z3860⟩,⟨Z1006,(R u71 Z1993 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3955⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4081,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1405 90),(R u105 Z2309 105),Z3446⟩,⟨Z578,(R (R u32 Z1610 32) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3719⟩,⟨(R u32 Z751 32),Z1849,(R u56 Z2815 56),Z3882⟩,⟨Z1057,(R (R Z2061 u112 112) u120 120),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3977⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
