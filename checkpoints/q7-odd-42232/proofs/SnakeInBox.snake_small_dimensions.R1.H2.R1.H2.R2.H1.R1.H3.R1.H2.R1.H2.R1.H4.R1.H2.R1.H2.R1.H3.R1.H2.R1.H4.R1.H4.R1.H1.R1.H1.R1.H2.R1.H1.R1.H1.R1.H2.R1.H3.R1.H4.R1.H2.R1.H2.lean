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
private def s2475947 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 4094042157) (lf 14966972615) (lf 140754468700348)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 66524279021593) (lf 190221820583962) (lf 3490073)) (node (lf 7969822186296669536392) (lf 1441185969377509408) (lf 7181459491) (lf 3539273)) (node (lf 88521156264080) (lf 128106595147913) (lf 7449960527) (lf 3539315))) (node (node (node (lf 303109) (lf 17046683655) (lf 303109) (lf 303109)) (lf 4228259887) (lf 1745043) (lf 140754602934462)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 855787295844155546) (lf 139103053717709) (lf 3408169)) (node (lf 981871590655615122) (lf 1613893) (lf 131407143297191) (lf 3473751)) (node (lf 3020234789) (lf 12175328513094859710530) (lf 140203773485263) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 15435874321) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 121510330671253) (lf 3449251)) (node (node (lf 14295408787) (lf 138553095848026) (lf 14295408787) (lf 14295408787)) (lf 139100906021021) (lf 8523603999) (lf 3424567)) (node (lf 14832345237) (lf 47833655337027) (lf 13355938164705535279146) (lf 3539297)) (node (lf 95668720124038) (lf 7315529805) (lf 1657385143260282928) (lf 327685))) (node (node (node (lf 1417373) (lf 126454038577176) (lf 1417373) (lf 1417373)) (lf 4228276247) (lf 119311441764505) (lf 3244303)) (node (lf 711652314142883974) (lf 8523341871) (lf 1144036915530023070) (lf 3547567)) (node (lf 14966595743) (lf 127008023109831) (lf 1024109) (lf 3457387)) (node (lf 129204361732267) (lf 5436465223) (lf 140754200363224) (lf 16643981317)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 1712209) (lf 210015244632158)) (node (node (lf 139273) (lf 128655343566906) (lf 139273) (lf 139273)) (lf 34638710399003) (lf 122610379350219) (lf 3244315)) (node (lf 50031738724379) (lf 5033730115) (lf 195720318304324) (lf 3260747)) (node (lf 3422855203) (lf 8560262142083443769540) (lf 7449927727) (lf 3424633))) (node (node (node (lf 1351813) (lf 327697) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 1794243) (lf 17249059064)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 4094124077) (lf 1135028616763703452) (lf 3522857)) (node (lf 4093878299) (lf 5167947843) (lf 1071984270166769830) (lf 3391835)) (node (lf 1368103) (lf 120410282221763) (lf 1144045712696983758) (lf 3408255))) (node (node (node (lf 684626317392527492) (lf 16643981329) (lf 684626317392527492) (lf 684626317392527492)) (lf 483379) (lf 188022797295686) (lf 3383707)) (node (node (lf 14295474325) (lf 138553901154406) (lf 14295474325) (lf 14295474325)) (lf 1564735) (lf 69825364451407) (lf 3359035)) (node (lf 2214846491) (lf 47834057990211) (lf 130857723322538) (lf 3457381)) (node (lf 26940786647049) (lf 13758980293) (lf 24831082546) (lf 13422362629))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 1396149973103820822) (lf 136903762026697) (lf 3358995)) (node (lf 1253401) (lf 105015844126878) (lf 23623090208) (lf 3227973)) (node (lf 12819095703) (lf 1646665) (lf 8389500973) (lf 3375473)) (node (lf 102816082649251) (lf 6375989323) (lf 2072701) (lf 17046683653)))) (node (node (node (node (lf 1597575) (lf 15435874311) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 663629) (lf 1720444884026638398)) (node (node (lf 1187977) (lf 116561655005256) (lf 1187977) (lf 1187977)) (lf 11584825526706189451290) (lf 121510733373595) (lf 3195173)) (node (lf 10404224882845128286226) (lf 6644392003) (lf 1892455) (lf 3391829)) (node (lf 6644129827) (lf 8560262142083443769480) (lf 61030076833871) (lf 3539321))) (node (node (node (lf 188423) (lf 13422362641) (lf 188423) (lf 188423)) (lf 12819226795) (lf 22817710148) (lf 3195139)) (node (node (lf 1269907) (lf 126458199326806) (lf 1269907) (lf 1269907)) (lf 68723570860061) (lf 6376087639) (lf 3260715)) (node (lf 10478020867438799962132) (lf 5704851525) (lf 15638249672) (lf 3539291)) (node (lf 56628003282983) (lf 129207314800843) (lf 1144045712428351662) (lf 3539327))) (node (node (node (lf 630801) (lf 17046683665) (lf 630801) (lf 630801)) (lf 3959840787) (lf 1540282755446259734) (lf 3178765)) (node (node (lf 47830836387863) (lf 139653681234026) (lf 47830836387863) (lf 47830836387863)) (lf 8523341883) (lf 140202699612375) (lf 3277117)) (node (lf 2080595991) (lf 98531217785703672605851654) (lf 1941613) (lf 3408231)) (node (lf 10920724719606218129416) (lf 14832771277) (lf 25233924152) (lf 14362001413))) (node (node (node (lf 9961593105864873607174) (lf 14362001448) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 466985) (lf 1117012018962530504) (lf 3277077)) (node (lf 10330428896601853558792) (lf 139650795946142) (lf 843875) (lf 3211591)) (node (lf 1318945) (lf 1477220814650114056) (lf 139104127639725) (lf 3482023)) (node (lf 837765199746654370) (lf 7449862223) (lf 208915598770236) (lf 1105937)))) (node (node (node (node (lf 873787397950718084) (lf 16643981319) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 114912791167120) (lf 141304358756543)) (node (node (lf 1543675923) (lf 128656283091016) (lf 1543675923) (lf 1543675923)) (lf 103916399583387) (lf 999920078253801626) (lf 3211559)) (node (lf 102815008776339) (lf 1614019) (lf 1612345298024710182) (lf 3539285)) (node (lf 93469629776035) (lf 58829979623499) (lf 110621361574202983892762670) (lf 3391869))) (node (node (node (lf 1237127) (lf 14362001425) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 186922681532436) (lf 3293443)) (node (node (lf 46731190542357) (lf 139652339056726) (lf 46731190542357) (lf 46731190542357)) (lf 12685107373) (lf 6376054863) (lf 3440943)) (node (lf 10805813397) (lf 918844288368394372) (lf 61030076801099) (lf 3440993)) (node (lf 6912532515) (lf 1679437) (lf 7315529777) (lf 1089553))) (node (node (node (lf 9887797121271134814212) (lf 109961363914776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12349374612) (lf 14430036119) (lf 3293453)) (node (lf 5838659603) (lf 8523341871) (lf 140202699579551) (lf 3440961)) (node (lf 6375596055) (lf 127007486189767) (lf 7315742765) (lf 3539303)) (node (lf 58827831894059) (lf 15906611405) (lf 141303956185305) (lf 15435874309))) (node (node (node (lf 1302663) (lf 16643981352) (lf 1302663) (lf 1302663)) (lf 8120639529) (lf 1794139) (lf 3375385)) (node (lf 119309428007061) (lf 4094107681) (lf 7181492323) (lf 3408201)) (node (lf 2214830105) (lf 128106595147973) (lf 138554371571884) (lf 3391859)) (node (lf 3288703019) (lf 16040730831) (lf 141304224522429) (lf 327687))))) (node (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (lf 7315267629) (lf 16040714439) (lf 139104060407996)) (node (node (lf 1695919) (lf 117660227125306) (lf 1695919) (lf 1695919)) (lf 16711622809) (lf 190221619118106) (lf 3522841)) (node (lf 7969822190145161576584) (lf 1441184869865881632) (lf 7315677253) (lf 3162443)) (node (lf 1335331) (lf 128107668906181) (lf 7449960495) (lf 3252619))) (node (node (node (lf 565253) (lf 17046757502) (lf 565253) (lf 565253)) (lf 7449485359) (lf 1794263) (lf 140203706269886)) (node (node (lf 3422773267) (lf 119860995244116) (lf 3422773267) (lf 3422773267)) (lf 103366643761306) (lf 139103053717661) (lf 3424553)) (node (lf 981886983952621714) (lf 46734143692867) (lf 130857454854342) (lf 3490135)) (node (lf 10773096719422698307588) (lf 12175328519692063703115) (lf 140203773485231) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 15436226662) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 401453) (lf 990910679573102740) (lf 3482023)) (node (node (lf 10537345173) (lf 139652607492186) (lf 10537345173) (lf 10537345173)) (lf 16980091053) (lf 52232909938767) (lf 3473719)) (node (lf 14832607389) (lf 56629748359235) (lf 13355929156955920744490) (lf 3375461)) (node (lf 126455515504774) (lf 7315497029) (lf 202317522141232) (lf 1089576))) (node (node (node (lf 1679517) (lf 128653061865496) (lf 1679517) (lf 1679517)) (lf 3422871575) (lf 136903762043081) (lf 3260687)) (node (lf 7895918115861830975622) (lf 8523341855) (lf 1144036915261587614) (lf 3490115)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 893005) (lf 3285391)) (node (lf 102815948431523) (lf 6376005711) (lf 140754200363192) (lf 16644087928)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 90673421238059478307651620) (lf 663631) (lf 210015244632126)) (node (node (lf 270353) (lf 136351925076026) (lf 270353) (lf 270353)) (lf 94902964506261946789871642) (lf 122610379350171) (lf 3277083)) (node (lf 50029859659795) (lf 6644342851) (lf 195720318304292) (lf 3342667)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 8523735119) (lf 3449251))) (node (node (node (lf 1613957) (lf 1187880) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 1794195) (lf 17249042680)) (node (node (lf 1220755) (lf 138552693194836) (lf 1220755) (lf 1220755)) (lf 4094124061) (lf 1135028616763637916) (lf 3162411)) (node (lf 2214830101) (lf 5704818755) (lf 130857387475110) (lf 3440987)) (node (lf 2751782947) (lf 129206375243971) (lf 1144045712696983726) (lf 3441023))) (node (node (node (lf 900799099506311300) (lf 16644186232) (lf 900799099506311300) (lf 900799099506311300)) (lf 417827) (lf 188022797295638) (lf 3178761)) (node (node (lf 7822122132367603810436) (lf 139653412798566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 516155) (lf 69825364451359) (lf 3391803)) (node (lf 2214846487) (lf 56630687883331) (lf 1071986469458493610) (lf 3506533)) (node (lf 10920724719606218145828) (lf 14832738507) (lf 2039929) (lf 13422862408))) (node (node (node (lf 385041) (lf 12482723880) (lf 385041) (lf 385041)) (lf 1396146674166186006) (lf 119311307448473) (lf 3178773)) (node (lf 18143619768341) (lf 139650796044462) (lf 193520355377184) (lf 3293509)) (node (lf 14966579351) (lf 44535120453701) (lf 8389501005) (lf 3408241)) (node (lf 129204361715875) (lf 7449731147) (lf 25502392428) (lf 17046741118)))) (node (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 663625) (lf 1720444884026638398)) (node (node (lf 1319057) (lf 117661166649416) (lf 1319057) (lf 1319057)) (lf 11584834533905444192282) (lf 14967070923) (lf 3227941)) (node (lf 10404368998033204142098) (lf 11880144576919061954627) (lf 61029808136231) (lf 3424597)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 61030076833839) (lf 3187075))) (node (node (node (lf 319495) (lf 13422960712) (lf 319495) (lf 319495)) (lf 16040452267) (lf 22817710100) (lf 3219847)) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (lf 8389107757) (lf 6376087631) (lf 3309867)) (node (lf 10537361557) (lf 5704884293) (lf 16644907208) (lf 3318163)) (node (lf 6912548903) (lf 129207314768067) (lf 7449976913) (lf 1105925))) (node (node (node (lf 368645) (lf 17046839422) (lf 368645) (lf 368645)) (lf 12685090981) (lf 14564384967) (lf 3195149)) (node (node (lf 5838675991) (lf 138555109113976) (lf 5838675991) (lf 5838675991)) (lf 516143) (lf 140202699612367) (lf 3350935)) (node (lf 4228112411) (lf 118210990497987) (lf 893035) (lf 3424615)) (node (lf 1400875) (lf 15906513101) (lf 25233924152) (lf 14362386518))) (node (node (node (lf 1302673) (lf 14630469672) (lf 1302673) (lf 1302673)) (lf 466969) (lf 977398781112287384) (lf 3326229)) (node (lf 10330428900450345598984) (lf 4228358193) (lf 876643) (lf 3227975)) (node (lf 2214846489) (lf 1477224663142154248) (lf 138554371817676) (lf 3506545)) (node (lf 1053937981860438178) (lf 14027448523) (lf 208915598770236) (lf 1187975)))) (node (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 1761493) (lf 140203773386943)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (lf 105015911211163) (lf 139103053766869) (lf 3227943)) (node (lf 120409073901723) (lf 13624729795) (lf 1612349146650951718) (lf 3359063)) (node (lf 1351717) (lf 58829979639883) (lf 140203773485287) (lf 3416479))) (node (node (node (lf 1368199) (lf 14362484822) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 14832836821) (lf 3326211)) (node (node (lf 10182728842672787832836) (lf 126458467762266) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12685107357) (lf 8523604055) (lf 3457327)) (node (lf 12684894365) (lf 954873085387358340) (lf 61030076801067) (lf 3473761)) (node (lf 6912598055) (lf 5436448843) (lf 202317522370640) (lf 1187973))) (node (node (node (lf 1286289) (lf 116558433779736) (lf 1286289) (lf 1286289)) (lf 12617810068) (lf 999917878962077846) (lf 3326221)) (node (lf 5838725143) (lf 8523341855) (lf 1144036915530088654) (lf 3473729)) (node (lf 6375858207) (lf 127008023060679) (lf 8389501035) (lf 3359083)) (node (lf 58827831861283) (lf 8707854109071898132676) (lf 141303956185273) (lf 15436128358))) (node (node (node (lf 1433735) (lf 16912449576) (lf 1433735) (lf 1433735)) (lf 3825541145) (lf 52232909840411) (lf 3408153)) (node (lf 6789122479188201341064) (lf 11806195463340117327904) (lf 6913024067) (lf 3424585)) (node (lf 270365) (lf 119311039013063) (lf 1957999) (lf 3424627)) (node (lf 3020251173) (lf 13893198023) (lf 139104127525053) (lf 1105960))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 16040845519) (lf 2089087)) (node (node (lf 927837191354318982) (lf 119859250413626) (lf 927837191354318982) (lf 927837191354318982)) (lf 16644513944) (lf 1558297154224209946) (lf 3162395)) (node (lf 7969822190145161560200) (lf 1597507) (lf 6644342821) (lf 3195211)) (node (lf 2617548835) (lf 128106595131529) (lf 8523735143) (lf 3375481))) (node (node (node (lf 1122437) (lf 10200743953) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 1761475) (lf 141304359002361)) (node (node (lf 10109040946669330530323) (lf 126458065109076) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 104466155389082) (lf 1135028616763703500) (lf 3457321)) (node (lf 1286173) (lf 4899512387) (lf 130857454854310) (lf 3539287)) (node (lf 11611185315) (lf 120410416455883) (lf 140203773452495) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 15704342545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 401449) (lf 1761367) (lf 3514795)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 16980091037) (lf 69825364451415) (lf 3506487)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 131407546245291) (lf 3391845)) (node (lf 26940786663461) (lf 12249124497688531386436) (lf 202317387923504) (lf 12482723845))) (node (node (node (lf 1679533) (lf 136349643374616) (lf 1679533) (lf 1679533)) (lf 4228177943) (lf 119311441666201) (lf 3293455)) (node (lf 963853893275631750) (lf 140200551866543) (lf 6376005665) (lf 3178821)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 892973) (lf 3309935)) (node (lf 129204227498147) (lf 7449747535) (lf 140754200232120) (lf 16912449541)))) (node (node (node (node (lf 1204359) (lf 14630469639) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 5436448841) (lf 210015244501054)) (node (node (lf 401425) (lf 138550948364346) (lf 401425) (lf 401425)) (lf 11584834534455804051498) (lf 14832853195) (lf 3490077)) (node (lf 50031738740763) (lf 5033746499) (lf 195719646969892) (lf 3391821)) (node (lf 3422871587) (lf 8560226109437932765320) (lf 8523735087) (lf 3473785))) (node (node (node (lf 1105927) (lf 12482723857) (lf 1105927) (lf 1105927)) (lf 91277957943850287122169894) (lf 981902380739608722) (lf 3162371)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 8389107771) (lf 1135028616360984732) (lf 3195179)) (node (lf 4093911069) (lf 46734412161093) (lf 136904835915977) (lf 3473755)) (node (lf 56627600613411) (lf 129207314784459) (lf 1076488969238724782) (lf 3473791))) (node (node (node (lf 237585) (lf 16912449553) (lf 237585) (lf 237585)) (lf 417811) (lf 188022327394326) (lf 3211529)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 4228341807) (lf 69825364418639) (lf 3440955)) (node (lf 4228128799) (lf 56630687948871) (lf 129758144315562) (lf 3539301)) (node (lf 10920724715757726105608) (lf 15906480331) (lf 3080313) (lf 14227767301))) (node (node (node (lf 647185) (lf 13422362664) (lf 647185) (lf 647185)) (lf 1396149973103722518) (lf 136903762026649) (lf 3195157)) (node (lf 31337759301653) (lf 139650796044446) (lf 193520355377184) (lf 3342661)) (node (lf 14966841503) (lf 1477224663142154308) (lf 8389500973) (lf 3441009)) (node (lf 129205167055019) (lf 6375989319) (lf 208915598770236) (lf 139271)))) (node (node (node (node (lf 1597587) (lf 15704342535) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 114912858317001) (lf 141304358887647)) (node (node (lf 1450129) (lf 119860189937736) (lf 1450129) (lf 1450129)) (lf 105016045559979) (lf 14967070875) (lf 3309861)) (node (lf 102815008792731) (lf 13356277955) (lf 1612349146651181126) (lf 3473749)) (node (lf 11476967587) (lf 1663051) (lf 69826438291535) (lf 3219847))) (node (node (node (lf 581639) (lf 14227767313) (lf 581639) (lf 581639)) (lf 12819226791) (lf 186922681532436) (lf 3227907)) (node (node (lf 46730922074131) (lf 136353804124246) (lf 46730922074131) (lf 46730922074131)) (lf 8389107741) (lf 8523604059) (lf 3391789)) (node (lf 12684861595) (lf 97926090784102505085681668) (lf 1925227) (lf 3375457)) (node (lf 3154436131) (lf 981897982156300482) (lf 7449976881) (lf 1089543))) (node (node (node (lf 368669) (lf 10200875032) (lf 368669) (lf 368669)) (lf 12617973924) (lf 122610110881991) (lf 3244301)) (node (node (lf 2080563219) (lf 139654620758136) (lf 2080563219) (lf 2080563219)) (lf 516127) (lf 140202699612319) (lf 3375425)) (node (lf 6375596059) (lf 127007083520195) (lf 8389501035) (lf 3457383)) (node (lf 32438747504683) (lf 14832738501) (lf 25233924152) (lf 14630469637))) (node (node (node (lf 1433745) (lf 15435874344) (lf 1433745) (lf 1433745)) (lf 991289) (lf 1117012018962530456) (lf 3162391)) (node (lf 10330428900450345582600) (lf 4228358177) (lf 811075) (lf 3293511)) (node (lf 2214846489) (lf 1477224663142137864) (lf 138554371817644) (lf 3539313)) (node (lf 1053944579064430763) (lf 14027448519) (lf 141304224653533) (lf 10200743943)))) (node (node (node (node (lf 73733) (lf 16912449543) (lf 73733) (lf 73733)) (lf 3288719403) (lf 1794261) (lf 140754603065566)) (node (node (lf 3422724115) (lf 138551887888456) (lf 3422724115) (lf 3422724115)) (lf 104466222637226) (lf 139103053766861) (lf 3309863)) (node (lf 120409073868947) (lf 1630403) (lf 131407277777095) (lf 3408215)) (node (lf 2751766563) (lf 58829979607107) (lf 131407411994831) (lf 3441021))) (node (node (node (lf 1630343) (lf 14630469649) (lf 1630343) (lf 1630343)) (lf 3288719401) (lf 14564368533) (lf 3350935)) (node (node (lf 10182981046450943836164) (lf 128657491050586) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16980091067) (lf 6376054815) (lf 3359031)) (node (lf 14832378013) (lf 954875284410613892) (lf 13355938164705535475786) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 5167996997) (lf 202317522370608) (lf 10200743941))) (node (node (node (lf 1417361) (lf 117657945423896) (lf 1417361) (lf 1417361)) (lf 3825623079) (lf 119311441764553) (lf 3162383)) (node (lf 84023517438318590189256710) (lf 8523341883) (lf 1004422578034032798) (lf 3506497)) (node (lf 10805829783) (lf 127007486173379) (lf 7315742797) (lf 3391851)) (node (lf 10994520702001000833058) (lf 1695823) (lf 141303956054201) (lf 15704342533))) (node (node (node (lf 1695879) (lf 17046683688) (lf 1695879) (lf 1695879)) (lf 8120639529) (lf 190221820584010) (lf 3424537)) (node (lf 7969714099905612644488) (lf 1441185969646010416) (lf 6913024035) (lf 3457353)) (node (lf 270361) (lf 128107132035271) (lf 7449960551) (lf 3473779)) (node (lf 4094009387) (lf 14966972619) (lf 140754468831452) (lf 12482723847))))) (node (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 8781650092566125297862) (lf 69826438225983)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 14967087323) (lf 3195163)) (node (lf 1269787) (lf 4765294659) (lf 7315431461) (lf 3244363)) (node (lf 2885984291) (lf 128107132035209) (lf 7449927759) (lf 3408249))) (node (node (node (lf 1220741) (lf 10201735192) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 1761427) (lf 17249059068)) (node (node (lf 10134659219) (lf 128657088397396) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 995415378645057692) (lf 3506473)) (node (lf 1946378261) (lf 46734412128323) (lf 127558852591782) (lf 3359067)) (node (lf 94569074278532) (lf 129206509478091) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 15704662122) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879678096) (lf 52232641372183) (lf 3547567)) (node (node (lf 14295441557) (lf 136354877866086) (lf 14295441557) (lf 14295441557)) (lf 1135011022429847708) (lf 52232909938719) (lf 3522871)) (node (lf 1302559) (lf 56630687899719) (lf 130857723322570) (lf 3424613)) (node (lf 22542605918217) (lf 14027432139) (lf 811059) (lf 12483338298))) (node (node (node (lf 918828892453732484) (lf 138548666662936) (lf 918828892453732484) (lf 918828892453732484)) (lf 1396149973103820838) (lf 136903762043033) (lf 3326223)) (node (lf 963857191810515078) (lf 140200551866527) (lf 23623090256) (lf 3195205)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 8389501005) (lf 3342703)) (node (lf 129205167038635) (lf 5302214727) (lf 136904768684216) (lf 16912523388)))) (node (node (node (node (lf 1335431) (lf 14630838362) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 5436448841) (lf 1720444884026638398)) (node (node (lf 663569) (lf 139650460008506) (lf 663569) (lf 663569)) (lf 11584834534455804051482) (lf 14832853147) (lf 3178789)) (node (lf 50031738707987) (lf 6644359235) (lf 195720318058532) (lf 3375445)) (node (lf 3422904355) (lf 8560262138234951729288) (lf 69826438324327) (lf 3506553))) (node (node (node (lf 73735) (lf 12483436602) (lf 73735) (lf 73735)) (lf 11745452199) (lf 1744981) (lf 3187075)) (node (node (lf 1237139) (lf 119861129461846) (lf 1237139) (lf 1237139)) (lf 68723570860077) (lf 1826911) (lf 3244331)) (node (lf 4093878293) (lf 5167980613) (lf 16644907238) (lf 3490139)) (node (lf 3154452519) (lf 129206509461699) (lf 1144045712696787118) (lf 3506559))) (node (node (node (lf 368657) (lf 16912621692) (lf 368657) (lf 368657)) (lf 3959840803) (lf 1540282755446259734) (lf 3227913)) (node (node (lf 2080579607) (lf 138554169589866) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 122610245099727) (lf 3522875)) (node (lf 6375612447) (lf 98530627489893313900199942) (lf 130857655943338) (lf 3359079)) (node (lf 10920724719606218145800) (lf 14027432133) (lf 25233924152) (lf 14228168788))) (node (node (node (lf 647199) (lf 14227767336) (lf 647199) (lf 647199)) (lf 1515577) (lf 136903761928345) (lf 3227925)) (node (lf 10330428900450345598996) (lf 1144019321196232862) (lf 23622975520) (lf 3162439)) (node (lf 8191210140627843104918) (lf 12101424440460528091144) (lf 139104127639757) (lf 3457393)) (node (lf 129205167022243) (lf 7449731143) (lf 25502392380) (lf 1187847)))) (node (node (node (node (lf 1597603) (lf 15704580202) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 114912791199888) (lf 141304358887615)) (node (node (lf 1712273) (lf 126457259802696) (lf 1712273) (lf 1712273)) (lf 105016045559963) (lf 14698504347) (lf 3326245)) (node (lf 120409073885339) (lf 13624713411) (lf 1612349146651181094) (lf 3490133)) (node (lf 11476983971) (lf 50033081294923) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 1122439) (lf 14228267092) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 186922681532436) (lf 3260675)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 11658900734477227884572) (lf 6376087583) (lf 3457325)) (node (lf 14832345243) (lf 117111747322053) (lf 59930565173291) (lf 3408225)) (node (lf 56628003266595) (lf 1053955576194228418) (lf 7449747505) (lf 1187845))) (node (node (node (lf 630829) (lf 102264782405656) (lf 630829) (lf 630829)) (lf 12617973908) (lf 14967038151) (lf 3260685)) (node (node (lf 47830836371475) (lf 139654889193596) (lf 47830836371475) (lf 47830836371475)) (lf 1040447) (lf 140202699579599) (lf 3408193)) (node (lf 4228112407) (lf 118211393167559) (lf 7315742797) (lf 3506535)) (node (lf 58827831877675) (lf 15906480325) (lf 25233924152) (lf 14630821978))) (node (node (node (lf 1695889) (lf 15704342568) (lf 1695889) (lf 1695889)) (lf 3825541145) (lf 1117012018962432152) (lf 3227927)) (node (lf 101715094446217) (lf 4228259873) (lf 811043) (lf 3342663)) (node (lf 270367) (lf 119310502125765) (lf 130307833036972) (lf 3359091)) (node (lf 1417261) (lf 14966989007) (lf 141304224653501) (lf 10201653272)))) (node (node (node (node (lf 172037) (lf 16912539772) (lf 172037) (lf 172037)) (lf 3288719399) (lf 1745091) (lf 140754603065534)) (node (node (lf 1812127763) (lf 139651399532616) (lf 1812127763) (lf 1812127763)) (lf 104466222637210) (lf 139103053766813) (lf 3375401)) (node (lf 837756402579759250) (lf 1663171) (lf 131407277777063) (lf 3424599)) (node (lf 3020202019) (lf 12175256455500821782594) (lf 131407411994799) (lf 3473789))) (node (node (node (lf 1122313) (lf 14630920282) (lf 1122313) (lf 1122313)) (lf 401455) (lf 14832803989) (lf 3416479)) (node (node (lf 10268876947) (lf 136354072559706) (lf 10268876947) (lf 10268876947)) (lf 139100906021037) (lf 8523604047) (lf 3408183)) (node (lf 12684861589) (lf 1630279) (lf 13355938164705535475754) (lf 3514795)) (node (lf 127005338427555) (lf 5436448837) (lf 1657385143260282928) (lf 10201636888))) (node (node (node (lf 1679505) (lf 119856968712216) (lf 1679505) (lf 1679505)) (lf 4228276263) (lf 136903762043093) (lf 3211535)) (node (lf 118208171548823) (lf 69823216705583) (lf 1144036915530088606) (lf 3522881)) (node (lf 12819112095) (lf 127008023044291) (lf 7315742765) (lf 3441003)) (node (lf 10994736874783114616866) (lf 5436465227) (lf 136904835801273) (lf 15704563818))) (node (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 8120639513) (lf 1558297154224209946) (lf 3473689)) (node (lf 7969822190145161576596) (lf 1441185969646010400) (lf 7181459523) (lf 3490121)) (node (lf 88521290514576) (lf 128107668906183) (lf 8523735147) (lf 3506547)) (node (lf 3288703013) (lf 16040714443) (lf 140754468831420) (lf 12483354682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x96246cc26f04a9 0x9d42ea48db818e 0x237618b85468bab 0x173c3bb87a70f09) (w 0x19043ce48df8b92 0x1c2471c5eb11c3 0x1e5432f48e58cbe 0x239e00280710c62)) (q (w 0x182a474c1b90376 0x15bc03348eb85ba 0x1d3c28a48ed8ae2 0x19243c285cc91df) (w 0x23ce3d386bc91e3 0x174c13388f58f0a 0x18b43c9865091ef 0x1247cc00500b2))) (q (q (w 0x15f428b462d8c5a 0x164319865291f7 0x19a32fc65f0ca7 0x15242a78219079a) (w 0x23fe16088ec91fb 0x62480c49d00cd 0x23ba481c42b0852 0x192438748ef8c92)) (q (w 0x18fc3888432920b 0x2416482871a920f 0x9a2484c1b304cd 0x190c3a4490b81a6) (w 0x188a487c509121b 0x10ca488c2e709b2 0x1dc43aa49138166 0x145c48bc6c3122b)))) (q (q (q (w 0x364474491984ce 0x1e6c3c3491b81b6 0xf342fe491d8e8a 0x1d3c3d3869e923f) (w 0x7a415249218396 0x249611c80849247 0x1e5c3adc7a70eb5 0x13cc2ad853c924f)) (q (w 0x13cc2a9853e9253 0x24b60f7854e9257 0x24be2d384030109 0x772492c4031249) (w 0x13d40024931843a 0x247a319c6330c62 0xf642a6491f8796 0x24ce0a184ab0796))) (q (q (w 0x1d3a49ac4f10a15 0x1d8c35849378f4e 0x14b429346b18d16 0x112249dc35b1273) (w 0x1bca49ec4c3069a 0x24fe33086f38f06 0x1c7c4a0c78b0f55 0x11241f885149287)) (q (w 0x1e342eb4945869a 0x191437f49478c86 0x1a924a4c6a70dff 0x175a4a3c1d1128e) (w 0x1924364494b8f0a 0x1a6e3c1869a8d93 0x1db24a6c4f10a19 0x25463c4894f8f16))))) (q (q (q (q (w 0x1e924a9c9370f09 0x255e3c289558f4e 0x1be44acc79b0e21 0x1d243b8871492b7) (w 0x17224afc43512bb 0x258632487778eee 0x17424b1c6450e2d 0x1e1c2e8496592ae)) (q (w 0x14924b3c7110c7e 0x12d430649698af6 0x25b631f875092d7 0x25be011801f0869) (w 0x25c631f87990bdd 0x1e1c4b9c79b0f31 0x7360e687c092eb 0x17ba352c6430d49))) (q (q (w 0x1da42de4977855a 0xa7a4bcc7a50c92 0x255c306497b857a 0x158449a497d8ba2) (w 0x1a1e3ca868692ff 0x260630683f10c15 0x173a4c1c1b30fb1 0x261636c86410f12)) (q (w 0x261e3c4878b0db1 0x1e22342c7930d09 0x1e9c36a49898c82 0x2504305498b8d7a) (w 0x263e39f8680931b 0x1be44c8c79b0e89 0x265620983749327 0x7324cbc023003a)))) (q (q (q (w 0x18220e6c021003a 0x19143d0499987ca 0x1ce238bc7170bde 0x8d4042499b8c82) (w 0x267e4aa8734933b 0x148a478c8f10f49 0x169430e49a186b6 0x1a824d2c4d71347)) (q (w 0x12ec30649a79322 0x26ae1a384489353 0x26b627885850a2d 0x14524d7c4f10a31) (w 0x26ce2c289b189e2 0x1c4a4dac4b109d1 0x9ec3e049b791c2 0x8c010894c9373))) (q (q (w 0x26f64aa87429377 0x1822351c78b0d45 0x191c35449bf8b2a 0x269e4d389ba8d53) (w 0x1f524e0c41b0fa1 0x1c4421c49c38846 0x5f407a867b0c7e 0x1f34011801f003a)) (q (w 0x15842f549c19382 0x19044e3c79d138b 0x1be44cb49c98e26 0x1c443cd8736932f) (w 0x264e4c983749397 0x27024e6c9bb0fb1 0x1d244dd49b99372 0x273e25884809383)))))) (q (q (q (q (q (w 0x13b24dcc0d31371 0x16dc27649d18826 0x18f433349d38602 0x12d44e1463d80e2) (w 0x26661f189988ccf 0x14524e1c5610bd9 0x275e27c89d5868e 0x14b40e689a70fb1)) (q (w 0x1e94333860c839b 0x9140e8869f0c92 0x8400e82d70f82 0x9140e846678fa2) (w 0x1f344e4896e934f 0x1fa4312841b0fca 0xa0c23385e50cce 0x199e3e889b90f7a))) (q (q (w 0x1cdc1b7844709cd 0x104c388863f0df2 0x11bc3e687c912de 0x8c00e85e708da) (w 0xdbe4dc87bd0506 0x12c29689830399 0x25bc3e680c70202 0x744350863f0e22)) (q (w 0x7400d87c1048a 0x3343db87b30042 0x17644dc87bd0506 0x265a0e6c66706de) (w 0x1f244b787110c7e 0x1794236846f0f9a 0x26e43de8283039a 0xdbe3d3871a839b)))) (q (q (q (w 0x25bc38a86431381 0x260e3c5871e8ccf 0x26a44cbc9430891 0xb5c30649c18976) (w 0x7360e687e093b3 0x1f024edc4bb13b1 0x14b44e649dd84e2 0x7364ee81cc939b)) (q (w 0x1e5a4eec4670bcd 0x27862f589df92aa 0x278e324871b0891 0x1c5432187490a19) (w 0x279e14185e293cb 0x251a4f4c2830bc9 0x251e010801d048a 0x1f024f5c2d70c15))) (q (q (w 0x1e1a4a3c1cd128e 0xb744d449ed92b2 0x27c619f852a93df 0x1f024f9c1a90a55) (w 0x1dc437e49f584fa 0x27de478860c8dfb 0x27e631f87870b99 0x251a4fdc4350e22)) (q (w 0x17324a3c1cd13ea 0xd6429149f5923a 0x240624f890093fb 0x149a1eac3d50679) (w 0xf2419e49ff837e 0x1e4c3814a01862e 0x183e168860e8e07 0x43c1ce839911f1))))) (q (q (q (q (w 0x76c240847d0212 0x25742184a0383ae 0x281e1988509140b 0x1e62504c38d1065) (w 0x238c3a34a0b93f2 0xcc4507c509141b 0x284e4b184329423 0x284c3c74a158f42)) (q (w 0x285e2ad85ea9427 0x1422316c62f0c59 0x8940ee462f92be 0x257e1988508844b) (w 0x1e2250cc2811055 0x194402c4a1b91c6 0x28762a9895e8ca3 0x20ea50fc17d01dd))) (q (q (w 0x236c4134a218836 0x289620e88369447 0x289e0bb82d50601 0x104c2dd88ef0ed1) (w 0x126c26e48ef868e 0x8140ff83029453 0x14f411285429457 0x34c22642258612)) (q (w 0x28b619f844c8a87 0x17b44274a2f871a 0x8140ff82fc9463 0x197e32f80709467) (w 0x1422318c7950c61 0x28de2798a358aa6 0x1b0251cc57b0a45 0x11ca51dc267131a)))) (q (q (q (w 0x20da51ec33f071a 0x118c22f88330662 0x253e4a7867c947f 0x34c12280f30b8a) (w 0x17f44274a4184de 0x291615382549487 0x5f45204a478bda 0x20bc12485c89483)) (q (w 0x9544278a49857a 0x13cc2098a41148e 0x1e643bc819b108e 0x10451f883b0a0e) (w 0xcc441b846d104e 0x2e447c4a419056 0x1fbc3db8087016a 0x2442ef8a2e948f))) (q (q (w 0x291c2194a2f812e 0x20dc41383330656 0x2904419846908de 0x20ac0ce81a10e22) (w 0x292e2ad85ec9483 0x28dc4234a4d909e 0x29460598258949f 0x1e9c33c4a53886a)) (q (w 0x290452746bd8d7a 0x72407a4a418e8a 0x191436c86810606 0x175c3c4878f0c82) (w 0x1422340c28102fa 0x1576279855d0666 0x1a061538a510d01 0x2904425819b04aa))))))) (q (q (q (q (q (q (w 0xcc45294a4f9056 0x11942308833106e 0x1c440cd8a4f104e 0x20cc4af8836949f) (w 0x146252ac46508c2 0xa145274a578366 0x1dda527ca411076 0x141c21847778492)) (q (w 0x293c2308a55106e 0x1c4442384f31076 0x292412d44618e8a 0xa9c5184a4981f2) (w 0x2cc12c825b1492 0x11d421884330a0e 0x13cc41b84450336 0x1e643bc8711108e))) (q (q (w 0x212a230ca4108c2 0x236c4138a410d02 0x1a060cd882b08c2 0x236e06982cb04d1) (w 0x1a060cd868104a9 0x66c12d843d08c1 0x28c6063825a88c3 0x13cc526819b1491)) (q (w 0x9141814a49854e 0x190436c817d149b 0xa9c13785d30f12 0x1a042308a49104e) (w 0x1e644158a411096 0x145a230c8470ef2 0x27e423046818b1e 0x290620985c493f3)))) (q (q (q (w 0x1d1a524c4130b75 0x293e2f888e191c2 0x9a252ac1c50b79 0x1044ca4a598492) (w 0x1be42318a3f1066 0x212c14188271056 0x2656230863f13f2 0x213c28488e11495)) (q (w 0x154c27982a7057a 0x290441948e1908e 0x23841908a2f048a 0x34c50f80b304b6) (w 0x19ec0cd89951076 0x154c137876b0e3a 0x18fc14188271056 0x27e4425884708c2))) (q (q (w 0xdc419f852691c3 0x210c2318a3f1066 0x6a40e381b31076 0x924134826701a6) (w 0x209c470882f0596 0x9bc2ef82831056 0x118431f86f90d7e 0x209a470c9f91096)) (q (w 0x66c12c499582fa 0x296e13d80f4945f 0x20cc413817d0082 0x287a52ec46308ce) (w 0x20ec13d8a5f81a6 0x20ac51780b314ba 0x190c3a48a3494bb 0x20cc19884350e2a))))) (q (q (q (q (w 0x209c236846f106e 0x13cc51780b314ba 0x26de4db85f0945f 0x27e442588e1145d) (w 0x211c230863f0cf6 0x19ee4db843288c3 0x142a470c4bb0c11 0x23824dbc6410e8e)) (q (w 0x1d0c2854a2f8afe 0x1b7a51ac7a50c92 0x9fc2e946478c8e 0x29860be82fe94bb) (w 0x10cc41b4a6385a2 0x299e168896a94cb 0x183a534c4f30a15 0x5f44e84a6b933e))) (q (q (w 0x15fc51a860894db 0x29c64fa850a94df 0x11844278a0d0a15 0x10ca539c84709e6) (w 0x17aa53ac6410e26 0x284c2e64a15942a 0x29de2bd861c9427 0x29be279855314dd)) (q (w 0x47a53cc33f0719 0x15fc3044a7b8856 0x29fe2bd851494fb 0x1d2432187150865) (w 0x213c2ad8a729503 0x16b4243861c94e7 0x129c19888330a5a 0x17c02d842f0862)))) (q (q (q (w 0x1c542ec807700ea 0x139a541c7490c86 0x2a1e2098a858962 0x11a424d8833107e) (w 0x18fc39b8a83106e 0x17c2bb85fd0e8a 0x10c2541c5d900ba 0x154c2854a898662)) (q (w 0x211c2798a831517 0x29cc4234a8388c2 0x12ec5374a739506 0x211c539885314df) (w 0x11845374a7388c2 0x16f2537c853108e 0x2a364158a83848a 0x1cc547c2bd05d1))) (q (q (w 0xe444194a9180ea 0x2a56069844a9527 0x1cc02d80b10241 0x2a660598256952f) (w 0x1e124b3c9670865 0x121c2534a9b86de 0x13a2243c05f00b6 0x1cd42744a9d82fa)) (q (w 0x5f4225871b0c92 0x9140e74a9f81a6 0x2a8e15385ee9543 0x13a44cdc99b0f11) (w 0x259a552c17d0ba2 0x2aa61378aa78166 0x241622489050861 0x2a62555c3470662)))))) (q (q (q (q (q (w 0x1e6c3bc4a99854e 0x1cfc3624aad8e3a 0x19143b94aaf8e46 0x6e428b46459482) (w 0x258c2184ab189e2 0x1e2c3a94ab38f5e 0x1b0255bc7ab156b 0x2ae63d586c18f16)) (q (w 0x172428b896d0ef1 0x104c273496d8366 0x2af60d985169577 0x2b064158abf89e2) (w 0x2b0e1418a9d104d 0xd6c29684630721 0x1732562c0970122 0x1c2563cabb1336))) (q (q (w 0x142249fc34f127e 0x192446e87430aa2 0xc84560874f067a 0x24402f87bb0716) (w 0x1eac3044ac9812e 0x1822320c7530c82 0xa7c4174acb8b0a 0x2b3e4788608959b)) (q (w 0x129a568c46713d1 0xc841c54ad38846 0x2b5e20d848695ab 0x13a256cc0c70509) (w 0x31c08242f585ea 0x2b76351873895b7 0xb242de857b0c3d 0x1916322873c95bf)))) (q (q (q (w 0x1dbc321873b09cd 0x2b8606380fc8c87 0x2b8e2be84f90a29 0x17bc572c9730e6d) (w 0x2ba635481d095cf 0x2b32575c9df0bdd 0x2bb62f782a7055a 0x1e9432487971389)) (q (w 0x2bbe3d387688c93 0x171c28b4af18f4a 0x2bd649b879695e7 0x286a52bc4f114ad) (w 0x2bde2e78a1b8ac2 0x2b5c03b807309c5 0x1dc0398a2895f3 0x17aa514cad7090e))) (q (q (w 0x1cd257dc63f0f32 0x1e645764afd86de 0x27144274aed8c7e 0x12aa580ca2915ff) (w 0x2c02581c05f00b6 0x3342254b019416 0x209c23489e8960b 0x13a4209817d1066)) (q (w 0x1e6431f873709ce 0x2c044258487095e 0x18fe514884f138a 0x209c234828315b5) (w 0x13a4209817d1066 0x1e66049809109ce 0x244141846d15b5 0x2bb439b4adb8126))))) (q (q (q (q (w 0x1374245884f0f32 0x1dc039863f0c32 0x28a457c8ad7095e 0x121e2438b011096) (w 0x17ca245c5610a11 0x249c29f463f92ea 0x25d61c588328f33 0x17c02d841d0959)) (q (w 0x12ae02f805b0956 0x175a514c73f0e79 0x267c274499b9336 0x2bb639c8a9c95af) (w 0x104c57cc17d09dd 0x1dc43aa85149603 0xd1c583c4490e42 0x266e4cd8aba9613))) (q (q (w 0x16c02f843b094d 0x2c2e1a3844c8877 0x1c2586ca1b0b99 0x246c13346618cc2) (w 0x27e45344b0f84d2 0x10b24fcc8470aa6 0x9a2216c013002e 0x154c5344b11955e)) (q (w 0x2c4e2cd884708c2 0x210c58ac3471361 0x2c4e30e857b1626 0x27b62e689ed0861) (w 0x18942ff8a910c41 0x2c663b8876e962f 0xa7a58dc33f0891 0xb24168882f152e)))) (q (q (q (w 0xb241688acc952f 0x9ec0d38a22959b 0x14b41b1882b002e 0x1eec3f980770bce) (w 0x26ca511c26f00ba 0x288c42185850c82 0x9ec4134641867e 0xe2c22081051056)) (q (w 0x9bc04b80930122 0x26a40838acc9447 0x1cfc39487af0902 0x1cf639b873d0f36) (w 0x288c419841309ce 0x10ec20d883b0c82 0x189442984b50bf2 0x1cf2320cb03107e))) (q (q (w 0x2a5c4d4473d896a 0x176c08289949447 0x110441582450602 0x24c048838b0722) (w 0x2aec4198b1b012e 0x1b542408107159a 0x1e6c3d3871f0e52 0x1eac3d487a50f16)) (q (w 0x17e421d873d1446 0x20fc3128853096a 0x190651086411606 0x1cf63d387a513b1) (w 0x20ac1228a410ed2 0x26562f0852d1066 0x2a32511c2451055 0x1eb4566c7710ede)))))))) (q (q (q (q (q (q (q (w 0x265442185850c1a 0x12d42ff8551152e 0x1d042744995907e 0xbf236fc6df0dc2) (w 0x1794511c26f1446 0x27643d287a70daa 0x12d44ca82a705ae 0x25043bd4995907e)) (q (w 0x13c42c285c90c12 0x190421d89949283 0x2c6436d49959606 0xa9c51185bb152f) (w 0x15dc20985530bfe 0x14b42cd8833108e 0x15ec164805d00be 0x2b063a98ac09447))) (q (q (w 0x2b043c5876d1505 0x2c5a560c8431056 0x288c2bd8ac10aa2 0x187431085e50bc2) (w 0x121c320899510a6 0x1c82320cb030876 0x3345704995922a 0x2bb438d88270896)) (q (w 0x1e243c2878b0f4e 0x24c04884b10b9a 0x1904425883f0876 0x16c02f84a71442) (w 0x104c198836c8877 0x288e19884388c83 0x1872570c59b0c39 0x26cc42984f114fe)))) (q (q (q (w 0x2bb62b085ba94ff 0x20ea363c6e10d8d 0x2c5e21d8b038846 0x1bea58ec12d09d1) (w 0x91418046fb8f16 0x2c863c5867c963f 0xaf4174862114dd 0x15dc2ff807500e6)) (q (w 0x2c5c243805d00be 0x182419f899694df 0x16bc25d857f0a46 0x1dc537862510a6) (w 0x2c5c539884700ea 0x1cfc3d7860894df 0x1e2c3a34a738e46 0x29be53784aa9647))) (q (q (w 0x112455d833f1525 0x1e2c3d3871f0e6a 0x12ec30487ab0f4a 0x178431288530afe) (w 0x12ac58b80970122 0x2892537c84714de 0x1e2c3a385090662 0x213c21d85eb0f3a)) (q (w 0x20da512c55309e6 0x154c512849b140e 0x29bc296883309e6 0x2aea512c43b108e) (w 0x2b82537c8530976 0x1cdc5378a938c4a 0xcc421887110f36 0x10ec243849b106e))))) (q (q (q (q (w 0x14b44198a25162e 0x2c9657d876a94df 0x29bc2554b278b76 0x10c4471871294df) (w 0x1c4a594c33111c7 0x15845944b2b8f16 0x15342fd82a29653 0xcfc50445fb83de)) (q (w 0x1c7c39a84491576 0x1eac3d2878b0f4e 0x12ec4f780970122 0xcf458b8a6f10a6) (w 0x20bc24d805f0852 0x240c246848f0bf6 0x10ec25587bb0fe6 0x121c2558a93144a))) (q (q (w 0x187442945fb944a 0x25d2481c57b0b0a 0x25c048833f068e 0x282612285c492eb) (w 0x189430e4a258aa2 0x33407d882694df 0x13a456180b301d6 0x1c7c39a84330896)) (q (w 0x1e943c587a70e26 0x1c4e04980910f56 0x214c25d85850c12 0x12ac21d849b106e) (w 0x1e9658b85fb1086 0xbfc549c27b1055 0x18945894ac382fa 0x189453f4b2d8e8e)))) (q (q (q (w 0x121c2fd88430956 0x291c2b2850a94ff 0x145c07981ad038e 0x13c4199827b143e) (w 0x29fc1a584471056 0x209c0be867d0e8e 0x240c596883308de 0x126c41b87a50c4a)) (q (w 0x121c58b85fb1086 0x20dc218843b0956 0x71e21d84ab0936 0x209c2ef8a991585) (w 0xc84419846f071a 0x10c4219833f068e 0x24436c84f10a2a 0x66c49a467d812e))) (q (q (w 0x11bc54a88268e8f 0x71c22483471066 0x20dc33e878b0e3e 0x210c4818b170936) (w 0x121c31082c90bf6 0x10ec25587a50c4a 0x17fc2a88a8c838f 0x11bc4138ac3054e)) (q (w 0x1d24589867d9066 0x1e6c3b886d70ed6 0x2c5c0e387110e2a 0xb242fd88431206) (w 0x1e9431284870c42 0xcc433e41c78956 0x1c443b486d50862 0x1d443a7879b0f4e)))))) (q (q (q (q (q (w 0x240c24d8837038e 0x188416485fb1086 0x1e94312843b090e 0x256c21841c78956) (w 0x104c1a3833106da 0x17fc2a88ac08cfb 0x189431089031522 0x2b24423471f9086)) (q (w 0x1c4c419833f14fa 0x12ec2c28aab160e 0x1dc38f88530b62 0x126c41b848700ea) (w 0x71c58b843b0956 0x71e2fd884309e2 0x20cc1c5842906cd 0x1dc4f683210662))) (q (q (w 0x111404b80910fe6 0x33422644ab8a22 0x12ae25588368bf7 0x2ea389c9e50861) (w 0x14ba38fc7950cda 0x25c190838d0a22 0x11c419f89ed0122 0x111441b884b0956)) (q (w 0x2c5c0e3843b0936 0x146448d844c88e3 0x1e9c3aa871b128a 0x1e343c2832b0ee2) (w 0x13c423885cd13da 0x212c3f780870f6e 0x10ec24d8837038e 0x12342a34471962e)))) (q (q (q (w 0x27e42cd861d0bea 0x10ec0e3884b090e 0xd4438f86f08957 0x13a404c83e10256) (w 0x1edc224844b09ce 0x17ea38fc0e90fde 0x12ac1c580fd067e 0x2cc38f84bb10a6)) (q (w 0x1c4439c871b0866 0x1e2c3d388330e8a 0xc84198832b0f36 0x27b43c387890f0a) (w 0x25c04980910b9a 0x126c41b81c71096 0x12ae4218b170876 0x214c31182c9163d))) (q (q (w 0x20ac07580ed0976 0x1474219844d0892 0x1c4436c871b067e 0x1e9c419838b0726) (w 0x209c23a879b0f16 0x1e243c283210662 0x17344f684ab0f0e 0x20dc22280970122)) (q (w 0x10ec4218b170936 0x11c424381c71096 0x10ee315861c81db 0x11c62e48aad0891) (w 0x1972243c90f0ef9 0x13cc46244ab8f26 0xc7c1db45fb89e2 0x206c042465d8932))))) (q (q (q (q (w 0x1c6e1e885fc8e23 0xcc4243c4870b91 0x1d1601d899c8e3f 0x24623a4c7a70eed) (w 0x1de42e4475589f2 0x1de635f87778f36 0x9243c4c2cb04cd 0x13c450347a584e2)) (q (w 0x243e15688889207 0x96412a813f0195 0x256e1f084489233 0x267625184a100cd) (w 0x17ba4c6c98d0ea5 0x27963ce8739163a 0xbae176807f05d5 0xbb603180610aed))) (q (q (w 0x287e12482dd051d 0x1d4e3c587530a2d 0x142c28784f50669 0x1bbe3c986ee94ff) (w 0x15ce2b980650ae9 0x15d603884ab0c95 0xa9414e813511f9 0x2a464b9876a951b)) (q (w 0x145a54cc5bd0bda 0x2bbc3a74aab89e2 0x2a62556c5bb0e9f 0x10241c54ac38ac2) (w 0x15544534ac98642 0x2c4e0f7829c95df 0x188a567c4b5159d 0x277c2f64b178b36)))) (q (q (q (w 0x2c7e4a18a94963b 0x148a596c0d310b5 0xa72597c57b067e 0x154c4534b31832e) (w 0x1b9e3ca86e69667 0x99a59ac1ed0539 0x1ba259bc221043e 0x1ccc37546e98f06)) (q (w 0x18c631880048dd7 0x1cea59cc9730e39 0x11223b7c76f0ee2 0x1ccc32c4b3b898a) (w 0x8a4133465980b2 0x12bc3104b3d8456 0x2d0610881f2967f 0xa72255c4ab00e1))) (q (q (w 0x59c14f4b4383ce 0x1d763cd875c968b 0x1d8231fc63f0ba1 0x16742a347618ee2) (w 0x6a447b4b478762 0x2d26578860a91ef 0x26a25a5c3610a55 0x68c2854b4d8f56)) (q (w 0x14a25a7c5c70496 0x28b613681a9145a 0x69a500c02b1401 0xac19c41a78052) (w 0xcf6015833c8673 0x39a0bfc09302fd 0xec0e040e78072 0x70e01d81c28383))))))) (q (q (q (q (q (q (w 0x38a072c03901c9 0xe407040e38072 0x249601e892481c3 0x602498c1f91261) (w 0xdc02441818126 0x25604a82468093 0x105a065c0270195 0xdc0254247812e)) (q (w 0xcee015833a8097 0xd8a1b2c03d06c9 0xf41b34363807a 0x105e04b841886cf) (w 0x2ea015c02b07a9 0x7402340bb803e 0x10e00e8042808f 0xcd2022c01d0089))) (q (q (w 0xd41a843358046 0xd3e01a834e86a3 0x68a0dec0330379 0x7c05e41a38042) (w 0x37601880dc817b 0x275a1eac03d125d 0xcc47444198afa 0x246e018891a91d3)) (q (w 0x1231ac6350009 0x18e400246378c6e 0x1631d80048c73 0x16231dc65700b1) (w 0x196c02c46558caa 0x195e331807080b3 0x292038c66500e1 0x1a3409840a58cd2)))) (q (q (q (w 0x196e35a820a8263 0x8b2105c6b70415 0x1aec11646638d72 0xc4e3718312845b) (w 0x17221e2c70d0789 0x1dec2e446658efa 0x1a363bf85c88cd3 0x82a2e4c7810b91)) (q (w 0x1dc4116420b8ee2 0x1ad639f8722845b 0x4c235bc73f0e5d 0x1cfc18941318e7e) (w 0x1a0e37086828627 0x1c9a35cc6e10d9d 0x1e9c05246bb8f4e 0x1b2e3cd86ca814b))) (q (q (w 0x196a367c79b0e51 0x1e6c1e2465b8f36 0x19a63c58668878b 0x1aaa33ac7930ce9) (w 0x1e5433646ab8f26 0x1a463ca86908cdb 0x1c12356c7950d59 0x1e0c32746e18f2a)) (q (w 0x19be3c1866e8c9f 0x1a4a33bc7830ced 0x1e0c31a46938f06 0x1b8e3b187088c6b) (w 0x18ea31bc7630c6d 0x1d8c32b463b8ec6 0x1bd639986f48caf 0x1c231cc7330c71))))) (q (q (q (q (w 0x1b4c33940718e66 0x1a5e36986968ce7 0x162002c6d30009 0xe400c40598da6) (w 0x1f603e80188073 0x62369c7b30031 0xdc00c402d805a 0xee01d8018806f)) (q (w 0x6201ec03d0031 0x1ec00c407980f2 0x1c163f8801880f7 0x62384c7f30031) (w 0x1ffc00c470d901e 0x1c9e3fd80188e47 0x62394c8130031 0x200c00c472f8fee))) (q (q (w 0x1cfe40b80188e67 0x623b1c8230031 0x207c00c47719036 0x1df640380188ef7) (w 0x21200cc80b0031 0x3c042400d801a 0x460088084801f 0x10a023c02f008d)) (q (w 0xbc0224043805e 0x11e0448046808b 0x112021c0890085 0x9402440458112) (w 0x12e012804a8093 0xb200dc01b0da5 0x9401b402d8f6a 0x2163dc8704806f)))) (q (q (q (w 0x1c32369c7bb0e11 0x1f1c39147058fae 0x1c363e187268e13 0x1cba391c7db0e51) (w 0x1f2c39947278f7e 0x1cbe3ef873e8e53 0x1dc2399c7eb0ec5 0x1f9c3bd473f8fc6)) (q (w 0x1dc63e7877c8ec7 0x171200cc7d30031 0x24d23b7c4eb0ede 0x2a54022477b8342) (w 0x1df613881b3039e 0x99c3bfc98b05f9 0x92416582710366 0x5f413d83028f03))) (q (q (w 0x151c108854e8f07 0xb2c13882fc8f17 0x1e5629685e68f27 0x8540d3479b88d2) (w 0x3043d3c25904ae 0x1ed627887768f67 0x1ee601e803b0a55 0x1eca3ddc063023d)) (q (w 0x34c42f47b38026 0x9c413988548f7f 0x12e048804a8f8f 0x138a3e7c3370715) (w 0x136a3e9c07d00f2 0x96226dc4df0102 0x138a26fc029004e 0x10142d887d780fe)))))) (q (q (q (q (q (w 0x21f452b88ca8fbf 0x104c02083728fcf 0x1fce16e860c8fe3 0x1cbc3fbc4f30a11) (w 0x17ec2ad85088ff7 0x200e3fb88d08fff 0x232c403c57d0a79 0x156c468480b91a2)) (q (w 0x1a02401c803101f 0xfdc20b468189f2 0x205e0df852a9027 0x206e11982370331) (w 0xa3a40fc0d3089d 0x197a411c8890596 0x2a32497c4110816 0xab417e49d783de))) (q (q (w 0x10041c84a578596 0x7842a54b5187ee 0x2d4e124826683c3 0x2d5645c84b11185) (w 0x2d5e25a84bb115d 0x1b841d04b5596aa 0x19b405d4b5991ca 0x12c44504b5b91ca)) (q (w 0x13c44584b5d9146 0x2d8627888a496bf 0x10c24b6c4f112d9 0x1437b4b638666) (w 0x2d9601a83e706a2 0x19825b3c7770f51 0x13dc5b246778cee 0x157c1054b6989e2)))) (q (q (q (w 0x1d6c501853e8417 0x166c4534b6b8d76 0x2db627884f3114a 0x1c125b7c2450f01) (w 0x20fc008800d001e 0x23c04584ec907f 0x2dce29685e096e3 0x104c1b94b7588d2)) (q (w 0x2de608788f896ef 0xaa412081d70415 0x9245b3420b8342 0x2df631b867096f7) (w 0x29025bfc0eb09d1 0x100c1b14b81848a 0x2e1616e82689707 0x99a584c4f91611))) (q (q (w 0x1ec25c3c24904e2 0x50c2534b898c8e 0x1cac501828c9717 0x28a42734b8d8d9a) (w 0x2e464e58430971f 0x170a5c9c4131131 0x6cc3404b95848a 0x2e5e12287828d03)) (q (w 0xbf25ccc6ef0dc9 0x10342734b9b848a 0x2e7620484e6881b 0x2e7e0d881ad11cd) (w 0x197a5d0c57d1505 0x17825d1c8411022 0x9f44be4ba588be 0x2cac218497d85a2))))) (q (q (q (q (w 0x23b42ff4ba78662 0x158c20885ba9753 0x2eb602083749757 0x2ebe008800d0075) (w 0x21525d8c17b09d1 0x5dc17f4bb381a6 0x13fe27f8668976b 0x22ca5dbc46f16e5)) (q (w 0x1ac40ef4bb989e6 0x118c5b946b18226 0x2eee198850e96e7 0x139a5dec7371575) (w 0x19dc06e49999332 0x10c233bc269167a 0xccc21c4327864e 0x72a21cc4ab0ca2))) (q (q (w 0x23325dfc2230452 0x2340e84bc189e6 0x65c0f84bc38112 0x18d41938650978b) (w 0x2b2a5e3c4ab0cc2 0x12ec2254bc98976 0x18ce27b86329797 0x18c25e6c6e111c9)) (q (w 0x2e405a8651064e 0xc9e25588e512ce 0x26625e7c0b901e9 0x265c4df4999897e) (w 0xfbc2244bd1899a 0x2f5648a866497a7 0x112a29dc53b03bd 0x26e40784bd7813e)))) (q (q (q (w 0x112a078c01f003a 0x1b2c14749b98132 0x2f6e007873e97b3 0x17925eec00f0e19) (w 0x27c0894bdf88da 0x1fb40024be182a2 0x1fb61d0870b00b2 0x29825f1c5851149)) (q (w 0x25cc4bb4be5855a 0x2fa62b685ec97cf 0x1dea5c2c2491709 0x2f8450f4beb8ada) (w 0x2fbe0e9854897db 0x6cc2e788f516a5 0xbc5bb880091eb 0x1b2c36b4b77806a))) (q (q (w 0x27c60d489f097e3 0x12025f9c6cf0909 0x155c2dd4bf58212 0xb744854bf7881e) (w 0x2fee20884e697f3 0x1e525fec4f10cd1 0x1bc41a7479588de 0x2ffe29689a08de3)) (q (w 0x404081813902fd 0x1c8437e8b769803 0x23c497444f889e 0x106c20e8b549807) (w 0x301e209886c980b 0x112206ec09901b9 0xf0c2dd43418682 0x53c2774c098822))))))))) (q (q (q (q (q (q (q (q (w 0x191c3a04c0b89ce 0x303e3278654981b 0xc02608c1b316a5 0x1712609c27b02fa) (w 0x2b942f54c158ac6 0x10cc5bf844a982f 0x306659589831452 0x182a60dc5670bd5)) (q (w 0xc42264c1d8afe 0xcc451b4c1f806a 0xb7c2c6860a9843 0x23c04685c285bf) (w 0x309658c85ba9847 0x309e51b89bd14f9 0x1a32614c23f05f9 0x1ae43d14c2b92c6))) (q (q (w 0x1e5c35d847c8d73 0x30be2b085c4985b 0x77a618cc250f3d 0x20c20efc18703f6) (w 0x30ce047808906ea 0x30d600780110071 0x9aa47dc4f911f5 0x2392135c269044e)) (q (w 0x30e61f68c3782b6 0x16f261dc16301c1 0x89c11089ad0e9e 0x283a110c5850ac2) (w 0x13c42b085bb06d6 0x194c61c436b8b0a 0x30f62b08b249873 0x1a540d1436b86d6)))) (q (q (q (w 0x12ec1a74c3f8cb2 0x1bdc50783ed060e 0x13c42b08c230c7a 0xd4305822102b6) (w 0x192430483ed06d6 0xd461c42218b0a 0x1584592822086d7 0x17b417985bc8443)) (q (w 0x1d4455a89730eda 0x192430582210a2a 0x8862b084f10b0a 0x2a0a179c3bd0669) (w 0x12aa37bc60f15e2 0x30e6134826b05aa 0x310615a81790605 0x2a0c621c9910ed5))) (q (q (w 0x3116279857f0a12 0xa7c15182311681 0x31264a885ce988f 0xab45b74c4b8b76) (w 0xa7c10782a4989b 0x314618a8366989f 0x314e165877904d1 0x315616182c500cd)) (q (w 0x315e1a5834d11cd 0xfd618e83f506cd 0x73c07982f704d9 0x1c9435286830d8e) (w 0xd1c02085430e42 0x146217bc1b301a6 0x26562268543932a 0x95a62cc2a704b5))))) (q (q (q (q (w 0x31761418c5b818e 0x15b62b682b30be5 0xbfa62fc16102fd 0x25843cb4c61981a) (w 0xccc19588f898c7 0x305e60b8aba98cb 0x1494295852d06c5 0x31a62cd861e98cf)) (q (w 0x1e4a4cfc99f1575 0x2c645204c6b848a 0x31be12281ca98db 0x31c627a84f70c59) (w 0x41408080df02fd 0x25c64b886d698e7 0x3ea63ac6ff0db9 0x1cfa63bc0cd02e2))) (q (q (w 0x140c2184c798ba2 0x99a63dc9590eee 0x5f43934c7d85ae 0x32060f6854898ff) (w 0x320e1708b3d0c15 0x17b2642ca0b0bd9 0x2cf42de4c87855a 0x12fc3044c89847e)) (q (w 0x4bc2194c8b8b16 0xbfc0958432991b 0xefc2184c8f991a 0xc0409682fc9923) (w 0x324e4b08784825b 0xe7a64ac0db0895 0x18ec3684c978612 0xb24083829e8da3)))) (q (q (q (w 0x326625a860d0902 0x183254dca9b0899 0xb8e171826902b2 0x24aa64dc1c10a55) (w 0x8cc1524c9d8afe 0x32862588a94993f 0x39a651c32b0c69 0xd14224415d82ba)) (q (w 0xb9415244cd899a 0x8e41784ca583da 0x10e6078042994f 0x914654c4130b85) (w 0x32b64aa89da9957 0x31fa657c7ab13b5 0xa9c17f817101fa 0x24003802904b6))) (q (q (w 0x33401380250016 0x2984393402584d2 0x96412d8283054e 0x28a45804c7f8fc6) (w 0x6449d87cb0dba 0x1c9c0d980d30fb6 0xa412c82830e1a 0x9c0058009000e)) (q (w 0x9413381a904d2 0x9436c898918f2 0x960058009000e 0x1b643c885cf18fd) (w 0xa401286c10d8e 0x9c0058009000e 0x137e13784de804b 0x2e5c3934025804a)))))) (q (q (q (q (q (w 0x1f8c14187db8e1a 0x1e8c4c486470b9e 0xa9c12c84df0f3a 0x24013802904b6) (w 0x1d8c55180070016 0xb2c384825b057a 0x240038029004a 0x10c2012c0270016)) (q (w 0x31642f7493b8656 0x1f6a62cc0270052 0x96412d8283054e 0x262432385cf0fc6) (w 0xa462c879d0f46 0x2c00484df004e 0xaf412d47db800e 0x316601380290fc7))) (q (q (w 0x1c2462c87db0ec5 0x2c01282490fb7 0x28b2012c0070012 0xbfa516c6c11306) (w 0x25c417e4c7992e2 0x9243848c590ec6 0x91412d82a709be 0x1c01380290e1a)) (q (w 0x9a262cc00b0012 0x137c0698c590efe 0xa0c393825b054e 0xa412c870d048a) (w 0x2c0048007004e 0x1b7451484ee8eff 0x1f2c0be841305fe 0x137c3bf801908c6)))) (q (q (q (w 0x1c9c12d82a7004a 0x9c01482590506 0x1dfe0058009000e 0x188418184af0dbd) (w 0xb2416b87eb02fa 0x1c3439382450efe 0x96c14185dd054e 0x24003802904b2)) (q (w 0x9426f80270016 0x2416587da804b 0x96a3bfc0070016 0x1f0a013c0270052) (w 0x9c15382fd048a 0x137c2ea87910c8e 0x1c012873f0efe 0x1dda003c00b0012))) (q (q (w 0x2abc2264009849a 0x89c10f82fc8017 0x9e1648a60804b 0x17b4014c9730dad) (w 0x188a3bfc2fd09bf 0x112a3e1c5a109a6 0x131430647cb8962 0x1fae11f8c028fb7)) (q (w 0x1432530c4c50895 0x182a62cc32509ea 0xad42f74c7f8b1e 0x1e144aa896a9963) (w 0xb243104cb38b9a 0x32de64985cc996b 0x72a65ccb191505 0x112a65dc2410342))))) (q (q (q (q (w 0x1122068c0d1098e 0x32fe1a38cbd8962 0x3202660c4c514f9 0x34c0774c818b3e) (w 0x33160ce88f89987 0x2efc28b4cc78342 0x80c3294cc98362 0x332e5cf88e50396)) (q (w 0x331649a877b1989 0x333622683ed0895 0x331c6628cc91995 0x12ec2734cc989e2) (w 0x1ca463686da9997 0x1774123838b1826 0x3240a0833d0c02 0x1c340d3824504b6))) (q (q (w 0xdc03e82830e4e 0x31b600382c5007a 0xb5c63681a704a9 0x15bc2b885510e66) (w 0x1c36988ed058a 0x333e0d3825a98db 0x18943008cd18282 0x23b4162857118da)) (q (w 0x1c32636c0070da6 0x173c3c68b191506 0x1ee43914cd384ea 0x10e266ac57b0b0a) (w 0x28ac2c480ef019e 0x324393877102fa 0x66c12d80b30186 0x14ac39189350b0e)))) (q (q (q (w 0xf401680850036 0x15ec16281250076 0x263c3c389591322 0x173c3c886470f1e) (w 0x23b42a8800704ea 0x1c636873f0da6 0x31b439f855119a6 0x31b62cd852a8873)) (q (w 0x48261bc3e3186d 0x16043304cd3826e 0x33560038cd499af 0x47a66cc20d03e1) (w 0xf241da4cdb826a 0x337e2798cb699bb 0x1e32670c4c50c11 0xf5c19c4c25984a))) (q (q (w 0x23fe00388fe99c7 0x23f2476c00711d9 0x1c03348fd800e 0x2406003890080cf) (w 0x2a3248cc0071231 0x1c4ce4a8d800e 0x1ee600387b8933b 0xea01ec0070079)) (q (w 0x1c03e403b800e 0xe6003803880fb 0x1f4a03cc00700f1 0x1c03d47d3800e) (w 0x275e00389d680f7 0x2ea25d7c007175d 0x1c61a4ba9800e 0x1e0038c54986b))))))) (q (q (q (q (q (q (w 0x107441f84b11549 0x2a9603a807300ee 0x107422484b1107d 0x315603a807300ee) (w 0x197a672c3070891 0x30444414ce78486 0x34c4304c119162 0x304413382690366)) (q (w 0xe4c1fa838e99d3 0x33ae2088cca87eb 0x3c008800d0e4d 0x1b8c3454727904e) (w 0x272c21946e38742 0x304064812099db 0x27ce2bd89f299df 0x33c616e88eb04ce))) (q (q (w 0x33ce2e7891d146d 0x33d6004824b0c69 0x33de01180210a1d 0x180267cc7891119) (w 0x1dda67dc8ed058a 0x18d43198111049e 0x195c33088e50d16 0x54c04d81270456)) (q (w 0x11f4240860d07d6 0x50c03343eb8d9e 0x25442de465787b2 0x1eba67ec2450b9e) (w 0x12267fc4810d6e 0x18f43b34d018506 0x340e10c80668ecf 0x341615c82bb00cd)))) (q (q (q (w 0x4fc6814d0784aa 0x153209fc25904aa 0x2fc41464d0383de 0x1e4e16582490f26) (w 0x2fc644786811111 0xa72684c5530a79 0xc6c2a34d0b857a 0x31441c94d0d86ce)) (q (w 0x278c3c24c518722 0x1e141b7844a9a1f 0x40c05380e69a23 0x15544234d13820a) (w 0x34562bd859b0b7a 0xcc42dd8c430a11 0x66c5224d178826 0x346e0be8ad69a33))) (q (q (w 0x118642384611515 0x2e5a471c55511c5 0x15845074a8b8c8e 0x347e2ad850a9a3b) (w 0x1432690c11d0545 0xbf2691c5cd123a 0x15442da8603054e 0x349e10182fc9a4b)) (q (w 0xbf2694c55314e1 0x7c42a74adf95be 0x34b62bf88ea9a57 0xf8e1f183f10b75) (w 0x34be21380cb04b5 0x269e020827b134d 0xa925e9c3f117a5 0x151a698c2f1032e))))) (q (q (q (q (w 0x90c2de4d338aa2 0x8fc6734d358ad2 0xa0c582810299cf 0x2c1641d80930122) (w 0x1b4a69bc32d0861 0x108420f83b5125a 0x1b4e03b805f083a 0x32be54a8983195d)) (q (w 0x34e641d8423107d 0xd924b2c96513d5 0x12d44ec43658636 0x2c0a69ec9e11a77) (w 0x8f42554b0393b6 0x2d265a48a829a7f 0x34f441f89e11605 0x1cc03a8077109e))) (q (q (w 0x2c0e2bf8b4893c3 0x34e669d89db1a71 0x2786427856113c1 0x1cc03a80771a71) (w 0x2b142378b049a73 0x290441384e51066 0x349460983011412 0x260c07682d7048a)) (q (w 0x1ec432387ad1632 0x1eac4c485cf1096 0x278441582711a72 0x2d22582c5851086) (w 0xbf415386030aa2 0x2784076827105ae 0x27864158245160a 0x12ec4198ac51075)))) (q (q (q (w 0x25542e186110826 0x278436d86d51632 0x2c1441582d7048a 0x6cc4c6851693c3) (w 0x19424c6c2d709e2 0x25944254b498aca 0x2c144c6884313c2 0x173a4b2c82b04e2)) (q (w 0x64c0d349e184fa 0x292c68c850a960b 0x20fa68cc55b09e6 0xb6c3064d39883a) (w 0x31ea6a0c4c11a7b 0xacc3294d438b8e 0x351e1e084ee9a8b 0x352610182090605))) (q (q (w 0x352e3c289551a81 0x7445d685071481 0x1cec35186fb1632 0x91420984ed0e72) (w 0x3536020827b02fa 0x26a26a7cab70c21 0x107c19c4d51963a 0x66c53843398886)) (q (w 0x35560698a209aa7 0x20ea694c4f31a51 0x12bc19f835b103e 0x207e2cd86230a56) (w 0x1e141b78d29108e 0x355e4b288530bae 0x13cc2848c431a29 0x213c42382450ac2)))))) (q (q (q (q (q (w 0x1894190859b1056 0x14b42f083930a4a 0x214c04b809108d2 0x315441d4d1592ca) (w 0xe2c19f835b18ab 0x211c4fc8cf30642 0x1e1c4c880970122 0x207c2eb878506de)) (q (w 0x212c2eb878506de 0x214c13482c91a2a 0x1ddc38e481f92ca 0x211c22684f31a2b) (w 0x1494293859b067e 0x214c562852d1076 0x6840de4d5992ca 0x12f433083270d36))) (q (q (w 0x21c3db844b199a 0x16f2193c1850fde 0x20ac42381c50aa6 0xd6c295857b0b36) (w 0x2c641b783271076 0x1e1c3c6878512b2 0x35644258d570bae 0x9a440f82c9106e)) (q (w 0x214c0d4851104d6 0xc841c9432792ca 0x264423085090d37 0x211c22685530e3a) (w 0x1494293859b067e 0x244562852d1076 0x11864b28853012e 0xcfc1ad844d1075)))) (q (q (q (w 0x27e456a8cf2903f 0x207c295859b108e 0x1e1c3c2899106de 0x171c230884b0bae) (w 0x6a404b8091064e 0xc9e4b2885304e6 0x154c6948b1914a9 0x175c41588470f1a)) (q (w 0x14ac425857b0b36 0x34c41d835b158a 0x259442982730352 0x14b440f852694ab) (w 0x1ad43c885d11096 0x295419386c50d8e 0x28da193c1a904e6 0x166c42389f915aa))) (q (q (w 0x214c04b80910a56 0x1f2c69c4a5592ca 0x20dc20d883b01a6 0x1dc5918983143a) (w 0x2876279807500e6 0x1db256ac01706c5 0x104c2a985bb143a 0x20cc2bd859b108e)) (q (w 0x28764b28853064e 0x1bec1b980411055 0x6a450e852b067e 0x287619388330826) (w 0x2be23b3c7670b31 0x20cc2098a1d0e72 0x21c3b34327864e 0x6142854a1d8fde))))) (q (q (q (q (w 0x106c62a418589ee 0x824115836a98ab 0x17142e1812f065e 0x2eb41b987831826) (w 0x1bfc36d876d01ea 0x1a9c35286a3131e 0x1041228d4d039e 0x104c04387b704f6)) (q (w 0x108c1da436b82fa 0x355e1988d1c9a73 0x3566193836b1055 0xc8442384f31a39) (w 0x213c04b80910726 0x14b423485e10c4a 0x25944298d591066 0x14943698bc49ab7))) (q (q (w 0x15e46ad859b0a92 0x14b423485e10c4a 0x214c03a805d00be 0x1b4e6ac883312ca) (w 0x107441d87cb107d 0x29743c2836f0836 0x1d403980771aaa 0xe4a369c6d31096)) (q (w 0x26841aa8475067a 0x25c048805f0a46 0x1d343548c6e9aab 0x187c164826c9ab7) (w 0x246439285dd0d8e 0x34c0098193103e 0x20ec07480750382 0x14b42918525158a)))) (q (q (q (w 0xd5419e839304e6 0x25c048805f0a46 0x14b4193896510a6 0xc9e3698d591066) (w 0xe3419e80170381 0x24403a805f0a4e 0x11826aec52d012e 0x20ec6ae852101a6)) (q (w 0x166c42384f3158a 0x1b4c4b28853064e 0x28da193cd591066 0x1e1c4c889f90d36) (w 0x35542cd88470ba2 0x3a404b80911432 0x3564419896510a6 0x1186193884b0da6))) (q (q (w 0x148628f851d14a9 0x1a6e00981931231 0x14ac03a82850382 0x20ec069881e9433) (w 0xdbc2908a1906b6 0x17443c387851322 0x212c230882b0502 0x356441986d3064e)) (q (w 0xc741b3428181d2 0xe4a230c077064f 0xd4c297833d08a6 0x148604b809100be) (w 0x20cc1b28d3312bd 0x148442184f100ee 0x14542be884708c2 0x24542e584f1067e)))))))) (q (q (q (q (q (q (q (w 0xa0442185cd0f1a 0x2eb44154365906e 0x1bf441984130662 0xe32230c5cd0f1a) (w 0x211c2a38a010a5e 0x25c04885510aa6 0x34e2290c5cb0502 0x151c15e81f1002e)) (q (w 0x1dc02f86030a92 0x187a369c07500ba 0x34bc15385f7004e 0xe2c23a89f90da6) (w 0x24d4284819b0642 0x16c1b284610a42 0x13c407480970122 0x172c4b2885301da))) (q (q (w 0x210c2e687910c8e 0xd3a013c8370502 0x1a3c23a86ef088a 0x7fc0e281a30716) (w 0x20cc190832b0816 0x14242dd85bd030a 0x25c048893512be 0x20dc58c85cb01d2)) (q (w 0x13c428a833f1556 0x210c2e6878d122a 0x16e4277405b8502 0x180c153817d0606) (w 0x28a4076805b0aa2 0x15ec3c886470f1e 0x2882013c5cd004e 0x9e13f8027154a)))) (q (q (q (w 0xbfc2bd8acd0db5 0x20bc54782cb0c3e 0x154403a8073057a 0x17f43008a93054e) (w 0x259442980ed0c4a 0x9c02dc84b02fa 0x291c38b8432804f 0x954199832b054e)) (q (w 0x17942988469106e 0x2652039c2810bc6 0x20ec1c680d3067e 0x25c0488a3f0bbe) (w 0xc84140884309e2 0xb243238c1280eb 0x15ec28c861f0eb2 0x1d41c58ac1067e))) (q (q (w 0x1cc0d9836b1066 0x20ac1228beb033a 0x25fc0cd80970122 0x213c2b085090642) (w 0xa0442184f1004e 0x213a039c96510a6 0x212c0138075961a 0x109c48c407380e6)) (q (w 0x284441983930bb6 0x24451f841b106e 0x210c27880e9012e 0xd96190819b0502) (w 0x10f44c1897518a9 0x2ac18189190db2 0xdae12a8259054e 0x176c1c682f71065))))) (q (q (q (q (w 0x244122827b06d6 0x20ac0be80e9012e 0xd9441d83210336 0x13c428480730c56) (w 0x9c427856112fe 0x1dc19382811086 0x1424039862b06ca 0x213c2b0897f09e2)) (q (w 0x9e1408843004e 0x9c486879f15fd 0x1e342e6805a80e7 0x9e0398027121a) (w 0x1e4458c864715bd 0x9f42e682450f1a 0x296202dc96510a6 0x16c41540738596))) (q (q (w 0x17f43008551054e 0x2564218405b81da 0x1d402d884a8503 0x7bc2a4405b9096) (w 0x2cc0638a6480eb 0x16e315805a864f 0x32ec15bc6d1056d 0xb4c0d782fd025a)) (q (w 0x1a942f480870f6e 0x9143c886470f1a 0x1140e7436580b6 0x12ac0d9864b06d7) (w 0x10445138365143a 0x16f4520853507ca 0x9142a885770b8a 0x17c15e882b0c06)))) (q (q (q (w 0x9c3f7808700ba 0x1e343528b1901da 0x16c2e687910c8e 0xa1c137884b12ca) (w 0x180c4978a2486cb 0xa9c15482ab144e 0x1edc6358245035e 0x1e3458c87ef010e)) (q (w 0x20ac13787910c8e 0x20bc12482cb04ce 0x23cc076826f06ca 0x212c02d85cd0f0a) (w 0x3b615e8602810f 0x9c413832704ad 0xa9c043878712b2 0x191c415824505fa))) (q (q (w 0x212c13a85cd0f22 0xd960ca81a6864f 0x20bc15e8d0b04aa 0x17419382c90596) (w 0x31aa02dc08700b6 0x158442740878052 0x16c4b288530c4a 0xc9c2b08a42864f)) (q (w 0x71e02d81c70aa2 0x104c5dd81c906e9 0x1c54415890d1482 0xa0421886f90ed6) (w 0x20dc23788330662 0x9c4138adb13d2 0x20ca0e4c1c700b6 0x11b423788371652)))))) (q (q (q (q (q (w 0xc9e02d8027104e 0xc841c584591a19 0x13c42be8509108e 0x20cc2bd852d1086) (w 0x25c03b8a411506 0x17402f8579038e 0x179c04980910206 0xc9c01388270506)) (q (w 0x7241228625109e 0x2c9402d896510a6 0x724312884f038e 0x283402d896510a6) (w 0x724312884f038e 0x9e02d896510a6 0x20aa02dc4f11421 0x6a44b44027804e))) (q (q (w 0x81410081ca80bb 0x1de1568c6a80bf 0x2463ce8c190f41 0x1122049c2dd16a5) (w 0x1a0c38c40978972 0x3c5d740ef81de 0x7260138744838f 0x34008800f0f71)) (q (w 0xc9e4fe8201804e 0x3c00680110e45 0x2b461d4459804e 0x14860ca8cd888c3) (w 0xbca368c22f1789 0x23c61b42f38612 0xc461888b688da7 0x3422377c30d16c9)))) (q (q (q (w 0x1f645d1471789e6 0x1ede2be8b088e8b 0x315a3f7c033173d 0x9c417b481f806a) (w 0x860108cc685ef 0x12a2413c5c719e9 0x16aa252c4a500c6 0x19a254c5a90106)) (q (w 0x1ffa2d4c0270266 0x154c62245ab8a6a 0x20ae1248cf08fff 0x8dc0e3c027038d) (w 0xe441e7833c905f 0x343b14833871e 0x20de013800f0022 0x187241dc2390b59))) (q (q (w 0x2c3a421c4d70b42 0x17241a6834b0d8e 0x2f54571484788e2 0xfcc1e382469097) (w 0xfce2788508878f 0x213e013800d1869 0x214e13982cb17c9 0xba2256c0610959)) (q (w 0x318c2f5492f82d2 0xd8a4b2c24912bf 0x163c4c649698766 0x277e4ef87f292eb) (w 0x2fd415884e50261 0x24c41cf810f016e 0x239435686e10c62 0x7ec205821d1806))))) (q (q (q (q (w 0x16ec2de832b030e 0x13cc68e855d0a16 0x1e7459187a10ab6 0x24a43cb86bb1632) (w 0x285c3cf87611256 0x7ee6a288e48263 0xb743bb87a90c25 0x184e0bb8c028563)) (q (w 0x27e61988b911575 0x27f616e82491621 0x174c506c2491925 0x28665f387869423) (w 0xcbe207832f06d9 0xacc207c24305f9 0x6cc0dc81a2943b 0x28fe2798c929443))) (q (q (w 0x2ea521c24919bd 0x45c1514a4796fa 0x29662d3862294ab 0x29961fd831b0769) (w 0x2a3e48a87ad1791 0x2a4e0138cfb0bf9 0x127424f80071751 0x9d45874aa5804e)) (q (w 0x1c22562c2cb1583 0x9c007800d0022 0x151c11981f0959b 0x4421c41f18a9a) (w 0x184221cc027001a 0x353c4d64adb85ae 0x209c32a4adf8b0a 0x99c2b18565060e)))) (q (q (q (w 0x23cc49a850d0a32 0x1a8434f8991126e 0x6cc12a819b0396 0x213440e87e509e2) (w 0xa0c17e82a7025a 0x1a7e1228c1310ce 0x2d1257fc2370381 0x8cc3114b0982da)) (q (w 0x2f72587c2e5053a 0x1262588c0270022 0xa5c0338901075a 0x2d1601382c1057e) (w 0x2d9601388ed0a91 0xe341c4846f0091 0x321a5b4c0270a5a 0x50c1634b7d8052))) (q (q (w 0x34125d1c215173f 0x109c0704baf804e 0x286650c85ce81c3 0x13543884bc584ea) (w 0x2f6a388c02709a6 0x96a5e4c0270022 0x1c2ff8bd5842e 0x13cc68f4bdb804e)) (q (w 0x306609d8c5a97bb 0x44007803d0a51 0x30d601381c7001a 0xa8c14e816519a5) (w 0x23fe01388fe986f 0x23f2476c02711d9 0x9c03348fd804e 0x2496013892480cf))))))) (q (q (q (q (q (q (w 0xf52024c0270091 0x9c48043d5804e 0x2a360138a8c9203 0x424cec0271339) (w 0x9c0064011804e 0x3e013800e801b 0x2ea24ebc02713ad 0x9c0034ba9804e)) (q (w 0x30ee0138d06800f 0x340209fc027027d 0x9c32b4c45804e 0x92c0d58c7c804f) (w 0x824693465784e2 0x106c13e887098ab 0x188c200852a98af 0x315c2e74c638b4a))) (q (q (w 0x292c2ad87989927 0x3014304479989e6 0x1e144aa857f0c0a 0x640f788b31926) (w 0x292e20d8421083e 0x318c4bd81670401 0x15ec311857d1162 0x95456c825a98c7)) (q (w 0x7a4631829515b3 0x7bc4598197032a 0x106c210841f0032 0x106c52588b90b96) (w 0x324c3c3875d1256 0x640f788b303a6 0xa5620d8421083e 0xa54525ca17116d)))) (q (q (q (w 0x107c00c81ef1166 0x1e1c4b9841b0842 0x25cc4e242959926 0x286e50d8c9298c7) (w 0x185c49683950905 0x1804083812105da 0x22bc61b82a30c06 0x107c00c82e7083a)) (q (w 0x1b3c15e841b0842 0x286c45b8c930f0e 0x22dc685841b052a 0xa5620d82951436) (w 0x22e420e8b5513b1 0x324c3c289550836 0xf342bc4295852a 0x152447f82191437))) (q (q (w 0xe6432f4c93925a 0xb0415f8066998f 0x33c6064825a99b3 0x33d615181650241) (w 0x217267dc5a70c3d 0x9bc13f8259018e 0x694161825a9a03 0x341e4ce843f1a0b)) (q (w 0x19442e283bf0a1d 0x4b42558d250552 0x191c16f860b05fa 0x13244c88b1912aa) (w 0x1e343c287910996 0xb442e7897d0f0e 0x31aa16fc27d048a 0x1bac3b2497d854e))))) (q (q (q (q (w 0x104c1df8599066a 0x13d42798bbf07ca 0x2a0c2e2850f126a 0x25f430185510a16) (w 0x264458c86a50c8e 0x66c3c3878d0f22 0x9f416f85cf048a 0x20e440487d1085e)) (q (w 0xa54441841d115e 0x21c40d2899d0336 0x106c210841f0032 0xbf4122887085bf) (w 0x13cc3a445998596 0x10fc30188ed1166 0x173c3c28cf104b6 0xa5420d82df1106))) (q (q (w 0x1bac15385988dd7 0x220c2e787910c8e 0x34022ccc41b052a 0xb7e16f85990836) (w 0x220a2ccc1eb001d 0xb7c45b82951432 0xe2a14ac41b18ae 0x2e0c29342df8092)) (q (w 0x91460946eb8a4a 0x300a4bec8710ecb 0x2a446434a19944e 0x83c0fa4b839482) (w 0xcc45c88a8498af 0x17f425080069a03 0xafc5a14d098bfe 0x27a423785309687)))) (q (q (q (w 0x10ac3914d0d93ce 0x1e2c3684d1f8852 0xbd44d44d278a9e 0x2a6e54d85cc85eb) (w 0x213a697c04b0205 0x69a699c5a50b4e 0x34e648c80cb00c2 0x25c6156897117c9)) (q (w 0x18824c2c9850ec9 0xaac6014d458c56 0x3400780189a9f 0x91454c40198022) (w 0x109c21287329aab 0x5e60bc8bce9ab3 0x906519824103a1 0x2f3e00680110e65))) (q (q (w 0x149a6aec6f30ca9 0x1a140884d5f905e 0x1ae41474d618ca2 0x1fc63f888668d73) (w 0x7026b1ca010719 0x9f45cd4d65846a 0x2de60848b789acf 0xc02624cc491481)) (q (w 0x5f402146138c26 0x914624404382f6 0x13e44254d6984fa 0x2f3e0078bce9097) (w 0x5d4274815901e5 0x154c279848682eb 0x35b611a82f09ad7 0x35be0b481630549)))))) (q (q (q (q (q (w 0x19a52acbaf14a9 0xde420342c18582 0x107419e833b079e 0x18ac4d1852e9ae3) (w 0xa5c3014d7389a6 0x33643014d758932 0x22ca6bbcd75074a 0x21da6bcc8a111c6)) (q (w 0x10c447187151972 0x35ee323874c9973 0x2db443785090eca 0x15842bd8cb910b6) (w 0x14246bd869e9973 0x233c43d855309f2 0x9bc6868cb91192 0xe0c29686170bca))) (q (q (w 0x280419d8d031ae2 0x35dc6b982c90642 0xe0e20e801709a6 0x233265cca371165) (w 0x200a6b9c9ed11c6 0x1c544aa890d0c1a 0x309c4534d7b8e1e 0x309c4674d7d915a)) (q (w 0x13cc6914c2791ae 0x36062b0850e9aff 0x28144aa88e11159 0x36066bc8d810e86) (w 0x234c6c1cd29119d 0x147c0cc819b1b02 0x35c414d857b0952 0x108c6818d770932)))) (q (q (q (w 0xc841c18a01002e 0x309c6b98d7c9ae3 0x35de31485fc984f 0x340c6b884af184e) (w 0x309e1c183211402 0x35c630689bd0a11 0x309a6bec4bb1169 0x12a42034c27883a)) (q (w 0x238c45444a99a06 0x10c44564d81919a 0x17344ab8a2e9b0b 0x35ec6b88d8492af) (w 0x17ec25785610592 0x14244de8a2e9ae3 0x235c45b88cf0aa6 0x35ee3ff88c4937b))) (q (q (w 0x17ec6b880ed1379 0xde429684a9099e 0x280419d83cf1a06 0xe0c00b8321067a) (w 0x1edc4654383984e 0x1d92254c89f11a2 0x23144308a2f1712 0x133e46588b110ea)) (q (w 0x22c2254c4a91171 0x12ec45b47b78976 0x10741c149bd91ae 0x28be4f688ac8707) (w 0x10c44544c2791aa 0x2cac4c48d718b9a 0x12626c3c60d0f56 0x47c1778d8989a6))))) (q (q (q (q (w 0x4c19e8a0100c6 0xe0c0418081002e 0x362e27c85168707 0x122c6c6ca37119d) (w 0xe0e20e83828917 0x47a63fc95518fd 0x6940334d8f8266 0x5b40b284989b23)) (q (w 0x365600b833a9b27 0x1d926cbc249090d 0x21ac42b8d998c8e 0x15842848d970e9a) (w 0x154c6cb4d9b8bf6 0x366c44688cf1b2f 0x17f42978d0d0bf6 0x8e41648619102e))) (q (q (w 0x4c08f8499001e 0x15f41568ac29b37 0x232c44788d1048a 0x138a6cec87d11ae) (w 0x12642a38d9b0846 0x4c007811f0472 0xcf45008d9300c6 0x36541bc80170642)) (q (w 0x8c42a44d958706 0x16143db4d9b8472 0x23ea6cfc60d0c16 0x200c0d98743126e) (w 0x21f446b88cb11a2 0x8846bd88749007 0x233c63f88c89af7 0x17ec2868d7b0e86)))) (q (q (q (w 0x66440b819b1006 0x3c0e4823905ca 0x35d424c811b0536 0x2352286cd030592) (w 0x233263fc8d11afe 0x26242e688790ffe 0x66c63f860d0f56 0x7a4257852d0332)) (q (w 0x15842a988ce98ff 0x1eac591848a9af7 0x12bc2fd88030c1a 0x7241728c7f01da) (w 0xde4286816d001e 0xc84500833b1a06 0x36541c180170592 0xb94173800e8707))) (q (q (w 0xe0e20e83828917 0x1792286c0411325 0x11541b148038c4e 0xde418a833a9327) (w 0x18c03282c698ff 0x10a4215807a9aff 0x36066c088d29b2b 0x17f26c7c0a91b1d)) (q (w 0x28dc4684da18c32 0x36961c18d949b47 0x227c46b84f31aad 0xcf26d3c8ad11a2) (w 0x1eee008800d0f76 0x1cbc2958a050b55 0x72441b861b0ee2 0x362424c8011001a)))))))))) (q (q (q (w 0x10a4215807c8b57 0xc843dd85aa940b 0x31fc1778a01140a 0x12622d5ca011b26) (w 0x364c50287bb1b42 0x36942d582ef1402 0xbbe5008d930706 0x11642d5c1b311f5)) (q (w 0x17345e4852d1622 0x1d0c48689370f1a 0xcec397855b0ff6 0x2814008800d106e) (w 0x1eee5008d930642 0x347c3b182210e65 0xe0c3dd47fb8856 0x10ac3e947bb9b4a))) (q (q (w 0x18641c184290846 0x28043dd8d750bfa 0x33cc44542ef85de 0xc541b147bb9112) (w 0x1074177431586f2 0xde604182e885df 0x21c2078c0f10f79 0x16144434c119822)) (w 0x36862d782009aeb 0x2fc64438bf110d5 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980213949),(4,27985199123),(5,170979897163798),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,963883581633183830),(13,106663500726277),(16,188186834760201105790816354310),(18,1441184869865873447),(19,130306960498860),(20,3121473),(21,121510263562434),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,22971214066318568870453252),(34,145140366901257),(35,145140367032329),(36,1245321),(37,1638537),(44,15089778950057228369924),(45,563009333962121289),(46,127558851878951),(47,10920747242002669969446),(51,13691617436),(56,14942214005766452543494),(57,170428262187030),(58,1071986469458370723),(59,175930249535529),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,106663500726289),(67,209460992106537),(72,1715923140913831961),(73,1396185707433099302),(74,1450156),(75,188022327468102),(82,15237235799160585879571),(93,1243008891927830546),(94,1243039678521843730),(101,954848893111279762),(104,1540281106178498585),(110,10256777031044749778965),(112,118208104431767),(113,963857191877664914),(114,117657945956498),(115,117658348609682),(118,139104060407995),(119,12580931677442910896148),(120,153941828894725),(150,1441185969377509405),(152,309518259229370525263004221444),(159,130305819607204),(174,117658549936274),(186,12987768866575594233864),(188,10330559518033947336712),(191,10805821596),(192,10805805208),(194,195720317820963),(209,1315075283132653602),(211,11544076450),(222,10847144907794660253730),(224,11678310562),(225,15436464295),(227,113261375971486),(228,113262516822174),(230,8053252101),(239,1342130966160039973),(240,8781713157803979694253),(248,8707921659766498492578),(253,20770769650273719131777556246398287876),(256,1071983718733037726),(261,1914088669464338473),(272,8523849831),(274,60153611234756722313873060126095933474),(278,128452426897000134244384806),(288,96724986320915936273833992),(291,14027440332),(309,1396146674166259734),(320,27985092676),(330,14295179350),(344,4685968444563615342642),(347,307032101584110996091390001156),(352,1139522868595876012),(367,7969930299079227113624),(369,14094708658021329158175),(373,17047216314),(374,15906717853),(375,71335257482949291532656831),(377,1459212463790161989),(378,14094897809208229158973),(379,463918595274252313),(392,3652793136153727483908),(393,15827747808692906000451),(394,1049456374747553989),(403,8781695141206379839646),(407,180325074935878),(410,11953868503918762827842),(412,8117540287063394943124),(413,116561655931074),(414,116561924366530),(416,1540282755446284355),(423,12027664488512367419458),(424,12027736546106405347394),(433,963883583378350274),(434,11544125605),(435,1035945575865442498),(437,732940295017623062850151170072),(439,3383639),(444,113812272791710),(449,71335220530913797725479075),(482,15385070990219155161156),(483,1712331),(490,1148549312122773662),(497,202317388046415),(501,567654461237064957555437865859968378388484),(505,195720318345284),(506,70126184012817579273388168),(518,193520355352649),(519,1441185969646010413),(523,14027440328),(524,1612347497383649353),(534,119861130461347),(540,76473302905775407435628702),(541,1148556460089524446),(551,7379121015682247081991),(556,1035941175671111782),(560,10403119255),(568,441404446367858738),(579,59380205125682),(581,1148531167496462499),(594,138553297944788),(596,76775423657701024126189662),(597,14351918195407746891782),(598,1135028616360984749),(614,1540300897388191817),(615,76775423657701020904767550),(621,139652943790294),(623,176480005750844),(639,231454378844210),(646,13171335596735547645977),(656,102266259726501),(669,90069069184355891866329122),(673,1544791303614152742),(686,195720251088973),(694,25502392365),(697,16913375466),(698,9777125665127778091014),(716,1058459173606678686),(724,112161730027669),(725,196819762864169),(740,28991832114),(746,3080313),(765,15705358435),(775,1720444884026638395),(777,53170762860096022305413001884616146948),(790,14351864145614343290884),(791,486442641530585108),(792,14499438098204019703812),(793,1769969080590188548),(794,14647012050793696116740),(795,14794586003383372529668),(796,14942159955973048942596),(797,14794631044877875544068),(798,15089787958356128956422),(799,563016481123041336),(800,180325611806790),(801,24763940944),(802,194071050657840),(803,3547457),(804,3137661),(807,3252489),(808,14315015698961427202052),(809,14499483139698522718212),(810,14610163604140780027908),(811,170432825466915),(812,14942204997467551956996),(813,126034501461787381667807268),(814,70730351792736862132076698),(815,1582216129875072045039775274549252),(816,14610172612439680614406),(817,126941269622481847776002086),(818,28454961202),(819,6912909317),(820,28253634610),(822,3219733),(823,3252501),(825,3350805),(826,3186967),(827,3456766605433942619774236212266476973188055046),(829,563009332753956884),(830,56630687998025),(832,1612358492768493609),(833,3547417),(834,3186971),(835,3219739),(838,28723396658),(840,3219749),(841,3252517),(843,3350821),(845,954864287280816280),(847,792357796656316149263606677545),(849,3449129),(850,3481897),(852,3547433),(853,3186987),(854,3219755),(856,17614096474918247351157474233877225490),(858,3514711),(859,3514715),(860,14056698240332883968026),(861,3383643),(862,2547993),(864,3449143),(867,3547447),(868,3383611),(869,3416379),(871,3416411),(872,102266125508775),(873,14462675240287337824262),(879,21542715424),(880,3219787),(881,10441334570166161858626),(883,3219781),(884,3252549),(885,8560329699376322068646),(887,30830375736082308503060484),(888,14462634706242028232770),(889,3252551),(890,3318087),(891,4685968450061173481513),(893,3449161),(894,3481929),(895,3514697),(897,3187019),(898,981891382267494490),(900,873800593164091450),(902,106663500726312),(904,9408956492909703970936),(905,53881774571556),(907,199018987479114),(909,1153060608667164877),(911,486442641530626098),(913,1035934577795940454),(915,927837191354384408),(916,900826588974825544),(919,1053948976305422442),(921,1144020968852832382),(926,27717001310),(927,1116999371088609400),(930,569483248557709473859642834972),(931,195724143591527),(932,27716763707),(935,3023207),(937,1896075923175522342),(938,33249408106538926386593830),(941,3383659),(942,3416427),(944,3481963),(945,1135013769598091388),(946,175926021529625),(947,2555858464789129534723152861593606),(951,486440442171621408),(952,954869784503271508),(955,27985199154),(956,20871659570),(957,1603340847884378153),(958,6937317024745032777343608480464937),(959,4612172441276031369264),(960,463903750927810601),(961,1441184869328953369),(964,1396148323836379174),(965,130857655943341),(969,270248416456818729),(970,1121523314298650777),(972,563010433741979690),(973,1121523315104096440),(978,170428262064166),(979,12349358228),(985,14295695507),(986,27985240114),(987,1035945570563047519),(988,1071983717927633042),(989,9150639005131887558712),(991,981868287690989591),(993,1148547112294277310),(995,1245241),(997,188022595969046),(999,65289853509026811628535944),(1001,9371950409822120460434),(1003,1144036915261587631),(1005,1720444882751512638),(1007,1144045712428490966),(1009,139100771614868),(1011,1612428320011436102),(1013,24482555826290342481674244),(1014,17613853160288775911932482322849480708),(1015,2089281327771039405301756061679620),(1016,99141215052028059920678953),(1017,210015244501051),(1019,195720318378052),(1021,9372081023009085210786),(1023,69826169569321),(1025,1144052860529082552),(1027,13355929156956256485450),(1029,896345363866272971666406260810),(1031,1144042956669296749),(1033,14966989000),(1035,1071983718196175011),(1037,131403384914083),(1039,2089303612203088261587729672962052),(1041,94909310753702695118716954),(1043,15386372522813138452484),(1045,115463853794963160203485240),(1047,131405465313438),(1049,70125667485961969869537416),(1051,1135020367473262716),(1053,1076488969238724799),(1055,981897980142665818),(1057,1153061708111732943),(1059,17115798354630973537214666805302312964),(1061,58830784872498),(1063,113261375897751),(1065,175930249535513),(1132,12617809977),(1133,11437373171306854760473),(1134,1071986469458452675),(1135,66527030607922),(1136,210015244632151),(1137,68726658080836),(1138,14462598659850004201478),(1139,1582191371073917402547305542893572),(1140,255039224581416696507137130500),(1141,210015244632123),(1142,139104127639708),(1143,4058770141607283581001),(1144,3137657),(1145,3383607),(1146,4464575970688150994985),(1147,752167662385561650),(1148,1541626551262151142884897198227460),(1149,196819762864166),(1150,1071985916615409820),(1151,1139541013624758459),(1152,139103053766828),(1153,59380540809289),(1154,423386199433461828),(1155,27985092628),(1156,11437445230550160130089),(1157,11437373172956122202137),(1158,3481957),(1159,1053944575775555645),(1160,1148548761293119647),(1161,22818234453),(1162,3481959),(1163,2941239),(1164,954864287079399570),(1165,255041945107354289329886330884),(1166,3088741),(1167,140754468577483),(1168,13245014472893621649444),(1169,855786745282977946),(1170,131404995747998),(1171,3121515),(1172,1630371791967707210),(1173,199018987479082),(1174,1071985917487964323),(1175,105015844126871),(1176,1342104578082299938),(1177,9298217480572712231082),(1178,195720318345252),(1179,3383655),(1180,1121523314298765478),(1181,22817710147),(1182,1540287703517159503),(1183,1744480366323456663767005962305542),(1184,69825901346866),(1185,3137879),(1186,13209409044480025878607),(1187,188421),(1188,2695465),(1189,27649843256),(1190,195719982514212),(1191,3023129),(1192,3088753),(1193,3088743),(1194,3383679),(1195,69827109412951),(1196,3416405),(1197,1540282755446349903),(1198,2924885),(1199,68726725296178),(1200,27716763698),(1201,3514709),(1202,68726725296187),(1203,66526158192660),(1204,71032472540147332377280711),(1205,210015244476478),(1206,60480052150313),(1207,22817710085),(1208,562984042241654809),(1209,3416445),(1210,69826169856041),(1211,25502392379),(1212,210563859578928),(1213,139100973129882),(1214,1441269534274600985),(1215,195721459195940),(1216,210015244378174),(1217,3449175),(1218,544969643530723353),(1219,3088705),(1220,3449209),(1221,2629943),(1222,69826371182633),(1223,3514649),(1224,3416421),(1225,8228225251256720482498),(1226,3800470679781103681558),(1227,210562785665094),(1228,210030344265807),(1229,66526762311736),(1230,139103053717676),(1231,25703465033),(1232,1071984270166909129),(1233,1153061707843354831),(1234,1153061707843297487),(1235,1333105624627839001),(1236,210015244443710),(1237,1540287703718486089),(1238,196821105041446),(1239,196819494158374),(1240,196819964190790),(1241,196821105041478),(1242,193520154107936),(1243,231454446207012),(1244,1540282755445858323),(1245,23891599365),(1246,1144052858179518559),(1247,1720444883556876367),(1248,69824827408446),(1249,25502392380),(1250,3113085),(1251,3440765),(1252,2793597),(1253,2892117),(1254,1603418372179566597),(1255,190221619224602),(1256,193520355319840),(1257,106397278542245781333016608),(1258,13208364209366475923529),(1259,1071985916682657955),(1260,25636626526),(1261,25636626519),(1262,1121523864993988761),(1263,209465488687163),(1264,25233924137),(1265,227055460081734),(1266,230905831211037),(1267,140754200363161),(1268,140754200232089),(1269,25636626542),(1270,8120868932),(1271,210015244443707),(1272,130857386434599),(1273,127006881472551),(1274,2924665),(1275,69827109306430),(1276,6308929609),(1277,66526158290964),(1278,1544804495136325654),(1279,1044962120431952035),(1280,14228742341),(1281,7017978670444999372165796690182148),(1282,14698537122),(1283,59380205264969),(1284,202317387923497),(1285,3121273),(1286,25300844603),(1287,68726725296196),(1288,66527030632504),(1289,8120868884),(1290,68726725189652),(1291,25502392427),(1292,6490571636381631336493312626442244),(1293,138554371563692),(1294,1441220604396503085),(1295,1414200106009714714),(1296,1315107718994124837),(1297,186922681573396),(1298,202326044966953),(1299,175925618933791),(1300,3514721),(1301,1441182670104338464),(1302,1042417452724886891449029165078),(1303,1144030862041358404),(1304,117110606168217),(1305,1441185969377484837),(1306,210563725279268),(1307,23891632196),(1308,127558852591727),(1309,4685968424769855832102),(1310,4706056358709591099121467049181255),(1311,25300918322),(1312,202317387866160),(1313,8121049147),(1314,12349374525),(1315,163418362088262686699541282820),(1316,202317522370633),(1317,1711506411228061782),(1318,1441184869865824288),(1319,196271215050812),(1320,12349374485),(1321,1531325039382274116),(1322,986400481130922141),(1323,1441220604195176496),(1324,1148544913472209071),(1325,10330361346455935025160),(1326,25233924121),(1327,1261055728177848340),(1328,1540300897656692758),(1329,11806488197316097802265),(1330,119860459299015),(1331,210015244476475),(1332,195720318378020),(1333,1589840494832894011),(1334,193520355319833),(1335,1148557009912447198),(1336,66527702040612),(1337,188574767890526),(1338,28253528084),(1339,140754602934383),(1340,8560226109437798056007),(1341,986390583580000411),(1342,210015244607582),(1343,881511234947454604767563907076),(1344,23958560788),(1345,202317522370601),(1346,193520154107984),(1347,193520154107977),(1348,22817710153),(1349,238048294281241),(1350,1071985916682657962),(1351,197370860855383),(1352,3121521),(1353,140754468823260),(1354,188022797295641),(1355,3023169),(1356,563010433809088560),(1357,66526292525078),(1358,23623090201),(1359,6308945945),(1360,1333096278779019272),(1361,25502916733),(1362,1153060608600154331),(1363,81921737138232),(1364,101714825781333),(1365,196819964190758),(1366,197369720045648),(1367,2810167),(1368,196819964190755),(1369,25703391300),(1370,3449191),(1371,3137895),(1372,3137847),(1373,23623090249),(1374,1612349146651181097),(1375,196819964190761),(1376,421970241644703555866608625085242981531652),(1377,68726859202608),(1378,421970241644703555866608611574444099420164),(1379,8120942665),(1380,7969898772228406386757),(1381,210015244574814),(1382,927843789497942074),(1383,69827109437531),(1384,140754200223897),(1385,995413729377616028),(1386,963883583378350243),(1387,25703464992),(1388,136353737572516),(1389,210015244632158),(1390,2892073),(1391,572013783833624614),(1392,1153061708111864030),(1393,196819762864198),(1394,3121505),(1395,23690453052),(1396,15975132595802635272200),(1397,25703718972),(1398,202318529019984),(1399,1053958869426741332),(1400,3137905),(1401,1612349146650796070),(1402,3121511),(1403,8389599288),(1404,23622975513),(1405,27985420396),(1406,2892119),(1407,16040386722),(1408,23622918169),(1409,572016533485109289),(1410,11544092837),(1411,4058747620860099223622),(1412,122608164495519),(1413,1540287703248609302),(1414,1024121),(1415,1148539963388158127),(1416,927837191354335272),(1417,1058450378654703779),(1418,1612349146651091017),(1419,1148547113099706558),(1420,3481969),(1421,188029843783767),(1422,210564866211900),(1423,210562785665049),(1424,3449113),(1425,3449189),(1426,24764194924),(1427,68726859595856),(1428,8389304393),(1429,3449173),(1430,954846689725415447),(1431,127558851878983),(1432,855787295844130979),(1433,128657088421972),(1434,1058450378654703791),(1435,1396146674166276143),(1436,3121495),(1437,1540300897656692806),(1438,1396176911138701359),(1439,140754602672223),(1440,1067481766225600674),(1441,1139539911093215405),(1442,76473229060259465408258235),(1443,1062978720179642575),(1444,14315164335341316472836),(1445,1071983719337287846),(1446,230905965371454),(1447,107605171330657843182632964),(1448,8560293671679284551816),(1449,1396149973305196582),(1450,139652608213087),(1451,119861129764959),(1452,2150128559605563465813169839144966),(1453,1582141848636421320928960001998854),(1454,981902380738797652),(1455,126458199302230),(1456,126458065084500),(1457,22817710157),(1458,1139541563380416668),(1459,25703497778),(1460,9187518994583979081924),(1461,562164749229097570219685734293766425067524),(1462,1148549310846885972),(1463,56628875845673),(1464,23623090193),(1465,1153058409308414153),(1466,1153058409308397769),(1467,22013345799),(1468,15121510078609214046209153087049875460),(1469,25703497787),(1470,176480005750843),(1471,1585318747558830101),(1472,202317387866153),(1473,563009331948642352),(1474,1396185707433099286),(1475,1396149973305073702),(1476,3137857),(1477,995415378645057725),(1478,571692156758392068439240467021339339833348),(1479,28790472784),(1480,23690125380),(1481,128656283091025),(1482,202317522141225),(1483,175925887311897),(1484,2679109),(1485,1441185969646010409),(1486,23624032350),(1487,1135028614817333420),(1488,1657384043681734697),(1489,1135028614817333413),(1490,1153058409375523029),(1491,28253528137),(1492,1153060608599883932),(1493,24696963149),(1494,12101424440460393652249),(1495,13691756731),(1496,23623090205),(1497,83568722509847),(1498,1441185969646010399),(1499,1153058409308299417),(1500,128657222557782),(1501,1603340846676647972),(1502,27918057545),(1503,10920972421984172711972),(1504,136355146301539),(1505,1333096278779002897),(1506,8389599291),(1507,3791242392715865111832347824879312316426928132),(1508,9150512897751291936888),(1509,188025011888150),(1510,12212095882857438904326),(1511,1144027566728003710),(1512,572013783364001862),(1513,188023938146383),(1514,130304745775252),(1515,1540282755445907475),(1516,15384863813639971684378),(1517,1153060606519386260),(1518,195721459228708),(1519,1153058408100200601),(1520,1270064574820999191),(1521,1035944471051493460),(1522,11806479191216354689049),(1523,27985420347),(1524,208915598377005),(1525,1603350193733214249),(1526,777511578627379995671464738839),(1527,130857723322411),(1528,13209012799739688075322),(1529,1878052727767515162),(1530,1558297154224087069),(1531,1657385143193149513),(1532,93696436884974090198597657),(1533,23623090253),(1534,28253675570),(1535,1121527164602867913),(1536,7969822189045649948808),(1537,24482445145825900224364548),(1538,17047396447),(1539,13422436392),(1540,202317522116677),(1541,23622975519),(1542,2892097),(1543,9777116656828877504516),(1544,93700237486280248044011576),(1545,1441185968840581145),(1546,202315508850736),(1547,68726725263433),(1548,959367886505484441),(1549,25502392397),(1550,210015244607550),(1551,22951944199),(1552,195720251088969),(1553,24696963089),(1554,207265324695632),(1555,1144050659022061636),(1556,1441185969646010415),(1557,22884925490),(1558,209463274070090),(1559,202318528774192),(1560,209464347951184),(1561,180333329285137),(1562,8781695141206715383966),(1563,8154442768665032343698),(1564,963211045192990292199648395270),(1565,112162736898212),(1566,3022973),(1567,188180185631299740482142339076),(1568,11806479187917081387033),(1569,3023205),(1570,16711622793),(1571,8744810636617775857818),(1572,544994933439135792),(1573,544996035299770424),(1574,68726389432361),(1575,104466155413658),(1576,574473699433001613256558190728),(1577,441385202833834006),(1578,1441211808303480877),(1579,1053946229137195179),(1580,195717969240100),(1581,117110606332057),(1582,136903493386393),(1583,14966595740),(1584,1589804757349236768),(1585,3416189),(1586,1724175665335251888982071854546948),(1587,75264413961638927364800678),(1588,1153061708111863998),(1589,175925887459369),(1590,1148547113099509926),(1591,1333096278779019300),(1592,1751954682080706564),(1593,65289927187889774153334920),(1594,2695489),(1595,6789090951241090211863),(1596,562984042308763680),(1597,229255489953842),(1598,1396185707231723558),(1599,128107333345477),(1600,1062978720179380399),(1601,14094708658021329158191),(1602,68727597793340),(1603,208915598770235),(1604,13578199813512101249071),(1605,25636626511),(1606,186922681475101),(1607,12545227168736659046429),(1608,186922681638989),(1609,8781708628914578210979),(1610,188022797295647),(1611,12175256455500821782597),(1612,14094870821151811035227),(1613,1071983718196166818),(1614,199020128329770),(1615,1076464777096978586),(1616,188022595969049),(1617,119989023854011543407607812),(1618,1148547110146531482),(1619,139654017310878),(1620,202317522083888),(1621,202317522083881),(1622,27717001303),(1623,69825297309721),(1624,25502392349),(1625,69827109281854),(1626,140754602934335),(1627,8120975410),(1628,1603410124566347844),(1629,1333096279047479334),(1630,188022595969094),(1631,1540287703517159497),(1632,1720444883825287255),(1633,10330568525233403404308),(1634,484580037162635844347011856612615077806084),(1635,145655974592827369775372087065332959723524),(1636,2194800032385321308686015562851482927395126465505192361988),(1637,193522570027088),(1638,188022327468054),(1639,103365637062804),(1640,995398883285942429),(1641,995415375020777618),(1642,873787397950660719),(1643,119687751800943102725849094),(1644,139101912670395),(1645,851282594758877330),(1646,981897982089142466),(1647,8121049138),(1648,1720444884026613847),(1649,130305551278274),(1650,1540282755446251587),(1651,193141617527008043445176549380),(1652,6288116494234483329109414275072041),(1653,193522570027085),(1654,23690125332),(1655,981901827359596693),(1656,117110606168221),(1657,66527634686008),(1658,65893504672012992762839186),(1659,23891640325),(1660,93701049016884614824083494),(1661,1153061707843092655),(1662,544996035299573801),(1663,210562785697818),(1664,409875400551432265),(1665,1062978718233223331),(1666,139099832082580),(1667,139103053717667),(1668,140754468831445),(1669,139100973129898),(1670,140754200346777),(1671,207264250781766),(1672,207264250781718),(1673,65289890294403826093072520),(1674,23019143218),(1675,495455339216019529),(1676,1711563583819587691),(1677,25703464985),(1678,8389410884),(1679,126458535362662),(1680,986391685037899923),(1681,66527030706212),(1682,96723400612524579241836600),(1683,1071985917487956135),(1684,8121049124),(1685,71939757146614470372851874),(1686,210015244607547),(1687,7969894260933808824470),(1688,76773689411530675289571482),(1689,1148549312122437783),(1690,202318529019949),(1691,186922681606217),(1692,7822248238654929674386),(1693,25636626523),(1694,210015244501023),(1695,117570913870297109673148422),(1696,25636626463),(1697,229255490068565),(1698,1148556460089393342),(1699,193521361985568),(1700,1441211807900737568),(1701,25301082143),(1702,51681945788441),(1703,200564724659903718100427653124),(1704,4686036004055114301500),(1705,90717830348898),(1706,563010433809088553),(1707,68726054101065),(1708,139652406460542),(1709,1607815856048619556),(1710,12064512921968861904900),(1711,8818588629354134683806),(1712,1541606744221375002852857072451588),(1713,70125519893996081396629640),(1714,12819161250),(1715,1441218405373280297),(1716,66527701835817),(1717,7181205554),(1718,139650795888798),(1719,102815747006615),(1720,1693540393512763460),(1721,1117021358837637188),(1722,1035930177400332346),(1723,1144053410217951452),(1724,8634040113372949299268),(1725,16913350765),(1726,1117010363855863903),(1727,138552223965370),(1728,9298276034514290409540),(1729,1135035757280305188),(1730,1531363525510807620),(1731,9150539893506237300798),(1732,9408830389920309264538),(1733,1612349146919657510),(1734,1603420021513486404),(1735,102265185853589),(1736,112161260331164),(1737,990912328102305951),(1738,14698274978),(1739,58830449311803),(1740,238048428498969),(1741,129758144225455),(1742,9372081025208846598270),(1743,1720501515855061054),(1744,9371999958764675776670),(1745,1603421121025130564),(1747,9372081025207638753406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475947,get4 s2475947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c464868110f5 0x1cfc4fb87328d03 0x27de11c85468e67 0x4419e806503e1) (w 0x364c4fb8a051402 0x88446349f79402 0x27da6d2c8d511a6 0x27de1c182ef083a)) (q (w 0x15326d4c42b00f1 0x1ea6d5c4990536 0x16c246ec23911ba 0x1f43998dad8a5a) (w 0x101400884af0676 0x36ac46e85470c36 0xb245008d930856 0x10744fb82ef0706))) (q (q (w 0xe0e5d7825a85df 0xaa30dcd7b141d 0x1e346b847338852 0x23763a5890d12c6) (w 0x17ea177c73305dd 0x107417747338a56 0x234c47a887a85df 0x261247ac88d1192)) (q (w 0x8e430e498584fe 0x22dc20c88c893ef 0x215a507c8cf113a 0x96a6b8c88301a6) (w 0x1d920a1c1410286 0x10142d84dab9316 0x16c26d7c4890a8e 0x79c2a4854d0762)))) (q (q (q (w 0x12ec4594db19b36 0x36d60f3854c9b67 0x23744f68a371199 0x36dc51b88a69b6f) (w 0x15fc46248dd91ba 0x285c4874db78b0a 0xb2c47a4db98bde 0x2234469887b04f2)) (q (w 0x36ee24d802a91eb 0x22326dec2d11111 0x163c4754dbf85a2 0x370644688c9119e) (w 0x4143d9815d0201 0x22cc6de89a882bb 0x363e6c7825a9b87 0x15226e2c1e50a99))) (q (q (w 0x18ac30f4dc78b32 0x1fdc6b988a69b93 0x17343c389911b1a 0x10c44534d739b02) (w 0x35ce6bd8d729b97 0x8026e6c321083a 0x18546368549045e 0x2c5c5a38c6909aa)) (q (w 0x374603f85b09b9f 0x15320f0c5a303c1 0x12626e9c5470466 0x375608f8599080a) (w 0x25543058b0d1b7d 0x361a6dfc5cd0f0a 0x36fc4458d7d05ba 0x108c20e859b184e))))) (q (q (q (q (w 0x13546a24c278af6 0x37540408c270b62 0x151c2a68dd303e2 0xcf4500806300ca) (w 0x373420e842b0056 0xe22d8c2ef0642 0x1c30140a7814e 0x1ee26c3c3ad184f)) (q (w 0x1dda6dfc201102e 0x36fc2974dcd8492 0x17f463f84d30c2a 0xcf4031811f0932) (w 0x10745008dbb0856 0x36ec2fe86290b62 0x14dc411411f8b62 0xa463658d230522))) (q (q (w 0x365a29bc5c71a45 0x208e44588cd09e6 0x264429b82910a1d 0x173413a87870f76) (w 0x147c0cc819b1046 0x126431181070b5a 0x2804177832109aa 0x7d40408603054e)) (q (w 0x1e46bb807f00ca 0x10ac20e833d023e 0x14ba08fc5b11b76 0x47c63f82ef1b9e) (w 0x36ec2fe8629083a 0x206c6ca411f8b62 0x22844d5889083eb 0xb2c6084291914a)))) (q (q (q (w 0x21d22d8c8830a6f 0x2e5c4374823949a 0x80c2dd4c1190b6 0x2a5443142038b86) (w 0x2a544304c7f9166 0x58c24c4d779162 0x35f66be88d49b2f 0x221a6cbc16b1b2d)) (q (w 0xb2c4474dcf85a2 0xe605680389baf 0x2b63f98a7d1111 0x37026ecc5550b79) (w 0x1e92340c681156e 0x277c4bb47a58366 0x95414180ca93bf 0x18c6bf8ab784b6))) (q (q (w 0x186c38988aa9b83 0x69c0ca854d0bf6 0x1942158dc10336 0x47c190833d1402) (w 0x1b0436c869e8e27 0x1e946e0c2cb04e2 0x1c4e20e87129bb7 0x189420e802b0bf9)) (q (w 0x107419d4ddd823e 0x47c6ee87130a5a 0x37762158ab68e27 0x223c4658c4d10f9) (w 0x23145b788769bbf 0x232c5b7887c9bc3 0x186c3404de3911e 0x6542a685fb1b3a)))))) (q (q (q (q (q (w 0x18c6bf8ddd034e 0x13c468e461b80ca 0xc84500861a8d03 0xcec296833d0e26) (w 0x2046ea461b823e 0x7c42a6842b1b5a 0x235a0f8cdd30a8e 0x16144c64d9d9bbe)) (q (w 0x3756464887b1ba7 0x186a3ebc0830fad 0x1ffc459461b883a 0x38a3ffc4bb10e2) (w 0x9245f840e39b2e 0x2b43d58ab50cd2 0x108c0f885fb0ffe 0xc8419d852d1bc6))) (q (q (w 0xf2416182a70e26 0x47c30182c5000e 0x2b620e861b1b76 0x47e45288e31189) (w 0x22c443889751165 0x1cfc586876283e3 0x186e0cb852a8793 0xc841e48d031ae5)) (q (w 0x2b4500842b01da 0x1c8c34087628793 0xa740ca8ab68d03 0x23245d088ce8e27) (w 0x1e7c3b589c310f6 0x35ec284890d1322 0x1c4c15387238bf6 0xf2429686811a06)))) (q (q (q (w 0xc8419e833b00c6 0xbbc500842b01da 0x3e412a40ad815a 0xac05642ef84b6) (w 0x7bc15240ad883a 0x1a0652688768793 0x3ba389cd79116d 0x1e46d040ef81a6)) (q (w 0xcea39fc07b00fa 0x238c45247ff8a5a 0x22e417b886892eb 0xbde465887d113e) (w 0x133e46582d7099d 0x280620084050a55 0x25e653e857f12f1 0x1532526c11b0549))) (q (q (w 0x15fc68b42998532 0x35ce2a98bf189e6 0x233a66dccdb1b1d 0x2fc44554d7989e6) (w 0x2fc66bd88cf113a 0x2b26c7ca8310f5 0x28a455d40ad8852 0x21b43d288969b2f)) (q (w 0x35344334da190fe 0x16ac48b87a49b77 0x232c43e88d1111e 0x377e165888c9bbb) (w 0x2ada6f2c1b310dd 0x104c4484de7975e 0x37ae2478c4e9bd3 0x22c445981b31b15))))) (q (q (q (q (w 0x1c1774ded90e2 0x37c61688dd69bdf 0xa7c151823103e5 0x12b603284ac9be7) (w 0x22da5e4c00d1791 0x23526fac89d068e 0x53c0794df785ae 0x13ec28a414f82b2)) (q (w 0x35561568d5489f7 0x16ea6fcc7610f59 0x23ac4404dfb9726 0x26444b98d189bfb) (w 0x38060bd84ee9bff 0x15ae199856b0a11 0x23921b2c20d06c9 0x2ed632982b7176a))) (q (q (w 0xf6a701c17b09d5 0xcc28c4e05875a 0x79c0334e07806a 0x6c42cb8aaa9c13) (w 0x239465886528363 0x13ba705c4bf0982 0x194a706c08f0116 0xefc1f94e0f8ad6)) (q (w 0x26440be8d4709de 0x38463c78a290f0e 0xa7c14e81171c11 0x38245a182c09c13) (w 0xf861f085148583 0xc02588c00d1621 0x742704c08b011a 0x5dc2754e13808a)))) (q (q (q (w 0x385e21188b49c2b 0x153252aca5500cd 0x221a70cca55075a 0xd1c1b94e1b92ee) (w 0x387604780891072 0x151a70fc4bb1125 0x4c0654d879b0e 0x29ee53d84989c43)) (q (w 0x2eba711c231053d 0x15442f84e25875a 0x38a624e80069c4f 0x28ba715c2cf11c9) (w 0x3862517c89f0662 0x22da716c1a7032a 0x8844554e2f8442 0x4e409d82569c63))) (q (q (w 0x38ce0f781988277 0x2a4a71ac00911d1 0x91c1c54aa5954a 0x38e606188ec9c6f) (w 0x18026a9c5fb1aa5 0x13c45384e3b8c52 0x38fe47088a09c7b 0x390624e8cd90bfd)) (q (w 0x127c721c8ff0c01 0x302c4724e4591da 0x16f2605c5890b66 0x2c642c48aab043e) (w 0x343b8421f922a 0x391e173848b0022 0x392645b89771105 0x1ea725c4d10c39))))))) (q (q (q (q (q (q (w 0x207a726c2e513ae 0x38744184e4f81b6 0x15445f74e1d9082 0x25cc3658c87051a) (w 0x12f44744bef855a 0x22046f28b529ca3 0x39563d288c69ca7 0x395e03183d914f5)) (q (w 0x40a3a4c7491119 0xb1a0b4c15f02d2 0x2b12107c8fd041e 0xd2c48d42c78492) (w 0x2bd45554ac5869a 0x396e1d8878a9cb3 0xb7a403c4f9100d 0x1fc2d642df88ea))) (q (q (w 0x2e5443b44758102 0x397e27888de9cbb 0x12343c54e61910e 0x5243584e639202) (w 0x52617e82ff043a 0x87610a813500cd 0x22021bcc08106f1 0x297c42b46b18866)) (q (w 0x15f44584a5f9106 0x399e0be88629ccb 0x39a646287a510ed 0x21aa735c3ff076d) (w 0x9243344e6d9506 0x321c16586b89cdf 0xa3a35cc249055a 0x1a5c0d146cd8d9a)))) (q (q (q (w 0x1da2738c70b0d2f 0x15c46e24e738eb6 0x26ba246c901091a 0x163c44f4e759236) (w 0xb74440458f9132 0x39e60c9803a9cef 0x31c141846d02b9 0x39ee4c587a482bb)) (q (w 0x2946219819b14a1 0x1e745918b2b12fe 0x31344374e7d938a 0x1e742788e6e9cff) (w 0x2392737c561190e 0x191c3188945144e 0x9344c18ab5043e 0x1e743cf87a30656))) (q (q (w 0x13c42f58d1d12be 0x162415a8c029d03 0x2a0c50489c30ada 0x1b643b6879d144e) (w 0x3a02741c271048a 0x2c8c4bf8e85833a 0x158412282711d06 0x220c43588810ffa)) (q (w 0x3a1e73787c5105a 0x22342978ddb10f5 0x19f444e4ddb9d0e 0x35544374e87916e) (w 0x2a0c3a78abc9d13 0x376e2118dda9d17 0x3a364568331113d 0x234273fce7f1101))))) (q (q (q (q (w 0x38da747cdb70afa 0x20ea71bc03d00fa 0x3a46310861d06f2 0x15e26edc41d1bb5) (w 0x2046e84e9387b2 0x3a562c288d69ba3 0x219c3f88c750f05 0x2bbc74447f1848a)) (q (w 0x191c03b887495df 0x158444385eb0f46 0x302a63acddb1192 0x2af4704865307de) (w 0x27344d68e070fce 0x264448a8a290db2 0x1b0c36286c10556 0x2dbc13882cb0d7e))) (q (q (w 0x15942b181b30f4a 0x13c45bd47e789e2 0x21f46edc58511d6 0x161425d86f69d13) (w 0x1b6450c8a089d2f 0x1b0c3608b19043e 0x1e9413882a90556 0x9143f488211bc6)) (q (w 0x3a243f38dd31bc7 0x374c43547e78a62 0x1f9e3f3888f1ba7 0x2a0a581c5531605) (w 0x2cc53a4e998aa6 0x3a6e10b825494eb 0x2c523f3c7e70a5d 0x38146134a8f951e)))) (q (q (q (w 0x2b16562844a962b 0x376c4418a8f10fd 0x840e84a8f8b0a 0x9141388bb1008a) (w 0x13dc06c86310c9a 0x2d8c5e58a9509ea 0x1a8c4c186691452 0x367c3d587af1656)) (q (w 0x20443ec88b10f6e 0xb7421188cb1082 0x229446588750492 0x14c43f38369110e) (w 0x2cc01f8c7683a3 0x10c23f3cbcb09da 0x1f9c1ba4c2b9856 0x1bec4c18a29086a))) (q (q (w 0x85c2ff47e79656 0x31de24e8901000e 0x3a463128aa51d21 0x74663a852f03a2) (w 0x31d62f280fb08e5 0x74274ec5df0715 0x244c12b41d1883a 0x2a409980ca9d3f)) (q (w 0x3a8e10a80669d43 0x95c12c8d7f0439 0x11bc2f3421d9d42 0x3a9e6ea88d69d4b) (w 0x25fc0cd842b1231 0x15842f6879d1646 0x3aa644088a5055a 0x3aa2755cbfd0f39)))))) (q (q (q (q (q (w 0x9140234ea99cfa 0x18c474080f30c9a 0xcac126824b1642 0x271468e895f0f3a) (w 0x34c0be805b09e2 0x1ff441687c504e6 0x214a02dc8830ac2 0x271443087a30c8e)) (q (w 0x3aa67548853910e 0x225a73fce7f1149 0x11bc73f8e7d1652 0x39f60e885e71d52) (w 0x39fc737805b10ad 0x214c73e82830846 0x3a1a02dce7d0506 0x214e464846708de))) (q (q (w 0x303e02382a9181d 0x3cc34f82ff191e 0x25644c786d916c6 0xda435f86c50d82) (w 0x22dc743890b01a6 0x23240be884d0fca 0x108c13982cb0492 0x7442f3885310ce)) (q (w 0x214e02d88ab111a 0xb2c73dce7b0ec9 0x214c141887b10ce 0x16e02d888d1192) (w 0xe2619f84090711 0x214e124827311b5 0x179a46dce311159 0x262c4294e318506)))) (q (q (q (w 0x39fe1bc86229cfb 0x1134190803f14f1 0x263c35a843101e6 0x214c35f86c512b2) (w 0x3a1e0be80d304e6 0x44a596cb2d1141 0x3a4402d4ea98d0a 0x345e2a98d1680b7)) (q (w 0x22e4465867d113d 0xf342bb4e91915a 0x2284429885a9d5b 0x3ac62fd87769d5f) (w 0x303a4eec28313b9 0x3cc64782ff0eca 0x25644c786d916c6 0x34c35f86c50d82))) (q (q (w 0x223c6eb885304e6 0x22e40be88510fd2 0x303e02d8869115a 0x303c752c2831d49) (w 0x16c74881d106d2 0x1eac4c18d76981f 0x37c46ed8d9f0f6e 0x12ec58f8ada9bb7)) (q (w 0x221c44188570b0a 0x3a94607805b1bb6 0x376c6074b1f83a2 0x2c7c547405b80b6) (w 0x1f9c3d74a8f981e 0x367c19882830f56 0x1edc44b805b0826 0x221c45288b11b9e))))) (q (q (q (q (w 0x108c6078b1f151e 0x164c0dd8d8a80b7 0x112425c83a28f6f 0x2392189c6b50626) (w 0x6dc28b43a38b0e 0x5dc27441b78b12 0xc0a547c4bd0fcf 0x139a58fc08b011a)) (q (w 0x13942e24c0f8816 0x81e0ff82071456 0x170c515c4e50601 0x23940db862c9b9f) (w 0x9a0dbc6530ca2 0xc5c66e40278432 0x325e1de8c96862f 0x37c24c9c4011325))) (q (q (w 0x111414a4cdd850e 0x37c62888e8e9bb7 0x10e2726c5a31c99 0x1945ed4439801e) (w 0x324e0f78c9297b7 0x2d3a00ec01d0085 0xd345e8404399ee 0x2f4601b8e36969f)) (q (w 0x1df253fccf714fd 0x33dc662477d9356 0x7e00f83ea998b 0x29921f5ce091769) (w 0x8c42a78d9b079a 0x13640e4852b0402 0x392c63489a50c3a 0x22c00e4bb58b36)))) (q (q (q (w 0x33f613e8cfc803b 0x1a7a71bc5611d05 0xf4c123469f84e2 0x3a0e2be88a69c97) (w 0x1ca2747c00f0ee1 0x1ca60068011001e 0x3a3a748c57d1a2d 0xe7a747c00d0022)) (q (w 0x1d92759c7170aba 0x2b7a75ac86f0db2 0x1e5c4bb4eb79bca 0x31344384eb992c2) (w 0x1df451385749d77 0x245435a86d9128a 0x1b0c36286c10d4a 0x15d612287a504e2))) (q (q (w 0x207441b821b10f6 0x1b0e73788b7109a 0x18b40be866b0175 0x9441278bb109d2) (w 0x10c42198c1f19ca 0x260c3348a2912de 0x25dc3ce87a11656 0x25cc5518e9e8d8b)) (q (w 0x134c25786c29d7b 0x214a361c05b09aa 0x23ea557ca95155e 0x86c2ba4ebf9236) (w 0x20943fa88550e4e 0x21c22bacd0d155e 0x22cc2be85531d16 0x1b0c3128575154a)))))))) (q (q (q (q (q (q (q (w 0x16c25784d309aa 0x36741108dd48aeb 0x37c44c646c38aea 0x36bc6c34d9d9bba) (w 0x377674b8de29b5f 0x36746ee85511b5d 0x1b0c3ef87d71d12 0x21c2361c05b0aea)) (q (w 0x27643d586c10f4a 0x16c25786c31172 0x26472745758aea 0x1ac42258449033a) (w 0x2c8c595898312fe 0x1f143fe888d1c6e 0x3a2a358c883105a 0x2a94444857d0aa6))) (q (q (w 0x86c43586b10c4a 0x12bc26984d5159a 0x246c28b46b180b6 0x11241a6834b0a2f) (w 0x1eac4c18ab51796 0x223c2c282d70c22 0x1f1402d84af0d62 0x15d62ba8883105a)) (q (w 0x11bc2a9871f112d 0x189455289e9118a 0x2abc36288611192 0x16c25788b10492) (w 0x1fca358c8a5110e 0x1ac446586c396f6 0x16c2578575110e 0x1ac655788628aeb)))) (q (q (q (w 0x2dee3128aa50bf5 0x2d6a6cec4f10ae9 0x13a404c840b02fa 0x112c5d88a8f09ce) (w 0x2cac4c18a290866 0x232470d879d0f42 0x86c5bd88411022 0x12bc26984d508b2)) (q (w 0x1a241548bec96b7 0x13dc63886350ca2 0x2ec418780d916f7 0x28a45e5844919d6) (w 0x1ea43d789830d96 0x2d6c46587f30f56 0x1f6442088b1110e 0x15d46ce8811114a))) (q (q (w 0x16e02d84af08f2 0x1b1c2bace5510f1 0x2d6e44582490b92 0x1d8410f8bcd1d65) (w 0x2f2e2a9857d121a 0x7825e6c05b16b5 0x78624489010bea 0x9cc42986bd1985)) (q (w 0x13c45e6448982fa 0x275a02dc05b118e 0x183430482c90af6 0x2f362568e928d7b) (w 0x14545d5834b0669 0x391a4eac4f113aa 0x24b45024bed85ca 0x36be1d885a11b3b))))) (q (q (q (q (w 0x7b472683b30a9d 0x10a46d443b38b46 0x378e08d83c91bbb 0xece1d9811d1949) (w 0x20dc652c2e71bc5 0x17f270dcdaf0766 0x12bc65a4e419c82 0xc401989949c8f)) (q (w 0x8fc2de4e4d806a 0xcac05a8e509c9f 0x330c54a8ccd1556 0x2c844c18ab50a12) (w 0x10ca728c0d31646 0x2a3c60180b901de 0x2ab420c40ef82fa 0x190220cc57d0826))) (q (q (w 0x38043294aad868e 0x16f454b83029c03 0x135417386209cab 0x13ee1a584fa9d13) (w 0x3a5e2098ce70b85 0x3ace169823f0601 0xa820f9cc4f03e5 0x1d3c54142a18922)) (q (w 0x21f44078df10b56 0x2322248c8d711a2 0x36a4178467b8cf6 0x25ec627c4291b2a) (w 0x36c45a14ec19d42 0x3b025a1c1a7042e 0x2d0c3f182550506 0x10a43fd4b43857a)))) (q (q (q (w 0x1fee2e5805b1686 0x23b455b8db11c59 0xaf468582a3022e 0x232a6d8c1ef0026) (w 0x2c8c4aa88e1126a 0x3a9c2f6879d0f2e 0x46c6538b13054e 0x24b42bd87df0932)) (q (w 0x29542a88e93079a 0x7bc0cd81a51c5a 0x172c02d87fb1b62 0x236e46d88a48fbf) (w 0x70c11a82371519 0x1fec0f787df0332 0x34823efc5cb00b6 0x1fee1b281a7042a))) (q (q (w 0x142a470c6251549 0x9141388b231d0a 0x1584278870d1c6e 0x1dc4042801b005a) (w 0x238470d84291a3e 0x1f7c2e5805b0856 0x3c2458de291c3 0x36bc4708a558766)) (q (w 0x1f7e2e5805b0fbe 0x19403083651bcd 0x1842470cdf30546 0x123c0764a8d9b6e) (w 0x45c55b81a7042e 0x16c15e87df11c2 0x21ba6f3c42b0b96 0x386e45688a71606)))))) (q (q (q (q (q (w 0x232a546c4bb1519 0x1e5c4aa89db0922 0x12466bd8ea70bd6 0x2a326f3c7df1bce) (w 0x65468582c9146a 0x15441768ab70336 0x1f7c00985fb01da 0x379c2e5805b057a)) (q (w 0x24040d28ab6946b 0x3a2a546c013093e 0x1544465887d1be2 0xaf454680ed146a) (w 0x1f7c2fd85cb00b6 0x2a445414a359bce 0x28d42484de7942e 0x348455b44918fbe))) (q (q (w 0xbb44808c770422 0xaf431285ff0c02 0x31de1268634946b 0x90c39c80ef09dd) (w 0x5f472a8e51047e 0x199c426886704e6 0x25fc46240ef9c9a 0x24343ce8a0f142e)) (q (w 0x1c3c38a8b2b126e 0x283e12b80b30866 0x34862be8e8b10f5 0x17cc46785ab10f5) (w 0x1c3c59589370f3a 0xe2a33dc67b0866 0x283c01b833d08de 0x28140088367048e)))) (q (q (q (w 0x19408d8ea105ca 0xd940d388e1053a 0xa9c12a819b0ff6 0x35ec3d380b30cf6) (w 0x172c02d8491146a 0x15f407747fb8fbe 0x399c34040ef919e 0x308c5478bca8d03)) (q (w 0x191c4a286810afa 0x260c55a8b191452 0x1e743cf87a10f46 0xcac72680ef0be6) (w 0x3be6bd85fb0e46 0x914014c0290f05 0x21d44648861142e 0x233a077c0ef118a))) (q (q (w 0x383c47247239a42 0x12e425e85891646 0xad454f8e8b1c6e 0x218c42288770566) (w 0x28a454748e19c9a 0xcac047840b1796 0x238c593879f0f42 0x199c470857d142e)) (q (w 0x17ec333c7231c9a 0x934125862c91c3 0xccc195865112be 0x232408f82b3056a) (w 0x23843ec88111082 0x1fec137828301de 0x28d46bd85fb08f2 0x1f7c2e5805b0922))))) (q (q (q (q (w 0x9645918746823f 0x19ec2f980b30f3a 0x25fa33dc5fb0e46 0x95c0cd80b31502) (w 0x1c8c33d82a704aa 0x199c077467b8bf6 0x17ec33d826f0506 0x160c66b40ef9af6)) (q (w 0x28a431a8a83151e 0x1e7c3d0824d1632 0x25d450b832b12be 0x210446288751192) (w 0x60c07787d91022 0x35ec2fd8479023e 0x172c02d8491146a 0x15f46f340ef8fbe))) (q (q (w 0x229445388ab10de 0x124451a8d7b01de 0x3be3ef85cb00b6 0x99a08fcdb11685) (w 0x92c651449195e6 0x2cac3348431049a 0x16c08f8e2e8ccf 0x3bc45c88b10b96)) (q (w 0x47c0f888b8823f 0x377400c411f81de 0x1d1e6d7867b94aa 0x61c73847df8766) (w 0x34d4403892b073e 0x1d84195897f1506 0x10442058b231632 0x2c9c3ce879f1a3a)))) (q (q (q (w 0x35ec73288b71496 0x13c43ef88b3146a 0x3bc45088b1023e 0x3be2e5805b08f2) (w 0x236c46485611429 0xa861508db4823f 0x27621cfce451c81 0x108c07747df95d6)) (q (w 0x1fee74c887481df 0x22644318d4d10ed 0x399c5c984ec91c3 0x21fc655886a92eb) (w 0x2b60568b14941f 0x232250ac27310b5 0xb5c1344a35938a 0x2a0629889dc94ab))) (q (q (w 0x2152575ce771d6d 0xf3c1234af382fa 0x21b21c7c391071e 0xf3e44b858f131a) (w 0x27622c7ce230545 0x211432f498d9572 0x15e232fc7dd102a 0x21825a1c06300c2)) (q (w 0x38bc4584bcb8442 0x7a4214807a9947 0x34861528cd78856 0x2ada58ecb1d0c19) (w 0xa7408b811d06ca 0xf3424c411d853e 0x36c65d78297004e 0x36d60d985851475))))))) (q (q (q (q (q (q (w 0x235c43d8b03119d 0x379e27c853e9bbb 0x149a5e5cbcb10cd 0x148a201c5250806) (w 0x148a707c3ff07f6 0x2262711c527105e 0x37ac4804e2d8c82 0x180c14c84989bd7)) (q (w 0xa66160856f075a 0x127c47681e70541 0xa8624e8cd91202 0x14ac6df81971499) (w 0x16bc66b8d0a8583 0xd8c39f82c11c5f 0x3bc14c842b0852 0x65c5268c349c6f))) (q (q (w 0x38bc526c525037e 0x38dc29684290e7e 0xa66077842b0532 0x472717c57f114d) (w 0xa6614c849d19b2 0x3a3c3948b29106d 0x38de1b18dbf0b3e 0x3a6afcd5f1b7d)) (q (w 0x357c01e89d70b3e 0x378c2148e370a5a 0x3a8a2cfc42b01de 0x45c24b829d07b6) (w 0x16bc6908cd703ea 0x3bc39f833b0582 0x167c2b9842b0852 0xd8a720c4170532)))) (q (q (q (w 0x39067208e458852 0x149c29182370b5d 0x335c129829c846f 0x1cfc52685af03ea) (w 0x14b42f1823706aa 0x189c077859f1c82 0x38da0fac2990856 0x3bc6f18c810022)) (q (w 0x248c2d7459f8856 0x10a439f82c1091e 0x10ac2cf8e4501de 0xb0614c81f5179a) (w 0x44007803d1abd 0x10ac6f18c810b3f 0x123c64f85ae9247 0x8dc1aa873f149a))) (q (q (w 0x2f34160852d1246 0xa6421580ef03ea 0x10a44eb807c83eb 0x47214cc42b0b3a) (w 0x2eec44c42c1857a 0x16ec2bf8db29247 0x102458c895513b2 0xe941ed879f0f2e)) (q (w 0x4741538baf0bde 0x369c5f885731af6 0xa64214833b0582 0x2f3208ec1f501de) (w 0x229a14ccb470542 0x276470f8b29193a 0x255424782a503a6 0x17ac3cf87970ec2))))) (q (q (q (q (w 0x37ac6bd8da717e2 0x7d4077811d0532 0xb5c6a88ddc823b 0x235a14cc7131af6) (w 0xa6445688d111c6 0xc8419e83d701da 0x1f459882a716d2 0x100c1ac842b0852)) (q (w 0x14b419383f90b3a 0x3bc0418081023a 0xac5b4429983ea 0xfe414c8a05002e) (w 0x4742968359064e 0x7d4041808101de 0x36b471b411d8846 0x365401e87b91abe))) (q (q (w 0x149a0fac42901de 0x5ba01dc03b007a 0x23b214cc0e50302 0x7bc30182a3022e) (w 0x182a150cb45091a 0xa8a160c53d1bf2 0x313c19ec197057a 0x8e42d74713823a)) (q (w 0x72408d87128f73 0x313c15087b90a4a 0xcf2389c11d01de 0xd8c6df852b0236) (w 0xa843dc87130a5a 0x10ac62780170846 0x1492150c11d01de 0xcf671181c9124a)))) (q (q (q (w 0x10ac211807903e9 0x1cfa0fac2a10852 0x3bc0fa84290856 0x364c013854c83eb) (w 0x46c0f782a31c4a 0x21f2389c0ef067a 0x1a0460e873f9736 0x1e5c3d189550c8e)) (q (w 0x35ec6ee82a70bda 0xd8c0cb846f0546 0x1c4c3dc82370a4a 0x108c2f085e304de) (w 0x3bc19e811b0c4e 0x7d400b82a10592 0x36c470c4713823a 0x324c28f8199042a))) (q (q (w 0x108c71b811b0546 0x4c150811d03de 0x1c4c29681f5002e 0x30846e5421581de) (w 0x387c5918b2b0662 0xa9c2f78b1d0f3a 0x14ac08d81970546 0x108c1b18e1b1b7e)) (q (w 0x1ee46bd8da717e2 0x5c00982c9042a 0x1c4c296811d03ea 0xa8a0fac2a101de) (w 0x20417841e383c6 0x4740fa82158106 0x7d62ce892c823b 0xa86279857f0581)))))) (q (q (q (q (q (w 0x22620fac3b103e9 0x2f7449142c18afe 0x1c4e541887c8a3f 0x20450284951a61) (w 0x4740778a010106 0x8bc11985248f73 0x7ce0f982a49247 0x10ac21487d30239)) (q (w 0xd8c40b47d38846 0xa9419e82390a5a 0x319a492c00f03d2 0xa941e481970b5e) (w 0x1f4c492807f02da 0x3bc2148423092a 0x229a08ec7b9023a 0x101429147b99c5a))) (q (q (w 0x1fc0f947d38802 0x24966218c2083e7 0xd762d2835d0a45 0xd7419e8a590021) (w 0x2c7608e80ef0076 0x2cc608b8297156d 0x1e8c4368d9910b1 0x22725cdc5eb1652)) (q (w 0x30423f8c87b0fe2 0x17cc3d186471736 0x22725cdcd7b0fe2 0x1e743dc85f31842) (w 0x1c54595890d0dfa 0x28222f9cd7b0866 0x22ac4e18a919522 0x35ec2f9886f1bd2)))) (q (q (q (w 0x2e6c14182590166 0x7d459882a3054e 0x100c0cb819314de 0xc9c19f86230592) (w 0x3bc08e85a50a46 0x29622f9cb1d001e 0x13cc68b4b1d85ca 0x166c5cdc72f1663)) (q (w 0x80474787290af6 0x2c745028bf18022 0x14b421580ef023a 0x3a8412b4c4f81de) (w 0x45c14b817f0206 0x293c28f41178096 0xa8c19f82a70fe2 0x66c0c981950a56))) (q (q (w 0x7d408e85a51232 0x4ec0bf429781de 0x37fc3b58a088277 0x229c4378de91156) (w 0x40c07781f5052e 0x108c07381170276 0x188c2ec85db1af6 0x16944d181f514de)) (q (w 0x14b40258c4f001e 0x3bc58e842b0be6 0x4401d40e7823a 0x39c26980ef1b2a) (w 0x169c5264117823a 0x1e5214bc00f0916 0x10ac08b45f38506 0x39c26980ef052e))))) (q (q (q (q (w 0x310c5044117823a 0x216a14bc5531842 0x1fc643788911a9a 0x14b42698d9517e1) (w 0x47407380ef022e 0xd8c2d38816949b 0x2272527c017001e 0x29325f8c87b1b76)) (q (w 0x45c2968a4f0856 0x3bc07384d109a6 0xb9c0f940e7823a 0x346443d41178236) (w 0x2c643ce8dfb1506 0x10cc38a8b2b121a 0x1e6445541f39af6 0x96405981f3114e))) (q (q (w 0xaec14c85f30506 0x108c15381d3032a 0x10ac08b829f054a 0x188c58b86250af6) (w 0x1354173811b1d12 0x39e077811d01ce 0x388a08bcd390f4d 0x3952526ce0f0636)) (q (w 0x2f92621c24502fa 0x32aa4c5c90b1316 0xb2c566474f8e9e 0x104c39b84ee989f) (w 0x3206591897e98cf 0x324e26984d50021 0x39fa633c17d18cd 0xd8c2914c9d8b4a)))) (q (q (q (w 0x16ec5418c06993f 0x335e73e8764980f 0x22344338d178596 0x37ea68cc8b710f6) (w 0x1e7c58c87611252 0xc6c2914d319b72 0x34e60bd82fe8637 0x21ec4468cd710cd)) (q (w 0x156c4694cd7916e 0x30942e64d51919a 0x31ac4364c258aa6 0x36b638b88ce9abf) (w 0x36b44e18929121d 0x10ea487c9730eba 0x8647564dad8b4e 0x36ce5e288c89b63))) (q (q (w 0x3c0f4848b0539 0x36ee0bb8ce683d3 0x26aa07dc04b01f5 0x36cc4434dbf86de) (w 0x372e3498a209b67 0x2882652cca51791 0x15f447d85bd03fe 0x37761df84e69443)) (q (w 0x2f56613800717a9 0x37ae0be82731985 0x249e29e89271385 0x26ba6fcc48910c9) (w 0xb9c3114af595ea 0x125624a8d209bff 0x1c743a88ebf0895 0xd2c1a688490fc2))))))))) (q (q (q (q (q (q (q (q (w 0x34862be84f9160e 0x1224ac2e50929 0xb2c06c8267030a 0x1bb468882750492) (w 0x37746728ac7066a 0x1e1c4c88553146e 0x28a43c2836f11e6 0x20143e685cd0f1e)) (q (w 0x12bc26888a11102 0x35c6014ac7883a 0x21ac0108a090342 0x154c51b855d0656) (w 0x1cca06bc21b1a52 0x290c06b4d118352 0x1e3458c89911762 0x25644b7878f1452))) (q (q (w 0xdbc2258c1f0f0e 0x13b270cc5cd0f0a 0x104c1a28a411b76 0x28a45b88e189b77) (w 0x2b1c2e684af0f1e 0x2ee46e64ac7892a 0x386644185cd0f0e 0x2b1e24a84d1158e)) (q (w 0xcfc70dc8171b29 0x2b1c4598e1f8892 0x12bc2e6878506de 0x21e2563c5a709a2) (w 0x2ec428580d90042 0x1d0c6ee832b0896 0x258424386b51452 0x212440c82490d1a)))) (q (q (q (w 0x22a445a84af1c4b 0x222c466855309e6 0x107456384d1092a 0x1bb41218696958f) (w 0x275454185bd030a 0x34a451b857d11f6 0x264445388a50aa6 0x1e3448a8b190f0e)) (q (w 0x251475f46978b9a 0xcac24a8dcd110e 0x24544c885fb146e 0x1e3c5148b710f1a) (w 0x112c3c3895912de 0x1e141b784af0d2e 0x2756563841d0b9a 0x207c2b2819f14e1))) (q (q (w 0xd2c06d80d9036e 0x2ec44a28b63033f 0x112c60f89d5118a 0x86c34b896f0892) (w 0x24543c389590bf6 0x2dc43c2836f0f1a 0x2b1c2e6878f1452 0x35720dbc41d095e)) (q (w 0x102c2de834f0486 0x30945d585530656 0x32e47488bb115c6 0x1f4445088b31cca) (w 0x28a45b881b71162 0x1e3c4c88b19122a 0x17ec2e687870f1a 0x1344563841d095e))))) (q (q (q (q (w 0xd4467289fa836f 0x198433686f30176 0x2a5460f844911ca 0xdbc22580d901b6) (w 0x16a336c5cd0f0a 0x6dc20e84d1092a 0x19a43b641b7958e 0x924209886f1412)) (q (w 0x28545168eb4892b 0x14b42f9885b165a 0x169c16584951122 0x220427985531142) (w 0x39c07784d1114e 0xa5a24ac41d036e 0x1bce43582978826 0x21fa38fc5530e3d))) (q (q (w 0x300c50446f38de6 0x9c45138bb113ab 0x1ce43b6820b048a 0x1f24400886d0c8e) (w 0x1c7c2e486690cca 0x1c7e2a984f30492 0x260c13389f10891 0xd1447349f18d82)) (q (w 0x112451380d90356 0x191c13482670682 0x1db43ba86c11306 0x1c7c379434184e2) (w 0x81415b43458436 0x220c54f88568de7 0x289c09689d48e3f 0x1b643b6820b048a)))) (q (q (q (w 0x199442a87bd0fea 0xb2c1248aaf13e2 0x169c10d855309e6 0x25cc52549d58f8e) (w 0x1d9467d86d70c4a 0x21c442e82cb067a 0x14b42f9871f13aa 0x39c24a84af068a)) (q (w 0x3bc26884d309aa 0x17fa1a2c1b7083a 0x35ec31285fd1c52 0x9241a08a410aa2) (w 0x226443b82450596 0x20543ee821b095e 0x10740738889108a 0x1ac21a0c4d11166))) (q (q (w 0x22cc44483410be6 0x3bc26884af068a 0x6de20e81b701ce 0x25cc1b784491c91) (w 0x7ea1a0c7870f0a 0x1b120fdcbb1151e 0x845ee434589e2 0x25cc69044958656)) (q (w 0x233446988b5142e 0x1b162a88d868d63 0x134445084af1a1d 0x9d45a9471f883a) (w 0x31b40d489d58596 0x27ec19f871e93f7 0x22042e6878511e6 0x1c7e20e81b70766)))))) (q (q (q (q (q (w 0xdbc2d184af1c3d 0x300a4fdc1b70f0a 0x343e5138ac78552 0x9146b385510b8a) (w 0x224c1be8871015a 0x31b4292833f0c82 0x9d41658b530352 0x23cc3c686fd1632)) (q (w 0x1f443c886470f0a 0x220c5d884d11012 0x12bc63481e113f6 0x13442d183b30436) (w 0x2b63c78a29036e 0x6dc05686191549 0x21e2056c5cd0e3e 0xcfc63681a9170e))) (q (q (w 0x23cc45a84490596 0x300c512437d86de 0x9c451382a91b0e 0x20643f0824518d6) (w 0x1c7c0f08aa48e3f 0xecc44585a30436 0x1da436a8bb110f2 0x222c257837d0e6a)) (q (w 0x2b40db84d10766 0xab459c85ec815b 0x22d444588d30892 0x154419f83410b9a) (w 0x31a411a8d9b18da 0xecc25780ad0c56 0x278a056c1b709a2 0x6e406c80db103e)))) (q (q (q (w 0x1e144798b5304d2 0xb2c13a82490bae 0xdf644088350f9a 0x86c26888a10766) (w 0x16c452841d095e 0xecc268841d015a 0x92c46f49e3836e 0x36406d881f09fa)) (q (w 0x220c224844b04ea 0x30fa4fdc7c5110e 0x24d41f98a331bba 0x28940f08d24944b) (w 0x6e455284f10a2a 0xb2c3d28b531762 0x112445887d104ea 0x1e3448a87871322))) (q (q (w 0x27ec3c8864711e6 0xdbc3c78a2916e2 0xecc02d85cd0f0a 0x12bc268821b036e) (w 0xfbc6254b39883a 0x15446dd866d0816 0x2a940f08d8716c6 0x2c642d1821b04ea)) (q (w 0x25644b780350f1a 0x28a42578bb10f0e 0xb1a336c5cd0f1e 0x19b45c3c34d0696) (w 0x23cc3c3895912de 0x1e3c5148b7113f6 0x16c2e6878506de 0x134410d81b70766))))) (q (q (q (q (w 0x19b601a841d095e 0x7846c385511449 0x1e945a981b9154a 0x1f445d882750596) (w 0x26442d1866d1162 0x1e4432388f30f0e 0x1e3c5148b7113f6 0x16c2e6878506de)) (q (w 0x134410d81b70766 0x278c59c841d095e 0xdf445041e1815a 0x300c0fd8be886fb) (w 0x10c454784e71bba 0x7ee4b7888d1762 0xd2c4b78b71058e 0x28a401a8e49069a))) (q (q (w 0xd044ac897311e6 0x17343c387850f1e 0xd0610d8db306fa 0xd021beca0b1c91) (w 0xecc056805b03c2 0x107425784d1036e 0x25140cf844a815b 0xdbc224878d122a)) (q (w 0x25a20f0c5cd0f0a 0xcf4636854f0a5a 0x134c26882350462 0x107407785a309aa) (w 0x31ac5f786d68683 0xab42d182cb0492 0xecc44086251156 0x6dc1a08c6910de)))) (q (q (q (w 0x19b620e80ad01de 0x107407785a31c35 0x278e2ec8d2e92d3 0x5c429285f30506) (w 0x9a418081a9019a 0x1c94363864704ce 0x335c4b4833f0892 0x9241658271048a)) (q (w 0x12bc45b888d10f6 0x18942d183b309a2 0x1074077834118d2 0x21fa4b4c1b7015a) (w 0x282e711852d13f2 0x25cc39c8c0f03f5 0x112438e898312b2 0x20b44418a0b067e))) (q (q (w 0x2c6c5b441fb8ffa 0x139c1908d5f0812 0x28a432384311576 0x1e843d18b2b1306) (w 0x107407789770f3a 0x189433681fb055a 0x2b4077834118d2 0x135410d81b70766)) (q (w 0x107425784d109a6 0xab40434a0b92d2 0x282c7248871010f 0x1344257896903f6) (w 0xecc10d84d509a6 0x3bc1a08c690c4a 0x19b40db80ad083a 0x33940108b10815b))))))) (q (q (q (q (q (q (w 0x364694855d146e 0x1cbc042802d0896 0x3c0e3803d18da 0x1e1c4c88c93001a) (w 0xdbc3c78a291762 0x12bc13a85d10f0a 0x134400c841d1d1e 0x2b438884d509a6)) (q (w 0x7ee2c48aaa836f 0x25642788b63033e 0x17343c689150f0e 0xd341a580db11d2) (w 0x28a40168bb101b2 0xdbc22584490f1e 0x134400c84af0f0a 0x3a3c2e680850036))) (q (q (w 0x134c006800f083a 0x135422c8c9309aa 0x2b438881b709a6 0x6de5ce838c833f) (w 0x15ec5db8b310e51 0xba4557861f0e4e 0x3a3c2688019095e 0x31b439780e7159a)) (q (w 0x71c01e841d01de 0x1354269800d001e 0x67c31280ad1926 0x28a429681b68683) (w 0x238c3d087290642 0xd0441b8a171652 0x67c0778c6d0e5e 0x340078037007a)))) (q (q (q (w 0x2b47478c93038e 0x107425784d309aa 0x193c1228e12815b 0x66c1b4866110de) (w 0x11240cc83630972 0x9a406d84291b2a 0x1a94479836f1216 0xcfc2eb878d0f0a)) (q (w 0x169c10d80830a56 0x111411882350592 0x22041248805106a 0x22a452c8275163a) (w 0x22220cfc0ad083a 0x1e1c4c88a1101ae 0x2ec460f878d1632 0xdbc225878f1452))) (q (q (w 0x1ccc13a85d10f0a 0x11245b8833f18da 0x25641b78a2912de 0x17443c387850f1e) (w 0x11c206bc5a704ea 0x1c7c43c41b789e6 0x6dc46685490bea 0x2c6432387391762)) (q (w 0x112439087251306 0x169c118861d0436 0x296458e888b0492 0x1ccc2a98e24836f) (w 0x6dc19f8c6d119a 0x169c58e80d71116 0x67c0568a59046a 0x2d8c120865281af))))) (q (q (q (q (w 0x2f1a0dbce0910d6 0x6dc5a981bd0482 0x198434e864f008a 0x323c704807111ca) (w 0xc413a80d901a6 0x1e34352878712b2 0x1e44323878511e6 0xaa432941b78b9a)) (q (w 0x2a6c4a381b68483 0x60c527833f06d2 0x86c03f807b0a56 0x169c11a82c90a22) (w 0x29c20dbc083088a 0x18cc32982070aca 0x2c643c3895916c6 0x17443c886470f1a))) (q (q (w 0x194c15482fc840f 0xa2a1a0ce0919ce 0xa2e15482fd03f2 0x323c704820711c9) (w 0xdbc323896f183e 0x1e1c3c2879112b2 0x12e425e82750ba2 0x1346647834088e3)) (q (w 0x12e425e842b036d 0x191c5b184d0836f 0x134e3c3879112b2 0x664429819b1c25) (w 0x134436c86a30d82 0x20643f0895916c6 0xd0226ac271048a 0xc0409684e5182a)))) (q (q (q (w 0x9c426a86d70ed6 0x293c1b48879048a 0x8c4164807f00f6 0x20c22282350fc2) (w 0x2124330864f11ca 0x12e425e821b1032 0x35c0db888b0856 0x296458e8429033e)) (q (w 0x1a5c45440d7815a 0x35c20e83b3033f 0x13561e38d62836f 0x23cc16582751ca5) (w 0x220445285cd0f0a 0x107445480d7036e 0x23cc27d82c6836f 0x175c3c68785122a))) (q (q (w 0x2b4311466d84ea 0x342a38fc2e50e23 0x8ce172871f0466 0x3ac238fcbf71d2d) (w 0x17343c388870492 0x1e141b78ac48e67 0x23ec3c3895912de 0x15f4611891515c6)) (q (w 0x238e2e6878d1632 0x1a5469485531441 0x238c25e896980e2 0x2c6410d857d1846) (w 0xdbc3998945183e 0x1e3448a85fb0f0a 0x35c119805b0b9a 0x238e0db841d088a)))))) (q (q (q (q (q (w 0x28a410d8bb103c1 0x1e1c4ac896f0f1e 0x21143c2836f183e 0x9d416584d283c3) (w 0x23943c3895912de 0x22245b181e1097a 0x1ccc4a288e3108a 0x24543c389590436)) (q (w 0x1e141b78c1f0f1a 0x6dc119805b0b9a 0x35c2fd841d088a 0x25bc26888e483c3) (w 0xfbc5ca887489a3 0x11c422484d10816 0x92413480db01b2 0x221c5b182750596))) (q (q (w 0x2c643c389591082 0x1e4432388f30f1a 0x17343c2836f183e 0x11245c389fa87df) (w 0x1e1c4ac896f11e6 0x17343c2836f183e 0x111406b81b700b6 0xc4a269c21b083a)) (q (w 0x92c413881f0656 0x9d473080090627 0x25644b784f116c6 0xb1c001847091c7) (w 0x238c163c4b90596 0x12e431e86610e16 0x23cc3c784d3097a 0x307c3c3895912de)))) (q (q (q (w 0xfbc2e6878506de 0x8cc02d81e10a6a 0x107422280d7036e 0x28a470684790436) (w 0x8cc02d85cd0f1e 0x35e20e844501ae 0x25cc6dc8d790e91 0x25920dbc7870f0a)) (q (w 0x2b46d641e189e6 0x12f464a44d381ae 0x27ee4e188ce92cb 0x2312505c2e51a89) (w 0x282a508c8c9142e 0x289606b8a0b815a 0x1944104820514e1 0x1e1c4ac896f191a))) (q (q (w 0x13c43a442058b9a 0x1e143c38973146a 0x289406b8b0d0b9a 0x6dc2e6474989a6) (w 0x28965f0828a836f 0x1d843858c97100d 0x12e425e879f0c7a 0x1ac46c08a170aaa)) (q (w 0x23344248819088a 0x207c04b44bd91a6 0x260c33389650cc2 0x257c3ce824d0496) (w 0x20643f08d51142e 0x234c46684f91092 0x16c1d984bc8d63 0x35c2698749118e))))) (q (q (q (q (w 0x86c20e8479088a 0x8ce1198a0a81af 0x17343c384f91b99 0x8cc06b8e188767) (w 0x343c50444bd8846 0x2c643238c6b048a 0x9d43c6879110e2 0x1f4440488830b9a)) (q (w 0x4942a884230436 0x29641188b650a92 0x12f42d1823301ae 0x372c32a4231815a) (w 0xfcc53883331466 0x371c5b28551024a 0x1f4403f80830b32 0xb2c27882751072))) (q (q (w 0x23cc32382671b2a 0x1e1c3c287911322 0x173412482cb04ea 0x35c45088831162) (w 0x8cc25e841d0b46 0xdf2118c4230462 0x8cc11880d70846 0x8ce19f86408463)) (q (w 0x35e11880d71c2d 0x3654292852d149d 0x3bc2d3807f0106 0x3bc52c8235083a) (w 0x108c056841d01ae 0x3c5cd872881af 0x226a118ce8f0022 0x46c4bd44bd8662)))) (q (q (q (w 0x154c67e8b1089a7 0x2f24008800f0e5e 0x134c3a4c5a50af6 0x2cc444d44d381ae) (w 0x134c3114a0b919a 0x21ba269c42b015a 0x229c44885531ad2 0x32ec1f54a359152)) (q (w 0x1f244368583191e 0x236432087b916c6 0x148c0d48e79067e 0xd741ee82870806) (w 0x1e4432386a512b2 0x1e1c3c686fd16ee 0xb242f4842b0b9a 0x35c26982e7186a))) (q (q (w 0x107451a82bd0a66 0xd7425e88dc86bb 0x33f21aec41d146a 0x1ee4320886d0aa6) (w 0x1bf42998523067e 0xd7451a85cd0f1a 0x28d41ae8a0b083a 0x34118435d883a)) (q (w 0x10741ae857b0b4a 0xd7626982e701ae 0x28240968411056d 0x28cc43782451ace) (w 0x1e343c88b190c8e 0x9d42a98d290b9e 0x22a43e68835114e 0xa8a25ec2870bd2)))))))) (q (q (q (q (q (q (w 0x1ee624b83a519b2 0x359c5b186f31a51 0x6c64780850e5e 0x340088b1104ea) (w 0xb9c16482870916 0x236455387e28de7 0x236615e8d290336 0x28cc02f8d110a15)) (q (w 0x359c5b182b70aca 0x211443b8275191e 0x1bcc1ac88d90fba 0x25644c882870bd2) (w 0x191c3c686a50f0e 0xb2425e85cd0f22 0x134c1ae841d01ae 0x191c64783ea80bf))) (q (q (w 0x1db43ba81f71656 0x18bc2e285a90666 0x101c0598409082a 0x64c3dc82a30fc6) (w 0x17a429581c1032e 0xaf41ac83dd050e 0x13cc2a98271048a 0x2f2446688790b06)) (q (w 0x12f402f87e11032 0xd7420e80d70592 0x17e05684d305ce 0xfac15b823d05f9) (w 0x3dc07c838a847b 0xc843f1825505be 0x309451b819b0812 0x8f207cc2bd1a52)))) (q (q (q (w 0x2eac6478cfd0aca 0x1f7440a887704ea 0x1bcc1ee835901f2 0x256458c86471846) (w 0x1e1c3c687911322 0xb2414385e90b9a 0x323c519823c81f3 0x2cac323855d0a16)) (q (w 0x2a0c3b687751646 0xf74279855304e2 0x21245e488cd10f2 0x17a407c87e11032) (w 0x12f417382c9050e 0xd7420e80d70592 0x1d2202fc05f09a6 0x17c2d280f9801a))) (q (q (w 0x17e26982e701ae 0x309211ec17d10b1 0x2a6c40442df8b02 0x22221aec0350062) (w 0x1fac2de43eb8596 0x229a203c553184a 0x1cba25ec8811486 0x92413a85d1147e)) (q (w 0x34008800f159a 0x160c5e988e489a7 0x256464784070ca6 0x1e141b7878d1632) (w 0x154c67b855d1c12 0x34a451987871322 0x101e2e887910c8e 0xd742038dcd1105))))) (q (q (q (q (w 0x17443c3814709e6 0x327426986230592 0x1502203c0d7015a 0x1c2c0d18c97030e) (w 0x8fc330863d0d26 0x16f4541840b03fe 0x33cc6128c2306ba 0x1e1c3ae85531a52)) (q (w 0x15ec2e8878d1632 0x134c0a38479080e 0x9d406b80ad193a 0x2cf45e984d0880f) (w 0x2b1a2a0c2490596 0x21dc72e8d67035e 0x150416588150fba 0x191c5b18267191e))) (q (q (w 0x256458c88f306de 0x1e1c3c687850f22 0x9d416582490ba2 0x205442288b31112) (w 0x12f42698147080e 0x17c0568c9d01ae 0x25c2684407883a 0x14f40ec81db0dde)) (q (w 0x9a42a080d90a7e 0x172432386c70596 0x1d7c34686b512c6 0x21e225ec2490cd2) (w 0x2d8c61084bd04e2 0x1a343328963121a 0x51c12484f30aa6 0x22a445a88cd1116)))) (q (q (q (w 0x1f8440c88491792 0x327428880d7080e 0x17e20e805f015a 0x12ac31680d91999) (w 0xc42268808880f 0x25742ae44d1806a 0x39cc49544d396c6 0x154c2c181d91506)) (q (w 0x16a60dd8aaa8a83 0x16f42dd8c9119cd 0x1a5a317cc2312de 0x1a4e02f841d11b2) (w 0x1a5e12185590b79 0x1bce2d68dff0031 0x28841a786f50d29 0x154c6948c210656))) (q (q (w 0x1bcc1ee8ae31972 0x1e344c88b19122a 0x228445885cd0f0e 0x107406b80ad0d26) (w 0x6ec4b4434f80be 0x24544a288fb12ca 0x308c27c878506de 0x17343c68b190afa)) (q (w 0x1a561ae87330d27 0x1a5444183b31161 0xc4a1a7c05f069e 0x17ec3bb800916c6) (w 0x231442288150fba 0x239433086e112b2 0x205423c85890627 0x1e1c3c788c5108a)))))) (q (q (q (q (q (w 0x17443c2836f12ca 0xc4a1d9c41d114e 0x1e3c3c38845102a 0xc4e3c2836f12ca) (w 0xc4c0dd82d30921 0x245446284790766 0x17443c288f30f1a 0x25a189c41d114e)) (q (w 0xdbc1898097869a 0x9d446285d10f0a 0xc4e02f834f1166 0x142c0cd89130fc5) (w 0x107445484f90aa6 0x16c4c88959118e 0x16ac43c434f883a 0x231c466834f0ea2))) (q (q (w 0x184a02fc05f0626 0x3a2407c4313825a 0x2b430e89a301ae 0x6dc07cc05f0c56) (w 0x87c32f41b780be 0x2a3c15a82b30ad6 0x251434988cf13f6 0x17ec0cf8a1106ba)) (q (w 0x1e1c4b989911af6 0x1e141b7878d122a 0x6dc2e6878f1452 0x22ca0cfc41d00be) (w 0x1e1c4b9819f1496 0x2ea0cfc05f0b9a 0x209c134890b01b2 0xcac31d86550ce2)))) (q (q (q (w 0x25cc4ac8b630ada 0x17aa1a7cc8f036f 0xece46989731aa2 0x49c04d81db148d) (w 0x924147828d09fe 0x22d440c87e110a6 0x1e5c59586c90866 0x222c15689770f3a)) (q (w 0x22a46a282c901f2 0xecc35f88d3119a 0x2b420e805f033e 0x1c1c64b892881f3) (w 0x2cac33387610862 0x285c2c9879d0f3e 0x234c40c87e10d62 0x25c23c88cd09f2))) (q (q (w 0x22d41d9871d118e 0x3e40cf88a900be 0x364135405f883a 0x19543288635080e) (w 0x67e598889c81f3 0x2812135c2491111 0x166c173820103ea 0xec46ce41f5962e)) (q (w 0x10746ff8e8f0767 0x3a3a203c0ad01ae 0x101c2d08bed1bc6 0x347a203c0d7083a) (w 0x7d422c83b1125a 0x7dc48044919bfe 0xbf421c82b70c06 0x25940428c8f19ce))))) (q (w 0x445b1809704ea 0xa1c06b848b001a 0xb244b7836f0bd2 0x12441d980ad168a) (w 0x191c3c2835d0c46 0x17343c389590f22 0x37fc02f840701ae 0x3b3815a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980213949),(4,27985199123),(5,170979897163798),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,963883581633183830),(13,106663500726277),(14,342297763620593673),(15,69293757475227655951591536359859421190),(16,188186834760201105790816354310),(18,1441184869865873447),(19,15906611389),(20,1715904446598553625),(21,121510263562434),(22,106663500726279),(27,106663500726409),(28,106663500800151),(29,1044962120163410066),(30,109414427410578),(33,13135396890949443747880),(34,145140366901257),(35,145140367032329),(36,1245321),(37,1638537),(44,15089778950057228369924),(45,8486488679886760657016),(46,127558851878951),(47,1148554260126589142),(51,13691617436),(56,14942214005766452543494),(57,170428262187030),(58,1071986469458370723),(59,175930249535529),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,106663500726289),(67,209465354182697),(72,1715923140913831961),(73,1396185707433099302),(74,1450156),(75,188023401275471),(82,15237235799160585879571),(83,106663500767381),(86,17114587355),(93,1243008891927830546),(94,1243039678521843730),(101,954848893111279762),(104,1540281106178498585),(107,17114554543),(110,10256777031044749778965),(112,118208104431767),(113,66499000716590270525923474),(114,117657945956498),(115,136903896236219),(118,139104060407995),(119,136904634491092),(120,153941828894725),(124,255943100267599583776071201261946322665859328270974980),(125,7379526379786455924884),(139,954864286945181842),(142,1144051209248342203),(143,9372081023008614694932),(150,1441185969377509405),(152,309518259229370525263004221444),(157,12349350046),(159,130305819607204),(161,14832402589),(164,3568263526443546791099684667418792828747341842),(167,10330604554030355259400),(174,1121513969254867080),(180,7969853728537095381128),(186,12987768866575594233864),(188,10330559518033947336712),(191,10805821596),(192,10805805208),(194,195720317820963),(207,9298059801252191887445),(209,1315075283132653602),(211,11544076450),(216,1612358492499599401),(219,38093843208598070091369537457035253302276451778564),(222,10847144907794660253730),(224,11678310562),(225,15436464295),(227,113261375971486),(228,113262516822174),(230,8053252101),(232,1049465171914481850),(239,1342130966160039973),(240,68726725369915),(241,846779545894019226),(244,9408767322481753350302),(248,1053968771004227670),(249,76170960612769222003171348),(250,77077692010600827788419246),(253,196819493969958),(256,1071983718733037726),(257,202317522141229),(258,117270269056084365485252624),(259,65300779699730333312571329496188239876),(261,1914088669464338473),(263,9298230999066229555356),(266,17047347391),(270,9298113878537547243672),(271,233653469503535),(272,8523849831),(274,60153611234756722313873060126095933474),(278,128452426897000134244384806),(280,579420019054956917960974942318),(281,180333262315593),(283,9371999959316109574342),(286,109961363914785),(288,118779765956988535008526340),(291,14027440332),(309,128655343566899),(320,27985092676),(325,792376528107145132633334587418),(328,103371644043211582743494740),(330,14295179350),(331,58829576937513),(332,549710061984537130838682435730),(336,572016533485207614),(344,4685968444563615342642),(347,307032101584110996091390001156),(352,1053952272491208776),(355,421970241644723365628021248064360068202500),(367,66527634784335),(369,14094708658021329158175),(373,17047216314),(374,15906717853),(375,119309629423769),(377,1459212463790161989),(378,14094897809208229158973),(379,9371981935019914625150),(392,3652793136153727483908),(393,6490571638195315222828735581437956),(394,1049456374747553989),(395,119860593516741),(397,1071984270166810819),(403,8781695141206379839646),(407,180325074935878),(410,11953868503918762827842),(412,8117540287063394943124),(413,116561655931074),(414,1044962120968954014),(416,534977051501762795910669878080344730681348),(418,4612149940871892738107),(423,312067506055031581006005235412853164980087222681255940),(424,12027736546106405347394),(430,14362288135),(433,963883583378350274),(434,1400997),(435,1035945575865442498),(437,732940295017623062850151170072),(439,3383639),(444,13893099706),(446,1135024766324777046),(449,112162736734356),(452,8560262138234816569415),(455,8560262140983932141704),(463,1153060608600137915),(465,118478825963314075041660934),(473,5172640921553236813217721301803095),(482,15385070990219155161156),(483,1712331),(484,1058450378587398298),(487,9371999958214516924488),(490,1148549312122773662),(496,13208364209366475874383),(497,202317388046415),(501,128655343566911),(503,69520097361628233342820398),(505,195720318345284),(506,70126184012817579273388168),(513,127558852665510),(515,1148547112294113364),(518,193520355352649),(519,1441185969646010413),(523,14027440328),(524,486447590541025353),(534,119861130461347),(540,9335119983615162040478),(541,1148556460089524446),(551,7379121015682247081991),(556,1035941175671111782),(560,10403119255),(568,36573511316576438336208914),(570,131407344877727),(579,59380205125682),(580,47832715436052),(581,1148531167496462499),(582,1139539913173852323),(586,484582861853278811651903221000348882829318),(594,138553297944788),(596,76775423657701024126189662),(597,14351918195407746891782),(598,138553297895597),(606,80824969467520668448229878914116973662589262216871940),(614,1540300897388191817),(615,9371999958215456653414),(616,22952984583),(617,7181344845),(618,8560244124936155218056),(621,139652943790294),(623,176480005750844),(637,1612349146651091011),(646,13171335596735547645977),(651,59485184131476656981645681071011004420),(655,107603031922717144818294820),(656,102266259726501),(667,93700237486280248043987000),(669,90069069184355891866329122),(672,58827831894057),(673,1544791303614152742),(686,195720251088973),(693,1603350193397997645),(697,16913375466),(698,1396252239362719803),(711,103366643802266),(716,1058459173606678686),(719,8560329694976530432146),(724,196819964190767),(725,196819762864169),(728,11438017271274444341304),(740,28991832114),(746,3080313),(761,136904701452441),(765,15705358435),(775,1720444884026638395),(781,1071983718196142243),(790,14351864145614343290884),(791,7464768566619973693570594738765830),(792,14499438098204019703812),(793,1769969080590188548),(794,14647012050793696116740),(795,14794586003383372529668),(796,14942159955973048942596),(798,15089787958356128956422),(799,563016481123041336),(800,180325611806790),(801,24763940944),(802,194071050657840),(803,3547457),(804,3137661),(807,3252489),(808,14315015698961427202052),(809,14499483139698522718212),(810,14610163604140780027908),(811,170432825466915),(812,14942204997467551956996),(813,126034501461787381667807268),(814,70730351792736862132076698),(815,579387977797812130688010534940),(816,14610172612439680614406),(817,126941269622481847776002086),(818,28454961202),(819,15533946492997282611204),(820,28253634610),(822,2454443939983544844816829525311492),(823,3252501),(825,3350805),(826,3186967),(827,3456766605433942619774236212266476973188055046),(829,631420452508084087529856680022),(830,56630687998025),(832,11806970133056915472440),(833,3547417),(834,3186971),(835,3219739),(838,28723396658),(840,3219749),(843,202317522362413),(845,954864287280816280),(847,96723363849647967439405097),(849,3449129),(850,3481897),(852,3547433),(853,3186987),(854,3219755),(858,3514711),(859,3514715),(860,68726724976666),(861,3383643),(862,14094370921041806483550),(864,3449143),(865,69825565802555),(866,9335124487215729303661),(867,3547447),(869,3416379),(870,15495544278082228994074),(871,3416411),(872,102266125508775),(873,14462675240287337824262),(879,21542715424),(880,3219787),(881,10441334570166161858626),(883,3219781),(884,3252549),(885,8560329699376322068646),(887,30830375736082308503060484),(888,14462634706242028232770),(891,4685968450061173481513),(893,3449161),(894,3481929),(895,3514697),(897,3187019),(898,981891382267494490),(900,873800593164091450),(902,106663500726312),(904,140203706245310),(905,1657464309305688172),(907,199018987479114),(909,1153060608667164877),(911,61146719136105276991235381212508897284),(913,9298212923639388233826),(915,927837191354384408),(916,927851486079336520),(919,1053948976305422442),(926,27717001310),(927,11807060190752858931256),(930,569483248557709473859642834972),(931,77077691956553232065871958),(935,197369719758889),(937,1896075923175522342),(938,33249408106538926386593830),(941,3383659),(942,3416427),(944,3481963),(945,1135013769598091388),(946,175926021529625),(947,2555858464789129534723152861593606),(951,486440442171621408),(952,954869784503271508),(955,27985199154),(956,20871659570),(957,1603340847884378153),(958,846840457122196383953077010473),(959,4612172441276031369264),(960,463903750927810601),(961,1441184869328953369),(964,1396148323836379174),(965,130857655943341),(969,270248416456818729),(970,1121523314298650777),(972,563010433741979690),(973,1121523315104096440),(978,170431215001641),(979,12349358228),(985,14295695507),(986,27985240114),(987,196819762864175),(989,9150639005131887558712),(991,981868287690989591),(993,1148547112294277310),(995,1245241),(997,188022595969046),(999,65289853509026811628535944),(1001,127558852796623),(1003,139652943757487),(1005,1720444882751512638),(1007,69827377741884),(1009,139100771614868),(1011,23623090207),(1014,17613853160288775911932482322849480708),(1015,2089281327771039405301756061679620),(1016,954873082366640212),(1017,210015244501051),(1019,195720318378052),(1021,1657451114092388454),(1023,9187528014428355731650),(1025,1144052860529082552),(1027,1630362445917511754),(1029,896345363866272971666406260810),(1031,1144042956669296749),(1033,14966989000),(1035,1071983718196175011),(1037,131403384914083),(1039,2089303612203088261587729672962052),(1041,11806952091167528255520),(1045,115463853794963160203485240),(1047,131405465313438),(1049,70125667485961969869537416),(1051,1135020367473262716),(1053,1076488969238724799),(1055,981897980142665818),(1057,1153061708111732943),(1059,17115798354630973537214666805302312964),(1061,58830784872498),(1063,113261375897751),(1065,170430141259801),(1133,1144052859253981268),(1134,136355147055172),(1135,66527030607922),(1136,1053952274168889438),(1137,176501306617938473210983708102379183258132689963939571284976992262),(1138,14462598659850004201478),(1139,1582191371073917402547305542893572),(1140,255039224581416696507137130500),(1141,210015244632123),(1142,139104127639708),(1143,4058770141607283581001),(1144,3137657),(1145,3383607),(1146,1135043460975771772),(1147,752167662385561650),(1148,1541626551262151142884897198227460),(1149,196819762864166),(1150,1071985916615409820),(1151,1139541013624758459),(1152,139103053766828),(1153,59380540809289),(1154,423386199433461828),(1155,27985092628),(1156,11437445230550160130089),(1158,3481957),(1159,15385719593235207012426),(1160,1148548761293119647),(1161,22818234453),(1162,3481959),(1163,2941239),(1164,954864287079399570),(1165,255041945107354289329886330884),(1166,3088741),(1167,140754468577483),(1168,13245014472893621649444),(1169,127558852403371),(1170,202867076669513),(1171,37782990633100968016298044),(1173,199018987479082),(1174,1071985917487964323),(1175,105015844126871),(1176,1342104578082299938),(1177,9298217480572712231082),(1178,195720318345252),(1179,3383655),(1180,1121523314298765478),(1181,22817710147),(1182,1540287703517159503),(1183,1744480366323456663767005962305542),(1184,69825901346866),(1185,3137879),(1186,13209409044480025878607),(1187,188421),(1188,2695465),(1189,27649843256),(1190,195719982514212),(1191,3023129),(1192,3088753),(1193,3088743),(1194,3383679),(1195,69827109412951),(1196,3416405),(1197,1540282755446349903),(1199,68726725296178),(1200,27716763698),(1202,22951944223),(1203,66526158192660),(1205,210015244476478),(1206,60480052150313),(1207,22817710085),(1208,562984042241654809),(1209,3416445),(1210,12987561780165693227102),(1211,25502392379),(1212,572016533485371440),(1213,139100973129882),(1214,1441269534274600985),(1215,195721459195940),(1216,210015244378174),(1217,3449175),(1218,66524614565913),(1219,3088705),(1220,3449209),(1221,37782141875681603420045337),(1222,20871897182),(1223,3514649),(1224,3416421),(1225,1004422027338637506),(1226,3800470679781103681558),(1227,210562785665094),(1228,210030344265807),(1229,66526762311736),(1230,139103053717676),(1231,25703465033),(1232,1071984270166909129),(1233,1153061707843354831),(1234,1153061707843297487),(1235,1333105624627839001),(1236,210015244443710),(1237,1540287703718486089),(1238,196821105041446),(1239,196819494158374),(1240,196819964190790),(1241,196821105041478),(1242,193520154107936),(1243,231454446207012),(1244,1540282755445858323),(1245,23891599365),(1246,1144052858179518559),(1247,1720444883556876367),(1248,69824827408446),(1249,25502392380),(1250,3113085),(1251,3440765),(1252,2793597),(1253,2892117),(1254,1603418372179566597),(1255,190221619224602),(1256,193520355319840),(1257,106397278542245781333016608),(1258,170432422961190),(1259,1071985916682657955),(1260,25636626526),(1261,25636626519),(1262,136904768675993),(1263,69827377741883),(1264,25233924137),(1265,636376444422040031404208890006),(1266,230905831211037),(1267,140754200363161),(1268,140754200232089),(1269,25636626542),(1270,8120868932),(1271,210015244443707),(1272,1042417452687376410152660303922),(1273,127006881472551),(1274,2924665),(1275,1153061707239121071),(1276,6308929609),(1278,1544804495136325654),(1279,1044962120431952035),(1280,127008559980710),(1281,7017978670444999372165796690182148),(1283,59380205264969),(1284,202317387923497),(1286,25300844603),(1287,1657434626518270010),(1289,8120868884),(1290,116558433779769),(1291,25502392427),(1292,6490571636381631336493312626442244),(1293,138554371563692),(1294,1441220604396503085),(1295,1414200106009714714),(1297,186922681573396),(1298,435613607577498147358500571998905897811991),(1299,175925618933791),(1300,3514721),(1301,11806344093673095364656),(1302,1042417452724886891449029165078),(1303,9371900862525074251861),(1304,117110606168217),(1305,1441185969377484837),(1307,23891632196),(1308,127558852591727),(1309,4685968424769855832102),(1310,4706056358709591099121467049181255),(1312,202317387866160),(1313,8121049147),(1314,12349374525),(1316,202317522370633),(1318,1044962120767660190),(1320,186929325449253),(1321,1531325039382274116),(1322,1396185707231723542),(1323,1441220604195176496),(1325,10330361346455935025160),(1326,25233924121),(1327,84632703417240687384920084),(1328,1540300897656692758),(1329,11806488197316097802265),(1330,119860459299015),(1331,210015244476475),(1332,195720318378020),(1333,1589840494832894011),(1334,193520355319833),(1335,1148557009912447198),(1336,66527702040612),(1337,188574767890526),(1338,28254052437),(1339,140754602934383),(1340,8560226109437798056007),(1341,67103500542403732950991004),(1342,210015244607582),(1343,107606351922296704683540516),(1344,1121522765482492057),(1345,202317522370601),(1346,193520154107984),(1347,193520154107977),(1348,22817710153),(1349,238048294281241),(1350,76473745564589931057610915),(1351,23623032863),(1352,209464213504041),(1353,140754468823260),(1354,188022797295641),(1355,3023169),(1356,563010433809088560),(1358,23623090201),(1359,6308945945),(1360,1333096278779019272),(1361,25502916733),(1362,140754468823259),(1363,81921737138232),(1364,101714825781333),(1365,196819964190758),(1366,1477237308465520713),(1367,51682885459993),(1368,196819964190755),(1369,25703391300),(1370,3449191),(1371,9187433415193459392658),(1372,3137847),(1373,23623090249),(1374,1612349146651181097),(1375,196819964190761),(1376,421970241644703555866608625085242981531652),(1377,68726859202608),(1380,7969898772228406386757),(1381,210015244574814),(1382,927843789497942074),(1383,69827109437531),(1384,140754200223897),(1385,995413729377616028),(1386,963883583378350243),(1387,25703464992),(1388,136353737572516),(1389,210015244632158),(1390,2892073),(1391,572013783833624614),(1392,1153061708111864030),(1394,3121505),(1395,23690453052),(1396,15975132595802635272200),(1397,7822257226609442144340),(1398,202318529019984),(1399,8634031058343932100667),(1400,3137905),(1401,10200875041),(1402,209463877877798),(1403,8389599288),(1404,23622975513),(1405,27985420396),(1406,2892119),(1407,16040386722),(1408,23622918169),(1409,69826169520169),(1410,11544092837),(1411,4058747620860099223622),(1412,122608164495519),(1413,1540287703248609302),(1414,1024121),(1415,1148539963388158127),(1416,113261375897640),(1417,1058450378654703779),(1418,76473266012294959618195652),(1419,1148547113099706558),(1420,3481969),(1422,1148544913472184495),(1423,175925887434769),(1424,3449113),(1425,3449189),(1426,24764194924),(1427,68726859595856),(1428,8389304393),(1429,3449173),(1430,963886878691065879),(1431,127558851878983),(1432,60480320872521),(1433,128657088421972),(1434,1058450378654703791),(1435,1396146674166276143),(1437,1540300897656692806),(1438,1396176911138701359),(1439,140754602672223),(1440,1067481766225600674),(1441,16913375389),(1443,1062978720179642575),(1444,14315164335341316472836),(1445,1071983719337287846),(1446,230905965371454),(1447,69825901289551),(1448,8560293671679284551816),(1449,1396149973305196582),(1450,139652608213087),(1451,119861129764959),(1452,2150128559605563465813169839144966),(1453,1117019163908309090),(1454,981902380738797652),(1455,126458199302230),(1456,126458065084500),(1457,22817710157),(1458,1139541563380416668),(1459,25703497778),(1461,562164749229097570219685734293766425067524),(1462,1148549310846885972),(1463,56628875845673),(1464,23623090193),(1465,1153058409308414153),(1466,1153058409308397769),(1468,15121510078609214046209153087049875460),(1469,28683385864705849121587569990635462796985623429124),(1470,176480005750843),(1471,1585318747558830101),(1472,202317387866153),(1473,563009331948642352),(1474,1396185707433099286),(1476,3137857),(1477,995415378645057725),(1478,571692156758392068439240467021339339833348),(1479,28790472784),(1480,23690125380),(1481,128656283091025),(1482,202317522141225),(1483,175925887311897),(1484,2679109),(1487,1135028614817333420),(1488,1657384043681734697),(1489,1135028614817333413),(1490,1153058409375523029),(1491,28253528137),(1492,1153060608599883932),(1493,24696963149),(1494,12101424440460393652249),(1495,13691756731),(1496,23623090205),(1497,83568722509847),(1498,1153061708111864023),(1499,1153058409308299417),(1500,128657222557782),(1501,1603340846676647972),(1502,27918057545),(1503,10920972421984172711972),(1504,136355146301539),(1505,1333096278779002897),(1506,8389599291),(1507,3791242392715865111832347824879312316426928132),(1508,1117005968963780728),(1509,1135033560136146968),(1510,138554371711188),(1511,1144027566728003710),(1512,65289521436103339192631442),(1513,188023938146383),(1514,1139531665695416468),(1515,1540282755445907475),(1516,15384863813639971684378),(1517,140754468315284),(1518,195721459228708),(1519,1153058408100200601),(1520,1270064574820999191),(1521,1035944471051493460),(1522,11806479191216354689049),(1523,27985420347),(1525,1603350193733214249),(1526,9408794353975390855252),(1528,1135017067461705822),(1529,1878052727767515162),(1530,1558297154224087069),(1532,93696436884974090198597657),(1533,23623090253),(1534,28253675570),(1535,1121527164602867913),(1536,7969822189045649948808),(1537,24482445145825900224364548),(1538,17047396447),(1539,202323562184812),(1540,202317522116677),(1541,970651380367532356241274830854),(1542,2892097),(1544,1441268439192338492),(1545,1441185968840581145),(1547,68726725263433),(1548,959367886505484441),(1549,25502392397),(1550,210015244607550),(1552,195720251088969),(1553,24696963089),(1555,139104060408012),(1556,1441185969646010415),(1557,53881774571570),(1558,209463274070090),(1559,202318528774192),(1560,209464347951184),(1561,180333329285137),(1563,8154442768665032343698),(1564,963211045192990292199648395270),(1565,112162736898212),(1566,3022973),(1567,188180185631299740482142339076),(1568,11806479187917081387033),(1569,4058770117964964634649),(1570,16711622793),(1571,8744810636617775857818),(1572,544994933439135792),(1573,544996035299770424),(1574,68726389432361),(1575,927843789497942079),(1576,574473699433001613256558190728),(1577,441385202833834006),(1578,1441211808303480877),(1579,1053946229137195179),(1580,195717969240100),(1581,117110606332057),(1582,136903493386393),(1583,14966595740),(1584,1589804757349236768),(1585,3416189),(1586,1724175665335251888982071854546948),(1587,27917885465),(1588,1153061708111863998),(1589,175925887459369),(1590,1148547113099509926),(1591,1333096278779019300),(1592,1751954682080706564),(1593,65289927187889774153334920),(1594,42540346715011034460966101583880421512),(1595,14647012060140618694660),(1596,562984042308763680),(1597,229255489953842),(1598,1396185707231723558),(1599,12618626906388083589214),(1600,231455587098660),(1601,14094708658021329158191),(1602,68727597793340),(1603,208915598770235),(1604,13578199813512101249071),(1605,25636626511),(1606,186922681475101),(1607,12545227168736659046429),(1610,188022797295647),(1611,1486237360290619461),(1612,14094870821151811035227),(1613,1071983718196166818),(1614,1148544913472348346),(1615,71939646596769812619788482),(1616,188022595969049),(1617,1135033564296896598),(1618,631424382107316163431516979320),(1619,139654017310878),(1620,202317522083888),(1621,202317522083881),(1622,27717001303),(1623,69825297309721),(1624,25502392349),(1625,69827109281854),(1626,140754602934335),(1627,8120975410),(1628,1603410124566347844),(1629,1333096279047479334),(1630,188022595969094),(1631,1540287703517159497),(1632,1720444883825287255),(1633,10330568525233403404308),(1634,59152836567704570843141095777907113990),(1635,145655974592827369775372087065332959723524),(1636,2194800032385321308686015562851482927395126465505192361988),(1637,193522570027088),(1639,103365637062804),(1640,995398883285942429),(1641,995415375020777618),(1642,873787397950660719),(1643,9298122885734654246974),(1644,139101912670395),(1645,837759701248860306),(1646,17046167611),(1647,8121049138),(1648,1720444884026613847),(1649,130305551278274),(1650,1540282755446251587),(1651,193141617527008043445176549380),(1652,6288116494234483329109414275072041),(1653,193522570027085),(1654,23690125332),(1655,981901827359596693),(1656,117110606168221),(1658,65893504672012992762839186),(1659,23891640325),(1660,93701049016884614824083494),(1661,1153061707843092655),(1663,210562785697818),(1664,409875400551432265),(1665,1062978718233223331),(1666,139099832082580),(1667,139103053717667),(1668,140754468831445),(1669,139100973129898),(1670,140754200346777),(1673,65289890294403826093072520),(1674,23019143218),(1675,47832715567129),(1676,1135024766325031036),(1677,25703464985),(1678,8389410884),(1679,126458535362662),(1681,66527030706212),(1683,1071985917487956135),(1684,8121049124),(1685,71939757146614470372851874),(1686,210015244607547),(1688,70729539982823548091465802),(1689,1148549312122437783),(1690,202318529019949),(1691,186922681606217),(1692,1441185969646010397),(1693,25636626523),(1694,210015244501023),(1695,117570913870297109673148422),(1696,25636626463),(1697,229255490068565),(1698,1148556460089393342),(1699,193521361985568),(1700,1441211807900737568),(1701,25301082143),(1702,51681945788441),(1703,200564724659903718100427653124),(1705,1053968767715844204),(1706,563010433809080361),(1707,68726054101065),(1708,139652406460542),(1709,1607815856048619556),(1711,1441261836753666107),(1712,1541606744221375002852857072451588),(1714,12819161250),(1715,1441218405373280297),(1716,66527701835817),(1717,7181205554),(1718,139650795888798),(1719,102815747006615),(1720,963872585039691799),(1721,69826169708617),(1722,1035930177400332346),(1723,12618608891989574074462),(1724,138554169589859),(1725,16913350765),(1726,1144050659156230239),(1727,138552223965370),(1729,1135035757280305188),(1730,1531363525510807620),(1731,9335124487766491758811),(1732,9408830389920309264538),(1733,1612349146919657510),(1734,1603420021513486404),(1735,1657463209659842668),(1736,112161260331164),(1737,990912328102305951),(1739,28790472777),(1740,238048428498969),(1743,1720501515855061054),(1744,1396242341745344584),(1745,1603421121025130564),(1746,1144052860462088312),(1747,9372081025207638753406),(1748,120409543688351),(1749,170978219204633),(1751,1148547112294277307),(1752,130307833028797),(1753,1135033562417799270),(1754,4685936899572464238633),(1755,128658296529007),(1756,208922914275453),(1758,1053944575909773375),(1759,1860043277261791305),(1760,94003280755515051796291625),(1761,14094366432287129591914),(1762,1062978718233108643),(1764,1148556460089524414),(1767,111232981816201248160284720),(1768,139654017630367),(1769,102263105052730),(1770,138553901179004),(1771,139650460008511),(1772,1657393389731930160),(1773,14430150777),(1774,193520355352645),(1775,138550948364351),(1776,1053968763755921467),(1777,1058466321707524255),(1778,116555145445415),(1779,13355938164705535516714),(1780,116561655005265),(1781,153937466564628),(1782,13208922725547043045462),(1783,1139530016427901081),(1784,139653681111143),(1785,8633923006041897058458),(1786,9298122893429356421191),(1787,139654620708927),(1788,9150269673679834538004),(1789,13577857590521580322922),(1790,14094267337698205089876),(1792,118789948645294962523635716),(1793,193520355377181),(1794,71335294317890093301997764),(1795,196819494387719),(1796,175926021652497),(1797,63140905975316892338747881808950509572),(1798,2883601),(1799,127558852665547),(1800,207264854679577),(1802,193520355377183),(1806,1477307135977652241),(1808,954852741670437013),(1811,208923115102268),(1813,118477608298068373015756806),(1815,1053958869560975444),(1816,136904768684185),(1817,1058448727910678691),(1818,8458019849992399925015564372803588),(1820,1139541013624463509),(1821,1144053410217820348),(1822,66527702081572),(1823,14094276359191110991956),(1825,9445872506752915439803),(1827,140754601893951),(1829,15906513102),(1831,202317522370607),(1833,93699573277347175067009080),(1835,71637046152936537535758494),(1836,209464347910182),(1837,1071985918628978861),(1839,66527366152242),(1841,1139541563380834523),(1843,128653061865505),(1844,1396244542781210683),(1845,1076488967493869762),(1846,1657426924836585530),(1847,8389451835),(1850,7261357680052405384091687763181572),(1852,106663836426386),(1853,463904850439381017),(1856,170159130127715944530669133284197537988612),(1857,1053958868487168084),(1859,70125372288454514868445209),(1861,495455339551670313),(1862,1144030867007455301),(1865,138554371711148),(1866,1144052852139614311),(1867,61146719064304150249773517953772339204),(1868,202317522362409),(1869,130304745865389),(1870,616564567167862796102271443080),(1871,186929594695765),(1872,116558635663509),(1874,136904768561305),(1875,139654890045564),(1876,14351972229807048187922),(1877,25569321010),(1879,11437945212578613067835),(1881,175925618925600),(1884,68726053888050),(1885,963839046646939707),(1886,1878187973939273813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116408d83c91a3d 0x13c471a8aaa8237 0x3c04b8965010a 0x25644b7800d0022) (w 0x46c6f1849189f6 0x46e05680d703ea 0x46c173849108b1 0x1e343c2891506de)) (q (w 0x35c0fa85cd0f0e 0x16842bd8407015a 0x36bc33d805f0766 0x20da08dc05f01ae) (w 0x378c06b87c3161a 0x6da0fac11b00be 0x44042802d0036 0x23cc4b3800d001e))) (q (q (w 0x1e443238c8f0f0a 0x256421882750592 0x10745f685d50f0e 0x46c06b82e7106e) (w 0x1d1c02f8daf03ea 0x329208dc05f01ae 0x17c06b811b1b5e 0x1a2c089828a8237)) (q (w 0x9a406c863701f2 0x1b2c5b1893b0492 0xb2c13a8959191e 0x25644b78841110e) (w 0x198437088e28227 0x6de16582d311ca 0x6ec28982c70891 0x1e3c0db8b530cda)))) (q (q (q (w 0x1e1c4ac896f11e6 0x17343c2836f012e 0x398c6c341f584ea 0x3f406188ed0517) (w 0x14941b1837f0702 0x3abc3c481a90a56 0x9d42e8878511e6 0x24bc20e88810492)) (q (w 0x364a07ec2e902be 0x23cc72942c79cc6 0x3f445285d70f0a 0x10a4164841d04ea) (w 0x17c38880d70236 0x6bc326836a81fb 0x21ac6738471040e 0x190425c80d301b2))) (q (q (w 0x1a9419f8449089a 0x323c4b7878d0dfa 0x38243c2836f09a2 0x25645b187910c8e) (w 0x81e13a85d10f0e 0x39e43018e3904b5 0x1c42b842b1cc6 0x31b40d4826d01a6)) (q (w 0x1e144798147040e 0x373a103c2750ba2 0x11242388b37167a 0x6a406c852b067e) (w 0x81c124878904d2 0xdbc479878d1632 0x17443c886470f0a 0xeb421482c904ea))))) (q (q (q (q (w 0x35c08d82e9058e 0x81e02f80fd0e22 0xfc1b5c1b3039d 0x339c43f84d510d6) (w 0x221c04b8aad16c6 0x44c0c18d1e8703 0x35c174814708f2 0x323c704838103ea)) (q (w 0x51c164853504ea 0x1a941ae81d1058e 0xdbc479878d0dfa 0x25bc3c886470f0a) (w 0xba42e6878712b2 0x46c02f80ad01ae 0x81c1b38479083a 0x3f6388842901fa))) (q (q (w 0x2db428a834d0cd9 0x20d44028881114a 0x24542cd857b0f9a 0x81e20e85cd0f1a) (w 0x6dc474824d1581 0x221c04b84fb1556 0x24543c78787105a 0xdbc4b288f30f1a)) (q (w 0x44a0dbc5cd0f0a 0x38240fa83ef036a 0x23cc13a82cb0f12 0xdbc4b287910c8e) (w 0x25bc0db82490f0a 0x11e42e6878712b2 0x81c1ae857b0a6a 0x17c07e859b0236)))) (q (q (q (w 0x398c36285c481fb 0x9140d782a90626 0x9d43c4887118d6 0x1f4458b859b0592) (w 0x44e44182491012 0x44c44182750a6d 0x1e1447987910c8e 0x46c2e6878d1632)) (q (w 0x3f607e80ad00be 0x24042908cdb1b11 0x20472d854f0856 0x3f4089c3b10b42) (w 0x3f606b805f0236 0x10c20dac1970381 0x25644798647069e 0x1e1c3c2879112ce))) (q (q (w 0x20b444685d504ea 0x10ea0dbc7c50ffa 0x3f402f80ad0b36 0x22ac5e2888083eb) (w 0x12ac10289c2840f 0xccc04b81b705a6 0x1e144f6897306de 0x17540a384f10f0e)) (q (w 0x1ff4416888d159a 0x1a1c5128bc6836f 0x6ec0dc88e501b2 0x1e247048c8f04d2) (w 0x25c4b282490596 0xdbc323896f09a2 0x1e444ac86cb11e6 0x9d42e887870f0a)))))) (q (q (q (q (q (w 0xdf46d98207036e 0x6de2c485a8812f 0x35c23c81f5012d 0x25e20e80fd0236) (w 0x3f404b85a10875 0x37e204bc05f015a 0x23b40a280b30186 0xeb40038e631b0e)) (q (w 0x166c44588b5058e 0x2c5c5e4816502be 0x166c30e80d70c56 0x2b420e809700b6) (w 0x15e207ec05f0236 0x2d1c72d8e570226 0x166c07e80810762 0x17c08d809700b6))) (q (q (w 0x108c06b80ad083a 0x225c655887480b7 0x25e3a78abc80bf 0x2204596800b1d5d) (w 0x2c64736400b9142 0x154c069844d0e42 0x3f6441888910ae 0x154c61583330979)) (q (w 0x1ef43fa882509e6 0x44e124885d10c6 0x2ee43bb86d712f9 0x9bc08982491d0e) (w 0x364a08dc3690bc6 0x6e62fe86011b62 0x15ec288811b01f9 0x2c1bd81470592)))) (q (q (q (w 0x268c2148363176e 0xf54211851d0bc2 0x18840778a6f0b36 0x39c19f80ad0c4a) (w 0x8c2005c41d00b6 0x3f600681c71272 0x15ec31289a301ae 0x3bc0568a6f0b36)) (q (w 0x2e005841d00b6 0x6e448082c31519 0x1884214842b00f2 0x2b4537859b0c4a) (w 0x2c20e805b01de 0x16941ea80fc8017 0x35c05686230af6 0x3f602d841d01de))) (q (q (w 0x223408dcb2910fd 0x35c17480fc8373 0x3f620e805b01ce 0x17642ed81691231) (w 0x12c29585231cf2 0x188c214842b06c6 0x20420e80ef015a 0x363a0fac05b01fa)) (q (w 0x35ec487876b1a62 0x22ac6f48b26840b 0x67e0cf88ce840f 0x7ca118cd7b0d72) (w 0x15ec2ed82570166 0xb1e0a18ab683e7 0x2e7c0f985271cf2 0x41c1ca8499095a))))) (q (q (q (q (w 0x6e40778231040a 0x15ec0738d7b040e 0x7ce57788aa8373 0x10a421583630371) (w 0x20420e80ad03ea 0x6e6005805b01fa 0x22ac45381e11101 0x96c6bf824683c3)) (q (w 0x10cc19080b30726 0x36e43ce8b2b0862 0x12448c8cd70bba 0x35ec0f0852d0be6) (w 0x10a421585251cf2 0x39c05686230592 0x14b407e80810016 0x16c20e80ef0372))) (q (q (w 0x18c09e865c83eb 0x204072829902de 0x13bc1228af2827b 0xc841c984090b82) (w 0x2cac58c8a290862 0x36e43ce879f0f42 0x8742ee8c451a32 0x2b40f085f3027a)) (q (w 0x15ec07781b90a5a 0x35ec21581f50c2e 0x16c073800b01fa 0x2c8c28f413d883a) (w 0x66c0cf8db90f3a 0x364c2568b9f058e 0x81c2158205072a 0x3f4310857b01ce)))) (q (q (q (w 0x4f430e800b1af6 0x67e20e805b015a 0x191c7368be50225 0x36e43cf87a31632) (w 0x15ec28881e11a32 0x9bc6bd8bb706d2 0xb240cf852d0bc6 0x2b409e86210c3a)) (q (w 0x2c20e80e701de 0x108c02d80fd028e 0x39c64e80ee81fb 0x137c03b4113883a) (w 0x2204437813d855a 0x40c34d419f9156 0x17642ed8c9b0096 0xd8c0af8c6d0a46))) (q (q (w 0x35c089892f05d2 0x18740738b170852 0x2b407780fd0b36 0x1522089c41d00b6) (w 0x6e62568bcd0da2 0x15e40308219156d 0x10ac0cb81930a92 0x6e46c98da9075a)) (q (w 0x10a4089852d0a4a 0x2c5c2cd800b05d2 0x35c05680ef01fa 0x108c20e805b01ce) (w 0x16e2d3861c8017 0x44006800f0e5d 0x35e2048a08815b 0x21dc4368b231841))))))) (q (q (q (q (q (q (w 0x3f66438d550f3a 0x44e0a6814b04d1 0x22120a5c57f0e2d 0xd2422441b98016) (w 0x1a7431880710972 0x4720f0c1bd0d32 0x2d5454f41f5883a 0x7d46eb4205888a)) (q (w 0x32410b8066840f 0x21f210ec2571876 0x214c36086d90eca 0x21a410381f5111e) (w 0x356430d8548840f 0xcfc43489dd0a62 0x32ac3208bad0af6 0x235445c8b190dfa))) (q (q (w 0x10c44f68d010e2a 0x8c643e889f0826 0x2c64655857b0515 0xd2638a8d848517) (w 0x21f4746889f0516 0xa2c11888c28517 0x13ba118c8ad1d1a 0x1cdc1ba801d803a)) (q (w 0xa2e38a89590dfa 0x9c40d989211579 0x11b460c8104869f 0x23e2082c0c90506) (w 0x22e21aec09d025e 0x10541c643679946 0xf64253437586b2 0x137400584e286fb)))) (q (q (q (w 0x17344a989ae8703 0xece70783b68763 0x110a1dbcaf111d5 0x31c2fc8007066e) (w 0x11e421643d598ba 0x9e0138d0887df 0x6140ff81c5187d 0x2d220e2c9350b7a)) (q (w 0x12d455d44078ac6 0x10ee66e8b52882b 0x223a238ca9d10b9 0x2272248c869155e) (w 0x1efc45744998662 0x2d4c6b8826c895b 0x12f616b8dd68973 0xa8c14e8165194d))) (q (q (w 0x12d456b8d3a89bb 0x219c46b88c102fa 0x203469f887289bf 0x12d425f84c10ca2) (w 0x383418083c11a92 0x32c42f584e909de 0x25cc514864712de 0x1ea43d787b11656)) (q (w 0x5c37543c18f56 0x13fe25d8cae89c7 0x26f465745159106 0x383c64f451d91ae) (w 0x1f1c4c5451f8636 0x235c45c8869111e 0x8144344521897a 0x147443342059172))))) (q (q (q (q (w 0x14de07388c28a3b 0x15b646b84b51181 0x1e5a120c2ab0481 0x106c45c45938e7a) (w 0x223c12485208b53 0xdcc2898ca88a43 0x1a8c37d8b191542 0x5f427787390e76)) (q (w 0x144e12284130082 0x1eba2fcc5311749 0xfa41d04613971e 0xc04d84830902) (w 0x20f400588508007 0xe6c2c8853c87d3 0x186e24888b88b23 0x220c25c86c11699))) (q (q (w 0x18ee57f85268c6f 0x13ba32ecb7d14ad 0x5f420983311722 0x1d943038caa8cdb) (w 0x1c0437d86470eda 0x19c62098d4d175a 0xa0c08280c718e5 0x1434610410588be)) (q (w 0x21f222fc3310826 0x1bf439b8bad082a 0x104c218871512b2 0x7c30444158662) (w 0x10c4219832b003f 0x1cdc39a8b2b12aa 0x12d440088310e72 0x216444f84b5153a)))) (q (q (q (w 0x2ef2286cb7315a2 0x10c44348959096a 0x2b442868331082a 0x33e4124888c882b) (w 0x19ee24c84308a1b 0xe461c783f90721 0x106c1fcc51d116d 0x227424c86708a3b)) (q (w 0x235c43d862716e6 0x3bc43388ab07f2 0x1c121fcc51d09be 0x2d9228ec0190846) (w 0xc02338c06103ce 0x34ea345c6c10db2 0xdc0ae46939566 0x1a662588a9e8d2b))) (q (q (w 0x213c22d842309c1 0x340078011007a 0x2d46a48d608d37 0x32c44bb8481144e) (w 0x191c21985eb1836 0x1d0459589730d9e 0x5f427487390e6e 0x21400d8ad10e4e)) (q (w 0x20fc20d8771095e 0xf4427845b0846 0x3c0068011048a 0x25ec66986008d63) (w 0xc0c1648c4f054e 0x13a43a086470eca 0x12bc568872702fa 0xf4427845b0846)))))) (q (q (q (q (q (w 0x3c0068011048a 0x3458886b10ec6 0x1ac6137800f0022 0x20dc1c78b290e51) (w 0xdc35886250bb6 0xf434d841b0ee2 0x1ac60078011001a 0x1ce439b8b2b1d79)) (q (w 0x5f408187268d7f 0x20dc35f84e902e2 0x12bc01b85e50c4a 0x116c34d841b0ee2) (w 0x44006803d109e 0x11622f2c6b1001e 0x1c9c23187290a26 0x1a6e13785e508ce))) (q (q (w 0x1c322cfc00d0b3d 0x442ef859f0d36 0x45c2f2800f001a 0x3420d85e508ce) (w 0x2c646554117801e 0x167e66a86090f5a 0x1c140058bcf0976 0x104c08b80191a02)) (q (w 0x177e007800d0022 0x3c008800d0b3d 0x3c00686948b3f 0x167a2f2c1170022) (w 0x167e08b80190976 0x177c3b885e50e4d 0x177e0078011001a 0x2c41f84b11a99)))) (q (q (q (w 0x642ef859f179e 0x34008870d022e 0x13c428b459f801e 0x2d3c3d589830896) (w 0x44042801b0c12 0x13ec25d800f001a 0x1eac55a81170032 0x645e784bb0c12)) (q (w 0x14b401d4517822e 0xec28b84588077 0x3c008859f0e52 0xec22c8585001a) (w 0x3c0068011179e 0x1c9a01dc59f0e52 0x167c394846f153e 0x45c00c883f0962))) (q (q (w 0xe2a28bc03b0016 0x1e7c1908b1901ae 0x2c4427885eb1a3a 0x29bc41b85170ac2) (w 0x4401e80370af6 0x45c1c0800f001a 0x35e01d859f0e52 0x15845938ac91a39)) (q (w 0x3c006803d006e 0x15bc38d45df8022 0xf401b8bd10716 0x11045ed899c8bcb) (w 0x16b42f28a930056 0x177c3b1862514de 0x144401d81170702 0x167c39484f101ae))))) (q (q (q (q (w 0x145c008800f001a 0x14b428b838e8057 0x167c394802b08b2 0x44006803d006e) (w 0x1314539402b801e 0x17345e4403b94c2 0x23b430140d78056 0x110620b8e04822f)) (q (w 0x145e25d84b50a39 0x3428b873d0f09 0x35e06b8011001e 0x32aa21fc43f04b5) (w 0xe342a587290af6 0x14bc2a98247015a 0x142c0328321076a 0x66c1b281a7129a))) (q (q (w 0x2c288803d006e 0x27843c68b1909e2 0x34588802b1792 0x1dc201bc011001e) (w 0x1f8c56c80b312ce 0x9f43d28709057a 0x2c440068011001e 0x23cc01b802b1792)) (q (w 0xac5e489e10f0a 0x2e8405640379622 0x2c6401b85510872 0x2f2458889e10f1a) (w 0x17c201bc9910056 0x10c4195850706ba 0x2b62123c4330ad6 0x67412387711546)))) (q (q (q (w 0x21400d802d0336 0x2c445f5897312b2 0xdc41b87771322 0x3c006802b09e2) (w 0x20dc4c8897f0022 0x9f45e44037806e 0x1e1a123cb110056 0x2f2412385d3006e)) (q (w 0xfb428d40378056 0x1dc21aec9bf0b2a 0xc1c394845d0862 0x239422d86310686) (w 0x111c0ac85970032 0xd743058519095e 0x31f42e3824d13b2 0x6cc16b865704da))) (q (q (w 0x21400d802d109e 0x3c008800d007a 0x1e3448a878712b2 0x175c3c288f312aa) (w 0x2c4413e8037179e 0x194a00cc02b1792 0x15ec100401b9836 0x174c3c68b191506)) (q (w 0x154c0158bc9048e 0x35c5e78c6d015a 0xf400c8459038e 0x2c440078011001a) (w 0x3e2a98898801b 0x149a008c2c30bfd 0x2a22016c6eb063a 0xd9412a40379396)))))))) (q (q (q (q (q (q (q (w 0x2165a8838e807b 0x324056ccf51a15 0x95412b87b306ca 0xd9415140d7857a) (w 0x71e21988a282b3 0x2b2100c4131a01 0x2fc1b280ad857a 0x316c07382570186)) (q (w 0x91e15e828304aa 0x1f403d80790055 0x5040ca8cce8687 0x8444ce8067058e) (w 0x17fc30083d9186e 0x184668435d857a 0x311c0548bda871b 0x4c1c68ba900ce))) (q (q (w 0xaf42ff860107b2 0x10e624d811c87db 0x18041f6835d0016 0x32c667435d857a) (w 0xb1c0ca820d071a 0x2674106843e871b 0xaf421c8c37071a 0x8361ae8625048e)) (q (w 0x184108841d0159 0x110a1c6c20d01da 0x14946288cef19c6 0x392c20f841b083a) (w 0x13741788d6d0106 0x59462285db0bba 0x29b444b43ed8546 0x1074677443990c2)))) (q (q (q (w 0xa8c0b283ed04ae 0x3b431282bd1a16 0xf21f6c35d041a 0x10fe1ae82bd0bba) (w 0x2d0466780c911d9 0x116615e822f032e 0x23b42b780c90671 0x7c447783ce8673)) (q (w 0x12a42fd84cf1b6e 0x107c06b85db0dd6 0xce420d841d16aa 0x3b42a88625048e) (w 0x176c1c941f186ba 0xf4c20e804901ae 0x35e1ae824707ae 0x15dc06481ef199d))) (q (q (w 0x11640f880d700ce 0x3b415e83ed087e 0xed206bc38d041a 0xbb4178854f0106) (w 0x2b400b816500c6 0x69c68582a309ba 0x7c615e821706ca 0x2b7c5b185850389)) (q (w 0x2c640788e1d0522 0x2cac59086fb1306 0x27643d587ad1646 0x13fc458433996aa) (w 0xfd417b833910c2 0x14941a184250632 0x15140f781c10592 0xbb4151858f053e))))) (q (q (q (q (w 0x96c55b8ea1024a 0x31142ed85dd03e2 0x189412382bd04de 0x39c10680ed0aa2) (w 0x5620f8c35d01ae 0x83612a82571d42 0x91c15e80d703e2 0x91413d81ca81af)) (q (w 0x91e54f886283e3 0x7d61ae862503e9 0x19403084a717a9 0x35c00982bd199e) (w 0xcc442c41f583ea 0x35c05581f485ef 0x188206bc0d70842 0x7d61bc861f080a))) (q (q (w 0x183219cc413164d 0x9a21a1c6090456 0x153a067c0cf05aa 0x2ff43d5435d8da2) (w 0x13144cb87da871b 0x1f6c4a18a60879f 0xfd60c981c087db 0x93431a839d08f9)) (q (w 0x6a451d443f8496 0x220a22cc57b0a4e 0x214c430445d8492 0x106c23b449b910e) (w 0x1ec00644778886 0x22f203cc07900fa 0x10a403c407b9a52 0x19ea254c42b00fb)))) (q (q (q (w 0x167469544c59656 0xd7463644cf8106 0x85c0d3435d8b36 0x21a42bf88628a2f) (w 0x6fc40d85248a37 0x151661685ea8a3b 0xa422b5c1ef0545 0x163e4c18b2b0866)) (q (w 0x22845438afd1355 0x322cac8911146 0x188467d84d989b2 0xb940064597934a) (w 0x26942cb859f85ce 0x177e17685fe8b5b 0x139c08883df0dc5 0x161467043df951e))) (q (q (w 0xa740b282f08bcb 0x27e444b42f18546 0x7162b281c48be3 0x25e44958a031261) (w 0x1abc38383a10aa6 0x308c05183e70c6a 0x1d7458c848108fa 0x6343d487ad0d9e)) (q (w 0x26cc3348e070c12 0x8c55a89ad0b0a 0x1a56278832b0666 0x186c34dc20716a9) (w 0x23442a882308c37 0x243458c8c211412 0x104c43e8e8d0692 0x148a118c42f06d2)))))) (q (q (q (q (q (w 0x118c1ad80490722 0x227c1a4c52d0be6 0x35c30d42318462 0x356c4bf43919172) (w 0x109c21280788c37 0x1ac620d8ea0884f 0x177422d83fb0a9d 0x3426b85a11086)) (q (w 0xa8c178816508c2 0x7bc21342f1853a 0x1ac415142f185e2 0xbc412a825706ca) (w 0x153c1e683b485e3 0x109421184618a92 0x7b414e82390d63 0x2d2a0f6c2f10106))) (q (q (w 0xffc2a642398b3a 0x1de45a942f18a92 0xca432946c58492 0x32c400d43298c62) (w 0x6e36c879d143a 0x1c4c43e83e51411 0x161c1f085ba8d93 0x10040b5800c87c3)) (q (w 0x1b466308b0082d7 0xe021dbc3b71955 0x188430f8475080a 0x154429f46e38c4a) (w 0xd6c65e88a08de7 0x129e00584a68deb 0x1c162fe8b8b0bfd 0x22ea384cd1b0fe5)))) (q (q (q (w 0x1f1c289470d8f4a 0x144e42b886b10fe 0xe3c22d808101c1 0x275c2134085810a) (w 0x9dc4fe8a9481c3 0x184c3f9438f81a6 0x177e16285de8c27 0xdf6300837d0bfd)) (q (w 0x1b460be82730da1 0x304a322c6451601 0x1c461688a671712 0x353a31dc63b0a45) (w 0xb3e16682cf0552 0x1c6e4358d2d10ed 0x146217bc2f710b5 0x13f627e8777031a))) (q (q (w 0x2b2393c9b70ed9 0x1f8c15180a90266 0x3ec23940ad857a 0x1ca669d88bc81f7) (w 0x1cbe30f816d0c39 0x222443b838f10c5 0x21d21c7cbb909e6 0x1cce43688711356)) (q (w 0x1b1239ec4b51145 0x150c4d547478596 0x7d41c04543868e 0x1d266348ae102da) (w 0x30823a7c39b198d 0x323afc715121a 0x2523b1c5a10b46 0x25611d81990426))))) (q (q (q (q (w 0x84e4338b011139 0x2ed211dcbcb10d1 0x2ca444f47718c4a 0x8d40e1477991ae) (w 0x13b457e8a948387 0x16c173800c846b 0x293202dc6211346 0xffc2d78e6b00fe)) (q (w 0x1e261af852289db 0xc6e276831b0765 0x86430085db1d35 0x2c1e6831b0aee) (w 0x37ea10cc41d01de 0x27ac3d68b190542 0x14ac25e857b0722 0x964211819306c6))) (q (q (w 0xea41d280cb00f2 0xe5408e8c27058a 0x3bc29686030016 0x8642fe85db083a) (w 0x191c2a986808543 0x1f1c1c889eb0f62 0x64c1b1852b0af6 0x32c03c82590846)) (q (w 0x309c16283a9074a 0x14b430182a70016 0x17f42ed841d01de 0x1a02150c2a10432) (w 0x1d7432387170f8e 0x15ec4f587a90f62 0x248c0df80950722 0xe541758299001a)))) (q (q (q (w 0x125c2498063054e 0x864301811d0846 0xc6c1d283a900f2 0x2c20e80ef0542) (w 0xdec1ba8236812b 0x13fc431421988e6 0x1b1444142999166 0xcfc27989c10543)) (q (w 0x29ea14cc299046e 0x6a414c808107ee 0x94c28e8c570332 0xe4410c85e704de) (w 0x108c02483db097a 0x1074077800b023a 0xa665dc82a08433 0x1241c88a3d1381))) (q (q (w 0x2c20e811d097a 0x315c0cc81a90532 0x12f413782530a3a 0xf4c2fb85e10bc6) (w 0x2c08e84230432 0x29ea10cc41d01de 0xa86005807f0fae 0x179c0d4826f0531)) (q (w 0xcfc1bb85251382 0x29ea18dc2370b5e 0xa8418d80810fa6 0x86419d84bd0722) (w 0x2c08e8423002e 0x29ea10cc41d01de 0xc6e20b88130102 0x18dc25d838f0d89))))))) (q (q (q (q (q (q (w 0x94c0cc81a90532 0xf6c2fb8c7504de 0x12f462b83910636 0x108c02481810542) (w 0x19c10c87ff0a5a 0x5c005811d1a0a 0x108c071841d01de 0x25620e80cb012a)) (q (w 0x17740c9839309c5 0x96c1eb83d30bb6 0x254300860304ae 0x3bc2118d0500ce) (w 0x1f420e80cb0092 0x18c1768c2680fb 0x21fa03ec07d012b 0x220442b886b08be))) (q (q (w 0x117c43e40cb9112 0x22b44688869113e 0x8662578d4c81c7 0x215a129cc1d1b85) (w 0x10ac03e42998a2a 0x10742f980ee80fb 0x9247468d6a8543 0x21fa18dc8d1111e)) (q (w 0x9ac12488811ae6 0x22cc25d861284d7 0x94a1bac8891726 0x9ac25e84f316ce) (w 0x2c08e831b06ea 0x1f620e807d0542 0x47643e8b81113d 0x1e203ec42300f9)))) (q (q (q (w 0x10a421582c7034a 0x1f448082c3083a 0x69620e80ee80fb 0x16449884b717e9) (w 0x1b9437686ab0956 0x9ae0b6833c84a7 0x14b41ad84591341 0xb0e31285e08543)) (q (w 0x2ea2162c2c504ad 0x17f2163c6010946 0xb1c15f88ff133a 0xc6e23789e8857f) (w 0x179a19ec46f1005 0x4140ae437588da 0xed21bdc04b06ef 0x15c46e281e505e2))) (q (q (w 0xe3e20f84a1133a 0xc9a1aec78b06b9 0x217a193c00d0b3a 0x9143884391896a) (w 0x221c45d887510c2 0x108420f8078874b 0x22044b8885a8753 0x357c43f43b39156)) (q (w 0x224c54f885887af 0x22c475d888287ef 0x25c2215c8b70843 0x34c42c44598596) (w 0x117e6bb844b1356 0x11ce44a869910b1 0x219a251c0af01c9 0x31ac44344ed82fa))))) (q (q (q (q (w 0xb5c46b451590ea 0x21cc6da88ba8a3b 0x21641c88aba8ae3 0x18243f98d748723) (w 0x230425888b68b5f 0x18de2638c948bbb 0x1a0674a857b1b91 0x22944408e8303e5)) (q (w 0x48e009812283e7 0x392009c0130241 0x5409040e5802a 0x2be0578078802b) (w 0x1e2054c0a900f1 0x2c403c40ab8156 0x2fe05f80788163 0x1e208cc11900f1))) (q (q (w 0x123425440798182 0x4862cd85468183 0x16421c7c0c1071d 0x9245fc448d89f2) (w 0xd762cd835c89f3 0xf822c8c4f11d15 0x111422f43e189e2 0x1b16278872288bf)) (q (w 0x2dea02bc0570389 0x189430f41c58062 0x12ac2038a088e47 0x914513812d0626) (w 0x1ee634e81bc8f67 0x220a3dfc1970a91 0xb6430547c38836 0x2e44b347d78b1a)))) (q (q (q (w 0x44403783a08fd7 0x156c240847d0006 0x1c0c342847d0612 0xf0c41682090ca2) (w 0x17bc09784310bd6 0x212037c7c50866 0x12429683c386b6 0x310450c455b88c6)) (q (w 0x1e8c58c86471412 0x1ff442b89c50f3e 0x1a1613882450f8a 0x1ffe2b281a11775) (w 0x90c140876b1481 0x12aa409c3310aca 0x223a111c3f10446 0x2e9c44041b98372))) (q (q (w 0x2a04441481b90fe 0x21fc44088870cfa 0x215c3368880904f 0x1952336c87f104e) (w 0x2d8c2198cbb0172 0x9ec59586a30cce 0xc0472384e88ccf 0x3192413c6d90e72)) (q (w 0x33140f88565035a 0x2e405a832b0042 0x1a8c5b184330862 0x9144138b231656) (w 0x21ac42b817d04f6 0x1f1441687fd1a1a 0x6b644088870c4a 0x15f42a9859110d5)))))) (q (q (q (q (q (w 0x24fc4d741f19112 0x9c40d98a271d02 0x9140ce85890b0e 0x191c49a886b1cda) (w 0xcac5918ab51632 0x34743ce879f0f46 0x20b43fe8561138a 0xda444384f10f8a)) (q (w 0x22040d6888d0cda 0x12c404889c4835b 0x223c6e988868123 0x1a5421841ad835a) (w 0x12d42f287ab1656 0x15940d88c028bcb 0x102c67385bd10d6 0x13a4273817b02ee))) (q (q (w 0x2eac3e2882d0ffa 0x28a4443888f0b0a 0x2ad43d68b190f5e 0x12d42c286090f56) (w 0x22120d8c887111e 0x6c60d681b1083a 0x9e16380271525 0x1e7c0d0821f0d09)) (q (w 0x27142b0861b8c36 0x3a40d98027111a 0x221c0f8886b04f6 0x6cc30d41f1835a) (w 0x189444689c50ac2 0x6c4074827b03e2 0x5720f8c88710d6 0x1a8c20d8aa1007e)))) (q (q (q (w 0x27140d982710f3a 0x6c40d68625111a 0x7c442b888710d6 0x11a40f8885713d2) (w 0xdec289415d835a 0x5760d6888702ba 0x6b64e28ae51601 0x1ba0d8cafd197d)) (q (w 0x1cdc59589730d9e 0x2af2037cabb0e72 0x1d320f8c9090b8e 0x12ac203451395d2) (w 0x339c74b85c50b1a 0x130470a461b8826 0x1da44aa8ada8983 0x162c25f8369141e))) (q (q (w 0x13fc34c81b8897f 0x19b642b87c30373 0x1a1616a81730601 0x19b43e1c5f306f5) (w 0x12c4037466d82ba 0x2234313800b110a 0x1cd2037c66d1102 0x18944478ccb195a)) (q (w 0x220c43f841300de 0x5744ee89e70be6 0x34ec211888480df 0x21fc580873512aa) (w 0x1894447829908c6 0x1bc42b85e70bc6 0x12f43b2886a8533 0x21fc58087410c8e))))) (q (q (q (q (w 0x2ed4065482790ae 0x1bc0ae88270c4a 0x311404240cb8cda 0x574065846306b6) (w 0x220a065c29900de 0x215c06581b98372 0x6e442b40cb80de 0x156c08d41b980de)) (q (w 0x6e4336888102ba 0x1be03780cb111a 0x1bc296866d1035 0x16343d940cb82ba) (w 0x9c436c876d1956 0x12fc065811b85ae 0x21ac3e2882d0ffa 0x21fc33688811026))) (q (q (w 0x32e0ae806f0a5a 0x154c44687711111 0x340450388830ac2 0x32c447800b110a) (w 0x21fc209866d1102 0x32e0ae806f0a5a 0xfc459e811b0ecd 0x1cdc6558a271576)) (q (w 0x2cac4798b190c8e 0x1c3c38a871912b2 0x32c2e384f30862 0xcc413882451026) (w 0x1bc296886b10fe 0x14443e2882d0ffa 0x1be336888102ba 0x34f2065cbb50e91)))) (q (q (q (w 0x3804605411b8996 0x520aec5870b66 0x4a00ac03902c6 0x27ba00ac01502c6) (w 0x72429440399572 0x6e6141837482c7 0x4020e4c4d709b1 0x257a055c0af0156)) (q (w 0x3382057c5450a72 0x1bbc228429995e2 0xe8e2c483a2897f 0x1ba265c4130469) (w 0xb940e444d781ce 0x1f2a26cc61d0c3e 0x39a294c4b116fe 0x131c3304539883a))) (q (q (w 0x41c24144c38986 0x172c1538e3a898f 0x123c151466d8016 0x240431480110422) (w 0x172c153888f0cda 0x318c39b40118016 0x19b674a88c8891f 0x1c66464857d119d)) (q (w 0x300c0bd82b51045 0x9c41228a09144e 0x1d2643a88110fb2 0x1d22048c09110c1) (w 0x2c643238bdd0342 0x1e743cf87a31646 0x15f42c18875138a 0x1d266bd852d0e32))))))))) (q (q (q (q (q (q (q (q (w 0xfc30f85d90715 0x1ecc0e784090592 0xcfc1388a09048a 0x1f7440a81b30a32) (w 0x17ec68e8321108a 0x1e7c58c8ab50d46 0x2c8c5f587a30c8e 0x231443b89c50f3a)) (q (w 0x23142c485870a5a 0x36dc2bd874911a2 0x1d266bd852d0e32 0x1dc644b857d1131) (w 0x232a40dc41b1165 0x29445ee48279be2 0x2cac58c8a091bd2 0x17ac3ce879f1646))) (q (q (w 0x20de025828306ee 0x20f64e284131521 0xb54601483f90b2 0x28243b28c410342) (w 0x2c8c58c864717ba 0x27143ce879f0f46 0x9ec32288010f92 0x19161228837107e)) (q (w 0x1dcc1bb8a290425 0x281c2098a091156 0x12c3228d79113a 0x2c0442a42139af6) (w 0x21bc3d083771452 0x21b42798d57138a 0x84e025821310f6 0x21da322c7490b06)))) (q (q (q (w 0x19144678899107a 0x21f2322cd7b0e92 0x21a42d484b11a9a 0x230c50388ad06ee) (w 0x227c025864500fa 0x209c27985530a5a 0x19f445945a991a2 0x228a3a4c57d1d06)) (q (w 0x22f444a8873052e 0x189406b81f4852f 0x18943978a6f0702 0x19142bd85a9106f) (w 0x205e40b8426907b 0x29bc41e81c908ae 0x115e322857b0b52 0x1b7a41ec57d1bc1))) (q (q (w 0x20f4430851502fa 0x218a28ac37d054e 0x1b7e2be88771cf6 0x1f42ef841b0a29) (w 0x189426c806f095e 0x16a4322857b14de 0x19143128ad108ae 0x2b4436f44578b52)) (q (w 0x1c8c06b83788a2b 0x1cbc53784570702 0x16a42bd86450c4a 0x12d45c9861288af) (w 0x14b403e857f117a 0x35c03784571b6e 0x15fc45e44578c8a 0x1ca44cf82c08b53))))) (q (q (q (q (w 0x12d42bf857b17fe 0x191603e85a91b6e 0x339406d8b5908f9 0x260c3678a291bba) (w 0x1ea43d7869307da 0x205439482d70f56 0x191445984b5108a 0x162c2c6857f1c5e)) (q (w 0x6e42d4c07d0b52 0x13fc40d41b988ae 0x16a430281b90a36 0x2e4c57c41b98afe) (w 0x22cc36e8b731452 0x21dc16b84ff0eca 0x6e46db86050c4e 0x146e302851b0afe))) (q (q (w 0x1b6400d868511c9 0xb0200dc27b048a 0x6e4467846f1652 0x38c20dcc51b0afe) (w 0x146c0dc82c188ae 0x38bc23682c08373 0x2c20dcc51b0372 0xa7c1a9835703d2)) (q (w 0xb2423180851222 0xc043b88887054e 0x191c58080770606 0x15ec3d087a31452) (w 0x9ec122817d08ae 0x27140dc882710c2 0x1de2be88750092 0x12c43d08d970ee1)))) (q (q (q (w 0x179c45885eb08de 0x22ec22b828313ba 0x15540dc88270016 0x1a6445840b1918a) (w 0x22ec058886100ee 0x6e4413800b118a 0x191c139830080ef 0x17ac31187a30592)) (q (w 0x13a42db85b3095e 0x123c0be857b09de 0x2262058c1b9104e 0xdd42f3874908de) (w 0x2c4431828313ba 0x1de03b857d08ae 0x118c36e8a290871 0x7d443a83810eca))) (q (q (w 0x12bc397886101ae 0x15ec39182c914de 0x115c38c86250bc2 0x279c0dc882700ee) (w 0x1dc38c84570c4a 0x1dc2058c1b9104e 0x119c236846f0e92 0x115c38c86250bc2)) (q (w 0x2c40dc882700ee 0x29bc257824683d3 0x209c2bd80770e32 0x2c42be81e90372) (w 0x7a6058857d1166 0x7a426c851500dd 0x189439182c90162 0x15ec41380770e32)))))) (q (q (q (q (q (w 0x12bc4ba40778372 0x15ec3128a6f16e6 0x2c60dc88d100ee 0x28a405889c5119d) (w 0x2c636b86dd12e6 0x233c2ad81ad1131 0x2c460982c90e46 0x1dc2bd8877048a)) (q (w 0xa0c43181b911a2 0xdcc4a48aa08163 0x269422a8162835b 0x189453787230e5e) (w 0x106c07141638586 0x115c2bd89a102c6 0x38e14180770372 0x160c03b855b0425))) (q (q (w 0x2c607182830162 0x15ec29184530bcd 0x2c603b80b108ae 0x369a071c40114dd) (w 0x340446141638372 0x104c456816300fa 0x6e444f80b11172 0x22e45aa823482c7)) (q (w 0x2c644078a4083d3 0x3cc03e867f11ae 0x5f402080d303d2 0x2c40dc88b90826) (w 0x21a20f4c271048a 0x12c0b181e906ee 0x58e0dc889f10fa 0x149419f81a90359)))) (q (q (q (w 0x15ec020827b0a46 0x6b6209807708ae 0x1e7c58c8a0910e1 0x22dc2098555142e) (w 0x217a0f4c8b31126 0x28a4543897318ce 0x330a0fac00b0f42 0x30e40b9824d017a)) (q (w 0x1954328866f0956 0x91a05ec0d304e6 0x11cc0fa84b1142e 0x21ca0b9c1630016) (w 0x11cc0b9885f035a 0x132a0b9c1630016 0x22742ee886709da 0x2c42bd883702e6))) (q (q (w 0x2a1a0b9c1630016 0x2ca445141ad891e 0x2c0b981ad06f6 0x1bbc22441ad82c6) (w 0x1e74126824b1306 0x12c42f580af0a8a 0x1f2444a8555015f 0x2c28881ad1132)) (q (w 0x22aa0d6c07702c6 0x227414183751a02 0x6b444e84131182 0x58c41b800b02e6) (w 0x5ce2bd84570162 0x7a20d6cb291141 0x2c40b1883702e6 0x6b445b41638af6))))) (q (q (q (q (w 0x1a6443341739126 0x1dc0b188c10be6 0x29bc1358722835b 0x17cc06b849083d3) (w 0x2c403b81b916aa 0x1f4c1c041f582c6 0x84e537872302da 0x1dc05881ad03ea)) (q (w 0x235a0d6c57b08ae 0x6e40d6800b00fa 0x2bc29b8520835b 0x189c5ba85e108de) (w 0x115c46887e9101e 0x2c403b85110372 0x6b42f4816306d2 0x1fc1c08b1c83eb))) (q (q (w 0x2bc42f42358106 0x91c54f85550f7a 0x160c516801a815f 0x22f442f84ad0592) (w 0x188c1f487d5101a 0x2bc25783f10962 0x115c00585110af6 0xda405880770372)) (q (w 0x1f1c0fa81ad02c6 0x58c2f980768037 0x17cc42a401b8036 0x123c27440af8d32) (w 0x2bc43941ad82fa 0x6e400d887d0016 0x10b200dc16300ee 0x131c15240af8016)))) (q (q (q (w 0x1bc17986bb0916 0x285c32e8d1d0f2e 0x1b9c057842f1772 0x340cb814711ca) (w 0x202441c83690382 0x2c45788b30aaa 0xd644388271048a 0x1bc11a85250a46)) (q (w 0x115c2bd8871027a 0x16042c1816300ee 0x6e445c88b30aaa 0x22da057c0b10036) (w 0x6c45c80af0426 0x1dc0dc84570af6 0xa642e1401b8162 0x15341ff83b480ef))) (q (q (w 0x23f42b540af8a92 0x4a0b1c3a903de 0x9ec07941f582ca 0x1c04341821382fa) (w 0xfc45e3426b86e2 0x32ac04c8227033a 0x53c55089a70eca 0x1ffc0bc821301ea)) (q (w 0x1a0c35486470eda 0x1c0437d899112b2 0x3a346a68bad0df2 0x21443f488210826) (w 0x5f4456889f0082 0x106c43e886904f6 0x57411888ca8083 0x1cdc655811d0ac6))))))) (q (q (q (q (q (q (w 0x208438a89591632 0x204c43e88510fd2 0x10bc7468431113e 0x414456414f8ef2) (w 0x1060258041029e 0x1cc32084471575 0x256447986fd0e6e 0x1bc218870f0e2a)) (q (w 0x3a3468088c301ce 0x22e443e82710826 0xdec4568041113e 0x21f434d8d4c820b) (w 0x21a444f80411172 0x32043ce4041820a 0x53e0d28204820b 0x1ba0bcc2830679))) (q (q (w 0x5e4113c0d70e8e 0x6cc2788041029e 0x53e43e82711196 0x118c14182271005) (w 0x234415381ec82f3 0x199c3ce8a170bde 0x1d1c03780d711ae 0x21443f48821115a)) (q (w 0x9c40a7817910d2 0x232c278887d0366 0x106c0a741798082 0x81c45c414f82f2) (w 0x53c02085f3040a 0x106020814f0692 0x1122082c1051389 0x10c419084e70712)))) (q (q (q (w 0x10cc4e288aa829f 0x1ea44b987ab1656 0x47e5aa811f1596 0x12d42b682211175) (w 0x10dc04d863282f3 0xcac1d042059a3a 0x23943708205077a 0x18341a1858b02a6)) (q (w 0x25543ce8b2b0c12 0x12042b085eb0f2e 0x230442984d682a7 0x34c3d5803b0d82) (w 0x219c28e88b70c16 0x27ac5f387a88077 0xec073820580de 0x1840c0403b8082))) (q (q (w 0x125c249857902de 0x349c2a48327075a 0x14942518197037e 0xec2bd81b90952) (w 0x14b42f98b7305d6 0x189c02080ef01ce 0x137c2c989c48077 0xec5aa80410be6)) (q (w 0x28a4237814e8373 0x1ebc11d8b2b1306 0xd9c4ec84ff0f56 0x2d5402081b911b6) (w 0xa0c12b414f8076 0x1f7c059823b054e 0xd9c6ea811f09fe 0x2d54020814f0a5a))))) (q (q (q (q (w 0x5f41e0411f8076 0x8ec3e389d905ae 0x2b441fc88db02f2 0x189c01d811f16e6) (w 0xe5c472403b8082 0x13d40878b790c66 0x53e72185fc823f 0x195435982250c69)) (q (w 0x420bcc4f30cb2 0x191c39f4011850e 0xb242e787910022 0x30ec0568d0b04de) (w 0xf6403382170422 0xaf42ef85ff0c02 0x4631488d50a6a 0x13dc164840f18c9))) (q (q (w 0x154409b850b12f6 0x1f8c2ff837d0336 0x21443f48821057a 0x191c3c3899113da) (w 0x259c05985cf0f22 0x145c3f140ad915a 0x17fc1be81370ad6 0x259c05980ad054e)) (q (w 0xe7c15f88ad029e 0x21a4061837c815b 0x9bc13f82bd04ae 0x49415e8ba8826f) (w 0x1c4c6448766824b 0x120427884b70966 0x27404d896118f6 0x230c4288821015a)))) (q (q (q (w 0x23cc3c68b190d9e 0x10cc09281370f0a 0x23542e6878712b2 0x23441cf82bf115a) (w 0x198a008c6290022 0x94166858303b2 0x1e443238989047e 0x943648e2a804b)) (q (w 0x18c4153826f0e7e 0x93c128825b04b2 0x1fa441080b319be 0x13cc538819b10a2) (w 0x191c3c68b190aa6 0xb7a012c32b0f22 0x9450940ad8816 0x17343c389911b46))) (q (q (w 0x2a9420e88d1115a 0x44447862911aa 0x13dc1278960804b 0x26e4188847c824b) (w 0x1fa445c8b55197a 0x27cc0e541379186 0x21f4389827d048a 0x1414465813706b6)) (q (w 0xda43bb8c7b09e2 0x1e343528b190d9e 0x2564219878506de 0x944f685cd0f0e) (w 0x12dc3f3413791aa 0x223c1248136829f 0x61412940118022 0x24ac34b85bd05e6)))))) (q (q (q (q (q (w 0x202c6c5821f1756 0x1fa441088cb104e 0x2344279855310a2 0xcd209bc9151632) (w 0x33940dcc3511732 0x22e45aa8cbd1bba 0x28a409b85110836 0x1e3c367875d06de)) (q (w 0x2b43c3878d0f0a 0x235446183690b9a 0x27d46d188d1115a 0x235400888ad004e) (w 0x472008c0250c52 0x2c6401388d10aa6 0x4431485cd0f1a 0x28bc456402591aa))) (q (q (w 0x4646a8011004a 0x4446b8b0d11a9 0x17344a885c48023 0x47618483a0804b) (w 0x4de20584b309cd 0x239a0dfcad50381 0x133a0e5c8190fc2 0xc741b183fb0f16)) (q (w 0x23c0124207884e 0x141c21a4025811a 0x20940638835004a 0x1e3c4ac898f01ea) (w 0x22404585d30f0e 0x2c7a012c0b31786 0x96c15385cf130e 0x1a945e1819b004a)))) (q (q (q (w 0x20d2012c5cf0f1a 0x3d441280c71446 0x1be438089590d06 0x84605980890116) (w 0x20942df894f01e9 0x20d4295837b0af6 0xdcc1988507067e 0x23c05982111866)) (q (w 0x20c404680890116 0x15ec561884c81eb 0xcfc41a852b004e 0x23c61983730662) (w 0x846418808d0112 0x191c079826505f5 0x209410887010d06 0x3d412c82830bb6))) (q (q (w 0x66c04680890116 0x96a079c2a70a5a 0x2f0c079819b01ea 0x14b40468089039e) (w 0x308a079c0251092 0xdcc19f852b0af6 0x1a9c35186ff0eda 0x20c4044808f01e6)) (q (w 0x3ce01288490a5a 0x308c5b886070081 0x22c01386250602 0x30bc42640f5811a) (w 0x30cc198883501ea 0x1bfc51486db0eda 0x73c35386a50d46 0x22404780f30352))))) (q (q (q (q (w 0x21242968831011a 0x73a012c271004a 0x1a9402ecc2300ba 0x9f42e7878d1632) (w 0x3ce012808d0112 0xb442758c0d1c11 0x17fc3128041096a 0x35c416808b011e)) (q (w 0x191c165830081eb 0x3d42a885c50eea 0x20b4046808b011e 0x2c6402e40f581ae) (w 0x22436c86db0d46 0xfa2012c025011a 0x2c7c16882a701ea 0x35c41680250602))) (q (q (w 0x3cc424808d0116 0x30f42e2402584e2 0x176046808f0ac2 0x32da012c025109a) (w 0x191c0e78e0904be 0x17343c687910d4a 0x197c046808909e6 0x1ac0268069004a)) (q (w 0x9f4027806d00a2 0x6c49285c281e7 0x1e540638831106a 0x197c046808f0506) (w 0x144035804d00d2 0x3cc424804f00da 0x154c2e040f5804a 0x296a0e7c08d011e)))) (q (q (q (w 0x224045876d1642 0x3d607a88250166 0x1a432f801b039d 0x1b4028806b009a) (w 0x9407a81cf809e 0x73a07ac0f31092 0xa9c58f86db1632 0x3d412c825b04de)) (q (w 0x3d601280f31092 0x6c2a987270b7d 0x3d40cd808d011e 0x1a4012865f09e6) (w 0x1b4028806b009a 0x3cc4244025809e 0x2ad455f4025804a 0x1d142c28c230eda))) (q (q (w 0x1b40268051004a 0x3ce034806b009e 0x308c3b98a291c19 0x6c312802681eb) (w 0x2134079885101ea 0x247c2a341cf80ba 0x73c3b785510e0a 0x15ec00d8a6f095e)) (q (w 0x234045808f01ea 0x3cc42886250016 0x278202ec05d109a 0x17442486a50f1a) (w 0x234044827d06d6 0x13402880250e8a 0x1a4035804f00da 0x96414805d1092)))))))) (q (q (q (q (q (q (w 0x23044338699116d 0x148c07181e8809b 0x1124631871c809f 0x17638583a080a3) (w 0x19a034c05102e5 0x79c08c81150756 0x1c0c203406b83de 0x11fc5d8862f0742)) (q (w 0x25643678a290eda 0x12c43a88757156a 0x2fcc38e406d804a 0x246c370844b0742) (w 0x1b40db8aab11ca 0xee42788b07069a 0x12c43f0881900ce 0x22a421388b5004a))) (q (q (w 0x231c1828535133a 0x2c0a388bf0c06 0x15ec0f38107162e 0x151c58486210c4a) (w 0x2c4c08c811511da 0xb9c14f829d00d6 0x1b608a811680d7 0x10cc05981a70fc5)) (q (w 0x1e1c4ac829d03ce 0x2282044cb130b9a 0x41c04488a3139e 0x17343c386cf053e) (w 0x1b44ce8b13084e 0x79c14f800b00d6 0x31da035c2e7053a 0x13c44ca406d8496)))) (q (q (q (w 0x2260198031006a 0x206401980350761 0x23f40f7820e8117 0x207457a89c4811b) (w 0x23e01980350c4a 0x35c3d688eb0ff9 0x16144d6881d122a 0x23c41080330442)) (q (w 0x38e211880c811f 0x2a82047c08f0115 0x1aa4019802f04ee 0x20240458ad10fea) (w 0x1d643fc808f0112 0x2002044c4f11c0e 0x2a0c520857b17fe 0x9142f5879f1632))) (q (q (w 0x20742b080891022 0x106c402408b8ff2 0x189441084b513f2 0x17cc408408b8116) (w 0x156c04588010112 0x224408808b1002 0x23e568808b81c6 0x106c402833104d5)) (q (w 0x200404787f50ff2 0xc401a808b16e6 0x22e0448811005e 0x2c40684b1089d) (w 0x22c4048031006a 0x12ec227408f86d2 0x20841b48031006a 0xd60458809011e))))) (q (q (q (q (w 0x17cc3fa82130ff1 0xd4400802f0062 0xc633c80891022 0xc41b7808b09a1) (w 0xc413e88188063 0x1e343528aa0806b 0xcc3fc802f006a 0xc440c80350bae)) (q (w 0xd943f1402f8ff2 0x1aec53e81528063 0x15142f5879712aa 0xce012802f0ac2) (w 0xa34149812917c1 0xa4c0fe853a806b 0x27c3598777143e 0xb8c1f8867700e2))) (q (q (w 0x1fcc16e8b851906 0xbc365824911d6 0xff42304089804a 0x924445408b8a9e) (w 0x38e0b28122811f 0x3ce46384f116b5 0x23a207ac4ff10b1 0x945014115804a)) (q (w 0x943f74119805e 0x54e01286508247 0x19520e7c0250ca5 0x9402c41e9804a) (w 0xbc012807080b3 0xbc012863c80e3 0x9401784aa83fb 0xbc0128660841f)))) (q (q (q (w 0xbc01288e48423 0x896017862c8427 0x2e32113c02f0c69 0x18c2118c025005e) (w 0xbc002423b805e 0x9960178638800b 0x9ae01780250ced 0x18ca13bc02f1805)) (q (w 0x9440f4299805e 0xb0601786d2854b 0xb0e012802f1991 0x8601780250041) (w 0xb7e017802516d5 0x4c215bc025056d 0x211a098c025005e 0x31c2171c025005e))) (q (q (w 0x945bc42fb805e 0xbc7054327805e 0x94673433d804a 0x940e24349805e) (w 0x940178494838b 0xbc012871e869b 0xd4e017862e86a3 0xd02189c02f0625)) (q (w 0x9407c4341805e 0x940f040f9805e 0x9463241e1805e 0x9473a4367805e) (w 0x94017876686d7 0xbc012801e86e3 0x940178328803f 0xe2601284068653)))))) (q (q (q (w 0x902167c02f059d 0xbc21f4241804a 0x15e0128056872f 0xe7e012802f0f65) (w 0x88e012802f0445 0xeae01780250c35 0xeb6012802f0e9d 0x94e017802504a5)) (q (w 0xe8e01780250745 0x2f6012802f0179 0x576012802f02b9 0xec601780250985) (w 0x47e0178025023d 0x5e6012802f02f1 0x1b2012c0250395 0x171c3a9402f805e))) (q (q (w 0x83c0a9406d8f56 0xf0611281528397 0x7c649b88f303e1 0x22c207ac0f51125) (w 0x16402e43e98936 0x159c094830d07ce 0x17bc240847d0ad2 0x1b3c4b98a170bd6)) (w 0xb3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,104584258725185665296932883),(2,1842008533760098308),(3,16980213949),(4,27985199123),(5,2089179),(6,13825851550),(7,128656283115592),(8,17047683198),(9,981874339568910491),(10,119857237680279),(12,113261375897703),(13,16712024175),(14,12986868157646108950537),(15,126044610579306241390559253),(16,2804202359321729925138),(18,614054530138126393590352691218),(19,140754468823253),(20,1715904446598553625),(21,136903023509662),(22,1044962121505898662),(23,218257487716356),(24,139100771672212),(25,4686035996358801530884),(26,777511577262194832877031866391),(27,23690125385),(28,170982581657659),(29,1144052860529049801),(30,12617973931),(32,17047691390),(33,13135396890949443747880),(34,145140366901257),(35,145140367032329),(36,1245321),(37,1638537),(38,1135026967227334780),(39,9408979025202767528167),(40,68725785681990),(43,911231467370733176041653895172),(44,15385147559110341353476),(45,1153061707843354811),(47,1657451120132210790),(51,13691617436),(52,76170222797058266249281606),(53,9408979017502830321823),(54,1724939137335058470),(55,16711630906),(56,222656339492894),(57,170428262187030),(58,1071986469458370723),(59,4685968440714855055408),(60,117111008805013),(61,1053962167693033508),(62,139104932937947),(66,70125667499472768751304840),(67,209465354182697),(68,8458710684609197477786517288271896),(69,8781708647608356454570),(70,9298230999066229366940),(71,136351925076019),(72,69518843001045619871244373),(73,1396185707433099302),(74,139103926190237),(75,495452590436851753),(82,15237235799160585879571),(83,106663500767381),(84,106663500800149),(85,7969867239336178819208),(86,8121049167),(87,8707921668563799654570),(88,136904902893679),(93,1243008891927830546),(94,421996659726593799771289012006343061741572),(95,106663500783765),(96,139103993307355),(101,1153061708111863994),(103,1396146674166128665),(104,1540281106178498585),(107,16980582587),(110,10256777031044749778965),(112,1071985918360404155),(113,981889734610804891),(114,117660831645847),(115,136903896236219),(118,139104060407995),(119,136904634491092),(120,153941828894725),(121,136354878406776),(122,963880281621651528),(124,3813849393540614601613152045934592525152256004),(125,537330662403524730311199080596),(126,70729539708095724350251067),(130,8389451812),(137,1396146674166145055),(138,31132717844411217835343876),(139,1139539913106489500),(140,104576031423285594167795716),(141,210015244476447),(142,12175328513094859710533),(143,16451042332821105475138180444626051076),(144,1148547663124029642),(145,255039224581425708654999519236),(146,27716444195),(150,1441185969377509405),(152,4612181473215975243780),(155,23623065679),(157,12349350046),(158,68726724976681),(159,130305819607204),(161,14832402589),(164,3568263526443546791099684667418792828747341842),(165,199020128329802),(167,23623065631),(169,1747438439814627332),(172,103366643720346),(174,106389567794220720227450884),(177,8781708642108717629594),(180,7969853728537095381128),(181,122608902586519),(185,1135024768070254678),(186,12987768866575594233864),(188,492746814049868006792061154962635462164484),(191,10805821596),(192,10805805208),(194,195720317820963),(207,1135023666813042772),(209,1315075283132653602),(210,16711991515),(211,11544076450),(214,8389378073),(216,1589827299418234953),(218,11678343335),(219,24025817135),(220,252565158334463871949644275778),(222,10847144907794660253730),(223,7896134315035445280935),(224,11678310562),(225,15436603559),(226,427415756355313198590093403915099245264900),(227,1531343734301212692),(228,140202699579566),(229,23576857594774246886965252),(230,8053252101),(231,1769956437951479812),(232,1049465171914481850),(239,1342130966160039973),(240,56826565841000196995517915490515304452),(241,846779545894019226),(244,1783467236833591300),(246,9187537012829906755736),(248,15237506057472110428201),(249,9298212981920484507732),(250,981889733067243675),(253,196819493969958),(254,224855362748446),(256,50033618231369),(257,202317522141229),(258,1121498570320486510),(259,71939757277226557825826978),(261,1914088669464338473),(262,954866487646421144),(263,213860246470686),(264,217708537167902),(265,215509513912350),(266,17047347391),(268,122600445779993),(270,8744716069821761413304),(271,233653469503535),(272,8523849831),(273,1751961284318208030),(274,1751936541212688388),(275,1787965338231652356),(278,128452426897000134244384806),(280,8518876981115222997058040902336516),(281,180333262315593),(282,1148544912935313583),(283,9371999959316109574342),(284,1058472920455176358),(285,1769950939722170372),(286,109961363914785),(288,1769956439092584452),(291,1053925882802716759),(297,471004797551800011190476262536428080349188),(306,1823994135250616324),(309,51509836397080758508655968491233542162),(315,2988579729715075710980),(320,27985092676),(325,103063877943512639090294824),(328,103371644043211582743494740),(330,14295179350),(331,1053962173800841306),(332,216060678782980),(336,616563962963207366777961381938),(338,255041944849009797557095907332),(344,4685968444563615342642),(347,37479504587904174327562244),(351,1153060608600088763),(352,1765463286167887918),(353,32705069070835729072779648942522450199650622390276),(354,139100570230932),(355,1153060608600088764),(359,364826208527409156),(367,8376907545761727842981900785770500),(369,255045270243748628157595795460),(373,17047216314),(374,15906717853),(375,119309629423769),(376,129758144356522),(377,1459212463790161989),(378,14094897809208229158973),(379,954873082366435352),(381,213861655527428),(392,3652793136153727483908),(393,792306108178139065286710886404),(394,1049456374747553989),(395,119860593516741),(397,140754200109209),(403,225328059175747842285173432324),(404,118779507625996565514174468),(407,180325074935878),(410,11953868503918762827842),(412,68726859595849),(413,116561655931074),(414,940872817863775675576148656132),(416,65304815857148778797689194101604581380),(417,210015244501039),(418,4612149940871892738107),(420,2878034376010418585604),(422,7220847336251717979489314869051410),(423,4058747620857011839012),(424,911157118322033837307026702340),(425,911226631667477257515941740572),(430,9408897950511454011578),(433,963883583378350274),(434,1400997),(435,25692219515670119061798916),(437,886396201178272141612754853892),(439,3383639),(440,38085258972482823352860702),(442,1121523864859771033),(443,136903493099656),(444,13893099706),(445,136903493484697),(446,9445872496306011209884),(448,122609909481630),(449,112162736734356),(452,213312570884100),(454,25703538738),(455,1139539913173803171),(456,12987489722571655471128),(459,119998653225587795881779204),(463,7464719039345298490365803657240580),(465,215511728971806),(466,8486484160889943482470),(468,1745058),(469,911162255186847036006610468868),(470,264946674236686412472698241028),(472,1783477685348655150),(473,76170148892961990068650040),(475,572017630715011113),(480,22972025741072761161400324),(481,70126220906306276447944840),(482,15385070990219155161156),(483,1712331),(484,1058450378587398298),(487,572007186294161470),(490,77682819084256290274877593),(491,1441261844404174908),(495,479135186802387433974197980284826299883538),(496,1657521482702315599),(497,202317388046415),(500,11438017271274444882022),(501,128655343566911),(502,572007186294095894),(503,117661972586587),(505,195720318345284),(506,11678310565),(507,963880281621381192),(508,1144052860528558204),(513,127558852665510),(518,193520355352649),(522,77380624522849026870829141),(523,14027440328),(524,486447590541025353),(528,1035945574522658902),(531,1761442),(533,1135033564297379926),(534,119861130461347),(541,1396255526421463078),(544,584378731052155643230454087876),(556,68723436617753),(558,117660227125299),(559,12618608884292992614487),(560,8781708644858772078762),(568,1585384726779904086),(570,131407344877727),(571,74961518342876125981769876),(579,59380205125682),(580,47832715436052),(581,1148531167496462499),(582,13355929156956256428111),(583,2891901),(588,1135017065582338117),(594,138553297944788),(595,1148539415243096220),(596,1794210),(604,93699647064350406463651878),(606,17047175231),(607,56826565858343750326584993234978750468),(608,193522569969695),(610,1896153995010867285),(614,1540300897388191817),(617,7181344845),(618,8560244124936155218056),(620,1153061708313059515),(621,139652943790294),(622,1144045709609623722),(625,8560329699376321839267),(630,138548666662945),(636,11437553330685313744921),(637,1612349146651091011),(638,1878197864107655203),(646,11438116335068922708006),(649,13171227496598783426568),(651,15906152610),(654,139654889177151),(655,8781695141207252492488),(660,12988048108997702787093),(668,16711901371),(672,58827831894057),(673,3800470683630535516198),(674,563009333358190666),(685,1121523315238314136),(686,195720251088973),(693,1058449279075770522),(694,1144052858447954015),(696,69521277980263949770620978),(697,16913375466),(698,1396252239362719803),(711,127247928980600508943941652),(712,60480388128809),(714,65894353330333916787884116),(715,1153061707843297470),(716,1058459173606678686),(719,140201558532283),(725,196819762864169),(726,1153061707843297467),(727,1720501513976012894),(728,11438017271274444341304),(740,28991832114),(746,3080313),(750,1135026967227105375),(751,140754468815005),(754,572013783632502869),(760,1035937872303865941),(761,136904701452441),(764,9445854488504773025992),(765,15705358435),(775,1720444884026638395),(777,69825297252411),(795,188022595969055),(797,127558852591778),(799,563016481123041336),(801,24763940944),(803,3547457),(804,3137661),(807,3252489),(811,170432825466915),(813,126034501461787381667807268),(818,28454961202),(820,28253634610),(822,1144052859253260399),(823,3252501),(824,1139541563380555949),(825,3350805),(826,3186967),(829,1531362425193857109),(830,56630687998025),(832,9298276010319128944743),(833,3547417),(835,3219739),(837,1400653572731174944),(838,28723396658),(840,3219749),(842,127244128451356887637205061),(843,202317522362413),(844,6107619353),(847,96723363849647967439405097),(849,3449129),(850,3481897),(852,3547433),(853,3186987),(854,3219755),(856,1071985918360535210),(858,3514711),(859,3514715),(860,68726724976666),(861,3383643),(862,14094370921041806483550),(863,194076151357525),(864,3449143),(865,69825565802555),(866,1135035757280198759),(867,3547447),(869,3416379),(870,15495544278082228994074),(871,3416411),(872,40136335654937),(880,3219787),(881,77078356174458872433131710),(883,3219781),(884,3252549),(885,8560329699376322068646),(887,30830375736082308503060484),(888,14462634706242028232770),(889,13356510122957723156522),(890,846820810159607673051306164294),(891,4685968450061173481513),(894,3481929),(897,3187019),(898,9445872506202018709708),(900,69825297080345),(902,11438017273467024924713),(904,4685882854727131406361),(907,199018987479114),(908,1135035764393869423),(909,1720503712999268392),(919,140754603065503),(921,12618608891992795234344),(926,981901275522916436),(931,53880029642790),(938,33249408106538926386593830),(941,3383659),(942,3416427),(943,187473913880649),(944,3481963),(945,140203773485214),(946,175926021529625),(955,27985199154),(957,1603340847884378153),(958,846840457122196383953077010473),(959,4612172441276031369264),(960,463903750927810601),(961,1441184869328953369),(964,1071984270166909123),(969,270248416456818729),(970,1121523314298650777),(972,563010433741979690),(973,1121523315104096440),(978,170431215001641),(979,12349358228),(986,27985240114),(987,196819762864175),(988,14905428604010761609250),(989,9150639005131887558712),(991,1071986469458206883),(993,136904701550745),(995,1245241),(997,188022595969046),(999,65289853509026811628535944),(1001,127558852796623),(1003,25636626479),(1005,1720444882751512638),(1007,69827377741884),(1009,139100771614868),(1013,544982287914344473),(1014,17613853160288775911932482322849480708),(1016,954873082366640212),(1017,210015244501051),(1019,195720318378052),(1021,1657451114092388454),(1027,1630362445917511754),(1033,5704851501),(1035,1071983719337214127),(1041,11806952091167528255520),(1045,115463853794963160203485240),(1047,131405465313438),(1049,70125667485961969869537416),(1053,1076488969238724799),(1057,1153061708111732943),(1061,58830784872498),(1134,136355147055172),(1135,66527030607922),(1136,1053952274168889438),(1141,210015244632123),(1142,139104127639708),(1143,4058770141607283581001),(1144,3137657),(1145,3383607),(1146,1135043460975771772),(1147,752167662385561650),(1149,196819762864166),(1153,59380540809289),(1154,423386199433461828),(1155,27985092628),(1158,3481957),(1160,1148548761293119647),(1161,22818234453),(1162,3481959),(1163,2941239),(1166,3088741),(1167,140754468577483),(1169,127558852403371),(1171,37782990633100968016298044),(1173,199018987479082),(1174,1071985917487964323),(1176,1342104578082299938),(1177,9298217480572712231082),(1178,195720318345252),(1181,22817710147),(1182,1540287703517159503),(1184,69825901346866),(1186,13209409044480025878607),(1187,188421),(1189,27649843256),(1194,3383679),(1195,69827109412951),(1196,3416405),(1197,1540282755446349903),(1199,68726725296178),(1200,27716763698),(1202,22951944223),(1203,66526158192660),(1205,210015244476478),(1206,60480052150313),(1207,22817710085),(1209,3416445),(1210,12987561780165693227102),(1211,25502392379),(1213,139100973129882),(1215,195721459195940),(1216,210015244378174),(1217,3449175),(1218,66524614565913),(1220,3449209),(1222,20871897182),(1223,3514649),(1224,3416421),(1225,1004422027338637506),(1228,210030344265807),(1229,66526762311736),(1231,25703465033),(1233,1153061707843354831),(1235,1333105624627839001),(1236,210015244443710),(1238,196821105041446),(1239,196819494158374),(1240,196819964190790),(1241,196821105041478),(1242,193520154107936),(1244,1540282755445858323),(1245,23891599365),(1246,1144052858179518559),(1250,3113085),(1251,3440765),(1252,2793597),(1254,1603418372179566597),(1255,190221619224602),(1256,193520355319840),(1257,106397278542245781333016608),(1258,170432422961190),(1259,1071985916682657955),(1260,25636626526),(1261,25636626519),(1262,136904768675993),(1263,69827377741883),(1265,636376444422040031404208890006),(1266,230905831211037),(1267,140754200363161),(1268,140754200232089),(1269,25636626542),(1270,8120868932),(1271,210015244443707),(1272,1042417452687376410152660303922),(1275,1153061707239121071),(1276,6308929609),(1279,1044962120431952035),(1280,127008559980710),(1284,202317387923497),(1286,25300844603),(1289,8120868884),(1290,116558433779769),(1291,25502392427),(1293,138554371563692),(1294,1441220604396503085),(1295,1414200106009714714),(1299,175925618933791),(1300,3514721),(1301,11806344093673095364656),(1304,117110606168217),(1305,1441185969377484837),(1307,23891632196),(1308,127558852591727),(1309,4685968424769855832102),(1312,202317387866160),(1313,8121049147),(1314,12349374525),(1316,202317522370633),(1321,1531325039382274116),(1322,1396185707231723542),(1326,25233924121),(1327,84632703417240687384920084),(1329,11806488197316097802265),(1330,119860459299015),(1331,210015244476475),(1332,195720318378020),(1333,1589840494832894011),(1335,1148557009912447198),(1336,66527702040612),(1338,28254052437),(1339,140754602934383),(1340,8560226109437798056007),(1342,210015244607582),(1343,107606351922296704683540516),(1344,1121522765482492057),(1345,202317522370601),(1346,193520154107984),(1347,193520154107977),(1348,22817710153),(1349,238048294281241),(1353,140754468823260),(1355,3023169),(1356,563010433809088560),(1358,23623090201),(1359,6308945945),(1360,1333096278779019272),(1362,140754468823259),(1363,81921737138232),(1364,101714825781333),(1365,196819964190758),(1367,51682885459993),(1368,196819964190755),(1370,3449191),(1372,3137847),(1373,23623090249),(1374,1612349146651181097),(1377,68726859202608),(1380,7969898772228406386757),(1381,210015244574814),(1383,69827109437531),(1384,140754200223897),(1385,995413729377616028),(1387,25703464992),(1388,136353737572516),(1390,2892073),(1392,1153061708111864030),(1394,3121505),(1395,23690453052),(1397,7822257226609442144340),(1398,202318529019984),(1400,3137905),(1403,8389599288),(1405,27985420396),(1408,23622918169),(1409,69826169520169),(1410,11544092837),(1412,122608164495519),(1413,1540287703248609302),(1414,1024121),(1415,1148539963388158127),(1417,1058450378654703779),(1418,76473266012294959618195652),(1419,1148547113099706558),(1420,3481969),(1422,1148544913472184495),(1425,3449189),(1426,24764194924),(1428,8389304393),(1429,3449173),(1430,963886878691065879),(1431,127558851878983),(1432,60480320872521),(1433,128657088421972),(1434,1058450378654703791),(1435,1396146674166276143),(1437,1540300897656692806),(1438,1396176911138701359),(1439,140754602672223),(1441,16913375389),(1449,1396149973305196582),(1450,139652608213087),(1451,119861129764959),(1454,981902380738797652),(1455,126458199302230),(1456,126458065084500),(1457,22817710157),(1458,1139541563380416668),(1463,56628875845673),(1466,1153058409308397769),(1473,563009331948642352),(1474,1396185707433099286),(1476,3137857),(1482,202317522141225),(1483,175925887311897),(1489,1135028614817333413),(1491,28253528137),(1492,1153060608599883932),(1493,24696963149),(1494,12101424440460393652249),(1495,13691756731),(1496,23623090205),(1497,83568722509847),(1498,1153061708111864023),(1499,1153058409308299417),(1503,10920972421984172711972),(1504,136355146301539),(1513,188023938146383),(1514,1139531665695416468),(1515,1540282755445907475),(1516,15384863813639971684378),(1518,195721459228708),(1519,1153058408100200601),(1521,1035944471051493460),(1528,1135017067461705822),(1529,1878052727767515162),(1530,1558297154224087069),(1533,23623090253),(1534,28253675570),(1535,1121527164602867913),(1536,7969822189045649948808),(1538,17047396447),(1539,202323562184812),(1540,202317522116677),(1542,2892097),(1544,1441268439192338492),(1545,1441185968840581145),(1547,68726725263433),(1549,25502392397),(1550,210015244607550),(1552,195720251088969),(1556,1441185969646010415),(1557,53881774571570),(1560,209464347951184),(1568,11806479187917081387033),(1569,4058770117964964634649),(1570,16711622793),(1571,8744810636617775857818),(1572,544994933439135792),(1573,544996035299770424),(1574,68726389432361),(1577,441385202833834006),(1578,1441211808303480877),(1580,195717969240100),(1581,117110606332057),(1582,136903493386393),(1583,14966595740),(1588,1153061708111863998),(1589,175925887459369),(1590,1148547113099509926),(1591,1333096278779019300),(1596,562984042308763680),(1597,229255489953842),(1598,1396185707231723558),(1599,12618626906388083589214),(1602,68727597793340),(1603,208915598770235),(1604,13578199813512101249071),(1605,25636626511),(1606,186922681475101),(1607,12545227168736659046429),(1611,1486237360290619461),(1612,14094870821151811035227),(1613,1071983718196166818),(1616,188022595969049),(1619,139654017310878),(1621,202317522083881),(1625,69827109281854),(1626,140754602934335),(1627,8120975410),(1628,1603410124566347844),(1629,1333096279047479334),(1630,188022595969094),(1631,1540287703517159497),(1632,1720444883825287255),(1639,103365637062804),(1644,139101912670395),(1647,8121049138),(1648,1720444884026613847),(1649,130305551278274),(1652,6288116494234483329109414275072041),(1653,193522570027085),(1654,23690125332),(1656,117110606168221),(1659,23891640325),(1663,210562785697818),(1665,1062978718233223331),(1666,139099832082580),(1667,139103053717667),(1669,139100973129898),(1670,140754200346777),(1673,65289890294403826093072520),(1674,23019143218),(1675,47832715567129),(1678,8389410884),(1681,66527030706212),(1684,8121049124),(1686,210015244607547),(1689,1148549312122437783),(1690,202318529019949),(1691,186922681606217),(1692,1441185969646010397),(1693,25636626523),(1696,25636626463),(1697,229255490068565),(1698,1148556460089393342),(1699,193521361985568),(1700,1441211807900737568),(1701,25301082143),(1705,1053968767715844204),(1706,563010433809080361),(1714,12819161250),(1715,1441218405373280297),(1716,66527701835817),(1719,102815747006615),(1724,138554169589859),(1725,16913350765),(1726,1144050659156230239),(1729,1135035757280305188),(1734,1603420021513486404),(1735,1657463209659842668),(1736,112161260331164),(1740,238048428498969),(1743,1720501515855061054),(1744,1396242341745344584),(1746,1144052860462088312),(1749,170978219204633),(1758,1053944575909773375),(1759,1860043277261791305),(1760,94003280755515051796291625),(1768,139654017630367),(1772,1657393389731930160),(1773,14430150777),(1774,193520355352645),(1775,138550948364351),(1778,116555145445415),(1779,13355938164705535516714),(1780,116561655005265),(1781,153937466564628),(1782,13208922725547043045462),(1783,1139530016427901081),(1785,8633923006041897058458),(1786,9298122893429356421191),(1787,139654620708927),(1790,14094267337698205089876),(1793,193520355377181),(1800,207264854679577),(1808,954852741670437013),(1811,208923115102268),(1815,1053958869560975444),(1817,1058448727910678691),(1822,66527702081572),(1823,14094276359191110991956),(1831,202317522370607),(1833,93699573277347175067009080),(1836,209464347910182),(1839,66527366152242),(1843,128653061865505),(1844,1396244542781210683),(1847,8389451835),(1865,138554371711148),(1868,202317522362409),(1870,616564567167862796102271443080),(1871,186929594695765),(1872,116558635663509),(1874,136904768561305),(1875,139654890045564),(1876,14351972229807048187922),(1877,25569321010),(1879,11437945212578613067835),(1881,175925618925600),(1884,68726053888050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475947 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c201ec03d0a91 0x54a02ecab1054a 0x4a60bd81771d52 0x35f4258800b117d) (w 0x15fc46643f1916a 0x342c44243ff8036 0x101e23584428803 0x512207c1770691)) (q (w 0x103c5204435818a 0x10e63b6873913a2 0x10fe43086991175 0x84a223c6e10425) (w 0x27dc310444f8482 0x1da229c381001a 0x1494154857b0626 0x6a40d78c6b048a))) (q (q (w 0x12e43de885f10aa 0x190c524407789f2 0x341c1d444558826 0x5ec0bb835088af) (w 0x114c41d872e86a3 0x3432239c6e30c4a 0x1da21eac46907aa 0xb44020446985be)) (q (w 0x111e22383a088ff 0x2a1a248c1b30a85 0x12c442f41b18362 0x6340c7822c8927) (w 0x20c03f8380831f 0x92416e857080ff 0x1d940f886d48107 0x1b4305422d84e6)))) (q (q (q (w 0x21cc16b81b30ae2 0x2252036c8bb0b0a 0x106c45742739652 0x125e3278210892b) (w 0x9ca24dcb2f0891 0x9ce460842f0076 0x20aa189c3131411 0x255447986fd0466)) (q (w 0xcc4218870f0e2a 0x22bc5aa8aae8467 0x22542f982a110be 0xb7412480830466) (w 0x10413980d700de 0x289a041c87304e2 0x1252119cd411712 0x9ce36a895513b6))) (q (q (w 0xa863b287c310bd 0xb5c04188a304e6 0x104439827100da 0x9ce2c5821280db) (w 0xb762b082450efd 0x21cc00d8b251505 0x79c66744958ac2 0xa7458980a90947)) (q (w 0x107c60982c9053e 0x1bc3ba82a70c8e 0x9146aa8a831532 0x107c03c84a28153) (w 0xa9c16489d7053a 0x25dc2f68c1300de 0x1dac3ba89730c8e 0x2c4a255c2450ac2))))) (q (q (q (q (w 0x32403c816303ea 0x1ba453f819b04b6 0xa9c15982b503d2 0x17b203cc41f085e) (w 0x8ac05e40298052 0x23cc4c786471826 0x22bc3a1874b0e9a 0xad403781ed00f2)) (q (w 0xa415382ad0566 0x282452084110816 0x217c054857b0956 0x91424a85610faa) (w 0x24ca03cc42f10e6 0x317412c844306ca 0x11b40258375070a 0x1e41bb80c70506))) (q (q (w 0x71a03cc4950bd2 0x66c59582590166 0x22543ca88bb12fe 0x2c8c14188a31652) (w 0x158403c85eb0f3a 0x73c11582c080f3 0xa46208c130566 0x217a014c27b153a)) (q (w 0x2824208802900f2 0x2c6451486471506 0x17ac3cf87a10f46 0x21cc12285610faa) (w 0x17fc176837c8053 0x35c3c0806e80f3 0x1c1448f81211176 0x1b401488c10c4a)))) (q (q (q (w 0x2a61538873048a 0x2304054856f000d 0x2ed438640a98052 0x345c36c88af0d82) (w 0xa0c165885f1826 0x50406b825700de 0x1894054860106fa 0x91403680291182)) (q (w 0x2304312802710e6 0x22ea054c06d0052 0x2ad42d582cb0542 0x16f43ba86470eda) (w 0x35c0378553048a 0x2a445e88730036 0x217a05ec0291182 0xdf415387830636))) (q (q (w 0x177c32380bd052e 0x6c2a985bd0eea 0x189412280a9117a 0x21cc03680291182) (w 0xa42e688be8053 0xacc6a4863e80db 0x2d5c20d88a28153 0x94c17940bd896a)) (q (w 0x201c6f38bab0b7a 0x1437641c78afa 0x9ee4e288b684a7 0xa5e2e7891d0a1d) (w 0x104c1b6832506d5 0x26ec37e83471616 0x24544a287871322 0x1e141b784f10f1a)))))) (q (q (q (q (q (w 0x164443842a18b9a 0x168445985550637 0x1874173857b08a6 0x12bc02d88b10c42) (w 0xd1e00580290962 0xdae2f4852d0855 0x29dc2b08c31190d 0x12bc1b588930826)) (q (w 0x1bc00580290962 0x14e45aa4347868e 0x224c1228b8286d7 0x1bc0e8852d10e2) (w 0x12ec5aa84af06d6 0x7461a385610082 0x12c4020800b0051 0xdae45983478976))) (q (q (w 0x16c1a3831b1161 0x14e42578b5514ee 0xd1c210805b8ac2 0x9bc16e88708637) (w 0x10416882ad0bc6 0x16c03781d10016 0x2b845aa41d1868e 0x12bc1b5831b03a2)) (q (w 0x1ae423d892683a3 0x1ee218dc2ad09e6 0x158418d436b84ca 0x14d400d805b00de) (w 0xc6e005802903a2 0x14d400d805b0409 0x21c202dc04103a2 0xd1c45841d1868e)))) (q (q (q (w 0xdf6626806e840b 0x189a02dc31b00b5 0x16e005805b0bd2 0xb2427282710601) (w 0x2a0c504857b0c46 0x1e7c3d18b190c8e 0x91425785610bd6 0x16e02d8b5503a2)) (q (w 0x1ce203fc07f0c45 0x1efc6b2431b898a 0x15ec19f8c6d162e 0x32ac1b688cf0aa2) (w 0x2c6437e8c211412 0x19ec24c8715121a 0x104c18d84e7095e 0xdec43d889d1156))) (q (q (w 0xdcc01f83768637 0x37d465f87210dfa 0x104c0058029116e 0x106c44e831b1192) (w 0x2c64655828a8843 0x240c40987150ac6 0x104c44e867b0932 0x232444e84211156)) (q (w 0x1cdc0ae428b8636 0x57640989590ac6 0x22ac145867b1206 0x1f9418d88c90842) (w 0x2eb443d428b913a 0x19ec24c87150dfa 0xa2c43384131156 0x106c2ee431b913a))))) (q (q (q (q (w 0xc6c145800b17e2 0x2c141804c8517 0xb24345850c8637 0x32d2210c61f09b2) (w 0x15ec2d1822d0392 0x343443384ed0842 0x23240d985db0636 0x21ec13882450a5a)) (q (w 0x36440cc431b8516 0x15240e183a71686 0x7bc4eb892d08c2 0x6660058427002e) (w 0x6cc0378dc10a19 0x256452943a784e2 0xd3c3a885070336 0x22ac2bd8abd0b22))) (q (q (w 0x13c41d3841b0332 0x21ec122852d1192 0x83a1a7c31b0516 0x170c32582d30816) (w 0x1db43be869f0843 0x51c35a86a90c8e 0x343ab8759156a 0x15ec2d185a1157a)) (q (w 0x91429688c909e2 0x22dc2ee828b10f6 0x1082229c00b069e 0x1db43be869f144e) (w 0x2ad435a86a90c8e 0x13c455e87570eb2 0x125a210c271048a 0x1aa4323877d144e)))) (q (q (q (w 0x9c43ab87590d6a 0x22ac48386a088f7 0x11405980c71542 0x83c4eb864b0f4e) (w 0xda434f8a270592 0xc6c13882450366 0x161c22983a701d2 0x177445b84210b12)) (q (w 0x232443d800b069e 0x292229c28b0a5a 0x2cc06a824d0216 0x193412c823b041e) (w 0x1df40cd819d0c96 0x1b54351898318de 0x14641a584530db2 0x10842c3858908f6))) (q (q (w 0x23240d984f10fca 0x21ec13882450a5a 0x22dc2ee831b0516 0x1340058029069e) (w 0x2322052c00b069e 0x35ec29680d58d8a 0xa2052c28b014a 0x132085c00b0d32)) (q (w 0xc6e145855b0016 0xc6a0dac22f0369 0xa2a117c28b0be6 0x35218dc0a51d4a) (w 0x71a06ac22f1af6 0x1adc55883e10d2e 0x1d443b58761043e 0x1ddc332868d090e))))))) (q (q (q (q (q (q (w 0x8ec378434f89e2 0x1dac4d88ab107c2 0x42c45b44218ea2 0x2a2c3ac410b88c6) (w 0xcfc0f689af054e 0x1340d98085074e 0xa2c005887b0092 0xc6c43388c901aa)) (q (w 0x219c085822f014a 0x2aea026c28b0636 0x13475340858ada 0xe45c240a58f86) (w 0x29402683f88073 0x35635e83a8814b 0x42e2c681af1475 0x22ac23c80370109))) (q (q (w 0xde02680a5113a 0x235c4de899f13dd 0x13444e8423116e 0x230405280e700de) (w 0xd0c1094037806e 0x49c24040858236 0x1b3c3d58b2b0866 0xcac00f411b8f52)) (q (w 0x25643d584310866 0xea00fc71d1306 0xde01b80a5009a 0xe741cc81d70781) (w 0x14f429f824f009b 0x602052c75b12c2 0x30343b241398272 0x76c28086f28303)))) (q (q (q (w 0x7a431282270bfe 0xcb405a88770082 0x25bc6558d3b0646 0x2c644aa84310866) (w 0xaa41558b2b0eba 0x1cdc39d8735054e 0xb2c58086d10e72 0x2b5c3f9422f8036)) (q (w 0x1c0c001424f896a 0x4bc0f48153044e 0x10c42f78a170646 0x25644b986cf1a6e) (w 0x17a4217803a8007 0xa2e0cb84608077 0xc6e3248d3b0081 0x26a459484231125))) (q (q (w 0xc6c04180e7097a 0xec020842f0c92 0x26c09381108077 0x2ec404d80ba8107) (w 0x28a42198481153a 0x1e5c3d08b2b0d76 0x2b9c55d41118f3a 0xcb62b08c068647)) (q (w 0x5b41bc8ad10701 0x6c29a83de8687 0x12045d8809b077a 0x28a42198431180e) (w 0xc345958b190d76 0x1e743cf87970f42 0x2c01485eb0a8a 0xe9e2b083818076))))) (q (q (q (q (w 0xa1c2d6817300a2 0xec21785e90686 0xcb2028c4af176e 0xd0e4e2879f1632) (w 0xec5db805114ee 0xd0e00d834280a3 0x17ac15385510079 0x7bc055403d8bde)) (q (w 0x2ae0908549075e 0x109c00a808d0ad5 0x2d0c0bf8d130206 0x2c58e800d0156) (w 0xab454483d6802b 0x2cac323801500de 0xd0c01e879d0f46 0x176c2ec804b02d2))) (q (q (w 0x14430c86170bd2 0xd84358408d8076 0x14946b2842d032e 0xd0c055c00b0a46) (w 0xec0288617085e 0x17a40344051811a 0x10b46b24069885e 0x1462f98050811b)) (q (w 0x14401d8c690685 0x5cc07e838082d3 0x6c2f4856100d2 0x5fe4ee842f00b6) (w 0x22a0dfc07f037d 0x6fc3c481c91246 0x2c5c29185250fa6 0x144005817f0b36)))) (q (q (q (w 0x5ac64d417f8076 0x3844eb82350206 0x4f45a1806f18be 0xe5443681210ac2) (w 0x1aec514847d1576 0xf425787970f42 0xd0c025859b162e 0x5a40bf85db0bb2)) (q (w 0xec00580290bd2 0x10b40e0405180a2 0x1fe005807f0a4a 0xf0a028c5f300a1) (w 0x1ba081c52d08c6 0x116c6b7856101fa 0x169430a882f032e 0x149c31d857b0b36))) (q (q (w 0xec02481030a46 0x2c6460340fd80a2 0x178209ec9c50f3e 0x40c1a140fd81fa) (w 0x109a0b4c0510092 0x166c2308525032e 0xd8401d800b02d2 0xd0a07ec0fd06be)) (q (w 0x1440248103176a 0x2ac58b41698076 0x3f43c485231326 0x1440248103085e) (w 0xbda055c03b0b36 0x53c1b88eb302fa 0x191c218832d026e 0x1e8c5958b191452)))))) (q (q (q (q (q (w 0xf43ce879f0f42 0x176c29a87c7085e 0xa4302859b0156 0x12408185110016) (w 0xd0c0b4803b00a2 0xf602880490206 0x166c03f808d0a49 0xd3442a407f8016)) (q (w 0x2ec404d8ddd048e 0x10c42408471153a 0x2cac35d8a290866 0x1e743cb87a11646) (w 0x2c014807f138a 0x10bc01e805b0076 0x2ca41fb407f80a2 0xf402d807f0a5a))) (q (q (w 0xe842a2403d80a2 0x1c2c109857d096e 0x1411d83e10842 0x87c126832b0666) (w 0x34740c48ab51632 0x1e743cf897312be 0x27145948561020a 0x1fe22c885480a3)) (q (w 0x18415c81f503c5 0x13a450b8e66811b 0x256459587370f3a 0x2ec41a9409b80b6) (w 0x2c64514814f026e 0x27142b0879f0f42 0x16c01d800b0052 0x29e4224409b8136)))) (q (q (q (w 0x2ae27384710812 0x3a7a04dc57b0135 0xe141c383db175e 0x15146898b2b072a) (w 0x15842f3813b0f3a 0x11bc1418573138a 0x10bc25284750136 0xf402d800b0052)) (q (w 0xf7a04dc5e90076 0x120413d8c1b17ae 0x1cdc3ce89e508fa 0x2564595836f0d76) (w 0x2c01484330e1e 0x17a401d828700b6 0x1e9c05980bf060a 0x2c21685350506))) (q (q (w 0x29a07ec42f0076 0x4e4750816f01ca 0x26e418483de814f 0x11f424084711762) (w 0x1aec51484330862 0x1e5c3d08b2b1306 0x2ebc2f783b90f3a 0x128a072c287054e)) (q (w 0x394584829d014e 0x14d402d802901fa 0xb9c217800b085a 0x26c2d185a1001a) (w 0x3a7426a409b8076 0x85c2a583c714ca 0x96c622806503ce 0x2cc1908257199e))))) (q (q (q (q (w 0x3944e484330862 0x10bc29a842d01fa 0xec02d800b0052 0x4c4123409b8136) (w 0x2cac238896f029e 0x27143d08a290f3a 0x2cc0b880fe814f 0x1f2c21984e9019a)) (q (w 0x11bc1418ded01cb 0x260c55a8a29014e 0x27143ce87a11656 0x16c01d800b0052) (w 0x26e04d801b007a 0xa1c02d83a700d1 0xa034c09b1126 0x2ad42c7805909fa))) (q (q (w 0xacc39c87370fa2 0x1a41918abb0cfa 0xec02d800b0052 0xe04d803d085e) (w 0xa9c12b80b30b1d 0x2aec19182830e72 0xc4588897087e 0x16c01e800b085e)) (q (w 0x242001c09b0076 0xd140b940599cde 0x1bc21785e90be2 0x1a601e805b0006) (w 0x2cac4c18a2901c9 0x2714215879d0f42 0x16c001828308de 0xec0058029007a)))) (q (q (q (w 0x1ba034c0690bd2 0xa401e800300b2 0x166034803b0016 0x1642388ae512ed) (w 0x16c001806f00d2 0x16633981108007 0x1c2c1d081190f31 0xc244b782af00b2)) (q (w 0x11f43ce8b2b0862 0xe82034c7970d76 0x54c27b870305be 0x2fd44b7806906ce) (w 0x1e7459584310612 0x1aec240810f08fa 0x16438540698f2e 0x1a405885350742))) (q (q (w 0x10c423e83090ac2 0x1e743cb8b2b0d76 0x139c09b8411138a 0xec0058029091e) (w 0x1f2202cc06f0006 0x13c40284069939a 0x24635f8aba80a3 0x26e2bd81990161)) (q (w 0x2a0c053c05110e9 0x2c8c58c80690136 0x27142b0879d0f3e 0x17a44ee82830122) (w 0xf401d800b0052 0x16602c8003088a 0x16443087bd00a1 0x111401e800b0052)))))))) (q (q (q (q (q (q (q (w 0x1660d6803b0006 0x9bc272822b0601 0x95c10785c50b7a 0x2d8c05981530692) (w 0x191c67b85610866 0x1e8c5918b2b1632 0x27142b0879d0f3e 0x12cc15382b50566)) (q (w 0xec0058029096e 0x2824053406980b2 0x14441140918ac2 0x2cac4b787a30c8e) (w 0x21d2028c5ef0f3a 0x9640cd893504e2 0x244272805104de 0x1e7c58c8b230ac2))) (q (q (w 0x17bc3ce8b2b12de 0x111401e84330166 0x1e74595800300b2 0x2c01480690bde) (w 0x39644e240038076 0x264134403b8036 0x31545198e3c807b 0x1662d181c880a3)) (q (w 0x1a617e814d0605 0x2460dd82d304cd 0x26e439800b10f9 0x71a053c6870105) (w 0xa245cb40b1891a 0x275c1d440e58eca 0x40e2c1821281fb 0x2963bb82510149)))) (q (q (q (w 0x112422680d30925 0xa542e8878506de 0x256c6254111883a 0x1e3458c8bd307c6) (w 0x22fa08cc78506de 0x2582098c029161a 0x4e61958505005e 0x33e64480cf06e1)) (q (w 0x4ee0c2824b04cd 0x21ca0a6c62b18d1 0xa445f816984fa 0x5ce27a81c482d7) (w 0x112a0bfc1330fc5 0x3a620abc15702b6 0x4c4460415b9632 0x23b4062885e8333))) (q (q (w 0x268c3158873130a 0xb24245808b0a92 0xa445f89d703de 0xa52062c59b002e) (w 0x22fc063885f0912 0x31444280b30052 0x65c5008598835b 0xafa0b6c08b02da)) (q (w 0x27bc14a41bf8c52 0x1e1401488bf12aa 0x6fc44288bf0ba2 0x230c09888c10052) (w 0x6fe01488bf04ea 0x2d4c44280c50705 0xf342eb878511e6 0x21cc2a4854f04f2))))) (q (q (q (q (w 0x31b40d48193032e 0x6fc2cd8029117e 0x6b41bf8442818b 0xc5c1e581970a4a) (w 0xfec532846106c6 0x7160df859b002e 0xba4088815f0869 0x5ac1c788ed0bee)) (q (w 0x48419f8029117e 0x153c0f5892d01c6 0xb2457080c5038a 0x18ac0df859b0836) (w 0x5b40df802915c2 0x3160df859b002e 0x6b422185f51d25 0xd8c18a812106fe))) (q (q (w 0x149450081c9038a 0x65c0f581e518da 0x31458b8c690116 0x31600b81bf0b36) (w 0x23b42fb80c90289 0x21ca071c199071e 0x66408b82a716de 0x151c1da80630796)) (q (w 0x59c0b0861f01c6 0x7ac06288bb0032 0x275c44280170116 0x38e20d84da8033) (w 0x17dc67840198032 0x187c0cc814591da 0x641fe854701c6 0x6600b808b032a)))) (q (q (q (w 0x22e2028dd109c1 0x185409880271181 0x6600c80c50116 0x21ca045c1ef1a15) (w 0x2aac0a382510246 0x1d8c4a28cb709f6 0x13c43ea86230af6 0x1e141b7878d122a)) (q (w 0x6401488bf0b9a 0x31445d841b115e 0x1fca00cc08b110a 0x173c3c28955017a) (w 0x230c56588ba8117 0x1e144aa8019018a 0x66400c8c0500da 0x348c0cd8ad88033))) (q (q (w 0x110c6b38321054e 0x22fc23580c710e6 0x261443940bd8052 0xa8444a80bd10be) (w 0xb2406288bb09e2 0xa445f82950032 0x1e443238199071e 0x640b585d08033)) (q (w 0x221200cc029117e 0x22f401488bf1486 0x31c6f5885e817b 0x66c05e87e30166) (w 0x22fc14a801900f6 0x1b43c7898f0052 0x7bc17840198332 0x23dc11c406d884e)))))) (q (q (q (q (q (w 0x2f66ee833480f7 0x14aa00cc0190751 0x122c45d85a506b2 0x21cc0d384010ef6) (w 0x7dc3f18365160a 0xaa41048913110a 0x264409888c11186 0x22fc2e8878712b2)) (q (w 0x31600c88a30052 0x228c0148967117d 0x2ec04c807281c7 0xadc0f4866f01c6) (w 0xa041988895018a 0x1e1c09880e90faa 0x22fc2e8878511e6 0x31600c88a30052))) (q (q (w 0x2564071cc8d1145 0x2d8c06241318f0e 0x17443c389590262 0x644518029117e) (w 0x31601488bf02d2 0x5ec098c36713d9 0xb020a3c2ff18aa 0x27b4277832b0476)) (q (w 0x1594098817b1762 0x24125814705a6 0x1e1c06287d50eee 0x1e44323878f1452) (w 0xa445f88a30b9a 0x1e1c6a1816b0032 0x22fc00c88a30b9a 0x157409440098052)))) (q (q (q (w 0x5ec04f81f90292 0xbf4147828d0276 0x924165807305fe 0x23cc3c8864704ea) (w 0x1e1c4c886cb0f0a 0x228c06280090b9a 0x1f5401488bf0032 0x74c0d0865a813f)) (q (w 0xb240bd840104ee 0x359c18180690456 0x1f541228a831412 0x5ac4398029117e) (w 0x230458c8647013e 0x32143c3878d0f22 0x22fc06280090b9a 0xf9406740098052))) (q (q (w 0x171c4398a831412 0x9fc71e8a711a52 0x1e14479878d1632 0x22fc004885f14ba) (w 0x2a9c12d40698052 0x217c13f80690336 0x228c01488bf0012 0x38c15b40698032)) (q (w 0x16e41818301059e 0x1a42b18d4909de 0x25640be827f0faa 0x191c3c78a290f0e) (w 0x2442f8a5d0f22 0x17a400c8029117e 0xa9c5cb887280d3 0x29743c8864700d2))))) (q (q (q (q (w 0xa445f800910be 0x9fc57b88c080d3 0xa445f800910be 0x10bc045400980d2) (w 0x1a601488bf0012 0x924044800104d5 0x23cc6a587871302 0x255416889a911d6)) (q (w 0xa445f85d10f0a 0xccc14040018012 0xaa4155822302a6 0x40be8a630602) (w 0x1e1c45182d10faa 0x23ac3c886471a96 0x17443c289550fe6 0xa445f800900d2))) (q (q (w 0x601488bf02d2 0x83c06e822904d9 0x27401e40698cea 0x2ec0978d38807b) (w 0x259c034866b007a 0x35044ed860b1302 0x1e444aa88f30c8e 0x2445185d50f0a)) (q (w 0x6401488bf04ea 0x1a600480e905ae 0x22618085b709dd 0x1e3c3c88a290c8e) (w 0xa445f827f0ba2 0x351c2f5408b82fa 0x22c305409d867a 0x22e004806910be)))) (q (q (q (w 0x1a401880191d41 0x4442897b0802 0x64aa808b0592 0x191c054809d09d1) (w 0x1e3c3c889731452 0x446085d10f0e 0x1f544aa808b05b2 0xa445f827f0012)) (q (w 0x252c034885f02fa 0x22fc034885f04fe 0x2efc1b840018052 0xa62c18e4e8013) (w 0xc61ce83990781 0x222a034c04111a9 0x19a4366408b80de 0x27e06b8036813b))) (q (q (w 0xc8405540a98006 0x2cac4c18a290862 0x2ae67087ab0f5e 0x2ee45089f91125) (w 0x255459d8b2f0c11 0x31639c87351306 0x11c2027c59b009d 0x2ebc10e40ab8156)) (q (w 0x21c46558892819f 0x38e3b18ca681bb 0x11f2074ce27006d 0x3a4681839500b6) (w 0x182c3d489730d9e 0x15ec07182e70082 0x15ac15382bb02c6 0xdc16483a90836))))))) (q (q (q (q (q (q (w 0x3a620e800101ae 0xaa094c625057d 0x2d0a015c2e705ca 0x38c23082150252) (w 0x7d403180af02ca 0x3a414d841d083e 0x38e07e80af8752 0x2712074cd150895)) (q (w 0xe5424286b70f42 0x6420d805b1a06 0xea41e48107083a 0x120207ec037015e) (w 0x15442f687970d76 0xf2408382a701fa 0xdc02d841d0032 0x2bc1d48b130836))) (q (q (w 0xe545f987a881fb 0x1046028d0313d6 0x41c07e812911da 0xea458983c9026a) (w 0x38c2bd841d0032 0x16840154019815e 0x2be4e280368057 0x1cf44ec87a912e6)) (q (w 0xc00c80e70082 0x2ba071c0d7006e 0x145c2a340fd81ae 0x1204083829f0056) (w 0xc7c07e87970d76 0x412b8255017e 0x216c141842d01c6 0x39c02d88a1153e)))) (q (q (q (w 0x6406b80370006 0xfc1388aa08057 0x22941c5886f1bca 0x2a1c44885f308de) (w 0x102457640fd87a6 0x3f42a383db0af6 0x16c4508a9f10b6 0x129418e83190006)) (q (w 0x2c643ce86a3175e 0xe543d08a290f3e 0x17bc3cb86bb08fa 0xdc02d802b054e) (w 0x64073800101ae 0xac05f87a68057 0x2a7c42d842d0506 0xc073805b1142))) (q (q (w 0xae00c80d7006e 0x35c01b8eab0bdd 0xa0c30c801481fb 0x2444070804b08ce) (w 0x2ed42cd8bff1822 0x1e8c32380e30056 0x35c01b80030bde 0xca410940158032)) (q (w 0x31e4519817702f6 0x4a62f787a30c8e 0x8444d78307005d 0x93409482d504be) (w 0x6dc3e680fd0496 0xf8459183f3020a 0x2c643ce8ab50ac2 0x5445285ef0f3e))))) (q (q (q (q (w 0x35c01b80030032 0x54138886e802b 0x6406b80370006 0x95414181ec802b) (w 0xdc01581050336 0x5600a82a701ae 0x1d4496808d1435 0x22942cd80e1084e)) (q (w 0x39c071802b002a 0x35c01b80030032 0x2c64541886e802b 0x6c2aa8a170f3e) (w 0x2a404f8015114e 0x19a42798c7e8033 0x13cc431402b9306 0x1d64c18ca10cd2))) (q (q (w 0x139c27484130479 0x21546508870811b 0x1c743b58a8301c7 0x1f0c2ad856115f6) (w 0x2c00080370032 0x3f606b80150036 0x4f42aa82471165 0x106c00a801b00b6)) (q (w 0x1f0c06b803701fa 0xc6c01b40fd8032 0x207ec0d701fa 0x6407e8129883a) (w 0x224419c809e81fb 0x4be00a8b330036 0x27a00cc41b0031 0x154c3fd876b15f6)))) (q (q (q (w 0x3f400a88c50036 0x1aec69a81c6813f 0x34741258761043e 0x1e7c3cb876b0736) (w 0x271457d8545069e 0x35c01b82210136 0x21c443b87c111de 0x17ec00c859103a2)) (q (w 0x27c217801501fa 0x35ea04dc0150036 0x26e00a809b01ae 0x39c0008201025d) (w 0x71a04fc3690136 0x6ec3b086bb143a 0xe6c125825f04ba 0x1e7c3cb86d70ed6))) (q (q (w 0x15141a78d1d0076 0x2d7450b809f15f6 0x17ec01b85610036 0x229c3e680e70002) (w 0x228407e88a5002a 0x2a406b80190136 0x17e200cc37d002b 0xde4239403b8c4a)) (q (w 0xdc01d809b8dc6 0xb1a00cc0150032 0x2dbc21582a70c4a 0x5403780190836) (w 0xee00a809a8033 0x6620d801910e1 0x33a45c28bb30b61 0x26e00a806f0492)))))) (q (q (q (q (q (w 0x25540778d3b0001 0x218204fc6d50836 0x91404f8c131502 0x21d400a806f0596) (w 0x304c4ee8860813f 0x86453740a9848a 0x277401b857b10c2 0x25cc58c897700be)) (q (w 0x14c405486d70db6 0x172c165809f00d2 0x225c43a801500de 0xdec2f983d480bf) (w 0x1bc3e38072813f 0x1f2c39286c7002a 0x1d43b640a98002 0x9242a9801b1506))) (q (q (w 0x218c42a801500de 0x1f0c054800101a6 0x2714043807e80eb 0x1f0c01b87c700ff) (w 0x1da043c01500de 0x1f0c222852d0f8e 0x1eac3d886470d82 0x1de00a806f13de)) (q (w 0x103426689650755 0x2fd43de807701ea 0x1b3c58c8a291942 0x1ea43d687af1306) (w 0x10425e89ef0f56 0x1bc04380270c4a 0x543e18347088a 0x1d620e80750002)))) (q (q (q (w 0x31ac18782a901f1 0x323c3618ceb0cae 0x28a4323844910aa 0x36c59586c11306) (w 0x1ec40e68b2d01a6 0x92401c87ab0f5e 0x9bc14184bd0fe6 0x111400a806f0b96)) (q (w 0x5ca01cc041068e 0x33ac5d886c301b2 0x1bc757896f0896 0x10423c8347002a) (w 0x2cac22280750016 0x1b2c3d589830d82 0x1fcc3d78a290f52 0x1041a3801500de))) (q (q (w 0x154422040778016 0xfd4603859d1bde 0xb44ff8a390a46 0x1f406085f30bce) (w 0x23b458a40878952 0x40404080c3082e 0x12c04385d91802 0x112c19d833f019a)) (q (w 0x2a9406084290892 0x1dc2f9803900fa 0x1eac4c18075088a 0x1bc3f987ad1632) (w 0xd1c0058041002a 0x1fcc3d48973015e 0x10400a806f068e 0xbe450f40398016))))) (q (q (q (q (w 0x20bc049816f020e 0xb429181a90b3a 0x136c0b8801500de 0x1b041e7833f05d6) (w 0x278c3d486cb0f56 0x1ebc51484e902e2 0x3341a3806f0fe6 0x111400a84bd07da)) (q (w 0xe400086250082 0x84203bc2830be6 0x644113832703aa 0x33ac1248a1f051a) (w 0x1dc11b83dd05f2 0x278c29381a90126 0x1b2c51484e902e2 0x73406c80db0d82))) (q (q (w 0x1ebc187833f019a 0xf3c1f687ab0f52 0x10425e87f30d86 0x5403785cb0c4a) (w 0xa0c01c8001068e 0x244c07d40778be6 0x37a43d580cd1656 0x10430987f307da)) (q (w 0xd1c00a806f0196 0x17cc14180390002 0x1dc4f48075088a 0x2a0c27984688103) (w 0x3c44c886d0f92 0x2943b440878402 0x2ccc65584f30ed6 0x1f344378891114e)))) (q (q (q (w 0x54037801b010e 0x32c23f4087868e 0x5c40bd80870102 0xe4000801500de) (w 0x20603b85f300ea 0x299c04380cb00d1 0x1cd4367895517ea 0x172c04084e90e6e)) (q (w 0x41a3801500de 0x1dc03a85f30072 0xcc4072886c80ef 0x191c218848105ee) (w 0x1cdc3a08b2b0d9e 0xd1c3f8808d0e72 0x5403780390002 0x2aa040c07500ee))) (q (q (w 0x111400f80c50936 0x8c200fc52d068e 0xac3de88630596 0x1e41538249155e) (w 0x7c0348625009e 0x5403783470b96 0x14b4222807500ee 0x1dc02480390002)) (q (w 0x2abc42d401f8102 0xd1c00a806f003e 0x304200fc07500ee 0x191c54388910be6) (w 0x25dc3d087a31452 0x7c01b8003055a 0x1bc03a80390002 0x9bc22c401f802a))))))))) (q (q (q (q (q (q (q (q (w 0x1bc450885d0f36 0xdc001801f002a 0xae2f9855b0be6 0x5403782cb0765) (w 0x1ba01cc0370006 0xdc3e3801500fe 0x1d62b0819e809f 0xc00a804f06ee)) (q (w 0xae015804b006e 0xd444981df134d 0x149434386ad0a5a 0x26040d4857b0426) (w 0x10ec5c288eb183a 0x1a8c36086cb12aa 0x1c4436c86d70daa 0x91411986050eca))) (q (q (w 0x9c4168845d0216 0xe7a01ac01500de 0x1b643b68c6b0552 0x22841db858b174e) (w 0x21742f987c31126 0x1174138810b006a 0x7c16888710fa2 0x1b6a01ac01500de)) (q (w 0xb2c03bc76502b6 0x22cc438806f10ba 0x189400a80cb0036 0xd4034801f0056) (w 0x2cc4449407f8b96 0x22cc450807f0be6 0x54065801b003e 0x172c01a80690c4a)))) (q (q (q (w 0xb2c6cc407f8056 0x2dd442e80dd0eea 0x32c00d807f0f86 0x21c401a80690c4a) (w 0x7c00a806f0b96 0x154c470401f8056 0x106c00f4035980e 0x105425a87f080ff)) (q (w 0x156c5da80410103 0x21e00f84230002 0x10425a8a6b0119 0x108c00080870c4a) (w 0x156c03f801500de 0xd2049c01f0056 0xb4425a861115e2 0x5403786250082))) (q (q (w 0x20201ac07d0002 0x20600f855b0c0a 0x29642d86d11121 0x1bc1178b3110c5) (w 0x2a603e8001002a 0x2164436800f1885 0xb2415380a50152 0x1a42cb80790f8e)) (q (w 0x1f400080350102 0xac2e5855b0126 0xe22007c07f003e 0x25bc5fa810f05f6) (w 0xd625a84810d86 0xd444883b710dd 0x2c6460384230002 0x1ea43d68b2b0d9e))))) (q (q (q (q (w 0x189402088eb0f56 0x1fc0078ad10be6 0x7c015801500de 0x28a43848390801f) (w 0x5403786090f5e 0x81a01ac001096a 0x14941b084230516 0x2ffc00a8a390f12)) (q (w 0x153a03cc57b0036 0x2cc1ca825906ca 0x2cac367843308fa 0x1fc404687390e6e) (w 0x108c0008041096a 0x2ffc20d80870bb6 0x3c03c857b0036 0x106c0438625003e))) (q (q (w 0xac00f800f0036 0xd94522828c80f3 0x1bc124807f83a6 0x30c1624081802a) (w 0x1b2c0408b65010f 0x425a89d90f52 0x189421184bd0082 0x6c03c828315a2)) (q (w 0xac00f800f0af6 0x2bac452400f802a 0xe5403f854c803f 0x1b3c04388ed08fa) (w 0x12d44ec87a90d96 0x27c12480ef0002 0x3c5688627097a 0x5403780410506)))) (q (q (q (w 0x5c423780fe8057 0x13a46d080cd0166 0x2d7c55d83ed0866 0x1b0451486c3003e) (w 0x1ebc0008b551656 0x27c6cf80ef0f56 0xac03780410506 0x7e00a84bd001e)) (q (w 0x7c01b805b13bd 0xac00a806f0082 0xa442f285f0803f 0x16bc05d87ab1306) (w 0x402084b5002a 0x1e60bd840e8057 0x1fe4528b5d0b29 0x189401b800300e9))) (q (q (w 0x7c00780151a1a 0x9645d1844280eb 0xddc00a838518b6 0x31c236828306ea) (w 0x2f7c312804b0103 0xa0c00f807506ee 0x12e4c6809a803f 0x12a03acab90135)) (q (w 0x10400a84bd0f8e 0x1e94071404b80b6 0x1bc360898307d2 0x2c00089c7002a) (w 0x367a025c0370096 0x189402084bd00ea 0x106c0078015004e 0x106c025801f0f8e)))))) (q (q (q (q (q (w 0x2852025c00f003e 0xe601b80390006 0x218202dc01f0f8d 0xf4075830b022a) (w 0x10ec5c28113026e 0x28a4219896f0862 0x1eac3d78b2b0d82 0x12d4361824f0c1a)) (q (w 0x9243128041097a 0xe9203ac01500de 0x12f425a860d071a 0x1bc12480010082) (w 0x6dc2234087802a 0x199461589150656 0x4dc1dd810d09e2 0x1ce423e848109ce))) (q (q (w 0x1bc1248bfd0e56 0x60454e408d802a 0x23443a88610596 0xd9a046c01500de) (w 0x2a0c05c80b50aca 0x2cac58c84330862 0x1d940c186d90db6 0x1f641028861084e)) (q (w 0x2eac227409390ea 0x5f43e082ff1d66 0x25b442a409b845a 0x2ff436c876d0136) (w 0x2cfc53b82c90126 0x23425784b3096e 0x540378249010e 0x3bc01c800100ea)))) (q (q (q (w 0x12c02d801f0a6a 0x36ac7294039801e 0x229442d82cb10de 0x7c025805b0072) (w 0x7e007801500de 0xe62fd801b1579 0x2b22025c00f0349 0x16ec284833f08c6)) (q (w 0x39a442580e30aa6 0x1db400d80490072 0x24544b087430cd2 0x1b1c34686b50cca) (w 0x5403782490b92 0x400f800f0bf6 0x6c03b40398096 0x21841658875118a))) (q (q (w 0x3c00a806f0072 0xd40204039803e 0x7c03e80390036 0x2154117886c806b) (w 0x400a806f10de 0x32ac44c404b80fa 0x6cc0f887550ed2 0x92400d82cb0096)) (q (w 0x17c00c801500de 0x1f1c01a803b088a 0x13c01c801f001e 0x2e00580008033) (w 0x14c201ac37b0031 0x18940154039801e 0x279c03f8003006e 0x3bc00c803913ba))))) (q (q (q (q (w 0x1bda015c00f006a 0x21bc3128041096a 0x5403781f31666 0x64686801f0036) (w 0x6e00780ef0002 0x189402084b50d85 0x400d8003006e 0x17ec00a806f01de)) (q (w 0x640078d0d003e 0xc1ea80808007 0xe00c800f0056 0x314a007c4f7023d) (w 0xc00840158492 0x43c08480308023 0xc3f0888b119a 0x6e27684e88033))) (q (q (w 0x17200fc0030299 0xc315402b836e 0x8940ef8c588063 0x13dc07c40358d56) (w 0x186459a403789ea 0xc07940398392 0x1061d084828077 0x12d4025c4230001)) (q (w 0x16e001852e809f 0x231a02ec0030a65 0xc432405f8006 0x1d600188a880df) (w 0x226a03bc0031169 0xc469407d8006 0x20600188cc80ff 0x1f82043c0030c51)))) (q (q (q (w 0xc43c408d8006 0x26e00182848127 0x1eea04fc00315b1 0xc47a40a58006) (w 0x2ae0018da48153 0x37da057c00311b9 0xc2ba40b58006 0x2ee0018d448173)) (q (w 0x2f02060c0030d01 0xc01240c38006 0x23e001808e804b 0xfc2062c00308ed) (w 0x9d404040038006 0x34e1c783a8819b 0xca206bc02306cd 0xc1c0dc40dd8046))) (q (q (w 0x3966c1807e81c7 0x15a073c2e10215 0x9c41cf405380a6 0xde2e3803680af) (w 0x2075c4a90001 0x127c00040ef893a 0x3ce23c83b48003 0x2f52009c4790025)) (q (w 0x1f1c52f40f580ca 0x3e086800e81f3 0x24a029c05500a5 0x13ba02ac27504e2) (w 0x302400e40fb80f2 0x80c5ca837306da 0x167c589401d8826 0x2902036c42700da))))))) (q (q (q (q (q (q (w 0x16cc27340fd8712 0xe8c37380bd07e6 0x3f609680fc817b 0x84c23e86e10239) (w 0x3fe1df817709ca 0x3ee20980fb1891 0x5ec1a881cf0205 0x2922080c5590aae)) (q (w 0x104c70184390b02 0x42e3e5885c8207 0x202089cadd1541 0xcac48241158aa6) (w 0x434109411d8696 0x47e14682930482 0x72a097c2bd1461 0xac2098c17b02ee))) (q (q (w 0x33fc3044135811e 0x38846f9413d896a 0xc60b41479d42 0x920a4c07f00fa) (w 0x9ca0a6c0db01b2 0x2d84538415b8b1a 0x284c03f415f80ea 0x4d609a808a82c3)) (q (w 0x23429e804d0a7d 0x84a026c535022a 0x21c3004163896e 0x59e19b840682cb) (w 0x24a0b4ccb310d1 0x5ae04082d71606 0x2cc0b6c09b04ad 0x1a0c0458deb057a)))) (q (q (q (w 0xc6508725155e 0x2c037841b00ee 0x69a0b7c16b00d2 0x3d4582805d09c6) (w 0x5c620d80c7025e 0x5c0c9805d0dd5 0x5ce20d83a91462 0xd241a08a970b89)) (q (w 0x27408681090426 0x23c04583b90596 0x5cc15382bd000e 0x17c22a85830b02) (w 0x23403e84130832 0x2c20d80770006 0x59c07a8066813b 0x2540b780c7013a))) (q (q (w 0x30c08a808100aa 0x25622b816b00d2 0x3b42b7809b019d 0x31418c8ce2813b) (w 0x1dc0018aae818b 0x274045841b00de 0x27604a80d3012a 0x17c04984f10921)) (q (w 0x1f420d807702e2 0x1b0401680b8819f 0x1745828a090eda 0x154420d8a310126) (w 0x1f420980cf0116 0x45c030841b0006 0x102c1b840618c06 0x282454181af0366))))) (q (q (q (q (w 0x191c3b58c6f144e 0x143c3a689910d52 0x24c0cd8321048a 0x1842358a310886) (w 0x181429a86030aa2 0x166c28f4061818e 0x1745b7805f0242 0x17dc04581670126)) (q (w 0x18415382bd000e 0x34c06380270836 0x9c02a8087013a 0x21c0134061812a) (w 0x2760638166812b 0x2e627185fb14e1 0x33e3ed8cc11b79 0x33c4598d2d1105))) (q (q (w 0x29c40cd809e819f 0xa54258897509e6 0x2c2eb878f1452 0x5c46a940d38aa2) (w 0x18402a80d3025e 0x34e0b286030aa2 0x1fdc65c84b112e9 0x1e3c51487871322)) (q (w 0x10e407141218bae 0x117c6ee8bf50a22 0xa5408c84b1197a 0x31405980f90242) (w 0xdbc3678989085e 0x1e3c514898f0f0a 0x175c3c3899119ee 0x66c05c40c58aa2)))) (q (q (q (w 0x3414518805d160a 0x15406280c70752 0x180c2a8800b00c2 0x2e620d80d302ca) (w 0x35a444b40c5812a 0xb42588e3d0e66 0x5140c9819b00ba 0x1e141b783a9052a)) (q (w 0x18402a8ddb0bae 0x2e43018551004e 0x22e2013c0c50016 0x12f44b581691942) (w 0x12c425a88b8805b 0x9e22b80268173 0x1f3a05cc0b909cd 0x4442bb833f07a6))) (q (q (w 0x15404f8217087a 0x180c0248061004e 0x15da024c16d08ae 0x31c04e860301ea) (w 0x126013804908ae 0x12408b80c902d9 0x1ac3b186708093 0x215c6508882813f)) (q (w 0x12622b8048818b 0x110c2a88321052d 0x11ac03080550c06 0x124063825b0336) (w 0x4a2013c457004e 0x1e144aa836f005a 0x9c15e841b0ba2 0x312016c05500c2)))))) (q (q (q (q (q (w 0x62c01a40498596 0x12e41318cb6806b 0x5ec42e810b006e 0xbfc121817d02ee) (w 0x263c32380f105fa 0x1e3c3c888f306de 0x122062c5d50f0a 0x3142ea878506de)) (q (w 0x154016800b0836 0xee415e82a700c2 0x42016c027000e 0x2544aa841b019e) (w 0x18402a85d10f0a 0x1260948027057a 0x40a01bc1f9006d 0x222443f80ad0202))) (q (q (w 0xa3204ac1770f8a 0x251c1248cb7006e 0x23cc3c386cb0772 0x2542eb878506de) (w 0x12c43e5817b02ee 0x2c644c4800b0772 0x28a43c2836f0f1a 0x191c17f82fd0f1e)) (q (w 0xde04e85d70f22 0x1f4445980ad00f1 0xee417e82ff006e 0x376c2eb87910c8e) (w 0x337c13087ca806f 0x2c01b83eb052a 0xde2eb878506de 0x2c258899b10fd)))) (q (q (q (w 0x3646df81e080f3 0x4944a383d716a6 0x12c43c8864711e6 0x175c3c2836f0f96) (w 0x1e46b3823f0016 0xbfc17e82bd02ee 0x1242eb87910c8e 0x1c250802d013a)) (q (w 0x15401382a700c2 0x54c0878034812b 0x2cdc121828f051a 0x220c22e817b16a6) (w 0xbfc04a87d11126 0x264400583b905fa 0x1e1447987870d96 0x376c2eb87910c8e))) (q (q (w 0x12404e80370a6a 0xaf400384a1005a 0x1540308027054e 0xde1658078806b) (w 0xd401b82cb1105 0x2740248ddb057a 0x9c00384a1005a 0x26d2013c06100aa)) (q (w 0x5dc4e9402d82f6 0x1e1c4c880bd02ae 0x1e44323878f1452 0x1e141b784490696) (w 0x104409840358ba2 0xde27484e7026e 0x1260db89170121 0x2c2030c13109dd))))) (q (q (q (q (w 0xf140e740799492 0x9dc2c0821301ba 0x20400c81d9009a 0x4343ae808d022a) (w 0x660458109021e 0x311a026c2cd1851 0x37f2048ce211d42 0x4ac4b3409591e2)) (q (w 0x2d8c120834105fe 0x1e44323878712b2 0x7bc358409d8b9e 0x2c60708427042a) (w 0x2f61a483890b79 0x2c421381ef09b9 0x13d40a640b1857a 0x23c3348a5509ee))) (q (q (w 0xd6c29540c58d82 0x13241f3847c818f 0xc9c1d884808193 0x2282067c32b044e) (w 0x4401388a712ae 0x37615e816481a7 0x336412d8aa9027d 0xf640698067042e)) (q (w 0x17fa033c0dd05da 0x21c03380d3857a 0x3741ec8ad280cf 0x34c033802705da) (w 0x38bc04a4067810e 0x29464b814a812b 0x15fc53e88eb096a 0x35043eb82130dc2)))) (q (q (q (w 0x36f404e8888814b 0x1f5c10980a50fba 0x1e1c3ae8c8b1a82 0x29413e871a814b) (w 0x19c00880950b9a 0x2c0a033c8f1004e 0x440408093016a 0x2fec0a9406780ce)) (q (w 0x326407540959762 0x1b3c44082bd0d7a 0x173425d87870fe6 0x6f463e40a59142) (w 0x1c4348869d0086 0x2904260824302b6 0x16342c584131ad2 0x2c4440404384ea))) (q (q (w 0x44013835b1056 0x4ec021407180ce 0x130410780fd0b6a 0x191c03888911bd2) (w 0x264458c88f31452 0x1e343c2878f0f22 0xb5c13a85d50f0e 0x16342c587cd0a22)) (q (w 0x9c0088067014a 0x37f40588e3e8087 0x19c00880270086 0x3bc0038ba88087) (w 0x212000ca930002 0x12d45098481014e 0x1b3c0008d4114ce 0x162c003c5cd0f0e)))))))) (q (q (q (q (q (w 0x10c03380870022 0x4456780008087 0x23c40218067010e 0x28a44cc80068087) (w 0x17343c2878f12aa 0x1c5f18ace800f 0x21c00880270002 0x2003c04300ce)) (q (w 0x15406240439a76 0x6d41c180c700ee 0x23b42b7814106ca 0x1f41ca85470a9e) (w 0x2cac3678a8908fa 0x12d402187ab0f52 0x1d40438a930002 0x16342c5857b004e))) (q (q (w 0x1c008858500be 0x2c4045404380ce 0x12d4670860f00ee 0x4404380670002) (w 0xb640c74071800e 0xc4407f86ef0cd2 0x10c409b8bd70692 0x53c05c8b3b09d2)) (q (w 0x23403b811b16c6 0x1ebc51489830f5a 0x12043d58b2b1512 0x12d43d486cf08fa) (w 0x154073408580ea 0x23c09a8565001e 0x2c404580930dee 0x1b3c240847d010a)))) (q (q (q (w 0x425a80710f52 0x19c29a80870022 0x10c0038027011a 0x12d4000400f8a22) (w 0x1c603380870022 0x603380870001 0x324093830d0fd9 0x11f45d58053031a)) (q (w 0x2c644d689b3086e 0x2cac55a86950d9e 0x1eb409e80a31646 0x18244a087ab0f52) (w 0x14d400880710002 0x9c03a808d00ce 0x1c007805f0086 0x157c0d0850a8003))) (q (q (w 0x24ec017400789e6 0x5ec15582fe801f 0xa3c087836a8023 0x10e124804d18d6) (w 0x37a407186f50715 0x35a445284090822 0xbbc07b85ab1412 0x2c176809110de)) (q (w 0x9c59988a70002 0xaf412a87e30642 0xcfc37a805a809b 0xbbc07b838b0726) (w 0xf4407d8891028e 0x50c25380650772 0x1f8c12a804d01da 0x1f34000800b057a))))) (q (w 0xc8401382751666 0x1345068880809b 0x34a451b80ad0336 0x1e1c4c888a709e6) (w 0xdbc3c689151632 0x17343c78a290f0a 0x4d804e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2081021),(1,14362280031),(2,1842008533760098308),(3,195720250761257),(4,49183991702506676426975589881530843166),(5,2089050),(6,13825851550),(7,1788115974747480068),(8,1441185969578901533),(9,734173611150237787),(10,53880029642774),(12,69290755824685960370711738016933888027),(13,1585405617501077598),(14,13578389085646353932358),(15,1148556459217051838),(16,2804202359321729925138),(18,36270652577777240387076114),(19,2072789),(20,202317388144687),(21,108202919603124119625940996),(22,193520154107933),(23,218257487716356),(24,2105596),(25,4686035996358801530884),(26,299615040999008997868720160824),(27,12986931216287363596292),(28,77682892808186038754705595),(29,15436562552),(30,1396149973103583251),(32,856754247476720971215677177882),(33,3568546643367255210314260353412046411268374532),(34,145140366901257),(35,145140367032329),(36,56628607336495),(37,1761370),(38,139103925379156),(39,14429446239),(40,11806461199358034903085),(42,57),(43,911220585857580376627039510532),(44,1148549312391405783),(45,1908966),(46,1908936),(47,15436021862),(48,106388423956461716366524420),(52,17046683768),(53,9408979017502830321823),(54,9408902456310976970939),(55,10201530392),(57,170428262187030),(58,14228062292),(59,14362280022),(60,275403362832062677448781272187123800815353581868957700),(61,581901641863243737380015243314),(62,13422755912),(63,16912449656),(64,15704457322),(65,1270046982769172501),(68,12987949040799339446304),(69,12483231802),(70,983045),(71,12483231795),(73,983080),(74,1747590175774834692),(75,495452590436851753),(77,1515672),(78,7971286581417165176779780244357124),(79,9408979017502830321837),(84,138553901662332),(85,139654890045560),(86,8121049167),(87,15705210948),(93,140204645793982),(94,960752695719494657976284971012),(95,106663500783765),(96,1135011568024412263),(97,15704457315),(99,1071983719337238694),(101,1153061708111863994),(102,15704342585),(103,3858152796584435672251392558029353611125997572),(104,1540281106178498585),(106,14094370935337068257374),(107,3136257265096450080786),(113,30830707804499984368853061),(114,138554169589796),(116,441404446367694870),(121,927853687049044059),(127,856686547077375193773863452705),(130,8389451812),(137,1589801457539137544),(138,15704457325),(142,463922444504834115),(143,52174044726973498320237012163330654212),(145,255039224581425708654999519236),(146,27716444195),(148,1744986),(150,1441185969377509405),(155,23623065679),(156,15238798580670030716932),(157,13135477955743474712611),(164,1135024767264292972),(166,36270984673224758609068055),(167,23623065631),(169,1747438439814627332),(172,103366643720346),(174,103065021790280490601226244),(175,1035944469776203812),(176,138546787295252),(177,1765463286839099438),(186,12987768866575594233864),(188,492746814049868006792061154962635462164484),(191,1139513521069072539),(194,195720317820963),(209,1315075283132653602),(211,11544076450),(216,56630956449865),(218,1400999),(219,24025817135),(224,11678310562),(225,15436603559),(228,140202699579566),(253,196819493969958),(254,224855362748446),(256,50033618231369),(261,1914088669464338473),(262,954866487646421144),(263,213860246470686),(264,217708537167902),(265,215509513912350),(271,233653469503535),(274,1751936541212688388),(275,1787965338231652356),(282,1148544912935313583),(284,1058472920455176358),(285,1769950939722170372),(288,1769956439092584452),(297,1463706165060976644),(306,1823994135250616324),(315,2988579729715075710980),(331,544994933103591460),(332,216060678782980),(338,255041944849009797557095907332),(347,37479504587904174327562244),(353,32705069070835729072779648942522450199650622390276),(366,562984042308763689),(367,8376907545761727842981900785770500),(369,255045270243748628157595795460),(377,1459212463790161989),(378,14094897809208229158973),(381,213861655527428),(393,61150978444593087590208488353030283268),(407,180325074935878),(430,9408897950511454011578),(439,3383639),(440,38085258972482823352860702),(444,13893099706),(452,213312570884100),(459,119998653225587795881779204),(470,264946674236686412472698241028),(472,1783477685348655150),(496,1657521482702315599),(501,128655343566911),(503,117661972586587),(505,195720318345284),(506,11678310565),(511,128651384258671),(513,127558852665510),(531,1761442),(573,888872081515137855987971899433),(607,56826565858343750326584993234978750468),(617,7181344845),(620,1153061708313059515),(630,138548666662945),(646,11438116335068922708006),(649,13171227496598783426568),(654,139654889177151),(660,12988048108997702787093),(672,58827831894057),(674,563009333358190666),(693,1058449279075770522),(712,60480388128809),(719,140201558532283),(726,1153061707843297467),(795,188022595969055),(803,3547457),(818,28454961202),(820,28253634610),(822,1144052859253260399),(838,28723396658),(843,202317522362413),(849,3449129),(850,3481897),(856,1071985918360535210),(859,3514715),(861,3383643),(869,3416379),(871,3416411),(894,3481929),(907,199018987479114),(908,1135035764393869423),(931,53880029642790),(942,3416427),(943,187473913880649),(944,3481963),(945,140203773485214),(946,175926021529625),(955,27985199154),(957,1603340847884378153),(969,270248416456818729),(986,27985240114),(987,196819762864175),(997,188022595969046),(1007,69827377741884),(1009,139100771614868),(1013,544982287914344473),(1017,210015244501051),(1019,195720318378052),(1035,1071983719337214127),(1049,70125667485961969869537416),(1057,1153061708111732943),(1135,66527030607922),(1142,139104127639708),(1145,3383607),(1149,196819762864166),(1153,59380540809289),(1162,3481959),(1173,199018987479082),(1176,1342104578082299938),(1178,195720318345252),(1182,1540287703517159503),(1194,3383679),(1196,3416405),(1199,68726725296178),(1200,27716763698),(1202,22951944223),(1207,22817710085),(1217,3449175),(1223,3514649),(1224,3416421),(1239,196819494158374),(1246,1144052858179518559),(1250,3113085),(1255,190221619224602),(1258,170432422961190),(1260,25636626526),(1261,25636626519),(1270,8120868932),(1272,1042417452687376410152660303922),(1284,202317387923497),(1289,8120868884),(1291,25502392427),(1299,175925618933791),(1300,3514721),(1301,11806344093673095364656),(1304,117110606168217),(1307,23891632196),(1326,25233924121),(1332,195720318378020),(1338,28254052437),(1346,193520154107984),(1348,22817710153),(1359,6308945945),(1368,196819964190755),(1370,3449191),(1373,23623090249),(1374,1612349146651181097),(1377,68726859202608),(1403,8389599288),(1405,27985420396),(1409,69826169520169),(1414,1024121),(1415,1148539963388158127),(1419,1148547113099706558),(1420,3481969),(1425,3449189),(1429,3449173),(1438,1396176911138701359),(1441,16913375389),(1457,22817710157),(1458,1139541563380416668),(1496,23623090205),(1498,1153061708111864023),(1503,10920972421984172711972),(1516,15384863813639971684378),(1518,195721459228708),(1552,195720251088969),(1557,53881774571570),(1589,175925887459369),(1590,1148547113099509926),(1591,1333096278779019300),(1597,229255489953842),(1604,13578199813512101249071),(1616,188022595969049),(1627,8120975410),(1629,1333096279047479334),(1630,188022595969094),(1647,8121049138),(1654,23690125332),(1678,8389410884),(1684,8121049124),(1689,1148549312122437783),(1693,25636626523),(1714,12819161250),(1715,1441218405373280297),(1724,138554169589859),(1725,16913350765),(1734,1603420021513486404),(1735,1657463209659842668),(1772,1657393389731930160),(1775,138550948364351),(1779,13355938164705535516714),(1800,207264854679577),(1817,1058448727910678691),(1839,66527366152242),(1868,202317522362409),(1884,68726053888050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475947 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14e014814f0421 0x154c51b80ad0272 0x2c644c887851a52 0x25bc3c78a290f1a) (w 0x17343c38959009a 0x3222032c0010016 0x1c1c0fe800f18f6 0x41c24183a10e16)) (q (w 0x4dc3f1832b02b2 0x53c15e80b313da 0x19406688891426 0x23cc3c68b190d9e) (w 0x2d8c3c78a290f0a 0x1e1c4ac804d12de 0x196000800b0b9a 0x337c128822700a5))) (q (q (w 0x27b419581370aa6 0x19e644821280a7 0x53c124809d18f6 0x4dc02980cd07d6) (w 0x25bc0328287024a 0x2c643c38959009a 0x28a43c288f30f1a 0x400585cd0f1e)) (q (w 0x14e1f781a6809b 0x109c0c9817f0ad5 0x702032c2bd0472 0x2c11a8c6d07de) (w 0x229401a802a80e3 0x1f2c19f80d900e2 0x12c44b28abb197a 0x9d43e6800b1142)))) (q (q (q (w 0x1e141b7878d122a 0xae2e6878f1452 0x3403288ed00d9 0x1d8c26c8039161e) (w 0x68a01ac2bd00d6 0x4b2032c15f0276 0x158c1c480610b72 0x12dc107868f00ca)) (q (w 0x6dc028803700ae 0x188c1648035114a 0x1ac3b184d90072 0x264413a87cd057a) (w 0x1e3448a8b190f0e 0x1e44323878511e6 0x1e3c514800b026e 0x9c000804d0b9a))) (q (q (w 0x402680270056 0x9c04f80528057 0x14615e80010016 0x256421980b30fc6) (w 0xac02685cd0f0e 0x171c14c806680a7 0x154403640618a16 0x9bc01e83dd00c2)) (q (w 0x66c0a780b304ae 0x28a421980b30fc6 0x26444ac8b1911e6 0x1e343c2878f0046) (w 0xb242e689ed0f0e 0xe45878623001a 0x1ac3b1805309b2 0x4026800b057a))))) (q (q (q (q (w 0x2cf408f40238056 0x22440e9801d065e 0x228403d80c70d62 0x6a4636833f197a) (w 0x22944ea81370b36 0x1bf4479836f1452 0x1e3c72f86cb1632 0x9243c3878d0f0a)) (q (w 0x22042e682750596 0x84200ec00b0f9a 0x20c020402b8272 0x92400786890e0e) (w 0x25bc5b186cf0eee 0x2564218832b0866 0xdc405b80bc801f 0x14146448061041e))) (q (q (w 0x4dc00785c70a06 0x264429a86050a22 0x10cc218896f16c6 0x4005814f12b2) (w 0xaa406b403d84ea 0x4409280430132 0x221c4ea80730596 0x10613a832b11e6)) (q (w 0x4dc02084f1001d 0x2c643658535007a 0x191c3c288f30f1a 0x53c219896f0f22) (w 0x2564218878f1452 0x400585cd0f0e 0x40268027003a 0x80403b400f8046)))) (q (q (q (w 0x4005802700ea 0x144c285401d801e 0x2540598cec8047 0x8c0cd81a10fc6) (w 0x8ec112864d008a 0xf6122824d0496 0xa400383ad08f9 0x1d0c35b80db1762)) (q (w 0x1a3407487370ed6 0xcac01e877712c2 0xc54f808d015e 0x1dc00e802700ea) (w 0x30c08a809300aa 0x4005800f0102 0x82c19980ce800f 0x6ac0d780d90d6e))) (q (q (w 0x5434686651856 0x1c045808f0e8e 0x1dc04680810186 0x4005802700ea) (w 0x1e007809300aa 0x1f8c0388355017d 0x2a7c037805107de 0x2c01380770006)) (q (w 0x4007801d00fa 0x6bc17d8746802b 0x9dc08783bb02a6 0x273c23e8a850552) (w 0x1ce46358011144e 0xb2c4f886d90e56 0x166c00a808b011e 0x2c03b8003011a)))))) (q (q (q (q (q (w 0x4003824500aa 0x44a003c00f0126 0x15943258095008a 0x934125803d044a) (w 0xccc5d882c28023 0xb54350874301b2 0x25840748c2b0e72 0x23433482e30eee)) (q (w 0x1dc02f811d09e2 0x9142c8858708f6 0x5602f804900ee 0x1a8c218850718dd) (w 0x159401b87391656 0x6cc0468049002a 0x44047401580be 0x13c40d9811d002a))) (q (q (w 0x154049800700be 0xc54f808d003a 0x4005802700ea 0x2a22003c00f00ee) (w 0x26c10640118ebe 0x1f8c0998012802b 0x14ac0da83f50546 0x109c22d80df1a66)) (q (w 0xaf41ad800b161e 0x169c40b401d88ca 0xaf400a801d0392 0x561ad8001004e) (w 0x76c0eb801917b1 0x20463587930dae 0x66122808b0596 0x15a00ec4b302c5)))) (q (q (q (w 0x2c6416f86470b02 0xdc39d87350e82 0x641548241003a 0xb2c049854109a6) (w 0x1f400a808b011e 0x1d4003808d0022 0x454000800b004e 0x4600780c30102)) (q (w 0x14941b081b50d61 0x5c07940158a46 0xc4a00bc3791aca 0x1a8c58c86471976) (w 0x86c395872d0e62 0x2c5c25781c908fa 0x15240318551002e 0x6a40da839516ca))) (q (q (w 0x1741ad80c706ba 0x1540498245002a 0xd42cd808b0596 0x2c003808d0022) (w 0x24a008c00f0002 0x56040857d0b22 0x3c008805f022a 0x240c0ae8096802f)) (q (w 0x1b6200cc4f11512 0x26c3b2825714ea 0x8a00ec09300de 0x38cc01f819b0aa2) (w 0x1194213883300da 0x1f42128357003a 0x16c0e182450032 0x3416480550126))))) (q (q (q (q (w 0x136401c8b0f0c46 0x23415e806b0ec6 0x13c40138075000e 0x400b800f00be) (w 0x3c008803b0022 0x1fc00187de8003 0x2232003c00100d2 0x443d400d8002)) (q (w 0x4600088b6801f 0x232200bc00111ad 0x445540198002 0x8e0008866803b) (w 0x1fa013c0010061 0x446740318002 0xde00087e4806b 0x2a201cc0010a19))) (q (q (w 0x46bd403d8002 0x1060008d8c807f 0x26f2022c0010155 0x46c740498002) (w 0x14600080e4809b 0x35e2029c0010175 0x428e40578002 0x18600084ec80b7)) (q (w 0x1c62031c0010181 0x433640658002 0x1ae0008b4280cf 0x7a00dc0010035) (w 0x46ef401f8002 0x1be000816080db 0x14a000c0010291 0x210c26c859f00b2)))) (q (q (q (w 0x1660aa847c80a7 0x772029c02700a5 0x15546f387b71562 0x2bdc01e40718afa) (w 0xa9409181fa807b 0x9c5da407b8696 0x1fcc027804880ff 0x173c3c28955002e)) (q (w 0xd2027caf7001a 0x13c124807f19be 0x1fe57b800d007a 0xe2464483b10891) (w 0xaac17d8227067e 0x6a402180d918da 0x13d401c806d00e6 0x4446f812500ae))) (q (q (w 0x23cc1b7864700fe 0x1e143c886cb1632 0x9242e787870f1a 0x3401b803d0a22) (w 0x36027800b15ee 0x34586827d001d 0xe669d8016801b 0xaa01ec0270b59)) (q (w 0xd402880410052 0x4b415b402b806e 0xdc00682871ace 0x2af2021cb0d048a) (w 0x7c00c84f100c6 0x159402182c900b6 0x1e3448a803f0ac6 0x9d42e787910c8e))))))) (q (q (q (q (q (q (w 0x2762027cb0d001e 0x2c00b805b1456 0xfcc1df804280af 0x9c26c40638ef6) (w 0x9d400680570072 0x5a01ccb0d048a 0x93403d405793b6 0x1ed44d7819d05aa)) (q (w 0xdc0d9893500c6 0xf9401c8011122a 0x2c64504804d0af6 0x191c007804f0f1a) (w 0x26443c289550f22 0x2c3413a85cf0f0e 0x13cc1cb896080c7 0x188c1b88211095e))) (q (q (w 0x15ec16482d305aa 0x3fa036c00b0c0a 0x66c14b8a69177e 0xa9c18086a51462) (w 0x2c031806d1ace 0x15ec01c801100ae 0xf944aa82451322 0x2c64027804d1412)) (q (w 0x1e143c386cf0f1a 0x173c3c88647006e 0x1ce586800f04ea 0x10c29a81a10011) (w 0x745b186370056 0x2c031806d00e6 0xe400880570c0a 0x134504857b07ca)))) (q (q (q (w 0xdbc323800f009e 0x1b3c58c86a512aa 0x1e143c8899112b2 0xdc2e787870f1a) (w 0x6a004cb0d04ea 0x173c3c78a29096a 0x2c34004802304fe 0x6e5868129002e)) (q (w 0x19c304841b0091 0x173c3c28955002e 0xae004802304fe 0x23ec014818500f1) (w 0xfc03280410d2e 0x26442178037006a 0x2c643c3875d0d9e 0x9fc2e7878d122a))) (q (q (w 0x2c00c80090046 0xb0a014cb0d0056 0x24f41a58cb70142 0x32f401687cb01a2) (w 0xa40298011001e 0x264401b800d1c22 0x1e3448a86a50f0e 0x1e3c514878506de)) (q (w 0x24011827f0b9e 0xac005801909e2 0x16b4008400f961a 0x6c00580271942) (w 0x173c3c2836f001e 0x24011800d04fe 0x224305400f961a 0x28a413f806100b6))))) (q (q (q (q (w 0x25543c886470f1e 0x240118a5d0f0a 0x4200bcb0d002e 0x34029806f0a52) (w 0x1e141b780170016 0x742e6878f1452 0x245868023001e 0x160c0ba82108023)) (q (w 0x192c02385bd0b02 0x5e4112802103fe 0x6241958139049a 0x1440208c2119be) (w 0x1fac0088035007e 0x1e1401b800d050e 0x1e3458c875d1322 0x2d8c3c78a29131e))) (q (q (w 0x8c2e6878712b2 0x2c34007801d0012 0x24586802304fe 0x232006c0310013) (w 0xbd4003400f8012 0x2403480770006 0x22c0478eb8800f 0x46004800d0186)) (q (w 0x14c00bc0090075 0x94a00cc009008a 0xbcc184801b849a 0x15140ce895f1a3a) (w 0x15840d88003020a 0x2c03b805f09e2 0x24006800f008a 0x2421780190126)))) (q (q (q (w 0x342b0805f002a 0x16424140158012 0x15f434b80708033 0xf8401280190742) (w 0x87c35d86b30e16 0x1455a8b190ec2 0x1e743cf879704ca 0x934125832b0666)) (q (w 0x1d44af8d1d0bd6 0x2c00b8287002a 0x17c022856109e2 0x160078009001a) (w 0x158400640158a22 0x764e2800c802f 0x1e844aa8a29000d 0x1e025801d0f2e))) (q (q (w 0xb44156805505b9 0x3404580690126 0x12d406a40218012 0x1d2011c00900d2) (w 0x2bec3d480230066 0x840348561096a 0x1c004800d001e 0x1401380ca8043)) (q (w 0x7c01040238042 0x1ac009401f800a 0x6d40e085490546 0xb9c172859b0016) (w 0x8c02a82dd054e 0x84049801f0592 0x4e00680050012 0x31b4201835900b9)))))) (q (q (q (q (w 0x8c00f859f0026 0x202009c0050042 0x1c5a00fc0130012 0xacc15a875d075a) (w 0x2b0c3b582d905b6 0x24c1228e991606 0x3c00f806907fe 0x1c0098009001a)) (q (w 0x83a005c00b000f 0x1b944e7845102a2 0xe6417986bb01c6 0x15143cb8d1d0e3a) (w 0x30c0018a1715f6 0x2c03b85830b02 0x5c006801f002a 0xda420d80130012))) (q (q (w 0x4c0084021885e 0x5341d8844a8023 0x1fdc0c48325005e 0x2c8c4c1866917ba) (w 0x106c03b801d0f3a 0x1604061802100fa 0x3c004800b0b06 0x3400b801f0026)) (q (w 0xf4004808e803b 0x2400b80c312be 0x340098007000a 0xec425f8018800b) (w 0x4e4126814d0422 0x257c0c4800500ee 0x1aec4c185830b02 0x2c8c5ee8c210f2e)))) (q (q (q (w 0x347419589c50f3a 0x5400e80750186 0x4c004800b001e 0x1e00f8017001a) (w 0xe74179824b0035 0xc2a28d1d12be 0x7c00780050186 0x2400b800d0016)) (q (w 0xe1b4842f0026 0xa1c49881390d5d 0x376449581870022 0x2c8c58c876117ba) (w 0x34743ce879f0f2e 0x30c0018075138a 0x4c004800f000e 0x2001c00d003e))) (w 0x5c0048003000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1322 27)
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
  have good : Claims4 f s2475947 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),(R u71 Z2002 71),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z312 71),Z4079,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1395,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3437⟩,⟨Z577,(R (R u32 Z1612 32) u64 64),(R u57 Z2506 57),Z3660⟩,⟨(R (R Z791 u96 96) u112 112),Z1835,(R u56 Z2809 56),Z3841⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3977,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R u121 (R u105 Z2100 105) 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z382 1),Z4113,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1478 u125 125),Z2372,Z3509⟩,⟨(R Z628 u69 69),Z1693,Z2639,Z3721⟩,⟨(R u50 Z858 50),(R Z1875 u5 5),Z2846,Z3878⟩⟩,⟨⟨⟨Z161,Z4003,Z161,Z161⟩,(R u32 Z1174 32),Z2161,Z3333⟩,⟨⟨(R u90 Z457 90),Z4138,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1517,(R u48 Z2392 48),Z3575⟩,⟨(R u70 Z677 70),Z1748,(R Z2724 u61 61),Z3764⟩,⟨(R (R Z945 u84 84) u91 91),(R u6 Z1921 6),(R (R u56 Z2883 56) u64 64),(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4026,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 Z1334 27),Z2253,Z3385⟩,⟨(R Z521 u91 91),(R u27 Z1552 27),(R Z2432 u112 112),Z3620⟩,⟨(R u71 Z721 71),Z1789,(R u56 (R u50 Z2764 50) 56),Z3806⟩,⟨Z1034,(R u7 Z1965 7),(R (R Z3099 u122 122) u123 123),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),Z2011,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4085,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1431,Z2304,Z3445⟩,⟨Z590,(R u1 Z1647 1),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3666⟩,⟨(R u1 Z800 1),Z1846,(R u56 Z2813 56),Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3981 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z399 65),Z4120,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1483 32),(R Z2378 u112 112),Z3515⟩,⟨(R u6 Z641 6),(R u50 Z1699 50),(R Z2645 u123 123),Z3735⟩,⟨Z898,Z1883,(R Z2853 u120 120),Z3882⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4009,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3341⟩,⟨⟨(R u90 Z466 90),Z4156,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1534,Z2396,Z3589⟩,⟨(R u7 Z688 7),Z1757,(R (R Z2748 u113 113) u125 125),Z3780⟩,⟨Z963,(R u70 Z1938 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4031,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u27 Z1345 27) u59 59),Z2263,Z3401⟩,⟨Z527,(R (R Z1581 u91 91) u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3635⟩,⟨(R u71 Z729 71),Z1799,(R u56 Z2768 56),Z3826⟩,⟨Z1041,(R u7 Z1973 7),Z3158,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R u56 (R u48 Z2025 48) 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4102,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1453 u61 61),Z2311,Z3489⟩,⟨(R Z601 u5 5),(R u1 Z1659 1),Z2594,Z3708⟩,⟨(R u1 Z811 1),Z1850,Z2818,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3319⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4126,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1491,(R u48 Z2383 48),Z3522⟩,⟨(R Z656 u46 46),(R u50 Z1707 50),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3741⟩,⟨Z905,Z1892,(R Z2857 u120 120),Z3886⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4013,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1235 57),(R (R Z2196 u41 41) u59 59),Z3372⟩,⟨⟨Z481,Z4161,Z481,Z481⟩,(R u32 Z1538 32),Z2420,Z3602⟩,⟨(R u7 Z697 7),Z1769,Z2753,Z3786⟩,⟨(R Z977 u52 52),(R u70 Z1946 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3919⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4038 u84 84),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 (R u27 Z1380 27) 32),(R Z2270 u112 112),Z3417⟩,⟨(R Z551 u44 44),(R (R Z1585 u91 91) u96 96),(R u57 (R u50 Z2490 50) 57),Z3644⟩,⟨Z739,(R (R Z1823 u44 44) u52 52),Z2788,Z3830⟩,⟨(R Z1051 u69 69),(R u7 Z1978 7),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),(R (R Z2062 u112 112) u120 120),Z3247⟩,⟨⟨(R u1 Z370 1),Z4108,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1462,(R Z2326 u125 125),Z3500⟩,⟨Z618,(R u105 (R u65 Z1675 65) 105),(R (R Z2618 u52 52) u59 59),Z3715⟩,⟨(R (R Z840 u89 89) u113 113),Z1860,Z2832,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3995,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3325⟩,⟨⟨Z434,Z4131,Z434,Z434⟩,(R u90 Z1512 90),(R u48 Z2387 48),Z3539⟩,⟨(R u70 Z670 70),(R Z1742 u114 114),Z2712,Z3760⟩,⟨(R u27 Z913 27),Z1905,(R u56 Z2875 56),Z3901⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4020,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u105 Z2211 105),Z3378⟩,⟨(R u27 Z490 27),(R u32 Z1543 32),Z2427,Z3616⟩,⟨(R u7 Z704 7),Z1778,(R u56 Z2757 56),Z3792⟩,⟨Z1019,(R u70 Z1951 70),Z3095,Z3927⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4045 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u27 Z1384 27),Z2276,Z3432⟩,⟨Z569,(R u32 Z1599 32),(R u57 Z2499 57),Z3653⟩,⟨(R u32 Z751 32),Z1828,(R (R Z2805 u114 114) u120 120),Z3835⟩,⟨(R u6 Z1060 6),(R u71 Z1994 71),Z3200,(R Z3945 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3956,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1073 6),(R u71 Z2003 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z313 71),Z4080,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1417 90),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3439⟩,⟨Z578,(R (R u32 Z1613 32) u64 64),(R u50 Z2547 50),Z3661⟩,⟨Z792,Z1839,(R u56 Z2810 56),Z3854⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3978,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u121 (R u105 Z2102 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z385 1),Z4114,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1479 u89 89) u125 125),Z2374,Z3510⟩,⟨(R Z632 u69 69),Z1695,(R (R Z2641 u113 113) u123 123),Z3722⟩,⟨(R Z866 u26 26),(R Z1876 u5 5),Z2847,Z3879⟩⟩,⟨⟨⟨Z162,Z4004,Z162,Z162⟩,(R u56 (R u32 Z1178 32) 56),(R Z2169 u122 122),Z3335⟩,⟨⟨(R u90 Z459 90),Z4139,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u90 Z1525 90),Z2393,Z3577⟩,⟨(R u70 Z679 70),Z1749,(R Z2725 u61 61),Z3775⟩,⟨(R (R Z949 u84 84) u91 91),(R u6 Z1924 6),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4027,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 Z1336 27),Z2257,Z3386⟩,⟨Z522,(R u27 Z1553 27),(R Z2433 u112 112),Z3629⟩,⟨(R u71 Z723 71),Z1794,(R u56 (R u50 Z2765 50) 56),Z3823⟩,⟨Z1035,(R u7 Z1967 7),(R (R Z3100 u122 122) u123 123),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1079,(R u56 (R u48 Z2019 48) 56),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4087,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1449,Z2306,Z3446⟩,⟨Z593,(R u1 Z1650 1),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3670⟩,⟨(R u1 Z804 1),Z1847,(R u56 Z2814 56),Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3982 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4121,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u32 Z1484 32),(R Z2379 u112 112),Z3517⟩,⟨(R u6 Z644 6),(R u50 Z1701 50),(R (R Z2646 u113 113) u123 123),Z3737⟩,⟨(R u27 Z900 27),Z1884,(R Z2854 u120 120),Z3883⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4010,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3351⟩,⟨⟨Z469,Z4157,Z469,Z469⟩,(R u32 (R u27 Z1535 27) 32),Z2398,Z3591⟩,⟨(R u7 Z691 7),Z1760,(R Z2750 u125 125),Z3782⟩,⟨(R Z973 u52 52),(R u70 Z1940 70),Z3052,Z3916⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4034 u84 84),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R u27 Z1346 27) u59 59),Z2264,Z3412⟩,⟨Z528,(R (R Z1582 u91 91) u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3639⟩,⟨(R u71 Z730 71),Z1800,(R u50 Z2770 50),Z3827⟩,⟨Z1043,(R u7 Z1974 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u56 (R u48 Z2028 48) 56),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4103,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1454 u61 61),(R u105 Z2313 105),Z3491⟩,⟨(R Z602 u5 5),(R Z1661 u41 41),Z2613,Z3710⟩,⟨(R u65 Z821 65),Z1851,Z2819,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3320⟩,⟨⟨Z421,Z4127,Z421,Z421⟩,(R u32 Z1496 32),(R u48 Z2384 48),Z3524⟩,⟨(R u70 Z664 70),(R u50 Z1710 50),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3756⟩,⟨(R u27 Z907 27),Z1895,(R u56 Z2862 56),Z3896⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4014,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u90 Z1306 90),(R u105 Z2198 105),Z3373⟩,⟨⟨(R u27 Z484 27),Z4165,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u32 (R u27 Z1539 27) 32),Z2422,Z3613⟩,⟨(R u7 Z700 7),Z1774,(R u56 (R u50 Z2754 50) 56),Z3787⟩,⟨Z1004,(R u70 Z1947 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3920⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4039 u84 84),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 (R u27 Z1381 27) 32),(R Z2271 u112 112),Z3420⟩,⟨(R Z552 u44 44),(R u32 Z1589 32),(R u57 (R u50 Z2493 50) 57),Z3645⟩,⟨(R u32 Z745 32),(R (R Z1824 u44 44) u52 52),(R (R Z2800 u114 114) u120 120),Z3831⟩,⟨(R Z1053 u69 69),(R u71 Z1988 71),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z1110,(R u121 (R u105 Z2093 105) 121),Z3257⟩,⟨⟨(R u1 Z373 1),Z4110,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1468,Z2361,Z3501⟩,⟨Z622,(R u65 Z1679 65),(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨Z845,Z1866,Z2843,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3996,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,(R u105 Z2144 105),Z3327⟩,⟨⟨(R Z442 u26 26),Z4134,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u90 Z1513 90),(R u48 Z2388 48),Z3540⟩,⟨(R u70 Z673 70),(R Z1743 u114 114),Z2713,Z3761⟩,⟨(R u27 Z916 27),(R u6 Z1909 6),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3902⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4021,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2221 u123 123),Z3380⟩,⟨(R u27 Z493 27),(R u32 Z1544 32),(R Z2429 u112 112),Z3617⟩,⟨(R u7 Z706 7),Z1780,(R u50 Z2758 50),Z3801⟩,⟨Z1022,Z1952,Z3096,Z3928⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4046 u84 84),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1392 32),Z2291,Z3433⟩,⟨Z574,(R u32 Z1608 32),(R u57 Z2502 57),Z3654⟩,⟨(R u48 (R u32 Z755 32) 48),Z1830,Z2806,Z3837⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),Z3204,(R Z3946 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R u71 Z2004 71),Z3211⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4081,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R (R Z2302 u41 41) u61 61),Z3441⟩,⟨Z579,Z1640,(R u50 Z2551 50),Z3663⟩,⟨(R u1 Z795 1),Z1841,(R u56 Z2811 56),Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3979,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1126 7),(R u121 (R u105 Z2104 105) 121),Z3291⟩,⟨⟨(R Z391 u41 41),Z4117,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1480 u89 89) u125 125),(R Z2376 u112 112),Z3512⟩,⟨Z633,(R u50 Z1696 50),(R (R Z2642 u113 113) u123 123),Z3724⟩,⟨(R u90 Z876 90),Z1880,Z2849,Z3880⟩⟩,⟨⟨⟨Z163,Z4005,Z163,Z163⟩,(R u56 (R u32 Z1181 32) 56),Z2170,Z3337⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R u90 Z1526 90),Z2394,Z3578⟩,⟨Z682,Z1751,Z2730,Z3776⟩,⟨Z952,(R Z1926 u46 46),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3911⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4029,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u27 Z1339 27),Z2258,Z3388⟩,⟨(R Z524 u91 91),Z1575,(R u48 Z2444 48),Z3632⟩,⟨(R u71 Z726 71),Z1795,(R u56 (R u50 Z2766 50) 56),Z3824⟩,⟨Z1037,(R u7 Z1968 7),(R (R Z3101 u122 122) u123 123),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u48 Z2022 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4088,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1450 u61 61),(R u105 Z2307 105),Z3456⟩,⟨Z596,(R u1 Z1653 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3672⟩,⟨(R u1 Z806 1),Z1848,(R u56 Z2815 56),Z3862⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,Z1132,(R u105 Z2112 105),Z3317⟩,⟨⟨(R u65 Z405 65),Z4122,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1485 32),(R Z2381 u112 112),Z3519⟩,⟨(R u6 Z647 6),Z1704,Z2681,Z3738⟩,⟨Z902,Z1886,(R Z2855 u120 120),Z3884⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4011,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3352⟩,⟨⟨Z474,Z4159,Z474,Z474⟩,(R u32 Z1536 32),Z2399,Z3593⟩,⟨(R u7 Z694 7),Z1763,(R (R Z2751 u113 113) u125 125),Z3783⟩,⟨(R Z975 u52 52),(R u70 Z1941 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3917⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4036 u84 84),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u27 Z1347 27) u59 59),Z2265,Z3413⟩,⟨Z530,(R (R Z1583 u91 91) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3641⟩,⟨(R u71 Z732 71),(R (R Z1820 u44 44) u52 52),(R u50 Z2771 50),Z3828⟩,⟨Z1045,(R u7 Z1976 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),Z2038,Z3245⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4104,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1456,(R u105 Z2315 105),Z3495⟩,⟨Z609,(R u65 Z1670 65),(R (R Z2615 u52 52) u59 59),Z3712⟩,⟨(R u65 Z824 65),Z1852,Z2823,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3321⟩,⟨⟨Z425,Z4129,Z425,Z425⟩,(R u32 Z1497 32),(R u48 Z2385 48),Z3528⟩,⟨(R u70 Z667 70),Z1715,Z2700,Z3758⟩,⟨(R u27 Z909 27),(R Z1900 u69 69),(R u56 Z2863 56),Z3897⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4015 u84 84),(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2201,Z3375⟩,⟨⟨(R u27 Z486 27),Z4166,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u32 (R u27 Z1540 27) 32),Z2424,Z3614⟩,⟨(R u7 Z701 7),Z1775,(R u56 Z2755 56),Z3789⟩,⟨Z1006,(R u70 Z1949 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3921⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4042 u84 84),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 (R u27 Z1382 27) 32),(R Z2272 u112 112),Z3422⟩,⟨(R Z553 u44 44),(R u32 Z1590 32),(R u57 (R u50 Z2496 50) 57),Z3649⟩,⟨(R u48 Z746 48),(R (R Z1825 u44 44) u52 52),(R (R Z2801 u114 114) u120 120),Z3832⟩,⟨(R Z1054 u69 69),(R u71 Z1991 71),Z3198,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3975,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1113 7),(R u121 (R u105 Z2096 105) 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z376 1),Z4111,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1476 u89 89) u125 125),Z2363,Z3505⟩,⟨Z625,(R u105 (R u65 Z1681 65) 105),Z2626,Z3718⟩,⟨(R u50 Z849 50),Z1869,Z2844,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1168 32),(R u105 Z2147 105),Z3328⟩,⟨⟨(R Z446 u26 26),Z4135,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u90 Z1514 90),(R u48 Z2389 48),Z3572⟩,⟨(R u70 Z674 70),(R Z1744 u114 114),(R Z2721 u61 61),Z3762⟩,⟨Z921,(R u6 Z1912 6),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3903⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4022,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u27 Z1324 27),Z2251,Z3382⟩,⟨Z496,(R u27 Z1547 27),(R Z2430 u112 112),Z3618⟩,⟨(R u71 Z717 71),Z1784,(R u50 Z2759 50),Z3803⟩,⟨(R Z1025 u5 5),Z1958,Z3097,Z3929⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4047 u84 84),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1393 32),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3434⟩,⟨Z575,(R (R u32 Z1609 32) u64 64),(R u57 Z2503 57),Z3656⟩,⟨(R u48 (R u32 Z758 32) 48),Z1831,(R u56 Z2807 56),Z3839⟩,⟨(R u6 Z1065 6),(R u71 Z1999 71),(R (R Z3205 u122 122) u125 125),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),Z2005,Z3231⟩,⟨⟨Z315,Z4084,Z315,Z315⟩,Z1428,(R u105 Z2303 105),Z3443⟩,⟨Z580,(R u1 Z1644 1),(R u50 Z2560 50),Z3665⟩,⟨(R u1 Z798 1),Z1844,(R u56 Z2812 56),Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3980,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),(R u121 (R u105 Z2106 105) 121),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z396 65),Z4118,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1481,(R Z2377 u112 112),Z3514⟩,⟨(R u6 Z638 6),Z1698,(R (R Z2644 u113 113) u123 123),Z3733⟩,⟨(R (R Z894 u84 84) u114 114),Z1881,Z2850,Z3881⟩⟩,⟨⟨⟨Z164,Z4006,Z164,Z164⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),Z2188,Z3339⟩,⟨⟨(R u90 Z463 90),Z4155,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1531 u96 96),Z2395,Z3579⟩,⟨Z686,Z1754,(R (R Z2747 u113 113) u125 125),Z3778⟩,⟨Z954,(R u70 Z1935 70),(R u57 Z2927 57),Z3912⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4030,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u27 Z1344 27) u59 59),Z2259,Z3390⟩,⟨(R Z526 u91 91),Z1576,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3633⟩,⟨(R u71 Z727 71),Z1798,(R u56 Z2767 56),Z3825⟩,⟨Z1039,(R u7 Z1971 7),(R (R Z3102 u122 122) u123 123),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u56 Z2023 56),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4089,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1451 u61 61),(R u105 Z2309 105),Z3488⟩,⟨Z599,(R u1 Z1656 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3707⟩,⟨(R u1 Z809 1),Z1849,Z2817,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),Z2117,Z3318⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4123,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1490,Z2382,Z3521⟩,⟨(R u6 Z650 6),(R u50 Z1705 50),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3739⟩,⟨(R u27 Z903 27),Z1890,(R Z2856 u120 120),Z3885⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4012,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1234 57),(R (R Z2195 u44 44) u59 59),Z3353⟩,⟨⟨(R u27 Z480 27),Z4160,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u32 Z1537 32),Z2419,Z3596⟩,⟨(R u7 Z695 7),Z1768,(R (R Z2752 u113 113) u125 125),Z3784⟩,⟨(R Z976 u52 52),(R u70 Z1944 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3918⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4037 u84 84),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1375,Z2269,Z3415⟩,⟨(R Z550 u44 44),(R Z1584 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3642⟩,⟨Z735,(R Z1821 u44 44),Z2787,Z3829⟩,⟨Z1048,(R u7 Z1977 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R (R Z2061 u112 112) u120 120),Z3246⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4107,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1457,(R u105 Z2320 105),Z3496⟩,⟨Z616,(R u65 Z1673 65),(R (R Z2616 u52 52) u59 59),Z3713⟩,⟨(R u65 Z830 65),Z1854,Z2824,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3323⟩,⟨⟨Z428,Z4130,Z428,Z428⟩,(R Z1506 u26 26),(R u48 Z2386 48),Z3531⟩,⟨(R u70 Z668 70),Z1730,Z2707,Z3759⟩,⟨Z911,(R Z1901 u69 69),(R u56 Z2869 56),Z3900⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4018,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u105 Z2207 105),Z3376⟩,⟨⟨Z487,Z4167,Z487,Z487⟩,(R u32 (R u27 Z1541 27) 32),Z2425,Z3615⟩,⟨(R u7 Z703 7),Z1777,(R u56 Z2756 56),Z3791⟩,⟨Z1013,(R u70 Z1950 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3922⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4043 u84 84),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u27 Z1383 27),(R Z2274 u112 112),Z3425⟩,⟨Z567,(R u32 Z1595 32),(R u57 (R u50 Z2497 50) 57),Z3651⟩,⟨(R u48 (R u32 Z749 32) 48),Z1827,(R (R Z2802 u114 114) u120 120),Z3833⟩,⟨Z1057,(R u71 Z1993 71),Z3199,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3976,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R u121 (R u105 Z2098 105) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z379 1),Z4112,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1477 u89 89) u125 125),Z2365,Z3508⟩,⟨(R Z627 u69 69),(R u105 (R u65 Z1684 65) 105),Z2627,Z3719⟩,⟨(R u50 Z852 50),(R Z1874 u5 5),Z2845,Z3877⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u56 (R u32 Z1172 32) 56),(R u105 Z2150 105),Z3331⟩,⟨⟨(R u90 Z450 90),Z4137,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1516,(R u48 Z2390 48),Z3574⟩,⟨(R u70 Z676 70),Z1746,(R Z2722 u61 61),Z3763⟩,⟨Z937,(R u6 Z1918 6),(R u56 (R Z2882 u52 52) 56),Z3904⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4023,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u27 Z1333 27),Z2252,Z3384⟩,⟨Z507,Z1549,(R Z2431 u112 112),Z3619⟩,⟨(R u71 Z720 71),Z1786,(R u50 Z2760 50),Z3805⟩,⟨(R Z1027 u5 5),(R u7 Z1962 7),Z3098,Z3930⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4078,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1394 32),(R (R Z2298 u41 41) u46 46),Z3436⟩,⟨Z576,(R (R u32 Z1610 32) u64 64),(R u57 Z2505 57),Z3658⟩,⟨(R (R Z789 u96 96) u112 112),Z1833,(R u56 Z2808 56),Z3840⟩,⟨(R u6 Z1069 6),(R u71 Z2000 71),(R (R Z3206 u122 122) u125 125),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
