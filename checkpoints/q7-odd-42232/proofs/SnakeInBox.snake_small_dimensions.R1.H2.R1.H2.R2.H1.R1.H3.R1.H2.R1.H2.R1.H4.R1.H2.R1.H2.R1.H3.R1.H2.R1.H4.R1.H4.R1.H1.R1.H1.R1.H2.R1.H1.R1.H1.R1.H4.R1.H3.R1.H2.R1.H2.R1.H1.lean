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
private def s2473639 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14630469637) (lf 286725) (lf 286725)) (lf 810742502202318980) (lf 5570601027) (lf 876643)) (node (node (lf 647199) (lf 15704342545) (lf 647199) (lf 647199)) (lf 15906218149) (lf 12175256455500821782594) (lf 7584211023)) (node (node (lf 711652314142883974) (lf 119860189937736) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538661720085) (lf 132506252353743) (lf 7449862207)) (node (lf 4228112407) (lf 12550750362) (lf 14698496154) (lf 3227943))) (node (node (node (lf 73733) (lf 1187975) (lf 73733) (lf 73733)) (lf 26940786647049) (lf 46734412161093) (lf 16040911015)) (node (node (lf 663569) (lf 15436283928) (lf 663569) (lf 663569)) (lf 16040468655) (lf 6241755211) (lf 1076488969238724782)) (node (node (lf 101715094446217) (lf 128657491050586) (lf 101715094446217) (lf 101715094446217)) (lf 30789681332246) (lf 6107586627) (lf 1157563659344281824)) (node (lf 53328528793625) (lf 68723570810909) (lf 68725718556749) (lf 3227973))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 5302181955) (lf 1117020816129196200)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 91880723694654925561987088) (lf 6375989323) (lf 141303419314385)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 118761551593620) (lf 3211529)) (node (lf 123708011454617) (lf 4228341791) (lf 6376087631) (lf 3277149))) (node (node (node (lf 9887797121271134814212) (lf 12080021521) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 43985364615176) (lf 139104396091627)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 1712209) (lf 17249018089)) (node (lf 4093911069) (lf 136901614182553) (lf 136904298930329) (lf 3227925)) (node (lf 29139809902627) (lf 292766964886405152) (lf 53332488618016) (lf 1089553)))) (node (node (node (node (lf 9518817198302440767492) (lf 1884165) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846892702916925472774) (lf 6644359235) (lf 7181459491)) (node (node (lf 1695889) (lf 16643981329) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 120410282221763) (lf 13503521126143666798638)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (lf 270246767524872212) (lf 132506252353737) (lf 7382745150)) (node (lf 10805829787) (lf 68723839311931) (lf 68725987057755) (lf 3309867))) (node (node (node (lf 1122437) (lf 11275395112) (lf 1122437) (lf 1122437)) (lf 252227970163572744) (lf 97926090784102505085681668) (lf 132506789404873)) (node (node (lf 1712273) (lf 138548666662936) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 14027432139) (lf 7584202800)) (node (node (lf 7969714099905612644488) (lf 15436873824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362543157) (lf 46734814781461) (lf 3162371)) (node (lf 53330676293661) (lf 95509714830349899919622172) (lf 105181121517887267174711324) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 15704342535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831894059) (lf 127007486189767) (lf 60480320979018)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 7449862223) (lf 9445818464107210014896)) (node (lf 102815008776339) (lf 66524816023593) (lf 6308905030) (lf 3244301)) (node (lf 8265006124671624741008) (lf 106115691405471) (lf 123710025195727) (lf 3211631))) (node (node (node (lf 1286277) (lf 12885426193) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 110514274869385) (lf 139104127639725)) (node (node (lf 6641530511650192507012) (lf 136351925076026) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 53331750395977) (lf 16712016057)) (node (lf 6241624093) (lf 1116994424494424216) (lf 1117015867454455960) (lf 3277083)) (node (lf 29140078370853) (lf 106115691323553) (lf 141302345490641) (lf 11274616837)))) (node (node (node (node (lf 1204359) (lf 16107044869) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 13624729795) (lf 6577225764)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 129206509461699) (lf 132507192058063)) (node (node (lf 144128933447761928) (lf 123159530176596) (lf 144128933447761928) (lf 144128933447761928)) (lf 101167217803412) (lf 8855446076609772716176) (lf 141304224751809)) (node (lf 12819095707) (lf 68723570860077) (lf 51133398294557) (lf 3309873))) (node (node (node (lf 1105927) (lf 12885426183) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 117111747322053) (lf 128108608430249)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 15906513101) (lf 141303419363565)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543145) (lf 46734747664404) (lf 3227907)) (node (lf 87046201075363972919820304) (lf 4362592315) (lf 6510338139) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 16643981319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 1035941177349128326) (lf 131407546245323)) (node (node (lf 83418980732527781374738436) (lf 128654940913716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 16040730831) (lf 9445818463007429755056)) (node (lf 837756402579759250) (lf 106115288703129) (lf 123709622493385) (lf 3162383)) (node (lf 6644080675) (lf 105015844126878) (lf 123160269275294) (lf 3252619))) (node (node (node (lf 1679517) (lf 14227767313) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 128107668971721) (lf 1135039063399415980)) (node (node (lf 1677910035) (lf 119859653066816) (lf 1677910035) (lf 1677910035)) (lf 3959840803) (lf 101553310987325458780586000) (lf 1024060)) (node (lf 87971467575444) (lf 279256166205636650) (lf 423388948615282714) (lf 3277089)) (node (lf 88253503491431971867082756) (lf 1153027620231119024) (lf 141302345441441) (lf 12482723845)))) (node (node (node (node (lf 1597587) (lf 16912449541) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 4899512387) (lf 15638257863)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (lf 4058562945784431853606) (lf 1053955576194228418) (lf 1080995317913796814)) (node (node (lf 252219172996677640) (lf 136353669906516) (lf 252219172996677640) (lf 252219172996677640)) (lf 4228276247) (lf 5704933395) (lf 141303956250849)) (node (lf 14966841503) (lf 68723839311925) (lf 68725987057749) (lf 3309885))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 128104984289417) (lf 954875284611965060) (lf 136904835670185)) (node (node (lf 10403094675) (lf 15436415016) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 5436465223) (lf 141303419347177)) (node (node (lf 10404368998033204142098) (lf 16913318012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 118761551593620) (lf 3318163)) (node (lf 123708011454623) (lf 4362592303) (lf 6510338127) (lf 3342673))) (node (node (node (lf 630801) (lf 10200743953) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 44535120437257) (lf 130857723322570)) (node (node (lf 117108257235091) (lf 105565599039546) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 14966972615) (lf 6577340466)) (node (lf 1946378261) (lf 136901614280857) (lf 119311307448473) (lf 3293455)) (node (lf 11476967587) (lf 35738356162593) (lf 53332555735073) (lf 1105925))) (node (node (node (lf 385041) (lf 15033171985) (lf 385041) (lf 385041)) (lf 11611234469) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 204823) (lf 131954281152576) (lf 204823) (lf 204823)) (lf 33538661834773) (lf 123709085573325) (lf 17181941996)) (node (lf 6375612447) (lf 105015911211163) (lf 122610245001371) (lf 3227941)) (node (lf 99517413531813) (lf 1153027619828400288) (lf 1153045214564909216) (lf 13422362629))))) (node (node (node (node (node (lf 286739) (lf 14630821978) (lf 286739) (lf 286739)) (lf 1368103) (lf 6644342851) (lf 811075)) (node (node (lf 9961593105864873607174) (lf 15704662122) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907620) (lf 12175328513094859710530) (lf 7584210991)) (node (node (lf 83573018345606) (lf 123158724870216) (lf 83573018345606) (lf 83573018345606)) (lf 270246767524986916) (lf 123709085556937) (lf 901214)) (node (lf 6375596055) (lf 104466155389082) (lf 122060489179290) (lf 3309863))) (node (node (node (lf 172037) (lf 10200743943) (lf 172037) (lf 172037)) (lf 252227970163589156) (lf 5167980613) (lf 15503777959)) (node (node (lf 1187977) (lf 128653061865496) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 5436448837) (lf 1974385)) (node (node (lf 119309428007061) (lf 131956025983066) (lf 119309428007061) (lf 119309428007061)) (lf 34088618868758) (lf 6107586579) (lf 1157563659344281792)) (node (lf 53330676293663) (lf 95507501207548606221221916) (lf 68725718556701) (lf 3342661))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 12027628456416746422278) (lf 1117024664621220008)) (node (node (lf 46730922074131) (lf 102266661453876) (lf 46730922074131) (lf 46730922074131)) (lf 91882494582086001678942224) (lf 7449731147) (lf 141303419314353)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 6376022039) (lf 3227913)) (node (lf 7084274890716363292816) (lf 516143) (lf 6376087583) (lf 3342685))) (node (node (node (lf 1286289) (lf 12080783412) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 114912455614661) (lf 132507057873101)) (node (node (lf 117108525703317) (lf 15436562490) (lf 117108525703317) (lf 117108525703317)) (lf 434227) (lf 53331750412361) (lf 17249018073)) (node (lf 6241394717) (lf 864792845361676440) (lf 136903761928345) (lf 3277077)) (node (lf 2751766563) (lf 106115691389105) (lf 123710025179345) (lf 1187973)))) (node (node (node (node (lf 1204357) (lf 1884293) (lf 1204357) (lf 1204357)) (lf 96218610196643) (lf 6644392003) (lf 6644342821)) (node (node (lf 1302663) (lf 16644186232) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 129206375243971) (lf 132507192090855)) (node (node (lf 18143619768341) (lf 136352864600136) (lf 18143619768341) (lf 18143619768341)) (lf 101716973625493) (lf 8265082710607389065360) (lf 7382745150)) (node (lf 12819112095) (lf 33539064504365) (lf 53332555816989) (lf 3326251))) (node (node (node (lf 1220741) (lf 12080021511) (lf 1220741) (lf 1220741)) (lf 101716168335525) (lf 112713432342723) (lf 132506789404841)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 13758980293) (lf 62129789599792)) (node (node (lf 7969822190145161576596) (lf 128657893703776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639465) (lf 51132995510293) (lf 3187075)) (node (lf 53330676293657) (lf 95509714816837451367415836) (lf 105181121531399715324264476) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 15704580202) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994520702001000833058) (lf 127007486173379) (lf 60480320978986)) (node (node (lf 46732801155093) (lf 119858847760436) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 14027448523) (lf 8892402629997261095088)) (node (lf 120407194820755) (lf 66524816023577) (lf 6308904982) (lf 3260685)) (node (lf 2617548835) (lf 105565935583406) (lf 123710025195679) (lf 3285391))) (node (node (node (lf 1417349) (lf 12886089792) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 128107132035269) (lf 139104396091597)) (node (node (lf 7822122132367603810436) (lf 138550948364346) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 483379) (lf 62127843418185) (lf 1153058409375531192)) (node (lf 10805813403) (lf 1116998273120665752) (lf 1794139) (lf 3178785)) (node (lf 3020234789) (lf 141300197744817) (lf 123710025113761) (lf 11275378728)))) (node (node (node (node (lf 1335431) (lf 16107217008) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 111063963566275) (lf 6577225764)) (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 129207314800843) (lf 132507192058031)) (node (node (lf 252219172996694036) (lf 15436775508) (lf 252219172996694036) (lf 252219172996694036)) (lf 12148048020) (lf 696403) (lf 141304224686305)) (node (lf 14966579355) (lf 68723570860061) (lf 68725718605901) (lf 3178813))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 128105521160357) (lf 918844288368394372) (lf 136905372803273)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 15906480325) (lf 132507192107217)) (node (node (lf 1269787) (lf 15705358442) (lf 1269787) (lf 1269787)) (lf 4362543129) (lf 50583239688212) (lf 3252619)) (node (lf 106113677910173) (lf 4362592303) (lf 6510338127) (lf 3342667))) (node (node (node (lf 7379454313395251101828) (lf 16644104312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 1646665) (lf 131407546245291)) (node (node (lf 83418980840616371454885892) (lf 131953475846196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833321) (lf 13893198023) (lf 811091)) (node (lf 981871590655615122) (lf 136902151184565) (lf 136904298930389) (lf 3211535)) (node (lf 2886000675) (lf 1581121) (lf 122610177917086) (lf 3187075))) (node (node (node (lf 1679533) (lf 14228267092) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 8560262142083443769540) (lf 1080994218401956012)) (node (node (lf 1677910035) (lf 123158187999296) (lf 1677910035) (lf 1677910035)) (lf 3959840787) (lf 101553901283135817486237712) (lf 8389361724)) (node (lf 1302559) (lf 279256166205636634) (lf 423388948615217178) (lf 3293473)) (node (lf 95119098552483) (lf 1153027620231119008) (lf 141302345375905) (lf 12483338298)))) (node (node (node (node (lf 1597603) (lf 16912523388) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 46734412128323) (lf 15638257831)) (node (node (lf 139273) (lf 116558433779736) (lf 139273) (lf 139273)) (lf 11879702699) (lf 1679437) (lf 1080995317913796782)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 4228177943) (lf 745555) (lf 141303956250817)) (node (lf 8191210140627843104918) (lf 68723839311917) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 1630279) (lf 1117024664621465800)) (node (node (lf 10403111059) (lf 128654135607336) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 6376005711) (lf 132507057856689)) (node (node (lf 10404369013426501156891) (lf 131957099724906) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639513) (lf 14497259668) (lf 3326211)) (node (lf 106113677893785) (lf 4362592287) (lf 6510338079) (lf 3178845))) (node (node (node (lf 630789) (lf 10201735192) (lf 630789) (lf 630789)) (lf 129204361715875) (lf 43985364631620) (lf 130857723322538)) (node (node (lf 99516339626131) (lf 109963645616186) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 16040714439) (lf 2040039)) (node (lf 4093878299) (lf 106115288604825) (lf 136903762026649) (lf 3326223)) (node (lf 11476983971) (lf 292768064666533936) (lf 53332622934096) (lf 1089543))) (node (node (node (lf 647185) (lf 15033573472) (lf 647185) (lf 647185)) (lf 15906218155) (lf 8560262142083443769480) (lf 7584211051)) (node (node (lf 188435) (lf 136352327729216) (lf 188435) (lf 188435)) (lf 29140480991253) (lf 132505178595533) (lf 2097405)) (node (lf 2080595991) (lf 12752216234) (lf 14899962058) (lf 3309861)) (node (lf 774711505958748292) (lf 1597507) (lf 1153045214564843680) (lf 13422862408))))) (node (node (node (node (node (lf 548883) (lf 15033171973) (lf 548883) (lf 548883)) (lf 2751782947) (lf 5033746499) (lf 811043)) (node (node (lf 1302673) (lf 16107044881) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 120410416455883) (lf 7449960527)) (node (node (lf 86871620378758) (lf 15436677192) (lf 86871620378758) (lf 86871620378758)) (lf 270246767524986900) (lf 132505178579145) (lf 901182)) (node (lf 6375858207) (lf 35738222026805) (lf 53332555817045) (lf 3162411))) (node (node (node (lf 303109) (lf 10201653272) (lf 303109) (lf 303109)) (lf 252224121671548936) (lf 5704851525) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 131951596797976) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 6241787981) (lf 62129856716849)) (node (node (lf 101715631349897) (lf 136354072559706) (lf 101715631349897) (lf 101715631349897)) (lf 34088216215574) (lf 1744981) (lf 1157563659344150720)) (node (lf 35736342732825) (lf 95509714830349899919687724) (lf 105180088500219139439820828) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 1884167) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 113812943986883) (lf 1925227)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 91882494649641645491191824) (lf 6375989319) (lf 141303419117745)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 5570617367) (lf 3178765)) (node (lf 8264866511433774596240) (lf 516127) (lf 778319) (lf 3318163))) (node (node (node (lf 1417361) (lf 12482723857) (lf 1417361) (lf 1417361)) (lf 1053944578930204834) (lf 119310502125765) (lf 132507057873069)) (node (node (lf 117110136316053) (lf 128655343566906) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 62127843434569) (lf 17249018041)) (node (lf 4093878293) (lf 1116998273120764072) (lf 1117015867454554312) (lf 3162395)) (node (lf 29140078338083) (lf 106115691389089) (lf 141302345490649) (lf 10200743941)))) (node (node (node (node (lf 1335429) (lf 15704342533) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 13356277955) (lf 802884)) (node (node (lf 1433735) (lf 16912449553) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 129207314784459) (lf 132507192090831)) (node (node (lf 18143619768329) (lf 138551887888456) (lf 18143619768329) (lf 18143619768329)) (lf 12349513892) (lf 8855378520966094717072) (lf 141304224751857)) (node (lf 14966595743) (lf 33539064504349) (lf 51133398294605) (lf 3178801))) (node (node (node (lf 1351813) (lf 12080701492) (lf 1351813) (lf 1351813)) (lf 97318121824393) (lf 117111478853827) (lf 136904835915977)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 15906480331) (lf 7583957040)) (node (node (lf 7969822186296669536392) (lf 131956428636256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639449) (lf 50583239802948) (lf 3195139)) (node (lf 87045020344130017658339344) (lf 1564735) (lf 1826911) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 16107044871) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 927851487757353094) (lf 60480320782378)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 14027448519) (lf 9445818464107209818288)) (node (lf 120409073901723) (lf 66524279021593) (lf 5503500310) (lf 3293453)) (node (lf 2885984291) (lf 105565935583390) (lf 123160269373646) (lf 3309935))) (node (node (node (lf 1679493) (lf 13422362641) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 128107668906181) (lf 139104396091565)) (node (node (lf 7822230220957683957892) (lf 109964048269376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417827) (lf 62128917192781) (lf 2072701)) (node (lf 10537361557) (lf 1531963) (lf 52233044189259) (lf 3211553)) (node (lf 3557105701) (lf 141300197630113) (lf 141302345490593) (lf 12080021509)))) (node (node (node (node (lf 1597575) (lf 16643981317) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 1613893) (lf 557092)) (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 129207314768067) (lf 131407411994831)) (node (node (lf 252215324504653832) (lf 128657088397396) (lf 252215324504653832) (lf 252215324504653832)) (lf 101167217803412) (lf 6107603027) (lf 141304224686273)) (node (lf 12819095703) (lf 35738221977645) (lf 68725718605853) (lf 3195197))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 101716705222793) (lf 954873085387358340) (lf 136905372803241)) (node (node (lf 3025491222364862709779) (lf 119858042454056) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695688745) (lf 1062963875027697860) (lf 132507192074449)) (node (node (lf 17044376608787) (lf 16108011632) (lf 17044376608787) (lf 17044376608787)) (lf 8120705081) (lf 119311307415701) (lf 3260675)) (node (lf 106113677910169) (lf 4362592287) (lf 794719) (lf 3178833))) (node (node (node (lf 237585) (lf 16912449543) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 86321931657363) (lf 136351522422836) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 14966972619) (lf 811059)) (node (lf 981886983952621714) (lf 101716973658265) (lf 123709622493337) (lf 3244303)) (node (lf 6644097059) (lf 35738356260913) (lf 1843297) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 14630469649) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 7969930299079227113608) (lf 1135037413930401964)) (node (node (lf 2080579607) (lf 15436611648) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 101553901350691461298487312) (lf 8389361724)) (node (lf 2214846487) (lf 279256166205571098) (lf 414381199000682522) (lf 3178789)) (node (lf 99517145063587) (lf 1153027620231053472) (lf 1153045214564909264) (lf 12885426181)))) (node (node (node (node (lf 873787397950718084) (lf 1187847) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 5167947843) (lf 128108608413863)) (node (node (lf 270353) (lf 119856968712216) (lf 270353) (lf 270353)) (lf 11879702695) (lf 5436448843) (lf 1080995317913600174)) (node (node (lf 119309428007063) (lf 123159932829786) (lf 119309428007063) (lf 119309428007063)) (lf 34088618967078) (lf 680003) (lf 141303956119745)) (node (lf 1318945) (lf 68723839311901) (lf 68725987057741) (lf 3178821))) (node (node (node (lf 1237127) (lf 14630469639) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 4899528771) (lf 1117024664621465768)) (node (node (lf 84672462880915) (lf 131952670539816) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446957) (lf 7449747535) (lf 141303419347153)) (node (node (lf 87421711769747) (lf 136355146301546) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542185) (lf 118761551593620) (lf 3350935)) (node (lf 123705863938201) (lf 516155) (lf 778331) (lf 3195229))) (node (node (node (lf 368669) (lf 11274616849) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 40136872591368) (lf 129758144315562)) (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320592) (lf 16040845519) (lf 2031846)) (node (lf 6241361947) (lf 136902151184553) (lf 136904298930377) (lf 3178773)) (node (lf 93469629776035) (lf 292768064666533920) (lf 53332622934048) (lf 1106053))) (node (node (node (lf 253959) (lf 1884177) (lf 253959) (lf 253959)) (lf 11879686309) (lf 8560262142083443753096) (lf 62129856929871)) (node (node (lf 253975) (lf 138551351017536) (lf 253975) (lf 253975)) (lf 33538930286629) (lf 123709085573321) (lf 17181941996)) (node (lf 4228112411) (lf 12752216218) (lf 14899962010) (lf 3162407)) (node (lf 810740302977712260) (lf 4765294659) (lf 9445746397715736690848) (lf 14227767301))))) (node (node (node (node (node (lf 548899) (lf 15033475168) (lf 548899) (lf 548899)) (lf 3154452519) (lf 5570617411) (lf 7181459523)) (node (node (lf 1433745) (lf 16107315312) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 129206509478091) (lf 7449960495)) (node (node (lf 86871553228934) (lf 128656283091016) (lf 86871553228934) (lf 86871553228934)) (lf 252230719546621972) (lf 132506252353741) (lf 770110)) (node (lf 3468267126628559306774) (lf 35738222026797) (lf 53332555817037) (lf 3195179))) (node (node (node (lf 565253) (lf 11274616839) (lf 565253) (lf 565253)) (lf 252227970163589128) (lf 5704884293) (lf 136905372803303)) (node (node (lf 1450129) (lf 136349643374616) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 6241755205) (lf 7584202832)) (node (node (lf 6789122479188201341064) (lf 138553095848026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 51132995625029) (lf 1157561459784024256)) (node (lf 53328528777241) (lf 95509714830349899919687708) (lf 105181121531399715726917660) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 1884295) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 127007083520195) (lf 61030076801067)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645356941328) (lf 7449731143) (lf 9445818464107210014928)) (node (lf 120409073885339) (lf 35737953443865) (lf 6375923735) (lf 3195149)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 778271) (lf 3162479))) (node (node (node (lf 1679505) (lf 12483436602) (lf 1679505) (lf 1679505)) (lf 1053944579064422562) (lf 128106595147973) (lf 139104127639757)) (node (node (lf 117110136348821) (lf 131953878499386) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 62128917192783) (lf 16712016089)) (node (lf 6241361941) (lf 1116998273120764056) (lf 1117012018828214424) (lf 3195163)) (node (lf 3557072931) (lf 141300197744825) (lf 123710025179297) (lf 10201636888)))) (node (node (node (node (lf 1597573) (lf 15704563818) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 13624713411) (lf 802852)) (node (node (lf 1695879) (lf 16912621692) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 120410416439491) (lf 132507192090799)) (node (node (lf 18143619751945) (lf 119860995244116) (lf 18143619751945) (lf 18143619751945)) (lf 12349513876) (lf 8855446076609906966672) (lf 141304224751841)) (node (lf 10671579287) (lf 68723570860085) (lf 68725718605909) (lf 3211569))) (node (node (node (lf 1613957) (lf 12483354682) (lf 1613957) (lf 1613957)) (lf 128104984289447) (lf 117111747289283) (lf 136904835915945)) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 14027432133) (lf 132507192107241)) (node (node (lf 7969822190145161576584) (lf 136354475212896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639541) (lf 50583239802900) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 4362592315) (lf 6510338139) (lf 3195211))) (node (node (node (lf 6198790635083801870468) (lf 16107233392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 1035937878814244998) (lf 58830449360938)) (node (node (lf 83417800140907063963435012) (lf 15436513332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607919) (lf 14966989007) (lf 9445818464106941382832)) (node (lf 120409073868947) (lf 106115288703145) (lf 6308806678) (lf 3326221)) (node (lf 3422855203) (lf 105565935485086) (lf 123160269373598) (lf 3342703))) (node (node (node (lf 1417373) (lf 13422960712) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 128106595131529) (lf 1135039063399416012)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 417811) (lf 62128917192777) (lf 1024092)) (node (lf 10805813397) (lf 34638710399019) (lf 423388948615282762) (lf 3244321)) (node (lf 3557138469) (lf 869299194036617376) (lf 123709622460577) (lf 12080685108)))) (node (node (node (node (lf 1335443) (lf 16644087928) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 46734143692867) (lf 16040927463)) (node (node (lf 927837191354318982) (lf 105563317338136) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 981897982156300482) (lf 131407411994799)) (node (node (lf 252219172996694024) (lf 131955623329876) (lf 252219172996694024) (lf 252219172996694024)) (lf 4228325399) (lf 5704933443) (lf 141304224555201)) (node (lf 14966579351) (lf 35738221977629) (lf 53332555767885) (lf 3277117))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 128105521225897) (lf 954875284410613892) (lf 132506789159081)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 1695823) (lf 132507191877809)) (node (node (lf 10404224882845128286226) (lf 16644882552) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825541145) (lf 14497259716) (lf 3293443)) (node (lf 123705863954585) (lf 532543) (lf 6510338079) (lf 3211601))) (node (node (node (lf 368657) (lf 16912539772) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 40136939708425) (lf 131407411765419)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 16040714443) (lf 679987)) (node (lf 1286173) (lf 136901614280873) (lf 136903762026697) (lf 3260687)) (node (lf 11208532131) (lf 35738356260897) (lf 53332690051153) (lf 57349))) (node (node (node (lf 253969) (lf 14630920282) (lf 253969) (lf 253969)) (lf 11879686315) (lf 8560226109437932765320) (lf 1135039063399170220)) (node (node (lf 2080579607) (lf 128655746220096) (lf 2080579607) (lf 2080579607)) (lf 33538661834789) (lf 114912858317001) (lf 17181941996)) (node (lf 4228128799) (lf 279255615845777434) (lf 423388398255423514) (lf 3195173)) (node (lf 99517413499043) (lf 9445602264933327044768) (lf 1013431976446263456) (lf 12885991488)))) (node (node (node (node (lf 1089541) (lf 1105937) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 5704818755) (lf 16040911047)) (node (node (lf 401425) (lf 123155503644696) (lf 401425) (lf 401425)) (lf 12819243183) (lf 5167996997) (lf 1080995317645164718)) (node (node (lf 101715631349909) (lf 15436824666) (lf 101715631349909) (lf 101715631349909)) (lf 34088618967062) (lf 679955) (lf 141303419248833)) (node (lf 35736342749209) (lf 68723570810925) (lf 68725987057693) (lf 3195205))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 5302198343) (lf 1080992019110232232)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 5302214727) (lf 141303419347121)) (node (node (lf 102815008792731) (lf 138554169589866) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 14295793812) (lf 3178761)) (node (lf 123708011454621) (lf 4228341807) (lf 6376087583) (lf 3244381))) (node (node (node (lf 630829) (lf 11275477032) (lf 630829) (lf 630829)) (lf 129205167022243) (lf 43985364631560) (lf 130857655943338)) (node (node (lf 117110136283283) (lf 119859250413626) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497287824) (lf 8781650092566125297862) (lf 2039929)) (node (lf 2214830101) (lf 136902151184537) (lf 123709622395033) (lf 3195157)) (node (lf 1351717) (lf 292768064398032928) (lf 53332622835744) (lf 1187845))) (node (node (node (lf 385055) (lf 1884305) (lf 385055) (lf 385055)) (lf 15906250925) (lf 1663051) (lf 62129856929839)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286613) (lf 132505178595529) (lf 2072812)) (node (lf 6375596059) (lf 104466155389082) (lf 122060489179290) (lf 3211559)) (node (lf 810742502000967812) (lf 5033730115) (lf 1153045214162190496) (lf 14228168788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b40a8808500e9 0x23124a3c02b0172 0x19624a4c32f066a 0x1d4c041494b881e) (w 0x1cb43ea8752929b 0x104a4a7c0090106 0x10944814951891e 0x25561cc86f092a7)) (q (w 0x1d24abc3bd0e09 0x1ed24acc6690cce 0x183a4adc7510fa6 0x1f4c3a2495d83be) (w 0x24030872912bf 0x258e24a865c92c3 0xaba4b2c7290011 0x1cbc3a34967841e))) (q (q (w 0x1d4c4b5c06112d3 0x25be0a3895892db 0x224b8c2a903b9 0x254c48849738e5a) (w 0x25d607c831e92a7 0x15f24bbc14f0af9 0x14ba4bcc37d0332 0x32c466497b817e)) (q (w 0x12b42c0497d913e 0x12b413d807492ff 0x1d412780969303 0x51c0a68489091e) (w 0x1d424280969307 0x260c00e825304b2 0x260e0a3814f029a 0xc4a4c2c6010c91)))) (q (q (q (w 0x184405f898783be 0x1a2c32f49898a62 0x263634880969317 0x197a4c7c6010c95) (w 0x1f4c3ce499184be 0xa1c12549938f5a 0x1cb43018008850f 0x7443a989958e5e)) (q (w 0x265e212861083a3 0x2666171832b060d 0x266e172838f0605 0x1ea24cec5150a61) (w 0x8c18347a98fa2 0xa54382499f804a 0x268e3e887809343 0x1c1a4d2c2d707f1))) (q (q (w 0x16b438349a78b62 0x9c011899c9353 0x26ae2178536933b 0x8c4d6c5130a61) (w 0xb5c1fb49af804e 0x26ce34087029363 0x26d62a484c70e05 0x1d9a4dbc5b50e0d)) (q (w 0x4e43a987678faa 0x132438249b98106 0x6641e749bb8e0e 0x1d963e98764937b) (w 0x1d24dfc4310a6d 0x16b438149c18cda 0x271625e87029387 0x25a4e3c5b90bbe))))) (q (q (q (q (w 0x26bc3fe49c98552 0x19ae33589c09397 0x177a4e0c14f0705 0xc1a4e6c4ef0b5a) (w 0x13bc2ef49cf85c6 0x274e1d689b693a3 0x1d6e041873d0eb5 0x27561a782d707dd)) (q (w 0x27124d2c34f1349 0x8c4e749c58976 0xe2437849d7804a 0x1e563ea879493b3) (w 0x1c1a4edc2bf0451 0x277e2da89dd876e 0x278640a86db1011 0xf7a4f1c3b70e09))) (q (q (w 0xef44db49e5851a 0x27a62d785dc93cf 0x90a4f5c6790e05 0xcbc4eb49ed8556) (w 0x27be16b83f093af 0x27c607285550255 0x265a4c6c6931319 0x157c2fe49f38da6)) (q (w 0xd6c0e0812e93eb 0xd04022811893ef 0x27ee34986ce93f3 0x1bea4fec1bf0bf1) (w 0x12ac21b49ff8e2a 0x1f4c3d64a01881e 0x1d643e287cc8f5b 0x1832501c0830d12)))) (q (q (q (w 0x32c1824a05884a 0x28261cc86f2940f 0x2592505c3ad07e9 0x105423b49658e56) (w 0x283e1d6837a941b 0x1bba508c2910495 0x32c2974a138b32 0x18250bc513142b)) (q (w 0x28343064a198e8a 0xdec4334a0d8876 0xb941c283029437 0x32c4d64a1d867e) (w 0x287e0638304935b 0x28860d183b507bd 0x1a9a511c2e3063d 0x3e41904a2589de))) (q (q (w 0x6943ae80d2944f 0x45408b872b10d6 0x218c22b8729069e 0xbbc171854d0012) (w 0x3e419086d7039e 0x1554437885b0832 0xc9c40e87df0aa2 0x284432740d390e6)) (q (w 0x241ff86491453 0x1dd439587290f0a 0x73c17582ef03e2 0x92c39c87889457) (w 0x255c3a681cd051e 0x19e4030864b0e0a 0x167c36584a704ea 0x223c33a86ef0de2)))))) (q (q (q (q (q (w 0x29c04c806700ca 0x220c30087df0152 0x120439e87b2945b 0x127c2dc85b10f16) (w 0x734147824b07fe 0x1c0c382895704da 0x21aa39ec64b0c92 0x19e4367871513be)) (q (w 0x2a40538a2d0e7a 0x153239ec8830c02 0x216c21d851301f2 0x1094437855f08ee) (w 0x1cf443d80d381a6 0x18ac11f82450406 0x105405480a70146 0x34a39ec1df10fe))) (q (q (w 0x28c11f82450406 0x10540ef80a9014e 0x82439c878281a7 0xc7c00482930e6e) (w 0x20743ef86d70a3e 0x1844af877c8e73 0x9c4146815f0412 0x1ab43538115022e)) (q (w 0x1ce42a6845508ae 0x20743ef80990396 0x9c4356473981f2 0xb8c2a68a2b08aa) (w 0x3e439c83210dae 0x21cc2aa885b0676 0x21bc50284230832 0x20743ef80d30c62)))) (q (q (q (w 0x34e43f82190c02 0x21aa39cc6f1111d 0xcd41d6878b87de 0x1b5c1908325064e) (w 0x152a4afc0a7014a 0x21ec4af8a2b8b6a 0x218c1aa830c92bf 0x1e2a516c1df05c6)) (q (w 0x1ab4431830507aa 0x21bc2b284ef01ca 0x9140938631017e 0x21ec05380a50146) (w 0x25b4041478b875a 0x1cbc20f897292db 0xd6c1db886a92e7 0x1b7c516831d0f16))) (q (q (w 0x257c07c885b01de 0x3942b2478b83be 0x91409388630c62 0x216c3c58327065e) (w 0x28c4af80ef01f2 0x1b7c0ef80a7014a 0x16dc1da81868f17 0x20c0d480fb026a)) (q (w 0x1cb43aa80610012 0x1cac39787330e8a 0x8243be877f0f02 0x21ac138828d0cfa) (w 0x13bc1ad86ad0d4e 0x21bc2b484230832 0x72c11f823b0c62 0x28c04c878b0406))))) (q (q (q (q (w 0x77c40e87df014e 0x21ec36f887f0432 0x1f5439640d381a6 0x1cf40698886826b) (w 0x180430640d39106 0x34e0698883030f 0x289a33ec3b70639 0x218c42d872d85c6)) (q (w 0x80c193835706c2 0x222c317823f048a 0x29c051887f01a6 0x3e408b40d383be) (w 0x30c06489608e5f 0x1cce40e87df0132 0x183239ec0bf0621 0x1e2e300877d884e))) (q (q (w 0xc4a4afc4150a7d 0x28b61868a278246 0x1cca517c0bf0625 0x1e2c0c3852f083e) (w 0x16442c088768e67 0x1ca4395874500c2 0x2ac05c80090932 0x2624075841f0032)) (q (w 0x289c42d87330626 0x22403380630fc6 0x77c40e87df0132 0x21cc3c586010a26) (w 0x7ac0f181ed10c6 0xc3444180d310be 0x217c0f6886303be 0x3e408a472981a6)))) (q (q (q (w 0x1cce0ef830c8e57 0x34c42f81ed10c6 0x289e377888e9313 0x21ec19086d71455) (w 0x11410e886f0aa2 0x259210ec327022a 0x10f422e4a2b8a3a 0x108c3064a318832)) (q (w 0x2fc07c821c9467 0x34c42f89890e52 0x7b443181df0626 0xc4a10ec0d310be) (w 0x87442d898981ca 0x1ca40f6886303be 0x1ab2069c0d310be 0xbac18f421d89de))) (q (q (w 0x28d62da87028e53 0x18043074a378cf6 0x28ee289852e9473 0x1c0a51ec4990b05) (w 0x144c36c4a3f8cf6 0x290e36d887e9483 0x291630080d30c1d 0x14b2523c3ad0e0d)) (q (w 0x10942964a498a26 0x293615f86a89497 0x2812527c0f90a95 0xc3c4314a518c02) (w 0x152a529c0bf0196 0x7b41834a558a26 0x2966525886e94af 0x1b6252dc12f10b5))))))) (q (q (q (q (q (q (w 0xe141b94a5d85c6 0x29860af85dc94bf 0x176a531c1ed0605 0x32c1834a6589de) (w 0xd94072836a94cf 0xf5e1eb85dc94d3 0x1962535c2e30605 0xdf44334a6d8d3e)) (q (w 0x29c628d8a4e94df 0xc7a539c1ed10bd 0x10543064a7581de 0x29e60ef861094ef) (w 0x29ee28d85af0a95 0x222a53ec3bd0e0d 0x182436c4a7f9486 0x2a0e3aa80829503))) (q (q (w 0x1c12522ca451105 0x19e43824a858762 0x2a2633c8658950f 0xdf2539ca73060d) (w 0x20840808a8b8176 0xeb43824101810a 0x2a3e212845a951b 0x196a548c35b07dd)) (q (w 0x4740804a938cf2 0xedc433886b07de 0xeb405380a5077a 0x47650587048203) (w 0x2a56171832f063d 0x177254bc31310c5 0xeb453a4a9982c2 0x26660f689989537)))) (q (q (q (w 0x1ab254ec54708bd 0xb941814a9f857e 0x1f1e3e987c69543 0x2a8e015802f0a7d) (w 0x1d42552c40f0931 0xb9436c4aa78fa6 0x2aae30089329553 0x24024e4c03f1391)) (q (w 0xebc18e4aad884a 0x12c42854aaf85d6 0x23941c488f69563 0x2ad625c85489567) (w 0xf6a2d9c5b30bbe 0x24b447082bf0762 0x171c3834ab7916e 0x1bca55dc3c51573))) (q (q (w 0x153a54cc59f1532 0x131c0d68abd81f2 0xa5c1e28083138e 0x1f4c3a887070e06) (w 0x1d2c3e587710e8a 0xf3404883ca8e8b 0x1c403786728797 0x18543018428879b)) (q (w 0x1f4c3d24abf8c1e 0x20c553878c8f4b 0x1cc3384ac18582 0x198c32c466f8cde) (w 0x2b0e378891a8ce3 0x2b1638f85090d9d 0x11d2563c51b121d 0x263a564c41509c2))))) (q (q (q (q (w 0x157c0974acb848e 0x66a566c04d0382 0x712567c1b9029a 0x15ea568c18902d6) (w 0x2e41be49839306 0xdf456883ee95a7 0x2b5e12f837a95ab 0x20a56cc5b10e05)) (q (w 0x140c2fb495b92b6 0x2b762f683ee95b7 0x244a56fca351221 0x63c1be4ae18c62) (w 0xfba545ca8b020e 0x20ec5454ae38382 0x3e419d81169517 0x2b96021804d1136))) (q (q (w 0x1bba573c0f91135 0x2b4c00e4ae98b12 0x2bae131837a95a7 0x244a576c1db06f5) (w 0x256437f4aef8db6 0x24541f781bb15e3 0x1ffc3518a3f0e42 0x198c03a4af390e6)) (q (w 0x138413c82630d96 0x6740dd85df06f6 0x83c579891707de 0x91412181d70c42) (w 0x244436e85b50c62 0x21cc3ff804d159a 0x90a566caef1516 0x17cc572847b0c46)))) (q (q (q (w 0x2b541f7819d0be2 0x1b74318891910e6 0xfba2f9caef159a 0x111c4894acd833a) (w 0x2b4c215848b0826 0x1d418681f504c6 0x1ffc05c816d01da 0xb44165883b10e6)) (q (w 0x2b4e2f9837b06fa 0x7fa56ac04d024d 0x10ec3124af383b2 0x16d433c8af58a9e) (w 0x20a57bc91115be 0x1f4c35487510d02 0x2bdc2ea81b10ed6 0x10c5728115018e))) (q (q (w 0xf143188af30482 0xc8414982030dba 0x2b5444d80f9063e 0xc3c46482e3065e) (w 0x21c441c87ff15a6 0x2bbc48c8a8b07a6 0x245c1f682d10562 0xfb62f9837b05ae)) (q (w 0x3b605c816d01d9 0x17ce33c870115e9 0x1baa545c1c107e5 0xfc2569c6390ac6) (w 0x1b4c5064ae587da 0x1832506c54b0a9e 0x188c23b841503a2 0x1e7c55f81df0482)))))) (q (q (q (q (q (w 0x3ec04187530faa 0x13842768a0d01fa 0x1aa435686810d06 0x2a2c48889130b6a) (w 0xac416b891715c2 0x1ff441c804d15ca 0x7461f6845310e2 0x293a3cfc7d50f3d)) (q (w 0x1e041044a8b8dae 0xc7c3aa82ed0fa2 0x171c38080830646 0x10ec11686248eab) (w 0x1a0c3aa854f141a 0x19e427084bd0dba 0x21c441c86a90d5a 0xb5c48b82b10432))) (q (q (w 0x2bbc48c833b07e2 0xfb40e8889b01f2 0x9741bd41d195c2 0x1e06144831c87db) (w 0x1f443d04a0d8516 0x1844b4878e8f43 0x17ca570c2c112d3 0x4d40044ae58c62)) (q (w 0x2bd60df83f4826b 0x6c2572cae51225 0x12c08a8117018e 0x1f2c3e987710e7e) (w 0x171404187570ea2 0x2b943814af78b6a 0x21c41e183c515ee 0xc8410188390ffa)))) (q (q (q (w 0x114c19380f9063e 0x2324171821907a6 0x7441ad889b069e 0x260e4c1890e83a3) (w 0x1aa4378839f0581 0x1b2425886ce95cb 0x2be62f786d095ef 0x183257dc589121d)) (q (w 0x153c2a584570da6 0x3e419d81170eaa 0x16f428d854888af 0x1aa413982c095fb) (w 0x1d443e9878d0de2 0x1c0c1e185c50106 0x1f143a64aff8e0a 0x13ac4b4474d80c2))) (q (q (w 0x1a9c57283a1073e 0xe7c03049698de2 0x1ab418684eb1192 0x7041f782b10462) (w 0x1dc40d884571136 0x1d5c3ea87cb0e8e 0x1a0c34080830ea6 0x86443887fd1072)) (q (w 0x5a455d85d507a6 0x74447f86f10dde 0x260a572caef1232 0x2b9438185ad0b7a) (w 0x1bb4390837d06f6 0x1a8c41d88730ffe 0xac4356498395de 0x177c572c19d07de))))) (q (q (q (q (w 0x74447f84ef0b6a 0x1c5c581c9111603 0xc824c1c9831236 0x1d541018a4f0dae) (w 0x14407c833b0486 0x20e443987ff1136 0x2b8c10c883b10e2 0x1a0c577891903a2)) (q (w 0x115430a47558d02 0x16f428d82750a92 0x5a427585a500c2 0x1ff437886ad0dde) (w 0x1ef43aa82b110e2 0x20c3a987d50e8e 0x175438b891b1576 0x20e434186811606))) (q (q (w 0x74447f898310e2 0x177c1588acc88ab 0x244427785b50d56 0x246c55d8afe8eab) (w 0x20e422a87550e2e 0x23fc1e9821910e2 0xe84182445583a2 0xf0c4b440c7818e)) (q (w 0x25bc1be47558e0a 0x245428d890f0dfe 0x2b7c2da867b149e 0x21cc3ff89110e42) (w 0x6c422b496f8d46 0x20c3ab87cb0ee2 0x86443888390d02 0x25a44c1c3c50786)))) (q (q (q (w 0x175438b891b018e 0x3e418f83c312de 0xd3c44d88c905c6 0x1ff422a832706b6) (w 0x23fc1e9821910e2 0x1156577891903a2 0xf144b4c5bb0e0d 0xa5c14a831c92df)) (q (w 0xe7c2ce8060959b 0x2b7e37886ef0742 0x167c571c3a10de5 0x1f543a38ade95ff) (w 0x271c3a3c0830ea6 0x25bc43887fd1072 0x1d4e171832f159a 0x2c0e30786010d11))) (q (q (w 0x1843e282750f9a 0x20c27486f10eb2 0x27540ce89c70bbe 0x1d1451a896f0ffa) (w 0x20e42da8a9907a6 0x24444db83c310e2 0x246c0e888ff0e3e 0x2c1622a89170e2a)) (q (w 0x1d145828adf1191 0x1ff441c85b51532 0x1c7c48883d310e2 0x115448b87151236) (w 0x1d1613d826288ab 0x20a56fc4870cb1 0x27bc48b4aa7954e 0x2c0622a8b01160b)))))))) (q (q (q (q (q (q (q (w 0x21c441c868308ad 0x25c44d86a9096e 0xb2c0ce81b90382 0x21cc1f883f30562) (w 0x74447f82191076 0x2444577891908aa 0x59c37944579602 0x2c1e15886a89603)) (q (w 0x115e22a84571609 0x1a04341896f0e8d 0x3e44c1831e960b 0x1ff441c80c7160a) (w 0xb8c19383d310e2 0xd6c44d834f1192 0x24640e888ff08ae 0x1bec48d498395de))) (q (q (w 0x260e22a8983160b 0x1be2584c25706f5 0x9c41814b0b92b2 0x1e341608b0d84e6) (w 0x139404187510fa6 0xb8c35486a7141a 0x20e451f8705030a 0x2c1c1fa475190e2)) (q (w 0x1d4448a8b0b037e 0x1d5448d8a251222 0x1ff443987ff1306 0x11541e9821910e2) (w 0x115c1a788c9064e 0x1d20e8c1d111fe 0x259a3a8c6630cca 0x140403a809704f6)))) (q (q (q (w 0x18ac3678af70d92 0x6fc0dc87559226 0xfd40ce87531222 0x246441d88730ffe) (w 0xd3c464845515de 0x74448b82d708ae 0x115e22a8b050cf2 0x20ec439898d1225)) (q (w 0xfd40df81b90eaa 0x115441d88730ffe 0xb5c22b8a351222 0xdf20e8c1d1122e) (w 0x1a143a344558326 0x1d1e0b583f288af 0x4c23a9c5bd121d 0xcb44ba4755809a))) (q (q (w 0x124c34a865892cf 0x2bbe25286a69307 0x2c1636484d10da1 0x2c1e26e84cf0d9d) (w 0x1be2585c1bb07f1 0x7042b34b0f8cc2 0x15ea588c5fb0bea 0x19ec48789150926)) (q (w 0x1c1c38285ad0b7a 0xf1c1e48097075a 0x245c0e8883b10e6 0x2c5633d87049627) (w 0x2c4c38f89d31221 0x1340974b1783a2 0x14044db89109633 0x26343158b170d9e))))) (q (q (q (q (w 0xf2404b83ad1226 0x74441d8873078e 0x183a0e8cb1305ae 0x263636a82ed03e2) (w 0x2c4e0fa81f904c5 0x2a92500c02f1401 0xac0764aa58956 0x2b460528ad081db)) (q (w 0x7ea0fec02d03f9 0xb40ff41fb805a 0x10e6017843883ff 0x10da219c02f0865) (w 0xfc10b4437805e 0x71e05281c6842f 0xb72100c02d0401 0xf408342dd814e))) (q (q (w 0x84e01f8212820f 0x40a10ac03f0429 0xf40824103807a 0x71605281c4820b) (w 0x142135c26b050d 0xec02740518076 0x72605281c8809f 0xb820e1c0a50385)) (q (w 0x29c16f4287814e 0xb6605382d885bf 0x3aa16dc0a705b5 0xac07440eb8056) (w 0xb86054850c81d3 0x142a286c0a90a1d 0x2a4288450b8152 0x14e01d80528a1f)))) (q (q (q (w 0x113a21ac02f0869 0x104226444f8082 0x11460208450889b 0xc32288c0a91561) (w 0x9e45794ab186a6 0x33e01180ce95e7 0x13ca025c0210095 0x28427a44f38142)) (q (w 0x11e010804689eb 0x13c2024c0210091 0x9c21444f18142 0x110e01c84428853) (w 0x7c2104c0370411 0x27c16041f1804a 0x34601180d08583 0x6c20d7c09d035d))) (q (q (w 0x2740d641b1813a 0xb1e04f82c6835b 0xb12161c09f0585 0xd8456942c5813e) (w 0x1cc6398800895a7 0x2239ac7350011 0x1cec00447378e6e 0x1cee3a580608013)) (q (w 0x1823a4c74900c1 0x1d5c04140618e9e 0x20e3ac80828e97 0x1d7a3a7c7d30f09) (w 0x1f543bb47578faa 0x1d7e3ea87868eb3 0x1ef23bbc7d50f5d 0x1f443a147858faa)))))) (q (q (q (q (q (w 0x1d863e887608e87 0x1cc23bcc7d10ef1 0x1f2c39a47318fa2 0x1cee3e5873a8e6b) (w 0x1dca3a5c7cb0e95 0x1f143d847738f8a 0x1cde3e287368f0f 0x22041c7c50105)) (q (w 0x1e6c03040098f36 0xf601e801c80c3 0x72047c08f0039 0xc400e479b8fb2) (w 0xee01d801c8063 0x7201fc03f0039 0x22c00e40418082 0x236046801c8117))) (q (q (w 0x723d7c81f0039 0x20fc00e47b19042 0x1f16417801c8f7b 0x723e5c8290039) (w 0x209400e47d1908e 0x1f56416801c8fa7 0x723ecc8370039 0x214c00e481f9096)) (q (w 0x2096421801c9043 0x72414c8570039 0x20ec00e482d9066 0x76427801c905f) (w 0x25a008c011012d 0x5404b40138026 0x25e3ee8096802b 0x11a025c0330095)))) (q (q (q (w 0xcc02440478066 0x12e04d804a8093 0x122023c09b008d 0xa402840498136) (w 0x13e014804e80a3 0x2bca029c02900a5 0x7c3cd47dd805a 0xc63ed80308f37)) (q (w 0x1eba01dc0290075 0x1f8c3d847af8fc2 0x25e3f180968f63 0x1f123dec8030f79) (w 0x1fac3e547c58fe6 0x1f4640587d08f97 0x1f523e9c7e70fa5 0x1fec3ec47d58fde))) (q (q (w 0x1f8e407881e8fb3 0x2092401c8171041 0x206c414480f900e 0x207e3fb882c9037) (w 0x72410c7ff105d 0xb8c4c6401d9026 0x196413d865e904b 0x20b624a84129053)) (q (w 0x20be172833d14c5 0x125424684330a6d 0x20de0f6899a9067 0x20ee32c88290ced) (w 0x5422a2c5450641 0x10bc41d483f80e2 0x9dc32d4843881e 0x212e16d827f108f))))) (q (q (q (q (w 0x14a427c0f91139 0x22c2e840538146 0x24c2e64853811e 0x2442e845cd8b9e) (w 0x215e26e869f0b9f 0x23624c6c1870fc5 0x2aac306499b93ba 0x22404285d094c7)) (q (w 0x2c5e0c9815095e7 0x4124cdca7d1335 0x13542094b1b832e 0x20a41304b1d89b2) (w 0x2c7e04a84d50cbe 0x196a590c7510cb1 0x23a2591c25f0ea2 0xaac0ee4b2594fa))) (q (q (w 0x6340e24b27854e 0xd3402282289653 0xcec19c88909657 0x2cbe073830e965b) (w 0x2cc627684e712d9 0x2cce26784d908f5 0x247259ac2eb0639 0x20ba59bc5b50b7a)) (q (w 0xcbc455482f870a 0x1d5c0674b398672 0x2cf63b3894c9677 0x14b259fc0cb14ad) (w 0x2d0e2cb8b41884e 0x12fc22180090f55 0x1cec3b840098072 0x1b6c45c44bf835a)))) (q (q (q (w 0x2d1e3028008968b 0x4da5a4c41f0885 0x2cdc3834b3d967a 0x4400987bc9697) (w 0x1b6243bc877002a 0x2742ef4b4d8c02 0x2cc2bb4b4f8142 0x2d4e277845e96a3)) (q (w 0x1d225aac6db1271 0x20bc4784b578ec2 0x2d6e28d86d896b3 0x2d761e083bf12d9) (w 0x22d45afc1ed0c1d 0x2d8e15a86aa96c3 0xc7a5b2c6070499 0xd7c3754b67877a))) (q (q (w 0xafc19e83da96d3 0x2db62c2852e96d7 0x2dbe49d84ef120d 0xe2c5b8c1e90605) (w 0x2dd615f83da96e7 0x2dde45f8b6b1281 0x161c274c4e90bb5 0x181c29086d896f3)) (q (w 0x21f4422896c96f7 0x2df61e0870690fb 0x1cc25bfc3b10e0d 0x2dec36c85238a46) (w 0x2e0e5bf88c49703 0x2e1628b851912c9 0x18425c3c6d30c1d 0x14a618386d30a52))))))) (q (q (q (q (q (q (w 0xd0c5b9c2e516e5 0x166c2cb896a9713 0x2e3633d89569717 0x270a5c7c6870e09) (w 0x135455249c38cf2 0x26e614889b89723 0x18525c9c1ed1541 0x105430a4b9583da)) (q (w 0x2e660228460972f 0xfa5cdc045044d 0xc125cec0150022 0xb941c68b9f819a) (w 0x2e8e12a865a9743 0x2e9647b867b11f1 0x202a5d3c4250c29 0x27142ed480b8db6))) (q (q (w 0x145c20d852c9753 0x1464062852e8837 0x2e2c21385329757 0x2eb6553894d1432) (w 0x2a0c09c829106ed 0x2ebe39a87310ed2 0x88a201c4030db1 0x14b25d8c28d052a)) (q (w 0x24f24f9c42513e6 0x27c1144bb38c02 0x1d0c0244bb58136 0x2ee62128530976f) (w 0x4d25ddc1db04c1 0x24aa28bc5170a32 0x2eba5dec92d0cf6 0x171c36c86050c06)))) (q (q (q (w 0x14c25d7c4c90a26 0x24c25dfca3b094e 0x29525e0c9e70df6 0x18144ca4bc38b6a) (w 0x18441788972932b 0x4d24b9c9950db2 0x3240618a190836 0x106c28b852e8837)) (q (w 0x106e553894d1716 0x2f16468867b11a5 0x2ea25e3c60111a1 0x131c2a44ba98b72) (w 0x26d62e289b49793 0x2e4a323c6470499 0xe3c3784bcb8686 0x17725e0cbc1179b))) (q (q (w 0x6b42ef4bcf82ee 0x152a5e8c5b9138a 0x25aa5e9c51f0166 0x7844b04bd596e6) (w 0x8c010872a97af 0x167425f85de8e57 0x2f662dc8ba9138a 0x25340d684e30bbd)) (q (w 0x2f644a644e38eda 0x147c2a54bd992d6 0x16742744bdb815a 0x2d5e5ab80d089d3) (w 0x1f2a5eec0131005 0x1cec3e04bdf8026 0x2cc09c4be18b4a 0x166457d40b382f6))))) (q (q (q (q (w 0x5400987d482f7 0x118257dc8630022 0x6ac1ee4be38842 0x12a42854be58712) (w 0x2fa61c886f097cf 0x2f045f5c9e71199 0x2d9e1758b669783 0x2fb64e284c708bd)) (q (w 0x2fbe1e083bf1299 0x287a5b1c68316c5 0x8921c6c2e5071a 0xdda50fc24d03a6) (w 0x1d7c1264bf1849a 0x1c043534bf3929a 0x2fde4ca86d897eb 0x2fbc5fa84a512d5))) (q (q (w 0x3140bf89b897f3 0xb94182837306e2 0x21457884989373 0x54420784ab0126) (w 0x15f42bd816d0172 0x2bc655185370a76 0xe40198b531069 0x5b405c80e896a7)) (q (w 0xdc0f6822497f7 0x1145f64bfd8066 0x2ffe3a5877097db 0x64c2c04c01835a) (w 0x301624185769807 0x301e2b884a10aed 0x1b62604c4eb0d4d 0x8143af813516ca)))) (q (q (q (w 0xddc4a680fb0a86 0x255c566831f063a 0x171c2e28b89077a 0x21e4402884105ca) (w 0x15f409988b70686 0x24bc53e8b370b5a 0x58c2ef4b6593ce 0x28ea605c4ef14ca)) (q (w 0x15ea606c59b019a 0x2c5c2c04c039806 0x30460578376981f 0x2f525b5c38516d5) (w 0x266a5eac341071a 0xec45b54c1386da 0x1026204844296d7 0x152260ac5170db1))) (q (q (w 0x30042ef4c178a26 0x2845984c19969e 0x307615d86a89837 0x1ab260fc51d0a91) (w 0xcf455b4c218582 0x1c4438688f3070a 0x20da55bc8b706da 0x24c445b88378656)) (q (w 0x279c5e08b65156e 0x2d965ff81ae956f 0x2f0630187a10851 0x307a5ffc0bf0a7d) (w 0xe145c94c23887a 0x309628a852c9727 0x14fa5e5c38f1795 0x2afa613c57d17f6)))))) (q (q (q (q (q (w 0x30a63cf896b03d6 0x103c615c4ab0865 0x2faa617c537185b 0x6ac1ef4ab7956e) (w 0xa541134beb868e 0x13a450c4c31851a 0xaec3564c339532 0x30de1c986f2986b)) (q (w 0x16743774c398b3e 0x2fa461c8a191877 0x30fe3418704987b 0xc1c30780c11329) (w 0xe145bb4c4183da 0x31044a64b7791f6 0x215417285c71883 0x310e1a18819111a))) (q (q (w 0x89409c81d517e1 0x2efc1728301018a 0x2e844dc86d912d6 0x2e241a182e50a26) (w 0x2efe4a6875f0ece 0x4cc0f68a1f06ed 0x1d0c3af80490afa 0x16f4541894d124e)) (q (w 0x16b422982e50b8e 0x2e241a1888d10aa 0x1c1433d86831886 0x250c50fc3bd1376) (w 0x23e25f8c717128a 0x2e4e4a083431726 0x23bc621c55115e1 0x16f45fc88f1142e)))) (q (q (q (w 0x1fd42d6836d0b8a 0xe341d8883110d2 0xd041d888fb1712 0x2cfc41788ee942f) (w 0xb941b68b591886 0xe145ba4b898682 0x21a44188c4096eb 0x1a0c5c485c316ea)) (q (w 0xb944cf89bb0e0a 0x2e4c50b83410b5a 0x2a0c5db8bbe942f 0x2dd4434883111de) (w 0x310c172899f16ee 0xdb433d868316b2 0x285c1de85ad08a6 0x16f42e285c71726))) (q (q (w 0x23ea50bc3bd0e0a 0x285c5acc343067a 0x2adc53e8bf10e46 0x1c046048b5c942f) (w 0x13ac54e811696ef 0x25343b88bd50362 0x2ddc38286830e96 0x1145b985c70b8a)) (q (w 0x131422f4b89871a 0x1dc40d84b93938a 0x21542ea8b88976f 0x2efe1a18819111a) (w 0x17dc249848d05c1 0x2e525eac5550af6 0x246c5d0896b0842 0x1a0c49f894d17aa))))) (q (q (q (q (w 0x249c1de87050cf6 0x21542e385c50b7a 0x250c4868819111a 0x7042d6834316e6) (w 0x243453e8bbf1152 0x1c5c4a28943177f 0xec45ba4bd587a6 0x9345bd813897e3)) (q (w 0x253409a87890ed2 0x56414880830e96 0x1c140f0817f015e 0xc141b983711376) (w 0xec41c28b73143a 0x2134408888511f2 0x4e65ac82e51282 0x23b40228b9316ed))) (q (q (w 0xa461d888691062 0x21a44188b8911d9 0x267c1c6829116ea 0x2d6417285d516e6) (w 0x155457842918272 0x14c40628bae871b 0x144c5d0896b0842 0x2534478838d11de)) (q (w 0x16b41b685c70b7a 0x20c443482e5133e 0x10842c6852c871b 0x225c341838c95e3) (w 0x2dd44dd870511da 0x4e41488b73077a 0x1c8c09ccb591826 0xa4655b8a1717aa)))) (q (q (q (w 0x2e521c6c415030d 0x1843dc4a17884e 0xa241624b7589e2 0x250a144c229044a) (w 0xd42a642c58df6 0x1bec50f4b778072 0x287c37d8944943f 0x287e1488a7d058a)) (q (w 0x2dee4a18bf111f9 0x2e2605280a90bfd 0xac01785410ffd 0x2ebe210845a9727) (w 0x30fa5eac1ed1769 0x27c35543bf877e 0x19ec3534bf18142 0x2e8450b896a97f3))) (q (q (w 0x2efc4a24a1796e6 0x2adc1e982c50df6 0x2dea148ca1f0522 0x287c1488b590272) (w 0x1bec4604139956e 0xb163da84f08523 0x230455b87170521 0x5fc5f942918272)) (q (w 0xdc41b981e703de 0x19ec1c282e5143a 0x1c1c1df87051376 0x22f414888af0762) (w 0x4e442e8827117e 0x5fe51f89328273 0xb82148c1ed1471 0xdce2fc85ff099e))))))))) (q (q (q (q (q (q (q (q (w 0x287620884d30899 0x287e4a18b6b11f9 0x25ca5acc6db1269 0x1c7437d497381e2) (w 0x2e840d889f896d7 0x1d2c3b880cb0682 0x24342e385c5077e 0x154c2ae88a91236)) (q (w 0x223442a85d50ac2 0x285c61f894c93f3 0xc1c05f853b1236 0x2064446885505ca) (w 0x2fdc4a6488d83da 0xef4195888c942f 0x17142e383d313f2 0x1bea446cb6b1286))) (q (q (w 0x132c17049f98e1e 0x22344fc8a1e96e7 0x223609c8ab714fa 0x17e250fc5131165) (w 0x22345a24b7b8382 0x16545ae41398272 0x27c356488d8b26 0x20dc09c4b458142)) (q (w 0x2efe221854c906f 0x2fce0e6826d0499 0x1bea09ccbcd0271 0xb543664c138e26) (w 0x310e28a85709883 0x1c0a622c51b1699 0x11844364c478b82 0x14da624c0a10136)))) (q (q (q (w 0xbc2a04c4b882a 0x70409845418056 0x4c00a803c989b 0x147421e854c989f) (w 0xc7c149832098a3 0x31560c2894c98a7 0xd441864c57898a 0xe44b58c5698b3)) (q (w 0x181417386d898b7 0x317e1cf86f098bb 0x21ec0098011101d 0x318e24f842898c3) (w 0x1602632c18d0385 0x20ce29d8bfb1066 0x2dd2633c6d50605 0x1bbc1ce839b094a))) (q (q (w 0xed45534b758de2 0x1eda634c31f18a6 0x1d12614c4f11852 0x31ae1be8381054a) (w 0x17fa636c1890bed 0x10342284c6f8a12 0x31ce284847a98e3 0xdf263ac0cb0a61)) (q (w 0x18cc23e4c77875a 0x1c4037867498f3 0x31f6072830e98f7 0x160263fc1ef1471) (w 0x144c5274c8189aa 0x109c20f89609907 0x321e2de89dc990b 0x2592644c6d30a61))))) (q (q (q (q (w 0x912645c6030c0a 0x3236014802d05ae 0x7b4647c52b060d 0x182c2984c91972a) (w 0x2e1464ac6d91927 0x32c50c830703ce 0xd6c3ea87d318be 0x3400f800b069e)) (q (w 0xc9c3f087db001e 0x2a8e5518820992f 0x3c006800b0b32 0x326e12e865a9933) (w 0x32761e18acd0e09 0xe541814c9f929a 0x19541bf4ca183de 0x329638b86fa9947))) (q (q (w 0x17e42fd855f16e5 0xb2c1574b738382 0x316c2a64ca7841e 0x3e4527831f18a6) (w 0x32a63f0801f0a26 0x25324d9c5c51365 0x2b343544cab878a 0x16e43814cad856e)) (q (w 0x28ea658c681195f 0x28ea659c16902ca 0x32cc1ee816302be 0x128c2528a48996b) (w 0x32e64ca877c996f 0x32ee1ef816107b5 0xa40e0855f0251 0x17143844cbd8056)))) (q (q (q (w 0xd145034cbf8d02 0x25a61e089689983 0xc4a661c6310fb1 0xe8a662c02b005a) (w 0x152a663c73b0f2e 0x16dc5e74cc981fa 0x332e1f285f8979f 0x3132666c3ff0901)) (q (w 0x2082626c02b0052 0x16843774ccf8a82 0x334e66287ee99a3 0x33561de82eb12e9) (w 0x305266bc6db0fa1 0x2b34078894d132a 0xc7c18e81cb0306 0xc1c53e87051376))) (q (q (w 0xbac3f087db003e 0x1f54065833b077a 0x3c006800b1006 0x340058aa3198a) (w 0x15545c94c15801e 0x2c007800d1042 0x2e4c4db88069727 0x2e9c3fd4b93877a)) (q (w 0x7b418f80ef197a 0x279c40383bd05d6 0x33143ea832f1726 0x3c60a87e71006) (w 0x49a5c9c00b001a 0x2e4c3f5835b14ea 0x1f9c4f388070382 0x33143ea8c15065e)))))) (q (q (q (q (q (w 0xbac1de880b1006 0x3c006800b0fe6 0x41a3f5c02b0052 0x7041f981270792) (w 0xac014800b0e2e 0x63c08347f38fd6 0x3bc18f83ad06fa 0x1fac19782e30016)) (q (w 0x27be38a89ee94eb 0x8ec31583c7042d 0xb416b8c8d13de 0x27be3f58029001a) (w 0x1fec28789cd09bd 0x124c31886950c3a 0xa8c1318097042e 0xeb41be837b02a6))) (q (q (w 0x8ec1228203063a 0x1a4014806d005a 0x7440387eb00d6 0x3c006800b13de) (w 0x1f64224847680d3 0x85c35684e109de 0x3c006800b045e 0x1ae158802f0052)) (q (w 0x1f44318821d0ff5 0xb2c04b806b0482 0x6740da80690562 0xa40168a75024e) (w 0x201c19782e30056 0xd6c4f7801d0fe6 0x1a6007800d0016 0xea4035c73b0f2d)))) (q (q (q (w 0x14c40b484a700db 0x32c3f0801f142a 0x1fce652881a8c3b 0x2736005800d001e) (w 0xf0c5068acd0531 0x2e1455381cb039a 0xa663f087db003e 0x178408c84ef0095)) (q (w 0x12c0d383a88097 0x2ea414c873f0f26 0x1b214cc96f04ea 0x187414c859b0b2e) (w 0x32c503830704ea 0xcbc17187e1003e 0xeb4099837c80db 0xa662d887070ae2))) (q (q (w 0x201c036853f1041 0xf4c017802b139a 0x2c006800f06da 0x1b44ff881280db) (w 0x2c40d80690fa6 0x8643f5800f001a 0xc7c6298caa80d3 0x187631587d080db)) (q (w 0x17ca4e6c6ef00d1 0x201a4f7c3210406 0xe7c6544a159932 0x1ffc50385a10b46) (w 0x2c2af85510fa6 0xcbc171800f001a 0x144c29c8820940f 0xac007800d0016))))) (q (q (q (q (w 0x32f43f34a75805e 0x31325c9c0ef01f2 0x2e4c2a64c1586b6 0xa423c843b14ea) (w 0x18c43e8402f805e 0x2c50a8a07005e 0x25b2017c00f001a 0x6141e184e509d6)) (q (w 0x7c38187050d4e 0x116a503c7e10fb6 0xc7a53ac423094a 0x308207ac3c501ea) (w 0x2a9c4b5878d094a 0x281c3408acd129a 0x1f843ed801f18be 0xb8c19780f5018e))) (q (q (w 0x79c5c28530940f 0x32c18384251432 0x1f843ed801f0b42 0x31c62f8ccf1727) (w 0x340058c150fa6 0x1fec19782e3001e 0x187411f4c15805e 0xc84409820305ae)) (q (w 0x15543e980f9140e 0x3c006800b005a 0x86417183d30052 0x187601787fb065e) (w 0x49c4e280ef00d9 0x1f9c02381c108c2 0x325c4b58b930e82 0x1ffc2d085a3084a)))) (q (q (q (w 0xa400f8c5f0c3a 0xb8c3f087db0056 0xcbc01787fb0432 0xbe4e68069182a) (w 0x259407880c10169 0x7c36c8c5d0c06 0x2852036c2e30fb6 0xbe03489cd005e)) (q (w 0x155404b818f0251 0x201c25b825d0382 0x2f644a6837b06fa 0x2b418f8c53075a) (w 0x129c3f1896512d6 0x180430286031042 0x2c5af8c91172a 0xa4007800d003e))) (q (q (w 0xf4c3f087db0056 0xc0c1d0830718be 0x1f9c19781ed05c6 0x129c37740698dde) (w 0x60c3834097972a 0x204e1e2861d863e 0x4dc03686d316bd 0x1d9440980690182)) (q (w 0xc0c1d080971432 0x1f8400f8c5f060e 0x7b419782e306da 0x1c0c261857680d3) (w 0x25940628aa280db 0xc1c5af86050c06 0xcbc17187db003e 0x2c006800f03da))))))) (q (q (q (q (q (q (w 0x271422c84f0939b 0x1c5c587801d0d5a 0x3c006800b0baa 0x1240658428940f) (w 0x16a23cec79d0e7e 0x6b42f085df0b62 0x1e74595842508b2 0x1f8c4098a07100e)) (q (w 0x2d7c5ca8c7f0c06 0xea402f82730452 0xf4c183830302ca 0x206c0f6832f05c6) (w 0x1dac005800d001e 0x27343dd87b50f26 0x13c2034c36d00d2 0x1a14553479d938a))) (q (q (w 0x281e0f4896a939b 0x2c01780690f95 0xbe3f5800f001a 0x1fba034c67b131d) (w 0xac016802f0626 0xbe0658998805b 0xb6016880b102d 0x1fae38d86330dd5)) (q (w 0x293a3f7c5b51905 0x25d2405c51b0b5e 0xca41718817876e 0x285601687f71333) (w 0x1502551c41f0e61 0x150650a87e70aaa 0x6541d7837d0f89 0x3bc083818f063e)))) (q (q (q (w 0xca4007800d0016 0x2e4e171802d0fee 0x4a40ce83b707b9 0x2c40d83991726) (w 0xac014800f001a 0x1fdc1948a150fce 0xedc3fb4c15805a 0x32e44b54c4d805a)) (q (w 0x1c4c00e8cbf129a 0x3400f800b0df6 0x31343f087db001e 0xe5407d80fd141a) (w 0xf7418f8cb507be 0xb43fb8329189a 0x6742a087ff05c6 0x364d182088017))) (q (q (w 0x30540058b930251 0x28543f3802b0052 0x25ac65b8be28017 0x171421f8548801f) (w 0x129450380468053 0x10f4524845b08ba 0xae3f0801f082e 0x7840f28047001d)) (q (w 0x1f6c00f802b026a 0xc1418180c50fc2 0x14c41808614801f 0x3c1ca896b0842) (w 0x3e28987e1003e 0xc0a015c397173d 0x1d2409a839503ca 0x3ec22d8421082e))))) (q (q (q (q (w 0x10fc2a4854d0976 0x3c39f8743154e 0x144c3f087db003e 0x2c2af802b0ff6) (w 0x15043ff8a150fce 0xb43fb832905c6 0x7860f48bd6803f 0x10fc2a484bb151d)) (q (w 0x1f843ed801f129a 0x2c2af87fb0a26 0x15043ff8a150fce 0xca41da861c803f) (w 0x1d0c00741e585c6 0xf7c0d7876d0ede 0x79400f83b3141a 0x2c2af87fb0056))) (q (q (w 0xb8c01687f70652 0x1ffc2ea8a150fce 0xab41e7400b8a82 0x7e13883da801f) (w 0x2dc21cbc3950606 0x81c18e443d872a 0xb44ef87f688b7 0x14ba005c00b100e)) (q (w 0x334a016c5150b1e 0x3e4191400b8016 0x10946448a048a83 0x13d625c84f48c3b) (w 0x146617785190db1 0x1c1a20bc4170a61 0x19620bcc17702f2 0x15323edc57b09ba)))) (q (q (q (w 0x166452447e18a26 0x1fde2de87068fcf 0x1b1a3fdc3bb12d9 0x16f42a547ff8a02) (w 0x281e2708476900f 0x106620c86030c21 0x7b452b86d5132d 0x201e28d8806942b)) (q (w 0xfcc1f786c30e41 0x2e4e2c7852c96e3 0x1bca5cfc5c30e0d 0x2f8e1ce8bd78b2a) (w 0x87e08b821f07bd 0x305628d85af0a91 0x31361ca81ef0611 0x28fa359c6b30bf5))) (q (q (w 0xe6c3784c8d8b7a 0x2e6427a845c9923 0x1a5c64d4c97808a 0x32a631a86ea9933) (w 0x44a50ac0cb1429 0xb9c1834cab81f2 0x78c4b04cb983ce 0x13142a54cbd83d6)) (q (w 0x18a423b44c58a9a 0x1a2c3124cc58a12 0x334e2da85da999f 0xdf43fb81470f79) (w 0x1f8c4ac83cf076e 0x22c04687b10cf6 0x1c2266cc00b103e 0x9aa66dc5c70776)))))) (q (q (q (q (q (w 0x18044c7860f039a 0x25ac0ab89590fc6 0x336c041894d0f12 0x13ac27282b7057a) (w 0xdb466c86a70d52 0x1ec401887af0f36 0x822272c00b103e 0x2cd41bb81d383a6)) (q (w 0x86409982eb066a 0x18943c186430afa 0x171c3de87d10106 0x26ec3fb86790b5a) (w 0xec454283bf0e0e 0xc43d784e50f8a 0x207c36f803f0082 0x1396005801d08a6))) (q (q (w 0x2343a28a0f0e09 0x330c1214cdd8016 0x18541f584250fa2 0x7ec41086fb06fa) (w 0xc34597816d03be 0x2c01f803b061e 0x1bec1f3837c87d7 0xd3c0fd831302da)) (q (w 0x279c3e243eb87d6 0x329440783eb1987 0x1c3c5f5880e87d7 0x1f4c3e582bf0df6) (w 0x2fae00e835906ae 0x7ec121862f0fa1 0xb741db8beb061a 0x23401d83eb103e)))) (q (q (q (w 0x1ec44ac86610cd2 0xc4a16ec00b007e 0x16b40fd857d128e 0x1ef43ec899b0c62) (w 0x18943fb84e519b2 0x19a401f80410fa2 0x741e986790cce 0x2c16e88030cc2)) (q (w 0xfac40f89e3076e 0x2c33487b112b2 0x9ac1798b8085bb 0x1ecc3c481350902) (w 0x1d6c041894d1506 0x73425183ff051e 0x1834324898f0d52 0x61435389c50c1e))) (q (q (w 0x1e6c3008a3f0e0a 0x1f8c33d80310f5e 0x12ec62a426b803a 0x13961978a6a87d7) (w 0x1d12317c5bd0e05 0x1f141bd86ff05ba 0x203c04683e713ce 0x2e0600586fb0e2e)) (q (w 0xb7466e867b0fc5 0xb741354beb8dfe 0x27fc5f5801c84d7 0x9ae4ff826a97d7) (w 0x9825c0cb810619 0x19e44ab4c5584f2 0x2e343f14cd98cb6 0x9ac5c08c5519b2))))) (q (q (q (q (w 0x740468beb0f8a 0x125a135c00b13fe 0x12cc2194b818956 0x2566005895897d7) (w 0x260203ac00b00e9 0x2c33549818016 0x1d4600587508cd7 0xfa020c00b0081)) (q (w 0x2c047403f8016 0xf6005803c811f 0x2c82045c00b0115 0x2c4294b218016) (w 0x236005808c90a7 0x2e72591c00b1645 0x2c6274b9d8016 0x307e1fe8c1e8017))) (q (q (w 0x2282627c2bd12d9 0x334a66cc31f01f2 0xc7266ec4ed0b2e 0x1f4a66fc2e30652) (w 0x216c00980150022 0x3206640857c99c3 0x338e28c82ed0e61 0x339601380250c29)) (q (w 0x339e284871f0bfd 0x33a628485510be9 0x15bc0be815d1679 0xbc436c415d8aee) (w 0x2cf60b5815282fb 0x13a290c5210a45 0x30fa291c35706b2 0x25c41bd4c3f8516)))) (q (q (q (w 0x16c42b949718502 0x131c22145738b12 0x33ae2da87030a92 0x6042a484c71405) (w 0xa5c2da8bc30a26 0x33be12f865c99db 0x30aa678c01901d5 0x1b5c2a2494b9296)) (q (w 0x30ae16b86c88a8b 0x33ce23d8c7108f9 0x33d630886d5060d 0x41a67bc0e50a75) (w 0x4c60978131016e 0x214193833b10b6 0x21ea67cc0a50146 0x2942d685b50bee))) (q (q (w 0xd6c4354cfb8152 0xc1c0f683b710be 0x4bc05f80e515f6 0x21c04280890252) (w 0x216a67ec0a50146 0x3bc3838cfd157a 0x33e42a4854f0dae 0x11f421d840d086e)) (q (w 0x2a4051806708f6 0x78c4a74cf999f6 0x1c0c30886830d02 0x2643ef86d30a3a) (w 0x7b467a4cfd903a 0x14c443980e515f6 0x21c042808919fa 0x32e409a4cfd817e)))))))) (q (q (q (q (q (q (q (w 0x1a04072894d15f6 0x144c38188730d06 0x307c23a843b0a92 0x3f407d8cfd082a) (w 0x3e442d8129017e 0x21c04287df0112 0x2a405280a30132 0x18c442f8cfb103a)) (q (w 0x3bc43f8629110e 0xc9c1a68a5a99fb 0x29405180ef19fa 0x21fc67c863110be) (w 0x18440f1813494b7 0x11d422184150f4e 0x1b4c28f851d0d02 0x153c2a587030876))) (q (q (w 0x18a442f888714b6 0x114c67d8cf90c62 0x207405480a30fbe 0x29dc29b4a5b90fe) (w 0x2954369887319f3 0x2fda67eccfb0a96 0x1f7c5fbc0fb0632 0xa467fc94d103a)) (q (w 0xa5c0c0881d0132 0x21bc67e87070e06 0x14e252dccfb14b6 0x29cc57d4d01817e) (w 0x4a41a8835b017e 0x277442d886b025e 0x296c36b831701f2 0x2140448cfb0e0e)))) (q (q (q (w 0x3bc05280a3010e 0x1a0c3844a5b99fa 0x53c2c04a738786 0x33f62c786ee99f7) (w 0x340e03280670ced 0x2c061d08b010611 0xe02682c5930ddd 0x97c3d84d07829e)) (q (w 0x25340e581349a13 0x34364ee886a9a17 0xadc5b24d0f8e2e 0x2641ed83dd196a) (w 0x11fc2bd4d11903a 0x219c1bd82470c9a 0x220c3828a85075a 0x1a040c08cfe9a27))) (q (q (w 0x26438187070d06 0x33fe289854b103a 0xcfc18081011a21 0x22418a812715f6) (w 0x2940518087010a 0x18540ef80bf0212 0x34441dc894c8203 0x1f7c0628301132a)) (q (w 0x15ea688c81d0132 0x344454b4d15892a 0x2fc0ef8101064e 0x281430e81090c2a) (w 0x222c4378567084a 0x32c54b41018a4a 0x338c3df4a97817e 0xedc65a89750b4e))))) (q (q (q (q (w 0x107c305881d0fbe 0x2a5c298852f084e 0xd2c28986ed03be 0x16f4080855f10b6) (w 0x175444385c70b8a 0x1c4c68785ad0bee 0x1c5c43580a50152 0x1efe37d870f1116)) (q (w 0x1efc30786d5102d 0x4042af885b0696 0x175444385c70b8a 0x1c4c68785ad0bee) (w 0x1c5c43580a50152 0x40637d870f1116 0x19544a383cf06f5 0x125421986ff0a7e))) (q (q (w 0x21cc2be85510af6 0x16f443b8a450202 0x214032808900ce 0x16b42fb8717010e) (w 0x29405486fb1a1e 0x12ec26486a680cf 0x1efe1cd83da8203 0x34224a3c0eb0625)) (q (w 0x220c32d8a45892a 0x2a5e3818a3f0cf2 0x276a684c067144d 0x25321a3c045068e) (w 0x207404c83b90776 0x2f262648bc893b7 0x1e74687cc3f0d55 0x1844b587b9129a)))) (q (q (q (w 0x344640e80990fbe 0x345e37882730d51 0x175438185c71a22 0x152a688c067111e) (w 0x1ab207bc0f70b8e 0x1e743788d1984e6 0x2534553896b0f6a 0x114c688868301ee)) (q (w 0x221c52d89b50ace 0x207404c87df0e3e 0x144c42d85250baa 0x223c68485a10b46) (w 0x1ce23cec6df00ce 0x1a0c687473980ce 0x25ac3dc894d09e2 0x207404c87df00c2))) (q (q (w 0x34461e187049a1f 0x13c43564d1b8d06 0x346c3ad87b91a3b 0x221c07b8d0f04e6) (w 0x207404c886b0e3e 0x3de07c84c50baa 0xc8c0cf821f0411 0x1e0c4b58c5b129a)) (q (w 0x286463482ed0e9a 0x87e04c881d0fbe 0x87c1d989a10645 0x114c39c80f70736) (w 0x13142d685f70ace 0x29407c8a4f0a9a 0x144c42d85250152 0x223c68485a10b46)))))) (q (q (q (q (q (w 0x21aa07bc6df00ce 0x216c07b834b0f3a 0x3ac372830e81ef 0xe24433837d029e) (w 0xf3c4cc88630de2 0x3dc445871d10d6 0x224684858f10ee 0x1494043808500c6)) (q (w 0x3de42d8067111e 0x29452785ad0bf5 0x216c28980f70152 0x87e1d68a8681ef) (w 0xc8a39cc2b7189d 0xeec55c479d866a 0x268652d888a90c7 0x10842964ab99486))) (q (q (w 0x324450c44218b42 0x19c44780990fbe 0xa3419a83de989f 0x1dc44ed81af0e0a) (w 0x324439d896b154e 0x207404c87df189e 0x26d443181090baa 0x19c4478a431116)) (q (w 0x1bca4edc0f70a26 0x316e1ce8c4f8b46 0x144c62d842113b5 0x3dc55c855f10de) (w 0x223a4edc067111e 0x2682684c06719a2 0x276c4358b890e3a 0x26842af8a589343)))) (q (q (q (w 0x282c3834a5981ee 0x29438f8b110b5a 0x157c29280a9014e 0x21ac07b89a10ac2) (w 0x9d45d349db93b6 0x25344b586f11713 0x1f7c55d8d0f9a36 0x347e4da881d0132)) (q (w 0x221a690c1810a95 0x29642d189db1a3e 0x223c2af886f1a12 0x144c07b89a100ce) (w 0xeb405383f481ef 0x2942fd85ad0e0e 0x17ec2d68d0d0152 0x340a4d0c0a9014a))) (q (q (w 0x276e4d0871f00ce 0x54252cc14f152d 0x196c52c8261002e 0x21c042806500c6) (w 0x28fc44187030cf2 0x221c2be857b13b6 0x21da4edc9a10e3e 0x21404489db14e2)) (q (w 0x155442d85e5010e 0x21ac38e888b14b6 0x276e07b88731342 0x302437881690b49) (w 0x346c4a687850dde 0x175440e80990e02 0x1c7c4438067111e 0x276c2de85c70b8a))))) (q (q (q (q (w 0x296607b89a110d6 0xc7c17682ef0269 0x1f7c07c833b18a2 0x1a0c4a68a97903a) (w 0x17142e38a590e0a 0x296c2aa885b13b6 0x3dc439881d0132 0x1c7c443871d1116)) (q (w 0x25aa4edc9a110d6 0x1c8a52cc5950b26 0x340e4d080671486 0x340a684cbff0609) (w 0x2532681c9db07a6 0x26ec54b8323052a 0xd2c1db8abb01f2 0x26452d855510b6))) (q (q (w 0x3dc43989db103a 0x268468187191116 0x344c522837a952f 0x25dc2bd8705075a) (w 0x16f443b89a10bca 0x2140448a5b0e06 0x26864ed8a97010e 0x17dc2d68a970e05)) (q (w 0x21cc4d0888b0aa6 0x2a605280a901ee 0x223c05489d910cd 0xf72033c9db00ce) (w 0x154452d40a982c6 0x3dc439806710de 0x277c43d406794fe 0x53c13040f780ce)))) (q (q (q (w 0x1ec604380650f62 0x1ec400b825f02a1 0x7fa3d8c08500c6 0x2686122824303ae) (w 0x1cce30087330c1d 0x1c1a3d8c4950f61 0x29162dd89db8776 0x15f252dc2730585)) (q (w 0x16b42d888770f62 0x21ec04380850112 0x103421b4a7f80ce 0x2cfe1718b3e952f) (w 0x259a681c01901d1 0x16d4527496785c6 0x21ec42d860d0da6 0x342c3074d0d80ce))) (q (q (w 0x147c2a286810342 0x2af438181130da6 0x307c19d8a4f14e6 0x2643ef85b501f2) (w 0x21ec521888b103a 0x10545ff8d0b80ce 0x21ac4ff88871a1a 0x31f25ffc85b01ee)) (q (w 0x21ac5ff8d0d86a2 0x26dc43d4bff81ee 0xfbc1d68d1380ce 0x21ac05380a506a2) (w 0x342c2984d1f81ee 0x294c0ef860f0da6 0x27fc1f38887061a 0x21cc07b886b0df6))))))) (q (q (q (q (q (q (w 0x294e68f885b17fe 0x1a0418f89731299 0x219c4ab83bd077e 0x1b4c36a837b12de) (w 0x77c0fd860f03b2 0x207404c80650fbe 0x221c1a78d1f10b6 0xfbc19383f50e2a)) (q (w 0x21cc05280a714a6 0x21ac033887b17fe 0x2fc685406581ee 0x19468f885b0626) (w 0xfd438a88870c2a 0x21ac05380a514a6 0x1a0420d497381ee 0x219c4ab8969077e))) (q (q (w 0xc4c07580b906fa 0x1944b981eb03c6 0x207404c80630fbe 0x1c544438d1f10b6) (w 0xfbc1a7885f07ea 0x3dc43580a714a6 0x21ec5ff8873014a 0x284c43d406380ce)) (q (w 0x196031888f00ce 0x11fc2b987b110ed 0x21ec04380850112 0x21fa20dc13300ce) (w 0x18c51345738d16 0x29f41d68a6e8f63 0x196c20d8a7f0e0e 0xef450d441b8cb2)))) (q (q (q (w 0x219e32a8d13075a 0x106c4338af30af5 0x223c3d8858910ee 0x214043808900c6) (w 0x15cc031c06710f6 0x1a9c2eb87028837 0x106c44380630cf2 0x18e3d8806710f6)) (q (w 0x183c30680d31895 0x220c300806510e6 0xf14271406380c6 0x2594102831d0786) (w 0x2f6c068875d0eae 0xb8c272830702ca 0x1f7c1ad885f03da 0x3dc435881d0132))) (q (q (w 0x21c042806315f6 0x308c29281090112 0x290c445855910de 0x19c43d8ab90b6a) (w 0xfbc54d812680cb 0x2940518307017e 0xfba069c2e3014e 0x8ec101831d075a)) (q (w 0x34c0ef81ed10be 0x29c05280a305c6 0x18c57d80f710d6 0x1940448087010a) (w 0x2bec521888b065e 0x224043808500c6 0x180467f8cec80cb 0x2644db87030db2))))) (q (q (q (q (w 0x19c43d85b5103a 0x29544db83190a26 0x21cc033887b0b6a 0xeb44ba406580ca) (w 0xb8c05380a507de 0x224043808515f6 0x21ac1f386fa8147 0x283456040d381ee)) (q (w 0x12a20dc81d0132 0x2a0c0b081690e86 0x1aa43568acd1662 0xc140f78cb10836) (w 0x207404c87df060e 0x3d4033887b01ee 0x222c032885b068a 0x18c57d82e31486))) (q (q (w 0x12e0448087010a 0x253429f899514ed 0x207404c87df159a 0x19442d834501ea) (w 0x2bec1718a431116 0x224043808500c6 0x1aa4586841a89c7 0x3044398cb109c6)) (q (w 0x221c02580bf0196 0x28c06983f50e2a 0x29c05282e301ea 0x19c43d80f710d6) (w 0x222c032885b068a 0x2140318afb1486 0x12e10c8089010e 0x25ac17180f5193d)))) (q (q (q (w 0x2643ef86ef0b3a 0x21ec57f8345103a 0x12c4478c5f00ce 0x18c57d806510b6) (w 0x222c0448087010a 0x131c55e404b9486 0x28e2dc87030133 0x216c033887b0096)) (q (w 0x1b545af404b80ca 0x18c57d804b10be 0x19e0448087010a 0x2fc4398b970a7d) (w 0xd14033830714ce 0x217c0f6806510b6 0x2140318afb0096 0x290c4458089010e))) (q (q (w 0x18140e5860e8097 0x196171832080c7 0xf741f0828b0585 0x1564072875480cf) (w 0xebc394408586aa 0x22607d8320810f 0x14ca052c25f0cb5 0xeaa053c1df0e7a)) (q (w 0x7640fd406b80d6 0x2e9c110846081a7 0x88638d8b6881ef 0xc42161c3b719bd) (w 0x640a8431186aa 0x106e05f830e8757 0x2e72271c3bd1669 0x12c4e445338026)))))) (w 0x4400a881e8ae7 0x1f42394c04b0026 0x12c0098011002a 0xf63)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,22670015768712770910044164),(5,7600842271575050961040),(6,1787954343518199842),(7,131404525985950),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,2398355985748245979173),(20,5503574089),(21,3136239257296285614109),(22,68725584338964),(23,46732801286169),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145),(39,92369178460297),(40,109961364504713),(41,13423149193),(48,15089778950057228369924),(49,319523),(50,30789882658838),(51,752701396206807393104721936416),(52,7584178218),(53,2515206976177037316018260806860804),(54,423388398255464474),(58,112161730035856),(65,14942214005766452543494),(66,7859218298442515480729),(67,35738087784470),(68,30789681332243),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,68724644552745),(76,61029204221977),(81,6510207001),(82,1071986469458370723),(83,6789217021240908742693),(84,3431387165774643134493),(89,1270064574820999191),(99,4611938249146934468633),(103,10182836931263069331474),(104,10182981046451145187346),(105,94569476980901),(116,810733705035423890),(117,954848893111279762),(118,116560313409685),(122,30789681274905),(123,3136306820637551632425),(128,7584079951),(129,10201784466),(130,10604445847),(131,10604437650),(142,1153027619291398254),(152,7969822190145497145480),(154,14499438098204019703812),(156,1080962877890191413),(174,127961291594075644193300841144209903845382),(188,270367),(189,981901275388715101),(190,53881573171235),(191,128658296414302),(195,876612),(214,10625612834976808796184),(215,10625756950164884652056),(216,10625756967207516225564),(225,864779649745649816),(226,1008894837821505688),(227,1008911880453079196),(228,1008911880453079192),(232,954869236425367636),(233,1324083582100373543),(240,12629004730224578821920678820347691012),(242,4362510367),(248,10773132750418941878306),(253,94569275629730),(254,98967322140834),(255,98967590576290),(256,98967590600869),(260,1324083581899038754),(265,95668787273890),(266,126455515512999),(267,126455515504802),(270,62128917127216),(271,1958079),(272,9187564043775398912153),(309,9334926305739763105938),(323,1080969475564863656),(324,752701396169895883961522225160),(328,7181082665),(332,842226462806990930),(352,11215908654132681343016),(353,4362510374),(354,14315105791298295660616),(355,11216124835161333661736),(364,864788446912544936),(365,1080961229026328744),(366,76473302905768810835624082),(367,1080969475564880040),(368,1080978823360118984),(392,815244452293714068),(419,4169292959168036372505),(441,77380107905920324871979168),(454,1613931),(459,2398355983549021437997),(469,878304192523108507),(479,7583785007),(485,12886466746),(486,131957302050973),(491,3579091739246523310141),(501,118478235568433871456436230),(502,129205368479919),(513,45084607799346),(516,1468227909583437895),(523,382851053202726932),(524,4899495972),(525,12349513749),(528,562996688169050185),(532,11953868503918762827842),(537,112163609419970),(538,116561655931074),(539,116561924366530),(540,116561924391109),(542,2398328960301788405801),(545,1468216364308684866),(550,113263121064130),(551,126457260597442),(552,126457663250626),(554,122608298713247),(555,20771439046553802663298130937492062212),(557,279253966578376745),(607,1541621599501957116888347532460036),(610,5503574038),(625,3959881766),(626,66524480446500),(628,563003286044123209),(632,12396644407632502292552),(633,12396716465226540220488),(634,12396716473473078755399),(645,1008921229322191048),(646,1080987069898670284),(647,1080987069898653896),(648,1067476271016558792),(651,14499523693536048365572),(652,6577365011),(656,14647124667723489001476),(657,1121498024188706953),(660,3136320322089578283044),(665,927837191958413456),(672,34088618868761),(674,45634497740838),(697,113262516822174),(729,53331817521184),(742,15034212570),(743,123160269275311),(761,8560329672982069239830),(782,5704851476),(791,901211),(803,90069069184355891866329122),(821,1139543212781961360),(823,138554573168874),(824,1085498367852257482),(830,35737886408742),(857,77380144862470413355827360),(916,927847088032825408),(917,3758301189),(918,30789882658841),(919,30788473266184),(920,14647012050793696116740),(921,12349513835),(922,14794586003383372529668),(923,14942159955973048942596),(924,18776927656597554358921924727409786884),(925,14794631044877875544068),(926,101167217803285),(929,3252489),(930,1067481766225600674),(931,9445602264933326889115),(932,14610163604140780027908),(933,14794640053176776130566),(934,14942204997467551956996),(935,3186987),(936,1085497818096042128),(937,119860995285076),(938,65289410679062857581273236),(939,3219733),(940,3219749),(941,15089787958356128956422),(943,3219755),(944,3252501),(946,3186971),(947,3219739),(953,3318049),(955,3219787),(956,3252517),(958,6577365069),(960,279253966578393135),(962,3219805),(963,3318091),(965,7181344845),(970,3219773),(973,106663500726277),(974,544971293200793622),(975,3219781),(976,3252549),(978,3187015),(980,3252551),(982,3187019),(983,106663500726289),(984,126457663045790),(990,981891382267494490),(991,4611978786491785936941),(994,873800593164091450),(995,3187055),(997,873790697559441448),(1000,126456857641106),(1001,873787398353469464),(1002,873797294629208116),(1004,900826588974825544),(1005,1062978719374237898),(1006,12080996517),(1008,5704826902),(1009,1053948976305422442),(1011,68725986992196),(1013,9187564034978299257016),(1015,6510256153),(1017,8301908637610753015932),(1019,745534),(1021,12961514582984054673821333534338498564),(1023,77380144857966264442429647),(1025,1116999371088609400),(1027,745494),(1029,6510305305),(1031,1008912980031717472),(1033,3758506015),(1035,35737886408729),(1037,1135013769598091388),(1040,954869784503271508),(1042,1315079131691810820),(1044,130857655943341),(1046,1058466322244468931),(1047,35738087759913),(1049,71032472549158379721228440),(1051,8855247895676448055337),(1053,9298240007917838893258),(1055,923340188796805266),(1057,76171182144862936817508547),(1059,1071986469458288813),(1061,8855509141296394911912),(1063,119856968712215),(1065,1008928925097934994),(1067,1080995317645312223),(1073,532511),(1083,981897980142665818),(1086,569475994928869700700484108292),(1094,20771073923561113647448597567545327620),(1187,7822234728955827650706),(1188,105565196853305),(1189,8781713157804047007941),(1190,14462598659850004201478),(1191,1582191371073917402547305542893572),(1192,986402131136774339),(1193,1008922878186094661),(1194,8389140533),(1195,901179),(1196,1139541013624488080),(1197,12433456811741953523718),(1198,1351778),(1199,14295400517),(1200,1541626551262151142884897198227460),(1201,1062978719374139562),(1202,14351864145614343290884),(1203,4161183769),(1204,6510043167),(1205,14499483139698522718212),(1206,1582216129875072045039775274549252),(1207,794655),(1208,8744598960287524405411),(1210,34088618967065),(1211,122060489056403),(1212,120409073901722),(1213,81919790981202),(1214,8264952076524132671509),(1215,130306826412186),(1216,1067464723593920656),(1217,1062978720179642575),(1218,7382851658),(1219,12147916837),(1220,117110136406169),(1221,1085496718316355754),(1222,1053948976305422404),(1223,7382851626),(1224,1071985917487964323),(1225,2711877),(1226,1769969080590188548),(1227,53881774612516),(1228,4362510361),(1229,12886425694),(1230,6107602949),(1231,30789882757125),(1232,70124486750212318741995656),(1233,3252519),(1234,9445818439364506886304),(1235,6510305342),(1236,1826878),(1237,118761551667395),(1238,46733808017433),(1239,696325),(1240,77380144655278989221634208),(1241,925775),(1242,671823),(1243,794686),(1244,10140227016895845920811819837317568344313110331398),(1245,647230),(1246,122608432963758),(1247,118761551667401),(1248,986392784549527699),(1249,1958111),(1250,663631),(1251,6510207008),(1253,1736709),(1254,117572131616617501670113286),(1255,30789882642452),(1256,508960090515644448),(1257,1564769),(1258,8892199942721839112352),(1259,8120606725),(1260,8389140539),(1261,6308765727),(1262,770113),(1263,794689),(1264,983045),(1265,901185),(1266,4095469952427918483488),(1267,794683),(1268,53332488708128),(1269,1957982),(1270,72241877839983394625495176),(1271,70126220433344742958710806),(1272,68009936495060139323367574),(1273,50583239729188),(1274,77379554490082916455153817),(1275,68010047216050380687458440),(1276,16980582625),(1277,77380144830941916288123055),(1278,9445746397715736567965),(1279,16980517057),(1280,14228742341),(1281,277332120402480537225142599686),(1282,6577365065),(1283,8560194582591139020881),(1284,68725651284021),(1285,1153027619291398207),(1287,12550750271),(1288,10994759399378321236002),(1289,8389402709),(1290,3136275286093304504345),(1291,1663350721258835474842090330963972),(1292,14315015698961427202052),(1294,13624737991),(1295,116559507513384),(1296,436884901741330463),(1297,34088618991638),(1298,62129789739081),(1300,737845815053625575022625390626),(1301,14351940706808008589316),(1302,119309159661721),(1303,12148047893),(1304,4899495944),(1305,6577299529),(1306,901217),(1307,7584178273),(1308,876580),(1309,6174711828),(1310,70730351788226115544826010),(1311,7584178270),(1312,6577365042),(1314,6510092319),(1315,1564766),(1316,6174711876),(1317,50583239802953),(1318,62129789476905),(1319,6308904985),(1320,7181344841),(1322,6308929558),(1323,252230719546662932),(1324,118781573882040539880226820),(1325,11216124833512066236456),(1326,6577340469),(1327,2398355985198288879642),(1328,436900847075696661),(1329,15705358404),(1330,508960090515800137),(1331,3136198723250170396697),(1332,9150544432846100299925),(1333,32989107363876),(1334,72544257098552911486075054),(1336,6308978713),(1337,7584071727),(1338,51132458672198),(1339,1613922),(1340,11073765444),(1341,6510305302),(1342,770107),(1344,58829375422499),(1345,14610172612439680614406),(1346,7382507579),(1347,1957950),(1348,129758144315503),(1349,6308651033),(1350,1564782),(1351,46734613487686),(1352,7121298993149453271193),(1353,129758144053359),(1354,66524614664214),(1355,116561924382917),(1356,68725987065885),(1358,427885949964443656),(1359,62127776210985),(1360,270248416993779748),(1361,119989023854011543407607812),(1362,128656686538949),(1363,14351918195407746891782),(1364,53881573171253),(1365,15705358435),(1366,981894675970039877),(1367,35738087784486),(1368,136902151151780),(1369,8633941019887496151101),(1370,51682550095951),(1371,123157383282747),(1373,31),(1374,6308806681),(1375,11953868503918762557444),(1377,138552692867132),(1378,72846562326919315621159088),(1379,119860995194963),(1380,7969898772228406386757),(1381,11476516971),(1382,61026653847599),(1383,557140121141952939102823506070),(1384,123156108107928),(1385,1153058407294771353),(1386,60755311598650549368701076),(1387,129205368479907),(1388,7382769755),(1389,8302034751047589240992),(1390,77681785949481926300991664),(1391,1071986469458534605),(1392,1541621601013594069809542570573828),(1393,68725651185693),(1394,7121298997543741030433),(1395,116558433779735),(1396,8389402715),(1397,8633932013241286099106),(1398,104466155364515),(1399,62129789706317),(1400,409874300838453321),(1402,9445746381771072995485),(1403,9445818464106941358256),(1404,633898146602654643770208157857),(1405,927840490963058740),(1406,745542),(1407,68725986730013),(1408,562980743303954461),(1409,13503521126141787488292),(1410,9445818463007429746864),(1411,9445818460807802511536),(1412,129205368479917),(1413,9445602261634255134873),(1414,252230719546728493),(1415,140754468872427),(1416,633900261816965556605950689473),(1417,8633891473697612832933),(1418,7584178238),(1419,1004404981955256466),(1420,65289410679062857581273238),(1421,14966522007),(1422,122609439637699),(1423,8781708647607618191522),(1424,8892402629445491589264),(1425,72846562340409221231902864),(1426,136351925076062),(1427,131403384914083),(1428,1008928922883293336),(1429,4464440855001540362265),(1430,92369178271801),(1431,117110337872029),(1433,8560293671679284551816),(1434,34088820342822),(1435,15034171487),(1436,98967321780281),(1437,14499375044511104409618),(1438,981873240057274514),(1439,382836758209175577),(1440,50583239802957),(1441,53332018872397),(1442,925713),(1443,29923681371371338769514500),(1444,12027659984912740048965),(1445,15034171454),(1446,7181320242),(1447,6510329873),(1448,3468397758508429402131),(1449,109958746873863),(1450,16913473660),(1451,1703910586891928834940339568640004),(1452,16712073328),(1453,6577414194),(1454,1582216135013560243774555336785924),(1455,6577102889),(1456,981877084320907317),(1457,62127776063529),(1458,1947304454500553425822304321011718),(1459,3959881750),(1460,9445854489604351598745),(1461,139104932864193),(1462,436899197338927124),(1463,8855491107651666583633),(1464,623996741797839416338796708000),(1465,633897843965326322949219164313),(1466,309514027029739680123637071876),(1467,671751),(1468,436900847008981065),(1469,9445746397715736567961),(1470,6308716575),(1471,6308765755),(1472,981897982089142466),(1473,864790090810351668),(1474,14351949740946371952644),(1475,679972),(1476,46734143627309),(1477,118780540864369113610452996),(1478,7584178235),(1479,7181156399),(1480,128657827389637),(1481,562999986905301060),(1482,4563836969),(1484,360328106927792153),(1485,2693476862731758125081),(1487,6107414559),(1488,382838407678042141),(1489,1071986469458256035),(1490,1080992566315180096),(1491,5704851492),(1492,6510313551),(1493,50583239565331),(1494,132043682994921191422674445203847115751428),(1495,382849953959583814),(1496,499930348118155300),(1497,136355146301539),(1498,30789077336081),(1499,14757827639718455787548),(1500,46734747705364),(1501,837765199746654375),(1502,1080992568462663776),(1503,12027646474113857896470),(1504,14647160697073082892357),(1505,6510256150),(1506,1080992565509873716),(1507,128654940856372),(1508,7449755727),(1509,563016477834649641),(1510,8389091381),(1511,53332488478751),(1512,87046238036423157179711512),(1513,6308454419),(1514,30789882683409),(1515,68725584134173),(1516,1393928617095493418544923586083010435929391108),(1517,6308405267),(1518,614080526323379183558149144696),(1519,510089935508051612032952303656),(1520,1947341606001797778061369811271684),(1521,68725584175133),(1522,37782510824075525962006553),(1523,1008921229322182856),(1524,8389091373),(1525,130305551278274),(1526,499942994246705177),(1527,14462598669197799194630),(1528,7584202769),(1529,1342130966160039973),(1530,62128782966847),(1531,14499510171741311778820),(1532,7584178256),(1533,98966449619093),(1534,30789882683399),(1536,1582186419313723367543556622385158),(1537,14698496159),(1538,6693457640906494178224127781388314),(1539,423388398255448090),(1540,62129789575241),(1541,508960090515644445),(1542,53332018634781),(1543,8228234256256012091538),(1544,2287662005008608698387),(1545,16980517089),(1546,6510305350),(1547,6308929606),(1548,16118796193488830916512264412522020870),(1549,2292152470062705267505270049783812),(1550,62129789313065),(1551,6308798531),(1552,91882531615195633285431336),(1553,6308831299),(1554,50583642480708),(1555,8191340774156578226328),(1556,15952439872395560437104767013927124996),(1557,77380144857966264442167465),(1558,13624737989),(1559,118761551651016),(1560,499930348118155272),(1561,960679252996409779283183140868),(1562,62127776047145),(1563,68725651234845),(1564,68725986779165),(1565,8389402701),(1566,14315236404482306867204),(1567,7583703087),(1568,77380144857966262831554733),(1569,423388948615307290),(1570,7181393970),(1571,7382720591),(1572,13422329873),(1574,292764765661798420),(1575,68725181480989),(1576,4899495958),(1577,30789681405974),(1578,837765199679496354),(1579,118478235523397875182731270),(1580,106115020128409),(1581,68725181521949),(1582,5503361059),(1583,8389042221),(1584,8265069193209423577184),(1585,11953868503369007013954),(1586,1004408280825692312),(1587,445889352217042980),(1588,963140927015837297791067095046),(1589,1067481767097942170),(1590,8302034751047790223515),(1591,9445818456959042003104),(1592,126457663250629),(1593,72846340934460285912662152),(1594,382851052867067929),(1595,12550619199),(1596,75264524574546076341141640),(1597,138554371817629),(1598,117110337872025),(1599,7181082669),(1600,14698537114),(1601,6308929561),(1602,1724175665335251888982071854546948),(1603,745537),(1604,54431530385428),(1605,1751954682080706564),(1606,7584178267),(1607,28110661563311823107014692),(1608,8389140525),(1609,445903097857089556),(1610,382851051658977300),(1611,831929559864841930209755471897),(1612,1062978720179380399),(1613,1071986469458370735),(1614,3758506031),(1616,292764765661839405),(1617,8744815148463941968026),(1618,16980385985),(1619,71939609532131683140452521),(1620,9445854494552153850025),(1621,30788473266196),(1622,508942495779274799),(1623,7382769743),(1624,7584096335),(1625,5704753181),(1626,382841706615603229),(1627,5704917069),(1628,30789882634260),(1629,292768064398032925),(1630,1541626550355567458638367574507524),(1631,7583948862),(1632,4464494904794943995929),(1633,873800593164091489),(1634,72846304040963891955007624),(1635,1541621604640814286542195166150660),(1636,6308904991),(1637,77379554490087313965047993),(1638,12175256455500821782597),(1639,8892389116999288537254),(1640,8389304397),(1641,6510313552),(1642,3959881753),(1643,136902218104978),(1644,1035911481340133426),(1645,7382507551),(1646,62128917225549),(1648,927837191354384408),(1649,119989503541432648294514692),(1650,5),(1651,8892344072204908503200),(1652,9445818456959444754633),(1653,1468226810340245570),(1655,1062978718233223331),(1656,954870333856481429),(1657,70126184012814281074090120),(1658,306275564543836180),(1659,118761551470745),(1660,14497259618),(1661,120410080764051),(1662,8389353557),(1664,118761551593493),(1665,878300893853974677),(1666,8389353549),(1667,120409073991827),(1668,7859195713916340969522),(1670,117110941851801),(1671,170159960530107651597196507785110159933444),(1672,901167),(1674,129207516225731),(1675,68727060938797),(1676,62127776178221),(1677,925743),(1678,101553938244177959315898416),(1680,51682549948447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473639,get4 s2473639 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473639 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eea3efc1d918a9 0xffc631481d8546 0x216e01c8c56903f 0x2c7a1f5c0a107d5) (w 0x102c5a3485f89ba 0x2620280088817 0x21f221ec33d0879 0x27460048679012)) (q (w 0x4e617a813890d7 0x338a437c0251979 0x28461448738daa 0x1a6404a869a90f7) (w 0x12c0b680748d33 0x21f63228a628d37 0x20da40bc333102d 0x5ec37748378432))) (q (q (w 0x14ce025853290ff 0x912441c04d0485 0x12bc21b4887809a 0x1144445c47908f6) (w 0x54008881a88a3 0x15ea447c04b0026 0x12a428649739402 0x163c48e49c98996)) (q (w 0x2a506c17b1222 0x2f92005c04b0022 0x22b250dc333075e 0xbac4614a2783da) (w 0x14242ae85f49487 0xa5c2618a0294a7 0x130e38387030ade 0x53c03a89710119)))) (q (q (q (w 0x12c24a848d028e 0x29fe26c857294df 0x90254dc47f1309 0x1d443664ab9841a) (w 0x2b0602585eb037e 0x17d2579c27705b1 0x3fc0454b1f85c2 0xef417583249663)) (q (w 0x2e5e27086a6968f 0x1b425cec4cb17cd 0x20946564bbb8c6e 0x28643a48aa70ef2) (w 0xe7405486f497cb 0xe6c15e83da8153 0x2f9e38f8c2a8deb 0x220a5ffc1910af9))) (q (q (w 0x6645ff48838c6e 0x17e435e85f697ff 0x1d40a0857c8d7b 0x98a600c04b091a) (w 0x32a2248c01b0922 0x1bea614c35d0e36 0xa941304c4b8e22 0x4400a87c498ab)) (q (w 0x98262bc04b0026 0x318e32e8659054e 0x14ec29f85510865 0x11560cc8454993f) (w 0x2f7e025801517bd 0x196a359c6b10d65 0xc3a654c04b12b2 0xc5265ec0e106a2))))) (q (q (q (q (w 0xedc47c4cdf8502 0x12c00a8bdc99c7 0x4c020862497bb 0x12c2998011002a) (w 0x1a44224862499db 0x12c4ac4cff8c52 0x1d6025807492b3 0x13a028c04b00a1)) (q (w 0x12c4c0404f8096 0x19ae025866a9303 0x523a8c04b0ea1 0x12c00840158096) (w 0x4e02580128023 0x2c8a590c04b1641 0x12c2914b238096 0x148e129837a8097))) (q (q (w 0xcc417682050cf9 0x7e13a801e9a17 0x280e38289bb1405 0x29a61868a690625) (w 0x344e1c0819102a5 0x4a360c6c10bf1 0x2964377425b84b6 0x1c1c4dd85c3129a)) (q (w 0x1bba52cc3bf17d2 0x311a446cbe9111a 0x29644468d1f8d02 0x29660fa830c911b) (w 0xbcc1c9839112c1 0xdd61bb837505e2 0x25862ff8c650be9 0x319619d8335112d)))) (q (q (q (w 0x15ec0a3848d00e9 0x14545b64d238afa 0x1b0c35c828296db 0xb7c33782829a4b) (w 0x1d40a984931a4a 0x26da692c0950126 0x16d42cc86f307ae 0x349e070830e87af)) (q (w 0x27325d7ccb7175d 0x9ec1bd49cd8d0e 0x34ae16686ca9a53 0xc52600c5cb1801) (w 0x155429d4d2d83f6 0x1336266844c9a5f 0x892698c27d05b5 0x452699c34d008a))) (q (q (w 0x118269ac34d008a 0x1d2227ac45d09ea 0x9fc16c4d378ef2 0x177a69cc6cf0d8e) (w 0xb2c11d4d3b833a 0x34fe2f285369a7b 0x11da033c79100cd 0x7e418a4d419402)) (q (w 0x27d628489f49a87 0x1d255cc1f51571 0x1d444a54d459a4e 0x2a942c0494b9642) (w 0x18ac1214d479902 0x163c48f4d4985ae 0x2ec0834d4b9272 0x123459040bb831e)))))) (q (q (q (q (q (w 0x12945f04d4d80ea 0x5a41398be09a9f 0x1a9c37886ef09d6 0x1ebc3cd856b0d52) (w 0x354633c85250baa 0x24fa6a9c18711a1 0x8bc0ee4d55830e 0x14b2117c1f30506)) (q (w 0xa444594d578b32 0x356e0c389149ab3 0x3aa6aec6010c21 0x357e186831306aa) (w 0x77c6b0caab0c21 0x359651c893e9ac7 0x291a6b3c1df0c29 0x35ae2bd8d698b5a))) (q (q (w 0x24ec45e829111a5 0x186c6b381dc9adb 0x359e2da892e8c37 0x18f26b7c9b71259) (w 0x1d420a861b045e 0xde46b58485028e 0x1a6426f422f9902 0x119c3168d6919de)) (q (w 0x10dc5008435095e 0x3a2233c22f0036 0xf8c1f48ab10262 0x254049828305be) (w 0x186e2da892c85bf 0x24c26b8c5b51251 0x5fc49a4d738b6a 0x2dcc6bacd7102ff)))) (q (q (q (w 0x7dc07486e1079e 0x11bc31c853b05be 0x124c219807508da 0x6c00b857b090a) (w 0x51c1bc80950126 0x8bc23386db1902 0x119e1ab8a5885bf 0x16b426a8cef02fd)) (q (w 0x8be11786db05be 0xb7e16c87250d99 0x1c1a237c6290db9 0x35de1d68b739ae2) (w 0x17d438f8d631a49 0x11b431486371aee 0x121424984cb0866 0x6c00b84150af6))) (q (q (w 0x320437f814706f2 0x22ea117cd69045e 0x184443e88d103da 0x26a42bd4d259556) (w 0x1c40a885809ac7 0x280400b801b086e 0x23726bbc22f0126 0x144c48b4d798a26)) (q (w 0x35f6236853a9af7 0x32026bfc1f503b9 0x5c219807102a2 0x3606049822f0036) (w 0x238a6c1c16d02a1 0x360c29d4d85956e 0x11b404980171902 0x8be1178d771b02))))) (q (q (q (q (w 0x35de0cc81910afd 0x23526c0c71f0d99 0xa9432d4d87906e 0x28046b14d89855a) (w 0x9640ee4d63875a 0x35aa6c6c2a91b17 0x10ca6c7c22f154a 0x364631986cd095e)) (q (w 0x2ffc0098d891b1d 0x12bc366422f845e 0x10e400c883e9b1f 0x20bc4604d93886a) (w 0x360e05c8d829b2b 0x54008883f086d 0x61c472483f8b02 0x252419488fa9b2f))) (q (q (w 0x366e008898c9b33 0x10ca6cec0110039 0x15ec255840f1afa 0x367e6a381911b06) (w 0x11326d0c355061d 0x17943664da3881a 0x19ec5594da58bc6 0xeb44d48d9e9b4f)) (q (w 0x259c4544d639ac6 0x2f3446a4d9f91ae 0x230a6d4c8e9128a 0x103c0474a27944e) (w 0x1b3431d4dab954a 0x36ac6b54dad8e4a 0x358c1178d47029e 0x297e1728a5e9ac7)))) (q (q (q (w 0x35ae6bc8a4f1129 0x2f2395c72b0fc9 0xf9c6654daf81b6 0x23a46c388be9997) (w 0x233c09c88e29b0f 0x25dc6d5857a9b63 0x36ce15686589b57 0x15ea41fca01107d)) (q (w 0x35dc6d9883f10be 0x360c6be483f9402 0x35de2bd857d185a 0x358c41f8bff1ad2) (w 0x87c32d422f845e 0x8bc6b18d2304ae 0x4c6cd421f9ad2 0x2541e8422f802a))) (q (q (w 0x20fe38d8c4087a3 0xe3e1c783891189 0x310646a8967114d 0x358e1f283e70bf9) (w 0xf426b4c0f91129 0x4e446443d18126 0x144c48d4d7d91ba 0x1974249869e9b37)) (q (w 0x36ce6c482570cb6 0xa0a6dac6370865 0x137a6dbc2a5053e 0x19ec4994db98b92) (w 0xe3c3784dbb926a 0x35760f68d5c9b7b 0x15ec6bb80931549 0x5424b9c9731b7f))))))) (q (q (q (q (q (q (w 0x7b446b41518022 0x23941d888f69b83 0x3716616857a9b87 0x2d9c6e3c5430db1) (w 0x17d26e4c2eb14fa 0x24f26e5c46d08d6 0xef46cb4dcd830e 0x37461de88ea9b9f)) (q (w 0x10546e7cdcf0e0d 0x373a4b9c9730b5a 0x64c6c14dcf8b5a 0x37566a3853b1ba7) (w 0x22a521c2e31485 0x35dc34d80b91746 0x5c6314dd78afa 0x196258bc581162e))) (q (q (w 0x376661686410d16 0x376e2bd8dd30b01 0x1d413080dd0119 0x377e51a88f29bbb) (w 0x11be4b9846f1bb1 0x1cc2558b171b89 0x11bc6da863700e2 0x96c32d446f92e6)) (q (w 0x2c5e0dc8ce692e7 0x15ea6dac3b711b1 0x378620a8a011b9e 0x37846eacdd51b7d) (w 0x3786237864308da 0x378e21a86310db9 0x36fa6f2c1f90619 0x378420a8de31b9e)))) (q (q (q (w 0x24546ab892a9b7f 0x355430681870da6 0x300c12d8c629aaf 0x10dc50080730cba) (w 0x185c6eb4de19306 0x11b46f084310a76 0x36fc23786430c7a 0x2adc51386149bc7)) (q (w 0x214c5d180749bcf 0x14ec06f80e70c2e 0x10c420a8de31bce 0x190c31e846d1bc2) (w 0x54231ecdbf08de 0x160403886970326 0x30b42198dc50cb2 0x233a0a8c6311306))) (q (q (w 0x52c0454de3979a 0x379e048869e8297 0x124c29d8d771bae 0x7cc0ee4dd78af6) (w 0x234c19783049bd3 0x37b653e88e29bd7 0x1b726f7ca7d11cd 0x18f66df863d02a2)) (q (w 0x37c62bd8d771401 0x196c1288ddd0a75 0x26a26f9c69712e6 0x10c46f98c57077a) (w 0x37840a8864308da 0x18f46f885c908de 0xa9c32e41519b7e 0x9446ee4de18cb2))))) (q (q (q (q (w 0x378424689730cb6 0x28043d8853b13d6 0x18ec23687b11bc2 0x37c42d685c902a2) (w 0x5462378dbf0c7a 0x15f4236846b18d9 0x18f40a885cb1b8a 0x9461b5830e82a3)) (q (w 0x14b201ec0b70079 0x7c205bc53102ce 0xd6c568446f9a6e 0x31b61f8863d87ea) (w 0x1fb269bcb4f10f1 0x2764394499f933e 0x23626dfcc57111e 0x293c4514ddd8732))) (q (q (w 0x37ce52788a09be3 0x37d624985c90af5 0x23826fbc8570af5 0xb241414df98b6a) (w 0x1f6e24987da9bf7 0x14ea6fec0e31a5d 0x8dc1fa4dff81c6 0x28d44704b7196e2)) (q (w 0x239a6efcddf150a 0x63c2bf4e01947e 0x166446e4e03832e 0x2392702c8eb11c2) (w 0xc32700ca7d1c02 0x58c1f04e07869e 0x382e2aa8cf69c13 0x383646d83b111d9)))) (q (q (q (w 0x230a6dfc08b1b7d 0x3aa1c7c38f1bba 0x3776189830d06b2 0x383e4a185991259) (w 0x22e447a882f119d 0x38466ed8312905f 0x29b66f087db14d9 0x2a94709c0931b05)) (q (w 0x358270acddb1a8e 0x77c0fd81d90cba 0x105450080731c22 0x10d43168639086e) (w 0x18cc6d84d6182a2 0x54421a862d0c72 0x1b844b04d619ac2 0x14ec0738cf708d6))) (q (q (w 0x11ae0a88d610aa6 0x1c741f8827d0619 0x39c03a846b06a6 0x5442a9853b043e) (w 0x18e46d88d610862 0x30b46ed446b82a2 0x154c29d846b1c23 0x3842235c1511ac2)) (q (w 0x154c29d846b0c66 0x3842235c1511ac2 0x154c29d846b0c5a 0x2e8a235c1511ac2) (w 0x11ac6eb885310ae 0x14ec073807501be 0x38546b0843108da 0x375e2368d610a76)))))) (q (q (q (q (q (w 0x3612708c6e9061d 0x54431c846b1bae 0x36166ed853a88d7 0x11ac6ebcc2d0dce) (w 0x173a235c1511ac2 0x18cc6eb45cf812a 0x1b6c0a88d6108d6 0x31644a3415182a2)) (q (w 0x251e6c5801288d7 0x35860a685cb0afd 0x1f8a6c5ccef0fa1 0x362c5314dd790fa) (w 0x5445008e1799f6 0x185c32c4e19882a 0xaba70eca011c37 0x84412c8e1f8c2e))) (q (q (w 0x17244c68e218026 0x105414387231b96 0x11aa143c6310c52 0x388e1bd8cfb03b2) (w 0xdec711808d04c5 0x33ec6b08e1d050e 0x54437f821f1402 0x386421b807300e2)) (q (w 0x284c4074287886a 0x355a70cc8211036 0x10541438e1919de 0x5445008cfb0dfe) (w 0x38662cc8914850f 0x10d4143862d1c2d 0xa1e0a88a01082a 0x1d41bd82530fa1)))) (q (q (q (w 0x18ee31d862d8862 0x385e06f80e70c59 0x9641bd4e1d8a76 0x17243e88e238026) (w 0x38966168dc51806 0x387629d80df1c3a 0xdec12b82531319 0x39c20a843100ea)) (q (w 0x251a713c53b01be 0x1f8a714c1f5041a 0x746a881870cb2 0x172471487d91036) (w 0x30b43218dc51806 0x14ec06f84151c4e 0x54414386ff1c3a 0xb3c4b04d51843e))) (q (q (w 0x172471080130d86 0x389e07c8d349c43 0x200c3ec87d30f96 0x371460184af1c42) (w 0x18a43158c2d0866 0x54410f8e1d1aa2 0x37c07380bf19ee 0x375a401c2870a76)) (q (w 0x1d41bd825304ae 0x375e4ee88f69aa3 0x275418682371b59 0x18ec0fa8e2309ba) (w 0x10c43208c03095e 0x12ac2bd858115a2 0x39c06f88031aa2 0x87c37f8cf70a76))))) (q (q (q (q (w 0x214c0a88287082a 0x10546a884ab0af6 0x37c0738151043e 0x18ee40182870a76) (w 0x93c0a6808f045d 0xdec1be825304ae 0x8be20a843100ea 0xedc6a8c18711ed)) (q (w 0x1c845b88dad8e0e 0x17425b8c64319de 0x300c20a8b71011e 0x371459485ad185a) (w 0x54437f80df045e 0x39c4018cf7043e 0x22ea401c2870a76 0x2dc648388a31c4e))) (q (q (w 0x18ac6e6cdcd030e 0x8bc401862b1bb2 0x2fc07380df0c76 0x87c20a853b19ee) (w 0x1f8a117c151050e 0x38a40c387031512 0x1724711463b8c86 0x200c0fd83129007)) (q (w 0x172436e863b0c56 0x300c67d821f082a 0x16b42198073185a 0x11b40a885351b8a) (w 0x15a231dc287045e 0x2aac53c86410622 0x260c2e846419b16 0xb7c32148039806)))) (q (q (q (w 0xb7c0fa831085bf 0x185c2e880951a1a 0xb7e60186ff0ad2 0x200c16f808d15d5) (w 0x1cc257863b0c82 0x30b42198dc519f6 0x1054117846d0a6a 0x8be0a88287043e)) (q (w 0x87c0a8862d1c49 0x154c29d80df01ce 0x8bc36d8287045e 0x36441f982d885bf) (w 0x137431a86e10dd2 0x1cc60185d1012a 0x5fc0738b290866 0x37142d68c2d19de))) (q (q (w 0x33dc10f853b1c2e 0x8bc0a8828705be 0x87c70b8dc510a6 0x14ec06f82df02a2) (w 0x1b9c11786db050e 0x97c1c1422f845e 0xb7e7078916850f 0x2c42188c3b711e9)) (q (w 0x19ec4a1446d8e3e 0x1f545ca87ca8c2f 0x18ee6e088c08c5b 0x1f543e58d5d0fc5) (w 0x1f2e12981dc8c83 0x1f564a382110025 0x1f542e486ff1aad 0x300c2bd8201131a)))))))) (q (q (q (q (q (q (q (w 0x2804039863119f6 0x8bc20a8437086a 0x10544c6443582a2 0x10c429180749007) (w 0x214e6a381470c86 0x1f5412c82311c3d 0x8c610685c90026 0x8de11b863d1aa1)) (q (w 0x241c49d821d1255 0x13bc5fc463d830e 0x23b467188f311ee 0x251c11b83f0928f) (w 0x1c1c1db863d0562 0x16b411886ff0e42 0x200c42986311b8a 0x10d46a3814d029e))) (q (q (w 0x8c60a8821f082a 0x139211bc4150c81 0x24f446888bb03da 0x18f61cf896c886b) (w 0x10d41e283c30742 0x2204424880d127e 0x1054383818711a2 0x1f5425b85ad0936)) (q (w 0x8dc21980730402 0x300c117862b19f6 0x8c43148dc5185a 0x1962100c6ff02a2) (w 0x25dc316423193d6 0x10d62bc837c846f 0x105411b85ad0462 0x8040a8822f043e)))) (q (q (q (w 0x18c46168e1a846f 0xe0a11bc201046e 0x8dc12f8013029a 0x87c10089831932) (w 0xedc47b420182a2 0x12ac0a38074846f 0x1f42316c57b0afa 0x2aac53b464199f6)) (q (w 0x355a4a3c20110a7 0x87c1bd49838b92 0x5446918257131b 0x15e41434a79928e) (w 0x10d453c4a8999de 0x2a24320821f02a2 0x87c0a8894714f2 0x33ec66b42018402))) (q (q (w 0x54456b8201086a 0x2c246914435843e 0x54410f84350c83 0x18d43138d24886b) (w 0x33ec4014947882a 0x1b6c6ba48039722 0x96400985c914f3 0x300c4a3880306f6)) (q (w 0x148c31642599722 0x8bc10f82591b56 0x54621a820102a2 0x300c3ed8de10029) (w 0xa9c6c780748403 0xc44383422f849e 0x133c26e86cc84b3 0x18b6127837a886b))))) (q (q (q (q (w 0x10d43edc27706f5 0x6c5754803802a 0x2a260f38610928f 0x200e00d880304c5) (w 0x200c117c29b045d 0xb6421a480386f6 0xce44574435802a 0x87c4014bf9866a)) (q (w 0x8042c081471806 0x30ca401c151081e 0x241c49586890f8e 0xa5c0c3880d127e) (w 0x17244d48c490e06 0xa0c1278015096e 0x16b420a807504d2 0x225a0fec01b03fa))) (q (q (w 0x2774677c8ef1906 0x17942f683650262 0x14c2d685d10e3e 0x1cc2178947012a) (w 0x37320fec6a303fa 0x9e418980bf01ca 0xd9620a80750872 0x36b24a3c3b711f5)) (q (w 0x1cc21781fb08d6 0x10540fe837b06ca 0x16b400d8019043e 0x18ac31486c3028e) (w 0x300c2c0880310a6 0x7f60a8840f0402 0x338a1b2c24f1bf5 0x1b0e3838dd7147e)))) (q (q (q (w 0xfc2401c72118d9 0xd941198add95ba 0xb4440185c9002a 0x33ee2d686c298db) (w 0x10b4321821f18da 0x31b60a3842f00ea 0x2f146248b770c79 0x144c65989b51576)) (q (w 0x35543788703135e 0x18f41a78adc8c7b 0x10ac32182cb1006 0x87c31680750936) (w 0x5414285ad1ab6 0x10540a38c6d1306 0x300c2d681fd0d86 0x54420782010b02))) (q (q (w 0x7b445941fd8dfe 0xedc462463d9192 0x103c1008dce9007 0x7f620a815103fa) (w 0x17da4c1ca4f113d 0x180449f46c18d82 0x103c0fe857a95bb 0x8bc4c641fd82a2)) (q (w 0x1c642078581028e 0x172c2e4801503fa 0x154c6c2422f82a2 0x26346c98580931b) (w 0x8bc20785cb0c66 0xfc2117c15103fa 0x1d438d82d50dd2 0x16b443e8dd6931b)))))) (q (q (q (q (q (w 0x87c20a898d0c4e 0x51c21781fd0402 0x87e0a8840f0b02 0x7ec20a8ab11a49) (w 0x18d400d843900e6 0x5442078201043e 0x189e0fe86270c66 0x174404a86e10869)) (q (w 0x300c11786270c6a 0x10e40398151081e 0x87e0fe8633043e 0x8be21c8071181d) (w 0x103c100821f1ba9 0x8bc0fe86e702a2 0x87c0fe86330032 0xfd210fc151081e))) (q (q (w 0x1b6c0bf422f859e 0xfc2313c5ad086b 0x22ea43ec37b0536 0x26366a98187172a) (w 0x8040fe821f0c4d 0x21f20fec151081e 0x3864495421f86a6 0x303e52688c08c4f)) (q (w 0x15ea636c5530d81 0x5460a8840f03fa 0x17e20fec5011b71 0x160a6a8c6e70dc2) (w 0x219a6abc015029a 0xa941314d5b936a 0x526aec37d0702 0x3942b44d8b891e)))) (q (q (q (w 0x8ba6c7c5370a7e 0x36241f64d91878e 0x326e3478c9a9b27 0x35125eec01117b9) (w 0x11c42fc4d4586a2 0x2bb43e544718bf6 0x51c244807495db 0x240a6d5c57d0af6)) (q (w 0x1c126e0c8ff0b32 0x19541c04dcd9b76 0x375619c88ac9b9f 0x2a4a385c5c70e15) (w 0x2a4e1b88705048e 0x23226ecc0e70a7d 0xcbc4634dfb865e 0x385e07083149c1f))) (q (q (w 0x38662d185a11431 0x239a70dc5cb0af9 0x2dbc3534e1d92ae 0x23ba70fc93b1256) (w 0x2242710c8dd150a 0x1d2711c3490696 0x2a6c2bd4e258a0e 0x233c4aa88f49537)) (q (w 0x70a714c9391c4f 0x27d20e1c18902d6 0x33324fac71f0382 0x32cc3794e2b8982) (w 0x316c3fd4e2d8b46 0x34e13c80d28ff7 0x313a717c5510a6d 0xae43df4c4f8742))))) (q (q (q (q (w 0x198c24684b48573 0x38c612b80748f7f 0x11c603a81bf08e1 0x25ac2cf839d0de5) (w 0x38ce2dc85bb129a 0x4342988b490fc1 0x5443df410d821e 0xa4c111410f8cc6)) (q (w 0x88e5d887050516 0xdf41bd81471c61 0x1efe2d18c368527 0x13ce2ef87b509e5) (w 0x445ef4b49954e 0x27404f83de9763 0x38c62da8878986f 0x14ea71ac0490451))) (q (q (w 0xee43fd4e3782de 0x44e06481128ff7 0x95c71cc1f90505 0x19946914e3b85a6) (w 0x1c7c0dc89a49c7b 0xd6c0e083f89c7f 0x390e28988c89c83 0x2692722c04708c1)) (q (w 0x16644894e478e3e 0x392649c86ef1252 0x392e0b68c2d0a7d 0x1d043db804709e9) (w 0x39360fc8d5e89eb 0x38ea727ca051209 0x141c0874e3b8cca 0xd3c38f83f0821f)))) (q (q (q (w 0xbec2984e5185ae 0x28cc36984209ca7 0x131c25e8a8e9cab 0x2e0e5c188c2951f) (w 0x183c72bc2750de1 0x396e2da89029cb3 0x397647082e51199 0x391252fc13314bd)) (q (w 0x109462447418e82 0x7e411d4c4990e2 0x5c0754e45869e 0x14a629486d89cbf) (w 0x3182730c3c707e9 0x1abc26f4c61802a 0x398e140830c8d5f 0x3996167868f1581))) (q (q (w 0x1abe24286af0969 0xe02733c2a506f9 0x1ae437f4e6984ae 0x156467b46b98df6) (w 0xfe40dd866a9cd7 0x17d2736c7150dfa 0x97c0ee4e6f8a06 0x1843e185a69ce3)) (q (w 0x34f61058d3c9ce7 0x1d268cc4f11a31 0xbec3084e759bca 0x39de2eb86a685f7) (w 0x256273cc8291a45 0x1bfc73dcda101c2 0x3840de87549cfb 0x2a4a73fc55f06aa))))))) (q (q (q (q (q (q (w 0x2a4e1d8838505ca 0x2362740c9590dfd 0x962741c95713c6 0x3a1e6918e858b5a) (w 0x1962683c2571a0d 0x3a264e4850d09a2 0x2a82745cbfb1a8d 0x14fa1c5c38b04e2)) (q (w 0x5d40d74aa19bb6 0x3a3e4ec88f49d1b 0x802748c0e11b41 0x360c29f4201892a) (w 0x2f2c5ef4e938afa 0x2f2e0088c5715f6 0x17ea5efcd771d25 0x284c4794c57837e))) (q (q (w 0x35de70289d911de 0x24fa749ce8f11c5 0x6246c14e958c4e 0x239c4ec88f89d2f) (w 0x3a6e16883ee9d33 0x2a5274ec34f061d 0x6540974e9f81fa 0x124c41d4ea18316)) (q (w 0x3a9626b857a9d47 0xdda753c865198d 0x82c6bf4ea98266 0x35fe253860c8417) (w 0x3aa2755c48d0cb1 0xf3437f4ea9848e 0x3abe52088ee9d5b 0x228a758c33511ed)))) (q (q (q (w 0xcac46a4eb392ea 0x3ad61de88dc8657 0x154c6368e970a75 0x10946924c6d8afa) (w 0x3a5e0ef8a389a4b 0xfa75bcd711bd9 0x6541f94eb983ae 0x7042b0812f0262)) (q (w 0x7042b086c09d77 0x3af619b89748d83 0x24a475fc4250fcd 0x244c36e8633120a) (w 0xcdc66c4ec19272 0x336647182eb1142 0x2ec0db8d830259 0xd642b0857d0bf2))) (q (q (w 0x3b0438c83bd19b2 0x18d445c88e300a6 0x238a760c6dd0c66 0x2284360882f905e) (w 0x109431a8ab7135a 0x1b7431989051226 0x3b0676088e3119e 0x1b747608c6d1d6d)) (q (w 0x124c0dc801098db 0xfc41fc87d1055a 0x9f44b1865b0cba 0xc340fb82790502) (w 0x1c741a98e6f08e2 0x12342bd49638aba 0x360c00c8a3c9d83 0xf440e081b901d6))))) (q (q (q (q (w 0xc3413e83f107f2 0x39bc238806f1c22 0x11c62ae871d06a6 0x28f626584a905c1) (w 0x14da6cec0131b39 0x155c29b4e118aa6 0x3b0e63686dd0c7e 0x19dc14086e90619)) (q (w 0x1b7476181510862 0x14da761cc6d0c7e 0x18e46e286dd0dce 0x24c6f34dc58dba) (w 0x245c21289089bcf 0x258c7474ec58c1a 0x2c7a4b1c9390c7e 0x1c743738ec11bea))) (q (q (w 0x3a3c36e863918da 0x238c49c8e4912c6 0x23d2373c6dd18da 0x18fc45c8a4d08e2) (w 0x24d43738dbb1c92 0x1cca238c6dd18da 0x1b9c499847106ae 0x2f3447144718dba)) (q (w 0x11c623888cf1272 0x378c2388dc51d86 0x24aa238c93911c6 0x3ada373c9151786) (w 0x1b74238896393f2 0x23844ef88d888e3 0x1b5c4bd830e963f 0x2e40b680ea92f7)))) (q (q (q (w 0x31b64ef88ee81d7 0xebc175833312e9 0x158447a88a11b8b 0x392423887190dd6) (w 0x1b3c2f783f69bc7 0x75c10b82ab0552 0xaa616b8243048a 0xaa445c83bd19b1)) (q (w 0x1bac2b0855d00a2 0xaae72484710e32 0x7fc1fc828115f1 0xb5c121824503ae) (w 0xaae1558de28bdf 0x238a1a0c3411429 0x14242fa42ab8556 0xd844174a158e32))) (q (q (w 0xbac4ba88a106b2 0xaac19388f5075e 0xd0448243af91c6 0xd7c46788b91142) (w 0xebc529835306ba 0x392438c82ab1226 0xd4c1ae8db08557 0x1c74238855d0dd6)) (q (w 0x15f40758e9c875f 0x336445c89ad119e 0x20be1de89131142 0x2be638e856116d1) (w 0x24142128471105e 0x39241558e93075e 0x2852155c8e31226 0xaac49c43af8aba)))))) (q (q (q (q (q (w 0x5c40c581c88557 0x37843ef865c8393 0x20be1b086ea88e3 0x2da62b083590dd5) (w 0x28aa417c561105d 0x134c23d4a2b8a3e 0x3366256867289a7 0xaaa503c43b140d)) (q (w 0xd6c44342ab92c6 0x103e2078b80910f 0x33324b1c1891679 0x2542484b3d893e) (w 0x2e0617a8d988923 0x391224fc49f1c55 0xf1c10f4ccd85a2 0x36662f68e64843f))) (q (q (w 0x25c241bc2f5106d 0x1c6c529497184be 0x17b62f68ac094a7 0x21f2537c65514dd) (w 0x1b0457c487d878e 0x2b063f88ea68d83 0x2afa412cce51049 0x1c7c2f74abf99ca)) (q (w 0x2dd60508b748bdf 0x26e243dcce510f5 0x33945f249b98992 0x115e343845697cb) (w 0x14ba6d8c0cd0a5d 0x14326f0c0cd0b36 0x4c410450d8962 0x5400987d89bc7)))) (q (q (q (w 0x546f147d98022 0x158c3f54de38022 0x14443644e2b86be 0x17bc61445118d9e) (w 0x13c67945ef86ba 0x15742848c291c8b 0x31be2ae8c6e9ccb 0x1baa1b1c3630dd5)) (q (w 0x2282747c35d0c72 0x27744794e939906 0x16b475a87069d4f 0x3b0e2d68dec9d83) (w 0xa7410b42ab8556 0x33ca14ec2450482 0x157428486eb0096 0x1584098404b8e32))) (q (q (w 0x3b261718a409d8f 0x3b2e38383ad15ad 0x355a5e7cbcf136d 0x16d412c4d57892a) (w 0x69c2ee4ecd9252 0x51c1c141a78b36 0x3b4607d80649d9f 0x286402481e90451)) (q (w 0xadc1ef41e98e7e 0xe5460d4ed38766 0x1d40a38d5c9dab 0x25fe4bf86769daf) (w 0x1c22636cc6d1221 0x303c4a14ed99b76 0xbbc3984c0f91fa 0xbbc1768aa29db7))))) (q (q (q (q (w 0x3b762da817e9547 0x39267248c4b1d99 0x10e2589cb1301a5 0xc4476c44398966) (w 0x288e1948a229db3 0xca619483311155 0x3b7e18f8b671b69 0xb62770c2cd0485)) (q (w 0x3b8e36886c70542 0x51c733ce670701 0x2124440896c9dcb 0x1bc33b496d901a) (w 0x24c6ab4ee780e2 0xa1c0454d578122 0xa1e6ab814d12ee 0x1f426abc14d1c35))) (q (q (w 0x25c46c94e1b9a2a 0x37d46918e1b0026 0xc446e64e1b92ee 0x15f40a68e1a9dd3) (w 0x15840954e1b9c92 0x1d2775c35f0382 0x2aac7274eed895a 0x3a1470dc9131c36)) (q (w 0x1c741af8eba9c9f 0xd7c0e08ec69d77 0x18fc11c83f69d8f 0xd7c0e085610262) (w 0x144c6f9871d15f2 0x16b43d88913078e 0x386c2e485cb1c9e 0xb2473043f79c92)))) (q (q (q (w 0xfde1fb82aa8593 0x1ca4670899915f5 0x386e14f86ce9be7 0x1a82153c2a706f5) (w 0xb62350c093050e 0xd0457d42d98fb6 0x33845d887d91bc6 0x7f622781fc8683)) (q (w 0x1d144c0801b0026 0x37761408ddc8fb7 0x97432d8ecf0ea1 0xd741548c289bc7) (w 0x20bc02842a98e32 0x17be38c86350bde 0x3b3e2e485cb0681 0xd042808e3d0d8d))) (q (q (w 0x7f2777cecf050e 0xb5433a8dab090a 0xd0428086cf0d8e 0x25dc7778103159e) (w 0x304c38c8af91d9e 0xa4a0fece490bde 0x172c7634eef821e 0x1abc03a46c18d82)) (q (w 0x36ac2fd844f037e 0x140438c883f02a2 0x31ec3ed837a889f 0x40c5678341089e) (w 0x3bbc3608ecf12ee 0x393c2f7805303fa 0x7f61fb8e491826 0x3b3c3508ea50681))))))))) (q (q (q (q (q (q (q (q (w 0x393c2f780530d82 0x7f61fb8e4903fa 0x378c350cd251209 0x7f472485ef1226) (w 0x1a82357c3f71c9e 0x17bc48986af0d1e 0xfdc7248e4f03fa 0x1b3c1f485fa83fb)) (q (w 0x113c1f4c5010b92 0x244c350868d1c7a 0x14c36083411d9e 0x7f41e483c70bde) (w 0x393c1fb8e490e32 0x3aec31a805283fb 0x18d4154434195f2 0x144075838101a6))) (q (q (w 0x2ac41a9830f0682 0x39241fb8e4f03fa 0x172c14341fd8556 0xaa60a6837c850f) (w 0x13f42228d8b1b71 0xfde2d68ed88683 0x113e72489f91c51 0x3ba414980731d0d)) (q (w 0xf3c2e58d228bdf 0x197a350cd891b66 0x358400783cf054a 0x341c6ee46af891a) (w 0x1a84357867700de 0xeb46e68e4913f2 0x31ba227c44f0bde 0xf3a1b1c363024a)))) (q (q (q (w 0x1b3a2f7c00f1c36 0x2b4c11a8df3054e 0x172c67983630c66 0x1bac28483af0b92) (w 0x157422786330e32 0x17f211ace4903fa 0xa9e2f785cb0316 0x8d402585c91429)) (q (w 0x1c643198509054e 0x39240fe855d089e 0x1c7473782928097 0x39240fe804b0aba) (w 0x3b47758e92846b 0x9744e081070706 0x8d42d685c90f62 0x12c7248913050e))) (q (q (w 0x1f441a087b081db 0x1f7403a8aed06ca 0x15f41bd814d028e 0x19bc34c89771cde) (w 0x7f42ae8c4b01da 0x3b60258e490e3a 0x17ac1648ee500e9 0x2be472242358a06)) (q (w 0xa1e38e855d1d1e 0x8d414386e910f9 0x3b42e485cb0f62 0x3924025871d03fa) (w 0x172427e85f481db 0xf241e387b1046b 0x1c740fe855d01da 0xe02076ce490096))))) (q (q (q (q (w 0xc3c06981c101d6 0xd4c10f8d3107f2 0x157474780ed1562 0x3924025871d03fa) (w 0x39942e48a5281db 0x12c0768e2b0c66 0x12e1558e4903fa 0x20ba076c0731a45)) (q (w 0x24520fec7190c6a 0x2e9c483421f8cf6 0x242451b8906854f 0x112c4a842ab9206) (w 0xd8e33d89848683 0x241a1d7c2530701 0x231a227c9090cf6 0x17ae46488d114a2))) (q (q (w 0x196a153ca39054d 0x22c22f7c2570cca 0x1a86212869983da 0x1a6a10fc21f122d) (w 0x1b6c02546af83ee 0x1ba61db88fc8d83 0x238a3edc6970cbd 0x197a417c8a11b8a)) (q (w 0x38dc0e3483f985a 0x83c31241c78262 0x28560da8a909383 0x24fa1a0c3410029) (w 0x26145594a53930a 0xa0a529ca530de2 0xa0e16883ef0456 0x2a4646b8b5f1181)))) (q (q (q (w 0x2b3e47a89d91271 0x1bfa683c0e50629 0x7e41224d259302 0x15545bd4d6185a6) (w 0x30666058c1896f7 0xc4a61ecaa71879 0x86453447df8fbe 0x362e2ac85389b13)) (q (w 0x176a6d9c4470825 0x23e26dcc4a70946 0x2cf26e6c8a51b8a 0x306a40fc81f1326) (w 0xccc65541a18342 0xd6c58c49938356 0x377656883ee9633 0x378e197833b1125))) (q (q (w 0x25265c0894911a9 0x22a446b83450e59 0x20be41788f48e5b 0x2f564308bd510b9) (w 0x37ce107804d047d 0x386e35f829b0cb5 0x242271bca3b1221 0xa4445b4e3d940a)) (q (w 0x2702722c92b119a 0x180455449c18c62 0x110c60f85309553 0x2a0c3ab87a9019e) (w 0x293c5bb8c17129a 0x144c2a580fb01fa 0x5d4085886a8eaf 0x393e4ec88dc8217)))))) (q (q (q (q (q (w 0x176c2ee84b90215 0x28ec60b8a5516ee 0x42e2cc85131532 0xf6a71ac2bf1c69) (w 0x30dc39c896b070e 0x285a732ccb5070f 0x27246a04e6f81f6 0x3a1e3ac81f09a83)) (q (w 0x183a2dbc5b71991 0x10944854e9384ea 0xe401a87e09d4b 0x259407d84c49d77) (w 0x32dc39c44c5954e 0x2fc44d786a90d4e 0x3b3e15e86a897e3 0x314a76cc27904c5))) (q (q (w 0x286439884c501f6 0x18047644c538e92 0x3ba619788d29dcb 0x221c775c1d7042d) (w 0x3bc612b8d229ddf 0x1bba0edc1db0425 0x1bba70ccbe91c32 0x246a779c8eb1c0a)) (q (w 0x2d941ef4ef58dde 0xf7a5b2c2bf040e 0x2dd454f4ef7835e 0x40455a86a696eb) (w 0xad615a8aa6956b 0x3be6457834d112d 0x5400880130fc5 0x11ac76c837a8fc7)))) (q (q (q (w 0x367600a8d9c9df7 0x211e33288470d91 0x24fa199c333114d 0x246277ec943147e) (w 0xf1474f4eff9d4a 0xaac5b78c189d3f 0x24ac42481090ab2 0x14742218abc8557)) (q (w 0x15a46f888a308a6 0x212454187a90556 0x152a155c88114e6 0x1834369899501f6) (w 0x25341558537082a 0x2204424880d14e6 0x24ac6588abb147e 0x16b467d83d3147e))) (q (q (w 0x734136824a8557 0x1d7c3bb8b3d0c9e 0x1a1c4a6860f030e 0x29f43818abb0d0a) (w 0x24ec2d686010ad6 0xaae155884d110a 0x25b44ca81ef0c1d 0x21244068cb1129a)) (q (w 0x1d5a440ccdd181a 0x14c429784250b36 0xc3c2e880bf096e 0x2204468835108aa) (w 0x144c07d80fd1be2 0x245449586e714e6 0x16b469b8e01147e 0x152c18c86d88eaf))))) (q (q (q (q (w 0x18042d687071af6 0x33ec15587571276 0x1d5e6528cfa8557 0x24ec48b8ee511a5) (w 0x3bf43ab82aa9103 0x5d418f42ab8b5a 0x80c312475782ee 0x1bec35886fe94e7)) (q (w 0x39c14080748d63 0x281a606c30f061a 0x292460a85db082a 0x1d242908be0940f) (w 0x35fc17b83a10db2 0x31fc30086ef0de2 0xc1a290ca3903ce 0x30661a282e90182))) (q (q (w 0xc3a69bca0d0ddd 0x350c03a4efd86b6 0x11e40dd84af1a87 0xd6c026875508f6) (w 0x90c2b983ee9e03 0x3c0e04a80910596 0x85e78182170485 0x3c0e5068585124d)) (q (w 0x281a08dc11b1df9 0x249c2d7c5850b5e 0x11da503c91b1262 0x90a782c44909ee) (w 0x1d2783c20f0596 0x11e42578f099d36 0x1d5422380e108f6 0x3fc0ca81b50116)))) (q (q (q (w 0xd6c0268ab90236 0x35c08340ff8c62 0x2c2248f011e17 0x1343188f0701fe) (w 0x85a07fc11b06b6 0xf4215807505a2 0x3c067858efc842f 0x380c37f8d37140d)) (q (w 0x104403a85030962 0x85c14e847903f2 0x1340498cf3007a 0x1d54070808501fe) (w 0x46c1ad8f01036a 0xf400d8450807b 0x3c0404981b5010a 0xf607f811b009a))) (q (q (w 0x24c2042c1f51abd 0x3c0c297411b9a6e 0x29ec48742178a26 0x1f9c56485e0853b) (w 0x29ec21d8927141a 0x46c14e811b0fc2 0x114631c86dc853b 0x1d201ec0ff007a)) (q (w 0x6ec3aa40ff999a 0x1f9e1ad80e10eab 0x18dc27b850d0dfd 0x11d6215847908ea) (w 0x27dc23a8e4d00e9 0x3943f3808504d6 0xd6c01e812d01ae 0x392436e4475809a))))))) (q (q (q (q (q (q (w 0x27dc23a84470a1b 0x3943f3808504d6 0xd6c01e812d01ae 0x11142e84475809a) (w 0x7d469e8012940f 0x1344fb85d09593 0x333601e8b19036a 0x85c2ee8a0d1235)) (q (w 0x2ccc31884509a7b 0x3052228c04d199a 0x34f410b890f0a8e 0x221a08dc29d0236) (w 0x1d410bc1f905a2 0x18c4224847b09ee 0x143214ec7e7009a 0x27dc1ad812d01ca))) (q (q (w 0xa7614e803d009a 0x15ec0ce80bf0235 0x6d456480410822 0x39423a8451053a) (w 0xd6c09680d713ee 0x46e01e8b19009a 0x18c478380151115 0x1341ad812d01ca)) (q (w 0xa7401e8b19036a 0x27dc072850d0236 0xf41ad804d025a 0x11dc215803e8237) (w 0x13416b85051106 0x1346b0807506b6 0x3bbc121403f86b6 0x2b52096c35b009a)))) (q (q (q (w 0xf41ad80e10376 0x249c2c289e8853b 0x158c36e44519236 0xb5c73644758236) (w 0x122c32c44f786b6 0x11d431882168a1b 0x157c6a08db2842f 0x13423a86310ab2)) (q (w 0x19e451a45638236 0x1f9e407808b19da 0x46c2af8f050ac6 0x1343188ab91e0e) (w 0x85c03a847506b6 0x23c3f34563853a 0x1f9a407c6310856 0x203c7828563088e))) (q (q (w 0x2ae4783811b0abe 0x11d41ad804d0c62 0x46e14e821700ea 0x46e08d80d71df9) (w 0x3c1434884b30d95 0x111c75c45638a0a 0x6d409380d7007e 0x352444385630a66)) (q (w 0x85c03a811b05ae 0x11d43188f071572 0xd6c026803d053a 0x221c10681fe807b) (w 0xf416b835b1a92 0x2ffc5a5403f809a 0xa0c1fc871f075a 0x6d401f828104f2))))) (q (q (q (q (w 0xb5c6a488870a66 0xfe026835b1e0e 0x246a08dc1970ba1 0x283449389310b0a) (w 0x23e451188d283ff 0x4f46d7421799c6 0x23f42c788ee827b 0xa7628d884e8507)) (q (w 0x23c223ac513158d 0x10944864563876e 0x203e01685310fcf 0x221e59a8d690645) (w 0xdec445c3bd1b69 0x64400749e9875a 0x2442007c38106f6 0x2a2c40b49f78a26))) (q (q (w 0x2a2e6b989dc941b 0x22746d589770fa5 0x23f23e9c8a90b12 0x154c29d4a8b9516) (w 0x2b260cb812e958f 0x3a3a59ac34f1bc9 0x11ea5a5c71d0aba 0x2ccc2fa4bff89b6)) (q (w 0x7046a845f599e6 0x3242974af995f2 0x33b67758244999b 0x24467986c51106) (w 0x2b4c1b081c70126 0xf820e3c55b009a 0x1b165108ed31daa 0x4c00a8a131041)))) (q (q (q (w 0x2fb45534a218022 0x13a454c8c3317b2 0x9cc59587d295a7 0x2bec37886ef1a1a) (w 0x2b4c1348c5f03d6 0x277c4b787c50e52 0x1ebc3cd803114fa 0x1bb40088013002a)) (q (w 0x28d44db82970b6a 0x18ac3ec8bb10fa7 0x28d433c86250c52 0x4c02085330ba2) (w 0x2b4e2ea8011002a 0x1f642ea85d10fa5 0x1f4c75f88208fa7 0x1f6400a80130022))) (q (q (w 0x367456987b08fa7 0x2b4a5f6ccb115a7 0x8745814ad38d06 0x1f34378827504e6) (w 0x167c4a6808312d6 0xc44b786ef0b3a 0x2b4c5f687af0f36 0x4c00a80111442)) (q (w 0x131c3ad87ab0886 0x33845278abd0a3a 0xc450988211a1a 0x4400980150f5e) (w 0x2b4e51a85b512de 0x2c0e28e86070db1 0x2c3a5f6c5431cdd 0x1f4c40d8b0f8e2a)))))) (q (q (q (q (q (w 0x4c0088bb10c86 0x21aa3e9c6df002a 0x348c2ef88771016 0x7434084ef1816) (w 0xc43ec87d30c56 0x3a7c0088013002a 0xb8c2da8703159a 0x1f4e19789df0e52)) (q (w 0xc1c5ed899516bd 0x2ec434081ed129a 0x1f4c3148631003a 0x1e6c0188703159a) (w 0x4400980150f5e 0xcbc74f85b505c6 0x1b742e886250fa7 0x5400980410a66))) (q (q (w 0x206e36f8c610022 0x30ce03782571951 0x189269ec9dd0e51 0x1c0c3d88d418cf2) (w 0x18cc6394d518a66 0x1b6c3d84d5f8aba 0x14542128b929b57 0x33841718a669727)) (q (w 0xd3c1ad81df15f6 0x14cc121823f064e 0x5400980110076 0xa5c5fb894c9b5f) (w 0x1fdc38188070302 0x1ebc3cd8031136a 0x146c00980150022 0x18ac6ce41818b7a)))) (q (q (q (w 0x440208a3f1aa2 0x25aa5fbc013002a 0x1e1424d85a51712 0x1f144a681690526) (w 0x2aec4d986ef0de2 0x1894315801d14fa 0x19e414b83ad0fc6 0x14cc381870717ee)) (q (w 0x1043d7879b0062 0x4400980150f7a 0xc4687801c9713 0x4c00887af0f36) (w 0x18ac6674bf7802a 0x144c2108bf6999f 0x2fde37886ef02d2 0x169402f84eb1841))) (q (q (w 0x2a9c3c2878d17ee 0x1ebc0188d1b129a 0x4400e86ef02d2 0x86437880150026) (w 0x148457d4bf787a6 0x333c6d7834f0fc6 0x2fdc31582d71a92 0xec3cd80310a66)) (q (w 0x5400880410f5e 0x2e242e385c50026 0x1ec40c08ca5111e 0x256a0c0c5d50fb2) (w 0x1aa425284f1187e 0x333c00e86ef0d4e 0x1043d780310a66 0x256e00a80130022))))) (q (q (q (q (w 0x33a436884b3086d 0xb5c38f8509198a 0x171c2e2895b0d3a 0x189433c87030b5a) (w 0xec29987d10c62 0x4c00a80110082 0x1fcc0c084530baa 0x60600980150022)) (q (w 0x1b4616b86371589 0x1f46284863708f5 0x1fce5d4886b0bb9 0x258c0a9816d024d) (w 0x202c670835b06fa 0x269c1d68a7d0f8a 0xec005856b0b62 0x318400a80130022))) (q (q (w 0x1744691400b8302 0x1ef40c0837b04ae 0x4c00a80110016 0xb4413c823a8017) (w 0x14cc1bd800b04c6 0x5400980110076 0x446618ce106b6 0x60463080150026)) (q (w 0x2e0c08c6113a6 0xdec2e882570fa5 0x10429987b10c4a 0x2f7400980150022) (w 0x19e40c08c611b56 0x279c3e28975075a 0xb8c00a80110026 0x189201dc18118c2)))) (q (q (q (w 0x19ec3d88d9d0c56 0x14cc33c803b0fc6 0x4c00a80110082 0x60451a8c608077) (w 0xcbc57d800b0076 0x2e6d58bdd15f6 0x6046308d0d1441 0x54009826b111e)) (q (w 0x1c8201dc00b0022 0x2cbc0e283f313aa 0xd3c3838a21075a 0x31846d5826b111e) (w 0x44005803b0302 0x31842da80150026 0x9dc11f400b8302 0x18ac54386248077))) (q (q (w 0x5400880410a66 0x348c3de416d8026 0x16b42de81819612 0x1a7454287030f8a) (w 0x10429986250cf2 0x1ca400980150022 0x1a761db8a868477 0x30cc69147d38e52)) (q (w 0x2a1438187c50b5a 0x1ca400a80130022 0x258e3338eaa92b7 0x20842a38baf1cc9) (w 0x1f145ef894d16ce 0x34f414985ad0b8e 0x1ef44ad868312c6 0x1e6c01889b30fee)))))))) (q (q (q (q (q (q (q (w 0x1ca41db83350f5e 0x540098011079e 0x1f8a2a3cdab17ba 0x1f643e98547162a) (w 0x5b400e823b0c62 0xedc00a80130022 0x1ec400583cf0e52 0x5b60b687b08477)) (q (w 0x151e00583b70e51 0x151c58a816d1b39 0x1fdc0c08dbe82db 0x4438385ad079e) (w 0x8ec0058013002a 0x120a0b6c16d0fc6 0x16f40ae8549080a 0xedc0b6423b8a36))) (q (q (w 0x2baa005c00b0e52 0x441be815300de 0x1544639416d8026 0x26dc6098c608a8f) (w 0x1f8c4f1867b1b3a 0x1ae432147d3876e 0x4c00a80410c4a 0x2c3d880110a66)) (q (w 0x1a76229869d1b56 0x34f414985ad17bd 0x1fdc1e787bd12c6 0x1044f186790c4a) (w 0x4c00a83b707a6 0x1f4c3d880110a66 0x138c6e28b6492b7 0xa4c2da85c70f8a)))) (q (q (q (w 0x1a043de89631a7a 0x18a400e87f7196a 0xc433c8625079e 0xd241e980410f5e) (w 0x14cc1db800b1762 0x36ac5ee87b10fa6 0x256c410869d0fb2 0x278c00980150022)) (q (w 0x1f14619881a803b 0x9ac57d8ca5156e 0x54009801d0e52 0x2c6d58bdd0022) (w 0x27fc6ce469d8cf2 0x1ca434e87e30cf6 0xa4457d469d803a 0x4400a801304d6))) (q (q (w 0x74394800b1762 0x2c246918b3684d7 0x1c0c1d685ad194a 0x9ac3f1869d0e0a) (w 0x1f1200ec01d0e52 0x4434e801d12ae 0x2f2a00ec0150026 0x74447800b05ea)) (q (w 0x2082135cdab17ba 0x2a9c6708e191c16 0xce41758acd12ea 0x171c630826b15f6) (w 0x1c144dd87070b6a 0x2ec43d7879b0062 0x2f7400e888f0016 0x4400987c51b56))))) (q (q (q (q (w 0x1f141de826b802a 0x1a7600a80130022 0x190c0698e2f08d5 0x15e408786590966) (w 0x95c6918293028e 0x3e46a28ce0821f 0x21dc0a9880700e2 0x2c6d58257021e)) (q (w 0x104299862515f6 0x1ec400980150022 0x190c6d2857a821f 0x3bec24c8e2f0a6e) (w 0x51c039827702a2 0x43c0b682630e8a 0x2b4c1be837b18c2 0x2f7400e888f0016))) (q (q (w 0xf0c394869d1b56 0x14cc3128afb075a 0x4c00a80110082 0x2a6c3f1410f8f62) (w 0xdec31787bd1de2 0x43c33c87030b5a 0x540098011075a 0x7ac1d1410f8d3a)) (q (w 0x1bc43778a3902d2 0x1ebc01889cd0f26 0x1a741b6800b1762 0x171c00980150022) (w 0x223c08787070e0a 0x1544665416d803a 0x190c140830d08d6 0x1bc2f782930cb6)))) (q (q (q (w 0x1f8c69180ed1de2 0x1fdc63087bd02da 0x19e42d686250b6a 0x2bec08787050e0e) (w 0x5400880410a66 0x36ac3d8800b0026 0x2a52076c69d0e52 0xc438084c917da)) (q (w 0x4c00887af0f36 0xb8c5668e9f002a 0x2f740058bb10686 0x2af4068410f9b56) (w 0x1d8464584c70a52 0x28643a48bdb129a 0x7b4580830712d6 0x2b34087809718be))) (q (q (w 0x1e6c0188e9f05c6 0x4c00a80110f5e 0x3b41a1801d111e 0x2c5d88dab17ba) (w 0x443178180821f 0xeb434e80150026 0x43c38185ad0e0a 0x43c14887e2821f)) (q (w 0x3b60058bb101da 0x18a43ec86011465 0x2c544e68d9d1432 0xae43d7879b0062) (w 0x2c5d883490152 0x19e42e380410c4a 0x3b41db870713c6 0x14cc00980150f62)))))) (q (q (q (q (q (w 0x2f7400e888f0022 0xf3c320400b9b56 0x16f43de800b0fc6 0xedc383826b0b5a) (w 0x5400880ed07a6 0x1614532400b8026 0x4e689837a8023 0xdf200ac0e70a75)) (q (w 0x760a98e67079e 0x98c4ac848b0461 0x1c4459b801d0122 0x335c13c80750e1e) (w 0x1b04070801303b2 0xc3c06b830d18fa 0x1a6a00ec6fb06b2 0xc629b853b0966))) (q (q (w 0x303425986e30a6d 0x10637d86ff0dca 0x1bea076c4b30a6d 0x1fdc44e410f8dca) (w 0x2b9c403416d8fde 0x1b6c494816d121e 0x3ac1be83ad0d82 0x74020810f061e)) (q (w 0x226200ec6fb0e1e 0x2541e74041884a 0x5b61ad89b0821f 0x60638182970e0d) (w 0x8c601a803700c9 0x4d428b83fd0a61 0xc0c0b28b5684c7 0xe0f380031972)))) (q (q (q (w 0x1f420ebc1d70425 0x2d9a109c55f009a 0x1d2135ca7d0a86 0x9dc16d427981ce) (w 0xb6e2528a9e8573 0x25ac3e786890dde 0xfca181c94d0eb6 0x1c2c4a6446b8e2e)) (q (w 0x16f449344c797de 0x17e428485668a67 0x1a4400546418bf6 0x33b412146938d26) (w 0x1a7631a855b00a2 0x1b960e0855f1631 0x1b1a385c3c907e9 0x1962388c6630a0e))) (q (q (w 0x1a2c33186cb0952 0x1ca61018cce8953 0x2a3a2c5bd14f9 0x39d2046c08f011a) (w 0x15a2047c34f165e 0x15323cdc6db1c7e 0x183c36987f7109e 0x17cc14e85488f5f)) (q (w 0x18bc491429d8e02 0xa763d7829d0d52 0xa722a4c0f9100d 0x188c60182430562) (w 0x2c3cd843b03be 0x104c0288f070896 0x12b46d98537061a 0x23c259834f18fa))))) (q (q (q (q (w 0x22e045808c853b 0x22c20986190539 0xc3c18680df03ea 0x23c25984ad069e) (w 0x18ac16b823c811b 0xa7633d8940847b 0x35aa225c33b1149 0x1c1c1d6837d077a)) (q (w 0x4f416e45f3966e 0x2c6c03a84950016 0x12b466c85cf09aa 0x7d42f985810afa) (w 0xc3c18680eb0502 0x1c5c38a808d069e 0x2cdc700413d8df6 0x24458942dd9bb6))) (q (q (w 0x15ea009c01302a6 0xb7463580130556 0x1bb4186828119b2 0x23407080d7010a) (w 0x1c5c1a7813d0db6 0x39ec1a7830f0df6 0x246a009c13d09ee 0x2a042c90d174e)) (q (w 0x3154152813d8792 0x1a5434b800a854b 0xb761e4837a8557 0x22a27bc20d03b9) (w 0x104a2f9c30d03ea 0x7d433b808b095a 0x223446e46198502 0x20e43fe8917121e)))) (q (q (q (w 0x1864186479b90e2 0xf40098439069e 0x186674e80d7011a 0x1ebe298802d1559) (w 0x1e6e23a80850f36 0x11d43cd87af03a1 0xd02042c1df010a 0x2146018ddb04ba)) (q (w 0x1044703861f0cbe 0x23401e80130872 0x17cc30c8e9d017e 0x2161a78e9d01ae) (w 0x228a1a0c28103f5 0x1a5c15744118cf6 0xabe005821104b6 0x10e6223842d08e5))) (q (q (w 0xee0f9803b1bd1 0x23822f9c71f18ad 0x97c1c0461994fa 0x34544bb808a8f37) (w 0x1ec62dd8c3c8f5f 0x293a06ec0dd0115 0xf3437c47bd88ea 0xdec0c883ce8f8b)) (q (w 0x135c32e41918702 0x10744b544d78cb6 0x24c087441d826a 0x19763028208821f) (w 0x2a3e8cc011805 0x2a3e9c68d0d1e 0x17423ecc4d9032e 0x36c04547e389ba))))))) (q (q (q (q (q (q (w 0x206e2d88a3e81b7 0x176a410c7170df9 0x385a0d0c5dd0342 0x383458a488f86aa) (w 0x226a44cc909120e 0x1c7c1fc40418082 0x170c24f495b8382 0x92c3c487870106)) (q (w 0x294446447878982 0x16f448f4963918e 0x288621d8a729363 0x1bea05ec0bd0115) (w 0x26dc48e470d8e1a 0x462d880109537 0x25dc64089790ba1 0x1b6c5314977829e))) (q (q (w 0x3a2531c537082a 0xe3429f89771d5a 0x743868a630ab6 0x10d200ec6fb0e1e) (w 0x1c3c495870d0b6a 0x14ea00ec01d0df6 0x7437d8e150dc6 0x14dc37186fa803b)) (q (w 0x384200ec6c1003a 0x1892074cac71d16 0x13426944358d26 0x134e6168aa50996) (w 0x2fec2698e850af5 0x1b6c38e8ac70aa6 0x134e3608e111a8e 0x119c76b842f0115)))) (q (q (q (w 0x351c05c84d31bca 0x2b1c70886eb1c2a 0x912217c6c10aa6 0x10bc6ba44d383e6) (w 0x3a453c442f8db6 0x1b04217836106ae 0x5447088d74885f 0x1b0400e866f085e)) (q (w 0x25428841518db6 0x1c6c16b85570d3a 0x10be31a835d1852 0x1b041b0835701d1) (w 0x1b042a987190dd6 0x1a6a074c1510c6a 0x14dc29d8d470862 0x1fc040868882a3))) (q (q (w 0x206077880680ff 0x30b44218beb0cb1 0x3b1c5648af88a23 0x234a387c35f0382) (w 0x13a45ec8d0d18be 0x204454c8abb0302 0xf4c0848885109a 0x13a62ea861b1212)) (q (w 0x1d84553876f17a1 0x2982068c0d10eba 0x6045ed80d102ce 0x5840b485dc81a3) (w 0x2a9c3b98bd08edf 0x1dbc1d487930f32 0x3446f5830704ea 0x424442884d0302))))) (q (q (q (q (w 0x3a7c5ac894111a6 0x3434469832f05c6 0x14945ac894107a6 0x279c27485d50c36) (w 0x3465ac85d50aca 0x234a085c1810215 0xce419788bd007a 0x34c2274cb591282)) (q (w 0x186c085429f853e 0x15644a1891707a6 0x24ea3b9c5d501a2 0x77c0708e811472) (w 0x25de1a88c59061e 0x12e43b587a50885 0x17742ed8c1f035a 0x78225ccc171492))) (q (q (w 0x7861838531183e 0x22f40f0852b1729 0x245c442884d1022 0x1c220f0c8d31af6) (w 0x2d22384c3c3159a 0x1e96442884d10d6 0x1dac05f8cb90989 0x11040ce81ad024e)) (q (w 0x13438487a50b66 0x12e42cb81e106b6 0x25dc46982e31bc2 0x2134408861b182e) (w 0x17541e98109110a 0x13a4077877308a6 0x2f0c07d8d7b0b6e 0x3460688559122e)))) (q (q (q (w 0x18320d6c5d50c35 0x78636986ef0a4e 0x22a220c5131369 0xa7c1f94145828a) (w 0x1354207429f87f2 0x23f40d588a887f3 0x6fc1b941ab9262 0x103e0b5879a86e7)) (q (w 0x2bc225cc0fd14a9 0x34d448644c58a2a 0x2432274c8a91182 0x41a293c8c11a66) (w 0x5c0a94107802e 0x40e00c8102802f 0x54a0aac01902a9 0x2ac04540198032))) (q (q (w 0x2e605c808a8157 0x22a0a7c14f0115 0x36404540d781ae 0x35606a808a81b3) (w 0x22a0a4c1490115 0x37c04541438286 0x37e1508e1a8117 0x71a0a9c6ed1aed)) (q (w 0x2e844dc41c79c56 0x16ce1988b648543 0x1dce49884ef1285 0x183c30681e70839) (w 0x1e0c104441d932a 0x1b4c36b852892ef 0xba406283068a53 0x1a0c1dc87049373)))))) (q (q (q (w 0xe540f78a6a94c3 0x1fec4e68704872b 0x298e62d8cd11432 0x2e9a556c5a31999) (w 0xa345534ac983d6 0x14a462e44c98992 0x35a44034ad383ce 0x38ac029870e95cf)) (q (w 0x882575c5531852 0x1b6c47142218ab6 0x2bc63058c8e8ab7 0x3754461803d1129) (w 0x156c474832f0676 0x156c474833511b2 0x70438f816c95f3 0x276e2e189da82db))) (q (q (w 0x30ac365871f1739 0x6c257dc62b05ae 0x1b4c50241b182f2 0x10745ca87409627) (w 0x18523a0c05f094a 0x2d2650c8b1b83de 0x8ec5e980051809 0x33dc461423b8a36)) (w 0x2d5e47588d912aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,13958435557536798704387263746931818500),(4,2767335909264548052996),(5,13825851550),(6,1787954343518199842),(7,131404525953194),(8,508960090314416201),(9,9335119981415266427049),(10,118761551470749),(11,981874339568910491),(12,981891931754954907),(14,139104932937947),(15,292768064398008357),(20,5503574089),(21,3136239257296285614109),(22,68725584338964),(23,46732801286169),(24,1067471873238204571),(29,8560068465856640999560),(30,905329640121639065),(31,596757225156414555084433989785),(32,954873082366435352),(35,145138219417609),(36,145140366901257),(37,136904634491092),(39,11275534473),(40,13423018121),(41,13423149193),(48,15089778950057228369924),(49,319523),(50,30789882658838),(51,1000289404063883448084546781216),(52,7584178218),(53,2515206976177037316018260806860804),(54,423388398255464474),(58,13691617436),(63,1648379043718709279),(64,1237083),(65,14942214005766452543494),(66,594282856382804851002612981913),(67,35738087784470),(68,30789681332243),(69,959373385405841557),(70,8744797139563191902377),(71,959378883769442473),(75,68724644552745),(76,61029204221977),(81,6510207001),(82,1071986469458370723),(83,6789217021240908742693),(84,562985691710423069),(85,13020446739),(89,1270064574820999191),(91,46734747664413),(92,106663500800149),(93,1269911),(94,873787398487720084),(99,4611938249146934468633),(103,10182836931263069331474),(104,8855414542612864827489),(105,11476992165),(106,873787398689071253),(107,873797844385079445),(108,959373384130699413),(109,873797844385112213),(110,959373384130732181),(111,1157557611157397679),(116,1121524965176991913),(117,116558635663509),(118,130306625151181),(122,30789681274905),(123,3136306820637551632425),(127,61662338058802992224895112),(128,7584079951),(129,13087473815),(130,10604445847),(131,10940039319),(133,563003286044188736),(134,807162598313352098548126261257),(135,13893107903),(137,3136198711703888928790),(141,123160269275287),(142,1153027619291398254),(150,574473698879504697858763071641),(152,7969822190145497145480),(154,14499438098204019703812),(156,131952670105653),(158,927847638929727662),(161,873801142919995547),(162,986394981894955163),(164,873801142920011931),(165,986394981894971547),(167,986394983572717723),(168,8634062633576015929516),(169,8265096213708481208413),(170,981891933634019483),(174,127961291594075644193300841144209903845382),(182,8892344059559786389657),(188,270367),(189,981901275388715101),(190,53881573171235),(191,131957100691550),(192,770095),(195,876612),(200,105565667049642),(208,18777313066954025293598654321611816964),(211,436900846605934617),(213,9298167925029462835233),(214,131948912320607),(215,10625756950164884652056),(216,1297089473536073756),(225,105563922063512),(226,1008894837821505688),(227,5050916748534385537701193484411033),(228,67706930308417389077921940),(232,954869236425367636),(233,1324083582100373543),(235,95668787273893),(237,95668988608679),(240,8389304403),(242,4362510367),(244,528130862587728608763308392004059899494404),(248,10773132750418941878306),(253,94569275629730),(254,1121528813467279513),(255,1135030266031145053),(256,129758144454851),(260,1324083581899038754),(261,815247751231381667),(265,8892344063958369771673),(266,126455515512999),(267,1080969475765698582),(270,62128917127216),(271,1080992567657357396),(272,9187564043775197585561),(273,30789480030244),(279,9445818439365110915232),(280,3758530567),(282,9445746396066469241033),(283,128655746220095),(285,449190338513354753314235087657694222483462),(286,72846303896839356083912868),(296,9150449851205470584980),(300,15436611678),(301,1058459173606678686),(305,973046563171566498791085359108),(309,5570519096),(316,959378882964062357),(321,9298113881829974696000),(323,616564265748172723577484288193),(324,752701396169895883961522225160),(328,7181082665),(329,1058466322647072955),(332,842226462806990930),(334,1117024657037189227),(335,77380107761787542193873056),(336,151101157320973956529621990269296633315334),(338,7600927858111322349730),(339,128656282918948),(340,120409275457695),(341,131407411994782),(343,71032915225967506482290846),(346,963151505596342741568137068550),(348,1080961229026320552),(352,11215908654132681343016),(353,4362510374),(354,14315105791298295660616),(355,11216124835161333661736),(356,9445602263283455598752),(364,7084405511049885106344),(365,508957890351472681),(366,106115422830751),(367,9298240000219713241181),(368,1080978823360118984),(381,441390150434840597),(385,11419219377298882363957982446861355185243225636868),(392,15436611647),(404,98967321321529),(405,1116991671687913513),(409,1116976278525190201),(416,130303403532450),(419,4169292959168036372505),(433,7584178250),(434,8707732500335073534116),(441,633897843965299301351253614749),(442,20770729060696013753853394523672068100),(451,4382250252102630294481007007933782284495273988),(453,265743167897608237),(454,1613931),(455,864793395117137981),(458,35737886433325),(459,2398355983549021437997),(469,878304192523108507),(471,102815948365978),(479,7583785007),(485,12886466746),(486,131957302050973),(488,13893099706),(491,68725986992193),(500,5192893617573409751573961408782527),(501,14462675240287337824262),(502,129205368479919),(507,1080992568866234560),(508,122610177892549),(513,45084607799346),(516,1468227909583437895),(517,3652793136153727483908),(519,1058448727709327517),(520,1053925883272618008),(523,382851053202726932),(524,4899495972),(525,12349513749),(526,973036890768858379079961853956),(528,562996688169050185),(532,11953868503918762827842),(535,616566986126437288467179774121),(537,112163609419970),(538,8892375605648435757214),(539,116561924366530),(540,70126220906305177406480579),(542,292763116193030185),(544,696399),(545,1468216364308684866),(549,1080947481573720121),(550,113263121064130),(551,1080992566852051016),(552,9298140914424935620640),(554,14966808735),(555,2535576055487524739163338091577348),(557,279253966578376745),(563,136901345747107),(565,9335065917328815751328),(566,614091105568215146606508966081),(567,1541591888941272553707278082113540),(568,1062978718233215141),(570,14631469139),(584,932356736383549611),(591,1486240109874995269),(596,8892389116999288594608),(604,6308929567),(607,1541621599501957116888347532460036),(609,2271892347310466959826367002312710),(610,50033483948105),(611,118478788957243084837617670),(612,117572131562575955409108998),(614,114912388505794),(617,70124486732196270763696264),(619,129758144356522),(625,3959881766),(626,66524480446500),(628,623982232289603014095504850964),(632,12396644407632502292552),(633,960675323987496034489292357664),(634,970578844264804520998457376792),(635,1040424983753687203),(645,1008921229322191048),(646,1071986469458518211),(647,1080987069898653896),(648,76171182144862936817533125),(651,14499523693536048365572),(652,6577365011),(656,309517352129172953714269405188),(657,104466155413667),(659,623982232289476911651101114393),(660,382851601817575460),(665,138553095848031),(672,34088618868761),(674,45634497740838),(675,72846340934458636645220488),(676,745497),(685,16711630906),(689,119859653066815),(697,113262516822174),(727,8560194548499634413653),(729,1260122785107169316910862937662926802619858950),(731,6510231583),(742,15034212570),(743,15034212527),(757,1053958874460487732),(758,596759038692803510105420464289),(759,1085498367852109997),(761,8892344075503913148573),(762,633895426298168051824252756104),(779,1135039055815106667),(780,123157785346142),(781,131956428636255),(782,5704851476),(787,8634085149369223168093),(790,104466155430061),(791,901211),(797,1135006073419169829),(798,954862088324022309),(800,633900262407274883261364699288),(803,90069069184355891866329122),(814,1324112719359836199),(821,139104396091548),(823,138554573168874),(824,1085498367852257482),(830,35737886408742),(841,132507192058014),(844,900812289283104805),(845,112161730027669),(846,41377109999037996752905982617736036521),(848,7379454280955094016037),(855,7527086824326700425365),(856,16980517103),(857,8892407134146174632096),(860,16980517097),(862,8892398120349648748704),(864,16711901396),(865,131957100380254),(866,153823748380749204618213730662227208355844),(872,8892402623947866644649),(882,8301940162808614428822),(883,1053965472334954518),(884,138551351017535),(890,4612194960923569881133),(900,51680805011503),(901,9445602263283522601119),(902,16980582641),(903,9187491977383724130440),(904,77380144857965714686615757),(916,8892389116447317893159),(917,10201006085),(918,9297969744653746905126),(919,30788473266184),(920,14647012050793696116740),(921,12349513835),(922,14794586003383372529668),(923,14942159955973048942596),(924,18776927656597554358921924727409786884),(925,14794631044877875544068),(926,101167217803285),(928,126597835794832815154867041431360632832004),(929,3252489),(930,745531),(931,9445602264933326889115),(932,14610163604140780027908),(933,14794640053176776130566),(934,14942204997467551956996),(935,3186987),(936,132507057873052),(937,119860995285076),(938,534850852614991881575043637396),(939,30789681291295),(940,3219749),(941,15089787958356128956422),(943,3219755),(944,3252501),(946,3186971),(947,3219739),(951,53332622680093),(953,9298240000213807407177),(955,3219787),(956,3252517),(958,6577365069),(960,279253966578393135),(962,3219805),(963,15786103801519406409080031750452805638),(965,7181344845),(970,3219773),(973,129205166956698),(974,544971293200793622),(975,3219781),(976,3252549),(978,2676241886442851545952384376231847580087320600),(980,3252551),(982,3187019),(983,1058467972921122978),(984,2535541389538946340427346286264324),(990,119860995276825),(991,68725181472797),(994,1153060608935805085),(995,3187055),(997,842268249215500451),(1000,1058469622188441759),(1001,132507192090782),(1002,8523323606392395554974),(1004,122608902586519),(1005,1058472919582498986),(1006,12080996517),(1007,837769048171569300),(1008,5704826902),(1009,131406673731742),(1011,1135017065582338117),(1013,9187564034978299257016),(1015,6510256153),(1017,1967626492089252924174547663650822),(1019,745534),(1021,20770911632097239023560502220918145028),(1023,77380144857966264442429647),(1025,105565196378164),(1027,745494),(1029,6510305305),(1031,9298059783108572102676),(1033,3758506015),(1035,4362485785),(1037,62129588412507),(1038,102266125508775),(1039,3320792278522405650501),(1040,139104060448961),(1042,160532120567848),(1044,130857655943341),(1046,1058466322244468931),(1047,126456723619992),(1049,71032472549158379721228440),(1051,131945355190313),(1053,9298240007917838893258),(1055,1071985917353828522),(1057,76171182144862936817508547),(1059,9445818464107142906029),(1061,8855509141296394911912),(1063,119856968712215),(1065,15705358533),(1067,1080995317645312223),(1069,14462675234789779685392),(1071,1058468521871622306),(1073,532511),(1075,69516112662215539636289564),(1077,193137990638882247014594314246),(1079,188186834760201105790816354310),(1081,14647097636781016793092),(1083,981897980142665818),(1085,237709877973728782491456970780),(1086,1153027620029792431),(1087,119860995530849),(1088,1080992567657922672),(1089,72845197051658138817970329),(1091,837753097735831590),(1093,12886425663),(1094,37783101236977822825758724),(1095,815244452293746841),(1100,8855491107657438675016),(1187,136352327729215),(1188,136352328220729),(1189,8892402629445357707420),(1190,14462598659850004201478),(1191,1582191371073917402547305542893572),(1192,986402131136774339),(1193,1008922878186094661),(1194,8389140533),(1195,901179),(1196,139104127639708),(1197,8892344059559383793817),(1198,1351778),(1199,14295400517),(1200,77379554463061318086918296),(1201,954873084245794868),(1202,14351864145614343290884),(1203,4161183769),(1204,6510043167),(1205,14499483139698522718212),(1206,579387977797812130688010534940),(1207,794655),(1208,8744815139666842198179),(1209,8781713157804248031390),(1210,34088618967065),(1211,1819479540909793314),(1212,120409073901722),(1213,828761843413196851),(1214,8264952076524132671509),(1215,9298240007367009075354),(1216,130305752391836),(1217,1008889885857923154),(1218,7382851658),(1219,12147916837),(1220,117110136406169),(1221,1085496718316355754),(1222,128654941421636),(1223,7382851626),(1224,1071985917487964323),(1225,53330676228116),(1226,1769969080590188548),(1227,53881774612516),(1228,4362510361),(1229,12886425694),(1230,6107602949),(1231,98959805005829),(1232,70124486750212318741995656),(1233,3252519),(1234,9445818439364506886304),(1235,6510305342),(1236,1826878),(1237,118761551667395),(1238,46733808017433),(1239,696325),(1240,15436824671),(1241,925775),(1242,671823),(1243,794686),(1244,382836758209134611),(1245,647230),(1246,122608432963758),(1247,118761551667401),(1248,8781690621113876734121),(1249,1958111),(1250,663631),(1251,6510207008),(1252,131956429430987),(1253,1736709),(1254,14352066847730554765318),(1255,30789882642452),(1256,508960090515644448),(1257,1564769),(1258,8892199942721839112352),(1259,8120606725),(1260,8389140539),(1261,6107439135),(1262,770113),(1263,794689),(1264,983045),(1265,901185),(1266,4095469952427918483488),(1267,794683),(1268,12886294591),(1269,1957982),(1270,72241877839983394625495176),(1271,70126220433344742958710806),(1272,68009936495060139323367574),(1273,50583239729188),(1274,8892344075503443386521),(1275,123159530176595),(1276,16980582625),(1277,77380144830941916288123055),(1278,9445746397715736567965),(1279,16980517057),(1280,14228742341),(1281,33853833938201710994522118),(1282,6577365065),(1283,8265145758253057597598),(1284,68725651284021),(1285,1153027619291398207),(1286,6308765721),(1287,12550750271),(1288,10994759399378321236002),(1289,8389402709),(1290,7121298993149453263001),(1291,1663350721258835474842090330963972),(1292,14315015698961427202052),(1293,563003284097818649),(1294,13624737991),(1295,116559507513384),(1296,1071984270165729319),(1297,35738289086486),(1298,62129789739081),(1299,837768498012176421),(1300,737845815053625575022625390626),(1301,1751945887061426180),(1302,119309159661721),(1303,12148047893),(1304,4899495944),(1305,6577299529),(1306,901217),(1307,7584178273),(1308,876580),(1309,6174711828),(1310,131955422748872),(1311,7584178270),(1312,6577365042),(1313,12483723315),(1314,6510092319),(1315,1564766),(1316,6174711876),(1317,50583239802953),(1318,62129789476905),(1319,6308904985),(1320,7181344841),(1321,9298212961028018126922),(1322,6308929558),(1323,252230719546662932),(1324,101167217844387),(1325,11216124833512066236456),(1326,6577340469),(1327,698093680531562549),(1328,7583834159),(1329,20771357862440284373129384134120095748),(1330,508960090515800137),(1331,3136198723250170396697),(1332,9150544432845831864484),(1333,32989107363876),(1334,8855500134100697309386),(1335,71637525768281353465749659),(1336,6308978713),(1337,1071984270166769703),(1338,51132458672198),(1339,1613922),(1340,136905305702624),(1341,6510305302),(1342,770107),(1343,1004412131129745566),(1344,58829375422499),(1345,14610172612439680614406),(1346,7382507579),(1347,1957950),(1348,53880633597987),(1349,138553499058300),(1350,1564782),(1351,61028600242249),(1352,1135006073419169890),(1353,1062978709038260277),(1354,66524614664214),(1355,116561924382917),(1356,68725987065885),(1357,123159932780606),(1358,427885949964443656),(1359,62127776210985),(1360,986405429940093114),(1361,14647097638430284234756),(1362,128656686538949),(1363,14351918195407746891782),(1364,58829375496245),(1365,15705358435),(1366,562996688168656921),(1367,35738087784486),(1368,136902151151780),(1369,8633941019887496151101),(1370,62129789616207),(1371,123157383282747),(1372,70126220762172394527023240),(1373,31),(1374,6308806681),(1375,1459212463857270820),(1376,460536666566192133118213062684),(1377,138552692867132),(1378,72846562326919315621159088),(1379,136904298897556),(1380,46734143496233),(1381,11476516971),(1382,61026653847599),(1383,138553901711419),(1384,123156108107928),(1385,46733002711075),(1386,60755311598650549368701076),(1387,129205368479907),(1388,7382769755),(1389,8302034751047589240992),(1390,138554169589859),(1391,1071986469458534605),(1392,1541621601013594069809542570573828),(1393,68725651185693),(1394,7121298997543741030433),(1395,102264782676026),(1396,8389402715),(1397,9187564039926906888345),(1398,855786745148768419),(1399,62129789706317),(1400,29924345512703687286759474),(1401,864788446912536744),(1402,9445746381771072995485),(1403,9445818464106941358256),(1404,110513401315385),(1405,596759038729724008855957414057),(1406,745542),(1407,68725986730013),(1408,562980743303954461),(1409,7181197362),(1410,9445818463007429746864),(1411,9445818460807802511536),(1412,129205368479917),(1413,9445602261634255134873),(1414,252230719546728493),(1415,139104396075201),(1416,633900261816965556605950689473),(1417,5704933449),(1418,7584178238),(1419,8892344072204908503199),(1420,65289410719595254227607702),(1421,4563836973),(1422,122609439637699),(1423,123158188736570),(1424,1085498367852232860),(1425,8892402629444485013660),(1426,136351925076062),(1427,131403384914083),(1428,1008928922883293336),(1429,4464440855001540362265),(1430,92369178271801),(1431,117110337872029),(1432,873787398823288983),(1433,8560293671679284551816),(1434,106115020202153),(1435,15034171487),(1436,98967321780281),(1437,14499375044511104409618),(1438,1486237360290619461),(1439,382836758209175577),(1440,50583239802957),(1441,53332018872397),(1442,925713),(1443,3959734294),(1444,117268608713992147396853764),(1445,1121520015763841193),(1446,7181320242),(1447,6510329873),(1448,3468397758508429402131),(1449,109958746873863),(1450,16913473660),(1451,76170296588533766762471482),(1453,6577414194),(1454,1582216135013560243774555336785924),(1455,6577102889),(1456,981877084320907317),(1457,62127776063529),(1459,3959881750),(1460,9445854489604955480217),(1461,139104932864193),(1462,53332421550100),(1463,8855491107651666583633),(1464,70729539901773598943952916),(1465,15436873790),(1466,309519165517875364508916326404),(1467,671751),(1468,436900847008981065),(1469,9445746397715535241369),(1470,6308716575),(1471,6308765755),(1472,136352327213109),(1473,864793395116884020),(1474,14351949740946371952644),(1475,679972),(1477,118780540864369113610452996),(1478,7584178235),(1479,7181156399),(1480,128657827389637),(1481,68725584339017),(1482,4563836969),(1483,14026678382),(1484,360328106927792153),(1485,2693476862731758125081),(1486,123159329726664),(1487,6107414559),(1489,1071986469458256035),(1490,1080992566315180096),(1491,5704851492),(1493,50583239565331),(1494,132043682994921191422674445203847115751428),(1497,136355146301539),(1498,30789077336081),(1499,14757827639718455787548),(1500,46734747705364),(1501,77380144848943669944123561),(1502,1080992568462663776),(1503,12027646474113857896470),(1504,14647160697073082892357),(1505,6510256150),(1506,1080992565509873716),(1507,128654940856372),(1508,7449755727),(1510,8389091381),(1511,6510313503),(1514,98967321247761),(1515,68725584134173),(1516,1393928617095493418544923586083010435929391108),(1517,6308405267),(1520,1947341606001797778061369811271684),(1521,68725584175133),(1522,153820591362847167424425154577499483668486),(1523,72846562344937564031951017),(1524,8389091373),(1525,130305551278274),(1528,279807697474833153467206565894),(1529,1342130966160039973),(1530,62128782966847),(1532,105564391546937),(1533,98966449619093),(1534,30789882683399),(1535,72241877984116177035141256),(1537,14698496159),(1539,423388398255448090),(1540,62129789575241),(1541,508960090515644445),(1542,1067470223366881461),(1543,9298239982624574505070),(1544,2287662005008608698387),(1545,16980517089),(1546,6510305350),(1547,6308929606),(1548,544964694386090003),(1549,2292152470062705267505270049783812),(1550,62129789313065),(1551,6308798531),(1552,91882531615195633285431336),(1553,6308831299),(1554,50583642480708),(1555,8191340774156578226328),(1556,1121528812863496361),(1557,77380144857966264442167465),(1558,13624737989),(1559,118761551651016),(1560,499930348118155272),(1561,1139541563380555949),(1562,62127776047145),(1563,35738289111057),(1564,68725986779165),(1565,8389402701),(1567,7583703087),(1568,1116991673835913278),(1569,423388948615307290),(1570,7181393970),(1571,7382720591),(1572,116561654915089),(1573,16980582593),(1574,292764765661798420),(1575,68725181423645),(1576,4899495958),(1577,914434009946566418066521127126900178807734276),(1580,106115020128409),(1581,68725181521949),(1582,5503361059),(1583,8389042221),(1585,8707921659766498492578),(1586,105563317805113),(1587,445889352217042980),(1588,963140927015837297791067095046),(1589,1067481767097942170),(1590,123159530963028),(1591,9445854494552757969056),(1592,126457663250629),(1594,382851052867067929),(1595,12550619199),(1596,75264524574546076341141640),(1597,138554371817629),(1598,117110337872025),(1599,7181082669),(1601,6308929561),(1602,1724175665335251888982071854546948),(1603,745537),(1604,54431530385428),(1605,1751954682080706564),(1606,7584178267),(1608,8389140525),(1609,445903097857089556),(1610,382851051658977300),(1611,831929559864841930209755471897),(1612,1062978720179380399),(1613,1085497268340482223),(1614,3758506031),(1615,1013427027838517396),(1616,292764765661839405),(1617,8744815148463941968026),(1618,16980385985),(1619,71939609532131683140452521),(1620,1139541563380416668),(1621,30788473266196),(1622,508942495779274799),(1623,7382769743),(1624,7584096335),(1625,5704753181),(1626,382841706615603229),(1627,5704917069),(1628,30789882634260),(1629,292768064398032925),(1630,106115020071065),(1631,7583948862),(1632,4464494904794943995929),(1635,1541621604640814286542195166150660),(1636,6308904991),(1637,8302034751046783852729),(1638,414377900465430553),(1639,8892389116447317893286),(1640,8389304397),(1641,6510313552),(1642,3959881753),(1644,1080994218401947820),(1645,7382507551),(1646,62128917225549),(1647,1067454278904684692),(1649,131954281152575),(1650,5),(1651,8892344072204908503200),(1652,9445818456959444754633),(1653,1468226810340245570),(1655,954868684320129088),(1656,954870333856481429),(1657,70126184012814281074090120),(1658,306275564543836180),(1659,118761551470745),(1660,14497259618),(1661,131957100634304),(1662,8389353557),(1663,1085494517682479270),(1664,118761551593493),(1665,878300893853974677),(1666,8389353549),(1667,959367887847719065),(1668,7859195713916340969522),(1669,4362412067),(1670,117110941851801),(1672,901167),(1675,68727060938797),(1676,831929862096305842715839930413),(1677,925743),(1678,101553938244177959315898416),(1679,7584047183),(1680,51682549948447),(1681,1058467972921122988),(1682,139101845414044),(1683,101167217746073),(1684,130304880107693),(1685,72846562344937562890952873),(1686,6789217065226944659604),(1687,123709353566356),(1690,4464440851152175808532),(1691,123159933780093),(1692,633898146676441610717519790248),(1693,88517196365904),(1695,1157548814259364036),(1696,1044962120431878255),(1697,7527100343922078220436),(1700,72846303896839356083912840),(1701,1135033564565053525),(1702,8892402629446632571036),(1703,1947341606001797800579367948124164),(1705,128654940602420),(1706,138554169589828),(1707,123709756498079),(1708,954855487160614965),(1709,69516260236168129312702492),(1710,1053945128685944986),(1711,9187564039926101622920),(1712,72846340749793457857699976),(1713,68010268680583499793031353),(1714,138554169589796),(1715,136354475212895),(1716,102264782405655),(1717,954865385785245754),(1718,1080992565510340720),(1719,131956428636222),(1720,15436873823),(1721,138553498501215),(1724,116560715472954),(1725,131955623329875),(1726,8855392020768249675860),(1727,6577430605),(1728,72846562344933714600403120),(1729,102265185853589),(1730,986407079945781434),(1731,9150666026737168875640),(1732,9150544432845831831593),(1733,959377234703098004),(1734,860290344910356643),(1735,9150593983987880329397),(1736,9445818439364909588640),(1737,129758144192687),(1738,9297915686061095739445),(1739,128655343255610),(1740,72846451614928575923609761),(1741,138552693194835),(1743,1135006072345428030),(1744,99517144965268),(1745,113263121064133),(1747,70729244834918368939991101),(1748,1135043458022932600),(1750,128655746121796),(1752,414377900465627165),(1753,1040442578087477443),(1755,1062954527165358244),(1756,53332622811205),(1757,131957100691567),(1758,105565196886075),(1760,8265096218102433816648),(1761,1053947878404079679),(1762,4362559513),(1763,53882445512727),(1764,6577152056),(1765,9445782428162425692357),(1766,1080969473886650427),(1767,1067482317927702682),(1768,138550948364351),(1769,122608030015637),(1770,837761897788293177),(1771,128655746220126),(1772,117111143178397),(1774,67706967197416781753049240),(1775,123158188736622),(1776,436895898602479645),(1777,98966248038457),(1778,101167217877161),(1779,131957436235935),(1782,15436562526),(1783,131953878499422),(1784,1053925882802716754),(1785,574474001110883039772300050585),(1786,129207717552335),(1787,8855513642150397698250),(1788,123157785337914),(1789,954862085169905721),(1790,123709353599129),(1791,118761551274137),(1792,131957100331102),(1794,9298167936026860560442),(1795,106115020169380),(1796,3431387164674863005725),(1797,123709353795737),(1799,900818889641361465),(1800,136904298897604),(1801,113811936993429),(1804,14315236397885237100548),(1806,131953878499438),(1807,8855491120852114456682),(1808,954868686601961556),(1809,756688308402659385),(1810,1085491219281576092),(1811,126456723570813),(1812,138553901711540),(1813,1121528811856863385),(1814,8389304349),(1816,15033163793),(1817,20771155063102444179231957740838502404),(1818,653666495553708809799954890776),(1819,1008922871206739988),(1820,8707678451092096893097),(1821,8892389092256921264297),(1822,1080973869248692309),(1824,9445746381770133414041),(1825,116560312819764),(1826,1053965470187978848),(1827,8892344059559182409888),(1829,959378334483194011),(1831,954865383973224513),(1832,8892344059559786487977),(1833,3136315825087020687397),(1834,68725181620297),(1835,8388976677),(1836,8389410861),(1837,123158724862024),(1838,1008908583192756275),(1839,954852741670437013),(1840,9445602263283522724000),(1841,130304477405357),(1843,12550791322),(1844,129205167038618),(1845,117111478722713),(1848,1058448727910678691),(1849,2515256503451195987853398637674500),(1850,918835491201425564),(1851,508967237542731869),(1852,8781708647058667815099),(1854,1139539910489088153),(1855,8301940156211544694937),(1856,16980467868),(1857,12886425710),(1859,14499375053308271304738),(1860,8855500134100294574284),(1862,10625756950164750401559),(1863,9445854480807251943593),(1864,99517144998041),(1865,6577168429),(1866,9298212978621948969053),(1867,1351787),(1868,1080969476168458352),(1869,7121298997547768291488),(1871,8120606751),(1872,7969853728537095381128),(1873,76171182144862937220243660),(1874,1117002666804420677),(1875,123158187999326),(1876,770200752592740402),(1878,139104328958109),(1879,954868680696004658),(1880,1053947874042003513),(1881,8633760831917707952178),(1882,116560715481151),(1883,15436873914),(1885,696327),(1886,34088216240153),(1887,68725986992201),(1888,122609775099988),(1889,15436865722),(1890,1080980472224153698),(1892,6577365045),(1893,129205166956638),(1894,15436873920),(1895,62129789476909),(1896,30789882658835),(1897,508942495779250208),(1900,1053937981793280162),(1901,14647012060140618694660),(1902,131957100691553),(1903,864793386795024406),(1904,72846340749790159054356616),(1905,633898146602654634422681567400),(1906,7181344821),(1907,138554573168797),(1908,1080962874736508985),(1910,130305752400028),(1913,1135030265628278842),(1914,138552692932692),(1915,5841571669986556092340422500909080),(1916,7084306412612870471737),(1919,1117009269243183173),(1922,70126220865768382243831944),(1923,70126220802706440843501704),(1924,61662338099343635409797276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473639 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118e29b84631b45 0x2d6631484ff0d8d 0xfc40df82d500e9 0x33225b2c71f07e6) (w 0x157c6734b898b8e 0x2ea634986ca9743 0x2a025d7c1f50479 0xb3c3644a8185da)) (q (w 0x1a4c3ff86930016 0x3a421747ff8e3e 0x15cc31240e98d82 0xf2415446c18d26) (w 0x1c7c35b870a8553 0x2b8a35bc5fb0372 0x14245dd4ae38b2a 0x1baa5d8c71f05ae))) (q (q (w 0x115a5ddc7190aa6 0x6e40054bcb92de 0x250c034893e97a3 0x2f76401870497a7) (w 0x4d41fec3fd0c19 0x26d455d854d129a 0x1b5436b82ef052a 0x20ac40b8d0b0646)) (q (w 0x231440188610fda 0x22ac44980f917ba 0x1fda194c8c50652 0xa345704bdf9006) (w 0xa3635386ad04e2 0x276c55389cd188d 0xa7e14f830c97db 0x2a4bcc14d12f1)))) (q (q (q (w 0x399c2be858109aa 0x36c05e497992f2 0x2fde5de895697df 0x2482600c6db1b75) (w 0x872602c9230cf6 0xe3429b4c3d8576 0x13c36d85f4988f 0x142438c86330aba)) (q (w 0x25426d8d388beb 0x4846974c5598e2 0x1bac2848c551abe 0x18cc36d85f50aba) (w 0x48463c4c558e32 0x1bac2848c550a7a 0x17d42ae86330e32 0x31e409285fe8243))) (q (q (w 0x157431986eb0bea 0x357a29ec7190a12 0x1bac6378125152e 0x17d42ae86330e32) (w 0x3b8a090c53d0242 0x14f409080730966 0x48631987190a12 0x156a092ce670015)) (q (w 0x29bc00c453d959e 0x363441480910172 0xdec00781910702 0xa0413d83130a7a) (w 0x14f6337867700de 0xc4648f83110fed 0x13c22aecb270d3d 0x6e438545f58f72))))) (q (q (q (q (w 0x14ec0718e808e17 0x24842c78914952f 0x24e46a586ee959f 0x2c9e36d804b1226) (w 0x5860b081650231 0x1e643a18e350751 0x7a23ccc74d0e92 0x1e6430782731916)) (q (w 0x5f23ccc1ed0686 0x17442bd417d8c0a 0x39840054c559806 0x15bc2058c1698af) (w 0x5841398a188817 0x183c2118c671916 0x100420141618c2a 0x100e3158c2a8803))) (q (q (w 0x15be4288815129d 0x1aca231c5e308c5 0x140458286cf160e 0x157c02945e38382) (w 0x1b62359c1270256 0x154467348159af6 0x2c165fd8978929f 0x2c1e2bd848d011d)) (q (w 0x13406c84d300e9 0xd8631c83611bfe 0x1d2269c14712f1 0x15444df4639937e) (w 0x31ce168807498c3 0x2a4bfce6912fd 0x185263cc4931936 0x39c20a8987930e)))) (q (q (q (w 0xd444ad4c819bb2 0x1f463e8825a991f 0xad63548ab50569 0xb02310c62103b9) (w 0x32ac42c4c9b987e 0x330e04e80bf01ca 0x105421288710a7e 0x26c0508bd508c2)) (q (w 0x2212662c3390432 0x331443686290d5a 0x27c05086db1112 0x2741db83de998b) (w 0x2d144424cc9813e 0x338636d888899af 0x1b6c444834317a9 0x22125eac8610432))) (q (q (w 0x28433c868b0d56 0x9543e84ced813e 0x46442c47d183ba 0x26c04e80bf01ae) (w 0x1f447188c169a1f 0xc4c6618d0f10e2 0x21b443a8449088e 0x26c050845f15fa)) (q (w 0x89c10186250876 0xce45da81df19da 0x33145ea86db1112 0xc323e8c09f0136) (w 0x33244344871864e 0x46442c830d06a2 0xc4c05f809b013a 0xc6c113411990e2)))))) (q (q (q (q (q (w 0x46608c8bd4844f 0x77c3e88a3912d9 0x1e403d80550232 0x46602b805900ee) (w 0x219a18dc42d0a6d 0x1ec02a80590232 0x46603b807900ae 0xf44368d0d1891)) (q (w 0x21623e8c11910ba 0x21823e8c7d10676 0x21a23e8c7d1065e 0x2d3a3e8c7d1066a) (w 0x1cbc42c48618b6a 0x217404d809d02da 0x21a466b87d10232 0x26144b64871876e))) (q (q (w 0x15c355888518f2 0x1dc02c80550142 0x11fc04f807b00f2 0x27e2bd857d029a) (w 0x15ec04f8d291dd9 0x1c0443a857d028e 0x21e42ef85ad0b62 0x27e04e80a110e2)) (q (w 0x1f4404d809d0e5d 0x1cbe0a18074813b 0x335a438c7d1186d 0x21a404e885902da) (w 0x27608c885d10e2 0x27442cc86110f1 0xd6c441409d813e 0x21864388868813f)))) (q (q (q (w 0x18ac349871f07d1 0x21d45a2888510b2 0x46442e86dd0fee 0xf1c1e4800b0dbe) (w 0x2741d6887110d2 0x21e43688cd6813b 0x21744ab89e70cf2 0x218404e88650232)) (q (w 0x46604e8865077a 0x26c0508a9d16cd 0x21b41de87d10e0e 0x26e04e88650232) (w 0x338204ec2d7013d 0x1e403d88670136 0x15c02a805900ee 0x15e2d08b4080ab))) (q (q (w 0x1660da8b311631 0x64203bc7150df1 0x122c03a40798122 0x97c12b8149027e) (w 0x26e2da88cc80f7 0x1c1c0c08319142d 0x15452a80fb0882 0x2861768eda813f)) (q (w 0x8d40b7828712c1 0x2b1c2a9850918de 0x1bca08cc7190096 0x114c5a9423585fe) (w 0xbfe36d8844850f 0xd401c85b50a9d 0x1b7e75d883887d3 0x2eda379c32f0461))))) (q (q (q (q (w 0xedc3ce47d18e76 0xbfc4288037006a 0xdec06983129073 0xfa46528840908b) (w 0x44242cc8391062 0x17ec05f8823033a 0x10542d6853f16f6 0x117c22e854f09c2)) (q (w 0x1b7c01980350072 0x20d41f488410e3e 0x44642688391062 0x45a426c5370dbd) (w 0x317c1a280c70fa2 0xcc03e80350fae 0x215417f88511072 0x212203ec05510b2))) (q (q (w 0x209c1938b070e66 0x14fc05f8d35022a 0x1554411807d1056 0x146c2d6883d109a) (w 0x153c20a84eb0dae 0x210422e845f0a9a 0xd401c8111050e 0x20e441886df0066)) (q (w 0x1f641a82ff10a2 0x20ac17f86f310a1 0x2fc56d8d42818f 0x45c08a85ad033a) (w 0xd3c41180150a9e 0xe4118882b007a 0x20e44188033006a 0xe603e86df0aa2)))) (q (q (q (w 0x57c3778d7f17c1 0x45c08a86d30a36 0xcc01a87d716ee 0x216442a86df0a4a) (w 0x8940f585d500aa 0xe44138033006e 0xcc73588228067 0x2ff4415807d0dbe)) (q (w 0x2102019c039104e 0x208a019c03307d2 0xce419d8827007a 0x20c403e8033018e) (w 0xce17f88511072 0x22ea01ac1c11741 0x34644b540379472 0x346c3ad894d0f72))) (q (q (w 0x22f437884411712 0x7042af8ce7143e 0x168c2d08599116e 0x15445987e908a6) (w 0xe601e86ef0066 0x1f640383170fed 0xda01ccd0d0071 0xc3465e81df1d02)) (q (w 0xf41a880391182 0x1c5c673829e806f 0xe60e0803d06a2 0xe201bc339006d) (w 0x30d44b540398abe 0xdec14d83ee818f 0x89c52a4111878e 0xfbc45688dd0562))))))) (q (q (q (q (q (q (w 0x29f438383ad0222 0x16b47058037007a 0x157c0e081310086 0xd442e485cb0016) (w 0x4561e383ec8087 0x1ab40b482bb1581 0x1ee427886ef0de2 0x2aec2208cd10eb6)) (q (w 0x23ac45688dd11ce 0x154019828507a6 0xddc0ad80b2844f 0x9a432380b386e2) (w 0x1e2436c807503aa 0x20c13580e10ed2 0x3bc4dd812b0e96 0xef44ab881302b7))) (q (q (w 0x89c1758b6709c6 0x444142856b05ea 0x114c02a803306a2 0x27d470585d5007a) (w 0xdc0e0855f15b6 0x255a088c043194a 0x32741de84e302b6 0x15ac1a882eb16ce)) (q (w 0x31a0adc0550066 0x25343dc84f11c5a 0x346c2208cd10eb6 0x1fc445688dd11ce) (w 0xcc02a815b11d6 0x246a063c1730552 0x13f42fb415b9476 0x114c08880c70016)))) (q (q (q (w 0x382c2ea8037007a 0x10c56d8ca513ea 0x237a021c55f0382 0x3862063cb67100e) (w 0x29f464e8533154e 0xcc02a8abb05d6 0x237c01688ea8223 0xb64d784410222)) (q (w 0xb475a87f7121d 0x31c077812b017e 0xfbc12e82b8805b 0x1bbc56783ad06f6) (w 0x1d4c4878c8d0e0e 0x27a088c91b122e 0xcc4d78abb0b7a 0x28642788c3483ab))) (q (q (w 0x38b468d8aa70f6a 0x22d4493892319a2 0x4444d7844103aa 0xcc02a84751576) (w 0x114c6738351005a 0x7042ea8037007a 0xe42af8d0d0086 0x33743d9823a805b)) (q (w 0xf14340867b0eb6 0x186447388df11ba 0x29f438387030302 0xe659b803300aa) (w 0x316438380d3141d 0xf46868b370072 0x2a643f94039805a 0x2472021c0330302))))) (q (q (q (q (w 0x446021891119fa 0x2db4228815910d5 0x246c4988c43136a 0x6041e28111124e) (w 0x11d459b81ff0e0e 0x4241e989ff0066 0xe601680391a1a 0x14bc71b8a37122d)) (q (w 0xb44ff83510836 0x27dc51b8d7a8223 0x89e58a8d6e83ab 0x11042cb859b0f49) (w 0x8c6496861b122e 0x8ee33d8e77147d 0x1a9c3da84a509e1 0x244445b8441056a))) (q (q (w 0xf14118867b0476 0x75408882270786 0xb408483d308a6 0x154019803d13fe) (w 0x7562da809e8223 0x1b9c495851301fa 0xb40888915101a 0x32f474041118066)) (q (w 0x10a088c111044f 0x244448d8abb0b6a 0x144c4d781d48463 0x24c20eac0331026) (w 0x7564bd81d50dde 0x265411dc0fb177d 0x10043ad894d0f56 0x26bc2898c9d1482)))) (q (q (q (w 0x15401984411576 0xcc5518a82850f 0x19e473c429f80aa 0x2c38285ad0926) (w 0xa7c14283c30302 0xa1c1758e050552 0x26bc28984530a62 0x75420d84411576)) (q (w 0x281c215882c850f 0xa4c1be87af029e 0x38141d682a91d96 0x8c42da89e70e0e) (w 0xa1e1e982871222 0x7561e981d50461 0x1d74067829f0a61 0xbd43828687139a))) (q (q (w 0xcc17786d70212 0x33c131423180aa 0x2a9c4a6854d0eba 0x168c11883c30632) (w 0x2aec08482f5135e 0xcc17782ed0dae 0xc642a5423180aa 0x98e36b85b5136e)) (q (w 0x98c48882311261 0x8c674a86d7136a 0x2a0c3d5823b0e61 0x144c4d786090eb6) (w 0x327455d8a410882 0x13ca11dc0550066 0x167434289cd10d6 0x28dc2da8a350b3e)))))) (q (q (q (q (q (w 0x2c0c11d89111236 0x3a5455d8231193a 0x114c088828703aa 0xdc1a8810907a6) (w 0x1540198039005a 0x7fc377402d9cd6 0xe617588e8806f 0x1bba088c279193d)) (q (w 0x65c2fe415382a6 0xd645b4812f0d6a 0x7560db87190ac2 0x1c3c0ea870d1c51) (w 0x174a0eac56100a6 0x38ac090423189ba 0x7543e9412183fa 0x6c5f541d58db6))) (q (q (w 0x14ec2ab8c2c8477 0x155c34e42638a7e 0x30a41ae82d70d1e 0x19a40184279885e) (w 0x14dc6168a6d0b02 0x1c3400e86fb0dc6 0x37da143c6db0096 0xf240058ea30926)) (q (w 0xa7e36d8293078e 0x264429f89510171 0x315442b84d90966 0x12342c08d2314da) (w 0x1b6c025829f00e6 0xa7c4f388e2853f 0x24a44ef88f5056b 0x24a476e82870db6)))) (q (q (q (w 0x2f2c45d42b98db6 0xcc3078ce503da 0x34c55888cf00aa 0x1c1c38183ad06f6) (w 0x9642da86db1556 0x279c2ad85b50db6 0x1a7402889ec85ff 0x3a41ae82d70442)) (q (w 0xbfc12c86351852 0x16d436d82b90096 0x24a414386db1272 0x134c6a640e98db6) (w 0x1b8436542878bde 0x196c5ce82770d9a 0x309a13bc6651052 0x98c6ec80e31352))) (q (q (w 0xa1c2ad83bd185a 0x9dc6a686db0096 0x217a131c0e90572 0x15ec32c8aa10476) (w 0x12c143826318aa 0x8ee07482b90db6 0x8ec33c89570ab5 0x534546838284c7)) (q (w 0x1f4c33c865704c6 0x315415c80e90476 0xae4074823b0d1a 0x8ee5528c5481d3) (w 0x2d52131c3530fd5 0x2c1429d4277803a 0x23ca143c6f1071e 0x155c14342b98b6a))))) (q (q (q (q (w 0x1b6c02580e904ee 0x13fc5ff86ce84ef 0xaa40e282c90016 0x30a40278ab70ab6) (w 0x1bc13b82d50e36 0x1b6c025855702a2 0x9de0748a790c66 0x53c36582810f95)) (q (w 0xa1e27f844509b6 0x11cc2168523029d 0x85416c837d050e 0x155c04a84ff021e) (w 0x43e31986db0096 0x2d5c087823b0a6d 0x9dc0e38e2b156e 0x18cc2ab8151003a))) (q (q (w 0x1b6c02580e914f2 0x43e36d8ecc803b 0x155c53c801d04c6 0x7636d804b01d2) (w 0xeb455880d306f5 0x16d436d8b731bda 0x26fc04786db1252 0x1b6c02580e90aae)) (q (w 0x9e415a892882a3 0x312c36d804b003a 0x2fec3198220838f 0x156c29d829f12f2) (w 0x312c0a881c7156e 0x12c0748557003a 0x2c8200ec10f0db6 0x30b400a8c030fa6)))) (q (q (q (w 0x154c0278d5f1066 0x12c7088df518e2 0x7544a540e98db6 0x38440748dff0242) (w 0x3a636d804b0aa6 0x2eec08c83571065 0x154c07481fd0c6a 0x2a074c6db0096)) (q (w 0x43e6fa8d571b26 0xa4c53782ad1075 0x2c08784b312fe 0x233c09c855b1aae) (w 0x37d40258e1113f2 0x46600e80e90db6 0xa0418683530a79 0x48636d84b300ea))) (q (q (w 0x1d40fb855d1745 0x804536808b091a 0x27e408c80150242 0x12c2a98e11158e) (w 0x7407486db1bea 0x804233808a8233 0x48636d804b158e 0xd5c09084b31ce9)) (q (w 0x12c2a98e11002a 0x25e476141218db6 0x210c1b08bfb0afa 0x48456385530a22) (w 0x12cc33b827f0232 0x1b6c4fc804b1c22 0x36120a8c01d01d2 0x1a7c32882ad0526)))))))) (q (q (q (q (q (q (q (w 0x154c70884b302a2 0x3a436d8df50096 0x2a4c47a4151803a 0x43c616855b1696) (w 0x484467815114da 0x7470880e90232 0x3842074c6db0096 0x1b6c025801d10a6)) (q (w 0xcc22b401d81d2 0x15450c404b80aa 0x43e02a896a81d3 0x18208cc0550e91) (w 0x1543a6406180aa 0x54602a873a8243 0x20e01980550105 0x71e01980550e95))) (q (q (w 0x75601980550eb5 0x7f602a8033154d 0x80601980551505 0x85601980551299) (w 0x1cc2110c03312c9 0xcc09a423b8066 0x98e0198734826b 0x306a13bc0330e6d)) (q (w 0xcc43542798066 0xcc02a8bd884ff 0xa4e02a8be0850f 0xa7e02a803316b9) (w 0xaa602a80331759 0xa8602a80330541 0x2e2a15ac0331329 0xcc5c242c980aa)))) (q (q (q (w 0xbfe019851685b3 0x31a218cc05510b5 0xfaa1abc0550066 0x15443743598066) (w 0xcc43943618066 0xcc02a815c86e3 0x1ae02a806a82bb 0xdde01980550985)) (q (w 0xe0e02a803317c9 0xfa602a80331119 0xfae01980551399 0xdd220dc0331915) (w 0x280a1bac0550066 0x38ca217c0550066 0x1fea222c0550066 0x331a228c03300aa))) (q (q (w 0x154739445780aa 0xcc02a873888bb 0x7a602a81e888bf 0x28aa233c05515c1) (w 0x15470c44738066 0x13ce0198bf08987 0x145e02a80330b65 0x314a1c3c033070d)) (q (w 0x11ba291c03300aa 0xcc290446f80aa 0x154642452180aa 0xcc36245338066) (w 0xcc02a83028a7b 0xcc02a87b08607 0x15401984c68aaf 0x68601981a0898f))))) (q (q (q (q (w 0x1e1a001c0550005 0x298a2aec03300aa 0x13222b0c03300aa 0x1072264c0550066) (w 0x2f2a20ec0550066 0x2fb22d9c03300aa 0x2d222e9c03300aa 0x15414645fd80aa)) (q (w 0x182602a8d4e851b 0x18ce01980550e81 0x18d602a80330f31 0x58225fc055097d) (w 0x15ba0b0c0550066 0xcc04f405580aa 0xce01980a0813f 0x26c44f585111c21))) (q (q (w 0x744fc86db1d1e 0x1b6c45c85530e3a 0x14dc1fc8dca8143 0x8c46e5853687f3) (w 0x154c1fc883b1bce 0x1b6c00e89f90e3a 0x1bac36d863f18c2 0x28410c85530e3a)) (q (w 0x247c2a488a08143 0x26c4050817e8463 0x8ea050c6db003a 0x25c18381190182) (w 0x180c1d0839f03da 0x146c52e86f10c0a 0x744048939123e 0xc9c1af88a105c6)))) (q (q (q (w 0x27e41a986db119e 0xd7436d88b90142 0x3b403a40a18142 0x1b6c050831086a7) (w 0x1b6c48f40a1803a 0x1b6c118435d803a 0x2bac7144231803a 0x28438686db0462)) (q (w 0x74403891e8143 0x28470588a101f2 0x7f407440a18db6 0x7436d831086bf) (w 0xfe611080e88623 0xc445b580a1164d 0xc4613187688143 0x2cdc36d8c4b04b1))) (q (q (w 0x224a12cc01d0142 0x8ec10045539016 0x146c2db80428adf 0x18fe59b80438b12) (w 0x24a41ae83d3003a 0x2cdc52780a10db6 0xd7428d801d0142 0x191e12a807486bb)) (q (w 0xd7612c835d16a9 0x8c408480a10c7d 0x741ae89df11e2 0x28459b835d1d4e) (w 0x9641ae8a8b003a 0xcac45f401d8142 0xe436c40a19672 0x96637889448463)))))) (q (q (q (q (q (w 0x234214ec29d1279 0xa4a195c93d065e 0x18fe13a835d82d2 0x381a328c4a706b9) (w 0x300414e468d83ea 0x1a3e61f86a8853b 0x5c20d1c1a308bd 0x7f4162469d81c6)) (q (w 0x1a7e3bb8214858b 0x14ea316cdb70c59 0x1eb407446b58116 0x6660cc8a7e8d8b) (w 0x2cda366c7a90401 0x33522bfc5ad0afe 0x2cc409446db866e 0x1a0410a4129836e))) (q (q (w 0x1404385800a836f 0x364409e46df9b02 0x140428380c716ca 0x16b43598b1101de) (w 0x2aec298809f017e 0x7041a8880108ea 0x240421288b50672 0x31e487801d124a)) (q (w 0x183a359c4c907bd 0x63409746e18daa 0x636599811b0ba2 0x1746120827d0485) (w 0x4be0c4818f025d 0x62622484ff08f5 0x295a0c7c35b0ea9 0x2c7400546e38686)))) (q (q (q (w 0x4e00986fe8dcf 0x9fa0c7c0e3031d 0x26cc381868302f2 0x35c453289d102c6) (w 0x32941e98929120a 0x1bae4ff89350212 0x1143568c1902c1 0x241445c84ef03da)) (q (w 0x5861a28ce51252 0x119c146827309c9 0x16c4356868316f2 0x24a448284ef144a) (w 0xf4c67281610432 0xa360ab8e8082c3 0x233c37588a102c2 0xe2c64d4161994a))) (q (q (w 0x1ab427789048717 0x32c40fe878d0716 0x20dc49483bf12d2 0xd161a288a08717) (w 0x238c46789350716 0x32944ff83d3126e 0x3a021c5c6eb1896 0x58449a44d389a6)) (q (w 0x27fc1c584d3123e 0x21120b0cc4b126e 0x2cbc073808f07ce 0x1bfc37d89590cce) (w 0x134e1a88d068717 0xd02375c0e70625 0x14fc219801b011e 0x256433380e70dd6))))) (q (q (q (q (w 0x23e20b0c1610dfe 0x9dc4bb46eb866a 0x31406683f884ef 0x1bce3af821487f3) (w 0x1ee20edc2a303b5 0xad2151c4f100c2 0x71c3b8470b8182 0x1c3e20d86108e1b)) (q (w 0x6ba38cc3eb01d1 0x60410a470d8e1a 0x106a38ec9db0e37 0x1634524473197b6) (w 0x5241be458d884e 0x1cde6818bea8e6b 0x4da39cc2bd1049 0x1d8a09bc0af02b2))) (q (q (w 0xc7a0acc0cf04c6 0x317c0744263815a 0xfbc35f83f28e77 0x1d261ad8b0a8e83) (w 0x1e42200c2e30801 0x6e435b474b8106 0xf840b4853c8d6f 0x14ac387453d8bb2)) (q (w 0x3a43e185ab1372 0x59c252853d00c2 0x7b44aa86e3153e 0xafc4048937087a) (w 0x74171833d126a 0x14f600e8936887b 0x2aac2ecc6610dfd 0x1d361cc893916be)))) (q (q (q (w 0x7b419e8c6716bd 0x335219ec43d0e9a 0x10f644e88df0676 0x1d365e683e91195) (w 0x3a23a9c34d1735 0x1bc43aac1fd0736 0x1d4a3aec4bd0eb7 0xafc0d7875d052a)) (q (w 0xdc406784168ea7 0x67c3ab86d705de 0x4643b687610ea6 0x163c4008b75021e) (w 0xe641ef8cbb0dea 0x293454f84bd094a 0xdc61a482bf07b6 0x43c3b681790ea5))) (q (q (w 0x12f41b887fd16ea 0xf7c5268a9f094a 0xafc0bd86f51976 0x1a043ad43718692) (w 0x9411443db852e 0xed41ed40218042 0xd2416d82bf0042 0x105e1ce8e0887b7)) (q (w 0xafc20b83db1499 0x3bda1b8c3710692 0x43c38284c90eda 0x3fa1edc45101d2) (w 0x26940c581bf0ae6 0x1404283871f1ca2 0x105e7118ef881ff 0x2694615818b0d25))))))) (q (q (q (q (q (q (w 0x23a264c2d707e2 0x1d2283c2d70952 0x364094457395da 0x8fc6f9820d0016) (w 0x37403a46f5809a 0x1d4e29b853b0862 0xd7a3abc68b0d95 0x33a3adc9b519a2)) (q (w 0x2952067c531016e 0x1d8e07e831f030a 0x1d8a3c3cbc91569 0x4841c1877b104a) (w 0x1d8c2914383866a 0xb123bdc6d50c06 0x9cc35686a9159a 0x1b543c3877b0ec6))) (q (q (w 0xb4478477b8c0a 0xcec19a88cb113a 0x1bc4480877b065e 0x15c4008ba70c1e) (w 0x5ec289801d124a 0x22720bdc5a30a4a 0xdc406188f106a2 0x232c2378361062a)) (q (w 0x2fc18086050c06 0x281413a852d016e 0x108437884250c3a 0x7840ef85251002) (w 0x1b62180c01d124a 0xdc620f860b0066 0x18342998d7f06b9 0x1b540e782ef0dde)))) (q (q (q (w 0x822210c2751002 0x734125460b80c6 0x1d3c3d68b3d0c9e 0x180433f84a701d2) (w 0x19fe3778a39030e 0x1dee03182ed0639 0x204c181800d0401 0x1082006c335063a)) (q (w 0x1b543078d7f088a 0x2774377877b001a 0xe6c33f8a610ac6 0xcd41e986f1073a) (w 0x74492880113b2 0x11bc6c4887e801b 0x5a41cd81df0842 0x1bc43078d7f1196))) (q (q (w 0x200436a82e30dde 0x32181c01d07a6 0x10865268a9f097a 0xed4354875d0d59) (w 0x1084104831d07aa 0xc0c656810f0efe 0xe6c19a86ef02d2 0x200400e89250de2)) (q (w 0x36340800c8607 0xcd403182ed0cf9 0xc0a1eac01d124a 0xf5435386ef094a) (w 0xed410a400d801a 0xed616b895a8607 0x24921eacbcd11bd 0x1bc2210c01d065e))))) (q (q (q (q (w 0x1084465467f85fa 0x1d7619d889c8843 0x22743ccc0e51b41 0x7421089250676) (w 0xce445a47a59a6e 0x1e9600e89250f4a 0x2e9a27ac10f09e9 0x2e240fe43018602)) (q (w 0xefc0fe84c28f5f 0xb418089008987 0x2274210833511e2 0xc0600e89250676) (w 0x7041808e471245 0xce4478889d116a 0x7449283350676 0x2272180c7a50842))) (q (q (w 0x24941a587b19c16 0x26ac35a47b9803a 0x24942aa875c8f87 0x1e94180890f003a) (w 0x1f0c1938a588ebb 0x1ee4478808f0eba 0x10843d28301121e 0x22d41a687b08ebb)) (q (w 0x1e94180890f0eba 0xc0600e89250842 0x108600e843d1249 0xd6221ecca5124d) (w 0xffc240828f0eee 0x2c5451f89c50946 0x1a9c0c383630c96 0x16921ffc6010cf6)))) (q (q (q (w 0xe8c02f827502f6 0x1eec37786f102d2 0x26cc55d81fd0f26 0x346c17a83d30baa) (w 0x130c487417b887a 0x3bc1a881c113e2 0x2d9c21089bb1026 0x20041b683bd05d6)) (q (w 0x3be0bd843d0602 0x18fa0bdc1bf0ea1 0x16b43de463f940a 0x14240df85f3129e) (w 0x1e960f58a388ebb 0x126c49087b188ae 0x5a43ae80750ea2 0xf4c40086ef0de2))) (q (q (w 0x22d416a843d05ea 0x2274077892305ae 0x1d7600e8925005a 0x1d743638629123d) (w 0x10841b685090e3e 0x24940778923005a 0x28bc69a475d803a 0x249459580f903be)) (q (w 0x343406347b9803a 0x1d7448087b9113a 0x1c7c15882d7116a 0x2caa063c0ef1246) (w 0x240445a82b184e6 0x129c314862b08ae 0x24944008615123e 0x2d23aec169003a)))))) (q (q (q (q (q (w 0x88409d80f1145e 0x1b5430286030eca 0xe8c6bf87930da6 0x1d740ef827508ae) (w 0x1bc40b482f51002 0x1c7c1e986cf0dde 0x323c210836d113a 0x3c621e80ef1246)) (q (w 0x5a422b82750561 0x2e6437786f1094e 0x240402880ff116a 0xdb407884e10a12) (w 0x31c647889d0842 0x249417a83d31002 0x3bc491843d003a 0x1a4c48f40c79576))) (q (q (w 0x237c38185ad0d6e 0x31c078c67912ae 0x31e07789230e3e 0x1bbc378863f1471) (w 0x180451988011242 0x4f61e3813c81df 0x17ec54a81c1109d 0x31c46587070b5a)) (q (w 0xac600e8925075a 0x3ec2a182b50db1 0x204c54a82150843 0x1c1c4dd868305c6) (w 0x200438f89230e0a 0x24941d680c71196 0x20ea158c2b1003a 0x4f460284cb09f2)))) (q (q (q (w 0x1a8c3a688df0e0a 0x249c1d680c71002 0xf5227cc2b1194a 0x13e44918501027a) (w 0x232c65289270562 0x31c465832f018e 0x31ca158c01d124a 0x1c5c23583f1037e)) (q (w 0x1304362848087ab 0x192c32686070942 0x43c1ac86a687e3 0x1c0c3828aef0d1e) (w 0x3a7c0fe446b9002 0x232c40080e909f3 0x150e00e8925018e 0x20c3c880971841))) (q (q (w 0x1a0c2a184a51d3e 0xf4c377846b0d02 0x7449280c71196 0x7474f892488d7) (w 0x121c248872e8a87 0x97412b807b0016 0x121e1d086f080f7 0x232c2438c5f08d5)) (q (w 0x10f621e846b818e 0x18041fa82d716c1 0x19843358921037e 0xac406388cb0dfa) (w 0x124621e89230e3e 0xd72303c07b0cb1 0x2e5437786d515e2 0x25c62f8a6b0c1e))))) (q (q (q (q (w 0x200436888b503da 0xc0406388cb0baa 0x10f44918491124e 0x25c5d3835c8c7f) (w 0xfd416b88b503da 0x1d4437886ef037e 0x317c38f85d51002 0x1244493863f1202)) (q (w 0x232c158843d1246 0x1ec1be443d818e 0x19361bd8ad70cb2 0xac45e688df087a) (w 0x31c4658491124e 0xac407789208563 0x249c2ea863f1202 0xb8c64e40ef8922))) (q (q (w 0x3bc38f80f08563 0x3c4235892281e3 0x19e45cb85fa887b 0x1c5c078892301de) (w 0x326a235c43d124e 0x4040c2828b0e96 0x28fc58a8c7f0d52 0x6fc4ac89210522)) (q (w 0x31c46583d308d6 0x3c449180ef0cf2 0x1c5c37b843d124e 0x31c21e8926818f) (w 0xf72063c0ef1386 0x17a436540ef835e 0xc6c35a40f18d92 0x144c62d875a8517)))) (q (q (q (w 0x19440c3443d9002 0x200449086ef0de2 0x31c47885d51922 0xc6e18d875288d7) (w 0x11ac2f78257001d 0x1bc41c488df018e 0x261a235c0c711e2 0x126c253807501ce)) (q (w 0x243c2ea880106ba 0x1bbc06388f10736 0x11ac4aa88cb0de2 0x11ae06388f11246) (w 0x11ac248cc13124d 0x155454b446b9246 0x249c511884f0bd3 0x2c54490890f001a))) (q (q (w 0x31c47883b708d6 0x77c37088168c7f 0x24842f48313113a 0x232c07383b7162a) (w 0x34493890f0c7e 0x3a0406388f108d6 0x344938b151242 0x31c47883b708d6)) (q (w 0xf6c14a8540801b 0xe6c55d8cd1087a 0x1c144ee89bb0de2 0x342ea880118b6) (w 0xedc00e8925066a 0x12441edc0c711e2 0xba4015443d9246 0x129c20f80e90476))))))))) (q (q (q (q (q (q (q (q (w 0x11ae51d8c4d0a62 0x1ab217dc2fb0a61 0x31c2b14491858a 0x18fe400841c8a83) (w 0x32d47698cbf042a 0xe5c51180fb03ca 0x3419f854105c6 0x249406388f1087a)) (q (w 0x18fc3b641e5803a 0x3ec1cb81e51d1a 0x1754511896705c6 0xcfc0068541196a) (w 0x31c478801d124a 0xe5e00f860e83cb 0x22744ba83830daa 0x232c400821906aa))) (q (q (w 0x1e1c2a08cb503ca 0x31c478843d0a26 0xe0e00e8925001a 0x183c502801f0545) (w 0x3cc09d80b48c7f 0xe1c05ac1af0186 0x8543b487710476 0x1a0c43181c70402)) (q (w 0x18fc36a86050c06 0xafc5268a9f07be 0x150465a85d51002 0x23c421e85130f0e) (w 0xf7a079c00d018e 0x1dc411d8387016a 0x80410a845f0ed2 0x180c5308863038e)))) (q (q (q (w 0x175440086d50c0a 0x144c3c38541196a 0x3406388f1087a 0x117439e8a3a816b) (w 0x2d430781df003e 0x32d407988b50706 0x232c2a085d51002 0x31c47883db03ca)) (q (w 0x31c4788335001a 0xd5a05ac01d124a 0x1dd44478327109e 0x77c0f88e81062a) (w 0x2f2449086d50c0a 0x1e2c3068615116a 0x129405f8a9f0d4e 0x10f42138a490a62))) (q (q (w 0x3428980c711e2 0xf6c49380b500be 0x1172006c1e51196 0x14c429680c50c66) (w 0x2d62128b1318ea 0x2ee2063c33f072a 0xcfc01580cd0dae 0x306420d860e81e7)) (q (w 0x4ee62f81ed01d2 0x29f42dc8c9d0aad 0xc04006891d1002 0x279c48e41e585d6) (w 0x274c56b88df001a 0x2a6a1abc00d123a 0x9241f84383801a 0x167c13a85228493))))) (q (q (q (q (w 0xf6e2db86ef0de2 0x16dc61c8be90a45 0x2fa407482eb08e6 0x28dc491443d9872) (w 0x1506006891d13fe 0x2c0c19081cb0879 0x134c22b884f05d6 0x30ec0ff859f03be)) (q (w 0x1bbc3788a391cae 0x20042a089270602 0x3417a83d3123a 0x7fe05681348397) (w 0x39c1a0c3410625 0x3a0437f8357087b 0x2f0a269c1cb1242 0x243c006891d109e))) (q (q (w 0x72c490822709a6 0x363a269c91f0026 0x147422184530a22 0x28d45278abd0cf2) (w 0x1eac686889d166e 0x346c658896f03aa 0x134c00e800d123a 0xdc0e589210d46)) (q (w 0xde2698927001a 0x2c8432c89d50879 0xdec1be807b15a2 0x34dc76583ad1a1a) (w 0x79446f8b370706 0x1a2c2698927001a 0x72c49080371246 0xc3c1a781fa806f)))) (q (q (q (w 0xdc48f41cb8626 0x52412e8876806f 0x52656b837d06f6 0x2ca0f2c00d166d) (w 0x11d404f41d383a6 0x12fc2ef443d921e 0x200421e444384f2 0xc1221ec1e51576)) (q (w 0x2afa23ac76f02be 0x1e7c23a827903de 0x177427684e7042a 0x1c2455d8a6519a6) (w 0x1eea23ac32f05c6 0x16a4183860f0e62 0x293a25fc05f03de 0x85413f841d0a3e))) (q (q (w 0x9e42ef86a70d02 0x11d47408157097e 0x28fc490843d0a4a 0x1bb41e988011246) (w 0x1c24006891d1576 0x249419782e303ca 0x27fc01b88cb003a 0x10f600685cc83cb)) (q (w 0x1c6a23ac04b0e05 0x134e006891d1962 0x9e4087859d0bb5 0x247457f880109a6) (w 0x60401b88cb18be 0x25bc00681e5124e 0x3459b800d123a 0x3461d891c84f3)))))) (q (q (q (q (q (w 0x602269c1e5124e 0x13b600684e7966e 0xb8c64e8c77085d 0x196432d807b0a86) (w 0x9e4491868b0c8a 0x232c5e688df06ae 0x249c180891f006e 0x283c217435783ca)) (q (w 0x2f3446f82790c8a 0xdc46581e5124e 0x1c0a2a0c3570caa 0x150203fc5bb00fe) (w 0x4843e6807f09ce 0x200457f86f1073e 0xdc465827909a6 0x24740f289270c8a))) (q (q (w 0x40c0cd44e7801a 0x524005819d027e 0x12dc4e38109075a 0x13b410a8287085e) (w 0x1fc273898b04ba 0x43c3e683570ea2 0x134c378839f0242 0x191457f82791246)) (q (w 0x237c1e9891d1002 0x3448f843d179a 0xdc46581e5124e 0x11d42dc82148293) (w 0x30ec62f810f12de 0x52457f88011242 0x79449380371196 0xc04158800d123a)))) (q (q (q (w 0x79449380371196 0xde174823a801b 0x33a0a4cdb90851 0x67608c85330ec2) (w 0xe0a0f2c6d31925 0x98a006c00d0ac6 0xcfc65040b18162 0x9e66c9819084c7)) (q (w 0x1d2180c55b11d1 0x137c005435795be 0x10f614888f68707 0x11d626e84d10bed) (w 0x3a25bc0fb0569 0x202c44844d18ca6 0x10f621e88ae89a7 0x92a26ec0330231))) (q (q (w 0x76476c424b8de6 0x137e2d98a3483b3 0x68a273c2050add 0x32429941a38352) (w 0x1f3a0d4c52d0a5e 0x181c32d44ed83aa 0x150e05f81708a83 0x8c22abc50308ed)) (q (w 0xccc47d4231803a 0x33ca199c01d18ca 0x156e31b804d0abe 0x158e30186050a45) (w 0x23aa2d4c0d715a9 0x162446645b39b2a 0xd6c02845b791ae 0x7432145db847e))))) (q (q (q (q (w 0x181e00e86dc8bbb 0x235231fc01d114d 0x7448c4643803a 0x159e00e85668ca3) (w 0x242a2b4c01d0ad1 0x744a2468f803a 0x1ade00e87248d6b 0x2502362c01d0e41)) (q (w 0x741b446c9803a 0xd9e00e836686d3 0x1c9a36ec01d1279 0x7447d46e1803a) (w 0x1bf600e892e8de7 0x1c8a38dc01d117d 0x741b54721803a 0x159600e856486d7))) (q (q (w 0x29a2391c01d1b0d 0x746204725803a 0x1cbe00e8da88e4f 0x11b239ec01d1701) (w 0x746c7446d803a 0x1d3600e89468e97 0x3bfa3a9c01d1d49 0x74320475d803a)) (q (w 0x1d9600e8bb28c83 0x1523b4c01d1649 0x7401c4055803a 0x94600e82508073) (w 0x359a12cc01d04b1 0x74050476d803a 0x1dbe00e89488143 0x72a00ec01d0655)))) (q (q (q (w 0x3206dc07501b6 0x15ec006432b8b06 0x6040bc82868af7 0x27442cf859d18be) (w 0x2ce438d458394ca 0x1ee66ea83008f57 0x1a3a3decdfb0ca1 0x3ac436e47cb9c1e)) (q (w 0x1bae37586c88f9b 0x1ea3e8c9d713c1 0xd3c6a1407b84be 0x1fae2a88ada8faf) (w 0x6223f9c69116b1 0x15640c741898c52 0x11be012846e831f 0xfa299c0270a65))) (q (q (w 0xb7403c403f8c62 0xfe601183f880f3 0x1ad231cc5510c71 0x13a435a472d8e5a) (w 0xcfe19f839489d3 0xdca1cac5270d69 0x133c231437380e2 0x133e38f85e288c7)) (q (w 0x1072283c6370a0d 0xf0c22d441d99ca 0x13261a784c888b7 0xa158c32f0561) (w 0x1a8c70f40018002 0x8601081e88007 0x158a0f4c4a70c65 0x123400645278daa))))))) (q (q (q (q (q (q (w 0x125624a800c891b 0x32242c4850019 0x172400644938926 0x17262e5800c8ac7) (w 0x32244c4890019 0x51c006414d829a 0x5060a0800c828f 0x322bcc5790019)) (q (w 0x514006448f891e 0x53e0a7800c828b 0x320a5c14b0019 0x1604006457d8afa) (w 0x16062b585cc801b 0x55224bc56b092d 0x15ac00c41558ad6 0x5e2b580168033))) (q (q (w 0x203a2a0c0a50a81 0x1b54578456b8a2a 0x42e2da810a8b97 0x2264c62b0991) (w 0x326c163400185ce 0x16e02d81e8858f 0x1bda0f4c6d30a4d 0x17da293c1bd0cd6)) (q (w 0x4a434945cd837a 0xa040f986cb01b2 0x142421c82d30dea 0x7ce1098449009a) (w 0xcc619a83310e35 0x68a2f1c0fb0269 0x68e27785df16f2 0x8720e7c1cf16b5)))) (q (q (q (w 0x1342d741a38346 0xe561ca88a8843b 0x15f22d7c559137d 0x18ce5c88aa51c26) (w 0x1bd62bd8dd30019 0x1c12201c7150805 0x1a1465747fb87d6 0x2440ec80789003)) (q (w 0xe0473381d8901f 0x11fe23f857a9047 0x208a413c24706f5 0x20a6187830d01d6) (w 0x192a415c14f0179 0xa3c1254827904e 0xb5c2ed823c8497 0x20b6196863e8bb7))) (q (q (w 0x7f2418c3ad02d9 0x364400548338786 0x20de0a6837c906b 0x20e628085630bf5) (w 0x20f60a685c90af9 0x33ca420c1b90d25 0x174a26dc47b09b6 0x53c2be45d38302)) (q (w 0x212609e837c908b 0xd0e17a83430f55 0x2e246758bc90d99 0x1b3628d862f0302) (w 0x17fa3d5c1470019 0x164098484d8e2e 0x704026820d088e 0x2ea409640598abe))))) (q (q (q (q (w 0x18dc16b809509fe 0x10e2d88042825b 0x13bc5fa8ae513a1 0x158c2bd484f875a) (w 0x15f2429c49310a3 0x124c32c4855828e 0x346c139846690af 0x21663788cd10d52)) (q (w 0xb82168c2d11c81 0x33f43de485b8962 0x4fc41b869d10bb 0x1dbc0e08bcd0602) (w 0x4fe321832d0c7e 0x130a196c1410af9 0x1fb4383885f8b8e 0x9cc378486191ae))) (q (q (w 0x1bbc2cf859d08ce 0x13bc51286ad0d06 0x1814743861490cb 0xb1c51984230f1e) (w 0x1692433c27308ce 0x1f041de83e910c2 0x1fb41e9815108ae 0x2186252816911ae)) (q (w 0x17dc06c84550dcd 0x26442aa825d0a72 0x12b425987bd0cbe 0x9d403a88c3174e) (w 0x1384430826917d2 0x23340e0866f1dce 0xf4c10c87ed10ca 0x1bbc34086790ede)))) (q (q (q (w 0xcbc77488d70de2 0x5a443386ad0142 0x1dbc1e986ef0de2 0x1a0c46b87ed0432) (w 0x1f2c77480a1065e 0x218674d86768dcf 0x16b41d685f70962 0x70437387030e0a)) (q (w 0x1fb43e58865119a 0xcbc46b83d30432 0xc9c3b780a11dd2 0x1ef42d1885890d3) (w 0x1b9c43485550dde 0xf4c46b8865119a 0x28477482190ede 0x1b9e3e5832f0fda))) (q (q (w 0x21341b984b100e9 0x32943b743738e2e 0x213c4db46e78dce 0x1b9c4668ee90f96) (w 0x1b9e193876f065e 0x5c406a84950019 0x87206ac1470f36 0x230a10ec8cf0c62)) (q (w 0x233410e89e701aa 0x6ec0c787bd194a 0x284197876f12b2 0x26c51f421d8dce) (w 0x2132434c32f0baa 0x1c5c16886730962 0x21a446681c10abe 0x3ba43b7821d003a)))))) (q (q (q (q (q (w 0x876373832f0142 0x65c2fb850310c1 0x157c37281311d42 0x2e1a430c04d0382) (w 0x152c434c6f104ea 0xc5c1e183c50886 0x1bbc383859f0b3a 0x235c43088cd0136)) (q (w 0x3ba43f686e7043a 0xf4c0508327065e 0x2afa10ec1090ede 0x2bfc03082fd0f46) (w 0x317c3788a131876 0x1ad4229864313c2 0x6ec06a42fd8dfa 0xc044f386fc862f))) (q (q (w 0x1b9e0dd80d50887 0x16145d5840b0db1 0xb8c4f085150b62 0x1ef437386fd08a6) (w 0xbf43218959031e 0xbf63b780a1043a 0x144c3288559188d 0xbf400e876514ba)) (q (w 0x218217ec21d0c86 0x1dbc19382fd194a 0x1bbc35a42fd8142 0xb0634182c08817) (w 0x7f44f0848701d1 0x1ad4347842318be 0x19fc36489b30c2a 0x1b2435a8abb1a36)))) (q (q (q (w 0x2e9c0f7810e890f 0x18343b2895902ae 0xdcc2aa87bd0eba 0x1bf40e0871705a2) (w 0x278405084ef09d6 0xbf434786430d92 0x177a168c76f043a 0xc921b9c6fd0eda)) (q (w 0x9fc1b983d5075a 0x256433380fb02ae 0xf4c3b282b50cba 0x8044d1821513c2) (w 0xb1a192c1090432 0xc9430786ad03de 0x7f410a878d05a2 0x121c17186c9064e))) (q (q (w 0x28410c864305fa 0x2aec3b7821d07a6 0x8743648d1b1366 0x3f407d8054843b) (w 0x2c12d87da80ab 0x378c416864281fb 0x2684140824484b7 0x1d22122c04d0c6e)) (q (w 0xb4616b866b0e2a 0xc9c3b68a470e81 0xbf63b7825b043a 0x6ec3a884df0039) (w 0xb4435a89e105fa 0x96c10e86430dfa 0x153a17ec76f0142 0x2f3418043d5887e))))) (q (q (q (q (w 0x121e19383b4887f 0x1dbc050825b043a 0xf1414342fd85fa 0x9d4237454f8786) (w 0x177e30686150c0a 0x115a333c0e30a7d 0x7451c827513ce 0x177c20a86670ea2)) (q (w 0x30ec509859f0f7a 0x8641e986ef0de2 0x87416888d70fda 0x284197876f04b6) (w 0x256c46642d185fa 0xb5c17e832f05a2 0x2843b78327043a 0x2aec10a421d84b6))) (q (q (w 0xbf608782d18882 0x87437886ff11ad 0x1fac7844667865e 0x19fe0988197032a) (w 0x272403a84ab08f9 0x2f1432d865904ae 0x123403a42578cf2 0x1c5632c85ef0dcf)) (q (w 0x1da3a4c32f119d 0xe9a03bc76f043a 0x71a02ec3a500ba 0x1e5c68d896f1962) (w 0x279c46686ed00ba 0x208446680771dd2 0xcbc10e876f07a6 0x3aa432d405d8cce)))) (q (q (q (w 0x2f142d687f70afa 0x8743828a7d0cf2 0x1de175832f077a 0x256c197809b0e0d) (w 0x96c3b780a105ae 0x1de1de8077064e 0x4b601f80930259 0x1342af8ea10261)) (q (w 0xe9e22084c2874b 0xcbc02e8a1311ad 0x156412b87028fb7 0x16d43ed87bd031e) (w 0x13403b88c30baa 0x1d24096832f0c62 0x1dbc050825b043a 0x10b442e857c84af))) (q (q (w 0x83402c8b3108f2 0x65c1bf87dd0482 0x1b941d281310176 0x95c46681c10abe) (w 0x1dbc193804d0c62 0x17446b874904b6 0xcbc03b88c30142 0x906373865880b3)) (q (w 0x9a433c8bc501aa 0x32cc22b885919fa 0x3ba466888c30fda 0x199c10e821907a6) (w 0x1dc050805d11ae 0x96c3b781c1065e 0x15ec2498bc484af 0x1c1c2d685bd0e0a)))))))) (q (q (q (q (q (q (q (w 0x15ea23cc3ad027a 0x10ec50e84d915fa 0x4c411c822d0c4a 0x2c2aa809308ea) (w 0xfbc165807d106e 0x1dc461805908f2 0x1ef40e0832f0e92 0x28412d83b504ae)) (q (w 0x215a116c3270ede 0x26c52342398d2a 0xfba12bc32f045a 0x1b2c27082571a76) (w 0x233410e83270d22 0xb5c197822d0136 0x2843a4862b0ede 0x329c3ee823c84af))) (q (q (w 0x2854349800b041e 0xc9c16b8257027a 0x1d24050825b0ede 0x1de19780771186) (w 0xf0c1e289b304fd 0x29944e887070b3e 0x233404d80771dd2 0x235c02c87cb045a)) (q (w 0x1dbc1e9832f00ba 0x1c0a02cc25b0212 0x17668d896f036e 0x2a03bc683036d) (w 0x124c24a813d0e6a 0x6de64c80a50cb2 0x1c12116cc5f0d69 0x43c68d870306b2)))) (q (q (q (w 0x13ac11686f10742 0x1a9c35a868f13c2 0x8b602c86c90c86 0x1ad403e81b7087d) (w 0x8b433c829d0a7a 0x164321821d0ede 0x8b621f864280fb 0x165c1d481510f2d)) (q (w 0x124c09e423d8b36 0xb2e10e86fe84af 0x2e34180435980fa 0x15ec0c980fc87df) (w 0x8e42468c63001a 0x64e4f3830081fb 0x144c2cc82350a5d 0xb2c35a86430f7a))) (q (q (w 0x2a11ac0590dfa 0x162411c857d025e 0x18c4783818d0dde 0x1bf411a85590a7a) (w 0x13410e876f064e 0x1ad412d80a106b2 0x1d2097c0590596 0x17dc2818e9b027e)) (q (w 0x1b940988195032e 0xc9c09781c10abe 0x2841ac804d0ede 0x16416586b504b6) (w 0x1cbc41b8130825f 0x1bf40e0855f074a 0x1dbc1938c8d1426 0x7435a86c9009a))))) (q (q (q (q (w 0x2841ac82cb025e 0x1b92098c05904b6 0x63c02681c10cfe 0x28d437e413f8ab2) (w 0x4c4328813f032f 0x1dbc193812f053a 0x1641ac825b0142 0x4c64b78214825f)) (q (w 0x96a11ac4950cb1 0x4bc19380a1076a 0x2bec32c42cb8ede 0x317c2a789b686b3) (w 0x4241e98c3b1532 0x1bf432189e104b6 0x4bc58786b50eda 0x96e16580590ede))) (q (q (w 0x1ad437e89e109bd 0x7429e86430806 0x874050876f04b6 0x7602c82cb025e) (w 0x7433c82cb032d 0x2c8c0a7401d80b2 0x2a02cc147046a 0x8e464c813d106e)) (q (w 0x1c6c19b863e8143 0x4be193808d18fa 0x65e23886f50629 0x120210eca590115) (w 0x96e327864b0d0a 0x125a165ca130df9 0x6c591899100e2 0x103c26a85fa866f)))) (q (q (q (w 0xe962808b231322 0x1b743478a510ca1 0x103e249857a8807 0x2122238ce4b1d01) (w 0x3a040a387ab09aa 0x344c0837e88eb 0x12062168db288f3 0x70442684b10ded)) (q (w 0x1b2224bc5550e2e 0x125c3b684d5947e 0x3a0436e449793fe 0x28fa24bc071092e) (w 0x19cc37f44df8eda 0xc0e1d9830289c3 0x14fc2f284ab0af5 0x12ac69f43b38a76))) (q (q (w 0xecc5fd800d0afa 0x12ae0c28d208767 0x1bfa1eac5c507a9 0x1bca097c01d025e) (w 0xae2281c33117f2 0x1c1c2cbc76d066a 0xc9c63e459b9116 0x122404546678666)) (q (w 0x1b9637086fa8cff 0x14ea373c4311b15 0x19ac37046f78ad2 0x28b238bc6ff0df6) (w 0x2fac00d8e9103f6 0x7ee0728cf70a7e 0x1cbe37989df0df9 0xc4c18781f506d5)))))) (q (q (q (q (q (w 0x1fda3a4ce8101ce 0x1f0c03a4797875a 0x1f2e565837a8f7b 0x11fa373c0e50dcd) (w 0x1b0c1b18c8d0b5a 0x10543a5871311f2 0x23dc37d86010c1a 0x1bdc33681fa88ff)) (q (w 0x1bec370866b01ce 0x16f436141fb8dfe 0x229401988168cdb 0x1f760198eb28fb7) (w 0x8041fd87db162a 0x27a404a82850932 0x1b0c2e285c70322 0x1f6e6e688e6850b))) (q (q (w 0x2c5453087dd0401 0x24c24c83fb0fb6 0x14fc142888b1b06 0x15f46168981095a) (w 0x171c2d6866d0af6 0x382c67286c30b8a 0x199c37f8c131d5a 0x2142049c1fb08fe)) (q (w 0x323447341fb891e 0x16f43fb8b7f1b86 0x23dc64688f8850b 0x13443124285850a) (w 0xc4c128822b0466 0x12942ba4233981a 0x86c23786d3093a 0x1dec44382710c1a)))) (q (q (q (w 0x19e435486a70c2a 0x5540488261107e 0x4cc20a888b0fb6 0x24411986068123) (w 0x30b420681710af6 0x14fc64f85f10bca 0x199c17a87490a76 0x39c037815700e2)) (q (w 0x19843708e0b1d02 0x24604986ff0df6 0x24e18981f904a1 0x1f540aac3f70af5) (w 0x64400b80950932 0x7dc12983af00f2 0x39c31c801b00e6 0x304c04885510516))) (q (q (w 0x1bd431985368437 0x9ec27b882e8467 0x1c9410d86ff03ee 0x2442a8828b03ee) (w 0x86e04880e70c72 0x1c5a128c66b0dfd 0x5a10dc0e70436 0x94e12983af00f2)) (q (w 0x15f2138c5510a75 0x1b921d7c00d1722 0x1894303427184e2 0xc4c187836b0456) (w 0x1ae429d853f08ca 0x24410d82710d62 0x86c73580908437 0x2446408e808123))))) (q (q (q (q (w 0x86e40588948123 0x1fda115c2330a75 0xec447342339116 0xfde2d6899a84e3) (w 0xec447044658af6 0x123e2a4863e88ff 0x2c5410b80f91149 0x3e411b8a94842f)) (q (w 0x27a410b88d11146 0x85e1d9867304f6 0x1bfa1d9c24b131d 0x85e04886fb042e) (w 0x51c6168d3f0af9 0x11c42bd44998f56 0x12644cd85ad0afa 0x85e10b86fb1d02))) (q (q (w 0x85a238c3cd0e6d 0x31dc3fb44998cda 0x1e142d5449d97f6 0x2e242b88077180e) (w 0x4cc28d862f0b7a 0x338c29d85f102e2 0x1754292849d0fee 0x1bec3fb888b02ae)) (q (w 0x126410b86ed1d02 0x24439341338122 0x4ce60981330e9a 0x14dc29d8bfb075d) (w 0x4cc2a880910cda 0x2c733899a842f 0x15f424985ad0b92 0x24429d8bfb001a)))) (q (q (q (w 0x126610b81330aa2 0x3a043cd806f0635 0x1544119853b17f6 0x24424c82170266) (w 0x33ec2bd406f9826 0x15543368537185a 0x30bc2bd413380de 0x4cc2f4806e842f)) (q (w 0xc6e58a86dc8267 0x2f72099cc130265 0x2a940aa4499978a 0x64412980950faa) (w 0xa0413d80d900f2 0x38c270842d0dfe 0x155469785af0a6e 0x8aa03cc13300de))) (q (q (w 0x1bc2aa8079050a 0x17fa03cc06f0bd2 0x1e438985090a4e 0x1be03785550266) (w 0x1e6329825d0705 0x1b9206cc5bd1705 0x38c2b4413380de 0x51c1d7853f0a6e)) (q (w 0x18ac106862482ab 0x1bc0aa871684a7 0x18bc3808dac82ab 0x14dc1c1c4150fee) (w 0xebe03781550ad2 0x1bc1d780e30e2d 0xebc1c1853e875f 0x5343e9415582aa))))))) (q (w 0x1234006805980b2 0x4cc2ec81548707 0x38e071825082ab 0x38c29f8c2d08c9) (w 0x55411585690266 0xe380de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25390246369237135664635928),(1,8634085142771348127850),(4,2767335909264548052996),(5,13825851550),(6,13557252186),(7,131404525953194),(8,508960090314416201),(9,1139537712271237289),(10,118761551470749),(11,734173611150237787),(12,878288799226093659),(14,1474617),(15,292768064398008357),(16,7869763114865550529410070061744152),(20,5503574089),(21,3136239257296285614109),(22,905329640121507961),(23,46732801286169),(24,1067471873238204571),(25,218257487716356),(26,1085491218744877209),(27,14647012061241271402500),(28,12483231795),(29,8560068465856640999560),(30,905329640121639065),(31,72846303955395498699202713),(32,954873082366435352),(33,563003285842690072),(35,145138219417609),(36,145140366901257),(37,37783027522080015229632516),(39,11275534473),(40,13423018121),(41,13423149193),(42,4427569894748198289431),(43,68725181661261),(44,8892393622245230207066),(45,28110366433419391318294546),(46,215511863140446),(48,1842014031989407748),(49,319523),(50,30789882658838),(51,1000289404063883448084546781216),(52,7584178218),(53,307032101584111000490510352388),(54,423388398255464474),(55,139103322153152),(58,13691617436),(59,215511863255070),(60,4807512974986967763187272443584670),(61,1058457525413044379),(62,1135039060915945529),(63,1648379043383091231),(64,1237083),(65,222656339492894),(66,594282856382804851002612981913),(67,35738087784470),(68,30789681332243),(69,959373385405841557),(70,8744797139563191902377),(71,959378883769442473),(72,139102516674741),(73,864790645868527764),(75,68724644552745),(76,61029204221977),(77,123157382684724),(78,8892235973167320187033),(79,423385099720179716),(80,8707921675709886980186),(81,6510207001),(82,1071986469458370723),(83,6789217021240908742693),(84,562985691710423069),(85,13020446739),(88,34088618729491),(89,85232590976020240381853719),(90,2515256502544317142195839655182340),(91,46734747664413),(92,106663500800149),(93,1269911),(94,873787398487720084),(99,20605488343939929392139940029920411652),(103,83419017869234500008083474),(104,8855414542612864827489),(105,11476992165),(106,8670811975745275109466),(107,873797844385079445),(108,864793395116859444),(109,7527145386516227129506),(110,959373384130732181),(111,1157557611157397679),(113,9335106460721249517658),(116,1747438439814627332),(117,116558635663509),(118,130306625151181),(119,5841571669986556110359219056902168),(120,72846562344937564032196784),(121,4464494911942574907421),(122,30789681274905),(123,3136306820637551632425),(126,71335294367421991145013338),(127,72846082607973014214877320),(128,7584079951),(129,13087473815),(130,10604445847),(131,10940039319),(133,68725986992192),(134,807162598313352098548126261257),(135,1769956437951479812),(136,8301994212053134778540),(137,3136198711703888928790),(138,129205569806511),(140,1783467236833591300),(141,123160269275287),(142,1153027619291398254),(144,1823999633479925764),(146,113262248312986),(148,557138306830746684840423358600),(150,72846488535426226478981273),(151,9335092949921897054265),(152,215510789242926),(153,139104328786112),(154,1769950939722170372),(155,1270046982769172501),(156,131952670105653),(157,309521582631532223783286022148),(158,113262651236539),(159,68009936571627931669176473),(160,87421711769690),(161,873801142919995547),(162,873787398689087578),(163,102814874558554),(164,97926570480519812097810498),(165,873787398823305306),(166,102815008776282),(167,873801142919979098),(168,1805985234970443780),(169,1008922877649961085),(170,1139527817136439483),(172,163423802475829897463320428548),(173,1135023662652162068),(174,1906771832616264286537480967405586),(176,9335110973667598205121),(182,8892344059559786389657),(188,270367),(189,8892398125847408025761),(190,5503410211),(191,131957100691550),(192,770095),(195,876612),(196,8892371093803075444872),(198,574471886302535611694217109640),(199,7859218305039585222809),(200,105565667049642),(201,12483231841),(203,71335294236807156456661082),(204,122608902725799),(206,14124710800984834217077121922566864900),(208,2292152473993411290722491982618628),(209,279803768798019353194028081156),(211,436900846605934617),(212,227806659927640986616747671556),(213,9298167925029462835233),(214,131948912320607),(215,10625756950164884652056),(216,1297089473536073756),(219,71939794188746145781997658),(225,105563922063512),(226,1008894837821505688),(227,220457316237342),(228,67706930308417389077921940),(229,869294245428871316),(231,53882176970787),(232,954869236425367636),(233,48854848707451835698787944794763354135),(234,224855362748446),(235,95668787273893),(236,128654538793125),(237,11476992167),(240,8389304403),(242,54431530131476),(244,29923718192787046327877636),(248,10773132750418941878306),(249,40047699464044946055917370423402373273),(253,123708951257178),(254,213860246470686),(255,14499438098204355371012),(256,217708537167902),(260,1324083581899038754),(261,815247751231381667),(265,8892344063958369771673),(266,215509513912350),(267,999917878827876442),(269,837753100084928570),(270,7859186774895196709013),(271,1080992567657357396),(272,1751936541212688388),(273,30789480030244),(275,1139539911294492825),(278,102266662002808),(279,9445818439365110915232),(280,102262635249746),(281,12886425691),(282,1071986469458436186),(283,128655746220095),(284,1062978720179544154),(285,1787965338231652356),(286,2515258979331090037139363674292228),(288,8781713157801966272602),(290,596758735206785338210514182297),(292,18279055395106902291370673281098285060),(293,23576378033471526839533598),(297,8892402627246200004771),(299,8670884051483536875610),(300,16912416828),(301,99740328162840927363678250),(305,544971292596912173),(309,5570519096),(312,1080966172667027519),(315,19948973304261590514810884),(316,1062978717562134698),(319,23576414872910430543773720),(321,9298113881829974696000),(322,1080992566315794523),(323,20771155016057095207943373711154020356),(324,752701396169895883961522225160),(325,972894630990749858),(326,16980467741),(328,7181082665),(329,237712598388891330329757057028),(332,842226462806990930),(334,131957099790447),(335,23576857671343687828996100),(336,2251582701816766806388228986699829),(337,237708971168674597677161480196),(338,7600927858111322349730),(339,128656282918948),(340,1967604204936641326884544569311236),(341,131407411994782),(343,71032915225967506482290846),(344,8120606767),(346,216060678782980),(348,123158187991104),(352,91882531754807221935243304),(353,4362510374),(354,29017208394613598349279262),(355,1369129474381414440),(356,14499577742232557813764),(357,123153691902037),(360,26307371054),(364,1751946989861617668),(365,508957890351472681),(366,106115422830751),(367,9298240000219713241181),(368,1080978823360118984),(381,3615944689499939184691),(382,3136288791394024390660),(383,1769961388371099652),(384,12483231802),(385,215509514068031),(392,1274554980711415812),(395,8670839012186446307418),(396,1765463285496799278),(397,128650914439230),(402,23112637541329491207911654199324550686388229881886),(404,864790095777169460),(405,122059347935322),(406,122056462278746),(408,11274821689),(409,12886147129),(411,72846562340419668203036763),(414,1035879045948416041),(415,66524815990829),(416,1067452628764737684),(417,92367097372725),(418,1035911485299564597),(419,4169292959168036372505),(425,1067471873238204572),(427,8781713157804315213980),(428,596759038729742038647629684905),(430,237712598388891330330898038788),(431,23576857594774246886965252),(432,2804202359321729925138),(433,7584178250),(434,8707732500335073534116),(435,105565532881048),(436,101716906541208),(437,105565532782744),(440,14647097645578318028804),(441,123153356029984),(442,309507981847167220024070062084),(443,33853834082342191931998238),(449,8892393622246438428762),(451,534942657727371862119263550773166782775300),(453,9335110964320407085237),(454,1613931),(455,864793395117137981),(458,76169706090039430430900260),(459,441388501771419693),(466,633898146676455130863257477283),(467,4612194971918484619268),(469,878304192523108507),(473,272379150286434185972235386910),(474,8892344059559383736473),(479,7583785007),(485,12886466746),(486,131957302050973),(488,13893099706),(490,5302198294),(491,68725986992193),(493,20771155030916003194750598037098479620),(500,563012081935671300),(501,213862461562910),(502,129205368479919),(503,102262635372651),(504,2231330004285510533606337467875332),(507,14966849722),(508,25692477869176789232009237),(510,6577250371),(511,7584178266),(512,4631060533),(513,128657089167480),(516,1468227909583437895),(517,16912416860),(519,129207516127322),(520,1053925883272618008),(523,864783497633407033),(524,4899495972),(525,213861655527428),(526,1769943793567760402),(528,1769966883714555908),(532,11953868503918762827842),(535,504461436542894110),(537,112163609419970),(538,8892375605648435757214),(539,116561924366530),(540,70126220906305177406480579),(542,1053947877195776053),(543,102262970974261),(544,696399),(545,15033909368),(546,309514329777694406795977916420),(549,1080947481573720121),(550,113263121064130),(551,1080992566852051016),(552,309510702373046264403469893636),(554,14966808735),(555,188186231035255650212670308356),(557,30789681405993),(558,307038147393944822736010575876),(559,279798025736176287515788148740),(561,1013432526000758983),(563,188186230592479744849797677060),(565,65970809076227259097121623831558127620),(566,72846082666530256543350977),(567,22971509232241996432949276),(568,594282856345771753465701400725),(569,213860581916676),(570,9335110969817965224026),(572,8744612477682335301722),(575,1008908577555357759),(576,1040448625468580035),(578,113813212455002),(579,8892344059558376972345),(580,112713566543962),(582,129206375243866),(583,10201530459),(584,279803465976201081883405434910),(585,129206509461594),(586,129206240960602),(587,9335011880730558144632),(588,1080992566315745332),(591,1486240109874995269),(596,8892389116999288594608),(597,5503442975),(603,216060678823940),(604,6308929567),(607,168795674308222898375525628857430738960388),(609,37783101209966673307877380),(610,50033483948105),(611,1765471532303736878),(612,77380144848956313791013033),(614,114912388505794),(615,72846340934455337573286041),(617,756688306792259624),(618,131949449273438),(619,129758144356522),(621,72241878047170969931948168),(622,2804202364819757826052),(623,123153356300395),(625,3959881766),(626,66524480446500),(627,193138595101828088074137124868),(628,76169706090039430430769172),(630,201765618565150),(632,12396644407632502292552),(633,34156213070658343929102364),(634,18611139240499724157555140947368673284),(636,1751966780735529006),(641,12886278201),(643,596758131850810791253706711209),(645,1008921229322191048),(646,1071986469458518211),(647,1080987069898653896),(648,76171182144862936817533125),(651,18777292744922180725795968438132506648),(652,6577365011),(656,4612167956369712259076),(657,13626128583350277216233627902372184068),(660,382851601817575460),(665,3136257265096450080786),(670,1884280),(672,1071986469458370715),(673,87971467575317),(674,45634497740838),(675,72846340934458636645220488),(676,745497),(679,2535541383796032206437093642272772),(681,810731502320705588),(683,70125999495830099249889416),(685,596756620472152828833902698649),(686,235231277369251942769885536290),(688,309517351723317569093844058116),(689,123710025097306),(690,123159866671304),(691,119311240331416),(692,123159866572952),(693,1135017063367745556),(695,23576488659887275137712132),(697,7527127368818041839772),(700,122609170866266),(701,14899822682),(702,14899429466),(703,123158859563103),(704,15034212443),(705,2535581004225256741274109222256644),(710,6107603021),(715,123158187991097),(717,123158188736569),(724,4077244706686494667585091468992662),(729,9297996775047603691573),(731,9298167918428433375284),(740,123710024704090),(741,3652874208093711826997),(742,8302034751047790207129),(743,15034212527),(744,8560118007651766681736),(745,1751959085228187713),(748,16980517099),(749,596757225156387529087012618404),(750,131957033337000),(751,2804211377517107675164),(753,1769950939722211332),(757,1053958874460487732),(758,596759038692803510105420464289),(759,1085498367852109997),(761,8892344075503913148573),(762,15052975554246677725256),(766,14315015712157244555268),(771,230),(772,237712598388891333078536126468),(773,161631296618535),(779,1135039055815106667),(780,123157785346142),(781,131956428636255),(782,5704851476),(784,1076487315944407203),(787,8634085149369223168093),(790,1062952328142102692),(791,901211),(794,11327987038219267693487300229837608219092011073540),(796,1013427027637010588),(797,1135006073419169829),(798,954862088324022309),(799,10201530392),(800,77380144799411771362508952),(801,12080578612),(803,1058458074095050908),(806,1071986469458395323),(808,14228062292),(814,1324112719359836199),(822,131957100380251),(823,138554573168874),(824,1085498367852257482),(830,35737886408742),(831,64382863973879465500647514),(838,106115020169379),(839,13422755912),(841,132507192058014),(844,900812289283104805),(845,112161730027669),(846,959354692097491097),(847,181974409265182),(848,7379454280955094016037),(855,7527086824326700425365),(857,963150901760694301900329451550),(858,16912449656),(859,141304157438144),(862,8892398120349648748704),(864,72846340961476385917362334),(865,131957100380254),(866,141304157569248),(868,16107110512),(870,436900847008940098),(872,8892402623947866644649),(877,3959758873),(878,15704457322),(879,5192893617573557325512256091717806),(881,544964695325745172),(882,139104328876224),(883,959379434062127257),(884,138551351017535),(885,131954281152569),(889,12885884992),(890,111063157874778),(891,1008923427942367380),(894,15033368672),(900,51680805011503),(901,14499586727437553278980),(902,29017097570010325697396760),(903,1751937640858533892),(904,77380144857965714686615757),(906,72846562344939210748952666),(907,139103254872220),(908,33551639439835496391606276),(909,11275272232),(910,1765462737083285569),(912,141304157569216),(913,1080966177231274104),(914,959372285894262948),(916,8892389116447317893159),(917,10201006085),(918,1135006072345428006),(919,15033958520),(920,1751954687181103108),(921,12349513835),(922,873802793865199775),(924,10773407481541821866024),(925,14315236392937032220676),(926,12885368885),(928,8892398102755314958496),(929,3252489),(930,745531),(931,9445602264933326889115),(933,1008923427942727861),(934,12885884991),(935,3186987),(936,132507057873052),(937,109959216537669),(938,2535494342074576246468695285792772),(939,72846488553457669969150128),(940,3219749),(941,309510702520485097457238376452),(942,116561655300165),(943,3219755),(944,3252501),(945,46733002686495),(946,15704457315),(947,3219739),(948,12483231838),(950,15033368671),(951,12886376505),(953,9298240000213807407177),(955,3219787),(956,3252517),(957,4161208355),(958,6577365069),(960,279253966578393135),(962,3219805),(963,7583973455),(965,7181344845),(970,3219773),(971,1564763),(972,117110136447129),(973,129205166956698),(974,544971293200793622),(975,3219781),(976,3252549),(978,7181017129),(980,3252551),(981,111063225049178),(982,3187019),(983,213860515168302),(984,2170406013821763991012568356585476),(988,102265856147513),(990,7969952806080502579356),(991,68725181472797),(993,972894631259185314),(994,1153060608935805085),(995,3187055),(997,104466154897515),(998,128655746220089),(1000,434181),(1001,132507192090782),(1002,8523323606392395554974),(1003,7527140876318724554900),(1004,122608902586519),(1005,1080969476168679536),(1007,837769048171569300),(1008,5704826902),(1009,131406673731742),(1011,1135017065582338117),(1015,6510256153),(1017,9445818463007362638025),(1019,745534),(1021,213862192758814),(1023,72846488539946320928448670),(1024,7181443151),(1025,105565196378164),(1027,745494),(1029,6510305305),(1031,128655411159199),(1033,3758506015),(1034,1080980466318458930),(1035,4362485785),(1037,62129588412507),(1038,102266125508775),(1039,3320792278522405650501),(1041,128655411159194),(1042,160532120567848),(1043,855786740920442978),(1044,8634031092433759412376),(1045,7158178962800133701722),(1048,8892344059558376972351),(1049,213860246609950),(1050,77380144713827433846145182),(1051,104466155298906),(1052,9445818456958437687386),(1053,9298240007917838893258),(1054,123707608784986),(1055,1071985917353828522),(1056,8892407130847639511201),(1057,76171182144862936817508547),(1058,999905782454829146),(1059,9445818464107142906029),(1061,8855509141296394911912),(1063,7121271936912240222271),(1065,129207717453914),(1066,122058341326938),(1069,1080994216724250824),(1071,37783101255006519147585540),(1073,532511),(1074,37783101264007120392880132),(1075,1480774375829637900831770332594180),(1076,8389287981),(1085,237709877973728782491456970780),(1086,1153027620029792431),(1088,1080992567657922672),(1091,837753097735831590),(1093,12886425663),(1100,8855491107657438675016),(1191,8892344070555641061536),(1193,1008922878186094661),(1194,8389140533),(1195,901179),(1196,139104127639708),(1198,1351778),(1199,14295400517),(1201,954873084245794868),(1203,4161183769),(1204,6510043167),(1207,794655),(1208,8744815139666842198179),(1209,8781713157804248031390),(1210,34088618967065),(1213,828761843413196851),(1214,8264952076524132671509),(1217,1008889885857923154),(1218,7382851658),(1220,117110136406169),(1221,1085496718316355754),(1222,128654941421636),(1223,7382851626),(1225,53330676228116),(1227,53881774612516),(1228,4362510361),(1229,12886425694),(1230,6107602949),(1231,98959805005829),(1233,3252519),(1235,6510305342),(1236,1826878),(1238,46733808017433),(1239,696325),(1241,925775),(1242,671823),(1243,794686),(1244,382836758209134611),(1245,647230),(1246,122608432963758),(1248,8781690621113876734121),(1250,663631),(1253,1736709),(1255,30789882642452),(1256,508960090515644448),(1258,8892199942721839112352),(1260,8389140539),(1261,6107439135),(1262,770113),(1263,794689),(1264,983045),(1265,901185),(1266,4095469952427918483488),(1267,794683),(1271,70126220433344742958710806),(1273,50583239729188),(1274,8892344075503443386521),(1275,123159530176595),(1277,77380144830941916288123055),(1278,9445746397715736567965),(1279,16980517057),(1280,14228742341),(1282,6577365065),(1284,68725651284021),(1285,1153027619291398207),(1286,6308765721),(1288,10994759399378321236002),(1289,8389402709),(1290,7121298993149453263001),(1293,563003284097818649),(1294,13624737991),(1296,1071984270165729319),(1298,62129789739081),(1299,837768498012176421),(1300,737845815053625575022625390626),(1304,4899495944),(1305,6577299529),(1306,901217),(1307,7584178273),(1308,876580),(1309,6174711828),(1310,131955422748872),(1311,7584178270),(1312,6577365042),(1313,12483723315),(1314,6510092319),(1315,1564766),(1316,6174711876),(1317,50583239802953),(1318,62129789476905),(1319,6308904985),(1320,7181344841),(1321,9298212961028018126922),(1322,6308929558),(1325,11216124833512066236456),(1326,6577340469),(1327,698093680531562549),(1328,7583834159),(1330,508960090515800137),(1331,3136198723250170396697),(1333,32989107363876),(1336,6308978713),(1337,1071984270166769703),(1338,51132458672198),(1339,1613922),(1341,6510305302),(1342,770107),(1344,7181320227),(1346,7382507579),(1347,1957950),(1348,53880633597987),(1349,138553499058300),(1351,61028600242249),(1352,1135006073419169890),(1354,66524614664214),(1356,68725987065885),(1359,62127776210985),(1364,58829375496245),(1365,15705358435),(1366,562996688168656921),(1367,35738087784486),(1369,8633941019887496151101),(1371,123157383282747),(1372,70126220762172394527023240),(1373,31),(1374,6308806681),(1375,1459212463857270820),(1376,460536666566192133118213062684),(1377,138552692867132),(1378,72846562326919315621159088),(1380,46734143496233),(1382,61026653847599),(1384,123156108107928),(1385,46733002711075),(1387,129205368479907),(1388,7382769755),(1390,138554169589859),(1393,68725584076829),(1395,102264782676026),(1396,8389402715),(1398,855786745148768419),(1401,864788446912536744),(1402,9445746381771072995485),(1403,9445818464106941358256),(1404,110513401315385),(1405,596759038729724008855957414057),(1406,745542),(1407,68725986730013),(1408,562980743303954461),(1412,129205368479917),(1414,252230719546728493),(1415,139104396075201),(1418,7584178238),(1419,8892344072204908503199),(1421,4563836973),(1423,123158188736570),(1428,1008928922883293336),(1429,4464440855001540362265),(1430,92369178271801),(1431,117110337872029),(1434,106115020202153),(1437,14499375044511104409618),(1438,1486237360290619461),(1439,382836758209175577),(1441,53332018872397),(1443,3959734294),(1446,7181320242),(1448,3468397758508429402131),(1453,6577414194),(1455,6577102889),(1457,62127776063529),(1459,3959881750),(1463,8855491107651666583633),(1464,70729539901773598943952916),(1466,309519165517875364508916326404),(1469,9445746397715535241369),(1470,6308716575),(1471,6308765755),(1476,671775),(1478,7584178235),(1479,7181156399),(1481,68725584339017),(1482,4563836969),(1487,6107414559),(1489,1071986469458256035),(1490,1080992566315180096),(1491,5704851492),(1493,50583239565331),(1495,596756921522908011636685324451),(1496,8892393616748611903657),(1500,46734747705364),(1502,1080992568462663776),(1504,14647160697073082892357),(1505,6510256150),(1506,1080992565509873716),(1507,128654940856372),(1508,7449755727),(1510,8389091381),(1511,6510313503),(1512,1013423178809458849),(1513,1135039063197188138),(1515,68725584134173),(1517,6308405267),(1519,105565196607540),(1521,68725584175133),(1523,72846562344937564031951017),(1524,8389091373),(1525,130305551278274),(1527,7158151941202839290006),(1529,1342130966160039973),(1530,62128782966847),(1531,1080992568462540859),(1532,105564391546937),(1533,98966449619093),(1540,62129789575241),(1541,508960090515644445),(1542,1067470223366881461),(1543,9298239982624574505070),(1544,2287662005008608698387),(1545,16980517089),(1546,6510305350),(1548,544964694386090003),(1550,62129789313065),(1551,6308798531),(1553,6308831299),(1554,50583642480708),(1558,13624737989),(1560,499930348118155272),(1561,1139541563380555949),(1564,68725986779165),(1565,8389402701),(1566,508960089106128937),(1569,423388948615307290),(1570,7181393970),(1575,68725181423645),(1576,4899495958),(1579,77378853383192179748634782),(1580,106115020128409),(1581,68725181521949),(1582,5503361059),(1583,8389042221),(1584,123709353992393),(1589,1067481767097942170),(1590,123159530963028),(1595,12550619199),(1597,138554371817629),(1599,7181082669),(1601,6308929561),(1603,745537),(1604,54431530385428),(1606,7584178267),(1607,8892344059559182467225),(1608,8389140525),(1610,382851051658977300),(1611,831929559864841930209755471897),(1612,1062978720179380399),(1614,3758506031),(1615,1013427027838517396),(1617,8744815148463941968026),(1618,16980385985),(1619,71939609532131683140452521),(1620,1139541563380416668),(1621,30788473266196),(1622,508942495779274799),(1624,7584096335),(1625,5704753181),(1626,382841706615603229),(1627,5704917069),(1628,30789882634260),(1629,292768064398032925),(1630,106115020071065),(1631,7583948862),(1632,4464494904794943995929),(1637,8302034751046783852729),(1638,414377900465430553),(1639,8892389116447317893286),(1640,8389304397),(1641,6510313552),(1642,3959881753),(1644,1080994218401947820),(1645,7382507551),(1647,1067454278904684692),(1649,131954281152575),(1650,5),(1652,9445818456959444754633),(1653,1468226810340245570),(1655,954868684320129088),(1656,954870333856481429),(1658,306275564543836180),(1659,118761551470745),(1660,14497259618),(1661,131957100634304),(1662,8389353557),(1663,1085494517682479270),(1664,118761551593493),(1666,8389353549),(1668,7859195713916340969522),(1669,4362412067),(1670,117110941851801),(1672,901167),(1675,68727060938797),(1677,925743),(1678,101553938244177959315898416),(1679,7584047183),(1682,139101845414044),(1683,101167217746073),(1684,130304880107693),(1685,72846562344937562890952873),(1686,6789217065226944659604),(1695,1157548814259364036),(1696,1044962120431878255),(1700,72846303896839356083912840),(1705,128654940602420),(1706,138554169589828),(1708,954855487160614965),(1709,69516260236168129312702492),(1710,1053945128685944986),(1712,72846340749793457857699976),(1713,68010268680583499793031353),(1714,138554169589796),(1716,102264782405655),(1717,954865385785245754),(1718,1080992565510340720),(1720,15436873823),(1721,138553498501215),(1724,116560715472954),(1725,131955623329875),(1726,8855392020768249675860),(1727,6577430605),(1736,9445818439364909588640),(1739,128655343255610),(1740,72846451614928575923609761),(1741,138552693194835),(1743,1135006072345428030),(1744,99517144965268),(1747,70729244834918368939991101),(1752,414377900465627165),(1753,1040442578087477443),(1756,53332622811205),(1757,131957100691567),(1758,105565196886075),(1760,8265096218102433816648),(1761,1053947878404079679),(1762,4362559513),(1763,53882445512727),(1764,6577152056),(1767,1067482317927702682),(1768,138550948364351),(1771,128655746220126),(1774,67706967197416781753049240),(1775,123158188736622),(1776,436895898602479645),(1778,101167217877161),(1782,15436562526),(1783,131953878499422),(1784,1053925882802716754),(1788,123157785337914),(1790,123709353599129),(1792,131957100331102),(1795,106115020169380),(1797,123709353795737),(1806,131953878499438),(1808,954868686601961556),(1810,1085491219281576092),(1811,126456723570813),(1814,8389304349),(1820,8707678451092096893097),(1821,8892389092256921264297),(1822,1080973869248692309),(1825,116560312819764),(1826,1053965470187978848),(1827,8892344059559182409888),(1831,954865383973224513),(1832,8892344059559786487977),(1833,3136315825087020687397),(1834,68725181620297),(1836,8389410861),(1837,123158724862024),(1838,1008908583192756275),(1839,954852741670437013),(1841,130304477405357),(1843,12550791322),(1845,117111478722713),(1848,1058448727910678691),(1854,1139539910489088153),(1855,8301940156211544694937),(1856,16980467868),(1857,12886425710),(1860,8855500134100294574284),(1864,99517144998041),(1865,6577168429),(1866,9298212978621948969053),(1867,1351787),(1868,1080969476168458352),(1871,8120606751),(1875,123158187999326),(1878,139104328958109),(1879,954868680696004658),(1881,8633760831917707952178),(1882,116560715481151),(1883,15436873914),(1886,34088216240153),(1887,68725986992201),(1888,122609775099988),(1890,1080980472224153698),(1892,6577365045),(1893,129205166956638),(1895,62129789476909),(1896,30789882658835),(1903,864793386795024406),(1904,72846340749790159054356616),(1906,7181344821),(1907,138554573168797),(1913,1135030265628278842),(1914,138552692932692),(1915,5841571669986556092340422500909080),(1922,70126220865768382243831944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473639 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc07185d90265 0x11fc47940e382aa 0x55661686f48267 0x16b42be81470e2d) (w 0x8ce0a3837c8457 0x1bc1158a470e2e 0x18bc3808ea68457 0x14202815c84a3)) (q (w 0x8043d48ceb000b 0x2bf40aec4ab136a 0xebe14b87010a36 0x1fdc317825106da) (w 0x8ac03780e308a6 0x15f41d88a5e8457 0x16b404d82b91bf2 0x94603780911336))) (q (q (w 0x9421d8c4950901 0x1436642518456 0x305428d8bc9000b 0x101614b870116fe) (w 0x1b6410087a90811 0xf0460a851b1792 0xa5c20288d905ca 0x3643fb862f0266)) (q (w 0x8ac071845304a2 0xda037c09100de 0x48c2b3403785ce 0x33c472f88448123) (w 0xb84265857a81b3 0x36408f85f70962 0x33ec75686ff00de 0x19b418683130122)))) (q (q (q (w 0x246037860f03be 0xb444ba80fb1675 0x1f3418f8cad196a 0x8dc49d89151772) (w 0x1b5430088f7120e 0x1bc17a80910da6 0x397c0758c6a8123 0x2454646891681b3)) (q (w 0x4040c283b281c7 0x47e51f8b150cf6 0x47c4838a051229 0x183c0f781e71d8a) (w 0x245407980c68247 0x18044cf88f7120e 0x17ac3b781230daa 0x98c015810e818f))) (q (q (w 0x16f422088f70e3a 0x48c36a86010b1a 0x1dbc06380e3133a 0x1bb404884030bd6) (w 0xae1b685d500de 0x183c0f781e7023d 0x3b12048c8c90c02 0x3882063c06f0c02)) (q (w 0x31c44c867b14a2 0x3332063c02b00de 0x304415a40e38b22 0x2e9c5028bf30daa) (w 0x20c10a878901e7 0x298428988630a62 0x23dc40684251376 0x24ec47289151b86))))) (q (q (q (q (w 0x1bc01580c7120e 0x31e27686888057 0x1c14091c763159a 0x35ec0148e3d0daa) (w 0x1bac3228909122e 0x97c39a422b80de 0x8ae115802a846f 0x24243228a8f018d)) (q (w 0x8cc03a4251922e 0x71c3e085a70936 0xa4524862f016e 0x109448b86ed1af6) (w 0x94448489170baa 0xeb41dd83b91612 0x8ce037802b0456 0x8ae11982710455))) (q (q (w 0x1d442281470f35 0x8ce2bd848d092a 0x97465481bd01a9 0x158c506800b1136) (w 0x30cc11985ad0b92 0x3ec15a807684a3 0x2d9c13588630db2 0x1fdc12888dd05d6)) (q (w 0x94619a87fd0cf2 0x2812120c9590481 0x144c5dc80b1056a 0x26a411942639396) (w 0xb9633c87f71866 0x98a18fc5c70971 0x145c32e4263866a 0xcd45578a41196a)))) (q (q (q (w 0x98c46d82eb1b8a 0x1a0403b82011346 0x175417288630d06 0x2a7c0f8426380de) (w 0x2dc27585a685cb 0xece2128a4b08c2 0x8ac037826304a1 0x117c356422b8056)) (q (w 0x5342be425189e2 0x1a5c34a82638016 0x10146198232880b 0x8ae1158704885b) (w 0x13ca22fc5c90015 0x109428989b3016e 0x1a5422f840488c3 0x8aa232c697080b))) (q (q (w 0x3cc46c422b876e 0x1dc2d6875f085a 0x1c1c5c488f50d06 0x144c3fb8bb90e0a) (w 0x23bc47c87f50c8a 0x144c04f40f380de 0x23bc3fa870108ff 0x23d21e2c3c500de)) (q (w 0x1c0c2d6862f085a 0x7fa1e2c0f3078a 0x308c52a8bb902fa 0x1fd438080770a26) (w 0xf0447c806f11de 0x1e1460485a683ff 0x292431784c7016e 0xefc21285131366)))))) (q (q (q (q (q (w 0x3cc1e288d903fe 0x23bc47c85d50dda 0xac11588ed00de 0x158c0a3812481e7) (w 0x30cc21682410b92 0xcd4557412588ca 0x8ae27586ac83ff 0x2d1a120c7f70249)) (q (w 0x80402a89a30cba 0x1814180886314c2 0x26cc379860d0c06 0x1545b343c58432) (w 0x140c30686050c06 0xf1418083bf1366 0x1b2432887530482 0xae079802b00de))) (q (q (w 0x14f2120c327003d 0x265a015c0f30056 0xaa1e2c6d91ca6 0x7c2015c0f30e9a) (w 0x4d420f8613003e 0x1a1c1f582150eea 0xbb417789b50e0a 0x8643758a41063e)) (q (w 0x245c300881105ea 0x32d438c401f80de 0x171c0f5878b0e0a 0x22f4383860f0692) (w 0x245c6bd8601003e 0x7e03788111276 0x155a079c21f13c5 0x35c34d84470856)))) (q (q (q (w 0xc3455c88230502 0x18c41aa8da1009a 0x53c2598db28857 0x7d403a8cd90cda) (w 0x36418980931046 0x24e1e6806f0856 0x7f4215c7b504a1 0xc7c54f8683196e)) (q (w 0x2c5465a88bb149a 0x140c07985130f0e 0x1bc00f80931396 0x7e01584530baa) (w 0x7a049cba50e09 0xeb43e5401f876e 0x2e9447b809301e7 0x1d3418d401f803e))) (q (q (w 0x7e37f801f0d92 0x32fc65b82b70589 0x244c35386a919b6 0x2452049cdbb0baa) (w 0x1e1c162431b931e 0xc6c28986a7085b 0x91c13d80750936 0xeb41dd83b906f6)) (q (w 0x36ec1e685d50126 0x1bc47a8453126a 0x7e37f801f0056 0x11ac06680c50839) (w 0x218c03b820103fa 0x144c341868115a6 0x2f143b78093867e 0x2452123c9cb043e))))) (q (q (q (q (w 0x32dc21640918122 0x1aa43538cdb056e 0x114c12380910a26 0x7bc08f40919102) (w 0x144c5a68a3905ce 0x24447788f7118a 0x3b2432840919102 0x2443b2864303df)) (q (w 0x16f42e9409186da 0xade074845d048f 0x1754037801f0121 0x2b4c08f401f8056) (w 0x107c343856e8123 0xbc4179860d150a 0x1c1c36c85c70b8a 0x35ec47382710c02))) (q (q (w 0x23e4408893b122e 0x127a178c01f00de 0x1ed41b182850f5a 0x1a9c25d84a309e2) (w 0xa1633d8703030e 0x185218dc67b1d05 0x17c2138cb705ca 0x1f343ac8cb5070e)) (q (w 0x5f42e383bf042a 0x370c28987070882 0x203447b891511ca 0x1bc17882f50636) (w 0xaf40f842e5803e 0x239a178c6ad153e 0x24ec6bd88d31552 0xc6c22982848637)))) (q (q (q (w 0x16f41508a84867f 0x370c3b783850e0e 0xcfc48a88d111ca 0xa8414288f68543) (w 0x1bc17284530636 0x7e00f802b0baa 0x399c22a85630015 0x3a0433481470466)) (q (w 0x8ce00f8c870dfe 0x4942de8b8908fd 0x23bc28987f511ea 0x49600f823300de) (w 0x7fa119c74d0fed 0x239c138842f052a 0x1b620ffc8630c8a 0xbac1358087096e))) (q (q (w 0x237419a89cb010f 0x9ae431807700de 0x1854306860505e1 0x1ed41288427196e) (w 0x1754135828d03fa 0x1a0c34089cb08a6 0x7c0ff80770eb2 0x946431806f0056)) (q (w 0x1dbc049808711b9 0x7fc03b825105ea 0x1bc4e58863003e 0x12dc7574087824a) (w 0x7fe3fa82eb16ce 0x2fe41998e7f1d01 0x2e2403b81ff0ede 0x23bc47c88d90a26))))))) (q (q (q (q (q (q (w 0x7c015806f010e 0x21e0928e83024a 0x1b6476f860300a9 0x144c01c830102fa) (w 0x1a0c340806f0ca2 0x39fc19841ff8d92 0x1cf43218e810666 0x7c379802b03fe)) (q (w 0xc045428087024a 0x7e09280870de6 0xae1ef8a5b07b9 0x2312043ccb70545) (w 0x49647788f71dca 0x15f200fcc13003d 0x9462fd81ff8386 0x10ba135c6011229))) (q (q (w 0x109464b4271993a 0x14542c88db0850b 0xba429982fa851b 0x2f1404d87028543) (w 0xa8e048892a8137 0xb96468881b1199 0xbc60c38b3d06c5 0x1b7217dc74d0e09)) (q (w 0xc6e37e86c9146e 0x1fb2164c2c90bc1 0x33d43f643318fa2 0x8e0138023004a) (w 0x1bca012c01f0dc9 0x904307402793ba 0x1e2c07485a712f6 0x20143dd86010db2)))) (q (q (q (w 0x9064fb891111e6 0x1bb412081570e2d 0x3ba19fc01f00de 0x11ac65a80cb05f2) (w 0x1dbc4668a4105ce 0x1c04100876b067e 0x23cc402868707d6 0x1bc4fb86011222)) (q (w 0x3be00f85c70b8a 0x3bc38283ad104d 0x1bb412040ef8c02 0x165c65a801f00de) (w 0x1bc48888f307d6 0x4cc382801f0b8e 0x2902099c01f01de 0x244407781331cba))) (q (q (w 0x24ac00f860100de 0x3be2de85b5003e 0x25bc23f413393ba 0x1bc47787f50483) (w 0x4cc077801f11e6 0x14bc09b8c42803f 0x1ac090806680df 0x1ae28a806e80cf)) (q (w 0x176400f406f8ece 0x2f3c1bb401f804a 0x1614012c5b10a2a 0x3174188806a81df) (w 0x2eac28a852d083e 0x4de2378a388267 0xc1a17cc36b1051 0x1b62188c3f903ca))))) (q (q (q (q (w 0x329400f42a18542 0xdde0c3893a867f 0x33621c2c5bd1c01 0x16b41d6857b1a52) (w 0x27a1c3ca3f162a 0x201a04fc8c90b7a 0x3ec3f043bb81f6 0x8043d4823b0812)) (q (w 0x290468d8ad30c06 0xf764d982e3063e 0x255c5b3842100ed 0x3a2204c81314fa) (w 0x3ad458a441d8836 0xdc44dc4421922a 0x7f410082b50bfa 0x35621b8c6d9042a))) (q (q (w 0x109e48a88c903a2 0x26e418282750751 0x7c1e986ed018a 0x17f4062841a860b) (w 0x3772216c4251772 0xdec1be81d90536 0xeb41de88e71c0e 0xd3c19f892d136e)) (q (w 0xe1c00141d9803e 0x1bfc00980191b76 0x203c0e5808b165e 0x2cd4703868d1046) (w 0x2382001c01f069e 0xffc5b7401997ee 0x644db85b117ea 0x76419f80031c02)))) (q (q (q (w 0x14dc238853a8007 0xc19f85690dfe 0x58600981608007 0x76600f8475042d) (w 0x1034081819b00f1 0xdfc616816f0a1e 0x14ec74080ed17d6 0x30cc37f80310a6e)) (q (w 0x1fdc2c08679075a 0xcfc2b481d90c5e 0x3b630d8dee80f3 0x40e29b81550a75) (w 0x1c0430c8a7d0435 0x1e4081862f0fee 0x18320aac33f0ad2 0x554001416f856a))) (q (q (w 0x1ec24081428007 0x2b5c740837b06fa 0xc3fb83ad0c0e 0x11d442a8e8080f7) (w 0x1ee00f807b02ab 0x18bc3fb83af1779 0x66e19f836d08a6 0x18c203851f0269)) (q (w 0x2af4527870300ee 0x204c07c80650b6a 0xe1c49588a305c6 0x10ec3188d4083b3) (w 0x2af40bf87030406 0x229430d80f900ca 0x66c37f809b03b2 0xcfc00e833100f6)))))) (q (q (q (q (q (w 0x2aac307407b8006 0xe2c70381df0026 0x181a03dc01f00f6 0x27ba04dc01f0026) (w 0x1c1c3188a7d1ad2 0x745218ded0e06 0x10246fc417f8136 0xcc452180ed02fe)) (q (w 0xc19f809b003a 0x279c6fc400380f6 0xcfc03dce010032 0x5560aa801e8137) (w 0x5fe496840911c1 0x35aa0cdca7d1ad5 0x281446d41d99bf2 0x4c00f421b91ba))) (q (q (w 0xb8c64a8a668027 0x7444f88cd12fa 0x1c0c3b380768537 0x16c45e7802500d6) (w 0x9628a829b0b0a 0x552035c40f04c5 0x7c1b681d1004a 0x98e3228003067e)) (q (w 0xa6e48885150535 0x290c0bf85b50335 0xcfc00e833104c6 0x31fc15142638006) (w 0xa8e496892b119a 0x69c13a823d0341 0xb8c3848cc114ce 0x1bb451f88a311a2)))) (q (q (q (w 0xcc400e801f07a6 0x9d434282a88343 0x3d453381a70e06 0xb8c38480cb1982) (w 0x68449d88d3114a 0x24207ac331003a 0x16d407a409198fe 0x7c1b681d10546)) (q (w 0x98c001833f003a 0x69e210891681eb 0xcfc13180f500f5 0xeb43fb815480f7) (w 0x20a418780eb06fa 0x7c03d834f0006 0x3d453e81d881eb 0x74a001c33f0006))) (q (q (w 0x138c5b382eb077a 0xcfc0098d7081eb 0x227a001c00300f6 0x36e455f401394e2) (w 0x1e7c2a981ed172a 0x114c009805d09a6 0xe2c001852500f2 0x24b2009c33f003e)) (q (w 0x55400988a51016 0xad45af4013867e 0x226c31e805d1832 0x9414d88c91166) (w 0x72a03ccb2d0e56 0x7c1be8b0901d6 0x9403c891680f7 0x3b2c38383ad00f6))))) (q (q (q (q (w 0xcfc009864506da 0x552009c1550006 0x2d7a009c0130b7a 0x104445d86e30e16) (w 0x2b6451f805d05c6 0x257a012c5b105ca 0x22ec4688b9517f6 0x1bfc1ff83cd08f2)) (q (w 0x26dc1d68023004a 0x4c596833f1c8a 0xbc45140258006 0x1572017c0911176) (w 0x183c32587a503c6 0x22ac5e38d1b0c92 0xbc5e288d11aa6 0x7c01284270342))) (q (q (w 0x4c722836d165a 0xc6b68003067e 0x289440f40258026 0xd8c0c38cb10b62) (w 0x22dc45d8a3f0cf6 0x1e940f1811e805f 0x4d203cc92b1472 0x151402e807b840a)) (q (w 0x37c455e851d0a3e 0x2cb451f880d1146 0x16c4692857a8123 0xc4c07380910b5a) (w 0x26dc1d6837b01a6 0xdb4292802f00f2 0xc19f80250026 0x2c5433d80f2804b)))) (q (q (q (w 0x14542c2829880f3 0x24ac3f788a28123 0xcfc0128079122a 0x147c27340258026) (w 0x1a14079c5450a3a 0x6b43818abd149e 0x25bc40889b70786 0x229445e833f125a)) (q (w 0x2cb400980251276 0x335447040138006 0x147c03d4025913e 0x2af452785450a3a) (w 0x1fc445688951bf2 0x32c44b783bd042a 0x4c68d8025136e 0xe0018b2d067e))) (q (q (w 0x16144b7806f00b9 0xcfc00180ec804b 0x14541b840038026 0x346c2e0858d051a) (w 0x2d6a009ce9f05c6 0x55440283bb056a 0xb8c74f89b3042a 0x39f419f8d1b119a)) (q (w 0xfec366406f8006 0x25640dd869d0286 0x16c442786ff1d96 0x7c1ad8155136e) (w 0x962d8802480f7 0x1bc012807b03a1 0x5541b68003003e 0x2e5422c802080df)))))))) (q (q (q (q (q (q (q (w 0x9cc02f82290d5a 0x13940b287930752 0x3a7c0f686e303fa 0x7c1e986ed05c6) (w 0x89c00f40219a36 0x6864e286a680f7 0x1ec46689b30041 0x74e1b68109116e)) (q (w 0x9fc1fd89d10d99 0x55c0dd869d0286 0x4241e986ff12b2 0x50e2d88ecb003e) (w 0x50c45980211191 0x347c0128d1b12de 0xad20a1c36d0212 0xbfc6f086d9060a))) (q (q (w 0x7a0abc2e315a6 0x74c0a18e81062e 0x50e19f800300de 0x34c1bd84d70279) (w 0x7c65e8c5912b2 0x1bc001814303a7 0x50c0e9801c8287 0x47a037c00300de)) (q (w 0x31fc4c78a39039a 0x47e4958bbd119a 0x2b644d3884f075d 0xc20a1c11f06b6) (w 0x11e448385591a52 0xffc1d6884f079a 0x7c1ad89b70dfe 0x55c17888d08063)))) (q (q (q (w 0x75410a87930f66 0x32c468d896f03fa 0xc40e881d38046 0xdb408f801f0286) (w 0x1bc001801d067e 0x183c3698bb88063 0x2fc51c8907023f 0x343418781df03a2)) (q (w 0xd6c018802d18b2 0xc60378003003e 0x741728d1f0041 0x234465880208287) (w 0x1494017814307fe 0x74a017c01d06da 0x39140178427004a 0xbe1b6801f003a))) (q (q (w 0x28e4483811f1229 0x343418781df017e 0xbc016835118b2 0x42419f801f0062) (w 0x31a017c06f0006 0x146c55d89b50562 0x55432288d30c5e 0x32244cb4031805e)) (q (w 0xc3c0ef8425017e 0xe2c62c8909122e 0x7c018802d06a2 0x14da018c02f0006) (w 0x24b41c6801f01a2 0xb8c40a893b067e 0x24ec300800311a6 0x245a037c02f0062))))) (q (q (q (q (w 0x343448481df132e 0x1804037802d18b2 0x7c01780311276 0x63c46d402f8006) (w 0xd6c4db884f1d02 0xc64db83bd003e 0x2adc45680211185 0x4240bf8cb10062)) (q (w 0x8c0178a430006 0x3ad2010c01d067e 0x16c44d38a7d004a 0x230c0ab88dc804b) (w 0x1e4c3b389a301ea 0x204c0fe82150402 0x8640118cb11a36 0x8c0bf8021004a))) (q (q (w 0xcfc017801d1486 0x1b642168634804b 0x14a44dc8b431bc2 0x35f445688c309ca) (w 0x1bb40128ab7144e 0x74521802302fe 0xcfc0018109005e 0x86017809b0042)) (q (w 0x82012c161003d 0x26a001c00300f6 0x3b2001c003005e 0xe001802f067e) (w 0x119a010c36f1629 0x28943568acd161a 0x40a017c4ef05c6 0x11f2018c1550ad2)))) (q (q (q (w 0x4f41fa406f8aa2 0x1bf45e1865080f7 0x29ec018409b8006 0x18fc07c809b0dfa) (w 0x64a018c33f0006 0x1944008809b82aa 0xc37e86c90d1e 0x1a0c3c086aa8023)) (q (w 0xc9437f40d18786 0xd6c3fb837302ee 0xb8c06889b3003e 0x13bc00880250c86) (w 0xc36486fd0d1e 0x190c171851b0db2 0x26c0018011004a 0xc40088025003a))) (q (q (w 0x46001833f0dfa 0x1db400884d50db9 0xc02008c003067e 0xc2c28a7d0532) (w 0x1bf432885130136 0x9619f80030eda 0x5540978b670601 0x7c31f80f9100e)) (q (w 0x1744311847a8063 0x63c4ac80751d12 0xd6c02684970ab2 0xcfc00f80250062) (w 0xc6c00886310006 0xc29e8003067e 0x964ff801e8023 0x320c31f40118022)))))) (q (q (q (q (q (w 0x26e34287028063 0x1c6a068c0250005 0x190c00886dd0522 0x15440340ed81a2) (w 0x297430186051366 0x1c8c0aa851b08b6 0x7c0768b0f0d92 0xb8c008871b003a)) (q (w 0x1be202ac0d10c86 0xdf41f387c501b2 0x3164186831301d6 0xfbc00f860f03be) (w 0x1b7402a80250d92 0x1bf2076c0d10eca 0x55406886510122 0x1db4068876901da))) (q (q (w 0x9426a409181a2 0x34436e86fd0b62 0x3b636d830081a3 0x18fc1c380110e36) (w 0x1b2437f86dd1a1a 0x7c06880250006 0x1da2008c0550122 0x444ff80030716)) (q (w 0x1db402a8091003e 0xe00f89ff0006 0x4f400581b907e5 0xe19f80028023) (w 0x2ab417382e90a65 0x11042b0401f8db2 0x2324012cc9110c6 0x1cac46b88c511a2)))) (q (q (q (w 0x193a02ac0030ede 0x115c502826f0012 0x153417582ef05da 0x2ab41e986f11482) (w 0x390c02a80f919a2 0x2f1c46888c91126 0x2600188d70fda 0xc56e8d9b14b9)) (q (w 0x14c42e5801e80ab 0x7e0658cb905b2 0x3a400f8ee51145 0xe7c1d086ef0b42) (w 0x15400e86f10662 0x26640e8812480ab 0x2d7c4598bcd11ba 0x154135889b1236))) (q (q (w 0x1902004c0030012 0x1a2c38f81b702f6 0x333c101879c80ab 0x15419488c51006) (w 0x27c2d68cd51186 0x153418f8a550876 0x23244498e4301f2 0x156004801d0fda)) (q (w 0x2ee446086d11219 0x32c17180030dc6 0x2a52048c0031152 0x366c07c80910dd2) (w 0x117a048c0031152 0x1d40df85f31072 0x2b143888847059e 0x1c7c34586290a12))))) (q (q (q (q (w 0xc7c0f48ec8813f 0x32e6278c5f19a2 0x7404880d18662 0x24602a80090d16) (w 0x1d1c37181bf0a85 0xeb41b488b30ea2 0x259c40381d1036e 0x23bc38f8bcd11ba)) (q (w 0x246c07c899905c6 0x1a2c02a80911136 0x7ba004c0030012 0x1d744d640558eca) (w 0x1a2c59f871b0da2 0x18fc4cc86f300aa 0x7400486430ca2 0x1565e38a048013))) (q (q (w 0x211200fc01f01d1 0x23ba048c57b092a 0x2f341cc88dd03a2 0x9ac5af88b31586) (w 0x158207ac0031236 0x231c01a88c51922 0x1fb422080551712 0x390c00188d711a2)) (q (w 0x2b7476440558012 0x10f2081c00300aa 0x47e3788399006a 0xfc37883990249) (w 0x2408f82130892 0xa9c350898c807f 0x4941ad83b4823f 0xfc08f86f10732)))) (q (q (q (w 0xfe08180550012 0x1c142178a431599 0x173440187510e2a 0x1a8c2af8509013e) (w 0x33a02ac68b0c8a 0x4640f487610a32 0x33c0f58614819f 0x16b402a88c7084a)) (q (w 0x1fb40848cfd08fe 0x235c02b8b891c5a 0x33e455801d0006 0x40e21285df0de1) (w 0x11fc2d68055118e 0x15c0678219003a 0x33f47218e2d1712 0x2400187ed11ae))) (q (q (w 0x81c1684055807e 0xad439f8049044a 0x18ec36c89b90836 0xc17188191182) (w 0x28043388436819f 0x134109847d088e 0x18a42af8509019e 0x1a2c004810908a6)) (q (w 0xfe01f8055003a 0x31402d8b1b07f1 0x1b642988603019a 0x24343f38a4918ba) (w 0x4246cd82e3007e 0xfe00180550012 0x2e2408782b10429 0x16e2898cd10882))))))) (q (q (q (q (q (q (w 0x16a066cb890eb5 0x1541988c4f18be 0x14cc387403f807e 0x313c04b89b901d2) (w 0x1560f68ad318be 0x246c4aa803511dd 0xa43d7405b8006 0x88c00080e908e6)) (q (w 0x22cc31e80971602 0x246c4648c5f0ffa 0x255447740018006 0xc48d81d1019f) (w 0x16c00088fe823f 0x2f3446e811f0212 0xc464891b003a 0x1bca000c03f0012))) (q (q (w 0x1ad401a803f92aa 0x432180090006 0x47e3ae8b9480b7 0x5b4267813d087d) (w 0x18ac32186b505ae 0x47c38d803f0006 0x190c35a800900b6 0x472000c0030002)) (q (w 0x1d4433c87d30366 0x1c7c5d882d70da2 0xfe00088ce8013 0xa8202dc0031271) (w 0x313c3be80e905b2 0x7c450411d98be 0x47436980570dde 0xd1462f8c4f15a6)))) (q (q (q (w 0xfc000805b1012 0xc0008938803f 0x255436888f4823b 0x22e431b804d09b6) (w 0x202402a855f0a12 0x2740cc816c80ab 0x1dbc1a189f50426 0x402a811c813b)) (q (w 0x7e01f801f013a 0x3141e2841b0e75 0x313c5258bb90b42 0x20244828513084a) (w 0x401f801f00b6 0x51c3a88058803f 0x8842148a88807f 0x15603080e90f46))) (q (q (w 0x244a02cc51d0a3e 0xd0a00fc01f0002 0xd6c122409d83a2 0x7c29e40c585ae) (w 0x42c46b40018002 0x235c46683d70006 0x4171801f8006 0x180c02b8310823b)) (q (w 0x24c46b9824080af 0x44cf811f8006 0x1a2c0db4125823a 0x1b4c3028056825f) (w 0x4740928c5f1482 0x47a02bc001003e 0x100402a411d9032 0x12460c841b0c22))))) (q (q (q (q (w 0x744459863d0512 0x3a45e688dd07a6 0x43c3c781190e86 0x2bfc61d87fd18be) (w 0x33c001891b1192 0x244446484530d46 0xc02b891b0002 0xc08e4055803a)) (q (w 0x15e00e8056823b 0x88c022807f050d 0x744459863d0512 0x1e3c5e688dd07a6) (w 0x1ff461d810f0f92 0x246c4648c5f15fe 0x3d432280cf0006 0x244402a88ff0d46))) (q (q (w 0x15c464891b0002 0x2743b740558006 0x246c5e688dd00aa 0x15600180571192) (w 0x15e00182cb0d69 0x320a04ec0c50259 0x402b40c58eda 0x3472000c0550ca2)) (q (w 0x3340fe82730f6a 0x346c378831f0882 0x16842d181e100ab 0x1fb42ea80578dde) (w 0x114c46b800111a6 0xc641ba40cf8006 0x2b41268a550fc2 0xd843a783bf015e)))) (q (q (q (w 0x177c08780e908ae 0x1bc4302860304ea 0x258c502861d174e 0x109437785a10b46) (w 0x1fb446980cf118e 0xc00083d311ae 0x26bc1ee8942815b 0x422980d10006)) (q (w 0x1b642e585fc819f 0xb8c53e813303fa 0x4c68f82b11d3e 0xa342c685151286) (w 0x2b2009c003133a 0x2d8c06640cf819e 0x21e2898441010e 0x10b2067c01d019d))) (q (q (w 0x2dc1e280b500be 0x24343f38d9b0026 0xc000802301a2 0x1f406780ad0baa) (w 0x4e00180cf0002 0x168c6488a6105f9 0x23143f686ef0b42 0x235c00088d30026)) (q (w 0x32dc2fa407d8006 0x218c23086a703aa 0x298440c80930882 0x250c47e85d50006) (w 0xc00080130ede 0x1dbc068409380fa 0x4e009807d0126 0x120c05785c30aed)))))) (q (q (q (q (q (w 0x8543d6807d8dc6 0x1b54301841b1a3e 0xa4c08780e90da6 0x18f404b8b5f0446) (w 0x23741d081d11166 0x2f342908c5f0de2 0x23bc3fe85d50dde 0xc48d88c912aa)) (q (w 0x23240008917065e 0x24e08e80138026 0x24c00980d1003d 0xac4098401f803a) (w 0x167c62f8cb1021e 0x4c48886ef0b3a 0x232400089170ffa 0x6001801f1236))) (q (q (w 0x194432189e10195 0x600180010d6a 0x4e10a80770341 0x7e17188131a36) (w 0x1b1a000c01d0001 0x31a049c5090c52 0x18bc5c48029052e 0x2a014c51b0fee)) (q (w 0x1a4c0c48ac5059e 0x154401a8b17009e 0xa7c22b40ad8c52 0x1fdc31787a50d0a) (w 0x9d414940b58052 0x32e0b4860f1afe 0xa4067c3eb0c5d 0x8a422c887a81a3)))) (q (q (q (w 0x9d415d86150d5a 0x29844ed81fc81eb 0x164c07a845701d2 0x5a468f83e915d2) (w 0x231a08fc6ef0de2 0x164c2ca80ad016a 0xf4c37786f10b6e 0x22ac3f688d70002)) (q (w 0x2d65ef800311a6 0x4961de881304e1 0x214c00581bf1b21 0x230c0db88370ea2) (w 0x1a2c21783ad077a 0x2f1c3008813193a 0x175438f80cb0daa 0x234c3f680010a4a))) (q (q (w 0xc46b86f10dde 0x51c65187aa825b 0x1a2c1d681b70ea2 0x1e9411188d1085e) (w 0x16744b7845704ea 0x4b455b88cd1186 0xf4c37786f102d2 0x234c45587ed11ae)) (q (w 0x1502096c003016a 0x32a098cbc70ea2 0x15f40a381310b6a 0x19e437786f1071e) (w 0x200c4ee87050b5a 0x234c05a812d118a 0x1fb446b80010a4a 0x2cc5b340b58006))))) (q (q (q (q (w 0x17c12683a3077a 0x1d7c3ca87850b4a 0x181440980130ece 0x5a406586d50c02) (w 0x9d461e8abe80bf 0x2adc10084570f42 0x17542ce8cb112de 0x1fb408f8d1b00be)) (q (w 0x1bbc45586f102d2 0x1822059c00311ae 0x324454f89dd0bae 0x47c37881690166) (w 0x149445580b50dde 0xc3f688d70002 0x2d63bd82088167 0xbac1de84e3193a))) (q (q (w 0x4b608784570efe 0x1d428081bf00f5 0x234434584a90d9e 0x9d45f48a391186) (w 0x1c7c378812d04d2 0x1bbc2db85930b2a 0xc1e987ed11ae 0x253c42086d080f7)) (q (w 0x86416b807a8267 0x234c5ef80b30c56 0x1d41d68af480f7 0x1a2c254842f108e) (w 0x2f1c3008813193a 0x175438f80cb0daa 0x234c3f680010a4a 0xc46b86f10dde)))) (q (q (q (w 0x1eac1d68ca28287 0x6dc03a842f028e 0x1b5434584a9193a 0x28e430788c311a2) (w 0x4b4134827517d2 0x50c466859d12de 0x235c37786f102d2 0xc1e988d30fda)) (q (w 0x234c315821905ae 0x35fc237860e8287 0x230c2be81470262 0x19e4377877b1b7a) (w 0x32444ee87050b5a 0x231446988d70152 0x37f403a41318006 0x1340f9847d0862))) (q (q (w 0x5562a885090c56 0x1ec0a188030261 0x2d4203dc0b30432 0x197418e83210e02) (w 0x1ddc15a89a30906 0x180c40980130402 0x183c35486d30daa 0x346c13a82731472)) (q (w 0x4a098c6ef0b26 0x4c4087812d13b6 0x5a468d8d1f0b26 0x2afa098c6ef0de2) (w 0x4b400982750f3e 0x17c432859d12de 0x1bbc37881691a36 0x25c403a40138262))))))))) (q (q (q (q (q (q (q (q (w 0x12540a3814f0a82 0x15ec2be806b091a 0xe3c38285ad0cf2 0xf4c1db89dd0932) (w 0x1a8c37881310026 0x1fb4059821900f6 0xc000852511ae 0x59c0b4830880f7)) (q (w 0x18a4284806e8167 0x2b401488b080df 0x14fc000412d917a 0x1b5420a86e3017e) (w 0x230431d8a910c2a 0x1b20a1c00300f6 0x273c10a80af0b82 0x88c369841b1d3e))) (q (q (w 0x3a408781ed16be 0x1654672859318be 0x4b4457406d8dde 0x2554290806d116e) (w 0x1494377858919ca 0x2be03d80010286 0x146c06884ab0fed 0x55e6228028825b)) (q (w 0xc4a18133121a 0x55c0ae416185c6 0x269c2d8851b182a 0x58449885b114fa) (w 0x1ec15882e30002 0x1fda057c003015e 0x2bc0abc0030dd2 0x2e240c080c6815f)))) (q (q (q (w 0x146c2de862f136a 0x8c574852102bb 0x2bc03d80010a4a 0x5864aa88ec815f) (w 0x23e20b3c52111ed 0xd6c09f416d92aa 0x1754290413f8002 0x13940b289ce82ef)) (q (w 0x2c6c888ea82f7 0x20e42d685c914fa 0xc38f81c116f6 0x108c139811882ff) (w 0x18c5ca8a6b0476 0x22a41ca8b2b1832 0x243420c817b02fe 0x8c05688c10c76))) (q (q (w 0xa4c377417b8006 0x7b40bfc0971602 0x420c7cc5f1162 0x20e406a8d9106d2) (w 0x1a2c2f78075037e 0x108c04b898d115a 0x63c378835d0936 0x2f34011871f0baa)) (q (w 0x2b40bd86ef18be 0x101206ac0010a4a 0x5fa0bdc1b71932 0x204445e81ed18be) (w 0x175403d85251286 0x3540018001015e 0x31a06ac0af00f6 0x1b4c3008b89136a))))) (q (q (q (q (w 0x35cc38181811522 0x522063c00301aa 0x4642da87a1183e 0x5260b484a706ba) (w 0x180c61d8b890a45 0x79c17b88b70da6 0x52430a8b950c1a 0x1bc4377816918be)) (q (w 0x11cc1ed417f8046 0x1cc4183418f83ce 0x308c01b818f0c1e 0xd7407481190b6a) (w 0x1bc4377816918be 0x30ec04b88b6831f 0x5fc011818f0327 0x1ec0008525018e))) (q (q (w 0x2afa011c0d5015e 0x20c418e40c78d32 0x2f6a06ac0030e5a 0xc1c09a80830b8a) (w 0x77c3bf87830832 0x80c03185db0412 0x18ac40c821901aa 0x3a7c001890d05c6)) (q (w 0x44a181330562 0x3b440b740638006 0x33945c489b5042a 0x176c10182b101ab) (w 0x1b4c253861503be 0x317c37880cb06ba 0x175429286ef19ca 0x18c00081330c56)))) (q (q (q (w 0x66624a865e8267 0x11e413d82ab029e 0x3b9c33b883715ae 0x24ec217817b075a) (w 0x1bc41ae849b0a42 0x20445e688e70dde 0x6860018c5f0baa 0x193c34281e70495)) (q (w 0x6ce30089850c26 0xb8c64e8e9f0341 0x4cc03180010a4a 0x1cb45108abc80c7) (w 0x15ba099c0031152 0x1b6440081e70a3e 0x206456e893f0c1e 0xc5c3a841a18006))) (q (q (w 0x243461181a1025e 0x1c0c33c8133013a 0x29f44758abb0562 0xb8c31589311ae6) (w 0x18c4a1800300f6 0xc057802300f6 0xfb43ec80bc8343 0x18940a380dd108a)) (q (w 0x4bc3a88ad70762 0xc8449582030d16 0x25d407c83ad0366 0x18ac000809d113e) (w 0x35204ec2e311c2 0x24ac369843b0e52 0x240c29080cb14ea 0x3a7c25084a7013a)))))) (q (q (q (q (q (w 0x4292835d0562 0x1bc43778c5f0662 0x7f204ec063179a 0x25bc15882870146) (w 0xe8404e8c3b01d2 0xf4c1988c5f0de2 0x153c04c81fc813b 0x1c1c0c080e91576)) (q (w 0x28d454c8c5f1876 0x24b440883d30c36 0x1ec03181a1013a 0x2112011c023015e) (w 0x8d464c80a508be 0x2a52031c68b0472 0x1ba417189dd1b8e 0x5c42f3857c8133))) (q (q (w 0x2fc3a88539028e 0x2b7420a86e300c6 0x16cc54886150daa 0x1ec460863b11fa) (w 0x2bca04ec0030002 0x142404986cb01be 0x28e345865b0c52 0x1bc4457809706b9)) (q (w 0x1bbc672895518be 0x4292809d01ab 0x2bc54585d500f6 0xa1a04ec0030046) (w 0x1f1c20d807f1832 0x7b4148822316be 0xe7c67288af01d2 0x1bc42ce859f0732)))) (q (q (q (w 0x149404e80d50dde 0x8c00080af00f6 0x1fc0b6894280ff 0x1fe001802300f6) (w 0x266001809911f9 0x1ba430082b1085d 0xc47e809910c6 0x2e3a04cc07b0046)) (q (w 0x7fc2fb409d8772 0x142444589a901bf 0x3422097c1550aa2 0x290c4d4857b185a) (w 0x1ec1c7812f1116 0x11a469f412f8002 0x27044fd83670486 0x158c005820f059a))) (q (q (w 0x5542a8850901be 0x441e86930c56 0xcc41cc816682ab 0x175400085250de2) (w 0x2c36083ec82cf 0x1d443d58493143a 0x20f40aa816700c6 0x18e315807b025e)) (q (w 0x1fd447b8149030d 0x317c37786f112aa 0x5264aa88f2825f 0x15f406e811b0179) (w 0x1fcc38a8541014a 0x373a05ec3b10d16 0x2f43a887ab028e 0x114c5e68b1f025e))))) (q (q (q (q (w 0x30ec0c740bd8a4a 0x2f419881610292 0x149404c80630d6e 0x8c057807b0002) (w 0x5b2031c00300fe 0xc4a1807b0046 0x3404371402380c6 0x2a445ca86d5082a)) (q (w 0x2304000855100c7 0xb0203fc00300f6 0x2afc35386ad03da 0x1e443db87a109e2) (w 0x164c090810f0232 0x347c4aa86ef19ca 0x1fc04ccc5f15c6 0x8c03d80010a4a))) (q (q (w 0x22a203fc4530baa 0xc03f813f0a92 0x1494229809902ae 0x1754011807b0002) (w 0x201c2f1807680ff 0x18bc3fb8c5d0956 0x2be2de8c230a36 0x243403d80031032)) (q (w 0x1fe001802300fe 0x1b5420d807d03f9 0x2d7c11184190da6 0x1f63d68ce503da) (w 0x149404c8ce5015d 0x8c03d80010baa 0x1460a407f80fe 0x164d385b10a36)))) (q (q (q (w 0x2f6001893108a6 0x2adc05e80af1219 0x1205ec0031032 0xba002c45313ce) (w 0x29940d1858b0b0e 0x2f410c8005121a 0x2b6468f85b10d06 0x8c03d88191262)) (q (w 0x7a002c00300fe 0x16544028c5f021e 0x143778d050b12 0x16011807b00fe) (w 0xc46080630001 0x108c07a841c803f 0x22a448681650182 0x15542a886e3136a))) (q (q (w 0x29ac00f86d30daa 0x230431d8a91172a 0x8c40c807b0a4a 0x7e00180010baa) (w 0x24fc6aa881f06c5 0x3b9c1a9402f8006 0x37441d6817b1a52 0x42a8813f1b3e)) (q (w 0x2d416140638006 0x218c04187830dd2 0xbc03188fd14c2 0x1ec292890d1366) (w 0x400280230d46 0xbe001801f0432 0x130424f81850d3d 0xd8c51f8b15051e))))))) (q (q (q (q (q (q (w 0x1a8c49f8d5517a6 0x28c409a40638006 0x11c15a860f03ce 0x182c03280f901f6) (w 0x8540fe87830e7e 0xb8c68d88130106 0x26cc00182191032 0x8c03d801f005e)) (q (w 0x3b2c0c68844803f 0x37442ac804d06b6 0x1c0c33c86e90266 0x18c41d88d73136e) (w 0xb1a017c0031262 0xdc35684bf07b2 0x5e404182010f22 0x334c4e881811846))) (q (q (w 0x20642da89b71816 0x24343b980031962 0x24c40a18219005e 0x1ec2928063003e) (w 0x400280230d46 0x129c4c6401f8006 0x1bc43778ce506ba 0xbe62f80010a4a)) (q (w 0x19dc249813d1a51 0x22b433c817b1076 0x126c25280970d4e 0x339406a86f106ba) (w 0x317c35181390dde 0x175401780030baa 0x14011807b0a4a 0x5fa017c01f0002)))) (q (q (q (w 0xde000852508a6 0x4ec03b85bb0b05 0xdc0638865144a 0xe8408c810f0f42) (w 0x64c67286f106ba 0x429289550dde 0x8c00f8c5f000a 0x1e32017c02f00f6)) (q (w 0x1a0c34082c709f2 0x86430486a70d5a 0x17201bcc5f12aa 0x1e4416386ad0bae) (w 0xdc61d8121021e 0x339462f86f10742 0x86429289550dde 0x8c002801f005e))) (q (q (w 0x24e4002c00100f6 0x14467401f8006 0x1fa429088ba8047 0x14940118aab16be) (w 0x7c00285d50002 0x158c6cc800a805f 0x1c7c41e8ce9129e 0xdc0c78904806f)) (q (w 0x22e4471809700da 0xde4048bcd0a4a 0x23d445c833d1411 0xde0028001006e) (w 0x3a468f807d0131 0x7b404b80b30526 0x317c49a88b90dde 0x19140118809006e))))) (q (q (q (q (w 0x142ea801f005e 0x24ca011c0010a4a 0x149440488cf02ee 0xbe00f80050002) (w 0x1a8c00480291209 0x1401780230c8a 0x17b42b18c568013 0x20f401f87d30afa)) (q (w 0x233c5e6800911c6 0xb5c38f801f000a 0x2f5a004c02f0046 0x14713402f8726) (w 0x262004c009003e 0x20242ea8525015e 0x2b5c0554037926a 0x1254249841b027a))) (q (q (w 0x19e4163883b0f1a 0x182424d86a70d5a 0x5a401b82930196 0x255437788f50de2) (w 0x317c10c89351266 0x20242908bcd11c6 0x233c00185250baa 0x4011801f0012)) (q (w 0x2e246ad4009800a 0x1b4c0c78058803f 0x2a6462f8c3b0a36 0x30ec62f8181003e) (w 0x20244948d711532 0x8e3318382803f 0x233a01bc03f06f9 0x42928939003e)))) (q (q (q (w 0x160018009000a 0xfc01b82570019 0x7e00188ea8013 0x19ba01bc0031181) (w 0xc33b40598006 0x1b6001867480cb 0x24c203dc0031219 0xc4a1407d8006)) (q (w 0x20e001891a80ff 0x23f204bc0031151 0xc35a40998006 0x2be00186c48157) (w 0x1c82059c003127d 0xc40c40b58006 0x306001883a817b 0x31ea063c0031085))) (q (q (w 0xc6e840d58006 0x3d60018d5481bb 0x35ca07dc00305bd 0xc74a412f8006) (w 0x4e60018a528267 0x359209dc003181d 0xc779413f8006 0x51e0018ef48287)) (q (w 0x366a0a4c00315b9 0xc3f341558006 0x596001856a82c3 0x1ba20b3c0030505) (w 0xc545416d8006 0x5e600181aa82ef 0x14420bdc00309d1 0xc30b417f8006)))))) (q (q (q (q (q (w 0x6360018bd2830b 0x9620adc00302b5 0xc773418f8006 0xe001840a8327) (w 0x1c0c38285b91065 0x7f2025c96f0096 0x220d0c3eb1a22 0x12c07441a395d2)) (q (w 0x1b7463f89e115fe 0x2ac61d86430346 0x1db437e8a7d0602 0x43c02e404b800a) (w 0x317c4f08c3b15fe 0x1db437e80ab0d92 0x12e00286430096 0x12e02580050e5d))) (q (q (w 0x10fa02ec5210db9 0x1405586430012 0x6ce322815c8357 0x6ae0d581b78d46) (w 0x74e002822d0155 0x214c005813d07d9 0x2aec03b41d5907a 0x164c2ca810f0c5e)) (q (w 0x1b2462f89e10006 0x6ac0e981d50156 0x174002804b0c86 0x2ac4f080010a4a) (w 0x1402585d50c86 0xe2f783568003 0x2ac37989550c85 0x1f92000c001000a)))) (q (q (q (w 0x3414074400581f2 0x176284855a8097 0x6ae38f88391069 0x12a0e9c20f1dc1) (w 0x171c5be41e7825a 0x20f4429800a83db 0x347c682835e83df 0x85461d810e83e7)) (q (w 0x163c48841ff9962 0x332102cae90dde 0x43c03b42079c5a 0x8862a488a48413) (w 0x2111c3c1173d 0x29840664001803a 0x2112cc5b003b 0x7d43de422785ea))) (q (q (w 0x81a114c00103f2 0x572103c91113ee 0x1544145422d8e66 0x2e8c045423b8002) (w 0x12340888c9f0cca 0x8f6000857b092a 0x14fa120c0eb0af9 0x65a121c4b50cfe)) (q (w 0x17ea0cbc001092a 0x396422b42458386 0x294446d424b844e 0x382c000424d91ba) (w 0x966016800084af 0x59a131ccfd122d 0x1512137c58f1c9e 0x2af433c843b14e6))))) (q (q (q (q (w 0x22546fc8703149e 0x9fe4f3889e84e3 0xb4138828399aa 0x9c600086070c52) (w 0xa1e44f8a131135 0x2c7c4cd89d90571 0x2ec2138c2710513 0x2b600080ad011a)) (q (w 0x6fc2c78ec10c81 0x27c04987510dde 0x24e38f80ad0d16 0x436888411c8d) (w 0xa460f58456851b 0x23944568cd10f61 0x190214bc22711ba 0x6e638f81b90b92))) (q (q (w 0x1d400584b31e09 0x2b1406a82cf05aa 0xa6631486930ffe 0x164c48a80cf01d1) (w 0xa640b981b90b1e 0xa3402782970722 0xf4c37786f102d2 0xb405680930e56)) (q (w 0x24e000860704e2 0x9646c802511b9 0x1d6c0c086870491 0xe4447781ed0a26) (w 0x5a44e5802513b2 0x95408840258de2 0x8340fa8c6103ba 0x3c20b9c23b0002)))) (q (q (q (w 0x1a4c0ee82d304f6 0x17241148639041a 0x382c06f80150476 0x428486290aa2) (w 0x1a4c695800a81bf 0x444234803a81e3 0x8341298c610a6e 0x18a42a884390476)) (q (w 0x3a0c33c80010a12 0xee30382710126 0x154400a87510145 0x9f439242298002) (w 0x18e40fb87248493 0x42a880150476 0x154421c811084f7 0x92400085090c52))) (q (q (w 0x187c36542498002 0x1bc2a384310492 0x14243148257009e 0x181c13880930076) (w 0x437380748493 0x9f4140898884fb 0x398c036427d8002 0x13c1b5806f0862)) (q (w 0x8a412480d504fa 0x24c13886070076 0xcb403a403b8002 0x8e432c80f1091a) (w 0x5743ab82d30d16 0x1a8c322899b0b5a 0x9c428486070c52 0x35c094406f8126)))))))) (q (q (q (q (q (w 0x2ae40c4844701e2 0x157c1aa804d0426 0x3c600085090c52 0x9bc049803b0049) (w 0x4a63788ab30dde 0x1be01d809300de 0x221c14a8abb085d 0x19143a88e7f1d06)) (q (w 0x24c44582710d46 0x1b2037c00100de 0x1346b0847d0966 0x4284855f06aa) (w 0x24c03781288427 0x94377406f8076 0x1bba012c6f11566 0x8a6012812984de))) (q (q (w 0x24c03780a30076 0xd02051c60704e2 0x158c2ff86bf055e 0xf2c30385cd0b92) (w 0x43a880e1037a 0x28c2af80250252 0x1424049803b00de 0xec049812904e2)) (q (w 0x16b4120830e804b 0xdac13780a38336 0xec01286ef00de 0x245a012c0010126) (w 0x1cc07e403b87d2 0x293c369824a80df 0x238444a8df91876 0x1bbc37881690506)))) (q (q (q (w 0x188432d40938e56 0x444145825503ee 0xec403780930aa2 0x4303825907a6) (w 0x446141814281fb 0x35e46688e2d00a9 0x9422988e711ba 0x7d40fc80da8253)) (q (w 0x41a7830d032e 0x3354452419780de 0x130c66a889a83f3 0x4a40f681f91366) (w 0xf4c04981f98baa 0x96407e80250e56 0xfa40028b6681fb 0x16012822115ce))) (q (q (w 0x24b207ec0fd04b2 0x90657488e107d2 0x365c0c38cd51145 0x24c2a88537082a) (w 0x3f607e825907a6 0x3ec313802100d1 0x8637786f10286 0x2d340be82f30a65)) (q (w 0x245c6bd893b06ee 0x245404388ba80d3 0x2c541b783f0810f 0x5a4043867b147e) (w 0x7e408840878722 0x96401281118e56 0xec46e40fd81fa 0x17e68d805e8077))))) (q (q (q (q (w 0x138c0bec22711ce 0x80c3788ce50dde 0x9540fb81dd03f3 0x24c2ea823b0c72) (w 0x14940c98059005a 0x407e802507a6 0x94016811081fb 0xb4002800101fa)) (q (w 0x276404940fd8002 0x3f47358173163e 0x44600086070762 0xc3c24686af0171) (w 0x16b42bd857d0e4a 0x444735836b1336 0x430380fd0762 0x44473580048223))) (q (q (w 0x102447c40058002 0x175409482eb13b2 0x9407e89cb02a6 0x369c3ed4005800a) (w 0x2622088c6f11d06 0x4443788ab31d2e 0x401280fd000a 0x1607e80050452)) (q (w 0xc5406b80e10c8d 0x492012c00106a2 0x2341ac40d785d6 0x22a07ec0010d16) (w 0x34c18980e70c8e 0x4037865b046a 0x984152822e8223 0x327c0df883f0036)))) (q (q (w 0x1bdc429853f0e3e 0x1d4433280e7197a 0x1a2c07e81110cc6 0x1a2c1ac41258002) (w 0x5ce74880008253 0x20744c5849501b5 0x5cc0288d491572 0x12a409487510cca)) (w 0x181c1a7862b05ae 0x6dc001000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,72846562344939212091383964),(2,905325788072452152),(4,1085496715766095962),(5,13825851550),(6,13557252186),(7,131404525953194),(8,77379554418017075140690094),(9,309519165075090447548138455044),(10,118761551470749),(11,734173611150237787),(12,1080992568463278176),(14,309519165112065005436115582980),(15,12483264570),(16,8855491120852920385661),(17,1085496716571402330),(18,71031919047745979569963161),(19,12885885022),(20,61579765440585),(21,752701396206816400304110895136),(22,905329640121507961),(23,68725584125981),(24,83570937544789),(25,218257487716356),(26,1085491218744877209),(27,11275305000),(28,12483231795),(29,72543371434103259607498756),(30,905329640121639065),(31,1085496715363180634),(32,954873082366435352),(33,563003285842690072),(35,145138219417609),(36,145140366901257),(37,14315236401182765449220),(39,11275534473),(40,13423018121),(41,13423149193),(42,2535581003922693285516120147853316),(43,4612194977967543746564),(44,16108069098),(45,1884284),(46,72846267147478493516079257),(47,18777292782067938502490302248470872068),(48,1842014031989407748),(49,128651182874714),(50,131957301805228),(51,1382798661438263675405755713130332228048617476),(52,72544183207928944166010908),(53,1058467970773532762),(54,130307833036972),(55,8707921675710692278362),(58,13691617436),(59,215511863255070),(60,12550283371),(61,13422788680),(62,15033401440),(63,16107143280),(64,1237083),(65,14228095060),(66,594282856382804851002612981913),(67,2609475775591555355863852299016356598288703492),(68,30789681332243),(69,959373385405841557),(70,8744797139563191902377),(71,959378883769442473),(72,1058467970773434458),(73,8264979098123842879544),(75,10201563160),(76,12885917760),(77,7181418575),(78,7181180975),(79,72846451641951273736478810),(80,8707921675709886980186),(81,7822257257950758502490),(82,1071986469458370723),(83,6789217021240908742693),(84,562985691710423069),(85,1015928),(86,8892371098751280423105),(87,17248944352),(88,34088618729491),(89,15704490090),(90,17248944320),(91,46734747664413),(92,106663500800149),(93,1269911),(94,1015813),(96,1080994768224878794),(98,123153356070937),(99,8855509141298811019459),(101,29622224774304816020561924),(102,37782068178770153498181636),(103,213862192996382),(104,1751961833805783070),(105,11476992165),(106,15906717853),(107,61579765178424),(108,71637488843259210481467541),(109,4888642604636050447278832404348984),(110,12483264575),(111,596756922703630247739950178394),(113,409874300838060057),(116,1747438439814627332),(117,116558635663509),(118,102262634782745),(119,504461438892073045),(120,72846488535439421155385497),(121,205521623194545496239569616900),(122,15704490052),(123,3136306820637551632425),(125,1080987070099226717),(126,72846451641944676599603369),(127,72846082607973014214877320),(128,7584079951),(129,37782068151763399677902876),(130,10604445847),(131,10940039319),(133,68725986992192),(134,807162598313352098548126261257),(135,1769956437951479812),(136,589330793994208437241174622298),(137,3136198711703888928790),(138,129205569806511),(140,1783467236833591300),(141,123160269275287),(142,15033401429),(143,309519165333434936572619595780),(144,1823999633479925764),(145,33854018603822275392634930),(146,596758131850810790703950938202),(148,72846488553457118132838569),(150,213862528540745),(151,15033401439),(152,37783101236976175974514692),(153,1053965472334954589),(154,1769950939722170372),(155,32341569814001906838945820),(156,1053947878404112458),(157,1080969474960490606),(158,113262651236539),(159,15704490020),(160,87421711769690),(161,123159530913850),(162,873787398689087578),(163,14227832916),(164,15704490083),(165,873787398823305306),(166,102815008776282),(167,873801142919979098),(168,1805985234970443780),(169,1008922877649961085),(170,14228095059),(171,12885917787),(172,163423802475829897463320428548),(173,116556554797076),(174,7517061211),(176,109959484973125),(178,109957270380564),(179,954868680360681536),(182,12885917759),(183,216058598408196),(187,15033958524),(188,1008911879848820769),(189,7379454317792424280084),(190,326701978742344530220682360676171146264580),(191,8855509141298811044037),(192,770095),(194,131949717741675),(195,876612),(196,8892371093803075444872),(198,131957099823146),(199,983100),(200,105565667049642),(201,16108069021),(203,71335294367415394075222106),(204,1071985917018062938),(205,116560716038238),(206,14124710800984834217077121922566864900),(208,213862192889886),(209,8892389095555858407521),(211,1080992567657971796),(212,227806659927640986616747671556),(213,72846082535912120232689754),(214,131948912320607),(215,10625756950164884652056),(216,1297089473536073756),(217,15771500635),(219,16175161435),(220,72846082621483811620454490),(225,105563922063512),(226,1008894837821505688),(227,220457316237342),(228,67706930308417389077921940),(229,869294245428871316),(231,53882176970787),(232,954869236425367636),(233,72846340961464289745772680),(234,1058469620443734106),(235,95668787273893),(236,1008922877247029306),(237,11476992167),(240,8389304403),(242,54431530131476),(243,37783064343497373867278340),(244,29923718192787046327877636),(246,483359),(247,1058469620040974426),(248,10773132750418941878306),(249,309519165333263793188233248772),(252,4868238869048280150533846103228472),(253,123708951257178),(254,213860246470686),(255,309519165554624722072747868164),(256,217708537167902),(258,123159530414171),(259,67707667880909219700244484),(260,34156249923595400655372292),(261,815247751231381667),(265,596758736424486644598147719321),(266,215509513912350),(267,999917878827876442),(269,954873084648374330),(270,7859186774895196709013),(271,1080992567657357396),(272,131951596798043),(273,6107389983),(274,37783101209968872733900804),(275,53),(277,62127574949936),(278,101167217377371),(280,102262635249746),(281,12885885019),(282,1071986469458436186),(283,8670843517437354533023),(284,1062978720179544154),(285,123709353959586),(286,72846562340430115912720474),(288,8855446063960086503428),(289,584372081517362849107011715162),(290,77379554490082915851133080),(291,213862192996417),(293,309514631308118990258562105348),(294,954873084648448058),(296,77379554490082915851108442),(297,8892402627246200004771),(299,15101239449),(300,110513871855737),(301,99740328162840927363678250),(305,1080980467190988891),(309,128657088340052),(315,19948973304261590514810884),(316,1062978717562134698),(317,1013427027637174440),(319,123155503341592),(322,831929559864882464256004792345),(323,1008922874965106712),(324,123158188736637),(326,8892371098750475051177),(328,1541621604640814286540546502787076),(329,237712598388891330329757057028),(332,596757829619409930791941292168),(334,131957099790447),(335,23576857671343687828996100),(339,128656282918948),(341,131407411994782),(343,71032915225967506482290846),(347,2515283739038865311406406502678532),(348,123158187991104),(354,29017208394613598349279262),(356,118780540828337567812550660),(357,123153691902037),(365,508957890351472681),(366,106115422830751),(368,1080978823360118984),(380,70729982731737004510609560),(381,12885885038),(382,3136288791394024390660),(384,12483231802),(385,215509514068031),(399,696351),(405,122059347935322),(409,12886147129),(411,72846562340419668203036763),(416,1067452628764737684),(419,4169292959168036372505),(430,237712598388891330330898038788),(433,7584178250),(434,8707732500335073534116),(437,105565532782744),(450,131957100331099),(459,441388501771419693),(466,633898146676455130863257477283),(467,4612194971918484619268),(469,878304192523108507),(472,8671010163268890681434),(473,7058585585356220666187946060750856),(474,8892344059559383736473),(479,7583785007),(485,12886466746),(488,13893099706),(490,5302198294),(500,563012081935671300),(501,213862461562910),(507,14966849722),(510,6577250371),(513,128657089167480),(516,508939197244391428),(519,129207516127322),(520,1053925883272618008),(523,864783497633407033),(525,213861655527428),(532,11953868503918762827842),(533,64469849945561696875097440625694572548),(535,504461436542894110),(537,112163609419970),(538,8892375605648435757214),(544,696399),(545,15033909368),(546,309514329777694406795977916420),(549,1080947481573720121),(550,113263121064130),(551,1080992566852051016),(552,309510702373046264403469893636),(554,14966808735),(555,188186231035255650212670308356),(558,307038147393944822736010575876),(559,1013432525530710106),(561,1013432526000758983),(563,188186230592479744849797677060),(566,72846082666530256543350977),(567,22971509232241996432949276),(575,51682751004676),(576,1040448625468580035),(578,113813212455002),(579,8892344059558376972345),(580,112713566543962),(582,129206375243866),(583,10201530459),(584,279803465976201081883405434910),(585,129206509461594),(586,129206240960602),(591,1486240109874995269),(609,37783101209966673307877380),(610,50033483948105),(612,77380144848956313791013033),(614,114912388505794),(622,2804202364819757826052),(623,123153356300395),(632,12396644407632502292552),(634,18611139240499724157555140947368673284),(643,596758131850810791253706711209),(645,1008921229322191048),(646,1071986469458518211),(652,6577365011),(676,745497),(686,235231277369251942769885536290),(688,309517351723317569093844058116),(689,123710025097306),(690,123159866671304),(691,119311240331416),(692,123159866572952),(695,23576488659887275137712132),(697,7527127368818041839772),(700,122609170866266),(701,14899822682),(702,14899429466),(703,123158859563103),(710,6107603021),(715,123158187991097),(717,123158188736569),(724,4077244706686494667585091468992662),(740,123710024704090),(743,15034212527),(750,131957033337000),(751,2804211377517107675164),(759,1085498367852109997),(771,230),(772,237712598388891333078536126468),(773,161631296618535),(781,131956428636255),(782,5704851476),(787,8634085149369223168093),(790,1062952328142102692),(796,1013427027637010588),(799,10201530392),(806,1071986469458395323),(808,14228062292),(814,1324112719359836199),(822,131957100380251),(830,35737886408742),(838,106115020169379),(839,13422755912),(841,132507192058014),(857,963150901760694301900329451550),(862,8892398120349648748704),(865,131957100380254),(868,16107110512),(872,8892402623947866644649),(877,3959758873),(878,15704457322),(879,5192893617573557325512256091717806),(885,131954281152569),(889,12885884992),(890,111063157874778),(894,15033368672),(902,29017097570010325697396760),(906,72846562344939210748952666),(909,11275272232),(914,959372285894262948),(919,15033958520),(921,12349513835),(924,10773407481541821866024),(928,8892398102755314958496),(929,3252489),(930,745531),(933,1008923427942727861),(934,12885884991),(935,3186987),(936,132507057873052),(938,2535494342074576246468695285792772),(940,3219749),(942,116561655300165),(946,15704457315),(956,3252517),(957,4161208355),(958,6577365069),(962,3219805),(965,7181344845),(971,1564763),(972,117110136447129),(973,129205166956698),(976,3252549),(978,7181017129),(982,3187019),(988,102265856147513),(991,68725181472797),(993,972894631259185314),(1002,8523323606392395554974),(1003,7527140876318724554900),(1007,837769048171569300),(1009,131406673731742),(1019,745534),(1021,213862192758814),(1024,7181443151),(1031,128655411159199),(1035,4362485785),(1038,102266125508775),(1041,128655411159194),(1042,160532120567848),(1045,7158178962800133701722),(1052,9445818456958437687386),(1054,123707608784986),(1055,1071985917353828522),(1061,8855509141296394911912),(1065,129207717453914),(1069,1080994216724250824),(1071,37783101255006519147585540),(1073,532511),(1074,37783101264007120392880132),(1075,1480774375829637900831770332594180),(1076,8389287981),(1086,1153027620029792431),(1093,12886425663),(1100,8855491107657438675016),(1193,1008922878186094661),(1195,901179),(1198,1351778),(1204,6510043167),(1208,8744815139666842198179),(1209,8781713157804248031390),(1217,1008889885857923154),(1218,7382851658),(1220,117110136406169),(1225,53330676228116),(1229,12886425694),(1233,3252519),(1236,1826878),(1241,925775),(1245,647230),(1246,122608432963758),(1253,1736709),(1258,8892199942721839112352),(1260,8389140539),(1261,6107439135),(1262,770113),(1263,794689),(1265,901185),(1266,4095469952427918483488),(1267,794683),(1273,50583239729188),(1275,123159530176595),(1278,9445746397715736567965),(1285,1153027619291398207),(1286,6308765721),(1288,10994759399378321236002),(1289,8389402709),(1290,7121298993149453263001),(1293,563003284097818649),(1294,13624737991),(1298,62129789739081),(1300,737845815053625575022625390626),(1305,6577299529),(1306,901217),(1308,876580),(1309,6174711828),(1310,131955422748872),(1311,7584178270),(1314,6510092319),(1316,6174711876),(1317,50583239802953),(1318,62129789476905),(1319,6308904985),(1320,7181344841),(1328,7583834159),(1339,1613922),(1342,770107),(1344,7181320227),(1347,1957950),(1359,62127776210985),(1365,15705358435),(1369,8633941019887496151101),(1373,31),(1374,6308806681),(1376,460536666566192133118213062684),(1380,46734143496233),(1384,123156108107928),(1387,129205368479907),(1396,8389402715),(1398,855786745148768419),(1403,9445818464106941358256),(1404,110513401315385),(1405,596759038729724008855957414057),(1418,7584178238),(1428,1008928922883293336),(1430,92369178271801),(1434,106115020202153),(1438,1486237360290619461),(1464,70729539901773598943952916),(1466,309519165517875364508916326404),(1476,671775),(1478,7584178235),(1481,68725584339017),(1491,5704851492),(1495,596756921522908011636685324451),(1504,14647160697073082892357),(1512,1013423178809458849),(1521,68725584175133),(1523,72846562344937564031951017),(1524,8389091373),(1525,130305551278274),(1527,7158151941202839290006),(1532,105564391546937),(1542,1067470223366881461),(1550,62129789313065),(1554,50583642480708),(1558,13624737989),(1560,499930348118155272),(1564,68725986779165),(1565,8389402701),(1566,508960089106128937),(1576,4899495958),(1581,68725181521949),(1584,123709353992393),(1590,123159530963028),(1595,12550619199),(1603,745537),(1606,7584178267),(1607,8892344059559182467225),(1608,8389140525),(1612,1062978720179380399),(1619,71939609532131683140452521),(1621,30788473266196),(1622,508942495779274799),(1624,7584096335),(1625,5704753181),(1626,382841706615603229),(1627,5704917069),(1629,292768064398032925),(1637,8302034751046783852729),(1639,8892389116447317893286),(1640,8389304397),(1647,1067454278904684692),(1649,131954281152575),(1650,5),(1655,954868684320129088),(1659,118761551470745),(1660,14497259618),(1662,8389353557),(1663,1085494517682479270),(1666,8389353549),(1669,4362412067),(1670,117110941851801),(1675,68727060938797),(1677,925743),(1679,7584047183),(1683,101167217746073),(1686,6789217065226944659604),(1710,1053945128685944986),(1712,72846340749793457857699976),(1713,68010268680583499793031353),(1724,116560715472954),(1727,6577430605),(1736,9445818439364909588640),(1744,99517144965268),(1760,8265096218102433816648),(1762,4362559513),(1764,6577152056),(1771,128655746220126),(1775,123158188736622),(1778,101167217877161),(1784,1053925882802716754),(1788,123157785337914),(1792,131957100331102),(1795,106115020169380),(1797,123709353795737),(1806,131953878499438),(1810,1085491219281576092),(1814,8389304349),(1820,8707678451092096893097),(1821,8892389092256921264297),(1827,8892344059559182409888),(1832,8892344059559786487977),(1834,68725181620297),(1836,8389410861),(1837,123158724862024),(1843,12550791322),(1845,117111478722713),(1848,1058448727910678691),(1855,8301940156211544694937),(1857,12886425710),(1864,99517144998041),(1865,6577168429),(1868,1080969476168458352),(1875,123158187999326),(1881,8633760831917707952178),(1883,15436873914),(1886,34088216240153),(1887,68725986992201),(1895,62129789476909),(1915,5841571669986556092340422500909080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473639 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac0cd85ad0af9 0x123406980250626 0x1a2c32c865b046a 0x14303812501b6) (w 0x65408340258002 0x38409387411a5a 0x41e00083510376 0x27f20b9c0d703b1)) (q (w 0x66c2d681730e3e 0x41c00285670d46 0x14c01287510cca 0x14303812501b6) (w 0x83c3ef40258c8a 0x28741298ccf0116 0x1a2c32c865b046a 0x207466740db8002))) (q (q (w 0x14fc5f5883f081a 0x36c3a8866501ce 0x15f206dc0010d16 0x333c107800b0296) (w 0x196411a8a1d04a6 0x1af2083c68b0472 0x15f4748816b0ace 0x266c2d681070ea2)) (q (w 0x181c00280db02a6 0x8f206dc001004a 0x181c345828907ee 0x25cc0a24125804a) (w 0xc4a0a5c2350282 0x52c03a82550172 0x8d432c848d0cb6 0x941fb40b98002)))) (q (q (q (w 0x196c06980b90afa 0x181c06d868b0472 0xabc35d86248173 0x1a2c22681450422) (w 0x5063a881410016 0x5c40a0801b0681 0x1d4442981bd01c2 0xdac051401b8002)) (q (w 0x54c05c83cb0036 0x1406d81250c0e 0x23a00dc001004a 0x4303802580de) (w 0x5a44ab8ac08147 0x1a9c68b86f1094a 0x44433c8e1d0dde 0x181c1e9801b0146))) (q (q (w 0x65c30340a3844e 0x38b456481e88173 0x86c456831f19a2 0x144e588db11ba) (w 0x446175840881b7 0x36e06d812581ae 0x191405189cb0172 0x334421285de8147)) (q (w 0x5a446d88dd0173 0x50611386ef0de2 0x181c10c808d024a 0x140518ce50c8a) (w 0x7e431240a38002 0x1a9c33c80c1143a 0x18242ee864501ae 0xe441ae849b02d2))))) (q (q (q (q (w 0x17542928ce502fa 0x1bc468686070126 0x1437783d30146 0x28c06d80010036) (w 0x10ca049c64519ca 0x377c3a58679018e 0x16b412840a38002 0xb840518e0b1336)) (q (w 0x411c80b500de 0x28e0f080cc80df 0x2fa41df816911de 0x1bbc74c86f113b2) (w 0x324411240c19396 0x236447388dd1af2 0x181c03789cb0182 0x1be00d80050126))) (q (q (w 0x1d2c2aa885b0489 0x5fc10b840f0afa 0x3a0c4cd86790b5a 0x72063c001016a) (w 0x236446e8d791922 0x1bc40b480c70182 0x1bbc0378e9919ca 0x6e002801b0126)) (q (w 0x6a00ec0291205 0x4c2037c6a30366 0x24e3a282270fe2 0x30611387f1023d) (w 0x31e46d8b9311b9 0x242201dc7fd0075 0x86404940298052 0x14322801b0052)))) (q (q (q (w 0x304456409380de 0xa467283e90126 0x6c377858f0c8a 0x92a00dc00500de) (w 0x5a447286011afe 0xa667286ef0de2 0x1be07483eb12ad 0x18040658d7f12d2)) (q (w 0x339406b839102d2 0xa4060c6ef0127 0x6c29283d30de2 0x35a06dc6a3019b) (w 0xe440748223019e 0x164c67280290de2 0x1a8c00d86ef0b2a 0x3892067c0db07a6))) (q (q (w 0x1724093846d01c2 0x20e41f9800b032a 0x323c0e082cf05aa 0x36e000871f06a2) (w 0x7b40608cd100dd 0xe4c67286a301ae 0xf4c01486f10722 0x344074406f8036)) (q (w 0x163c2c9822311fe 0x1bc41c9839100de 0x143778ce50052 0x33c1e986a30036) (w 0x1674343844480df 0x2384741899b1922 0x1a8c04940c191b2 0x32a049c6f10dde)))))) (q (q (q (q (q (w 0x24c06086010baa 0x1bbc67286f11566 0x24e292806f0036 0x32c20a85d50e95) (w 0x42928601030e 0x91c1cd804a8183 0x79c47640cf91b2 0x2acc06789d90722)) (q (w 0x1bbc2ca8ce50de2 0x1bc351801b000a 0x294447740938126 0x2acc126838911da) (w 0x1bc04980cf8de2 0x24aa037c01b000a 0x24e49d890710ca 0x332068c08f0001))) (q (q (w 0xf4c0148ce50222 0x6c1c240cd8036 0x113a066c0cd00de 0x255c113821f0172) (w 0x294409240b98432 0x2e40348087034e 0xe4467286ef02d2 0x175437883d30052)) (q (w 0x6c06680050042 0x163c01d402180de 0x1bc37780cd0042 0x1a9c2b686088043) (w 0x149409c8d17144a 0x3a6444c867b147e 0x33940108ab3019e 0x1bc37886ef02d2)))) (q (q (q (w 0x2012002c01b000a 0x7ca00dc2410086 0xa7c3fd402193b6 0x4bc383403b81d2) (w 0x35c3008dc880d3 0x1be002801f0d46 0x442043c0df04f5 0x1bc03f801f017a)) (q (w 0x2fc0b24005800a 0x34340e08083024e 0xcec450406f8002 0x33619d889e8173) (w 0x225206bc339116d 0xcec44d40e18676 0x3adc24380048223 0xf441568bd0824b))) (q (q (w 0x49e0008e511c8e 0x2e600281250171 0x36a092c56308bd 0x14c06dc0011a1a) (w 0x14596802d0273 0x2e600080b91d6e 0x2e435183270459 0x205cc001000a)) (q (w 0xd2401b41459a1a 0xcd404c414b8132 0x5ae2cd800482a7 0x2e4002833511e9) (w 0xdc1a680968173 0x4b45f4804a82e3 0x272c0178cfd11fe 0x1ba017c6a3018e))))) (q (q (q (q (w 0x8345d7404b8102 0xcec04b406f8002 0x1a4427d86ca8103 0x4b619c8036818f) (w 0x14142188ae90485 0x1bc046808f0002 0x2fbc00041738002 0x65e509811082fb)) (q (w 0x5cc00280cd0102 0xc9c0168081019a 0x66e00080b9000a 0x69e00084af0e95) (w 0x1d42034c0dd00d1 0x4a600081291d22 0x27540dd8e3900e9 0x142c04a83d104ce))) (q (q (w 0x25600082d70d96 0x18ac04a8de500d9 0x14193812900de 0x1b600080b90336) (w 0x13341d5857f0e0d 0x83c6538435075a 0x1bd204ac62b0016 0xcaa0d9c069040a)) (q (w 0x4ac05d811b005e 0x1a404a81b50366 0x4a4039826500e2 0xc9c03781450aca) (w 0x31c0cd8afb000a 0xb5c05c862b0d96 0x3684000407180da 0x51403884ad0366)))) (q (q (q (w 0xeb450a406d80da 0x1b433c86930e0a 0x342036c0b905ae 0x65c038c0010f86) (w 0x1a403680cd0ad2 0x14193806f0336 0x49c367406d8172 0xed4146805101fe)) (q (w 0x18ac16b806d0e3e 0x405c8005064e 0x1ee44f380d680db 0x36a039c06d000a) (w 0x3434029812d005e 0x1b4596802d00e6 0x166c036c001000a 0x1d441094073800a))) (q (q (w 0x43158e7f01e2 0x41c6938750812b 0xbc38385ad019e 0x54c12b8095064e) (w 0x222c0398bf90666 0x4002806d0172 0x16e401d8092805f 0x339461c8be912d2)) (q (w 0xbc61d80291c02 0xee19d80428053 0x10e000808d0049 0x146fc833b04fd) (w 0xf4c01d80431c02 0x3340408eb7005e 0x1b60008005005a 0x334036810b0221))))))) (q (q (q (q (q (q (w 0xf4c002802d0102 0xa400c406d8002 0x217c4884019805e 0x26ec30d8e5b10ca) (w 0x50c4e583bd14fa 0x10a014c02f00d2 0x6475b81090036 0x1b40148069005e)) (q (w 0x9200dc3d30432 0x23400d80cd0076 0x1b403480190052 0x3adc10c83d3000a) (w 0x334408140198002 0x384002401b844e 0xa4c24d808e804b 0xe4c1c88ce507d2))) (q (q (w 0x9422586ef0de2 0x1429282570102 0x400c85d5005e 0x2fa43df84f48053) (w 0x242448b84251caa 0x219c30486ac8077 0x51c47f86f10726 0x89c1f483bf17d2)) (q (w 0x33443df82fc80d3 0xec5f483bf00d2 0xbc0a0803b9396 0x1d0c02383b280d3) (w 0x346c03b82010f0a 0x11042de85c712ae 0x1fc03d81550e0e 0x1a400f80dd0106)))) (q (q (q (w 0xf4c0178109007a 0xa400c85d50432 0xcec020401f8002 0x1bc42d185a10bbe) (w 0x89c08880810dde 0x1edc34084f08083 0x119c08786a90d5a 0x16841c88ce5077e)) (q (w 0x1bbc22986f10b46 0x444012844b0082 0x1754014801f0102 0xbc00282190032) (w 0x6b453e401987a6 0xefc5f481fe803f 0x30e44b4801f19ca 0x6400287b901ae))) (q (q (w 0x64002812d005e 0x140a28b2c803f 0x7b426140258032 0xb419c803a8053) (w 0x1408487b9025a 0xbc00c802507a6 0x7e000801f0baa 0x2cb2012c1250af9)) (q (w 0x6600c8005003e 0x7e2b184850655 0x226a01dc3391165 0x5aa020c8b3069a) (w 0x11e00080191c16 0xcd457c802911dd 0x1bac3838ce50202 0x640a9888b005e))))) (q (q (q (q (w 0xcd4034402f800a 0x1c1c01785970baa 0x54c44581090432 0xccc02380050032) (w 0x22f2017c0050032 0x2fe2023c8f90692 0x160028019005e 0x254c2ef40198012)) (q (w 0x1bbc50985a30b42 0x74410c82270de2 0xed40e8811d000a 0x146868351007a) (w 0x28cc22b402f8002 0x5a431386011cb2 0x1bbc3788ce51b82 0x81400c4069844e))) (q (q (w 0x141b680690033 0x1fdc06d406d87a6 0x70438f83f3075a 0xd4412c805300da) (w 0x1b6000802f1a1a 0x36a039c11d0105 0x96402980730096 0x34341a8802f00da)) (q (w 0x214050402f8002 0x38b400d404b8002 0x74410c804b120a 0xf401780051a1a) (w 0x9d4153401b8002 0x33942d185a108ae 0xdb400d86ef0de2 0x1468681d107a6)))) (q (q (q (w 0x33f40008227007a 0x40028d0d03a2 0x12e025805a8037 0x2e9a029cd1b05f9) (w 0x59405f831503be 0xbc1a880f50096 0xf400d807b02c2 0x40028d0d03a2)) (q (w 0x167c22b86f08037 0x51c48b8c3d1876 0x1ff445988ff1222 0x12e113800506da) (w 0x22da036cdc10ddd 0x2e9c0b4845703d6 0x1bc46728a130dde 0xf4c002836d1caa))) (q (q (w 0xb4025806d044e 0xbc00d8d0d07a6 0x89c02f404b8002 0xec48b86ef0de2) (w 0x15c484405f8ffa 0x177a02bc5d50ff2 0xdb43788ba70522 0x395421283d3000a)) (q (w 0x15c37785a3044e 0xf4c2ea805f19ca 0x6c025802d1a1a 0x47a025c001005e) (w 0x89c3fe88b30076 0x3434025826319fa 0xee000802f0036 0x401d8d0d00e5)))))) (q (q (q (q (q (w 0x13ac07b822a8097 0x11740aa80b680af 0x2b242ea80bd00ae 0x15e03d807f0106) (w 0x58402b80a713e5 0xd44025802d00f6 0x6c01d8083006e 0x12e0008d0d005e)) (q (w 0x131405b8ac900a5 0x1454016807b02c2 0xdc03f80830096 0xbc00d803b017a) (w 0x31b200dc0011a1a 0xb6000801b1cd6 0xcac0ca84950b51 0xdf44de83cf0316))) (q (q (w 0xfc00d83551cce 0xfc3cd8001000a 0x1dec09b402f800a 0x23cc6488335076e) (w 0x284c2d185a10266 0x864016802f0dde 0x4113801b1cd6 0x19540be8714805f)) (q (w 0xcac0ca8657092a 0x399c1be89bd079e 0x1e6c002803f0702 0x12e002803b807e) (w 0x11ba029c7990001 0x1dec3008a391afe 0xe6c0998335076e 0x1bc403486ef073a)))) (q (q (q (w 0x12c113800506da 0x86400d802f00a6 0xfc00f805c805f 0x358473f8075012a) (w 0x431b8355009a 0x142453b847c803f 0x2aac31b804d0abe 0x14017801f012a)) (q (w 0xfc73381ee803f 0x339413580ca809b 0x9d426e86d880af 0xa9c20f852b03ca) (w 0x1bc40b485df03c2 0x15c02ec2270b42 0x8643788ce50dde 0x140268e0b0baa))) (q (q (w 0x7e017801f0002 0x16a017c01b02ed 0x584306405f812a 0x134041814900be) (w 0x1400f802f1c16 0x33f4016401f8002 0x16242de8ea6805b 0x7c029820480bf)) (q (w 0x6c64388ee80d3 0x1a467e80011c16 0x6c00f8157003e 0x1a67358000803f) (w 0x278c24f877b1451 0x1ecc3c483b713ba 0x3964030812108ae 0xdb467281871afe))))) (q (q (q (q (w 0x18043778169000a 0x216313806d844e 0x2fe4378804b0dde 0x6c00f80690097) (w 0x3046eb402d805a 0x16b401f808f99ca 0x15ec00686f10dde 0xb400d874b185a)) (q (w 0x1bc2016c001000a 0x12a042c6ef010a 0xb600f801b005a 0x12e377801b00bd) (w 0x1b447b402d805a 0x22ec618868880bf 0xedc03687051376 0x1843a187cf0092))) (q (q (w 0x42402f8c910232 0x15c2d0801b17f2 0x1402686f102d2 0x1264e585d50d46) (w 0x7c03484530dde 0x157c67b4061805a 0x59a049c001005a 0x24c00d86ef190e)) (q (w 0x382c016406180c2 0xedc05840938002 0x78c0ce80490c3a 0x78402e82a71922) (w 0x5a4672810900be 0x175437880570b42 0x6c5fc8005009a 0x1aca024c6ef044e)))) (q (q (q (w 0x27743b88705035e 0x276c0a880e9076e 0x59c2c987fd1922 0x6c084858f0b2a) (w 0xb42ea80490dde 0x6c00f806117f2 0xbe017802d8126 0x1e9415b404984ae)) (q (w 0x1402680b30f16 0x56202ec5d5017a 0x56c52480b1083e 0x2f40848cb500ba) (w 0xdc04c8d0b0106 0x55c113801b0296 0x6c00f802f02da 0x23ba00fc02d0092))) (q (q (w 0xd44000402d876e 0x1261a78000805f 0x202ec1f50001 0xc2c000406183ee) (w 0x25618780008127 0x7c2053c3130001 0xc3400040b1844e 0x2e60728000816f)) (q (w 0x205dc0e70001 0x337c00040cb93aa 0x33e3928000819b 0x206bc74b0001) (w 0x1ccc00040db9c76 0x386113845681bb 0x2072c22708dd 0x1f5c00040e7981a)))))))) (q (q (q (q (q (q (q (w 0xf601e800081e3 0x207bcb350001 0x54000408d811a 0x22e0458000802b) (w 0x2080ce070001 0x132400041038d1a 0x42e0e58000820f 0x2088c5070001)) (q (w 0x1f0c00040ff81fe 0x4764c480008237 0x2090c20b0001 0x89c2ef4129843a) (w 0x617c80008257 0x19a009c2270025 0x89c0984067844e 0x47e113811e825b))) (q (q (w 0x30b40c885cf0af5 0x2e408e853f01a6 0x6c029800500d2 0x11fc016404b8096) (w 0x6c55d89cb0e0e 0x16d41cd820680a7 0x272c68d80530572 0x6c02580fb0de2)) (q (w 0x3bda025c6ef003e 0x7c13140538ee2 0x3ee53087548173 0x1c14091841f0065) (w 0xe6c08c812b0ac2 0x2a466886f10b8a 0x338c375831f0e0e 0x7c47c89171022)))) (q (q (q (w 0x86402582570036 0x1d6405886148067 0x218c1ae8077094e 0x1dec3788c910e0a) (w 0x1ff401683350dde 0x95c2ea801b11de 0xb601982190096 0x346c13984250921)) (q (w 0x141b680e10256 0x32cc220804b0baa 0x144c5c48cd10de2 0x32cc6688b8901f6) (w 0x272c28986f10882 0x12c12b8033005a 0xacc029402d8432 0x28c0a8845110c6))) (q (q (w 0x1bc42d1839b0882 0x11c40886ef19a2 0x42447c8917117a 0x95c2ea801b003e) (w 0xd72019c02d0096 0x1bbc3788c9105b6 0x6c47787fd1166 0xb402582570baa)) (q (w 0x1a0c16240478066 0x2b2415d8c1d0d5a 0x141b688af01c2 0x32cc220804b0baa) (w 0x144c5c48cd10de2 0x33445c480fb0036 0x144c37884411966 0xb402582571396))))) (q (q (q (q (w 0x12a016c0470066 0x47c459403384ae 0x106c32e8088808f 0xcd441286d9195a) (w 0x152a029c6f10736 0xf7c0d781750b7e 0xafc54f84bd0606 0x17540848053149a)) (q (w 0x43c074851b0096 0x1dc408c89a30ef2 0x3414378839b02a2 0x1bbc2ca89cb0172) (w 0xcc67e88ef066a 0xf7a016c02d0036 0x182c0d7867d0e72 0x1de44d18771196a))) (q (q (w 0x95c10081c70106 0x26ec097886313be 0x4240b68a6113ba 0xb40a9807f0132) (w 0xce10c801b003e 0x277c65d870d07bd 0x2640b68a6110c6 0xafc09d8a9f097a)) (q (w 0x2640848033006e 0x6c0a9801f00fe 0x2ec0e4401b805a 0xfc068807506fa) (w 0x6c02680db0046 0x2b44065401f800a 0xb607b810a8047 0x1e8400384530851)))) (q (q (q (w 0x33e408c80e50ad2 0x6c72c812b0c1e 0x1bbc37881690a4a 0x39640e780e48067) (w 0x1bbc2ca85930c1e 0x14e57488b68097 0x22616e83c9046d 0xfc1c080d3019d)) (q (w 0x2c608880fc8153 0x4f408580bb0005 0xe2f7864d014a 0x33fc1f383a50039) (w 0x75c56b833715d2 0x2ec053810b0012 0xc331875101ce 0x1a2c08a85ef0162))) (q (q (w 0x1435186070c8a 0x1c7c011837c8007 0x2340638107027a 0x6c31580d105ae) (w 0x1e94070401d800a 0x164c029892b0047 0x111c0a7405395d2 0x18a467f84350faa)) (q (w 0x6c5b840a5829a 0x29405cc0c10163 0x34c0ed80a7017e 0x3394378837d06f6) (w 0x14303801d0dde 0x11dc29a80a6814b 0x62427f844903ae 0x85a063c62919fe)))))) (q (q (q (q (q (w 0xf1c06385691352 0x1405283ad027a 0x181c00e801b009e 0x1bbc0b480530006) (w 0x141b686f119ca 0x181c001801d07a6 0x29667280b880a7 0xdec2bd83c70249)) (q (w 0x29c29f80d3185a 0x2e600280a5017e 0x38413a8a390161 0x339437781690b26) (w 0x2c6378800506da 0xf1c1f180d50dbd 0x203c1bd8693002e 0x42c069871f1046))) (q (q (w 0x2c405f80a7012a 0x2e42c980e104d2 0x1bc467286ef02d2 0xc00e8053015a) (w 0x141e9860706da 0x13200bc0190007 0x14322801702ba 0x3ac04a40178d46)) (q (w 0x3841348d5d0033 0x1240e8806f0b42 0x339400283d306da 0x181c37886ef02d2) (w 0x2cb403640538036 0x6c37886ef0266 0x2c6001801700a6 0x38413a8299054d)))) (q (q (q (w 0x175441e80570b42 0xf4c002836d0162 0x1bc4377816919ca 0x5c029804f0c0e) (w 0x22ca058c01b0006 0x33f42c989150046 0x33940b480530162 0xc00b86ef0de2)) (q (w 0xe002836d07a6 0x5e002801f0151 0x57400280030075 0x17c00fc6a30c8a) (w 0xee001801b0666 0xca029c9df1255 0x1bbc0c38601094e 0xec054cce500a6))) (q (q (w 0x2c610c801f0de2 0x53c10781fb0015 0x15f450e82530c4a 0x1bbc04785ad0af6) (w 0x37c41e86f10d26 0x7c00180050162 0x225a047c6070c56 0x572058c01b0a92)) (q (w 0x31e1cd80e9048e 0x1bbc2ca85930162 0x1a8c04786f119ca 0x374029408f8006) (w 0x23c378836b0076 0x9ec00f80030036 0xdac04a80bf014a 0x6c04786f10dde))))) (q (q (q (q (w 0x23da029c01f0006 0x31c011c8af0046 0x1bc40b480530b26 0xdb404786ef19ca) (w 0x7c00186a3000a 0x1c0e6825a80a7 0x35fc07480e50f5a 0x4cc51c860104ea)) (q (w 0x3aca003c16919ca 0xedc00d806d104a 0x16841cd81190ef2 0x1bc4377816919ca) (w 0xc199803b011f 0x86400385d500ae 0x6c02986ef0de2 0x14c042403b803e))) (q (q (w 0x6c01d8417003e 0xa1448340858006 0x2842052c8a31176 0x18043278985039a) (w 0x141b682a7014a 0x43461840c78036 0xee4159870507be 0x228c45d80a30882)) (q (w 0x1e9c0f0806d0036 0x114c378839b021e 0x1bbc2d0816919ca 0xec01184170de2) (w 0x5a4002836d0006 0x2142ea80570b42 0x14c67286ef0de2 0x26a051c01f0036)))) (q (q (q (w 0x31c0c38b3d093e 0x1eb4051801b014a 0x43c07487b70e9e 0x15c2d080230736) (w 0xdb401d80850baa 0x339400186a3000a 0x14c37886ef02d2 0x91c0744023803e)) (q (w 0x59c2c7839b122a 0x1bbc0b480230b26 0x7c02986f119ca 0x23405040038006) (w 0xccc00988f8803f 0x2f0401940138036 0x8e29281190256 0x35fc44f86d5102d))) (q (q (w 0x5a400d80231876 0x8e378839b0dde 0x5fc10b84550555 0x8c22980d70ad2) (w 0xc2928ce50026 0x6c002801f0432 0x22c41540138c0e 0x41412e81210332)) (q (w 0x4c41e81ef0556 0x4e30380050036 0x2ca4383884b1415 0x64c2d684550fc6) (w 0x6c08a80a100d6 0x12340734023800a 0x34c00782790cbe 0x1400d836b019e))))))) (q (q (q (q (q (q (w 0x75405780228067 0xc00980330077 0x104a009c0050c0e 0x14d4245850d0c3e) (w 0x234016811b0252 0xce024810301a2 0x861cd8a610041 0x339437882210162)) (q (w 0x6c01986ef0b2a 0x14e00986070006 0x6c596811f0259 0xc00d8ce50442) (w 0x14940098053010b 0x15ec23181a68027 0x122425a84130902 0xb408d81290a6a))) (q (q (w 0xb6024810301a2 0x17ec2fc85511479 0x2a42bd857d0386 0x1bc4361805f0b5a) (w 0xb405a801b0666 0x4c00180590432 0x21a46f840538c0e 0x24ac2ce85b501c2)) (q (w 0x5a400d800506da 0x1bc41e986ef00da 0x494665406d99ca 0x1841b28aed016e) (w 0x154411d80150c72 0x16403680050172 0x14c59686f10dde 0x5600980030036)))) (q (q (q (w 0xd1c4c989b316e9 0x24ec45188f71176 0x25406e81df017e 0x339400a836b019e) (w 0x4c001801b00a6 0x345c2a48410802b 0x1bbc110859501c2 0x34424d86f119ca)) (q (w 0x6c002836d07a6 0x19b400980150006 0x21400a80130006 0x260a009c525002a) (w 0x1ac0f789f70b5a 0x6c08a86ef0b32 0x15449d4015800a 0x9d40f08ba71472))) (q (q (w 0x14e2cc85a101c2 0x5437886ef02d2 0xdb41e981d119fa 0xc0098ce5000a) (w 0x1741068e70802b 0x186506828680ab 0x97473385790cbd 0x33bc155806103de)) (q (w 0x244030c5ad08aa 0x154009801b002a 0x82036c0050c0e 0x88405886f117c6) (w 0x6c0018ce500da 0x23c02f4021802a 0x15c378801b0666 0x5410c80070baa))))) (q (q (q (q (w 0x4c01086f10dde 0x12c2c7826a800f 0x86401086ef000e 0xc01d40078026) (w 0x5600280070c0e 0x326424680cd00c9 0x15f4035857b01d6 0x6c03080050036)) (q (w 0xc00a836b000a 0x1c00d86070026 0x1040238916802b 0x4c672801519fa) (w 0x5600380030036 0x14a010ce670049 0x5a4672800506da 0xc00a86ef0de2))) (q (q (w 0x245403c8916804b 0x4c00183d3004a 0x140008005002a 0x6c0098015000e) (w 0x3c43488af68003 0x35406c887d0022 0x18ac083804905ae 0x5a001c0050036)) (q (w 0x25a003c0050012 0x402d40098a92 0x25c2a480068023 0x2af2003c01b0002) (w 0x2004527818101e6 0x2aec05e807d025e 0x4e000801b012e 0x6840af876b0361)))) (q (q (q (w 0x5ec02283d5022e 0x4c2ea80ad00f6 0x3e41e980b31576 0x1c00e8171006e) (w 0x400d80970022 0x1ec62882768027 0x37c34382ed05de 0x278c07c88170646)) (q (w 0x2f410c816d02ee 0x4c04c834b0166 0x404b8011000e 0x31442b740158036) (w 0x26ec03d868705de 0x278c07c8d0b102e 0xdc0bb816d04f6 0x4c04c8863002a))) (q (q (w 0x2cc00d8097017a 0x22003c001000e 0x4e00080098036 0x7c0114007800e) (w 0x1403f80af00c6 0x56000800700b6 0x1400a81d500c5 0x56000800700fe)) (q (w 0x5200bcad70475 0x4d2004c0010012 0x1b5c2a6807707fa 0xbbc3828abb0daa) (w 0x5b440b80f905da 0x25c0048099017a 0x4003807f0036 0x260008073000f)))))) (q (q (q (q (q (w 0x5840b280c302dd 0x20c00d8097017a 0x75200ac001000e 0x6c04b80090a92) (w 0x32aa00ec0050002 0x6a422e81630192 0x20c05e81551502 0x1e2c3d2801b012e)) (q (w 0xc04080370a32 0x2cc00d80070106 0x1c7c2ea80010292 0x7400880090026) (w 0x260e6855c8007 0x28fc58a828f04da 0x4fc07a818d06c6 0x74059800300fe))) (q (q (w 0xe000800506da 0x31dc38289e5085d 0x5e40778a45007e 0xc04c834b00fa) (w 0x1c041801b012e 0x1a8c00286450002 0x140db804c8023 0x1a9416440118022)) (q (w 0x85438283df057a 0x5b45308cb1148a 0xd2c05e807d02f2 0xc04c801100fe) (w 0x1c041801b012e 0x16b404840138002 0x140b680550e0e 0x69465983e0803b)))) (q (q (q (w 0x169c525842a8047 0x1eec0118a9f196e 0x554220886303fa 0x2f400e8037057e) (w 0x4c2ea807f14c2 0x2641a5801100b6 0x25c00380830006 0x10aa00ec0010036)) (q (w 0x85400a845301c6 0x145468f858d03fa 0x4c2ea801d13b6 0x2f4008807f14c2) (w 0x6c04b80030132 0x4600080070106 0x67c0c1811300cd 0x6940154013817a))) (q (q (w 0x4c0fe878d01d2 0x5b44dd8707072e 0x2f4002836d0432 0x2743c581490696) (w 0x6c04b80110166 0xc04c80070106 0x218c04c40138002 0x32d200ac0010006)) (q (w 0xc04c834b02da 0x40038083012e 0x1714381401b8036 0x2cc04e83eb03fa) (w 0x400180990022 0x6c0744015802a 0x4c01b87a5002a 0x2cc3c580bd0d46))))) (q (q (q (q (w 0x400380830022 0x28fc7678008800f 0x61407a818d06c6 0x274003807f027e) (w 0xc04c80110166 0x6000800506da 0x6aa001c4890af5 0x26f42be4005837e)) (q (w 0xfaa003ce6706fa 0x4055400990c6 0x1942009c6ef0023 0x514397401599fa) (w 0x1c200dc2570002 0x12403781730ad2 0x400886070dfa 0x7450d86f2803b))) (q (q (w 0x1bf4180801b0c7e 0x18fa00ec0110002 0x1c6c180801b0db6 0x76000801d0047) (w 0x18ac046812717cd 0x371437940258c0e 0xc0400d863f004a 0x40118001003a)) (q (w 0x8e046802c803b 0x63c2cf8e9301c1 0x40088ce50dde 0xdb40d187651876) (w 0x441e986fd003a 0x277c37940258002 0x9600086fd004a 0x1b7437780c1031d)))) (q (q (q (w 0xae008800119ca 0x1d400185e70235 0x2c1bd8d91049e 0x1c7c0a781fb027a) (w 0xe41e80050042 0x15ec1f284850ae5 0x2dc3ea85631072 0x20f4002871f0c0e)) (q (w 0x7543b2800312ba 0x15240008025003a 0xe000801b0c7e 0x10d4049840d0a7d) (w 0xb3410781d3047e 0x181c31581fb0016 0x1e0a78006800b 0x1f5450e84d90af5))) (q (q (w 0x14003805d04a6 0x181c043883d0d26 0x141b580dc800b 0x13436e808700a2) (w 0x9400e801b0c0e 0x1d343fb80010006 0x252001c0010006 0x16640178a3b017e)) (q (w 0x4400186510dfa 0x31431f40058002 0x40018651000a 0xed401a8138800b) (w 0x1a4a00dc005005e 0xc368801d8372 0x8600286070036 0x13c14c883d0461))))))))) (q (q (q (q (q (w 0x181c04f87650042 0xc3288513000a 0x1b3a010c0010036 0x18ac16b80ff003a) (w 0x7638f80030c0e 0x100a012c00101d9 0x7438d8025009a 0x6c31f802100a2)) (q (w 0x160008003000a 0xc00dca130ca1 0x7600880010dfa 0x4379800905f5) (w 0x168c6488ce501d2 0x1bcc36e80130b42 0x2600080110ca2 0x134009c9d90601))) (q (q (w 0x1437980030012 0x160008011003a 0x194401880350039 0x400285bd0006) (w 0x243ae8c248013 0xc32880050b1e 0x12001c0110002 0x400186f3190e)) (q (w 0xc00086c88007 0x265748010800b 0xa2009c0130de5 0x1a04002801119ca) (w 0x255c00280010ca2 0x430383010086 0x6e00d86fc803b 0x4400e81d50046)))) (q (q (q (w 0x4c00ec6070002 0x1a009c0110002 0x822010c6070762 0x316c6488cd11576) (w 0x1bcc0088ce5000a 0x15401086510047 0x181c000801d0026 0x400e874d0e0a)) (q (w 0x7bc12e8198803b 0x1544ef86fd000e 0x4009801f0de6 0x7c3a68a870c0e) (w 0x1e00086070026 0x3afc37e81d50045 0x1d3438280010022 0x194475f86fd03aa))) (q (q (w 0x743478013000e 0x8ca003c0010022 0x181c00080070066 0x40088007002a) (w 0x4e0008442800f 0x1c6c12b8ebd0c7d 0x4c0008007077a 0x4e00083010072)) (q (w 0x33940028abb074d 0x4c32883010022 0xde400640138002 0x212c24983f50cbe) (w 0x64c155800b038a 0x4540508089015e 0xc009800703aa 0x3184073400b8c0e))))) (q (q (q (q (w 0x97c37e800f0cb6 0x1bcc010836b13be 0x1c1d880690016 0x1e30380010026) (w 0x194400981d50595 0x6a005c0010022 0x360088001000e 0x53c246897100c9)) (q (w 0x97473381990cbe 0x1a5c30380031932 0x97c048400f8c0e 0x3e00781250322) (w 0x4c003800b001a 0x1bf43cb8016800f 0x400380130012 0x194467e80068013))) (q (q (w 0x1e00880010012 0x28d433c817f01ad 0x1a3c37e8ebf0ca2 0x40018011000e) (w 0x240ea800e8013 0x2e4c32840098026 0x240a2848e8017 0x242de80270002)) (q (w 0x1a3c004800b0002 0x1e0008011000e 0x2600380010db9 0x22005c005171a) (w 0x36000800509be 0x2bb409284fd1ac5 0x18e411d862d0faa 0x29c05d80b70aa2)))) (q (q (q (w 0x340158607107a 0x1d9402c860f03be 0x4003800b0602 0x64411400d8006) (w 0x1c024803d0202 0x3c528868e801f 0x2c180800d0ca2 0x382007c0010012)) (q (w 0x339437786f10b46 0x1df430781eb0022 0x34328800f0e36 0x4005876507a6) (w 0xc14e82fb000e 0x246468001000e 0xa 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473639 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3921,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z897 u114 114),(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 Z296 7),Z4005,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R Z1874 u5 5),(R u63 Z2814 63)⟩,⟨⟨(R Z521 u91 91),Z4104,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1286,Z2045,(R u63 Z3231 63)⟩,⟨(R u7 Z703 7),(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3942,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z963,Z1704,(R u123 Z2638 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4026 u51 51),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R u6 Z1914 6),(R Z2858 u127 127)⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u57 Z2081 57),(R Z3311 u127 127)⟩,⟨Z746,Z1500,Z2346,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,(R u43 Z1757 43),(R Z2697 u114 114)⟩,⟨⟨Z424,Z4046,Z424,Z424⟩,Z1184,(R u7 Z1973 7),Z2902⟩,⟨⟨Z610,Z4162,Z610,Z610⟩,Z1389,(R (R Z2169 u110 110) u122 122),Z3352⟩,⟨Z784,(R u63 Z1550 63),(R u63 Z2396 63),Z3746⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3983,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2781⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1215,Z2011,(R u123 Z3083 123)⟩,⟨(R u6 Z647 6),Z1421,Z2268,Z3415⟩,⟨Z847,(R (R Z1613 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3927 u51 51),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z921 u51 51),(R u1 Z1656 1),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z303 71),Z4009,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1116 7),Z1883,(R Z2829 u51 51)⟩,⟨⟨Z527,Z4109,Z527,Z527⟩,(R (R Z1295 u58 58) u154 154),Z2054,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z714 71),Z1485,Z2332,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3946,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z977 u52 52) u148 148),Z1715,Z2679⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4030,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1935 70),(R (R (R (R Z2881 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z575,(R Z4141 u51 51),Z575,Z575⟩,(R u27 Z1376 27),Z2126,Z3317⟩,⟨Z755,Z1505,Z2354,Z3645⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z1019,Z1778,(R (R (R Z2721 u54 54) u61 61) u181 181)⟩,⟨⟨Z434,Z4052,Z434,Z434⟩,Z1191,(R u7 Z1978 7),Z2907⟩,⟨Z618,Z1393,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3375⟩,⟨Z790,Z1563,Z2410,Z3820⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3989,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1829,Z2788⟩,⟨⟨Z468,Z4087,Z468,Z468⟩,(R u57 Z1226 57),Z2022,(R u123 Z3087 123)⟩,⟨(R u6 Z653 6),(R Z1425 u91 91),(R Z2274 u107 107),Z3446⟩,⟨Z856,Z1621,Z2469,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u65 Z1679 65),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),Z1890,Z2838⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z4115,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),Z2063,Z3303⟩,⟨(R u71 Z726 71),Z1490,Z2336,Z3550⟩⟩,⟨⟨⟨Z88,Z3953,Z88,Z88⟩,Z990,Z1730,Z2683⟩,⟨⟨(R u1 Z376 1),Z4036,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u70 Z1947 70),Z2887⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u27 Z1380 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨Z763,(R u63 Z1538 63),(R u63 Z2385 63),Z3668⟩⟩,⟨⟨⟨Z189,Z3973,Z189,Z189⟩,Z1034,(R Z1798 u107 107),Z2729⟩,⟨⟨Z443,Z4058,Z443,Z443⟩,Z1200,(R u71 Z1994 71),Z2911⟩,⟨(R Z627 u69 69),Z1413,Z2260,Z3382⟩,⟨(R u1 Z802 1),(R (R Z1586 u91 91) u127 127),(R (R Z2433 u107 107) u127 127),Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3993,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1842,(R Z2801 u114 114)⟩,⟨⟨(R u27 Z477 27),Z4093,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1234 57),Z2033,(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z682 u94 94) u110 110),(R (R Z1450 u61 61) u157 157),(R (R Z2299 u61 61) u173 173),Z3472⟩,⟨Z866,(R Z1635 u94 94),Z2480,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,(R u50 Z1696 50),(R u123 Z2628 123)⟩,⟨⟨Z315,Z4020,Z315,Z315⟩,(R Z1132 u151 151),(R Z1901 u69 69),(R Z2853 u127 127)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4120,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u27 Z1334 27),(R u57 Z2074 57),Z3307⟩,⟨(R u71 Z732 71),Z1494,Z2341,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3957,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z996,(R Z1745 u114 114),Z2693⟩,⟨⟨(R u65 Z399 65),(R Z4042 u51 51),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R u7 Z1965 7),Z2896⟩,⟨⟨(R Z602 u5 5),(R Z4156 u51 51),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1384 27),(R (R Z2165 u105 105) u110 110),Z3326⟩,⟨Z775,(R u63 Z1543 63),(R u63 Z2390 63),Z3696⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3979,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,Z1812,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z451,Z4077,Z451,Z451⟩,Z1210,(R u71 Z2002 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z638 6),Z1417,Z2264,Z3388⟩,⟨(R u65 Z824 65),Z1595,Z2450,Z3896⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3999,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z1849,Z2806⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4098,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1275,Z2039,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z695 7),Z1468,Z2317,Z3491⟩,⟨Z882,(R Z1639 u94 94),(R Z2484 u110 110),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,Z898,(R u1 Z1650 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4006,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1105 u94 94),(R Z1875 u5 5),(R u63 Z2815 63)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4105,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R (R Z1291 u58 58) u154 154),Z2048,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z704 7),(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3943,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z973 u52 52) u148 148),(R u50 Z1705 50),(R u123 Z2640 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4027,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2859⟩,⟨⟨Z569,Z4136,Z569,Z569⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u57 Z2083 57),(R Z3312 u127 127)⟩,⟨Z749,Z1502,Z2348,Z3641⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z1002,(R Z1769 u51 51),(R Z2699 u114 114)⟩,⟨⟨Z425,Z4049,Z425,Z425⟩,Z1186,(R u7 Z1974 7),Z2903⟩,⟨⟨Z612,Z4163,Z612,Z612⟩,Z1390,(R u43 Z2183 43),Z3353⟩,⟨Z786,(R u63 (R u27 Z1552 27) 63),(R u63 Z2398 63),Z3749⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3984,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1826,Z2782⟩,⟨⟨Z460,(R Z4084 u51 51),Z460,Z460⟩,(R u57 (R u27 Z1220 27) 57),Z2016,(R u123 Z3084 123)⟩,⟨(R u6 Z648 6),(R Z1422 u91 91),Z2269,Z3417⟩,⟨(R u50 Z849 50),Z1618,Z2466,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3928 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R u1 Z1659 1),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z308 71),Z4010,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1118 7),Z1884,Z2833⟩,⟨⟨Z528,Z4110,Z528,Z528⟩,Z1309,Z2059,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨(R u71 Z720 71),Z1486,Z2333,Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3947,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z979,Z1720,Z2680⟩,⟨⟨Z368,Z4032,Z368,Z368⟩,(R u71 Z1155 71),(R u70 Z1938 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R u27 Z1377 27),Z2135,Z3318⟩,⟨Z758,Z1506,Z2355,Z3651⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,(R Z1025 u5 5),Z1784,(R (R (R Z2722 u54 54) u61 61) u181 181)⟩,⟨⟨Z437,Z4054,Z437,Z437⟩,Z1194,(R u71 Z1988 71),Z2908⟩,⟨Z619,Z1394,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3376⟩,⟨(R u1 Z795 1),(R (R Z1582 u91 91) u127 127),Z2412,Z3823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3990,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),Z1837,Z2793⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u57 (R u27 Z1229 27) 57),Z2023,(R Z3104 u122 122)⟩,⟨(R u70 Z661 70),(R Z1426 u91 91),Z2276,Z3469⟩,⟨(R u50 Z858 50),Z1622,Z2470,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z945 u91 91),(R (R Z1687 u105 105) u113 113),(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z312 71),Z4016,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),Z1892,Z2839⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4117 u51 51),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u57 (R u43 Z2067 43) 57),Z3304⟩,⟨(R u71 Z727 71),Z1491,Z2337,Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,(R Z1742 u114 114),Z2690⟩,⟨⟨(R u1 Z379 1),Z4037,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1168,(R u70 Z1950 70),Z2888⟩,⟨⟨Z580,(R Z4153 u51 51),Z580,Z580⟩,(R u27 Z1381 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z768,(R u27 Z1539 27),(R u43 Z2387 43),Z3670⟩⟩,⟨⟨⟨Z190,Z3974,Z190,Z190⟩,Z1035,Z1799,Z2730⟩,⟨⟨Z446,Z4059,Z446,Z446⟩,Z1202,(R u71 Z1997 71),(R u57 Z2926 57)⟩,⟨(R Z628 u69 69),Z1414,Z2261,Z3384⟩,⟨(R u1 Z804 1),Z1587,(R (R Z2434 u107 107) u127 127),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3994,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1846,(R Z2802 u114 114)⟩,⟨⟨(R u43 Z478 43),Z4094,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1235 57),Z2034,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z686,(R (R Z1451 u61 61) u157 157),(R (R Z2300 u61 61) u173 173),Z3473⟩,⟨Z872,(R Z1636 u94 94),Z2481,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3936,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z1698,(R u123 Z2629 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4021,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),Z1905,(R Z2854 u127 127)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,(R u27 Z1339 27),(R u57 (R u43 Z2076 43) 57),Z3308⟩,⟨Z735,Z1496,Z2342,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,Z1746,(R Z2694 u114 114)⟩,⟨⟨(R u65 Z405 65),Z4043,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u7 Z1967 7),Z2898⟩,⟨⟨(R Z604 u5 5),Z4158,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1385 27),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3327⟩,⟨Z777,(R u63 Z1544 63),(R u63 Z2392 63),Z3742⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3980,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1043,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z453,Z4078,Z453,Z453⟩,Z1212,(R u71 Z2003 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u6 Z641 6),Z1418,Z2265,Z3390⟩,⟨(R u65 Z830 65),(R (R Z1609 u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3897⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4000,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),Z1850,(R u63 Z2808 63)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4099,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1277,Z2040,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨(R u7 Z697 7),(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3495⟩,⟨(R Z894 u114 114),Z1640,(R Z2485 u110 110),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z900 27),(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z301 71),Z4007,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,Z1880,(R u63 Z2820 63)⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4107 u51 51),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R Z1292 u58 58) u154 154),Z2049,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z706 7),Z1482,Z2330,Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3944,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z975 u52 52) u148 148),(R u50 Z1707 50),(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4028,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2869⟩,⟨⟨Z570,Z4137,Z570,Z570⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2117,(R Z3313 u127 127)⟩,⟨Z751,Z1503,Z2351,Z3642⟩⟩,⟨⟨⟨Z161,(R Z3967 u51 51),Z161,Z161⟩,Z1003,Z1773,Z2700⟩,⟨⟨Z431,Z4050,Z431,Z431⟩,Z1187,(R u7 Z1976 7),Z2905⟩,⟨⟨Z613,Z4165,Z613,Z613⟩,Z1391,(R u43 Z2185 43),Z3372⟩,⟨Z787,(R u63 (R u27 Z1553 27) 63),(R u63 (R u43 Z2399 43) 63),Z3756⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3987,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1055 u69 69),Z1827,Z2783⟩,⟨⟨Z463,Z4085,Z463,Z463⟩,(R u57 Z1223 57),Z2017,(R u123 Z3085 123)⟩,⟨(R u6 Z650 6),(R Z1423 u91 91),(R Z2270 u107 107),Z3441⟩,⟨Z850,Z1619,Z2467,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,(R u65 Z1670 65),(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z309 71),Z4011,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1120 7),Z1886,Z2835⟩,⟨⟨Z532,Z4111,Z532,Z532⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),Z2060,Z3301⟩,⟨(R u71 Z721 71),Z1487,Z2334,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3948,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z983,Z1721,Z2681⟩,⟨⟨(R u1 Z370 1),Z4034,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u70 Z1941 70),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z577,Z4143,Z577,Z577⟩,(R u27 Z1378 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319⟩,⟨Z760,Z1534,Z2382,Z3661⟩⟩,⟨⟨⟨Z187,Z3971,Z187,Z187⟩,(R Z1027 u5 5),(R Z1794 u107 107),(R (R (R Z2724 u54 54) u61 61) u181 181)⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,Z1196,(R u71 Z1991 71),Z2909⟩,⟨Z622,Z1395,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3378⟩,⟨(R u1 Z798 1),(R (R Z1583 u91 91) u127 127),(R (R Z2429 u107 107) u127 127),Z3824⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3991,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),Z1839,Z2794⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R u57 (R u27 Z1231 27) 57),Z2025,Z3158⟩,⟨(R u70 Z664 70),Z1428,Z2278,Z3470⟩,⟨(R u50 Z860 50),Z1633,Z2471,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z949 u91 91),Z1693,(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),Z1895,Z2844⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4118,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1321 u94 94) u122 122),(R u57 Z2070 57),Z3305⟩,⟨(R u71 Z729 71),Z1492,Z2339,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z994,(R Z1743 u114 114),Z2691⟩,⟨⟨(R Z391 u137 137),Z4039,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1170,(R Z1952 u110 110),Z2891⟩,⟨⟨Z581,(R Z4154 u51 51),Z581,Z581⟩,(R u27 Z1382 27),Z2158,Z3323⟩,⟨Z771,(R u27 Z1540 27),(R u63 (R u43 Z2388 43) 63),Z3689⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3975,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,Z1800,Z2736⟩,⟨⟨Z448,Z4060,Z448,Z448⟩,Z1204,(R u71 Z1999 71),(R u57 Z2927 57)⟩,⟨(R Z632 u69 69),Z1415,Z2262,Z3385⟩,⟨(R u1 Z808 1),Z1589,Z2435,Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3997,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z1847,(R Z2804 u114 114)⟩,⟨⟨(R u27 Z480 27),(R Z4096 u51 51),(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,Z2035,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z691 7),(R (R Z1452 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3488⟩,⟨Z873,(R Z1637 u94 94),(R Z2482 u110 110),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u50 Z1699 50),Z2630⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4023,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R u6 Z1909 6),(R Z2856 u127 127)⟩,⟨⟨Z563,Z4132,Z563,Z563⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u57 (R u43 Z2078 43) 57),Z3309⟩,⟨Z739,Z1497,Z2343,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,(R u43 Z1748 43),(R Z2695 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4044,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1178,(R u7 Z1968 7),Z2899⟩,⟨⟨Z607,Z4159,Z607,Z607⟩,Z1386,(R (R Z2167 u105 105) u122 122),Z3328⟩,⟨Z778,(R u63 (R u27 Z1547 27) 63),(R u63 (R u43 Z2394 43) 63),Z3743⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3981,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z454,Z4079,Z454,Z454⟩,Z1213,(R u71 Z2004 71),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨(R u6 Z642 6),Z1419,Z2266,Z3412⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1610 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4003 u51 51),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1095 70),Z1851,Z2809⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4100,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1280,Z2042,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R u7 Z700 7),(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3498⟩,⟨(R Z895 u114 114),(R u1 Z1644 1),Z2486,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3924,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z903 27),(R u1 Z1655 1),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z302 71),Z4008,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1113 7),Z1881,(R u63 Z2821 63)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4108,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R Z1293 u58 58) u154 154),Z2051,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z709 u143 143),Z1483,Z2331,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3945,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z976 u52 52) u148 148),(R u50 Z1710 50),Z2678⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4029,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R (R (R (R Z2880 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,Z1375,Z2122,(R Z3315 u127 127)⟩,⟨Z752,Z1504,Z2353,Z3644⟩⟩,⟨⟨⟨Z162,(R Z3968 u51 51),Z162,Z162⟩,Z1004,Z1775,Z2713⟩,⟨⟨Z433,Z4051,Z433,Z433⟩,Z1189,(R u7 Z1977 7),Z2906⟩,⟨Z616,Z1392,(R u43 Z2188 43),Z3373⟩,⟨Z789,Z1562,(R u63 (R u43 Z2401 43) 63),Z3818⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3988,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1056 u69 69),Z1828,Z2787⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,(R u57 Z1225 57),Z2019,(R u123 Z3086 123)⟩,⟨(R u6 Z651 6),(R Z1424 u91 91),(R Z2273 u107 107),Z3443⟩,⟨(R u50 Z854 50),Z1620,Z2468,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z931,(R u65 Z1673 65),(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z310 71),Z4012,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),Z1889,Z2836⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2061,Z3302⟩,⟨(R u71 Z723 71),Z1488,Z2335,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3952,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z984,Z1724,Z2682⟩,⟨⟨(R u1 Z373 1),Z4035,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u70 Z1944 70),Z2886⟩,⟨⟨Z578,Z4144,Z578,Z578⟩,(R u27 Z1379 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3320⟩,⟨Z761,(R u27 Z1535 27),(R u43 Z2383 43),Z3663⟩⟩,⟨⟨⟨Z188,Z3972,Z188,Z188⟩,Z1032,(R Z1796 u107 107),(R (R (R Z2725 u54 54) u61 61) u181 181)⟩,⟨⟨Z442,(R Z4057 u51 51),Z442,Z442⟩,Z1198,(R u71 Z1993 71),Z2910⟩,⟨Z625,Z1412,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3380⟩,⟨(R u1 Z800 1),(R (R Z1585 u91 91) u127 127),(R (R Z2431 u107 107) u127 127),Z3825⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3992,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),Z1841,(R Z2800 u114 114)⟩,⟨⟨Z474,Z4091,Z474,Z474⟩,(R u57 (R u27 Z1232 27) 57),Z2028,(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z670 70),Z1430,(R (R Z2297 u61 61) u173 173),Z3471⟩,⟨(R u50 Z863 50),(R Z1634 u94 94),Z2479,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z950 u91 91),Z1695,(R u123 Z2625 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4019,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R Z1900 u69 69),Z2845⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4119,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u27 Z1328 27),(R u57 Z2072 57),Z3306⟩,⟨(R u71 Z730 71),Z1493,Z2340,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3956,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z995,(R Z1744 u114 114),Z2692⟩,⟨⟨(R u65 Z396 65),Z4040,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1172,Z1958,Z2895⟩,⟨⟨(R Z601 u5 5),(R Z4155 u51 51),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1383 27),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3325⟩,⟨Z772,(R u63 (R u27 Z1541 27) 63),(R u43 Z2389 43),Z3690⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3976,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,Z1803,Z2742⟩,⟨⟨Z450,Z4061,Z450,Z450⟩,Z1207,(R u71 Z2000 71),(R u57 Z2928 57)⟩,⟨Z633,Z1416,Z2263,Z3386⟩,⟨(R u65 Z821 65),Z1590,Z2437,Z3895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3998,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),Z1848,(R Z2805 u114 114)⟩,⟨⟨(R u43 Z481 43),Z4097,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1274,Z2038,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z694 7),(R (R Z1454 u61 61) u157 157),(R (R Z2302 u61 61) u173 173),Z3489⟩,⟨Z876,Z1638,(R Z2483 u110 110),Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z957,(R u50 Z1701 50),(R u123 Z2637 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4024,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R Z2857 u127 127)⟩,⟨⟨Z565,(R Z4134 u51 51),Z565,Z565⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u57 (R u43 Z2080 43) 57),Z3310⟩,⟨Z745,Z1499,Z2345,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u43 Z1751 43),(R Z2696 u114 114)⟩,⟨⟨Z421,Z4045,Z421,Z421⟩,Z1181,(R u7 Z1971 7),Z2900⟩,⟨⟨Z609,Z4160,Z609,Z609⟩,Z1388,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3351⟩,⟨Z781,(R u63 Z1549 63),(R u43 Z2395 43),Z3745⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3982,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1048,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z457,Z4081,Z457,Z457⟩,Z1214,Z2005,Z3052⟩,⟨(R u6 Z644 6),Z1420,Z2267,Z3413⟩,⟨Z845,(R (R Z1612 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4004 u51 51),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),Z1852,Z2810⟩,⟨⟨Z501,Z4102,Z501,Z501⟩,Z1281,Z2043,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨(R u7 Z701 7),(R (R Z1478 u94 94) u125 125),(R (R Z2326 u110 110) u125 125),Z3500⟩,⟨(R Z896 u114 114),(R u1 Z1647 1),(R Z2487 u110 110),Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
