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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (lf 3288703013) (lf 1044949476249747592) (lf 139104396091597)) (node (node (lf 270353) (lf 14362001415) (lf 270353) (lf 270353)) (lf 3959857203) (lf 62127843434573) (lf 1085498367650955440)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 120960977551514) (lf 3211529)) (node (lf 92370051022980) (lf 869299194305118384) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 120410416439491) (lf 69826438324327)) (node (node (lf 1220629) (lf 11275477032) (lf 1220629) (lf 1220629)) (lf 31339638464533) (lf 679955) (lf 25233924152)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 16980353229) (lf 3277079)) (node (lf 8486285992611741450374) (lf 14161633475) (lf 132506789159081) (lf 3244369))) (node (node (node (lf 1122313) (lf 12482723845) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 7315628109) (lf 140203773485287)) (node (node (lf 12416458903) (lf 17046683665) (lf 12416458903) (lf 12416458903)) (lf 66524279119913) (lf 761877) (lf 139104664395965)) (node (node (lf 1297054836638056464) (lf 128658296356966) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 69823216705567) (lf 14765654176) (lf 3375401)) (node (lf 101716168319113) (lf 56630151028807) (lf 13355938164705535279146) (lf 3342687))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494649641645491191824) (lf 6376005711) (lf 1657386792662171696)) (node (node (lf 102815008792731) (lf 14362001460) (lf 102815008792731) (lf 102815008792731)) (lf 34638576115755) (lf 991305) (lf 17114710206)) (node (lf 11476967587) (lf 17114325167) (lf 7315677221) (lf 3391797)) (node (lf 102816082665643) (lf 7896134315035445444742) (lf 8389501035) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 58829979639883) (lf 1080994218401956012)) (node (node (lf 1319057) (lf 15436144742) (lf 1319057) (lf 1319057)) (lf 3959840787) (lf 14027448521) (lf 679987)) (node (node (lf 6241624093) (lf 119859653066816) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 6241869901) (lf 3195149)) (node (lf 56627600613411) (lf 869298094524989600) (lf 1071984270166999206) (lf 3211591))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 981897982156300482) (lf 69826438291535)) (node (node (lf 10537312403) (lf 12885426193) (lf 10537312403) (lf 10537312403)) (lf 11363464594523139899412) (lf 6107586579) (lf 16712106168)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 69825364451407) (lf 3408159)) (node (lf 10920724719606218145828) (lf 5167947843) (lf 1080992019110232232) (lf 3473749))) (node (node (node (lf 237585) (lf 13422362629) (lf 237585) (lf 237585)) (lf 16040452263) (lf 14832738507) (lf 140203773485231)) (node (node (lf 101165808402580) (lf 109962437656616) (lf 101165808402580) (lf 101165808402580)) (lf 1581241) (lf 1761367) (lf 139104060407996)) (node (node (lf 12953329823) (lf 139653412798566) (lf 12953329823) (lf 12953329823)) (lf 106115691405471) (lf 811075) (lf 3522857)) (node (lf 6789194545579406164104) (lf 98530627489893313900199942) (lf 130307900137643) (lf 3424613))) (node (node (node (lf 253959) (lf 17046741118) (lf 253959) (lf 253959)) (lf 106114751783081) (lf 7449731147) (lf 1657386792527724592)) (node (node (lf 120409073885339) (lf 16107044916) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 52233044189211) (lf 3219847)) (node (lf 8338730055520019054755) (lf 11806208975238779568176) (lf 195720318304292) (lf 3277113)) (node (lf 129205167038635) (lf 1646665) (lf 7584194637) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 12175328519692063703115) (lf 62129856929895)) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (lf 1466515) (lf 132505178579145) (lf 2007219)) (node (node (lf 14832345243) (lf 136352327729216) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 68725718605853) (lf 3326221)) (node (lf 11342766243) (lf 5033746499) (lf 136905372803303) (lf 3162443))) (node (node (node (lf 73735) (lf 1105925) (lf 73735) (lf 73735)) (lf 7449468971) (lf 5167996997) (lf 140203907735787)) (node (node (lf 10671546515) (lf 15435874321) (lf 10671546515) (lf 10671546515)) (lf 104465954128038) (lf 14698569923) (lf 68726792364093)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 1135011022429847708) (lf 12913148743045081579550) (lf 3178789)) (node (lf 10920724719606218129416) (lf 630853) (lf 61030211084363) (lf 3178841))) (node (node (node (lf 368669) (lf 14630469637) (lf 368669) (lf 368669)) (lf 35737416622121) (lf 15906513101) (lf 9372026984762366017710)) (node (node (lf 1269787) (lf 128654135607336) (lf 1269787) (lf 1269787)) (lf 2039993) (lf 14430126278) (lf 210015244632158)) (node (node (lf 1335331) (lf 139653681234026) (lf 1335331) (lf 1335331)) (lf 17114341567) (lf 6913024035) (lf 3260715)) (node (lf 8560118009301034123400) (lf 118210990497987) (lf 1071986469458690218) (lf 3359079))) (node (node (node (lf 1302663) (lf 11275395112) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 14027448523) (lf 132507192074417)) (node (node (lf 120409073868947) (lf 105565599039546) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 12765570287955624935450) (lf 3350935)) (node (lf 3557072931) (lf 11806208974138999439392) (lf 1892455) (lf 3506491)) (node (lf 129205167022243) (lf 12101424440460528091144) (lf 8389501005) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (lf 31339638579237) (lf 1728595) (lf 134155586912434)) (node (node (lf 12684861589) (lf 119860189937736) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 16980353243) (lf 3260687)) (node (lf 11745419427) (lf 13356277955) (lf 136904835915945) (lf 3342667))) (node (node (node (lf 1122439) (lf 11274616837) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 6241787981) (lf 132507192058063)) (node (node (lf 14429708439) (lf 16643981329) (lf 14429708439) (lf 14429708439)) (lf 104465551376534) (lf 6241804357) (lf 1711436585126035516)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 69823350956091) (lf 14765654176) (lf 3162407)) (node (lf 128104984289447) (lf 112163408068740) (lf 61030076801099) (lf 3490139))) (node (node (node (lf 1417349) (lf 15704563818) (lf 1417349) (lf 1417349)) (lf 62126769446957) (lf 8707854109071898132676) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 16711622825) (lf 118211594469526) (lf 1720444884026638398)) (node (node (lf 3422871587) (lf 138555109113976) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 15504007363) (lf 3244337)) (node (lf 58827831894059) (lf 127008023060679) (lf 1941613) (lf 3506535))) (node (node (node (lf 1695903) (lf 12885426183) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 16040714443) (lf 1085498367919587536)) (node (node (lf 2214830107) (lf 126456320278586) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 121510733373595) (lf 3514795)) (node (lf 3557138469) (lf 106115557171377) (lf 1612349146650951718) (lf 3375425)) (node (lf 3288703019) (lf 128107132035269) (lf 132507057873101) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (lf 4094042157) (lf 1044949476249731208) (lf 139104396091565)) (node (node (lf 401425) (lf 14362402902) (lf 401425) (lf 401425)) (lf 3557187619) (lf 62127843418185) (lf 1085497268139327664)) (node (node (lf 6241394717) (lf 139650460008506) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 990912328639266970) (lf 3227913)) (node (lf 94569074278532) (lf 869299194305118368) (lf 131407143526599) (lf 3547567))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (lf 1433647) (lf 129206509461699) (lf 61030076833839)) (node (node (lf 3556941843) (lf 426001) (lf 3556941843) (lf 3556941843)) (lf 11363464596172608782372) (lf 6107619411) (lf 136905641238713)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 106115557187741) (lf 16980353181) (lf 3195163)) (node (lf 1384489) (lf 15235375299) (lf 136904835670185) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 12483338298) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226795) (lf 100344827939109294114947140) (lf 131407411994831)) (node (node (lf 12416376969) (lf 11274715176) (lf 12416376969) (lf 12416376969)) (lf 66524816023593) (lf 565269) (lf 139104597410012)) (node (node (lf 10625612834976808796176) (lf 131956831289446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 11732417495893935505438) (lf 1859683) (lf 3408169)) (node (lf 128105521160357) (lf 56630687899719) (lf 13355929156955920744490) (lf 3514795))) (node (node (node (lf 253969) (lf 16912449541) (lf 253969) (lf 253969)) (lf 97318524526761) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 120407194837147) (lf 14630469684) (lf 120407194837147) (lf 120407194837147)) (lf 34638576115739) (lf 189124053745736) (lf 3162371)) (node (lf 12013838499) (lf 17114325151) (lf 6644342821) (lf 3424565)) (node (lf 129204361732267) (lf 8486430125394151096454) (lf 7315742797) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 1450129) (lf 15704342535) (lf 1450129) (lf 1450129)) (lf 11289668610479358230546) (lf 132505178595529) (lf 203416228479026)) (node (node (lf 10805813403) (lf 126456722931776) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 8389369947) (lf 3244301)) (node (lf 56628003282983) (lf 1597507) (lf 1044962122311188646) (lf 3227975))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1053955576194228418) (lf 69826438291503)) (node (node (lf 85771907383428) (lf 13422362641) (lf 85771907383428) (lf 85771907383428)) (lf 11363464596172608667668) (lf 14698602707) (lf 136905574121656)) (node (node (lf 4228112411) (lf 128657222615126) (lf 4228112411) (lf 4228112411)) (lf 139101174472877) (lf 69825364451359) (lf 3178785)) (node (lf 10920688686960707141640) (lf 565315) (lf 1117020816129196200) (lf 3490133))) (node (node (node (lf 368657) (lf 13422862408) (lf 368657) (lf 368657)) (lf 16040583343) (lf 15906480331) (lf 140203773452495)) (node (node (lf 101165137297544) (lf 117659019165736) (lf 101165137297544) (lf 101165137297544)) (lf 16711688377) (lf 6376054855) (lf 1139544861982818492)) (node (node (lf 1319069) (lf 131957099724906) (lf 1319069) (lf 1319069)) (lf 140200686117051) (lf 811043) (lf 3162411)) (node (lf 8560118009301034123428) (lf 98531217785703672605851654) (lf 131407411962059) (lf 3457381))) (node (node (node (lf 385055) (lf 139271) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 6375989319) (lf 132507192107241)) (node (node (lf 102815008776339) (lf 16643981364) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 51133398278171) (lf 3227907)) (node (lf 1351717) (lf 11806208975238779568160) (lf 195719646969892) (lf 3359035)) (node (lf 102816082649251) (lf 44535120453701) (lf 7584194605) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 12175328519692063694914) (lf 69826572574827)) (node (node (lf 5570256915) (lf 16643981319) (lf 5570256915) (lf 5570256915)) (lf 12550824099) (lf 16174948557) (lf 1859795)) (node (node (lf 10805813397) (lf 138551351017536) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 8389369933) (lf 3162383)) (node (lf 127004935774371) (lf 5570617411) (lf 132506789404873) (lf 3195211))) (node (node (node (lf 188423) (lf 1089543) (lf 188423) (lf 188423)) (lf 4228243495) (lf 6241755211) (lf 132507192090831)) (node (node (lf 1237139) (lf 15704342545) (lf 1237139) (lf 1237139)) (lf 104465954128022) (lf 14698569875) (lf 208915598770268)) (node (node (lf 86441664369572614550798358) (lf 139652339056726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135012671898615964) (lf 12913288357382309134366) (lf 3227941)) (node (lf 128104447402149) (lf 112713432342723) (lf 61030211084331) (lf 3359067))) (node (node (node (lf 630813) (lf 15435874309) (lf 630813) (lf 630813)) (lf 62125695688745) (lf 14832738501) (lf 8855513644349823500462)) (node (node (lf 32437673631771) (lf 131952670539816) (lf 32437673631771) (lf 32437673631771)) (lf 12953526441) (lf 14430126230) (lf 210015244632126)) (node (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 7181459523) (lf 3309867)) (node (lf 8560118009301034107016) (lf 127007083520195) (lf 1071986469458493610) (lf 3408231))) (node (node (node (lf 1433735) (lf 425991) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 14027448519) (lf 132507057856721)) (node (node (lf 837756402579759250) (lf 109963645616186) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 12765561280206010400794) (lf 3416479)) (node (lf 29140078370853) (lf 106115691421873) (lf 1612349146651181126) (lf 3522875)) (node (lf 837765199746654370) (lf 128106595147973) (lf 8389500973) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 120410282221763) (lf 62129856897071)) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 712787) (lf 16980582645)) (node (node (lf 14832345237) (lf 126457259802696) (lf 14832345237) (lf 14832345237)) (lf 68723839311901) (lf 14832853149) (lf 3293455)) (node (lf 127005338427555) (lf 13624713411) (lf 128108608430249) (lf 3490125))) (node (node (node (lf 1237127) (lf 11275378728) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 7315529805) (lf 132507192058031)) (node (node (lf 1761431) (lf 16644186232) (lf 1761431) (lf 1761431)) (lf 1515577) (lf 6241804309) (lf 1711436585126035516)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 1802400) (lf 3211559)) (node (lf 128105521160359) (lf 112163609419908) (lf 61030076801067) (lf 3539291))) (node (node (node (lf 1417373) (lf 16107044869) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 1695823) (lf 1974385)) (node (node (lf 50031738740763) (lf 12482723892) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 712777) (lf 2089198)) (node (node (lf 3422904355) (lf 139654620758136) (lf 3422904355) (lf 3422904355)) (lf 17114325179) (lf 15504007331) (lf 3309873)) (node (lf 58827831861283) (lf 127007486173379) (lf 7584194667) (lf 3539303))) (node (node (node (lf 1695919) (lf 12886007872) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 16040714439) (lf 1085498367919587504)) (node (node (lf 1946378261) (lf 128655343566906) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 120410684874907) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 106115557105825) (lf 13208364209366475784230) (lf 3408193)) (node (lf 3020251173) (lf 1044949476249747652) (lf 132507057873069) (lf 3359091))))) (node (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (lf 7315267629) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 663569) (lf 14630469639) (lf 663569) (lf 663569)) (lf 3557187603) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 4093878293) (lf 109964048269376) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 120410617757850) (lf 3293449)) (node (lf 94569275629700) (lf 869299194305052832) (lf 131407143297191) (lf 3391811))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (lf 3288719403) (lf 129207314800843) (lf 69826438324303)) (node (node (lf 3557007381) (lf 1187892) (lf 3557007381) (lf 3557007381)) (lf 11363464596172608782356) (lf 5839151123) (lf 16712106216)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 1135028616763637916) (lf 3244315)) (node (lf 26940786663461) (lf 8338874188302428700867) (lf 1117024664621465800) (lf 3391829))) (node (node (node (lf 13490266249) (lf 12885426181) (lf 13490266249) (lf 13490266249)) (lf 16040452267) (lf 14027432139) (lf 131407411994799)) (node (node (lf 828750302433935496) (lf 102265856147496) (lf 828750302433935496) (lf 828750302433935496)) (lf 1405189058732695592) (lf 6241689621) (lf 139104597409980)) (node (node (lf 10805829789) (lf 136354877866086) (lf 10805829789) (lf 10805829789)) (lf 12953575611) (lf 843875) (lf 3424553)) (node (lf 128105521225897) (lf 56630687883331) (lf 13355938164155175485482) (lf 3375461))) (node (node (node (lf 385041) (lf 16912523388) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 102814874558611) (lf 15435874356) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051498) (lf 1794139) (lf 3187075)) (node (lf 11476983971) (lf 1581121) (lf 7315431461) (lf 3473717)) (node (lf 102815948431523) (lf 8486466157489772093574) (lf 7315742765) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 12175256455500821782594) (lf 1135039063399170220)) (node (node (lf 1712273) (lf 15704580202) (lf 1712273) (lf 1712273)) (lf 1532083) (lf 16174948559) (lf 2007267)) (node (node (lf 10537361557) (lf 128655746220096) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 6241869853) (lf 3260685)) (node (lf 10846892702916925472774) (lf 4765294659) (lf 1071984270166769830) (lf 3342663))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 1053962173398221003) (lf 110620845065368920025317422)) (node (node (lf 1237015) (lf 14362001425) (lf 1237015) (lf 1237015)) (lf 12819308711) (lf 14430134467) (lf 16712007864)) (node (node (lf 6375596059) (lf 131955757547606) (lf 6375596059) (lf 6375596059)) (lf 139101174472861) (lf 69825364418639) (lf 3211553)) (node (lf 10920724715757726105608) (lf 5167980613) (lf 1117024664621220008) (lf 3424599))) (node (node (node (lf 630801) (lf 14362001413) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 14027432133) (lf 140203773452463)) (node (node (lf 101165808402568) (lf 119858042454056) (lf 101165808402568) (lf 101165808402568)) (lf 1515689) (lf 52232641470535) (lf 2089087)) (node (node (lf 12953329821) (lf 136355146301546) (lf 12953329821) (lf 12953329821)) (lf 12953575599) (lf 7181492323) (lf 3195179)) (node (lf 8560081976655523119240) (lf 98531217821735768226848774) (lf 131407411765419) (lf 3506533))) (node (node (node (lf 647215) (lf 1105937) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 7449731143) (lf 132507192107217)) (node (node (lf 120407194820755) (lf 16912449588) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 3293443)) (node (lf 29139809902627) (lf 11806208975238779502624) (lf 1603340847549022244) (lf 3391803)) (node (lf 129204361715875) (lf 5436416071) (lf 68727060930637) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 113813212455107) (lf 62129856929871)) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 16174948553) (lf 1859763)) (node (node (lf 12684894365) (lf 139650862661696) (lf 12684894365) (lf 12684894365)) (lf 35738221977629) (lf 8389369885) (lf 3211535)) (node (lf 11745435815) (lf 6644359235) (lf 132506789404841) (lf 3244363))) (node (node (node (lf 319495) (lf 139269) (lf 319495) (lf 319495)) (lf 7449468967) (lf 7315497035) (lf 132507192090799)) (node (node (lf 14429642899) (lf 16107044881) (lf 14429642899) (lf 14429642899)) (lf 101167016493206) (lf 680005) (lf 208915598770236)) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 14832771233) (lf 3309861)) (node (lf 101716705222823) (lf 918844288368394372) (lf 59930565173323) (lf 3391835))) (node (node (node (lf 630829) (lf 15436128358) (lf 630829) (lf 630829)) (lf 62126769446959) (lf 15906480325) (lf 9372026984762365821102)) (node (node (lf 32437539397651) (lf 136350717116456) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184553) (lf 118211594469526) (lf 210015244501054)) (node (node (lf 2885984291) (lf 138554572243056) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 7181459491) (lf 3178801)) (node (lf 1400875) (lf 118211393167559) (lf 1062978719843958954) (lf 3424615))) (node (node (node (lf 1695879) (lf 1105972) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 16040730831) (lf 132507057660081)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 121510733439179) (lf 3449251)) (node (lf 3020234789) (lf 106115691421857) (lf 1612349146651181094) (lf 3277119)) (node (lf 1053937981860438178) (lf 128107132035271) (lf 110016824881924623630434348) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 12013756563) (lf 17046757502) (lf 12013756563) (lf 12013756563)) (lf 33538661834773) (lf 745555) (lf 16913465589)) (node (node (lf 14832607389) (lf 128656283091016) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 139103053766861) (lf 3326223)) (node (lf 15503515811) (lf 15235326147) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 1368199) (lf 425989) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 6241755205) (lf 140203907735759)) (node (node (lf 14429642899) (lf 16912449553) (lf 14429642899) (lf 14429642899)) (lf 35737953542185) (lf 5570600981) (lf 139104664527069)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 14765654176) (lf 3227943)) (node (lf 128104447402121) (lf 1630279) (lf 13355938164705535475786) (lf 3277151))) (node (node (node (lf 1679517) (lf 16107217008) (lf 1679517) (lf 1679517)) (lf 91880723694654925561987088) (lf 5436465227) (lf 62129856946225)) (node (node (lf 50031738707987) (lf 12885426228) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399027) (lf 991319) (lf 17114710206)) (node (node (lf 6644129827) (lf 139654889193596) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 15772442819) (lf 3195187)) (node (lf 10994520702001000833058) (lf 127008023044291) (lf 68727060930667) (lf 3359083))) (node (node (node (lf 927837191354318982) (lf 13422362631) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497287824) (lf 1071971074416656582) (lf 8892402629997261095088)) (node (node (lf 6241361947) (lf 131953878499386) (lf 6241361947) (lf 6241361947)) (lf 846779546229620890) (lf 120960977617098) (lf 3383707)) (node (lf 95119098552483) (lf 106115288670369) (lf 128108608643271) (lf 3440961)) (node (lf 4094009387) (lf 936859236700815496) (lf 139104127639757) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 58829979623499) (lf 1135039063399415980)) (node (node (lf 1187977) (lf 15435874311) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 14027448525) (lf 811059)) (node (node (lf 6241361941) (lf 117660629778496) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 1810525) (lf 3178765)) (node (lf 1368103) (lf 869299194036617376) (lf 1071984270166999238) (lf 3424579))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 129207314768067) (lf 69826438324271)) (node (node (lf 10182836931262867980292) (lf 12482723857) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11363446580124630417428) (lf 6107586627) (lf 136905574121656)) (node (node (lf 6375612447) (lf 119861129461846) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 69825364451415) (lf 3277083)) (node (lf 31339370061861) (lf 1613893) (lf 1117024664621465768) (lf 3424597))) (node (node (node (lf 7379454313395251101828) (lf 12885991488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 13758980293) (lf 140203773485263)) (node (node (lf 87970997764232) (lf 105564391079976) (lf 87970997764232) (lf 87970997764232)) (lf 12953526441) (lf 1531274456344330260) (lf 139104597278908)) (node (node (lf 1319071) (lf 138553901154406) (lf 1319071) (lf 1319071)) (lf 106115691405487) (lf 876643) (lf 3457321)) (node (lf 128104984289417) (lf 56630687948871) (lf 131407546245323) (lf 3391845))) (node (node (node (lf 647185) (lf 17046683653) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 6375989323) (lf 1657386792661942320)) (node (node (lf 120407060603027) (lf 15704342580) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 52233044189259) (lf 3195139)) (node (lf 15235113123) (lf 96716463925156082222497824) (lf 195720318304324) (lf 3522869)) (node (lf 129204227498147) (lf 8486466157489704943750) (lf 8389533805) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 12175328513094859710530) (lf 1957999)) (node (node (lf 1812111379) (lf 16107044871) (lf 1812111379) (lf 1812111379)) (lf 1466531) (lf 14027432137) (lf 2007251)) (node (node (lf 12684861595) (lf 131954281152576) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 68725718605901) (lf 3293453)) (node (lf 10847144907794593103878) (lf 5033730115) (lf 1071983720075411622) (lf 3490121))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 4228243499) (lf 1679437) (lf 132507192090855)) (node (node (lf 1252017190627065862) (lf 14630469649) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12819161239) (lf 14430134419) (lf 2072701)) (node (node (lf 4228112407) (lf 136353804124246) (lf 4228112407) (lf 4228112407)) (lf 864795044787617948) (lf 69825364418591) (lf 3277089)) (node (lf 10920724719606218145800) (lf 598085) (lf 1925227) (lf 3490135))) (node (node (node (lf 368645) (lf 14362386518) (lf 368645) (lf 368645)) (lf 1450033) (lf 14832771277) (lf 9372026984762366017742)) (node (node (lf 101165808386184) (lf 126455112319016) (lf 101165808386184) (lf 101165808386184)) (lf 16711622825) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 1581217) (lf 138554169589866) (lf 1581217) (lf 1581217)) (lf 12953575583) (lf 6913024067) (lf 3244331)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 1071986469458690250) (lf 3539301))) (node (node (node (lf 9961593105864873607174) (lf 11274616839) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 7449862223) (lf 132507192074449)) (node (node (lf 120409073901723) (lf 17046683700) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 12765570287955625000986) (lf 3326211)) (node (lf 2751766563) (lf 11806208975238511067168) (lf 195720318058532) (lf 3440955)) (node (lf 129205167055019) (lf 5436416069) (lf 68727060930605) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 120410416455883) (lf 69826572574823)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 33538930286643) (lf 8855378520966094717072) (lf 1728691)) (node (node (lf 14832378013) (lf 117661166649416) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 14832853197) (lf 3244303)) (node (lf 15503532199) (lf 97322144410151951708749891) (lf 136904835915977) (lf 3293515))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 7449600047) (lf 5436448837) (lf 140203907735783)) (node (node (lf 1302679) (lf 16107315312) (lf 1302679) (lf 1302679)) (lf 104465954029718) (lf 679957) (lf 208915598639164)) (node (node (lf 12819112095) (lf 128657491050586) (lf 12819112095) (lf 12819112095)) (lf 35738356244511) (lf 1802448) (lf 3326245)) (node (lf 97318121824393) (lf 109964384813188) (lf 59930565173291) (lf 3440987))) (node (node (node (lf 9887797121271134814212) (lf 15704342533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695672361) (lf 15906611405) (lf 9372026984762097385646)) (node (node (lf 50029725442067) (lf 138549740404776) (lf 50029725442067) (lf 50029725442067)) (lf 16711688377) (lf 14430027926) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 15772475619) (lf 3211569)) (node (lf 58827831877675) (lf 127007486189767) (lf 1071985919098699946) (lf 3457383))) (node (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 13893198023) (lf 132506789224625)) (node (node (lf 1286173) (lf 119859250413626) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 121510733439131) (lf 3482023)) (node (lf 3557105701) (lf 106115691323553) (lf 1612345298024710182) (lf 3350935)) (node (lf 1417261) (lf 114912455614601) (lf 139104396091627) (lf 3457393)))) (node (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (lf 15906349229) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 11274616849) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 29140480991253) (lf 680003) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 131954818023496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 139103053766813) (lf 3227925)) (node (lf 15503581351) (lf 13624729795) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 1630343) (lf 1089588) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 7315497029) (lf 140203907735727)) (node (node (lf 14429708439) (lf 16912621692) (lf 14429708439) (lf 14429708439)) (lf 66524816023605) (lf 761925) (lf 139104664527037)) (node (node (lf 855771900802187414) (lf 139652607492186) (lf 855771900802187414) (lf 855771900802187414)) (lf 69823216705583) (lf 1704096) (lf 3309863)) (node (lf 128104984289445) (lf 56629748359235) (lf 13355938164705535475754) (lf 3318163))) (node (node (node (lf 1679533) (lf 16643981317) (lf 1679533) (lf 1679533)) (lf 91882494582086001678942224) (lf 5436465223) (lf 1657386792662171728)) (node (node (lf 10404368998033204142098) (lf 13422362676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064487979) (lf 8120885321) (lf 2089150)) (node (lf 11208532131) (lf 140200551866527) (lf 15772442787) (lf 3375413)) (node (lf 10994736874783114616866) (lf 127008023109831) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 139273) (lf 13422878792) (lf 139273) (lf 139273)) (lf 1466419) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 2214830101) (lf 136351925076026) (lf 2214830101) (lf 2214830101)) (lf 855786745484361882) (lf 120960977617050) (lf 3178761)) (node (lf 774711505958748292) (lf 7121298999747529801888) (lf 131407277777063) (lf 3473729)) (node (lf 7315234859) (lf 1044945627757707400) (lf 139104127639725) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13524afc1970b15 0x64c2c549618176 0x1fec413880892c7 0x207a4b2c68b0d42) (w 0x25a635989678dea 0x1c524b5c71500dd 0x1c03786e7102e 0x25be21083a492db)) (q (w 0x1ad24b8c3d909a1 0x25d62f38973862e 0x1824afc69512bd 0x1e722fec5ff0bfa) (w 0x12144bbc713102a 0x2054383497980de 0x1c4bdc0570dc6 0x17524bfc0a512fb))) (q (q (w 0x1a4c0c55d084e 0x1b9405186e38dc6 0x261630885749307 0x1c2602b86e90e11) (w 0x91c0b449878e2a 0x87c22580609313 0x17f24c5c5d10bae 0x1474030498d8652)) (q (w 0x1c0bc897a931f 0x2646373800692f7 0x1a624c9c6e90146 0x1bdc3e549958aae) (w 0x159a4ccc567132f 0xd2417c499b8756 0x267e07884fe933b 0x202a3ebc7f90fad)))) (q (q (q (w 0x268e3e389a1903a 0x1b0a4d2c63d0db5 0x84c03049a78896 0x151c2e249a98896) (w 0x26b6125807c9357 0x20643eec8270fb9 0x17844b985bd135f 0x17842de49b18a8e)) (q (w 0x18bc2eb49b38a8e 0x151c2ed85be936b 0x26e60f885d6936f 0x26ee326847b00f9) (w 0x7724d6c47b1359 0x152400349bd844a 0x269a4dfc6e90dce 0x127434549a78892))) (q (q (w 0x270e2a285689383 0x1f424e2c3af0ad5 0xc3415149c7904e 0x1fac3a849c98502) (w 0x26843b047518e4e 0x1e2e403878a9343 0xf642c549cb8e2e 0x273e407882a939b)) (q (w 0x15aa3c7c6f90f1d 0xb2c35449d18f8e 0x8c01082a693a7 0x1daa4ebc28113ab) (w 0x2766172876b8dfa 0x204239ec8070e79 0x15142b549db8ff2 0x203440787f493bb))))) (q (q (q (q (w 0x27864e3880893bf 0x20244f1c8271049 0x1d924f3c6d313cb 0x27ae2b589e9932e) (w 0x1e924f6c545054e 0x1bcc4e847a5903a 0x1be637c87aa93a3 0x202c40e8761054d)) (q (w 0x27be19580608f57 0x1d1a3b3c6fb0ecd 0x125429f49db93b6 0x27ce37987d293e3) (w 0x202c4fac81d1035 0x166416a86a693ef 0x1d7c41387fa93f3 0x1bdc3a349fb8d16))) (q (q (w 0x27fe18386b693fb 0xaca500c48d0cfd 0x9d41c34a03851a 0x281e30e86d0940b) (w 0xbe2504c5e71385 0x1c8a505c28d064a 0x37c38a8723902e 0x11bc369471580de)) (q (w 0x20343504a0d8daa 0x20243504a0f8dea 0x284e41286fd1423 0x1bd44064a158daa) (w 0x285e34786a48deb 0x1a9250cc3d909ad 0x185c4f34a1b8b3a 0x180c0304a1d8d42)))) (q (q (q (w 0x288640e87c6943f 0x1d82511ca130da1 0x1eac3504a25903a 0x118e23186d08f57) (w 0x1a92513c3bd0ae5 0x91c03e4a298b22 0x28ae1ec8586848f 0x1a02516c64b0db5)) (q (w 0x65c2c44a2f88f6 0x280e1a28a029463 0x28ce2a286170ae9 0x15ca51ac5450aed) (w 0x28e630b8a378a8a 0x287a51dc9670ec5 0x8c4ee4a1f8c02 0x28ec35b4a3d804a))) (q (q (w 0x29064f187c4947f 0x1b423a2c80f0e89 0x1bec3a44a438c52 0x1bf43e88a348e93) (w 0x179c3594a459422 0x292651e8852948f 0x1742525c4ab09a5 0xc341734a4d8d2a)) (q (w 0x1bc378871c949f 0x118a38ec7c10de3 0x179c35a446388c2 0x15ca528c3070f83) (w 0x1162529c54d0786 0x61c2bc4a55890e 0x1c643f5877494af 0x20b21a1c06f0686)))))) (q (q (q (q (q (w 0x1dd63e586d30dee 0x1eb252cc9c70f89 0x27a415547ad901e 0x18c631886da94b7) (w 0x1acc52ec9e31031 0x1ab2530c6d514bf 0x155c2c34a638576 0x1bdc3e5856a94cb)) (q (w 0x202c35047cb8f52 0x215a534c6f314cf 0x67415a4a6b8bc2 0x29be0c3858e94db) (w 0x161a3b0ca690ec1 0xf5426b4a698c72 0x29ce34b82b294e3 0x1b4253ac1910569))) (q (q (w 0x20443504a778c1e 0x161a37bc7470dee 0xd4436f474787ae 0x263e28f898e94f3) (w 0x14fa53dc32d0d8d 0x1a02044c089011a 0x114c1dc4a7d8c76 0x184291860a94ff)) (q (w 0xf7c534460b88ae 0x534291853a94d3 0x2a0e16382b09503 0x2a1631d819b0b11) (w 0x7424f7c32d13dd 0xc041c44a87832e 0x2a2615382a90576 0x2a2e1cd84470771)))) (q (q (q (w 0x15a23c8c8150f21 0x101c4be4a8d93d2 0x13b406c80dd0816 0x2a3e0eb81db09de) (w 0x18b438d87bf0fd9 0x25a43e447ed80de 0xc5c35b4a918ace 0x2a562f086b29527)) (q (w 0x159a371c6e50dc5 0x25a440646e5875e 0x1c1e3838056901b 0xafc14083030545) (w 0x2a5e2f0897292d3 0x17142df84350819 0x261e4c3806e9533 0x1ba637483ab1321))) (q (q (w 0x159a373c8170dcd 0x2a6e2a389918bb6 0x159a54ec5e10d69 0x2a7e2a385e30762) (w 0x15d2550c3ad0acd 0x259c3e44aa38c42 0x1982552c6b912cf 0x259c54e4aa7834a)) (q (w 0x2aae31085729553 0x1e02556c7c50ad1 0x10ac28246fb8df6 0x2abe2a385688f03) (w 0x202c37987c70ad1 0x1f1e28c86c68de7 0x163a558c19d0b15 0xb3c15a4ab3833a))))) (q (q (q (q (w 0x2ade25980f2956b 0x198255cc6130da1 0x96c0d74abb84b6 0x2afe0bb89dc957b) (w 0x1a2a560c1770555 0xb9a3fdc6fd0ff6 0xb240664ac38606 0x130c2b54ac58176)) (q (w 0x27a44e24ac7854e 0x1f52564c1770546 0x2b2e41587d5901e 0x1aa24f9c9f30ff9) (w 0x2b3e34d8acd85a2 0x159a4e5c9cb00dd 0x5dc4e14ad18bb2 0x2b5614682f695a7))) (q (q (w 0x15ca4dcc55f1371 0xa8a56bc6110a9a 0x1d240d84ad982ee 0x283e507881e95b7) (w 0x20343504add8d6e 0x2b8652e86d095bf 0x297435b4ae38d66 0x2b9e32b85ce95cb)) (q (w 0x2094574c8270fe1 0x1a842f3880c904b 0x2bae0b281f4901b 0x1f4437e88190d65) (w 0x2bb615f86a08dfb 0xe1a577c30d0d6d 0x207c35b4af18596 0x28fe51f82a295e7)))) (q (q (q (w 0x16fa57ac5e70acd 0xe9c2b34af7935e 0x5c078878095f3 0x2bee2ee86b28f03) (w 0x2aba38bc71700dd 0xce43694afd8bb6 0x1fde3fc87f695ff 0x1622580c82d0cce)) (q (w 0x273c3ff4b038326 0x151430b868b0da2 0x2c1631b86da939f 0x1742583c3350da5) (w 0x179c3724b098c1e 0x2740794b0b8a8a 0x2c362f3865e813b 0x28e2587c60f146d))) (q (q (w 0xdba37ec5e70dfa 0x203c3e44b1184b6 0x2c4e14686988f93 0x1e9a58ac6410db5) (w 0x151457a47a7901e 0x2c5e12d866895eb 0xa8a58cc35b0571 0x1fac3904b1b8502)) (q (w 0x2be03780af0e32 0x1c862b98a590acd 0xa8a58ec39b0855 0x266440049e993d2) (w 0x1c4e40a87129333 0xf0c34589f30ae5 0x250258fc28113e7 0x10aa590c5450a8e))))))) (q (q (q (q (q (q (w 0xe8627f85010742 0x27a60bb89e915a5 0x2702591c35b0db9 0x1b7a4ccc3af1332) (w 0x18fc34049c186c6 0xd7436e4b2584d6 0xf41234b278c7e 0x2ca609e84d2848f)) (q (w 0x1a2a595c2bb0d51 0x1a6c35247fd8ffa 0x23ec183890c965b 0xd3c05b82b2965f) (w 0x2cce2ee865e9663 0x2cd602e805f065d 0x2cde290852300c1 0x2ac259cc3591359))) (q (q (w 0x14bc36a4ab18ab6 0x2cf60ce82b89677 0xac259fc6910d55 0x17c3034b41832e) (w 0x43c4c546058c0a 0x1fca303c2ff05ee 0x2d0e33086b513ea 0x1a025a2c5450ae9)) (q (w 0x168c3564b47892a 0x1f4657487d09693 0xff2574c5e71685 0x42c17c4b4b88fe) (w 0x2d2e1de8b4a969b 0x1ba5a7c1f105ed 0x114201497792ee 0x2d4e02280cc96a3)))) (q (q (q (w 0x25de242861f12ed 0x2aa5aac1610305 0x1b1204bc097021a 0x7bc17b4b57864a) (w 0x293652682f696b3 0x2d1a373c6e7000d 0xe125a3c2750b42 0x167c3564b5b829a)) (q (w 0x19ec228868096bb 0x2d8616a86ac96bf 0x1f025b1c5dd0d69 0x1c3a40dc81d1036) (w 0xa92387c0570f7e 0x1c4c0374b65820e 0x2d9e1ef847c8e27 0x1825b4c1e905ed))) (q (q (w 0xe0a5b5c5f90bf6 0x20743ef4b6d8216 0x1d8e40787628fbf 0x17242814b6f8546) (w 0x2dce02280ce96e3 0x13423f1c7f90fc5 0x109423e47f98956 0x2dde022840096eb)) (q (w 0x197a5bcc4390cbd 0x11d434143eb87d6 0x17dc3624b7b8cf6 0x2d7616a8b5c96fb) (w 0x2c1a5bfc8250da5 0x53c2a04b819426 0x2e161ef858e9707 0x2d025c3c05f0665))))) (q (q (q (q (w 0x83413d4b89851a 0x2a2e0168a8a9717 0x25a223c4471639 0xac0bf40978052) (w 0x606015818082ff 0xeea0c1c02b0305 0xb41da43bb805a 0xee601683b8876b)) (q (w 0x6120d0c03d0341 0x22c13d41858056 0x26b601f89ac84f7 0x9f20fcc1f91379) (w 0x22c13b427d8116 0x9e6045827884ef 0x125a055c0290155 0xe4023408d811a))) (q (q (w 0xede01683b6808f 0xf921f1c03f07c5 0xfc1f043e5807e 0xf9e01f83e687c3) (w 0x2e2a24bc02d14fd 0x83c5aa408b8116 0x29e01080a6937b 0x1212021c01f0085)) (q (w 0xdc1e54485810a 0xf3601b83cc8797 0x63a1e4c0370791 0xd40c6418f806a) (w 0x5ee011817a831b 0x50212ec08304b9 0x2040a141418102 0x97e041825e8287)))) (q (q (q (w 0x9824dac5571369 0xfc4dd42618106 0x29fe2ad8a849377 0x2d4a542c2c91661) (w 0xa3c59e4b1d85b2 0x2ce601f8b389663 0x294a59ec2d91691 0x12cc3c04a538c22)) (q (w 0x1c862a287208f03 0x1a5a9c5471331 0x1bb400346eb8dd6 0x1e37780068ddb) (w 0x15a377c70d00ad 0x1c4402b470b8e16 0x1c3638c806e80af 0x4ca037c71b00dd))) (q (q (w 0x1d7414541338e52 0x1c463c383968517 0x110a1cbc785072d 0x200434544438f36) (w 0x1c6e3ff868a8e33 0x1a2a394c8030d15 0x1f0c3d7468b900a 0x1e163e187b88ebb)) (q (w 0x1dca221c7c30885 0x209c3d947738f06 0x1db640e876c8f07 0xe5a3c3c81d0f69) (w 0x20743fe4397903a 0x1c4640787108f37 0x1ce238dc80f0e35 0x20543a54739902a)))))) (q (q (q (q (q (w 0x1d3640b874c8e97 0xa2a3c9c8170f25 0x201c381428b902e 0x1c7e403871e8e07) (w 0x1baa399c8070e65 0x1fac37746eb900e 0x1c363f5870c8ddf 0x1e5a382c7bf0e09)) (q (w 0x1efc37647978f7e 0x1be3df806e8ddb 0x1a39bc7770e6d 0x1ddc02b40078eee) (w 0xee01d801a80af 0x6a03ac0750035 0xbc00d47779062 0xe601c801a805f))) (q (q (w 0x6a01ec03d0035 0x1c400d403f807e 0x1ce039801a80e3 0x6a3d7c86d0035) (w 0x21c400d47b390ee 0x1ee6444801a8f6b 0x6a3dfc8750035 0x223400d47c390fe)) (q (w 0x1ff644e801a8fd7 0x6a3ffc8950035 0x21ec00d48019132 0x2016441801a9007) (w 0x1f200dc8910035 0x4403e400f801e 0x4e009807c8023 0x10e03f80310085)))) (q (q (q (w 0x22a023c027008d 0xac4de407d8472 0x1dde00e87768117 0xe2017c833005d) (w 0x20dc3d74039804e 0x201e1a28a0a8f5f 0x1ed23d9c8430f65 0x21543dc47b59076)) (q (w 0x1efe41f87be8f73 0x1faa3e1c84b0f85 0x21a43fe47eb90b2 0x1ffe43087fe8ffb) (w 0x200a400c8651001 0x213c4024803908e 0x6e42e801a900b 0x5fa407c1751385))) (q (q (w 0x84c2eb417f841e 0x109c1d2420f8b9e 0xa0415e8ad88427 0x205e0bb89c8902b) (w 0x18320bfc16102fd 0x163a40ec5cf041e 0x3ca413c03f007a 0x28ec35a483180ba)) (q (w 0xc342f388171087 0x213e10685d09097 0x23aa42cc2790432 0x21b646a88ff1096) (w 0x21c643088bb00c1 0x161a043c087008d 0x17844a548758ab2 0x151c2b348778bce))))) (q (q (q (q (w 0x21fe2f0856690f7 0x21ec4a848839642 0x223630885bc9113 0x2224448c5e112a1) (w 0x22562a68aa29113 0x226601f803b09a9 0x173a44ec5930b0d 0x2dac2e849bd96d6)) (q (w 0x66c2c74a0b83e2 0x91412481689547 0x2d560f8860695b3 0x237240ac3031029) (w 0x230a5c5c8c70582 0x2e2e5c582c3057e 0x1e525c6c5451251 0xcfc05747958dd6))) (q (q (w 0x1b1c19685fc815f 0xa043cd4b8f8d86 0x2e4e3af88149723 0x1b4423689cb0795) (w 0x1a921e5c037067e 0x3744be446d8b2e 0x2e5616086a09397 0x2e5e1a0833f130d)) (q (w 0x2e6612d82bd06d1 0x1c1a5cdc6fb105d 0x96c3334b9d8f22 0x6bc0a9818e973f) (w 0x5cc1514ba18362 0xaca5d2c3091747 0x96c1b44ba78176 0x23545cc89529753)))) (q (q (q (w 0x62c0c4896c9733 0x2eb6253879a9757 0x2ec2694baf8aa6 0x22c444389869763) (w 0x2ed65c586a09767 0x2ede19c82c31429 0x322254c4a90dd5 0x12843714bb98176)) (q (w 0x12f42b54bbb893e 0x2ef615384bd8d0a 0xb045d2c2811749 0x2f063b9882e977f) (w 0x1b125e1c62f0b0d 0x8c438a4bc58bfa 0x2f1e0bb856e8e2b 0x1d860bb87611635))) (q (q (w 0x37a5e4c1870351 0x1d340ef82eb011e 0x3c01e4bcb8e46 0x2941524bcd8026) (w 0x2f46140830b179f 0x17425e9c49b0e35 0x1c6a5eac55f03ce 0x29ea5ebc49f0aa6)) (q (w 0x151c4954a7b8a3e 0x2434309890e97b3 0x37c3a881de97b7 0x2f7630b890a8ea3) (w 0x17425efc3af0add 0x2f5c0ef4be18aae 0x2f9637a876e97c7 0xc045f3c0d105cd)))))))) (q (q (q (q (q (q (q (w 0x8ac11a81a897d3 0x2fb606884fe97d7 0x6c25f7c5471299 0x6b25f8c07f0106) (w 0x2f325f9c031006a 0x13525fac19d07be 0x1fec5564bf787b2 0x2fe624d8932955b)) (q (w 0x2ec25fdc69b13a5 0xd040574bfd8d1e 0x2ffe0b281f2815f 0x1b9a600c24f070d) (w 0x26fa24fc49f0942 0xa1c37449bf8a96 0x1ba64df87fb0ad6 0x300e473861311d1))) (q (q (w 0x3016474861711c9 0x274a603c1df05d5 0x1f5c38c4c0997fa 0x21e460488809817) (w 0x303e2558bb0981b 0x1d82608c0a50551 0x27643af4c138582 0xaa24eccba503fe)) (q (w 0x5cc06f8c158146 0x5742dd81df00a2 0x1c6c3b582e705ca 0xa0440f88190ec6) (w 0x23c39380de8b77 0xa045d282a50dde 0x306605d80ca982f 0x251260dc5b703bd)))) (q (q (q (w 0x5dc1544c1d8c42 0x276614089d8983f 0x1ed2610c0110ffd 0x4ac60b4c238022) (w 0x4a404880de982f 0x4a652e86d48123 0x3c00980110f7d 0x303c47048a5914a)) (q (w 0x309e2f986b4984b 0x25aa614c5f3101d 0x1742615c341067e 0x1d340ef4c2d83aa) (w 0x1c22618c96b185f 0xc2c5b24c338882 0x28c096871496cb 0xa0415282e705ca))) (q (q (w 0x2ec5398bb08e2b 0x2d961408b6494e7 0xc401a81770359 0x30de0cf858e986b) (w 0x256261cc70d0e5d 0x27dc5774c3b972a 0x30f623b842a93ef 0xed61cc83f30769)) (q (w 0x243261fc3390da9 0x165c5154c418bb6 0x310e18687c09457 0x3116175816d03bd) (w 0x1c3c4598be11161 0x183c30f81df0ea6 0x2bc2674be183aa 0xf2e36a83410796))))) (q (q (q (q (w 0x311e01080230551 0x3112624c1a70ccd 0xa9260bc9c9182e 0x5b46084a3b9476) (w 0x16ec250849f01be 0x1c344b587530e4e 0x207c3b18c4700de 0x1dac172823105ce)) (q (w 0x20a2250c2811032 0x206e18685bb9036 0x8c44b58613185d 0x2834369816d025a) (w 0xc341408c16985f 0x26fa60bc70f0ea6 0x1b5260ac177182a 0x57460d45bb8b76))) (q (q (w 0x30e661c81409837 0x304a622c3030ec1 0x6242ba4c4b861a 0x2c0436945518aa2) (w 0x179c55389c29603 0x17bc35a4aa79466 0x2c02187c30f189b 0x2e62580c61f04a6)) (q (w 0x243a5ccc9110606 0x31164a982c1188a 0xb92627c3031751 0x2e9458d82e7185e) (w 0x1de43b1876d13c6 0xc0c3bcc77d0ef6 0x15e44854b1b9732 0x61c1de83d9185f)))) (q (q (q (w 0x2ec34b82b909ae 0x1f5c26e89071762 0x244416086a11022 0x314619a83390d9e) (w 0x204c37d84dd1731 0x1a8440a891098a7 0x314e6288c5318ab 0x1bec5ccc6a11731)) (q (w 0x1b4c415882f0dea 0x316605d84d698af 0x242c4838c5b87b2 0x315440986fb189e) (w 0x31446298c570c2e 0xaf44884c45988a 0x1dec5cc4c538582 0x2e663b38a251026))) (q (q (w 0x2322d6c5ad0b0d 0x248a62ac425083e 0x31764ac8c5789c2 0x254c62fcbb7121d) (w 0x313c5cd86d498c3 0x155c2d64b9b8672 0x209c25784d28b5b 0x241c05d83dd1662)) (q (w 0x242c2ab85ad09be 0xcd43078617121a 0x278c36a86d11572 0x211c48286a11012) (w 0x314c6308b9b1222 0x77c5d780de8b5b 0x25ac37387530e4e 0x3ec118806f0e1a)))))) (q (q (q (q (q (w 0x1b4c0b6812d011e 0xa9417382e5141a 0x1db44f18ba512d2 0x1a844058809144a) (w 0x22d448783390606 0xa044a9888f10b6 0x6746174baf98a6 0xef415c8803030e)) (q (w 0x135c34b84af095a 0x137448380bb1762 0x30be19a83390d9e 0x313c631c4e11209) (w 0x204c3eb86fb185e 0x2c6a617c6a11022 0x224c45c89110672 0x16b62d68baf185e))) (q (q (w 0x27bc59b848f0a81 0x53c16483830656 0x285442e88b7066a 0x21764a989550582) (w 0x28c5f986e91855 0x5dc5f882a7097a 0x275436a86d10c3a 0x288451289fd13c6)) (q (w 0x1a8440588111012 0x2f1a45bc2810582 0x1c1a50ac3b10bd2 0x2e945e882a71306) (w 0xc2c60849838502 0x11fc2a04b1b8502 0x95c2f58b370cd2 0x1214580425783ee)))) (q (q (q (w 0xe0c0c7833500da 0xaa412783010356 0x1b8c02180a31512 0x1c1c380873b0f3e) (w 0xaec58d82570e12 0x15142a58a151306 0x217c14081770a92 0x22e444988bb10c2)) (q (w 0x15c3d14257829e 0x8e442c4a89890a 0x155c1c3832d1316 0x25341648383128a) (w 0x2ae419a860f0c2e 0x22ec43086d50da2 0x2ebe28c853a865b 0x24ec24e82570e35))) (q (q (w 0x1d143b187f7175e 0xcb4415882d0f92 0xfa414088b7029e 0xb246008ba084af) (w 0x1c0c39e8043029e 0xcfc30b861d0e2e 0x1b5436883350682 0x204440489fd13c6)) (q (w 0x22f44ac8c3b0582 0xfa442e8257112e 0xcb62a6879a84af 0x6c40d6822704c1) (w 0x1d5c42ec04304c3 0x202437489fd0e02 0x1a8425e80a31022 0x28945df8177054e))))) (q (q (q (q (w 0xd941f482811442 0x299c160885b111e 0x1b4a45bc9530582 0x1a3c2684a678c26) (w 0x3cc04d8a4a97e7 0xcac59b4c018292 0x260a608cb8f178a 0x15242a581ad006a)) (q (w 0x12f4380879b0086 0x28545f882a70e12 0x28841f48bd102ee 0xa044ea881113fa) (w 0x1a844058a25177e 0x53c29d4c2f8582 0x24ec632c5191877 0x300427f4c678a4e))) (q (q (w 0x2a0428c84ab175e 0x15146058a389803 0xef41ec894518d3 0x151c2ed8aac98d7) (w 0x31ac5f98c11129a 0x5dc600893b093a 0x2564633892f1502 0x22dc61788611176)) (q (w 0x95e14082db04ae 0x1d841858a15172d 0x2efc36a86d10c3a 0x20245108a2513c6) (w 0x211445488791016 0x314c62f8b9b0d42 0x254c5cd89108ec3 0x2e623b0cc530ec2)))) (q (q (q (w 0x314c3b08c4518a2 0x53c562425784ae 0x15242a589828ec3 0x2ab6270891e916f) (w 0x1d844404ac592a6 0x5dc50a8bf1172e 0xb0414089d517a2 0x187426e8087177e)) (q (w 0x27f44f186d50da2 0x20444048a21144a 0x2e6616086a11016 0x2e645dfc4db1241) (w 0x24bc0438760985f 0x2fc25cccb99185e 0xebc54d4bf182ee 0x311630f86d2985f))) (q (q (w 0x20c3334c51867e 0x22dc3cd4c5f810a 0x5dc50a82a7097a 0x28944ea8a2110fa) (w 0x2fc440584e10502 0xb04350881113fa 0x1a3c62a84fc916f 0x1fdc32f4c55971e)) (q (w 0x184c2a385db0e32 0x14dc23f8c55129a 0x149c49d85190936 0x1c6262ac8bb10c2) (w 0x1d844974c67932e 0xa045cc88b718aa 0x95c5628c5d010e 0x1de63bc8c4e916f))))))) (q (q (q (q (q (q (w 0x22dc62982810b59 0x2fcc608425784ae 0x16b646783d91502 0x22de41d88a10c2e) (w 0x2b165c785231821 0x12743cd85450b59 0x20a40a78baf119a 0x20ec45088b70da2)) (q (w 0x1f2425a8a9a8b5b 0x151c41588290f36 0x232c2d688d11572 0x16b6469828109ba) (w 0xef41ec8c69119d 0x2e3e3ce8484916f 0x197c6288a9f12f1 0x1fec3f988290f8a))) (q (q (w 0x184c2a385db0f36 0x22dc5f98c1111a2 0x2334294852b093a 0x13744658a811802) (w 0xa0416d83e90b5a 0x21bc41d88a1113e 0x95c46b88d311aa 0x16b427088c88b5b)) (q (w 0x30c22d6c25711aa 0xb9c0b88179025a 0x28943b6896905ca 0xc0c14086a11016) (w 0x31443698a0d0c26 0x2e2c19c8a130daa 0x235446985ad118e 0x95e12b889f10de)))) (q (q (q (w 0x2bf22d6cbfb12a9 0x8444c548b782ee 0xe1c1c0814d0662 0xac40cf897990b2) (w 0x185c4a782cb128e 0x1b4455c83350c1e 0x22fc43282db0daa 0x298a540c6910d1a)) (q (w 0x152c4a389830b2e 0x22f444b85450a92 0x24c24c1c17710c6 0x298e3cd849b17fa) (w 0x248c3b084db1261 0x298c4c18afd810e 0x20a43e48763142a 0xa044e98a811056))) (q (q (w 0x16b612b8bfb0b5a 0x244c4c1c2bd1735 0x95c2d68acf12aa 0x298e2a38ac88b5b) (w 0x22da38ec71d0a61 0x136c4914a818f92 0x151c2a484129733 0x1f143e687fb0886)) (q (w 0x1c242f48a150762 0x30ac58044138f26 0x354603444392d6 0x1ba445b8c510a96) (w 0x265c3b589e30ff6 0xc2c58d87650ebe 0x7dc221874d0826 0x146c28b847f00c2))))) (q (q (q (q (w 0x53c29d853f0a0e 0x14b4293893d0936 0x22f444b82810a5e 0x5dc45f886310ca) (w 0xfd4239808c81ab 0x14ec29f86ad089e 0x2fcc1fac14f05ae 0x255406a893113a6)) (q (w 0xaf43bc40d597f6 0x255448983390606 0x3545678897117a 0x35612b82810b5a) (w 0x95c06a8acf11ad 0x95e1648bb881ab 0x6ba209cc4b12a5 0x20c45c86a113b6))) (q (q (w 0x1a8443641af80fe 0x110e16d87671026 0x1db45778b651795 0xa0418682a513ea) (w 0x1ba63b988228b5b 0x63c40585ad0e75 0x2e9445c81af0d42 0x13b20d7c9c902da)) (q (w 0x27da2d6c8190f06 0x1de645c86a10a16 0x21962878511172d 0x22fe1868281183d) (w 0xc3c28a8513172d 0xe541e549db95de 0x207c3d6871b099e 0x2bc02383e913b6)))) (q (q (q (w 0x22fc05080a3019e 0xa0436886170c3a 0x24426740af8936 0x77c33382eb08be) (w 0xaa4140816d034e 0x1c9c3a984c10a16 0x177430e86ef0e1e 0xc3c4ed85150a26)) (q (w 0x1db43fb8aef0d6a 0x20a441687ad13ea 0xa0424d80af1056 0x22ec42f82bb061a) (w 0x212c16088b91126 0x208c3e04091867e 0x16ec18680910ece 0x354209830d029e))) (q (q (w 0x1cf40188ba08123 0x17b432e870b172e 0x27f457786b516ca 0x1a84405881113ea) (w 0xa044ea833f061a 0x2be30e8617174a 0x6ba0d3c2db10da 0x2ae430b81a70ef2)) (q (w 0x110c19f83410da2 0x17742858c16834f 0x1ad445c8b650bda 0x27d43b686a115de) (w 0x69c41588290dea 0xa0422189d5174a 0xf20d3c33f061a 0xa3c14884d507a2)))))) (q (q (q (q (q (w 0x11c15982b70d2e 0x22ec49787610176 0x69c15d82c110c2 0x104c04885bb066a) (w 0x95a048c0d5061a 0x2bc36841a7829e 0x1a8440489e30daa 0x260c22189111152)) (q (w 0x3540488c5318c2 0x1d2c2748c068123 0x1b3c62f8707182e 0x2d94140830d188e) (w 0x1b4c30b8be0815f 0x17740b680af05ca 0x31445b285d90bda 0x1ad41878c470546))) (q (q (w 0x1db43fb89e315de 0x204440489f5144a 0xa0416086a11016 0xb6c43640af861a) (w 0x2c320d7c413015e 0x95e283853908fe 0x2f2c06f815d05d5 0x14c21b84c70146)) (q (w 0x12120aec7230502 0xd04389879d09b6 0x15544c94395867e 0x10dc0ae84c717ae) (w 0x145c43881f7072a 0xa0423f85390a36 0x1e9c19f834110be 0x224c45c8c2b1276)))) (q (q (q (w 0x312458d415d8936 0x197c2f685ef172e 0x95c24d87fb02ba 0x24ec607892f0a5a) (w 0x224c42f830d0502 0x24440a786cf1172 0x20843fb881f0672 0x2bc62188190ed6)) (q (w 0x1d8c49785270826 0xaec621881f14e6 0x104c0578335035e 0x278c25086d282bb) (w 0x14b4621881904af 0x24ec607892f0a5e 0x2bc45c8893061a 0xf5400843958826))) (q (q (w 0x12bc25684d70ffe 0x2ec023834f069a 0x24bc3b08a731762 0xaec62983950a4e) (w 0x2bc45d815d035e 0x11e06a80910826 0xe0c11d821704f1 0xac40a783870123)) (q (w 0x243c16589d30d22 0xaa2057c3350672 0x27d457781770982 0x1b5441588290ec6) (w 0x5761868281015e 0x5dc2f38c150ad1 0x1f2419f834112d6 0xc3440f8763188e))))) (q (q (q (q (w 0x278c368861d0502 0x133a0d7cc431032 0x179c2b48c0d0d0a 0x6bc01b803302ee) (w 0x207c3d687c91306 0x19a20d7c15d1886 0xcfe04280830bce 0x310c41087f7035e)) (q (w 0xc340ae85bb02ba 0x4b4118896a82bb 0xb9417386d3141a 0x205c3af876b13c6) (w 0x144c28a89d90e12 0xc341408aef0d6a 0x1bac3a98be2835f 0x4b4118871700de))) (q (q (w 0x1b4c506816d0146 0xa945d282e505ce 0x1d8c3b589e31392 0xa040d7881f1032) (w 0x149c12b416d861a 0x24b440c852f0a5a 0xfd42838bf315de 0x243c0a789d30a76)) (q (w 0x223c186816d057a 0x57405788b510b6 0xebc3cf8484815f 0xaa20aec70908c6) (w 0x1f243b1856f0986 0x5dc2f386b5103e 0x11c057830d0502 0x283c621404781aa)))) (q (q (q (w 0x5b626e88ca815f 0x234c05782bb14e6 0x2342057c8d5066a 0xebc2b3854712f2) (w 0x165c0cf857f1192 0x1f243ea8a33119e 0x61c2f386b5103e 0x1ab434686910562)) (q (w 0x20ec45086af0d52 0x231c05782cb11a6 0xc3416d83350672 0x5540fd81de815f) (w 0x95e4d082a4835f 0x37c24e89bf0e35 0x6bc1548b1b0146 0x1bc4b587270ea6))) (q (q (w 0xb94173812d0e1a 0x207c40c87630ed6 0x1b4c50686131886 0xa0440d86d518a2) (w 0x21bc41c889f061a 0xf2e0d782e4872b 0x11c46980af0729 0x9cc33f40af81aa)) (q (w 0xe5624e84ee81ab 0xfd629084931705 0x1622209c5290da1 0x14a452144438c5e) (w 0x13a60a780ce8943 0x15fe00880130075 0x25aa2ddc54d1309 0x197623585ef8262))))))))) (q (q (q (q (q (q (q (q (w 0x1de62ac855b0fd5 0x8a451987d10cc1 0x1e7e30b85e70466 0x317c3fa87c91615) (w 0x1e7c384865c8fa3 0x1b4c10383ad0212 0x159c51e86b30d6a 0x1f244fa89e31386)) (q (w 0x179c3fa87f30fe2 0xeb601b86170a8a 0x179c1d683ed0cbd 0xeb630b87d10c2e) (w 0x1f243fb83eb0acd 0xeb4368882b105a 0xeb630b85450bce 0x1cd412e897302f5))) (q (q (w 0x424384870f0eae 0x81c0a9843d044e 0x1acc35a8c5f0cc2 0x159c51e8a33154e) (w 0x1f544fa87f71386 0x20ac414882d0f92 0xfae30b85450bce 0xfb623584370909)) (q (w 0x208435984390909 0x1e741f68567132e 0x179c62f865f0e26 0x1b4c3cf81310a8a) (w 0x1b4423583ad006e 0x1aca1d6c61707d6 0x1f244fa8567097e 0x179c1d687f50fe6)))) (q (q (q (w 0x81c0ae43ad8a8a 0x1ad462f865f0212 0x28844fa87f51386 0x1f4c3ea8025087a) (w 0xeb42b987210dfa 0x179c2a2861707d6 0x152c141879a82bb 0xfae18e8c26875b)) (q (w 0x25ea1f6c5571785 0xa0c38d46fd82e2 0x112403047358a96 0x1a3c27f8505023a) (w 0x1f4663385668f3f 0xa8a3f8c69116ad 0x20e62b4881b8d0e 0x2a22436c7c90ec6))) (q (q (w 0x1acc18d83190872 0x319c45b44398d6a 0x28843f948718a8e 0x159c45dcabb1143) (w 0x21b245fc5470c26 0x25e618b82bd02ee 0x8b6116815703b9 0x1a824bdc1350a71)) (q (w 0xbfa4c1c65f13be 0x23624c2c2f90422 0x319c569499382ee 0x27663e485669343) (w 0x12542a049db903e 0xf9e1cc83e693bf 0x27de1e283c712d9 0x1aa2544c179155d))))) (q (q (q (q (w 0x2dc0624aa78d22 0x2abe3fd8818818b 0x25f2580c5e70035 0x2e6e1d88b578756) (w 0x1df41b44ba5814a 0x2ebe0bb825b10da 0x1ee25dcc3af178d 0x207c35a4bc382ba)) (q (w 0x210e42182a49797 0x1aaa5f0c6910d49 0x2f0c00d4be38576 0xa40138c189787) (w 0x301e12d81a89803 0x27b2606c2d90d51 0x8ec13d49ed82ee 0x9c01581cf03a6))) (q (q (w 0x152c371402b80b2 0x137429840598a92 0x2012298c70d0f7a 0x1bcc3504c119802) (w 0x100a60ac1770de7 0x53c1c44c17892a 0x1d9c25b82a69833 0x15a43e287cf0ff6)) (q (w 0x307e16081770a8e 0x1254613c14f0a7d 0x30c626282a69857 0x13a2623c1ef0ba1) (w 0x1b7a014c029004e 0x11fc3344c498696 0x4041b44c4f849e 0x8fc13c410186de)))) (q (q (q (w 0x317619282f698ab 0xbfa630c3550dbd 0x173607785050b9a 0xa2633c38f0819) (w 0x9c60b4c6985a6 0x3132016c5a1005a 0x10f43594c17863a 0x31ae2f88bc7189b)) (q (w 0x1ada636c6250e25 0x1622637c3010a0e 0x184c4db4c718482 0x31d62ce86ac98e7) (w 0x16745e1c5971785 0x31de006800b0012 0x31e636a8a0d0e39 0x2f3a63dc5990d55))) (q (q (w 0xc5c1b44bcf862a 0x149c0948a9298fb 0x51c29f41298a16 0x7bc1ae82fe98ff) (w 0x320e12085d09903 0xbfa642c46b0ae5 0x8041b44c8783de 0x2e8a644c3130546)) (q (w 0x142c35b4ba38626 0x29e05384c69917 0xa8a113c22706d1 0x89a646c15902a6) (w 0x4c41a142278466 0x32461fe87c2991f 0x1e6a649c1a10571 0x53c1bf4c95850a)))))) (q (q (q (q (q (w 0x27d43bd4c978592 0x326e1b48c998d6a 0x327612d83171685 0x327e16480bb1405) (w 0x1b52650c23d04f5 0x1b52093c125024e 0xcf44c34ca38a4e 0x329e1ad86de994b)) (q (w 0x2912654c48d0cf1 0xa0c3714cab830e 0x20ce419801d050a 0x1b4a656c24f0cf9) (w 0x9246414caf8c42 0x57400d4c838342 0xeac41987069963 0x7641b801d087e))) (q (q (w 0x20ce18d85110d6d 0x20de181828113d1 0xa9c10583150039 0x289456989dd0556) (w 0xaaa00ec1771442 0x28c2659c31302f2 0x19b429e4cb58b2a 0x32e62938ab8996f)) (q (w 0x32ee2f983190d69 0x32f62ab8645188d 0x2c00484db1821 0x329c3d94c11801a) (w 0x31dc00d88691096 0x1ab460887c30b3a 0xb44354869b1002 0x212e006800b0012)))) (q (q (q (w 0xb3c6088b490f85 0x2c004884b1076 0x130c4ee484b801a 0x1a844058a21003a) (w 0x5dc0138761108e 0x201460082cd0f6a 0x2442587ff09ba 0x215200ec00d0016)) (q (w 0x201405d801d1432 0x1ffc27084dd0f86 0x3400580091096 0x200c634883a803b) (w 0x2c00482bf0582 0x168c0154027801a 0x211c15e883b005a 0x218460887c30052))) (q (q (w 0x2400e82bb004e 0x2641f800d0016 0xa9a005c2c7056d 0x2e22006c1710506) (w 0x25f200ec2c7068a 0xa60ba802782de 0xae0c58beb0ae9 0x25ac0d482050e11)) (q (w 0x203c013402d9756 0xac01640279386 0x9e2a28029004e 0xa61d883ab0df9) (w 0xb6297833d0dad 0x1ee236bc0091589 0x1bf63078617104e 0xfc01c83ef1921))))) (q (q (q (q (w 0x1ed600483a708fe 0xe122f7c4610bdd 0x2437e483b8226 0x20fe08780f28dfb) (w 0x2632423c5270da1 0x242fe484b8012 0x2156004898a8bfb 0x26a2030c00900c1)) (q (w 0x244c748618012 0x262e00489ee90d3 0x182a4c6c009143d 0x245b5460b8012) (w 0x181e0048606931f 0x209a4d4c009166d 0x2401f48278012 0x22660048898807f))) (q (q (w 0x1d201ec0090079 0x2401d40758012 0x1c600480708077 0x1ca4dec0091379) (w 0x245aa40738012 0x282e0048a0a93df 0x2fd250fc0091799 0x245e24ac58012)) (q (w 0x15fe004857e966f 0x261a004c0090f3d 0x183c537479f84b2 0x1a844d18a9a94df) (w 0x2dae2b0881a96ab 0x161c1e9819d007d 0x8c2b74b898b12 0x8ac4b54bc5804a)))) (q (q (q (w 0x2f363698a0d024e 0x13b417185b90e35 0x20643c1881f09de 0x2a862f88aa08b73) (w 0x15aa5fac4950a6d 0x30063e487631036 0x1b1c36183291319 0x263419386c49823)) (q (w 0x304660885231352 0x12a2634c10b01e9 0x47403044a7894e 0x15843cd44a988ae) (w 0x17b4188870698ef 0x3112188c6b30d6e 0x262430345ed8452 0x26262af85c7043a))) (q (q (w 0x16f2622c1f10ba9 0xb3c3534c918bb6 0x5dc54688148d4f 0x32fe13a867a951b) (w 0x100a660c73f0319 0xa9a1f3c40107ce 0xee2661c56b0d0e 0x142c3594cc5873a)) (q (w 0x2a462f38a90998f 0xbf2664c5e10ad1 0x6ec1594ccb81e2 0x8141b44ccd8572) (w 0x334621384fc999f 0x197a669c61315fd 0x1ad266ac46108de 0x18ac3694cd7860e))))))) (q (q (q (q (q (q (w 0x12cc4cf4cd98676 0x336e1638b40933f 0x33764b98979103d 0x1aaa3cfc2550f3d) (w 0x145435b4cdf85a2 0x1c22671c31b19c3 0xdaa287c5110a1e 0x17dc3614ce58206)) (q (w 0xf8e1cf83e299cf 0x2dfe3098b7f1575 0x1a82674c5eb0e0d 0xcf436a4ceb8586) (w 0x2b9657286d299db 0x18ac36982331689 0x33be34d86c28467 0x54e2a581530ad1))) (q (q (w 0x97a678c5a30805 0x33ce1b583710452 0xac267ac0150155 0x12ac26c4cf78322) (w 0x33ee0f885d099f3 0x1ad2513ca2707f9 0xc344214cfd861a 0x33fe19286c69087)) (q (w 0x91a50fc011143d 0x65c4a242478112 0x444134d0191aa 0x340e044800f0026) (w 0x192c4dd82470b15 0x1d1c68149bb8112 0x3c00988028e8f 0xad2682c0890022)))) (q (q (q (w 0x3c12386a30afe 0x1a44346864b1376 0x26ee044836106c6 0x4400780130f71) (w 0x155c3bc4d078112 0xf8e23b83e28ef3 0x306a5ffc24117fd 0x157c62241ff83fe)) (q (w 0x2a8e2ad8aa29837 0x17ba32ec0370cb9 0x153455545ef810a 0x2e8e15e8ba29557) (w 0x324241bc2bd106d 0x214c5d94c458a8e 0x30561608c149767 0x27da5d5c0351755))) (q (q (w 0x8c01449f7806e 0x2ebe15e8bae8053 0x193e327807b0ca1 0x220a328c5e51511) (w 0x176c45f48838b5e 0x11e0d18046917f 0x134a50fc089143d 0x92450f4a89817e)) (q (w 0x179c15e89e89923 0x241c49688cb062e 0x342609e89ac93d3 0x1a3c26986db17e6) (w 0xee2685c6df0112 0xffe1ff8401089a 0x2002686c2d10561 0x2240088013001e))))) (q (q (q (q (w 0x34464fd88149a1f 0x248c689c5a307f5 0x1f4446b83a7075e 0x244c4808281106e) (w 0x25542ed835106b6 0x191c31e8475129e 0x92c1b189ad1a1e 0x24c424d86df0db6)) (q (w 0x251c2a288ed1a16 0x2fca68ac0890d36 0x92c3294d1787aa 0x346e16b83829a33) (w 0x1b6a68ec6490db9 0xd8468e4d1f8c8e 0xbfc0b281a09a43 0x7bc3034d23859e))) (q (q (w 0x349604486910d1a 0x2b5a693c1950561 0x15142b34ad79816 0x224007857e9817) (w 0x1b7c68486da9a53 0x26c0794d2b8112 0x34be2f3890e9a5b 0x141427e811101e5)) (q (w 0x2312699c68f1a63 0x2abc3594d3582ee 0x34e61ec8bf29a6f 0x229269dc4490855) (w 0x34f6125863d06c6 0x34fe1d783c30e41 0x1c826a0c2d718e9 0x239447383c30bc2)))) (q (q (q (w 0x350e30786390c66 0x35046a2c4db11bd 0x21fe2a3887e9a8f 0x352617b82df11b5) (w 0x1a44346819b02d1 0x8dc23487ec9a97 0x1e0c36a86d109da 0xb443564d4d93c6)) (q (w 0x1a0424a8d449a9f 0x16446a74d518476 0x335c52e8c3e9aa7 0x17642e888e69aab) (w 0x20a44fa86b3152a 0x1a3419a82430daa 0xe026abc69b11da 0x19ec46e8d598d46))) (q (q (w 0x174446d823913fe 0x239c18088e91a4a 0x2a5464585d90bce 0x23b4285868d0d66) (w 0x26fc69b4d5b8d36 0x236c2ec82e301ba 0x21cc3468d250b9e 0x1a6c476850b107a)) (q (w 0x164463882fe85c7 0x16e447488e511b6 0xb8c47386130c42 0x1014068812b12d6) (w 0x1b4427684ef08d2 0x20644f187830daa 0x1a342858d571ab6 0x23b445188730d22)))))) (q (q (q (q (q (w 0x1622171c2230d36 0x23942c88469833e 0x1b4455c862111d2 0x1a3454a881913c6) (w 0x21522dcc69b11da 0x8ec1c08387022a 0x237416582b10482 0x236c348868d187e)) (q (w 0x19ea638c0891a4a 0x23a446e826d1ab2 0x291c4ff85d90602 0x20a44fa86b30d6e) (w 0x239c69288db18e2 0x1a6c4768d570b72 0x21540f180608b73 0x355e044868d021e))) (q (q (w 0xe040a6826500c1 0x356604482d70706 0xc1c2ec8c2d05d1 0x356446e8cd70672) (w 0x23b43468d2511b6 0x107c6ab80d10d36 0x16e428384ff09fa 0x1b6c47782e311c6)) (q (w 0x1db44fa868f0936 0x26240394d579052 0x107c07480f100c2 0x23726acc089084e) (w 0x356446d8cd7069a 0x355c12185d10bb2 0x1a44346882913ea 0x13fc27e869b11da)))) (q (q (q (w 0xb8c47185b90a0e 0x1a3c24d86db11de 0x1b5419a8c709aaf 0x31c636d88ef1aae) (w 0x23a447285910b11 0x1f7c4d986130c42 0xcd412386d51052 0x355e34d88ed0d1a)) (q (w 0x170c18081d51a91 0x1c6c4fa87df153a 0x151c348882b1052 0x352634d88ed0bc2) (w 0xe7c11d8b5f0855 0x23942c885870b12 0x1b4455c862111d2 0x31c44738d571a92))) (q (q (w 0x16e428384fd080a 0x1a3c34682e311c6 0x1ec36d88ef0936 0x23744308cbe85c7) (w 0xc6417b80e91186 0x13fc38488db101e 0x144c28a830105ba 0x20843598a9d0a0e)) (q (w 0x1f843f187c90e36 0x23943108caf1366 0x1a3c3468d510b12 0x238c24d883d0d22) (w 0x228c297896b0a4e 0x23bc171852d10e6 0x17842a382230db6 0x101434d88ed11ce))))) (q (q (q (q (w 0x188439045b98112 0x237c47283af0786 0x23bc2dc859d0b22 0x23b447385e10db6) (w 0x80c33245b98d36 0x144c28a84850e12 0x1fcc61786b3153a 0x1f8c3ef87c91042)) (q (w 0x23a430989b30fc2 0x25ac41e84050b72 0x88c29787130f3a 0xb8c29688a310e6) (w 0x239c2f086db11de 0x772101c69b11da 0x16fc369815b05c2 0x18846a988e485c7))) (q (q (w 0x1b6c477861311d2 0x1b5409784ce8b73 0x16e4473412f8a5e 0x1d40f28060901f) (w 0x80c4528421082e 0x3bc07480f105ee 0x2a7418082dd11b6 0x1f843f1871b1042)) (q (w 0x1a4436989b3066a 0x16bc36d88ef0936 0x13f420284ff0a8e 0x1a6c476850b11c6) (w 0x203c04485070d1e 0x7dc03042038b5e 0x146c28b82e305bb 0x238c4b584fd0e9a)))) (q (q (q (w 0x149c2978405045e 0x1b4c4d985bf0a5a 0x20843f185b90da2 0x1a3c1018a951a6e) (w 0x23bc24d88a310e6 0x23b42f085470db6 0x772101c0890d36 0xb7c0fe87070e96)) (q (w 0x170c4d9823102b6 0x145447184fd080a 0x2a7428385130a16 0x1c6c4fa87df0d66) (w 0x1784101882b1052 0x228c41e868f0a8e 0x7f634d88ed0936 0x266a101c15b03bd))) (q (q (w 0x86c17b42e38f92 0x35642e8824b15b2 0x229403087bf03da 0x1a34212841f084e) (w 0x3c407480ef0d22 0x7f447045b98112 0x170e61788df1456 0x203e34687e10f92)) (q (w 0x141c28584fd11c5 0x218634d88ed0d1e 0x2a5441089970b85 0x203c4d9840510c2) (w 0x1a6c476868d0c26 0x203e36d88ee8b87 0x57440745c38b86 0x23b42e1880f91ca)))))))) (q (q (q (q (q (q (q (w 0x344c46145c38d36 0xfec1d38a909337 0x195423c847510c2 0x151c346858b0492) (w 0x193c2cb869b11da 0x2d7e2d785c30cb6 0x43c28b82dd03b9 0xbdc17f84fd0e9a)) (q (w 0x14b446d88e312d6 0x10140ad82e10a4e 0x26dc36986d1025e 0x1eb43f189e31366) (w 0x34dc40f88211032 0x21cc348868f152a 0x183c2f085471146 0x126c34d88ed0b86))) (q (q (w 0x111429b412f8112 0x4bc28388610856 0x195411182450496 0x2d7c1de847b07a6) (w 0x196c3278d3911c2 0x4be47785af0b86 0x218416ec4051365 0x30bc3e28a910fba)) (q (w 0x23b409788df075e 0x170c30785470d36 0x13fc09d88a4825f 0x142c43088e308f2) (w 0x1a6c476868f0a0e 0x26ec68c42e18496 0x6941d3899a9377 0x28245a28a910cc2)))) (q (q (q (w 0x11ec23a864b11ca 0x1fdc61788df1376 0x207c41087c90faa 0x4bc36f82e1152a) (w 0x23b42f085470b5e 0x170c307865b0d36 0x170e5708a94825f 0x266e3cd88290db1)) (q (w 0x29fc4ddc0b50f7d 0x4bc474859107ba 0x32fe1d7872096bf 0x1a0433c82670c15) (w 0x125429b859d0112 0x23943108cbf11be 0x134426983bd16be 0x16bc34781fd11c2))) (q (q (w 0x23bc34d88ed0bc2 0x2bfa133c12f11d2 0xbdc40c88db13c6 0x141c305821f152a) (w 0x350429b868311ba 0x23b4348859d092a 0x23a447785af0d36 0x23825afc089025e)) (q (w 0x32fc1de83c309a2 0x18ec4728b5f11be 0x183c11f82450496 0x23b42f0868f04ce) (w 0x99e09788e90d36 0x1a345348a891149 0x23a42c882670d1e 0x149c2e14b5f825e))))) (q (q (q (q (w 0x26bc54a4d138a16 0x13fc20285071366 0x335a4d7c68f0a0a 0x236c6a4caff14ba) (w 0x344c47189af01de 0x350c30788dd114a 0x2d7c47081fd1a8e 0x23bc34d88ed0bc2)) (q (w 0x4bc47483af04ce 0x218435941fd91be 0x1f7441089b3080a 0x18842b387c5132e) (w 0x237c1d781fd11ca 0x1a6c47685e10a8e 0x16746a741fd91de 0x4bc47481fd04cf))) (q (q (w 0x1b6c69e86de83fb 0x4be09788e903fa 0x23a20fec20d04ed 0x239447789af82ba) (w 0x2d7e32286490c6a 0x2292689c7f70cc1 0x239c5af864718c2 0x34f634d88ed025e)) (q (w 0x14ea6a1c2e115c5 0x229457185070292 0x23bc0ae88e50c86 0x2d7c30785e71a7a) (w 0x1a6c476812f11ce 0x3b4598807095c7 0x238c27f84270272 0x1a3c283850b10c2)))) (q (q (q (w 0x4bc473869b11da 0x230c1678b409a7b 0x1acc41087f71576 0x23942f386911a7a) (w 0x350c34d88ed02ba 0x5744728643114a 0x239c5af860f0bce 0x23b457188dd025e)) (q (w 0x27044524ae38d36 0x2d7c57188ef0c8e 0x1a6c476812f11ce 0x1a6c40788ec95c7) (w 0x2c54473480f95c6 0x298269ec80f025e 0x34f447783350bce 0x14da530c69b11da))) (q (q (w 0x16242cb8d3d811a 0x107c27f813b048e 0x142c43088e3084a 0x1a3c3468a610a0e) (w 0x4bc473869b11da 0x29864078ae30cb6 0x14ec63881491149 0x28ac4708d5511ba)) (q (w 0x13fc2dc88db1a7a 0x21844718425083e 0x1a3c34685070a16 0x179c32d812f11ce) (w 0x298437088ef101e 0x350e34d88ed15c6 0x53442a82110661 0x67c42c83870702)))))) (q (q (q (q (q (w 0x23741658cdb0562 0x239c348868d1aaa 0x236c407865b025e 0x298437088ef0bce) (w 0x22434d88ed15c6 0x229405880709a8f 0x134c5f983df07ba 0x351c4f78d250d1e)) (q (w 0x2b8c09788e7101e 0x224348868d14c2 0x3ac0a3813e8163 0x133c4528071015a) (w 0x161c1de83d707a6 0x126c26d88df0b2e 0x34944f780b111c2 0x1acc40f87ad1a8e))) (q (q (w 0x2b8c4078a611a86 0x4bc47386910d1a 0x22434d88ed0bce 0xec44bb8b168163) (w 0xcd426388dd0da6 0x27c09f80a1150a 0x21cc348868f01da 0x1fdc40f87a71146)) (q (w 0x1acc40c89e31042 0x51c34d88ed0bce 0xfdc29f413f9186 0x183402d80ab018e) (w 0x5942eb85d1083e 0x239c58e813f007e 0x16241f4865b025e 0xf5c452814707a6)))) (q (q (q (w 0x239434685970b0e 0x2dc34d88ed02ba 0x165c2c383d7114a 0x23b40ae88e50d1a) (w 0x1a342c4819f0d36 0x23b40ae88e50b2e 0x1a3c2e6413f8d36 0x2a1446e45cd8d22)) (q (w 0xcd42e688db0672 0x2d7c32186d3114a 0x2394471813f0c1e 0x574293852d0a5e) (w 0x126c09788e70d22 0x179c359881913c6 0x4fe058869b11da 0x2c544728b0f0db5))) (q (q (w 0x239c265813f11de 0x207c3ea80b1025e 0x1a6c47685e70d66 0x173623f865e827f) (w 0x4fe26d813f11bd 0xb8636d82e10dbd 0x2d7c45281350a75 0x1a3c28384ff084a)) (q (w 0x142c471812f11ce 0x203e430869b11da 0xa1c14482e30dd5 0x314417387170d0e) (w 0x207c40c89e30ed6 0x21cc66b8339060e 0x236c06888a3107a 0x16e4058852f0a5a))))) (q (q (q (q (w 0x239c430868f09fe 0x141c28588e3025e 0x179c09f82e111de 0x2372058c69b11da) (w 0x4fc28380b11876 0x109420f8d3c8163 0x141c285886111c6 0x4bc473869b11da)) (q (w 0x22640f68d4a827f 0x2e41ef83dd0afe 0x5ac2698bf3016a 0x1acc40f87c917be) (w 0x179c09788e70d1e 0x2c4470869b11da 0x237c09f82e18112 0x238432d868d1456))) (q (q (w 0x342c477413f8162 0x23b4171c8e502ba 0x4fc05888e10d36 0x203c17088de827f) (w 0x4fc05888e11a72 0x23b405888e105c6 0xf8c43040b18d36 0x265c4108bf30d66)) (q (w 0x151434d88ed0ace 0x4fe47288df075e 0x18cc170c0b91149 0x2fcc1f185cf16be) (w 0x23b4347868d09a6 0x239c05888e90d36 0x4fe09f85d9025e 0x26ea171c68f1511)))) (q (q (q (w 0x239c17188a503da 0xb8e34784d3025e 0x146c27f810b13e1 0xf442fc84290d1e) (w 0x263c2eb8bf307aa 0x239c34686350ba2 0x22405888e9025e 0x218628d84fe901f)) (q (w 0xf541e882e3101d 0x2fcc1ea82e117e6 0x4fe347813f09a6 0x4fe09f84db11c1) (w 0x2d7c31981471149 0x14fc08b898f0cf2 0x237c2ce84950a6e 0x239c34d88ed027e))) (q (q (w 0x22405888e9025e 0x125463f88a4827f 0x136c46f8c7107ae 0x4bc47383ed0c5e) (w 0x2c4474813f0b22 0x22640cd88a485c3 0x1a3c26980b50172 0xfb41ee8a690b12)) (q (w 0x4fc317868d0b22 0x2c4474812f11ce 0xb8617082e391c2 0x46c17c813d013d) (w 0x1842dc84ff0012 0x2ffc21488a500e2 0x11141208165041a 0x173c2e8867b073e))))))) (q (q (q (q (q (q (w 0x18bc2c486910d1e 0x239c1f684730d1a 0x23a409f8591025e 0x263a04fc0890162) (w 0x23a409788e70a36 0x1efa2dcc0890162 0x38c07388a514fe 0xe7c21485b909fe)) (q (w 0x16441f684730d1e 0x23a42fc898f027e 0x22409788e70162 0x238c29382e281cf) (w 0x2ffc45280e10a0a 0x263c07389b50482 0x1a3c239809f0bf6 0x16241f6863111de))) (q (q (w 0x164409788e70c5e 0x1a3405888e9027e 0x14fa04fc08905c2 0x38c43040e7828a) (w 0x19e4073898e85c3 0x4fc3178591013e 0x2c4474812f11ce 0x351447040e78112)) (q (w 0x39c4528a6907ae 0xfb404f86810476 0x4bc473862f0b12 0x2c4474813f0b22) (w 0x262c364409f8d1a 0x19e413984931352 0x237a058c0890cf6 0x137447040e789c2)))) (q (q (q (w 0x4fe1398388825f 0x1a0a171c04507f9 0x137c47045b98b42 0x203e4fa8a508f7f) (w 0x202a3dfc7bf11bd 0x12d42b5480f901e 0x26ee31088e692ef 0x27c634880e905f9)) (q (w 0x34b2515c13b09fd 0x19343704a518272 0x27362cd89cc8dc3 0x182530c5990b11) (w 0xb86044841f05c2 0x108e00c842303e9 0x10a2430c68f10c1 0x1eca534c477073e))) (q (q (w 0x224008800f0026 0x13f40888a508f67 0x11e4255850519f2 0x162c684858895c7) (w 0x308a58ec089056a 0x14025afc0890026 0xbbc0308869083e 0x308e0448329064e)) (q (w 0x31c604485fd0ba1 0x14ec29f844f0119 0x1c241418ba2889f 0x4c6104ba38dce) (w 0x151c6644c218112 0xa0415f89649993 0x4401f858c92cb 0x22450f800f0026))))) (q (q (q (q (w 0x18e41eb858c9a13 0x82c1514d2d8b26 0x212a69ec1791386 0x2242fe484b8112) (w 0x215604488548bfb 0x26b2030c08900c1 0x22443449ad8112 0x262e044898a90d3)) (q (w 0x182a4c6c0891319 0x2244c7460b8112 0x181e0448606931f 0x2ce24d4c0891351) (w 0x2240094b398112 0x3e044800e8027 0x26f2008c0890021 0x2244f749bd8112))) (q (q (w 0x282e0448a0a93df 0x2cda562c0891589 0x2242bf4b378112 0x2604480088aff) (w 0x304236bc0890dad 0x2242544c118112 0x22604489888953 0x262635089e515fd)) (q (w 0x333a6a1c6130ee9 0x28343f6420b8416 0xd1415847ed8da6 0x2a742f08af6999f) (w 0x101c4c34d458a8e 0xca419380609a8f 0xc8c19080608653 0x1a845f282e49a97)))) (q (q (q (w 0x1bd45764be58672 0x355e34786c29aa3 0x426a8cd511055 0x2bb44704d5983da) (w 0x25ac28783109ab7 0x1b54506852b0e26 0x314440589f5061e 0xc42287c80913c6)) (q (w 0xd0418788650e26 0xc3c30e8412861f 0x27d44f18c510a1e 0x1502187c80b1012) (w 0x12345c143118a0e 0x20542a289fa8827 0x21962ed892a8a1f 0x27ee49686171251))) (q (q (w 0x1a9a370c3610dc1 0xc9c5b446a78b46 0x2f340818c3296d3 0xdac4b98a93040a) (w 0x1df440f882b18fa 0x107c0304205862e 0x2f3627f84fd01d2 0x31b2619c1970569)) (q (w 0x59c0f94c6d8c4e 0x9e20b3c5d30b9e 0x53c06441f38476 0x19f26aec2d318fb) (w 0x3326afc63504d6 0x11cc1f04d61810e 0x156c2ac803a88e7 0x11f422683a49ac7)))))) (q (q (q (q (q (w 0x17746894415882a 0x15f434984d89a27 0x20126b2cd091a06 0x359e009800f0022) (w 0x156c008864b1709 0x3c01f4d69833a 0x2d0a6b5c3dd07be 0x1ccc3854d6d84b6)) (q (w 0x19143218d288e67 0x35ae0088d6a9adf 0x35c62ed88bb0ad1 0x35ce00780130ff9) (w 0x336a6bac23d0cfd 0x262c3644d77963a 0x35ee1a282f89af3 0x35aa6bec3dd0b1d))) (q (q (w 0x35ae1ef834f069a 0x35926bfcc910b15 0xf7c59c835706b2 0x31e04380c69673) (w 0x257a6b2c0b7056d 0xada6c0c59b07a6 0xd8c0094d83832a 0xc345b14d8586c2)) (q (w 0x362631f86dc9b0f 0xade05d82c9056d 0x1b7c36d83631359 0x1c26c5c0bb09ae) (w 0x1ba41734d8d851e 0x22da374c30d19fa 0x22ea6c7c80b1442 0x2ea26c8c8b70bb6)))) (q (q (q (w 0x3644e54ba98586 0x364e14487fa9397 0x283e15f8a0f12e9 0x365631986351a51) (w 0x9a46cbc34d070d 0x2b5e2a68ad69b33 0x15d26b9c0111ae5 0x3342311c18b0c46)) (q (w 0x27843504cd18962 0xaf40d649e1968a 0x46417e41ad82ee 0x1de43dc4d9b81d2) (w 0x1bf637e86170c26 0x1ee64968a9b1255 0x641dc844d0a6d 0x36762a38c149537))) (q (q (w 0x252c469895311d2 0x250c1e1891e9b3f 0x368e2ad86989b43 0x23644488c1511dd) (w 0x25326d2c95d12b6 0x268c4444c1d983a 0x32bc52088829347 0x29064a6894512b2)) (q (w 0x220c473817711a1 0x36a65908da78ad6 0x15d26d5c49b1259 0x44c0554dad8a9a) (w 0x237a065c0cb019a 0x239447088e714a6 0x293e1408a4e8227 0x23f26d7ca211b51))))) (q (q (q (q (w 0xd840084db182ba 0x4ec2804db386c6 0x2906520895a9b6b 0x17426dbc04711d5) (w 0x2452121c24b0486 0x241a6dcc8d919d6 0x242a6ddc8cb19d6 0x233c4a18941117e)) (q (w 0x25744d18db8917f 0x36f617785029347 0x21dc4a785db12a9 0x37061ab80109b7f) (w 0x370e1ae835f0021 0xeda6e2c1eb02d1 0xeea1f9c3f30732 0x25721fcc3f9089a))) (q (q (w 0x138448e444d9112 0x371e26e89309113 0x1ad26e4c15d12a5 0x26444aa4dcb90ee) (w 0x12cc0394991929e 0x2a6c54584fd0962 0x373e0878a509b9b 0x374649984dd12b5)) (q (w 0x4c00788310771 0x12c425980749063 0x14026eac4fd1ba7 0x36d45458dd51062) (w 0x20c654d8dcd1516 0x373626e84e1122d 0x24943e289c714a5 0x255c22689331292)))) (q (q (q (w 0xd5c4184dd592a2 0x376626e8d669baf 0x12c42558dd30ffe 0x36d4545899f09fa) (w 0x12c427e4ddb9516 0x376c545859d076e 0x377654d88311bae 0xedc4008bc30ff9)) (q (w 0x2a2c4cf84fd0962 0x6a5e1c35b1bb6 0x37745e14ddb801e 0x2a6e6eb88311536) (w 0x1b0c364868f1b79 0x20c654588311536 0x251a54dc317175d 0x242a5d7c94f0c42))) (q (w 0x26ec4724bc38c42 0x34d669a88da9377 0x36f64868caf1215 0x2b0a420c9d71081) (w 0x294c48749d78502 0x2b0e48389051216 0x375e4a885dd12ad 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1103502317913997466),(5,869299193029902486),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,127006546550953),(19,2194800032385321308686015562851482927395126465505192361988),(20,20855925909872747059740678),(21,886454532439454422123831173156),(22,14093884489945752018975),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,17717329929),(35,1080933733517140009),(43,15089778950057228369924),(44,1751954682080706564),(48,13691617436),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,131954281685163),(67,13423149193),(68,4807512969243795248667651682418851),(69,1400997),(70,1080978823360118984),(72,594269556538370445468379701408),(75,1269909),(78,837767947586076827),(79,16712114228),(83,841882645990182238463346311186),(85,10470203538),(87,1080956278068961333),(88,9335137999664952705217),(98,828750303037915272),(99,900812295189479572),(101,101165137281160),(106,8892402629995650359469),(115,13422764084),(128,11806208975238511067165),(137,108207494967681382668443700),(147,210015244001311),(148,38388006868658302893932597),(151,14362288180),(153,125731753507048062728749078),(159,8892199941622528843936),(160,158331889238044),(161,1297071879269629980),(169,195720317820963),(174,69827377897575),(179,71939794188730202393526444),(182,117659019452456),(189,10773132750418941878306),(191,11476992165),(192,11275640994),(193,11544076450),(194,11544101029),(198,1324083581899038754),(199,1324114368627269666),(208,1035923583082487970),(211,14429986964),(214,10920765254751643549704),(215,1342130966160039973),(249,1080961228892078247),(252,1342104578082299938),(254,864788446912536744),(255,1342132618984276011),(257,10994736877532027912235),(258,69787045954232404243156014271750520836),(261,11806407135271785529389),(263,1071985919098699949),(265,71032730817084561135534275),(275,11806208974138999431207),(278,1342104577746755623),(281,1720571878760570927),(289,1062978719843868847),(291,113262516822174),(299,13909115278344526905364),(302,11215908654132681343016),(303,11216124826914795126824),(304,6166585413865649138679527527186440),(307,16712081609),(315,864788446912544936),(316,1080961229026328744),(317,1080969475564880044),(318,1080969475564880040),(325,14499402079304820211730),(347,118210453553318),(366,1630414673927848043),(368,8670956118424228823199),(369,936859236700815529),(391,7646782895129759473395760938139652),(392,13959954525),(404,139101912670395),(406,1878059875398467634),(415,202318529044497),(417,193137991266184144307630505990),(458,1558297154291458074),(459,126034132625999394608021571),(464,8634067138824441004186),(470,229253677752355),(474,128106796474565),(475,13423386818),(476,13691822274),(477,13691846853),(484,12027664488512367419458),(485,6369414459848860486064506487029797),(486,12027736550504854519879),(496,963883583378350274),(497,126457461932231),(498,1035945575865450695),(499,70126184003807081819349128),(501,208915598319661),(502,1085496718383702214),(505,15637995717),(506,139104395829441),(508,15638077637),(511,1044945627757691016),(521,132505916793025),(522,71939425141261487572566211),(529,7637866384454172639403),(540,7707625167041441959623966649876484),(545,8892389116999288766630),(547,128656686538949),(550,13135225833340722462788),(551,131955221397664),(561,210015244394575),(564,1071984270166999215),(566,136905574113481),(569,963885232645791938),(578,1513254010252525640),(587,14832672962),(591,1769960285570908164),(592,1720444883556851791),(595,14647124667723489001476),(596,130306960498860),(606,195718640074773),(628,106115221323912),(647,31132865413871204544430121),(664,299610204816043113297922359302),(680,1612349146650714147),(703,927837191354376338),(726,14056842373115293614154),(732,8892393607402762928297),(733,1612350796187099174),(737,4686036005155968368732),(742,1657439569421647980),(758,1720444884227596335),(759,14462675240287337824262),(766,139104127639708),(770,138554573168874),(771,71939757254703061325463722),(773,130307833176236),(785,13208350698567593484329),(792,17114734827),(807,1144046262788374758),(808,195720250826797),(814,14462675234789779685392),(837,237501088940082),(851,136905573867689),(875,139104597401793),(880,17114652847),(881,14351864145614343290884),(882,195720318304329),(883,14499438098204019703812),(884,37782916638932699019886618),(885,14647012050793696116740),(886,14942159955973048942596),(887,14794631044877875544068),(888,15089787958356128956422),(889,544994935116857380),(890,3449209),(891,19932323896),(892,3514709),(893,3547457),(894,7158066364011812626543),(897,3252489),(898,3318025),(899,14315015698961427202052),(900,14499483139698522718212),(901,14610163604140780027908),(902,14794640053176776130566),(903,14942204997467551956996),(904,127243058445614023782727747),(905,14351918195407746891782),(906,234990830374753901008222099142598959545283729936220166),(907,14610172612439680614406),(908,233103042428978),(909,231453774987314),(910,235235811468354868127023104006),(911,3252501),(912,495455339551440964),(913,3219739),(916,235302065684530),(921,10810134324956612395012),(922,231452701007907),(923,3350821),(924,3186983),(926,3252519),(930,3449129),(931,71939646596776409353797790),(932,3547433),(933,3186987),(934,3219755),(936,17614096474918247351157474233877225490),(942,3514711),(944,14429986952),(945,3449141),(947,3547445),(949,3383611),(950,3416379),(953,3547451),(954,196271349284926),(955,106663500726277),(956,127008827916394),(960,8634062628077853696147),(961,3383643),(962,3514715),(963,3416411),(965,3252551),(967,3514697),(968,3187019),(969,3219787),(970,12212041833064035303428),(971,3318091),(973,229254751731762),(975,18776927656597554358921924727409786884),(978,3416405),(979,3449173),(981,4464364296557258113044),(982,3449175),(983,106663500726289),(985,927843789497942074),(986,873787397950283845),(988,13135162773048992120900),(991,117661166936116),(992,208915598811196),(993,900826588974825544),(995,139104597270716),(996,3449189),(997,187473309761572),(1000,486442641329258546),(1002,3449191),(1003,3481959),(1006,3383659),(1007,3416427),(1009,3481963),(1013,1053948976305422442),(1014,63473212942080005790860637184259653638),(1016,1139540461050355891),(1019,3481969),(1020,14698602694),(1021,227055728476210),(1022,1144020968852832382),(1023,1116999371088609400),(1024,1135013769598091388),(1025,873803891698974784),(1026,963876983758012502),(1027,139101174456474),(1030,563016481458847800),(1031,1697925786579247163),(1034,1387144423317872681),(1035,11363757331797856657449),(1037,11363640238757300838436),(1038,76171182144862937689981130),(1042,3137905),(1043,8781690634857503539346),(1048,8707912662465063198911),(1049,1711436583984963613),(1051,3984960626420970070057),(1052,107605761626473150496022564),(1053,7121298999746992775317),(1055,851282594758877330),(1056,1387210943570026501),(1057,37782916625420250870333460),(1059,1720444884026613847),(1061,1139541013624758459),(1063,8781713157805590323373),(1066,8781708649255677542556),(1068,72544330885527005354639528),(1070,50516668086735677387039559220268965924),(1072,134704872530074),(1074,1053959968133062742),(1076,139103053766828),(1078,15532644931812305838116),(1080,4169446090902021226537),(1082,1071984270166769859),(1083,131957099831405),(1085,195720318378052),(1087,195721459228740),(1089,1603407919570575428),(1092,128656283213930),(1094,109411956125732189210689610),(1096,1144042956669296749),(1098,1612358492768493606),(1100,968389381626019986),(1102,8892402627248079315142),(1104,3023205),(1106,113261375897652),(1115,1603343596931948585),(1117,13171484235866900537385),(1119,594281949503797045160649211972),(1199,1044962120431984809),(1200,14430126278),(1201,8560329705973257412771),(1202,4464553463685533098037),(1203,3121509),(1204,11363739320698083385380),(1205,14462598659850004201478),(1206,1582191371073917402547305542893572),(1207,68312389428000567644946627),(1208,127008023134409),(1209,1711436585125814325),(1210,1711436585461358645),(1211,195719647092772),(1212,15532721519394854182953),(1213,120960239001755),(1214,1541626551262151142884897198227460),(1215,12629004730225485405573400152579817476),(1216,1062978719374139562),(1217,4464621033075992297528),(1218,855786745484386458),(1219,1582216129875072045039775274549252),(1220,4686017990754640027704),(1221,139101912703165),(1222,139104396091548),(1223,132507057873052),(1224,107603696185707707914534980),(1225,1144006672784990245),(1226,1099007517198532786),(1227,3481957),(1228,486442641933279282),(1229,38387453497865138430525490),(1230,7121289991998116454554),(1231,120960977428627),(1232,32644797600272018900926505),(1233,628949710917549911278720327748),(1234,17114734799),(1235,139104597156043),(1236,16980353196),(1237,1630363545428901930),(1238,131404995747998),(1239,1080933737946734644),(1240,4612181473215237333045),(1241,1630371791967707210),(1242,1085496718316355754),(1243,1630365194897940522),(1244,1071985917487964323),(1245,1053968765165625396),(1246,8892402629447102578844),(1247,1769969080590188548),(1248,2089119),(1249,195720318345252),(1250,195719647010852),(1251,3383655),(1252,11363757331797856657444),(1253,15121510078609214046209153087049875460),(1254,8523413693780588830886),(1255,4685981958111276711986),(1256,229254751617060),(1257,16712106177),(1258,1387139475112869893),(1259,11584848046354197815322),(1260,231454446207044),(1261,209464213651524),(1262,195719982514212),(1263,132505916743840),(1264,544996034964029478),(1265,3383679),(1266,3137913),(1267,207266465562686),(1268,4868308201247853055022547970990130),(1269,169881123717156),(1270,31132348864501445294366740),(1271,71939757254703061325463715),(1272,9039890987802718191773),(1273,33249260510082084213694514),(1274,3416445),(1275,2089303612203088261587729672962052),(1276,1121530463137570985),(1277,8855473100951147896918),(1278,3481897),(1279,1711436584052072507),(1280,1085498367919382704),(1281,106115422945430),(1282,8892199942722040438944),(1283,1720444884227965007),(1284,1603350194404778020),(1285,72846562340430663319314588),(1286,210015244378174),(1287,563016481458626613),(1288,27649843256),(1289,25703686200),(1290,1603343594918682665),(1291,16712007891),(1292,127008023060630),(1293,136905574195401),(1294,4686017992406457630776),(1295,113261375971486),(1296,3416421),(1297,572023680512278584),(1298,3416373),(1299,886427939687426135477235540066),(1300,136905574195431),(1301,990912328639176863),(1302,17114652879),(1303,8892375593004656287920),(1304,1071984270166999209),(1305,1612358493171146790),(1306,196819494158374),(1307,196819964190790),(1308,1612358493171146822),(1309,14056689230934203318292),(1310,23891599365),(1311,37782326334113491792052260),(1312,628949711434247930611394707518),(1313,1720444883556876367),(1314,544992184458739750),(1315,208915598811228),(1316,23892639749),(1317,14698602646),(1318,71939794188723605458084010),(1319,11585118262331840045082),(1320,102265051635863),(1321,13208377722364716834889),(1322,8707854108522142318788),(1323,1612380483202375750),(1324,2941285),(1325,13171245515396144726036),(1326,3137917),(1327,210564866211932),(1328,9187550532427431878822),(1329,32341459169572859542913065),(1330,1071985919501590726),(1331,1720444884228071486),(1332,119860459299015),(1333,128651249950725),(1334,1040432680939053206),(1335,1040455772024987687),(1336,118211393167510),(1337,14429962424),(1338,828760199313776790),(1339,210022760964190),(1340,2089153),(1341,1139544860841746589),(1342,8892375605649106927791),(1343,1085495069048692899),(1344,1896077572711030825),(1345,869299193633906854),(1346,12953469087),(1347,8560329682882036834440),(1348,14430126239),(1349,1663173),(1350,3984938108422833217577),(1351,470968576149796767899684002923542193684484),(1352,563012082405703748),(1353,1711436584052072501),(1354,208915598762076),(1355,1711436585058705461),(1356,7343049350197241128486661276581930),(1357,37783101313542318113333289),(1358,208915598762044),(1359,23891632205),(1360,1603350193397932105),(1361,1071983718196175011),(1362,1607853793696514108),(1363,16711614643),(1364,196271215042620),(1365,1612358492768493638),(1366,131954818097264),(1367,209463542431794),(1368,127558852591779),(1369,1071983720075411619),(1370,1121494175092883606),(1371,8080624266071344644251),(1372,1720444884228071518),(1373,13577312605488510672937),(1374,89464679908407982143356936),(1375,1603338096756564009),(1376,11363464596172608708628),(1377,886437612163975308768954900544),(1378,8523364145386782777502),(1379,107605761581434954997710884),(1380,29621376075439943899824169),(1381,3137895),(1382,2040052),(1383,2072825),(1384,195728975347780),(1385,1603340847884443689),(1386,104466222637226),(1387,4169446102448839639090),(1388,8818561578617231671459),(1389,15975132595802635272200),(1390,563016480049299512),(1391,563016481123303480),(1392,209465488818270),(1393,8818530073762952954042),(1394,4686036005154961473596),(1395,5152326321881675633144491138433198),(1396,563012083210747952),(1397,1053937981860438183),(1398,206716306726965),(1399,1711436584052023349),(1400,1121502422839460000),(1401,230905831194684),(1402,1603350194404778052),(1403,14056914439506498437162),(1404,195726291075170),(1405,1711436585461702748),(1406,1135017070213529724),(1407,1720444884026400827),(1408,8855310942778535420013),(1409,8781695141208057520291),(1410,17114734823),(1411,210019539738734),(1412,1062978719843696751),(1413,1603350194404778057),(1414,1657393389933281360),(1415,196828621234246),(1416,96718234826099056733134880),(1417,134155586912443),(1418,17114685671),(1419,13577312604387119996969),(1420,1148520721263411350),(1421,1387141124380196893),(1422,70126220951329077441478822),(1423,272377942098592433878585532469),(1424,15705358435),(1425,17114710203),(1426,9408924972659376513193),(1427,140203907309743),(1428,118211594412191),(1429,16712106041),(1430,16980582632),(1431,8633941019887496151101),(1432,127006345027734),(1433,13577366650333441122384),(1434,112712828297402),(1435,1139544861915447452),(1436,8523364145387923792022),(1437,1720444882482872351),(1438,16711753897),(1439,136904768422067),(1440,1040435979876712617),(1441,4612194985665668546608),(1442,196819964190758),(1443,1085498365570457769),(1444,136902688047273),(1445,905331286368460871),(1446,7010609527555859161245),(1447,8670825501939333480611),(1448,1044949476249731241),(1449,486447589735604274),(1450,544997684500004920),(1451,1541633978902386855166546592972804),(1452,8670825501939333480623),(1453,869299194305052829),(1454,136905372475561),(1455,7600842277073078861864),(1456,136904768495785),(1457,1711436585461702716),(1458,11363613216609780801565),(1459,8781690628811129479370),(1460,9335110951675620638893),(1461,11363685296194319745077),(1462,7121298999747529646235),(1463,15532428756830967447588),(1464,71637525772793750729613466),(1465,905324691513933972),(1466,8781708645408662216902),(1467,1044949476249747625),(1468,13577312605488510902349),(1469,1085497268139319472),(1470,1139544862318485692),(1471,38387564223372722646269993),(1472,860257355937202232),(1473,14765654209),(1474,8781690634858913194150),(1475,1135019818925662364),(1476,8781695141208057782418),(1477,105564391546937),(1478,126458199302230),(1479,1747441190875791432),(1480,1878054926186668085),(1481,1855518784564404265),(1482,206716306628649),(1483,21103076649220553042591711637287256068),(1484,138551887888471),(1485,170849024859902946555495235588),(1486,12212086874558538317828),(1487,13577312605486631624745),(1488,732949363068074816991870132232),(1489,4382515672016318803437522207894360869488869380),(1490,1399617497595567998504921670402052),(1491,118210252177586),(1492,96718530190178667869995049),(1493,2089281327771039405301756061679620),(1494,1878054926790713394),(1495,9298212981914779746415),(1496,1761490),(1497,569483248557709473859642834972),(1498,206721072300153),(1499,4686017981958547005481),(1500,1603340845871177769),(1501,1751945887061426180),(1502,107605761513880960587153444),(1503,136352864600151),(1504,3137851),(1505,8486367034861287202880),(1506,23891640325),(1507,1603340845535633449),(1508,10921224623563372568612),(1509,230905831325756),(1510,8670960626972128403628),(1511,11363487114170745634845),(1512,1387141124581662749),(1513,231453775028274),(1514,1071986469458256035),(1515,231454378844210),(1516,128657222557782),(1517,8855491103255029473344),(1518,8486367034861421453376),(1519,195720318099492),(1520,16712007859),(1521,136905574121529),(1522,314473342382876910356147879978),(1523,11585253370320728318002),(1524,11585406543835483824178),(1525,10920972421984172711972),(1526,120960977616923),(1527,136355146301539),(1528,1333096279584350225),(1529,16443433158),(1530,16175038665),(1531,1040449725517078678),(1532,139652339056723),(1533,16980582593),(1534,2007255),(1535,102266125508775),(1536,15532464787827211018276),(1537,1080992561953103924),(1538,1080990362929848372),(1539,89464679908407982143356964),(1540,16711868609),(1541,195720318345284),(1542,16712106153),(1543,1794263),(1544,139104597450939),(1545,544968544220520489),(1546,544994935116832809),(1547,1711436585461260333),(1548,106115490054320),(1549,1062978718233223331),(1550,9150639029325103300719),(1551,4464598513424896770089),(1552,9150512897751291936888),(1553,9335110967618807767227),(1554,14697545780),(1555,1704129),(1556,1603350193733214249),(1557,16174883009),(1558,1071986469458690091),(1559,195720653922377),(1560,93090719515503320600297508),(1561,1040432680939102358),(1562,1333096279584350215),(1563,1071983720075411631),(1564,23575750731575332442341382),(1565,1802433),(1566,1053954476615459010),(1567,1720444882952659003),(1568,1053947873505157184),(1569,1711436585461309493),(1570,1630365194897940554),(1571,8781713157805590405295),(1572,17114341563),(1573,563016477834649641),(1574,1711436585125912645),(1575,1657439573716639852),(1576,1720444884227678255),(1577,1116998264529788969),(1578,1080995314088116392),(1579,138551887888505),(1580,1761478),(1581,15503909065),(1582,9334921800491271078058),(1583,202317723713553),(1584,17114341535),(1585,109964048670784),(1586,16980336833),(1587,12175256455500821782597),(1588,981873240057274514),(1589,14021128846211247677481),(1590,117572721930475793989894150),(1591,208922041884797),(1592,9335124487216131555484),(1593,1630372891680661546),(1594,136905372541112),(1595,1878060973500547109),(1596,7748194932568920649095976520384518),(1597,1121530463137497257),(1598,106115221340308),(1599,1704095),(1600,9408897926320587399322),(1601,71335294362929935181734050),(1602,13208364209366475989071),(1603,8670825501388973662362),(1604,792374714829109685930913316909),(1605,208915598630972),(1606,11363464596172608692259),(1607,235232183879171737600011665414),(1608,131405465313438),(1609,69520245192325589634400406),(1610,1878054926186618899),(1611,106115624304816),(1612,176480005750844),(1613,37782916652445147639250992),(1614,37783101322573157069398057),(1615,14429987003),(1616,1080969476504428716),(1617,1720444882751512638),(1618,172876403910419723494068121908872589918212),(1619,2089147),(1620,1085498367919587535),(1621,752167665137139768),(1622,8892402629997261094961),(1623,1720444883825385534),(1624,72542707243241762295095399),(1625,11363487114170745593876),(1626,1085498367583994025),(1627,1085498917742411936),(1628,14093884491596361850967),(1629,208915598417965),(1630,1062978720179380399),(1631,495455339551465542),(1632,1819479540909793314),(1633,107605761446326966176481300),(1634,15235383493),(1635,208915598770267),(1636,195721459228708),(1637,8080520683831013228691),(1638,1049443178728726678),(1639,869297544769192102),(1640,129207382008003),(1641,14093884491596361637947),(1642,1657386792527847503),(1643,1711436585125814331),(1644,1720444883556638767),(1645,1040437629546807465),(1646,563009331411722281),(1647,16712106216),(1648,208915598376989),(1649,208915598417949),(1650,96717496956336108619628573),(1651,1139544862318485724),(1652,117269973957713831009583108),(1653,206716306726953),(1654,1720444882952658975),(1655,139104932954332),(1656,9187415407943923081352),(1657,6491123774564741343056225133461536),(1658,10940022933),(1659,855785096216912035),(1660,120410953269398),(1661,8781713157805590405283),(1662,1711436585125765173),(1663,1139544860908855483),(1664,1116984524862701608),(1665,8781690634858308944030),(1666,927847088032825408),(1667,1035941175671111782),(1668,8781695141206715383966),(1669,17114767575),(1670,136901949800614),(1671,1135020367473262716),(1672,29621708139352918076047401),(1673,15680295474736330006576),(1674,1148554810620690556),(1675,134704604504265),(1676,8855513644349823500479),(1677,1121502422839558304),(1678,140203504681135),(1679,17114685647),(1680,17114685615),(1681,5050889501158213557731571614933146),(1682,9039976582034362949807),(1683,855785096216961193),(1684,113261375897751),(1685,17114390679),(1686,1085494517682479270),(1687,1080969472074686528),(1688,8080619771269689360530),(1689,9039890995499232379026),(1690,102265856147493),(1691,4612172461069388365874),(1692,134705678311625),(1693,1053963822665654466),(1694,107605761603952953134563373),(1695,495455339551580233),(1696,136905372541121),(1697,1607854893543809086),(1698,563010433741979690),(1699,145655974592827369775372087065332959723524),(1700,4686036005156035239995),(1701,112163139592379),(1702,4605276765550311644441555680910001317462802438),(1703,2040040),(1704,210564597424181),(1705,16712081639),(1706,4686036004055584088123),(1707,139104060408019),(1708,1058459173606678686),(1709,1693471115756355649),(1710,106114214707348),(1711,72846488553457668425375913),(1712,900821091819454614),(1713,127008827957394),(1714,104465954029727),(1715,963883581633183830),(1716,9408879927314972172446),(1717,1040449724778815679),(1718,37783101322573157069455401),(1719,1076489519061254295),(1720,34156213169748530847621156),(1721,1144027566728003710),(1722,8892402629995650343087),(1723,574474002033296809599849275558),(1724,1139540462862434497),(1725,869298094726332570),(1726,8781690634858913095846),(1727,72241878051680066983215262),(1728,1040442027928871081),(1729,855785096015585430),(1730,140201558565055),(1731,14020088508102268641333),(1732,140203907334319),(1733,2089175),(1734,106664641683602),(1735,1697919189106729001),(1736,4169459615445604016169),(1737,1860040527677186067),(1738,1085498917607686295),(1739,869295894964854944),(1740,869295894897696928),(1741,8080516175283046555797),(1742,544994935720812585),(1743,9150666053124642177132),(1744,8855473093253559672903),(1745,1099005316765728931),(1746,76776087821563463931510882),(1747,107603032057848774280364100),(1748,13135135749249117954116),(1749,131955757547603),(1750,1612349146919657510),(1751,15385638526241683251268),(1752,8855274894738653503546),(1753,140201558532259),(1754,990912328102305951),(1755,9150665994297548431401),(1756,13873095563299326509177),(1757,13872915419314231648342),(1758,115461049885357058189426750),(1759,138554573144173),(1760,927846539149467806),(1761,1148531167496462499),(1762,68311208692247067823997091),(1763,138552827412601),(1764,9150665994297884475495),(1765,1711499815500619836),(1766,14362935417),(1767,103916332343447),(1768,139654621479038),(1769,120410684907682),(1770,5152356033651507408390972999974980),(1771,9372026982006338330733),(1772,963883581633183865),(1773,72543150109230114912059504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x377649284db1265 0x377e4968da1099d 0x378647a80af11c1 0x23fc475828105cd) (w 0x255c6c388ee9bc7 0x11c4764d8792a2 0x3796480895d11ae 0x2352601cc0311dd)) (q (w 0x36de47f895b1b6e 0x25726f3c6551a05 0x32ba6c3c9031b0e 0x37244a24de99596) (w 0x95a6e4c95b12b2 0x195a6f5c6a10502 0x3ca6f6c59d0b2e 0x26426f7c1110276))) (q (q (w 0x264651089f50d66 0x5c6f784b10a09 0x37be5458831092e 0x37c649884dd12b1) (w 0x14126f9c4dd1255 0x111e03c813b088e 0x14124c8cdbf1321 0x92c6ba4df594a2)) (q (w 0xc3418388dc9aeb 0x37e60b480729bef 0x25526fdc24b0db5 0x248c498894714a6) (w 0x44c4744dfd929e 0x37fe24d89308227 0x34a2700c51b00c1 0xbd42824e03827a)))) (q (q (q (w 0x175421286569c0b 0x90c0f48e078ba2 0x382e24b88309c13 0x1b6a6d7cdaf1015) (w 0x1752706c7f9135a 0x2a544a54e0f83d2 0x20843f9866112aa 0x38462b389971442)) (q (w 0x1414179869d0d31 0x13746dd42f38962 0xe741cd82f29c27 0x20c428c8def1c16) (w 0x12c470285d485e7 0x8821cec39d0736 0xbd417780610302 0xd2c13e85050222))) (q (q (w 0x9f6258801906ba 0x193c1ab847d0025 0x16742d1859704fa 0x20c422983bb07f2) (w 0x111c1cc839b05e6 0x37bc705839d0962 0x250c310894a84fb 0x185c309894085e7)) (q (w 0x2a5459742f385e6 0x3c079434b8d6e 0xe760bb88ec8737 0x111e47d83391219) (w 0x244a418c62115fd 0x2a52597c9010672 0x25444ae844d12ce 0x15fc50f82b8889b))))) (q (q (q (q (w 0x53c4ef4def801e 0xec0cc8d289c0b 0x1c2705c2b30562 0x2cc01d4e1597aa) (w 0x18270cc2b91c2f 0x38e07180ed1c2a 0x3b62af81e70ba9 0x35662af8d590ba1)) (q (w 0x378270ac30d05d5 0x5744874de189ba 0x387648589131c37 0x65470fc2cd0561) (w 0x388e4b38cfc9c43 0x36326f7ce211bdd 0x1dc32b4d8d8522 0x1dc32b80e29c4b))) (q (q (w 0x389e0be816881c7 0x341c0088af50035 0x35ca57ac00f1a1e 0x343c68380111962) (w 0x9142ea4cb1801e 0x25401d4e298b9e 0x95e12b86a0812b 0x2a8e6818aa3104d)) (q (w 0x20ea399c73302f5 0x43c5b6483b8232 0x2e8e5d1896a96db 0x77a715c31711e1) (w 0x77e17582e7045e 0x17446488df90cad 0x38b621284fc9bf3 0x38e71680e309fd)))) (q (q (q (w 0x12ac27f8dcf09ad 0x276087809c9b9f 0x243a717c2170661 0xafc48a4bdd97ba) (w 0x9941104e3191de 0x25ee4bd85009c67 0x257448a8dd719ad 0x8440b44dd79206)) (q (w 0x23e419c890a9c6b 0x38e604d803a9c6f 0x38ee47d80af11cd 0x38f647e80af11d1) (w 0x198271fc4dd120d 0x188471b4e418bba 0x2412721c6d5088e 0x2372722c8f30672))) (q (q (w 0x2f743684e4795fe 0x12ac27e4bdd987e 0x392e05b8d289c93 0x37dc715ce2b11b5) (w 0x393e26e88f49c9b 0x29764ff8a5d15fd 0x2052728c25b15d1 0x27ae2a2817713d6)) (q (w 0x2b9a729c5e7106d 0x2452573ce291c5a 0x394e46c88ef1ca6 0x32c272ac19f0561) (w 0x395e039807500e2 0x38a62e78e290cad 0x4272cc2c31445 0x13744944dc59b8a)))))) (q (q (q (q (q (w 0x268e4d1895a9cb7 0x371272ec233130d 0x396272fc0110332 0x235c4a389130c42) (w 0x2aa44414e5992b2 0x39862f0890c9553 0x2572731c1f105fd 0x379a732c9550c26)) (q (w 0x379e039807500e2 0x235c4768d9d129d 0x399e1fc85369b3b 0xeda1cec39d11ad) (w 0x2bdc5b143b78b2e 0xa4c6f34af78bba 0x39ae0f281689cd3 0x156c6e2819b0021))) (q (q (w 0x3bc17f419b8526 0x253455489589cdb 0x398e1498e629cdf 0x2d3a738c14d13bd) (w 0x1a745894b4f8526 0x38ce0f08e329627 0x2cba721ce430da1 0x9b41c2487f90fe)) (q (w 0x352c71980609ce7 0xbdc11c83809c67 0x21ec5e388d09ceb 0x39dc43d88e69cef) (w 0x20ac73cc7c91cef 0x39e440f4e7b9b7e 0x16a41d98e329cf3 0xac20c0c0190302)))) (q (q (q (w 0x2b0c48643b38482 0x276659089d89587 0x246a719c28d1309 0x5dc6004e7d89c2) (w 0x3a062ce83ba9cff 0xeea35dc9db0d75 0x165c1dd49db88a6 0xfc01d84d69d07)) (q (w 0x15e41e1891c9d0b 0x2a4c48645799b5a 0x14d41c24dad91ce 0x1a5c27b89848a6b) (w 0x3a2635b8df09d0f 0x23aa6d7cdaf1769 0x39bc745c911062e 0xe9c6f88daf1d1b))) (q (q (w 0x3cc09a853e9b5f 0x12c46628b129be3 0x37c473384530772 0xfe454585050a36) (w 0x114c1dc84b1002e 0x93c7084b139cce 0x1f4c2ba8187049a 0x11344c882f3117e)) (q (w 0x6043278dbf1642 0x193c23e801303c2 0x146c07780611c1e 0x141c13e83a70a0a) (w 0xfe46628a8b076a 0x168c74083b90962 0x399c22983bb1626 0x141428d8df08303))))) (q (q (q (q (w 0x12c400b83f91516 0x60473384530772 0x23aa0c0c27d0dbe 0x9364a288d5157e) (w 0x60673385190301 0x9f673385191625 0x12c400980ef0a09 0x399c2298e82876b)) (q (w 0x253213ec18104fa 0xcca1fcc9451556 0x8144a748bf8436 0x2646459888b10ae) (w 0x221c4298205128d 0x26ec4c88caf1162 0x1bd44f18dbd0da6 0x214e5c58bb51012))) (q (q (w 0x39ca4c8c4210025 0x18cc2e74b13868e 0x18d46924cc5884a 0x38026f8c2431b7b) (w 0x90c5ac4e018a2e 0x311e31a8c4696b3 0xbe2610c00f1841 0x14ea004c6910012)) (q (w 0x26140044e119c02 0x261470040098d22 0x13f2733c0f1133e 0x182739c507080a) (w 0x13fc27e80e90836 0x39cc2de4e818962 0x3a0e1e883a49ce7 0x195a52fca5f0da5)))) (q (q (q (w 0x5a421285d10492 0x38a2747cc1b03e2 0x109c1d285cf08f6 0xa546654e298962) (w 0x37061ac8dc09997 0x35ea748c32710d1 0x172417e4d7b851a 0x17265e685010d2e)) (q (w 0x3a4e186828105c9 0x2c2274ac1651905 0x20ac17286d303aa 0x146c5284b098ede) (w 0x134c1f184fd0a0a 0x381a74bc4ab0ff2 0x6666418e950332 0x11ac3fa87d51555))) (q (q (w 0x153c2b94c8399aa 0x3a5626e892c9c0f 0x20b26b6c3071ad9 0x1e41d04e998fc6) (w 0x391e72388da9d37 0x18274ec4e111e5 0x22544a54e9f8926 0x344c4164ea19286)) (q (w 0x13f2689caff04b6 0xb7654a850705ba 0x3a8e4728a971215 0x5dc262c4c50555) (w 0x23446d68da7062e 0x3a96590890d11ce 0xac415c80c307f9 0x22545558187077a))))))) (q (q (q (q (q (q (w 0x16ac24a8c0f1b5e 0x20443eb8853066a 0x28845128ea51d46 0x2ed440589f51716) (w 0xd2c25c887e8187 0x288413f828d065a 0x3a8c42980c313ea 0x2e2c5108a251d4a)) (q (w 0x30e5da880b13ea 0xb763ef89f505b9 0xe34116840d1355 0x15ac2f1874d0f26) (w 0x194460a846b0cba 0x2aac1ce82db0676 0x39645d788ed112a 0x253c597891311ae))) (q (q (w 0x1f5c06188bd128e 0x202c4088a210fbe 0x2c842728853176a 0x214e0bb8cc88187) (w 0x236c43fc34505ed 0x1e6c13f829b05be 0xc042df84b903aa 0x369c6648a95153a)) (q (w 0x178451089f50fbe 0x12e6700853685bf 0x16aa597c49501aa 0x8b2061c0c31856) (w 0x10342de85c50bca 0x5b2001c28b0006 0x14645fa422d981e 0x171628c86c88517)))) (q (q (q (w 0x30c6d3c28b0b55 0x2eac24f8c948187 0x1b4c23581310cba 0x20244f1880b1446) (w 0x1f5c2a885730aea 0xac16086a11022 0xeac40887d713fa 0x1a844058a210ad6)) (q (w 0xdaa32ec1770582 0x1c4c3878127062a 0x82c2fa87e70fd2 0x34f414280268417) (w 0x1c4c3f385f500a2 0xcf410540278582 0x289432e8629004e 0x204c37d880913c6))) (q (q (w 0x20443eb89fd0056 0x15ac1d58c15087e 0xb04350880b1442 0x1d34001402782ee) (w 0xe4c1e440038f26 0x1e6a015c46b099a 0x1e2c0c6802b02b2 0x4c403787170e7e)) (q (w 0x2aac657846b0676 0x204440487d713c6 0x188435089e11016 0x11945ce8c668057) (w 0x26cc21e82070212 0x170c6648883153a 0x1f7c4fa882b0f92 0x319a084c6d11052))))) (q (q (q (q (w 0x17c42b3420788ce 0xf242bb420b8762 0x32920c4c0050312 0x2b440c0439399c6) (w 0x17ec7004181874e 0x1254597843d8a6e 0x170e18f8ce0899b 0x2fc22fac41f08b1)) (q (w 0x14c23f3c8a30582 0x2d142b9803508d6 0x1f5c11986cf0262 0x151440489e31022) (w 0x2eec64a86ea8a63 0x1c2c1d587890312 0x170c2b587090e0e 0x20443eb89f502ee))) (q (q (w 0x28841058c29147a 0x137461285451016 0x13942988a0d07d2 0x15da0c4c80913c6) (w 0x624298c037006a 0x6262a288110fae 0x9c30784cd1225 0x1f9c0c488ed0cba)) (q (w 0x28f44fe85af0cb6 0x1f5c298880b1442 0x302a0c4c5451022 0x27d451085f1189a) (w 0xc6c67286b6899b 0x204c37d880b13ea 0x107c28b84588cbb 0x7a403046cf8bf2)))) (q (q (q (w 0x1840a68e108f13 0x1fa42fd80d48fd3 0x303c6e34883892a 0x62c3158b449367) (w 0x16ac0c480c28317 0x2b466078e128313 0x16ac0c48b9d9856 0x2f46ac8e848313)) (q (w 0x1fe426983d507a2 0x15741094c258956 0x365421e8c248427 0x10f624a8a4b017e) (w 0x30c2d5818902da 0x309610587088313 0x1b3a626c43d1cb5 0x3132367c5f904fa))) (q (q (w 0xa2c06185ab0312 0x13341c941898b56 0x9c4764c4d93ea 0x290c36a8c4d004f) (w 0x28f440489e30b5e 0x1514298880b1442 0x196c40887d70316 0x30a40134c4d8d42)) (q (w 0x28f42d7865b189a 0x1f5c298880b1442 0x9e2a286a11022 0xbe417b80e90f11) (w 0x220c21e8e3e8f13 0x1b3c5118a3d8c1e 0x6243f38027092a 0x20444fe80c30b56)))))) (q (q (q (q (q (w 0x137445640278d42 0x1b3c51e86d08fcf 0x2e7440489e3092a 0x30c2d580270586) (w 0x15ca013c22d0312 0x3c5af422d88be 0x16ac145802688bf 0x5dc262856a804f)) (q (w 0x1ad435b88e516d6 0xcd414687890602 0x27d451289e30daa 0x202c40488f91442) (w 0x13161618ceb176e 0x251c2628c2b1215 0x131424886ce898b 0x62401388cf0516))) (q (q (w 0x3a0a013c0c30b56 0x1c42061c55d084e 0x104437389f70756 0x1fec3c98289050e) (w 0x24bc297849b12d6 0x18ac3e4820b087a 0x297440f881908de 0x224c42f84e50d6e)) (q (w 0xc1c2d785451172 0x259c65d418991fe 0x10f449744c59852 0x1b4c315896b0a5e) (w 0xce445c8893141a 0xd641ab8c208e23 0x122c1ea8b74947b 0xf1c2b943d58c66)))) (q (q (q (w 0xcec1c943c78c52 0x297640f82050727 0xeac14280a51745 0x300438d82ab0316) (w 0x151452e87630faa 0x3a225afc4c502ee 0x2dae289820b12ce 0x14b4297849b16be)) (q (w 0x3a2c629843d125e 0x22e4449885f1222 0x2d7e47589590a8a 0x18d461081490a7d) (w 0x2d7c441863316eb 0x2d7e46a84950d9e 0x25fa5cec2951ccd 0x1c6c15583ab050a))) (q (q (w 0x25fe3b18c010e6a 0x25fc4158a4314b9 0x24bc24d8b6b0a8a 0x151445c889310be) (w 0x314c262843d12b2 0x25142d589111d16 0x2354475817712b2 0xf545ba497f804e)) (q (w 0x220a1eac495165e 0x125436786d10c1e 0xa142e18b568d9f 0x1cd438d89f5049a) (w 0x217c41588290f92 0x25142a288b91126 0x1f24614820b11d6 0x24bc24d86cf1056))))) (q (q (q (q (w 0x25642a288d507aa 0x9c4a28b5f12fe 0xa4c4f7424d8b56 0xef41fc43d58abe) (w 0x12ac16e87f90fa6 0x1b3e4a2894d0c42 0x188c2a8800312d5 0x1f5438d87df112a)) (q (w 0x32bc1d8882b1052 0x151445c88931482 0xe4a2894d0c42 0x1f8418d87c91849) (w 0xc6e2f085bf1a8a 0x15440ad832d0fa5 0x25ac3a6831b03ba 0x14bc24d80030676))) (q (q (w 0x22e4449885f0a5a 0x18844ac84c50a8a 0x24ba001c945129a 0x139416d80030d9e) (w 0x259c4b9400392b2 0x352447f800315a6 0x25342f089450c42 0x11ac647400392b2)) (q (w 0x20a41fc8623195e 0x251445c88930fa6 0x151416d82df129a 0x251446a894d0c42) (w 0x388c569415b9222 0xc0ad88ff11d6 0x25342f088d5128a 0x2b2c1fc400392b2)))) (q (q (q (w 0x22e442f81090da2 0xc4a2894d0c42 0x13944ac824d0007 0x130c1534109804e) (w 0x16ac145810882b7 0x384408a85c88213 0x17ec4c780e91c02 0x256427280030212)) (q (w 0x1c24388424d804e 0x62440c851313c6 0x220c48884c519ae 0x256447f88b910be) (w 0x39c20c4c0f711aa 0x23fc6aa89111c02 0x17ec4c785f90312 0x19ac2ec89450b56))) (q (q (w 0x9c12689590212 0x9c27289590006 0x303c6e640039b4e 0x42600180278b42) (w 0xed20c4c0e90a09 0x15742138cc5188e 0xb7e20f8c1a849b 0x172418dc1150a79)) (q (w 0xfe64c780e91c02 0x154674280b509a5 0x882311c2d31831 0x17420bec17d03ce) (w 0x35620f3c1e30d1a 0x157c66280110c6a 0x1c462f088888d9f 0x248426d8c0f125d)))))))) (q (q (q (q (q (q (q (w 0xe08480030b42 0xfaa084c3e309ad 0x23721f1c65112ce 0x33da441c8db187e) (w 0xa04470497f851e 0xafc1b449ef91ea 0x2ef43cd4a418606 0x1fea597ca21144a)) (q (w 0x1d943af899712ee 0x25de0bb82c10546 0x14025abc1e105ed 0x1fea55bc4fd156e) (w 0xa044cd4b5f8502 0x2f5466587fc96d7 0x36e25bac1e9049a 0x207c49286f50b42))) (q (q (w 0x224422686b3075e 0xa4c17e4ba392ba 0x35cc3fe80ef176f 0x93431986351996) (w 0x38044c78b7503d2 0x2e8c4ad424d8a36 0x2e8e270892496eb 0x1bd46dc8bbd8b42)) (q (w 0x240a5eac00312b6 0x141c5ba89ff049a 0x1b3a4ffc95d122a 0xbf409d80e9131e) (w 0x1ff40f88293169e 0x268a612c99f19a2 0x9c4ad49a3897e 0x30940018b751346)))) (q (q (q (w 0xc5ea881f13fe 0x268e26e8932804f 0x22444ad8ba3087a 0x2f5440f890319ae) (w 0x10f6001895d122a 0x31bc4ae4027804e 0x13fc25589a293ff 0x1ff44ad86cf01de)) (q (w 0x2a744a88cd1133e 0xfe2367c95d0602 0x27fc3678673043e 0x25741808a9d12a2) (w 0x19ce1498e6a87f3 0x10f2367c18713c1 0x2f5440f802707f2 0xa2c5d140278006))) (q (q (w 0x9c145c00312b6 0xebc6158924804f 0x9c283824d089a 0xc84700424d8006) (w 0x3692126c027049a 0xb7a1fcc95b177a 0x33446a587fd0bf2 0x9341fc899f184a)) (q (w 0xc01389490a8a 0x2eec6c986e2804f 0x25dc5de88d8849b 0x256c477830d0502) (w 0x240c4ae89490a8a 0x309a001c003004e 0xa013c98b0926 0x1a346f840038516))))) (q (q (q (q (w 0x24b40ae89308517 0x145c247853687f3 0x25de0f88168887b 0x5746e48c0f1d29) (w 0x26cc6e449ff8006 0x396a4d9c00313fe 0xc4d98dc9181e 0x27fe60789a29367)) (q (w 0x26ce0018dc91366 0x17d2015c02b1445 0x14644d945f5891e 0xc0c1408b0896eb) (w 0xa045f24b098672 0x11e432b4bbd8606 0x1f41318c710baa 0xafc47242638bfe))) (q (q (w 0xb7c0304bd59216 0x260400d89f102fa 0x23f42ec8ccb0d96 0x22c0df89691386) (w 0x8820bec8e902d6 0x23f403081e904c6 0x1a3c5738b09083e 0x243c2fe86cb0d1a)) (q (w 0x3a3c5ac8dda837f 0x38b458480e311fa 0x1a3434786911c52 0x3a42e442df8d96) (w 0x1c524c0c05b0b93 0x2bfc5ee8715941a 0x260447e83390606 0x6fc02e80f705be)))) (q (q (q (w 0x1db44f1818102fa 0x202437a8a21144a 0x151415f86a11016 0x223c4a1890f11d2) (w 0xac20bec4e5116a 0x38b463886570486 0x1b2c346868f0d22 0x218436541bf8bfa)) (q (w 0x4360a580cf021a 0x1fcc2b98b4b0cbd 0x270c3e28a21138e 0x37aa16fc5450c2e) (w 0x239447c82bf0606 0x4342ec82df1216 0x58c0508d9b0772 0x52c0c180cf0032))) (q (q (w 0x70c0df805d00b6 0x1140b5808b0366 0x26cc5ba817d0b4a 0x2ef2086c0030b4e) (w 0x22943d98d05057e 0x8840ea81e903c6 0x107c03080e304c6 0x1a3c7148e2d15ce)) (q (w 0x17f413e86cb0d1a 0x2540f68df882c7 0x3340678d290152 0x38a471680e3059a) (w 0x1b2c346868f0d22 0x52c02e804504fa 0x604513409582c6 0x11fc054c5450c2e)))))) (q (q (q (q (q (w 0x1fdc3eb80e38cbe 0x185c40588111442 0x4bc5768e3e8367 0x6cc0e1cc0f037f) (w 0xc2d285a7008a 0x1db45f3811e8367 0x1a8412b880b0142 0x23e415f83030502)) (q (w 0x6cc48588e51c6e 0x52c04a85d91302 0x169c0be810d02c6 0x2dd44d980030b4a) (w 0x3a45b889f0812b 0x1a4c5f6410d8d1e 0x2c2419c828105ce 0xc042fa832911fa))) (q (q (w 0x52c29d411f921e 0x1db40c0811f0bfa 0x1a8440586f51442 0x243c4748545057e) (w 0x26cc00185a51286 0x72208fc09516ea 0x1f5c5198187059a 0x70c10b821b1022)) (q (w 0x2bfc38a86d482c7 0x294512876d13c6 0x1a8412b880b1012 0x38dc47c82bf0502) (w 0x22c4443890b11ca 0x46416680ce82fb 0x58c19781c38296 0x9f42fa832902fa)))) (q (q (q (w 0x169c02289b309ca 0x47c04a830116ea 0x5f20b1c0030b4a 0x58c2ec884b0366) (w 0x25418089b309ca 0x17144d94095823e 0x1f543fb80e2823f 0x38e415882d0f92)) (q (w 0x17fc2e488ff15fe 0x146408f85d90bfa 0x16942d380451366 0xc4a989450c2e) (w 0x24ba0b1c0951222 0x28e424d83bd1b9e 0x2bfc41587d50e36 0x17d419488ff0502))) (q (q (w 0x146430b854504fa 0x5f40e185fc82fb 0x23ac4888163008a 0x169404a894512a6) (w 0x2564d980030b4e 0x23a44a582bf0055 0x22d44478943121e 0x2c840d9802b85e6)) (q (w 0x169c0d183e9012a 0x58e2ec80030b4a 0x16f43ce879118cd 0x10dc23087df090a) (w 0x1a844c18a231016 0x250415f817d96aa 0x17640b1890b11ca 0xac17984e5023e))))) (q (q (q (q (w 0x16941f480951642 0x47e00185a70346 0x2bfc247832911f5 0x28843eb89e30152) (w 0x2bb440588111012 0x6cc2ed890d11ce 0xac17980451366 0x68c1f480951642)) (q (w 0xc2d2811f0b4e 0xafc2ed817c8153 0x2a448588e51282 0x2c8401582f309ca) (w 0x68c2d283e9012a 0x2252015c0030b4e 0x7243f081870faa 0x75403e808b136e))) (q (q (w 0xbdc21e83288153 0xcd4166828d0152 0x38c57f8caf11fe 0x16942d380451366) (w 0x176c488894505e6 0xac4a98095129a 0xe4d98c650006 0x1b1a015c1e91995)) (q (w 0x17f428f884b021a 0x2a62e68538812b 0xe00189ff12b5 0xa014c0a30051) (w 0x2d401d40e38c62 0x43625882128077 0x1ca08fcdf70d69 0x14f20b1c35d07aa)))) (q (q (q (w 0x2ca4706417d829a 0xd8c68741b38dbe 0x1b6c36f863f0387 0x6ce25581b283c7) (w 0x2b420f6c0031b9a 0x84e1a5881f0dea 0x141c10989a503c5 0xc0f685a117ea)) (q (w 0x264421541e381c6 0x1a3c59a84fd1456 0x19ac31f86c30d92 0x7b64d286db0dbe) (w 0x245c46f849b16bd 0x88640a88d08427 0xc0f1851903d9 0x38e0018ca701c6))) (q (q (w 0x37320f1c2c1102d 0xc07181b31856 0xd844d28c2081c7 0x38c00186df06c6) (w 0x7b64c78cc481c7 0xe6a131c4490a09 0x1c2085c1350216 0x2c0216fc35f173a)) (q (w 0x335c1cdc00f0022 0x3322e2c7b31a0a 0x34a22e4c137027a 0x2ca426989ad15c6) (w 0x20722e6c24b0956 0x92c0e145f5884a 0x173436f41c38dbe 0x18fe36d80028b9b))))))) (q (q (q (q (q (q (w 0x11ec302827d05c5 0x1712171c64708ea 0x1b7c1258d8506c6 0x39cc35945c594f2) (w 0x2bd43da865e8cd7 0x1f243fb800f0736 0x92c6c28db306c6 0x171436f881f1042)) (q (w 0x17341718e950c1e 0x38c2d285a70c7e 0x17346e342e38006 0xb8e00182e30db6) (w 0x22322e2c425041d 0x11ec57147158a9a 0x21862a68b5e8f6b 0xb8670082e109f9))) (q (q (w 0x194e03c80770ca5 0x11ec23c83a500e9 0x243c18188e8911b 0x26062a288e49163) (w 0x1a542e58df51999 0x89409187508b97 0x1b1a3a8c36906d6 0x17f42e38501021e)) (q (w 0x171c36149b38d86 0x13fc28089f18d1e 0x1b6c32386490216 0xb8c00185190a76) (w 0x34144b487b293ff 0x43c0304a27914a 0x11e468c86de95a3 0x11e42804ae389fa)))) (q (q (q (w 0x1b6c28c8ae295cf 0x20fc5738d1895c7 0x1a3c25987c70dbe 0x146436d865315c6) (w 0x2b8e23c842a8ca7 0x36ac4a5886111d1 0x27fc32948619286 0xb8e071800305c6)) (q (w 0x27fe12a861b15d1 0x1ba2573cbd3125d 0x5ec19b80d3050a 0x1cdc02b86f1000e) (w 0xe3c22e8c670f32 0x282432f8715086e 0x1f243fb87e303b6 0x39bc57b89ff04b2))) (q (q (w 0xc1c574881f1042 0x224c42f895919ae 0x251430885451172 0xa2003c94d0bb6) (w 0x30c6c64029814a 0x1a74140869915ce 0x172c4a2854511d6 0x60447f82e100b6)) (q (w 0xd8c4a285450f92 0xc32486471842 0x2b9c14088ea8187 0x335c40f80c30956) (w 0x23fc4a989590bce 0x151407185a50b4e 0xb8c31f8911128a 0x34e6c68ccc8187))))) (q (q (q (q (w 0x34a183c5190185 0x334427f8a2b0272 0x308407185a7060e 0x18fc00186490c8e) (w 0x17fc07640d385c6 0x1ffc4d9886909ea 0x34c34784b10966 0x30e171863f0186)) (q (w 0x24440618653000d 0x23fc4a9800309ca 0x38c2d381a305c6 0x1c53c8002800f) (w 0x30e09b853e800f 0x4c069c4db0f85 0x2492071c011001e 0x23ba076c91d0c42))) (q (q (w 0x136c48d42e39376 0x24cc310892a860f 0x13d61d78da8871f 0x24c22d2c4db1255) (w 0x136c47945a79732 0x2aa31fc8f50b97 0x33c29d80b30a36 0x167c043814f019a)) (q (w 0x2712374c2cb0b3a 0x1a39bc7fb0f8a 0xa0456447ff8dd2 0x232c48388e1057a) (w 0x167c6fb854509b6 0x84c5c988de9367 0x16744d988c9120a 0x1ffc31f85450b3e)))) (q (q (q (w 0x18fe003859d1d2e 0x23b41ce82810e6d 0x167c74b89310936 0x15142ce89231202) (w 0x24a231fc63f000e 0x1cde48d8e9709b6 0x18fe003863f0b3a 0x240a3ffc4db123d)) (q (w 0xb8455b49b39b62 0x17402f841f0a2e 0x26ee3ff892c85c3 0x27fe47a8d3f11e5) (w 0x2ba649283af1ba9 0x134257ac3af1249 0x23257bc4d31a56 0x446ed4b01888a))) (q (q (w 0xbcc30889509613 0x2dc635480069653 0x17440a482110711 0x16a46f688591962) (w 0x994121838690b3 0xb445b8426590b2 0x1e47124859800e 0x255430b895c96e3)) (q (w 0x2e4e71e895696eb 0x37944d9815d1ca5 0x274c0034b939726 0x1f425ccc63f1726) (w 0x179c4928bf9075e 0x26ee4dd854502ba 0x38a429f848904c9 0x207c35c85d9029e)))))) (q (q (q (q (q (w 0x1fa46d585450e36 0x2682132c5a9087a 0x5742f388d917f2 0x1ae24d0c2810a8a) (w 0x36fc4308bbd9032 0x265c0c0826490c3 0x36ac2a2871910c2 0x26cc18682811342)) (q (w 0x1a3431f8b930596 0x6060038b99013e 0x1c1c36c852f0e25 0xf1c58d8a15172e) (w 0x20a43b387c50316 0x2e4434587fb0fa6 0x2dd414085450936 0x235c4ae8931073a))) (q (q (w 0x218c44b88bd12aa 0xd3415942659202 0x13fc244810b14a2 0x1fa402d85370a76) (w 0x1a4434782cb087a 0x7dc0c082648217 0x141c04f843d0fd2 0x16a45c98b990216)) (q (w 0x382a085c0070c7e 0x2f405f857f069a 0x2fcc68b8a4b07a2 0x2e6416586910216) (w 0x1c31f85a91726 0x247c6d08cbe817b 0x26ea085c3f902ba 0x169c4d9809f0502)))) (q (q (q (w 0x168c31f88591d2e 0x84a05ec007017a 0x207c40c87c91616 0x6062f38545023e) (w 0x84e470828113d1 0x36ac48f8b1f11d1 0x9962a288fd125a 0x9942f3818113fd)) (q (w 0x34420c0c5a70c1e 0x23a448782658502 0x151447e8dab11a6 0xa040d288c28a5f) (w 0x1f5438d8a090aea 0x47c5a1881f0f92 0x126c6fb85e70a8a 0x2a6c46d42138426))) (q (q (w 0x179c10988c511e2 0x36fa109c60f0a5e 0x244c0e188370c8e 0x84c48088d711da) (w 0xcd436d81810b46 0x18fc53c81b30dbe 0x32a05ec0bd000e 0x70a0c0cd29001e)) (q (w 0x1cda0d9c6db0c8e 0x18fc00380af0b46 0x2f44a480bd11f2 0x2502109c0bd11ca) (w 0x318468388710c8e 0x3274494890b0936 0x239414088cf0b9a 0x18fc4a185e711f2))))) (q (q (q (q (w 0x92c30780bd128e 0x14be10986df0db6 0x341c2bfc137089d 0x25022e6c6db0496) (w 0xebc2e686471552 0x1b6c29785a31236 0x84c003863f0dbe 0x23e44a388e5061a)) (q (w 0x176c5bf40bd817a 0x14be2ed8aba8427 0x2ada2e6c4db1259 0x262c4d3845112f6) (w 0x18fe3e3851914f6 0x18fc19781150a75 0x14643e38cef043e 0x1e00380bd0d36))) (q (q (w 0xe8428084710a79 0x237205ec10f022a 0x239a39bc8c31576 0xc3456447e98bb6) (w 0x216600386ac906f 0x20a2430c0190305 0x3cc27f497b9722 0x34cc571805d0892)) (q (w 0x2686347800f0026 0x1ab242cc2d110b1 0xb2c35649bb85b2 0x2cd405e832e93d3) (w 0x1f1c677821f0c7e 0x275a05ec69b0a32 0xcbe19c8aff1782 0x15d231fc61912d5)))) (q (q (q (w 0xdc2113c61b044e 0x12a24ffc0810106 0x4d463444a9843e 0x276178809c826b) (w 0x108a178c43118cd 0x10c4103442380f6 0x282e2af8a0a840f 0x3662528c19f1589)) (q (w 0x156c5594a7b858e 0x2ace1408e149553 0x2ca255bc60301a9 0x19240b14ac58ae2) (w 0x210e140884282c7 0x397a564c2931b89 0x4c1cd4ae3851e 0x2260f880888737))) (q (q (w 0x39d258fc0131961 0x1a547344b29868e 0x10e604284389687 0x222562c65b1589) (w 0xa545a140898526 0x2dfe3098d129687 0x2e4e2f581791385 0x1f0a5ccc2170cfd)) (q (w 0x1f0e00780130022 0x34725e0c4bb0549 0x26cc480435386a6 0x9b41a6883a97a7) (w 0x3340598d290156 0x35042cf8087019e 0x20ee4f4814f05ae 0x2d225f2c59f1375))))))))) (q (q (q (q (q (q (q (q (w 0xd846c442d585aa 0x2fb62ce86aa97cf 0x12125f9caaf0d69 0x274a612c6670bd2) (w 0x6240f64c47813e 0x183c1ea4189884a 0x7b636a86d1066a 0xa341598d230571)) (q (w 0x157421385d6989b 0x58e32481ef02c6 0x3412324c4270769 0xb7a632c35d06be) (w 0x3bc73180770c92 0xa540788c8085bf 0xd7c16f416382c6 0x1b0c74886c498cf))) (q (q (w 0x22ee45d8ad298d3 0x1b7a55ac28d1569 0x3a417f435f86be 0x10c0b981b098df) (w 0x381a0b9c6ff0e0e 0xa3415843c5878a 0x323e4c281f49903 0x287c694828d1631)) (q (w 0x325627c82fa9633 0x58c0088dc305bd 0x28ee51d86b685bf 0x29d264acc951c1d) (w 0x87c1994a758176 0x32be10d8184994b 0x32c61ab8359163d 0x36423f4c7e911d1)))) (q (q (q (w 0x255c46c8951158a 0x233a65dc949122a 0x2aaa297c9430a5e 0xd5c6934cc59bd2) (w 0x22ec4684ccb851a 0x33364a088e71296 0x14be485852f1281 0x244c4aa8d9111ad)) (q (w 0x13fa670c94f11da 0xa92672c5051a76 0x296444a4cf7896e 0x2966491894f138a) (w 0x1352683c5e111cd 0x135644c80b5816a 0x1a0c33c823f04ed 0x344e1ab8dbc9a23))) (q (q (w 0x9ae135819503a1 0x215c44588b3130d 0x17402d860c9a33 0x23bc4d788ec8c1b) (w 0x114429b49af91ca 0x14643e38c690652 0xd6405b8c4c98d3 0x1922626c0ef00ee)) (q (w 0x1c2324c07700f2 0x19240778b9d1cc6 0x3476093836a8c93 0x2b0c6fe89730225) (w 0x20ac41487d513ea 0x337a089c2f30da6 0x386c4854ac38b52 0x24cc69f892499bf))))) (q (q (q (q (w 0xb446404d239292 0x43444683e49a4f 0x334428b83bb103a 0x43672b855d084e) (w 0x383a1f2c3af13b1 0x109c6688e010952 0x27667008bcc911b 0x2245ac821b1d1d)) (q (w 0x38b45e6810d0022 0x24a2044c99f09fa 0x3a1c08643f987f2 0x436700802b169e) (w 0x17643078a5f1a45 0x17d619a8e090bea 0x247252fc2d718f9 0x91c1594b5989b6))) (q (q (w 0x2ad614682cf156a 0xe1a561cc0d1585 0x23e20e3c5a9038e 0x3a445f45a997a6) (w 0x324417f82f7039a 0x73603b807b048a 0x60a122ce011d01 0x85c17b4183843a)) (q (w 0x24125e9c277041a 0x31f648589071a7e 0x31f24f9c49b13e5 0x1f4a691cae5062e) (w 0x3b448e857905ba 0x13d22bcc91b122e 0x31bc45f49178f92 0x1cc1498ac902fe)))) (q (q (q (w 0x5fe5ce807b111a 0x12241e7899108f9 0x23b445d88d69323 0x2b264a389551226) (w 0x337c18b873711d1 0x20b44fa87f70d6a 0x2362637c6d31052 0x31bc56448bb9176)) (q (w 0x253a695cdbf05e6 0x255448988d70426 0x15342df4d3b92ba 0x3516246853e9a7b) (w 0x10940868ca50ba9 0x146c28b85070bea 0x37e22face0103d2 0x2e7465288bf111a))) (q (q (w 0x7a42fa8cb1021a 0x3134044851b1c02 0x169c348868f0d1a 0xe92044cacd0d36) (w 0x395c21084150776 0x1a341678def12fe 0x2b3434d86910d1e 0x245c085891a821b)) (q (w 0xc1a085c2f31b7e 0x32041de81870af6 0x1f5408582cf021a 0x245ce881f01de) (w 0x44c63e833512e6 0x2c846df83f905e6 0x27c044864f15d2 0x226566869b0b4e)))))) (q (q (q (q (q (w 0x2b242ec81991a19 0x224348868d167a 0x2b3434d894716ea 0x4362d18b768217) (w 0x38244d685d91592 0x109428b8e01103a 0x42c65884891c5a 0x1a3c346894716ea)) (q (w 0x2b3434d8c4d0112 0xbdc648817e8217 0x1a3458f81ef1a4a 0x329470741138d22) (w 0x109428b8e010f12 0x3a459e81131c5a 0x1a44347868d0012 0x2b3434d8c4d0112))) (q (q (w 0x255c45d89148227 0x17640868c6f1292 0x2074704860f135a 0x38b421285171c02) (w 0x44c19a8cb10912 0x1a3c3468c4d0216 0x224566869b013e 0x17c28b8bcc8217)) (q (w 0x25fc4c88e56821b 0x44e1678def1c42 0x36fc4ae8baf1591 0x337c4d88ccc82ff) (w 0xbcc6df84fd080a 0x1f2457c83a48333 0x1acc168881f1c16 0x1a340cc850709f2)))) (q (q (q (w 0x2c8404f86910d1e 0x2e740048c4d1b7e 0x15ec29743078d36 0x32043ea87f7030e) (w 0x1acc168881f1042 0xc1c28383bd0777 0x36fc590868f0332 0x1a6c65d82f302fe)) (q (w 0x13e429b4199813e 0xeea183c48908fa 0xef423b84fd0a0e 0x32ec1798199060e) (w 0x245ce811302fe 0x22404f86910d1e 0x42c6df8b210c9e 0x44e566869b189a))) (q (q (w 0x141424b847707f5 0x38020bfc68f09fe 0x11dc0c884fd1c4e 0x3c417a83071cae) (w 0x1a3c34685a302fe 0x1a6c65884890d22 0x34ac65d417f959a 0xd5c658899102fe)) (q (w 0x27c6268113066a 0x193c0448acd0d36 0xb3c66540898216 0x287c16882b48217) (w 0x1a446898c4d1a52 0x2b34347868d0312 0x34a455a41138112 0x6265f2808882ff))))) (q (q (q (q (w 0x178419a886d0409 0x1ebc15c8177057a 0xc5c3f58777005e 0x35cc50f800f08be) (w 0x343c6948d050022 0xe7452c402f8026 0xe3a0cccb21128e 0xc1e51a85750786)) (q (w 0xc1c4858a971281 0x207c27a87c5138e 0xc1e2bc8b21122e 0x1a6c04f868f0332) (w 0x32040c38ddd159a 0x3134017835705a2 0x1a6c348809f0226 0xc1a017c189159a))) (q (q (w 0x1a3c1688c81030e 0x1a6c08985a7013e 0x2b3404482670312 0xc1e34d85a68333) (w 0x2b942f083171219 0x3b448d43bb9a46 0x2a4c5e18dac81db 0xeec0768917103e)) (q (w 0xeee246853681db 0xeec28380ed1bb9 0xbc0cc8335060e 0x99c089809f0312) (w 0x5fa017cacd0112 0x71c06740898216 0x25c4f4814f0dd2 0x3b616583450012)))) (q (q (q (w 0x53c21e8d4b0705 0xbc165834501da 0xbe42c8c0f159a 0xbe0178ca710b1) (w 0x3b62c4847b0b15 0x44e23c84770b0d 0x5fe2c58c910b0d 0x147c2fe81e91929)) (q (w 0x62628e832910d2 0x39b20ccc19d1a19 0x71e2c78aa302ca 0x42183cd7f1545) (w 0x19521eac3d50c8a 0x10562c585870492 0x4c008803f060d 0xc1e5ce8649197a))) (q (q (w 0x2262210cbdf1239 0x66a21ec5590ab6 0x4444c447d917e 0xf6c4b744f58026) (w 0x5fc1cf803e89f3 0x147627e84ff01de 0xf601e803f0b15 0x151c2de8e990da5)) (q (w 0x195228fc6130bb6 0x26b42c4452f8496 0xf22bcc17f048e 0x379a2bdc4b10966) (w 0x1e022fac4b10966 0x11dc554426384c6 0x190c4dc464f88f2 0xab435546e9884a))))))) (q (q (q (q (q (q (w 0x1745c347778b1a 0x3c4131899e8f03 0x1ebe34d8c6884c7 0x1e2242cc3590c91) (w 0x21642bc8307194a 0x4344ec805b051a 0xc1e01787af0af6 0x109c00986451039)) (q (w 0x1e262bc8b9d007a 0x1e243248349060d 0x1ebc017857b021a 0x1e260618648860f) (w 0x209e41384271039 0x117c1cd8c9d0035 0x22946878d050026 0xe6e413860f0c8a))) (q (q (w 0xac00784a91979 0x35bc52f402b933e 0xac05588270736 0x2764046805b0f12) (w 0x165c2cc87af021a 0x2012015c02f060e 0x12c425984ab01a6 0xbc18385970056)) (q (w 0x370432483d48057 0x3432015c02f0056 0x78456a8077013a 0x1dc2bc819f1c02) (w 0x14741cf83b50a0a 0x15ec20a8263007e 0x340a04ec02b005e 0x34e2978357026e)))) (q (q (q (w 0xac472a80ef143d 0x1a8c22780d30012 0xbc2cb802b0d32 0xbc2fa809d051a) (w 0x3bc23e409d8056 0x10ac27e85050a36 0x612069c0190f02 0xbdc069821b16c2)) (q (w 0x66c14987af0af2 0x3394077801103d6 0x332421040d38032 0xc1e40f87c9021b) (w 0xcd42838d3b0d66 0x23417b8b290a6e 0x1a8c0c2805f0436 0x5ac06985990b2e))) (q (q (w 0x3bc008819b03d6 0xbc6d18dbf19ca 0xa4c00c87af0056 0x7040e6408d813a) (w 0x195411f8ad90a5e 0x34e149819314c2 0x66c03b86551711 0xf8400a80d3195e)) (q (w 0x1aac3d78019082a 0xbc255809d0056 0xbda069c08d0d1e 0x5842c481858a5e) (w 0x16220c9c29302be 0x3bc32a82fd02ca 0x34c0c9819b00ee 0x274149802b005e))))) (q (q (q (q (w 0x163c297819881a7 0xf84015829302be 0x6401780d30b2e 0x64e04684ab013a) (w 0x66c03b86551551 0x165c1f0802b0326 0x27400c802f01a6 0x163a069c08d0956)) (q (w 0xa4c0af8161030a 0xd2432a81c682bf 0xa4c00c801500ee 0x66c657815e82c3) (w 0x1a942cb83e102c2 0x1a3c25580d313f2 0xac04e8019011a 0x17ec2e8402b805e))) (q (q (w 0x285c4ec408d83d2 0x2762c8862f011a 0x1a9407783590011 0x12a433d863b0026) (w 0x147401e8245042e 0x16442bd809d04c6 0xbe2004c02f0056 0x5fc0778be106b2)) (q (w 0x24017802b0b22 0x15e45f082f681a7 0x57e2c8807703c2 0x57c1da839f01a5) (w 0x98c01e82450012 0xac2c8809d0af6 0x285c6724009805e 0x6453f801101de)))) (q (q (q (w 0xac2c8809d0012 0x380427e4009805e 0x109432185c51ba6 0x2aec46c402b8dd2) (w 0x39e4359409d92ae 0x183c0cb8ce11b7e 0xf6c1d28587074e 0x141428380f100ea)) (q (w 0xac076811309fa 0x1ebc01780091ba6 0x1b4c04e891481a7 0xebc0bb88c8813b) (w 0x207c3e48e77021a 0x4366df8d3b0d66 0x2e744cf83350a0e 0x165c2cc87af013e))) (q (q (w 0x2d0c34c4113805e 0x9f427c8de70226 0xac3d780d30c0a 0x34e01780091ba6) (w 0x379c089c3451739 0x27a4302827d09f2 0xac3d78dd301a6 0x3b2069c02f0012)) (q (w 0xbc00480d3033a 0xbdc19a810c82bf 0x7940ce8169195e 0x27c01585071c02) (w 0x1ebc06982931b46 0xbc0af85990b2e 0x11c429b41618012 0x240b0817f89fa)))))) (q (q (q (q (q (w 0x352c0f2887e82c3 0x34c14985171c02 0x586004817f02c2 0xbf410d819d0ce5) (w 0xa4c70084f703ca 0x13ec52a806082ff 0xbdc17c81e501d2 0xa4c0cc41858526)) (q (w 0xebc4b989048327 0x36fc4148e7b13ea 0x66466488e68333 0x666369882b0f92) (w 0x24544778c9d11b1 0x33846df819912ae 0x2f6c18389728333 0x66e0cc8c031b7e))) (q (q (w 0x255c48a8a9b11b1 0x6646018dbf0336 0x5a40b581999a76 0x14040c9833505ea) (w 0xac3d7819d0c9e 0x57c2cb85990526 0x24069816102fe 0x105c52a415f805e)) (q (w 0x5fe7438e0082d3 0x5fc0b48d4b0309 0x285c1db8605068a 0x34c00c816102be) (w 0xbc004802b0f5e 0x19e410c84b88057 0x164431c848d0d02 0x2601780090056)))) (q (q (q (w 0x20843fb8dbf0139 0x300a015c81913c6 0x1acc1ce409d821a 0x165c0cc809d0056) (w 0x11e423b87770b32 0x267c28283350a0e 0x1a3403a80f1173a 0x36fc2ad85590d26)) (q (w 0x1ebc01780090aae 0x1fcc55d845e8057 0x1bf468482dd0b32 0x20043fe88030caa) (w 0x1de403980710036 0x1564349802b04c6 0x155c3d78dbf0ab6 0x1d2015c02f0012))) (q (q (w 0x165c071409d8226 0x1c46b386551a12 0x274131843d00e6 0x156c2ac86930056) (w 0x28a401780090aae 0x2601780090d1a 0x255c4a88c2f1249 0x8fc11d85888057)) (q (w 0x34e64782fe813b 0x34a071ca7f0021 0x1de03b8071052a 0x3c01e868d0d49) (w 0x28b41ae8dc30026 0xf600486df005e 0x1f0c55d88a1185d 0xf42cc859708be))))) (q (q (q (q (w 0x3c3f5801b0bba 0x370c6328d0f0026 0x28b43d7835d0c1e 0xbc58a86df0db6) (w 0x3124004401b8012 0x18dc684401b8036 0x6c2c88b27134a 0x241af8009005e)) (q (w 0x26b459f8b408037 0x65c1678a610b16 0x2d64495403d8b32 0x2c745a040d38c26) (w 0xe2086c197059e 0x2562089c00f0026 0xe1a0afc94d0bc2 0x19f20b0c3831c5e))) (q (q (w 0x5a613881d3043a 0x34f20bfc80d1b39 0x1c407941858fbe 0x3392079c05d0836) (w 0x251a0c9c477073e 0x1141f34199946e 0x228c5f8889e8337 0x71e74689588383)) (q (w 0x20220c9c1930a09 0xc0c60941cd96be 0x23c45af88dc83d7 0xaec6c18b8a843b) (w 0x9161d78920847f 0x376a131c4dd1101 0x9f61b18db31b0a 0xb7612c85df0cc1)))) (q (q (q (w 0xbae06f815505d5 0x33e217ac00f09e9 0x12ac09e813b0326 0x3c079842a8327) (w 0x3ce0078ce51a62 0x27d408f8e2b16c5 0x6fe2ee81bf1016 0x1b7a183cdf711b5)) (q (w 0xd7c58c435d9bf6 0xe6e516835d06bf 0x36d434789a71d35 0x1b7c28c8a2b0276) (w 0x14044d383a08277 0x3c4d087c7107e 0x1b6c1ae8a2d0736 0x1f1a1cdc13b0a32))) (q (q (w 0x13f4280868f05de 0x1b7c28c86db08f2 0x4ec1ae8dd905df 0x194c4d28dd88743) (w 0x4ec1ae839b0742 0x392423c8d288737 0x4ec4d6839b19f2 0xd7436d85190dbe)) (q (w 0x64c706413b9b8e 0x197a09dc13b0dbe 0x443f5439b890a 0x1b7a1d0c013001e) (w 0x27046b343b59c1a 0x34121dbc35d09ba 0x3ca1eaca791382 0xbd2079c0130022)))))))) (q (q (q (q (q (q (q (w 0xedc25586df0326 0x6fc496419386ba 0x1374653813b134a 0x4ee6f98a790326) (w 0x64c09d87b50db5 0x2704610413b994e 0x6fe09d819386ba 0x3e609180f91871)) (q (w 0x1c1c0a8874b03f1 0x10e418c8dd30cca 0x34f45b18cd70cd6 0x207c28a851314a6) (w 0x34dc3e987f30fc2 0x177422d832d0e36 0x546308854d0936 0x302c1e2879505e1))) (q (q (w 0x1f243ea87e30e2a 0x194a0fcc81f1042 0x7e2177ca2d05de 0x54466b8289050e) (w 0x29e4653891111fe 0x224c42f84e5125e 0x2514308845b1172 0xbbc4ac85dd145a)) (q (w 0x4ec4a681bf0cb6 0x5460df8079076a 0x4ec0a889a512a5 0x33e46ec413b837e) (w 0x4c694800f007e 0xfe0b182df18ce 0x4ba0a8c80f0d41 0x5460a88163857e)))) (q (q (q (w 0x2d420dfc0131611 0x308c36441f98912 0x27c46da4095812a 0xb7e28c86db1456) (w 0x117c12782cd03a5 0x289c5d4836902d6 0x202c4098a250df6 0x44c5768303057e)) (q (w 0xb7c3d98011114a 0x1b7c19a8095000e 0x1b6c28c835d0c82 0x171c6bc400786ca) (w 0x1b5c3478d3305c2 0x3c0df80071a0a 0xd7436f809505be 0x1e36d85190c62))) (q (q (w 0xfc0d981511c9d 0x4f45254007800e 0x12ac36f835d05ea 0x1c69083d4807f) (w 0xe12003c13b007e 0x19ea04ac219043e 0x3a52089c5fb109e 0x4ec003803f0c62)) (q (w 0x347c0c9813b1a3e 0x1f2461740078276 0x35b440f88d11192 0x162c01e859719ae) (w 0x1ecc4d685dd0d26 0x9f41d080f31922 0x1b7c4e081c307aa 0x2c1400d8b15017a))))) (q (q (q (q (w 0x183c0178a2d0dc2 0x3112003c0070db6 0x210c475403d8c26 0x33f4471403f91fe) (w 0x127449f40bd91ee 0x8e411e82f681e7 0x11d429f413b84ee 0x64e1fc893282a3)) (q (w 0x6ce24e849b124d 0xa0e1c4dd0325 0x16ec4a64003800e 0x43213ec953128a) (w 0x436348868d0b32 0xb7e37183150e0d 0x1e6c1d682ab050a 0xc9c4d442e1944a))) (q (q (w 0x1cca177c6c50d86 0x19840a98201034a 0xe341e441a59386 0x25240bb8a088403) (w 0x179c43642f18b2e 0x65c4e642f582ee 0x32e05d80ca8633 0xc0c4ae8c111205)) (q (w 0x2f9446c438d862e 0x1f242a289c502ee 0x5dc40d89c48743 0x1f245f288d9057a) (w 0x1a6c4ae43b58ec6 0xe361da8317071a 0xed636385ff1351 0x23641dbc5991375)))) (q (q (q (w 0x2c2c2f38949178e 0xf261f48af512ae 0x25241eac59113d1 0xe361c683a1122a) (w 0xe3456783c912b9 0x17a4674438d8f92 0xe34270895a8743 0x23f451c88f8871b)) (q (w 0x27604e8a7c8793 0x34421edc50b1225 0x178449b43f98926 0x22444ae4415927a) (w 0x2fe400381b2882f 0x10e66968d288843 0x2f1a21ec86d1795 0x1aa2227c6b312ce))) (q (q (w 0x1f40e4445f8d36 0x7a4638407d8116 0x3a146b341c980b6 0x44009800f09ba) (w 0xe40c082d11842 0x3e0088013001e 0x143a008c1770879 0x212c1da40138502)) (q (w 0x12542d084008073 0xed62fe86ca8303 0xbba23ec2bf0409 0x86413d40398072) (w 0x1c5c315857484f7 0xa0c14286eb1756 0x11467844b98d0e 0x1cc038800e89eb)))))) (q (q (q (q (q (w 0x1234214407180ea 0x174c42a867f0746 0x242440a88cc80e7 0x1b1c2918b3680eb) (w 0x13de1b1800e8747 0x3a27cc2cf11a1 0x31841a984fb9a3e 0x14761698a048a1f)) (q (w 0x8de36882370da9 0x602297c5ad198d 0x83413c4181808a 0x110e2ab84428aeb) (w 0xe0a2bcc3d71139 0x149c49e457b9316 0x18ec31c800e8b5b 0x65c2ca84428b77))) (q (q (w 0x352c1a483848b8b 0x17e424986788ba7 0x17d62e385868bbf 0x1c22fdc61312a5) (w 0x188a258c4b30962 0x322259c06104de 0xd24007413d827a 0x1906322800e8c77)) (q (w 0x155c2258a690be9 0x17d62ed89828897 0x2eb2324c3dd09a1 0x7c45db454f8a9e) (w 0x19561d686ea8ca7 0x211a335c44914d1 0xa7c26346738c2e 0x1e9c38d89c50cfb)))) (q (q (q (w 0x57448d46998f92 0x632351c91f1246 0x5643998299044e 0x2e4c2f581a4844f) (w 0x1ccc14d8226834b 0x1c2c5cd873d0ad6 0x1514284850d034a 0x257c619422782b2)) (q (w 0x1ba62d18b2c8537 0x1c237ec357190d 0x2e12399c4af095a 0x11e42ea47778c86) (w 0x12a465b47798ba2 0x1b9c1d487088f13 0x1864116865e8753 0xeac34482e0845b))) (q (q (w 0x15ac65982a7087e 0x15145108a2515a6 0x2e6a170c2bd02ee 0x341558285062a) (w 0x3a21fccb3054e 0x33ca319c6330c6a 0xb346b247958eaa 0x2c740598d628f5f)) (q (w 0x65c2ca8b411866 0xf842398a2e8167 0xa5614a807088e7 0x9e23b8c7850ee1) (w 0x9e61c18389047a 0x13ca1c4c7850fc9 0x299a176c2ed0ee2 0x1dc648f891d1c8a))))) (q (q (q (q (w 0x3465982df0555 0xb7e4e288f2801b 0x14f23dac26d1b2d 0xd3c2bd85210926) (w 0xcac09f47c3829e 0x53c4ef8d60827f 0x1ed4209800f016e 0x2e9c0b64413829e)) (q (w 0x47410b8331051a 0xd3c3e18383070e 0x309a08ec413029e 0x4740078331891a) (w 0x26a208ec14f0f6a 0x2bc462413f827e 0xd461a8834511b2 0xd440578c811189))) (q (q (w 0x104c36e88d88827 0xd4410b8c5503e6 0x4741a883870706 0xac208ec14f1186) (w 0xbda1a8c28d03e6 0xa341bf8351041a 0x2e2c15d811c86a3 0xdfe0ae88ce823b)) (q (w 0x35c2209c5e111a1 0x14ac10346dd8a8e 0x7743a9879700de 0x1b34004479788ce) (w 0x5d40b781dc8013 0x10244b5874d0dba 0x1fcc3ef89b7188a 0x21cc45185db1576)))) (q (q (q (w 0x3644109833b067a 0x5bc00488e282df 0x33ac6c888eb11b6 0x176c55d87f50dea) (w 0x24a429389348013 0x240c14088ee82df 0xd561aa83848427 0x1b76484833911ed)) (q (w 0x1ed646282811185 0x269436f8be709ed 0x236400989488f87 0x1f1e4778903122a) (w 0x23323f2c1771389 0x14844c547eb893a 0x1ca614087288ffb 0x135a204c4091a8d))) (q (q (w 0x39444614801817e 0x113a183c8e9060e 0xbd440f444f8bce 0x200e15e8975062e) (w 0x32e25782d10195 0x113e28583af089d 0x1a3c60680870195 0x12be1ee88748197)) (q (w 0x20162ac855b00e1 0xba407c2cf18f5 0x16ec2c64827876e 0x26bc17888d8907f) (w 0x25c2178c5a312ae 0xf6455888438e66 0x29b4399484b8b2e 0xb4405d8bb10d2e))))))) (q (q (q (q (w 0x81418b8b6e909f 0x20142be80b4840b 0x15f62cb86ac816b 0x213c49682d10ffe) (w 0x201656789548fff 0xaaa42cc02f1271 0x30041428875974a 0x207c51f87630e6a)) (q (w 0x24e424e8c8b0a16 0xaf40bb84c5005e 0x223c42d88e9062e 0x243c3ff8943116a) (w 0x131659e88d3100a 0x36c4c3480585aa 0x13bc58d8c290416 0x1d9c3e2818b078e))) (q (q (w 0x1a2c3fd87d30f0a 0x15141408b910e52 0x142c29384a302ee 0xe1c19081f28d17) (w 0x26cc1a283510562 0x216c0a78aa70d16 0x25544a188b5111e 0x255c46982d708be)) (q (w 0x13144028c09125a 0x131453c8c470ffe 0x2ec21a8c7ff10b2 0x4a4496845f8196) (w 0x1ffc017893906a2 0x4a64aa890f12ae 0x2b449685271bbd 0x23f414682b3174e)))) (q (q (q (w 0xb4409483350672 0xd44549881f0f5a 0x24e44aa850b093a 0x243c4ab87ff005e) (w 0x3024496412991d2 0xd4448f812909b6 0xd440658af68253 0xd4448f85cd0252)) (q (w 0x1ffc1a88ac28197 0x182065c0cb0d36 0xe0c1c081170432 0x33fc362812988ae) (w 0x6246684351864a 0x26c03881f5026a 0xd443468a0312fe 0xe041c18575041a))) (w 0x317440383251652 0x190c3a3409b868a 0xa4c14a4135801e 0x313))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(3,2089179),(4,38387564232379921900978217),(5,869299193029902486),(6,3434418217380709389604490785230611569684037636),(7,13825851550),(8,4612172440176251281449),(9,3800398610091699773481),(13,16711901371),(14,127006546550953),(19,139104395731133),(20,2545889393294543290374),(21,13135225826743653302398),(22,14093884489945752018975),(23,16711991515),(28,139104597401787),(29,118210520432791),(30,1630372891680661578),(31,74960263567918360152178708),(33,17717329929),(35,1080933733517140009),(43,15089778950057228369924),(44,1751954682080706564),(48,13691617436),(55,14942214005766452543494),(56,13020446866),(57,40047821170884990747089190730161537180),(58,93095331755526077289029685),(59,70729318639943150436868250),(62,72542633555358405973295240),(67,13423149193),(68,1121509569463656606),(69,1400997),(70,8892402629447102455981),(72,594269556538370445468379701408),(74,1067459227310989472),(75,1269909),(77,9335133471323024982194),(78,8892375605650315149487),(79,16712114228),(83,841882645990182238463346311186),(84,13577794518136765923436),(85,10470203538),(87,1080956278068961333),(88,9335137999664952705217),(89,1085494516138786985),(90,1049465722005807314),(94,14020507383000996872282),(97,13960208543),(98,828750303037915272),(99,900812295189479572),(101,16712073328),(105,8634040106776013971567),(106,8892402629995650359469),(113,8892375605648972603550),(115,13422764084),(118,1044962122311262374),(121,139652607492179),(124,2877899259225303023622),(128,11806208975238511067165),(132,1035946125419937942),(133,136901748449449),(134,136905641222313),(137,8892402629447505428653),(142,92367097372712),(143,1711473419906547771),(147,210015244001311),(148,8744752092571600650424),(151,14362288180),(153,125731753507048062728749078),(154,71032952232065437472768158),(157,58035376159544913910137000),(158,860288694636241044),(159,9335137990316217794720),(160,158331889238044),(161,1297071879269629980),(168,16040714400),(169,195720317820963),(173,11363505128569255116836),(174,69827377897575),(175,1135043461243666541),(176,76169447934720286024532124),(177,117655864877113),(179,71939794188730202393526444),(180,596759038582046463027678879880),(182,117659019452456),(183,8486484176281428344927),(185,528167416438781947352555924246856848244740),(189,10773132750418941878306),(190,120960239280285),(191,623992508158930120806855573560),(192,132504641650857),(193,15906152610),(194,15385080012813586194474),(196,13020651699),(197,1612358492499599401),(198,1324083581899038754),(199,1324114368627269666),(201,9372081028507381710934),(204,13209003790334295916614),(205,70126184003807081819349161),(208,1035923583082487970),(210,500954797045618510128357145979593173368836),(211,14429986964),(214,10920765254751643549704),(215,1342130966160039973),(217,14631485523),(223,1080977171944816752),(224,162738995658769),(225,9372081028507381710969),(227,76171477274750967471865924),(228,9335124487216131694765),(230,1697910941091848245),(239,6369414459848786694579663816376346),(241,11363757365882918445097),(243,9039976582587138564269),(245,544971292999589929),(246,14094370921041806483550),(249,1080961228892078247),(252,1044948926493917353),(254,864788446912536744),(255,1342132618984276011),(256,12027664488512367419461),(257,10994736877532027912235),(258,172884212901781024479055441947709266771972),(259,1486240109874995269),(261,195721459155021),(263,1071985919098699949),(265,139650460008499),(270,15237875398273703493696),(272,93095921943215958399606837),(275,151404399075434216276332814779799308424236672253120013204962983940),(278,111234383782268798545707087),(281,1720571878760570927),(283,210015244501039),(287,7084405504451002966073),(289,1062978719843868847),(290,136352864600133),(291,113262516822174),(294,1022656044101540738214270124036),(299,4464382312605236477972),(302,11215908654132681343016),(303,11216124826914795126824),(304,6166585413865649138679527527186440),(305,14362288135),(306,3615931169354604257321),(307,16712081609),(309,8892375579808369025160),(315,864788446912544936),(316,72542670466868098928804000),(317,1080994215583162542),(318,108208011521562439939194918),(325,9039990093386020774063),(333,8560329690579155099798),(347,118210453553318),(362,136902688121001),(366,13577312605488443564077),(367,13134982602667833376804),(368,8458019840017839463390751219564548),(369,1144042963648503860),(373,427441509965115563361383630296997228150802),(374,1866207013408813317691601699815450),(375,139104597409979),(376,59155798168465128156096386550675259517),(377,1080992568865448047),(378,127244054709397895025958953),(387,594269254159269503036176212020),(391,7646782895129759473395760938139652),(392,13959954525),(396,1040455773166575785),(397,120960239247517),(404,139101912670395),(406,1878059875398467634),(407,4685968426419324624922),(408,16174932161),(415,202318529044497),(417,193137991266184144307630505990),(421,14020579443897663463516),(425,140203504705711),(426,9408708775685859311775),(430,2089135),(431,140201558499502),(447,8486258948471169884200),(452,2974043),(454,1896155089556021301),(455,9371999949412451016790),(457,517250301749753892078388006708163721084932),(458,1558297154291458074),(459,126034132625999394608021571),(461,911225422852347127172663181384),(462,138549740404773),(464,14315182367881767813124),(465,139104597401788),(468,7971157823259966379557825250639876),(470,229253677752355),(473,855785096216961195),(474,9335151508813493272732),(475,16711999657),(476,13691822274),(477,16175038671),(482,1612349146651091011),(483,13208440770560141221967),(484,108207716328594869120974906),(485,6369414459848860486064506487029797),(486,12027736550504854519879),(490,136905372786881),(493,1135012665455501376),(496,963883583378350274),(497,68726657818669),(498,1896144101419352137),(499,70126184003807081819349128),(501,208915598319661),(502,1085496718383702214),(505,15637995717),(506,139104395829441),(508,72846488539932025062523048),(511,1044945627757691016),(516,17780270328602092265278209970992627716),(521,1053934680170930216),(522,1135035763588440154),(523,1144052859521712237),(528,14362329171),(529,932356736383549611),(540,72846303932862655343345815),(542,4612172440176251281444),(543,51176677484931045096146877122451914756),(545,1085496718383702182),(547,8633941019887630368831),(549,8744815164409612288203),(550,9372081025201866506308),(551,4612194975217959215145),(559,16711868616),(561,210015244394575),(564,1071984270166999215),(566,136905574113481),(569,72846340884911893784314032),(574,69787045954249329315338105120217939972),(578,1513254010252525640),(587,14832672962),(591,1769960285570908164),(592,1720444883556851791),(595,14647124667723489001476),(596,15906611389),(599,1071984270166909123),(600,14698569890),(601,918840439473512604),(604,3992006271094770016178314993566865554625576964),(606,195718640074773),(614,229256563843149),(618,968389381894717602),(628,106115221323912),(634,1121510669915029673),(635,140201558532270),(636,1121524962491711528),(637,140203504550046),(647,17114685633),(654,1085473625820438688),(655,572019282264277054),(663,37782916783066031587999818),(664,196819494387719),(666,8154402239017366552752),(679,1878057675569782834),(680,118211594436770),(698,1080961229026320552),(700,8892402627248079364297),(701,9334971341736640970912),(702,136904701452472),(703,1080977173689917599),(722,128657222615113),(723,138552828035196),(724,9372081028507381481530),(726,9298140867695691423831),(732,8892393607402762928297),(733,132507192058014),(737,208915598319645),(738,132506923622569),(740,105015709786248),(741,109963645739066),(745,7527140879617729233055),(751,1085498367852478669),(758,1720444884227596335),(759,14462675240287337824262),(762,4464621033075925188664),(765,9150665994297548857451),(766,139104127639708),(770,138554573168874),(771,71939757254703061325463722),(773,130307833176236),(774,138554573168797),(785,106115489988777),(792,17114734827),(793,132507192090782),(797,927847638929727662),(799,970579147049783329211019296774),(800,1076489519061647518),(804,127008023134403),(807,127007486206115),(808,195720250826797),(809,1058449279075770522),(810,1032561981677167196013498253316),(814,13909408017268712341533),(821,121510666264775),(825,14093884491596093415511),(830,102762089237485598804434981),(844,127243058490654418304270389),(849,9298240003517442941000),(851,136905573867689),(861,4612172461069388251196),(871,752167665607172152),(875,139104597401793),(878,8043645209528924586047),(880,17114652847),(881,14351864145614343290884),(882,195720318304329),(883,14499438098204019703812),(884,139104932667561),(885,14647012050793696116740),(886,14942159955973048942596),(887,14794631044877875544068),(888,15089787958356128956422),(889,544994935116857380),(890,3449209),(891,19932323896),(892,3514709),(893,3547457),(894,1058448728716075162),(897,3252489),(898,3318025),(899,14315015698961427202052),(900,14499483139698522718212),(901,14610163604140780027908),(902,14794640053176776130566),(903,14942204997467551956996),(904,1053952272357073005),(905,14351918195407746891782),(906,13355951675504417628234),(907,14610172612439680614406),(908,233103042428978),(909,231453774987314),(910,235235811468354868127023104006),(911,3252501),(912,495455339551440964),(913,3219739),(921,14430134434),(922,231452701007907),(923,111228259710937055728861236),(924,3186983),(926,3252519),(930,3449129),(931,71939646596776409353797790),(932,3547433),(933,3186987),(934,3219755),(936,29231214808626033813761762493379106538569716686866),(942,3514711),(944,14429986952),(945,3449141),(949,3383611),(950,3416379),(952,945858734197184459760557088840),(953,3547451),(954,196271349284926),(955,8671010170416655884454),(956,1062978719843999914),(960,138552223989949),(961,3383643),(963,3416411),(964,1085498917742157984),(965,3252551),(967,3514697),(968,3187019),(969,3219787),(970,7870367241694312064053434992885792),(971,172879228499638258845803380607088704225286),(973,229254751731762),(975,18776927656597554358921924727409786884),(978,3416405),(979,3449173),(981,4464364296557258113044),(983,104464947396767),(985,927843789497942074),(986,102265856090152),(988,13135162773048992120900),(991,117661166936116),(992,208915598811196),(993,2089201),(995,76775275912596253299425362),(996,3449189),(997,187473309761572),(1000,486442641329258546),(1002,3449191),(1003,3481959),(1006,3383659),(1007,3416427),(1009,3481963),(1010,1603335348313038889),(1011,14362288145),(1012,131957099700276),(1013,119858042396712),(1014,63473212942080005790860637184259653638),(1016,1139540461050355891),(1019,3481969),(1020,14698602694),(1021,227055728476210),(1022,139103053553853),(1023,136905305677936),(1024,14430027935),(1025,563012080190791721),(1030,563016481458847800),(1031,136905574113449),(1034,1387144423317872681),(1035,11363757331797856657449),(1037,11363640238757300838436),(1038,76171182144862937689981130),(1042,3137905),(1043,16711901353),(1048,14093884488297558319163),(1049,1711436583984963613),(1051,309514631197416005069053509673),(1052,107605761626473150496022564),(1053,1121528812192407710),(1055,8892375605648435757214),(1056,1387210943570026501),(1057,127008023060642),(1059,1720444884026613847),(1061,136904701567177),(1063,16711999703),(1065,1603350194001715241),(1066,8781708649255677542556),(1070,50516668086735677387039559220268965924),(1072,13087637669),(1074,1053959968133062742),(1076,139103053766828),(1078,15532644931812305838116),(1080,4169446090902021226537),(1082,3434408688477332057372033722286568489447636996),(1083,131957099831405),(1085,195720318378052),(1089,14094177265705657548852),(1092,128656283213930),(1098,1612358492768493606),(1102,8892402627248079315142),(1112,1080969471201878075),(1115,1603343596931948585),(1200,14430126278),(1201,8560329705973257412771),(1202,4464553463685533098037),(1204,11363739320698083385380),(1205,14462598659850004201478),(1206,1582191371073917402547305542893572),(1208,127008023134409),(1209,1711436585125814325),(1210,1711436585461358645),(1211,71032730672951778725888163),(1212,15532721519394854182953),(1213,1724932538856071221),(1214,1541626551262151142884897198227460),(1216,15435849780),(1217,4464621033075992297528),(1218,855786745484386458),(1220,4686017990754640027704),(1221,139101912703165),(1222,139104396091548),(1223,132507057873052),(1225,1144006672784990245),(1226,1099007517198532786),(1227,3481957),(1228,486442641933279282),(1229,38387453497865138430525490),(1230,7121289991998116454554),(1233,139652339056761),(1234,17114734799),(1235,139104597156043),(1236,16980353196),(1237,1630363545428901930),(1239,1144052859925217332),(1241,9372026955617991974970),(1242,1085496718316355754),(1243,1630365194897940522),(1244,1071985917487964323),(1246,8892402629447102578844),(1247,1769969080590188548),(1249,195720318345252),(1250,195719647010852),(1251,3383655),(1252,11363757331797856657444),(1253,15121510078609214046209153087049875460),(1255,4685981958111276711986),(1256,229254751617060),(1257,16712106177),(1258,1387139475112869893),(1259,11584848046354197815322),(1261,14832697541),(1262,195719982514212),(1264,544996034964029478),(1265,3383679),(1266,3137913),(1267,207266465562686),(1268,16712007873),(1269,3800335559696916586537),(1270,31132348864501445294366740),(1271,117660227125299),(1273,4058747620859629346866),(1274,3416445),(1275,2089303612203088261587729672962052),(1277,8855473100951147896918),(1278,3481897),(1279,1441187618913452049),(1280,1085498367919382704),(1281,106115422945430),(1283,1720444884227965007),(1284,1603350194404778020),(1285,8892402629444485013660),(1286,210015244378174),(1287,563016481458626613),(1288,27649843256),(1289,25703686200),(1290,1603343594918682665),(1292,127008023060630),(1293,136905574195401),(1294,4686017992406457630776),(1296,3416421),(1297,572023680512278584),(1298,3416373),(1302,17114652879),(1304,1071984270166999209),(1305,1612358493171146790),(1306,196819494158374),(1307,196819964190790),(1308,1612358493171146822),(1309,37782326334113491792052244),(1310,1117005970104868984),(1311,37782326334113491792052260),(1312,96718529974004236287385648),(1313,1720444883556876367),(1314,544992184458739750),(1315,208915598811228),(1316,23892639749),(1318,71939794188723605458084010),(1319,11585118262331840045082),(1320,1040449724778602654),(1323,1612380483202375750),(1325,13171245515396144726036),(1326,4683329375904596346736868658192375191793876996),(1329,32341459169572859542913065),(1330,1071985919501590726),(1331,1720444884228071486),(1332,119860459299015),(1333,128651249950725),(1335,1040455772024987687),(1336,118211393167510),(1337,14429962424),(1338,968375086901174435),(1339,210022760964190),(1340,2089153),(1341,106114617516192),(1344,1896077572711030825),(1345,869299193633906854),(1346,12953469087),(1347,8560329682882036834440),(1348,14430126239),(1349,1663173),(1350,3984938108422833217577),(1351,470968576149796767899684002923542193684484),(1352,563012082405703748),(1353,1711436584052072501),(1354,208915598762076),(1356,7343049350197241128486661276581930),(1358,208915598762044),(1359,23891632205),(1360,1603350193397932105),(1362,1607853793696514108),(1363,16711614643),(1364,130857387475107),(1365,1612358492768493638),(1366,131954818097264),(1367,209463542431794),(1368,127558852591779),(1369,11585118260682169860122),(1371,9335137999663073337517),(1372,1720444884228071518),(1373,13577312605488510672937),(1374,89464679908407982143356936),(1375,1603338096756564009),(1376,11363464596172608708628),(1377,1121530463741853896),(1378,1144042955796766823),(1379,107605761581434954997710884),(1381,3137895),(1382,2040052),(1383,2072825),(1384,112162871017627),(1385,1603340847884443689),(1387,4169446102448839639090),(1389,15975132595802635272200),(1390,563016480049299512),(1391,563016481123303480),(1392,209465488818270),(1393,8338856165655300038814),(1395,15533275520426828382258),(1397,1053937981860438183),(1398,206716306726965),(1399,1711436584052023349),(1400,1121502422839460000),(1401,230905831194684),(1402,139651399532613),(1405,1711436585461702748),(1406,1135017070213529724),(1407,1720444884026400827),(1408,1080978823360110792),(1409,8781695141208057520291),(1411,210019539738734),(1413,1603350194404778057),(1414,1657393389933281360),(1415,196828621234246),(1416,96718234826099056733134880),(1417,8892199941622730186912),(1418,17114685671),(1419,13577312604387119996969),(1422,70126220951329077441478822),(1424,15705358435),(1425,17114710203),(1426,9408924972659376513193),(1427,140203907309743),(1429,16712106041),(1430,16980582632),(1431,15385025941027131113508),(1432,127006345027734),(1433,13577366650333441122384),(1434,112712828297402),(1436,8523364145387923792022),(1437,1720444882482872351),(1438,16711753897),(1440,1040435979876712617),(1442,196819964190758),(1443,1085498365570457769),(1444,136902688047273),(1445,905331286368460871),(1446,7010609527555859161245),(1447,1058450378654703779),(1449,486447589735604274),(1450,544997684500004920),(1451,7010609527555859275949),(1453,869299194305052829),(1454,136905372475561),(1455,1860040527677186101),(1457,1711436585461702716),(1458,11363613216609780801565),(1459,8781690628811129479370),(1460,9335110951675620638893),(1461,314470019054511214022864887861),(1462,869299194036461723),(1464,1144046262788341919),(1465,905324691513933972),(1466,9372081028500267327591),(1468,13577312605488510902349),(1469,1085497268139319472),(1470,1139544862318485692),(1471,38388006967748489812336681),(1472,860257355937202232),(1473,14765654209),(1477,105564391546937),(1478,126458199302230),(1479,1747441190875791432),(1480,1878054926186668085),(1481,1603343596663513133),(1482,206716306628649),(1483,21103076649220553042591711637287256068),(1484,8892402629995650326701),(1485,170849024859902946555495235588),(1487,13577312605486631624745),(1488,732949363068074816991870132232),(1489,139651399532665),(1491,118210252177586),(1496,1761490),(1497,569483248557709473859642834972),(1498,206721072300153),(1500,1603340845871177769),(1501,1751945887061426180),(1502,1855551773201891388),(1503,136352864600151),(1504,93090719578555914608091186),(1506,23891640325),(1507,1603340845535633449),(1508,10921224623563372568612),(1511,11363487114170745634845),(1512,1387141124581662749),(1513,58035449946521208748359848),(1514,1035933475532488761),(1515,231454378844210),(1516,128657222557782),(1517,8855491103255029473344),(1518,115461271246285942704291899),(1519,195720318099492),(1521,136905574121529),(1522,16712081577),(1523,17114734767),(1524,11585406543835483824178),(1525,10920972421984172711972),(1526,1121530463808725176),(1527,136355146301539),(1528,1333096279584350225),(1529,4612172461068717097010),(1530,16175038665),(1531,1040449725517078678),(1533,16980582593),(1534,2007255),(1535,102266125508775),(1536,15532464787827211018276),(1537,1144046262451822644),(1538,1080990362929848372),(1539,89464679908407982143356964),(1540,16711868609),(1541,195720318345284),(1542,16712106153),(1543,1794263),(1544,139104597450939),(1545,544968544220520489),(1546,544994935116832809),(1547,1711436585461260333),(1548,106115490054320),(1549,1062978718233223331),(1550,9150639029325103300719),(1551,4464598513424896770089),(1554,911225422852347127722418962480),(1555,1704129),(1557,16174883009),(1558,1071986469458690091),(1559,195720653922377),(1560,93090719515503320600297508),(1561,1040432680939102358),(1562,1333096279584350215),(1563,1071983720075411631),(1565,1802433),(1566,1053954476615459010),(1567,1720444882952659003),(1568,1053947873505157184),(1569,1711436585461309493),(1570,1630365194897940554),(1571,16711688244),(1573,563016477834649641),(1575,1657439573716639852),(1576,1720444884227678255),(1577,1116998264529788969),(1579,138551887888505),(1580,1761478),(1581,15503909065),(1582,9334921800491271078058),(1583,202317723713553),(1584,17114341535),(1585,109964048670784),(1589,14021128846211247677481),(1590,117572721930475793989894150),(1592,9335124487216131555484),(1593,1630372891680661546),(1594,136905372541112),(1595,1878060973500547109),(1596,7748194932568920649095976520384518),(1599,1704095),(1600,104466155503782),(1601,38387564223372725196677199),(1602,13208364209366475989071),(1604,792374714829109685930913316909),(1605,208915598630972),(1606,11363464596172608692259),(1608,131405465313438),(1609,69520245192325589634400406),(1611,106115624304816),(1612,176480005750844),(1613,37782916652445147639250992),(1615,14429987003),(1616,1080969476504428716),(1617,1720444882751512638),(1618,1135037411111706780),(1619,2089147),(1620,1085498367919587535),(1621,752167665137139768),(1622,8892402629997261094961),(1623,12684951717),(1626,1085498367583994025),(1628,14093884491596361850967),(1630,1062978720179380399),(1631,495455339551465542),(1632,1819479540909793314),(1633,107605761446326966176481300),(1634,572015983460925502),(1635,208915598770267),(1636,195721459228708),(1639,869297544769192102),(1641,14093884491596361637947),(1642,1657386792527847503),(1644,1720444883556638767),(1645,1040437629546807465),(1646,563009331411722281),(1648,76171182126824895787532398),(1649,208915598417949),(1651,1139544862318485724),(1653,206716306726953),(1654,1720444882952658975),(1655,139104932954332),(1658,10940022933),(1659,11363568181163262910514),(1661,8781713157805590405283),(1662,1711436585125765173),(1664,1116984524862701608),(1667,128651249950772),(1669,17114767575),(1674,1148554810620690556),(1675,134704604504265),(1676,579387977797812130688010534940),(1677,1121502422839558304),(1678,945882908765365463143800045599),(1680,17114685615),(1682,9039976582034362949807),(1683,136901949874342),(1687,1080969472074686528),(1690,102265856147493),(1691,4612172461069388365874),(1692,134705678311625),(1694,13355938164705535516714),(1695,495455339551580233),(1696,136905372541121),(1697,1607854893543809086),(1698,16174932128),(1701,112163139592379),(1702,4605276765550311644441555680910001317462802438),(1703,2040040),(1704,210564597424181),(1705,16712081639),(1706,4686036004055584088123),(1707,139104060408019),(1708,8781713157804248031390),(1709,1693471115756355649),(1710,106114214707348),(1711,72846488553457668425375913),(1716,9408879927314972172446),(1717,1040449724778815679),(1719,1076489519061254295),(1722,1085497266528575663),(1723,574474002033296809599849275558),(1724,1139540462862434497),(1725,106115490078874),(1726,8781690634858913095846),(1728,1040442027928871081),(1731,114857324944418279247003774),(1733,2089175),(1735,1697919189106729001),(1743,9150666053124642177132),(1748,13135135749249117954116),(1749,131955757547603),(1755,9372063014105919062136),(1757,13872915419314231648342),(1759,138554573144173),(1760,113262516986019),(1763,138552827412601),(1764,9372081032906099441784),(1765,1711499815500619836),(1766,14362935417),(1768,139654621479038),(1771,940911205944674543591858061438),(1774,139652339662974),(1776,8855401027966698774649),(1777,94909827262544455701856282),(1778,9372081028504428544124),(1785,128657222738026),(1791,138552827412563),(1793,113262516879511),(1794,132505916743873),(1799,8707921672961711890605),(1803,13020446871),(1804,873802793261252770),(1806,9298240003516906070080),(1807,104465551401126),(1816,1144019866925080633),(1817,104466155413658),(1818,68311282479222263150575779),(1819,8486367067297953923135),(1820,106663500800151),(1821,8855491099959246184554),(1822,1080966176425631856),(1823,117660630065216),(1824,13577366650333441122352),(1825,115461049885357062149365854),(1827,14094177265705657679924),(1829,13825851543),(1830,105565599539261),(1831,117660227412026),(1834,1040435979876712623),(1837,126458199482470),(1838,4259929638372363518329334689455885696635027460),(1840,1053947874310463552),(1841,1058450378587398298),(1842,9372081028500267327595),(1851,1603410121479520324),(1854,126457259958374),(1855,15532464787827211018281),(1861,1116998269093740605),(1865,11585118262331840045098),(1866,131955757621360),(1870,109963646017594),(1871,132505178308764),(1872,108207716346633456886612006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d6690836309f5 0x242214ac49d1211 0x5407a435187b6 0x3d600b80f4802b) (w 0x1c200bc0170155 0x26403840ab8522 0x3c607880708133 0x1c2075c0eb00e1)) (q (w 0xa3c055407181ca 0x1bf2072cd810157 0x12b43244291851a 0x1de075807688af) (w 0x1362147c28f14e9 0x151411644ad8e66 0x13160558e18845b 0x378a0d2c0550349))) (q (q (w 0xea227dc12d0262 0x26fc2b4856702e2 0x7d60fa86de8753 0x17363428689165d) (w 0x192614280a3054d 0x172a345ccab0571 0x15f447945cb9a82 0x172c4d984db11f2)) (q (w 0x23e408688c48b97 0x27c47e89b31006 0xb7a086c69b1202 0x34d42ce82bd1036) (w 0x4345f286ad118a 0x2a4c40f87c90ec6 0xb442e588f11c9a 0xb7e34d8901013e)))) (q (q (q (w 0x142c47b8d53005d 0x23c22e5c69b1202 0x141c2e5810d1876 0x2cf4479410d85be) (w 0x23f440184db118a 0x1eca16fc8f11202 0x1b7c36d83630c7a 0x43453c82df17ce)) (q (w 0x23fa086c69b013e 0xcec36942df89ba 0xcf459d45cb8c3e 0xc4c0bc88388dfb) (w 0x133472e43138bd6 0x40e08187948e53 0x1c4a05cc0b91431 0x23d2237c46f0456))) (q (q (w 0x2b343b3cd8b05be 0x53c16483868f0b 0x1e1434d87668f2b 0x5c42e683ac8ecf) (w 0x1f2458588f28b9b 0x240447e8975103e 0x200c4628b3d11f2 0x1aa23c2c8fd1202)) (q (w 0x136c47a47ad97fa 0x20166858acc8f67 0x201e47984db11ea 0x201c50d878511b5) (w 0x1d9e4e988f10ece 0x1d9c685810d11e9 0x26cc56789008ecf 0x23cc08682d117da))))) (q (q (q (q (w 0x1d9c47c88f509b6 0x1e1616887ac8ecf 0xf643fc47678ece 0x14b62968a068f5b) (w 0x23d23fccadb0f9d 0x213c3d9480792e2 0x11b43d9c8f30ece 0x434403481b8ece)) (q (w 0x1d9c3d9881b0d1e 0xb7e47a82df021b 0x322a3b3c5631861 0x53c28e47b3862e) (w 0xb7e5fe82de900f 0x2ffa40dc52b19d9 0x18bc34684430226 0x50e09381429073))) (q (q (w 0x321242ccb1d0561 0x16e2314ca430c52 0x5241aa427184e2 0x21fe663893686ab) (w 0x223671c813901e9 0x5644681390029 0x122e2c9848b0cf1 0x178448682bd1a0d)) (q (w 0xaf4476488d8826 0x223644688d71226 0x3a448c4df02bd 0x2bf21a6c34d069e) (w 0x23b4160815f1a82 0x22664468dbf11ae 0x1692450c5e11239 0x228404387610bc2)))) (q (q (q (w 0x341c160815f1a82 0x22644468dbf0826 0x22362f0892a8b4b 0x17cc45987291281) (w 0x17cc68c48998bc2 0x258c39948a58bc2 0xea45dc4d10d26 0xf741ef80bf01c6)) (q (w 0x16ec257803a81c7 0x22841408836895f 0x1a342a18a1b1a0e 0x20de2098acf0b4a) (w 0x196245fc5e11281 0x12b248bc67b16f6 0x21dc2c983d91562 0x247c05f84ae923f))) (q (q (w 0x21dc2c983d91562 0x247e168857c895f 0x1da4afcc1311f5 0x1374446496386b2) (w 0x247c357815f095e 0x57c26f84af9142 0x51c06649678d5e 0xfa404380b705a2)) (q (w 0x16ec25783b712df 0x261e43b896712ff 0x2e024bfc97f10ed 0x161415a82b90576) (w 0x261c44680bf0c1e 0x105c4bf815f0b76 0x161635788770c6e 0x16ec4c388011119)))))) (q (q (q (q (q (w 0x2ac2c2480190ee 0x20044c3888d07ba 0x161455484ac8b0b 0x15642c748018176) (w 0xabe554803b055e 0x38c4bfc69309a5 0x347445240e38b12 0xd2c50686b10882)) (q (w 0x19744fa89e30df6 0x1a8440588091026 0x197635785a51cc2 0x165432e859102bd) (w 0x38c32ec8770d5e 0x67c1b08357082e 0x161443b86af0446 0x38e4008d6b066a))) (q (q (w 0x2fc2c2897f0b11 0x20041ef80e3001e 0x16263998a888447 0x38c0078223033a) (w 0xda2111c80107be 0x27d437d834b0d62 0x1a84128880b1026 0x57c20985a50cba)) (q (w 0x105c11185910b2a 0x38c007836306b2 0x1abc19a8d6b1cc2 0x38e40083df10ee) (w 0x2fc598873309a5 0x2ec15c422381c6 0xf74055822314a2 0x2ca071c0e31002)))) (q (q (q (w 0x32d434a8967059e 0x38c446858510ee 0x16142ec8ca88447 0x3a128c8770b22) (w 0x20dc0cf810d12c6 0xf8455485870b1a 0x25bc007434b8b22 0x9441a5855908d2)) (q (w 0x12bc1f488770b22 0x224411180e30b0a 0x38c44686af095e 0x88e2b284c681c7) (w 0x131c3d489971b51 0x2f9404384e90142 0xebc6a082d7093a 0x21dc615871084a3))) (q (q (w 0xd8e07188be8697 0x22621f0c4950b71 0x2c841b1853114d6 0x9d41f0441381c6) (w 0x350412888a087c3 0xbc20a850b10ee 0x1abc1a5815f01c6 0x22341f4845e84a3)) (q (w 0x26941af434b89b6 0xcf468e435f964e 0x15dc11a8572895f 0xd2c270815e846b) (w 0xafc683434b8d5e 0x1a842c2c2511cc2 0x1c4c02881028b73 0x27fc23e833d114a))))) (q (q (q (q (w 0x21dc32d83171526 0x27d437a8a6b0be2 0x336440986fb1016 0x2c841b186290a62) (w 0x398440887d701c6 0x16e440489e304a2 0x40e2c281a31a0e 0x27d41288ce31cc1)) (q (w 0x32b223ec5b91016 0x49c369836f0c1e 0x11f43148413067a 0x176435781030b4a) (w 0x39841b180e31642 0x20443eb880b04a2 0x204c37d880913c6 0x228443b84950b72))) (q (q (w 0x20cc20941038696 0xc31484151036 0x27d43eb89e30206 0x16e440588111012) (w 0xd8c0718b210d5e 0x38e1288e610d3e 0xd2c450849518fd 0x93c33f410390ee)) (q (w 0x2694081800e84a3 0x38c20b887706ba 0x99c43b40e38d5e 0x38c0af834b1142) (w 0x337446f40e38d5e 0xea081c8c9120a 0x2094423434b8ab2 0x2bc46e435d9576)))) (q (q (q (w 0x504028820286c7 0x1cac3a682e705d2 0x1c4c4b580f916fe 0x96c37e861d06da) (w 0xd8c72683070672 0x1dac37d8c51188e 0x21cc40c882313c6 0x2bc47088c31146)) (q (w 0x47a101c10d1c7a 0x2bc04f820313a6 0x4343668de50bce 0x213c4d742039c7a) (w 0xd345d343078d9a 0x21c5fb8a710d2e 0x2ed415d80bb0ec2 0x26bc18388eb0d42))) (q (q (w 0xc1e40f86f50d9a 0xd8e47187ad01cd 0x179c36689af198e 0x311c18388eb11d2) (w 0x23a42f38307023e 0xdb61258e02860f 0x4dc2448495037d 0xd4429d853712ea)) (q (w 0x1fec40c86b90a0e 0x345459080e31c9a 0x1b6c36f824b000e 0x1b3440284210d36) (w 0x2b3404f810d0502 0x192c27b413783ea 0x1b6c36f824b026e 0x309a09bc6df06b6))))))) (q (q (q (q (q (q (w 0x3184125800f0912 0x4de36d81370dbe 0x30c00741bf9586 0x92c0df863d0cde) (w 0x30e36d86a50dbe 0x1b6c125863d09ed 0x104e03c857e837f 0x34dc140835b0219)) (q (w 0x2c8407185370a0e 0x104c007864708ea 0x1b6c36f824b037e 0x108468a809f026e) (w 0x30e36688050186 0x192c36f8413001d 0x1b6c06186370c9a 0x186c31f40c3826e))) (q (q (w 0x47e2f3811e826f 0xc1a0dfc80311b1 0xe3440f4413815e 0x2d634980b4882f) (w 0x257448a81bf12ad 0x57440188ce837f 0xf0e1e1890488eb 0x11f630e85291445)) (q (w 0x28ca2bfc59b1461 0x2a1a2c2c6731596 0xeac2b545a58b36 0x18fe31785d08b73) (w 0x251a01cc69b0071 0x2bd4226464b96ea 0x255c56289490b2e 0x208400d8dd6889b)))) (q (q (q (w 0x30bc2858997127e 0x25744a8895713a6 0x25242cb844d124a 0x3772226c957158a) (w 0x113404f81bf0ec2 0x25242cc8597010e 0x2522226c957158a 0xbcc308864d8186)) (q (w 0x30c4a846118b2e 0x18462cb82f30c22 0x184432ec0c312ad 0x1972308c59705e6) (w 0x30c562465d85e6 0x19bc179864c8cdf 0x2b144a4464d8cba 0x159c1f78b168cbb))) (q (q (w 0x207c41087c90fee 0xfbc48e466f8a8e 0x103c06b84f287df 0x1bc44b58799137e) (w 0x215c445881b1a32 0x35e2a486851166 0x35c288881b1a31 0xfbc2b3856f02ea)) (q (w 0x278c3c18b170906 0x208440c87c90fee 0x30c4a8891d103e 0x187430f887f1296) (w 0x234449b890d12a2 0x30c6df894b129e 0x5d62858a9481af 0x5d4061866f1249))))) (q (q (q (q (w 0x36fc30988d9127e 0x30c308859901ae 0x24520bac0cb0c9a 0x35c732817517b6) (w 0x19342cc86110186 0x255c45b8c0281af 0x28416b84e882eb 0x3cc57a850b098e)) (q (w 0x24fc0ba87cd0df2 0x18442cc808711b2 0x23a206bc64d01ae 0x2084663417590a6) (w 0x234c49c8175132e 0x36fc2cc80d70c26 0x399206bc0c30c9a 0x239a06bc0d70186))) (q (q (w 0x252c468891d089e 0x184406b894f126e 0x254206bc64d0b32 0x34c4a780070826) (w 0x252c4a8801b021a 0x35c00386110b32 0x184c06540d38c9a 0x35c003844d01a6)) (q (w 0x184c49b40d3959e 0x34c59640d79272 0x1ab430984f882eb 0x34c4f443ef81a6) (w 0x104c4018bda8827 0x184c0ba894f07de 0x5d606586cd1806 0x25721f7cacf12b9)))) (q (q (q (w 0x5d406180d3165a 0x30c1db81be8827 0x104c32688ef0d5e 0x34c4f480c302ea) (w 0x24fc00d8d8681a7 0x177435786b30a16 0x14ea0bac95112ae 0x9e402f805b0a4a)) (q (w 0x5d60ba83ee84f3 0x24944778b3d037d 0x113645b88d887df 0x255c49283ef05aa) (w 0x5d440f87c912a2 0x5d440f838d11de 0x105c0ba438d91de 0x1ba422643ef91de))) (q (q (w 0x23bc1c683ef124a 0x25440ba881f0f92 0xd5c007417592ae 0x1f1a1c6c2f706b2) (w 0x11e421440f381e6 0x6fa1f7c5d10baa 0x99c2cb8b2d13d2 0x1a6c36b441791de)) (q (w 0x280c00a8d7a889b 0xc3413c810d029a 0x24fc28586b90602 0x265c1658821005e) (w 0x11344ae82f10bce 0x16740ba8957082e 0xbc07942799a9e 0x9e40df81750072)))))) (q (q (q (q (q (w 0x23bc20b8d4f0b3a 0x3ce0a485d28073 0xe40bac7851bb9 0x1d8c43a8c008073) (w 0x207c2f982850506 0xc5c5498cdd147e 0x232a0dfc177057a 0x23c4df42799622)) (q (w 0x103a178ca91098e 0x1e4c17884310756 0x8dc30e812b12d6 0x207c3d386d10daa) (w 0x179c359881913c6 0x57449e42f189de 0x64c0b78527081f 0x105e1de8c5882df))) (q (q (w 0xfbe00c855f07dd 0x23da218c34d192d 0x11e46688e3008e 0x120e72a8e4b0565) (w 0x2cc40cf8589001d 0x1fea0cfc0bb0572 0xa279c54b050e 0x2ac15940038b2a)) (q (w 0x3a27cc0171c2e 0x209c01c456f997a 0x16c29245d3800e 0x12a46ba405b80be) (w 0x9b40a78c19070e 0x20d42a486548c23 0x1936140879b10d6 0x1d3c06f81ff1565)))) (q (q (q (w 0x1243b6864d0e4a 0x27d467e806500c6 0xaa2326c2810f36 0x1e6c32680a30ac2) (w 0x142c4fa8cfd144a 0x22b2326c281061a 0x22bc326849b181e 0x47c3ff464d8a16)) (q (w 0x47e2cc8be513d2 0x16664fa864d15dd 0x310a326c15d1181 0x25d4065465593ea) (w 0x2f9403a466f93ea 0x155c31f4075944a 0xc346458075005e 0x19bc071836513ea))) (q (q (w 0xce42ec8e9303aa 0x1d63b689f512e6 0x28840bb84bd0551 0x2d743f544bd944a) (w 0xa5424e8939097a 0xa040ae85450f36 0x24d214ac075061a 0x27d418682951916)) (q (w 0x164462180ca852b 0xa5425ec9f513d2 0xa541a88aee852b 0xa5603a89f50d5e) (w 0xaec40b811f118d 0x310c48785910d5a 0xbc03a8a2513ea 0x12f40174075852a))))) (q (q (q (q (w 0x37a03ac075052a 0x1d42e9411f80d6 0x30c645893e852b 0xa5403a89f5061a) (w 0x129c0aa8ab280eb 0x217c4b6429589d6 0x18c407144a79126 0x372a25ec9f519fa)) (q (w 0xc344fa84bd06a6 0x27d425e8dca86a7 0x191c00745d3861a 0xd4c2e986db18c2) (w 0x33f42f3895286a7 0x174e4fa84bd00ea 0x18fe67e82bf1a5d 0xb9c559822f035d))) (q (q (w 0x24e2323c30d0502 0x6bc749466f9916 0xcde0358337035f 0xcdc06f84eb18ed) (w 0x19bc5b18647011e 0x1c3c393875306a2 0xa945b282090dde 0x174c31f89d51392)) (q (w 0xd4c67e86b70882 0x1abc1408007097a 0x1db451289f5061a 0xa5463b43378b32) (w 0x1adc67e876d0502 0x7fa14ac9f5061a 0x4ac7498a4f023e 0x12ec051879b01be)))) (q (q (q (w 0x1adc67e876d0502 0x142c4fa85c3061a 0x1c3c393875303be 0xa041f583ad0dde) (w 0x110401085990eda 0xc3435b810719fa 0x289418682a913ea 0x27d467e80e30b5e)) (q (w 0x27d435b84bb0502 0x2894140830d0552 0x2dec3c48680820f 0x47e0a78c19091a) (w 0x166428882950e15 0xc3435b84410046 0x41c4fa8cfd0412 0xa5651281e283ff))) (q (q (w 0x15843cd8a251781 0x27d418686b719fa 0x36aa154c281020e 0x24e42b0879b181e) (w 0x1954140888f03fe 0xd464fa8cfd020e 0x13ac06f80691775 0x3a4c52781550126)) (q (w 0x1e6c08e851d066a 0x53c14a85610552 0x1c1c1a8876d0502 0x8242cc86ef0e4e) (w 0x33f418686b70882 0x1a6083802313ea 0x37c035812b035d 0xa0454e81df0126)))))))) (q (q (q (q (q (q (q (w 0x1d4c37787270eda 0x11042cc80230e1e 0x33f4104830d0d6e 0x201a035c10713ea) (w 0xb9c08e8093866a 0x1a407e8b65052a 0xc3414086b706a2 0x1a63b68a2513ea)) (q (w 0xaec0a7833502c1 0x3dc07e8b6505ce 0xc34357828105b6 0x1e6a07bc76d144a) (w 0x158416282a50976 0xd94512828102ee 0x1a407b86ef0ed2 0x1adc22082090b32))) (q (q (w 0x8c4fa8cfd061a 0x13ac0354069820e 0x1db47498a4f02aa 0x27d418686b7020e) (w 0x1ac00082ea81ef 0xd0419c887903fe 0x1584393879b01ee 0x16643b682810dde)) (q (w 0x110408382090046 0x1a467e830d0d6e 0x64fa85c313ea 0x2d9417380931c61) (w 0xc3414086b701fa 0x256c3b68a2513ea 0x1954000895700ea 0x2a844be4069866e)))) (q (q (q (w 0x24944a485450a9e 0xc2d08595127e 0x1ae44d80231442 0x255c3b6809305cd) (w 0xa0419b86550002 0x4f41234093861a 0xb4c403811f0396 0x5e40b8806b029e)) (q (w 0x28413a80690b32 0xa041528093011e 0x1d432a8957144a 0x4186810702d6) (w 0x3740354093866e 0xc0aa81fb127e 0xcd408f8e93149e 0x24c15d8807069a))) (q (q (w 0x41c2cc876d0502 0x255c13a806900ea 0xe19b86550002 0x256c0018e310551) (w 0xe19b80750002 0x256c00181e311b1 0x289403a83370002 0xe5f280388003)) (q (w 0x74a034c3b70071 0xe9c0b584f5189e 0x1a44a48c0b1412 0x255c2d182cf0bce) (w 0x11441087f70f92 0x209c49f8c8b103e 0x257447783170006 0xe416a89150dd2))))) (q (q (q (q (w 0xe66e8800382ea 0x972034c26f00c1 0x68c0e0406b8bda 0x3de05f8d6e8127) (w 0x1a8440889fd0125 0x3f610889a88127 0x183c2ec85d119de 0x20c0428c5f0cd2)) (q (w 0x1fd419f88bd0746 0x22d42ab81c10e8a 0x68c04988b90b22 0x228a083cb2b0127) (w 0x41c45c811f8582 0xef453740938126 0x1fcc1f881ab0cc6 0x1f3c510878f0e92))) (q (q (w 0x179c1d78bc70f9a 0x5dc45a88ab117a 0x27c2c885970d36 0x41e041807f010a) (w 0x22e416086f717e1 0x22e427088aa8257 0x4f60498557020e 0x4f426e89711159)) (q (w 0x24c08388b90d1e 0x267441c40938aae 0x2df436481110d22 0x9dc007898b00c2) (w 0x44c11c8471088a 0x17442e7867b0cf2 0x41e2ab862f0bee 0x41a088c1870885)))) (q (q (q (w 0x702089c0930346 0x47c350881113fa 0x21a4335411f8346 0x72436585870b9e) (w 0x229c18085d90c1e 0x20544ff866918be 0x1d14512877f0fea 0x228c0e0874313fa)) (q (w 0x155c0d18083010a 0x22a434d8113116a 0x24c08f88b9089a 0x47c45c869b17c6) (w 0x24c22141138126 0x20c03f81aa823f 0x3a4225413d82ee 0xbf44da85d1131e))) (q (q (w 0x4f43a18599114e 0x22f42ab811f030e 0x24c31788a30226 0x229c0008742823f) (w 0xe7c0c38189027a 0x22f41f68443136a 0xd9a0b0c0930226 0xcd419188a9057a)) (q (w 0x1dfc453860710aa 0x2043a189fd0b32 0x4f2040c3010106 0x58408f80810222) (w 0x44c45e80930aae 0x22ba040c62f1146 0x2e5445c801b1916 0x27f4408874313ea)))))) (q (q (q (q (q (w 0xc042218187027a 0x2ffc0498113117a 0x228c10880930886 0xaf44ff40818102) (w 0x52088c9fd0efe 0xb2c501811f96da 0x35ec5ca88b90036 0x229c4fe8811068a)) (q (w 0x61c09e87430b32 0x44c45e80930886 0x22a418b811082c3 0x110c0c3813d02c2) (w 0x228c08988bd0126 0xd3464040818102 0x229c15d818701da 0x16645f881ab1152))) (q (q (w 0x1fd43f9874512f2 0x24c2ab808300fe 0x20445a81770bce 0x19a408988bd1146) (w 0x21404088b50bce 0x1fe08988bd0106 0xc5c15e8c9913fd 0x199454087f48103)) (q (w 0x2141ea88b501a6 0x178404088a90106 0x124031807f1a32 0x12c033804d00ca) (w 0x2b3c45e407f9146 0x228c095807f0103 0x1df43a281c080ff 0x68c15e831713fe)))) (q (q (q (w 0x274c45440839146 0x28427440858106 0x1f3416b86f9098e 0xfa41d789c5010e) (w 0x2ecc2a281770346 0x19c024804d00fe 0x24e03180650096 0x142c0498d411155)) (q (w 0x27c01788af093a 0x1fc04188a9010a 0x2ecc061864c8107 0x19c024804d00fe) (w 0x22d403180650096 0x228c09580810106 0x2061468cce80ff 0x2ec2041c0450ec1))) (q (q (w 0xb3414780858e66 0x1f9c03f889f0127 0x1c6038806081db 0x5241aa84a90a79) (w 0xf8413a863d001e 0x168424a8b25168e 0x3b41db88b88223 0x22f2089c07f113e)) (q (w 0x167c34d88b502ba 0x30c46086ad0d52 0x44c5d9807f113e 0x12c0338049009a) (w 0x3b445c806300ca 0x22e403f889f059e 0x60c2e8404981da 0x16b4498404b8116))))) (q (q (q (q (w 0x18e534881c809b 0x182032cacf1275 0x7a407580e1083a 0x1f94437406783e2) (w 0x15142ce859f10fa 0x179c5fd889680ff 0x21bc0d68ad310f2 0x1fc44780350062)) (q (w 0x128c29384ce80ff 0x30c44d802f110a 0xdc51a87d90eba 0x224c2b880350066) (w 0xafc439403389ba 0xd401b8a448117 0xd340458878806f 0xadc11d87948117))) (q (q (w 0x2ec007808b047e 0x135a045c0331102 0x51c066853f07ee 0x220405d8a710116) (w 0xce01b82bb0066 0xce01984e110f9 0x224a01bc2cd051d 0x22e35480338066)) (q (w 0x1ab4585859f111d 0x21f4045869b112e 0x288401982cf1692 0x21e2045c5310fa6) (w 0x21bc03f81ad13d2 0x28843a488730116 0xc429887d30fb6 0xc62a28033006a)))) (q (q (q (w 0xce018884f110d 0xce01984db1101 0x221c019891f10f9 0xf6445d40338062) (w 0x2fc6b440358b36 0x25c450c86e10e66 0x27f461a887280ff 0xcc44986a11022)) (q (w 0x22c16088728117 0x98a045c0331126 0x221c270887d006a 0x21bc01988930062) (w 0x2ac41a540318116 0x166c16383190536 0x2ae4178403387b2 0x1acc40c89e30f06))) (q (q (w 0x142c24e85e70a5e 0x15d2045c0490062 0x1ddc32040ed8472 0x4ae2d083fa8227) (w 0x4f633f8d7504ed 0x2a3a0b0ccc91299 0x1c1a0bac0310092 0x12438441838092)) (q (w 0x6b6024870a8357 0x1c3a02bc04900ad 0x12437741af8092 0xc4024806e8383) (w 0xc4024870c80df 0xc402486f083bf 0x124018871283c7 0xc4024871683f7))))))) (q (q (q (q (q (q (w 0xc4024896a83ff 0x84601886e28413 0x1b9a11cc0310dd5 0xc4376423f8062) (w 0x1240188b96848f 0x98e01889be84bb 0x127a147c0311775 0x1244fb42958062)) (q (w 0xaa601885ee8537 0xb1601880491a99 0xb3e0248031061d 0xbae018804918d9) (w 0x272a02cc03100b1 0x1fb2178c0310092 0xe4a187c0490062 0x1c7218bc0310092))) (q (q (w 0x297218cc0490062 0xa219bc0310092 0x932014c0490062 0x1243cf424d8062) (w 0x1240b9433f8062 0xc402480f882e7 0xc40248b9a81f3 0x12401884b88697)) (q (w 0x124018843e86a3 0xc402482e086ab 0x124018800c85c3 0xd9e02483a0801b) (w 0x89e0188049044d 0x1e5a0d2c0490349 0x8121c9c0310092 0x1ca2102c0490062)))) (q (q (q (w 0xd0a1d0c0490062 0x11ba1a1c0310092 0xea21f8c0490062 0x10221d4c0490062) (w 0x4da1fbc0490062 0x6fa09bc0310092 0x31e20dfc0490062 0x129a018c0310092)) (q (w 0x5bc49c40498092 0x60a0b7c1930a4e 0x8440c143fb83f6 0x107611c81fe8813) (w 0x253221fca9d12b1 0x27844a444418bf6 0x38c359444592b6 0x110606984408897))) (q (q (w 0x278c226c5ed0cc1 0x185c40888090fee 0x15cc232871488df 0x20ac41487d50fbe) (w 0x153430b8c830da2 0x127e44188ee88cb 0x13da253c1fb171d 0x190c2eb436186c2)) (q (w 0x1e440c144b98aae 0x7640eb83f68977 0x12f630086c887ef 0x133e0ff873d0319) (w 0x24f40ae8be51271 0x24d20aec0c30006 0x30320aec15d076e 0x8220aec15d0d36))))) (q (q (q (q (w 0x1a7c03244eb8c3a 0x774002840c89eb 0x11740c1874b0f22 0x2c34219831f04a6) (w 0xf457d8b631c82 0x1f7441087f3136e 0xf8c3e289971442 0x23344288613116e)) (q (w 0x24f416d800302ba 0xb2c040425389ea 0xf5449a8895030e 0x214c3e289c70006) (w 0x57446682531272 0x2422129c4f5127a 0x265c410825312e6 0x24f40ae88cd10a6))) (q (q (w 0x238c27a8415126e 0x179c12d8c9a84a7 0x10560a78d1a87c7 0x280c1a2811f1af5) (w 0x200c484811f8596 0x24f40ae88cd1272 0x19ea22ec8e309ea 0x3a27bc5910c5e)) (q (w 0xae409c86331402 0x7bc09d84f70342 0x2d3c17b82f903d2 0x1a34566413b851a) (w 0x3c246813d011a 0x4ec1ac83570c66 0x47c4848cdd0bb2 0x238c12984f5127a)))) (q (q (q (w 0x4ee22e815d119a 0x123424980f3001d 0xd1c1b986330cfe 0x3ce6a585f90692) (w 0x19fc319814915e1 0x1ab222ec5f90926 0x68404045118ce2 0x282c2c8826d0a3b)) (q (w 0x11741bc85110bbe 0x352c129815d01e6 0x1e52079c13b0646 0xaec040834503e6) (w 0x3cc49c85e7087a 0x5dc27a893d0642 0xc040ae88cd11c6 0x43c14840f38276))) (q (q (w 0xa3410b8bd30666 0xa440d08d2683e7 0x7cc27b810f1cc6 0x24e466e85d90276) (w 0x57446688e31006 0x24f4079890904a6 0x18d4649433389ea 0x261403983ef002a)) (q (w 0x13dc199806103d2 0x4ec3c0825303e6 0x24e466e85d9051a 0x238c0ae88cd1006) (w 0x3cc48484f5127a 0x12345cc813c80e7 0xd641ab8633001e 0x24e466e85d900e6)))))) (q (q (q (q (q (w 0x4ec07989091006 0x13d449e825311c6 0x11a039c15d119a 0x196c039800302ba) (w 0x1fec60481b281e7 0x31d448c89c50f8a 0x5dc49c85450596 0x3cc140815d119a)) (q (w 0x24d209dc073021a 0x3cc49c813b07aa 0xaf410240f391c6 0x1b7447181770502) (w 0x19449e80f31212 0x574466869f10a2 0x196039810d0006 0x138448c40738186))) (q (q (w 0x4ee1668b7281e7 0x5760e7821503a1 0xad20d9c1770f55 0x100a0e8c2cd1c2e) (w 0x28da0f9c5a10922 0xb040d942058996 0x25445aa89568367 0x3940cb8d76842b)) (q (w 0x2942044253858e 0x1d3410443338146 0xf560698ce086f3 0x1e8a1f7c7ad005d) (w 0x1cba02bc48500ae 0x1642b5445d83be 0x117622e814080b3 0x82222fc45f0b4d)))) (q (q (q (w 0x104a11bc81b046e 0xbe2248c60f14ca 0x18c3a3878101d6 0x155c248846907a6) (w 0xcd414681ed0b2e 0x2404307864b0826 0x117c61f88470daa 0x244c061806512ba)) (q (w 0xa340c3885880c7 0xaf42ab8c0705a2 0x235c1ea8de5073a 0x165c48980c312aa) (w 0x1d141db845f11da 0x13449880631056 0xffa075c0c312ba 0xb640e7815d10c2))) (q (q (w 0xb821eac5a3008a 0x23b41ffc9dd0986 0xef41ea88d7073a 0x251c2c28a39030e) (w 0x20a43e487d501d6 0x218c48980631056 0x194498895508be 0x18e061895d009a)) (q (w 0x20419a8b6b0219 0x251c32585450562 0x1346ff857d154e 0xb5c06188ed12ba) (w 0x1360c3845f00c6 0x3ae22f859713d1 0x24c40758585128d 0x30c4aa895d00ca))))) (q (q (q (q (w 0x80a026c04d00c6 0x30c4ae801b104e 0x1e74612404d809a 0xd0c0fd8abb04b6) (w 0x62c36886d30a56 0x1f4c3f988290c52 0x302448940638a8a 0x28541d5833305c2)) (q (w 0x28841d689dd1726 0x251c32580af00c6 0x12741f4895d10c6 0x235c02683ef00ca) (w 0x30c476839d12aa 0x13422f884b08be 0x3ae5fe86a680cb 0x13622f804d00ca))) (q (q (w 0x136026826708bd 0x132032c2390e9d 0x75c204404d959e 0x266a1eac40b080e) (w 0x1c6a1f7c4a30a4e 0xa0457f882b093a 0x936126879c8813 0x104e06f87230411)) (q (w 0x34e0698ae10895 0x117e70e84750195 0x30c00189af13a6 0x2baa248c46d0d5e) (w 0xc8c00a82ff0482 0x47c15982b10642 0x90634882cb068a 0xa440d042ff8036)))) (q (q (q (w 0xac419180151cc6 0xb2c1a2811f0566 0x1a4400d82ff002b 0x6fc469411f8922) (w 0x47c70e847510b6 0x142c35780c30006 0x124404f801b00e6 0x22208fc4911a72)) (q (w 0x1a9c3478d171512 0x4d2044c267023e 0x183c692848300f2 0x328c42380d3066a) (w 0x142c06180030a4e 0x165c133801b00e6 0x11b434682d1051a 0x232c401890680f3))) (q (q (w 0x11b403c809f023f 0x32c523881913c6 0x99c00d80730a16 0x47c47040798112) (w 0xbe43068ca4823f 0x155c20280d10b9e 0x13b427783350c1e 0x149c651884701a6)) (q (w 0x20644f18783023e 0x142c24e86af148e 0x30c001801b00e6 0x1e422f89ae823f) (w 0x30c00186af04ce 0x4d640789ae80f3 0x12c2e7827b03a5 0x13b4085840514ee))))))))) (q (q (q (q (q (q (q (q (w 0xedc0b780d303da 0xb6435380450d1a 0x291c40c89e30f06 0xc03c85a30196) (w 0x6c039850b093a 0x1abc061808904ce 0x27c23689ae8097 0x165c00a40798186)) (q (w 0x274c14689e90482 0x5600d804b05aa 0x6e08680af0005 0x30c00a82d500f2) (w 0x5bc5ee404b8d5e 0x6c41483b7005e 0x12c001810d00ea 0x6e35780c3002a))) (q (q (w 0xf8c03988271185 0x1aac6aa82bb0a4e 0x23842cb85e70672 0x27c4d788e911ba) (w 0xc0258e4d0036 0x1abc0618015021a 0x27c09a83068037 0x30c00a8003021a)) (q (w 0x6a025c01b0d5e 0xc02580af01d6 0x99c0618015021a 0x1a645fe8b8c802b) (w 0xedc35183af09b6 0x142c2f38cc7103e 0x2f9403980cb093a 0x1abc0618003104e)))) (q (q (q (w 0x6e566809f002a 0xdfc351844f00e5 0x1abc0618003005e 0x6c566809f002a) (w 0xc8c27c404b8196 0xd1420a84e9033a 0x2ff4101811f0102 0x30c00186af05a2)) (q (w 0x6c0438acd0d22 0x12e02580cb002a 0x309a01dc0170075 0x20ec2e483870cee) (w 0x27a40a782d70662 0x51c05b80cc80eb 0x16c08d8e9e80f3 0x16e067853b0a7e))) (q (q (w 0x112c08183e5103d 0xecc2e8408981c6 0x52c31a898f0486 0x16e03c800f00b6) (w 0x27e2e881fd0cfd 0x52c067811b0a81 0x1ec246809f131e 0x1e4044805b0c66)) (q (w 0xbc039850b05a2 0x12c03a86910d5e 0x2b34346801b010e 0x560258d53002a) (w 0x188a00dc05f07f1 0x2adc4d4402f84ea 0x101c28484ec8097 0x1d6037875a80b7))))) (q (q (q (q (w 0x202c32a82cf11c5 0x115c39984d48113 0x2de1ec85931562 0x7e00f80230361) (w 0x8e1b4812506e1 0x132061c5130355 0x2e4c1994015802a 0xec41d58a2105c2)) (q (w 0xe9c0208b4a809b 0x15ac0d88a390cce 0x1f243a287d50fee 0x151430b882b105a) (w 0x28d411a84ce8197 0x7bc00740cd8a8a 0x2dc423c8c90819f 0x25da069c5d50ba2))) (q (q (w 0x137449d40eb8526 0x2bb449d410380e6 0x1f0c49c410b80e6 0x275c11880f88237) (w 0xc0c140876d05ca 0x97c0288140823f 0xfc4115872b0eaa 0x49c08f877b06d2)) (q (w 0x30fc57f8303057e 0xd9436e8d51141a 0x24ec08d893f05b6 0x3ec209411f80e6) (w 0x275c118812d011e 0x1d8c3b682a505ca 0xc0c140877d0ef6 0xdac609811e824b)))) (q (q (q (w 0xafc61f8a0d024a 0x1b746a88aff0606 0x46c49f82db06ca 0x17d208dc0731276) (w 0x7040ef84810c2a 0x8943a880df0e4e 0x275c0aa8123011e 0x25a43b6885105ca)) (q (w 0x3fc08d83691912 0xa044058a25054a 0x42c40986fb06d6 0xc0c039893b057e) (w 0x37e0818926811f 0xcd436e86df127d 0x23e1b282db011e 0xb04466809301bd))) (q (q (w 0x3fe47180731276 0x40e03986a11275 0x42e55482af0959 0x249a08dc14d131d) (w 0x38c372411f89be 0x3fc350880b1442 0x48e2a380731276 0x14f2096c3770a7d)) (q (w 0x1b6c49f41359352 0x27d41a280bc8283 0x26a205ec6a11016 0x1b242ab85d1041a) (w 0x185c06b893d126a 0x19a433385d90bce 0x24e435088110fee 0x55612780731276)))))) (q (q (q (q (q (w 0xd2449e8c4b11ed 0x19d4466800f0162 0x55413a848d0cee 0x8f4039893b11c6) (w 0x24fc096847f06e6 0x1224079412d8db6 0x18ea079c0731276 0x3cc1a6416f868e)) (q (w 0xdd4290854081e7 0x284c53341c19316 0x148436485fd126e 0x74e039893b00ba) (w 0x1b2429e814d0bf9 0x29a40cb858e83fb 0x26a40e4820f008e 0x299c49b855703fa))) (q (q (w 0x24d40e9865b13c6 0x80e039893b143a 0x704039893b1422 0x3cc36d893f066a) (w 0x5f60be898c8383 0x70449c867f0096 0x2f2079c12d01e6 0x24f4096867f0bb2)) (q (w 0x2f6039893b01e6 0x2144044834511ed 0x2f449c8103127a 0x2f636d80f3127e) (w 0x11c424385571039 0x23dc369816f01ae 0x40c404808913c6 0x214432d8a1d126a)))) (q (q (q (w 0x24fc079893d066a 0x2f4039893b0db6 0x24e4246834c81e7 0x12ca05ec0bd01e6) (w 0x148c4d485210656 0x2f607f80bc81e7 0x1ebc0c88589023d 0x24640578269001e)) (q (w 0x121c247893f11ee 0xe0c2bd8a79064a 0x238c164814f0f2a 0x196c05e80731276) (w 0xe040a68068823f 0x40a034c98b0af6 0x2c8c47b412d81fe 0x238c096880b06a6))) (q (q (w 0x103a0c8c11f127a 0x7060c8893f023e 0x196c05e81550709 0xc0449f80ff08fe) (w 0x64440589f50d6a 0xbea0aac11f127a 0x7a4238842901ea 0x15ba07ac061041e)) (q (w 0x52407a848708a2 0x1ad41808155029a 0x27d405e85570bce 0x214404488f71016) (w 0x64449f811f127a 0x2cca07ac1c1126a 0x1fdc07a893701ae 0x24f423f865b1022))))) (q (q (q (q (w 0x4b408f8191127e 0x119c25d840c81eb 0x16fc2e085530866 0x6ac1548982823f) (w 0x47c1178b7902ab 0x2bec5338ab9063e 0x1fdc4f18c1716c6 0x204440489f50fbe)) (q (w 0x50409680d71016 0x238c42889370bba 0x1cc49d80ff0cb6 0x2de42268154823f) (w 0x3fc42886d10da6 0x325a0aac0731276 0xa3400e82f701da 0x185c49a83010cb6))) (q (q (w 0x27d435a86b302aa 0x106421180708323 0x7bc0f48067001e 0x23dc2f3819080cf) (w 0x202404487f713c6 0x2144096880b1022 0x143c08f4071817a 0x47e18f87c08113)) (q (w 0x27d408f8c1700e1 0x22449f812d1016 0x26a40fe407191c6 0x1a3407a83250392) (w 0x226038893d0dae 0x17c6388bff1505 0x11c163806900ba 0x1a4436d893f0112)))) (q (q (q (w 0x196c05e86d70d1a 0x1bca02ec071127a 0x2d54044c2570052 0x1cc49d85470bb6) (w 0x9740e9411f926e 0xc04184830b08c2 0x35c08f85f51446 0x2144034842f0282)) (q (w 0x196c05e80731276 0x17449b8071127a 0xb1c47188f70502 0x23346c786a0823f) (w 0x1cc49d88e3023e 0x2e0a08fc05d126e 0x24ec16088cd01e6 0x24f407a88e300e6))) (q (q (w 0x47e08f814180e2 0x31144db822f0725 0x202c40487df0406 0x1a84511817102f2) (w 0x35c0a086f316aa 0x1b6c49f85470bb6 0x24dc08f82db064a 0x3d4038893d00ba)) (q (w 0x1cc49d88e30cb6 0x12c0be86c880bb 0x35e433b85348097 0x2d6a038c4930162) (w 0x12c038898d0cea 0x14f41bd867e8097 0x262c29084930c02 0x2f402e89390096))))))) (q (q (q (q (q (q (w 0xdec1888adc8097 0x3fc039893b0cfe 0x17449c804b127a 0x4447140718602) (w 0x46025893d01fe 0x2f400888071199 0x1c42ec805d1272 0x202c09640118602)) (q (w 0x124c6a588f70002 0x17449c88e30022 0x24ea008c04b127a 0x1c64718073172a) (w 0x9b4589811b0cfd 0x26f434a82b08163 0xdf403081a10832 0x3c33f80d50916))) (q (q (w 0x2f40a68149131e 0x17449c8b47092a 0x157471c82b881ab 0xa346bd80670b9e) (w 0x35e0c38b4f149a 0x2f1c35986870ecd 0x6a406b85d90ad2 0x2c406a8385049e)) (q (w 0x214c47b8937169e 0x27d4512800113fa 0x1c440588111442 0x12545a388cd02ee) (w 0x24f407f80bd11c6 0x4402e89390096 0x9d45dc88cc80e3 0x17644c7814d070a)))) (q (q (q (w 0x4b440580111442 0x17449c80711232 0x163a058c8e3017a 0x19c17c8189073e) (w 0x6a42ab81870b9e 0x9d446685ab02ee 0x1cc33c867f049e 0x35ea033ca4d169e)) (q (w 0x124c007806101c2 0x19c0f781e9091a 0x4407f80b1149a 0x447b881113fa) (w 0x24e4038812d1016 0x12c49e80bd00ba 0x48c49b401191c6 0x24f403889190022))) (q (q (w 0x138449d40118096 0x30ac48c404b80e6 0xc7c0aa405d8096 0x1fdc4f18c170d6a) (w 0x202c408880913ea 0x1cc49d8adf0d42 0x4430788e301fe 0x299a033c05d1272)) (q (w 0x17f404a8937066a 0x17449c85231352 0x20243fb89e30152 0x24e4008860f1022) (w 0x1764033893d00ba 0x8a403a806a80e3 0x19443308cd50262 0x24dc45b8ab914ce))))) (q (q (q (q (w 0x1fdc4f1814d0bfa 0x204440480711442 0x183c47183651016 0x24f402e89390022) (w 0x14ea035c5d900ce 0x23340a7807181e6 0x24f403581030582 0x24ec47185d900ce)) (q (w 0x65c3d7406b80e6 0x121c007834d0cae 0x29ec0798d790a7a 0x1cc49d82c1119a) (w 0x1b3402e801111c6 0x11e40b7407580d6 0x22dc49b8b691c1e 0x1b243468a211352))) (q (q (w 0xc9417787f11016 0x1c446680470d42 0x24ec00888e300ea 0x1ac02e893900e6) (w 0xa342414011829e 0x179c03340478592 0x17449c8011127a 0x4453c893e8023)) (q (w 0x176252879a8023 0x24d46e083bd0d15 0x2dc3998a7109ae 0x249c48c8bb10176) (w 0x23dc14684dd09c2 0x24e4484893b011e 0x238c07f801100e6 0x1ae19e831880cf)))) (q (q (q (w 0xae2025c04b1231 0x135c6e083bd14ae 0x2ec405d873314e2 0x12c49f8617051a) (w 0xafc35088110fae 0x19c471808f11ee 0x24ec06f80111212 0x316c06f406780e6)) (q (w 0x19c49a404b8096 0x329c47b404b8096 0x4448488e3011e 0x77c3de40118096) (w 0x2fc6b78d7c8097 0xd3466d800b0156 0x2e2ab81970eee 0x2aa2033c2850471))) (q (q (w 0x2ec43998b311672 0x1454c40718176 0x172002c18d02ae 0x33ea02ec29b050a) (w 0x4141b340738abe 0x5dc60a81b30546 0x174423c838c80eb 0xc4ad408f8baa)) (q (w 0x25608688fe8007 0x3aa054c28d1329 0x22dc48640b18abe 0xde40ee40bd918e) (w 0x35606d82e8817f 0xdbc506881b08b9 0x35e3be882b0202 0x37e2df83f70b79)))))) (q (q (q (q (q (w 0x239a075c0070021 0x387448a40f38442 0x45c229852481eb 0x125429f85370806) (w 0x1e02285a1000e 0x1b3a07fc1e30fdd 0x256415982b90576 0x71a081c0150c1e)) (q (w 0x2efc4974105802a 0x3640c1410d802a 0x47e2d0819a8237 0x2512091c0150b55) (w 0x54475412d802a 0x53600a892e8283 0x25620aac0151241 0x5434e4157802a))) (q (q (w 0x64600a895282fb 0x24420cdc0151299 0x5442f41a1802a 0x6ce00a88d48353) (w 0x34020e0c01518a5 0x546db41c7802a 0x77e00a8de283a7 0x3a2a0f7c0151b91)) (q (w 0x5457341fd802a 0x83e00a8a3c8407 0x367a0afc01502bd 0x541224221802a) (w 0xfe00a803e844b 0x13ea114c01504f9 0x545f74231802a 0x58600a8160846b)))) (q (q (q (w 0x10fa024c0150091 0x542224239802a 0x5600a8c1c847b 0x90605d82cd0569) (w 0x23b40ab82bf1225 0x28c434a80b28487 0x32845a042458b2a 0x65c07285a502ba)) (q (w 0x95e282801082bb 0x30cc05583dd09b1 0x574135843884bb 0x97e072859b1866) (w 0x572133c5010021 0x9720aec0450b36 0x97605d80370e66 0x97e0cb804504bd))) (q (q (w 0x97a134c5bb0489 0x330212fc04500f2 0x1ccc4b0426b848e 0x24c71f4037806e) (w 0x4740d9426d9716 0x9ee7188002823b 0x25213ec8890335 0x371c0ab42919d3a)) (q (w 0xa6e5ea812c8527 0x972151ce3f0341 0x18e42bc425d859a 0x4a625481288553) (w 0xe32157c6390915 0x155c08942cb851a 0x94e2cd82528227 0x532023c34d008d))))) (q (q (q (q (w 0x941a542cf9b76 0x26e146809a85a3 0xcca0e8c0ab03a1 0x127402d40218042) (w 0xb5615f831280b7 0xd52004c6130011 0x2f141d442d7804a 0x7e00f817285b3)) (q (w 0x42027c04f0349 0x12c400841738956 0xbee20f8010834b 0x4217fc4270021) (w 0x145c0084309884a 0xc4628c80108617 0x42189c51b0021 0x3bc00843218836))) (q (q (w 0x3a6074801081df 0x42078c0f10021 0x13f4008432389fe 0x4628180108657) (w 0x1492198c4e50859 0x144027433389ca 0x96012804c809f 0x122403e83290595)) (q (w 0x13602283fd091e 0xdc0c083c3120d 0x10ec3334037877a 0x2abc64540518cc2) (w 0x24c5da4347893a 0x4ba1a9c1410697 0xd821aac1411b16 0x176c0c84361945a)))) (q (q (q (w 0xd8436f43698336 0xdbe620890e86c3 0x1e6c1ca828705e1 0x102c27643718f0e) (w 0xbaa1b8c78706e2 0xfea06ac5b301aa 0x16c427880db01b2 0xba2175c6250c4e)) (q (w 0x9140d943738602 0xdd60a082bb0382 0x1221bbc6910d85 0x2520edc1d903b6) (w 0xca43654379994e 0x2fe11780be86f7 0xc8a117c1a50655 0x14a40fd437d97d2))) (q (q (w 0x16cc0ec81830db2 0xb9c17280db01b2 0xbb206cc76f1056 0x15542db85b505e2) (w 0x76624e8bd70e36 0x552173c39f1879 0x123429e42ed89b6 0x9e013815e85e3)) (q (w 0xdfe200847b07cd 0xc2e185831300c1 0x9c1c28d450699 0x53c0af89a904e6) (w 0xc4c364815e8627 0xe92013c0270bb2 0x642ac83dd0e66 0x67410d8e348627)))))))) (q (q (q (q (q (q (w 0x1a4c34787330d8a 0x276c18980ab1762 0x362189c9a9016e 0xc0419c828103b2) (w 0x304436280950282 0x17940018bb10d1e 0x57c3e183110bc6 0x6840cd81a90bb2)) (q (w 0x25206cc507004e 0x266c19a83391c66 0x13bc27680d10b62 0x320ecc71b0f6e) (w 0xacc01082bb0446 0x4e43d387630716 0xe5400787b700ee 0x7940f082850506))) (q (q (w 0x261417b814101a2 0x6840d4820f064e 0x66c2f285e3004e 0x1c7c053400d84fe) (w 0x126c18281ad05a2 0xba406a811a80ef 0x1eec3d3877300ee 0x1b642d982eb0f6e)) (q (w 0xa0414482871052 0x3404a833906e2 0x1794001852703b2 0x1f0c18889a90bc6) (w 0x66c0d4815f046a 0x126c28380270342 0x29c2006c0d9029a 0x34417e40778176)))) (q (q (q (w 0x1e1c1b88395012a 0xdc2053c49d0352 0x1b64414878700b6 0x6ca02dc49d0672) (w 0xb841d382250256 0x19fc010847b098e 0x29c276820d0816 0x20ac41487a70f0e)) (q (w 0x153424e81f70352 0x26ac1c48394814f 0x12405f80d10816 0xcd419d833d05f2) (w 0xa1414180a70db2 0x25419481410bc6 0x17640ec827f00b6 0x7dc246845b0352))) (q (q (w 0x3042053c54d093a 0x2ff436240d597fa 0x540538527029a 0x68428389a90a42) (w 0x1f0c0018311004e 0x340af812d0336 0x3740ed40d98bb2 0x15cc4eb82e5077e)) (q (w 0x2e4438d87d30ede 0x36418081410502 0x55406a80950672 0x149c295814d00ee) (w 0x4b400a854d014e 0x116c28380270342 0x66c3e18003001a 0xc4424e85211352))))) (q (q (q (q (w 0x193c042407782be 0x136c0a6408596ce 0xabc0aa8085014f 0x3424680770c72) (w 0x165413b400d8bb2 0x18e433f8679042e 0x14da03bc07b091a 0x65c063407b801a)) (q (w 0xab406440858572 0x55453181b2818f 0xad416682bb0282 0xa0424a8085018e) (w 0xdb412240858282 0x298a063c2cd1682 0x21406381b30382 0x46404a81410502))) (q (q (w 0x5540308329022a 0xc0403d84950926 0x9c36480770336 0x1ee2ec800d06ee) (w 0x72a042c2650341 0x6cc0e38595059a 0x2540a08235010a 0x1ec193821b042e)) (q (w 0x17643648571004e 0x2ec40a6407b801a 0x1ec24c849b018f 0x3c2dd8c3680f7) (w 0x1ee03d815e8193 0xae415880c10a81 0x8ec060c49506ee 0x30206cc4951aea)))) (q (q (q (w 0x35d406c867f0492 0x27ac0a040c1892a 0x48c00d8329012a 0x36609681a10366) (w 0xa0412089f30299 0x3760a0854d012a 0xddc06e820f1c3d 0x6542ec80c102aa)) (q (w 0x66c060822501b2 0x34364812d004e 0x1f0c00180150bb2 0x1e208dc07b02be) (w 0xca406e81bb037a 0xddc48b867f0926 0x3c00180150336 0x5543e1811b0cb2))) (q (q (w 0x1b2411280d9025a 0x9c03d815f001a 0x6dc06240798bb2 0x3740a28119036a) (w 0x31610b832900c2 0xd640e281b90561 0x3142498b350cf2 0x55411280d900f2)) (q (w 0x66c364812d004e 0x542ec800d06ee 0x46c32c800f0006 0x1e603d815f0f86) (w 0x19e410b85a104ed 0x1e4062c4950cfe 0x1b2408d87c30cb2 0x1764013815f001a)))))) (q (q (q (q (q (w 0x3600683bb00f6 0x8ba013c0f10645 0x149c02d40798622 0x36006836880f7) (w 0x3660ab82431445 0xea06ec2c10239 0xc24195403b99ea 0x47618581a50237)) (q (w 0x48e137821f0c45 0x48c30484510269 0x26a2091c14f0c0a 0x4d631186c904de) (w 0xcac29c83df1601 0x1acc0b9850709a2 0x187c2754139998e 0x1ccc22b8550828b))) (q (q (w 0x2e0c247898a82bf 0x2c0a09ac1350ffa 0x15742e741958ab6 0x282c07841ad85fe) (w 0x2b420d6c0e9035a 0x87c1958323134e 0x4fa0dac6c30d8e 0x10c209fc14f0592)) (q (w 0x1b242a08675091a 0xfd44c5814f027e 0x6de1408140827f 0xef44b041b9812a) (w 0x43434781bb997e 0x16bc00681b905de 0x55431089a90c06 0x16bc006815516a6)))) (q (q (q (w 0x2b4c0a041bd8622 0x16bc00687fb0f8a 0x6cc2a68311093a 0x26a4301849504e2) (w 0xe4403241c5837a 0x2aac2de8d3d03ba 0x1f144e387dd0316 0x504141828515a6)) (q (w 0x16bc00681a905b6 0x7140dc86210a9a 0x6f424a82710366 0x1964d4860303ee) (w 0xabc341820d0595 0x31a0c5c593092a 0xca4096818b05da 0x180c177868f0a42))) (q (q (w 0x532063c0651352 0x123417683310626 0x180c2908311092a 0x1ec0a6418b9352) (w 0x68419883130352 0x19e4139860f0c72 0x148418885070d06 0x4b44d4860303ee)) (q (w 0x8d4063809500ca 0x194096818b0b5e 0x2a340a0407b8b5e 0xbb40a687610342) (w 0x16542c981b3010e 0x31c04a823500f6 0x16bc0068065025a 0x20a40eb818480cb))))) (q (w 0x16e19c86d900b6 0x16fc06f850d02e9 0x266c3f187b70682 0x340d487190e36) (w 0x3dc49d0b5e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,17046683768),(2,492783703919645825499339243800034619490343),(3,1148556459619459241),(4,4685981960308353613865),(5,1058472920455061673),(6,15704457325),(7,13825851550),(8,990907380299677786),(9,3800398610091699773481),(10,1053968765165699183),(11,13087506581),(13,8892393620597171028136),(14,127006546550953),(15,7870307809692352225669561687810076),(16,2804202365919269502997),(17,11806208974138999439391),(18,1032476148718751325836196257826),(19,8117513255019129094234),(20,37936708231189),(21,13135225826743653302398),(22,14093884489945752018975),(23,132504104698025),(24,115457101651563058035015710),(25,1040449724913033385),(26,127008023060649),(27,8892195427572104355904),(28,17047404670),(29,118207970205845),(30,1630372891680661578),(31,6862751811351320395796),(33,17717329929),(35,127007419015355),(36,36270652577777240387076114),(37,192969525542942),(38,42041703642714585734266911114556416166),(39,111234309995293603218694183),(40,1657386792661917744),(43,24483625881584896529629188),(44,14353170208199186464772),(45,1416247062294888198380667251848360702570356740),(46,69288098611140460453352136186829979652),(48,13691617436),(49,8437796866045286534682165429878825),(50,9335137990311788085355),(51,14647012061241271402500),(52,9334971341736640970921),(53,314465485287503722988266053678),(55,222656339492894),(56,130857387614395),(57,1071986469458370723),(58,64473805077341989827605427143385096196),(59,8892393620047549431997),(60,139101778231386),(61,2576163158522598719145799487807538),(62,72542633555358405973295240),(63,140203236450505),(64,106115422945446),(65,118210990448809),(66,58032867001477738097188905),(67,13423149193),(68,299614134120064241323773173810),(69,4686036006804363370500),(70,8892402629447102455981),(71,71335294344894647226482858),(72,594269556538370445468379701408),(73,1761449),(74,12483231802),(75,1269909),(76,116011497177237),(77,1139542660073611448),(78,8892375605650315149487),(79,4888650045274046758087782221332648),(83,14362280009),(84,1099007517198532795),(85,1589427),(87,1080956278068961333),(88,1058448727910678691),(89,1085494516138786985),(90,128108608643287),(91,132506655056073),(92,127008023060639),(94,107603031886711987634700341),(95,23576378033471526839533598),(96,9335137998564367081647),(97,14499703843019372593156),(98,72846562344920519387095214),(100,8892371099300566450334),(101,7768660568481946696068992512368676),(102,108202661236107751830339614),(103,1058459174680486046),(105,628946084214071732561583095975),(106,139104395911355),(107,1039908019752092384871097696302),(108,9298023774105379913822),(110,92367097372725),(113,15704498285),(114,127007083356329),(115,13422764084),(116,102814874558554),(117,2089050),(118,131953275003048),(119,102815008776282),(120,873801142919979098),(121,11364248284083979296827),(122,9372081028507381530688),(123,1076489519061721239),(124,42884040761371),(126,139103053521067),(127,201765618565150),(128,11806208975238511067165),(129,76171145035170666974773351),(130,9298212981919141789764),(131,9335137998015416819880),(132,1035946125419937942),(133,1071983719337214143),(134,14362935416),(136,1148550409621086377),(137,8818602140153620512926),(141,1058466872805679194),(142,1058459723429593178),(143,72846267097939997462438057),(145,1080994218401865897),(146,53337524913571565908830741389195542581),(147,210015244001311),(148,1067474620675244216),(149,8892267502764704694441),(150,15436021862),(151,14362288180),(153,125731753507048062728749078),(154,1139540461587275945),(155,1765473183786131486),(156,940906973929430032609415503980),(157,110512261300372),(158,596759038729620420016609788072),(159,16980517057),(160,983092),(161,14094609578830063738908),(162,1765480880501809182),(166,14362280022),(168,16040714400),(169,195720317820963),(170,13422755912),(171,16912449656),(173,11363505128569255116836),(174,8855477597408312361129),(175,15503909026),(176,1603410118593937444),(177,117655864877113),(179,71939794188730202393526444),(180,596759038582046463027678879880),(182,117659019452456),(183,113262651236539),(185,14430134362),(186,7017978670445036409790575547867140),(189,10773132750418941878306),(190,2064629),(191,623992508158930120806855573560),(192,132504641650857),(193,1747438439814627332),(196,13020651699),(198,1324083581899038754),(199,1324114368627269666),(200,16107110512),(201,9372081028507381710934),(202,1071984270166532259),(204,13209003790334295916614),(205,15704457322),(207,1040449725248553138),(208,12885884992),(210,14161297498),(211,14429986964),(212,983045),(213,1769956437951479812),(214,72846562344939210748944474),(215,1823999633479925764),(217,11275272232),(218,1139544860908994650),(219,8053547059),(221,7933045768097243127881),(223,4612100385330790998020),(224,105556941905961),(225,9372081028507381710969),(228,9335124487216131694765),(230,1697910941091848245),(232,106663970652322),(233,1144046259231064184),(239,11585393013795148234778),(241,224855362748446),(243,9039976582587138564269),(245,544971292999589929),(246,14094370921041806483550),(247,1144052859925217400),(249,8892253991965688144008),(250,2089195),(252,1044948926493917353),(253,213860246470686),(254,105561505857597),(255,217708537167902),(256,12027664488512367419461),(257,1896133098921017394),(258,1612349146651156567),(259,1486240109874995269),(260,215509513912350),(261,195721459155021),(263,113262516985976),(264,1751936541212688388),(265,139650460008499),(266,76775645036595923336593464),(270,15237875398273703493696),(272,1080992564704575596),(274,13422755909),(275,2256101356080684308355045538839687532547662738757133680644),(276,13208949749344904347686),(278,13578415989046484197455),(280,11585393013797362827295),(281,1720571878760570927),(282,15704457315),(283,118488824206714809048744001),(284,1711506404919828540),(286,9371981886635362418726),(287,1769950939722170372),(289,138551351017529),(291,1823994135250616324),(294,124834024422105193851928580),(296,1085498367919390769),(297,1040455772226986153),(299,115462278168666),(302,15503909033),(303,1040442027727585449),(304,6166585413865649138679527527186440),(305,216060678782980),(307,120959836307546),(308,1085494516138713246),(309,19948973304261590514810884),(310,105561236963385),(316,6490900962284402453741167175991328),(317,139650862661689),(318,15705112682),(325,9039990093386020774063),(327,213860581916676),(328,13423296570),(329,16913186940),(330,216059605172228),(333,126456722931769),(337,14362869824),(340,1085494518957596873),(343,1085497268072210633),(347,118210453553318),(354,68623971425746554798507030023783464990),(359,1693471120521756758),(360,310772565826306066),(362,107605761685049083313954861),(363,93089834053773384032223252),(364,118790096345335697382801426),(366,13577312605488443564077),(367,16443195450),(368,126034317016867391219597316),(369,1144042963648503860),(371,128656552321223),(376,132505916792992),(377,1080992568865448047),(378,127244054709397895025958953),(381,129206375243866),(383,129206240960602),(387,623994323281865162559523872820),(391,945824577541351404649922805790),(392,16980353114),(395,7707630123939423145031750302138372),(396,3505286745255513014302),(397,120960239247517),(400,112713566543962),(401,120960373178458),(404,139101912670395),(405,120960373571674),(406,1878059875398467634),(407,4685968426419324624922),(409,1135028615823720539),(411,69787045954236333768619129928832876548),(415,279798025736176287515788148740),(417,2877980340513350729758),(419,563003835598471218),(421,206722616000633),(422,13826007231),(424,59485528932433873656068965696794771460),(425,206722616000564),(426,2089012),(430,314470926191660838108038438953),(431,17114734779),(432,2089191),(433,1040449719543480372),(435,1747458785141817348),(439,1080992566315163712),(441,11585406492707991666714),(442,8892402627245796950073),(444,17113743418),(445,9335151509363249217723),(446,777492843339781358011028037682),(447,72241878047169870420320392),(455,9371999949412451016790),(459,126034132625999394608021571),(461,911225422852347127172663181384),(462,138549740404773),(464,567654465922341199449848743887566182514692),(465,139104597401788),(470,229253677752355),(474,9335151508813493272732),(476,13691822274),(477,16175038671),(482,1612349146651091011),(483,13208440770560141221967),(484,108207716328594869120974906),(485,6369414459848860486064506487029797),(486,12027736550504854519879),(490,2170443155347414701820859834843140),(493,1135012665455501376),(496,1085497266058829993),(501,208915598319661),(502,1085496718383702214),(503,38387453497863489498628146),(505,15637995717),(511,1032549590962274893562175062020),(516,38387453497863488022208565),(523,1761351),(526,23576488659887275137712132),(528,14362329171),(542,4612172440176251281444),(544,1080992561953177711),(545,1085496718383702182),(547,8633941019887630368831),(561,210015244394575),(562,4685981960860928368719),(564,1071984270166999215),(567,13909417050859333541935),(569,72846340884911893784314032),(574,4686017992405652463672),(578,1513254010252525640),(587,14832672962),(591,14094456492185048825908),(592,1720444883556851791),(595,2988723862498156331038),(599,115464222261397151128420383),(604,1058472919918264490),(606,1139543211641512124),(610,106665379938466),(614,229256563843149),(615,2877899263074399174686),(633,227054654545955),(647,17114685633),(654,69520355913327926498885794),(655,572019282264277054),(662,1720444884227907663),(703,1071983720075436201),(724,9372081028507381481530),(732,195719646961700),(733,132507192058014),(737,208915598319645),(738,132506923622569),(741,1720444884227727407),(742,229251932921891),(751,1085498367852478669),(766,139104127639708),(773,130307833176236),(776,8892326053407815565487),(788,14094924830806597451855),(792,17114734827),(793,132507192090782),(804,1387139475112755219),(805,9372081028507380973679),(807,127007486206115),(808,195720250826797),(809,1058449279075770522),(814,9371999958209550753903),(830,102762089237485598804434981),(861,4612172461069388251196),(875,139104597401793),(889,544994935116857380),(890,3449209),(892,3514709),(893,3547457),(897,3252489),(898,3318025),(909,231453774987314),(912,495455339551440964),(921,14430134434),(922,231452701007907),(923,111228259710937055728861236),(924,3186983),(926,3252519),(930,3449129),(931,71939646596776409353797790),(934,3219755),(944,14429986952),(945,3449141),(949,3383611),(950,3416379),(952,945858734197184459760557088840),(954,196271349284926),(956,1062978719843999914),(963,3416411),(965,3252551),(968,3187019),(969,3219787),(970,12953567408),(973,229254751731762),(978,3416405),(979,3449173),(983,104464947396767),(985,1711436583984963637),(986,102265856090152),(988,13135162773048992120900),(991,117661166936116),(993,2089201),(996,3449189),(997,187473309761572),(1000,486442641329258546),(1002,3449191),(1003,3481959),(1006,3383659),(1007,3416427),(1012,131957099700276),(1019,3481969),(1020,13171227496598783426568),(1021,227055728476210),(1027,132504104714409),(1030,563016481458847800),(1035,11363757331797856657449),(1037,1720444882751332383),(1048,14093884488297558319163),(1052,74055598840513036239192235),(1055,8892375605648435757214),(1056,1387210943570026501),(1057,127008023060642),(1059,1720444884026613847),(1065,1603350194001715241),(1068,8560329705972317962406),(1070,50516668086735677387039559220268965924),(1074,1053959968133062742),(1078,15532644931812305838116),(1080,4169446090902021226537),(1085,195720318378052),(1092,128656283213930),(1098,1612358492768493606),(1102,8892402627248079315142),(1112,1080969471201878075),(1115,1603343596931948585),(1199,70729023181245059728580649),(1200,14430126278),(1202,4464553463685533098037),(1204,11363739320698083385380),(1208,127008023134409),(1209,1711436585125814325),(1210,1711436585461358645),(1213,1724932538856071221),(1215,15235473558),(1216,15435849780),(1217,4464621033075992297528),(1220,4686017990754640027704),(1222,139104396091548),(1225,1144006672784990245),(1226,1099007517198532786),(1227,3481957),(1228,486442641933279282),(1229,38387453497865138430525490),(1233,139652339056761),(1236,16980353196),(1239,1144052859925217332),(1243,1630365194897940522),(1244,1071985917487964323),(1249,195720318345252),(1250,195719647010852),(1255,4685981958111276711986),(1256,229254751617060),(1259,11584848046354197815322),(1262,195719982514212),(1264,544996034964029478),(1265,3383679),(1266,3137913),(1267,207266465562686),(1269,3800335559696916586537),(1270,31132348864501445294366740),(1271,117660227125299),(1274,3416445),(1277,8855473100951147896918),(1278,3481897),(1281,106115422945430),(1284,1603350194404778020),(1286,210015244378174),(1287,563016481458626613),(1290,1603343594918682665),(1292,127008023060630),(1294,4686017992406457630776),(1296,3416421),(1297,572023680512278584),(1298,3416373),(1305,1612358493171146790),(1307,196819964190790),(1308,1612358493171146822),(1309,37782326334113491792052244),(1312,96718529974004236287385648),(1313,1720444883556876367),(1314,544992184458739750),(1316,23892639749),(1325,13171245515396144726036),(1331,1720444884228071486),(1336,118211393167510),(1337,14429962424),(1340,2089153),(1345,869299193633906854),(1346,12953469087),(1348,14430126239),(1349,1663173),(1352,563012082405703748),(1353,1711436584052072501),(1359,23891632205),(1362,1607853793696514108),(1364,130857387475107),(1365,1612358492768493638),(1366,131954818097264),(1372,1720444884228071518),(1374,89464679908407982143356936),(1375,1603338096756564009),(1376,11363464596172608708628),(1379,107605761581434954997710884),(1385,1603340847884443689),(1387,4169446102448839639090),(1391,563016481123303480),(1393,8338856165655300038814),(1398,206716306726965),(1401,230905831194684),(1402,139651399532613),(1407,1720444884026400827),(1411,210019539738734),(1414,1657393389933281360),(1415,196828621234246),(1418,17114685671),(1424,15705358435),(1425,17114710203),(1434,112712828297402),(1442,196819964190758),(1443,1085498365570457769),(1446,7010609527555859161245),(1447,1058450378654703779),(1449,486447589735604274),(1450,544997684500004920),(1451,7010609527555859275949),(1453,869299194305052829),(1455,1860040527677186101),(1460,9335110951675620638893),(1473,14765654209),(1477,105564391546937),(1478,126458199302230),(1480,1878054926186668085),(1481,1603343596663513133),(1482,206716306628649),(1487,13577312605486631624745),(1488,732949363068074816991870132232),(1489,139651399532665),(1496,1761490),(1498,206721072300153),(1502,1855551773201891388),(1507,1603340845535633449),(1508,10921224623563372568612),(1511,11363487114170745634845),(1512,1387141124581662749),(1516,128657222557782),(1517,8855491103255029473344),(1519,195720318099492),(1525,10920972421984172711972),(1529,4612172461068717097010),(1530,16175038665),(1534,2007255),(1536,15532464787827211018276),(1538,1080990362929848372),(1539,89464679908407982143356964),(1541,195720318345284),(1544,139104597450939),(1546,544994935116832809),(1549,1062978718233223331),(1551,4464598513424896770089),(1554,911225422852347127722418962480),(1557,16174883009),(1558,1071986469458690091),(1559,195720653922377),(1567,1720444882952659003),(1569,1711436585461309493),(1576,1720444884227678255),(1579,138551887888505),(1582,9334921800491271078058),(1585,109964048670784),(1589,14021128846211247677481),(1593,1630372891680661546),(1599,1704095),(1605,208915598630972),(1606,11363464596172608692259),(1608,131405465313438),(1615,14429987003),(1617,1720444882751512638),(1619,2089147),(1623,12684951717),(1626,1085498367583994025),(1628,14093884491596361850967),(1630,1062978720179380399),(1633,107605761446326966176481300),(1634,572015983460925502),(1635,208915598770267),(1641,14093884491596361637947),(1642,1657386792527847503),(1644,1720444883556638767),(1646,563009331411722281),(1649,208915598417949),(1651,1139544862318485724),(1653,206716306726953),(1658,10940022933),(1659,11363568181163262910514),(1675,134704604504265),(1695,495455339551580233),(1697,1607854893543809086),(1701,112163139592379),(1704,210564597424181),(1707,139104060408019),(1708,8781713157804248031390),(1709,1693471115756355649),(1710,106114214707348),(1711,72846488553457668425375913),(1733,2089175),(1759,138554573144173),(1760,113262516986019),(1766,14362935417),(1776,8855401027966698774649),(1785,128657222738026),(1794,132505916743873),(1807,104465551401126),(1819,8486367067297953923135),(1821,8855491099959246184554),(1825,115461049885357062149365854),(1827,14094177265705657679924),(1831,117660227412026),(1837,126458199482470),(1851,1603410121479520324),(1854,126457259958374),(1855,15532464787827211018281),(1866,131955757621360),(1870,109963646017594),(1872,108207716346633456886612006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a42de83d50b7d 0x23f2063c5af001a 0x328c61f84471972 0x334c47a40df8a4e) (w 0x37e06f892b125a 0x24344838cb9121d 0x193c25c40df81be 0x62e7508956830b)) (q (w 0x6e64ab833911f9 0x26da069c16501a5 0xafc13640bf817e 0x576166815c82cb) (w 0x6f64708527093d 0x6b60d680ef0c65 0x332008c2fb0022 0xc541b340cd877a))) (q (q (w 0x12e0258532838b 0x19a0e3c3bd161d 0x34419140678506 0x1db447c8e3713ae) (w 0x69401341cb9016 0x75e57a8214804f 0x184c66a8131017d 0x43205fcab914ce)) (q (w 0x278c05f41d99b9a 0x5e40b887df0fee 0x1bcc40588111012 0x23220edc1650d42) (w 0x241400481dd8126 0x2ab40ec82db09c2 0x78413d81d683c3 0x7862428b9e83af)))) (q (q (q (w 0xcaa0ebc1d71111 0x2fa0f2c31102e6 0x1f744f187d10506 0x21ec51087f30f8a) (w 0x10140a081e5093a 0x1f743f9803d05ba 0x8d443d87c51442 0x6840ec82db044a)) (q (w 0x11040c8819b001a 0x6420ebc1d70006 0x30bc3b841d9955a 0x20244f1880b1442) (w 0xae4058a210056 0x138448282bf11bd 0x21ea015c02b0d42 0x25411283391a86))) (q (q (w 0xac0d0800d0006 0x792015c1d703b2 0xac13e41d7880a 0x3fe07f862c8057) (w 0x17f41da81e700c1 0xbec074800f0652 0x5cc0f283230236 0x766090881b0622)) (q (w 0x194a0f3c9b900f1 0xca4030802701d2 0xc440f382fb05fe 0x121419f8668804f) (w 0x1c448d41e786ce 0x2af446441f789c2 0x13cc0c780930086 0x23cc4fe8031093a))))) (q (q (q (q (w 0x1a8427088111012 0x7fc39e87030992 0xb0c27081dc841b 0x185c30781f7041a) (w 0x7720fbc61f0c3a 0x83627081dd99d6 0x206c10bc1731761 0x83440489e303ee)) (q (w 0xdea0fbcaad1b9a 0xc8c17d85c70d1e 0x190c00780ef04ce 0x724013421b8c8a) (w 0x9e18885570436 0x83202bc0570ccd 0x7260fb8dcd13ce 0x1820cfc643033d))) (q (q (w 0x79419182fb01d2 0x2f22030c9a902e6 0xae446f825b02ee 0x2ec4fe88c91716) (w 0x774408828d0126 0xa446e6833509c2 0x318c0e48339155a 0x77608681c99746)) (q (w 0x83c32183df0215 0x42c0cf80708217 0x7740e48071851a 0x24c0d9410b8056) (w 0x42c04981d283ef 0x302a085c1dd0392 0x83630b85d90eea 0x62417b824b1ab1)))) (q (q (q (w 0x7a4077800f01e2 0xc8c08d82ff064e 0xc440b981e500c2 0x5dc11384c681e3) (w 0x27145a28285053e 0x1f5438d87f70df6 0x20b441787c90f4e 0x185c24e86d31056)) (q (w 0x83407841898a8a 0xc8c068832f012a 0x5040c4831102e6 0xac085812d0c2e) (w 0xc0aa81a10352 0x7740e482250322 0xa0c14280488217 0x1c844cc83c1077e))) (q (q (w 0x34c39941898a8a 0x2ec5d8897f0572 0x4b430b81890bb2 0x2da4030814100e2) (w 0xce419d8095051a 0x7740858335067a 0x5540d0802b044a 0xae0e481910006)) (q (w 0x2382038c79d03cd 0x24ac4968bd903b6 0x2fa069c9a309ba 0xeb43fb89e30ca2) (w 0x20444048a210fbe 0x5740d9410b9016 0xc0c880090313 0xb6c06981a10336)))))) (q (q (q (q (q (w 0x11bc24e806a81a7 0x2bb40858a1d1446 0x24a4470846502ca 0x1374483892b125a) (w 0x19a035c9a305e6 0x28843cd887b0756 0x1439a87e08217 0x42c3e98229099e)) (q (w 0x1bc0ff87930e7e 0x211c01685cb0412 0x110409684650352 0x160cd849b0322) (w 0x1fdc54f87a10735 0x20a441687c90216 0x119424d80051056 0x53409681410012))) (q (q (w 0x66c00181910882 0x2c8403581a90342 0x1616d83e901a6 0xac00284dd0019) (w 0x1ac432892c80d7 0x1e82002c02b000a 0x1ae10084850f16 0x96405fc5cd017d)) (q (w 0x184c39b8661017a 0xa9a05ec7df1442 0xeac343854b0042 0xb5460a8177142a) (w 0x243447388d11cee 0x28943fb89e3017a 0x202c40888091442 0x6ca05ecbb51716)))) (q (q (q (w 0x2f40d0819b0012 0x29416b40098442 0x1734324856b05a2 0x234c2f2854702ee) (w 0x2f65128a211296 0x2d62c680b50b1d 0x330c2a585490041 0x11fc1fe83a70ad6)) (q (w 0x10405a860f173e 0x5dc60381b1030e 0x23442f585e904b6 0x1fdc4fe80bd0bb6) (w 0x202c4088a21144a 0xdbc3f48bb51716 0xf6401a8009001a 0xec4253404185b6))) (q (q (w 0x2d64c18b5508c6 0xcf405a82bb14e5 0xbcc36985cb066a 0x1a8415f835281a7) (w 0x34e069882b0dea 0x1416d80930011 0x18a419e84ce8013 0x1b4c2e68cd90346)) (q (w 0x2c844a180bd0316 0x20443eb880b05e6 0x34350880913c6 0x42e20b8a38817b) (w 0x1f5c05e85db1282 0x1fa40b286a11022 0x104004800d06de 0x1aa004c02b000a))))) (q (q (q (q (w 0x252432f8573045a 0xd43fb87d70cba 0x85446c88110762 0x23bc13d8c150d42) (w 0x25444ab85db0a8e 0x1426480090006 0x1072002c02b07d2 0x97a004c3ab0c4e)) (q (w 0x1e4410340418576 0x278c3ce803d01be 0x118421b84850fbe 0x2d544c1880b1012) (w 0x1ae30986a11446 0x2f6143828904d5 0xfa42ed816300d5 0x1aa06fcdf31d2a))) (q (q (w 0x37c486836f04da 0x25ea035c3e91d2a 0x50404a8aff0936 0x6842208235029a) (w 0x14015803900d6 0x37e554873280d7 0xf64307816392e2 0xf640b1418b85e6)) (q (w 0x7260b2898882c7 0x62e47488fd0316 0xbcc30980351c75 0x59419e80b483b7) (w 0x176c2e58e4714ce 0x2ed401a80d2816b 0x176c05a882b0dea 0x2d60c581db07d2)))) (q (q (q (w 0x2d447381c911f5 0x121205ac18b03b6 0x202421b83ab049a 0x288c5aa817108c2) (w 0x151c37989830d42 0xdbc13688dd11e2 0x21145ed890d121e 0x85205ac3e9016a)) (q (w 0x23bc13d83030112 0x240c2ed85470426 0x2d448a895112ae 0x2d60b989708113) (w 0xce428f840903ad 0x110411a80950282 0x6840cd80030322 0xac002806b0112))) (q (q (w 0x98c2dc823e800b 0x15fc46581770c92 0x202c5108a25075a 0x213447081650d42) (w 0x127440d814509ba 0x396c3078557004e 0x13746ad406b8c2e 0x20244f1806a8113)) (q (w 0x3a54002802b0112 0x54c0e28c8c80d7 0x28840fd8075099e 0x1d6350880b144a) (w 0x19f2069c1590319 0xeac1cb856b09ce 0x1e94510879b00ce 0x14242634153893a))))))) (q (q (q (q (q (q (w 0x192405181ab0ac6 0x54c3438263179e 0x78c0ff878d079a 0x9c24e847d0412) (w 0x289416a87a50ae2 0x944ee41539442 0x278431484cf02ee 0xcf40a98929171a)) (q (w 0x1b4436985cb0b9a 0x23840b2884d1442 0x20243eb89e309ba 0xfa4044880b1022) (w 0x1ac74a80050056 0x63c603406b8546 0x202c40883ad13fa 0x122044c2bd02ee))) (q (q (w 0xeb432482630b72 0x1260d48a21144a 0x1243a180431741 0x6cc12d8177057a) (w 0x1cfc37f857f0282 0x206c11b806f03f6 0x126c0c881a107d2 0x1be293812d0aae)) (q (w 0x12602481770311 0x187c30e849b028a 0x5340c88617025a 0x63a0a9c1411052) (w 0x404603801f0e72 0x6cc12d8177142a 0xfa40a9833d0afe 0x4b430f860f0342)))) (q (q (q (w 0x1d143e481910c2e 0x50439a882f0df6 0x7e0a6849b1056 0x7c0e0857f0365) (w 0x155c013806f0282 0x185c30e861f025a 0x644002802b0c1e 0x104200fc06b029a)) (q (w 0xeac1cb8567086a 0xeb43cd805d00ce 0x7fc2a2849b1442 0x81202ec2090f26) (w 0x172c296805d0fa6 0xb601688470da2 0x6ac1b383b11815 0x15a02ec20903f6))) (q (q (w 0x16bc016405180a2 0x211c013812d0352 0x5040c881a1000a 0x126024820880af) (w 0x1984028c5eb00a1 0x1be19d82550202 0x534414849b0091 0x1fdc41786fb00de)) (q (w 0x6a40d08191105a 0x404028404987d2 0x5740d9825b06ba 0x6a41f48049067a) (w 0x1fdc0a681910342 0x12641786fb105a 0x1cfa028c1c10311 0x6c40c780430e0a))))) (q (q (q (q (w 0x6cc12d8177180e 0xfa4024806d02ba 0x15c441587450322 0x126c41483ad00a2) (w 0xac01381a1029a 0x7c02b8141000a 0x742013c06b029a 0x176405885d50aba)) (q (w 0x2a2c2b5856702d6 0x114026807d074e 0x50415d81c10366 0x96c0bb80ca8093) (w 0xa1411f873b031a 0x12403783ad0406 0xf141e383bd030e 0x4b42a28a371466))) (q (q (w 0x1f543fb86fb004e 0x20a4416882f0f92 0x7c0a080571056 0x6840c8814d0936) (w 0xac1f4806b0352 0x15fc13c401f800a 0x9e47a8339024e 0x96c024c57f1195)) (q (w 0x1bec013803101ae 0x183c35088130dea 0x9e47a83390c3e 0x9a024c2c30091) (w 0x24b402486a113ca 0x14015855709ba 0x27ea013c60f003e 0x9e151802709ba)))) (q (q (q (w 0x1bd416780410d41 0x137447a8aff1056 0x34c02981e08083 0x287415f88e08093) (w 0x137447a89290672 0x9c15180411d2a 0x74a013c01f0056 0x4b42ab802b0afe)) (q (w 0x64430b860f000a 0x1e6a020c027003e 0x151451983c5017a 0x6a40d1815d025a) (w 0x1f54414814d0936 0x6440d08aff1056 0x134036806e809b 0x6a401583e903a6))) (q (q (w 0x20bc37d882d0fee 0x7c04a804115fe 0x13601381910342 0x166c0cb80e510b1) (w 0x95461240538aae 0x1cfc0bd818d1386 0x84412387310f3a 0x1e6c5c882870512)) (q (w 0x28cc1e2804f078e 0x68c029812d0a8a 0x1f2441481a907d2 0x20b43fb882b0faa) (w 0xaec0e9819115fe 0x25424d8041009a 0x7c01381a1029a 0x1c200fc0050056)))))) (q (q (q (q (q (w 0x9e0fd805d00aa 0x2faa00fc01f0071 0x3fc47488d302ee 0x7c2d78571006a) (w 0x3c201cc02b000a 0xffa020c0610bfe 0x24c46988e902ee 0x278c0ec80391286)) (q (w 0x20444048a2113fa 0x1430786a11016 0x37a01cc85b003e 0x1361ec8971033e) (w 0x1e6c1008abf01a5 0x250c2a28a37168a 0x23a439e878b009a 0xcd419d828d03fe))) (q (q (w 0x28843eb89e30da6 0x202c40888090a56 0xac1f486a11446 0x7c020849d0992) (w 0x250a01cc039000a 0x278c52181ed1086 0x1a8401c88090a52 0x7c002802b0082)) (q (w 0x12745c888e88073 0x1b4c315880b0062 0x1514350880913c6 0x49c458836a809b) (w 0x183c0b18943009a 0x204c4f186fb0da6 0x23f426486a11012 0xac00f80390372)))) (q (q (q (w 0x23a201cc90f12ae 0xe64878039057e 0x58c3078b07033d 0x1a8440489e3051a) (w 0x136002801f0056 0x12601380490f35 0x224027c093119d 0x1274350873d11ca)) (q (w 0x206c0ff861700ab 0x11f440489e30b96 0x12451940578d42 0x15c24e80550a8a) (w 0x20443eb87f707d2 0x7ec3ce81ff0e7a 0x278c2e5847d1036 0x202c5108a491012))) (q (q (w 0xac01c804d0d42 0x126002801f0082 0x61c2c780b90225 0x23bc46c8177180e) (w 0xe41ec8557006a 0x7c350881113fa 0xd6024802b000a 0xeac27780fb098d)) (q (w 0x12c013823f0a1a 0x1e1c3d28a21026e 0x127440887f71016 0xa74011404b8c32) (w 0x24c46c825b05c2 0x1e6c2e682850096 0x204c37d880b0992 0x151424e88670d42))))) (q (q (q (q (w 0xfa4011c8ef0c36 0x1cca025c9490082 0x258453882b91b82 0x61c1de828d0176) (w 0x2524025823d146e 0x1f5c01c8049006a 0x1400f86a11022 0x72c60240358056)) (q (w 0x13a024c31102e6 0x38dc02480d704b6 0x1bd4307861702c6 0x1a8440489e30b96) (w 0x58c07b8a188093 0x12c20b83c88097 0x20443eb804915fe 0xe4350880913c6))) (q (q (w 0xd40158005003e 0xfa401182168093 0x7c02589490072 0x8e024802b000a) (w 0x151424e82130f35 0x5cc268404d9016 0x28dc1de804d00ab 0x12402589490046)) (q (w 0x1a8440887d7006a 0x8e0158005003e 0x2454025810b1215 0x1a8440887d70046) (w 0xe40158005003e 0xd60498b8a8047 0x7a01cc0931189 0x133a011c023006a)))) (q (q (q (w 0x12640d84a10b96 0x18c012817713a1 0x151430b828303ee 0x172c5e78026804b) (w 0x14a429587c50ebe 0x273c3fd87f51056 0x12740a080250e36 0x6a41f482db0082)) (q (w 0x12c09685450322 0x12745c88140804b 0x1f5451c83bd00aa 0x25457f882b1052) (w 0x4b430b8545004a 0xac002801f0096 0x8c0c880030342 0x960e081f6800b))) (q (q (w 0x7c01180050282 0x225466c84ce800b 0xcb43eb89e30506 0x204440485290a56) (w 0x7e3508a231016 0x8e18880ef0645 0xaa404e8c7f001d 0x1b0c18d898c804f)) (q (w 0x27a015c3110d8e 0xca424985df0b2a 0x32f404689a90d92 0x1062ab862f0bee) (w 0x355c364837d05bd 0x1362fb831119ce 0x125c02acb350979 0x1141e884030772)))))))) (q (q (q (q (q (q (q (w 0x249424a85a10302 0xe8a02bc00509c2 0x552030cce701fa 0x39fc0d9406396a6) (w 0x164c2ca876f044a 0x18441c830305ca 0x1042e8809503aa 0x17dc0d0862f0aae)) (q (w 0x168433c406b8282 0x1b640aa860f092a 0xc8a036c52709b6 0x1a3c188898d01d2) (w 0xc8422c406f9822 0x4f42c083f3098a 0x124c00d8ae30192 0xc9c1948077195e))) (q (q (w 0x16ec65a806f0d92 0x1a3c34683110046 0xd643d7401b9822 0x8e65a81970b76) (w 0x206c3698a0d0011 0x17344f1856b0c92 0x202c4048a21144a 0x8c46582cf02ee)) (q (w 0x213449588e117b2 0x2cc5c5400989ba 0x2ec400440238576 0xa34011868f0d1a) (w 0xa340cb8e1e8013 0xeac01082d680e3 0x288451285cd0ad6 0x305440585e50bc6)))) (q (q (q (w 0x151c0b681770d42 0x4bc03bcdf30043 0xcd4146802300e2 0x2ec4608801b0012) (w 0x318a004cc110d1e 0x2600482a3016e 0x32d42c6855908e5 0xac24a866d0cea)) (q (w 0x65c2ca83110d86 0x162c173832a8047 0x65c011868d0d1e 0x5b2011c3110b2a) (w 0x257c468402b982a 0xc04097802b0a8e 0xc4436186c70bb2 0x49c26e80308057))) (q (q (w 0x494520836b0456 0x354436a8aff141a 0xb7c19c812f0606 0x1540118b8b0056) (w 0x85c15180090622 0xc619c8e4e8057 0x28344eb822b01f1 0x1dbc520836b15fe)) (q (w 0x2e4438d877b1052 0x2f644f788f50606 0x1c624e84dd11c2 0xaec0b2825f0f7d) (w 0x1f4018807080fb 0xce403b88da8063 0x240188b8b00e2 0xc600282a30056))))) (q (q (q (q (w 0x3cc2a38b5f01cd 0x2024512849d1d3a 0x2dc12e8bb51016 0xac01880b718c6) (w 0x14da004c0050012 0xae36483290926 0x14018c31100de 0x2bfc4eb82e280df)) (q (w 0xc8c16f80d10672 0xbc42154071836a 0x2634087811504ce 0x6946ab86c70032) (w 0x1db44f180710d1e 0xc4402a880b1012 0xce46624019800a 0x24ac47a8929077a))) (q (q (w 0x2ed46e684dd0302 0x1bc00280090032 0x211a00cc2170546 0x7a037c8e105c6) (w 0x24a4010838f0346 0x278c03784dd1256 0x2424e86a11012 0x594097401f8032)) (q (w 0x1b045ab401f803e 0x1afc5a640219352 0x842a080c1131a 0x125468b800f06ae) (w 0x30443478a89051a 0x30445fe801e801f 0x3c482401f800a 0x1400f82a309c2)))) (q (q (q (w 0x23d44188928803f 0x8672185271256 0x20ac38d84dd13dd 0x1a82010c49d0042) (w 0x239414d88f9039a 0x1f5c20b8aaa80df 0x2e4447d40719022 0xd2c405807111ce)) (q (w 0x1274590802100de 0x8600f80190012 0xdc463817704c1 0x6ac38087570086) (w 0x2a7c3288bd11556 0x1d043af87d309c2 0x9b410e8b910f8a 0x242c478849d11ba))) (q (q (w 0x7c0108845121a 0x196c0048b210032 0x2dc4924009800a 0x6626e84e11266) (w 0x1e6a00fc009000a 0x4a010ca2519ee 0x15c46c89eb096a 0x2494007890311de)) (q (w 0x252426e84e11266 0x2448a8005003e 0x1b2406883728013 0x183c61683110646) (w 0x1a3416f833915fe 0x17dc1888ce71aae 0x1b4c1158a40803f 0x38dc47c88e5061e)))))) (q (q (q (q (q (w 0xc0c1e58968806f 0x7ac46440578502 0x164c16f88df120a 0x17142e8810700c2) (w 0x17dc31785570082 0x312030c0050012 0x17dc015406f8c66 0x1b040f4808e8057)) (q (w 0x1a3401580719352 0x242fb8c11051a 0x278c00f402b800a 0x7e40588090eda) (w 0x1a8203bc34b11c1 0x7c03bc07702ca 0x183c12880d6803f 0x391c19c8035092a))) (q (q (w 0x1f646d81bd11be 0x5dc044c5b906a1 0x151401c83010042 0x137416f88f50746) (w 0xe651288411442 0x59401c833900ad 0x1284104874d00fa 0x1bec40d803719b2)) (q (w 0x28943b687d713c6 0x204440488130dea 0x17dc2d7865b1016 0x1384030802b003e) (w 0x1dc002800909ba 0x1d7c563400989ba 0x12745af801f8f8a 0x24c4638177042e)))) (q (q (q (w 0x9b415185450502 0x2448588f111ba 0x2627080610056 0x24c24e801311b1) (w 0x24cc4a48903042e 0x23bc26e80190056 0x260028009122a 0x6ca00cc5470109)) (q (w 0x534011849b010a 0x2400282350282 0x66c0328055042e 0x2404a8003000a) (w 0x34420282668047 0x1dbc3f089d70b7a 0x4b42a683390406 0x340a082170502))) (q (q (w 0xae0cd801500ca 0xa2441487df018d 0x266c36c850d050e 0xce400681a900b6) (w 0xde24e819b0a9a 0x6e002801b0045 0x55424a8593004d 0x1a3c5d8814d09b6)) (q (w 0x19e2011cc110d1a 0x51c0a585bb131a 0x55424a85930a82 0x6ca013c14d09b6) (w 0x9c12e81410032 0x6c24e8023012a 0xc002819b00ca 0xc404a40198012))))) (q (q (q (q (w 0x55200dc1a10056 0x1940a684db17ea 0x1400480030336 0x3c0dd81548047) (w 0x14608868f0046 0x6400a812d001a 0x355a007c0090006 0x5345d8814b131a)) (q (w 0x25401b85270a76 0x4b400a801b001e 0x140cd80650032 0x3e00480030342) (w 0x25419c828100d5 0x684317804106ea 0x17dc03840158282 0x3044346828d001e))) (q (q (w 0x1bc0aa4019800a 0x3540a684db18fe 0x6436483290926 0x3c2fb8c110516) (w 0x13200cc0050012 0x20ac00981b300da 0x534101849b0ede 0xce409685450bee)) (q (w 0x6e0a080950502 0x85c24e801303ed 0x4b400c80950036 0xc0078141002a) (w 0x1600280090342 0x1fdc40587df017d 0x2640489e31022 0x15a2007cd8b0009)))) (q (q (q (w 0x132c0ba40138ff2 0x259200ac9b7097e 0x108426e88f5171a 0x329c1b0800f0546) (w 0x6600283550d9a 0x1f443db87e10029 0x3c0a6820315ae 0x66c11a812d0502)) (q (w 0x2540c8860f001a 0x1f0c36d81f506c2 0x640d4849d194e 0x16002835501d6) (w 0x1b2417c80e10bf9 0x3e00283250692 0x4d200acb5b0bf9 0xc4408d40198246))) (q (q (w 0x6e00286d70d1e 0x52007c00f019d 0x317436482c701da 0x1a4419283450136) (w 0x373200ac0050dae 0x3a00cc0050032 0x5bc5b48c5d1352 0x3e00286d70d22)) (q (w 0x1a200fc7fb003d 0xb1c244848f069a 0x24c00c4023800a 0xb2404d8de08033) (w 0x24415b4027800a 0x21c538834d0f2a 0x53c16487610176 0x660028019004e))))))) (q (q (q (q (q (q (w 0x373409a86bd0a75 0x1436b814f17fa 0xac5fe80268057 0x6600280190dae) (w 0x23644a885db183d 0x2ff410980450dae 0x24944778c9f0ec2 0x1426e84e11266)) (q (w 0x2200cc01912ae 0x202c51085db0ca2 0x141a28c5c8013 0xae2878004804f) (w 0x660028a790031 0xe1a018ca790009 0x1201bc149069e 0xc40014039827e))) (q (q (w 0x55404980a68063 0xfbc03c40418032 0xd341eb858d08f2 0x156c2208a83066a) (w 0x94c02980e50a86 0x25414080410b36 0xc163809b032e 0x5340028a790282)) (q (w 0x6a020c0930032 0xcd41a686d90a4e 0x20a45a281871506 0x1a4404a8b910fa6) (w 0x151436b809b0282 0x4b430b8005058e 0x53424d81910082 0x1ea00dc0930032)))) (q (q (q (w 0x24c0a68527036e 0x1341888b82809b 0x1514011809b012a 0x5540cd8005058e) (w 0x185c00d800d1a7e 0x5340c88041025a 0xa00dc0190126 0x64002801b14f2)) (q (w 0x151c00f401b8072 0x25200fc49d02ee 0x21c45af827f004e 0x6c0d988b70f8a) (w 0x12740f2814c8047 0x10140ea80230936 0x1f74220803d136e 0x6cc0cd88b70f8a))) (q (q (w 0x8e00c81910036 0xc2013cb5f06f1 0x640a082350046 0x6c05740238072) (w 0x8c01580030282 0x1de200dc0390032 0x544d486bd03d2 0x6400d8095001e)) (q (w 0x8c36b868d0072 0x160c41f4005800a 0x94c1638b47006e 0x3e2c98275032e) (w 0x9d4163803704d1 0x3e007825e802b 0x138447080b711bd 0xb34007401989ba))))) (q (q (q (q (w 0x59400a80dc8037 0x8e0b984d2802b 0x178460a801b1195 0x37346f9829317b2) (w 0x2322015c00509ba 0x38c2a38c1504ba 0xac05b892304fa 0xae002801909c2)) (q (w 0x67405581a51329 0x164c44e844307a6 0x57a018c62f0aae 0xe63178595032a) (w 0x19240c182d100b1 0x17341f585c318d6 0x202c51089f5144a 0x232a01ec177172a))) (q (q (w 0xa4c426803d0b8a 0x137400c80150056 0xf44644041800a 0x2dc01c89231092) (w 0x6400a84e10082 0x14da00ac0050056 0x1a0433c82190c16 0x18dc3188593092a)) (q (w 0xae0028c568033 0xe65af875f102d 0x11c1a28129055d 0x2ef2020ce050592) (w 0x141c04a830d16be 0x6cc0e08e050082 0x1415d8157001e 0x15b42618ac0801f)))) (q (q (q (w 0x1ad440f87c90ec6 0xe404a804103fa 0x55c0068235001e 0x50400d81b302ee) (w 0x2062007c005002a 0x2a140fe8c8b058a 0xf4c3a380ab0242 0xfb4234850b0a4e)) (q (w 0x16bc2ab862f0062 0x15c432d817d001e 0x164c24d800302ae 0x540a684db02aa) (w 0x56c2b6400f800a 0x6e3fd87c50ebe 0x1d8428581bf0341 0x2ec0d980870046))) (q (q (w 0x140ab81a904ba 0x540a0800f016e 0x89418686ba801f 0x142c0068235012a) (w 0x3ac318835f0032 0x540ab8141001e 0x338c1d0400f800a 0x1f5c4f186291036)) (q (w 0x204440485f313ea 0x142c3508adf1016 0x30ac46e8035002b 0x20f447680bb0046) (w 0x14472898111de 0x66073800f025e 0x218c46b839d0111 0x602018c0050a8a)))))) (q (q (q (q (q (w 0xd601881a3019a 0x47a01cc0050525 0x232c0a78b4702a2 0x18a419b84dd0546) (w 0xf472d8545099a 0x1f5c4f18a4907d6 0x202437a8a2113ea 0x1254350880b1022)) (q (w 0x30ac0b240419346 0x3c0208038808f 0x8a020c019008e 0x327c05d89131036) (w 0x18a414080351202 0x85a01ac0050a8a 0x278c01a879b093a 0x202451085cd0fae))) (q (q (w 0x11c350880b1022 0x144ae89470a8a 0x1ed464f88c6806b 0x1e6c52283bd0302) (w 0xcdc39f828f031a 0x8cc31481af0306 0xf40278545099a 0x278c52483eb0b86)) (q (w 0x28844fa85cd0fae 0x202c40888090dea 0x136023800f0d42 0xb4404989930ad5) (w 0x60c147879b050a 0x173410583eb0b86 0x1a844058a2113ea 0x1344a4854510ce)))) (q (q (q (w 0x640208035008e 0x544824035801e 0x24c64f802301ba 0x288452485450176) (w 0x42708291124a 0x37200acdcd1016 0x5435080418126 0xd46e6802b1cfa)) (q (w 0x37200ac00f0032 0x141aa82430222 0x235c02281f28033 0xa04199801f08a6) (w 0x2fd429f8901022e 0xd544a7801906be 0x125400a80eb0c62 0x11c56f4019800a))) (q (q (w 0x142c31880e306aa 0x6600a801901d6 0x5400c8d8b1b99 0x14540528a3a802b) (w 0x7e408f4019863e 0xd61408378803f 0xa7c14e8c0115e5 0x11e00281570982)) (q (w 0x6cc26381770f95 0x13670283e10a0e 0x116c2bb87d5066d 0x73c08f83bd030e) (w 0x24c0228181059a 0x5ac0bb81b30b42 0x4b42a281570352 0x13e00284950006))))) (q (q (q (q (w 0x7f40278a5b0ad5 0x17cc2f8804d0342 0x11c34481570bb2 0x140a0812d0a8a) (w 0x141c70281a0809b 0x1be441084c712e6 0x1342b387cd132e 0x4b42a28157008e)) (q (w 0x11e00281410d12 0x6841f0885d0365 0x1d8c4fe881f1526 0xb4418f82ab0eca) (w 0x196c2ec85f30aca 0x12fc26183e902ae 0x84437f80670eb2 0xa0c14281a90756))) (q (q (w 0x5dc009404d800a 0x201c3ca81b3049e 0x4e1408095068a 0x33740d985a1003d) (w 0x138c26480130342 0x1bfc3d8804d0086 0x11c1d383ab0422 0x4b42a281570352)) (q (w 0xa14141849507d2 0x3242009c0050282 0x2a0c09480370776 0xf845a38275058e) (w 0x54009401f868a 0x12dc3fd4013801e 0x5dc4ee89ed0f8a 0x69400840378a8a)))) (q (q (q (w 0x357c307816700e6 0x1f4c02f84550ae6 0x41401084970772 0x7f45458399068e) (w 0x6046158403077a 0xdc0d985a1008a 0x4b42a2814102ae 0x4c24a800f002a)) (q (w 0x71c0954011800a 0x6840bb81b3168e 0x20643af8a93054e 0x12fc3cd87fb0fa6) (w 0x441d384b50986 0x4b42a2814102ae 0x4c24a8015001e 0x327c04a4011800a))) (q (q (w 0x42412b40138502 0x1d7c04c87fb093a 0xa9401d801719ea 0x69c05080970232) (w 0xdc0d9802f0602 0x4b42a281410026 0x4e0aa84db029a 0x8c0d9850b037d)) (q (w 0x4c0d080930176 0x55411284db029a 0x5040ab81a90022 0x460028015001e) (w 0x12742a281770035 0x18c401a800d01d6 0x4440fe8bf28027 0x3ac24e812d0a8a))))))))) (q (q (q (q (q (q (w 0x18c401a800d02ae 0x6cc03180050282 0x340cd80350026 0x50400880eb0c62) (w 0x460078015025a 0x306c0068aa502c1 0xe0c6a584490a3a 0x53c28386110252)) (q (w 0x125415d81571706 0x2541a282970532 0x3c00f80050502 0xa0404a827f0022) (w 0x322a006c0150282 0x306c4cb811d1042 0x15140ab81050ad6 0xee422a8005025a))) (q (q (w 0xf3c23b83a702d2 0x60408f840306fe 0x6cc2d08093008a 0xa5c04a800d0382) (w 0x3c0a082810532 0x125400882bb002a 0x6b418b81de801b 0x66c28985d901a2)) (q (w 0x2a4c4b9849704ce 0x11dc1a3823907d6 0x1dbc40f845b079e 0x80c08f80030806) (w 0x24c00380450302 0x7f40e081b30b42 0x12540068c2b0342 0x15140a081570352)))) (q (q (q (w 0x4400a800f025a 0x24c0434007800a 0x136c0a680250ec2 0x504008800702aa) (w 0xc1c46d4007802a 0x13744708c9f0106 0x39c002800711da 0xb4c029400d91de)) (q (w 0x12fc4658a210f72 0x1a84406803d1016 0x1c1498e95109a 0x3e00284dd001a) (w 0x288473b84bf02fd 0x36fc11086a11016 0x3c002804b0066 0x15640e8400f800e))) (q (q (w 0x37412981970ab6 0x4e2007c00d001e 0xac55685e7029e 0x1a8440589f51b9a) (w 0x3732008c007001e 0x4406e801384ba 0xd0a007c00f001a 0x4c4235805d17a2)) (q (w 0x6643688b930466 0x25544ae89470da6 0x20443eb8a250c96 0x2884524880913c6) (w 0x4600286a11016 0x13742d48c9f0325 0x1a8440580110002 0x70a00ac00506ca))))) (q (q (q (q (w 0x3c00680dd0106 0x3400a8005000e 0x5200bc007001e 0x340038dcd0082) (w 0x3653c8017001e 0x2d3c0f881851b81 0x2382007c0a9034a 0x203428584dd06c6)) (q (w 0x14476800711d2 0x2e2c12f8012802b 0x4e00680150576 0x20244f18cd30011) (w 0xe40258c56802b 0x244c3508015129e 0x1c006816512aa 0x14009895d000a))) (q (q (w 0x2ab43d980b4802b 0x5e26e890f125a 0x241415183db0169 0x27d400b8a0f101a) (w 0x59435084e11016 0x4c00a8017800a 0x248a009c007001a 0x14270829300fe)) (q (w 0x1c0098355002e 0x68c0184013801a 0xb418c80750092 0x151466c8629067a) (w 0x3644f086d30012 0x25744a3801115fe 0x1f5c2e6864b12aa 0x292440489e31022)))) (q (q (q (w 0x594350880b1442 0xcda004c005135e 0x250c26685450c52 0x27d41f5890f12ae) (w 0x4450780f48023 0x1f5c4f18a490012 0x204440486f51442 0x26bc0b286a11016)) (q (w 0x40c5914009800a 0x9fc149835b0176 0x15144b287fb1202 0x3ac24e89471226) (w 0x4600286a11012 0x142c3d9880d121d 0x1a8440589f50022 0x24075835502ca))) (q (q (w 0x26003800d0026 0x3c0d988530335 0x360028157003a 0x331c04a81a10602) (w 0x27d400089750d6a 0x179c0a0817d1442 0x240ab80070322 0x1f746394001800a)) (q (w 0xbdc3e2819b03aa 0xd14146800d001e 0x310c35a80950602 0x3e00281570bce) (w 0x340d9830105e9 0x143e48157003a 0x5142318b0c801b 0x5e443640118412)))))) (q (q (q (q (q (w 0x331c0074013863a 0xc007c1570bce 0x19241684015800a 0x4ca00bc177178e) (w 0x50c118834101b6 0x35743968011015a 0x314405080a305b2 0x7404a803f061a)) (q (w 0x179c0a080170366 0xd9441487f302ae 0x740d94017800a 0xc7c05282f5007e) (w 0x140ab85e70282 0x1f2439a80168037 0x5042f380130ec6 0x1424e801b02ae))) (q (q (w 0x5e01982248027 0x53c0d3813b0219 0x3401f81d30142 0xc0ab85e70026) (w 0x5440c876b103e 0x50400381910002 0x36002817d0012 0xb641d880a3098d)) (q (w 0x8fa009c0c30356 0x6426382850756 0xa540098515014a 0x172c25780108027) (w 0x5e43e487a70026 0x25d421e881f02e2 0x20a400681a103fa 0x6a4000877b0fe6)))) (q (q (q (w 0x1c0c885e70282 0x14004800302ae 0x2542a18b5e8003 0x9a006c01d04a6) (w 0x206424e8b15046a 0x4075850b0d66 0x50400381910bce 0x6002800902ae)) (q (w 0x532007c005001d 0x22c50185270176 0x6440ab81a903a6 0x4600280030576) (w 0x8945ef82a1098d 0x142c008800d02aa 0x20640ab85e7093a 0x3c40f87a70f92))) (q (q (w 0x50400381910006 0x46002817d0012 0x66c4ca819d0349 0x74c4298081051a) (w 0xaec0a081570366 0x2c0534013800a 0x343fd8155046a 0x2e00e80950502)) (q (w 0x126c2b380170299 0x44009800b0d0a 0x3c40f88190f92 0x6442f3814102fa) (w 0x240018157000e 0x9740534003800a 0x70402881b302aa 0x2e00480070282))))) (q (q (w 0x40058a790006 0xa4653803e8003 0x1acc40f87c91412 0x15142f381411522) (w 0x55c075850b025a 0x80a001c191000a 0x2b4c14c81b30126 0x1acc40f87c91412)) (q (w 0x142c09685450bce 0xc002815701d6 0x5040c8800103de 0x280070012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R Z1850 u108 108),Z2793⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3959,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),Z2014,(R Z2910 u128 128)⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,(R (R Z2326 u111 111) u125 125),Z3352⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1635 u128 128),Z2630,Z3619⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3877,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,Z1889,Z2817⟩,⟨⟨Z421,Z3982,Z421,Z421⟩,Z1283,(R u57 (R u42 Z2074 42) 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,Z1509,(R u112 Z2369 112),Z3427⟩,⟨Z947,(R u65 Z1684 65),Z2692,Z3691⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R u71 Z1148 71),(R u6 Z1925 6),Z2843⟩,⟨⟨(R u76 Z559 76),Z4013,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1390,(R u44 (R u42 Z2130 42) 44),Z3203⟩,⟨⟨(R (R Z761 u12 12) u48 48),Z4153,(R (R Z761 u12 12) u48 48),(R (R Z761 u12 12) u48 48)⟩,Z1550,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3508⟩,⟨Z991,Z1752,(R Z2724 u61 61),Z3757⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1187,(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z609,(R Z4053 u90 90),Z609,Z609⟩,Z1439,(R u44 (R u42 Z2237 42) 44),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u91 Z1578 91),(R u50 Z2548 50),Z3564⟩,⟨Z1032,Z1794,(R u50 Z2758 50),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),Z1866,(R Z2802 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3968,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1235 57),(R u112 Z2042 112),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z653 6),Z4093,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R u42 Z2334 42),Z3373⟩,⟨Z902,(R Z1639 u128 128),(R Z2642 u123 123),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3882,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R Z1900 u69 69),Z2823⟩,⟨⟨(R u76 Z448 76),Z3989,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1294 u58 58),(R u57 Z2083 57),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u7 Z697 7),Z4126,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2396,Z3462⟩,⟨(R Z973 u52 52),(R u50 Z1699 50),(R Z2696 u114 114),Z3712⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3915,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2847⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z4036,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R u91 (R u76 Z1407 76) 91),Z2170,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u112 Z775 112),Z4157,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1563,(R u57 (R u50 Z2496 50) 57),Z3515⟩,⟨Z998,Z1768,Z2736,Z3778⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3938,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1194,(R u7 Z1974 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z616,(R Z4059 u90 90),Z616,Z616⟩,(R Z1452 u61 61),Z2280,Z3320⟩,⟨Z840,(R Z1609 u64 64),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3585⟩,⟨Z1039,Z1799,(R u50 Z2765 50),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R Z1876 u5 5),Z2807⟩,⟨⟨(R u1 Z379 1),Z3972,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u91 Z1258 91) 121),Z2049,(R u121 Z2934 121)⟩,⟨⟨(R u70 Z668 70),Z4099,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2339,Z3380⟩,⟨(R u91 Z926 91),(R u1 Z1653 1),Z2678,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1126 7),(R u6 Z1912 6),Z2834⟩,⟨⟨(R u76 Z501 76),Z4003,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2107 121),Z3178⟩,⟨⟨(R u7 Z706 7),Z4130,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1532 u90 90),(R Z2404 u48 48),Z3488⟩,⟨(R Z977 u52 52),(R u50 (R u42 Z1710 42) 50),Z2703,Z3725⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3921,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1168,(R u70 Z1947 70),Z2854⟩,⟨⟨Z580,Z4043,Z580,Z580⟩,(R u91 (R u76 Z1411 76) 91),(R (R (R Z2217 u108 108) u111 111) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,(R u91 Z1567 91),(R u57 Z2503 57),Z3522⟩,⟨Z1002,Z1774,(R Z2748 u125 125),Z3784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3946,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,(R u71 Z1988 71),Z2892⟩,⟨⟨Z625,Z4077,Z625,Z625⟩,Z1460,(R Z2300 u61 61),Z3328⟩,⟨(R u50 Z854 50),(R Z1613 u64 64),Z2594,Z3595⟩,⟨Z1048,(R Z1822 u52 52),(R u50 Z2770 50),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),Z1881,Z2812⟩,⟨⟨(R u65 Z403 65),Z3976,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1271,Z2064,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4104,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,(R u112 Z2358 112),Z3386⟩,⟨(R u91 Z935 91),(R u65 Z1670 65),Z2682,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3905,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),(R u6 Z1920 6),Z2838⟩,⟨⟨(R u76 Z507 76),Z4009,(R u76 Z507 76),(R u76 Z507 76)⟩,(R (R u91 Z1374 91) u123 123),(R u42 Z2122 42),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4136,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1538,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3498⟩,⟨Z984,(R (R Z1744 u106 106) u114 114),Z2712,Z3739⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3930,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1178,Z1952,Z2858⟩,⟨⟨Z590,Z4047,Z590,Z590⟩,(R u76 Z1421 76),(R (R Z2222 u111 111) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z806 1),Z4165,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),(R u121 Z2528 121),Z3547⟩,⟨Z1019,Z1780,Z2753,Z3791⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3953,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,(R u71 Z2000 71),(R Z2906 u128 128)⟩,⟨⟨(R u6 Z635 6),Z4084,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),Z2311,Z3337⟩,⟨(R u50 Z863 50),Z1624,(R (R Z2619 u52 52) u59 59),Z3614⟩,⟨(R u6 Z1060 6),Z1837,Z2782,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),(R Z1851 u108 108),Z2794⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3960,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),Z2023,(R Z2911 u128 128)⟩,⟨⟨(R u6 Z648 6),Z4089,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,(R Z2327 u125 125),Z3353⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1636 u128 128),Z2632,Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3879,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,Z1890,Z2819⟩,⟨⟨(R u42 Z431 42),(R Z3983 u90 90),(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1291 u58 58),(R u57 Z2076 57),Z3093⟩,⟨⟨(R u7 Z688 7),Z4111,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1510,(R u112 Z2371 112),Z3443⟩,⟨Z951,(R u65 Z1685 65),Z2693,Z3696⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3912,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1150 71),Z1926,Z2844⟩,⟨⟨(R u76 Z561 76),(R Z4032 u90 90),(R u76 Z561 76),(R u76 Z561 76)⟩,Z1393,(R u44 (R u42 Z2132 42) 44),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z763 u48 48),Z4154,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1555 u27 27),Z2488,Z3509⟩,⟨Z992,Z1754,(R Z2725 u61 61),Z3763⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3935,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1190,(R u7 Z1968 7),(R Z2882 u52 52)⟩,⟨⟨Z610,(R Z4054 u90 90),Z610,Z610⟩,Z1440,(R (R u44 (R Z2248 u12 12) 44) u48 48),Z3317⟩,⟨(R u65 Z826 65),(R u91 Z1579 91),(R u50 Z2551 50),Z3566⟩,⟨Z1034,Z1795,(R u50 Z2759 50),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),Z1869,(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3969,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1237 u27 27),Z2043,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4096,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R u42 Z2335 42),Z3375⟩,⟨Z905,Z1640,(R Z2644 u123 123),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3883,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),(R Z1901 u69 69),Z2824⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3991,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R Z1295 u58 58),(R u121 Z2102 121),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4127,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1522,Z2398,Z3469⟩,⟨(R Z974 u52 52),(R u50 (R u42 Z1701 42) 50),(R Z2697 u114 114),Z3713⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3916,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2849⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z4038,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R u91 Z1408 91),(R u44 Z2175 44),(R Z3209 u125 125)⟩,⟨⟨(R u112 (R u76 Z778 76) 112),Z4158,(R u112 (R u76 Z778 76) 112),(R u112 (R u76 Z778 76) 112)⟩,Z1564,(R u57 (R u50 Z2497 50) 57),Z3517⟩,⟨Z999,Z1769,Z2738,Z3780⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3939,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1196,(R u7 Z1976 7),Z2886⟩,⟨⟨Z618,(R Z4060 u90 90),Z618,Z618⟩,(R Z1453 u61 61),Z2283,Z3321⟩,⟨Z845,(R Z1610 u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3589⟩,⟨Z1041,Z1800,(R u50 Z2766 50),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R Z1878 u5 5),Z2808⟩,⟨⟨(R u1 Z386 1),Z3973,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1260 121),(R u112 Z2051 112),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),Z4100,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,(R u42 Z2346 42),Z3382⟩,⟨Z928,(R u1 Z1655 1),Z2679,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R u6 Z1914 6),Z2835⟩,⟨⟨(R u91 (R u76 Z503 76) 91),Z4005,(R u91 (R u76 Z503 76) 91),(R u91 (R u76 Z503 76) 91)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2109 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z709,Z4131,Z709,Z709⟩,(R Z1533 u90 90),(R Z2407 u48 48),Z3491⟩,⟨Z981,Z1720,Z2704,Z3733⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3927,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1170,(R u70 Z1949 70),Z2855⟩,⟨⟨Z583,Z4044,Z583,Z583⟩,(R u76 Z1418 76),(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4162,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,(R u57 Z2505 57),Z3524⟩,⟨Z1003,Z1775,(R Z2750 u125 125),Z3786⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3947 u90 90),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,(R u71 Z1991 71),Z2897⟩,⟨⟨(R Z627 u69 69),Z4078,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,(R Z2301 u61 61),Z3331⟩,⟨Z856,Z1615,(R (R Z2615 u52 52) u59 59),Z3596⟩,⟨(R Z1051 u69 69),Z1828,(R u50 Z2771 50),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),Z1883,Z2813⟩,⟨⟨(R u65 Z405 65),Z3977,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,(R u57 (R u42 Z2067 42) 57),(R u121 Z2973 121)⟩,⟨⟨(R u70 Z677 70),Z4107,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1497,(R u112 Z2359 112),Z3388⟩,⟨Z937,(R u65 Z1673 65),Z2683,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1142 71),(R u6 Z1921 6),Z2839⟩,⟨⟨(R u91 (R u76 Z510 76) 91),Z4010,(R u91 (R u76 Z510 76) 91),(R u91 (R u76 Z510 76) 91)⟩,Z1375,(R u42 Z2124 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3500⟩,⟨Z986,(R (R Z1745 u106 106) u114 114),Z2713,Z3741⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3931,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,Z1958,Z2859⟩,⟨⟨Z596,(R Z4049 u90 90),Z596,Z596⟩,Z1428,(R u44 (R u42 Z2225 42) 44),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z809 1),Z4166,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1573 91),(R u121 Z2529 121),Z3550⟩,⟨Z1022,Z1784,(R u50 Z2754 50),Z3792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3954,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R u71 Z2003 71),(R Z2907 u128 128)⟩,⟨⟨(R u6 Z638 6),Z4085,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2320,Z3339⟩,⟨Z866,Z1627,(R Z2620 u59 59),Z3615⟩,⟨(R u6 Z1063 6),(R Z1846 u108 108),Z2783,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),Z1852,(R Z2800 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3961,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R Z2033 u48 48),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z650 6),Z4090,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,(R (R Z2328 u111 111) u125 125),Z3357⟩,⟨(R (R Z897 u90 90) u114 114),(R Z1637 u128 128),Z2639,Z3623⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3880,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),Z1892,Z2820⟩,⟨⟨(R u42 Z440 42),(R Z3984 u90 90),(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1292 u58 58),(R u57 Z2080 57),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u7 Z694 7),Z4112,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,(R Z2380 u106 106),Z3445⟩,⟨Z952,Z1687,(R Z2694 u114 114),Z3708⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3913,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2845⟩,⟨⟨(R u76 Z574 76),Z4034,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1400 u12 12) u27 27),(R u42 Z2135 42),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u112 Z769 112),Z4155,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u91 Z1561 91),(R u57 (R u50 Z2490 50) 57),Z3510⟩,⟨Z995,Z1760,(R Z2726 u61 61),Z3775⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3936,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1191,(R u7 Z1971 7),(R Z2883 u64 64)⟩,⟨⟨Z612,(R Z4057 u90 90),Z612,Z612⟩,(R Z1450 u61 61),Z2276,Z3318⟩,⟨(R u65 Z830 65),Z1587,(R u50 Z2560 50),Z3568⟩,⟨Z1035,Z1797,(R u50 Z2760 50),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),(R Z1874 u5 5),(R Z2805 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3970,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u112 Z2045 112),(R u121 Z2932 121)⟩,⟨⟨(R u70 Z664 70),Z4097,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R u42 Z2336 42),Z3376⟩,⟨(R Z919 u27 27),(R u1 Z1644 1),(R Z2645 u123 123),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3884,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),(R Z1902 u69 69),Z2829⟩,⟨⟨Z474,Z3995,Z474,Z474⟩,(R u91 Z1353 91),(R u121 Z2104 121),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u7 Z701 7),Z4128,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1523,Z2399,Z3470⟩,⟨(R Z975 u52 52),(R u50 Z1705 50),(R Z2699 u114 114),Z3719⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3919,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,(R u70 Z1944 70),Z2850⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z4039,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R u91 (R u76 Z1409 76) 91),Z2181,Z3211⟩,⟨⟨(R u112 Z781 112),Z4159,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u91 Z1565 91),(R u57 Z2499 57),Z3519⟩,⟨Z1000,Z1771,Z2742,Z3782⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3941,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1198,(R u7 Z1977 7),Z2888⟩,⟨⟨Z619,(R Z4061 u90 90),Z619,Z619⟩,(R Z1454 u61 61),(R Z2297 u61 61),Z3325⟩,⟨Z847,(R Z1611 u64 64),(R (R u50 Z2566 50) u58 58),Z3591⟩,⟨Z1043,(R u44 Z1804 44),Z2767,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),Z1879,Z2809⟩,⟨⟨(R u65 Z396 65),Z3974,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1261 121),(R u112 Z2054 112),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),Z4101,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1493,(R u42 Z2348 42),Z3384⟩,⟨(R u91 Z929 91),(R u1 Z1656 1),Z2680,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R u6 Z1915 6),Z2836⟩,⟨⟨(R u76 Z504 76),Z4007,(R u76 Z504 76),(R u76 Z504 76)⟩,(R (R u91 Z1372 91) u123 123),(R u44 (R u42 Z2119 42) 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4134,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,(R u112 Z2476 112),Z3495⟩,⟨Z982,(R Z1742 u114 114),Z2706,Z3735⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3928,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1172,(R u70 Z1950 70),Z2856⟩,⟨⟨Z586,Z4045,Z586,Z586⟩,Z1419,(R (R Z2220 u108 108) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4163,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1570,(R u57 Z2506 57),Z3545⟩,⟨Z1004,Z1777,(R Z2751 u125 125),Z3787⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3948 u90 90),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,(R u71 Z1994 71),Z2901⟩,⟨⟨(R Z628 u69 69),Z4080,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2307,Z3333⟩,⟨(R u50 Z858 50),Z1616,(R (R Z2616 u52 52) u59 59),Z3610⟩,⟨(R Z1053 u69 69),Z1831,Z2777,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u70 Z1102 70),Z1884,Z2814⟩,⟨⟨(R u65 Z411 65),Z3978,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1275,(R u57 (R u42 Z2070 42) 57),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨(R u70 Z679 70),Z4108,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2363,Z3390⟩,⟨(R u91 Z939 91),(R u65 Z1676 65),Z2690,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3907 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1144 71),(R u6 Z1923 6),Z2840⟩,⟨⟨(R u91 Z516 91),Z4011,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1386,(R u42 Z2126 42),Z3201⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1544,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3501⟩,⟨Z987,Z1746,(R Z2721 u61 61),Z3754⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3932,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1184,(R u7 Z1962 7),Z2863⟩,⟨⟨Z599,(R Z4050 u90 90),Z599,Z599⟩,Z1429,(R u44 (R u42 Z2226 42) 44),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z811 1),Z4167,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,(R u121 Z2531 121),Z3555⟩,⟨(R Z1025 u5 5),Z1786,Z2755,Z3801⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3955,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1214,(R Z2005 u111 111),Z2908⟩,⟨⟨(R u6 Z642 6),Z4086,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1479 u125 125),(R (R Z2323 u111 111) u125 125),Z3341⟩,⟨Z872,Z1630,Z2623,Z3616⟩,⟨(R u6 Z1065 6),(R Z1847 u108 108),Z2787,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),Z1860,(R Z2801 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3967,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),(R u112 Z2039 112),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z651 6),Z4092,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2329,Z3372⟩,⟨Z898,(R Z1638 u128 128),(R Z2641 u123 123),Z3625⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),Z1895,Z2821⟩,⟨⟨(R Z442 u12 12),Z3987,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1293 u58 58),(R u57 Z2081 57),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u7 Z695 7),Z4123,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2394,Z3446⟩,⟨Z962,Z1693,(R Z2695 u114 114),Z3710⟩⟩,⟨⟨⟨Z190,Z3914,Z190,Z190⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2846⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z4035,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,(R u91 Z1406 91),(R (R u42 Z2142 42) u58 58),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u112 (R u76 Z772 76) 112),Z4156,(R u112 (R u76 Z772 76) 112),(R u112 (R u76 Z772 76) 112)⟩,Z1562,(R u57 (R u50 Z2493 50) 57),Z3512⟩,⟨Z996,Z1763,Z2729,Z3776⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3937,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1193,(R u7 Z1973 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z613,(R Z4058 u90 90),Z613,Z613⟩,(R Z1451 u61 61),Z2278,Z3319⟩,⟨(R u65 Z837 65),Z1608,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3570⟩,⟨Z1037,Z1798,(R u50 Z2764 50),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R Z1875 u5 5),Z2806⟩,⟨⟨(R u1 Z373 1),Z3971,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u91 Z1257 91) 121),(R u112 Z2048 112),(R u121 Z2933 121)⟩,⟨⟨(R u70 Z667 70),Z4098,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2337,Z3378⟩,⟨(R Z924 u27 27),(R u1 Z1647 1),(R Z2646 u123 123),Z3658⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u7 Z1124 7),Z1905,Z2833⟩,⟨⟨(R (R Z495 u12 12) u27 27),Z3997,(R (R Z495 u12 12) u27 27),(R (R Z495 u12 12) u27 27)⟩,(R u91 Z1365 91),(R u121 Z2106 121),Z3158⟩,⟨⟨(R u7 Z703 7),Z4129,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1528 u90 90),Z2401,Z3472⟩,⟨(R Z976 u52 52),(R u50 (R u42 Z1707 42) 50),Z2700,Z3722⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3920,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1163,(R u70 Z1946 70),Z2853⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z4042,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,(R u91 Z1410 91),(R Z2196 u59 59),Z3231⟩,⟨⟨(R u112 (R u76 Z784 76) 112),Z4160,(R u112 (R u76 Z784 76) 112),(R u112 (R u76 Z784 76) 112)⟩,(R u91 Z1566 91),(R u57 Z2502 57),Z3521⟩,⟨Z1001,Z1773,(R Z2747 u125 125),Z3783⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3945,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,(R u7 Z1978 7),Z2891⟩,⟨⟨Z622,(R Z4062 u90 90),Z622,Z622⟩,Z1457,(R Z2299 u61 61),Z3327⟩,⟨(R u50 Z849 50),(R Z1612 u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3593⟩,⟨Z1045,(R u44 Z1810 44),Z2768,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z1880,Z2811⟩,⟨⟨(R u65 Z399 65),Z3975,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1270,Z2060,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z674 70),Z4103,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,(R u112 Z2357 112),Z3385⟩,⟨(R u91 Z933 91),Z1661,Z2681,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),(R u6 Z1918 6),Z2837⟩,⟨⟨(R u91 (R u76 Z506 76) 91),Z4008,(R u91 (R u76 Z506 76) 91),(R u91 (R u76 Z506 76) 91)⟩,(R (R u91 Z1373 91) u123 123),(R u44 (R u42 Z2121 42) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4135,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1537,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3496⟩,⟨Z983,(R (R Z1743 u106 106) u114 114),Z2707,Z3737⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3929,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1176,(R u70 Z1951 70),Z2857⟩,⟨⟨Z587,Z4046,Z587,Z587⟩,(R u76 Z1420 76),(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4164,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1571 91),(R u121 Z2525 121),Z3546⟩,⟨Z1013,Z1778,(R Z2752 u125 125),Z3789⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3952,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R u71 Z1997 71),Z2904⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,(R Z1476 u125 125),Z2309,Z3335⟩,⟨(R u50 Z860 50),Z1621,(R (R Z2618 u52 52) u59 59),Z3613⟩,⟨Z1057,Z1832,Z2781,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3876,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),Z1886,Z2815⟩,⟨⟨Z417,Z3981,Z417,Z417⟩,Z1277,(R u57 (R u42 Z2072 42) 57),Z3052⟩,⟨⟨Z682,Z4109,Z682,Z682⟩,Z1500,Z2365,Z3415⟩,⟨(R u91 Z942 91),(R u65 Z1679 65),Z2691,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3908 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),(R u6 Z1924 6),Z2841⟩,⟨⟨(R u91 Z519 91),Z4012,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1388,(R u44 (R u42 Z2128 42) 44),Z3202⟩,⟨⟨(R Z735 u111 111),Z4139,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1549,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3505⟩,⟨Z990,Z1749,(R Z2722 u61 61),Z3756⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3933,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1186,(R u7 Z1965 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z4051 u90 90),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1433,(R u44 Z2231 44),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u65 Z821 65),Z1576,(R u121 Z2532 121),Z3563⟩,⟨(R Z1027 u5 5),Z1789,Z2757,Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3956,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1216,Z2011,(R Z2909 u128 128)⟩,⟨⟨(R u6 Z644 6),Z4087,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1480 u125 125),(R (R Z2325 u111 111) u125 125),Z3351⟩,⟨(R Z892 u90 90),Z1634,Z2627,Z3617⟩,⟨(R u6 Z1067 6),(R Z1849 u108 108),Z2788,Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
