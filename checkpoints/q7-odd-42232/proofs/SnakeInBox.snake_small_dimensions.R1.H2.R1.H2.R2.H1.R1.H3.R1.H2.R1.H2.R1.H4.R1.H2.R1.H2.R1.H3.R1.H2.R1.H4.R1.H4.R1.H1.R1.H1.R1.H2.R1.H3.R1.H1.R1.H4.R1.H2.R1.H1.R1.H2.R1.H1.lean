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
private def s2456391 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441003) (lf 155653) (lf 155653)) (lf 828759099802173576) (lf 114912455614601) (lf 59930564976683)) (node (node (lf 647199) (lf 16644087928) (lf 647199) (lf 647199)) (lf 26941189365801) (lf 16040714439) (lf 16040730801)) (node (node (lf 31338296188951) (lf 14227767320) (lf 31338296188951) (lf 31338296188951)) (lf 11584825526706189451290) (lf 999917878962176150) (lf 3416479)) (node (node (lf 2214830105) (lf 128658296356966) (lf 2214830105) (lf 2214830105)) (lf 1441185969646010400) (lf 140202699612367) (lf 3391803))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 120410282221763) (lf 1062978719843958954)) (node (node (lf 663569) (lf 13422362631) (lf 663569) (lf 663569)) (lf 33538661834773) (lf 5704933395) (lf 25233924152)) (node (node (lf 120407060603027) (lf 136350717116456) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 1558297154224209946) (lf 3244303)) (node (lf 15235080355) (lf 15235342531) (lf 876643) (lf 3227975))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 7315529805) (lf 16980484269)) (node (node (lf 10403111059) (lf 17046683655) (lf 10403111059) (lf 10403111059)) (lf 12416508055) (lf 1744981) (lf 140754468831420)) (node (node (lf 4093878293) (lf 119859250413626) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 121510733455565) (lf 3473689)) (node (lf 810740302977712260) (lf 954873085387358340) (lf 6644342821) (lf 3490133))) (node (node (node (lf 9887797121271134814212) (lf 12080685108) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243499) (lf 6376005711) (lf 16040911055)) (node (node (lf 117110136283283) (lf 14630469649) (lf 117110136283283) (lf 117110136283283)) (lf 8120639513) (lf 990910679573102740) (lf 140754602934462)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 11732696719070832476190) (lf 6376087583) (lf 3309867)) (node (lf 15503581351) (lf 127007486173379) (lf 127008761233574) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 58827026571307) (lf 936859236700815496) (lf 13355929156955920744490)) (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 11215841098488869093392) (lf 5436465225) (lf 140753462198448)) (node (node (lf 10330428900450345582600) (lf 15704342552) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015911211163) (lf 136903762043093) (lf 3547567)) (node (node (lf 10805821584) (lf 136355146301546) (lf 10805821584) (lf 10805821584)) (lf 1597507) (lf 1144036915530088654) (lf 3178813))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 129206509461699) (lf 7315742797)) (node (node (lf 1712273) (lf 14362001415) (lf 1712273) (lf 1712273)) (lf 11363446580124630417428) (lf 6107586627) (lf 140754200232120)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 4094074925) (lf 122610379350219) (lf 3178773)) (node (lf 29139809902627) (lf 1613893) (lf 6913024067) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 57349) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 14832738507) (lf 61030076833871)) (node (node (lf 1220629) (lf 11274616849) (lf 1220629) (lf 1220629)) (lf 12349390998) (lf 1531270608053633044) (lf 69826438225983)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (lf 1135011022429913260) (lf 139103053766813) (lf 3195163)) (node (lf 56628003266595) (lf 47834058006599) (lf 7315431461) (lf 3424599))) (node (node (node (lf 1286277) (lf 13422862408) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 7449731147) (lf 140203773485287)) (node (node (lf 954862087519248516) (lf 15704342545) (lf 954862087519248516) (lf 954862087519248516)) (lf 16711622825) (lf 1540282755446358038) (lf 17249067257)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 8523604047) (lf 3244337)) (node (lf 89462576903014139050622984) (lf 8486430125394151096454) (lf 843849) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 1663051) (lf 130307900334251)) (node (node (lf 1695879) (lf 196615) (lf 1695879) (lf 1695879)) (lf 797232803100295312) (lf 14027448525) (lf 140753327751344)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (lf 103366643761306) (lf 136354006221012) (lf 3178765)) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (lf 6644359235) (lf 1144036915261587614) (lf 3375425))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (lf 3288703019) (lf 1053955576194228418) (lf 8389501005)) (node (node (lf 3422724115) (lf 15435874311) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 14295916739) (lf 208915598770236)) (node (node (lf 981886983952629915) (lf 126455917625396) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107741) (lf 121510733373595) (lf 3293461)) (node (lf 3020234789) (lf 46734412161093) (lf 15504007363) (lf 3178833))) (node (node (node (lf 900799099506311300) (lf 1187845) (lf 900799099506311300) (lf 900799099506311300)) (lf 12684992677) (lf 15906513101) (lf 69826438291535)) (node (node (lf 29139004497941) (lf 12482723857) (lf 29139004497941) (lf 29139004497941)) (lf 3825639465) (lf 121510330785941) (lf 1720444884026638398)) (node (node (lf 14832345237) (lf 119860189937736) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 995415378645057692) (lf 3522845)) (node (lf 11342766243) (lf 98530627489893313900199942) (lf 61029808365639) (lf 3359067))) (node (node (node (lf 1679517) (lf 14362386518) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 14027448523) (lf 140203773452495)) (node (node (lf 10256524826167014998022) (lf 16912449553) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 34638710399003) (lf 119311441748167) (lf 3187075)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 1144019321196232862) (lf 52232909938719) (lf 3277107)) (node (lf 97318121824393) (lf 44535120453701) (lf 6912811049) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 12175256455500821782594) (lf 129207851638955)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 1728595) (lf 203416228479026)) (node (node (lf 87421711769747) (lf 117659019165736) (lf 87421711769747) (lf 87421711769747)) (lf 4094124077) (lf 52232909905947) (lf 3293453)) (node (lf 11208532131) (lf 14161584323) (lf 193520355377184) (lf 3506497))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 4094042157) (lf 5436448843) (lf 15906726061)) (node (node (lf 3422773267) (lf 16643981319) (lf 3422773267) (lf 3422773267)) (lf 103366241058964) (lf 14430134419) (lf 141304224653533)) (node (node (lf 1946378261) (lf 139650057355316) (lf 1946378261) (lf 1946378261)) (lf 103916399665325) (lf 999920078253867162) (lf 3277079)) (node (lf 99517145063587) (lf 117111478853827) (lf 1053968771877191842) (lf 3375445))) (node (node (node (lf 237573) (lf 1089560) (lf 237573) (lf 237573)) (lf 1433647) (lf 8707854109071898132676) (lf 17114718443)) (node (node (lf 83417800140907063963435012) (lf 14227767313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279119913) (lf 990910679573217476) (lf 141304358756543)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 8523341871) (lf 1826911) (lf 3375401)) (node (lf 15503532199) (lf 118211393167559) (lf 131407143297191) (lf 3539291))) (node (node (node (lf 385041) (lf 15436128358) (lf 385041) (lf 385041)) (lf 16040452263) (lf 13893198023) (lf 16040960209)) (node (node (lf 14429642899) (lf 11274616856) (lf 14429642899) (lf 14429642899)) (lf 32439015923739) (lf 119311441649815) (lf 3260675)) (node (node (lf 14966841503) (lf 128657491050586) (lf 14966841503) (lf 14966841503)) (lf 4094107681) (lf 69825364418591) (lf 3473717)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 8120770601) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (lf 828759099802157192) (lf 119310502125705) (lf 61030076801067)) (node (node (lf 647215) (lf 16912449541) (lf 647215) (lf 647215)) (lf 3288719405) (lf 16040845519) (lf 17248919761)) (node (node (lf 10330428900450345598996) (lf 14362001432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11584834533905444192282) (lf 972895731106496662) (lf 3449251)) (node (node (lf 2214830105) (lf 136354877866086) (lf 2214830105) (lf 2214830105)) (lf 1441185969645944864) (lf 140202699612319) (lf 3440955))) (node (node (node (lf 873787397950718084) (lf 3473785) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 129206375243971) (lf 1071985919098699946)) (node (node (lf 1187977) (lf 13422878792) (lf 1187977) (lf 1187977)) (lf 29140480991253) (lf 6107619411) (lf 141303956054201)) (node (node (lf 120409073885339) (lf 138549740404776) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 1558295504352788506) (lf 3260687)) (node (lf 15235113123) (lf 14161633475) (lf 811075) (lf 3342663))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 7315497029) (lf 1135037413930401964)) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (lf 12819161239) (lf 186922681647172) (lf 140754468700348)) (node (node (lf 10478020867438799962132) (lf 126456320278586) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100905971885) (lf 139103053766869) (lf 3490073)) (node (lf 810742502000967812) (lf 954875284410613892) (lf 892997) (lf 3539285))) (node (node (node (lf 1286289) (lf 12482723845) (lf 1286289) (lf 1286289)) (lf 7449468971) (lf 7449747535) (lf 16040911023)) (node (node (lf 117110136348821) (lf 14630920282) (lf 117110136348821) (lf 117110136348821)) (lf 66524279021593) (lf 1761367) (lf 140203706269886)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (lf 12819325103) (lf 6376054863) (lf 3457325)) (node (lf 8486285992611741450374) (lf 127008023044291) (lf 130857387475110) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (lf 58827831877675) (lf 972888033719779464) (lf 13355938164155175485482)) (node (node (lf 1695889) (lf 139271) (lf 1695889) (lf 1695889)) (lf 11879702701) (lf 5436448841) (lf 130857723101360)) (node (node (lf 1269787) (lf 16643981336) (lf 1269787) (lf 1269787)) (lf 104466222637226) (lf 136903762043081) (lf 3383707)) (node (node (lf 10805805200) (lf 138554169589866) (lf 10805805200) (lf 10805805200)) (lf 4765294659) (lf 1004422578034032798) (lf 3277117))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 1053944579064430763) (lf 129207314800843) (lf 7315742765)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 6107586579) (lf 16711876792)) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (lf 4094074909) (lf 122610379350171) (lf 3195157)) (node (lf 3020202019) (lf 46734143692867) (lf 6913024035) (lf 3260747))) (node (node (node (lf 79791760533807327459983364) (lf 1105925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 15906480331) (lf 61030076833839)) (node (node (lf 29138736029715) (lf 11275477032) (lf 29138736029715) (lf 29138736029715)) (lf 104465954029718) (lf 186922681532436) (lf 210015244632158)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 1135011022429913244) (lf 139103053717709) (lf 3244315)) (node (lf 10846892702916925472774) (lf 56630687899719) (lf 1603340847549022244) (lf 3473751))) (node (node (node (lf 1417349) (lf 14227767301) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 7449731143) (lf 131407411994799)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 1540278906820018198) (lf 17249050873)) (node (node (lf 10805829783) (lf 119861129461846) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 8523603999) (lf 3260721)) (node (lf 97318121824421) (lf 8486466154191170060422) (lf 843817) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 58829979623499) (lf 131407411962059)) (node (node (lf 1433759) (lf 1105944) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 14027448521) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 102265856147496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104466155389082) (lf 136354006221000) (lf 3195149)) (node (node (lf 3422904355) (lf 139654889193596) (lf 3422904355) (lf 3422904355)) (lf 6644392003) (lf 23623090256) (lf 3408193))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 1053962173263995074) (lf 8389500973)) (node (node (lf 5570207763) (lf 15436144742) (lf 5570207763) (lf 5570207763)) (lf 103366442524836) (lf 14295916691) (lf 25502392380)) (node (node (lf 981886983818403986) (lf 128654940913716) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810925) (lf 122610245066955) (lf 3326229)) (node (lf 3557105701) (lf 5704851525) (lf 15504007331) (lf 3211601))) (node (node (node (lf 237585) (lf 1089553) (lf 237585) (lf 237585)) (lf 15906218149) (lf 14832738501) (lf 69826438291503)) (node (node (lf 46731190542357) (lf 12483436602) (lf 46731190542357) (lf 46731190542357)) (lf 3825639449) (lf 121510599237781) (lf 1720444884026638398)) (node (node (lf 14832607389) (lf 126457259802696) (lf 14832607389) (lf 14832607389)) (lf 4228341807) (lf 1135028616763703452) (lf 3359011)) (node (lf 127004935774371) (lf 98531217785703672605851654) (lf 13208364209366475784230) (lf 3391835))) (node (node (node (lf 1679533) (lf 14630469637) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 14027448519) (lf 140203773452463)) (node (node (lf 10256777031044682629126) (lf 16912621692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33539064487979) (lf 119311441748119) (lf 3195139)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 4228358201) (lf 69825364451407) (lf 3375413)) (node (lf 101716705222821) (lf 5436416071) (lf 991305) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 12175328513094859710530) (lf 1071986469458690250)) (node (node (lf 139273) (lf 12080701492) (lf 139273) (lf 139273)) (lf 3959840787) (lf 5839167571) (lf 1859795)) (node (node (lf 102815008792731) (lf 119858042454056) (lf 102815008792731) (lf 102815008792731)) (lf 4094124061) (lf 50033349713947) (lf 3326221)) (node (lf 11476967587) (lf 15235326147) (lf 23622975520) (lf 3522881))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 7315267629) (lf 5167996997) (lf 139104127639757)) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 14698569923) (lf 141304224653501)) (node (node (lf 4093878299) (lf 109963645616186) (lf 4093878299) (lf 4093878299)) (lf 103916399665309) (lf 999920078253801626) (lf 3375385)) (node (lf 99517413499043) (lf 117111747289283) (lf 893027) (lf 3391829))) (node (node (node (lf 368669) (lf 11274616837) (lf 368669) (lf 368669)) (lf 3288719403) (lf 1695823) (lf 16040943823)) (node (node (lf 83418980732527781374738436) (lf 14228267092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279119897) (lf 990910679573217428) (lf 140203773386943)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (lf 8523341855) (lf 6376087639) (lf 3457321)) (node (lf 11745419427) (lf 127007486189767) (lf 130857387704518) (lf 3318163))) (node (node (node (lf 647185) (lf 15704342533) (lf 647185) (lf 647185)) (lf 16040583343) (lf 14966972619) (lf 16040960177)) (node (node (lf 14429708439) (lf 12080021528) (lf 14429708439) (lf 14429708439)) (lf 11584834534455804051498) (lf 122609976631447) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 136354072559706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094042145) (lf 122610245099727) (lf 3506485)) (node (lf 828759099802173604) (lf 119310502125765) (lf 1621361843396739112) (lf 3342697))))) (node (node (node (node (node (lf 286727) (lf 3539307) (lf 286727) (lf 286727)) (lf 1400875) (lf 119311039013061) (lf 13355938164705535475786)) (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719401) (lf 8781650092566125297862) (lf 17248919729)) (node (node (lf 10330428896601853558792) (lf 14630469656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105016045559979) (lf 999917328870719638) (lf 3482023)) (node (node (lf 270365) (lf 138553901154406) (lf 270365) (lf 270365)) (lf 1441185969377509408) (lf 140202699579599) (lf 3506491))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 129207314784459) (lf 1941613)) (node (node (lf 1319057) (lf 14227767303) (lf 1319057) (lf 1319057)) (lf 11363464596172608782372) (lf 5839151171) (lf 17181909208)) (node (node (lf 102815008776339) (lf 139649252048936) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 12765570287405265141786) (lf 3293455)) (node (lf 1017906985415508131) (lf 15235375299) (lf 811043) (lf 3162443))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 14027432139) (lf 1957999)) (node (node (lf 14161240211) (lf 196625) (lf 14161240211) (lf 14161240211)) (lf 12752191654) (lf 186922681647124) (lf 139104060407996)) (node (node (lf 10537361557) (lf 128655343566906) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 121510733455517) (lf 3522841)) (node (lf 810742502202318980) (lf 1630279) (lf 892965) (lf 3359063))) (node (node (node (lf 1417361) (lf 12483338298) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 5302214727) (lf 17114718415)) (node (node (lf 810733704834072708) (lf 15435874321) (lf 810733704834072708) (lf 810733704834072708)) (lf 12416622761) (lf 1540282755446358086) (lf 141304359002361)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (lf 12819325087) (lf 8523604055) (lf 3178801)) (node (lf 1384489) (lf 127008023109831) (lf 1071983720075411622) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (lf 58827831894059) (lf 972891882211819656) (lf 131407546245323)) (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 11879702697) (lf 12396576851988690042896) (lf 1153052362329948336)) (node (node (lf 50031738724379) (lf 16912449560) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637210) (lf 136903762026697) (lf 3178761)) (node (node (lf 1335331) (lf 139653681234026) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 1144036915530088606) (lf 3309887))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (lf 1053944578930204834) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 14430150867) (lf 2072701)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107765) (lf 121510733439179) (lf 3227925)) (node (lf 3557072931) (lf 46734412128323) (lf 7181459523) (lf 3342667))) (node (node (node (lf 79791760605864921497911300) (lf 1089543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 14027432133) (lf 69826438324303)) (node (node (lf 46730922074131) (lf 12080021521) (lf 46730922074131) (lf 46730922074131)) (lf 12752044182) (lf 119311307530437) (lf 210015244632126)) (node (node (lf 14832378013) (lf 116561655005256) (lf 14832378013) (lf 14832378013)) (lf 1135011022429847708) (lf 139103053717661) (lf 3277083)) (node (lf 10847144907794593103878) (lf 56630687883331) (lf 1892455) (lf 3490135))) (node (node (node (lf 1679493) (lf 14228168788) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 7449862223) (lf 140203773485263)) (node (node (lf 47830433718291) (lf 16643981329) (lf 47830433718291) (lf 47830433718291)) (lf 136351858458792) (lf 1540282755446259734) (lf 141304291885304)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 17114325167) (lf 52232909938767) (lf 3309873)) (node (lf 92919941079177) (lf 8486466157489704943750) (lf 8121016393) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 58829979639883) (lf 131407411962027)) (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 14027432137) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 109962437656616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 136354006204616) (lf 3244301)) (node (lf 6644129827) (lf 13356277955) (lf 23623090208) (lf 3440961))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 1053962173398212802) (lf 16980484331)) (node (node (lf 1812127763) (lf 15704342535) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 14698602707) (lf 208915598770236)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 122610245001371) (lf 3211543)) (node (lf 3557138469) (lf 5704884293) (lf 15772442819) (lf 3260753))) (node (node (node (lf 368657) (lf 1187973) (lf 368657) (lf 368657)) (lf 15906349229) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 46732801155093) (lf 13422362641) (lf 46732801155093) (lf 46732801155093)) (lf 8120639541) (lf 119311307415701) (lf 141304358887647)) (node (node (lf 8117414157133615939732) (lf 128656283091016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341791) (lf 1135028616763637916) (lf 3227943)) (node (lf 11745435815) (lf 118210990497987) (lf 131407143526599) (lf 3440987))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 10671546515) (lf 17046683665) (lf 10671546515) (lf 10671546515)) (lf 33539064487963) (lf 122610110881991) (lf 3219847)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 4228358177) (lf 69825364451359) (lf 3391797)) (node (lf 97318121808009) (lf 5436416069) (lf 991273) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 120410416455883) (lf 1071986469458690218)) (node (node (lf 270353) (lf 12482723847) (lf 270353) (lf 270353)) (lf 11289668610479358230546) (lf 6107603027) (lf 1851602)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 8389107771) (lf 1558297154224275530) (lf 3162383)) (node (lf 15235063971) (lf 13624729795) (lf 1859683) (lf 3547567))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 4094009381) (lf 7315497035) (lf 139104127639725)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 12819308711) (lf 14698569875) (lf 141304224522429)) (node (node (lf 2214830101) (lf 116560715481146) (lf 2214830101) (lf 2214830101)) (lf 139100906021045) (lf 990912328639266970) (lf 3408153)) (node (lf 99517413531813) (lf 117111747322053) (lf 811045) (lf 3424597))) (node (node (node (lf 630813) (lf 11275378728) (lf 630813) (lf 630813)) (lf 4228259887) (lf 5436465227) (lf 16040943791)) (node (node (lf 99516339626131) (lf 14362001425) (lf 99516339626131) (lf 99516339626131)) (lf 3825541145) (lf 972894631594852500) (lf 140754603065566)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 6376087631) (lf 3162411)) (node (lf 127005338427555) (lf 127008023060679) (lf 130857387704486) (lf 3375457))) (node (node (node (lf 385031) (lf 15704563818) (lf 385031) (lf 385031)) (lf 8781505959783715651750) (lf 16040714443) (lf 17248936145)) (node (node (lf 963857191810515078) (lf 12482723864) (lf 963857191810515078) (lf 963857191810515078)) (lf 11584834534455804051482) (lf 122609976533143) (lf 3326211)) (node (node (lf 2214846489) (lf 138553095848026) (lf 2214846489) (lf 2214846489)) (lf 11806195463340117327904) (lf 140202699612375) (lf 3522869)) (node (lf 792726454291169416) (lf 110514274869385) (lf 1925227) (lf 3359083))))) (node (node (node (node (node (lf 548871) (lf 3211631) (lf 548871) (lf 548871)) (lf 32438747504683) (lf 972891882211819716) (lf 13355938164705535475754)) (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 3288703017) (lf 1712209) (lf 140753462198480)) (node (node (lf 10330428900450345598984) (lf 15435874328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105016045559963) (lf 119311441764553) (lf 3514795)) (node (node (lf 270361) (lf 139653412798566) (lf 270361) (lf 270361)) (lf 1441184869865881632) (lf 140202699579551) (lf 3522875))) (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 120410416439491) (lf 8389501035)) (node (node (lf 1450129) (lf 14228185172) (lf 1450129) (lf 1450129)) (lf 11363464596172608782356) (lf 5839151123) (lf 17181909176)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 122610379350227) (lf 3326223)) (node (lf 1351717) (lf 8338874188302428700867) (lf 7181492323) (lf 3195211))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 13758980293) (lf 69826438324327)) (node (node (lf 945840594210685075) (lf 1187864) (lf 945840594210685075) (lf 945840594210685075)) (lf 12752191638) (lf 1531270608053633044) (lf 2089087)) (node (node (lf 12684861595) (lf 136351925076026) (lf 12684861595) (lf 12684861595)) (lf 851282596235411612) (lf 139103053766861) (lf 3162395)) (node (lf 1368103) (lf 47833655337027) (lf 565285) (lf 3408215))) (node (node (node (lf 1679505) (lf 13422362629) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 6375989323) (lf 17114718383)) (node (node (lf 954848892909928580) (lf 15436226662) (lf 954848892909928580) (lf 954848892909928580)) (lf 16711622837) (lf 12617996332616565440534) (lf 17249067261)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 17114325179) (lf 6376054815) (lf 3211569)) (node (lf 26940786647049) (lf 7896134315035445444742) (lf 991335) (lf 3539297)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 972891882211803272) (lf 130307900334283)) (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 11879686313) (lf 114912858317001) (lf 140753461969072)) (node (node (lf 50031738740763) (lf 17046683672) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844155546) (lf 119311374647496) (lf 3211529)) (node (node (lf 2885984291) (lf 138555109113976) (lf 2885984291) (lf 2885984291)) (lf 5033746499) (lf 1144036915530023070) (lf 3350935))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 103916265447573) (lf 14698586323) (lf 25502392428)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107757) (lf 121510733439131) (lf 3277077)) (node (lf 29140078370853) (lf 5704818755) (lf 15772475619) (lf 3408207))) (node (node (node (lf 756683911430455428) (lf 139269) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906250925) (lf 14832771277) (lf 69826438324271)) (node (node (lf 46732801122323) (lf 12080783412) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 119311307530389) (lf 210015244501054)) (node (node (lf 12684861589) (lf 117661166649416) (lf 12684861589) (lf 12684861589)) (lf 1135011022027194524) (lf 1135028616763703500) (lf 3391773)) (node (lf 96218610196643) (lf 56630687948871) (lf 7449927751) (lf 3539287))) (node (node (node (lf 1417373) (lf 14362001413) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 100949364644900102929465414) (lf 140203773485231)) (node (node (lf 47830836387863) (lf 16644186232) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 10671579287) (lf 128657222615126) (lf 10671579287) (lf 10671579287)) (lf 17114325151) (lf 69825364451415) (lf 3227955)) (node (lf 101716705222823) (lf 1646665) (lf 8121016361) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 58829979607107) (lf 131407411765419)) (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 941365585509941392) (lf 679987)) (node (node (lf 10404369013426501148690) (lf 116559507521576) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094124085) (lf 1794139) (lf 3260685)) (node (lf 87650737709102135901454371) (lf 13624713411) (lf 193520355377184) (lf 3473729))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1679437) (lf 15906726093)) (node (node (lf 3422740499) (lf 15704580202) (lf 3422740499) (lf 3422740499)) (lf 101167217803412) (lf 14430134467) (lf 208915598770236)) (node (node (lf 2214830107) (lf 138550545711156) (lf 2214830107) (lf 2214830107)) (lf 95509714816837451367415836) (lf 999920078253867210) (lf 3227927)) (node (lf 95119098552483) (lf 97926090784102505085681668) (lf 15772442787) (lf 3342673))) (node (node (node (lf 630801) (lf 196613) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 15906611405) (lf 16040943847)) (node (node (lf 46732801187861) (lf 13422960712) (lf 46732801187861) (lf 46732801187861)) (lf 31339638497305) (lf 121510330671253) (lf 141304358887615)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 1135028616360984732) (lf 3309863)) (node (lf 127005338443943) (lf 127007083520195) (lf 131407143526567) (lf 3490139))) (node (node (node (lf 253969) (lf 15435874309) (lf 253969) (lf 253969)) (lf 12819226791) (lf 16040730831) (lf 17248936173)) (node (node (lf 118208171532435) (lf 17046839422) (lf 118208171532435) (lf 118208171532435)) (lf 34638576115739) (lf 122610110881943) (lf 3227907)) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (lf 4228325409) (lf 69825364418639) (lf 3424565)) (node (lf 101716705222793) (lf 5436416009) (lf 598057) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 401425) (lf 12483354682) (lf 401425) (lf 401425)) (lf 1482805) (lf 5704933443) (lf 2039929)) (node (node (lf 102814874558611) (lf 128654135607336) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 1558297154224275482) (lf 3211535)) (node (lf 11476983971) (lf 14161600707) (lf 843875) (lf 3178821))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 7315365933) (lf 5436448837) (lf 16980484301)) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (lf 12819308695) (lf 8043744303020015894674) (lf 140754468831452)) (node (node (lf 4093911069) (lf 117660227125306) (lf 4093911069) (lf 4093911069)) (lf 139100906021037) (lf 999919527894007962) (lf 3424537)) (node (lf 774711505958748292) (lf 918844288368394372) (lf 7315677253) (lf 3473749))) (node (node (node (lf 630829) (lf 12080021509) (lf 630829) (lf 630829)) (lf 7449485359) (lf 5436465223) (lf 17114718439)) (node (node (lf 117108525670547) (lf 14362484822) (lf 117108525670547) (lf 117108525670547)) (lf 8120639529) (lf 990909030104334484) (lf 140754603065534)) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 8523604059) (lf 3195179)) (node (lf 15503515811) (lf 118211393151171) (lf 1071983720075411622) (lf 3408225))) (node (node (node (lf 647175) (lf 16643981317) (lf 647175) (lf 647175)) (lf 1450033) (lf 14966972615) (lf 17248936113)) (node (node (lf 18143619768341) (lf 13422362648) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455803985946) (lf 999917878962176198) (lf 3350935)) (node (node (lf 270367) (lf 139652607492186) (lf 270367) (lf 270367)) (lf 1441185969646010416) (lf 122610245099679) (lf 3359035)) (node (lf 828755251310133384) (lf 119311039013063) (lf 61030211084363) (lf 3391851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26561ee81d90bc1 0x8a4cbc1d30bc1 0x186a4ccc4b70972 0x20ca4cdc39b072e) (w 0x1c7c042499d8e06 0x1bcc415871e933f 0x13fa4d0c00f010a 0xcb435849a387ba)) (q (w 0x10ac2c08536934b 0x18f431d8074934f 0x26a641487b08c77 0x26a438e49ab8f4a) (w 0x26b637286dc9353 0x1c424d7c64100e9 0x26c603086ef1052 0x1bbc00749b3801e))) (q (q (w 0x18437a87128ddf 0x1afa4dac71f0e27 0x1b9c36049b78dce 0x95422580749373) (w 0x18ea4ddc61d0c46 0x151c03a49bd8682 0x12f425d8022937f 0x3c0da89b09383)) (q (w 0x270e38587b89363 0x1b7a4e2c6f3001d 0x16bc34e49c78cb2 0x272e22b861a9393) (w 0x1fba4e6c9c30f89 0xf1424249cf8e0a 0x274e095853893a3 0x1b7a4eac1530619)))) (q (q (q (w 0x12cc34e49d78dce 0xdac2c386e293b3 0x277606484c493b7 0x20723fbc80d0fed) (w 0x199436e49df9062 0x1b824f1c6e713c3 0x112c35f49e58dce 0x27a62d0860a93cf)) (q (w 0x1b724f5c5b30045 0x9ec04c49ed8dd2 0x1ff641e87fc93df 0x269430289f1905a) (w 0x18124f9c5a10c4e 0x188a4fac5a10c4e 0x89431149f78cae 0x27be24089ee93f3))) (q (q (w 0x27ee3d288290f3d 0x14024fec25b0421 0x3a4ffc4ad0a12 0x280637a86f30b46) (w 0xa924f3c44913cd 0xb22501c2930646 0x277c3ba4a0585ce 0x281e32f868e93bf)) (q (w 0x282625685070a05 0x1392505c49d098d 0x15b6251856d079e 0x1c843d0c8190f41) (w 0x1f244108840941b 0x284627286d3141f 0xaa2509c3dd1411 0xa4c50ac02b0052))))) (q (q (q (q (w 0x1dfe385877e942f 0x14123aac8190ea9 0x20f441d4a198afa 0x1de250ec81b1437) (w 0xbac3554a1f939e 0x288e41887ba9443 0x1f04512c7e50ef5 0x1f02514c2a9144f)) (q (w 0xb941644a2b8e0e 0x28be50e86a0945b 0x1c04518c81d0d41 0x21da51ac7bb1467) (w 0x1c243be4a378bce 0x28e6216853e8efb 0x1a82519ca330ee9 0x157c3674a3b9036))) (q (q (w 0x28fe28586a4947b 0x14243524a418dd2 0xb40148a0a9487 0x291e17386aa948b) (w 0x1aca524c5090d55 0x20ba525c701105e 0x293e40e8a4d9062 0x1362528c65f0dbd)) (q (w 0x10ac29f4a538776 0x20f44074a558af6 0x1d6a52bc6990ee6 0xc743594a598e0a) (w 0x297617382c694b7 0x1a9a52fc49b098d 0xa452f4a6185ce 0xcf41864a63805a)))) (q (q (q (w 0x1c2c41d86ce94cb 0x139423586ca94cf 0x1a8450e86ce94d3 0x29ae5338772943b) (w 0x1d22536c50d0d55 0x45438f8a6f9056 0xc344314a71810a 0x29d618a831d14e7)) (q (w 0x1b3253bc4cb10d5 0x1e5253cc6cf08da 0x1d1a53dc81f1042 0x1c0c40f47479052) (w 0x29fe32385d294fb 0x1d0a540c5091441 0x2a164128a838fca 0x1faa543c6a10212))) (q (q (w 0x20c43ba4a899062 0x118e23186ca9517 0x1e4a546c5690b32 0xb9c3544a8f9516) (w 0x221c2af85949523 0xe0418e88830dca 0x1424505886a9527 0x285c42f8a931522)) (q (w 0x1dd43dd87950fc2 0x1cf439f87010e06 0xb401480270212 0x270e4e1883a8eeb) (w 0x21ac2af86cf0996 0x282e01680291502 0x1f043598707106d 0xc7443584cb1523)))))) (q (q (q (q (q (w 0x1b9436c888313fe 0x216c52e8a0b110e 0xa416982dd10be 0x1f82505c775005a) (w 0x1ef42cd8a938e06 0x2a5e16786a6952b 0x2a5a54cc2770131 0x61c07587751416)) (q (w 0x1d2408a811310de 0x212407987350dea 0x21fc02c81610002 0x282e545873c8eeb) (w 0xa40138109055a 0x286c3ee4a9b8056 0x2a6a54fc6cb153b 0xbc452e885f05a6))) (q (q (w 0x3ac43f877506a2 0x1bd43a48113030e 0x442480f30e6a 0x28b23bac05902c2) (w 0x9c5434aa183b2 0x76451b4a878052 0xb6c42d885f145a 0x176a543ca8705c6)) (q (w 0x3ac5434aa387ba 0x1b723bac775030e 0xf645044aa58ce2 0x15bc12f8a70954f) (w 0x212436786cd0aee 0x2aa602c884f0002 0x29d418e836710c5 0x2aa444386e51106)))) (q (q (q (w 0x29d60858381070a 0xc32555c5650d9d 0x298442f4aad86ce 0xc545568863062e) (w 0x7642ee4aaf8216 0x21ec42d85af1563 0x194c32781e910ee 0x1bd438f808504ca)) (q (w 0x15bc32281150e92 0x1b3c55486cd0aee 0xac01380011092 0x1c2c41d8059109e) (w 0x1d04382875b0e76 0x601380290212 0x2a6c0008aaf110d 0x1e5453a8a6110be))) (q (q (w 0x1cfc38587031076 0xa401381090e76 0x16637588828003 0x1c2c3ee85650b29) (w 0x61c3ba8aab1076 0x1c7e4ce87bc84cb 0x2a5a3a0ca9114c5 0x413288870dd2)) (q (w 0x63ba818702c2 0x2a6c18a82f114e5 0x9961a8810b05a6 0x217a178c99d0eed) (w 0x41a88a5d04ca 0x26ba000c18701d6 0x2a1c43f42658c7e 0x60c380eb0002))))) (q (q (q (q (w 0x1aaa3a4c2f10d65 0xcb402c475b85d2 0x213e32886ca8eeb 0x4224d7c12b0625) (w 0x15642ca4a73830e 0x29d44ff8a7694eb 0x1c0438187bb0fc2 0x61c084873d0e7e)) (q (w 0x3ac0168029004e 0xe541f44a7590de 0x11fc0bc809894ef 0x7444cc85030a02) (w 0x216c52e8a0503aa 0x9416982dd10be 0xaca428c8511096 0xc54312868b03d6))) (q (q (w 0x1acc3578645090e 0x1f7c41986cd0b36 0x1c2c38087031076 0x132c3dc87bb0f7a) (w 0xb401486eb1106 0x1eec41887de9333 0x2a4654a84ca950f 0x217c42d89991409)) (q (w 0x221c16782d305ba 0x2144284886b0dd2 0x26661a88a5c90a3 0x2a5c169885110be) (w 0x21bc0758a750202 0x217c3ba8a9a90a3 0x218a3bac187148e 0x1b941b38883063a)))) (q (q (q (w 0xd441c08aab110e 0x1cec385883b058e 0x42439f87030f2a 0x1a8c0c380270052) (w 0xcb454d47758eea 0x128c2ad851e94eb 0x21ac2a18873152b 0xc5444186c30996)) (q (w 0x298442f8a9b14ea 0x1c2c38087d10f76 0x9c084873b0e7a 0x1dd40c3802d0052) (w 0x6428800101d6 0x217a3bac2cf0d55 0x17a44334a7585a6 0x298c54dc86b0a1a))) (q (q (w 0x2aac41d870b0f72 0x2aa61a88367110e 0x218c18e87411535 0x76443b80591552) (w 0x297450282dd10b6 0xbf202cca750eea 0xd4455547418646 0x402c8a968eeb)) (q (w 0x1c9a000c85101d6 0x29ca02cc0850dfe 0x1a8441287070e86 0x132a37fc029004e) (w 0x118a393c02d0052 0xb8437f446388c2 0x1f12000c00110fe 0x273427246ff907a))))))) (q (q (q (q (q (q (w 0x29d641087c890a3 0x2aac54dca0f09c9 0x1aca554c3cb0aca 0x20ec5554aaf865a) (w 0x19644f64ab38e16 0x2ade50d882c956b 0x1f142724ab98d5e 0x16bc2ed4abb8e16)) (q (w 0x2afe0008856957b 0xb22560c65f0bb9 0x19842ed4ac383be 0x2b1e0e882c8958b) (w 0x176a564c2d50d41 0x124c3474acb87b6 0x11c43474acd8cca 0x15244df4acf88fa))) (q (q (w 0x2b462af897a937f 0x2b4e2f485eb1229 0x2b4c4a985f71239 0x25d4284896895ab) (w 0x2b66024810895af 0x17dc4344adb85ae 0x2b7e2fb88d695bb 0x19c05486430d21)) (q (w 0x198c3474ae180ca 0x2b9622983c295c7 0x198c33080fb0131 0x12dc1f185db0a0a) (w 0x2b161f28ac495cf 0x1772574c9e7085d 0x2bb63318aeb83ba 0x2622577c1d90401)))) (q (q (q (w 0x167c2d089830cae 0x1b042a6826495e3 0x12bc29c4af38d86 0x66416082b695eb) (w 0xd2c037834895ef 0xe5c22383c28693 0x1e9641487a48697 0x44420b84131365)) (q (w 0x83c28f851d021a 0x1f6c4054af98416 0x2bee04286550e4a 0x235a52ac4b514a9) (w 0x3541534afd8812 0x2c060538ae095ff 0x1392581c6270d5d 0x1bc43774b058796))) (q (q (w 0xf141d484088ddf 0x2c1e1a8830a8de3 0x235a584c53711c5 0x3542624b0b8be6) (w 0x1a82587c49b161b 0x157c5844b1185b6 0x18943484b098ab2 0x182589c0a9014e)) (q (w 0x76416647118e22 0x29c3738a06962b 0xc5c1524b178152 0x2c6e16a8b198526) (w 0x166258ec5e711cd 0x35452f4b1f830e 0x233c46d88df118e 0x235c175850d0a16))))) (q (q (q (q (w 0x17a42e3820311de 0x69c05380a30bce 0x2c8606882a694bf 0x1062591c6271349) (w 0x10f63058607087a 0x1a2a52fc7bb14bd 0x197c58b8b258c86 0x2a4053806700ca)) (q (w 0x26d64da8084964f 0xebc4e24b29830a 0x61c1c346f58dea 0x2cae1ee8408938b) (w 0x1bca596c0a90146 0x7640fe46f39056 0x239c0d380a70146 0x10242874a5f94be))) (q (q (w 0x235c1d988da965f 0x1a42598c50b0a12 0x189c3584b338dd6 0x2cde06482b6966b) (w 0x1a9a59cc49b098e 0x143456f4b3b8dd6 0x2b7a59ccb3911b6 0xb9c59c88df0a16)) (q (w 0x233c3dd81a70b8e 0x171e52f88cb0366 0x171c59cc5f511dd 0x1bba2e3ca5f1196) (w 0xb3c3504a5f894a 0x17d44658203167b 0x20740d380a70146 0x80a59fc5c70e02)))) (q (q (q (w 0x2d0605380a305d2 0x1fb25a1c2e70565 0x28c101499d933a 0xba44654b45814e) (w 0x40a5a4c1b3168f 0xb9c4674b4b830e 0x2cfe59f88ef1692 0x4225a4c1a7056d)) (q (w 0x2d360c3804905ba 0xb7408481e706f9 0xdf637286a683cf 0x79a35ac71f0d69) (w 0x3ac1638351030e 0xc5446382dd1696 0x233c15b82b30192 0x2cfc5a288cb0366))) (q (q (w 0x171c380873d0f26 0x1ad426241e7834e 0x159436546b58936 0x2c9c32288f7167f) (w 0x17a4473868b168b 0x2cd4416870b1076 0x1ad446d850d11ae 0x19447986430c4e)) (q (w 0x23ac05480a700ce 0xabc35346b58192 0x2d3e46b850d01d2 0x17a44738b450d1d) (w 0x233a5a2c0a9014e 0x32416782af055a 0x2d145a74b51862a 0x1a9a5a2c06310aa)))))) (q (q (q (q (q (w 0x20ec385877316a2 0x1ad437581e7168a 0x1c243cd46b5862a 0x1e6e42383810e13) (w 0x23ca5a2c5b90d39 0x29c31286271666 0x2d3e4758b338152 0x1fbc38287bf0995)) (q (w 0x236c5a78b518b96 0x1ad446f85091662 0x3240f388eb0b42 0x17d410188ca8d6b) (w 0xac415780a70146 0xb6c51982ac969f 0x3240f38b4f119e 0x1ad635a88ef062a))) (q (q (w 0x2f45a7c4310a7d 0x144425a8559003e 0x134c2a8859501ce 0x207c38187e10d8a) (w 0x23bc17081870d42 0x189c4798b130dd6 0x19c03188550c4a 0x1c0e35a88eb0116)) (q (w 0x134c26784310a6d 0x1024288859107ae 0xea447388d7165a 0x19c2e585e70be6) (w 0x2a4051808b010e 0x1c0c0f388eb0b42 0xb8435044cf8d3e 0x1fac380881d1627)))) (q (q (q (w 0x1bac47744cf899e 0x2c5446547eb899e 0x191c2fa80eb11ce 0x1b3c365810306a2) (w 0x1c2c383883b0e86 0x61c350881b104a 0x1c1e37588ef05c2 0x1c1a3a1c4d30aa1)) (q (w 0x23ac3f588e30abe 0x2d42383c8f70192 0x164426788ef1662 0x2fc05e84310a7e) (w 0x134c46d80e7003e 0x19c03188550d86 0x1c1c064808b010e 0x16840f386b50e06))) (q (q (w 0x18c3a144cf91d6 0x17dc57e474380ce 0x17823f5c0a90146 0x77c2f24afd83be) (w 0x133c3a186c2965b 0x1b2a267c7070d6a 0x2c9c2dc47078c8a 0x7400f80bf0d3a)) (q (w 0x215436184d301ce 0x1b9c35a84cf00c6 0xb3c57744cf899e 0x1aba35ac0a70146) (w 0x20743a1c701105e 0x239c35a8b538d42 0x23cc2fa85e71196 0x5f60be859896ab))))) (q (q (q (q (w 0x1c2c5abc7dd0b29 0x1b2c5adc83b16b3 0x2d4446d4b5d8aca 0x13125a8c5091662) (w 0x61c5ae4b5f8936 0x1a2c374864511ee 0x2d4446f80a9014e 0x2d4647585a103ce)) (q (w 0x1a425aec2eb0d4d 0x190c5aa88ef16a2 0x19c0328703099e 0x231c06480a9014e) (w 0x1c0e17482c8899f 0x2d4605380a315dd 0x14da5aac3510d9d 0xba45a84b618a86))) (q (q (w 0x17dc47388cb16a3 0x4b25b1c8d70bd2 0x2d7c46d4b65897a 0x1bc42e54b678a1a) (w 0x1c143e287ef09ca 0x2d9c3dc87bf0e16 0x168405480a31666 0x236c24d81e711d6)) (q (w 0x2d8c47b85650a1a 0x239c2f58b468e0b 0x1ba459386a70fdf 0x126c26147058e0a) (w 0x2d9e322868a968f 0x19437586cb0c86 0x2da605480a700ce 0x1a325b5c3b30985)))) (q (q (q (w 0x2a405386590c6a 0x2dbe2068b0a96db 0x15425b8c6ff1035 0x149e03380630a4e) (w 0x16525b9c40f11ad 0x2dde3ef8b75830e 0x2d7c3ddc7bb0e02 0x6cc1544b7981aa)) (q (w 0x1f165ac87c496f7 0x2d7a5acc1b30559 0xc54359485190a2 0x1654549881e96fb) (w 0xb840c386a11527 0x2c725c0c8c716ff 0xb844634b838cbe 0x21542d889ea970b))) (q (q (w 0x1bc426149eb911e 0x35446746f189ca 0x2db41758705118e 0x1b942f586a71196) (w 0xfb41e184088e0b 0x22c447806710aa 0x10225b6c0a90146 0x28c5b683a10736)) (q (w 0x27342614b878152 0x126c1e583b309ca 0x27345c388d6939b 0x1f1c4188810970f) (w 0x2e2e4e48b269713 0x2e3600e801f0b71 0x236c46f8559170d 0x149c34e8b8b11ce)))))))) (q (q (q (q (q (q (q (w 0x149e04580870b22 0x2e1e03380630aad 0x13125c5c5af0c35 0x28ac2614a35946a) (w 0x20843fa4b8f908a 0x2e4606a82a88feb 0x10325c9c50b0d55 0x28c5cac3dd0a16)) (q (w 0x28340424b978152 0x239c57788ca941b 0x1a8416785e70bea 0x172a5ccc0a70146) (w 0x2ccc35285c71662 0x2e6447786eb0b42 0x1c2c38087e91036 0x1a3a2e3c83b107e))) (q (q (w 0x2cc605480a70dd6 0x29c34786b90d15 0x1b2c3228b998152 0x23ac47b85c71737) (w 0x2e7618688d28b8f 0x1bac5cfc5e711dd 0x2e6432b869111ce 0x2e8631a80a9014e)) (q (w 0x2e1c29385590b8e 0x171c2be85508b8f 0x149e03380630a4e 0x149a2e3cb8d0d39) (w 0x15f42aa86e71486 0x2c725d1c06300ce 0x2e8c4778ba5962e 0x18c033857d0aaa)))) (q (q (q (w 0x2e9e1ba85949747 0x1b7a5d4c0e10571 0x6cc1524bab86a2 0x21c2a1858e975b) (w 0x1f7a5d7c5270116 0x2ece3598bb1949a 0x2ede1968bb58b2a 0x14ac1864bb9830e)) (q (w 0xd441ab88d30b1e 0x20b4385883b0d9e 0xd3c467832d0d66 0x21c032806305ce) (w 0x2ebc47985590116 0x14243558ba311ee 0x17cc5b948d38a4e 0x1a325b9c0a90146))) (q (q (w 0x1abc32286250dda 0x1c0441d882f0d96 0x29c40d881d0e16 0x234c47b85590152) (w 0x1c065d18baf11e6 0x1abc385cab70d95 0x1a84477483b8c8a 0x1aca380c70111a6)) (q (w 0x2e143804ba3956e 0x232a380c8d311de 0x21c2c848d38bea 0x162a5d7c7010116) (w 0x149c04580870a86 0x196458045278e02 0x1c0605480a70d1e 0x2b82293cbaf0a4e))))) (q (q (q (q (w 0x2e044774bbb8cb2 0x2ebc2ac85270dd2 0x2e0619186b28a4f 0x181a5d7c6250d15) (w 0x4ac5a749f193e2 0xf7458e4bbd803e 0x2f0625689a2977f 0x232a5e1c7e50fc5)) (q (w 0x2e6a171c2e30d6a 0x1f8c3f288450abe 0x1ad6463855f16ea 0x1ad447b8b831731) (w 0x2e0e2f488e68d6b 0x235c37286dd0cbe 0x17dc4654b9b8a1a 0x23da5e3cb51178b))) (q (q (w 0x1f944228b990e0e 0x239c1e584e50f9a 0x128c2ad8b9b178e 0x143428488d711be) (w 0x155429386b511de 0x238c03180670aa2 0x1c1e39080848d6b 0x1c8618b8293054d)) (q (w 0x12fe00e8021097d 0x20c4102878105f5 0x2f1e1ab86cc9737 0x1f063e08a25054d) (w 0x2e72512c4ad09fd 0x17725cec35106ae 0x195c4754bc983a6 0x29c31286270d16)))) (q (q (q (w 0x19c2aa4bcb8152 0x2f3e3758bcd80c6 0x22c31a86751731 0x2a405386910112) (w 0x1ad45e786a497a3 0x1a3431a88ea979f 0x2a405386450c8e 0x103c1dc83ec97a7)) (q (w 0x28c447808b081a 0x2c744774bd58152 0x2dba5eccbcf17af 0x20843e484e5078a) (w 0x191447b86cb1082 0x2a40518b99162e 0x156c2518bd90d6a 0x2f3c4778bcd11c6))) (q (q (w 0x2dbe32f86dc962f 0xefc5b94bcd8dce 0x237c51283e307ba 0x21540338bd9162e) (w 0x2f3c47786b50a4e 0x1ad603180670aa2 0xc4a58bc3b30995 0x3045a74bcf8c32)) (q (w 0x27ac34e4bd9803e 0x1ad425a8b1d17b7 0x2f6a5eec8df01f2 0x17545cc4bdb896a) (w 0x2c745f0c69d17bf 0x12d42938bdd0a0a 0x2f825eec6b511be 0x1aba5f0c6b5096a)))))) (q (q (q (q (q (w 0x2074418882f1796 0x2f8e35088f3163a 0x2f8a5e0c5071781 0x1aaa5c2cbdd170a) (w 0x3e42848bdb0fde 0x18c033855713fe 0x2e1447786b50a4e 0x1a9447747ef91be)) (q (w 0x23bc3f786eb170a 0x208439f4bdb970a 0x2f7637286a48e7f 0x1a725f0cbe107d1) (w 0x1ad446f8be3896a 0x2f941d08be097cb 0x142c3f7888f0116 0x237c5c288ef17b6))) (q (q (w 0x27ac2d78bd88fdf 0x235a5ecc08b00ce 0x2f6c2858be18bd2 0x1fbc2828bd911ce) (w 0x237c25a8b8511de 0x12d434e85270d6a 0x2a6a3f7c6b511be 0x1b2a5c2c6cb078a)) (q (w 0x2f663e687e5108a 0x2e64322849b1709 0x1fbc2b2854311b6 0x265c4654b858d6a) (w 0x27041e18b850fd6 0x2c9c47b869d0976 0x215444780670a86 0x20843f649c18d6a)))) (q (q (q (w 0x27064e08b008fdb 0x1f8c3f2884516d1 0x23dc2b281870b2a 0x27045b4c8c70dd2) (w 0x80446549c18fde 0x1a2c35185f70bae 0x28c28688d715c2 0x19432180a9014e)) (q (w 0x2704031855700ce 0x2f7c5974ae180ce 0x16c457085430786 0x28c42a80671382) (w 0x1fbc27186b50152 0x2b8637586a49383 0x27043f78b690d49 0x2cbe41087bc9383))) (q (q (w 0x1a725b4c6570bb5 0x19c2ab8b85895e 0x27042d786b500c6 0x235a4e0c9c11742) (w 0x138c47385e917aa 0x190c33a868a9743 0x27045d087ee97b7 0x2eec4f64ba1970e)) (q (w 0x233a5ddc0a70dd2 0x2abc55580eb1332 0x1f24417884509da 0x1f8c41088310fca) (w 0x61c2ca87e10fbe 0x23cc5dd88f70aca 0x143446388d70796 0x270447385271742))))) (q (q (q (q (w 0x2b843f1cb870fde 0x1bac4e08bd09333 0x1c144cc4b878fc6 0x270447387ef170e) (w 0x1ad43f1854311b6 0x266607f8b5e8fc7 0xa924e0c3670599 0x202439c4b878526)) (q (w 0x2e8604280f10e46 0x1bc25ddc7e3173d 0x210441087bd0f92 0x23dc32285650d96) (w 0x17cc46b8bcd1732 0x236c24d8bbb11ce 0x149c05480a30a86 0x1f8c47787ef0d6a))) (q (q (w 0xc401a84de8d6b 0x1a645c484e48de3 0xc40a782648f7b 0x25ec28689508f93) (w 0x2e261cb84308fdf 0x1a9a5ccc5e912ed 0x20a438e4bbb85d2 0x2f460a3853c8e3b)) (q (w 0x2f7e2cf85a11301 0x14e429d83a30861 0x2f9e2f4894c97cb 0x5d42824be98a16) (w 0x2fb645d809897d7 0x2fbe1b785870dc1 0x2fc6256850909b5 0x2daa5f9c24d068d)))) (q (q (q (w 0x24ec4a08b6b893a 0xd426e4bf5927a 0x1ba43524bf78062 0x1a9c15e85e297f3) (w 0x197c5e686df09ea 0x2f743748a3f15aa 0x1b7a5eec6e91776 0x2ff63338bfb86d2)) (q (w 0x2b5254cc0451531 0x28fc56a4bff85d6 0x204640886989803 0x2512228c451092d) (w 0x53c0734c03863a 0xdc2602c2b70566 0x1cc1a34c0782f2 0x117c2724c0980e2))) (q (q (w 0x1d2605c5630b32 0x27ba606c54d0a96 0x12043454c0f86ca 0x2bf2608c3e708e6) (w 0x15e43674afd8b66 0x305609f85949827 0x305e41987e10d66 0x30660ba817913fd)) (q (w 0x9540a389e700e9 0x1b0c57a8c1b8a6e 0xb3260ec4af0a86 0x7641624c1f83be) (w 0x308e06285c69843 0xc4c18581471375 0x309e2f38960984b 0x207c41088410d95))))))) (q (q (q (q (q (q (w 0x30a62498408903f 0x2532615c4a312bd 0x10a41d34c2d8bda 0x30c61028312985f) (w 0x1b8a542ca85020d 0x26a40424c338afa 0x191c36549a9891a 0x20c441786b0986b)) (q (w 0x30de0cf830a905f 0xc2a61cc19b0385 0x88c1854c3b862a 0x1bce379800e987b) (w 0x139261fca4d0f8d 0x310e2b78c418946 0x1c6603087db0e31 0x31160688335054d))) (q (q (w 0x1aca623c56b0d9d 0x9241144c49866a 0x1c7638e80849897 0x1d2626c21d0615) (w 0xc32627c6370c72 0x20bc40e4c5182e6 0x1ffe41887fe905f 0x1dda629c56f12bd)) (q (w 0x28bc59f47779042 0x315e53e86a098ab 0x200a417c82f0d41 0x16bc2f24803901a) (w 0x1a2423b869098b3 0x120c23a868e88ef 0x3176215861a98b7 0xd3a62fc3e50bc9)))) (q (q (q (w 0x54c2ab8c6180e6 0x61c169838098c7 0xd2e01a834a98cb 0x7025c4c4471711) (w 0xcc0df41c18066 0x70e01981c2837f 0xf0a1dfc035077d 0x1140f143c3806a)) (q (w 0x71601981c483c7 0x3f2074c03101d1 0x11c4f740fd8086 0x27f611889fc93df) (w 0x62a028c04100a1 0x104027418b814a 0x2960528188809f 0x39a0c4c0a70521))) (q (q (w 0xc407240e78062 0xa46054849681cb 0xfa21e0c0350781 0x11c1f543e9808e) (w 0xf9e02383e687d7 0x2b921f6c04707d9 0x11c53b4497806a 0x1146054845094ef)) (q (w 0x362572c2451871 0x9c02640d98052 0x1236050848c809b 0x265a025c0270095) (w 0xb41db49978b66 0xf4e01f83d2876f 0x7321e8c03f07a1 0xf40e541cd807a))))) (q (q (q (q (w 0x3c601d80f08397 0x36a079c03b01e5 0x27c14440db8052 0x27de2d789f68513) (w 0x303a576c5b315d9 0x169c53f4c0f808e 0x2f562868bd494ff 0x30425dec4bd1779)) (q (w 0x6c5734c11808e 0x27e62db89f895cf 0x3a37bc6f7001d 0x1bec00746f98df2) (w 0x3e37e800e8df7 0x18237ec71700c1 0x1c6c03047158e2a 0x1c5e391808480c3))) (q (q (w 0x50a042c7250109 0x1d3c0a1471b8ea2 0x65e3a981968287 0xa72120c7630481) (w 0x1dc414e47238ede 0x11be3d7846e853b 0x1a62392c80f0d31 0x205434c474f9026)) (q (w 0x1a6640b86988ea3 0x1f32120c80d0481 0x1f943eb47538fca 0x1d163ce87448ec7) (w 0x1c6a3b7c79d0f0d 0x20f43e8471b8f3a 0x65e41e81968ee3 0x1e02392c83d0e49)))) (q (q (q (w 0x20c43e947819062 0x50e41881428f0f 0x1d3a3cec8311021 0x20a43ae474f9042) (w 0x1cae415872a8ebb 0x1e9a3afc82b0ebd 0x206439647a79056 0x1cde40c87368e5b)) (q (w 0x1c8a37bc8190ded 0x20243b547239032 0x1eae40487aa8ed7 0x1be23d7c8090f69) (w 0x202437e46f99012 0x1c5e40487168dfb 0x1bea398c7db0e61 0x1f6c04246fb8fb6))) (q (q (w 0x1cce3c78732810b 0x182007c78f001d 0x10c01140618f1e 0x24604880228087) (w 0x8a3c7c84b0045 0x1040114037806e 0x11602280228083 0x8a023c0470045)) (q (w 0x23c011408d811a 0x1ed64468022811f 0x8a3e6c88f0045 0x227c01147d1915e) (w 0x1f5e44b80228fa7 0x8a3edc8b30045 0x226c01147e59126 0x203645180229013)))))) (q (q (q (q (q (w 0x8a407c8b70045 0x22ec01148119186 0x205645f80229027 0x8a40bc8a70045) (w 0x5c04c40239156 0x6600c8098802f 0x13200dc01b0131 0xe4025404d8072)) (q (w 0x13604d804c8097 0x142025c09b0095 0xbc0274051805e 0x2660198ae4809f) (w 0xda3c7c0250f1d 0xbc0204037909a 0x1ed642987b48083 0x1f423e6c8550f99))) (q (q (w 0x21943e947d190ea 0x1f5e42e87d68fa7 0x1f923edc8790fb5 0x218440447e590b2) (w 0x2036434880c9013 0x2042407c87d101d 0x220440948119112 0x205644288149027)) (q (w 0x8a40bc86d102d 0x16c4573402390e2 0x61c16e83869033 0x186c12486229043) (w 0x20ae21683a69053 0x20c614982d11759 0xad441ec251037d 0x2156070884b856e)))) (q (q (q (w 0x14a42a2882900e9 0x21a60d98a0290cb 0x21d602380450bc9 0x187242ac01d10a9) (w 0x3e4163487d8486 0x149c2a088649103 0x13740a884d88a4f 0x21942aa84d890cb)) (q (w 0x22365ba88fc910b 0x223e34e819d0565 0x3f2449c5b10bb5 0x16d434e489782ee) (w 0x2342c8489b8962 0x2542c4489f8122 0x16dc34e45898b1a 0xcc01882b68b1b))) (q (q (w 0x229e04985909147 0x4b2455c31d1669 0x189c4c648af82e6 0x22de1ab86ce9167) (w 0x140a45dc47f07d9 0xe9a45fc0470086 0x186a461c47f08f6 0x313c30e4ae5989e)) (q (w 0x7742f24ae7844a 0x9d413c81a4975b 0x319e2fa89249873 0x25b2634c4050d15) (w 0x8946124c6b8bce 0x22fc1d08502984b 0x11d423f840c98db 0x16142c3801a98df))))) (q (q (q (q (w 0x31ce10b861e98e3 0x31d64ba855b12fd 0x31d42af856512d5 0x20c618b883098eb) (w 0x1a8440d8a1b116d 0xb7c16a891098ef 0x13a263bcc7718f3 0x16944d04c7b8946)) (q (w 0x31fe537899e98fb 0x20c2640c5f51225 0x26ca535c35714d6 0x319c4c84c83863e) (w 0x2dee06a8b7a990b 0x32046428c7518ed 0x251c535893498ef 0x31d46428c771242))) (q (q (w 0x25bc334896c98ef 0x167c2d0855b190f 0x257c2ad895c9913 0x24bc2ad892c9917) (w 0x323e2fa891a991b 0x1ea2648c5f51231 0x2442649c41b0dee 0x1b8463b4c958bea)) (q (w 0x325e2f5898298ef 0x1c4464cc3b50985 0x35c067831f0dde 0xaa45c385a30b4a) (w 0xa4c5118a8b0f3a 0x25fc535891a9937 0x2a5c64d4c9d98ea 0x22a446e886f193f)))) (q (q (q (w 0x328e53589749943 0x1e8e1e9800f0f45 0x20c2652c03f08ca 0x1df44184ca79516) (w 0x127414986998d32 0xecc06787a29953 0x167c01f84c316be 0x320a3d1c5a50b46)) (q (w 0x2e1c08681110872 0x1dc43be851f0a3a 0x16943d187b90f86 0x6cc24e8ca90b46) (w 0xb44050845f007e 0x13942748593157e 0x127465387c70fbe 0x328e63a8ca31907))) (q (q (w 0x22da654c79d107d 0x170464f4cab907e 0x32ac511879d0986 0x2494464885b112a) (w 0x31d464e849d1946 0x17dc65245c18526 0x25a45358916993b 0x32922e0cc750b82)) (q (w 0x329264fc59f0b4a 0x327c3ce82990bd6 0x1e742d286f29947 0xd7417b8469133e) (w 0x1d4c42286cf0d96 0x43c0888ca309ca 0x147c28e83b3075e 0x32ac51187870986))))))))) (q (q (q (q (q (q (q (q (w 0x2334497892d093a 0x24ac488885f1132 0x170663a85c11272 0x44a120c62b0481) (w 0x32960ad80b5026e 0x130c1f783b50919 0x147c3ea8b2f17ea 0x1c5c3db874d194a)) (q (w 0x117c0ad826700b2 0x164c2ca86cf0d96 0x1f7c41f84e509d2 0x1274468889d0f8e) (w 0x1d2a02cc93d1282 0x44c14a8ca58dee 0x13a464f81610f3a 0x31fc0894cad89ca))) (q (q (w 0x16540ae846904ce 0x21143ee86cf0d96 0x33c65687530dfe 0x14741f783af01ae) (w 0x2fd42618b5f0a3e 0x127402c8a230f0e 0x23444938941127e 0x24f44a58863113a)) (q (w 0x181a2e0cc750b82 0x32be3b887fd15f2 0x170663b86e10b81 0x139428e84650f45) (w 0x29d43a78787148a 0x126c420883f165e 0x320c49244658526 0x328a232c4650d9e)))) (q (q (q (w 0x14741d983af015a 0x130c5af84e509d2 0x20fc5978a750f0e 0x244442f86cf1082) (w 0x119624d84651272 0x20fc64d82d71209 0x246c49786cf0366 0x25fc43988ad11c2)) (q (w 0x20fa232c49b08ca 0x1b3c0d9849d1942 0x25d448c896b125a 0x24aa232cc7508ca) (w 0x11944b4891714d6 0x33c656446598ea 0x14741f783af01ae 0x2fd45a38b5f0a3e))) (q (q (w 0x2104511878714ea 0x24fc3678059093a 0x218c44e89271282 0x16663a893d1296) (w 0x246c3d1c5f512f5 0x31de149879c97eb 0x327e6518c9f1222 0x327a650cc9112e1)) (q (w 0x130c056838f0766 0x1e1c52284c50a3a 0x32c62fa8964993f 0x13a464f8cb3922e) (w 0x2fd465084a309ca 0x210441f8b2f14ea 0x1642328c850d9e 0x35447c405998ea))))) (q (q (q (q (w 0x2fd624d8465898a 0x168448e8669123d 0x28ac5fa4c9f8b3e 0x248c4d68c9f0ea2) (w 0x2fd624d82931906 0x3fe26280ff11f5 0x168449886691265 0x6c41204cb58b3e)) (q (w 0x1ea438a841b0502 0xbe437986f7133e 0x10e43a8829905ea 0x14740868111071e) (w 0x1efc51587710a3e 0x117c0ad80ff0f72 0x139427485930b2a 0x217c24d87c70fbe))) (q (q (w 0x2d5a07fc8cd1132 0x139406c86ff030e 0x4343778ca30e52 0xa6414d83b3075e) (w 0x1314261851f0a3a 0x3fc51187870f3a 0x226449b89ad196a 0x126c5fa891110be)) (q (w 0x25dc334897881ff 0x26b434c859f0b42 0x24bc4be82930503 0x3fe24d80ff1236) (w 0xbe626280d51205 0x1c942cf85a1190d 0x127414982f90f72 0x25cc4b5892d135a)))) (q (q (q (w 0x19a44b140ff81fe 0x2d5e2cf85a112c2 0x128c14989ad0d32 0x257c4ae892b12ce) (w 0x247207fc0ff122e 0x327c36e4bf58bea 0x206c5644c879906 0x320c4908c870e4a)) (q (w 0x2072641c2930936 0xb64643c6a11936 0x246c4bd8c9b8366 0x327e43988ad11c2) (w 0x24d2641c49b1906 0x32d64888ca38bea 0x12746434c839906 0x25ac49682d90366))) (q (q (w 0x246443788dd1152 0x1b72641cc8312e2 0x1a8440e879d16ae 0x2594251829305b2) (w 0x245c4af895d1256 0x1f4207fc0ff1906 0x238c00d80170032 0x246c140897c91c7)) (q (w 0xa06149849b0ab6 0x322439287b905f1 0x25cc4b589ad093a 0xa0664682930502) (w 0x21bc46e88a91935 0x12742ad89711232 0x25ac24d8c9e96af 0x322c1408c8d16ae)))))) (q (q (q (q (q (w 0x1ebc24640ff81fe 0x1f7c44642818e9a 0x1ebe4a0893f0ab6 0x288c26280d511f9) (w 0x24f44a0849d0f5e 0x147c656851c8f5f 0x1ebc4934b578f0e 0x17041a8805901fe)) (q (w 0x28404e859880b3 0x11ac50683d281ff 0x170601f835d0d96 0x256c3d7c50d0d49) (w 0x168c2cf85f70b82 0x1f7c07f8167107e 0x128c3e384e909ca 0xa4c2518699194e))) (q (q (w 0x1bcc39a80f08b83 0xbf405682d7021e 0x1b0c18a82ab170e 0x1394274803f157e) (w 0x20fc3bb8a750f02 0xa4c2518aab1082 0x1cd62d285a30366 0x2634506c6350d7d)) (q (w 0x327239ac5a10e6a 0x147c28e8abf0222 0x29d43c384e509d2 0x167c2518841107e) (w 0x1882641c5a50b46 0x1dc4123851d0822 0x20c431d87730d82 0x1b3c444898d181a)))) (q (q (q (w 0x1cd42a687e31906 0x1a64251859d0b42 0x1d3a34cc2930946 0x264c55588411906) (w 0xa4c25185c10d32 0x1c2463288f88b83 0xc5c5558699908e 0x17062e0892506ae)) (q (w 0x23ea39ac1111365 0x321e5e18c8396ea 0xd5c644caab108a 0x261a2e0c5c11272) (w 0x82c1204c8b8bd6 0x6c60d88319050e 0x90606d86f90e5d 0x25fc48d8a6b125d))) (q (q (w 0x29ac49645c18b82 0x31d42e089751232 0xd5c559881a8b83 0x29ac4908c790d42) (w 0x20c44ef8ac89937 0x326c4c88925193b 0xd744da4c9b98ea 0x326c65a4c9f86be)) (q (w 0xbbc02c85c11942 0x12041f340598b12 0x90608682408b83 0x191c3ce883f0d95) (w 0x1cb43a54c9b8b4e 0x564650c11501b6 0x31941c08137015e 0x211a0acc2a705fa))))) (q (q (q (q (w 0x2aac6328ca78e12 0x32de0a98550995b 0x1e0c3ea8af905f5 0x32e65e1859295f3) (w 0x268255dcabb1035 0x32ee25584a9021e 0xc7e18f81af0549 0x1c4465ec48b0b25)) (q (w 0x330618b82a6997f 0x330e2d684a90f39 0x1646338a431321 0x331e0278c6e998b) (w 0x332647288b11369 0x29ac2af8a4312f5 0x331666280590bea 0x284c0bb8cc70b1d))) (q (q (w 0x245448e85071782 0x290c49085f30bce 0x331602c8cc51196 0x328a663c4ab0ded) (w 0x16466289111486 0xc5c34c86ce9947 0x11a463e469986ae 0x444087839306ba)) (q (w 0x147c28e86cf0d96 0x1ee43b88a1b0e4a 0x216c464829308ca 0x157c48b849d112a) (w 0x17dc4a8435d9236 0x1196352850b0727 0x31f624f84a10ddd 0x1196535855f08c9)))) (q (q (q (w 0x29aa662c45d0835 0x1196232897b0abe 0x28a606a8a291619 0x17d41ae4ccb85ae) (w 0xc7e149831e999b 0x1641ae8ccd08c9 0x332c48740599946 0x127449282930366)) (q (w 0x328c02c897f12d2 0xd763b7884680b3 0xed4088845d1925 0x168428f851d0b26) (w 0x2f0c26185a30b4a 0x2114597874f0f0e 0x22dc24e8841107e 0x11962af889910be))) (q (q (w 0x1bbc649c7b10919 0xebc1da83b308ba 0x2f0c261851d0b26 0x20fc4228b2f0f0e) (w 0xa6c14c849d1082 0x226442f8465116e 0x24e4495892f0abe 0x2f4202ccca300b2)) (q (w 0x11541df8075072e 0x1bc426d84df0a1a 0x119612a84af0a86 0x279c29e80bd115d) (w 0x3074232814f00ea 0x1afc12a84af0de2 0xd1a232c5430d86 0x1afc12a82ef00c6))))))) (q (q (q (q (q (q (w 0x2e22457c5430d86 0x22bc23249e788f6 0x18ec36048af85de 0x32860578ca097a3) (w 0x14e2651c7771061 0x306e36186bf1836 0xc541ab8c651201 0x328c3ca82650d82)) (q (w 0x257425a8c1b0a92 0x21b453585590aca 0xb5c4804ca391b6 0x36c39687069997) (w 0xe040578137050a 0xa9c17e837f18ca 0x29c61318a70826f 0x328c48b4ccd8272))) (q (q (w 0x11944b448af915e 0x119617788af11ee 0x562457ca6b1245 0x1ddc1498357062e) (w 0x1c2441f87811082 0x290c4b94159908e 0x259c4c988af0aca 0x22da232c05908ca)) (q (w 0x1bc44658c1b0ab2 0x315a457c543095e 0x22bc651c84118f2 0x6cc5c348af9242) (w 0x1b0c18a88410eee 0x2ce460e4ccf8a86 0x1bc466788b70ab2 0x22bc2a186bf095e)))) (q (q (q (w 0x4da378c8af05a2 0x4de1498357062e 0x32ca457c6290c0d 0x4da378cc850de2) (w 0x209c54587810e12 0x17d44c74137903a 0x202c32a4b399246 0xa9c09c82fc9017)) (q (w 0x6c00b8044983b 0x11943788b389967 0x96c63f446580b2 0xa9c1bf80af022a) (w 0xd5c18b82fd05f6 0x1e0442087770526 0x1bc64238709107e 0xc8463fc0d7054d))) (q (q (w 0x126c3a74ccf8526 0x1d343b5828899a3 0xa9c04180af022a 0xc5c378837f05fa) (w 0x20fc3c0829306ae 0x1ddc66788470e12 0x5fc1c040839082 0x126c27446f1862e)) (q (w 0x1bc40da80828ed7 0x22544648517170e 0x21043bb831706ae 0x1b32669c8470e12) (w 0x232428b83570106 0x26fc117856b112a 0x159448c84b51836 0x232c42e86990ab2))))) (q (q (q (q (w 0x16dc10d861c8107 0x319454782a699ab 0xc5c47c8cd781aa 0x1a6414980830d92) (w 0x16b43a74083952e 0x142c20745ad893e 0x336e0d9808299b3 0x210458cc7771631)) (q (w 0x337e2d0896e99bb 0x336e66d8cdd178d 0x1943f183470d85 0x210445b4cdd80c6) (w 0x338604181b31632 0x15241a3824d0d11 0xbbc32286c10d7e 0x319442c826499c7))) (q (q (w 0xbe2672c549062e 0x28ac29c8499096a 0x2e1c17e877b0216 0x1e5467286c3062a) (w 0x1b246718b190f06 0x337467085590aca 0x336c0d9829305de 0x29c2041ca970106)) (q (w 0xa9c17e82fb019e 0x15a45458781199e 0x1b34367881d0ad6 0xd5c18b8cd30d42) (w 0x145c46488951242 0x118c2c942f98526 0xbf453882fa952f 0x2244350881d0f02)))) (q (q (q (w 0xbe258cc90b118a 0x242a17cc0830366 0x2e1c3be88270d42 0xc5c66b808305f2) (w 0x1e0a17cc29306ae 0xeb42614cd394fa 0x33c51a43ad893e 0xeb437b8cdb8942)) (q (w 0x288c38e87070e22 0x262266ec6a1103a 0xf946594ce18b42 0xb5c4854ce383be) (w 0xbe404182d919cb 0x33a62f9891499cf 0x2484675c2db11f1 0x20e04182f919ce))) (q (q (w 0x2a0c56d8a3f12b5 0x3540c382a70ef6 0xbe61498317121e 0x1c4256dc7c116bd) (w 0xc5c56d4ce7850e 0xbe44ba890f01aa 0x24942fa89910526 0x2b6e24d897485f3)) (q (w 0xbe2676c31719ad 0x164041892505a2 0x67c113405988ca 0x1bdc1d687108107) (w 0x1bca17cc71d0e0e 0x2c341d6c49f0942 0xb5c1ab8cec99df 0x1644918993121a)))))) (q (q (q (q (q (w 0x1daa02cc29308ca 0x169450044658aca 0x33c65e185949403 0x15946444cf3830e) (w 0x17dc4948a3f125a 0x33d62d089329913 0x325449a83571911 0x164644c9391222)) (q (w 0x2a5e2b48a9680b3 0xbe6462889105f2 0x20cc434c77710d1 0x2a6c4274c959702) (w 0x11ac2724cf78aee 0x15de2bb8a6899f3 0x29a625080cf0989 0xaac26281a90759))) (q (q (w 0x1a8267dc11501ae 0x35417c4cfd99d6 0x333c18f82a70352 0x98c3bb8293170e) (w 0x29a4367856b0d9a 0x1d3467d42f9965e 0xaaa67dc717133e 0x224467d4cff81ae)) (q (w 0xa4c17c82d7118a 0x1b3413187770a2e 0x29a436785690ad6 0x63c1d642f9965e) (w 0x45406b82ab098a 0x225438b899f0e9a 0x1c9c53482f91192 0x20cc3bb8b2f0a2e)))) (q (q (q (w 0x98c17e88371786 0xc8c149877f05f6 0x1b3c2b4856b0d9a 0xbe65c0882d1436) (w 0x6bc08a80cf0555 0x654301821300b6 0x1d3c3bf82fd05f6 0xa4c419882d0eee)) (q (w 0x6be434884080b7 0xbe602c835705f1 0x3254301c2d7121d 0x16417c8727924a) (w 0x129c05a84e885f3 0x1dec541810490d3 0x34062fa88ec99f7 0xa401380010209))) (q (q (w 0x340e2848902820b 0x13a2682c6471305 0x2e02683c0ad094e 0x1a8440e8d09949a) (w 0x343667888369a17 0x1b34065c0cb14e1 0x286c15382fd05f6 0x20cc41687770efe)) (q (w 0x15ac14983231702 0xbc46224d0f8ad2 0x24046878c459892 0x145c14981af0d9e) (w 0x30720d7c8a511b2 0x20cc41687770efe 0x332c0d74c1d9892 0xa4c1918c1c835f))))) (q (q (q (q (w 0x242c68186a8983b 0x6440946a98aca 0x1b3c684883e9997 0xb6416b86a91a23) (w 0x6be0d78c95059e 0xbec36680af14e1 0x1dfc50d82a705fa 0x2e04419882d0eee)) (q (w 0xa4c191856b0ad2 0x344460e88951192 0x344e00c87d68d53 0x6bc35482d311f1) (w 0xbe428b805906ae 0xbe65378114835f 0x2494354cc9500b1 0x2d408a4d15835e))) (q (q (w 0x20e45c040b582c2 0x180c68a41618efa 0x3a0d7c1af124a 0x106c3d680611116) (w 0x1a8456886ce9117 0x20cc4168a7d1436 0x345655b86ce95a3 0xd5c688c55f1a21)) (q (w 0x1643548d179236 0x16468b82d1035e 0x325449241af835e 0x6bc39346038c06) (w 0x64404405980b2 0x6be46780170036 0xc74354c1870701 0x20e438488fb0e4f)))) (q (q (q (w 0xa42467c35714b6 0xb7447d4d17888a 0x293452d48cf919e 0x18cc3584d19907e) (w 0xbfc14d81149a37 0x37c0aa4d1d85f6 0x34861ab87269a3f 0xbea02cc0591911)) (q (w 0x8d619286b1046a 0xb6435089df199d 0xc5c58c43259216 0xa4c48582d919b6) (w 0xc942b4856b0a2e 0x22dc65883570d9a 0x1cfc3f0432591f2 0x27404d859b0212))) (q (q (w 0xa4c67649df8142 0x322616b83571633 0xc8614983211641 0x22944b281371621) (w 0x15ac16b8c8911b2 0x2a2c66041378ad2 0xb6c58880d5103a 0xa4c09b8921122e)) (q (w 0x25ea09bc325116e 0x22dc2af891b193a 0x5945384137826e 0xa9c17e82fb019e) (w 0x17d447c43258526 0x2c8618b82fc94e3 0x150c57a810b06ae 0x4dc14985f51236)))))))) (q (q (q (q (q (q (q (w 0x20743c0855f0ab2 0x2ce453882db0d42 0x32763c087929913 0xa4c18b8c6505fa) (w 0x42c1ab890b1963 0x263c4bd854315ea 0x4dc2ac855f1912 0x51405e80e4826f)) (q (w 0x25bc55e896c9913 0x33b60f085e4957b 0x14f2691c1e10bb9 0x4dc45b4d2582e6) (w 0x349e0b980c6826f 0x224a694c5f51245 0x3c42774d2b87c6 0x34be086851e9a5b))) (q (q (w 0x210453e8b1114e1 0x34c6168815894e3 0x130428b8d339242 0x1db2538c13714e2) (w 0x96c14480db0e62 0xa9c11b810d0222 0x2c6c17e82fb06fe 0xa4c63c8357062e)) (q (w 0x20fc3c088410eee 0x17d448d88470e12 0x29f45388b110982 0x3192398c1371082) (w 0x34d61ab8a71862e 0x29ae3988a6b1241 0x29ac2af87311a65 0x1a72398c1370982)))) (q (q (q (w 0x31e43504a6b897a 0x21043bb8b7a9a67 0x24844b282931216 0x339409b87311946) (w 0x4de09b8ca31242 0x4da398cc571065 0xb646754b7b9a16 0x325449042d996f6)) (q (w 0xb64490813719ca 0xb666928536826f 0x2dee02c86eb026d 0x315e57a8c8909b5) (w 0xc8415380cb05f5 0x1e543c987770f02 0xb5c18b8d351962 0x23c445e85170526))) (q (q (w 0x1b3c2b58a790d9a 0xd5c5bd8d31121a 0x84a065c4c10a2e 0x1ca43ae86ef1986) (w 0x1dc43ee432181b6 0x44414283209947 0x34d41bf81a9021a 0xa9c18f82fb05fa)) (q (w 0x1ddc3c08709170e 0x1b3c420883f108e 0x157c1ab831705a2 0x2dec45e888312fa) (w 0x32e14984c10196 0x139218fc50b1345 0x2c6448643218936 0x1bac4b3835705a2))))) (q (q (q (q (w 0x32e09b80590196 0x142462b46998d32 0x246c48c84af0a86 0x1a642ac855f0aca) (w 0x4de09b80cb1246 0x23e434cc2d31631 0xd5c09b89171633 0xac15540cb8196)) (q (w 0x129427241378052 0x344469886ce8557 0x1c9a252c4c106ae 0xb5c5bdc8390e12) (w 0x12b42578c7498af 0x315e62b8b809963 0x1dfc1538ca105f9 0x2e04419882d0eee))) (q (q (w 0xd5c62b82d1183a 0x1304252855f0ad6 0x129606583230526 0x277e46c80d513bd) (w 0x2bfa60ec2f1054d 0x22946874c5785ae 0x277c1498c451a22 0x58462b49df85ae)) (q (w 0x4540d48cfe988b 0x1d3402d84a1075a 0x21438b899f0ec2 0xbf44198777026e) (w 0x20b43bf82fb04c6 0x16e44888c50526 0x34444ef81590d9d 0xc8c1498c4505ae)))) (q (q (q (w 0x16a0acc901026f 0x1b3c53c86cd02ca 0x20b43bf8a1b05fa 0x344409b81591702) (w 0xc8c14984a506ae 0x34243c9405b8196 0x23e409bc2d30e4e 0x16e02d80cb06ae)) (q (w 0x32e48b83571631 0x566256850709b1 0xaaa0b2c1850b29 0x16c64243c7878e) (w 0x1d8624e84c2894b 0x12924efc18701b5 0x16c02c89930dd6 0x2c666868b80894b))) (q (q (w 0x1292622cbb10b2d 0x129602d89250c06 0x137a301c3570d51 0x129465a4c579912) (w 0xe5c22383be9943 0x24dc3758ca0996b 0x1daa02cc4a500b2 0x266653a8b2f1332)) (q (w 0x3482193c3270d65 0x17dc4944ca185ba 0xd5c68c86ce99cb 0x2444467805899d7) (w 0x1eda02cc4a51272 0x169c3ce44a580c2 0xfc01d84ea919f 0x342e2d0872499ff)))))) (q (q (q (q (q (w 0x1d4257fc2d315fd 0x43406d4d0f9456 0x1dbc41c4d118222 0x20b43b8851c9a4b) (w 0x34de3a287ce9a63 0x2afc50a8cfb10ad 0x1a8250ac029004e 0x84a67dc4e916e2)) (q (w 0x392109c18f0466 0x127428f42338176 0x34ee2b986ca9a73 0x29de281847f14ed) (w 0x34f6018803509c1 0x213a69fc6570bb9 0x6c02145738ae6 0xef40ac4d418032))) (q (q (w 0x76417481fe9a87 0x16c42d9880e9a8b 0xa9c51384c49a8f 0xb9c1624a278646) (w 0x169414a879c9a93 0xcce1998d1a9a97 0x26c25b4c5af16d1 0xa543a749b1835a)) (q (w 0x10ec1db4d1b8b4a 0x353e1b3830a9a9b 0xc3418882731895 0xc3412383129aa3) (w 0x261c2f589249aa7 0x355e24e8b0c9aab 0x35661a1834500e9 0x356e1e683cf1341)))) (q (q (q (w 0x35761cf847307d9 0x357e038806f0c85 0x1ade319832f0d6d 0x20b26b0c47b0a79) (w 0xebc4d94d638e4a 0xdf440a4d65876a 0x359e543859486fb 0x1f926b4c5eb0fad)) (q (w 0x16943774d6b85a6 0x29f458945a38b46 0x35b60c383810f2a 0x35be0bc8173061d) (w 0x130a6b8c6a11025 0x16fe511879d0b7e 0x1f5a6b9c6571545 0x16fc3574d758bea))) (q (q (w 0x293c55745bf949a 0x35e616a8d778d42 0xa926bdc2230c39 0x20ba6bec1b50652) (w 0x5045af4d7f8646 0xe0409e8b5e9b03 0xd7c6234d819b02 0x1bc61aa86f086bf)) (q (w 0x206a6c1c315105d 0x3545134d858e4a 0x141428383e8944f 0x289e24e8a269b0f) (w 0x20ba6c4c38d0831 0x12b45fb4d8b8c4e 0x1e2e37e878a97ef 0xd446c6c10b0619))))) (q (q (q (q (w 0x363e2af86cf0a3e 0x150c6c8c4af09bd 0x13aa6c9c0350062 0xeda6cac6a116e2) (w 0x1e7c386804b01aa 0xede326871c8097 0x155260ecc1d0d61 0x1b426e8d3d095e)) (q (w 0xc603480350062 0x1a606a87c1161d 0x2fda036c7e10b29 0x20cc55747c18a12) (w 0x34f6153877717ef 0xe026cbc32d01aa 0x31fa53dc6a114f6 0x8a41884c7f8656))) (q (q (w 0x366e196837e9b33 0x367611183690625 0x2aba6cfc5e71025 0x368e3c98da1949a) (w 0x178a6d2c2230625 0x12742624da783ae 0x36ae52587929b53 0x36b64098b1310b1)) (q (w 0x15646d7c6e90dc1 0xae26d8c59506a2 0x36ac1c04db3867a 0xeae1d589b29b6b) (w 0x11862cd84610919 0x1e4a6bacd751025 0x36e63588db7949a 0x1b3a6ddc27703c5)))) (q (q (q (w 0x1b8a0aec15d02be 0x186a0afc66d0b02 0x7fa6dec5370906 0x21e42fa885d03b2) (w 0x36fe01780330bce 0x370601780331a89 0x186a6e1c5590dc1 0x20226e2c42b0cb6)) (q (w 0x4c00888a31ad6 0x13a26b5c2cf002a 0x204a6e3c4a30ab6 0x440098dbf9b7e) (w 0x15bc3674dc9802a 0x1c246d88c649b97 0x61c41b88391786 0x37361b386de9b63))) (q (q (w 0x1f4c40786e90cb2 0xcb46d88b81166a 0xdf400a80130022 0x37243f288a31012) (w 0xdf600a80110026 0x15943758bb71029 0xdf444486a7030e 0x37243e088710fca)) (q (w 0x4c00888a31012 0x1a5c586437d802a 0x2cbc3f288899b2e 0x21b46b58aaf1066) (w 0x54451880906fa 0x20521bec0130022 0x4c00a837d0dd6 0x13a21bec6a70022))))))) (q (q (q (q (q (q (w 0xdf46df486d8ade 0xdf60098011002a 0x9414b82950ddd 0x9fc345484d909a) (w 0x191c36648a3890e 0x21b6251886c9b63 0xcd619a80d10559 0x1c426dfc0fb0599)) (q (w 0x35a26e4c3af109a 0x35a600a80130022 0xdf46b482e91b3d 0x35a600a80130022) (w 0x13926cfc3e90a09 0xf2c6e7c4a30ab6 0xca40da82ac9ba3 0x1340c081089ba7))) (q (q (w 0xebc426870d0e22 0x1a5c26383b50766 0x60606a8853004a 0x7f420486810bc5) (w 0x17cc011880d07ba 0x4401984c70936 0xd401780150026 0x29ca340ca2303b2)) (q (w 0xecc389870f009a 0x60463f8681076a 0x214c0128a231516 0x36b20c0c85d01aa) (w 0x4c008837d05d2 0x2a0c0c04681802a 0x204c340881d104a 0x4c008885d05d2)))) (q (q (q (w 0x21e41be8d6b002a 0xed46e441819ad2 0xf74285840a8e1b 0x21c201ac035005e) (w 0xecc4068035161e 0x21e400a80130022 0xa7c0f282ed1ad2 0x2b72426c18106fa)) (q (w 0x4424d8023006a 0x131a01ac0150026 0x7941768035109a 0x3540c0837d053e) (w 0x1b0201acd6910f2 0x1c342e586250dd6 0xc54195832d102a 0x1df415482ad0d2a))) (q (q (w 0xd43df87c3139e 0x6040f281b305da 0x5400980250022 0xa7c1be8d6b10a6) (w 0xa1c410402581aa 0x1e4c40e86810fae 0x941948dd31516 0x35ac00a80130022)) (q (w 0xffc018402581aa 0x7840c4868b1822 0xbb43e08b690bba 0x16bc32b806b002a) (w 0x203c32b85af1562 0x4c00886250c4e 0xc201ac6ad002a 0x37043eb8add0a1a))))) (q (q (q (q (w 0x1ab400a80130022 0x4c0088a7d1ae2 0x35a443c8d6b002a 0xc441989a48063) (w 0x35a443c837d006a 0x9fc4e24031853e 0xcc17681d903fa 0x21e41be8d6b005e)) (q (w 0xd63ca829f1ad2 0x2b843eb850d15b9 0x21e401a81819b82 0x205c01888151ad2) (w 0x4400a8013004a 0xe141148b06806b 0xcc0fe827f051a 0x35ac035802f0026))) (q (q (w 0x61c6b4887903b2 0x1e5414f837d05da 0xce2ad8b74805f 0x1f4c01787c110e2) (w 0x1f4401a8315062e 0x205c01888151b26 0x4400a8013004a 0xcc3e8402f8fc2)) (q (w 0x1a7425688711b26 0x205c6b488790b5e 0xce00880150026 0xca01ac16f01f9) (w 0x205c01888150fc2 0x4400a8013004a 0x440c0402f805e 0x4c40b80150026)))) (q (q (q (w 0x29f46b88011002a 0x35ac0188815005e 0x9440b8d6910f2 0x9600880150026) (w 0x218417382e51ae9 0x540098011004a 0x19ac6bd401186fa 0x4442c40138b5e)) (q (w 0x560b08a028023 0xaa2012c0fb058d 0x1f4a017c1ad052a 0x11402182931382) (w 0x195c2ef40318022 0x11c2f387db0b5e 0x26c2019c011008a 0x164a035c3b5075e))) (q (q (w 0xb940df41618aca 0xae417581be8303 0x914113437d856a 0x1a062d3874e8bbf) (w 0x35b2386c1470259 0x111c21747c185c2 0x21362b786ca8faf 0xc3a429c455077d)) (q (w 0x13242cc1530292 0xbc0848cef0e1e 0x26f2026c0d5030e 0x4431d470f8022) (w 0x217600889ba8c77 0x26fa03ac01100e9 0x4413248618022 0x21c60088af284cb)))))) (q (q (q (q (q (w 0x313a43cc0111809 0x4460649b18022 0x26f60088c6c9377 0x11a43ac01110e9) (w 0x4445f40478022 0x1160088044917f 0x10a048c0110121 0x4404640438022)) (q (w 0x149e0088526811b 0x227a4dfc01115c9 0x44047489f8022 0x280e0088c24811f) (w 0x32ca539c01115cd 0x446714add8022 0x2b960088c1a95c3 0x3502573c01117a1))) (q (q (w 0x446ac4af38022 0xaae1c582aa8023 0x2c1e05380a303f9 0x3925e8c8970599) (w 0x35742054c05829e 0x5d407e4c0d881e 0x1f9260dc2c50592 0x231c00c801b002e)) (q (w 0x30e0618896984b 0x1eae20d87ab0e99 0x35c0b28a8716bd 0x12bc6b08af4989f) (w 0x384071812e98db 0xf5c0ef80469967 0x195c5b485dd19c7 0x177467185da99df)))) (q (q (q (w 0x57412f899e99c7 0x1aca6a0c6cd14f2 0x1dbc4024d598e62 0x18ac105860905fe) (w 0x4fc4da48058b42 0x32f42c985950912 0x35760eb85dc827f 0x358631d83450d85)) (q (w 0x1b0c35f834104c9 0x44c14c879c9ad3 0x267c3a686f71402 0x4e413387170e0e) (w 0x1b3c2348163015e 0x28063c3851d1a72 0x1d2663c4a9198d 0x13626b5c45702a6))) (q (q (w 0x10226b6c4ad0a12 0xbac0274d71809e 0x139423583d29aeb 0x1d26bdc5650d96) (w 0xcec03a4d9384aa 0x36b6159833b8672 0xadc159814f1b25 0x370611286209b27)) (q (w 0xb1a6e4c01f01cd 0xc2a6ddc2c91b76 0xb8c4634dd5867a 0x234e0ec88d29baf) (w 0x3ac3678351059a 0x206c50d86ff09da 0x10341e28dd70d42 0x159447380a90146))))) (q (q (q (q (w 0xa72585cb0b0bce 0x32a46e5429d8df2 0x70c5834ca98946 0x2cc2583c06516ba) (w 0xe6c4294dd78cbe 0x2f7438288de9bb3 0xefa382cdd711ce 0x4ac29e4dd78736)) (q (w 0x2c2634d8b089bb7 0x14e42db80c10f99 0x2c241d088e30862 0x237c27f85010abe) (w 0x22c03385590aca 0x2c2634d8089010e 0x1a2a6eec39b0785 0x23ac3218b331076))) (q (q (w 0x29c03280670b5e 0x2c245c188f30152 0x1ba420788f711ae 0x19c2608ddd0dd6) (w 0x1a943f180a90146 0x14f42c785009077 0x16dc3e680bd0176 0x189c34588eb0c26)) (q (w 0x29c043808b0c4a 0xe02309c69b0152 0xcb44d28b9d1b6e 0x231c0d7834f030e) (w 0x18c04580bd01c2 0x23cc044808700ca 0x1f342db8bda80c7 0x22c5ea861300c6)))) (q (q (w 0x2a4053808900ca 0x23dc37588f309b6 0x1aac16786a50dd2 0x236c26c839b077e) (w 0x19c34d87e31076 0x27ac5e580628c27 0x136c35582cf0c26 0x1a6c3f1883b11b6)) (w 0x1ba447b86eb11e6 0x638d4a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(7,15089733908562725355524),(8,1139522868595826832),(9,1062978720179380399),(10,562982392772861988),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,963876983758012502),(18,118210252177567),(23,1387139475112747028),(24,9408713264989821378611),(25,1058452575932792953),(26,117658147283090),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,960664442732669702551944470537),(38,462835199969599190163173523143341547503620),(39,11275468937),(40,13422952585),(44,139650057699387),(45,9371756729744878952501),(48,15089778950057228369924),(49,136904433139857),(52,26297272793357482698620953),(53,1724175668055445663579429754945540),(54,28186492960),(58,112161730035856),(65,837765199746654375),(66,14942214005766452543494),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,12080996517),(82,1319070),(90,1270064574820999191),(97,122609909522583),(101,7822176161813196349480),(108,10182836931263069331474),(109,10182981046451145187346),(114,98966516703378),(115,116558702747794),(116,116560313417877),(120,1252017190694215698),(121,1252047977422446610),(126,117658348609682),(127,23623090193),(130,153935386189829),(155,562984042241630233),(159,58487938541796725216500634582773710852),(161,15384854791045540691988),(172,990910129817329860),(174,210015244001311),(175,1148547112294277310),(176,193522570027088),(178,23623090205),(190,1585318751249883161),(192,833265448409931938),(196,97318457409704),(197,1319068),(203,124825206662251983023669283),(215,927840490963058740),(216,1914088669464338473),(223,94569275629730),(224,98967322140834),(225,98967590576290),(226,98967590600869),(229,1324083581899038754),(230,1324114368627269666),(241,1035923583082487970),(243,14563811365),(265,1342130966160039973),(281,98966516719765),(282,114859537981652103437107245),(288,123876739791962463359845468934518691905540),(306,139104126992528),(320,1274563230001889352),(324,1369121227842879528),(328,114912791199944),(334,163425616528745694349412581380),(341,1540282755446251587),(364,990912328639266975),(369,1040411236636237849),(376,3121461),(380,14499546182396724600850),(399,9187519002281500098761),(400,1540282755446382662),(402,1925044882429983957060518835195988198909772343714011807750),(403,208915598368797),(409,208915598319661),(410,93091900048575592447320089),(413,918838240383246480),(420,138551150198964),(421,14228742341),(430,3137851),(431,210015244214303),(446,9187325324954648723604),(457,119860189937705),(469,115708633899865784369771796588578694283268),(470,14499523693536048365572),(475,963155738054457713162245505030),(479,112163609419970),(480,116561655931074),(481,116561924366530),(483,1540282755446284355),(488,12027664488512367419458),(489,12027736546106405347394),(499,963883583378350274),(500,1035941177416278210),(501,1035945575462789314),(502,1035945575865442498),(542,7343049350197241128486661276581930),(552,130306155331784),(560,12988021089598224007200),(561,210015244394575),(562,1540300897388240918),(567,125732343947000001010942022),(571,140753327743152),(582,1513254010252525640),(587,121510263562434),(594,12433447803443052937220),(607,981902380739748003),(615,128657424294033),(659,71939757254721205549359317),(694,1540287703517159503),(697,1720444883556851791),(699,14094852773211485651023),(708,139652943790294),(710,15772303523),(721,1751954682080706564),(726,1896074272699867186),(735,1878069769795158066),(736,1076477972109123778),(739,128658297208979),(751,837765199679496354),(769,11806488197316097802265),(797,1139541013624488080),(832,1896074273907949618),(844,382840057146810393),(852,1441185969646010393),(858,16980353169),(859,25502392365),(887,14351864145614343290884),(888,1441184320110108703),(889,14499438098204019703812),(890,118780098034396914232901636),(891,14647012050793696116740),(892,14794586003383372529668),(893,14942159955973048942596),(894,14794631044877875544068),(895,3383639),(896,140754603180177),(897,136900540416150),(898,9408979025201357529173),(899,14610172612439680614406),(900,3547457),(901,209465488818270),(902,851282594758877330),(903,9335119983614021296272),(904,14315015698961427202052),(905,14499483139698522718212),(906,14610163604140780027908),(907,14794640053176776130566),(908,14942204997467551956996),(909,15975150601404246343700),(910,14351918195407746891782),(911,3121493),(912,1387141124581662740),(913,14646976031894496624658),(914,227055728476210),(915,11806479191216354689049),(917,3219733),(918,3252501),(920,25569468472),(921,3350805),(922,123875410563966681466545386598760192196612),(923,3252503),(927,3449113),(928,94905288805022433649508378),(929,27985420396),(930,3547417),(931,3186971),(932,20737663036),(935,231453774987314),(936,235302065684530),(937,3514711),(938,3252519),(941,16711876777),(942,3186987),(943,3219755),(944,186923084324932),(945,3514715),(949,1540282755446382614),(951,3547451),(952,3383643),(954,210019539738711),(955,3449141),(958,3547445),(959,3383611),(960,3416379),(963,3416411),(965,11695578040494670872580),(967,106663500726277),(973,1724912746170351648),(974,229254751731762),(976,3252551),(977,136354072313897),(978,3187019),(979,3219787),(981,10441334570166161858626),(983,140754200207561),(986,106663500726289),(989,22884892697),(990,3615985224646304251954),(992,66524614721561),(994,23019110432),(996,1139541010537422992),(1000,981891382267494490),(1001,873800593164091450),(1003,981897982089142466),(1005,1035934577795940454),(1010,106663500726296),(1013,108864805675049),(1014,3449189),(1015,8043757814362546061384),(1018,3449191),(1019,3481959),(1022,3383659),(1023,3416427),(1025,3481963),(1026,32341496072070405642625050),(1028,873797294629208116),(1029,14905469169396917846062),(1030,900826588974825544),(1031,1053948976305422442),(1032,1144020968852832382),(1033,1116999371088609400),(1034,1135013769598091388),(1035,954869784503271508),(1036,1040453574143271056),(1039,207266465562718),(1040,1441184869328953369),(1044,1071985919098699949),(1045,71032730817084561135534275),(1047,563016481123041336),(1048,169328750534697),(1054,103915124465826),(1061,828761848514101396),(1062,1720444884026613847),(1063,1720444883556876367),(1064,3468379745759724617748),(1065,130305551278274),(1066,959367887847751827),(1068,995399983804268701),(1070,71939757254702510428618896),(1072,1139532216457855120),(1074,972894631594852509),(1076,1540282755445907475),(1078,1540300897656692758),(1080,1153060607123488912),(1082,8781690634857503539346),(1084,954864288220348562),(1086,8781713157805590323373),(1088,118210252177555),(1090,76170370389032406965911748),(1092,12544348966808919121945),(1093,17613853160288775911932482322849480708),(1094,193526529507386),(1095,945859288190328995),(1097,130857387475139),(1099,122609909031058),(1101,15772328131),(1103,9371950409822120460434),(1105,130857722060849),(1107,1144036915261587631),(1109,208915598762043),(1111,13355938164155175510058),(1113,1144042956669296749),(1115,210015244501051),(1117,1035950524204638402),(1119,7969961829224152318098),(1121,8338932739496235008195),(1127,1878059875398467634),(1129,127004801376377),(1137,981897980142665818),(1226,1040455773166575785),(1227,127006881947811),(1228,15532581896262875619353),(1229,1071986469458452675),(1230,3121509),(1231,14462598659850004201478),(1232,1582191371073917402547305542893572),(1233,8523395679932775022793),(1234,208915598770229),(1235,9408897944465281007823),(1236,200569863221943473470368251910),(1237,2761035),(1238,1148557009912447198),(1239,986392784549527699),(1240,130307899752592),(1241,1541626551262151142884897198227460),(1242,1582216129875072045039775274549252),(1243,140204713017564),(1244,140204713017532),(1245,1139532216055201936),(1246,68614510224959427669311634),(1247,8781708649256549843088),(1248,140200283259030),(1249,3137877),(1250,1441184869865881625),(1251,140754603040958),(1252,15772475602),(1253,8781708649257825312970),(1254,463922444504834121),(1255,3481957),(1256,8781650092566125297735),(1257,8191345281055680061587),(1258,995399983804162202),(1259,140204713033918),(1260,15168348307),(1261,1148548761293119647),(1262,186926976639058),(1263,10182981049200192692242),(1264,140754602934479),(1265,140204712902863),(1266,140204712902846),(1267,128657827389637),(1268,1630363545428901930),(1270,140204444598494),(1271,1076469725167599760),(1272,14056914439506498437162),(1273,563010433742094389),(1274,1630371791967707210),(1275,129208120066218),(1276,1071985917487964323),(1277,2711877),(1278,1342104578082299938),(1279,1121518367436087446),(1280,38094646038151463995753657945095232084282968162308),(1281,71939757254703061325340816),(1282,136901345722518),(1283,1153061707843240112),(1284,968391031363518614),(1285,2531609),(1286,140754468823260),(1287,3137879),(1288,38387453479846891630411838),(1289,1040449725718405270),(1290,30789882757125),(1291,1387141124581662725),(1292,9408825884121859932310),(1293,3383679),(1294,572023679438274616),(1295,2924853),(1296,136903694655657),(1297,3416405),(1298,999917878962200774),(1299,309512516019953537237027012633),(1300,25692699185069677875593241),(1301,3514709),(1302,99517145071766),(1303,25703686200),(1304,27918278712),(1305,20737630264),(1306,544982289659396116),(1307,15436029957),(1308,8670969634171383210138),(1309,27649843256),(1310,210015244476478),(1311,140754200223945),(1312,140204444410057),(1313,140754200223957),(1314,186923084324869),(1315,16711876789),(1316,136903627808952),(1317,27985420348),(1318,3416445),(1319,3121529),(1320,140754603008190),(1321,8117540287063797637315),(1322,1058466323385409690),(1323,169881123831858),(1324,3481897),(1325,25502392379),(1326,136901949825174),(1327,117571246064808974679588868),(1328,17181909173),(1329,186922815889413),(1330,1139515171880214682),(1331,227057674731582),(1332,186922681409555),(1333,15168397459),(1334,136903493492920),(1335,3219739),(1336,1441185969578876953),(1337,71939757254701410447229072),(1338,3449175),(1339,569519823655680271254642270358),(1340,210015244378174),(1341,544969643799281696),(1342,3449209),(1343,13208440772759499882534),(1344,1121514519010910377),(1345,3514649),(1346,13909097250749998612488),(1347,2892117),(1348,3416421),(1349,3416373),(1350,1720568580225490976),(1351,2629941),(1352,382849953355268116),(1353,25300811808),(1354,190221619224602),(1355,210030344265807),(1356,927846537807249552),(1357,1724930340168548422),(1358,3137889),(1359,194072326029406),(1360,127005741097110),(1361,1071983720075550921),(1362,1153061707843354831),(1363,968391031766196374),(1364,4685936913318104604734),(1365,210015244443710),(1366,140200350539930),(1367,25502392373),(1368,130857387704489),(1369,227057674674238),(1370,140204444573918),(1371,3137917),(1372,25703719020),(1373,1697908742404325446),(1374,8781614058264769380438),(1375,188421),(1376,140203236540582),(1377,127005942374550),(1378,127008761372879),(1379,101166412488854),(1380,25233924149),(1381,1071983720075485385),(1382,1153061706232570032),(1383,140751381553328),(1384,14057535996729556975672),(1385,13423149159),(1386,15436677288),(1387,9372067505057135509588),(1388,84627500849882925092773908),(1389,1144031961552691283),(1390,7600842276523591581840),(1391,13422960681),(1392,69823399079008524513296528),(1393,1153048512159940783),(1394,77380587507757642468180112),(1395,9445872505650249171088),(1396,9445872496305608679618),(1397,1071983720075223203),(1398,15503581347),(1399,1040432680804884616),(1400,136355481845859),(1401,7600842271575050961040),(1402,999920078253891738),(1403,815243352714961044),(1404,4683302148164747874172463977097869418901323780),(1405,274854729019061305799199555590),(1406,15503769763),(1407,11363577188362316300313),(1408,140754401706129),(1409,25502392427),(1410,12618036868861838114889),(1411,9445854454966379626641),(1413,972857242628857943),(1414,1531270608053510169),(1415,1531271707766464537),(1416,206716306628633),(1417,25233924121),(1418,127006345076886),(1419,186922681573396),(1420,563001634427674656),(1421,1387175209643450404),(1422,15436226681),(1423,193520355377177),(1424,11584834533905645584410),(1425,208915598762037),(1426,76171108339857399458693292),(1427,140203437908113),(1428,1582216129875072058551673668288516),(1429,8523364150336397279368),(1430,1071983720075411619),(1431,3449173),(1432,139104932970641),(1434,208915598762044),(1435,101167217803285),(1436,138555109474428),(1437,16980582584),(1438,25234448505),(1439,210015244632151),(1440,136900540399761),(1441,136901815607460),(1442,1053968770736341154),(1443,186922815889476),(1444,101167217672229),(1445,1261038683667218452),(1446,1261048030589820948),(1447,579423041849166354041907200154),(1448,136904701190289),(1449,68727597793336),(1450,210019539738718),(1451,312067686222453946267552429572210655532828668563865604),(1452,11363464596172608708628),(1453,25703464992),(1454,140754199945385),(1455,186922815889428),(1456,9335052420825128517834),(1457,16711745681),(1458,8080624266071344644251),(1459,129756332163183),(1460,15772475590),(1461,186923084324937),(1462,8486466160788374044817),(1463,140754603008222),(1464,3088727),(1465,118760410325113),(1466,23623090201),(1467,27918057497),(1468,423386199433322521),(1469,14056981968208919986201),(1470,25502916733),(1471,8120942617),(1472,208915598368821),(1473,15436226633),(1474,15168397525),(1475,11363464597822077575204),(1476,128656686538949),(1477,1071986469458731210),(1478,128658297348243),(1479,210562181644356),(1480,93090424309049696622772249),(1481,136903627710648),(1482,9187518998432739565704),(1483,1121523315238314129),(1484,126458467663945),(1485,15385354707098933878834),(1487,16644186215),(1488,193132549882357634578994298886),(1489,25703718972),(1490,140204712271993),(1491,193520355237949),(1492,959370086870974611),(1493,140754603065407),(1494,8781690634857772081315),(1495,130855843790957),(1496,3121505),(1497,23690453052),(1498,68725785460768),(1499,68725785403424),(1500,68725785403417),(1501,17181909161),(1502,70730351788226115544768659),(1503,968384434159100025),(1504,1040453574143418569),(1505,3514721),(1506,11275477065),(1507,210015244632123),(1508,1071983720075174051),(1510,140204712976606),(1511,8670992143372084797594),(1512,1004420377399836818),(1513,9445872456168131911783),(1514,9187514494283691925649),(1515,16644882577),(1516,188574767890526),(1518,140204713124055),(1519,15705358435),(1520,13422960743),(1521,15168397527),(1522,70730351792736862132076698),(1523,116561655160916),(1524,9187455948038224011348),(1525,8191322758108935610527),(1526,9150512897751291920504),(1527,140754602877087),(1528,1121517267924459668),(1529,851282596235452572),(1530,126455112474726),(1531,28186746933),(1532,17114800344),(1533,1153061708312830127),(1534,140754602647727),(1535,1121522764475736245),(1536,1153058409241305256),(1537,1053944575775555645),(1538,103915929641106),(1539,1144036913717919918),(1540,112712626946228),(1541,12988048106798344429600),(1542,69521204585167352296407176),(1543,1076469725167837328),(1544,8707827083075684679856),(1545,1720444882482872351),(1546,193520355221533),(1547,230905831211037),(1548,1121514519010992287),(1549,117660093563026),(1550,37782916629923850497703956),(1551,127006345027734),(1552,127006345199785),(1553,128658296758419),(1554,113261375897624),(1555,126458065264724),(1556,932355637073445000),(1557,981901272838471763),(1558,954873080286339156),(1559,71032730776550515221758147),(1560,104466155257899),(1561,1148548761561784510),(1562,1720444883825385566),(1563,855787295844130979),(1564,1076484567500882083),(1565,104466155388989),(1566,1058450378654703791),(1567,3121495),(1568,1540282755714834502),(1569,1540300897656692806),(1570,209463273979936),(1571,210015244238879),(1572,208915598319645),(1573,1067481766225600674),(1574,1058450378654703789),(1575,423386199433322525),(1576,1004407183126257823),(1577,8043735249083731468372),(1578,572023680512221240),(1579,8117526774614708355227),(1580,1071985919434211494),(1581,140752455327920),(1582,8781713157805590667471),(1583,8781690634858913194150),(1584,1135019818724262044),(1585,1135028616360861876),(1586,1441185969645985817),(1587,139649252049017),(1588,8781713147908308115632),(1589,126458199482454),(1590,990912328840634522),(1591,1004421478052601992),(1592,9408843898519362584720),(1593,8781713157803979694253),(1594,139652608213087),(1595,1878054926186668085),(1596,98967321780281),(1597,1540282755714834454),(1598,14351949740946371952644),(1599,11363577186163293044765),(1600,102265856663610),(1601,193526126854196),(1602,139654621102206),(1603,235857324523572),(1604,12080865429),(1605,139653412798505),(1606,981902378591313972),(1607,119858042708058),(1608,117659019452502),(1609,1747441190875791432),(1610,562982392772861993),(1611,136354877866025),(1612,186922681647181),(1613,4685954936513512489010),(1614,2629947),(1615,21103076649220553042591711637287256068),(1616,11806488233050225582105),(1617,2892123),(1618,10441154401987918348292),(1619,3137857),(1620,4685914397519326462002),(1621,228706942173243),(1622,4685864841978694770713),(1623,4605253625684767295239665535438140985753780228),(1624,139652272644191),(1625,8043739782374401204373),(1626,13624737989),(1627,995415378645057725),(1628,28790472784),(1629,15121652085187000624538223610226065412),(1630,193520355352649),(1631,960747859425897853510423281668),(1632,11363460092572981411860),(1633,1878059874593038386),(1634,12175328514744127152194),(1635,14647124667723489001476),(1636,4665206772184756009858194104090628),(1637,614080526323379183558149144696),(1638,18444864051511679574884911520489275398),(1639,11363577187812761837597),(1640,1896069325031907378),(1641,3088699),(1642,1071986469458256035),(1643,25691961333322777471893529),(1644,9187446936989941137544),(1645,544982287914541075),(1646,11053554020163295020783789603717998995456904970244),(1647,128657222557782),(1648,136355146301539),(1649,1071983720075436178),(1650,109963242799145),(1651,117268608628417157407047684),(1652,109962438058024),(1653,69827377741883),(1654,1071983720075411631),(1655,1058472921193324690),(1656,28790472736),(1657,28790472729),(1658,128654940856372),(1659,4685936913318104653894),(1660,12618072897658857078863),(1661,4464535452036943511574),(1662,1693445826988646440),(1663,188022327492615),(1664,16643334161),(1665,1121515618521759768),(1666,9150620958301275152491),(1667,1540282755445858323),(1668,229256563482677),(1669,227056332455986),(1670,25569247264),(1671,187473309876274),(1672,83419239239165634297397269),(1673,510089935508051612032952303656),(1674,209465488687166),(1675,114912791191752),(1676,25703718971),(1677,231452701007907),(1678,6369374840931900075437192479227932),(1679,66498779238544706291056787),(1680,11806488233050225704985),(1681,130857387704495),(1682,3121467),(1683,8228193700217449775251),(1684,138549740404857),(1685,130857387614403),(1686,6937272407523680820169069285277714),(1687,12765570287405265018909),(1688,1715923141182242890),(1689,206720266993785),(1690,1441221703706779673),(1691,2810137),(1692,1558297154224300058),(1693,1720444884026613839),(1694,4611956265194912890900),(1695,129208120262822),(1696,970660447901263577446470516742),(1697,990910129817362633),(1698,1121523312151003272),(1699,1053969321632612458),(1700,136901949825190),(1701,229253677752355),(1702,11953868503369007013954),(1703,140200350539946),(1704,8744810636617775857818),(1705,104466155413658),(1706,139653413142654),(1707,1531273906789720089),(1708,68727597400120),(1709,17115575191167699038926681480905146372),(1710,1071983720075223209),(1711,138554371817629),(1712,77380587575319883282817168),(1713,209463542431794),(1714,1724175665335251888982071854546948),(1715,22884892704),(1716,1153060607593242768),(1717,1067474620406661264),(1718,1121517267924459716),(1719,1004406083547381919),(1720,7674750867053080805520),(1721,1058472921193439433),(1722,1121498024188706953),(1723,68727597367349),(1724,8389599285),(1725,7748727318113949533057877208006722),(1726,1387139475112869933),(1727,4612231013359887515701),(1728,102770500975310554949681181),(1729,851249057170817080),(1730,207264519176242),(1731,4665503919809485679777434018791574),(1732,12175256455500821782597),(1733,563016481055932472),(1734,104466222637083),(1735,115465181766875636000579666),(1736,990912328840544404),(1737,8744675526429528850576),(1738,4464503924089967542294),(1739,4612068855185597153305),(1740,70729097265496320885670042),(1741,11806479191216153337904),(1742,1148547110146531482),(1743,569519521387309359252769357974),(1744,27985420341),(1745,21542969397),(1746,1058450378587496602),(1747,1071983718196175017),(1748,186923084324884),(1749,21542969404),(1750,7527113856371033145488),(1751,140204444467390),(1752,1720444883825385534),(1753,1139513522209980564),(1754,562984042308763680),(1755,3121473),(1756,176480005750844),(1757,1035929080640585878),(1758,584378731273521082861757259978),(1759,118210252030111),(1760,8707921672961711890595),(1761,140754602672223),(1762,1062978719844098255),(1763,188022595969046),(1764,116561320050837),(1765,1720444882751512638),(1766,140754603065531),(1767,188022595969094),(1768,1540287703517159497),(1769,1387139475112828948),(1770,1139515171880214698),(1771,124808261599429),(1772,130307363242181),(1773,8117553796212875288723),(1774,124808798503109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456391,get4 s2456391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1022309c50d01d1 0x2c923e6cb6d0742 0x29c03280671662 0x1a8c10047e38152) (w 0x17543f588cb160e 0x16bc2d987e30bae 0x1f8e03180a70146 0x17a446b850b0f99)) (q (w 0x19c6ee87e311ce 0x1f3603180a90146 0x375c2f487e311cd 0x19c3e6850d11ae) (w 0x1ecc246406380c6 0x1296252848c8f9b 0x16bc59347e3827a 0x23bc2d78b1c8fd7))) (q (q (w 0x1bb4580483b80c6 0x179c47385af0fd6 0x1fae356806311de 0x2e7a475c12b0621) (w 0x20ec26749eb80c6 0x1ad434d84df09b2 0x1b2a267c7eb11e6 0x2a4053856516ce)) (q (w 0x20ee5d288f68d6b 0x286c2e586250d6a 0x1a8440e881b1512 0x79c2f388e705c6) (w 0x167428388df118e 0x18c47787eb11e6 0x19c2678dd70752 0x23cc585883a83cf)))) (q (q (q (w 0x79c03188ef0fd6 0x237c5df840c85c7 0x23bc05480a305c6 0x19c2678dd700c6) (w 0xe841f641e783ce 0x133e1d083e885c7 0x1ad615b80bb10f1 0x28c2888b2b0a29)) (q (w 0x79c6ee80630152 0x2dcc4f588e700ce 0x18c47780671bba 0x2ac4465406383ce) (w 0x79e216853680cf 0x274a3f5c31d0d61 0x286c2bb483b897a 0x11b467c45778dfe))) (q (q (w 0x3bc2bc84e893a7 0x2c0625d869c93d7 0x2972583c19f0625 0x29c5034b0981d6) (w 0x189430d4a078152 0xec42614b0b8822 0x2c9619886b28763 0x1b3c0b3c16709d1)) (q (w 0x2cae1ce83e8964f 0x80c10081990385 0x80c0cc82009663 0x2f4a599c0a70146) (w 0x29d43b54b738dd6 0x6640df4b9d9082 0x22261698888974b 0xb9c355850b16c5))))) (q (q (q (q (w 0x239c1728aee96c7 0x23bc2fa85e71196 0x28e05380a316c6 0x232c473899511ad) (w 0x18c2fa85e70be6 0x2e5c56f88ca932b 0x2b7e4ca88ef16a2 0xba45a08b330385)) (q (w 0x2b7c47385eb1196 0x194051899511de 0x61c5ad8b3e80cb 0x19446f8565118e) (w 0x232e2b28b788147 0x19e03185f500cd 0x19a4cac2390511 0x19e47780a30c8a))) (q (q (w 0xe1a56fc4410b35 0x2c72599c23b047e 0x1aba033c8ef00ce 0x159424d84e5187e) (w 0xf143e284e4963b 0x126c2b280630bb6 0x8407e8dba9683 0x2d040438b6d003e)) (q (w 0x61c27180a30c8a 0x1aba5a0c8db118e 0x18945b1c5951762 0x239c5b988f30d16) (w 0x191405480a716a2 0xb9c5bc81ae814f 0x22c46d80a71682 0x28c0338089010e)))) (q (q (q (w 0x21e46381870aca 0x2f5403189d919c5 0x19c0518645010e 0x2d445c1408789c6) (w 0x2f1404388d700ce 0x237a033c08711ae 0x1b32032c06700ca 0x7c07240679746)) (q (w 0x19456088f6810f 0x1ba4503406380c6 0x18a044c06511ee 0x18e04488ef11a6) (w 0x22600e819910f1 0x23da045c06317ad 0x22c37480650e02 0x2fe2045c06511ee))) (q (q (w 0x2e7c03288f70e0a 0x236c045806311ce 0x239c5fc8b9e8117 0x2e7a032c06511ee) (w 0x2f8447380650a1a 0x18e045806311ce 0xe041c3825d0511 0x22e0e882c480cb)) (q (w 0x1872051c4b51431 0x1e2c19b40a7844a 0x97619e86c48153 0x1ac2380c19b037d) (w 0x15a442747058646 0x213e1918c1c8f17 0x2aaa463c01d01c9 0x235e27688d3941e)))))) (q (q (q (q (q (w 0x10ba46dc3670589 0x13c435243a38746 0x239e2af859291bf 0x2ca2477c4ad0d39) (w 0x2a2c5c348f382fe 0x281e3a287c291ef 0x259c4c9846512e5 0x2b7600c8adc9433)) (q (w 0x260a54cc0631531 0x21d2594c92103b2 0x18c00b801b0032 0xd6060803490eb) (w 0x6400b801b0fb5 0x11cc20747db80c6 0x16bc6a34b418816 0x177e0cd85de96a3))) (q (q (w 0x20a595c4791655 0xe346a6408384e2 0x2dce3348c5896db 0x2eb25c1c5b71b81) (w 0x198c6ae4b978b66 0x2eb62d78cee973f 0x365a4dec69b1379 0x21dc6644bbf85a6)) (q (w 0x289e1498a26978b 0x356a02dc6c700b5 0xac0354bcb807e 0x2d5e2518b5680d7) (w 0x153e2a780710aa5 0x154e031814500e9 0x246a02dc29f00b5 0x10c1664bd38bd6)))) (q (q (q (w 0x31c400c8017008a 0x25ba5eac0630b0e 0x2b725ebc6270cb2 0x2efc4814add80c6) (w 0x2f8607d850097b7 0x27ba62cc27915b9 0x9b41004cc982ea 0x33e634c890c99df)) (q (w 0x102c206844d0785 0x35362f589229a8f 0x6400d80171029 0x17a44ac4d5b80c6) (w 0x365e33786de9abb 0x37062c2866d0db9 0x78a6cbc36d1b2d 0x377e1748313033e))) (q (q (w 0x2d2a6f0c14f069d 0xb126f1c0d505a6 0x359c5864de583aa 0x114c2ab4d67830e) (w 0xd2c29f85370292 0x2f4e5e989769bcf 0x37a64988889120d 0x2bce031801715e5)) (q (w 0x155a6f5c0c10259 0x5240964ded80de 0x244a6f7c53f0a6e 0x358c3574df18366) (w 0x10c26fac49b1be7 0x17a44944df78892 0x99c2348afa9bf3 0x1dc436786cb0a3a))))) (q (q (q (q (w 0x2adc45b4afb9436 0x17ac4884dfb8fd6 0x37fe45b89269bfb 0x1b4a385c70b1605) (w 0x1c2a700c79d107e 0x286c5e34e038c8a 0x2f1c55b87ea9c0b 0x382602c89269c0f)) (q (w 0x13a68bc4711a2d 0x12920fbc06303ee 0xed40a083cf0c66 0x139435786b302c2) (w 0x29345e18b4716be 0x20fc4228b2f14ea 0x15944e6849b1082 0x382e6798836894b))) (q (q (w 0x24a207bc0f70119 0x179c4984e0d8be6 0x384613f82009c1f 0x384e1b7836d035d) (w 0x24ca70ac2e111f5 0xf6427f4e178c8e 0x386e09183109c33 0x176a70ec6450d99)) (q (w 0x5bc6f54e1f88f2 0x388633986e29bd7 0xf9c711c01f01f9 0x389e04980971c4b) (w 0x8a2714c0f90599 0x10ba214c0210852 0x349a715c479073a 0x1afa693c69b02ee)))) (q (q (q (w 0x89a6b0c0631ac2 0x186c30f85b704e6 0x5c00d87d29c5b 0x14f2717c0630032) (w 0x5e46284e318a82 0x38ce0a48dea98a3 0x12d429f80a30a6e 0x177271bc47d1c6b)) (q (w 0x18c16485e11992 0x18c00d8d129993 0x18c31d861c9a27 0x35c60318d709c73) (w 0x38ee6908db70fd5 0x38f612a82530575 0xcea71fc1530699 0x28bc6e5433b80c6))) (q (q (w 0x115422b84de9c83 0x31641664e438d36 0x31c44094e458dbe 0x18c2c385850032) (w 0x161c2c280169c8f 0x2fb2723c0631c8e 0x2fb603185810b06 0x332e031801b1995)) (q (w 0x70a724c2530571 0x150403a4e4b84a2 0x187a726c0630a8a 0xf6c54c4e4f8c6a) (w 0x394632f8ac10bb6 0x6c00c80470bc5 0x394e0318add002e 0x39564be8dcb1325))))))) (q (q (q (q (q (q (w 0x198472bc3db0bc5 0x126c6c286a09cb3 0x1c3e031870e9b0b 0x217231dc0630c75) (w 0x18c03a485d80c6 0x27be03189ee80eb 0x13a028c06300a1 0x18c430404f80c6)) (q (w 0x996031826490c3 0x2062438c06310e1 0x18c3e4481980c6 0x26c603189b08f93) (w 0x26ea607c063181d 0x18c63849bb80c6 0x6e031801a98e3 0x6200bc063002d))) (q (q (w 0x18c4df401980c6 0x280e0318a02937f 0x2b82539c06314e5 0x18c5724ae180c6) (w 0x2b9e0318ae695cb 0x35a2008c0630021 0x18c6d64d6980c6 0x364e0318d929b5b)) (q (w 0x35aa6bac0631ae9 0x179c5fa406380c6 0x196c32e801697eb 0xcfc10c830a9ad7) (w 0x396e097807502e2 0x246272ec3cb0f79 0x306c0e88e5f85be 0x12b425984b10046)))) (q (q (q (w 0x3242730c6a1059e 0x26ec12e4e638372 0x8c0e98c909ccb 0x179c4b684b30962) (w 0x189c4f84e67895a 0x1b2a4f8c5a1166a 0x25b2734c6c71962 0x39a432286470bba)) (q (w 0x398440d8a1b0d36 0x8c112896f033e 0x39a625684b30962 0x2f461b38bd10dc5) (w 0x26ec735c6e71ad1 0x12cc25880230432 0x39a62568e6912ea 0x39a4736cb0312e5))) (q (q (w 0x12c4011822512de 0x207452684ad0966 0x18943574e699cc2 0x1a6c581896f0c3a) (w 0x1ac41b58c3a9cdf 0x19943338bd70032 0x12cc25880231cde 0x398440e8a4d095a)) (q (w 0xcfc4dd4bd79cd2 0x1b9c73588711877 0x12b45eb89731cdf 0x5bc60f896c97af) (w 0xd044b7812f0c8e 0x191418583131406 0x31d451e86cb06a2 0x12cc25880230d36))))) (q (q (q (q (w 0x12b44ba84af12d6 0x187432b8c6a9ce3 0x2cd4358896f0c4a 0xd4465886ce9ce7) (w 0x25cc73983150616 0x2074526869b1ce2 0x39a4730881b1436 0x2f5e2568bd712ea)) (q (w 0x1d2730c4131369 0x39c61a08e69867e 0x4ba739c0e30571 0x1b7a73ac31102e2) (w 0x2c6c4964e778ce6 0x1d3a73cc1a70372 0x1ddc1498b1b0b7a 0x39ee30189028b7b))) (q (q (w 0x39ec73ec2e11205 0xd5c51e88470e12 0x26dc3628975062a 0x12bc4b58bd7127e) (w 0xd0c15c4e7b895a 0x16f44204e7f8376 0x692740c357147a 0x26e412382511cce)) (q (w 0x39fc4968e8112ea 0x1a6c73d89bb09a2 0x12cc25880230932 0x12bc4b58bd7127e) (w 0x1e0c17d44d1895a 0x275c4ba83570b7a 0x8141158c3904e6 0xa4c24c869b034a)))) (q (q (q (w 0x39e22dec93f062e 0x17d42de891914ae 0x8c24c82931cce 0x2f5c49f84b30962) (w 0x18d44b785a10c82 0x39ca2dec4ad09a2 0x16f449680111cc6 0x8c268863f04ca)) (q (w 0x134625684b30962 0x25b2110c2210031 0x1a6c2f38e671582 0x22ac49f45bd895a) (w 0x177432b896f17ae 0x179c4b6869b1cce 0x134625684d112e6 0x1344455ce051059))) (q (q (w 0x399c4b685dd0c8a 0x2f5c49f869b0bce 0x134625685bd12ea 0x16f62ee85c10bc1) (w 0x1afc2e0c63f0021 0x6e41594a578d86 0x1afc2a5801097af 0x14345fc4c398d82)) (q (w 0x21c42e08c389c0b 0x306c0e880449cc7 0x39ce286875a9ccf 0x2892626c33f1899) (w 0xba40274a258a12 0x188c41480829cf3 0x109403a4e7b8d36 0x2bd473fc5370246)))))) (q (q (q (q (q (w 0x39fc29c4e81895e 0x2aac1bb85949cff 0x29f450d8bc30d42 0x1594419882d106e) (w 0x3a165ad8aaa9d07 0xdce2b2837306f2 0x2f0c743cba71555 0x1a8440d88251436)) (q (w 0x159474186b306e6 0x3a0e0ec82c886e7 0x2ff436f866515e5 0xede32783b69d13) (w 0x187c30d81a3044d 0x3a2e54f8596844f 0x3a3632e828d0d15 0x1412747c3670dc5))) (q (q (w 0x2bca638cc71096e 0xb12748c6710ce6 0xf9a749c1e106da 0x1bc0df4e9588e6) (w 0x10a74bc87901ce 0x379274cc5b30b62 0x36ac3934e9b85ca 0x2b40794dab863a)) (q (w 0x7845708504815b 0x5c00c80229d3b 0xc5415a4e9f8036 0x643388c5e9d43) (w 0x11a62fc1df0b66 0x3a8e1f183e5002e 0x622752c2e51841 0x93e3478687049e)))) (q (q (q (w 0x3a9e330866315e5 0x3aa607c84b90a09 0x120c0bc827b0031 0x5c00d88109d57) (w 0x5e4241827b1d5b 0x3ac607c8e989d5f 0xf8c2f24eb39426 0x3aae7558eae9d6b)) (q (w 0x10a6dfc36f1b7d 0x38a47488e991d6a 0x5a757cdbf059a 0x3a4275bcea90b0a) (w 0xf8c0234e9181f6 0x395e3388e569d73 0x3aee00d83df18e1 0x3ada6dfc1d11b7d))) (q (q (w 0x39275bcea90b0e 0x6a75ec4dd10ca 0xb3275fc36d06de 0x141c70c4ec183aa) (w 0x275e33389d69c33 0xbf2761c7470225 0x1c1619187051a4a 0x16c475d82c30bc9)) (q (w 0x317c7518e530122 0x1b5e1b6836f0dae 0x3ae463880450599 0x1b8c7108e91183e) (w 0x176471446d78dae 0x3a8a62fcea90dc6 0x3aa462f836d06de 0x1b5c5b74c5f803a))))) (q (q (q (q (w 0xdb472946d798be 0x161c32f86df18bf 0x38a2692c6d70b0a 0x2e5a714c01703c2) (w 0x7841668eaf09fa 0x349436c86d517aa 0x2e5e36b86d58b0a 0x8a25eac5f519d1)) (q (w 0x5cc1898c51048e 0x34962c28adc99d3 0x3492748c6e71cc5 0x51c0984d258b0e) (w 0x3ae61ee85e29d5f 0xd8239ac10d0e69 0x19a437143618f1a 0x3aee14d87248f1b))) (q (q (w 0x2d1c261849d12d5 0x196c32e8af29d8b 0x32451982a69d8f 0x2e2429e4a3389be) (w 0x1b02764c4af18da 0x3ab2765c3430c82 0x12ec0f34ead8032 0x5d40b7831283cf)) (q (w 0x386e19d8e1a9d9b 0x3b3e30e86371362 0x1a72768c56512e1 0x15944b64ed38b66) (w 0x264c2b289729dab 0x3b6617582b29daf 0x14ea682cd051311 0x126c49e4edb8b02)))) (q (q (q (w 0x169c4b04edd927e 0x1644a44edf92c6 0x3b8e0a2812c9dc3 0x3b961b7836d0031) (w 0x3b9e13d82730c39 0x2584774c5eb122d 0xda41b580189dd7 0x87e10f81a49ddb)) (q (w 0x3bbe4ac85ed1309 0x20ba778c4f507cd 0x1cc1a64ef3865a 0x20c44914ef580e2) (w 0x261a77bc949126e 0x3bee4ad8ef98bd2 0x24f2771c0bd1dc5 0x191c4c24efd80b2))) (q (q (w 0xe541f34eff9316 0x6c00b88be9e03 0x385c4984f038af6 0x3c166f889269c2f) (w 0x3c1e5c483970121 0x2c8250bca1710c5 0x41442b4b218526 0x24d414982fc820b)) (q (w 0x12f46ed4857928e 0x3c2600b847b1bb7 0x3c2e13d8c731c59 0x5c404684bd0a71) (w 0x3c0e25a8f029e1b 0x4b2787c33b0571 0x14fa788c14902e2 0x3c4e04a81711712)))))))) (q (q (q (q (q (q (q (w 0x232788cf110a7d 0x3c560ba8171018e 0xae278bc2e5056d 0x252a78cc15102a6) (w 0x10b47884f1b80b2 0x24d2788c4bb003e 0x186a78ec9471702 0x24fa78fc5290db6)) (q (w 0x5d45794f21967e 0x3b1c215861e9e47 0x36c476a4ec795e6 0x3c4e0bc8f129e4b) (w 0x25ba793c57b15e5 0x8743104f298aca 0x36661b18d989e57 0x12bc5128f270a05))) (q (q (w 0x1acc5818c029e4f 0x3cbe00e81be9e5b 0x24da798c0170259 0xd5c4a24f338366) (w 0x3cde1ab89489e6b 0x32d41df84530a6d 0x255c2fb89209e73 0x3cf60f082cc9e77)) (q (w 0x180a79fc1731dc5 0x3cd45554f41994e 0x3b8c15c4f4392de 0x3d1e66a808c9e8b) (w 0x3d2629b8f3f0a79 0x1a7407c85b70085 0xb127a6c5031e97 0x3d1c03a4f4f85da)))) (q (q (q (w 0x18827a3c11d024e 0x18727a8c5b70436 0x2e227a9c5b70442 0x1b8c29b8f5588fa) (w 0x3d662f389849eaf 0x1f6a7adc1b70349 0x9d43104f5d8bce 0x2ec0214f5f8c36)) (q (w 0x76e0ed82cc9ec3 0xaca7b1cb051285 0xb5449c4f6585ca 0x3da62b2893e9ecf) (w 0x10ac6de4f6b86ae 0x3c865e38f209b7b 0x264256dcadb12d1 0xd5c4a14ed19da2))) (q (q (w 0x3dbe06080429edb 0x3db27b8c47f07d1 0x2bcc1654f738c8e 0x3dcc79a42cb95ba) (w 0xd5c49d4f738d9e 0xc7419689269eeb 0xc7455789269eef 0x22ac52d4f798d66)) (q (w 0x3dee5118b469157 0xadc34e819d1095 0x20c44984f7d85ce 0x2547714f7f923a) (w 0x3d247648b891f03 0x3d846dd4f83895e 0x3e1e0f082c49f0b 0x250a453c097114d))))) (q (q (q (q (w 0x627c4c9130bd6 0x17d448f421f843e 0x8941894f8b9312 0x3e3e0c389069f1b) (w 0x1792799cf331245 0xc4a7c8c47f0906 0x126c64d4f938252 0x73e0e7827c9f2b)) (q (w 0x227a29ac535179d 0x1ba45fe4bcf917e 0x36f47af801a9f2f 0x1a326dec4bb05b2) (w 0x260a7afc4750906 0x2c127ccc9570bd2 0x75413e4f9b8936 0x1b141dd8e689f3b))) (q (q (w 0x24ac0d989169cd3 0x3dce7b986ca9f3f 0x3d127d0c2ed058d 0x3cd46324f458e1a) (w 0x262c48489331806 0x3e8e2d0898a9807 0x3e962c08f970035 0x3c9a7d3c5f71245)) (q (w 0x19644cd4f278a12 0x3ea655789329337 0x24d27d5c56512b9 0x4a429f4fad865a) (w 0xd3a7d7c4bb0036 0x36641864fb184a2 0x37b60398dec9f67 0x39327dac4270035)))) (q (q (q (w 0x194c38e4fb79aa6 0x3eee28984d89f73 0x367e00d8af31b3d 0x332a7decb2b0a09) (w 0x11242ab4fbf802e 0xc3429f8e4d02a6 0x3f06095883b1aa6 0x1b327e1ce4d09bd)) (q (w 0x4a400c4ab99572 0x3ca27e2c31304fa 0x286c5338ed51b62 0xd941b180189e53) (w 0x3f262c089e09f8f 0x1f6c66585ef1a25 0x2aba2f7c36906d6 0x10c46ed4c3f987e))) (q (q (w 0xda400b85ee9997 0x393457a45ef86d6 0x3f367268c6c9f97 0x3f0e25780e31f85) (w 0x315e7e58e4d18ad 0x210a7e7c1490a7d 0x2f1c4934fd19006 0x3f560708d909fa7)) (q (w 0x3f5e16f82e111f1 0x3f6607c83d5008d 0x2c0a591cb231261 0x32246c84fdb949a) (w 0x3f7e19583809fbb 0x1d2380c2450e01 0x2c943894fe1843a 0x3f8e2b4856b133e)))))) (q (q (q (q (q (w 0x3f82415c5b51055 0x3f86186830b0246 0x1b1264fc327193d 0x125422c4fe58022) (w 0x164c11787e29fcf 0x1f8e43084c50b2a 0x11627f4c0171a25 0x109424a83bd0a82)) (q (w 0xcec7f04feb8c6e 0x3a067268e809fdb 0x267c246817f0b2d 0xd941b18fbe9fdf) (w 0x3fce65388b69fe3 0x1edc4cf848d02f9 0x280a0bec0610e26 0x354c7e54a038b6e))) (q (q (w 0x1ecc7f74ff58252 0x164c389845f1fdf 0xb743014ff782ca 0x8740de82569ff3) (w 0x1d27fdc339051e 0x48c29f4e1b9c36 0x10940a880749ffb 0x40062128b829fff)) (q (w 0x250a801ca5b1275 0x10b4414500594b6 0x19747a950078b6a 0x3d4e2db8dc50032) (w 0xaca804c0910861 0x1b32805c339037a 0xc9c64f87111f72 0x3fea64fc5690ad6)))) (q (q (q (w 0x18c43574fb98c72 0xa8e15184c69ff7 0x166a806c1d515b9 0x253a807c0a1013a) (w 0xa4c49650118aca 0xb541bf5013927e 0x42c5905015862e 0x406625784d8a02f)) (q (w 0x31ca80dc01d01cd 0x3642639c9b10cba 0x1f240a3901d9d92 0x21c450686bf04ca) (w 0x2d9429d501f8a86 0xa4c3924b658a6e 0x9ce139830ca043 0xbec18083550229))) (q (q (w 0x400631b90008603 0x3aee63e8ebb0ddd 0x408e47e8a5b1219 0x399a812c5b70349) (w 0x3a02733c4bb097a 0x12d473350279052 0x40a616a89309ccf 0x31fa815c12b0121)) (q (w 0x1e6c6d8502d8d2e 0x40be067806a8f37 0x1f4a818c017102d 0x296c49f503394b6) (w 0x12ec415503592e6 0x1b7c7e48ee49057 0x400e8018958a06f 0x3f0a819d0331029))))) (q (q (q (q (w 0x10b46de4fc380de 0x6c8194dbd8b6a 0x17d46895033802e 0x280c0474d13802e) (w 0xdbc6ad503986d2 0x40f61b686dea077 0x2d3e798801b169d 0x393281fc49b2041)) (q (w 0x364442582b70376 0x3ede2958fb6a083 0x39161b38e891c89 0x3efa744c51309b9) (w 0x410e1b7836d1f92 0x3712822c6590db9 0x1b9c8224dc59362 0x409e2159026a08b))) (q (q (w 0x10ac6e28fcf134d 0x36440b88ee29f9f 0x112429f504795ea 0x412e0a3834ca093) (w 0x3f02826c6670595 0xdac0468fc1897a 0x414682186dea09f 0x2d96038845716c9)) (q (w 0xd324e5c4251395 0x40ea42ec85d048e 0x20a281dc6e104f6 0x120471b48298856) (w 0x31763368c5c9c6f 0x1d2829c1bd1ec9 0x14fa82ac251028e 0x25400f8427025a)))) (q (q (q (w 0x41660c38908a0af 0x23f282dc47d0861 0x417649e89271bc6 0x245c48c903f1221) (w 0x247648e891f0b4e 0x40ba668ccd112e1 0x18f47a8502f81ae 0x14fa81fc8610a5a)) (q (w 0x3efa719c5371c66 0x17c448b505f93c6 0x191c4b45061929a 0x191c4ad506392c6) (w 0x191c4b7506592aa 0x2cac719506792ea 0x191c790506989fe 0x16d47b04f219e86))) (q (q (w 0x16347be869d1b76 0x41a4280506b85ce 0x6640225069896a 0x41be2fb8918a0db) (w 0x41c6125824d0571 0x41ce4b483b312b5 0x281283acf611095 0x23c5a750778086)) (q (w 0x1a6283cc08d0122 0x243449b907b9e6e 0x41f64a489671326 0x24ea83fc5e912b5) (w 0xd4458450818bd2 0x17062e086c29613 0x1bac765886114ad 0x42162f58912a107))))))) (q (q (q (q (q (q (w 0x250a843cd0f0985 0x329c69a508980b2 0x256c2fb8924a117 0x12f482d853ea11b) (w 0x423e611905b803e 0x26144c38ed519d5 0x159467550919286 0x259c4b4895d2127)) (q (w 0x425e46588fca12b 0x3c6c704893f127a 0xb9c174909980b2 0xba45699088a137) (w 0x36dc69a508985ce 0x25a4480892b1ef2 0x1a6449b509d92ce 0x28fc844509f921a))) (q (q (w 0x4012844c6a72136 0x261c7b6890716f6 0x23f25bdc943130a 0x126c5ed50a196f2) (w 0x2f6e7bc88330e9e 0x25cc76b8b791219 0x23fa852cbdb2147 0xa4c5df90a78bd2)) (q (w 0x264c79b8cf8a153 0x42a684e90a919f3 0x3de4855c71f1111 0x42be4a488fd215b) (w 0x24f2854d0a9127a 0x427449e5095a12a 0x42c61748058a13b 0x42ba859c88911f9)))) (q (q (q (w 0x243a84ed09d2162 0x2541f650af977e 0x7b413b840906e2 0x113c0df8a0514ba) (w 0x7400f80bb08a6 0xacc0a880e70aae 0x7b66f68e3f056a 0xfb64969093126d)) (q (w 0x42961f682932149 0x243c49c8293177d 0x167c852d0a51326 0x42d6287909503da) (w 0x12945bc81ed1bfd 0x252c4a488fd0aca 0x42d443188d1127e 0x7b684a86a30a1e))) (q (q (w 0x3c6c7049097127d 0x1aac17382e900b2 0x7b684481ed212a 0x346c5348bcb09c9) (w 0x194c1ad8b2f14ea 0x3de43658aab1066 0x252476e8565094a 0x218c468893f1296)) (q (w 0x2fa40f65097a12a 0x9dc04a837097d3 0x3e444083e9140a 0x544073801f1d52) (w 0x277415a43e9856a 0x17a483249dd8d2e 0x14147b0837ca16b 0x163429f8b2b085a))))) (q (q (q (q (w 0x277417e810b216a 0x20cc4168b2f0efe 0x12d418e8a5b1156 0x1a8c285835717d2) (w 0x42246f68e3f03da 0x41fc0f6850b1aba 0x37e2595c1ed0a16 0x142c5958be9a152)) (q (w 0x7b4285908103da 0xdf40ce869c9657 0x113c2ab81511e32 0x2b4c1ea8497081e) (w 0x37b471f82eb1aea 0x2cac35584b509fe 0x2cac35590b103da 0x2b4e175908483db))) (q (q (w 0x7b4569909d124d 0xfa20f6cb2b0d56 0x37b471f86a30a16 0x2cae1678b7a87d3) (w 0x25846f483e90d56 0x40144198b2f2122 0x7b684481ed130a 0xfa605e814501cd)) (q (w 0x12ec60d906d10f1 0x6f48254879897a 0xfa415b82b51efa 0x7b443c8b7b8a72) (w 0x2dee25a8b7a9837 0xad415b8ef520a9 0x2dec60d4d7587d2 0x425c4934b7b83da)))) (q (q (q (w 0x2dec84a859f214a 0x22dc63b883e9837 0x306e60d90909bd3 0x20fc41c8c9f116d) (w 0x1e043b786310c66 0x14e408587410e0a 0x2294495829306ae 0x1c1649e886b11b2)) (q (w 0x2dec355850b17d1 0xa4c85747419836 0xa4c5df89068edf 0x26145f4c9611262) (w 0x1d065bd87411286 0x1c144b44b7ba136 0x249c69088fa8e0b 0x20e438482cf213a))) (q (q (w 0x22244874c1b9ef2 0x2cbc60d8939193f 0xb9c3828f791066 0x2dec25a874103da) (w 0x427c1758d4c83db 0x25244b389931e6e 0x1d04595874103da 0x1c161498df483db)) (q (w 0x14fa3a0c9f512c5 0x4084208810b0932 0x24f449587411642 0x20b43bf88351006) (w 0x384c4448c248e83 0x20cc597874106de 0xdbc74f474186a2 0x5d47de853e9657)))))) (q (q (q (q (q (w 0x12d42858d9f02e2 0x2f7c3a08f2c96f7 0x27b43338645156a 0x7b437486e11f92) (w 0x7b437486a705ce 0x1ba47e489ed2076 0x2fa44a141ed83da 0x2fa6837894e8e83)) (q (w 0x306e48985f71275 0x5560aa816d0149 0x34d4653cca71555 0x25a4495890106ae) (w 0x1a044c64df992ba 0x20b450d8f2115b6 0x1c7c58746819066 0x297a790c9071702))) (q (q (w 0x1dbc4a54a5f894e 0x42ca3b7c9391326 0x300c3238fd31156 0x20e45978a1b0e12) (w 0x1dbc7bc8833105a 0x1dbc4b44c038e82 0x3f243338b7a8edf 0x1e6a5bdc6dd0dc2)) (q (w 0x258c18e8357030e 0x1d04601893d1202 0x36dc69047418ede 0x1d1c08a4d2194b6) (w 0xa9c81087729efb 0x35440783170b4e 0x1f6c01888170936 0x3a7c61280171c5e)))) (q (q (q (w 0x384c75f836f1dca 0x420c7e486a7059e 0x1b8413d8bdd208a 0x26b60f689ad0dca) (w 0x11e423881f70811 0x14ec5f2850f159e 0x51c35386a50786 0x1b0c132863f0976)) (q (w 0x7de37586bf15ca 0xf0e34884770521 0x218413286c1049a 0xb3229dc5470a92) (w 0x24c13d827901fa 0x1a2423b8675211e 0x218413286c1049a 0x1bac0fb85470a92))) (q (q (w 0x2b920fbc9ad03da 0x7dc25a8a3f0a76 0x42620fbc1ed0dd6 0x283429d8a3f1776) (w 0x7b4375908303ee 0x3f6427f41ed935a 0x1e720fbc50b0a02 0xd74590427997be)) (q (w 0x23fa1aec357178e 0x23fa29dc9291a6a 0x26b67ba89290d32 0x2792567ca4f1591) (w 0x2602572c6e72086 0x384c4f24fbd8bce 0xdbc5a74fd393c6 0x40ee2b28c349fb3))))) (q (q (q (q (w 0x59405a88691949 0x11942d485ab10ae 0x29d43a787811786 0x22dc420883f108a) (w 0x126c149831706ae 0x25c449a89911da2 0x21fc45c898312ca 0x16ae2f389868b53)) (q (w 0x410e1ac86530da1 0x159c825c17f0b29 0x27404f83868acf 0xd540bf8a7aa0ab) (w 0xa4c6b18b8094f7 0x18e12a80629ac7 0x30a1cbc3970fad 0x1b6c75540c389f6))) (q (q (w 0x1b6e21d8d8889f7 0x3bc2214c0970851 0x150c80c47d788fe 0x29ce2db8a729b13) (w 0x38c2570c1e115c1 0x12b470c4e31895e 0x2cb62d98b2c9d57 0x20ea778cf1103cd)) (q (w 0xda44eb4f099e12 0x406633790389e23 0x213a639c06f18e5 0x15f471a484f8526) (w 0x3c360bc8f0c9c6b 0x3f3a7c1c4d71f05 0x24c6744fcf8b02 0x33de1e78cf699d3)))) (q (q (q (w 0x335a099ce5b0265 0x27c6a04cd785a6 0x4fe07f813e9a83 0xc920bec0ff02f9) (w 0xa4500432588da 0x396e07f8ff69403 0x148a026c2d30099 0x5e46744523893a)) (q (w 0x3c0e2bf8f0299d3 0x4ca43cc4b510f1 0x12745004133803a 0x396e01f8e5a9403) (w 0x2c827fbc0d70989 0x2bfc485435586aa 0xa4c24d87250ee6 0x251c4b88965062e))) (q (q (w 0x7b44c1859f03da 0xd4482686dea073 0x1ba448082e918ca 0xa7c18e8831123a) (w 0x20e43bb870917b6 0xa7c7968833105a 0x41362c085830526 0xa4c82686811e59)) (q (w 0x40dc75f90308d03 0x196436f86591b2e 0xa7c5ed50318dd2 0x16042c190310526) (w 0x33ac4b446818d02 0x33ac4ba4bdb8ab2 0x40c424d8d62a063 0x1a062ac868117b6))))))))) (q (q (q (q (q (q (q (q (w 0x24fc49e85592141 0x2eec77446818d02 0x2f6e34089670dd6 0xc5c66b86671755) (w 0x2eae149890d1ab6 0x23e2774c6e91775 0xc5c1498aff1062 0x28342f5891ca06f)) (q (w 0x32643f1491d853e 0x139407f83cf123a 0x1dec37f8a2b1786 0x3ba424d90370ee6) (w 0x1a9c1678a1507de 0x335a3f1c2930dd2 0x3a7c48189d706a2 0x1f8c2878bf8923b))) (q (q (w 0x2eac1498317123a 0x1ba42c185810ab2 0x1f8e81c868117b6 0x16448ec6eb1775) (w 0x1f8c14f8cf9142b 0x1a0681c8bdb0d02 0x23f449e8b79127d 0x1a0681c85590d02)) (q (w 0x20323f1c019102d 0x203600b801b0032 0x2eae37486670dbd 0x1f8e00b801b0fc5) (w 0x1f6c5edc36d1755 0x261a5fcc5830b02 0x250c2ac8bf91bd2 0x1a044b689610936)))) (q (q (q (w 0x2efc6ad4681a072 0x3c7c36f4bbf984a 0x2f7c32c8a0d0c6a 0x1a225fcc6e90b3a) (w 0x2612228c68f08a2 0x25b44b089431e42 0x6546524cd78b3e 0xbec1c88869016a)) (q (w 0x1e0423284e505fa 0x313c420883f14ea 0x2fe44c38f6d116e 0x25b44a18cd7062e) (w 0x167c458896110ee 0x145c34086930d2a 0x243a0cad0390ab2 0x1b9c828439195fe))) (q (q (w 0x358c4c78bed0cce 0x145c14f85a90936 0x25944b889472072 0x6544c1859f032a) (w 0x16a674d906a832b 0x160c2c08bdb0fc5 0x420c84a468183da 0x1a060ca892b0d02)) (q (w 0x1a560d78e131755 0x2f6c5798add1409 0x160c2c0869515ff 0xfb449c469583da) (w 0x1fac0f58bae87db 0x1f1c0cc8a4d03c6 0x126c07584e90d6a 0x29746a482e72062))))) (q (q (q (q (w 0x3cdc4698a18975f 0x120c5d789731326 0x3ac0bb8af308ea 0x301c2ac83ed14ba) (w 0x420c50a43ed914e 0xfb60f6869507da 0xb2e36c8de50595 0x1bbc0c3872901b1)) (q (w 0xa6c14c81650b2a 0x2d1c5af8cff0556 0x29d43a78bc314c6 0x296c4198837165e) (w 0x2df44ee42ab8936 0x1a565118a4d0f3a 0xfb60ca83ed0d01 0x16042c18bdb1c5d))) (q (q (w 0x119434a87c68d03 0x252c6038a5d01d6 0x420c4a48681114e 0xb9c49f893d1dba) (w 0x7b40ca83ed124e 0x160c57f43ed8b3e 0x7b484190910b02 0xfb60ca83ed1262)) (q (w 0x166c0c3818501b1 0x1be43d9872f091a 0xa641d983af0de6 0x2d1c64c8b5f0536) (w 0x20dc5978cd11786 0xaac52d85631066 0x25c424d88b910fe 0x6541f68965128e)))) (q (q (q (w 0x21842e089b68d03 0x263c2e0c6e71d96 0xfb40ca89350d02 0x6561f689830b3e) (w 0x81c1c1817f1795 0xc6405a82ff0462 0x1bbc37b87110e96 0x32643ce829b0532)) (q (w 0x126c45c88ed10fe 0x145c1e6878112ca 0x5944238709165e 0x139423288451786) (w 0x22dc41f884114ea 0x260c4b2849b06ae 0x167c4b889911da2 0xfb44a38983032a))) (q (q (w 0x6562f58920816b 0x203c24d86271be5 0x1f8c00d8e9f0062 0x3bb41b58bdf002e) (w 0x1ba47cb86e1156a 0x640188bbe87db 0x1d2e55b8aae8d03 0x1e3c3da84a50ee9)) (q (w 0x6c00c8e9f059a 0x1f6c3f18add15e6 0x20fa3bacd5b002e 0x1bd47f747b39fb6) (w 0x2d1c5318cff01fe 0x2cbc53a8bc31932 0x126c5578833106e 0x3ff46e246f58aca)))))) (q (q (q (q (q (w 0x222448148d38856 0x28565578833165e 0x2cfc57fcab71669 0x2df68318963065a) (w 0xdac0d783ed1ab5 0xfb63748f970dc2 0x6bc00b86810fc5 0x3f241f685831f4a)) (q (w 0x1a7c05a8f970dd2 0x20cc5978c9e87db 0xa92340c969155e 0x16d45804bafa05e) (w 0x3f045018816977f 0x2aac59f83510c8a 0x25845be8bbf0e96 0x1a0434f80b512ba))) (q (q (w 0x19145014bf987da 0x327e36786cb06a2 0x2aac1d983590de9 0x15dc37acb4714d2) (w 0x20b45978d1b1436 0x1a0424d8aaf1066 0x2fe450a8bf907da 0x2fe6851896694d3)) (q (w 0x2022534c3ed14d2 0x385c7e08a03177e 0x2aac59f83510c8a 0x24ac49b8939094a) (w 0x233442f8931125a 0xfb434f80b514d2 0xb3417481e29013 0x28544ae4a69858e)))) (q (q (q (w 0xb1c6ef82cc942b 0x5cc0bb8179194b 0x2d44048591114e 0x2aca404c3ed0d3e) (w 0x2abc186882d06a2 0x2446ed812b18c6 0x10ac32d89f9177e 0x1a7c05a896116fa)) (q (w 0x2ace1f686811012 0x2cbc68d8a1b0de9 0x126c5578833105a 0x2efc4fc80908deb) (w 0x1bd25bec42b0cb6 0x1a044048ab308b6 0xfb45fc8a1507da 0x1bd6631830c8d03))) (q (q (w 0x10ac5be8ddb0256 0x2aac59f83511c2e 0x24ac49b8939094a 0x233442f8931125a) (w 0x2d41f688090d02 0x99436043ed8d3e 0x35a42a385491ce2 0x2d41f686818dd6)) (q (w 0x10b431143ed8d3e 0x19bc11190190b6a 0x28562168fae9013 0x3e340498583209e) (w 0x4ac6ce4ab38252 0xdac55948099012 0x1cfc3bb804c9567 0x2e345354bf9965e))))) (q (q (q (q (w 0x378c69b876a99af 0x60e0c1859499f3 0x34de34e82e91ccd 0x377e2c1836b0dc1) (w 0x264a6f4cbc302c1 0x354c1144e13955e 0x2b7457989c09c2f 0x1d40918fb29383)) (q (w 0x11483b4e678676 0x1d2776ca6b177e 0x61c48749cb9396 0x19741118ece9e3f) (w 0x3bb677683ec9e43 0x1dd2428c49b10a1 0x2df4408808f011a 0xd9407a8a5c8eeb))) (q (q (w 0xc140f58d4896fb 0x18c0638ec70d16 0x11d47848d6b0562 0x5c095842b0a7e) (w 0x7ac5024ec796fa 0xad43088f610d16 0xbac2da8ec711d6 0x10ac29f84751ad6)) (q (w 0x2df400b812b0d36 0x187c1828a5c83d7 0x3b6415b80631ec2 0x5c784842b03d6) (w 0x2df46b582eb0b6a 0x7ac1b185a883d7 0x420c34f80b50eea 0x3bb41f685b50d36)))) (q (q (q (w 0x7ae776869b20d6 0x400419d45a987da 0x196c00c81290622 0x16dc1128f211d9e) (w 0x3f242c189c08eeb 0x16a440486e9156a 0x1a7c05a83ed0eea 0x1e940c9843c8b53)) (q (w 0xf3438a87110e46 0x11942728165016e 0x211453a87ff1786 0x18ac3148841107e) (w 0x3bfc67b86cb1936 0x264c76b88f11316 0x139238ac49b1106 0x1f1c3ef90431cb6))) (q (q (w 0x23a434a89cd094a 0x18c4319856510f6 0xa7c38a88b30c4e 0xa7238ac49b17be) (w 0x181c05b83cd0326 0x29d43ff846509ca 0x326c81d8841107e 0x3b5c45e898b1dfe)) (q (w 0x1c8e24d88831326 0x2c7658e85cf167d 0x14fc183803514b9 0x16e42ca83a50ab2) (w 0x243c43c8d37030e 0x32415b81b9163a 0x20cc59789dd16be 0x1a5435787df107e))))))) (q (q (q (q (q (q (w 0x2f7c14f87231bea 0x2eec37487150936 0xfb42d4908305d6 0x145c34f80b505de) (w 0x11945848aaa93bb 0x261434a87c7107e 0x1ba44ee8b09930e 0x420c2d48bdf1776)) (q (w 0x277624d83ed05d6 0x172a58ec6e916b9 0x15943854b7d96da 0x418c4b189671a6f) (w 0x2c744ee896112d2 0x27761f690830b52 0x2c4425818d0539 0x2d1c5af83af0192))) (q (q (w 0x1f1c5978cff14c6 0x37d435786951066 0x2f7c14f87150e46 0x2c2417385170936) (w 0x1a7c05a82ef05ce 0x16a424d89dd17be 0x3fa214ec3ed2106 0x3f246ef87db0bd6)) (q (w 0x2d414e8f970dd2 0x277477589dd0d3e 0x2d43ba81ea853b 0xfb20f5c3ed0d3e) (w 0x3f452e45a9a106 0xd447e083130252 0x286c30386cd040a 0x20d441685591006)))) (q (q (q (w 0x25cc58186270e16 0x25bc83385a70b52 0x2d41f6897503d6 0x7ae14e896d0d3e) (w 0x1ba47e48ddf1d3d 0x2d414e81eb1f2e 0x2e7461a41eb8d3e 0x1b3c4e18b5e853b)) (q (w 0x343c58643ed8aca 0x10c02282c88b53 0x295454c82c88e2b 0x220409580f906ca) (w 0xba45df85b70e2a 0x9541a7472397c6 0x27765058de29387 0x31c186814f01d1))) (q (q (w 0x4ac25a80f906c6 0x166454e8c3481d3 0x1b1422c8e709417 0x26042f5891e953b) (w 0x2e761b18de49613 0x15ec2bf80191e05 0x102c1cd8d4699ff 0x35ae0d082cc9a8f)) (q (w 0x74404849bd937a 0x13e426783a10e06 0x2b7438144f98a16 0x37962bd857f09ee) (w 0x37d629f8df70a71 0x37de27b900d0591 0x396e5028a9914b9 0x23ea4d6c9ad1275))))) (q (q (q (q (w 0x2fe45fb4ec78c06 0x17a445088671252 0x7945f38d5d214e 0x2e746f24867923a) (w 0x281c6f14be785d2 0x241c49889851112 0x3ac48e886712c2 0x13e425a8be70a0a)) (q (w 0xba43558723171a 0x26a2433c1eb17c6 0x61c2cd80a107e6 0x2f0c2e9803f06b2) (w 0x1acc41988370fea 0x15ac3668d5d214e 0x1acc526883f0d96 0x26742e543f39aba))) (q (q (w 0xecc3138b030ba7 0x25844a989851302 0xc5410081c707e6 0x121415a86450cfe) (w 0x10dc20e849101ce 0x6f40dc8e6700e2 0x116c43386b5034e 0x2f9c28280fb1b3e)) (q (w 0x1aac2ce8b8d09f2 0x12d45dd8be30e46 0x7ac02882e9173a 0x42ac55740e7923a) (w 0x13e65818fa887e7 0x3bea35ac83f149a 0x15645ba40e781ce 0x1fd631389328e47)))) (q (q (q (w 0x39c433c50b0eb5 0x622073cad503d6 0x2676348868704de 0x7dc5e780e919fd) (w 0x142c25a858d177e 0x111466c40e983d6 0x13f429b8de70862 0x68c18589bd18c6)) (q (w 0xf641ea80471f8e 0x39e40748d470b8e 0x1a0425a8be305ce 0x7ac073850b0d56) (w 0x3a618a8a4a81cf 0x24aa139c2730621 0x300c3a0890105a6 0x2bcc16645c7a0fa))) (q (q (w 0x31cc1b8874195ba 0x1bac50688610a52 0xba46fb86aa937b 0x23f25c6c57f0af6) (w 0x382477e805907e6 0x15ec4de8b8d1dc2 0x7ac07381ed0afe 0x1bac48e8c00937b)) (q (w 0x39c4de85c703d6 0x396c27b86aa8b8f 0x7b42bf857b05ce 0x39e2e381eb01ce) (w 0x408a0f6c5e91309 0x40144c245c796ea 0xa340ea8200937b 0x11c0218504971b)))))) (q (q (q (q (q (w 0x22d447489b4979f 0x17dc7f448b590f6 0x2dec35248e9901a 0x7ac073857d0dd2) (w 0x24c04a8a1483d7 0x3f047c6808c942b 0xb325bdca150252 0x2a641634be3806a)) (q (w 0x70a5f3c2e90e06 0x9341854c0184a6 0x2612601c1890486 0x2adc3584cd99aba) (w 0x169c3034ab78d9e 0x367e4e1830a99ff 0x2e726f2c479080d 0x2bcc5f34df785d2))) (q (q (w 0x396e832895297cf 0x17825f3cdf717cd 0x387a240c5dd0902 0x31642ed4e1f88fa) (w 0x3e4c7294c598bc2 0x399e2ee81dd033e 0x3b3e2d885b3179d 0x3b6600d8019179d)) (q (w 0x3b8602280470bc1 0x7ac2f08b010089 0x31641ce80469603 0x3bae29b85390252) (w 0x9ac22b844f0d15 0x198c09185dd0aae 0x2c041ce8faf0a7e 0x7ac77084bb1dd6)))) (q (q (q (w 0xd3a580c6811f82 0x54c5f24eeb9a92 0xc4c0cf8eeb00e2 0x195c0948d53061a) (w 0x2c045768e670032 0x178a733c68103d6 0x11c40a85651c06 0x2d4440880450046)) (q (w 0x242701c5b10b66 0x12042ed83e103be 0x7ac7018e670cc2 0x2c02733c6811f82) (w 0x12d47678ac51da6 0x7ac3408fc11cce 0x18147e886cc9603 0x2a644f785dc9ccf))) (q (q (w 0x12f477049ef98b2 0x100c0fe4eeb8976 0x2ef68248bbc9ddb 0x2cb210cc2190621) (w 0x23aa77ec47d08f2 0x23ae2ab822902a6 0x2c040f5836513dd 0x14fc1f0902a9603)) (q (w 0x2c043308e1f0bb6 0x318277fc1eb1dd6 0x318c5f28c6180e2 0x2c040ef848097cb) (w 0x20ea580c1eb1dfe 0x380a5dec12b177a 0x23aa701c69b1d9e 0x14fc6f68097083a))))) (q (q (q (q (w 0x380c095883b177a 0x2c0434d85b30b5e 0x1772475c1eb0d02 0x18e430e4b01833e) (w 0x120c2ed4e03843a 0x9ac2ee4ecf88fe 0x385c189426f84de 0x7ac775869c9c2f)) (q (w 0x5e40bb8c1e9dff 0x3b3c77f8aed0032 0x1b2a77fc8eb03d6 0x2bb400c4ba39746) (w 0x3c860498e169e07 0x332a6a3c04f1a8d 0x178a631cc6118c6 0x18c3454ccb83c2))) (q (q (w 0x7640c48d991f27 0x3c242f18e171bda 0x11fc23a84830256 0x227e2c888a7113e) (w 0x1f9450283f3035d 0x11440b808f102a 0x1162d985b11d32 0x11400b83631c51)) (q (w 0x16c4475889f0af6 0x7ac77f85af0b66 0x5e479040458d02 0x16cc2d780450252) (w 0x1160f588eb1dfe 0x1a0633883e10bb5 0x224a3f2c3691c41 0x227e339808f07ae)))) (q (q (q (w 0x3f24453c65f1ca5 0x1140f586e91f2e 0x38861b58f2091d7 0x67c6a44eff8252) (w 0x3bfc186831317ca 0x4a46ef878d0dca 0x23ac04a858306d6 0x188a372c1eb008a)) (q (w 0x3a5c425466b8cd6 0xba46648c2091d7 0x16045524e9783b2 0x3c267bf8942954b) (w 0x402a7bfce0515a9 0x37643114f9785d6 0x2eec7bf4fa5996a 0x20ac7ea808e9eff))) (q (q (w 0x32d47d2861e9057 0x3ece2868a209f4b 0x3f262578f4909b5 0x1027e8c1ad14bd) (w 0x40aa7fec0170036 0x10ac813853f0b6a 0x400625785810cda 0x6a1cac3951e71)) (q (w 0xb2a802c5810b06 0x315a165c5810b06 0xb4447c4c57895e 0x40661b686e2a01b) (w 0x40227bfc6e91efd 0x3ed66f78fb51dfa 0x39da804c6e90d4d 0x3edc7e04e7786da)))))))) (q (q (q (q (q (q (q (w 0x12bc6c484d91d7a 0x377c73b89c09b13 0xd9c6c486a3154a 0x27b26c4c2e71efe) (w 0xdb479e4fc1a0b6 0x16042c180172057 0x150464480bb1f82 0x3dfc26c84dd1d7a)) (q (w 0x1bc7ec4fc1895e 0x12bc62b86e100e6 0x3f667bf8e77154a 0x39dc7ec858311d1) (w 0x36247e086a3154a 0x2a9617382e91efe 0x160c6ed808f1381 0x375c79c85410b02))) (q (q (w 0x3dfc769869d0b62 0x1a726c4ccb5095e 0x33b27e0cf390b62 0xefc6eb90050ce6) (w 0x3cc43518e769fb3 0x1c42a08e311f92 0x16042c18f011fb2 0x2a9465a8d891f82)) (q (w 0x27248048f7f095e 0x27b2552cf7f095e 0x16c41f34d898cbe 0x3f661f385da9f83) (w 0x37d429f839d1125 0xc42817c6e302e2 0x40c67878339048a 0xe025fdcbfb1ca5)))) (q (q (q (w 0x1a047d75039830a 0x12bc4e446818b62 0x22fa824cf7f1f5f 0x12bc7699049177a) (w 0x28941f183e50a12 0x37aa5decf7f0afa 0x38cc2188df500e2 0x1e3460c89eea093)) (q (w 0xf8c5de90490b5e 0x15f44ff8a2507ca 0x38147bf84af154a 0x2ef62578fba954b) (w 0xa2c1488f93061d 0x39342a0852b042a 0x2624313898e861f 0x1b641878bbc9833))) (q (q (w 0x160c32f8bfb1ca6 0x2702187caa50b02 0x3a3c1b386711fea 0x2f5479d46718fca) (w 0xc3e1878670977b 0x1f9479c8cb50d01 0x23c0958e308d03 0x316472988931bae)) (q (w 0x160c7818f010cbe 0xc3c65a86810b02 0x2c844a4430f895e 0x17747e085e28d03) (w 0x407a339c67303ae 0x3cb477b4bfb8dce 0x2ef2718ca8b149a 0x16047298bbd8ce6))))) (q (q (q (q (w 0x3bde32f8aa50b06 0x3a22780cb351289 0x16cc0464f9381c2 0x197c3714fc18b62) (w 0x14dc65a90471feb 0x413677b830f095e 0x14fc0b88ee31d11 0x1b8c1878aa5095e)) (q (w 0x11e42f14e899dee 0x1b8c1b681d91ca6 0x40be04a902ea09f 0x3bdc817904f1d11) (w 0x31e45184e89895e 0x394a63ccf3b1c62 0x31e47c9836d1f6a 0x12bc371902f1d12))) (q (q (w 0x15045528ef7061e 0x38c632f904d0a86 0xe5479c865f1125 0xe5677b84af1c62) (w 0x1e347788fcf1fb1 0x16bc18784af1dee 0x37d2187c3950cd2 0x15f43384395824e)) (q (w 0x32d48234671861e 0x30cc2be84af0a6e 0x38c6338830f0cbe 0x25c1f28ea91f69) (w 0x12bc62f8e898afa 0x197c6198e310a82 0x197c817830f0ce2 0x19c6187857d095e)))) (q (q (q (w 0x1f9481389db1ca5 0x317e33485af0afa 0x24da718d0470f19 0x1a2a754c94914e2) (w 0xa4430e8ef78486 0x151472685411362 0x3bc43348f391c62 0x3f3c2be878d18be)) (q (w 0xc3c33885af095e 0xc5c16a8a32861f 0x94c34546718526 0x2602519c28f0406) (w 0x254a591c5e71646 0x38c62f38c5f8be6 0xc3c5528f99061e 0x1a046698ac8861f))) (q (q (w 0x1a06340893699a7 0x1994778c1291381 0x3cee7478d530cce 0x40a42f682d51251) (w 0x3de44198a7d0d42 0x121c5b345ed9dde 0xa3c0de820296cf 0x3cee1b38f3a9ddf)) (q (w 0x31927c9c5e912ad 0x327649a8857193a 0x187a7dac2690d15 0x3f7429c4ef79dee) (w 0x27e48004fd9895e 0x3d1a7eec66d0856 0x14e4212811d1362 0x3642800c1e70a6e)))))) (q (q (q (q (q (w 0x16cc04740e581ca 0xef407250278b62 0xf5c1d3502f80e2 0x25248108936a09b) (w 0x416e21f8592a0a3 0x392245dc39d1175 0x4082831cfe50022 0x2baa7e8c5a11fa2)) (q (w 0x27ec36d4aeba04e 0x19c44a146db96da 0x61c58c49fb9262 0x11e41ce8df49633) (w 0x334e6698936a0cb 0x3b02836c4110a7d 0x35fc4a1507786da 0x37ba6bfc9851262))) (q (q (w 0x392283fc0950856 0x19bc2934e4980c6 0x160c2c085b70032 0x27164e288fc8a4f) (w 0x2ea612a82531751 0x3e724fdc5e713f5 0xb4c4274f9d851a 0x251c4c78c191216)) (q (w 0x2ab467689fb126a 0x14f421883a5073a 0x36440648c05028a 0x2a9425780e5205e) (w 0x199c2c08bfb061e 0x2b040ee808e81cb 0x41dc7d041dda09a 0x213e1b48fb68863)))) (q (q (q (w 0x409c0ee4c0581ca 0x2fd444b907683bb 0x2c644854fa183ba 0x3e8449a8947131e) (w 0x15f45fd8559180a 0xc3c0728529154a 0xb6c77940e5895e 0x203c0d78627184a)) (q (w 0x2fb48028d5b0032 0x16045fd8aa501ca 0x325c49040e58b06 0x2c8a602cbf51633) (w 0x76a591c81d149a 0x15f444b8c9786da 0x3bce18783b9011e 0x229c3ed40e581ca))) (q (q (w 0x3947d0cbed0bce 0x3962c18581154a 0xb3415782710615 0x23a817c369058e) (w 0x3d2434e8c97074a 0x15f444b84af205e 0x2092072c0e51b22 0x2ec4796502f9972)) (q (w 0x40bc350898f0b26 0xb3c0278409090e 0xdb4163907705c6 0x14a40ee884f0d3a) (w 0x15645fd84af01ca 0x15f444b8aa50b02 0x197c2f140e5861e 0x2a942f38bec83bb))))) (q (q (q (q (w 0x7742c085830fb6 0x401456e8019008e 0x3962c1858101ca 0x7743ed484f9de6) (w 0x2b7400c80470bce 0x3941dc884f17da 0x160c2c0830f154a 0x2ec8158cd681cb)) (q (w 0x16042c180171b22 0xffc345484f81ca 0x10c61b68430912f 0x9f426e80991dd9) (w 0x7840ee8f6105da 0x335c1b684311d26 0x199c1878aa5095e 0x3934145801d003e))) (q (q (w 0x160c0728017109e 0x225c0ee484f8b02 0x39241458cd703c2 0x3f540708e4d09ba) (w 0x199c18784af109e 0x16042c180e5002e 0x3045528430909f 0x39400b884f1d92)) (q (w 0x1a2a44bc5810b06 0x178c13e83f90492 0x199c1b68cd703c2 0xfe6726828b061e) (w 0x160c00b884f112e 0x31a244bc0e50b02 0x48403a828b1752 0xef47648ddb1f92)))) (q (q (q (w 0x199c4f3889707f2 0x16042c18017109e 0x3f64072c30f01ca 0x213e333901887f3) (w 0x124c6f2489781ca 0x2ec679d8e4c9753 0x242a6c8c0e507f2 0x14fa64ecfad193a)) (q (w 0x76472b4de5a0ca 0x408c7968ea89ddb 0x20744138a4d0e12 0x3c746db8a709de7) (w 0x24d44a3898f1216 0x3f662f390289f93 0x3f243508d331dda 0xdbc802cb4f1de6))) (q (q (w 0x39418784af06a2 0x151444b8aa517f6 0x40ae6c883f90a82 0x3d627eccfd90d41) (w 0x3f6440e8a4d1e5a 0x1947e88764a05f 0x61c4168793002a 0x242c78e8fdb05a6)) (q (w 0x251c4c789711f5a 0x21fc45c8989126a 0x3c7660281e5205e 0x3c745f0c50717c1) (w 0x1b8c32f8665169e 0xc3c55284af2056 0x364444b80e517f6 0x393411785410a8a))))))) (q (q (q (q (q (q (w 0xe545a743f987f2 0x225e0728e8e872b 0x225c7aa8bb10a6d 0x2ec61fc80e5095e) (w 0x34ca669ccd3131d 0x3f626c8ceed1de6 0x334c64e8d911646 0x2e240858f5706a2)) (q (w 0x39425785370a72 0x2ec45fd830f154a 0x3c4c8024b2387f2 0x151480c86e306a2) (w 0x2fec07284af1646 0xc3c1fc83bd154a 0x7441664b239762 0x30141ca8f1320f2))) (q (q (w 0x14fc71985451e62 0x3d5433386650a6e 0x12bc5d88b230cbe 0xef41dc80e5154a) (w 0x3efa1fcc30f07f2 0x1b8a591ce531eba 0x225e0728897208e 0xb341d281a10b71)) (q (w 0x199477890470d3a 0xd444b865f0cce 0x39429c853702b2 0x3a3a44bc4af061e) (w 0x39429b88971eaa 0xaf44254bb1895e 0x2cb45508e571eae 0x386401a84791eaa)))) (q (q (q (w 0x14e418785371712 0xae264ecf83095e 0x3c1c386869d033a 0x2ec47c18c9d1846) (w 0x14e444b8b89012a 0xfe407284af0a6e 0x39340728f3a912f 0x3c5c0274bb1912e)) (q (w 0x2ea40dd840909a6 0x37bc096907920ca 0x415c24985411c9a 0x41025d4c545095e) (w 0x38472b8eed057a 0xdbc5a78ba919ae 0xc3c25790190dc6 0x3c5a5d4c5410a8a))) (q (q (w 0x1024269804f037a 0x2f841714407880e 0xdbc370867d080e 0x197c3338665169e) (w 0x394257869d1752 0x225c2a08e4d0a8a 0xb8e5d8830f07f2 0x1a2c7898493169d)) (q (w 0xc3c25790190dc6 0x38cc7728d6a880f 0x197c7aa86650b72 0x1a747249071080e) (w 0xb8c1dc84d71e76 0x225c2a28e4d0a82 0xfe4072830f095e 0xb8e00f839481cb))))) (q (q (q (q (w 0x160407288091381 0x37c26f43958b06 0x3d4c6de8075011e 0xfe625786850516) (w 0x2bac0e789fb1631 0x37c216808f0442 0x196425784df1e92 0xe542c18581154a)) (q (w 0x48468f41cf81ca 0xfe436c81ce880f 0x160c072830f1fd6 0x95c7ce81c0839f) (w 0x26c403a8f53042e 0x3fac32c83f9039e 0xd242c1830f01ca 0x70636c8bfb072a))) (q (q (w 0x2fb40d786711c5d 0x160425781c1039f 0x7061ca8aa50b06 0x73c0e08d9701c9) (w 0x2a942c18581095e 0x7f468941c1872a 0x2b747fe85df0486 0x26c4639861f17da)) (q (w 0x151472685270a52 0x39432c83950382 0x7062c18581154a 0x101a0e7ce531eb9) (w 0x3d4c03a808f014a 0x85e7f586850516 0x23c26d80bb0861 0x12bc4d88f5318d2)))) (q (q (q (w 0x160c0e083b90cb2 0x95e552830f01ca 0x95c203858d011d 0xe541a48217095e) (w 0x7041dc80a517f6 0x365c2c1830f01ca 0x6401940a581ca 0x16040728bed002e)) (q (w 0x7041dc8aa50b06 0x14a463941c1861e 0x70405282179c9a 0x227c45d40a581ca) (w 0x137c7ea882b1e92 0x1634404857d061e 0xa2c63441c1895e 0x301212bc9b100ea))) (q (q (w 0x48429e860f1d1a 0x3ebc26d840504ae 0xee404780e113b2 0x3fac32c858d0382) (w 0x2941878aa501ca 0x2960728217095e 0x196405281cf17d9 0x160c2c08aa501ca)) (q (w 0x70632c9018814b 0x2c8a0e7c0a501ca 0x40040e789a7154a 0x12bc07280a50cb2) (w 0xa3c7d881fc842f 0x1b8c29885ef0622 0x394c56e8ffd0c3e 0x2a947ee8ab3043a)))))) (q (q (q (q (w 0x15144d88cd517f6 0x40ca12bce4d0cb2 0x3bda145c1af159e 0x3efa1a4c4930856) (w 0x26c41a48cd50516 0x2fec32c8e4d0a8a 0x2940e7821704ae 0x95e0728aa5061e)) (q (w 0x3f22145c36f0dc5 0xa2c12b439586a2 0x95e0728659014a 0x85c72680a51e75) (w 0xb7c7778fe88517 0x20cc53e86a1059e 0x356c7fe8e2f14b6 0x33540e78bfb1f7e))) (q (q (w 0x39342a289b10692 0x39432c8aa5042e 0x73e1458257061e 0x38406381750dc5) (w 0x95c0e7808d1e8e 0x2941878feb095e 0x15144d88cd5200e 0x85c72680e50cb2)) (q (w 0x3961cd83c0814b 0x40820e7c2490459 0x408440d42178b42 0xda40f08f4e845b) (w 0xdb44eb8c788493 0x15f42c086730492 0x275c63182728493 0x7c05283690256)))) (q (w 0x94c36c868884af 0x199c04c81c304fa 0x3e740e7868a8133 0x2640fe840106da) (w 0x199c14681d71b4e 0xdb47a7409995da 0x227c12b809903c2 0x2662c0824915da)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(7,15089733908562725355524),(8,139101912670389),(9,1062978720179380399),(10,562982392772861988),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,963876983758012502),(18,118210252177567),(23,1387139475112747028),(24,9408713264989821378611),(25,1058452575932792953),(26,14362566807),(27,106663500726279),(32,106663500726409),(33,106663500767378),(34,1144051209248342203),(35,109414427410578),(37,960664442732669702551944470537),(38,56498437496288963642952000015119204356),(39,1376393),(40,1638537),(44,139650057699387),(45,92367500042293),(48,15089778950057228369924),(49,15906611389),(50,96725281459813916304801824),(51,572025879535271996),(52,26297272793357482698620953),(53,210470662604424519479910858758),(54,28186492960),(58,13691617436),(65,102266125508775),(66,14942214005766452543494),(67,107214464581781),(68,954864288220373155),(69,104465954054307),(70,106663500832914),(71,106664373272722),(72,113812473921682),(76,631424382070476727827622690991),(81,1148538315932745878),(82,17114554581),(83,8781713157805590405283),(84,2515206976177037316018260806860804),(86,1252047977422446613),(90,8486488679886760657016),(97,14967005335),(101,7822176161813196349480),(108,10182836931263069331474),(109,10182981046451145187346),(114,124808798470341),(115,1144051209986597076),(116,27985944701),(120,1252017190694215698),(121,1252047977422446610),(123,968380583385489559),(126,117658348609682),(127,23623090193),(130,18790940677),(153,9335034398176925941915),(155,562984042241630233),(159,7139640935277920558654862619885572),(161,15384854791045540691988),(170,8117427683325660840084),(172,990910129817329860),(174,210015244001311),(175,1148547112294277310),(176,193522570027088),(178,23623090205),(179,12617996332616565383199),(190,479133192635847967051101789558443071291396),(192,833265448409931938),(193,193520354959385),(196,97318457409704),(197,1319068),(202,136350717116519),(203,124825206662251983023669283),(215,927840490963058740),(216,1914088669464338473),(223,94569275629730),(224,140203504943279),(225,98967590576290),(226,98967590600869),(229,1324083581899038754),(230,1324114368627269666),(237,104465350025366),(238,140203236311206),(241,1035923583082487970),(243,1058467972988494019),(245,136904634491092),(246,138553901154377),(251,9187478466036227448994),(265,1342130966160039973),(267,1860045475479511093),(268,846779545894019226),(271,68311909709049317496742046),(272,1058459173606678686),(275,71939794188730202393526444),(278,1697910941091848245),(281,98966516719765),(282,114859537981652103437107245),(288,123876739791962463359845468934518691905540),(295,1153052360450621608),(302,1139540462862295221),(306,16980484252),(311,127008761061551),(313,103366643802266),(316,1878129702909657138),(320,1274563230001889352),(324,1369121227842879528),(328,114912791199944),(334,38387342839918694645800982),(337,102761830983068566870712357),(341,37782547848181808215056436),(357,9482774994401933852841),(364,990912328639266975),(369,38884422113922013366774196199052509331),(376,3121461),(380,14499546182396724600850),(384,6369374840931826283952350211309586),(399,9187519002281500098761),(400,1540282755446382662),(402,234990830374753901008364076009824521238251360695222278),(403,208915598368797),(409,208915598319661),(410,93091900048575592447320089),(413,112162871140533),(421,14228742341),(426,1414162722144378906),(430,572017629775437850),(431,210015244214303),(432,14905536699748875354142),(441,69827377963095),(446,9187325324954648723604),(456,93096659623816177224425522),(457,119860189937705),(458,9298276010873046073464),(459,119860593516741),(465,981900731069595851),(469,115708633899865784369771796588578694283268),(470,14499523693536048365572),(472,1531270608053706825),(475,117572721930475793989894150),(479,112163609419970),(480,116561655931074),(481,1153051260670771376),(483,1540282755446284355),(488,12027664488512367419458),(489,12027736546106405347394),(499,963883583378350274),(500,14228349077),(501,1035945575462789314),(502,572004987136622612),(505,68725181423641),(532,932356736383549611),(542,7343049350197241128486661276581930),(552,1153052360316616880),(560,12988021089598224007200),(561,210015244394575),(562,1540300897388240918),(567,125732343947000001010942022),(571,140753327743152),(576,127008761307302),(582,1513254010252525640),(587,121510263562434),(594,948300458099523992072493334532),(607,981902380739748003),(615,1035952722691031239),(616,117112149319766),(636,208922914226301),(637,131406606360702),(657,1558295504554115098),(666,71032767728592055201939643),(669,11806817026064157048891),(679,138553297944788),(681,112161730027669),(691,23623032863),(694,1540287703517159503),(697,1720444883556851791),(699,1860056470931521615),(708,139652943790294),(710,15772303523),(721,1751954682080706564),(724,3615944689498932527129),(725,139653412798585),(726,1896074272699867186),(734,8523413693230766112934),(735,1878069769795158066),(736,140204712878261),(739,1711561389360234590),(745,1715930838233284644),(751,102266259726501),(758,9298194951027555729529),(769,11806488197316097802265),(777,9187455940339495567509),(797,139104127639708),(821,8671010170415783207082),(832,94909974836530034887868442),(842,126037305911864475186274386),(844,382840057146810393),(852,1441185969646010393),(858,210572181667965),(859,25502392365),(874,140203236516055),(875,140203236507863),(877,3320792278522405650501),(882,136903896236219),(887,14351864145614343290884),(888,1441184320110108703),(889,14499438098204019703812),(890,76170481051469804786319514),(891,14647012050793696116740),(892,14794586003383372529668),(893,14942159955973048942596),(894,14794631044877875544068),(895,3383639),(896,11476992165),(897,136900540416150),(898,37782916801077680915570741),(899,14610172612439680614406),(900,3547457),(901,572025879535640670),(902,851282594758877330),(903,1139541013624758459),(904,14315015698961427202052),(905,14499483139698522718212),(906,106664977252498),(907,14794640053176776130566),(908,14942204997467551956996),(909,15975150601404246343700),(910,14351918195407746891782),(911,3121493),(912,1387141124581662740),(913,23624146969),(914,227055728476210),(915,11806479191216354689049),(917,3219733),(918,3252501),(920,25569468472),(921,3350805),(922,15121510078609214046209153087049875460),(923,3252503),(927,3449113),(928,113262449770654),(929,27985420396),(930,3547417),(931,3186971),(932,20737663036),(933,25703718965),(935,231453774987314),(936,235302065684530),(937,3514711),(938,3252519),(941,16711876777),(942,3186987),(943,3219755),(944,186923084324932),(945,3514715),(949,1540282755446382614),(951,9372081013111265853566),(952,3383643),(954,1058466321506148515),(955,3449141),(958,3547445),(959,3383611),(960,3416379),(963,3416411),(965,210015244574799),(966,1148547113099706558),(967,106663500726277),(973,38387342839901100647579680),(974,229254751731762),(976,3252551),(977,136354072313897),(978,3187019),(979,3219787),(981,10441334570166161858626),(983,140754200207561),(985,25703719019),(986,106663500726289),(989,22884892697),(990,3615985224646304251954),(992,66524614721561),(994,23019110432),(996,139104127262869),(998,1765455589385273416),(1000,981891382267494490),(1001,873800593164091450),(1003,1004422027338637506),(1005,1035941175671111782),(1009,954876382378442836),(1010,1148544913472184495),(1013,208915598770235),(1014,3449189),(1015,8043757814362546061384),(1018,1053941277240696884),(1019,3481959),(1022,3383659),(1023,3416427),(1025,3481963),(1026,32341496072070405642625050),(1028,1148547112294113455),(1029,14905469169396917846062),(1030,927851486079336520),(1031,1053948976305422442),(1032,1144020968852832382),(1033,1116999371088609400),(1034,1135013769598091388),(1035,954869784503271508),(1036,127008492937411),(1039,207266465562718),(1040,1441184869328953369),(1044,8781708649257691111597),(1047,563016481123041336),(1048,169328750534697),(1053,999920078253678739),(1054,103915124465826),(1061,828761848514101396),(1062,1720444884026613847),(1063,17114579119),(1064,423386199433461780),(1065,130305551278274),(1066,959367887847751827),(1067,777501304935034428973220593690),(1068,995399983804268701),(1070,76171108344370893684162716),(1072,139103053766828),(1074,972894631594852509),(1075,136903627710633),(1076,1540282755445907475),(1078,1540300897656692758),(1080,140754468643004),(1082,8781690634858308944030),(1084,986404880788160693),(1086,8781713157805590323373),(1088,118210252177555),(1090,76170370389032406965911748),(1092,1531292598487392281),(1093,17613853160288775911932482322849480708),(1094,193526529507386),(1095,945859288190328995),(1097,130857387475139),(1101,15772328131),(1103,9408879919618457878674),(1105,130857722060849),(1107,1148544912398336158),(1109,69827377872955),(1111,13355938164155175510058),(1113,1144042956669296749),(1114,579387977797812130688010534940),(1115,210015244501051),(1119,7969961829224152318098),(1121,8338932739496235008195),(1123,98966986522773),(1125,572004987136548889),(1127,1878059875398467634),(1129,71032730830600308625367227),(1131,4685896380920652873750),(1133,140200283406502),(1135,1153058408234639559),(1137,981897980142665818),(1139,193522570059856),(1140,927851486079418526),(1141,7822248249101363986578),(1143,15168364757),(1145,193141617416390632146481496068),(1147,15384854805890759827492),(1166,16980582569),(1226,1369127825113989160),(1227,127006881947811),(1228,15532581896262875619353),(1229,1148547663123751107),(1230,1153051260938977448),(1231,14462598659850004201478),(1232,1582191371073917402547305542893572),(1233,8523395679932775022793),(1234,208915598770229),(1235,9408897944465281007823),(1236,200569863221943473470368251910),(1237,2761035),(1238,7379535397979081580616),(1239,986392784549527699),(1240,15906726044),(1241,1541626551262151142884897198227460),(1242,1582216129875072045039775274549252),(1243,140204713017564),(1244,140204713017532),(1245,139103053717676),(1246,1711506412302450790),(1247,1071985919098699932),(1248,1148531167227920542),(1249,1135037410910306460),(1250,11806753909694045552688),(1251,140754603040958),(1252,15772475602),(1253,71939757254720105903128732),(1254,463922444504834121),(1255,3481957),(1256,8781650092566125297735),(1257,1540292101295194191),(1258,995399983804162202),(1259,140204712640687),(1260,15168348307),(1261,1148548761293119647),(1262,1391659017658638358),(1263,10182981049200192692242),(1264,140754602934479),(1265,140204712902863),(1266,140204712902846),(1267,128657827389637),(1268,1630363545428901930),(1269,12618144951404268347417),(1270,140204444598494),(1271,1040455772562514078),(1272,563010433741979690),(1273,563010433742094389),(1274,1630371791967707210),(1275,129208120066218),(1276,1071985917487964323),(1278,1342104578082299938),(1279,1121518367436087446),(1280,567654461237064957555437951453100645679110),(1281,1071985916682657955),(1282,136901345722518),(1283,2793753),(1284,968391031363518614),(1285,4685954936513512472608),(1286,140754468823260),(1287,3137879),(1288,38387453479846891630411838),(1289,1040449725718405270),(1290,8670969634170376511647),(1291,1387210943570026501),(1292,103372529658065006959230998),(1293,3383679),(1294,572023679438274616),(1295,2924853),(1296,136903694655657),(1297,3416405),(1298,1121518367436087494),(1299,37782289553216984526004249),(1300,25692699185069677875593241),(1301,3514709),(1302,99517145071766),(1303,25703686200),(1304,27918278712),(1305,8781587028974920605832),(1306,544982289659396116),(1307,15436029957),(1308,8670969634171383210138),(1309,27649843256),(1310,210015244476478),(1311,140754200223945),(1312,140204444410057),(1313,140754200223957),(1314,186923084324869),(1315,16711876789),(1316,136903627808952),(1317,27985420348),(1318,3416445),(1319,3121529),(1320,140754603008190),(1321,8117540287063797637315),(1322,1058466323385409690),(1323,140754468700341),(1324,3481897),(1325,25502392379),(1326,136901949825174),(1327,14351958748145626693636),(1328,17181909173),(1329,186922815889413),(1330,1139515171880214682),(1331,227057674731582),(1332,9187514481086934827158),(1333,15168397459),(1334,136903493492920),(1335,3219739),(1336,1441185969578876953),(1337,1071985916481134748),(1338,3449175),(1339,569519823655680271254642270358),(1340,210015244378174),(1341,544968544220545055),(1342,3449209),(1343,13208440772759499882534),(1344,1121514519010910377),(1345,3514649),(1346,13909097250749998612488),(1347,2892117),(1348,3416421),(1349,3416373),(1350,1720568580225490976),(1351,2629941),(1352,382849953355268116),(1353,25300811808),(1354,190221619224602),(1355,210030344265807),(1356,113262516822174),(1357,1724930340168548422),(1358,76473265944734366996922555),(1359,194072326029406),(1360,127005741097110),(1361,1071983720075550921),(1363,968391031766196374),(1364,4685936913318104604734),(1365,210015244443710),(1366,140200350539930),(1367,25502392373),(1368,130857387704489),(1370,140204444573918),(1371,4686036004055584063548),(1372,572025879535648830),(1373,1697908742404325446),(1374,8781614058264769380438),(1375,188421),(1376,140203236540582),(1377,127005942374550),(1378,127008761372879),(1379,101166412488854),(1380,25233924149),(1381,1071983720075485385),(1382,1153061706232570032),(1384,14057535996729556975672),(1385,9187316319955020734522),(1386,15436677288),(1387,9372067505057135509588),(1388,84627500849882925092773908),(1389,1144031967324389459),(1390,113261375971486),(1391,193521361985568),(1392,1040449724778602654),(1393,1153048512159940783),(1394,9408979024651937865848),(1395,1153060608599883932),(1396,9445872496305608679618),(1398,15503581347),(1399,1040432680804884616),(1400,136355481845859),(1401,113261375897751),(1402,999920078253891738),(1403,815243352714961044),(1404,4683302148164747874172463977097869418901323780),(1405,68623971410890065106101430615932010502),(1406,15503769763),(1407,210564866203708),(1408,1071983720075190435),(1409,25502392427),(1410,12618036868861838114889),(1411,855786744746107034),(1412,128658296864874),(1413,1071985919097937995),(1414,1531270608053510169),(1415,1531271707766464537),(1416,206716306628633),(1417,25233924121),(1418,127006345076886),(1419,186922681573396),(1420,136354878259320),(1421,1387175209643450404),(1422,140204444131497),(1423,193520355377177),(1424,1414164371814653978),(1426,25502392349),(1427,115465033918152339079446559),(1428,1116984524862701608),(1429,9408803361174645489750),(1430,130857387475107),(1431,3449173),(1432,6789212563826609037448),(1433,1441211807900737568),(1434,208915598762044),(1435,101167217803285),(1436,138555109474428),(1437,16980582584),(1438,25234448505),(1439,210015244632151),(1440,972891332455989384),(1441,136901815607460),(1442,1053968770736341154),(1443,186922815889476),(1444,101167217672229),(1445,1261038683667218452),(1446,1261048030589820948),(1448,127008827916394),(1449,68727597793336),(1450,210019539738718),(1451,38094199978326897737713573073544388572358448824324),(1452,11363464596172608708628),(1453,25703464992),(1454,140754199945385),(1455,186922815889428),(1456,9335052420825128517834),(1457,68726725263392),(1458,71637046152936537535758494),(1459,129754184147025),(1460,15772475590),(1461,186923084324937),(1462,1459212463790161989),(1463,140754603008222),(1464,3088727),(1465,1148547113099509926),(1466,23623090201),(1467,27918057497),(1468,423386199433322521),(1469,76170997605355808047456415),(1470,881511234947517659560595226660),(1471,8120942617),(1472,208915598368821),(1473,1062978718233223331),(1474,15168397525),(1475,11363464597822077575204),(1476,128656686538949),(1477,1071986469458731210),(1478,101166815191176),(1479,210562181644356),(1480,93090424309049696622772249),(1481,136903627710648),(1482,9187518998432739565704),(1483,17114652887),(1484,126458467663945),(1485,15385354707098933878834),(1486,102816686661801),(1487,127008761045161),(1488,193132549882357634578994298886),(1489,572025879535534140),(1490,94569275646117),(1491,193520355237949),(1493,140204444205231),(1494,129208120058002),(1495,51177002013389432873733359235772841990),(1497,23690453052),(1498,68725785460768),(1499,68725785403424),(1500,68725785403417),(1501,17181909161),(1502,77078171625942345317941423),(1503,15772377283),(1504,1040453574143418569),(1505,3514721),(1506,569483248557709473859642834972),(1507,210015244632123),(1508,1071983720075174051),(1509,2089303612203088261587729672962052),(1510,140204712976606),(1511,8191322758108666937490),(1512,9408911451963480391826),(1513,126458468302938),(1514,13423149177),(1515,846777897163497635),(1516,188574767890526),(1517,17114800303),(1518,140204713124055),(1519,15705358435),(1520,8191322759759008440479),(1521,117660496216219),(1522,5111746643162070122195947479269530),(1523,1121509569463656606),(1524,117661167321174),(1525,8191322758108935610527),(1527,140754602877087),(1528,1121517267924459668),(1529,851282596235452572),(1530,15436415097),(1531,28186746933),(1532,1042371205408526861721361498116),(1534,140754602647727),(1535,1121522764475736245),(1536,130304208838818),(1537,855786745417285800),(1538,16644882600),(1539,1144036913717919918),(1540,112712626946228),(1541,12988048106798344429600),(1542,69521204585167352296407176),(1543,131404995748027),(1544,8707827083075684679856),(1545,1720444882482872351),(1546,193520355221533),(1547,230905831211037),(1548,1135043461243666541),(1549,109963646402618),(1550,37782916629923850497703956),(1551,127006345027734),(1552,127006345199785),(1554,113261375897624),(1555,126458065264724),(1556,932355637073445000),(1557,981901272838471763),(1558,954873080286339156),(1559,71032730776550515221758147),(1560,104466155257899),(1561,1148548761561784510),(1562,1720444883825385566),(1563,855787295844130979),(1564,1153060608667197621),(1565,1139532216055341243),(1566,1058450378654703791),(1567,23019364405),(1568,1540282755714834502),(1569,1540300897656692806),(1570,209463273979936),(1571,210015244238879),(1572,208915598319645),(1573,1067481766225600674),(1574,1139539911093215405),(1575,423386199433322525),(1576,122608164495519),(1577,8043735249083731468372),(1578,572023680512221240),(1579,8191340774156578226348),(1580,1040455772562571422),(1581,140752455327920),(1582,9408902456311715422415),(1583,126457259958374),(1584,138552223965364),(1586,1441185969645985817),(1587,139649252049017),(1588,8781713147908308115632),(1589,126458199482454),(1590,990912328840634522),(1591,1004421478052601992),(1592,9408807860376494784662),(1594,139652608213087),(1595,1878054926186668085),(1597,1540282755714834454),(1598,14351949740946371952644),(1599,11363577186163293044765),(1600,102265856663610),(1601,193526126854196),(1602,139654621102206),(1603,235857324523572),(1604,12080865429),(1605,139653412798505),(1606,981902378591313972),(1607,119858042708058),(1608,117659019452502),(1609,1747441190875791432),(1610,562982392772861993),(1611,140199477928086),(1612,186922681647181),(1613,4685954936513512489010),(1615,14094370921041806483550),(1616,11806488233050225582105),(1617,2892123),(1618,75264118629071317734998166),(1619,176480139796542),(1620,4685914397519326462002),(1621,228706942173243),(1622,4685864841978694770713),(1623,4605253625684767295239665535438140985753780228),(1624,139652272644191),(1625,8043739782374401204373),(1626,13624737989),(1627,995415378645057725),(1628,28790472784),(1629,15121652085187000624538223610226065412),(1630,193520355352649),(1631,960747859425897853510423281668),(1632,11363460092572981411860),(1633,1878059874593038386),(1634,12175328514744127152194),(1635,14647124667723489001476),(1636,1040455771555823782),(1637,130857387475119),(1638,18444864051511679574884911520489275398),(1639,11363577187812761837597),(1640,127248593063336578107744306),(1643,128658297282707),(1644,138553901777020),(1645,544982287914541075),(1646,11053554020163295020783789603717998995456904970244),(1647,128657222557782),(1648,136355146301539),(1649,1071983720075436178),(1650,109963242799145),(1651,117268608628417157407047684),(1652,1053964920901877919),(1653,69827377741883),(1654,1071983720075411631),(1655,7047484994707095077000),(1656,28790472736),(1657,28790472729),(1658,128654940856372),(1659,572013783364026447),(1660,3468379745757778092054),(1661,4464535452036943511574),(1662,1693445826988646440),(1663,13355938164705535516714),(1664,16643334161),(1665,1121515618521759768),(1666,9150639029325103300719),(1667,1540282755445858323),(1668,229256563482677),(1669,227056332455986),(1670,25569247264),(1671,187473309876274),(1672,83419239239165634297397269),(1673,927837192025522297),(1674,209465488687166),(1675,14027415752),(1676,25703718971),(1677,231452701007907),(1678,6369374840931900075437192479227932),(1680,572025876112670745),(1681,130857387704495),(1682,1148540514955804839),(1683,1022439721631121555),(1684,138549740404857),(1685,130857387614403),(1686,6937272407523680820169069285277714),(1687,12765570287405265018909),(1688,1715923141182242890),(1689,206720266993785),(1690,1441221703706779673),(1691,572025879535640663),(1692,1558297154224300058),(1693,1720444884026613839),(1694,4611956265194912890900),(1695,129208120262822),(1696,118488824206697214043758598),(1697,990910129817362633),(1698,1121523312151003272),(1699,8375794703545371508904),(1700,136901949825190),(1701,229253677752355),(1702,138549740404839),(1703,140200350539946),(1704,8744810636617775857818),(1705,104466155413658),(1706,139653413142654),(1707,1531273906789720089),(1708,68727597400120),(1709,1135020367473262716),(1710,138551887888487),(1711,138554371817629),(1712,1153060608600146101),(1713,563003834994483253),(1714,1724175665335251888982071854546948),(1715,423385099720368153),(1716,140754468700347),(1718,1121517267924459716),(1719,1004406083547381919),(1720,936859236700815528),(1721,1058472921193439433),(1722,9298113878537547456667),(1723,68727597367349),(1724,8389599285),(1725,7748727318113949533057877208006722),(1726,1387139475112869933),(1727,623991299897459009607286177848),(1728,102770500975310554949681181),(1729,851249057170817080),(1730,4464553466435654320178),(1731,4665503919809485679777434018791574),(1732,140204444541150),(1733,563016481055932472),(1734,104466222637083),(1735,115465181766875636000579666),(1737,1067465274222354596),(1738,4464503924089967542294),(1739,140754603040943),(1740,70729207950471509595930778),(1741,11806479191216153337904),(1742,1148547110146531482),(1743,76171071248199321952534684),(1744,27985420341),(1745,21542969397),(1746,1058450378587496602),(1747,1071983718196175017),(1748,186923084324884),(1749,562984042241654809),(1750,918837140670292132),(1751,140204444467390),(1752,1720444883825385534),(1753,1139513522209980564),(1754,562984042308763680),(1755,3121473),(1756,176480005750844),(1757,1035929080640585878),(1759,1148536113822195871),(1760,1153061708111732943),(1761,140754602672223),(1762,1058470171944542364),(1763,188022595969046),(1764,116561320050837),(1765,1720444882751512638),(1766,140754603065531),(1767,188022595969094),(1768,1540287703517159497),(1769,1387139475112828948),(1770,1139515171880214698),(1771,124808261599429),(1772,130307363242181),(1773,990912328102273171),(1774,124808798503109),(1775,1153061707037761695),(1776,1135011022027194517),(1777,1261054628464893974),(1778,8634076146023964139674),(1779,9298158932677642305733),(1780,235853767696464),(1781,102265051635863),(1782,138553297895597),(1784,837761893560393765),(1785,563009333626552370),(1786,70730351788228314702299290),(1787,136901748449449),(1788,9371909876325022335035),(1789,572025879401316411),(1790,98967321632820),(1791,14094150240809358442548),(1792,38387453497865138430525490),(1793,1071985919098577069),(1794,140204444393673),(1795,572025879535648827),(1796,1144016572014460980),(1797,25569247257),(1798,109963243364404),(1799,126455917781044),(1800,828755251309903921),(1801,1711507513289982005),(1802,98964167139380),(1803,8633932013241286017178),(1805,8080592741425252499626),(1806,210022760964158),(1807,127008761307339),(1808,9408893422719886155930),(1809,117660831694999),(1810,7896134315035445149847),(1811,963880284776161431),(1812,8523364149236147142803),(1813,119860459299015),(1814,71939794188730202729169068),(1815,927843789497942074),(1816,15436677241),(1817,8191340772507713486999),(1818,9408825884121323061434),(1819,77077839544019371282784442),(1820,9335124487216131555484),(1821,4686036004053235204121),(1822,1067454278904684692),(1823,1135028614817333420),(1824,4686017980310755983416),(1825,1067477920552427668),(1826,1153061706165346462),(1827,9408956492909435535480),(1828,1067474619869798548),(1829,103915929772194),(1830,121510733455532),(1831,1139541563380678826),(1832,9408879933364098293918),(1833,1071983718733037726),(1834,115461787854213491823665214),(1836,127007486189734),(1837,9371999958214516793416),(1838,31133455840301347552960562),(1839,963862687354896441),(1840,145655974592827369775372087065332959723524),(1841,140754468642997),(1842,9335115467919631753388),(1843,38387453542908282603651134),(1844,626468994619286449688080244892),(1845,140204712886459),(1846,1711506411228061782),(1847,140204712829115),(1848,139101912670395),(1849,136903493492905),(1850,65893504672012992762839186),(1851,140754603008175),(1852,16711622793),(1853,8781708641010212880551),(1854,117655865049145),(1855,71032583247640519694049452),(1856,8670969634171584471212),(1857,127005942423702),(1858,572008835561537568),(1859,14094897809208229158973),(1860,42373889021485942711203463083947671710),(1861,572017632124469280),(1863,140203706269883),(1864,140204712829109),(1865,140203236196527),(1866,963885232645791938),(1867,136904701657257),(1868,127008827957394),(1869,104465752776873),(1870,69823657405502941694247062),(1871,963883581633183830),(1872,101167217672253),(1873,8523364145386782736542),(1874,127006345175209),(1875,131407142961303),(1876,96723363565951978649927705),(1877,999917329072120009),(1878,1144027566728003710),(1879,981888635099136155),(1880,127008828481687),(1881,1040456322922488009),(1882,8781690634858913095846),(1883,1148536115768443027),(1884,1071983719337238694),(1885,8377598313280522735265044985069572),(1886,7969952822025031942290),(1887,140201558565055),(1888,104465350074518),(1889,14351828114618972332050),(1890,1531343734435389508),(1891,96720706969027011399843892),(1892,8634067138824910708890),(1893,140754468380845),(1894,102815747006615),(1895,127008761438415),(1896,1144050659156230239),(1897,15503868067),(1898,1035945570563047519),(1899,1144052858179518559),(1900,67103316034432797427089554),(1901,9408830389920309264538),(1902,963886880972759098),(1903,1053968770869780564),(1904,1040455771756970130),(1905,102265185853589),(1906,140201558532259),(1907,1062978719843868847),(1908,17114800297),(1909,1040455773435093154),(1910,1148544912465666217),(1911,828761848849703048),(1913,13909980067338443456574),(1914,138552223965370),(1916,139653412798537),(1917,139653413404798),(1918,127007486206115),(1919,9408893440313749946527),(1920,14020579440595034406970),(1921,127007418769566),(1922,837768498012176421),(1924,11364230279586041364582),(1925,8707921659766834151599),(1926,8117553787416043864223),(1927,918837140468826260),(1928,140204712616111),(1930,7748506314299954946196),(1931,99517145055380),(1932,121508182917277),(1933,1144016572014461054),(1935,17046683681),(1936,8633932013240480686234),(1937,113262516879511),(1938,115460902239311139005259838),(1939,75263712913305982071062686),(1940,15238064573655093862462),(1941,8707921672961711890605),(1942,208922914275453),(1943,94569275629715),(1945,1135006073419169829),(1946,1053944575909773375),(1947,1135009369202589759),(1948,8191340772507579359426),(1950,127006345126038),(1951,122608030015637),(1952,14130777950603501305881),(1953,14094366432287129591914),(1954,6863004037123065208978),(1957,1058464124026503319),(1958,8670942610374595756226),(1960,1062978718233108643),(1962,131407344656581),(1964,138553901154425),(1965,8338707537522083545251),(1966,1035941175671111801),(1967,1153051261945897136),(1968,106663500767381),(1969,846820506968440130827731935290),(1970,103366241099940),(1971,1144013269855313977),(1972,963872583362273338),(1973,963872583362273343),(1974,1035930177400258623),(1975,106663500800151),(1976,1035950523265114306),(1977,14094366441083222614110),(1978,900822188578897983),(1979,102266662002749),(1980,208919693000829),(1981,229254013558852),(1982,14351972229807048187922),(1983,140204444532949),(1984,113811936993429),(1986,8486376073400448991381),(1987,127006345199791),(1988,126456320819258),(1989,136355146694762),(1990,1058450378587398298),(1991,15435874337),(1992,1040455773703495846),(1993,136352864600167),(1994,38387342839918694645801010),(1995,1121499123700572329),(1996,136354878521464),(1997,12618036868861838139465),(1998,1071961176664260777),(1999,954862088324022309),(2000,77078171589916297077833886),(2001,138554169589859),(2002,1071985917353828522),(2003,138549740404809),(2004,1711496513341857898),(2005,963886877013434452),(2006,1116991672023973949),(2009,1121513418693976233),(2010,1071986467646333099),(2011,8228243272802927886523),(2012,1058448728917385385),(2013,74961518347386873374638276),(2014,128658296479850),(2015,1117005968963780728),(2016,127008828022930),(2017,986405429537317021),(2018,4827755765672994872631162500858019),(2019,113262516986019),(2020,9298276008123863859262),(2021,999919528095088794),(2022,986405430275440794),(2023,9408897947763815891151),(2025,1148557008100032564),(2027,11275280441),(2028,206723622535289),(2031,11806195461140892614685),(2032,8670956115124821655739),(2033,63140905975316892338747881808950509572),(2034,1139540462862434485),(2035,8707854107422429356228),(2036,927837192025522216),(2038,8670956115124821647541),(2039,7951576102831746509233292969115654),(2040,1117005970104868984),(2041,176480139853883),(2042,140203236507838),(2043,1531270608053510173),(2044,11806488197316097679385),(2045,25502392397),(2047,8670965130571285889173),(2049,1711506410289184840),(2051,1071985918628880557),(2052,17114800312),(2053,842274297536159913),(2054,92362802372632),(2055,2883601),(2056,963880279943667784),(2057,963872586918969395),(2058,11806461176817845182512),(2059,1414215499306721333),(2061,116559172567189),(2062,8634067138824910356628),(2063,140754468692181),(2064,1860040527677186101),(2065,208924122234904),(2066,1058439382061842595),(2067,127008828154002),(2068,1035926878462722105),(2070,11363577201006901370909),(2072,7527113854721228750996),(2074,1711506411228708950),(2075,1387201049911582773),(2076,1441185969646010397),(2077,1720444883825385559),(2078,140754603065519),(2079,9335110968720198623395),(2081,1720444883556876335),(2082,140204713009374),(2084,579423041849166354041236045975),(2085,23623090207),(2087,77077802691065268971839646),(2088,124830888871992106962141266),(2089,103366241132713),(2090,175925887434769),(2092,15704342561),(2093,193520355352645),(2094,10331131546665012903958),(2095,77078356169948671977439352),(2096,954873083440455764),(2097,9335043405377388781716),(2099,9371999949412451016790),(2100,69521425968616984666505402),(2101,9187537021077720309928),(2102,999919527893614667),(2103,117659019165769),(2104,99517682000020),(2105,1144030867007455301),(2106,7158165462447820128407),(2109,623977999536475226615006535705),(2110,9372081013111265853564),(2111,71032583243131972063019154),(2112,109963645870138),(2114,102265856516154),(2115,441399498229973042),(2117,1724948480231120921),(2118,139651399876734),(2121,69827377684539),(2134,6862999512078061314073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25944b18d8b12cd 0x9265278f2c839f 0x95e2c0857d1779 0x1a2c031844b1bb5) (w 0xc34134833b092a 0x199c1b4812b135e 0x73c1678e9284fb 0xa2e49e8967063a)) (q (w 0x293437f83212069 0x1a84187c81d1036 0x3a4c0ee82cf078a 0x168415541dd83c2) (w 0x26244b8898f128e 0x9f4145829f03ba 0x170412b8aed113e 0x2942be85590132))) (q (q (w 0x259461689608133 0x2fd40ea8bd083bb 0x2642be866719ae 0x9f604c8f9904af) (w 0x1b9c228826d13ad 0x2d42f686670b02 0x15f404c80a504fa 0x29404c81dc84fb)) (q (w 0xa2e04c8e3083bb 0x1acc2b3832f027d 0x1f1c53a8a4d0fc2 0x260c4ab898f1f36) (w 0xa2c43f88b912e2 0x15f412c855903ba 0x4fe13e85c10132 0x6a406d818700c9)))) (q (q (q (w 0x129c52f82a5054e 0xf3437741a98d2e 0x139414b829503bb 0x1cbc3b681a90e4a) (w 0x305c37e87190e22 0x18b454586ff0e12 0x206c4138a7d0c5e 0xb54564882f103a)) (q (w 0x25844958967065a 0x236445289631dbe 0xf3c4d441a990d6 0x326419085930ace) (w 0x20dc5978a751786 0x263c24d8b031066 0x26244b8898312ca 0x3c4412b88b911da))) (q (q (w 0x26405282590ab2 0x4fe09f83ef0afa 0x24c44a1829304f1 0x1b9c81e4257903a) (w 0x3de482842798cce 0x2e044c5427d8b4e 0x26f413e89451266 0x9f640e881b149a)) (q (w 0x1a8416782cb2079 0x6a424d827d1a66 0x4fc05a86670ab2 0x29413c80990afa) (w 0x297c10783008353 0x9f63a38697094e 0x139414d829903b9 0x18b4388827d0f3a))))) (q (q (q (q (w 0x1bfc60b87eb0c5e 0x206c53e8a4d0f02 0x24020eec31d103a 0x77413ec6a105c2) (w 0x3b7c4b0893d12ce 0x21ac46c88a512c6 0x2f2c077890c83bb 0x2dc12c89490532)) (q (w 0x1c7419787108517 0x2cd482d81650ace 0x169c3ce828b168e 0xfc526849b04b2) (w 0xa2e1e78a2314c6 0x25144c5859f0555 0x26f43b580ff0516 0xc3c52686ff1786))) (q (q (w 0xa7c40e881b104a 0xa2e589890681ff 0x77407f82ab8bce 0x156428b82790352) (w 0x15f4052813f016a 0x2dfc48140ff8132 0x26409f80b501fe 0x2662be8559014a)) (q (w 0x178c22883ff15c5 0x1ba413b826d0d4a 0x199c04c81eb1756 0x348a04cc581014a) (w 0x3fe04c85af0cde 0x179c09fcb7f120d 0x26440480ff016a 0x26605285590afa)))) (q (q (q (w 0x3fa207fc03b1741 0x3e820d4c1af145a 0x77604c85810b06 0x2640ee88a703d5) (w 0x26605285810b06 0x1c4a0eec5a10f79 0x2645e642778632 0x14041ee851484f3)) (q (w 0xc0604c884e8597 0x1f6a187c3b312ad 0xd263738ddf13c6 0xf3e3738ddf20bd) (w 0x2b221fcc2450451 0x126c2e08fd304ae 0x26405289610692 0xdbc3f142578602))) (q (q (w 0x27921a4c9e513c6 0x8b4564440586ce 0x3f4c4f2836f1c5e 0xd2424d84050b82) (w 0x169c05280990602 0x26413c89e304ae 0x3afc00b880e845b 0x27944f1836f1dca)) (q (w 0x27944f18b2a84af 0xc0404c8257045a 0xc32116c09915ca 0x2fd212bc12906d6) (w 0x2f940cf88db05ca 0x3bfc09482570626 0xd9c32f86651382 0x8b418080991d1e)))))) (q (q (q (q (q (w 0x1f044804279814a 0x26432f86e306a2 0x2944b3893d063a 0x8b413c80a5184e) (w 0x1c440d889228693 0xebc8018ebb1dda 0x32645a38d810766 0xa645118a4d0e12)) (q (w 0x2074411881b104e 0x23c424d86a11b0a 0x10164a488bd1106 0x1012203c2e11219) (w 0x101c1a8898b1f46 0x197c371836f1ab6 0x8b413c83010132 0x413c71944058692))) (q (q (w 0xdbc5588e830d36 0x16cc42544078dc6 0x10c47288bd48863 0x32416784071a66) (w 0x2cbc53e8b5f0d42 0x1b8c1b78f2d1066 0x9e4202865f0132 0x101c48c43498692)) (q (w 0x29f435082cf05be 0xd2481a88330cbe 0xd2613c822d0132 0x922202c22d1eb2) (w 0xd24155840504f2 0xd2632f8e8e84f3 0x85c4a344058132 0x24d4557882d080a)))) (q (q (q (w 0x25944c789890936 0x8b4052827912e2 0x3bb42188e50842f 0x3962203c36f061e) (w 0x3efc1878407057a 0x2d7c5a380c906de 0x251c52d8833165e 0x25947fa8217080a)) (q (w 0x8b413c8971131e 0x85e04c8301014a 0x200c3228c1919fd 0x81459a88350dc6) (w 0xdac12b8313062a 0xc0404c8fbf0252 0x3a3c332898f1312 0x9e410b8983016a))) (q (q (w 0x85e1168099014a 0x187a116c4990f39 0x411410b4257843a 0x196437142798132) (w 0x57c5bd89c0880b 0x26413c840786ce 0x21d2293c2170602 0x1e3433485af06de)) (q (w 0x24ac53889008a53 0x15f604185dc8a63 0x3d722c0cf451db5 0x85c294840506de) (w 0x15f2202c0990602 0x10ac2d789f71052 0x12f478c85808afb 0x188c7e78dc50bbe))))) (q (q (q (q (w 0x1606215866d012a 0x37b409089b11c59 0x29483f89a70a7e 0x35fa2c1c42b0cda) (w 0x160431285e72052 0x15f42c1869b18ba 0x9e4202866d02be 0x149c10b83010132)) (q (w 0x2a2c5d784c284f3 0xc0429444059446 0x2640528279016a 0x19a42be82170a4e) (w 0x85c2938279016a 0x846fa40b5814a 0x3b6210bc1291dfe 0x37940514279802e))) (q (q (w 0x149e25a817502e2 0xc0425a82791fea 0x2fd22bec099016a 0x37d409380471b7e) (w 0x15f4052851507aa 0x9e407d80a30a02 0x2d404c8301096a 0x29428a9068808f)) (q (w 0xdbc32c8c32824f 0x26413c804707ab 0x11e05a84b50602 0x9e6023809913c5) (w 0x11c04c86651d1d 0x3a2420e8e348b03 0x170604a84b507ca 0x160c2e083d9024d)))) (q (q (q (w 0x17b671b8c33096a 0x29343c08f2d0d01 0x7d415d8fd9103a 0x1c340968d5f0d16) (w 0x4b6027810b1dc6 0x7d415d8ef31fb1 0x155c32181510d16 0x4b429c8ded1c7e)) (q (w 0x11c40938409009e 0x38d475b82bf083a 0xc046f385ed0146 0x17041a880a5012a) (w 0x30cc13c84b50b06 0x26405a80471c6e 0x4a46fa40478b02 0x26410b8fbe824f))) (q (q (w 0x11c05a84b50602 0xc0402383cf080e 0x26474786650132 0x3efc29389e4825b) (w 0x11c05a83010132 0x264822809913c6 0x10dc22e89a883eb 0x4740c380750b36)) (q (w 0x14dc29f890b1bda 0x27c44fa820d0822 0x2d425a80990bd2 0xc740ab88ed1172) (w 0x20dc5e188351006 0x263c096894714b6 0x260c05281f5008e 0x149c61986450afa))))))) (q (q (q (q (q (q (w 0x2d418080991f7e 0x3e6210bc0471312 0x85c02383d907ca 0x6e40fd4279816a) (w 0xe0c16e827f1242 0x3f2438481870e4e 0xb0c41c88131216 0x296c18e8eb7057e)) (q (w 0x9e40518e35084e 0x85c71b8c3306a2 0x251c05a83010132 0x11c0fa898f025a) (w 0x3efc05a83d50147 0x38b2023c0470602 0x4846f6855716ca 0x10ac52a89a720fe))) (q (q (w 0x29404a815f0cda 0x28c0968047096a 0x11e05a809903ea 0x11a051c75309d5) (w 0xe741f340b58dd2 0x26405a8b6e825b 0x11e02380a503d6 0x40f204cc3ff0bc5)) (q (w 0x6440740a58cce 0x1b8205ac01b002e 0xdb4294415f86ce 0x2b740d441f58f1a) (w 0x21f434441a995e6 0xc3c4b242178c72 0xaee14f8f7884f3 0xc0643886770d89)))) (q (q (q (w 0x36b4071825300e9 0x12cc408430f856a 0x179c4c7439d8962 0x10221eac985079f) (w 0x25aa203c3db091e 0x131420ec49d0936 0x13ae5b8876a884f 0x1642293c58509fd)) (q (w 0x1a2a294c58b008e 0x1254203866108aa 0x7760ee898c880f 0x30e22abc1770a51) (w 0xcb469e457d80c6 0x1bbc19587108b03 0x19f46718c0c8b07 0x103c34d84ad0966))) (q (q (w 0x35458b458b89ba 0x17065978969121e 0x140a2f6c5f31321 0x2ec00f89ff1ee2) (w 0x17be25684dd1d7a 0x14242568a7713fd 0x18be1698cc08c5b 0xc32337ce710619)) (q (w 0x3c52338cd531bc2 0x422266c4cd09aa 0x25c0c44673940e 0x248c7fc89488d03) (w 0x2dd4481470d921a 0x1c9e20e8c2a8e33 0x25621c9c3931235 0x189c4bc47538766))))) (q (q (q (q (w 0x22cc4c9476b92fa 0x1ef678089488f1b 0x1076393841d12b9 0xc82393cadb008e) (w 0x1f8e2b28aab141e 0x2e52404cb0312c5 0x130c2cd9073090e 0x20cc41b8b2f1786)) (q (w 0x11ec2ab480f92d2 0x3a0c29c853d09ee 0x212c05d88ea9027 0x395450784ec9047) (w 0xb745a5482992e6 0x2562415c9051236 0x213e4868923169a 0x3f0481380911ca5))) (q (q (w 0x16c45c248758b66 0x225e7698ee090fb 0x12bc42a887d10ea 0x12bc42a8896913f) (w 0x205469b8022912f 0x225c2d98b511022 0x191443e88550a12 0x1aac59d9009113e)) (q (w 0x21b4064882a8047 0x29740ef80eb1096 0x286c36783511a92 0x1f843ee873f14ea) (w 0x23fc2fb88f89023 0x42344088595030e 0x29b4284802318ea 0x14245f486ab2012)))) (q (q (q (w 0x2d8a011c6ab14da 0x243c3c68811830e 0x1f7c5268e6c9057 0x20ac46b871912de) (w 0x1f5c6f28c751052 0xd433f85e3078a 0x16bc2d8820101d6 0x76474183510d36)) (q (w 0x2cec8048ea51d2e 0x14435585090d4e 0x20f2011c02314da 0xadc15a8aa115fa) (w 0xc8406480eb078a 0x2cbc53a8b5f1432 0x259c0c385950fc2 0x208a3ebc4e3121a))) (q (q (w 0x30846a48a5d0332 0x2aac18a83510566 0x286c3ef8a4d0d66 0x3a5c79748298fba) (w 0x195c5d68e03056e 0x2d7c4c680c90b5e 0x20a44b4894b1606 0x1f7c5978a4d14b6)) (q (w 0x8c28790090fc2 0xfb2414c4e30d56 0x212c52e80c906a2 0x332416243ed9046) (w 0x2bca415c5b303be 0x3a0c6fb83651cb2 0x20ac1f68ea503b2 0x243c4808ceb11fa)))))) (q (q (q (q (q (w 0x143c4148595030e 0x1aac01187d709c6 0x25f21f6d0091676 0x22dc24e89490dca) (w 0x1f745978a1b0986 0x1d4c0c385950fc2 0x264c4b9850b121a 0x220457b88ea8faf)) (q (w 0xd4452e8c211a92 0x20a626580c90d9e 0xecc47f8e0b2005 0x3a607482b4907b) (w 0x36a42ca80c90fbe 0xecc47f8951030e 0x20fa41ec83d0dca 0x132c41480c901d2))) (q (q (w 0xfb43eb850b107a 0x1aac8048b3b0046 0x20a6675893e81d3 0xad418a8bb30e31) (w 0x20a437284270192 0x8c1f687d701d2 0x3a635590091676 0x20a651187df0e31)) (q (w 0x2da42d784f10d39 0x13c4581905889e3 0x1f5c59788331052 0x402459d802307da) (w 0x288c3ef85950d56 0x1b944bf40e981d2 0x130c52d849d1296 0x1f843ef8b2f149a)))) (q (q (q (w 0x243c83981870b2a 0x1f5c07489750a16 0x402459d802307da 0x13c440440e98d56) (w 0x61c2ca87df149a 0x3a44b3895d1202 0x2cec01186ab07da 0x1e342af876a81d3)) (q (w 0x264c2af897c87db 0x3245a485ca8faf 0x25e458b83b30b42 0x1d82404c95f12a2) (w 0x20242af8ad720e6 0x1abc41987ed165e 0x142c27883ed0fae 0x1aac3728c7509c6))) (q (q (w 0x3a40118b3b2012 0x94471f853887db 0xadc43c8d75056a 0xfb42ac8b5f0192) (w 0x13c659d802301d2 0x16bc2d88e592091 0x21e474b81d91d06 0x240c69082dd1232)) (q (w 0xfb42ac8975127e 0x2cec80480e91dae 0x202635580230a1e 0x296c4198b2f09e1) (w 0xfb440485651296 0x2cec80480e91dae 0x13c47d5896889e3 0x13c6804802301d2))))) (q (q (q (q (w 0x20261c181d91c21 0x20e416e8709122e 0xd5c18e8d21030e 0x259c49e890114b6) (w 0x77c2ee482992d2 0x324322884b0862 0x2bbc48a8b17178e 0x61c650838304fe)) (q (w 0x1aac28580511052 0xc741ab900907da 0x20b450d8833165e 0x8c52d88390e12) (w 0x333417d483d9676 0x2f1c34b84a105fa 0x23fc1d984c30996 0x2f0c807883d1122))) (q (q (w 0x20dc5978a1b0efe 0xd5c18e8833105a 0x144414851714b6 0x15a42b584f10a16) (w 0x1aac804802301d2 0x244a42acb3b07da 0xe0413f82dd15de 0x1acc41c87090706)) (q (w 0x208a43cc6c91d42 0x29746108d4915ee 0x272243ec6cd06a2 0x21e443e4897896a) (w 0x24ec0c38b170192 0x144414885511fa 0x402435580e90a16 0x20b450d8833165e)))) (q (q (q (w 0xfb427888971e5a 0x201242acb3b0046 0x122c38984190632 0xc0c3c28bc30b36) (w 0x1a5c24f83ad041e 0x204c38647858f4e 0xadc18a82511c7e 0x1f0c3848d75056a)) (q (w 0x34c08a87850986 0x23c428b80c9019a 0x252479b88bd1106 0x1e16537890d030e) (w 0xa2411d82370b95 0xe0c18d8276846f 0x1c2442781e5046e 0x1efc3e189cf0e8a))) (q (q (w 0x1e1454884cb0916 0x193c1db899f0eca 0x220c47885690ad6 0x252479b8959117a) (w 0x2a4211bc90d030e 0x23c4389848b0f0a 0xc6c48681871106 0x27a211dc9490632)) (q (w 0x132c3dc87fd20da 0x267c10682b50192 0x22f447883150476 0x8ee6ba894912b2) (w 0x9de3e187091011 0x267c3c0820d05f5 0x2f1c3c28697107e 0x22f44788b170986)))))))) (q (q (q (q (q (q (q (w 0x1c32245c9491e6e 0x122c3e182770e12 0x3cdc0c382370476 0x25643a98fa31316) (w 0x15ac2b48855121a 0x14441484b50ab2 0xfb435580e90a16 0x225c8048b3b0046)) (q (w 0x69c59b423789e2 0x1fb459785cb162e 0x252c3f585a11066 0x26344c9895b20e6) (w 0x20a444b82370f1a 0xfb4278850b00a2 0x1aac8048b3b0046 0x61c4078a5a846f))) (q (q (w 0x25fc487894b093a 0x241441e89408477 0x144414823b0abe 0x8dc63a87d70a16) (w 0x2cec01180e907da 0x33aa011c6ab2012 0x41642ca40e98abe 0x8ee0378554846f)) (q (w 0x62213bc2e70045 0x21121f6c29100e6 0x119c20d448b9972 0x2c05785231a72) (w 0x119e05885be8017 0x36415085a30f39 0x1c4437e872f08ce 0x130c11f81410886)))) (q (q (q (w 0x288c24e86b30d5e 0x11c47a42a1949a 0x1924302444391c2 0x134426d4467882a) (w 0x3c542d981a489e3 0xbec15382050192 0x2c6c18b8293034e 0xaf43c08a8b06a2)) (q (w 0x2a847588e968a47 0x16fe50086ca8b47 0x359a324c0d30989 0x1144a8849d0abe) (w 0x24a426088ff135a 0x5dc62c470d92b6 0x2f744ac478589fa 0x355c5978833155e))) (q (q (w 0x23fc386804712a2 0xfb4127470d9252 0x1d844be43ed88a2 0x13ac35047538ea6) (w 0x1d8612681fc89d7 0xca3dfc2eb0045 0x2d400c801b002e 0x1f4425a8bce8067)) (q (w 0xb540d447d19d3e 0x22fa402c6a105be 0x5c38a4809895a 0x3a7a38ac01b0032) (w 0xc5c40a8bdd00d2 0xc447187d3144e 0x5c02386e91c8a 0x3094169801b0032))))) (q (q (q (q (w 0x2bcc56e8a05035e 0x281446581ae80d3 0x3ab46128af315ba 0x6c00b881700d2) (w 0x28fc47440698032 0x1c5417480691d3e 0x1bac1f98d5a80d3 0x6400b881700d2)) (q (w 0x2b7450281af0036 0x2022034cc2515e6 0xd4474247158a12 0x3ab42b282cd1013) (w 0x1c5474f8af315ba 0x5c00c801b00d2 0x3972407cc25030e 0x20342d384a30ab6))) (q (q (w 0x381405a88e30fb6 0x2ad402388a70062 0x28140d78529101e 0x1c5474f8af315ba) (w 0x5c00c801b00d2 0x21b42b78bd880d3 0x1f6e24e8a288e2b 0x1f42406c63b0d89)) (q (w 0x5c2ac85650abe 0x3efa3e8c01b0032 0x3d72407c069167a 0x3efc579880f1d06) (w 0xd44166480f80d2 0x204e5798add0d9e 0x204a40ac24303f9 0x203c40d8a1b0fa2)))) (q (q (q (w 0x203e70e85e28fa3 0x1474272838f0835 0x1d02409c4a30ade 0x15645bf474186a2) (w 0x1a84202881c9053 0xb540188317146a 0xdc4e087d30352 0x6c00c80170f6a)) (q (w 0x12740348fbf03ca 0x1f44756804711c6 0x31940d682408353 0xa9c15282fd0956) (w 0x1e043ce8cc30e12 0x1a8440e88271516 0x28343e980b50b42 0x238c3c780371cd6))) (q (q (w 0x21c418a8741008e 0xc40348fbf05aa 0x205c3738e63035e 0x6c00c80170352) (w 0x26ea018c7d11d5a 0x21c472580310ec2 0x10456e86e71cc6 0x6a440b87d11d5a)) (q (w 0x5e00c801b002e 0x5c6ad86270065 0x293435780691f7e 0x1a47df8805103a) (w 0x130a00bc0171ab6 0x5c6894019a0b6 0x22da00bc0691f7e 0xe7c2f0401b8abe)))))) (q (q (q (q (q (w 0x286c6c740318b7a 0xce3ef87dd0f0e 0xde50d87711b1d 0x3752020c2e714d9) (w 0x154a05ac33d1cea 0x6a626c84db08aa 0xad20d7cb2f16bd 0x2a1c262424185ce)) (q (w 0x10161d988fe873f 0xc5c15290371f3d 0x1c943b98741853e 0xdbc00b47618e4e) (w 0x1b2c13386ce8f1f 0x1f463b8882c8f6b 0xdb41b78eed002d 0xeb41c584c68fa7))) (q (q (w 0x402c73248058de6 0x2a6c6e5481785ca 0x283c436483d8ade 0x369c00b484f9b96) (w 0x21562c2858707ba 0x34fa43cc5af137d 0x198400b487d8b5e 0x76443e48978cc6)) (q (w 0x22ce2f9895a913f 0x21e245dc11d0a79 0x1c431b868b088a 0x22cc4c848bf8cae) (w 0x238e7158b689197 0x138426f84ad0a25 0x183630685da89c3 0x234048808f002d)))) (q (q (q (w 0x23e251883c811b 0x1412048c17917d5 0x12ec04642cb8596 0x157c4ad44bd897a) (w 0x112c715860c907b 0x94c0df460d8b5e 0x140c3c284fe84a7 0x2644455894691d3)) (q (w 0x20547ad48ab931e 0x34c435741b7836e 0x23ae1128310902b 0xeaa25dc4bb1471) (w 0x130c1d880d3019a 0x35221d5c49d1b52 0x36ec049817503c6 0x1c7c6d443b185ce))) (q (q (w 0x79c41d808c922b 0x37e06f808c83cf 0x153a41dc54503d5 0x5a4d3c6e5123a) (w 0xda400b49a98b0e 0x359c48249af86d6 0x12746b349bf925e 0x1eae22e87aa9383)) (q (w 0x273e2b385930226 0x24bc0c380330b29 0xdc2019c41d11f6 0x36924ebc095012e) (w 0x12dc04649f586c6 0x1a8c28044b98972 0x188c225842e93f7 0x12dc25a844b8c3a))))) (q (q (q (q (w 0x11f431044b78d36 0x27fe34d86238c3a 0x12744b98a4312cd 0x17044ad4a018946) (w 0x5b40b582cc8b83 0x196c32e801682d7 0x2cd46db838682db 0x227c577898d04fe)) (q (w 0x14419681871df2 0x39cc174899312b6 0x16f232dc2d3123a 0x2bba2dec0210b66) (w 0x2eec174867f00a2 0x16c42ee85e107ae 0x256c2f6865d83b2 0x7642d885e107ae))) (q (q (w 0xad418a87c0940f 0x264474c80bb121e 0x3a9401183511992 0x28a60ec82e51542) (w 0x7ec2008c010d15 0x396400b828d171a 0x7fa0fdc1d90bc6 0x3a540288a330386)) (q (w 0x16cc2f180f903f6 0x5d46648ea71d32 0x7ee0ec8c211d06 0x28a40fd82e91195) (w 0x141c4d148cb940e 0x128c24e897512d2 0x25fc15387732042 0x252c6fa8293062e)))) (q (q (q (w 0xd940b881790192 0xc5c3e049a39e2a 0x268c00b83631296 0x1a6c2d988cb1cb2) (w 0x227c4c685a103b2 0x264448782cf1272 0x281c51481fb05d2 0x8b429148cb86a2)) (q (w 0xe72116c293059e 0x8140d38969034a 0x1dcc17d8b1b0722 0x12643a787250f06) (w 0x3c521cec3170526 0x8140d380c9034a 0x1dcc17d8b1b054e 0xd443a787250f06))) (q (q (w 0x1812291c3170526 0x146c23787350882 0x11be65d84a90a32 0x11bc28ccde512fd) (w 0xbec107820b041a 0x1dcc401877f05fa 0x23d446088870ef2 0x11be1e2898d0b42)) (q (w 0x14420183fd1d79 0x31c0d2822b036e 0x69c06489691e2a 0x11bc58d82a70722) (w 0xc5c116839d0a46 0x13ec0b8894b0526 0x2e7c4f78645181e 0x232c2f085dd0902))))))) (q (q (q (q (q (q (w 0x16840ec8351057e 0xb3c49c889f131a 0x28a40fd82e91322 0x28c3a841b7940e) (w 0x126425185188147 0x5bc0bb89751b2a 0x17741e2889701f6 0xb3407589910bc2)) (q (w 0x13743938d94845b 0x70c0fe840307fa 0x385c6a9828d1c4e 0x2ec2d9869b01d6) (w 0x264407c89750182 0x3d475385e3078a 0xb3c174822d1d32 0xb3444f8a2903f6))) (q (q (w 0x2ee0ec8a07036e 0x25fc6f2847f0b21 0x252c14980a30946 0x3a9c2f183c50176) (w 0x3e407a80c112ea 0x3ac116869b1d32 0xb3c17481b7059a 0x281c514893903f6)) (q (w 0x227c0ec898d0b42 0x11fc0bb80168177 0x6de2af8a0a8183 0x1c520fec4830a51) (w 0x33a4294422d81d6 0x37606e808c8723 0xe7635f8cb70d81 0x32342b280471271)))) (q (q (q (w 0x2fbc00b43fd925a 0x11be6e08d970807 0x22da245c48b116d 0x101448044fb8ade) (w 0x374c2c182ac880b 0x189c48f4519805e 0xc7c24188e88a47 0xd1a18fc50b07ba)) (q (w 0x113c4ce89a716ba 0x1bac0a980730a96 0x3f0469382e28b07 0x39c5b488970cc6) (w 0x184c1ff839d008e 0x1a2423b83c30a1a 0x44738824d0d22 0x1a6c352858300ea))) (q (q (w 0x1bac35f86c102a6 0x1a7457e8eea85c7 0xffc1ce804701ce 0x93434883c30a1a) (w 0x54c352858300ea 0xb8c37586bf0d82 0xb8e17582b481cf 0x337a1cec6eb14c1)) (q (w 0x1c344a644779422 0x244406589128b07 0x160c84680cb8bee 0x68c2ee45838a16) (w 0xc446cc82bd112e 0x160a2c8c30d06ca 0x19044dd858397ba 0x26604c868e8c27))))) (q (q (q (q (w 0x25d223bc4771c01 0x17820eec47703ba 0x11de1e28d711bba 0x264322867903ba) (w 0x17820eec351057a 0x35c40bd8ddd0582 0x31a331c679112e 0x224c34d88750582)) (q (w 0x198e33185db0bc6 0x694021c0f50085 0x17542ec822b02f6 0xffc3478ae3112e) (w 0x77407ac66307ae 0x10740e28c750b12 0x5e436f41dd8a1e 0x197c5e68acd002e))) (q (q (w 0x143c0ee822b814a 0x26ec430863f0c26 0xe743528151029a 0x52437586a70b22) (w 0x18d4320806304ca 0xa4c49c41dd81ce 0x11dc27243ff9296 0x211453a8bc30e32)) (q (w 0x191433c86d31082 0x143c1a882bd0132 0x31d42c483ff01ea 0x26ec31f850f0456) (w 0x7143528151029a 0x1bac3538591073a 0x218403182650292 0x1a5c07386350c82)))) (q (q (q (w 0x18c2c8858303ba 0x52432089bb0c6a 0x1a9435380e704ca 0x25b204cc39d0dd6) (w 0x3d64b0890716f2 0x246447c8b79122d 0x3d663a80f50bd6 0x355407a80331c11)) (q (w 0x18c56a850b18ea 0x1a9432089bb10c2 0xce073839d0dd6 0x316c4f140f58132) (w 0x3c246578772829b 0x22c44bb89811286 0x7165ef887711ca 0x37f40eec2930ec1))) (q (q (w 0x7142c1d08508ef 0x279436f85590c8a 0x18c3128aad06de 0xb3c132814910c2) (w 0x1b1c393863517be 0x27b20e2c6411376 0x71400b85290cce 0x26407a8bdd029a)) (q (w 0xe7437586a701ce 0x1b7c0bc86dc8133 0x1a9c174809881eb 0x409c13740998dd6) (w 0x24c13680331c52 0x39c3208189012e 0x16a20e2c91d0132 0x24b44ae890319be)))))) (q (q (q (q (q (w 0x16482e40a38146 0x404c27287cf0e8a 0xf1406380eb0146 0x167434d85b110ea) (w 0x9a413785e310b2 0x9dc0c4826d04d6 0x19ec13281510292 0x31d44dd841d0132)) (q (w 0x18d43208861038a 0x1bac5dd803301ce 0x9b45dd81888067 0x26433d80330dbe) (w 0xce07386410dd6 0x249a04cc0c70119 0x34d447c40a39d8e 0x28c60d853b0bee))) (q (q (w 0x28e16788470e12 0x306a063caab1231 0x7163bb81b3170e 0x1b1c63a80a30d9d) (w 0x9ae76783ec8147 0x29432f8bcd0d36 0xea44ad895309be 0x17ac0d985cb0bee)) (q (w 0x197c1358bcc84df 0x2f7c2d0898d014a 0x287c137426b8b3a 0x6cc3618315170e) (w 0x295c6728d691836 0xfb432f8ad484df 0x24940528189029a 0x18d4312826b04de)))) (q (q (q (w 0x143416787c90c82 0x1a9c07386c30d4a 0x53648e86eb0066 0x339a135c3571281) (w 0x21344108cbd076e 0x7143ca87e11082 0x2274431891311fa 0xd5c1ad892711a2)) (q (w 0x9ac8378f351eea 0x1b1c0518c751eea 0x407c284850d029a 0x295c6b481350c6a) (w 0x99401986c3062a 0x1a9c167891d01ce 0x2512051c6eb0d4a 0x53667a85a100b6))) (q (q (w 0x35a406589ad1299 0x1bac48e803314ae 0x2f7484640cb8146 0x1a9448e80cb0a1e) (w 0x772065c0a30dd6 0x24e44c6894b0b42 0x241c3ed8960838b 0xa4c2f581b312ee)) (q (w 0x246c6ab891683bb 0x1dec51581dd11f2 0x24c20eec2930e82 0x7765ef81dd08ee) (w 0x2f7c0ee85831285 0x11c05281890456 0x35a43208635038a 0x32c28580a3059e))))) (q (q (q (q (w 0x295c35380e70d4a 0x71648e86eb0066 0xc8414a8805133d 0x1c942bb8a2b0f6a) (w 0x1dcc3bd8a1b0dfe 0x35407680ef055a 0x218c47e856519f2 0x24f46f888d1113a)) (q (w 0x1b1c02c89271dba 0x24b402d893e83bb 0x142c0e2814d03ba 0x1a9416780a30196) (w 0x1b0c18a891d0d4e 0x18d40198d6914ae 0x240a019c6eb01ce 0x2a3c69a40a39aae))) (q (q (w 0x157c4af40cb9062 0x716149875081cf 0x30d20eec4151cc1 0x237c4cb422b8abe) (w 0x88425b426f8972 0x2eac00b42218972 0x36ba1cecdaf0b0e 0x27821cec39d0b0a)) (q (w 0x1ba477284778b0a 0x24421cec4b9073a 0x23ea25bc2d305ba 0x3a5a25bc4b7201a) (w 0x1014261450f8d36 0x1adc1d54405961a 0x1f843ef8b2f149a 0x24e449b855f16ea)))) (q (q (q (w 0x23ec497892b1252 0xeae466889910be 0x10443128b8309f1 0x20cc28e8f79134a) (w 0x10143dc8b2f0ee2 0xcc0c683ab137e 0x157c1f98904880b 0x63401983ab080a)) (q (w 0x384c38f8b0c880b 0x1f5c6b3453b921e 0xeac29d8405121a 0x259a202c18d0066) (w 0x24044b480e71772 0x63401983ab080a 0x12b425c84b50932 0x2454557439d873a))) (q (q (w 0x27e473d85dc8757 0x160e1b58016880b 0x53c12882b1068d 0x16463df81ea8563) (w 0x16a602380450edd 0x23f447d87051205 0x15946ff45d59202 0x184e50d8b2f1112)) (q (w 0x184e30983f31259 0x17543098df91279 0x286c7a185a10c4e 0x41f47968833105a) (w 0x16442d48047008a 0x92c0e140458066 0x1440e1cd4515de 0x16a61748b931da6))))))))) (q (q (q (q (q (q (q (q (w 0x7ac2c88045096a 0xc7e18f8aa2808b 0x1e322c8c4930819 0x17563578fa90e16) (w 0x184e49c878d1349 0x178a0e1c2e90385 0x16f40e14663912e 0x1434028850903b2)) (q (w 0x19ee02286798eb6 0x11c77d468f8f7e 0x3b241de85528dd7 0x12bc72684d909b6) (w 0x1c363a482a48e0b 0x1d06361854d15cd 0x147409c838d1365 0x27fc21747498a3e))) (q (q (w 0x26ec31e8f510436 0x2d231ec4b10a96 0x26ec2a180e1048a 0x126c2bb40b582a2) (w 0x126c55d86a0848b 0x486090808c8ec3 0x1dbe440808b0119 0x2323bccb11120d)) (q (w 0x2323bdca6b0b1a 0x24323edc9d91136 0x156c4b94805830e 0x14a40e0483192fa) (w 0x3f20e0c0970126 0x7409740fd803a 0x7e00f812e803b 0x232055c0ab0119)))) (q (q (q (w 0x12cc04640bd817a 0x2fe05f808c825f 0x232062c0c50119 0x3e4046412b8256) (w 0x496092808c81f3 0x23208cc1190119 0x384046411f823e 0x386258812e811b)) (q (w 0x2e2a097d03f0979 0x12e40fb44b38cd2 0x218632b887883ef 0x3c82097c12f0c79) (w 0x169c233463d824a 0x21d62b288d688cf 0xc92317c2930c5d 0xa43a44325999e))) (q (q (w 0x19ce33984c48e93 0x26243cc0e10d39 0x3d82440c0430232 0x250a465c5b10b66) (w 0xa846d448d78bce 0x5742ca42a19446 0x2cbc5fb48df8ad6 0x23a61ad8c1291cb)) (q (w 0x156c4a58a41127d 0x117414048f58abe 0x4e482585930226 0x23d428f851d015e) (w 0x130c1d983b51276 0x2cbc3b88bc31b52 0x1274419882d106e 0x20420d4281927a))))) (q (q (q (q (w 0x147c28e800b0226 0x1f7c2e3400b893a 0x1d1c3d2800b0f0e 0x2c0c59286b70e22) (w 0x234464c83af0502 0x130c6d484c110c6 0x2e0198949093a 0xed6236825f0e39)) (q (w 0x24fc4a586e91485 0x61c2ca855b0abe 0x2cbc5b5893d11fa 0x17cc4a388371786) (w 0x227c33d446d9066 0x171c23689408b8f 0x11b649d85f3128e 0x7ac4a082811ef1))) (q (q (w 0xcc4a18ad31292 0x2cbc0054281a012 0x157c0c385950fc2 0x2504140894b11fa) (w 0x3582005c93d03d6 0x3742140c7410afa 0x42022bec55b0f8a 0x250c0058f891ce6)) (q (w 0x171e07c862c8017 0x3c0a316c0eb09dd 0xc7a33dc0f901f6 0x189c2e9431f896a) (w 0x252c0a687bd1e0a 0x5364a289491eee 0x3f22e9c58d0119 0x5d471147bd82ea)))) (q (q (q (w 0x1f1617382c5140a 0x252247ac2770015 0x245647a89270576 0x2bea4a2c8390066) (w 0x157c1ad851d03ba 0x252c142828718ca 0x234444e86e9138a 0xb4c00585cd10c6)) (q (w 0x1dc447e88f5124e 0x218c3d78c1a90c7 0xcd441682a50d2e 0xcc4a489151eee) (w 0xb4c4a2877d0e12 0x3c14489892711fa 0x16bc3bd433591ea 0xea41dc814d0ef7))) (q (q (w 0x306c28687af0b16 0x25247bb82ad0192 0xb4c005877d0066 0x3c1402788fd124e) (w 0x2504257804711ea 0x11b20a6c945066a 0x249c00582bb1ce6 0x23d40198949029a)) (q (w 0x9dc8568926829b 0x25240a6893d0016 0x70a005c8fd0066 0x168c2d4414d80a2) (w 0xaee06a83aa8387 0xcd62ba835b0d9d 0x23ca059c0b313bd 0xeae2c985950882)))))) (q (q (q (q (q (w 0x11b67b7816f003d 0x11b6236816f0039 0x24222bac4930d0d 0xb7448645a38c4e) (w 0xb742d145a99246 0x25522d4c5a90a46 0x189c4b1477d8c4e 0x2276313896e90c7)) (q (w 0x19ea468c579164d 0x3e233dc3e307ca 0x2a479c8971a56 0x1b9402288f580b2) (w 0x242602381eb04ee 0x1a1c1b78475114d 0x39dc32f8d8914a2 0x14243ad48a78dd2))) (q (q (w 0x168c5138863122b 0x2f7c32f8ab0928b 0x20cc251874f0b3a 0x1ab4023876b0d66) (w 0x251416985a292a7 0x25144a9889c928b 0x11c3b583230526 0x245402243238d5a)) (q (w 0x424c44e89450ed6 0x11635683230f1a 0x148a191c6271301 0x1ab402285a9192a) (w 0x15fc2bd8016808b 0x369c200868a922b 0x5c44b826d171a 0x39646108e8302ea)))) (q (q (q (w 0x35e43fa440183b2 0x10041748c1905ca 0x30624a2c6ad0c4a 0x140c2ac850b16fe) (w 0x2bf425c85a30a0a 0x23ca4a9c6ad07ba 0xf7457e895301f6 0x29b46bc8c1891e7)) (q (w 0x1a2c0c480731bba 0x13c3fa84930812 0x7841608431002e 0x225c2ed85e31196) (w 0x254e4a286250d5a 0x1dac60c8a6d1211 0x159440f87150d42 0x3ac44e86ad0f1a))) (q (q (w 0x1784322865f0582 0x254c02185b11126 0x1ab44a285a915fa 0x15943c645e191e6) (w 0x1bfc3b584ed008e 0x1a846ca881b0946 0x37d240fc0eb0d5a 0x139a484c6e5095e)) (q (w 0x1dac2ad84a3187e 0x155c022800b1212 0x1fd4075889d0d5a 0xd440f8c1904ee) (w 0x17841e283db07ae 0x227435689450b52 0x239458645e191e6 0x139240fc8630936))))) (q (q (q (q (w 0x37d24a9c4a3187e 0x12bc769812b0722 0x1e342b289530ed6 0x114005881f1c0a) (w 0x227435682770fea 0x17d460c439191e6 0x148c2d18391103f 0xf143be86ad128a)) (q (w 0x265e2fa85228723 0x178a4d1c63d002d 0x37d24d3c8971532 0x1e34720876b097a) (w 0xd440bc836f02e2 0x22744a285a9058e 0x306457e85e111e6 0x1e322f0c6ad04ee))) (q (q (w 0xd441b782bd101e 0x203c31e8248901f 0x1784350881b1436 0x25142d482771832) (w 0x18f22f0cafd0d5a 0x2a407cafd06ca 0x1fd4407881f008a 0x251435685230bc2)) (q (w 0x225c66580168bc3 0xe463be83910bc2 0x19144a285a918a9 0x1e3460c88f3113a) (w 0x1ab41eb88930cbe 0x9dc35a8b3e8b53 0x191432f878d0b52 0x1ab41c883d71126)))) (q (q (q (w 0xe463be88f3113a 0xfcc206850d10c5 0x9dc3fa85a3009e 0x1df424983db128a) (w 0x372c3b543918722 0x300c18883510256 0x90e0c4824d0486 0x25141c889971831)) (q (w 0x168a1c8c6ad0efa 0xd446cd43d785c2 0x76455082cd0fea 0x21b46f2876a8b53) (w 0x11fc2d480eb1ede 0x198435681d90bc6 0x16a62d885b30d36 0x16a4121c2430491))) (q (q (w 0x9fc04b85b30b62 0x1c2440d86ff1436 0x30641eb86a1104e 0xf8412142498d5a) (w 0x2ac424085db03be 0x1a8440d8a1b0492 0xf5c33080970f1a 0x148a121c6ad1832)) (q (w 0x17cc60c42498bee 0x120635683e18722 0x2cfc41f8a4d0ba9 0x197c3c686450aca) (w 0x120624082770d5a 0x140c1f9850910c5 0x2c1b282cd0bb2 0xe742d187f5008a))))))) (q (q (q (q (q (q (w 0x3ec1c883ef04ee 0xe7644b8481113a 0xf82240c5f90a45 0x30621cec6ad073a) (w 0x12041c843e18bf2 0x17560ec85e28b53 0x1a222d4c39d0b52 0x7842818c030d46)) (q (w 0x11407c82c71836 0x9dc3fa8d2b0bc6 0x189435685a91832 0x2cb425c839107de) (w 0x17922d4c39d0baa 0x2cb407c82c30b62 0x1fd41f988628bb3 0x1bb413b85090b46))) (q (q (w 0x2a6469284750d0e 0x141404886ad03c2 0x12e42d485d90a06 0x178c312839d165a) (w 0x1143fa4091873a 0x3064022c2770016 0xb3c2d4c6ad143a 0xd442ac84fd0592)) (q (w 0xdb43c6836303c2 0x1bb22ecc0910d5a 0x1a2434d82c913f6 0x9b42ec85dd0cf6) (w 0x189435681e106da 0x16a22ecc091073a 0x1a6c6f2876b0abe 0xe7416485dd059e)))) (q (q (q (w 0xd940bc80fb06a2 0x5c1b7878d02e2 0x24435683e50bb2 0xfb402286ec8b53) (w 0xe441f785a903b2 0x5c1b78365073a 0x24435683e50bb2 0xf8635683e0808b)) (q (w 0x244570867b0599 0x15645db45a9808a 0xfb40c386a30a02 0xf8413b85a30fea) (w 0xf941ce839107de 0x307c25c82c70126 0x3ec16681d90a46 0x11604880450b52))) (q (q (w 0x1a8440d86ff1b9d 0x12042ea83d7078a 0x11c3b588a71832 0xe741c886250d5a) (w 0x7ea048c045113a 0xf9c121827705d2 0x2ac42ea85b11822 0xe741c883ef0c4a)) (q (w 0x1160488045113a 0x11602282490721 0xc8a048c5f50511 0x9262f38243808a) (w 0x2dc38882f51d85 0x403c3ce851f02b6 0x128c2748c150b2a 0x16144d4415b8f0e))))) (q (q (q (q (w 0x1acc11f815a8647 0x209452686ff1786 0x56e2ad881d1036 0x90a1c8c5eb0a45) (w 0x114c6eb439d8bd2 0xf861ad8c4687af 0xf9e1c3827f0d19 0x128c2b880ef09d1)) (q (w 0x1ba453087f48903 0xaec35682491832 0x11426081eb0ed6 0x148e35682491832) (w 0x16543ef82e70d29 0x15bc15d81870fea 0x1dac24e8bdf113a 0x306402284c103d6))) (q (q (w 0x1ab4291878d0492 0xaec52387f48a47 0x11426081eb0ed6 0x92460c85230a16) (w 0x1161ce877d0d5a 0x1df41218e730721 0x30640228863073a 0x1162d186ad0492)) (q (w 0x3e2121c5830dc1 0x3b3460f42498b62 0x89477e8fc7002e 0x1a7400980e11706) (w 0x289c48342bb8b5e 0xe46498897712c2 0x3c8a1cec0c51689 0x1b94005427b84f6)))) (q (q (q (w 0x19f42f1452380b2 0x284c1ee840d0582 0x15c664486708583 0xcd438e83b71a75) (w 0x179c44f89868b07 0xc5412045a398ce 0x3c3429a45a98192 0x27d429e8c6d002e)) (q (w 0x1a742c681e70256 0x32fa29acbbf095e 0x157c14385830306 0x2322ecc7e11082) (w 0x27aa2f0c5b10b66 0x6a2f2c8e9141e 0x21545e045f9a116 0x2fc41eb84dc8cf7))) (q (q (w 0x10c21ebc4ad0a12 0x10c62d985b1011a 0x1f1a33ec08d0569 0x3a92346c3211ef6) (w 0x14a43f246b58fa6 0x26823bec0970126 0x2672076c0ef01da 0x5a22bc07308ae)) (q (w 0x1f96185836506c6 0x11f421747f598c2 0x1fd2407c61d0c42 0x384112880f13fe) (w 0x41a3fac69d1136 0x902407c18705ba 0x16a46d442418192 0x2c372897f0d66)))))) (q (q (q (q (q (w 0x29344448a5b1272 0xcc4c989691446 0x207e13b8d548b53 0x21f44e481df01c1) (w 0x32473c858a90ab 0x1ddc2e582ad0752 0x184c2d088330fda 0x1ebc42a898d0f1a)) (q (w 0x42340d9850d14da 0x264c196892505a2 0x184e40f89390066 0x25a438686970a75) (w 0xcc4c9832d0c26 0x207c49c81b305a2 0xf142054613924a 0x27d41b280168817))) (q (q (w 0x103c64484930ce2 0x184c645478d8b16 0x314c4ae4613924a 0x9440a78074903f) (w 0x22ec216809890c7 0x224e25e8153029e 0x1afe35f870f0d85 0x1afe35f8c3b0e81)) (q (w 0x16962d282990e49 0x3e2361c5612095 0x226c046470f8772 0x22760de82b70e83) (w 0x22ee1dc808709b9 0x2682479c0471159 0x2624a2c8b910fe 0x9dc77c499781f2)))) (q (q (q (w 0x384a4d0c95b1272 0x26842e088330066 0x2dd42d487de8b83 0x24e413b81eb18ea) (w 0x2474393890f0a76 0x184c4b485c10a16 0x15f4375897e8a77 0x256c4878187130e)) (q (w 0x14ec28684c115ae 0x24e22d4c6130f7e 0x14ec48785a90cb6 0x1d6c309453b8c26) (w 0x168c4c8453b8a76 0x14ec2f645a38a76 0x11842ca45a992b6 0x17062d78d7288c3))) (q (q (w 0x6222f6c53b1909 0x1874344821704d2 0x9a60198d00842f 0x26c0f482d71189) (w 0x415204dc1b3013e 0xcb452c879705a2 0x23c443e81c70136 0x340413b88cd04d2)) (q (w 0xb446dc90548137 0x23c413b88cd065a 0xcc47886270066 0x1e403d8053116a) (w 0x26c02a805700ee 0xee426c409b9a02 0x26c2f58bc4813f 0x15403d805300ae))))) (q (q (q (q (w 0x415204dc07700f2 0xb8446241c7865a 0x156c2b2844284d3 0x20945e1900e85af) (w 0x1d2134c2690d42 0x1a6c0184443823e 0x23346d181c68063 0x23b20e3c2cf05d6)) (q (w 0x1f7a309c2690066 0x184c478900f1b42 0x196c3df88cc8cb7 0x26c464826911da) (w 0x1bae2f488d48cb7 0x15c32d85e91789 0x1e402a807b00a6 0x23b23cbc8d500ee))) (q (q (w 0x71c3cb82691726 0x26c464826911da 0x71c01988f0838f 0x23320e3c26911da) (w 0x355c21383150482 0x235473988d90d66 0x1f7c2be8b2f149a 0x145c16b85970fc2)) (q (w 0x26c464809d0142 0x196c5e2826911da 0x15403d805300ae 0x71c46e807700f2) (w 0x276462861311e2 0x26c4648e730dd5 0x1ec0298057178a 0x7ac03b807900aa)))) (q (q (q (w 0x23b432d809d11c2 0xe44da405384d2 0x106a013c053004e 0xcc4bd40558f5a) (w 0x1de04a87e480af 0x49408d842300e9 0xad203cc225043a 0xb945508cc91196)) (q (w 0x26203dc1d91d4a 0x36ea04dc4bd0242 0x9b4528409d9046 0xfc27640a195c6) (w 0x11c46085650076 0x1f845ba88908237 0x23042b2811b14ea 0x179c45c411b808e))) (q (q (w 0x18c409d888a8243 0x147c35786b30c66 0x212401988bd0a3a 0x1fc00380050006) (w 0x29fc3e38787149a 0x15bc27787cb0fee 0x46c45684a30076 0xe090803f007a)) (q (w 0x22644528b0d1121 0x228444a8b5d1c0a 0xc46085e90bd6 0x156c27787c71446) (w 0x128c01d803f0242 0x484374811b115a 0x2252001c0031182 0x17a42f588a110ce)))))))) (q (q (q (q (q (q (w 0xe09080031152 0xec0c38a850d41 0x29419140058072 0x17dc5ca88a0800f) (w 0x13c44a8b1f090e 0x20dc5e1875b1122 0xc458855f155e 0xc7c7588502807b)) (q (w 0x12d42fb88a107ba 0x9dc44c803d115a 0x1ba446080031162 0xf43ad8894807b) (w 0xfcc44c403d917a 0x229400188b104ee 0xf42848891117a 0x17dc44a403d8066))) (q (q (w 0xf413781c28237 0x228408d80031162 0x230201ec03d147e 0x2cd432a411b91e6) (w 0xccc389832d100e 0x2cfc13b8c171132 0x29343f08841197a 0x159427687c714ea)) (q (w 0x1f401d8849007e 0x22c401988bd00fe 0x14c01e88a90006 0x1d140c3810680fb) (w 0x156c44884e70f9e 0x402445682cf0946 0xfc03e88c1008e 0xf445480390076)))) (q (q (q (w 0x2254407889080fb 0x228401c803b1ce6 0x224201cc73b00fa 0x229439d803b1bc6) (w 0x9dc44c40398072 0xe00188b10072 0x13b46e385650235 0xf4454803b007e)) (q (w 0x12001c0030dfe 0x224400188b905c2 0x163808db28007 0x3da01cc49d1469) (w 0x24f201dc5b10b66 0xf64a3893f0ec2 0x28146a4836f01f9 0xb243de82c4807f))) (q (q (w 0x1fe2f9895880fb 0x1a343e383af0b7d 0x21342e788510642 0x3f602980030ade) (w 0x2d5a08dc5e9120d 0x14c38841218006 0x70e02987128277 0x1bf2030c05300c1)) (q (w 0x14c04241c780a6 0x14c38b40858006 0xc38e42418006 0x14c383426980a6) (w 0x14c4cf426f8006 0xc37742d78006 0xdbe00186f6863f 0x108e029800315f1))))) (q (q (q (q (w 0x1be2213c0030de5 0xc00744e78006 0x13b600186fa801f 0x13be001805319b9) (w 0xc9602980030649 0xeb2281c00318f9 0x14c5e543ad8006 0xc029806a8c27)) (q (w 0x19560018d4080d7 0x32ba32dc003198d 0x2a2375c00300a6 0x14c57d40a980a6) (w 0x14c25246ef8006 0xc02983b6894b 0xc0298734876f 0x14c0018fe28de7))) (q (q (w 0x5f6001817c8def 0x1be600180531fdd 0x2fe2026c0030099 0x14c07f46fb8006) (w 0xc0298d6481ff 0xc02985be8dfb 0x14c00185188b7f 0xc02987488a33)) (q (w 0x14c00183b48e0f 0x14c00181dc876b 0x14c00185d883bb 0xc02985828bb3) (w 0xc02983aa8b07 0xc02980ec8757 0xc02982a081db 0x14e02989448007)))) (q (q (q (w 0x4ea150c2690275 0xcac81c4711863e 0x15603080548e27 0x25ea030cf7d0275) (w 0x25c4768855b008e 0x1c7611290248e2f 0x10947c6889300e9 0x1cd6094830d1aa6)) (q (w 0xc4c31e81a30d39 0x25409381790252 0x1cd416c4127895e 0x12bc0bc81771f6e) (w 0xd946a94127824e 0x49e09481271f96 0x1cc439ac0450d5d 0x1d161b28e168e77))) (q (q (w 0x49c01081290126 0x3cac12a8d6e8e93 0x16d416c8e4d043a 0x49c2578a15085a) (w 0x379451241278e92 0x21ea12ac4af122a 0xb6644388770c8e 0x25023a2c745002d)) (q (w 0x24e23a4c92f1baa 0x6c48947619bfe 0xdb43c74797924a 0x3840e985bc8f1f) (w 0xf0c340829083a7 0x77c0184291933a 0x25ea018c0e1095a 0x16f62ac855f16c2)))))) (q (q (q (q (q (w 0x152c31f83bd1fcd 0x1ef604684da8d03 0x8ea3e5c1b91e2d 0x1614755423b80e6) (w 0x1fde1a981dc8f9f 0x21e2403c7a50275 0x11d41274823844a 0xfb637489ed07da)) (q (w 0xec604683b11c45 0x772424c7a104dd 0x4220eec20d0416 0x61c16e880f015a) (w 0x203e5ba890a815b 0x2f0450986610f09 0x1d540e547859546 0xd1415a41cb84de))) (q (q (w 0x24c294415182a2 0x179c4bb4755812e 0x219e0b98ca490a3 0x120c5ed8e4502ee) (w 0x2ed2241c3670dbe 0xb3c2c0487b830e 0x13144b586971726 0x160606a88e5161e)) (q (w 0x1604443c05712f9 0x1a7c02b45818d3e 0x2c5c47288869117 0x35434f858112a2) (w 0x221e1f9897c8b03 0x24bc448c7bf1731 0x1a545bb48938b02 0x130420e82eb0b3e)))) (q (q (q (w 0x2544510850b18ea 0xbae2c0892f1126 0x24bc17587bf12ed 0x16044978b1d0b02) (w 0xbac445897c85d7 0x22444a842eb920a 0x1606175895f1f66 0x14246b688650aa9)) (q (w 0x31d42ca4865895a 0x24140c382e91492 0x25f455788371786 0xbac4af80330dd2) (w 0xbae5dd8581125e 0x8e173802317a6 0x25f448283f3125e 0xbac1c943f39116))) (q (q (w 0x24c1b288668727 0xf640fb80f90b1e 0x12b42e08f4d0b1a 0x21e20fbc50d1136) (w 0x25dc32b85af1406 0x25ac65683510bd6 0x246c1c9890503ee 0x14ec1f9895f05d6)) (q (w 0x25f4011892f065a 0x162a1c9c69f00ae 0xab435283a90192 0x1ddc4a887ef0b96) (w 0x13c41985f70fda 0x25e43b585a1166a 0x6cc168832d0726 0xbac48d8023125e))))) (w 0x15c4be83f312be 0x8c02c43938d3e 0x8e17583930016 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(1,15385147557460670873604),(2,9334894773944630706324),(3,140754602942679),(5,16711630906),(7,1842008533760098308),(8,139101912670389),(9,1062978720179380399),(10,562982392772861988),(11,13825851550),(12,12988039103447581737037),(13,210015244476475),(14,981874339568910491),(15,981891931754954907),(17,139654688620634),(18,118210252177567),(19,23576857594774246886965257),(23,1387139475112747028),(24,127007888924872),(25,2072825),(26,14362566807),(27,15237857384426896056402),(28,544985588395606036),(29,1040456322922045591),(30,614082944839155207476097794104),(31,9408960991558978814115),(32,136903493492917),(33,106663500832919),(34,15704498285),(35,2089179),(37,960664442732669702551944470537),(38,6896781920933711382196289064345604),(39,1376393),(40,1638537),(41,614054530138126393590352691218),(42,262466865186226009010262474756),(43,139102851629146),(44,139650057699387),(45,92367500042293),(48,222852178285389729306398310404),(49,15906611389),(50,96725281459813916304801824),(51,572025879535271996),(52,136903023509662),(53,3136257270044453732370),(54,28186492960),(58,13691617436),(59,103366643761311),(60,8670884048183659585691),(61,127006210957481),(62,117660093563043),(63,138551887888505),(65,102266125508775),(66,222656339492894),(67,107214464581781),(68,954864288220373155),(69,104465954054307),(70,959373385405841557),(71,572007186294161470),(72,1369160810462822444),(76,7748506298356499398804),(77,8080547691683472654484),(78,8486457138194614124706),(79,8117540287063797604547),(80,1153061707843240111),(81,12544749790476303507509),(82,17181958319),(83,8781713157805590405283),(84,307032101584111000490510352388),(85,13020446739),(86,84635064150061134695833608),(89,10182981076688318988309),(90,76472712510875412037148821),(93,139653480259710),(94,106663500800149),(95,116011497177237),(96,122608902586519),(97,14967005335),(98,116011497177243),(99,14094276335001854787624),(101,571989591826178073),(108,10182836931263069331474),(109,10182981046451145187346),(110,873797844385112213),(111,959373384130732181),(112,14295916706),(114,124808798470341),(115,981901275522916436),(116,69827377717307),(118,215425143324316055107249823748),(120,1252017190694215698),(121,1252047977422446610),(122,140754603065503),(123,968380583385489559),(124,118210520432791),(126,14093884486097729937493),(127,2877899257575834312722),(130,18790940677),(140,873787398823321755),(141,15435636760),(143,873801142919995547),(144,4650170895791857633998238900579148995649224708),(146,873801142920011931),(147,120410818961567),(149,986394983572717723),(150,963883583579685063),(151,9335110968719795970211),(153,9335034398176925941915),(155,562984042241630233),(157,1747438439814627332),(159,126451958202462),(161,15384854791045540691988),(166,9187518990184523047074),(168,1139532214109118621),(170,8117427683325660840084),(172,990910129817329860),(173,933444572574871295301431951364),(174,210015244001311),(175,140754602934459),(176,193522570027088),(178,23623090205),(179,12617996332616565383199),(181,11141390495),(182,16040943774),(190,58487938554180660040417698920708382724),(192,833265448409931938),(193,193520354959385),(196,97318457409704),(197,1319068),(202,136350717116519),(203,124825206662251983023669283),(212,71636972352453842398707867),(215,231453036814356),(216,1914088669464338473),(219,4685954936513311146016),(223,94569275629730),(224,140203504877743),(225,1769956437951479812),(226,1927594522087743541),(227,1805985234970443780),(229,2877899263074399174686),(230,1324114368627269666),(231,76171477274741064618967096),(233,8523359649486220099753),(237,104465350025366),(238,264946674236744958718098243588),(241,1035923583082487970),(243,8670969634721742938274),(245,136904634491092),(246,138553901154377),(250,1148547113099706574),(251,628948804260195807888932413627),(253,1040438178899984553),(254,131406606549150),(265,1342130966160039973),(267,9445804952208749117608),(268,846779545894019226),(271,68311909709049317496742046),(272,8781708643209840279710),(275,71939794188730202393526444),(277,1720444883825385563),(278,680113370104029271),(281,98966516719765),(282,114859537981652103437107245),(283,193529750831198),(285,138553297944749),(288,220457316237342),(289,9445881505703886545070),(290,1860056470931546191),(292,1040456322922070167),(295,1153052360450621608),(297,130303403532450),(298,75264266333643692385353882),(299,8781713157803979792557),(302,1139540462862295221),(306,16980484252),(308,213860246470686),(309,981886981871714367),(311,217708537167902),(313,103366643802266),(315,16711999669),(316,1117009269243183173),(317,131405465510039),(318,206722414092372),(320,1153060608600088757),(324,1369121227842879528),(325,206723622051942),(328,9445795927414959079592),(334,38387342839918694645800982),(336,23576857594774246886965252),(337,102761830983068566870712357),(341,25234817145),(344,103916332425365),(349,1062978720179593403),(352,636371003628730037006878843016),(357,74961924211786391649665174),(363,215509513912350),(364,1144042963648503813),(369,1121499673456353428),(373,136903828775002),(376,3121461),(380,14499546182396724600850),(384,1139542112129949884),(391,71636714043979869497786549),(399,1751936541212688388),(400,1540282755446382662),(401,140202699579566),(402,427445830382119131187872109894350653554741),(403,208915598368797),(409,208915598319661),(410,210015244476447),(413,112162871140533),(420,140203236507835),(421,14228742341),(426,1414162722144378906),(430,572017629775437850),(431,210015244214303),(432,14905536699748875354142),(439,1787965338231652356),(441,69827377963095),(446,9187325324954648723604),(456,569518312350674127655717527608),(458,9298276010873046073464),(459,119860593516741),(462,1053968769662337179),(463,194069507227668),(465,981900731069595851),(469,106389493939676685070073860),(470,1769961388371099652),(472,5050889508412727688091282686795925),(474,1751961284318208030),(475,1751970081485447198),(479,112163609419970),(480,116561655931074),(481,1153051260670771376),(483,1540282755446284355),(487,138555109113959),(488,12027664488512367419458),(489,12027736546106405347394),(490,138555109982332),(491,9187500984034565619860),(496,25636626463),(499,792359005176811855153662984224),(500,14228349077),(501,1035945575462789314),(502,9408961004754393481384),(508,1053937981793280162),(510,117659824545844),(511,1144016572014116915),(512,1062976519142834345),(513,1153061706769481902),(514,71939757277240852282425507),(515,8523328119890110709896),(517,972888033585070151),(526,119861130461267),(529,69786640229295907529778241769937715204),(531,1769950939722170372),(532,932356736383549611),(536,8523418196279563821224),(542,7343049350197241128486661276581930),(545,7527145383217088184475),(549,71939757254718455763452074),(552,1153052360316616880),(555,1153043014602039464),(560,1585451791888744480),(561,210015244394575),(562,1540300897388240918),(563,13355929156956256428111),(566,119857237680279),(567,140754603040983),(571,140754602877135),(576,1540281106178498585),(577,9445881520548904427707),(581,69825297252411),(582,1513254010252525640),(587,121510263562434),(594,115759333264102049813536772),(601,1148547663124029642),(603,12080971833),(604,14430134434),(605,1058467972921188506),(606,14698569890),(607,981902380739748003),(614,65592084914384825035800735),(615,1035952722691031239),(616,117112149319766),(624,9150575969589370847380),(627,1805979736741134340),(629,4464535452037144838166),(630,1823994135250616324),(631,164710790219356045436617577131360754302980),(632,8117540287059636199510),(636,208922914226301),(637,1720444882751512635),(641,1751946989861617668),(647,136904701534377),(652,6247170344760028166065747717668868),(657,9372067506162419269800),(659,9408812373322977894598),(660,122609909481630),(664,11806871069256799731771),(666,1058466873409708219),(669,17047691390),(679,138553297944788),(681,112161730027669),(683,122609909481623),(691,23623032863),(694,1540287703517159503),(696,1135011572252835989),(697,1720444883556851791),(698,1153052362329940169),(699,1860056470931521615),(702,463920795237294112),(705,14353287334229856444462),(708,139652943790294),(709,77681453863057001704226952),(710,15772303523),(712,972891332456005768),(721,17047576702),(722,227054654545955),(724,17047289982),(725,139653412798585),(726,1896074272699867186),(734,626472621138477368489003647071),(735,1032557449865676729472736837653),(736,129208120172745),(739,616563660731806546457431392418),(745,8670929096825860694165),(746,130857387475113),(748,69787045909674421252506660042623361028),(751,102266259726501),(752,1040456322788008085),(754,572004986935042073),(758,17047027838),(759,616563660768709048951132160180),(764,572007184414973977),(769,11806488197316097802265),(774,1067482319807004875),(777,255041944849009797557095907332),(785,1062978719843999914),(790,12618253041643951898694),(791,1387141124380106772),(797,139104127639708),(798,8633950029289935356063),(804,1531270608053313561),(810,14463967798669093511201),(813,1787979085415464964),(814,136904701403305),(817,127006881923230),(821,8671010170415783207082),(823,1139522868662984858),(824,9298014799895232462997),(825,25692699185058131325648904),(828,1121523315103924393),(829,77077802691061421352493225),(830,7859186777094421389474),(832,1139527817472065737),(838,423386199433461828),(839,1121524965579645097),(842,126037305911864475186274386),(844,382840057146810393),(852,1441185969646010393),(858,1148544912062849193),(859,25502392365),(863,1153060608600088763),(865,23623065631),(874,140203236516055),(875,140203236507863),(877,3320792278522405650501),(882,136903896236219),(885,68623626614880074489707731238575890436),(887,1022576859755666034014544347166),(888,1441184320110108703),(889,225328059175747842285173432324),(890,76170481051469804786319514),(891,940872817863775675576148656132),(892,118487717253442801672716334),(893,127242578785220564174970884),(894,25692219515670119061798916),(895,3383639),(896,11476992165),(897,136900540416150),(898,8634062633576015929516),(899,57491017589530227693566688098145968146),(900,3547457),(901,572025879535640670),(902,4611956265194912890916),(903,7933059328929877475479),(904,22972025741072761161400324),(905,1441185969377550365),(906,572017631923200022),(907,136353804124255),(908,193528408555606),(909,15975150601404246343700),(910,1058448727910678691),(911,3121493),(912,1387141124581662740),(913,23624146969),(914,227055728476210),(915,117661972283475),(917,3219733),(918,3252501),(920,25569468472),(921,3350805),(922,25503285373),(923,3252503),(925,128651250049080),(927,3449113),(928,1058463022568456341),(929,27985420396),(930,8634004070835323945114),(931,3186971),(932,76472601726818826393698356),(933,25703718965),(935,231453774987314),(936,235302065684530),(937,12544920997088782680149),(938,14967029935),(941,16711876777),(942,3186987),(943,3219755),(944,14094456488886111289396),(945,3514715),(951,968380585264742569),(952,3383643),(954,1058466321506148515),(955,3449141),(956,1693479911849508917),(957,1058472920723636418),(958,1148544912935313583),(959,3383611),(960,3416379),(962,1040455773166674121),(963,3416411),(965,210015244574799),(966,42706561113707650955587862386913476744),(967,17114448063),(971,14094456488885305958440),(973,38387342839901100647579680),(974,229254751731762),(976,3252551),(977,136354072313897),(978,3187019),(979,3219787),(981,10441334571815429300290),(983,140754200207561),(985,25703719019),(986,210015244501039),(989,22884892697),(990,66498890031626629506572450),(991,136904701288617),(992,66524614721561),(994,1121513968047136934),(996,139104127262869),(997,99517145047188),(998,1765455589385273416),(999,1148536116775346377),(1000,3121499),(1001,1148544912062931113),(1003,1144052858447954015),(1005,129207784612002),(1009,572004987136688190),(1010,113262315659434),(1013,208915598770235),(1014,3449189),(1018,623993115094176569690804412596),(1019,2170443155347562347836541241622532),(1022,3383659),(1023,3416427),(1025,3481963),(1026,16912449569),(1027,1490733261054509060),(1028,860257354125074464),(1029,14905469169396917846062),(1030,1139539913106489500),(1031,193530690469982),(1032,68726725263385),(1033,7018560573591415235427003204747340),(1034,4612172458870298001482),(1035,9335115467919631753385),(1036,127008492937411),(1039,8043744303014377939028),(1040,1441184869328953369),(1041,1058470171541725355),(1044,14966267929),(1045,15503655075),(1047,563016481123041336),(1048,1135026967227105375),(1053,1121522765885300893),(1054,1144024262890971208),(1060,179775386009630),(1061,828761848514101396),(1062,1720444884026613847),(1063,572007186294095894),(1064,126458467917914),(1065,130305551278274),(1066,15772475605),(1067,777501304935034428973220593690),(1068,995399983804268701),(1070,76171108344370893684162716),(1072,129208120066204),(1073,112162870960277),(1074,76171514096173275925807300),(1076,1540282755445907475),(1078,1540300897656692758),(1080,140754468643004),(1082,572004986129989654),(1084,15168348322),(1085,68725785460761),(1086,15772475558),(1088,7748506298356835000468),(1090,76170370389032406965911748),(1091,9298140847352108720153),(1092,1531292598487392281),(1094,193526529507386),(1095,945859288190328995),(1099,16040911006),(1101,15772328131),(1102,71032251044096713132679330),(1103,15772475561),(1105,130857722060849),(1107,140204444582119),(1109,9372081032902474661998),(1111,13355938164155175510058),(1113,139651399532665),(1115,210015244501051),(1117,65289853518031811457220764),(1119,129208120090800),(1121,8338932739496235008195),(1123,98966986522773),(1125,127008827957397),(1127,1878059875398467634),(1128,14094852773211485650975),(1129,71032730830600308625367227),(1131,126456320434234),(1133,140200283406502),(1135,210030344265759),(1137,1058472920656478411),(1139,193522570059856),(1140,210015244443679),(1141,1058449279075770522),(1143,15168364757),(1146,1144051207033487528),(1147,15384854805890759827492),(1156,616564869915907603014637543578),(1162,122610245099694),(1193,4612109406825978839093),(1226,1369127825113989160),(1227,7933045814280355790996),(1228,15532581896262875619353),(1229,1148547663123751107),(1230,1153051260938977448),(1233,70729761379816968920875170),(1234,208915598770229),(1235,1040444776909365406),(1237,2761035),(1239,140201558532283),(1240,15906726044),(1243,140204713017564),(1244,140204713017532),(1245,139103053717676),(1246,1711506412302450790),(1248,423388398456578073),(1249,1135037410910306460),(1250,11806753909694045552688),(1251,140754603040958),(1252,15772475602),(1253,71939757254720105903128732),(1254,463922444504834121),(1255,479135186802387433974197980284826299883538),(1256,8781650092566125297735),(1257,1540292101295194191),(1258,995399983804162202),(1259,139651869827258),(1261,1148548761293119647),(1262,1391659017658638358),(1263,10182981049200192692242),(1264,140754602934479),(1265,140204712902863),(1266,140204712902846),(1267,128657827389637),(1268,1630363545428901930),(1270,140204444598494),(1272,563010433741979690),(1273,563010433742094389),(1274,129205167055002),(1275,129208120066218),(1278,1342104578082299938),(1279,1062978718837366954),(1280,9445868009742907695187),(1281,1071985916682657955),(1282,136901345722518),(1284,968391031363518614),(1285,4685954936513512472608),(1286,140754468823260),(1289,1040449725718405270),(1290,8670969634170376511647),(1291,1387210943570026501),(1292,103372529658065006959230998),(1293,3383679),(1297,3416405),(1302,99517145071766),(1303,25703686200),(1304,27918278712),(1305,8781587028974920605832),(1307,15436029957),(1309,27649843256),(1310,210015244476478),(1311,140754200223945),(1313,140754200223957),(1314,186923084324869),(1315,16711876789),(1316,136903627808952),(1317,27985420348),(1318,3416445),(1320,140754603008190),(1321,8117540287063797637315),(1322,1058466323385409690),(1323,140754468700341),(1325,25502392379),(1326,136901949825174),(1328,17181909173),(1330,1139515171880214682),(1331,227057674731582),(1332,9187514481086934827158),(1334,136903493492920),(1335,3219739),(1336,1441185969578876953),(1337,1071985916481134748),(1338,3449175),(1340,210015244378174),(1341,544968544220545055),(1342,3449209),(1343,13208440772759499882534),(1344,1121514519010910377),(1345,3514649),(1348,3416421),(1349,3416373),(1350,1720568580225490976),(1353,25300811808),(1354,190221619224602),(1355,210030344265807),(1356,113262516822174),(1358,76473265944734366996922555),(1359,194072326029406),(1360,127005741097110),(1363,968391031766196374),(1364,4685936913318104604734),(1365,210015244443710),(1366,140200350539930),(1367,25502392373),(1368,130857387704489),(1371,4686036004055584063548),(1372,572025879535648830),(1374,8781614058264769380438),(1375,188421),(1376,140203236540582),(1377,127005942374550),(1378,127008761372879),(1379,101166412488854),(1380,25233924149),(1381,1071983720075485385),(1384,14057535996729556975672),(1386,15436677288),(1388,84627500849882925092773908),(1391,193521361985568),(1396,9445872496305608679618),(1400,136355481845859),(1402,999920078253891738),(1406,15503769763),(1407,210564866203708),(1408,1071983720075190435),(1409,25502392427),(1410,12618036868861838114889),(1411,855786744746107034),(1412,128658296864874),(1413,1071985919097937995),(1414,1531270608053510169),(1417,25233924121),(1418,127006345076886),(1419,186922681573396),(1420,136354878259320),(1421,1387175209643450404),(1422,140204444131497),(1423,193520355377177),(1424,1414164371814653978),(1426,25502392349),(1428,1116984524862701608),(1430,130857387475107),(1431,3449173),(1432,6789212563826609037448),(1433,1441211807900737568),(1434,208915598762044),(1436,138555109474428),(1440,972891332455989384),(1441,136901815607460),(1442,1053968770736341154),(1443,186922815889476),(1449,68727597793336),(1450,210019539738718),(1452,11363464596172608708628),(1453,25703464992),(1454,140754199945385),(1455,186922815889428),(1459,129754184147025),(1460,15772475590),(1461,186923084324937),(1462,1459212463790161989),(1465,1148547113099509926),(1466,23623090201),(1468,423386199433322521),(1469,76170997605355808047456415),(1470,881511234947517659560595226660),(1471,8120942617),(1473,1062978718233223331),(1476,128656686538949),(1478,101166815191176),(1479,210562181644356),(1480,93090424309049696622772249),(1481,136903627710648),(1483,17114652887),(1485,15385354707098933878834),(1486,102816686661801),(1487,127008761045161),(1489,572025879535534140),(1490,94569275646117),(1491,193520355237949),(1498,68725785460768),(1501,17181909161),(1504,1040453574143418569),(1505,3514721),(1506,569483248557709473859642834972),(1507,210015244632123),(1508,1071983720075174051),(1510,140204712976606),(1514,13423149177),(1515,846777897163497635),(1517,17114800303),(1519,15705358435),(1520,8191322759759008440479),(1521,117660496216219),(1523,1121509569463656606),(1529,851282596235452572),(1530,15436415097),(1534,140754602647727),(1535,1121522764475736245),(1537,855786745417285800),(1538,16644882600),(1539,1144036913717919918),(1540,112712626946228),(1541,12988048106798344429600),(1548,1135043461243666541),(1550,37782916629923850497703956),(1551,127006345027734),(1552,127006345199785),(1555,126458065264724),(1556,932355637073445000),(1559,71032730776550515221758147),(1560,104466155257899),(1562,1720444883825385566),(1563,855787295844130979),(1565,1139532216055341243),(1566,1058450378654703791),(1568,1540282755714834502),(1569,1540300897656692806),(1570,209463273979936),(1572,208915598319645),(1573,1067481766225600674),(1574,1139539911093215405),(1575,423386199433322525),(1576,122608164495519),(1579,8191340774156578226348),(1583,126457259958374),(1584,138552223965364),(1586,1441185969645985817),(1587,139649252049017),(1588,8781713147908308115632),(1589,126458199482454),(1590,990912328840634522),(1591,1004421478052601992),(1592,9408807860376494784662),(1594,139652608213087),(1595,1878054926186668085),(1597,1540282755714834454),(1599,11363577186163293044765),(1600,102265856663610),(1601,193526126854196),(1603,235857324523572),(1604,12080865429),(1607,119858042708058),(1608,117659019452502),(1609,1747441190875791432),(1611,140199477928086),(1612,186922681647181),(1613,4685954936513512489010),(1615,14094370921041806483550),(1617,2892123),(1619,176480139796542),(1620,4685914397519326462002),(1621,228706942173243),(1622,4685864841978694770713),(1624,139652272644191),(1625,8043739782374401204373),(1626,13624737989),(1630,193520355352649),(1633,1878059874593038386),(1634,12175328514744127152194),(1636,1040455771555823782),(1640,127248593063336578107744306),(1644,138553901777020),(1645,544982287914541075),(1648,136355146301539),(1652,1053964920901877919),(1653,69827377741883),(1654,1071983720075411631),(1655,7047484994707095077000),(1656,28790472736),(1657,28790472729),(1658,128654940856372),(1659,572013783364026447),(1661,4464535452036943511574),(1662,1693445826988646440),(1663,13355938164705535516714),(1665,1121515618521759768),(1666,9150639029325103300719),(1667,1540282755445858323),(1668,229256563482677),(1669,227056332455986),(1670,25569247264),(1671,187473309876274),(1672,83419239239165634297397269),(1674,209465488687166),(1675,14027415752),(1676,25703718971),(1677,231452701007907),(1678,6369374840931900075437192479227932),(1680,572025876112670745),(1681,130857387704495),(1684,138549740404857),(1685,130857387614403),(1686,6937272407523680820169069285277714),(1687,12765570287405265018909),(1690,1441221703706779673),(1692,1558297154224300058),(1694,4611956265194912890900),(1697,990910129817362633),(1699,8375794703545371508904),(1701,229253677752355),(1702,138549740404839),(1703,140200350539946),(1704,8744810636617775857818),(1705,104466155413658),(1708,68727597400120),(1710,138551887888487),(1711,138554371817629),(1712,1153060608600146101),(1713,563003834994483253),(1715,423385099720368153),(1716,140754468700347),(1723,68727597367349),(1724,8389599285),(1725,7748727318113949533057877208006722),(1726,1387139475112869933),(1729,851249057170817080),(1731,4665503919809485679777434018791574),(1732,140204444541150),(1734,104466222637083),(1735,115465181766875636000579666),(1737,1067465274222354596),(1742,1148547110146531482),(1743,76171071248199321952534684),(1744,27985420341),(1748,186923084324884),(1749,562984042241654809),(1752,1720444883825385534),(1753,1139513522209980564),(1754,562984042308763680),(1757,1035929080640585878),(1761,140754602672223),(1763,188022595969046),(1764,116561320050837),(1765,1720444882751512638),(1766,140754603065531),(1767,188022595969094),(1768,1540287703517159497),(1769,1387139475112828948),(1770,1139515171880214698),(1771,124808261599429),(1772,130307363242181),(1777,1261054628464893974),(1778,8634076146023964139674),(1780,235853767696464),(1781,102265051635863),(1782,138553297895597),(1785,563009333626552370),(1786,70730351788228314702299290),(1787,136901748449449),(1789,572025879401316411),(1792,38387453497865138430525490),(1793,1071985919098577069),(1794,140204444393673),(1795,572025879535648827),(1798,109963243364404),(1799,126455917781044),(1802,98964167139380),(1803,8633932013241286017178),(1805,8080592741425252499626),(1806,210022760964158),(1807,127008761307339),(1808,9408893422719886155930),(1809,117660831694999),(1810,7896134315035445149847),(1811,963880284776161431),(1813,119860459299015),(1814,71939794188730202729169068),(1816,15436677241),(1820,9335124487216131555484),(1821,4686036004053235204121),(1822,1067454278904684692),(1823,1135028614817333420),(1825,1067477920552427668),(1827,9408956492909435535480),(1828,1067474619869798548),(1830,121510733455532),(1831,1139541563380678826),(1833,1071983718733037726),(1836,127007486189734),(1837,9371999958214516793416),(1839,963862687354896441),(1841,140754468642997),(1843,38387453542908282603651134),(1844,626468994619286449688080244892),(1845,140204712886459),(1847,140204712829115),(1848,139101912670395),(1849,136903493492905),(1852,16711622793),(1854,117655865049145),(1855,71032583247640519694049452),(1856,8670969634171584471212),(1857,127005942423702),(1859,14094897809208229158973),(1861,572017632124469280),(1863,140203706269883),(1864,140204712829109),(1869,104465752776873),(1870,69823657405502941694247062),(1872,101167217672253),(1873,8523364145386782736542),(1874,127006345175209),(1876,96723363565951978649927705),(1877,999917329072120009),(1879,981888635099136155),(1881,1040456322922488009),(1882,8781690634858913095846),(1884,1071983719337238694),(1888,104465350074518),(1890,1531343734435389508),(1893,140754468380845),(1894,102815747006615),(1897,15503868067),(1898,1035945570563047519),(1899,1144052858179518559),(1905,102265185853589),(1907,1062978719843868847),(1908,17114800297),(1911,828761848849703048),(1914,138552223965370),(1921,127007418769566),(1925,8707921659766834151599),(1927,918837140468826260),(1932,121508182917277),(1933,1144016572014461054),(1935,17046683681),(1938,115460902239311139005259838),(1939,75263712913305982071062686),(1940,15238064573655093862462),(1942,208922914275453),(1945,1135006073419169829),(1946,1053944575909773375),(1948,8191340772507579359426),(1950,127006345126038),(1951,122608030015637),(1952,14130777950603501305881),(1957,1058464124026503319),(1958,8670942610374595756226),(1962,131407344656581),(1964,138553901154425),(1967,1153051261945897136),(1968,106663500767381),(1969,846820506968440130827731935290),(1970,103366241099940),(1971,1144013269855313977),(1972,963872583362273338),(1973,963872583362273343),(1974,1035930177400258623),(1975,106663500800151),(1977,14094366441083222614110),(1978,900822188578897983),(1979,102266662002749),(1980,208919693000829),(1983,140204444532949),(1984,113811936993429),(1986,8486376073400448991381),(1987,127006345199791),(1989,136355146694762),(1990,1058450378587398298),(1991,15435874337),(1992,1040455773703495846),(1993,136352864600167),(1994,38387342839918694645801010),(1995,1121499123700572329),(1998,1071961176664260777),(1999,954862088324022309),(2001,138554169589859),(2002,1071985917353828522),(2003,138549740404809),(2006,1116991672023973949),(2010,1071986467646333099),(2011,8228243272802927886523),(2012,1058448728917385385),(2013,74961518347386873374638276),(2014,128658296479850),(2017,986405429537317021),(2018,4827755765672994872631162500858019),(2019,113262516986019),(2021,999919528095088794),(2022,986405430275440794),(2027,11275280441),(2031,11806195461140892614685),(2032,8670956115124821655739),(2034,1139540462862434485),(2038,8670956115124821647541),(2040,1117005970104868984),(2041,176480139853883),(2043,1531270608053510173),(2045,25502392397),(2047,8670965130571285889173),(2051,1071985918628880557),(2053,842274297536159913),(2056,963880279943667784),(2057,963872586918969395),(2058,11806461176817845182512),(2059,1414215499306721333),(2061,116559172567189),(2062,8634067138824910356628),(2064,1860040527677186101),(2065,208924122234904),(2070,11363577201006901370909),(2072,7527113854721228750996),(2077,1720444883825385559),(2081,1720444883556876335),(2089,103366241132713),(2092,15704342561),(2093,193520355352645),(2096,954873083440455764),(2097,9335043405377388781716),(2099,9371999949412451016790),(2101,9187537021077720309928),(2104,99517682000020),(2106,7158165462447820128407),(2109,623977999536475226615006535705),(2115,441399498229973042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456391 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257a1c9c14713e9 0x381434f8057110e 0x246c2fb8951120a 0x24ba02bc2eb0046) (w 0x17ac4bb805704ee 0x1e8c02bc2eb1236 0x28412742eb9236 0x2ccc41740a18cbe)) (q (w 0x92c100424f865e 0xf6c2c841ff83fe 0x92e39b826e8403 0x103a1edc3571951) (w 0x1a6c26d43f3892a 0x39c40998218881f 0x4ce2a589bb0a86 0x30ba10cc54d04c9))) (q (q (w 0x92c056458187be 0x14ec0238056815b 0x25bc2c8c5650ab6 0x1e8e2c889188ed7) (w 0x1b864f0878f0dc1 0x1fbe2c88dab1205 0x2572291c0470a45 0x2cbc2c883fd0146)) (q (w 0x15c0af8f791066 0x2eec2ac852318ea 0x12405640a394c2 0x1fbc681894f06a6) (w 0x14342c885610aba 0x12dc3d18da10e7a 0x15c05186a51776 0x156463a815f0016)))) (q (q (q (w 0x17dc80840ad94c2 0x2b4291c0470a76 0x28c352850d07fa 0x28e5dd87a314c2) (w 0x4ac21589f5002d 0x87480380ad8c3e 0x3a040b6858d0c72 0x158625781270ab2)) (q (w 0x28ca2c8c7b31b61 0x12bc29f8fcb08e2 0x3ca44168b0288e3 0x3a0c3d9c2c706a2) (w 0x2f9c0288471006a 0x14ec2ac82e91ce6 0x1b943b58127008e 0x4ac2d88dba88e3))) (q (q (w 0x3ca441647ef806a 0xb0c1fe85e3155e 0x354c04c903106a2 0x3f2c22484d3074a) (w 0x1fbc6f28af50a7e 0x1f22f1c4af0ab2 0x1a7435585e30342 0x14ec2b08471095e)) (q (w 0x1e8a2f1c6e5008e 0x17ac76a45238a46 0x8040958df48d57 0x1bc45d86ab1da6) (w 0x1a8c17385230e0a 0x12bc2ac804f0bc6 0x1b942b084710f46 0x11c605180470a76))))) (q (q (q (q (w 0x388c29f847d1211 0x1b942578127006a 0x225c35587a288fb 0x14ec3728471024e) (w 0xba43d94523808e 0x11c444b847d0a46 0x1b9409385610ed6 0x11c6023853b0ab2)) (q (w 0x11f602385910a75 0x14ec23e868f1da9 0x36c223ec76b008e 0x187a291ced515fe) (w 0x19142ef8a331a2e 0x18e414786cd0406 0xa7c6d08c57107e 0x158602880470a76))) (q (q (w 0x3f0c046834d06f9 0x3ce42b083fd1dde 0x11f42c6869d0b6a 0x12bc7398051171a) (w 0x11c400583570ab2 0xba435680470a76 0x7ac44f868e86fb 0xff21bec37d08fb)) (q (w 0x2c02dc27700b6 0xdf4023853b08e2 0x2c1ab831d0a46 0x148e023853b08e2) (w 0x15860f584af20d5 0x1dac02d804700b2 0x11c4005837d0a46 0x31d202dc0470a76)))) (q (q (q (w 0x28e051805b0dd2 0x15521bec14708d9 0x88c42c861f0892 0x2942238c04706d2) (w 0x13d44d345238dd2 0x148c4f684770b0e 0x1646374865f0d4a 0x19cc06a82e7126d)) (q (w 0x248a024c2cf0092 0x243440280491dd2 0x290c50086a712ce 0x1ba44ac804700ae) (w 0x36243aa83ec8093 0x17c44c243ed8cbe 0x248c4ac804907da 0xe8c31040499dd2))) (q (q (w 0xd346c9866d048e 0xadc0a78ef510ba 0xe8e34d80471686 0x24da2efc557058d) (w 0x25cc4868a6116f2 0x1ebc51f89671062 0x1263748049008e 0x259c372907b0015)) (q (w 0x2322f1c0491326 0x167434e45f19da6 0x1a3e1348c928cdb 0x1efc33c446388c6) (w 0x1b639f806c8d57 0x7841c48b691345 0x307c16680ed078a 0x1a5c1a8857709ca)))))) (q (q (q (q (q (w 0xaa40178aab0f6a 0x1f743bb8a751436 0x40c07585950fc2 0x1b406589491106) (w 0xedc09d406d92e6 0x1b2c59986290ed7 0x286c384898b11d2 0x18943ee87e70576)) (q (w 0x220c33685cb0b2a 0x162c1d480d112e6 0x32c4a4806d0192 0xb9c49b8f331dae) (w 0x201453682cf0582 0x1244c9890d0402 0x17dc4ac850d0f5e 0x1b6355804f1246))) (q (q (w 0x177460f86450459 0x38401181df1f8e 0x1fc2068c69b095e 0x2524068806d19e2) (w 0x24dc4b98ed70196 0x1ebc40282e70582 0x2564286820114da 0x1aac491804f0bee)) (q (w 0x1b648680491326 0x1b44c2875b1a99 0x32c2868d5c8197 0x41d2036c06d130a) (w 0x87405640cb8f8a 0x37245a240ad9362 0x256413b81ec81a3 0x143c769814c83db)))) (q (q (q (w 0x25647d381ed19b2 0x7b60e8871c829b 0x80619a87b505ad 0x2cbc26281390a3d) (w 0x8b641f87871082 0x2d1c26283af0b7d 0x1f1c53a8a231082 0x16544cc890c8583)) (q (w 0x2f0c420806d12ce 0x291c49b450f908a 0x24320a6c14d0a16 0x8c24e814d1ace) (w 0x7ac02487d712ce 0xba4163414d80da 0x286455580eb06a2 0x12744c982c10a1e))) (q (q (w 0x7ac02487d70046 0x1b44b3814d12e6 0x27020a6c9851a9a 0x259c2f180230fae) (w 0x1b40a68277126e 0x1c42011c90d0092 0xa6420b84130416 0x1ff439286050c0e)) (q (w 0x1b601980228093 0xa0a5c14b0315 0x2f0c5228595030e 0x210441f8845165e) (w 0xb062318596829b 0x44a285ca6f05ad 0x106a287c0af0272 0xe3421d82971a16))))) (q (q (q (q (w 0x143c09a84c90226 0x354c53787a700ea 0x11a40858c6105ae 0x147428f8d8f06a2) (w 0x1dc436787b5066a 0x20b45d18b2f1436 0x1ab4557832d1066 0x16221dc55f093a)) (q (w 0x1b9413b800b08fa 0x321a23ec4c103d6 0x1b2c5d18845065a 0x320a264c53b0abe) (w 0x21145268bc3155e 0x162e29d855f107e 0x1f745268b030ddd 0x127447d8b750fbe))) (q (q (w 0x14ec23e80570abe 0x162c19a843b0b9a 0x15c2af8ceb0016 0x2a2cbc53b08fa) (w 0x15c2af8ceb0876 0x20da21dc53b08fa 0x194410045bf990e 0x157c264858b0bc7)) (q (w 0x3fec35b81c30a76 0x217c49885bf164a 0x11f402b855f0876 0x36221dc5970a76) (w 0x147c5ba8165015e 0x2cbc3b88bc3098a 0x1274419882d106e 0x14742ce8b0a8993)))) (q (q (q (w 0x1e1c34a86af0e6a 0x162e2af849d149a 0x9bc359872d0991 0x1f7c2ca8a9706ea) (w 0x1ed419a86450b16 0x157c0a686cf0d96 0x15c21d82e7053e 0x57a21dc53b08fa)) (q (w 0x100a23ec6e90906 0x1ba421d8bdb08ee 0x358c2df44038876 0x2c1c88a5b0b3e) (w 0x11c02b849d08fa 0x10ec20184c10146 0x1ba435382e7059e 0x3ba405043918876))) (q (q (w 0x121c1c8843b0dd2 0x28c41b8bc30b26 0x1abc31288a68807 0x100e1c8843b0806) (w 0x1b5421d83910dae 0xe461c8843b0806 0x2ff423b83230485 0x4b670f812c8487)) (q (w 0x3932201c36f0f51 0x14d444d883b015a 0x49c257858d02da 0x15540a489d4815b) (w 0xa5c089443b88a6 0x10ec26e44539a7a 0x114a21dc57109b6 0x29bc32d851f0a1e))))))) (q (q (q (q (q (q (w 0x1ed4196820104de 0x20b43b886cf06b6 0x2dd406d4453955e 0x114c0048295054e) (w 0x2f0c4198777065a 0x8043958aaf106e 0x206c50d88de8013 0x147223bc8251786)) (q (w 0x1dd40f344838826 0x162e042876c8a6b 0x165e4b2849d119d 0x29442ea847f0f1d) (w 0xb322dfcbcd0cbe 0x1b02336cce9160e 0x278c23d861f060a 0xda400b86650c6a))) (q (q (w 0x30ec735430586d6 0x1a567af89e286d7 0x26ec12682190f1e 0x34bc3fb851c8d4f) (w 0x7143a787630846 0x128c49a829310fe 0x5c723815712e2 0x169c34a80a513ca)) (q (w 0x370c4c189c71312 0x8bc12686a714a2 0x25ec18a82191376 0x398c1b58947008e) (w 0x7163a78422814b 0x2e8c09c846908a5 0x1a5c14a851f0a3a 0xcb43868015055a)))) (q (q (q (w 0x2e8c3268452802b 0x5210cc32d1bf6 0x12200acaaf05e2 0xd82024c79d0536) (w 0x3843de42f1810a 0xef406f807486c3 0x108e07084d909b6 0x31d2229c2c31991)) (q (w 0xc42353c55918ae 0x259236acc8910c6 0x25da36bc9671af2 0x241238ec987008e) (w 0x179c4bd472b85c2 0x25da396c97700ae 0x17d42f3891b113e 0x19b23b6c05712f6))) (q (q (w 0x19940fe855702e6 0x278c3c7466d86ce 0x2dfc48247a393ca 0xbe23d7c05712f6) (w 0x2c8409e8655015e 0x9ac2bc837f0702 0x206c50d878112fe 0x2a2c15388270e12)) (q (w 0x25041498317103a 0x1e8c02b897b05aa 0x34244be87af0ab2 0x254209ec941103a) (w 0x2b244bd426b8be6 0x15643d742f980ae 0x1ebe1be830a8af3 0x25ec49782db1209))))) (q (q (q (q (w 0x2e741a642db80ae 0x232c00b82b51c7a 0x357c0ba84531cb2 0x10047528aa103b2) (w 0x179c4a889770eda 0x1ab402b897b0be6 0x25ec64782db059e 0x294c1b042db80ae)) (q (w 0x10a4221476d81c2 0x87403c8017083e 0x129c3ce40798446 0xdf61be83128853) (w 0xfa46d944438fca 0x1143f547b394ca 0x38404f83608f7b 0x1efe04682ec86c3))) (q (q (w 0x108a3e2c33d00f5 0x72a04fc0e1013e 0x1cac4bd41cb8bd6 0x1a844bd442380ae) (w 0x11e425947d780ae 0x25e431281f516e6 0x20745268b350fd6 0x25f416d831d0fae)) (q (w 0x7d61a48941179a 0x15e40fa81d905d5 0xbae3738a5083eb 0x33ea2bcc1731c41) (w 0x1a7424c84d11962 0xb14167805712f6 0x16dc60f81df01d6 0xb3c0ef8cc88faf)))) (q (q (q (w 0xf143228b2c8fcf 0x134465884e50da2 0x286c37f869d0932 0x16dc3f386a11036) (w 0xd4402b897b12fe 0x16dc2ed47d78fae 0x112a3f3c7d70cd2 0x16dc01084791602)) (q (w 0x1f9c20287d70cd2 0x1f5c33485b71392 0x112e0a3801c880b 0x1a82202c4050e59) (w 0x2b2449744238846 0x19a602b897b1d22 0x24bc438836b0279 0x19a42688e910dce))) (q (q (w 0x4ca09ec05712f6 0x3ac60f41338a9a 0x1b3c274897706a2 0xdae50d86ff2076) (w 0x32c41b5881b0845 0x10144bc813d12fe 0x15c4bd84d10932 0x29342028734827b)) (q (w 0x25f416d86a1103a 0x4f602b897b027a 0xb6e4bc83b70d95 0x353c74782230645) (w 0xf961f2866286d7 0xdba202c84907a5 0xc1436f436f852e 0x26ea182c6590dce)))))) (q (q (q (q (q (w 0x1b14211c30b043a 0x100e20184188a9b 0x25fa09ec13d01c1 0x15c4bd885103ea) (w 0x8f411f85ca83eb 0x128406c872f038e 0x2a2426184cb0d26 0x2f04135423d9446)) (q (w 0xed43b28090847f 0x180c1c2831904be 0x11dc1ab8905030e 0x22dc5e388270e12) (w 0x7d4350881b1436 0x3472048c05712f6 0xdec53781c30462 0x242118c3570caa))) (q (q (w 0x24602b897b0e56 0x166c2468ad90511 0x1ec419b805d0282 0xed411c87650f12) (w 0x1c241c2838104be 0x20944138a831786 0xb8414f86ad0d42 0x1760c3805712f6)) (q (w 0x8e637b8adf0d5d 0x2f0c384838504be 0x2b444128827065e 0x7d443986a11ab2) (w 0x61c02b897b05c2 0x9ac02e897c84d7 0x24436786cd14f2 0x1760fa83e1120a)))) (q (q (q (w 0xb1c1f4816f1965 0x4f45f0426b856a 0x133a144c3e91966 0x1a7414485050bc2) (w 0x4f404a8c5101f6 0x1419e83e91966 0x1d2419e826b05ca 0x2444a08a65053e)) (q (w 0x1a72144c05d06a2 0x141f485e1027a 0xb9461b827103c6 0x1d2419e826b059a) (w 0x2444a08a65053e 0x2994144803506a2 0x1741a880911282 0x8e42ca40059436))) (q (q (w 0x29345e18709049e 0x1a8440e8825104e 0x1741ac800512fa 0xb840fa88731436) (w 0x24140c3805712f6 0x25ec48282e11476 0x8fc4bd400580ae 0x63425c405d80ae)) (q (w 0xca412f82cb09de 0x378c632838501d6 0x257c16a8713030e 0x17402b897b10e6) (w 0x29e44b58559120a 0x2a0c55586cf0d9a 0xf844138709104a 0x24bc17c881b1436))))) (q (q (q (q (w 0xb3202ec1f5000a 0x16c431e80f91d3a 0x8e634e89c90b66 0x25044af813d1052) (w 0x25ec02e83510122 0x336c079423f80ae 0x9bc39b823f1bc6 0x2a0c16a8187151a)) (q (w 0x286c1f088251786 0x1449782f91036 0x1741ac805712f6 0x8fe48284e303ea) (w 0x2c52127c48d0b25 0x17d4337891b1ede 0x1ec42f9824f086e 0x16c44bc82db0c9a))) (q (q (w 0x4f434e89c90b66 0xf844128bc312be 0x2444a0805d06a2 0x1b1c11f8c750d96) (w 0x24bc17c881b1436 0x7d402b897b000a 0x33c06a80f08123 0x9141378b5f0e6e)) (q (w 0x288c16a809109d6 0x206c50d83e1103a 0x25ec002892f05f2 0x25ac02e835900ae) (w 0x7d4363823f18ea 0x17602b897b10a2 0x24630982970851 0x25f2053c5b7014d)))) (q (q (q (w 0x14497805d1af2 0x1f32002c05712f6 0x2246dd40578386 0xb546be405d8592) (w 0x27e4dd809e8113 0x9bc07c835f127d 0x16c4251865b059a 0x19342ee879d0b66)) (q (w 0xd4479a86450b42 0x157c51e87b50d96 0x207444f81d90176 0x3db2067c81b1436) (w 0x157c51e86cb0bc6 0x61c0c280da81e3 0x252c18b8065054e 0x109c273872f01e2))) (q (q (w 0x196c25484ab0ed2 0x286c40e8a8b093a 0x36e41387091036 0x167c4c38f6d1479) (w 0x206c50d80db0e4a 0x6b40d98797019e 0x206c50d802b036a 0x104c38840cf8d42)) (q (w 0x14ec4c840db882e 0x4f6005894681e3 0x21e41cd808709bd 0xab20fac0210962) (w 0x1b3a014c0290056 0x61450d800906ee 0x2e8c5da882d0ca2 0x2402004c32d155e)))))))) (q (q (q (q (q (q (q (w 0x2f0c2ca802b830e 0x802122c837047f 0x8fc422426b8ae6 0x1adc19881c304d6) (w 0x39c1228ffb0d66 0x1423e89610a76 0x8c1c886e510d6 0x9dc32e81fa847f)) (q (w 0x8fe01982e9047e 0x2582122c4bf0b19 0x24ac50d82770456 0x2ed42ca832d0fba) (w 0x258c1c88901030e 0x14073853b0722 0x1b9429d80230722 0x148c23e42898066))) (q (q (w 0xa2614482db86ce 0x291c02e84f320d5 0xa2411f82e704ee 0x1dc47cf801480bb) (w 0xb44557882d1436 0x14073805d1256 0xe4448b886b0dca 0x8c16d853b047e)) (q (w 0xd6c377405d8066 0x269455b882d05f3 0x22fc715861b0c4a 0x348c2ed832d0312) (w 0x9dc32b8e031256 0x8fc00285cd0b5e 0xe4440f841d0bfa 0x8c372828900ba)))) (q (q (q (w 0xc6616d853b0066 0x207c43580090009 0xca6011839112c2 0x91411f82e70139) (w 0xc64372828900ba 0x274194892a813b 0xb6c29d805d0632 0xbbc01980230722)) (q (w 0xaec022405d8dca 0x1a204ec05d0c4a 0xd941b182bd07ca 0x142421d805d1492) (w 0x86211fc05d095a 0x6b448f88f90306 0xcb401480150366 0x1dc450d84b71906))) (q (q (w 0x17433c823f0146 0x2f0c41688330eee 0x9dc35686af106e 0x2154002853b013a) (w 0x371c38c401580ba 0x21044228a751786 0x3f1c2218a5c8053 0x21e434e882313fe)) (q (w 0xc1c04c409d80ba 0x121210cca5d0307 0x5b420f823f8922 0xcec10c804317ce) (w 0xf5c171858907d6 0x1a6c2db85d320d6 0x86602e889b002a 0x27431b833b061d))))) (q (q (q (q (w 0x1741738a6d0432 0xd443088312813b 0x327c3678879023e 0x17444d853b0146) (w 0x7dc42988648433 0x1abc4168a1b0432 0x1ab431286371362 0x219210cc05d1136)) (q (w 0x5435681f70b8e 0x6220fbc05d1136 0x10343458e2b04ae 0xd8c0b680170926) (w 0x143473c843b06ca 0x226c1df8a6d1ce6 0x1ab410c87f50d36 0x1a920c4c05d013a))) (q (q (w 0x29b42868e790f1a 0x2f426f424580ba 0x93411d821d0622 0xba435183c30522) (w 0x95e02e88851136 0x87414786d50405 0x37c7b080751b76 0x1b3a101c05d1136)) (q (w 0xc3407583510052 0x15540a481530132 0x95c028820309be 0x7dc0518189048a) (w 0x226c29d8015000a 0x8643fa85b70d36 0xa602e809d0d5a 0x5b40c4c485002d)))) (q (q (q (w 0xd402189f503ef 0xc2433f861e8087 0x36ec1638bbb1662 0xba4351899c8407) (w 0x134c02180990406 0x1cc44d844f0892 0x8fa021c05d0a12 0xd9400b86190c2a)) (q (w 0x32242b889f50622 0xfac028804309be 0x226c00a85090b12 0x8643fa85b70d36) (w 0x9140148c6100ba 0x7da021c6ad013a 0xd941b1858907d6 0x10ec2f7844f0892))) (q (q (w 0x54122804309b2 0x8643fa869b1136 0xa402e809d0d5a 0xd941b181f68087) (w 0x88c7b78a6883ef 0xfac0fb830b061a 0x32d422685c70b12 0xa46308043077a)) (q (w 0x27410c87f50b6e 0x54356805d1136 0x30d45ba89068053 0x20b441b8a1b1786) (w 0x1f7c11b853b1606 0xa42af80450e86 0x5629d8015000a 0xa6256889b1e95)))))) (q (q (q (q (q (w 0x1b2021c7470275 0xdf461b4015802a 0xb6c00a409d833e 0x7de0a9834e802b) (w 0x4ac1d08f270069 0x49c04582c71c2e 0x5402e84af0d3a 0x3f32101cdf705d2)) (q (w 0x7fe161803503fe 0x255473386db0b95 0xfd458f42199cb6 0x69c10c811b0b96) (w 0xc1c0fa80451eca 0x130463681230256 0x16c22d859d0a2e 0x1c0c0d080330046))) (q (q (w 0x1f743f484af0d3a 0x1440ff8e831e52 0x11c29d812717ce 0x39cc17480151492) (w 0x16e101835100ba 0x16c7268f9709f1 0x7fc7418f29105a 0x80c1a88a4900a2)) (q (w 0x49c73982e917ce 0x8c023853b00ba 0x2b5402dc0150066 0x7d67c38e168237) (w 0xd440ffcd150e69 0x16cc2d8812b03ea 0x1a74023853b0236 0x8c051805d095e)))) (q (q (q (w 0x17452480150066 0x2d0208dc05d14da 0x1a404c8c6d09ae 0x4ac6a98363057e) (w 0x1bc45d8e79024e 0x143400a84af0e0a 0x7d608d82e700ba 0x31bc28080a30d9d)) (q (w 0x14ec1a88fc7057e 0x1cd44168a1b1cf2 0x17428681f5095e 0xcc01180470236) (w 0x181c5844203802a 0x15a416b875f0422 0x191412c8ba30ad6 0x9347558fc500d2))) (q (q (w 0xb341858035062a 0x49c17783131f6e 0x8bc02d859d0a76 0x684769818d008a) (w 0x1cd441a88030346 0x231c257869d081e 0x1434382806f03ea 0x11c08d805d05ce)) (q (w 0x80c00a80330046 0x49e05181fe80d3 0x8c023853b04aa 0xf5c09341f58066) (w 0xd441b181f51912 0x12bc34e80470a76 0xcc011806900ba 0x49e08d82e7002a))))) (q (q (q (q (w 0x68409585b115a9 0xf5c02d8035059a 0x46c17381270ae2 0x174257869d00d2) (w 0x407202dc0150066 0x15c402d8d531c9a 0xcc08d82e7024e 0x2b202dc01500ba)) (q (w 0x12bc02d889b0ef6 0x19aa00ac05d002a 0x16bc11180130c1a 0x176022874280b7) (w 0x23a034c19b07f1 0xe4483040ad8796 0x49e00a88f48237 0xfe502803f0195))) (q (q (w 0x32e42583b11b75 0x77630381dd0c09 0x2a0fac27717fd 0x6c01180151a32) (w 0x540058561000a 0x2a0ffc2770a76 0x28c68c8015116e 0x2c01186e90a76)) (q (w 0x7d60fa8a49002a 0x2d740ff42039486 0x6641d141f583ea 0xb9c83580cb007e) (w 0x9dc00a81f5163a 0xfe02080330406 0x24040c380a30b29 0x2c52d88371786)))) (q (q (q (w 0x2e4c065c391002a 0xfc0ccc0330046 0x157c29d41f585ce 0xc740c38b1d176a) (w 0xe444b089010236 0x140fa80330046 0x2c13b803f03d6 0xb9c0cc403f802a)) (q (w 0x10613b8ad50082 0x10208dc0470009 0x28c0364199963a 0x8c0228dfa80db) (w 0x66429d806d0066 0xfe01f80150016 0x7ac1c880e719d5 0x2c7454080230a76))) (q (q (w 0x9dc00a800b0066 0x1b8201fc03f0082 0x1ba47bb8bb50ab2 0x3a40788901030e) (w 0x54005869f000a 0x8c1c8803f03d6 0x1b67bf80418066 0x39e036803f024d)) (q (w 0x540058d091955 0xbf465e806081d3 0x2f0c0778327046a 0x129c43a8a4d0f02) (w 0x20fc422857d0d2e 0xd5c0c38aa90796 0x23ec494892d0ec2 0x28c074885f1262))))))) (q (q (q (q (q (q (w 0x2c3ad8e730a12 0xfc00a80231eee 0x10403680e70a76 0x18635580418066) (w 0x34241ab87930a61 0x2c01f80611256 0xcc0118391002a 0x2c01f80590a76)) (q (w 0x3ba41f6400b802a 0x2c3748e051486 0x164406540158082 0x10400580330046) (w 0x1bcc290400b802a 0x8e35080f0802b 0xce0d08fc70599 0x7842c78d870a01))) (q (q (w 0x49400b8363059a 0x1a7401980990256 0x35e409e403f895a 0x408a020c9271292) (w 0x29343848f791d52 0x263a030c81d104e 0x2c4858935026e 0x28e16a8e1480db)) (q (w 0x18403680cb8d42 0x85418840418082 0x67407c40618672 0x12b426e82b90736) (w 0x44408680da80db 0x2c43f89471312 0x261400583ce81cf 0x11c4188b7e81d3)))) (q (q (q (w 0x3be005898f121a 0x3e72092c8050b29 0x4aa093c22306c6 0x245452a88d30b6a) (w 0x2dfc4864137897a 0x14fc7ff80988333 0x7ae25e817902ea 0x7d62da90071395)) (q (w 0x186a0ffc00b1671 0xc4a03cc61d00f2 0x259a101c30b0896 0x85602380051a72) (w 0x11b210ccecd0405 0x8d670b822900de 0xd2211bc4750d15 0x1bc11fc01f0af2))) (q (q (w 0x9161b38c1f008e 0x8a41858147047d 0x307c70b80c5048a 0x3014062c367008e) (w 0x300c34542298016 0x3a3c7298475047f 0x78c2d885d70c7a 0xb34114869d0342)) (q (w 0x1ac43a941a186ce 0x1f543b18b2f106e 0x101c39381cf0a3e 0xabc19d804f1c86) (w 0x156467483230a52 0x3a3c34289c3062a 0x197c528830b0d3a 0x78c625810b018a))))) (q (q (q (q (w 0x11c00286c71c2e 0xd9c16382cf059a 0x2c0d08d5f0c4a 0x3a3c33b815e818b) (w 0x67c101831302e6 0xb3402381a1018a 0x119c17840c586ce 0x20d46da880304c2)) (q (w 0x242c35889f1030e 0x263c4c48c191306 0x2c02380050d8e 0x20cc53e86a11f5a) (w 0x55c07480450d5e 0x3a3c3228665002e 0xb340ec82cf05de 0x2c1b382c705ca))) (q (q (w 0x357c6258d9e81d3 0x19b411b852882af 0x7bc0748ce90646 0xb9416681d102ae) (w 0x3160628367058e 0x3a670b82350f5d 0x5bc0abc665043d 0x27410c81a30336)) (q (w 0xd9c0618e8f008e 0x263c4f8898882bf 0x114417419f8016 0x3ec0cf80ef0343) (w 0x8140cd831502ae 0x11c04e82190346 0x30c7478645059e 0x2ab20abc3670116)))) (q (q (q (w 0x3a3a0abc15702be 0x5bc10f86650186 0x8640d1869d0336 0xd9c06280e9013a) (w 0x68469440c3808e 0x8640d1869d02ae 0x30c1868315059e 0x314074809d11b6)) (q (w 0x2c620afc04706ce 0x3a3c19185571f22 0x2740af819f0c8a 0x68c34e8157040a) (w 0x31402380e90432 0xd9c061830d062a 0x2044485409d8016 0x3a3c2ac898f1832))) (q (q (w 0x25c1b3844304ea 0x30e005809d008e 0x1564061873b0331 0x9d446d8e8f059e) (w 0xd9c023844304e2 0x7a061c09d012e 0xc2c189839d028e 0xb3464b827103c2)) (q (w 0x11c04e80930186 0x2c176409d86ce 0x1b8c74783948187 0x1f7c48587230016) (w 0x19644c78fad1496 0x1472062c00b0dce 0x144b884a30e2e 0x3e4a074c00b008e)))))) (q (q (q (q (q (w 0x156c63541578016 0x1b7c2248e2c82bf 0x3b2c3608d610022 0x18d437383050cb2) (w 0x16d45748e4e82df 0x93412386951c72 0x19640238153068e 0x28340b78635060a)) (q (w 0x5be31a89b90dce 0x142ed83c512a5 0x1c5c4b8898f008e 0x273a0ccc00b126a) (w 0x164c2728439079a 0xcec30881991306 0x2e41b38aad0626 0x1c5c074851f0216))) (q (q (w 0x18dc32c85fd12e2 0x29d417789b1026a 0x2f0c41687711066 0x37cc00286af106e) (w 0x5bc4c78625008e 0xe4c19140b98016 0x30f20ccce8f06d6 0x2e20cdc3230db2)) (q (w 0x2e64d886590332 0x14251819912e1 0x5a0cfc00b008e 0x276c02dc05b158a) (w 0x2e42cf89830b3a 0x19644d88047033e 0xf1427241a18016 0x196438b89710bb6)))) (q (q (q (w 0x167c4c181a10016 0x29d40cf80b90b3a 0x19644c786af1066 0x2c4d8862502de) (w 0x176c23f8e8e8173 0x20bc694419f8cb2 0x227c1638315059e 0x1b8c0b98177155a)) (q (w 0x1df40cf89af1ca6 0x2e4312816f0cb2 0x31446c180ee833f 0x11fc1638017059e) (w 0x2af2060c3670182 0x3d6405c40ef8bce 0x31ec07741a182de 0x1a8416782c701d6))) (q (q (w 0x1abc4198a7514fa 0x7042ac80c10342 0x142fe8e8f06ce 0x18940b78659008e) (w 0xc4a05cc19f0172 0x16d4308811f06ce 0x2e64d880b90b6e 0x2e202dc5af00b5)) (q (w 0x2e64d886590332 0x19641b68f9d1809 0x30600580170c22 0x2641a880dd0081) (w 0x3dc2c381190dc6 0x2c06f85148083 0x52426f851481df 0x376428080ef0132))))) (q (q (q (q (w 0x161424283d901f2 0x10430786830182 0x2e434d85b70b6a 0x2c32c816f1362) (w 0x251c6d5890a8083 0x11ba060c00b131e 0x141c42940418082 0x241a077c4db09be)) (q (w 0x10434e40f78bce 0x1b8c2c385850442 0x9a208cc65906a2 0x118402b87b10506) (w 0x17a43618c990aba 0x25942ca859b093a 0xc740c3838311de 0x21fc4a389831216))) (q (q (w 0x29f45e187090556 0x20cc41b8839165e 0x1044d881350d5e 0x1431280b90232) (w 0x5bc1ea800b008e 0xc7443d40418016 0x263c4a3890b0e2e 0x29f415541198016)) (q (w 0x4643578833023f 0x5bc02081191eb2 0x27da020c0b90c4a 0x104306887d0106) (w 0x10602386390172 0x21f4041807311c5 0x19642d7861d008e 0x176a041c0410966)))) (q (q (q (w 0x14441f940b9825a 0x111411f81f10fb6 0x26bc1cb8e2b117e 0x11c5658ac10bb6) (w 0x196405384b30b5e 0x2c02080830026 0x10e02181128027 0x16bc25980130171)) (q (w 0x16a009c0410cb2 0x11c041801313b6 0xb7406040138cb2 0x2fd400589211216) (w 0x1b8c009816f06a2 0xc8c74783230cb2 0x1114345405b8cb2 0x9b478585b5085e))) (q (q (w 0x196402383691dce 0x20e02d80970082 0x1c2458f88a31041 0xc7441b88391786) (w 0x251c490890b14b6 0x15640208bf5131e 0x19640b780130dc6 0x263a04bc00b0106)) (q (w 0x1d8c41b8bf50d66 0x10446ce810b0a42 0x88c185861f062a 0x20c3718559012e) (w 0x1964023800500b6 0x2c009804102de 0x10443e8852080b7 0xc5430f810b0d66))))))))) (q (q (q (q (q (q (q (q (w 0xc8c0cd82231b3a 0x203a041c047000a 0x20c74740978016 0x104121816f131e) (w 0x3a3a05cc00b0cb2 0x2e632c80b90ab2 0xa640d581c9032d 0x15c134831f040e)) (q (w 0x11842cd855d0f62 0x2dd41d780d3019a 0x32642618da9030e 0x259424e890b0d86) (w 0x20b44c1859f10fe 0x20dc5e18833165e 0x2c1f7894714b6 0xb943a082b48183))) (q (q (w 0x16341b0823b1c7e 0x263c06084ad0a0e 0x5c475740c18016 0x174c04c82c7056a) (w 0x11c172889b01f2 0x2dac4b284ad0b1a 0x20cc59780c112ae 0x1405c894714b6)) (q (w 0x5bc4c7805b0026 0x11ba05cc00b008e 0x241a05cc0b9018a 0x179c4de40c185c2) (w 0x2e4155881d149a 0x24c2062c16f0026 0x2abc49840d38ef2 0x34a096ca4d0bce)))) (q (q (q (w 0x2e47ac812d103a 0x2e42f3816f0026 0xd84238801681a7 0x276c05385070f9e) (w 0x65e2f380b8825b 0x116424283fb01c9 0x7cc34540e5883e 0x66619d8f0f056a)) (q (w 0x1a74072807501ba 0x196402080a70972 0x16c06280d31f72 0x1614023816f0a9e) (w 0xf0422c819881cb 0x14041ec84791ec2 0x29c25c80e50a4e 0x11c0b7854f0b0a))) (q (q (w 0x10406280d300b6 0x145427f405b8cb2 0x161402d849308e6 0x10406280a70972) (w 0x1f5202dc00b0cb2 0x42c0418215023e 0x5c3718d9d0ab2 0x1602041c9db135e)) (q (w 0x20c02d85b51336 0x90c05c801302de 0x10406280a70972 0x65c62f405b8cb2) (w 0x314069805b025a 0x1040b786590172 0x156c09f405b8026 0x20e005898312da))))) (q (q (q (q (w 0x21a43a887630a3d 0x2e663d84a3016e 0x20543ef84390b25 0x2ed2062c6310e86) (w 0x652069c331030a 0x11c002808317ea 0xb9475040e58016 0x61c0538bb5011a)) (q (w 0x263c38b890b0232 0x20c07285e70016 0x5bc020805b0026 0x10602380050cb2) (w 0x3eb4072c87b1215 0x179c005898f0e2e 0x5bc009805b0106 0x226c0208047000a))) (q (q (w 0x164c35b80568083 0x1bfc3ef88330ada 0x4663dc8a23165e 0x15b435b805501d1) (w 0x1f7c53a8a4d0f0e 0x3b141d780970fc2 0x31406989cd0232 0x260c4b8871712ca)) (q (w 0x11c002887f131e 0x15600586c70e4e 0x1e9482d838d1989 0x1dc43948ec50a3a) (w 0x20cc41684c9165e 0x164c35083790d66 0xc3ef881d0b2a 0x309c0af8d7916fe)))) (q (q (q (w 0x11c0028a371eb2 0x10402a86c70e4e 0x17f40b7801300b6 0x3c40a680fc8007) (w 0x2e9c35940138006 0x4c377882d0fba 0x17f40a683e10d9e 0x4e24d800301e2)) (q (w 0x164c1f8845f00ad 0x2cbc5e18b4720b6 0x1b3c3f18841108a 0x3eb41978fed06a2) (w 0x3fa020c00b10fe 0x13a468380478f6a 0x29d450d8577098a 0x20b40c3817f165e))) (q (q (w 0x126c3598bb51066 0xf843da826880ab 0x260c67b84a500b7 0x10dc212813b10c2) (w 0x154197804100e2 0x33ac09e8013000a 0x25c438b849b01a6 0x259400180f110fe)) (q (w 0x8f2009c00b131e 0x2dd42c984410b86 0x2f0c55786af0d66 0x21fc41f8845149a) (w 0x106005896501a6 0x189418a80790619 0x16bc52686af0d66 0x1e2c54b89830fbe)))))) (q (q (q (q (q (w 0xcbc07240798016 0x2c069887f0276 0x39600580e481fb 0x3f84002849d0189) (w 0x3f421b80e5062a 0x19141a8807900b6 0x10436586cf193e 0xc0788ceb027a)) (q (w 0x7aa020c00b12ca 0x5c5bd8129142a 0x3fec37b8259026e 0xcbc29a87751bda) (w 0x296c3598935027a 0x4c4c7887f155e 0x3c42af80050ab2 0x5a03cc00b0006))) (q (q (w 0x295413984bb03d6 0x48c0fa812a81cb 0x3fb419d80e481fb 0x37b407e853f084a) (w 0x46625a85350eea 0x3f46f681f701c9 0x18c73f40e583ce 0x89470181230622)) (q (w 0x18e2db80a714e6 0x79c07e80e50de9 0x18e25a811900c6 0x263c49a88891215) (w 0x3e404d40a78016 0x10946f6807501ba 0x12d429f84bb0a72 0x130c1d780528137)))) (q (q (q (w 0x1a5c14d829904c6 0x2c4a382fd05fe 0x45405784c481bb 0x2b0a072ca6f075a) (w 0x260c1bf82cf01f6 0x964329825f002e 0x1d409a80e505ae 0x26c2128ded031a)) (q (w 0x42c52a853f0a72 0xd5c18e80a701ba 0x1c2403189471156 0x20b441c8b2f0efe) (w 0x156443f80791066 0x1425a856b0ad2 0x4c02080f10abe 0x2c001898f12ca))) (q (q (w 0x37b470d8fac80c7 0x14e403384250c2e 0x2dec09483510a7e 0x18c322816d1156) (w 0x15642af8005096a 0x263c00180f10082 0x133a009c00b0026 0x2c4c140418b5e)) (q (w 0x1e6005890a80c7 0x259204dc00b1269 0x2c4b840a78016 0x396005851281bb) (w 0x263a07ec00b12ad 0x2c37641158016 0x47e00589888233 0x21fa096c00b0a21))))) (q (q (q (q (w 0x2c49041378016 0x5360058af0827f 0x3e2a0afc00b1651 0x2c42b416f8016) (w 0x65e0058fba832b 0x33420ccc00b1f59 0x2c7f8419b8016 0x6860058c18833f)) (q (w 0x33820d5c00b04f1 0x2c01e41c18016 0x14e0058052807b 0x13820e4c00b0595) (w 0x2c2de41cf8016 0x79e005871683c7 0x165a0f5c00b0dad 0x2c05241f18016))) (q (q (w 0x7ce00587be814b 0x3ba005c00b1a09 0x3e416641f581c6 0x1664451838683ef) (w 0x7da101c18705c2 0x7de2d981e10b62 0x175455883a103f5 0x81e29f800483f7)) (q (w 0x3c210ac0eb18f5 0x4bc07042199ece 0x87e2a58d42825f 0x3ad2110c6611595) (w 0x12b40e942298b62 0x8d664880dc83a7 0x1bf211bc0732061 0x113c22b402d805a)))) (q (q (q (w 0x600080ec8477 0x22ea076c49d0905 0x1274116423d8962 0x8fe14285d8845b) (w 0x12121c4af0009 0x12f40024245896a 0x9562128004849b 0x1212bc42d0009)) (q (w 0x10ac00242618af6 0x9c62bf800484c7 0x1213ac5470009 0x150c00242778842) (w 0xa0e296800484f3 0x12144c52f0009 0x4a400242918a66 0x48e09180048253))) (q (q (w 0x1215dc52b0009 0x1524002411d823a 0xb2e2a28004857b 0x1216dc5410009) (w 0x14e4002412b8256 0xb9e29b800485c7 0x1622002c53d0009 0x145c09842e98a2e)) (q (w 0xbb628b84348263 0x7a178c5170865 0x145c00e401f8a2e 0xbf628b8550803b) (w 0x114a17fc5170b1d 0x1b9c2df4305857e 0xc260399062860f 0xf92187c2e51139))))))) (q (q (q (q (q (q (w 0x75c331431983b2 0x190c1a2807a83af 0x227c2008e3d00ea 0x18fc77a432785ca) (w 0xad41b18401064e 0x16c4465801720ea 0xb1472c830502ea 0x5a193c82b0592)) (q (w 0x3ec07c84ff07be 0x12440d43238646 0x1c3d14049903a 0x383c04d40078dce) (w 0xcc6350809a8653 0xcc440e87870a39 0x15740018933082a 0x1a5c04d80a30236))) (q (q (w 0x371c14280fe866f 0x24441bf87c114f6 0xd4418a829b125a 0x21c44938007060e) (w 0x46c3738e6f14a2 0x1c2440d86ff066e 0x26c0518331104e 0x1cd449b42858652)) (q (w 0x29340018285066f 0x26c0518331103a 0x29340018336850b 0x26c0518331103a) (w 0xc7c2d28112866f 0x36420b87290e8e 0x2dfc28e851f02ca 0x1b0c19b8bcd0ab2)))) (q (q (q (w 0xa1449580390162 0x206c41287871786 0xc4998331103a 0x28c194885f0236) (w 0x24b201cc6970136 0x33d43ce84a3172e 0xca401c811b0006 0xe604d80a31462)) (q (w 0x6f425c89bb01a1 0x3d9415a81510372 0xb2068c2e50d8a 0xa6437940cd819a) (w 0xa163c3879d1a72 0xca61e683af0d19 0xa14198c4170a39 0xa6407342858f0e))) (q (q (w 0x59406d40e7827a 0x42c0738e21031a 0x1ee43b8851d1a72 0x2e42e18b47210e) (w 0x79c09b87c70fbe 0x47c31585a109c6 0x199400b811b0946 0x63471040db8cce)) (q (w 0x4f405887070216 0xa145af84c31a72 0x4dc51187870f3a 0xcde08d84a3023e) (w 0x36a19cc5eb027d 0x199c3328017066e 0x18a42d084e303ce 0x1a1a06dc11f0c56))))) (q (q (q (q (w 0x3d43aa801708ea 0x1b9c31284e30dba 0xcde00380dc81eb 0x36c19b40f581ea) (w 0x26da06dc1a101ea 0x36c0538871014a 0x36e0d086250dce 0xa8207ac83f0035)) (q (w 0x17fc290810f021a 0x52086c64d0c9e 0x182c28e820f0952 0x1a5c28d8302802b) (w 0x147c0738e008607 0x1e1c2af810c81cf 0x1e1c2d08014821b 0x18a4315810d0ffe))) (q (q (w 0x3c42af8137023e 0xc0c073401581b6 0x1e1c08680150c02 0x18a42d081370f02) (w 0xbbc2af811f0c56 0x3d406d80f106ae 0x4fa00ac0db01e2 0x26c16782d103f6)) (q (w 0x21145e183aa81cf 0x3c42af81370d9e 0x6340fb8e1681eb 0x128c32d869d01ba) (w 0x192086c1370932 0x1f643bb870916b2 0x4e4086851d0faa 0x1d9409d81850656)))) (q (q (q (w 0xedc137809b01ce 0x3d41a8835b14ca 0x18ac31481370216 0x68400a813d0abe) (w 0x193c005864d0c8a 0x47c2ff80db01e2 0x1e1c3ef83aa81eb 0x19342af81370a42)) (q (w 0x3d42ff80f10c9e 0x3d606d811f0c56 0x18ac09b8a9f0755 0x36c078855f023e) (w 0x6140bf82a0821b 0x43607a810c82ff 0x37410f8e710621 0x182c251810b040a))) (q (q (w 0x1ffc07e851d0a42 0x3a2c41f84890f0e 0x47c20a855f0d96 0x12ac0c2804283f7) (w 0x4dc28e852103f6 0x1e1c20a8081027a 0x47c2af86cb107e 0x18ac31485a1021a)) (q (w 0x5406d80f1023e 0x5607a81a1014e 0x10e4228bc3012d 0x3d400a83590da2) (w 0x5606d80f10abe 0xb8c2238c89039d 0x286c367855903c6 0x319406e8791043e)))))) (q (q (q (q (q (w 0x9e412180f1195a 0x4ac3a240818136 0x16cc0fb85b104c2 0x18a07ac69d0472) (w 0x3f407a810d8bd2 0x30c20fdc243043e 0x104426f860b1912 0x3f43ff8681077a)) (q (w 0x2c81d85e9107e 0xbbe08f85a100c6 0xc0e70b875505c5 0x1a742d985b10256) (w 0x90c0fd80dd05de 0x3c4040835104f2 0xc5412e8e7100f2 0x2fca040c2790d8a))) (q (q (w 0xb8c7f28c69028e 0x279c2238cb51eaa 0x1e4167860283f7 0x1c240ca8aa10862) (w 0x20fc423869d0f02 0x78c09e83570d9e 0x9e412180050216 0x7ec00281471bd6)) (q (w 0xc5412184df09b6 0xbbe07882790d8a 0x279c5c48f8105c5 0xb9c79f8004866f) (w 0x180c16782c68693 0x211c384831500f2 0x5e41a7c0dd1556 0x4f41ab827102ee)))) (q (q (q (w 0x1784061417781e2 0x78467685d50592 0x14a400b84f709ea 0x5de23d8177112e) (w 0x141464483e30be1 0x3b8c6f58171069e 0xcdc26c817705c6 0x90c177814f0692)) (q (w 0x4f41ab82790d8a 0xabc163417781e2 0x3b8c6f5819502e2 0x5c60a783150216) (w 0x61c1c188a31415 0x1c243aa867500f2 0x47c0318db1108e 0x5e62ac80f106ae))) (q (q (w 0x11ec0bc850702ad 0xcdc26c817105c6 0x1e0418a82430692 0x47c0318db1107e) (w 0x5c6078813d06ae 0x441de810d01f9 0x7ec002810b032a 0x1e040b884df09b6)) (q (w 0x5dc0318db1107e 0xc54040813d06ae 0x5412182790d8a 0x47c06d80f10c4a) (w 0x4c200ac1a1014e 0xa1441f408182e6 0x5c634b855f116e 0x3b4c0bcc0f90391))))) (q (q (q (q (w 0x193c02982450712 0xf8453c855903ce 0x6561ab88b7178e 0x3b4c0bcc5b102f1) (w 0xabe12281fb8d3a 0x25c1a7c55903ce 0x5c40ca88451786 0x130407885a1026e)) (q (w 0x16e20cac2990536 0xe24064813f0f96 0xb418f84c70bd6 0x192403181370276) (w 0x79c122869d00f2 0x21145978bc3012e 0x4dc5e381711082 0xa6c34b811f0b42))) (q (q (w 0x2c149809b0532 0x5c608f819501e2 0xd5c0cac69900f1 0x3f214cc09b01e2) (w 0x301c0e443618bee 0x77c25c81e10586 0x12741cf8b748587 0x9c4130801686d3)) (q (w 0x2dd453387dc86d7 0x3c41b6c35700f2 0x3c0c11480f886f3 0x7644eb80fb04f6) (w 0xde2114cea51542 0x13041a7427b81b6 0x201a1a7c0f10abe 0xc6e17d843d0636)))) (q (q (q (w 0xc6c106820f00a5 0x16b43c087ff0942 0x36c4420883f0e9e 0xd5c1a780630016) (w 0x5c408f85a1026e 0x3c42b4856b0abe 0x36c315862904f6 0x131a0b8c015023e)) (q (w 0xbc09d85c90a06 0x3541698c7f1722 0x2cbc3bb8079041b 0x83e3158629026e) (w 0x9ee1f083b70d99 0x5fc09d80e71fbd 0x29e413d86450c9e 0x39e04d81370d9a))) (q (q (w 0xd8c0f080c30589 0x2a2c106431b973e 0x210407343799446 0x18a404d820f0f2a) (w 0x36c078811f0c56 0xdac0e4420f802a 0x4ac11b80611196 0xaf413a85b100ea)) (q (w 0x91412e8ed30d3a 0xd4412280f480c3 0x13043128061041e 0x6840b8813d002a) (w 0x5943b586ca841f 0x1d3c3f0884111d2 0x83c06e81e70936 0x18ac31485a1026e)))))))) (q (q (q (q (q (w 0x5408f80db01e2 0x44c0b186d2841f 0x147469c85ff015e 0x12743a787d51082) (w 0x13c61487e48227 0xcf46d9807b0e02 0x32403c80d50136 0x1d34089416387ba)) (q (w 0x1f5469c8139038e 0x168409b84c50e9e 0x3c42af862b0c52 0x12742d08d0f093a) (w 0x5408f80db041e 0x127464d411382e2 0x72c53f420f8abe 0x27a421e800d071e))) (q (q (w 0x72e16b87a70b42 0x3453f85e907a1 0x1e840e582110322 0xd6416b826f0ebe) (w 0x1fcc3a78801041e 0x15ac2b285a10f3a 0x18c0058c9b0ad2 0x21046d880f1023e)) (q (w 0x47c31585a10e9e 0x44c0318171002a 0x342006c0db01e2 0x1e4106809b067a) (w 0x18ac31481370c4a 0x6840b8813d023e 0x3424d80dd0226 0x2cbc3bb8339002a)))) (q (q (q (w 0x44c0318db11082 0x64608f80db01e2 0x40c3c5824b01e5 0xb4c06a873d107e) (w 0x1eca081c18706f2 0xcf46ea80d10e02 0xd6c03c81030136 0x3740c8835106b2)) (q (w 0x18c00684a10936 0x18a409b86250226 0x47c06d80f10c56 0x5c409e80150982) (w 0xb94380400d8342 0x29941f482b50572 0x1c6a081c33d1baa 0x15a43e180270656))) (q (q (w 0xd646b38b0d0ce6 0x354169818706b6 0x15a42858116804f 0xd646b380270abe) (w 0x40c04d829706b6 0x130434b813d00f2 0x17ac031402786a2 0x9e01380f08227)) (q (w 0x1de049806900ed 0x24e1f08a7905ad 0x1a6188827300d1 0x130415982b507d2) (w 0x4f40d0833d002a 0x9d403a419182e2 0x52400e81bb0397 0x2a40a081ae803b))))) (q (q (q (w 0x36c43cd80dd1082 0x16c41d080630a0a 0xaec144812b0d3a 0x1cc0c382bf05fa) (w 0xb940df80790206 0x1dc0348149003a 0x130408f80f1026e 0xb3c09e809b067a)) (q (w 0x1b343278092803b 0x3742ac81c880d3 0x36c455586cf00c6 0x3d8405f87b91436) (w 0x3246e4901b098a 0x64400e8db31e32 0x3c4313809b04ba 0x9c2608697027a))) (q (q (w 0x36c00a8171001a 0x47c314862b0342 0x50c3c9401d8c4a 0x39c06b832b022e) (w 0x5fc2af813b14de 0x9ec03480630c9e 0x1b341f08a790d9e 0x1a614f81371b62)) (q (w 0x18a049cb0d00f1 0x2cbc04940a98672 0x7414b80691082 0x6843158629004e) (w 0x5408f80db01e2 0x36006869702e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,26297014565956549695709207),(1,2089195),(2,990907380299677786),(3,17114833111),(4,2576175535806891741746333810597892),(5,1053968765165699183),(6,15704457325),(7,1842008533760098308),(8,139101912670389),(9,138554237419640),(11,13825851550),(12,12988039103447581737037),(13,210015244476475),(15,878288799226093659),(17,206725232705592),(18,118210252177567),(20,129207046414487),(21,14227767329),(22,3136257265096450080786),(23,1387139475112747028),(24,127007888924872),(25,1022430377661456534),(26,14362566807),(27,15237857384426896056402),(28,17114234932),(29,1040456322922045591),(30,64685353606591126132179000),(31,628938527579018289555581354132),(32,1058470720827883719),(33,25703678046),(34,15704498285),(35,945824576877142477621843648530),(36,62642100633847953061627083719086145540),(37,960664442732669702551944470537),(38,6896781920933711382196289064345604),(39,1376393),(40,1638537),(41,36270652577777240387076114),(42,4686035996358533095484),(43,24483625881584896529629188),(44,139650057699387),(45,1752110270291624014),(46,27986313341),(48,626468995025123834754745409626),(49,15436021862),(50,96725281459813916304801824),(51,572025879535271996),(53,3136257270044453732370),(54,562090067762881156561614594196),(58,13691617436),(59,1053945679448416415),(60,983064),(61,127006210957481),(62,117660093563043),(63,138551887888505),(64,1004404981955256411),(65,126458199326811),(66,222656339492894),(67,107214464581781),(68,1387175209240772653),(69,104465954054307),(70,959373385405841557),(71,572007186294161470),(72,69288098611140460453352136186829979652),(75,23623303262),(76,7748506298356499398804),(77,12080578612),(78,140204645892283),(79,9335025395928023793826),(80,1153061707843240104),(81,12080586809),(82,77380661434346075107860600),(83,14228062292),(84,15436415096),(85,13020446739),(86,4685936915517463404606),(89,10182981076688318988309),(90,76472712510875412037148821),(92,12618014350863969738771),(93,139653480259710),(94,106663500800149),(96,126451958202425),(97,12416614568),(98,563001636575395917),(99,14094276335001854787624),(101,25234407545),(102,25692219515670119061856277),(103,628929759472107184099063906341),(104,626468995135871854840747827369),(105,8389378077),(108,10182836931263069331474),(110,14362280022),(111,959373384130732181),(112,14295916706),(114,14564376776),(116,1558385673165013066),(118,12765628835850292469837),(119,71636972347950242771517588),(120,17046683768),(121,1252047977422446610),(122,70730683811607241890947162),(123,15436029976),(124,118210520432791),(126,13422755912),(127,2877899257575834312722),(129,1139527266709495989),(130,18790940677),(134,15436021833),(137,15436021801),(138,16912449656),(140,17249059068),(141,2089050),(142,87421711769690),(143,15704457322),(144,4650170895791857633998238900579148995649224708),(145,102814874558554),(146,193530958938206),(147,1071985916481233065),(148,102815008776282),(149,873801142919979098),(150,14564376788),(151,1139539913173803219),(152,837756402579759195),(153,1139532216055324835),(155,983045),(157,1747438439814627332),(158,12483231802),(159,11275272232),(165,1319061),(166,16040001635),(168,1139532214109118621),(170,8117427683325660840084),(171,13422755943),(172,990910129817329860),(173,933444572574871295301431951364),(174,210015244001311),(175,91817274818600),(176,193522570027088),(177,5132021623009201741157946706534421),(178,23623090205),(179,12617996332616565383199),(181,11141390495),(182,16040943774),(183,15704850538),(187,5152358508322660164039942555500634),(188,69823841904471627980751010),(190,58487938554180660040417698920708382724),(191,2878034374362090708996),(192,833265448409931938),(193,519993456449618544274437226644),(196,71939277558298949392384158),(197,1319068),(202,540478688689872949),(203,8117531279864542855364),(204,98964436090941),(205,15533122346360974778418),(207,113262516985976),(212,71636972352453842398707867),(213,116561655300165),(216,1914088669464338473),(219,4685954936513311146016),(223,94569275629730),(224,15704457315),(225,1769956437951479812),(226,17780412352524641137382975011207659524),(227,1805985234970443780),(228,8523395679382817882262),(229,1139532213303607386),(230,1324114368627269666),(231,990909029433245844),(233,1040448626072551593),(235,1040440377319170206),(237,104465350025366),(238,60149798141751235799932432834730622980),(241,76472417349467676515172447),(243,14362280031),(245,138552692867125),(246,1058448728112005283),(248,126038338654803130382508082),(249,7859186775444080050325),(250,586850077474408388784272351389),(251,1040456322922299567),(253,1040453574143410386),(254,131406606549150),(255,16912810108),(256,14463967798671241338958),(257,871606510504189978987528159257),(259,999914579554418778),(265,1342130966160039973),(266,1540314091997585495),(267,9445804952208749117608),(268,139650057355321),(271,1139528917520589001),(272,127008761307337),(275,71939794188730202393526444),(276,9371986439168358523049),(277,1720444883825385563),(278,1724930340437008413),(280,520003631430117401962648896046818329329668),(281,98966516719765),(282,14362673238),(283,842272647731691668),(284,8523395679382683500731),(285,140752321093800),(286,7969952817077162508444),(287,8518926502645803375550129064058884),(288,220457316237342),(289,14295916634),(290,14430134362),(292,1040456322922070167),(294,14161297498),(295,12988021089048602443848),(297,130303403532450),(298,129206375243866),(299,129206240960602),(302,1139540462862295221),(304,122609976598618),(305,129206509461594),(306,16980484252),(308,213860246470686),(309,14463967798671845343323),(311,217708537167902),(312,122609976205402),(314,139103053652058),(315,112713566543962),(316,139103053717594),(318,206722414092372),(320,1153060608600088757),(321,121510196502618),(322,567608768436477881698156998716431482060804),(325,206723622051942),(328,122609708130394),(332,1144013269452365883),(334,38387342839918694645800982),(336,23576857594774246886965252),(337,102761830983068566870712357),(341,25234817145),(343,1040453574143410266),(344,103916332425365),(350,139103053258842),(352,7748752016769458112624869853364254),(353,76775312909681487343206567),(357,121510330343514),(363,215509513912350),(364,1144042963648503813),(365,121510330736730),(369,999920077649428570),(371,999920077649821786),(372,139652943757403),(373,140204712976574),(374,1053955576127045723),(375,42208120900179232063815209416540487770),(376,1053954476615417947),(380,1022576859755666034014544347199),(382,995412079572910171),(383,1144036914724323419),(384,1139542112129949884),(385,4746628605557056284204975684534362),(386,127008761176215),(387,140204712976553),(388,1139531664151912596),(391,8670929080881532706978),(396,1040449725315489950),(397,1040455771287355567),(399,1751936541212688388),(400,1540282755446382662),(401,77076990962261832697659543),(402,427445830382119131187872109894350653554741),(403,1040442027190689958),(404,463922444504834115),(408,12765628835850292445251),(409,208915598319661),(410,210015244476447),(411,579422437054183623254145671258),(412,11275272295),(413,112162871140533),(420,8117513259417108389978),(421,14228742341),(423,1144041306998956117),(426,1414162722144378906),(430,572017629775437850),(431,210015244214303),(432,13422755881),(436,423388398456348692),(437,122609976328282),(438,69827042197563),(439,14647012061241271402500),(441,69827377963095),(469,106389493939676685070073860),(475,1751970081485447198),(483,1540282755446284355),(489,12027736546106405347394),(493,4685914397519326437426),(496,25636626463),(499,792359005176811855153662984224),(501,1035945575462789314),(510,117659824545844),(511,1144016572014116915),(513,222852783929093840212819329028),(514,30830486416546752908083230),(517,972888033585070151),(529,76473229055752567178887355),(531,1769950939722170372),(552,1153052360316616880),(560,1585451791888744480),(561,115457101611025164501631006),(562,1540300897388240918),(563,13355929156956256428111),(571,25301082143),(576,1540281106178498585),(581,69825297252411),(582,1513254010252525640),(587,121510263562434),(604,14430134434),(614,65592084914384825035800735),(616,117112149319766),(627,1805979736741134340),(630,1823994135250616324),(632,8117540287059636199510),(637,1720444882751512635),(647,1270046982769172501),(652,6247170344760028166065747717668868),(660,122609909481630),(678,76473266012291109381177531),(681,112161730027669),(691,23623032863),(694,1540287703517159503),(698,1153052362329940169),(699,1860056470931521615),(705,14353287334229856444462),(709,167680758104094),(710,15772303523),(721,17047576702),(722,227054654545955),(724,17047289982),(725,139653412798585),(736,129208120172745),(745,8670929096825860694165),(746,130857387475113),(751,1004420378473775288),(752,1040456322788008085),(754,572004986935042073),(758,17047027838),(764,572007184414973977),(769,11806488197316097802265),(785,1062978719843999914),(790,12618253041643951898694),(791,1387141124380106772),(797,139104127639708),(798,8633950029289935356063),(804,1531270608053313561),(813,1787979085415464964),(822,9408915966560640352443),(823,1139522868662984858),(824,9298014799895232462997),(829,77077802691061421352493225),(830,7859186777094421389474),(832,1139527817472065737),(839,2988723862498156331038),(851,76774685711366985132376159),(852,1441185969646010393),(858,1148544912062849193),(863,1153060608600088763),(865,23623065631),(877,3320792278522405650501),(885,68623626614880074489707731238575890436),(887,1022576859755666034014544347166),(888,1441184320110108703),(892,118487717253442801672716334),(893,127242578785220564174970884),(895,3383639),(896,11476992165),(900,3547457),(901,572025879535640670),(902,4611956265194912890916),(903,7933059328929877475479),(906,572017631923200022),(908,193528408555606),(910,126452293746778),(911,3121493),(912,1387141124581662740),(914,227055728476210),(915,117661972283475),(920,25569468472),(921,3350805),(922,25503285373),(923,3252503),(925,128651250049080),(927,3449113),(929,27985420396),(933,25703718965),(935,231453774987314),(938,14967029935),(942,3186987),(943,3219755),(944,14094456488886111289396),(950,8117540287063461896354),(951,968380585264742569),(952,3383643),(955,3449141),(960,3416379),(962,1040455773166674121),(963,3416411),(965,210015244574799),(967,17114448063),(971,14094456488885305958440),(973,38387342839901100647579680),(974,229254751731762),(976,3252551),(977,17114833118),(979,3219787),(981,10441334571815429300290),(986,210015244501039),(989,22884892697),(990,208922913775675),(994,1139537711868584105),(996,139104127262869),(997,99517145047188),(999,1148536116775346377),(1001,1148544912062931113),(1010,113262315659434),(1014,3449189),(1023,3416427),(1025,3481963),(1026,16912449569),(1028,860257354125074464),(1029,14905469169396917846062),(1030,1139539913106489500),(1033,7018560573591415235427003204747340),(1035,9335115467919631753385),(1036,127008492937411),(1040,1441184869328953369),(1047,563016481123041336),(1054,1144024262890971208),(1060,179775386009630),(1062,1720444884026613847),(1063,572007186294095894),(1065,130305551278274),(1072,129208120066204),(1078,1540300897656692758),(1080,140754468643004),(1086,15772475558),(1088,7748506298356835000468),(1092,1531292598487392281),(1094,193526529507386),(1095,945859288190328995),(1099,16040911006),(1101,15772328131),(1103,15772475561),(1111,13355938164155175510058),(1113,139651399532665),(1115,210015244501051),(1121,8338932739496235008195),(1123,98966986522773),(1125,127008827957397),(1128,14094852773211485650975),(1131,126456320434234),(1139,193522570059856),(1140,210015244443679),(1141,1058449279075770522),(1147,15384854805890759827492),(1226,1369127825113989160),(1227,7933045814280355790996),(1234,208915598770229),(1235,1040444776909365406),(1237,2761035),(1240,15906726044),(1243,140204713017564),(1245,139103053717676),(1250,11806753909694045552688),(1252,15772475602),(1254,463922444504834121),(1256,8781650092566125297735),(1257,1540292101295194191),(1259,139651869827258),(1262,1391659017658638358),(1263,10182981049200192692242),(1267,128657827389637),(1272,563010433741979690),(1273,563010433742094389),(1274,129205167055002),(1278,1342104578082299938),(1281,1071985916682657955),(1284,968391031363518614),(1285,4685954936513512472608),(1289,1040449725718405270),(1291,1387210943570026501),(1293,3383679),(1297,3416405),(1302,99517145071766),(1303,25703686200),(1304,27918278712),(1310,210015244476478),(1314,186923084324869),(1318,3416445),(1320,140754603008190),(1323,140754468700341),(1335,3219739),(1336,1441185969578876953),(1337,1071985916481134748),(1338,3449175),(1340,210015244378174),(1341,544968544220545055),(1342,3449209),(1345,3514649),(1348,3416421),(1349,3416373),(1353,25300811808),(1354,190221619224602),(1355,210030344265807),(1356,113262516822174),(1358,76473265944734366996922555),(1360,127005741097110),(1363,968391031766196374),(1364,4685936913318104604734),(1365,210015244443710),(1367,25502392373),(1368,130857387704489),(1372,572025879535648830),(1375,188421),(1379,101166412488854),(1380,25233924149),(1406,15503769763),(1410,12618036868861838114889),(1417,25233924121),(1419,186922681573396),(1421,1387175209643450404),(1424,1414164371814653978),(1430,130857387475107),(1431,3449173),(1443,186922815889476),(1449,68727597793336),(1450,210019539738718),(1453,25703464992),(1459,129754184147025),(1461,186923084324937),(1462,1459212463790161989),(1466,23623090201),(1468,423386199433322521),(1470,881511234947517659560595226660),(1471,8120942617),(1473,1062978718233223331),(1479,210562181644356),(1483,17114652887),(1485,15385354707098933878834),(1486,102816686661801),(1490,94569275646117),(1498,68725785460768),(1504,1040453574143418569),(1505,3514721),(1506,569483248557709473859642834972),(1507,210015244632123),(1508,1071983720075174051),(1514,13423149177),(1515,846777897163497635),(1519,15705358435),(1521,117660496216219),(1530,15436415097),(1537,855786745417285800),(1540,112712626946228),(1541,12988048106798344429600),(1550,37782916629923850497703956),(1551,127006345027734),(1552,127006345199785),(1555,126458065264724),(1562,1720444883825385566),(1563,855787295844130979),(1568,1540282755714834502),(1569,1540300897656692806),(1570,209463273979936),(1572,208915598319645),(1574,1139539911093215405),(1575,423386199433322525),(1576,122608164495519),(1583,126457259958374),(1586,1441185969645985817),(1587,139649252049017),(1589,126458199482454),(1592,9408807860376494784662),(1595,1878054926186668085),(1597,1540282755714834454),(1600,102265856663610),(1604,12080865429),(1612,186922681647181),(1613,4685954936513512489010),(1615,14094370921041806483550),(1617,2892123),(1619,176480139796542),(1620,4685914397519326462002),(1622,4685864841978694770713),(1624,139652272644191),(1626,13624737989),(1630,193520355352649),(1633,1878059874593038386),(1652,1053964920901877919),(1655,7047484994707095077000),(1656,28790472736),(1657,28790472729),(1659,572013783364026447),(1662,1693445826988646440),(1663,13355938164705535516714),(1668,229256563482677),(1670,25569247264),(1672,83419239239165634297397269),(1675,14027415752),(1677,231452701007907),(1680,572025876112670745),(1681,130857387704495),(1685,130857387614403),(1686,6937272407523680820169069285277714),(1690,1441221703706779673),(1692,1558297154224300058),(1699,8375794703545371508904),(1701,229253677752355),(1704,8744810636617775857818),(1705,104466155413658),(1715,423385099720368153),(1716,140754468700347),(1723,68727597367349),(1725,7748727318113949533057877208006722),(1734,104466222637083),(1744,27985420341),(1752,1720444883825385534),(1763,188022595969046),(1765,1720444882751512638),(1766,140754603065531),(1767,188022595969094),(1768,1540287703517159497),(1769,1387139475112828948),(1770,1139515171880214698),(1771,124808261599429),(1777,1261054628464893974),(1780,235853767696464),(1785,563009333626552370),(1789,572025879401316411),(1795,572025879535648827),(1798,109963243364404),(1803,8633932013241286017178),(1806,210022760964158),(1810,7896134315035445149847),(1811,963880284776161431),(1816,15436677241),(1820,9335124487216131555484),(1821,4686036004053235204121),(1828,1067474619869798548),(1831,1139541563380678826),(1839,963862687354896441),(1843,38387453542908282603651134),(1844,626468994619286449688080244892),(1847,140204712829115),(1848,139101912670395),(1854,117655865049145),(1857,127005942423702),(1859,14094897809208229158973),(1864,140204712829109),(1869,104465752776873),(1873,8523364145386782736542),(1874,127006345175209),(1877,999917329072120009),(1881,1040456322922488009),(1884,1071983719337238694),(1888,104465350074518),(1893,140754468380845),(1897,15503868067),(1898,1035945570563047519),(1899,1144052858179518559),(1905,102265185853589),(1933,1144016572014461054),(1935,17046683681),(1938,115460902239311139005259838),(1942,208922914275453),(1946,1053944575909773375),(1950,127006345126038),(1952,14130777950603501305881),(1958,8670942610374595756226),(1964,138553901154425),(1969,846820506968440130827731935290),(1972,963872583362273338),(1973,963872583362273343),(1974,1035930177400258623),(1977,14094366441083222614110),(1978,900822188578897983),(1986,8486376073400448991381),(1990,1058450378587398298),(1991,15435874337),(1994,38387342839918694645801010),(2001,138554169589859),(2002,1071985917353828522),(2010,1071986467646333099),(2012,1058448728917385385),(2014,128658296479850),(2019,113262516986019),(2027,11275280441),(2034,1139540462862434485),(2041,176480139853883),(2043,1531270608053510173),(2045,25502392397),(2053,842274297536159913),(2056,963880279943667784),(2057,963872586918969395),(2058,11806461176817845182512),(2059,1414215499306721333),(2064,1860040527677186101),(2070,11363577201006901370909),(2077,1720444883825385559),(2081,1720444883556876335),(2089,103366241132713),(2092,15704342561),(2099,9371999949412451016790),(2104,99517682000020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456391 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3740f3804709d1 0x15dc02d40158d2e 0x19b46e6401d9436 0x52013c6e70f46) (w 0x29d450d857711a2 0x37434b87e10fba 0x11e04e813c802b 0x1a61028e710615)) (q (w 0x72a049ce710d89 0x1eec26140bf857a 0xcb4362811481af 0x1a445740db862a) (w 0x79c7ca4069886e 0x328c2ca40e781ba 0x7cc7c241178a3a 0xf8c25c83a68287))) (q (q (w 0xc420a4c0210b62 0x4ac17141718216 0x126424e82e68323 0x6be04e89488343) (w 0x23446bd89d31091 0x6ee251884d0f6a 0x38e20e5c1230009 0x95417341f38c8a)) (q (w 0x1b2c5b38592841b 0x186c12a8074841f 0x9ce6228c488497 0x186a13dc5b31791) (w 0x4aa144c2570b6a 0xa26091828914e6 0xaee2db85b50cf9 0x106215fcbd70119)))) (q (q (q (w 0xcb630486070c9a 0x5362ce814d0c39 0x4f21bcc26305cd 0x2f8c186437b8526) (w 0x1a5c17b851e86fb 0x136c0a786c4870f 0x59a1c4c0751376 0xbbc086416782d2)) (q (w 0x5cc0fe8755044e 0x32d422a800505ce 0xc2426f833d0022 0x138c07e82cf056a) (w 0x9720b4c24304f2 0xd24002900b0352 0x9e40728197196a 0x1e416e813f0486))) (q (q (w 0x5a627182cf02d2 0x2d4550880d0015 0xacc01a81450e02 0xcf41868dd5056a) (w 0x213c1a88357027a 0x5a401ac4e30e2a 0x26205ac0f1059e 0x1dbc07c84cd0262)) (q (w 0xeec16e813f0f96 0x26ec26d84df00f2 0x94419e8011068a 0x12b416782b7056a) (w 0x5d41368370828b 0x74404582c903f2 0x6a62f4815e82e7 0xdc20fccaa10219))))) (q (q (q (q (w 0x3ec0d482c519de 0xb7409f82cf03f2 0xd0c82941a980f2 0x354403b801e83f3) (w 0x223c159880d057e 0x26ec0d4833d102e 0x14416e813f03f2 0xb3c0a280e300f2)) (q (w 0x99200fc4ad01fa 0xad403bc6c501c6 0x9dc04641a9859e 0x5ce158834902e6) (w 0xb9c16481d506d5 0x1f2c65a83bb01f2 0xcf4008817309be 0x12b416780510352))) (q (q (w 0xb7403c405184f2 0x7c0288173827e 0x1f205ac0b501ba 0x12b4070807d83a2) (w 0x2d674880b48353 0xad426f83bd0021 0xd413b868083fb 0x87c06e807d011a)) (q (w 0x6a40fe80e300ea 0x3a4407881f91376 0xd60b982cf016a 0x2a8403180ad02d1) (w 0xd407582dd027e 0x14203ec0f101fa 0xd5c03e80dd003e 0x7e16e813f01e2)))) (q (q (q (w 0xb7409f81a90d39 0x65a028c2cf00f2 0x3c43c78c71091e 0xd2422c8487036e) (w 0x226c1d083a5023e 0xb240ea81d1011a 0x18c0808051058e 0xcf401a80eb1542)) (q (w 0x7e44dd82cf0352 0x14603c82dd027e 0x14426a8ac70ed9 0xd407582cf0f92) (w 0xb7409f81f91376 0x1c4132403580f2 0x7e44dd80350d8a 0xd603c82dd027e))) (q (q (w 0x7c08d814501c9 0x7f426d833d027a 0x7e44dd8035056a 0x1e416e813f0352) (w 0x38c15a401f859e 0x7e400f801100ea 0xb3c03c82dd027e 0x1d40de8fd6803f)) (q (w 0x4415a82b301c6 0x136a01ac01f059e 0x1f60fe805181ca 0xc12056c2e101ed) (w 0x2b46108e830bc2 0xd42a581a900fa 0x1f6167801f1fae 0x23fa05ac16d1c9d)))))) (q (q (q (q (q (w 0x87c07bc5f305c2 0x7e00f803500fa 0x141c50985e100d9 0x226c2e982b8806b) (w 0x1f612a834880db 0xae415a80210301 0x190413280e303ea 0x214a080c4ad0d8a)) (q (w 0x38c0e784db0732 0x40407286c504ca 0x286c00d81768203 0x180c3cd879100c6) (w 0x4409e863f06ae 0x7c0808315067a 0x3a440788079030e 0x12b40774101823e))) (q (q (w 0xba44e8808e81df 0x3754091835105e2 0x22da047c7e50622 0x1a0c047414596b6) (w 0x51409e8d690602 0x8407780dd03ce 0xad417281bf0e02 0x99431f80e30572)) (q (w 0x1e40c386c50c82 0x372047ce9101e2 0x87c1ab8603194e 0xc5419e8011027a) (w 0x3a440788101011e 0x1e12047c079003e 0x4fc1b08113006a 0x23c4dd834320a6)))) (q (q (q (w 0x8ac3da8404806b 0x105453a8a1b1886 0x45c3f087dd082e 0x37425185e50b2a) (w 0x157c1b083ef006a 0x47c13c8e9101e2 0x1e40c39053027e 0xd604789bb0686)) (q (w 0x4bc82989c90151 0xd431a86c51376 0x180c0f18ff2811f 0x174c26f8079196a) (w 0x3be07884ad1136 0x211c384860300f1 0xd5c07780dd1556 0x18a077c13d01e2))) (q (q (w 0x3a4407741018062 0xd5c7a08aaa81df 0xcf409e831501e2 0x4403c821f01ba) (w 0xcf435e80ef1d22 0xd4140808f062a 0x17cc7ba4035803e 0x3be5178a3d011f)) (q (w 0x2f542f3807b18bd 0x44e2af8f7280f7 0x25d203dc07b0069 0x102097c55b0abe) (w 0x2040988505012a 0xd2419b84d88083 0x99436240818486 0x3dcc7b58a3c812b))))) (q (q (q (q (w 0x51609787188263 0x2f0c0a2840b1885 0x1a8440d88250dfe 0x134c829804f18ce) (w 0x1dc13c89bb09ae 0x1de03d8035003e 0x414c5fa85e10f09 0x38c03b821f00ea)) (q (w 0xb8a03bc03500f6 0x2fd203dc00513ce 0x94c5d2819d0bba 0x190415c82b505ca) (w 0x1dc01a86c50602 0x5ce2af86ca82d3 0x28f40b986c9041d 0x206c4128a1b1786))) (q (q (w 0x39248388c670d42 0x1dc01a801f20a6 0x3a440b489bb04f2 0x90c04084da80ef) (w 0x5a62f0869c8103 0xb5c49f87a71025 0x5de1ad835906ae 0x240c47e84fb121d)) (q (w 0x67613f86908303 0x90c040807d09b5 0x1aa40c0407d8a96 0x206c4138a1b0e12) (w 0x307c10a893e836f 0x5cc09883570d92 0xf24000413186a2 0x156c6e78dc7078e)))) (q (q (q (w 0x252c4ad897506a6 0x6dc0c081310003 0x206c37f8a1b031a 0x11ac621893e8263) (w 0x5de0b9835702ee 0x1e1c0db81810002 0x206c37f8a1b103a 0x1f435081310bfa)) (q (w 0x7c072876d031a 0x10dc19e8315006a 0x603b80110a96 0x61c0c2823111f9) (w 0xdfc1c08f1f02ba 0x286c5418709020a 0x206c41288270f02 0x23c459407d903a))) (q (q (w 0x1a8421b831500fa 0xcf4008801f006a 0x28f478f407d80ee 0x209c50d87090702) (w 0x10404c408f9036 0x226c2e9869d01f2 0x12b41a2833d0b1a 0x271411f87968083)) (q (w 0x3cd41ab8ea511fa 0x44e1a881131eea 0x44c4ad85f30069 0x29f419e8315011e) (w 0x209c384881b1436 0x1a844128a83020a 0x1f4020801f006a 0x3dca000c0770002))))))) (q (q (q (q (q (q (w 0xe0482c8f1f1e4a 0x206c4138a1b0e12 0xd5c7b48f728083 0x1f42f3871c80fb) (w 0x1a8440d80411436 0x95413b808d1da6 0x7c12184df0692 0x152c19e8315006a)) (q (w 0x44000821f077a 0x18fc101404180ee 0x1f60b986450d92 0x1c9420882f70a49) (w 0x16842518681025e 0x1f44a58975131a 0x166203eca1b043e 0x4bc0c38c0b0d1e))) (q (q (w 0x25d41a98a7b0946 0x1f42fe81771296 0x1bfc5e187090302 0x209c0db87871436) (w 0x1a8440e881b104a 0xcf418a8035003e 0x410f83ef086e 0x3a4402080770022)) (q (w 0x7e64482e28003 0x1ea01ac07b09bd 0x1bc04f40419912 0x27a03bc80d11d6) (w 0x1dc0a7833f118e 0x15bc64f40779912 0x1dc26d84f101c2 0x32d46eb862080ef)))) (q (q (q (w 0x5c1b2817a80fb 0x8cc4fa8a9d083e 0xd047388c8909aa 0x32d4002408d8d8a) (w 0x53c0a3808f89be 0x24b42b78760820b 0x70414983da8227 0x3c404d80dd027a)) (q (w 0x322403d84d8825f 0x4c6028800101ca 0x11344638fb51c2d 0xc4c73883410d76) (w 0x39464484d9061a 0xd440b986451ad2 0x206c50d8131147a 0x14400080a30d42))) (q (q (w 0x78470b41319166 0x36c6568351059a 0x37c05e807904ca 0x1a742d985b11196) (w 0x26c06e810d00a2 0x409880fd01e2 0xa24094816c81bf 0x53e12a80050263)) (q (w 0x218411183eb0311 0x5ec65a844d1f4a 0x3224043823309b2 0x191402880e50296) (w 0x53c51e817306a2 0x28c350881b1436 0x37444e4898680a3 0x1bfc028895b12ea))))) (q (q (q (q (w 0xba405186a11036 0x27240864051829e 0xd04028808781fa 0x37c31a86c51ce2) (w 0x322433740518002 0x128c6c6851e81bf 0x2f0c40e8787028a 0x5cc36486a1104a)) (q (w 0x28c5178a3d06a2 0x9e44dd833f0002 0x61c404410d80a2 0x137206fc07901be) (w 0x1a746eb80df01ca 0x408680dd03ce 0x1462d480510a96 0x28bc51e83510845))) (q (q (w 0x26ec19f80010146 0x39404040df84f2 0x65a072c27900a2 0x4141a3824700fa) (w 0x431a86c51812 0x1f6072827900a2 0x4bc072c0a301dd 0x3be03e80510002)) (q (w 0x404c14989c91ec5 0x8bc15041058d2e 0x1b144dd8a9708ee 0xa9415483150282) (w 0x1b2465e8105019e 0x5cc51e8f7504ce 0x286c37f8bc3142e 0x207440d88251516)))) (q (q (q (w 0x40518e0d0d42 0x3bc31a807d00a2 0x20fc5cd814c820b 0xc5c1ab88b71952) (w 0x37409e81e70526 0x3bc31a81050136 0x3be03e80510002 0xc5c40e80cf11ed)) (q (w 0x8641ff894b1592 0x3bc082c93901e2 0x146000805100fa 0xb9c6448cb5039d) (w 0x7dc34e407d85c6 0xcc1d2814281df 0x13dc34e80f51d82 0x322403d800509b2))) (q (q (w 0x1b3c1a8836b04c2 0x28c350881b1436 0x413c807d0ab2 0x39a401f403380a2) (w 0x13dc65a81cb04ca 0x98401984db09be 0x4028827900fa 0x18d412a80928067)) (q (w 0xfe13c8223016a 0x1b3c005835101dd 0x156401980430d96 0x1f4138836b007e) (w 0x16a4028800104f2 0xfe20b84268067 0xd9407c8ea30a09 0x1a7411c85b106c6)))))) (q (q (q (q (q (w 0xcc2f9883c8087 0xb1c18c80c280f7 0x17cc5bf88fe8127 0xd4404940b580f6) (w 0x3e467482ff0d9e 0x18c2d885b30086 0x1a742af811f0456 0x14403c818716b6)) (q (w 0xcc05a855f0002 0x30c0f7820e8067 0xd4401482cd058e 0x286c5e1807b0d9e) (w 0x144350881b104a 0x405180330c6a 0x10a019c033010e 0x16a2021c69d0b66))) (q (q (w 0xd4479e40338066 0x206c50d8f730d9e 0x9e404084f70d42 0x4051836b0ab2) (w 0x1b1418a820280f7 0x23f413c816d0c6a 0x1ec2ac8271116e 0x206c50d827900fa)) (q (w 0x209c38488251786 0x28c02880330d42 0x33c43cc40518002 0x26c09e81871a6a) (w 0x1f42ac805100f2 0x146019800104f2 0x1ee000803301ca 0x4f404d85f900f1)))) (q (q (q (w 0x1e2043c00100fb 0x1ec043409385a6 0xce2d4803300a2 0x74435d8c03041d) (w 0x76c1668d69186e 0x3ac4128bc30266 0xd4426886ff10da 0x1a8440d8a1b147a)) (q (w 0x32c412180010146 0x2a028c03301c2 0x3840b98c9f0062 0x2c1408040318486) (w 0x1264018884114ea 0x12b406e80fd1962 0xc62d480510066 0xf141e58b2d1ed9))) (q (q (w 0x28f462186451eea 0x206c50d86ff02e6 0x38405184d10d42 0x74c03140518486) (w 0x4f41ab80591552 0x126402880fd01ba 0x90c0188105095a 0x1a9a018c0010066)) (q (w 0x25419f8e71077a 0x42ac82e30246 0x53c738403384f2 0x14613c86350d8a) (w 0xc3203dc0851015 0x21613c80950246 0x137c64488c70605 0x2147388341077a))))) (q (q (q (q (w 0x21602882790002 0x1a8440d8a1b16aa 0xc400080a30066 0x56402084da8067) (w 0x14401985070083 0xce018800104f2 0x6ea043c59f0121 0x24cc81d84a30662)) (q (w 0x147204ac6c9125a 0x352c04840b5871e 0x35ec2e685d105b2 0x15dc13787a1016a) (w 0x1e1c2518c4302ce 0x99c36486ff1436 0x352c01f851c81cb 0xdd4152403f8f0e))) (q (q (w 0x1a5c32d81ad0b2a 0x16c42d980ab007e 0x25b416b826f0d3a 0x25bc83383350c9a) (w 0x2a2c04a80e510de 0x1bfc50d881d0f0e 0x1a844128bc31036 0x137a04ac2670d92)) (q (w 0xef424a818b011a 0x1b147388341011b 0x25406f80770c6a 0x206c50d8a3d02e6) (w 0xc41f782e90d42 0x25601980010146 0x16e206fc2491425 0x27c03780df047a)))) (q (q (q (w 0x434e830b0346 0x1be10f8e710a0e 0xd44037842300ed 0x39c42838001147a) (w 0xcc0188095043e 0x29f400080ca8067 0xb1a019c0331082 0xf1407585d50186)) (q (w 0x1f1c621886d00df 0x21405584a3007e 0xb5c34e85b10b66 0xd44322800b0c9a) (w 0x1ed436786cb07c2 0x374000809b026e 0x25a01fc11f03ce 0x21145e1807783ce))) (q (q (w 0xfe0198031007e 0xd0435e808d013d 0xd442a68c4d1ce2 0x18d400086cf193e) (w 0x8740b840858d7e 0x1afc4dd86bd0a3e 0x310c1ac8090811b 0x36c03c848118ca)) (q (w 0x2724031859f011a 0x29d468d87870e12 0x214420883f108e 0x14417484a30c6a) (w 0xc406e81e7007e 0xcc000809b026e 0x413c8040807f 0x3acc34e40418a0e)))))))) (q (q (q (q (q (q (q (w 0x1c3a028cc3500c6 0x136c26e8a090266 0xc443f28c8907b2 0x3acc0058607040a) (w 0x14441f87ff0d3a 0x47c0e080410abe 0x141c0198001001a 0xc401f821f1ce2)) (q (w 0x1f940148aa68067 0xcc31a8389043a 0xfc10f85071ce2 0x2ec2f640338062) (w 0x10607885ab007f 0x17443ce40338066 0x109c3d080b707a6 0xb5c13780b5157e))) (q (q (w 0x1b2c4688c4318f6 0x286c37f85770f6a 0x1a8440e881b0f0e 0x63424c80a309a2) (w 0xc02028c24301c2 0xbb42ee86811ce2 0x8434d81df0442 0xcc12180e10266)) (q (w 0x1e7c5be40218062 0x7440d2831f034e 0x181409f8205082e 0x1fb43ff85eb0c0e) (w 0x326c420883f052e 0x84031800b186a 0x1304006811f0382 0x3840c684990d36)))) (q (q (q (w 0x14404d81370486 0xc41f780331962 0x42c7c640218002 0x188c2088fc70a4a) (w 0x20fc31a87871706 0x1a6c0108c9f044a 0x32c407082430932 0x405a010c0410066)) (q (w 0xff47b482e306ae 0x22dc44640338ab2 0x2f0c13c80010066 0x206c50d8781104a) (w 0x28c350881d0042 0x21c0dd40338002 0x373c2518d4b016a 0x1e1c45b8335127e))) (q (q (w 0x5cc50b82670d92 0x1bfc0198113147a 0x207440d8a8b1436 0x8401883ef0d42) (w 0x7a019c0010146 0x9e428384db0002 0x50a00fc0310066 0x27242c684fd1d82)) (q (w 0x20436783511e9a 0x5641dc850709b6 0x1061b5855904f2 0x2162f385c11261) (w 0x2c4c042872111f9 0x9e401085070102 0x405180c90062 0x104420877714fa))))) (q (q (q (q (w 0x141c13c84db0042 0x7e00f80310066 0x1060518a2f0ec1 0x235c1ee8eb30bb5) (w 0x157c36588b70c8a 0xc40108033003e 0xc7c66182128067 0x96c68887290eba)) (q (w 0xa9c17d818f0222 0xc5c58d8b21202a 0x2c4c47e829306ae 0x29f43c08709142e) (w 0x210441f88470eee 0x10405184c10066 0x4010801f0abe 0x3746568078803f))) (q (q (w 0x8409e831706ae 0xce000801f0136 0xd742db821b03e5 0x3b8c05e8553023a) (w 0x20410f82e30216 0x5641dc850709b6 0x18bc03c404184f2 0x156436788410eee)) (q (w 0x9e426d80c90082 0x26c010813d06ae 0xcc2838001003e 0x34d403c40338062) (w 0x157c36788470e12 0x26c09e83570066 0x7e0108001003e 0x90c03e8cb100a1)))) (q (q (q (w 0xc41f78001003e 0x158c2c5401f8042 0x29c42ca806506a6 0x1bc418b890f030e) (w 0x2f0c78d81e512ea 0x2244138709104a 0x8c40e8a8b01e2 0xffc10c89391296)) (q (w 0x33c13c40338002 0x2c6c019850709b6 0x2a2c15380c901e2 0x252c18b8023103a) (w 0x41ff82191272 0xcc06782428067 0x8c40e8a8b1636 0x3c410c83ff1296))) (q (q (w 0xc4010801f1272 0x86737801f8002 0x29443c784750141 0x8e37387a3060e) (w 0x6140594031803e 0x209c38480648067 0xcc3508769062e 0x6b432d84e70e5e)) (q (w 0x2c6c15384ab0952 0x1304545879d0112 0xc5c2fa82930236 0x2a2c50b88d70072) (w 0xe45ef86a1103a 0x28c010801f0006 0x1142020c0310002 0x43c1aa4051851a)))))) (q (q (q (q (q (w 0x1f42e781dc80fb 0x1e0c40081351882 0x1e743a782650f8e 0x37405284a3136e) (w 0x21c4006811f0ab2 0x1b9c00187a3000e 0xa4c01880630b3e 0x840208137027a)) (q (w 0x400f811b0072 0x7e14a836e8003 0x1f4c3c784930141 0x9340c8402185d6) (w 0x10631d824a8063 0x40a040c49d1931 0x236000808786a2 0x3f92048c325178d))) (q (q (w 0x10631d804100e6 0x1ce1c289950701 0x172a04ac49d1fed 0x2a24511879d0546) (w 0x2868168ff6813f 0x1274052cd6700f1 0x2ce13a820c8157 0x2d652b8ecb017d)) (q (w 0xcf413281231aa1 0x1861228ed300c2 0x31a05dc1790d39 0x206c50d85f50f8a) (w 0x397a05ec6c90d42 0x21c36640bf8f8a 0x1a8405e881b1436 0x2f60008565017e)))) (q (q (q (w 0x240a05fc1d9064d 0x1c242fa8073030e 0xd5c2b286a1104e 0x15ac1db87650c9e) (w 0x2fa061c5651cfa 0x1a8411a9011059e 0x2f1c4208a7d0be6 0x159405e8f690186)) (q (w 0x17d40268902817b 0xff42b2886f0be6 0x2a0c40e8a8b1446 0x30e05186a1104a) (w 0x1a5c00f83af013d 0x30a044c0890c56 0x1594000895d017a 0x2f42f38ed4817b))) (q (q (w 0xaba05ec56512de 0x2f605e85590002 0x1c242fa8f8f00e5 0x1ce3b286a1104e) (w 0x191c32783b70182 0x30e2b586c91f7a 0x179c4208a7d0515 0x40c46b40c78d9a)) (q (w 0x30c063835106ae 0x1ca061c0bd0002 0x3ef4323864f076e 0x1ce051856b0d92) (w 0x28403480891789 0x288c43b8f6d1262 0x1a8440e87ff1516 0x179c1ac826f06a2))))) (q (q (q (q (w 0x1a8440d8a1b0d9a 0x309c5ef80731f7a 0x30c05185690ad6 0x1a62af8001017a) (w 0x1ce4208a7d04f9 0x10dc0ec8e7106f9 0x17cc2fa824f122e 0x19341db83510f62)) (q (w 0x1b2c4748aab127a 0x209450d8bc3116e 0x226000895d1036 0x245c16780bf0145) (w 0x17cc2fa86a1129a 0x3d2044c0010112 0x1b3c49e80a186a2 0x1cc1228001116e))) (q (q (w 0x1a400089630112 0x226679882480e7 0x2f675281031901 0x1be232806f0641) (w 0x1bfc03780891205 0xd4432280bd1036 0x22dc00086cf0d96 0x2f6034881b1436)) (q (w 0x7ec34e81f706d5 0x1b3c1a880c3848a 0x286c05e80690002 0x23fa039c0731036) (w 0xb3c0518fd7017e 0x1cc58985f30d42 0x30d4044890680e7 0x1cc7de881b1436)))) (q (q (q (w 0x1ce03982ab00d2 0xae000802b1525 0x20745118b6b049d 0xac07688251786) (w 0x1e1c2c1864d0f62 0x286c3da86cb103a 0x179c377402b9036 0x40158963093a)) (q (w 0x286c039833500d2 0x143c69c402b9036 0x2cbc044c787098a 0x165453787e10fbe) (w 0x22dc32683770402 0x127436586cf066a 0x36439987b6817b 0x164c0588415091a))) (q (q (w 0x1314040851d0163 0x2cbc3a787871786 0x210441f8845045a 0x1a842f982d5017a) (w 0x9f4589849d0b42 0xac000806900e6 0x28c05f895480d3 0x1a842f98981059e)) (q (w 0xac034816f0bce 0xac2d5803f0057 0x1b3c043813c8057 0xd3c053403f916e) (w 0x351a034c02b0002 0x2bf4126869d025a 0x2a8409f85f701fa 0x119419080eb078a))))))) (q (q (q (q (q (q (w 0x29c01f884114ea 0x1ce06e80f10002 0x7a437c85770eb1 0x73406a804b002a) (w 0xb4414382090a32 0x1fec3ab85fb065a 0x13b418f84270f52 0x1ac016801f001e)) (q (w 0x326414b83af0766 0x1ffc3ce8d4b013e 0x313c09b8a231516 0xd44037400f81ba) (w 0x20fc36586cf0c8a 0x1cc04d800f0f8e 0x3c400080a701ba 0x1934303400f8b9a))) (q (q (w 0x6c42fb82f302fa 0x28b4167813f0c06 0x1e407c82590592 0x30c2d8836b0586) (w 0x32640b2869d03f6 0x1d3c3ff8bc30e12 0x2114423813d165e 0x3b4c420883f1086)) (q (w 0x29c09b803f00c2 0x1a4007824501e2 0x4006811f0382 0xb4c6e940158056) (w 0x6ac016807902c6 0x3fdc14b813d0752 0x1e746a58c77013e 0xb60538a231516)))) (q (q (q (w 0x22dc36780a10279 0x5404d802d107e 0x34078800f048a 0xac0e0811f0002) (w 0x3ae41b0400f80d2 0x225c07c8a2d027e 0x98413885b11532 0x7ec0618ed30d3a)) (q (w 0x3c24d80dd048a 0x560158001014e 0xdac0cf81f70635 0xa6409e804304c2) (w 0x126424d80dd002a 0xac00080a7001e 0xf340c98402801f 0x32641908cff0c0a))) (q (q (w 0x20fc5978a750ffe 0x40ec67b80b71082 0x3740f380e7053a 0x23409e4015826e) (w 0xb60788bc70d9a 0x131403a822f0199 0x10e15e82750986 0x15a025c33d0fc9)) (q (w 0x12c09e820b0bd2 0x15641308a0b08ba 0x61c324804305ce 0x2cbc64c8245026e) (w 0x1d3c67f8193040a 0x1ffc30284111082 0x18c00a802d107e 0x704007800b014e))))) (q (q (q (q (w 0x3c408f8001001a 0x12e01580790056 0x3cc04f873d1bc5 0x9bc0298737075e) (w 0xb9a030c295052e 0x10441958b2f0086 0x36c4733879b1082 0x61c14a806106b2)) (q (w 0x15ac2b4855905a6 0x1861d9804c8087 0x1ee43b985eb098e 0x3543ce87250e7a) (w 0x27c2f5806080d3 0x20fc597873f0eee 0x1a40218c351082 0x12c04d8079026e))) (q (q (w 0x29c00a84e3048a 0x70408f8001001a 0x3c4007800b00c6 0x34419c40438056) (w 0x15640d086bd0d72 0x2d403c8b7500c6 0x181420888451786 0x39c016883f0ffe)) (q (w 0x18c05380430d2e 0x340e0800f0016 0xac078811f0002 0xbc07989dc805b) (w 0xb4c12080530e72 0x17a437d402f81aa 0xd642f58db11082 0x15a42b5802e8097)))) (q (q (q (w 0x4241fb804c805f 0x2cbc39f87770bd6 0xbc61a8a0b1082 0x61c16980d50096) (w 0xb404d8079026e 0x10c24f849b0942 0x18c08f8001014e 0x3e01580f1001e)) (q (w 0x131428e8b750161 0x1e1c5e18c9916d6 0x21141168b2f0e9e 0xa7c01f8841107e) (w 0x29c24e80f10abe 0x29404d402d8002 0x1274078855f005a 0x265a016c001014e))) (q (q (w 0x34e457e810b0972 0x10443c3814907ba 0x3243ef83a90356 0xda45ba80d7022e) (w 0xbe053849d030e 0x3c08f81c10059 0x2e3c51e400f8056 0x288c044402b893a)) (q (w 0xddc350402d893a 0xb43ef881d0b2a 0x28f4135833514de 0xaf40e5402d8abe) (w 0x87400b807504c6 0xc34188824d06ca 0xfe4fa8e7111d6 0x9540a78b830499)))))) (q (q (q (q (q (w 0x18d4098803f04ea 0x27241418fe4807f 0x227c30d805904aa 0x10e31a86570b5e) (w 0xfc000893d184e 0x1a6c020404b801e 0xa0c7f280710166 0x16bc4e4861b0522)) (q (w 0xe12020c6350cae 0xd7c03d825f1f1e 0x286c3848bc714f2 0x17f4350881b104e) (w 0xfc02089430182 0xf145964059801e 0x9141268f69007a 0xfc32b80431392))) (q (q (w 0xc5c04888b6807b 0x286c01e89311286 0x207440d8a8b0f02 0x402c80a30d42) (w 0x179c025800f007e 0xd5c02088d68087 0xf446b404b807e 0x10c1ab804b0146)) (q (w 0x168c007803f0002 0x914059403d801e 0xce2021c55903ce 0x3f9415e807520a6) (w 0x18c31a80430022 0xdb409e40118082 0xf4078800f007e 0x4601e800f0022)))) (q (q (q (w 0xd5c00881950135 0x3c4053803f027a 0x460078001007a 0xb201ec8810a51) (w 0xfe2af86ef0036 0x1062af8b7f1201 0xcd4020849d007d 0x4350881b1436)) (q (w 0xfe008800f0bfa 0x10648b889f184d 0xddc03d8469022d 0x28f43da86cb005a) (w 0xb62af849d066a 0x164c1c687ab0a1d 0x130c28e8d390d86 0x1e1c5e18019098a))) (q (q (w 0x210441f8845165e 0x662af849d005a 0x117420d89ab0919 0xfd43c3851d071a) (w 0x122c015883f087e 0x157c00c83570036 0x17f40008041093a 0xfc16f8011001e)) (q (w 0x642d1800e8033 0xdc3ee80968033 0x1274078855f067a 0x440008019014e) (w 0x36439987ac8057 0xebc057845d0836 0x326469c851d16ea 0x1e1c5e184c50986))))) (q (q (q (q (w 0x20fc422822d165e 0x4f400d848b1082 0xa7c00785fd0056 0x29c24e80f10abe) (w 0x3e00880010032 0x29c04d855f0155 0x44007801901e2 0xd9c081400f8002)) (q (w 0x2582008c00f0002 0x17d42f38917060e 0x235a00cc001001e 0x1b9c2f9893b0042) (w 0xb841bf401b801e 0xb5c397825f01b2 0x109c273862b0092 0x4e408782f5082a))) (q (q (w 0xe1c14d8285075e 0x130c262851f0a3a 0x16943848081148a 0x209c51187870f3a) (w 0xae2d0881d1036 0xbf411d8307120d 0x1a842f382cf02a2 0x46c00d802b1626)) (q (w 0x1c9c3d18559053e 0x295c00086c7000e 0x4400c800f0dce 0x25540108fbc8023) (w 0x3c37380110be6 0x44001800e8023 0xd8437380208023 0x440078307027e)))) (q (q (q (w 0x19943c785de8037 0xbf413284950d0e 0x1b9c3d18a5702a2 0xb94007811b0002) (w 0x6c03189cd01fa 0x405380dd03ce 0x6c03183390022 0x1c00740118022)) (q (w 0x2540ee40118022 0x1e0c40087b900fa 0x127409b819b0e4a 0x845ea401b8526) (w 0x8600786e7060e 0x250c5b583290241 0x1e7414982972026 0x1e8c5ef80270ab2))) (q (q (w 0x291424e8003000e 0xe4511811b012a 0x1bfc40e800f0022 0x28c01086a11036) (w 0x3a00cc0190022 0xdec0f840218046 0x46c0008007004e 0x8403180110072)) (q (w 0x640078003023e 0x6c13381c48047 0x4f407f8293062e 0x2de42b680b91b8e) (w 0x1c06e81e7004e 0x127409b80110072 0x3401080630b3e 0x1b0c3e38003023e))))))))) (q (q (q (q (q (q (q (w 0x3c08d80230fbe 0x600c8001014e 0xde41718129002d 0x3e2568168800f) (w 0x17dc031878501f9 0x403f40118bd6 0x6e2f988fe8033 0x8617382570061)) (q (w 0x3d62011c00103fd 0x26c409840278002 0xa4c023402b8246 0x24c04d402d8002) (w 0xdcc042892c8063 0x24dc49c8b53008a 0x243201bc0010072 0x220c01181e5009a))) (q (q (w 0x2a2c511803707de 0x1a844128a83103a 0xde01b8d770002 0x401b81eb1255) (w 0x2abc00c40378146 0x3834350881d149a 0x37201bc0a3006e 0x3c408a81e700aa)) (q (w 0x222403c403f8002 0x29c5578833165e 0x401b81150136 0x10658988fa806f) (w 0x227c020805d1039 0x449b85f51222 0x17040ad89188083 0x2f542dd86a110b6)))) (q (q (q (w 0x8c02286310bea 0x20cc53e8cfc8087 0x10c01185f50d5e 0xf1431640438082) (w 0xd440ec85d5059a 0x15bc4268dcb0c8a 0x11e37f8a1b0946 0x2f0440285591525)) (q (w 0x11c4b985f312b2 0xdc35080011036 0x345c30d40478086 0x1a1c24388e68093) (w 0x1abc39a86250cae 0x20945268bc30232 0x1a840008047103a 0x45a98992808f))) (q (q (w 0x11c4c9889f008a 0x3a8a021c0010086 0x75c1b540478c7a 0x2f041ee8a130076) (w 0x195c10b403b8f0a 0x12e31280450b5e 0x408c802316a6 0x20945e18124809b)) (q (w 0x401d8ed71592 0x1567138e168077 0x9c41b2816b02f5 0x1fa02cc12901f6) (w 0x10c02080370076 0x5a01dc001009a 0x16444b831900a2 0x124343404383b2))))) (q (q (q (q (w 0x1046bb803a8093 0x206c81081ae8077 0x19ec4b984a30d42 0x3e8c01185f312b2) (w 0x46c01b865f0006 0xe6000803b0072 0x10639880030e69 0x53a01cc0390076)) (q (w 0x261201dc2db0c6e 0x24c451880011b42 0xd3201cc0390bce 0x44ac404d8002) (w 0x166000811480a3 0x19c202ec0010231 0x404e40618002 0x6000801280d3))) (q (q (w 0x70a009c4a305f1 0x1ae1998ffb1892 0x20e4243870907cd 0x191409d806b04e6) (w 0x1b2c02d817f05ae 0x18941f0878b2086 0x1e2037c6310c66 0x34241ab879314e2)) (q (w 0x16bc024407180b2 0x7dc02340498cae 0x2ac42ea827b1a56 0x1b3c36583510c8a) (w 0x1ce44f8216808f 0x1ee312800d0b5e 0x98c03a819f1aa5 0xac17182070596)))) (q (q (q (w 0x1bc2ac855f0076 0x12b402c8137001a 0xb02037c071027a 0x1e40c3806500be) (w 0x6643da805b0eca 0x1c2441b8bc307c2 0x26c02c89a51072 0xd4470e868880b7)) (q (w 0x26c403a8d53051e 0xec01582e30596 0x4fc02d85590abe 0x26c038813d095a) (w 0x6d40d6821080b7 0x1b6c16b85cb0ebe 0x36c44f989f106b2 0x16c08f800b0456))) (q (q (w 0x1bc4d288330fda 0x66404d84c100e2 0x17ac2f4859f00b2 0x16e1f080630f16) (w 0x1412b82630079 0xc3403a8153000e 0xec01580611aa6 0x49c004800581c2)) (q (w 0xd44322800b1406 0x22dc36786cb027a 0x4dc260805b03ce 0x17ac09f80590136) (w 0xa5c4ef400780c6 0x1cbc15282ad00ca 0x1ac0e385c50ece 0xccc7fd8c490d62)))))) (q (q (q (q (q (w 0x211c3bb8a4d0e12 0x17ac0038841107e 0x26c09b84c100c6 0x122003c0590332) (w 0x26312800d0b82 0x16bc43e801102bd 0x3acc07e403d8b9a 0x11c09f85f70022)) (q (w 0x17dc021813e8023 0x15642af8bc101fa 0x1c409e803d0022 0x46078805d0136) (w 0x327c69180130009 0xd442e685fd0b5e 0x1636586450d9e 0x2f8c16683ef00a9))) (q (q (w 0x7642ea827b0bf6 0x34b2009c5cd03ca 0x18244fe838b1042 0x1a5c14a8297003e) (w 0x17dc2e582a516da 0x1cdc009813f0366 0x9bc3cf87f90ebe 0x70432683b705ae)) (q (w 0x200c3848005023e 0x20e43f6877714ea 0x26944198835105a 0x4f41a8864500f6) (w 0x22dc36787b50d96 0xf8400881e701ba 0x66404d81370982 0x3c402e800700b2)))) (q (q (q (w 0x26c3a580370072 0x192002c03900b2 0xc7c3b487290066 0x6cc0da81ad0cb6) (w 0x1c240cc8c1d0e1a 0x37cc41c84ab0952 0x340e0802d0e6a 0x4dc01b84c10006)) (q (w 0x164002811b0136 0xb6c03a40058072 0xb2c03a40078596 0x4e01f80a68023) (w 0xc200fc3650049 0x132002c0050146 0x3e41878099028e 0x1a742c685d30576))) (q (q (w 0x1417284ad1136 0x261c6908906804b 0xb601388d70bce 0x179c4a1831d105d) (w 0x9c0168003008a 0xc67598784805b 0x3cb42d7865700e5 0x207452686af0c4a)) (q (w 0x10402e802d0d42 0x76417283268067 0xb40118037800a 0x6601980190066) (w 0x62016c2431391 0x8a40024033815a 0xcc00c8fd70073 0x5d471289a6807b))))) (q (q (q (q (w 0xdc7528aa113ae 0xcc7eb803f800a 0xb1a019c03d0032 0x1e3c0458e9b0646) (w 0xf600281a90f9e 0xcc7eb86b50159 0x6407b80050032 0x140dc81ec8033)) (q (w 0x10e1b989188067 0x12022c2e50009 0x38c0024047856a 0x13619d80048093) (w 0x1202ac2b70009 0x3ee4002405ba016 0x18611b800480bf 0x12032d0530009))) (q (q (w 0x174c002406b8bc2 0x1c615f800480df 0x12039c2bb0009 0x3c002406d80da) (w 0x3e121869c800b 0x1840038243011d 0x1241658154800f 0xac0268075061a)) (q (w 0x90c00c805f0076 0xb1c037818280bf 0x1a7401485b500e6 0xa625680450066) (w 0x1d41dd88c30a51 0x84024807118a2 0xcc032804700e6 0x1b2010c243008a)))) (q (q (q (w 0xac02683110e02 0x1a015c2430076 0x1476985b10256 0xaa002c4ad001e) (w 0xd2003c01900be 0x3b4c03585b10256 0x62015c2430d3a 0x179c04140338052)) (q (w 0x1e5fa80070066 0x1e00380ad0e75 0x2e740b68575002d 0x189400c8045003e) (w 0x1a8440e8a4d0d5e 0x9c5fa8e3100ba 0x170c5a34019815a 0x1cd4357801918d6))) (q (q (w 0x29345118007184e 0x2b401386a1103a 0x1e01380ad0082 0x20cc53e8b130035) (w 0x227c00340198e6a 0x6401b80068037 0x17d402140198036 0x17b45ea80070b82)) (q (w 0x3f5c39d401b8032 0x6e00d8019004f 0x6400d8003004d 0x17cc01b80508033) (w 0x1e00380190046 0x1c09b401980b2 0x47c005870a8037 0x8e003801901e2))))))) (q (q (q (q (q (w 0x16641c184870339 0x211c3128bc30e12 0x79c5558dfb108a 0x1e40c3802501ba) (w 0x3c402e8357063a 0x960038019027a 0x3c4006800b1c0d 0xce2013c0070032)) (q (w 0x9c0318001004a 0xb9a012c007027a 0x55a013c34b092e 0xce00380631d56) (w 0x166c302843908c5 0xd643ef883f1006 0x2ae43a188350ad6 0x2c39a80230bd2))) (q (q (w 0xcc000811f001a 0x7c5ce801706d6 0x18c2cf80f1008a 0x640128079030e) (w 0xa40004017800e 0x3c400b855f0046 0x1c0548007004a 0xec0268020802f)) (q (w 0x8c01d80110486 0x90c0f3804500b6 0xce40038025002e 0x2008c00700c6) (w 0x167c00a401f800e 0x1c06e80a70936 0x7c08f800d0016 0x18c07880170022)))) (q (q (q (w 0x743ee400b800e 0x6c31983ab0276 0x118c0b040118032 0x1f7c41f8dd10ace) (w 0x31400887430f8e 0x642518cf70ade 0xcbc02b8de88023 0x410c0338aa9108a)) (q (w 0x34c00883590ca6 0x15bc25180c519ee 0x1c00c801b01ba 0x2c031800701e2) (w 0xf2005c007002e 0x18c0ab80450a0e 0x18c19c80070016 0x192c0294011800e))) (q (q (w 0x105c2d2810f0222 0x3a42518a950dd6 0x4f400880dd03ce 0x20b43b885a700d2) (w 0x1abc41a880308ce 0x3408d8063023e 0x6c003800b0006 0x192c13440118032)) (q (w 0x1b0c23081dd0f62 0x1e40c386491932 0x2f0c4198b2f0b4e 0x20d44018467106e) (w 0x46c24e811f0d5e 0x18c00880a70bd2 0x6c0058003001a 0x1a409e80070032))))) (q (q (q (q (w 0x2e003800b0006 0xfa008c00700ed 0x38ea00ac00b0072 0x4fc02e82dd0096) (w 0x3c403c800b002a 0x560038019027a 0x14357855f1a19 0x3c400580310012)) (q (w 0x1e400a818700ba 0x1d2002c0070032 0xb6c165812b00c2 0x3b4c015806b0b62) (w 0x26121802d001e 0x1f74197801d0275 0x128c0088bb5018a 0x3740f380d30012))) (q (q (w 0x1e40058187000a 0x6400d801501e2 0x2e5c0054005800e 0x2f0c0084009800a) (w 0x4f43de800f906e 0x14004800300d2 0x4a001c0070032 0x3c406e81e71d0e)) (q (w 0xdc0054005800e 0x206401384088013 0x15641ee8009009e 0x61c2cd848716ea) (w 0x2f0c002824500f2 0x1cd44168a1b106e 0x2c001811b0002 0x152004c019000e)))) (q (q (q (w 0x32408381a7059e 0x6ac58b83f70b96 0x724075800901fa 0x61c5ba859b0ab2) (w 0x2f0c002824500f2 0x1fb4597873f1436 0x1cd4419882d106e 0x2c000800d0382)) (q (w 0x1c08d8003014e 0x400640058032 0x2ea000c0070006 0x2bf401784b90ab2) (w 0x1400183dd00f2 0x1aba004c0070016 0x40048019001e 0x1abc38f8b6a8013))) (q (w 0x3f40038019014e 0xc00280010012 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456391 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1002 u116 116),Z1832,Z2710⟩,⟨⟨(R u7 Z296 7),Z3934,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1164,(R u71 Z2003 71),(R u120 Z2895 120)⟩,⟨⟨Z533,(R Z4021 u76 76),Z533,Z533⟩,(R Z1453 u61 61),(R Z2219 u123 123),Z3331⟩,⟨⟨(R u32 Z751 32),Z4153,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 Z1610 32) u64 64),Z2422,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,Z1883,(R Z2751 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3955,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1275,(R u57 Z2074 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z613,Z4045,Z613,Z613⟩,Z1487,(R (R Z2300 u46 46) u61 61),Z3385⟩,⟨(R u65 Z834 65),(R u65 Z1682 65),(R u57 (R u50 Z2493 50) 57),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,(R u6 Z1921 6),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z405 65),Z3977,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1356 91),Z2117,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4081,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,Z2360,Z3436⟩,⟨(R Z895 u114 114),(R Z1743 u114 114),(R u50 Z2551 50),Z3713⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3908,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1124 7),(R u7 Z1967 7),(R u120 Z2838 120)⟩,⟨⟨Z457,Z3997,Z457,Z457⟩,(R u32 Z1394 32),(R Z2169 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4117,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1560 u27 27),(R u48 Z2386 48),Z3524⟩,⟨(R u91 Z942 91),Z1784,(R (R Z2644 u116 116) u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1008,(R Z1848 u116 116),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1186 u56 56),(R u48 Z2016 48),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z553 u44 44),(R Z4027 u76 76),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1468,Z2252,Z3339⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z4159,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,Z1640,(R Z2429 u112 112),Z3598⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3866,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),Z1890,(R u50 Z2759 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3959,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1293 u58 58),(R u57 Z2081 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,(R u32 Z1492 32),Z2304,Z3412⟩,⟨Z847,Z1693,(R u57 Z2502 57),Z3665⟩⟩,⟨⟨⟨Z161,Z3895,Z161,Z161⟩,(R u70 Z1093 70),(R u70 Z1940 70),Z2818⟩,⟨⟨Z421,Z3981,Z421,Z421⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2142 u46 46) u58 58),Z3231⟩,⟨⟨(R u70 Z668 70),Z4088,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1529 u96 96),Z2365,Z3443⟩,⟨Z911,Z1751,(R u50 Z2560 50),Z3719⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3916,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),(R u7 Z1974 7),Z2843⟩,⟨⟨(R Z473 u76 76),Z4005,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u91 Z1410 91),(R (R Z2193 u44 44) u59 59),(R u120 Z3295 120)⟩,⟨⟨(R u7 Z706 7),Z4122,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,(R u48 Z2390 48),Z3547⟩,⟨Z972,Z1795,(R u52 (R u50 Z2650 50) 52),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),Z1852,Z2733⟩,⟨⟨(R u71 Z310 71),(R Z3943 u76 76),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1210 u96 96),(R u120 Z2040 120),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2272 u76 76) u112 112),Z3372⟩,⟨⟨(R u1 Z804 1),Z4166,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1656 1),(R Z2433 u112 112),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3875,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1060 6),(R Z1901 u69 69),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z376 1),Z3967,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1312,(R u121 Z2098 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z630 u69 69),Z4057,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1497 32),Z2311,Z3418⟩,⟨(R u50 Z858 50),Z1704,(R u121 Z2528 121),Z3689⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3900,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2823⟩,⟨⟨Z433,Z3987,Z433,Z433⟩,(R u32 Z1386 32),Z2150,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4104,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R Z2377 u112 112),Z3458⟩,⟨(R u91 Z926 91),Z1768,Z2606,Z3733⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3920,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u71 Z1988 71),Z2849⟩,⟨⟨(R Z495 u27 27),Z4011,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1431,Z2198,Z3318⟩,⟨⟨(R u71 Z726 71),Z4129,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1584 u96 96),Z2395,Z3559⟩,⟨Z983,Z1800,(R u52 Z2657 52),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R Z1874 u5 5),Z2745⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z607,Z4038,Z607,Z607⟩,(R u32 Z1483 32),Z2289,Z3378⟩,⟨(R u65 Z821 65),(R u65 Z1675 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),(R u6 Z1909 6),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z385 1),Z3973,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1320 u89 89) u122 122),(R u121 Z2106 121),Z3198⟩,⟨⟨(R u6 Z638 6),Z4062,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1512,(R Z2325 u125 125),Z3427⟩,⟨Z873,Z1721,(R Z2537 u114 114),Z3707⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3904 u76 76),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1110,Z1952,(R u120 Z2834 120)⟩,⟨⟨Z442,Z3993,Z442,Z442⟩,Z1390,(R Z2164 u122 122),Z3247⟩,⟨⟨(R u7 Z688 7),Z4111,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1543 32),Z2382,Z3508⟩,⟨(R u91 Z933 91),Z1777,Z2639,Z3741⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3928,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u71 Z1997 71),(R u120 Z2888 120)⟩,⟨⟨(R u91 Z516 91),(R Z4015 u76 76),(R u91 Z516 91),(R u91 Z516 91)⟩,Z1445,Z2205,Z3323⟩,⟨⟨(R u71 Z732 71),Z4135,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1599 32),Z2401,Z3568⟩,⟨Z998,Z1826,(R u52 Z2667 52),Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1003 u116 116),Z1834,Z2713⟩,⟨⟨(R u7 Z297 7),Z3935,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1165 32),(R u71 Z2004 71),(R u120 Z2899 120)⟩,⟨⟨(R Z550 u44 44),(R Z4022 u76 76),(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1454 u61 61),(R Z2220 u123 123),Z3333⟩,⟨⟨(R u48 Z752 48),Z4155,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R u32 Z1611 32) u64 64),Z2424,Z3593⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,Z1884,(R Z2752 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3956,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1277,(R u57 Z2076 57),Z3097⟩,⟨⟨Z616,Z4046,Z616,Z616⟩,Z1488,(R (R Z2301 u46 46) u61 61),Z3386⟩,⟨(R u65 Z837 65),(R u65 Z1684 65),(R u57 (R u50 Z2496 50) 57),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),(R u6 Z1924 6),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z409 65),Z3978,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u91 Z1365 91),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4084,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1525,Z2361,Z3437⟩,⟨(R Z896 u114 114),(R Z1744 u114 114),(R u52 (R u50 Z2553 50) 52),Z3715⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3911,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1126 7),(R u7 Z1968 7),(R u120 Z2839 120)⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,Z1395,Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4118,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1571 91),(R u48 Z2387 48),Z3531⟩,⟨Z947,Z1786,(R (R Z2645 u116 116) u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1013,(R Z1849 u116 116),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3939,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u120 Z1193 120),(R u48 Z2022 48),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z580,(R Z4029 u76 76),Z580,Z580⟩,(R (R Z1476 u89 89) u125 125),Z2257,Z3341⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z4160,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R u1 Z1644 1),(R Z2430 u112 112),Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3868,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1054 u69 69),Z1892,(R u50 Z2760 50)⟩,⟨⟨Z368,Z3960,Z368,Z368⟩,(R Z1294 u58 58),(R u57 Z2083 57),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z625,Z4052,Z625,Z625⟩,(R u32 Z1493 32),Z2306,Z3413⟩,⟨(R u50 Z852 50),Z1695,(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨Z163,Z3896,Z163,Z163⟩,(R u70 Z1095 70),(R u70 Z1941 70),Z2819⟩,⟨⟨Z424,Z3982,Z424,Z424⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1530 u96 96),Z2372,Z3445⟩,⟨(R Z919 u27 27),Z1754,(R (R u50 Z2566 50) u58 58),Z3721⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3917,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2845⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,Z1416,(R (R Z2194 u44 44) u59 59),(R u120 Z3301 120)⟩,⟨⟨(R u71 Z717 71),Z4123,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,(R u48 Z2392 48),Z3548⟩,⟨Z978,Z1796,(R u52 (R u50 Z2651 50) 52),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1027 u5 5),Z1860,Z2738⟩,⟨⟨(R u71 Z311 71),(R Z3944 u76 76),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),(R u120 Z2043 120),(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),Z4034,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2274 u76 76) u112 112),Z3373⟩,⟨⟨(R u1 Z809 1),Z4167,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1659 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3876,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),(R Z1903 u69 69),(R u50 Z2771 50)⟩,⟨⟨(R u1 Z377 1),Z3968,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1317 u89 89) u122 122),(R u121 Z2100 121),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4058,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1499,Z2313,Z3420⟩,⟨(R u50 Z860 50),(R u50 Z1707 50),(R u121 Z2529 121),Z3690⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3901,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2824⟩,⟨⟨Z434,Z3988,Z434,Z434⟩,(R u32 Z1387 32),Z2156,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4107,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1536 32),(R Z2378 u112 112),Z3477⟩,⟨Z928,Z1769,(R Z2620 u59 59),Z3735⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3921,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z2850⟩,⟨⟨(R Z500 u27 27),Z4012,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1433,Z2200,Z3319⟩,⟨⟨(R u71 Z727 71),Z4130,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1588 32),Z2396,Z3563⟩,⟨Z988,(R u52 Z1805 52),(R u52 (R u50 Z2661 50) 52),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R Z1875 u5 5),(R Z2747 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3948,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1235 57),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨Z609,Z4039,Z609,Z609⟩,(R u32 Z1484 32),Z2294,Z3380⟩,⟨(R u65 Z824 65),(R u65 Z1676 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1912 6),Z2787⟩,⟨⟨(R u65 Z396 65),Z3974,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z3199⟩,⟨⟨(R u6 Z641 6),Z4078,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1513,(R Z2326 u125 125),Z3432⟩,⟨Z876,Z1724,(R u52 (R u50 Z2542 50) 52),Z3708⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3905,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1113 7),Z1958,(R u120 Z2835 120)⟩,⟨⟨Z443,Z3994,Z443,Z443⟩,Z1391,(R Z2166 u122 122),Z3257⟩,⟨⟨(R u7 Z691 7),Z4112,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1544 32),(R u48 Z2383 48),Z3512⟩,⟨(R u91 Z935 91),Z1778,(R (R Z2641 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3929,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u71 Z1999 71),(R u120 Z2889 120)⟩,⟨⟨(R u91 Z519 91),(R Z4016 u76 76),(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1450 u61 61),Z2209,Z3325⟩,⟨⟨Z735,Z4137,Z735,Z735⟩,(R u32 Z1601 32),Z2419,Z3569⟩,⟨(R Z999 u116 116),Z1827,(R (R u52 Z2672 52) u56 56),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3809,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1004,Z1836,(R Z2721 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1168 32),Z2005,(R u120 Z2900 120)⟩,⟨⟨(R Z551 u44 44),(R Z4023 u76 76),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1456,(R Z2222 u123 123),Z3335⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4156,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R u32 Z1612 32) u64 64),Z2425,Z3595⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,Z1048,Z1886,Z2753⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3957,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1291 u58 58),(R u57 Z2078 57),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z618,Z4047,Z618,Z618⟩,Z1490,(R Z2302 u61 61),Z3388⟩,⟨(R Z840 u89 89),(R u65 Z1685 65),(R u57 (R u50 Z2497 50) 57),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2806⟩,⟨⟨(R u65 Z412 65),(R Z3979 u76 76),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4085,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,Z2362,Z3439⟩,⟨(R Z897 u114 114),Z1746,(R u52 (R u50 Z2554 50) 52),Z3716⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3912,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u7 Z1971 7),(R u120 Z2840 120)⟩,⟨⟨(R Z468 u76 76),Z4003,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u91 Z1403 91),(R (R Z2191 u44 44) u59 59),Z3291⟩,⟨⟨(R u7 Z701 7),Z4120,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1572 91),(R u48 Z2388 48),Z3545⟩,⟨Z951,Z1789,(R Z2646 u123 123),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,(R Z1850 u116 116),Z2729⟩,⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u120 Z1196 120),(R Z2034 u56 56),(R u120 Z2909 120)⟩,⟨⟨Z590,(R Z4030 u76 76),Z590,Z590⟩,(R (R Z1477 u89 89) u125 125),Z2263,Z3351⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,(R u1 Z1647 1),(R Z2431 u112 112),Z3611⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3873,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1055 u69 69),Z1895,Z2761⟩,⟨⟨(R u1 Z370 1),Z3961,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1295 u58 58),(R u121 Z2093 121),Z3158⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1494 32),Z2307,Z3415⟩,⟨(R u50 Z854 50),Z1698,(R u57 Z2505 57),Z3670⟩⟩,⟨⟨⟨Z164,Z3897,Z164,Z164⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2820⟩,⟨⟨Z425,Z3983,Z425,Z425⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2145,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4102,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1531 u96 96),Z2374,Z3446⟩,⟨(R Z924 u27 27),Z1760,Z2594,Z3722⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3918,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2846⟩,⟨⟨Z478,Z4009,Z478,Z478⟩,(R (R Z1427 u76 76) u96 96),(R (R Z2195 u44 44) u59 59),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z720 71),Z4126,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1578 91),Z2393,Z3550⟩,⟨Z980,Z1798,(R u52 Z2655 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z1866,Z2739⟩,⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),Z4036,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1481,(R (R Z2275 u76 76) u112 112),Z3375⟩,⟨(R u1 Z811 1),(R u65 Z1670 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3877,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),(R Z1904 u69 69),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z379 1),Z3969,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),(R u121 Z2102 121),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z633,Z4060,Z633,Z633⟩,Z1500,Z2317,Z3424⟩,⟨(R u50 Z863 50),(R u50 Z1710 50),(R u121 Z2531 121),Z3692⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3902,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R u70 Z1950 70),(R Z2829 u56 56)⟩,⟨⟨Z437,Z3991,Z437,Z437⟩,(R u32 Z1388 32),Z2158,Z3245⟩,⟨⟨Z682,Z4108,Z682,Z682⟩,(R u32 Z1537 32),(R Z2379 u112 112),Z3501⟩,⟨(R u91 Z929 91),Z1774,Z2632,Z3737⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u71 Z1993 71),Z2858⟩,⟨⟨(R u91 Z512 91),Z4013,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1434,Z2201,Z3320⟩,⟨⟨(R u71 Z729 71),Z4131,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1590 32),Z2398,Z3564⟩,⟨Z989,(R u52 Z1811 52),(R u52 (R u50 Z2662 50) 52),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z1880,(R Z2748 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3951,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1237 u27 27),(R u57 Z2070 57),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z610,Z4042,Z610,Z610⟩,(R u32 Z1485 32),(R (R Z2297 u46 46) u61 61),Z3382⟩,⟨(R u65 Z828 65),(R u65 Z1679 65),Z2488,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1915 6),Z2788⟩,⟨⟨(R u65 Z399 65),Z3975,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1353 91),(R u121 Z2109 121),Z3200⟩,⟨⟨(R u6 Z644 6),Z4079,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1514,(R Z2327 u125 125),Z3433⟩,⟨Z882,Z1730,(R u52 (R u50 Z2545 50) 52),Z3710⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3906,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),(R u7 Z1962 7),(R u120 Z2836 120)⟩,⟨⟨Z453,Z3995,Z453,Z453⟩,(R u32 Z1392 32),(R Z2167 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4113,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,(R u48 Z2384 48),Z3517⟩,⟨Z937,Z1780,(R (R Z2642 u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3930,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1158,(R u71 Z2000 71),(R u120 Z2893 120)⟩,⟨⟨(R Z522 u76 76),(R Z4018 u76 76),(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1451 u61 61),Z2214,Z3327⟩,⟨⟨(R u48 Z746 48),Z4138,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1608 32),Z2420,Z3570⟩,⟨(R Z1000 u116 116),Z1829,Z2700,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3820,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1006,(R Z1846 u116 116),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1174 32),Z2011,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z552 u44 44),(R Z4026 u76 76),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1457,Z2251,Z3337⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4157,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R u32 Z1613 32) u64 64),Z2427,Z3596⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3864,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),Z1889,(R u50 Z2758 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3958,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1292 u58 58),(R u57 Z2080 57),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,Z1491,Z2303,Z3390⟩,⟨Z845,Z1687,(R u57 Z2499 57),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1938 70),Z2817⟩,⟨⟨(R Z417 u89 89),(R Z3980 u76 76),(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2141 u44 44) u58 58),Z3211⟩,⟨⟨(R u70 Z667 70),Z4087,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1528 u96 96),Z2363,Z3441⟩,⟨Z898,Z1748,(R u52 (R u50 Z2557 50) 52),Z3718⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3915,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u7 Z1973 7),(R u120 Z2841 120)⟩,⟨⟨(R Z469 u76 76),Z4004,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u91 Z1405 91),(R Z2192 u44 44),(R u120 Z3292 120)⟩,⟨⟨(R u7 Z703 7),Z4121,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1573 91),(R u48 Z2389 48),Z3546⟩,⟨Z963,Z1794,(R u52 (R u50 Z2649 50) 52),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R Z1851 u116 116),Z2732⟩,⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1202 120),Z2038,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z596,(R Z4031 u76 76),Z596,Z596⟩,(R Z1478 u125 125),(R (R Z2271 u76 76) u112 112),Z3352⟩,⟨⟨(R u1 Z798 1),Z4165,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1653 1),(R Z2432 u112 112),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3874,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1057,(R Z1900 u69 69),Z2762⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1307,(R u121 Z2096 121),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1496 32),Z2309,Z3417⟩,⟨Z856,(R u50 Z1701 50),(R u121 Z2525 121),Z3682⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3899,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2821⟩,⟨⟨Z431,Z3984,Z431,Z431⟩,Z1375,Z2147,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4103,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1533 u96 96),(R Z2376 u112 112),Z3452⟩,⟨Z925,Z1763,(R u52 Z2600 52),Z3724⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3919,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),Z1979,Z2847⟩,⟨⟨Z481,Z4010,Z481,Z481⟩,Z1428,(R Z2196 u59 59),Z3317⟩,⟨⟨(R u71 Z723 71),Z4127,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1579 91),Z2394,Z3557⟩,⟨Z982,Z1799,(R u52 Z2656 52),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z1869,Z2742⟩,⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),(R Z2059 u112 112),(R u57 Z2928 57)⟩,⟨⟨(R Z606 u5 5),Z4037,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u32 Z1482 32),Z2276,Z3376⟩,⟨Z814,(R u65 Z1673 65),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3617⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,(R u6 Z1069 6),Z1905,(R u120 Z2782 120)⟩,⟨⟨(R u1 Z382 1),Z3970,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1319 u89 89) u122 122),(R u121 Z2104 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4061,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1506,(R Z2323 u125 125),Z3425⟩,⟨Z872,Z1715,(R u121 Z2532 121),Z3696⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3903 u76 76),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R u70 Z1951 70),(R u120 Z2833 120)⟩,⟨⟨Z440,Z3992,Z440,Z440⟩,Z1389,Z2161,Z3246⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,(R u32 Z1538 32),(R Z2381 u112 112),Z3505⟩,⟨Z931,Z1775,Z2633,Z3739⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3927,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u71 Z1994 71),(R u120 Z2887 120)⟩,⟨⟨Z513,Z4014,Z513,Z513⟩,Z1440,Z2203,Z3321⟩,⟨⟨(R u71 Z730 71),Z4134,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1593 32),Z2399,Z3566⟩,⟨Z994,(R u52 Z1818 52),(R u52 (R u50 Z2663 50) 52),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z1881,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3952,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R u57 Z2072 57),Z3052⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,Z1486,(R (R Z2299 u46 46) u61 61),Z3384⟩,⟨(R u65 Z830 65),(R u65 Z1681 65),(R u57 (R u50 Z2490 50) 57),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),(R u6 Z1918 6),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z403 65),Z3976,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1354 91),Z2112,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4080,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1516,(R Z2328 u125 125),Z3434⟩,⟨(R Z894 u114 114),(R Z1742 u114 114),(R u50 Z2547 50),Z3712⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3907,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R u7 Z1965 7),(R u120 Z2837 120)⟩,⟨⟨Z454,Z3996,Z454,Z454⟩,(R u32 Z1393 32),(R Z2168 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4114,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,(R u48 Z2385 48),Z3519⟩,⟨(R u91 Z939 91),Z1783,(R Z2643 u116 116),Z3759⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3933,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1163,(R u71 Z2002 71),(R u120 Z2894 120)⟩,⟨⟨Z528,(R Z4020 u76 76),Z528,Z528⟩,(R Z1452 u61 61),(R Z2217 u123 123),Z3328⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4139,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R u32 Z1609 32) u64 64),Z2421,Z3589⟩,⟨(R Z1001 u116 116),Z1830,Z2703,Z3803⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
