import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033475168) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 15906480325) (lf 1657386792662171728)) (node (node (lf 1695919) (lf 119856968712216) (lf 1695919) (lf 1695919)) (lf 11216124826914795126800) (lf 16711950553) (lf 17249067249)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 9445746397716005191840) (lf 3227943)) (node (lf 1335331) (lf 13624713411) (lf 8389501035) (lf 3490145))) (node (node (node (lf 303109) (lf 12080021511) (lf 303109) (lf 303109)) (lf 129204227498147) (lf 16040730831) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 16644374568) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 123709890977997) (lf 3260675)) (node (lf 120409073901723) (lf 68723570860085) (lf 195720318304292) (lf 3424565)) (node (lf 29140078370853) (lf 1892551) (lf 1135039063399416012) (lf 3457387))) (node (node (node (lf 9740061023700435124228) (lf 2031751) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 90673421238059478307651620) (lf 132506252353743) (lf 141303956185273)) (node (node (lf 810733704834072708) (lf 126456051843126) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437260579116744491030) (lf 69825364451359) (lf 3260685)) (node (lf 14832345243) (lf 16980091061) (lf 130857387475110) (lf 3162431)) (node (lf 56628003282983) (lf 1044953874094915720) (lf 61030076833871) (lf 3449251))) (node (node (node (lf 1679517) (lf 15435874321) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 22817570836) (lf 69826438225983)) (node (node (lf 12282224791) (lf 128657491050586) (lf 12282224791) (lf 12282224791)) (lf 101717107875993) (lf 17114587295) (lf 3490073)) (node (lf 10805829783) (lf 17248526497) (lf 61030076801067) (lf 3342673)) (node (lf 127005875364007) (lf 1053955576194228418) (lf 140203773485287) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 15704563818) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 5436465227) (lf 1657386792527724592)) (node (node (lf 401425) (lf 131951596797976) (lf 401425) (lf 401425)) (lf 16174686383) (lf 1794139) (lf 17249050865)) (node (node (lf 50029725442067) (lf 16644964464) (lf 50029725442067) (lf 50029725442067)) (lf 11584834534455803985946) (lf 843875) (lf 3457321)) (node (lf 6644080675) (lf 5167947843) (lf 7584194637) (lf 3424613))) (node (node (node (lf 1351813) (lf 12482723847) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 14966972615) (lf 811059)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 11363464596172608782372) (lf 139103053766813) (lf 3416479)) (node (lf 981886983818403986) (lf 68723570810909) (lf 1892455) (lf 3359031)) (node (lf 88253503491431971867082756) (lf 15637995717) (lf 1135039063399170220) (lf 3375473))) (node (node (node (lf 368657) (lf 17046757502) (lf 368657) (lf 368657)) (lf 15906218155) (lf 16175079633) (lf 25502392428)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 123710025195679) (lf 3211535)) (node (lf 14832607389) (lf 34638576148527) (lf 16712016103) (lf 3547567)) (node (lf 56628540203047) (lf 58829979623499) (lf 69826438291535) (lf 3391869))) (node (node (node (lf 385041) (lf 16107044881) (lf 385041) (lf 385041)) (lf 7449600047) (lf 14966907031) (lf 1720444884026638398)) (node (node (lf 31338296188949) (lf 139652607492186) (lf 31338296188949) (lf 31338296188949)) (lf 12416622745) (lf 1585320401457250336) (lf 3244315)) (node (lf 14966579351) (lf 140750106329248) (lf 131407546245323) (lf 3473749)) (node (lf 1384489) (lf 7315497035) (lf 140203773485231) (lf 1187973)))) (node (node (node (node (lf 1597575) (lf 2031749) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 5302214727) (lf 132507192074417)) (node (node (lf 1450129) (lf 98967321215016) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 122610379350219) (lf 17249018081)) (node (node (lf 10404224882845128286226) (lf 17047683198) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12617998506) (lf 7181492323) (lf 3260715)) (node (lf 11208532131) (lf 112163408068740) (lf 8389500973) (lf 3359079))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 1417261) (lf 1712209) (lf 2039989)) (node (node (lf 29139004497941) (lf 128654940913716) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608667668) (lf 1135028616763637916) (lf 3547567)) (node (lf 4093878299) (lf 12685107357) (lf 1612349146650951718) (lf 3522871)) (node (lf 774711505958748292) (lf 14027382921) (lf 62129856929871) (lf 3482023))) (node (node (node (lf 630829) (lf 11275477032) (lf 630829) (lf 630829)) (lf 15906218149) (lf 679955) (lf 208915598770236)) (node (node (lf 87421443301523) (lf 126456320278586) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 140202833862863) (lf 3326223)) (node (lf 6375612447) (lf 69823216705567) (lf 136905372803241) (lf 3342663)) (node (lf 100616656707747) (lf 12175328513094859710530) (lf 140203907735787) (lf 3506557))) (node (node (node (lf 1302673) (lf 16912449553) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 122060287819926) (lf 17181958366)) (node (node (lf 10330428900450345582600) (lf 16644833376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622809) (lf 193520556703776) (lf 3522845)) (node (lf 53328528777241) (lf 1597507) (lf 130857723322538) (lf 3391835)) (node (lf 10920724719606218145828) (lf 14027432139) (lf 9372026984762366017710) (lf 12080021509)))) (node (node (node (node (lf 873787397950718084) (lf 17046741118) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 7449862223) (lf 141303419314353)) (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 122060556427466) (lf 3187075)) (node (lf 120407060603027) (lf 12550750362) (lf 7315677253) (lf 3211569)) (node (lf 1351717) (lf 1630403) (lf 139104127639757) (lf 3539303))) (node (node (node (lf 1368199) (lf 15704580202) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 12396716465226540220432) (lf 17249018041)) (node (node (lf 83417800140907063963435012) (lf 139650057355316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339772698647) (lf 53332690034719) (lf 3227913)) (node (lf 10478020867438799962132) (lf 139100906021037) (lf 130857454854342) (lf 3440955)) (node (lf 1368103) (lf 15638143173) (lf 62129856897071) (lf 3473779))) (node (node (node (lf 1286277) (lf 12215001142) (lf 1286277) (lf 1286277)) (lf 3288719403) (lf 22817685572) (lf 16980484285)) (node (node (lf 12282175639) (lf 138550948364346) (lf 12282175639) (lf 12282175639)) (lf 12416639157) (lf 14967070879) (lf 3211543)) (node (lf 4228112407) (lf 11732696719070832476190) (lf 1925227) (lf 3293515)) (node (lf 127005875314855) (lf 129206509461699) (lf 132507192058063) (lf 3408255))) (node (node (node (lf 1433735) (lf 92369177608216) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 15101272217) (lf 17249067261)) (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399019) (lf 123709890961569) (lf 3457315)) (node (lf 10805813401) (lf 5033746499) (lf 1941613) (lf 3318163)) (node (lf 97318121824421) (lf 14027432133) (lf 9372022478413690945710) (lf 12482723845))))) (node (node (node (node (node (lf 548899) (lf 15435874309) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 927837191354318982) (lf 123155503644696) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 15101272217) (lf 17249067233)) (node (node (lf 32437673631771) (lf 16644915306) (lf 32437673631771) (lf 32437673631771)) (lf 34638576050203) (lf 9445746397716005126304) (lf 3309863)) (node (lf 2617548835) (lf 13624729795) (lf 7315742797) (lf 3514795))) (node (node (node (lf 565253) (lf 12080701492) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 13893198023) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 139103322218715) (lf 3293443)) (node (lf 120409073868947) (lf 68723570860077) (lf 195719646969892) (lf 3473717)) (node (lf 3020234789) (lf 13893165251) (lf 1135039063399415980) (lf 3539307))) (node (node (node (lf 11342651529) (lf 16912449543) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 15101206733) (lf 136904835801273)) (node (node (lf 810733705035423876) (lf 128655075131446) (lf 810733705035423876) (lf 810733705035423876)) (lf 12349530278) (lf 12913153249393756454942) (lf 3293453)) (node (lf 12684894365) (lf 16980091053) (lf 136905372803303) (lf 3277119)) (node (lf 56628540153895) (lf 1044953874766020744) (lf 61030076833839) (lf 3187075))) (node (node (node (lf 1679533) (lf 15436226662) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 14967054535) (lf 210015244632158)) (node (node (lf 6715326495144419672198) (lf 131956025983066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 1843297) (lf 3522841)) (node (lf 14966595743) (lf 17248428193) (lf 13355938164705535475786) (lf 3375445)) (node (lf 6715398561535624495238) (lf 1679437) (lf 131407411994831) (lf 1089543)))) (node (node (node (node (lf 1597573) (lf 16107044869) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 5436465223) (lf 132507192107241)) (node (node (lf 663569) (lf 16644243480) (lf 663569) (lf 663569)) (lf 11879686313) (lf 52232909905947) (lf 17249050849)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 11584825526706189451290) (lf 876643) (lf 3522857)) (node (lf 3422871587) (lf 565315) (lf 7584194605) (lf 3457381))) (node (node (node (lf 1613957) (lf 12483354682) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 16040714439) (lf 679987)) (node (node (lf 1677893651) (lf 119858847760436) (lf 1677893651) (lf 1677893651)) (lf 11363464596172608782356) (lf 139103322218701) (lf 3449251)) (node (lf 1286173) (lf 11658617006051033448476) (lf 1612349146651181126) (lf 3408183)) (node (lf 95119098552483) (lf 13356277897) (lf 1957999) (lf 3408241))) (node (node (node (lf 630801) (lf 10200743953) (lf 630801) (lf 630801)) (lf 12685025453) (lf 8855446076609906966672) (lf 208915598770236)) (node (node (lf 30238650327059) (lf 139650191573046) (lf 30238650327059) (lf 30238650327059)) (lf 12282282134) (lf 15101321423) (lf 3244303)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 136904835915945) (lf 3162439)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 647185) (lf 16107315312) (lf 647185) (lf 647185)) (lf 11879702699) (lf 14899937478) (lf 1720444884026638398)) (node (node (lf 10330320810210796666888) (lf 126458870415456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711622837) (lf 193520556818464) (lf 3277083)) (node (lf 999887088878043286) (lf 140750106263712) (lf 130307900137643) (lf 3490133)) (node (lf 26940786663461) (lf 5436448837) (lf 140203773452495) (lf 10201636888)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 6375989323) (lf 141303419347177)) (node (node (lf 1712273) (lf 100066832859176) (lf 1712273) (lf 1712273)) (lf 3691421747) (lf 122610379350171) (lf 17248952545)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12617998490) (lf 6913024035) (lf 3309867)) (node (lf 11476967587) (lf 1630279) (lf 139104396091627) (lf 3408231))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 3288703019) (lf 62128917192783) (lf 2072757)) (node (node (lf 1946361877) (lf 131953475846196) (lf 1946361877) (lf 1946361877)) (lf 12685090997) (lf 1135030266232406172) (lf 3383707)) (node (lf 2214830101) (lf 16980091067) (lf 13208364209366475784230) (lf 3178809)) (node (lf 810740302977712260) (lf 15638143175) (lf 62129856929839) (lf 3359091))) (node (node (node (lf 9887797121271134814212) (lf 12080021521) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 6107586627) (lf 17249050861)) (node (node (lf 10268893331) (lf 128655343566906) (lf 10268893331) (lf 10268893331)) (lf 31339772715033) (lf 140202833862815) (lf 3424531)) (node (lf 2080595991) (lf 69823216672815) (lf 16175145129) (lf 3195211)) (node (lf 127004935774371) (lf 120410282221763) (lf 132507192090831) (lf 3539325))) (node (node (node (lf 1433745) (lf 16912621692) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 14899789974) (lf 17114710238)) (node (node (lf 88520954929301) (lf 138553498501216) (lf 88520954929301) (lf 88520954929301)) (lf 136901614182553) (lf 123710025212065) (lf 3178785)) (node (lf 10625473221738958618640) (lf 4765294659) (lf 1071986469458493610) (lf 3440987)) (node (lf 10920688686960707141640) (lf 13758980293) (lf 8855513644349823500462) (lf 12080685108)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 14027448523) (lf 9445818464107210014928)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 122060556427418) (lf 3195139)) (node (lf 120409073885339) (lf 1548349) (lf 7315677221) (lf 3309873)) (node (lf 29139809902627) (lf 15503777987) (lf 139104127639725) (lf 3359083))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 14027448525) (lf 16712016089)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579666835947558) (lf 69825498701903) (lf 3178765)) (node (lf 10805813403) (lf 139100906021021) (lf 130857454854310) (lf 3473723)) (node (lf 30239321546787) (lf 15638143185) (lf 69826572574799) (lf 3506547))) (node (node (node (lf 1417349) (lf 12482723857) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 22817685524) (lf 139104127525053)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 12416639145) (lf 140202699612367) (lf 3227927)) (node (lf 6375596055) (lf 12685090993) (lf 61030211084363) (lf 3342667)) (node (lf 100617059360931) (lf 129207314800843) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 1695879) (lf 98966247473176) (lf 1695879) (lf 1695879)) (lf 62125695688745) (lf 2040025) (lf 141304358969585)) (node (node (lf 7969822186296669536392) (lf 16644882534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399003) (lf 123709890896033) (lf 3522851)) (node (lf 15100813469) (lf 5570617411) (lf 7584194667) (lf 3375457)) (node (lf 101716168335525) (lf 14832771277) (lf 1974385) (lf 12483338298))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436128358) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 139273) (lf 126454038577176) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 136904298930329) (lf 17249050873)) (node (node (lf 50029859676187) (lf 138554169589866) (lf 50029859676187) (lf 50029859676187)) (lf 11584834534455804051498) (lf 9445746397715736690848) (lf 3408169)) (node (lf 2885984291) (lf 111063963566275) (lf 7315742765) (lf 3375461))) (node (node (node (lf 1122437) (lf 12214255623) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 14966972619) (lf 9445818463007429755056)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 123709890977949) (lf 3326211)) (node (lf 837756402579759250) (lf 68723570860061) (lf 1603340847549022244) (lf 3506485)) (node (lf 3557105701) (lf 15503777987) (lf 1080994218401956012) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 16912539772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 16174948557) (lf 1153058409375531192)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 12349530262) (lf 15101321435) (lf 3326221)) (node (lf 14832378013) (lf 16980091037) (lf 16175145191) (lf 3309887)) (node (lf 56628003266595) (lf 1044953874766004360) (lf 69826438324303) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 15704342545) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 14967054487) (lf 210015244632126)) (node (node (lf 1253401) (lf 16644784218) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 53332689952801) (lf 3162395)) (node (lf 10671579287) (lf 103366442483872) (lf 13355938164705535475754) (lf 3391829)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 131407411994799) (lf 1106053)))) (node (node (node (node (lf 1204359) (lf 16107217008) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 6376005711) (lf 132507192107185)) (node (node (lf 1187977) (lf 138548666662936) (lf 1187977) (lf 1187977)) (lf 16174686381) (lf 1558297154224275530) (lf 141303956250849)) (node (node (lf 50031738740763) (lf 139654083887216) (lf 50031738740763) (lf 50031738740763)) (lf 11584834533905444192282) (lf 811075) (lf 3195179)) (node (lf 6644129827) (lf 630853) (lf 68727060930605) (lf 3506533))) (node (node (node (lf 73735) (lf 14630469639) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 16040845519) (lf 203416228479026)) (node (node (lf 1946329107) (lf 123157382692916) (lf 1946329107) (lf 1946329107)) (lf 11363446580124630417428) (lf 139103322218653) (lf 3482023)) (node (lf 2214830107) (lf 12685107381) (lf 1612349146651181094) (lf 3424567)) (node (lf 99517145063587) (lf 14564335815) (lf 62129856929895) (lf 3441009))) (node (node (node (lf 368669) (lf 10201735192) (lf 368669) (lf 368669)) (lf 15906250925) (lf 745555) (lf 25502392380)) (node (node (lf 10256524826167014998022) (lf 119859250413626) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1515577) (lf 17114603743) (lf 3260687)) (node (lf 1302559) (lf 69823216705591) (lf 15638257833) (lf 3211591)) (node (lf 88859811120685952352403462) (lf 58829979607107) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 647199) (lf 2031633) (lf 647199) (lf 647199)) (lf 11879702695) (lf 14899937430) (lf 140754603065566)) (node (node (lf 10330428900450345598996) (lf 128657893703776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416524441) (lf 1585320401457250336) (lf 3440925)) (node (lf 1318945) (lf 140749837828256) (lf 131407411765419) (lf 3539285)) (node (lf 31338833174537) (lf 7315529805) (lf 140203773452463) (lf 11274616837)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 7449731147) (lf 132507057856689)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 121510733373595) (lf 9482770506747171700960)) (node (lf 102815008792731) (lf 103366643761306) (lf 7181459523) (lf 3457325)) (node (lf 11476983971) (lf 1468216364241534982) (lf 132507057873101) (lf 3424615))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 62128917192781) (lf 16913465524)) (node (node (lf 3556974613) (lf 16644472884) (lf 3556974613) (lf 3556974613)) (lf 846777897163456660) (lf 1826911) (lf 3178761)) (node (lf 4093911069) (lf 103916399665325) (lf 131407277777095) (lf 3359035)) (node (lf 810742502000967812) (lf 14564253833) (lf 69826572574823) (lf 3391859))) (node (node (node (lf 1417361) (lf 12080783412) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 6107586579) (lf 141304224653533)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 14967070927) (lf 3522835)) (node (lf 4228112411) (lf 69823216672799) (lf 16712016041) (lf 3244363)) (node (lf 100617059377319) (lf 129207314784459) (lf 132507192090799) (lf 3359103))) (node (node (node (lf 1695889) (lf 17046683665) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 1843417) (lf 141304359002361)) (node (node (lf 101715631349911) (lf 139653010145376) (lf 101715631349911) (lf 101715631349911)) (lf 9150418326558640242840) (lf 123710025113761) (lf 3277089)) (node (lf 10805829785) (lf 5033730115) (lf 129758144315562) (lf 3490139)) (node (lf 10920724715757726105608) (lf 14832738507) (lf 9372026984762365821102) (lf 12214255621)))) (node (node (node (node (lf 73733) (lf 11274616839) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 14027448519) (lf 9445818464107210014896)) (node (node (lf 3422773267) (lf 128654135607336) (lf 3422773267) (lf 3422773267)) (lf 3691405347) (lf 120960977551514) (lf 3219847)) (node (lf 102815008776339) (lf 33539064504365) (lf 7315431461) (lf 3375413)) (node (lf 2751766563) (lf 1695943) (lf 139104396091597) (lf 3391851))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 15101206735) (lf 16712016057)) (node (node (lf 99516071190675) (lf 119858981978166) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835947542) (lf 69825498701855) (lf 3195149)) (node (lf 10537361557) (lf 12685058221) (lf 127558852591782) (lf 3522875)) (node (lf 56627600613411) (lf 972891882010476680) (lf 69826572574767) (lf 3539315))) (node (node (node (lf 1679493) (lf 14630469649) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 186922480205844) (lf 1153060608667254972)) (node (node (lf 10671546515) (lf 123159932829786) (lf 10671546515) (lf 10671546515)) (lf 12416639129) (lf 140202699612319) (lf 3375385)) (node (lf 6375858207) (lf 17248526521) (lf 61030211084331) (lf 3178833)) (node (lf 127005338427555) (lf 129207314768067) (lf 140203907735759) (lf 3473791))) (node (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 1777817) (lf 141304358969569)) (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 9445746397716005191888) (lf 3178789)) (node (lf 15100813465) (lf 6644392003) (lf 68727060930667) (lf 3408225)) (node (lf 128104984289447) (lf 15906513101) (lf 62129856946225) (lf 14630821978))))) (node (node (node (node (node (lf 1204357) (lf 15704342533) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 1695823) (lf 1657386792661942320)) (node (node (lf 270353) (lf 128653061865496) (lf 270353) (lf 270353)) (lf 11879702697) (lf 16711884953) (lf 141304224686305)) (node (node (lf 32437539397651) (lf 139653681234026) (lf 32437539397651) (lf 32437539397651)) (lf 11584834534455804051482) (lf 9445746396616225063072) (lf 3424553)) (node (lf 3422855203) (lf 1613893) (lf 8389533805) (lf 3391845))) (node (node (node (lf 1220741) (lf 12214919222) (lf 1220741) (lf 1220741)) (lf 129204361715875) (lf 16040714443) (lf 811091)) (node (node (lf 84672462880915) (lf 100067638165556) (lf 84672462880915) (lf 84672462880915)) (lf 33538661834773) (lf 139103053766861) (lf 3350935)) (node (lf 981871590655615122) (lf 68723570810925) (lf 195720318058532) (lf 3522869)) (node (lf 3557138469) (lf 15503843527) (lf 1135037413930401964) (lf 3309935))) (node (node (node (lf 237585) (lf 17046683655) (lf 237585) (lf 237585)) (lf 12684992683) (lf 132506252353741) (lf 2072701)) (node (node (lf 30238247673875) (lf 16644489270) (lf 30238247673875) (lf 30238247673875)) (lf 101167352037526) (lf 123710025195727) (lf 3162383)) (node (lf 14832345237) (lf 9298010295745849426076) (lf 132506789404841) (lf 3350935)) (node (lf 56628540137507) (lf 1663051) (lf 69826438324271) (lf 3375485))) (node (node (node (lf 253969) (lf 15704662122) (lf 253969) (lf 253969)) (lf 7449468967) (lf 14564253847) (lf 210015244501054)) (node (node (lf 18143619768341) (lf 138553095848026) (lf 18143619768341) (lf 18143619768341)) (lf 12416622761) (lf 193520556818512) (lf 3195163)) (node (lf 14966579355) (lf 140750106329264) (lf 13355938164155175485482) (lf 3424597)) (node (lf 8486322024707295297670) (lf 5167996997) (lf 140203773485263) (lf 1089553)))) (node (node (node (node (lf 1335431) (lf 2031621) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 7449747535) (lf 141303419363561)) (node (node (lf 1319057) (lf 139648178307096) (lf 1319057) (lf 1319057)) (lf 16174686377) (lf 1558297154224275482) (lf 17249018097)) (node (node (lf 50031738707987) (lf 16913465468) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 811043) (lf 3244331)) (node (lf 87650737709102135901454371) (lf 13758931139) (lf 8389501005) (lf 3539301))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 8781650092566125297862) (lf 2072825)) (node (node (lf 3556941843) (lf 126455917625396) (lf 3556941843) (lf 3556941843)) (lf 11363464594523139899412) (lf 1008927827197264028) (lf 3514795)) (node (lf 1946378261) (lf 12685107373) (lf 1612345298024710182) (lf 3473719)) (node (lf 99517413531813) (lf 15638077639) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 630813) (lf 11274616849) (lf 630813) (lf 630813)) (lf 12684992677) (lf 680003) (lf 208915598770236)) (node (node (lf 10256632915856606773254) (lf 123157785346106) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339772813353) (lf 15101321375) (lf 3293455)) (node (lf 4228128799) (lf 69823216705583) (lf 16712081641) (lf 3227975)) (node (lf 96218610196643) (lf 12175256455500821782594) (lf 132507192090855) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 2031761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 14497136790) (lf 17181958382)) (node (node (lf 10330428896601853558792) (lf 131956428636256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622825) (lf 1585320401457250336) (lf 3490077)) (node (lf 53328528793625) (lf 1153024871049330848) (lf 130857723322570) (lf 3359067)) (node (lf 31338833158153) (lf 7315497029) (lf 9372026984762366017742) (lf 11275378728)))) (node (node (node (node (lf 1597603) (lf 17046683653) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 6375989319) (lf 132507057660081)) (node (node (lf 1812111379) (lf 119858042454056) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 122610245001371) (lf 3162371)) (node (lf 120407194837147) (lf 103366643761306) (lf 7181459491) (lf 3178801)) (node (lf 93469629776035) (lf 13893165251) (lf 132507057873069) (lf 3457383))) (node (node (node (lf 1237127) (lf 15704342535) (lf 1237127) (lf 1237127)) (lf 4094009387) (lf 12396644407632502292496) (lf 17249018089)) (node (node (lf 3557007381) (lf 138550545711156) (lf 3557007381) (lf 3557007381)) (lf 1499191) (lf 69825498701915) (lf 3211529)) (node (lf 4093878293) (lf 103916399665309) (lf 131407143297191) (lf 3391803)) (node (lf 810742502202318980) (lf 15638077637) (lf 62129856897103) (lf 3424627))) (node (node (node (lf 1679505) (lf 12214255633) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 5570600981) (lf 16980484317)) (node (node (lf 10671562903) (lf 16644522042) (lf 10671562903) (lf 10671562903)) (lf 1405154423445192728) (lf 17114587355) (lf 3277077)) (node (lf 6375596059) (lf 11732412989545260630046) (lf 1117024664621465768) (lf 3260747)) (node (lf 127005338443943) (lf 120410416439491) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 1302663) (lf 17046839422) (lf 1302663) (lf 1302663)) (lf 1071953480082866342) (lf 16711950553) (lf 141304359002353)) (node (node (lf 119307817394327) (lf 128658296356966) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 141302345490593) (lf 3424547)) (node (lf 15100813471) (lf 6644342851) (lf 130857655943338) (lf 3277151)) (node (lf 10920724719606218129416) (lf 15906480331) (lf 9372026984762097385646) (lf 12214902838)))) (node (node (node (node (lf 172037) (lf 11275395112) (lf 172037) (lf 172037)) (lf 102815948431523) (lf 14966989007) (lf 8892402629997261095088)) (node (node (lf 82814444134824463330082835) (lf 131952670539816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 122060489179290) (lf 3227907)) (node (lf 120407194820755) (lf 33539064504349) (lf 195720318304324) (lf 3391797)) (node (lf 3557072931) (lf 15503843527) (lf 139104396091565) (lf 3441003))) (node (node (node (lf 9739988966106397196292) (lf 2031623) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 16174948559) (lf 16711884985)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 11437233557518980268054) (lf 69825364451407) (lf 3244301)) (node (lf 12684861595) (lf 12685058205) (lf 1071984270166769830) (lf 3277117)) (node (lf 30239724216359) (lf 1044949476048404616) (lf 69826438324327) (lf 3252619))) (node (node (node (lf 1417373) (lf 15033171985) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 186922480205844) (lf 2089087)) (node (node (lf 12282159251) (lf 126458467762266) (lf 12282159251) (lf 12282159251)) (lf 16711622839) (lf 17114587343) (lf 3424537)) (node (lf 10805829787) (lf 12685025441) (lf 61030076801099) (lf 3211601)) (node (lf 127005875298467) (lf 981897982156300482) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 11215841098488869093392) (lf 16711884953) (lf 17249067257)) (node (node (lf 7969822190145161560200) (lf 139653412798566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115755) (lf 8302034753247350751392) (lf 3211559)) (node (lf 8264866511433774596240) (lf 13356277955) (lf 62129722712109) (lf 3440993)) (node (lf 128105521160357) (lf 14832738501) (lf 62129856716849) (lf 15033171973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3248ac0d908dd 0x246632489178d56 0x1b2248dc6c900dd 0x14037869b0f8a) (w 0x247e0e381c9123b 0x1992490c3a108d5 0xcb41894923869a 0xf6c26d8498924b)) (q (w 0x166c2cc8064924f 0x24a63eb87288b37 0x14c34b87c30d75 0x12496c0051257) (w 0x1a6405786978d2e 0x24c62d6852c925f 0x1af6029869d0d79 0x11f423749338d92))) (q (q (w 0x94c1fb8064926b 0x19249bc5710aee 0x69c4954939894e 0x1acc3b1492b800a) (w 0x24f634d80049277 0x226249fc1c30575 0x1ab43c54941834a 0x2516091849a9287)) (q (w 0x1cbc3cbc7b10f2d 0x252615d852d128f 0x12724a5c21b0629 0x19ec336494d87ee) (w 0x1e6e3eb879a929f 0x16042b149518f8e 0x173c2bb49538a16 0x74c2a5853c92ab)))) (q (q (q (w 0x142c2bd856492af 0x17b4215808292b3 0x257612c821692b7 0x1a7434d850d0009) (w 0x2586226862c92bf 0x1e424b1c5090a41 0x259e38e89658fae 0xb3c0e182ad0a5e)) (q (w 0xc8415449698526 0x1e94388496b852a 0x1d3e3df874e8e23 0x1f6a4b6c3a10a79) (w 0x7c156496f8f82 0x1acc39a49718042 0x1c024b9c3050e6b 0x142429147018f7e))) (q (q (w 0x25de26b847292eb 0x1c8a4bcc7d70fa9 0x1f2c3b2497b9286 0x1dac3c187248ecb) (w 0x1da24bfc2ad12fb 0x1e2e22e878b0f62 0x192357c6af0ed5 0x1ac439349818686)) (q (w 0x260e1ee849e8e4f 0xb124c2c4490a09 0x12d4236498785b2 0x262e35487929313) (w 0x11824c6c7cb0f91 0xb124c7c023003e 0xf6c24f499185be 0x1f5c3d9499389aa))))) (q (q (q (q (w 0x1c224cac62d0e3a 0x1ea430146ad8d5a 0xc4a384c7d50d66 0x161c4b149978666) (w 0x1b9e3e286e69333 0x1b2603781130d92 0x266e33384190cc9 0x11c2372c7c30dc9)) (q (w 0x25bc332499d8742 0x1b863c186e0933f 0x1e1a4d0c59f00c9 0x131423647878f96) (w 0x1c7e3e5871e9347 0x14aa4d2c40f0cc5 0x24ec3ea49a78726 0x198c4bc877a9277))) (q (q (w 0x26ae1d085389353 0x137c4d6c5eb0cd9 0x14242da852c935f 0x26ce284852e9363) (w 0x16d44dac5090a55 0x26e648b8766936f 0x26824ddc9170e41 0x167431249a18b3a)) (q (w 0x26fe4dd864c937b 0x1c1a4e0c9790f09 0x172433147078f82 0x1ac6358870a9387) (w 0x1922385c1230631 0x271e3e689c58b0e 0x1b424e4c31b06d1 0xd92353c06f0d4e)))) (q (q (q (w 0x10344d246d1850e 0x272e2c3864a934b 0x1d0e36687a50e85 0x253a4e6c06f06ae) (w 0x25e43e3494f8ba2 0x199c4e8c649139f 0x6e416349d38b0e 0x1acc3ea866a93ab)) (q (w 0x27660dc853a93af 0x15024edc581100d 0x176429c49dd8372 0x27861ce847093bf) (w 0x186a4f1c1cf040d 0xd9a4f2c62504de 0x16ac33149e7851e 0x27ae1d0846e93d3))) (q (q (w 0x14124f6c39f0a71 0x12a449c49ef8906 0x27c60b0836a9273 0xeb623683ad08e5) (w 0x18924f9c4b711c9 0x15402b80930b4e 0x15e2ed862280ab 0x78a2d3c3ff0721)) (q (w 0xe9429c853d0bb6 0x38404149f5802e 0x14e423985db0bb2 0x277a4fac3a513ea) (w 0x12b428049df874e 0xb6c16149f782f6 0x176c0ee853a93f3 0x26061a2898093f7)))))) (q (q (q (q (q (w 0x27f61c083f30721 0x43c1e683c91259 0x854247848d0216 0x1de43d349ff8422) (w 0x280603785cd0d9e 0x147c48cc9190f11 0x281605a82aa9407 0x1a5a503c5810c91)) (q (w 0x1e2c28f46978d32 0x1e2e05a845a8d33 0x14e235dc6bb00a5 0x2c41554a098a9a) (w 0x15941f483ce8163 0x24cc03743e98ace 0x1a741c5893c9267 0x24f60b880ec8d3b))) (q (q (w 0x147a34dc7c50d35 0x28362858a0b8af6 0x283e15d899f0e59 0x1b72508c5810c95) (w 0x147a36ec7290fae 0x1ca62858583071a 0x284e22784511259 0x14b250ac2d906dd)) (q (w 0x245c3c44a178b7e 0x2842327c64f122f 0x16fc2954a11922e 0x286e3c285209433) (w 0x127a50ec7d50d66 0x142c2904a1f87c2 0x288e0ef853c9443 0x13ba512c1df0a81)))) (q (q (q (w 0x1a243104a2782de 0x28ae2d786629453 0xef2516c1a50559 0xc6c3264a2f8726) (w 0x1acc3d9862c9463 0x14240e3852c8f67 0x28d63e087949467 0x1f043964a378fb6)) (q (w 0xaec51cc7db0e5b 0x14b44c587b49477 0xa4c4c5c1c30c5a 0x28fe317886e947b) (w 0xab2520c1c30a59 0x11ec1e14a43816a 0x24c04683a10a92 0x291e2bc851e948b))) (q (q (w 0x1e5435587db0cc5 0x29260d289628d57 0x292e2d685110a55 0x1934526c98d0ef9) (w 0x273c3314a4f89d6 0x1932529c64914a3 0x17dc2b74a55939e 0x1acc3e389c494af)) (q (w 0x1f5c3d44a598faa 0x1f5630087d50f53 0x6943e987270551 0x25943e34a5b8c9a) (w 0x1aa43e4864894bb 0x297e0ca822e8d53 0x219e43385d10c41 0x1e4435987c70c91))))) (q (q (q (q (w 0x15604880548d67 0x1932530c3210c99 0x26fc1544a638f9a 0x540918a1e937f) (w 0x299e2be864894cb 0x19c23c0c7830f01 0x1bd40b94a698cf2 0x29ae03786cd0f4a)) (q (w 0x2882365c6cb00dd 0x1ec43d74a6d8af6 0x26dc51b86668f5f 0x198c4b787b694df) (w 0x14242da896f8c5a 0xe94071847294e3 0x1a043364a73802a 0x540528a1e94eb))) (q (q (w 0x1cc63a48730943f 0x13aa4eec5ab13b9 0x1acc4db4135826a 0x19fc33646b38b0e) (w 0x29e633f867094ef 0x1e2236fc7c10dbd 0x1aa43d547898f82 0x1d9a53ec60114f7)) (q (w 0x178453b47678f82 0x29fe0cc896294ef 0xaa24a3c9470575 0x175c53a4a81852a) (w 0x2a0e1c083e094eb 0x1b1a4bdc97b0551 0x142c47b46c78f86 0x21040414a858a12)))) (q (q (q (w 0x6944bd8a48950f 0x2a26270867092f7 0x2a2e14a82931175 0x1eea546c5df0cdd) (w 0x1dae3b589610f06 0x251e0e189470a55 0x18b24a4c5111291 0x35416247b58f6a)) (q (w 0x25861ae82c281ab 0x2a3e25584ad00c9 0x248a3cac99f0f29 0x4d432647d58faa) (w 0xb2a09ac7cd0efe 0xd34183499f83be 0x7644fc4a918536 0x1d2e3e1874a9527))) (q (q (w 0x16862d080630b45 0xc64188813f126d 0x192c4c687aa8b47 0x2a5e284852c952b) (w 0x2a6634984490c45 0x19121ecc3d90709 0x1ea43c84a9b8aaa 0x1ea621883bc8f23)) (q (w 0x2a760bb812102d5 0x5fa54fc16d09dd 0x1ea2550c15f0276 0x135c33947a98726) (w 0x2a9625a846a9547 0xc42553c39908dd 0x16fc3314aa98456 0x2ab623d86449557))))))) (q (q (q (q (q (q (w 0x1d0c1ac4aaf8aaa 0xd662db85b900de 0x19ca3a1c5ab0a71 0x6541884ab18bc2) (w 0x2ad60c981b49567 0x2ade051813d0181 0x155455cc4870c89 0x2af611483109577)) (q (w 0x1255fc1d70a79 0xe84504469b8d36 0x2b060bd836a9413 0x2b0e30e83fd0c45) (w 0x18d2562c57d0c95 0x1f244e54ac7865a 0x189c28f47c98f96 0x14c3bc86c29593))) (q (q (w 0x2b2e25e86668d87 0x99c15d4acd86aa 0xca43264acf84d2 0x2b4e266867095a3) (w 0xc42363c6c700dd 0x165c0324ad58446 0x111c2814ad78b2a 0x2b6e0b3831295b3)) (q (w 0x1e7256ec13b06d1 0x1f04390479d8f96 0x2b7e02180fe8e43 0x10ba3d0c7b10f41) (w 0x178c2b74ae187b6 0x10843124ae387b6 0x5e41b74ae58c3a 0x2ba602180fc95cf)))) (q (q (q (w 0x2a0a4fec02b13f9 0x9c55b4a8387e6 0x2a860478aa0956f 0x6c20d9c0290365) (w 0xa40da41b18052 0xe460158390836b 0x79a0f2c03903c9 0xa40db41e78072)) (q (w 0x30e01380c2836f 0x38a0f1c03903c5 0x23c0bf40e3806e 0x2576119895c82ff) (w 0xa4201ac0350089 0x9c06040458122 0xa46049844a8183 0x2ad2225c02b0b4d))) (q (q (w 0x7c05c45a7848a 0x10600e80408173 0xfa21cc08b0871 0x22c21b401d803a) (w 0xe560198394807f 0x72a0e6c0310399 0xbc06741cb8062 0x6a601081a8819f)) (q (w 0x5ca13fc08904fd 0x2241404173810e 0x33601780cc8503 0x27da21bc03b12b5) (w 0xb7406a495b8d16 0x27de1798aba81ab 0x247a539c01114e5 0x444fa491f8062))))) (q (q (q (q (w 0xd662da835893eb 0x1234fc69f0009 0x1a8c00246a18d42 0x1635280048d47) (w 0x14a352c6c100a5 0x1b1402946bf8d7e 0x1b06366806e80a7 0x27a037c6cf00dd)) (q (w 0x1b4c04f46c58daa 0x1b363768138813f 0x4e2367c6ef0271 0x1bec0c741398de2) (w 0x1b5637b818e8da7 0x9020c7c6f9031d 0x1ee431642418e2a 0x1bbe3db862c8ddb))) (q (q (w 0x18b2378c7bb0c59 0x1ec40c7462d8f7a 0x9063d88240831f 0x1b3a37bc7830ee9) (w 0x1d2437146cf8f06 0x1be63a4873c8dc7 0x4e2362c7490d89 0x1d2436941398e92)) (q (w 0x1bee3eb876e8da7 0x1dc238ac7cb0e6d 0x1f2c3da47378f96 0x27e3e0809e8e7b) (w 0x1bba36ac7c10da9 0x1f0c3a046ef8f82 0x1c363e2870c8e83 0x1ae23a4c7c50ea5)))) (q (q (q (w 0x1efc36d46b98f7e 0x1a7e3df869e8db7 0x1a823a9c7a50ead 0x1e9435246a18f4a) (w 0x1b063d286c08d4b 0x1a8a3abc7790eb1 0x1de403746a38ef2 0x163a3800480df)) (q (w 0x62029c74700a5 0x1ec00c4037806e 0xe601c801880f7 0x6201dc03b0031) (w 0x1e400c407780ee 0x1d1e417801880f3 0x623acc82b0031 0x20d400c476f903e))) (q (q (w 0x1dd641180188ee3 0x623bcc8390031 0x210400c47839092 0x1ec642280188f4b) (w 0x623dac8270031 0x340414019907a 0x3e0078082801b 0x20a008c0110105)) (q (w 0xb402040838fca 0x76016801c8083 0x72020c0850081 0x9401a401d810a) (w 0x169e01485a6806b 0x1d1a041c7e90105 0x1fec3ac47478ffa 0x1dbe3f7876e8eb3)))))) (q (q (q (q (q (w 0x1dd23b8c8050ee1 0x20243bc47758fe6 0x1e0e40c87828ef3 0x1ec23d2c8110f49) (w 0x1fdc3da47b1902a 0x6640680188f6b 0x15da3dbc1a312c5 0x25aa3dcc56f0492)) (q (w 0x1ee42d447bb834a 0xe42a047bd8ade 0x26ec32547bf8076 0xc842c387bb0f83) (w 0x1f1612185708f87 0xb123e5c045049a 0x1f0c45a47d781be 0x1cba3f2c8a111ae))) (q (q (w 0xd3433347e9831e 0x161c2c089008ffb 0x208e285851e903f 0x209e54285810a3d) (w 0x492415c823120d 0x16b42b1482f82ce 0x20e62c08906906b 0x144450b482b9056)) (q (w 0xec01b846e907b 0x21162a285389083 0x15c2424cad70add 0x244250bc22b15ae) (w 0x2ad646388d70ffa 0x65a55dc1dd0a81 0x5fa575c27304ea 0x59c0934aed82c6)))) (q (q (q (w 0x230e2c088c295df 0x2bc621a84331265 0x13ac273817102de 0x20fc43689091116) (w 0x168a579c80f11e2 0x10a41e14af58456 0xa6c15d4af7883e 0x2bee287891c95f3)) (q (w 0x116c57ec7670ee5 0x5cc0968133091e 0x13ac4d286c10dea 0x5ca096c44d09ce) (w 0x2d434b810d0de6 0x123c2758097025e 0x4ce22d850d0a1e 0x1d9c37787370f02))) (q (q (w 0x2bfe3ed87d90fbe 0x2bea580c0b51459 0x14244c54afb8a1a 0x1aec1c684589607) (w 0x2dc057831d0d2e 0xab4540850d0a1e 0xa543b2871f0e7a 0x2c1e0028750960b)) (q (w 0x5cc1e887530de9 0x2c2639e87d88ea7 0x1b6c3654b0b8ffa 0x1e6c4ff8564961b) (w 0xa5439e4b0f8df6 0x22c04384ee9623 0x2c4e14d8b0889df 0x2c561a8834f1265))))) (q (q (q (q (w 0x25ba58bc7d90cc5 0xaf24b7c5110b7e 0x28e457c4b19869a 0x1ff41a682cf0386) (w 0x2c6e0e1883c9473 0x2c7618e81a10551 0x247258fc0d90589 0x13c2590c1c1037a)) (q (w 0x3642364b2382e6 0x2c9e1468620964b 0x2ca643088331265 0x3e2595c4550d3d) (w 0x18bc45040f981b2 0x115c1564b2d9146 0x114434b4b2f8a46 0x4cc3774b31889e))) (q (q (w 0x20fc472844d096e 0x1cdc3c0862f101e 0x1f6c3ec87df0ece 0x25fc3c54133852a) (w 0x2cce16a897f816a 0x1c9c24782fb0555 0x1e2c3b1876d0df6 0x113414a82d5016a)) (q (w 0x36416e82c485f7 0xbec59bc88b166b 0x199c17b862f156a 0x2cee31788e49673) (w 0xe4c4db4b399672 0x2cfe2da8922967b 0x4cc59c84b71675 0x210c14a8afe8267)))) (q (q (q (w 0x2bfe25b844d1026 0x223459cc2df163d 0x199c3fe82fb1192 0x239c48784b715fe) (w 0x115c29141338266 0x2d061568aff8c4e 0x2cb258ec2951639 0x69458241338266)) (q (w 0x2cb63178910960b 0x23ca099c1331226 0x4cc47881330c5e 0x22dc31788b48267) (w 0x2a0a099c1331687 0x98c3644b45884a 0x149e0d285268d93 0x1efc00689f1014d))) (q (q (w 0xf74121821d0442 0x15bc2b8849507b6 0x18025a3c6571272 0x150221ac589086a) (w 0x3401c4b49874a 0x58c1b54b4b8022 0xc7c05b82aa969b 0x8842b84b4f852a)) (q (w 0x113c28a86ee96a3 0x180413d8af08a2b 0x11ec1e2427b8c06 0x54e0a982bc96a7) (w 0x2d5617882df10f9 0x139a5abc5150431 0x1b241824b59934a 0x332364c715060e)))))))) (q (q (q (q (q (q (q (w 0x2b3e15e8acf161a 0x21b456786c90e55 0x2d3c15580af107e 0x26c18346c9852a) (w 0x24a439a82bd159e 0x20fc43686c90e3a 0xe2422c46c9852a 0xe342304389889e)) (q (w 0x1aea586c6c70d76 0x2d6e2308b31071a 0x1b2c08982630619 0x1a86350869f0dd6) (w 0x1e243908b411609 0x203c14a87db0fb2 0x2c125aec86d107e 0x20fc407878715fe))) (q (q (w 0x11f42364b5f90da 0x2b3c46380d916c3 0x222c5af872b16c7 0xa5415680af016a) (w 0x231a5afc86d107e 0x2d8c4454b65964a 0x21b441f80af016a 0x99c0c786a096c7)) (q (w 0x1a7a0c7cb0d04c6 0x15c43658903042a 0xc7c182820d04c6 0x189c2278451031e) (w 0xa542448b6308b6 0x16ac436883f101e 0x222c49e818e96cf 0x314313844f08a2)))) (q (q (q (w 0x11ac239845b08fa 0x292447d83a116c6 0xa542448b670af2 0x24a4436883f101e) (w 0x1abc370871d0e6a 0x2d7c39189430e4a 0xc1c080849a831f 0x63c118831d1272)) (q (w 0xa545af871d0e6a 0x12ec25e886f1022 0x2d743338665096a 0x2d459b418f834a) (w 0x2d7e14a82ad127b 0x5c422880cf01d9 0x1b2c36d8b0d1666 0x7340f84b63816a))) (q (q (w 0x83c11c8a4916cf 0x126c080830b0466 0x2d8c118831d1272 0x1abc3708b351116) (w 0x1c944a186ad0e6a 0x1c0c5af87230e3a 0xa5425a84bb00de 0x20fc4378811101e)) (q (w 0x231a119c8c710da 0x142c481423996be 0x10e42ff81f696bf 0x2d8c273804f003a) (w 0x1b1c3ae86b5161a 0x173413e81f08bff 0x142c2878509039a 0x83c18545cd8f66))))) (q (q (q (q (w 0x1144089869f16c7 0x13418e85cd089e 0x203c14a893d0bfe 0x1e9c38186cb118e) (w 0x20fc48d86e700de 0x1b843c0873510da 0x1c7439286ad0d5e 0x198c24482390e46)) (q (w 0x8e60d28b5d0466 0xa3406182dd06cd 0x19742548939168e 0x164c2b783d51302) (w 0x171447d89091206 0x16ac11c89c30b76 0x6945ae82330cc6 0xd3c463886f1022))) (q (q (w 0x63e0c78351069a 0x7de042808903ed 0x63e317818f1141 0x8ce0ef83a71695) (w 0x231a11cc47d13d5 0xb3c2e6c2d5166e 0x63e0c7862f0bff 0x2282381c0d90471)) (q (w 0x286a0c7c62f031e 0x63c59647a78f66 0x2c7c464418f8266 0x1a824f5c34d127b) (w 0x199456681bb0976 0x1cd44bc82bb0cce 0x1c7459746a19252 0x2c7c46486a10f0a)))) (q (q (q (w 0x189c227845113d6 0x204c4388843052a 0x228c487831f05e2 0x3144c446a18912) (w 0x1cac3ec82bd0cce 0x2ce44648b051313 0xa5435089eb08fe 0xbc440988711086)) (q (w 0x2322350c8a3121e 0x11fc4f58b391312 0x243c14a871f05e2 0x286c3508a809437) (w 0x2322350c8a3034a 0x11fc236898901b2 0x1c7c4bc8667096a 0x2ce44644a1b8e3a))) (q (q (w 0x1a8448782cf160b 0x65411646a19146 0x1aea597c53b165b 0x1b1c365869f0712) (w 0x269454f8368968f 0x232458682df0976 0x210c1a8834d069e 0x26aa54fc81310e2)) (q (w 0x23f44858b5d8a86 0x16ac58685cb0b7a 0x199c33284bd0976 0x25e43578781153e) (w 0xa54156871d0e4a 0xb5440988711086 0xc7418f831b016a 0x9e40f84a9f834a)))))) (q (q (q (q (q (w 0x314076816d06da 0xb7c16182c50372 0x2da616a834d1192 0x2cca04dc09b019d) (w 0x55c0b8811308a2 0x31423d846c819f 0x246c37380cf01da 0x55c13184b50976)) (q (w 0xc1c18286670cca 0x1ab4438884316d2 0x1c744bc87350e46 0x2a7c15587250dc2) (w 0xa5416a8489121e 0x114434d40cf816a 0x2da63c58a9f889e 0x1a8444681a5019d))) (q (q (w 0x4cc0c788a31226 0x23cc31788f0819f 0x143c0e640cf819e 0x63e287895e8267) (w 0x1ecc29182a10d39 0xe842a041cd831e 0x257e1d084728d43 0x1a6a5b5c5451355)) (q (w 0x2cc05586bb0712 0x73657f81cc8713 0x2d62067c0cf1685 0x2d665a38b438976) (w 0x66c057883f10da 0x2d3c58e89710556 0xd4414a83211502 0x1f343908767069e)))) (q (q (q (w 0x1f443c087c712f2 0x4ac0b9497194c2 0x1b1c12586f3068e 0x5b4207836906da) (w 0x103e275866309ce 0x23c41a685cd12e1 0x206c5ac4b6d9142 0x1c843dd4b6f9096)) (q (w 0x2dce53087cd16e3 0x209442b81cd1235 0x1f343c487c71672 0x63c57f86ee839b) (w 0xabc05781cc96eb 0xd341a88295034a 0x2d0c3e68721069e 0x1f1c4bc87d10f02))) (q (q (w 0xabc0578b74839b 0x212c40d891b034a 0xc844c78b43039a 0x1e241a78351052a) (w 0x25e43e687210ece 0x29843e887810f8e 0x2d620e6cb7305aa 0x2bc4bc819f034e)) (q (w 0xa545408b4f0556 0x1fb4427834f06a2 0x67c54f4b59903a 0xb5c05a878b055e) (w 0x2d0c363891b0e66 0x20743f6884f052a 0x1e040e68b5905af 0x1f443b3872112f2))))) (q (q (q (q (w 0xc8453087cd0f8e 0x7361a7834d06a2 0x2982399c54f0c89 0xaac5acc7270fa6) (w 0xc8459c8883016a 0x1e5c3764b75852a 0x2de659c888296ef 0x226445f8b7505aa)) (q (w 0x33c1a68b6d039a 0x1144057845a839b 0x2dd60cd8a9e96db 0x44c05b82af08b6) (w 0x246c3738b6d16f7 0xc844c7883f10da 0x1f343908767052a 0x2bc0894b7d94c2))) (q (q (w 0x2dfe14a8b4f0556 0x12f4450848916f9 0x209434f4b7d8976 0x2624236851501b2) (w 0x2dbc388847f0432 0x66c05a86e90dd6 0x2d3c58e82ab16fe 0x1c8424482951502)) (q (w 0x12f425a866504c6 0x1ba63b38b6d0cce 0x2dea388c47f1649 0x2dbe360891b0dd6) (w 0x6945bdc0b7055d 0x1b0437581131703 0x1224388882510ae 0x206c5b74b8396da)))) (q (q (q (w 0xb3c16a8b831096 0x1c8424482950dd2 0x12f425a866504c6 0x1d9c5b686670976) (w 0x116c0c28a9e8dd3 0x1bac08980b7055e 0x213c40e86c11236 0x12244c78b6d0dd2)) (q (w 0x1f343908767131a 0x98c18387d10f02 0xc8414a8735060a 0x199c25d84bd0cca) (w 0x2df453087c712f2 0xc14332866704c6 0x1f1c39a8979060e 0x1ba614a832114c2))) (q (q (w 0x1c8439a8b7f060d 0x263e14a87cd0f8e 0x29824b9c9730e39 0xc8436086eb131e) (w 0x2dbe4c68a60931f 0x263c4cd8b7f8fb2 0x2e0e05782ae931f 0x86402681a10226)) (q (w 0xc1c182818d0ac2 0x1f1c39086ef0e6a 0x22fa0c6c2950f9a 0x158616782d516f2) (w 0x217c4188489131e 0x1ce24c7c8f11132 0x98c1828b7996e2 0x19925c2c2950642))))))) (q (q (q (q (q (q (w 0x263c2b08b8516fe 0xc1a4c7c8f11132 0xa54190815716f2 0x199c5b887da96f3) (w 0x23c44c7856116f2 0x33c0e686e91132 0x244459c888e839b 0x2dcc16782d51196)) (q (w 0x73606781cd114a 0x23ea2b0c34d0b99 0xa3431245cd8b7e 0x263e0d282ae8dd3) (w 0x24725b8c00f0f49 0x199a5bcc41506fa 0x29843e3897913e6 0x29844e7866696ff))) (q (q (w 0x33a5c3c4b7170b 0x6245bc4b8996e6 0x113405786ef091a 0x25e454082ab0cc6) (w 0x1f343e387210df6 0x2e1c5308351069e 0x1fb440e8897096e 0xc845c48899109e)) (q (w 0x6260e68295019e 0xf440b983e509d9 0x1a9c360875b0dea 0x10542af837d0216) (w 0x1e04246848f0cc6 0x1f4437786fb12f2 0x12dc53087cd0f8e 0x239441f886d089a)))) (q (q (q (w 0x2a061a78351052a 0x103c5bcc4b50e21 0x20b442e88bd1102 0x139c1f58752905b) (w 0x42c3a9c45909d6 0x123c20a855f06fa 0xa5422686ef091a 0x198c25b876706a2)) (q (w 0x25e43c0882d096e 0x1f343e387d10df6 0xbdc3238a8114c2 0x734067834f06a2) (w 0x62416a82cf059a 0x10540878afa8abf 0x25e4246848f0cc6 0x1f343e386ef0df6))) (q (q (w 0x220c5bc844d14c2 0x217c46e88bf11e2 0xd3c2af88310ffe 0x73414a80cf06a2) (w 0x157e0c482d5059e 0x2204416cb791709 0x2a065c388bd11ca 0x22fc478882d1105)) (q (w 0xb3c16a855f1502 0x157e0c481cd019e 0xb34226878b081d 0x1d9c4bc8781096e) (w 0xd3c3e687c70fa2 0x225c5c38a6106a2 0x157c44c884f103a 0xbdc06786470312))))) (q (q (q (q (w 0x145c34b4189839a 0x5cc20486f30ea6 0x4341be84eb09ce 0x1234247810b021e) (w 0x232c488888f16f2 0x113416782d50dde 0x205c47a829516e6 0x1f343b388e9108e)) (q (w 0x1f443c087c70df6 0x7340c488a514c2 0x163c35e4189819e 0xa2459741cd9236) (w 0x22cc2a18571051a 0x17142dd88af1162 0x25e433189c30b56 0x246c25d84eb0ef6))) (q (q (w 0xd9c0b6858f0d7a 0xc8c192857906d2 0xbdc32686490636 0xd4442988210fe2) (w 0xd3445382df069e 0x103e59c887a86fb 0xe240c7819d0a49 0x1b1c586838d0156)) (q (w 0x163c1c4c91b0d7a 0x145e48d87f10d7a 0x22ba292c82110a6 0x11ec23583a112c6) (w 0x3b22afc1a30b22 0x2cc0b881390136 0x157c2928753864a 0x1b2c36d834d096a)))) (q (q (q (w 0x20841a7835110a6 0x214c5a18516905b 0x145e27581711042 0x10e410785b516cd) (w 0x1440d185910482 0xdb418d82790a2e 0x198c273816d06d2 0x1c043ae882d09d6)) (q (w 0x103c5a186cb0d8e 0x1b7c38389790f02 0x1f443e987890ece 0xdf43e687cf0f8e) (w 0xd341a788a705be 0x214c410889106a2 0x27142a788b280a3 0x21ec178847f0c8a))) (q (q (w 0x22bc5ae88b286fb 0x20b62d585cb0b7a 0x2714459847b0e65 0x73257dc2df1503) (w 0x214c41087f1105a 0x73645684bb097a 0x31c0dd81bf168d 0x1d9c39682bd15f2)) (q (w 0xa6c0e686650fb6 0x12f425d8afb114e 0x14442988210fe2 0x193419283230c92) (w 0x22b444888b506fa 0x440078774905b 0xda2597c855001a 0x2d76275816d05be)))))) (q (q (q (q (q (w 0x39c0dd8b3108b5 0x229c14d82bd15f2 0x139c1f686bb16ba 0x1d9c396878109d6) (w 0x20b433387db0fbe 0xc6c191832506fa 0x20843f8864d0c92 0x224445a805110a6)) (q (w 0xa6c4c440e7915a 0xdf6388847f114e 0x191429c84670589 0x16f445788b30a86) (w 0x119e16f85ab0b96 0x214c41087f10712 0x22b425e8891039a 0x1b6c2af87530713))) (q (q (w 0x224415b84670d96 0x12f425a88531042 0x11ec4c44753915a 0x21ec3a988a70536) (w 0x199c4cd84b506fa 0x1d9c36f89790cca 0x1f1c3e9898d0f12 0x22d402880e70f9a)) (q (w 0x103c45a4051915a 0xc8c19281cc81cf 0x22ba0e6c64d0c92 0x1cb416081c30a92) (w 0x191406281cd0f9a 0x199c25a847f08da 0x21ec45a82cd0cca 0x39c453834d0536)))) (q (q (q (w 0x2a02073c0511122 0xb3407387d9131a 0x22d2073c8b500a2 0x39c16988a715f6) (w 0x1b520e6c89100a2 0x26c07581ef03da 0x189c3158a9f0606 0x2cc0b8845b0272)) (q (w 0x12d42af8525064a 0x1d9c3c482d30fe2 0x1b2c36d891b0dbe 0x20841a88853069e) (w 0x2a7c107824081d7 0x16441b6845b04f2 0xc8c0b680e90346 0x246c075851709d6))) (q (q (w 0x20843f88351069e 0x1d9c3c482cd10a6 0x161c29040e99686 0x189c54f819d0872) (w 0x2cc0b8845b09e2 0x1b1c1c4875d009e 0x12f4233855f1236 0x3a43328667096a)) (q (w 0x1e243b387811686 0x1f343e787d10fa6 0x214c41087f1039a 0x39c16988a7115a) (w 0x13e45a889100a2 0x13c3ec898d15f5 0x22d407382d3114e 0x192a027c89100a2))))) (q (q (q (q (w 0x24ca028c3230b22 0x139c5a1832307da 0xd3c1a8864d0c92 0xa6c58c40b38cce) (w 0x3a62c887b681cf 0x624067804f1171 0xd441a7891a809f 0x3ae2e48a32819f)) (q (w 0x15c209ccaf11645 0x10d435e4189841a 0x4045b141cd901e 0x24e4599849b153e) (w 0xa54118831d0342 0x1eb433081cc83db 0x20fc067873903da 0x12ec407881110de))) (q (q (w 0x1b8407641cd896a 0x2d3c36687250136 0xadc0e6831f02e2 0x1b2c36d80b505aa) (w 0x12ec25e834f107e 0x1e2c5ba82ac8137 0x26c076c7670e42 0x20fc06786891212)) (q (w 0x12ec14a890f101e 0x1dfa04dc0b505aa 0x21427880f10dbe 0x2c320e6c08b010e) (w 0x69415687250d5e 0x2d40e6880f052a 0xc120f7c83f05aa 0x4ac18f859b0312)))) (q (q (q (w 0xa542d7890303de 0x12ec48d81ed0b56 0x21bc41f8739097a 0x2d40e6880f1022) (w 0x2d1a0c4c4b505aa 0x2c745a782ad0336 0x6243b3872116da 0x62634489090b7a)) (q (w 0x1994487880f107e 0xa5405a81cd0136 0x26e16a84bb097a 0x2c614a831f0161) (w 0x1dfa04dc09b1141 0x2d40728af301da 0x3b641f880f05aa 0x83c185804d0225))) (q (q (w 0x1c742288a9f0e6a 0xc740d08b1d1666 0x16ec06786e701da 0x203c41f86891212) (w 0xa5405a81cd121e 0x199c1a783510cc6 0x2cdc04d88a105aa 0x2b3a026c489009e)) (q (w 0x1dfc3b3872d16da 0x2bc4379817309e2 0x24242de809b8d8e 0x1b2418f831d0d12) (w 0x231c1a682cf1246 0xa54487880f107e 0x21b425d84bd0912 0xd340c4892281db))))))))) (q (q (q (q (q (q (q (q (w 0x243c407883f118e 0x12f414a80b5039a 0x228407682d50976 0x13c17b804d156a) (w 0xddc1f383d0809b 0x1bbc39b8459091a 0x4b43bf877d0ece 0x16ec0678749089a)) (q (w 0x21b434489091456 0xa5448788e5107e 0x199c1a783510cc6 0x199c17d88e481db) (w 0x1344f988a101da 0x1ddc261404d809e 0x13447840ed8d82 0x181c11e827e809b))) (q (q (w 0x76c161412d8c02 0x6260d281f482e7 0x1502016c02d0062 0x59c24e41a183c2) (w 0x42e085848e839b 0x1c0c0628b19118d 0x1c8458041ed8472 0xa540f641ef8fb6)) (q (w 0x7bc44587db0e5a 0x14b20f6c8a1052a 0x23ec06c850913aa 0x231c0f7888b05ba) (w 0x7b447d8a390b6a 0x24243ed8a35052a 0x2d1a0f6c8a10d12 0xaec0dd81bf16da)))) (q (q (q (w 0x1cb43b38295069a 0x12f43908b4f163a 0x2cd4463423d8976 0x21b441f880f047a) (w 0x1f6c0f681ef1116 0x13414a88a1121e 0x23c445085ff009e 0x199c1318b7c809b)) (q (w 0x25e418383050cca 0x2dfc53087c70e6a 0x2284190829512e2 0x13445085ff11e2) (w 0xb7c34288c8809b 0x7360e6849883db 0xa4211ec74b0729 0x1bec3bd4241883a))) (q (q (w 0xc7623d892085f7 0x2d416a82951459 0xe263a6839486fb 0x103e06282cf0579) (w 0x36e5a580db0589 0xe7c0ef81e10f62 0x152429c853b0736 0x16d447e8873102a)) (q (w 0x198c46481ed0b56 0x7b6347890b0ffa 0x10763918797136d 0x119e1d082ad11fa) (w 0x11ec23581a50726 0x12d4347890b052a 0x26aa261c0b505aa 0x2d3c04d44f18a92))))) (q (q (q (q (w 0x248c50d85bd163a 0x2de4464834d059e 0x12f425d84c3111a 0x21c4421829503da) (w 0x26e347890b1026 0x7b63ed872106f9 0x1c0c11c840f1191 0xe4c48a437d852a)) (q (w 0x23f451c88c914de 0x1cb424389eb06fa 0x1f6c0f6888d05e2 0xe844db88fc83db) (w 0x242c23d846b0726 0x28d40f684b50d1e 0x1a3c485809b0fb6 0x26e026804f0d0a))) (q (q (w 0x13c04d86851145 0xc844e5409b809a 0xdf60458af083db 0x103e5308a4d09cd) (w 0x130e00f8021055d 0x145e13e858d0c05 0x13aa292c2d516e5 0xd3c1a88b4314d6)) (q (w 0xc843e687211702 0x13bc3e38979052a 0x157e53087d10f02 0x157c40d8b1f1049) (w 0x13c4419455f869a 0x14945aa855e8b1b 0x26ec155455f869a 0x231438888888bff)))) (q (q (q (w 0x1f443c081388d93 0x1bd43e687210986 0x2dc25d834f0d82 0xa54530832106a2) (w 0x1bbc1bb84588273 0x4e41078a9f0d3e 0x2bc05b81130616 0x33c36586e7131e)) (q (w 0x1d9c25d834f06a2 0x1c8426187c70e6a 0xa541908a610f9a 0xd3425a84b70d92) (w 0x212c38888568273 0xdde3888824841f 0x149410781391036 0xd34347855f096a))) (q (q (w 0x157e16a8a048273 0x2a7c089819b16f5 0x1c4c375818d08a2 0x130c03786c11236) (w 0x98c18387cd0e42 0xa543e38735060a 0x206c1608376831b 0x26221bbc02f0062)) (q (w 0x212c107847f059e 0x25e43328377031a 0x1f343e3898d0e5a 0x12d425e84bb14c2) (w 0xc8414a8525170a 0x1340278139170e 0x1f243ec41398136 0x226a1bbc321041f)))))) (q (q (q (q (q (w 0x198c2d585b509e2 0x2d416b82aa8a4b 0x149425a871110f2 0xd3c449868f113e) (w 0xb5e14a8351069a 0x12cc0958b6d0225 0x40424d849f07ea 0x12d448d86e7112e)) (q (w 0x266c332815704c6 0x2e1c18383050cce 0x1cd44bc878105ae 0x1f1c3e887670e42) (w 0x213c40e8a610f9a 0x26c32383210272 0x26e0268295009e 0x4e60d28b83031d))) (q (q (w 0x2c7c44142d78dde 0x226414a8b590abe 0x13c34288f30642 0x26c026834d117e) (w 0x26c1a688bf05be 0x83c3334525809a 0x63422682d6841f 0x1cd418381571236)) (q (w 0x7b43e687c70e42 0x199c4cd86650b7a 0xa54477852506ee 0x226442f87ff1062) (w 0x13434288f30642 0x134347809b009e 0x113422c404d809e 0x1a1402689108137)))) (q (q (q (w 0x636026804f1226 0x123216bc78109d9 0x1a3c4864525889a 0x1b2645289110f86) (w 0x9f42d589d903e5 0x152400e86bf0a2e 0x2dc05786b70d3e 0x1434287838d0272)) (q (w 0x149c29082af11fe 0x1c1c39087af1492 0x192c3e687cf0f12 0x1a3c48681a50b0e) (w 0xc8448886c905aa 0x211c43a88a5031a 0x13c14a804d102e 0x1ade25b88aa831b))) (q (q (w 0x68c0f881330a41 0x14b2099c27d0b16 0x22d20d1c513037a 0x28d44db46c9831a) (w 0x1b6e33286d58fb6 0x13c45b86850d91 0x293432446e1831a 0x36c01c46e789ce)) (q (w 0x77c0f0839b073e 0x22bc2a4853b0a72 0x21543f985ab0b6a 0x36c52c866281b7) (w 0x274c1a688a705be 0x22e437086c91166 0x5cc3ba40db831a 0xb7c07080df165e))))) (q (q (q (q (w 0x16d436d834d114e 0xe841ce8399115e 0x11ec235846d0726 0x1b86192864c8db7) (w 0x22cc06d84b50db5 0x1a3c364818d1172 0x243a027c04f0d92 0x11d449040db8d16)) (q (w 0x13a364c4b5031b 0xc7c18540db81b6 0x63c58a8219020e 0x149c290838d0a1e) (w 0x15040dc81f10bfa 0x1ab439a81330742 0xab4391871d1286 0x1c3438080b5034a))) (q (q (w 0x16ec47d80cf0d96 0xa542d585af0b6a 0x21b441f880f05aa 0x4ce1a6834f06a2) (w 0xa5409981ef0cc5 0x7bc333413385aa 0x4ce14a82d50266 0x7be1c685890a4d)) (q (w 0x2d3c156892f0d75 0x2dea185c295163a 0x141a293c295063e 0x162c54786090862) (w 0xaba2fec23104fa 0x1aec34b80af1392 0xc2c16685270bfa 0x694286850f03de)))) (q (q (q (w 0x21bc408880f052a 0x222c0be886d107e 0x24dc13587ca8bfb 0xb741b4836d068a) (w 0x28ac55a85ab1206 0x1ab643788110cc6 0x1b6e25184c50a01 0x239422685fd0ddd)) (q (w 0x1e2439087af0db6 0x120c35687db0fba 0xbdc099888b02fa 0x24244878295009e) (w 0x144439e413381b6 0x49405289a28bfb 0x128c36d849b02ee 0x2ddc4db46ad92b6))) (q (q (w 0xe4c1d088fb0a12 0x1ab4472844d08d6 0x12d4484890f08ea 0xa5402782f70266) (w 0x6940fb40db81b6 0x7de2de86648267 0x22430346f3869e 0x250c37646f58116)) (q (w 0x1c464e08a2a8e03 0x36c450474b941a 0x1d4e317890a81b7 0x24da3bbc1a514d9) (w 0xd9c0bd8347048e 0xb0c0f087cb06da 0x16d448282df11fa 0x198c51588c90b56))))))) (q (q (q (q (q (q (w 0x205434882f70ffa 0xb34322434790e6 0x143c47e830b0a92 0x21c442185090a1a) (w 0x2232185c1a51026 0xb3416a82cf127a 0x1cf42918457055a 0x1c840f7830b034a)) (q (w 0xd1c3ed87d90f12 0x11dc3a98691052a 0xc2e06d804f0c5e 0x19121a3c7890eed) (w 0x5f41788505075e 0x2d423347538d22 0xe4c3a9888d05aa 0x242c23b81a508d6))) (q (q (w 0xc2c25a82950c5e 0x1bc2185c0db009e 0x18bc45144678d5e 0x3e206dc0db0616) (w 0x1bec24640f985ba 0x1f4c4e5430b8f8e 0x15843e147b78e4e 0x36c1908909041e)) (q (w 0x1f2623c888a8ac3 0x1f9648482f70fc9 0xb541678b651115 0x1f223f2c4b50fca) (w 0x29843e687210abe 0x15843f28321052a 0x1122b0c0db009e 0xdb41b4826d0496)))) (q (q (q (w 0x2dcc16a888902fa 0x231416f86910586 0x1f265c2824b869a 0x6942c381390a41) (w 0x1e241a783511236 0xc843e687210986 0x25e433185bb052a 0x206a3f2c1ed0f8e)) (q (w 0xd343f288251672 0x1f963e487c305aa 0x22c04485870c11 0x7b43e787af0fca) (w 0xc843e4820f0f92 0x1a7c3898b56841f 0x55c13186cb00de 0x19944cd819b015e))) (q (q (w 0xaac58e8305060e 0x1c8439a897912d6 0xa5453087cd0f8e 0x1d4c235419b8642) (w 0x12d40cd82d51112 0x98e434880b1076 0x121444482d50335 0x202c434824b04c6)) (q (w 0xfa0cdc20f1076 0x180435e89a50ebe 0x149c37a81ef0a2e 0x25e426181a50b0e) (w 0x1f1c3c487210f5e 0x138c0f687cd0f9e 0x19840cd8321052a 0x4e448d403f841e))))) (q (q (q (q (w 0x266c0ab85ab0b1a 0x148418386f30cca 0x1c8439a897912c6 0x192c3e687c70f12) (w 0xc8414a81a50b0e 0x92e3db84c28273 0x2242c38a950c11 0xa5412581390116)) (q (w 0x83c0cd803f0642 0xfe06d804f0ac2 0x28d44d885491135 0x6e42c3864b0f9a) (w 0xb7c44f86450586 0x224c45084770d22 0x86209cc321069a 0x1bba0cdc185046a))) (q (q (w 0x2bc089844d031e 0x1c4c0cd82af0a4e 0x1b04037891b0dd6 0x1cd4182830702ae) (w 0x7b43e687c70e42 0x1bcc332899b0b5e 0xc8414a83770cce 0x4e440e87ed109e)) (q (w 0x13c06d803f113e 0x4e626286ac81b7 0x141a0cdc44d091d 0x173c29d41ed888e) (w 0x92e0be80fe841f 0x98e0078011006d 0x81a1bbc5111261 0x246a261c1d905c6)))) (q (q (q (w 0x158620b851782ba 0x2b4a2c6c16501c5 0x25f422d46ad8d06 0x180a360c3210556) (w 0x99412e89b10f22 0x29ea3a9c5b50b0e 0xdcc1ca47918b0e 0x1a9c3a88a03082e)) (q (w 0x57428485870dea 0x105c01986650ea6 0x29ec2da8a590cc6 0x1cf21b9c6b30b0e) (w 0xb0a359c50f052e 0x67c49547538372 0x5241fa80648f6f 0x147a3e4c49b093e))) (q (q (w 0x18a415447e58e02 0x1fb63c487210a42 0x1c0628587010eed 0xafc15d815906b1) (w 0x1e144b289290a5a 0xa4c2848a490386 0xc4c123831882b3 0x1ffe39e872a86b3)) (q (w 0xf1240ac44d0f15 0x69c51048178a9e 0x20c63d987c6905b 0x21561c6838b1259) (w 0x1741e082410789 0x1dc2120c02b004a 0x24ae2a5885f86e6 0x2012496c4850495)))))) (q (q (q (q (q (w 0x24ac06d492f8a92 0x24c63e6864a9257 0x623e0c7c10555 0x143c34b485f90be) (w 0xa3c105450d8a1a 0x118249ec0250052 0x25c6156896b8a3a 0x1d9439e851908b1)) (q (w 0x263e2e78b6a92fb 0x25f64c6897d0c91 0xc524ddc2290ae1 0x75416449c98ad6) (w 0x5f424185009397 0x2756143827693a7 0x2b2a4ecc4d70e8d 0x12d433949eb86a2))) (q (q (w 0x2816137804493e7 0x28362d685111315 0x1fcc50dc32d0621 0x1c14d82930eb2) (w 0x81a510c00b0012 0x28343f782ef0aaa 0x2042506c0250052 0x20c2168a2d94f2)) (q (w 0x293619983109473 0x276252cc67f0f49 0x2c0048007089a 0x283440849d9945a) (w 0x243b880190fee 0x2764510800b000e 0x17b413a85e91012 0x1fdc51c85df04e6)))) (q (q (q (w 0x1b0605a86c09013 0x20243d2867f1511 0x20260058009000e 0xcae352873f0655) (w 0x19ba360c44d0d81 0x1cc415f473f8cfe 0xdd61ba83ce93b3 0x2c4048a590cdd)) (q (w 0x1e92404c0070012 0x2c00480070c62 0x404259849a941b 0x1cd43fe8307096a) (w 0x16402e87c712f2 0x191c530834d0536 0x20045c387470642 0x1c0058009069a))) (q (q (w 0x240038a0d0eea 0x20643fd87f70016 0x24b4408405d9012 0x9416682d10fd6) (w 0x941254747804e 0x24ac00c4027804e 0x20640058009000e 0x92e322854f054a)) (q (w 0x14ec26785db0105 0x70c402846d13be 0xaf415d80c50372 0x18f43dd871d1252) (w 0xbbc3b787470536 0xfc0058009000e 0x1c12582ef0ede 0x20641a6800b0012))))) (q (q (q (q (w 0x1e9423b8691054a 0x20e0058009000e 0x1740418a0d0fe5 0x1763fd88090fee) (w 0x1ec2013c2f1004d 0x2c02e80838c5e 0x1c3d280070012 0x279a02ec00b0012)) (q (w 0x404189424b8d12 0xaf23a3c4b7091e 0x19223ddc3550192 0x56c33347f38b1e) (w 0x1b1a0adc355057a 0x78c29d47fb8b8a 0xf02400c2290b9e 0x25a41c9854f08f6))) (q (q (w 0x2d40158025034a 0xae1b9880d0a12 0xbbc494c5511279 0xdcc406802b0fde) (w 0x1c843e686488057 0x24ae23b86448fdf 0x1f343b38b5b08b5 0x1fbc156819f0c92)) (q (w 0x161c3e08329064e 0xbbc2a5893d0032 0x2c004801b000e 0xb4414987e70fc6) (w 0x1fbc156401b816a 0xa4c16880b5034a 0x173c40085708fc7 0x161c2c0880d0ef2)))) (q (q (q (w 0x1dbc2a487e30af2 0x206401588050036 0x204431887751012 0x24003800b00ba) (w 0x1a3c399401b8fee 0x9041b9892e8057 0x121c013802b0032 0xbc40058009000e)) (q (w 0x202440c801b0fd6 0x152442f401b9022 0x2c00480070a9e 0x204400d8082804f) (w 0x6e0058009000e 0x158202ec2730631 0x266c07640838d36 0x8a418c40ed8cce))) (q (q (w 0x1cce11485768ac3 0xef23f1c4170a55 0x2bc36247e788d2 0x1fae0eb853e8d8b) (w 0x1cf23f7c44d08b5 0x27323fbc29f08a2 0x5f41b2480182ba 0x11dc0bf480985ba)) (q (w 0x183c33840f781ee 0x544333460f8ce6 0x136c339414f829e 0x10b42b741518bce) (w 0x152c261480d8932 0x9600d80250052 0x15ba014c4df14f1 0x19c2261c3db0ba6)))))))) (q (q (q (q (q (q (q (w 0x16fc332492d8cee 0xdb40b080f6925f 0x1a5202cc0590c8a 0x3de1b483650c32) (w 0x1c3d8862f0f49 0xaa30cc00b0012 0x279e408893d88f6 0x164348847b0481)) (q (w 0xb1416181e1008a 0xdcc4028811004e 0x2400389e70032 0x186400d805b0016) (w 0x1661b98018804f 0x1c012892910bd 0x9c3d2800b0012 0x18640058009000e))) (q (q (w 0x9e33f8aae804b 0x16e01288191022 0x19ba120c67f1559 0x9042a481e504ea) (w 0x2400d82c30cfe 0x9440c805b0f4a 0x960058009000e 0x1e9202dc0e10595)) (q (w 0x2c004800705be 0x25ea003c0250036 0x19dc3374009852a 0x6e2f289ba8017) (w 0xaa012c5510c89 0xb6c16442418902 0x67c14b82ac8c33 0x20e1328082900b)))) (q (q (q (w 0x1ede1c6838b0f6d 0x145a408c5e10a81 0x5140bf4517881a 0x217e122822c9033) (w 0x562494c13f0249 0x50418a4159859e 0x1c2cd49bb8292 0x24de00389368b37)) (q (w 0x24e2032c00700c9 0x1c4c04939800e 0x268600389a09303 0x168a4f3c00715ad) (w 0x1c54745a3800e 0x1efe00387be941b 0x210201dc0070075 0x1c01c4841800e))) (q (q (w 0x1ee003807a8073 0x1da01bc007006d 0x1c4244077800e 0x1e600380789093) (w 0x285a510c00715e9 0x1c5a54a17800e 0x8ce0038232945b 0x1f22131c00704c5)) (q (w 0x16b44584007800e 0x248c4ee82ba8f93 0x1a4c28342bb869a 0xa3c31249dd8892) (w 0x443da4a398d12 0x296642c800f001a 0x19e4536c5ed0cdd 0xd5c3a086ba94f7))))) (q (q (q (q (w 0x14ea3a0c321064e 0x2a3e2a38a8183ae 0x2caa54ac13b024d 0x5240324ab588a6) (w 0x4fc5774acb8806 0x2b5e37b87de959f 0x168a0fbc25d03ed 0xcdc032425d8ad2)) (q (w 0x8ac2ba4aef866a 0x2bce2bd856295e3 0x187257ac3450b35 0x7e41b24afb851e) (w 0xc4c0ca813b0362 0xb6415a82c30622 0x4f449241f980be 0x2acc0f141f983f2))) (q (q (w 0xbbc2a88208961b 0x2340dc81c310a2 0xb544bd4b198122 0x16044334b1d852a) (w 0x219e04980910af2 0x14aa591c1230939 0x161c5014b2b946a 0x2cce3af84389407)) (q (w 0xc5a59bc5810a41 0x5bc2754b478246 0x2d560d28b2e9697 0x12624f4c97913d1) (w 0x10643004b5787ba 0xd4c332440d881a 0x4c09244198b7a 0x8240c881b496b3)))) (q (q (q (w 0x162c35d4b5b8416 0x1a3c2a7862296bb 0x2442d585b510d6 0x23c1b64b638126) (w 0x259c54b408f8122 0xa4c0d28b191486 0x2cbc42c8851109a 0xbac16f82ef05e2)) (q (w 0x21ac347808f059a 0x1cc038807506e6 0x18bc439408f96c6 0x2b2422c408f811e) (w 0x23c5228862909b 0x216651b8668811f 0x21ba047c08f10dd 0x60c2904967948a))) (q (q (w 0xa4c15f41838a1e 0x291600b8390857f 0x15543188b5510a1 0x2b26039807100ea) (w 0x24c04683c510de 0x142428f83871332 0x21cc4b388630b0e 0x29244284b19947e)) (q (w 0x18fc5648b2f0416 0x1d458c886f0c62 0x244046807300e2 0x218c4cc81990b0e) (w 0x1c651f887312ce 0x24431185d100a9 0x153c04788770126 0x23c43b886f0cf6)))))) (q (q (q (q (q (w 0x15651f807110d6 0x21ba038c9f309d5 0x1ce04788770cfe 0x21aa03ac58702b1) (w 0x23c43b858710ce 0x23448c8054811b 0x1560398a3f10e6 0xb0a039c0130181)) (q (w 0x1e1c426408d83a2 0x8ac2b8408f8eca 0x24e4d383bc8123 0x56614989d90f31) (w 0x270a426c3210c95 0xb4415548518976 0xc843e04863816a 0x219e25b84e68f83))) (q (q (w 0x28b2435c6e30ed9 0x18bc463486f801e 0x3c3df48739192 0x21de02a800d0022) (w 0x443b8496793da 0x276602a800f001a 0x217a2c6c0a50b19 0x9c459641938326)) (q (w 0x272e16d89ca90bf 0x2a3a28bc08b0a2d 0x144450c49ed8bb6 0x28662858af293e7) (w 0x29aa516c8031651 0xa543604a3f810e 0x29ae0188b208d83 0x36a026c65f0099)))) (q (q (q (w 0x843db40db854a 0xfe32f803e8043 0x17c23a0c3290e81 0x20b22f7c5ef0102) (w 0x156441345f18b0a 0x136152804c8f6f 0xfa06dc65f01b5 0xa6c15d403f83d2)) (q (w 0x209e02a886e8577 0x209a416c0e108d9 0x10c104486f84ea 0x2b26021820a951f) (w 0xe42569c67d15a5 0x2bce1e083c307f2 0x3c008800d0f61 0x27dc45147b180aa))) (q (q (w 0x5f42824b198eee 0x2ca61ce846a9643 0x1e2c4464b2d89be 0x250c3578b1916ab) (w 0x2c6622686ed0de2 0xc4418c80df159d 0xa5446488d90596 0x135c4738b190526)) (q (w 0x17cc13982750ce2 0x24143378671085a 0x242c2848631116e 0x19ba567c62f11fa) (w 0x13843d84b198bd2 0x2d8e31786710052 0x2d9626f85e70cd9 0x21ba5b3cb1916c5))))) (q (q (q (q (w 0x2d9c5674b7582d2 0x19bc2ef8b62959f 0x8a42d14acf959e 0x2ddc52545a380aa) (w 0x5041ff84b296c7 0x2d9e4fe849f0932 0x2dde20d83f10521 0x12640a083fb0965)) (q (w 0x2b3a1fdcb77093e 0xec42024acf8cfe 0x1f2445743ab8756 0x142428f43b19166) (w 0x15400682628f93 0x2de6052812484c7 0x12ca5bdc58711a9 0x5040924b7d80be))) (q (q (w 0x22525bfc49f0932 0x20a403a4b81834a 0x2254468885b1176 0x20c4324482991aa) (w 0x2e1626b8a789707 0x2e26318844d1156 0x229a5c5c3f507c1 0x112a5c6c8a90536)) (q (w 0xd440b83c306fe 0xac27e82f105de 0x1542a784490902 0x2e4631e8366971f) (w 0x28025c9c1dd032d 0x198c2468269082a 0x28064bc86fb0cce 0x15c41358b910c39)))) (q (q (q (w 0x161c458831b1166 0x1924503864d0af2 0x2e46318862f116e 0xd9c1b68143126d) (w 0xb7c161827104da 0x168c45487fd114e 0x9725cac0550c62 0x93c188425d80aa)) (q (w 0x89c12e857115d6 0xf7459780650eea 0x46c09083db07aa 0x6da12ec0550246) (w 0x22ba4eac19113aa 0x65c5c981b9107a 0x18c433988b913aa 0x25434b49d5844a))) (q (q (w 0xe140d487750dfa 0x7ac1e3820d032e 0x61c11a81b90726 0x180c4a989590332) (w 0x1e844cc8a970a56 0xe2c3c48a350f5e 0x2e0c3e687cf070e 0x20845c48a071406)) (q (w 0xec42c0850b0fe2 0xdcc45c85590bf6 0x18c431788b7115e 0x1b3a0f5c4f10353) (w 0x2b4085832509ca 0x1a6c4ae83cf021e 0x246c3868749153e 0x8d4219825906fa))))))) (q (q (q (q (q (q (w 0x1804301838b030a 0x142c50187290a42 0x1f343c487d10b02 0x254c3e386fb0f5e) (w 0x281c3e787a112b2 0x29e418e85ee846b 0xdf60f585fb0ab2 0x6a42f684e1165d)) (q (w 0x7ac1be842d0c62 0x152413a896c8353 0x10b40d485ef0bea 0x15642fd81eb06fa) (w 0x7ae5288a068353 0xdf639e87d90cd5 0x16ac0f543cf869a 0x12d4318862f116e))) (q (q (w 0x18bc0f588b689cb 0x2cba367c4b50c62 0x1bf631884cf0996 0x13940d48b6b1165) (w 0x18c436785bf115e 0x2e3c272c6311172 0x18c40d488b30d1a 0x1ca623b846a8d9f)) (q (w 0x11ec235839313e5 0x6a445985db115e 0x19243e68a3509ca 0x18bc45b85811172) (w 0x18c4ea4b898c62 0x2942598b7f0076 0xe6424c849f0282 0x12dc235846d1156)))) (q (q (q (w 0x16fc4a981eb078e 0x1f3451a807d09ca 0x22b432487cf0f42 0x18bc45b85810d9e) (w 0x11ec31888b91712 0x6a44598b6b115e 0x29a367cb890c62 0x81a4eac0dd023e)) (q (w 0x25445034b8983a6 0x1adc24f83c712a6 0x16fc31788b703d6 0x59445c8921115e) (w 0x1b3c235839d165e 0x139423d846d0c62 0x261634689848d6f 0x2cbc0b086b7115a))) (q (q (w 0x11ec236846b073a 0x139431881a91166 0x19ec33844e58d9e 0x18c40d488b309ca) (w 0x13845468b2e8d6f 0x6a4459867b09be 0x6a631884e50d6e 0x19ba272c20d0ac9)) (q (w 0xdcc45746b78cf6 0x1b1c3ae84f10872 0x13ac22c83eb029e 0x214c41084e71686) (w 0x22dc331866704d2 0x1cfc45c84b50c5e 0x1e043e687670c62 0x19243e389790fa2))))) (q (q (q (q (w 0x1b3e318862f116e 0x229c5c9c1d513f1 0x168c45487fd009e 0x22ac26a84d9165e) (w 0x22c427186cf089a 0x19243e389790352 0x22dc39f88b9096a 0x2e52367c6310c5e)) (q (w 0x1b3c45686fd0d22 0x22c432487c712f2 0x1cfc45c84b50352 0x1b3e318862f116e) (w 0x13d40bd89e70c41 0x26345c844f580aa 0x22c43468b950fb2 0x1cfc45c84b50352))) (q (q (w 0x22dc36785871166 0x8125c8c6310c5e 0x13c2a8861d0c72 0x9ac11488a91722) (w 0x161c459873f04e2 0x15c42d3862f116e 0x6a445886cf0af2 0x1a3c4594b918c62)) (q (w 0x1b3c31788b70b0e 0x14944554b958c62 0x1bec198806507aa 0x88c18d864d0f8e) (w 0x18bc45b84b50626 0x2cbc0b383c70ae2 0x15e42b784251722 0x18c40d488b10d9e)))) (q (q (q (w 0x154457d442580aa 0x1cfc21288a9009e 0x1b3c2c388b30af2 0x1bf4318862f116e) (w 0x22ca212cb951722 0x22bc45c852586e6 0x1b3e2f285e90baa 0xc4c147804f1151)) (q (w 0x2634326831b06d6 0x1a3c45c86630fb2 0x1bf42d584b50ba2 0x1b3c597816702c6) (w 0x18bc45b81a91162 0x58e3188425085a 0x161c52984e11171 0x1b3c59781631166))) (q (q (w 0x12d421285ab085a 0x6a4458862f116e 0x109618e81638c62 0x22bc1b98a791171) (w 0x18c431788b7084a 0x1134455442582c6 0x2e463ec89228dfb 0xd3414d873d1311)) (q (w 0xc4c0c088a91662 0x1aec00388a71082 0x4ac08b80e101ba 0x90c1ef8065165e) (w 0x186c30e844504d6 0x1fc441082cd0c72 0x253c45c850910a6 0x11b421288b30a9e)))))) (w 0x11ec2358399073a 0x22dc2c8858f02c6 0x22c42bc85710c5e 0x262602a86310352)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,8191340760960827867280),(4,32644797429122588878479401),(5,140204713058542),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,1062978720179380399),(14,17716936713),(16,20855925909872747059740678),(18,9445854494552153850025),(19,140204444156073),(20,17114800335),(21,136905372663992),(22,1333096279584350215),(26,92369178460297),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,8855247873136459685929),(32,17717067785),(34,1080961229026328744),(38,1008898684031033397),(39,1144037462735388731),(40,208915598368813),(41,15089778950057228369924),(42,145),(43,77380144830941916288123055),(44,72542707243241762295095399),(45,12282282143),(46,131404190310554),(50,112161730035856),(55,14942214005766452543494),(56,1585407272539660320),(57,98966986522773),(58,2535581006037317224051904484605958),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,15786022664454862465661105825210482692),(70,101167352062115),(71,27985281092),(72,1071986469458370723),(73,886430357797319781767518675042),(77,22817759300),(79,127242468005662085500534803),(88,11363460092572981239833),(89,4259959620605676836568078430114822400486981636),(92,10182836931263069331474),(96,98966516703378),(97,98966516727957),(102,1252017190694215698),(103,118479416146543790858043398),(106,12282224793),(109,1080956278068961333),(113,819742003801809042),(115,11437553315291949621270),(116,1603350193733214249),(117,13208440770558865891363),(118,7748194934382456952470509958856710),(123,628949711434243423717796806816),(124,972878135564640404),(133,12765570287405265018909),(150,111232391533909935881830440),(153,1333096279584350225),(154,1891580569482674205),(156,9445872500154771898554),(167,210015244001311),(168,140203504918735),(169,93694038668630720082337819),(172,13245014476742717653014),(173,115463853326510728799469599),(177,16711934004),(185,101167352111267),(191,1008894837821505688),(193,195720317820963),(196,10920724722354997215240),(198,15503991006),(199,1769969080590188548),(201,102266259726501),(205,190221820583962),(208,1071983718196240559),(209,1612349146650714147),(212,16710983732),(216,94569275629730),(217,98967322140834),(218,98967590576290),(219,98967590600869),(229,10847144907794660253730),(230,120960977551519),(241,819750800968704162),(242,1035923583082487970),(243,1035927981531652258),(245,572025879535640670),(246,77380144799410672119685280),(247,1603343594918682665),(251,1720444884227596335),(252,846779546565255325),(263,1085496718383702182),(281,69822808711140571769716880),(282,2535581008154745378435267364438020),(284,15503401110),(286,213860246675522),(288,136905372737720),(293,1139543209493856425),(302,71032472490597289571868724),(305,113261375897751),(317,4103490942438558604681512558470662736918396932),(319,1369121227842879528),(320,1369155862660497452),(328,1080987069898670284),(349,945879890288338208386951086135),(351,11437233557519181594646),(363,1932097572764778528),(381,2892123),(389,1715923141182242890),(398,16711999710),(405,188185324230183448801647394820),(419,1896077572711030825),(428,12550774938),(441,69827377897575),(442,12175256455500821782597),(443,1612350796187099174),(446,38387453497865138430525490),(452,215509514117186),(456,13691822274),(458,179225630400578),(469,8707854107422429339785),(470,14899880086),(472,8855491124149307170868),(487,314470019054511214022663528498),(492,1058459725174702275),(500,7343049350197241128486661276581930),(509,9298240000220385206481),(518,1657386792527847503),(519,4612122919273658540085),(524,1720444884227645487),(526,1391682111429992518),(530,16711032884),(538,1657386792662081613),(539,9408915964909761839248),(540,1513271052884099148),(549,14832672962),(563,187473309876274),(609,1085497268340744399),(626,13356212885382383886434),(631,193520556818449),(632,16712057063),(634,633898146676455130864331128993),(646,1751954682080706564),(650,231454378844210),(651,14462675240287337824262),(658,8855247873140889280564),(659,1387141124380196893),(687,11363464594523139940377),(688,129205167055002),(710,100065961246871),(717,1139541013624488080),(720,138554573168874),(721,130857655820463),(723,12080996517),(742,1117019159948812395),(759,1144046262788374758),(760,195720250826797),(766,1878059875398467634),(767,14056689230934203318292),(775,140203907686622),(780,100616656699542),(790,237501088940082),(807,196271215050812),(843,14351864145614343290884),(844,486442641329258516),(845,14499438098204019703812),(846,14499451609002901815300),(847,14647012050793696116740),(848,15973802150),(849,14942159955973048942596),(850,14794631044877875544068),(851,15089787958356128956422),(852,27985420396),(853,197370860912734),(854,2089185),(855,3514709),(856,3547433),(857,229253677752355),(859,140204444623086),(860,3252489),(861,14315015698961427202052),(862,14499483139698522718212),(863,14610163604140780027908),(864,4612095878432830169113),(865,14942204997467551956996),(866,130869245478029966314749971),(867,14351918195407746891782),(868,15503990879),(869,14610172612439680614406),(870,15495535255487798001684),(871,8818602112113389314100),(872,846777896760844448),(873,130869835760325128897200163),(874,1724948483855409222),(877,9445872500154771898528),(878,2547993),(879,3449113),(880,208915598368797),(881,3547417),(882,3186971),(883,563009333559541840),(884,9445818463007429755053),(886,233103042428978),(887,231453774987314),(888,235302065684530),(889,1720444884227678255),(890,202317723713553),(891,3514715),(892,3547451),(893,3383643),(894,119858847703092),(896,4169446090902021226537),(897,15503646873),(899,3449129),(900,1724940787072729136),(901,120409073991827),(902,3219755),(904,1607854893543809118),(906,3416379),(911,3416373),(912,3449141),(915,3547445),(916,136904298971334),(918,3449143),(920,3547447),(921,1071985917487964335),(922,3383611),(923,3416411),(926,229254751731762),(927,17114800366),(928,20770729053268071102268319071845089284),(929,127558852591727),(931,104579020214680094220443730),(932,3219787),(933,572019282264440900),(935,3252551),(937,12349530151),(939,3318091),(940,873800593164091450),(946,3416405),(947,3449173),(949,187473309950002),(951,873790697559441448),(952,1035934577795940454),(954,873797294629208116),(955,1603343596931948585),(956,1053948976305422442),(960,3514721),(961,1144020968852832382),(963,3416421),(964,3449189),(965,186922480082969),(968,24764194929),(970,197370860912702),(971,3481959),(973,3383659),(974,3416427),(976,3481963),(978,136352462291090),(979,486442641329111076),(980,972885280779018311),(983,3481969),(984,1135020367473262716),(985,227055728476210),(986,873798394140835894),(987,1603407919570575428),(988,130857655943341),(989,93696436745360302324047897),(990,9298240007917838893258),(991,1071983717927633042),(992,37782916625420250870333460),(993,4612194957624632320041),(994,1071986469458288813),(996,195720318345284),(997,8855509141296394911912),(1002,38387564232380472663433271),(1003,12349530259),(1009,13208364209366475989071),(1010,486442641329258546),(1011,8228220748756335911048),(1012,93997598262078939068661795),(1013,8781695141206178521257),(1014,15532644931812305838116),(1015,22817759252),(1017,25502392397),(1019,229254751510547),(1021,963155738054457713162245505030),(1022,1720444882952609847),(1023,170980635459634),(1024,235232183842255729255432454150),(1026,1387139475112747028),(1028,1013413282533736601),(1030,8707921669664318021834),(1032,1148547113099509926),(1034,186923084062745),(1035,9187564034978769043592),(1036,1008927823371681944),(1039,131957099831405),(1041,195720318378052),(1043,113261375971486),(1044,594280738954618916048625680437),(1045,13135225823437870047300),(1046,122060287697055),(1047,1004404981955256466),(1048,209463542431794),(1050,109411956125732189210689610),(1052,1144042956669296749),(1054,1612358492768493606),(1056,118760276246674),(1058,132507124949190),(1060,8892402629445491589264),(1062,1711436585125765173),(1064,1720444883556900943),(1066,170849024859902946555495235588),(1068,1616862092597116990),(1071,102266125508775),(1073,11363464595622852968473),(1075,1585336894333083728),(1077,2793753),(1079,131405465313438),(1081,12214829110),(1083,1071983718733037726),(1121,1053942376752324662),(1162,118760544854169),(1163,3121509),(1164,23958888556),(1165,14462598659850004201478),(1166,1582191371073917402547305542893572),(1167,2089281327771555914135819929124868),(1168,15503966424),(1169,1720444884026351671),(1170,12550840474),(1171,1148547112361484495),(1172,851282594758877330),(1173,1153058409375604920),(1174,140204713058526),(1175,1720444883825385534),(1176,230905831325756),(1177,1582216129875072045039775274549252),(1178,13288808598),(1179,8781708628913437245584),(1180,1139532216457855120),(1181,3137877),(1182,16712081592),(1183,93695551328666912121307177),(1184,1008898681950609445),(1185,3481957),(1186,999920078253678739),(1187,2231320101671041938953527892525097),(1188,272379151208766884959312298022),(1189,846779546028318874),(1190,1067474072664383642),(1191,1148554810352296158),(1192,3121515),(1193,1630371791967707210),(1194,1085496718316355754),(1195,1121523314097201315),(1196,1630365194897940522),(1197,1139534415682797725),(1198,1342104578082299938),(1199,15503966358),(1200,141299929243814),(1201,195720318345252),(1202,3383655),(1203,1071984270166573214),(1204,255045269358160792482652389396),(1205,186924291891220),(1206,15571148966),(1207,4685954936513512489010),(1208,102770058352516034199961620),(1209,11400367093718708535338),(1210,195719982514212),(1211,140202431004822),(1212,3383679),(1213,32644797429120939409686569),(1214,229256563671090),(1215,3025518258807913087001),(1216,139101912670352),(1217,1058467972921188506),(1218,9187564039927511056544),(1219,12282405014),(1220,75264413835522188369518644),(1221,33249260510079333622497321),(1222,3416445),(1223,16175161575),(1224,16711606422),(1225,129207314800794),(1226,169881123831858),(1227,16980074650),(1228,1603350194404778020),(1229,210015244378174),(1230,127008492945558),(1231,127005875265686),(1232,1139543212781961360),(1233,123709756735638),(1234,210015244394575),(1235,1612398075388420194),(1236,194072326029406),(1237,15973810407),(1238,1153061707843354831),(1239,140754603008207),(1240,1612358493171146790),(1241,196819494158374),(1242,196819964190790),(1243,1612358493171146822),(1244,3121493),(1245,121508585619613),(1246,77380587593332631719747760),(1247,4611956265194912890916),(1248,3137893),(1249,1720444883556876367),(1250,25502392433),(1251,28186746993),(1252,8744815148463807750298),(1253,100617059377302),(1254,193137688850243785514731831302),(1255,3137917),(1256,25703719020),(1257,1153045214564941977),(1258,120407194763411),(1259,1860056472475123774),(1260,1035941175671111782),(1261,128651249950725),(1262,1085491220020134048),(1263,132506722296015),(1264,122060287893654),(1265,70124486727690471777525896),(1266,9445818463007429755055),(1267,1085497818096042128),(1268,227065191194718),(1269,1720444883153936415),(1270,132506654728361),(1271,9445746397715199426713),(1272,1153024870512320663),(1273,1612358492768493638),(1274,72846340961485181808869520),(1275,140754199847065),(1276,12282306726),(1277,1085495069048692899),(1278,1663173),(1279,57491281268285435705404506314727538692),(1280,562167573919715776909369585446283225726982),(1281,68727060840516),(1282,1080995314088116392),(1283,25502392427),(1284,15973802153),(1285,1603343596932317252),(1286,1139534415615328400),(1287,38387453335714659312222246),(1288,196271215042620),(1289,205521017735412419855581757444),(1290,9445579743086698168480),(1291,72846562340409221231902864),(1292,1630365194897940554),(1293,12550840490),(1294,210563725279268),(1295,70730351788226115544473747),(1296,1071985916481134736),(1297,1044962120432017571),(1298,1071983718196240547),(1299,12986944728737794744345),(1300,9335137999664952508592),(1301,1720444884228071518),(1302,569483248557709473859642834972),(1303,972891881875767367),(1304,25502916733),(1305,1612349146650828835),(1306,3449191),(1307,3137895),(1308,9335137998565172445353),(1309,14130485214428430483494),(1310,33249260510079333622521897),(1311,23575750731575332442406918),(1312,13208364209366475661353),(1313,11363446580124630417433),(1314,13691822243),(1315,195728975347780),(1316,1603340847884443689),(1317,1612350796187099206),(1318,16980074666),(1319,563003286043983904),(1320,209465488818270),(1321,572025879535648862),(1322,25703718972),(1323,628946084214071732560241180846),(1324,927841590474686518),(1325,4611956265194912890921),(1326,3121511),(1327,1053937981860438183),(1328,208915598368821),(1329,28186746940),(1330,70730351788226115544768659),(1331,208915598811243),(1332,17114833118),(1333,2089281327771039405301756061679620),(1334,140754603008175),(1335,4685981958111276613694),(1336,4685981958111276711986),(1337,8523395668385687912600),(1338,140203907670238),(1339,1148554809949610206),(1340,17114800350),(1341,140204712976559),(1342,563012083211141200),(1343,195724143591527),(1344,1071984270166581417),(1345,128656686538949),(1346,15705358435),(1347,1117005968963780752),(1348,17181958303),(1349,102266795630643),(1350,140754603090095),(1351,8560118009301034123417),(1352,11585127268431583174682),(1353,15503646889),(1354,981873240057274514),(1355,196819964190758),(1356,1085498367651094704),(1357,1153058408301527209),(1358,8302034752695648379030),(1359,1769960285570908164),(1360,123156108107928),(1361,17114710235),(1362,14497136735),(1363,14497112214),(1364,129205234262179),(1365,1720444883825385566),(1366,140754200363192),(1367,140754199969961),(1368,140203505017054),(1369,103366643736739),(1370,14647124667723489001476),(1371,12080865429),(1372,1153058409375269017),(1373,1071983718196175011),(1374,129205234262191),(1375,1044962120431952041),(1376,1153045212282880157),(1377,9445818464106941358256),(1378,1711436585461702716),(1379,138555109646523),(1380,8560118009301034107033),(1381,1067474620406661264),(1382,1720444883153903647),(1383,140204444532860),(1384,208915598319645),(1385,17114800353),(1386,129205234262189),(1387,3137883),(1388,77380144799411771899748512),(1389,122608164495519),(1390,1153024871049175195),(1391,7969822195093433688212),(1392,71939757236704607144108230),(1393,1062978720179642575),(1394,9445818463007429746864),(1395,9445579743636118282393),(1396,7969822195093433688214),(1397,131403384914083),(1398,1008928922883293336),(1399,918838240383246480),(1400,1062978718233223331),(1401,1044953874094899336),(1402,1139541013624758416),(1403,1044957723593662600),(1404,11437260581316170539046),(1405,9445818464107210014889),(1406,2842965),(1407,195718640074773),(1408,11363446580124630458393),(1409,4058747612061388652585),(1410,1135044005563695158),(1411,12064467880474358890500),(1412,210563054059570),(1413,38387010757986372278476850),(1414,6936818044912346136743),(1415,4605253625684767295239665535438140985753780228),(1416,1878054926186668085),(1417,1724932538856071223),(1418,21103076649220553042591711637287256068),(1419,228706942304350),(1420,140754603040943),(1421,13208440772759499759657),(1422,32644797429122588677054489),(1423,12349530265),(1424,9445746397715736690841),(1425,990912328102273171),(1426,122060287697049),(1427,9445818464107209818285),(1428,14899937487),(1429,1896075923175522374),(1430,17114529999),(1431,927840490963058740),(1432,1751945887061426180),(1433,1765472632016846924),(1434,1499289),(1435,1603350194002083876),(1436,16711606425),(1437,16980328538),(1438,1612398076529352807),(1439,14093884491596093153335),(1440,107605761513880960587153444),(1441,1720568580225638479),(1442,128657827389637),(1443,986391685037899923),(1444,130857387450534),(1445,1585320401456848921),(1446,1153044112771252383),(1447,1387141124581662749),(1448,1071986469458256035),(1449,1121523864524325000),(1450,12544920960799798345781),(1451,1058467972988494019),(1452,837759151493054619),(1453,70124486750212318741995656),(1454,117269973957713831009583108),(1455,16644915299),(1456,14899421334),(1457,34156102471269691221917746),(1458,140754603040975),(1459,1135030266299637957),(1460,118789505801816912536059908),(1461,16175186151),(1462,22817447955),(1463,229256563482677),(1464,74961001748459372992938128),(1465,562982392772861993),(1466,1076482920313839767),(1467,131956429430987),(1468,837756402579759255),(1469,1080966173539803194),(1470,1135030266232406189),(1471,8191340768108593004690),(1472,837761893560393765),(1473,563009333626552370),(1474,17114800347),(1475,38388006895682099480059957),(1476,70126220762165797121712264),(1477,1053963822665654466),(1478,837769598329061427),(1479,1153058409979584734),(1480,1873567271356948535),(1481,12282355881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb415e82cd0055 0xd3414d89230fb6 0x59445383191152 0x1b3c2b68b2f01c2) (w 0x22e431788b70b56 0x22c421288b3129e 0x11b406286310352 0x58c23d846b073a)) (q (w 0x2e56102804e8adb 0x22cc2b689890055 0x15b623d8631084a 0x11344548b131245) (w 0x127c42088ab0456 0x3840b280dd114e 0x15d42d586cf165e 0x22dc2bc856d0ade))) (q (q (w 0x253c45c85090c5e 0x6a445884251166 0xe641ce846d0c62 0x15b60b1847b08d6) (w 0x8ac4bc89231151 0x192445388410f8e 0x1b3c59780e101ba 0x22e431788b70b56)) (q (w 0x22c421288b3129e 0x58c23686310352 0x127c37e8b828d9f 0x58c284862f116e) (w 0x99c36546fd8c62 0x1a7c16086651336 0x1144227872d12f2 0x19245c187cd0f8e)))) (q (q (q (w 0x22a4133c34d0536 0x229c42081810456 0x20840a680e101ba 0x18bc45b88530fe2) (w 0x22cc4a788b90a12 0x18c40d488b1084a 0x26260b1846d018a 0x187431c868d1729)) (q (w 0x229c14d86fd0ad6 0x22a43ba80df014a 0x8a4113827104d6 0x169c3678989165e) (w 0x22c421288b3129e 0x58c23686310352 0x266c566891e844f 0x113c39689790582))) (q (q (w 0x2e0c45687cd0f8e 0x29424d84a50c92 0x22dc42987f1012a 0x253c45c85090c5e) (w 0x22c40b184251166 0x15ae06286310352 0x13c367c2f315bd 0x1bf62528145028e)) (q (w 0x4ec3678985009d 0x18c437e849b156e 0x6dc171802a8dfb 0x163442081db032e) (w 0x1bf42cb846d014a 0xe741cc859507be 0x15c44f3857708d6 0x22c44a7847b0baa))))) (q (q (q (q (w 0x58c21288b30352 0x1a7237ec0550c62 0x2a7c5c184590546 0x229c1a6856a8d3b) (w 0x604150877501be 0x27ac5a1891b0d3a 0x1f443b389790f02 0x192445687cd0f8e)) (q (w 0x208437e849b094a 0x18bc45b88530fe2 0x11b44a788b90a12 0x16541ef89e704ae) (w 0x89c2ea85770ae2 0x11ac1ce83990ada 0x1094459854f02c6 0x18c40d488b108f6))) (q (q (w 0x1c18b456b80aa 0xf7c2b588a904ba 0x15c42bb85970b2a 0x89c0d488b10baa) (w 0x11ac1ce83990ada 0x1094459854f02c6 0x97602a847b0c62 0x2104454818104cd)) (q (w 0x59406e88a70632 0x974597814d01c2 0xe741cc856d044e 0x153c236846b018a) (w 0x214c3f8882108f6 0x22bc284862f116e 0x1094459894f1172 0x18c40d488b102c6)))) (q (q (q (w 0x10c42bc86e682c7 0x22c2113c6230c3a 0x22cc0b181a9131e 0x1da0b1c631084a) (w 0xa341b741a981ba 0x99e279836a84bb 0x154c31244258ce2 0x15ae2ee866c89e7)) (q (w 0x2a3a2b6c1631169 0x5945bc466d8aa6 0x1b9e2f686728d3b 0x25b237ec0df0595) (w 0xe0c1ef47758a9a 0x1a3c01243df8846 0x443ac402585de 0x1d6602a800f001a))) (q (q (w 0x15d42b782730459 0x16d442c89b08fe3 0x216651b8a969043 0x9d40f146698cd2) (w 0x25b60a0869c929f 0x261624f89770932 0x11f40714989884e 0x15c2547c46b08e6)) (q (w 0x2bba589c0550b36 0x21bc1654aef80aa 0x13745434b2f8cde 0x2dc2543c05509b6) (w 0x2c7a5b8c0550022 0x93c0da42e185c2 0x2cde2858b3696f3 0x44007803b0a7d)))))) (q (q (q (q (q (w 0x14fe02a8827001a 0x2b6c249800d024d 0xc4c3388273085a 0x19e4337865d0622) (w 0x46c0324b9580aa 0x15418883130446 0x113c228891e972f 0x2e6e11f832a9733)) (q (w 0x24da2cdc0550b35 0x154032493780aa 0xd602a803480cb 0x24e221bc055086d) (w 0x1544c0493980aa 0x268602a89a09303 0x279a4fac05513e9 0x15450649e780aa))) (q (q (w 0x4602a8010941b 0x3a006c0550019 0x154424400f80aa 0x288602a8a209093) (w 0x8ca50bc055142d 0x154003423380aa 0x2b2e02a8aca800f 0xc4202ac05515e9)) (q (w 0xf244994af5843e 0xcec19c80648793 0xcc41978064973b 0x16fc355883c973f) (w 0x2e8619c8ad48d57 0x126408d83d500c9 0xcf40324ba38936 0x171c3fd433d867e)))) (q (q (q (w 0xa2c0a280648ff7 0x2e96177836706d2 0x13b25d3c26d0089 0x17b413149a99352) (w 0x7844b34ba98bd6 0x1b8c3e94bab8a76 0xe9c006803a8dc7 0x139418847d3874a)) (q (w 0x17642ed826289cb 0x17942f18262975b 0xb1e13182c6975f 0x1e0a5d8c0df08e5) (w 0x19725d9c00d0022 0x21bc29e4bb59302 0x2ea45a48036976f 0x16e02d82cb0dfa))) (q (q (w 0xea5a4c0e11751 0xa1c1014ba9874a 0x2e2ef800a9773 0xb2606c82dd0591) (w 0x2d244cf8ba908e5 0x14dc37e45df8ce6 0x14de2ef8bb10ce6 0xb2c02d84691575)) (q (w 0x137c413405b83c2 0x27f41df45df89c2 0x6be0d782b49693 0x27ba06ec0dd08e5) (w 0x6b45c449ef8892 0x2ec61f883849713 0xd9c1b582dd02fd 0x12a425189970242))))) (q (q (q (q (w 0x8225ddc9390686 0xdb25dec28f0a8e 0x14445b14bbf850e 0x7b634981ec96c7) (w 0x14b25d9c00f1765 0x246a2e1c1c10b86 0x2c821a4c3490696 0x59418c434b8d26)) (q (w 0x1941ea88489643 0x244c3a589049783 0xa2c12a4bc39216 0x22e403a88ca978b) (w 0x21d442388a511fe 0x2f260e186aa978f 0x1eda2e6c5cd1205 0x23ec487892f1382))) (q (q (w 0x14b25e5c9111206 0x13c46c4bcd8a22 0x2f4609e8124979f 0x23445e9c37311a9) (w 0x2f565e7804f11b6 0x22d25ebc6930c41 0x13c46b4bd9807e 0x24142bd890a97b7)) (q (w 0x8940cb4bdd903e 0x2f861b9890897bf 0x242a5f1c81f0c95 0x3fa505c9051416) (w 0x2f96052858d17a2 0xb12051c0a317a1 0x1274091863d006e 0x2f9e26a801097a3)))) (q (q (q (w 0x1ea5b8c00d16e1 0x19aa5f4ca830702 0xa541834beb8b7e 0x2282183c8d7116a) (w 0x2f6646b891117b2 0x16325f6c5f510ed 0x2fbe239846b08fe 0x12624a3c2cf128d)) (q (w 0x23ea5f4c94517d2 0x2f86488890f17c2 0x2fc62a785490bed 0x28a25e3cbc71219) (w 0x280c4844bf3851a 0x13540074bf5921e 0x2fe6252806497ef 0x11aa5fdc04f11b5))) (q (q (w 0x88c2ba4bfd89ae 0x240c2858bf497ff 0x10be263842e97eb 0x300647c85bf1201) (w 0x30042da85af11ed 0x300e00681249803 0x22da602c2890c41 0xd345e54c07834a)) (q (w 0x23225e5c8d7118e 0x231a604c8d9069a 0x2f2c4884c0b869a 0x303634e846e9797) (w 0x16043fe89c11045 0x235c481890f118e 0x28e0b380a29383 0x127403083a91819))))))) (q (q (q (q (q (q (w 0x112c1dc839113fa 0xdc0ed826282cf 0x2e320edc2c50586 0x2d4403b4b8d9516) (w 0x1264051849c96a3 0x47c5a880648147 0x5dc4ee4b51822e 0xea41dc8bfc981f)) (q (w 0x30461b988c497fb 0x1262609c4c508d5 0x245c4264c1593fa 0x245e08f8076909b) (w 0x305e46a8a611165 0x2d4603e85f716a1 0x276400780591765 0x2b7a02cc00d0f62))) (q (q (w 0x1ff446047b182f2 0x1ff446a49d991a2 0x2ece4ec85b5118a 0x30662b782730ae9) (w 0x1efa050c0a1006d 0x231a43bc8771576 0xbb45504c1b8536 0xd9260ec36706d6)) (q (w 0x4fc56e41fd83fa 0x127426d8a8295bb 0x136424d4a838936 0x18625a8c07f16a2) (w 0x95230cc0370072 0x307e10e82838506 0xdaa406c3db1019 0x198a100c0f70402)))) (q (q (q (w 0x29401b4bb39766 0x5ec34e849a9843 0xee426284ff08e2 0x180a27fc3b70752) (w 0x209c1634c238afa 0x28de51b8922858f 0x295a414c8291151 0x248a52bcc19101a)) (q (w 0x16d4169834d1476 0x224443d88a70386 0x224606d88b3115e 0x16d449182cf1475) (w 0x22dc4648c090386 0x236447e890b1146 0x22444144a3b971a 0xb0a414cb8d1476))) (q (q (w 0x1dc02c489183c2 0x17da51dc07900f6 0x3a612c56f1832 0x89450d4bdf97be) (w 0x28443db4c27801e 0x73426a8c269423 0x27f459187a50932 0x309e225863102ce)) (q (w 0x2bd2614c22b0631 0x1dc5f64c2b865e 0x228a616c07900f6 0x2bac2f94c07980e) (w 0x30be338866f09b6 0x65a528cc0114a1 0x1d2c3c1421f843e 0x3a00cc0190ef2))))) (q (q (q (q (w 0x1354618cbdf03ba 0x6dc25a84d70032 0x153459181cd0932 0xe1c1c889fd00c6) (w 0x150200cc167184e 0x1c22619c429085a 0x62384ca2b0b5e 0x27f459140198a8a)) (q (w 0x1e9261ac1670f4a 0x48418c4c379646 0x30d4115800f1873 0x59c00c8ae30036) (w 0xfcc08d80648033 0x30da571c4990936 0x30d60b38be9168a 0x30ee4818a11121d))) (q (q (w 0x198a615cc2b15c5 0x25e44158c3d9802 0x20ae3e687c70f12 0x2fde188822517ed) (w 0x2f0c4158be30636 0x73419984b5070e 0x30d45fe8c2b168a 0x2f7a415c1670032)) (q (w 0xc4455985a709aa 0x30ac5a281cd1056 0x20ae0b38c35184e 0x2f0e0b38c2b1869) (w 0x28464838a111225 0x641c3831b1875 0x2d140e68c3517ee 0x197200cc1671786)))) (q (q (q (w 0x20ac5e1c3330d12 0xc4200cc01902ce 0x59c5d18223065e 0xc3c2ba482b8032) (w 0xfcc5cb430f893a 0x2aa400c8167186e 0x1925fec01902ce 0x125c18c82230662)) (q (w 0x20ac18783f3061e 0x665fe81670032 0x62415c4970625 0x152451d4bfd8a9e) (w 0x644158c2b9646 0x135c5fe81671552 0x20ac56a8ba29057 0x20ae00c81670c5e))) (q (q (w 0x20ac0b389fd061d 0x2f445e487b49057 0x1de43c187710ede 0x1dbe2a185511646) (w 0x2fdc3b8cb451855 0x135c5a281cd0a9e 0x2fa457a8ae28ef3 0x640b3862f0ef2)) (q (w 0x1dbc3b847799056 0x1dbe26b8b45096a 0x1e244c68be31415 0x300433187db0fb2) (w 0xe1c5fe8a851422 0x20ac18d8549096a 0x2a323b8c0190ef2 0x15540db47838cf6)))))) (q (q (q (q (q (w 0x152431b8c2f049e 0x1dc426d800f0f06 0x73400c8c270ede 0x59c3bc882b168a) (w 0x6660a80190c5e 0x7344068c190021 0x136e5cf825482cf 0x2f9a3b7c1e31865)) (q (w 0x86c14147718436 0x208a3bcc32f0507 0x1c4648189090e22 0x1923dac21b0621) (w 0x135400887b5071e 0x12740e68ac70236 0x1c42415c0190702 0x1c4648189090af6))) (q (q (w 0x19419c87710621 0x127408d882b039a 0x641c780190702 0xb6c4e089108ee3) (w 0xa24008482b86ca 0x270634984c706d6 0x154c5ed82d91795 0x3de4e080f70a8a)) (q (w 0x4ec0e68929070e 0x59c24e8015105e 0x270600c87710702 0x131c00882871055) (w 0x1a54100482b896a 0x2e9c2a042019056 0x13fc34a836b140a 0xdfc1c382010aae)))) (q (q (q (w 0x20bc09d805f1252 0x59c0e689c1002a 0x641c0849d0ee2 0x1c44488420189ae) (w 0xe1c34484b509ff 0x59c494865d0cf2 0x1dc4100849d039a 0x80600c8381002a)) (q (w 0x7f616d81fd13f1 0x641c082010931 0x20ba2a0c54f0403 0xa241b5469595ba) (w 0x2e7c14180648e23 0xc4413583668507 0x1dc41c78b9e8ee3 0x8045f386370c7a))) (q (q (w 0x20ae00c8381039a 0x424e0c42d0be9 0x141a505c4d509b2 0x20bc34a813b0c86) (w 0x541db849d0d22 0x18c45ea43b78702 0xedc2aa85490c87 0x20ac2a080190402)) (q (w 0xdac502866e876f 0x17c09d85550cfe 0x2a0c26e882f1252 0x80400a882b076e) (w 0x150400c838102ce 0xe04100862f0932 0x4ee22580198032 0x642488c191415))))) (q (q (q (q (w 0x2e7c18a42018276 0x136418980f68703 0x4ec249838709ae 0x12cc0a481450402) (w 0x3de00c83ff098a 0xe1c07b84d709fd 0x252a07bc201096a 0x3d423743398672)) (q (w 0x26041b5836715da 0xdfc1ff83b90d12 0x282c14284a30952 0x6407b89390276) (w 0x12d41c384fe81ef 0x3de10084d701ee 0x19041b2413b8a9e 0x5244dd826b06d6))) (q (q (w 0x24e20a2c4b3028a 0x190a0a2c1450672 0x11bc13181450c5e 0xee41d485550a92) (w 0x131426b84d509b2 0x6424983ff0276 0xa3426d401981ee 0x2e7c1118aa90366)) (q (w 0xec01b847081ef 0xee41d4846a8277 0x48424f40198032 0x27cc48141458022) (w 0x18c5be420191f6 0xce61eb8010850b 0xa0636387170501 0x2fe21d4c5d50b45)))) (q (q (q (w 0xeec28043b78942 0x1c18944db8a06 0xcbc559821e89ff 0x136e1db84da843f) (w 0x12ca27fc35909fd 0x127c1db814907ea 0x48c4a283590626 0x190616682c28a83)) (q (w 0x192321c3931495 0x126c24c811b07a6 0x20ae1cc83848d2b 0xe4c417ca350401) (w 0x252e4e886649253 0xf6c2b882750bed 0x65e578822b032e 0xe142b7842b1849))) (q (q (w 0x48400745f787ba 0xc4213bc31904ee 0x12724ddc32f0492 0x27465cf89c99392) (w 0x11b2502cb9f0625 0x27ca1d9c4730766 0x103420b87ad146a 0x28461cc803a881b)) (q (w 0x26345034a4b81be 0x2b1e0d28b369507 0x131459383b709f9 0x2b56349844908ea) (w 0x1124571c47509f9 0x1a4c0be89ee95db 0x2bd616c82c293df 0xdee20b837b0729)))))))) (q (q (q (q (q (q (q (w 0x1bb41bc82ff0acd 0x1d3c1ab837b072a 0x57403786cb0e8a 0xdd20aec4170066) (w 0x163c28f43578826 0xe542974745871a 0x62001c003037a 0x1012523c387148e)) (q (w 0xc42974b4587aa 0x12842024b7d8066 0x136a5e4c59507aa 0x2c9a26dc06502f6) (w 0x1a4c26d8b278b2e 0x172c54b4bcb8892 0x1f5c0ed41c18382 0x2f4616c839d0732))) (q (q (w 0x2f262ca80191791 0xdaa5edcaef172d 0x2f8e2ea828909ea 0x2c525f3c75d0871) (w 0x13c4674be98dc2 0xe341f6851e97ef 0x53c363875d0872 0x10123aec4eb09ce)) (q (w 0x164c1ea8445094e 0x2ff6205852a97f3 0x274260acb9f172d 0xf7441549d18236) (w 0x163c48c8744984f 0x2bc409187a48e8b 0x11245e48bda9857 0x231c51b8a40985f)))) (q (q (q (w 0x17545b88177142a 0x2f2c14685ab0ba6 0x2f2419e869309b6 0x175460244db8892) (w 0x136c26484c716e2 0x1124617869311ae 0x10fc1ce8ae089b7 0x130c0084a158ba6)) (q (w 0xf5461581210452 0xcb45ed89250622 0xc10c8308946f 0x126c51a87350202) (w 0xc9425987cd0f8e 0x156435e812b0dc2 0x164448c40038e1a 0x1d3c001430981d2))) (q (q (w 0x702001c91b0d96 0x142400185cb0f2a 0xb643a98a968007 0xd343e688c7146a) (w 0x20fc407866117d2 0xeca192c4bb10da 0x1841ea849f0d3a 0x12ec25e83250006)) (q (w 0x21b441f880f096a 0xc2451b88d70e8a 0x243c28484db11e2 0x139a192c8fb1142) (w 0x1d72330c8f10872 0x1f343e887890f02 0x198c33385cb17d2 0x1d14436883f101e))))) (q (q (q (q (w 0x19823aec50911e2 0x1e0437080530ec2 0x1d743ec87df131a 0x14243a2886d101e) (w 0x6e457a46618612 0x28d45208a97118e 0x19842e489c30fb6 0x235c19285090bf6)) (q (w 0x142445084db146e 0x289a192c90f11f6 0x1af43b0891b0872 0xf545cf44db80a6) (w 0x2dc2330caf11552 0x285428285d502ee 0x1124262847515aa 0x53c276475d8d26))) (q (q (w 0x320a7c91b0872 0x264c18c84d90452 0x1e943b0c1230a82 0x13c46b8661184e) (w 0xc9619280190eba 0x198658d8a830f25 0x170c49784171001 0x20fc3c987d90402)) (q (w 0x2a0c48188fb10da 0x240c330850905ee 0x1d7647d88a10b87 0x2a0c3c987531079) (w 0x240c33088c705b2 0x2134524466191f6 0x1d7446b8661116a 0x240c2c088a111f6)))) (q (q (q (w 0x16fc0f54661921e 0x23ea3a9c8fb1206 0x1d4a2e1c7530b86 0x243c19286618cc2) (w 0x13407b88d6864b 0x197445a89390946 0x2fe434489810c66 0x562026c3250032)) (q (w 0x31458d82cf0386 0xa345dd83b3118e 0x18cc32e88b51272 0x23ec25a86890666) (w 0x13448183251142 0x24e41468bba81ef 0x231c34483330cba 0x228407b86ab0386))) (q (q (w 0x23ec0268903064a 0x13c2518aec809b 0x12d446b86890c66 0x13c23a813881ef) (w 0x13446b86890c66 0xedc5d1404d864a 0x28d40e0891a82b3 0x1d1418487cd0d7a)) (q (w 0x23c425d84bd0c92 0x20fc40784b502b2 0x4ac2bc850910da 0x1d4e1db89d0864b) (w 0x1d7c0e089c3029d 0x1af451a89790f02 0xc243e687c70fa2 0x1d4c47886490e8a)))))) (q (q (q (q (q (w 0x1424436883f101e 0x243c192812b0af2 0x279c2ca88fb1142 0x170c02685fb0b2e) (w 0x2f2a0a7c90f1142 0x2c540014325896a 0x12ec25e87450612 0x20fc407832511e2)) (q (w 0x235c487850910da 0xe09588a1096a 0x2c72192c33f06d5 0x222c19288b50642) (w 0xedc0bd89dd0906 0xcfe46b88a111f6 0x1d7c27689c30871 0x1f4435e89790f02))) (q (q (w 0x19243a283090f8e 0x13c192816d0a12 0x4ac001833f11e2 0x17ec2cb89e70b2a) (w 0x228447d886d101e 0x182c30a86130af2 0x53c46b890f009a 0x126a001c90f0cc2)) (q (w 0x268425a80f70236 0xc026859f1272 0x292431988b481ef 0x3dc33187db0f12) (w 0xc2c989030b7e 0x23ec450804d0af2 0x1360a382b48007 0xdba07bc03708e5)))) (q (q (q (w 0x9520a7c2ed02fa 0x1e94110c1ab0442 0x284a192c223168e 0xcfe2308459016e) (w 0xd9a001c5530005 0xa3c1738693067a 0x170e0288be88873 0x92e4c082db0495)) (q (w 0x182e04687d70c31 0x92e1a6824b118d 0x184e1ea85931769 0x1cf230ccb9d172d) (w 0x19863c3871f1682 0x19723a9cb9f06d5 0x1e123aec59f0686 0x1e562b1875f8f36))) (q (q (w 0xc3c60c83451805 0x184c32e849d039a 0x13d20e6c5930986 0x1e52187c2890baa) (w 0xa543d944f5878e 0x1e5633087928c27 0x14240d282cf1636 0x88c18b48018526)) (q (w 0x246623a8504909b 0x27461998c1d0625 0x13f2001c0031221 0x11aa50ac4a10886) (w 0xebc2354a2788ea 0x169c1014a3789fa 0x2b860e78bb895ab 0xb6c3eb808d1475))))) (q (q (q (q (w 0x23ba58ec46b0732 0xc5f04b4186e6 0x2ed62218b44972f 0x235c5dcc923118d) (w 0x2f263198b969777 0x1eac29587a90c01 0x258c3c2878712ca 0x24a3d4c5090b6a)) (q (w 0x24e28485b5148e 0x28d43d786010862 0x291e3ed87dd0f12 0x1a2c0be84830db5) (w 0x126c4fe87e68db7 0x3ea3f3c291093a 0xf5424e80a30d3a 0x28e1998981068a))) (q (q (w 0x3f409e89930fcd 0x166c254817901fe 0x1b54491413d8b32 0x272c1de88c70726) (w 0x5d44c9800d0522 0x34c07d80fd156e 0x88419287a511ae 0x129c49c89810516)) (q (w 0x24242da82ed0086 0x2ee236acc2708fa 0x1f7455e88d7163e 0x24c5a8879716e2) (w 0x295c4068b7707aa 0x24242da82ed0086 0x6436a8c2708fa 0x2e5c5e486db11f6)))) (q (q (q (w 0x26da3f3c0030aae 0x295c4b28b77145e 0x1b5405187e70f0a 0xbb40218bc90032) (w 0x23ec2ab8b970db6 0x4f4001847d1212 0x1b6c176804308fa 0x28e0018557172e)) (q (w 0x2c8c57885f70f49 0x1b565888b16827b 0x24e414585f70649 0x6540f343258666) (w 0x80c59285f784e2 0x2aac0cc84b504aa 0x10c23e8a470f52 0x1ea600c857b0b6a))) (q (q (w 0x1f9e3c48a7f0405 0x24e44c0828b0f51 0x155c5cb82ed094e 0x2424051890311f6) (w 0x24a43cf47a98006 0xf1c5bb8a19077a 0x291c55584b50932 0x2e5c36d804308fa)) (q (w 0x15ec47d85b50aae 0xc48480a31206 0x1f9a3d4c7a90032 0x1c243ed81b904f2) (w 0x1f9e2bd8c3d0d56 0x24e432a828b06cd 0x1e2451a80929253 0xf1c5bb8a190f3e))))))) (q (q (q (q (q (q (w 0x235c19989290932 0x2c9452388c71246 0x1f9c25a847d0f52 0x16d405189030af6) (w 0xbb436d88fb1212 0x2e5c00185570086 0x28e1118b468127 0x11d432e8b9d0271)) (q (w 0x163209cc68b176a 0x126c1d98aa103fa 0x4e600c813883fb 0x197230cc3d50c31) (w 0x131451b46db8d16 0x2e5c25181388f53 0x131423a895a8273 0x4e65cb81390b36))) (q (q (w 0x37c1d98493014d 0x1d9c39089708fcf 0x2d416889230fb6 0x1f9c3d24971852a) (w 0x25c446387e7984e 0xa2c192822111ae 0x24e425480c31302 0x22d45cb8557094e)) (q (w 0xc48485b51792 0x24c445801911f6 0x23c058802092e3 0x1f6c3ec87210cc2) (w 0x231c04a82d11246 0x20fc61387e70f4a 0x235c110829510da 0xc944c0828b0186)))) (q (q (q (w 0x129c49c84a912e2 0x2f2445a8b970aae 0xc48485b50a12 0x24c445801911f6) (w 0x25630c813c811f 0xa2c60f81ff06c9 0x2d44032817f16e2 0x155c52b880d07aa)) (q (w 0x4f60018019184e 0x12741d783bb1819 0x4f44c083d5168a 0xe5209ec019172e) (w 0x1ebc4db86070816 0x1f6c3ee827f146a 0x1b543318257089e 0x1c6c40684b516e2))) (q (q (w 0x14c36181fd0ea2 0x184095834516a2 0x309c04a88d7027a 0x24c5cb855703d2) (w 0x2f2445a886d101e 0x4e447d85b50a12 0x162c2c4808f0032 0x147a0ffc0031212)) (q (w 0x1e24192c9630042 0x1b5433184510fb6 0x4ac1a281fd096a 0x20fc04981ff027a) (w 0x16d428488b510da 0x25446b88fb1212 0x2f2409c8019011e 0x23e0018557172e))))) (q (q (q (q (w 0x1e2a04ac11b1391 0xa5409ec7b30ec6 0x95c0c0891c83fb 0x45c08c8b710f4a) (w 0x12f424c849b07b6 0x20fc40784b50976 0x1424192418190da 0x12d45ab818083ff)) (q (w 0x7fc3c289790cc6 0x235c0fe844f08a2 0x1424436883f012a 0x15409585790b6a) (w 0x23c4047859b0952 0x2f2445a8b970272 0xc48480931116 0x1a6c28b408f91f6))) (q (q (w 0x198c3328601033e 0x1eac4b184510de6 0x1e2437785150fba 0x28643cf87a10f3a) (w 0x101446b83c7052a 0x19744c083330886 0x20fc40784a30d16 0x15ec47d85b50a12)) (q (w 0xa6404140959206 0x199410089b1052e 0x1d8c4bc89650f66 0x203c34c845b0716) (w 0x16d4284886d107e 0x20e481857b11f6 0x25641ca882f0f3d 0x95454f820d0e9a)))) (q (q (q (w 0x20fc4078199033e 0x113c48188fb0b6a 0x2e64132815c8273 0x1e6c33282011362) (w 0x1e144a1897912ca 0x12f404181390a42 0x1424436880f0976 0x240c2bd88fb0b6a)) (q (w 0x60c598878a8273 0x9fc3c487670e2e 0x2aac38487db04b6 0x4e40aec57b0d56) (w 0x2604118828b016a 0x203c0f484a71272 0x4e648188fb107e 0x67c1328b690a2d))) (q (q (w 0x258c4d886650c02 0x1d9c51a87dd0f56 0x1e7c3d0879d0f12 0x12d424c83c71432) (w 0x15ec2da883f101e 0x9fc5b487188303 0x1e243b385f10306 0x2aac38487db04b6)) (q (w 0x20fc40781810d56 0x23c409c81818af6 0x155c0f48019012a 0x2f2445a88fb172e) (w 0x23c48180931116 0x1ea200cc0031212 0x2e5c34584a308ea 0xdd43ab871a812b)))))) (q (q (q (q (q (w 0xb6c18a8bba8273 0x195432d8929183a 0x60e49c8249049a 0x8040cf8b070729) (w 0x1f6c3c48a3512c6 0x20c22784510306 0x8c405a815d0976 0x20fc40781e91272)) (q (w 0x240c2bd88fb0b6a 0x6404a818111e2 0x22d4445808f1206 0x2f2404988fb1212) (w 0x2e5c001855703d2 0x6628e845c8007 0x20e40282ad1662 0x1aea047c3bb01fd))) (q (q (w 0x180a041c5890106 0x1ebc2dc8a9704b6 0xc48840938f2e 0x25606980368007) (w 0x140a0aec3dd02cd 0x135c307416782f6 0x279c26141818006 0x80659587cc8307)) (q (w 0x1da118c3f5093d 0x271460b42498a82 0x96e2018498849b 0xd92132cb7b0c91) (w 0x271447c43258516 0xb9c0d682b48777 0x11762888834856b 0x287c24f83f50935)))) (q (q (q (w 0x10ac4c444c3814a 0x1fc03e85f28a07 0x109c1c2807a8a2f 0x1e2c43e46078856) (w 0x49424f460f914e 0xf5e03f801507ae 0x1024109813904fd 0x9fe21383e08273)) (q (w 0x4e2204c6730005 0x266422e89590476 0x1f343e787890f42 0x243c5fa8a6707d6) (w 0x16b42bd86030c02 0x2a0c3d589091206 0x240c46b81e90912 0xd2415e4139921e))) (q (q (w 0x10cc46382d116d2 0x23c406280e11116 0x67c35683b301ae 0x21b441f880f052a) (w 0x180439687670006 0x23ec3e687891332 0x161c32487cf0f5e 0xd921a4c1811212)) (q (w 0xa140b28161000e 0x22d417386ad0766 0x1ebc30182790692 0x16ac2ab86490f9e) (w 0xc2f385e916e2 0x243c2c388d70812 0xeca003c1811212 0x2dc4003849b02ca))))) (q (q (q (q (w 0xc20485e70bd2 0xa003c00314d2 0x155c003813914d2 0x127a003c8fb0302) (w 0x22d209cc49912da 0x153c0034161859e 0xd2631880068303 0x1a1d9cbd311b5)) (q (w 0x16b4483440994f2 0x6045ea44339802 0x2dcc45246198692 0x22e4414891311b6) (w 0x2d44b446559052 0x222445981a50cb7 0x16a234cc89f118a 0x16d448946ab8806))) (q (q (w 0xb3c3e147179216 0x20a445288cb1172 0x37c07081da8e37 0x289c59489a30732) (w 0x1c30c848105be 0x1a6628486988f53 0x251a38dc71b0765 0x232460487170a12)) (q (w 0x1a6438d88a31226 0xebc282817d02c6 0x1ea45c687290726 0x1c30c84810d22) (w 0x1c2aa83490302 0x21f21d7c00714f2 0x36a30cc2cf05aa 0x23440c080070aaa)))) (q (q (q (w 0x22bc1d788ff075e 0x60620483af0692 0x6021a4c04f11a1 0x196a003c0070c5e) (w 0x225443f88bb0a12 0x11ac1c9804f1702 0xb7c178863f0692 0x18c40038aad05de)) (q (w 0xf120c0c68f02c6 0x121c0218b6707f6 0x102623d8b1c875f 0xeba32dc18117aa) (w 0x2d42ff4699800e 0x222460b832105a2 0xdcc5c688b3118a 0x196e0c083b30cb6))) (q (q (w 0x1f0420482d11195 0x22e405a8587052a 0x1a6432d888f121a 0x6043188bd50766) (w 0x10260c084088cb7 0x2c40d384351425 0x1bbc33087af100a 0x1f6c3ec87dd0e42)) (q (w 0x102446482d11246 0xa5434c888d016a 0x242c38b88b70a12 0x204c42188711226) (w 0x18c45ea865b11b2 0x67c5b444098302 0x2d45a182af1236 0x27ac3798699110a))))))))) (q (q (q (q (q (q (q (q (w 0x218441988030692 0xa54190872111fe 0x1e0431888af11a2 0x1d9c3e389790fa2) (w 0x23f447c83bb0f9a 0x2f52204c4090302 0x23d2175c2eb05de 0x196e47988eb1682)) (q (w 0x60653c81810812 0x604204c68d171d 0x1c6e17886448d33 0x19c2242c691090a) (w 0xbbc32a467d8cfa 0x18c432282cd05be 0x11dc33e8691090a 0x1e0c080070d32))) (q (q (w 0x60660c81930ae9 0x44a0c9c4870d9d 0x184c38e46558dca 0x18bc003467d8556) (w 0x11b4525846a800f 0x714296469988f6 0xbb456441c58b72 0xa544188a608d9f)) (q (w 0x1ea61298aca8dcb 0xdd23e0c15f1529 0xf9c1ab437587ce 0x1d76344875c86af) (w 0x2efa119c1e10465 0x167c5f947c385b6 0x10ce29484328fcf 0x1b120e6c6890399)))) (q (q (q (w 0xccc5ca46c588a2 0x20a626b8984901b 0x712187c4f7061d 0xa9401f41c58a26) (w 0x10963418424807f 0x16202dc5ed00b5 0x5945f240598022 0xa06044828089ef)) (q (w 0x9ea289c28713a1 0x13bc26d427b8dea 0x20e2c5808289b7 0x7e2059c4ef0165) (w 0x17ec21941f9866e 0x10ce14c86c4866f 0x69e2c581a712c5 0x1bb2277c4451379))) (q (q (w 0x273c3fe458b8f42 0xbc4243802a8bdb 0x1b161d988d8890f 0x1a342a7844913c9) (w 0x20c61778a9a905f 0x79a41ac4871119 0x2186105820704da 0x2a1a47ac6810ce1)) (q (w 0x241e34088f5151a 0x1424494c29b1615 0x25b660888c8928f 0x28824b8c2931705) (w 0x168a4c2c6630b56 0xa1435549898bd2 0x27261ee8144937b 0x30a403e84dd0492))))) (q (q (q (q (w 0x5c427542498242 0x274614986ee89d7 0x29624f2c359045d 0x284e41382630596) (w 0x81250fc4950629 0x1aac4a64a2f84e2 0xa7c34f46ab8b52 0x17fe2ff864c929b)) (q (w 0xd9c0a1c14302fd 0x287c5ff4a3786da 0x1aae12986aa943f 0x2af4523c24f036d) (w 0x163424f4197832e 0x292e235846d0706 0x126a52cc2e3155d 0x163453fc49f1716))) (q (q (w 0xeee1dd88fc9507 0xf0c1e083f90521 0x292c1ce8a828523 0x127a525c46b08da) (w 0x38c5534a8397de 0x3841314a879082 0x2a6e2c088b0952b 0xf7450585d50e65)) (q (w 0x282e02787588e67 0x1a645948173001d 0xb7c16280e108f6 0x125c1c783848d33) (w 0x9c41888319173e 0x135423482c703b6 0x3843eb82c30d32 0xe020edc2df058a)))) (q (q (q (w 0x1dc0a2822f07ea 0x1a6603f807d0242 0x2234553c2d11485 0x232414988b71192) (w 0xcc40614aad916e 0x163427f40a7814e 0xac23683af1593 0xbbc0ed847b0aaa)) (q (w 0x107455643af8c5e 0x107647e89131216 0x2ab652989991219 0x1e245568a5311fd) (w 0xe4c20e86510f9a 0x6642c6857908de 0x2adc1028193184a 0x21bc18d836107aa))) (q (q (w 0xc4460a83190b56 0x16414382290b46 0x11ec2aa8aaf0056 0x12d431782ef03b6) (w 0x64e1d784d909aa 0x169c0c88b790621 0xd8602186cf0412 0xd6418c81b5145d)) (q (w 0x9da1acca870246 0xd841ac8225039e 0xac2f78059050e 0x13640c9847b0aaa) (w 0xbbc0ed83af09aa 0x3a0c9c6310c5e 0x1d8409d42778752 0xd860db8aea86b3)))))) (q (q (q (q (q (w 0x1640cb85a31376 0xd641158b210c62 0x11ac236839d0732 0x309c420419788f6) (w 0x6dc2ba8bdf0802 0x3054437806307aa 0x18c402c82290b46 0x65c26a84d90ec2)) (q (w 0x65e23d862f0326 0x21021accac908d9 0x1364399876104ee 0x65c243835909aa) (w 0x65e31781db08f6 0x24ca07bc03b01ed 0x9de403883710ca 0x23221acca550cc5))) (q (q (w 0x244c45189051002 0x1ddc47b43a991fa 0x28d429988f91136 0x192c60087cd0f12) (w 0x2f7c0dc83a9178e 0xcb419781b702c6 0x28ec11283110636 0x130c1318a8517ba)) (q (w 0x35c1c9839d0732 0x292c235846d090e 0x65c0c981db05ee 0x19221d7c47b0c5e) (w 0x2f741d48bc714a2 0x11a405343a985ee 0x540918af30626 0xcbc1b08ac2814f)))) (q (q (q (w 0x8941448311173e 0xd40538a87001e 0xea434784870a9e 0x135426c81630c62) (w 0x65c23d83af096a 0x29e0ed81930c5e 0x64e030805f0b51 0xaba0cbc289146d)) (q (w 0x149445b41db816a 0xb1a1b0c8af1172 0x1a3c16f8b39032e 0xa4431b8a36832f) (w 0x11a40ea826d006a 0x11ec59c82c50586 0x1fdc04181fe83ab 0x142405a82d10162))) (q (q (w 0x21c4421890b111a 0xa42041c81311b2 0x20c4db80430726 0x28d44c6824d1216) (w 0x1f643c487670e42 0x2a2c5d9896d0fb6 0x1b3c447408397aa 0x1c844cc88630332)) (q (w 0xc844e287cd0f12 0x236c48689131196 0x20e5ea80831516 0x23fc1dd89cf13b1) (w 0x2f542aa82870106 0x12d4175805903aa 0x11ec31881630c5e 0x234c2ea82268107))))) (q (q (q (q (w 0x2fdc44a88bb1002 0x2f3c5fd804f0512 0x65c01283491416 0x11ec041868f0a9e) (w 0x136431781630c62 0x29c00384b509aa 0x1fc4e44083970a 0x30a403b40a780fa)) (q (w 0x29e05381210a82 0x2c6465896d1181 0x65e44283731111 0x1a520eac29310c5) (w 0x9440da4227876e 0xa4626480a6849b 0x10f41cb8339085d 0xbae2888564858f))) (q (q (w 0x1621a4c1971119 0x87c3bc8a3b058e 0x2e8a02cc5a700ca 0x3054163c0630942) (w 0x17bc2d08058872f 0xe5c18881210236 0x1665cf84ff0a82 0x1621cbc12109fd)) (q (w 0x11dc3488409142a 0x18c43178083098a 0x164262800680b3 0x14e2003cb850106) (w 0x14e202cc4270846 0x287a041c53d10de 0x24e4254859b0446 0x14fa1d4c4a7173a)))) (q (q (q (w 0x14ec0ee81951872 0xeee5db8876875f 0x107651085e5001d 0x17d2211c54b157d) (w 0x10be29e853904ea 0x44007803b0775 0xeee2a080a70036 0x6c008800f01ed)) (q (w 0x812261c541014e 0x81617781d7050e 0x2d5c2b48a2101ed 0x1c26189bd0932) (w 0x18ec21744c38a82 0x15042618ba908d6 0x6da292c0070c5e 0x774188832f0eea))) (q (q (w 0x4845f68c31044a 0x18c4261852509fe 0x14e2261c0070c5e 0x18ec0ef8b670c0e) (w 0x11fc07182df0586 0x1fc1d3846b08e6 0x1c31785410986 0x1efc08d898281c7)) (q (w 0x15041dd85cf13ce 0x20c1c1803a8777 0x130e24c849b0242 0xe601c803b0a79) (w 0xa1434c839b0105 0x150c1dd80390986 0xeee3178541000e 0xeec4fd8397001d))))))) (q (q (q (q (q (q (w 0x1c071854313be 0x25141188a6481c7 0x17943de42318246 0x150401c83dd0022) (w 0x18bc00382c70522 0x18bc148439781c6 0x1efc1ee87bc8523 0x343d4801a8777)) (q (w 0x1ca2051c9450146 0xa4405183bb0a6a 0x38c31782c702b2 0x1072051c007072e) (w 0x1c31780a3014e 0x2e7c5d281b28147 0x5142d086910ef2 0x130c1c184a1076e))) (q (q (w 0x10bc31882310076 0x28c071862f000e 0x2fb40908a048077 0x30b411380630ef2) (w 0x152c31882310366 0x28c003803b0b42 0x191201dc0e30c5e 0x6dc1778209076a)) (q (w 0x9bc188824f0d22 0x30c4318842f075e 0x48400781dd044a 0x1dc20a2c01714fe) (w 0x18dc31e81b7049e 0x3c61881450a96 0x1c3188a7f0242 0xec00b80e30146)))) (q (q (q (w 0x88c2cb85708077 0x2a72051c5cf02b2 0xa343da801113e2 0x130c11384a1173e) (w 0x1a342a182310072 0x1c071803b0146 0x3c0908a7e8073 0x28c01c801713f6)) (q (w 0x38c003803b0a86 0xf0c41880348073 0xee24286910902 0xe4051c3a70e51) (w 0x14ea01cc0e3000e 0x14ea071c27104e6 0xc620a2c26f04da 0x2ea4041415993ca))) (q (q (w 0x125c35583128367 0x6c2f282290aee 0x10a42168538836f 0x38c38581b2844b) (w 0x1c01c822517da 0xbbc1d582088367 0x125c5cf85a1148e 0x77418c83110926)) (q (w 0x20c31881b31862 0x8945f680e3028a 0x1c2a480070072 0x6dc00741b38c5e) (w 0xe9423187611082 0x18bc2a482250106 0x6ce00380390366 0x6ca0dbc243045d))))) (q (q (q (q (w 0x20a0d9c03909b2 0xe411281dd8742 0x6ce00381b30a86 0x6ca113c9fb001d) (w 0x2e1401cc03909b2 0x12640a083d68367 0x1794540426f893e 0x19fc26e86708523)) (q (w 0xe5e26b8670858f 0x1a721d5c7891331 0x4e41f08a7f00c2 0x240c2c0890e875f) (w 0xd940fd8254876b 0x47c53f41fb8516 0xede4b08310823f 0x231a124c24916e1))) (q (q (w 0xd41df43bb859e 0x1e7417543bf8aae 0x10764a8895287af 0x1841e980770249) (w 0xf4e1768ae8824b 0x10a603f83db16fd 0x1922217ca5d1365 0x23ec2c385090402)) (q (w 0x118e40c836a8403 0x2d2224bc54d0fd5 0x135c53444c396ee 0x13fe26b86e689bb) (w 0x149600a8399151d 0x20411889a7151d 0x20a2299c07d0b56 0x28d42888533134e)))) (q (q (q (w 0x11741e385ab0f9a 0x23ec53387cf0f42 0x17a4481857d0dce 0x14ce48389090ce6) (w 0x14cc1db86fd16fd 0x1f3c3d0845d078e 0x9cc4818a670afa 0x242447d85e910de)) (q (w 0x241c37386710ce6 0x20426b84dd121e 0x13fc003453380fa 0x9f430144ff8a66) (w 0x72454b427d8afe 0x14d60dc8bcc8a67 0x646367819103cd 0xadc0a880a71425))) (q (q (w 0x14ee0ca81e2814f 0x25da299c5b90a65 0x1a6221bc263086e 0x29fc24d8017050a) (w 0x8c455184370242 0x2d82118c4d709fe 0x10ac547428581ae 0x127c090812316e2)) (q (w 0x19cc2d58953078e 0x1f3c3d084ff09ae 0x240c26e890f140e 0x10dc0a88248886f) (w 0x17ca0a8c4dd09fe 0x135c33984ff0462 0x54453480a7120e 0xeda118c4d709fe)))))) (q (q (q (q (q (w 0x1e842b2820d0a6a 0x14443e687cf146a 0x242447d8a670afa 0x240c11885dd0bd6) (w 0x16ac534890f014e 0x135c0a886730ce2 0x241c2f940a789fe 0x13fc55183a102a3)) (q (w 0x242420e8a668463 0xf1c481890f14ea 0x29c118882902a2 0x13fc55185ab09ba) (w 0x140c551415189ae 0x54626b8151014e 0x8c60a884d71561 0x2a8c2d582011211))) (q (q (w 0x8c41c984dd121e 0x96c2b74201920e 0x249c21481190966 0x4662f383db1326) (w 0x115c19082d10bfd 0xad45018b83116a 0x2d9c1df85090b0e 0xf7406e87a5121e)) (q (w 0x231c14d80d71116 0x38455888fb11ae 0xf5425981470292 0x24240b2849b1052) (w 0x25dc55185d107f6 0x29c08c8b710402 0x135c26e815109fe 0x3409283e0814f)))) (q (q (q (w 0x3c0068a7f16fe 0x13fc26b89ad0022 0x19fc05381b3000e 0x29dc05382c7014e) (w 0x1a0c05384d7000e 0x83417540a7872e 0x165c3e2861c81bb 0x4962d78a188233)) (q (w 0x54600384d51241 0x54411c80d703b9 0x1f3439081d5111e 0x232c489832114c2) (w 0x236c31781631526 0x23a201cc0070072 0x6bc0324151889a 0x5e41fc81af867a))) (q (q (w 0x10c56f83c30782 0xa1c10441dd85da 0xc9403241d783ae 0xf041fc8201867a) (w 0x2b7c1cd80bf0786 0x11f4068817500ee 0x153417680431712 0xf0c21089aa81a3)) (q (w 0x75c0688263073e 0x11f417680430a9a 0x2841c7820081a3 0x3c1ce8af28463) (w 0x92600b81ad13c6 0x28411883990781 0x10c05f80f30492 0x3da118c47d05da))))) (q (q (q (q (w 0x6b4069839908d2 0x11f40ee82870d9e 0x3dc1ce826281ef 0x35c23e823103ba) (w 0xe053800281ef 0x98c0eecb2d17c1 0xe3c05081ad15c2 0x10c56f80bf0402)) (q (w 0x35c2a9847d05da 0x28607b855501a2 0xe3c01b81ad15c1 0x5e40ee8263035e) (w 0xbb402180a101e6 0x3dc2aa855308fa 0x28606b80d301a2 0xe741de841f1651))) (q (q (w 0xdc0d68ae104c6 0x2fc0798200806f 0x5e40d740bf85da 0x11f417680bf15be) (w 0x23ec1bb8902817f 0x2ec405f40d19212 0x28401b8399077a 0x34c23e82ed0086)) (q (w 0x3a01bc63301ae 0x11ba050c1ad15c2 0x2f40508a11006e 0x5d402182ed01f6) (w 0x2f8205fc03707a6 0x154c2a6855509be 0x18cc02180bf15ee 0x2fc01b89e0817f)))) (q (q (q (w 0x11c41cc813a81a7 0x5d405f80d30142 0x10c07d83d3017a 0x82201bc03705da) (w 0x28617680430322 0x6d201bc47d006d 0xbb45de86cf03a6 0x2f60218037051e)) (q (w 0x944122824f03f5 0x1b3c4138175017a 0xbb40eb828f177a 0xa2c0da40bd8086) (w 0xf8205fc209040e 0x18bc48940d380b2 0x4ee2c48b5c81ef 0x64648987170cc5))) (q (q (w 0x11b20d6c86b01e1 0x15a0d7c4cf08ee 0x16044704057828a 0x20e4489414591ce) (w 0x77646188c883af 0x7ee48984b711cd 0x25f2100c7ed1261 0x143439e40998132)) (q (w 0x1b5c04c80b9054e 0x4dc1f786bb0d4a 0x19343248459047e 0x2664c68765089a) (w 0x2e634884811061 0x8261e585c10ac5 0x8e45b580d71759 0x8fe4a7853c8463)))))))) (q (q (q (q (q (q (q (w 0x894041816908dd 0x9161d0854908d6 0x5a4041424988f6 0x11d44ce416988d2) (w 0x17c1118b12849f 0x98e22483bc84b7 0x44006800f1081 0x12d43fe400d88f6)) (q (w 0xa3c2a98a98801f 0xad60068b708023 0x25fa163c47d07a5 0x73452b4377889a) (w 0xe5e1ea8599094e 0x29ac36585cb0a59 0x18a414b82990d3e 0x172420b8530852f))) (q (q (w 0x2a2400643999386 0x19fc58c8b65001b 0xfbe37d8746876f 0x227a1fcc7471219) (w 0x19121fdc88913ee 0x9a4333441d8d22 0xafc41242698cc6 0xad2017c02f0062)) (q (w 0x1f1a15fc4e109be 0x217c2bb441f8df6 0x10a62268b828843 0x2112022c2430089) (w 0x26041b44437873e 0x176415a44578d16 0xbc455c44598bb6 0x1654223861a88e3)))) (q (q (q (w 0x13762b4853889af 0x1dc03d80790569 0x1e62d7890880ef 0x1ee2f185e50569) (w 0x137227fc4b70bd9 0x20421efc3f707be 0x20a1fbc5e10842 0x1dbc15a4421844a)) (q (w 0x11bc0b4846a89bb 0xe9423584cb02d3 0x59e34981668a07 0xc5a185c30b0c91) (w 0x26e43f7450d8456 0x64447e45318c92 0x14d61498aa68323 0xc4c4dd814100c9))) (q (q (w 0x150625b8a528a7f 0xad22b4c2930279 0x26bc3388a6d09c2 0x25644ff895c8afb) (w 0x1d541e8857b0e12 0x274208869f0e1e 0x1ebc0cd848d0dea 0x1f643ee87370f3a)) (q (w 0x1bbc5be86630316 0x11344d885b5136e 0xe2c1c68023146a 0xb6c162409d8a12) (w 0x15c421385748317 0xa6c3ff8af8884f 0x16dc5fe86008537 0x174c2ea82b48aff))))) (q (q (q (q (w 0x134426982b48b13 0x134e56b848e89a3 0x2d9458c8a890569 0xd061a086da8b47) (w 0x141a11fc23f0a71 0x16be0be85a98906 0x9722dbc4d10ce1 0x226a12eca0d0686)) (q (w 0x1ea429f434386e6 0x160444e453f8806 0xc6c08083148b73 0x263439b864d091e) (w 0x1bc26083568b83 0x104c10b87130eae 0x5a6216816886af 0x11ec2a483a1063a))) (q (q (w 0x17761a68bea8827 0x24b22f5c1410625 0x17e2005c00b09a2 0x28a2268c07f00fa) (w 0x17b61af81750b12 0x18c02f84af0eb9 0x17fe25589808bdf 0x1bc2300cafd0919)) (q (w 0xf2c1e44607852a 0x177e2ef89c08793 0x233443f88151151 0x17d403f8a728c53) (w 0x74c3ba45f58bbe 0x22143c588ae83a7 0x18ee3b588148c6f 0xad231ec29306ed)))) (q (q (q (w 0x15aa2f3c5e70bd2 0xd2444744df89be 0xa341238b4c8693 0x107e20f848e848f) (w 0x232a2b5c34d170d 0x17a6474888f0c7a 0x14e2325c29312fd 0xe844ab4539874a)) (q (w 0x17d2328c00700ee 0x14e4211853d03b2 0x29c00b854b1752 0x47a211c0070ca2) (w 0x2a0a08fc01500fe 0x136408f405980b2 0x1f4c1128058823f 0x2a4c009811f056a))) (q (q (w 0xa1c21180070a96 0x1c26a831c80b3 0x27540bf8364823f 0x2de40da805f0186) (w 0x30e17780130c62 0x81415a84d90639 0x16405c811f0186 0x16621180070a96)) (q (w 0x164061c47b0049 0x47e20989aa80b3 0x81600381b58a96 0x140c4d180a3075d) (w 0x28c43a340a3898a 0x1b9437d87cd0766 0x205422687630ece 0x23e4003850911c6)))))) (q (q (q (q (q (w 0x242c444890d023e 0x2de443042258c5e 0x235437b89850e8e 0x24a437889010fb2) (w 0xa4c284896f0e7a 0x2c7c08f88c511f2 0x12dc22685550086 0x2434179820511c6)) (q (w 0x1554112431d854a 0x11a44cf4225863a 0x2c9448a87d71752 0x1932172c2e508fe) (w 0x6943d3431d931a 0x89447743658526 0x70c1678188844b 0x19fc1fc88ee8313))) (q (q (w 0x62444f83fb0172 0xc6c35f86b9003a 0x16443268ad1182e 0x1c143b987cd0b1e) (w 0x113439e86ef1706 0x202c317890b0a12 0x7614982a510d2 0x56c0e083990501)) (q (w 0x1cac3c987d903e2 0x58a0adc1c30e0a 0x39459c88c5003a 0x1a00ec24911f2) (w 0x7447180e58492 0x6263dc83f6803b 0x1f042cc83a902b9 0x2340528077045e)))) (q (q (q (w 0x1141218065058a 0x1dc41b3836915ba 0x29652689970666 0x57615a85e312cd) (w 0x572140c47508d9 0x74444415d8522 0x6460fd81908523 0xe663418b190b6d)) (q (w 0x4a21d4c013024d 0x5409340138026 0x5600a80c0824f 0x1da060c12300ed) (w 0x37c03b40bb8176 0x1de08e807681bf 0xe208ec2a502c5 0x14441044039814e))) (q (q (w 0x4a62f081888247 0xe5a0c4c62f0495 0x14242bf4209814e 0x6b60d6845a8497) (w 0xe5e46c862f11ad 0xebe313862b0cc1 0xa6614c80af0559 0x2663b280990fdd)) (q (w 0x9ba1fbc4bd1695 0x1d6406f84d50672 0x38400381e103be 0x19341fb874084df) (w 0x9a42c7877d0f9a 0x14c43b287670cce 0x9bc4668629096e 0x2d416f82c50586))))) (q (q (q (q (w 0x216c46d8b3910fe 0x18c446788bb0ff2 0x9be1cb88d702c6 0x1d9c3c187cd04c9) (w 0x36407086290eb2 0x13845974265814e 0xb1431f863908da 0x9bc318802904ca)) (q (w 0xa61cb88d71176 0x18c459c80e50c51 0x235c01487db0ece 0x2b044d040299176) (w 0xa3c22485530c4a 0x9be16d836684cb 0xce60be82dd06d9 0xe5e0cf83af0d65))) (q (q (w 0x121c1d9862f11b1 0xece2e8866e875f 0x58c56985690051 0x271424388d487f3) (w 0xa414986ef0f9a 0xfe443f8ad302c6 0x11344688509159e 0x23421fcc007119a)) (q (w 0x4f21d7c3f9075e 0x113428488a9171a 0x21fc31882b711a2 0xebe00388cd075e) (w 0xb7c31782410d89 0xebc45d83f911a2 0xfe41d7802887f3 0xebe1d08c128053)))) (q (q (q (w 0x1072014c2490051 0x11644b343f985be 0x15e224869300ae 0x26ac1d081691241) (w 0x99632c826482d3 0x173c107811910bd 0xece34083b287f7 0x1f8a209c02911ad)) (q (w 0x49a20ec9c30b92 0xea2211cc2102ca 0x2494211c42302ca 0x7e60fc82d9058a) (w 0xd9c0bd828d00c9 0x1386349833d06d2 0xed229ec581110d 0x22342bfc2d502c6))) (q (q (w 0x15fc2dc45999146 0xed22bfc5990a7a 0x2ce41da45998c62 0x22dc2dbc2cf03ba) (w 0x16662bf88a30b32 0x15fc2dc85b71535 0x23b208ec11d0b32 0x4741da457f8b02)) (q (w 0x16042c88276823b 0x16de22c861e8b33 0x11bc23580d70841 0x38411380de8ba3) (w 0xa21d3c3a5074e 0x18c40d98205009e 0x2d40d645f5814e 0x2a1422686e4835b))))))) (q (q (q (q (w 0x15442bc8afb0bae 0x29c0a2881f0cf6 0x12dc20746298c8e 0x18942188059028a) (w 0x15e4147868f08e2 0x18a40eb881f0aa2 0x160447b40598c8e 0x4745b985b8881f)) (q (w 0x17e202cc64700b2 0x26422a8c61d15ca 0xed440f845901c2 0xb7c1da461d8c8e) (w 0xed2314c647058a 0x37c29c86398a86 0x289440f86470c52 0x133c15a461d8c3a))) (q (q (w 0x384314463f8996 0xb2c31c83a68c53 0x207c32386290466 0x10fc15a42338c3a) (w 0x18760908312874f 0x164314c6311535 0xed202cc647076a 0x18e640f86470d6e)) (q (w 0x1b0423b80a30289 0x150c11981dd05a2 0x207c3188a9b05ee 0x14f2051c647076a) (w 0x1642bf80a3090a 0x207c32383b50a86 0x207c2a1848480b3 0x290a051c647076a)))) (q (q (w 0x1db43d987270a36 0xb4405a87ef0ec6 0xa4c22680a30a7a 0x18c40d98a9b028a) (w 0x164014823303ba 0x2052051c647076a 0x11de433877f0ece 0xed423b81b30289)) (q (w 0x18a429e857f0c8e 0x11de32381d7076a 0x1c6c323847f0769 0x16401480a308ee) (w 0x150c2bc861b0862 0x191c31c881f076a 0x191c1da881f0d1e 0xb3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(2,15089733908562725355524),(3,16711991515),(4,32644797429122588878479401),(5,140204713058529),(6,1153061709051183278),(7,1720497661725335607),(8,132507124900009),(9,981886984288174235),(10,107214464581781),(12,1531283802192912404),(13,1062978720179380399),(14,136905305038960),(16,20855925909872747059740678),(18,136905372663977),(19,140204444156073),(20,16711630906),(21,136905372663992),(22,1333096279584350215),(23,1396215943801511943),(26,11275534473),(27,12148088985),(28,9187523504231926800510),(29,1121523865665274054),(31,1080933733517140009),(32,17717067785),(34,1080961229026320552),(38,8154307658476785270941),(39,1144037462735388731),(40,208915598368813),(41,15089778950057228369924),(42,139104127639741),(43,1085495069049102494),(44,1071985369677799533),(45,1148544913539260591),(46,131404190310554),(50,13691617436),(55,14942214005766452543494),(56,1585407272539660320),(57,98966986522773),(58,2535581006037317224051904484605958),(59,873801142920011931),(60,1117024657506951275),(61,131407411994782),(65,1044962120969011358),(70,101167352062115),(71,70427640560325262654472328),(72,1071986469458370723),(73,1914091971288031279),(74,106663500783767),(76,126035128790684280155062276),(77,22817759300),(78,127244128496397831914610757),(79,127242468005662085500534803),(80,70126183859674299409703065),(82,9445872508398961361079),(83,2089179),(88,9372081028507381448758),(89,520014602124716410713876761488625781227524),(92,16711950505),(93,873787398689071253),(94,8892375605648972652697),(95,70124486750208470048587912),(96,986394983572717723),(97,16712081577),(102,1252017190694215698),(103,118479416146543790858043398),(104,13208985781440727531558),(105,8634121188616904990914),(106,12282224793),(109,1080956278068961333),(110,13356212885382383886439),(111,106664910143639),(113,127558852403371),(114,2040027),(115,11437553315291949621270),(116,1603350193733214249),(117,13208440770558865891363),(118,7748194934382456952470509958856710),(123,139654687867004),(124,972878135564640404),(133,12765570287405265018909),(140,9445818464107142906029),(142,1135035760232996921),(143,16712007911),(145,13355929156956256428111),(146,1630372891680661578),(147,981891931754954907),(148,9408897950511454011578),(150,111232391533909935881830440),(153,1333096279584350225),(154,1891580569482674205),(156,999919527357005975),(157,14315182367881767813124),(158,441397847016226841),(161,1008910231185637528),(162,1135035763588440154),(167,9445746379021354344601),(168,139652607492179),(169,93694038668630720082337819),(172,1053945128820162714),(173,566250962322759596926608412179355490615302),(174,1058473471284420766),(176,1116991667460038697),(177,2039860),(179,8892344075504718577821),(180,15571149016),(185,101167352111267),(191,1008894837821505688),(192,1062978718233215141),(193,1085496717511090332),(196,76473450340096064543514683),(197,12282306710),(198,15503991006),(199,1769969080590188548),(200,945862966101816062494175625313),(201,138554573168797),(203,8855473066866287550488),(205,190221820583962),(208,1071983718196240559),(209,1612349146650714147),(211,1603343596663513133),(212,106663500832919),(214,3025518258806705037320),(215,136904298455190),(216,94569275629730),(217,16711901371),(218,16711999657),(219,1053939631262097570),(224,1612358492499599401),(226,1612350795918204963),(229,10847144907794660253730),(230,1139543212648267995),(233,15503532195),(234,1387141674270367769),(235,1144052859521712237),(237,11363464594523139899417),(238,1135035761172521014),(241,819750800968704162),(242,1035923583082487970),(243,1035927981531652258),(245,572025879535640670),(246,8892344074404938490016),(247,1603343594918682665),(251,1720444884227596335),(252,119859318284469),(253,9372081016405639307359),(254,441397847418904601),(255,881445952768588336074682662918),(256,4612172440176251281444),(258,16711901353),(260,1139539913777832141),(263,1085496718383702182),(271,102815948374179),(272,71335294173751263377039523),(274,76775977105064727164092469),(275,8892375605648972603550),(280,16175128729),(281,1053969318679650413),(282,2535581008154745378435267364438020),(284,15503401110),(286,213860246675522),(287,8560329690579020873890),(288,136905372737720),(290,16711999704),(291,9445818455856644448415),(292,2040039),(293,13578415989046484197455),(294,130304208838818),(295,127008694321302),(301,1139541563380555949),(302,77380587593328784301293728),(305,8892344072204707201160),(306,9445872508952072954025),(307,9445746398265827885232),(308,210015244501039),(311,1153024870982221993),(315,579387977797812130688010534940),(317,500914421684394360923036200985188322295812),(318,13577312605488443400233),(319,1076488967493869762),(320,15101313174),(321,8707782039930974535836),(322,14899470489),(328,136905304703000),(331,3992006271094770016178314993566865554625576964),(332,1387139475112755219),(333,29621708125842119395303462),(346,13825851550),(349,945879890288338208386951086135),(351,17114587310),(355,92919471218838),(356,12282282137),(363,1932097572764778528),(368,12282306713),(370,136904701304985),(373,13355938164705535516714),(381,2892123),(387,94909827262577441050689562),(388,68726389317673),(389,4612172458870298001482),(391,8892389113150460780705),(398,27985420348),(402,846777896626626720),(405,188185324230183448801647394820),(411,1144042955796766823),(412,1153045211947335833),(414,13691756725),(415,6896207452681233808441435662368772),(416,1139540463198109877),(417,8486258948471169884200),(419,1896077572711030825),(420,9372081028507381202968),(421,8892344075504450142361),(427,172879228499638258845803380607088704225286),(428,572025879535534140),(432,9372081028507381432372),(434,3984938117768413618217),(441,69827377897575),(442,1486237360290619461),(443,3357559652134685016089),(445,179226771349575),(446,38387453497865138430525490),(448,112162736783514),(452,215509514117186),(456,13691822274),(458,179225630400578),(459,229251932921891),(460,17114685665),(467,132505178325150),(468,981874339568910491),(469,1896084170183860260),(470,14899880086),(471,127008694296792),(472,8855491124149307170868),(473,17114734827),(474,138555110015085),(475,17114800363),(477,1116992766971650089),(479,614090803521164625594140655768),(484,17780270328602092265278209970992627716),(487,314470019054511214022663528498),(489,972870438983245974),(491,15385080012813586194474),(492,1058459725174702275),(495,8744815164409612288203),(500,7343049350197241128486661276581930),(503,124828527693225132896772178),(507,1585336894332592153),(508,1121523865665339575),(509,77380144844453266469634219),(516,136905372737758),(518,38387564223372725196677199),(519,1053968765031391334),(521,1523770),(524,1720444884227645487),(526,14094924830806597451855),(527,1715923141182242842),(528,1044962122109862046),(529,119857237680279),(530,1148541614870200496),(531,129758144356522),(532,563009333626626098),(535,209463877877798),(537,1950087777454571539),(538,1657386792662081613),(539,132507124949199),(540,1085491218946105513),(549,14832672962),(555,1139534414474576032),(556,132507192058014),(558,13355951675504417628234),(561,77379517592080172614664344),(563,187473309876274),(568,140754200363161),(578,136904768757913),(579,16712081561),(587,1071983718196175017),(609,8855482113653061763208),(616,1144045712696983711),(617,1724930340436983834),(619,77380144857965714686615757),(621,3925083617560566441878383640179382103037755396),(622,69823694150352510267965598),(623,140754603090127),(624,1085491218946130101),(626,109414723493129265808760930),(629,1585320401456832537),(631,9445872508951737245872),(632,16712057063),(633,9445818463005818880169),(634,13171889559833364226146),(635,534846318811117921241675260040),(639,14056990994651775721527),(641,1044962122244227267),(646,1058449279075770522),(649,9445872499602868265129),(650,231454378844210),(651,1080995317913796767),(658,122058878402718),(659,1387141124380196893),(664,68726725238804),(665,1612350795918270511),(666,1387138925356941337),(667,140203236507831),(668,130857454854339),(669,819750801170038951),(670,1053925884077907992),(671,15906611387),(672,4686036005156035502171),(680,5192925804921273150664215358734510),(687,11363464594523139940377),(688,129205167055002),(692,441397847150469145),(693,38388006895682099278700597),(694,1474612),(702,17181958375),(703,1053965466496508000),(708,132507192090782),(709,199567937781810),(710,100065961246871),(716,579393721339162456438645964828),(717,139104127639708),(720,138554573168874),(721,17181958379),(723,12080996517),(724,9445746396615687798937),(727,1153045214430625945),(731,72846488539946319787458718),(732,1053934680170930216),(736,126037416542789321274122322),(737,63140905975311754404091089074960515076),(742,1117021365884412015),(744,1044962121640099993),(750,115457101728133599696740407),(751,8855513644349353476263),(755,140203773485214),(756,628939433129441636185404776484),(757,121508652867741),(758,626470506366955863571967516825),(759,1139543211910054061),(760,195720250826797),(762,16711942363),(763,126456052408487),(766,1878059875398467634),(767,139103322218685),(768,1535779156087423050),(771,1927594522087743541),(773,106664977424553),(775,12544605724220924248118),(777,1860040527677186101),(780,819738698890780713),(782,120409141239967),(790,237501088940082),(795,12544821897003038195794),(797,441402794818551833),(798,3357559653234397970457),(799,15101321390),(800,12282282041),(801,1612398075589779559),(805,3025518259907626041369),(807,196271215050812),(810,14351972229807048187922),(813,9372081028507381792864),(816,15385025941027131113508),(820,4685968447312394436646),(822,8892159402627806052505),(830,242661032893111665791353634836),(843,14351864145614343290884),(845,14499438098204019703812),(846,102265051635863),(847,14647012050793696116740),(848,15973802150),(849,14942159955973048942596),(850,14794631044877875544068),(851,15089787958356128956422),(852,27985420396),(854,2089185),(855,3514709),(856,3547433),(857,229253677752355),(861,14315015698961427202052),(862,14499483139698522718212),(865,14942204997467551956996),(867,14351918195407746891782),(868,15503990879),(869,14610172612439680614406),(870,15495535255487798001684),(871,1044931881915941017),(872,846777896760844448),(873,130869835760325128897200163),(874,38387453497865138430500917),(877,1139540463198109884),(878,2547993),(879,3449113),(880,208915598368797),(881,3121433),(882,563003834994483253),(884,9445818463007429755053),(886,233103042428978),(887,231453774987314),(888,235302065684530),(889,1720444884227678255),(891,3514715),(892,3547451),(893,3383643),(896,4169446090902021226537),(897,15503646873),(899,3449129),(902,3219755),(904,1153054008375894176),(906,3416379),(907,9372081028500267327591),(911,3416373),(912,3449141),(915,3547445),(918,3449143),(920,3547447),(922,3383611),(923,3416411),(926,229254751731762),(927,17114800366),(929,127558852591727),(930,8389410893),(931,104579020214680094220443730),(932,3219787),(933,572019282264440900),(935,3252551),(937,1153033667343679648),(943,2974053),(946,3416405),(947,3449173),(952,1153024871250722991),(955,1603343596931948585),(960,3514721),(961,140204444623023),(963,3416421),(964,3449189),(965,186922480082969),(968,24764194929),(970,13245203628476823126052),(971,3481959),(973,3383659),(974,3416427),(976,3481963),(983,3481969),(984,7969822195093232361620),(985,227055728476210),(987,1603407919570575428),(989,93696436745360302324047897),(993,1153022121666224288),(996,195720318345284),(997,8855509141296394911912),(1002,38387564232380472663433271),(1010,486442641329258546),(1011,1139543212849496237),(1012,93997598262078939068661795),(1015,22817759252),(1016,8707921659766498492578),(1017,25502392397),(1019,229254751510547),(1021,117572721930475793989894150),(1022,1720444882952609847),(1024,4685954936510895005737),(1026,1387139475112747028),(1028,1013413282533736601),(1030,1148557009039614108),(1034,186923084062745),(1035,9187564034978769043592),(1039,131957099831405),(1040,4685981958111276548134),(1041,195720318378052),(1045,13557596355),(1046,122060287697055),(1047,1121528814205935791),(1048,140754200232105),(1050,1135044011469275160),(1054,1612358492768493606),(1060,1085498367852232860),(1062,1058449279075852442),(1064,1720444883556900943),(1066,170849024859902946555495235588),(1068,210563859537958),(1072,574473698252265855907775398024),(1075,1585336894333083728),(1081,12214829110),(1096,127005942538415),(1146,17114734814),(1163,986394981894971547),(1164,1153045214564843680),(1165,14462598659850004201478),(1166,1582191371073917402547305542893572),(1167,2089281327771555914135819929124868),(1169,1720444884026351671),(1170,12550840474),(1172,4685914399168258334775),(1173,1153058409375604920),(1174,140204713058526),(1175,1720444883825385534),(1178,13288808598),(1179,1071985916615409820),(1180,139103053766828),(1181,3137877),(1182,16712081592),(1183,93695551328666912121307177),(1184,1008898681950609445),(1185,3481957),(1187,4685936917166395187255),(1188,272379151208766884959312298022),(1189,572025879535648830),(1190,119988322814695694584037380),(1194,1085496718316355754),(1196,1630365194897940522),(1197,1139534415682797725),(1199,15503966358),(1201,195720318345252),(1202,3383655),(1204,255045269358160792482652389396),(1205,186924291891220),(1207,4685954936513512489010),(1208,4612172461068717056053),(1209,11400367093718708535338),(1210,195719982514212),(1212,3383679),(1213,32644797429120939409686569),(1216,16980213949),(1218,14094370921041806483550),(1219,12282405014),(1220,140203504656559),(1221,33249260510079333622497321),(1222,3416445),(1223,16175161575),(1226,169881123831858),(1227,16980074650),(1228,1603350194404778020),(1229,210015244378174),(1232,139104396091548),(1234,210015244394575),(1236,4685968444013859700768),(1237,15973810407),(1240,1612358493171146790),(1241,196819494158374),(1242,196819964190790),(1243,1612358493171146822),(1244,3121493),(1246,1135039063399334109),(1247,4611956265194912890916),(1250,25502392433),(1251,28186746993),(1253,100617059377302),(1254,193137688850243785514731831302),(1256,1896069324696117301),(1257,1153045214564941977),(1259,1860056472475123774),(1261,128651249950725),(1262,1085491220020134048),(1263,132506722296015),(1267,132507057873052),(1268,227065191194718),(1269,1720444883153936415),(1270,132506654728361),(1271,132506252460185),(1272,1153024870512320663),(1273,1612358492768493638),(1274,8892375605650046607528),(1275,140754199847065),(1276,12282306726),(1278,1663173),(1280,562167573919715776909369585446283225726982),(1281,68727060840516),(1283,25502392427),(1284,15973802153),(1286,139103322218668),(1287,38387453335714659312222246),(1291,8892402629444485013660),(1292,1630365194897940554),(1293,12550840490),(1294,210563725279268),(1297,1044962120432017571),(1299,15101313222),(1301,1720444884228071518),(1302,569483248557709473859642834972),(1305,1612349146650828835),(1306,3449191),(1308,9335137998565172445353),(1310,33249260510079333622521897),(1311,23575750731575332442406918),(1312,13208364209366475661353),(1313,11363446580124630417433),(1314,13691822243),(1316,1603340847884443689),(1318,16980074666),(1319,563003286043983904),(1321,572025879535648862),(1324,140754199961769),(1325,4611956265194912890921),(1327,1053937981860438183),(1328,208915598368821),(1329,28186746940),(1331,208915598811243),(1332,17114833118),(1333,2089281327771039405301756061679620),(1335,4685981958111276613694),(1336,4685981958111276711986),(1340,17114800350),(1341,140204712976559),(1342,563012083211141200),(1346,15705358435),(1350,140754603090095),(1352,11585127268431583174682),(1353,15503646889),(1354,113261980008599),(1355,196819964190758),(1357,1053941277240696884),(1359,1769960285570908164),(1360,123156108107928),(1362,14497136735),(1364,129205234262179),(1365,1720444883825385566),(1367,140754199969961),(1368,140203505017054),(1369,103366643736739),(1370,14647124667723489001476),(1371,12080865429),(1373,1071983718196175011),(1374,129205234262191),(1376,1153045212282880157),(1378,1711436585461702716),(1379,1603350194001715241),(1382,1720444883153903647),(1383,140204444532860),(1384,208915598319645),(1385,17114800353),(1386,55617229322867031479206024),(1388,77380144799411771899748512),(1389,122608164495519),(1390,140749837672603),(1391,7969822195093433688212),(1393,1153045214564942032),(1395,9445579743636118282393),(1398,1153054010859307228),(1399,112162871140533),(1400,1062978718233223331),(1402,12282405030),(1403,1044957723593662600),(1404,11437260581316170539046),(1405,9445818464107210014889),(1406,2842965),(1407,195718640074773),(1408,11363446580124630458393),(1409,4058747612061388652585),(1410,1135044005563695158),(1412,210563054059570),(1414,6936818044912346136743),(1415,4605253625684767295239665535438140985753780228),(1416,1878054926186668085),(1418,21103076649220553042591711637287256068),(1421,13208440772759499759657),(1426,122060287697049),(1427,9445818464107142709421),(1428,14899937487),(1431,9445881496906249781398),(1432,1751945887061426180),(1433,1765472632016846924),(1434,1499289),(1435,195721459228708),(1436,16711606425),(1437,16980328538),(1438,1612398076529352807),(1439,14093884491596093153335),(1441,1720568580225638479),(1445,1585320401456848921),(1446,1153044112771252383),(1447,1387141124581662749),(1449,1121523864524325000),(1450,12544920960799798345781),(1452,837759151493054619),(1453,70124486750212318741995656),(1455,16644915299),(1457,4169446102448839639090),(1461,16175186151),(1462,22817447955),(1463,229256563482677),(1466,1076482920313839767),(1467,131956429430987),(1468,103915929772194),(1470,196819494387719),(1473,563009333626552370),(1480,1873567271356948535),(1481,12282355881),(1484,255040736181485135105280311300),(1485,269893900405549592242462785540),(1487,13691756731),(1488,139103993028781),(1491,1080961228892078247),(1493,1071984270166646942),(1495,1076489519061254295),(1497,115461271246282647860666462),(1504,8892402629446632571036),(1505,1139543212715376827),(1506,8707709974640019710116),(1510,1612349146919657510),(1512,109413689368734),(1515,8892402629996791333040),(1516,9372063014105919160488),(1518,138554573144173),(1520,1144052860462170342),(1521,77380144844449417642082479),(1523,1747458233507364940),(1528,9372067517158945046702),(1535,1062978718233223341),(1536,1080992568865448047),(1539,1135006073419169829),(1541,1116992771669352507),(1543,1085491220020134047),(1548,129758144315567),(1549,136351656140851),(1552,106663500800151),(1553,13577366650333441122352),(1554,76775645045663053291045066),(1556,129205166956698),(1566,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c2a1868f08e1 0x290a051c647076a 0xa4c05a844d0032 0x2a6c11981dd05a2) (w 0x1d9c32383b50c62 0x2b442cc44778e42 0x198c33284bf06a6 0x14f423b87cd0fb6)) (q (w 0x5143188a9b0146 0x5342d583b50b1e 0x1642eb81d708b2 0x191c11981dd103e) (w 0x248c0d980288147 0x175c0eb85ab076a 0x8cc0ee881f00b2 0x16e202cc0a30c8e))) (q (q (w 0x28c102811d1602 0xa4c02c87db0e42 0x7741da86311536 0x17d202cc6470466) (w 0x28c02c853d090a 0x191c40f83b50a86 0xa4c4ca81d480b3 0x1e0c26f800c8147)) (q (w 0x47602c840e801b 0x1a4c147844909e5 0x36347800c83bb 0x8ce323881f076a) (w 0x51425b84090afd 0x12d411981d7000e 0x207c32383b500b2 0x186c57b85f88467)))) (q (q (q (w 0x112441784810812 0x1a3c2bc80350a9e 0x191c1da8059103e 0xed4243881e881f) (w 0x2e420744778c8e 0x103e32383b508ee 0x1d9c37782a70fdd 0x113433183590fb6)) (q (w 0x1d9c40a8098854f 0x10c4433877f0efa 0x16fc30d883710ca 0x276c2bc82a70b56) (w 0x8cc40f868f150a 0xed402c8007028a 0x15fc2a7811d0c8e 0xed440f865f081e))) (q (q (w 0x207a02cca9b0c8e 0xed402c81d7001a 0x191c1da86310c8e 0x266267882c80b3) (w 0x186443d82d3114d 0xc841888028823b 0x36c2b641458636 0xa4440a88b283af)) (q (w 0x1c5c47e423391c6 0x242c2d68904854f 0x18c41d8440f91fa 0x27143e68789158e) (w 0x103c2aa85ad1136 0x18c445843b18a92 0x27143e687891492 0x152447b8555113a))))) (q (q (q (q (w 0x2f742a4840f0762 0x103e2d5873e8763 0x15246008477921a 0xcdc47f43b18762) (w 0x11fe31888b6866f 0xec20ebc63103ad 0x29ec15f43b18c5e 0x12fe06f846e890b)) (q (w 0x137e60085ab09e1 0x103c19b447788ee 0x26aa19bc47709be 0xcde19b83b10b56) (w 0xec659c89d11195 0xf141e1837f0721 0x112c607437f8902 0xd402b839b078a))) (q (q (w 0x120422484870076 0x18c445c40578a92 0xf160bb87528723 0xeae4e283ab0f99) (w 0x121c16682df0bd1 0x6941d5890d127a 0x92407b800711fe 0x3de45286311172)) (q (w 0x103e47184b711dd 0x7ec23bc37311bd 0x103e32d840f096e 0x280c22f8097031d) (w 0xf9c1c583d089bf 0x55448d874909be 0x198c33382690b76 0x1f1c4bc87cd0ece)))) (q (q (q (w 0xf9e24785870c92 0x17542b8821d1781 0x22ac01f88cc843b 0xa843d9403f912e) (w 0x105c24644df8a1e 0xdb220bc3950822 0x13c6144869302fa 0x21e2279c54715f5)) (q (w 0xa9408e889305a2 0x20fc407891c823b 0x14f634983388a1f 0x3da1d7c475075d) (w 0x155407b457f8186 0x1d9c4e389128b33 0xe447488150c5e 0x15fc486847b01ee))) (q (q (w 0xe21c8c5990722 0x223a01cc0070a96 0x6d407b43918722 0x1f341d881628b33) (w 0xe40a88913138a 0x11ec07b83910a12 0x15fc486859911fe 0xa2c03240398c5e)) (q (w 0x13ec2c48bd681ef 0x3845d7415182ee 0x215c172884a8723 0x21b2172c2cf05aa) (w 0xc4c1fd43b18a92 0x2604032865d0282 0x15bc30d811907e2 0x4662e785930ae2)))))) (q (q (q (q (q (w 0x21b21f8c1b9041d 0xec410743fb8c5e 0x22404281f28aff 0x46c1ef4599834a) (w 0xc5c4aa857113ce 0x16643828b6f10b6 0xfec438857f0372 0xc5e1d885cf10a6)) (q (w 0x2dbc42d8331126d 0xfc42cc43df8e0a 0x21c41d8831707be 0xc5e2e7885307f6) (w 0x6e42cc831d0e09 0xfec438831b041e 0x108a18ec8530762 0x1a3c16283df95ba))) (q (q (w 0xc4c43681b305be 0x16643828b6f10b6 0x21c41d8820f0372 0x38c0ca81e307f6) (w 0x214c1d881e9041e 0x215a0f1c31d062e 0xb3416781b90586 0x1eb4383813303e6)) (q (w 0x214c0d28089010a 0x78c43485870c12 0xfec43880890116 0x78e318886c8267) (w 0xd1c3d641338266 0x22c43483370c0a 0x11c03382770112 0x124035804b00d2)))) (q (q (q (w 0x1b8c32441f38266 0x11c442580b501e2 0xb940f985430d1e 0x9dc04280870b02) (w 0x12c034804700ce 0x78c429804900d6 0x18bc43840f18266 0x3c643680f10267)) (q (w 0x121c42582d50359 0x58c003885d089a 0x2160788085010e 0x22c2c387910c11) (w 0x4cc04288690112 0xbb4336408590da 0x22613281dc810f 0x5a2043c28f010d))) (q (q (w 0x21b4042884f0a96 0x28b2045c86d08f6 0x11c025808b06e6 0x19c034804900d6) (w 0x11c0618868808f 0x21c4042884f10da 0x9c43a404787f6 0x21442782ef008e)) (q (w 0x9342b8402790da 0x8940b140478b4e 0x12e2a281188093 0x142428588fb1206) (w 0x12a033c6890c5e 0x154c57d404b8d12 0x11f42f680f880d3 0x157c157888b0152))))) (q (q (q (q (w 0x235c14a831b0b26 0x2604222862f0666 0x21625381cc80d7 0x1c74154806b0775) (w 0x235c14a831b0f66 0x21459d844d0666 0x694033862f1302 0x22842a98a3880cf)) (q (w 0x164c317844500ce 0x1ba449c40679302 0xe344862f0006 0xa3415a89f10759) (w 0x60c10e80030922 0x19c32e89390952 0x18bc31988b50096 0xdaa035c6890b26))) (q (q (w 0x21614685ef02a2 0x18cc45a80670cba 0x22e34485930c5e 0x1bdc303899711ad) (w 0x23c40a084b7091a 0x11340458a0d00ca 0x14241e3806b1676 0x19c1d989110cba)) (q (w 0x164c3448633116a 0x1ae025862f11f6 0x35446b81fd1115 0xc4c46b408b932e) (w 0x231c149837d069a 0x23c40a084b70116 0x2142268a0d00ca 0x244432e85091676)))) (q (q (q (w 0x16242d588fb0766 0x12c033806b0ade 0x164c3178633116a 0x4e41d640858d12) (w 0x24e4001861d048e 0x15bc2ba8589010a 0x12c033865d00d6 0x164c3178633116a)) (q (w 0x22c60540038d12 0x8b414a801306fa 0x20ac03b401391ae 0x12dc009822b0626) (w 0x23c422685ab0b12 0x2cec2b785751832 0x8241fa84ab07fe 0x2444001806100c6))) (q (q (w 0x1424033865d0766 0x18cc45a804b11f6 0xe2c9862f0d12 0x210a009c29d1299) (w 0x207452485870c5e 0x2712025c54f1076 0x19ec421883b085e 0xc601880330cea)) (q (w 0x211c1b986851085 0x1a3c41d40318062 0xafa018c83f0062 0x58c41f4033951a) (w 0xb34171802e80cf 0x1cc441f8031155e 0xbe0338b7d0f32 0xb416a84711035))))))) (q (q (q (q (q (q (w 0x19c017881d0096 0x1e4c3cc87870d62 0x142441f803116fa 0xb41228832805b) (w 0x11f42e8402d88f6 0x632017c54d0742 0x11645d54031899a 0xb6016883e8097)) (q (w 0x11241a584f10c7d 0x1a0c266850080cf 0x19e241806680d7 0x25e437d8a2b07cd) (w 0x161c18586490f8e 0x216013802d089a 0x6c2022c26b0089 0x2af415a408b948a))) (q (q (w 0x12d426784cb187a 0x3562a6815c8153 0x235c47d8947118d 0x306c46b40f19222) (w 0xed43278b3681f3 0x247a08cc90f1206 0x9c5354133804e 0x57601386ba8273)) (q (w 0x14a0c1c0270d79 0x9c3614053804e 0x6c601386a4835b 0x1be016802700dd) (w 0x73601680270d4d 0x78e013802d0d8d 0x7ce01680270d95 0x7f601680271235)))) (q (q (q (w 0x1a7a104c02d0d2d 0xb434d421d805a 0x160168004844b 0x2ca115c02d0d45) (w 0xb451f40b3805a 0x9c0168b14845b 0xb401380ce848f 0x936016827a819f)) (q (w 0x2cc20c7c02d031d 0xb454f4265805a 0xb4013807484d7 0xb4013802080eb) (w 0x9de0168ab48043 0x9ee0168027161d 0xabe01680271401 0x2e6a171c0271731))) (q (q (w 0xb411a42e5804e 0x9c3fd4235804e 0xb419f4317805a 0xb426d431d804e) (w 0xcae013832a867f 0x7fe013802d03fd 0xd1e013802d0b85 0xd2e016802710a9)) (q (w 0xa5e013802d052d 0xd5a09dc0270275 0x27321abc02d004e 0x56a1d8c02d004e) (w 0xb41e4415b805a 0x9c07643b3804e 0x9c28740ed805a 0x4e0168012804f))))) (q (q (q (q (w 0x572016c20902b9 0x58446343bb8caa 0x42411241619142 0x1d340d3819f00a6) (w 0x1e448141098ea2 0xf2602c864880f3 0x1b421f3caef0625 0xcdc03c43f185b6)) (q (w 0x14ac208845c80f3 0x1f6c3ec8a350f3a 0x14442da840d0cc6 0x103606f82c487f7) (w 0x2f12217c74f03e5 0x260436d44459302 0x42c17d84ea88e3 0x1246169893e85f7))) (q (q (w 0xe0e1c183a31849 0x1c8422d862b0555 0x239c05a8a630ece 0xdcc02442ab8c5e) (w 0x2e433f868f0072 0x22f454988df14b2 0x18bc47382ab05a2 0x1a3c4cc80488557)) (q (w 0x2abc05c88df0cfe 0x11840108555023e 0x2d43c4876716da 0x239c155832905de) (w 0x1a3c1b3411f8c5e 0x19242c388e3051e 0x47c3e682ef11ce 0x47e31782ab0636)))) (q (q (q (w 0x58a155c8590cc9 0xbc440411f823e 0x19fc01c4329823e 0x239c19488df06e6) (w 0x1a3c47143298c5e 0x47c44089f70652 0x238c1228476823f 0x239c16f847b0056)) (q (w 0x237a194c0390c5e 0x238c03a84778492 0x225c0b18631009e 0x56a03ac8e7023e) (w 0x92446f85090cc2 0x26fc19380750bf6 0x58c14981a5059e 0xe445e811f112e))) (q (q (w 0x2cec271832911ce 0xc9e2dd81fc80eb 0x299a194c6311155 0x13363bb89430f9e) (w 0x2cec473811f112e 0x15e08f805689b7 0x22f40dc82df0585 0x15c46f8b1b107a)) (q (w 0x2b1c3c289650072 0x1d446e84db11c6 0x2cec473811f112e 0xad226dc32911c2) (w 0xe7c1cd80e300ee 0x152411f81450626 0x22f416782011552 0xdcc46f8587034a)))))) (q (q (q (q (q (w 0x22ac47184db0072 0x225c59d88e70c62 0xf7c189439b823e 0xe6c1cfc2df058a) (w 0xe6e03a88dd0d22 0x23741cd868d073d 0xf1415a43df80ea 0xf165eb8441088e)) (q (w 0x70c0f886610e09 0xb3c14981a50a12 0x47c44b83df117a 0x11dc0f8c6311156) (w 0x237434683c504f2 0x7c21e2c39b00ea 0x5dc46f836b04f2 0x1a3426d85890b9e))) (q (q (w 0x110603a88dd0736 0x136c2208abd0789 0x7c410788de878b 0x2c341b582790c2a) (w 0x279c0bd8711023e 0x237434684db078a 0x7c61ef839b00ea 0x111c348854f0c49)) (q (w 0x1844495420f8b2a 0x16440ad42798d22 0xb3c154897b0e3e 0x22f2154c1a50526) (w 0xaa414481e50586 0x135c50b854311be 0x17ec107835b04f2 0x239c01c811f112e)))) (q (q (q (w 0x18c445584db1676 0x1d446e86910636 0x83e0f88331173e 0x22f41618ba70671) (w 0xb3416a82cf1102 0x83c47185870402 0x1d446e8691065e 0x22ac0d28b3b11ce)) (q (w 0xc6c08f88970c62 0x18c401f41f183e2 0x7c408f80390bf6 0x22f416f8240807f) (w 0x1d446e80390552 0xc8408f889711c6 0xa401f8b3b11ce 0x15c46f41f183e2))) (q (q (w 0x238c03a88dd03e2 0x3401fc329007e 0x2b14106814480af 0x250c3cd87cf12b2) (w 0x47c44b87770f0a 0x15c19b88e111c6 0x15e01f83b70652 0x15e02b862f11cd)) (q (w 0x3f208fc42f0729 0x1ec207ec15f02ca 0xe8c1ec414585da 0x2bc05b802c82bf) (w 0x2be09f8422805b 0x14ea09fc70d03f9 0x8941c4416584e2 0x1eac4da8a330496))))) (q (q (q (q (w 0x92456741f18f26 0x83e1d780068403 0x9064d281e317cd 0x283a13cc31702b9) (w 0xc4a0dfc5bd037e 0xc6c1cf407780ee 0x1c7c58882b111b2 0xaa6100803f089a)) (q (w 0x198c33284c10761 0x1e4c3ec841d0382 0xb5444642b18a12 0xb43488b390552) (w 0x25d40d381ef0716 0x142415887870d66 0x204c47e82a701b6 0x83c01f844d1226))) (q (q (w 0x22dc603890b1146 0x92415b82010c62 0x23f41538b0283df 0x7bc46482930492) (w 0x11344518631116e 0x7be100820f007e 0x7ba107c4cb1651 0x24ec5aa41ef8172)) (q (w 0xfc0c88b39089a 0x7bc47982051526 0xa9e31888b70402 0xfc3ed844d0ddd) (w 0x23f400381910a12 0xa4c10081ef11e6 0x18c445b82a71192 0x1e2404e8974854f)))) (q (q (q (w 0xfc3ed8631180e 0x1c0c8840f054e 0x7bc479824511fa 0x804489890b08f6) (w 0x2d541498b04813b 0x5541c582968323 0x2144333848f12ea 0x25e44b286fb1286)) (q (w 0x204c0c887630ed2 0x7ec01f844d1226 0x23f4003820111e6 0x20d20c8c47f034a) (w 0x142404e8191027a 0x80401f844d11fa 0x94451847f000e 0x25a201fc09d08f6))) (q (q (w 0x228c60388c90726 0x2d401283f90076 0x1204446863102c6 0x142401f84870892) (w 0x92404e854f11fa 0x13040fe403b8c5e 0xa8c17f82250cd6 0xaf436e80ee807f)) (q (w 0xb142168b74813b 0x19fc16f86710586 0xb7c32241918e7e 0x7be347854f08f6) (w 0x14d434788311281 0x22fc14987b30e3a 0x1134243888303de 0x1c475850900ae)))))))) (q (q (q (q (q (q (q (w 0x11ec2a7816302d2 0x226423d883083df 0x18c433f88ad06ca 0x14242268191117e) (w 0x1c475865b00ae 0x23bc2c386470492 0x9145d941ef83de 0x11ec012847b0072)) (q (w 0x12dc072807483f7 0xa45b787d903f6 0x3960b181ef0072 0x18da0fdc0251879) (w 0x218402189c51372 0xbbc02480470b6a 0x16ac0fd89850186 0x58c15285550cc6))) (q (q (w 0x6cc02b84b7089a 0x11ec0f7803901ca 0x2af40f34047836a 0x65c1798043017e) (w 0xf1c57880250aaa 0x193424685790636 0x1cdc40a86490792 0x1f6c3ec8767131a)) (q (w 0xa9423d81b5008e 0x15c25b844d02c6 0x7bc01c80e50366 0xddc28d8530804b) (w 0xd2408e80b5027a 0x191c0588293089a 0xdcc4018084808f 0x18c41b08047003a)))) (q (q (q (w 0x1c02b84b70c8e 0x12624380478072 0x164443c81a502b5 0xa4c39e8b83027a) (w 0x9a419f40bf8a12 0x25e43be81351686 0x1d8c3b287670e8a 0x224c307887d0612)) (q (w 0x58c16680bf0fea 0x15c25b844d0056 0x11c2fd8039000e 0x11ec0f780250492) (w 0x92402486310a12 0x192a015c1ef004a 0x22140b182d3034a 0x1134015889b1182))) (q (q (w 0x924024800700ae 0x8ca003c1ef004a 0x2dbc01481b3138a 0x1f6c3ec8767131a) (w 0x8cc57e8746804b 0x6cc02b844d138a 0x1934530831b0052 0xae01c863102c6)) (q (w 0x9a40aa85bb0761 0x12dc24786670cc6 0x6cc02b8233089a 0x58c01282b705ee) (w 0x1f343b380390c62 0x1c01587c70df6 0x8b4527404783de 0x15c331810b0b76))))) (q (q (q (q (w 0x27ac5498205081e 0x18c401286f3009e 0x1f1c37d80390c8e 0xa4402380290642) (w 0xac3e687670f16 0x960f78163000e 0x1134027820500e9 0x11c01480250057)) (q (w 0xaa012c1ef0c62 0x1424157402b8c62 0x2a1402b8559096e 0x27ac3d98a93040a) (w 0xa543188039009e 0x1f643e3802b02c6 0x1c0f78b6f14c2 0xae0b180250bf6))) (q (q (w 0x123c0aa84150761 0x1bec3338269091a 0x19341ac87c712f2 0xadc347839f0636) (w 0xa40d98057089a 0xa40d98057096e 0x1c0f780390056 0x960c88007804a)) (q (w 0x15f2015c05b057d 0xc2a023c0070cfe 0x7f42d684b907a2 0x89412581f10eb6) (w 0xa7c1c5838d000a 0x61c51a87af0126 0x1f3c4c68b831406 0x27142c383ab0f9a)))) (q (q (q (w 0x340034049889a 0x2e0c1db8a84801b 0x230447c82930b0e 0x1c0538057089a) (w 0x58c0068047004a 0x9637d819a801b 0xf2418c87c70202 0xa4337898904e6)) (q (w 0x12d415f85090dca 0x29c02b844d14f2 0x19fc0068163000e 0x14240244007800e) (w 0x14244ca8534801b 0x74444889f034a 0x2c200ec29311f2 0x2a1402c864712e2))) (q (q (w 0xc641388a5e808f 0xb0c19783310846 0x11c16f839f058a 0x6cc02b844d15a6) (w 0x11e003869102c6 0x108c614856103c9 0xe7c16282c30662 0x1f2c4f8404985be)) (q (w 0x16e3b88bf1056a 0xad203ac31b14b5 0x19143b8805b035e 0x16e348848115a6) (w 0xad43ec82290b81 0x11b40d784b50152 0x11340038ad30072 0xc4a054c1b300ae)))))) (q (q (q (q (q (w 0x16c17880a90b1a 0x741a182cf00ea 0x11c02480b10526 0x191c56980390d22) (w 0x58c0d98057089a 0x9140038481041e 0x1c05c80070902 0xad4200882e803b)) (q (w 0x133c40b804786fe 0x83c4188409006a 0x121c224868d0a9e 0x760038481003a) (w 0x75a024c1a50a69 0x1c56980390172 0x2d4a00ec01d0052 0xd426584cf008e))) (q (q (w 0x112424380b90812 0x1e003801d0a9e 0x1ecc357851908bd 0x76156871d0e4a) (w 0x1d5200ac0150129 0xa3c0a74029843a 0x16e3f38a0c808f 0x7b203ac44913ba)) (q (w 0xbb457340a988f2 0x288c28184be8163 0x1aa05cc3a10a8a 0x2e2035c47902fa) (w 0x11342fe40b988ea 0x2cc1f682e4817f 0x4d427386490c9a 0x2ce3bf87cd0fb6)))) (q (q (q (w 0xad2003c0070075 0x2bc188403b8452 0x39609b832a8187 0xd9a08ec58f0305) (w 0x3da09ac28f05ce 0x260422b836702f6 0x59c4d040f78d16 0x4de349805b0cba)) (q (w 0x39c3dd80c70265 0x1a4c56c8470818f 0x26844c08ac082b7 0x58e30686930b3a) (w 0xc6202bc05711c9 0x59e18880af815e 0x646340803311e9 0x2520cbc3171245))) (q (q (w 0x19e42d141af8a4a 0x6d60c18b328367 0x24420ebc43502b9 0x2bc55940398072) (w 0x4fc10b40af832a 0x6560538056827f 0x44a015c02b0a6d 0x3644e541e780da)) (q (w 0x7be2428a6883db 0x108a0fdc007121d 0x8060ac822f00be 0x240c45084cd1169) (w 0x30a102c007121e 0x59a061c1590402 0x29c3378b2f04e6 0xc420acc07d0102))))) (q (q (q (q (w 0xb2c0ac827106ba 0x62c0f24201858a 0x4620c5c2010596 0xacc45088b5034a) (w 0x62c55981d10636 0x46600382c50596 0x62e2eb82bf0ce5 0x74605381f90409)) (q (w 0x7840c5890903b2 0x46600381190596 0x62e00381d11211 0x5620e8c2bf11e9) (w 0x62a0acc1d10d02 0x59c138815913f2 0x7e20b3c0a70232 0x27e4102418b814e))) (q (q (w 0x30c05781591212 0x62c053811902ce 0xf9427340a7800e 0x163c354830b0efa) (w 0x30e0038556815f 0x222a08cc00711f5 0x1c31a4159800e 0x62e003890882cf)) (q (w 0xbd20e8c007118d 0x1c48141d9800e 0x7e6003880e83c3 0x2282100c00711e1) (w 0x1c5ec4205800e 0x8ce0038306845b 0xed2122c00717c1 0x1c1df4249800e)))) (q (q (q (w 0x34600380d08497 0x3c2134c00716bd 0x1c01340f1800e 0x3e600380f8804f) (w 0x17320b0c00702c1 0x25449a4007800e 0x21cc1a68a6e8523 0xa5e0c580390232)) (q (w 0x1d341ca840b0259 0x3c4227826b0e32 0xe408c85b503f2 0xa9e24f8056825b) (w 0x83a154c49900ad 0x176421b420f88ea 0x2263458088855b 0xd2a157c2750bbd))) (q (q (w 0x153405e40238046 0x976345825c817b 0x111200fc01f0059 0x5242f5402d80c6) (w 0xac63f983468293 0x8fa0dfc353037d 0x15a00bc017074a 0xf7402b423f87aa)) (q (w 0xade26a80568567 0x15a15ec3db00ad 0x128c02b42bf8942 0xb96252805685bf) (w 0x15a176c4c500ad 0x132402b42ef898e 0xbce26c805685e3 0x15a17ac4a700ad))))))) (q (q (q (q (q (q (w 0x46c02b41218242 0xbfe24980568237 0x15a08bc11700ad 0x12a402b4307892a) (w 0x30606080568613 0x15a18bc91700ad 0x127402b43218936 0x49e244812680af)) (q (w 0x12ba194c4890751 0x1224258432b8912 0xcc61d28382865f 0x19f219bc20f0569) (w 0xcc496433f852a 0x7140e640338cee 0xe543a68751044a 0xd0e319856c838b))) (q (q (w 0xd1e0f0857b0315 0xd1a055c0ab0045 0x3e41e743498322 0xd6e37c830c8697) (w 0xd9a1aec2950685 0xd8616d83050636 0xb8416280e102fd 0x1a240c4836d00c2)) (q (w 0xd820c4c2db051e 0x62433587d90e2a 0xd8610a8689051e 0x6f40d186d30f31) (w 0x8540cf8361040a 0x5c40ac41bd8a16 0xe5420582c909d2 0x1e0454b89b50372)))) (q (q (q (w 0x149c39187250f2e 0x149a1b0c44f034a 0x1f6c3b3872112d6 0xd8410281890cd6) (w 0x9ac132874d02ba 0x160c22781bd003e 0xd860fc82010b0a 0xb2414c82d502b1)) (q (w 0x2a5c29381b90046 0x62410281a512ea 0x1c9c3c28797037a 0x18b430986ed06fa) (w 0x464319856d06c2 0xe41a3835d000e 0x78428585850692 0x71c36940238492))) (q (q (w 0x6f62858215033e 0x56433481b9010d 0x9940ae831f03aa 0x15b44008205037a) (w 0x1f842c2858303f2 0x1f6c390834d06fa 0x18cc0e8850b0bba 0xe408c80070046)) (q (w 0x9241a3834906ba 0xeec186402383c2 0x1f6439087150a4e 0x1164335814d0fb6) (w 0x1fa457c414d8b56 0x74410281610376 0x6f634484f28377 0x24a4226814d0376))))) (q (q (q (q (w 0x7e40008215033e 0x15b40e8834d0a16 0xc1418f815c8003 0x145438a87f70412) (w 0xc320a6c7db0fb2 0x18b439c873102a6 0x5740fe82650dde 0x25cc29341538306)) (q (w 0x5840d28153063e 0x17142e381bd040a 0x7e40a6866b0b56 0x15b40e8834d0a16) (w 0x334160414d8002 0x75416781030396 0x1c5418f8b4f1522 0x1bfc0ae87210e5a))) (q (q (w 0x9943ed87d90db2 0xdf4335845104d6 0x40a682130aba 0x7441a686330ada) (w 0x160c28581f90af2 0x629480390b0a 0x1c84293851d0639 0x9943ed815d0ece)) (q (w 0x3360fc837d0cd6 0x1c8422f851d0a4d 0x562081c0b70ece 0x1abc3c5814d8e06) (w 0x142c06641538e4a 0x157401c85850b06 0x54c0ed41bb842a 0x5c4366415382b2)))) (q (q (q (w 0x76c132872102ba 0x7e40ac8153016a 0x2cd42c285830402 0xc0c0c48205034a) (w 0xe410a81bb05f2 0x3844af41538002 0x6ee2a2804b05e6 0x113408187730215)) (q (w 0x20541d986008217 0x113438181590216 0x7e41a783510376 0x275c3b1410b8b0a) (w 0x6f63818159102a 0x72e01c850b06f9 0x1d6c37581e707d1 0x149c18680530362))) (q (q (w 0x1f6439087150f3a 0x334335819f0fb6 0x6f40e58451089e 0x160c28581f90216) (w 0x54c00080390b0a 0x42d58b6a8003 0xbcc15b82b48003 0x8c0008342819b)) (q (w 0x9241a3834906ba 0x67c293400183c2 0x7e40fe80270306 0xa3c2a985508047) (w 0x8c12b81c1040a 0x28d4377851508a2 0x142c01c81190e42 0xf1c153410b83c2)))))) (q (q (q (q (q (w 0x54e18685670202 0xd340e88189009d 0x1a2408587db125e 0x12ec25e81e10232) (w 0x13e2b682010072 0x42e1a681bb03a1 0xf8413f841b0fcd 0x9c17a837100ca)) (q (w 0x4040838321054e 0x60c095831f0466 0x7e4109821503fa 0x41e2b682f703c2) (w 0xc140a9831f04f1 0x7e439c879f020e 0x8a083c56d03c2 0x171c377851508a2))) (q (q (w 0x9aa011c7210a16 0x60c0818527033e 0x1d6c1f441038e42 0x67c39d80050f42) (w 0x142c18f8527060a 0x1e8a002c44f08a2 0x1bac1f4811306b6 0x1402981b10eb6)) (q (w 0x1bbc2858451089e 0x8c08181fd0426 0x13c08581070e42 0x12f425d86330ada) (w 0xd7400084b5096e 0x142c10081f90af2 0xd1c12485850b06 0x60f083490072)))) (q (q (q (w 0x1164002c1210625 0x104c1a3833316d6 0x19aa011c2490002 0x156c04b811102aa) (w 0x1dcc3ed848d0336 0x6c4375844d0dde 0x1bbc3b9819b025e 0x160c28581f908b6)) (q (w 0x113401c84b70b0a 0x804226850b08ce 0x40f083490046 0x12dc226896e8047) (w 0x20040e8404f8402 0xa3c289855080a7 0x3d423940978d12 0xd9c1b583a302fe))) (q (q (w 0x87c14682b50182 0x48417f80650506 0xc4c18482f50b4e 0x18cc1998bc3149a) (w 0x46402780f58d12 0xe41a385790046 0x420981e10692 0xbd403240238492)) (q (w 0x41e25a895e8207 0x1dc41b38ab3036d 0x66a085c3110586 0x1bec03282f5096e) (w 0x1e2c1b587630486 0x42c16e81591542 0x265c08081410622 0x2f0c2b6829303a2))))) (q (q (q (q (w 0x18ac34486330666 0xe400084130046 0x15e412483470692 0x943b140018402) (w 0x12dc26986628047 0x12dc05940258c56 0x44606083188167 0x2c942368285035d)) (q (w 0x40e18481028227 0x12a097c261027d 0x5e00b89f505e6 0xad411380e30221) (w 0xc841fa80d28097 0xabc16440d3854e 0x38e33c8a690cde 0x1bbc3ed855d1245))) (q (q (w 0x4440c880388223 0x283414684248223 0xe209fc6930cba 0xc6c0ae813f032e) (w 0xc341828131021a 0x160c0fc85790222 0x1f6c31686f90b0a 0x2c01c410d8dde)) (q (w 0x1134086400b869a 0x1a74140400b8016 0x19741a282ed0642 0x15e4134800b05be) (w 0x3e420981d103c2 0x2e00083470d26 0x922086c2d102b1 0x6429a400b8016)))) (q (q (q (w 0xdac0be8159016a 0xa343d987630e3a 0xd1c2b68a0d0526 0x1a2c319865d04d2) (w 0x74400085790666 0x2c02c81fb089a 0x16612b82168033 0x9241a382df1785)) (q (w 0x6400580010af2 0x48417883208017 0xa2413a86208033 0x444320833e8223) (w 0xccc4c08413088e 0x56405a86930636 0x18cc2b682890a7a 0x444133865c8223))) (q (q (w 0xbb431f844d0512 0x15e412482690d26 0x922088c0010016 0x111c57141318bfe) (w 0x434982491302 0x4c600081310222 0x4fe15f82e500c9 0xa34098869306d5)) (q (w 0x54e0008249141a 0x86c0f28c210595 0x265c5268329024e 0x69400e82950826) (w 0xb64102856d016a 0x11641b382cd05b6 0x5f427d8159026e 0x1134146815302ee))))))))) (q (q (q (q (q (q (q (q (w 0x92416f8a0d095a 0x44400086930016 0x1974124400b8262 0x15e400086930016) (w 0xe941c240018262 0x18c02f832e8017 0x224454a82c4803b 0xb541a0856c80bf)) (q (w 0x4c600083468223 0x26da09bc11b00ad 0x2cf401c4153838a 0x11341c38195077a) (w 0x141a0aac45b08c2 0x2b7a0c1c68b141a 0x16dc050418988fa 0x154c1478081087e))) (q (q (w 0x2842ec80bc8103 0x21c2a9828f04ea 0x27f45bb83bc832f 0x11f407f8ab700ae) (w 0x56039801481ff 0x5d407e82f302d5 0x8fc15440fd81ae 0xaf417782a882d7)) (q (w 0x6be15e856e8337 0x53a0d8c3450161 0xb1a0dbc28b04a6 0xacc02b41bd81ae) (w 0x46c286814b0176 0x16941fe81828177 0x9120a5c68b036e 0x11a419041b7805e)))) (q (q (q (w 0xb1c07f84f7038b 0x5e402180bb08fa 0x29c401781188177 0xa4c0e5c44d096e) (w 0xc2405d41d58402 0xb342cd805503aa 0xe40db818b0ada 0xd5a05dc16103a2)) (q (w 0x159409281f7033e 0x28ac49185210be2 0x1f643c287a10c06 0x1ecc37687e50f56) (w 0xdd20eac2930e7a 0x1484092819f0052 0x7c43c3879d0f92 0x113c017811907f6))) (q (q (w 0x15e4014c1f908a2 0x1e413481d5089a 0x7440b080bb03c2 0xe40c5856d0af2) (w 0x5f40a585a08177 0x256c143863e8297 0x1a2c2cd80550162 0x120c0a581b700ab)) (q (w 0x52a058c1610176 0xf4a05dc4830732 0x1c200acadf002a 0x1e040b681750bce) (w 0x7ec10089c50fa2 0x5623e801480e3 0x2ec0c5819300e2 0x6cc16681610162))))) (q (q (q (q (w 0x10cc11240718162 0x14843a682b90212 0xe2c20b80d11466 0x1e4c3c286f7071a) (w 0x1bc431687e516c6 0x7e422680bf0f66 0x62c08c85ad0526 0x168413481ef0177)) (q (w 0x2c40ca807103c2 0x1c62b6857903a2 0x2c60e8810d0ad9 0x154c5ad82510415) (w 0x1a240d840d18086 0x342084c28f1342 0x5840588071051e 0x65c0344071859a))) (q (q (w 0x122c0c786ee81a3 0x55c0fe80ed021e 0x43611f806481db 0x53c32e828b1419) (w 0x1fc040410f8d16 0x4342b7407f817a 0x2f62f181ae8103 0x1da086c5bd064d)) (q (w 0xacc11f82b5173e 0x6c048856f057a 0x178c00282b480ef 0xccc002c0770036) (w 0x2ffc18383808037 0x110c4c040778446 0x1a2c08785ff0b5e 0x2c401781608123)))) (q (q (q (w 0x1cc0478206821f 0x6042ba87f10bee 0xccc03180610086 0x2ec0ca408f8cba) (w 0xccc20987d50072 0x62c2d681310cba 0x2ee0f081190a22 0x744166810f011e)) (q (w 0x2445bb84310ada 0x23e0b080b100e2 0x1c42b680bb03a1 0x23c0ba82b51832) (w 0x10c45bb843b021e 0x58405880710122 0x12dc0d98038811f 0x142430386f7091a))) (q (q (w 0xf1c100823f089a 0x11f432183bc8177 0x4c422e879f146a 0x15b408c80bb03c2) (w 0x2c404880430316 0x1974199841302c2 0x1c40478405078e 0x23e0b080b1005e)) (q (w 0x1144227878703e1 0x4c42d687e50f92 0x15b414981f903c2 0x2ee284818b03a2) (w 0x80c1dc835f15bd 0x1fc42fb8073040e 0x46405d81810aea 0x23c1c383f3021e)))))) (q (q (q (q (q (w 0x5840588043059a 0x1974199806300c2 0x7c22d406380e2 0x113420982150422) (w 0xf3409885650ec6 0x20340278038803f 0x1ecc3cf845d003e 0x4c42d685110dde)) (q (w 0x15b4149807103c2 0x11341f1806103a2 0x29c2027c11905ea 0xa4c4068039096e) (w 0x8040c581d10ada 0x58405880710122 0xe425b80f080e7 0x2c403880910402))) (q (q (w 0x13c03981b302c2 0x1c4048818b0232 0x113403081610162 0x2c4017806305ea) (w 0x29c408c404f82c2 0xbd422684b7021e 0x62c0e8856d0526 0x2c403880910402)) (q (w 0x13c33c803902c2 0x104c1c9829680c7 0x2adc079831308de 0x23e2fb8ad480e7) (w 0x1ebc0e481c70259 0xd3414b87dd1042 0x23c52684130ffa 0x62c0f4801506c6)))) (q (q (q (w 0x19e403086470086 0x5840e882cd0232 0x13c33c80390162 0xe4c0148b6280c3) (w 0xef40f0813104d2 0xaa45bb83f3047e 0x18425a84b708fa 0x15b414981190b6a)) (q (w 0x804021818b03a2 0x58405880710122 0x18c02786790072 0x9a403c81d4809f) (w 0x15b40e881e10262 0x2c2451540618316 0x15b414981e104d2 0xbc027406383a2))) (q (q (w 0x802027c0b102c2 0x1dc03240bb8396 0x18c078830900ef 0x552031c0710cbe) (w 0x1e243b38a3515fe 0x198c4d487db0862 0x11f4048820100c6 0x66408c818b0b6a)) (q (w 0xa2c017808f005a 0x1c416680b10086 0x584027830900ca 0x18c25a811280c7) (w 0x23c0b6802d0356 0xa2c017847d002a 0xb3405d830900ca 0x62c0e8856d0526))))) (q (q (q (q (w 0x2c403880910086 0x622016c04f02c2 0x6541958179028e 0xb401c40638122) (w 0x2c403882cd00c6 0xa2016c04f02c2 0x1e4030818b089a 0x7440f0813104d2)) (q (w 0xe40b080b10ada 0x2604016865d0cf2 0x2d62030c071009e 0x44c15a8145157a) (w 0x11f407e82bd156e 0x12d425b82a90642 0x252031c2010086 0x1cc2ba80fb0566))) (q (q (w 0x54145808f0442 0x11f4017804300ca 0x3fc55b81c480e7 0x1cc0bc814507a6) (w 0x29c2021c47d0086 0x4640218073889a 0x184031818b005e 0xb432e86790072)) (q (w 0x191c048804f1302 0x15b41498071059a 0xb6058816103a2 0x197c05881b702c1) (w 0x51c00a4043805a 0x120c0be8adf00d6 0x13e0ba81bc802b 0x804017800d0231)))) (q (q (q (w 0x10c01c8195002a 0xb340c5802d03f6 0x7440fc80b102c2 0x1f6400783ac802b) (w 0x15ac1598b6f012a 0x3e2b983110826 0x294a016cb6f1721 0xc540608525096a)) (q (w 0x1c2a0802d0826 0x7ec5bc800f0002 0x73c34086890072 0x284367861f0bee) (w 0x21c034804f0402 0x19c03f8553032e 0x1c405881d1059a 0x58400a828f0ada))) (q (q (w 0x172c0e482aa801f 0xacc2b7401586a6 0xb450b80c0805b 0xcb4002402d8236) (w 0x165c0a8836e800b 0xafc09f833d051a 0x97c1bc811e8087 0x10742b182eb097a)) (q (w 0x2aac2888bcd13e6 0x78401c8119000e 0x18f42b6404f8262 0x1860ac81d10162) (w 0x2a2031c2bd0551 0x15b2035c17d0956 0xb7417481d1147a 0x5f416f825d089a))))))) (q (q (q (q (q (q (w 0x2024029856c80e3 0x19742d486170c66 0x8140be85bf00e2 0x14440358981008e) (w 0x265c20940478d0e 0x7040d182eb007e 0x1e144bc89650f36 0x208c3f28371024e)) (q (w 0x10ac1de83870896 0x4c428881f9080e 0x14e22685bf0ab2 0xfc035ca4d0825) (w 0x158c175812306f2 0x1e6c3d989f30346 0x258c3c2897912ca 0x95c13982550332))) (q (q (w 0xdac27c80530bf2 0xa342cf84d1089a 0x28342ff805b095a 0x4c428881f905be) (w 0x1a1c2df865f0ab2 0x22401a82050892 0x104a01fc119008e 0x4442b6831b0012)) (q (w 0x1a1c1a0865d1786 0x1d2004c089040a 0x26840b1817b08ea 0x1564098803f0012) (w 0x2608c804702b2 0xd201fc2950825 0x125c55d83c30522 0x176c2a284490a72)))) (q (q (q (w 0x104a023c3a108ea 0x123a029c1d10696 0x9a02dc62b0602 0xf5c3c940718346) (w 0x4c40138071042a 0x4842c440718ab2 0xb7c154402d805a 0x11741e3807585da)) (q (w 0x20203fc79d017e 0x18fc0c640818b36 0x2261d08497010f 0x21e1d081a1010d) (w 0x23e0438391049d 0x21c04785e50c7d 0x23e176846a810f 0x8204ac11b0625))) (q (q (w 0x2684290851f0256 0xcec04a40a18af2 0x5aa040c25b0102 0x162c2b2409585ea) (w 0x11c408b859a8153 0x25617880950642 0x197418981150b35 0x2b042cd40b18666)) (q (w 0x2fe16f819a8177 0x30623a854d02d1 0xa02079c2ed0319 0xbb419089d30b1a) (w 0xea07dc68b05be 0x11405d403b8162 0x294526865d05b6 0xea022c68b0666))))) (q (q (q (q (w 0x1a2c5d08a4d141a 0x10f412d81828077 0x3da052c03b0bc6 0x18fa05dc2db0886) (w 0x12ac07b40fd9726 0xb6c34580bb09fa 0x26419b40bb81fa 0x24402a814a81ef)) (q (w 0x2c403d808080ab 0x1da00dc01b0ca6 0x1de18482f50cae 0xcc41c2401b8036) (w 0x48415a40818566 0x24606680630642 0xa9a03bc077157a 0x3542c681a90566))) (q (q (w 0xfba058c1d312be 0xccc03b40d5889a 0xc94046822e80ef 0x265c5508a4d07e2) (w 0x108207ec2db0666 0x15341d080ff85e6 0x50c13740b18162 0x17cc0f682870f86)) (q (w 0x10b40f781b30a2e 0x43e53486790cde 0x20543b189e91411 0x8040ac80b1096e) (w 0x4462b6802f0072 0x75a039c4b700e5 0x1ebc0d38b4f04ca 0x71c3c487210dde)))) (q (q (q (w 0x2cfc50787db0fba 0x1cc03b8413069a 0xa4c10081f90a12 0x62c01c81190b6a) (w 0x15b400781d10222 0x104c08089968223 0x113403986d5004a 0x14240c585b5096e)) (q (w 0x456284813c8227 0x259442889eb02a5 0x24c3ee411f92f2 0x12ec28e80270de6) (w 0x13ac23083f7033e 0x182a049c0b50a4e 0x67c29183870102 0x7fc09d857904ca))) (q (q (w 0x1d8c3bd871d0126 0x1144227811f0f0a 0xb6c0fc8159022a 0x104c14a85090316) (w 0x2a4c08c811300ee 0x15b408882010072 0x7d2040c11105c2 0xef43b9803d0e0e)) (q (w 0xf1c5bb89fd091a 0x1a840dc81650aee 0x35c23741118742 0x11f41d0811100f6) (w 0x6c25b844d00c2 0x15b410281a50402 0xe4040822d001e 0x14243ca89b08037)))))) (q (q (q (q (q (w 0xa4c00d81190386 0xe40c5800f03a2 0x15b40408205034a 0x5643b188148037) (w 0xccc59a807701aa 0x6c01c856d045a 0x8200dc0810402 0x1f7c330878109d6)) (q (w 0x86515874b0fb2 0xf43cf86df01dd 0xa9c1e384c3024a 0xe844af80c50b1a) (w 0x56405a863b01fe 0x62c017854d0742 0xf60e882930072 0x841cb84bd004d))) (q (q (w 0x1144227815903e2 0x541fd81d50052 0xa4c01e811900e6 0x15b40fc800f03a2) (w 0x78410082690262 0x62c01c801b00f2 0x1c7404981fe8043 0x47c3c287630ef6)) (q (w 0xa5408a8451089e 0x4640ac80fd0826 0x7e40108a9305c2 0x6c10081310ada) (w 0x7a010c18b0072 0x1e7c1c6845d149a 0x1bbc3d987e5041a 0xa4c098844d0152)))) (q (q (q (w 0x14442b6810f03a2 0x168c0f085ad032a 0x840f781190cf2 0xbb4513401f8316) (w 0xd5c097837c8043 0x8dc091845d018e 0x1f94051879f0716 0x8422680a90dde)) (q (w 0x11d402a81590f76 0x26dc4d88a330726 0x1fc39587930a66 0x7e400781d10526) (w 0x1e4098856d0316 0x1ab401c81e104d2 0x2ea014c119003e 0xa600f802908ea))) (q (q (w 0x18fc2c6805d00a5 0x224237844d096a 0xbc1d08021031a 0xe4134807908ea) (w 0x2a4c014801f0d5a 0xec02940218052 0xe4c513820f096a 0x113439e8793136e)) (q (w 0x15b40e880fb0526 0x1ab401c85b50042 0x464284818b003e 0x2e4c23a80f68043) (w 0x7c060801f0042 0x45c4d0401f8c66 0x5dc16f832102b6 0x564149863a8043))))) (q (q (q (q (w 0xa62b6826903a2 0xf64f88b4d12bd 0x11643118497074d 0xe842778981007a) (w 0x7c2a3828f0d12 0x1560bb836c807b 0x78202ec003003d 0x7c02e80098012)) (q (w 0xccc085405d807a 0x1de356803880e7 0x2d341d6405d80ba 0x1a451c858913e2) (w 0x1a2427789810b26 0xfa03dc28f0aa6 0x564014863b01fa 0x1ec542805d0ada))) (q (q (w 0x7fa014c03d003e 0x1f6c3c48721169e 0x32409984bb0bba 0x99435a8041013a) (w 0x2d41a68949038e 0xfe22784510526 0x28408184f5026d 0x104c04b859f1342)) (q (w 0x46400081f9007e 0x7842b48451000e 0x118a01fc1e90402 0x2604034865d09a2) (w 0xa3c2a9868909de 0x3c01f81d08083 0x2a84190403f8ada 0xb6c5c9836f019a)))) (q (q (q (w 0x2a1401f815880d3 0x2604014810300d2 0xa3c2a9868909de 0x17403d80410b3e) (w 0xe400f8191007a 0x342014c01f0322 0x7c344810905c2 0x8200fc6330052)) (q (w 0x1d7c4ac402185e2 0x6c03c81e10eee 0x15b41168a4d041a 0xe400f82050316) (w 0x20540ac40298c66 0x14843c686af01c6 0x6940d9813104d2 0xa40ca86330ada))) (q (q (w 0x40a014c01f040a 0x5fc5e1836b051a 0x46c09082dd1342 0x1a24199899700e6) (w 0x33c25e866a807b 0x113c13584110272 0x68c296856308a2 0x25943cd87b3136a)) (q (w 0x1c524878512f2 0xa540f081f90232 0xbcc18b80d2807f 0xe8404180171446) (w 0x562020c2ad0a8a 0x10401f405d966a 0x7c102803d0826 0xa400180010402)))))))) (q (q (q (q (q (q (w 0x114c1a88070807b 0x19ac0e0812308aa 0x25e44b2879b0f66 0x4640038a490f0a) (w 0x53201fc29503c2 0x81414a803f0c76 0x12dc0018001003e 0x56401188148003)) (q (w 0x104c4cb8b350202 0x80401e84b70002 0xcc01c40018052 0xc2b682690002) (w 0x2682000c6330052 0xccc07a83130236 0x69411880608047 0x7c10288010232))) (q (q (w 0x78401181d10ada 0x2dc12640238002 0x9c393827d100a 0x113c3c787ab0976) (w 0x1984566866308a2 0x6fc3808777143a 0x8040fc818b00f2 0x4c410281a50526)) (q (w 0xa601c81e104d2 0x124062823902b1 0x1e3c395872701ce 0x69414985210cc2) (w 0x46401480230826 0x4c40f082691002 0x74400f8205001e 0x8e01c856d0002)))) (q (q (q (w 0x6e01180030035 0x814098826906c9 0x15b400081d1003e 0x65433c844d0b46) (w 0x16d458140018036 0x631980008037 0x2405c836503a1 0x4c400f82050002)) (q (w 0x15b40198039089a 0x2422c8b6a8047 0x401081950072 0xe00182690046) (w 0x1ddc3c2861300d5 0x1d2004c01f040a 0xf1c1068009089a 0x403c812512b2))) (q (q (w 0x7843bb87850f36 0x1dc0c5801f040a 0xc2b6800104d2 0x15b400f80da8013) (w 0x400483990072 0x120c05240218006 0x5ec1b4811903b2 0x7442cd82930036)) (q (w 0x62c34580450cba 0xe42b6801f040a 0x109a00dc3330732 0x6c50686570446) (w 0x113401084130076 0xe00080090006 0x1ecc28480f30231 0x6940ac8a430e3a))))) (q (q (q (q (w 0x104c14a801f040a 0x6e00080bf0076 0xb7419c826d0585 0x8fc2bc84708043) (w 0x1c8c4a180750a42 0x56400d8a430c4e 0x8140d2868b0042 0xb7c04a82b5003e)) (q (w 0x2fc01d8413052a 0x400180fb0002 0x172000c0090ada 0x15b4000800f05aa) (w 0x6319801f040a 0xc3c31f400382ce 0x11d42248aed0a0e 0x46c4f3802c8013))) (q (q (w 0x1a4c5f1863e801f 0x7e15985768037 0x472010c00f0625 0x425940238b22) (w 0xb600081fa8053 0x26f2019c0010489 0x4053403b8002 0xfe000832e807b)) (q (w 0x13b2000c0010039 0x76036816f036a 0xc840a483f50051 0x277c15a8121054e) (w 0x12c03e82f30053 0xa200bc9df002e 0x2462014c9ed019a 0x5dc3498449099e)))) (q (q (q (w 0x5f4388863e8083 0x1922022c69313de 0x66c15a4049883e 0x31408340198032) (w 0x17615280028097 0x23a011c02303f9 0xc23a809917a2 0x11e4021850080c3)) (q (w 0xbb4349817d05d2 0x3943f740438006 0x2ca034c05d0c9a 0xdc001405d80ba) (w 0x634023863e806f 0xb6405e805e808f 0xbc058406b8006 0x1b64c38002805f))) (q (q (w 0x1c60018a95130d 0xa9c03181411091 0x1032039c2b7057a 0x18fc0b984e1071e) (w 0xd4131869315da 0x11d40208bd1166a 0x22c02640758006 0x41ff833d007e)) (q (w 0x1045e8826300ea 0xc59a803508ea 0x13621c8002807f 0x86001832d0041) (w 0x3c02b823f07cd 0xa02bc13f0006 0xcb4001407585ce 0x1ee19a800280ef)))))) (q (q (q (w 0xa03ec2d90005 0x2494001407f97a2 0x20e50d80028103 0xa044caf50005) (w 0x14001408b826a 0x13041aa86668007 0x23e1148082800b 0x24e0ce82770f65)) (q (w 0x3e007884d00ad 0x246001803b0121 0x23c001853f0031 0x662a380288007) (w 0x3e02b807b001d 0x1032014c5d300e5 0x2240b98271003e 0x1f401480710baa))) (q (q (w 0x1e844bc804e803f 0x1f343e787c7146a 0xb4100801f0792 0x1b84028815c803f) (w 0x26ca014c02d03f2 0x28d437782e306f6 0x7343a880290f9a 0x27ac428866703c6)) (q (w 0x14243a28015069a 0x78a027c02d03f2 0xa41fb826501d6 0x28d4377898d0f02) (w 0x13c3ed87d90fbe 0x7e428480150e8a 0x15805a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14832476251),(1,1058472921126101082),(2,1720444882751250463),(3,128658296529007),(4,1153054011530420444),(5,127007150604483),(6,37783101291041914108698628),(7,1085496717913579610),(8,132507124900009),(9,1787965339641208836),(10,38387195238925263603908633),(11,72846340961486280783626330),(12,8892371098199779516506),(13,1085496717913874620),(14,58488303684600687577082984492280520708),(15,9372031483413519589466),(16,132506923262042),(17,37782953604471292107653124),(18,4685968444013658136602),(19,2877989338365145890834),(20,213330757779515),(21,17114652855),(22,124),(23,1058472918240272474),(24,17114652897),(25,17047617766),(26,11275534473),(27,1384601),(28,2080894),(29,131957301969117),(30,140203437547703),(31,8892344054611514294363),(32,16175079583),(33,1085496717913301082),(34,132506252181657),(35,16175128801),(36,4612172458870298001434),(37,15502925847),(38,132506252312745),(39,115457101710115900303532082),(41,56221765798940719293644882),(42,1153045212014444703),(44,10995047629754472947746),(45,12765570287403989950515),(46,15495837047794686451716),(47,127007418941623),(48,15100993626),(49,1058467972988395610),(50,13691617436),(51,132506252148889),(52,940937193163652140181997584388),(53,1062978720179347546),(54,1499286),(55,222656339492894),(56,13825925294),(58,1515689),(59,1548475),(60,131957099847791),(62,1515703),(63,13356163230),(64,1532058),(65,1532074),(66,4686036006804363370500),(67,129208120254647),(69,140753663131817),(70,101167352062115),(71,15772115119),(72,72544220187047065747308634),(73,1022658461953292552515971489796),(77,22817759300),(79,127242468005662085500534803),(85,2545848859249099350037),(87,4612122919274396926029),(96,15503990953),(97,131957033582760),(106,15237857384426896105563),(110,13356212885382383886439),(111,106664910143639),(115,11437553315291949621270),(116,1603350193733214249),(118,4694826836850793144905114580868014365527465988),(120,9371981919625543401554),(121,15503990874),(124,12483739699),(133,9445786911418738999479),(134,1765480880501809182),(140,1884262),(148,9408897950511454011578),(152,1917037),(159,123709890592858),(172,1245208),(175,129206509404355),(197,1966192),(200,2089201),(202,2089050),(214,1823999633479925764),(221,132506654793818),(232,1490998),(238,132506990682281),(240,1917034),(245,572025879535640670),(249,217708537167902),(252,5),(256,1835104),(258,1376296),(270,1787965338231652356),(277,1823994135250616324),(280,16175128729),(282,37783101322572609460879364),(286,213860246675522),(288,115457101750639501997621278),(291,314460346836157933512206548996),(293,72544035616009244175040664),(305,8892344072204707201160),(308,1917027),(317,68623626614880074489707731238575890436),(333,29621708125842119395303462),(342,16175128783),(344,114852638899377332426334212),(346,13825851550),(347,14966972506),(349,945879890288338208386951086135),(351,123709890863194),(363,1932097572764778528),(374,15101321306),(381,29319919523413264909443097),(389,4612172458870298001482),(411,15100919966),(428,572025879535534140),(460,17114685665),(484,25503285373),(521,1523770),(524,1720444884227645487),(532,563009333626626098),(584,93695551328666362029875225),(622,69823694150352510267965598),(623,227054654545955),(626,109414723493129265808760930),(639,14056990994651775721527),(672,4686036005156035502171),(755,140203773485214),(852,27985420396),(854,2089185),(868,15503990879),(880,208915598368797),(887,231453774987314),(893,3383643),(897,15503646873),(902,3219755),(918,3449143),(922,3383611),(929,127558852591727),(947,3449173),(960,3514721),(963,3416421),(964,3449189),(971,3481959),(974,3416427),(976,3481963),(983,3481969),(987,1603407919570575428),(1015,22817759252),(1017,25502392397),(1022,1720444882952609847),(1039,131957099831405),(1169,1720444884026351671),(1188,272379151208766884959312298022),(1189,572025879535648830),(1196,1630365194897940522),(1201,195720318345252),(1212,3383679),(1221,33249260510079333622497321),(1222,3416445),(1223,16175161575),(1229,210015244378174),(1250,25502392433),(1269,1720444883153936415),(1281,68727060840516),(1283,25502392427),(1284,15973802153),(1292,1630365194897940554),(1306,3449191),(1312,13208364209366475661353),(1342,563012083211141200),(1352,11585127268431583174682),(1353,15503646889),(1362,14497136735),(1364,129205234262179),(1368,140203505017054),(1382,1720444883153903647),(1389,122608164495519),(1398,1153054010859307228),(1421,13208440772759499759657),(1427,9445818464107142709421),(1434,1499289),(1435,195721459228708),(1445,1585320401456848921),(1481,12282355881),(1553,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xa601687f30051 0x80401b801502b1 0xa42e4823c802b 0x2634520852f089e) (w 0x1f6c3ec8a350dde 0x5410281c3009e 0x104c00f81d101f2 0x80408c85090072)) (q (w 0x1e8406e8310802b 0x4c400383c90f9e 0x84016811903c2 0x5601c801500ee) (w 0xafc026401f80c2 0x54176869315da 0x24593813e8043 0x29042d586930892))) (q (q (w 0x564248872f0f2e 0xa61a685090086 0xb34169806702b1 0x78400389490087) (w 0x4640e1834d0052 0x74407c8021040a 0x5401c8413003e 0x1a4c03e810a803f)) (q (w 0x22a010c00f00ee 0x20a014c0770d26 0x1e4c3ce8565041a 0x74401482051636) (w 0x78409880070042 0xe400a801f001e 0x7aa007c1190a12 0xb401c81e1000e)))) (q (q (q (w 0x1f440b882d6802b 0x199c12082b1048e 0x7e42c7859113d6 0x74011401f805a) (w 0x1f7c4c687810dc2 0x16442c7801f0fb2 0x7ca00ec02d03f2 0x199c4b1805b0126)) (q (w 0x1f643c486fb13d6 0x192435487cd0f8e 0x172c2e484b70a12 0x172c00e802d03f2) (w 0x7620984b70b92 0x1c4185840707a1 0x8745c985910eaa 0xa8c150838b0156))) (q (q (w 0x1bbc17d87ef0136 0x17405781590ece 0x113425b8509006e 0x7e401680390402) (w 0x1bbc17e8024803f 0x56400e805d06b2 0x104c10084b70a12 0x2cd40fc802d089a)) (q (w 0x1134078801f040a 0x156408c85fb0826 0x80401c84b7002a 0x16440344015801e) (w 0x1d8c3e386490fe6 0x5417b807701aa 0x7e400780390402 0x2e4c19b4015805a))))) (q (q (q (q (w 0xa3c03a869300aa 0x14c2d58010803b 0x132008c44d0a12 0x12d40ee8aed0806) (w 0x1a4c01c801d0022 0x4600780150232 0xa6a00ec07d007d 0x7441a681c30086)) (q (w 0x4642848039003a 0x3c2268413002a 0x98a008c011040a 0xe740bd806507fe) (w 0x2415a85050002 0x1dc349808f0036 0x623a80410892 0xe7438780590569))) (q (q (w 0xe1c1c583bd0026 0x1e7407487b70aca 0x262c3c9829d0f0e 0x1c00e81d11636) (w 0xd400081e10262 0x1124020804508ea 0x81403b82f70a12 0xb40fc844d0232)) (q (w 0x5400880290072 0x1e842724001801e 0x1e01686490f9e 0x6ec000c1910001) (w 0x3e11880008013 0x6420987431245 0x25e40e883a10a8a 0x44c783c90f8e)))) (q (q (q (w 0xb40ca80090072 0x1ff402580e68023 0x5c20940158002 0x4410282d3002a) (w 0x1f343e3872d12f2 0x74401c898f0792 0x5640008545032a 0x260168009001e)) (q (w 0x2600480470001 0x1f400082ad00bd 0x4c44c78000801f 0xf3456680268023) (w 0xc2c2e385c512f2 0x15043e3829f053a 0xe45038429096e 0x263c0c881e104d2))) (q (q (w 0x744004844d0002 0xb41008011001e 0x62c000c001008e 0x3e00080328013) (w 0x23406f815f00e1 0xe1c036807d1726 0xb408c85091406 0x11941e040118012)) (q (w 0xd42f3867308d2 0x4406180d901c2 0x4642848a03070e 0x4016800f00da) (w 0x3410040118012 0x7440ca8399001b 0x3c0fc802d0012 0x9ea008c1190022)))))) (q (q (q (q (q (w 0x192411a87c70972 0x38419b844d0402 0xf40368b930826 0x7e40f0881f032a) (w 0x56000802d0012 0x7e4016800d0011 0x54006c1d10d5a 0x16b4288800f032a)) (q (w 0x2408c801103c2 0x10c41c3824a802b 0x144440f8a7d1406 0x46400881e10b5a) (w 0x1fc004802d0002 0x540368b3501c2 0x4640078195001a 0x242c3802c801b))) (q (q (w 0x34549802e801f 0xb427f89c48023 0x2a4c00640158012 0xc341918218802f) (w 0x434076870d1522 0x1ff426f80051336 0xd3400a84191246 0x1cd400b81d101f2)) (q (w 0x19243e687c712f2 0x3c2ac8413089a 0x7e401680110072 0x30410040058012) (w 0x19243e3807701aa 0x14016800d001e 0x2822002c0390022 0x1600680050bc2)))) (q (q (q (w 0x17c01d82b700c5 0x34000807d00d6 0xb4c23e81588023 0x7443fe82bb154a) (w 0x1f1c39689790022 0x3cc1d086490f9a 0x342c38005040a 0x104c01c8009005a)) (q (w 0x5e25b80848023 0x7e401680870402 0x80200cc00d0012 0x74400a87fd0d92) (w 0x1f1c4bc84130032 0xe42c380110c92 0x46004802d001a 0x44001808f0121))) (q (q (w 0xe2001c00d0002 0x2401681f9002e 0xe436480848023 0x3400180110402) (w 0xe00481f9005a 0x2ac2008c02b0019 0x4a41e3830b096a 0x161c0ca844d0742)) (q (w 0x24016800d0006 0x2b6c55484dc802b 0x1403b808f1562 0x4400680150006) (w 0x160f080038006 0x28641e3800b01bd 0x280c3e783870f42 0xb0c16281df0c92))))) (q (q (q (q (w 0x9a401c807900fa 0xb40048005001a 0x2e0008003001e 0xe403c834d1295) (w 0x3c000800b03a2 0x1a005c003005a 0x1dc01c807904d2 0x3c002800b0826)) (q (w 0x654000c0030002 0x56425c8b4a800f 0xc438180270402 0x1c20980f90546) (w 0x122005c001001a 0x2040808673096a 0x1c007802d089a 0x16c42d5800b0002))) (q (q (w 0xe2c3e887810b66 0x9a421481871406 0xf243e68789166e 0x14001800f0012) (w 0x8d2005c007005a 0x7e400480070972 0x802008c005005a 0x104c13d80110062)) (q (w 0x2c13487c7089a 0x400681f90792 0xb4003800f000a 0x2b404f400d8006) (w 0x6b411580cb020a 0x1c4c387801300de 0xbdc01e821703a2 0x8ec00681850796)))) (q (q (w 0x308c4ac8a1904b2 0x1e243d787a1166e 0x1f343e783eb0716 0x11341e48a7d1406) (w 0x7e4003800b04d2 0x2400280030002 0xf005a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h44 h46 h50 h52 h58 h59 h61 h64 h95 h96 h100 h107 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3924,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R u70 Z1950 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4023,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1187 u32 32),(R u100 Z2266 100),(R u96 Z3299 96)⟩,⟨⟨Z580,Z4158,Z580,Z580⟩,Z1440,Z2484,Z3501⟩,⟨Z792,(R u65 Z1673 65),(R u50 Z2758 50),Z3762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3947,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1037,(R u71 Z1994 71),Z2909⟩,⟨⟨(R u65 Z396 65),(R Z4045 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),Z2357,Z3323⟩,⟨Z622,Z1488,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3566⟩,⟨Z856,(R u107 (R u100 Z1780 100) 107),(R Z2800 u114 114),Z3806⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3974 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1079,Z2045,Z3096⟩,⟨⟨(R Z472 u106 106),Z4071,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1348 u59 59),Z2398,Z3376⟩,⟨(R u70 Z668 70),(R u96 Z1520 96),(R (R Z2646 u113 113) u123 123),Z3606⟩,⟨Z905,(R u100 Z1849 100),Z2818,Z3861⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4003,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3231⟩,⟨⟨(R u107 Z519 107),Z4135,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1409,(R u107 Z2427 107),Z3437⟩,⟨(R u71 Z717 71),(R u96 Z1629 96),Z2713,Z3696⟩,⟨Z942,(R Z1901 u69 69),Z2843,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,(R u7 Z1962 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4028,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1198 96),Z2276,(R u96 Z3305 96)⟩,⟨⟨Z587,(R Z4162 u60 60),Z587,Z587⟩,(R Z1452 u61 61),(R u57 (R u50 Z2490 50) 57),Z3512⟩,⟨(R u1 Z802 1),(R u42 Z1698 42),(R u50 Z2765 50),Z3778⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3951,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨Z421,Z4049,Z421,Z421⟩,(R Z1291 u58 58),Z2365,Z3331⟩,⟨(R Z631 u69 69),Z1500,Z2594,Z3572⟩,⟨Z866,(R u100 Z1828 100),(R Z2805 u114 114),Z3826⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3978,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u100 Z2054 100),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z480,Z4075,Z480,Z480⟩,(R (R Z1373 u95 95) u123 123),Z2412,Z3384⟩,⟨(R u70 Z679 70),Z1545,(R u100 Z2681 100),Z3620⟩,⟨Z916,Z1860,Z2823,Z3874⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4007,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u107 Z2214 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z539,Z4139,Z539,Z539⟩,(R u96 Z1413 96),(R (R Z2457 u44 44) u46 46),Z3445⟩,⟨(R u71 Z730 71),(R u96 (R Z1636 u95 95) 96),Z2729,Z3712⟩,⟨Z951,(R u6 Z1915 6),Z2847,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3934 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1013,(R u7 Z1971 7),Z2892⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4032,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,Z2304,(R u96 Z3309 96)⟩,⟨⟨(R Z601 u5 5),(R Z4166 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R Z1476 u89 89) u95 95) u125 125),(R u57 Z2499 57),Z3522⟩,⟨(R u65 Z821 65),(R (R Z1744 u106 106) u114 114),(R u50 Z2771 50),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z2011,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z433,Z4058,Z433,Z433⟩,(R Z1295 u58 58),(R Z2380 u106 106),Z3339⟩,⟨(R u6 Z641 6),(R u96 Z1510 96),(R (R Z2619 u52 52) u59 59),Z3579⟩,⟨(R Z894 u114 114),(R u100 Z1832 100),Z2809,Z3830⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3982,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R u57 (R u42 Z2074 42) 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,Z1378,Z2416,Z3390⟩,⟨(R u7 Z695 7),Z1550,Z2691,Z3651⟩,⟨Z926,(R Z1875 u5 5),Z2834,Z3878⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4011,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R (R u107 Z2221 107) u123 123),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨(R Z553 u44 44),(R Z4144 u60 60),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1420 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3458⟩,⟨Z752,Z1640,(R (R Z2748 u113 113) u125 125),Z3735⟩,⟨(R Z973 u52 52),(R u70 Z1935 70),Z2854,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),(R u7 Z1978 7),Z2903⟩,⟨⟨(R u1 Z376 1),Z4040,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1226 57),(R (R Z2323 u105 105) u125 125),Z3318⟩,⟨Z613,(R (R (R Z1480 u89 89) u95 95) u125 125),(R u50 Z2547 50),Z3546⟩,⟨Z845,(R u107 (R u100 Z1774 100) 107),Z2787,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R Z2034 u36 36),(R u122 Z3091 122)⟩,⟨⟨Z442,Z4062,Z442,Z442⟩,Z1330,Z2386,Z3353⟩,⟨(R Z656 u46 46),Z1516,(R (R Z2641 u113 113) u123 123),Z3593⟩,⟨Z898,(R u100 Z1839 100),Z2813,Z3839⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3986,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1113 7),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R u122 Z3202 122)⟩,⟨⟨(R u107 Z510 107),Z4088,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u96 Z1402 96),(R u107 Z2421 107),Z3424⟩,⟨(R u7 Z703 7),(R Z1558 u32 32),Z2700,Z3668⟩,⟨Z933,Z1890,Z2838,Z3882⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4015,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R u107 Z2256 107),(R u96 Z3294 96)⟩,⟨⟨Z576,Z4154,Z576,Z576⟩,Z1430,Z2474,Z3483⟩,⟨(R u96 Z777 96),(R u1 Z1653 1),Z2753,Z3756⟩,⟨Z978,(R u70 Z1944 70),Z2858,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3927,(R u1 Z17 1),(R u1 Z17 1)⟩,Z998,(R u70 Z1951 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4024,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1191 96),(R u100 Z2267 100),(R u96 Z3300 96)⟩,⟨⟨Z583,(R Z4159 u60 60),Z583,Z583⟩,Z1442,Z2485,Z3505⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),(R u50 Z2759 50),Z3763⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3948,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,(R u71 Z1997 71),Z2910⟩,⟨⟨(R u65 Z399 65),Z4046,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),Z2358,Z3325⟩,⟨Z625,Z1490,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3568⟩,⟨(R u50 Z858 50),(R u107 Z1783 107),(R Z2801 u114 114),Z3809⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3975,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1086 70),(R u100 Z2048 100),Z3098⟩,⟨⟨(R Z473 u106 106),Z4072,(R Z473 u106 106),(R Z473 u106 106)⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),(R Z2404 u43 43),Z3378⟩,⟨(R u70 Z673 70),(R u96 Z1522 96),Z2678,Z3610⟩,⟨Z907,(R u100 Z1850 100),Z2819,Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4004,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u107 Z2201 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z521,Z4136,Z521,Z521⟩,Z1410,Z2435,Z3439⟩,⟨(R u71 Z721 71),(R u96 Z1633 96),(R Z2721 u61 61),Z3707⟩,⟨Z945,Z1905,Z2844,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,(R u7 Z1965 7),Z2886⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4029 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1200 96),Z2289,(R u96 Z3306 96)⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,(R Z1453 u61 61),(R u57 (R u50 Z2493 50) 57),Z3515⟩,⟨(R u1 Z806 1),(R u50 (R u42 Z1701 42) 50),(R u50 Z2766 50),Z3780⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3952,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨(R u42 Z425 42),Z4054,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1292 u58 58),Z2369,Z3333⟩,⟨Z633,(R Z1502 u32 32),(R (R Z2615 u52 52) u59 59),Z3574⟩,⟨Z872,(R u100 Z1829 100),Z2806,Z3827⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3979,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z2061,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z486,Z4076,Z486,Z486⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),(R u107 Z2413 107),Z3385⟩,⟨Z682,Z1546,Z2682,Z3642⟩,⟨Z921,Z1866,Z2824,Z3875⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4008,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z549 u44 44),Z4141,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 Z1414 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3446⟩,⟨(R Z735 u95 95),(R u96 (R Z1637 u95 95) 96),Z2736,Z3713⟩,⟨Z952,(R u6 Z1918 6),Z2849,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u7 Z1973 7),Z2896⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4033,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1220 57),Z2306,(R u96 Z3310 96)⟩,⟨⟨(R Z602 u5 5),Z4167,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R Z1477 u89 89) u95 95) u125 125),(R u57 Z2503 57),Z3524⟩,⟨(R u65 Z824 65),Z1746,Z2781,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),Z2019,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u42 Z434 42),Z4059,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u122 Z1308 122),(R Z2381 u106 106),Z3341⟩,⟨(R u6 Z644 6),(R u96 Z1511 96),(R Z2620 u59 59),Z3581⟩,⟨(R Z895 u114 114),(R u100 Z1833 100),Z2810,Z3833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3983,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u57 Z2081 57),(R u122 Z3195 122)⟩,⟨⟨(R u107 Z504 107),Z4085,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1383,Z2418,Z3405⟩,⟨(R u7 Z697 7),Z1552,(R u100 Z2692 100),Z3663⟩,⟨Z928,Z1883,Z2835,Z3879⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4012,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,Z1421,Z2465,Z3469⟩,⟨(R Z760 u32 32),(R u1 Z1644 1),(R Z2750 u125 125),Z3737⟩,⟨(R Z974 u52 52),(R u70 Z1938 70),Z2855,Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z1032,(R u71 Z1988 71),Z2906⟩,⟨⟨(R u1 Z379 1),Z4042,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),(R (R Z2325 u105 105) u125 125),Z3319⟩,⟨Z616,Z1481,(R u50 Z2548 50),Z3550⟩,⟨Z847,(R u100 Z1775 100),Z2788,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u100 Z2038 100),(R u122 Z3092 122)⟩,⟨⟨Z448,Z4063,Z448,Z448⟩,(R Z1344 u59 59),Z2390,Z3372⟩,⟨(R u70 Z661 70),Z1517,(R (R Z2642 u113 113) u123 123),Z3594⟩,⟨Z900,(R u100 Z1842 100),Z2814,Z3840⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3987,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3204⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u96 Z1406 96),Z2422,Z3425⟩,⟨(R u7 Z704 7),(R u96 Z1624 96),Z2703,Z3670⟩,⟨Z935,Z1892,Z2839,Z3883⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4016,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1170,(R u107 (R u100 Z2257 100) 107),Z3295⟩,⟨⟨Z577,(R Z4155 u60 60),Z577,Z577⟩,Z1431,Z2476,Z3486⟩,⟨(R u96 Z781 96),(R u1 Z1655 1),(R u50 Z2754 50),Z3758⟩,⟨Z979,(R u70 Z1946 70),Z2859,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z1952,(R Z2883 u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4026,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,Z2268,(R u96 Z3303 96)⟩,⟨⟨Z584,Z4160,Z584,Z584⟩,(R Z1450 u61 61),Z2486,Z3509⟩,⟨(R u1 Z798 1),(R (R Z1687 u105 105) u113 113),(R u50 Z2760 50),Z3775⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3949,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,(R u71 Z1999 71),Z2911⟩,⟨⟨(R u65 Z405 65),Z4047,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,Z2359,Z3327⟩,⟨(R Z627 u69 69),Z1491,(R (R u50 Z2566 50) u58 58),Z3569⟩,⟨(R u50 Z860 50),(R u107 Z1786 107),(R Z2802 u114 114),Z3823⟩⟩,⟨⟨⟨Z188,Z3976,Z188,Z188⟩,(R u70 Z1089 70),(R u100 Z2049 100),(R Z3103 u123 123)⟩,⟨⟨Z474,Z4073,Z474,Z474⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),(R u107 Z2409 107),Z3380⟩,⟨(R u70 Z674 70),(R u96 Z1523 96),(R u100 Z2679 100),Z3611⟩,⟨Z911,(R u100 Z1851 100),Z2820,Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4005,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R u107 Z2203 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z527,(R Z4137 u60 60),Z527,Z527⟩,Z1411,Z2444,Z3441⟩,⟨(R u71 Z723 71),(R u96 (R Z1634 u95 95) 96),(R Z2722 u61 61),Z3708⟩,⟨Z947,(R u6 Z1909 6),Z2845,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R u7 Z1967 7),Z2889⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4030,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1204 96),(R (R Z2297 u46 46) u61 61),Z3307⟩,⟨⟨Z596,Z4164,Z596,Z596⟩,(R Z1454 u61 61),(R u57 (R u50 Z2496 50) 57),Z3519⟩,⟨(R u1 Z811 1),(R u50 (R u42 Z1710 42) 50),Z2768,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1051 u69 69),(R u71 Z2004 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u42 Z428 42),Z4055,(R u42 Z428 42),(R u42 Z428 42)⟩,(R Z1293 u58 58),Z2371,Z3335⟩,⟨(R u6 Z635 6),(R u96 Z1508 96),(R (R Z2616 u52 52) u59 59),Z3575⟩,⟨Z873,(R u100 Z1830 100),Z2807,Z3828⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3980,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R u57 (R u42 Z2070 42) 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z496 u43 43),Z4081,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1375,(R u107 Z2414 107),Z3386⟩,⟨Z686,Z1547,(R u100 Z2683 100),Z3644⟩,⟨Z924,Z1869,Z2829,Z3876⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4009 u60 60),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z550 u44 44),Z4142,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1418 96),(R (R Z2459 u46 46) u64 64),Z3454⟩,⟨Z739,(R u96 (R Z1638 u95 95) 96),Z2742,Z3715⟩,⟨Z959,(R u6 Z1921 6),Z2850,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u7 Z1974 7),Z2898⟩,⟨⟨Z368,Z4034,Z368,Z368⟩,(R u57 Z1223 57),Z2311,Z3311⟩,⟨Z609,(R (R Z1478 u95 95) u125 125),(R u57 Z2505 57),Z3531⟩,⟨(R u65 Z830 65),(R (R Z1768 u36 36) u43 43),Z2782,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),Z2025,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R u42 Z437 42),(R Z4060 u60 60),(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1316 u89 89),Z2382,Z3351⟩,⟨(R u6 Z647 6),Z1512,Z2626,Z3589⟩,⟨(R Z896 u114 114),(R u100 Z1834 100),Z2811,Z3835⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3984,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u57 Z2083 57),Z3198⟩,⟨⟨Z506,Z4086,Z506,Z506⟩,Z1389,(R u107 Z2419 107),Z3410⟩,⟨(R u7 Z700 7),Z1553,(R u100 Z2693 100),Z3665⟩,⟨Z929,Z1886,Z2836,Z3880⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4013,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u107 (R u100 Z2254 100) 107),Z3291⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,Z1425,Z2470,Z3472⟩,⟨(R u96 Z771 96),(R u1 Z1647 1),(R (R Z2751 u113 113) u125 125),Z3739⟩,⟨(R Z975 u52 52),(R u70 Z1940 70),Z2856,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3945,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,(R u71 Z1991 71),Z2907⟩,⟨⟨(R u1 Z385 1),Z4043,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1231 57),(R (R Z2327 u105 105) u125 125),Z3320⟩,⟨Z618,Z1486,(R u50 Z2560 50),Z3563⟩,⟨(R u50 Z849 50),(R u107 (R u100 Z1777 100) 107),Z2793,Z3803⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R u6 Z1073 6),(R u100 Z2042 100),(R u122 Z3093 122)⟩,⟨⟨Z450,Z4068,Z450,Z450⟩,(R Z1345 u59 59),Z2392,Z3373⟩,⟨(R u70 Z664 70),(R u96 Z1518 96),(R (R Z2644 u113 113) u123 123),Z3596⟩,⟨Z902,(R u100 Z1847 100),Z2815,Z3841⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3997,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3208 u125 125)⟩,⟨⟨(R u107 Z513 107),Z4132,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u96 Z1407 96),Z2424,Z3432⟩,⟨(R u7 Z706 7),(R u96 Z1626 96),Z2704,Z3689⟩,⟨Z937,Z1895,Z2840,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4017,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u107 (R u100 Z2258 100) 107),Z3296⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,Z1434,Z2482,Z3488⟩,⟨(R u96 Z784 96),(R u1 Z1659 1),Z2755,Z3759⟩,⟨Z984,(R u70 Z1947 70),Z2863,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1958,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4027,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1194 96),(R u100 Z2269 100),Z3304⟩,⟨⟨Z586,Z4161,Z586,Z586⟩,(R Z1451 u61 61),Z2487,Z3510⟩,⟨(R u1 Z800 1),Z1693,(R u50 Z2764 50),Z3776⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3950,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1043,(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4048,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1275,Z2363,Z3328⟩,⟨(R Z628 u69 69),Z1499,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3570⟩,⟨(R u50 Z863 50),(R u107 Z1789 107),(R Z2804 u114 114),Z3824⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3977,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),Z2051,Z3158⟩,⟨⟨Z477,(R Z4074 u60 60),Z477,Z477⟩,(R (R Z1372 u89 89) u123 123),Z2410,Z3382⟩,⟨(R u70 Z677 70),Z1532,Z2680,Z3613⟩,⟨Z913,Z1852,Z2821,Z3873⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4006,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u107 Z2205 107),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,(R u96 Z1412 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3443⟩,⟨(R u71 Z727 71),(R u96 (R Z1635 u95 95) 96),(R Z2726 u61 61),Z3710⟩,⟨Z950,(R u6 Z1912 6),Z2846,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3933 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1009,(R u7 Z1968 7),Z2890⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4031,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1207 96),(R (R Z2299 u46 46) u61 61),(R u96 Z3308 96)⟩,⟨⟨Z599,(R Z4165 u60 60),Z599,Z599⟩,Z1462,(R u57 (R u50 Z2497 50) 57),Z3521⟩,⟨Z814,(R u100 Z1720 100),(R u50 Z2770 50),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1053 u69 69),Z2005,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u42 Z431 42),Z4057,(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1294 u58 58),(R Z2377 u106 106),Z3337⟩,⟨(R u6 Z638 6),(R u96 Z1509 96),(R (R Z2618 u52 52) u59 59),Z3577⟩,⟨Z882,(R u100 Z1831 100),Z2808,Z3829⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3981,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R u57 (R u42 Z2072 42) 57),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z500 u43 43),Z4082,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1377,(R u107 Z2415 107),Z3388⟩,⟨(R u7 Z694 7),Z1549,(R u100 Z2690 100),Z3645⟩,⟨Z925,(R Z1874 u5 5),Z2833,Z3877⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4010 u60 60),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨(R Z551 u44 44),Z4143,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1419 96),(R (R Z2460 u44 44) u64 64),Z3456⟩,⟨Z746,(R u96 Z1639 96),(R (R Z2747 u113 113) u125 125),Z3733⟩,⟨Z965,(R u6 Z1924 6),Z2853,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1025 u5 5),(R u7 Z1976 7),Z2901⟩,⟨⟨(R u1 Z373 1),Z4039,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),Z2317,Z3317⟩,⟨Z610,(R (R Z1479 u89 89) u125 125),(R u57 Z2506 57),Z3545⟩,⟨(R (R Z840 u89 89) u113 113),(R u100 Z1773 100),Z2783,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1065 6),(R Z2033 u36 36),(R u122 Z3089 122)⟩,⟨⟨(R u42 Z440 42),Z4061,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1322,Z2385,Z3352⟩,⟨(R u6 Z650 6),Z1513,Z2639,Z3591⟩,⟨(R Z897 u114 114),(R u100 Z1837 100),Z2812,Z3837⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3985,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R u42 Z2126 42),(R u122 Z3201 122)⟩,⟨⟨(R u107 Z507 107),(R Z4087 u60 60),(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1400 u32 32) u60 60),(R u107 Z2420 107),Z3417⟩,⟨(R u7 Z701 7),(R Z1555 u32 32),(R Z2695 u114 114),Z3666⟩,⟨Z931,Z1889,Z2837,Z3881⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4014,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1158 u95 95),(R u107 Z2255 107),Z3292⟩,⟨⟨Z560,Z4153,Z560,Z560⟩,Z1428,Z2471,Z3481⟩,⟨(R u96 Z775 96),(R u1 Z1650 1),(R (R Z2752 u113 113) u125 125),Z3754⟩,⟨(R Z977 u52 52),(R u70 Z1941 70),Z2857,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3946,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1035,(R u71 Z1993 71),Z2908⟩,⟨⟨Z391,Z4044,Z391,Z391⟩,(R u57 Z1232 57),(R (R Z2328 u105 105) u125 125),Z3321⟩,⟨Z619,Z1487,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3564⟩,⟨(R u50 Z854 50),(R u100 Z1778 100),Z2794,Z3805⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3973 u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1077 6),(R u100 Z2043 100),(R u122 Z3094 122)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,(R Z1346 u59 59),Z2396,Z3375⟩,⟨(R u70 Z667 70),(R u96 Z1519 96),(R Z2645 u123 123),Z3602⟩,⟨Z903,(R u100 Z1848 100),Z2817,Z3854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3999,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3211⟩,⟨⟨(R u107 Z516 107),Z4134,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u96 Z1408 96),(R u107 Z2425 107),Z3434⟩,⟨(R u71 Z714 71),(R u96 Z1627 96),Z2712,Z3690⟩,⟨Z939,(R Z1900 u69 69),Z2841,Z3885⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4018,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1184 u32 32),(R u107 Z2259 107),(R u96 Z3297 96)⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1439,Z2483,Z3500⟩,⟨Z787,(R u65 Z1670 65),Z2757,Z3760⟩,⟨Z992,(R u70 Z1949 70),Z2869,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
