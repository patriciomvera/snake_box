import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 14966972619) (lf 25502392380)) (node (lf 401425) (lf 1515577) (lf 972895731106496662) (lf 3457325)) (node (lf 102815008776339) (lf 1135011022027194524) (lf 23623090208) (lf 3441003)) (node (lf 99517145063587) (lf 8486466157489704943750) (lf 7315742797) (lf 12482723847))) (node (node (node (lf 1122437) (lf 116560715481146) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 5839167571) (lf 141304359002361)) (node (lf 10403111059) (lf 8120639529) (lf 1558297154224275482) (lf 3359035)) (node (lf 12684861589) (lf 11806195463340117327904) (lf 15772442819) (lf 3539321)) (node (lf 1035923583015338118) (lf 972891882211819656) (lf 61030076833839) (lf 16912449543))) (node (node (node (lf 756683911430455428) (lf 117661971955796) (lf 756683911430455428) (lf 756683911430455428)) (lf 3959857203) (lf 14698569923) (lf 3547567)) (node (lf 117108525670547) (lf 103916399583387) (lf 139103053766861) (lf 3178833)) (node (lf 12819095703) (lf 15235342531) (lf 127008761233574) (lf 196613)) (node (lf 828759099802173576) (lf 1053955576194228418) (lf 140203773452463) (lf 14362001425))) (node (node (node (lf 253969) (lf 138553095848026) (lf 253969) (lf 253969)) (lf 11363464596172608782356) (lf 972894631594852500) (lf 3178773)) (node (lf 117658348609670) (lf 8389107765) (lf 12913148743045081579550) (lf 3359067)) (node (lf 11476967587) (lf 47834058006599) (lf 13355929156955920744490) (lf 15704342533)) (node (lf 129205167022243) (lf 15906513101) (lf 811059) (lf 12482723864)))) (node (node (node (node (lf 1204359) (lf 17047027752) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16040845519) (lf 139104127525053)) (node (lf 1450129) (lf 466985) (lf 136903762043093) (lf 3260721)) (node (lf 837756402579759250) (lf 4228341791) (lf 843875) (lf 3359091)) (node (lf 810742502000967812) (lf 114912455614661) (lf 8389501005) (lf 14227767303))) (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 6107619411) (lf 141304291885304)) (node (lf 7748434236364146507923) (lf 16644513972) (lf 122610379350171) (lf 3277117)) (node (lf 1302559) (lf 1441184869865881632) (lf 892997) (lf 3391869)) (node (lf 89462576903014139050622984) (lf 58829979639883) (lf 16040943791) (lf 196625))) (node (node (node (lf 630801) (lf 136353669906516) (lf 630801) (lf 630801)) (lf 417827) (lf 186922681647172) (lf 3227913)) (node (lf 954848892909928580) (lf 855787295844221098) (lf 1135028616763703500) (lf 3342673)) (node (lf 2214846489) (lf 1613893) (lf 843849) (lf 12080685108)) (node (lf 58827831877675) (lf 5167996997) (lf 16040960177) (lf 15435874321))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 103916265447589) (lf 52232641470487) (lf 3375385)) (node (lf 10330428900450345598984) (lf 95509714816837451367415836) (lf 140202699612367) (lf 3277151)) (node (lf 12013854883) (lf 98531217785703672605851654) (lf 130307900334251) (lf 16912449541)) (node (lf 3288703019) (lf 8707854109071898132676) (lf 1859763) (lf 14630469656)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 5436465225) (lf 139104060407996)) (node (lf 1812111379) (lf 8120639513) (lf 136354006221012) (lf 3424565)) (node (lf 1946378261) (lf 4228341791) (lf 7181492323) (lf 3506547)) (node (lf 3154436131) (lf 119310502125705) (lf 15906726061) (lf 14630469639))) (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (lf 3288703017) (lf 6107586579) (lf 3219847)) (node (lf 46732801122323) (lf 32439015923739) (lf 999920078253867210) (lf 3440961)) (node (lf 6375596059) (lf 6644342851) (lf 7449927751) (lf 3506557)) (node (lf 101716168335497) (lf 120410416455883) (lf 17114718415) (lf 12080021521))) (node (node (node (lf 1679505) (lf 126458199326806) (lf 1679505) (lf 1679505)) (lf 12550840499) (lf 186922681532436) (lf 3260685)) (node (lf 47830836387863) (lf 855786745484361882) (lf 1135028616360984732) (lf 3473749)) (node (lf 270361) (lf 5704884293) (lf 6912811049) (lf 14227767301)) (node (lf 102816082665643) (lf 7315497029) (lf 17248919729) (lf 16643981329))) (node (node (node (lf 1433735) (lf 17047568490) (lf 1433735) (lf 1433735)) (lf 846777897163571348) (lf 1540282755446358038) (lf 3522841)) (node (lf 50031738740763) (lf 139100906021037) (lf 1144036915530088654) (lf 3440993)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 129207851638955) (lf 1105937)) (node (lf 4094009381) (lf 6376005711) (lf 25233924152) (lf 16912449560)))) (node (node (node (node (lf 73733) (lf 136351522422836) (lf 73733) (lf 73733)) (lf 11879702695) (lf 14027448521) (lf 140754603065566)) (node (lf 3422740499) (lf 31339638497305) (lf 52232909905995) (lf 3408183)) (node (lf 10537361557) (lf 139650796044462) (lf 7181459491) (lf 3408249)) (node (lf 127004935774371) (lf 119311039013001) (lf 16980484269) (lf 15704342535))) (node (node (node (lf 1630343) (lf 128656283091016) (lf 1630343) (lf 1630343)) (lf 11879686313) (lf 14295916691) (lf 3416479)) (node (lf 83417800140907063963435012) (lf 105016045559987) (lf 999919527894007962) (lf 3342663)) (node (lf 12819112095) (lf 14161584323) (lf 131407143297191) (lf 1089543)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 131407411994799) (lf 13422362641))) (node (node (node (lf 1417373) (lf 17047404630) (lf 1417373) (lf 1417373)) (lf 12550824083) (lf 119311307415701) (lf 3211535)) (node (lf 84023517438318590189256710) (lf 33539064504365) (lf 6376087583) (lf 3408215)) (node (lf 2617548835) (lf 954873085387358340) (lf 1621361843396739112) (lf 14630469637)) (node (lf 129205167038635) (lf 14832738507) (lf 1153052362329948336) (lf 2080785))) (node (node (lf 1695919) (lf 1396149973103820838) (lf 122610110881991) (lf 3277083)) (node (lf 120407194837147) (lf 851282596235411612) (lf 1144036915261587614) (lf 3457381)) (node (lf 3020234789) (lf 127008023044291) (lf 1062978719843958954) (lf 11274616839)) (node (lf 11611234469) (lf 14027448519) (lf 16711876792) (lf 109962437656616))))) (node (node (node (node (node (lf 1204357) (lf 128654135607336) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 16040714443) (lf 208915598770236)) (node (lf 663569) (lf 466997) (lf 999917878962077846) (lf 3178801)) (node (lf 120407194820755) (lf 1564735) (lf 193520355377184) (lf 3457387)) (node (lf 99517413499043) (lf 1646665) (lf 7315742765) (lf 12483354682))) (node (node (node (lf 1220741) (lf 117660227125306) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 6107603027) (lf 17249067261)) (node (lf 12013723795) (lf 8120639513) (lf 1558297154224209946) (lf 3391803)) (node (lf 14832345237) (lf 1441185969646010416) (lf 15772442787) (lf 3187075)) (node (lf 1384489) (lf 972891882211803272) (lf 16040943847) (lf 16912539772))) (node (node (node (lf 900799099506311300) (lf 119860995244116) (lf 900799099506311300) (lf 900799099506311300)) (lf 3557187619) (lf 14698569875) (lf 3383707)) (node (lf 117110136283283) (lf 105015911276715) (lf 139103053766813) (lf 3211601)) (node (lf 14966579351) (lf 14161633475) (lf 130857387475110) (lf 1089560)) (node (lf 828759099802157192) (lf 1053962173398221003) (lf 9372022478413690945710) (lf 14362484822))) (node (node (node (lf 385041) (lf 17047437402) (lf 385041) (lf 385041)) (lf 11363446580124630417428) (lf 990909030104334484) (lf 3227925)) (node (lf 18143619768341) (lf 8389107757) (lf 122610245099727) (lf 3391835)) (node (lf 12013838499) (lf 56630687899719) (lf 131407546245323) (lf 15704563818)) (node (lf 837765199746654370) (lf 14832738501) (lf 679987) (lf 13422362648)))) (node (node (node (node (lf 1335431) (lf 102266661453876) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 8781650092566125297862) (lf 140754468831452)) (node (lf 1712273) (lf 466969) (lf 136903762043081) (lf 3309873)) (node (lf 981871590655615122) (lf 516143) (lf 876643) (lf 3391859)) (node (lf 810742502202318980) (lf 119310502125765) (lf 8389500973) (lf 14228185172))) (node (node (node (lf 73735) (lf 136351925076026) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 5839151171) (lf 3162371)) (node (lf 1220629) (lf 16644513960) (lf 121510733439179) (lf 3350935)) (node (lf 2214846487) (lf 1597507) (lf 565285) (lf 3416479)) (node (lf 101716168335525) (lf 58829979607107) (lf 17114718439) (lf 1187864))) (node (node (node (lf 9887797121271134814212) (lf 138552693194836) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 417811) (lf 186922681647124) (lf 3178765)) (node (lf 954862087519248516) (lf 855787295844221082) (lf 995415378645057692) (lf 3375445)) (node (lf 270367) (lf 46734412128323) (lf 843817) (lf 12482723845)) (node (lf 58827831894059) (lf 7315497035) (lf 17248936145) (lf 15436226662))) (node (node (node (lf 1433745) (lf 17047535718) (lf 1433745) (lf 1433745)) (lf 103916265447573) (lf 47834326425623) (lf 3408153)) (node (lf 10330428900450345582600) (lf 103916399665325) (lf 140202699612319) (lf 3318163)) (node (lf 15235080355) (lf 118210990497987) (lf 130307900137643) (lf 16912523388)) (node (lf 3288703013) (lf 1695823) (lf 1728691) (lf 15435874328)))) (node (node (node (node (lf 1597603) (lf 119858847760436) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 5436448841) (lf 141304358887615)) (node (lf 3422724115) (lf 3825639465) (lf 136354006221000) (lf 3506485)) (node (lf 2214830101) (lf 140200551866543) (lf 6913024067) (lf 3539315)) (node (lf 6912532515) (lf 119311039013061) (lf 139104127639757) (lf 14630838362))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 11215841098488869093392) (lf 14430150867) (lf 3227907)) (node (lf 29139004497941) (lf 11584834534455804051498) (lf 999920078253867162) (lf 3473729)) (node (lf 6375596055) (lf 5033746499) (lf 56631493189671) (lf 3539325)) (node (lf 101716705222821) (lf 129206509478091) (lf 17114718383) (lf 12080783412))) (node (node (node (lf 1286277) (lf 128657222615126) (lf 1286277) (lf 1286277)) (lf 12148170915) (lf 119311307530437) (lf 3293453)) (node (lf 5838675991) (lf 1548349) (lf 1826911) (lf 3490133)) (node (lf 10805821584) (lf 117111478853827) (lf 991305) (lf 14228168788)) (node (lf 129204361732267) (lf 12249124497688531386436) (lf 140753462198480) (lf 16644186232))) (node (node (node (lf 1695879) (lf 138555109113976) (lf 1695879) (lf 1695879)) (lf 828761849185206420) (lf 1540278906820018198) (lf 3162395)) (node (lf 50031738707987) (lf 139100906021021) (lf 1004422578034032798) (lf 3490145)) (node (lf 1351717) (lf 127008023060679) (lf 1071986469458690250) (lf 1187975)) (node (lf 7315365933) (lf 5302214727) (lf 141303956054201) (lf 2080792)))) (node (node (node (node (lf 172037) (lf 138550545711156) (lf 172037) (lf 172037)) (lf 12819243183) (lf 14027432137) (lf 140754603065534)) (node (lf 10134659219) (lf 66524279119913) (lf 52232909840411) (lf 3424567)) (node (lf 12684861595) (lf 139650796044446) (lf 15772475619) (lf 3424633)) (node (lf 127005338443943) (lf 972891882211819716) (lf 1135037413930401964) (lf 15704580202))) (node (node (node (lf 1122313) (lf 136352864600136) (lf 1122313) (lf 1122313)) (lf 797232803100295312) (lf 14698602707) (lf 3449251)) (node (lf 83418980732527781374738436) (lf 105016045559979) (lf 121510733455565) (lf 3162443)) (node (lf 10671579287) (lf 15235326147) (lf 130857387704518) (lf 1106053)) (node (lf 828759099802173604) (lf 129207314800843) (lf 140203773485263) (lf 13422960712))) (node (node (node (lf 1679517) (lf 126458467762266) (lf 1679517) (lf 1679517)) (lf 837768498751226002) (lf 121510330671253) (lf 3244303)) (node (lf 118208171532435) (lf 68723570860085) (lf 6376054863) (lf 3424599)) (node (lf 2886000675) (lf 954875284410613892) (lf 59930565173323) (lf 14630821978)) (node (lf 102816082649251) (lf 15906480331) (lf 140753461969072) (lf 2080913))) (node (node (lf 927837191354318982) (lf 1396149973103820822) (lf 122609976533143) (lf 3359007)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 6376005665) (lf 3228009)) (node (lf 3557105701) (lf 127008023109831) (lf 1071985919098699946) (lf 11275395112)) (node (lf 12684992683) (lf 14966989007) (lf 2072701) (lf 116559507521576))))) (node (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 14966972615) (lf 208915598770236)) (node (lf 1187977) (lf 3825639449) (lf 999917328870719638) (lf 3211569)) (node (lf 120409073901723) (lf 516155) (lf 23622975520) (lf 3285391)) (node (lf 99517413531813) (lf 44535120453701) (lf 68726792478797) (lf 13422362631))) (node (node (node (lf 1351813) (lf 119859250413626) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 5704933443) (lf 17249067257)) (node (lf 12013756563) (lf 136901614280873) (lf 1558295504352788506) (lf 3440955)) (node (lf 14832607389) (lf 1441185969646010400) (lf 1053968771877191842) (lf 3219847)) (node (lf 26940786663461) (lf 1663051) (lf 17114718443) (lf 2080775))) (node (node (node (lf 237585) (lf 126458065109076) (lf 237585) (lf 237585)) (lf 3557187603) (lf 8043744303020015894674) (lf 3178761)) (node (lf 117110136348821) (lf 105015911276699) (lf 139103053717709) (lf 3244369)) (node (lf 14966841503) (lf 15235375299) (lf 1071983720075411622) (lf 11275378728)) (node (lf 1400875) (lf 1679437) (lf 17248936173) (lf 14630469649))) (node (node (node (lf 647185) (lf 128658296356966) (lf 647185) (lf 647185)) (lf 103916265447603) (lf 990910679573102740) (lf 3277077)) (node (lf 10330428900450345598996) (lf 8389107741) (lf 140202699612375) (lf 3440987)) (node (lf 15235063971) (lf 56630687883331) (lf 131407546245291) (lf 16643981317)) (node (lf 1053937981860438178) (lf 15906480325) (lf 203416228479026) (lf 14227767320)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 1712209) (lf 140754468831420)) (node (lf 1204243) (lf 991289) (lf 136903762026697) (lf 3375413)) (node (lf 981886983818403986) (lf 516127) (lf 811075) (lf 3424627)) (node (lf 1368103) (lf 110514274869385) (lf 16980484331) (lf 14362001415))) (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 1450033) (lf 5839151123) (lf 3187075)) (node (lf 29138736029715) (lf 1531963) (lf 121510733373595) (lf 3375425)) (node (lf 4228128799) (lf 4765294659) (lf 1603340847549022244) (lf 3441021)) (node (lf 101716705222823) (lf 12175256455500821782594) (lf 16040911055) (lf 11274616849))) (node (node (node (lf 1286289) (lf 17047388244) (lf 1286289) (lf 1286289)) (lf 3959840803) (lf 1531270608053633044) (lf 3195149)) (node (lf 1237015) (lf 855787295844155546) (lf 1135028616763703452) (lf 3391829)) (node (lf 2214830105) (lf 5704818755) (lf 8121016393) (lf 12483338298)) (node (lf 58827831861283) (lf 5436448837) (lf 17248936113) (lf 15704342545))) (node (node (node (lf 1695889) (lf 136355146301546) (lf 1695889) (lf 1695889)) (lf 103915996881045) (lf 52232641372183) (lf 3424537)) (node (lf 1269787) (lf 103916399665309) (lf 140202699579599) (lf 3375457)) (node (lf 12013887651) (lf 127007083520195) (lf 131407411962059) (lf 2080773)) (node (lf 4094042157) (lf 5436465227) (lf 15168323762) (lf 15704342552)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 12396576851988690042896) (lf 141304358756543)) (node (lf 5570207763) (lf 3825639449) (lf 136354006204616) (lf 3522869)) (node (lf 4093911069) (lf 140200551866527) (lf 6913024035) (lf 3252619)) (node (lf 6912598055) (lf 114912455598217) (lf 139104127639725) (lf 15435874311))) (node (node (node (lf 1237127) (lf 119860189937736) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 14698586323) (lf 3260675)) (node (lf 46732801155093) (lf 11584834534455804051482) (lf 999920078253801626) (lf 3522881)) (node (lf 6375858207) (lf 13356277955) (lf 131407143526599) (lf 3383707)) (node (lf 97318121808009) (lf 129207314784459) (lf 140203773485287) (lf 12482723857))) (node (node (node (lf 1417349) (lf 136353804124246) (lf 1417349) (lf 1417349)) (lf 12148170899) (lf 121510330785941) (lf 3326221)) (node (lf 5838659603) (lf 4094124085) (lf 6376087639) (lf 3539285)) (node (lf 10805805200) (lf 117111747322053) (lf 991273) (lf 14362001413)) (node (lf 102815948431523) (lf 14027432139) (lf 140753462198448) (lf 16912449553))) (node (node (node (lf 1433759) (lf 17047683192) (lf 1433759) (lf 1433759)) (lf 846776247694688404) (lf 1540282755446259734) (lf 3195163)) (node (lf 10404224882845128286226) (lf 139100905971885) (lf 1144036915530088606) (lf 3514795)) (node (lf 29139809902627) (lf 118211393151171) (lf 1071986469458690218) (lf 196615)) (node (lf 90673421238059478307651620) (lf 6375989323) (lf 17181909208) (lf 98967321215016)))) (node (node (node (node (lf 303109) (lf 17047126068) (lf 303109) (lf 303109)) (lf 16040468655) (lf 941365585509941392) (lf 140754602934462)) (node (lf 10403094675) (lf 66524279119897) (lf 1558297154224275530) (lf 3506487)) (node (lf 14832345243) (lf 139650795946142) (lf 15504007363) (lf 3449251)) (node (lf 127005338427555) (lf 936859236700815496) (lf 1957999) (lf 16643981319))) (node (node (node (lf 40134926082057) (lf 138551887888456) (lf 40134926082057) (lf 40134926082057)) (lf 1466419) (lf 14430134467) (lf 3482023)) (node (lf 83418980840616371454885892) (lf 105016045559963) (lf 139103053766869) (lf 3244363)) (node (lf 12819095707) (lf 13624729795) (lf 130857387704486) (lf 1089553)) (node (lf 792726454291169416) (lf 129207314768067) (lf 140203773485231) (lf 14227767313))) (node (node (node (lf 1679533) (lf 128657491050586) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 990910679573217476) (lf 3260687)) (node (lf 86871553228934) (lf 4094074925) (lf 6376054815) (lf 3490135)) (node (lf 3422871587) (lf 1630279) (lf 13355938164705535475786) (lf 15435874309)) (node (lf 129204361715875) (lf 14027432133) (lf 140753327751344) (lf 11274616856))) (node (node (lf 139273) (lf 1396146674166186006) (lf 999917878962176198) (lf 3457321)) (node (lf 120407060603027) (lf 1135011022429913244) (lf 23623090256) (lf 3359083)) (node (lf 3557138469) (lf 7896134315035445444742) (lf 1941613) (lf 12080021511)) (node (lf 15906218155) (lf 16040730831) (lf 25502392428) (lf 117659019165736))))) (node (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 16040714439) (lf 141304224653533)) (node (lf 1319057) (lf 8120639541) (lf 119311441764553) (lf 3244337)) (node (lf 120409073868947) (lf 4228341807) (lf 1859683) (lf 3482023)) (node (lf 774711505958748292) (lf 5436416009) (lf 68726792478765) (lf 13422878792))) (node (node (node (lf 1613957) (lf 126456320278586) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 5704933395) (lf 17249050873)) (node (lf 14161240211) (lf 12416614568) (lf 122610379350219) (lf 3522875)) (node (lf 8117414157133615939732) (lf 1441185969377509408) (lf 7315677253) (lf 3375485)) (node (lf 2751782949) (lf 58829979623499) (lf 16040943823) (lf 2080903))) (node (node (node (lf 368657) (lf 128657088397396) (lf 368657) (lf 368657)) (lf 483379) (lf 1744981) (lf 3211529)) (node (lf 810733704834072708) (lf 105015911211163) (lf 139103053717661) (lf 3260753)) (node (lf 8191210140627843104918) (lf 8338874188302428700867) (lf 991335) (lf 12080021509)) (node (lf 58827026571307) (lf 5436448843) (lf 16040960209) (lf 14630920282))) (node (node (node (lf 9961593105864873607174) (lf 136354877866086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716973740181) (lf 1761367) (lf 3277079)) (node (lf 10330428896601853558792) (lf 68723570810909) (lf 122610245099679) (lf 3490139)) (node (lf 11476983971) (lf 56630687948871) (lf 130307900334283) (lf 16644087928)) (node (lf 1053944579064422562) (lf 15906611405) (lf 1859795) (lf 14362001432)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 5436465229) (lf 140754468700348)) (node (lf 1543675923) (lf 8120639529) (lf 119311374647496) (lf 3391797)) (node (lf 1286173) (lf 4228341807) (lf 811043) (lf 3473779)) (node (lf 6912548903) (lf 119311039013063) (lf 15906726093) (lf 14362402902))) (node (node (node (lf 319495) (lf 17047175226) (lf 319495) (lf 319495)) (lf 26941189365801) (lf 6107586627) (lf 3195139)) (node (lf 46730922074131) (lf 33539064487963) (lf 122610245001371) (lf 3408193)) (node (lf 2080595991) (lf 5033730115) (lf 1892455) (lf 3473789)) (node (lf 97318121824393) (lf 12175328513094859710530) (lf 16040911023) (lf 11275477032))) (node (node (node (lf 1417361) (lf 119861129461846) (lf 1417361) (lf 1417361)) (lf 3959840787) (lf 1531270608053633044) (lf 3244301)) (node (lf 2080579607) (lf 846779546229620890) (lf 1135028616763637916) (lf 3424597)) (node (lf 270365) (lf 5704851525) (lf 8121016361) (lf 13422862408)) (node (lf 10994520702001000833058) (lf 7315529805) (lf 17248919761) (lf 15704662122))) (node (node (node (lf 1302663) (lf 138554169589866) (lf 1302663) (lf 1302663)) (lf 846777897163571364) (lf 1540282755446358086) (lf 3490073)) (node (lf 50031738724379) (lf 139100906021045) (lf 140202699579551) (lf 3408225)) (node (lf 15235113123) (lf 118211393167559) (lf 131407411962027) (lf 2080901)) (node (lf 7315267629) (lf 5436465223) (lf 2039929) (lf 16643981336)))) (node (node (node (node (lf 1089541) (lf 128654940913716) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 14027448525) (lf 140203773386943)) (node (lf 1812127763) (lf 8120639541) (lf 1794139) (lf 3359031)) (node (lf 4093878293) (lf 105015844126878) (lf 7181459523) (lf 3375481)) (node (lf 96218610196643) (lf 119310502109321) (lf 16980484301) (lf 15436144742))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (lf 11879702697) (lf 14295916739) (lf 3326211)) (node (lf 46732801187861) (lf 11584825526706189451290) (lf 990912328639266970) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 13624713411) (lf 131407143526567) (lf 1105925)) (node (lf 101716705222793) (lf 120410416439491) (lf 131407411994831) (lf 12483436602))) (node (node (node (lf 1679493) (lf 138552827412566) (lf 1679493) (lf 1679493)) (lf 12550824099) (lf 121510599237781) (lf 3162383)) (node (lf 5838725143) (lf 8389107771) (lf 6376087631) (lf 3359063)) (node (lf 1335331) (lf 918844288368394372) (lf 598057) (lf 14362386518)) (node (lf 129204227498147) (lf 13758980293) (lf 130857723101360) (lf 16912621692))) (node (node (node (lf 1695903) (lf 17047715964) (lf 1695903) (lf 1695903)) (lf 846777897163456660) (lf 119311441748167) (lf 3244315)) (node (lf 10404368998033204142098) (lf 139100905971869) (lf 1144036915530023070) (lf 3424613)) (node (lf 3557072931) (lf 127007486173379) (lf 1071986469458493610) (lf 1105944)) (node (lf 11879686315) (lf 14027448523) (lf 17181909176) (lf 102265856147496)))) (node (node (node (node (lf 565253) (lf 109963645616186) (lf 565253) (lf 565253)) (lf 11745452199) (lf 1728595) (lf 140203706269886)) (node (lf 12013707411) (lf 3825541145) (lf 12765570287405265141786) (lf 3522871)) (node (lf 12684894365) (lf 4228358177) (lf 15504007331) (lf 3506553)) (node (lf 783718705347707014) (lf 972888033719779464) (lf 61030076833871) (lf 16644104312))) (node (node (node (lf 79791760605864921497911300) (lf 17047289928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 434227) (lf 14430134419) (lf 3514795)) (node (lf 99516339626131) (lf 103916399648923) (lf 121510733455517) (lf 3490125)) (node (lf 14966579355) (lf 14161600707) (lf 1071983720075411622) (lf 1187973)) (node (lf 828755251310133384) (lf 981897982156300482) (lf 140203773452495) (lf 14228267092))) (node (node (node (lf 918828892453732484) (lf 136354072559706) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464596172608782372) (lf 990910679573217428) (lf 3293455)) (node (lf 117657878806662) (lf 4094074909) (lf 52232909938767) (lf 3539287)) (node (lf 6644097059) (lf 47833655337027) (lf 13355938164705535475754) (lf 15436128358)) (node (lf 129205167055019) (lf 14832771277) (lf 811091) (lf 12080021528))) (node (node (lf 270353) (lf 1396149973103722518) (lf 999917878962176150) (lf 3244331)) (node (lf 120409073885339) (lf 1135011022429847708) (lf 193520355377184) (lf 3391851)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 8389501035) (lf 12080701492)) (node (lf 11879686309) (lf 13893198023) (lf 208915598770236) (lf 119858042454056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca43cc1990a81 0x1cb243dc33b066e 0x1964033487d8c76 0x18bc392865890ff) (w 0x654440c00100ce 0xedc1a341938326 0x22161b9847c9107 0x12c2443c2e10bfd)) (q (w 0x17a444c3bb09d2 0x1b02445c5950b26 0x188430d46c18e46 0x1b063608656911b) (w 0x17a447c6210c31 0x1cd434b48918b32 0x18ac391864a9127 0x225e00088958096))) (q (q (w 0x226629085230029 0x226e29083bd0af1 0x1932315c62b0001 0x1964318c04b0c62) (w 0x1966311860a8c9b 0x17a44ec6230c19 0x15d42bd820907b6 0x95c12c8014913f)) (q (w 0x228e179888a9143 0x2252452c4c100bd 0x1b2a44ac00102fa 0x169430d48a78c86) (w 0x22ae28d85ec9153 0x22b631c868f04c1 0x22be27584e900f5 0x1b5a458c3e70ae5)))) (q (q (q (w 0x34c13d48b3914e 0x22de08384b2916b 0x186245cc6230c35 0x10e42f648bb8c46) (w 0xc54277861e917b 0x2306055844a917f 0x230e06b80d50325 0x1862462c72b0e31)) (q (w 0x232631188c78b62 0x1ea465c6230c39 0x12ca466c3150626 0x182a15fc5eb057e) (w 0x147c00a48cf87b6 0x234e312861891a3 0x1bf246ac22900f5 0x235e39386fd8e6a))) (q (q (w 0x2366285857f0ab9 0x15ea46dc5a30af5 0x101c46a48dd83c2 0x73e10781ce91ab) (w 0x83e219848908fd 0x1792467c3d9119d 0xb6c12f48df8846 0x179c24048e18482)) (q (w 0x238e1b9848b0a82 0x176a462c8c50d1d 0x121c24048e58b56 0xd9c23748e78866) (w 0x137e21484df11d3 0x98a473c37311cd 0x904475c01d0036 0x1a8632186a091db))))) (q (q (q (q (w 0x17e2477c4e50909 0x1cac36648f1854a 0x23d637a869291e7 0x23e613188f78da6) (w 0x1ea47dc63f0da5 0x17c247ec4ef0b66 0x240631c88ff8e32 0x190434a49038d9a)) (q (w 0x241e1de84b8920b 0x1212480c9010d1d 0x224c346490989ce 0x243624585f49217) (w 0x12242fa490f8c4a 0x18e439486009223 0x245639587289227 0x16ac30d49178e32))) (q (q (w 0x138c1dd84b89233 0x1a3439a87089237 0x18f631e867c923b 0x113233ec2d70c01) (w 0x7c00d891f8842 0x248e17782ca9243 0x19d2492c48d0bf1 0x94416546758e4a)) (q (w 0x10ec27284b2924f 0x24ae22887509253 0x24b638d871d0d61 0x1c6a339c7230ce5) (w 0x1cd4356492f8c76 0x122447849318d2e 0x24d637a866e9267 0x1cac34749378e3e)))) (q (q (q (w 0x1bc249cc6af0d1f 0x1b3c282893b8c76 0x24fe112807a927b 0x23f630d88fd0c39) (w 0x18624a0c3730a75 0x251627689438b7e 0x1a424a3c87d0d9d 0x165c448487d90fa)) (q (w 0x252643e86009123 0x3aa4a5c10705a1 0x134c280494d82a2 0x253c107892a929f) (w 0x18e431d86cd0de2 0x544075866b0cda 0x33400f801b0032 0xcd41bf463b8eaa))) (q (q (w 0x1b3439586ee9257 0x24f649e8450929f 0x15d231dc28b0c75 0x34c31d49518bd2) (w 0x18fc337894c8c77 0x6c00c85f10e3e 0x18ee31d87650546 0x1b6a31fc7350dad)) (q (w 0xb84300466f8e3a 0x25362d288d28db7 0x9e24a9c63b0e81 0x14f41828955831a) (w 0x25662d5853c92af 0x22aa4adc35d0a89 0x16b429d495d84a2 0x258614685f092bf)))))) (q (q (q (q (q (w 0x14ea4b1c2970be1 0xfdc2ed496586e2 0x130c45249678806 0x11fc1c78484914b) (w 0x15242a587f892d3 0x20dc2ab880092d7 0x1224426496d92d6 0xf4075496f90b2)) (q (w 0x155c3a749718532 0x25d62ab87ba92e7 0x17724bbc557107d 0x13c028808b0b36) (w 0xe4242878e92f3 0x15443c3497b806a 0x25fe2d785da92fb 0x257a4c0c3e306b5))) (q (q (w 0x233c1df495f86f6 0x26160ce853c9307 0x28c06e49878b5e 0x183426388909313) (w 0x10d4259498b8c1e 0xbf402c82fa931b 0xcdc1eb835a85f7 0x1aee39186ba85fb)) (q (w 0x3cc1d583a7112d 0x734250849d01de 0x10ec48d498f8392 0x26461ce87ba9237) (w 0x25e24c9c0b504c1 0x15fc2fe49958112 0x26661b1846e932f 0x1eea315c62d0c55)))) (q (q (q (w 0x2d4225462d8aa6 0x11ca4cec4211337 0xa742f8499f8db2 0x192e325804a9343) (w 0x22c044862311c9 0x90416a825e9347 0x151c3e549a5852e 0x26a616a8324934f)) (q (w 0x247a4d5c1510a05 0x1efc3e187ab016a 0xa94246848b0f66 0x14ac0e187d30f76) (w 0x22404285470a92 0x15fc443491f82e6 0x247e366891e935b 0x9f24d7c23f04f5))) (q (q (w 0x7ac19449b181a6 0x166c2eb41f183e2 0x13c2d589a31367 0x26d6045808900a2) (w 0x19a4dbc35d08e5 0x1c94317464d8c9a 0x53405980e48c5f 0x1c964da87da829b)) (q (w 0x247e48f89b98f96 0x12243dd834f0f7d 0x8f42f249bb8916 0x26fe12385e4937b) (w 0x1f5c4e0c57f0bfd 0xb4c4df87b705de 0x11344de80ab04ea 0x1f0c21087cf0a16))))) (q (q (q (q (w 0x1eec246848b0f7e 0x1cd433449bd8aae 0x189c2fb49c38d2e 0x25d62458974938b) (w 0x1b340b9852b1379 0x5ec3d987290e16 0x1f4a295c91f0f5e 0x247c3d7852b0aaa)) (q (w 0x34c182827a8a57 0x26f6215862a923f 0x1ebc0e182810be1 0x5cc04480850aaa) (w 0x271e29586390e32 0x272604480850385 0x1c224e5c24704f5 0x237c22688a7914e))) (q (q (w 0x2d427287c70846 0x12244dd87bf0c3a 0x34c18187c30fb6 0x63411f827d04f2) (w 0x5ec3d781bd0f56 0x5cc2858089010a 0x1eba46fc5f30502 0x237c3d982a512ea)) (q (w 0x18e434c89c70fa6 0x25e24bac7cf0a56 0x3924ddc08905de 0x26ec13a49cd82a2) (w 0x1f0c06989cd0156 0x19ac0b9825112ea 0x1ecc3d585f30502 0x14ac31c869911be)))) (q (q (q (w 0x25d64e387d30f9e 0xc1412381a704f1 0xa943d789750f6e 0x1f3c14088df0f66) (w 0x1f4c29586390d32 0x5443d541a7938e 0x9e40d2832111bf 0x8f41698289060a)) (q (w 0xc860b9827304ee 0x54401e829f01d5 0xf624587bb0f56 0x27324bac6210bed) (w 0x273e14f89bb81a6 0xc84055803d0f86 0x1ecc3d587af0f6e 0x5cc4e487af02f6))) (q (q (w 0x1f0c4e787aa8643 0x94413980ab007a 0x1ebc0bd87b30642 0x271c3e981a71392) (w 0x18e433586990d5e 0x26e201ec1730a56 0x1ad20d3c7bb0a92 0x14942f643218c82)) (q (w 0x19061e084b88a57 0x264235ac2a30be1 0x1ede04580850aae 0x264631c87290bf9) (w 0x190c4dcc6ed0a01 0x271e210844a8c87 0x17da4e4c6250fb5 0x18fc34649cf854a))))))) (q (q (q (q (q (q (w 0x34c11f826308e2 0x152c3d782a50f66 0x26d42fb87cb0502 0x10843d5803d0c4a) (w 0x1f6c0d3848d0f7e 0x98c485827a834f 0xa943d980d3047e 0xa04181854b0f5e)) (q (w 0x26d42fb861d0f96 0x1f6c0d384d30c4a 0x112201ec7ab007a 0xd3c22441a78842) (w 0x16942c685d893a3 0x11c24e9c08b0112 0x18fc38b49d581a6 0x27660a8850093af))) (q (q (w 0x1b3431c89db8dde 0x1b5a366c0b5138e 0x277623886438c86 0x1eac4efc0d302a2) (w 0x1efc3e1842109a6 0x278e169860093c3 0x17c4280893b0e35 0x1eac38dc2a302a2)) (q (w 0x27962d589a69277 0x1dcc39f851d11a1 0x1eac05a87b291a3 0x1ebc4e982a5007a) (w 0xf6310854b0bee 0x1cfc1c0835b0739 0x214036877300a2 0x22cc22449d38116)))) (q (q (q (w 0x10841b1834f08de 0x1b64395870a9167 0x3c008852493cf 0x1b7437a869c93d3) (w 0x27b628d857293d7 0x1a6a481c9030895 0x2d4131469b8e3a 0x27c624585f893df)) (q (w 0x27ce1b9848b0741 0x22c04486270bb5 0x176c30385d693eb 0x1f4a4fbc08b0112) (w 0x1f2c31389f98a8e 0x2244fb85a30bba 0x132a4fdc58d0116 0x1344f087db09ca))) (q (q (w 0x27a42f649e180a2 0x188c48889e093d3 0x13402884e5099e 0x27fe4d189a693fb) (w 0x139426789fd0fa6 0x9d24fec04d00a2 0xc0c30d4a018186 0x281611f825e9407)) (q (w 0x1bba503c17b04bd 0x14043008a09922a 0x27f64fe87da9417 0x5ec399890504bd) (w 0x12f42794a0d8c02 0x27f44f0806d00d2 0x27f631f86ec93c3 0x2242ed85a51329))))) (q (q (q (q (w 0x1f6c4f08a0f8116 0x25e62d2897893c3 0x2784312893b0fa5 0x180249dc7db09a6) (w 0x279430f49e185b6 0x284631287d31276 0x190246bc8d70abd 0xb3a509c011020e)) (q (w 0x41c25c857113c6 0x24ec3b9873f1132 0x1ca42f484350fae 0x1f3a44cc7190c72) (w 0x18e43948899132e 0x13402884d10e32 0x1f4c14685f10fae 0x2844309893b11a6))) (q (q (w 0x1abc46f83248c27 0xa0c30087290c72 0x17b412887b305c2 0x13426884350c26) (w 0x1f5c508830300a2 0x18e621988848c27 0x1440268613099d 0x1bce37a86f28c27)) (q (w 0x1f3e3ed89e513ed 0x18642d585490f95 0x1f6c24687bb0c42 0x133c49d87cf0fa6) (w 0x1f3e02680510996 0x9e232dc65b00cd 0x111244cc27b1186 0x982222c00f0026)))) (q (q (q (w 0x237e36988c391ea 0x14f247ac43308f9 0x14426749e58332 0x285e3138a15809a) (w 0x1b42c685c313ed 0x22c04485dd00d6 0x1f3c50b85f49433 0x285e12d85ec8f9f)) (q (w 0xdfc00880130682 0x269e4d387d29437 0x268c3ed47cf8f9e 0x18623e7ca150f9e) (w 0x285631189a38b56 0x121250ec34f08a1 0x287e008837901ba 0x134510c0a50211))) (q (q (w 0x284430e4a2380d2 0x15c41684a119276 0x14ec1b9862c944b 0x1f2c2d589b50a36) (w 0x284320462d8a8e 0x14d44fb4a278022 0x15d40b681e293ef 0x12e41e0858d0b46)) (q (w 0x27dc2f688a11446 0x1dcc036805106f2 0x24ec035804f0e7e 0x1a7a450c7cf0876) (w 0x18b43ed469f8d6e 0x1a6c13d462d8f86 0x121c31c49f78e5a 0x1b6c14189f68c73)))))) (q (q (q (q (q (w 0x15c425c49f7847e 0x186430983169453 0x12e42b686138c3e 0x2843ed85ed144e) (w 0x1b402880dd1312 0x11fc03580690ee6 0x1f3c49d87c30876 0x14424484d08adb)) (q (w 0x18b43e987c3009a 0x17d43e9404d8ada 0x1f4c02686270c5a 0x1c74336456d8c5a) (w 0x28ae31085f48cdb 0xcf4450c8a106fd 0x15b4245877300da 0x1f0c026862d0fa6))) (q (q (w 0xb1450887da945b 0x17b451684b91446 0x1f3c3e1843b1276 0x28441a088a09423) (w 0x122c026877300da 0x1f0c31687d30ada 0x234428d8a26809b 0x1eea450c06d00a2)) (q (w 0x284624588d18a92 0x121445087cb0ada 0x10ec31687d3009a 0x15b649d87cf0f86) (w 0x12142b689890bd9 0x1dcc3e1843b009a 0x1363e7893b00d2 0x17d22b6c71d0ded)))) (q (q (q (w 0x27242fa462d8c4e 0x1dce2da86188def 0x184a367c71d0d9d 0x24ec03580690b6a) (w 0x168c29d46138e4a 0x27ec30987da9143 0x25e446946138e4a 0x24ec3ed80890c4a)) (q (w 0x28624c4c62d12f3 0x27264bc86270c26 0x1344e4803d1311 0x12f43df86130f96) (w 0x422026c7cf12f2 0x90412f4613858a 0x8c01384628f9f 0x188c312887292f3))) (q (q (w 0x17944f3846e9313 0x8c09088909393 0x217c246883493f7 0x288e19b83c09433) (w 0x2864513c54910b5 0x288c22f811b096e 0x10a423180271122 0x28b64fd8597083e)) (q (w 0x44009833b142d 0x12342298a2f86ae 0x9c12e88670bea 0x28ce12085e49463) (w 0x28cc4154a35903e 0x70a519ca35091a 0x12341cb88050552 0x14b42a58173145e))))) (q (q (q (q (w 0x28cc38787070df2 0x9c1a4825d08a6 0x195e391865688a7 0xe9c391c1cb0c99) (w 0x15742af817d0752 0x1c1c37c87030a5a 0x90409485e50e1e 0x21b442f882b00f6)) (q (w 0x1e7c3e8879d0eca 0x28c42a484530bea 0x9c448810f05e6 0x15f44c485b30692) (w 0x196451685c90b2e 0x16742d585a50b62 0xe9c0e4872288a7 0x1b642ae855f09be))) (q (q (w 0x1c2c383872b0e06 0x90437cc5e50e1e 0x4a408782f31056 0x21b442f807b1122) (w 0x1d9c3e8879d0eca 0x2752391c57d0f3e 0x1b642a487e309aa 0x28d2517c70b0e56)) (q (w 0x2862517ca2f0a92 0x22441798a2f0a92 0x15243a74a19891a 0x1c8e391848d1432) (w 0x279e4df89e713a9 0x1fac17984d5104e 0x1c8c3af885b1122 0x27ec2d9845308ca)))) (q (q (q (w 0x16942d88659145a 0x12da229c59d0b56 0x288c44887238236 0x165c21a8463004e) (w 0x142c4324a1993f6 0x286432c4a2d8a12 0x169451685b108a6 0xd0c1e044538b56)) (q (w 0x22bc1a1c4b3096a 0x210c21486f8915f 0x46c4108241115e 0x165c448810f05e6) (w 0x1ec32c81290afa 0x1ef43c48751108a 0x114c423878b0ea6 0x28b42d985b10b3a))) (q (q (w 0x285a229c5ab0b4a 0x121237cc0110026 0x15244184a199436 0x212442285f50916) (w 0x121250dc5ab1082 0x13bc495861d0282 0x20ca495c06f090e 0x1ea517c48d0a92)) (q (w 0x24ac2314a318f3e 0x215403d843308be 0x1224517492b8f3e 0x19644fd892b0bea) (w 0x16cc4c484531436 0x122442885ab0b62 0x19644fd892b0bea 0x16c42d584531436)))))))) (q (q (q (q (q (q (q (w 0x112a229c9890b66 0x20d435b84230daa 0x46c13088af0d2a 0x1e1c3f18891016a) (w 0x16cc2d885a50e9e 0x1a5632c859705a6 0x188c2fb82810a92 0x2334277861c915f)) (q (w 0x28442fa492b80f6 0x176c31285ab0f96 0x262631280890116 0x284620e83df0c15) (w 0x17542ed85970839 0x122c18b8a1b8436 0x186c27684ef0bea 0x28be4c486250c32))) (q (q (w 0xbe22e3c5c71421 0x182c2ee81250402 0x2d446f84489423 0x22bc42d87eb0846) (w 0x22be2d582d3069e 0x1a5248ec91d04c1 0x17bc2fd8453115e 0x182417c811b1252)) (q (w 0x122c2e38a110412 0x9742fb85f50502 0x262451785b1047e 0x108c4e844538c4a) (w 0x8c01384608b8f 0x1a5631285f48c13 0x147c01b8225033d 0x186c23c853b0a86)))) (q (q (q (w 0x24344b685ab142a 0x176a457ca2b0c4a 0x1e1a494c2370b66 0x28d24e8c7970a92) (w 0x108c16a80b5123a 0x247640f88350fc6 0x284641885491089 0x1b4c05a82d51185)) (q (w 0x152422488270fd6 0x107c508891d069e 0x13bc30e81411432 0x2744516825d00f6) (w 0x13b446446d3847e 0xa0449486d29187 0x22741f385f7083a 0x262422988af0c1e))) (q (q (w 0x114e4618625121a 0x186a369c9d11255 0x24ae2d9891d8626 0x24344c484530da6) (w 0x189448888c30c4a 0x15dc006898288a7 0x186c51782bb119a 0x18942c685a5113a)) (q (w 0x24fa369c8c31312 0x11e42a1893f806e 0x28542fa861b09de 0x230c4c486250b56) (w 0x2744369845293a3 0x1ec0a08a1888a7 0x18644bd88cd0b66 0x114c272843b0c3a))))) (q (q (q (q (w 0x24344c4846704ba 0x114e4e888c30c4a 0x28642fb82a512d9 0x230c46689d1121a) (w 0x189427781411312 0x112445389be8da7 0x2034405880f069e 0x28b445785f7054a)) (q (w 0x83c4a688cd08a6 0x24344e886d3083e 0x1ec0a084ef0c4a 0x13f2369c8c31312) (w 0x1c2c2f24385870a 0x1b4c2d98a1a8e17 0x230c312890d1312 0x230c4c4862511fa))) (q (q (w 0x91c18282788da7 0x25f2457c289114f 0x18944e7877b121a 0x1b4c3cb84530efe) (w 0xf8420e445393a2 0x1b4e16b882887c3 0x9cc13781210191 0x16c02e82f89187)) (q (w 0x131c262805e919b 0xfe420385d691fb 0x454280497b86fa 0x25f639686f10c02) (w 0xc6618d80750631 0xc6e0a08145041d 0x82408d88cf00bd 0x183c4c689898962)))) (q (q (q (w 0x27a24dfc435097a 0x46c44f40a7814e 0x21124e8c2d10592 0x10a442149e98a8e) (w 0x28662a688309423 0x17fa50dc3b9068d 0x24dc0744a2b85a6 0x28ce272861e945f)) (q (w 0x19a51ac36b08f9 0x17fa360c4150d82 0x1f92394c72b0e52 0x7941644a3781a6) (w 0x28ee0b081889473 0xb2251ec1df0591 0x18bc000495192a2 0x28fe48a86d88c5f))) (q (q (w 0xa1413e89eb08e9 0x11ba520c23f01a6 0x1bac3294a438852 0xb9c13046538096) (w 0x7f40f242e78166 0x195e32b8066948b 0x17a523c1d90591 0xb2a524c58f0b22)) (q (w 0x1ca438c4a4b827e 0x1bfe39586fe8e53 0x17c2348c71d0d21 0x1ca42f84a4d925e) (w 0x1c0e38387028e53 0x1512527c2851169 0xff42ee4a518a36 0xfec2ed43fd8baa)))))) (q (q (q (q (q (w 0x1741804a538812 0x295e09284d114ab 0x29660a882950649 0x6342f189b70a85) (w 0x1a5c36b827f04f6 0x34c2f887170e6a 0xbf601382fc8d2f 0x61a36bc3d71445)) (q (w 0x940c44187804a 0xd5e01383568313 0x6821adc02706b5 0x940c541a1806e) (w 0x32e01180ca8317 0x37a0cfc037033d 0xd407040df806a 0x37601a80dc81c3))) (q (q (w 0x73a46ac03911a9 0xcc02141cf83d2 0x55604381548087 0x54a020c0330081) (w 0x22411d4087810e 0x32601180c882a7 0x1072063c023018d 0x9c1ac41e98116)) (q (w 0xd6601c837e8477 0xe021bec03906f9 0x9c4c0437f8072 0xf8604583e08703) (w 0x2e220ec1f91475 0x6401f40b98036 0x10560418414807f 0xda24c0c51f10f1)))) (q (q (q (w 0x6c05e43698062 0x2ee00d80ba817b 0x236a119c0810465 0xb406c48db8a36) (w 0x261e28f898681b3 0x532491c2511245 0x110c509414d852a 0x284e0068a1e936f)) (q (w 0x25ea052c0a5014d 0xbc0c940a78072 0x1a5e14886968327 0x246ec52311b9) (w 0x18d400046338c66 0x631b80008c6b 0x12a31bc6510095 0x1954025464f8c9e))) (q (q (w 0x194632e80668097 0x4da033c65f00cd 0x1a040fa41378cf6 0xf4e35f83d283eb) (w 0x179232ac70f0bc9 0x1c342f2465d8e12 0x19ee38885e48cbf 0x7d22f2c7130bc9)) (q (w 0x1bd436e41f58e0e 0x1afe37a86e68d03 0x19c21e9c6f507a5 0x1adc35346718d6e) (w 0x1ade39a86e08d4f 0x197209bc735026d 0x1cac351465d8e6a 0x1b7639586e28d47))))) (q (q (q (q (w 0x197a370c72b0e15 0x1c54324465f8e3a 0x198e38a86628c93 0x18ca371c7150df5) (w 0x1c1434446338e2a 0x1b1e38286c68d13 0x18da31ac7050c69 0x1c1432846378e0a)) (q (w 0x19e37580668ca3 0x12a000c6ab0001 0xd400a404b8d56 0x1ce0398014806b) (w 0x52355c7370029 0xcc00a40298052 0xde01b80148067 0x5201cc0390029))) (q (q (w 0x1c400a406f80de 0x1b9e3b8801480e3 0x52375c7930029 0x1dec00a46f58f06) (w 0x1c163cb80148df7 0x52383c7770029 0x1e1c00a47098efe 0x1c363cd80148e17)) (q (w 0x52387c7a70029 0x1e8c00a47118f3e 0x1c563c580148e27 0x1ea00ac78f0029) (w 0x2c03d40098012 0x36006807a8017 0xfa03dc73b00f5 0x10a01fc07d0056)))) (q (q (q (w 0x8402040438042 0x1076012841c8083 0xa2355c0170d55 0x8401940298e72) (w 0x1b9e39e86e68067 0x1baa03dc73f00f5 0x1d3437a46eb8eb6 0x1bee3a286fa8deb)) (q (w 0x1c1a382c75f0e09 0x1d2438447078e86 0x1c2e3a7870a8e13 0x1c3a386c7630e19) (w 0x1d9c388470f8ede 0x1c4e3b587128e23 0x5238ac7530e29 0x10f450940158eae))) (q (q (w 0x54414f83288e3b 0x15cc0fe857a8e57 0x1cde1de83468e6b 0x1cee1208293140d) (w 0x9cc1388205030d 0x17a3a6c0c30e8b 0x1d6e25384bf0e6a 0x9f23b1c17b11c1)) (q (w 0xdc2a2446b88d6 0x8c13b476b8072 0x9543a64277804a 0x12ec3ad474d801e) (w 0x95445e475b9276 0x1184091845c8ee3 0x5b41df857a8eef 0x34c3f4477b8026))))))) (q (q (q (q (q (q (w 0xc002825a8eff 0x1e1e4ec87e08f07 0x1e2e144828b0fb9 0x17b23c7c51d0a75) (w 0x13c23c9c4370a42 0x17b2278c4f500ee 0x9ca27ac52304a6 0x13e23cbc0250046)) (q (w 0xb5c4e0479b80ea 0x1e8e09f81088f3f 0xdfa3d3c57f10e1 0x50c070437f880a) (w 0xe401a8480917b 0x24ee524857291c3 0x25ee0f08a490ae9 0x2022503c19d0a89))) (q (q (w 0x4fc0854a138aaa 0xa4414787dc943f 0x28ee06984749447 0x1c344b089171381) (w 0xe4c2eb4a5b8e22 0x297e2a3885094bb 0x12024e8c1e113a1 0x15da530c461066a)) (q (w 0x91c13c4a6383a6 0x216426a886294cb 0x1cee16a873a94cf 0xa3e14782870fe9) (w 0x1fda534c42908e1 0xb6444b4a6b8aaa 0x29be509887494db 0x29c642985b510a1)))) (q (q (q (w 0x29ce284850b09aa 0x29d642184d51081 0x29de40984d51021 0x219a53cc5550ff9) (w 0xd442244a7b8a96 0xb64315864b14fb 0x143428780b70162 0x1a3c37082630f9e)) (q (w 0x1ae216cc24111e6 0xfcc000c3690002 0x1a3c39d43698062 0x1794482873a87e7) (w 0x29fe21182410d73 0x271c1a780b10001 0x143428480310892 0xf1c53640018a1e))) (q (q (w 0x12743e780ef01e6 0x1b5435b89050942 0x143428780010d96 0xc40bd842314fe) (w 0x254c149808307de 0x1bbc237847109fa 0x621183f30db2 0x218c4048a6710b2)) (q (w 0x143c1b443f3909a 0x152c1b44a6d8a12 0x29b653686e1049a 0x7d21f9c3f31039) (w 0xfcc41741f58b06 0x29fe53c885487e7 0x2a063fd85551091 0x108422580b50fb9))))) (q (q (q (q (w 0x20042da88028fbb 0x1f72541c5090a16 0x223c541867b11f6 0x10841208001100e) (w 0x112c07187de8fbb 0x20542da8816950b 0x7d2543c5090a16 0x193c1d7822f02f2)) (q (w 0x18bc319887f0d7a 0x19ec12682af0562 0x3bc0798333078e 0x23ec35b84a1093a) (w 0x4ac54286cb0da2 0x11c427e850107de 0x108436c86ef08de 0x5e63d8877d0e8e))) (q (q (w 0x7d631f81511371 0x29b4330846f0172 0xd3c1a680ef0c56 0x128424e824d049e) (w 0x1b74370844b0892 0x223c543817911e6 0x1fd43a3877d1036 0x21720bcc4210fba)) (q (w 0x1424285885b0b6a 0x904117c88f0d72 0x5e43ff881310c2 0x2d43f341798842) (w 0x142c53842af8896 0xabc365865d0a12 0x204444784230482 0x5e60bc8857109e)))) (q (q (q (w 0x142c42285b5108d 0x223c35c86d18a12 0x203c42584290482 0x5e43fd88431082) (w 0x1f762aa880082f3 0x26e60008a830c31 0x26e432e871712c5 0x9042108001100a)) (q (w 0x17c416c87188003 0x26e60bd829b05b3 0x1e443e287ff10be 0x10840008a6d8eb2) (w 0x1fd42aa88188003 0xb62000c00114e3 0x204414d817b0846 0x1d543e0878d109e))) (q (q (w 0x600088550ffa 0x1c6437086d10c31 0x10a4120829b0be2 0x210c420880f1092) (w 0x60bc80010ff6 0x34004800b0dd5 0x8bc43041798f8e 0x90421084d50ffe)) (q (w 0x197436582ae845f 0x213c447842314e6 0x29dc120822f10ae 0x1f043c689b8845f) (w 0x135442a87fd0eaa 0x1084536429b8846 0x8bc53b829b109e 0x1052000c00114ea)))))) (q (q (q (q (q (w 0x1e1a117c6790d8e 0x209441184d50dde 0x112c05a87e08537 0x2094211829b11e6) (w 0xfcc000880b1042 0x20c03f85028003 0xabe24685f48537 0x21c416cc58d0c15)) (q (w 0xe942bc43f38a16 0x183435b81fb093a 0x23f439d888b0d1a 0x131c026876f10e2) (w 0x10a4283850b07e6 0x21dc12084290d72 0x3cc44b43f39012 0xfce1f9881c8d73))) (q (q (w 0x2ec363c6350cc9 0x21641f988628da3 0x23144b143f394ce 0x29c443a88090e76) (w 0x13c4156800107e6 0xfce203837c8003 0x9e23aac0ef0da1 0x132a3c3c2470512)) (q (w 0x3c444047c7824a 0x13f2078c431085e 0x103427e44138826 0x26e621786e0918b) (w 0x244443a4a6d8a2e 0x1932000c0011426 0x18ca3cac7c90f2a 0x23e44cd47c98862)))) (q (q (q (w 0x1cea47cc299016a 0x23e43f9490b9216 0x108c404824102f6 0x20740008863109a) (w 0x17c19b87228003 0x118c24683e506ae 0x10d425e897908be 0x2743d147238412)) (q (w 0x48402f88cf096e 0x10d44bc89bf0e46 0x12f4307860b0412 0x1e8e20086d68e47) (w 0x12ca467c88b0c19 0x23e6307860b1312 0xab43ed87231099 0x21ca000c00110ee))) (q (q (w 0xda4c4c8070aaa 0x29ba4dfc00d0012 0x108432f40018002 0xb540a5832494e7) (w 0x2a1621084709507 0x2a1e29181d70ae9 0x296449cc93904c1 0x145c32f4a89816a)) (q (w 0x2d43a14517884a 0x2a3628588529517 0x1122547c92f0d49 0x240a1a5c4250696) (w 0x21b2548c4270162 0x154c3fc4a938a16 0x25c4486883e8ff3 0x5441308693126a))))) (q (q (q (q (w 0x90416a87f3016a 0x2a5646f89c692e3 0x21643f980b505aa 0x155443a824112e2) (w 0x108442c49719012 0x2a6616a8a88952f 0x4404829312e1 0x25c60b381e28003)) (q (w 0x196c319834b0c95 0x109c3174a9b8cae 0x1402212c99b084a 0x2a7e0a88a9d8de6) (w 0x2072550c50b102d 0x1a443b140018002 0x112a3b1c9e10e5a 0x1fca551c4270162))) (q (q (w 0x20243b18aa58532 0x2aa633c80f6954f 0x25e216809708e1 0x2aae349893501cd) (w 0x39a556c5550fa1 0x18ee00d80190c76 0x2782557c4110a05 0x2a743984ab1922a)) (q (w 0x2ace0058710953b 0x21fa55ac00b0df5 0x202209ac13509b6 0x23b1caa50ec6) (w 0x2c3844001954e 0x2a963d98009001a 0xb5c553c1510649 0x2ae61ea81e8956f)))) (q (q (q (w 0x49a1e7c3cf0c99 0x440e4abb8182 0x2af60e285748003 0x21a254cc2411531) (w 0xb5415a4abf8a9e 0x2b0e35186ae9583 0x2b1608c809d018d 0x2a2563c13f096d)) (q (w 0x15544034ac9827e 0x256e0c6895a9597 0x2962566c5230bd9 0x29343964acf85aa) (w 0x2b4e33180ba95a3 0x2212563cac70961 0x108423748858916 0x2a6614a8a9895ab))) (q (q (w 0x28264f08a0909f9 0x299a56bc42b08dd 0x98256cc433086a 0x245434c487d90fa) (w 0x10cc243845c95b7 0x2b7e0a7850095bb 0x2ea570c4230891 0x189c5374ae382a2)) (q (w 0x2782000c00110ee 0x1d8c0004a9d953a 0x2b1423140019012 0xcdc1eb83568ec7) (w 0x2b9e0c78a6495cb 0x1b22000c0011039 0x14443704ae98096 0xc4016847295d7))))))))) (q (q (q (q (q (q (q (q (w 0x264e14a899295db 0x1cca577c8fb0cf5 0x1adc24e4af18d4e 0x19c436f4af38e4e) (w 0x23ac555874095eb 0x6600d801912a6 0x1192475c4230941 0x14f2232c023004e)) (q (w 0x3401a4aab8b46 0xd5456e4af78016 0x2b4122826095f3 0x10ac1af847295f7) (w 0x9ec10a827c86bf 0x2bfe09d80dc95fb 0x23de13088f70895 0x2252450c51b1141))) (q (q (w 0x884522489582ee 0xb42580c927059e 0x1a62581c2cb03f6 0x2022456c27b115a) (w 0x1fca582c86b0a96 0x1b8434c4b0781a6 0x2c2e214865e9613 0x266a586c0ff096d)) (q (w 0x2c2413d4b0f8846 0xbd417b805e9623 0xd941b388809627 0x16c02c859a962b) (w 0x162c17186048b37 0x183c02688a48b17 0x1c8c375404d84ee 0x275454284290e2a)))) (q (q (q (w 0x34c13d869d0d02 0x1cfc00380050006 0x17ac24486088d3b 0x1d2412886f48e47) (w 0x9ec05a8305162f 0xc338869f01ca 0xa2c11e8007000a 0x12cc09e83169633)) (q (w 0x187437582b90452 0xc26984d5111e 0x183c2f58007000a 0x9944ba42b98c42) (w 0x2c6436f42658f06 0x1c1c069815113aa 0x1c00280030572 0x17ac4bc87530842))) (q (q (w 0x100425b42b98eae 0xae615c876e9637 0x1c9a58ec6cd0e85 0x1b6c3844b1f8cba) (w 0xc33e86f504a2 0x2c5a590c007000a 0x1ccc4cd8b178cfa 0x34c0a88b190daa)) (q (w 0x108400380050006 0xae438987570e86 0x1d4c0018005000e 0x12e215cc5eb12f2) (w 0x16c41e0807b027a 0x234c4a6861d0b66 0x25e62f5800700ae 0xffc30f86130971))))) (q (q (q (q (w 0x14ec1be807709d2 0x14c00380030b56 0x184e3b785eb0bd2 0x184c58cc5490e09) (w 0x1c00180050e9e 0x17ac2688609091a 0x14c02b85fb099e 0x18944bc46138572)) (q (w 0x13543b786eb12f3 0x1c002800309a6 0x1c1c0fa89989647 0x10a4304848d0e9e) (w 0x1c144bc86eb0996 0x1c00280570006 0x16ac59185eb00a6 0x1e418b41f5911e))) (q (q (w 0x1a72592c14512f3 0x99402687070502 0x51459284f30f06 0x2c8c11e80550606) (w 0x184c38981f50c42 0xae40018005000e 0x16cc03d404d8eae 0x1884026861b0812)) (q (w 0xae4309871303ea 0x1d5c0038003000a 0x9f40c786fa84cb 0x25d40698281054a) (w 0x266436f869f0f06 0x1824246874f0e0e 0x13ac37584cb0852 0x14c02b870504ca)))) (q (q (q (w 0x7d4591823d0bd6 0x184c38987570572 0x16ac0018005000e 0x1c4c310804d0c36) (w 0xc00280070c26 0x184c4ba8712809b 0x9960018005000e 0x10241be85411631)) (q (w 0x9ec0c683030c36 0x275436f869f04fa 0x1d3c383842901a6 0x12f4304848d0dd6) (w 0x2c8c11e85eb0bd2 0x184c38981f50c42 0xae40018005000e 0x7d613282810eae))) (q (q (w 0x1c240fa8b1d0ea5 0x1c591804d04a2 0x1363ab8003000a 0x1dba0fac94f0a01) (w 0xb84130404d809a 0x1a443968b2084cb 0x2a2c11e82e104c2 0xae602687230ea6)) (q (w 0xc15c82950e0d 0x3aa15cc007000a 0x24f436a83870ce2 0xd3c05a815108a2) (w 0x122c140874f0e0e 0x1c8c3a985f50bee 0xc0028007009a 0xc15c87130c4e)))))) (q (q (q (q (q (w 0x18aa15cc007000a 0x1dba228c50d0a1e 0x67a286c5f50c4a 0x184e29d85410b5e) (w 0x1bec286848b12e5 0x1c0028003054a 0x13615c8749009a 0x17da286c8e312e5)) (q (w 0x189c17f469d809a 0x9dc34e805500a6 0xae43a48251009a 0x16ac2a38704809b) (w 0x1ac449786b480ab 0x1d0a13bc151064a 0x17c438842b98e36 0x1c0028003009a))) (q (q (w 0x1b8429384488d3b 0x149e48a85fd11e6 0xc02680550e21 0x1563b78007000a) (w 0xc02682b90e21 0x18642698007000a 0x1b6a02ac0550ede 0xa5c15cc5f1122e)) (q (w 0x1c4c36d8b168e47 0xc00280070c46 0x77c2ba405580aa 0x1c44146869c8f07) (w 0x1c0028003009a 0x1c6448a8054809b 0xb7412f404d809a 0x1343b7405582fa)))) (q (q (q (w 0x1a7608b89c6809b 0x1a741928113138d 0x1a761e681a68227 0x1c5a471c3091505) (w 0x224c13e493d8cba 0x25ce06b8470929f 0x1ca24bac32f0759 0x14244e44a838afe)) (q (w 0x182621986089517 0xb2a354c6370d51 0x10d42314b1781da 0x9c01184bd1633) (w 0x17c44eb8472963b 0x2c8604880f493af 0x9f243ec87d0bfd 0x133a073c0e71386))) (q (q (w 0x15c2308465086a 0x9e02980270046 0x119605a88df1339 0x39433588f31339) (w 0x34c0a88283016a 0x10a426a89dc91bf 0x237c38a8b1d0dd6 0x1c002800301a6)) (q (w 0x122430446eb82a2 0x1ec11182d08c13 0x139427684ef143e 0x1dbc310861b0c3a) (w 0xc18183050dea 0x1340298007000a 0x237e06e848480f7 0x186430e831511aa))))) (q (q (q (q (w 0x183c265843b09ca 0x2a2454c82d30dea 0x1d4c03d876f0c42 0xc37580150c12) (w 0x14c003800500ae 0x14e11f82830e7e 0x182434d88b50ead 0x2a2419287150d62)) (q (w 0xb840a8823f0506 0x1400380530e26 0xd8451d40578006 0x564317813510fe) (w 0x2bec12f827d06be 0x5c348869b0cde 0x34c11f873d0e72 0x4d626d8aae80f7))) (q (q (w 0x1ec1afc72d0db5 0x182424687570e9e 0x1c4c1708283004e 0xc002800700a6) (w 0x9e02b830d0616 0x15e130869106bd 0x1c5203dc2e1016a 0x14c389807b004e)) (q (w 0xa0c00380050006 0xfc41e74027847e 0x5c38d86050a0a 0xc340a8873d0e72) (w 0x97c52c81f10616 0x8fc14182e105ce 0x1c64347891502a2 0x1c84190871f0de6)))) (q (q (q (w 0xc01387111342 0x232a00bc007000a 0x1dbc38d805389a6 0x1c4c01387110606) (w 0xc0028007002e 0x134c50a876e85cf 0x1bec0c7875f0e36 0xc9c0c6822d0372)) (q (w 0x5c38982e704f2 0x1c5c39088930642 0x8401281511342 0x974154823f0506) (w 0x1400180270e22 0x245c4b04017800e 0x9e1a686328043 0xb9e14183051351))) (q (q (w 0xd862f8892d0649 0xa0c18680d704f5 0x5c3a143cf847e 0x77c18982d0802f) (w 0x1bae114831c8c13 0x1abc39cc9150db5 0xb7c0a783608e7b 0x1cfe0cd854286c3)) (q (w 0xb7412f81eb0645 0x1d3e211844a83d7 0x9d41698aa70e0d 0x1400180250ea7) (w 0x1d240268023000e 0x244c3574757802e 0x1d7c2868014925b 0x1bec383818f01a6))))))) (q (q (q (q (q (q (w 0xc0128273054a 0x1340118007000a 0x9ec06680170e92 0x1d0a286c279031a) (w 0x24bc28687110d6a 0x1400187570d62 0x1ac43a9450d800e 0xc012850d0d36)) (q (w 0x1340118007000a 0x1e5a286c0170e92 0x5c3a4804d0502 0x1872286c50d0df7) (w 0x14043a1c4d30c4a 0x17c43b3870702a2 0x1cb4398892f0de6 0x14343b783030df6))) (q (q (w 0x278c0018007000a 0x1bd413a82ef0e26 0xc012850d060a 0x1340118007000a) (w 0x1122286c0170e92 0xb4c13a4753869a 0x13401180250c02 0x1d0a3abc0170e92)) (q (w 0x54419285010606 0x1d9c13a82d30e0e 0x24bc37983210be2 0x1d5c39687310e66) (w 0x1d240268023004a 0x1c00286fb002e 0xbbc13a46fb8006 0x8e0268023004a)))) (q (q (q (w 0x1bd401186fb0e25 0x5c3a4850d048e 0x1dbc0018005000e 0x1649683248007) (w 0x1e28283f10829 0x5e12584270dc1 0x97a011c2110645 0x8a012c15d02b2)) (q (w 0x24543574023842a 0x12120acc5ff009b 0x13a430f415d8a72 0x10242b942158b76) (w 0x169c2b944278962 0x1354238450d8776 0x178c4cd46fb8852 0x8b42eb474380f6))) (q (q (w 0xd642424749881a 0x10a426a846e8eaf 0x1cb4443475f86c6 0x1dbe1818a588ecf) (w 0x1e0a3cbc5b50c35 0x3923c1c51b0b72 0x90c13149a981a6 0x168c29f426382ee)) (q (w 0xe42a387050a36 0x225229fc003006e 0x61a44ac351069a 0x27761388275054a) (w 0x78a50fc11d0215 0xa345264aa783f2 0x9de1518276949b 0xd5a557c3d7077d))))) (q (q (q (q (w 0x4741664afb87ca 0x191c01f4b1d824a 0x54413180eb084a 0xc4514263816a) (w 0x191e001888a884b 0x17a445c003113d 0xc452405f8006 0x22460018890913f)) (q (w 0x230a451c0031315 0xc52448a58006 0x23f600188fc9187 0xe23b5c0030ed5) (w 0xc47040398006 0xde001803691c3 0xd2039c00300e5 0xc03740358006))) (q (q (w 0x1d6e001875a80df 0x1c249dc0031275 0xc4e840718006 0x25ee001897a9317) (w 0x23e24dfc003137d 0xc46748f98006 0x27460018af6919f 0x2b5a001c0031625)) (q (w 0x2140de432d865a 0x2b9c4114a498112 0x4840634ad790a2 0x8fc141827895cf) (w 0x2a2e11f8a8a95ef 0x2c00680090e0d 0x2c6c4c647078f56 0x9243194b13886a)))) (q (q (q (w 0x50c06e4b1b802e 0x1932591c63911ce 0x13f42808411022a 0x66c29e41158826) (w 0x191c17b860e8823 0x182c179889085ef 0x10bc3e444138c1e 0xf9c092805e8f93)) (q (w 0x2c9e020839c964b 0x17a594c2a50081 0x15e2595c2eb05da 0x178c2354b2d83c2) (w 0xbbc12882c888d7 0x273c0c48a48965f 0x16ac4fa4a49809e 0x2cce19d8afa9663))) (q (q (w 0x1f2c229803d0f85 0xcec1ab403d9662 0x2cd608384b69663 0x32a59bc33b06b5) (w 0xd041ce40cb891a 0x27d44d949d393a6 0x22c044804f00a2 0x29242f981c0809f)) (q (w 0x14dc29a87b70f5e 0x21428d851f009e 0x274a027c6f70112 0x1f2c2a487bb0916) (w 0x2140288b37009e 0x1f2a29ac6f70116 0x1eec5988549009e 0x1bdc0288535091a)))))) (q (q (q (q (q (w 0x14d63618414809f 0x26d229bcae90829 0x18a44ca46f78a36 0x151c3e5851b0dee) (w 0x982314c04f0fa6 0x17ec31446f785b6 0x1ebe29484488c53 0x1f6a3dbc107059d)) (q (w 0x1f4c31487d713fe 0xd041ac404f809e 0x18a61de84b08683 0x9d23ebc2e30645) (w 0xb5c2ff40c98192 0x22de22188b6932b 0x23924d9c4410bd9 0x9fa044c08b0112))) (q (q (w 0xb9430048e5851a 0xb8411f8260936b 0x27d604f85ec93a7 0x1d0a1acc33d06b1) (w 0x7cc1944743852a 0x4406341ef83de 0x292611f8a4e93ff 0x33406988e70f85)) (q (w 0x13c0c68958949f 0x18940444ae98fb6 0x154c59bc7d30113 0x2243ed4b398fb6) (w 0x2cee11f827c8113 0x1bec0bc4b3d949e 0x17b459184350f86 0x9f43d9823d0ee2)))) (q (q (q (w 0x1c5c449863f167a 0x1b41458a4f0d6a 0x2ba4027806b00d2 0x2243e98b390f76) (w 0x12441ad83a280d3 0x14429d894106da 0x17bc027808b010a 0x16d40348b390f76)) (q (w 0x1f6c59b87db0e4a 0x1f6a028c9a7009f 0x1f6c0288625141e 0x1f6c01e869480a3) (w 0x14402787cb13f2 0x1a544fc403d8f7e 0x27e2028c7db0f96 0x23443e58051091a))) (q (q (w 0xf601e804f0f96 0xc9419482130465 0x14618289ca809f 0x1eaa034c43b11dd) (w 0x7842ba403d807a 0x1b635482e880d7 0x61a042c2ef0c21 0x11ac4ea408982c2)) (q (w 0x84e16d85fe8117 0x17b213ec37d10f1 0x10cc2f642e9888a 0x11ae1418a04888b) (w 0x136c23746a985c2 0x1eae00589be8e4b 0x1daa3d9c03d127d 0xf4004800d0016))))) (q (q (q (q (w 0x1c123dfc9650f77 0xf40058009001a 0x1f0e0508afe8e0b 0xd623e5c161154d) (w 0x87c4b8435987fe 0x1f6e2da8a508fa7 0x281a43cc5231659 0x16bc20848d18a3e)) (q (w 0xcce199836891df 0x1e5203dc29500f5 0x10dc53043698eba 0x1dee2f4877a8ebb) (w 0x22523cac0311629 0x178458d4895803a 0x132402d84cc927f 0x13362a587fe8993))) (q (q (w 0x1f9a3d5c03d0f55 0x89c3d5497180f6 0xe841ee835a934f 0x152c40343dd873e) (w 0x340048712937f 0x3924e5c03d0016 0x2d40a888b51386 0x27e6141823f01a6)) (q (w 0x1862502ca490fe1 0x2262503c4ed0b76 0x17941b383650d3e 0x2812507c4211392) (w 0xc02527c5e50d3e 0xa544e641218242 0x7d44cd49cd816a 0xf8c26841f582a2)))) (q (q (q (w 0xbf425c84b1023a 0x1336266885a85fb 0x274601e800913a1 0x29461458305156d) (w 0x422530c7df1016 0x1642684aa78142 0x12c408e810895d3 0x50418b4aff8972)) (q (w 0x2c6e58f85fc962b 0x34c3ef4b238842 0x2cde1ec83c0965b 0x2c6a59cc2471015) (w 0x6640df4b3d848e 0x20442728812967f 0x1025a0c4210846 0x1cc20dbc03d036e))) (q (q (w 0x5040544a9f953e 0x2d162a9880c9687 0x2c825a3c5471029 0x2c86252849d0262) (w 0x2062363c6c70171 0xdbc23e4b49851a 0x2d3607f82ce9697 0x2a9a5a7c3ff0a75)) (q (w 0x170430f413b8276 0x96412b8708954f 0xffc19e83be8e13 0x179c0a18ac896a3) (w 0xbdc3054ac98bd2 0x8840f142f7807a 0x78e2b985770a46 0x2c004800d0de9)))))))) (q (q (q (q (q (q (q (w 0x12ec25b4b53807a 0x292e0a28a4a96ab 0x4ea5abc09b01b9 0x1a42588b59823a) (w 0x2d6e201843b0972 0x2ad601e800d1569 0x2d7601e86470ae9 0x14da593c03d164d)) (q (w 0xbfa29bc4fd15be 0xf459542ff824a 0xf941f384629657 0x13ac5184b5f8bce) (w 0x2aca518c03d09d2 0x9d2559c03d001a 0xc3068b61840e 0x8140c44b63807a))) (q (q (w 0x12fc25d805e96cb 0x16342bb4b67807a 0x2c01c854296d3 0xf43d58009001a) (w 0x24f649e85f096d7 0x4f450f4b6d8842 0x109250fc2cf0592 0xf43234425807a)) (q (w 0x222e01e888a8c8f 0x235202fc03d00bd 0xf402148d5807a 0x10601e80408087) (w 0x224244fc03d113d 0xf44514891807a 0x27ee01e89fa9147 0x23f2461c03d1185)))) (q (q (q (w 0xf400648fd807a 0x2601e8008801b 0x24ea005c03d0015 0xf44c5493b807a) (w 0x25ee01e897a9317 0x233a47cc03d11f1 0xf400148cf807a 0x104e01e84128007)) (q (w 0x2c92594c03d1651 0x151c3ee403d807a 0x169c2d480088fbb 0xbc40ea82c8964b) (w 0x2dbe085805f027a 0x10dc00a819914f1 0x10cc2a388510872 0x27042bf88d696e3))) (q (q (w 0x188c20948d78a16 0x2dd64cb885696e7 0x228c5bbc2f111f9 0x2dee3118b7996e6) (w 0x17a5bec3a70c99 0x9d25bfc2f305e2 0x42a5c0c5eb018a 0x9d25c1c2cf027a)) (q (w 0x2e162f5818305ea 0x21420eec1dd0015 0x179c2a38b7112b2 0x2dc621988590866) (w 0xfce29e83f30a81 0x182c5c3c5970005 0x13140014b898c1e 0x1a525c5c60d0c16))))) (q (q (q (q (w 0x2e1c5c54b8d891a 0xbc45234b8b9146 0x2e3e24488f4948f 0x179c2bd87350fa5) (w 0x197c28988989723 0xed402f48998d36 0x26345c9c4b101fe 0x2e4c2594b95886a)) (q (w 0x5a40b181bc9727 0x16a411b85d682c7 0xb5c4968ab6972f 0x240058014925b) (w 0x2401c4b99801a 0x54a5cdc37906f6 0x80e2ed85d30406 0x2e7621f843d0e1d))) (q (q (w 0x2e7e004800d0e1d 0x15125d0c21b0bb1 0x269c2a04ba386f2 0x2e9e1708324974b) (w 0x15ca5d4c3790071 0x1ddc0634bab877a 0x121c5a54bad88c2 0x22e62d988b89697)) (q (w 0x84c578caf10569 0x15543fc421385b6 0x2ebe3118b8a8ff3 0x239c27784ed13a1) (w 0xdcc2a14bb18c72 0x1ae607786b89767 0x2ed628d85b51281 0x187a5dbc5e904e5)))) (q (q (q (w 0x60459f4bb98b6a 0x1124211884e967f 0x24041304bbb834e 0x12da480c4630156) (w 0x2c4e21a8b130dae 0x22e36c86990115 0xbd617a85990c19 0x21fa5cfc00b173d)) (q (w 0x18a2187c30f0622 0x89418e43118882 0x2d365958b4c8c53 0x9442ba858f1186) (w 0x17c1da893a977b 0x2f060c98278977f 0x2132179c2f300bd 0x17b25e1c859034e))) (q (q (w 0x26fc4344bc58a3e 0x2f1e152826e937f 0x2f2641184211041 0x2afe4398abf100d) (w 0x2f2e42385111089 0x209c40a8acf0fd5 0x2f3e0b485ec979b 0x4640844bd18a8a)) (q (w 0x51409e84b497a7 0x8a4110857497ab 0x21142a587fa97af 0xc4c18a800a97b3) (w 0x2f760ed817097b7 0x2f7e41e854d10d1 0x1ca25f0c47906f9 0x1cec4034be385c2)))))) (q (q (q (q (q (w 0x21aa39dc82d1036 0x2f9e41f8be58a92 0x2fa6220844300e1 0x1ca5e9c09d17a5) (w 0x12c45f5c4410886 0xcd41be4bed89d2 0x1b5c19b807297df 0x23b6476874a97e3)) (q (w 0x1d02560c2411581 0x90415a463b8c76 0x1ff23a0c82b1032 0x1f0c2424ad795ae) (w 0x84e120821297e7 0x2cd2500c2551401 0x242008b358886 0x22dc5f884b097eb))) (q (q (w 0x8a453181e297ef 0x2fee595827497f3 0x2ff608e813d0211 0x12e25ffc003142d) (w 0x15145164bfd97fa 0x8a45d04c018a0e 0x208c06987e09743 0x48c09282749807)) (q (w 0x94c12a88e0980b 0x20740fa87f2980f 0x44174c09909a 0x441de8bfc9817) (w 0x13d412a806e97fb 0x11045fe4c0d8bda 0x20ac4f0881897fb 0x129c30b8572981f)))) (q (q (q (w 0x2fee1288bfa9823 0x206a609c0d313ed 0x15e2502c857140a 0x86c1054c1583b2) (w 0x265c3694c178442 0x2408446d38c02 0xd5c1f184b09833 0x155c4024c1b95ca)) (q (w 0x4fc5e94c1d9076 0x2ce611f8b38983f 0x12da610ca8700dd 0x17a60fc4b1183e) (w 0x308607c81031842 0x75e29181d70af1 0x308e29181dd0ae9 0x9ba612c4030dad))) (q (q (w 0x30942584c27830a 0x66c2a24c298c3e 0x151c4344c2b8b82 0x16f40e98574985b) (w 0x30be2a3870483a7 0x30c62b982230af1 0xd23a2c2ab0e89 0x2cb44084c338136)) (q (w 0x1eec468876a965b 0x208c1828ad691a3 0x2aa631b8aa895af 0x1fb261ac1d300bd) (w 0x1faa61bc85313aa 0x6e261cc85113aa 0x20720dcc0430552 0xeec2134c3b852e))))) (q (q (q (q (w 0x2a5e54b884c884f 0x20ba484c43b1211 0x28401a4c3d860a 0xb5c170880a8143) (w 0xb5c36d880a987f 0x63c4574c418c02 0x22bc56d867c915f 0x1e6e03c879a9887)) (q (w 0x31163fb854b104d 0x200a5eecbdd0015 0xb42623c86d0aaa 0x6740054c4983c2) (w 0x2f7612b851f17ba 0x17a625c10505a1 0x12c425983d701fe 0x313e0cb822a989b))) (q (q (w 0x964083860917e9 0x95c6244c5189d6 0xb0616085789893 0x28962f484af1449) (w 0x32629c6251255 0x110456384271862 0xfec20485d8884f 0x31562a48866958f)) (q (w 0x10844cc4c579076 0x26c64d887e498b3 0x21ba62dc57f1051 0x155c4014c5d8a16) (w 0x155c4034c5f9072 0x9442f64c61907a 0x95c0ea82d098c7 0x21ee2d2887a98cb)))) (q (q (q (w 0x1fea633c3051059 0xb8440c418f831e 0x31ae4cb886498d3 0x110400681050971) (w 0x31be102830098db 0x792638c35f10dd 0x2cac49382cf0442 0x2ba2639c4b907b2)) (q (w 0xedc0064ae980ba 0xede1db807298eb 0x117263bcb0316cd 0x27443ab44938926) (w 0xd642424757801a 0x31e60048ab293a3 0x2d9c09283d909a1 0x22dc58182cb0972))) (q (q (w 0x30cc2304c7b820e 0x41c63988b698fb 0x2d9c2314c7384a2 0x1ede12c87b698ff) (w 0xb4411581050015 0x13a44634c8184ae 0x2acc2a78ab49907 0xedc5f64ab38e0a)) (q (w 0xc4c18a8ab2876f 0x321651f86da9567 0x2cd2643c0ff0601 0x245594c898782) (w 0x2632559c3150626 0x31463f4c8b96ce 0x2d9c3b14c7f886a 0x47425c47639916))))))) (q (q (q (q (q (q (w 0x323e0618b18991b 0x265a4d6c9ad1029 0x2b1458c4c91922a 0x32561fa89749927) (w 0x1f5a044c1f90111 0x227c5c942318462 0x325e0ec805e8faf 0x325a39bc5210e6d)) (q (w 0x325e16582c901fe 0xbca64cc0030c21 0x2ad2179cc97148e 0x12ec1f44a478012) (w 0x163c1da841b06aa 0x9445958c969937 0x2e565b38b94992f 0x262a64ec25918f5))) (q (q (w 0x2eaa4c5c52304ae 0x2eae4c587110a42 0x8e40ec81850415 0x2d3402f4c9f85d6) (w 0x3fc25c4b4d84a2 0x31ec5a180089943 0x48c02f4b4384b2 0x21e61da887898f7)) (q (w 0x1cd2651c67d104d 0x308a652c521077a 0x148c286800b0b52 0x327e2c88c9e9847) (w 0x230c1de8b671619 0x10d45d587110b22 0x1fc2824b0d9316 0x9044084bab8106)))) (q (q (q (w 0xa5c1914ca79046 0x16a45314ca985aa 0x2c4c58c4a639186 0x182c44889fb0236) (w 0x32ae25e88a305b2 0x1972656c1d10591 0x8841654caf8482 0x32ce12b82ce9963)) (q (w 0xacc15b830901ed 0xc262c78878856f 0x17662ec8ab90aed 0x21e63f0867d0fe1) (w 0x26ba51aca35180d 0x1cd45ca4287850e 0x301e14b88149573 0x68265ac10700e5))) (q (q (w 0x2c4a65bc21f02ce 0x2c444a4cb9958a 0x340048714912b 0x1bd265dc31517b6) (w 0x19f44114cbd8cfa 0x110439b4cbf90ae 0x330627286188e6f 0x31fa661ccbd0e25)) (q (w 0x28a43db4c7f80b2 0x109a514c5e7020e 0x330a213c521077a 0x2ad2661c009001a) (w 0x1c255ac0090aaa 0x1fb24c5c3131316 0x343204cc59376 0x331442946419832))))) (q (q (q (q (w 0x215c4dd87f09833 0x31de2548c76998b 0x2654159857d1579 0x2af616b89150d46) (w 0x1432663c5a50c31 0x188c663450d9186 0x2da425382d8998f 0xeec55c4cc98442)) (q (w 0x143464688889573 0x96463b4c8d8776 0xc4c5868c511997 0x2c62586ca310b66) (w 0x2f4a628c98d17a6 0x26364c68b19027a 0x26c6422818f1361 0x63e410818f14c9))) (q (q (w 0x3272666c3d90971 0xc540378c9d8886 0x33464578866999f 0x215c21082470cb9) (w 0x22c2669c82d1096 0xeec39a48b1876a 0x2d6e2038b5a99ab 0x179c44f84ab0e69)) (q (w 0x32641da857299af 0x25e603b89789933 0x336641189bb0fc1 0x336e42988b50fd9) (w 0x200e43288af1005 0x1f8266ec4030781 0x337e410880b139a 0x2bc2539ca7310a9)))) (q (q (q (w 0x91c16b8995060a 0x35405888ac95e3 0x225605b88948163 0x227c255859503ad) (w 0x12c45ac84b883af 0x22b64648c788957 0x328a5acc5570ff9 0x20fa670c1a7128e)) (q (w 0x2a2671c84d069e 0x11943f94ce581c2 0x682232c84d10b2 0xd645f94ce7844a) (w 0xd6621d84b30962 0x22625f9c549107d 0x604452489988d2 0x2e1e5c3860e914b))) (q (q (w 0x189c17a889f1711 0x33ae2a587f699d3 0x2022676caef0891 0x12e2677c83f0aae) (w 0x294008844319ba 0x33c61238b1e99bb 0x33b2679c67d0a12 0x33de2848cf5869e)) (q (w 0x33ce43b8a9719e5 0x20f267cc6cd0fc1 0x10844b848b39166 0x25c6620872d0cbe) (w 0x33ee62089470e85 0x33f643b8c3d13ed 0x20ba67fc07b0fe5 0x23041384cf399e6)))))) (q (q (q (q (q (w 0x2fca460c23d0bc6 0x17b25f9ccf30916 0x48c60289dd02ca 0xe041d183df09a2) (w 0x2ca44b58a3506d6 0x11f457482ff054a 0x33cc5f985f90876 0xbfc67e881c85ff)) (q (w 0x2fcc21d847f019a 0xa9467542ff99e6 0xbfe17f886a92d7 0x33cc2fc848b06b1) (w 0x2c7a17fc86b05fe 0x33fa1acc6db0a12 0x33fc40e4a358482 0x33ac62188089653))) (q (q (w 0x1d0c3f94bf3854a 0x1cb4367881d1887 0xbfc5f9884d1882 0x211a17fc86b10ee) (w 0x23644294bf391b2 0x197c3818bf30842 0x12e25f9c72d0e5e 0x197c09e83a5083e)) (q (w 0x1cb459c831717e6 0x5044e884b897e7 0x10ec2458757027a 0x28b45f986d28eaf) (w 0x1a543ab859d129a 0x187464188d30b66 0x33aa4e8c2ff0c4a 0x63c210865d048e)))) (q (q (q (w 0x1cb4393869b15ae 0x2cf20c7ca2d0da6 0x2194428857f0842 0x28b40c78827108a) (w 0x91c58488ae831f 0x2744152818e97e7 0x17dc1408303129a 0x234c2d986950eae)) (q (w 0xbfc312861d1906 0x1a7c45a87f0831f 0x215c21082470bca 0x28b40c7882d1096) (w 0x17dc1408303129a 0x234c2d986950eae 0xbfc312861d1906 0x1ccc1908a50831f))) (q (q (w 0x27465ac883285ff 0x247e123828b123d 0x1f9455b8b599262 0xc143f2828b1082) (w 0x33ce4bc861e99d7 0x27dc39684db1131 0xa0c1208c411412 0x197c28888029133)) (q (w 0xa2c3ef4a098d36 0x251c4ce4cfd8506 0x26f267fc7eb13c2 0x28d441749bd885a) (w 0x28d6426881d10ee 0x187464185b30ead 0x2ffc44e47578c32 0xf044488013068a))))) (q (q (q (q (w 0x12e426084c319ba 0x2ffe6418cc711f2 0x2b0251bca371081 0x29f408981eb1552) (w 0x1b2c356868d0d4a 0x1ea40588caf0cbe 0x2cb416a8a990fce 0x2c65888953146e)) (q (w 0x208c40589f90fc1 0x2ce451680b11042 0x4a409e8bff083e 0x8a41818497062e) (w 0x17dc140888f0c3a 0x33a466384530c42 0x24c45244129831e 0x203c3f28953959e))) (q (q (w 0x119440e49f99082 0x170c11381bb0502 0x17541fe82d3040a 0x227c44882390c1a) (w 0x6dc1ce42278986 0x123c4b383ff07ee 0x17d41ad84b50686 0x165c220811b0bee)) (q (w 0x182c47c860f1122 0x89c00041b78c4e 0x20bc6748627036e 0x63c6748b390252) (w 0x17741fe81e88253 0x227c11c8891036f 0x23e415384c10986 0x4a421d890d0bee)))) (q (q (q (w 0x4a60c78ce90c4e 0x22443068201036d 0x89e26084c3113e 0x6840eb8523179d) (w 0x17d41538399037a 0x16a42ee82050bee 0x33a411382010baa 0xb642c6860d113e)) (q (w 0x4a60c781290c4e 0x2a5c1238b09123d 0x63e42c882f0fe6 0x31020ebca2d0dc1) (w 0x245c4b14227963e 0x11962a3886486b7 0x14022e1c54710d5 0x259e26e88f98296))) (q (q (w 0x2a6603f80810651 0x2aba01ec2090079 0x9443844337866e 0x25d61e489748e13) (w 0x3252554c40517c1 0xab461e4aaf8792 0x25ee291897a9623 0x2d2a58fc43516a9)) (q (w 0x2ff41884b2d8866 0x2f3e5fa88b696ab 0x262a5f0c3131171 0x164531498b8b7a) (w 0xd8614b836094c7 0x2c025fac4e91919 0x1745b14b0184a2 0x2f4628f8bd096c7)))))))))) (q (q (q (q (q (w 0x2a22086cb6f0219 0x41c5a14a89852a 0x45614d81149687 0x98a29bc29b0a6d) (w 0x3545e04263852a 0x2d4206bc27b01ae 0x8842bd8bd707b6 0x13bc3d985450f76)) (q (w 0x146c3cb89450c32 0x12925b7c5b51982 0x3c0864bc18846 0x14de00d8536821b) (w 0x1fba5fec0b70895 0x108432e868d1326 0x215442482d50482 0x219c28481291056))) (q (q (w 0x14cc2394bff8252 0xd944e445339676 0x9744b8442b8856 0x33e24b8cceb0482) (w 0x25c4411882109a6 0x97418289f892e3 0x2a242d98a0293f3 0x9043f889cb05aa)) (q (w 0x238c18280b09407 0x90412e8caf0d5a 0x18942fb8281092e 0xc0c54440b18842) (w 0x1ab65cc87e71172 0x1ab2544c48f0d29 0x280c12082d50162 0x27e431284eb09d2)))) (q (q (q (w 0x2c60c78bff12e2 0x1f8441086cd1045 0x2c65ff84d30162 0x11ac13081770da1) (w 0x2c38a418f8506 0x34005870a8d5b 0x16cc30d46d18012 0x34356470b8c4a)) (q (w 0x27543f946ad8012 0x27e64ce87f292e3 0x280e383807b1395 0xb642c68c110c35) (w 0x18942838a2d0b4a 0x176c1f085d49823 0x209c67f886887c3 0x32362848851108a))) (q (q (w 0x14246468c1110d5 0x22e2058cbff0162 0xc145074c119992 0x1d942698283191b) (w 0x219c120879d0fa2 0x212442a882b17fe 0x2c443385090162 0x33ac674884a8163)) (q (w 0x89a5ffc0b1101e 0x32565a0881b1672 0x2b5c21082471411 0x2826369872d0d36) (w 0x1f543d082471919 0x282650488570ed2 0x33c434d842115ad 0x283a646c9950e5a))))) (q (q (q (q (w 0x1da43ea87a1048e 0x17542be8c8d10ae 0x186c18183170436 0x17dc1408a090b4a) (w 0x134c64a89cf0c4a 0x1e86312812909d6 0x20445a089e70fbd 0x4a426987a119d2)) (q (w 0x216421089e68f43 0x4a43d084d30fe6 0x282652887e68f43 0x18ac0a886610171) (w 0x93c1268adf0a02 0x69c4e38aed065a 0x19bc32f86f31242 0x19f439687310d9e))) (q (q (w 0x278c460432d8842 0x230647989150dc2 0x278e4ea89eb123d 0x1e8605887a117fd) (w 0x4a426989df0fc1 0x1e863d088231792 0x134c674832d10d1 0x209c42888450252)) (q (w 0x1e8605887a1102a 0xfbc29b49eb8a12 0xa2411883850d3a 0xc144e3846f09fa) (w 0x19bc37983211002 0x1cc439989cf0d9e 0x19f43128ce10e5a 0x134c674886910d6)))) (q (q (w 0x214442288270252 0x1e842ef89eb102a 0x53c05c41298162 0x1054282823182a2) (w 0x18bc31a86c30cca 0x93c126834f069a 0x1bcc0d38a7d138e 0x1cb439886cf14e6)) (w 0x1d94196867d09b6 0x20ac42a84210f3a 0xe1605881291092 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139650057699387),(1,139101912670389),(2,562984042308763680),(3,12988021089598224007200),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,963876983758012502),(11,229254751756307),(12,30789882757125),(16,3121273),(17,1441184869865873447),(18,11363464596172608692259),(19,119989023854011543407607812),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,15906611389),(31,145140367032329),(32,1376393),(33,1638537),(37,15089778950057228369924),(38,3121473),(39,96725281459813916304801824),(40,170428262187030),(41,140204712640607),(42,1387139475112869933),(43,4611956265194912890900),(47,13691617436),(51,14942214005766452543494),(52,1148538315932745878),(53,8781713157805590405283),(54,2515206976177037316018260806860804),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,562996686222671897),(66,1139540462862295221),(67,1319070),(68,11476992165),(69,125731753619659495567573017),(75,1540282755445907475),(80,106663500800151),(82,128658296758419),(83,8707827083075684679856),(88,69521315265632343302275125),(92,10182836931263069331474),(93,10182981046451145187346),(94,10182981059645553156114),(99,98966516703378),(100,64080005230596461146898578),(101,9187455940339495567509),(107,51509674140279809521464314950339133444),(108,10256777031044749778962),(110,10604437650),(111,14362534034),(112,14362591383),(115,16926806320162710613032968),(120,15121652085187000624538223610226065412),(134,76472601789873624123146395),(137,102770500975310554949681181),(138,7139640935277920558654862619885572),(144,1135011022027194517),(148,75264118759690552886116472),(154,1585314902892421152),(155,124825059142337090847719446),(157,102265051635863),(166,1261037034668236822),(169,97318457409704),(170,1319068),(172,176480005750844),(174,72241841117653475872006294),(177,806241101665296520),(188,981897980142665818),(195,94569275629730),(196,98967590576290),(197,98967590600869),(199,419241834279339531269379410358770293850116),(201,255039224581416696507137130500),(207,95668787273890),(208,126455515504802),(211,186922815889476),(219,1153051260670771376),(220,74960780324481193945120932),(231,1342104578082299938),(233,9408902456311715061933),(235,1878129702909657138),(238,1058459173606678686),(241,71939794188730202729169068),(244,114912791199944),(245,96725429042773705840017453),(247,1441211807900737568),(248,1441182670104338464),(250,423385099720368153),(257,1153052360450621608),(263,1121518367436087446),(265,4612172441275964235802),(266,1148547112294277310),(275,6862999512078933966898),(279,1274563230001889352),(280,1243022086671343634),(281,1369121227842879528),(285,116561655931074),(305,56498437496288963642952000015119204356),(306,11363757330148387864596),(315,66524614721561),(318,571996610354788228586875986083),(323,1396182409099517974),(327,98967321780281),(333,23623090193),(343,140754200207561),(347,6369374840931826283952350211309586),(348,68727597367349),(351,8191345281054270775475),(352,71335294344902343942168731),(364,140754468823260),(371,175925820301344),(372,8338910223697456808099),(377,76473229046740420121813170),(378,140754468380845),(379,1153060608600146101),(381,138551150198964),(382,9298158932677642305733),(383,209465354182681),(388,1058466322714157219),(391,14462598669197799194630),(392,1058467972988494019),(396,17047216314),(397,1121514519010992287),(400,3547457),(406,37782547848181808215056436),(409,30830375736082308503060484),(411,119860593516741),(416,1035952722691031239),(417,70730351792736862132076698),(421,186922681606211),(427,112163609419970),(428,563006583773503538),(429,25569468469),(431,28186746933),(432,66524614664221),(436,569483248557709473859642834972),(446,963883583378350274),(447,1035950524204638402),(448,121510263562434),(450,569518614656060156332573917282),(475,9408830389920308936850),(487,170430141210655),(489,15827792847988184399940),(494,7969948313477736579208),(496,1153052360316616880),(505,8523413693230766112934),(510,140753327743152),(520,1071983720075223209),(521,140754468700347),(522,1513254010252525640),(526,12080996517),(530,1139541013624758459),(531,1062978719441445059),(533,3800470683630535467058),(546,124259244089522),(552,1751954682080706564),(553,140204713124055),(562,128658296479850),(565,169328817643556),(585,74961518347386873374638276),(597,8191340772507713486999),(612,138553297944788),(614,126458468302938),(623,1540287703517159503),(632,139652943790294),(634,129206710608035),(646,1058470171944542364),(651,1896074272699867186),(659,1878069769795158066),(661,8634112169872106864802),(665,6937351638406720923021944453242902),(666,1765455589385273416),(671,1058452575932792953),(694,3449189),(709,25502392365),(717,138554371817629),(737,17047535737),(739,186923084324937),(748,633897239908303433150707925162),(754,237501088940082),(772,9408897926320587399322),(777,1040455772025454754),(788,139650795888798),(789,14351864145614343290884),(790,16980582616),(791,14499438098204019703812),(792,14499483139698522718212),(793,14647012050793696116740),(794,14794586003383372529668),(795,14794631044877875544068),(796,1040453574143418569),(797,18790940677),(798,3481897),(799,3383639),(800,38884422113922013366774196199052525724),(801,23019110432),(803,139104127639708),(804,3252489),(805,14315015698961427202052),(806,1582216129875072045039775274549252),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,233103042428978),(811,14351918195407746891782),(812,140204713017564),(813,14610172612439680614406),(814,227055728476210),(815,231453774987314),(817,3252501),(822,3449113),(823,3449175),(824,3547417),(825,3186971),(826,3219739),(829,235302065684530),(830,25502392379),(832,3514711),(836,3285297),(839,3416373),(840,3449141),(842,17114800344),(843,8781690577125961613337),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(851,3547451),(852,169333179719716),(853,106663500726277),(854,954876382378442836),(858,25233924121),(859,3383643),(860,15121510078609214046209153087049875460),(861,3187019),(863,3514715),(864,200569863221943473470368251910),(867,1338767789881998520019520950681604),(870,423386199433322521),(871,3449173),(872,927851486079336520),(873,208922914275453),(875,128656686538949),(877,25502392373),(878,3416411),(880,229254751731762),(881,3252585),(883,106663500726289),(885,139654017310878),(889,3514721),(890,873800593164091450),(891,93091900062088041737895956),(892,1017928977594400948),(893,188022595969046),(894,3383659),(895,3416427),(897,3481963),(898,1035941175671111782),(899,113261375897624),(900,106665178718260),(901,140204444205231),(902,1053948976305422442),(903,139650997174418),(904,1116999371088609400),(905,1135013769598091388),(906,954869784503271508),(909,8120942617),(910,1040453574143271070),(913,8389599285),(914,1540278906820091974),(916,563016481123041336),(917,1441184869328953369),(922,1071985919098699949),(923,1058466322244468931),(924,27985420341),(925,11364329358777843515516),(926,21542969397),(927,1071983718196175017),(928,777501304935034428973220593690),(929,1531292598487392281),(930,9150400309960302149780),(932,130857722060849),(934,959367887847751827),(935,186923084324884),(937,186922681647171),(938,123876739791962463359845468934518691905540),(939,633902378322629632040380342487),(941,71939757254721205549359317),(942,7969961830873486770324),(943,1540287703517159497),(945,67103463621898386485444780),(947,230905831325749),(949,8781690634857503539346),(951,1441256888145977369),(952,124259109609619),(953,1153061708111864030),(955,972894631594852509),(957,71939757218683061540380835),(959,119852807938071),(961,1062978720179380399),(963,1396149973305073702),(965,1376313),(967,130857387475139),(969,129206912049330),(970,2089303612203088261587729672962052),(971,1153061708111863998),(973,139652943757487),(975,208915598762043),(977,128657827389637),(979,139653681225837),(981,113261375971486),(983,186924292284498),(985,113262516822174),(987,986391685037899923),(989,8781690634858308944030),(991,8781690634857973399710),(993,1269911),(995,995415378645057725),(996,14647124667723489001476),(997,102266259726501),(999,11363464597822077575204),(1001,102266125508775),(1003,76473229060259466683310252),(1005,1148547113099509926),(1006,15436415097),(1020,13423149177),(1025,11438035294467839049787),(1084,208924122234904),(1085,1148547663123751107),(1086,37782916629923850497703956),(1087,14462598659850004201478),(1088,1582191371073917402547305542893572),(1089,68312389428000567644946627),(1090,9187519002281500098761),(1091,208915598770229),(1092,9408897944465281007823),(1093,8781708649255677542556),(1094,1148557009912447166),(1095,1148557009912447198),(1096,16980484252),(1097,3383607),(1098,25692219556204164505796614),(1099,1541626551262151142884897198227460),(1100,2074214327538807765610749704959767449004195844),(1101,1062978719374139562),(1102,140204713017532),(1103,139103053766828),(1104,15772475590),(1105,140754468643004),(1106,64079857656643871806087314),(1107,170428262187046),(1108,140754603040958),(1109,129208120131762),(1110,77078356169948671977439352),(1111,170431215001641),(1112,8781708649257825427661),(1113,76169705891854106778853461),(1114,11437373172956122202137),(1115,999920078253678739),(1116,140204712640687),(1117,140204713033950),(1118,14967029911),(1119,1148548761293119647),(1120,126037305911864475186274386),(1121,15906726044),(1122,23624032350),(1123,140754602934479),(1124,140204712902863),(1125,140204712902846),(1126,112712626946228),(1127,1153060608599883932),(1128,589329282504779927391449628818),(1129,140204444598494),(1130,131404995747998),(1131,563010433741979690),(1132,1630371791967707210),(1133,129208120066218),(1134,1071985917487964323),(1135,8191322758108935340178),(1136,7969961829224152318098),(1137,1441184320110108703),(1138,1396182409099395094),(1139,1040449725718405270),(1140,12618036868861838114895),(1141,1558297154224300058),(1142,1387210943570026501),(1143,127008761045161),(1144,136903694655657),(1145,3416405),(1146,999917878962200774),(1147,25692699203085725853958164),(1148,23623090207),(1149,3514709),(1150,139103053717676),(1151,27918278712),(1152,4462657538735940263678972145344562),(1153,544982289659396116),(1154,3547445),(1155,8670969634171383210138),(1156,986406529182982294),(1157,170978017976361),(1158,140754200223945),(1159,140204444410057),(1160,140754200223957),(1161,27985420348),(1162,3416445),(1163,3121529),(1164,140754603008190),(1165,1058466323385409690),(1166,1153061708312830127),(1167,170430141259801),(1168,186922815889413),(1169,1139515171880214682),(1170,136903493492920),(1171,855787295844245658),(1172,1153061706299465897),(1173,140754602647727),(1174,562984042241654809),(1175,3449209),(1176,2629943),(1177,1121514519010910377),(1178,3514649),(1179,3088665),(1180,11843079942089057124372),(1181,1071985919098699932),(1182,544989436484976690),(1183,126045163792461872479911940),(1184,1071983720075550921),(1185,1153061707843354831),(1186,1153061707843297487),(1187,3121493),(1188,20737663036),(1189,8080529691030267969683),(1190,140204444573918),(1191,1860017435785347094),(1192,71939794188723605458084010),(1193,391847256401551385),(1194,1396207697866981426),(1195,93700532710768609482702898),(1196,140203236540582),(1197,1071983720074371111),(1198,1058472920119468213),(1199,127008761372879),(1200,3080313),(1201,25233924149),(1202,1071983720075485385),(1203,23623032863),(1204,8191322758109673889942),(1205,9187316319955020734522),(1206,15436677288),(1207,1144051209113092180),(1208,1540370716846383186),(1209,1540282755446358047),(1210,1486237360290619461),(1211,17047289897),(1212,13893099706),(1213,1071985916481134748),(1214,230905831211037),(1215,1153048512159940783),(1216,127006881947811),(1217,9445872496305608679618),(1218,1071983720075223203),(1219,15503581347),(1220,138555109474428),(1221,9408897930169482076306),(1222,67103500542409780936302778),(1223,57491281268285435705404506314727538692),(1224,27985420396),(1225,11363577188362316300313),(1226,208915598770235),(1227,25502392427),(1228,12618036868861838114889),(1229,1531270608053510169),(1230,1531271707766464537),(1231,1873545279245434902),(1232,206716306628633),(1233,140754603008222),(1234,1387175209643450404),(1235,131405465313438),(1236,10330568525233403404308),(1237,193520355377177),(1238,14020561422897990426726),(1239,1396149973103845398),(1240,767592345413739751439644164146),(1241,124259512377522),(1242,25502392349),(1243,70730351788226115544768659),(1244,1878054926790713394),(1245,1261055728177848340),(1246,14351958748145626693636),(1247,138553901514876),(1248,208915598762044),(1249,2547993),(1250,16980582584),(1251,186922815889428),(1252,3615985224646304251954),(1253,1135020367473262716),(1254,1261054628464893974),(1255,140754199945385),(1256,117661167321174),(1257,1387177408465379348),(1258,1540282755446358041),(1259,4464503924089967542294),(1260,23623090201),(1261,27918057497),(1262,75262569062031781549850772),(1263,51682885648409),(1264,208915598368821),(1265,423386199232045081),(1266,1071983720075174051),(1267,3615985224646304161817),(1268,126458065264724),(1270,1071986469458731210),(1271,93090424309049696622772249),(1272,136903627710648),(1273,9187518998432739565704),(1274,124258908020883),(1275,68723637919766),(1276,1531363517121863733),(1277,139104127262869),(1278,2892119),(1279,107214464581781),(1280,959370086870974611),(1281,76169927477993208627503154),(1282,11438116350465844150334),(1283,1153061708111732943),(1284,1441269536892043323),(1285,68725785460768),(1286,4611956265194912890921),(1288,981901272838471763),(1289,17047027833),(1290,140204712976606),(1291,8338874179505127440530),(1292,954873080286339156),(1293,71032730776550515221758147),(1294,186922681573396),(1295,66801195160903945496641682),(1296,837767947586076827),(1297,11275280441),(1298,71032767728592055201939643),(1299,126458467663945),(1300,71032767724088454567911571),(1301,208919893876844),(1302,15705358435),(1303,13909097250749998612488),(1304,9408956492909703970936),(1305,1148548761561784510),(1306,1144052858045808820),(1307,117661971939351),(1308,579413369298807706251911594146),(1309,1540282755446259737),(1310,8670825501939333480623),(1311,3121495),(1312,3468379737511440990233),(1313,1540282755714834502),(1314,1067481766225600674),(1315,927837192025522216),(1316,1396163717401845785),(1317,1004406083547447455),(1318,3448953),(1319,623959260116193408752365772850),(1320,175930249535513),(1321,140752455327920),(1322,1135019818724262044),(1323,1135028616360861876),(1324,1441185969645985817),(1325,74962034766120902852583484),(1326,8781713147908308115632),(1327,126458199482454),(1328,1441254147420561460),(1329,129206173687981),(1330,1396149973305196582),(1331,139652608213087),(1332,1540282755714834454),(1333,102265856663610),(1334,1878059874593038386),(1335,17047683240),(1336,136351522816052),(1338,981902380738797652),(1339,981902378591313972),(1340,117659019452502),(1341,136354877866025),(1342,186922681647181),(1343,136353804517462),(1344,136353670299732),(1345,563016481055932472),(1346,1540282755446382614),(1347,1071986469458256035),(1348,1148554808540168392),(1349,3800452665383399768117),(1350,128657222557782),(1351,3088699),(1352,544982287914541075),(1353,136355146301539),(1354,26297272793357482698620948),(1355,139652339761235),(1356,175925887434769),(1357,3791242392715865111832347824879312316426928132),(1358,563001634427674656),(1359,25569247257),(1360,128654940856372),(1361,186922681409555),(1362,927840490963058740),(1363,1148544913472209071),(1364,1004422027338637506),(1365,129208120262822),(1366,16643334161),(1367,1486240109874995269),(1368,229256563482677),(1369,77078171621434346637320360),(1370,927837192025522297),(1371,11806479191216354689049),(1372,589330491430671611160809824443),(1373,66498779238544706291056787),(1374,1032513932521261816584677580850),(1375,1135043460975624316),(1376,1414164371814653978),(1377,2629947),(1378,12080865429),(1379,1153051261945897136),(1380,1022439721631121555),(1381,138549740404857),(1382,129206710583459),(1383,1441185969578876953),(1384,25569468472),(1385,14647093112288856678418),(1386,1540282755446382662),(1387,93700237486280253547135032),(1388,139652272644191),(1389,3121463),(1390,990910129817329860),(1391,23623090205),(1392,186923084324932),(1393,10182981049200192692242),(1394,13624737989),(1395,103915929641106),(1396,138553297895597),(1397,1878059875398467634),(1398,188022327492615),(1399,187473309876274),(1400,68726724976666),(1401,1715923141182242890),(1402,2810137),(1403,170428463489062),(1404,990910129817362633),(1405,130305551278274),(1406,1396146674166259734),(1407,67103463608383188885553298),(1408,71637488735172821102379162),(1409,855786745484386458),(1410,17047535784),(1411,17046364183),(1412,170980635459634),(1413,1896069325300359218),(1414,631424382107334184978596978808),(1415,1531273906789720089),(1416,17046167611),(1417,8634067138824910708890),(1418,105015844126871),(1419,855787295844220955),(1420,990912328840544404),(1421,563009333626552370),(1422,995399983804268701),(1423,986405430141468826),(1424,856739739813442738857416294421),(1425,4612172461069052846130),(1426,131407411396755),(1427,936859236700815528),(1428,1144013269787910194),(1429,112162871140533),(1430,999917329072120009),(1431,1139515171880214698),(1432,124808261599429),(1433,130307363242181),(1434,990912328102273171),(1435,1053963822665654466),(1436,12483723315),(1437,1396146674367512598),(1438,563009333626552379),(1439,8523224523902394065032),(1441,5111716931694100839933007115747475),(1442,109963243364404),(1443,126455917781044),(1444,136351521906740),(1445,8191322759759008489673),(1446,8080592741425252499626),(1447,1071983720075485387),(1448,119860459299015),(1449,927843789497942074),(1450,8670969634170376544442),(1451,10604437653),(1452,176477455212569),(1453,77077839544019371282784442),(1454,9335124487216131555484),(1455,1067477920552427668),(1456,8744603467186022228116),(1457,9445872475962764271764),(1458,103915929772194),(1459,121510733455532),(1460,1139541563380678826),(1461,1071983718733037726),(1462,4464553466435654320178),(1463,1153061708111864023),(1464,117112149319766),(1465,140204712886459),(1466,1711506411228061782),(1467,1139532216055341243),(1468,1153061709319676091),(1469,140204712829115),(1470,145655974592827369775372087065332959723524),(1471,139101912670395),(1472,7859263338287885222045),(1473,539799590273130441112164728978),(1474,9335002860335821774996),(1475,1153060608734363829),(1476,140754468700341),(1477,140754468642997),(1478,140204444393673),(1479,1121518367436087494),(1480,8781708641010212880551),(1481,71032583247640519694049452),(1482,8670969634171584471212),(1483,1062978718635778217),(1484,963883581633183830),(1485,8523364145386782736542),(1486,139652406861986),(1487,139651802579102),(1488,1153051260939133103),(1489,8781690634858913095846),(1490,8818584123005728243870),(1491,11806479191216153337888),(1492,1040449724778561682),(1493,2883601),(1494,7969952822025031942290),(1495,140204712829109),(1496,9408879927317589729454),(1497,1071983719337238694),(1498,1148547113099649225),(1499,1022418282630906004),(1500,1148547113099706558),(1501,1531343734435389508),(1502,71939757254719004244091050),(1503,8781708649257690824860),(1504,1558295504554115098),(1505,1531363525645729860),(1506,127007687327907),(1507,9187325324955051434148),(1508,963886880972759098),(1509,1053968770869780564),(1510,11806952137355070062654),(1511,8117553783566612283539),(1512,1071983719001669795),(1513,102265185853589),(1514,990912328102305951),(1515,1062978719843868847),(1516,126458065649748),(1517,1148531167496462499),(1518,8523323606392395554974),(1519,1135033563357347961),(1520,140204712616111),(1521,563016481123008565),(1522,17047535689),(1523,17047535816),(1524,120410684645538),(1525,120410684907682),(1526,9408830389920309264546),(1527,963883583378350277),(1528,1053953926456688786),(1529,463924643192332329),(1530,9408897947763815891151),(1531,579423041886100376784526074018),(1532,8707921659766834151599),(1533,918837140468826260),(1534,1531270608053510173),(1536,1071985367463542883),(1537,117660226895895),(1538,995395035397914781),(1539,1035926878462722105),(1540,1144030865665015890),(1541,139650460450984),(1542,8670987643621016510623),(1543,14020642490993509113976),(1544,633902378470239620574169751727),(1545,562997786338304025),(1546,8707921672961711890605),(1547,8707723493685574607012),(1548,10331230641245011771412),(1549,8191340772507579359426),(1550,136352864993400),(1551,8117553796212875280533),(1552,589330793994154389098380648603),(1553,1062978719373877406),(1554,131407344656581),(1555,6936804533563976687785),(1556,631420150387336677060953809086),(1557,9408879933363896836265),(1558,138553901154425),(1559,1035941175671111801),(1560,1062978719843958959),(1561,106663500767381),(1562,77077728922105571733528732),(1563,12618626906384996483154),(1564,12618608891986218565714),(1565,139650057314361),(1566,17047175231),(1567,102266662002749),(1568,208919693000829),(1569,1531363519672000565),(1570,126456320819258),(1571,136355146694762),(1572,1058450378587398298),(1573,8080529691030267969695),(1574,67103500542408131735937196),(1575,71938096822548198619160739),(1576,67103500542409780936261790),(1577,140204444180655),(1578,136354877866057),(1579,136354878521464),(1580,12618036868861838139465),(1581,1053944575775580218),(1582,138554169589859),(1583,128656283598954),(1584,138551888248956),(1585,124258908332213),(1586,855786745148760218),(1587,138550948364351),(1588,1116991672023973949),(1589,1711496516697301094),(1590,67103463590368790980288686),(1591,1135011022027137180),(1592,1891650397665050677),(1593,4746633558828370686730265003573395),(1594,986399931912011934),(1595,67405768890801585246396594),(1596,1117005968963780728),(1597,121509726486677),(1598,65289853518029062610894999),(1599,986405429537317021),(1600,4827755765672994872631162500858019),(1601,140754602909903),(1602,23019364405),(1603,76170407160909068781322395),(1604,579422437386238531228627591315),(1605,999919528095088794),(1607,8117553797861740028051),(1608,27985420395),(1609,8117553797861740019867),(1611,8670956115124821647541),(1612,626469599672591162497771987125),(1613,1058466323251175625),(1614,9298158932676165722259),(1615,1058448728917385385),(1616,8191340772507713495197),(1617,1711494314721255526),(1618,1071985918628880557),(1619,963872586918969395),(1620,11806461176817845182512),(1621,140754468692181),(1622,7010609527555859275949),(1623,1860040527677186101),(1624,6936818042713390014618),(1625,846779545692692634),(1626,8080606256072827879579),(1627,15436439719),(1628,70730278001253668527440021),(1629,77076843347766401886961748),(1630,14020399296612423319677),(1631,1711506411228708950),(1633,114857250950246710709076126),(1634,10331311706039512399892),(1635,140204713009374),(1637,67405768890801585246396563),(1638,8191349784655307579546),(1639,631425590553520425547173478559),(1640,11438098344859400626217),(1641,124830888998110492875522146),(1642,8781708649257691111597),(1643,9335124487215796412627),(1644,10331140553856080347156),(1645,93700385060188855644651570),(1647,10331131546665012903958),(1649,139652205445189),(1650,64685279783621224284979347),(1651,126456656355490),(1652,139104932815029),(1653,963886876879126587),(1654,441399498229973042),(1655,17047290024),(1657,1148548761763045562),(1658,441399498230014002),(1659,463917496366866482),(1661,6862999512078061314073),(1662,1474617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd444f8b870cb1 0x270c4d443ef8c46 0x14de0a8828b123e 0x20641c283ef10e5) (w 0x219c28481290162 0x2c609488750252 0x1c34210857f1635 0x1ab40068b99047e)) (q (w 0x2f6c18a8a2d0012 0x1894629861d129a 0xe1611f8a028253 0x177e1de81e100dd) (w 0x177c1e0801303c9 0x134416781231686 0x12e41ec8a5715d2 0x177e03a81050966))) (q (q (w 0x1e9c34ec23f1635 0x1fca361ca9710ee 0x328428647a1816a 0x4a44e5450d8776) (w 0x314c30e8315154a 0xe1435641298c4a 0x320c09484eb154a 0x17bc0588c530c4a)) (q (w 0x1cb43678c428253 0x97a1c2c84d0db6 0x1a445e18801912a 0x2a543ec87a50d9e) (w 0x26ca4f5c84d10b2 0x4a41c249b38a42 0x4a440e812910ee 0x2c0c09080a88253)))) (q (q (q (w 0x1ca1c2c2591496 0xeec2d389b311ba 0x2dfc448860c9407 0x189c20984c10986) (w 0x17bc0588129141f 0x29ce1898cba8253 0x262c29083bd0af5 0x31b24c5c5bd03be)) (q (w 0x13ac6678a95877a 0x4146248b4180ea 0x9640838608970f 0xc545c3498b9316) (w 0x273457a8a849787 0x1ab4275861c97ff 0x314c3128c8314e6 0x310e18a861c8d5b))) (q (q (w 0x320c5528c8d89d6 0x1c1a64acc530c4a 0x314c3128c83191a 0x32ee36d88769943) (w 0xb32660cb0303c9 0x10844ef4cc9895a 0x33862758cce99bb 0xaec1da8c7b04e1)) (q (w 0x9445c98c9d0972 0x2caa5c9c1070886 0x8143db4c7b876a 0x2e1a044c089030e) (w 0x61e4c5800b17b6 0x1fca4d9c9b30e1d 0x77c5de4b8782a2 0x9444d94cf18b52))))) (q (q (q (q (w 0x33e62f780b10252 0x110c05488bd1685 0x292c5c94cff820e 0x1dc67f826d0f6e) (w 0x180443b4b9384a2 0x271c367872d1a03 0x33e422185ec9a07 0x4a42f780b104a2)) (q (w 0x1b2c31f897099f3 0xb4c681884c9a0b 0x33fc5e38d078156 0xa9464f80771726) (w 0x4a41288ce91366 0x21a25c9c5ef0162 0x2a1436c88c11166 0x2a41ce80cd0842))) (q (q (w 0x179c283826d036a 0x2edc0558d02836b 0xb4c2eb884d036a 0xf420b84d306fe) (w 0x325c64e82cb0702 0x2c9418e8009179e 0x41c15285211726 0x9446748cf91366)) (q (w 0x6d62f780b10252 0x77c25c83b51699 0x26cc08381b50f36 0x17bc0588251193e) (w 0x6d667c85e70252 0x179c5148c7b0971 0x341c564426d820e 0xe0613682511496)))) (q (q (q (w 0xf420bc1530bad 0x2f3c58182cb07f6 0x9b4083831d0012 0x6d44d98381164a) (w 0x4a41288ce919f2 0x9b43cd85ef0162 0x2c41288cf91366 0x2caa0dac1290bde)) (q (w 0x2c08282cf0612 0x7846788bbd0b4e 0x3282136c2510a46 0x253421084d313be) (w 0x4a413681b50d5a 0x18ca0dac5ef0162 0x1e9c43b43098496 0xeb455788e88703))) (q (q (w 0x167c2d0865a875b 0x18cc35e83ad11b2 0x1f6443889670492 0x69c4e3834d0126) (w 0x1b3c381892114fa 0x1bbc396872f15da 0x2c8c46085fd0db2 0x1084516838110ee)) (q (w 0x33a40da82a5092e 0x273a0dac86b0252 0x6d442643ad8c4a 0x2c14094c129075a) (w 0x1c142a58a46836b 0x314c3128c83191a 0x4a42f780b1036a 0x92c12480268253)))))) (q (q (q (q (q (w 0x9e367865f0892 0x2e620dac12910b1 0x314c3128c83191a 0x61c5a08b988d5b) (w 0x4a435681b49167 0x266a094c5ef0162 0x332460a41b595de 0xc06104830091d3)) (q (w 0x39a0c5c2070315 0xa0c4d740e7816a 0xa0c14487f4935f 0x26ce11f8b288feb) (w 0x28a625c8b370965 0x11fc1b7836b0f86 0xb32557c43b08fa 0xa2c3f24aed83ca))) (q (q (w 0x26ce4d9881c95df 0x205a566c2571599 0x26cc43b4b258afe 0x122c478890d0c4e) (w 0x26ce0948be7109a 0x17742e9821d02a5 0x2cde65882ce9653 0x31024d9c9b31609)) (q (w 0x15244344b41922a 0x2e4e6518868969b 0x12124f7c28513dd 0x193201ac039006a) (w 0x19363b087990f9a 0x139431287570be9 0x2a52094c1291366 0x1ba3abc07500ee)))) (q (q (q (w 0x1d5c0828c9d1892 0x8fc14180568ec3 0x1f3611f89928f33 0xb2254ac2070311) (w 0x2ede0a981f70402 0xaf401e83db0969 0x9644a542bd9656 0x2ef60fe87b69297)) (q (w 0xb241688201190d 0xe6a5e3c2571902 0xd8c5454bcf87fe 0x30562a487049517) (w 0x101e29e84070a81 0x14ea201c403169d 0x18425a7c541134e 0x17b43eb82bf0b2a))) (q (q (w 0x184416084b4857f 0x17ac1798593076a 0x76447442bf857e 0x2dfc44f84c30c8e) (w 0x312c5b542c18982 0xbce29e819d02ce 0x2c01c8ba511a1 0x32743b08783001a)) (q (w 0x87c111853c896b 0x147428f80348447 0x3400580348b27 0xdc01c85408b2b) (w 0x220e1bb888291a3 0x4146318a570599 0x16bc4d3844103ca 0x4a42a0853b006e))))) (q (q (q (q (w 0x241a474ca0f15d2 0x1eec3b580ff17d2 0x1d8425a85a31186 0xcf401c44b5993a) (w 0x12c42598105169e 0xf9c1ef85d68ec3 0x3fc29e84d10432 0xcf463684b90b5e)) (q (w 0x2344220876111d2 0x283c64e8129096a 0x37c0aa8146896b 0x16c09283428ec3) (w 0x168c08282cb0ec2 0x95c4c382f30016 0x283c64e8129096a 0x23a628f870e8ed7))) (q (q (w 0x66467749078a3a 0x1efc29d837700e6 0x1dc03c85ad080e 0x327409489070ed6) (w 0x95c5e2476b941e 0x164c4af84b5134f 0x283c64e876b0876 0x2cdc5a144b58252)) (q (w 0x1344468812304b2 0x12e452b83d9077a 0x1dae0948c630966 0x2d3c3d988d50a79) (w 0x1bc221876a91ab 0x23423b5c1050eae 0x177a5a1c4410886 0x62c3c145df98c6)))) (q (q (q (w 0x318c2ef800b17ba 0x26da0c5c2570252 0x75416749b7999a 0xeec2db88dc83ab) (w 0x79409287b68b6f 0x1dac46a44d189a2 0x2fac286476b8252 0x1b0a286ca0f0ed6)) (q (w 0x1b0e40e88710a16 0x964037833d1212 0x143463185df0972 0x4a446a8141020a) (w 0x32d2286ca0f096a 0x100c29d84b906ee 0x4a45a1850d0b5a 0x8fc4f587668a1b))) (q (q (w 0x10ec40e88770fea 0x15f4167818b05a6 0x14f42ba80ff0332 0x168c0f0897b0b6e) (w 0x95c507812904da 0x16c52a418b8a1a 0x16de52b834304db 0x177c21d818b0d85)) (q (w 0x283c12b812911aa 0xc8a3b3c50d096a 0x9c190867f039e 0x142c46b872d0e66) (w 0x21dc3d382890bfe 0x1db43d288711012 0x59c16782d3109a 0x14ec4c085410b3a))))))) (q (q (q (q (q (q (w 0x73e12b8157055a 0x19fe00782a51149 0x32402d8c050685 0x95c00782cf02c2) (w 0x34c460899e8687 0x21c443b87f30a16 0x5c4134884d10b2 0x5c429c85d682e3)) (q (w 0xbac15e841b02a6 0x19fc1a182bb1656 0x1d9c0e7835d06fa 0x4142ef841f0876) (w 0x283c25a830311aa 0x14344c382570026 0xc720b8c18b0252 0x14344c3817100ee))) (q (q (w 0x22da0b8c129096a 0x13420c5c107136e 0x12e457480790762 0x241c08388b70316) (w 0x5c42f3851f0a36 0x14f20b8c129141e 0x16442ba41cf82ce 0x27e442c426983b2)) (q (w 0x29243f942bd909a 0x14ea1a1c859103a 0x14f225ac4050812 0xe210ec21d0432) (w 0x77c2bd894b077a 0x330416844d18b72 0x50c0a283848a1b 0x13e45d48b4e870b)))) (q (q (q (w 0x252a2efc4b50022 0x177c46880090446 0x1b0a111c4b511aa 0x139c5078b4318c6) (w 0x88e09481710446 0x134646a84d116d5 0x21dc2378a3f110d 0x15f442c8a97103a)) (q (w 0xe1446883bd0ae6 0x2efc07f84d109ce 0x168c450826906ba 0x134c5a18c630446) (w 0x4a40b884b5141e 0xe1636c846e8447 0x167443888d710ed 0x312417982d3038a))) (q (q (w 0x4140a28a4b05a2 0x88c12b89870016 0x5c40948a0f096a 0xbce4c3800a8447) (w 0x1d403782590a19 0x177e10f894a89a3 0x295a33fc31d0a19 0x147438746c3913e)) (q (w 0x9b452b8c888ecf 0x2a413585f88ed7 0x177a135c47b08f2 0x1dac13585430f66) (w 0x1e42d7879b166e 0x5c448381070cfe 0x147c28e85e90bce 0x283c09482230a36))))) (q (q (q (q (w 0x177e01e85d684d7 0x9ac082814509a1 0x88c28e851f0a36 0x14ea0b8c12902e2) (w 0x2a9a111c5bf06ee 0xdb43c7426b8626 0x2daa33fc5c100e2 0x314c64187a78b56)) (q (w 0x22960b881290c4a 0x12cc2db8ae915d9 0x3384286844104a2 0xc54275807500ee) (w 0xbb43b048d7820a 0x2f14165843b0b6e 0x188464e88d704ae 0xc540828c8d1772))) (q (q (w 0x5c4452807709d6 0x16e42bd45b78252 0x2f244ea87e0914b 0xdf45a749079046) (w 0x10462dc84109213 0x250a2dcc2550bd9 0xa9c2fb497b89d2 0x26de57382cc933f)) (q (w 0x1fac4288537104d 0x27e610d83e093d7 0x283e5c685b30e16 0x234c30d84eb062d) (w 0x295e5c6896c94ab 0x440098345142d 0x185c09e84b91452 0x24c455b4617862e)))) (q (q (q (w 0x2d4c1828aa7916a 0x13ac38389cb1732 0x17dc14086170c3a 0x295452b83ad1672) (w 0x185e6558a0f086a 0x24c613d8931174d 0x10b437881350325 0x290421589c90cde)) (q (w 0xc3430e84d308ea 0x325411f89310606 0x14442a88a47075a 0x1aac373815106c6) (w 0x1b44069828b0e1a 0x34004800b1396 0x32343568ca10e0a 0x2e346558a0f0c2e))) (q (q (w 0x15ea09acc831222 0x24c2215cae51666 0x5440698475847e 0x1c1c4e58b99154a) (w 0x17dc1f08281046e 0x13ac1818a57075a 0x24442d2894d0c36 0x4d46558c83171a)) (q (w 0x1cdc6478070826b 0x2b9421585768c2f 0xc841328a608857 0x2ce439687330d22) (w 0x206c4a9885684cb 0x2942356c82d0fe2 0x1234478473796b2 0x254e56d891e9263)))))) (q (q (q (q (q (w 0x2454337808b1475 0x307c22f408b8e5a 0x13ec44c4a0f886a 0x29845e687e70eea) (w 0x6c54c8ab7064a 0x265439982650642 0xc145a9426585ae 0x24006803289f7)) (q (w 0x12e42908cb49133 0x13a42dd83bb1572 0xb843cc4a55886a 0x13a4275800c8f33) (w 0x1d8e21a876294af 0x17da09ac6250269 0x4143b04a618c4a 0x115c0544761862a))) (q (q (w 0x41c66780e1116e 0x2ade21a801104b2 0x4d456dc5ab11a5 0x150c28e8aa895db) (w 0x13ac62987a69667 0x2bb609a8aed09d2 0x33ca5acc51d06f9 0xdf429d4ba58b7e)) (q (w 0x12e419e878e974f 0x2ea630f813d1452 0x2fec17581f9059d 0x24745b54bbf84a2) (w 0x2f260a78324923b 0xc5c1128b3311a9 0x25ec30c861b09d6 0x2bb431285ab0d2a)))) (q (q (q (w 0x88c6364135826a 0x16c09d497b8a3a 0x4ee25583c11452 0x4d2255c3050fc1) (w 0xb7431b4135971a 0x2a941708a5a95db 0x10d42494a5b9396 0x7a42ef82cc8927)) (q (w 0x12ec25481d1046a 0x31a443e45df96ce 0x2cce43988190fea 0x2f36436857f10e5) (w 0x2dac30a85df0925 0x13a427585ab123a 0x147c1db4493826a 0x147411143b78806))) (q (q (w 0x175c1048bbc8447 0xffc2a1819f0472 0x1cc08384b907ee 0x24763fc8c1c8bbf) (w 0x177c28f853d0332 0x2ef65b5843516ce 0x2fa625888b7076d 0xc545b58223177a)) (q (w 0x124c13585ab0c3e 0x25ea111c135086a 0x124e1358c1b15ca 0x2cc40388107163d) (w 0x16ac5a78b6b0f1e 0x13a427582f317de 0x10d41118ae50926 0xc4c66580708447))))) (q (q (q (q (w 0x1474441800c85e7 0x13a427587ba8927 0x220e560882c8f77 0x66c29e8b590a85) (w 0x32aa58fc5c112f7 0x26545354b598c46 0x2454369873a977b 0x2c7c48e473b8d1e)) (q (w 0x13ac2748b6b123b 0x215a625c5ab026a 0x147c0374c6d923e 0x9f40374c7b8a3a) (w 0x16ac30f427d98f6 0x2ea603b8ba89903 0x2e94112837d0a85 0x23fa641c61f062e))) (q (q (w 0x321e60e873b051e 0x2e94641851d11a9 0x88c21a8ba90c3e 0x2e9a641c5ab1896) (w 0x312c5dc8b5517ea 0x16d428d8223086a 0x40c51442239906 0x322c00785de974f)) (q (w 0x121438e87c301ba 0x9ac45f8b6b06f6 0x88c2d584e5086a 0x12c4572898c8e3b) (w 0x16ac51984e5086a 0x1112625c71d0446 0x15141bc8a291442 0x1ecc25f84e5086a)))) (q (q (q (w 0x13945d24a219466 0x28040dc8c86974b 0x164c2eb82070412 0x1ecc0f48a210436) (w 0x4d421a8ba516d6 0x312c25d8b6716b2 0x139438e85ab1466 0x10d42d58ba90446)) (q (w 0x2daa0dcc22309ca 0x13941358ab9117e 0x2ee238ec5b50a36 0x7dc2eb4a21931a) (w 0x230c0f485751573 0x288425f8b670976 0x1c745aa85b51836 0x10d45fa84e51772))) (q (q (w 0x6e611181b90a36 0x90416a82971201 0x205416d88688447 0x76c5ed82c88e3b) (w 0x175a510c2570016 0x2e9611c81c3040e 0x151c4d6c9ad10c9 0x20de2a988369753)) (q (w 0x315c0dc8c1b8a8e 0x296a0dcc1b9026a 0x2a3c4b14a5b8016 0x206c41683051106) (w 0x265c2a488389107 0x1c6448a8c2d135a 0x20324d6c28d0be2 0x17c4603854d052e)))))))) (q (q (q (q (q (q (q (w 0x2f7c620872d125e 0x8e40c281c28a9b 0x2a3e2a4883a8387 0x20643a08ac314b1) (w 0x2ae655c85768e83 0x151c4348af1104d 0x10d464984b29587 0xeec46e8a5497bf)) (q (w 0x230c6104a558b76 0x12c425983b501f2 0x9a45ca40f98622 0x312e5e18c78972b) (w 0x26ee3f589bb10a1 0x1c2641c0c71631 0x17b4643c51d0a3e 0x16c1aa8c829913))) (q (q (w 0x324e48a8bbc9917 0xd1a64ac5070bd9 0x26140384c9786da 0x20b4657881a9943) (w 0xf361e684fc9947 0x2b2a658c33d06fd 0x17c438c89150bfa 0x321c4c2428f851e)) (q (w 0x2c6456289b6930b 0x2d9c63282f2936f 0x94463b4cb58952 0x33265958a209983) (w 0x209a4dbc94b136d 0x209a665c8150446 0x54454e471d8e3a 0x71451582c8953b)))) (q (q (q (w 0x19ac48a86ff0abe 0x54414589a89457 0xc540828b029353 0x121c0078ab6999b) (w 0xc4c6564ab78372 0xffc19e8a28999f 0x1f7c4d4881099c3 0x33ce29b87ee99e3)) (q (w 0x331267cc82b10aa 0xa346788cd90dee 0xa0c5a446f79672 0x33c615481ba9693) (w 0x33fe52a8bc30011 0x20b25b0c03d16c1 0x32843dd4c6d98da 0x1d6a3ddc51b0b6a))) (q (q (w 0x13a4291800b0b7a 0xe2c29d4ca189d6 0x22ac3ad809f08be 0x16f40dc84350a36) (w 0x27e27484eb0012 0x82610482071401 0x331460c857f0ac1 0x1c6438f86ff126a)) (q (w 0x2f345994a0192c2 0xaa40dd878b1402 0x71410b821f1802 0xc4c59b89b7047a) (w 0x2ac2d9813516b2 0x10d425b83a51632 0x28062a38cca936f 0xcf40c489b7142d))))) (q (q (q (q (w 0x12dc1e08013068a 0x2c6402c8ae70232 0x6e421a8c831916 0x1c208cc4e909ca) (w 0x67664b8959033a 0x26de2a3872910d1 0x151c432857f10d1 0x107411549b7936e)) (q (w 0x18544944a178376 0x8dc0e08a170732 0x247c3f743998b66 0x175c1c78bac95cf) (w 0xb342f48347007a 0xc4c0e88c77196a 0x12a42d981b9086a 0x4645b38235094e))) (q (q (w 0x676643819c859b 0xa344db85470e39 0x2a743f7419d833a 0x67440c882b10e6) (w 0x4d45ac84d3059a 0x10d40dc8119094e 0x1c1c14e8be28233 0x2c3868aa50afe)) (q (w 0x4645188a571396 0x13ac2748b59026a 0x67653d88048233 0x22c4e0429d8fba) (w 0x1f7443688550fde 0x6340cb878b137e 0xb4c6378bc717ba 0xc4c51080ff03b6)))) (q (q (q (w 0x13ac27484d316b2 0x2c4c09a84e50b66 0x1c6448a8ba883b7 0x2bc2166c88312c2) (w 0x1c764158873179a 0x2d640ed8985059a 0xd4c03885b3026a 0x46458980ed0372)) (q (w 0xb361898c6483b7 0x8d40cb817f0375 0x20ac573885482ff 0x1cec34c871912c2) (w 0x12a416682a902fe 0x139403881db16ce 0x4641a9813516b2 0x1e9c38241198372))) (q (q (w 0x4640bfca310a8e 0x46627584e9026a 0x1c7c49a85471375 0xb364b0828d03b7) (w 0x28ac31f85311475 0x1fbc43389a90cd2 0x21b44398855179a 0x94464a8c89059a)) (q (w 0x3362166c0ab0626 0x24d460c8cc50f3e 0xa3438c871f122a 0xb34298ccf912c2) (w 0x4d42698b59086a 0x46458c80ab09ca 0x1cee1898cc0859b 0x1c6448a871b10f1)))))) (q (q (q (q (q (w 0x254c369479f92c2 0x20ac43988550fde 0x1cec3cfc79f1107 0x4d42698b59059a) (w 0x150a166c11909ca 0x151c51849538b56 0x13a42758705026a 0x1eac005803912a6)) (q (w 0x13ac27482cd14ae 0x1c4664879e859b 0x13942698b59026a 0xd4c08c84eb09d2) (w 0x4660dc82cd06aa 0xe42a389530e09 0x46451887ab0016 0x6e409a82cd06a6))) (q (q (w 0xf0208cc4eb09d2 0x96418982cb04da 0x445ac8107166a 0x2c640558530859b) (w 0xb3409a84e516b2 0x13a408c84eb0012 0x2d6409a879e936f 0x4417984e509a6)) (q (w 0x46400489b7001e 0x2a24dbc4e909d6 0x323c06184a9117a 0x139421a89b704aa) (w 0x324c38c44a98232 0x84a45ec9611596 0x20644158873060a 0x8ac052819b117a)))) (q (q (q (w 0x176c2be81fd0c2a 0x16cc507839314ba 0xb3409a8b590f46 0x3f402f823501da) (w 0x6e425483551626 0x13a427581190012 0x134c5ac879e814b 0x44179821389ca)) (q (w 0x13ac00480a5001e 0x29609a811909d2 0x17c11a820914b9 0x2c4c59a8a0f01fa) (w 0x1cec109420986aa 0x16cc3d180a50412 0x13a427580090952 0x29609a81b90232))) (q (q (w 0xc4c30f411997be 0x31b2104c0a50b66 0x245444988790da6 0x84e4b087190e2e) (w 0x2f34141830504c9 0x1e7c40c882b10e6 0x2d6406e80690426 0x12fc0848ce10f1e)) (q (w 0x10d41048aff0782 0x46425d8075014a 0x42609a85b300f2 0x9960dc8487155d) (w 0x994166c2130e39 0x4240088a2901da 0x29421a80790412 0x2f3a084c13516b2))))) (q (q (q (q (w 0x3452d42098832 0x12a618a861e85e7 0x62c08382090971 0x215460987ee8413) (w 0x32cc01b471d90e6 0x102c0dd84ad18ea 0xe44180820703fa 0x106411c8ba50bae)) (q (w 0xe741b8829c806f 0xdc5d6473b8082 0x10d417984190e76 0xde1548b67097e) (w 0x6e421a8ab70411 0x12a401b420996b2 0x464104810916b2 0xde09a81b9014a))) (q (q (w 0xdc2d8876105e5 0x46425f82650412 0x424052813516b2 0x31a43a087ee806f) (w 0x46667084b88213 0xc3c113846913ed 0x215433a850b09b6 0x21b440c882b10e6)) (q (w 0x4c407b879d0fa2 0x1e7c10980910222 0x2ce413282cd0a62 0x2d6409a80a5092e) (w 0x303c0268ace81ef 0x206441588730fde 0x17c42a38c06844f 0xde01b80f6859b)))) (q (q (q (w 0x30a2179cba70c81 0x2ea45024469886a 0x1c6438b89151126 0x1c7440c464192c2) (w 0x11a418186418c82 0x22dc36b83b71696 0x4d45ac84350962 0xede05281b9006e)) (q (w 0x1efc5b5851f0bbd 0xc4c32081b9086a 0x12a4132861f0606 0x2d6405283b716ce) (w 0x6e401b8353026a 0x62c0828a5a876f 0x30942d985b10972 0x2d6409a8435076e))) (q (q (w 0x6e401b8353014a 0x30bc63c403781ee 0x187c18980f796d6 0x10d42598105026a) (w 0x76e0ed85f0876f 0x1fbc4d48c910cd5 0x11a6436887310aa 0x309c0edc28103b6)) (q (w 0xe7402f8b2b0082 0x10641d88be907fe 0x12c409a8b59076e 0x10d40dc8add18fe) (w 0xdc1288b190156 0x263430f43b1814a 0x25821d8c0a50762 0x31e45cc89a9126e))))))) (q (q (q (q (q (q (w 0x14c409a81050e0e 0x2ac1d885b30b62 0x4d45ac8b1915ba 0x10d40dc80a50966) (w 0x9bc05581da8763 0x2cac5f4818304ea 0xd541288bf7189a 0xec436b8b4b16b2)) (q (w 0xdc0dc80a50962 0x30a20edc135086a 0x1dc03c81db062e 0x10d425883b10dae) (w 0x245c4cb41db814a 0x272c386826f92c2 0xec6664800d18f2 0x245449a85fd1989))) (q (q (w 0x11a21dbc7190e3e 0x175c2be83b712c2 0x10461382390502 0xede05584570746) (w 0x2fec5b081ff0bad 0x333c1d88419076e 0xec42d882511656 0x3334667820904ca)) (q (w 0x4d45ac82511656 0x76c25d8b67014a 0x220a0ffc1b9006e 0x294104c2650426) (w 0x7fe09a8b5903fe 0x2fec13881850555 0x84e09a82511656 0x84c09a8b590411)))) (q (q (q (w 0x2d9c25d81ff08b6 0xde052803703b6 0x1c1a052c01105e5 0x1c7c20686f31356) (w 0xe414685f1073a 0x61c67f8a571132 0xdc5ac8b0d1316 0x13a426981350372)) (q (w 0x304231418789d6 0x308c213805f00e2 0x76e21a85d1046a 0x313c0ffca010339) (w 0xef403881dd130a 0x10d42318c1f0182 0x13ac27481350b4a 0x2aea104c037030e))) (q (q (w 0x2ef455f426581fa 0x30c410f857d142e 0x2ac09384af0af6 0x245434789350dee) (w 0xbec16687190e3e 0x185410442cd8552 0xdc0dc8c9b03b6 0x280467c41db89d6)) (q (w 0x74c28d84630156 0x10d40ed88c300be 0x6e401b8c9b026a 0x2d4a0edc18709ca) (w 0x8265188aa50446 0x13ac274843503b6 0x7fa0edc187026a 0x11741cc838f0fb6))))) (q (q (q (q (w 0x89410d85db0552 0xdc2d284351152 0x76c0c381350372 0x13ac27484350412) (w 0x2ad20edc187026a 0x22643e581f7037a 0x298c2bb8a310f56 0x2d9c65084a71186)) (q (w 0x16940c381db097e 0x13ac2748135006e 0x76e5b58c2e830f 0xdc2d28b0d1316) (w 0x7fe27584e9026a 0x17c038808704c9 0x326c2e882351846 0x2ac2a389ea8413))) (q (q (w 0x29740e9845f0a36 0x169421a88c300be 0xdc0c381ff1936 0xb320e9c4e50372) (w 0x9943dd80710a46 0x139409a85a503a6 0x7fc17d82090c2a 0x61c1a9808716b2)) (q (w 0x74e27581b9006e 0x297422f80ab0a6d 0x1fbc2d284351186 0x672111c1b9026a) (w 0x1c443dd81dd189e 0x20ac42a822304ca 0x4d4104808703a6 0x13a427280370b4a)))) (q (q (q (w 0x6e40c3835309d6 0x18545ac81ff05f6 0x7764618c3483a7 0x230c02f82350ba9) (w 0x67645e819c8413 0x8dc0cb83950381 0x308c2be819d1252 0xaa413287bb00e2)) (q (w 0x61c1a984eb010e 0x8245ac81ff05f6 0x6e464d813503a6 0x14fa0cbc0370b4a) (w 0xdc51880090016 0xd4c09a84eb09d2 0x298a0c3c1b9030e 0x65c0cecb67094e))) (q (q (w 0x32c20c3c037030e 0x323c30b8c1f0cfe 0x262c27281b908c6 0x29720cbc43509ea) (w 0x74e461805f046a 0x12dc2b38b970539 0x117c1c981d301fa 0x1c40618771013e)) (q (w 0x169427a819706a6 0x6e409a80371936 0xdc0ce8435030e 0x27c0ed8a30813f) (w 0x13a409a80370b4a 0x2f4c231409f89d6 0x1d421a809f0966 0x23520c3c0371316)))))) (q (q (q (q (q (w 0x1d403c8bb90a36 0x308c2be8ac2832f 0x117c0e980fd00e2 0x2f4c0768c9b086a) (w 0x16940cb898b00ea 0x27c25980370622 0x6e40c38b59086a 0x21cc1828108830f)) (q (w 0x262c5ac81351056 0x27c25980ed006e 0x1c2084c187086a 0x117c0e980fd09ea) (w 0x12cc5e9810918a2 0x6e464d84350622 0xdc2d2898b00ea 0x24d437b40fd813e))) (q (q (w 0x1c6438f80ab0d1e 0x89c07089610152 0x11fc1c48c7c8213 0x33920c3c48708fa) (w 0xc0c0c381090186 0x12b42eb80710c3e 0x298c11a8c230bd2 0x2d9c46181dd194a)) (q (w 0x1d44c580fd097e 0x326c2d28b59086a 0x27c09a81b9006e 0x222409a80f681fb) (w 0x27c2d280f901fa 0x6f207bc435006e 0x2acc167823918de 0x22642bb861f095a)))) (q (q (q (w 0x7645b585e90f56 0x4d452a8b951786 0x12fc4618a8716b2 0x1efa07ccb670b4a) (w 0xd6c66141098a36 0xeec55c4187954a 0x61c63c419d8832 0x12fc461819d150e)) (q (w 0x3e45ac85a516ce 0x6e404f80fd01ee 0x1c620c3c037026a 0xc0c35689611682) (w 0xc0c11341d38c3e 0x36c23f41db8c3e 0x1bc0ed81d3090e 0x2d6421a80f9030e))) (q (q (w 0x3f404f81350372 0x12fc4618a87194a 0x3dc5b380370b4a 0x116c22b839e81b7) (w 0x33fc10988990072 0x3f464d8b591786 0x230c0ce8a87194a 0x169407b8b67097e)) (q (w 0x3e606d81b9006e 0xa0415081c3148d 0x19f4396892f0be2 0x31e44e5889916a6) (w 0x67454380fd16b2 0x3dc5b384bf1186 0x6e401b85a5026a 0x187a07cc0f901b6))))) (q (q (q (q (w 0x95406180a90282 0x36c07c806f1842 0x27c0dc8c9b086a 0x12fc4618a87194a) (w 0x3dc5b380370b4a 0x27e19d823a806f 0xd7434f89550a85 0xc143fa89c90bca)) (q (w 0x2b54283895a81b7 0x1a6c337865f04f2 0xa3c60e40f78842 0x22e462f8c610afe) (w 0x154c40f40f98626 0x279c3f740fd9056 0x142c4e8842116da 0x134c59c8c5f0f16))) (q (q (w 0xdc54080fd09ca 0x13942748b1f01f2 0x22e43b58b3681f3 0xdc189810704b2) (w 0x18542ea40fd8022 0x10740c4822b040e 0x8dc0cd8cf10b66 0x29ac4154135930e)) (q (w 0x142c21080da830f 0x2ce40c38a7f188e 0x3f409a8a810b66 0xdc07c89870cfe) (w 0x36e27484e509a6 0x21244238a831095 0x3f616b8a8281f3 0x4d627484e51239)))) (q (q (q (w 0x175c01e83db1669 0x249c10b8b2b0836 0x16cc18981071296 0xb5c14680f8830f) (w 0x67642488211096 0x6e6340871f12c1 0xa3407e41d395aa 0x74c429882310ae)) (q (w 0x74e39f835d01fb 0x155453c832d0fed 0xd7429d85071596 0x2b5465f40fd81fa) (w 0x1c6438b89150c7e 0x16cc0e980fc83b7 0x142c19640fd84ba 0x21b442a88731056))) (q (q (w 0x61c0ce825d01fa 0xfbc09a89870cfe 0xdc27284d301b6 0x2084675884a81b7) (w 0x212450c884481fb 0x2f8406d89ac826b 0x22e20c3c0db18ae 0x13a431183e10436)) (q (w 0x61c058854d0b66 0x61e27280db006e 0x4d601b80db0269 0x4520cec0db1835) (w 0x1bc4300896705c6 0x316436c866f122a 0x2154433883b10e6 0x4d40ce87650f3a))))))))) (q (q (q (q (q (q (q (q (w 0x36c272820d09a6 0x13a08ac18707de 0x9840ba80bb02a2 0x178c21689bd04be) (w 0x5d61b2862a826b 0x197423782450486 0x192c332868b026a 0xc844be86370ca6)) (q (w 0x161c2c2868f0c7e 0x1c6438b8721125e 0xb8414b89630e52 0x2f2c422880f1096) (w 0x1d443de8789108e 0x30b42a38c6a826b 0x61e4b08719122a 0x1b020cecbe101b6))) (q (q (w 0x2b5427e896706ce 0x1b3c33786f314fa 0x10844cb872d0e62 0x2154433884910e6) (w 0x6743ce87d110da 0xdc10684d317c2 0x4541c184e501b6 0x209c12081d6822b)) (q (w 0x151c0cec719102a 0x2c41f789e90842 0xdc27280db022a 0x454058828d0be2) (w 0x74e06d84e5006e 0x75e2888c411945 0x20a440b89e110dd 0x1c5c48a8b9303ae)))) (q (q (q (w 0x4d421089610e32 0x139408a80b109a6 0x4d601b81d301b6 0x10b44de81cd056d) (w 0x5d20ebc6730bc6 0x1b84237824f049a 0x161c2c2864b03ae 0x1a8c31f897d132a)) (q (w 0x1c6438b892f122a 0x2084425896105ae 0x1e244238bcb108a 0x1fc20bac7510f7a) (w 0x20b4126879501a2 0x192a068c099041a 0x2b7c4b3865705c6 0x3440d389c1079a))) (q (q (w 0x108410685110dc2 0x23cc4908031122a 0x1424196403186ce 0xa6c018882910de) (w 0x18fc3798b93150a 0x1c5c38f81db122a 0x5d44b0825d0e32 0x134c24b81d3026a)) (q (w 0x139401b81150162 0x1c6c3f3403181b6 0x36c08a80b10062 0xc627284d3006e) (w 0x150c1f0838f12fd 0x1894112821b0bea 0x16cc01881290e16 0x2992018c4e9006e))))) (q (q (q (q (w 0x1e1c40240d1851a 0xd743ed8c2b031a 0x215428d846f060a 0x304206dc63f1126) (w 0x256208ac5bd0c46 0x1ca42be8575043e 0x20843fd82d70542 0x16f44c580371096)) (q (w 0x4d608a851b11de 0x4d40ed8a230be1 0x23bc4c584e509a6 0x22841ae81150a36) (w 0x36c39341358062 0x20ac43984210cfa 0x45409a88551092 0x1394018898b09a6))) (q (q (w 0x845c940db806e 0x8465f41158a8e 0x5d638d87ea826b 0x262c06d80b10a8e) (w 0xdc26984e50062 0x13ac27488d481b7 0x74e01b81290a36 0x1c2a0edc51b0821)) (q (w 0xc601880db03a6 0xc427484eb02fd 0x36c3d3812881b7 0xdc27484eb0062) (w 0x110419e8afe8063 0x36e008851d0a8a 0x28520bfc69915cd 0x16cc45d41d38062)))) (q (q (q (w 0x146c55e41dd8062 0x258412380f90e32 0x212c41082d7051a 0x1b4c62e8cd281f3) (w 0x7fe38c8717122a 0x2f34210850b1679 0x2124415886d10e6 0x9ac0cb81ff12c2)) (q (w 0xdc0ee84670062 0x81e26e897283ff 0x7fc0ee898b030d 0x8240ee81148413) (w 0x1e54392420983fe 0x19bc01382070cb6 0x2c8c396824b0492 0x1e743b28bcd132e))) (q (q (w 0x21b428884210fa2 0x21244c5821390e6 0x7fc10488670162 0x83401b846703ba) (w 0x8261b588de83ff 0x7fc42885b31465 0x151c189803104d6 0x11fc1b98494841b)) (q (w 0x36c09d80690447 0x89403c843b00ea 0x77409a85b31466 0xdc01881ff041a) (w 0x36e0ee820d022a 0x36c01881970229 0x82206dc20d03ba 0x16cc30f413b8022)))))) (q (q (q (q (q (w 0xc8452887ee832f 0x7fe415867d0e66 0x21cc01881970626 0x234a06dc0db03ba) (w 0x36c09485c10062 0x66420340db806e 0x136c56a41978a3e 0x232453941dd86ce)) (q (w 0x1a0a104c0371196 0x32a40ca823303ae 0x32bc16a836103d6 0x20841828a65115e) (w 0x1a8c44983210412 0x1c6438b87210d1e 0xfbc40785f1047e 0x1e244228bcb051a))) (q (q (w 0xc401b84970ea2 0x3234464870483af 0x36c0e985470c46 0x6742f842098062) (w 0x151c21083ef051a 0x297c0e9820903ae 0x6760e9846503a6 0x75e3118c8d1159)) (q (w 0xc401b819d0162 0x7920cec1d301b6 0x35405c41d383f2 0x199449f827b116a) (w 0x162c1a686370c9e 0x2454479842114fa 0x1fc2106c1130413 0x16ac30f83030d2e)))) (q (q (q (w 0x1a5c3f642258062 0x187c181822504de 0x8960ce85ab0062 0x89442b826f10a5) (w 0x6740c34225833a 0x1d242824225844a 0x24545e685fc844f 0x136c54d423590e6)) (q (w 0x3dc0f580250046 0xa0c181823f15ee 0x1e743b285ab0c3e 0x259c35786990fa2) (w 0x31a401882350dde 0x21542108bfd0d22 0x1b6c39686cf1546 0x21240ce88731032))) (q (q (w 0x1582012c037044a 0x29f44ba864f038e 0x1af432d81a70226 0x1cbc01386cf0e06) (w 0x2f344cb850b0e5a 0x10843e8879d0eca 0x1fba07bc87310da 0xfac07b81c78516)) (q (w 0x1abc24b831518f2 0x36c11a86ef12ce 0xdc11288551092 0xc40ce8c810606) (w 0x2440e686c681ef 0xad415985170222 0x1e743b2891f048e 0x1b3c35089c710aa))))) (q (q (q (q (w 0xb5c33e872d0e4e 0x9412e80f71056 0x21b44248c810606 0x215411a869910e6) (w 0xc401b819d044a 0x1af44ba88d8804b 0x1b3c0138703034e 0x265c2d0872d0e5e)) (q (w 0x10843ce87650426 0x125c436851110e6 0x8d436c886703ba 0x894424819d10aa) (w 0x15da012c037004a 0x2fb43eb860703b2 0x3de1dd88dd17d6 0x6760188cc70049))) (q (q (w 0x252a0eec2c1057d 0x31240ee806f0ade 0x3dc30c41dd820a 0x169430f40f78b76) (w 0x822109c031004a 0x1b9c01486ab0e72 0x240c004800b001a 0x44c38b88930842)) (q (w 0xa3418187210642 0x258438c88f3034e 0xc544e5803714e6 0x44e109819d01b6) (w 0x12e42f481071405 0xeec46e8beb17ea 0x9401881130b76 0x82629088b08227)))) (q (q (q (w 0x3fc083805f002a 0x2fac5f684b915d2 0x22cc2dd83bb11ba 0xc401b819d0226) (w 0x12a200ac02501b6 0x31e43ab831503ba 0x82438840f781ee 0x2ba407f810700be)) (q (w 0x23745f58bed0972 0x3dc62585bb0776 0x36c0188037002a 0x335c25c4015804a) (w 0x1f4c29e40f797aa 0x59e0b3819e8227 0x17c438b889304f1 0x69a0eecb39051a))) (q (q (w 0x23cc4498321041a 0x1c6438b87211206 0x1ed44168961051a 0x826210874b0f02) (w 0x258438b889301a1 0x6340ee825d0412 0xc0c07c81350a7a 0xc45dc85b50a36)) (q (w 0xdc0ce8015004a 0x3460ce8015022a 0x146c46d8cd50225 0x200422440f98776) (w 0x255a089c8f30d1e 0x44a09ac2470d32 0x1a3c13087d10f3a 0x1084141813505aa))))))) (q (q (q (q (q (q (w 0x4d6123851b10aa 0x191c09380ab19e5 0x30340018cd71932 0x67409a8818833b) (w 0xdc42480f7076a 0x2d542da882b10aa 0x2ee463c813d0272 0x2af40bf40f78a36)) (q (w 0x36c12380f710e6 0x16d428d882b10aa 0x3440588bb90606 0x9400a8031006e) (w 0x34405885b501f2 0x5601b8025002a 0xd2012c0311195 0xd618a8bdb001a))) (q (q (w 0x41446b80131451 0xd401285950163 0x36c01880370316 0x165201ac0150876) (w 0x46403440d18012 0x1a621d8141027a 0x36c21d80d11902 0x45207bc031002a)) (q (w 0x1a401280f7006a 0x5406d843b01a2 0xc466380258062 0x3de0cc8958806b) (w 0x5044a0849508fd 0xdc5dc85b50a36 0x36c00a843b01a2 0x2f0c08a80250062)))) (q (q (q (w 0xc406d80d1004a 0x9601a80150876 0x232201ac25104e1 0x28ca07cc0250062) (w 0x1eda08ccb5b12f2 0x2ba40f28c730d86 0xc401b8073116e 0x147c29d413581b6)) (q (w 0xdec2df8493026a 0x9403b80db0273 0x10ec07c803105fa 0x61a0bfc037002a) (w 0x226a07cc17f01f2 0xb1c039817f9186 0x85446e80ff020e 0x3e42dd83bb1236))) (q (q (w 0x9408c8025002a 0x28a2012c031002a 0xdec1bc8c79020a 0xc40eb40f98876) (w 0x31e208cc02501b6 0x36c01880370162 0x2c601280150876 0x3e607c836f18ad)) (q (w 0x1dc21d82fd0271 0x5401b81190162 0x4d209cc03101b6 0x20ec09d88df001e) (w 0x3e409c88670a92 0x36c01880b100ee 0x9408c80150876 0xb1c0bf87108163))))) (q (q (q (q (w 0x85446e80ff020e 0x312c2dd83bb1236 0x9400a80db0162 0x1a446540b18232) (w 0x5406d803118f2 0x331c01888c9004a 0xbfc33e40158062 0x21cc05881fe80d3)) (q (w 0x11ca00ac025002a 0x189400a40258d02 0x36e19e837c8163 0x268a064cc050191) (w 0xdc09480310162 0x7341594015802a 0xde2e086188063 0x1c32058c5b30c31))) (q (q (w 0x3e600680090016 0x4663f087cd1015 0x9ea09ac2490665 0x3102095c12d0256) (w 0xf6c2bd412d84ba 0x5b42f4877b0aea 0x1a6c3588a588273 0x5fe40e83430fe6)) (q (w 0x61e45185c50c21 0x30c63189a70ecd 0x6764318171086a 0x6740728af50df5) (w 0x299c4ef41d78156 0x189c43b41dd88ce 0x8fc3f9884d00f6 0x1ee15285f5103a)))) (q (q (q (w 0x108c43142098bf2 0x85c10d82c8841b 0x10e4387421382a6 0x10844274215886e) (w 0x13b423e42258846 0x90e1f384ca846b 0x916279801509f1 0x9962f485eb068d)) (q (w 0x9be52489c31351 0x1b82147c2e100ad 0x2c1c4b7429d8a32 0x1e8422642a1888e) (w 0x1fcc05a8a1c856f 0x21d215fc6cf109a 0x2c2c43142c18aa6 0xb3606986fa8593))) (q (q (w 0x752179c6271221 0x24e417341d584ae 0x274c43b42fb85aa 0xcce34882fd903a) (w 0x3ae07583870a05 0x17e414080ab05f9 0x3aa19dc2f30912 0x2ac41f87f302a2)) (q (w 0x24d424485f90502 0x3ae19d86930de6 0x31c19a805b06ad 0x2e3c107809b175a) (w 0x122421980eb09a6 0x3740a1847c8137 0xd5c00883350eba 0x26c22f846107c6)))))) (q (q (q (q (q (w 0xb2a04dc4890866 0x21f2063cb030242 0x8fc17d40dd85c2 0x4865888a6481d7) (w 0x284217dc9d90fcd 0xd3c41e433b844a 0xd1e3bf884e867b 0xd6e430857f10b9)) (q (w 0x9fe5328c0304fd 0x89619d82251081 0x1aba19dca97002a 0x20bc52882470a4e) (w 0xcec3f980fd10ee 0x299c4f1885881fb 0xd844ef882286c3 0x33a41b0c7f314ce))) (q (q (w 0x216207ec33b01fa 0x16dc1128a6713be 0x265c42340fd81fa 0x3f607e87f286cb) (w 0xe21b3c0690fe5 0x228428d84f50b72 0x21dc1b3882e86f7 0x10344f943678b6e)) (q (w 0x1bcc224850519c6 0x213439687310d9e 0x15d40f08b9c8727 0xe0428d85a318c6) (w 0x19f42fe882f0afa 0x218c0a884230726 0xd9c43b884d0fe6 0x33ba1b3c0fd0082)))) (q (q (q (w 0x3f41b3862d0916 0xcd619a8612872b 0xcd21ccc2531789 0x134c56d43358a3a) (w 0xec639b882e873f 0x6744318c4d1631 0x6641f9419d842a 0x179c220844311a2)) (q (w 0x22841bc837a842b 0xdee21a85ec86f3 0x31ec643807316d5 0xe6446843b78a3e) (w 0x1d3447484350e9a 0x20bc3c58aa68777 0x30f443b88590fe6 0xdec11e8251079b))) (q (q (w 0x271453083bb0a3a 0x7721bdc5f90912 0x1fcc0eec8630852 0x12241bd83bb90b2) (w 0xd21bdc5f914c2 0x1804055882f05a6 0x1a6c48a89a9123e 0x140437886ef0cda)) (q (w 0x216443b87f302a2 0x17e424489c514c2 0x1fcc0ce83b0806b 0x125c5b3885909a6) (w 0x298401a8a6710ee 0x70c2fc8489138a 0x2494021837b167e 0x1fcc66e884c806b))))) (q (q (q (q (w 0x318a0ceca61006a 0xdee450851b08ee 0x108c41785b710c5 0x1b3c48a84490cfa) (w 0x54428086f10dde 0x216424587f319c6 0x271401a819d10ee 0x20821d8c5f914c2)) (q (w 0x245433e836506f6 0x1f940a885010dde 0x6741d8884b1082 0x6764e280350bf2) (w 0x2ac296817304e5 0x217450e834f0a16 0x2b82139c843106a 0x1b3c139896f19c6))) (q (q (w 0x21dc2fe872d0ada 0x119c245837b0702 0x17e412885b714ce 0x67401a89c514c2) (w 0x1fcc48f882e84e7 0x21621bdca6104e6 0x1a641bd43b194c2 0xec4417867d122a)) (q (w 0x2714530887704e6 0xde621d837886f7 0x26521d8c1cb0565 0x21dc3f9882f05fe) (w 0x9cc1bd83790702 0x19f217fca61138a 0x20bc21181510726 0x10c42688630fe6)))) (q (q (q (w 0xbfc53388770916 0x271401a819d04e6 0xd6a01ac5f914c2 0x22840cec381002a) (w 0x28ec166835d0bfa 0x2454378866f0bf6 0x9ce0a885010dde 0x174c1c7833f1551)) (q (w 0x9444a688a11156 0x17f443c87ed0afa 0x1a5431285fb132e 0x176a17fc7f30b56) (w 0x10342a182030432 0x1bcc23784fd06ba 0xbfc39687310cde 0x18942d587e90852))) (q (q (w 0xa9413987f3002a 0x171c3f24273806a 0x243448886cf0fc6 0x54312872d0fd2) (w 0xbfe3f987e705fe 0x94416781f70425 0xe9407689ed0da6 0x1804169849d0942)) (q (w 0x24445ba88528427 0x2e6219fc5fb06ca 0x1e5c25a821d028a 0xcfc4a6851b16de) (w 0x1bbc36e82130846 0x17542e9840d09fa 0x189415285fd0afa 0x9cc17f8a9f0b56)))))))) (q (q (q (q (q (q (w 0x265c42e4213806a 0x2a7c109884f16de 0x9cc17f80150c4a 0x20bc4ae88708427) (w 0x1bbc48a867d132e 0x216421981510a02 0x9cc17f821306ce 0x84e2fd8035054a)) (q (w 0x202442c863912ed 0x17ec01a82a506ce 0x54a139c21309a6 0xf3217fc1e900ba) (w 0x2fea19fc82f048e 0x1c3c0448c7300ba 0x318c5e2851b0a3a 0x299c19f825103ae))) (q (q (w 0x2b640a880d308ce 0x2b6c1b387f304e6 0xa94140821309a6 0x1f62044c5fb006a) (w 0x15720ebc7c5002a 0x2d3a109c3a90b3e 0x80a0a1c47b0286 0x6f2139c3e105fe)) (q (w 0xa9401a42ff8402 0xcfe2a38c78806b 0x2c00680090a7d 0x10cc470436581f2) (w 0x122c1ee43678912 0x2e7c3d38c1486f3 0xe4019837886f7 0x1b44005800d0012)))) (q (q (q (w 0x13544ef437986f6 0x2e7c00a81790727 0x2438a84210e0e 0xf365cc800b001a) (w 0x1b441e68b8d173d 0xd9c1bc437b86f6 0x34005800906f6 0x1f6c28580f886cf)) (q (w 0x3400480390f56 0xd9c19f43798016 0x25844898718867f 0x17f21bdc36718f2) (w 0x192c07684a50796 0xb4c17182e5124e 0x195c36d8aa506f6 0x1eac3ed870509be))) (q (q (w 0xe437386ab0052 0x10a4005800d0012 0x1b7448a801502f2 0x258438b863f0e32) (w 0xe61b38c79173e 0x42c02c82ed1471 0x2455287090a1a 0x1b6c1bdc00d0016)) (q (w 0xc0c185830d0072 0x1c6448a8b9f002a 0x13ec1b38c7912c2 0x18bc06a85328073) (w 0x144c28a84df10fe 0x1c5c37088930c7e 0x1aac01485f10e32 0x540bc84290dce))))) (q (q (q (q (w 0x8fc1b38c79052e 0x2e7c006800b0012 0x1c141bc893c81ab 0x5e421480d50797) (w 0xd9c63c8297002a 0xc2c1868b9f047e 0x42c08e808481ab 0x241bd89230b1a)) (q (w 0x35427d810b954a 0x2c00480390e26 0xc0c5cf8015001a 0x1b9c01481128073) (w 0x340058009047e 0x17c438c88f30896 0x13ec14683030216 0x5e4211836718f2))) (q (q (w 0x140206acb9f002a 0x1bcc06a831f00a6 0xa3418185f10e3e 0x14e1b38c79173e) (w 0x34438384d30e35 0x14c38a80d196e2 0x31e4005800d0012 0x14e01c8b9906ce)) (q (w 0x31e401c80d11731 0xfd45e0403986ce 0xc34076865711d6 0xf44493864b0616) (w 0x112416982e3154a 0x26d43918cbd0bfa 0xe438a84230c02 0x1c6447989150dba)))) (q (q (q (w 0xc0c02989cb12c2 0x2437386ab0052 0xd9c63c800d0016 0xe65cf801502f2) (w 0x24fc1d7855b0dc1 0x1aec590832f07ea 0xf44325864f0ce6 0x19f42fe860103e6)) (q (w 0x1b743a78449136a 0x258438c88f3122a 0x2437386ab0052 0xd9c63c800d0016) (w 0x2e7c00a81790846 0x57c198862a80a7 0x8fc57b8a910dc2 0x1aac014806d0c96))) (q (q (w 0x112438b88930dce 0x45c2f8871911e6 0x9e2036c28d1206 0x18cc43f893f0322) (w 0x24409886770cea 0xd2c1e484a51642 0x108c47984490dba 0x3560a8870681a3)) (q (w 0x42e01c81ed064e 0xa403684d701a1 0x2c00486e70d56 0x224c0298039001a) (w 0x45c2f887190e2e 0xd9c63c828d1206 0x2e7c00a81790846 0x17c439083210216)))))) (q (q (w 0xab41b38c79051a 0x14c06a832480a7 0x17c439083210072 0x14e1b38c79051a) (w 0xcc438284d70325 0x4cc04786e106f2 0x1bd4028824714ca 0x23cc449844900a6)) (q (w 0x240c2f887190e2e 0xe437386ab051a 0x5e4211836718f2 0x340048b9f002a) (w 0x538016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139650057699387),(1,139101912670389),(2,562984042308763680),(3,12988021089598224007200),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,2089179),(11,229254751756307),(12,30789882757125),(16,3121273),(17,1441184869865873447),(18,1932092074401251350),(19,127254089670633744251273220),(20,106663500726279),(24,94904624722236330264117283),(25,106663500726409),(26,136904701288617),(27,1153061707843354799),(28,113261375897663),(30,15906611389),(31,145140367032329),(32,1376393),(33,1638537),(37,15089778950057228369924),(38,3121473),(39,96725281459813916304801824),(40,170428262187030),(41,927837191353917525),(42,1387139475112869933),(43,4611956265194912890900),(47,13691617436),(51,14942214005766452543494),(52,8389091353),(53,8781713157805590405283),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,9372067504513151869097),(66,1139540462862295221),(67,1319070),(68,136904701288573),(69,14056842370364165373977),(75,1540282755445907475),(77,9372067503963463286964),(79,124808798470341),(80,106663500800151),(82,38884422113922013366774196199052509331),(83,8707827083075684679856),(88,140754602934447),(92,10182836931263069331474),(93,10182981046451145187346),(94,10182981059645553156114),(99,76169337240741745947525269),(100,66800973799971762447089810),(101,9187455940339495567509),(107,51509674140279809521464314950339133444),(108,10256777031044749778962),(109,963883583579685063),(110,4612172437977026674708),(111,14362534034),(112,14362591383),(115,210466733595569324228276830216),(117,265743167897468948),(120,15121652085187000624538223610226065412),(123,1148544913740472483),(124,1053955574180593770),(126,1144051208912797877),(132,8781708652005261951134),(134,76472601789873624123146395),(138,138553901662329),(140,11364032117897525952570),(144,1396255526421463078),(148,136904634491092),(149,1396146674166145055),(150,208919692550197),(154,30830375736082309643911172),(155,124825059142337090847719446),(156,8781708644858771955875),(157,8191322758109136969886),(161,8523413698179575169175),(166,1261037034668236822),(169,97318457409704),(170,1319068),(172,176480005750844),(174,72241841117653475872006294),(177,806241101665296520),(179,95668988608679),(184,1144051209248342203),(186,126451958202462),(188,981897980142665818),(191,1144031965176381500),(195,1139542112129949884),(196,98967590576290),(197,70730351788228314702241939),(199,419241834279339531269379410358770293850116),(201,255039224581416696507137130500),(203,127007485927587),(206,138554169466970),(207,95668787273890),(208,126455515504802),(211,186922815889476),(218,3615944689498932527129),(219,1153051260670771376),(220,2809977),(225,828761848849703048),(227,16643981369),(231,1071983720075190435),(233,1053937981793280162),(234,846779545894019226),(235,737297),(237,129208119845033),(238,139652607172633),(241,71939794188730202729169068),(244,114912791199944),(245,96725429042773705840017453),(247,1441211807900737568),(248,1441182670104338464),(250,423385099720368153),(255,136351925117048),(257,1153052360450621608),(259,188022327492639),(260,1144051209047015593),(262,139652607156307),(263,1121518367436087446),(265,109411771653785653128945743),(266,8523382168034112766121),(270,127008761061551),(273,614088083142954120394057506966),(274,119861130461267),(275,1585397926556213280),(279,1274563230001889352),(280,1243022086671343634),(281,1369121227842879528),(282,9408812373322977894598),(285,116561655931074),(289,1067474622353146012),(290,122609909481630),(305,56498437496288963642952000015119204356),(306,909835989534924979),(308,1071985919098577069),(309,1148544913472184495),(310,138552223965364),(311,391847255998668820),(313,9445804935713725464744),(315,66524614721561),(318,571992983282154454622022131858),(319,11437945198278921879590),(323,1396182409099517974),(327,562980743304069140),(333,23623090193),(334,1878059873988919331),(336,1144051209114132503),(343,140754200207561),(347,12544929931162594869301),(348,68727597367349),(350,1531363525645729845),(351,1896155095327383605),(352,17047683145),(356,15533302544222139375666),(358,188022595969049),(364,140754468823260),(371,175925820301344),(372,8338910223697456808099),(377,139104932782293),(378,140754468380845),(379,1153060608600146101),(381,193528408555606),(382,11364338402260981055508),(383,6973648475517619568776),(384,1135037410910306460),(388,14647012060140618694660),(391,14462598669197799194630),(392,1058467972988494019),(396,17047216314),(397,1121514519010992287),(400,3547457),(406,37782547848181808215056436),(409,15533302562919339720724),(410,1040439828905525410),(411,119860593516741),(413,14363033683),(414,1135017065582338117),(415,113261375897703),(416,1035952722691031239),(417,1396255536824352830),(419,119861129461783),(427,112163609419970),(428,563006583773503538),(429,1135035763588440154),(431,28186746933),(432,1144034166482354258),(434,927837191354130538),(435,136903023509662),(436,569483248557709473859642834972),(446,963883583378350274),(447,1035950524204638402),(448,139654890078317),(450,1873549127871774790),(457,50033618206745),(458,9372067512759489044648),(460,127007687352483),(463,140204444541023),(470,140204444131497),(472,94904624722236330264117295),(475,1071983720142487698),(477,17047437526),(485,5172524532821464404135104343375922),(487,170430141210655),(489,15827792847988184399940),(494,7969948313477736579208),(496,1153052360316616880),(505,8523413693230766112934),(510,140753327743152),(513,127008761307339),(520,1058472921193111721),(521,140754468700347),(522,1513254010252525640),(523,8781713142958693646504),(526,12080996517),(530,1139541013624758459),(533,1071985917353828522),(546,124259244089522),(552,1751954682080706564),(553,140204713124055),(565,169328817643556),(570,4611965272394167484438),(597,12482764824),(602,127008761438415),(612,138553297944788),(614,126458468302938),(616,70729318639943150436868250),(632,139652943790294),(634,129206710608035),(646,70729171052474814881349786),(661,8634112169872106864802),(666,1765455589385273416),(709,25502392365),(713,8523418201229446758546),(717,138554371817629),(731,136903896236219),(737,17047535737),(739,186923084324937),(748,633897239908303433150707925162),(754,237501088940082),(772,9408897926320587399322),(788,139650795888798),(789,14351864145614343290884),(790,16980582616),(791,14499438098204019703812),(792,14499483139698522718212),(793,14647012050793696116740),(794,14794586003383372529668),(796,1040453574143418569),(797,18790940677),(798,3481897),(799,3383639),(801,23019110432),(804,3252489),(805,14315015698961427202052),(806,579387977797812130688010534940),(807,14610163604140780027908),(808,14794640053176776130566),(810,233103042428978),(811,14351918195407746891782),(812,140204713017564),(813,14610172612439680614406),(814,227055728476210),(815,231453774987314),(817,3252501),(822,3449113),(823,3449175),(824,3547417),(825,3186971),(829,235302065684530),(830,25502392379),(832,3514711),(836,3285297),(839,3416373),(840,3449141),(842,17114800344),(845,3449143),(846,563009333626552373),(847,3547447),(848,3383611),(849,3416379),(851,3547451),(852,169333179719716),(853,106663500726277),(858,25233924121),(859,3383643),(860,15121510078609214046209153087049875460),(863,3514715),(870,423386199433322521),(871,3449173),(873,208922914275453),(877,25502392373),(878,3416411),(880,229254751731762),(881,3252585),(885,139654017310878),(889,3514721),(890,873800593164091450),(892,1017928977594400948),(893,188022595969046),(894,3383659),(895,3416427),(897,3481963),(906,954869784503271508),(909,8120942617),(913,8389599285),(916,563016481123041336),(917,1441184869328953369),(922,1071985919098699949),(923,68725315690521),(924,27985420341),(926,21542969397),(927,1071983718196175017),(929,1531292598487392281),(930,9150400309960302149780),(932,130857722060849),(935,186923084324884),(937,186922681647171),(938,123876739791962463359845468934518691905540),(941,71939757254721205549359317),(943,1540287703517159497),(945,8191340774156578226348),(951,1441256888145977369),(952,124259109609619),(953,1153061708111864030),(955,972894631594852509),(959,119852807938071),(961,1062978720179380399),(965,1376313),(969,129206912049330),(971,1153061708111863998),(972,8389042196),(973,139652943757487),(981,113261375971486),(983,186924292284498),(985,113262516822174),(987,986391685037899923),(993,1269911),(995,995415378645057725),(996,14647124667723489001476),(998,1387155418501259289),(999,11363464597822077575204),(1001,102266125508775),(1006,15436415097),(1020,13423149177),(1025,11438035294467839049787),(1051,126457259958374),(1085,1148547663123751107),(1086,37782916629923850497703956),(1087,14462598659850004201478),(1088,1582191371073917402547305542893572),(1090,9187519002281500098761),(1091,208915598770229),(1093,8781708649255677542556),(1094,1148557009912447166),(1095,1148557009912447198),(1096,16980484252),(1097,3383607),(1098,25692219556204164505796614),(1099,1541626551262151142884897198227460),(1102,140204713017532),(1103,139103053766828),(1104,15772475590),(1105,140754468643004),(1106,8671010170415783207082),(1107,170428262187046),(1108,140754603040958),(1109,129208120131762),(1111,170431215001641),(1115,999920078253678739),(1119,1148548761293119647),(1120,126037305911864475186274386),(1121,15906726044),(1122,23624032350),(1123,140754602934479),(1124,140204712902863),(1126,112712626946228),(1127,1153060608599883932),(1129,140204444598494),(1130,1040455772562514078),(1132,1630371791967707210),(1133,129208120066218),(1134,1071985917487964323),(1137,1441184320110108703),(1138,1396182409099395094),(1139,1040449725718405270),(1141,1558297154224300058),(1142,1387210943570026501),(1143,127008761045161),(1144,136903694655657),(1145,3416405),(1146,999917878962200774),(1147,25692699203085725853958164),(1148,23623090207),(1149,3514709),(1150,139103053717676),(1151,27918278712),(1152,4462657538735940263678972145344562),(1153,544982289659396116),(1154,3547445),(1155,12618536833298306154554),(1156,69823804974949734934921374),(1157,170978017976361),(1158,140754200223945),(1159,140204444410057),(1160,140754200223957),(1161,27985420348),(1162,3416445),(1164,140754603008190),(1167,170430141259801),(1170,136903493492920),(1173,140754602647727),(1174,562984042241654809),(1176,1121513418693976233),(1177,1121514519010910377),(1178,3514649),(1181,1071985919098699932),(1182,544989436484976690),(1183,126045163792461872479911940),(1184,1071983720075550921),(1185,1153061707843354831),(1186,1153061707843297487),(1187,3121493),(1188,20737663036),(1190,140204444573918),(1191,1860017435785347094),(1192,71939794188723605458084010),(1193,140203236311206),(1196,140203236540582),(1198,1058472920119468213),(1199,127008761372879),(1200,3080313),(1201,25233924149),(1202,1071983720075485385),(1204,8191322758109673889942),(1205,9187316319955020734522),(1206,15436677288),(1207,1144051209113092180),(1208,1540370716846383186),(1212,13893099706),(1213,71939609626716073086017705),(1216,127006881947811),(1217,9445872496305608679618),(1220,138555109474428),(1223,57491281268285435705404506314727538692),(1224,27985420396),(1225,11363577188362316300313),(1226,208915598770235),(1228,12618036868861838114889),(1229,1531270608053510169),(1230,1531271707766464537),(1231,140754199937192),(1232,206716306628633),(1234,1387175209643450404),(1235,127007687401635),(1236,153937466564628),(1237,193520355377177),(1239,170428463489046),(1240,767592345413739751439644164146),(1241,1144051209986597076),(1242,25502392349),(1244,1878054926790713394),(1250,16980582584),(1251,186922815889428),(1253,1135020367473262716),(1254,1261054628464893974),(1255,140754199945385),(1258,1540282755446358041),(1259,4464503924089967542294),(1260,23623090201),(1261,27918057497),(1262,75262569062031781549850772),(1263,51682885648409),(1265,423386199232045081),(1266,1071983720075174051),(1267,3615985224646304161817),(1270,1071986469458731210),(1271,11363577184513824161817),(1272,136903627710648),(1274,124258908020883),(1275,68723637919766),(1276,9445804935713725604015),(1277,139104127262869),(1278,2892119),(1279,107214464581781),(1283,1153061708111732943),(1284,1441269536892043323),(1285,68725785460768),(1286,4611956265194912890921),(1287,8117553799512148492474),(1289,17047027833),(1290,140204712976606),(1293,71032730776550515221758147),(1294,186922681573396),(1295,66801195160903945496641682),(1298,71032767728592055201939643),(1299,126458467663945),(1302,15705358435),(1303,13909097250749998612488),(1306,1144052858045808820),(1307,117661971939351),(1310,8670825501939333480623),(1311,3121495),(1312,3468379737511440990233),(1313,1540282755714834502),(1314,1067481766225600674),(1317,1004406083547447455),(1318,3448953),(1319,623959260116193408752365772850),(1320,175930249535513),(1321,140752455327920),(1324,1441185969645985817),(1328,17114800312),(1330,1396149973305196582),(1331,139652608213087),(1332,1540282755714834454),(1334,1878059874593038386),(1335,17047683240),(1336,136351522816052),(1338,981902380738797652),(1339,981902378591313972),(1342,186922681647181),(1347,1071986469458256035),(1348,1148554808540168392),(1349,3800452665383399792693),(1350,128657222557782),(1351,136352864600167),(1353,136355146301539),(1354,130304208838818),(1356,175925887434769),(1360,128654940856372),(1361,186922681409555),(1362,927840490963058740),(1365,129208120262822),(1366,16643334161),(1368,229256563482677),(1370,927837192025522297),(1375,1135043460975624316),(1376,1414164371814653978),(1378,12080865429),(1379,1153051261945897136),(1380,1022439721631121555),(1381,138549740404857),(1382,129206710657187),(1383,1441185969578876953),(1384,25569468472),(1385,14647093112288856678418),(1386,1540282755446382662),(1387,93700237486280253547135032),(1389,140204444541150),(1391,23623090205),(1393,10182981049200192692242),(1394,13624737989),(1397,1878059875398467634),(1398,121197617596214494823055364),(1399,14227767353),(1400,68726724976666),(1401,1715923141182242890),(1404,990910129817362633),(1405,130305551278274),(1406,1396146674166259734),(1408,71637488735172821102379162),(1409,855786745484386458),(1410,17047535784),(1412,170980635459634),(1415,1531273906789720089),(1416,17046167611),(1418,105015844126871),(1419,855787295844220955),(1421,563009333626552370),(1422,995399983804268701),(1426,1053941277240696884),(1427,936859236700815528),(1428,1153051260938977448),(1429,112162871140533),(1430,999917329072120009),(1431,1139515171880214698),(1432,124808261599429),(1434,990912328102273171),(1435,846779546229661850),(1436,12483723315),(1437,1396146674367512598),(1441,1040455773435093154),(1442,109963243364404),(1443,126455917781044),(1444,16644472889),(1446,138553901154377),(1448,119860459299015),(1451,10604437653),(1454,9335124487216131555484),(1455,1067477920552427668),(1457,9445872475962764271764),(1458,103915929772194),(1459,121510733455532),(1460,1139541563380678826),(1462,4464553466435654320178),(1464,117112149319766),(1465,140204712886459),(1467,1139532216055341243),(1468,1153061709319676091),(1469,140204712829115),(1470,145655974592827369775372087065332959723524),(1471,139101912670395),(1472,7859263338287885222045),(1473,539799590273130441112164728978),(1474,9335002860335821774996),(1475,2080801),(1476,140754468700341),(1477,140754468642997),(1478,140204444393673),(1480,8781708641010212880551),(1485,8523364145386782736542),(1486,139652406861986),(1487,139651802579102),(1488,1153051260939133103),(1489,8781690634858913095846),(1491,579423041849166354041235824787),(1493,2883601),(1494,7969952822025031942290),(1495,140204712829109),(1496,9408879927317589729454),(1497,1071983719337238694),(1498,1148547113099649225),(1499,7010605019008362463400),(1500,1148547113099706558),(1501,1531343734435389508),(1503,7527113854721228750996),(1508,1441185969646010397),(1509,1053968770869780564),(1510,1135043461243666541),(1512,1071983719001669795),(1514,990912328102305951),(1515,1062978719843868847),(1516,126458065649748),(1517,1148531167496462499),(1522,17047535689),(1523,17047535816),(1527,963883583378350277),(1528,1053953926456688786),(1529,463924643192332329),(1532,8707921659766834151599),(1533,918837140468826260),(1534,1531270608053510173),(1535,3468379745757778092054),(1537,117660226895895),(1538,995395035397914781),(1540,1144030865665015890),(1541,139650460450984),(1547,8707723493685574607012),(1558,138553901154425),(1561,106663500767381),(1563,12618626906384996483154),(1564,12618608891986218565714),(1565,139650057314361),(1566,17047175231),(1567,102266662002749),(1568,208919693000829),(1569,1153061707239088287),(1570,126456320819258),(1577,140204444180655),(1578,136354877866057),(1581,1053944575775580218),(1582,138554169589859),(1585,124258908332213),(1587,138550948364351),(1588,1116991672023973949),(1592,1891650397665050677),(1595,67405768890801585246396594),(1596,1117005968963780728),(1597,127008828022930),(1602,23019364405),(1608,27985420395),(1611,69823804956933137469309123),(1614,9298158932676165722259),(1615,1058448728917385385),(1618,1071985918628880557),(1619,963872586918969395),(1621,140754468692181),(1622,7010609527555859275949),(1625,846779545692692634),(1627,15436439719),(1628,70730278001253668527440021),(1629,208924256993333),(1640,11438098344859400626217),(1642,8781708649257691111597),(1645,93700385060188855644651570),(1646,51682885672985),(1647,10331131546665012903958),(1649,139652205445189),(1651,126456656355490),(1654,441399498229973042),(1655,17047290024),(1656,9150395805261230293156),(1658,441399498230014002),(1659,463917496366866482),(1661,6862999512078061314073),(1662,1474617),(1664,208924256993340),(1666,1535867117219012690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e4211833f0795 0x31e41468b9f002a 0x4bc074406d86ce 0x3d405c803f0292) (w 0x18ac33b86650c8a 0xcbc1a7893f0c6a 0x1124250849d0222 0x1c7c47986dd126a)) (q (w 0x92448185f10e32 0xab4036823f0496 0x2c00486ab0052 0x5e421181a3001a) (w 0xa340298b9f002a 0x1b2029c36718f2 0x2c02986f5048e 0x1d52029c00d0012))) (q (q (w 0xad42188a5902ee 0x29b4190826104be 0x1c8434786a30dc2 0x3e428585f10e32) (w 0xa45b982d90dea 0xe400a81790d56 0x31e414b88a305a6 0x2e2c552823f06ce)) (q (w 0x2402987150c46 0xa65cf800d0016 0x2d9401482ff11f9 0x1eac3118b8b1146) (w 0x14c38a8b9f0066 0x26005800d0012 0x244e5857f06c9 0x24542fe836718f2)))) (q (q (q (w 0xd9c63c89610e32 0x31e455a80091396 0x544282400986ce 0xbbc5c18b2e8017) (w 0x5844ee400d84a2 0x23f402f80c90246 0xf9c1288a1f03fa 0xa6177860d0c1e)) (q (w 0xce02c812313b9 0x17c580809d16c5 0x9440078033119e 0xbbc306860f07ce) (w 0x5425e81708073 0xbbc30780390052 0xe603c831c8053 0x2e12014c6270051))) (q (q (w 0x1872029c8fd08aa 0x1664bc861b0812 0x1b627784ed067d 0x2c6a064c6b70e4d) (w 0x445d640d18846 0x3e62d5894081ab 0x13bc1b9873f0011 0x146c49d410b89da)) (q (w 0x209c48f87ea8227 0x4be28d8aaa822f 0x4c62d785ad0011 0xcec42c8d050579) (w 0x52620e81bc8267 0x44a0afc553107d 0x16c2c785d707aa 0x178c4a7405b8b46))))) (q (q (q (q (w 0x34c2f889d70e2e 0x25043f988590522 0xd74097818d10ea 0x57c2d1851b0a76) (w 0x2d44450411390ea 0x6462b1853a82f3 0x1bc03980710011 0x1c6111848480df)) (q (w 0x146c1ed8b510321 0x12040a1847c80e7 0x7b61a9839a8323 0x144c4dc41f386da) (w 0x88e57985fc83fb 0x1d3a125c1e11965 0x22bc4174291928e 0x1ba15ec86b1012))) (q (q (w 0x27ba17fc311116e 0x3040374311847e 0xc7e2e4853c8183 0x179c2f480a90b25) (w 0xc7e18f81bc8663 0x6641f08b9d02b9 0xcc44af831f035a 0x20fc2fb854910d6)) (q (w 0x2244091811d121a 0x1f340b982d30c1a 0x10c4e680cd0622 0x2414338890d0fe6) (w 0x1fcc587815d8daa 0xa45338863103a 0xc4626985b70992 0x8a418a88c90011)))) (q (q (q (w 0x132418886190c3a 0x2102114c4d30b6e 0x210c26a884d08a6 0x8a62db84c90452) (w 0x22188c4ef0011 0x302218fc3150626 0x213422988630846 0xfb424f433188a6)) (q (w 0x1914339865701ea 0x13fc1c180ad007e 0x3a40a683cf15fa 0x1a7c378848f1352) (w 0x19bc2fa86dd0ce2 0x27540a886d90dbe 0x1ef43c487e5146e 0x210c4208283047e))) (q (q (w 0x8940d182ad101e 0x132401482290662 0x106c5bf414d8b6e 0x16342d2860d0ba6) (w 0x97c5768678867f 0x2ff4475889501ea 0x1afc1a8868d0896 0x19ec676865d11f6)) (q (w 0x1a0455182070a16 0x1fb4285867b11f6 0x4cc2fa848f067e 0x643f487a90eea) (w 0x894156823f0d9a 0x16dc264802919fa 0xf1c1d484148033 0x205c32486c5093a)))))) (q (q (q (q (q (w 0x13fc1c1833f007e 0x19c4378848f01d2 0x1b7c33786950dba 0xb340a8881d0db2) (w 0x643ef881301a6 0x13240148cfd044a 0x7d43f340198b6e 0xa411280191022)) (q (w 0xcc40d185b70992 0x16dc26480290452 0x16dc2648627029a 0x4ce15289c48033) (w 0x30f45ff85b714cd 0x2d442c826f01a6 0x271403d87f30916 0x1ee099881d088e))) (q (q (w 0x1ec426848d0c59 0x11cc26a877e80f7 0x514004413388de 0x53630c861b1256) (w 0x81e21f843d00dd 0xefa114c3ff0af5 0x9be2ba857b07b6 0x1cb4284823f0591)) (q (w 0x181442c881d10d6 0x342164c31b10ee 0x218c4268509047e 0x21d2068c81d10d6) (w 0x2444425431b8b86 0xcfe214842310ae 0x8fc41682ed1035 0xbb418c434b848e)))) (q (q (q (w 0x34616480d086cb 0xb26396869b0685 0xc6c43b836501a1 0x15f401e8bd505a6) (w 0xafe15f883e81a3 0xc6e1238b0914c9 0x10c1c8839704c9 0x6ec5094365837a)) (q (w 0x9442fb8a9510ea 0xc6412582cf0342 0xaa41b285f486f3 0x2a54037854b1012) (w 0xb3c0d0825104b2 0x3441bc886b0496 0x2409e88c30ac6 0x17142e485a50b4e))) (q (q (w 0x16342d485650b46 0xb3a068c5a50632 0x1dc01c42a984a2 0x13602683288073) (w 0xd96009851f07e5 0x5fa012c0250cf5 0xd440e82d508ce 0x96403743799622)) (q (w 0xdee204824484b3 0x1ba05fc0bf00dd 0x18321c8c25304aa 0x9121cbc60b0f8e) (w 0x5440e439b828a 0x90c30643af94ee 0x10240c842438c1e 0x6462458373110a))))) (q (q (q (q (w 0x20844208bcb13cd 0x644e782f8878f 0x17426283df1652 0x2921e4c627024a) (w 0x4c42d78c7b1592 0xe5c00a89b31142 0x6dc24680cb071e 0x8042ee85d507fa)) (q (w 0xf2402f800316fe 0x183409285e70bea 0x9fa052c6270c16 0x1ec0cf40cb8d36) (w 0x96a007c015001e 0x2604153419f82d2 0x3c0cf85ed1686 0x544d985af0a82))) (q (q (w 0x6dc246838f072e 0x2dfc10085dd0baa 0x17d41e4805f0006 0x182c30681250bee) (w 0xba2007c0a50c4e 0xce602803302ca 0x8f42f2869f0579 0x2132052c2250066)) (q (w 0x122c4b6419f841a 0x2961ca8a2d014a 0x4cc1a4835d04c9 0x1a0456b89b11776) (w 0x179433d869f11f6 0x325a106ca2d047a 0x954037820d066a 0xf0c2f485eb04a6)))) (q (q (q (w 0x16419d848f0066 0xa44e780a508a6 0x163401e88910b2e 0x3c2cc88fd113e) (w 0x189c2fa85f70502 0xa4313899e8053 0xf60a2861a8067 0x29641782411039)) (q (w 0x234a106ca531191 0x94e00482450b66 0x95630d81450c31 0xb41a3829b131d) (w 0x241c61b80510abe 0x157424d8ac084b7 0x9ec66d83471806 0x134c1d7861d0606))) (q (q (w 0x1c0c372863b04b6 0x1a6436c86ef0d4e 0x179432a865f0cd6 0x16742d58a2d0dc2) (w 0x83419d825304aa 0x2ce4140857d08a6 0x6401486270bee 0x166444f88fd0066)) (q (w 0xd82106c00f0b1a 0x57415b4265844a 0x2074426819f19c6 0x994245833109a6) (w 0xa40198019041a 0x23f444f86270bea 0x572019c00f0b32 0x33bc587833109a6))))))) (q (q (q (q (q (q (w 0x207442688630fe6 0x23f444f8627121a 0xa6014800f0b32 0x21043f38a8d0369) (w 0x96012815d9022 0x1b7c338800119bd 0x3340128ca708de 0x14741db835d0152)) (q (w 0x2c7428385e70bd2 0x86410b821d0a86 0x4741ca81530436 0xcc2e488910246) (w 0xa453388fd044a 0x3c2c68599113e 0x641324001960a 0x23f444f80290002))) (q (q (w 0x162000c00f0b32 0x86c12281530032 0x114c30d861904aa 0x23f401985c90002) (w 0x600785990c4e 0x4cc13d846d04b5 0x1c0437886e502ba 0x19ec340869f0cbe)) (q (w 0x2ce42f286710c76 0x9608c88208033 0x241401283050031 0x16742d58a2d0bca) (w 0x16459c825304aa 0x114c19d80150c4e 0x1ae43e787b08033 0x7240b983ab074e)))) (q (q (q (w 0xd1c0de815b0aba 0xad4159863b19b6 0x1a7c028818d005e 0x1a943808671120a) (w 0x9632f85e50636 0x204453b89e30fbd 0x9659c80248053 0x118c57d8b310df1)) (q (w 0x207c26a8a8a8067 0x202c4118827104a 0x46418280248233 0x10c5168033083e) (w 0x2e342ce85c90b56 0x164129801904aa 0x16342be801508a6 0x183c4fd82d30b2e))) (q (q (w 0x45c48413001e 0x6631385f70502 0x962f2869f0685 0x920a9c1971211) (w 0x37c0a38153145a 0x179c21b843900de 0x32ac179803309e2 0x47c08d89fb0b2e)) (q (w 0xc642c68b891672 0x183c2098019187a 0x3c44886270002 0x203413187e2804b) (w 0x213413d802d19ea 0x241434f88fb0c76 0x2ce42f2867b0ce2 0x264c42340df987a))))) (q (q (q (q (w 0x54e550850b0fda 0x6340a384790a81 0x224c13d8279019a 0x23bc00481530d1a) (w 0x37c2838a2d12be 0x46c1698025091e 0x2e2459c81a3023e 0x16342fa85f70502)) (q (w 0x104c00c8c3d0632 0x224431380010c1e 0x9600c807b001e 0x10041e0851d0df1) (w 0x37e4d984b70966 0x67a054c0a900dd 0x2e2408d859701be 0x183c20980190b1a))) (q (q (w 0x3c44886270002 0xca00cc025083e 0x9420f8019055e 0x27ec5c484130b2e) (w 0x189c00780010c1e 0x45c4899e801f 0x1f9a000c00f0c4e 0x10a408c400f961e)) (q (w 0x19ac07440199046 0xce182831a804b 0x2206fc3a916f9 0x231a08cc5bb0b7a) (w 0x251c4cd411b89da 0x1b6a08fc7f31976 0x2e4429e41538522 0x2cdc0f2415b91ba)))) (q (q (q (w 0x27f44ea415d859e 0xc5400441738a06 0x18744a18037032f 0x147428f806e806f) (w 0x83601a8128836b 0x110c0088077174d 0x28d210bc4e70023 0x4106801502e2)) (q (w 0x8360c8894082e3 0x440da86f904f9 0x207210ac21500ee 0x2ce423080ab01ba) (w 0x29c64e857d15f6 0x18a425a837700de 0x29e00a84350012 0xdf406acbef01a9))) (q (q (w 0x6640d680a700ee 0xa0421a853d0a76 0x20bc1bc885880ef 0x40c00881450a1a) (w 0x6d428f85e9002a 0x3104199872c814f 0x11840558ac5018e 0x12ec59a8a0e818f)) (q (w 0xc740638ae506ae 0x17a428e81b5014e 0x10d400a887700ee 0x17e4140800111e2) (w 0x5404d407782e2 0x1e44bd409b91e2 0x1de0b8809b00ee 0x31c115838d0291)))))) (q (q (q (q (q (w 0x1e6c11b818b0632 0x14f42f481b510ee 0x1e40cd873f1766 0x23c421a8001002a) (w 0x1dc0b885f90502 0x2410b80a6818f 0x10641d040a7836a 0x3761b885430362)) (q (w 0x1182081c319028d 0x51e037843513ea 0x32e61e80cb0e59 0x1edc0658995105d) (w 0x15f42cd8301148a 0x21dc0a383890bae 0xdb403780150002 0x14ec0c68199035a))) (q (q (w 0x374053820d0a7a 0x23c421a8077018e 0x1de0b885f90502 0x31e61e82c91881) (w 0x4fc06389a709a1 0x21dc4788435028a 0x542e581f30262 0x5c403b85f50002)) (q (w 0x2eb41c68162818f 0x10d42f6801100de 0x4c44788541018e 0x7cc21a81910b9a) (w 0x5c403b85f50b96 0x6c429c83a0818f 0x17d42fc85cb018e 0x41410a40c780ee)))) (q (q (q (w 0x12e45f88bac8197 0x66406584350022 0x32e1c085fc8023 0x22e3f9808b10b1) (w 0x37640e8381110d 0x44269808b0195 0xfca008c015031a 0x26c008854101aa)) (q (w 0x21dc2d68131018e 0x23c421a8001002a 0x1dc0b885f90502 0x16bc2d680a68023) (w 0x622008c0770022 0x7040df83650472 0x22e1508b3a80ef 0xb842ff857f18e1))) (q (q (w 0x22c34c869b122a 0x21dc67e8001002a 0x5440e80150002 0x22e0088171031a) (w 0x2a540c4805d036d 0x4c42a1409b8366 0xb840a8804c814f 0x8b43f9881d01ba)) (q (w 0x1dc2f9809b037a 0x22c1b28cfd10ee 0x10c2448001002a 0xd40b88011091a) (w 0x13600a8be68023 0x97a03bc14511a9 0x8fc506408b9292 0x131c467409b85c2))))) (q (q (q (q (w 0xcbc44b40c78c1e 0x32e250849d0222 0x13a04dc2890135 0x7e400640d58d0e) (w 0x48c47e84bd0186 0x37612b8258801b 0x1ba082c9a10fd5 0x1f92091c7710f26)) (q (w 0x51e4258821125a 0x1f8a0a4c3051259 0x30e4238899901a6 0x1b4621836682c7) (w 0x236046806e80db 0x1ba04ec09d00dd 0x28c03741718872 0x41e083806e8147))) (q (q (w 0x1ba080c10100dd 0x30c03740fb81f6 0x30e21b817080df 0xe520b8c5b513d9) (w 0x10f409d4189806a 0x4262da81088277 0x84a0c5c0150411 0xa0c07541918a22)) (q (w 0x58e233816281d7 0xec2065c01b0195 0x18cc317865b061e 0x147c6194199848e) (w 0x151c413419b8a3a 0x6d6367835e8363 0x1354417890f1045 0x3d41f6822e837f)))) (q (q (q (w 0x24408888f909fa 0x207c0df84a1093a 0x1d3c224834f06a2 0x1cc436786b70de6) (w 0x2084211872d0e4e 0x44631289108123 0x140426a8823105e 0x171c41087e102a2)) (q (w 0x20ac39886f30d9e 0x20ba0dfc72d0aa6 0x6fc41241c1802a 0x31020dfc81f0382) (w 0x20b409488250122 0x2984000882712d6 0x190c3af4091905e 0x244400c41c189aa))) (q (q (w 0x24431283ad171a 0x31144178015104a 0x24627a806e8033 0x20b20f9c4290725) (w 0x7e600c80010112 0x29640df8b8d1879 0x1f8409687330642 0x44168c3f1016)) (q (w 0x33ec405412d83f2 0x4b441080190112 0x663f08001105a 0x2b8a096c0b502a5) (w 0x15fc3f64095812a 0x6fe2bf883882a7 0x214a0fcc57f108d 0x92414e42098afe)))))))) (q (q (q (q (q (q (q (w 0x84e2bf8864841b 0x8562148c8508dd 0x85e09887b30a85 0x94418a82d3162d) (w 0x1b4c30084a1164a 0xd6c26a84290e46 0x24542fd8381002a 0x8664b087190dba)) (q (w 0xe0410ec5ab117d 0x1c841908a5118b6 0x17ec10c820912c2 0x1c6c0a9421982a6) (w 0x54411383268457 0x134c30f830302a6 0x1bcc146857d0456 0x4c439083210e3e))) (q (q (w 0x17ec1c089610432 0x86614081488263 0x189401b83fb0299 0x298410c8152806f) (w 0x18942e980370032 0x17ec0988bcd0afa 0xe02098c5fb0702 0x4c62fd81310b56)) (q (w 0x84a10cc5b30ba9 0x89e2a382138262 0x25b2115c4ed0621 0x1524109422d875a) (w 0x67626a819c8427 0x1894629811b00d9 0x7b61b581ec80db 0x2434104819d13bd)))) (q (q (q (w 0xd6c2118213037e 0x189409884470252 0xe042fd8227179a 0x2e341c041318bf6) (w 0x84c0df813103f2 0x54c2fd8227179a 0x54e0cb861c8263 0x91c00c41978b62)) (q (w 0x6fe62e8a4e833b 0x29c41538a611039 0x186c189822a83f3 0x103c27e42098c32) (w 0x44c435422789ae 0x1ba117c5ef0a8e 0x18e212cc51d0a3e 0x1014447425b8216))) (q (q (w 0x223c03b888c84bf 0x9ee11f865c84cb 0x48c0f0888b0495 0x7ec2bb427d84a2) (w 0x6416d805684ff 0xd8c450886a80af 0x22443b428986ba 0x17b2148cb050002)) (q (w 0x26c404429b81ba 0x443b8291103a 0x182c212860e8523 0xa745bb80c6853b) (w 0x143c126865c818f 0xa8626c88f8853b 0x1182021c0430385 0x920e1c35313fe))))) (q (q (q (q (w 0x21c40de8c910076 0x41c291816502d6 0xc0c06e85ed1606 0x34c39b817f105e) (w 0x544140823908ce 0x21dc40e82e10fe6 0x249415281c30002 0x123400a829116ce)) (q (w 0x9621a84bf009a 0x31dc58187c3041d 0xc0c002416596ce 0x59617080dd02ca) (w 0x21640b28c3d0009 0x54417081c3004a 0xa0415287f3103a 0xa44026848d124a))) (q (q (w 0x12fc21a800110ee 0x28c0814025802a 0x17b413484ad06ce 0x1d6c65281550822) (w 0x2a1c28d873519aa 0x9400885a30b22 0xa4421a8b67097e 0xa1402b4025802a)) (q (w 0x29442687f3016a 0x207400088770b6e 0x940948189002a 0x543c84025802a) (w 0x1de25a807680af 0x28e3ce87651101 0x2f92081c0a10909 0x4a641f881d0312)))) (q (q (q (w 0xafc39680011975 0x3f440e41298252 0x122c03d833b023e 0x1ee148884d0252) (w 0x21ac0e0804d10c5 0x25bc41f87f302a2 0x13603d848d088e 0x290207ec291006a)) (q (w 0x4bc14484d3031a 0x10d400889a705fe 0x1cdc0ee882f004a 0x3f440e800110ee) (w 0x25bc3f9883f009a 0xa4403d8447091a 0x1abc3b78a248023 0xbf41de868f0536))) (q (q (w 0x2b1417f82e1096e 0x21dc4788acd103a 0xa2c05580250002 0x10d422f82910022) (w 0x1363f980250022 0x17c15289250085 0x544075881d018a 0x20bc50783b50fe6)) (q (w 0x10d422f80ab009a 0x10e1488011004a 0x13614889330775 0x21dc02687991039) (w 0x3ae055807b8002 0x5dc22887c904f5 0x7c411986830d0e 0x8fc190808b0652)))))) (q (q (q (q (q (w 0x1439387330616 0x2b414a82e10db6 0x13403d8151103a 0x1e9402188630fe6) (w 0x443b81a30eda 0x16141e940438522 0x1a1432b8631081e 0x8cc06f83490d06)) (q (w 0x10cc19481f108c2 0x2164185830d0642 0x22c05987310e66 0x1ec68081dd000a) (w 0x1e943ec886301d6 0x10c43881a30eda 0x44170829502a2 0x1fcc11f800110ee))) (q (q (w 0x32e422f40058522 0x14012843508ba 0x23c40088043103a 0x2072002c2910022) (w 0x62c0cf811f11e2 0xa440008005109a 0x8bc43a40058022 0x141604011800a)) (q (w 0x1c2804025907e 0x10e0028a6e800f 0x1ea2026c0011559 0x20403e81a90532) (w 0xa4c54c407b82f6 0x1ec170863d0d66 0x1343ea812f031a 0x1343ea80890f62)))) (q (q (q (w 0x56454c404d955a 0x2a203dc2e10526 0x1ec3d8407d819a 0x15fc00087d50112) (w 0x11432680010faa 0x124030806300ca 0x136556804d008e 0xda203dc35308b9)) (q (w 0x114024804d0a96 0x184031804700ca 0x2061708a98809b 0x75a056c2a30f51) (w 0x1bcc5d540b389aa 0x2b605685f10e3e 0xa943d8873d0101 0x43e840818502))) (q (q (w 0xa0c23a40df815a 0x2eac39c86ee81d7 0x1ec206fc0df0faa 0x2b43e880df006a) (w 0xda206fc04d0f5a 0x11402480df0a92 0x184031804700ca 0x27c43e840458f72)) (q (w 0x1f440408045015a 0x11602687ad015a 0x1f4402280010fa9 0x2cc0b94045815a) (w 0x1f0403f80830852 0x1160eb87a9008a 0x992023c22b15b5 0x1f7a024c53b04be))))) (q (q (q (q (w 0x1fc426a8035042a 0x12400a87e70fd2 0x14ec1ae81db008e 0x2042026c5b50a36) (w 0x1bbc48a86db006a 0xe7c17d406183e6 0x76c02381f300c2 0xc0c5dc4061809a)) (q (w 0x54452080eb09a6 0x18c01a881280c7 0x54030884f068e 0x14f40c681db008e) (w 0x16d428d853b06ba 0x7cc4304061809a 0x54026806110ae 0x16d402481db008e))) (q (q (w 0x442f40478a36 0x13612483088093 0x17c2030c6250f49 0xac0168151145e) (w 0x1962ab877880c7 0x33f43c4823f01cd 0xb44e7877d1222 0x1dd4030802f0056)) (q (w 0x184486878500ca 0x15e02b87a4805f 0xb40a8828b01d1 0x1bec02b402b8056) (w 0xac3ba402d805a 0xb43c6402b8cd2 0xae015863f005e 0xac3ce82a300c5)))) (q (q (q (w 0x108c481402b8eea 0x15ec200826e805b 0x15e123882a805f 0x1864158bf31009) (w 0x186c168813f06f5 0x186030886680c7 0x64a032c5531079 0x114325407f808a)) (q (w 0x20e02286308103 0x12a056c0450c9d 0x114033404b808a 0x11432840678056) (w 0xac32b40b38056 0x11443f40df808a 0xac31540e78056 0x3f6015863281d7))) (q (q (w 0x3c6015804501e1 0x18d208fc02b0c5d 0xac3e441298056 0xac02286b8827f) (w 0x566015826282ab 0x596022802b1129 0x63a013c02b004d 0x11406b41738056)) (q (w 0xac02280ca81af 0xac02281988197 0x11602280a282ff 0x202015c02b0099) (w 0x3ac040404d81be 0x28e16f8bc88103 0x204206fc11710a1 0x5442f400f801e))))))) (q (q (q (q (q (q (w 0x45e42a887509aa 0x17b20c4c0570cb9 0x54002418b82de 0x64e09885fc831f) (w 0x6663f581f310b5 0x67e033868b0465 0x2c612280b10011 0x117a0d4cc171959)) (q (w 0x16c420b41bd80de 0x13b459641c180f2 0x14e02980c28387 0x21520ebc48703d9) (w 0x9fc0f141db888a 0x9cc1fd820283db 0x20ca0f8c62511a6 0x1fba107c7e30e6e))) (q (q (w 0x16b40a1421593b2 0x50e4a0863911ce 0x8be03c80750489 0x1e5a122c54710b5) (w 0x1862124c77300ee 0x65e00c8c53032e 0x178c4f88281051d 0x6d44ce844b109e)) (q (w 0x124430425f816a 0x97e2f7825f04c7 0x98a132c5ef0091 0x97c41a8a1d036a) (w 0x289a05ac0b50bde 0x2d440981b5806a 0x142446089da84bf 0x299c2238225054a)))) (q (q (q (w 0x97c41a88f10916 0x216a12fc0b51026 0x2d4409825f006a 0x2d605a8813075a) (w 0x1fa405a826510c1 0x24c40da8834816b 0x120dac0b51086 0x134c505425f8c4a)) (q (w 0x7740a88737032e 0x2184488884f05c2 0x1fa40da88130002 0x2d605a884304be) (w 0x1244308089099a 0x26c3ff41978bde 0x21840cb8813016a 0x1ca2024c5ef0092))) (q (q (w 0xe8a05ac2e303de 0x4340ea41978836 0x131447e84bd16fe 0x6d62638890821b) (w 0x35a0eac3751435 0x1c6438b81fd1126 0xc542d880b081af 0x122058c61d0c32)) (q (w 0x77626a8005002a 0xa040ee892d0fcd 0x620eec3050bee 0x134c53381dd0162) (w 0x189453341dd831e 0x14320f7c1dd031e 0x133a0fec075062a 0x77c58e857707b2))))) (q (q (q (q (w 0x246212fc0150626 0x11e410b42638c4a 0x98c469811b09de 0x85e31285ab0bea) (w 0x46c30d89f90455 0x33b2131c62511a6 0xcfc425833d033a 0x189400a80491222)) (q (w 0x98c2d2886f0a22 0x187418a821710d2 0x16c42d980090456 0x7c20cec62504c6) (w 0x7c62d58adb045e 0x6740f8855110d1 0x6fa0f8c807107a 0x24640238303047e))) (q (q (w 0x67442b84290c4a 0xeb440d80150092 0x67641e8b4d03e2 0x1fc400a81f30091) (w 0x18940ce890d10ae 0x9bc10f8166833b 0x14f429d837106da 0x59e00a851b0b6a)) (q (w 0xb2a0cec19d10ed 0x72404041018202 0x157c12683ab074e 0x6fe37e865d0aba) (w 0x59a0f8c0010339 0x85c0024167808e 0x1f7c0b286a8842f 0x1bcc225844913b2)))) (q (q (q (w 0x1cb439886cf0d22 0x5402484230326 0x14023821703de 0x111c5444035806a) (w 0x3a023c217000a 0x1034593835d0266 0x1bcc22484fd0692 0x1cb439886cf0cde)) (q (w 0x5402484230bfa 0x22401a821703de 0x11c00281670262 0x1f7c11f8358801f) (w 0x5402484230fd6 0x12201ac00f000a 0xd40028015025a 0x11c66e8810808f))) (q (q (w 0x203201ac1ef006a 0x1b44868b3919ee 0x12421188150c4a 0xd40078005002a) (w 0x46c1158152806b 0x4b6312806d9256 0x8b401ac0470069 0x80a023c00f000a)) (q (w 0x2c4129837b0832 0xcb2099c6251256 0x200c06f8ad70a22 0x19f206fc78b0d36) (w 0x94a06fc0df0e5a 0xf63128059007a 0x6406f894d0b4a 0x7bc1d6825d001e)))))) (q (q (q (q (q (w 0x143128047121a 0xdfc1ce40df806a 0x16940f283e50026 0x186c031841b1652) (w 0x292c0a28b2b05d6 0x944058892b0266 0x11c486804101be 0x3c0028625075a)) (q (w 0x6c227400f806a 0x100c06d401b803e 0xd601586c4803f 0x2b4a020c0670d15) (w 0xa1c52c80ad011e 0xc8438b889303d6 0x1c6434782610e42 0xc92023c28d047e))) (q (q (w 0x1c5c449830d0256 0x9e2031c7210642 0x2baa033c1950616 0x254a058c8490846) (w 0x171c41d40db86e6 0x15dc15d860c81bf 0x16c42c688c90802 0x4ae18a83130012)) (q (w 0x6da099cb7716e5 0x10a442a847f090e 0x54e00a885f083e 0xc6c030818d19e1) (w 0x219c2888b491056 0x2c540a28a1502a6 0x6d44bc82190012 0x2322030c86d0606)))) (q (q (q (w 0xd144c14153958e 0x1842d281ed16ba 0x4cc466801512f2 0x8040da84c71716) (w 0x18647e820503f6 0x76a0b2c90b19a1 0x5ac01981690852 0x2014678818d0342)) (q (w 0x5442f881902ca 0x24642ea85b31692 0x22a443685111716 0x814030891910ce) (w 0x20ac0da88fd0402 0x146c12440618266 0x188c5bc8b3882cb 0x93c0df4167975e))) (q (q (w 0x30c0de41698dc2 0x134c3b18a6682d7 0x212c3918848832b 0xdcc10384848343) (w 0x6f615187e8836f 0x216c024854710bd 0x217c38d87e8837f 0x1a2433341db8092)) (q (w 0x1fa206cc0d90466 0x67c19141e59342 0x19c2a784db03d6 0x285442d830500c6) (w 0x9040ed84d310c6 0xb54024885f052e 0xc8438b88930d1e 0x1c6455888610e42))))) (q (q (q (q (w 0x2db4421419f904a 0x1c8419082e683b7 0x796024885f03ca 0x7b6024896310bd) (w 0x69404780e301b1 0x1440f583230046 0xc844d28261114e 0x67c031868f1126)) (q (w 0x7b438c87170e42 0x217c14b81e5060a 0xb5412082ad0092 0x36618680e68047) (w 0x38e02481bd10bd 0x1ee061807b02d5 0x4e20b5c6231231 0x22ac5e8816d0452))) (q (q (w 0x14ea09cc5b50a46 0x5b643185b50a46 0x4c1ff81cf04dd 0x56c43185b50a46) (w 0x16d4291813902da 0x204a09cc1bf10c6 0x12442f8baf12c6 0x228c099819e82b7)) (q (w 0x2dc45d786231026 0x4ce024885f02b6 0x218a086c4c70219 0x4e40c941338266) (w 0x38c2f88719122a 0x12442f813310c2 0xffc08182a88267 0x148c29085710802)))) (q (q (q (w 0x138405986e88207 0x124391885e8167 0x188c095861a8273 0x2dec0ed412b8b4a) (w 0x217c311806d109e 0x142c42e415b8092 0x218411f812b02b6 0x8c14b88250272)) (q (w 0x8e431804910be 0x218c0118baf1025 0x4ce09980c28273 0x64a07bc51f01ed) (w 0xc84528882512ba 0x17c438c8721122a 0x204c024885f0fd2 0x218401180e30266))) (q (q (w 0x12442f82450272 0x2184001889c81c7 0x4ce2be83c50b12 0x8bc08e815d062d) (w 0x90c0b282550216 0x285448c82f51712 0x1ffc31185ab01ee 0x151c2aa883510b6)) (q (w 0x218c024885f0aa6 0x38e07180231026 0xbbc19283051049 0x8c40980e305a6) (w 0x1c8419081510546 0x12442f87e90d6a 0x14141f880b281c7 0xc9c10880cf13b2))))))))) (q (q (q (q (q (q (q (q (w 0xc144538051123e 0x204c0718251104a 0x224c0a882a30046 0xc8438f86f30e2e) (w 0x217c3f486b50e42 0x154c00340b38092 0x17f4099804b0d92 0x1d6443089b5016a)) (q (w 0xa8c011881310c6 0x1bcc38c891502a2 0x1ad439083210e3e 0x2cc024885f0fd2) (w 0x12620a84fc8047 0x14d2025c52300d5 0x8e4105406b8106 0x15614b80548107))) (q (q (w 0x9840a8814f0175 0x199441782d5009e 0x10bc21886870252 0x1c643478423027e) (w 0x21aa059c7210642 0x1c5c059865d0a12 0x5fc11381548167 0x21c447180f314da)) (q (w 0x20bc08982d51582 0x5dc0bd80b3187a 0x1c64351801d02fa 0x1c84190871f0de6) (w 0xe9c040401d8be2 0x1443a40818756 0x2d600c882a8167 0xb3a05dc00f03e1)))) (q (q (q (w 0x38e290856901f6 0x2cac1ec83d708c5 0x1baa07bc5710552 0x2d7c59541198232) (w 0x2772099c2a90aee 0x46409981d90576 0x244054814101ee 0x9443c98acd18c6)) (q (w 0x46418a800481ef 0x92c176827d0267 0x3de07b85e70186 0x2a2063c621018d) (w 0xc04060813981c2 0x30c07b82bb0aee 0x31c18a813301ba 0x11642fa40c7800a))) (q (q (w 0x2a4060805f07d2 0x17d2054c0c301c2 0x15a4054813908ae 0xfec06382cf03b2) (w 0xa6c06e82090c32 0xc4c00481330186 0x143128005062a 0xefc200894c8153)) (q (w 0xb3c000800504da 0x37414d80a90ae2 0x2a606180f7031e 0x1418a831306cd) (w 0x15e2060c0a90772 0x1484060857b01a2 0x2a605487930586 0x2f6c2dd802f1299))))) (q (q (q (q (w 0x148c009818f000a 0xe2054c0a903c2 0x464137802f129a 0xb143c98523027a) (w 0x2a41638acd086a 0xe420088d2805f 0xcdc1ec84628073 0x230c2bb8039077e)) (q (w 0x27407d813d0232 0x1e4c01780c3020e 0xbe05482c7058a 0xbc00286250c35) (w 0xbc2d28004805f 0xe62f480e2805f 0x7bc42089df0fc9 0x67400785b7044a))) (q (q (w 0x14096802f0002 0x1e0c03988a4805f 0x150a04ec51b03be 0x29842ed8405035a) (w 0x314c0a680370406 0xde2d58adb0c4a 0xb3432f850b0fd9 0x2642054c66f0852)) (q (w 0x2240ce40c18262 0xde01b80048113 0x662063c12d0009 0x31c01b8851002a) (w 0x58a068c549000a 0x2e3421485fd147e 0x17bc05980150046 0x7bc0178131006e)))) (q (q (q (w 0x3860638001033a 0x3444198b8d0165 0x34607080c70bde 0x34401b80bb17b1) (w 0xeb434e880e81c3 0x67406385b7044a 0xdc0708a2d000a 0xbc0ce813101a2)) (q (w 0x74a017c0bb0002 0x30434c403782c2 0x7c40178019115e 0x17643bb88c28183) (w 0x8ac110821b0856 0x281c30d84330912 0x253431285a5007a 0x306060803d805e))) (q (q (w 0x204414181490fcd 0x1ff400083ad033a 0x444060802f0032 0x77455883848183) (w 0x640008625033a 0x540118429005e 0x2260008088818f 0xbc00c8305028d)) (q (w 0x12068c19d001e 0x2e34002403d807a 0x2bba01ec03d01c3 0x40ce80d1001e) (w 0x34201ec03d001f 0x3463c5800101c2 0x1f941128a75078d 0x344152893113e2)))))) (q (q (q (q (q (w 0x125c01e8089005e 0x25b40c780230176 0x1cdc428403d8112 0x5401140898fd6) (w 0x141d6803c8177 0xd8c0638028807b 0x83c04480c10852 0x8c5c686950912)) (q (w 0xf40178019002a 0x140078001033a 0x2a41908a088053 0x84c301872d0e66) (w 0x30fc00c8b39041e 0x54011803d005e 0x18944888b8d02ca 0x40ce8029000a))) (q (q (w 0x17c40594001801e 0xbac0e882a8800b 0x3cc0778080801f 0x43b2882b10da) (w 0xa600089888033 0x212a017c0dd0201 0xf600a802311d6 0x1272044cbb70bad)) (q (w 0x8c42a8429022e 0x2a3a054c001002a 0xa340e340c18002 0x134c30c40c78002) (w 0x186c1ec81e281a3 0xbd430682f70006 0x1634311812b0b4a 0x14844c18b688007)))) (q (q (q (w 0x8040fd815316ba 0x169400a812505f2 0xb64001858d0256 0xe2c6889d0c46) (w 0x1cb433782cd0fdd 0x5401185fd10aa 0x400188730afa 0x8ac30a8a3c81c3)) (q (w 0x237401c857a81c7 0xb3c07684a5074a 0x21241b780de81e7 0x15a42b581230816) (w 0x187c18f80f303c2 0x8fc40c8b2b01c6 0x8f4070806d0b9e 0x163c46185a51636))) (q (q (w 0x1c9c35b872d0d9e 0x54011857d0bfa 0x37e000800310e6 0x5f40a8813f01a9) (w 0x26c354817302ee 0x2cac04dc8191692 0x108c2f1876505a6 0x386000842f0862)) (q (w 0x178c3b28c690135 0x421784310846 0x13d401c85ec8137 0x107c070809b04a2) (w 0x38608780150046 0x27604e895f0011 0x14244338507117e 0x1ccc19080e101be))))) (q (q (q (q (w 0x15f42fe872d0d22 0x230c2c78873002a 0x3ce00085a50006 0x215429d835d08dd) (w 0x3cc00085a5022e 0x37c283850910ce 0x1a44337832101c2 0x21cc2fe872d0e66)) (q (w 0x230c2c7857d0006 0x842fe40df8002 0xc4b2806501c3 0x3ce2d280df0afa) (w 0x6e452180e110ad 0x3cc18f861f09a6 0x54011853b06ba 0x37c2be80030b4a))) (q (q (w 0x3de0708c2c81e7 0x37c2be800301e6 0x21a41a580d681e7 0xfac2f8876910ae) (w 0xc0c18f8b4901c2 0xe407d82d11656 0x148c290851b0ad2 0x5401180f30bd2)) (q (w 0x163c461857d0006 0x2b2a06bc00101be 0x2cac5b28ce719e2 0x15a401c80fb05a2) (w 0x17a429185210a36 0x230c06f858f0006 0x406b806d0ba2 0x151c04e88688073)))) (q (q (q (w 0x37c00180150072 0xe606b85a5117e 0xe204ec51b0139 0xe62be80df01c2) (w 0x21cc415892d0fdd 0x121c57d40d78002 0x35a06fc45f08c6 0x20aa070c0c701ee)) (q (w 0x264438d86af14a2 0x187c26984ab18ce 0x38600080e10606 0x382079c5470fd5) (w 0x1694001857d0072 0x3de2148b1a81c3 0x1cc09787d311b5 0x542c8803901c2))) (q (q (w 0x1f4c02e81788073 0x146c2ba8015025e 0x1ce01c81710b4a 0x65a00fc01f0a75) (w 0x2240d781230922 0xbc02d826d07aa 0xc7c19b8b5101ba 0x256429d810906da)) (q (w 0x146c001801512ca 0x1e0c2d2804b02e2 0x7c000803900e6 0xe42d2851b02e2) (w 0x7c45f809c803f 0x7e2d2801500e6 0x20143f7829f01ad 0xbe18187dd0002))))))) (q (q (q (q (q (q (w 0xba02dc3f70381 0x169430f801f0006 0x9a402d402f8456 0x16e01c85a50ae6) (w 0x1d140fc89f7157d 0x16c2f485211866 0xc7c1038485019a 0xe4001802f0096)) (q (w 0x8ac30f8303003e 0x702017c0010b4a 0xfe42bb85d703ee 0x16e01c85a507fe) (w 0xd040fb89690bad 0x15cc2bb81e30bce 0x187c18f801f0072 0xf5420b40738b4a))) (q (q (w 0x540398b5100ba 0x16c00481410072 0x1694115861f005e 0xefc1ea85d6805f) (w 0x2f5c10d8bf90a42 0xe42d280150626 0x1caa02dc02f00f2 0x1bcc19089ab0e92)) (q (w 0x19f416b87310e66 0x21cc41588050fde 0x187c26980390fba 0x16c2d28003003e) (w 0x180443940738002 0x128c35f87310fba 0x17a41d2860901da 0x25442ba857705a6)))) (q (q (q (w 0x187c269807303be 0x54011802f00b6 0x7c01c80030b4a 0x324251402f8002) (w 0x15dc0768601074a 0x38c0ef860905a6 0x16e00a80230456 0x852039c0010429)) (q (w 0x22600087310de6 0x1ac27e80270de1 0x142442484230a92 0x43b280ad07d6) (w 0xb1c03e80e4813b 0x15dc05e81510cda 0x40c04687ef0de2 0x48c3c9809100e6))) (q (q (w 0x2b4331809d088e 0x162c16982e50b12 0x8c04486010bfa 0x81c12e88670eca) (w 0x7c025861f063e 0x54036825100b6 0x1694001803910e6 0x3152039c0c70002)) (q (w 0x49a03ec001003e 0x2841d9805f1656 0x132420580871866 0x2cb420c813b090a) (w 0xc7c03e883b06de 0x81c03984d30c3e 0x5402588bf193e 0xbc01c80030b4a))))) (q (q (q (q (w 0xc43981ff0002 0x53c06a40738002 0x5dc0be809b027e 0x2d2411f846b0cbe) (w 0x206443385090eca 0x31a4300872d0d22 0x31a448986af0002 0x54011887300e6)) (q (w 0xbc0d1801f0006 0x7c08a80738002 0x41440a407d8006 0x151c36d8814810f) (w 0x1c640434089922a 0x7c0398c2d0112 0x21e03985470006 0x70c03d825f0011))) (q (q (w 0x1ee45f804b090e 0x27a044c54700e5 0xecc1f4840b0716 0x9c40d985d6811b) (w 0x246595825117f6 0xa6c046805f017e 0x169401c804b040e 0xbc03e8087193e)) (q (w 0x13b400a80030992 0x8ec1f48090811b 0x11fc1b783ff1866 0x12c103808d046a) (w 0x5400184c909da 0xe403e8087005e 0x125423e402f8b4a 0x13b4017841907f2)))) (q (q (q (w 0xe403e804b040e 0x1b92017c0010b4a 0x3b402d803d149a 0x2430f860909a6) (w 0xf612888bf063e 0xbc290887b03a9 0x1b40398003007a 0xe403e804b040e)) (q (w 0x20da017c0870b4a 0x21c017807b0112 0xc2d2807300fa 0x5d2001c01f0072) (w 0x4433885109aa 0x19ec35f84a0805f 0x29a42148099012e 0x21540f987ee8073))) (q (q (w 0xbc2a3803d8002 0x540118003003e 0x219a00ac0b30007 0x43f7401f8002) (w 0x12e0008818805f 0x215202dc0011091 0x441d40738002 0x1f6000887280f7)) (q (w 0x1242043c00110d9 0x43b240898002 0x2460008804811b 0x31a204bc0010555) (w 0x45e640998002 0x27600081128137 0x11204fc0011525 0x403840458002)))))) (q (q (q (q (q (w 0x15e000805680e3 0x622050c0010e89 0x408b40ad8002 0x2fe00081a0817b) (w 0x182058c0010161 0x400e40618002 0x7661d80b28003 0x43204ec0030139)) (q (w 0x131457c40c984ae 0x35e28e8ba281ab 0x8a02ec05d177d 0x10ec01140dd886a) (w 0x38e271802281c3 0x8a072c4e70045 0x12f401140fb8982 0x3fe07f80228203))) (q (q (w 0x8a081c4c30045 0x12cc0114105820e 0x41e24b84f68047 0x42638c81690e2d) (w 0x12a086cb470095 0x64c40d410f8be2 0x245400181670223 0x12c146810f0e32)) (q (w 0x245400181108227 0x12c146810f0e32 0x3ac14e80f48223 0x2e41d586610ce6) (w 0x1c6c24e84a115be 0xa840888a1509a6 0x44c407802d0126 0x1c5c38f86dd0de6)))) (q (q (q (w 0xc40b810f0e32 0xa3408687470176 0x1292016c5e30096 0x178c2f085610562) (w 0x12a05cc6ff0dba 0x1cfc0fc40f58aa6 0x108c4078bb10b82 0x2a8408787190dc2)) (q (w 0xa3405d8bb506e6 0x3d4406802d0096 0x2a8437040f5821a 0x10a42f887190006) (w 0xa3405d80f51022 0x552016c02d0096 0x1b7437088eb049a 0x3d41d5849c81eb))) (q (q (w 0x93400c40f58dba 0x2b7c0404019816a 0x3b400c81fd02ae 0x8f435b849d11d6) (w 0x14a40d38ced0d96 0x23436c86ef0072 0x160c2858467017a 0x2405d8429010e)) (q (w 0x7f200cc5b30b62 0x24c06580ed02ae 0x1124475823d016a 0x1b7437080f5138e) (w 0x10a4043808d11e6 0x16c400480190176 0x142c23380bd0b66 0x6604385830b02))))) (q (q (q (q (w 0x8bc00483fb0ba5 0x15f4233861904aa 0x1bbc46240938c46 0x2d418b80f51742) (w 0x1cc104861b04aa 0x142c046857d0126 0x108c31185830b02 0x24e31180d10176)) (q (w 0x1b402b852919d9 0x142c049801900e6 0x108c043809b0c46 0x18432c40198176) (w 0x188c00c805b1146 0x13200cc09b0afa 0x2ca026c14f0296 0x155c03d40198032))) (q (q (w 0x39407180088127 0x32e06689cc8137 0x3c0cd809b00e1 0x147402f810500ba) (w 0xe642f6810301f6 0x3e070808504a2 0xde1548b37006d 0x1be202ec32b01d5)) (q (w 0x3dc03940858672 0x34628f89e48137 0x18e45d885c10215 0xc84051804681c7) (w 0x362023c2970e42 0x136407340a38616 0x1844062889081b3 0x3ce15180f281cf)))) (q (q (q (w 0x278a07acbaf0165 0xbc0398429017a 0x9c40c0809681ef 0x37e21980de81f7) (w 0x282081c4d510b1 0x3d2082c275030a 0x60c082410d82be 0x2ebc086410584ea)) (q (w 0x43e5c38500821b 0x43a088c8910c21 0x39c08081038206 0x3d44b0871f0de6) (w 0x2452588f48227 0x1bc1b581d70832 0x944064800d0352 0x31406a805f090e))) (q (q (w 0x9640a14009836a 0x2d5c0838482801b 0x79c1b5807900ea 0x99c0c5848700de) (w 0x8e40418cb70376 0x17c21987dd030a 0x3d4004800d018a 0x39c08081b501aa)) (q (w 0x2e02004c10d0226 0x362f580c301f6 0x6040d585430a55 0xe4413a8271012e) (w 0x117c23183530716 0x240888187001a 0x1bcc081400d821a 0x3d406385f10e3e)))))))) (q (q (q (q (q (q (w 0x41202fc00d0202 0x121c23083530722 0x3447e805300be 0x445d7810d0012) (w 0x9642f64009975e 0x3d413b87f2801b 0x241778c3d05a6 0x2e6c2424009975e)) (q (w 0x2dfc1aa819480a7 0x8c07f811105e2 0x43c080800909a6 0x17e11f86e08047) (w 0x21c2037c4290a16 0x8c037c06f0022 0x1c6440e802510b2 0x74002871f0de6))) (q (q (w 0x18e42e140238012 0x1fcc38d80b309a6 0x8e01280b30046 0x21644b1806f0e31) (w 0x374219881d0166 0x102011c0090046 0x1404027830709b6 0xb543f98151159e)) (q (w 0x302c0d1885911c6 0x1c84190871f0de6 0x1c6434780b300aa 0x7440e882f000a) (w 0x402020c009014a 0x104243845f0002 0x98405580b3134a 0xb5400287190d1e)))) (q (q (q (w 0x29400e881d105e 0x406e40418012 0x1c6434789a50082 0x74052882f000a) (w 0x94011881d0166 0x13428240018012 0x765bd8000800b 0x246450a80590735)) (q (w 0x400e80238c46 0x24040da8ba0804b 0x36c06b835703d2 0xc5c16988cd0f66) (w 0x16ac451894504aa 0xa3401686231232 0x2400084331672 0x23c0bf4041803a))) (q (q (w 0x1bcc1138261135e 0x1a8c1068a6d1126 0x1c7c03180470d1e 0xb542f887190e2e) (w 0x960208024809b 0x13a020c14f0129 0x1a1c16a87210642 0x4a433280410be2)) (q (w 0x10c42178177027e 0x1b8402a89a504c2 0x90405d84470d1e 0x6c401682d50aaa) (w 0x17c438c868f11da 0x4001802d145a 0x94004828d003a 0x42c11b83e0804b))))) (q (q (q (q (w 0x16ac01189450456 0x21202ac623142a 0x117c23184871662 0x27ec07b843301be) (w 0x228c03088cd0cb2 0x2405a80bb0c46 0x60128001003a 0x1bcc113803102fd)) (q (w 0x11c218842f0d46 0x13438c871f00c6 0x2618282d50be2 0x229a00ec42314f9) (w 0xbbc3064025851a 0x11e0fa802e8063 0xbbc44880ff1601 0x3e0708399001e))) (q (q (w 0x1c6447985c70091 0x1912024c71f0de6 0xfc1ae83dd00ba 0x34c07484730076) (w 0x68c3f9808902a2 0x24d438b863f0eda 0x20fc42c833b0e3e 0xcec10685530086)) (q (w 0x142c38c8017051a 0xee000884d10e2 0x14406681b702bd 0x40078399105e) (w 0xa3426987171126 0x32c3f9403f81c2 0x154c41f8373090a 0xec070803f103a)))) (q (q (q (w 0x1c7c49a8001109a 0x5643f9403b89a6 0x1a3c479876d0aa6 0x155438f89350e32) (w 0xee01d85c2807f 0x18fc19d897110b1 0x39405340438e2e 0x484066818d00e2)) (q (w 0x3c1b9882f00a2 0x154c41f804301c2 0xec38b88930002 0x2132007c28d0b86) (w 0x3c40e8001007e 0xee3628006801f 0x1db43f9802b02a2 0x743708449069a))) (q (q (w 0x1bcc00784230b8e 0x142c38c871f11e6 0x2584000884d10e2 0x1d4c015400f8166) (w 0x44007402b8bc6 0x1c3328230801f 0xac1a686c50252 0x1b84379801d0892)) (q (w 0x46479820d002e 0x1b43f282cd1081 0x400786230176 0x20c406d8844802f) (w 0x1b8419d85530a8e 0x20840128247031a 0x1c5c449863f002e 0x414685f10e32)))))) (q (q (q (q (w 0xda00bc00f0a16 0xc44488c05023a 0x965c482ef04a2 0x1c6438f80111205) (w 0x142c3a58961051a 0x422008c4230aa6 0x1c30c814f0b3a 0x1c7c02486f309a6)) (q (w 0x2e41d4801d0aa6 0xd3412680fd0d8a 0x142c370824f0892 0x2ec21188f30036) (w 0x258438c88f30f5e 0x2ec21186230022 0x4612e8017001e 0x141c51680f90045))) (q (q (w 0x91c38c88390dc2 0x20a44b084230aa6 0x2ec0008011108e 0x460078623004a) (w 0x460088003001d 0x108c05e89df005d 0x3c05d800100b6 0x36200bc01100e6)) (q (w 0x36c049401b89ae 0x51402a87b30122 0x46c0b58a15004a 0x4400b800f0c46) (w 0x1b2011c00f0006 0x3c00b80258c46 0x2bc03f8032802f 0x644046802f018e)))) (q (w 0x1c0c1a6844b0542 0x195467686cb0dda 0x5c05a8057015a 0x16c2118019010e) (w 0x142400780bb0002 0xc0088023003e 0x11801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072789),(1,2089195),(2,106388423956461716366524420),(3,1585451791888744480),(4,2454436508716420907656810645045252),(5,23622975513),(6,8523355144235311841429),(7,2081021),(8,2072757),(10,1925240),(12,15704457325),(13,215510655131694),(14,186923084324941),(15,15436021862),(16,3121273),(18,140204712845499),(19,15533946492997283233796),(20,16912810108),(22,17114234932),(23,983064),(26,185272138883076),(28,12618014350863969738771),(29,1783618971586068512),(30,14362280027),(32,1243039682212929557),(34,36270652577777240387076114),(35,540483638035890229),(37,12080578612),(39,96725281459813916304801824),(41,571995401465880102207831130262),(42,1148557008704061609),(43,12483231795),(45,14228062292),(47,229254751731765),(50,138551887888505),(51,1396172513092190255),(52,8389091353),(53,24483625881584896529629188),(57,14362280022),(59,127008761438399),(61,13422755912),(62,16912449656),(64,264946674236677399775751061508),(67,15704457322),(69,4611956265194912890916),(70,983045),(76,98964436090941),(77,64682143575892423724458034),(78,1925351),(79,15704457315),(80,815249400364548244),(81,26307313727),(84,1558385673165013066),(86,1860088908739264594),(88,126038338654803130382508082),(89,2080888),(90,12483231802),(93,2089050),(94,14362280031),(95,138552692867125),(96,13422755943),(97,14295916706),(99,57),(104,130857387237539),(109,1148544913002537126),(113,9408879927317589729449),(117,1751936541212688388),(120,225330175238654026754770034692),(121,15436030009),(124,1148544913740849353),(133,77077802691065819533222057),(141,140754602877135),(143,1769950939722170372),(154,30830375736082309643911172),(155,124825059142337090847719446),(159,1787979085415464964),(172,6896781920933711382196289064345604),(181,140204712976574),(200,13355929156956256428111),(201,25503285373),(219,8523395679382079291542),(225,1148536116775346377),(235,968391031833305283),(249,6107619353),(270,1148544913002422431),(273,4612172458870298001482),(298,140754603065503),(301,77077802691061421352493225),(309,1148544913472184495),(348,68727597367349),(358,188022595969049),(399,140201558532283),(400,3547457),(413,14363033683),(456,13020602547),(522,1513254010252525640),(546,124259244089522),(565,169328817643556),(737,17047535737),(739,186923084324937),(754,237501088940082),(799,3383639),(810,233103042428978),(815,231453774987314),(822,3449113),(823,3449175),(839,3416373),(845,3449143),(848,3383611),(859,3383643),(871,3449173),(877,25502392373),(880,229254751731762),(881,3252585),(889,3514721),(897,3481963),(924,27985420341),(929,1531292598487392281),(935,186923084324884),(985,113262516822174),(993,1269911),(1020,13423149177),(1086,37782916629923850497703956),(1097,3383607),(1132,1630371791967707210),(1138,1396182409099395094),(1145,3416405),(1147,25692699203085725853958164),(1151,27918278712),(1154,3547445),(1162,3416445),(1178,3514649),(1182,544989436484976690),(1187,3121493),(1237,193520355377177),(1290,140204712976606),(1302,15705358435),(1342,186922681647181),(1384,25569468472),(1386,1540282755446382662),(1400,68726724976666),(1421,563009333626552370),(1436,12483723315),(1442,109963243364404),(1558,138553901154425),(1582,138554169589859),(1654,441399498229973042),(1662,1474617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5e0be82dd08d5 0xb4011c23f1279 0x3c19d8011051a 0x1dc50a402b8002) (w 0x3c015850702d6 0x2401288208057 0x43a88847047e 0xa34007802d0176)) (q (w 0x36c3fc40098022 0x15408d82550f66 0x188c0b585ab004a 0x17a015c00f0056) (w 0xa342f88719145a 0x9459c40318676 0x17c438c8a2d0dc2 0xc40048423051a))) (q (q (w 0x4008802d0056 0x3c001800f0176 0x2dc16f88f68013 0x28542698046804b) (w 0x16c2118011005a 0x3c05d80090002 0x7c11f80b08057 0x4401680bb0002)) (q (w 0x3c00180870056 0x1ac00240318012 0x24141a88191002e 0x17940128ced0e06) (w 0x23411f80670caa 0x7c21185490a12 0xc434c86ef19fa 0xac0018019010e)))) (q (q (q (w 0x3c008802d0176 0x6004800100b6 0x128a002c4330019 0x47c07880810036) (w 0x192004c42f0862 0x4014400d8002 0x460008c2c801f 0x1fc200bc02d1039)) (q (w 0x1da400781a302b2 0x1a3c47980170706 0x17c438f89350e32 0x5e00b82b90002) (w 0x400b80bf101d 0x1b6c0064017851a 0x2d142f88719122a 0xba006c28d002e))) (q (q (w 0x1b6c39686cf0e86 0x3403e804b00b6 0x443b400d8002 0x6e40e82b9002f) (w 0x96c42b84290045 0x31740078553107a 0x2ec00685ab0006 0x8e000801b005a)) (q (w 0x9656880030325 0x236200dc0230036 0x1ce443440238b3a 0x151c40a88ff0002) (w 0x442b401b8036 0xae000883c8053 0x1f2016c0010fe1 0x6c05940018002))))) (q (q (q (q (w 0x1984020804e8063 0x5dc09f80eb0d0e 0x21f4045817b02fa 0x10c421783210132) (w 0x8fc0c98b1b0e66 0x111c0018019013e 0x2ec025808d001a 0x33f400d80010062)) (q (w 0x6e0108192801b 0x32010c2510019 0x28400640318722 0x16002800c8067) (w 0x4407980250b85 0x4600d809d001b 0xc0c4724017802e 0x6dc0c6861f019a))) (q (q (w 0xb3401480db0216 0x1c5c01588930c7e 0x3c2f880d10aa6 0x16ac05d802d0546) (w 0x360088017001a 0x3404640018002 0x4600680b2801f 0x2200bc1c50abd)) (q (w 0x3bc0e481cd0396 0xb5c1828af10566 0x144405a8057015a 0x64439386b70d42) (w 0x7c2fe872f0e06 0x260068001001e 0xe9c1d580350829 0x1cc437982231356)))) (q (q (q (w 0x6e000800f0bfa 0x1f0c2ce801705a1 0x6c269847f0c3e 0xe0c24381c3063e) (w 0x2ec2fe872f0e06 0x3401784330042 0x144432f80c10002 0x1cbc38181910e5a)) (q (w 0x2ec004801f0bfa 0x4da00bc001001a 0xb4405180cf01da 0x55c0b7811f008a) (w 0x26ac20681d70a4a 0x64439886f30e4e 0x21c2fe872f0e06 0x111400c80bb003e))) (q (q (w 0x70c18f81510042 0x6e000800f001a 0x134c24c80230c3d 0x1c0c0e1831f0036) (w 0x10bc218802f0e5e 0x7c00b85e300ce 0x31c2fe872d0d36 0xc04380190012)) (q (w 0x3400080110176 0xf4006801f0182 0x2600680110176 0x54453e80270075) (w 0x1b3c0438511005e 0x17f439886f30e5a 0x16c2a480bb0846 0xc00c801f0012)))))) (q (q (q (q (w 0x34000800f0022 0x9ac06680528013 0x14041c384d301d2 0xcc071807b0016) (w 0x19b4379821d000a 0x1cb439880730042 0x5442fe81f3016a 0x2405d802f00d2)) (q (w 0x30c00880030032 0xe000800d018e 0x2ec0f9844500e5 0x4c28f8031001a) (w 0x2401780110006 0x2ec0084003801a 0x17f44a385c6800b 0x2e006800100b6))) (q (q (w 0x68c36286e30ab1 0x147c0a88033000e 0x14bc07c802f0bd2 0x2cc005807b0012) (w 0x2ac00e87310de6 0x17f439686cf0e9e 0xc02d80150032 0x1e000800d000a)) (q (w 0x2a401c813515a9 0x1c03980bd0136 0x1c9c059866f0d6e 0x27c2fe800b0e5a) (w 0x2429780150032 0x3c001805b000a 0x1001a 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h63 h64 h76 h91 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1097 70),(R u71 Z1999 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1375,(R Z2220 u123 123),Z3531⟩,⟨Z618,(R Z1533 u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3805⟩,⟨Z873,Z1798,(R u50 Z2759 50),Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4079,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R u57 Z2067 57),Z3291⟩,⟨(R u65 Z405 65),(R u32 Z1393 32),(R (R Z2299 u46 46) u61 61),Z3589⟩,⟨(R u70 Z676 70),(R u32 Z1608 32),(R u121 Z2531 121),Z3864⟩,⟨(R Z950 u91 91),(R Z1850 u116 116),Z2819,Z3975⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4113,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1223 57),(R u121 Z2107 121),Z3339⟩,⟨Z454,Z1462,Z2363,Z3689⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),(R (R Z2644 u116 116) u123 123),(R Z3903 u76 76)⟩,⟨(R Z1002 u116 116),(R Z1901 u69 69),Z2850,Z3995⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4138,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1292 u58 58),(R Z2167 u122 122),Z3412⟩,⟨(R (R Z525 u76 76) u91 91),(R u32 Z1494 32),(R Z2408 u63 63),Z3733⟩,⟨(R u65 Z824 65),Z1751,(R Z2725 u61 61),Z3929⟩,⟨Z1048,(R u70 Z1947 70),(R u57 Z2927 57),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4047 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1103 70),(R u71 Z2004 71),Z3204⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u27 Z1380 27) 32),Z2252,Z3548⟩,⟨(R Z627 u69 69),(R u32 Z1537 32),(R u57 (R u50 Z2490 50) 57),Z3833⟩,⟨(R Z896 u114 114),Z1826,(R u50 Z2770 50),Z3957⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R u71 Z1156 71),(R u57 Z2076 57),(R (R Z3313 u96 96) u112 112)⟩,⟨Z417,(R (R (R Z1424 u76 76) u91 91) u96 96),Z2306,Z3602⟩,⟨Z686,(R (R u32 Z1613 32) u64 64),(R u52 (R u50 Z2553 50) 52),Z3874⟩,⟨Z972,Z1866,(R u120 Z2836 120),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4120,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3353⟩,⟨(R Z469 u76 76),(R Z1476 u125 125),(R Z2376 u112 112),Z3696⟩,⟨(R u32 Z745 32),Z1693,(R u52 (R u50 Z2650 50) 52),Z3908⟩,⟨Z1013,(R u6 Z1912 6),(R u120 Z2889 120),Z4003⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1306,Z2183,Z3432⟩,⟨(R Z552 u44 44),Z1506,Z2422,Z3754⟩,⟨(R u65 Z832 65),Z1769,Z2733,Z3935⟩,⟨(R u6 Z1060 6),Z1952,(R u121 Z2943 121),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),(R u48 Z2016 48),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z373 1),(R u27 Z1385 27),(R (R Z2272 u76 76) u112 112),Z3566⟩,⟨(R u6 Z638 6),(R u27 Z1546 27),(R u57 Z2499 57),Z3840⟩,⟨(R u27 Z909 27),Z1834,(R u120 Z2783 120),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1174 32),(R u57 Z2083 57),Z3320⟩,⟨Z431,Z1445,(R Z2323 u125 125),Z3616⟩,⟨(R u7 Z701 7),(R u1 Z1650 1),(R u52 Z2600 52),Z3878⟩,⟨Z985,Z1880,(R u120 Z2840 120),Z3983⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4126,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1249 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3376⟩,⟨Z481,(R Z1480 u125 125),(R Z2381 u112 112),Z3712⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1710 50),(R u52 Z2657 52),Z3917⟩,⟨Z1032,(R u6 Z1924 6),(R u120 Z2900 120),Z4009⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4161 u63 63),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1318 u122 122),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨Z596,Z1516,(R Z2429 u112 112),Z3760⟩,⟨Z840,Z1778,Z2745,Z3941⟩,⟨(R u6 Z1074 6),(R u7 Z1967 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4060,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R u120 Z2043 120),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z382 1),Z1389,Z2287,Z3574⟩,⟨(R u70 Z664 70),(R (R Z1582 u91 91) u96 96),(R u57 Z2506 57),Z3859⟩,⟨Z928,Z1843,(R u120 Z2794 120),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1202 120),(R u121 Z2100 121),Z3331⟩,⟨Z442,Z1455,(R Z2328 u125 125),Z3651⟩,⟨(R u71 Z720 71),(R u65 Z1675 65),Z2639,Z3897⟩,⟨Z998,Z1890,Z2845,Z3991⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4131 u63 63),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1261 121),Z2158,Z3384⟩,⟨Z496,Z1486,(R u48 Z2386 48),Z3718⟩,⟨(R u1 Z795 1),(R Z1743 u114 114),(R (R u52 Z2672 52) u56 56),Z3921⟩,⟨Z1039,(R u70 Z1940 70),(R u120 Z2909 120),(R Z4013 u63 63)⟩⟩,⟨⟨(R u71 Z313 71),(R (R u27 Z1344 27) u59 59),Z2201,Z3446⟩,⟨Z610,(R Z1528 u96 96),(R Z2433 u112 112),Z3780⟩,⟨(R u50 Z858 50),Z1786,(R Z2751 u125 125),Z3945⟩,⟨(R u70 Z1089 70),(R u71 Z1991 71),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1099 70),(R u71 Z2000 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 (R u27 Z1376 27) 32),(R Z2221 u123 123),Z3545⟩,⟨Z619,Z1534,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3806⟩,⟨Z876,Z1799,(R u50 Z2760 50),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4080,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u57 Z2070 57),(R u120 Z3292 120)⟩,⟨(R u65 Z408 65),(R u32 Z1394 32),(R (R Z2300 u46 46) u61 61),Z3591⟩,⟨(R u70 Z677 70),(R (R u32 Z1609 32) u64 64),(R u121 Z2532 121),Z3866⟩,⟨Z951,(R Z1851 u116 116),(R u120 Z2833 120),Z3976⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4114,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1225 57),(R u121 Z2109 121),Z3341⟩,⟨Z457,Z1465,Z2365,Z3690⟩,⟨(R u71 Z730 71),(R u65 Z1684 65),(R (R Z2645 u116 116) u123 123),(R Z3904 u76 76)⟩,⟨(R Z1003 u116 116),(R Z1902 u69 69),Z2858,Z3996⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4139 u63 63),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1293 u58 58),(R Z2168 u122 122),Z3415⟩,⟨Z528,(R u32 Z1496 32),Z2419,Z3735⟩,⟨(R u65 Z826 65),Z1754,Z2729,Z3930⟩,⟨(R Z1051 u69 69),(R u70 Z1949 70),(R u57 Z2928 57),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,Z2005,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 (R u27 Z1381 27) 32),Z2257,Z3550⟩,⟨(R Z628 u69 69),(R u32 (R u27 Z1539 27) 32),(R u57 (R u50 Z2493 50) 57),Z3835⟩,⟨(R Z897 u114 114),Z1827,(R u50 Z2771 50),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,(R u57 Z2078 57),Z3317⟩,⟨Z421,(R (R (R Z1426 u76 76) u91 91) u96 96),Z2307,Z3613⟩,⟨(R u7 Z691 7),Z1640,(R u52 (R u50 Z2557 50) 52),Z3875⟩,⟨Z979,Z1869,(R u120 Z2837 120),(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4121,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3372⟩,⟨(R Z473 u76 76),(R Z1477 u125 125),(R Z2377 u112 112),Z3707⟩,⟨(R u48 (R u32 Z749 32) 48),Z1698,(R u52 (R u50 Z2651 50) 52),Z3911⟩,⟨Z1019,(R u6 Z1915 6),(R u120 Z2893 120),Z4004⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4157 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1307,Z2185,Z3433⟩,⟨(R Z553 u44 44),Z1512,Z2424,Z3756⟩,⟨(R u65 Z834 65),Z1774,Z2736,Z3936⟩,⟨(R u6 Z1069 6),Z1958,(R u121 Z2944 121),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),(R u48 Z2022 48),Z3246⟩,⟨(R u1 Z376 1),(R u32 Z1386 32),(R (R Z2274 u76 76) u112 112),Z3569⟩,⟨(R u6 Z644 6),Z1575,(R u57 Z2502 57),Z3841⟩,⟨(R u27 Z913 27),Z1836,Z2787,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1186 u56 56),(R u121 Z2093 121),Z3321⟩,⟨Z433,(R Z1450 u61 61),(R Z2325 u125 125),Z3617⟩,⟨(R u7 Z704 7),(R u1 Z1653 1),Z2610,Z3879⟩,⟨Z988,Z1881,(R u120 Z2841 120),Z3984⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4127,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1251 121),Z2145,Z3378⟩,⟨(R u27 Z484 27),Z1481,Z2382,Z3713⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z1721,(R u52 (R u50 Z2661 50) 52),Z3918⟩,⟨Z1034,(R Z1926 u46 46),(R u120 (R Z2906 u116 116) 120),Z4010⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4165,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1319 u122 122),(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨Z599,Z1517,(R Z2430 u112 112),Z3762⟩,⟨Z845,Z1780,(R Z2747 u125 125),Z3942⟩,⟨(R u6 Z1077 6),(R u7 Z1971 7),Z3097,(R (R Z4031 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4061,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R u120 Z2049 120),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z396 65),Z1390,Z2291,Z3575⟩,⟨(R u70 Z667 70),(R (R Z1583 u91 91) u96 96),(R u121 Z2525 121),Z3860⟩,⟨Z931,(R Z1846 u116 116),(R Z2804 u114 114),Z3970⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,(R Z1210 u96 96),(R u121 Z2102 121),Z3333⟩,⟨Z443,Z1456,Z2360,Z3661⟩,⟨(R u71 Z723 71),(R u65 Z1676 65),(R (R Z2641 u116 116) u123 123),Z3898⟩,⟨(R Z999 u116 116),Z1892,Z2846,Z3992⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4134,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1263 u91 91),Z2161,Z3385⟩,⟨Z513,Z1488,(R u48 Z2387 48),Z3719⟩,⟨(R u1 Z804 1),(R Z1744 u114 114),Z2706,Z3922⟩,⟨Z1041,(R u70 Z1941 70),(R u120 (R Z2910 u116 116) 120),(R Z4014 u63 63)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u27 Z1345 27) u59 59),Z2214,Z3460⟩,⟨Z612,(R Z1529 u96 96),(R u48 Z2444 48),Z3795⟩,⟨(R u50 Z860 50),Z1789,(R Z2752 u125 125),Z3946⟩,⟨(R u70 Z1091 70),(R u71 Z1993 71),Z3158,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1100 70),(R u71 Z2002 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1378 27),(R Z2222 u123 123),Z3546⟩,⟨Z622,(R u32 (R u27 Z1535 27) 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3823⟩,⟨Z882,Z1800,Z2761,Z3955⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4081,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u57 Z2072 57),(R u120 Z3295 120)⟩,⟨(R u65 Z411 65),Z1416,(R (R Z2301 u46 46) u61 61),Z3593⟩,⟨(R u70 Z679 70),(R (R u32 Z1610 32) u64 64),(R Z2537 u114 114),Z3868⟩,⟨Z952,Z1852,(R u120 Z2834 120),(R Z3977 u63 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4117,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1226 57),Z2112,Z3351⟩,⟨Z466,Z1466,Z2372,Z3691⟩,⟨(R u71 Z732 71),(R u65 Z1685 65),(R Z2646 u123 123),Z3906⟩,⟨Z1004,Z1905,(R u120 Z2887 120),Z3997⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4153,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1296,(R Z2169 u122 122),Z3417⟩,⟨(R Z550 u44 44),(R u32 Z1497 32),Z2420,Z3737⟩,⟨(R u65 Z828 65),Z1760,Z2730,Z3933⟩,⟨(R Z1053 u69 69),(R u70 Z1950 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4021 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1110,Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨Z368,(R u32 (R u27 Z1382 27) 32),Z2263,Z3563⟩,⟨(R Z631 u69 69),(R u32 (R u27 Z1540 27) 32),(R u57 (R u50 Z2496 50) 57),Z3837⟩,⟨Z898,Z1829,(R u120 Z2781 120),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,(R u57 Z2080 57),Z3318⟩,⟨Z424,Z1428,Z2311,Z3614⟩,⟨(R u7 Z694 7),(R u1 Z1644 1),(R (R u50 Z2566 50) u58 58),Z3876⟩,⟨Z982,(R Z1874 u5 5),(R u120 Z2838 120),Z3981⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4122 u63 63),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1234 57),(R (R Z2141 u44 44) u58 58),Z3373⟩,⟨Z474,(R Z1478 u125 125),(R Z2378 u112 112),Z3708⟩,⟨(R u32 Z751 32),(R u50 Z1701 50),(R u52 Z2655 52),Z3912⟩,⟨Z1022,(R u6 Z1918 6),(R u120 Z2894 120),Z4005⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4159,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1312,Z2188,Z3434⟩,⟨Z580,Z1513,Z2425,Z3758⟩,⟨(R u65 Z835 65),Z1775,Z2738,(R Z3937 u63 63)⟩,⟨(R u6 Z1071 6),(R u7 Z1962 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4057,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1127 7),(R Z2034 u56 56),Z3247⟩,⟨(R u1 Z377 1),(R u32 Z1387 32),(R (R Z2275 u76 76) u112 112),Z3570⟩,⟨(R u6 Z647 6),Z1576,(R u57 Z2503 57),Z3854⟩,⟨(R u27 Z916 27),Z1838,Z2788,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u120 Z1193 120),(R u121 Z2096 121),Z3323⟩,⟨Z437,(R Z1451 u61 61),(R Z2326 u125 125),Z3619⟩,⟨(R u7 Z706 7),(R u65 Z1670 65),Z2632,Z3881⟩,⟨Z989,Z1886,Z2843,Z3987⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4129,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1252 121),Z2150,Z3380⟩,⟨(R u27 Z490 27),(R u32 Z1482 32),(R u48 Z2383 48),Z3715⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z1730,(R u52 (R u50 Z2662 50) 52),Z3919⟩,⟨Z1035,(R u70 Z1935 70),(R u120 (R Z2907 u116 116) 120),Z4011⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4166 u63 63),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1320 u122 122),(R (R Z2195 u44 44) u59 59),Z3443⟩,⟨(R Z601 u5 5),Z1525,(R Z2431 u112 112),Z3763⟩,⟨Z847,Z1783,(R Z2748 u125 125),(R Z3943 u76 76)⟩,⟨Z1079,(R u7 Z1973 7),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4062 u63 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R Z2059 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z399 65),Z1391,(R (R Z2297 u46 46) u61 61),Z3578⟩,⟨(R u70 Z668 70),(R (R Z1585 u91 91) u96 96),(R u121 Z2528 121),Z3861⟩,⟨Z937,(R Z1848 u116 116),Z2806,Z3973⟩⟩,⟨⟨⟨Z161,Z4111,Z161,Z161⟩,Z1216,(R u121 Z2104 121),Z3335⟩,⟨Z446,Z1457,Z2361,Z3665⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),(R (R Z2642 u116 116) u123 123),Z3901⟩,⟨(R Z1000 u116 116),Z1895,Z2847,Z3993⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4135,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R Z2164 u122 122),Z3386⟩,⟨(R (R Z521 u76 76) u91 91),(R u32 Z1492 32),(R u48 Z2389 48),Z3722⟩,⟨(R u1 Z806 1),Z1746,(R Z2721 u61 61),Z3927⟩,⟨Z1043,(R u70 Z1944 70),(R u120 (R Z2911 u116 116) 120),(R Z4015 u76 76)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u27 Z1346 27) u59 59),(R Z2217 u123 123),Z3512⟩,⟨Z613,(R Z1530 u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3801⟩,⟨(R u50 Z863 50),Z1794,Z2753,Z3947⟩,⟨(R u70 Z1093 70),(R u71 Z1994 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1102 70),(R u71 Z2003 71),Z3198⟩,⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1379 27),Z2251,Z3547⟩,⟨Z625,(R u32 Z1536 32),Z2488,Z3830⟩,⟨(R Z894 u114 114),(R u52 Z1818 52),Z2762,Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4084,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u57 Z2074 57),(R u120 Z3301 120)⟩,⟨(R u65 Z412 65),(R (R (R Z1422 u76 76) u91 91) u96 96),Z2304,Z3596⟩,⟨Z682,(R (R u32 Z1612 32) u64 64),(R u50 Z2547 50),Z3873⟩,⟨(R u52 Z955 52),Z1860,(R u120 Z2835 120),(R Z3978 u63 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4118,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 (R u27 Z1229 27) 57),Z2117,Z3352⟩,⟨(R Z468 u76 76),Z1468,Z2374,Z3692⟩,⟨Z735,Z1687,(R u52 (R u50 Z2649 50) 52),Z3907⟩,⟨Z1008,(R u6 Z1909 6),(R u120 Z2888 120),Z3998⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4155,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1298,Z2170,Z3427⟩,⟨(R Z551 u44 44),Z1500,Z2421,Z3739⟩,⟨(R u65 Z830 65),Z1763,Z2732,Z3934⟩,⟨(R Z1056 u69 69),(R u70 Z1951 70),(R u121 Z2942 121),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1113 7),(R u48 Z2013 48),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z370 1),(R u27 Z1384 27),(R (R Z2271 u76 76) u112 112),Z3564⟩,⟨Z633,(R u27 Z1545 27),(R u57 (R u50 Z2497 50) 57),Z3839⟩,⟨(R u27 Z907 27),Z1830,(R u120 Z2782 120),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4089 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1164,(R u57 Z2081 57),Z3319⟩,⟨Z425,Z1434,Z2317,Z3615⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),Z2594,Z3877⟩,⟨Z983,(R Z1875 u5 5),(R u120 Z2839 120),Z3982⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4123,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1235 57),(R (R Z2142 u46 46) u58 58),Z3375⟩,⟨(R u27 Z480 27),(R Z1479 u125 125),(R Z2379 u112 112),Z3710⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1707 50),(R u52 Z2656 52),Z3916⟩,⟨(R Z1025 u5 5),(R u6 Z1921 6),(R u120 Z2899 120),Z4006⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4160,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1317 u122 122),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z590,Z1514,Z2427,Z3759⟩,⟨(R u65 Z837 65),Z1777,Z2739,(R Z3938 u63 63)⟩,⟨(R u6 Z1073 6),(R u7 Z1965 7),Z3052,(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,(R u71 Z1139 71),(R u120 Z2040 120),Z3257⟩,⟨(R u1 Z379 1),(R u32 Z1388 32),Z2276,Z3572⟩,⟨(R u6 Z650 6),(R (R Z1581 u91 91) u96 96),(R u57 Z2505 57),Z3858⟩,⟨Z925,Z1840,(R u120 Z2793 120),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u120 Z1196 120),(R u121 Z2098 121),Z3327⟩,⟨Z440,(R Z1453 u61 61),(R Z2327 u125 125),Z3620⟩,⟨Z709,(R u65 Z1673 65),Z2633,Z3896⟩,⟨Z994,Z1889,Z2844,Z3988⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4130,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1260 121),Z2156,Z3382⟩,⟨(R u27 Z493 27),(R u32 Z1485 32),(R u48 Z2384 48),Z3716⟩,⟨Z792,(R Z1742 u114 114),(R u52 (R u50 Z2663 50) 52),Z3920⟩,⟨Z1037,(R u70 Z1938 70),(R u120 (R Z2908 u116 116) 120),Z4012⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4167 u63 63),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1321 u122 122),Z2198,Z3445⟩,⟨(R Z602 u5 5),Z1526,(R Z2432 u112 112),Z3778⟩,⟨(R u50 Z854 50),Z1784,(R Z2750 u125 125),(R Z3944 u76 76)⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),Z2064,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z402 65),(R u32 Z1392 32),(R Z2298 u46 46),Z3579⟩,⟨(R u70 Z673 70),(R u32 Z1590 32),(R u121 Z2529 121),Z3863⟩,⟨(R Z945 u91 91),(R Z1849 u116 116),Z2818,Z3974⟩⟩,⟨⟨⟨Z164,(R Z4112 u63 63),Z164,Z164⟩,(R u57 (R u27 Z1220 27) 57),(R u121 Z2106 121),Z3337⟩,⟨Z453,Z1460,Z2362,Z3677⟩,⟨(R u71 Z727 71),(R u65 Z1681 65),(R Z2643 u116 116),Z3902⟩,⟨(R Z1001 u116 116),(R Z1900 u69 69),Z2849,Z3994⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4137,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1291 u58 58),(R Z2166 u122 122),Z3388⟩,⟨(R (R Z524 u76 76) u91 91),(R u32 Z1493 32),Z2393,Z3724⟩,⟨(R u1 Z808 1),Z1748,(R Z2722 u61 61),Z3928⟩,⟨Z1045,(R u70 Z1946 70),(R u57 Z2926 57),(R Z4016 u76 76)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u27 Z1347 27) u59 59),(R Z2219 u123 123),Z3521⟩,⟨Z616,(R Z1531 u96 96),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3803⟩,⟨Z872,Z1795,(R u50 Z2758 50),Z3948⟩,⟨(R u70 Z1095 70),(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
