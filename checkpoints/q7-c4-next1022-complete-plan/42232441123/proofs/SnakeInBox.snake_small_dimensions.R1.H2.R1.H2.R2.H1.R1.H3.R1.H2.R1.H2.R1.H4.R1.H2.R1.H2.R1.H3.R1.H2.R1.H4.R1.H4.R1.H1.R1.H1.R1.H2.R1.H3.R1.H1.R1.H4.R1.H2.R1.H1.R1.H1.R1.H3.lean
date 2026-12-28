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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 3288703019) (lf 14027448523) (lf 3326211)) (node (lf 1695903) (lf 101716973740181) (lf 972895731106496662) (lf 3506487)) (node (lf 10404368998033204142098) (lf 4094074925) (lf 7181459523) (lf 3391859)) (node (lf 15235113123) (lf 127008023044291) (lf 7449960551) (lf 12483354682))) (node (node (node (lf 565253) (lf 117661166649416) (lf 565253) (lf 565253)) (lf 1433647) (lf 14027448521) (lf 3244303)) (node (lf 82814444134824463330082835) (lf 466997) (lf 12765570287405265141786) (lf 3547567)) (node (lf 1946378261) (lf 1135011022429847708) (lf 131407143526599) (lf 3416479)) (node (lf 2751782947) (lf 114912455598217) (lf 17248936145) (lf 16912539772))) (node (node (node (lf 756683911430455428) (lf 138552827412566) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 14295916691) (lf 3490073)) (node (lf 46732801155093) (lf 8120639513) (lf 139103053717661) (lf 3490133)) (node (lf 2214846491) (lf 13624713411) (lf 61030076801067) (lf 1089560)) (node (lf 101716168335525) (lf 120410282221763) (lf 15168323762) (lf 14630920282))) (node (node (lf 1679533) (lf 417811) (lf 119311307415701) (lf 3260715)) (node (lf 5838659603) (lf 105015911276699) (lf 122610245099679) (lf 3514795)) (node (lf 270365) (lf 918844288368394372) (lf 1071985919098699946) (lf 15704342533)) (node (lf 58827831894059) (lf 14832738507) (lf 140754468831452) (lf 15435874328)))) (node (node (node (node (lf 1597573) (lf 128654940913716) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 13893198023) (lf 3482023)) (node (lf 139273) (lf 103915996881045) (lf 136903762043093) (lf 3440955)) (node (lf 102814874558611) (lf 8389107741) (lf 15772442819) (lf 3539315)) (node (lf 3557072931) (lf 8486466154191170060422) (lf 7449927727) (lf 14228185172))) (node (node (node (lf 1613957) (lf 136352864600136) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 5839167571) (lf 3424531)) (node (lf 14161191059) (lf 466969) (lf 121510733373595) (lf 3195211)) (node (lf 10478020867438799962132) (lf 12819218590) (lf 130857387704486) (lf 3359103)) (node (lf 88859811084653856798556166) (lf 936859236700815496) (lf 140753462198480) (lf 11275477032))) (node (node (node (lf 630801) (lf 138553095848026) (lf 630801) (lf 630801)) (lf 3288703017) (lf 14698569923) (lf 3244315)) (node (lf 83418980840616371656237060) (lf 16644513960) (lf 1135028616763637916) (lf 3424599)) (node (lf 6375596059) (lf 15235342531) (lf 13355938164155175485482) (lf 12482723845)) (node (lf 97318121808009) (lf 129207314800843) (lf 17181909208) (lf 15704662122))) (node (node (lf 647185) (lf 12148170915) (lf 990909030104334484) (lf 3211569)) (node (lf 86871553228934) (lf 855787295844221082) (lf 122609909481630) (lf 3424613)) (node (lf 2617548835) (lf 56630687899719) (lf 7315742765) (lf 16912449541)) (node (lf 10994736881380318609451) (lf 14832738501) (lf 25636487262) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 16040714439) (lf 3211529)) (node (lf 1187977) (lf 846776247694688404) (lf 136354006221012) (lf 3178813)) (node (lf 120407194820755) (lf 103916399665325) (lf 892997) (lf 3424633)) (node (lf 88253503491431971867082756) (lf 5436416009) (lf 16040943791) (lf 14630838362))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 11879702699) (lf 6107619411) (lf 3293461)) (node (lf 12013756563) (lf 8120639513) (lf 990912328639266970) (lf 3211601)) (node (lf 10805813397) (lf 175925887434784) (lf 991335) (lf 3473791)) (node (lf 783718705347707014) (lf 1663051) (lf 140753327751344) (lf 12483436602))) (node (node (node (lf 1286289) (lf 136355146301546) (lf 1286289) (lf 1286289)) (lf 797232803100295312) (lf 186922681647172) (lf 3522851)) (node (lf 117110136348821) (lf 1414163272303001626) (lf 778331) (lf 3391835)) (node (lf 14966579355) (lf 1613893) (lf 131407411962059) (lf 14227767301)) (node (lf 792726454291169416) (lf 1679437) (lf 2072701) (lf 16912621692))) (node (node (lf 9961593105864873607174) (lf 837768498751226002) (lf 1540282755446358086) (lf 3375413)) (node (lf 10330428900450345598996) (lf 1548349) (lf 193520355377184) (lf 3391851)) (node (lf 87650737709102135901454371) (lf 98530627489893313900199942) (lf 15906726093) (lf 1187975)) (node (lf 129205167038635) (lf 5436465227) (lf 25636487262) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 128655343566906) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 5436465225) (lf 3260685)) (node (lf 1812111379) (lf 1396146674166186006) (lf 1558297154224275530) (lf 3408193)) (node (lf 981871590655615122) (lf 139100906021021) (lf 1603340847549022244) (lf 3187075)) (node (lf 774711505958748292) (lf 119311039013063) (lf 131407411994799) (lf 15704580202))) (node (node (node (lf 1630343) (lf 119861129461846) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 6107586579) (lf 3293463)) (node (lf 46730922074131) (lf 31339638497305) (lf 121510733455517) (lf 3375445)) (node (lf 14832345237) (lf 1597507) (lf 991273) (lf 1089543)) (node (lf 2751782949) (lf 58829979607107) (lf 203416228479026) (lf 14228267092))) (node (node (lf 1417349) (lf 3557187619) (lf 186922681532436) (lf 3457321)) (node (lf 1237015) (lf 105016045559963) (lf 6376087639) (lf 3375457)) (node (lf 8191210140627843104918) (lf 5704884293) (lf 1071986469458690250) (lf 14630469637)) (node (lf 1400875) (lf 7315529805) (lf 208915598770236) (lf 13422362648))) (node (node (lf 1302663) (lf 11363464596172608782356) (lf 122610110881991) (lf 3522869)) (node (lf 1269787) (lf 8389107771) (lf 876643) (lf 3285391)) (node (lf 15235063971) (lf 118211393167559) (lf 16980484301) (lf 11275395112)) (node (lf 837765199746654370) (lf 5302214727) (lf 3187075) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020251173) (lf 14027448519) (lf 3350935)) (node (lf 1695919) (lf 103915996995733) (lf 999917878962077846) (lf 3522871)) (node (lf 10404369013426501148690) (lf 4094074909) (lf 15772475619) (lf 3424627)) (node (lf 8338730055520019054755) (lf 127008023109831) (lf 7449960527) (lf 13422362631))) (node (node (node (lf 1122437) (lf 119860189937736) (lf 1122437) (lf 1122437)) (lf 3288719403) (lf 14027432137) (lf 3260687)) (node (lf 10134659219) (lf 3825639449) (lf 122610379350219) (lf 3211591)) (node (lf 4093878299) (lf 1135011022027194524) (lf 131407143526567) (lf 3441021)) (node (lf 6912548903) (lf 119310502109321) (lf 17248936113) (lf 196625))) (node (node (node (lf 900799099506311300) (lf 126458467762266) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781505959783715651750) (lf 14698602707) (lf 3522841)) (node (lf 46732801187861) (lf 136901614280873) (lf 1135028616763703500) (lf 3539285)) (node (lf 2214846487) (lf 14161584323) (lf 13355938164705535475786) (lf 11275378728)) (node (lf 101716705222823) (lf 129206375243971) (lf 2039929) (lf 15435874321))) (node (node (lf 918828892453732484) (lf 3959840803) (lf 990910679573217476) (lf 3309867)) (node (lf 5838725143) (lf 105015911211163) (lf 122610177982670) (lf 3539297)) (node (lf 270361) (lf 954875284410613892) (lf 1941613) (lf 15704563818)) (node (lf 58827831861283) (lf 15906480331) (lf 140754468831420) (lf 15704342552)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 14966972619) (lf 3514795)) (node (lf 270353) (lf 846777897163571364) (lf 136903762043081) (lf 3473723)) (node (lf 120407060603027) (lf 68723570810925) (lf 15772442787) (lf 3252619)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 13503516619794991923246) (lf 14362001415))) (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 7449468971) (lf 6107603027) (lf 3178773)) (node (lf 10403111059) (lf 991289) (lf 999920078253867210) (lf 3244363)) (node (lf 10537361557) (lf 4094107681) (lf 127008761233574) (lf 3383707)) (node (lf 127004935774371) (lf 972888033719779464) (lf 140753462198448) (lf 12080021521))) (node (node (node (lf 368669) (lf 128658296356966) (lf 368669) (lf 368669)) (lf 11215841098488869093392) (lf 14698569875) (lf 3277083)) (node (lf 99516339626131) (lf 1531963) (lf 1135028616360984732) (lf 3490135)) (node (lf 6375596055) (lf 14161633475) (lf 131407546245323) (lf 12483338298)) (node (lf 101716705222793) (lf 129207314768067) (lf 17181909176) (lf 16643981329))) (node (node (lf 385055) (lf 12148170899) (lf 990910679573102740) (lf 3244337)) (node (lf 117657878806662) (lf 855787295844155546) (lf 23623090256) (lf 3457381)) (node (lf 2885984291) (lf 47834057990211) (lf 8389501005) (lf 16912523388)) (node (lf 102816082665643) (lf 15906480325) (lf 3129454) (lf 102265856147496)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 16040845519) (lf 3178765)) (node (lf 1319057) (lf 846777897163456660) (lf 136354006221000) (lf 3277117)) (node (lf 120409073901723) (lf 103916399665309) (lf 892965) (lf 3449251)) (node (lf 99517145063587) (lf 114912455614661) (lf 16040911055) (lf 15435874311))) (node (node (node (lf 1122439) (lf 128657088397396) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 5839151171) (lf 3326229)) (node (lf 7748434236364146507923) (lf 3825639465) (lf 999919527894007962) (lf 3244369)) (node (lf 12684894365) (lf 175925887369248) (lf 843849) (lf 3506559)) (node (lf 1035923583015338118) (lf 50033081294923) (lf 811091) (lf 13422362641))) (node (node (node (lf 1417361) (lf 138554169589866) (lf 1417361) (lf 1417361)) (lf 1466419) (lf 186922681647124) (lf 3195173)) (node (lf 810733704834072708) (lf 1414163272302936090) (lf 778327) (lf 3440987)) (node (lf 12819095703) (lf 46734412128323) (lf 131407411962027) (lf 14228168788)) (node (lf 828755251310133384) (lf 5436448843) (lf 25502392428) (lf 11274616856))) (node (node (lf 1302673) (lf 1482805) (lf 1540282755446358038) (lf 3391797)) (node (lf 10330428896601853558792) (lf 4094124085) (lf 23622975520) (lf 3441003)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 15906726061) (lf 196615)) (node (lf 102816082649251) (lf 5436465223) (lf 17249050873) (lf 119858042454056)))) (node (node (node (node (lf 73733) (lf 136351925076026) (lf 73733) (lf 73733)) (lf 15906218149) (lf 5436448841) (lf 3326221)) (node (lf 3422724115) (lf 170428060712982) (lf 1558297154224275482) (lf 3440961)) (node (lf 981886983818403986) (lf 139100905971885) (lf 1892455) (lf 3219847)) (node (lf 810742502000967812) (lf 114912455614601) (lf 1076488969238724782) (lf 16643981319))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 14430150867) (lf 3375385)) (node (lf 46732801122323) (lf 66524279119913) (lf 139103053766861) (lf 3391829)) (node (lf 14832607389) (lf 5033746499) (lf 598057) (lf 1089553)) (node (lf 26940786663433) (lf 12175256455500821782594) (lf 1859795) (lf 14362001425))) (node (node (lf 1679493) (lf 3557187603) (lf 119311307530389) (lf 3162411)) (node (lf 1677910035) (lf 103916399648939) (lf 6376054863) (lf 3408225)) (node (lf 1318945) (lf 117111478853827) (lf 1071986469458690218) (lf 14630821978)) (node (lf 32438747504683) (lf 7315497029) (lf 141304224653533) (lf 14227767320))) (node (node (lf 1433735) (lf 11363446580124630417428) (lf 122609976533143) (lf 3359031)) (node (lf 50031738724379) (lf 33539064504365) (lf 811075) (lf 3309935)) (node (lf 11476983971) (lf 127007486189767) (lf 16980484269) (lf 12080021511)) (node (lf 1053937981860438178) (lf 6375989323) (lf 3195139) (lf 138549740404776))))) (node (node (node (node (node (lf 1204357) (lf 119858847760436) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 14966989007) (lf 3416479)) (node (lf 927837191354318982) (lf 103916265447573) (lf 999917328870719638) (lf 3359035)) (node (lf 102815008792731) (lf 8389107765) (lf 15504007363) (lf 3473779)) (node (lf 1351717) (lf 7896134315035445444742) (lf 7449960495) (lf 13422878792))) (node (node (node (lf 1220741) (lf 126457259802696) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 941365585509941392) (lf 3293455)) (node (lf 10403094675) (lf 8120639541) (lf 122610379350171) (lf 3342663)) (node (lf 2214830101) (lf 12819316910) (lf 131407143297191) (lf 3506557)) (node (lf 6912532515) (lf 119311039013001) (lf 16040730801) (lf 1187864))) (node (node (node (lf 237585) (lf 128657491050586) (lf 237585) (lf 237585)) (lf 1450033) (lf 14430134467) (lf 3162395)) (node (lf 83417800140907063963435012) (lf 12416614568) (lf 995415378645057692) (lf 3359063)) (node (lf 6375612447) (lf 15235326147) (lf 13355938164705535475754) (lf 12080021509)) (node (lf 101716168335497) (lf 129207314784459) (lf 25233924152) (lf 15436226662))) (node (node (lf 253969) (lf 3959840787) (lf 990910679573217428) (lf 3359023)) (node (lf 84023517438318590189256710) (lf 102816351084699) (lf 122610177982622) (lf 3375461)) (node (lf 10805805200) (lf 1630279) (lf 8389501035) (lf 16643981317)) (node (lf 10994520702001000833058) (lf 14027432133) (lf 140754468700348) (lf 16643981336)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 16040714443) (lf 3547567)) (node (lf 401425) (lf 846777897163571348) (lf 136903762026697) (lf 3506491)) (node (lf 120409073885339) (lf 68723570810909) (lf 1053968771877191842) (lf 3375481)) (node (lf 3557105701) (lf 1646665) (lf 16040943847) (lf 14362402902))) (node (node (node (lf 188423) (lf 117661971955796) (lf 188423) (lf 188423)) (lf 7449468967) (lf 5704933443) (lf 3227925)) (node (lf 12013723795) (lf 3825541145) (lf 999920078253867162) (lf 3342667)) (node (lf 12684861595) (lf 1441184869865881632) (lf 130857387475110) (lf 3408255)) (node (lf 127005338443943) (lf 972891882211819656) (lf 130857723101360) (lf 12080783412))) (node (node (node (lf 630813) (lf 136354877866086) (lf 630813) (lf 630813)) (lf 11879702697) (lf 8043744303020015894674) (lf 3391773)) (node (lf 117108525670547) (lf 11584825526706189451290) (lf 1826911) (lf 3539287)) (node (lf 10671579287) (lf 15235375299) (lf 131407546245291) (lf 13422362629)) (node (lf 6789194545579406164104) (lf 981897982156300482) (lf 140754200232120) (lf 16644186232))) (node (node (lf 647199) (lf 12550824099) (lf 1761367) (lf 3260721)) (node (lf 117658348609670) (lf 846779546229620890) (lf 23623090208) (lf 3424615)) (node (lf 2886000675) (lf 56630687883331) (lf 8389500973) (lf 1187847)) (node (lf 129204361732267) (lf 15906611405) (lf 3129438) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 119859250413626) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 8781650092566125297862) (lf 3195149)) (node (lf 1450129) (lf 170428060811302) (lf 136354006204616) (lf 3350935)) (node (lf 120409073868947) (lf 139100906021045) (lf 565285) (lf 3506553)) (node (lf 99517413499043) (lf 119310502125765) (lf 16040911023) (lf 15436144742))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 5839151123) (lf 3211543)) (node (lf 1220629) (lf 3825639449) (lf 121510733455565) (lf 3260753)) (node (lf 14832378013) (lf 175925618933792) (lf 843817) (lf 3539327)) (node (lf 1384489) (lf 58829979623499) (lf 811059) (lf 13422960712))) (node (node (node (lf 1679505) (lf 138555109113976) (lf 1679505) (lf 1679505)) (lf 434227) (lf 1531270608053633044) (lf 3211559)) (node (lf 954848892909928580) (lf 1414162721943142426) (lf 778319) (lf 3490139)) (node (lf 14966579351) (lf 5704818755) (lf 131407411765419) (lf 14362001413)) (node (lf 828759099802173576) (lf 7315497035) (lf 208915598770236) (lf 12080021528))) (node (node (lf 1433745) (lf 33538661834773) (lf 1540282755446259734) (lf 3424565)) (node (lf 10330428900450345598984) (lf 4094124077) (lf 1859683) (lf 3457387)) (node (lf 11476967587) (lf 118210990497987) (lf 139104127639757) (lf 1105944)) (node (lf 129205167055019) (lf 6376005711) (lf 17249042680) (lf 126455112319016)))) (node (node (node (node (lf 172037) (lf 138550948364346) (lf 172037) (lf 172037)) (lf 15906349229) (lf 12396576851988690042896) (lf 3162383)) (node (lf 1812127763) (lf 170427658059798) (lf 1558297154224209946) (lf 3473729)) (node (lf 1286173) (lf 139100905971869) (lf 7449927751) (lf 3375485)) (node (lf 810742502202318980) (lf 119310502125705) (lf 17248936173) (lf 16644104312))) (node (node (node (lf 40134926082057) (lf 128657222615126) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 14698586323) (lf 3408153)) (node (lf 29139004497941) (lf 66524279119897) (lf 139103053766813) (lf 3424597)) (node (lf 8117414157133615939732) (lf 6644359235) (lf 1925227) (lf 1187973)) (node (lf 89462576903014139050622984) (lf 12175328513094859710530) (lf 1859763) (lf 14362484822))) (node (node (lf 1417373) (lf 483379) (lf 121510599237829) (lf 3195179)) (node (lf 2080579607) (lf 103916399648923) (lf 6376054815) (lf 3440993)) (node (lf 2214846489) (lf 117111747289283) (lf 1071986469458493610) (lf 15435874309)) (node (lf 58827831877675) (lf 14027432139) (lf 141304224653501) (lf 14362001432))) (node (node (lf 1695879) (lf 11363464594523139899412) (lf 999917878962176198) (lf 3408183)) (node (lf 50031738707987) (lf 33539064504349) (lf 811043) (lf 3482023)) (node (lf 12013854883) (lf 127008023060679) (lf 1135037413930401964) (lf 12080701492)) (node (lf 1053944578930204834) (lf 7449731143) (lf 3219847) (lf 102266661453876))))) (node (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 16040730831) (lf 3449251)) (node (lf 1187857) (lf 101716973625493) (lf 119311441764553) (lf 3391803)) (node (lf 120407194837147) (lf 8389107757) (lf 15504007331) (lf 3506547)) (node (lf 29139809902627) (lf 8486430125394151096454) (lf 7449927759) (lf 14227767303))) (node (node (node (lf 1351813) (lf 128656283091016) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1728595) (lf 3326223)) (node (lf 12013707411) (lf 466985) (lf 121510733439179) (lf 3162443)) (node (lf 4093878293) (lf 12819316894) (lf 130857387704518) (lf 3539325)) (node (lf 6912598055) (lf 972891882211819716) (lf 17248919761) (lf 11274616849))) (node (node (node (lf 368657) (lf 136354072559706) (lf 368657) (lf 368657)) (lf 3288719401) (lf 14430134419) (lf 3195163)) (node (lf 83418980732527781374738436) (lf 16644513972) (lf 1135028616763703452) (lf 3408215)) (node (lf 2080595991) (lf 13624729795) (lf 13355929156955920744490) (lf 12080685108)) (node (lf 101716705222821) (lf 129206509461699) (lf 141303956054201) (lf 15704342545))) (node (node (lf 385041) (lf 12550840499) (lf 972894631594852500) (lf 3178801)) (node (lf 118208171532435) (lf 855787295844221098) (lf 122610177917086) (lf 3391845)) (node (lf 1335331) (lf 47833655337027) (lf 7315742797) (lf 16644087928)) (node (lf 10994736874783114616866) (lf 14832771277) (lf 139104060407996) (lf 16912449560)))) (node (node (node (node (lf 1597575) (lf 109963645616186) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 14966972615) (lf 3383707)) (node (lf 663569) (lf 828761849185206420) (lf 119311374647496) (lf 3522875)) (node (lf 102815008776339) (lf 95509714816837451367415836) (lf 7315677253) (lf 3408249)) (node (lf 3557138469) (lf 44535120453701) (lf 16040943823) (lf 14630469639))) (node (node (node (lf 319495) (lf 119860995244116) (lf 319495) (lf 319495)) (lf 11142328842871013457958) (lf 5704933395) (lf 3277077)) (node (lf 14161207443) (lf 8120639529) (lf 999920078253801626) (lf 3178833)) (node (lf 14832345243) (lf 175925887434800) (lf 1071983720075411622) (lf 3441023)) (node (lf 127005338427555) (lf 972891882211803272) (lf 140753461969072) (lf 12482723857))) (node (node (node (lf 9887797121271134814212) (lf 138553901154406) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686313) (lf 1744981) (lf 3424547)) (node (lf 117110136283283) (lf 1414163272303001642) (lf 6376087639) (lf 3359067)) (node (lf 12819095707) (lf 8338874188302428700867) (lf 130307900137643) (lf 13422862408)) (node (lf 828759099802173604) (lf 1053955576194228418) (lf 16711876792) (lf 16912449553))) (node (node (lf 647215) (lf 12550824083) (lf 52232641470487) (lf 3309873)) (node (lf 18143619768341) (lf 855786745484361882) (lf 193520355377184) (lf 3359083)) (node (lf 6644129827) (lf 56630687948871) (lf 16980484331) (lf 1105937)) (node (lf 129204227498147) (lf 8707854109071898132676) (lf 25636487262) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 1712209) (lf 3244301)) (node (lf 1712273) (lf 170428060811286) (lf 1794139) (lf 3375425)) (node (lf 837756402579759250) (lf 139100906021037) (lf 7315431461) (lf 3539321)) (node (lf 99517413531813) (lf 110514274869385) (lf 131407411994831) (lf 15704342535))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 6107586627) (lf 3227927)) (node (lf 29138736029715) (lf 8120639541) (lf 139103053766869) (lf 3342673)) (node (lf 12684861589) (lf 1441184869865881632) (lf 991305) (lf 1105925)) (node (lf 26940786663461) (lf 58829979639883) (lf 679987) (lf 14227767313))) (node (node (lf 1286277) (lf 3959857203) (lf 1531270608053633044) (lf 3309863)) (node (lf 954862087519248516) (lf 105016045559979) (lf 778271) (lf 3318163)) (node (lf 14966841503) (lf 5704851525) (lf 129207851638955) (lf 14362386518)) (node (lf 828759099802157192) (lf 5436448837) (lf 25502392380) (lf 12482723864))) (node (node (lf 1695889) (lf 11363464596172608782372) (lf 119311441748167) (lf 3506485)) (node (lf 10330428900450345582600) (lf 4094124061) (lf 843875) (lf 3539307)) (node (lf 12013838499) (lf 127007083520195) (lf 139104127639725) (lf 11274616839)) (node (lf 129205167022243) (lf 7449747535) (lf 3162371) (lf 128654135607336)))) (node (node (node (node (lf 303109) (lf 116561655005256) (lf 303109) (lf 303109)) (lf 8707709976289488486564) (lf 14027448525) (lf 3211535)) (node (lf 5570224147) (lf 1515577) (lf 1558295504352788506) (lf 3522881)) (node (lf 2214830107) (lf 851282596235411612) (lf 13208364209366475784230) (lf 3391869)) (node (lf 1368103) (lf 119311039013061) (lf 16040960177) (lf 16912449543))) (node (node (node (lf 79791760605864921497911300) (lf 136353804124246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 14295916739) (lf 3424537)) (node (lf 46731190542357) (lf 3825541145) (lf 139103053717709) (lf 3473749)) (node (lf 1302559) (lf 13356277955) (lf 61030211084363) (lf 196613)) (node (lf 97318121824421) (lf 120410416455883) (lf 1728691) (lf 14630469649))) (node (node (lf 1679517) (lf 417827) (lf 121510599237781) (lf 3244331)) (node (lf 5838675991) (lf 105015911276715) (lf 122610245099727) (lf 3490145)) (node (lf 270367) (lf 117111747322053) (lf 1062978719843958954) (lf 15436128358)) (node (lf 58827026554915) (lf 13758980293) (lf 141304224522429) (lf 14630469656))) (node (node (lf 1433759) (lf 11363464596172608667668) (lf 999917878962176150) (lf 3424567)) (node (lf 10404224882845128286226) (lf 68723570860085) (lf 7181492323) (lf 3359091)) (node (lf 12013887651) (lf 127007486173379) (lf 1957999) (lf 12482723847)) (node (lf 1417261) (lf 7449862223) (lf 3227907) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x156242bc1ab0a55 0x1c8a42cc3450682 0x187c038485b8c0e 0x17ec38d861e90bb) (w 0x69c42fc00300e2 0xdf423e4861834a 0x219618285d490c7 0x219e2bb857500c5)) (q (w 0x19ea434c57b00c5 0x1c64309486b8e56 0x157a436c04f0bee 0xa437c5090796) (w 0x6b412145f78bee 0x13c2fe861490e3 0x18a30ac61f0bfb 0x156c2b0821d07c6))) (q (q (w 0x9b4137801690e7 0x21de18c886690eb 0x21b243cc4bb00c5 0x1ae2436c003031e) (w 0x140c2e0487b8c1e 0x21fe2b7855890fb 0x1b12440c3ed0ab1 0x37c14b488390f6)) (q (w 0x221e30486ea910b 0x12b2444c1150959 0xba2445c2e902ae 0x2d413d488d8276) (w 0x224622085c0911f 0x2182449c0b508a5 0x1c3a44ac0e301c2 0xf8c2f048978e42)))) (q (q (q (w 0x226e27c85489133 0x21244ec507002d 0x1cac377489f8482 0x21942a1871d0ddf) (w 0x150a450c4f90aca 0x1582451c4f90aca 0x7dc2b048a58b1a 0x227e208889e914f)) (q (w 0x9e419880ef052d 0x181c33886970cfe 0x954394872f0c1e 0x10ec244847e81df) (w 0x22661f088989153 0x22ae12b82ff04ed 0x198632586f90cc1 0x122c29585bb0901))) (q (q (w 0x225c33948ad86fa 0x10ec2438480912f 0x22c62158454915f 0x1b24459c7130e5d) (w 0x22de1be88ae916b 0x22e600f801d04f5 0x1ca2342c60f0d09 0x22f638688bb8e56)) (q (w 0x1aea45fc2c30b9d 0x1b8433b48c18e42 0x182c36048c38d82 0x231645e85c48d83) (w 0x1814463c70f0b89 0x19e2465c6bb1193 0xf2c25946798c1a 0x23264648672919b))))) (q (q (q (q (w 0x233e30787290bd5 0x1212468c70d0b89 0x133423f48d389c2 0x235e26885ec91ab) (w 0x172246cc86b0ce1 0x12242e448db8916 0x8400e88b091bb 0x237e24485ce9163)) (q (w 0x175a470c8bb0ce1 0x1c7a471c6050e3e 0x239e38788e58e42 0x23a626f83c90965) (w 0x175a32cc6090cb1 0x10a422a48eb85f2 0x183c39485ec91db 0x173a478c67111df))) (q (q (w 0x1c6c32348f3891a 0x1c4080861f0c8f 0x23d613382e88c3f 0x17aa3a8c4590ea1) (w 0xca247bc5ed07fe 0x1c6432248f982ae 0x23ee30387108c8b 0x19ec47ec72b0d2d)) (q (w 0x147e2c0851e91ff 0x22fa459c8b30bd5 0x1b8432049018912 0x1b9a482c7151207) (w 0x1c8433949078e42 0xfde1fb85e88ce7 0x1a62484c4d509e2 0x21ec394490b8ce6)))) (q (q (q (w 0x243e30386dc921b 0x172a488c6bd09e6 0x8f40424913853e 0x245e45d86d8922b) (w 0xdf429349198bd2 0x247626985ec9237 0x19d248fc85b0d79 0x15e4434485b90b6)) (q (w 0x248642d85d690d3 0xbba2c3c5870bd1 0x58c07b4923822a 0x249e26684ec924b) (w 0x1b7449388a90ea1 0x18fc30286070d76 0x6c0b180f70c7a 0x1d5406c8021003a))) (q (q (w 0x249e19f83868ea3 0x24a635d87210db5 0x1d42488c91108b1 0x189a3a8c0df0552) (w 0x2492301c0710c06 0x171438a860b0c82 0x1162305c01d0036 0xfda010c021003a)) (q (w 0xb0430543f787ea 0x1b12305c7510eca 0x220c23846278e56 0x1b2638986c88c83) (w 0x175a3a8c8b508e1 0x1ca448e4925860a 0x22ec38e492b8c1e 0x149a497c5d3125b)))))) (q (q (q (q (q (w 0x182c39f49318a06 0x13d40cf85289267 0x24de1b2852e926b 0x149a43ec26710f9) (w 0xaac2e249398b26 0x24f615b85c49277 0x16ba49fc37b0a4d 0x21e24a0c40d0802)) (q (w 0x13444234879897a 0x14cc29a87ec9287 0x209429d87f4928b 0xf407b4947928a) (w 0x252e29d874e9293 0x16c24a6c53b0f69 0x14c02a80970afa 0x25461f48362929f))) (q (q (w 0x149c29585950361 0x24e24a9c0150702 0x6bc29449398706 0x2b407449558b2a) (w 0x2566467871c92af 0x1634428495b8bae 0x257627b84f9109a 0x17942f184c110d1)) (q (w 0x258621e84ac92bf 0x258e1a083df06c5 0x1bea353c7190d4d 0x1c42c586250dae) (w 0x17b41ff84d70b17 0x110c47446fb8bd6 0x25961d487b491d3 0x174a4b3c0c104f1)))) (q (q (q (w 0x17e42fb49698aca 0x17e625587c08bef 0x114a4b5c5370f69 0x25be214896d8182) (w 0x17e24b8c2bd0b89 0x16c22fcc4cd09a2 0x25ce04b80950ac6 0x9da309c613009d)) (q (w 0xadc4bac25705e6 0x25e629887c492ef 0x23b24bdc16309e1 0x1ee43de87a50182) (w 0xb0c246848b0f5a 0x14540eb87cd0f6a 0x25404885310a66 0x2f413c48ed830a))) (q (q (w 0x25fe2c085ea92fb 0x15242a283d50775 0x23b635d88ec87ab 0x16b24c0c255052d) (w 0x185403849838afa 0xea24c2c1610c2b 0x25c048898786fa 0x17ee38d85fa9313)) (q (w 0x16bc2be85dd05cd 0x9742bf87b10b5a 0xca414a85eb04a6 0x1c34307867b0e52) (w 0x1cc02a80530b8a 0xa7c04b809500ea 0x67c0d581fb03ae 0x24403a805303a2))))) (q (q (q (q (w 0x23b43e28185012a 0xa54459867e91db 0x2542d7857f1167 0xd5c3dc498b812e) (w 0x263624584890f6a 0xb0c3d682551315 0x75c0cf829f0b8e 0x24447687cd03a2)) (q (w 0x16e2476c185012a 0x9742dc498b84a6 0x26462f985b0931f 0x1f444c9c5650ba9) (w 0xbc44c787b1062a 0x11544c580b50522 0x1ef421487c909f2 0x1ed4246848b0f72))) (q (q (w 0x17cc2e5498b8a76 0x2536245894c932b 0x1aec0c285151315 0x6343d6871f0e02) (w 0x5a28ac8ed0f52 0x1f324c5c26904d6 0x1ea428a89978a72 0x10cc2fb451591da)) (q (w 0x75c14f85c491db 0x25404885390f52 0x1454302870f030a 0x25404881d69333) (w 0x267612e82969337 0x1bfa4cfc0df0f49 0x95414a487b90f6 0x1ea40e8819f1343)))) (q (q (q (w 0x61404a8091031a 0x25343d449a3853e 0x1f344d187ad0586 0x1454302867d1332) (w 0x25418a894e929b 0x26960b180f0929f 0x269405a894f0521 0x99c4a687bd01be)) (q (w 0x171c14f863d030a 0x19f44d187ad0f4a 0x26643e685150c0a 0x9740dc8294929b) (w 0xb0c3d4894d0f62 0x19f414f89a30f5a 0x26643e685150c0a 0xcb40b187a48373))) (q (q (w 0xbc41538295036e 0x614147829304a6 0xf415f80f6836f 0x1ed43d2832d82c6) (w 0x37c4d2494d8916 0x25343de82bf129f 0x1e943d481b7016a 0x266c3d4818d0f5a)) (q (w 0x26643e681b9030a 0x181431e867d0d32 0x134c2f441b78a2a 0x16b44a6c57f0373) (w 0x1c7430787291333 0x14c3e8857d1326 0x1f2404b809500aa 0x2544a685ae9327))))))) (q (q (q (q (q (q (w 0x9fc3d6494d812e 0xbc405a829f050a 0x1ca430786710b96 0x264c2f981b7129a) (w 0xf3c258494d85e2 0x1836306869e9327 0x266e39a869f8662 0x1f424d1c50d0b81)) (q (w 0x2542b185651322 0x269e3e48991812e 0x1bac30486bf08b1 0x1ee44d386098a32) (w 0x25343de8489131a 0x2d40db87c909f2 0x14e40eb87a88dd7 0xa2414280950122))) (q (q (w 0xaf4464827e929b 0x2d40db894d0f5a 0x9fe37587cd05e2 0x294375c3cf0965) (w 0x124422184cd0026 0x117c26284ed01aa 0x1c4430386dd0bce 0x1f3416081630b8a)) (q (w 0x15943e889730be6 0x154028873d0ac6 0x181e13f87c900ee 0x117c22d83cf0955) (w 0xea424884e906ee 0xd443e287b51312 0x15428c85310a6e 0x25c048807700e6)))) (q (q (q (w 0x181c0db87c909f2 0xb042e2445b8b86 0x1b9c302870f1193 0x17cc3e6445b88b6) (w 0x23bc38646e788b6 0x25ce160894d8b8a 0x13124c4c5f30f9a 0x13444c449a788be)) (q (w 0x1822373c6e70f82 0x13a422d87cd131a 0x2a405283cf0966 0x117c3dc80d50026) (w 0x154028873d0bca 0x1b9c05a807700e6 0x13e40db827f0c0e 0x1444d3445b8f92))) (q (q (w 0x14ec4b2498980aa 0x17924b2c0970122 0x1b9c13f845b1312 0x181438f85d284ff) (w 0x1b9e2e2870f08b7 0x13b24c4c7d10562 0x1ca44d3c60f0db2 0x134c4d5c5e91353)) (q (w 0x263430487b8935b 0x10a422946098912 0x15fc0b189ac935f 0x1ef404b80950b5a) (w 0x1f2427c81b70c12 0x26b616185ca8c13 0x15f44c486090f99 0x154029860704fe))))) (q (q (q (q (w 0x12aa13fc7a5016a 0x10a42284607896e 0x26262bf85ac8c13 0x11ca4d8c35708a1) (w 0xebc3da49b381be 0x26de0b184ec936b 0x1aec30289b98db6 0x9ea35dc0c1135e)) (q (w 0x269c36249bb831a 0x37c0b189a788e6 0x10a426687a5137b 0x26ba4dfc7b90f7a) (w 0xbc42eb46418c82 0x13b448787109383 0x270e16087a4921f 0x1dc439e85051139))) (q (q (w 0xe2c1b183a8913b 0x1dc3b880550e7a 0x11424e2c0970122 0xda41ab84711106) (w 0x1c8438048838852 0x4c28649c78d8e 0x1b8434049c98022 0x14426546818d96)) (q (w 0x232c22949cb80aa 0x1ccc36084509197 0x1cbc38986ec939b 0x19fe389867e8ddb) (w 0x30413d49cf8e5e 0x274e24585ce93a3 0x27561be848b0759 0x17124ebc0970122)))) (q (q (q (w 0x263428c49d99386 0x14f44c885c90a2a 0x27643e685f309f2 0x183c30286e50e1a) (w 0x16ba28ac7290e5a 0x181604b80950be6 0x2542d785db0b59 0x17a42bf85db812e)) (q (w 0x26363e485150dcb 0x17cc4ecc5310f99 0x176c2c685b10f8a 0x276e2b78097012a) (w 0x26322a9c55305dd 0x272c4df84cd13b6 0x26fe0678290931b 0x9da4e5c25504ed))) (q (q (w 0x12dc27349db831a 0x26364c6807700e6 0x175c4eec8e50db5 0x26d24f0c4ed13bf) (w 0x26d604b80910a6e 0x174c4f1c92d0bd1 0x175a4f3c57f13cb 0x23d43d849e9925a)) (q (w 0xbc418282f90f5a 0x1ca4307871d0bae 0x1d403983290bda 0x1cc27384a50fa2) (w 0x183e4c684cd00ee 0x1ca6393867904ed 0x175a4c6c5d7031a 0x267c14b49eb85fe)))))) (q (q (q (q (q (w 0x21bc17284b2933f 0x1baa4f6c5bf0796 0x25e24f7c013022a 0x10ec43149f186fa) (w 0x27d637086de93e7 0x1b924fbc4d1136d 0x1b7c370873309a2 0x1b963d284d1136e)) (q (w 0x17c24fcc5330f89 0x27ee36586e10e66 0x14402a86e50991 0x188403846e58f82) (w 0xa5c44a82948c43 0xbcc12b8278912b 0x4400a844c93fb 0x26cc3408296889b))) (q (q (w 0x280606f82a913ff 0x14a2501c43b08f9 0x16343e44a058356 0x2542b185650b5a) (w 0x166c2ed4a07812e 0x16c403a80770ade 0x1702504c097012a 0xd6c1c54a0b84e2)) (q (w 0x1dc403b83ad075e 0xba2506c0970122 0x1dc407489570156 0xd5c22c4a0f80e6) (w 0x2c605881169423 0x1baa509c07300a2 0x121250ac0130156 0x14842ed4a1781b2)))) (q (q (q (w 0x156c0bf81f88bb7 0x12cc1e7856f0b1a 0x176c2e088751426 0x1dc403b80550702) (w 0x183c03a80530e7a 0x25e42edc6e50886 0x1a0e35086829433 0xa5c12e8a0f0f61)) (q (w 0x1714386872b0cf6 0x28242ef83290556 0x121406c807500e6 0x1b94221860f1432) (w 0x14f44f7889c9413 0x97437d852f0f62 0xa5c2bf822d033e 0x1cbc33d85eb0536))) (q (q (w 0x1c4438687130e56 0x21c03b80550b8a 0x2824155851b0eda 0x183c50c848501b2) (w 0x21e37287bd0886 0x19ee391867f052d 0x1c8438f8a070ba5 0x17143e889790e1e)) (q (w 0x1c4624389f28df7 0x21e04389c30df5 0x95449282a10cf5 0x1c7e2ab84b28df7) (w 0x1db64f782ef0b82 0x97419888ff052d 0xaa43b687b105f2 0x1dc02a832902c6))))) (q (q (q (q (w 0x3643e8807500e6 0x255c221847f0156 0x1cc3b887a501d2 0x183c3de844308fe) (w 0x1224265476d8dca 0x1f343de805100aa 0x1f323b6c76d010e 0x1db42f980870b92)) (q (w 0x18fa4f9c0870f9a 0x176c1c3463f8e26 0x1dc403b83470bb7 0x21c3e689f30916) (w 0x17aa504c7bd0eda 0x1db43e485810a2a 0x15bc43745158f7a 0x21d41c087c50a2a))) (q (q (w 0x28242598a1305ca 0x183c39e87710b82 0x1db437287bd0886 0x14541a485da8a2b) (w 0x122c3b6877100ee 0x1ef404387cd13e6 0x22742818a148a2b 0x1ed22edc07700aa)) (q (w 0x1f144f9848b0a66 0x1f3428a84850bb6 0x1b943de8443010e 0x255c2e040878c1e) (w 0x110c28a8485010e 0x183c03987710f7a 0x1c4c37440878dca 0x176e2f985c88a2b)))) (q (q (q (w 0x149a307c7130d79 0x1dc44c546bd8b1a 0x166c2d646e58e7a 0x1ccc2f646e98afa) (w 0x1b7e36f86e10edb 0x262e0b1887589da 0x21c3d289f389a6 0x282612b8276810f)) (q (w 0x283e012802908d1 0x271e2dc89c708e1 0x2856012813710d1 0x2866423848d1045) (w 0x210a50dc341079d 0x1c6430e4a1d8a66 0x287e09684b08c3b 0x288627b84f91095))) (q (q (w 0x12b4257834b079d 0x4c00a8a0a8697 0x207e299881e9417 0x12242324a238916) (w 0x85c18f4a258876 0x26c621589b0944f 0x28a6012802908cd 0x251a48ac0371229)) (q (w 0x21ec4c74a2b8586 0x1c042dc487b88a2 0x263e12e82948e03 0xbe440c4a2d854e) (w 0xa2c09b80d4945f 0x18418f4a31851e 0x13444b94a3380be 0x130425f8062946b)))))))) (q (q (q (q (q (q (q (w 0x100c20885ac946f 0x13742f64a39870a 0xcc447e86c489bb 0x1b1615481631366) (w 0xc96193807f0649 0xc9e0a981571151 0x874096889900c5 0x17944b088fd8956)) (q (w 0xb4251dc43d096e 0x4b44394a3d84ba 0x20ba51fc2ef05ce 0x241407a4a418862) (w 0x290e31d80f4920b 0x11f2522c4430b81 0x67c0ea4a4786ea 0xdd42404a49848a))) (q (q (w 0x29360fb82e69497 0x1f6a527c5810bd1 0x5ec1734a5181be 0x5d40cd4a5382fa) (w 0x295e2db89b294ab 0xa112c2250529 0x239436345fb8bf6 0xa64340847494b3)) (q (w 0xa6612a80df0546 0x296e26c843108e1 0x2f605e830d04f1 0xa5252ec4d70bd9) (w 0xc342eb4a5f845a 0x298610a81fa861b 0xb9a30ec61d00e1 0x15cc0314a6383e2)))) (q (q (q (w 0x5441744a658ae2 0x1bc639086f094cf 0x171233ac7130ce9 0x1bf437a4a6991f6) (w 0x16ac20385b08deb 0x1bf60308322880f 0xcc2535c13b0996 0x258a536c163056a)) (q (w 0xf7c50d49638052 0x66601381989437 0xd820cdc0270335 0xa41b143618052) (w 0x6ce01b81b286c7 0x35a0cec0270339 0xdc0d840d7804a 0x3ae01a80ea8363))) (q (q (w 0x3a2076c03501d9 0xe444f40e9806a 0x10e0198042913f 0x102049c09302c9) (w 0x25412840418066 0x35601280d482cb 0x1092069c02501a5 0xe41c34251812e)) (q (w 0xe2601c8388870f 0xe2a1c2c0390709 0xd44ab438b8072 0x25460148950884b) (w 0x2952493c039124d 0x7406249578422 0xfe00d803e818b 0x32220ec08f0839))))) (q (q (q (q (w 0x141c42b40c9803a 0xdce018837294ab 0x6a21b8c03106e1 0x7c0c841a9805e) (w 0x31e00e80c68323 0x2292125c08d0495 0xb407248a58a06 0x2556283895481cb)) (q (w 0x283228fc4ff0a3d 0x112c4f74a0d891a 0x28e601c8a3893df 0x254a017c02f10c1) (w 0xa8c0774861801e 0xa8e28588a681df 0xa2ffc5ff0005 0x186402740038c02))) (q (q (w 0x185e30b804e8c03 0x1c2027c61b009d 0x189403846198c46 0x28631480a080e3) (w 0x5c2094c64d0251 0x193c0b8461b8ca2 0x8be332822e82e3 0x16e2311c7050b71)) (q (w 0x1c0c2dc46258dfe 0x193638385b88c53 0x1b2a2dcc7090b71 0x1b8436a464f8dc2) (w 0x190e35086428ca3 0x186a332c6a10d1d 0x1cac367461b8d42 0x8be395822e8d1f)))) (q (q (q (w 0x1a1a312c72b0c49 0x1c8436846878e42 0x4a639081288d43 0x282365c7210e01) (w 0x1c4c0b840a18e26 0x18a6389862882e3 0x194a32dc7190cb5 0x1c6c32e46538e36)) (q (w 0x1aa638d86a88cbb 0x18da316c70b0c59 0x1c2c2ff46378e16 0x19b637c866c8bff) (w 0x180235ac6f90d69 0x1be430c46018df2 0x18c636b86308c33 0x1c231cc6d70c71))) (q (q (w 0x1a5431940718dae 0xe34a80028c67 0x5a027c695009d 0x1f400b4035806a) (w 0x1a5639b801680fb 0x5a019c033002d 0xe400b4037806e 0x1e603c80168073)) (q (w 0x5a03dc07b002d 0x1dc400b46cf8ede 0x1b563c880168da3 0x5a36bc781002d) (w 0x1e5400b46e18ef2 0x1bfe3ba80168df3 0x5a380c77d002d 0x1e6400b47038f0a)))))) (q (q (q (q (q (w 0x1c1e3ce80168e0b 0x5a384c7a1002d 0x1e3400b470b8f12 0x2e0058084802f) (w 0x212006c00d0109 0xac01f400f801e 0x8c021403f8112 0x10601180408087)) (q (w 0x1a52042c02712ad 0x8c01946958032 0x1b3e39d86ce8067 0x1b52368c73d0da1) (w 0x1d2c36b46d58eb6 0x1b863a186e08daf 0x1bfa37cc75f0df1 0x1d1c38046ff8e82))) (q (q (w 0x1c0e3a787028e03 0x1c1a382c7630e09 0x1dac38447078ece 0x1c2e3a9870a8e13) (w 0x218200bc757002d 0x8542b047138a0a 0xacc4ed47198ab2 0x8640cc471b84ae)) (q (w 0x33c390c28f051a 0x1cde0c688aa8e57 0x1cf601c80370a5d 0xa4e01380250525) (w 0x1cae008826b0e55 0x22423a5c20f0ab5 0x4e4231475b84d6 0x37c3ef476788ce)))) (q (q (q (w 0xa9c15487d28ed7 0x1dc628285268edf 0x1dd621f85090b81 0x138e272808109c5) (w 0x139628582690b81 0x1de60138025051d 0x45a3bec07f09d1 0x103c1c5478182a2)) (q (w 0x1e160aa80ec8717 0x1e2601c80350901 0x1e362b0871903f1 0x156a3c8ca650ab1) (w 0x14ba3cac1f714ca 0x37c23a452f835e 0xe7e1cf85ac8f33 0xcba3cec1f7147d))) (q (q (w 0x103c1d647a185f2 0xcfc2404861880a 0x7b42ae489188ce 0x13442698838914f) (w 0x1c6e179871a92a7 0xabe15782a50fd1 0x1c6a4abc64710b9 0x3044dd49db91e2)) (q (w 0xef42ff86aa9377 0x29be29c87e8947f 0x1a92538c35908a1 0xc41fc83730006) (w 0x16e433c871a86e7 0x29ce365872c87f3 0x1cb42f64a758bda 0x29e631b862094ef))))) (q (q (q (q (w 0xdca53dc53b06e5 0x1db253ec4f709fa 0x29fe238876d8c9e 0x50c04e811f01fd) (w 0x2a062ff86488287 0x51c36580ff04b2 0x29f6238847314fa 0x1fbc541c5391069)) (q (w 0x114c06087d2950b 0x2a2606087dc950f 0x14e44054a8b88a6 0x1b52547c7e9151b) (w 0x1f04007800b001a 0x192c35a841c8f83 0x126c53e84988d6b 0x22c2784a7d8d42))) (q (q (w 0x12342e44a91811e 0x2a562b785e09527 0x126449980fd14f5 0x1a8423884730936) (w 0x10c4397872d0d92 0x17b427e84fb09ee 0xfe612b843107f2 0x1cd43068a6d0fa5)) (q (w 0xfe4179891d14f7 0x27d44db87d487f3 0xfe454bc91d0e66 0x1fcc4ed880487f3) (w 0x276c40143f987f2 0xfe64a983f90fe2 0x2a662e2892b0e19 0x2a6e38d88971279)))) (q (q (q (w 0x17a254ec4110709 0x13fc2c086cb0e5a 0x31c3168648953f 0x2640a08aa18202) (w 0xb445368331023e 0x183439a4aa384f2 0x2a9e077891c954b 0x9da554c13b0989)) (q (w 0x13aa17dc2fb0316 0xbcc13c4aab8836 0x140421b86ca955b 0x21860208860955f) (w 0x1f0e3e187930c29 0x276c26888dd108d 0x139a558c3f90a72 0x1c4445b815510c2))) (q (q (w 0x14c43f687f5090e 0x1ea446e87f90a6e 0x17fa3fac3f91562 0x237454648618872) (w 0x1fd61fc87f50fd2 0x1334546c0d91151 0xbcc53d85ec9563 0x2a1c47786b894f7)) (q (w 0x1fcc26887ef0856 0x2ace29d8822950f 0x17da55ac5c90916 0x2ad255bc42d085e) (w 0x276a55ac9db09a2 0x2ad655a884709a2 0x2ae61ab860f08a1 0x2a1a46cc8d90e35))))))) (q (q (q (q (q (q (w 0x95c17d4abb8a72 0x2a1c55d8ab485f7 0x1cd21fcc7f507f2 0xfc451f4a878cca) (w 0x1264275835901fa 0x13ec27e84f90936 0x18a435089f508a2 0x1cbc39687330c1e)) (q (w 0x1dec3a285ed0856 0x1abc20e4a3f89a2 0xd641ab83f10bee 0x114424c84eb06aa) (w 0x1ccc30786a113ea 0x98c215872f0e5a 0xd5c3ff4ab584ca 0x28fc55a85ec9577))) (q (q (w 0x2014268877b0e8a 0x1fd63fa83f91002 0xd840318341143d 0x1194234848d07d6) (w 0x87421e84b7141e 0x12c40528780943f 0x287c09b80631132 0x87421e8a0f1476)) (q (w 0x226625b85e50bc2 0x8741658051063d 0x287e25b85e50bc2 0x226251fc40b1435) (w 0x178a44cc2cb143e 0x2645504a1f90ce 0x1c6e33a871a9543 0x17942f088fd0959)))) (q (q (q (w 0xbc453687da91fb 0x1c6c34d88690bc6 0x20b422188fd097a 0x1d4c4ed84cd09a6) (w 0xae43ed471b8f72 0x31c3168620956b 0xcc404c811f048e 0x9e4168832f14da)) (q (w 0x187e115861e957b 0x1c6c3f74abf8242 0x276c3fd471b9132 0x95c1798aa29133) (w 0x1cb4343872f0cea 0x2102551c7350c1a 0x20dc44c84d311ba 0x17b238dc7f50e36))) (q (q (w 0x1ea447e8899899a 0x2b0625b843d141e 0x2b0e39782af14d1 0x2822560c7f91582) (w 0xbc43978675031a 0x28ea562c4b70bca 0x2b142f684cd132e 0x12dc2f0843d141e)) (q (w 0x28ee56082b31582 0x2af612b82f31579 0x2af251dca3b1509 0x1c5c33986870c1a) (w 0x14e442a4a858e1e 0x4841684abd8ff6 0x2c01b4ac184f2 0x28ec55e4ac5801e))))) (q (q (q (q (w 0x255a38dc7f50e36 0xcbc04c81010446 0xbcc16882cf04f2 0x1a1c397867504ae) (w 0x255e39a860d0e5a 0xbf451dc0c304f1 0x19b41254ac784ae 0x1bc04c81010c96)) (q (w 0x255c19782d104f2 0x1cb4343825705e6 0x19d456387350c1a 0x37c3e9406f8e5e) (w 0x255e0af83308cdb 0x10a42394ac985e6 0x2b240c7806e9597 0x1ddc3d384971412))) (q (q (w 0x1834397867505e6 0x242c13c406f8e6a 0x1f4c0c7c0c114da 0x242e489825705e6) (w 0x140621685010c51 0x242a564c0c10e81 0x19d44ba4acd831a 0x20f2567c72f12eb)) (q (w 0x2b3c2f54ad189f2 0x19840f34acd959a 0xc7c2f24acf8202 0x2b4e0288053010e) (w 0x6344ba872f0bd9 0x85c2d54ad59216 0x178c2f084bd063e 0x21a256bc2cb0afe)))) (q (q (q (w 0x12f41798a6d0e82 0x109c2218a8a95b3 0x19dc07c86c1095a 0x17941788a0905a2) (w 0x25d4344869b15b2 0x2b5426684d315ae 0x63412b82cb15a6 0x242e489890b159a)) (q (w 0xb4416780bb0c3d 0x19cc3438ac704f2 0x17b438784d709aa 0xbcc03785c50bd6) (w 0x125c3d387770ff2 0xfdc275406f84ae 0xb4430f82ce87ef 0x1dcc2e2870f0d0e))) (q (q (w 0x392489c7e50f46 0x25d614b8a5f14f2 0x29e64ba809d05a1 0x1be485818d00dd) (w 0x19e438b85c50fc9 0x63c485806f1412 0x1142037c25705e6 0x232a1a9c42d06a6)) (q (w 0x17fc545c42f0176 0x1874310861306a6 0x184c1ac8458959b 0x23045664ad38c3a) (w 0x2142566c5c50e1e 0xae43f24ad589f2 0x1bc48582bb15af 0x1fb629b87ec95b3)))))) (q (q (q (q (q (w 0x1bc56c82a50ff1 0xbcc0c7406f9216 0x1c6c03787f49217 0x17b406c88d480df) (w 0x1fd633e872d052e 0x18842ff83530c25 0x10bc2fd43538c3a 0x2b664b688d5885a)) (q (w 0x1fec3f382b91215 0x1be12b871b00de 0x13b238dc4d31595 0x1ccc56dc16313ea) (w 0x200c2698a9695bb 0x14ec3ff88db152f 0x2b8627c880895bf 0x1fa45378adf1015))) (q (q (w 0xfda037c06f14df 0x1dcc1a983f789aa 0x19d439b4adf8f46 0x2b8e4f587230e6f) (w 0x136e26d87510b0d 0x161e21780bb08a5 0x9f4229818711a9 0x2b7a572c1010186)) (q (w 0xbec13c81870182 0x19d412b8a09158e 0x17b426b85eb0456 0x2b9256fc60f0b0e) (w 0x2b9630c885d0c96 0x2b92573c0c304f9 0x2b7c15c87a30ee6 0x8ac33a849704ae)))) (q (q (q (w 0x17b426a84d70bd6 0x235256fc60f0b0e 0x30c13e845302d6 0x186442e864b0202) (w 0x161c56f87a70eee 0x19d430784970042 0xb4439289f50e46 0x95c34282cf0456)) (q (w 0x135426b85eb05fe 0x27ac38e88bb0bda 0x40405d827c95bf 0x15040f3804b0316) (w 0x1a1416882cf02de 0x1c8c38e86750c52 0x1cdc397404b84ae 0x150656f806e8317))) (q (q (w 0x1cde21a809d08e5 0x19de33b890301e5 0x3ca56fc5390f95 0x182e00e801b0c16) (w 0x13c2572c4890fb9 0x16044264ae98832 0x2bb647289ea95d7 0x187a577c5c50e1e)) (q (w 0xb3c2f580b7816e 0x1a1445d827905a2 0x27ac391871d0cea 0x135426b825705fe) (w 0xc3442d80bc95e3 0x17b43ed8af1017b 0x1edc24b82570316 0x1a14560418b8f0e))))) (q (q (q (q (w 0xc34391871d0cea 0x62e55a818a861b 0xc3612b82ff0619 0x134c3f28ae50b99) (w 0x2ad600687068b9b 0x2b062f68aed0e59 0xa7c15d82b90b9a 0x187a0c5c18b15c6)) (q (w 0xb4416785eb0132 0x19d434288bb04f2 0x13544f587230e3a 0x1e9c12b82ff09ae) (w 0x1736560830d0eee 0x1f4a30fc00d0dc1 0x1bc0c585cd056a 0x402037c541092e))) (q (q (w 0x27aa0c5c147013a 0x17b22a0c6790e4e 0x23ec45d85c51286 0x2b022e6c7230e3a) (w 0x1bc1fc494389a2 0x3c006870080df 0xcc21fcc7ad0016 0x2bce17c8ac182c6)) (q (w 0x1c9c3068af58faa 0xf741284af791d6 0x2bdc15f87d487bb 0x2be647288ea95ef) (w 0x15b42ea4afb8e5a 0x1be0378a6e95fb 0xaec2e28897158d 0xbcc4894a6f8fca)))) (q (q (q (w 0x95c3f282bb1516 0x29bc26a84d7092e 0x1f4c2f68a830bd6 0x3dc31f86dc8577) (w 0x23c045808909e6 0x242e12b890a9227 0xbf44be4a6f8572 0x2a144b8497d84ae)) (q (w 0x29bc3db8787106a 0x29be26a84d70572 0x30438786731559 0x1fe43f782bd12e2) (w 0xaec2f6825714de 0x1fcc54d88468577 0xaee15d85ed09a2 0xb42537c5390fa5))) (q (q (w 0x258407c8a8385e6 0x95c29c87f3096e 0x1a1c26884cd0576 0x29bc15e85c50e1e) (w 0x1a1c34c42bd957a 0x95c1798a6d05a2 0x258407c87e5150b 0xaf442a8847096e)) (q (w 0xaee15d84cd09a2 0xaf609580a501a5 0x12c2545c3b10ab1 0xaec2f64a9b82a2) (w 0x2bfe0a880b28577 0x24da580c3810ee1 0x1a842504937833e 0x2c1628585c09607))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc47d897114dd 0x2c1e1598aa294df 0x113c24b8b098ff2 0x19ba537c2bb14de) (w 0x88c12580c70c62 0x9e410280fb01fa 0x25dc16882cf065e 0x19d412b82af05e6)) (q (w 0x183439686870e5e 0x113c29c87f30e6a 0x1cbc47d8a6f12e2 0xbcc53642af8576) (w 0xabc4ed87f88c63 0x13441578b0892ef 0xabe15d844f12ee 0x1f9439786751375))) (q (q (w 0x2b0c3fc883504ae 0x1fe456b82bb055e 0x1c8a157c2bb1586 0x2bbc15742bb94d2) (w 0x2b8c3fc4977854a 0x25dc3fc82af15ae 0x25de54d84aa855f 0x26ee03785f3055d)) (q (w 0x276e4b082bd08c9 0x25f413c80b7059d 0x1a6c34c86750d0e 0xae41798631150a) (w 0x1f3c3cf849704ae 0x17b426b88f70bd6 0x125c4dd8b070fce 0x2abc0f340b7889e)))) (q (q (q (w 0x31c315865b0bee 0x61c07d80fd048e 0xb3c1688631065e 0x1834504827905f6) (w 0x1cb439a86750d0e 0xbcc15985ed0e5e 0x1e7c3b4884909a2 0x95c22780b71376)) (q (w 0x31e2458862816f 0x1f9a07dc42908e1 0x17cc41b82b31216 0x2de157806f016e) (w 0x12244ed40fd94f6 0x1fcc3f8843d096e 0x3f426684d109a6 0x3f615780b70ff6))) (q (q (w 0x1f4c157c2b51215 0x2de05b80fd0fde 0x3f600e801f04f9 0x17b213ec43308e1) (w 0xbee2278943160e 0x10ce393860d15e5 0x10f44a948638572 0x218c4f5490b8876)) (q (w 0x9e455082d090c7 0x1c8c38e86750d0a 0x218c159830d13d6 0x113c17d84d109ae) (w 0xbee05b82ff04ae 0xc363db80c11225 0x259a3dbc85b04f1 0x1e1c578485b8572))))) (q (q (q (q (w 0xc3412b80bd1286 0x150442d40bd8572 0x4040c38ae6861b 0x192c025842f11aa) (w 0x1c430c885d0cc6 0xb44391867501fa 0x1c7434282cf0456 0x12e3b987a304ae)) (q (w 0x250c05e8aa30bd9 0xbfc12b830d0572 0x12a07ec7db017b 0x17b447b85eb0292) (w 0x1c7434288bb05a2 0x250c05e80fd13d6 0x2dc17f825705f6 0x2f6472867c8097))) (q (q (w 0xad45798aed0d31 0x12e02580b70fa6 0x118a05bc185111d 0x13b207ec43b090e) (w 0xd9c13e414982c2 0x9f615e8468830f 0xd8217dc04b151d 0x263a186c34107be)) (q (w 0x58c19a45418346 0xbea331c2bf0c33 0x12c037880d0be6 0xafe15f8af280df) (w 0x1ba17dcafb0bd9 0x12e02587e915ee 0x2b9a037c0c108a9 0x1ada3c3c25705fa)))) (q (q (q (w 0x10a43f747e9809e 0x218e15a896690b7 0x1262447c6c10c99 0x1b32489c71d0d1e) (w 0x1cfa366c0f50c86 0x6c49988b90cee 0x80c0f3401b803a 0x225c13c401d82d6)) (q (w 0x126a33bc0c112e2 0x103c49348978856 0x163429448b98902 0x3400780349287) (w 0x25f61af80fc92cf 0x1c123c6c5bd0f19 0x3a24ddc5050a0e 0x230c22949db829a))) (q (q (w 0xc2c57e48c384f2 0x1af628186bc8617 0x18a2436c18910d9 0x21924f5c4fd04b2) (w 0x298233dc2550cf6 0x29a647a82ed0472 0x796114816d03c9 0x84e174821305dd)) (q (w 0x12c2537c6cb0cf9 0x10ac4b64a7b821a 0xc6c18e8062950b 0xdb41b7885e951f) (w 0x17c02e857c9537 0x15b418385d89543 0x16fc2448a288bb3 0x2abe20584b09547)))))) (q (q (q (q (q (w 0x134c1298a010e81 0x283c561c7530852 0x1c72507c7570b7e 0x24943804ad78c4a) (w 0x1447586d704ce 0x1c02571c009000e 0x12cc08b82670532 0xe14040840f0812)) (q (w 0x14a4293819f06ca 0x15c0048007000a 0xa663ab85bf0b7a 0x174c2b2858d0e09) (w 0x15fc0dc872d11ca 0x2400380050532 0x14cc37c42998eae 0x1c37f874f0532))) (q (q (w 0x28a42468009000a 0x174426485bf0996 0x134c507805700b6 0x94c50042998eae) (w 0x2b9e49484ec8e0b 0x1b5437f84310e09 0x134c5078ac3096e 0x1c00482990e12)) (q (w 0x2b8a14cc757000a 0xc1413c86750e46 0x2a8c3a98ac904a6 0xad437f47058532) (w 0x2400380050e0a 0xe4432180f68e0b 0x58c22c89110d86 0x1d3c37f83570182)))) (q (q (q (w 0x17242e5848b053e 0x2414c8aa30ea6 0x1c242f98005000e 0x2400380050e0a) (w 0x13ec27e85f68e0b 0x1fd44728ae289fb 0x94c2df85f30e12 0x240038005053e)) (q (w 0x252a507c2990b92 0xb0c3708a0f0916 0xa640048007000a 0x252a14cc7050e8e) (w 0xa642e5494b915a 0x15c2f98320941f 0xa641498a0f00b2 0x166382874704ce))) (q (q (w 0xcc434d88fb1191 0x1402c870702c6 0xaac3a08009000e 0x164383829305e2) (w 0xa4e0048007000a 0x11a425b84d10da9 0x940048007000a 0x1bfa14cc5bf0052)) (q (w 0x1c1c15b82530cee 0x24149870100b2 0xbaa33bc007000a 0x1d7a382c15702a2) (w 0x1c0c00b857f1236 0x14dc21485eb12fe 0x1c3c38686cb1176 0x1c1c27c82530b7a))))) (q (q (q (q (w 0x24003800500b2 0x178c2b787630b8a 0x19dc17883050e12 0x1c1c1498701056e) (w 0x24003800500b2 0xa6614c85ec8cef 0x239445d89250e12 0xadc2e2870f0e1a)) (q (w 0x1c00280590e0e 0x1c0433b870b0012 0x2400380050526 0x1642e287068527) (w 0x19de0048007000a 0x2304365850f08a1 0x283e2c6891a8ec7 0x1d8e47287630ba5))) (q (q (w 0x15fc551c8cf0e19 0x2b0e149829f0cee 0x19de149829f0ced 0x1d7c294819f0529) (w 0x1c1c12985bd0a62 0x24003800500b2 0x2b0c33b870d10d6 0x2492149c293053e)) (q (w 0xadc33bc5c511ce 0x2b260fa855a9587 0x17d2571ca5f0bd5 0x2bbe2e8829300b2) (w 0x1402c82ab0e0d 0xa62578c009000e 0x2bc42e2870d1176 0x1643838aef0e12)))) (q (q (q (w 0xa660048007000a 0x17ac47b8a5f10b9 0x1ce400c85fb14ba 0x21ac45d82530e76) (w 0x1c1c57885c50e1a 0x14003800900b2 0x10b427d862495df 0x2bc42e2870d04a6)) (q (w 0x1c00280590e0e 0xa6614c87530012 0x1d7c0e885a30a51 0x9c0d081a50e86) (w 0xa540cf85bd0046 0x1714386886b04a6 0x2457880590e0e 0xa4e1498005000e))) (q (q (w 0xa4c57780db0e81 0x1c3443582970532 0x1c1c1298af10b8a 0x24003800500b2) (w 0x36e09389ae80b3 0x36c1988125135d 0x49627b89c681b7 0x1a4a149c43b1451)) (q (w 0x297c11742998c02 0x18740b4816b044a 0x1cec39c8019156e 0x10f4234416990d6) (w 0xa401284b702d7 0x8962c1861c8053 0x25ba117c7b70ba9 0x304078863d1182))))))) (q (q (q (q (q (q (w 0x13ee06f81630542 0x1b5421884cf134d 0x37c27d870b0052 0x58c0048007000a) (w 0xa4e24482928c7b 0x3c431d886b052d 0x3040b182550542 0x18f400b82930ea6)) (q (w 0x3c60028009000e 0x221c30981690a31 0x1afc20c841b0c4a 0xd5c50889110d72) (w 0x158c22185c109ea 0x17cc2f285e3098a 0x37417883010606 0x6402d80f1031e))) (q (q (w 0xa8402c873b00ae 0x1d4c060816304aa 0x176c245874f0526 0x24003863d002e) (w 0x22143ab4019800a 0x1c2c34d82930cfe 0x954150818f0662 0x64384830502c6)) (q (w 0x6600280070012 0x19d402bc7231249 0xc14060805b84f2 0x18341828a6c81e3) (w 0x6438389710e2e 0x5a60048007000a 0x1c2c0148a350da9 0x1b840dd80f70182)))) (q (q (q (w 0xcd40cf8245039a 0x18340b48709052a 0x1c5438b886b1206 0x9c0b189710e1a) (w 0xb1c12a82a10046 0x1400c870704e6 0x24ea00cc009000e 0xd542ff402391ce)) (q (w 0x5a61818a3a8053 0xcba00cc0190e81 0x90419441bb860a 0xa4e4728924839b) (w 0x17f431a42c78d32 0x18d60d6852c8833 0xc0413b8205065d 0x1a4e21584528c7b))) (q (q (w 0xa441788ac10dfd 0x1c00280270e73 0x1d1c02c80250012 0x238c34c473b8032) (w 0x1d7c4a580168e87 0x1b8437f81a301be 0x14013828f0586 0x1640128009000e)) (q (w 0xa5c06c80190e8e 0x1d02370c295033e 0x23ec37087071192 0x1c002873b0d36) (w 0x1a6c39c46e18012 0x1401386e10cfe 0x1640128009000e 0x1de2370c0190e8e))))) (q (q (q (q (w 0x643a38059053e 0xa42370c6e10e0f 0x940138739862a 0x58c3a0473b80b2) (w 0x175c393860d0662 0x94013829105e2 0x1cec384870700b2 0x1d1c370825d0dae)) (q (w 0x1400380090032 0x13cc1fa841c800b 0x98421786ca800f 0x6647286988013) (w 0x5142f640258baa 0x12ac2098558804f 0xf242c7855880b3 0x10c42678472828b))) (q (q (w 0x11ce26c85ec87eb 0x1b8607885b712d9 0x1c1e20b82450b59 0x121239dc5650e11) (w 0x1c8c4324741870e 0x140c2cc8ac88e8f 0x62412c827a8e9f 0xd641aa886c84b3)) (q (w 0x1d5e26984ea8ea7 0x6623afc4291401 0x1de614682910586 0xf323dbc12f0231) (w 0x13642f4486d87be 0x25c61f583609297 0x269e09d812f05d5 0xfa514c57f0a85)))) (q (q (q (w 0x96407b8ad90c22 0x21da01fc0c102c6 0x144334611800a 0x21ce002887290cf) (w 0x21e2031c00500c5 0x144344877800a 0x21e6002895e90d3 0x29924afc0051461)) (q (w 0x1451b4a31800a 0x1cf6002873c946f 0x1e2201cc0050071 0x1401b4789800a) (w 0x1f6002807c806f 0x1e201ac0050069 0x143c84079800a 0x1ee002807a8f23))) (q (q (w 0x1e523cec0050f39 0x145624795800a 0x23f600288fc9477 0x259a50fc005143d) (w 0x145474967800a 0x25404881d0800b 0x20ec2a0881294cb 0x68c06f87e08a83)) (q (w 0x2a3e2a08295052e 0x954562c2a10529 0x49612a812495b3 0x34007800b0dfd) (w 0x24a44d74aef8f4a 0x2582494c0c30292 0x17fa557c43d155e 0x149a578c00904be)))))) (q (q (q (q (q (w 0x1cf4133878d068e 0x1e36135850304d2 0x1bda57bc2bb0bad 0x7742a382d30cca) (w 0x3a20eec4f90ad2 0x151e38888b702aa 0x179257dc1ad0a51 0x21a257ec867063a)) (q (w 0x2c1e2f285e10632 0x18a21bc43710c1 0x118a430c3ed0276 0x1cca584c43b0912) (w 0x2c3644b8b0b8ca2 0x18a587c2c30081 0xa2c588c3110626 0x7dc2af4b1384ce))) (q (q (w 0x2c5e00980d4962b 0xc5458cc26705cd 0x189c3cc87a49637 0xd944e185c50e1a) (w 0x134c04b8091075a 0x2b42e0479992d6 0x29cc23940ad815e 0x66c53240af8862)) (q (w 0x25c24b5c053135a 0xd141b049c3868a 0x2c7608a84b094cb 0x1b422fcc5bb0bf1) (w 0xf3c256850b0156 0x13442fc83490f82 0x134c3de847d08fe 0x1cc03b8055099a)))) (q (q (q (w 0xd8a2fcc5bb00ea 0x279c2d64b1f868a 0x140c3e4857d1322 0x25c04a805300aa) (w 0x1ed42fc89f90fa2 0x113c58f85f3075e 0x21c04b809100aa 0x139c23f45f98b92)) (q (w 0x1b4405280a30962 0x16b43e485510a16 0x1cc03b85630aca 0x26462dd8097012a) (w 0xc1443280190661 0x33c3d283f902c6 0x1f4403a807300ee 0x1b4428586e893cf))) (q (q (w 0x1dc506899113ce 0x25c04a807500a6 0x17242f987d108ca 0xd141b085cf053e) (w 0x21c2fc87b908c6 0x279a374c0550b76 0xa7c374889d140e 0x17e43dc84650b9e)) (q (w 0x17cc3e885bb010e 0x123406b45f98b92 0x27141a483a881af 0x15430289828dd3) (w 0x227604b809500a6 0x1ea44b585c703a9 0x2274291852112ca 0x25404885030a0e))))) (q (q (q (q (w 0x122c37445218bf2 0x14843e285330f6a 0x25c0488055163e 0x14843e245238bf2) (w 0x12343da8a650a66 0x14862fc80550a46 0x1072291c6b10839 0x140c4bc45f98fd2)) (q (w 0xbb2358c5210f9a 0x14844ec46e9822a 0x118c358827e8fd3 0x9fe04385bb08d2) (w 0x158c04b80951331 0x1c3448388bb0a32 0x6dc15885c50e1e 0x121c3de87a50d62))) (q (q (w 0xd4429087cd09ea 0x6de02a827f14ca 0x6dc29087990f99 0x1ef44f883ac8563) (w 0x1f3404b80910562 0x15413f8a650a42 0x57427641b7836e 0x12444c3849482bb)) (q (w 0x2c7c29080970122 0x1fa43e28055036e 0x1f3402a8b1f136a 0x12aa0dbc1b70a42) (w 0xc1c197427f8796 0xd4606a82908563 0x284a248c2f90ba9 0x6dc25685c104ce)))) (q (q (q (w 0x1ac622588888a43 0xa6a3ccc4490b81 0xc242eb47e98556 0x227600881169113) (w 0x17024b2c25504f1 0x1cbc48e496b814e 0x1e924c3c6c91307 0x67c0e8818513a2)) (q (w 0x244150825515b2 0x264633f8675012a 0x267a4ccc9b70f49 0x14824cfc2a104aa) (w 0x1ee24dac443010e 0x9544c88297151a 0x1f044da83f90542 0x133426984d10f7a))) (q (q (w 0x19fc03a807300ee 0x74405b8a24936b 0x267c0cf87b90f7a 0xa8412a8ad91322) (w 0x19d404380950122 0x26d44cc40b78cfe 0x17ac397873313ea 0xaac46285ea9323)) (q (w 0x26464c887cd118b 0x1b4412984470b81 0x67c0d58381052a 0x26660db85290a4e) (w 0x25e24cfc347070d 0x1c3443587bd1332 0x26442bf82ab0b8a 0x171438688bb123a)))))))) (q (q (q (q (q (q (q (w 0x5cc0ea49798556 0x266604a809103ae 0x235a05bc0b70e8d 0x11243684747925e) (w 0x1f042e086d18896 0x26640d9878d0e8e 0x2dc3d682c303aa 0x17cc2b1857d0fa2)) (q (w 0x25e43e685af0b5a 0x1dc02a89910afe 0x24403a807300a6 0x2460db8097012a) (w 0x2de0db86e50b81 0x12c43c082e50b81 0x4c1e584ab0ac2 0x2dc04381b700a2))) (q (q (w 0x1f12028c6d10b3a 0x1ec205bc58d0a6a 0x6de17882f9149a 0x1ef426684430a41) (w 0x1c7445d891d0bda 0x14413481b70baa 0x1dc2b187470f82 0x146043807300ea)) (q (w 0x954182872910c9 0x16ba03bc2a7031a 0xca404b809500a2 0x1eb405b807300ea) (w 0x2443d4856300ee 0x21e123861c80a3 0x14c02a80510af9 0x2dc2d640518fa2)))) (q (q (q (w 0x14404b809500a7 0x262202ac0910f52 0x1ec205bc097012a 0xbc417c81d91632) (w 0x239437885d50a8a 0x13e405b85eb0e5a 0x1dc3d680550f92 0x1ea403a80730652)) (q (w 0x15602887d10122 0x1542b280530f91 0x25c04a87d100a2 0x1ea2028c0910f52) (w 0x142029c091132e 0x14e2bf80530c0a 0x37c39786c91595 0x134c3d287b90bde))) (q (q (w 0x275c2ed87bd091a 0x2443d4853b0f6a 0x1f144cb805100a6 0x14604887a90a6a) (w 0x2ba2029c2b50dc1 0x81c125405589aa 0x1d61ec84f280e7 0x1de104820d066d)) (q (w 0x11c4048ca590ba5 0x174a04ac4d30852 0x34a04bc4ed13ba 0x7dc2ad40b78026) (w 0xa6614c830e836f 0x662290c3150bcd 0xe1442b457d82ea 0x181607785ec8b5f))))) (q (q (q (q (w 0x34a226c44d0b81 0x134427546d18022 0x1b9621d85c08dc3 0x272a394c15f1309) (w 0x1c6c42047818542 0x3451d478d906e 0x1ea602889148f4b 0x2c007800d0e79)) (q (w 0x1ec649f87ad80a2 0x34005800f0df1 0x140c4dd46f980a2 0x1ee605589da8f6b) (w 0x2c523dec409133d 0x141c29747c58a16 0x1f262ca8afa8a5f 0x3c219dc33b06e5))) (q (q (w 0x1d743e140f1856a 0x1f0e21f889086e7 0x2a6a33dc2a10cf5 0x7c3a947cd8062) (w 0x1d4e2da8af0803f 0x131a3e8c43114f9 0x18a261c4c300be 0x2212263c0510256)) (q (w 0x14d43f948578552 0x1e9602887a49123 0x1e9248ac0f10fb9 0x14d43f8493f847e) (w 0x261615787e692f3 0xeac1d683e506c5 0x264629a87fa9313 0x34007800b0e11)))) (q (q (q (w 0x14cc415499780a2 0xdb434188949333 0x10a44e385b906de 0x267e09b8322912b) (w 0x269606082b51349 0x26d60b18ae712d9 0x259a448c8911085 0x2bca4b3c0510016)) (q (w 0x1f543fe89bb8552 0x271e0558116938b 0x45a4e5c05d0995 0x275e25984ab025e) (w 0x27662148ad70ba5 0x1ff24edc3e1079d 0x14cc3ff49dd84ba 0x27c649685ec93cf))) (q (q (w 0x15fc4fcc9e312d1 0x28360d581d2940f 0x284e2f5892d0921 0xf7251dc9f10ba5) (w 0x72c02043dd8802 0x15b42fc41cb80a2 0x1d5c1ac812706de 0x26bc23885d30bae)) (q (w 0x1b2447289f50c12 0x1cbc39687330c1e 0x17e626988830852 0x2ca52ccadb0e49) (w 0x39c03c4a7d82a6 0x2a6e29b87fe951b 0x202256bc2ab1015 0x4341764adb8b02)))))) (q (q (q (q (q (w 0x2ba6204852695cf 0x1c024e3c14d138d 0x2bfa578c26f04da 0x2bee2de85bb02aa) (w 0x2bf60288afd0bc1 0x34005800f0dad 0x12d42584aff80a2 0x2c663a98616962b)) (q (w 0x3a2533c15714cd 0x3c30f4b1f8146 0x219c2ad461f80a2 0x4ec1904b2180a2) (w 0x2c460288b109647 0x11a2592c47b0f09 0x2c9e2dd83eb07da 0x2ad6028800f1569))) (q (q (w 0x142f1821b0521 0x8640cd4b2980a2 0x12e425a80629657 0xe42964b2d80a2) (w 0x1e94005800f001a 0x10bc0174b2f80a2 0x53c3db402f885a 0x18423dbc2ed05ce)) (q (w 0x144433461180a2 0x21ce028887290cf 0x227a031c05100c5 0x144021489f80a2) (w 0x10602880408087 0x21a243bc05110ed 0x14443c486980a2 0x28560288a1490f3)))) (q (q (q (w 0x28da518c0511461 0x1440074a3780a2 0x2e028800a801f 0x1e42006c0510019) (w 0x1443ce479180a2 0x1e5602887948f3b 0x287a47ec05111f9 0x1440024a1f80a2)) (q (w 0x2c1e0288b06800b 0x2c3a589c0511625 0x1444304b0f80a2 0x163c2c8800a80a3) (w 0x2cc63438a3c90c3 0x68414a4b338e5a 0x162a0d0c2a704be 0xa2a2c5c5eb11ee))) (q (q (w 0x25a44204b358592 0x2ce618b8a36966f 0xc6618c831700c5 0x2cee2df80d10521) (w 0x2cf6176814f0231 0x14aa59fcac10fb9 0x235a54ec529153a 0x125a0cac1154a)) (q (w 0x2d0e2f285e10af2 0x178c2f084bf0009 0x298e18b8a62968b 0x18a5a3c4891405) (w 0x2d26255810d078a 0x12b25a5c43d12c2 0xfac0314b499692 0x2d365128b09026e))))) (q (q (q (q (w 0x24725a7c92b0e39 0x2a64269832b1352 0x892195cb4f0bae 0x5dc0e842258b0a) (w 0x2464277417782fa 0x164412685ac89df 0x100e20183849233 0x1d0e17c874315e5)) (q (w 0x3c005800d002d 0xe0c00580389533 0x24fc2954b518702 0x2d56182833096a7) (w 0x34a5abc3810071 0x1fb25acc4670ece 0x2d5c29347ed8a72 0x2d761be852c96b7))) (q (q (w 0x28325afc5bd051d 0x286c2584a0d8326 0x1ce25b0c43d155e 0x15ec2f1473984ce) (w 0x112413f4b638636 0x2d9625c8a2484ff 0x2b9a5b3c23d0651 0x15c45188ae79622)) (q (w 0x1e425b4c2670ab6 0x20fa5b5c063078a 0x141c2e04b6d89a6 0x2dc6269883a96df) (w 0x213a5b9c4d31081 0xb0c1454b759322 0x2bae575885096ef 0x2de640984291021)))) (q (q (q (w 0x45a5bdc17d0b81 0x8e42ad4b7d8256 0x14d43f742418482 0x7cc0c147ef9062) (w 0x7ce23c83848307 0xc8602f80610641 0x2dfe224844b00f5 0x1f25bec0a516f9)) (q (w 0x213a5c0c4490896 0xe125c1c8530b02 0x2b6c4034b85867e 0x286c1a0807c95b7) (w 0x2a0e12b8a82970f 0xb42305c60b0e7d 0x2e2640d880b04ae 0x12122a0c5410fe1))) (q (q (w 0x9ac4df4b8b8f72 0x12240518480937f 0x112c58e4b8d944a 0x2e3e005840b163b) (w 0x2e463588b870955 0xa42376c6ed12fd 0x2c42594b939622 0x204c06f87d6972b)) (q (w 0x4e409d8290972f 0x9a413587889733 0x20dc21488409737 0x2e4e1338b92973b) (w 0x157a5cfc4d31079 0x25a45174ba183e2 0x2c08b4a2f8bae 0xd841f484aa9747))))))) (q (q (q (q (q (q (w 0x5445be4ba5861a 0x2ea65528ac0974f 0x27725d5c91d1079 0x2e9c25849dd84aa) (w 0x7bc2af4bad8956 0x28c3c44baf8a16 0x2a1c1674bb18902 0x2ed62068a1a9767)) (q (w 0x1e25dbc531109d 0x8ec2af4bb98222 0xb243904bbb8ab2 0x2efe0518034977b) (w 0x14be3d6852f0e79 0x2f0641d89b30fc1 0x1625e1c4d31025 0x110c46940598792))) (q (q (w 0x2ae055803491a7 0x1f8a5e2c40f070d 0x206442987f7057e 0xbe418287fc857f) (w 0xbe449287fc8fef 0x68c51648198bae 0x28b64ac88ea8347 0x2f1e0d180bd11d5)) (q (w 0x1df25e4c08116f9 0x60c006477d8106 0x2f2e0fb82ee8307 0x15125e6c1630fc1) (w 0x6bc0064bcf8de2 0x60e13685070306 0x2f2a5e8c11305dd 0x9b45264bcb84da)))) (q (q (q (w 0x2f4e172855e949b 0x25dc02c8bbb001d 0x2c4417340598892 0x2f5e27c885297ab) (w 0x120a5ecc2670b81 0x2f52241c039006a 0x2f565c982670422 0x202a5edc9251011)) (q (w 0x44c2594bdd860a 0x214a5efc449001e 0x8e40fd4be180ae 0x2c445f1c8f505da) (w 0x272a5f2c4b307c2 0x84c59649cb80c2 0x2fa625a8b9297cf 0x1d0600789670e81))) (q (q (w 0x2ad2564c5911591 0xf842654ab58016 0xba42598b2d0276 0x2fae08a86b10426) (w 0x12ac08683c100c5 0x1ac25f6c449095a 0x2f96133811517ca 0x17aa5f7cb2d08d1)) (q (w 0x9bc374492f925e 0x2dc44bf8b9e8dd3 0x2c725f8c8bb11de 0x2cb44b04bf3879e) (w 0x2fde112861297eb 0x2fbe21e80d117dd 0x9f65fa8b2d04f9 0x5aa398c6f50e61))))) (q (q (q (q (w 0x36407a4bf9819e 0x2ff6472896897f7 0x15f25ffc3030661 0x255c42e457d8422) (w 0xac214cc5fd0532 0x239444442b18492 0x7c403149578e1e 0x217444485fc9803)) (q (w 0x3002601c4d509ae 0x301617482e7021a 0xfba603c0050bcd 0x2c30f4c098846) (w 0x22c04683348c3f 0x99c5888c049817 0x2d2e5968b4a980b 0x1e72606c26f17d5))) (q (q (w 0x2a3cec50b04da 0x23a417784e103ea 0x110c08a826f17d6 0x7c40cb821e981f) (w 0x18a608c311049e 0x12ca573c26715ce 0x2b245ef4c13821a 0x2b2628483cb028a)) (q (w 0x9bc5f58a7d0015 0x2fae09c806294fb 0xf143e24c15878a 0x3066475880e982f) (w 0x1c6260dc8eb102d 0x304238cc5090796 0x9543fa4c118ae6 0x307e2bf895a983b)))) (q (q (q (w 0x13ca610c56b0ba5 0x2a0a047c08f0116 0x58c0624c2381f2 0x309e0f283d4984b) (w 0x27264e4826f0b81 0x5aa614c01101a9 0x21a450a812d16c2 0x12dc43c8a950bc2)) (q (w 0x30ae11c82e896c3 0x305a616c26d05d9 0x23ac3f34c178ae2 0x291c5cd4c2f8fae) (w 0xa961528980948f 0x1f25cdc3c50631 0x5ec0d94c31822a 0x266c4bf4c33846e))) (q (q (w 0x7e05d801e9337 0x30d642088eb1025 0x2fba60ccc191055 0x1c7c3744bef80ba) (w 0x170438fc5bb022a 0x22ae45589c4986f 0x16628483cb00b1 0x1baa4a7c94f0fc5)) (q (w 0x20f2375cba3001e 0x12945f3494f929e 0x2c661b68b18894b 0x5aa5d1ca310289) (w 0x2bfa5f3c96116fa 0x12ca17fc3f905fe 0x112c6064aff87c2 0x30e60d1884c981b)))))) (q (q (q (q (q (w 0x201a440c3c51101 0x19840804c3b89ee 0x88c0a08ace8cc3 0x18a0a0c32f0662) (w 0x1f8a111c219025a 0x22143f14acf82c6 0x30c00f4c3d907a 0x129c2bb8bae803f)) (q (w 0x160441944a790ee 0x2ebe2c088268aef 0x3a261fc5811079 0x216c3f84c418026) (w 0x5ce0b9803690b7 0x310e3f382af1019 0x6ca622c81d106e 0x1ef45c5423d847a))) (q (q (w 0x311e22184ad0956 0x2cc2624c533101d 0x6240a04b3181f2 0x312e0c9895e8283) (w 0x17cc5b188771685 0x313629a87ea96c7 0x18c2447c88f08a1 0x24345084c4f954a)) (q (w 0x17e62fc891c921b 0x2dc417d4c51903a 0xbea629c817109e 0x315e4168c5589a6) (w 0xd5c4474c59906e 0x317630689ba98b7 0x23ac26987270fba 0x9743af4c5f85f6)))) (q (q (q (w 0x21045b9875f8fce 0x204262ccc5918be 0x1d243d7881318a2 0x31666298c5198b2) (w 0x200440c80190c61 0x198200cc8370fb6 0x22ac2c4801d158e 0x17ac16782d1138a)) (q (w 0x1834217897f14ba 0x19d431488bb0d0a 0xbe4391871d0e4e 0x198662189dd1032) (w 0x251416184f70032 0x236c24b8c49053e 0x306a455c5cb18b2 0x205c42787e10866))) (q (q (w 0x172c14f88ab0867 0x2b1e35d87d69157 0x2452441c8831055 0x206439186290852) (w 0x2dcc35d87e6922b 0x14cc3ec4c599082 0x644c2825701e2 0x206448f805298bf)) (q (w 0x2044630c81d0fae 0x644084c5f98be 0xa7c27b86608033 0x125c00c8c610032) (w 0x288e5118c5098c3 0x94c2db88930519 0x2ebe2998bae9127 0x2efc01a826b0ef1))))) (q (q (q (q (w 0x12cc3de83cb090a 0xb4407c8baf09ca 0x1c7430786851126 0xbe44758a2d0e46) (w 0x171c2458a230886 0x22ac4e58b2318a2 0x89c20d86149157 0x29742f582f505ee)) (q (w 0x2b0419a83f709e6 0x58c34d86dd0e5e 0x122c45589989447 0x317c4f348ab98a2) (w 0x3124628848b1156 0x1702455cc510916 0x4e45cc877902f2 0x25441d783e70996))) (q (q (w 0x2c3c4a28a4706ea 0x11f44e58b230586 0x314445585cf0886 0x318461d8660875f) (w 0xa7c24b83af0032 0x313200cc8ab0b9e 0x31843fe43af8586 0x22ac2e78019075e)) (q (w 0x10cc15487e08033 0x10ce14f8432875f 0x35200cc019075d 0x311a095c0a50256) (w 0x88a1d7c5cf0916 0x4ac146828f0642 0x641d78c508447 0x24741d7883a8643)))) (q (q (q (w 0x213c60d871d1176 0x15a00cc0190642 0x68c3e943218c52 0x1c9c33f860d15e6) (w 0xb0c62688eb0e46 0x2bd43fe41a3853e 0x1c9c306829f18c2 0x68e00c81a31032)) (q (w 0x20dc62182c31321 0x10cc00c81a3103a 0x95c4ec40198032 0xebe4dd87d88347) (w 0x215a219cc5d0e4d 0x2a9448e466184ba 0x20b440087db0c62 0xa8415487d49157))) (q (q (w 0x10d621a88ec928b 0x20b2476c1631335 0x134c500499194a2 0x27664098b790fae) (w 0x18a413c84291511 0x279e2f5872f0cea 0x1f5421484d30d89 0x73c14f89e71006)) (q (w 0x8642bf859b047e 0x178c2d5840705e2 0x12f443b8869049e 0x72c1d4423f9442) (w 0x123c4a084090802 0x17241b184af0696 0x15e4224812d0b96 0x178447e85e510d2)))))))))) (q (q (q (q (q (w 0x8fc45541cb8be6 0x17cc0e5804b047f 0x2d8c4ee89d916c6 0x101c12841cb8032) (w 0x93c43482518b62 0xb1425d84bd10ee 0x110c46d85cb11fa 0x645b185f30396)) (q (w 0x178c10b82508397 0x12ec25e887710d2 0x129c2858b7a86c7 0xb141d281d10366) (w 0x16c410c85cb0b92 0xd8c10b85ab0b22 0x15bc2f1887716c6 0x72c1d2c5f3152a))) (q (q (w 0x122c45f40198032 0x10061548ac08397 0x2a1c54144a78fba 0xabc3ec46c58bd6) (w 0x238443148fd8ffe 0x2506298884a91c3 0x13b24ecc24b0665 0x23419b49e782be)) (q (w 0x874028408b8116 0xcde1a0886c80a3 0x7ca436c26715e1 0x142c3ca41f3881e) (w 0x280621e8b148f2b 0x1ac2528c21d1699 0x11045c64a83971e 0x291e2df8a46950f)))) (q (q (q (w 0x29a2544c06117a9 0x1845944a6984ce 0x2a961338be2952b 0x63a1b7c36f09b5) (w 0x45453e418f856a 0xa66605829889b7 0x294201fc2b5007d 0x10ac24f4a5180a2)) (q (w 0x19c443187e4893f 0xbcc12b84290c4a 0x6440d883f106a 0x29f600c884d09ee) (w 0x315c12b82731229 0x20442668ac6922b 0x22aa48ac9151026 0x10a42534ac784e6))) (q (q (w 0x1cbc39a86290c1a 0x8fc2f285ed05e2 0x261402585f3074a 0x2454266825704e6) (w 0x204a11fca7d158e 0x8fc3eb88110d76 0x1c2a11fca7d099a 0x3438144a7801a)) (q (w 0x129a381c00b001e 0x2a02253c00b001e 0xcf439b818b02de 0x1c6c23882d1059e) (w 0x1cbc39686c90d0e 0x205c17985ed1252 0x1e4c418875d1076 0x8fc2d985b509ee))))) (q (w 0x5be53e84cd092e 0x1d9426682a11129 0x213412b879b0f96 0x20d441f881b14fa) (w 0x5bc42684f702de 0x315c5b1883682df 0x11fc16f1002 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,139101912670389),(3,12988021089598224007200),(4,229254751756307),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,9187514498682141180090),(13,30789882757125),(14,1342130966160039973),(15,25692219556204164505796614),(16,22817710085),(17,3121273),(18,176480005750844),(19,25635856415),(20,119989023854011543407607812),(23,255041340828965965948392701956),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,56498437496288963642952000015119204356),(32,1376393),(33,1638537),(37,12080971835),(39,15089778950057228369924),(40,15906611389),(41,1531292598487392281),(42,193519348686880),(43,28186746933),(44,1062978719441445059),(45,4611956265194912890900),(49,13691617436),(55,12544168821175362166809),(56,14942214005766452543494),(57,1369127825113989160),(58,193521361985568),(59,1441211807900737568),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,12080996517),(67,117570913870297109673148422),(69,175925887434769),(71,2883601),(72,23019364460),(73,1319068),(74,563009332888379462),(75,68726725263392),(80,127242468005662085500534803),(85,106663500800151),(86,15167840403),(87,53882177380402),(88,837767947586076827),(91,107214464581781),(94,3121463),(98,10182836931263069331474),(99,9187519002281500098761),(100,10182981059645553180693),(105,98966516703378),(106,116558702747794),(107,9187455940339495567509),(109,12545227169837714178077),(114,10256777031044749778962),(116,10604437650),(117,14362534034),(118,14362591383),(119,210560503685145),(120,562996686222671897),(125,1540282755446382662),(126,990910129817329860),(146,3800452665383399768117),(148,15384854791045540691988),(149,14228349077),(160,3568263526443506216376050355430193412438188050),(161,1270046982970499095),(162,1062978719844098255),(164,23623090205),(174,193520354975769),(178,97318457409704),(180,11363577186163293044765),(181,990912328840544404),(183,69521315265632343302275125),(184,127243058301481241373081635),(185,106663836426386),(187,806241101665296520),(193,8523323606392395554974),(195,1540282755446284355),(197,1270064574820999191),(199,382838957232504857),(200,10773132750418941878306),(204,94569275629730),(205,98967590576290),(206,98967590600869),(208,20804083747),(209,37782916801077680915570741),(212,10847144907794660253730),(216,95668787273890),(217,126455515504802),(219,8781713157805590405283),(220,25636487255),(221,1441220603993825328),(229,1121514518205604009),(230,16040583326),(238,3947936531135578087450),(242,1342104577746755623),(249,1004422027338637506),(265,855786745484386458),(273,76170148892979588765204635),(274,14352066847730554765318),(279,37782916629923850497703956),(286,126456656355490),(287,5050889509923921995719197808295995),(288,1062978719843868847),(293,1369121227842879528),(296,1153051260670771376),(300,1387139475112747028),(318,67103463621898386485444780),(319,1058467972988494019),(329,27985420341),(332,3568288024780407053774371482440652963352461316),(337,1071985917487964323),(338,170432422912022),(343,46733204037657),(344,1441220603993759785),(349,25569468472),(350,12080865429),(351,11807051242935554474090),(355,21542969397),(381,8389378107),(383,62266542709692423493099581),(389,208915598319661),(390,13624737989),(396,139101912670395),(400,563003834994434098),(402,1564858),(403,1121514519010992287),(405,8389599319),(406,1261048030589820948),(411,119860593516741),(413,30830375736082308503060484),(421,70730351792736862132076698),(424,64080005230596461146898578),(425,3791242392715865111832347824879312316426928132),(432,112163609419970),(433,1153060607660613832),(439,56630687973455),(440,12027664488512367419458),(441,569483248557709473859642834972),(450,963883583378350274),(451,1035941177416278210),(452,1035945575462789314),(453,1035950524204638402),(463,8781713147908308115632),(466,1139547610694861019),(471,1441261840310534203),(490,7343049350197241128486661276581930),(494,14027415752),(506,188022595969046),(507,25638469711),(508,927840490963058740),(512,21475328025),(513,963885232645791938),(515,140753327743152),(524,10293625490892744949764),(526,1513254010252525640),(530,12013781143),(537,209465354182681),(538,14351958748145626693636),(539,14647124667723489001476),(550,8338910223697456808099),(557,27985420396),(569,25636331607),(577,8191327264457073377426),(584,208915598770235),(591,1558295504554115098),(594,67405768890801585246396594),(595,954876382378442836),(609,138553297944788),(611,112161730027669),(621,5111716931694100839933007115747475),(622,25636298783),(625,14967062742),(626,129206710608035),(631,60479448416288),(637,47834460495897),(638,1751954682080706564),(640,1896074272699867186),(650,3449189),(655,1612347497383510054),(656,1139540462862295221),(657,1765455589385273416),(663,589329282504779927391449628818),(672,93700237486280253547135032),(675,1040449725718405266),(681,72241988714110318246510746),(699,1053958868487168084),(702,11476992165),(707,186922681409555),(709,115456326942333165382008838),(727,571996610354788228586875986083),(732,237501088940082),(742,209473609875512),(748,25502392365),(749,16980582616),(763,14351864145614343290884),(764,4612149937023467257860),(765,14499438098204019703812),(766,14499483139698522718212),(767,14647012050793696116740),(768,14794631044877875544068),(769,15089787958356128956422),(770,51681073471513),(771,9335052420825128517834),(772,186922815889476),(773,18790940677),(774,3547457),(775,3449173),(776,1139541013624758459),(777,14315015698961427202052),(778,1582216129875072045039775274549252),(779,14610163604140780027908),(780,175925618933785),(781,130869835760325128897200163),(782,14351918195407746891782),(783,927837192025522216),(784,14610172612439680614406),(785,233103042428978),(786,227055728476210),(787,3383639),(788,231453774987314),(790,3252501),(792,175925820301337),(793,3350805),(794,1071983718196175017),(795,3252503),(796,3318039),(798,11807303346649225904173),(799,3449113),(800,3468379745759724617748),(801,3547417),(802,3186971),(803,3219739),(806,235302065684530),(807,3514711),(808,3514715),(809,3219749),(812,3481897),(813,3186987),(814,3219755),(816,170430141259801),(817,175925082005529),(818,3547451),(822,92364815532055),(825,3416373),(826,3449141),(827,68727597367349),(828,3547445),(829,68726724927510),(831,3449143),(832,2810167),(833,3547447),(834,3383611),(835,3416379),(839,3383643),(841,186923084324884),(842,106663500726277),(847,238048294404128),(848,3416411),(851,3187019),(852,3219787),(856,999920078253678739),(858,1274563230001889352),(861,423386199433322521),(862,15772475590),(864,3514709),(866,60477099384858),(868,3449175),(869,229254751731762),(870,12654718653737749102600),(871,106663500726289),(872,98966986522773),(874,981891382267494490),(875,873800593164091450),(879,2891870),(880,23623065680),(882,124259244089522),(883,68727597793336),(884,986391685037899923),(885,38884422113922013366774196199052525724),(886,24092958823),(887,3383659),(888,3416427),(890,3481963),(892,1035941175671111782),(893,8389042198),(894,1135019818724262044),(895,106663500726296),(896,873797294629208116),(897,927851486079336520),(898,1004406083547381919),(899,130857722060849),(900,1135013769598091388),(901,954869784503271508),(904,1040453574143418569),(905,127008023011496),(908,1071985918628880557),(909,188022327517206),(911,71032767724088454567911571),(912,6789217068525479542932),(916,193141617416390632146481496068),(917,959367887847751827),(920,3137899),(923,1540282755445907475),(924,1139513522209980564),(925,9298032800547564527723),(926,8781690634857503539346),(928,569519521387309359252769194142),(929,68723436617753),(931,8389492827),(933,8781713157805590323373),(935,1062978720179380399),(936,1724930340168548422),(937,126045163792461872479911940),(939,23623032912),(941,124259109609619),(943,9297717511186293628987),(945,1878069769795158066),(947,972894631594852509),(949,119852807938071),(950,2809950),(951,1376313),(952,130857387475139),(954,129206912049330),(956,75262569062031781549850772),(958,14967029935),(960,169328817643556),(962,14967029911),(963,11363577187812560371741),(964,7969961829224152318098),(966,12618707971185402937366),(968,1071985919098699932),(970,1071985916481134748),(972,124259512377522),(974,1071985916682657955),(976,1441220604195176496),(978,113261375971486),(980,113262516822174),(982,8781690634858308944030),(984,8781690634857973399710),(986,127008827916394),(987,66801195160903945496641682),(988,1269911),(990,126457461932231),(992,981897980142665818),(993,7969961830873486770324),(994,1062978718233223331),(996,127008761045161),(998,2089303612203088261587729672962052),(1000,38094199978326897737713573073544388572358448824324),(1012,170432422789142),(1014,13423149177),(1015,126458065649748),(1018,15348663965057452277810),(1019,102266662002749),(1036,208919693000829),(1039,116561655160916),(1067,170430141186073),(1068,1071986469458452675),(1069,963886879764799528),(1070,14462598659850004201478),(1071,1582191371073917402547305542893572),(1072,131407411396755),(1073,11363577188362316300313),(1074,208915598770229),(1075,139104127639708),(1076,16980484252),(1077,3383607),(1078,106665178718260),(1079,1062978719374139562),(1080,71939609518613187676946601),(1081,8781708649255677542556),(1082,770080),(1083,139103053766828),(1084,140754468643004),(1085,441399498229973051),(1086,1058472920119468213),(1087,1139541563380875466),(1088,8781708649257825427661),(1089,76169705891854106778853461),(1090,1396163716999168025),(1091,3481957),(1092,25502392349),(1093,544759813722670512407171031194),(1094,8154316667325106069658),(1095,441399498229973042),(1096,126458468302938),(1097,12544632748019657908275),(1099,1558297154224300058),(1100,3129567),(1101,1630363545428901930),(1102,837759151493054619),(1103,131404995747998),(1104,563010433742094389),(1105,1630371791967707210),(1106,129208120066218),(1107,8781713157803979694253),(1108,1121518367436087446),(1109,963886880570114107),(1110,9187518998432269516950),(1111,968391031363518614),(1112,186923084324869),(1113,60476898033702),(1114,3137879),(1115,1040449725718405270),(1116,569519823655680271254642270358),(1117,3383679),(1118,3137913),(1119,136903694655657),(1120,3416405),(1121,25692699203085725853958164),(1122,991342),(1123,27918278712),(1124,25233924121),(1125,544982289659396116),(1126,8670969634171383210138),(1127,3383406),(1128,27649843256),(1129,986406529182982294),(1130,14499523693536048365572),(1131,3129435),(1132,170978017976361),(1133,140754200223945),(1134,140754200223957),(1135,136903627808952),(1136,14130588799418749042713),(1137,27985420348),(1138,3416445),(1139,3121529),(1140,1058466323385409690),(1141,25502392379),(1142,481941789004464153),(1143,3383390),(1144,2531422),(1145,136903493492920),(1146,855787295844245658),(1147,3129423),(1148,14966841518),(1149,3449209),(1150,900818887225442363),(1151,2629943),(1152,1121514519010910377),(1153,3514649),(1154,13909097250749998612488),(1155,3416421),(1156,210030343872544),(1157,14295916639),(1158,210562181570580),(1159,25300811808),(1160,382849953355268116),(1161,1715923141182242890),(1163,3137889),(1164,1062978718635778217),(1165,1071983720075550921),(1166,3129431),(1167,3121493),(1168,20737663036),(1169,8080529691030267969683),(1170,25502392373),(1171,1035941177416278213),(1172,423386199433322525),(1173,3383383),(1174,3137917),(1175,8389509228),(1176,130857656180934),(1177,188421),(1178,130857386663975),(1179,1071983720074371111),(1180,127008761372879),(1181,3080313),(1182,25233924149),(1183,131405465313438),(1184,128658296479850),(1185,129208120262822),(1186,1474617),(1187,15436677288),(1188,84627500849882925092773908),(1189,210014103625815),(1190,8120942648),(1191,10331230641245011771412),(1192,121510263562434),(1193,14631485535),(1194,15503581347),(1195,25301065757),(1196,3121262),(1197,8389509180),(1198,136355481845859),(1199,7822248249102035091602),(1200,999920078253891738),(1201,14228742341),(1202,1387141674337476628),(1203,113261375897751),(1204,25502392427),(1205,124258908020883),(1206,1531270608053510169),(1207,1531271707766464537),(1208,130305551278274),(1209,8120942617),(1210,421968579764885571889299513454065415749638),(1211,990912328639266975),(1212,117659019305046),(1213,193520355377177),(1214,990910129817362633),(1215,25636462695),(1216,170428060835862),(1217,3440727),(1219,2809943),(1220,7969948313477736579208),(1221,770073),(1222,4611956265194912890921),(1223,170428262187046),(1224,117661971939351),(1225,579422437386256546727319847066),(1226,16980582584),(1227,1135020367473262716),(1228,138551887888487),(1229,481941789004464160),(1230,170428262187030),(1231,1135011022027194517),(1232,170428060835878),(1233,8634112169872106864802),(1234,1261054628464893974),(1235,995399983804268701),(1236,25703464992),(1237,7382745120),(1238,140754199945385),(1239,186922815889428),(1240,186923084324937),(1241,1540282755446358041),(1242,423385099720368153),(1243,23623090201),(1244,27918057497),(1245,175930249535513),(1246,51682885648409),(1247,959370086870974611),(1248,25502916733),(1249,130307363242181),(1250,1441254147420561460),(1251,102265051635863),(1252,1053968770736283795),(1253,138553297895597),(1254,210562181644356),(1255,3137847),(1256,93090424309049696622772249),(1257,136903627710648),(1258,9187518998432739565704),(1259,67103463608383188885553298),(1260,96725281459808418746662944),(1261,1053963822665654466),(1262,12483723315),(1263,23690453052),(1264,68725785460768),(1265,25569378398),(1266,68726859595870),(1267,23623090207),(1268,25703718972),(1269,231452701007907),(1270,71335294326897291684176051),(1271,70730351788226115544768659),(1272,3121246),(1273,712729),(1274,3514721),(1275,23623065625),(1276,68726859587678),(1277,23019241566),(1278,1387141124581662740),(1279,28412966863738570193182742),(1280,986405430141468826),(1281,999917878962200774),(1282,1071983720075174051),(1283,131400029003870),(1284,11363464597822077575204),(1285,1017928977594400948),(1286,8523224523902394065032),(1287,1058472921193439433),(1288,186922681573396),(1289,68726859595835),(1290,139104127262869),(1291,999917328870719511),(1292,8043757814362546061384),(1293,128656686538949),(1294,126458467663945),(1295,1153060608599883932),(1296,15705358435),(1297,1039891698072895413919531712516),(1298,1121517267924459668),(1299,851282596235452572),(1300,13356519129057466269770),(1301,1121522764475736245),(1302,8389509179),(1303,208922914275453),(1304,15906726044),(1305,112712626946228),(1306,8120918041),(1307,139103053717676),(1308,8707827083075684679856),(1309,8389492830),(1310,172627352576026),(1311,128657827389637),(1312,981901272838471763),(1313,15200369335909667225608),(1314,124259512541362),(1315,8191327264457543295155),(1316,828755249295925287),(1317,7969961829224622350486),(1318,1058450378654703779),(1319,210013902397534),(1320,1121526613773295805),(1321,855787295844130979),(1322,127006881947811),(1323,1540282755446104089),(1324,25569247257),(1325,188022595969094),(1326,3129375),(1327,1396176911138701359),(1328,1067481766225600674),(1329,9335110951675620638893),(1330,124808261599429),(1331,1004406083547447455),(1332,71637488735172821102379162),(1333,1135028616360861876),(1334,175925887410201),(1335,170980635459634),(1336,186922681647181),(1337,210563054059570),(1338,53882378666034),(1339,3407966),(1340,234991013062446315211670636339429334481052863421349894),(1341,8117553796212875288733),(1343,51682885648454),(1345,8117553783566612283539),(1346,1531273906789720089),(1347,9187469458837174010003),(1348,855786745685713044),(1349,1071986469458690123),(1350,968380583385489559),(1351,93700237486280246030647337),(1352,23623090193),(1353,140754200207561),(1354,9445872475962764271764),(1355,14362771508),(1356,963883581633183830),(1357,109963243364404),(1358,8523413693230766112934),(1359,481941791286378546),(1360,138554371817629),(1361,3088494),(1362,70729097265500169176367258),(1363,47832782774297),(1364,995415378645057725),(1365,193520355352649),(1366,11363460092572981411860),(1367,990912328840634522),(1368,1121514519010205719),(1369,119860189937705),(1370,1117005968963780728),(1371,14351949740946371952644),(1372,231452902572105),(1373,900818887225417780),(1374,138555109474428),(1375,18444864051511679574884911520489275398),(1376,175925887434777),(1377,8389599285),(1378,170427859484710),(1380,8707921670763829551291),(1381,1540282755446382614),(1382,11053554020163295020783789603717998995456904970244),(1383,15704342561),(1384,128657222557782),(1385,462798143642073377909074563627525817286660),(1386,136355146301539),(1387,136351521906740),(1388,20804182054),(1389,1053968768722395188),(1390,25703464985),(1391,16643334161),(1392,128654940856372),(1393,1720545485716340783),(1394,1121515618521759768),(1395,8080592741425252499626),(1396,1071983720075485387),(1397,1117021365884354671),(1398,229256563482677),(1399,113261375897624),(1401,1441220604195176473),(1403,68727597400120),(1404,27985420347),(1405,1022439721631121555),(1406,1153060608600146101),(1407,8191349784655307579546),(1408,130857387614403),(1409,15385007945872021471258),(1410,129206710583459),(1411,140754468700347),(1412,1121517267924459716),(1413,3137883),(1414,1724930340437008410),(1415,136901614280841),(1416,112162871140533),(1417,918837140670292132),(1419,116561320050837),(1420,4649845584685884998822760966442413308141158404),(1421,1139515171880214698),(1422,990912328102273171),(1423,10604437653),(1424,9335124487216131555484),(1426,14966907031),(1427,1067477920552427668),(1429,103915929772194),(1430,121510733455532),(1431,1071983718733037726),(1432,229258576756795),(1433,210560503734298),(1434,9150431836807632322724),(1435,1711506411228061782),(1436,1139532216055341243),(1437,7859263338287885222045),(1438,539799590273130441112164728978),(1439,1441269534274584632),(1440,50031806054425),(1441,140754468700341),(1442,1153060608667197621),(1443,1121518367436087494),(1444,71032583247640519694049452),(1445,8670969634171584471212),(1447,3121239),(1448,8523364145386782736542),(1449,8818584123005728243870),(1450,1441220603993825312),(1451,1040449724778561682),(1452,7969952822025031942290),(1453,8781690634858912825490),(1454,1071983719337238694),(1455,1022418282630906004),(1456,140754468692181),(1457,139104932815029),(1458,9187464955237546303636),(1459,12819161246),(1460,71939757254719004244091050),(1461,8781708649257690824860),(1462,136353804124255),(1463,127007687327907),(1464,126458199326815),(1465,138552827412575),(1466,138553901514876),(1467,9187325324955051434148),(1468,963886880972759098),(1470,102265185853589),(1471,120410684645538),(1472,120410684907682),(1473,1135035764393869423),(1474,963883583378350277),(1475,1053953926456688786),(1476,94909827262577444943003674),(1477,999917328870719643),(1480,579423041886100376784526074018),(1481,918837140468826260),(1482,549711573879875083351862001820),(1483,117660226895895),(1484,995395035397914781),(1485,9335110967619613073595),(1486,1135024768069632083),(1487,128657222615135),(1488,8707921672961711890605),(1489,1058470171944542364),(1490,8191340772507579359426),(1491,122608030015637),(1492,210560503709721),(1493,210022426132586),(1494,8117553796212875280533),(1496,65289927305006456960729237),(1497,1724911646591565866),(1498,131407344656581),(1499,138553901154425),(1500,986394981894971547),(1501,1062978719843958959),(1502,9150400309960302149780),(1503,106663500767381),(1504,12618608891986218565714),(1505,117660227199034),(1506,1035950523265114306),(1507,68726389432361),(1508,113811936993429),(1509,1058450378587398298),(1510,15435874337),(1511,15385080012813586153514),(1512,8080529691030267969695),(1513,71335294344902343807885467),(1515,138554169589859),(1516,124258908332213),(1517,1711496513341857898),(1518,1116991672023973949),(1519,67103463590368790980288686),(1520,1891650397665050677),(1522,4746633558828370686730265003573395),(1523,67103500542409780936261790),(1524,66801232166982083801284756),(1525,121509726486677),(1526,8191345281054673428652),(1527,986405429537317021),(1528,227064856494294),(1529,579422437386238531228627591315),(1530,999919528095088794),(1531,2251612408144956509716797122985988),(1532,8117553797861740028051),(1533,10330856755609555116040),(1534,27985420395),(1535,1441182670641168413),(1536,1058458075168858268),(1537,7707625163112248434305100209504260),(1538,8670956115124821647541),(1539,1139540462862434485),(1540,8707854107422429356228),(1542,9298158932676165722259),(1543,76170997591842810142089363),(1544,1058448728917385385),(1545,8191340772507713495197),(1546,8670965130571285889173),(1547,1058466322714157219),(1548,1711506410289184840),(1550,15348663965057452277813),(1551,16040042556),(1552,25502392397),(1553,172633727918133),(1554,10182836934012116836370),(1555,4036884103174352600383045021661798129329340455),(1556,116559172567189),(1557,6936818042713390014618),(1558,846779545692692634),(1559,208924122234904),(1560,8080606256072827879579),(1561,15436439719),(1562,1711506411228708950),(1563,581898921927737104694959816851),(1564,11438098344859400626217),(1566,11438035285667584868402),(1567,1053959967998795862),(1568,13087522967),(1570,1135023666813632636),(1571,8486502193984647651528),(1573,64079857656643871806087314),(1574,102265856516154),(1575,210560436576281),(1577,1135033564297379942),(1578,8389320763),(1579,963886876879126587),(1580,1135024762163732533),(1581,441399498230014002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133417d875f1081 0x1cbc4ee8628867b 0x2d8c40185ed0852 0xcf600c84cd067a) (w 0x224a2dac9bb0fb9 0x230447286cb1382 0x26cc34086608ebb 0x5bc19e823e8cc3)) (q (w 0x13344de87d6847f 0x8fc4098b790032 0x2d8c629423f89ee 0x5be0b7823f100e) (w 0x75c0e982330365 0xccc0af87cc847f 0x62c169820103b6 0x17fc309864905ea))) (q (q (w 0x1b2c13282630bee 0x1e6c3e5876514e2 0xdb434388350852 0x1cd4306860f092e) (w 0x1c6c39989f50292 0x1cb439786c908e2 0x213441a84290bda 0x213427b883f16da)) (q (w 0x29d20b7c16f1036 0x24b449241db84ba 0x20b441b833d923a 0xf2c0fb80788ebf) (w 0xf3c00a81fa8f9b 0xbb409c84db0f9a 0xf8453589cb0996 0x1fc08984ad0966)))) (q (q (q (w 0x1a5436785f88f9b 0x129c007800d1532 0x129e4cb800b0df2 0x2e8a34acbfd0e59) (w 0x1f72367c3c91826 0x2494391860f00a6 0x1e6628487989127 0x25d2190c2550641)) (q (w 0xa5c2f588f7013e 0x954150832114ba 0x1d7c19e88928643 0xcf462c8836867b) (w 0x20042fc880c867b 0x1eac3a288071006 0x267c059433d867a 0x1d161378a670426))) (q (q (w 0x163c3cc82a300f9 0x21a42f148938792 0x2c1c25d84bd0632 0x5bc19e88958be6) (w 0x7c3c0433d8b86 0x24561e58560803f 0xfa4c2c3cb17bd 0x26ee307863f0cea)) (q (w 0x2c1a4e0cb730bdd 0x84c0fd4a7d86c6 0x2b1e3ae872c9503 0x2c44031810d1549) (w 0x2a9414280b295e3 0x99c5f281150f0a 0xf145f5828c954b 0x2d2460684b305ae))))) (q (q (q (q (w 0x2bd608a844b04ce 0x18a58ac3c51621 0x86437448819102 0x129a10cc57d0332) (w 0x1e64449807b00f2 0x16440fa8b68894f 0x99c5b184a69647 0x2ca62e1816f067a)) (q (w 0x112c059878509b5 0x299c57a4785822a 0x2043c282890dd2 0x1440a24af584ce) (w 0xca40058a8305d2 0x175c4e04145822a 0x1ae430788bb0e46 0x27a448e49c1935e))) (q (q (w 0x10a43204b4d906e 0x2ca422585c08c83 0xcf42e1816f04ce 0x1abc20e87569653) (w 0x2a445e085890c3a 0x1ae446086270db6 0x19044d7803107fa 0x3ca1fec4291382)) (q (w 0x1f6c15488ef0c76 0x12cc26683fd1322 0xbc401d83d1078a 0x8fc58980b5071a) (w 0x2bd43c2848f16ee 0x30442dd8081027e 0x129c08a82c30b9e 0xcf41338b631652)))) (q (q (q (w 0x213a01dc5c302de 0x2b2c363875d1106 0x2cc1d480d90852 0x16ec27a82890392) (w 0x189c0718aca81e7 0xe344d783fd0d72 0x8fc5af8043016a 0xbc42d68b4d01e6)) (q (w 0xf4420f84cd0716 0x3034174895100a2 0xca40058a83180a 0xb0c284803b10c2) (w 0x2d8c59484a7022a 0x170c0b7833d04ce 0x12cc1e28ae68077 0x45401d877d03ea))) (q (q (w 0x5bc1338c11094e 0x16ec19e8b630b86 0x2c54259403b9652 0x38e08a85bb0e3e) (w 0xda435c86271781 0xff42148641135e 0x2c4405a83d1169a 0x4fc5338afb05e2)) (q (w 0x3ce07184cd04ce 0x101402881650b59 0x2c541821305d2 0x218407181150652) (w 0x2ca401d84a701e6 0x5bc19e826716c6 0x129c071877d0b86 0x170c0b782671652)))))) (q (q (q (q (q (w 0x2c4201dc33d16c6 0x3408982ed182e 0x7dc5918b690b1e 0xec079c2670a16) (w 0xee2e1816f067a 0x6e20e4c2610bfd 0x2c620dcc0950a3a 0x1b244fa84710292)) (q (w 0x159c397872d0e66 0x214c48e8a9f0ad2 0x1da45b987cf0f3e 0x2b1c2f6423f8852) (w 0x10a4510823f09a6 0xeec3a986aa847f 0x29c4238854306da 0x1cb430786c90de2))) (q (q (w 0x2e0c1b78a9f0e5e 0x2dcc3cf8853123a 0x6e2144c4290ed2 0x8fc144875d0e5a) (w 0xb0c24b84291442 0x6e619e8b630076 0x2dc411fc5651475 0x6e4425884f0513)) (q (w 0x6e619e8b630076 0x20dc1b6c4d313f1 0x6e441885771066 0x6e619e8b630076) (w 0x15943b087c70bf1 0xdbc5a785d286df 0xa24425436f96ea 0x2d8c01d8b7506de)))) (q (q (q (w 0x6e43f781b9067a 0x58418489d88077 0x1c9c2fe866f0c1a 0x1624601885d00e2) (w 0x17ac47b8a5d0bda 0x7a403580e480e3 0xa7414a81710552 0x16dc21685ff034a)) (q (w 0x1d4a035c6370cfe 0x1ac22b862906aa 0xa2c32d80b5030a 0xbc430b86130ef2) (w 0x239400485d71112 0x1c4397872d0c1e 0x1ae27b856b0ada 0x1144130825f0051))) (q (q (w 0x392014c60f0c52 0xbc14e82950552 0x18dc01485b7085e 0x22ec2f585890c42) (w 0x1c7426b84d50cfe 0x1ac2e98a3b0e46 0xb2c0da82c31822 0x1e2c3dd875504ce)) (q (w 0x20ec27b882d0a7a 0x584184869e8053 0x217460185fd0e4e 0x25e2035ca5d0bda) (w 0x2d8c42080f30052 0x20ec19e85c302de 0x2d8c19e40298076 0x21044ac896880e3))))) (q (q (q (q (w 0xa441e8c3f00e2 0xc8a014c03b1076 0x86c0ce403b843a 0x5be3dc84b280e3) (w 0x110c23e847f068e 0x13c448b8a4e82e3 0x6e61508980833b 0x7a61d583451311)) (q (w 0xa2625989db0959 0x11fc1bc83750f72 0x200219ec44308fa 0x23f440743458372) (w 0xe2e15487da86df 0x1f9a078c25501e1 0xeae0b187d5124a 0x11f423f87bd02dd))) (q (q (w 0x3c4427416f8886 0xff641887e1100e 0x1cb447283ab09d9 0x15a1d5c73313ea) (w 0x1e0c3a687ff1376 0x17cc53e44058a66 0x249405e8320883f 0x10143ea87a30ee6)) (q (w 0x9b458240bd89ee 0x21b461b87008643 0x158c56489250642 0x2f439688e50ba6) (w 0x11b46238a6b1332 0x2f2202c0290886 0x101426689990756 0xa420f81b508da)))) (q (q (q (w 0x101620f83fd103e 0x2e0c060890d0bd5 0x129e3f3880d1056 0x239428ec96917b5) (w 0x11b425380bd0e5a 0x23b205ec1b50052 0x20dc400838b060a 0xff405e88330fb6)) (q (w 0x75205ec41f080a 0x13843d48997049a 0x303c08a80e311d2 0x1e43a043fd8e12) (w 0x1704071889300f6 0x99c3cc844309ca 0x58c48c8aee880b 0x13ac2768563082e))) (q (q (w 0x1ccc47289f50ba6 0x137c27085ed0e5a 0x1e641fe8405099a 0x110c13385c109ca) (w 0xaa44cd43fd8086 0x213c3f3885302c6 0x110c5c584b2880b 0x15de4f885d6894f)) (q (w 0xbc420284a7099a 0xd341a480d5051a 0x64c578850d00be 0xff44e4895f032e) (w 0x2f413382c30b82 0x2f620f80290886 0x1c7c0a282390dd1 0x120c0738c0f04de))))))) (q (q (q (q (q (q (w 0x356221847f02e2 0xbc406a84cd136d 0x9544dd818f0dba 0x1da43f3880d0f3e) (w 0x29ac06a40e7906e 0x3560b884830d62 0x5163c480e91495 0x5c62f682f113d1)) (q (w 0x454005823905da 0x13840a28c0f04de 0x39c06a84cd09be 0x110c19088db0be6) (w 0x122c45f838d036a 0x17b206ac029017a 0x159440440e78756 0xcf426680e68693))) (q (q (w 0x122c45f88db0be6 0x2f606a8029017a 0x14ec41540d5928e 0x16a411a816481cf) (w 0xbc447142358b62 0xff661582ec8757 0x122c2e780bd0589 0xff220fc0d50052)) (q (w 0x2c9400580b3050a 0xe408a80e309c2 0x110c13385c10642 0xd4408683fc81c7) (w 0x340bc817104ce 0x2dd428684cd09c2 0xdd4071833d1392 0x2c3c2e081e906f2)))) (q (q (q (w 0x22542e7841f04ce 0xa424580bd0886 0x239440c40bd81aa 0x311406ac5ed0e5a) (w 0xd341388a4481c7 0x12c41e78013002a 0x17845198869025a 0x236c1b184430bca)) (q (w 0x133407185f3074a 0xa405e801909be 0x38e4db8c2e8053 0x1ccc4fa872d11ca) (w 0x273c2f641718bda 0xa45b1817086c7 0x6605e8019099a 0xa601c80350909))) (q (q (w 0x1d843cb87c70c29 0x2f629d861e806b 0x5c603f80811309 0x44c6068bcb00f1) (w 0xa8402d43a582e2 0x954431441f84aa 0x200c45088408907 0x86c0cd44a7907a)) (q (w 0x83c10b82e68437 0x24b42ea420f82ca 0xf8c257450d8bda 0xb6658882d900a2) (w 0x248a257c1d90485 0x10a44d945f984de 0x187e12a8a728c2b 0xff4374826d00f5))))) (q (q (q (q (w 0xfbe1e083ee8c4f 0x49227fc4ff0a89 0x14cc37c412586d2 0x14a4208852a86d3) (w 0x18de2068ae88a8b 0x1906295893f0a4d 0x6bc0bd8bd1165d 0x2d4c29741af8a52)) (q (w 0x196e3af88008a5f 0x3c00680390a5d 0x14be60683a50e9e 0x8ee11b823b0a51) (w 0x20f440484fb0fc5 0x141c01444fb9066 0xe4295466f8a0a 0x29ac175469f806e))) (q (q (w 0x11240fd811317b2 0x149c01b8595127e 0x22544e580190a56 0x4345bf88cc8d8f) (w 0x163451887ad0e7a 0x14be60683a50a5e 0x190437cc3470071 0x1c0625584ad0226)) (q (w 0x8cc1f683e70b59 0x165408685290996 0x1b1c1a38bdf0966 0x14bc34f84490e02) (w 0x8ce44a8c0d0032 0x14be075809302b1 0x14bc02f813b0695 0x342c6811305d2)))) (q (q (q (w 0x8cc1368955035e 0x1b1e44a8c0d0032 0x1c242698a070a59 0x1ed401b80170072) (w 0x210201bc5050a0e 0x20b2380cb7314fe 0xd5c410471f923a 0x22ec38f809508a2)) (q (w 0x175c391871d0c1e 0x158c2e084270e02 0xbc41b2820f1472 0x1f413681ab14a6) (w 0x15143d8852706fe 0x1b1c04080830b26 0x22546068019006e 0x83e1368b6e812b))) (q (q (w 0x110c33789390466 0x6444a8c0d012a 0x150c39885ea812b 0x9bc1fe84da8467) (w 0xf2c265869f0272 0x12b42598a6b07c2 0x14a226dc01917b2 0x150e32087a9113e)) (q (w 0x5c403c844b09b5 0x112c34f44db8226 0x2f643e646c78892 0x60c038874e8e3f) (w 0x645ec871f001a 0x2bfc4f7407184da 0xf242cb82a28307 0x7ec09d86e88547)))))) (q (q (q (q (q (w 0x136c2a144cb8996 0x2e0436744db8032 0x2f5a26dc89509b6 0x1cb421486290ec6) (w 0x196c2f584a70e5e 0xd1c29388d30afe 0x94c13783b100f2 0x136c5ec871f0966)) (q (w 0x642a181530226 0x30c2253c895012a 0x18dc29384b306fe 0x6436384a70b26) (w 0x11c43408ad8894f 0x136e4208b73101a 0x1eec3c5801f1005 0x19d4229845109a6))) (q (q (w 0x174c28687230c1e 0x109c221865b09b6 0x158c176807105e2 0x156c086819f0356) (w 0x1e54151852906ca 0x3cc2c686bd03ee 0x129c13688950032 0x1c602f86fc803f)) (q (w 0x2f3a151ca6b0696 0x1c04396856509f2 0x14ac1b285eb09f6 0x7640bd85290afe) (w 0x44c00f82a305da 0x150c38f8443084e 0x25444a826d0032 0xdac2fb42a3894e)))) (q (q (q (w 0x91c12482990c26 0x11c4153832f01c2 0x1e7c3fd878d0292 0x2dcc42087690f9e) (w 0x23944fa860d0bae 0x1cb439987350d92 0xf44124c5eb0e5e 0x5ec17682f11622)) (q (w 0x149c52a852b0afe 0x9cc13681670596 0x441618c4a8533 0x17c5cc834a86d7) (w 0x44176817506a2 0x15fc124447184da 0xbc413981670a52 0x92429285ac8493))) (q (q (w 0xb641e8842302ca 0xdac2388b110622 0x110c1518299070a 0x150c089871f084e) (w 0x5444a80950596 0x64253895504da 0x204194401f803e 0x2542538955003e)) (q (w 0x60c358401f8032 0x19bc01b4095822a 0xefc26540378b76 0x25425989cb0106) (w 0x140c01b81150d62 0x225400f85bb0a0e 0x15cc2ad401f8032 0x104c293403783e2))))) (q (q (q (q (w 0xf2c01c4183881e 0x16640fa85610bf2 0xa6654082ee8493 0xa8e0aa81570e89) (w 0x4c2748b570c81 0x8ec2fc42d98306 0x150c16c869f0016 0x2b64406423b8306)) (q (w 0x19fc472851d05b3 0x67c2f4872f0e5a 0x1334293852b0afe 0x7c44a86c717b2) (w 0x7ec382436b8032 0xd1c4bb89cb14d6 0x44c151869f06d6 0x225400f823b00fe))) (q (q (w 0x8ee00c86c717b2 0x9262a18249165d 0x19fc47285d305b1 0x158c2f6872f0e5a) (w 0xa8c34f83cb0ab2 0x2dac0cf810d0492 0x163435e80370a52 0x13343638bd90476)) (q (w 0x6400f8183112a 0x29ac03889928477 0x175c380424997b2 0x109c2f4872d11ca) (w 0x15fc29583650492 0x2f2c0d782f102f6 0x44c0ab8a6705de 0x9b44aa800d09c2)))) (q (q (q (w 0x22540c1823b002a 0x6be00f84cd0032 0x17a211dc57d05d9 0x9bc14c424993d2) (w 0x17e2151c07f00f2 0xca414c4237846e 0xefe33f81b886d7 0x14143da823f0e11)) (q (w 0x1040f4423f8a0e 0x2fca0f4c37d0916 0x173a1e8c07114d6 0x11ec23c80b3050a) (w 0x14b43d48236850b 0x1df41fe83d1050a 0x4541b580830b2a 0x16ec00f84cd047e))) (q (q (w 0x140c28385050b7a 0x8de44a8019035e 0x8dc08981570545 0x6bc28285070a06) (w 0x190200fc019003e 0x9ac2e041af870a 0x8fe16285ca846f 0x2d52142c30504ed)) (q (w 0x15821e8c29711fe 0xf42238c30d1386 0x11c42ae43d184aa 0xa144e24471861a) (w 0x1c8c39386750c1a 0x123445f428593ba 0x10f45d68464894f 0x107e182841e8997)))))))) (q (q (q (q (q (q (q (w 0xe1213ec43d04f9 0xe1429344db8a0a 0x150e1a3877089f7 0x2e4c188821105d9) (w 0x584198457d84ce 0x21442b288548b33 0x14a426d852c8bf3 0x141c03c44db835a)) (q (w 0x16bc03c465b8a0a 0x44414445af8cb6 0x14c429b88248cdf 0x93c0cb81d68d03) (w 0x1bf6299882883af 0x1c06282850700f5 0x12921ebc3d709d5 0x1e408b471f84ce))) (q (q (w 0xa2208bc05f0782 0x12ca204c409068e 0xa8456b47318762 0x102620484b28e7b) (w 0x1d06009866f0dd5 0x12ba3a2c0cd08d1 0x13d449b44af848a 0x1b24314829501f6)) (q (w 0x28ba3a6c4290cfe 0xbd42fe475791ce 0xcbc10082cc8ebf 0x92c30c42cd85ea) (w 0x1e160cb82908c33 0x125623f837d0929 0x151628381ab0a89 0x3123c6c21103f5)))) (q (q (q (w 0x1d4c14b888501c2 0xd5430086170c5e 0x23042148a710bb2 0x1c8206dc0db11ca) (w 0xaa43f247218a0e 0x200431887da8ea7 0x1eb600880e88f2f 0x23aa3d8c1130511)) (q (w 0x45c1e744338866 0x2c14489d70016 0xa265cc8350822f 0x56402f81350695) (w 0xd2e04080eb0a5e 0xd4636589350529 0x14be32f86ab184d 0x120e3eb84830ff9))) (q (q (w 0x1aae2b9874b0b55 0x26323a5c2731031 0x16742f347c7860a 0x10a441c47cd90f2) (w 0x207e22987ef8856 0xd3e2de85bf069d 0x16a410c0511689 0x37c1fa405b860a)) (q (w 0x22a45e28480904b 0x119c5ac80a30026 0x17cc46e48618876 0x5544938b4690db) (w 0x22e445448798102 0x2ab2441c4890876 0x277414b4885856a 0x21e643c8b1e9127))))) (q (q (q (q (w 0xa5a449c67f1125 0x1a6c33f85ed1562 0x1a5a44ac6971176 0xe44278489f91de) (w 0x1ccc31f89f501ee 0x1f540b185ed0e5e 0xd8c14a40f78ffe 0x61412281d1033e)) (q (w 0x58c12a827b066a 0x10c4b283050fce 0xa7c05a889f01ee 0x23c443684890b9e) (w 0xcfc02f836081ef 0x22a40518b5901a6 0x10ec07b84cd168e 0x55423e40a38912))) (q (q (w 0x4c19f87c301d2 0x119423383e906c2 0x28e244843b0146 0x203440e88950c61) (w 0x224c39140d38fce 0x133445480d91032 0xefc39740f781aa 0x267c174427b8bda)) (q (w 0xc1411743bf8426 0x20bc4fb87da845f 0x1ccc30789f508b2 0x1f72278c5eb0e5e) (w 0x1fbc5204631936e 0x224e55987f28f87 0x211244ac3571055 0xa6a44fc8490aca)))) (q (q (q (w 0x20b214dc98f172e 0x7323e1c7c30fde 0x1fbe17682e7029e 0x1752450c4f91879) (w 0x136407d48b98ac6 0x247445a80fa91bb 0x19fc4ba40fb89a6 0xa9c39184d509ae)) (q (w 0x1e2c61a8a2d05f6 0x16dc214842f0f76 0x2de462b8b9d16f2 0xab43a148e3973a) (w 0x2de45b18b9d11c6 0x1d0a156c85b0f86 0x216e42088130ede 0x216e42d84d31379))) (q (q (w 0x1f5c3ee8c550fcd 0x1f8a42dc2ad10b6 0x1cbc27c874d0b1a 0x1f7c12e891d015e) (w 0x254c3eb87db0fba 0x163433f8350815f 0x17b4568872f0e5a 0x254c330825d03b6)) (q (w 0xd444de881286a3 0xa7c057c0af12a6 0xab442d8b63132a 0x2e64097823a855b) (w 0x2c1c18a85e310d2 0x262a11dc2670be6 0xd46156801f12a6 0x114a3a6c9691065)))))) (q (q (q (q (q (w 0x1f9c3b7860901b6 0x1dcc3d1873f0fb6 0x1cd4307867f0c1a 0x9cc48e872f0e5a) (w 0x7c11d83510f86 0x2ae439740db855a 0xd4406d87dc8477 0x140c2c68a8a81b7)) (q (w 0x1d0c40842ad8932 0x29e21a8c7db0716 0x1a1417d814b11ee 0x26743b987a31176) (w 0x1d0c4ad871d04ba 0x11b43b782f911d6 0x10bc538414b8cfe 0x91c184806b06a6))) (q (q (w 0x23dc33183310562 0x1c9c45d860d14ba 0xe2123c1630e3a 0x1af428184e5046e) (w 0x1dbc0d08246846f 0x1dfc3d787eb0fae 0xd440a58a2f0e92 0x39a0a5c67f0c1e)) (q (w 0x263c06c819f115a 0x1fec40e82a9133a 0x39e33f814b0fce 0x133451180c71831) (w 0x1fec40e82a70bda 0x28bc3e787690f3e 0x39c391872f185e 0x1c4c221801f046e)))) (q (q (q (w 0x26a446b40e781b6 0x91e0b1814b89a2 0x1fca153c7e71092 0x135c309878f010e) (w 0xf6403b84d109aa 0x13b4279808f066a 0x183401088890ba6 0x1cd430788e513ea)) (q (w 0x86397872d0e66 0x1de20b89d51565 0xcd42b5822700d5 0x239430685d30bb2) (w 0x1dc27986db0dc6 0x1e3c3ac87bf0fe6 0x8446b88f70bd6 0x52c417402182c6))) (q (q (w 0x1dbc0b180410042 0x1a8415687e28043 0x1d1c39685630aca 0x1f7c26888d70856) (w 0x39c15380210fb6 0x22ec46b402181b6 0x224a043c6d900ef 0x10ac11d40e7848e)) (q (w 0x1f6c3ef87d911ae 0x176c2458b6301ce 0x20ba06dc0db0042 0x290a073c7db1682) (w 0x1dac01e88ef02c6 0x286441c87df0fe6 0x215a11dc7df0552 0x1cdc05042ad94ae))))) (q (q (q (q (w 0x10d4064826101c2 0x185c309862d0bfe 0x1f640d082b1030e 0x2a4415687d30ee6) (w 0x1b244fa860d0c16 0x1ccc39a863f0cfe 0x28648e84d30e5e 0xeb2064c26916dd)) (q (w 0xab20c3c5270b42 0x686397867f0d92 0x209401e80df0d99 0x2124415884102c6) (w 0x2472156c7e70ff6 0xd4e5b981a18342 0x10d65f686b1002d 0x112c34f81ab1539))) (q (q (w 0xcd22edc5bb0892 0x19fc30682951492 0x8da316c72f0e6a 0x20aa366c6bd0702) (w 0xcb63f387fb065a 0x1bc430682bf1146 0x1cbc39687350c7e 0x10f42e046d98bd6)) (q (w 0x1ed439d82328dc7 0x2dbc5ec84f50a0a 0xec4395843d04ce 0x128c1a586ea8e6f) (w 0x2d40b584a9096a 0x163439b83250db2 0x26542bf85930b2a 0x10f439585cf0912)))) (q (q (q (w 0x23cc1868bef0762 0x1c0403e8b2e82d7 0x13ea1a5c5070cb6 0x5ac2a1834b0c6e) (w 0x1cac2e7848911e6 0x6c603f81b082d7 0x13a437182671729 0xcfc1bf8bef0362)) (q (w 0x5428287710a52 0x1a7a0d8c43d0912 0x6c41a584fb8192 0x13ea0d8c43d0e56) (w 0x5a27dc43d0e56 0x141c3da870906da 0xdb6395848909f6 0x2cdc5178353185d))) (q (q (w 0x1cd4472860d057e 0x1b8c13385eb0e5a 0x15fc2c6836d0a0a 0x12244ca816b0362) (w 0x47c050416b8b9e 0x126c27684eb07a6 0x1ccc35089f50932 0x1dbc156891d0e5a)) (q (w 0x18c2050c9530862 0x113c11d80a1010e 0x23cc244816b12a6 0x170c13985cf132a) (w 0x28636f8630810f 0x2b3c06787750dfd 0x1f5c1338969051a 0x175c17888eb02c6))))))) (q (q (q (q (q (q (w 0x13b42f6872d11ca 0x10c0438a0d0dbe 0xd4c3f3416b91e6 0x2654050816b0363) (w 0x204a050c5cf0912 0x2b941548743086a 0x254c5b98b2d09a6 0x12244ca80a1099a)) (q (w 0x21c50681d70b9e 0x1d72043c8f30086 0x1cb430484290a1e 0x28ec48e860f0fb6) (w 0x11b40d889830342 0x1e42050c995010e 0x1af42c687950df2 0x6864c587e682d7))) (q (q (w 0xd5c3ec8a591831 0x1b6c1d5828c8477 0x58c34984ed016a 0x7c1ab87d91046) (w 0x1af211dc23b04ce 0x9a41358a2f16ae 0x175c178828d04ce 0x17b405a872d11ca)) (q (w 0x684245823b08b2 0x8ee2e78995010e 0x18c2156c2fb1025 0x2d414682f113be) (w 0xab4133801f103e 0x21c05081a10476 0x1b6c318423b932a 0x11dc5ec42ad9182)))) (q (q (q (w 0x2b3a15fc6bd0a06 0x1c8c15682bf12d2 0x265405081a10c1e 0x1c8c27680e30b9e) (w 0x8ec460860f0db6 0xafc40841a1932a 0x1b6c47288eb0e9a 0x20b43ed816309da)) (q (w 0x173c05081a1106e 0x227a050c995010e 0x134442441a189a2 0x14640c2828e8477) (w 0x28441ab84f9016a 0x13444178823108a 0x174c39185150c1e 0x122c15f81a10476))) (q (q (w 0x173c133801f12a6 0x6860508087132a 0x68440984330fb9 0x134c4ca80a116e6) (w 0xd4441b428f8142 0xb4455f82ce855b 0x11642f585b7085e 0x1dcc3ec835708a2)) (q (w 0x1a144fa808f0866 0x1c74392860f1176 0x125c47582f90e46 0x135c147848b055a) (w 0x173c04380a109aa 0xcc215fc9950342 0x175c393860d0552 0x9a41358b5a86a3))))) (q (q (q (q (w 0xd44178828d0b7a 0x110c36643518afe 0x2d41a885ea86a7 0x1f5c40781631422) (w 0x173c24582ad057e 0x1c7445d87230c1e 0x6841478353145e 0x77215fc995010e)) (q (w 0x106c2fe83bb05ea 0xb5434689f509e6 0x16dc21688d503c6 0x2fc080887b0d52) (w 0x1da43e784970172 0x1f9c0b1881d0f3e 0x81428c40b98c8e 0x1d7a05fc24b0412))) (q (q (w 0x6d405f833305ee 0x221c321860d065a 0x116420d86bf0d86 0x217433380b91222) (w 0x135426b8585044a 0x20ac3cf87690f9e 0x2fe3f38163103a 0x17f420d80b91221)) (q (w 0x1f9c0b187690f9e 0x77640e82f505ee 0x36c2f582a90c59 0x816043816304a6) (w 0x1ae437787311135 0x78414680b508b2 0x1f3c17881dd10ba 0x88c40e882b0f3e)))) (q (q (q (w 0x82646786b883bb 0x217434381e1059d 0x17ac05c85b70e5a 0x1e7c3e78a1108a2) (w 0x8140ee8209103a 0x22545eb8853017e 0x135415f87e71056 0xab422184cd09ae)) (q (w 0x173c050848b0086 0xd4c4ca80870342 0x10cc40a4087851e 0x21c11d84d10fbe) (w 0x21e4ca80a10342 0x262c26887431029 0x1f5c26882fa8143 0x21c14f80a10fbe))) (q (q (w 0x1f7457287f48143 0x183448e825d15e6 0x1c7439388e51176 0x8dc1a385588173) (w 0x158c35e85030b1a 0x1aa05fc5d3145e 0x1542f582270836 0x58c33182b109e6)) (q (w 0x1ebc3bf87490fd6 0x27d430687d7101e 0x1c9439380b91176 0x28421e80bf0e3a) (w 0xb0c2e88021053e 0x2fa45fc4055810e 0x2e941a580cf0432 0x17b42f584cd0afe)))))) (q (q (q (q (q (w 0x99c5b78505087a 0x26fa035c43d17b2 0x25a43da40a18432 0x23942eb82f10142) (w 0x2f645b7806b0e5a 0x1d1a035c267087a 0x1ed436a80b98aca 0x1ac5ec81a18a0a)) (q (w 0xb0c2e8802100aa 0x68434f843f010e 0x1744010805500d6 0x13b20d0c0870586) (w 0x27d44b481dd959e 0x235c396873311ca 0x2fec454420589a2 0x1c8c26689530c7e))) (q (q (w 0x58c01e85d31476 0x81441187f3113e 0x2e43f1403d8ba2 0x110443e803d0fbe) (w 0xbbc1898118807b 0x5ec133832914a6 0x1fbc17882488173 0x2041c285270afe)) (q (w 0x242c54e817b0172 0x541338bd90876 0xf40d089550a0e 0x8402a806b053e) (w 0xf604382c30ba2 0x139c38f89f1017d 0x14b40aa8a870f52 0x22dc2a384210b42)))) (q (q (q (w 0x10ec4ea871106fa 0xf424685c9161e 0x21c16185d10042 0x3440b5894e80d7) (w 0xddc0b98291016a 0x99c3da8529030e 0xfa402e84c88173 0x28423384650ef2)) (q (w 0x99c00880cf0882 0x2c3c161829f0172 0xa6c24685c9010e 0x140c2c68529033e) (w 0x18fc33f89f503ba 0xbc42f6872f0e66 0xa7c4f885d712d2 0xb0c2e88021007a))) (q (q (w 0x2a92035c08700d6 0x141400b80a10622 0x99c5ec8b6f0a06 0x20e43ee87431026) (w 0x242c26884d30e22 0x1ac161829f099a 0x21c1618021007a 0xfec1de40178ba2)) (q (w 0x404c849f112e 0xf604d87628003 0x31413a84fd0d95 0x184c300862f007a) (w 0x1144106812707b6 0x230421585d70ba6 0x19fc4c1403d91ca 0x26d2035c8130536))))) (q (q (q (q (w 0x7c411842b09a2 0x1ffc22787d906de 0x11ec0aa86408143 0xa5412e881c8173) (w 0x5ae0d88840817f 0x5ce16282810dca 0x5cc28285070e11 0x5cc06782c482e7)) (q (w 0x5ac45b80a282e7 0xb0c2828507177e 0x954069417b82e6 0x151c05140d3901a) (w 0x5ec21d85c1014e 0x9ea053c1730586 0x22dc38880d9099a 0xb0c406816b0146))) (q (q (w 0x105c36f897a82f7 0xd8438889d5099a 0x104389846707d2 0x10ec3f3817b014e) (w 0x29e0b584890b9e 0x61e23383e91449 0x1ee44b3842507f9 0x11f424084e109be)) (q (w 0x7d419383288343 0xdd438486e9181e 0x214c19080a30342 0x235c4bf82f11092) (w 0x19fc34d872f14da 0x34c21d87e705b2 0x6c640682a102d6 0x5be207837902dd)))) (q (q (q (w 0x2d640a280e91105 0xc844cb81f50dd2 0x3a621d81a102de 0x77619384e10749) (w 0xe5c031821703a1 0x119c5b284811106 0x9e40dc80b501b2 0xcc434d86750cfe)) (q (w 0x3a417880711656 0x203412a82a103ba 0x3a621d83210a36 0x185c07f83b30939) (w 0xc0418186490c42 0x1a8404f843701ba 0x1fd4365827b01de 0x1da4424823b11ae))) (q (q (w 0x95415087cf0f3e 0x17040bc81d0813f 0xcd41368397048a 0x18340b78709070e) (w 0x2d6439a81a1067e 0x10144e4897f05e2 0x69c04f80e910a6 0xb2c0d8819f034a)) (q (w 0x5ac0b1843b01a6 0x146c40682a10fce 0x5ec2e7409f89ee 0x5aa04fc09f109e) (w 0x22fc04f40d38912 0x29c0b98464813f 0x10ec04f8b750b9e 0x8400c409f82d6))))))))) (q (q (q (q (q (q (q (q (w 0x27c153801f188a 0xa9c00f8c45117e 0xb0c0434021813e 0x27e0698020810f) (w 0x2a6436a84430051 0x122421d87888053 0x34e2458988814f 0x133457788e10be1)) (q (w 0x9741fc811705e6 0x1b5c4d6857f0b76 0x7c29686bd0a56 0x1c2c01c87a50032) (w 0x3a6006800f0016 0x189457786b900dd 0x26b427a83f904aa 0x2c01c87a50a56))) (q (q (w 0xda4215800d001e 0xd5c05e80e90f82 0x3c006800b0e16 0x10ac4e688d680df) (w 0x15417f8c1e817b 0x1b5400c801f0a5a 0x1bc2f98997017a 0xd5c1c680390f4a)) (q (w 0x34007800b0e16 0x2a644f98aee80ab 0x3c02a80a700df 0x1c6a02ac00b001a) (w 0x34a06fc0df130e 0x3c00580390066 0x29c02a8703001a 0x3c006800b00de)))) (q (q (q (w 0xfd426c89fa8067 0x15643385e68073 0x133426984d10051 0x17b4007800d0016) (w 0x2ad449d870d1176 0x2cf458d400b8066 0x1de2006c267062a 0x18c144813902ea)) (q (w 0x99c3db8215146e 0xc542f185e507da 0x17409c8778801f 0x29a40528a948053) (w 0x440148a1f00c6 0x178c2f283ed04ce 0x12dc00f406f862a 0xc542f2806f001e))) (q (q (w 0x11941f584c6801f 0x37c418406f88c6 0xca2053c7e11076 0x17cc00740d38106) (w 0x3a61f58462801f 0xfa4077c13b0991 0x13643a88472822f 0x11cc45a83f482df)) (q (w 0x5ee0098b5882e7 0x21ac2f6846f1339 0x251405741a19176 0x1cbc31484f7014e) (w 0x254c12a82730bda 0x140c4a140af8f86 0x27740d086248363 0x164c00541a18ffa))))) (q (q (q (q (w 0x2140e841dd8b2a 0x81608384b0810b 0x11ac234843b0925 0x1f403d800a8413) (w 0x10c40b7407980f2 0x1f624a848480f7 0x5be225844900f1 0x85624080b908f9)) (q (w 0x86642a8a2d1035 0xddc111c35b074d 0x9d648985d2846f 0x233213cc1f71859) (w 0x247c34942818892 0x1ac403c42898ba6 0x33403c428f84fe 0xab626889e4819b))) (q (q (w 0x2444278841b17ed 0x178c2b7884506ae 0x63c17883030602 0x9543ef80c102c6) (w 0x135c3c787bf0eb2 0x254c40288db1046 0xac62cf8528831f 0x130c00784d1031d)) (q (w 0xac40e842bf803e 0xb66268882e8563 0x26d215fc01f057e 0x106407242ff8856) (w 0x9540dc85870c7a 0x13b40b1815f0faa 0x182c0a48aab1522 0x19d433f89f50c1a)))) (q (q (q (w 0x1ccc39a860f0c7e 0x11b405085ed0e5e 0x2862e5829f11b6 0x1f6c196cadd11ad) (w 0x27fa050c0a1105e 0xa8412a87db1322 0x2843e18801105a 0x7c261800f057e)) (q (w 0x1b241ab87d08697 0x1cbc396835501c2 0x235c05e892904f6 0x1aec00d87df0ee6) (w 0x3c4a282cb04aa 0x1f5200dc01f0986 0x130c007801b01be 0x26d43ee401b803e))) (q (q (w 0x3c3e1801b1006 0xafc050801f0986 0xd2c00f84c3001e 0xb9c0a783288037) (w 0x17cc00d40bd85da 0x1e200dc01f0986 0x17b206fc447088a 0xf8c1e642bf8c3e)) (q (w 0x263a1a5c55b0ac2 0xd3a1a8c25d14de 0x744021839d0746 0x99c1764353858a) (w 0x200c26c8a3a86d3 0x204069436d900a 0x163c2c8800a81a7 0x542838a9c86df)))))) (q (q (q (q (q (w 0x9be137807886f3 0x5fe31383fd02fe 0x1e2065c0cb00f1 0x178a134c26904d6) (w 0x200a135c5e11552 0x104c10a438789a6 0x856245837d018e 0x1ff440184d90cc1)) (q (w 0xc7a1cec7d5100a 0xf9c11a801b135a 0x17cc09d8061097e 0x196c57d8740846b) (w 0x6435e81dd0b2a 0x123406b839904d6 0x16c42d5840704a2 0x18c0028319042e))) (q (q (w 0x4ec2dd85c9046a 0x35e2f985e10bc6 0x1cbc14dc67f0535 0x112c3a084cd0be2) (w 0x5f4138431f833e 0x1b1c52a82c482fb 0x14ac18f817d0b82 0x9ac00c86bd0b2a)) (q (w 0x944245848d0732 0x16c42d584070afe 0x18c0028319042e 0x172c2e48235053e) (w 0x17cc2f085e30276 0x5e422640d781ae 0x29d2014cb990052 0x254c3e1802904a6)))) (q (q (q (w 0xa424589468053 0x21a44d680db1442 0x28dc43b856f00a2 0x17cc2e480d70af6) (w 0x1f0c057839c8053 0x13440c7882e815f 0x2bc05081798be6 0x21dc2f980290036)) (q (w 0x6e06b857b146e 0x282a014c4831021 0x5f6234897114ca 0x205440784cf0249) (w 0x4963fe8813102e 0x30f41bc8a4f1781 0x1cbc341864f033e 0x18a42dc864d06a2))) (q (q (w 0x6be2a281ae831f 0x6bc510818f0249 0x110403c80eb02b2 0x254c27185bb087e) (w 0x15e45b0886d02fa 0x2774099812d142a 0x15bc2e5829f1686 0x6c2f28b07064a)) (q (w 0x49606b88690be6 0x63e28c8a091575 0x316c3ff803f0fb1 0x182c0738297005a) (w 0x190c33c86830d82 0x277400c85b90c9a 0x2a141018190835f 0x39424b80e7031e))))) (q (q (q (q (w 0x191c32986390316 0x8a40d486550cae 0xb3c04e814702da 0xa414b829505a2) (w 0x19e434186c1110e 0x16e432686230d12 0x6bc28d89dd0c52 0x1f8c4318832813b)) (q (w 0x14aa072cae109f2 0x3640cf815908f2 0x19c44358297052a 0x24e43e4800b01ca) (w 0x11b404e84f51442 0x4742b18125091e 0x6d4099812d05e2 0x172c14f8b4313ba))) (q (q (w 0x2c1c192856f0b92 0x21a42f9801b0bca 0x2284312409d81ae 0x1f72073c9dd10d6) (w 0x39456081db09a6 0x39c34b86710052 0xbc404e848b091a 0xa7c2e48b4313ba)) (q (w 0x1794583856f0b96 0xa606b85f30036 0x102c1e785051415 0x27600c84b1095a) (w 0x2ba059c0b300f1 0x4b4213809d0142 0x1794014856f0af2 0x2c1c5a180d710d2)))) (q (q (q (w 0x2740bc85f30036 0x15bc5a1812d0af2 0x17cc00d85e5160e 0xa421380d710d2) (w 0x274549817c813b 0x2c1c2bc8029084e 0x6c2f28a151686 0x8fa014c5f301ae)) (q (w 0xa42f9801b1686 0x12040aa81448037 0x4c245837508fa 0x1f1a014c445002a) (w 0x1e204ec2550566 0x62050c5050a0e 0x20433740af810e 0x1f7206bc44b0026))) (q (q (w 0x1f6c3eb87d50346 0x24ac078880281cb 0x39c455881081cf 0x2eac27c856501ca) (w 0x3114517871d1176 0x39600d80af003e 0x15fc6228959145d 0x66c0df85070a52)) (q (w 0x7c00c80af0036 0x2b144e240e7849e 0x1c8c393867f0c1a 0x3c60cf8c45145e) (w 0x277400d80e703a6 0x3c2073c01f015e 0x7c05789dd0036 0x31141428a2e81e3))))))) (q (q (q (q (q (q (w 0x7540e8829f030a 0x3c400f80af0036 0x6ec4e241258086 0x311451787270c1a) (w 0x49412280e7053e 0x7c057801b0086 0x2d7427081dc815f 0x110c07880af018e)) (q (w 0x246a057c01901ca 0x282c2d740c7842a 0x176c04080d70142 0x2b840d0880281cb) (w 0x2d440c822f0e3a 0x158c4b889dd08ce 0xdfc03c8a39181a 0x10f40058b670306))) (q (q (w 0x3c65c2817a81cf 0x70c0738081070a 0x10f429485270356 0xa6406a40e7853e) (w 0x44406b84cd02ae 0x16f400d8021117e 0x8ba088c0a10a0e 0x18345d589c50aca)) (q (w 0x277438e87271176 0x2d415e83bf1032 0x2c74265412588ce 0x4941868361096a) (w 0x141405081110652 0x10f401080e70b7a 0x173c14f801b117e 0x22fc05140e7815e)))) (q (q (q (w 0x39c04184da8267 0x212073c0af0266 0xc940928243072e 0x843be824d012a) (w 0x2d7429485bd0142 0x6c04181ad0c6a 0x173c14f88bf087a 0x2a041c0e7015e)) (q (w 0x10841d640858222 0x2561bd852d038a 0x1e421e896b08cd 0x49614d87228223) (w 0x1ba4092849100d5 0x158c550803b14c2 0x8408883930b5a 0x70c1bb80790036))) (q (q (w 0x14a4293819f0356 0x20c04a8085018e 0xa7c45f843d01ce 0x206201dc0af0b9e) (w 0x83c151406b93c6 0x13340ab815100d6 0x842bf88bf087a 0x6c2d0823703ba)) (q (w 0x1ae057803b0b92 0x1e45ac839702ed 0x1ac21e85c101ae 0x168c0ee88bf0a56) (w 0xec2e485a1046e 0x14941d6406b815e 0x173c2d0806b038a 0x392035c03b0b92))))) (q (q (q (q (w 0x2e1c5ac40838226 0x20c21e80d70966 0x27e45ed40838356 0x20e04184cd13c6) (w 0x20c29580f11539 0x164c0ee806b0266 0x22fc21e801b0042 0x1ae01d857f015e)) (q (w 0x1ac2ca85930109 0x93c0cd403b8076 0x1ae0ea81d306f2 0xc142ea856517c1) (w 0x268433e867f11ca 0x12240b589450036 0x67c2448a970036 0x942041c03b015e))) (q (q (w 0x71c10d819b00c2 0x16941ae83ee810b 0x1ff204ac529153a 0x35e5098b970cf6) (w 0x15fc29684030b51 0x16f428280bd01ae 0x280206bc071012a 0xac41f18b27057a)) (q (w 0x93c596824d01ae 0x1d1206bc04303a2 0x25da050c0a114ca 0x2a7429581dd068e) (w 0x28603180a10a52 0x93c596843d01ae 0x28206bc04303a2 0x14b2050cb2d087a)))) (q (q (q (w 0x25dc0f980e583ba 0x352073c5050956 0x39c186827d099a 0x1c404a85bd017a) (w 0x10f406b85630142 0x93c0fd8b2d02d6 0x10c0e8824d06f2 0xde403585c7010a)) (q (w 0x10c244801b0106 0x21c057803b091a 0xec4f987e08077 0x239460e406b8b02) (w 0x2b6c14f808390ca 0x20ec24489010b9e 0x1604057843d00d6 0xec00d8b830aca))) (q (q (w 0x216490827680d7 0x2562f284c1143d 0x32050c5b708a5 0x28dc25b80cf0422) (w 0x9b4137400d8272 0x39e085807881af 0x3c63ad877500f1 0x20dc40887430fb5)) (q (w 0x2b605680ea8217 0x462088c1630fcd 0x4c07540118022 0x466009811881d7) (w 0x1e2009c0130235 0x110403c40a5814a 0x2a605480788237 0x1e208ac11500f1)))))) (q (q (q (q (q (w 0x42403c410f821e 0x1e606780788213 0x35a067c43f0235 0x21c06d411b93da) (w 0x4960b78b9081b7 0xa8a099c0df1761 0x95c4424145821e 0x5b606785c0828f)) (q (w 0x5de2828507177d 0x1a4a0bcc531102d 0x57201ec8c1007a 0x9c276415d89ae) (w 0x183c02b402789ae 0x5ee05a80b280af 0x13ac07f83f10d69 0x126404c812113ce))) (q (q (w 0xd5c1ac84d10936 0x1a3c4fa869308a2 0x1c8c38e87250c1e 0xef20bec8110856) (w 0x126400080ff00da 0x38a000c42b0936 0x1a9c00086a10db6 0x22242ec86130c8a)) (q (w 0x29c41aa817d12d2 0x1a4c22787490f5e 0x6c40e842b08a2 0xffc113861c8003) (w 0x1b74307800080db 0x1f5c268816309da 0x64088019102a 0x122445f894501ed)))) (q (q (q (w 0x440b8c4d01c7 0x1f5a000c01b103a 0x6000881313e6 0x3de04a882115f9) (w 0x1e207fc443018d 0x5c40e417d89ca 0x1c42000c0010036 0x18345364183899a)) (q (w 0x1ff43eb874b0e4e 0x400d881d0fee 0x6161f483608003 0x13ac27683d90e51) (w 0x2ac0a68118831f 0x4640a680108233 0x53645e88d68233 0x209a0c8c5650fc5))) (q (q (w 0x159441941a18aca 0x6a62b2883c8347 0x6ae2b2856d0069 0x7c057804b0001) (w 0x212a057c01901b6 0x137c00541af8aca 0x89c0d541bb89c2 0x24244ab83350bd6)) (q (w 0x22ec155856b02c6 0x183438a89f50e1a 0x64409f893b0e2e 0x1fa41c18a16827f) (w 0x110c110822d0016 0x6a444f84cd0356 0x17b44ab85eb11ee 0x4fc48e814d14ba))))) (q (q (q (q (w 0x24ec38688bb10d6 0x92a09fc5d10ad6 0x5c1a4414d8a72 0x1de03b871c8357) (w 0x36c057851d113e 0x2be2e8813f0bf2 0x173c01d80170589 0x6444f981a90912)) (q (w 0x174409f85f9015e 0x239449281aa815f 0x2bc44f88d70e5a 0x2be2e8813f0bf2) (w 0x6ae298813f835e 0x28a09fc533027d 0xdd411140a39202 0x64123889e835f))) (q (q (w 0x6ac2fc80af089e 0x27cc0d440af8ba2 0x1334246833c8353 0x6a443a84d1113e) (w 0x68405781a302c6 0x17440d585f9027e 0x4dc17540af8322 0x31041b08466827f)) (q (w 0x1b440994191963e 0xaf41df41a1816e 0x6a6089888a8347 0x12b4258840b0015) (w 0x2ca0d4c1a907fa 0x141c03c41ab8196 0x313c46b41bf8a0a 0x141403c87208387)))) (q (q (q (w 0xf320e2c5bd0a0e 0x71e2ad855f081a 0x3c40fb887304f1 0x15fc3b840f184ce) (w 0x12040aa819083a7 0x64621d8489168e 0x1702063c43b018d 0x2e6c0d441d581ae)) (q (w 0x7ce0b781150962 0x71e00a850b038d 0x4dc10283cb0165 0x1792101c16f0276) (w 0x252102c5e10c22 0x1eb204ac2051672 0x81638888b702aa 0x5bc0928a3f0961))) (q (q (w 0x83e06b82ec824b 0x75a10ac11505d9 0x1ee445440438086 0x75e59684a50426) (w 0x86e3cd876510bd 0x13b2111c3cb01ad 0x140c5074007800e 0x1aac11881648453)) (q (w 0x2b7a0b2c55b0b56 0xae43d1422d8036 0x6340468089037a 0x1a74159808a8113) (w 0x67c04483050cb2 0x1eac11687cf0362 0x2b7c11687cf002e 0xacc012808a8113)))))))) (q (q (q (q (q (q (w 0x1f3c00b87ab060a 0x6c3e785650036 0x19c0348045006a 0x224023804900ca) (w 0xd6c231402595be 0x9429a8372806b 0x11c03480450092 0x22a012c06500ce)) (q (w 0xb043d14089860a 0x1c544fa808e8117 0x222045c08b0b8a 0xa7c16187ab058e) (w 0x22c00d87ca8113 0x63615083d0811b 0x1f3c04782930db5 0x21c3d5408d811a))) (q (q (w 0x1e9c04587cb011a 0x14cc1b9408d804a 0x1a40228049011a 0x1ecc0328067008e) (w 0x22c4e987ca808b 0x22c3e58089008a 0x1f3a012c0250f4e 0x22c3e580250036)) (q (w 0x944f987ba804b 0x6c42340258f46 0x11e03f80bc808b 0x1260b780e70165) (w 0x11d2032c25f0391 0xc6269802d0062 0x1b2436e89b70ee5 0x1e6a018c4d30062)))) (q (q (q (w 0x72c3bb40678a62 0x1dec29985350f06 0x632018c0310f16 0xb4034c77302c6) (w 0x19c018801b0f3e 0x58c48285c48063 0x1dea015c02b005a 0x1e4c016801700d2)) (q (w 0xb600d879f0062 0xaa018c2a901e9 0x1dcc016879b0582 0xb54091818a8057) (w 0x464240402d859e 0x14142838a8c80cf 0x22612e881a80d3 0x2102045c5371055))) (q (q (w 0x23640187f1013a 0x17f2047c0250c25 0x9430b40bd804a 0x13e012804e81cf) (w 0x180a07ac0250c01 0x187208cc02b004a 0x2172091c0250056 0x17da0c6c02b004a)) (q (w 0xac2ff41bd8056 0x72e01585fa8393 0x25d2001c02b0005 0x2b4a116c02b004a) (w 0x2b32117c0250056 0x2ada118c02b004a 0xac46a42358056 0x8fe0158436846f))))) (q (q (q (q (w 0x892017c025005d 0x162a112c02b004a 0x300a121c0250056 0xfa123c0250056) (w 0xac036403f8056 0x940c7406d804a 0x9401e418f8056 0x9410d403d8056)) (q (w 0xae0158064804b 0x196420841f1005 0x23a10dc123011d 0x10c440241bd837a) (w 0xc0c2cc42519006 0x6a621e81a884af 0x2c440f8811506d1 0x454258426b81e6))) (q (q (w 0xc644cf426f82de 0x25dc23487050782 0x1fc21e8b2d03f6 0x80c03141fb802a) (w 0xba410983c51796 0x6042e042038226 0x55c08982ef028a 0x10f406b80810f62)) (q (w 0x129410189768103 0x35c21e815702aa 0x247403241458102 0x842eb871d1176) (w 0xc8405980b508be 0xbc40a9843d064e 0x2040f880470622 0x12dc5fa80d70426)))) (q (q (q (w 0x86089814512c2 0x12cc2e085510b55 0x11c10b8051087a 0x842fa808103e2) (w 0x258425b80d717ea 0x174a010c113028a 0x5160b58081815e 0x21542fc8bdd0a19)) (q (w 0x1cf44a6418196da 0xaec04042038302 0x60439e820316e6 0x2e8410e87048303) (w 0x14244bb8b2d03e2 0x8421e81710796 0x215437d880a8407 0x204152880c842f))) (q (q (w 0x1c3c38688e510d6 0x234c06c82171276 0x10f40c081bb0812 0x606101811300fe) (w 0x10f40dd8409168d 0x24bc0e98bf0842f 0x5ac05780810e3a 0x85c010843d0812)) (q (w 0x1fc08982030302 0x1cb4472814483a7 0x85c0e984cd0bda 0x80c089807f0302) (w 0xc642bd85e6828b 0x258409283c103f6 0x10f40a284b712ee 0x80c01080150226)))))) (q (q (q (q (w 0x12cc1a685c0824b 0x494133829902ae 0x44c01080150406 0x109200ac43d00fe) (w 0x181c423402182aa 0x3022092c4cd09a2 0x51625f857906be 0x139a0aac487035d)) (q (w 0x1a9c04741818e0a 0x74e43c8882835f 0x2e20fdc9b70fc9 0x246c38888b70b26) (w 0x80e1a780d68173 0x16a10bc5311085 0x20e42db89d3053e 0x30402b896f08a6))) (q (q (w 0x9c6022884880b7 0x11202dc5c300b6 0x15c13842778b86 0x170c02d88231422) (w 0x21c50e40578182 0x9c602b880500b7 0xb0c27b875d1371 0x122c4a9844f0f86)) (q (w 0x20141388823117e 0x21c421427180ae 0x15e02b880504e2 0x1f7c02b82771091) (w 0x129c02d882280af 0x1f7a02bc057105e 0x2494393860d14da 0x201400d8849060a)))) (q (q (q (w 0x74c512405780ae 0x14d4421405b9612 0x9c602b889083a7 0x27440280db03a5) (w 0x212422780570fe6 0x9c20e9c5c3008a 0x170c0228849002e 0x15c04e87f284e3)) (q (w 0x1144248271100a 0x16ec23240458b86 0x12dc0f781c680af 0x73a138c4bf146e) (w 0x88c0d441cf9866 0x12dc02a810d14f6 0x134c3f84055887a 0x107c06c817a8353))) (q (w 0x2494391867f0372 0x46c1358115070e 0xc8403085730e32 0x542668b4b06de) (w 0x1a544bf411b887a 0x5ee00f811b173e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711630906),(1,1842008533760098308),(2,139101912670389),(3,1585451791888744480),(4,229254751756307),(5,13825851550),(6,76472712510875412037148821),(7,139104932552885),(8,981874339568910491),(9,981891933634003099),(10,120410818961567),(11,136904701288573),(12,136904634491092),(13,2072825),(14,1342130966160039973),(15,136903896236219),(16,14966743191),(17,3121273),(18,614054530138126393590352691218),(19,25638469663),(20,136903627710659),(21,218257487716356),(22,94911081208762367813697559),(23,31132976175410884515184644),(24,1261025489527685128),(25,136903023509662),(26,8117540287063797604547),(27,1071985919098577069),(28,60479247147030),(29,1121524965579645097),(30,15385147557460670873604),(31,6896781920933711382196289064345604),(32,1376393),(33,900821092691976361),(34,16711893082),(35,846779546229620895),(36,66195846762331351272308884),(37,12080971835),(39,1842014031989407748),(40,15906611389),(41,1531292598487392281),(42,9335110967620284154043),(43,1022438076189417620),(44,1062978719441445059),(45,9187514497582361125064),(49,13691617436),(50,1135024765921837076),(51,65894427130826514442191003),(52,1040456322922045591),(53,9187532511428026949739),(54,1751961284318208030),(55,71636972352453842398707867),(56,138552223965364),(57,1369127825113989160),(58,193521361985568),(59,3121243),(60,959373385405841557),(61,6107619398),(62,74961924211786391649665174),(64,25503285373),(65,65289927304966319014084661),(66,4611956265194912890916),(67,136904701288617),(68,136351925076019),(69,138551887888505),(70,1135024765922508886),(71,1747438439814627332),(72,23019364460),(73,1319068),(74,1153060608600088763),(75,68726725263392),(78,8389042217),(79,138555176951932),(80,186922681393172),(81,1121514519011066025),(82,106663500800149),(83,126458200227942),(84,116011497177237),(85,106663500800151),(86,15168356503),(87,15704498285),(88,837767947586076827),(89,63475763668198435427893396),(91,107214464581781),(92,1040455773166674121),(94,1769956437951479812),(95,11438116335068922708006),(98,10182836931263069331474),(99,9187519004480523378889),(100,127007687352483),(101,873797844385112213),(102,959373384130732181),(103,14295916706),(105,1695935),(106,102266662002782),(107,13020651699),(109,136904701542581),(111,14430134434),(113,9187446939737713352829),(114,127006881923230),(115,1783467236833591300),(116,8744747601617900683469),(117,14362894487),(118,14362591383),(119,1135028616763637949),(120,589330491430631061169829544090),(121,1058466321506148515),(122,1805985234970443780),(123,1153060608600088757),(125,5839167558),(126,990910129817329860),(127,9187519004480791830729),(132,873801142919995547),(133,1135023666812846136),(135,873801142920011931),(136,16912449569),(138,986394983572717723),(139,1135028616763580605),(140,224855362748446),(141,71032472540151179593621599),(145,213860246470686),(146,76473708635068038145572959),(148,15384854791045540691988),(149,14228349077),(153,7969961822627082551445),(159,7010605014608973611157),(160,3568263526443506216376050355430193412438188050),(161,1270046982970499095),(162,1139527817472065737),(163,1387141124380106772),(164,23623090205),(165,745504),(166,1369160810462822444),(170,968391031833305283),(174,23622574105),(178,9445804952208749117608),(180,11363577186163293044765),(181,16913186940),(182,124259109585058),(183,14698569890),(184,8670969634170376511647),(185,6107619350),(187,127008827957397),(188,126456320434234),(189,75263712908788083893002335),(190,8670929096825860694165),(191,8080547705979137286298),(192,8228229754855542448298),(193,1040449725718405215),(194,121509458256066),(195,75263602232841540619313300),(197,1270064574820999191),(198,215509513912350),(199,106389493939676685070073860),(200,9187446939738921566406),(204,94569275629730),(205,98967590576290),(206,481941791286362144),(208,7969961822626142978197),(209,9298014799895232659605),(212,117659019239464),(213,519993456080634109460114260118),(215,1490733261054509060),(216,15772475558),(217,126455515504802),(219,8781713157805590405283),(220,20804182038),(221,122610245099694),(222,22972025741072761161400324),(223,1040456322788008085),(225,50031738920985),(226,8523418196279563821224),(227,8707921668563799457955),(228,1787965338231652356),(229,1769950939722170372),(230,16040583326),(231,8486331033006330159268),(233,136903828127829),(234,124258908389563),(235,616560940796295380477075218610),(237,53882378666043),(238,16040911006),(242,1342104577746755623),(244,75264155689208047080120488),(249,626468692387858565978746405026),(253,193530690469982),(257,909835989534859443),(258,1040449725718405283),(260,9150575969589370847380),(263,873801694353637530),(265,855786745484386458),(266,66195846807381092850811042),(267,126458467917914),(268,1135043458022441070),(269,23576857594774246886965252),(274,213862461562910),(276,129208120172745),(278,6287821825815522251863770387382290),(279,6896229738623997239903726631813124),(280,164710790219356045436617577131360754302980),(281,495455339820105802),(282,1751946989861617668),(283,1769961388371099652),(285,138553095848031),(286,126456656355490),(287,1787979085415464964),(288,1062978719843868847),(289,1720433338617282590),(291,114852564977291948114411524),(292,68726859481148),(293,1369121227842879528),(296,981902378591215668),(299,175925618974749),(300,1387139475112747028),(308,13020602547),(311,8117553791814291906722),(312,9335115480016541622435),(314,4612172458870298001482),(316,1058449279075770522),(317,6308667414),(318,8191340774156578226348),(319,1058467972988494019),(320,1058467972921188506),(324,563009333156814868),(327,8670969634721742938274),(329,27985420341),(339,16913219708),(342,68726859595867),(343,46733204037657),(350,12080865429),(351,53882378666037),(358,96725650390191791271157786),(364,119860995285076),(381,8389378107),(383,423388398456578073),(389,208915598319661),(390,13624737989),(396,139101912670395),(400,129206710657187),(402,1564858),(403,1121514519010992287),(405,8389599319),(406,6308978713),(411,119860593516741),(413,30830375736082308503060484),(414,8634076146024366923977),(418,1396232444797681686),(421,71939757254718455763452074),(423,909835989534924979),(425,4401783070710243587894408606171300),(433,2547806),(436,846779546430947482),(437,70729060331475776149110938),(438,8043744285422057783348),(439,16040943774),(440,12027664488512367419458),(451,117659824545844),(452,1035945575462789314),(453,14227767353),(463,8781713147908308115632),(466,76170997605355808047456415),(471,1441261840310534203),(479,76169337240741745947525269),(490,7343049350197241128486661276581930),(491,193520355352645),(494,14027415752),(506,188022595969046),(507,25638469711),(510,846779546229661850),(512,21475328025),(526,1513254010252525640),(537,8389091353),(557,27985420396),(568,1071985917353828522),(569,25636331607),(595,1121513418693976233),(599,8781505959233354866731),(611,112161730027669),(622,25636298783),(625,14967062742),(626,129206710608035),(631,60479448416288),(639,13355938164705535516714),(640,1896074272699867186),(646,68726725263420),(655,1612347497383510054),(656,1139540462862295221),(657,1765455589385273416),(663,539067419000905798761328439263165797466151),(672,93700237486280253547135032),(681,72241988714110318246510746),(699,8389378108),(702,7527113854721228750996),(730,1441269536892043323),(742,209473609875512),(764,1135043461243666541),(770,51681073471513),(772,186922815889476),(773,18790940677),(774,3547457),(775,3449173),(776,1139541013624758459),(778,1540282755446382617),(780,96725281441794020237180953),(781,130869835760325128897200163),(783,210563054059573),(786,227055728476210),(788,231453774987314),(792,193528408555606),(793,3350805),(798,11807303346649225904173),(799,3449113),(802,3186971),(803,3219739),(808,3514715),(814,3219755),(818,3547451),(822,92364815532055),(825,3416373),(826,3449141),(827,68727597367349),(831,3449143),(832,15436677241),(834,3383611),(835,3416379),(848,3416411),(852,3219787),(862,15772475590),(866,60477099384858),(868,3449175),(869,229254751731762),(871,71032730830600308625367227),(880,23623065680),(883,68727597793336),(886,24092958823),(888,3416427),(890,3481963),(894,136352864600167),(899,130857722060849),(904,1040453574143418569),(905,127008023011496),(908,1071985918628880557),(924,1139513522209980564),(929,68723436617753),(931,8389492827),(935,1062978720179380399),(937,16643981369),(939,207273646833789),(942,126037305911864475186274386),(947,972894631594852509),(950,2809950),(951,1376313),(954,129206912049330),(956,75262569062031781549850772),(958,14967029935),(960,169328817643556),(962,6936791021115491557524),(963,11363577187812560371741),(966,1053937981793280162),(968,1071985919098699932),(970,1071985916481134748),(971,1441268441071386683),(972,129207314702514),(974,1071985916682657955),(976,1441220604195176496),(988,1269911),(990,126457461932231),(994,1062978718233223331),(996,127008761045161),(998,1139542112129949884),(1014,13423149177),(1018,15348663965057452277810),(1019,102266662002749),(1042,188022595969049),(1068,1071986469458452675),(1072,616563660768709048951132160180),(1074,208915598770229),(1075,139104127639708),(1076,16980484252),(1077,3383607),(1078,139104932782293),(1079,1062978719374139562),(1080,71939609518613187676946601),(1087,1139541563380875466),(1088,71939757254720105903128732),(1094,8154316667325106069658),(1095,441399498229973042),(1100,3129567),(1101,1630363545428901930),(1102,837759151493054619),(1106,129208120066218),(1107,8781713157803979694253),(1111,968391031363518614),(1112,186923084324869),(1113,60476898033702),(1115,1040449725718405270),(1116,208923115102268),(1117,3383679),(1119,136903694655657),(1120,3416405),(1121,25692699203085725853958164),(1122,991342),(1123,27918278712),(1124,25233924121),(1125,544982289659396116),(1128,27649843256),(1131,3129435),(1132,170978017976361),(1134,1540281106178940998),(1135,136903627808952),(1138,3416445),(1140,1058466323385409690),(1141,25502392379),(1143,3383390),(1145,136903493492920),(1146,855787295844245658),(1147,3129423),(1148,14966841518),(1149,3449209),(1153,3514649),(1155,3416421),(1157,14295916639),(1159,25300811808),(1162,8781708649257691013290),(1164,1062978718635778217),(1165,1071983720075550921),(1166,3129431),(1170,25502392373),(1175,8389509228),(1176,130857656180934),(1177,188421),(1181,3080313),(1182,25233924149),(1184,128658296479850),(1186,1474617),(1187,15436677288),(1188,84627500849882925092773908),(1189,210014103625815),(1190,8120942648),(1192,121510263562434),(1193,14631485535),(1197,8389509180),(1198,136355481845859),(1200,999920078253891738),(1201,14228742341),(1206,1531270608053510169),(1208,130305551278274),(1209,8120942617),(1214,990910129817362633),(1215,25636462695),(1221,770073),(1223,170428262187046),(1230,170428262187030),(1233,8634112169872106864802),(1234,1261054628464893974),(1235,995399983804268701),(1237,7382745120),(1240,186923084324937),(1242,423385099720368153),(1243,23623090201),(1246,51682885648409),(1251,102265051635863),(1253,138553297895597),(1256,93090424309049696622772249),(1262,12483723315),(1264,68725785460768),(1269,231452701007907),(1272,3121246),(1273,712729),(1274,3514721),(1278,1387141124581662740),(1280,986405430141468826),(1281,999917878962200774),(1282,1071983720075174051),(1289,68726859595835),(1293,128656686538949),(1298,1121517267924459668),(1299,851282596235452572),(1300,13356519129057466269770),(1301,1121522764475736245),(1303,208922914275453),(1304,15906726044),(1306,8120918041),(1307,139103053717676),(1309,8389492830),(1310,172627352576026),(1311,128657827389637),(1315,8191327264457543295155),(1318,1058450378654703779),(1320,1121526613773295805),(1325,188022595969094),(1326,3129375),(1327,1396176911138701359),(1329,9335110951675620638893),(1330,124808261599429),(1332,71637488735172821102379162),(1334,175925887410201),(1336,186922681647181),(1339,3407966),(1348,855786745685713044),(1350,968380583385489559),(1351,93700237486280246030647337),(1355,14362771508),(1357,109963243364404),(1359,481941791286378546),(1361,3088494),(1363,47832782774297),(1365,193520355352649),(1367,990912328840634522),(1374,138555109474428),(1376,175925887434777),(1377,8389599285),(1384,128657222557782),(1386,136355146301539),(1388,20804182054),(1389,1053968768722395188),(1393,1720545485716340783),(1395,8080592741425252499626),(1397,1117021365884354671),(1398,229256563482677),(1403,68727597400120),(1404,27985420347),(1408,130857387614403),(1409,15385007945872021471258),(1413,3137883),(1414,1724930340437008410),(1416,112162871140533),(1419,116561320050837),(1423,10604437653),(1424,9335124487216131555484),(1427,1067477920552427668),(1429,103915929772194),(1430,121510733455532),(1432,229258576756795),(1433,210560503734298),(1434,9150431836807632322724),(1437,7859263338287885222045),(1439,1441269534274584632),(1441,140754468700341),(1444,71032583247640519694049452),(1445,8670969634171584471212),(1448,8523364145386782736542),(1454,1071983719337238694),(1462,136353804124255),(1464,126458199326815),(1465,138552827412575),(1470,102265185853589),(1476,94909827262577444943003674),(1484,995395035397914781),(1487,128657222615135),(1488,8707921672961711890605),(1490,8191340772507579359426),(1491,122608030015637),(1492,210560503709721),(1497,1724911646591565866),(1498,131407344656581),(1499,138553901154425),(1500,986394981894971547),(1501,1062978719843958959),(1502,9150400309960302149780),(1503,106663500767381),(1505,117660227199034),(1507,68726389432361),(1508,113811936993429),(1509,1058450378587398298),(1510,15435874337),(1513,71335294344902343807885467),(1516,124258908332213),(1518,1116991672023973949),(1523,67103500542409780936261790),(1530,999919528095088794),(1535,1441182670641168413),(1536,1058458075168858268),(1538,8670956115124821647541),(1539,1139540462862434485),(1544,1058448728917385385),(1546,8670965130571285889173),(1552,25502392397),(1553,172633727918133),(1554,10182836934012116836370),(1556,116559172567189),(1564,11438098344859400626217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec1c3809d0351 0x46c0bd8b71002e 0x2f1c5b8409d803e 0x40d4804b002e) (w 0x1ac509411b813a 0x2f9a0bdcb9f015e 0x9fc5fa8ba51772 0x10c596817b09ca)) (q (w 0x426682c3094e 0x46c00c843d013a 0x1a6426985b48087 0x402183870526) (w 0x1ac5cf4043813a 0x2b642f5819f0362 0xe1c149867d0e5a 0x254c08d8043002e))) (q (q (w 0x7c15780008087 0x27600c82a680d7 0x1e2035c06b106d 0x89404740798192) (w 0x114c090849a8237 0x1cb4350872f0c1e 0x27604f809c82f7 0x1ac022823b05fd)) (q (w 0x27406d880d106e 0x6c035c7e7013e 0x27e0988092813b 0x1d7203bc0771249) (w 0x29c46b872d09ee 0xb0c245842b089e 0x11422780db117e 0x134419687d4814f)))) (q (q (q (w 0x2a5a053c045014e 0xec28180ff01b6 0x29e22780a70032 0x2bb439680430bd9) (w 0x140c07f41a9814e 0x13440e980190076 0x2bb439681a90bda 0x6a6053844f0002)) (q (w 0x7c0228077014d 0xcea03bc44f0352 0xa2439180bb13d6 0x2bc040827506da) (w 0xfd41b289330d7a 0x7c022876d11ba 0x36c04680d50852 0x10c28d85d1089e))) (q (q (w 0xab2046c077071a 0x1af4022857f015e 0x7a41be80ff1236 0x1de03b844f011a) (w 0x22c427681630079 0x1cb4399860f13ea 0x11426885ed0e5e 0xf622780770032)) (q (w 0x183c4d889b70fb1 0x134439989f50e5e 0x7c06d87f680ef 0x23622785d70032) (w 0x239404680770089 0x29e46b80778e5a 0x8ac08086470319 0xbe416882cf0242))))) (q (q (q (q (w 0x114422c85b7085e 0xd5c1fb85eb14ba 0x113c00f800100ee 0x1c7434287230c1e) (w 0x74c046872513ea 0x203bc03d014e 0x183403b801f075e 0x29c0e9808d0e4e)) (q (w 0x1f1201ec03d089e 0xa4c53b40778762 0x1324097888c811b 0x119423381d707d2) (w 0x11fa053c43b0346 0x8541fe81810156 0xe8409984668177 0x29440e885ad0736))) (q (q (w 0x9340fa80bb1656 0x34c193800b06de 0x35c19080a7047a 0x45c1fe40a78052) (w 0x2c7c3dc846508ce 0x2ee00584e708fe 0x38c05380af0105 0x17442e7829f04e6)) (q (w 0x20c021808c8107 0x1f6c16c86048107 0xcfc0c240198032 0x10c501886100b6) (w 0x64041808d099a 0x20e1828273007a 0x20c00c890b0119 0x9a00cc305007a)))) (q (q (q (w 0x1c544fa870d1176 0x20e079828e804f 0x30e2046c1a70529 0x177402c40d591b2) (w 0x7ca02ac4b700aa 0x25425b805501ae 0x2abc0fa800a80ab 0x16406b811505de)) (q (w 0x3340314059802a 0x33c231846506be 0x133413e895281b7 0x20dc561883481ff) (w 0xdf406f8484822f 0x4ce16087de8243 0x208a0c0c6670495 0x24f442341858a6e))) (q (q (w 0x4cc42341a3808a 0x67c25741a7808a 0xbe44c787a1059e 0xd406d41a984ba) (w 0x2b8c1214035819e 0x135c38688bb10d6 0x1c340d385c481b7 0x114423890b11de)) (q (w 0x82c1068518834f 0x10bc062862f01ea 0x241c22884590b66 0x1c440c241b19182) (w 0x1b4333814c830b 0x2b0419a82f5044e 0x183401387df02c6 0x22ec2f685eb0e2e)))))) (q (q (q (q (q (w 0x11442385c50e1a 0x9e02288470266 0x232c050842f0459 0x10744a4824a8143) (w 0xc3c026812709e6 0x81c33386910d5e 0xcd4198822700da 0x1c5c48189f50c1a)) (q (w 0x9cc2e885c50e2a 0x58c02288470582 0x91c03a85d2809b 0x27d43068335044e) (w 0x173438a8717060e 0xb043ac85c515ee 0x49e0b18045108e 0x23dc093804d1091))) (q (q (w 0x1f7c01385ed0bd6 0xb0446888bb14ba 0x9e02288470fbe 0x1360228185108d) (w 0x1f4118816701bd 0xcd406c8301044e 0x95c0b189a514da 0x1d6441780df856e)) (q (w 0x1f7c0268045108e 0x17ac47b8839099a 0x1c54481891d0bda 0x22ec52e87170c1a) (w 0x9c40281a30e1a 0x9e0228847042e 0x148a022c50b036d 0x93c10f404d817a)))) (q (q (q (w 0xee41da81bc824f 0x536000881a8267 0x1f6a0c2c03d0139 0x1ccc4fa84ed02c6) (w 0x27d41fa86308347 0x1c8c39281b78d92 0x1cbc0db8732837b 0xf4c322808e836f)) (q (w 0x13b4275811f0286 0x1cbc31f80390c16 0x194424c849b13ea 0x1344218894b0e66) (w 0x47e09d83228073 0x29e05382c511e5 0x10c244847d0f7a 0x1c7425188bb0bda))) (q (q (w 0xbc402885d7114e 0x1c640ea817f0a06 0xc8402a806b165a 0x12240534143887a) (w 0x15400a84e900b6 0x754281843d0642 0x50c4b084b10796 0x540698329039a)) (q (w 0xf145004055887a 0x15411c83691622 0x11a202ac0150652 0xda458883e107be) (w 0x2c9c58840a78aae 0x1de20a1c3690aba 0x7340a181f105ae 0x5f40598153014e))))) (q (q (q (q (w 0x99c3ba832117b2 0x50e45c806a814f 0x1f141d880430931 0x1cb447286a10286) (w 0xc4c078857f0bd6 0x33c21d827905e2 0x1ac05385bb084e 0x29e02a8027001e)) (q (w 0x3b4078c489030d 0x249454b40ed819e 0x2ea0bfc04313e2 0x1ac0bf8489064e) (w 0x33c06b80a700aa 0xe205dc01b01a6 0x2a5c2bf86310616 0x174c4fa85630ab6))) (q (q (w 0x25142f689f10e66 0x9c03582cb0086 0xb7c28480a700aa 0xe600d80bb0eea) (w 0xd1c3b381a108cd 0xc9c0e685610682 0x142416f80390912 0x29c06780bb0eea)) (q (w 0x1ac021850c8073 0x158c17883210876 0x2ee01c82790c22 0x2ec0e3801b00e1) (w 0x29c01c81f704f2 0x34c1a5403980aa 0x1dd4285814f039a 0xb8c190843d05c2)))) (q (q (q (w 0xf8423440558072 0x157406983cd066e 0x4240a781cd1462 0x1540678115014a) (w 0xe417182e10eea 0x11a424684708073 0x298c264805700ab 0x18c3ce80cf0b7a)) (q (w 0x1c603180370072 0x1e74067805508c9 0x269c03840558072 0x1572038c03900aa) (w 0x15403883ed07c2 0x2dc15e813e80ab 0x15401c826701ae 0x1dd405282ee80e3))) (q (q (w 0x1e7402a8071014f 0x45417740558072 0x245406b40718eea 0x1e7402a80710b7a) (w 0xb943cc40558072 0x2c2058aaf04de 0x7c400a8b4b165a 0x138c20a401583ea)) (q (w 0xf94069c3890177 0x5402b8469091a 0x7d4087800b0aae 0x7c4084806301e2) (w 0x33c3ba80a500aa 0xe43ce816d0a06 0x119c24680d280af 0x3c402b83e907ce))))))) (q (q (q (q (q (q (w 0x29408780630016 0x540fa81f10212 0x140c2ab80cf0eea 0x15401c879d02da) (w 0x34e0be83be80af 0x28dc02b80cf0eea 0x15401c879d03e2 0x10c0de85d6827f)) (q (w 0x4fc05980f101b2 0x4ec51b806300d6 0x15400a802703e2 0xbc43ce80cf0eea) (w 0x4ee01c805705d2 0x9c06c81b70bd9 0xe43ce8055002a 0x4fe244806b0086))) (q (q (w 0x33c09f80d30165 0xe43ce877500ae 0x56401940d38036 0x7d42718093082a) (w 0xf9402b8557002a 0x2efc066846314ca 0x16c1c480cf08ca 0x1540f880d3006a)) (q (w 0x5b4281813b0eea 0x296a01ac0390f3a 0x2ea02bc3650122 0xd3c23085c90b4e) (w 0x16c02b806480b7 0x1ac05a8563004e 0x99c01c879d002a 0x1542a7803501ae)))) (q (q (q (w 0x27d437040578036 0x10542e984170e4a 0x274013856309c6 0x153c01c879d002a) (w 0x10c51d405b80aa 0x11a451b806580d6 0x1e74067805b067e 0x35c02a81f10072)) (q (w 0x15e02b8563006a 0x10c09e815b012d 0x138c0ac405b88c2 0x16c23281310123) (w 0x2b4048405b815a 0x1ac02d8097826a 0xd3c1ae80630036 0x1e7400a81f1019e))) (q (q (w 0xb6c06b85bd0072 0x153c2b1803505ca 0x1540fa80570066 0xfb404b806280b7) (w 0xe43ce801503e2 0x15c01982e50b7a 0x25e01a805503ea 0x11a4056809f0121)) (q (w 0x1e7400a80cf012e 0xcc17285bd0072 0xcfc02a81f500ae 0x15e01a80d700b6) (w 0x56409a813108d1 0x18c01980ad09c6 0x156442c83c3078e 0x7d40f880cf00ae))))) (q (q (q (q (w 0x16f401c879d002a 0x15401a82e501ae 0xf0c3b3806280af 0x3a202dc55910b2) (w 0xcfc0c8409187da 0x18c3b3809786b6 0x15c244805b0122 0x7c401a85bd01ae)) (q (w 0xe43ce80cf00aa 0x1744d3806e806b 0x153452882eb1462 0x10ec24480350072) (w 0x21bc1a3806680ab 0xbac2de80d71742 0x132202bc1f105ce 0x18419082dd00e2))) (q (q (w 0x15402b831703e2 0x16e01c843b0912 0x84c06b886f0991 0xc5c0f8806100b6) (w 0x10ec244805500ae 0xd045d040578072 0x29c02dc5bd01ae 0x7c402b8463144a)) (q (w 0x10ec19084890072 0xf0c5e9405780aa 0x17605287750a12 0x19e3ba8267016d) (w 0x10ec02b806301e2 0x35c2a981d480df 0x3c402e806f00e3 0xd401c805700c6)))) (q (q (q (w 0x15602a843b0642 0x12243b3805f012d 0x42403840578876 0x10ec190805500ae) (w 0x3ac02ac0350072 0x138c0ac836e80af 0x119409a805700bb 0x14242af801500aa)) (q (w 0xc8401c803500e2 0x564208803280af 0xce22e81350406 0x4f402fc15b1355) (w 0x15fc27189530066 0x543ba82db1776 0x15c05683210abe 0xe401a80710a12))) (q (q (w 0x269c234403380aa 0x1c401983410aaa 0x172019c039006a 0x4e40988059015a) (w 0x142419080550066 0xce01c803500e2 0x177c51b81f105d5 0x5600a886e80af)) (q (w 0xd4038803300cd 0x17c02e40598072 0x2b401a857f0072 0x1ac02a80430a12) (w 0x16c031405d802a 0x15c04a405b86ba 0x16402d846900ba 0x1c43ba83210066)))))) (q (q (q (q (q (w 0x2da019c039006a 0x172a02bc469026e 0x167c23281b306a6 0x4dc45285910b3a) (w 0x15c1ae80630336 0x152c175821d00a2 0x1dd413380330a9a 0xc8401a803900e2)) (q (w 0xcc082836e8067 0x17a202bca31006a 0x15fc4a9849d1616 0x3e40138055006a) (w 0x157c1d88321002a 0x1dd4172850900ae 0x43c1b740158066 0xd41908033002a))) (q (q (w 0x50c03b84a0802b 0x17a439688e50d42 0xbc421380350afe 0x33c5e58a4d01f2) (w 0x5421e81a70072 0xce02a806b0086 0x17ac1d88b030e59 0xcc433890b0f8a)) (q (w 0x29345e5812d01f2 0x109c21e81a7019e 0xe401a857f002a 0xb640d185ec802b) (w 0xf400a801f803e 0x7a00ac01b00d6 0x13e43f1401f830a 0x1b2421888250c52)))) (q (q (q (w 0xce12a80270c62 0x94440189bd0fa9 0x27d439180430066 0x1ac05785d30e4a) (w 0x5401d801b002a 0xd6051801e8067 0xdac51280ef07f9 0xec0bb80ab01da)) (q (w 0x22dc01485bd00d2 0xcc01a80c7040a 0x21c00f80150036 0x5e00b806a8053) (w 0x3e01482c5001e 0x3c46f801b00c9 0x2bc04e400f803e 0x64007c015001e))) (q (q (w 0x7c436806b0912 0x22fc56d892e8033 0x21b403580af0912 0x64007801f002a) (w 0xcf42668a3a8033 0x3c4a38747004e 0x6c03580af0032 0x3e00f8489002a)) (q (w 0x10c00a80af1475 0x3e007801b00d6 0x150200ac1750f19 0x974547899d0cda) (w 0x5a00cc00f0002 0x3c08540178036 0x6200fc06b007a 0x5c515401986c6))))) (q (q (q (q (w 0x663b780188053 0x4035804305f5 0x6c01488df001e 0xdd401088ae8053) (w 0x1fd2010c269148e 0x97400d806b15f2 0x3c000843b0ede 0xce014848d094e)) (q (w 0x6c03580430031 0x5c01484a70066 0x7c01e838a802f 0x5e00b801b00d6) (w 0x6c03580e302fe 0x1a643cb4019801e 0x5c00c880115da 0x1ac01e800f0002))) (q (q (w 0x400b804b0036 0x7ac1b44001801e 0x444276400f8622 0x1b3c2848114802f) (w 0x660b781bb11d2 0x54c2598c150165 0x220200dc16f02ae 0x2af200fc5090e32)) (q (w 0x437e40298002 0x415587528067 0x11a42438970806b 0x14c43f0403988ca) (w 0xf600081fa8077 0x2782021c2c10fc1 0x13202ac30902c2 0xf5c275838f07e6)))) (q (q (q (w 0x1ccc30789f50c12 0xc1c2f680fb0e5e 0x1542bb80010eca 0x215441a883f16da) (w 0x14440d8404d8002 0x175c4db84eb07b2 0x23944fa89250ba6 0x1543b2872d0e66)) (q (w 0x1562f68001106a 0xe9408981710035 0x91c11080190016 0x20c07989cb1842) (w 0x202c0a6830704ce 0x1d9449288eb0bae 0x9c266804d10aa 0x2a00cc00109a2))) (q (q (w 0x23a41fe82810036 0x43400f81148037 0x3014588801a803f 0x272c00f84b3078a) (w 0x110c133808301e6 0xa0406b801a80af 0xa3c00f89cb023e 0xbb40288b488037)) (q (w 0x7dc1368037021a 0x14628580450f2a 0x47c14080d705d1 0xa3c00f801b1396) (w 0x6e221805700a2 0x215440580530fc9 0xc940d4401f8002 0x124546800b006a)))))))) (q (q (q (q (q (q (q (w 0x9a44e580630196 0x12cc14084ad078a 0x206c221885511d2 0xd5401240498002) (w 0x994131822b08a2 0x206c16882d30b6e 0x26422940518002 0x15e32382370202)) (q (w 0x6341158089059d 0x59c031811d00ae 0x12b402483c51396 0x7c02880f90966) (w 0x6c40d821905f2 0x183c33f86850c1a 0x64391871d0e4e 0x135c26a84cd0eca))) (q (q (w 0x15426880270886 0x442a8835009a 0x272c5738bdc8033 0x12b44ad83c50aaa) (w 0xdbc10c81130966 0x9c22180190afe 0x215402a84cd09a2 0x213200cc001009a)) (q (w 0x43f2401b8002 0x126000880a803f 0x20fa026c0011069 0x424940518002) (w 0x15e000882880ab 0x17d202cc00110a9 0x4428405b8002 0x17e000876480bb)))) (q (q (q (w 0xb22032c0010ff1 0x44ae40678002 0x1be0008b3480d7 0x2f72038c0011711) (w 0x42fc40778002 0x21e0008ad48107 0x1f2012c0010049 0x4044407d8002)) (q (w 0x2460008bbc8113 0x49204ac0010411 0x45b640978002 0x27600081168133) (w 0x2baa051c00101a9 0x406f40a78002 0x2b61798bb28003 0x9a01cc0d10071))) (q (q (w 0x12fc4be40b78966 0x31e030857c8177 0x9a065c42b02f5 0x110c01340cd887a) (w 0x3560b7802681a7 0x9a06fc3c5004d 0x137c01340e38796 0x3b61e4802681d3)) (q (w 0x9a077c4e1004d 0x12dc01340f18976 0x3ee089802681e7 0x9a082c10d004d) (w 0x12a40134107820e 0x42e25e80268213 0x9a086c4b9004d 0x128c013410f896a))))) (q (q (q (q (w 0x45608a80268227 0x9a08bcbb9004d 0x12ac013411d895a 0x9e2588026823f) (w 0x42092c49709c5 0x125c0094011892e 0x4c624b84c48027 0x392010c4870041)) (q (w 0xa8402440e5835a 0x1ccc4fa818e826b 0x15a4268805f0bda 0x4e602e85850b06) (w 0x4ee0b0815f0435 0x17bc39989f50079 0x25209cc4d10272 0x25c08e83df057a))) (q (q (w 0x2ec45d85ed099a 0x2a9c53680510d2e 0x4f602480f3019a 0x7a09fc5330035) (w 0xbc42908319027a 0x17b209ec0f30bce 0x9c04b80f91666 0x289a0a1c0f3019a)) (q (w 0x474603839f025a 0x28fc1ef830d176a 0x4b40a1814c825b 0xbc4066846908ca) (w 0x4720a1c0f30bce 0x53e51f8a1b1792 0x55e08f8ba7004d 0x18341788401003d)))) (q (q (q (w 0x56e028891d0e6a 0x7c2f680351751 0x1e20afc2f1099a 0x1e624282bd0702) (w 0x57c08e89c702b6 0x179c0668143026e 0x3e451e414381e6 0x6720adc14d05e2)) (q (w 0x7c0b183330e0e 0x1cd4306877d0b36 0x133402e801b12fe 0x57c243803282bf) (w 0x118c0ad811d0816 0xbc40668157029e 0x6c4bf872d0d0e 0x4fc02b403380ba))) (q (q (w 0x1c4002835f027f 0x1194096802701f2 0x1cb4343803308d2 0x4f40a1801b12fe) (w 0x33407985e705e2 0x13402e85630272 0x199416a40338106 0x4e6165808880e3)) (q (w 0x1e1a056c0ad0bd9 0x183c33a84570a2e 0x3a4005413d8186 0x262c00f40e981de) (w 0x143c2806281df 0x474048810b01e2 0x141406480ab02ee 0x1f4055c0d30b82)))))) (q (q (q (q (q (w 0x56e069844f0287 0x1cbc01a867f1339 0x364580857f0bd6 0x56c1348381090a) (w 0x26426880d3099a 0xf5417b81ae82b7 0x78c012415f859e 0x1bc4217815f03c2)) (q (w 0x1cb431485010d0e 0x6c053897f0e5e 0x17427c805f02b6 0x135426b84d10272) (w 0x2f40c4878682bf 0x9602f818d004a 0x152407c83b1016d 0x4d4461416d85aa))) (q (q (w 0x8dc05e80c305fa 0x17c0f081e3031a 0x46a0b7c04900ba 0x5bc167816d05fa) (w 0x17402f86890de6 0x920b6c04901a6 0x16143148501085e 0x8da012c67509f2)) (q (w 0x2f409e87870312 0x1ab41ea40bd8cea 0x62434580030dea 0x13e417e8787059e) (w 0x1bda001c42d085e 0x192c1ea810100e2 0xc02780f50d5a 0x18a427c842f085a)))) (q (q (q (w 0x9405e818d03c2 0x57c024816d0cea 0x26426884d709aa 0x17c09c80ef099a) (w 0x20c2b4856709f2 0x2692001c03300ba 0x113c00f807d01b2 0x145c11a8454804b)) (q (w 0x5a44e88259011e 0x19d400f80c1056a 0x15a42b3805f0c1e 0x1c611285ea809f) (w 0x4d45ff40bd94ba 0x2f42c2813b011e 0x12402f85eb11ee 0x13c34d872f0183))) (q (q (w 0x1742b485670092 0x3a403e404f8066 0x454063800f02ee 0x42c078850500c6) (w 0x148413380c90b82 0x158c027800f81a6 0xc0a68033089e 0x46c2f4404f8106)) (q (w 0x1b7439784dd0292 0x14404c84290c52 0x159c27c805f009e 0x13e019805d0ad2) (w 0x1cbc24c853f0be1 0x13e421586290da6 0xcc02e804f09a2 0x13442158a9e809f))))) (q (q (q (q (w 0x18a4397897e81eb 0x13c00d805d09f2 0x226c30d86f68237 0x8dc08c83bb03be) (w 0xdc435186a50d52 0x13e428f85330a26 0x1bb4214842d0ace 0x46607a805f005e)) (q (w 0x19fc14e80dd003d 0x37626b85f10e5e 0x3740d281c90a5d 0x135c2f8872d0de2) (w 0x3d42b4805f0232 0x376216842f09f2 0x226c1f8816109dd 0x724047865f03ca))) (q (q (w 0x17402f81a5046a 0x10b421780a70036 0xd414a40f589aa 0x1cb433f86f101ea) (w 0x37426a85f10e5e 0xc02e85690ace 0x46c02780a70036 0x54023404f8066)) (q (w 0x23dc0c6404780fe 0xff400a407f94ba 0xa34095801586d2 0x13c22782530516) (w 0x53404183150066 0x14ec00340dd8006 0x1fc0b0873313ea 0xac0e586b301ce)))) (q (q (q (w 0x18409881150672 0x4bc227805f0332 0x1e130825f00ca 0x654015c0f100c5) (w 0x1a008c12f0022 0x2a240cb83290442 0x134458688d6800f 0x3e4003806301e2)) (q (w 0x11c00a8011025e 0x12418a8253050e 0x161403f4007829a 0x133403e40118bd6) (w 0x24742f6801b00a2 0x2a435c88bb12fe 0x2c5c6148453177e 0x1c39c8b99016a))) (q (q (w 0x534024852101ba 0x13c22785b704a6 0x15a404180330006 0x1e2b1805d0ace) (w 0xc0c08181290d31 0x23c32380c10186 0x442c2813b09a2 0x297447b85ed017a)) (q (w 0x46139805f0bd6 0x1cbc307896d003d 0x159c003825b0022 0xc019805d0ad2) (w 0x472001c04f0b6e 0x15fc5904007822a 0x5606f811e8023 0x18a019c0ed0ab1))))))) (q (q (q (q (q (q (w 0x156401b804781be 0x11e0238558806f 0xca027c4cd023d 0x9a019c5030b2e) (w 0x45417640619662 0x2812032c5bd0a12 0x14242ac407f8a0e 0x1e5408a408381c6)) (q (w 0x2c2054c1050106 0x2c6013811f02a2 0x156a061c0df0abd 0x47a035c4f500d6) (w 0x4dc2f340dd81da 0x3b60318a3708ca 0x21a207ac2ab0131 0x4662f3810381a2))) (q (q (w 0x4fa01dc2c10075 0x169c01c81551602 0xbc42f387cd10d2 0x10ec00f81630662) (w 0xe65a187350c1a 0x46e02889f3003d 0x13342f680350072 0xc3403c84688253)) (q (w 0x47400d87b9116e 0x17b446b897f012e 0xd421d805d0072 0xf201cc11b0252) (w 0x235c39989f509a2 0xe601c80f3007b 0x235c07c80df004d 0x1a5c34388bb05a2)))) (q (q (q (w 0x5341788ac10d32 0x148460385e70112 0x1e64f980510876 0x3044037800d0121) (w 0x3dc2ef8a3704ce 0x3ca006c56f04e2 0x7c0b180790296 0xe601c856f006a)) (q (w 0x1be146819300cd 0x254232834312e1 0x1542f3886901a2 0x10ec081846880f3) (w 0x346268894c812f 0x22ec2f688d7009d 0x25c18685c50e1a 0xe421d80350bce))) (q (q (w 0x15bc2f3404f80f2 0xa440cb809080f3 0x13c06880f2812f 0x25a027c0350072) (w 0x34204bc291032a 0x3cc01c80f7806a 0xf1c0f6800a8207 0x14241b787911642)) (q (w 0xc9400981588253 0x4a4049800d01d6 0x3cc0928a370982 0x55c0a78462801b) (w 0x21a42904013819a 0x3ae43485e68127 0x22ec08c88d701e5 0x46601c893b0e1a))))) (q (q (q (q (w 0x4960138a3f0239 0x16fc067806f1675 0x70429689a280df 0xa4414680670326) (w 0x11a41ad839504d2 0x3ac3e6806f08ca 0x1be081804f0232 0x84006407980f2)) (q (w 0x13c08c809704d2 0x360378079146e 0x4e066801308c9 0x171438688bb11ae) (w 0x6fc2e0402180aa 0x21c2037c283009f 0x24407481dd049a 0xd74058811f022e))) (q (q (w 0x1bc234812d024a 0x4c34080c903fa 0x15e4192831d0636 0x1425f80210876) (w 0xd401c800d062a 0x8601c803501a2 0x22ec306891d167d 0x2ec2e2870d0e2e)) (q (w 0xbc401c80350042 0x242010c00d000a 0x15444e80e91232 0x11a4232815107ca) (w 0x55c058811f004e 0x12fc18e80cd01be 0x340028575062a 0x15601c80f70042)))) (q (q (q (w 0x1540a280d101bd 0x1401c80350042 0xaf408e400d801a 0xe615e81248043) (w 0x156234830d004d 0x1be05480fb06dd 0x252013c0df004e 0x47408f82bd061a)) (q (w 0x246155894c80f3 0x340798079099a 0x3cc03c84cd01de 0x2562688079801a) (w 0x25429b89730fb1 0x7a03cc079007a 0x53402480958386 0x2c607b80cc8153))) (q (q (w 0x95c073410380f2 0x18340e4863d1556 0x1cd41b3867513ea 0x954070872f0e66) (w 0x17c48e817300f6 0x33c0b3890b019a 0x144006804900ae 0x251408180790876)) (q (w 0xd7c07f4079801a 0x41407583170632 0x3cc00684cd023a 0x179c013831880f7) (w 0x242067c0f30ade 0x119203dc07900f6 0x121c01cc0fd0072 0x3407980cf00f6)))))) (q (q (q (q (q (w 0x17b203dc0f700f2 0x1ec08d40e18132 0x34079803881cf 0x4cc1194039890e) (w 0x22dc00d80a7034a 0xafc31e80d90872 0x95c12a827b15b2 0xc024805f128a)) (q (w 0x19fc30684d100ba 0x17b439787350cea 0x34043803909a2 0xe603c80e700f6) (w 0x8fc3358619003d 0xafc0468535034a 0x17c4a2825515b2 0x7fc27b84d10092))) (q (q (w 0x1cbc39a867f0c1a 0x15bc00d80ed0bda 0xe406784d10452 0x1ec07380bb090e) (w 0x46a01cc079001a 0xe421d890b0122 0x2f0c611811c8073 0x342f684cd070e)) (q (w 0x1c3445d868701e6 0xaac2e2870f0072 0x171438688bb11ae 0x34010407b8556) (w 0x1ec079848708ca 0x8a4403402180f2 0x27f43eb40cf8a62 0x121c00988c9019e)))) (q (q (q (w 0x2d403c80f30072 0x19d447d800d0556 0x3cc23288990e5e 0x8403c807b090e) (w 0x2a9c00f402181ee 0xe40a682f300a2 0x1ee00680210092 0x1b1428581ef0021)) (q (w 0x2df405284c7020e 0x4c05d811d01f2 0x3f41ad848708ca 0x51c00f401181e6) (w 0x13342f6872f0cea 0x3cc23280b50022 0x840248039029a 0x1e403d8487001a))) (q (q (w 0x84024814d012a 0x2a2008c039001a 0x3400880cd0162 0x354003400d8072) (w 0x464338046800f 0x4e19a80730661 0x52010c9b5003d 0x414534401581e2)) (q (w 0x324007831510d2 0x314050400f81a6 0x58c01cc8c10012 0x183429c801302c2) (w 0x1c3c386871710d6 0x134c006882d0b8a 0x894333862b04e6 0x2a8c26a84d70b0a))))) (q (q (q (q (w 0x1f72023c0f50b8a 0x1d5429b8539007e 0x19cc460838709a6 0x171438a89030e1e) (w 0x3441680470556 0x134c41e8ad109a6 0x1ce06c807c808f 0x1e6386886b133a)) (q (w 0x203c13480ab0241 0x34c06485371602 0x34c2bf85c500f2 0x340078035001a) (w 0x21ac039834480f3 0x8b2039c93b0e1a 0x58c004803904aa 0x1c3c29c801302c2))) (q (q (w 0x1c5c306870d10d6 0x199c31584f90b8a 0x13542698585044a 0x43f1403989ae) (w 0x183401c87611012 0x171438a87171206 0x3403c82ab00e6 0x34c26b84d5099a)) (q (w 0x4a000c8c5008e 0x1c5c3068539179a 0x89402186670b8a 0x135c4a085810b0a) (w 0x2442688001118a 0x31431986b68003 0x13ac04d83b7083a 0x3c0ad814c8073)))) (q (q (q (w 0x404c800d009a 0x18f453880c08087 0x1a6439686b90ce2 0x251412a86cb0c4a) (w 0x13402180478092 0x4043805d001a 0x13430a801e8087 0x17b439786c9001a)) (q (w 0x224314407380a2 0x1cc2f6800f0e5e 0x400680870086 0x174006804d008e) (w 0x28a2007c001010e 0x9a405b8b010762 0x14403e80ab0f72 0x109c006804d0852))) (q (q (w 0x50a021c6f1099a 0x17ac2bf8b0104d2 0x14426680430e5a 0x109c006804d0852) (w 0x21c02e800301de 0x6e2021c001001e 0x1f431d80d910d6 0x109c266804d004a)) (q (w 0x3bc026842900a2 0x3400780430092 0x25c015400f8002 0xbb4082812b0126) (w 0x22427f831503b2 0x1cb431486f104a6 0x6c00685eb0e5e 0xc043800f014e))))))))) (q (q (q (q (q (q (q (w 0x17aa012c00100ba 0x21c01280490c3e 0x96000800f014e 0x4c0d282370cd1) (w 0xd40b188b3011a 0x18342db805f003e 0x14d439787350cfe 0x94006804d0bd6)) (q (w 0x400780a70036 0x12644db8038801f 0x27d453889b108a6 0x32c30786290d42) (w 0x17b4397872d0e66 0x13421584d104e6 0x840244025801a 0x13421584d1004a))) (q (q (w 0x3c02e8087001a 0xe1c2f640018002 0x4e3338012801f 0x2c5df809f02b1) (w 0x8440f683250522 0x424008803703de 0x14603810b0226 0x20c2ad80df04d2)) (q (w 0x1634281803310fe 0x3002008c0010ade 0x14841b4810b01e2 0x862b7806f062a) (w 0xaac12e80db1299 0x9629888171276 0x4400080210a7a 0x23e408580068057)))) (q (q (q (w 0xdc06b831905d2 0x20c037874f008a 0x1634281855901be 0x90a019c0010ade) (w 0xaac2f58a5d14be 0x14f428d803313ba 0x1c3443588bb0002 0xae01582ab0b8a)) (q (w 0xdc18c81f100c9 0x1c08580f100c6 0x15fc2668083008a 0x22ec2b785eb0bda) (w 0x415585c50e1a 0x429e802b004a 0x58417b8330800f 0xae0858062804b))) (q (q (w 0x35201cc015023a 0x3c406f80270f8a 0x18a4017898e8087 0x309403a40458cfe) (w 0x241c4608519045e 0x263c16a867d003a 0x223c217802f0202 0x191c32e808f06b2)) (q (w 0x13dc091818d0c56 0x742c485ea803b 0x1a6c36e872f004a 0x18c0ff80450d12) (w 0x34c00a8c070216 0x133404c84d509ae 0x13402f856f0a7a 0x13dc0448273001a))))) (q (q (q (q (w 0x840a680110036 0x79a00ec0070002 0x197c016818b059a 0x5240d281c90c92) (w 0x18344c7899d011a 0x10bc33f868713ea 0x1cb43998735085a 0x742f681db0e5e)) (q (w 0x34026805f0a7a 0x4400d84f70112 0x1c0008021029a 0x65c0e78126803b) (w 0x301c0858063049e 0x52002c56f000a 0x56266809901a6 0x76c396842700c1))) (q (q (w 0x179c17880150bda 0x1dbc00280f101be 0x53427b801d053e 0x15bc00880210036) (w 0x7e2002c0070002 0x1f2403f85ad049e 0x15640a683dd0096 0x140c01982290ab6)) (q (w 0x46000856f0b1a 0x2dc0f880e3041d 0x15bc03783190072 0x8040368180803b) (w 0xb3c19785eb0456 0x114344869b0e5e 0x740a680a305e6 0x34c008801b09ee)))) (q (q (q (w 0x26426a84d7002a 0x13402f8001099a 0x12412a8945001a 0x179a008c007000a) (w 0xc6417581f10056 0x7d40328240802b 0x35400e801511f2 0x15bc037831904f2)) (q (w 0x42b780430002 0x28f40048140802b 0x1ac3c081690c7a 0x76433a86870c1a) (w 0x2b4397872d0e6a 0x540a682f30bda 0x1244a282550022 0x42b7853d000a))) (q (q (w 0x6003800d009a 0xf401a894d09a2 0x3ec00540018002 0x13a002c0dd023a) (w 0x3a400240078876 0x4045400581a6 0x2e29b87d88013 0x2eda006c0010051)) (q (w 0x28c403740118002 0x33c4014015820a 0x203437380af0656 0xfc3f3401b8002) (w 0xe343b4800d036a 0x1c3c33988c10036 0x42e287151206 0x200200dc01b0cee)))))) (q (q (q (q (q (w 0xaac000801b013a 0x239449280088037 0x6c54d85c50e1e 0x14c00f401b8556) (w 0x13449287230c1e 0x400d80590092 0x7646487d48037 0x3e2f68183001d)) (q (w 0x3c39788fb0039 0x3e00d85370ffe 0x243a00ec8bb08e5 0x20ac3888111099a) (w 0x1c3400e88410a6e 0x8600d85c50002 0x1b82012c3dd0ab1 0x158c2c685a9082e))) (q (q (w 0x27d402d85d30102 0x84387871511ca 0x3a2010c5c50002 0xdf445b806901ca) (w 0x592014c0b90e22 0x158c05785030b1a 0x402d800d0dce 0x1c544fa80168057)) (q (w 0x40148b73127a 0x84007801b0116 0x16a200bc0010056 0x19dc00b401b804a) (w 0x15c4013400f801e 0xa4c4274017821e 0x14c440388c70002 0x4415400f801e)))) (q (q (q (w 0x9600087e68043 0x16a013c00100b1 0x4429402b8002 0xbe00080be805b) (w 0x5aa019c00116e5 0x408840398002 0x60008018807b 0x662c685030035)) (q (w 0x9c28982550109 0x1dc560801e8037 0x9c43287270c1a 0x1dc024801b0092) (w 0x8a400c401b804e 0x6a01fc5630006 0x43c031400f801e 0x434031401b821a))) (q (q (w 0x3e4a2800e8087 0x5e429887430fc1 0x1d5c2e240458022 0x1260228229008f) (w 0x1e82025cbc30bd9 0x28bc2c685ab048a 0x1c5c306802b008a 0x158c38688bb0096)) (q (w 0x171438788e50ba6 0x712024c0490097 0x27c059404d80ce 0x3a4546811702b2) (w 0x1f2403f8b5104d2 0x140c06989311602 0xc94025800f0b1a 0x34402487ed008a))))) (q (q (q (q (w 0x16142f54047808e 0x2e4014804c8093 0x67c0174029801e 0x17b42bf803316ba) (w 0x1c3445d886b0bd6 0x2402380450b8a 0x6ac0074009808e 0x2601a8008805f)) (q (w 0x2dc2bf84cd0491 0x542b880df0b52 0xbc458884230012 0x30a019c00f0012) (w 0x9e42858b110ae2 0xbc01b404583ee 0x15542ab80e30a9e 0x23e419480b702a6))) (q (q (w 0xcc1b483fd11ea 0x2400a826701aa 0x2400a8045001e 0x8c0404009801e) (w 0x1c3c2b1845a8047 0xaac34085c50032 0x3a00cc0230056 0x2c44007402f84ce)) (q (w 0xde063800e8067 0x3a022c369001d 0x1c00740478192 0xbc06685c0800f) (w 0x6c0668054801f 0x7c4021401b806e 0xcc1fe8045000a 0x10ec0178017002a)))) (q (q (q (w 0x141408a801a800b 0xbc0078007008e 0x3dc00440078876 0x20400886810056) (w 0x442e2870f11ca 0xac004400f8076 0x1f72004c0230032 0x24ec386801d146a)) (q (w 0x8a451a800a8023 0x8c004800f0022 0x2f402480128013 0x1c3438b88bb0c1a) (w 0xe411485c5005a 0x6d401282c1007a 0x2400685370042 0x2e0138009801e))) (q (q (w 0x2c00f84330299 0x254408f400d8012 0x29c497400f92c6 0x46004800b0006) (w 0x3400880050001 0x7c0b1814b0012 0x16004811b0012 0xfc3a38029000d)) (q (w 0x1401589f300a2 0x24005800d003e 0x3600480e0800f 0xd403885850025) (w 0xea2008c1b50bd6 0x440208713001e 0x1c9c306805d06fa 0x105c4db84cd02ba))))))) (q (q (w 0x34c00f816309e6 0x22ec39289f5001a 0x1c00080810e3a 0x3e0058009000a) (w 0x3c02b83910061 0x13cc266807d01b2 0x34c00f8163136e 0x18fc45d89f5001a)) (q (w 0x204391871d0e4a 0x2400380050002 0xc3a340058016 0x2400380050002) (w 0x16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4052,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),(R u71 Z1988 71),Z3327⟩,⟨(R u71 Z312 71),Z1298,(R Z2220 u123 123),Z3578⟩,⟨(R Z602 u5 5),(R u32 Z1492 32),(R u57 Z2505 57),Z3835⟩,⟨(R u65 Z837 65),Z1786,(R u63 Z2817 63),Z3952⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4103,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1110,(R u120 Z2043 120),Z3385⟩,⟨Z391,(R u32 (R u27 Z1376 27) 32),(R Z2302 u61 61),Z3620⟩,⟨(R u6 Z638 6),(R Z1531 u96 96),Z2632,Z3875⟩,⟨(R u27 Z900 27),Z1838,(R u120 Z2893 120),Z3976⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4130,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1156 71),(R u121 Z2100 121),Z3437⟩,⟨Z437,(R u32 Z1394 32),Z2374,Z3713⟩,⟨(R u7 Z688 7),(R u65 Z1673 65),Z2713,(R Z3904 u76 76)⟩,⟨Z979,Z1883,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3998⟩⟩,⟨⟨(R u70 Z279 70),(R u57 (R u27 Z1232 27) 57),Z2158,Z3522⟩,⟨(R u27 Z490 27),Z1466,Z2421,Z3763⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1742 u114 114),(R Z2752 u125 125),Z3929⟩,⟨Z1019,(R u70 Z1940 70),(R (R Z3205 u122 122) u125 125),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1073 6),(R u71 Z1997 71),Z3335⟩,⟨(R u7 (R u6 Z316 6) 7),Z1312,Z2252,Z3593⟩,⟨Z612,(R u32 Z1497 32),(R u121 Z2531 121),Z3841⟩,⟨(R u50 Z854 50),Z1796,(R u63 Z2824 63),Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4110,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),(R u57 Z2067 57),Z3405⟩,⟨(R u65 Z403 65),(R u32 (R u27 Z1381 27) 32),Z2311,Z3663⟩,⟨(R Z656 u46 46),(R (R (R Z1585 u91 91) u96 96) u127 127),(R (R Z2642 u116 116) u123 123),Z3880⟩,⟨Z921,(R Z1848 u116 116),(R u120 (R Z2906 u116 116) 120),Z3982⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4138,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1174 32),(R u121 Z2107 121),Z3445⟩,⟨Z447,(R (R (R Z1426 u76 76) u91 91) u96 96),(R Z2379 u112 112),Z3719⟩,⟨(R u7 Z701 7),(R u65 Z1682 65),(R Z2726 u61 61),Z3911⟩,⟨Z989,Z1892,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4006⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1251 121),(R Z2168 u122 122),Z3546⟩,⟨(R (R Z521 u76 76) u91 91),(R Z1477 u125 125),(R (R Z2433 u112 112) u127 127),Z3778⟩,⟨(R u1 Z795 1),Z1754,(R u50 Z2760 50),Z3935⟩,⟨(R Z1028 u5 5),(R u70 Z1949 70),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),(R u71 Z2003 71),Z3352⟩,⟨(R u71 (R u70 Z342 70) 71),(R Z1320 u122 122),(R (R Z2272 u76 76) u112 112),Z3598⟩,⟨Z619,Z1512,(R u52 (R u50 Z2553 50) 52),Z3860⟩,⟨Z866,(R u52 Z1818 52),(R u120 Z2836 120),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R u57 Z2076 57),Z3418⟩,⟨(R u65 Z411 65),(R u27 Z1385 27),(R Z2327 u125 125),Z3690⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1610 u31 31) 32) u64 64),(R u52 (R u50 Z2649 50) 52),Z3884⟩,⟨(R Z945 u91 91),Z1852,(R u120 (R Z2911 u116 116) 120),Z3988⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4159,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1210 u96 96),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3486⟩,⟨Z466,(R (R Z1451 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3735⟩,⟨(R u71 Z727 71),Z1693,Z2738,Z3917⟩,⟨(R Z1000 u116 116),Z1905,Z3158,Z4012⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1263 u91 91),(R (R Z2191 u44 44) u59 59),Z3563⟩,⟨(R Z550 u44 44),Z1481,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3803⟩,⟨Z814,Z1768,(R u120 Z2782 120),Z3942⟩,⟨Z1039,(R u7 Z1962 7),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R u70 Z1100 70),(R u48 Z2016 48),Z3376⟩,⟨(R u1 Z373 1),(R (R u27 Z1346 27) u59 59),(R (R Z2297 u46 46) u61 61),Z3615⟩,⟨(R Z628 u69 69),Z1517,(R (R u50 Z2566 50) u58 58),Z3866⟩,⟨(R Z894 u114 114),Z1830,Z2845,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4123,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u57 Z2083 57),Z3428⟩,⟨Z425,Z1389,Z2362,Z3707⟩,⟨(R u70 Z677 70),Z1640,(R u52 (R u50 Z2662 50) 52),Z3897⟩,⟨(R u52 Z955 52),Z1869,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3994⟩⟩,⟨⟨(R u70 Z275 70),(R u57 Z1225 57),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3512⟩,⟨Z474,Z1457,(R u63 Z2394 63),Z3758⟩,⟨Z735,(R u50 Z1710 50),(R Z2747 u125 125),Z3921⟩,⟨Z1004,(R u6 Z1921 6),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4020 u76 76)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1292 u58 58),Z2201,Z3570⟩,⟨Z580,(R u32 Z1485 32),(R u57 (R u50 Z2493 50) 57),Z3823⟩,⟨(R u65 Z828 65),Z1777,(R u120 Z2793 120),Z3946⟩,⟨(R Z1051 u69 69),(R u7 Z1971 7),Z3318,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1063 6),(R u71 Z1991 71),Z3328⟩,⟨(R u71 Z313 71),Z1301,(R Z2221 u123 123),Z3579⟩,⟨(R Z606 u5 5),(R u32 Z1493 32),(R u121 Z2525 121),Z3837⟩,⟨Z840,Z1789,(R u63 Z2820 63),Z3955⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4104,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1113 7),(R u120 Z2049 120),Z3386⟩,⟨(R u65 Z396 65),(R u27 Z1378 27),Z2304,Z3644⟩,⟨(R u6 Z641 6),(R Z1533 u96 96),Z2633,Z3876⟩,⟨(R u27 Z907 27),Z1840,(R u120 Z2894 120),(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4134,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1158,(R u121 Z2102 121),Z3439⟩,⟨Z440,Z1416,(R Z2376 u112 112),Z3715⟩,⟨(R u7 Z691 7),(R u65 Z1675 65),(R Z2721 u61 61),Z3906⟩,⟨Z982,Z1884,Z3052,Z4003⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1234 57),(R Z2164 u122 122),Z3524⟩,⟨(R u27 Z493 27),Z1468,(R (R Z2429 u112 112) u127 127),Z3764⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1744 u114 114),Z2753,Z3930⟩,⟨Z1022,(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R u71 Z1999 71),Z3337⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1317 u122 122),Z2257,Z3594⟩,⟨Z613,Z1499,(R u121 Z2532 121),Z3854⟩,⟨Z856,Z1798,(R Z2829 u56 56),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4111,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1126 7),(R u57 Z2070 57),Z3412⟩,⟨(R u65 Z405 65),(R u32 (R u27 Z1382 27) 32),(R Z2323 u125 125),Z3665⟩,⟨(R u70 Z664 70),(R u32 Z1599 32),(R (R Z2644 u116 116) u123 123),Z3881⟩,⟨Z928,(R Z1849 u116 116),(R u120 (R Z2907 u116 116) 120),Z3983⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4153,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1186 u56 56),(R u121 Z2109 121),Z3446⟩,⟨Z453,Z1428,(R Z2381 u112 112),Z3722⟩,⟨(R u7 Z704 7),(R u65 Z1684 65),Z2729,Z3912⟩,⟨Z994,Z1895,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4009⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1252 121),(R Z2169 u122 122),Z3547⟩,⟨(R (R Z524 u76 76) u91 91),(R Z1478 u125 125),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3780⟩,⟨(R u1 Z798 1),Z1757,(R u50 Z2770 50),Z3936⟩,⟨Z1032,(R u70 Z1950 70),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),(R u71 Z2004 71),Z3372⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1321 u122 122),(R (R Z2274 u76 76) u112 112),Z3602⟩,⟨Z622,Z1513,(R u52 (R u50 Z2554 50) 52),Z3861⟩,⟨Z873,Z1826,(R u120 Z2838 120),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R u57 Z2078 57),Z3420⟩,⟨Z417,(R u32 Z1386 32),(R Z2328 u125 125),Z3691⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u52 (R u50 Z2650 50) 52),Z3885⟩,⟨(R Z950 u91 91),Z1854,(R u57 Z2926 57),Z3991⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4160,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1216,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3489⟩,⟨(R Z468 u76 76),(R (R Z1452 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3737⟩,⟨(R u71 Z729 71),Z1698,Z2739,Z3918⟩,⟨(R Z1001 u116 116),(R u6 Z1909 6),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z4015 u76 76)⟩⟩,⟨⟨(R u71 Z301 71),Z1269,(R (R Z2193 u44 44) u59 59),Z3564⟩,⟨(R Z551 u44 44),(R u32 Z1482 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3805⟩,⟨(R u65 Z821 65),Z1769,(R u120 Z2783 120),(R Z3943 u76 76)⟩,⟨Z1041,(R u7 Z1965 7),(R u120 Z3301 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4087,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R u48 Z2022 48),Z3380⟩,⟨(R u1 Z376 1),(R (R (R u27 Z1347 27) u31 31) u59 59),(R (R Z2299 u46 46) u61 61),Z3616⟩,⟨(R Z631 u69 69),Z1525,Z2594,Z3868⟩,⟨(R Z896 u114 114),Z1832,(R Z2858 u127 127),Z3973⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,(R u71 Z1152 71),(R u121 Z2093 121),Z3432⟩,⟨Z431,Z1390,Z2363,Z3708⟩,⟨(R u70 Z679 70),(R u1 Z1653 1),(R u52 (R u50 Z2663 50) 52),Z3901⟩,⟨Z957,(R Z1874 u5 5),(R u121 Z2942 121),Z3995⟩⟩,⟨⟨(R u70 Z276 70),(R u57 Z1226 57),Z2147,Z3517⟩,⟨(R u27 Z477 27),Z1459,(R u63 Z2399 63),Z3759⟩,⟨Z739,Z1721,(R Z2748 u125 125),Z3922⟩,⟨Z1006,(R u6 Z1924 6),Z3198,(R Z4021 u76 76)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1293 u58 58),Z2214,Z3572⟩,⟨Z590,Z1486,(R u57 (R u50 Z2496 50) 57),Z3824⟩,⟨(R u65 Z830 65),Z1778,(R u120 Z2794 120),Z3947⟩,⟨(R Z1053 u69 69),(R u7 Z1973 7),Z3319,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),(R u71 Z1993 71),Z3331⟩,⟨(R u71 (R Z314 u69 69) 71),Z1307,(R Z2222 u123 123),Z3589⟩,⟨Z609,(R u32 Z1494 32),(R u121 Z2528 121),Z3839⟩,⟨Z845,Z1794,(R u63 Z2821 63),Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4107,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R Z2059 u112 112),Z3388⟩,⟨(R u65 Z399 65),(R u27 Z1379 27),Z2306,Z3651⟩,⟨(R u6 Z644 6),(R (R (R Z1582 u91 91) u96 96) u127 127),Z2639,Z3878⟩,⟨(R u27 Z913 27),Z1843,(R u120 Z2895 120),(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4135,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R u121 Z2104 121),Z3441⟩,⟨Z442,(R (R (R Z1422 u76 76) u91 91) u96 96),(R Z2377 u112 112),Z3716⟩,⟨(R u7 Z695 7),(R u65 Z1676 65),(R Z2722 u61 61),Z3907⟩,⟨Z985,Z1886,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1235 57),(R Z2166 u122 122),Z3536⟩,⟨Z496,Z1471,(R (R Z2431 u112 112) u127 127),Z3775⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z1746,(R u50 Z2758 50),Z3933⟩,⟨(R Z1025 u5 5),(R u70 Z1944 70),(R (R Z3207 u122 122) u125 125),(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),(R u71 Z2000 71),Z3339⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1318 u122 122),Z2263,Z3595⟩,⟨Z616,Z1500,(R Z2537 u114 114),Z3858⟩,⟨(R u50 Z860 50),Z1799,(R u120 Z2833 120),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),(R u57 Z2072 57),Z3415⟩,⟨(R u65 Z408 65),(R u27 Z1383 27),(R Z2325 u125 125),Z3670⟩,⟨(R u70 Z667 70),(R u32 (R Z1608 u31 31) 32),(R (R Z2645 u116 116) u123 123),Z3882⟩,⟨Z931,(R Z1850 u116 116),(R u120 (R Z2908 u116 116) 120),Z3984⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4155,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u120 Z1196 120),Z2112,Z3452⟩,⟨Z454,(R Z1449 u31 31),Z2382,Z3724⟩,⟨(R u71 Z723 71),(R u65 Z1685 65),Z2730,Z3915⟩,⟨Z998,(R Z1900 u69 69),(R (R Z3101 u122 122) u123 123),Z4010⟩⟩,⟨⟨(R u7 Z296 7),(R u121 Z1260 121),Z2170,Z3548⟩,⟨(R (R Z525 u76 76) u91 91),(R Z1479 u125 125),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3787⟩,⟨(R u1 Z804 1),Z1760,(R u50 Z2771 50),Z3940⟩,⟨Z1034,(R u70 Z1951 70),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4081,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z2005,Z3373⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R (R u27 Z1344 27) u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3613⟩,⟨Z625,Z1514,(R u52 (R u50 Z2557 50) 52),Z3863⟩,⟨Z876,Z1827,(R u120 Z2839 120),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),(R u57 Z2080 57),Z3424⟩,⟨Z421,(R u32 Z1387 32),Z2360,Z3692⟩,⟨(R u70 Z674 70),(R (R u32 (R Z1612 u31 31) 32) u64 64),(R u52 (R u50 Z2651 50) 52),Z3886⟩,⟨Z951,Z1860,(R u57 Z2927 57),Z3992⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4165,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2141 u44 44) u58 58),Z3500⟩,⟨(R Z469 u76 76),(R (R Z1454 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3739⟩,⟨(R u71 Z730 71),(R u50 Z1701 50),Z2742,Z3919⟩,⟨(R Z1002 u116 116),(R u6 Z1915 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4016 u76 76)⟩⟩,⟨⟨(R u71 Z302 71),Z1275,(R (R Z2195 u44 44) u59 59),Z3566⟩,⟨(R Z552 u44 44),(R u32 Z1483 32),Z2488,Z3806⟩,⟨(R u65 Z824 65),Z1774,Z2787,(R Z3944 u76 76)⟩,⟨Z1045,(R u7 Z1967 7),(R (R (R Z3313 u96 96) u112 112) u127 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4088,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R Z2034 u56 56),Z3382⟩,⟨(R u1 Z379 1),(R (R (R u27 Z1348 27) u31 31) u59 59),(R (R Z2300 u46 46) u61 61),Z3617⟩,⟨Z633,Z1526,(R u52 Z2600 52),Z3873⟩,⟨(R Z897 u114 114),Z1834,(R u120 Z2887 120),Z3974⟩⟩,⟨⟨⟨Z161,Z4127,Z161,Z161⟩,(R u71 Z1153 71),(R u121 Z2096 121),Z3433⟩,⟨Z433,Z1391,Z2365,Z3710⟩,⟨Z682,(R u1 Z1656 1),Z2700,Z3902⟩,⟨Z972,(R Z1875 u5 5),(R u121 Z2943 121),Z3996⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u27 Z1229 27) 57),Z2154,Z3519⟩,⟨(R u27 Z480 27),Z1460,(R u63 Z2401 63),Z3760⟩,⟨(R u48 Z746 48),Z1724,(R Z2750 u125 125),Z3927⟩,⟨Z1013,(R u70 Z1935 70),Z3199,(R Z4022 u76 76)⟩⟩,⟨⟨(R u71 Z310 71),(R Z1294 u58 58),(R Z2217 u123 123),Z3574⟩,⟨Z599,Z1487,(R u57 (R u50 Z2497 50) 57),Z3830⟩,⟨(R u65 Z832 65),Z1780,(R Z2804 u114 114),Z3948⟩,⟨(R Z1055 u69 69),(R u7 Z1977 7),Z3320,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4057,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1071 6),(R u71 Z1994 71),Z3333⟩,⟨Z315,Z1309,Z2251,Z3591⟩,⟨Z610,(R u32 Z1496 32),(R u121 Z2529 121),Z3840⟩,⟨Z847,Z1795,(R u63 Z2823 63),Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4108,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2064,Z3390⟩,⟨(R u65 Z402 65),(R u32 (R u27 Z1380 27) 32),Z2307,Z3661⟩,⟨(R u6 Z650 6),(R (R (R Z1583 u91 91) u96 96) u127 127),(R (R Z2641 u116 116) u123 123),Z3879⟩,⟨(R u27 Z916 27),(R Z1846 u116 116),(R u120 Z2899 120),Z3981⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4137,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1168 32),(R u121 Z2106 121),Z3443⟩,⟨Z443,(R (R (R Z1424 u76 76) u91 91) u96 96),(R Z2378 u112 112),Z3718⟩,⟨(R u7 Z697 7),(R u65 Z1679 65),(R Z2725 u61 61),Z3908⟩,⟨Z988,Z1890,Z3097,Z4005⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1249 121),(R Z2167 u122 122),Z3545⟩,⟨Z513,(R Z1476 u125 125),(R (R Z2432 u112 112) u127 127),Z3776⟩,⟨Z792,Z1748,(R u50 Z2759 50),Z3934⟩,⟨(R Z1027 u5 5),(R u70 Z1946 70),(R (R Z3209 u122 122) u125 125),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),(R u71 Z2002 71),Z3341⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1319 u122 122),(R (R Z2271 u76 76) u112 112),Z3596⟩,⟨Z618,Z1506,(R u50 Z2547 50),Z3859⟩,⟨(R u50 Z863 50),Z1800,(R u120 Z2835 120),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1132 u31 31),(R u57 Z2074 57),Z3417⟩,⟨(R u65 Z409 65),(R u27 Z1384 27),(R Z2326 u125 125),Z3689⟩,⟨(R u70 Z668 70),(R (R u32 (R Z1609 u31 31) 32) u64 64),(R Z2646 u123 123),Z3883⟩,⟨Z937,(R Z1851 u116 116),(R u120 (R Z2910 u116 116) 120),Z3987⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4156,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u120 Z1202 120),Z2117,Z3481⟩,⟨Z457,(R (R Z1450 u31 31) u61 61),(R u48 Z2383 48),Z3733⟩,⟨(R u71 Z726 71),Z1687,Z2736,Z3916⟩,⟨(R Z999 u116 116),(R Z1901 u69 69),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4011⟩⟩,⟨⟨(R u7 Z297 7),(R u121 Z1261 121),Z2183,Z3550⟩,⟨Z528,(R Z1480 u125 125),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3801⟩,⟨(R u1 Z811 1),Z1763,(R u120 Z2781 120),Z3941⟩,⟨Z1037,Z1952,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),Z2011,Z3375⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R (R u27 Z1345 27) u31 31) u59 59),Z2276,Z3614⟩,⟨(R Z627 u69 69),Z1516,(R u50 Z2560 50),Z3864⟩,⟨Z882,Z1829,Z2844,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4121,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R u57 Z2081 57),Z3425⟩,⟨Z424,(R u32 Z1388 32),Z2361,Z3696⟩,⟨(R u70 Z676 70),(R (R u32 Z1613 32) u64 64),(R u52 (R u50 Z2661 50) 52),Z3896⟩,⟨Z952,Z1866,(R u57 Z2928 57),Z3993⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1223 57),(R (R Z2142 u46 46) u58 58),Z3505⟩,⟨(R Z473 u76 76),Z1456,(R u63 (R u48 Z2392 48) 63),Z3756⟩,⟨(R u71 Z732 71),(R u50 Z1707 50),Z2745,Z3920⟩,⟨(R Z1003 u116 116),(R u6 Z1918 6),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z4018 u76 76)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1291 u58 58),Z2198,Z3569⟩,⟨(R Z553 u44 44),(R u32 Z1484 32),(R u57 (R u50 Z2490 50) 57),Z3809⟩,⟨(R u65 Z826 65),Z1775,Z2788,Z3945⟩,⟨Z1048,(R u7 Z1968 7),Z3317,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4102,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1105,(R u120 Z2040 120),Z3384⟩,⟨(R u1 Z383 1),Z1375,(R (R Z2301 u46 46) u61 61),Z3619⟩,⟨(R u6 Z635 6),(R Z1528 u96 96),(R Z2620 u59 59),Z3874⟩,⟨Z898,Z1836,(R u120 Z2889 120),Z3975⟩⟩,⟨⟨⟨Z164,Z4129,Z164,Z164⟩,(R u71 Z1155 71),(R u121 Z2098 121),Z3434⟩,⟨Z434,(R u32 Z1392 32),Z2372,Z3712⟩,⟨Z686,(R u65 Z1670 65),Z2703,(R Z3903 u76 76)⟩,⟨Z978,Z1880,(R u121 Z2944 121),Z3997⟩⟩,⟨⟨(R u70 Z278 70),(R u57 (R u27 Z1231 27) 57),Z2156,Z3521⟩,⟨(R u27 Z484 27),Z1465,Z2419,Z3762⟩,⟨(R u48 (R u32 Z749 32) 48),Z1730,(R Z2751 u125 125),Z3928⟩,⟨Z1017,(R u70 Z1938 70),Z3200,(R Z4023 u76 76)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1295 u58 58),(R Z2219 u123 123),Z3575⟩,⟨(R Z601 u5 5),Z1488,(R u57 Z2499 57),Z3833⟩,⟨(R u65 Z835 65),Z1784,Z2806,Z3951⟩,⟨Z1057,(R u7 Z1978 7),Z3321,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
