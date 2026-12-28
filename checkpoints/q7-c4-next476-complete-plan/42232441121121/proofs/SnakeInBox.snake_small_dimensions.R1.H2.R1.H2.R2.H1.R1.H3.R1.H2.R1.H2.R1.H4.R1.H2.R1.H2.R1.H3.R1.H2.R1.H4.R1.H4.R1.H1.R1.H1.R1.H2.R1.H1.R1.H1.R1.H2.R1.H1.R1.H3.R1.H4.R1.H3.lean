import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2472821 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 15704997994) (lf 548899) (lf 548899)) (lf 11216124826914660876304) (lf 1761481) (lf 3211535)) (node (lf 1450129) (lf 1548349) (lf 14967070927) (lf 3539285)) (node (lf 981871590655615122) (lf 8486466157489772093574) (lf 131407546245347) (lf 11275378728)) (node (lf 127005338427555) (lf 14966972619) (lf 1657386792661942320) (lf 14362001425))) (node (node (node (lf 565253) (lf 131955623329876) (lf 565253) (lf 565253)) (lf 12282388627) (lf 12765570287955625001034) (lf 3227941)) (node (lf 15944596496403) (lf 1135011022429847708) (lf 876643) (lf 3424613)) (node (lf 10671579287) (lf 12175256455500821782594) (lf 7315742797) (lf 15704342533)) (node (lf 128104447402149) (lf 16174948553) (lf 811059) (lf 12215058456))) (node (node (node (lf 6198790635083801870468) (lf 16644882534) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 846777897163571364) (lf 68725718605909) (lf 3391797)) (node (lf 7822122132367603810436) (lf 8338874188302428700867) (lf 1603340847549022244) (lf 3441009)) (node (lf 12013854883) (lf 7315497035) (lf 139104396091565) (lf 1523719)) (node (lf 129204361715875) (lf 14698602707) (lf 139104127525053) (lf 119858042454056))) (node (node (lf 1433745) (lf 136901614297241) (lf 139103053766813) (lf 3424585)) (node (lf 1261025489527685140) (lf 47833655337027) (lf 132506789404841) (lf 3473789)) (node (lf 6641602578041397330052) (lf 8707854109071898132676) (lf 132507192090855) (lf 16912449543)) (node (lf 12685025453) (lf 14295802005) (lf 3350935) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (lf 797232803100295312) (lf 16711868569) (lf 3326223)) (node (lf 3422724115) (lf 8389107757) (lf 122610245099727) (lf 3473751)) (node (lf 6241361941) (lf 1477224663142154308) (lf 131407411765419) (lf 1491077)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 132507192074449) (lf 15435874321))) (node (node (node (lf 1613957) (lf 126458199326806) (lf 1613957) (lf 1613957)) (lf 33538661834789) (lf 122610379350171) (lf 3309863)) (node (lf 29139004497941) (lf 175925887369248) (lf 6913024067) (lf 3408231)) (node (lf 2214830105) (lf 129206509478091) (lf 8389533805) (lf 2031621)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 1859763) (lf 117657945423896))) (node (node (node (lf 630801) (lf 138554169589866) (lf 630801) (lf 630801)) (lf 846777897163456660) (lf 68725718556749) (lf 3522869)) (node (lf 1252013892092182534) (lf 5167947843) (lf 1612349146651181094) (lf 3391859)) (node (lf 1351717) (lf 6241755205) (lf 1135037413930401964) (lf 14227767303)) (node (lf 1053937981860438178) (lf 14698569875) (lf 139104060407996) (lf 16644374568))) (node (node (lf 1695879) (lf 136901614182553) (lf 16980353229) (lf 3195211)) (node (lf 1269787) (lf 56630687899719) (lf 136905372803273) (lf 3383707)) (node (lf 810742502202318980) (lf 6376005711) (lf 132507192058031) (lf 11274616849)) (node (lf 15906349229) (lf 52232641470535) (lf 3514795) (lf 14362787926)))) (node (node (node (node (lf 1335443) (lf 128656283091016) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 16711852233) (lf 3408153)) (node (lf 10403094675) (lf 103916399665325) (lf 2105567) (lf 3490139)) (node (lf 10537361557) (lf 128107132035269) (lf 1071986469458493610) (lf 13422862408)) (node (lf 26940786663461) (lf 62127843418185) (lf 132506789224625) (lf 16107044881))) (node (node (node (lf 319495) (lf 138552827412566) (lf 319495) (lf 319495)) (lf 1387141674136125460) (lf 120410684874907) (lf 3457321)) (node (lf 83417800140907063963435012) (lf 13356277955) (lf 15504007331) (lf 3359083)) (node (lf 3422855203) (lf 120410416439491) (lf 8389501005) (lf 1187847)) (node (lf 8560118009301034107016) (lf 5839151171) (lf 17249018041) (lf 131951596797976))) (node (node (lf 1679505) (lf 828762948696850582) (lf 14832853205) (lf 3473729)) (node (lf 118209782145171) (lf 5704851525) (lf 131407143297191) (lf 3252619)) (node (lf 29140078370853) (lf 13758980293) (lf 7584211051) (lf 15435874311)) (node (lf 4094042157) (lf 46734814781461) (lf 17249050873) (lf 109963242962996))) (node (node (lf 927837191354318982) (lf 103916399648923) (lf 9298154428528259072156) (lf 3211601)) (node (lf 120407194837147) (lf 98531217785703672605851654) (lf 1117024664621465800) (lf 3506559)) (node (lf 1324114368157466630) (lf 7449731147) (lf 1080995317913796782) (lf 1490961)) (node (lf 16040468655) (lf 1540278906820018198) (lf 3293449) (lf 16107618416)))) (node (node (node (node (lf 1089541) (lf 117661971955796) (lf 1089541) (lf 1089541)) (lf 12148170915) (lf 2039961) (lf 3162395)) (node (lf 12013756563) (lf 139100906021021) (lf 1712289) (lf 3342687)) (node (lf 12684861589) (lf 1663051) (lf 7584194667) (lf 14362386518)) (node (lf 10920688686960707141640) (lf 16174948559) (lf 9445818464107209818288) (lf 16912449553))) (node (node (node (lf 1368199) (lf 16644784218) (lf 1368199) (lf 1368199)) (lf 103915996995733) (lf 990912328639266970) (lf 3309867)) (node (lf 99516339658901) (lf 14161600707) (lf 6644342821) (lf 3285391)) (node (lf 11208532131) (lf 981897982156300482) (lf 132507057873069) (lf 11275395112)) (node (lf 102815948431523) (lf 14430150867) (lf 208915598770268) (lf 12215189544))) (node (node (lf 918828892453732484) (lf 101717107974297) (lf 121510733455565) (lf 3211591)) (node (lf 1253401) (lf 954873085387358340) (lf 1071984270166769830) (lf 3375485)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 61030076833871) (lf 16107044871)) (node (lf 11611234469) (lf 1531270608053633044) (lf 3187075) (lf 126455917625396))) (node (node (lf 401425) (lf 103366643826842) (lf 6376087631) (lf 3391829)) (node (lf 120407194820755) (lf 127008023044291) (lf 1925227) (lf 1089553)) (node (lf 100617059377319) (lf 14027448523) (lf 1974385) (lf 13422362641)) (node (lf 1071953480082866342) (lf 999917328870719638) (lf 3260685) (lf 14228602964))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107651184) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849709) (lf 2040023) (lf 3244303)) (node (lf 1712273) (lf 4094074925) (lf 14967070879) (lf 3359063)) (node (lf 1286173) (lf 8486466157489704943750) (lf 131407546245323) (lf 12080021509)) (node (lf 127005875298467) (lf 16040714443) (lf 1657386792527724592) (lf 14362484822))) (node (node (node (lf 1122437) (lf 16644735060) (lf 1122437) (lf 1122437)) (lf 12550824099) (lf 12765570287955625000986) (lf 3309861)) (node (lf 29138736029715) (lf 1135011022027194524) (lf 811075) (lf 3457381)) (node (lf 14966579355) (lf 12175328513094859710530) (lf 7315742765) (lf 15704563818)) (node (lf 101716705222823) (lf 8855378520966094717072) (lf 679987) (lf 12483493912))) (node (node (node (lf 7379382255801213173892) (lf 138553901154406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 846777897163571348) (lf 51133398294557) (lf 3424565)) (node (lf 7822230220957885309060) (lf 1613893) (lf 195720318058532) (lf 3457393)) (node (lf 15235080355) (lf 5436448837) (lf 1135039063399416012) (lf 1523847)) (node (lf 129205167055019) (lf 14430134467) (lf 140754468831452) (lf 126455112319016))) (node (node (lf 1695889) (lf 101716973658265) (lf 14832804045) (lf 3457353)) (node (lf 1261021641035644936) (lf 56629748359235) (lf 136904835915977) (lf 3506557)) (node (lf 774711505958748292) (lf 1695823) (lf 132507192090831) (lf 16912539772)) (node (lf 15906250925) (lf 121510330671253) (lf 3416479) (lf 1523894)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 1080961229026328720) (lf 1745097) (lf 3277077)) (node (lf 1812127763) (lf 8389107741) (lf 122610245099679) (lf 3490135)) (node (lf 6241624093) (lf 1477220814650114056) (lf 129207851638955) (lf 1523717)) (node (lf 8486322021408760414342) (lf 8781650092566125297862) (lf 132507192074417) (lf 15436226662))) (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 33538661834773) (lf 121510733439131) (lf 3375401)) (node (lf 46731190542357) (lf 4765294659) (lf 6913024035) (lf 3424615)) (node (lf 10805813401) (lf 120410282221763) (lf 7584194637) (lf 2031749)) (node (lf 8560081976655523119240) (lf 5704933443) (lf 1728691) (lf 119856968712216))) (node (node (node (lf 9887797121271134814212) (lf 16644964464) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101717107859607) (lf 68725718556701) (lf 3350935)) (node (lf 100615582834835) (lf 5704818755) (lf 1612345298024710182) (lf 3424627)) (node (lf 29139809902627) (lf 7315497029) (lf 1135039063399170220) (lf 14228185172)) (node (lf 1417261) (lf 8043744303020015894674) (lf 909407) (lf 138549740404776))) (node (node (lf 1433759) (lf 833265998702641304) (lf 16980353181) (lf 3244363)) (node (lf 50029725442067) (lf 56630687883331) (lf 136905372803241) (lf 3408255)) (node (lf 1368103) (lf 7449747535) (lf 131407411994831) (lf 11275477032)) (node (lf 8707709976289488486564) (lf 52232641372183) (lf 3547567) (lf 14631223386)))) (node (node (node (node (lf 1597587) (lf 131954818023496) (lf 1597587) (lf 1597587)) (lf 1378130076700524562) (lf 16711852185) (lf 3424537)) (node (lf 14161191059) (lf 103916399665309) (lf 1810641) (lf 3277149)) (node (lf 12684861595) (lf 15638012101) (lf 1062978719843958954) (lf 14227767301)) (node (lf 22542605918217) (lf 12396576851988690042896) (lf 9445818464107210014928) (lf 16107315312))) (node (node (node (lf 581639) (lf 126458467762266) (lf 581639) (lf 581639)) (lf 1387137825643986964) (lf 999920078253867210) (lf 3506473)) (node (lf 83418980732527781374738436) (lf 13624713411) (lf 15772442819) (lf 3391851)) (node (lf 2886000675) (lf 129206509461699) (lf 8389500973) (lf 1105937)) (node (lf 1400875) (lf 5839151123) (lf 16712016057) (lf 16644243480))) (node (node (lf 1417373) (lf 101167352037526) (lf 14832853197) (lf 3547567)) (node (lf 118209782210711) (lf 5704884293) (lf 1071984270166999238) (lf 3449251)) (node (lf 3020234789) (lf 14832738507) (lf 7584211047) (lf 15436144742)) (node (lf 4094009381) (lf 51132995510293) (lf 17249050865) (lf 116560312827956))) (node (node (lf 1187857) (lf 103916399583387) (lf 1826911) (lf 3244369)) (node (lf 102814874558611) (lf 127007083520195) (lf 1117024664621465768) (lf 1105925)) (node (lf 96218610196643) (lf 6375989319) (lf 1080995317913600174) (lf 1491089)) (node (lf 11745452199) (lf 1540282755446259734) (lf 3178765) (lf 2031798)))) (node (node (node (node (lf 73733) (lf 119860995244116) (lf 73733) (lf 73733)) (lf 12148170899) (lf 16711753881) (lf 3195163)) (node (lf 14161240211) (lf 139100905971885) (lf 1153043565163184288) (lf 3514795)) (node (lf 14832345237) (lf 58829979623499) (lf 68727060930667) (lf 14630469637)) (node (lf 1333088032240467976) (lf 14027432137) (lf 9445818464106941382832) (lf 16912621692))) (node (node (node (lf 1630343) (lf 138553095848026) (lf 1630343) (lf 1630343)) (lf 103916265447589) (lf 999919527894007962) (lf 3309873)) (node (lf 117110136316053) (lf 15235342531) (lf 195720318304324) (lf 3342703)) (node (lf 11476967587) (lf 1053955576194228418) (lf 139104127639757) (lf 12080021511)) (node (lf 129204227498147) (lf 14698586323) (lf 208915598770236) (lf 12483625000))) (node (node (lf 647185) (lf 136901614297269) (lf 139103053766869) (lf 3227975)) (node (lf 13745439023113) (lf 954875284410613892) (lf 1071983720075411622) (lf 3391869)) (node (lf 95119098552483) (lf 14832738501) (lf 7449960527) (lf 16107233392)) (node (lf 12684992683) (lf 12544200348022960848916) (lf 3195139) (lf 128654940913716))) (node (node (lf 663569) (lf 103366643761306) (lf 6376054863) (lf 3424597)) (node (lf 120409073901723) (lf 127008023109831) (lf 13355938164705535475786) (lf 1187973)) (node (lf 127005338443943) (lf 14027448519) (lf 1657386792662171728) (lf 13422960712)) (node (lf 1450033) (lf 1761493) (lf 3293453) (lf 14362820694))))) (node (node (node (node (node (lf 1204357) (lf 2031802) (lf 1204357) (lf 1204357)) (lf 132503030849705) (lf 1761433) (lf 3260687)) (node (lf 1204243) (lf 4094074909) (lf 14967038159) (lf 3408215)) (node (lf 1946378261) (lf 1646665) (lf 131407546245291) (lf 12080685108)) (node (lf 127005875364007) (lf 14966972615) (lf 141303419363565) (lf 14630469649))) (node (node (node (lf 1220741) (lf 138552693194836) (lf 1220741) (lf 1220741)) (lf 12550824083) (lf 12765561280206010400794) (lf 3211559)) (node (lf 46730922074131) (lf 499761) (lf 811043) (lf 3506533)) (node (lf 14966579351) (lf 12175328519692063703115) (lf 68726792478797) (lf 16107044869)) (node (lf 128105521160359) (lf 1728595) (lf 203416228479026) (lf 109961363914776))) (node (node (node (lf 237585) (lf 131957099724906) (lf 237585) (lf 237585)) (lf 828761849185206420) (lf 68725718605901) (lf 3473717)) (node (lf 1237015) (lf 46734143692867) (lf 1892455) (lf 3482023)) (node (lf 15235113123) (lf 6241787981) (lf 1135039063399415980) (lf 13422362631)) (node (lf 129205167022243) (lf 14430134419) (lf 140754468831420) (lf 128654135607336))) (node (node (lf 1302663) (lf 136901614280873) (lf 16980353237) (lf 3490121)) (node (lf 1261025489527668744) (lf 47834058006599) (lf 136904835915945) (lf 3539325)) (node (lf 810740302977712260) (lf 5436465227) (lf 132507192090799) (lf 10200743953)) (node (lf 12684992677) (lf 990909030104334484) (lf 3449251) (lf 13423263816)))) (node (node (node (node (lf 1335431) (lf 119860189937736) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 2040021) (lf 3277079)) (node (lf 3422773267) (lf 68723570810925) (lf 1004422578034032798) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 1477224663142154248) (lf 1071986469458690250) (lf 1523845)) (node (lf 8486322024707295297670) (lf 1712209) (lf 141303419347177) (lf 15704342545))) (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 29140480991253) (lf 122610245066907) (lf 3408169)) (node (lf 46732801155093) (lf 5033730115) (lf 15772475619) (lf 3457383)) (node (lf 725166411895472272) (lf 129206375243971) (lf 7584194605) (lf 16912449541)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 15168323762) (lf 126454038577176))) (node (node (node (lf 1286289) (lf 138554572243056) (lf 1286289) (lf 1286289)) (lf 101167352135846) (lf 12839352759550854397980) (lf 3408193)) (node (lf 100615985504407) (lf 46734412161093) (lf 1612349146650951718) (lf 3473779)) (node (lf 2751766563) (lf 7315628109) (lf 1957999) (lf 14362001415)) (node (lf 3288703019) (lf 1744981) (lf 25636487262) (lf 12215287860))) (node (node (lf 1695903) (lf 1116994424494424216) (lf 139103053717709) (lf 3342667)) (node (lf 155033018785810) (lf 56630687948871) (lf 132506789159081) (lf 3441023)) (node (lf 56627600613411) (lf 5302214727) (lf 131407411994799) (lf 12080021521)) (node (lf 11879702699) (lf 1540282755446358086) (lf 3383707) (lf 15436529766)))) (node (node (node (node (lf 1597603) (lf 16644636744) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 2040009) (lf 3490073)) (node (lf 10403111059) (lf 139100906021045) (lf 2105565) (lf 3342685)) (node (lf 14832345243) (lf 15638077641) (lf 1071985919098699946) (lf 14228168788)) (node (lf 10920688686960707141640) (lf 12396716465226540220432) (lf 9445818464107210014896) (lf 2031633))) (node (node (node (lf 1122439) (lf 128657491050586) (lf 1122439) (lf 1122439)) (lf 1387141674136010772) (lf 999920078253867162) (lf 3195179)) (node (lf 99516071190675) (lf 15235326147) (lf 15772442787) (lf 3441003)) (node (lf 3422871587) (lf 129207314800843) (lf 139104396091627) (lf 1187975)) (node (lf 163830185680930) (lf 6107586627) (lf 140754200363192) (lf 138548666662936))) (node (node (lf 1679517) (lf 100617260679318) (lf 16980353243) (lf 3391811)) (node (lf 7895918115861830975622) (lf 97926090784102505085681668) (lf 1071984270166999206) (lf 3187075)) (node (lf 3557105701) (lf 15906480331) (lf 7584211023) (lf 15704342535)) (node (lf 7315234853) (lf 1531274456545771588) (lf 17249018097) (lf 117659824472116))) (node (node (lf 139273) (lf 102816351084699) (lf 52232909938767) (lf 3342673)) (node (lf 120409073885339) (lf 127007486189767) (lf 1117020816129196200) (lf 1089543)) (node (lf 100616656707747) (lf 7449731143) (lf 1080995317645164718) (lf 1523729)) (node (lf 16040452267) (lf 12617996332616565440534) (lf 3195149) (lf 16912924796)))) (node (node (node (node (lf 172037) (lf 126458065109076) (lf 172037) (lf 172037)) (lf 12550856883) (lf 1117010369560772760) (lf 3490077)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 1859683) (lf 3375461)) (node (lf 14832607389) (lf 58829979639883) (lf 62129722712109) (lf 15435874309)) (node (lf 1333091880732508168) (lf 132505178579145) (lf 9445818463007429755056) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 128658296356966) (lf 40134926082057) (lf 40134926082057)) (lf 103916265447573) (lf 1810525) (lf 3227955)) (node (lf 117110136348821) (lf 14161633475) (lf 195720318304292) (lf 3375473)) (node (lf 15235063971) (lf 5167996997) (lf 139104127639725) (lf 12080701492)) (node (lf 129205167038635) (lf 14295916739) (lf 208915598639164) (lf 109962437656616))) (node (node (lf 148439304372230) (lf 101717107875993) (lf 121510733455517) (lf 3375433)) (node (lf 18143619768329) (lf 954875284611965060) (lf 136905372803303) (lf 3416479)) (node (lf 99517145063587) (lf 15906480325) (lf 7449927759) (lf 2031623)) (node (lf 15906218155) (lf 1531274456545656852) (lf 3219847) (lf 131953475846196))) (node (node (lf 1187977) (lf 846779546229620890) (lf 1576312102422495310) (lf 3473749)) (node (lf 120409073868947) (lf 7896134315035445444742) (lf 13355938164705535475754) (lf 10201636888)) (node (lf 127005875314855) (lf 16040730831) (lf 1657386792662171696) (lf 14227767313)) (node (lf 7583703085) (lf 16711868629) (lf 3326221) (lf 14631256154))))) (node (node (node (node (node (lf 1335429) (lf 16912957564) (lf 1335429) (lf 1335429)) (lf 132503030833321) (lf 16711868617) (lf 3293455)) (node (lf 1812111379) (lf 8389107765) (lf 14967038111) (lf 3424599)) (node (lf 6241361947) (lf 44535120453701) (lf 130307900137643) (lf 1490949)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 132507192107217) (lf 14630920282))) (node (node (node (lf 1351813) (lf 119861129461846) (lf 1351813) (lf 1351813)) (lf 1482805) (lf 12765570287405265141786) (lf 3227943)) (node (lf 46732801122323) (lf 401441) (lf 7181492323) (lf 3359079)) (node (lf 999887088878043286) (lf 120410416455883) (lf 68726792478765) (lf 16107217008)) (node (lf 128105521160357) (lf 5839167571) (lf 1859795) (lf 116558433779736))) (node (node (node (lf 368657) (lf 16644915306) (lf 368657) (lf 368657)) (lf 846776247694688404) (lf 68725718605853) (lf 3506485)) (node (lf 47830433718291) (lf 4899512387) (lf 1612349146651181126) (lf 3359091)) (node (lf 8338730055520019054755) (lf 7315529805) (lf 1080994218401956012) (lf 13422878792)) (node (lf 837765199746654370) (lf 14698569923) (lf 140754468700348) (lf 131952670539816))) (node (node (lf 1433735) (lf 136901614280857) (lf 14832803997) (lf 3162443)) (node (lf 12416393365) (lf 56630151028807) (lf 128108608430249) (lf 3359103)) (node (lf 810742502000967812) (lf 5436465223) (lf 132507192058063) (lf 10201735192)) (node (lf 15906218149) (lf 1761367) (lf 3482023) (lf 14228570196)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 3557187619) (lf 1745049) (lf 3375385)) (node (lf 10134659219) (lf 68723570810909) (lf 1827025) (lf 3391835)) (node (lf 10805813403) (lf 1477224663142137864) (lf 1071986469458690218) (lf 13422362629)) (node (lf 1384489) (lf 62127843434569) (lf 132507057856721) (lf 15704662122))) (node (node (node (lf 188423) (lf 16644751446) (lf 188423) (lf 188423)) (lf 1387141674136125476) (lf 122610245001371) (lf 3424553)) (node (lf 46732801187861) (lf 97322144410151951708749891) (lf 15504007363) (lf 3506535)) (node (lf 2617548835) (lf 129207314784459) (lf 68727060930637) (lf 16912523388)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 17249018089) (lf 128653061865496))) (node (node (node (lf 1417361) (lf 16913465468) (lf 1417361) (lf 1417361)) (lf 101167352135830) (lf 12839492372788972978204) (lf 3440961)) (node (lf 118209782161559) (lf 5167980613) (lf 128108608643239) (lf 3506547)) (node (lf 3557072931) (lf 14027432139) (lf 62129856929895) (lf 14362402902)) (node (lf 3020251173) (lf 51132995625029) (lf 141304224751857) (lf 12483723316))) (node (node (lf 1695919) (lf 103916399648939) (lf 139103053717661) (lf 3178833)) (node (lf 102815008792731) (lf 98530627489893313900199942) (lf 136904835670185) (lf 3473791)) (node (lf 1324080283297005574) (lf 6375989323) (lf 1080995317913796814) (lf 12080783412)) (node (lf 11879702695) (lf 1540282755446358038) (lf 3178761) (lf 15704965226)))) (node (node (node (node (lf 873787397950718084) (lf 138551887888456) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550840499) (lf 1646745) (lf 3522841)) (node (lf 14161207443) (lf 139100906021037) (lf 1810593) (lf 3318163)) (node (lf 12684894365) (lf 8560226109437932765320) (lf 1941613) (lf 14362001413)) (node (lf 1333091880732508196) (lf 14027448525) (lf 8892402629997261095088) (lf 2031761))) (node (node (node (lf 1237127) (lf 131956025983066) (lf 1237127) (lf 1237127)) (lf 101716973740197) (lf 999920078253801626) (lf 3244331)) (node (lf 117110136283283) (lf 13624729795) (lf 1053968771877191842) (lf 3457387)) (node (lf 3422904355) (lf 129207314768067) (lf 132507057873101) (lf 10201653272)) (node (lf 102816082665643) (lf 6107586579) (lf 2072701) (lf 98967321215016))) (node (node (lf 1679533) (lf 101717107974313) (lf 14832853149) (lf 3195205)) (node (lf 7896026202252887867526) (lf 918844288368394372) (lf 1044962122311188646) (lf 3219847)) (node (lf 3557138469) (lf 14027432133) (lf 7449960551) (lf 15704580202)) (node (lf 11879686315) (lf 1531274456545771540) (lf 3162371) (lf 119858847760436))) (node (node (lf 270353) (lf 103366643826858) (lf 6376087639) (lf 3375445)) (node (lf 102815008776339) (lf 127007486173379) (lf 1117024664621220008) (lf 1187845)) (node (lf 127004935774371) (lf 7449862223) (lf 1076488969238724782) (lf 1523857)) (node (lf 16040452263) (lf 122609976631447) (lf 3244301) (lf 13423296584)))) (node (node (node (node (lf 303109) (lf 128657088397396) (lf 303109) (lf 303109)) (lf 12282388643) (lf 1794139) (lf 3522845)) (node (lf 1220629) (lf 851282596235411612) (lf 843875) (lf 3391845)) (node (lf 10805829787) (lf 58829979607107) (lf 8389501035) (lf 15436128358)) (node (lf 1333091880732491784) (lf 16174948557) (lf 811091) (lf 98966247473176))) (node (node (node (lf 79791760533807327459983364) (lf 131956831289446) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 103915996881045) (lf 51133398294605) (lf 3375413)) (node (lf 6641530511650192507012) (lf 15235375299) (lf 195719646969892) (lf 3408241)) (node (lf 11476983971) (lf 6241755211) (lf 139104396091597) (lf 1491079)) (node (lf 102816082649251) (lf 14295916691) (lf 141304224653501) (lf 116559507521576))) (node (node (lf 1302673) (lf 136901614297257) (lf 139103053766861) (lf 3408201)) (node (lf 10330320810210796666888) (lf 1630279) (lf 132506789404873) (lf 3441021)) (node (lf 99517413531813) (lf 15906611405) (lf 13503521126143666995278) (lf 2031751)) (node (lf 11879686309) (lf 14832803989) (lf 3227907) (lf 16644472884))) (node (node (lf 1319057) (lf 102816283967642) (lf 14967070935) (lf 3490133)) (node (lf 837756402579759250) (lf 8486466154191170060422) (lf 13355938164155175485482) (lf 11274616837)) (node (lf 100617059360931) (lf 13893198023) (lf 13577312605488510795824) (lf 14228267092)) (node (lf 7583703081) (lf 14430150809) (lf 3162383) (lf 15436562534))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7a428c17d09ad 0x21562dc88538bca 0x180242bc60100b9 0xc02e85db0dae) (w 0xcc619882c090b3 0x14a442dc2870b75 0x21462d4885090bb 0x217e29e853b00b1)) (q (w 0x12c2eb86d50be5 0x2bc431c00310c3 0x175e2eb800290cb 0x17d2433c54f0991) (w 0x18042fac04b0bba 0x7a41aa80588c03 0x217a434c50f0a2a 0x117c02c486b8532))) (q (q (w 0xc0ab886090db 0x21be2f6867690c3 0x21c62f1867907ad 0x1a0a439c4ad0b59) (w 0x179c351487590de 0x10d243cc4bb10ef 0x1b14356487b81fa 0x21fe0db827a90fb)) (q (w 0x22062d582710869 0x10e2441c3550b85 0x77402c488586aa 0x1ba4358488786aa) (w 0x13ec444c6d90d63 0x222e250851f10b6 0x2236250851f09f5 0x223e250851909f9)))) (q (q (q (w 0xa448c1c50a29 0x17762ee85db0946 0x1692441c3531105 0x127c25e48938752) (w 0x225e16884be912b 0x131a44cc6e90d4d 0x156617684a70ab2 0x226e10a825b04a1)) (q (w 0xebc23a82ed07d9 0x196e368865a913b 0x1a1c44fc6d30dd9 0x19962f486649143) (w 0x189a451c20d0b49 0x127c25f46278da2 0x229e17384c6914b 0x1b9a454c6d30d81))) (q (q (w 0x21dc32248ab8dd2 0x22be36e8678915b 0x19fc458c69b0c8d 0x1a8c362867c9167) (w 0x19fa45bc3d9116b 0x17ac32448b98bd2 0x19262a684d48bd7 0x10ea36dc6dd0db5)) (q (w 0x18c2244c489066a 0x96c12746318bce 0xe9c1ec48bb842a 0x22fe1cc8598917b) (w 0x1bfc174817d0e39 0x18b432f819b0616 0xe9c1ec86790bc6 0x103420a87130e1e))))) (q (q (q (q (w 0x7c00e801b1136 0x7445e48c18042 0x1af42be48c38042 0x93a462c6e70bda) (w 0x9e2463c25f043a 0x65437f48c9852a 0x1bfe2aa85cc832b 0x232e1f683750b99)) (q (w 0x9e230dc6d70c35 0x1b5430c48cd842e 0x185634d86148c33 0x1a7a467c54100b1) (w 0x234e32f88d18dba 0x173246ac6dd0c81 0x235430848d786d6 0x7400d80e5046a))) (q (q (w 0x234431648d9803e 0x226c0b588c091b7 0x23760be84d49183 0x237e24f85530991) (w 0x131a470c49f0995 0x23962a988e3893e 0x214c33d48e785d2 0x23ae429864291d3)) (q (w 0x2292467c53f119d 0x225a476c021003e 0x23ac2de48ef916e 0x23ce455869c91e3) (w 0x1732317c6d30c5d 0x3f413f48f58aba 0x1c5e201871691ef 0x236247cc5a90a1d)))) (q (q (q (w 0x22ec38148d9850e 0x174439688d911f7 0x97c0b5819491b3 0x18b410e824f04aa) (w 0x190415385e30e16 0x7400d8287046a 0x1cb446c88fb003e 0x13020cac7070ba2)) (q (w 0x8400f85c50a2e 0xa0414385a10e5a 0x1a8c32382350466 0x19f433f85e70bd2) (w 0x1c4c46087031186 0x65400f801d081a 0x65638b8707018a 0xa9e35386e90cb9))) (q (q (w 0x178602e85e10c11 0xda446b45e98d32 0x6560ca87288c13 0x129c320c2e9098d) (w 0x1c1e1cb83608d33 0x67a38bc8990d39 0x1ba434148c183fe 0x236643a83ec91af)) (q (w 0xfb2343c6d30d0d 0x22ac36c48a19142 0x179c35184be91f7 0x99c2da48fd8cfa) (w 0x19062a9864091ff 0x1732331c6c50cc5 0x167c44b49018a9a 0x241617a84d29207)))))) (q (q (q (q (q (w 0x1e0a436c46110d9 0x15a42cd49078806 0x1054201880a9213 0x16423585489217) (w 0x60426a490d86be 0x5f40d7490f8ad2 0x171423788ce9223 0xeec21a49138b8e)) (q (w 0xacc1a882da922b 0x199e36a8666922f 0xf52244c3c10911 0x246616884bb116a) (w 0x12ec48dc8550d41 0x247e14385bc923b 0x248637188b907ad 0x16e2491c59d0f25))) (q (q (w 0xba41f649258a3e 0x175e2ec85d6924f 0x12ea2ecc8b70975 0x2b41eb492985a2) (w 0x17cc025492b874e 0x24b60be82548be7 0x24be0c680150605 0x6c4498c25f0ee5)) (q (w 0x1e5c040807d09d6 0x2b445e49338292 0x24d61d38782917b 0xc8249bc5570991) (w 0x13fe27f84fd0682 0x6c418b825f125d 0x1cd420384ef0356 0x20403e806300c2)))) (q (q (q (w 0x10343bf492f8106 0x1dec49dc2d11273 0x1e5c16184c5125e 0x146434f81490976) (w 0x1e3c25089330f26 0x6ac0be8772925f 0x1806300805c9267 0x18942edc6d70bb5)) (q (w 0x2a407046258006 0x146425d40e18252 0x1dfa49fc4a1127b 0x101c1fe877b05a2) (w 0x1e5c27289329283 0x20403e892f0f16 0x22a4309492f8292 0x24ce2e1879a9153))) (q (q (w 0x218a4a1c5cf0b85 0x1bdc03980a50156 0x10543bd49458e62 0x16ea49dc93b128f) (w 0x146449149498a3e 0x12ec04180810a2e 0x1e3c25085b10b66 0xf6404f82449247)) (q (w 0x252e25083a71146 0x1e1c12283af1145 0x1e4c4a1845b07be 0x145c28f85190f36) (w 0x1dfc3c784a10976 0x25124a5c78f1296 0x10f41ee83d50756 0x14643cd87931286))))) (q (q (q (q (w 0x12ec28b851f0a42 0x10241fe87670efe 0x24ec491894b0f06 0x19e40a4878f0942) (w 0x5340a986c90d3e 0x24bc3b581550ede 0x92410d80c08d3f 0x248e02686fb0482)) (q (w 0x128429082d30975 0x24ee1408948925f 0x1e1a4a2c2950eed 0xb84185494b8872) (w 0xb3c25d494d858e 0x1a7e34f8796929f 0x254612d82150481 0x1e2a429c8530d41))) (q (q (w 0x13ac272879310ce 0x1f40d481b102d6 0x6442be49538102 0xf6443786c68323) (w 0x1daa437c3a91126 0x2522498c1551262 0x255e25d895590a6 0x2566071803d128d)) (q (w 0x24c43b7825b0ee5 0x93c3b949318f2e 0x10643b38959018a 0x1ddc10b8245013e) (w 0x254c3b581550ede 0x184435487971262 0x12840a4869f0bc6 0x22dc26045e38f1e)))) (q (q (q (w 0x1dec3bf83a705a2 0x12f234fc415081a 0x252436f85e50d42 0x1e3c250879b0a3e) (w 0x155c26349318bc6 0x1e3c250869e92a7 0x16b24acc09f0bc6 0x4c049895b896e)) (q (w 0x30c06082390022 0x16744a184dd07be 0x145c28c87930b9e 0x13437d893112b2) (w 0x3643c780830102 0x13744ad43df8502 0x1e6c3c985cf0b3a 0x20428b851f0a32))) (q (q (w 0x252a498c78f0106 0xf641ee83a9087a 0x130435185e70cfa 0x24c048833b1262) (w 0x30411c80110026 0xff44a0877f0186 0x13437d83df0f06 0x1e3c250806300a2)) (q (w 0x8e606c809f0bc6 0xf7e49482d1116d 0x1e6a11cc2390f2d 0x145c3c7851f0b8a) (w 0xcec21d42398472 0x1e4c2e982389263 0x1e3c28f85190f36 0x250e25084bc8473))))))) (q (q (q (q (q (q (w 0x1a7e201869f0f05 0x136a4a5c4550b8d 0x178c34f49598306 0xf5a34fc78f0942) (w 0x9942da495b874e 0x8e434f879692bb 0xb444774239813e 0x1e0c3bd869f874e)) (q (w 0x27c2508405082e 0x8e43b3840f0efe 0x1a7a11cc78f0bc6 0x1e3c2f189390942) (w 0xf2407f469f8ef6 0x25862a885cc92bf 0x20403e825f1221 0x1a7e20a869e92c7))) (q (q (w 0xf524b2c13d0b59 0x22ec3b94967874e 0x1e6a4b4c3ef018a 0x16c42e882431276) (w 0x10f44b484730936 0x1b7c33e88a307aa 0x17942f386830d8e 0x1a7435086a30bda)) (q (w 0xe9c16888970ede 0x1d9c3bd877f015a 0x1fc20c8415081a 0x178c3c784a10106) (w 0xf5211cc69f0472 0x7fc2be45e785a2 0x1cd404b80d48d3f 0x55445248a380be)))) (q (q (q (w 0xf40aa88c09277 0x25ae0aa823492d3 0xc5a46cc8d912b5 0x14437d830305b6) (w 0x20c03e80630e6a 0xfb443a83d48607 0x21d61d382e905a2 0x256e34286dd0d91)) (q (w 0x25b60088013096d 0x17b62f686c70b49 0x1bb4363c6d30d55 0x25c6056823292df) (w 0x1aac2f286ed0b99 0x1aae0aa88948bcb 0x22424b9c96d0b59 0x23ec2e64891896a))) (q (q (w 0x25de47d85bc92eb 0x1af24bcc5290f25 0x15ec35ec6e70dd2 0x23c6478822e92f7) (w 0x12f2444c88909f9 0x3f4498497d8a32 0x146c2dc49318026 0x260610a85ac92ff)) (q (w 0x131a4c1c54d0b31 0x1a24356c6c50d5a 0x261e174898587da 0x1724c4c10501d9) (w 0x541e546038c06 0x22842e6498b8022 0x263e2a982e9131b 0x238a4c8c5191285))))) (q (q (q (q (w 0x248c3b7499385d2 0x145c2e084c302aa 0x60c3b581630a1a 0x134c26d85b309ca) (w 0x1e2c4808239095a 0x21d416f87730632 0x1a8c23b83ed0842 0x1b14341868d0dce)) (q (w 0xf5433b867d0dd2 0x1dfc238877b05a2 0x1e5c2068419082a 0x1bec028843d075e) (w 0x11c63c3804f009a 0x170633f88b10461 0x11c433fc9070f2d 0x1a0e36286c288e3))) (q (q (w 0x13520cdc03d0335 0x227c36546c382ee 0x154c373c5a50b9a 0x21f43444787893e) (w 0x22c622a8470913f 0x24a2491c2d107b9 0x3fa494c49f0a52 0x142c13f49958132)) (q (w 0x265e294857a8a17 0x1bba330c6d30cc1 0x1b4c30946ad8d5a 0x1a6c37885cc8c27) (w 0x8e433f46f18d16 0x1a8636986a09333 0x19ea4cdc21d0b59 0xb441ea885590aa)))) (q (q (q (w 0x11443bf83a7133b 0x1dec458879b0a52 0x10f426e84e30f26 0x166a4cfc4710cfe) (w 0x14342a589a18baa 0x12b426982fd066e 0x19ee369867a9347 0x1e4c4cec5291339)) (q (w 0x10f418289a30ac2 0x13c39a806300a2 0x267c1f380830102 0x1e6c228877f074e) (w 0x19fc4cc847108aa 0x13ac2cd4999928e 0x153401e87930ed6 0x1a8c263830b1252))) (q (q (w 0x1b7436286a70cbe 0x19dc33c867d0dd2 0x20424f82d107aa 0x1d9c3bd82e90106) (w 0xe9c24a8419082a 0x26643c5843d0efe 0x160a33cc79b0cfe 0x114433c46a383fe)) (q (w 0xf52238c8b108e2 0x1ae4306467991fa 0x32602e80c90c0a 0x1836012802907c9) (w 0x1a9e2d2895b07d9 0x256e0128119119d 0x1c5e26387170975 0x1b324ccc2b30675)))))) (q (q (q (q (q (w 0x1b542ff487990f2 0x1b5608984388bff 0x267e24f84a11079 0x10d421b82bd0675) (w 0xb4443c8892857b 0x224e1e0843490f3 0x179a4d1c2d10cf1 0x234c18545e78752)) (q (w 0x1b2636485a491a7 0x24624d2c4eb12b9 0x4640604919893e 0xa7a4d3c2450482) (w 0x1624d4c05500ae 0x1624d5c46908d6 0x9da4d6c46f08da 0x220c02c49af843a))) (q (q (w 0x26c621981e90226 0xeec22d85c7122a 0x15402985469367 0x26de0c18254936b) (w 0x25ca4dcc17d0499 0x15c2a2409b8136 0x44c43445438a86 0x1afa2a2c27f04ee)) (q (w 0x25ce2be85bb0db6 0x25ca4ddc3af1035 0x6cc44749bd8a52 0x27061e085ac937f) (w 0x9da4e1c21704ed 0x155c2e649c5838a 0x27260ec8276938f 0x272e0a0813f04ed)))) (q (q (q (w 0x9da32bc6d70cad 0x176c00148f991f2 0x258447d897e8bb7 0x16541ac859a91f7) (w 0x27362d5827892ff 0x273e23b83af07d9 0x17ee02586970bf5 0x7224e8c4ad09b5)) (q (w 0x17fc02e49d383ba 0x27560de82768bff 0x275e29b853900b1 0x206a359c6dd0d65) (w 0x1b4c32149d988ee 0x1ade36286b68c87 0xcd4256856b0a19 0x276e183857a8d8b))) (q (q (w 0xdf62ca837d0b39 0x26e24eec0570545 0xa448b49df843a 0x26661a88998922f) (w 0x5920b0c02702c1 0x9c0b14165804e 0x59e013816682c7 0xb5a16ec02905b9)) (q (w 0xa416d42d78052 0x62601c818885b7 0x62a0c6c0390319 0x9c0b4418b8072) (w 0x82e040820a82d3 0x61a061c0250185 0xdc06b41878072 0x35601b80d481af))))) (q (q (q (q (w 0x10a0e6c1cd0369 0xd40204043806a 0x10603f812c806b 0x302096c0810411) (w 0x9405f40c1804a 0x82604183a2817f 0xc02014c02905b1 0xec17f42d98076)) (q (w 0xbf601d82fc85ff 0x2c2180c4e512c5 0x1ec1ca40b1803a 0x6e00d803e872b) (w 0xb5201fc07b0725 0xcc17842d58042 0xbbe01982ee85e3 0x5ba0b8c03102e1))) (q (q (w 0x7c0ac416f8062 0x7600e80b282b3 0x243a059c0790401 0x85c46442018962) (w 0xe8e10f89b68727 0x24c2464c54f0d31 0x26404d490f8792 0x26e24f87168133)) (q (w 0x12a001c5df0005 0x17dc02545df8bf2 0x12e2fe804a8bef 0x1722fcc60500b9) (w 0x1874086405d8c0e 0x43630f810c8bfb 0xaba109c63d0425 0x1b342d242af8caa)))) (q (q (q (w 0x181e36585a48c0b 0x1a2a2d2c6cf0b49 0x1a6c348461d8d36 0x17f634d85fc8c3f) (w 0x43230bc6530c2d 0x1ba4346410d8ca6 0x194e36e868e8c7b 0x1b22157c6dd055d)) (q (w 0x1b4c30346558dba 0x18d636b86348c0f 0x1882334c6d70cd1 0x1b4400146218da2) (w 0x84e36882128007 0x17e22efc6b90bbd 0x1a5c2f845f98d72 0x17634b805c8be3))) (q (q (w 0x5a025c64b0095 0x1a400b4037806e 0x192e379801680d3 0x5a015c02b002d) (w 0xec00b40398072 0x19603280168077 0x5a033c067002d 0x1cd400b468b8e66)) (q (w 0x1a3e3a180168d1b 0x5a348c739002d 0x1cdc00b46978ea6 0x1ae639e80168d37) (w 0x5a364c747002d 0x1d7c00b46cb8eae 0x1b3e3b180168d9b 0x5a368c73f002d)))))))) (q (q (q (q (q (q (q (w 0x1d3c00b46d38e96 0x5e3ad80168daf 0x1c2005c00b00e1 0x3c038400d801a) (w 0x1d4016801a801f 0x10e01180428037 0x192a01ac0230069 0x1bd401540718032)) (q (w 0x192e37c868a8057 0x1a3a345c6fb0d19 0x1c04348468d8e1a 0x1a4638f86968d1f) (w 0x1ae234bc6fd0d35 0x1c44364469b8e0a 0x1b2639186ca8d73 0x1b3a365c72b0d99))) (q (q (w 0x1c2436846cd8e5e 0x1b4638a86d28d9f 0x5a369c7190dad 0x54c44a40178e4e) (w 0x5860ec81608daf 0x1b7628681dd0a29 0x58a374c3370581 0x1bce122824303ca)) (q (w 0x152a0b0c13b02c1 0x136a37dc50d0dba 0x3fa38bc03b0072 0x23ac2dd471f80aa) (w 0x1c9e0eb850e8e47 0x16b2397c0d1049d 0x134a399c21b077e 0x49406a4735895e)))) (q (q (q (w 0xef425985ac8e6f 0x12d410c85ac8e73 0x9c01282448e7b 0x14a428f8844804b) (w 0x1d0e25084ba8e7f 0x147c25d47478d92 0x48c07f474b933e 0x1d4e2a784fa8e9f)) (q (w 0x134a3abc4a7126d 0x275c286475b89be 0x7144eb850e8ebf 0x24c60c084da8ec7) (w 0x24de0fa81f7028d 0x1fba4b1c03d033d 0x7142a249b78a3e 0x278e30d885693c3))) (q (q (w 0x16d24f2c2d307a9 0x278c07649e784c2 0x27a6062824e93c7 0x93a4f5c4dd0b69) (w 0xe1c17e49ed8b52 0x129c2ab86e693df 0x27c633385f28dcf 0x67c0ce812f02e1)) (q (w 0x5460a8822e93e7 0x16624fac0cf049d 0x5b442c49f7871a 0x153e2a7869e93f3) (w 0x27ee3c487510c01 0x175a1dbc3b70005 0x8ca4fec3ab075a 0xf4425f49ff915a))))) (q (q (q (q (w 0x134a1e8c2330b3e 0x10fc4f24a018ac2 0x16415986d493cb 0xf94208835d05ae) (w 0x7a41dd845b0c1a 0x10e4048874e8dab 0x1b5408c80591106 0x7a41dd860d1366)) (q (w 0x183622d85c70b86 0x171236ac3811331 0x26c421a474f90be 0x130a4d8c5c70b86) (w 0xf418749b382aa 0x3c00580389407 0x281e0578230940b 0xfba504c3a70c0d))) (q (q (w 0x6ec2874a0b874e 0xb442614a0d896a 0xb4448183d4941f 0x284625088469207) (w 0x284e03a8079033d 0x281250ac2d107b1 0x71a17dc18305f6 0xeb42ed41c7827e)) (q (w 0x12942ee4a178756 0x2866168830a8bbb 0x1f7250dc0ab01c9 0x23d250ec7db0aa2) (w 0x232a450c47b1142 0x21f430248cb88f6 0xeb405383d6943f 0x191c30a80e29443)))) (q (q (q (w 0x28962ab88409447 0x1b2a513c8530b75 0x343474a29801a 0x11342ef86929457) (w 0x3c006869a945b 0x16ea517c76f0016 0x14cc36b4a318a66 0x44404880be9467)) (q (w 0x28de0918438946b 0x109a51cc03d0615 0x16b219fc423067e 0x28f610f8a3b896a) (w 0x28fe1e482210b59 0xfb251bca370865 0xec41f64a41874e 0xb9c35688f49487))) (q (q (w 0xb8452146ad8aba 0x29161d483d49487 0xb5a523ca3507c9 0x1322524c2b306a2) (w 0x2252255c4ab02da 0x64646f85290322 0x292e263859f07d9 0x293601f804b0ce9)) (q (w 0x284a527c4a70ca9 0xb4449f4a5182aa 0x1ec03c858094a7 0x295e43b860494ab) (w 0x258252cc09f07b1 0xf6252dc93f11e6 0x5544c84a5d9166 0xadc1bf82fc9323)))))) (q (q (q (q (q (w 0x11f62f4847c94bf 0xe9c2f4c0ad1429 0x29863508990942b 0xa7a50cc03d1431) (w 0x22e42d24a6383d2 0x1082533c3d914cb 0x160a534c6d90c7a 0x1ec03c8a6b8a52)) (q (w 0x2636172898c94db 0xea42114a6f8aaa 0x29ce23c85cc94e3 0x1ec03a830f0ef1) (w 0x29de2b084d494eb 0xda53cc47911e9 0x219a53dc00d001e 0xb1c4314867894e))) (q (q (w 0x12f425f85310a66 0x2a405185a1041e 0x190c3508235045e 0x8441184a7d850e) (w 0x97c0d64a7f8146 0xb841f84a8182fa 0xdcc42b4a838762 0x12bc25886c8950b)) (q (w 0x8c445983d6950f 0x42c0e885f49167 0x1b842dc85bb150a 0xe4418384bb10ee) (w 0x127c294857b0afa 0x1df2544c0330aa6 0x1b04350892907f6 0x2a12545ca550f02)))) (q (q (q (w 0xb3c0858a858bea 0x23b42dc85bb03a6 0x1a8436d88950976 0x127c29486c10d7e) (w 0xa942dd42cf8066 0x2a2447688770dc2 0x154c29482cf0afa 0xb3e17485531516)) (q (w 0x1a8434189db0975 0xb3c2e686ed0dde 0xb3e2a9849f0a52 0x17ec311885b02b1) (w 0x74c09783490216 0x6442dc85bb14aa 0x225425d88ed11be 0x1a8436386db0d06))) (q (q (w 0x14a437686eb0dde 0xfa0c8c553093e 0xfa2fdc3730686 0x21dc37085b9068a) (w 0x17fc33785fb0976 0x127c2948a550af6 0x17341b982cf0066 0x2a122fdc5530322)) (q (w 0x96c12646238066 0x8a43b8876d0cdf 0x276e3038795041a 0x195c2ed82d5075a) (w 0x4be1a4816b025e 0x196417783e913b5 0x42c0e98623025e 0x16ec155816b0692))))) (q (q (q (q (w 0x12ec47688df0b72 0x1a8436386db112a 0xdcc2fd86c10d7e 0x127c2948033059e) (w 0x4be2a981910b9a 0x1b042dd82a50af9 0x131c35486c70db6 0x14a424f8553025e)) (q (w 0x12941078654825f 0xa961468a308323 0x2182155c4ad1401 0xa1c11a8a7f029e) (w 0x12941078606859f 0xfa652b84ba85ab 0x12f42fdc5a1045d 0x2932311c6a10c86))) (q (q (w 0x16e41458289068a 0x22c1fa46578b76 0x1a1c329842701da 0xebc30c86c10d7e) (w 0xda451685f30d3e 0xd141b2836706d6 0xa2414585b90cae 0x1afa045c5290b76)) (q (w 0xdae34f836591a2 0xfd625085510976 0x1b6c341808b0b05 0x14a40ff86eb0dde) (w 0xa1c0aa86228117 0x195e09981b48c33 0x76e13c81db04fd 0xe9c05685c107b1)))) (q (q (q (w 0xa641ae80588cb3 0x116c2e385c3052e 0xd742e148618c1a 0xa5c14c89ad00b2) (w 0xa6c14e805891db 0xbac176885893b7 0xa9e153830c9403 0x1522518c89f0995)) (q (w 0x90a526c05500a6 0x55c4a14a578176 0x2a161c084389287 0x218a544c529002d) (w 0x2bc545c2d30596 0x27e64fc84ca951b 0x136c547c4e305f9 0xb4432c4a9189aa))) (q (q (w 0x1c3610e870c9527 0x16ea511ca230465 0x1c8c1184a958dbe 0x128c25288628e47) (w 0x65e0ff8196952f 0x1a3a2e0c5c107b9 0x137427586911276 0x24ee0048007000a)) (q (w 0x225c119859f14b9 0x175a52ec15505a2 0x61a54cc4a3094a 0x2a6e26984d70ad2) (w 0x1c002870d0d9d 0xf4c119470d8012 0x2a760e1850e87a7 0x2a7e367821d0d19))))))) (q (q (q (q (q (q (w 0x259a537c47b14dd 0xc821a2c343068a 0x11242dc4321855a 0x1420686d09543) (w 0x1c42551c009000e 0x105438c86971526 0x1c00284030832 0xeec1f24a938012)) (q (w 0x2a9e2ad85fe954b 0x171a554c18709b5 0x1b7c48f4aab8ba2 0xfb2118c2310c86) (w 0x281a172c47b05ca 0xdcc2634a07850a 0x2abe0e1827e955b 0xf5a0a8c28302a1))) (q (q (w 0x16f2558c3a90882 0xa541234ab38882 0xc2c1b38394956b 0x952187c30f06cf) (w 0x1b6c3264ab78312 0xa1c4b94ab98b76 0x1ac06a497383fe 0x10cc1c4850c9577)) (q (w 0x2afe1d383f0957b 0x9c540c4e51501 0x170a011c7090046 0x17542da40278ba2) (w 0x9638680249583 0x1c3619a85630a19 0x1b2a561c47707dd 0x10340048007000a)))) (q (q (q (w 0xb841ca8308958b 0x112c02582cf0cea 0x247c42e82a50892 0x198c2f586df05ca) (w 0x19f4340867b11ae 0x1c6405683d90cee 0x106420185a30d2e 0x1bd400c82d11526)) (q (w 0x9434d82870df2 0x1c5400380050012 0x105435c4019958a 0x1c0028019059f) (w 0x239c34840198012 0x5c4b487010046 0x226443b86311276 0xe9c1ec86770cfa))) (q (q (w 0x1c4438c80ad05a2 0x106420a84030d2e 0x6436685d10b6a 0x1c00280250d36) (w 0x1b2c56287150012 0x660048007000a 0x8e16384a3097d 0x55452e85a1112d)) (q (w 0xb861d78ac2804b 0x8d2172c12f002d 0x1b2a054c28f0152 0x286237ac70504b6) (w 0x98436546f985d2 0xebc23b89268e03 0xa0c0ab82348e0b 0x6412f86ca8507))))) (q (q (q (q (w 0x2400380050e12 0x21dc52e87108e2b 0x8cc3698645080e 0x1c00285a3074e) (w 0x92322c1550012 0xb3c012c2d1116e 0x1c54347826d0c8a 0x640048007000a)) (q (w 0xb3e056822701b2 0x126a322c4e111b9 0x11dc4b045878b0e 0x1c5609080d48e23) (w 0xb3e1678aa30e55 0x1c6629982890b75 0x6438482cf0de9 0xb3e0048007000a))) (q (q (w 0xd9e01e83671405 0x15b454e46f58ce2 0x1c0437e472b895a 0x1c0028019059e) (w 0x92002c7090012 0x261d38007815a 0x54c00cc14d10c5 0x225436b8018859f)) (q (w 0x91c13281628033 0x44c07f46d78486 0x1c0623b85cc8dfb 0x217a384c00510d5) (w 0x14434485f800a 0x166002805890c7 0x21b2434c005110d 0x14467486b800a)))) (q (q (q (w 0x221e002890c90db 0x269a45bc0051225 0x144eb48cf800a 0x1516002854491cf) (w 0x26b2486c0051355 0x1438b4913800a 0xee002803a8e2f 0x1a201cc0050071)) (q (w 0x1401b4069800a 0x1960028064806f 0x19a3afc0050ebd 0x144f04067800a) (w 0x1d8e00287629277 0xbea4b4c0051409 0x144d842fb800a 0x1d3e002874e934f))) (q (q (w 0x276a4d5c00514f5 0x1447649ad800a 0x16002886091db 0x6a2430c1fd0c01) (w 0x20403e81ab0b66 0x91404988ce9363 0x2fe08c80be93af 0x1a5a08cc5ab0499)) (q (w 0x1d9c006800f0016 0x276e04b87368d2f 0x27861dd8a851229 0x2816010801f0985) (w 0x34005800f0d9d 0x14c44a74a198ee6 0x190c2fd84be929f 0xa742e345fb8d42)))))) (q (q (q (q (q (w 0xa64436429d90be 0x278a52ec5c70b86 0x41e2138421020e 0x243443682970b89) (w 0x278a53dca5d08d6 0x29c41b88087020a 0xeda4f1c6530842 0x47402c43b5876a)) (q (w 0x235c52543b786be 0xecc4fc4a4b9132 0xfb42ae859f0762 0xec644c88d71496) (w 0x27e611182250d9d 0x292e148829300b1 0x302542c1c50a25 0x146427d4a938026))) (q (q (w 0x270e14a89c29547 0x13ac561c25f0b69 0x85c10a87e2958b 0x2b260978792958f) (w 0x216a565c2170b59 0xb5a566c8770dc2 0x3f421c4acf856a 0x2b4e15a82da95a3)) (q (w 0x2b562e8812f0f35 0x2b5e20d84110185 0xb44204893507b1 0x1dec04f877f0186) (w 0x1034026822715ae 0xf9249ac6a51172 0x2b5e2d38411159e 0x2b41ec83a7120d)))) (q (q (q (w 0x1dfc16886a51172 0x144238893515ae 0x241c20c8766920f 0x14a44994907928e) (w 0x16bc3b586ab0a2e 0x11c4208830309de 0x97c12744118f16 0x26c41f2818d011e)) (q (w 0x1aac168876b0efe 0x127403085170976 0x59c23885a90b4e 0x12cc345804f044e) (w 0x170a355c78b096a 0x24e2499c47115aa 0x1aac499879b1252 0x12cc208877b159e))) (q (q (w 0x10463c5890700a2 0x178e3c785e312f9 0x170c2d885af0361 0x145c0aa879b0ed6) (w 0x1dfc25d84bf1252 0x101c1fe89410ef6 0x12d4208878b02ce 0x89c48385e3095a)) (q (w 0x1274040807d009e 0x12b411c404f88e2 0x1e2a208c4030f06 0x171a2d8c41115aa) (w 0x1dbc23885b1128a 0xaec18b404f809e 0x4bc3c542bb8606 0x13e208804f0f36))))) (q (q (q (q (w 0xc0e04180811341 0xc0c28085d50b39 0x20420187830472 0xc0e02787930106) (w 0x11cc280c3a7130d 0x1fc201849b0f06 0x12742a684710106 0xc0c2d784110f16)) (q (w 0x1e0c37c87668b63 0x1a9433284030832 0x16c42cc85170976 0x1e2c24e80830102) (w 0x1dac2d782d10822 0x13c3c9830309d6 0x101c27482ba8607 0x1dfc56983030ef6))) (q (q (w 0x1e4c041807d00a2 0x13e2068411009e 0x2472028c4410b71 0x12442cc407d8a52) (w 0xc0e28f84bc8577 0x93a203c0fd04f9 0x233a208c255034a 0x1e5a2d8c245011e)) (q (w 0x69427b404f809e 0x170a0d2c4db09a6 0x196451745e39162 0x17c03185a1128a) (w 0x1dba32cc28100c2 0x3143b980ad1176 0x235c45c83ef07b2 0x1aae1d3869d0d4a)))) (q (q (q (w 0xb4435586590975 0x17c031848d1296 0x1fc458849b08e6 0x1dec2f185170106) (w 0x1e0c20c8767082a 0x178e206877f0806 0x1e5a32cc0ad07bd 0xcdc21945e38bc6)) (q (w 0x178c2e887968d57 0xda41bb857a8bc7 0x1dbe01e88c086ef 0x232a3c1c3c910f5) (w 0x8d23c7c8d71156 0x228c127487b815a 0x1e5c2ea8ac89147 0x16b2458c5e30f36))) (q (q (w 0x13c10a825b1146 0x228e3cb867f07ce 0x230642d86190dbd 0x178c3cd85d512f1) (w 0x1dac4518a2f1182 0x1e6c458878b0602 0x17c03080630bc6 0xf1c2d645e38f2e)) (q (w 0x178e2f187728f37 0x228e10b813b04fd 0x135c458c13f04fd 0x228c12285b31197) (w 0x10b4060868b05fa 0x85c2d683c9078e 0x17c246804f009a 0x1361f3877700c6))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc18080250ed5 0x1840268a2f015a 0x1e2c031805f079a 0xe9c3bd8473131e) (w 0x11c420a849b0ece 0x19fc2f1808300fe 0x11c43cb404d8f2e 0x13741558238809f)) (q (w 0x10543bd89270f16 0x1a1c1f682df0f2e 0x1343c983a70dda 0x178c027849b08e6) (w 0x17e33f808300fe 0x18617483b10cb9 0x1dec3b5878b0df2 0x1bdc20a84eb09ba))) (q (q (w 0x19fc3b3873100e6 0x17342a6859b0f2e 0x13c24d847300be 0x20403f804d0f26) (w 0x13620c85e30106 0x13e22482cd07a9 0x16f2026c04d0f2d 0x18e145805f8896)) (q (w 0x1e5a039c5750a1d 0x136026877f081a 0x16b203fc5350b85 0x14b42f9408184ea) (w 0xa040a482408107 0x147c2508949097a 0xb3610a866e8473 0x5ba180c26101a9)))) (q (q (q (w 0x2cc15444718c4a 0x178e0e2850e8167 0x1722124c09f0491 0x4ec0b14625852a) (w 0x6360a0818c8cdf 0x192233fc3a71339 0x5040c3464982d6 0x8542d8824e8283)) (q (w 0x33c12c82508d17 0x84400e46f7842a 0x259a00ec22f046a 0x185c34046f9915e) (w 0x1cc600689688c2f 0x2c007800d0e2d 0x25438a4767809a 0x1dae48287668e2b))) (q (q (w 0x1a423b9c99d0fc9 0x134006800b001e 0x1dee2568a868eef 0x2a120e3c1f3038d) (w 0x12c4498477f896a 0x1e4e25389528f17 0x27ea3cbc4a11545 0xcc500471d8e3a)) (q (w 0xb3e00f82ce9147 0x15be2b7806f0ae1 0x15c6026811100b1 0x250a397c2210e5d) (w 0x13e43a549058a46 0xfd628c83f48e97 0x7dc398c04d0e61 0x3c00586cc920f))))) (q (q (q (q (w 0x62248ec04d001a 0x24a612f827f027e 0x2192498c1790499 0x26aa499c3ab029e) (w 0x200a49ac04d0016 0x5543dd49398a52 0x250e1a9833a9283 0x26a4a2c3a71231)) (q (w 0x254e168894785d2 0x22324b4c2e90f25 0x25d449249798632 0x25f60c284d492eb) (w 0x6b24d0c2d10135 0x19ec52249b182ee 0x28060eb812c93f7 0x164a542c12f0fb9))) (q (q (w 0x1802543c517071a 0x12f44a7810b03a6 0x12844a4851f124a 0x5419981c89547) (w 0xdfc15b83388667 0x227e44f83f29593 0xa76026829d0b85 0x34005800f0d19)) (q (w 0x23c379468d809a 0x884008889b04b6 0x118c2338058959f 0x102c16b4463809a) (w 0x3c515446787ca 0x16142c34a2b809a 0x21ac19584328b0b 0x161e02683c700b2)))) (q (q (q (w 0x2b4e026885f0a1d 0x2b5625784b10d1d 0x542525c04d1495 0x5462ed85f5041e) (w 0x28a6026800f1451 0x171456bc1e7048d 0xc0a56cc04d135a 0x116402c43038942)) (q (w 0x136256dc04d08ba 0x2c007800d0076 0x136256ec04d0e62 0xbd626f856705ea) (w 0x217a384c04d0e11 0x134431485f809a 0x166026805890c7 0xd2021c04d0085))) (q (q (w 0x1344344035809a 0x21ae026886a90d3 0x221a436c04d10d9 0x13445b4887809a) (w 0x256e026895a916f 0x1512473c04d11cd 0x1344864545809a 0x244e0268912921b)) (q (w 0x2a007c04d001d 0x134006400b809a 0x1d7e026875e801b 0x1d8a49dc04d1275) (w 0x13417d4763809a 0x1836026860c85f7 0x1d3a4d3c04d134d 0x1344d5474f809a)))))) (q (q (q (q (q (w 0x26b602689ac9357 0x12476c04d11d9 0x13452e4005809a 0x29ee0268a7a94bb) (w 0x9da026c04d076d 0x11dc4c343b78372 0x252428f888895bf 0x174c53d48898942)) (q (w 0xc6e18d860094f7 0x2b8614c829700b1 0x135a0e0c1c10019 0x26b24f7c4d513de) (w 0x171c2e18ae38a7e 0x2b9e0ae824095cb 0x17962ab85e50ead 0x17142e1846d1359))) (q (q (w 0x2b8e45b8ae308db 0x71a4eac29713a9 0x71e2d385150dba 0x10cc07a832f00b1) (w 0x2bae1dd891515d3 0x942574cae90869 0xe9c3534aed82fa 0xdee1bd82fc95df)) (q (w 0x1dae26a81850ed5 0x304578c05302c5 0x12bc01b48cf919e 0x77c1054af38962) (w 0xfe20d6c1af035a 0x1b4a105c18505f6 0x1b4e007800b001a 0x2bd610a82571371)))) (q (q (q (w 0x4b2310c6210bed 0x2bde2cd859303c6 0x12f250dc1291435 0x143257cc51906d6) (w 0x3341294afb866e 0x139c179885095fb 0x264428c836a90a3 0x88410f8a9e86d7)) (q (w 0x12c425786ce8443 0x26c60ae89b0953f 0x259c1ea83a9104d 0x27844cc843895ff) (w 0x85c55a49e18776 0xa6c2a085c4956b 0xf7449983d48537 0x1aaa499c8971442))) (q (q (w 0x89413f46ab878e 0xc2433285a49443 0x1d7a580c2e9074e 0x28b2581c059065e) (w 0x16e41c8810b03a2 0x7462be857b0b76 0x1722582c29900b1 0x23cc25d4b0795c2)) (q (w 0x2c2625885ac91e7 0x204a1fac3f51079 0x211a585c83f05d2 0x5543e24a25944a) (w 0x267c25f874b0fb6 0x1fe2587c6a1161b 0x20b2588c7fb074e 0x1322589c821074e))))) (q (q (q (q (w 0x23243e844c9894e 0x1f563ec87d50fb6 0x200a07fc11101fd 0xfd441f48c9825e) (w 0x146442643f58f86 0x51a58ac73f1092 0x88c5844b17837e 0x15402b82a09633)) (q (w 0xc441ab82dc8543 0xb74009871e8623 0x4bc42543578052 0x2c6e39f85ba8e3f) (w 0x24f6424893d1099 0x2c761e383c900cd 0x1a207fc09101fd 0x5a58fc3c70792))) (q (q (w 0x2aa2590c6c914b6 0x155c4214aa989ca 0x25406a4b239092 0xaee24782ba964b) (w 0x9124a0c9410f9d 0xacc0344b27842a 0xba451c49999332 0x2ca62b987669473)) (q (w 0x20f44158a390f5d 0x2b4251cc8110f8a 0x2c1c08ad18792 0x1e0c4cc84329657) (w 0x213c38f88409333 0x10cc1898a488e3f 0x13a42718574965b 0x2cc65258246965f)))) (q (q (q (w 0x22e44118967105d 0x9641204b338d4a 0x2cde0a38066966b 0x2c9a3eac7d50fb9) (w 0x4741234b3984ae 0x115c02c4b3b8236 0x2cc610b8b30967b 0xb5a59fc22302c9)) (q (w 0x24fc4254b4189da 0xb5a49fcb33108e 0x85c59f4b3389d2 0xd6c22882da967f) (w 0xe2e240838a9687 0x2d1641f85571089 0x2d142a985511079 0xb5c1ad8432968b))) (q (q (w 0x2d0c59642d79492 0x26ac3988254965b 0x133c12a49ab8016 0x6841294b438b5a) (w 0x2d0c27a82571672 0x3fe09180fe84a7 0x93401b817f1269 0xc4c0144b39849e)) (q (w 0x1925a3c3bb1687 0x3fc21c4a0d941a 0x283402c40ff8866 0x2452078c0f101f2) (w 0x28dc19780f10906 0x12d40e0850e81e3 0x283610c8b0881f3 0x17325a4c3a707d1))))))) (q (q (q (q (q (q (w 0x1fc2479cb4511e6 0x9745924b4b825e 0x26ac0bc824d04aa 0x1ddc00682e482f3) (w 0x144a172c00b123a 0x13c24d5c50d03ea 0x23c01b4b258626 0x1d9c3c58716969b)) (q (w 0x56631081588f17 0x18862d589371639 0x2d3e2d5817f04a9 0xe25a8c15110ad) (w 0x16ac12a8731169e 0x241c59b8574969f 0x44c4ca4b378a1e 0x85412b824096a7))) (q (q (w 0x7060e08b3696ab 0x126a55ec3351579 0x2d5e2418437023e 0x4960928121086d) (w 0x2d3a04ac095006d 0x27c1234b598792 0x20042ab87fe96b7 0x2d7e11085ac96bb)) (q (w 0x26525b0c0cd1269 0x26562d58439146e 0x91c12082670181 0x16b409e86f284cf) (w 0x2d8e10a825b164e 0x1d0a5b2c1850499 0x10345a14b678d42 0x1941724b69900a)))) (q (q (q (w 0x352172c06700d2 0x26ac2ba4125824a 0x15d63bf80690a1a 0x72258bcb170019) (w 0x120c21b4b6b963a 0x25543a54b6d81f6 0x2dbe09f84da92ab 0x81413b823d0351)) (q (w 0x57400681bf02e6 0x11cc52d41a9842e 0x8f63648999002e 0x2b4409282530fe5) (w 0x85c1fd840f1492 0xeec5b4831307c2 0x94e5a1840d1686 0x1c843e280611471))) (q (q (w 0x1e343aa8811107a 0x292c4e48b3080c3 0x94c1ad83e315b6 0x94e5b482171686) (w 0x13f21f0c1c504fd 0x154442643e38d66 0x1a40328b289393 0x138c0144a3980ce)) (q (w 0x2dc61118a389687 0x325b9c1b9028d 0x2dd62588b170302 0x2c842408b778446) (w 0x28dc219816908e6 0x245c02b84e715a2 0x94c16182db0052 0x8f216dcb4716d2))))) (q (q (q (q (w 0xe2426d423d8586 0x15444624b21870a 0x2c6411e48c592c2 0x2da416d89e101fa) (w 0x2c64365423d968e 0x8f426f8a4915a2 0x16b211ecb4716d2 0x2d1c36582db844a)) (q (w 0x2de611e8b69095a 0x17225bdcad10d95 0x2d1c5b48ae9052e 0x2dfe07d827e96fb) (w 0x2de411181c5001a 0x2da411e86c50e56 0xd4407a8058847b 0x2dea362c433086a))) (q (q (w 0x2d1c5b489990daa 0x211c4aa884e96f3 0x2e0e5a285cc9703 0x9dc0df84810019) (w 0x9340d38146970b 0x8f45924b8782ea 0x21042ab888a964b 0xa5c3ef8847109e)) (q (w 0x1b1418c81b904ee 0x88c5a382530866 0x2e2611e8b6916f2 0x2e0616182811701) (w 0x5840a28481162d 0x88c5c082771396 0x1b5451b823d16f2 0x94c5b48b471712)))) (q (q (q (w 0x10e407a82a282c3 0x2da45a38b890daa 0x5845a0805704a6 0x2de41118b85164a) (w 0x2da45c486d5146e 0x2c945b48a7b168e 0x24ec49b800c82c3 0x22040f286cb096a)) (q (w 0x162c0f549378f06 0x24dc13b88f9167e 0x10cc19a823d09e6 0x2ba40de843501f6) (w 0x162e0b08b69168e 0x79459b84b505c9 0x6f407d87831102 0x9dc11186ca926f))) (q (q (w 0x6f42c58b41126e 0x2ba45be8351066a 0x2da43c18433086a 0x8f60b0823d168e) (w 0x144a1f0c22307c1 0x1b2a2c5c43904e6 0x19c0394937844a 0x9e2039c22504de)) (q (w 0x2da45bd842f126e 0x88c4e2426f847a 0x24064808b02938b 0x9ba581c2550d9d) (w 0x9be0b08b69138a 0x142436580f11655 0x10bc49b827f0386 0x3c62c589170b16)))))) (q (q (q (q (q (w 0x14262d4842f0a15 0x2b4401c80371605 0x3c607885a90a12 0x142e3bf842f07c1) (w 0x8f42858b4701e1 0x3c61378b6902c2 0x24042d482551431 0x28dc599805700aa)) (q (w 0xe45a382d708e6 0x22ac0348067006e 0x1a6c0aa88a50d3a 0x137434882c304a6) (w 0x292456884eb0d1e 0x5860788b6909d2 0xb9211ecb69138a 0x292413c84e3044a))) (q (q (w 0x204289426f885e 0x2b4421c82e5095a 0x27140788b4704de 0x2922040c23d16d2) (w 0x6f447c823d965e 0x10cc574806700d2 0x27142e480810f06 0x2060788b4716d2)) (q (w 0x292427180730b59 0x3c45a383810a12 0xb92039cb690a16 0x2b442c5826f895a) (w 0x2da42858b4700e6 0x2da428581610102 0x143a039c0f1004e 0xcd4033823d04de)))) (q (q (q (w 0x7020b0c3511666 0x2da40b084b516ea 0x7941a88b33066a 0x2df444080fb04e6) (w 0x1e0c219843515d2 0x2d1c5b4808100e6 0x266c367407381e2 0x20626e8ad1096e)) (q (w 0x88c13b81450b59 0x7420b0c6d50102 0x1ae41e686e10d7e 0x138c5a1887711a2) (w 0x154428d82e50e8e 0x1c432586cd002e 0x2b44161841f0d92 0x88c5c241c18daa))) (q (q (w 0x1b5451b81610382 0x1b1411183b682c3 0x2da42e481611332 0x58603980f1168e) (w 0x20636a80810381 0x10e407a89dd1665 0x2d1c07881610daa 0x7060398b6904a6)) (q (w 0x1a8436d8b1b1279 0x2d142e686ed0dd6 0x11cc16181c1133e 0x9c414080811612) (w 0x58403986d50872 0x1ce5b48b4701e2 0x1ca040c5191189 0x2d1c59680f1004e))))) (q (q (q (q (w 0x2af44d5800e80e7 0x1fba078c3c7146e 0x7bc26d41618aae 0x7461d389268383) (w 0xad41e3899b0fe5 0x2c54479423d80e6 0x25843f84253933e 0xb5e455826f8fde)) (q (w 0x1efa1c0ca4b04ed 0x2012285c7d302aa 0xe9c417423d847a 0x12844ab458b9046) (w 0x1fb40b085cc8d23 0x2c3c34dc6ed02c3 0x16b44cd82170fea 0x13ac23982b50586))) (q (q (w 0xad44d583c709ba 0x1204007823d0566 0x10e2364c0730906 0x13a4206835786ae) (w 0x1b2415983c70906 0x17542e18073047a 0x243d746c9847a 0x1f1441587db103e)) (q (w 0x26cc3e246cf9022 0x7c40e047478e86 0x1dfe5a587f48383 0x1d0c3ed43f587ea) (w 0x2c5437686a10e8e 0x16b410b826f0e8f 0xad416184731336 0x139412948f3878e)))) (q (q (q (w 0x1b2423982c311e6 0xacc15a80f1047a 0x120c007425380e6 0xe242b948f38902) (w 0xd5e03583569203 0xfd45c18b630e8d 0x13bc271847301fe 0xacc1e382c306ae)) (q (w 0x3c411e840d11e6 0x1b2403982b3056a 0x9c437e40f184a6 0x172421c8a370b5a) (w 0x94e2ea8b56847b 0xad411e80f10865 0x1cc00983c70566 0x227a078c45100e7))) (q (q (w 0x1f4a11ec69905d2 0xace3df881f06d6 0xe0215ac4e905b9 0xd5e598821703b2) (w 0x20421fac3990715 0x132626484cd05d2 0x99a266c91f0fb5 0x76a364ca4b042e)) (q (w 0x213a3a3c5ab0856 0xa1c3ef489f8b7a 0x3c418982dc922f 0x1b7a039c07306b6) (w 0x3ec21d40f196ce 0x211a189c3c7001e 0xa8a1adc8410f26 0x155c4c2493783ca)))))))) (q (q (q (q (q (q (q (w 0x255e2298b3c927b 0x27e24ccc5651539 0x16ac13f49ab843a 0x27e60058a289367) (w 0x255a18ac3150935 0x28a607e878303b6 0x10cc07a832b00b1 0x29261e38a37886a)) (q (w 0x101a54ec3c90d95 0xb040334407844a 0x245656d8914957b 0x10dc2d5850704f9) (w 0xd0c1ca450795d2 0x19d41a1c30b061a 0x1b1c3c94b178bc2 0x2c961bb83730d82))) (q (q (w 0xda254c4a9098d 0x1adc37740cb8196 0x1b424182bc9657 0x20fc3ab8844965b) (w 0x10f44bc8432965f 0x25e635986db124a 0x11f2599c1550605 0x43c0204b3786e6)) (q (w 0x1b6c11c411f823e 0x29ec3dd4b3d91a2 0xdb44f88320967f 0x22341a481d30216) (w 0x25d4181874b1292 0x1acc36d86ed0d42 0xc82085c5cd0dd6 0x14c425d41d386de)))) (q (q (q (w 0x18c30049f185a6 0x19be0ec866e9683 0xd8202fc28f00bd 0x21ac5744b47865e) (w 0xcc01884ca9697 0xcbc22983608063 0x6f402c44cb8a6e 0xd361a684ba96cf)) (q (w 0x17d2374c4b30dd1 0x1cc2654b6993e2 0x3d45b34b758a6e 0x85c5bcc27904ee) (w 0x7b42884b7b9496 0x2e064d685c896fb 0x2c165bc89d51609 0x2dd2515c00b1455))) (q (q (w 0x2b6c575439d873a 0x28cc429871895d7 0xe745bd880496eb 0xbb4263439d89ea) (w 0x1b7c5a04b798aba 0x8440578b50970b 0x17ec30382350596 0x55424f8b850c86)) (q (w 0x214c44f4b5196ea 0x2d4444fc44913e2 0x1004417847b074e 0x1e543ae8729122e) (w 0x208c3ef884f093e 0x8945144b518f92 0xb2c10888649713 0x17ec16a8607046a))))) (q (q (q (q (w 0x23d45c248658c86 0x227c24f88650dda 0x1d74394882f074e 0x208c427849f0f2a) (w 0x13d448b8b750802 0x1f7c0aa884f1082 0x88c49d48658f92 0x70c005489f896a)) (q (w 0x28a4244827f0916 0x2192244c0fd044a 0xe7442084f516a2 0x1b2c2598afa873b) (w 0x76c48a448b913e 0x158c2b289f901f6 0x219610e8b890916 0xe7627a840b0739))) (q (q (w 0x1ad414586a116d1 0x24ee28f84fd1112 0x12ac09b8a4f0d51 0x215c31a893b036a) (w 0x1d74394847b074e 0x213c5ba849f0f2a 0x24ee42088470aae 0x13d449d8401105d)) (q (w 0xd6a49dc8230f92 0x1ca408585cd12de 0x210442385570f2a 0x42c205893a8217) (w 0x13d420f884f073a 0x7aa1cec80514f6 0xa4410381bd02be 0x132e1cf84ca89eb)))) (q (q (q (w 0xc4a49dc07316f6 0x12cc19b870d1332 0x266608b849a92df 0x141e07a89570a0e) (w 0x56e0ad81bb03d5 0x92207cc56501f1 0x3e400641bb8292 0x107207cc4b50e1a)) (q (w 0x126c095810f1126 0x2a8c407410f92ae 0x155c2ad87890ea2 0x11cc28f8979140a) (w 0x4ae36d88d10776 0xa440af82170481 0x101c0ad86ca8493 0x14e427a415b837a))) (q (q (w 0x163c28388e6883b 0x11cc20e893b0b1a 0x3ec0ed441d873a 0x1e0c44086cb01f2) (w 0x24ca07cc96f087a 0x1b7c350867b129e 0x81c0ad80f9123e 0x1e543ae87290396)) (q (w 0x20541688841093e 0x25bc3ef839d09da 0x3d41f086ca81f3 0x132c4ab80590f06) (w 0x3e607c896f00e6 0x163c29c810f11cd 0x107407c810f8b1a 0x213c1ce84ed08e6)))))) (q (q (q (q (q (w 0x1fca07cc8051046 0x11cc575853910ca 0x2cda07cc0f9100a 0x1d7416889a1128e) (w 0x155c427851f0f2a 0x1fca0adc841108e 0xa440e5c15f16aa 0x10c19381a8883b)) (q (w 0x3ec36583ff0ae2 0x28dc3628433154a 0x2e2420e8adb122a 0x4ac3548699105e) (w 0x155c427881508e6 0x6a640283bb1082 0x1ad42f986a1129d 0x195c44484fd051e))) (q (q (w 0x214c15243ff8a3e 0x18e41ff441d920a 0x1d5c1b9805d0bfe 0x1ca409586a906b6) (w 0x127c40a87950eba 0x211c20e88410aae 0x56c41181a90fbe 0x205442780f9108e)) (q (w 0x3e61ce84ed083e 0x4ae29b80730995 0x2d020adc22d07b1 0x7543ca875d0e52) (w 0x1b6c44b89f10976 0x127c35682d111a2 0x20ba0d4c4ed102a 0x14dc24581d10912)))) (q (q (q (w 0x1bac2e6854d16f6 0x13b440a81a90d0a 0x6a64118805109e 0x84400182e3055d) (w 0x199c4fe83250caa 0x17c0a785f30bee 0x1b6c44b89f1054a 0x756168849f11a2)) (q (w 0x122423f810f0915 0x208c40a81d1105e 0x1bac2e6854d100a 0x6a43ef81d50d0a) (w 0x213c411849f0d5a 0x1d743ca8841102a 0xe74276841f0e52 0xc32087c4f901f2))) (q (q (w 0x1ec03a878105d2 0x16410382ba8353 0x113428b810310ca 0x1b6c4a7891f10b6) (w 0x213c1e6841f11a2 0x2cc299872283ab 0xfcc06e80db0b46 0x197c3428343124e)) (q (w 0x19d431d81d50c9a 0x17e42f0805d0d26 0x103c3d989170fe6 0x63c2bc85cd0a9a) (w 0x127c35687950eba 0x2ce3ef82e9109e 0x3143f9821d0821 0x2cc376868707e6))))) (q (q (q (q (w 0xba409580f916f6 0x210408783fb105e 0x20141ce84ed102a 0x2cc085884e8167) (w 0x2ce53d841f01f2 0x36e03b80790551 0xb6a059c0b31009 0xf4432a40dd92da)) (q (w 0x1f9a07cc8d111aa 0x2784552410b874e 0x170c436895b0226 0x43e22d88b700fe) (w 0x756219895f086d 0xaa62c7899910d9 0x2dca15dc22304f9 0x4bc41843438446))) (q (q (w 0x4bc412439d905a 0x2cc38f43d19042 0xffe25a814687e7 0x113a20ec1c5028d) (w 0x2d1a226c04b0d2a 0x26b42df844f8736 0x1cc2e48455053a 0x2c12244c45510be)) (q (w 0x2012245c055042e 0x122c40244cb852a 0x2cc1f984f10912 0x21ac4d681ca8913) (w 0x161c54e41cb88be 0x16424883550866 0x171c279815f02ba 0x2cc1f985c9136a)))) (q (q (q (w 0x132c05984f316aa 0x12243f983f30396 0x17220e5c0b309e6 0x105c278448990be) (w 0x2b84402448b8166 0x117c57085c48997 0x13b60de840688bf 0x1cc22784cb0b91)) (q (w 0xfcc22a80b309e2 0x11fc5a58804889f 0xa0c22644cb8782 0x2b445788d51256) (w 0x17cc5bc85fe89eb 0x1aa435f857d03fa 0x1764169855309ea 0x13d6056849f074e))) (q (q (w 0x1ca42db841f1046 0x145c3d987950eba 0x102c417885f0206 0x13c4227853d0996) (w 0x72c3ef848b07e6 0x113e42080b31096 0x217c23087090b8d 0x29fc451835a88c3)) (q (w 0x1ad432186c705aa 0x11cc21983190f2e 0x21042a987950e52 0xa1614283a7108e) (w 0x1b9c107821108e1 0xd6a238c3a70bca 0x184c36380e107d6 0xd8418c87970d6a))))))) (q (q (q (q (q (q (w 0x11c42e48ae10736 0xe9c27a85d90596 0x1ca42db841f105e 0x154c24f87950eba) (w 0x115442385191082 0x1ecc2058823015a 0x113c03988050802 0x122c42581cb0fbe)) (q (w 0x13c4279818f07e6 0x21a409240e18166 0xf243658411170e 0xd6e2d385ab078e) (w 0x1fcc1ad828508e1 0xe9c27a85d90596 0x13c420f8401105e 0x1ca42db84f3031e))) (q (q (w 0x210424f87950eba 0x26d442588470a32 0x1154059844f01c2 0x1f7c41180ad07e6) (w 0x102c24587b30396 0x2a92059c0b309e2 0x26b41ae835501fe 0xeec2e385c3052a)) (q (w 0xf1c37440e188b6 0x143c2d4827e8397 0x20644c98808850b 0x6a43bc435b903a) (w 0xe6e1a9843a8353 0x75602a835f03a9 0x2a221f5c9390b71 0x1b721f9c00b001a)))) (q (q (q (w 0x129c3a94411866a 0xd261a4834c889f 0xd360f2811300b1 0x20ba238c3830675) (w 0x424226448b9412 0x132e2ab881e889b 0xf62278c5571021 0xb44586444d889a)) (q (w 0x1a7444c896889e7 0x20043fd82d10e96 0x259a27ac7f70ff2 0x1aa4226c8af089a) (w 0x26c26385210a46 0xe9c1748b2305a2 0x21243968799102e 0x267c3fc84f51062))) (q (q (w 0x2cc274841f0806 0x13d6059840d0ffe 0x16b412784b31699 0x96c39e821516c6) (w 0x46409c80388a43 0x27c0a488ee8233 0x148e16882430482 0x19dc44b81bb07b1)) (q (w 0x148c10685ed0d3a 0x46434541bb85a2 0x106408cc3c9078e 0x148612d85210a47) (w 0x1f8a2abc8af14b1 0x13d405984eb0a42 0x17ec2248b8489eb 0x2dd414386791142))))) (q (q (q (q (w 0x1f3c4a082e905a2 0x1fe458887410fee 0x1c2c3ba87fb0f76 0x100c275849f09ea) (w 0x2cc20680b309d2 0x2c9a27ac7ff100e 0x23222b8c149013e 0x14ac22644f589ea)) (q (w 0x264c4a386a90a5a 0x201a226c3a705a2 0x78412344f589ea 0xa9c263458783be) (w 0x16361af854a854f 0x20c422685531099 0x1cb43cc884d102e 0x20844a288128b7f))) (q (q (w 0x2c2c4d045f9905a 0xe7409783d11026 0x13d627a87fe8c77 0x1a7a040c1ff0101) (w 0x2d5c0ea464d8a32 0x170c4d6835506b2 0x7562e884551296 0xf52333c4f50166)) (q (w 0xc54104469394ca 0x45c21b849b066a 0x26a414f85470226 0x252c2e182a903d2) (w 0x13d433385d108aa 0xde424d40b38166 0x44c08b82bd086e 0xaf62fc883e8553)))) (q (q (q (w 0xc5624f82d10d25 0x44604881110181 0x2c0425d854d150d 0x181443b82d11326) (w 0x1621bcc3a7093e 0xa841a644f583ca 0xa860888243048a 0xde2059c0b31581)) (q (w 0x10543fb434d943e 0x1f3c3dd87a3000e 0x96c12f82611622 0x100c05987f90fc6) (w 0x1eb4004880e8167 0xde641487d90f86 0x1e8c2fcc0070fed 0xf4440e46058f76))) (q (q (w 0x199e12d85b487a3 0x1a5605988c90ffd 0xd361d3849f0699 0x16d234ac695100d) (w 0xaa414f426984d2 0x252c2e181e91352 0x1a5414fc45503aa 0x1a661aa85468553)) (q (w 0xaa634a85d10551 0x126c20a83350411 0x217c0898117086e 0x7544a585c31352) (w 0x2cc15485d108aa 0x7a402640b38d2a 0x7561fb89da809b 0xc82104c27116a5)))))) (q (q (q (q (q (w 0x1bc19942a9867a 0xcce2d386208643 0x1d8a0e9c33d03a5 0x61417d43f7896a) (w 0x1886258895885f7 0xd5a34ac3c716b1 0x3c1f9435780ae 0x1b1602b8ad887e7)) (q (w 0x2282365c5a916e1 0x14c28342ed85da 0x6650280188a0f 0x174c14d890d15c9) (w 0x1b2e11286ca8537 0x201236ec3a913c5 0x13ac2ca46e78166 0x1c3627582688dd3))) (q (q (w 0x1f923a5c1fb13ed 0x13bc561434d869a 0x1b4600686d08ea3 0x2c007800d0d71) (w 0x2c00786d08d73 0x10e404c86fc8da3 0x1ba610286e88133 0x176c19282c5055d)) (q (w 0x271c2f088570cda 0x84445786ed009e 0xbb43428687041e 0x1fdc17481d115de) (w 0x1c2c3a08807082a 0x2d744a9404f8eea 0xb1628b87f90a6a 0x21f416286411005)))) (q (q (q (w 0x10543fb81d10d12 0x13c22a85d10b86 0x1fec58887f9083e 0x13e3ff86e708e6) (w 0x13e027849f0ffd 0x16d2162c16b0599 0xf5a277c26509de 0x46404c46418cf6)) (q (w 0x2cc241825b0832 0x171c4d68883053a 0x2d0204cc5d108aa 0x112435686db0e32) (w 0x1fdc0e888750d0a 0x1fec3a08807082a 0x1ffc24f87750e16 0x1b9c04c87e28dcf))) (q (q (w 0x1f3c05987f908e6 0xcdc0e280648133 0x1b9e259879a8167 0x1bf62e6854d113d) (w 0x874127892904a9 0x1d8e19b83128ea7 0x282a22fc45f0b85 0xbac254478991ae)) (q (w 0x1e6e10e824c8953 0x231241fc1db0391 0x1634442485383fe 0xe9c46c454b8a96) (w 0x219633d892a8b1b 0x117a442c66f04ed 0x7a42a5446188c2 0x224e0f482a28a97))))) (q (q (q (q (w 0x1ee2450c1e502d1 0x214e3f787f110a6 0x1fbc3f8836b0f71 0x87449847b98f9a) (w 0x2d8c0888278916f 0x87441082b3052a 0x10ec4a184349193 0x16e428f84cc91b3)) (q (w 0x24561118a3a91df 0x1f6a494c0d31269 0x7c409649318a3e 0x1802499c59d0b26) (w 0x24e639087550f1a 0x1f8249dc4cb1039 0x233a4a1c7d9150a 0x251637985ad12da))) (q (q (w 0x126c5b684190081 0xa6457083591106 0x174422a894b08be 0xb3402a82a286b3) (w 0x194059813f165a 0x3344ab8a49024a 0x9fc0ed8b8904f2 0x3ec035821d0ea6)) (q (w 0x1ac036876288bf 0x2e241f080648ec7 0x210a4a3c76301f6 0x1dfc3f645bf8b7e) (w 0x25661ac845f0eff 0xde1f08037169d 0x2d3c4adc2610e29 0x1f524afc5ab1672)))) (q (q (q (w 0x2e24172496990b6 0x245610e86e7122a 0x15d4449825b0a45 0xf844e280f50862) (w 0x24541e482e50b4e 0x148e10e83590dce 0x97c12784190e29 0x1a7c31d87c28aeb)) (q (w 0x16e437086830aea 0x10ec219843d057a 0xaf65a28b15057e 0x9fc12a895b0f35) (w 0xb940a281430aeb 0x107c1e885bf057a 0x148c06e8359043a 0x15ec59741459336))) (q (q (w 0x1b840b586c70d06 0x79458d83430dbe 0x1640dc82770502 0x257c1c5838d072e) (w 0x2d1410e843701ea 0xf1c17f83c90b4e 0x1d4c180879a857b 0x87413f81bf027e)) (q (w 0x10c421582bc8603 0xf2417283c90602 0x15bc58a8145078e 0xf442df89590a46) (w 0xd643bf841f06b2 0xaf64ab8ae8828b 0xc063d6812f0f61 0x1fa21a1c39d1051)))))))))) (q (q (q (q (w 0x10b401b410b8216 0x8744cd8a3f0dce 0xde0a284830902 0x25a20eac1d50d29) (w 0x1bb437586c70db6 0x744408438b9706 0x11821cbc81f107a 0x2b44172439d8ba2)) (q (w 0xe7401b8509096a 0xde10e81450dce 0x232436785e506f1 0x10e412a817902d6) (w 0x874241848103aa 0x1cdc14a8473168a 0x1064570835515a2 0x5142e885c70b86))) (q (q (w 0x8e41cb4179806e 0x96c35086870db6 0x2e0c1c586ed0dd6 0xf4458a83430b7e) (w 0x107c10e803702f2 0x1dfa01bc14508e6 0x1f920bcc037073a 0x1a843f787f114a6)) (q (w 0x5e401b869b0fce 0x76a01bc14508e6 0x11544ab877f043a 0xde0a280370852) (w 0x23120a2c687072d 0x13c04c41798a36 0x2c5a01bc037009f 0x261435783690cca)))) (q (q (q (w 0x129c01e8793054e 0x1f2c3da83a705d2 0x1d8440b88491646 0x20c441288430f32) (w 0x6dc52480668133 0x273211cc783037e 0x47c0208435022e 0xd542c940418936)) (q (w 0x125c24c8253165a 0x251c06b8577024e 0x13ac1348ac51712 0xdc07d806d0baa) (w 0x6ac0c68276822f 0xdf40ee81e71126 0x10422b8957040e 0x29ec08b8a190732))) (w 0x13ac1348043158a 0x17544d280370baa 0x117806e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,9445872513348911407301),(3,3136315827835799674905),(4,3210116314929519992857),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,59152836567704570843141095777907113990),(13,145140366901257),(14,762654483180670908251236433944),(17,195717969240100),(18,3136315827835799674900),(19,139104932954332),(20,116561655931074),(21,106663500726279),(24,196819494387719),(26,11275534473),(27,75264487744114371891724488),(28,106663836401810),(29,109414427410578),(31,1513254010252525640),(32,633892403614657107779904585880),(33,13423018121),(37,15089778950057228369924),(38,15906611389),(39,9187514497032538194106),(40,1711436585126027349),(44,13691617436),(46,222656339247110),(47,1711436583582212125),(48,38884584360816418470547967686751215684),(49,208915598581789),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,106663500726277),(57,129758010237125),(62,563012082405703748),(63,1153060609002922204),(64,62129588387881),(65,117269973957713831009583108),(69,7768472397363775633364575540346884),(74,106663500800151),(76,41875428520589207912293734717577986160),(77,495455339551440964),(84,11363757328497979400217),(88,10182836931263069331474),(89,71032472490597288967921810),(95,851279295821291666),(96,954848893111279762),(97,954862087519273109),(100,2877800174535338754054),(101,873798943896707223),(106,963857191877664914),(107,963870386017198226),(109,21475328017),(110,1053968770736283795),(112,1153060607526346933),(120,209464213725252),(124,15385025956970049716260),(127,8117553796212875280533),(131,7017946483096951631759786144563206),(133,117661972742227),(134,130869614444426742494085140),(135,1153060609002791125),(136,116558635663509),(139,41376886872725920455822582253952024745),(140,66196510993748888892383384),(143,10805797016),(146,66499000716590270525923474),(149,1085496718450712781),(150,97318457409704),(151,8389533799),(160,819753550150434983),(162,1042416243725194794257456283735),(168,534975057619179537808024170889405196713988),(172,1541591888941272553707278082113540),(173,102761830983068566870712357),(176,1720503715952509022),(177,94569275629730),(178,98967322140834),(179,98967590576290),(180,98967590600869),(183,161630893957154),(184,161635054706722),(188,563012083009699888),(195,819750800968704162),(196,1035923583082487970),(197,1035927981128999074),(200,229253677752355),(202,1677910021),(203,1333127614860410916),(205,10920801276951391404057),(210,614090803816416128958354473145),(212,1477298338944311313),(214,72544109294885952004866184),(221,56826302738912110654931017),(224,1040455772025528495),(227,8781708641010212880551),(229,1058466322244468931),(230,163830521225250),(232,12618036868861838139465),(233,1486240109874995269),(234,67405695067792644628529304),(237,102816283992218),(256,1085495069048692899),(260,103915862605979),(261,571995401465880107155968999574),(265,1787957642791239698),(272,13020618931),(280,4612100382582012002324),(284,8191345281054136459435),(286,33249408106556520653201430),(292,842274297536159913),(297,75264524592566522634387615),(307,616558219569349973360910762130),(308,1153058409375146137),(311,1720507014755827806),(321,169328347815956),(322,8781713157802973020314),(333,16980517045),(334,1153060608600146101),(335,77380587629362529189978298),(336,623985859731288791164556370072),(338,208915598319661),(340,1486237360290619461),(341,1085496718383702214),(343,126034132625999394608021571),(345,70729982677683359057821780),(346,9187564044324886380741),(349,846779545692692634),(350,8670969634171383144620),(354,136901480063015),(358,136901480063142),(359,188186834760201105790816354310),(362,231452701007907),(363,1860118603204313182),(364,1035945575865450695),(365,124258908332179),(366,116561924391109),(368,188022595969046),(374,56630687973455),(375,12027664488512367419458),(376,12027736546106405347394),(378,1085494517682479270),(381,8523364145387386757278),(382,963883583378350274),(383,1035945575462789314),(384,1080990364607684632),(385,195721459228708),(391,101561870416186148748034056),(392,128107333427397),(393,67103463590368790980288686),(394,3800443657084633423922),(397,2170443156254699366842490708606980),(400,932356736383549611),(408,68312389428000567644946627),(409,1076480721626194084),(415,12765570287405265166362),(418,1531271707766693965),(420,195719647174733),(422,5192893615758840236812736530128946),(427,102816485318804),(428,1139547609822355643),(429,108207347321670099442450516),(434,3023205),(435,831994842449396930543895257113),(437,508967238213476393),(443,1657386792527847503),(445,963885232645791938),(446,9445818463007429746864),(448,918837140468940970),(457,139100771754138),(458,1513271052884099148),(461,8191349784655307579546),(462,1139547610694770875),(465,127005875265686),(472,8376890210369199483113970046386180),(474,14647124667723489001476),(475,846779546229645475),(488,1135039062929473620),(489,93090719587568061463805988),(495,3984938119419493163028),(496,129205166956698),(497,15385080012813586153514),(500,486442641329258546),(501,1711499812279394396),(505,8855364992571938938989),(506,8892402620649734488262),(507,8892402629444485013660),(511,8670771448846790983843),(515,986391685037899923),(520,8781708649257691111597),(526,71032730672951778725888163),(550,20605326119329350472211445822240456708),(551,13355951675504417628234),(559,5111783783781211034827490363629727),(561,14832804012),(563,8117526774615245340820),(566,1153060608667197621),(568,1076488967493869762),(574,3505286745255512768518),(580,1139539913106489500),(581,15533275520425351880754),(596,1612349146651091011),(597,1612349146650714147),(612,108207494832516212732911654),(613,1053958868487168084),(614,14020579437296499900508),(630,8670956106328527184019),(631,1153058407294869673),(632,1053952271417401416),(633,881484038617951225741583229001),(634,112162870960284),(639,7343049350197241128486661276581930),(640,33249260510085932840034377),(643,633896937639896501698201870493),(645,954862088324022309),(656,75264303227130188523806888),(673,138554573168874),(674,8781708649255543390378),(677,76171182140350540895723674),(679,13577312604388932247593),(683,1878082963934691396),(684,1612347497383649359),(696,828762948897120277),(698,75263528319747961392545958),(706,8892407134145973289120),(707,815249400968618132),(709,136353804877907),(710,3468402264857574424596),(722,235302065684530),(728,64079857656643871470452887),(736,27808430103906765209223188),(747,14351864145614343290884),(748,3984938119419493122068),(749,14499438098204019703812),(750,1769969080590188548),(751,14794631044877875544068),(752,224855362502662),(753,8781713157805590405283),(754,58830785069094),(755,1531274456948449353),(756,12544168821175697711129),(757,3547445),(758,227055728476210),(760,3318025),(761,14315015698961427202052),(762,14499483139698522718212),(763,14610163604140780027908),(764,60453153552377930548846617),(765,1896052830545289252),(766,129660688624812113319378964),(767,213860246224902),(768,23576857585758250599497732),(769,217708536922118),(770,60453153926215184675389493),(771,231453774987314),(772,25636249679),(774,9445872513348911407290),(777,3449113),(778,3514649),(779,2793753),(780,1896084169847906345),(781,3219739),(782,3514711),(783,3514715),(784,1071983718196240547),(785,1896074820777844772),(786,1139540462862295221),(787,3252519),(791,3449129),(792,3481897),(794,3219755),(798,3383643),(800,1896066026362781716),(801,3449141),(802,8892402627248079167657),(804,1044962122310475815),(805,106663500726289),(806,1657386792662163497),(809,3416411),(810,229254751731762),(811,163830185680935),(812,32644613074284487991795737),(813,3252551),(816,3449161),(817,3481929),(818,3514697),(819,1153058409375260853),(820,3219787),(823,11476992165),(828,3615976216347537866788),(829,3449173),(831,4612194975768654815305),(833,3481969),(835,3449175),(837,7822248250201748045976),(838,113262181335198),(839,873790697559441448),(840,563009334230417468),(841,3615976216347537866802),(842,8080624277068138659990),(843,927837191354384408),(844,1080994218401947820),(847,1657386792662171689),(848,3449189),(849,1657386792527724585),(851,3615985224646304251954),(853,1058467972988494019),(854,463924643997802569),(856,3383659),(857,3416427),(859,3481963),(860,927851486079336520),(862,3137905),(865,8781695141208057520291),(866,9445872475962764271764),(867,3449191),(868,616558220159672806966648078482),(869,8855491124700003131571),(870,1135013769598091388),(871,579420623739227657459282935914),(872,954876382378442836),(873,963883581633183830),(874,128657827389637),(875,75262569062031781549850772),(877,3416445),(878,8458039655824619292934676299251718),(884,77380440019383342457020585),(888,23019241566),(889,6789217068525479542932),(890,970644126849359521332597170201),(891,968374537346662553),(892,1878051627987542084),(893,76171182144862937689981130),(894,1720504262822486110),(895,210014304976975),(896,210014103625815),(898,1540287703517159497),(899,8707854108522142318788),(900,1139541013624758459),(902,1153058409979125913),(904,1720437187243892823),(907,8781690634857503539346),(908,25502392365),(910,8485961683954439651356),(911,138555110064358),(913,4612172440176049930260),(915,8781713157805590323373),(917,1062978720179380399),(919,118209849516179),(920,113261375971486),(921,124259109609619),(922,1071984270166769859),(923,1004420374849577106),(924,129206912049330),(926,129206710608035),(927,131957099831405),(929,195720318378052),(931,995415928333623469),(933,9445818464107208777777),(935,1153060608599883932),(936,1153058407294886057),(937,75264118615558319829631126),(939,196819762864166),(941,8892402627248079315142),(943,8892402629447102578844),(945,8670969634170376511647),(947,8781690634858308944030),(949,71939646596776409353871518),(951,10920981438528873594905),(953,60453006158586371015090258),(955,1035941175671111782),(957,127008827916394),(961,999920078253678739),(963,508963389050601522),(964,1860038328989687830),(965,589329282504779927391449628818),(967,227054990278735),(971,1630365194897940554),(973,102816686727334),(988,8855491097761028571246),(1002,886437612311621326649788104756),(1055,70729060331475776753123482),(1064,8523301092793580413097),(1065,8855491097760222773342),(1066,187475122028636),(1067,215509513666566),(1068,23576488605835282576621572),(1069,208915598770229),(1070,208915598811189),(1071,139104127639708),(1072,279798025736104218375938424836),(1073,8781708649255677542556),(1074,15532572889063621042201),(1075,1612350796187099174),(1076,130305752391836),(1077,139103053766828),(1078,139104396091548),(1079,3615971712746970824724),(1080,1878051627853299732),(1081,129208120131762),(1082,3800452668132514504777),(1083,3481957),(1084,3984938122718229372978),(1085,11363577188362316185625),(1086,3481959),(1087,846779546028318874),(1088,8191345281054270775475),(1089,140754468577483),(1090,846779546229604517),(1091,130307833176236),(1092,563010433741979690),(1093,563010433742094389),(1094,1630371791967707210),(1095,1630365194897940522),(1096,1071985917487964323),(1097,1135037410910306460),(1098,195720318345252),(1099,1603335349118509092),(1100,3383655),(1101,1121496924677259414),(1102,1540287703517159503),(1103,130857655820451),(1104,103915929796773),(1105,31133049908319793159733252),(1106,195719982514212),(1107,13208364209366475857993),(1108,3023129),(1109,3383679),(1110,2924853),(1111,3416405),(1112,842270998061670554),(1113,27808430166957159992410132),(1114,2924885),(1115,842274297670394025),(1116,3514709),(1117,136901480063126),(1118,12544177830023884349465),(1119,9445818464107209810096),(1120,68726724927529),(1121,186922815889413),(1122,508966138702184496),(1123,1121499123834757270),(1125,574474002033319329247253520538),(1126,103366643851418),(1127,4300326452619072284963998948040850),(1128,3416421),(1129,1607825203843858440),(1130,3416373),(1131,3383639),(1132,70730351788228314702299290),(1133,2924841),(1134,8781695141208057634985),(1135,196820165517350),(1136,196819494158374),(1137,196819964190790),(1138,196820165517382),(1139,132507057873052),(1140,3121493),(1141,3121461),(1142,9445872493556225515707),(1143,1711496513341857884),(1144,4612100382582012002340),(1145,122610244935854),(1146,210013633888335),(1147,986391134678106259),(1148,8781713157803040268458),(1149,563012083009699932),(1150,187473309761572),(1151,1153058409375244441),(1152,1080995317913739438),(1153,13135613054937746448420),(1154,195720250826797),(1155,131405465313438),(1156,77380144830941916288123055),(1157,16710811720),(1158,16980353196),(1159,70730351788226115544768659),(1160,70126220762173494508462216),(1161,139103053717676),(1163,136351522463805),(1164,3984960641266122113097),(1165,196271215050844),(1166,1135020367473262716),(1167,208915598639157),(1168,1715922041267961876),(1169,1531274456545697812),(1170,208915598762076),(1171,12618036868861838114889),(1172,968387181864665239),(1173,12544200349122673680409),(1174,1040432131183288470),(1175,195720251088973),(1176,1053941277240696884),(1177,77380144848956864553386152),(1178,113261375897751),(1179,1135011022027137180),(1180,8633553650942625546268),(1181,1053968770869878868),(1182,32342566145374960958980166),(1183,74962256307222364193259588),(1184,102266662354981),(1185,1135039062929211444),(1186,38884584355867681218381937495376150680),(1187,1058467972921122975),(1188,208915598762044),(1189,140754468692156),(1190,1477228511432826888),(1191,1603350193397932105),(1192,1121499673590669476),(1193,4058770141606545367113),(1194,1035896640953155644),(1195,14832853164),(1198,1153058409375244457),(1200,210014305083486),(1201,10920801280799883427865),(1202,115460667646115),(1203,1531274456680013892),(1205,1387141674136051732),(1208,11363577184513824161817),(1209,4612194985665668489257),(1210,563010433742258268),(1211,210564866080828),(1212,126038708035597594008600683),(1213,1724940787072729168),(1214,8781695141208057634991),(1215,9445818464106941358256),(1216,124258908299445),(1217,9445818463005818880111),(1219,33249260510085932840009801),(1220,155032951627794),(1221,981902380739748003),(1222,4058707082415333564489),(1223,4169428083102863474761),(1224,1603343596931948585),(1225,1612349146651091017),(1226,8117553791813754970268),(1227,1657393389933281360),(1229,124258908332215),(1230,4612194975768520573001),(1231,15705358435),(1233,3615976216347537907748),(1234,1153058409979224233),(1235,9445872498505571590354),(1237,13020651699),(1238,139101912670389),(1239,103366643867818),(1240,70126220762172394527023240),(1241,116011027480730),(1242,131957302050973),(1243,128655075287149),(1244,1040432681274720425),(1245,981901272838471763),(1246,563012083210747952),(1247,1630397080936497259),(1248,124259512541362),(1249,139100771754154),(1250,129205234262179),(1251,210013902397534),(1252,1135039055815106667),(1253,103366643736739),(1255,188022595969094),(1256,1071985919434211494),(1257,1067481766225600674),(1258,1139539910891815085),(1259,64080853794336300875415704),(1260,981901273375367252),(1262,1135019818724262044),(1263,1040434330609311913),(1266,1531273906789957709),(1267,1153058409375260825),(1268,101167352135703),(1269,1153058409979633848),(1270,124806919282838),(1271,70126220951341722899071142),(1272,1603350193397997645),(1273,10921796606004816060424),(1274,968375087236792473),(1277,1896066026765459524),(1278,14351949740946371952644),(1279,1607814207385141268),(1280,97318457401512),(1281,12101424440460393652249),(1282,23891640325),(1283,1387155418031472669),(1286,127007687352483),(1287,1603340846676647972),(1288,16644915299),(1289,162730472669201),(1290,12544177830024219893785),(1291,14499523693536048365572),(1292,113261912899742),(1293,1261054626854281224),(1294,1080992565509873716),(1296,102815746965651),(1297,16020111946444539477262344),(1298,136355147202671),(1299,196271215050812),(1301,927837192025522216),(1302,230284051237417362433687814148),(1303,927840490963058740),(1304,1544791303614152742),(1305,1603350193733214249),(1306,98966449619093),(1308,72544183293560018309496978),(1310,129206710624419),(1312,1540282755446382662),(1313,1540282755446284355),(1314,1531274456948449348),(1315,66498779337643690846019736),(1316,8191345281054673428652),(1317,112162871140533),(1318,138554371817629),(1320,162731278016529),(1321,1603343596932210761),(1322,202317723713553),(1323,7859159753297432559769),(1325,62129588387908),(1326,1153060609002799291),(1327,117661368910023),(1328,1896077572711030825),(1329,1067457028019355804),(1331,3615944689499939160084),(1332,14056842373115293614154),(1333,1657393389933035568),(1334,202318529044497),(1335,508954592152248393),(1336,12765570287955625025562),(1337,210014103625807),(1338,180333329285137),(1339,8892389116999288766630),(1340,210013633863759),(1341,16980517051),(1342,8539203950212026318532644777803780),(1343,1387141674135920659),(1344,9187518980837935972488),(1345,1540278906216013846),(1349,1724175665335251888982071854546948),(1350,14124447072712326717601454937149063172),(1351,75264229494198190269325506),(1352,616566079173800140566827647142),(1353,954870333856481429),(1354,230905831325756),(1355,245135098992517561557031370756),(1356,1751954682080706564),(1357,596757225156504625426975752354),(1359,127008828211346),(1360,1711436585125978189),(1363,1751961285123244038),(1364,5050909321196418182810300444950690),(1365,139104932823228),(1366,13208364209366475989071),(1367,1058448728716075162),(1368,1531292598890307604),(1369,1711436583985127484),(1370,1139513522209980564),(1371,69519986937908557700677782),(1372,176480005750844),(1373,963866537726501010),(1374,559612373815898078554839335058),(1375,1540278907021344790),(1378,1153058409979240617),(1379,1482931),(1380,119860459299015),(1381,124258908332213),(1382,196271215050805),(1383,9187302806956243468435),(1384,990912328102273171),(1385,9335124487216131555484),(1386,1040456319767822376),(1387,8744603467186022228116),(1390,8781695141206715383966),(1391,33249260510084283572568137),(1392,139101912670395),(1393,1153060609002741941),(1394,1153060609002799285),(1395,6936804533563976655011),(1396,71032583247640519694049452),(1398,8523224525002509721750),(1400,92370051023005),(1401,127008827957394),(1402,127005875413161),(1403,77380144857964063808143528),(1404,4169459615447818510372),(1406,828762947891486873),(1407,12544767872495180750916),(1409,7158138432603315945618),(1411,1139540462862434491),(1412,127007687327907),(1415,127248076626593098325008452),(1416,117661972774995),(1417,1080981572541087827),(1418,138554573144173),(1419,812122518572179546706186141702),(1420,127007687401635),(1421,1711499815500619836),(1422,120410684645538),(1423,120410684907682),(1424,1040455773703495846),(1425,1135035764393869423),(1426,4169450608248899756111),(1428,72544183293560019114901662),(1429,3137899),(1430,8634067138824306417818),(1432,918837140468826260),(1433,1603350194001715241),(1434,6936800029964349243545),(1437,995395035397914781),(1438,15385413319322950934635),(1439,139104395526184),(1440,7707625160090007807352810932060164),(1441,9187528014428355731650),(1442,131957100691567),(1444,3984938120519206076466),(1450,846777347407683748),(1453,846776247694688277),(1455,124258908389559),(1456,927842140230459543),(1457,9187424405246566531220),(1458,1040432681274720431),(1459,1058458075168858268),(1461,8634062630824485150882),(1462,990912328102273183),(1463,8781690634857772048547),(1466,68726389317673),(1467,8523323606392395554974),(1468,1612345298024849487),(1469,1058466322647048373),(1470,8781713157803979710639),(1471,986391134678106271),(1472,1139540462862434485),(1473,1720507014756221022),(1474,8518921544236074624310700983500804),(1476,122060489056403)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472821,get4 s2472821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc0d580f5126d 0x1bc0fa890704fe 0x220413d418d80d6 0x16740fa818d0926) (w 0x81427585d50dd2 0x8e44d98434840f 0x255c026887e854f 0x1fb2103c207054e)) (q (w 0x1754172c7e9069a 0x209444587d28687 0xc641a1881f069b 0x124c2d5820d0866) (w 0x16742a68565031a 0x13ac13480430dd2 0xd321a1c2050baa 0xb9440e881f0996))) (q (q (w 0x16ac10684330632 0x166c249823904ee 0x6ac0f3895685cb 0x224c17289070b0a) (w 0x3d408f834311ce 0x10c5628a7b040e 0x1bc2ea84eb04d2 0xdc08b820500d6)) (q (w 0xb964ab8a48840f 0x5cc0af8b8900ce 0x81c13281af0362 0x9a40218117040a) (w 0x45e01b85d509d6 0x6ac11181e702cd 0x166c2ce8907031a 0x13ac53d85d5091e)))) (q (q (q (w 0x57e10284830902 0x57a0b9c48f0b35 0x12042418a190086 0x2b142758269022e) (w 0x166a0afc0370baa 0x9940d7848f03ee 0x120c50c820502be 0x9a402181170902)) (q (w 0xdc2ea84eb158a 0x1b44a38576822f 0x75c0f0827682bf 0x7842ce418d825a) (w 0x272c1cc88930546 0x1d4c0c4873101ea 0x17545c480d504aa 0x28ba0d5c45f043a))) (q (q (w 0x1b4c35c86d10012 0x1ed20d7c6971456 0x205c3f087cb0012 0x6aa004c831104a) (w 0xdc53d81170832 0x6ac13585b48357 0x45c01b85d50832 0x29340f382668357)) (q (w 0x16545258b7b0a92 0xd5a0d8c21712fe 0x10452689570182 0x28641cc837d0ac6) (w 0x2e240c681b102be 0x199c10b811714f6 0xdc2ea81ab11fe 0x1a1436d8b408183))))) (q (q (q (q (w 0x21d40e886ad0892 0x1c4015864b093e 0x1ae4368877716ea 0x2474515800d0da6) (w 0x120424188f30016 0x1344e5402b88e6 0x95402085990312 0x6340d780d50732)) (q (w 0x175410e841908be 0x2cb2038ca7b1712 0x125c129859906aa 0x106406b81270932) (w 0x2e242ea80fb128e 0xdc53d802b00e2 0x141c47341ab822e 0x3417f83f48363))) (q (q (w 0x7464e98869002a 0x267c168810b07d1 0x10620c80408217 0x74413b820d0215) (w 0x1f943f38a4d1126 0x17542cc85170362 0xe6450c41b18056 0x75c13d41b18362)) (q (w 0x3ec0d5812d03c2 0x1b7c26641ab822e 0x42c168851f161e 0x1f943f38041087a) (w 0x6340eb820d11f2 0x4b40f1859103c2 0x1c43fa81ab0362 0x45c01580c10baa)))) (q (q (q (w 0x622038c03714f6 0x266c06a82550286 0x1fa2085c21d0832 0x13cc35288b912ce) (w 0x158c3f287e705a2 0x1d1c08587f51432 0x57c020843d12ae 0x17545c480710b12)) (q (w 0x29ec08b802b0182 0x169c2874071806e 0x2db459684350166 0x2512059c0fb0f06) (w 0x464345899b027a 0x85c20c852104b6 0x255c4348b6c8217 0x76c13f85990526))) (q (q (w 0x3ec10b818d119a 0x79c36441198baa 0x1664229845712ae 0x4645c4818d0082) (w 0x99a08cc2170baa 0x255c33781bd121e 0x3ec059827d08ae 0x163c50c8a4b042e)) (q (w 0x30408c839f0732 0x1c40858a7b0056 0x1b22059c037022e 0x114c22b8a4b110a) (w 0x16240af8b890082 0x30403882170166 0xdc53d85d50056 0x3d4449402b822e)))))) (q (q (q (q (q (w 0x9dc13f859500e3 0x35412a81f303de 0x175410e84191712 0x102059c06b14f6) (w 0x17542cd820312ae 0x72c03340c180d6 0x272c0c54119913e 0x80c2ca81f91126)) (q (w 0x8e415380f500b2 0x2cc53d85d50926 0x45c01b80c1073e 0x8740c540b38056) (w 0x7e402689cb04ee 0x255c0db82030b32 0x50e03585d50082 0x204426489790d51))) (q (q (w 0x57e407880b09e2 0xd6a0d5c6a109e5 0x1b1c0d5881d0996 0x10f40af85bd0dbe) (w 0xafc13b84330502 0x5ac0f9817f096e 0x35434a82551336 0x45c10e84190012)) (q (w 0x2e24015806b00de 0x16ea004c03714f6 0x62c4e58281136e 0x23ba0afc23903f2) (w 0x6ac36f815f087a 0x243fa87e50fce 0x50c2c883110232 0x45c01b8a7b1712)))) (q (q (q (w 0x2cc015806f05b2 0x2ce10e85748013 0xb7407a8a210231 0x2af20afc53711ce) (w 0x101c2d485ab0446 0x224c1aa835d04ee 0x80c0af8a4d0a92 0x5fe2cd859303da)) (q (w 0xad414280fd0231 0x4660e1812b02be 0x9dc13f80710b31 0x1cdc12a81f303de) (w 0x87420c81d501ba 0x1ac0378a7b0baa 0x5840d586ec80e3 0x1c43fa87e50fce))) (q (q (w 0x29ec2ea817f0232 0x1bc16c8117006e 0x123c00484730056 0x17540b940098012) (w 0x1fb44db895280e3 0x1fd43f287e70fd2 0x15940fa81f70166 0xdc53d80090a9a)) (q (w 0x255403040098056 0x1f943f382d10fd2 0x57c13b82810132 0x166c2c9847303da) (w 0xb642ea85790182 0x19bc133406180de 0x233413b80f501fa 0x23fc0304099842e))))) (q (q (q (q (w 0x292c1cf82170baa 0x2c8c28040618132 0x20c44128843102e 0x25540a286ec8167) (w 0x1f9c16887e902c2 0x267c059c0b30fca 0x50c23980610232 0x2641408a4b073e)) (q (w 0x47a030c06f05b2 0x29ec03040c18832 0x45c004810b0056 0x11cc0594061806e) (w 0x292c1cf84530082 0x7d44cf82770502 0x85c08580610aca 0x45c015806b0012))) (q (q (w 0x2601b8a7b0baa 0xae2408483035d 0x6fc1398b6b0871 0x26004804e806f) (w 0xda020c22511ed 0x1f3201bc9570676 0x88c033404f90b6 0x22030c279080e)) (q (w 0x2ba2004c403082a 0x22da059c05708a6 0x175438640dd84be 0x37449a88c68217) (w 0x13541c384d6822f 0xe0c1bf84d28233 0x135c48384d28257 0x51612f89de8287)))) (q (q (q (w 0x9342b982611575 0x57e0c186210746 0x136c3c5813f16fd 0x4fc5bf8adc82c3) (w 0x207a0b9c4d50302 0x15cc554417f8aa2 0x227c2b6800c8303 0x9dc1b084f48317)) (q (w 0x8e419980f50862 0x16b40b08573054e 0x243658a390052 0x134c0fb85728357) (w 0xbdc19841af89ae 0x50c15b803a8363 0x72e219843501f6 0x74601c803b09ad))) (q (q (w 0x7420ebc3c905b5 0x28e20fcc3c70792 0x243a102c3c70792 0x15ac44842078736) (w 0x1544ee4239866a 0x3f4103878284a7 0x1d8c16d8064840f 0x9ee00481f904d3)) (q (w 0xcdc007856d0df5 0x2cc13d8b8903a2 0x9ee1ac800903f2 0xa1638b83370df5) (w 0x28ac1f98973002d 0x15b4517891d001e 0x1caa142c2850a9a 0x1e0c276800b009a))))))) (q (q (q (q (q (q (w 0xaf45658269050a 0x9ec27283590166 0xa0404c40b38012 0x25cc0ff8a2f137a) (w 0x1943478b1d0a52 0x9a62a683c70792 0xf2438b80170d9a 0x9ec27280b3078e)) (q (w 0x22059c3590012 0x62a13dc2231612 0x2ce00480b3128e 0x20420c5c5cb04dd) (w 0x16b2142c8130aa2 0x5940f582938412 0x2b2c0f7817b0a86 0xa4a0bdc1b700d6))) (q (q (w 0x8bc3e6429380d6 0x1fd42de86df0c86 0x1f6c52987d0845f 0x1a8414387dd0fa6) (w 0x8bc3fa85b90dbe 0x7ac106821d0292 0x7e4565829304ee 0x7c44ab81b7087a)) (q (w 0x150c58a800909aa 0xc4c21d817b06b2 0x72c15b82f312ae 0x7e40d782070076) (w 0x5ee05983590012 0x22ac0c5888d0fdd 0x16f437086d90d6e 0x10ec21e83190fea)))) (q (q (q (w 0x16b410e82711102 0x6de1ac80b30502 0xadc4ab887f0301 0x81c51c843b086a) (w 0x7ac15b81c08303 0x15f20e0ca490866 0x22ac37086830316 0x7ec3f885b90db2)) (q (w 0x70421e895703d6 0x60407d82751652 0x6dc2d6821d0fea 0x2b2c0b28543162a) (w 0x81c51c817b09ca 0x8141ac80090166 0x9ec0bdc0b30012 0x6de20a82fc8303))) (q (q (w 0x5ec00a80b3035e 0x6be0c080090782 0x706111813b04ed 0x1b84341857b0fe1) (w 0x57c1c687f50b76 0x136c4ab854d0356 0x88c008813903ca 0xd640598543162a)) (q (w 0x240d784e305fa 0x6041e0817b002a 0x15cc0b0415f8502 0x440af8b7700d6) (w 0x138c17e80b30446 0x5ec00a8009035e 0x9f20afc1810782 0x1ac07d857316de))))) (q (q (q (q (w 0xbf40af81c116ee 0x2cc00481af09c6 0xf040bd8223002a 0x14e428740b38302) (w 0xf040db415f837a 0xaac0af82bd05ca 0x49a0bdc4dd0ac2 0x504085849701ae)) (q (w 0x15a407d85ad043a 0x100c269814309ae 0x7e40bd82070396 0x35e00480b309ba) (w 0x137410184931211 0xadc06b41278baa 0xb940e581270626 0x5ec0fc820703a2))) (q (q (w 0x35e00480b309ba 0xf0420a82fd1195 0x80400680fb11b2 0x5ec06b80150446) (w 0x2ce00480b309ba 0x104458f89570865 0x35e11c83350ad6 0xbdc160841505b9)) (q (w 0x10ec22980fd00d2 0x2cc58f812b0866 0x1b2c2d641278012 0x49c2a180730362) (w 0x2cc58f80d706b2 0x49e13d80738012 0x204a0bdc17f1041 0x5fe3d887c7000e)))) (q (q (q (w 0x1ee20c0c8211626 0x16ec36c88ab0316 0x62e1408b150fea 0xa40c587071495) (w 0x272c2158543082a 0x5dc0c1813f04fe 0x35c1ac81190256 0x88c00a80090166)) (q (w 0x255a014c12700e6 0x62c4e541198e8e 0x10c438380588317 0x9dc13c81b901ea) (w 0xe0c26d41ab8446 0x51c139843706fe 0x88c0c581ab1142 0x150c00a8b4309ca))) (q (q (w 0x4641ac80d70052 0x240598073024e 0x60c2d9879a8317 0x2403980290316) (w 0x6ae19387068317 0x62c0d58a4b0131 0x13945a185430232 0x2cc06b83590052)) (q (w 0x49c03980150012 0x1ce0c087dc8053 0x255c24d80c1086d 0x4ac2cd859303c6) (w 0x13742ea85670732 0xa600480b30052 0x2c0a04ccb8900d1 0x2641038af30072)))))) (q (q (q (q (q (w 0x12c425785a90b4e 0xa60048029095a 0x16ac58f842d1161 0x16b44cd81408073) (w 0xe2426984e50072 0x240378b21070a 0x1b6c02740398052 0x11cc3fa826f0dd6)) (q (w 0x13e0148b151596 0x2660f981f509a9 0x1352059c2d70db1 0x13a060c1f103de) (w 0x120c01c8b2901ba 0xd82027c0090052 0x7ac07a8059091e 0x2c6c21e82810872))) (q (q (w 0x11cc05987f50b72 0x266c2a18b150052 0xadc060804f02ca 0x264020803b0562) (w 0x120c0a18acb1652 0x13e00480390052 0x120c479800b03a1 0x10419b803a81af)) (q (w 0x13c2b681c30a2a 0xa4241814301ae 0x9fa01dc0090072 0x2cc2dd404f907e) (w 0x2c5442d40d78fea 0x266c3e687f50166 0x2ce0148acb08e6 0x5c2a683f312e5)))) (q (q (q (w 0x28bc3b3891d1456 0x46624188f30016 0x10bc19b854b00c1 0x1cac2b681c30a2a) (w 0xe401480b30232 0x2401d84e51596 0x9a201dc0091632 0x1c5c366801709ca)) (q (w 0xf1c01c800903f2 0x9fa030c03b0792 0x2a42059c00d037e 0x9fc1f0813f0ae6) (w 0x10b403080b300d6 0xec2d583c70782 0xee01c80290012 0x2b84104832b0871))) (q (q (w 0x28e42e884551296 0xe7400481d70b5a 0x18601d80290906 0x1841e3839d1471) (w 0xee004803b03ae 0x15cc0b98a8f02c1 0x10b4059806b07c2 0x541118b091382)) (q (w 0x2401c81d70076 0xe2426940398052 0x304038403b870a 0x137401d800f0ad2) (w 0x2c04c804080c3 0x137401d806103a2 0x2401c80290906 0x804241800c80c3))))) (q (q (q (q (w 0xe426e803b00c2 0x1732006c0290012 0x894027403992ee 0x19a01dc06b00ca) (w 0x18648081f50082 0x136403381f30081 0x105417e806115ba 0x12bc014847f0902)) (q (w 0x2400684ad0962 0x2b54040801680c3 0x5e25884af0ef6 0x2b84038c88315a1) (w 0x35a040c5d108aa 0x11cc1408081162a 0xa4004800d095a 0x11cc00b80fd04f2))) (q (q (w 0x184272800d0b52 0xda059c0290012 0x204129804103b6 0x9e407e800b159e) (w 0x1204059801701fa 0x12bc2d4802908e6 0x18426784e5095a 0x3200bc009001a)) (q (w 0x242201bc009153e 0xdc005804103da 0x137424785d50902 0x2e0048029002e) (w 0xbf42b4818509b1 0x45c33384150056 0x11fc24085d50832 0x137400684af0052)))) (q (q (q (w 0x2e0058009002e 0x12b400580fb0075 0x2400684af0962 0x361b28a528017) (w 0x50a00bc8cf0de5 0xa7a01bc12b056e 0x19fc40840418ba2 0x26e2030c5511056)) (q (w 0x2fc1f2408184be 0x116c07085c7000a 0x5f40d640058776 0x2fe10f8b088167) (w 0x1cd206bc4af0b59 0x76413e40e1856e 0x45e10b8b310522 0x466423851f109d))) (q (q (w 0x192093c9491001 0x298a09fc4af0962 0x9641274141936a 0x12bc25880668287) (w 0xd601a831682c3 0x5965c089ad15ad 0x1da20b9c04d15ad 0x143a0c5c76d14a2)) (q (w 0x5042e141ab83da 0xbc06441418b8e 0x6b652987f68193 0x1d320d7c2d11029) (w 0xbe019802f157e 0x33610a80cd0285 0x15f42bd834510c1 0x15f20a1ca551186)))))))) (q (q (q (q (q (q (q (w 0x7220d8c1fd0a3a 0x12c437941b783b2 0x6fe30e83f08373 0x99a0e0c2b705f9) (w 0x13944ae41c99676 0x75e2978aa08397 0x165201fc03f0af5 0x208a0ecc5390e4e)) (q (w 0x15443cb41e3835e 0x7ae23489ac83cb 0x7b609681ed04ed 0x19542fb83b51459) (w 0x25241a48229051e 0x241436d84a1124a 0x7c64688303029e 0x7d61d483a7104d))) (q (q (w 0x212c4208867108d 0x7ee095833a83f3 0x16d20fec57107b1 0x134236420189ca) (w 0x170c14b890c8407 0x81e2e882058b8a 0x82617182e710b1 0x8960aa85290c45)) (q (w 0x8a62e3853d1219 0x2422041c52b0105 0x7d44dd40c18182 0x8e62b38af6845f) (w 0x24ca133c3cb1611 0x2cc41488269873e 0xb4440b426f848e 0x9ce55883d904e3)))) (q (q (q (w 0x9d641d851f1069 0x4410c840304cd 0x26dc3fa4267881a 0x49e093880684f7) (w 0x99c24180290fc5 0x134c26b8567120e 0x175420686670962 0xb44348402989ba)) (q (w 0x1fbc3f287f504f6 0x7d440c42678fce 0xb4407841f5845e 0x201c40081270a3e) (w 0xaac20a87f70ff2 0xf7a078c4dd081a 0x201c4008b110a3e 0x91c04f87f70ff2))) (q (q (w 0x105420180f10502 0x16a424e82ab081a 0x199c4ae80291536 0x3c614d84dd0baa) (w 0x7bc0f9897f0701 0x1232093c4d9030e 0x9bc02685850246 0x13c088811f048e)) (q (w 0x2c09385670ad2 0xa454d85a901e2 0x199c20188ff0556 0x13742ea840d12ba) (w 0xdec03782388053 0x9dc3f1404d85fa 0x16d411b823b0cde 0x100c20a804d0052))))) (q (q (q (q (w 0x13742ea866712ba 0x13625087ee8053 0xae42da82370b59 0x257400a84af1536) (w 0xa426e85d50cce 0xa045638b5a809f 0x9ec13382d10bb2 0x7d402787e70fca)) (q (w 0x100c3338415081a 0x199c02685d509ba 0x1f8a026c4dd0baa 0x199c026804f8016) (w 0x13626e85d5081a 0x13540c380990a29 0x2a6c15b804d0ac2 0x25740148015095e))) (q (q (w 0xa6c26e85d50cce 0x7440bb89ee8053 0x1362d383c70792 0x23e379808f002d) (w 0x4fc0b0806915b9 0x1be434240f18962 0x48e3118a94823f 0x247a093c6dd0b99)) (q (w 0x6f4569413f91d2 0x119403f417780a6 0x1a344d5825480ff 0x286449a8731001e) (w 0xebc23b898e801f 0xb8423b86f0830f 0x814384822883a3 0x112429285b883df)))) (q (q (q (w 0x27bc15c84d6840b 0x19c032800e8453 0x4ec36b406580d2 0x244c02c81c90236) (w 0xd7c10b827703ba 0x19e14a85c50b8e 0x14e029811b0dad 0x16446680910d89)) (q (w 0xd7c10b801100a6 0x14e14a85c50b8e 0x19a034c45b0015 0x90a029c5d100a6) (w 0xb443d2406784b6 0xafc1cc83388123 0x46e28888630b32 0x7262e3846b0e9d))) (q (q (w 0x1f14117c25f0fdd 0x8e638087e8846f 0x2b7a11dc4771279 0x9644fa42678752) (w 0x9fe2568a7684df 0xa4e2b48567001d 0xa7e0be84e104fd 0x14dc2cb834f0a19)) (q (w 0x212a153c561095a 0xf1c03242b18aa2 0x15b400742b58792 0x16ac4eb42b78ad6) (w 0xaf62a887ae8573 0x2ac215dc1c50575 0x2b2215fc05111d2 0x154c38042c186a6)))))) (q (q (q (q (q (w 0x16c40d082cc85af 0x106413282151176 0x2d1413341a1881a 0x267c3f387eb0fda) (w 0x99e20680090fca 0x72614e81eb0391 0x13ac2d781a104ce 0x73444741a189ca)) (q (w 0x19ac1918519118a 0x2341b680030c6e 0x194c3598a710842 0xc42e681350dd6) (w 0x237c2a988e50c0e 0xb4c01086c70752 0x21ea018c49f0596 0xf0c03241eb850e))) (q (q (w 0x22141204267878a 0x9f610b827c85b3 0xb262ed82c90be9 0x3a16dca690b71) (w 0x2b1216ec5630aca 0x12c44f742e58baa 0x97457e42ff802a 0x6fe0df85a48623)) (q (w 0x90a189c1871031 0x19205cc0b904b2 0x1e9a10cc2190436 0x147c3e240918122) (w 0xc9e2508af8862f 0xdbc0da805d0c71 0x1f4452987d28663 0xd0e206800a8667)))) (q (q (q (w 0xc9c0a9814d0369 0x1e5c18e88570c6a 0x1a7c35f86b3111e 0xdac39d876d0a32) (w 0xc9c1a187d6864f 0xc9e1b587df0f9e 0x1640f084930b39 0x170c2e2811d08d2)) (q (w 0x1c3d1411d8b9e 0x14d444343438ff2 0x1f8a1a2c11d0a82 0x173c1a28a5d158a) (w 0x27604e80648693 0x30421c84af0675 0xac247848103aa 0x14d402084830012))) (q (q (w 0x44c5728a5d0a7e 0x47443683450b8e 0x100c4f3840d0692 0xd0c3e7402b8b9e) (w 0x100c01581f50f76 0x29743f187f713ce 0x173c1a4834515ca 0x1eea015c415081a)) (q (w 0x1063e787f90bf2 0x3063eb83a90fa5 0x13742e7810f0011 0xea43d5410f8056) (w 0xea43df411d8f4e 0xea440441d58f82 0x29ec3fc433b901a 0x22b44b84343881a))))) (q (q (q (q (w 0x167c0aa8343112e 0xcec27581d50b46 0x102408e802b09d2 0x476087840d03ea) (w 0x1a2c3978965002d 0x474060825b042a 0x13ac0fa83a50812 0x5e015810f081a)) (q (w 0x5c1a183a90fd5 0x64c3dd4017821e 0x127c470830b112e 0x1a1446882e905a2) (w 0x249c344887d0cc6 0x13ac3fd84770ffe 0x29ec01584dd002e 0x47620c87aa8183))) (q (q (w 0x3043e087d7000e 0x5c087802b09d6 0x22e421e85e68183 0x22943d186a514ba) (w 0x64e168800702aa 0x10240c98a7b0f9d 0x2cfc00b85cf0182 0x1eb20c9c02b09d6)) (q (w 0x7563ec87c3000e 0x1f043eb80070f55 0x137427581d50326 0x102400b810f0056) (w 0x1fda060c29b0182 0xac27480c114f6 0xac27487f68183 0x7562f4879c8327)))) (q (q (q (w 0xcee3f484770fd5 0xd0e1748a31124d 0x173c0608ae30ff1 0x258c3a5830c868b) (w 0x1534315865d0a6a 0x8ec4c383b11002 0x1c2c3a0877508ee 0xd144a0803d05d2)) (q (w 0x1fec24f84130f46 0x1eec3fe87ff0ff2 0x137427585cf0326 0x30400b810f0056) (w 0xff43fc401794f6 0x5e53d80170182 0x1f72015c31d0635 0x1c3e540c18666))) (q (q (w 0x21c4308410f8fc2 0x205a0c9ca1b0886 0x202087c825021e 0x43c3da423b8b56) (w 0xc3630287f8821f 0x217414382250dbd 0xc6e2018826844b 0x104c57080710009)) (q (w 0x16034800b0b8e 0x174430640698ba2 0x58401b406980d2 0xe0c2b9847100d6) (w 0x1c617c8734806f 0xdc07080f103f5 0x151c0f48aaa806f 0x9e013801706aa))))))) (q (q (q (q (q (q (w 0x270409288bb0fc5 0x9c00589950962 0x35a070c0690012 0x26540708065078e) (w 0x9c03480090016 0x1544da8b80804f 0x9e00b802700ab 0x2c01385d10281)) (q (w 0x214a013c01700d2 0x2d8c4d384730a2e 0x171c0f4869901fe 0x5040e583c90b86) (w 0x1a400480270016 0x115420c85d1002e 0x35e20a8042804f 0x124424a82a10869))) (q (q (w 0x2c01383c90436 0x99400484e512ba 0x10cc195803681c3 0x10c02689b100ca) (w 0x124420a84950806 0x24272895d0052 0x166a01bc0e104ca 0x59a026c4d50346)) (q (w 0x244417f80e183be 0x1f8c12f817d1502 0x139400584150086 0x244201bc0370012) (w 0xda070ca8101c2 0x38201bc4190806 0x1362070c4e504be 0x103401b40f18526)))) (q (q (q (w 0x3fe0a48a80806f 0x1d3a092c1830499 0x170a0a0c5c708de 0x50414b87091226) (w 0x59e546823482c3 0x167c2dc83cf0975 0x109c19f83228347 0x1ccc39c806483bf)) (q (w 0x7ee20c87b083d3 0x21343e5876f102d 0x35600880d48437 0x402008c0110201) (w 0x21403240138026 0x25e04b8064810b 0x192080c3bf00c9 0x3f403240938126))) (q (q (w 0x2d605a806481fb 0x192068c0d100c9 0x3cc03240f781ee 0x19605b806481e7) (w 0x88205bc3bd0201 0x854137410190a2 0xa5e10e8aae84df 0xea05cc2150171)) (q (w 0x2ac0c9403b81ee 0xa8624f83428327 0x12f425d814f0591 0x5c40142c98bba) (w 0x167c2d180f885ff 0x844053823281f3 0x14b40a98a0e8467 0x5f40808254863b))))) (q (q (q (q (w 0x1a9445c89668657 0x1fdc0d682d10667 0x53c07c8190835b 0x154c17f880681f3) (w 0x127c43a85010882 0x100c3fd42ff88ee 0x10543fb82ff067f 0x243ff87fd0ff2)) (q (w 0x227458b42ff881a 0xd16174865f0d0a 0x5060a082030539 0x1f3c321894103d5) (w 0xd2623d86fe8407 0x190c10180ff03d5 0x2852101c7cf05fe 0x1c645a0878f0cee))) (q (q (w 0x11243f182030dbe 0xe9c38587750e82 0x1e8c3e780430fee 0x10412f87e28407) (w 0x80c40385d10b6a 0x1e8c20a83a7079a 0xc32020c33f0832 0x100c58882038832)) (q (w 0x1f3c02084e509c6 0x38a020c3cd05fe 0x294071c3d90c2e 0xe44167433f818e) (w 0x198c3b7894d1406 0x9a1a6c03d0c62 0x10fc40387fd053a 0xb3a013c43d0892)))) (q (q (q (w 0x1fec3ba87411506 0xc7454b84be853b 0xa743b7862d11a2 0x38c084834d0d12) (w 0x200c38587750e82 0x1e8c01e833f0052 0x2c4416882ff0832 0x10401387fb079a)) (q (w 0x1bcc2ab862c804f 0x226c0b58183033a 0x3143f1825b042a 0x10643d1803d004e) (w 0x1eec0ff83cd1622 0xbfc02080291006 0x1c64300402785a2 0xc7430040e38dc2))) (q (q (w 0x112453780e310ee 0x9c2e888070896 0x200c38587750e82 0x2c4417f80410052) (w 0x1fdc3dd87fb079a 0x1aac10c85ac804f 0x1ff401b82b5095a 0x10c40389b10882)) (q (w 0x72c20c84910ba2 0x10f4013826509ca 0x105420182ff0082 0x10639e8064804f) (w 0x1fe2071c3b910e5 0x492013c027081a 0x1f8a092c25b042a 0x17ac18681eb01fe)))))) (q (q (q (q (q (w 0x1fec588892b0d02 0x10c01484030f9e 0x1fe401382ff0f46 0x106400b8807081a) (w 0x10c07040ff882a 0x105420c821f042a 0x80c3e741cb8102 0x17440e44203881a)) (q (w 0x1b7c1f588070393 0x9c10183d50cf6 0x20040e5859f01fe 0xb4417f87e30942) (w 0x105420687f90fee 0x80c12d82b8853b 0x52425681cb0b5a 0x1a4c33c8801041a))) (q (q (w 0xbfc20c82d1035a 0x1f8c07f8803004e 0x1fdc3fd8b11053a 0x1054201840d0ff2) (w 0x3fe25c83d2804f 0x229a0d6c2871565 0x174c03f42038aba 0x23d42ae8aac80ff)) (q (w 0x20c0ab84c2853b 0x48400942cf8be6 0x4840084095812a 0x147c3d74011812a) (w 0xbfe28f8810812b 0x20aa186c51f103d 0x14cc49c431d8a3e 0x147c41e433f8a3e)))) (q (q (q (w 0x40608089b8869b 0xd3e2db84150231 0xbfa1a9c4d104a9 0x16dc08c434f869e) (w 0xbfe20a82fe86af 0xc3418b80070129 0x97c10043598832 0x103418683a706b2)) (q (w 0xa4498834f0baa 0xd4a1adc73f06ae 0xa4c1ad831d01a6 0xe8c13343538e7e) (w 0x121c06983f906bf 0x1cfc149835b063a 0xbe4110835286c3 0xd4e1b0835b063a))) (q (q (w 0xd6e270817d09b1 0xd862db84030231 0xd962428487001d 0x19142d4808106ad) (w 0xd621a9c3530e7e 0x24c4206830d074e 0xc741a7873f0052 0x16dc08c835306c2)) (q (w 0x21d41a6834f936e 0x11d419f434d8882 0x7d413a8193069a 0x103401e830d0012) (w 0x10645628095062e 0x14c439f85b70baa 0x16dc13d83e7069e 0x254201831c812b))))) (q (q (q (q (w 0x9ee12c8a56812b 0xbfc2db80950231 0x1d5a04ac5b70232 0x85459e86a9058a) (w 0xbfe35e8700858b 0x1d0a186c4e511b9 0xb4428f8aff116a 0x24c5788a92862f)) (q (w 0x24e2d686f30572 0x19a15cc4411339 0x28042cb4067842a 0x139c46e40998132) (w 0x17fc5538a72863b 0xd3616584be867f 0xd3e04f828100cd 0x7ba1a9c2d10e85))) (q (q (w 0x96c16241ef8ba2 0xd5e2718b44858b 0xc1c4e784031055 0x3ac21243079022) (w 0x215c33685dd0646 0x1c843aa89390bc2 0xd66251859f0f1a 0x54c1ac84471271)) (q (w 0xe4418384bb0986 0x1a1c341863d0d46 0x1b7c37086d90d42 0x24e2183c8451022) (w 0x16e438c8447088a 0x1f1441a8555060e 0xc1e58a88451092 0x2d141ab84e50aa2)))) (q (q (q (w 0x111c222860086b3 0x1c943ac85b90e32 0x2842fe43618f22 0xa2c223812901d6) (w 0xb1c30185f30006 0x253c19f814d02a6 0x1a8445583030e86 0xd8436f86d90dc6)) (q (w 0x204c3e388370ab6 0x1d64392879103f6 0xc1c2508b1506b2 0x27245a2835709ca) (w 0x2d142728357060e 0x3ae00580268143 0x286050814d881a 0x13942a884190d9d))) (q (q (w 0xc1e1138b4509c6 0x1394183841900e5 0x100c1138b4509c6 0x2874029802680e7) (w 0x22bc0fe84be860f 0x1cc18341fd91a2 0x154441a40738142 0x103403940a1906e)) (q (w 0x1b3c12d87ee80e7 0x16d42018415045e 0x8be2e8855100e6 0x8ba183c2df139d) (w 0x192117c40d0832 0x190219fc4af0962 0x247c11886df0b46 0x21241abc0ad050e))))))))) (q (q (q (q (q (q (q (q (w 0x5ec15e8551045e 0x20d21acca1d081a 0x21241ac844101d6 0x10340bd8551045e) (w 0xd862a887ee86b3 0x22ec31580c50f11 0x17431485cb13e6 0x100c142882b007a)) (q (w 0x13140ff8361082a 0xaf43c687550aaa 0x15441ac840d02f6 0x110405042bd968a) (w 0x1054201803700c2 0x10340bd82bd0f8a 0x10642a8822f1092 0x1bcc04f83de806f))) (q (q (w 0xbcc1868b13050a 0x54257873500e2 0x8540bd8b450a9a 0x2114250807304b6) (w 0x27c2ec4061806e 0xb4403780b30de6 0x1054142804305fa 0x1cc12d821502f6)) (q (w 0x2c5403088450942 0x4942068b130b6e 0x18601b8419168a 0x13640be808f1175) (w 0x2d142a6812500c2 0x1cc12d82150832 0xdc3f88403081a 0x11044908ab280c3)))) (q (q (q (w 0x200c00580a10752 0x18450e80ad050e 0x10340bd803703f6 0x16d412f818080c3) (w 0x1cc20c84150ba2 0x287401b8061109a 0x174433340718806 0xdc030884d00e2)) (q (w 0xdc3f8840d00e6 0x18608f8a40806f 0x1602038c0c710b1 0x11dc01c407385fe) (w 0xe0c19c40a18882 0x24a08fc50f0a26 0x24e12d8215024a 0xd12092c8d31149))) (q (q (w 0xd3c558417b91aa 0x26428741819566 0x190c0b385fa8133 0x1b7c2998211041e) (w 0xa1c48f88c111e2 0x276440c416782aa 0x208447d881e83f7 0x296c01886ec845f)) (q (w 0xf6c04385dc8063 0xb2c191407d80fa 0x215c334807d067a 0x1b7c33d85cd0aaa) (w 0x14a42dc86d91156 0x246c4f8407d8846 0xcec2e642858a62 0x5425a811e857b))))) (q (q (q (q (w 0x2d945b0824e823f 0xdb41b9842085ff 0x1d743948858861b 0xcf6068809c8677) (w 0xd1620784050b15 0xbba1a7c5d10b69 0x12ac0b688e106ea 0xbbe45480e482db)) (q (w 0xd663ca82cd0ee1 0x1e620a0c5d10281 0xb443be814114d6 0x18bc33286c114ea) (w 0xd640b5819d0c66 0x1e4403c807500f6 0x1e54271877909ba 0x1e640f787748283))) (q (q (w 0x62c31786c114da 0x13743c8818f0282 0x5c3ca41418f2a 0x2954324819c86b3) (w 0x143443582c086c3 0x15340bb85c909a6 0x29543ba82810a2e 0x194436080db0b06)) (q (w 0x1ec0c586310c5e 0x1e44256818f00f2 0xd82160c14106b2 0x193c328862f0d06) (w 0x504256807900ea 0x1e540e482c086b3 0x1e403a81988393 0x194406d419982aa)))) (q (q (q (w 0x5ac0cc82870c62 0x7243cc814104fe 0x186436041418eda 0x1db40a087910a52) (w 0x14a42c181c90f32 0x1e403d81410f22 0x23320a0c1c90f32 0x19c20c81998222)) (q (w 0x27143b88ac703d2 0xd6406d82810eea 0x5040148791095a 0x342c040678f2a) (w 0x1de43be8791006e 0x1ec20d80bb0052 0x124022893900f2 0x19c3ca804700b6))) (q (q (w 0x2ee28c857e801b 0xbba0a0c07900f6 0x1d9404f807500ee 0xdc0a0400d801a) (w 0x12402289390af2 0x1e420a0c04700b6 0x340e4c1410052 0x722006c79500ce)) (q (w 0xa0406d86510d06 0x19c3ca800d048e 0xa1c55c80da801b 0xb0653086c08393) (w 0x24e40e4c51f0391 0x11c02d8049008a 0xbbe033800d0eda 0x11449c82c10281)))))) (q (q (q (q (q (w 0x1db4023805b0092 0x5c3c88067001a 0x2642006c2ef0f32 0x1e520a0ca5111b6) (w 0xdc05d400d801a 0xc0c3cc80170f22 0x18b431788d10d82 0x24e403c807b1426)) (q (w 0x11c02d8049008a 0x36033800d0292 0x1e5205dc1c90f31 0x85c3ba400d801a) (w 0x50449c400d801a 0x16c024804500ce 0x1e44006876d008e 0x50400b80ba8283))) (q (q (w 0x24e4006876d0f2a 0x124022804700ce 0x18bc0c5400d80b6 0x89c14380db0c9e) (w 0x1bdc0d44067831e 0x27c06f87650836 0x96c44d8245018a 0x5240b58771042a)) (q (w 0x1d403b8a13033a 0x124006871d00f2 0x1db4023805b008a 0x193c330862f0c26) (w 0x7cc13b40bb80ce 0x254416681390312 0xa043ba8771042e 0x340c780bb01b6)))) (q (q (q (w 0x1ca033c0670eda 0x1ce2a9807900f6 0x5ac3b882cd0315 0x1b1c317818f11be) (w 0x1e442a98a550d82 0x1c740338799002e 0x16c0228049001a 0xb5a006c795008e)) (q (w 0x3cc02c40679156 0x1ee2d3822880f3 0x1da43ca81cb0ee1 0x100c3ca400d801a) (w 0x394033860e8177 0x12438e807500ee 0x1e04023805b008a 0x3400487850176))) (q (q (w 0x10643ca40678f2a 0x1e4403380758eca 0x1d2033c795002e 0x19e3be8067015a) (w 0x19c3b680530ee9 0x1cc38e40678f2a 0x16c0228049001a 0x1e4405d8781008e)) (q (w 0x19a039c795002e 0x1e54039878500d2 0x1de4220887480cf 0x11dc20684150efa) (w 0x1c7405d87810f2a 0x16c0228049001a 0x1160338799008e 0x1143c2840d0011))))) (q (q (q (q (w 0xaf2006c795001a 0x1dcc3fa4045809e 0x20dc00b8838808f 0x3bc19680588093) (w 0x13e0e281bd01ee 0xc8a02dc08f049d 0x19e15686690a3e 0x197446b83e7005d)) (q (w 0xb401982d10616 0x1034201874d0e92 0xb420a8744805b 0xbe149876a805b) (w 0x1f2016c02d0eb9 0x1b64455863d12c2 0xea429482db0b72 0xce006802d0882))) (q (q (w 0x2d0201ac4170069 0x1084299861f0dc6 0xbac142832305b6 0xb424f84770882) (w 0x49c3424069801a 0x19b4034858d1482 0x11dc22089c70bc2 0x1a6006802d05da)) (q (w 0x17d2039c00d0be5 0x342fb4075801a 0x12e006804a80ef 0x17203ec00d0bbd) (w 0x178202ec02d001a 0x17fa05dc02d001a 0x180a06dc00d005a 0x215a06fc02d001a)))) (q (q (q (w 0x175a072c02d001a 0xb40014141805a 0x62e01685da8007 0x17720cec00d1459) (w 0xb44fe41a9805a 0x7ce0168a168393 0x228a045c00d0115 0x3453e4229801a)) (q (w 0xb400c4245805a 0xb41d84019801a 0xb41da42ad801a 0xb40068106857b) (w 0x340168150820f 0xb40068aa682a3 0xbbe0168a988583 0xc0e016800d1681))) (q (q (w 0xc2e006802d08f9 0xd66016800d1709 0x3221b0c00d0899 0xb40a140c9801a) (w 0x56600681588287 0x7c6006802d03e1 0xda6016800d1515 0x49e016800d024d)) (q (w 0x826016800d0411 0xcc2041c00d0105 0xb22198c02d001a 0xaa164c00d005a) (w 0x59a015c00d005a 0xb3a0b3c00d005a 0x3403842cf801a 0xb40bd4071805a))))))) (q (q (q (q (q (q (w 0x3419d402d801a 0x5ee06d8072801b 0x1ca19dc71b06c1 0xffa1b0c5270a4a) (w 0x2524427436b838a 0xac6158884686df 0x9e21b9c0950b71 0xdc15843759496)) (q (w 0x131c1b6844e8563 0x1bb437586c70d66 0x129c2a98b250b9a 0x884125809c86db) (w 0xee40c1807a813b 0x92e5af807b816e 0x93213dc21504f5 0x86c3da421f843e))) (q (q (w 0x37c313816e8437 0xb044c680da86f3 0x17443a842c186c2 0xd5e1ab883b0fd6) (w 0x294c41a81ef004d 0x21dc09f883b0092 0xd5c40689230cfa 0x19fc4134357815a)) (q (w 0x17544d243618806 0xd5c3eb8361106e 0xdf620a880c86c3 0x68418d436186c2) (w 0x20ec2e8834f09de 0xd5c3eb826506c2 0xa2c03a411d823a 0x474206881a8343)))) (q (q (q (w 0x99633d8358823b 0xf7c45e82ed0a66 0x127c224871b05a2 0x13ac4ae87d7015a) (w 0x20dc08587ab0baa 0xe9c08e883b025e 0xc6c1be840d1036 0x1ff40a287ea8217)) (q (w 0x42e0858833023b 0x203441385530675 0x206c41984150806 0x42c02485b7081a) (w 0x2fc070410b823a 0xdc19340bf8476 0x15e408587c1106a 0x4762aa80e481c3))) (q (q (w 0x382097c2c50fd5 0x126024805303de 0x42c3e08acd1665 0x12413a88351076) (w 0x51612d87ea81c3 0xdc34f86bf167a 0x4bc4198029106e 0x9d441d810b0f82)) (q (w 0x1f5c10b88350092 0x85c16c40e181c2 0x106434587ea825f 0x4be085812f047e) (w 0x1bcc39e84031315 0x42c0708217025e 0x20da097c145081a 0x20ec08587c1044a))))) (q (q (q (q (w 0x51609787d70092 0x8ee26e85610b29 0x48416e88bf001d 0x7b411d818904aa) (w 0x9dc13c81bd0386 0x145c10e85d5138a 0x384024883b1182 0x42c3e0812f0fae)) (q (w 0xa5a090c7eb028a 0x7840c682a30226 0xb440924145843a 0x247c072819d05ce) (w 0x1eac01e82450dbe 0xa5c0c4879b04c2 0x40c089807507c2 0x105440681550e36))) (q (q (w 0x8ec41985310a66 0x145c09087eb028a 0x89441b85d51182 0x42c3e0812f0fae) (w 0x40e024883b01c2 0x47c0088565156d 0x1640de81db0236 0x3840a2823b0206)) (q (w 0x1fac10e812104a6 0x20dc46085170baa 0x1f5c08587c1044a 0x46024883b025e) (w 0x96c20684190d15 0x4600880268093 0x622070c63501c9 0x12c33a41038272)))) (q (q (q (w 0x127c43780108217 0x103441288430012 0x46e0e580088227 0x1a1438284031061) (w 0x9c41d4849f03fa 0x209442187f504b6 0x5340088817081a 0x96c2d888ba823f)) (q (w 0x4863fa8215081a 0x129404180a50281 0x7f4507802307b2 0x64c31688d1115e) (w 0xf409081490436 0xa4040884d0f96 0x1cb410a825b023e 0x441d487f504e2))) (q (q (w 0x103441287b5029a 0x5d41b54023902e 0x47e12f824c8103 0x47c0b5820911c1) (w 0x44c106820f0422 0x19dc44c80bf1086 0x1f8408780ad07b2 0x1cb43da80430046)) (q (w 0xea43fa8271102e 0x1034412814d0022 0x41421140238832 0x1bb433d844307ae) (w 0x8a087c6eb0ca6 0x49c1eb4023882a 0x1a1434388af0dda 0x47e2a883268227)))))) (q (q (q (q (q (w 0x1f9c25083a90cb1 0x1fbc3e687a10fca 0x1f1411b82008243 0x1c32c84a1133e) (w 0x1c4420187a8800f 0x1ec43a1869d1156 0x5c16880070f5e 0xea4103851703de)) (q (w 0x10642e880050022 0x27a40e840078046 0xc9c3de825f1216 0x5c01b88131022) (w 0x20742018312824b 0x2084159825f0402 0x7bc01b840d00a6 0x17440028011002e))) (q (q (w 0x80420187d4806f 0x1a743db889904be 0x1f743ed80c1023e 0x8740928037000e) (w 0x7bc0298415002e 0x17440028011081a 0x145c00881210046 0x7bc1038005081a)) (q (w 0x105420c85d100a6 0x1ef2002c0270046 0xea415c400783aa 0xde0438988802f) (w 0x14e3e880ad0f49 0x1fa2019c4770065 0x11040d686df10ca 0x42043c7cd0f42)))) (q (q (q (w 0x2543f1800b0242 0x30620c83cd082a 0xea4023c441008d 0x3ac20a85b70022) (w 0xdea090c3cd0fe2 0x1344ab848f0d56 0x1584155826b03b2 0x2425684dd13d6)) (q (w 0x106420180870022 0xf3406081210baa 0x4fc139404d882a 0x250c1d48441015a) (w 0x46c05f80110602 0x10c02683cd0b6e 0x5fa021c4150832 0x26743ee4087933a))) (q (q (w 0x105404384410752 0x11041d480430832 0x14a415f40438022 0x44021881300a6) (w 0xf3407584150832 0x14e1e680ea8087 0x14cc18781a10ce1 0x280c0288ab3068e)) (q (w 0x19f433d86630dbe 0x1edc168803d07aa 0x105438187d10f3e 0x175456285790832) (w 0x11041d48043009a 0x42043c0530022 0x55448140bf835a 0x3040f587a48183))))) (q (q (q (q (w 0x19ec321800702aa 0x105405f86df0d42 0x1342ea8ac50832 0x4422083a90086) (w 0x20f2003c08700a6 0x2543f28919062e 0x1ef400c880e8087 0xb4c16880a50156)) (q (w 0x19ec1ea80910596 0x14415f86df0d42 0x6622083a9079a 0x6428b81ab0b29) (w 0x269420a86670086 0x11041d485d50832 0x1c01480090022 0xb443f2404d879a))) (q (q (w 0xea420a867b07aa 0x202a043c0110882 0xea4387880f00d2 0x6ec24f87ec80d3) (w 0x2acc14083a900d2 0x16cc04386df0dda 0x10541e680090022 0x23a034c0070052)) (q (w 0x85412d88bb01aa 0x26941e6804d00d2 0x1ac00385d50832 0x100c3f4404d8806) (w 0xb3436c88ab0e02 0x153416e81f706e6 0x44220806b009a 0x1c01483cd0012)))) (q (q (q (w 0x19dc4558044809b 0x27c2ca82730a9a 0x19bc0de8b31025a 0x26941e68a4b04ee) (w 0x9a2022c2170752 0x114013408780ae 0x6428b8069010e 0x269420a85b70086)) (q (w 0x11041d485d50832 0x100c1e680090022 0xb32022c0070052 0xa402280490206) (w 0x13400385d5134a 0x12d40248042809b 0x4422083a9027a 0x10541e680290012))) (q (q (w 0x165419c8b7c8093 0x1a40378565010e 0x110402184b3008a 0x6428b804d0752) (w 0x10641e680090022 0x1c01485d5134a 0x23c4f64019882a 0xf34024801904b6)) (q (w 0x1c2ea8419134a 0x66201804d0b52 0x1c45786db0301 0x11600c87f08087) (w 0x14c00881f5008d 0x11420a85b7079a 0xb840218684808b 0x10c02980108087)))))))) (q (q (q (q (q (q (w 0x96c10a824f018a 0xf6a021c007008a 0x1a8433d8a0f0ae2 0x7d402884410dbe) (w 0x14c29482d10022 0x96c021882d1016 0x1c20a83cd008a 0x6e2003c4030032)) (q (w 0x6625884af016a 0x2062021c12b0381 0x105440484030e0a 0x206c48f86df0d0e) (w 0x116003881d0012 0x72023ca7901b5 0x11c3768643048a 0x202403e80730c16))) (q (q (w 0x1efc285841516ea 0x20741438713044e 0x206c0228445088e 0xde200ec0070012) (w 0xba415086a7026a 0x20640fa81fb05da 0x127c20a84031012 0x2074004801d031e)) (q (w 0x3b2004c40d000e 0x108c01b82310422 0x39406f861b057a 0x247c36c863d050e) (w 0xde2248074803b 0x21ca022c4ad1595 0xdc400e4047842a 0x108c2108039020a)))) (q (q (q (w 0x23c411a85a3041e 0x7648f88eb050e 0x10343f380070009 0x6a416384ba8073) (w 0x28c51140498316 0x2382026c211018e 0x88c20e405186f2 0x46008883880a7)) (q (w 0x1e2034c53100e9 0x13c00783290642 0xc2a027c1c3037a 0xecc32a406f853a) (w 0x21e256899a80f3 0x2432047c20f06f1 0x8440014091837a 0x27407b82fa813f))) (q (q (w 0x27d412a83a301ce 0x33c10e83f905f2 0x95204ec0cf06be 0x12bc01d80d10416) (w 0x8744cd88730962 0x4cc00084fe8077 0x84403c40a382de 0x12d42f140798452)) (q (w 0x2fe10a824e814b 0x35a060c0271009 0xf4427280b30832 0x8c00380dd04be) (w 0x16dc00240b385ca 0x28f2059c0b3000b 0x31411e40cf9316 0x96c05f881d1276))))) (q (q (q (q (w 0x1054404881f0052 0x740a58070817f 0x18f43c78a4307de 0x247c36f86d90d0e) (w 0x20243d380bf0fa6 0x1c4c11784150832 0x7600388190f7e 0x1e3c521815101c9)) (q (w 0x1b7c36c86430d0e 0x1c4c06382c110b6 0x111405980070f7e 0x2c0088023088e) (w 0x1b6c160885a81a3 0x1e9c06882e10d0a 0x1c4c20a84191012 0x140118447000e))) (q (q (w 0x206440f800b0022 0x7d400381fb003a 0x4405980050046 0x7fc0bc401d8016) (w 0x743e980bf1042 0x20640fd881f0f7e 0x2cc0028023000e 0x1f4a00ec4030016)) (q (w 0x24c00387bf044a 0x24e01180071042 0x2b2428685171181 0x25f4269812d054e) (w 0x15840af84dd0fa6 0x1efc25680930052 0x2c00e80070166 0xa620c80050046)))) (q (q (q (w 0x16a004c0090045 0x33c059821d04b6 0x1064005801d0806 0x2c00487d28017) (w 0x1401180070052 0x12d40294005881a 0x160028038800f 0x6da004c0e10369)) (q (w 0x14013400b8276 0x662d48018800b 0x143200ec0bb0d75 0x211a011c50f009e) (w 0x9e002884f1112 0x13da014c04309a5 0x144204039800a 0x13e00287b28087))) (q (q (w 0x208a029c0050fbd 0x14417405b800a 0x2ce00288148127 0x212a05fc005109d) (w 0x143f940cf800a 0x35e002884681a3 0x1f2206ec0050e51 0x1413640e1800a)) (q (w 0x3ae00281a481cf 0x24fa076c0050e3d 0x1448b40f7800a 0x416002848a8207) (w 0x6ba08cc0050231 0x140f1411b800a 0x49600281f88243 0xd12093c0051421)))))) (q (q (q (q (q (w 0x14006412b800a 0x4b6002836e801b 0x26e2002c0051449 0x4be27088dd0b52) (w 0x42099c43b0021 0x10cc0084139886e 0x4be149812e8277 0x45a040c2230101)) (q (w 0x7c0ac411780ae 0x860108368803f 0x19a038c19500e1 0xea408740678696) (w 0x4f650282c8821f 0x5b209fc3a90325 0xebc08940018002 0x5161dd80108227))) (q (q (w 0x420a5c3c10021 0xcbc008414d856a 0x56619b801082a3 0x420b6c3350021) (w 0x114c008416f88a2 0x5fe22a801082eb 0x420c0c4570021 0x1204008418988fe)) (q (w 0x64e2418010831b 0x420cac45b0021 0x3d400840fb81f6 0x67622e801081eb) (w 0x420d0c4590021 0x10d400840fd81fa 0x4621c8010834b 0x8a009c41f0025)))) (q (q (q (w 0x15c0b24023814a 0x6ae1d4827282cb 0x44a07fc5a101fd 0x36c041411388ee) (w 0x32c5768018835b 0x12c4257821504b2 0x87c04b82508033 0x35c28c80ce812f)) (q (w 0xbac16580608197 0x6be073824c80c3 0x90c12382570cdd 0xa544e183930222) (w 0x1ac00582768223 0x6d618c813a8017 0x4ea0dbc0fd0021 0x5fc31241b9829a))) (q (q (w 0x9e42d581a48377 0x1620e0c0fb0326 0x3020c0c1750302 0x46608c81cb94f6) (w 0x93a0eac0fd0349 0x6e20eccb651252 0x46406541b982fe 0x5b40c6813a8197)) (q (w 0x76e0b6850c8233 0xe3c2aa897b0691 0x14340a8805883c3 0x12b42b581da83c7) (w 0x7ae25886c283b7 0x7b60ac84b30a19 0x3d40f683f701f9 0x7d60a8851283df))))) (q (q (q (q (w 0x19610c8ae700c9 0x6ae22088550355 0x16c090833306a5 0x7de06580d70166) (w 0x7e602d89190165 0xf9424883510275 0x12440d241fb828a 0x5140fd8a3503fb)) (q (w 0x144c9804283f7 0xd54248813a8403 0x9240dd85c700b2 0x2f40a28195052a) (w 0x1ce40208246832b 0x2c00981948083 0x2d541218065119a 0x270a005c21504ae))) (q (q (w 0x1afc3598065937e 0x2c070864d032b 0xac406b80cf00aa 0xa54060400b8182) (w 0x34414d800b00ab 0xb5c021400b88ca 0x119c12588ab028a 0x1dbc00a84b50c56)) (q (w 0x95c070803902c6 0x91c12180930292 0x14f429d80bd07f6 0x33c23285c90912) (w 0x2c10a80b300fe 0x102c068827b009e 0x274c13b400b80aa 0x54466801300d6)))) (q (q (w 0x4436a81a48027 0x26004888e80ab 0x220c4768a470021 0x5142328ae103f6) (w 0x15602a83e480d7 0x1fe0a280f503f9 0x2f602c81dd135d 0xd741f28a3504f1)) (w 0x5ec21d017a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,108210888596563415215185955),(1,1787965338231652356),(2,15705358447),(3,1058448727910678691),(4,109411956134739386787266594),(5,16980287669),(6,42885382946834),(7,13825851550),(8,990907380299677786),(9,4807510490945901972701686470508635),(11,563012081935884361),(12,1040456320774742169),(13,145140366901257),(14,3006542),(15,22971509232241996432949276),(16,3136257265096450080786),(17,8781713157805590405275),(18,3136315827835799674900),(19,1135035756340281386),(20,71939646596776410226450632),(21,3948013100574573821956),(22,93393652099823409922908168),(23,72846340961487381234901150),(24,948296226195072558065599078485),(25,4612194975218899001348),(26,8560226109437932765352),(27,118781573882037241345441796),(28,131957033337000),(29,8523395679382683476151),(31,911225422852347127172663181384),(32,71032251161194152271954084),(33,1884262),(34,1058472920119468213),(35,1058472920119435445),(36,118790096345346691827908612),(37,1842014031989407748),(38,3209972179398599794696),(39,1245208),(40,13208332670423309549602),(41,1474612),(42,70730277974230418609832026),(44,13691617436),(45,1736788),(46,3317838),(47,1711436583582212125),(48,3800452668132514504771),(49,208915598581789),(50,109417121569897881048825963),(51,14499703851817747701829),(52,14499703851815465615364),(53,76472417254883841560215642),(55,115465624105878506288398422),(56,3210084785882562502679),(57,1747438439814627332),(58,1769956437951479812),(59,1783467236833591300),(60,1032473126219815916617991471108),(61,8560329698827304501431),(62,1805985234970443780),(63,9482617362915270041690),(64,8670811988390464225443),(65,1747458785141817348),(66,13020446739),(67,1058472920119468215),(69,948299853193820267744699162628),(71,351309911415914535),(72,1139539913173590187),(73,1753174),(74,15704498285),(75,7785399798600492794022),(76,4888650045274046785122026651254952),(77,495455339551440964),(78,8523395679381139939481),(79,14647012061241271402500),(80,4612181464420016889916),(81,60154260732378640808024810034183864359),(82,1071986469458370723),(84,11363757328497979400217),(88,10182836931263069331474),(89,1638472),(90,873797844385079445),(91,14295916706),(92,846777347407585433),(93,3350606),(94,39382842032666868380188363157291630744),(95,2064508),(96,186),(97,954862087519273109),(100,42882564284434),(101,1917037),(102,100617461948569),(103,1966192),(104,182),(106,963859941059395735),(107,1917034),(109,3186766),(110,5),(111,3244110),(112,1376296),(113,1058472920455225522),(114,3211342),(115,101716906541208),(117,72544330867512608388858041),(118,16913400038),(120,8892375605648435757214),(121,873801142919995547),(122,102814874558554),(123,8855491115355361476676),(124,229253879078947),(125,102815008776282),(126,873801142919979098),(127,11363640256901188984885),(128,1040442027190706345),(129,12080619581),(130,1896133097444515890),(131,104575551794423932310339602),(133,1517754858818732036),(134,130869614444426742494085140),(135,1724930340437008413),(136,76472380352386295930437784),(137,1544785255830577237),(139,842272647731691668),(140,1058466872805679194),(141,13422469189),(142,26307600495),(143,98963630678057),(144,14228717637),(145,563009331076177956),(146,1612420623699329062),(147,1917027),(149,1253459),(150,208924121587772),(151,8892371076209278525598),(153,999914579554418778),(156,999920077112557658),(157,999920077649821786),(158,118790096345335697382801426),(159,409874297281257480),(160,1751936541212688388),(161,7464768567526741948845604381245468),(162,14295916634),(165,14430134362),(166,14161297498),(168,129206375243866),(172,129206240960602),(173,102761830983068566870712357),(175,8892402629447102455981),(176,1153060608600088763),(177,94569275629730),(178,9335043392732803735700),(179,4612100396325907275780),(180,98967590600869),(182,129206509461594),(183,14832803930),(184,161635054706722),(185,8744752085973725454484),(186,14832738394),(187,9335124487216131694765),(188,563012083009699888),(189,351322555329773572),(191,16980353114),(192,14832468058),(195,508963388849315913),(196,14967038042),(197,1769950939722170372),(198,14966972506),(200,229253677752355),(201,14966579290),(202,111532741754223482104561771),(203,1333127614860410916),(204,7822266266799280685205),(205,10920801276951391404057),(206,121510330343514),(208,121510330736730),(209,14021128846213328314451),(210,999920077649428570),(212,216060678782980),(213,76169705896360454983950356),(214,508966686511300612),(215,6752319076778433101976),(216,1657386792662163501),(218,999920077648904267),(219,66498668621149352527937626),(220,1139532765072736346),(221,1139540460647653466),(223,3615953696699328118806),(224,990895284665180250),(227,8781708641010212880551),(228,1751946989861617668),(229,2072817),(230,163830521225250),(232,60479247147030),(233,1486240109874995269),(234,67103500501866938325287002),(235,1711436585461522509),(236,8523364149235744694450),(237,1062978720179544154),(239,7018530795329408935213364194852890),(240,508966137359884361),(241,71939794188743395593388122),(242,199019188805706),(244,8670987645269411512482),(245,1071984270166532259),(246,1071986469458436186),(247,72846562344939210748944474),(248,15385147566256697024516),(249,1769961388371099652),(250,8707921672961913077850),(251,1053958874459766871),(252,7822320266558864851026),(256,1612417324894838857),(257,1612345298024783945),(258,1711436585058869325),(260,3800358080991910313988),(265,1787957642791239698),(272,13020618931),(276,3800421131386693500932),(280,4612100382582012002324),(281,1387155418031357971),(284,1720492717614415963),(306,103065538191014418912215044),(307,14430134434),(311,118209782390937),(318,846779546430947482),(319,1085496718383702182),(321,169328347815956),(322,563003835665784909),(329,132507192058014),(331,1058448729051619482),(335,1085496718316200105),(338,208915598319661),(340,1486237360290619461),(342,124825391327875844882636804),(343,126034132625999394608021571),(344,16108044399),(347,131407411994782),(349,1058449279075770522),(359,960749069052707266935260413956),(362,231452701007907),(365,37782916783066031587999818),(366,132507192090782),(368,188022595969046),(374,56630687973455),(375,213861655527428),(376,12027736546106405347394),(378,1085494517682479270),(382,963883583378350274),(383,8523323604744403304601),(385,114852564932257053365600260),(387,188029843759191),(390,12765561280206010441799),(391,101561870416186148748034056),(392,824251651682721945),(394,3800443657084633423922),(398,8781690634857973473449),(405,1040442027123482774),(408,427883199239381026),(414,532377692656404243436818088084),(415,1040456322788008085),(417,31133455840301347552960550),(420,210014304919631),(422,1603335349118459940),(425,1603340848153141321),(429,8892402627246200119465),(434,14967038126),(435,831994842449396930543895257113),(438,508966138702258255),(441,208922913775708),(442,918837140468940954),(443,1657386792527847503),(444,42883638157346),(458,1513271052884099148),(465,127005875265686),(475,846779546229645475),(495,3984938119419493163028),(497,15385080012813586153514),(500,486442641329258546),(561,14832804012),(563,8117526774615245340820),(580,1139539913106489500),(596,1612349146651091011),(674,8781708649255543390378),(679,13577312604388932247593),(684,1612347497383649359),(707,815249400968618132),(736,27808430103906765209223188),(748,3984938119419493122068),(754,58830785069094),(758,227055728476210),(760,3318025),(765,1896052830545289252),(771,231453774987314),(772,25636249679),(778,3514649),(784,1071983718196240547),(786,1139540462862295221),(791,3449129),(798,3383643),(801,3449141),(802,8892402627248079167657),(806,1657386792662163497),(809,3416411),(810,229254751731762),(811,163830185680935),(813,3252551),(817,3481929),(818,3514697),(820,3219787),(823,11476992165),(829,3449173),(833,3481969),(835,3449175),(844,1080994218401947820),(847,1657386792662171689),(848,3449189),(851,3615985224646304251954),(854,463924643997802569),(856,3383659),(857,3416427),(859,3481963),(867,3449191),(877,3416445),(890,970644126849359521332597170201),(894,1720504262822486110),(896,210014103625815),(898,1540287703517159497),(900,1139541013624758459),(908,25502392365),(913,4612172440176049930260),(917,1062978720179380399),(929,195720318378052),(941,8892402627248079315142),(943,8892402629447102578844),(963,508963389050601522),(967,227054990278735),(971,1630365194897940554),(1069,208915598770229),(1070,208915598811189),(1071,139104127639708),(1081,129208120131762),(1082,3800452668132514504777),(1083,3481957),(1084,3984938122718229372978),(1093,563010433742094389),(1095,1630365194897940522),(1096,1071985917487964323),(1098,195720318345252),(1099,1603335349118509092),(1103,130857655820451),(1109,3383679),(1111,3416405),(1113,27808430166957159992410132),(1114,2924885),(1116,3514709),(1118,12544177830023884349465),(1120,68726724927529),(1126,103366643851418),(1128,3416421),(1130,3416373),(1135,196820165517350),(1137,196819964190790),(1139,132507057873052),(1150,187473309761572),(1158,16980353196),(1169,1531274456545697812),(1173,12544200349122673680409),(1174,1040432131183288470),(1175,195720251088973),(1191,1603350193397932105),(1200,210014305083486),(1203,1531274456680013892),(1205,1387141674136051732),(1210,563010433742258268),(1216,124258908299445),(1217,9445818463005818880111),(1219,33249260510085932840009801),(1225,1612349146651091017),(1227,1657393389933281360),(1229,124258908332215),(1231,15705358435),(1233,3615976216347537907748),(1237,13020651699),(1239,103366643867818),(1242,131957302050973),(1246,563012083210747952),(1249,139100771754154),(1250,129205234262179),(1251,210013902397534),(1256,1071985919434211494),(1258,1139539910891815085),(1263,1040434330609311913),(1266,1531273906789957709),(1272,1603350193397997645),(1273,10921796606004816060424),(1277,1896066026765459524),(1279,1607814207385141268),(1283,1387155418031472669),(1286,127007687352483),(1293,1261054626854281224),(1299,196271215050812),(1305,1603350193733214249),(1314,1531274456948449348),(1317,112162871140533),(1321,1603343596932210761),(1325,62129588387908),(1327,117661368910023),(1331,3615944689499939160084),(1335,508954592152248393),(1336,12765570287955625025562),(1340,210013633863759),(1341,16980517051),(1343,1387141674135920659),(1368,1531292598890307604),(1370,1139513522209980564),(1392,139101912670395),(1402,127005875413161),(1411,1139540462862434491),(1429,3137899),(1434,6936800029964349243545),(1438,15385413319322950934635),(1444,3984938120519206076466),(1459,1058458075168858268),(1466,68726389317673),(1467,8523323606392395554974),(1468,1612345298024849487),(1473,1720507014756221022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472821 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1194035807f0911 0x26d405e407f82c2 0x1194035807f0b92 0xb1c16a800c80d7) (w 0x258452d80850dda 0x266c06b84b1095e 0xebc0218a6f010e 0x2cc035818708ee)) (q (w 0x103c0498053019e 0x2e00580d10182 0x6cc27e8b2b12c1 0x32c06b81270562) (w 0x25c0d38081028e 0x10c03d81830072 0x169c06780b3030e 0x24c0a284770b56))) (q (q (w 0x30406880b7002a 0x402005c40b0016 0xfec005406b84ba 0x3ec16e400b8396) (w 0x544008807f83de 0x12cc196850c8103 0x25e07a8278810b 0x2f6083855b09f5)) (q (w 0x75204fc20f013d 0x1afc0a14101829a 0x23441ef81091172 0x7841d380f70d4a) (w 0x16c0908a530562 0x2cc0938093019e 0x2207bc0cb01ae 0x264b0855106ee)))) (q (q (q (w 0x19207bc00b01ed 0x46c3a1869d0d62 0xac4065800b00b6 0x4ea032c0d7019e) (w 0x41e0c4817f0296 0x22ac1f4820f0011 0x234435f869d0d62 0x14c08383a90e86)) (q (w 0x7940d8831900ca 0x1a7446886b10d7e 0x3dc08d81270e86 0x16c06780d70196) (w 0x2606082b10016 0x157a032c4730371 0x22440dc401d803a 0x40407a82ba81ef))) (q (q (w 0x5440ac8ae100b2 0x78a07bc17f01ee 0xea44f2410190be 0x5442818b068213) (w 0x15ac00780fb0272 0x5dc07b41398ada 0x3de0bf84ad0272 0x50a0a3c193001d)) (q (w 0xa5c00740838106 0x15ac0a381388287 0x2e424441398ada 0x2e610e82950222) (w 0x101407380d31259 0x15b42b581d9001e 0x54407a805881a7 0x6240a58107034a))))) (q (q (q (q (w 0x5644d540e7921a 0x3d40e182790a2a 0x5dc080800f0532 0x3dc09c8193031a) (w 0xe207bc4ad02fe 0x134c075c0eb13be 0x14140e1800f05ee 0x9e413b80ef01e6)) (q (w 0x87442f8709138a 0x42416740ef895a 0x1bb408786a10cf6 0x297c075802881e7) (w 0x3cc380854d0a1a 0x11dc53780db01de 0xa61d384ad01ee 0x1954075c15b112d))) (q (q (w 0x1aa4079c8d1115e 0x10c2a9849f1326 0x243405c80530052 0x344060821d13aa) (w 0x3740048093074e 0x16c08d80cf0166 0x21419e40298016 0x27457082990186)) (q (w 0x8c1b2826704f2 0x3bc069872b014a 0x8e256800b043a 0xb8c10782110019) (w 0x127c04d887905ce 0x234445780ea810b 0x84410488e30d52 0x6b204dc49f041e)))) (q (q (q (w 0x1e1c18a84790886 0x2142a983a90136 0x14c01180430aa6 0x275448680e70172) (w 0xa406880c1043a 0x2cc06e80090236 0x26005805b019e 0xa54312809104ed)) (q (w 0x2d40cc4023842e 0x5fc0b983b70026 0x4e14a8217121a 0x2bd4088866f1669) (w 0x85c00580d11386 0x98c0cc4029852a 0x24655a80858482 0x85c0f3808502c9))) (q (q (w 0x85c0484085852a 0x1c040324091852a 0x225434e88ab1706 0x1a64048814902ba) (w 0x6542a74065810a 0x26d40098064810b 0x11dc01887008027 0x4c31281bb087a)) (q (w 0x24c021808501c2 0x35c067805b0562 0x4e00580290196 0x27c06282f1037d) (w 0xd2406f832b0cb6 0x732014c4c5060a 0x27c447857d0c6e 0x181c16a86b30d06)))))) (q (q (q (q (q (w 0xa437686eb0dde 0x13c05685d90596 0x33c06e80d100d6 0x384049805b074e) (w 0xac40938053023e 0x27a014c0d7019e 0x234432a87430596 0x28c16a86b48063)) (q (w 0xc4354812506f2 0x17406f86690c52 0xdb406e870101ca 0xe9c06782b10086) (w 0x19cc01f406581ae 0x1a840188683125e 0x19437686eb0dde 0x14c08f836d074e))) (q (q (w 0x16c15880930086 0x267c06e80d7019e 0x2406583050052 0x2420080130016) (w 0x25c24440138182 0xa614a821702fe 0x275411c890d0171 0x32018c029042e)) (q (w 0x64411981a9069a 0xfe06e88d111aa 0x6c0b580d9035d 0xfc31689f3032e) (w 0x14c07081ff02aa 0x17bc10e80b9063a 0x17406d80d10c52 0xe9c067830501ca)))) (q (q (q (w 0x10c256800b00b6 0x10c2568177121a 0x153406785530aaa 0xfe00480130126) (w 0x1a7c0708af501a1 0x8e06780230a2e 0x394046866903bd 0x238c06e84f90452)) (q (w 0x4d424f8b790952 0x24c23b83a70f0e 0x1a0c011804311be 0x1bac37786c70ca6) (w 0x4c01480310dda 0xfc005805b019e 0x12ec1a083248047 0x1e404f82cb055e))) (q (q (w 0xe9c46881910caa 0x39433480df093e 0x18fc50380828053 0x12a404f85ed0cee) (w 0x37c01486a90d7e 0x1c041d3834901b6 0x10c06e84f9093e 0x33c009870101ee)) (q (w 0xc6029800b00b6 0x22f406382830041 0x13c170810f015a 0x1a1c321867b00b6) (w 0x19604984770dda 0x5c400d85f10c51 0x7fc0aa8197033e 0xc14068806b01c2))))) (q (q (q (q (w 0x1314376862f019e 0x1bac0c8806501b2 0x3dc02d8093074e 0x14c00580130012) (w 0x24c01f80230062 0x127c5bc80288037 0x37436380930086 0x14c005805b09f2)) (q (w 0x64420b80648053 0x1bb4375801b0052 0xfc01180530062 0x2c02d8093074e) (w 0x2e06080130012 0x2600584010011 0x22005c31f0019 0x64c0d2400994f6))) (q (q (w 0x56c25f401381f6 0x30200dc2110042 0x29c17740098012 0x2d22011c3d9059e) (w 0x82014c05b0242 0x24ac45e82830896 0x83c108867b0c86 0xa1c42d87230dbe)) (q (w 0x22e45584031815a 0x2944b5814d0c8e 0xa7c2b0808701c2 0x30401885170196) (w 0x13c0498287015a 0x2405f805300b6 0x60c003403181a2 0x21c0af826702d2)))) (q (q (q (w 0x1e2b084ad053e 0x3040c4814b0075 0x2405f81ab0077 0xc42008053015a) (w 0x32c068804f00b6 0x34400380c0807f 0x21ca003c031007e 0x60c1108031829a)) (q (w 0x137c3ad827f05e6 0xc201fc561095a 0x7b417e82210c42 0xc1c3ad403183b6) (w 0x1962b084ad007e 0x130411982cb0019 0x1a8432182d50f1e 0x2fc42d86df0db2))) (q (q (w 0x3840048155074e 0x1ac06840798126 0x8ac091406b80f2 0x2fc0aa80250052) (w 0x49c065805b074e 0x4ba012c0090166 0xa612e817d0622 0x1ac01280e101a2)) (q (w 0x16c0498053000e 0x44a012c1270196 0x34401f80650882 0x94049805b017e) (w 0x1104018403f8012 0x37446081670a2e 0xa7c0708009017e 0x9401f80d10ac2))))))) (q (q (q (q (q (q (w 0x225a012c05b00a6 0x1014012403193fe 0x239c03f4007800e 0xb8c184402581ea) (w 0x19d40a08395058e 0x6a01fc04b00e6 0x3e432a82a500be 0x6e46888af0db6)) (q (w 0x3240aa88fd1179 0x341f880510596 0x37410782110452 0x1ca006c3a7093e) (w 0x1a74152805f13e2 0x3408285ed0dbe 0x6c34286a901b6 0x127c05f80dd05da))) (q (q (w 0x2404983a70086 0x112c05788b2801b 0x1004006404b851e 0x55c091400d80a6) (w 0x2bc1184051851a 0xa12032c28f0896 0x22d44f8406b8892 0x724010807307ba)) (q (w 0x3402d4021875a 0xa9401f400d800e 0x268c2fd84490dbe 0x374057822d0456) (w 0x168c24f805b017e 0x1ce0048211041e 0xf64299853104c9 0x3742bc807307be)))) (q (q (q (w 0x1aa4101865f017e 0x127c02d85a301e6 0x53c01f40738012 0x14cc0538203112e) (w 0x197c35484490d3a 0x12c2f683e914ce 0x12e24f80f3062a 0x12c056812b009d)) (q (w 0x242bc80dd017e 0xa3c22585c080f3 0x84224807680ff 0x53c001807f02ae) (w 0xeb41d580790062 0x2fc06e85790096 0x1cc0048043093e 0x14c00680b30242))) (q (q (w 0xe003804300b6 0x2405f8a270981 0x6c07f8022800f 0x23440d188d5115e) (w 0x75c29485b900be 0x16c02980dd0db6 0x2405f8003019e 0x4743048996801b)) (q (w 0x29c1ed401b81ca 0xdc03a813d05a6 0x844165818a8043 0x112c057806507b6) (w 0x19ec00d81f30042 0x1b7c0a781570d42 0x1bac081885d0246 0x14c06e800d0d7e))))) (q (q (q (q (w 0xc067852900b6 0x262001c009017e 0x158425683a109be 0x1c043c7801c801b) (w 0x6da00ec8ab075e 0xd6c0f584af14be 0xa010c4e10c8a 0xfec01040238816)) (q (w 0x5140b780130526 0x68429b80808043 0xde29980688063 0x1794375865707c5) (w 0x2405f404b938e 0x19600480ec80bf 0x9a034c0090259 0xcc44e340098012))) (q (q (w 0x28cc4a7803e804f 0x1a7432e820f0152 0x1a9c016804d0aba 0x13c01e8987055a) (w 0x55424f805f01ba 0x2cc17483af08ee 0xfec001402d8126 0x9408c8142807f)) (q (w 0x1bac013404d8026 0x7c44458009029e 0x35c00280510246 0x37400183cd0196) (w 0x10c02f810300a6 0x5140b7804c804f 0xd0c04786a6809b 0x102c05982e90d5a)))) (q (q (q (w 0x11dc0218053031e 0x146049804d075e 0x384207840b0059 0x134021849f00a2) (w 0x14c2bc80c1004e 0x9e068803f0006 0x8600180230041 0x1c042ad800b0179)) (q (w 0x29fc0108477075e 0x1adc31e8029009e 0x1b640a786eb0c86 0x48c0f886df0dc2) (w 0x32c06b812710b6 0xfec04983cd053e 0x14c08180c1004e 0x2e00180dd00be))) (q (q (w 0x74027862b0335 0x2cc4e8816b081e 0x134286800d14be 0x32c28f84ad0ac2) (w 0x3840aa88c10a2e 0xc1fd80930016 0x17c02985790182 0x2e0688027098a)) (q (w 0x13c0598a7f0091 0x6c06e840f0816 0x1b6445586e10d06 0x217436f86a10c86) (w 0x33c2948123029e 0xc029805f0206 0x10f40da40038016 0x1b6c35985b909f6)))))) (q (q (q (q (q (w 0x4c08c800e8017 0x89c0014013829a 0x8613780028037 0xa011caf50005) (w 0x26040014027808e 0xb60a280268053 0x4cc09d81150ebd 0x6340b6824d038e)) (q (w 0x7d201fc003042a 0xaec25a8a4b0a6e 0x11e0018025038a 0x534008815106e9) (w 0x64066802e8023 0x42017c00309be 0x252008c025008e 0x42006c517001a))) (q (q (w 0xa008c003042e 0x95c001404784b2 0x13614880028093 0xa028c01b0161) (w 0x91c0014053842e 0x1de10a800280e7 0x84a03cc8cd0005 0x292c001407f8036)) (q (w 0x20e59e80028103 0xa042c1170005 0x161c001408f82e6 0x6e00d801e8123) (w 0xa00fc27d0005 0xcfc0014095941a 0x1160228002812f 0xa04cc1e90005)))) (q (q (q (w 0x10400140198032 0x14c0a285ac8007 0x7c33780028083 0x51401880250102) (w 0x6f400f400380a6 0x940088181009a 0x2ddc17980fc8023 0x3ec26f82f501e2)) (q (w 0x12bc07e8054803f 0x5140148095012e 0xa615484fa804b 0x1e413b80f516cd) (w 0x25d2018c08100a6 0x13602f80d7000a 0x15602d83150165 0x271a040c02101a1))) (q (q (w 0x2c35486eb00de 0x4406b80cb000a 0x10c24f81890296 0x1be02f83e70182) (w 0x4c436f80630035 0x268c29985310cf6 0x4840fc8055148a 0x11041d4849f0166)) (q (w 0x63c200805f00b6 0x6e037804307f6 0x2ac1ed80670841 0x1b6401b867b0c7a) (w 0xea418180e50dbe 0x15606e805f0882 0x1b1c329830d098d 0x29e42ae86ed0dd6))))) (q (q (q (q (w 0x234000807e80c7 0x4a4055810d1246 0x19ec36386070516 0x1b7c37280750cb6) (w 0x127c18180e501be 0x1ac06e805f16ea 0x127c1d4844100c6 0x3841fd805b00be)) (q (w 0x204027806f0036 0x1aa2000c04307ce 0x102c05989930106 0x14068805f0092) (w 0x14c021801101ae 0x6e00080930182 0x18e4363855900b9 0x1264e3804b0dda))) (q (q (w 0x804025c40b0165 0x10c24f800b0d52 0x1406580d7028a 0x11cc024400b80be) (w 0x35c06580050016 0x6c070800316ea 0x40498043093e 0x2ca001c05f0182)) (q (w 0x74c003400b882e 0x22ac0e784fb138e 0x1b8436c80090d6e 0x35c24f87190512) (w 0x1d2003c05f0196 0x17c06e84490896 0x1adc01489668013 0xdcc36f86e10cf6)))) (q (q (q (w 0x127c33480070012 0xe9c17680cb01ae 0xbb4072805f00b6 0x14049805b074e) (w 0x400180c10022 0xdc07240038086 0x2ca002c05f01ba 0x1b7c343840b0e0a)) (q (w 0x11140bd40078126 0x6e02f80dd088e 0x16e42de828b0009 0x1c38c855d0036) (w 0x264c025400580be 0x1438086ed0d8e 0x400180430126 0x110443a800a800b))) (q (q (w 0x11dc021800500b6 0x17c00080930006 0xb6c2998054800f 0x2ec336806b0646) (w 0x1574003804f00c2 0x13e41d78043093e 0x1402d8441009a 0x4049800308ee)) (q (w 0x3a403c400780be 0xa04375865314e2 0x30400380a10e02 0xc23b805b0882) (w 0x17c00280010126 0x162001c0230003 0x6840ce80fd010a 0x2540128097095e)))))))) (q (q (q (q (q (w 0x160a2802d0082 0x1e060800101a2 0x1cc370828100d1 0x15c3a1816310ee) (w 0x2dc1f284670586 0x24404789828017 0x118c24a849312ea 0x25c257800b087a)) (q (w 0x24c011847700a6 0x32c06b800707f6 0x30400080b7010e 0x30405b899b00be) (w 0x153417e86208017 0x31406a81d100da 0x24c00580150746 0x103c000840b07f6))) (q (q (w 0x2003c0d1000e 0xbfa005c0d1005e 0x1dc2b08011007e 0x560008019008e) (w 0x1b84305871900f9 0x112c43b808900a2 0xd4c1f4806b07be 0x35c065812703ee)) (q (w 0x4841d380d9002a 0x1c02d800b0166 0x17c06e84050126 0x9c000400b81a2) (w 0xd9c38c810a802b 0x185433286e11436 0xd4c03586a510ee 0x49c00180e1007a)))) (q (q (q (w 0x15e400a80d70196 0x52c005804f00b6 0x1c20081210166 0x56068805f01ba) (w 0x3a008c0110181 0x704337801f030a 0x10f41b189af00f2 0xdcc10283030502)) (q (w 0x32c06b87190b76 0x16c00180110182 0x17c06e80070002 0x3940a98008801f) (w 0x19ec3c784c112ce 0x3c36f86d90d42 0x1c02d8093074e 0x32c00a800301c2))) (q (q (w 0x13f200cc011024e 0xfc42e58071026e 0x181c35b878f07da 0x1b7c37086d90d0e) (w 0x24c1d3804f001e 0x4409380cb01ae 0xb7c003805b0596 0x137c00c82c3006a)) (q (w 0x5400183a10002 0x24338400f8016 0x1994370830f0e32 0xd4c22486a510ee) (w 0x2cc09081f7007a 0x4406b80cb001e 0x16c2bc800301c2 0x24c003800b009e))))) (q (q (q (q (w 0xe068805f002a 0x24c4b3801d0ced 0xdc33186f48013 0xf4522813f0cfa) (w 0xc2208579009e 0x374003853100b6 0x84004400b80be 0x3405981210016)) (q (w 0x32c28f829f01c2 0x110400084c50af2 0x17c003805b0006 0xe8418380348013) (w 0x19ec34389670586 0x16c22085b90dbe 0x401184df000e 0xc200805f0126))) (q (q (w 0x27ec36f40018012 0x48402d84410b72 0x1c00180090002 0x33c000c0d100be) (w 0x1e00080648007 0x2e06880098046 0x4a006c0330125 0x12b42a2889f0386)) (q (w 0x1c018817500a6 0x26f414081c0801f 0x5d4007854d056e 0x2c07081ff0062) (w 0x304003800300be 0x22c37e8098801f 0xf34071809308ee 0x14c00580e1095a)))) (q (q (q (w 0x1c00783050182 0x4606e800300be 0x4402d800d001d 0x100400180dd00be) (w 0x1c03d8044801b 0x4400b805a8023 0x3401c80b30182 0x17c000800f0016)) (q (w 0x35c005c0d10006 0x3e01d8006801b 0xa24145847b02f5 0x7fc03589bd02f2) (w 0x3c049800901c2 0x304158800500b6 0xc02f80dd024e 0x2c0038001001a))) (q (q (w 0x1acc0158796800b 0x26f435f82890516 0xac407081ff0c9a 0x17c06e800d0006) (w 0x14011800b0002 0xd1000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4085 u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1186 u23 23),(R u112 (R u108 Z2254 108) 112),Z3384⟩,⟨(R u71 (R u70 Z344 70) 71),Z1481,(R u112 Z2410 112),Z3715⟩,⟨(R Z628 u69 69),Z1797,Z2727,Z3906⟩,⟨Z937,(R u71 Z1999 71),(R (R Z2884 u52 52) u64 64),Z3995⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4119,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1258 121),(R Z2297 u61 61),Z3491⟩,⟨Z422,(R Z1531 u96 96),(R u57 (R u50 Z2493 50) 57),Z3778⟩,⟨(R u71 Z723 71),(R Z1874 u5 5),(R u50 Z2759 50),Z3929⟩,⟨Z981,(R u112 Z2054 112),(R u57 Z2927 57),(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z188,(R Z4155 u60 60),Z188,Z188⟩,(R Z1317 u122 122),Z2335,Z3564⟩,⟨Z469,Z1687,(R (R u50 Z2566 50) u58 58),Z3828⟩,⟨(R u65 Z832 65),(R u6 Z1915 6),Z2794,(R Z3951 u29 29)⟩,⟨Z1043,(R u121 Z2102 121),Z3204,Z4039⟩⟩,⟨⟨(R u71 Z302 71),Z1411,Z2365,Z3654⟩,⟨(R (R Z550 u28 28) u44 44),Z1748,Z2680,Z3877⟩,⟨Z892,Z1952,Z2833,Z3975⟩,⟨(R u70 Z1097 70),(R u108 Z2158 108),Z3328,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1210 u96 96),(R u108 Z2259 108),Z3390⟩,⟨(R u1 Z376 1),(R u32 Z1496 32),Z2419,Z3721⟩,⟨(R u6 Z651 6),(R (R Z1820 u44 44) u52 52),Z2742,(R Z3910 u27 27)⟩,⟨Z947,(R u71 Z2004 71),Z2891,Z4003⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4126,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1274,Z2306,Z3505⟩,⟨Z433,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2502 57),Z3786⟩,⟨(R u32 Z751 32),Z1881,(R u50 Z2764 50),(R Z3933 u60 60)⟩,⟨Z998,(R u57 Z2070 57),(R u121 Z2943 121),Z4022⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4160,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1321 u122 122),Z2346,Z3570⟩,⟨(R (R Z495 u15 15) u27 27),(R u50 Z1699 50),(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨Z845,(R u6 Z1923 6),(R Z2804 u114 114),Z3957⟩,⟨(R Z1053 u69 69),(R u121 Z2109 121),(R (R Z3209 u122 122) u125 125),(R Z4045 u60 60)⟩⟩,⟨⟨(R u71 Z310 71),Z1421,(R u112 Z2369 112),Z3663⟩,⟨Z580,Z1754,Z2690,Z3881⟩,⟨(R Z897 u114 114),(R u7 Z1967 7),Z2839,Z3981⟩,⟨(R u70 Z1103 70),Z2181,Z3337,(R Z4067 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1226 57),(R u108 Z2263 108),Z3433⟩,⟨(R u65 Z399 65),Z1512,(R u112 (R u108 Z2467 108) 112),Z3739⟩,⟨(R u70 Z664 70),Z1837,(R Z2750 u125 125),Z3916⟩,⟨Z952,Z2023,Z2904,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4130,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1292 u28 28) u58 58),Z2320,Z3512⟩,⟨Z442,(R u65 Z1670 65),(R u121 Z2529 121),Z3801⟩,⟨(R u1 Z800 1),Z1889,(R u50 Z2770 50),Z3940⟩,⟨Z1003,(R u57 Z2078 57),(R u108 Z3097 108),Z4028⟩⟩,⟨⟨(R u70 Z273 70),(R Z1372 u123 123),(R u112 Z2356 112),Z3617⟩,⟨Z516,(R u50 Z1707 50),Z2639,Z3854⟩,⟨Z856,(R u70 Z1938 70),(R u63 Z2808 63),Z3967⟩,⟨(R u6 Z1071 6),Z2126,(R u112 Z3302 112),Z4051⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1460,Z2380,Z3690⟩,⟨Z610,Z1769,(R Z2694 u114 114),Z3885⟩,⟨(R (R Z924 u23 23) u27 27),(R u7 Z1974 7),(R Z2854 u127 127),(R Z3985 u27 27)⟩,⟨(R u71 Z1146 71),(R (R Z2194 u44 44) u59 59),Z3357,(R Z4073 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4113,Z35,Z35⟩,(R u121 Z1251 121),(R u112 (R u108 Z2268 108) 112),Z3441⟩,⟨(R u65 Z411 65),Z1517,(R u112 (R u108 Z2479 108) 112),Z3757⟩,⟨(R u70 Z676 70),Z1852,(R u50 Z2754 50),Z3920⟩,⟨(R Z974 u52 52),(R u112 Z2045 112),Z2909,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4137 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1301,(R Z2327 u125 125),Z3524⟩,⟨Z459,(R u65 Z1681 65),(R u50 Z2551 50),Z3823⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),Z2783,Z3946⟩,⟨Z1035,(R u121 Z2093 121),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4033 u27 27)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1404,Z2360,Z3644⟩,⟨Z527,(R Z1743 u114 114),(R Z2645 u123 123),Z3873⟩,⟨Z866,(R u70 Z1947 70),Z2818,Z3971⟩,⟨(R u70 Z1089 70),(R (R Z2141 u44 44) u58 58),Z3318,Z4057⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1477 u95 95) u125 125),(R u63 Z2396 63),Z3708⟩,⟨Z619,Z1786,Z2700,Z3901⟩,⟨Z929,(R u71 Z1988 71),Z2859,Z3991⟩,⟨(R Z1158 u95 95),(R Z2222 u123 123),Z3376,(R Z4079 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4086 u29 29),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1193,(R u112 (R u108 Z2255 108) 112),Z3385⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1492 32),(R u112 Z2412 112),Z3716⟩,⟨Z633,Z1798,Z2729,Z3907⟩,⟨Z939,(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64),Z3996⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4120 u60 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1260 121),(R Z2299 u61 61),Z3495⟩,⟨Z424,(R Z1533 u96 96),(R u57 (R u50 Z2496 50) 57),Z3780⟩,⟨(R u71 Z727 71),(R Z1875 u5 5),(R u50 Z2760 50),Z3930⟩,⟨Z982,Z2060,(R u57 Z2928 57),(R Z4018 u29 29)⟩⟩,⟨⟨⟨Z189,Z4156,Z189,Z189⟩,(R Z1318 u122 122),Z2336,Z3566⟩,⟨Z473,Z1693,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3829⟩,⟨(R u65 Z834 65),(R u6 Z1918 6),(R Z2800 u114 114),(R Z3952 u29 29)⟩,⟨Z1045,(R u121 Z2104 121),(R (R Z3205 u122 122) u125 125),Z4042⟩⟩,⟨⟨(R u71 Z303 71),Z1415,(R u112 Z2366 112),Z3656⟩,⟨(R (R Z551 u28 28) u44 44),Z1749,Z2681,Z3878⟩,⟨(R Z894 u114 114),Z1958,Z2835,Z3976⟩,⟨(R u70 Z1099 70),Z2161,Z3331,(R (R Z4063 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1213 u96 96),(R u112 (R u108 Z2260 108) 112),Z3417⟩,⟨(R u1 Z379 1),(R u32 Z1497 32),Z2421,Z3722⟩,⟨(R u6 Z653 6),(R (R Z1823 u44 44) u52 52),Z2745,(R Z3911 u29 29)⟩,⟨Z948,Z2005,Z2892,Z4004⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1275,Z2309,Z3508⟩,⟨Z434,(R u1 Z1644 1),(R u57 Z2503 57),Z3787⟩,⟨(R u112 Z778 112),Z1883,(R u50 Z2765 50),(R Z3934 u60 60)⟩,⟨Z1000,(R u57 Z2072 57),(R u121 Z2944 121),Z4023⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4162 u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1356,Z2348,Z3613⟩,⟨Z503,(R u50 Z1701 50),(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨Z847,(R u6 Z1924 6),(R Z2805 u114 114),Z3958⟩,⟨Z1057,Z2112,(R u63 (R u31 Z3231 31) 63),Z4046⟩⟩,⟨⟨(R u71 Z311 71),(R Z1422 u96 96),(R u112 Z2371 112),Z3665⟩,⟨Z587,Z1760,Z2691,Z3882⟩,⟨Z898,(R u7 Z1968 7),Z2844,Z3982⟩,⟨Z1105,Z2188,Z3339,(R Z4068 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1237 u27 27) u29 29),(R u108 Z2265 108),Z3434⟩,⟨(R u65 Z403 65),Z1513,(R u112 (R u108 Z2472 108) 112),Z3746⟩,⟨(R u70 Z667 70),(R u108 Z1839 108),(R Z2751 u125 125),Z3917⟩,⟨Z954,(R Z2033 u48 48),Z2906,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4134,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1293 u28 28) u58 58),(R Z2323 u125 125),Z3514⟩,⟨Z443,(R u65 Z1673 65),(R u121 Z2531 121),Z3803⟩,⟨(R u1 Z804 1),Z1890,(R u50 Z2771 50),Z3941⟩,⟨Z1004,(R u57 Z2080 57),(R u108 Z3098 108),(R Z4029 u60 60)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1373 u95 95) u123 123),(R u112 Z2357 112),Z3620⟩,⟨Z519,(R u50 Z1710 50),(R Z2641 u123 123),Z3861⟩,⟨(R u50 Z858 50),(R u70 Z1940 70),(R u63 Z2811 63),Z3968⟩,⟨(R u6 Z1074 6),Z2135,(R u112 Z3304 112),Z4052⟩⟩,⟨⟨Z315,Z1462,Z2382,Z3691⟩,⟨Z612,Z1775,(R Z2695 u114 114),Z3896⟩,⟨Z925,(R u7 Z1976 7),(R Z2856 u127 127),(R Z3986 u27 27)⟩,⟨(R u71 Z1148 71),(R (R Z2195 u44 44) u59 59),Z3372,(R (R Z4074 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4114,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 Z1252 121),(R u108 Z2269 108),Z3443⟩,⟨(R u65 Z412 65),Z1525,(R u112 Z2485 112),Z3763⟩,⟨(R u70 Z677 70),Z1860,Z2755,Z3921⟩,⟨(R (R Z975 u28 28) u52 52),(R u112 Z2048 112),Z2910,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1306,(R Z2328 u125 125),Z3550⟩,⟨Z463,(R u65 Z1682 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3825⟩,⟨(R u65 Z824 65),(R Z1901 u69 69),Z2787,Z3947⟩,⟨Z1037,(R u121 Z2096 121),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4034 u29 29)⟩⟩,⟨⟨(R u7 Z287 7),Z1405,Z2361,Z3645⟩,⟨Z529,(R Z1744 u114 114),(R Z2646 u123 123),Z3874⟩,⟨Z872,(R u70 Z1949 70),(R u63 Z2820 63),Z3972⟩,⟨(R u70 Z1091 70),(R Z2142 u58 58),Z3319,Z4058⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1478 u95 95) u125 125),(R u63 Z2399 63),Z3710⟩,⟨Z622,Z1789,(R Z2721 u61 61),Z3902⟩,⟨Z931,(R u71 Z1991 71),(R (R Z2880 u52 52) u64 64),Z3992⟩,⟨Z1163,(R u112 (R u108 Z2250 108) 112),Z3378,(R Z4080 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4087 u29 29) u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1196,(R u112 (R u108 Z2256 108) 112),Z3386⟩,⟨Z368,(R u32 Z1493 32),(R u112 Z2413 112),Z3718⟩,⟨(R u6 Z638 6),Z1799,Z2730,Z3908⟩,⟨Z942,(R u71 Z2002 71),Z2887,Z3997⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4121,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1261 121),(R Z2301 u61 61),Z3500⟩,⟨Z425,(R u32 (R u31 Z1589 31) 32),(R u57 (R u50 Z2497 50) 57),Z3782⟩,⟨(R u71 Z730 71),(R Z1876 u5 5),Z2761,Z3931⟩,⟨Z986,Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4020⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4158,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1319 u122 122),Z2337,Z3568⟩,⟨Z474,Z1695,Z2594,Z3830⟩,⟨(R u65 Z837 65),(R u6 Z1920 6),(R Z2801 u114 114),Z3955⟩,⟨Z1048,(R u121 Z2106 121),(R (R Z3206 u122 122) u125 125),Z4043⟩⟩,⟨⟨(R u71 Z308 71),Z1416,(R u112 Z2367 112),Z3658⟩,⟨(R (R Z553 u28 28) u44 44),Z1751,Z2682,Z3879⟩,⟨(R Z895 u114 114),(R u7 Z1962 7),Z2836,Z3979⟩,⟨(R u70 Z1100 70),(R Z2168 u122 122),Z3333,(R Z4065 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1216,(R u112 (R u108 Z2261 108) 112),Z3427⟩,⟨(R u1 Z385 1),Z1499,(R Z2434 u127 127),Z3733⟩,⟨Z656,(R (R Z1824 u44 44) u52 52),(R Z2747 u125 125),(R Z3912 u29 29)⟩,⟨Z950,Z2011,Z2896,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1277,Z2315,Z3509⟩,⟨Z437,(R u1 Z1647 1),(R u121 Z2525 121),Z3789⟩,⟨(R Z786 u96 96),Z1884,(R u50 Z2766 50),Z3935⟩,⟨Z1001,(R u57 Z2074 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4163,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1370 u95 95) u123 123),(R Z2351 u48 48),Z3615⟩,⟨Z506,Z1704,(R (R Z2619 u52 52) u59 59),Z3839⟩,⟨(R u50 Z849 50),(R u6 Z1925 6),Z2806,Z3959⟩,⟨(R u6 Z1060 6),Z2117,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4048 u27 27)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1427 u96 96),Z2372,Z3670⟩,⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z1763,Z2692,Z3883⟩,⟨Z902,(R u7 Z1971 7),Z2845,Z3983⟩,⟨(R u71 Z1139 71),(R (R Z2191 u44 44) u59 59),Z3341,(R Z4071 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4110 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1246 121),(R u112 (R u108 Z2266 108) 112),Z3437⟩,⟨(R u65 Z405 65),Z1514,(R u112 (R u108 Z2473 108) 112),Z3749⟩,⟨(R u70 Z668 70),(R u108 Z1842 108),(R Z2752 u125 125),Z3918⟩,⟨(R Z972 u28 28),(R Z2035 u48 48),Z2907,(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2325 u125 125),Z3519⟩,⟨Z450,(R u65 Z1676 65),(R u121 Z2532 121),Z3805⟩,⟨(R u1 Z806 1),Z1892,Z2781,Z3942⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),(R u57 Z2081 57),(R (R Z3100 u122 122) u123 123),Z4030⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1374 u95 95) u123 123),(R u112 Z2358 112),Z3623⟩,⟨Z522,Z1715,(R Z2642 u123 123),Z3866⟩,⟨(R u50 Z860 50),(R u70 Z1941 70),(R u63 Z2814 63),Z3969⟩,⟨(R u6 Z1076 6),(R (R Z2138 u44 44) u58 58),(R u112 Z3307 112),Z4053⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1471,Z2393,Z3696⟩,⟨Z616,Z1778,(R Z2697 u114 114),Z3897⟩,⟨Z926,(R u7 Z1977 7),(R Z2857 u127 127),(R Z3987 u29 29)⟩,⟨(R u71 Z1152 71),(R Z2196 u59 59),Z3373,(R Z4075 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4117,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1255 121),(R u108 Z2273 108),Z3456⟩,⟨Z417,Z1526,Z2488,Z3775⟩,⟨(R u70 Z679 70),Z1866,Z2757,Z3927⟩,⟨(R (R Z976 u28 28) u52 52),Z2049,Z2911,Z4015⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,Z1307,Z2329,Z3557⟩,⟨Z466,(R u65 Z1684 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3826⟩,⟨(R u65 Z828 65),(R u6 Z1912 6),Z2788,Z3948⟩,⟨Z1039,(R u121 Z2098 121),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4036⟩⟩,⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z1409,Z2362,Z3652⟩,⟨Z532,(R Z1745 u114 114),Z2678,Z3875⟩,⟨Z873,(R u70 Z1950 70),(R u63 Z2823 63),(R Z3973 u60 60)⟩,⟨(R u70 Z1093 70),(R (R Z2143 u44 44) u58 58),Z3320,Z4059⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1479 u125 125),(R (R Z2404 u15 15) u48 48),Z3712⟩,⟨Z625,Z1794,(R Z2722 u61 61),Z3904⟩,⟨Z933,(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64),Z3993⟩,⟨(R u32 Z1178 32),(R u108 Z2252 108),Z3380,(R Z4081 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1202,(R u108 Z2257 108),Z3388⟩,⟨(R u1 Z373 1),(R u32 Z1494 32),(R u112 Z2415 112),Z3719⟩,⟨(R u6 Z642 6),Z1800,Z2736,(R Z3909 u27 27)⟩,⟨Z945,(R u71 Z2003 71),Z2888,Z3998⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4123,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1269,(R Z2302 u61 61),Z3501⟩,⟨Z431,(R u32 (R u31 Z1595 31) 32),(R u57 Z2499 57),Z3784⟩,⟨(R Z735 u95 95),Z1880,Z2762,Z3932⟩,⟨Z992,(R u57 Z2067 57),(R u121 Z2942 121),Z4021⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4159 u60 60),(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1320 u122 122),Z2339,Z3569⟩,⟨Z478,(R u50 Z1696 50),(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨Z840,(R u6 Z1921 6),(R Z2802 u114 114),Z3956⟩,⟨(R Z1051 u69 69),(R u121 Z2107 121),(R (R Z3207 u122 122) u125 125),Z4044⟩⟩,⟨⟨(R u71 Z309 71),Z1417,(R u112 Z2368 112),Z3661⟩,⟨(R u108 Z569 108),Z1752,Z2683,Z3880⟩,⟨(R Z896 u114 114),(R u7 Z1965 7),Z2838,Z3980⟩,⟨(R u70 Z1102 70),Z2170,Z3335,(R Z4066 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1225 57),(R u112 (R u108 Z2262 108) 112),Z3432⟩,⟨(R u65 Z396 65),Z1500,(R u112 (R u108 Z2466 108) 112),Z3735⟩,⟨(R u70 Z661 70),(R (R Z1825 u44 44) u52 52),(R Z2748 u125 125),Z3915⟩,⟨Z951,Z2017,Z2897,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4129 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1291 u28 28) u58 58),Z2317,Z3510⟩,⟨Z440,Z1661,(R u121 Z2528 121),Z3791⟩,⟨(R u1 Z795 1),Z1886,Z2767,Z3936⟩,⟨Z1002,(R u57 Z2076 57),(R u108 Z3095 108),Z4027⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4165 u60 60),(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1371 u95 95) u123 123),(R Z2353 u48 48),Z3616⟩,⟨Z510,(R u50 Z1705 50),Z2624,Z3840⟩,⟨(R u50 Z854 50),(R u70 Z1935 70),Z2807,Z3960⟩,⟨(R u6 Z1063 6),Z2122,Z3301,(R Z4049 u29 29)⟩⟩,⟨⟨(R u71 Z313 71),Z1459,Z2374,Z3689⟩,⟨Z609,Z1768,Z2693,Z3884⟩,⟨(R (R Z919 u23 23) u27 27),(R u7 Z1973 7),(R Z2853 u127 127),Z3984⟩,⟨(R u71 Z1142 71),(R (R Z2193 u44 44) u59 59),Z3351,(R Z4072 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4111,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1249 121),(R u112 (R u108 Z2267 108) 112),Z3439⟩,⟨(R u65 Z409 65),Z1516,(R u112 (R u108 Z2474 108) 112),Z3756⟩,⟨(R u70 Z673 70),Z1848,Z2753,Z3919⟩,⟨(R (R Z973 u28 28) u52 52),(R u112 Z2039 112),Z2908,(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4136,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1297,(R Z2326 u125 125),Z3521⟩,⟨Z457,(R u65 Z1679 65),(R Z2537 u114 114),Z3806⟩,⟨(R u1 Z809 1),Z1895,Z2782,Z3944⟩,⟨Z1032,(R u57 Z2083 57),Z3158,Z4032⟩⟩,⟨⟨(R u70 Z279 70),Z1403,(R u112 Z2359 112),Z3633⟩,⟨Z524,(R Z1742 u114 114),(R Z2644 u123 123),Z3868⟩,⟨(R u50 Z863 50),(R u70 Z1944 70),(R u63 Z2817 63),Z3970⟩,⟨(R u70 Z1086 70),(R (R Z2140 u44 44) u58 58),Z3317,Z4054⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1476 u95 95) u125 125),(R u63 Z2394 63),Z3707⟩,⟨Z618,Z1784,(R Z2699 u114 114),Z3900⟩,⟨Z928,(R u7 Z1978 7),(R Z2858 u127 127),(R Z3988 u29 29)⟩,⟨(R u71 Z1155 71),Z2209,Z3375,(R Z4078 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4118,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1257 121),Z2276,Z3458⟩,⟨Z421,(R Z1528 u96 96),(R u57 (R u50 Z2490 50) 57),Z3776⟩,⟨(R u71 Z714 71),Z1869,(R u50 Z2758 50),Z3928⟩,⟨(R (R Z977 u28 28) u52 52),(R u112 Z2051 112),(R u57 Z2926 57),Z4016⟩⟩,⟨⟨⟨Z163,Z4154,Z163,Z163⟩,Z1312,Z2334,Z3563⟩,⟨Z468,(R u65 Z1685 65),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3827⟩,⟨(R u65 Z830 65),(R u6 Z1914 6),Z2793,(R Z3950 u27 27)⟩,⟨Z1041,(R u121 Z2100 121),Z3199,Z4037⟩⟩,⟨⟨(R u71 Z301 71),Z1410,Z2363,Z3653⟩,⟨(R Z548 u28 28),Z1746,Z2679,Z3876⟩,⟨Z882,(R u70 Z1951 70),(R Z2829 u23 23),(R Z3974 u60 60)⟩,⟨(R u70 Z1095 70),(R u108 Z2156 108),Z3321,(R Z4060 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1480 u95 95) u125 125),(R u112 Z2409 112),Z3713⟩,⟨(R Z627 u69 69),Z1796,(R Z2726 u61 61),Z3905⟩,⟨Z935,(R u71 Z1997 71),(R Z2883 u64 64),Z3994⟩,⟨(R u32 Z1181 32),(R u108 Z2253 108),Z3382,(R Z4084 u29 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
