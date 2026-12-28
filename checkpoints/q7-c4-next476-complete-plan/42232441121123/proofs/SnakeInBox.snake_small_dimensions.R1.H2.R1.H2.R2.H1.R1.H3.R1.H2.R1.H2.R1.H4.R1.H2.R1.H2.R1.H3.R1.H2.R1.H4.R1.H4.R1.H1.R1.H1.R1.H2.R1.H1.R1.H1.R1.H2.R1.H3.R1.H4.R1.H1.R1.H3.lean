import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362386518) (lf 155653) (lf 155653)) (lf 128105521160359) (lf 128106595131529) (lf 9445818464107210014928)) (node (node (lf 1302663) (lf 15704342545) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 1745091) (lf 3350935)) (node (node (lf 84626873552489231146975240) (lf 117661971955796) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16711622825) (lf 8523571231) (lf 3178809)) (node (lf 270367) (lf 4094107681) (lf 1071986469458493610) (lf 3506535))) (node (node (node (lf 73733) (lf 1105937) (lf 73733) (lf 73733)) (lf 58827831861283) (lf 129206375243971) (lf 141303956185273)) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 121510599237781) (lf 3162383)) (node (node (lf 10404224882845128286226) (lf 128657491050586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 195720318304324) (lf 3490115)) (node (lf 11476983971) (lf 1614019) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 15906480331) (lf 141304224653501)) (node (node (lf 10182728842672787832836) (lf 138549740404776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 34638307680279) (lf 119311307448473) (lf 3473689)) (node (node (lf 2214830101) (lf 17047617662) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 130857454854342) (lf 3211601)) (node (lf 56628540153895) (lf 954875284611965060) (lf 13503516619794991923246) (lf 3416479))) (node (node (node (lf 1286289) (lf 11274616849) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 16040730831) (lf 141304359002361)) (node (node (lf 84023517438318590189256710) (lf 119859250413626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639543) (lf 139103053717661) (lf 3457321)) (node (lf 4228128799) (lf 69823216672815) (lf 1117024664621465768) (lf 3318163)) (node (lf 6715398561535624495238) (lf 127008023109831) (lf 140203773485231) (lf 1187845)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436128358) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 8560262138234951729288) (lf 9445818464106941382832)) (node (node (lf 1695903) (lf 16643981329) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 1761427) (lf 3514795)) (node (node (lf 10330428900450345582600) (lf 16107864148) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1531963) (lf 23622975520) (lf 3522875)) (node (lf 88521357631641) (lf 1441185969646010400) (lf 8389501035) (lf 3457387))) (node (node (node (lf 1122437) (lf 11274616839) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 129207314768067) (lf 140754200363192)) (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (lf 3959840787) (lf 188022327394326) (lf 3293455)) (node (node (lf 102814874558611) (lf 139652607492186) (lf 102814874558611) (lf 102814874558611)) (lf 104466155389082) (lf 195720318058532) (lf 3227975)) (node (lf 3020202019) (lf 1613893) (lf 1135039063399415980) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 15704342535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 14832738501) (lf 140754468831420)) (node (node (lf 10537345173) (lf 116560447045686) (lf 10537345173) (lf 10537345173)) (lf 11437233557518980268054) (lf 977398781112287384) (lf 3195163)) (node (lf 10537361557) (lf 1564735) (lf 1071984270166769830) (lf 3391829)) (node (lf 56628540203047) (lf 56630151028807) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 1679493) (lf 12482723857) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 1071971074416656582) (lf 141304291885304)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 3825541145) (lf 745559) (lf 3309867)) (node (lf 4228112407) (lf 105015911309471) (lf 61030211084363) (lf 3490145)) (node (lf 1384489) (lf 1646665) (lf 9372026984762366017710) (lf 10201636888)))) (node (node (node (node (lf 1204359) (lf 1966213) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 58829979623499) (lf 2039929)) (node (node (lf 139273) (lf 17046683665) (lf 139273) (lf 139273)) (lf 3288719405) (lf 1744981) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 119861129461846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94902964506261946789871642) (lf 7181492323) (lf 3350935)) (node (lf 1335331) (lf 1597507) (lf 68726792478765) (lf 3162479))) (node (node (node (lf 1105927) (lf 12482723847) (lf 1105927) (lf 1105927)) (lf 129204361715875) (lf 5167996997) (lf 2072701)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 12617973908) (lf 118761685827734) (lf 3277077)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 8389107771) (lf 1612349146651181094) (lf 3424585)) (node (lf 11611185315) (lf 5704818755) (lf 1957999) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 16643981319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307651620) (lf 1695823) (lf 8523735103)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 14832853195) (lf 3522845)) (node (lf 12684894365) (lf 8523341883) (lf 132506789404841) (lf 3539285)) (node (lf 127004935774371) (lf 98530627489893313900199942) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 918828892453732484) (lf 14227767313) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 12396576851988690042896) (lf 3162371)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 11511308765289750265880) (lf 712783) (lf 3244337)) (node (lf 12819112095) (lf 140200551833775) (lf 13355938164705535475786) (lf 3391845)) (node (lf 31339370061861) (lf 1477224663142154248) (lf 132507192107241) (lf 12214902838)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 12175328513094859710530) (lf 25233924152)) (node (node (lf 1187977) (lf 102264782405656) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 186922681532436) (lf 3244301)) (node (node (lf 7969822190145161560200) (lf 136353804124246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834533905444192282) (lf 7181459491) (lf 3506497)) (node (lf 3422871587) (lf 5033746499) (lf 139104396091627) (lf 3342703))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 7315497029) (lf 208915598770236)) (node (node (lf 1220629) (lf 119858042454056) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 136903762043081) (lf 3277079)) (node (node (lf 981886983818403986) (lf 138554169589866) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107373) (lf 131407277777095) (lf 3195211)) (node (lf 30239321546787) (lf 97926090784102505085681668) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 630801) (lf 17046683655) (lf 630801) (lf 630801)) (lf 15906218155) (lf 7449731143) (lf 140754603065534)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 139103053766869) (lf 3227943)) (node (lf 14832607389) (lf 8523341871) (lf 136905372803273) (lf 3473751)) (node (lf 100617059360931) (lf 127007486189767) (lf 140203773485287) (lf 1105925))) (node (node (node (lf 9961593105864873607174) (lf 14630469649) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 941365585509941392) (lf 3227907)) (node (node (lf 7896026202252887867526) (lf 16107765832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107875993) (lf 1040415) (lf 3408183)) (node (lf 855771900802187414) (lf 1144019321196298398) (lf 131407546245323) (lf 3359079)) (node (lf 10920724715757726105608) (lf 128107668906183) (lf 141303419363505) (lf 13422862408))))) (node (node (node (node (node (lf 286739) (lf 14630469637) (lf 286739) (lf 286739)) (lf 128104447402121) (lf 8560262142083443769540) (lf 9445818464107210014896)) (node (node (lf 1433735) (lf 15704662122) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 1745043) (lf 3416479)) (node (node (lf 10330428900450345598996) (lf 119860995244116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622809) (lf 8523538511) (lf 3359035)) (node (lf 2214830105) (lf 4094042145) (lf 129758144315562) (lf 3539303))) (node (node (node (lf 172037) (lf 1187975) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 129207314784459) (lf 141303956054201)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 990910679573102740) (lf 3211535)) (node (node (lf 10404368998033204142098) (lf 16107913306) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 195720318304292) (lf 3227973)) (node (lf 93469629776035) (lf 13624729795) (lf 139104396091597) (lf 3473779))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 14027432133) (lf 141304224522429)) (node (node (lf 10268876947) (lf 139649252048936) (lf 10268876947) (lf 10268876947)) (lf 30239992635415) (lf 136903762026649) (lf 3490073)) (node (node (lf 4093878293) (lf 138555109113976) (lf 4093878293) (lf 4093878293)) (lf 16980091053) (lf 130857454854310) (lf 3244369)) (node (lf 30239724199971) (lf 1630279) (lf 13503584176538449985582) (lf 3441021))) (node (node (node (lf 1417361) (lf 11275477032) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 13893198023) (lf 141304359002353)) (node (node (lf 84023517546404981246148614) (lf 126456320278586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772715033) (lf 995415378645057692) (lf 3195179)) (node (lf 270367) (lf 69823216672799) (lf 1080992019110232232) (lf 3342687)) (node (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 140203773452495) (lf 1089553)))) (node (node (node (node (lf 1204357) (lf 15704342533) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 9445818463007429755056)) (node (node (lf 1695919) (lf 16644186232) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 1794243) (lf 3547567)) (node (node (lf 84122774184073) (lf 136353669906516) (lf 84122774184073) (lf 84122774184073)) (lf 34638710399019) (lf 843875) (lf 3178813)) (node (lf 88521290514576) (lf 1441185969645944864) (lf 7315742797) (lf 3195245))) (node (node (node (lf 1220741) (lf 11275395112) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 981897982156300482) (lf 140754200232120)) (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 11289668611578869858322) (lf 14564384967) (lf 3326223)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 1892455) (lf 3342663)) (node (lf 3020234789) (lf 46734143692867) (lf 1080994218401956012) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 15704580202) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 15906480325) (lf 140754468700348)) (node (node (lf 14295441557) (lf 117659958689846) (lf 14295441557) (lf 14295441557)) (lf 11437260579666835849238) (lf 1117012018962530456) (lf 3244315)) (node (lf 12684861595) (lf 4228341815) (lf 130857387475110) (lf 3424597)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 132507192090831) (lf 3359103))) (node (node (node (lf 1417373) (lf 12483436602) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 1712209) (lf 141304291885296)) (node (node (lf 118208171548823) (lf 138550948364346) (lf 118208171548823) (lf 118208171548823)) (lf 8120639529) (lf 745551) (lf 3457325)) (node (lf 253975) (lf 140200551866551) (lf 61030211084331) (lf 3514795)) (node (lf 26940786663461) (lf 44535120453701) (lf 8855513644349823500462) (lf 11274616837)))) (node (node (node (node (lf 1335431) (lf 16643981317) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 58829979639883) (lf 3080313)) (node (node (lf 270353) (lf 17046839422) (lf 270353) (lf 270353)) (lf 3288719401) (lf 22817710148) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 6913024067) (lf 3375425)) (node (lf 2617548835) (lf 4765294659) (lf 8389501005) (lf 3244399))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 7315497035) (lf 25502392428)) (node (node (lf 1220755) (lf 109962437656616) (lf 1220755) (lf 1220755)) (lf 12349374612) (lf 119311441764553) (lf 3162391)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 8389107757) (lf 13208364209366475784230) (lf 3457353)) (node (lf 11611218085) (lf 5167980613) (lf 69826438324327) (lf 3473785))) (node (node (node (lf 7379454313395251101828) (lf 16644104312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686315) (lf 663631) (lf 210015244632126)) (node (node (lf 30238247673875) (lf 16107618358) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 14832853147) (lf 3359011)) (node (lf 14832378013) (lf 4228309039) (lf 136904835915977) (lf 3359063)) (node (lf 100617059377319) (lf 113812943986883) (lf 132507192058031) (lf 3506559))) (node (node (node (lf 253969) (lf 14228267092) (lf 253969) (lf 253969)) (lf 3154468903) (lf 114912858317001) (lf 3187075)) (node (node (lf 118209782210711) (lf 119860189937736) (lf 118209782210711) (lf 118209782210711)) (lf 12416639145) (lf 1040471) (lf 3309873)) (node (lf 10671579287) (lf 140200551833759) (lf 13355938164705535475754) (lf 3424613)) (node (lf 26940786647049) (lf 1477224663142137864) (lf 132507192107217) (lf 12482723845)))) (node (node (node (node (lf 1597603) (lf 17046683653) (lf 1597603) (lf 1597603)) (lf 58827026571307) (lf 12175328519692063703115) (lf 25233924152)) (node (node (lf 1319057) (lf 109961363914776) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 186922681532436) (lf 3260685)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 7315677253) (lf 3522881)) (node (lf 87650737709102135901454371) (lf 11880144576919061954627) (lf 132507057873101) (lf 3482023))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 1053944579064430763) (lf 14027432139) (lf 208915598770236)) (node (node (lf 46730922074131) (lf 128654135607336) (lf 46730922074131) (lf 46730922074131)) (lf 31339772796951) (lf 119311441666201) (lf 3375385)) (node (node (lf 981886983952621714) (lf 139653681234026) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107357) (lf 131407277777063) (lf 3244363)) (node (lf 56627600613411) (lf 918844288368394372) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 237573) (lf 17046757502) (lf 237573) (lf 237573)) (lf 11879686309) (lf 909391) (lf 17181958334)) (node (node (lf 47832446984211) (lf 109963645616186) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 139103053766861) (lf 3309863)) (node (lf 8117414157133615939732) (lf 8523341855) (lf 136905372803241) (lf 3539287)) (node (lf 127005338427555) (lf 127008023060679) (lf 131407411994831) (lf 1089543))) (node (node (node (lf 1302673) (lf 14630920282) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 1080978823360118928) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 136352864600136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 6107619407) (lf 3424567)) (node (lf 1318945) (lf 1144019321196232862) (lf 130307900137643) (lf 3408231)) (node (lf 10920724719606218145800) (lf 128106595147913) (lf 141303419347177) (lf 14227767301))))) (node (node (node (node (node (lf 548883) (lf 14630821978) (lf 548883) (lf 548883)) (lf 101716168319113) (lf 7969930299079227113608) (lf 8892402629997261095088)) (node (node (lf 1695879) (lf 1966097) (lf 1695879) (lf 1695879)) (lf 12819226795) (lf 1794263) (lf 3449251)) (node (node (lf 10330428896601853558792) (lf 126458065109076) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614182553) (lf 12913288354633530064926) (lf 3391803)) (node (lf 270365) (lf 11806195463340117327904) (lf 130857655943338) (lf 3359083))) (node (node (node (lf 303109) (lf 10200743943) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 129206509461699) (lf 136904835801273)) (node (node (lf 1812111379) (lf 128653061865496) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 1761367) (lf 3244303)) (node (node (lf 102815008792731) (lf 136354072559706) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 195719646969892) (lf 3162439)) (node (lf 1351717) (lf 1630403) (lf 139104396091565) (lf 3506547))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 14832771277) (lf 139104127525053)) (node (node (lf 10537312403) (lf 102266795671606) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835947558) (lf 136903761928345) (lf 3522841)) (node (node (lf 10478020867438799962132) (lf 139654620758136) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 16980091037) (lf 1071984270166769830) (lf 3342673)) (node (lf 56628003266595) (lf 56629748359235) (lf 13503584176538181550126) (lf 3473789))) (node (node (node (lf 1679505) (lf 12214255633) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 16040714443) (lf 141304358969585)) (node (node (lf 84023517546408279781031942) (lf 128655343566906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136297) (lf 1135028616763637916) (lf 3244331)) (node (lf 2080595991) (lf 96114251522628260181950494) (lf 1117020816129196200) (lf 3408225)) (node (lf 8486322024707362447494) (lf 8486430125394151096454) (lf 140203773452463) (lf 1187973)))) (node (node (node (node (lf 1335429) (lf 15704563818) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 811059)) (node (node (lf 927837191354318982) (lf 16912449553) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 1794195) (lf 3383707)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 34638576115755) (lf 876643) (lf 3277117)) (node (lf 88521290481808) (lf 1441185969377509408) (lf 7315742765) (lf 3309933))) (node (node (node (lf 1351813) (lf 12214255623) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 1053955576194228418) (lf 136904768684216)) (node (node (lf 3422773267) (lf 139648178307096) (lf 3422773267) (lf 3422773267)) (lf 12685090981) (lf 14564384919) (lf 3178773)) (node (node (lf 102815008776339) (lf 16108011622) (lf 102815008776339) (lf 102815008776339)) (lf 4094124077) (lf 61029808365607) (lf 3375433)) (node (lf 10773096719422698307588) (lf 4899512387) (lf 1135037413930401964) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 1966087) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 15906611405) (lf 139104060407996)) (node (node (lf 14295474325) (lf 119858981978166) (lf 14295474325) (lf 14295474325)) (lf 105015777091735) (lf 1794139) (lf 3277083)) (node (lf 14832345243) (lf 4228341807) (lf 136905372803303) (lf 3473749)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 1679517) (lf 13422362641) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 5436465225) (lf 141304291852528)) (node (node (lf 118209782161559) (lf 139650460008506) (lf 118209782161559) (lf 118209782161559)) (lf 8120639513) (lf 1040475) (lf 3178801)) (node (lf 516127) (lf 140200551866543) (lf 59930565173323) (lf 3539297)) (node (lf 22542605918217) (lf 1477224663142154308) (lf 9372026984762097385646) (lf 11275378728)))) (node (node (node (node (lf 1597575) (lf 16644087928) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 58829979607107) (lf 25233924152)) (node (node (lf 401425) (lf 92369177608216) (lf 401425) (lf 401425)) (lf 3288703017) (lf 22817710100) (lf 3178765)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455804051482) (lf 6913024035) (lf 3408193)) (node (lf 3422855203) (lf 5033730115) (lf 8389500973) (lf 3285391))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 5436448837) (lf 208915598770236)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 12617810068) (lf 136903762043093) (lf 3211543)) (node (node (lf 837756402579759250) (lf 16108044394) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107741) (lf 1612345298024710182) (lf 3490121)) (node (lf 774711505958748292) (lf 5704851525) (lf 61030076833871) (lf 3506553))) (node (node (node (lf 237585) (lf 16912449543) (lf 237585) (lf 237585)) (lf 11611234469) (lf 647243) (lf 141304358887615)) (node (node (lf 47830433718291) (lf 136351656640566) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 121510733373595) (lf 3227941)) (node (lf 12684861589) (lf 4228309023) (lf 136904835915945) (lf 3408215)) (node (lf 127005338443943) (lf 127007083520195) (lf 140203907735759) (lf 3539327))) (node (node (node (lf 385041) (lf 14362001425) (lf 385041) (lf 385041)) (lf 4228243495) (lf 132505178595529) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 126457259802696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639129) (lf 712735) (lf 3277107)) (node (lf 12819095707) (lf 860289795624386718) (lf 13355929156955920744490) (lf 3457381)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 141303419363561) (lf 12483338298)))) (node (node (node (node (lf 873787397950718084) (lf 17046741118) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 120410416455883) (lf 25233924152)) (node (node (lf 1450129) (lf 116558433779736) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 14564368533) (lf 3293453)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 6644342821) (lf 3547567)) (node (lf 11208532131) (lf 13356277955) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 13758980293) (lf 208915598770236)) (node (node (lf 46731190509587) (lf 16107503656) (lf 46731190509587) (lf 46731190509587)) (lf 31339772698647) (lf 136903762043033) (lf 3408153)) (node (node (lf 1286173) (lf 16644964472) (lf 1286173) (lf 1286173)) (lf 16980091067) (lf 128108608413863) (lf 3342667)) (node (lf 30239724216359) (lf 954873085387358340) (lf 69826438291535) (lf 3375485))) (node (node (node (lf 630813) (lf 10200743953) (lf 630813) (lf 630813)) (lf 12685025453) (lf 14027448523) (lf 140754603065534)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 3825655849) (lf 139103053766813) (lf 3408169)) (node (lf 1302559) (lf 69823216705591) (lf 132506789159081) (lf 3359067)) (node (lf 127005875298467) (lf 127007486173379) (lf 131407411994799) (lf 1106053))) (node (node (node (lf 1433745) (lf 15435874321) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 1761493) (lf 3260675)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 8523571287) (lf 3473719)) (node (lf 2214846489) (lf 1144019320927797406) (lf 130857723322570) (lf 3424615)) (node (lf 10920724719606218129416) (lf 128107132035269) (lf 132507057856721) (lf 14228168788))))) (node (node (node (node (node (lf 548899) (lf 15435874309) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 8560226109437932765320) (lf 9445818464107209818288)) (node (node (lf 1433759) (lf 1966225) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 1761475) (lf 3482023)) (node (node (lf 10330428900450345598984) (lf 128657088397396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1116994424628641944) (lf 663585) (lf 3440955)) (node (lf 270361) (lf 1441185969646010416) (lf 1941613) (lf 3391851))) (node (node (node (lf 565253) (lf 10201653272) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 129207314800843) (lf 140754200363224)) (node (node (lf 3422724115) (lf 16107372568) (lf 3422724115) (lf 3422724115)) (lf 3959840803) (lf 5839052823) (lf 3260687)) (node (node (lf 120407194837147) (lf 138553095848026) (lf 120407194837147) (lf 120407194837147)) (lf 103366643761306) (lf 1603340847549022244) (lf 3211591)) (node (lf 2751766563) (lf 1663171) (lf 1135039063399416012) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 15436144742) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 15906513101) (lf 140754468831452)) (node (node (lf 14295408787) (lf 109963377180726) (lf 14295408787) (lf 14295408787)) (lf 11437260579666835947542) (lf 1117012018962530504) (lf 3162395)) (node (node (lf 10805813403) (lf 139654889193596) (lf 10805813403) (lf 10805813403)) (lf 1135011022429847708) (lf 127558852591782) (lf 3375445)) (node (lf 56628540137507) (lf 47834058006599) (lf 132507192090855) (lf 3506557))) (node (node (node (lf 1286277) (lf 12215001142) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 16040714439) (lf 141304224751857)) (node (node (lf 100615582834835) (lf 16107651130) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 1135028616360984732) (lf 3260715)) (node (lf 253979) (lf 105015911309487) (lf 1925227) (lf 3440993)) (node (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 9372026984762366017742) (lf 10200743941)))) (node (node (node (node (lf 1597573) (lf 1966085) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 1663051) (lf 24831082546)) (node (node (lf 1187857) (lf 16912621692) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 981902380739608722) (lf 3178761)) (node (node (lf 119309428007061) (lf 139652204838996) (lf 119309428007061) (lf 119309428007061)) (lf 32439015923739) (lf 811043) (lf 3309887)) (node (lf 88521156264080) (lf 1441184869865881632) (lf 68726792478797) (lf 3342701))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 1679437) (lf 1153058409375531192)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 12617973924) (lf 14430036119) (lf 3227925)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 4094124061) (lf 1612349146651181126) (lf 3408201)) (node (lf 11342749859) (lf 46734412128323) (lf 1135039063399170220) (lf 3424633))) (node (node (node (lf 6198790635083801870468) (lf 1966215) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 8707854109071898132676) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 126456051843126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107859607) (lf 190221619118106) (lf 3490077)) (node (lf 10805813397) (lf 4228341791) (lf 132506789404873) (lf 3490133)) (node (lf 100616656707747) (lf 56630687948871) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 1679533) (lf 13422960712) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 5436448841) (lf 141304157634800)) (node (node (lf 100615985488019) (lf 116561655005256) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 745503) (lf 3211569)) (node (lf 10805829783) (lf 140200551866527) (lf 61030076801067) (lf 3375461)) (node (lf 26940786663433) (lf 1477220814650114056) (lf 9372022478413690945710) (lf 12214255621)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 12175256455500821782594) (lf 25233924152)) (node (node (lf 663569) (lf 100065759117336) (lf 663569) (lf 663569)) (lf 11215841098488869093392) (lf 186922681532436) (lf 3195149)) (node (node (lf 7969822190145161576584) (lf 16107880534) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584825526706189451290) (lf 7181459523) (lf 3440961)) (node (lf 2886000675) (lf 6644342851) (lf 13429788191944845393964) (lf 3309935))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 7315529805) (lf 25502392380)) (node (node (lf 1269907) (lf 117659019165736) (lf 1269907) (lf 1269907)) (lf 103366442385556) (lf 119311441764505) (lf 3227927)) (node (node (lf 981871590655615122) (lf 136355146301546) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658900734477227884572) (lf 13208364209366475784230) (lf 3162443)) (node (lf 1368103) (lf 5704884293) (lf 61030076833839) (lf 3539321))) (node (node (node (lf 368657) (lf 16912539772) (lf 368657) (lf 368657)) (lf 12684992683) (lf 647239) (lf 17181958382)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 120960977551514) (lf 3309861)) (node (lf 14832345237) (lf 8523341879) (lf 128108608430249) (lf 3424599)) (node (lf 127005875314855) (lf 118211393167559) (lf 140203907735727) (lf 57349))) (node (node (node (lf 647185) (lf 14362484822) (lf 647185) (lf 647185)) (lf 7449468967) (lf 132505178579145) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 128656283091016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622839) (lf 1040463) (lf 3359031)) (node (lf 12819095703) (lf 1144019321196298414) (lf 13355938164155175485482) (lf 3539301)) (node (lf 10920688686960707141640) (lf 119311039013063) (lf 141303419363537) (lf 13422362629)))) (node (node (node (node (lf 1089541) (lf 1187847) (lf 1089541) (lf 1089541)) (lf 58827831894059) (lf 129206509478091) (lf 141303956185305)) (node (node (lf 1712273) (lf 117657945423896) (lf 1712273) (lf 1712273)) (lf 1080961229026328720) (lf 14832803989) (lf 3326221)) (node (node (lf 50031738707987) (lf 126458467762266) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 7315431461) (lf 3391811)) (node (lf 11476967587) (lf 13624713411) (lf 139104127639757) (lf 3391859))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 14832738507) (lf 141304224653533)) (node (node (lf 46731190542357) (lf 136350717116456) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680295) (lf 136903762026697) (lf 3424537)) (node (node (lf 1946378261) (lf 16913399932) (lf 1946378261) (lf 1946378261)) (lf 139100906021037) (lf 131407143297191) (lf 3178833)) (node (lf 56628003282983) (lf 954875284410613892) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 9887797121271134814212) (lf 10201735192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 14027448519) (lf 17114710206)) (node (node (lf 84022336846697872777953286) (lf 117660227125306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825655833) (lf 139103053717709) (lf 3424553)) (node (lf 2214846491) (lf 69823216705583) (lf 136904835670185) (lf 3391835)) (node (lf 127005875364007) (lf 127008023044291) (lf 140203773485263) (lf 139269))) (node (node (node (lf 1695889) (lf 15436226662) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 1794261) (lf 3326211)) (node (node (lf 18143619768329) (lf 139651399532616) (lf 18143619768329) (lf 18143619768329)) (lf 12416524441) (lf 6107619359) (lf 3522871)) (node (lf 2214846489) (lf 4228259873) (lf 130857723322538) (lf 3457383)) (node (lf 128104447402149) (lf 128107668906181) (lf 141303419347153) (lf 14362001413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca4a4c2eb115d 0xb8430d494b8196 0x25360d782b28c37 0x724a7c1d10a8d) (w 0x1eaa4a8c4870912 0x183c30a879d0f9a 0x255634287c292a7 0x1a8c03c49578c66)) (q (w 0x19d43dd86a292b3 0x7244adc00900f2 0xd74329495d838e 0x16842cf807092bf) (w 0x258e3dc873e92c3 0x259634687ab0c25 0x148a4b1c9630d41 0x1f3437b4967834a))) (q (q (w 0x1a524b5c7ab12d3 0x2402f86710f72 0x19c6338800892db 0x1a5e02f86770d2d) (w 0x1104038496f8d46 0x25c62bf858504ca 0x1d1a4b9c4db00e1 0x12524bac4930d1a)) (q (w 0xb124bbc6830e92 0x36416349798382 0x25f6343877492f7 0xdbc32f497f8a42) (w 0x260e05c84949303 0x1bf44c2c79b0efd 0x26261628531130f 0x37606e80db12b9)))) (q (q (q (w 0x262e3b887c10f59 0x17544c6c6630cad 0xdbc1b6808c931f 0x264e28685769323) (w 0x2324cac6650cad 0x1f343c24997851a 0x15c24ccc7bd0f0b 0x16124cdc50d0b12)) (q (w 0x15542a3499d8b8e 0x8d42c2499f83a2 0x265e23389969343 0x148a4d1c26b0445) (w 0xed429249a58a16 0x26a63e68778934f 0x1b9e36687950dcd 0x18224d5c2f705a9))) (q (q (w 0x1ea439449ad8b9e 0x26be3d887d08e53 0x26c61e7845b0a5d 0x26ce34387b30c39) (w 0xfbc39ac6890e69 0x26ce4d986e0936b 0x26de2a785cf0a91 0x1a344dcc7ab0c39)) (q (w 0x26f634687029377 0x1eca36cc7a90db1 0x142c29249bf8f36 0x1eb434187711383) (w 0x270e01380250c32 0x1eaa4e2c3c90a5d 0x272629789c79352 0x1eac4e5c7cd0f95))))) (q (q (q (q (w 0x273e30e8653139b 0x1d224e8c3010c59 0x275639789d38f82 0x275e3ba879b0e99) (w 0x1e7430749d9892e 0x1dbc4eec68d13b7 0x277e01380250a4a 0xb524f0c6890e9d)) (q (w 0x1eb430b49e385e6 0x279e3a4868313cb 0x1b824f4c9bb0ded 0x26cc0fc49bf937e) (w 0x277e28589de9367 0x125a4f5c6830ef5 0x18aa4f6c0270046 0x12d431649ef896a))) (q (q (w 0x1a0c3df863693e3 0x27d63e087be93e7 0x187431b89f78f5a 0x27ee2e7865893f3) (w 0x1b824fec1f90fd5 0xcc431b49ff8d0e 0x280e17b82d29403 0x1fac1e581d7100d)) (q (w 0xcf41924a0587de 0x28262ad880e940f 0x19dc36484ed0245 0x1b22505c0790d46) (w 0x48c3518a0d8f76 0xc943f946a380f2 0x1fea507c32b0662 0x9c011849708fa)))) (q (q (q (w 0x284635e86830e92 0x422509c45b0ca5 0x61c01180211422 0x2742508c7ef05be) (w 0x7043f54a158abe 0x285e2a6855b100e 0x28663d787b10e2d 0x1eba363c7b90d8d)) (q (w 0x1f343894a1b8d0a 0x15643134a1d8dee 0x284650887fe943f 0x1b0a4d7c9af0ca5) (w 0x288e3da8a218ed6 0x1c2512c6170212 0x1f043b84a278b4a 0x28ae50b880e9453))) (q (q (w 0x1b0c34487b50c2d 0x842af89fc945b 0xbdc31549fd804a 0x28c61e1852e945f) (w 0x206a519c54d0c4d 0xcc440b866109da 0x125c3fd4a358712 0x1c5c51a8a2f096a)) (q (w 0x1afc34186850e92 0x8c01081090d7a 0x1a243e34a35804e 0x126c3a7c74f0c6e) (w 0x205c23e83310ff6 0x8c276881b0cc2 0x1a143b34a37804e 0x1fac50486289473)))))) (q (q (q (q (q (w 0x23251dc2db05d2 0x28dc51d4a3d8512 0x4843ff8187146a 0x1ad433b86c90246) (w 0x1f5c50882b901ca 0x204c02d81650002 0x1b261a48a028cef 0x284406888130cee)) (q (w 0x28460eb89e28cef 0x289601180211449 0x28d632989650f95 0x1502512c2ed1449) (w 0x61c5124a3787b6 0x195a33bc6771477 0x28a436e4a3f8bc6 0x13f413886a29483))) (q (q (w 0x43eb86530a06 0x1fca02dc05b0fbe 0x205c507833106d6 0xe3402d881b0cc2) (w 0xc9202dc11b0712 0x28143fb450386d6 0x6dc31489fd03f2 0x9401089ab05ee)) (q (w 0x75c2a146a3804e 0x1ccc02d86a28fbf 0x1a1c3e587170dc2 0x1afc360868d0d0a) (w 0x8c01081090d76 0x27f64f687fa80b7 0xf2c502c50b0a69 0x75c2af88070fee)))) (q (q (q (w 0x142c2974a0f836e 0x291627986769487 0x27b2523c9550e95 0x1994407474f8e9e) (w 0xf2c4da87809493 0x157c3fb89b5941e 0x26ac0eb8629100e 0x9c01082e90fd6)) (q (w 0x206c5248a0f85b6 0x594068805b148a 0x19dc06c87ef030e 0x3643f780d10d92) (w 0x168c513405b8cee 0x9c01289c08cef 0x1eb434187710d93 0x204a513c8070c26))) (q (q (w 0x16e0c3805b144a 0x14924ecc9d9134d 0x194c3e5868d0ede 0x29164e5876e944b) (w 0x281236fc7b10dbd 0x292e4dc868d0ef2 0x422520ca410d91 0x1cb41f74a4d830e)) (q (w 0x294623e87fe949f 0x1af434187490935 0x8c01081870212 0xbdc3164a53804e) (w 0x294452987fa94ab 0x7e450487ea94a3 0x1b7401280211456 0x26ac0e789509413))))) (q (q (q (q (w 0xb7c17487ef0fd6 0x18aa515c7d9003e 0x1b244034a5385b6 0x3445158a5094af) (w 0xcc43f94a2b8ffe 0x206c330836b102e 0x280c1a4838909e6 0x42435f86850e2e)) (q (w 0x1fbc0c380210046 0x1b8439986a294a3 0x42436086870d47 0x29440c380230042) (w 0x28ac06c87ef01a2 0x1fdc4da88068d83 0x9c0108a150aaa 0x1b8417487ea8dc3))) (q (q (w 0x1b8616d862d1356 0x26d61b584f31035 0x293e0138021149d 0x1de418a860d0a69) (w 0xf2c527868d0e06 0x1d3c3fd84bf0fee 0xd244da87f30662 0x1d3e333880e8e07)) (q (w 0x75c4038703102e 0x26ac0db82e90fd6 0x1b0450786e11406 0x3643f7805b01a2) (w 0x1a04355405b9456 0x168c03846ab80f2 0x16c51d88128d83 0x1b860eb8a2680b7)))) (q (q (q (w 0x1444381c3cb0a5d 0xd141a186c0936b 0x1b8637089e28d83 0x283e327855b0cd5) (w 0x15340fc8a41100d 0x19ac0128021142e 0x285e3278a0f0fd6 0x19ac513c54d14ad)) (q (w 0x7e436e86830ee2 0x940108a0f0fd6 0x26a43b74a0f8c9e 0x285e3a78a169457) (w 0x26ac0db874f141d 0x18b40688a170fde 0x1f9c18184bd0c56 0x206a3a7c7ff00b6))) (q (q (w 0x18ac3a78a0f9492 0x16c3f38303097a 0x13cc507474f8ffe 0x285e513880e941f) (w 0x1fba513ca0f0e9d 0x1a0c3438a090d46 0x1fec4f687490e9a 0x289c314862b0986)) (q (w 0x16c3f3830301a2 0x1f343a946a38e9e 0x1d5e3d887568e9f 0x2652351c6a31025) (w 0x1dd450b4a098b92 0x1ffa50bc74d0d0e 0x1f9c31684bd141e 0x277c4034a0f80b6))))))) (q (q (q (q (q (q (w 0xaec16e87eb0aaa 0x53c0b8818a93bf 0x15640298117022a 0x3443f087d9003e) (w 0x289e30f805b0fce 0x1c0417881e9101e 0x38c50186b30ce6 0x43eb89df0fde)) (q (w 0xb6c507805b01a2 0x14d2000c8130d46 0x142c1e586c91456 0x155450a88070fee) (w 0x38e15e82dd0fd6 0x280c407855b144d 0x187c06880e30fde 0x204c00082db141e))) (q (q (w 0x12f431640018d46 0xaf64e587bc81c7 0xb6c31442f18c66 0x1fec50b89ec8e03) (w 0x16c3f38a530986 0x204c35180010e02 0x1a1c3ba85248003 0xc0c314405b8e9a)) (q (w 0x1c06181862a8d47 0x27b23ebc3570ca5 0x1eb23f3c7fb13ce 0x162440547f793a6) (w 0x11fc274880293bf 0xb52507c47d0ffe 0x283c3f34a1783ba 0x17442a047e78002)))) (q (q (q (w 0x1fae17587ea941f 0x28d2513c7b30c25 0x1e6c3994a358b62 0x28ee50d86128e67) (w 0x1a0c520c7ad0c25 0x293e24b87491493 0x34417086e10fdd 0xb52370c0010fce)) (q (w 0x1b843f547ef839e 0x184a000c0010fce 0x153c2a146e19316 0x1fae1ec85408fcf) (w 0x243a4b9c4dd12e5 0x422528c91d096a 0x16b43054a53808a 0x29660318065013e))) (q (q (w 0x283a52dc449077d 0x76c2a14a0f87c2 0x75c1094a5d8ba6 0x1924270867694bf) (w 0xb3c1594a618c96 0x10f41df42cf833a 0x1ee439b439f873e 0x1aa43b08796887b)) (q (w 0x124a2e0c0790b82 0xed4290873793ae 0x299652487be94c7 0x255c3b94a678c66) (w 0xed4535c52114d3 0x29be4f0849494db 0x1ed2538c60b110d 0x16243194a6f94de))))) (q (q (q (q (w 0x1a0c53ac7bf14e7 0x184c53cc7ad14ef 0x19c6339867094f7 0x21bc53ec3b50a41) (w 0x2a064ab87ae94ff 0x17a541c7550951 0x198c4d64a858d2a 0x40a4d6c09f013a)) (q (w 0x198c4434a87830e 0x2a2e2d886591513 0x2a362d881b70a61 0x12e40f3801b07cd) (w 0x1eac30c888b05f6 0xb6c29987790d1a 0x8542d881b70786 0x1574304820f080e))) (q (q (w 0x26403f807d1046 0x79e295809f013a 0x2642ad83010429 0x11f443b4533813a) (w 0x2a4629783cb151f 0xcf432584a10569 0x2a4e03e807b06ea 0x2a4c2d98a8b1125)) (q (w 0x181c2d681a505e6 0x1940318a910b62 0x1a343bc809f013a 0x14cc44586190f56) (w 0x79c43783b510e6 0x220c28681a50752 0x2a4632b88929517 0x6dc29885b10b66)))) (q (q (q (w 0x1a343bc8a8b0416 0x27404c86190f56 0x14340d285331116 0x252c42f4a8b9106) (w 0x1de2549c2db05da 0x2a2a4b2c53112ca 0x21cc299888b1526 0xea40f3886f076a)) (q (w 0x694441850d0a42 0xa8443541e78ee2 0x183c179833d10ce 0x2592299c79f0a1a) (w 0x1924299820b036e 0x223c2d8855b1116 0x161c2c486070c16 0x27c04e809903ce))) (q (q (w 0x79e0d288830a1a 0x198c299ca73111d 0x1de429885b31126 0x222c30987ab0d1a) (w 0x82c10a81b70c3e 0x1efc286809d0132 0x6041aa838c92cb 0x1f5e2d987d69517)) (q (w 0x224c3318a75111d 0x1f2c17988670fae 0x222c30987ab0d1a 0x1f2e44189650c46) (w 0x15dc2b98433082d 0x6943e581e692cb 0x9141c741e7910e 0x16b430247cb8496)))))) (q (q (q (q (q (w 0x19403185cf135a 0x1cf253ac09f013a 0x21da340c4170d02 0x208c3f284f312a2) (w 0x12a2549ca751126 0x7445494a9581b2 0x27404c8551041e 0x79e0d281e710fe)) (q (w 0x223a549c3c30951 0x9141c34a978c6a 0x25bc03c4a998496 0x19d63dd867492df) (w 0x21ca0f3c1e7110d 0x12e425a886f076a 0x2a76323888e9537 0xcf41bd86610c8d))) (q (q (w 0xaba54fc07d00f6 0xa843074aa18656 0x2a9619e886b1547 0xaca553c6670c8d) (w 0x26b44494aa9893a 0xb1c0e0835710fe 0x1a0433f49ad8592 0x15c4004845509d2)) (q (w 0x1a3437b89ad054a 0x3640c381070d76 0x182452c88670b62 0xb6c311862505ee) (w 0x217c02288871552 0xecc1d688730986 0x1f8404f809d076a 0x694441850d103e)))) (q (q (q (w 0x79c43181a70f0e 0x1a0654d88770a3e 0x23c05d80bf12d9 0x12544d6c81f0fc2) (w 0x21cc42f83b70762 0x1a0443784bf098a 0x218c0d381ab0e92 0x162431a468183ce)) (q (w 0x29c2555c88f1553 0x29c604f809d0b0e 0x143431186250a42 0x2e41594aad9106) (w 0xaca558c497155f 0x223c4438aa70942 0x143429085870b12 0x1f3435d44a19106))) (q (q (w 0x199c31446bb8dee 0x12844394ab38a9a 0x6943408aad1562 0x422250c7710e92) (w 0x1c5c361838f03e6 0x1ebc3da86850d12 0x1a0617781870c3a 0x14342c583b70a41)) (q (w 0xcac5578680955b 0x2ade0d282af156b 0x222a340c32b0d01 0x79c43184a1156e) (w 0x21cc1da8ab0956f 0x217c25d84b710de 0x2ac63a481a5156e 0x12dc4378a7d10e5))))) (q (q (q (q (w 0x70429a4ab78976 0x2aee16d861c9573 0x1a9403c846d0a11 0xa4c07286b70cf6) (w 0xcac1c4838f02d2 0x41c05c80a3056a 0x23c15c81870212 0xc1c02282db103e)) (q (w 0x1a2438b87670d86 0x2aec3d787b50d0a 0x218c44584b310de 0x392259c85f10ee) (w 0x7cc33981070d66 0xe241c78695069e 0x21ac0c382b900be 0xcf418380bb017e))) (q (q (w 0x1b0c15a832b0d02 0x1ed434286890e2e 0x1f840478abb0f5e 0x2ab442f82db103e) (w 0x21dc55884b310e6 0x79c43181a50356 0x220c3b884a11116 0x19cc05980ce8ce7)) (q (w 0x2ac425980610fca 0x6940f384a110ee 0x12ce3df88830a66 0x124a299c2a113b5) (w 0x12dc55b88730a3e 0x220c28688770966 0x219a259c7710e92 0x43c17a82b5154a)))) (q (q (q (w 0x12de154860e821f 0xad4087832b152d 0x125428f80b90566 0x12940d284cb0926) (w 0x1d24441850d10e6 0x128425987bf0f3e 0x128455a888a8967 0x218c259894b10be)) (q (w 0xb1a339c1a503ce 0xaba33dc0d90696 0x12ca339c1a50ce6 0x12760d282b5093a) (w 0x143455581a5021d 0x14c443f410f8656 0x19642d885cf0967 0x7ac44988870cc6))) (q (q (w 0xe241c7834906a2 0x223c19e886b030e 0x1a343bc850d1552 0x1ebc34287170f56) (w 0x217c19582db0c32 0x222c339849d021e 0x1efc0f388630942 0x14c2087c8830f3e)) (q (w 0x292408741e78b66 0x128617b82ae893b 0x18ec339c9550ee5 0x1a262ad88868d03) (w 0x1a5604e8099042a 0x2962361c2a1058d 0x2e444382b5067a 0x61c02281091297)))))))) (q (q (q (q (q (q (q (w 0x69404e84b910de 0x189431182db0d7a 0xc0c42f830110c6 0x43c341849d1116) (w 0x14843398aa892ab 0x3644a58a8693b7 0x69404e895510ee 0x189431182db0d7a)) (q (w 0xc0c42f82f710ce 0x1274445810f0d06 0xfbc1e185469297 0x21fc25c8a9b10de) (w 0x6dc0f681c110ee 0xa8416382c501b2 0x217c4a5886b0696 0xbdc181886310ce))) (q (q (w 0x1be416d86250602 0x222c08786830e5e 0x694159494b893a 0x114174810892ab) (w 0x12f4437885f030e 0x7cc1c24a498972 0xd240c382e90212 0x219c195838585a6)) (q (w 0x2a1c06880d9055e 0x292443b81a505d2 0x2a5e43189550172 0x18a42d8853b0965) (w 0x221c0db86430c0e 0x26ac1698347153e 0x148443382af0b0e 0x1a1c3ce87751546)))) (q (q (q (w 0x125c3a3874d0d1a 0x434439886f076a 0x2a5c42f84c3098a 0x18443589550172) (w 0x1a5404f809d00c6 0x18ea259c50d034a 0xed424b8687948e 0x130c262887310de)) (q (w 0x3641c288668eeb 0x217c1748a8701a2 0x223c43b85890eea 0x2e4195833d1492) (w 0x218c25982b3055e 0x1274445894b0d2a 0x1a0c35e87150ef6 0x43e44181a5021e))) (q (q (w 0x148a1c2c6870929 0x12763e186850ee6 0x14ba259c667110d 0x1a1e1e586858b66) (w 0xe24345c68b0e35 0x1c6e17686188d2b 0xe223bac6630c8d 0x252e1a8879d830e)) (q (w 0x1922524c49510e5 0x7742a34a878cc6 0x2a7e0ee854a952f 0x1a1e2a6868710fd) (w 0x1434552c6e10a45 0x2ac6381887e9557 0x184a55ac3010c51 0x1b844d34a6f94de))))) (q (q (q (q (w 0x29c4333888e8dc3 0x29d45584ab78b12 0x1a343bc84f31126 0x182429185b10ede) (w 0x274311862514e2 0x43c441850d013e 0x14bc2d8865694e3 0x1994441850d0ef2)) (q (w 0x13a443d4ab18796 0x223c3ba84d91577 0x1dbc4d285870b12 0x153443f8ab10d1a) (w 0x43c44186650c52 0x17bc3034a7194e2 0x161c55b861f0a9a 0x27c04e807f00fa))) (q (q (w 0x13cc4494abd9106 0x4d2538ca71157f 0xed42494ac1891a 0x21bc558887e9587) (w 0x1a3444385590a9a 0x29c44394ac58ede 0x221c2ac886f134e 0x43c441850d158a)) (q (w 0x148c515868694e3 0x221c2ac8abd10de 0x220c2868a711126 0x2adc4434687821e) (w 0x101c1d083be94e3 0xf0c1e5886f097e 0x182443f85b10a5e 0x1943f2866514ea)))) (q (q (q (w 0x2afc04f809d0132 0x148c3b7868d0ef2 0x1434087868714e2 0x1664303468d9106) (w 0x29c604f809d0b92 0x125255bc2f710cd 0x1d3c3d54abd93ce 0x2b1e1958636958b)) (q (w 0x14c251cca390f5d 0x124a564c50b038e 0x1ec43be4acb93c2 0x1bea567c7d1159b) (w 0x27ac3cf46fb8f62 0x70429849eb8a62 0x18b2569c50b15a3 0x12e42054ad58972))) (q (q (w 0x184a56bc3db0aa6 0x1d245614a399472 0x15343044ad98d06 0x2b7625e870095b7) (w 0x46256fc0cb060d 0xc1c1594ae18196 0x2b9617e811695c7 0x1852573c0d11405)) (q (w 0x19a43034a819502 0x2bae15e863695d3 0x18ca576c9a90f79 0x181a341c6830f7e) (w 0x29623dfc8830b92 0x130c5704a59813a 0x2b8604d80990606 0x15ca577c9f70c79)))))) (q (q (q (q (q (w 0x11fc27349999332 0x184272806500c2 0x1dac3b444e580ca 0x2bc62d886068ed3) (w 0x184a579c1870a11 0x1a9403c49c99392 0xb1c06e82c48d4b 0x184c56c87ac95eb)) (q (w 0x5c00d848e95b3 0x2bde1e58a42891f 0xed44f3c9e70925 0x2bee1a8865295f3) (w 0x1fde30987f70925 0x7e257ec34905a1 0x150a57fc1c1008a 0xcf41ba4b0183a2))) (q (q (w 0x1de64dd87789607 0x195a4ddc9850eb1 0x2a3a582c6630b9e 0x18403284e31576) (w 0x2a3e1da849a80c3 0x273a55dc5d90cad 0x1bfa4e7c35705c2 0x121443b46ff8e3a)) (q (w 0x1ec43984b0780c2 0x1afe3d886be8e63 0x1a1c4438a75157d 0x1ec43b94687960e) (w 0x12ce25986268ee7 0x221a343c68709ca 0x2aea343c6870a9a 0x255c3a54a758cc2)))) (q (q (q (w 0x1d2a4abc3b50926 0x2afc583474b8f62 0x1a1c2728a75157f 0xed44ba8ab08d0f) (w 0x21fc259855910de 0x13644398b070d0e 0x29c4346806109ca 0x13945838667157e)) (q (w 0x139633086568967 0xb62259c4b3110d 0x122c1f3468786d6 0xea41da886f080a) (w 0x264411807f0fee 0x21cc29584a5013e 0x16e02d849292eb 0x256a53ac2db0565))) (q (q (w 0xe2443584b70302 0x219c32d834906d6 0x14c40df81c10376 0x181c54385b10656) (w 0x218c29182eb0b0e 0x198c538855d021e 0x1c5c2798893110e 0x101c3b8879f0efe)) (q (w 0xea43e0879b0f62 0x1fdc3d687b30f5e 0x26404787e10c26 0x21cc40f809f013a) (w 0x222c4ba84c70a16 0x18426c84b3094a 0x2c1c1e683cf0786 0x1a9c3ca86b8896f))))) (q (q (q (q (w 0x13d406fc07901be 0x12a413b80dd0146 0x125429789b10a6a 0x1f343a4877f0ea6) (w 0x1eac1d887c10f36 0x184c3fb87ad0f66 0x25d426580fd096e 0x207c04787e10a16)) (q (w 0x21cc25284b31116 0x186583806109b2 0x13cc4498b05110d 0x186030887f160e) (w 0x195a25bc7b90f21 0x1ff436044c78cde 0x11f440086c08e93 0x1b063ba864b0e92))) (q (q (w 0x1d262978a2b0a41 0x1a823c8c97f0f45 0x143449546a18f72 0xe9c21647af8a16) (w 0xdcc32d442d89ae 0x218c57f8866903f 0x1f0436e830105ee 0x217c43785270ee2)) (q (w 0x12f425c8a9b021e 0x21fc314862705b6 0x143433285cf0be2 0x1dd432b85871106) (w 0x19942528b0714e2 0x11e422286468ee3 0x183a2fec5fd12eb 0x25fe1da87918f22)))) (q (q (q (w 0x28ae3d788b3116a 0x180c30485a308f1 0x17ce2f989749537 0x287a4bac3b500b5) (w 0xdb432c4a1f8972 0xfc51e4ab18bae 0x124c4ea83ee947b 0x25fe150897e93ab)) (q (w 0x19dc3fc87f50fe2 0x192c3608587068a 0x1b063d786650eea 0x231c299c7cd0a65) (w 0x148c1da876f11b6 0x55c15a81a500b6 0x161c32285a309c6 0xd0c14e4abf8f5e))) (q (q (w 0x199455f8a870c16 0x7044f58aa295ff 0x236c45988c713d7 0x69402d83b511ea) (w 0x1bc4a8823b0346 0x2a1c0ac84e300d2 0x17cc2d88aff0be2 0x282436081e50f5e)) (q (w 0x2c14242898f0cae 0x12943b88665143e 0xa840e0898880d3 0x232444e88b505d2) (w 0xd2403488dd120a 0x16c423e83731322 0xf9425884bd0cae 0x5dc3328a1f090e))))))) (q (q (q (q (q (q (w 0x2345048b050f5e 0x2ad2034c98f0ee2 0x199403485f38ab6 0x1f043cf860e80d3) (w 0xb143cfc6f90d83 0x181c2cc87af0692 0x263c50f8a9b0bfa 0x9fc2eb86650ee2)) (q (w 0xb740e08b0500d2 0x19dc1a28a6092a3 0x16642c387ed1456 0x17f430382a112a2) (w 0x1a42eb827f1536 0x1dc450f898f160a 0x2afc46e49518cca 0x19dc1a2864b14c2))) (q (q (w 0x181c2cc89510fea 0x9fc1b88a9b0bfa 0x12144c880690bae 0x1dc450f898f160a) (w 0x2afc46449518cca 0x19dc1a2864b14c2 0x181c2cc89510fe2 0x9fc1b88a9b0bfa)) (q (w 0x12144c880690bae 0x1dc450f898f160a 0x298c48249518cca 0x23d433b834514c2) (w 0x2c143d789511012 0x17f430385990b0e 0x1dc44c78a1f1536 0x1a413f85d70cca)))) (q (q (q (w 0x175c13f8a9b0ab6 0x199450f877100d2 0x1a6332865b131e 0xb122fec6650cb5) (w 0x262615089518696 0x6d415a499185ba 0x19dc0ab87dd0026 0x2c0c3258a870b4a)) (q (w 0x1f744d585f30bfa 0xf401f80810106 0x1a6332877100d2 0x11e23b8c50b14c5) (w 0xcc44724a2b888e 0xabc0aa80ce9537 0x19943134aa38566 0x81c102840c957f))) (q (q (w 0x138426f8070840b 0x26be4d7877c95ff 0xdde1bc808706ed 0xde6036806b0b55) (w 0xc52583c1dd05b1 0x14c2584c2a106ba 0xb423bec7b10efa 0x1ee43924b0b83ae)) (q (w 0x169c03785a88e4b 0xc8c0a589708b4f 0x142c29845a98652 0x1ecc3cd877f161b) (w 0x2c3e11a83228eff 0x258e238896300f1 0x197a588c5b10cbd 0x9541914b138bb2))))) (q (q (q (q (w 0x1342628116962b 0x2c6611c8322962f 0x44258dc1a10645 0x13143174111809a) (w 0xcac191462f8abe 0x1c8e3d48722963b 0x1a7233ac6750011 0xb1234ec05f0ec2)) (q (w 0x8e258fc27904ee 0x1a8403c4b2184b2 0x2c8e11683228d43 0x2c962cd859d00e1) (w 0x4623c3c7c10f0d 0x2bbc30b4b27809a 0x1e263cd878895df 0x2ca621385db0af9))) (q (q (w 0xa7a595c3e10a95 0x6cc11c4b2d84a6 0x2a4c2a44b2f835e 0x1d4c549c2cb036e) (w 0x185c3d587cd0dee 0xbc1cf46f781b2 0x6d601681b4873f 0xeea1e0c02f0781)) (q (w 0xbc1df43bb805e 0x78e01f81e2877f 0xa7a0c5c09b0315 0xf407d429f813a) (w 0x78601f81e081f7 0x3e20f2c03f03c9 0xf407b40f9807a 0x3d601e80f481ef)))) (q (q (q (w 0x268a3a9c041132d 0xec0284997847e 0x63e04d818e80a3 0x632027c03b009d) (w 0x27414e418d8136 0x33e01580ce853b 0x11e223dc09f08f5 0xec0294479813e)) (q (w 0xef601783bc80a7 0xf8a1f2c04107c9 0x1041f343e38082 0xbe0178a5a87cf) (w 0x28aa4d1c66314e1 0x2745964a2b813e 0x30601180c094b7 0x11c2025c0210095))) (q (q (w 0x840234471812e 0x1260108048808f 0xf421dcc0270771 0xdc0e543d18072) (w 0x73601b81cc8397 0x6b2072c03501c9 0x25414b41ad804a 0x38601a80e0852f)) (q (w 0x18ba538c305162d 0xdc4ae462f860a 0x37601a80dc92bb 0x1bda3a4c50b0e91) (w 0x19e400446f785ce 0x19f633e80088cf3 0x17a004c67f0011 0x1a6402f467f8d36)))))) (q (q (q (q (q (w 0x17e34f805e8d33 0x1e234dc6a700f1 0x1b3c0a240798d52 0x51636881448d3f) (w 0x9420cdc6d30335 0x1bd415542518dd6 0x1a9e390839a8557 0x183a1cdc71f0735)) (q (w 0x1e8430746a98f46 0x1b463d2860e8d9f 0x942307c7a70c1d 0x1dac34f42518f36) (w 0x1a9e3b586a68d3f 0x1c22362c71d0d89 0x1c740a246d38e3a 0x1bae3e6875c828b))) (q (q (w 0x1c120cdc7cd0335 0x1f043af46f58f82 0xe6e3e0839a8e0b 0x1aca367c7b10d9d) (w 0x1eec37146b38f72 0x1c263dd87388dc7 0x1a4a38ec7bb0f15 0x1ea435746938f52)) (q (w 0x1ade3d486b68d5f 0x19e236ac7a90da9 0x1e5433e46798f52 0x19fe3ca867e8cfb) (w 0x1e234dc7950d35 0x1c4400440798ec2 0x17e388805e8013 0x7201ec03d0039)))) (q (q (q (w 0x1f6400e4085810a 0xc6018801c8e23 0x7201dc03b0039 0x10400e403f807e) (w 0x206040801c8083 0x72041c0830039 0x208c00e471f9042 0x1ce6421801c8e43)) (q (w 0x723aec8330039 0x211c00e475f9056 0x1dae413801c8ec3 0x723c5c8370039) (w 0x216c00e47959096 0x1e86429801c8f37 0x723d1c8570039 0x20ec00e47a5905e))) (q (q (w 0x1ea641f801c8f4f 0x23200ec84f0039 0x4c04640118022 0x5600a808c8027) (w 0x12a046c7dd0119 0xcc023404b8066 0x1260198048808f 0x11a025c0910095)) (q (w 0x24402440478122 0x14601480508093 0x14a027c029009d 0x9ec52d40538052) (w 0x1c4600f87108f63 0xea018c7db0061 0x1f8c38f403b8052 0x1c863f287208e3f))))) (q (q (q (q (w 0x1ce2046c7e50119 0x1fd43ae4739900a 0x1d7e3f6875e8ebb 0x1daa3b0c8090ec1) (w 0x1fe43c5476b8fd2 0x1e5640687948f17 0x1e823cdc81d0f35 0x20643d147a1902a)) (q (w 0x1e963f887a48f47 0x1ea23d3c7fd0f4d 0x204400e47a99002 0x1ee62598aa6803b) (w 0xe1a3ddc1ab1349 0xb740e082c5143a 0xe3a3e0c2a10696 0x16123e6c18705d2))) (q (q (w 0x18b23ecc57d04b2 0x1f9625f87dd8aa6 0xacc15882610369 0x16ba406c0c7100b) (w 0x1b0240cc57d0fb2 0xfc2a548218a16 0x1b409a48238082 0x203600b880c904f)) (q (w 0xb4a415c2530afd 0xb7444b482f81e2 0xb7c44a483385d2 0x14a419c833115e) (w 0x17ec2be40538132 0xac15948378bea 0x162449a483b805a 0x210e2868520907f)))) (q (q (q (w 0x211e3d785890a41 0x24ea425c8431275 0x212e425884f8b12 0x15020f3c51103cd) (w 0x2c942be48538a9e 0x8d4592857e90af 0x296e0ed854a90b7 0x2a9e143828b0345)) (q (w 0x225258bc58911a1 0x225a596c2e705ca 0x2cb659688af05de 0xe1a598c2350b51) (w 0x2cd61a58b338662 0x24a259bc2a10589 0x2cee48e8b3989d2 0x13b459ec4f31221))) (q (q (w 0x24025a0cb3b167f 0x237a5a1c90309d2 0x20843d64b4589d2 0x2d1e1db84929043) (w 0x1a925a4c6c10f9d 0x16343dd4b4b8d6e 0x9462c68250969b 0x143448285d9120d)) (q (w 0x4c39c4b4f8a16 0x21ee43d80150022 0x143447185d911c9 0x154c3134b518a16) (w 0x2d561a588d896a7 0x18aa08fc11f12d9 0x8741284b5785fa 0x9460d5832d052a))))))))) (q (q (q (q (q (q (q (q (w 0x1ac25acc54d0c51 0x119c1f14b5b8cfa 0x2d7e1ae82c696bb 0x25ba5b0c29312dd) (w 0x5642714b6388da 0x2d9e0e081e696cb 0x256a5b4c0ed05a5 0x25ba5b5c1bf0376)) (q (w 0x189a5b6c87d108a 0x17c3c74b6f896a 0x1d2c249478f8b2e 0x15025b9c3b516e3) (w 0x25843244b758b8e 0x2de602283f296ef 0x2dee00a8011007d 0x15fa5bec1810711))) (q (q (w 0x145c3674b7f8456 0x2e062628b528a2f 0x8925c1c50d1229 0x2d4a373c1230dce) (w 0xed42944b538972 0x2c7c5a580e0970b 0xebc2494b4b858e 0x9c413b81f4875f)) (q (w 0x24404a81fc970f 0x7741f08b7a9713 0x2d5e25e8b569717 0x2a125c6c1a1046d) (w 0x1a843528679075e 0x2e462a78a36971f 0x19d25c9c3b507dd 0xedc1d88a85017a)))) (q (q (q (w 0x1a844ac8abd0926 0x2e5e05f8108972b 0x8925ccc3b712dd 0x165454242258ade) (w 0x2e6e37a83148adf 0x1d7a5cec0130f41 0x130c3154b9f8026 0x5b427889589743)) (q (w 0x5a40b081069747 0x11b41e383f082c3 0x594054812282d3 0x54e0a9811882cb) (w 0x11e21e3c3310f39 0x27d45004ba58876 0x2ea61a883c6974f 0x1eea5afc2a116bd))) (q (q (w 0x85c2bf4bab8b2a 0xc5e37a8316975b 0x70430a896b166d 0x2ebe0e0892e92d7) (w 0x15f25d8c1d905a1 0x142c3674bb3881e 0x3b425e8ae4976b 0x1f7626287dc95cb)) (q (w 0x2d02396c74f0e59 0x2ee623e8bb788fe 0x3825ddc9f50df1 0x1a4c34c40e18146) (w 0x6041498958977b 0x6ec2984bbf8d2e 0x70459b4bc18a2a 0xba40c3838c9787))))) (q (q (q (q (w 0xe240f8838a978b 0x2f1e1748ba883e3 0x19325e4c54d0c59 0x17c3a24bcb8b0e) (w 0xe401a84a8979b 0xe8c23183e2979f 0x27864f086d097a3 0x150a5e9c6d30f91)) (q (w 0x5401e4bd58b8e 0x9d41644bd78026 0x5b44ac4bd9858e 0x3d25eec45717b7) (w 0x178c32f4bdf82e6 0x2f8e34b8bdc97c3 0x1b5e34e86d70359 0xb425f1c03917c5))) (q (q (w 0xa145904be585ee 0x88a5f3c325064e 0xca2111c273032e 0xc9a139c32504ae) (w 0xe741f34be9829a 0xd0c1a28070873b 0xf341e7895a97d7 0x41c1bf82ca92b7)) (q (w 0x27fc36286ff03f6 0x11454a87590eb6 0xdfe0e080d90796 0x1d6625489bb0a69) (w 0xac23adc32b0569 0xccc31e49bb8196 0x27743de4bed8b2a 0xedc1d8896c97df)))) (q (q (q (w 0x2fce2af862c97e3 0x15f25fac5d90cb1 0x5bc0c54bf78b32 0x1fa25fcc119022a) (w 0xc143154bfb8606 0x454075818a97fb 0x11ac5784bff8232 0xfcc2988587051e)) (q (w 0x1ccc4c2852103f6 0x1be437e8a2913fe 0x2bc628581c1166e 0xe2438b8a1b0e35) (w 0x185c3d04c01830e 0x1b0428d84929807 0x171c5c84c0593a6 0x27d46028632980f))) (q (q (w 0x302e0c3876a9813 0x194a606c2330afd 0x18d21b0c361163e 0xcc431a4b1f94ca) (w 0x30460a18494981f 0x30441c481410929 0x30564ee87aa9827 0xc9260bc6ff0591)) (q (w 0x299431b4c19958e 0x105a60ec32b1837 0x16245774417872a 0x1c3633f870c983f) (w 0x185c610cac50951 0x309605281209847 0xd8e1b1816b058d 0x152a2dcc5b90d41)))))) (q (q (q (q (q (w 0x27dc30d4c2783c2 0x30ae1d886789853 0x3ea616c5550c59 0xdb4194416f82de) (w 0xa341be4c2f8466 0x30ce141857e9863 0x11a61ac4570a5d 0x17243374047977a)) (q (w 0x5ec0898c0a977b 0xb415a832b0712 0xa4007800d0016 0x1fc416380d10056) (w 0xcac3ce876a986f 0x205415982b50606 0x27ce4f987149873 0x74519c6671465))) (q (q (w 0x3400589f30f46 0x1d7c0e08809001e 0xacc15a83010656 0x3c006800b005a) (w 0x30dc3f882c50056 0x30dc38b8a1b1806 0x300e007800d0016 0x1c5c3db86151871)) (q (w 0xb460186fb0dfe 0xac007800d0016 0x30de16d883a9807 0x17f44084c039806) (w 0x1f0c50d8615102a 0xd5c40e8349186e 0x1e8c56387f11806 0xd2c3ae82b5067a)))) (q (q (q (w 0x34005802d1806 0x300e3f8802b001e 0x18da61cc3b10925 0x30ee015802d0eb6) (w 0xe2440883490bf9 0xc0c195876b030e 0x185440a82b3056a 0x1f0c3e48a1b0d16)) (q (w 0x30dc015802d1876 0x30f6005800f001a 0x30fe3b580d90595 0xb4620c33d0569) (w 0x30f43d14c438056 0x300c150875d1886 0x2c006800f0fe2 0x20540c38bfa987b))) (q (q (w 0x286c34586150712 0xcac31b87c30f92 0x20741ab82b3056a 0x30dc015802d187a) (w 0xa843ae8c430f46 0x3400787f11806 0xd241c448158016 0x1e8c0c389f313f6)) (q (w 0x20543118c3700d2 0xc0c3b582b50656 0x34015802d0566 0x27ea5fdc00f0016) (w 0x1d5c5494c038692 0xcac3ce4a938df6 0x311638b82b5187b 0x3643118c031526))))) (q (q (q (q (w 0x2c00683030ed6 0x173c5fd8801001e 0xac01682b30c4a 0x18963f88c37102a) (w 0x36416586fb1889 0x70461b83030ed6 0xb415983010ebe 0x18943b087f10056)) (q (w 0x1896007800b001a 0x61c549c9f30711 0x1ea403487a317f7 0xad41958c370c4a) (w 0xb415983030ed6 0x3c005800d0056 0x18941a4865a8c4b 0xac01682b30c46))) (q (q (w 0x30dc5fd4625902a 0xc0c3b582b50656 0x34015802d0566 0x1fc41ab800f0016) (w 0x2fc0de8a0a97f7 0xd8c18a8a1301a6 0x272c0838109166e 0x1c4c35f86fb0dea)) (q (w 0x1144a587170e2a 0x12e43fe87f9030e 0x30dc3f187db08fa 0xc043af832b102a) (w 0xd5c15983030ed6 0xcf43fa87f10542 0x340078bfb0f46 0xac01682b50016)))) (q (q (q (w 0x1c4c27988008e27 0x2c00e8625103a 0x30ea312c00f001a 0x1e8c30d87ad13ea) (w 0x1d7462186250f42 0x3c00687f10696 0x114c23847138016 0x282e0c387f98a12)) (q (w 0x2fee015802d0eb5 0x18943d08c3715f1 0x300e007800d0016 0x7bc23e81691001) (w 0x1a5c35086ef052e 0x1f8c3ed801f150a 0x5a60c2826d0302 0x18dc61dcc430f45))) (q (q (w 0x27d43898b370eba 0x185c3d589690f5a 0x2c31287a1186e 0x31163f8800f001a) (w 0x1ccc60181690f4d 0x1a2c1c483870f66 0x30dc38986170f6e 0x18943d08bfb188a)) (q (w 0x5a6007800d0016 0xa843b580ff058d 0x1fb415987f505fe 0xfcc3d181ef1886) (w 0x5a41d984370b26 0x1ccc015802d188a 0xe243d589690f66 0x1a2c5fd83870492))))))) (q (q (q (q (q (q (w 0x18943d086170f6e 0x1fc4007800d0016 0x30ea07fcc370e26 0x1c4c59b875d15de) (w 0x30dc30b87ab12d2 0x3400586250f42 0x83a601c7f1001e 0x26943f688090aa2)) (q (w 0xa40168245052a 0xa3c3d68a291022 0x185c3db868b070e 0x300c0db8c370e26) (w 0x18943d08bfb01fe 0x1fb6007800d0016 0x73414b86d90de1 0x14840c981eb0a16))) (q (q (w 0x1fb40b483b30a52 0x28a407f8c0304da 0x1a2c5fd83870f5a 0x18943d086170f6e) (w 0x1c4c007800d0016 0x157410740ff986e 0x2b8a0b4c029005a 0x2054015802d0982)) (q (w 0x166430243b38c4a 0x2bbc2a287a307ee 0x14342a787950b8e 0x7ac0e085231012) (w 0x300c0db81690ebe 0xa3c3d68a291022 0x1edc3458bfb070e 0x18943d088150c2e)))) (q (q (q (w 0x1e2c61b87130fe2 0x3c005800d01fe 0xfde15286c083d7 0x36c3f484bb0f51) (w 0x30dc15282c701a6 0x3c006800b102a 0x302a069c7130fe2 0x3c006800b0976)) (q (w 0x6e45c74545902a 0x5f416584a908ae 0x1f8c3ed801f01b2 0x1bc638987f1186e) (w 0xec40fc81b90cf1 0x12406084970a3e 0x1f6c00f86930d5e 0x61437887b313fe))) (q (q (w 0x1d7c14983b30ffa 0x1e2c06985451002 0x7ac1c3824901fe 0x1edc3458bfb0712) (w 0x1eac4b4874f0e26 0x30dc30b87ad13a6 0x2c31287a10fe2 0x1a92069c00f001a)) (q (w 0x60406981b989e2 0x1f8c3ed875f0526 0x1e2c2a28801070e 0x1a2c5fd838901fe) (w 0x18943d086170f6e 0x1c4c007800d0016 0xbfc61f40d3986e 0x15740b48215036e))))) (q (q (q (q (w 0x1e2c2a2880101a6 0xe1c1c4828f01fe 0x1edc4b4868b17f6 0xa401686170f56) (w 0x204438987f1186e 0x3400586250f42 0x9b41c34029801e 0x78c16c40d384ea)) (q (w 0xcac1a4879c81ff 0x7ae4fa871482d3 0x197a10ac28903c5 0x17d432d426d86d6) (w 0x177c32f43b38cbe 0x109c2e5857c8a8b 0x1bc6331865a8c4b 0x1962389c35b12dd))) (q (q (w 0xf141f7479d86d6 0xda41b3808c8fdb 0xa3c302408d8052 0x16cc32947f188d6) (w 0x78c1458c32902b 0x300e07982d895c7 0x3404380f301fd 0x27d460c40ff8052)) (q (w 0x1e8c605c6130f5a 0xa417b8c430f42 0x2c007800d1076 0x19c29580ff026e) (w 0xcd431b40678016 0x16542c98a8501ff 0x14042df86a114ce 0x1eac4fa89cb0ca6)))) (q (q (q (w 0x1e843d186130f5a 0x7c00582f71886 0x1f8c3ed800f001a 0x2074228883b0052) (w 0x19c1a4836b011a 0x3c00687390052 0x2fc0a240678016 0x19e434c811d0306)) (q (w 0xedc1d889dd0552 0x2363f187db003e 0x142c046847d0f4d 0x1edc3d582f50ed6) (w 0xa417b87a10c26 0x3c006800b1076 0x14840d38bfb011b 0x1eb451489a50f76))) (q (q (w 0x2c17b87a10c26 0x20ec014800f001a 0x2343fa41458a16 0x306660a8612811b) (w 0xbdc04687a1054e 0xa4007800d0016 0x2363fa850b1076 0x1ff23f6c0450fd9)) (q (w 0xbdc3d0847d0fee 0x19c046883b0052 0x3c006800b0e72 0x1edc34587cc811b) (w 0x1e843b582490c26 0xa417b82f5011a 0x19c3fa81451076 0x34005875f0e72)))))) (q (q (q (q (q (w 0x19e2428bfb001e 0x148421985690835 0x25641d886a70e12 0x35c06a81bf16d6) (w 0x7c2548a4b0a5e 0x1ed461b87e30fb6 0x1d3c4d887ad1452 0x184c3d989850f56)) (q (w 0x34005875f0a16 0x2360338801001e 0xa541498b990925 0x7e3f187db003e) (w 0x35614a81ab03e9 0x35e41d82f50051 0x40c3e680bf003d 0x23415a84a70656))) (q (q (w 0x1ff406b876b030e 0x13a427a873908fe 0x274c61b802b005a 0x1a2c3da8a210f5a) (w 0x1ecc4c289b10f6e 0x19c40087a10c26 0x34005875f0a16 0xa441d82f7001e)) (q (w 0x7e41d802905e6 0x1e82033c5510fbd 0x20ec01482f713f2 0x30dc007800d0016) (w 0x3c006800b0f46 0x236015802d0eb6 0x173c0b486630cb1 0x1edc345801f1012)))) (q (q (q (w 0xa417b87a10c3a 0x3c006800b1076 0xac01682b5186e 0xd4440e8811011a) (w 0x18743db868b0712 0x3400582f70f42 0x1fd45fd8c37001e 0x20ec014808d1886)) (q (w 0x1774606400b830e 0x2c17a87e8801b 0xb4a005c0291076 0x364081400f81e6) (w 0xa60d3896c803f 0x2e1c298402b8356 0x92434b402d837e 0x2365b5895903ea))) (q (q (w 0xa64d287bb0051 0x23206bc4570951 0x142c0158029005a 0x40e2cc801c811b) (w 0xac415a83010369 0x152a0b4c157028b 0x114c5ed41f58bb2 0x1d6e0a681368ad3)) (q (w 0x4d23edc255046d 0xbb460047df8296 0x97612e829e8fc7 0xeea3f4c50d1831) (w 0x2c4b047f58896 0x200600589708ffb 0x25ca038c00b00e1 0x2c33b48098016))))) (q (q (q (q (w 0x20460058a608cef 0x2c9240ec00b1545 0x2c2d4483b8016 0x25860058afe8b53) (w 0x102411c00b1045 0x2c01f40418016 0x2160058084807f 0x20201ec00b0079)) (q (w 0x2c42b40818016 0x20e005808290af 0x216a4b8c00b1661 0x2c5bd485b8016) (w 0x29860058b8a92e7 0x2f5a551c00b16ed 0x2c5f54aff8016 0x2c96274887a8017))) (q (q (w 0x1f403d807f08fe 0xacc059881c9663 0xb540bb80f696ef 0x443b54b7b85a2) (w 0x1dae42f8013002a 0x2e1e06380cd026d 0x2e2e1fb82a30cf1 0x2e6601380250a51)) (q (w 0x4c00880150f49 0x7542a14bd790ce 0x1ff41a2864a83ab 0x191c1a0867697b7) (w 0x5640384beb8c96 0xc0c0274bfb889a 0x1aac3cc4c018602 0x30ce1328070981b)))) (q (q (q (w 0x30de19c833b00e1 0x5546194c3b855e 0x160a619c2b3055e 0x640674c3f846a) (w 0xb5410a82d29887 0x311e19e8322988b 0x156c624c2fb0c51 0x313619888c49897)) (q (w 0xe76205839d0819 0x45a1d0c3a1077d 0x26e04c809b05ea 0x21da155c67d0555) (w 0x220a346c0690d1a 0x16243df4c4f8b92 0x1efe04f809d0b0e 0x11c2550c1a51541))) (q (q (w 0x2f342384c518e82 0x314e2c98632979b 0xc9a62ac5890a45 0x5f41c44c578266) (w 0x184c4c5852482fb 0xb6410082d298b3 0x3176124838698b7 0x317e15980af1039)) (q (w 0xe1a5e5c33d1795 0x33c15a4c618666 0x6940fc4c638912 0x319e2df865298cb) (w 0x2dcc3e14c6986b2 0x2742e78ada98d7 0xb841654adb813e 0x10ac4d0872098db)))))))) (q (q (q (q (q (q (q (w 0x19423f84830902 0x294c14b4c6f80fe 0x31c625f8a1494a7 0x13b443b848510f5) (w 0x1f403d807f09e6 0x31ce2cc864680f7 0x14c263ac2930d41 0xd5c28581c1135e)) (q (w 0x31e6175861498ef 0x148a63dc19d0369 0x16242868aa91542 0x31f617a82ae9543) (w 0x301263fc2f505a5 0x91c14b4c058c1a 0x26e076809a9903 0xe3a641c4370a11))) (q (q (w 0x1fda642c249049e 0x2bac3294c87876e 0x128c24083ba95d7 0x194c13a8b0c8777) (w 0x173c3f34c898b7e 0x21de59888768fcf 0x1ec44987e7110d 0x322e1a48be49663)) (q (w 0x148a646c5cf110d 0x21da0c9c50f0326 0x199456d487788fa 0x173c03d8a9095b7) (w 0x220a548c07b1126 0x2804539886b18de 0x223c2e78ac310e6 0x1eb44fa89d30cc6)))) (q (q (q (w 0x2b6c44582ed0c3a 0x221c548807b1126 0x2b6e56d888698df 0x1032647c07b1126) (w 0x28dc1ea84cb077e 0x27c04c80650a82 0x1ec44980fd191a 0x323c43b8c6f10de)) (q (w 0x28de29d8b3087ab 0x1c82032c0650741 0xe860ee8489090e 0x1c8600b819d1039) (w 0x1f41d0830703c2 0x2642a584050996 0x2cc2032c065013e 0x155c51b80650a7a))) (q (q (w 0x21bc43b8c8f07aa 0xf9a032c0fd18de 0x218a03ec07f074a 0xb6c31482e90d12) (w 0x2b0c505407f8cc2 0x164c07f86970e82 0x27d43b48a670b2a 0x184c3d687b513a6)) (q (w 0x21cc04787e11116 0x18242e48a58811f 0x1ec449809f013a 0xe962ac8a7e8743) (w 0x23c33287bf0742 0x142c03d8893111e 0x21cc443806510fe 0x161c1d28abe811f))))) (q (q (q (q (w 0x224c4d187b90d1a 0x161c3ba43a180f6 0x21fc2858a7d074b 0x1ec449808f00ca) (w 0x224a1eac873110e 0x29321d2c07b074a 0x1eec0d381ed135a 0x15741e188630a6a)) (q (w 0xea41d8840d080a 0xe944d28521021e 0x27c04c83d510de 0x26144d18883155a) (w 0x18643da8a210f66 0x142c1d0888b05da 0x224c047806510fe 0x184439888700f6))) (q (q (w 0xa5a032c877011e 0x23e1c4838f04de 0x222c0f6c665110d 0x1ecc03d88930c26) (w 0x18a21d0c06512fa 0x21ac2f8834b156e 0xd2432c833d110e 0xcac03f81870712)) (q (w 0x184c44586470c96 0x25f43d987770d16 0x224c03083a100ca 0x1efc443407f80f6) (w 0x1921d2c07b1126 0x1fc44783a514d2 0x21dc43940658742 0x184323858714fa)))) (q (q (q (w 0x1eb451488830a1a 0x1ec44989a30c26 0x70404d886680ff 0x1f42ae853510c6) (w 0x43c202840d0786 0x161c29085230752 0x261403f886f0c8e 0x184c3d687b31452)) (q (w 0x19442f809f0132 0x268c441850d00c2 0x186295807b1126 0x221c0308a9110fd) (w 0xd2c36140619116 0x1fe05c8a6e80fb 0x124a04cc1cf05a1 0xe94533409b93a6))) (q (q (w 0x1864458061111e 0x1812087ca671115 0x2742c38589189e 0x43c03d8893013e) (w 0x27e11a857e813b 0x69424d80b9056d 0x26ec43989a7076a 0x21bc28586370656)) (q (w 0x15442ae82ff10fe 0x217c4478887013a 0x27d44e98a2900ca 0x2e40658a48856f) (w 0xe864e9806510be 0x21ac11a81b50569 0x18c31b8a010656 0x27d42fa85fb0afe)))))) (q (q (q (q (q (w 0x222c30e87ad0742 0x43c2c48883013a 0x18743d682b700c2 0x18e4458887111e) (w 0xbac43182b71481 0xcda031c88b00c6 0x2a24031409d8e1a 0x18603d889300c2)) (q (w 0x6d2031c33d0c99 0x7b4449410f833e 0x2a7215bc06100f6 0x12cc2c382b7074a) (w 0x2b6c43f42b780c2 0x21cc262886f0ee2 0x19442f8ae10e02 0xadc03d889300c2))) (q (q (w 0xade2858a6c80cb 0x224c03081ed00c9 0x305c3c1406180f6 0x1ee17f82b280cb) (w 0x5c62241ed8196 0xb521d0c81d18be 0xb421d2c0ed05ea 0xe9c21543d586d6)) (q (w 0x10161ae8b36874f 0x28f2259c01312e5 0x4c411468980c2 0x1a360308011002a) (w 0x543b046c38fd6 0x1c3603080130022 0x1f6a3dcc0b517bd 0xa0c5c647bf833e)))) (q (q (q (w 0x1f8601c8bdc8fb7 0x1a122b4c0970ad1 0x201c5b646858a22 0x201e01b8b6a8fd7) (w 0xdfa411c03912b5 0x94015437f85ba 0x217e3068b8a8057 0x179e2f3808b0bd1)) (q (w 0x318a2f4c567108d 0x172448b484788fa 0x12ca431c589122a 0x219e14584b380c2) (w 0x84a435c1770ea5 0x110c1df427f84fe 0x1e8a437c4090816 0x18400980150022))) (q (q (w 0x23f431788aa90e7 0xa342f5462f9182 0x21fe2f0865890ef 0x21fa441c5df0cad) (w 0x74c168487f86e2 0x117421d847a910f 0x223e28585209117 0x224e030801115fd)) (q (w 0x256e16f834b078d 0x139a4b9c0b50269 0x5dc1ba44e780d6 0x26b65f786329347) (w 0xf2c3a44a378542 0x16cc63b4749876a 0x29264fa8c0e947b 0x303a526c50d14d5))))) (q (q (q (q (w 0x48215ecafb057a 0x94c14e40ad815a 0x29b622e8ba494b3 0x29fe2c3846b0c01) (w 0x3052544cb710f85 0x195a548c6190542 0x59c6124a9d8baa 0x1342654ab7899e)) (q (w 0x2b86147821295b7 0x184a598cba70f59 0xa843f448219042 0x2dae02684068fd3) (w 0xc9a5adcb5b0181 0x142c53e4b6d8256 0x25ce0b9897296e3 0x150a5c5c5e50cbd))) (q (q (w 0x109411c4b8d8aaa 0xe8c21544258036 0x2f6c3234ba788c6 0x2c5514bdb80c2) (w 0x2f7603084db09ba 0x2bd25efc285046d 0x305e1a58c1585c2 0x4c00880150eb9)) (q (w 0xa1c11b4c2580c2 0x40a627c5830afa 0x318e0308011002a 0xf261e4846d07e1) (w 0xdb419182870cbd 0x323630988d498df 0xb542a3886b0a85 0x545cf486b80c2)))) (q (q (q (w 0x1ff42bf4b9f80c2 0x5641a34c8f80c2 0x30da130c2611923 0x122407a4c3780c2) (w 0x324e598861481eb 0xd5c4a04c9585c2 0x32662c482b6992f 0x2e7603080151739)) (q (w 0x192464dc2630569 0x315264ec0610016 0x5444dd4c558a1a 0xacc0d7803c993f) (w 0x1a22650c4810906 0x173c3f3854107b2 0x4c02085489947 0x1842598011002a))) (q (q (w 0x15261ec8548994b 0xc9c19181750eb5 0x1ff603087fc8eb7 0x1c2400c0611001) (w 0x1843a9407180c2 0x14603080508ea7 0x2022027c061009d 0x18433b480980c2)) (q (w 0x204603088108cef 0x16a241dc0611075 0x1844b045a980c2 0x56030801492c3) (w 0x4a008c0610021 0x18442b401380c2 0x25c6030897090af 0x298242dc06110b5))))))) (q (q (q (q (q (q (w 0x1845514a6180c2 0x2bfe0308afe9547 0x2faa005c0610015 0x18461d4beb80c2) (w 0x30ce0308c329877 0x2fea600c0611801 0x273457d406180c2 0x2fee1278c5c939b)) (q (w 0x17063298a130b81 0x73c62ec2eb116d 0x32c6508c5c994f 0x1ea465382d516f6) (w 0xb6c23e84830902 0x329c17088ca994f 0x32a630a8ca788fa 0x143455485891331))) (q (q (w 0x32ae3278bb89333 0x32b65f585fb00c5 0x2b7e1578adf0569 0x245c657c66317d5) (w 0x12043d4822912c2 0x11f4655891d0906 0x32ae539891a8453 0x1ea411a89150452)) (q (w 0x27d423e84830902 0x18ca114cca90f5a 0x32ce2bf8cb18b0e 0x2c7265aca73122a) (w 0x218c009863506de 0x245c65a85d50bae 0x11f424184810f52 0x8a465487ad13ea)))) (q (q (q (w 0x268420784ce90c7 0x46c09b83790caa 0x1d6c193864d0c96 0x1ea41b7847f1222) (w 0xcf423e84830902 0x246c65487ad0e0a 0x311c23e822910c6 0x11f411488631236)) (q (w 0x204419f89608453 0x246c1148663195e 0x8a65dc847d10c6 0x25ba431c1dd06f9) (w 0xcfc0384b1d8822 0xdbc09b4ca98682 0x4da65ac323064e 0x247265bc32702ea))) (q (q (w 0x11fc488877509da 0xd0c15a4cb988fa 0x32e44b0849f0362 0x11f424184810f52) (w 0x192c3318b409973 0x168c33b84e10016 0x245c23e847f1972 0x8c40094cb988fa)) (q (w 0x8a464988de8463 0x11f46538cb91236 0x150c5ae85468453 0x168e2d1800a96bb) (w 0xaba653c64b0c8e 0x95c11d4cb9835e 0x2a65dc1a3055e 0x137e324864709be))))) (q (q (q (q (w 0x32f625f8559157d 0x204640885a309bd 0x32fe5bd81cf007d 0x330617682e1112d) (w 0x158a19fc33f1645 0x2c8e3518701098a 0x330e245848d0ec1 0x331615880c90ced)) (q (w 0xac2663c33d00c6 0x19146624cc98192 0x308661086128c8b 0x224a2dcc5bb0b71) (w 0xb42662c5e30bca 0x288c0824ccb86e2 0x41617780450c3a 0x33c511c06b0369))) (q (q (w 0x2aa447b4ccd903a 0xbcc4434ccf91fa 0x84412d829e99a3 0x27cc1e3425b8426) (w 0x19bc32d429f8662 0x334e05180e493e7 0x5400880130f51 0xf84008804099ab)) (q (w 0xbcc5854cd787be 0x336e2148c4e99b3 0x2c1c24384890101 0xa7266ec0f306e6) (w 0x97e304860104be 0x337e2ee85db1125 0x338624484870f35 0x7f20c1c183172d)))) (q (q (q (w 0x1e6a5cbca99052a 0x152a671c011002a 0xdcc6014ce587be 0x339e0798cc49807) (w 0xb622a4c5e30a91 0x1522077c37301de 0xdcc00a4ce98aae 0x2f4c18a4ceb86e2)) (q (w 0x33b6331881097a7 0x782203c39f080d 0x47408f4cef8512 0xd963878364823f) (w 0x11e0c28187008d 0x1922387c2a913b9 0x338a678c3430b4a 0x16dc2984ce38026))) (q (q (w 0x41a67ac1bf19e7 0x31e20bfc17f02d6 0x1de4586477f8efe 0xfb439a86d08ef3) (w 0x14343c843ed8796 0x5cc05a80fa8da3 0x33de144837c8f23 0x33e60bb81730651)) (q (w 0x20ec5b6cc3716d9 0x215a67dc57f0b36 0x1c242bc0710846 0xfd423443418682) (w 0x11fc1df83bd0886 0xabc10081a299fb 0x6bc1cf84d70642 0x19bc51f856108fe)))))) (q (q (q (q (q (w 0x135c23f839e99ff 0x193267fccff063a 0x1932680c4d7063a 0x340e680841d1952) (w 0x24b4484850b00b5 0x1dde34587769a0b 0x7940d181a51a09 0x135c2a9855f0642)) (q (w 0x22c1d4839f077a 0x6c6818cff06d6 0x143462c4cff88fe 0x33a682c935127a) (w 0x341e15782b505fe 0x243a294c83f0a51 0x14a439b8d0989e6 0x68c0d2893f122e))) (q (q (w 0x33f419085e70a76 0x121461f8d0309ae 0xea467f839f0036 0x179e33686468a53) (w 0x14a267fc4f31231 0x124c487452988fe 0x342e27989169a07 0x13cc4894d0d9282)) (q (w 0x3446279891a9a1f 0xc041574d13928e 0x32e61808cb89a2b 0xad406782f506f9) (w 0x345e0458089055e 0x24da574c29d15d1 0x1dcc50d86130bd2 0x346e62c89449a33)))) (q (q (q (w 0x345a68ec5d519f9 0x289468d4d17802e 0xc742d88d17034a 0x1ebc1a484d719fa) (w 0x1b41de854f187e 0xe7c68e83a9077e 0x243a512c01b0a52 0x345e4a28cfd8fee)) (q (w 0x6c51285590779 0x262c42545298a52 0x25144a38613144b 0x205452285e89a37) (w 0x291649b892f1286 0x135a294c47f0a51 0x347e0368d1d826a 0x6c00b83bf073e))) (q (q (w 0x14c2294c5290112 0x20fc2904d218a22 0x14a2691ca29127e 0x52409a452988fe) (w 0x224045837a9a4b 0xdcc1b880129a4f 0x34ae0ba84d69a53 0x1ebc62c8a451289)) (q (w 0x1b400b8d1c9a5b 0x6c1df839f1a56 0xa34142857e9a5f 0x34ce63c88c29a63) (w 0x24d269ac7af18b1 0x272c69bc92d102a 0x2d9a69cc5250ede 0x1ebc69c4d3b959e))))) (q (q (q (q (w 0x69469685591282 0xa341b681a314b6 0x4c419080130d12 0x30fc1a48d0109ae) (w 0x251c5128d329a5b 0x34e66608614944b 0x34b269ec83f127d 0xea41cf83bd07ea)) (q (w 0xfd669785290036 0x14a61b6836f0025 0xfd2117c22f0345 0x1bc1a343f588fe) (w 0x110c1e04d2d80da 0x212c4a343c187fa 0x24cc42782b687fb 0x212e48788ff128e))) (q (q (w 0x20a697c83f0c69 0x46269fc48b091a 0x350605a80f71a4a 0x24f43098d230f59) (w 0x34960588d249a47 0xefa6a1c3f51a7d 0x209e00a8011104e 0x21239bc7370bd1)) (q (w 0x135a6a2c48b091a 0x34ac1cf8d45104e 0x209e1fa8d43073e 0x153c309898b0bd1) (w 0xef43d187a10f2a 0x262e1d4848d0916 0x350e246848b0039 0x122c1de498b9316)))) (q (q (q (w 0x262e1fa898b0ab2 0x309a6a3c0110039 0x262c6a14c278aaa 0x209c1cf8d0107ea) (w 0x262e17f82b0904f 0x340649c85b31261 0x209a6a4c0b501ed 0x22c1ba482788fe)) (q (w 0x353628889529a97 0x2d262888b491029 0x1e825cdcb9b0f59 0x23023d0c7a70fee) (w 0x24e446b893116ce 0x15ae2b5831296cf 0x15f26a7cacf1029 0x1bc6274d51851a))) (q (q (w 0x35141cf8015077e 0x11fc1cf8d2b1aa2 0x2021fac3f5104e 0xc842c14d51891a) (w 0xfd4413839f09ae 0x30dc15a432188fe 0x209e69e8a6a87eb 0x29ae48687f71285)) (q (w 0xc86190848b005d 0x27d431b87e31155 0xc826a9c6130f5a 0x19ac517432188fe) (w 0x24bc5e188d49aab 0x286c30a88e9117e 0xbc38df6 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(4,15089733908562725355524),(5,16980213949),(6,1062978720179380399),(7,968378385838825631),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,131954415779986),(15,84628017358724685541613588),(20,484580037162635844347011856612615077806084),(21,188186834760201105790816354310),(22,886454532439454422123831173156),(23,121510263562434),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,22971214066318568870453252),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,53881774571556),(47,15089778950057228369924),(48,130306960498860),(49,139104060407995),(50,13245014476742516326422),(51,1085498367583641769),(52,1148557009912471767),(56,13691617436),(60,14942214005766452543494),(61,92919739654292),(62,1396148323836420118),(63,10000212053),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,2194800032385321308686015562851482927395126465505192361988),(71,96725281459813916304801824),(76,855785096552456355),(77,27985092676),(78,307032101584110996091390001156),(79,1071986469458370723),(86,10404224894390134603803),(96,1243008891927830546),(103,954848893111279762),(105,1441184869865873447),(106,1333096279047479334),(107,188022327468054),(110,2089303614319446410256819423412228),(111,1582161660512826952449269436645382),(112,10256777031044749778965),(113,1121523864993988761),(114,10256777044239291965458),(119,1148518521434792083),(122,968373986047230103),(123,963857191877664914),(124,963870386017198226),(125,963870386419851410),(127,25502392349),(129,9335119983614356635794),(130,4464440851152175808532),(135,94569476980901),(136,60755311598650549368701076),(143,15121510078609214046209153087049875460),(162,1121499672852316308),(169,66801121355896757796634760),(176,10330460438842279403528),(178,1270064574820999191),(180,9187473947590642647197),(183,963870386621178002),(190,11806195463340117188633),(191,1261038684069896200),(193,10330559518033947336712),(197,10805821596),(198,10805821592),(199,10805805208),(201,195720317820963),(205,124825206662251983023669283),(214,1315075283132653602),(218,94569275629730),(220,14610213144836326948870),(229,10846928735012546469922),(230,10847144907794660253730),(234,1071984270166581417),(240,819750800968704162),(241,1035923583082487970),(242,1035927981531660455),(243,1612358492768493606),(245,3121473),(246,117109331099801),(248,11806195463339110604832),(250,1148547113099509926),(258,65289669010055928265121957),(266,1035932928931324066),(273,1342104577746755623),(274,90069069184355891866329122),(276,14295179350),(279,842269348727128227),(280,1058459173606678686),(296,1914088669464338473),(301,72544109294885952004866184),(302,131954080358574),(303,77380144857964063808143528),(304,1135028614817333413),(310,140203705983159),(313,104466155413658),(319,70124745022643199228035208),(331,1369121227842879528),(334,97318457409704),(335,562984042241654809),(341,163425616602532670644250787844),(347,563009333962121289),(350,572025879535648827),(359,824250551969702036),(376,25703719020),(395,15384854805890357084186),(400,1062977619862528191),(415,1139539911093215405),(416,1139522868595876012),(432,115463853326510728799469615),(433,11437553313642615029791),(434,122106156644342787438133278),(443,139650796044470),(444,131957302050973),(447,3800421132487614603289),(450,563009332753956884),(461,15385025950923876761667),(462,574473699433001613256558190728),(463,14228742341),(464,69521056876091378421235864),(466,118209782268057),(467,119860593524939),(471,186922681606211),(473,140203907686590),(476,11953868503918762827842),(477,8117540287063394943124),(478,116561655931074),(479,116561924366530),(480,128107333427397),(483,11806479191216354689049),(484,1477237307928551432),(488,12027664488512367419458),(490,1148520721666203814),(497,963883583378350274),(498,1035941177416278210),(499,1035945575865442498),(502,31133455808772301266649138),(506,112162736734356),(507,229254751510547),(510,13135225833340722462788),(514,11437553315291949621286),(515,70125519893996081396629640),(523,12175256455500821782597),(530,7637866384454172639403),(534,8634067138824441004186),(542,3187019),(568,1513254010252525640),(572,114912791199944),(573,131955422773452),(583,119861130461347),(590,209464213651492),(592,136901815623844),(601,113261375971486),(603,3187055),(611,1148556460089540846),(623,140754468831445),(626,140204713124078),(627,1135028616360984749),(641,1148521271623344282),(651,231454378844210),(660,1148531167496462499),(665,227055728287799),(674,140203504820414),(676,9408884439712907468966),(692,1765455588378394630),(693,777459896384585245913946480690),(695,117270416679571600038821892),(721,139104396091581),(723,138554573168874),(724,1071985916682657962),(732,117572721930475793989894150),(736,7748194937405214223364851924860934),(755,9372085536505726861532),(756,1603407919570575428),(761,140754200436905),(766,140204444623038),(775,28991832114),(781,25233924151),(786,1085497268340744399),(791,77380550735813898563551256),(802,9335137999114189865113),(824,14351864145614343290884),(825,3121509),(826,14499438098204019703812),(827,139104396091548),(828,14647012050793696116740),(829,93694961019345754533543961),(830,14794586003383372529668),(831,14794631044877875544068),(832,196271215050812),(833,27985420396),(834,1612358492768493638),(835,1148520721598955670),(836,113262516822174),(837,3547457),(838,1071983718733037726),(841,3252489),(842,1950092727538876448),(843,14499483139698522718212),(844,14610163604140780027908),(845,14794640053176776130566),(846,14942204997467551956996),(847,15827576648814569930772),(848,14351918195407746891782),(849,140754200363161),(850,14610172612439680614406),(851,15827747808692906000451),(852,28454961202),(853,15089787958356128956422),(855,3252501),(857,3186967),(859,3252503),(861,2547993),(863,3449113),(864,27985199154),(865,8781695141206379839646),(866,3547417),(867,3186971),(868,23891599365),(871,28253634610),(872,59380809105458),(873,3547451),(874,3252517),(875,188180185631299740482142339076),(876,3252519),(879,3449129),(880,544989436686442532),(881,3219755),(883,17614096474918247351157474233877225490),(885,3383643),(888,140204713058494),(890,3416379),(891,589329584920319404785757773849),(893,3449143),(895,3547447),(896,140754200232089),(897,13208364209366475923529),(898,3416411),(900,3219787),(902,1035941175671111782),(903,227055728287763),(904,106663500726277),(905,21103076649220552562976365720838914052),(909,25233924121),(910,3219821),(911,106663500726289),(912,954864287280816280),(913,3252549),(914,3187015),(916,3252551),(918,2810185),(920,3449161),(921,3481929),(922,3514697),(923,1035896640953294916),(924,981891382267494490),(932,4058770141606545367113),(933,3449173),(935,3383639),(937,131404995747998),(939,3449175),(940,3800470679781103681558),(941,8154442768665032343698),(942,873800593164091450),(943,873790697559441448),(944,1035934577795940454),(948,3514721),(949,927837191354384408),(952,59380540809289),(953,3449189),(954,1148557009375559900),(955,2924865),(956,544996034964029478),(958,1896075923175522342),(959,544996034963906598),(962,3383659),(963,3416427),(964,3481963),(965,900826588974825544),(967,307042076882410848209233641476),(968,117659959255191),(970,1053948976305422442),(973,1144020968852832382),(974,1153061708312830135),(975,20871659570),(976,9150539930344440873028),(977,1135013769598091388),(978,873798394140835894),(979,954869784503271508),(980,963876983758012502),(983,15705358435),(984,16107577515),(988,100065961246871),(989,1603340847884378153),(991,102266259726501),(992,3800299527601094262825),(997,1441182670104338464),(998,1441184869328953369),(1003,1720444883825385527),(1004,130857655943341),(1005,102266125508775),(1006,1121523314298650777),(1007,851282594758877330),(1008,1765450090820255760),(1009,66524614721561),(1010,1121523315104096440),(1011,1148550411634417830),(1012,66527634612279),(1013,569483248557709473859642834972),(1014,99135717566478937183559705),(1015,828762948092846230),(1016,8892402629997260054577),(1018,130305551278274),(1019,8120868932),(1020,1585451791888744480),(1022,139104127639708),(1024,1071985916615409820),(1026,101166345371796),(1027,2089281327771039405301756061679620),(1028,139103053766828),(1030,117110337765523),(1032,140754468872405),(1034,1720444883825385534),(1036,9298240007917838893258),(1038,954864287079399570),(1039,140754602614943),(1040,8121016370),(1041,2089303612203088261587729672962052),(1043,9298240005711432794180),(1045,1071986469458288813),(1047,968378385838825619),(1049,100066833662009),(1051,1157557611157856458),(1053,132507057873052),(1055,131957099831405),(1057,195720318378052),(1059,968377284984799384),(1061,76776087758510873078464638),(1063,1144042956669296749),(1065,1085498367583789254),(1067,8892402629446632571036),(1069,8892402629444485013660),(1071,126045163706887432245919748),(1073,76775312801574203954585758),(1075,131405465313438),(1077,8560329686730864517286),(1079,70125667485961969869537416),(1081,1135020367473262716),(1083,8855513644349823500479),(1085,981897980142665818),(1087,1153061708111470767),(1089,140754603040975),(1091,855785096552505513),(1093,16107839691),(1095,195720318345284),(1097,113261375897751),(1188,819747499278802998),(1189,11806488197316097802265),(1190,101166412488852),(1191,1044962120431902883),(1192,11437247068867953836070),(1193,66527030607922),(1194,12349243429),(1195,68726725189705),(1196,14462598659850004201478),(1197,1441220604195168281),(1198,2089281327771555914135819929124868),(1199,1720444884026351671),(1200,139103053717676),(1201,200569863221943473470368251910),(1202,7343049350197241128486661276581930),(1203,195724143591522),(1204,3383607),(1205,36573806351877332951031849),(1206,1541626551262151142884897198227460),(1207,1582216129875072045039775274549252),(1208,1071985916682657955),(1209,102265051635863),(1210,53881774612516),(1211,27985092628),(1212,93695551328666912121307177),(1213,93694961032856553415655449),(1214,3481957),(1215,3984938119418889068599),(1216,140203705983135),(1217,22818234453),(1218,3481959),(1219,2941239),(1220,1396148323836420134),(1221,103365435662484),(1222,140204713058542),(1223,140204713058511),(1224,1396148323769196582),(1225,1630363545428901930),(1226,140204444623086),(1227,1342104578082299938),(1228,563010433741979690),(1229,1630371791967707210),(1230,1085496718316355754),(1231,1121523314097201315),(1232,1071985917487964323),(1233,860289795624386711),(1234,195720318345252),(1235,1603335349118509092),(1236,3383655),(1237,136901479940246),(1238,68726725296178),(1239,197370860912702),(1240,1612345298024849487),(1241,4464364289959383040008),(1242,13208364211565834723401),(1243,9408924972109151125670),(1244,27649843256),(1245,117110606332057),(1246,3383611),(1247,3088681),(1248,195719982514212),(1249,66527366152197),(1250,13208364209366475857993),(1251,3088743),(1252,544996034964373574),(1253,3383679),(1254,207266465562683),(1255,69827109437495),(1256,136904768684201),(1257,3416405),(1258,382846105199083528),(1259,2924885),(1260,3615944684552136720404),(1261,4612172466017593229372),(1262,27716763698),(1263,128651249950725),(1264,22884925490),(1265,100616656699542),(1266,27918278712),(1267,66526158291000),(1268,20871847992),(1269,4058747620857750151209),(1270,22817710085),(1271,1153058408234655928),(1272,1121523864994226360),(1273,1148556460089540798),(1274,3416445),(1275,3121529),(1276,68727597400120),(1277,1153061708514517182),(1278,22818750469),(1279,3481897),(1280,25502392379),(1281,136901949841558),(1282,196819494158374),(1283,139100973129882),(1284,140204444623083),(1285,1585451791888744473),(1286,3219739),(1287,1085495069049020623),(1288,127005875314838),(1289,210015244378174),(1290,136903694819497),(1291,1040432681274597526),(1292,3088705),(1293,3449209),(1294,2629943),(1295,1153058409979502793),(1296,3514649),(1297,92370051023005),(1298,76776087758476782445994052),(1299,3473529),(1300,3416421),(1301,130306155331784),(1302,18858582072),(1303,140754200232119),(1304,1612398075388420194),(1305,1139547611097522392),(1306,131400163336254),(1307,563009333626363959),(1308,2891897),(1309,3448953),(1310,572015983460802601),(1311,140754603008207),(1312,3407993),(1313,196819964190790),(1314,623996741834759889795397746750),(1315,3121493),(1316,229256563884091),(1317,544992184458739750),(1318,68726725369924),(1319,66526158290964),(1320,9372067505057135509588),(1321,50516343095271998143191607462529802260),(1322,136904768684215),(1323,23892639749),(1324,97318457401512),(1325,1071983718196175011),(1326,1085495069048692899),(1327,70126220762173494508462216),(1328,69823399079013472785457310),(1329,59380205264969),(1330,3121273),(1331,8389599340),(1332,23958888556),(1333,1135043459767304260),(1334,14027415752),(1335,8120868884),(1336,9187383865151929393302),(1337,25502392427),(1338,11007066169),(1339,27985420395),(1340,25301065835),(1341,8389599339),(1342,1603340847549161545),(1343,9445818464106940571729),(1344,68727597793336),(1345,228704257622038),(1346,14315015698961427202052),(1347,1148557009375559868),(1348,25569173572),(1349,1441182670775517215),(1350,1612420069446180962),(1351,186922681573396),(1352,544989434941472823),(1353,562984042308763680),(1354,1540278906014588953),(1355,1044962120432017571),(1356,1441185969377484837),(1357,1053944575775555645),(1358,140754603090127),(1359,1071983718196240547),(1360,1711563583819587691),(1361,1153060608599883932),(1362,66527702040612),(1363,131403384914083),(1364,208915598762044),(1365,66527702114340),(1366,195720251088973),(1367,12349374485),(1368,1153061708514156719),(1369,1139547611097522360),(1370,140754200363177),(1371,104582487770191247712682005),(1372,13208332681418425950249),(1373,140754603040999),(1374,66526158192660),(1375,1148554810352271576),(1376,986390583580000411),(1377,22817710153),(1378,3088727),(1379,25502916733),(1380,1612349146650828835),(1381,28790399044),(1382,3449191),(1383,3137895),(1384,13208364209366475661353),(1385,1612349146650828841),(1386,1121523864994128056),(1387,9187518998432739565704),(1388,8120868937),(1389,74961407666921880757280905),(1390,140754200223897),(1391,9150544430646875717796),(1392,8560118005452541853745),(1393,8707921675158453280930),(1394,9187446923243293974664),(1395,136901949841431),(1396,42208100647482305233536249587660325032),(1397,572025879535271996),(1398,3121511),(1399,563016481123041336),(1400,348489188809682956153051139841527734673416),(1401,23622975513),(1402,3456755716564354659121853792878012350811127812),(1403,1612349146651091017),(1404,66526158331960),(1405,210015244632123),(1406,101167352037439),(1407,927837191354376338),(1408,1071984270166532259),(1409,9334912792741924946078),(1410,140204713058535),(1411,1040435979809480854),(1412,11585127268431583174682),(1413,1040435979876753577),(1414,196819964190758),(1415,1058450378654703779),(1416,17114316911),(1417,140203505017022),(1418,855787295844180133),(1419,1053942376752324662),(1420,70729171056983362311127202),(1421,855787295844130979),(1422,145655974592827369775372087065332959723524),(1423,68727597793340),(1424,1067481766225600674),(1425,9445854494003337429145),(1426,981897980142665815),(1427,65289410679062857581273236),(1428,1062978720179642575),(1429,1071983719337287846),(1430,819747501359702073),(1431,1053937981793312933),(1432,25301065787),(1433,11806479191216354689072),(1434,11806479189566885912624),(1435,11437260581316170539046),(1436,139652607492183),(1437,139652608213118),(1438,119861129764954),(1439,14631485567),(1440,17047437526),(1441,119861130461268),(1442,117660227166266),(1443,22817710157),(1444,572015983460859954),(1445,28317832031714857941190544562782150670487830790150),(1446,1603340298128564265),(1447,1148549310846885972),(1448,1148549309102055482),(1449,1153058409308414153),(1450,1144014369366466619),(1451,1153058408234410137),(1452,1153058409979633848),(1453,163418362088262686699541282820),(1454,8560329699376322068646),(1455,11437553315291949621270),(1456,12961514543364230834515504117107965956),(1457,13459975101205300746142956716715720708),(1458,995415378645057725),(1459,886441239089080152942978261116),(1460,968378385838825625),(1461,70125372288515545213771929),(1462,986400481130922141),(1463,1153058409375523029),(1464,1603340847884705865),(1465,28253528137),(1466,1085496718383702214),(1467,116560581918872),(1468,12101424440460393652249),(1469,7896035226495579521170),(1470,1441185969646010399),(1471,1071986469458256035),(1472,1153058409308299417),(1473,128657222557782),(1474,1603340846676647972),(1475,981901827359596693),(1476,1333096278779002897),(1477,140203236245679),(1478,1121527164602491046),(1479,3791242392715865111832347824879312316426928132),(1480,1085498367583903945),(1481,1477227411921223688),(1482,3791291394540425290104393029911012724640366596),(1483,96724986320915936273833992),(1484,23891640325),(1485,13909124287743207555098),(1486,9150512897751291936888),(1487,7600842277073078861864),(1488,1153058408100200601),(1489,14462639201593573113862),(1490,114912791191752),(1491,119860459299015),(1492,11806488233050225704985),(1493,1603350193733214249),(1494,130857723322411),(1495,9150620954448621805607),(1496,855785096552505507),(1497,130857723322443),(1498,28253675570),(1499,17047404757),(1500,2080981),(1501,3121463),(1502,9482775010346799063275),(1503,12961514543364230834529014915990077444),(1504,1612349146650714147),(1505,1042420474965446341977811959864),(1506,1441185968840581145),(1507,11806488233050225582105),(1508,1121528813870317752),(1509,139102986395757),(1510,200569863221943472370722406404),(1511,22951944199),(1512,117661368910023),(1513,14056698240332883968026),(1514,1085496718383702182),(1515,927841590474686518),(1516,11437233557518980341782),(1517,140754468823260),(1518,1153060608600154331),(1519,860289794953273506),(1520,140203236384958),(1521,188188346729172904513915453444),(1522,136901949841574),(1523,8744810636617775857818),(1524,995398884292640925),(1525,1153060609002799291),(1526,25502392365),(1527,25569280050),(1528,1724175665335251888982071854546948),(1529,1121515067961442473),(1530,1153061708111863998),(1531,1139543212849717450),(1532,7969822187946138304648),(1533,1441211808303480877),(1534,1153058408301404313),(1535,65289927187889774153334920),(1536,16711622793),(1537,1148536114761744543),(1538,229255490068565),(1539,1085496718316462281),(1540,229256563695666),(1541,855786743873380473),(1542,13540261456164526620678),(1543,208915598770235),(1544,186922681475101),(1545,12545227168736659046429),(1546,3456780219553411529659257856720847195212922884),(1547,3456780219553411529659257746040382752955613188),(1548,8120975410),(1549,8389599292),(1550,12684599417),(1551,563016481055932472),(1552,66526292525078),(1553,544983388365717526),(1554,927843789497942074),(1555,616566079247609626062098907298),(1556,25569468471),(1557,119989023854011543407607812),(1558,1121523315305283753),(1559,1148547110146531482),(1560,1144045709810909342),(1561,130305819607204),(1562,1612349146651181135),(1563,13691756731),(1564,22817710147),(1565,112162736898212),(1566,1441255788768591897),(1567,1062978718233223331),(1568,139100771614868),(1569,954870333856481429),(1570,8486331036854419472534),(1571,139100973129898),(1572,1153058409375260841),(1573,1153058409979240617),(1574,837769594638147638),(1575,8707921659766498492578),(1576,1765455589385273416),(1577,25502392397),(1578,195721459228708),(1579,986391685037899923),(1580,66527030706212),(1581,1049443179064270998),(1582,963862687354896441),(1583,954864287079399575),(1584,11806479191216153296941),(1585,76473302905775407435628702),(1586,10921215616363648040968),(1587,1720444883556614191),(1588,210015244574767),(1589,25569173577),(1590,11437526295343385591830),(1591,140200350539951),(1592,136903493492905),(1593,1153060609002922204),(1594,117570913870297109673148422),(1595,572017632728244265),(1596,25233924137),(1597,94569275646117),(1598,103366375276697),(1599,104465886814358),(1600,1369127825113989160),(1601,193521361985568),(1602,1441211807900737568),(1603,8120868941),(1604,1720571878760570927),(1605,136901479940159),(1606,206724830511158),(1607,1139541563380416668),(1608,1135028614817333420),(1609,68727597391928),(1610,68727597391927),(1611,139654083371063),(1612,563008784206307401),(1613,130304745775252),(1614,1153060606519386260),(1615,959367886505484441),(1616,959367887042306196),(1617,77077913376038258524807326),(1618,8781695141206715383966),(1619,140754468872412),(1620,139101912670395),(1621,1711506411228061782),(1622,1139543212514050235),(1623,1148557009375428795),(1624,25503309949),(1625,1711498716056469629),(1626,77077064627628292944658578),(1627,65893504672012992762839186),(1628,136901815509155),(1629,70729023465009226762715299),(1630,1148554810352115913),(1631,64684689514846208245563538),(1632,100065759666233),(1633,126458535362662),(1634,1148549312122437783),(1635,9335137989766059327641),(1636,103366442328217),(1637,1148519072331587750),(1638,64079857598088279416283282),(1639,14020660531781639405628),(1640,104465886994601),(1641,10256777044239291965461),(1642,963883581633183830),(1643,8523364145386782736542),(1644,127006345191593),(1645,71335294313373298058428578),(1646,1148544913002389663),(1647,1076489519061254295),(1648,139652406460542),(1649,1144027566728003710),(1650,1071983719337189542),(1651,9408915964910835785879),(1652,9408879922918737649830),(1653,1148531167764930743),(1654,140204713058517),(1655,860287595661549730),(1656,140754468872365),(1657,13208350698567593484326),(1658,13208350698567593484329),(1659,1144019320927740062),(1660,102815747006615),(1661,8892402629446632693930),(1662,1144030862041358404),(1663,136353804181624),(1664,9298212981914779746415),(1665,1531363525510807620),(1666,1117024664687247396),(1667,7822266256902535217298),(1668,139652204519508),(1669,16107880575),(1670,17047617750),(1671,126458199531622),(1672,138552827437180),(1673,139654889914492),(1674,136901815509156),(1675,1144050659022061636),(1676,15533275531429326856260),(1677,9372081032905695936580),(1678,66499000662538279307149458),(1679,66499000676057876161347730),(1680,1612349146919657510),(1681,9298276037814301507652),(1682,102265185853589),(1683,139651869827258),(1684,1148531167496429731),(1685,990912328102305951),(1686,138552223965370),(1687,1711499815500619836),(1688,129758144225455),(1689,1693493109143355513),(1690,1053968764762619940),(1691,14094393464882962882622),(1692,206720401080441),(1693,14130777976444977340457),(1694,138554573144173),(1695,14698274978),(1696,4381530368947414688892457042763912),(1697,16107921570),(1698,14698537122),(1699,8855365003568129261726),(1700,963857192078999703),(1701,932350138709885086),(1702,544994385696587826),(1703,1616862092395864126),(1704,120409543688351),(1705,1134990677101756476),(1706,9372081033455855141047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c44a1896b1181 0xaca4b5c8eb11ae 0x1fdc46e4d5785ea 0x356e14686569ab3) (w 0xad26aec2f30565 0x33a6afc15702b2 0x358615a82af05ea 0x1e9a6b1c1771125)) (q (w 0x109c2f64d658fee 0x34c4116857f0b06 0x359e40a8d0e9a63 0x24d2133c1b304cd) (w 0x2a6a6b4c92d0b66 0x25aa6b5c63714e6 0x230446b82e50696 0xba4b5c8eb1286))) (q (q (w 0xc841d94d6d89b2 0x35c61a888ea9adf 0x24e446b85b312bd 0x29ca6b9c8eb1262) (w 0x24ec4a383fd0ce6 0x20340b7811487fb 0x12cc16c416f8232 0x251257fc01115fe)) (q (w 0xd2c5cd4a25944a 0x251446c8d330542 0xd744644b9b91da 0x21c2f78ae89aeb) (w 0x135c09a85ef8112 0xf40ec88929aef 0x35da6bcc2d305a2 0x208a6bbc06f00da)))) (q (q (q (w 0x293c3f180bb04f2 0x247445687791496 0x206c4a28933121e 0x13cc48a4a4b9122) (w 0x35ec0f38d0e9af7 0x33fc30987b3130a 0xb6c17a8a4b1afb 0x292e16c82d3036e)) (q (w 0x34d445f8baf11a9 0x7946be81a3034a 0x8ec0c88a4b1736 0x25cc043815d0102) (w 0xcac26b811b026a 0x153c2ae8d770c9a 0xf041cf806d00de 0x123401783bf077a))) (q (q (w 0xea46b7847f090a 0xd2c46b41358642 0x292e69282b492e7 0x2025cdcb7f0101) (w 0x5cc09782d90342 0x4bc5cd8070975f 0x8ac2c1412f824e 0x3496118857e9737)) (q (w 0x2bec1a88bc30fa1 0x23a452788dc9787 0xabc05c82db1786 0x1b469682b51ac2) (w 0x17240cf85b11a2e 0x15742be8583189e 0xef41cf806f0a9e 0xea423f848d077e))))) (q (q (q (q (w 0xd5c4624bc3826a 0x31cc1cf8836989f 0x4d45e18d6d08fe 0x2f0e0d982ae826b) (w 0x1eb451488431269 0x352268bc93d0c26 0x74c16882d905f2 0x124c4834aff95fe)) (q (w 0x345e69e8d169a6b 0x726a4c1350752 0xa1c2c14d6f8026 0x17646864d778afa) (w 0x27cc2f64d7d890a 0x35dc68e80891afa 0xefc1cf806d0afa 0x352423f848d005e))) (q (q (w 0xf268ec1350642 0x2c3264d49815e 0x1b026bec4231aef 0x36064698d7f8542) (w 0xefa6c1c2a111a9 0xe7c6b6848d1a3e 0x341268fcd1d08fe 0x17ac29d81a3034a)) (q (w 0x22419083a90cbe 0x179c043806f0476 0xefc68f8081026a 0x34746b6848d08fe) (w 0x14ee1a588c88477 0x1eb22f3c34b11a5 0x232218bc613062e 0x356418b82a10fee)))) (q (q (q (w 0x25ec37d87069a0b 0x2354150834b0622 0x341447489191152 0x2ebc10582db05fe) (w 0x135c2b0825d0236 0x4d419083a91626 0x1004326832b090a 0x68410b8d6d077a)) (q (w 0x160c3df848d0102 0x347423f839f0476 0x191c3368d1f010e 0x4d609a8d1d1ada) (w 0xb6211dcaa71a7d 0x4c6b241d983b2 0x76401f4707973a 0xaba682c2d90966))) (q (q (w 0x13cc46f4d1d85e6 0x35960b984d69a3f 0x23b26c2ccff1289 0x2d401e4b5596aa) (w 0x34162468d04816b 0xb5a6c3c0b90569 0x236a16bc4b31126 0x2b3c6b94d8986a2)) (q (w 0xd446b34acf96ce 0x1eac4e58d7b1a3e 0x28044734b678c26 0x26460e089909acf) (w 0x23226b9cb310c25 0x33a6c5c8b51322 0x363615a82af0606 0x24326c7c06d1a5a)))))) (q (q (q (q (q (w 0x160c3d7882700b6 0x363c0d281b5033e 0x15642af806f091a 0xea41df83bd073e) (w 0xd2c4674d8f826a 0x363e23f8d8e9b23 0x198423f802f0c8d 0x11fc1de4d93826a)) (q (w 0x4d46c98d8f0aa6 0x364e2468d8c9b1f 0x1ebc4a08827159d 0x364c0da819f0b06) (w 0x1b4696866b145e 0x363c1d4839f00de 0x157c2ac83ff077e 0x11fc09a83bd0aa6))) (q (q (w 0x2b3e2428d0c87ff 0x4d432386671b1e 0x215a09ac3ff1ada 0x8bc00943ff8b92) (w 0x29141ab88d4845f 0x241c51e88c8948b 0x232a6b6c905116a 0x244c45b8915147a)) (q (w 0x363e644896e947b 0x291652287f71ad9 0x31e445d4d9385a2 0x364c5124d95926e) (w 0x31ec0cf8323055a 0x1ebc6914a25836a 0x12341d4801d187e 0x348e09a8063073e)))) (q (q (q (w 0x346668c87c31551 0x364e19083b31a45 0x24c268ccd191af5 0x34644a188c10efe) (w 0x135c18f81a3036e 0x346c0458ae90b62 0x181a18fc32b187e 0x4c1178aa704fa)) (q (w 0xc7c6b08a44845f 0xea468d848d045e 0x18c61f85ef0cd2 0x30fc037806d144a) (w 0xea424683bf0f42 0x15746c9848500c6 0xef4190839f1a46 0x345a117c1350782))) (q (q (w 0x8bc2a7801d187e 0xe7c24680630752 0x3632117c3bd026a 0x24fa13ec323033e) (w 0x14844be87c51a5e 0x9f419587af1a7a 0x15642a9801d187e 0xefc1de806d045e)) (q (w 0xe7c24680630752 0x11fc01781350642 0x30dc58a83f4805f 0x8be11a8328826b) (w 0x234a13ec7870ae5 0x4c4194431f992e 0xef63328ab08643 0x276a1dfc2e11291))))) (q (q (q (q (w 0x1f7c52543c18a1a 0x1dfe28689388bdf 0x231a017c48b005d 0x236c45988f51322) (w 0x1f7e0228af08f43 0x2526020803d0961 0x23224b9c97311d5 0x17aa4edc8b50382)) (q (w 0x35cc6ac4a258106 0x7046904a4594d6 0x22dc48989151196 0x238c3eb88c49497) (w 0x2d52558c8e511da 0x95c3244ae986a2 0x345e539892a962b 0xc9419382850471))) (q (q (w 0x346e6af8d609a33 0x139a691c4f30f51 0x445ce44e780de 0xbc61788652973b) (w 0x109c2bf828b0bd9 0x17b661f82350346 0x34be1b483670025 0x9cc19c81331ac1)) (q (w 0x144c2974d5980d6 0x39e073803c8a27 0x2252558cafb1561 0x243244ac2eb05da) (w 0x27d45504d7b94e6 0x6643604aa19452 0x5b403c86db0396 0x20543eb845706b2)))) (q (q (q (w 0x1eac4c289cb0d0a 0x18543bc87ad0f66 0x13cc45b47d78b66 0x365e27c8b949b27) (w 0x14826ccc4851a1d 0x14d26cdc3b70b26 0x6ee00381bb07a2 0x1a4c0fe87cd0091)) (q (w 0x1eec0d58249049e 0xd645e08d970d4a 0xbac27c84f70ca2 0x1c4e07f87128493) (w 0x25625e0c255021d 0x2df634b809d16fa 0x31826cec7290375 0xdc29a4295852a))) (q (q (w 0x27d46294c618072 0x1eb44fa80fe9b3f 0x368e11680709b43 0x369648683b714d5) (w 0x369e0df85bf1619 0x13e44ac80ff0d2d 0x24c2844da989ee 0x36743524dab812e)) (q (w 0x13cc27b84f91b2e 0x1eb451486c913a6 0x26146d3850b18c2 0x11c42844d978f66) (w 0x32242ca8da89b3b 0x367c4c289cb0c66 0x1eb43d987ab13ea 0x36be28f87f69b5b))))))) (q (q (q (q (q (q (w 0x2fea6cbc3e91b2d 0x1a2c4ff89d30492 0x261463086c90f6e 0x28a43dd850b0f66) (w 0x36ac1f48d970f5a 0x223a124c7b50ed2 0x61c6418509086a 0x1ed43b487ad1452)) (q (w 0x13cc2428900886b 0x92617586150492 0x9242798485116d 0x368a124c5651b32) (w 0x1b2619283230256 0xcfc1a04d97986e 0x11dc22743418d92 0x445cf46c98846))) (q (q (w 0x24c04a838c973f 0x92623f82489b63 0x19ce5d5867317d9 0x29a62c98a691b35) (w 0x9246d9c4851b09 0x1c4e1ac87128493 0x99a6dac4851231 0x99e19c829b045a)) (q (w 0x160a5b6cb6d00e1 0x348a6dbcb6d0846 0x12342428db7046a 0x348e12482670916) (w 0x24326dcc423187d 0x32c449888fd16e2 0x184c3d68a2913ea 0x1574691858708fe)))) (q (q (q (w 0x28043ae4b718492 0x348e50088da9963 0x34926ddca0111c5 0x36b44714d258b9a) (w 0x36f63f9883110d2 0xac266dc01b19b5 0x81e0ab8d5f040e 0x34963128d250025)) (q (w 0x184c5b88b311b79 0x243456c88fc9663 0x157423f8b3116e3 0x6cc6834b318492) (w 0x36fe53c89069b7b 0x22044248dad1255 0x27d44e98a7313da 0x184c5b887ad1b7e))) (q (q (w 0x11fc59882490aba 0x163412085229663 0x65c0e5835d0446 0x1b8c38486d912ca) (w 0x1f841e2816d0d4a 0x1a1440a827508ae 0x1e1c4c289cb03ce 0x1eb43d987ab1452)) (q (w 0x99e2ce82668483 0xfc2598cb311b65 0x25c04888750796 0x20dc58a85829b67) (w 0x2c562cc880909a2 0x20da6dfc4f311e1 0x2c546e0c6471afa 0x241258acb310b32))))) (q (q (q (q (w 0x15f26e1c8f515b2 0x16646e04d7d9afa 0x37161d887f69b83 0x9d4355872b07a2) (w 0x79c27984f709f2 0x23dc47788150d0a 0x16cc1204dc790da 0x69405c8c408483)) (q (w 0xed4370849b1b93 0x9026e5c7ad13a6 0x372c120c90710e2 0x1eac4e58c611b8e) (w 0x9026e5c7b3130a 0x26146308dc715b2 0x370c3d589cb0f66 0x136430981e9099a))) (q (q (w 0x372c30942418f5e 0x11fc2ae81e9099a 0x2cc41248b150f5e 0x28a45e58a7c9b87) (w 0x11fc48286130f5a 0x9043d78dc311ea 0x9242ae8b31162a 0x9266c488148483)) (q (w 0x2c54120848516cd 0x9042428cfe8483 0x2c5600b80ce8483 0x113a560cac109ad) (w 0xa14192444f805e 0x2d9e13d86069663 0x251c4a2884f14cd 0x90451d89449797)))) (q (q (q (w 0x4ac41d8d249477 0x8d4587832702ea 0x33fe246848b0f36 0x90467f82411795) (w 0x362650088ec9797 0x9044a38a3b0f86 0x30da5e5cbcb1b87 0x12343cd8c3f0846)) (q (w 0xcac554893b0916 0x161c31d4c3f928e 0x30fe4a3832b187e 0x370a6e3c1b70ef1) (w 0x28ec3e18bcb187e 0x304404e4a3b8482 0x30d25e5c81b1122 0x5b43504c3f8b6a))) (q (q (w 0x4d26e1ca8516fa 0x1a7c1c480b90692 0x33d461f8dc3030a 0x22442ae88c305d6) (w 0x8f418488591036 0x1a2c3da87b3130a 0x159209ac6130f6e 0x46c09981351b7a)) (q (w 0x28a45568bcb0a16 0x251430987ad13a6 0x24cc184890f047a 0x260c1fa41358482) (w 0x18c409a832704aa 0x251430987ad13a6 0x6ea09ac241121e 0x234392867109ea)))))) (q (q (q (q (q (w 0x4d20ddc50b150a 0x136426d880909ba 0x193209ac2411276 0x4d465647258bf6) (w 0x4d651d824119fe 0x69401580a11a35 0x165c04d85230762 0x1e36514869d0f1a)) (q (w 0xd344b1c34f12c5 0xcbc284838908a6 0x355a3c6c78d030a 0x126c45681a50172) (w 0x1e341db843518b2 0x230c175899111b2 0x206c44883e90aba 0x1eb44e9850b10b2))) (q (q (w 0x1ed43b487ab12d2 0x243c30987b70d16 0x2f2e56c88fe8f1b 0x23b431889330f1a) (w 0x1e364a2890f047a 0x1a843a081811b39 0xe22656ca850d2e 0x614197850912c6)) (q (w 0xbac67a8c3f195a 0x22441f4855d1186 0x1ecc4c288591036 0x1edc34587b50ed2) (w 0x2ab45e589638c26 0x184c3d68a290f1a 0x1364404890f047a 0x23b4499850b128a)))) (q (q (q (w 0x1c94325478d8482 0x4d651d81350f1a 0x2a392ca3b067a 0x9444b1478d89b6) (w 0x1ecc285855d1186 0xed467e49638c26 0x2514487896311fe 0x10bc6e0893b11da)) (q (w 0x90449987250f1a 0x11fc09a8a3b0016 0x6d40cf8db6826b 0x1c962cd8db88483) (w 0x341a387c70f0ce1 0x544158478d8256 0x36b43094151829e 0x24fc442880f109a))) (q (q (w 0x258e09a893d125a 0x257251dc2350345 0x123465f4bcb87ee 0x4d44a04c3f8916) (w 0xb224b1c963197f 0x308e61183cd12ba 0x1f5a5eecbdd17b5 0x24b4453893505da)) (q (w 0x1ff23ebc885109a 0x18c4c58cfd8192 0x15ec0d14cff867a 0x3140a4810309ae) (w 0xd1415782b50402 0x316245806d1aee 0x30ec3d589cb1561 0x2c0d986131a3a))))) (q (q (q (q (w 0x347a100c4db1012 0x184c3d589cb15f6 0xbfc100864b067a 0x1ebc6b487d717ba) (w 0x7a4242866d17ba 0x24f44b181350ac2 0x142c5524135826a 0x4d609a8cbe8403)) (q (w 0xad23ebc4e707fd 0x55c0ac857f021e 0x4d427385c90fae 0x56410349638aba) (w 0x4d44b185650fae 0x5400887a6840f 0x2f723ebc36f0a52 0x4d410389638cc6))) (q (q (w 0x17241168cfa840f 0x15943648071026a 0x15f2017c207005e 0x1b262e480710846) (w 0x4d43648267005d 0x1a6442f8af4805f 0xedc1d88bed1362 0x1c1c4fa898512d2)) (q (w 0x1eb43d987ab0f52 0x184c285848505c2 0xc4388871f0f4a 0x10a43d187a70ec2) (w 0x15f411a848d084e 0x30bc281834906de 0xcec0958d9716da 0xbc036813d00d6)))) (q (q (q (w 0xbe09a89630b92 0x22c2364cd730eb9 0x28046098cad005a 0x36ec4d88d9b1b62) (w 0x1e8a383cbcf13da 0x15f4214848d1962 0xffc4b185c916fe 0x4d430987ad13ea)) (q (w 0xecc09a43ff805e 0x1ea650088de8ec3 0x2ac64828d8b11b9 0x8de0358d3f046d) (w 0x147c28585950e0d 0x28a45228dbb0c7a 0x1ecc4c289ff13a6 0x1ed43b487ab0e9e))) (q (q (w 0x27d43d487b70d16 0x2ac44b586150f5a 0x18541a487ab12d2 0x12146ab8a750766) (w 0x624097815b0656 0x258c06482371a4a 0xbc66d806d040e 0x4d42e4857f021e)) (q (w 0x15941f483ff00d6 0x1ac5ef8760825f 0xecc69483068313 0x4bc0c48017103a) (w 0xbc1ff806b021e 0x4d42e4857f0c4a 0x4be3d4891a821f 0x32411b81af00f5)))))))) (q (q (q (q (q (q (q (w 0xad41958d5280f7 0x1eb44e984950172 0xf1c44e41898c26 0xd240c4890d11ba) (w 0x6bc40e83b305b6 0x1a2c03d8237002e 0x15fc08786130f6e 0x258c2e4802f07fe)) (q (w 0x17ec32b402f826a 0xbe09a85c9005e 0x23f203dc5c90cad 0x11fc017410f9a46) (w 0xdb44b88082805f 0x94427a8b948313 0x157446082eb19ea 0x27744d882a716e2))) (q (q (w 0x24e44868485025e 0x2154446893111d6 0x27d44c28d6b102e 0x1eb43d987ab13a6) (w 0x198c3d7847f0c26 0x21ca103c02f026a 0xecc2eb823786e6 0xdc432c43ff8cae)) (q (w 0x57443987078bae 0x9441758a9d172a 0x25ac46082a719ea 0x2dc42ae89dd1362) (w 0x24e44868485025e 0x2154446893111d6 0x27d44c28d6b102e 0x1eb43d987ab13a6)))) (q (q (q (w 0x1ebc09a847f0c26 0x35aa3b0c02f040e 0x2a741ff47a994ca 0x195c2f8877487ff) (w 0x258e67888088be3 0x2bdc3c545f18be2 0x4c008801519aa 0x29162d885d70e1a)) (q (w 0x4d410385f10ec1 0x23dc1da8d34840f 0x71c1624761920e 0x23f41da8a6a94eb) (w 0x2772535ca73121a 0x1d82558c5350586 0x1eb44e989f514d6 0x198c017847f0c26))) (q (q (w 0xd4c5f14761826a 0x14d425382cb01fe 0xb846cd8bab0382 0x241c45d88d1122a) (w 0x24ac49c88811016 0x1eb44fa8a290f5e 0x1eac4b487b3130a 0x2bd627a882294d7)) (q (w 0x14d44a983f70546 0x23041708cf50382 0x2234498891b11ae 0x9b43318a77102e) (w 0x26143d6855d0bea 0x121453581350f66 0x1d842ae847f0c26 0x81c01787af04da))))) (q (q (q (q (w 0x1d8609a86630bea 0xdbc54e8a450cad 0x184c3d989850766 0x4d43b08485040e) (w 0x2dc61b583b2948b 0x29ac4b1c963195d 0x1214103802f16e2 0x11fc09a87610c26)) (q (w 0x2df2535ca450aba 0x16c432e83491826 0x33d45a68ad11362 0x23046d288d705d6) (w 0x21544468931121a 0x274c5148cab102e 0x1ecc4c287ad13ea 0x29dc30987b70d16))) (q (q (w 0x184c3d684850612 0x1ebc4b1813516e2 0x4d43b08207005e 0x29ac522855d08fe) (w 0x81e6d9886c805f 0x303c18985871759 0x1d8619889f50dea 0xdc44b1ca9d1739)) (q (w 0x175c32c4a4586e6 0x2dfe635863694d7 0x7c25cacd251a89 0x33d462a8cad030a) (w 0x2e742288b951b2a 0x2eac46a837306e2 0x23ec2ae88bf1322 0x2144409834916fe)))) (q (q (q (w 0x286c56686fb1112 0x1f2434587c70ed2 0x18dc3e187731b36 0x242c28588e90662) (w 0x7c61d985fb1286 0xa8446a8a450765 0x18dc3de81f113ba 0x24bc285813508fe)) (q (w 0xbc47489430662 0x2e5641d862483e3 0x17c203dc66300f5 0x7c60f881350cc6) (w 0xb140558c130375 0xec416e81c10596 0x31542f488bf0356 0x2b34345855d1b36))) (q (q (w 0x1dcc3a586df0df6 0xadc3e187c911f6 0x189449b858914e6 0x204c2fd847f1216) (w 0x24bc285888910a2 0xd245b888d51286 0xdb41b78b9d08a2 0x2a7409a802f03e2)) (q (w 0x7c41b6836f173a 0x4d41d9802f026a 0xdb41b789628357 0x7c40d586630cb6) (w 0x2322017c135005e 0x6ae46e89db166e 0x6ee4c889871571 0x113456041f18796)))))) (q (q (q (q (q (w 0x14cc46b43b380da 0x17ac32f453391d6 0x1eb44fa8d668be3 0x5c40bb81168c4b) (w 0x200412b834692c7 0xb5c0748c5a930f 0x2eb61508c1685af 0xbc5f1c6250c25)) (q (w 0x20662138818982f 0x8de32d828d046d 0x305e0178c17127d 0x1f62576caed1619) (w 0x21c2f54c5b884e 0x11942f54caf8112 0x8ee2f7823b09ae 0x254a65fc2f501ed))) (q (q (w 0x2f5a66dc8e30a16 0x13443ec4d1b8696 0x6bc06247d99012 0x1f646be87fd0206) (w 0x348e60b848b091a 0xe24135815f0dcd 0x95c683415f870e 0x13442d085830f7e)) (q (w 0x11fc246880909ba 0xbcc16b8c3e84d7 0xfdc41142d7890a 0x14bc0ae81910392) (w 0x237c3ae88c5161a 0x238c4348b51184a 0x2b02373c5b10fe6 0x19346bb83450846)))) (q (q (q (w 0x36025a8c01318c6 0x46c10b83170c1a 0xcac21184d70b06 0x3143fe8d071aee) (w 0x1b9c5a88081035e 0x9ac5ee865505ae 0x184c3d687b3130a 0x122c23f8485091a)) (q (w 0x17842ef802f182e 0xbc2b081351a46 0x9ae1b8865e818b 0x234216bc0891a95) (w 0xd0c683431785c2 0x1b9e40484dd0366 0xbcc0d781cf1975 0xf401f89e296a3))) (q (q (w 0x239a5a8c26b16a2 0x1ebc5a88c3f9b02 0x123430987ad0916 0x122c6a28a2496a3) (w 0x6bc11d4a25891a 0x1b9c5a88caf144a 0x305c09a848d08fe 0x3160178561018a)) (q (w 0x22f209ac0c30101 0x8ee49688d31322 0xcc4607834b17a5 0xbc49e46e78542) (w 0x16845cd40c5818a 0x25fa512c80909a2 0x241447a88cf0b12 0x2d464c78b9c92ff))))) (q (q (q (q (w 0x23bc46481f11169 0x1bfc38187a083e3 0x2e6e354860f130a 0x292c1da809b0ef5) (w 0x292e2d888f11202 0x238c495897f1261 0x2c5c3a4497f8f5e 0x7c415088d7118e)) (q (w 0x23ac64c88da83e3 0x2e6c0f888e511ba 0x16c4525897f0f5e 0x1e2c5bf87a683e3) (w 0x33ac61280110662 0x7c41ff83731a52 0x2a74242855b0ab2 0x199432b85d70cb6))) (q (q (w 0x243a0f8c47f018a 0x23fa1ffc9070b66 0x24523a4c8f70b66 0x23724bfc91d0b66) (w 0x162415e4a4b9aea 0x2374483890f07fe 0xed439b42bd921a 0xd741718af087ff)) (q (w 0x2a6c5bf4737808a 0x92447b43ff87fe 0x35ac3de89cb07fe 0x7c42ac884b057a) (w 0x12146554249818a 0x1f3c56689f515ee 0x35c468088150fa2 0x212c124893911fa)))) (q (q (q (w 0x7c606281f10ab2 0x24c42c483b51499 0x7c4495890511ea 0x322a0f8c0c50ab2) (w 0x1f3c0f38815036e 0x7c20f3caa10ef6 0x2dfc48041f188fe 0x347c6df833109e6)) (q (w 0x3142ac84850493 0xffe0ce803e857b 0xabc05c81a513b1 0x1cda425c3b50562) (w 0x130c0b74737876a 0x26420b7c0cb0606 0x11fc15e49d9943a 0xaf42428d10857b))) (q (q (w 0xed43a58d02857b 0x1f0c5004af1921e 0x23b42ac88ff15e2 0x7c450482bd128e) (w 0x24ca0f8c47f018a 0x67400e42bd9a1e 0x123424583a116f6 0x2aba578c2f71646)) (q (w 0x4f40384aaf834a 0xac454281b11a5a 0xec405c870f0566 0x2eac6cd8493092a) (w 0x1f0c3de87730e96 0x22f400e8d670322 0x142c407884d110a 0xbdc484848b091a))))))) (q (q (q (q (q (q (w 0x26425cdc0c503e2 0x22f44698d810df2 0x7c42858b9b17a7 0x359a5cdc1f111ce) (w 0x2a2647c83b51512 0x3145cd855f1212 0xe144844b9b83e2 0x67407483a0982f)) (q (w 0x34a45018be51af2 0x7c449f4c6385ee 0x224c4d54b9b9736 0x212a645c37310ce) (w 0xed447f4c998656 0xf44d54cab921e 0x195c16b88769977 0x11fc5cd4d078cb6))) (q (q (w 0x344622685ae9737 0x348e484877111f1 0x2ec2692c3b511f1 0x7c44964bb186e2) (w 0x168c32541f19736 0x33c44048ca68b47 0x7c45678b9b8cce 0x34ac5604d4b818a)) (q (w 0x27864f084929583 0x19226a9c0f11889 0x136c404800b04c6 0x191c1bc8ac09ae7) (w 0xe826bac6610cb6 0x35cc5918d0705ee 0x196c43b84651aea 0x19845cd8bdd09ca)))) (q (q (q (w 0x2c8e0f880c51a96 0x2c5918d1d1a0d 0x11946ba84db1ae6 0x13945cd8bdd10ee) (w 0x7c406286610cb6 0x348c49640c59a96 0x2c8e1da89e083e3 0x2dfa062c47f0189)) (q (w 0xa845f74b7f8662 0x2fbe46c8a010a16 0x348e46f84f311d9 0x243c6a5c4f31201) (w 0x2c8e2858b229aeb 0xf1a6bcc4f31195 0x1f2444f868b05be 0xd446bc8a0109e6))) (q (q (w 0x2fbc4a34d799a26 0xac25f7cd231af2 0x11bc4b74d799306 0x2bec196832f04e2) (w 0xe3427b850909f2 0x1c5c3b387d11296 0x18b26c5c18706a2 0x33a182c4bd060a)) (q (w 0x29fa6cac0b10292 0x2bdc1f685210b62 0x142c354897d076a 0x23b45bf88fe87db) (w 0x9266ba84c50492 0x122c5bd83ff1039 0x9245f7897d891a 0x121468980c50c5a))))) (q (q (q (q (w 0x9246cc89328493 0xbdc1818bee8493 0x9262428249057a 0x225a53fc37319a9) (w 0x22c244bc2a1078e 0x277444b88c515a2 0x1ef43e48acd0d16 0x225e3d78d6b0f86)) (q (w 0x24ac4678589146d 0x225e3d7889711c6 0x2dee150879f1321 0xbdc1808303112d) (w 0xb6c1a485b11412 0x196c4ca80c50c52 0x18ba44bc2490cca 0x1bfc1f6897b1322))) (q (q (w 0xa84354860f130a 0x243411b891b11ae 0x1ebc44b88eb1262 0x18a416d83491412) (w 0x2a744ca80c5090a 0x92612486650cb6 0x2ed43e143ed9212 0x234a317c2491ace)) (q (w 0x92431782a112fa 0x24b412488e7090a 0x2a241f6462f8492 0x18b4124862f098a) (w 0x142c5e943ed818a 0xfb417b830111ce 0x24fc124892d0492 0xb7c33d42498492)))) (q (q (q (w 0xbdc31443ed8542 0x19ee50e83ec8c5f 0x2404464889d078e 0x14ec464889d05be) (w 0x2ed616b865e912f 0x7ae50081eb1751 0x9225d4c6c70245 0xbdc6834bd39736)) (q (w 0x19843148bd317ba 0x16aa124c249018a 0xfb44644bef8882 0x38a683c901113a) (w 0x2f4c6864d978606 0x1bc2124c4850492 0xe2a522c663148a 0x7246904bd3852e))) (q (q (w 0x13c420d4d998b6e 0xdc412d441b8d4e 0xe3a12dc099039e 0x182353c093012a) (w 0x10c420b406184ca 0x10960458424882f 0x2982574c30915d1 0x12941144a6183be)) (q (w 0x6262f081889b3b 0x33d2651c54f1945 0x122c6824cf58a22 0x369626e8bea9a0b) (w 0x3272645c28d1915 0x840234c9d80de 0x11e0ba8bae8043 0xa25d7c1731a81)))))) (q (q (q (q (q (w 0x36c45be40299732 0x86049802096fb 0x25f25ccc0171aa5 0x111c23d497d890a) (w 0x31262af8c489a83 0x1e2a6a9c0130f4d 0x1e2e00880150026 0x354a535c66514d5)) (q (w 0x180a6a9c011002a 0x2852515c6091456 0xdc45354dad898a 0x224c25989aa94d7) (w 0x27d45638d789b6f 0x18a26dec9d31b73 0x3026dfc3010abe 0x14246e0c187030a))) (q (q (w 0x19f43a086b108e2 0xa9c1da83b10cea 0x124c5a384950552 0x1f1c3a586cf0ed2) (w 0x204c50084f10f86 0x242c474891910a2 0x168c3ba4dc38492 0x168e3318cf11012)) (q (w 0x9246e18943127a 0xfb435d801e8eeb 0x1dd200fc18705be 0x3614124892f0a16) (w 0x13cc66a42498492 0x13142ac862c8d77 0x122c4d080848eeb 0x19226e1c4270b96)))) (q (q (q (w 0x136c26e8ca90cee 0x372e3338ca997d6 0x1f5a6e6c4e71a21 0x26846a247d786da) (w 0x374621385df1b9f 0x8cc0c484290b09 0x122c6a841898bc2 0x3756098822f1ba7)) (q (w 0x6260c48133185d 0x196a617c36f1ba9 0x375e3328a9d0fae 0x24e26ecc36f0cb5) (w 0x37643b549b5936a 0x229c1de8665153a 0x144e1e685129bb7 0x170a139c2730471))) (q (q (w 0x1a1c5eb4c0d981a 0x3462343c4b31126 0x377661b80710256 0x1234245803f1975) (w 0x34fc6a8837c9977 0x377e6ca8a070916 0x6cc158880919fe 0xcfa67fc33d0602)) (q (w 0x33fc0da82631a62 0xc0c6ef4cff9976 0xcf467f8c41055e 0x34c41204cff9976) (w 0xc9c09587fd1b1a 0x5c19e8c471972 0x26944994d31846a 0x18d43e1877309e6))))) (q (q (q (q (w 0x30c4587832b127e 0x11044d084d70262 0x9045b685871a22 0x6940d781b115e2) (w 0x350c698866b046a 0x24fa120c6110492 0xcac15980b9070a 0x24242c38d150602)) (q (w 0xa2414585a8870b 0x68c1c28af103ca 0x34c433582410bda 0x18441248d43046a) (w 0x4c2948dd483cb 0x37446a182418312 0x796308824903ca 0x1e6c04180810d75))) (q (q (w 0x33ea1c2c48b1b86 0x7922d4c5cd0466 0xe163088249070a 0x251c4608c7711ad) (w 0x12341c245ed9262 0xc9c3928c36870b 0x33ec2e580130262 0xe122d4c2350b52)) (q (w 0x9240f285a91412 0x13cc4a041e58c22 0x20240d88d8c870b 0x24fa35dc01709ba) (w 0x315c6c647258c66 0xde44048d7304b2 0xcf433086490c96 0x33e46a28afe8f37)))) (q (q (q (w 0x9241b58a030652 0x9546ac4af18c22 0xdac6688af10472 0x19e2578c6110492) (w 0x9bc4114aff854a 0x13d4254838f0712 0xa8c16f80d9030e 0x376c3ab868b054a)) (q (w 0x13143e187c9135a 0x234c0f8863d142a 0x24b449f8885101e 0xe143cd8d3d0656) (w 0x184412481e50f5e 0x62c53881f096db 0x1b409887911b2a 0xac40d98ddd1a32))) (q (q (w 0x34f45788b6d1a2a 0x184412483850f36 0x2620f8c30103ca 0x7c465c8b6d06d6) (w 0xe1430882490602 0x7c660b893e8133 0x2640f1828b04d9 0x9241c282f707aa)) (q (w 0x118422747918c22 0x134c086826d0c5a 0xca461d83a1083a 0x6840ce82cf18c6) (w 0x280c3c880170036 0x169c17b836b07aa 0x184412483850f36 0x14d2086c09903ca))))))))) (q (q (q (q (q (q (q (q (w 0xa941518cf515ea 0x7043e189ad159a 0x234c45e82cf94e6 0x24fc442880f126a) (w 0x43469e87af125a 0x184412483850f36 0x213a04cc09903ca 0x1076689810d89e6)) (q (w 0x125405c89670565 0x18cc3e187730e96 0x113e20e87af1a26 0x2645cd81e50602) (w 0x169e33285f288c3 0x2642d384611a11 0x20140c882aa88c3 0x12541d880b9014e))) (q (q (w 0x1d2c5e789ed0926 0x18cc6de87c30eaa 0x1ebc20e8d13135a 0x92418482f70572) (w 0x2e6c0f284610c22 0x34042f642ab8132 0x2fc014441d928e 0x13cc44888c3115a)) (q (w 0x12545e783b1014e 0x1d2c3ab8493168e 0x26b431987c30ee6 0x1ebc2278303021a) (w 0x79415582bd083a 0xa623080991736 0x1c7c3888589059d 0x543438b9f0f2a)))) (q (q (q (w 0x4400988730e1a 0xef43328a9d1bb2 0x1ebc30882490052 0x118404c8b9b03ca) (w 0xa46eb8d088053 0xa630882490132 0x2e6c67f8b9b1a61 0x9242d48cba8133)) (q (w 0xcd45e9410d8c22 0x1a5c379868b030a 0x36a44ac80790f92 0x194c50984f90b7e) (w 0xec442f41e586ae 0x51405c84990d9e 0x18dc07f832b0d32 0x1f443e7874b13ea))) (q (q (w 0x142c2c9859503ca 0xa941518c2a83cb 0xaae3a586cf0926 0x194c2df82bd8d4a) (w 0x1ef427c84f71396 0x99c0f286330f86 0x20f443a87ff03d2 0xd5c489850b1202)) (q (w 0xcd434a41e59196 0x36a434b87c9030a 0x99e1ab84f912b2 0xb7453485bd0b7e) (w 0x79445b867318ee 0x142c2d4810d1196 0x92404c891b122e 0x20f443a87ff0c22))))) (q (q (q (q (w 0xa448e89131202 0xa45cd89168133 0x280c3ba80f6821b 0xca4465813105ee) (w 0x85c1a48357091a 0x272c47885730ca6 0x1f143de82b70f12 0x246c48b8a730b12)) (q (w 0x24544bf8511021a 0x1844124891d0132 0x26601489131202 0x199454e8dd919a9) (w 0x374c66a410d877a 0x9066e881e58482 0xa404c810d122d 0x212a014c6110492))) (q (q (w 0x2cbc5e040998a16 0xb3e5e08322821b 0xf601e803f05a9 0x107625c855f0c4d) (w 0xa2227c0ed0fdd 0x353c3424029890a 0x12661b3888688c3 0x18b22f6c2fb17e5)) (q (w 0x232234ac2f70ac6 0x239a3abc89d05be 0x110c23d423b8476 0x1f0a204c40b0812) (w 0x31dc46344438efa 0x11ee47a87491166 0x182c30082810539 0x182e59883268503)))) (q (q (q (w 0x251a3a4c55b0609 0x23b448788ff16fe 0x23044c888d68efb 0x36ec498479191d6) (w 0xa640e982128f37 0x1fbe25c8bf283a7 0x202c424888112dd 0x1b403585ae9017)) (q (w 0x2ff42b18626910f 0x18422084d691eb 0x15ca4b7cc37063a 0x127431e497f8a22) (w 0x151a24ecd3d0f5e 0x151a538c3e3007e 0x1502233c54308ce 0x29c2578c46508c6))) (q (q (w 0x29c62aa83e3133e 0x2bd62a388670a81 0x76c0d083211949 0x2e1447b41db8a86) (w 0xfc02085468643 0xa42a6848b007f 0x1dd440e4b31891a 0x3e40c7817896db)) (q (w 0x2f945b6830301f3 0x1b40ac842c970b 0x6842a383e3170a 0x4c41928329033e) (w 0x29740ed80130b8e 0xa42a68b310036 0xed44784159891a 0x1d2c6a584f30926)))))) (q (q (q (q (q (w 0x76e68986370f86 0x243c47f83b507f9 0x25c458d832b03b6 0x1b0c2a083dd010a) (w 0x22404585d108ce 0x1234014854d02b2 0x5662428acf1b96 0x2bd434487530a85)) (q (w 0x122c246803e83b7 0x11942318a9e87fb 0x26862ed89a08ea7 0x1d2c57acd250925) (w 0x109c4d04b318f86 0x2b3c2a683fc9343 0x16a45674b858052 0x18dc68945a9970a))) (q (q (w 0x2f4e32987cf13ea 0x1a2c3728997070d 0x26643e187c90556 0x213c16e86350a1a) (w 0x236449d88c3128e 0x2f4c487881b10b2 0x16c40d083270656 0xc242a0899f0a8e)) (q (w 0x2db2372c1910a9a 0x265e00b8301035e 0x36340368d5f0859 0x10b600b8327033e) (w 0x22b406c8dbd1505 0x243c48e88d9128e 0x68c1568bd30fba 0xab619585430b62)))) (q (q (q (w 0xa74156853f0c09 0x30dc19c896f08ee 0xf8c4cb842d0636 0x4c424286e50786) (w 0x5641a481db1a5e 0x2e1452e801b1b96 0x16a40148acf0a9a 0x2244318466855b)) (q (w 0x5645c28a5d055a 0x5660148acf0a9a 0x15fa156cc550641 0xca218dc22d0b3a) (w 0x2f04193427384e6 0x10b652e80128643 0x150223bc08704e5 0x521eec5e307ba))) (q (q (w 0xfc1ee81db1716 0x363201fc1590052 0x242229fc12b063a 0x1f0c3a585a995ea) (w 0x18f669e893f0c7a 0x2e40f8cd3d03e1 0x18f2372c3030566 0x268429f83270656)) (q (w 0x119c0d0819d09ca 0x5642f186c30cbe 0xfe01f80130052 0x7229fc36d1715) (w 0x14fc6a2863d802a 0x218e246802902b2 0x62c08b8d950561 0xc76029812b063a))))) (q (q (q (q (w 0xcac49f86810559 0x20740d2819f064e 0x62a340c0291342 0x1a04484415182a2) (w 0x3ec18e8151022e 0x187c3108d3d090a 0x28fc4d084e50cbe 0x14c43180130bc6)) (q (w 0x123401f85550aa6 0xfe0ac80290a7e 0x296a07dc3030fb9 0x6c00983e30bca) (w 0x150c31086588317 0x2c1c0ee8cc507aa 0xa401f886306d6 0x173c652403f82b2))) (q (q (w 0x19941de8a9d063b 0x564014803f0a9a 0x4c41b78476807f 0x2f9437280f888ef) (w 0xcac0cf81a10676 0x11dc1928329090a 0x2c4c3308665091a 0xfc1b781311bb2)) (q (w 0x161201fc02902b2 0x333440245dd8bba 0x1a064358b0a8cb3 0x2062372c1d705f6) (w 0x153418e48198bb6 0x3640328ab8863b 0x1961e581c105c6 0xf1e4bd8a1d078d)))) (q (q (q (w 0x229c469837f1179 0x5bc1bf876a90c7 0x239c33d895a86ff 0x19ee45388d3122e) (w 0xb5c1ba868904fd 0x25be68d8c2484ff 0x265231ec0110c79 0x19ec49f49978b9e)) (q (w 0x28763328b588cf7 0x150252ec5e31769 0x266c49a4a8387c6 0x2ae66b587c50f12) (w 0xe225acc3a30a81 0x16244a14b6d830a 0x11bc5b14b85926e 0x2ed62f284c696c7))) (q (q (w 0x196c5e9c5cf0cdd 0x20dc1428bf497e7 0x17ec2bf42858bba 0x7d4344828317ea) (w 0x1764142842907c6 0x1a261328bee850b 0x24c448d89b511f9 0x2fbe6178b9c936b)) (q (w 0x326a0eac55703a9 0x22a25facd770016 0x1340e9401f803e 0xdc40ec41d385f2) (w 0x83e026820e83b3 0x2c4a2a4c1d70a91 0x76e043808b03b6 0x242c4838c1f1219))))))) (q (q (q (q (q (q (w 0x27de4fb8d6a97fb 0x225e46e88971219 0x305e4838a7b1219 0x235a60fc2e1166d) (w 0x30a44674c259402 0x232a617c79b1857 0x1e4a614c12f1852 0x1d8438a47938cf2)) (q (w 0x318e01a80de98af 0x24224f1c9e3173d 0x1a5a64dc47f160a 0x36c44588b47172e) (w 0x7345cb8b8e994b 0x1a4c0248ca5166e 0x1e44ac86a50db6 0x36c06c8c131b62))) (q (q (w 0x1eb44e9803505c2 0x1eac4b487b313fe 0x73630987b70d16 0x234a349c32d0d2d) (w 0x7546108001039a 0x6440c583c307d2 0x9a404380830a96 0xa241b883490a56)) (q (w 0x73604584a50bca 0x1a6c35880c11579 0xe1c11f831083ab 0xfb40ea4311865a) (w 0x2f3c6098db111ce 0x274c4b4874f0d16 0x185c3d687ab0f6e 0x75627884f505c2)))) (q (q (q (w 0x13c427a848d0399 0x329608888be839b 0x326c58281cd1279 0x7365c5853f0916) (w 0x326e23f85a31211 0x2eb2203c88b080d 0x1eac4c289690a26 0x32ee170861d0f66)) (q (w 0x197a666c5d71319 0xa1c6234cfb86da 0xb6267dc36d19f6 0xdc465fc2d1197e) (w 0x3604135848d10ce 0x21c04587af11ce 0x33ec12486130f5a 0x219e23f84a5039a))) (q (q (w 0x208c20dc3b10835 0x336c1fb82a310be 0x23142858b4705c2 0x75266dc9d313da) (w 0x13c41a58bad000a 0x24b447388d3000b 0x219c2f0826b110a 0x25a43a789ed179e)) (q (w 0x184c3d687ab13a6 0x11fc67d824904d2 0x333464d81cd094a 0x14d420d895c839b) (w 0x13d428584a701b6 0x2ff43b087ac8837 0xcc4170861b0542 0x129e48688dd1192))))) (q (q (q (q (w 0x27d46b5877f0a65 0xa12299c7ad0f56 0x21c04581db0fce 0x28da0edcb8b0512) (w 0x250c46a8b850a1a 0x14cc30988e9126e 0x2ed429f837103b6 0x76e0e684a51716)) (q (w 0x24c2142c2c30a69 0xdb44f9453f9a2e 0x2a924f9c1cd10cf 0x3044542824f0496) (w 0x184c3d689d313da 0x2ed62eb865e975b 0x30ac29f4bfd86da 0x27ce5fe89f28a7f))) (q (q (w 0x23225fec47f1211 0x175c1358c2b992a 0x73448688dd17fa 0x1c925fec9f308fe) (w 0x184c3d689f51a7a 0x1eb42858c3e992b 0x32542f0826b0c26 0x76c4f981cd125a)) (q (w 0x14ce2998612992b 0x13c427a8c0d1975 0x205c42a88eb11ae 0x106c6114c0d911a) (w 0x2f439e841b90be 0x32b435586a505c2 0x28045f68869118a 0x25a43d9898513ea)))) (q (q (q (w 0x13c44f687b50ed2 0x1eac3a78bcf09ea 0xec41db83b5092a 0x184c3d689d30926) (w 0x159c6178c0d1847 0x32542eb826b0a66 0x9a432784cd17fa 0x27ce0ed89f3039a)) (q (w 0x6e20b2c1650621 0x29cc3e182ab09ea 0x144444488511026 0x23540dcc943126e) (w 0x62449e85d704d6 0x27cc49782491216 0x11fc25281cd03b6 0x33ec433418984d2))) (q (q (w 0x245a0e6c36d176a 0x76e66684850312 0x222c2038adb0805 0x9ac614439f873e) (w 0x76c24289170bae 0x36d20e6c1cd0312 0x234a0c4c1cd0312 0x62a0e6c93f0dce)) (q (w 0x22c69f85430aa6 0x11fc01485e5010e 0x6240148b8b0512 0x35ba0c4c48508fe) (w 0xed447d418b802a 0x17960988a0683b7 0x123458281890316 0x119a373c65f0bc6)))))) (q (q (q (q (q (w 0x3724527486783a2 0x1434370c3b50dc2 0x242449e893511f2 0x62a445cb0508fe) (w 0x27ce2f1818b8022 0x293e0c485570d85 0x18f61b785290c79 0x2df404e8293070d)) (q (w 0x163454c8aa495b7 0x1a2c5568c1315b6 0x1eb43db8a2913a6 0xefc2868c7908a2) (w 0x24f449a88bd0c7a 0x293c442884d101e 0x222c48483090c62 0x2c14373834906de))) (q (q (w 0x6244f9847f0312 0x1b9e373836f160a 0xdac2f185e50d0d 0x62437382b904da) (w 0xd4610883c8bcb 0x1fa446946e78072 0x2c1449e88e7126a 0x36c06b47e98bca)) (q (w 0x82a06bc6a10ce2 0xbcc62f810b04ba 0x28440eb8d5d1a3a 0x82e0eb8ce88217) (w 0x11fc08581af1a89 0x12a441e410b960a 0x31fa445c039006a 0x42c44940e981d2)))) (q (q (q (w 0x42e66c83731422 0x275e5a389d71559 0x351a527c0bf0929 0x2b6e1b98d2919d6) (w 0x2ff600884b3197d 0x264c38484170fed 0xc361a6830d12b2 0xc346098b611789)) (q (w 0x57407488a709e2 0x2b6c32f85b117fa 0x254c407884d110a 0x275c48b82eb0a1a) (w 0x9443d6878713a6 0x31e43db868b0f66 0x2a146e28670861b 0x178c32f83491826))) (q (q (w 0x274c128868b061a 0x1edc4eb82a9054e 0x31e44a987ad0f66 0x42c45e850d05d6) (w 0x203c49e88e7126a 0x1fa44848885109a 0x11fc0c484cd0bca 0x263c386410b960a)) (q (w 0xc3649686631bb2 0xa8c41182850951 0x14444428d4d054a 0x274c4f687b3130a) (w 0x1eac3a784f50f5a 0xa162d8898d0c2e 0x311c5038b2f0f19 0xb1c0508349067a))))) (q (q (q (q (w 0x1a9406e895d10be 0x32a2050c885117a 0x144c56880a10cc6 0x144423f82851a42) (w 0x27b44b487b3130a 0x13c427a87ad13a6 0x26146cc86170f56 0x217a050c6170f66)) (q (w 0xa1629b82c5079a 0x1eac3a7888b0141 0x42c1868c9b0c2e 0x2f5a050c2e10312) (w 0x234c3318dd9131e 0x24b2050c1890142 0x168c61f430d8b46 0xb8428886170f5a))) (q (q (w 0x168c4694537861a 0x28608580a10a6e 0x28605085a3122d 0x28605085a31269) (w 0x24f43318dd916a1 0x62423f80a10492 0x95411c40a18216 0x4cc65f8d610342)) (q (w 0xcf46238a070256 0x17961b58caf0a6f 0x1e3632f8a8d197d 0x1bc44c783731aa5) (w 0x2b6c2f847e99212 0x14da2d1c1890b46 0x22423f818906d6 0x14de050810b0b46)))) (q (q (q (w 0x1ecc4c2848d0f19 0x17c605080890c26 0x73c68e825d0419 0x8361798d45035e) (w 0x304c27a8cf5171d 0x26144e982eb04a2 0xaa43db868b0f66 0x1eb428886c1054e)) (q (w 0x83445e425d8c26 0x2134442845104ba 0x263c47380c5101e 0x17c41a4847f0fd2) (w 0x62428885a30a6e 0x83608580a1061a 0x34a467580110f29 0x24d4378898f06e6))) (q (q (w 0x1bc44c78a7e84bb 0x62412e820d122e 0x29142f2420d8142 0x284085824904da) (w 0x286106847f0312 0x28fc0c48dd90315 0x241a085c0a10cde 0x1eb44fa847f1af6)) (q (w 0x83623f88c90c36 0x1fdc1da8ca311f9 0x173c32f836f14e6 0x83430987ad13ea) (w 0x25ec06d80c084bb 0x1a64358885f058e 0x2d1c5f683b10cfe 0x304c186c9f513a6)))))))) (q (q (q (q (q (q (w 0xc5c69a84950a6f 0x974440893911a2 0x274c4b4868b13da 0x1b9c3d687ab0f6e) (w 0x173c32f83490c26 0x11fc050810b041a 0x245453c861a841b 0x284106891b1196)) (q (w 0xa12106c0a10a66 0x1a640e483530b6e 0x18cc1998b8f0b1e 0x26144b4863701fe) (w 0xa9415189d313ea 0x1ecc3d584f109ea 0x184c17089530f5a 0x234c496893f0a22))) (q (q (w 0x21344078917126a 0x305a12ec909110a 0x83c460428588fe 0x16c42fc8ad1136a) (w 0x68407c865f0cb6 0xc94194833b021a 0x11dc098836f002e 0x3e63d7818910e6)) (q (w 0x2df4122858d1549 0x197c1a48c13070e 0x1a845d680f90baa 0x13c427a8aad1b32) (w 0x11fc12e888d1272 0x28a429f87af0612 0x1edc34587b3130a 0x222c3d689d313da)))) (q (q (q (w 0xb8430b87ab0e9e 0x1c2405e841a81f3 0xd4c5d1880b0d4a 0x25a43d989850f6a) (w 0x220455e87ab09ea 0xec44fa8bed168e 0x185c3d689d30926 0x29dc440853705c2)) (q (w 0x26144d88493157a 0x1a2c3d589690f66 0x1eb44e989ed0f6e 0x222c07c82e10c2e) (w 0xb8430b87ab0e9e 0x2f629f87af099a 0x2f446b8a7b11a1 0x28412e802f050a))) (q (q (w 0xc9205ec20d08fe 0x142207cc13106de 0x14140c08a8b0fe2 0x3e466a84510baa) (w 0x161c2c7805f0ec6 0x3fc319832b0666 0x27d43b4868b1552 0xb843d687b50f6e)) (q (w 0x246c46589150c36 0x133405e87ff10ea 0x97401781890c9e 0x14cc106847f0142) (w 0x2b0c667402f8142 0x1eb443789d313ea 0xb6c1798617009e 0x3a41ea84cb182e))))) (q (q (q (q (w 0xca419583e70342 0x11dc09880f90036 0x17d42e785d50d0e 0x9b41b5865b0cde) (w 0xae423f80a10312 0x1ea448640bd805e 0x83605080bd08fe 0x19bc2638a3f046d)) (q (w 0x153c56c810e841f 0x91630987ad13ea 0x82c54282511181 0xed41d8810f0e1e) (w 0x1a2c5a384931826 0x1edc15389d313ea 0x254c3d687b30f56 0x215440b888d0c2e))) (q (q (w 0x219c073410f91d6 0xbac45588c11422 0x1dfc087420b85da 0xf7410583491272) (w 0x173c32f837310e6 0xbc10782450312 0x1ea410680a1017a 0x28c4201410f817a)) (q (w 0x24e44988511136a 0x82c1d484928417 0x274c4c280e90996 0x16c406287ad0f66) (w 0xdcc32d865f0bee 0x43c05e893f10e6 0x28423f802f041a 0x3a4455420b8312)))) (q (q (q (w 0x21cc1b9820b0e36 0xbe050802f0312 0x105c10f85b71325 0x2433a873d12b2) (w 0x223424984f50762 0xaa41538855102e 0x1eb44e987870d82 0x114449c89310a22)) (q (w 0x246c05e88eb005e 0x1334050820d021e 0x2f44fb40098c26 0x4401e40098012) (w 0x184a017c37319d6 0x2e1431940098012 0x197a01ec94313ea 0x86c2ba40bd97e6))) (q (q (w 0x304c5a384170d32 0x1e2439d86a50926 0x1f0c3e282ab0e96 0x204c5c28a730a1a) (w 0x250c49b888910a2 0xf0c23a8b6a821f 0x124c25483a903b6 0x22fc3a582bb0aa2)) (q (w 0x1f0c3de89dd1152 0x29cc28682df05ba 0x23545ce8451021e 0x1334085836b06de) (w 0x13d43aa8715126e 0x242c4a18189007a 0xd2423f80091232 0x2d6a085c0a1017a)))))) (q (q (q (q (q (w 0x145c09f80a50442 0xfb415083150626 0x2464428881311aa 0xdcc65181da821f) (w 0xdcc5ce85e3098e 0x26f424a8493021e 0x28043e187bd0e96 0xd2408588e90662)) (q (w 0x250c49b890b017a 0x284004803d0df2 0x25fa01ec18908fe 0x197c3c485b1170a) (w 0xcac10b8aa90f8a 0x4c41b780f90652 0x250c49b8189173a 0x1cec20b899a817b))) (q (q (w 0x1d2c15587890926 0x29cc2db87c30f8a 0x250c42888130372 0x13c426689370a22) (w 0x242c0508919125e 0x3e623f803d0012 0x196c33785d50179 0x3e446a826d06d6)) (q (w 0x2401e892f0492 0x2f62004c0a108fe 0x2a1433c80d701b6 0x26846a2403d8d32) (w 0x2c4c2ec836f0d1a 0x2f62138dce8143 0x62423f89811aa6 0x1f5c6ea8d5281af)))) (q (q (q (w 0x62423f80d70bbe 0x1ec0c4863c81af 0x2f6004865f017a 0x1c34098822f1985) (w 0x142c5e58b0c81f3 0x4c27884f50e3e 0x27b45eb8011002a 0x3754085c51313a6)) (q (w 0x3e60c480a101f2 0x3e41b7810b0e19 0x184c3d687b3130a 0x16c406b81890142) (w 0x28600480bd0bbe 0x2024211813109ad 0x151419f83410d0e 0x79205ec2b906d6))) (q (q (w 0x62405e8dd10142 0x172400e40a18012 0x151432f80150026 0x12340048dd50312) (w 0xc4388830c817b 0x4400980150e3e 0x304c3d58969157a 0xb841a487b70d16)) (q (w 0x186c3d689d30926 0xdbc439847f0fae 0xdbc050818917ae 0x2860048dd1017a) (w 0xdac2a28dd50d0d 0x28412040bd8572 0x2860048189017a 0x6240508dd117dd))))) (q (q (w 0xeb447740a18012 0xc4205ec39b073e 0x19f401e86cd0246 0x30e415082c701b6) (w 0x274c60986f5168e 0x238c4678d9105c2 0xf64e989ed10fa 0x2564352870919b5)) (q (w 0x1206bc34b06a6 0x1ed406b8b370392 0x1eb44e989ed12d2 0xb8430987ab09e2) (w 0xb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(2,1471367842656051457650753472803324548507481754214804357126),(4,1148554260126589142),(5,16980213949),(6,1062978720179380399),(7,968378385838825631),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,131954415779986),(15,74959009166785204535615508),(16,342297763620593673),(20,136904634491092),(21,188186834760201105790816354310),(22,886454532439454422123831173156),(23,77076621919279674402652322),(24,106663500726279),(29,106663500726409),(30,2556458506180495481380828399839844226345789079880707850246),(31,136903896236219),(32,109414427410578),(35,8080547703229284343963),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,53881774571556),(47,15089778950057228369924),(48,15906611389),(49,139104060407995),(50,255045269985431156882185461785),(51,1085498367583641769),(52,1148557009912471767),(56,13691617436),(60,14942214005766452543494),(61,140204713058539),(62,1396148323836420118),(63,10000212053),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,2194800032385321308686015562851482927395126465505192361988),(71,96725281459813916304801824),(76,846777891928318025),(77,27985092676),(78,307032101584110996091390001156),(79,1071986469458370723),(80,1148554259119915195),(86,10404224894390134603803),(90,106663500800151),(94,312059101528480967064718352263522364251852244957839427),(96,1243008891927830546),(98,128108541468858),(103,954848893111279762),(105,1441184869865873447),(106,1333096279047479334),(107,176501305594123693934623111279548308549744996516053646437119033350),(110,2089303614319446410256819423412228),(111,1582161660512826952449269436645382),(112,10256777031044749778965),(113,1121523864993988761),(114,10256777044239291965458),(115,873798943896707223),(116,104465886863513),(119,1148518521434792083),(122,968373986047230103),(123,963857191877664914),(125,136904701452441),(127,25502392349),(129,9335119983614356635794),(130,4464440851152175808532),(134,128654538793125),(136,60755311598650549368701076),(143,15121510078609214046209153087049875460),(151,1711506411228708950),(154,873787398823288981),(162,1121499672852316308),(168,12349350046),(169,66801121355896757796634760),(172,1144051209248342203),(175,3568263526443546791099684667418792828747341842),(176,10330460438842279403528),(178,435613607577498147358500571998905897811991),(180,9187473947590642647197),(183,75263528436841001277137032),(190,11806195463340117188633),(191,1261038684069896200),(193,10330559518033947336712),(196,17114554543),(197,131955221184670),(198,10805821592),(199,10805805208),(201,195720317820963),(205,124825206662251983023669283),(213,6288071919930440816244659912687672),(214,1315075283132653602),(218,94569275629730),(221,3800470670434516787241),(229,10846928735012546469922),(230,9298239977122989301786),(233,72846340826355751168843929),(234,4868238855144231222861017658015762),(236,1148518522038804630),(240,819750800968704162),(241,1035923583082487970),(243,75262421497058350427103335),(245,572025876112670745),(246,117109331099801),(248,9298240005717270954004),(250,1148547113099509926),(256,66527702081572),(258,65289669010055928265121957),(259,1477298338944311313),(266,1035932928931324066),(273,1342104577746755623),(274,90069069184355891866329122),(276,14295179350),(279,1058450378587398298),(280,1058459173606678686),(283,77380661429852370615328892),(285,11438062316066811855016),(292,8486488679886760657016),(296,1914088669464338473),(301,631421964144838831098360520840),(303,77380144857964063808143528),(304,1135028614817333413),(307,172884213165487011647700917073015084204036),(309,140203705950383),(310,140203705983159),(313,8633932013241286017178),(318,15385080012813586153514),(319,574461911299320603914576052360),(320,77380144848956864553386152),(330,11806479191216153272361),(331,1369121227842879528),(334,97318457409704),(335,562984042241654809),(341,127254089670633742439333892),(342,107603031922717144818294820),(347,563009333962121289),(350,69952611164795738436610555564294979588),(359,855787295844139173),(363,113812272791734),(376,572025879535648830),(386,1121523864993865881),(397,1085498367852109997),(398,77078208564475834859372702),(399,139654084345919),(400,846779545558491290),(432,115463853326510728799469615),(433,11437553313642615029791),(434,122106156644342787438133278),(443,139650796044470),(444,131957302050973),(447,186343470699751238619803023478901173565092009410486313),(450,17047617623),(462,574473699433001613256558190728),(464,69521056876091378421235864),(466,118209782268057),(467,119860593524939),(471,186922681606211),(473,8744743091970220966046),(476,11953868503918762827842),(477,8117540287063394943124),(478,1148554810351902895),(479,100066833408057),(480,563009334230417468),(483,309511306245583695217347149849),(484,1477237307928551432),(488,12027664488512367419458),(490,1148520721666203814),(497,963883583378350274),(498,1035941177416278210),(499,1035945575865442498),(502,1396163717200535577),(506,112162736734356),(507,229254751510547),(510,127558852763810),(511,106663836426386),(514,11437553315291949621286),(515,72544109421002686637588616),(516,72544109439018734414512264),(526,1153058408234557609),(530,932356736383549611),(534,8892375605648972603550),(538,207264854679577),(542,3187019),(545,1715931938080702502),(551,7932928714643200041113),(560,572015983460925502),(563,127558852665510),(568,1513254010252525640),(572,114912791199944),(573,628944270603823729354176716872),(583,119861130461347),(588,842274297670394025),(590,76171182126845783622254628),(592,136901815623844),(595,5111781310318615019778340404494398),(601,113261375971486),(603,3187055),(623,140754468831445),(626,140204713124078),(627,138553297895597),(641,1148521271623344282),(649,1612349146651091011),(660,1148531167496462499),(667,2556457009602818711601194888502093127517027653341629431812),(669,954863182198333499),(674,140203504820414),(676,77077581330128137985908905),(692,1765455588378394630),(693,777459896384585245913946480690),(695,117270416679571600038821892),(723,140204444623017),(724,186933084586184),(732,117572721930475793989894150),(736,7748194937405214223364851924860934),(750,1058472919582498986),(755,131953609662523),(756,1603407919570575428),(758,1121515067961434281),(759,837759701248860306),(761,140754200436905),(766,140204444623038),(773,103366643802266),(775,28991832114),(781,25233924151),(786,207274049486973),(791,140754200363191),(802,9335137999114189865113),(812,7822248241954135670930),(824,14351864145614343290884),(825,68726389317673),(826,14499438098204019703812),(827,139104396091548),(828,14647012050793696116740),(829,9298239994720410845336),(830,14794586003383372529668),(831,14794631044877875544068),(832,8560329682882506596518),(833,27985420396),(834,1612358492768493638),(835,9408767321931125080118),(836,1080994218401947837),(837,3547457),(838,1071983718733037726),(841,118779765956988535008526340),(842,75264487744112721684521128),(843,14499483139698522718212),(844,14610163604140780027908),(845,14794640053176776130566),(846,14942204997467551956996),(847,15827576648814569930772),(848,14351918195407746891782),(849,140754200363161),(850,14610172612439680614406),(851,175925887434769),(852,28454961202),(853,15089787958356128956422),(855,3252501),(857,3186967),(859,3252503),(861,76473745564589931057610915),(863,3449113),(864,27985199154),(865,8781695141206379839646),(866,3547417),(867,3186971),(868,7158174459200237707385),(871,28253634610),(872,59380809105458),(873,3547451),(874,3252517),(875,188180185631299740482142339076),(876,3252519),(879,3449129),(880,9334894740954382245961),(881,3219755),(882,1121523866067722409),(883,14362288135),(885,3383643),(888,140204713058494),(890,3416379),(891,589329584920319404785757773849),(893,3449143),(895,3547447),(896,140754200232089),(897,13208364209366475923529),(898,3416411),(899,1153061708514123951),(900,3219787),(902,1035941175671111782),(903,1022656044101540738214270124036),(904,106663500726277),(905,63140905975311754404091080828623306756),(909,25233924121),(910,3219821),(911,106663500726289),(912,954864287280816280),(913,3252549),(914,208924122677356),(916,3252551),(918,2810185),(920,3449161),(921,3481929),(922,3514697),(923,42540184240299690940110951484863356953),(924,981891382267494490),(932,1121528812796190873),(933,3449173),(935,3383639),(937,1040445327000658083),(939,954863186761908281),(940,3800470679781103681558),(941,8154442768665032343698),(942,873800593164091450),(943,873790697559441448),(944,126039298403418813279723570),(948,3514721),(949,927837191354384408),(952,59380540809289),(953,3449189),(954,1121528811856789657),(955,2924865),(956,544996034964029478),(958,9372081013112205426814),(959,138554169589859),(962,3383659),(963,3416427),(964,3481963),(965,927851486079336520),(967,307042076882410848209233641476),(968,93701049016916508178088039),(969,13540207406371123019780),(970,1053948976305422442),(973,1711506412302450790),(974,1153061708312830135),(975,20871659570),(976,93700237423229859704143944),(977,1135013769598091388),(978,873798394140835894),(979,954869784503271508),(980,128655343722617),(983,15705358435),(984,16107577515),(988,100065961246871),(989,1603340847884378153),(991,102266259726501),(992,3800299527601094262825),(997,1441182670104338464),(998,1441184869328953369),(1004,1139541563380834523),(1005,102266125508775),(1006,1121523314298650777),(1007,348489188809682956153051139841527734673433),(1008,1765450090820255760),(1009,66524614721561),(1010,1121523315104096440),(1011,1148550411634417830),(1013,569483248557709473859642834972),(1014,99135717566478937183559705),(1015,1121514518205628585),(1016,8892402629997260054577),(1018,130305551278274),(1019,8120868932),(1020,1585451791888744480),(1022,139104127639708),(1024,1071985916615409820),(1026,101166345371796),(1027,2089281327771039405301756061679620),(1028,139103053766828),(1029,579387977797812130688010534940),(1030,117110337765523),(1032,140754468872405),(1034,1720444883825385534),(1036,76171182131349939314876620),(1038,954864287079399570),(1039,140754602614943),(1040,8121016370),(1041,2089303612203088261587729672962052),(1043,9298240005711432794180),(1045,1071986469458288813),(1047,968378385838825619),(1049,100066833662009),(1051,1157557611157856458),(1053,132507057873052),(1055,131957099831405),(1057,195720318378052),(1059,968377284984799384),(1061,846777891592773705),(1063,1144042956669296749),(1065,1085498367583789254),(1067,8892402629446632571036),(1069,8892402629444485013660),(1071,126045163706887432245919748),(1073,72542264548408887954038857),(1077,8560329686730864517286),(1079,70125667485961969869537416),(1081,1135020367473262716),(1083,8855513644349823500479),(1085,981897980142665818),(1087,1153061708111470767),(1089,140754603040975),(1091,138554573168797),(1093,22952984583),(1095,195720318345284),(1097,113261375897751),(1098,92369178271801),(1099,76170222797050573493567572),(1146,77380440014875343441166489),(1188,972895730032459922),(1189,11806488197316097802265),(1190,101166412488852),(1191,1044962120431902883),(1192,11437247068867953836070),(1193,66527030607922),(1194,12349243429),(1195,68726725189705),(1196,14462598659850004201478),(1197,1441220604195168281),(1198,2089281327771555914135819929124868),(1199,1720444884026351671),(1200,139103053717676),(1201,7969853728537095381128),(1202,7343049350197241128486661276581930),(1203,195724143591522),(1204,3383607),(1205,76171477256712379035877500),(1206,1541626551262151142884897198227460),(1207,7600896327966262542399),(1208,1071985916682657955),(1209,1135009372893577279),(1210,53881774612516),(1211,27985092628),(1212,93695551328666912121307177),(1214,986404878976213144),(1216,140203705983135),(1217,22818234453),(1218,3481959),(1219,9298230999066229555356),(1220,1396148323836420134),(1221,103365435662484),(1222,140204713058542),(1223,140204713058511),(1224,1396172513293557801),(1225,1630363545428901930),(1226,140204444623086),(1227,140204444623079),(1228,563010433741979690),(1230,1085496718316355754),(1231,1121523314097201315),(1233,860289795624386711),(1234,195720318345252),(1235,1603335349118509092),(1236,3383655),(1237,136901479940246),(1238,68726725296178),(1239,197370860912702),(1240,1612345298024849487),(1241,4464364289959383040008),(1243,9408924972109151125670),(1244,27649843256),(1245,117110606332057),(1247,3088681),(1248,195719982514212),(1249,66527366152197),(1250,13208364209366475857993),(1251,3088743),(1252,544996034964373574),(1253,3383679),(1254,207266465562683),(1255,69827109437495),(1256,136904768684201),(1257,3416405),(1258,382846105199083528),(1260,1445712109194633257),(1261,7822239234750920949799),(1262,27716763698),(1263,128651249950725),(1264,53881774571570),(1265,62266432002201985425260584),(1266,27918278712),(1267,66526158291000),(1268,20871847992),(1269,4058747620857750151209),(1270,22817710085),(1271,1153058408234655928),(1272,1121523864994226360),(1273,9408920472909583335582),(1274,3416445),(1275,207273646833789),(1276,68727597400120),(1277,1153061708514517182),(1278,22818750469),(1279,3481897),(1280,25502392379),(1281,136901949841558),(1282,196819494158374),(1283,139100973129882),(1284,140204444623083),(1285,1585451791888744473),(1286,3219739),(1287,1085495069049020623),(1288,127005875314838),(1289,210015244378174),(1290,136903694819497),(1291,1040432681274597526),(1292,3088705),(1293,3449209),(1294,1148554810352263352),(1295,1153058409979502793),(1296,3514649),(1297,92370051023005),(1298,1139539913173852323),(1299,3473529),(1300,3416421),(1301,77380144857964063674138800),(1302,18858582072),(1303,140754200232119),(1305,1139547611097522392),(1306,131400163336254),(1307,563009333626363959),(1308,2891897),(1309,1058448727910678691),(1310,70730646913600100204798038),(1311,140754603008207),(1312,3407993),(1313,196819964190790),(1315,3121493),(1316,229256563884091),(1317,7822257256847622438975),(1318,68726725369924),(1319,186922681212953),(1320,9372067505057135509588),(1321,50516343095271998143191607462529802260),(1322,136904768684215),(1323,23892639749),(1324,97318457401512),(1325,1071983718196175011),(1326,1148544912465543350),(1327,70126220762173494508462216),(1328,8523364145387386757278),(1329,59380205264969),(1330,3121273),(1331,8389599340),(1332,68726054101069),(1333,1148554810351870127),(1334,14027415752),(1335,8120868884),(1336,616563962926336436769712840850),(1337,25502392427),(1338,93695551328666912121307171),(1339,27985420395),(1342,1603340847549161545),(1344,68727597793336),(1345,71939646596769812619788482),(1346,14315015698961427202052),(1347,1148557009375559868),(1348,1080973874214969429),(1351,186922681573396),(1352,544989434941472823),(1353,562984042308763680),(1354,1540278906014588953),(1355,1044962120432017571),(1356,1441185969377484837),(1357,1053944575775555645),(1358,140754603090127),(1359,1071983718196240547),(1360,229260523446379),(1361,1153060608599883932),(1363,131403384914083),(1364,208915598762044),(1365,66527702114340),(1366,195720251088973),(1367,12348334101),(1368,124834799207891880714362903),(1369,1139547611097522360),(1370,140754200363177),(1371,104582487770191247712682005),(1372,8855491099956360364106),(1373,140754603040999),(1374,66526158192660),(1375,1148554810352271576),(1376,8117553791814090571932),(1377,22817710153),(1378,3088727),(1379,25502916733),(1380,1612349146650828835),(1381,28790399044),(1382,3449191),(1383,17047617755),(1384,13208364209366475661353),(1385,1612349146650828841),(1386,1121523864994128056),(1387,9187518998432739565704),(1388,8120868937),(1389,9408920454764957196462),(1390,140754200223897),(1391,9150544430646875717796),(1392,8560118005452541853745),(1393,8707921675158453280930),(1394,9187446923243293974664),(1395,136901949841431),(1396,139650191056955),(1397,572025879535271996),(1398,209464347910182),(1399,563016481123041336),(1400,127558852665547),(1401,23622975513),(1402,186933084487765),(1403,1612349146651091017),(1404,66526158331960),(1405,210015244632123),(1406,101167352037439),(1407,119988322814695694584037380),(1408,1071984270166532259),(1409,9334912792741924946078),(1410,140204713058535),(1411,1040435979809480854),(1412,11585127268431583174682),(1413,1040435979876753577),(1414,196819964190758),(1415,1058450378654703779),(1416,17114316911),(1417,140203505017022),(1418,954852741670437013),(1419,1053942376752324662),(1420,70729171056983362311127202),(1421,855787295844130979),(1422,145655974592827369775372087065332959723524),(1423,68727597793340),(1424,1067481766225600674),(1425,56630553681970),(1426,981897980142665815),(1427,65289410679062857581273236),(1428,1062978720179642575),(1429,1071983719337287846),(1430,819747501359702073),(1432,209473072857173),(1433,11806479191216354689072),(1434,11806479189566885912624),(1435,11437260581316170539046),(1436,139652607492183),(1437,139652608213118),(1438,119861129764954),(1439,14631485567),(1440,17047437526),(1441,119861130461268),(1442,117660227166266),(1443,22817710157),(1444,572015983460859954),(1445,28317832031714857941190544562782150670487830790150),(1446,1603340298128564265),(1447,1148549310846885972),(1449,1153058409308414153),(1450,1144016572148334655),(1451,1153058408234410137),(1452,1071984270166810819),(1454,8560329699376322068646),(1455,11437553315291949621270),(1457,1643055931045791344029967633661956),(1458,995415378645057725),(1459,77380144857966262831407275),(1460,968378385838825625),(1462,1441185969646010397),(1463,1153058409375523029),(1464,1148550411768520887),(1465,28253528137),(1466,1085496718383702214),(1467,116560581918872),(1468,12101424440460393652249),(1469,463924641648795689),(1471,68725181587515),(1472,1153058409308299417),(1473,128657222557782),(1474,1135043461243666541),(1475,981901827359596693),(1476,1333096278779002897),(1477,140203236245679),(1478,1121527164602491046),(1479,3791242392715865111832347824879312316426928132),(1480,1085498367583903945),(1481,1477227411921223688),(1482,1085496717511090332),(1483,96724986320915936273833992),(1484,8486470648993630453907),(1485,139104932995291),(1486,1117005968963780728),(1487,927837192025522216),(1488,1153058408100200601),(1490,114912791191752),(1491,119860459299015),(1492,14351972229807048187922),(1493,1603350193733214249),(1495,534854781365651207139991150728),(1496,1148519072331587747),(1497,130857723322443),(1498,140203907334319),(1499,17047404757),(1500,2080981),(1501,3121463),(1502,9482775010346799063275),(1503,12961514543364230834529014915990077444),(1504,11476992165),(1505,103366442459305),(1506,1441185968840581145),(1507,11806488233050225582105),(1508,1121528813870317752),(1510,200569863221943472370722406404),(1511,22951944199),(1512,117661368910023),(1513,9482775010346799063271),(1514,1085496718383702182),(1515,927841590474686518),(1517,140754468823260),(1518,140754468823259),(1519,860289794953273506),(1520,140203236384958),(1521,131953878605945),(1522,136901949841574),(1523,8744810636617775857818),(1524,995398884292640925),(1525,1153060609002799291),(1526,25502392365),(1528,1724175665335251888982071854546948),(1530,1139531665695416468),(1531,1139543212849717450),(1532,7969822187946138304648),(1533,1441211808303480877),(1535,65289927187889774153334920),(1536,16711622793),(1537,1148536114761744543),(1538,229255490068565),(1539,1085496718316462281),(1540,229256563695666),(1541,855786743873380473),(1543,208915598770235),(1544,186922681475101),(1545,12545227168736659046429),(1546,3456780219553411529659257856720847195212922884),(1548,8120975410),(1549,8389599292),(1550,12684599417),(1551,11437526295343654166566),(1552,66526292525078),(1553,30908242610068742387592747680474505262),(1554,1711506409080184886),(1555,616566079247609626062098907298),(1556,9298122885736667488342),(1557,7822239211112628912187),(1558,1121523315305283753),(1559,9298194943330705416294),(1560,1144045709810909342),(1561,130305819607204),(1562,1612349146651181135),(1563,13691756731),(1564,22817710147),(1565,112162736898212),(1566,1441255788768591897),(1568,139100771614868),(1569,954870333856481429),(1570,8486331036854419472534),(1571,139100973129898),(1572,1153058407294886057),(1573,1153058409979240617),(1574,837769594638147638),(1575,837769594772381754),(1576,1765455589385273416),(1577,25502392397),(1578,195721459228708),(1579,97025078732667713086775346),(1580,66527030706212),(1581,1071985918628978861),(1582,963862687354896441),(1584,196819494387719),(1585,193134968324319696343904960528),(1586,10921215616363648040968),(1587,1720444883556614191),(1588,210015244574767),(1589,25569173577),(1590,11437526295343385591830),(1591,140200350539951),(1592,136903493492905),(1593,1153060609002922204),(1594,117570913870297109673148422),(1595,572017632728244265),(1596,25233924137),(1597,94569275646117),(1598,103366375276697),(1600,1369127825113989160),(1601,193521361985568),(1602,1441211807900737568),(1603,8120868941),(1604,1720571878760570927),(1605,9408961005304552087735),(1606,206724830511158),(1607,1139541563380416668),(1608,1135028614817333420),(1609,68727597391928),(1611,139654083371063),(1612,828716213210783805),(1614,140754468315284),(1615,959367886505484441),(1616,959367887042306196),(1618,5030535289217898337519173152735272),(1619,140754468872412),(1621,1144030867007455301),(1623,1080995317913796767),(1624,14020399296612423319677),(1625,1711498716056469629),(1626,77077064627628292944658578),(1627,65893504672012992762839186),(1628,136901815509155),(1629,20106804756345199368739488912499589124),(1630,1148554810352115913),(1632,100065759666233),(1633,126458535362662),(1634,1148549312122437783),(1635,9335137989766059327641),(1636,103366442328217),(1637,1148519072331587750),(1640,104465886994601),(1641,10256777044239291965461),(1642,963883581633183830),(1643,8523364145386782736542),(1644,127006345191593),(1646,1148544913002389663),(1647,1076489519061254295),(1648,139652406460542),(1649,1144027566728003710),(1650,1071983719337189542),(1651,9408915964910835785879),(1654,140204713058517),(1655,860287595661549730),(1656,140754468872365),(1657,13208350698567593484326),(1658,1612347497383321641),(1659,1144019320927740062),(1660,102815747006615),(1662,1139541013624463509),(1665,1531363525510807620),(1666,8080601750273908785302),(1667,93699647181460495489728571),(1669,16107880575),(1670,17047617750),(1671,126458199531622),(1673,139654889914492),(1674,136901815509156),(1678,103366375317668),(1679,117660227461178),(1680,1612349146919657510),(1681,139652339548218),(1683,139651869827258),(1684,1148531167496429731),(1685,990912328102305951),(1686,138552223965370),(1687,927846539149631651),(1689,1693493109143355513),(1691,14094393464882962882622),(1692,206720401080441),(1693,14130777976444977340457),(1694,138554573144173),(1696,131957301846222),(1700,106663500767381),(1701,117661972291668),(1704,120409543688351),(1706,9372081033455855141047),(1707,100616321048724),(1709,140754602680495),(1710,100616656683156),(1711,14832402589),(1713,113262516879511),(1714,990912328102043799),(1715,208923316928637),(1716,1080992568865448047),(1717,208922914275453),(1718,70730646904592900950057044),(1720,1135009369202589759),(1722,139652339761236),(1723,139104060408012),(1724,186929594695765),(1726,9335124487766491758811),(1727,229254751543351),(1729,1116992771199557683),(1730,139654621479032),(1731,12617809941),(1732,1711507508860797053),(1733,8518926492368753240630674185043972),(1734,9187433415193459392658),(1735,4259929638372363518329334689455885696635027460),(1737,117659019501608),(1738,116558635663509),(1739,136904768675993),(1740,1612347497383387183),(1741,1603350193397997645),(1742,14430150777),(1743,27985420365),(1744,25301065757),(1745,1058458075168858268),(1746,9445872508950864683165),(1747,1612358492499599401),(1748,7707630123939349222935918616297476),(1749,2883601),(1750,136902687924377),(1751,66527769042981),(1752,175926021652497),(1753,1477298332434505745),(1755,1121509569195262110),(1756,1878187973939273813),(1757,1711494314721255526),(1758,229260523446357),(1759,140754200109225),(1760,151734819397650),(1763,752167665607172152),(1766,1135039063399309524),(1772,140754602647711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3243fe87d91af9 0xf8c1fc83fb0226 0x25440db854b0a86 0x185c3d589691a0e) (w 0x232446e82a105c2 0xdd40b889a308fe 0x42e3ec8d2a81f3 0x32ec06e852d0179)) (q (w 0x71c06d882309e2 0x254416381ab0392 0x18743d687ab12d2 0x3e406283e7120a) (w 0x237446482e10542 0x11fc3fd88711072 0x574245834900f6 0x2841ba810b081e))) (q (q (w 0x2f6004865f0312 0xffc3268cfd0569 0x2c44c848d0fb2 0x7540de88bc81bb) (w 0x36c2a583e30aae 0xa844a882c7036e 0x1eac4b4807b11ce 0x37207cc2e10c2e)) (q (w 0x150c37b81b7166e 0x185c3d5896901f2 0xd2403d88d305c2 0xdd408584230916) (w 0x2f432f81890142 0x64466140dd8012 0xdd40ae84cd007a 0x36c447380050312)))) (q (q (q (w 0x5741a4856705c2 0x1eac3a789690dce 0x184c3d687b70d16 0x2403d818906ea) (w 0x1ec46984cd0142 0x197c05e80dd0012 0x14bc1e78cba807b 0x23744648905169e)) (q (w 0x16c43fd88711072 0x184c3d989850bb2 0xa9460a40bd88fe 0x144c58680d712ba) (w 0x1eb443488e309e2 0x25a43d989850f6a 0x35e30987ab09ea 0xd2c6d880051259))) (q (q (w 0x13d43db868b05c2 0x1eb44e989ed01ae 0x159c26688d30c26 0x28405e86e70b62) (w 0x2403d803d0bb2 0x17641b9868c800b 0x2b6c32f403d9626 0x160a05ec18900f6)) (q (w 0x11e09380470ffa 0x11c26b8a251985 0x15e42688d76808f 0x122c02380d78846) (w 0x11e0c4803d0e1a 0x3760c488931a09 0x20406b8a251ac9 0x2c340db80ef05b2))))) (q (q (q (q (w 0x11c24580dd0b62 0x184c3d98985017a 0x2f72023c009000a 0x1405e80470caa) (w 0x1ec48b40058012 0x135a002c0050012 0x20243df80478bde 0x22462d8585091a)) (q (w 0x1405ec4270bbe 0x160c480090142 0x15fc0fa81a103c1 0x153c2a885fb07c6) (w 0x14dc24940d78bb2 0x2af44e989690d16 0xb843d687ab0f6e 0x21a447588c50c36))) (q (q (w 0x309206ec7f31062 0x1eac4fa8969183e 0x4d408840ef8f5a 0x34e416d83bf03a2) (w 0x6dc06e80ef0c2e 0x35c5ba854307c6 0x5c433784a71852 0x195c1a4848b1346)) (q (w 0x62458985d90d1a 0x11fc00280a10012 0x243461588dc81df 0x3741a98c2281f3) (w 0x2e3a06ec8eb118a 0x256406d8a0d02ca 0x304c16381c9038e 0xa841a589511b62)))) (q (q (q (w 0x309444584f109ea 0x25a43a7868b13da 0x1edc4e989f50dea 0x36e30b87ad0f56) (w 0x36c1708a651849 0x208206dc0f901ba 0x36c61740dd8542 0x159c26680ef1852)) (q (w 0x11fc00280a10012 0x197c5de865a81b7 0x21cc00886c881df 0x3bc2458d2906e6) (w 0x2406d80050142 0x1f6c2a140db8312 0x109c4ce8c5b106e 0x12346af804681f3))) (q (q (w 0x2242c28b950f7e 0x195c33784270bbe 0x62400280db0bbe 0x7a002c0a10012) (w 0x1ff40ad80b90192 0x108c00587d91afa 0x176447489190216 0x2c4c5ce817502e2)) (q (w 0x329200fc03d11aa 0x125416d82dd0172 0xf8c454874b12a2 0x15041f687c3036e) (w 0x35c37c8a010a86 0x7c4a1866f0ec2 0x5dc0b888d50542 0x242c0c48b9d007a)))))) (q (q (q (q (q (w 0x176432b88e91232 0x924589848b0692 0x24050847f000a 0xecc05e85ae803f) (w 0x109c5948c5b01f2 0x176432b801f0112 0x2405080050492 0x16242818908fe)) (q (w 0x191c32586891a55 0x2c140c4818a8013 0x140148661147e 0xd0c35d401f88fe) (w 0x123404080091012 0x198432d8b050916 0x1401484e50bb2 0x27ca004c01f08fe))) (q (q (w 0x62432d865f0cca 0x7e002847f0052 0x135c5608147175d 0x1f0c6b5893e808f) (w 0x2e448484950e96 0x11c2738c910562 0x187c310805305aa 0x7743a98467171a)) (q (w 0x122c246868d010a 0x195433280090052 0xfc0c4801f06ea 0x1b0a023c47f000a) (w 0x62432a80470aa6 0x7c002847f0052 0x28fc18e818a803f 0x1423f80290312)))) (q (q (q (w 0x11c242801e808f 0x18844b1881c803f 0x152c2a083ff0c3e 0x123453883e300a6) (w 0x11fc014865f0916 0x11e002801f0112 0x732050cab9127d 0xcc449f40bd9a7a)) (q (w 0x188415880b903e2 0x36e6af8d8c81af 0x324406b854707fe 0x46c20784d709ce) (w 0x239c01480bd0142 0xb4205ec5b1007e 0x2f40ee8a970c42 0x122c246808107c6))) (q (q (w 0x11fc01480470caa 0x14332801f0112 0x3ec33d40478012 0xfc32f8373017b) (w 0x11c332801f0012 0x35e002847f0052 0x199401480bd008d 0x11fc002803f0012)) (q (w 0x2f40ee8be4817b 0x154c06b865507fa 0x1423f8029008e 0x2f62aa8ab4808f) (w 0x35ac3e187730559 0x324406d81a5127e 0x2842078d2b09ce 0x16c401f8909091a))))) (q (q (q (q (w 0x2469e801f0cb6 0xa402386570b9e 0x19ea050c47f000a 0xdcc05085cf1702) (w 0xa4023865b0cae 0x7c004847f007e 0xa200fc485000a 0x11e23f803f14ba)) (q (w 0x309c02981170e41 0x15042aa861f0c42 0xdd41f1817103ea 0x122c0c480471346) (w 0x176432b803f1626 0x11fc0028029003e 0x2ca41d98818808f 0x2c4c01e8373084e))) (q (q (w 0x37343ed857e8143 0x9946c640d789ce 0x6742bf85af00d6 0x3544211848d0342) (w 0x154c2a180d71a56 0x2841ba848b008e 0x2c4c2ec8009132e 0xfc0c48029003e)) (q (w 0x16242847f000a 0x5400880130f29 0x7e1b5865a8013 0x11e2c785910d31) (w 0xf658983710079 0x278a050c5e104d5 0x180a06bc8930966 0x22a207cc59d1056)))) (q (q (q (w 0x19540bc410b85be 0x48e23f8158821f 0x30ec066826300e1 0x2e6c4a041278562) (w 0x4fe0148b3a826b 0x1d941f980210a11 0x863a689d30e66 0xc0c2618c9f0231)) (q (w 0x50c4b64147819a 0xd345e2415d814e 0x75c43541658526 0x73c10841899616) (w 0x113427141ab835e 0x184c4e38a048373 0x7565578496839b 0x1b920edc96302a1))) (q (q (w 0x76c08c41e58aaa 0x18b40ff820905a2 0xbf406584c303da 0x76e03084de8233) (w 0x14a0f8c5190d81 0xffc157420987f6 0x2f0c038420b890e 0x83e27688cc841b)) (q (w 0x2cda108c55b13a1 0xd5c466421b95d2 0x9061da88fc8443 0x91649385891241) (w 0x235a124c84f128d 0x2ba4627425d962e 0xed41e0426596aa 0x234446388d704ba))))))) (q (q (q (q (q (q (w 0xa8436842859192 0x32ac49d88ed0492 0xc8c0ba8c30855b 0x313446b42bb864e) (w 0x2a5439683ee861b 0x243448d8241008a 0x23f445588c111ae 0xa1618682848623)) (q (w 0x280218bcbbb1551 0x32ac4768d03148e 0xc4618884f3067f 0x2dd414284f30559) (w 0x237a142c3110786 0x246c44f891d03d6 0x28cc5e482db050a 0x4ba142c54d0992))) (q (q (w 0x13cc48088f118d6 0xc0c559877d025f 0x20cc0f54285850a 0xab648d891d11be) (w 0x256c1508c090e29 0x13cc4a388d911da 0x227a156c897055a 0x3ec15688ad09e6)) (q (w 0x2e6c5a04285850a 0xc82142c285055b 0x192433b8d5f029a 0xc463338beb067a) (w 0xa16142803f1681 0x243c3ab81eb11b9 0x12141424321913a 0x251c27689268683)))) (q (q (q (w 0x210463a88b886eb 0x13b427b84f9150a 0x36ac1c68437190a 0x27b407f86330a12) (w 0x1d2c4fa87690d16 0x1f443e787d30faa 0x36a4149838c8737 0x2b2c3e3871917da)) (q (w 0x2b5c47983b508de 0x200c420818708d6 0x9c4133439f90f2 0x18cc5f6838d0b26) (w 0x1d943b689f50d16 0x21e445c839f0a12 0x284c32988411006 0xd5c0c3839b09da))) (q (q (w 0xe7e27689028737 0x20cc107804f0736 0x22821cdc54d1b2e 0x365c1cd83a989da) (w 0xed44ea439b8a9a 0x32ac2358ad6875b 0x1d2c3b484930a12 0xece48787c30f8e)) (q (w 0x171c2bf823519c1 0x18cc47685870492 0x22b40c383b31402 0x13c1a083750736) (w 0xd062a682851b2e 0x5945cb817f16c5 0x1b143458b790306 0x1d343a889ff0e66))))) (q (q (q (q (w 0x23fc65580450926 0x216444888c311da 0xe6e13284ed1036 0x23844798b731b15) (w 0x24a4420880310f2 0xe7c487439b8736 0xea4456439b8736 0x2e6c2a68d970736)) (q (w 0x12e455982db0622 0xa1614283411466 0x2be40280af0cb1 0xe6e5ac8af11505) (w 0x22b44768833078d 0x99446c8947123a 0x287425a8bb68783 0x21ac16843c79792))) (q (q (w 0x12ac5ba43cf83ba 0x13b412243dd8a9a 0x149a1f9c24907cf 0xed428680b912aa) (w 0x240c4798921151e 0x294465584928807 0x1dcc3a5840309da 0xfcc1ba86330f86)) (q (w 0x2d0425284b907ba 0x2acc50e8bc9007e 0x25f446c43dd878e 0x13cc45688ed07da) (w 0xfce50e83c707ba 0x7ac16f897d1195 0xf7448e88df113e 0xf1c5598a1d1a26)))) (q (q (q (w 0x27d437c83f28807 0x100c27988ed1402 0x2acc50e8d1307ba 0x3ec097833e87e7) (w 0x2acc68983c707e6 0x2b82097ca1d07ba 0x1a2c45a838b03ae 0x7ac0c387c905d2)) (q (w 0x227450083510662 0x243c48688dd0642 0x20140ee85428643 0x2a3c57d80b90b62) (w 0x231a19fca5f1166 0xe2c147833f1586 0xc840c38bc712b6 0x2f246cb84b900a2))) (q (q (w 0xcc41a88a1d07ba 0x1ef44e587c30e96 0x153450087c90d16 0x1a4a190cab3078e) (w 0x1214097433f865e 0x61c1d98a00825f 0x23821d9c8ad11da 0xecc27688a10642)) (q (w 0xdd46cb84b900a2 0xf1c1ee812f1682 0x15345e48a1d1566 0x13b40f588e0825f) (w 0x4bc18182db0752 0x18c4327834108fe 0xc86097830105ee 0x2c6c194833b026d)))))) (q (q (q (q (q (w 0xa721bac1a106fa 0xf021d4c47900de 0xece46c88ed0542 0xbdc4cb8bb90681) (w 0x18c41e0c12f0602 0x236400288cc878f 0x10621eec4f309d2 0x29c60443f388aa)) (q (w 0x10e433f86b10182 0x18cc249824f0286 0x100e4fa89d30c6e 0x105e43c80051121) (w 0x106e20985b50ae1 0x2b945b4817102a1 0x32c5ff44678606 0x11de25a8303028e))) (q (q (w 0x129e09782f70509 0x97e51583a904bd 0xd041d4c301025d 0x335424287388683) (w 0x4c00884f309da 0x8b464744c7802a 0x12e443744df80d6 0xc74569870c89cf)) (q (w 0x1d1c4d484ed19c6 0x2f5c12f85b10926 0x1e9c1da83e91b6e 0x540098011173e) (w 0x1425380288a0b 0x4c00885050e72 0xc82282c5f3002a 0x13b439c802902b2)))) (q (q (q (w 0x199c332887319c6 0x4c00a80110a0a 0x21ec2768ce28643 0x1416190854d0052) (w 0xf2c0dd83110eb9 0x2f5c3d1806919aa 0x142c2ad8b9f1b6e 0x44190854d0e1a)) (q (w 0x145e28280150026 0x1dc42c48a090011 0x153438685050a2e 0x4c00887a70642) (w 0x7a41bf4321802a 0x33546db8bd70076 0x4c00a832108fa 0xc7618e870d0022))) (q (q (w 0x5418e85a70ebd 0x338a18ec0110026 0x11f466a831d09e6 0xec273431d8642) (w 0x4c00a80110082 0xee18e878b0ab2 0x13cc67180051649 0x11f401d431d99aa)) (q (w 0x54008801d063a 0x1d2c6dc403b8026 0x2218ec7670eca 0x10425981f50a1a) (w 0xc8600980150022 0x19321bfc0d70f49 0x306c5ce44e78ffa 0x10cc31945058076))))) (q (q (q (q (w 0xc94542811b099e 0x14141958333066a 0x1c4401884fb0d42 0x4c00a80110e3e) (w 0x1c144fa800510f6 0x131c67186130f5a 0x2c62219c03b173a 0x9cc09b806b0676)) (q (w 0x10ca282c0130022 0xd24343835306aa 0x25ba219c4c719c6 0x7a421980d781ae) (w 0x4dc0a680628867 0x442828a070206 0x35c081c0150026 0x4c00884330f46))) (q (q (w 0x338c00281e9002a 0x35a219c349098e 0x1408140d783d2 0x131c67180d70692) (w 0x2e74219822881af 0x115426741038076 0xd4c1aa811b0d42 0x1a1c21c8325150a)) (q (w 0x18cc249832b0666 0x1e9c31b80ff1962 0x274c4fa87050206 0x35c43986130f5a) (w 0x1c7c38880310692 0x2e7400a80130022 0x338c002887b0076 0x15b436040d7898e)))) (q (q (q (w 0xe5422a885f0832 0x1a64363843d156e 0x1a1c1278439150a 0x32c450086330c6e) (w 0x1c1424a849301fe 0x184c3d689d313ea 0x4438f87110062 0xec5ce80150026)) (q (w 0x131c671800510f6 0x1c7c388809c8207 0x10ce1708abd0286 0x256442f81c30589) (w 0x59c3658a0d0cf2 0x10c42678ab7014a 0x274c2498705075e 0x262c0c3876a814b))) (q (q (w 0x35c123838d0387 0x13ac05243af8656 0x1c7c38880310866 0x35c00a80130022) (w 0x1eb43d589690206 0xb8455e81430c2e 0x1443d803b173a 0x2e41d784c719c6)) (q (w 0x185c3db868b157a 0xc2401d8b9d05c2 0xe2419e81c2814b 0x40c3d180d7014a) (w 0x2e400980150022 0x185c3db868b157a 0x29601d8b9d05c2 0xe5c38684eb12b9)))))))) (q (q (q (q (q (q (q (w 0x5ac05186c10642 0x1d7403e82a1166e 0x274c4b48493014a 0x2af430b87ad0f56) (w 0x35c38f871105c2 0x1443d803b173a 0x5400884c719c6 0x4c008837f0026)) (q (w 0x338a052c1e9002a 0x2943d384c719da 0x29600980150022 0x8a2081c49f0569) (w 0x2940c541c389d2 0x34c1388530814b 0x170a114c387052e 0x14d429781c908b6))) (q (q (w 0x1b0415286710726 0x12dc36a81ad18b2 0xa8c53a41ad8a16 0xcc43ae8687035a) (w 0x7d4386850b0452 0x2a1434b80090dde 0x164c5fd85890d32 0x1c7c38880310966)) (q (w 0x26143d681e90082 0x1a2c3d589690f66 0x4400980150f6e 0x184c2638ce31b42) (w 0xec5ce80a510e6 0x1eb44fa863301ae 0x21cc01d8b9d0c26 0xb841bf40a5814a)))) (q (q (q (w 0x540098011014a 0x2960f4803b173a 0x5400980111961 0x2e7430987ad13ea) (w 0x2a1c00e40d78076 0x4405281b50686 0x1e9a0d6c0150026 0x310456f80b9157a)) (q (w 0x2f5c4c8875d067a 0x4400a801305d6 0xec5ce80a5173e 0x62c61e8a868393) (w 0xec5ce8b9f05d6 0x1dac25982d90692 0x2944498c4505ea 0x14ac0d681c90026))) (q (q (w 0x1edc34587ab12d2 0x2e7c01d8b9d18f2 0x357c33b41ad814a 0x6940c58663194e) (w 0x28a40d68587134a 0x147c0ae863a8317 0x12546cd84930762 0x35e34380d6835b)) (q (w 0x35c15c8ac715bd 0x6940d381ad0f4e 0x274c38f87110062 0x2945cf8bab13ea) (w 0x62c43986c11452 0x4c008803b0a16 0x1e4c2e141a7802a 0xb450284590726))))) (q (q (q (q (w 0x70456882a50546 0x270406b850b05ca 0x27fc4c281a718aa 0x2945cf87110062) (w 0x21cc3608a290c9e 0xec5ce850b0316 0x289c00a80130022 0x2e72018c03b173a)) (q (w 0x2945cf803b05d6 0x186401887ac814b 0xc601d8b9d014a 0xc601884c719c5) (w 0x27d40fa8a730011 0x1c3405286190f5a 0x5400880410062 0x12cc2638ce30026))) (q (q (w 0x1e9a004c03b173a 0x1e8c33188111586 0x18643d689d30012 0xec5ce89b70f16) (w 0xc438684b3014a 0x4c00a80110082 0x4400e84c719c6 0x12c2004c013002a)) (q (w 0xe9407682030412 0x466cb84bd08ce 0x311a009cbc1055d 0x4dc04381750472) (w 0x31c066859f17ce 0x32e45e182b1024e 0x311a00ac33d0602 0x2f040668031996e)))) (q (q (q (w 0xcf415782b1101a 0x29624a89028083 0xc2063c4e9122d 0x121c4a44031867a) (w 0xc0c15880c3097a 0x20c040803a81af 0xdf4192418b810a 0x2d020d3c1370c16)) (q (w 0xc40cf866101ae 0xabc4dd803f0192 0xcf418182b10186 0x1924226864a81af) (w 0xc412a807101ae 0xac401f80c90186 0xcf418189bb055e 0x55c0cf814481af))) (q (q (w 0x9644b0807101b6 0x1924325844d0eb6 0x1ac0b44157867a 0x2f9c0588c9c82d3) (w 0x5c0b48aa300e2 0xcf4324864b089a 0x56626c81588163 0x192c0588157000a)) (q (w 0x33c0a240b1867a 0x36c0cf825502d2 0x258412a810281b7 0xcf40ac875b01b6) (w 0x36e058866101ae 0x1ac12c847f0061 0x128a081c0db00c6 0x150c1ce8b870fea)))))) (q (q (q (q (q (w 0x3504240847d08fe 0xaec1be8cf70116 0xbdc60086210c46 0x2e1a0abc32702ea) (w 0x5d40ab82b108fe 0x198419e8c47064e 0x2c406d80630cce 0x8e4141821282af)) (q (w 0x1440cf8bc10b3e 0x187c25f82af024e 0x1ec406b833d0c46 0x1ff20acc0b10cce) (w 0x6845908145019a 0xeea0d6c33d0506 0x7263fe859f019a 0x24b451e886308f5))) (q (q (w 0x188452a8b5d1282 0x11fc00a84810082 0x198406b81c908fa 0x72605880630cce) (w 0x13c02086210819 0x112c223847f002a 0x51200ac0b101ae 0x1c42d580cd046a)) (q (w 0x5640d681c9002a 0x2c4333833d02ae 0x5608180db00c6 0xdf42c2808b0855) (w 0x6c0ba806d06f2 0x311c19382bb0062 0xcf41318bc1036a 0x1062438b408063)))) (q (q (q (w 0xde419382350316 0xc415a8d8d1b2a 0x35c19e830105ee 0x36c03186670cc2) (w 0xc60588015007e 0x8d40c5803f0081 0x33c6ca8379064e 0x18c00a80310562)) (q (w 0x198406b833d01b6 0x48a00ac0b10cce 0xac2018c0b10cc2 0x138c5fa404185ee) (w 0xcf40a2806f00d6 0x2cc0188015002e 0x22c1be4031802a 0x5424180308163))) (q (q (w 0x3360c6815a8063 0x22067c3730011 0x36e1b883730a92 0x40e33a8393092d) (w 0x2e42091c0c9068d 0xbd45b441458b9e 0x237c15088ca82af 0x56e2a881e082b3)) (q (w 0x238c46783ed1145 0x6361ec88528317 0x6b62e985d10011 0x7260eb855117a9) (w 0x2d02101c43b0af9 0xff45d3420990ae 0x27a44a8421380da 0x1c426f88ed0542))))) (q (q (q (q (w 0x72446c894505c2 0x15040e88213036e 0x16642e3857d17aa 0x822114c5510cd2) (w 0x84c114806f19c2 0x15f45ea854103a2 0x15442e386690b32 0x1f6c6d28ba68413)) (q (w 0x10ec0388bd50a82 0xa6c300857f0afa 0x171c2a882090c06 0xbfc06481108427) (w 0x5c41c68187115a 0xc92088c34902ee 0x1edc34581110676 0x29b400481250c36))) (q (q (w 0xa3c300857d08ba 0x23644a282e10532 0x180c14d80710392 0x4462e385510412) (w 0x9941508c571669 0x442114c8d911da 0x84c4a382290406 0x1804301828f05c2)) (q (w 0x23642a885c7128a 0x2512088c2090392 0x161c4a282e11502 0x72446c8599128e) (w 0x18cc4a341118222 0x82617088d88407 0x22109c5790a81 0x20604080850106)))) (q (q (q (w 0x152a041c48d0916 0x23fa042c54103fe 0x98c2d7422989da 0x11045d3821284b3) (w 0x98e13181b48427 0xa5e2df835f0ca5 0x23b214cc235064d 0x24cc46c88c31322)) (q (w 0xdbc1b680088643 0xc8c0ba837c8677 0x13b44914343864e 0x1764255808486bf) (w 0xabc04c892d185a 0xc0431b89350656 0x1d2c3e18a730b4e 0x2d02042c3b50926))) (q (q (w 0xdf618087ef026a 0x2021bfc0291681 0x36521cbc489090e 0x118c2c2439d88fa) (w 0x177c44186230962 0xd0c0ba87b90012 0xe5a1d7c323064e 0xebe17b83af046a)) (q (w 0xac45e0839d064d 0x10aa1cec3af055e 0x12142bf85850882 0xc8c14683af890e) (w 0xe761ce808b0466 0x160a1ddc5db1655 0x2cda1f6c57f08ca 0x2c21fec2a10f3e))))))) (q (q (q (q (q (q (w 0x445a040b18112 0x1734004440d8052 0x156433544318b96 0x1a02219c62d0c56) (w 0x10f60eb855105e6 0x3322182c5550609 0x198432d44478606 0x113600284e28897)) (q (w 0x115606482f50561 0x1922232c29d0c09 0x22e223dc64716ca 0x22407a448b92f2) (w 0x54a07ac4090962 0x25c41cb41538192 0x123640f80088813 0x192224bc88310fe))) (q (q (w 0x14d20dcc64b0372 0x127e28a86c10332 0xa02259c5891175 0x199c03784450be6) (w 0x199c32386490016 0x5a624781688503 0x13b4107848b123d 0x99430786ff0642)) (q (w 0x25a43d0420f8f5e 0x148c02d876f076a 0x2362190c7af1ada 0x69419088ed0542) (w 0x5a425c820f1abe 0x1a40b4420f894e 0xbdc01885f3041e 0x166403086770b0e)))) (q (q (q (w 0xa042d289611012 0x199c313862905b6 0x242eb899480c3 0x199c0308ca682d3) (w 0x233439b891e80c3 0x22e445088e11206 0x243a107c92911e6 0x199c40842819496)) (q (w 0x122e3338adc8643 0xab225bc5990afd 0x1f7a263c66715ba 0x23b445688d91066) (w 0x199c27688c31266 0xed4030854d0ab6 0x13660188265098e 0x19640ce84ad1355))) (q (q (w 0xbdc51783a11732 0x199c26382ad09b2 0x1244030854d0ab6 0x27043bb894a855b) (w 0xe8404c81a50656 0x2284174820f05ee 0xed424885590cce 0x153448f855b1172)) (q (w 0xc4470892900c2 0x2b7459e40999736 0x199c15689290132 0x8a447940999736) (w 0x1842ac8b9b0132 0x2e6c27488f28133 0x1a4030855911e2 0x156c188420f8132))))) (q (q (q (q (w 0x322c074422980c2 0x111430385d502d2 0x1c1c322829d08f6 0xc0c5cd80610ab6) (w 0x5a63338cf1194e 0x247a156c34b07f9 0x1d1c27489a915ee 0xed424989e102b2)) (q (w 0x195c2d885c90f5e 0x1842a6866702d2 0x26403484911736 0x34a401744ad841e) (w 0x15f421f847a805f 0x1ebc63985990b92 0x2e6c030854d0cce 0x156c18884ac887f))) (q (q (w 0x1324517431180c2 0x1a424880610ab2 0x11ee04c86670622 0x25a40ac8af70315) (w 0x124c3a389e11352 0x10fc32b83b50b62 0x83c188822908f6 0x1534333809900d2)) (q (w 0xa0204cc49100c2 0x1941fe890100d2 0x276c28582e30542 0x22d4464889d11ba) (w 0x1842ac855b11de 0x199c40880310132 0x194408890480cb 0x264030854d0cce)))) (q (q (q (w 0x62e0b7848b00cb 0x240c2748add1201 0x19404c8b9b0cce 0x156c02980650316) (w 0x1032032c0610ab2 0xc8451784c902d2 0x1842ac854d0cce 0xe7c528406180ca)) (q (w 0x12940348a2f096a 0x2645cd866700c2 0x104c58e406180ca 0x34a41f08a9e80cb) (w 0x177c2f0800880d3 0xe5c11883ae8133 0x60c4bb86bc82d3 0x267c2558c2c8317))) (q (q (w 0xf7c2a0420f872e 0x1840028ace8453 0xa06180894c8463 0x2ad2188c187114d) (w 0xea4190c5550cd6 0x103611880050052 0x245a1eec3dd1195 0x141c2843f88fa)) (q (w 0x12d41084385881a 0x11ee25f8432881b 0xe5a245c47f0051 0x1962255c3db152e) (w 0x7945f2882f03ba 0x285c1cb44ad85ee 0x2502263c2fd01da 0x258c32f84c989da)))))) (q (q (q (q (q (w 0x45c258853902a2 0x14c31684851246 0x5463ee84bd060a 0x1f449f801511cd) (w 0x1f443e786fb1542 0x250464b82dd0ca6 0x16c46628cdf126a 0x34445e848911a6)) (q (w 0x24fc69e8a4c802b 0x239a26cc9350cc2 0xb741ba8c9707fa 0x143426c81b711a6) (w 0xacc0aa8801126a 0x296c0ce81a10416 0x3ac25780150a96 0x18ac47c83b502a2))) (q (q (w 0x122426384bd0fba 0x11f44848397090a 0x561818305117a 0x5460028923018e) (w 0xc164e984030929 0x34321fec0c71245 0x2a8a00ac01502a2 0x1c020a8c64b09c2)) (q (w 0x13a44914403898a 0x100c3308d0c895f 0x248a201c93f094a 0x19844a084ed018a) (w 0x245c56e8d9701ae 0x31600a893f0806 0x193c31884c50865 0x31206bc0c50606)))) (q (q (q (w 0x8ec37c89f51ace 0x4448b4403802a 0x14491840309d2 0x10ca008c0d71282) (w 0xbf4262815706d6 0x245c24584ae81af 0x314318801501ae 0xaf43e140d78022)) (q (w 0xd0a15ec6370a02 0x30c5e081a7010e 0xcac15882af088e 0x245c23e8909057a) (w 0xc0c245892309fa 0x142c63b85bd0b7e 0x44442884d101e 0x22f400a892d11a6))) (q (q (w 0x69e06b80c51282 0xe1c22c8185177d 0x2eac5688a050712 0x1f243b98acd0d16) (w 0x70416e86370f86 0x2f0465a42bd8a16 0xac415783438186 0x1b421782bd0656)) (q (w 0x111c1a142bd800a 0xaf461b8c3b0562 0x2214426880f0606 0x4445e8015125a) (w 0x69c00280d711a6 0x2c4458642bd818a 0xd0e1a487c3159a 0x18dc19582cf055d))))) (q (q (q (q (w 0x440e083030686 0x234c15e8349034e 0x5449680c501ae 0x18b2008cdad117a) (w 0xa0400e40c58986 0x18b408c8562803b 0x4400a84c305fa 0x4660658d5681af)) (q (w 0x5be029847702dd 0x5bc24184810039 0x7606b80110196 0x158a06bc0051245) (w 0xc7a0b7c011002a 0xfb46b441a79aaa 0x34b41958aeb1866 0xffc0d083750416))) (q (q (w 0x12241cb84870052 0x158a044c08b0112 0x68e0d1820b835e 0x8d41598123055d) (w 0x48e0d1822b033e 0xf1419a885f008d 0x2d2457582f10f9e 0x24d46b48d3708c2)) (q (w 0x24b4442884d101e 0x22409140479282 0x2a9a044c3970606 0x3ac00481690416) (w 0xe5c04483e50962 0x250427e8917090e 0x69c6aa88d3008e 0x740148923127e)))) (q (q (q (w 0x11e00a801111f2 0x5ba044c05308cd 0x23e4023893f010a 0x11e00e89090022) (w 0x23e400a8b231259 0x21600e89090022 0x2ac161827701bd 0x12a4381853509fe)) (q (w 0xf2c3aa877b09f6 0x245c04283050c1a 0x2214426880f008e 0x4447c892d01fa) (w 0xa44918909127e 0x11e6cb8015003a 0x31a042c5b115ed 0x740148923008e))) (q (q (w 0x198447a4047802a 0x132402380150022 0x5400e80291246 0x4425e80c68023) (w 0x5400e80291246 0x13a406b8d0c8023 0x12040404015894a 0xa7c44e401d8906)) (q (w 0xa7a023c90d11ba 0x24fc47388a70bce 0x35e1a5829e8157 0xea06fc1871155) (w 0x44453403b9bb2 0x48e274891a81d7 0xa340b4416f924e 0x12c20d1cd2706f6))))))))) (q (q (q (q (q (q (q (q (w 0x3da0d3c3d70976 0x5c09d40f7802e 0x82e00b81368277 0x4da00bc0170271) (w 0x2cc04040198032 0x2de05b80808167 0x202099c1330101 0x3c404040c38186)) (q (w 0x4b6096808081e3 0x15f2040c1290101 0xea425341298bb2 0x4e6288841a826f) (w 0x86a142c3a90509 0x8c0ae421b8572 0x62e05f818a82bb 0x319215ec6310939))) (q (q (w 0x2ec1d582b3100e 0x1254249817f0172 0x1f0c3a586bf0dbe 0x77400e42c3808a) (w 0xbc61f58492859f 0x237a18fc1430935 0x367c6c7434388fa 0x237c3328a1e86eb)) (q (w 0xdee27684e911da 0x154c1ed8a5501e9 0xeae25c8a15009e 0xf1622d82710d41) (w 0x23921f2c06111cd 0x238c3b885891412 0x237403088eb11b6 0x2fc34c43eb91ce)))) (q (q (q (w 0xaac5a3849501aa 0xffe174874b0dbe 0xffc3e1837b1acd 0xbdc44c88c50382) (w 0x1fcc43488310606 0xc0445888eb0a16 0xa447088dd11c6 0x2d121bdc3e507d6)) (q (w 0x239a1f2c62b0972 0xfac1bd83e50cca 0x23821bdc02911c2 0xa41bd88ed09da) (w 0xf9627688ec86f7 0xfae691847d06f5 0x5460a881db17b5 0x23841bd84e90685))) (q (q (w 0x312a0edc3eb000a 0x5dc07b43438cca 0x77416889ab01ef 0xf1c0ed437b85ee) (w 0x76e473806111d6 0x30d21f5c5bd1389 0x5cc00c44038b7a 0x5cc10540b5816a)) (q (w 0x13b449240b5816a 0x106e3e18a1b0c2e 0x22aa223c5891149 0x111a22cc8c105d2) (w 0x116622c84b305d2 0x118656e84e91229 0x92423384fd1229 0xa412284610cca))))) (q (q (q (q (w 0x11862c48d3d0922 0x32c261814717f1 0x14c2308907028f 0x2e1412e812f0eea) (w 0x34f42c482eb05ba 0x1186259845905b6 0x2cfa240cadd02dd 0x1204332824908ce)) (q (w 0x1dd402981470052 0xb745c2825d025e 0x34f423088c105d6 0x23da22cc45905b6) (w 0x162448344618b12 0x120e2c489148903 0x12262c485951015 0x7c224dc94f072d))) (q (q (w 0x10b407841f18546 0xf7e1ef83e101e6 0x24aa24ec2f7025d 0x153c25544a78b12) (w 0x13cc12444af907e 0x13a41228005098b 0x120c26fc63109b3 0x1312257c461095e)) (q (w 0x1386318883f0b9e 0x138e27684850489 0x92427085058906 0x1386318883f0b9e) (w 0xe5a28ac49d0cd1 0x185228bc4e1153e 0x1466318845913ee 0x154428c854d1709)))) (q (q (q (w 0x150c28cc83f0c62 0x77e27081df06ce 0x97a293c4e10a85 0x20fc29381d70a2a) (w 0xdcc27084af07d2 0x18c41f081df0012 0x241b485190a2e 0x77e28b83e103be)) (q (w 0x3cc12fcb07072d 0x504244437383be 0x41c21b817f0283 0x272c51083f11426) (w 0x1ecc3d587b50e66 0x12cc0228615020a 0x15342a88447170a 0x3441ef80ed05b6))) (q (q (w 0x2416c82d104d2 0x20fc318837314c2 0x145c1f083c3095e 0x114c0a0437383be) (w 0xfc40838161086e 0x1ecc3da87331442 0x12cc0228615020a 0x15342a88447170a)) (q (w 0x3441ef80ed05b6 0x2416c82d104d2 0x12bc41f863114c2 0x77c28b83e10786) (w 0x1fc41f8410586e6 0x111a0a0c04503f6 0x27fc399814102ae 0x18c45c286150f66)))))) (q (q (q (q (q (w 0xb4c16d883f0b0e 0x127407982d9036e 0xf0c27084af107e 0xb640eb84b30a7a) (w 0x145c0ef810501e6 0x41432f8248820b 0x416270863103be 0x18c400284e90489)) (q (w 0x18c426281050906 0x1202082c1050906 0x116430a4141860a 0x77e2e7898082c3) (w 0x20fc0ef84e30491 0x77e31884df0906 0x41412e89f70c35 0x40a043738c62))) (q (q (w 0x12cc0de8c6d08fa 0x1eac4b485410aa2 0xd243da87691b56 0x31bc34683e10cbe) (w 0xdcc0ef81ad0656 0xcd42758489107e 0x186c3d689f50c6e 0x914277810504ba)) (q (w 0x62c98631000a 0x11ac30285510965 0xe34284828f0526 0x12241a48001030e) (w 0x161c27584ef0cbe 0x1ed43b482e10b26 0x77c0d687b70d16 0x18dc19a8373107e)))) (q (q (q (w 0x186c3d689f5048a 0x18c4002810504ba 0x41627484828003 0x18c400282450002) (w 0x92427985048003 0x631880010283 0x18c400083c71709 0x6b62538001907e)) (q (w 0x6f626f84850905 0x19940efc4ed0491 0x91441f8a2f0527 0x35aa1b9c631037a) (w 0x12cc22c8b710586 0x92433285a70c5e 0xc746d584ed09d6 0x12f4240844705ee))) (q (q (w 0x6b44ef883f096a 0x6f412284df0906 0x1c02161c3730c62 0x120c41f84bd0526) (w 0x18c40de824509be 0x19c439987ec8527 0x124c15182a50e9a 0x21244408a85063b)) (q (w 0x16242ca83b51646 0xc7618e89e086e7 0x164c240818b06e5 0x97416f81ad13be) (w 0x12cc02286310586 0xea149c293088e 0x199401dc3bd153a 0x84423e82928587))))) (q (q (q (q (w 0xdce26f8483107e 0x12d414985a703bd 0x137c241883f06e6 0x6f631881bd048a) (w 0x14ba0efc2f51375 0x1202149c53504ee 0xa4c178837388fa 0x2bcc23684ef0912)) (q (w 0x274c0d687af0b26 0x1da43d989850f5a 0x2e1400086130f6a 0x1202178c631037a) (w 0xcd417883051b3a 0x1da424186371b56 0x1eb43da84e913ea 0x6f45c289df0c26))) (q (q (w 0xbc63188005048a 0x164c1dec0ff0911 0x26141f587ad13ea 0x31a400087af0f66) (w 0xbc412487ab1396 0x184c27c81ad0c62 0x18c412481bd170a 0xcd44fc41bd85e2)) (q (w 0x13dc27c83bc85e3 0x31a43d689f50b26 0x6b430987ab1396 0xef619a8c1a835b) (w 0x1d42848c851799 0x1edc24487690d16 0x61c30b84eb0f6a 0x6f44ef859305da)))) (q (q (q (w 0x9240028245077a 0x9142778631035a 0x18c40d68249000a 0x118425d810487bf) (w 0x9141ef8447037a 0x18c40d68249000a 0x39c1e9840a87d7 0x3a400482d308ea)) (q (w 0x1342ae81d30356 0xf5c20541ab85fe 0x13a4004848308ea 0x20fc2ae827f06da) (w 0x6f4230804d12c6 0xf7c22382ff07d6 0x6b41248005048a 0xf5c082427f8c62))) (q (q (w 0x74c01784750816 0x13441f855d04fe 0x111c17f81bd08c2 0x924002824507be) (w 0xbe1f58631035a 0x1eb403a830506e5 0x13ac30d84830912 0x6ac12e84e909de)) (q (w 0xf7c22383eb005e 0x11844ef8593107e 0x1412283bd037a 0xbe31881ad0492) (w 0x92400281c30489 0x1222082c631035a 0x164c039807500ee 0xc1408284808357))))))) (q (q (q (q (q (q (w 0x18c40b087ad13be 0xf7c1de81ab005e 0x287c26c8482805f 0x20fc33281bd08c2) (w 0x416318802f170a 0xf9a0b0c2f71b79 0x92400084910052 0x18c40178b85020a)) (q (w 0x120465e81408003 0x20fc0de84610002 0x6318802f170a 0x22ba082c1c10559) (w 0x5060ed82a10b4e 0x310a0d5c5630c5d 0x20145bb80b31446 0x6b61468d628167))) (q (q (w 0x24c4460850b13d5 0x52405a41bd91ae 0x91623f803e83a7 0x248a124c5c70afd) (w 0xed4421425d8992 0xdb6242825c84ff 0x7cc1a48ae70201 0x2e419587cd0712)) (q (w 0x31540d282b3055e 0x1dcc35f868b05ee 0x61c17487c30f92 0x24d40758d3d0c66) (w 0x7ce49f855f117a 0xf4439584ef0d55 0x14842748a050726 0x18cc3e18773159a)))) (q (q (q (w 0x704442884d07d2 0x1449181f311a6 0x22f449685b70b6a 0x24fc69e89351282) (w 0x154c2af8d690f5e 0xdce181814683e7 0x298c4848015087d 0x34f40f988f90a1a)) (q (w 0x16c427281f3926a 0x75429243939282 0xd7a0eaca2913a6 0x7ce1c981f30462) (w 0xe4e327836d1a15 0x24d42868631104d 0x2aa1dec8f9076a 0x18e21e9c8d305be))) (q (q (w 0x1c544fa86f50ad6 0xa842f3833112b6 0x29dc38a43df91a6 0x25042d884e5127e) (w 0x26b21f3c9350726 0x1e5c2c785c50a22 0x13bc3508079150a 0x2214407884d09d6)) (q (w 0xcd419980051246 0xf9c1c682710712 0x139449f88d305be 0x3ac0c385b1126a) (w 0x133a1f3c3931282 0x1a6c03286cd0242 0x18cc3de86eb09de 0xccc19a827109d6))))) (q (q (q (q (w 0x1f243458389071a 0xa9469e81870c66 0x2214407884d07ce 0x24fc46983df05be) (w 0x248c2d8893509ca 0x3ac1c98941000a 0xf7e1a4865e8243 0xe4c4a085b10242)) (q (w 0x24241368a888243 0x139449f89f10972 0xbdc1c989410b62 0x31c0f9812114aa) (w 0xe4c4a080051246 0x1d2c3e187248243 0x36e06d8cd883e7 0x221f3c47f1251))) (q (q (w 0xd9e191836906ce 0x7411a88010531 0xbdc1bd80b287d7 0xc742c9856e8167) (w 0x61c1748106863b 0x251c0b0890e86f7 0x9d414a416180c2 0x1ae434b869b01aa)) (q (w 0x39422b846f0d6a 0x5fc1f78b790146 0x1cbc0c1837b0212 0x11435e86dd0e2a) (w 0xc7206ac2e9030e 0x216465582b70a16 0x243c47f88911036 0x236409b89330316)))) (q (q (q (w 0xba448788ff008a 0x25040308947115a 0x352072c47d1186 0x39415c8cab02c2) (w 0x21644a08061128e 0x129446188911036 0x11f448788ff115a 0x586030894081cb)) (q (w 0x39426383411281 0x18da0c1c49102c2 0x1d2c18187c31932 0x60c499850b1586) (w 0x5844a388ff01ca 0x60c23b890e8307 0x2ce2072c05301ca 0x24744a081370052))) (q (q (w 0x62e27483e68307 0x3960728183123a 0x39425c81610865 0x11ec1bf418385ee) (w 0x39417b818302c2 0x60e2458b3a82c3 0x10cc01882ad03b5 0xe7214ac4b90606)) (q (w 0x29cc31b893b0656 0xc44a383ff0f86 0x216448782ad03b6 0xa5445688911036) (w 0x230c0e082dd0306 0x24cc285816111b2 0x11f40c1416181ca 0x4d41d9416182c2)))))) (q (q (q (q (q (w 0x39407d8b3b048a 0x1f94059413582c2 0x58407d813505ee 0xf1c4a3413581ca) (w 0x4d407d83ab00c2 0x2f92072c0e502c2 0x26ba09ac7210346 0x5866d385bf06b2)) (q (w 0x2ada0c1c637128d 0x1a643668679072a 0xa9c4ee41a38cfe 0xf4218ec50f052b) (w 0xcac0c1434188ae 0xdfe00680088307 0x8561d2821516d1 0x1d2c42587c30305))) (q (q (w 0x4dc4998ac30a16 0xc04487894100c2 0xc820c1c8ff01ca 0x12e41be813f026e) (w 0x294209fc0e50306 0x84409f84910316 0x1a72072c94101ca 0x18dc31983350b26)) (q (w 0x21b42a78884827f 0x21740658871151e 0x1ed44e98a210212 0x24404986190f5a) (w 0x286435341838172 0xad4195818b8c2a 0x2e240d281830423 0x60e30a87b313fe)))) (q (q (q (w 0x2224190c54d1109 0xdf20c1c18306fb 0xa720c1c18305d6 0x15fc30180f904f6) (w 0x7ec0db8bd484f7 0xdf630a87b313fe 0xbac0c180950122 0xece44280611112)) (q (w 0xf4630a89bf1711 0xecc44683c71109 0x2440c1837c8767 0x2541d9888905d6) (w 0x42442e4183910a 0x846175821086fb 0x30621d9c32b0d4d 0xbd44328db1057e))) (q (q (w 0x42442e83b3055e 0x27fc510868b03f6 0x184c3d987b50f6e 0x25404880930a1a) (w 0x15403981831016 0x15c03b805900ea 0x84617582110172 0x221403083c71119)) (q (w 0x2212108c2111112 0x315415fc88d00c2 0xf9e39783b39452 0x21b43ee82e910b9) (w 0x151c1e183e707e2 0x60c4058091012e 0x1dc02a8211034a 0x15c02c807300ea))))) (q (q (q (q (w 0x2440fb81b705b6 0x7de10881a5012a 0x198443c84ed1121 0x28a462a888d0462) (w 0x202c31481f70dba 0x15410881a50306 0x164039807500ee 0x7de19082db00ae)) (q (w 0x202c5c483b30db9 0x16403a805500e6 0x6940fb805700ee 0xf420c1c1830422) (w 0x222410881a505d6 0xe9410341838306 0x2e4080885d0eea 0xbdc4d582b301a2))) (q (q (w 0x6940db81c110ca 0x2440498b8903f6 0x1640c187eb012a 0x1d402b807700aa) (w 0x1cc436f86bf00e6 0xa0c1b341018e2e 0x2f940ce81e30116 0x17f444841f78942)) (q (w 0x21a40fb886506ae 0x36c419583310692 0x60c0f481010d4e 0x8540ce83a48203) (w 0xdac44884fd10ea 0xcc4250886903ee 0xb6c0c181e90656 0xb7443282e910ba)))) (q (q (q (w 0xd240ab8db283ef 0x1f24398868b0716 0x21e40fb86370f86 0x21b402981470052) (w 0xb7442e88650eea 0x24c08082db05d2 0x60c3f581e9012a 0x15c03b805500b2)) (q (w 0x406442807300ea 0xafa0a3c1c110c9 0xbd41be41018202 0x288415a82af0172) (w 0x18540c587b50656 0x222417580910126 0xbac5c481a50202 0x31e2049c1011112))) (q (q (w 0x40444489ff0f66 0x7ec04981468317 0x25404882eb0316 0x15402c81830fd6) (w 0x1cc03a805700ee 0x36aa02ac1011112 0x6bc00e40739472 0x28b4083407583da)) (q (w 0x13a4279841680ef 0x20604080708123 0x15404b80211585 0x861da805700b2) (w 0x222402a87ef10c1 0x84436405780e6 0xc0423e887100ae 0x1cc444805510c2)))))))) (q (q (q (q (q (q (w 0x8404888748043 0x1564af83dc8043 0x15e49180611249 0x4b4092842100e1) (w 0x24f202cc235045a 0x15f432d86610b92 0xc8c02c81250ffa 0x139a039c36f064a)) (q (w 0x262c0da4091824a 0x13a447840938172 0xc1c10283b511e6 0xbcc57140958996) (w 0xac4049809505b2 0x124c24a80b91882 0x1eb44e98323045a 0x2d0c58783970c26))) (q (q (w 0x11142248b0f072e 0x1984039809112c2 0x2c4c00287fd0cb6 0xc94092807102e6) (w 0x1ce1b78323045a 0xbdc05980af1889 0x24e1518afe8123 0x25630c8ac5179d)) (q (w 0xd401c850b0eb1 0xe40e64097806e 0x2132059c851006e 0x121442041018cca) (w 0x216404b883d09da 0x113a080c0b30202 0x61c03b412585f2 0xe8203bc033006a)))) (q (q (q (w 0x4b656e82f713de 0xd5c42682c310b1 0xb2416582a103b6 0x1bfc01b803505c6) (w 0x20f40598add104a 0x20d20a3c101012e 0x12e40d28839134e 0xbdc517812d13de)) (q (w 0x14ac4148147105a 0x1e0c0808097107a 0x2cc630877b1452 0x27bc5c98838825b) (w 0x4b420e8301106a 0x2cc08080330072 0x1e0439a8097107a 0x126a04bc50b18c2))) (q (q (w 0xf1c42640b387b6 0x40642a8097108a 0x40608080611099 0x129408086e710a1) (w 0xe41d68834825b 0x2ca01cc8390066 0x20f401c80b38aae 0xe604b8845025a)) (q (w 0x20e40808af910a1 0x4041758850828f 0x51e01c8829028e 0x60e04b84ab1089) (w 0x20d40c1854f1099 0x20f404b8845028e 0x2a0442a412d825a 0x2e415088311882))))) (q (q (q (q (w 0x124c24a82c90a3e 0x26cc4e98969034a 0xd430e87ad0f56 0x20b417280370066) (w 0x214401c8829025a 0x1da01ac8390202 0x209201cc82505da 0x3b4373407780ee)) (q (w 0x214401c810110a2 0x25c4228a110202 0x7e40d281188073 0xcc30a87b313fe) (w 0xd40808851006e 0x214401c882905d6 0x20a417580770202 0xce08088510072))) (q (q (w 0xde080809510a1 0xd401b847d1079 0x2144019882d05c2 0x2f0462040338202) (w 0xbe0178632806b 0x89201bc7410ff1 0x1b0458483190486 0x2d2c03c80a90dd2)) (q (w 0x2d7c1b0836308b6 0x1bd4150895f06ba 0x158a01cc0210066 0x1de314862b0972) (w 0x6e204acd8311d1 0x235204bc33d17d2 0x40647488bf16f6 0xb42096ca63118d)))) (q (q (q (w 0x24ba07bc2d501ee 0x406497850b0202 0x25720a3c3bf1925 0x8454241838042) (w 0x73601086968317 0x17a0f6c0210d31 0x8434e405f8042 0x7e6010867e83ef)) (q (w 0x1e6019802100f1 0x7ee01980210d55 0x81601080330d41 0x81e01980210d49) (w 0x846019802112b1 0x19e2112c0330ce1 0xcc33a42438066 0xb26019867c857f))) (q (q (w 0xb8e01980211695 0x1f82172c0211045 0xcc2b442f98042 0x84019808c8633) (w 0xcc010802a811b 0x276010809c8057 0xc8601980210b71 0x47e0198021023d)) (q (w 0xd7601080330b81 0xd8e01080331b51 0xdf601980210e25 0xaaa1d6c0330e1d) (w 0x8413342ab8066 0x843c742678066 0xf460108c628767 0x2fc21f3c0210dad)))))) (q (q (w 0x5721f7c0330042 0xcfa0aec0330042 0xcc081433f8042 0xc1601083048207) (w 0xdd6010803306e9 0xf1601080330789 0x196010803300c9 0x356010803301a9)) (w 0x68e01980210345 0x10c021027d 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704498285),(2,2089179),(4,13825851550),(5,16980213949),(6,1062978720179380399),(7,968378385838825631),(8,16712073369),(9,103366442442920),(10,1966167),(11,981886984288174235),(12,981891931754954907),(14,1745058),(15,140754602647735),(16,1824166764683296772),(20,136904634491092),(21,2804202359321729925138),(22,886454532439454422123831173156),(23,208922913775737),(24,16980582587),(25,7),(26,1139513521538924692),(27,1765604573076586528),(28,69293757928318545738027149626932740120),(29,1153061709051470011),(30,1148547113099575479),(31,136903896236219),(32,136901815623828),(35,76170148892961990068650040),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(42,14094276342698436575291),(43,139102851629146),(44,8670884048183659585691),(45,53881774571556),(47,1842014031989407748),(48,16980582641),(49,139104060407995),(50,264946674236686412472698241028),(51,1085498367583641769),(52,77077802691061419875950755),(56,13691617436),(57,9408979017502830321823),(58,14295572633),(59,77380440014875343373926568),(60,222656339492894),(61,140204713058539),(62,1396148323836420118),(63,10000212053),(64,7527145383217088184475),(65,1794210),(66,1612420065151082569),(68,9187446932590686437529),(70,32705069070835729072779648942522450199650622390276),(71,96725281459813916304801824),(72,75263528432337951405654168),(73,14647012062340782800900),(74,1116994974384062515),(75,77380587503252942859231402),(76,140203773485214),(77,27985092676),(78,37479504587904174327562244),(79,1071986469458370723),(80,140203504623791),(82,1531343734301212692),(85,9298239979326979375160),(86,10404224894390134603803),(87,7822248241954135670935),(88,139651869827254),(89,127008023060649),(90,119857237680279),(91,13020446875),(94,140754200354985),(96,1243008891927830546),(97,106663500783765),(98,1121523864859771033),(99,16107880539),(102,66497856766231382523576468),(103,1148531167496429742),(105,1441184869865873447),(106,69122391294967460974084087919421890564),(107,562982392772878361),(109,9408884439712504668329),(110,66527366176823),(111,138548666662945),(112,10256777031044749778965),(113,1121523864993988761),(114,17047691390),(115,873798943896707223),(116,104465886863513),(117,16712073240),(119,1148556460089499838),(120,968380584794800279),(122,4868352774344556582668953011290248),(123,7896035226495579611288),(124,9445818464107142906029),(125,136904701452441),(127,25502392349),(128,9150620990741029388408),(129,973123632709242406347768741892),(130,3800470664387001507881),(133,1116976278525124663),(134,128654538793125),(135,77682892826165798889537686),(136,76775940216086230847529086),(140,117110270623897),(143,225328059175747842285173432324),(144,136905305702511),(145,138552827412571),(146,968374536541331609),(147,8744716069821761413304),(148,1148547663124029642),(150,7379517343996207341622),(151,136905372786872),(153,986394983572717723),(154,345768261779940919540299452424952306974872),(155,1144051210724892884),(156,13355929156956256428111),(157,981886984288190619),(160,77078208564451094236127272),(162,1148550411634532553),(163,819747499547762747),(168,140754468823253),(169,8154433759264740941960),(171,118210252169369),(172,963872587053187123),(173,72846377854951337586122914),(174,22972025817643301749407765),(175,3568263526443546791099684667418792828747341842),(176,69825900961833),(178,1441184319506030617),(180,1071985918360535198),(183,138553096585340),(190,11806195463340117188633),(191,1261038684069896200),(193,255039224581488759049782706180),(196,1044962119492493481),(197,1747438439814627332),(198,1085498367583838409),(199,10805805208),(201,195720317820963),(205,124825206662251983023669283),(209,470965917328664869985360923217196447055876),(211,968387732828266646),(213,77380440014875342367285416),(214,131405465510039),(218,94569275629730),(220,9445872496306011209884),(221,3800470670434516787241),(222,76170812957743043880796219),(225,14295179355),(228,1085496718316200105),(229,10846928735012546469922),(230,1769956437951479812),(233,119857170538645),(234,1878102206260617284),(236,1148518522038804630),(237,16711630906),(239,117110606323865),(240,819750800968704162),(241,1035923583082487970),(242,136904701305001),(243,75262421497058350427103335),(245,572025876112670745),(246,1783467236833591300),(248,229255355490339),(249,187483645935724),(250,1148547113099509926),(251,1823999633479925764),(252,1805985234970443780),(253,224855362748446),(256,66527702081572),(257,1711507513289982060),(258,213860246470686),(259,217708537167902),(260,1144014369366941753),(261,981874339568910491),(262,918837690426007708),(263,1121523315238174889),(264,215509513912350),(265,8744815164409612288203),(266,69521167556555820678529177),(269,11438125272444625674278),(272,981884782848458815),(273,1342104577746755623),(274,1751936541212688388),(276,1071984270166909123),(279,1058450378587398298),(280,16980582619),(283,77380661429852370615328892),(285,11438062316066811855016),(288,1135017065582338117),(289,1787965338231652356),(290,16711901371),(292,1085497268340842666),(296,1914088669464338473),(300,1135039063399170213),(301,631421964144838831098360520840),(302,17047617754),(303,1040449724174753942),(304,1135028614817333413),(305,130303403532450),(306,139650460467263),(307,2576175528250441128726317242875908),(309,140203705950383),(310,140203705983159),(313,8633932013241286017178),(317,77380144857966264643813544),(318,15385080012813586153514),(319,1603340848153141321),(320,136900540391572),(322,9372067518258322505910),(329,1612345298024710191),(330,227055728287779),(331,1720444883556589615),(332,1058449279075770522),(334,97318457409704),(335,562984042241654809),(341,15533946492997283012612),(342,441385202833874982),(347,563009333962121289),(349,9372022453122037629098),(350,8855491124145615765540),(351,1769950939722170372),(353,140204444623035),(356,1805979736741134340),(359,127007888695463),(363,113812272791734),(369,421968579764885573702909716409178833223698),(370,255041944849009797557095907332),(376,68727597367325),(380,215509044289582),(386,1878069769794682884),(390,1135009372893061174),(392,16107372577),(395,170982447603772),(396,215509715378222),(397,1085498367852109997),(398,27716444195),(399,1531270607114051613),(400,1751970081485447198),(413,140201558532283),(415,1769956439092584452),(416,1468220762355195970),(417,1148554810351870121),(430,115457101723629448165965854),(431,16107913343),(432,115463853326510728799469615),(433,114852638899376231773732868),(434,122106156644342787438133278),(435,927844889882189994),(438,17047617751),(441,136903493099656),(442,567654465922341199449848743887566182514692),(443,139650796044470),(444,131957302050973),(445,1261030437330010120),(446,940872817863699114383624208388),(447,8707921675710759395486),(450,136905305579689),(457,1966207),(459,1761442),(461,8781695141207252492488),(462,75264303209102596143120536),(463,119860995547220),(464,69521056876091378421235864),(466,118209782268057),(467,119860593524939),(468,136905372786857),(469,9187559539625948684440),(470,124835942883488859645296644),(471,1071985918360535210),(473,37480722275684917994291204),(476,11953868503918762827842),(477,1058472920455176358),(478,1080992566852165717),(479,100066833408057),(480,138555177181415),(482,213862461087774),(483,136905372786813),(484,1477237307928551432),(487,1044962119492493475),(488,23576045938027306682605586),(489,9298239979326979375129),(490,1148520721666203814),(494,14362787894),(495,17114710079),(497,963883583378350274),(498,139650459721786),(499,22971214066320769101824004),(501,8781708642108717629594),(502,129758144356522),(503,25692219515670119061798916),(505,1486246156249423938),(506,112162736734356),(507,229254751510547),(510,16107913430),(513,1612358492500017231),(514,11437553315291949621286),(515,72544109421002686637588616),(516,1071985918360404155),(518,1121528812796551337),(525,1716007812100775992),(530,932356736383549611),(534,8892375605648972603550),(536,132507192090782),(538,207264854679577),(542,132506654793897),(545,1715931938080702502),(549,140204713124030),(550,1148539415243096220),(554,103366375219353),(556,1135035760232996921),(562,596759038729728515202618851496),(563,1121514516997415048),(568,1513254010252525640),(572,114912791199944),(573,9372081033454043078840),(577,1053959968938369110),(581,16711991515),(582,1153061706165313710),(583,119861130461347),(587,140754603040951),(588,842274297670394025),(591,1878197864107655203),(592,136901815623844),(598,75264155635163200807690392),(603,1139543212849717418),(626,140204713124078),(641,1148521271623344282),(649,1612349146651091011),(660,1148531167496462499),(669,954863182198333499),(674,140203504820414),(723,140204444623017),(724,186933084586184),(750,1058472919582498986),(756,1603407919570575428),(758,1121515067961434281),(761,140754200436905),(773,103366643802266),(775,28991832114),(781,25233924151),(786,207274049486973),(791,140754200363191),(802,9335137999114189865113),(825,68726389317673),(827,139104396091548),(833,27985420396),(834,1612358492768493638),(837,3547457),(842,75264487744112721684521128),(847,15827576648814569930772),(849,140754200363161),(852,28454961202),(855,3252501),(857,3186967),(859,3252503),(863,3449113),(864,27985199154),(866,3547417),(867,3186971),(871,28253634610),(873,3547451),(876,3252519),(880,9334894740954382245961),(881,3219755),(885,3383643),(888,140204713058494),(890,3416379),(893,3449143),(895,3547447),(898,3416411),(900,3219787),(909,25233924121),(910,3219821),(912,954864287280816280),(913,3252549),(916,3252551),(920,3449161),(921,3481929),(932,1121528812796190873),(933,3449173),(935,3383639),(937,1040445327000658083),(939,954863186761908281),(948,3514721),(952,59380540809289),(953,3449189),(954,1121528811856789657),(956,544996034964029478),(959,138554169589859),(962,3383659),(963,3416427),(964,3481963),(968,93701049016916508178088039),(973,1711506412302450790),(974,1153061708312830135),(980,128655343722617),(983,15705358435),(989,1603340847884378153),(991,102266259726501),(992,3800299527601094262825),(997,1441182670104338464),(1005,102266125508775),(1009,66524614721561),(1010,1121523315104096440),(1011,1148550411634417830),(1015,1121514518205628585),(1019,8120868932),(1020,1585451791888744480),(1022,139104127639708),(1032,140754468872405),(1034,1720444883825385534),(1049,100066833662009),(1053,132507057873052),(1059,968377284984799384),(1069,8892402629444485013660),(1079,70125667485961969869537416),(1083,8855513644349823500479),(1089,140754603040975),(1091,138554573168797),(1095,195720318345284),(1098,92369178271801),(1189,11806488197316097802265),(1193,66527030607922),(1195,68726725189705),(1197,1441220604195168281),(1202,7343049350197241128486661276581930),(1203,195724143591522),(1204,3383607),(1205,76171477256712379035877500),(1208,1071985916682657955),(1209,1135009372893577279),(1210,53881774612516),(1211,27985092628),(1212,93695551328666912121307177),(1216,140203705983135),(1217,22818234453),(1218,3481959),(1219,9298230999066229555356),(1220,1396148323836420134),(1221,103365435662484),(1222,140204713058542),(1223,140204713058511),(1224,1396172513293557801),(1225,1630363545428901930),(1226,140204444623086),(1227,140204444623079),(1228,563010433741979690),(1230,1085496718316355754),(1233,860289795624386711),(1234,195720318345252),(1236,3383655),(1237,136901479940246),(1240,1612345298024849487),(1244,27649843256),(1245,117110606332057),(1249,66527366152197),(1252,544996034964373574),(1253,3383679),(1254,207266465562683),(1255,69827109437495),(1257,3416405),(1260,1445712109194633257),(1262,27716763698),(1264,53881774571570),(1266,27918278712),(1267,66526158291000),(1270,22817710085),(1272,1121523864994226360),(1274,3416445),(1276,68727597400120),(1277,1153061708514517182),(1278,22818750469),(1279,3481897),(1280,25502392379),(1281,136901949841558),(1282,196819494158374),(1283,139100973129882),(1284,140204444623083),(1285,1585451791888744473),(1287,1085495069049020623),(1288,127005875314838),(1289,210015244378174),(1290,136903694819497),(1293,3449209),(1295,1153058409979502793),(1296,3514649),(1300,3416421),(1303,140754200232119),(1306,131400163336254),(1307,563009333626363959),(1309,1058448727910678691),(1311,140754603008207),(1312,3407993),(1313,196819964190790),(1316,229256563884091),(1319,186922681212953),(1321,50516343095271998143191607462529802260),(1323,23892639749),(1324,97318457401512),(1330,3121273),(1331,8389599340),(1332,68726054101069),(1333,1148554810351870127),(1334,14027415752),(1335,8120868884),(1342,1603340847549161545),(1344,68727597793336),(1347,1148557009375559868),(1352,544989434941472823),(1353,562984042308763680),(1356,1441185969377484837),(1357,1053944575775555645),(1358,140754603090127),(1361,1153060608599883932),(1364,208915598762044),(1365,66527702114340),(1366,195720251088973),(1368,124834799207891880714362903),(1371,104582487770191247712682005),(1373,140754603040999),(1374,66526158192660),(1375,1148554810352271576),(1377,22817710153),(1380,1612349146650828835),(1382,3449191),(1384,13208364209366475661353),(1386,1121523864994128056),(1388,8120868937),(1390,140754200223897),(1398,209464347910182),(1399,563016481123041336),(1402,186933084487765),(1405,210015244632123),(1406,101167352037439),(1408,1071984270166532259),(1409,9334912792741924946078),(1410,140204713058535),(1415,1058450378654703779),(1416,17114316911),(1417,140203505017022),(1418,954852741670437013),(1421,855787295844130979),(1423,68727597793340),(1425,56630553681970),(1427,65289410679062857581273236),(1430,819747501359702073),(1432,209473072857173),(1433,11806479191216354689072),(1439,14631485567),(1440,17047437526),(1441,119861130461268),(1442,117660227166266),(1443,22817710157),(1446,1603340298128564265),(1449,1153058409308414153),(1451,1153058408234410137),(1459,77380144857966262831407275),(1462,1441185969646010397),(1463,1153058409375523029),(1467,116560581918872),(1468,12101424440460393652249),(1471,68725181587515),(1473,128657222557782),(1474,1135043461243666541),(1475,981901827359596693),(1477,140203236245679),(1488,1153058408100200601),(1490,114912791191752),(1491,119860459299015),(1492,14351972229807048187922),(1496,1148519072331587747),(1497,130857723322443),(1498,140203907334319),(1500,2080981),(1504,11476992165),(1512,117661368910023),(1513,9482775010346799063271),(1514,1085496718383702182),(1517,140754468823260),(1519,860289794953273506),(1520,140203236384958),(1521,131953878605945),(1522,136901949841574),(1526,25502392365),(1531,1139543212849717450),(1532,7969822187946138304648),(1533,1441211808303480877),(1537,1148536114761744543),(1538,229255490068565),(1539,1085496718316462281),(1540,229256563695666),(1541,855786743873380473),(1543,208915598770235),(1544,186922681475101),(1545,12545227168736659046429),(1548,8120975410),(1549,8389599292),(1550,12684599417),(1552,66526292525078),(1561,130305819607204),(1563,13691756731),(1564,22817710147),(1568,139100771614868),(1570,8486331036854419472534),(1571,139100973129898),(1572,1153058407294886057),(1576,1765455589385273416),(1577,25502392397),(1578,195721459228708),(1580,66527030706212),(1582,963862687354896441),(1587,1720444883556614191),(1588,210015244574767),(1591,140200350539951),(1592,136903493492905),(1595,572017632728244265),(1597,94569275646117),(1598,103366375276697),(1600,1369127825113989160),(1601,193521361985568),(1602,1441211807900737568),(1603,8120868941),(1604,1720571878760570927),(1606,206724830511158),(1609,68727597391928),(1616,959367887042306196),(1619,140754468872412),(1621,1144030867007455301),(1623,1080995317913796767),(1625,1711498716056469629),(1630,1148554810352115913),(1632,100065759666233),(1635,9335137989766059327641),(1637,1148519072331587750),(1640,104465886994601),(1641,10256777044239291965461),(1643,8523364145386782736542),(1644,127006345191593),(1646,1148544913002389663),(1650,1071983719337189542),(1651,9408915964910835785879),(1654,140204713058517),(1655,860287595661549730),(1656,140754468872365),(1657,13208350698567593484326),(1658,1612347497383321641),(1660,102815747006615),(1669,16107880575),(1670,17047617750),(1671,126458199531622),(1673,139654889914492),(1674,136901815509156),(1678,103366375317668),(1679,117660227461178),(1680,1612349146919657510),(1681,139652339548218),(1683,139651869827258),(1686,138552223965370),(1687,927846539149631651),(1689,1693493109143355513),(1692,206720401080441),(1693,14130777976444977340457),(1694,138554573144173),(1700,106663500767381),(1701,117661972291668),(1707,100616321048724),(1709,140754602680495),(1710,100616656683156),(1711,14832402589),(1715,208923316928637),(1717,208922914275453),(1720,1135009369202589759),(1722,139652339761236),(1723,139104060408012),(1724,186929594695765),(1727,229254751543351),(1730,139654621479032),(1731,12617809941),(1732,1711507508860797053),(1737,117659019501608),(1738,116558635663509),(1739,136904768675993),(1740,1612347497383387183),(1742,14430150777),(1743,27985420365),(1744,25301065757),(1745,1058458075168858268),(1751,66527769042981),(1757,1711494314721255526),(1758,229260523446357),(1759,140754200109225),(1760,151734819397650),(1763,752167665607172152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2458786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62a019c0330125 0x8940c54093840a 0x184285892c827f 0xffe121820687e3) (w 0x12a2009c0130afd 0x2ea40c5440b9562 0x249220bc1850302 0x24646c284e9000a)) (q (w 0x108604a89dc883b 0x6cc17a80e71889 0x2aa44a140e78362 0x25143bc89328363) (w 0x10de00086328867 0x27221fcc4711c1 0x1872222c38d048e 0xdc40674447912a))) (q (q (w 0x1346508114819f 0x45606582ff0982 0x11260048d5b0cb5 0x161200ac015122d) (w 0x674159444f8bb6 0x118619f831488a7 0x1192235c1af1ab9 0x195a23ac08b0baa)) (q (w 0x112c330806110ee 0x87c10e806488ef 0xdec66981088903 0x102a084c18705d2) (w 0x72a205c9a90e9e 0x76a244c2070db2 0xdf4633403b8076 0x1d2c4e587c306c6)))) (q (q (q (w 0xed427b84930e8e 0xadc2ca850b14d2 0x169c1d480e5123e 0x2d021bec8031246) (w 0xdf44798a150972 0xdf42d3892286fb 0x15e308805686fb 0x248a1bec37d124e)) (q (w 0x19945a043a98be6 0x240c23e83a91246 0xa0400e437d86fa 0xea60c882248503) (w 0x38c49185590111 0x2bf2071c37d05fa 0xcac19c8a9318f6 0xe840f38921073a))) (q (q (w 0x22841748491123e 0x79e17b837d1172 0xbdc0f3812f04b9 0xba40c381eb03b6) (w 0x2284072837d1172 0x2d0402b892701c6 0x29a42de826681c7 0x142c339816118ee)) (q (w 0xb744918285123e 0x23341be88b91006 0x394493849101c6 0x2ee4481405780ae) (w 0xf1c493405780ae 0x27644ad40e380c2 0x2284466803b025f 0xdf445c86a30c5e))))) (q (q (q (q (w 0x18449380570cca 0x15a01dc0e3123e 0x2b7448841618586 0x4bc0dd88a10796) (w 0x15c332837d1172 0x247c2858061124e 0xec2ac88f301c6 0x240a097c16103b6)) (q (w 0x184493837316fe 0xec2ac805311e6 0x6ee0b081db06fa 0xd2456680850cb9) (w 0xcc45008a930f86 0x352042c18705d2 0x240c1da8a0113ea 0x22840428911096a))) (q (q (w 0x4bc4668a2f0376 0x1564479816103b6 0xdf445c88030076 0x18449380570cca) (w 0x6e201dc0e3123e 0x242042c64906f2 0xec4914091891e 0xec30989248077)) (q (w 0xccc6428aee81ab 0x2cfc23e890281c7 0x1adc103412f89da 0x6ee0fb86f282c3) (w 0xb920f3c2e111a5 0x175422441eb9b32 0x7de32d865706de 0xdbc22485d50029)))) (q (q (q (w 0x42212ec65b0cae 0x426022816502c2 0x1a2c1b98991113e 0x1f2448086bf0df6) (w 0x10dc24182b70f86 0x244c47888b700a6 0x15342ac855b1412 0x13ac12e81db002a)) (q (w 0x1401d84e909de 0x2d042a6848a82c3 0xea0b0c01502c2 0x13cc27480e5000a) (w 0x245a133c91504bb 0x97445b428584ba 0xce612e891285fb 0x18ba1bcc5f30509))) (q (q (w 0x34ec40a437d82c2 0x3941ab83c71a1e 0xde417e8285000a 0x26421abc37d07ba) (w 0xbf44cb8339062e 0xdf41ee833106f2 0xd5c5a081f703b6 0x161c5244317850a)) (q (w 0x101412486f90673 0x2f5407c81b70fb6 0xce430140f98612 0x1f044c8828f0df2) (w 0x58416e80f91a1e 0x28241ee833101ca 0x3e6142831704ce 0xa1407c85f305f9)))))) (q (q (q (q (q (w 0x3e42e3848a81f3 0x28245a081610c5e 0x3e618b8267050a 0x2d0407c824503b5) (w 0xa1418b82671412 0x19ac1e3848a81f3 0x58600280f90c62 0x3e45a08665122d)) (q (w 0x58401d84e902c2 0x140c0e98a0281f3 0xcc402081db06d6 0x52c05a40418656) (w 0x74e4ca893e82c3 0xb6c17b810511ad 0x9040a089e0848b 0x243412288c10686))) (q (q (w 0x14443328b6f0c52 0x24c40e985c91272 0x5060ed893f132e 0x76c0a0855b0379) (w 0x2432d823706de 0x74c2d885d50bae 0x50649f8665132e 0x5ba0dec04506f5)) (q (w 0x5060a081d3800a 0x177c12b83a70b05 0x34b44c383471866 0x1425082b302aa) (w 0x9060ce81e2846f 0x16142bf844104b1 0x2f041208be50caa 0x78c05a822e848b)))) (q (q (q (w 0x5541b583d51406 0x91425082b3046e 0x156449f4155800a 0x2afc49f422f8282) (w 0x12e40b7422f845e 0x5060a08005045e 0x8be0a084f3128d 0x8be117847d1235)) (q (w 0xa402b84ed128d 0x24fa02bc141045e 0x50402b822f026e 0x4de561890c80af) (w 0x4fa0a0c2fb16ed 0xa9c20a8411043a 0x1e144ee85710ae6 0x53e0a7818e827f))) (q (q (w 0x87644d8b231139 0x198459180bd1259 0xa8447c84ed01ca 0xd2c14f805700c2) (w 0x13b401d40bd85be 0x121407c422f81ca 0xaac1034237845e 0x92627680e4848b)) (q (w 0x8dc5ab86650021 0x966092839684af 0xbdc159877312cd 0x125421b80b90f86) (w 0x43d7863103e6 0x12320f9c237092e 0x8dc0f98a6b153a 0x187c12d839683e7))))) (q (q (q (q (w 0x199412b84b900a2 0x14611b81f30c46 0x10415e80a102a9 0x188c02883a1034a) (w 0x124431881f30cca 0x14612b8237000a 0x121c07840a18d2a 0x357423581ff1356)) (q (w 0x1f0c3a584950172 0x8dc00280410c6e 0x14405082fb0c5a 0x5545d883968143) (w 0xe840d28041057a 0x2842f682f7145e 0x95c00284910c62 0x28ba020c23700a2))) (q (q (w 0x8dc02880410cca 0x1a41cb404181f2 0x1a62ec8b1300a3 0x28606785e300a1) (w 0x33c12f4155895a 0x197a0f9c5e319ce 0x3e40f9c1f300a2 0x42020c2370082)) (q (w 0x4a0ffc237132e 0x18dc319832b0b0e 0x6841f083ae8027 0x15042a18cef091e) (w 0x199407a4257800a 0x154c5a984b907b6 0x265c55d83bc81eb 0x1040ff804f01ea)))) (q (q (q (w 0x95c589425b846e 0x8dc2ec80410922 0x1884598801284af 0x3d44cb85d904ae) (w 0x8dc02081ff009e 0x3d44cb83bd04b6 0x8dc02081ff009e 0x4c180820e8027)) (q (w 0x28dc096401381f2 0x4c02087af0002 0x282411b82c303b6 0x287c07c40f5846e) (w 0x3d611b866501ea 0x8dc096c00507f9 0x365414c41ff81ea 0xcac68a839c841f))) (q (q (w 0x1f0c0ed81a50c6e 0x1d2c150800100b6 0x2c8c3b8850b076a 0x4c49681ff15ea) (w 0x23e4008804111a6 0x2bb421b405b81ea 0x13ac12242578242 0x2a4c3e1835506a6)) (q (w 0x95c1ce832b0c6e 0x20cc0e081870a16 0x12e450a88bd07a6 0x234c00888a700b6) (w 0x3d40ff892d101e 0x1401d80410026 0x181a009c631046e 0xb1a020c57f14b2))))))) (q (q (q (q (q (q (w 0x2a64100405b8146 0x1e437940f597f6 0x141c19f83888383 0xbfc5e041ff88de) (w 0x6e432280971abe 0x329c002833d150e 0x8de56188fa812f 0x4c46b806111a5)) (q (w 0x11f41ee42459192 0x95e6468245848a 0x142c50282930911 0x97e532843684b7) (w 0x4fe36082a9027d 0x2772133c07906c9 0xaae1d8851d0066 0xaf6378898f019d))) (q (q (w 0xb12163c1610645 0x8420c9c1930546 0x100c1ba42c586aa 0x1d445042dd8a16) (w 0xbee01d892505da 0x17c1da87450ff1 0xcd41c082fd8926 0x2fb453385930c6e)) (q (w 0x1ed44e989f50ed2 0x240c40186130f5a 0xbee01d892505f6 0x249417d82eb1171) (w 0x185449242fb8076 0x164c0e643178076 0x107c21280808673 0x8cc11680590012)))) (q (q (q (w 0x2060b0832880b3 0x3654620416186ce 0x3102116c2f5140e 0xeec1b3433f8292) (w 0xd0e1cb81dd046a 0xd1e13685cf1245 0xf40fa84630251 0x2aa460789210b0e)) (q (w 0xcc418b87ad13ea 0x248c582892705f6 0x249a18bc34711c2 0xd1c47089f51402) (w 0xd1e01d892513ca 0xbac1a38b051245 0x249418b81d71172 0x198c4fd43178076))) (q (q (w 0x25a41b0835c868f 0xd5627c87ab1396 0x248a1abc14b0415 0x5465dc81510cc6) (w 0x2ee432f85c91245 0x14a42ef8cb286bb 0x27d45dc835d046a 0x324c470435d8f5a)) (q (w 0xbec01d892506ba 0x249c17d8617124e 0x248a1aec03b124a 0x5441ae436199da) (w 0xd761b08bb882a3 0x1eb44fa8151086d 0xd7449382fb0c2e 0xfb20a8c03b124a))))) (q (q (q (q (w 0x721aec397046a 0x32c4c5415182a2 0x1241c181fc86c3 0x2af2024cac30ff2) (w 0x18cc2c98c0902ba 0x30424a415d93ea 0x274c1d8815d0006 0xcd42c981ed0d5e)) (q (w 0x27d431983331006 0xec49286170f5a 0x274c24980fd05f6 0x240c17d86170f5a) (w 0x152a0aec03b124a 0x14a448f85e307b2 0x22e40da843f0f76 0x31044c58bc118f6))) (q (q (w 0x93c4c188e1047a 0x249c1958929065a 0x1eb44e98a2902ba 0x240c01d89250c2e) (w 0x2af449241fd82a2 0x247a1b2c9030076 0x1f428588cd062e 0x30418e80a3075a)) (q (w 0x7b40c586af06ca 0xec447981fd013a 0x24a4401809b076a 0x25a43d6815d01fa) (w 0xec49286170f56 0x240a051c1511206 0x7f63d689d31822 0x274c0fe8b470145)))) (q (q (q (w 0xec49286170f5a 0xeb2051c1511206 0x1fc4c541fd8762 0xcac05182eb1172) (w 0xec49281511206 0x75418e81fc80ff 0x3040c287f88147 0x238405186ad0e7e)) (q (w 0xed46bc80a7067a 0x2d1c24984950d82 0x233418b891f0a16 0xb6c17d82e1124e) (w 0x274c07e89291006 0x1ed43b487ab0f5a 0xec49289030c26 0x5b41c440a382a2))) (q (q (w 0x9c43bc41d58302 0x304c0c5820501a6 0x1de20fec38717f6 0xd2416881b71622) (w 0x200c4d881d503fa 0x247c01d8925168e 0x9c404941d5862e 0x2fec2288181030a)) (q (w 0x33c3bc8389070e 0xe940ab81b70692 0xbd448f81d51222 0x24945a38803062e) (w 0xfbc3fb41d58076 0xe245fd818503fb 0x248c19e8a8685a3 0xd962c38595124e)))))) (q (q (q (q (q (w 0x14241d882bf0631 0xd940fe81850fee 0xa8c47082d106a6 0x75446682a107ee) (w 0x1fc49488030d82 0x1ecc4c287ad13a6 0x1edc34587b50ed2 0xec49289030c26)) (q (w 0x2a1a051c0a302a2 0x164c49389230016 0x28a0eac587085e 0x240c30987ad180a) (w 0x28e01d892502a2 0x8fc0af8aad082d 0xc4c0c981850152 0x1f41c48387062a))) (q (q (w 0x1f617082a10696 0x6946ab80b912ed 0x24a418b891f0402 0x1edc345807d119a) (w 0x28a437a87ab12d2 0x1fc05186130f5a 0xec49281511206 0x2d4169407d9006)) (q (w 0xbd41b584550a06 0x248c33180968153 0x2c7c493807d11c2 0x544494807f0146) (w 0x2aaa03ec03b124a 0x16646af8921034a 0x198c5438ca70372 0x24a4491803b124a)))) (q (q (q (w 0x2a1c491407f82a2 0x1fe494807f0b0e 0xe241a486f11245 0xbb4494807f0656) (w 0x1c6c3db868b030e 0xec492807d1142 0x18cc0ea82fc80ff 0x200c49380ff01c6)) (q (w 0x274c0c382ed1252 0x1ed43b487ad13ea 0x228438d87b70d16 0x240c01d892500fa) (w 0x69a03ec07f02a2 0x1fe0ab80cf01da 0xec49282fb1925 0x28e248812e812f))) (q (q (w 0xa8401c800305c5 0x68425b40039426 0x20541af82151242 0x2d041d285b10a56) (w 0xe5a01cc2f50c9e 0xe448f812f83ba 0xc46683a504b2 0x1eb404b89271142)) (q (w 0x13cc57d896909f2 0x1eac4e58b4106a2 0x193c01d89250c2e 0xedc04d400380fa) (w 0xcb419783c50316 0xc0c3894b071a 0x1eb448183511006 0x2bec3db868b09f2))))) (q (q (q (q (w 0x54430b87ab1396 0xe01d892500fa 0xe600584550419 0x49432783971681) (w 0x233445c88a11682 0xc17082eb05da 0x1f4327803b124a 0x25e0ae86368007)) (q (w 0x3543d689d30149 0xcf415881df0172 0x26e17a800311c2 0x27d40518097124d) (w 0x249c17d86170f5a 0x1f401d89250136 0x38413b82ca812f 0x16a04dc6b3040a))) (q (q (w 0x50c5b6405b814e 0x26c356805b0182 0x13cc3298a13157a 0x272c4b4868b09f2) (w 0x240c30d87ab0f6e 0xec49282e100fa 0x25c466822102a2 0x11c202dc07d01fa)) (q (w 0x1740a1850914a6 0x1bb4385873f066e 0xe2413883c5048e 0x28843b4868b071a) (w 0x18c430b87b50f6e 0x61c01d892505da 0xd8c6418632812f 0x1a2c1c682710137)))) (q (q (q (w 0x1ed43db83330ed2 0x200c30b89f90836 0xec49282ed00fa 0x25c49340a3830e) (w 0xc3298a130146 0x1f427c805b1142 0x36540b98b86812f 0x3652051c2b105a6)) (q (w 0x28c179803502a2 0xcf403e822100b6 0xc4708a07087e 0xe4e580970692) (w 0x1da434580e30135 0x1eb43da87b713ea 0xd6400189270c2e 0x1f440189cb012e))) (q (q (w 0x61c01d892505da 0xbb44dc805b1142 0xec492805b1142 0x65c00389648007) (w 0x73462840358396 0xb543908c448077 0x1f6072894480b7 0x242204bc1db11d1)) (q (w 0x39204dc0570026 0x4c1cf40a3873e 0x3561618908814b 0x49a070c4ed0005) (w 0x2c6a071c59b186e 0x3e2040c1a10102 0xc4092c05708fa 0x54607c8056824f)))))))) (q (q (q (q (q (q (q (w 0x4c093803f0145 0x4c06a803100ae 0xc6093803100ae 0x8cc00682130bb9) (w 0x28e0008682807f 0x11da06ac47f0005 0x49e018844b05ae 0x57607582e91179)) (q (w 0x16c44e80d10379 0x2644122846705ee 0x28043e186bf0df6 0x11f445a890511de) (w 0x4c029803103b6 0x4220afc06100ae 0x1141e4819782fe 0x914044889d05d2))) (q (q (w 0x1bec398868b1322 0x28043e187c90d7e 0xc40ed88b511de 0x24b2044c013094a) (w 0x198403b41b982be 0x1841e0407785ee 0x75603080108397 0xb6c17b80d70489)) (q (w 0x76c480889f0fca 0x15c009825d0062 0x72c1d541dd81f6 0x11a07dc0fb03ba) (w 0x4c01881db0a76 0xc405541dd80ae 0x365c055c3c11066 0x27c40aa866a83bf)))) (q (q (q (w 0x365c1e082f70c5e 0x14ec3ab829e841b 0x77c18089f1113a 0xc40ed8d97041a) (w 0x2aa0efc0570026 0xf0400881df0aaa 0x8361e0836c8157 0x119c106847d02a9)) (q (w 0x77c2aa80530156 0x72c48b40ab81f6 0x15c2055c25d0156 0xa1207dc5730902) (w 0x72e055815580c2 0x844084834b03fd 0x2de40bf816508da 0x1d4439986c50d16))) (q (q (w 0x203c01881db0e9a 0x22f457a80eb008a 0x24241da825d02ba 0x72c00883ab11f2) (w 0xa0aec0ab00c2 0x79412280bd0462 0xc40ed890902ba 0x440e583ab01d6)) (q (w 0x72c23e80ab00c2 0x2ac24580e08157 0x156c00840e181ca 0x13a44808d970112) (w 0x2ac02b8013120a 0x3840ea80050006 0x3ac3ba801081d7 0x98425140eb8606))))) (q (q (q (q (w 0xc420089bb0566 0x130c18180c506e6 0xa0402940c58196 0x32c5d08661018a) (w 0xc0c07080eb06e6 0x32e0878098818b 0x352070c15f01f1 0x55409240eb89fa)) (q (w 0x1564484410f88fa 0x15c00980f915aa 0x3cc09a80ae82ab 0xc43f7807700b6) (w 0x2ac17b815500c2 0x24209ac0c5021e 0x19845a040918052 0x4d40488c4902bb))) (q (q (w 0x43c01480c502aa 0x8ba048c2f70156 0x198404d41358052 0x2ac0878135092e) (w 0x2242d382488137 0x15c00980f9120a 0xc048809b00c2 0x226055810f0052)) (q (w 0x15c0ee80130ead 0x26e03089088123 0x43c06280890122 0xfc408288bc82cb) (w 0x18405e81b9020b 0x2f6122803103b6 0x31a0bfc21d1145 0x5940488061017a)))) (q (q (q (w 0x22412282a102fe 0xa401881db0006 0xb7c05580c5021e 0x2ac08780c502fe) (w 0x76c04482450542 0x5746df40bd8062 0x24416d88330fde 0xa405e80c50112)) (q (w 0x9220b2c0ab021e 0x414496417f8cc2 0x18401881db048a 0x2440bf8dbf0122) (w 0x59405e80c50112 0x2ac08780290006 0x1840908ad08113 0x280402b40918f5e))) (q (q (w 0x1bf44fa89850122 0x22405589790df2 0xc40ed82450542 0xc40ed834b1066) (w 0x32f41174091848a 0x133404888b5117a 0x31c43f78b428123 0x24626680910602)) (q (w 0x26e17b809b02a9 0x28bc12486610249 0x246048809b097e 0x8ea04dc0ab0915) (w 0x1bfc009805700c2 0xc40ed82a10c1e 0x22412280ab0f5e 0x2f604d80030122)))))) (q (q (q (q (q (w 0x1fbc330805501c9 0x1f4405e83011b7e 0x76c12282a10d9e 0x48405587af0062) (w 0x244009805700c2 0x156044809b0006 0x15c62487ef02b9 0x92205ec2f70026)) (q (w 0x2bc39080f700ee 0x15417b80bd00b6 0x1244009805700c2 0x2ac04d80030122) (w 0x2ac030892c80ab 0x11ec65e892c80b7 0x16c02b8013120a 0x16e02a82f70156))) (q (q (w 0x24b403080d700ad 0x228c02d824505be 0x2ac01881db00aa 0x2ac03081aa8063) (w 0x8c4001817f0062 0x49c118822e80ab 0x15604480ab00aa 0x4c484847d02a2)) (q (w 0x15c070805500ae 0x156055803100aa 0xa1202dc0050005 0x15a03bc0550b4e) (w 0x39407c8b3f0462 0xa4052407780ee 0x169c206805701ca 0x1dc02a80ab00c2)))) (q (q (q (w 0x26e23e81348123 0x5040d2897511f1 0x214657828d1606 0x15c33084e50cb6) (w 0x1dc04d87af0026 0x2441c280ab0062 0x24448480550112 0x14a018c07708fa)) (q (w 0x14e018837300ea 0x57a008c0110061 0xc27489010e92 0x15c02980130052) (w 0xc0c00880610eea 0x1f2008c0ab0062 0x2fc1f740138c2a 0x1e62014c493092a))) (q (q (w 0x15f2018c5c303f6 0x371a029c57f00b2 0x250c16982d905b6 0xca202ac0110b62) (w 0xa02bc32306ae 0x15a02cc00509d2 0x1ac05a405799f2 0x7a030c2730472)) (q (w 0x7e008826d17a6 0x2614298802f1261 0x18543d687b313ea 0x110c0d8402f8f5e) (w 0x16c40178937125e 0x1ebc58d832b04da 0xb640db801f03c6 0x441b582d305b6))))) (q (q (q (q (w 0xbe02a8930803f 0x7c1b582f305a5 0x9cc03082c6803f 0x24e43bf827c80ab) (w 0x18630a8aef0f5a 0x444a18999126d 0x18669e806080ef 0x2d4036814907e9)) (q (w 0x7c02a8057033e 0x182042c00506d6 0x123a030c5b10baa 0x18400480f30386) (w 0x15c10b800304da 0x214192832b05b6 0x7c02a808107aa 0x9b2030c00506d6))) (q (q (w 0x85c03080770b62 0x7c002805500ae 0xdac04283250656 0x584143826c803f) (w 0x7c002808b06d6 0x2dc0a5801880ab 0x76414183230652 0x7c043805505b2)) (q (w 0x19ba00cc36b000a 0x4420e401f8022 0x15e04f839680ab 0x2352030ca011689) (w 0x1de0088cc10216 0x235a040c2930b85 0x1612042c93101ba 0xc9c08d84cf081e)))) (q (q (q (w 0x242c1eb82368113 0x8d42bd801d08d2 0x30dc32f833b0112 0x172402a81f70bfe) (w 0x1bac3e1874b0b36 0xc2c386330f7a 0x4403d8943000a 0xfc50780088113)) (q (w 0x286c30d8256807f 0x48c048c6330f86 0x161c03d800304da 0x26e2e480050112) (w 0x48a052c33b0cbd 0x2432055c00314ce 0x1b0415283ef08fa 0x197c1a481931532))) (q (q (w 0x25a43458523111e 0x1eb43d587b71452 0xb8440b850b0c2a 0x2bc01f8930815f) (w 0x161c03d800511ae 0x9b44c08089027a 0x7dc2fd85c91076 0x161c0448a670136)) (q (w 0x23a414f88a88113 0xf7a04dc0111286 0xa4410240af8b92 0x13ac3fc803b0e7e) (w 0x142415b84ef168e 0x61c1c5847d1216 0x23a449788a90662 0x1da434586131026))))))) (q (q (q (q (q (q (w 0x1f1c3e4874b1436 0x20ec09e86330f86 0xc2c38089015e 0xea05ac011000a) (w 0x4dc284843509d6 0x1da434580f508fa 0x1eb43da87b713a6 0x37c45582ed0e36)) (q (w 0x2d440b89431262 0x1ec0028003015e 0x2be008883b027a 0x3241d28453072d) (w 0x21447540b585ea 0x2f605a8a67016f 0x1ef421080b51075 0x250c49786330a16))) (q (q (w 0x161c03d80af017a 0x2be00880891076 0x161c05780ab0839 0x2ae008800500f6) (w 0x84c5ea87db1339 0x2240558abb0bf6 0x4da044c0050b3a 0x184c3d689d308fa)) (q (w 0x2b6446d40ab91fa 0x27d423e8a0111ba 0x2ae05586130f5a 0x2be561847d1215) (w 0x23ec50087c30e96 0xf8c055894311d2 0x1f9c0fa83a308c6 0x44044812900f6)))) (q (q (q (w 0x27d4030816e8157 0xe5c02a86130f5a 0x1400180ab0342 0x2242e4857f00f6) (w 0x78460e850280c3 0xe6c2a88bd103ea 0x27c029800d0252 0x2ae04485c900c2)) (q (w 0x1842e4818d0149 0x14055816e814b 0x29602a80a500f6 0xfc136815b03e9) (w 0x34052898119ae 0x17240028061013e 0x34b4423403f8112 0x12c421584bb00da))) (q (q (w 0x197c00289a305ae 0x306c06f838880c3 0x1edc15a868b0656 0x26c55e86130172) (w 0x69c16a82db008e 0x197c067847d0692 0x3b416683a0808f 0x684030847d008e)) (q (w 0x27c2bf857d0f7e 0x1ec2b283970036 0x172432f803f0112 0x117423a40478022) (w 0xe5c1f6857d0456 0x197c06780890b92 0x2e94302409b8b92 0x8ac2be829d00c2))))) (q (q (q (q (w 0x121c1d783971782 0x22403d809b05ae 0x15c02385c90cbe 0x11d2023c5c90112) (w 0x15942c0860504a6 0x17241eb846308be 0x186008803f0112 0x26e2e480890af9)) (q (w 0x2e9c037843b08c9 0x11c04480050136 0xc1c5bb409b8b92 0x2af446e40a58022) (w 0x4408040ab828e 0xb6c05c80ab016b 0x2f0405281170226 0xfe41fd847d075e))) (q (q (w 0x5c44b5809b0aca 0xcec00480cf02ee 0x172432f804700c2 0x11e008803f00f6) (w 0x11c045808702d1 0x172402b40478b92 0x7140cd40618112 0x89410c82a70352)) (q (w 0x13ac39f803b040a 0x2fc05d87f90a12 0x124c24a81870762 0x96445484ef168e) (w 0x142c409890b0842 0x1f0c3a587bd125e 0x23a450087c70ed2 0x250c23e801107d2)))) (q (q (q (w 0x2bc47d409b8022 0x28043e1874b0136 0xfc001806111d2 0x1403d8943008e) (w 0x1cfc3fc40618022 0x9643b4822501be 0xedc3da82a9054e 0x1fdc3098c190762)) (q (w 0x24c4486850b15b2 0x237204dc81711d6 0x29044fa8a011b7a 0x29623e809b05e6) (w 0xc12055cd9d00c1 0x2ac46e8ad91416 0x280419a81cd0e82 0x18cc31b85950b26))) (q (q (w 0x27d452b87b50ed2 0x18430987ad1452 0x29405b40ab807e 0x1ec01f804700c2) (w 0x2242e480570156 0x15e60e8360808f 0x144a030c4e91225 0x2b2040c3cd0102)) (q (w 0x2ecc052c4cf02ce 0x142c0c58c190d8e 0x280431987050b26 0x1eb45148a5713ea) (w 0x306c19983350c26 0x14001816f00c2 0x1fea030c011083a 0x182055c0270fee)))))) (q (q (q (q (q (w 0x1ec044803f008e 0x1214001403f8b92 0x1f4030c4ed008f 0x22602a803f00f7) (w 0x24ba056c0110ac1 0x4445440af8022 0x2f6008890a816f 0x23ea062c0111231)) (q (w 0x444a140c98022 0x386008866881af 0x2352072c0111279 0x4449b40f98022) (w 0x41600884ca8203 0x204a085c0110cd9 0x44183410f8022 0x45e008896a8227))) (q (q (w 0x3ba08dc0111709 0x4408840ef8022 0x25600880948223 0x10ca090c0110841) (w 0x135c00140118022 0x49e4e1810e824b 0x392088c03f0221 0x155c06d413583ce)) (q (w 0xe617a803881b7 0x35a0a0cd3300f9 0x941f341478c26 0x52601383ee804b) (w 0x43a002c0050151 0x21406b40a98156 0x8e01181a2810b 0xa041c0830005)))) (q (q (q (w 0x10a400140ab8846 0x54621380028297 0xa0aac4db0005 0x134c001415b89a2) (w 0x4c6098800282bb 0xa095c12b0005 0x1374001415f89aa 0xe099800282c3)) (q (w 0x4ea099c4cd0855 0x1334105413b899a 0x5e266801682cb 0x102a029c09f00a5) (w 0xa240ab41678c1a 0xfc21b416f874a 0x1eb409f87aa82e3 0xd7419d8b0e827f))) (q (q (w 0x34c6794177872e 0x27d40b840d38a22 0xffa0b8c6150f5a 0x133a0bfc3b109de) (w 0x1c143068575061e 0x28c3d6418d8f0e 0x1ac22640a38c2e 0x1d4c5ef8d77003a)) (q (w 0x15fc0948545083e 0x2aec00f803d0bb2 0x281c00f403d807e 0xf43ce836b00a6) (w 0xf62c385d9007e 0xf432f85cf1a79 0x2e2c66e800880a7 0x4091412997c2))))) (q (q (q (q (w 0x16c029865500a2 0x28fc0674051807a 0x14c4fd8d3c80a7 0x31a01ec03d00a2) (w 0xf4094805b068e 0x263c050801480a3 0xf601e8051019e 0x2432f80f3005d)) (q (w 0x33d40bf402f819e 0x261418e82a91182 0x1eac60c809b0fee 0x1ebc22881470f66) (w 0x6447588171272 0xaf44868931007e 0x2ed4017405180b6 0x11f415e8051019e))) (q (q (w 0xfc15e80010236 0x357c6bb402f807a 0x1efc115841f00e2 0x33c1f683970afa) (w 0x32a028c65f04da 0x4cc036818f002e 0x8b400d81a10b06 0xb4c179824103c6)) (q (w 0x195460180e901e6 0x16c02885df0132 0x65a00bc47d092e 0x239c45e88a7008a) (w 0x1a2c3da8a21112a 0x6e47c84470f6e 0x29c0da81910291 0x2af409e806b1abe)))) (q (q (q (w 0x2fec6bb844d0fee 0x11a460c868b08e6 0x242430984070f6e 0x6c44a847d07ae) (w 0x161c15c80ad009e 0xd2407287af094a 0x197c067845104da 0x1163218d788037)) (q (w 0xe5a027c2ed114d 0x11aa028cd1d035e 0xd1423e8397162a 0x161c00b801b00a2) (w 0x242456c88f88037 0x146076847d034e 0x39432f80cf0036 0x14602880e48037))) (q (q (w 0x142455e80bf0075 0x321449a88a70b16 0x16a41f48311009e 0x274c3b4868b14ae) (w 0x1eb43da87b71452 0x11f448480e50c26 0x6c2f5845100a2 0x125a00dc587002e)) (q (w 0x6c028cd3d003e 0x5a200dc02f007a 0x14e043808b0bc2 0x15da035c0bb0291) (w 0xd3c185832f00ca 0x41c0f7838d071e 0x1edc3c38a210d16 0x1de42c687ad0f6a))))))))) (q (q (q (q (q (q (q (q (w 0x239c45e81870c3a 0x24d440788a7125a 0xb6462382db01a2 0x16c414582871996) (w 0x14c3d780e504d6 0xdc40b78cd100a2 0xbc02d801b04d2 0xbe00a801b807a)) (q (w 0x402c82bd1235 0x1462528054807b 0xd0408f84610e4d 0xec43698a431592) (w 0x27843078b230ef6 0x25c04a83490d82 0xaf40fb86f101f2 0x16c42e78051015e))) (q (q (w 0x162c286810f131a 0x46c07286630b1a 0x2f2028c05b0202 0x46c33180511022) (w 0x604049405181ca 0x13b403e4059830a 0x21e023805480cb 0x3c2045c12f0749)) (q (w 0x3cc0d6842d19ca 0x28442a881d71a4e 0x18402a409399b2 0x1a12028c05100fa) (w 0x14344c989650732 0x2f0204cc2110e12 0x365415882b505e6 0x26e19e8c47140e)))) (q (q (q (w 0x286193860b0219 0x892056c15500e1 0x58405640cb8722 0x33e14a83ac815b) (w 0x15f2068c17305b1 0x12ec59340ed82a2 0x3ce055807081e3 0x15f2086c57d0636)) (q (w 0x176c07640f381e6 0x46e1f0854081db 0x49208fc14b0af9 0x216c001412982ea) (w 0x160a001c12b023e 0x29bc06b412f8156 0x4f61a982c48267 0xf720a4c4ef0421))) (q (q (w 0x1f20a5c05505c2 0x19dc08540eb81d6 0x3ac23e80c48217 0x3ae67680e4818b) (w 0x7403a81cf01ed 0x3ac06240f788fa 0x3ae16d80f6818b 0x364a07bc2eb1185)) (q (w 0x192a0a8c0f705d6 0x11f402a410b8216 0x5e029801682d3 0x16a029c4fd122d) (w 0x13a448e41738386 0x18a0c0c4ed02ff 0x311c132410b8216 0x1d4c227418f8692))))) (q (q (q (q (w 0x64e0ca80248323 0x3140b9c1731771 0xc0988430818b 0x65613a80108007) (w 0x26a0cbc0590a11 0x1ff4079415782ae 0x2c411a83ae81e7 0xd0a058c409072e)) (q (w 0xb844c4419b867a 0xe5c11a82ba833f 0x2c619e819b0162 0x336404d8bc118f9) (w 0x273430941a1988e 0x3cc0378d768347 0x32041c4406f8ffa 0xf6c2a541a7871a))) (q (q (w 0x6ae54888ec8353 0x6520d6c5510081 0x5b60b6826704f2 0x25020cac33d0c91) (w 0x2c55141b18726 0x6d65ed816102aa 0x2b66538cf10159 0x6e62c68a990a45)) (q (w 0x11c41c483b5063d 0x6e40c5819700b2 0x1da4345873f155a 0x1ed43db8a2913a6) (w 0x240402cc6170f5a 0x194427987ff018a 0x13dc27c85bb0642 0x52c21e8c5c8387)))) (q (q (q (w 0x57408541cb8362 0x194c1a48a070256 0x185c0e187ab1396 0x42e279833d0396) (w 0xd4427987ff00b1 0x13e419084f70b76 0x52c0338c5c80b3 0x68c27985b100b2)) (q (w 0x24040d8810b1a3e 0xd202cc0c509e6 0x1c2436d8223169a 0xbe403c80990dc6) (w 0x348440a8c6915f6 0x28a43c389851396 0x27243d687b30f56 0x343c2d98613139e))) (q (q (w 0x13cc48a8b8300b2 0x13b402384f909ee 0x16619e81a0806b 0xe22033c3cf0105) (w 0x7f203cc0f5013a 0x304c514850d0372 0x1eb44e987b70d16 0x61c22287e28133)) (q (w 0xbfc0228cc68217 0x21bc065868e808b 0x12a4021804b0786 0x4140c380d9020e) (w 0x206c0f48045115a 0x1d3c3d689d3121e 0x24743da8a210f56 0x2f046c3404391fe)))))) (q (q (q (q (q (w 0x4f40c784a90206 0x153c02180990582 0xcf405686e111fe 0x1b040f884f10356) (w 0x274c40d81b1123a 0xfdc17087ab0e9e 0x24ec28687ad11b2 0x11c0628035121e)) (q (w 0xd24609810a8087 0x274c318830900b2 0x12e3db868b0f5a 0xaa415382510051) (w 0x243c40d804b11da 0x12e3d689d30f66 0x12c45682f500cd 0x230c56c88ff0a9e))) (q (q (w 0x28a4487843d155a 0x1eb428686c10f5a 0x314021843d01ee 0x10e01a893b0362) (w 0x59c1fb81f103d5 0x1b043d989850f56 0x34c102404b8f5a 0x3d4609809d0316)) (q (w 0x26144e9881b02da 0x2ab43db868b0f66 0x1663d68a291266 0x87c2db873b12c9) (w 0x19e1e682e50486 0x96c1e88b4d0051 0xa9c0338c210526 0x1e1c4e98a290552)))) (q (q (q (w 0x1eb436087b3130a 0x19e286804b09e2 0x3dc17680451159 0x6c431880ad00b2) (w 0x243c27887ad13a6 0x12c03388ed018a 0x143440d891d09ea 0x116062890f1266)) (q (w 0x12e2c687cb1349 0xc240ab834900f1 0x28a402540598c62 0x12e3db868b0f5a) (w 0x24ec02180470089 0x1f2c2914043806a 0x142401d80458b1a 0xea435640678a1a))) (q (q (w 0x19c0c380c1072e 0x9bc10240799036 0x1fe41c783890e7e 0x23fa04cc1850286) (w 0x26403c409d8166 0x1e6053809d01ee 0x61c45682ff01e1 0x23403388c302f6)) (q (w 0x2e447f881b0132 0x22b412c88d880cf 0x19c07b82ed05c2 0x60427580791266) (w 0x12541d884ef014e 0x2b0c5a386c10926 0x26143b4868b0086 0x1edc51489d313fe))))) (q (q (q (q (w 0x14343d687b30f6a 0x31401a890f1276 0x19404380358c26 0x53c0bc4035806a) (w 0xad400480c31a92 0x8ac12a822706ee 0x5840af80f3021a 0x15fc055800b1aee)) (q (w 0x171c0768bf7023e 0x2e0d880350b32 0xc9c0b081551b45 0x1664001833d00c6) (w 0xb8415083548087 0x18e46788e30c26 0x562019cc390065 0x142c27986c1008e))) (q (q (w 0x10c132856700c6 0x1eb40d8800b006a 0xecc10040638c26 0xcbc1c44025804a) (w 0x2d1c0124067830a 0x26440e38067004b 0x99447680f50436 0x1a2c00589330086)) (q (w 0x1eac3db89d312d2 0x2364170861b0f5a 0x18c4031881b121e 0xd42b381b1018a) (w 0x18e14c80828017 0x15f4055815b1aed 0x240203cc5990b8e 0x23606284f3008e)))) (q (q (q (w 0x1b66bb806d00dd 0x3a2037c0471a1d 0x1b4092843102ea 0xe405581550b32) (w 0xd403c806e8073 0x11c68f406f8362 0x49c643818a813b 0x1c411e80ad840a)) (q (w 0x1b4065c16102aa 0x19c14b8a130b62 0x1a2c04e8afb09f2 0x185c3d587b71396) (w 0x226206cc0430b32 0x3a602188b10072 0xabc0d980e71129 0x5840aa864300e2))) (q (q (w 0x2bec2d8811f00da 0x166430987ab1396 0xd40da852b0362 0xbac17680e905b6) (w 0x6c401a800b01b2 0x492037c06f011a 0x1b4055843101a2 0x272046c5991aee)) (q (w 0xd403783510086 0x11c48e406f8362 0x116c056809d89ea 0xbd407382ae81a3) (w 0x9c41c68187115a 0x554321807101a2 0x16c408f806d02c2 0x184c3db868b1266))))))) (q (q (q (q (q (q (w 0x4a421840d1836a 0x35dc046806d0156 0x714012408d8b32 0x23404e80cb037e) (w 0x4452181b708ae 0x16642b3863101a2 0x26143d689d31036 0x10c47680670f66)) (q (w 0x1edc345893301ea 0x22b2012c90f0c26 0x2c07b82ed0072 0xe603781b1006a) (w 0x2342d881b70021 0xc2008c59900da 0x29f43fc403188b6 0x1cfc02e81850b2e))) (q (q (w 0xbe410280cb0e3a 0x8f40188a4308ae 0x440b0815500e2 0x24cc28585670c62) (w 0x1ecc4c287ad1452 0xd3c30987b50ed2 0x9402188ed069a 0x6c400580790072)) (q (w 0x1bc062890f006a 0x46276800b810e 0x61c5e082ff1159 0xecc07a8c85031e) (w 0xac404c81a50402 0x24cc3b4868b1882 0x1ed43db83b70172 0x1fdc55e8ad90162)))) (q (q (q (w 0x13ac27782e10c36 0x206c48788d90302 0x159c06286310022 0xf9401a833d0016) (w 0x9600580650016 0x142c4998c070301 0xa8456c8c1911fe 0x194276890f11b2)) (q (w 0x6c401a80c5004a 0x16449940258016 0x22b40cd8187149e 0xcf415882f50302) (w 0x2e440d8025006a 0x2d1c3db868b157a 0x243c30b87ad13a6 0xc606280110016))) (q (q (w 0x1ab439f8a0b0181 0x142c60c80cf014e 0x13ac60380991266 0x1eac55e881b0302) (w 0x1da427787b70d16 0xec45a38ad90f6a 0x185c3d689d30926 0x6c4655803111da)) (q (w 0x1eb44e98493006a 0x314008890f0c2e 0x9640bf40318016 0xc407b82ed115a) (w 0x194012800b0022 0x1ac46e0400b8016 0xec43a182c90ff2 0x1da45a384930066))))) (q (q (q (q (w 0x274c0f883f70d82 0x1eb43da8ad90023 0x4d430d850d157a 0x203c484893511a6) (w 0x293c0354025818a 0xce33181f68063 0x35fc46e40358016 0xb8430b87ad006a)) (q (w 0xd628680c51192 0x19dc6af814d0141 0xe6653833d032a 0x1eb43da80111579) (w 0x1fcc462861b05c2 0x4fa008cad90a1a 0x1fe432b81850b62 0x2d1c56c87b50ed2))) (q (q (w 0xec415382430e86 0x143436082a90926 0x10e02d89d313da 0x7f415f8185006d) (w 0x27b4154858d0762 0xc743b48b470926 0x1ed44e986c10086 0x4430987ad0f56)) (q (w 0x2c56c850d0cc6 0x2c143d74011806a 0x184c15087ad0d82 0xe400888d111ca) (w 0x4600580250cc6 0xcf41b580050135 0x52002c00b018a 0x15cc2db892d03e6)))) (q (q (q (w 0x104c15f8211043e 0xaa4277818d082a 0x1eac01788e7063a 0x1b044e989ed0f0e) (w 0x184c02d87ad0a1a 0x2a012c9351212 0x3140058025057a 0xa62008c011000a)) (q (w 0xeec1cb819d067e 0xfc4844025867a 0x943fe8176805f 0xcf40398c6f0012) (w 0x2c0178010804b 0xfc0964035818a 0x5da01bc00b0022 0xfc49640398b0e))) (q (q (w 0x10c01c82008087 0x125405c8c41034a 0x9430987ad13a6 0x2c008833d006e) (w 0xaac1034025806a 0x67c0db81a88073 0xfc2ec88e711f2 0x24b2021c00b15b2)) (q (w 0x5402188e701ba 0xfc30987ab12d2 0x2c01f88d30016 0x2c00880c5005e) (w 0x4ec0664015804a 0xbcc63d82631806 0x1ff415882b508aa 0x5c320863f0b42)))))) (q (q (q (q (q (w 0x2e401b849700d2 0x184c3d689d3092a 0x2c008805b006a 0x392002c015000a) (w 0x1402a4011807e 0x5e2758148802b 0x2c582800501c9 0x2c01980e4804b)) (q (w 0x60c1564033800a 0x43c05b80770176 0x54c5fc403581f2 0xd425d804d05fe) (w 0x2e40728663194e 0xec424a84ef0272 0x1aa44f087470f12 0x25c04a80b50242))) (q (q (w 0x4043b880c90066 0x31405e801500a2 0x2bc285800b00b6 0x140088005004a) (w 0xaf407240118016 0x1600580050022 0x2e0b782410749 0x64a008c3050f59)) (q (w 0x5662c888f049a 0xa012c0110c25 0x92001c12b1076 0x1468940338152) (w 0x8d40c88d2e806b 0x15f201bc083161e 0x2d9c020404394da 0x15f413d854f14da)))) (q (q (q (w 0x161c00085c70afe 0x10e02186008083 0x148a026c0ed06fd 0x1662ca86350496) (w 0x69a02ec2f105b9 0xd6c6d080658376 0x1edc345805d02c6 0x142c51489f500b2)) (q (w 0x261464487ad1b3e 0x18543d589cb0f66 0x2a0202ec1e900b3 0x165419c40698b26) (w 0x1b600288ea80d7 0x16b2037c0051181 0x1448d4071800a 0x1e600288fc80e7))) (q (q (w 0x24c2043c005128d 0x1449f408d800a 0x26e002890c812b 0x7a04ec0051155) (w 0x1406b401f800a 0x29e00288d68143 0x24e2054c00501c1 0x1440b40ab800a)) (q (w 0x2d60028d2c8163 0x45a05cc0051ae1 0x1469e40c1800a 0x32e0028146818b) (w 0x3ba066c0050f21 0x143bf40cf800a 0x35e002830c81a3 0x37a06cc0050405))))) (q (q (q (q (w 0x1422c40dd800a 0x386002888681bf 0x62073c005026d 0x140424019800a) (w 0x3a60028972810b 0x48a076c0050f35 0x140e940ef800a 0x16002813281e3)) (q (w 0x15f40218a6d0359 0x33a006c5c7001a 0x9ea021c8830676 0xda400740cf8b8e) (w 0x7e00f8042801f 0x842005c00b0231 0x324c476404380d6 0x40e644836281e7))) (q (q (w 0x1eac4e587b3130a 0x18cc082c5930b2a 0x36ec07987ad13ea 0x1eb451489f514ae) (w 0x3d405641078c2a 0x13e427b80b900ce 0x1edc4e5868b052e 0x21c04d86130f56)) (q (w 0x3674083808d00da 0x2b40838034815b 0x2e61a7817c815b 0x3d646e827f11b5) (w 0x2272083c1710159 0x964039410b804a 0x16c039c4e9010a 0x21608380ad00da)))) (q (q (q (w 0x3a46cc806700c9 0x19603680b1014e 0x2e406981c1011d 0x4e40d282af0656) (w 0x19400d82f3134a 0x28a43c389850d16 0x1ecc3db84350096 0x16c07886170f5a)) (q (w 0xfc055806d011a 0x37404e81e9015a 0x1e2025c107010a 0x2c03f806581ce) (w 0x3043d689d301e2 0x12c08380ad0c2a 0xcbc04c869e8017 0x1da401d84ef023a))) (q (q (w 0x10d43db868b0f6a 0x6f40b581088077 0x6c09c81970076 0x3c45a68435094a) (w 0x1e1c51480b100b6 0x1ed43b48a210f5a 0x261467a87b70d16 0x264401f80ab0f66)) (q (w 0x1bc04687ab12d2 0x32c3d58969019a 0x12c005809d01ba 0x41c056806d011a) (w 0x6e31286148017 0x94484403b8016 0x2c04a404b901e 0xb3c5ea400b8076)))))))) (q (q (q (q (q (q (w 0xa3c599403b8a9e 0x2c6b585c70c06 0x1edc34582650152 0x27d431985871a46) (w 0x2502033c6170f5a 0x11c033405380a6 0x2c02d81c90aa2 0x2a4020863280cf)) (q (w 0x18543d689f500b6 0x10600d800b00ce 0x171c2a88b01072d 0x3cc276804080cf) (w 0x6e051801b007e 0x18d454d833101e9 0x1060008a2913ea 0x18604380610069))) (q (q (w 0x7cc07740858036 0x3444a9408f80b6 0x23c05382a1007e 0x6c036800b010a) (w 0x21623e80e68017 0x2e00d800b0129 0x6e46182ef1159 0x40a047c0eb0015)) (q (w 0x41204cc5950b26 0x27d431989d313fa 0x36ec6c486130f5a 0x23c30987ad13ea) (w 0x18cc04c8d88811f 0x26144e58a5701da 0x1ecc3d58a2913ea 0x27204cc6130f5a)))) (q (q (q (w 0x23c00582ed04b2 0x1ba047c08f006a 0x23c04c806f85d6 0x35c60d408f8016) (w 0x29a04cc00b05c2 0x2c04c80a385c2 0x22c44a408f811e 0x22e047800b0126)) (q (w 0x23c0a885510311 0x22e045800b05b6 0x24e05382e70139 0x2c1df80b30295) (w 0x2b608d84788133 0x180414d806700e1 0x19e2a880ad0c12 0x30c03380b51315))) (q (q (w 0x28d42a882291602 0x26400583bf00ee 0x99404780a90296 0x19e005808b0412) (w 0x19c4a08d0b06da 0x1c65f1806e80cf 0x963fb80270049 0x1fc01f803d14cd)) (q (w 0x1cc036403d80ce 0x19c06d805b007a 0x27d46b38094807b 0xf601e86130f5a) (w 0x1eb44e9804100c9 0x19c01f80750c26 0x359c0324041807a 0x184c3d689d313ea))))) (q (q (q (q (w 0xf601e804100ea 0xfc005825f0145 0xf409a803d00ce 0x299c037403d8016) (w 0xf4033803f01be 0x1c400540418016 0x1ea201ec03d0082 0x272020c067007e)) (q (w 0x2e01e800b05da 0x2e005804117c5 0x16448280b31a95 0x7a43fd88c905c2) (w 0x166c097403d822a 0x20c11a8299186e 0x10600580038006 0x184c3d689f5086e))) (q (q (w 0x2fb4629810280cb 0x1ecc4c289f5120a 0x28a452b87ab1396 0xd2033c6130f5a) (w 0x35d201ac065008e 0x45407e82590066 0x3f4012803c8067 0x8240088012807b)) (q (w 0xcc01e881b121e 0x19a008c0fd022a 0x97c0128587001a 0x2a407e800b14ce) (w 0x243a008c01100ae 0x306c012832b1376 0x4617f80fd0022 0x4404384ed0069)))) (q (q (q (w 0x4e19a82dc8023 0x122012c4ed00c9 0x1ac34887411b5e 0x243c06c89f901fe) (w 0x1da45dc80691036 0x1ed44e989f513fe 0x50407b87ad0f66 0x4407e80251186)) (q (w 0x10dc2c3800c8023 0x1404009400d8c66 0x440304013920a 0x9627e89008023) (w 0x44019c03f04bd 0xec415f8016806b 0x26c1fb87f703e2 0x1ecc4c28d9908fa))) (q (q (w 0x5e05886150f5a 0x184c3d689d30109 0x5c046814500f2 0x29c05180ab00b6) (w 0xfc068800b0032 0xd407780350022 0x12a008c01100b6 0x11f400bc01101fa)) (q (w 0x35400880c6806b 0x31200bc017006a 0xdd201ac587009a 0x7201ec92d0b2a) (w 0x252024c5d9013e 0xa4a008c0170022 0x84439183b90796 0x368403581ed002a)))))) (q (q (q (q (w 0x13fc4ee87970102 0x164c285802109f6 0x7a402e891d0b2a 0x27d400085670922) (w 0x11f43d68a2914ae 0x18543d989850f56 0x13f4499401581aa 0x11f400a80179226)) (q (w 0x13a444f401581aa 0x4400a847d05da 0xbb402c401581aa 0x2c01f801e8043) (w 0x560008015003f 0x299a025c0771501 0x13b44874015802a 0x15e20c80a4809b))) (q (q (w 0x1cf43668c090762 0x3fc21c805f03f2 0x306c127804d0926 0x274c00583090c66) (w 0x184c3d6870513ea 0x243c010890480b3 0x28a452b80588043 0x2422886130f5a)) (q (w 0x2c179800f0932 0x260208567002a 0x3e00880211139 0xa8c1a08535119d) (w 0x146c1d881990e52 0xa40f68ad91812 0x124c07f80bb0872 0x18cc1278305092a)))) (q (q (q (w 0x261452b800f0c6e 0x1ecc51489d313ea 0x440048d390f5a 0x26252801503d2) (w 0x3fc27c84f70079 0x27d431989f51282 0x1eac4e587b3130a 0x18543d68a2914ae)) (q (w 0x440048021809e 0x1b3422b80568013 0x1c24f8c090e7a 0x10e4011805f03f2) (w 0xccc24986330176 0x18dc00b810b01fe 0x274c0058309092a 0x1ecc4c2870513ea))) (q (w 0x184c3d68a2914ae 0x2c00780030022 0x28a452b856703d2 0x5400486130f5a) (w 0xe12f80091a1a 0x3c015005e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704498285),(1,1144040760531722361),(2,8322195476),(3,8671005635474906619988),(5,1523833),(6,114857398681850028100116605),(8,1253497),(9,4650225384837908409491159156760106141751803908),(12,140203437547703),(13,9371702677753190883385),(14,1745058),(15,17114685561),(16,9372026979809059905657),(18,963886877013401684),(21,2804202359321729925138),(22,886454532439454422123831173156),(24,102761830924508576300081173),(25,140203906801785),(26,8855477589709448650842),(27,8671010149524055711834),(28,8376845639691417780627659213225988),(29,8892389116448324788407),(31,17114734827),(32,132506922721370),(33,37782953604471292107653124),(34,107606204343848210618753056),(35,1761370),(36,9408902456312050917563),(37,819738703454740588),(38,139652204552276),(40,15704457325),(41,139654084608091),(42,1753208),(45,2089050),(47,1842014031989407748),(48,2080892),(49,1058449279075696730),(61,17047412856),(62,17046683768),(63,1148536115969843353),(65,1327194),(68,16175161464),(72,100063947726956),(73,819738703387631673),(74,1966204),(75,12483231802),(77,14228095060),(78,10201563160),(80,1015928),(83,12214829110),(84,2105598),(85,15704490090),(87,15436021862),(91,10201530392),(94,14228062292),(100,13422755912),(103,77380144848958515431923880),(104,15704490083),(106,1744986),(110,10201563169),(112,16108069021),(113,8892398125846602670264),(114,1966200),(124,12214796342),(125,60149798141751235799932432834730622980),(128,15704457322),(135,983045),(136,1085496718316085374),(137,101717040758936),(152,102815008776282),(156,13355929156956256428111),(162,1148550411634532553),(178,734173611150237787),(180,1745016),(185,1745017),(248,229255355490339),(252,1805985234970443780),(258,213860246470686),(263,71032214168626262086713493),(303,15704498297),(347,563009333962121289),(501,8781708642108717629594),(505,1486246156249423938),(539,25503285373),(756,1603407919570575428),(837,3547457),(898,3416411),(933,3449173),(948,3514721),(953,3449189),(964,3481963),(1019,8120868932),(1020,1585451791888744480),(1098,92369178271801),(1195,68726725189705),(1208,1071985916682657955),(1218,3481959),(1253,3383679),(1257,3416405),(1267,66526158291000),(1274,3416445),(1276,68727597400120),(1279,3481897),(1300,3416421),(1309,1058448727910678691),(1319,186922681212953),(1323,23892639749),(1344,68727597793336),(1371,104582487770191247712682005),(1374,66526158192660),(1382,3449191),(1423,68727597793340),(1430,819747501359702073),(1443,22817710157),(1500,2080981),(1541,855786743873380473),(1549,8389599292),(1578,195721459228708),(1740,1612347497383387183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2458786 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1b3455b839507e5 0x10e402f81f90e7a 0x27d438284950c66 0xcd4199802713a6) (w 0x184c60d87f70f5a 0x1c004c00b0612 0x97c001805b0ace 0x1e004804c8007)) (q (w 0x93c0048013121d 0x295c0238a8113f2 0x1eac51489851396 0x225430a87ad0f66) (w 0x2ee42b380030022 0x13fc27d8042801f 0x27fc4c28523005a 0x1eb43d9802b1452))) (q (q (w 0xedc1d880bf0176 0x279c55e861d0a16 0x24cc456801b123a 0xc48788c31036) (w 0x2401240138022 0x2ee400780410026 0x3e00880210ace 0x400888951501)) (q (w 0x2a02007c003001e 0x4e0008019165a 0x242200ac01f001d 0x5400940098012) (w 0x3c00180110016 0xc27681108007 0x44c071400f81aa 0x442a7803b019e)))) (q (q (q (w 0x2c054800d0016 0x225430a87ad13ea 0x360018011001e 0x159c00680070081) (w 0x11f4029800784be 0x24023400d81aa 0x10dc003800d0ace 0x3e30987ad13ea)) (q (w 0x20c0d781d11475 0x3c029800b0006 0x1eb44fa8437000e 0xda4605400f8c26) (w 0x2c00180350262 0x2c7c19580368027 0x4e00580030026 0x4c44fc832b00c5))) (q (q (w 0x2254001800b006a 0x560078011000e 0xcac041820f0561 0x4c0898015163e) (w 0x4400680070016 0x342b38009001e 0x1eb44fa8437000e 0x3601980078c26)) (q (w 0x25c41f5836f02c9 0x1242ec801d01c2 0x64048400f80b6 0xc006800f0002) (w 0x22001c0070016 0xc003805b0ace 0x640254003801a 0x2c00380030002))))) (q (q (q (q (w 0xe03080018022 0x1402280310925 0x274c51480d101ba 0x29c05587ad03e2) (w 0x24c30c87b70d16 0x2c001803f0032 0x404e81730136 0x600080950022)) (q (w 0x408740038142 0x1e000807a800b 0x1c004c00100a9 0x2e0008168800f) (w 0x3ec39f85b70409 0x293c5a384ef0ff2 0x1d2c28880b7030e 0x4e43e387690f86))) (q (q (w 0x40431987c50f12 0x2c05e82b700b6 0x1c01f8051015e 0x360008003000a) (w 0x25c006807f00a9 0x2f415b80c90032 0xfc02880af0016 0x360008003000e)) (q (w 0x31546cc80390bd1 0x2b343b987bd09de 0x1f143c481390f86 0x2f402d81010c66) (w 0xfc02880af0016 0x1400680f9000e 0x22002c0010006 0x255c05e4007808e)))) (q (w 0x12001c0010006 0x1f400180c9028a 0x2c044805109da 0x402a8001000e) (w 0xc00080e48007 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h46 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h105 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3920,(R u1 Z5 1),(R u1 Z5 1)⟩,Z986,Z1841,Z2906⟩,⟨⟨(R u71 Z308 71),Z4005,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1146 71),(R u121 (R u105 Z2098 105) 121),Z3328⟩,⟨⟨Z548,Z4113,Z548,Z548⟩,(R u90 Z1416 90),(R u47 Z2398 47),Z3581⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1599 32),(R Z2750 u125 125),Z3791⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3941,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1022,Z1884,Z3096⟩,⟨⟨Z368,Z4023,Z368,Z368⟩,(R u57 Z1229 57),Z2156,Z3382⟩,⟨⟨(R Z601 u5 5),Z4135,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3629⟩,⟨(R u65 Z830 65),(R u105 (R u65 Z1675 65) 105),Z2788,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u70 Z1941 70),Z3199⟩,⟨⟨(R Z442 u26 26),Z4046,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1334,Z2264,Z3436⟩,⟨⟨(R u6 Z644 6),(R Z4164 u56 56),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,(R (R Z2641 u113 113) u123 123),Z3690⟩,⟨Z907,(R Z1745 u114 114),(R Z2829 u56 56),Z3875⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3981,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u71 Z1994 71),Z3291⟩,⟨⟨Z496,Z4081,Z496,Z496⟩,(R u32 Z1382 32),Z2374,Z3512⟩,⟨(R u7 Z694 7),Z1552,(R Z2695 u114 114),Z3756⟩,⟨Z945,Z1789,Z2847,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z993,Z1849,Z2910⟩,⟨⟨(R u71 Z312 71),Z4009,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u121 (R u105 Z2106 105) 121),Z3337⟩,⟨⟨(R Z553 u44 44),(R Z4119 u56 56),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1428,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3596⟩,⟨Z766,(R (R u32 Z1610 32) u64 64),(R u50 Z2758 50),Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3945,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,Z1895,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),Z4029,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1235 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3388⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3645⟩,⟨(R u50 Z852 50),Z1693,(R Z2801 u114 114),Z3854⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,(R u6 Z1073 6),(R u70 Z1949 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u90 Z459 90),Z4066,(R u90 Z459 90),(R u90 Z459 90)⟩,(R Z1346 u59 59),(R Z2271 u112 112),Z3443⟩,⟨(R u70 Z664 70),Z1534,(R Z2645 u123 123),Z3708⟩,⟨Z916,Z1752,Z2834,Z3879⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3987,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,(R Z2005 u111 111),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z506,Z4087,Z506,Z506⟩,(R u32 Z1392 32),(R u48 (R u47 Z2383 47) 48),Z3524⟩,⟨(R u7 Z703 7),Z1572,Z2703,Z3762⟩,⟨Z951,Z1799,Z2854,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3932 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1860,Z3052⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4013,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1165 32),Z2117,Z3352⟩,⟨⟨Z574,Z4123,Z574,Z574⟩,Z1449,(R u57 Z2499 57),Z3613⟩,⟨Z792,Z1640,Z2762,Z3818⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1043,(R u6 Z1912 6),Z3158⟩,⟨⟨(R u65 Z399 65),Z4034,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2221 u111 111) u123 123),Z3417⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,(R u32 Z1485 32),(R (R Z2616 u52 52) u59 59),Z3654⟩,⟨(R u90 Z876 90),(R u50 Z1701 50),Z2806,Z3861⟩⟩,⟨⟨⟨Z189,Z3973,Z189,Z189⟩,Z1079,Z1958,(R u47 Z3231 47)⟩,⟨⟨Z474,Z4072,Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2307 105),Z3458⟩,⟨(R u70 Z673 70),(R u32 Z1538 32),Z2680,Z3715⟩,⟨Z928,Z1768,Z2838,Z3883⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3993,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R Z2034 u56 56),Z3317⟩,⟨⟨Z516,Z4103,Z516,Z516⟩,(R Z1399 u26 26),(R u48 (R u47 Z2387 47) 48),Z3547⟩,⟨(R u71 Z720 71),Z1578,(R Z2721 u61 61),Z3776⟩,⟨Z962,(R (R Z1824 u44 44) u52 52),Z2886,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,(R Z1875 u5 5),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4018,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3375⟩,⟨⟨Z579,Z4129,Z579,Z579⟩,(R Z1454 u61 61),(R u57 Z2506 57),Z3618⟩,⟨(R u1 Z806 1),(R u1 Z1653 1),Z2781,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3957,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),(R u6 Z1924 6),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z421,Z4039,Z421,Z421⟩,Z1322,Z2257,Z3427⟩,⟨⟨(R Z631 u69 69),Z4160,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1512 90),Z2626,Z3663⟩,⟨Z900,Z1715,Z2820,Z3866⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3977,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),(R u7 Z1977 7),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z484,Z4076,Z484,Z484⟩,(R (R Z1374 u89 89) u123 123),Z2361,Z3501⟩,⟨(R u70 Z679 70),(R u32 Z1543 32),Z2690,Z3721⟩,⟨Z935,Z1778,Z2843,Z3896⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3997,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R Z2059 u112 112),Z3321⟩,⟨⟨Z524,(R Z4109 u56 56),Z524,Z524⟩,Z1409,(R u48 (R u47 Z2392 47) 48),Z3574⟩,⟨(R Z735 u111 111),(R Z1583 u96 96),Z2729,Z3784⟩,⟨(R Z975 u52 52),Z1833,Z2894,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3921,(R u1 Z15 1),(R u1 Z15 1)⟩,Z987,Z1846,Z2907⟩,⟨⟨(R u71 Z309 71),Z4006,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1148 71),(R u121 (R u105 Z2100 105) 121),Z3331⟩,⟨⟨(R Z550 u44 44),Z4114,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u90 Z1417 90),(R u47 Z2399 47),Z3589⟩,⟨(R u32 Z751 32),(R u32 Z1601 32),(R (R Z2751 u113 113) u125 125),Z3792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3942,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1886,Z3097⟩,⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R Z2169 u122 122),Z3384⟩,⟨⟨(R Z602 u5 5),(R Z4136 u56 56),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3635⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1679 65),Z2793,Z3839⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u6 Z1065 6),(R u70 Z1944 70),Z3200⟩,⟨⟨(R u90 Z450 90),Z4047,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1336,Z2265,Z3437⟩,⟨⟨(R u6 Z650 6),Z4165,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1525 90),(R (R Z2642 u113 113) u123 123),Z3691⟩,⟨Z909,Z1746,(R Z2830 u56 56),Z3876⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3982,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R u71 Z1997 71),Z3292⟩,⟨⟨Z498,Z4084,Z498,Z498⟩,Z1383,(R Z2377 u112 112),Z3519⟩,⟨(R u47 (R u7 Z695 7) 47),Z1553,(R Z2696 u114 114),Z3757⟩,⟨Z947,Z1794,Z2849,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,Z1850,Z2911⟩,⟨⟨(R u71 Z313 71),Z4010,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u121 (R u105 Z2107 105) 121),Z3339⟩,⟨⟨Z555,Z4120,Z555,Z555⟩,Z1430,(R u57 (R u50 Z2490 50) 57),Z3598⟩,⟨(R (R Z789 u96 96) u112 112),(R (R u32 Z1611 32) u64 64),(R u50 Z2759 50),Z3811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3946,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,(R Z1900 u69 69),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z382 1),Z4030,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1237 u26 26),(R u105 Z2198 105),Z3390⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,Z1481,Z2594,Z3651⟩,⟨(R u50 Z858 50),Z1695,(R Z2802 u114 114),Z3858⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,(R u6 Z1074 6),(R u70 Z1950 70),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u90 Z463 90),Z4067,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1347 u59 59),(R Z2272 u112 112),Z3445⟩,⟨(R u70 Z667 70),(R u32 Z1535 32),(R (R Z2646 u113 113) u123 123),Z3710⟩,⟨Z919,Z1754,Z2835,Z3880⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3988,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),Z2011,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z507,Z4088,Z507,Z507⟩,(R u32 Z1393 32),(R u48 (R u47 Z2384 47) 48),Z3531⟩,⟨(R u47 (R u7 Z704 7) 47),Z1573,Z2704,Z3763⟩,⟨Z952,Z1800,Z2855,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1866,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4014,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1168 32),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3353⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,(R Z1450 u61 61),(R u57 Z2502 57),Z3614⟩,⟨(R u1 Z795 1),(R u1 Z1644 1),(R u50 Z2770 50),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1045,(R u6 Z1915 6),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4036,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2251,Z3422⟩,⟨⟨Z625,Z4157,Z625,Z625⟩,(R u32 Z1496 32),(R Z2617 u52 52),Z3656⟩,⟨(R u90 Z882 90),(R u50 Z1705 50),Z2817,Z3862⟩⟩,⟨⟨⟨Z190,Z3974,Z190,Z190⟩,(R u70 Z1086 70),(R u47 (R u7 Z1967 7) 47),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z477,(R Z4073 u56 56),Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2309 105),Z3477⟩,⟨(R u70 Z674 70),(R u32 Z1539 32),Z2681,Z3716⟩,⟨Z929,Z1773,Z2839,Z3885⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3994,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),Z2038,Z3318⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,(R u90 Z1403 90),(R u48 (R u47 Z2388 47) 48),Z3550⟩,⟨(R u71 Z723 71),Z1579,(R Z2722 u61 61),Z3778⟩,⟨Z963,(R (R Z1825 u44 44) u52 52),Z2888,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1008,(R Z1876 u5 5),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4020,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3376⟩,⟨⟨Z580,Z4130,Z580,Z580⟩,Z1456,(R u50 Z2547 50),Z3619⟩,⟨Z814,(R Z1661 u41 41),Z2782,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1054 u69 69),(R u70 Z1935 70),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z425,Z4043,Z425,Z425⟩,Z1325,Z2258,Z3432⟩,⟨⟨(R Z632 u69 69),Z4161,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u90 Z1513 90),Z2627,Z3665⟩,⟨Z902,(R Z1742 u114 114),Z2821,Z3868⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3978,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1095 70),(R u47 (R u7 Z1978 7) 47),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z490,Z4078,Z490,Z490⟩,Z1375,Z2363,Z3505⟩,⟨Z682,(R u32 Z1544 32),Z2691,Z3724⟩,⟨Z937,Z1780,Z2844,Z3897⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3998,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1139 71),(R Z2061 u112 112),Z3322⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,Z1410,(R u47 Z2393 47),Z3575⟩,⟨Z739,(R Z1584 u96 96),Z2736,Z3786⟩,⟨(R Z976 u52 52),Z1835,Z2896,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3922,(R u1 Z16 1),(R u1 Z16 1)⟩,Z991,Z1847,Z2908⟩,⟨⟨(R u71 Z310 71),(R Z4007 u56 56),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1150 71),(R u121 (R u105 Z2102 105) 121),Z3333⟩,⟨⟨(R Z551 u44 44),Z4117,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1421,(R u47 Z2408 47),Z3591⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1608 32),(R (R Z2752 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3943,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),Z1890,Z3098⟩,⟨⟨(R u1 Z373 1),Z4027,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),Z2170,Z3385⟩,⟨⟨Z609,Z4137,Z609,Z609⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3642⟩,⟨Z845,(R u105 (R u65 Z1681 65) 105),Z2794,Z3840⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,(R u6 Z1069 6),(R u70 Z1946 70),Z3204⟩,⟨⟨(R u90 Z453 90),Z4063,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1344 u59 59),Z2269,Z3439⟩,⟨⟨(R Z656 u46 46),Z4166,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u90 Z1526 90),(R Z2643 u113 113),Z3696⟩,⟨Z911,Z1749,(R Z2831 u56 56),Z3877⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3985,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u71 Z2000 71),Z3295⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,Z1384,(R Z2379 u112 112),Z3521⟩,⟨(R u7 Z697 7),Z1560,(R Z2697 u114 114),Z3759⟩,⟨Z949,Z1795,Z2850,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z999,Z1851,(R u57 Z2927 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4011,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),(R u121 (R u105 Z2109 105) 121),Z3341⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1439,(R u57 (R u50 Z2493 50) 57),Z3602⟩,⟨(R (R Z790 u96 96) u112 112),(R (R u32 Z1612 32) u64 64),(R u50 Z2760 50),Z3816⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3949,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,(R Z1901 u69 69),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z385 1),Z4031,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u90 Z1306 90),(R u105 Z2200 105),Z3412⟩,⟨⟨Z618,(R Z4154 u56 56),Z618,Z618⟩,(R u32 Z1483 32),Z2607,Z3652⟩,⟨(R Z866 u26 26),(R u50 Z1696 50),(R Z2804 u114 114),Z3859⟩⟩,⟨⟨⟨Z187,(R Z3971 u56 56),Z187,Z187⟩,(R u6 Z1076 6),(R u70 Z1951 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u90 Z466 90),Z4068,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1354,Z2276,Z3446⟩,⟨(R u70 Z668 70),(R u32 Z1536 32),Z2678,Z3712⟩,⟨Z921,Z1760,Z2836,Z3881⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3991,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u48 Z2016 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z510,Z4089,Z510,Z510⟩,(R u32 Z1394 32),(R u48 (R u47 Z2385 47) 48),Z3545⟩,⟨(R u47 (R u7 Z706 7) 47),Z1575,Z2706,Z3764⟩,⟨Z954,(R (R Z1820 u44 44) u52 52),Z2857,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1869,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4015,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1174 32),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3372⟩,⟨⟨Z577,Z4127,Z577,Z577⟩,(R Z1451 u61 61),(R u57 Z2503 57),Z3615⟩,⟨(R u1 Z800 1),(R u1 Z1647 1),(R u50 Z2771 50),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,(R u6 Z1918 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4037,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2252,Z3424⟩,⟨⟨(R Z627 u69 69),(R Z4158 u56 56),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1497 32),(R (R Z2618 u52 52) u59 59),Z3658⟩,⟨(R Z894 u114 114),(R u50 Z1707 50),Z2818,Z3863⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3975,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R u47 (R u7 Z1973 7) 47),Z3246⟩,⟨⟨Z478,Z4074,Z478,Z478⟩,(R (R Z1372 u89 89) u123 123),Z2311,Z3491⟩,⟨(R u70 Z676 70),(R u32 Z1540 32),Z2682,Z3718⟩,⟨Z931,Z1775,Z2840,Z3886⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3995,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),Z2043,Z3319⟩,⟨⟨Z521,Z4107,Z521,Z521⟩,(R u90 Z1404 90),(R u48 (R u47 Z2389 47) 48),Z3559⟩,⟨(R u71 Z726 71),(R Z1581 u96 96),(R Z2725 u61 61),Z3780⟩,⟨(R Z973 u52 52),Z1828,Z2890,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1880,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4021,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),(R u105 Z2147 105),Z3378⟩,⟨⟨Z590,Z4131,Z590,Z590⟩,Z1457,(R u50 Z2551 50),Z3620⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),Z2783,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R u70 Z1938 70),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z428,(R Z4044 u56 56),Z428,Z428⟩,Z1330,Z2259,Z3433⟩,⟨⟨Z633,(R Z4162 u56 56),Z633,Z633⟩,(R u90 Z1514 90),Z2630,Z3670⟩,⟨Z903,(R Z1743 u114 114),Z2823,Z3873⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3979,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u71 Z1988 71),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,(R u32 Z1380 32),Z2365,Z3509⟩,⟨Z686,Z1547,Z2692,Z3733⟩,⟨Z939,Z1784,Z2845,Z3898⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4003,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1142 71),(R u121 (R u105 Z2093 105) 121),Z3323⟩,⟨⟨Z527,Z4111,Z527,Z527⟩,Z1411,(R u47 Z2394 47),Z3577⟩,⟨(R u32 Z745 32),(R Z1585 u96 96),(R (R Z2747 u113 113) u125 125),Z3787⟩,⟨(R Z977 u52 52),Z1837,Z2897,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3927,(R u1 Z17 1),(R u1 Z17 1)⟩,Z992,Z1848,Z2909⟩,⟨⟨(R u71 Z311 71),(R Z4008 u56 56),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u121 (R u105 Z2104 105) 121),Z3335⟩,⟨⟨(R Z552 u44 44),Z4118,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1426 u96 96),(R u48 (R u47 Z2444 47) 48),Z3593⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R u32 Z1609 32) u64 64),Z2753,Z3803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3944,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,Z1892,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z376 1),(R Z4028 u56 56),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1234 57),(R u47 Z2188 47),Z3386⟩,⟨⟨Z610,Z4138,Z610,Z610⟩,(R (R Z1479 u89 89) u125 125),(R (R u50 Z2566 50) u58 58),Z3644⟩,⟨(R u50 Z849 50),(R u105 (R u65 Z1684 65) 105),(R Z2800 u114 114),Z3841⟩⟩,⟨⟨⟨Z162,Z3968,Z162,Z162⟩,(R u6 Z1071 6),(R u70 Z1947 70),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u90 Z457 90),Z4065,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1345 u59 59),(R Z2270 u112 112),Z3441⟩,⟨⟨(R u70 Z661 70),Z4167,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1531 u96 96),(R (R Z2644 u113 113) u123 123),Z3707⟩,⟨Z913,Z1751,Z2833,Z3878⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3986,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u71 Z2003 71),Z3301⟩,⟨⟨Z503,(R Z4086 u56 56),Z503,Z503⟩,Z1385,(R Z2381 u112 112),Z3522⟩,⟨(R u47 (R u7 Z701 7) 47),Z1571,Z2700,Z3760⟩,⟨Z950,Z1798,Z2853,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3931 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,Z1852,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,Z1163,(R u105 Z2112 105),Z3351⟩,⟨⟨Z569,Z4122,Z569,Z569⟩,Z1445,(R u57 (R u50 Z2497 50) 57),Z3611⟩,⟨(R (R Z791 u96 96) u112 112),(R (R u32 Z1613 32) u64 64),Z2761,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3950,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,Z1905,(R Z3103 u123 123)⟩,⟨⟨(R u65 Z396 65),Z4033,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u105 Z2211 105),Z3415⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,(R u32 Z1484 32),(R (R Z2615 u52 52) u59 59),Z3653⟩,⟨(R u90 Z873 90),Z1698,(R Z2805 u114 114),Z3860⟩⟩,⟨⟨⟨Z188,(R Z3972 u56 56),Z188,Z188⟩,(R u6 Z1077 6),Z1952,Z3211⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,Z1356,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3456⟩,⟨(R u70 Z670 70),(R u32 Z1537 32),Z2679,Z3713⟩,⟨Z926,Z1763,Z2837,Z3882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3992,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u48 Z2022 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1395,(R u48 (R u47 Z2386 47) 48),Z3546⟩,⟨(R u71 Z717 71),Z1576,Z2713,Z3775⟩,⟨Z957,(R (R Z1823 u44 44) u52 52),Z2858,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R Z1874 u5 5),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4017,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1186 u56 56),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3373⟩,⟨⟨Z578,(R Z4128 u56 56),Z578,Z578⟩,(R Z1453 u61 61),(R u57 Z2505 57),Z3616⟩,⟨(R u1 Z804 1),(R u1 Z1650 1),(R Z2777 u56 56),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3956,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),(R u6 Z1921 6),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4038,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R u90 Z1321 90) u122 122),Z2253,Z3425⟩,⟨⟨(R Z628 u69 69),Z4159,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1506 u26 26),(R Z2620 u59 59),Z3661⟩,⟨Z898,(R u50 Z1710 50),Z2819,Z3864⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3976,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),(R u47 (R u7 Z1976 7) 47),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z481,Z4075,Z481,Z481⟩,(R Z1373 u123 123),(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R u70 Z677 70),(R u32 Z1541 32),Z2683,Z3719⟩,⟨Z933,Z1777,Z2841,Z3895⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3996,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),Z2049,Z3320⟩,⟨⟨Z522,Z4108,Z522,Z522⟩,(R u90 Z1405 90),(R u48 (R u47 Z2390 47) 48),Z3572⟩,⟨(R u71 Z729 71),(R Z1582 u96 96),(R Z2726 u61 61),Z3783⟩,⟨(R Z974 u52 52),Z1830,Z2893,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,Z1019,Z1881,Z3095⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4022,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1213 u96 96),(R u105 Z2150 105),Z3380⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,Z1462,(R u50 Z2560 50),Z3623⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),Z2787,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),(R u70 Z1940 70),Z3198⟩,⟨⟨Z434,Z4045,Z434,Z434⟩,Z1333,Z2263,Z3434⟩,⟨⟨(R u6 Z638 6),(R Z4163 u56 56),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1516,Z2639,Z3689⟩,⟨Z905,(R Z1744 u114 114),Z2824,Z3874⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3980,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u71 Z1991 71),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z495,Z4080,Z495,Z495⟩,(R u32 Z1381 32),Z2372,Z3510⟩,⟨(R u7 Z688 7),Z1549,Z2693,Z3735⟩,⟨Z942,Z1786,Z2846,Z3899⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4004,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1144 71),(R u121 (R u105 Z2096 105) 121),Z3327⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,(R u90 Z1415 90),(R u47 Z2395 47),Z3579⟩,⟨(R u48 Z746 48),(R u32 Z1595 32),(R (R Z2748 u113 113) u125 125),Z3789⟩,⟨Z981,Z1839,Z2899,Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
