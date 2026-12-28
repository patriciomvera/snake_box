import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2474097 : Store4 := (node (node (node (node (node (lf 0x204042011004800c004) (lf 16174686381) (lf 0xe006f836819c09e) (lf 3359079)) (node (lf 663569) (lf 1548461) (lf 0xee07603ac1c40aa) (lf 10201653272)) (node (lf 12684894365) (lf 0x73833c18e0c3) (lf 0x17003881b80a0030) (lf 0x7802a00e0028)) (node (lf 31339370061863) (lf 62127843418185) (lf 3244301) (lf 31339370061863))) (node (node (lf 1122437) (lf 12550824099) (lf 843875) (lf 3391859)) (node (lf 1946361877) (lf 12819292319) (lf 0x7883b41d60cd) (lf 2031751)) (node (lf 0x24002100f0070030010) (lf 0x1d00d8068032418c0c4) (lf 1859795) (lf 0x7002e80c003a)) (node (lf 0x25406a01700b0056022) (lf 14698569923) (lf 3162411) (lf 0x25406a01700b0056022))) (node (node (lf 0x150098048022410c084) (lf 0x26c03e01b80c804c016) (lf 0xb201b0088024) (lf 3441023)) (node (lf 0x9e04c025c124086) (lf 12752126112) (lf 69826572574799) (lf 15033171985)) (node (lf 1351717) (lf 5167996997) (lf 0x7e83d01d80bc) (lf 0x7303680cc05a)) (node (lf 11879686315) (lf 0x6d834c19609b) (lf 3408201) (lf 11879686315))) (node (node (lf 647185) (lf 0x5f82ec15609b) (lf 0x7c83a41ce0a9) (lf 14630821978)) (node (lf 0x6d8274136093) (lf 0x66832418a0c3) (lf 0x7783ac1ce0cf) (lf 0x640260090018)) (node (lf 96218610196643) (lf 6375989323) (lf 3162371) (lf 0x7f03980fc066)) (node (lf 12819226795) (lf 1826911) (lf 3490133) (lf 12819226795)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 6510338129) (lf 3506535)) (node (lf 1712273) (lf 16980091037) (lf 1941613) (lf 12483354682)) (node (lf 6375596055) (lf 1646665) (lf 0x7883b41d20d1) (lf 0x5d02d8074036)) (node (lf 97318121824421) (lf 0x68833c19a0c9) (lf 3211535) (lf 97318121824421))) (node (node (lf 1105927) (lf 16443023509) (lf 7181492323) (lf 3252619)) (node (lf 0x9c04c0254124084) (lf 0x7f82fc1760b7) (lf 0x7e83c41da0cd) (lf 17046757502)) (node (lf 15100813471) (lf 0x1d00d8068032418c088) (lf 16980582645) (lf 16644522042)) (node (lf 0x7582b41560a3) (lf 22952001558) (lf 3408183) (lf 0x7582b41560a3))) (node (node (lf 368657) (lf 0x5b82c814c096) (lf 0x166033818808c026) (lf 1089543)) (node (lf 0x23003800c8058028008) (lf 13356277955) (lf 69826438291535) (lf 15704342545)) (node (lf 95119098552483) (lf 630853) (lf 2089087) (lf 0x7e03680f805a)) (node (lf 11879686309) (lf 0x6d834819409a) (lf 3162443) (lf 11879686309))) (node (node (lf 1695889) (lf 0xbe05d82c815409a) (lf 0x7883a41920a9) (lf 15436128358)) (node (lf 0x6d82ec13e09b) (lf 0x66032018a084) (lf 0x7f83bc1ce0cf) (lf 0x7502600d4018)) (node (lf 0x7382bc1520a7) (lf 14027448519) (lf 3227907) (lf 0x7f03a80fc06a)) (node (lf 16040583343) (lf 6510338079) (lf 3424599) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 3959840787) (lf 0x7083641a20a1) (lf 3457387)) (node (lf 10134659219) (lf 69823216705567) (lf 8389501035) (lf 15033491552)) (node (lf 14966595743) (lf 0x1480280124088008) (lf 0x1e20ee07603a01a00b0) (lf 0x7302d80cc036)) (node (lf 0xe805802a414c0a4) (lf 0x7883841a20cf) (lf 3490073) (lf 0xe805802a414c0a4))) (node (node (lf 581639) (lf 0x7a02c8148094) (lf 15504007331) (lf 3375485)) (node (lf 2080579607) (lf 0x7f82fc16e09f) (lf 0xf007683a81980ac) (lf 12214255633)) (node (lf 15100813465) (lf 0x6d833c19a0cb) (lf 0x7c83d01d00d8) (lf 0x7003200c0048)) (node (lf 0x7582ec15e0ab) (lf 0x708364192099) (lf 3359035) (lf 0x7582ec15e0ab))) (node (node (lf 1417361) (lf 1531963) (lf 0xee074039c1c40a6) (lf 10201636888)) (node (lf 0x6c8284132097) (lf 14161600707) (lf 0x7883bc1d60cf) (lf 2031633)) (node (lf 0xac0540294144084) (lf 14027432133) (lf 0x17e03f81b80bc03e) (lf 0x7803800e0060)) (node (lf 0x1d80bc05802b41540a4) (lf 1024091) (lf 3342667) (lf 0x1d80bc05802b41540a4))) (node (node (lf 1433759) (lf 1548475) (lf 0xf807483981900a8) (lf 2031621)) (node (lf 270365) (lf 56630151028807) (lf 0x1e00ef075039819c0ae) (lf 0x7f02600fc018)) (node (lf 0x7382dc14e0a3) (lf 14966972619) (lf 3449251) (lf 16913465468)) (node (lf 62125695672361) (lf 8523603999) (lf 3318163) (lf 62125695672361)))) (node (node (node (lf 73733) (lf 1466515) (lf 0x7083781a00a0) (lf 3441009)) (node (lf 12013756563) (lf 12819325103) (lf 7584194605) (lf 15704580202)) (node (lf 12819095703) (lf 0x7483441920c5) (lf 24831082546) (lf 0x7e02d80f8036)) (node (lf 1400875) (lf 0x7883841a20c9) (lf 3195173) (lf 1400875))) (node (node (lf 1630343) (lf 34638307680279) (lf 0xb201b00c4044) (lf 3473789)) (node (lf 87421443301523) (lf 12685025441) (lf 62129856929895) (lf 13422362641)) (node (lf 15235063971) (lf 0x75836c19e0cb) (lf 16712007896) (lf 16644636744)) (node (lf 3288703013) (lf 0x7c0364190098) (lf 3350935) (lf 3288703013))) (node (node (lf 1679533) (lf 0x27403e01e00ec06401a) (lf 0x7c83c41d20e7) (lf 12483338298)) (node (lf 0xd80500264128088) (lf 4899512387) (lf 0x7883bc1ce0af) (lf 17046683665)) (node (lf 56628540153895) (lf 5436465223) (lf 17114710206) (lf 0x7503980d4066)) (node (lf 7449468967) (lf 8389402653) (lf 3375445) (lf 7449468967))) (node (node (lf 1187857) (lf 12685107357) (lf 0x2d406e03601ac0c402a) (lf 17046683653)) (node (lf 10805813403) (lf 0x5180cc04e024011c084006) (lf 1974385) (lf 0x6d02a00b4028)) (node (lf 0x1cc0b6057029c144086) (lf 16040845519) (lf 3178761) (lf 0x1cc0b6057029c144086)) (node (lf 0x7882c415e0a9) (lf 0x7f83841be0cf) (lf 3391845) (lf 0x7882c415e0a9))))) (node (node (node (node (lf 1204357) (lf 16174686377) (lf 0xfe070037c19c09e) (lf 3408231)) (node (lf 1187977) (lf 1548445) (lf 0xee07603ac1940aa) (lf 11275395112)) (node (lf 12684861589) (lf 0xce064031c184086) (lf 0x17003881b00a0030) (lf 16644374568)) (node (lf 31339370061861) (lf 62128917192777) (lf 3260685) (lf 31339370061861))) (node (node (lf 1220741) (lf 12550824083) (lf 876643) (lf 3424627)) (node (lf 10268876947) (lf 17114325175) (lf 0x7883b41d60ad) (lf 16912449543)) (node (lf 0x2400600108078038010) (lf 0x1b00d00648318188088) (lf 1859763) (lf 0x7302e80cc03a)) (node (lf 0x5d82bc15a0ab) (lf 14698569875) (lf 3211569) (lf 0x5d82bc15a0ab))) (node (node (lf 0x190098048022410c084) (lf 0x5f82dc14e097) (lf 1892455) (lf 3473791)) (node (lf 0xb604f025c124086) (lf 12617908384) (lf 69826572574767) (lf 15033573472)) (node (lf 2751766563) (lf 7315497035) (lf 16980541628) (lf 0x7503680d405a)) (node (lf 11611234469) (lf 0x6f036c1a40ca) (lf 3424585) (lf 11611234469))) (node (node (lf 0x21c04e0170078020006) (lf 0xbe05e02ec1640aa) (lf 0x74839c1920a9) (lf 15033171973)) (node (lf 0x6d82ec13a09b) (lf 0xcc0640314184084) (lf 0x7783ac1ce0af) (lf 0x6d02600b4018)) (node (lf 0x5b82a414e0a3) (lf 6375989319) (lf 3187075) (lf 0x7803a80e006a)) (node (lf 16040452267) (lf 6510338139) (lf 3539285) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 3691405347) (lf 0x16003081780a0020) (lf 3359083)) (node (lf 1204243) (lf 1564735) (lf 7584194667) (lf 13422362631)) (node (lf 6375858207) (lf 0x148028012408c044) (lf 0x7883b41d20b1) (lf 0x6402d8090036)) (node (lf 0x7482a414e0a5) (lf 0x70834419e0cd) (lf 3244303) (lf 0x7482a414e0a5))) (node (node (lf 73735) (lf 0x5e02c8148094) (lf 6913024067) (lf 3449251)) (node (lf 1237015) (lf 0x7f82fc1760af) (lf 0x7e83c41da0ad) (lf 10201735192)) (node (lf 10805813401) (lf 0x1d00d80680324188088) (lf 2040053) (lf 0x7e02e80f803a)) (node (lf 0x7582ec15a0ab) (lf 22951804950) (lf 3424567) (lf 0x7582ec15a0ab))) (node (node (lf 630801) (lf 0x5f02dc14c096) (lf 0x74839c1c60a7) (lf 1187845)) (node (lf 0x230038010006402c008) (lf 13624713411) (lf 69826438291503) (lf 15704662122)) (node (lf 11342749859) (lf 14027432139) (lf 0xbf01fc0dc05e) (lf 0x7f03680fc05a)) (node (lf 12684992677) (lf 0xde06d834819409a) (lf 3195211) (lf 12684992677))) (node (node (lf 1302663) (lf 1548349) (lf 0x7c83a41920a9) (lf 15704342533)) (node (lf 0x6d82ec136093) (lf 1630279) (lf 0x7f83bc1ce0af) (lf 0x7802600e0018)) (node (lf 0x7382dc1520a7) (lf 14966989007) (lf 3326211) (lf 16644964464)) (node (lf 1450033) (lf 8523604059) (lf 3473751) (lf 1450033)))) (node (node (node (lf 1597603) (lf 1499315) (lf 0x7083781b00d0) (lf 3285391)) (node (lf 10403094675) (lf 69823216672815) (lf 7315742797) (lf 15435874311)) (node (lf 10671579287) (lf 0x74832418e0c5) (lf 0xf107703b01a00b0) (lf 0x7502d80d4036)) (node (lf 0xe80548298148088) (lf 0x70834419a0c9) (lf 3522841) (lf 0xe80548298148088))) (node (node (lf 1122439) (lf 0xf405e02c8148094) (lf 15772442819) (lf 3391869)) (node (lf 3691192343) (lf 0x1fc0bf05d02d815c09e) (lf 0xfc07683a81980ac) (lf 12215001142)) (node (lf 2617548835) (lf 0x6d83341960c3) (lf 16712106216) (lf 0x7303200cc048)) (node (lf 0x7582ec1560a3) (lf 0x7c83841b2099) (lf 3391803) (lf 0x7582ec1560a3))) (node (node (lf 1679505) (lf 33539064487979) (lf 0xe8073838818c0a6) (lf 11275378728)) (node (lf 0xa004c8258128088) (lf 15235342531) (lf 0x7883bc1d60af) (lf 2031761)) (node (lf 1368103) (lf 15906513101) (lf 0x17e03f81b80bc03e) (lf 16644833376)) (node (lf 3288719399) (lf 794701) (lf 3178833) (lf 3288719399))) (node (node (lf 1695903) (lf 12685107373) (lf 0xf807803a41900a8) (lf 2031749)) (node (lf 4093878293) (lf 6912811079) (lf 0x1fc0f007783a819c0ae) (lf 0x5b02a006c028)) (node (lf 0x7382dc15e0a7) (lf 16040714443) (lf 3482023) (lf 17047683198)) (node (lf 0x26003101700b0050010) (lf 0x70837c1b60cf) (lf 3490145) (lf 0x26003101700b0050010)))) (node (node (node (lf 172037) (lf 12550856883) (lf 0xe106f03601a00a0) (lf 3457393)) (node (lf 14161240211) (lf 12819325087) (lf 68727060930605) (lf 16107044871)) (node (lf 14966579351) (lf 0x7483641920c5) (lf 2007267) (lf 0x7f02d80fc036)) (node (lf 58827831877675) (lf 0x1e00d10670330190090) (lf 3227941) (lf 58827831877675))) (node (node (lf 40134926082057) (lf 0x26c03e01c00dc064026) (lf 0xb201b00c4024) (lf 3359103)) (node (lf 0x5b826412e093) (lf 0x5f02f01600a0) (lf 69826572574827) (lf 13422960712)) (node (lf 11476983971) (lf 0x75836c1960c3) (lf 2072701) (lf 0x7e03200f8048)) (node (lf 4094042157) (lf 1794139) (lf 3547567) (lf 4094042157))) (node (node (lf 0xcc0560270120084) (lf 0x27403e01d80c805401a) (lf 0x7883a41ce0c9) (lf 13422362629)) (node (lf 1269787) (lf 565315) (lf 0x7f83c41de0cf) (lf 17046839422)) (node (lf 56628540137507) (lf 6376005711) (lf 17114579134) (lf 0x7803980e0066)) (node (lf 11879702699) (lf 1024077) (lf 3391829) (lf 11879702699))) (node (node (lf 139273) (lf 16980091067) (lf 0x2d406e035818809402a) (lf 17046741118)) (node (lf 10537361557) (lf 0x67832418e0c3) (lf 62129856946257) (lf 0x7002a00c0028)) (node (lf 1384489) (lf 0x1dc0de068033c1940c6) (lf 3227913) (lf 1384489)) (node (lf 16174686383) (lf 0x7f83841be09f) (lf 3424613) (lf 16174686383))))) (node (node (node (node (lf 1335429) (lf 0x1e00b105702b0150090) (lf 0xfe06f836819c09e) (lf 3424615)) (node (lf 1319057) (lf 2072765) (lf 0xec07583881940aa) (lf 12214919222)) (node (lf 0xbc0500274134094) (lf 0xe6064031c184086) (lf 0x7883bc1d20d1) (lf 0x7e02a00f8028)) (node (lf 31338833158153) (lf 0x5400c00510270130090010) (lf 3326221) (lf 31338833158153))) (node (node (lf 1351813) (lf 12685041829) (lf 811075) (lf 3473779)) (node (lf 10537312403) (lf 17114325167) (lf 0x7e83b41d60cd) (lf 16912539772)) (node (lf 0x70828413e09d) (lf 0x1d00d00648318188088) (lf 1728691) (lf 0x7502e80d403a)) (node (lf 0x7582bc15a0ab) (lf 22817570836) (lf 3309873) (lf 0x7582bc15a0ab))) (node (node (lf 0x1900a8048022410c084) (lf 0x5f02dc1640a6) (lf 0x166037019c0c4046) (lf 3506559)) (node (lf 1253401) (lf 5033730115) (lf 69826438324327) (lf 15435874321)) (node (lf 3020234789) (lf 5436448837) (lf 16980476092) (lf 0x7803680e005a)) (node (lf 12684992683) (lf 0x6f036c1a409a) (lf 3457353) (lf 12684992683))) (node (node (lf 1302673) (lf 0xbe05e02ec16409a) (lf 0x7c83c41d20c9) (lf 15033475168)) (node (lf 0x5d827c136093) (lf 0x640314184084) (lf 0x7f83bc1d60cf) (lf 0x7002600c0018)) (node (lf 0x7382a414e0a3) (lf 7449862223) (lf 3195139) (lf 16644915306)) (node (lf 12819226791) (lf 6510338127) (lf 3359063) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 3691405331) (lf 0x70837c1b20a1) (lf 3391851)) (node (lf 1543675923) (lf 69823216705591) (lf 68727060930667) (lf 13422878792)) (node (lf 10805829787) (lf 0x1480248118088008) (lf 0xf107703b01d00d0) (lf 0x6d02d80b4036)) (node (lf 0x7482c41520a5) (lf 0x70834419e0c9) (lf 3260687) (lf 0x7482c41520a5))) (node (node (lf 188423) (lf 0x7a02f01640a4) (lf 15772475619) (lf 3187075)) (node (lf 1677910035) (lf 0x7f82fc17609f) (lf 0xfc07803b41d40cc) (lf 11274616849)) (node (lf 0x70828413a099) (lf 1663051) (lf 2072821) (lf 0x7f02e80fc03a)) (node (lf 0x5d82bc1560a3) (lf 0xab017808c016) (lf 3473719) (lf 0x5d82bc1560a3))) (node (node (lf 0x21804c0160070020004) (lf 0xbe05b82c814c096) (lf 0x7783a41ce0a7) (lf 1089553)) (node (lf 88520954929301) (lf 15235326147) (lf 0x7883bc1d60e7) (lf 16107044881)) (node (lf 11611185315) (lf 13758980293) (lf 0xbf01fc0dc03e) (lf 0x7303800cc060)) (node (lf 15906218149) (lf 794715) (lf 3244363) (lf 15906218149))) (node (node (lf 1433735) (lf 68723570860077) (lf 0xf807803a41cc0a8) (lf 15704563818)) (node (lf 0xba04f0270136092) (lf 4899528771) (lf 0x1fc0f007783a81cc0ce) (lf 16644243480)) (node (lf 0x5b82bc14e0a3) (lf 16040730831) (lf 3350935) (lf 0x7e03c00f8070)) (node (lf 62125695688749) (lf 6376087583) (lf 3490135) (lf 62125695688749)))) (node (node (node (lf 0xc2051024810c084) (lf 1532083) (lf 0xe106f03601a00a0) (lf 3375473)) (node (lf 14161191059) (lf 69823216672799) (lf 8389533805) (lf 15436144742)) (node (lf 12819095707) (lf 0x7483441920c7) (lf 0xf107703a01a00b0) (lf 0x7802d80e0036)) (node (lf 0xe805802a414c088) (lf 0x78834419a0c9) (lf 3211553) (lf 0xe805802a414c088))) (node (node (lf 1237127) (lf 0x7a02f0148094) (lf 15772442787) (lf 3416479)) (node (lf 3691175955) (lf 12819341473) (lf 0xfc07803b41980ac) (lf 12482723857)) (node (lf 11208532131) (lf 0x75836c19a0cb) (lf 16712106200) (lf 0x7503200d4048)) (node (lf 0xba05702b01560a2) (lf 0x7c8364192099) (lf 3440955) (lf 0xba05702b01560a2))) (node (node (lf 1417373) (lf 34638576115755) (lf 0xee074039c18c0a6) (lf 12214902838)) (node (lf 0xd804c8258128088) (lf 0x1c40d206503181880c3) (lf 0x7f83c41de0e7) (lf 16912449553)) (node (lf 56627600613411) (lf 15906480325) (lf 0x7f83bc1be0bf) (lf 0x7e03800f8060)) (node (lf 4228259887) (lf 1024097) (lf 3244369) (lf 4228259887))) (node (node (lf 1695919) (lf 16980091067) (lf 1925227) (lf 16912449541)) (node (lf 237589) (lf 6912794691) (lf 0x1fc0f0077839819c0ae) (lf 0x5d02a0074028)) (node (lf 0x16c0ae054029c144086) (lf 14966972615) (lf 3514795) (lf 0x7f03f00fc07c)) (node (lf 11879702701) (lf 0x7f83841be0db) (lf 3514795) (lf 11879702701)))) (node (node (node (lf 303109) (lf 12282388643) (lf 0x7083601a00a0) (lf 3482023)) (node (lf 1220629) (lf 17114325179) (lf 8389501005) (lf 16107233392)) (node (lf 14966841503) (lf 0x74832418a089) (lf 2007251) (lf 0x6402e809003a)) (node (lf 58827831894059) (lf 0x1e00e00688338198090) (lf 3227943) (lf 58827831894059))) (node (node (lf 0x420050018008002400c004) (lf 0x26c03e01c00dc064016) (lf 0xb20188088024) (lf 3383707)) (node (lf 0x5b827c132097) (lf 12752224432) (lf 69826572574823) (lf 14630469649)) (node (lf 12013854883) (lf 0xda06703301960c2) (lf 0xbe01f40d803c) (lf 0x7f03200fc048)) (node (lf 4094009381) (lf 0x6f836c1a60cb) (lf 3162439) (lf 4094009381))) (node (node (lf 253969) (lf 0x5f82f417609b) (lf 0x7883a41ce0a9) (lf 13422862408)) (node (lf 32437673615379) (lf 598085) (lf 0x7f83c41de0af) (lf 0x5b026006c018)) (node (lf 56628540203047) (lf 7449747535) (lf 0x7f83b81bc0be) (lf 16644882534)) (node (lf 11879702695) (lf 1024029) (lf 3424597) (lf 11879702695))) (node (node (lf 270353) (lf 0x7e82f41760ad) (lf 0x7683ac1960ab) (lf 1187847)) (node (lf 12684861595) (lf 0x73832418e0c3) (lf 0x17003881b80d8050) (lf 0x7302a00cc028)) (node (lf 26940786663461) (lf 1712209) (lf 3178765) (lf 26940786663461)) (node (lf 11879686313) (lf 0x7f837c1b60cf) (lf 3457381) (lf 11879686313))))) (node (node (node (node (lf 1597573) (lf 1466419) (lf 1843297) (lf 3457383)) (node (lf 1450129) (lf 16980091053) (lf 0xee07583881940aa) (lf 12482723847)) (node (lf 2214846487) (lf 0xe6067031c184086) (lf 0x7883bc1d20b1) (lf 0x7f02a00fc028)) (node (lf 0x25003801800a404c008) (lf 0x5400e00600288138098010) (lf 3162383) (lf 0x25003801800a404c008))) (node (node (lf 1613957) (lf 12684927125) (lf 811043) (lf 3506547)) (node (lf 10537345173) (lf 17114325151) (lf 0x7e83b41d60ad) (lf 17046683655)) (node (lf 10805829785) (lf 0x1d00d80648318188088) (lf 0x7a03881a40b2) (lf 0x7802e80e003a)) (node (lf 0x5d82b41560a3) (lf 22952001606) (lf 3359031) (lf 0x5d82b41560a3))) (node (node (lf 237585) (lf 0x5f02dc164096) (lf 0x166037019c0c4026) (lf 1105925)) (node (lf 0xc805c02a009) (lf 6644359235) (lf 61030076833839) (lf 15436226662)) (node (lf 0x24802c0140094044004) (lf 663629) (lf 0x7e83d01d80bc) (lf 16644784218)) (node (lf 15906218155) (lf 0x6f036c19409a) (lf 3490121) (lf 15906218155))) (node (node (lf 1433745) (lf 0xbc05d82c815409a) (lf 0x7c83c41d20a9) (lf 15435874309)) (node (lf 0x6d827c136093) (lf 0x660314184084) (lf 0x7f83bc1d60af) (lf 0x7302600cc018)) (node (lf 0x5b82bc1520a7) (lf 14027448523) (lf 3219847) (lf 0x7e03a80f806a)) (node (lf 16040452263) (lf 8523620447) (lf 3408215) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 3959840803) (lf 0x70837c1a20a1) (lf 3441003)) (node (lf 3422724115) (lf 69823216705583) (lf 62129722712141) (lf 14630838362)) (node (lf 12819112095) (lf 0x148028012408c008) (lf 0xf107703b01d00b0) (lf 0x7002d80c0036)) (node (lf 0xb00548298148088) (lf 0x78834419e0c9) (lf 3326223) (lf 0xb00548298148088))) (node (node (lf 319495) (lf 0x7a02f0164094) (lf 15504007363) (lf 3219847)) (node (lf 30238650343447) (lf 0x7f82fc16e0af) (lf 0xfc07803b41d40ac) (lf 11275477032)) (node (lf 15100813469) (lf 0x29405a0270130096042) (lf 0x7c83d41d20d9) (lf 0x6d03200b4048)) (node (lf 0x7582bc1560a3) (lf 0x7c83841b20c9) (lf 3506487) (lf 0x7582bc1560a3))) (node (node (lf 1286289) (lf 31339772715033) (lf 0xee074039c1c40c6) (lf 1187973)) (node (lf 0x6c826412e095) (lf 13624729795) (lf 0x7f83c41de0eb) (lf 16107315312)) (node (lf 11611218085) (lf 15906480331) (lf 0xbf01fc0bc03e) (lf 0x7503800d4060)) (node (lf 15906349229) (lf 8389402715) (lf 3293515) (lf 15906349229))) (node (node (lf 1695879) (lf 0x13c01e80e805801c) (lf 0xf007483981900a8) (lf 16107217008)) (node (lf 0xda04f0270136092) (lf 5302198343) (lf 0x1fc0f007783a81cc0ae) (lf 0x7e02600f8018)) (node (lf 0x7382bc14e0a3) (lf 13893198023) (lf 3416479) (lf 0x7f03c00fc070)) (node (lf 62125695688745) (lf 8523604047) (lf 3342685) (lf 62125695688745)))) (node (node (node (lf 1089541) (lf 1466531) (lf 0x7083781b00a0) (lf 3408241)) (node (lf 10403111059) (lf 12819325111) (lf 7584194637) (lf 15704342535)) (node (lf 14966579355) (lf 0x6c83441920c5) (lf 0xf107603a01a00b0) (lf 16644489270)) (node (lf 0xe805802a4148088) (lf 0x7883841a20cd) (lf 3277089) (lf 0xe805802a4148088))) (node (node (lf 1368199) (lf 34638307680295) (lf 0xea073038c1840a2) (lf 3441021)) (node (lf 3691241495) (lf 12819243169) (lf 1957999) (lf 12483436602)) (node (lf 11476967587) (lf 0x6d833c1960c3) (lf 0x7c83d01d00d8) (lf 0x7803200e0048)) (node (lf 0xea05702b01560a2) (lf 0x700364190098) (lf 3277117) (lf 0xea05702b01560a2))) (node (node (lf 1679517) (lf 0x27403e01e00ec06402a) (lf 0xee073838818c0a6) (lf 12482723845)) (node (lf 0xd8050026412c088) (lf 1613893) (lf 0x7883bc1ce0cf) (lf 16912621692)) (node (lf 56628003282983) (lf 0xec06803341940c4) (lf 17114710238) (lf 0x7f03800fc060)) (node (lf 4228243495) (lf 794653) (lf 3342673) (lf 4228243495))) (node (node (lf 0xce0570278120086) (lf 12685107373) (lf 0x2d406e03601ac0c404a) (lf 16912523388)) (node (lf 499741) (lf 6912860231) (lf 0x1fc0ef075039819c0ae) (lf 0x6402a0090028)) (node (lf 0x1cc0ae054029c144086) (lf 16040714439) (lf 3383707) (lf 0x1cc0ae054029c144086)) (node (lf 11879702697) (lf 0x70837c1b609f) (lf 3375461) (lf 11879702697)))) (node (node (node (lf 565253) (lf 12282388627) (lf 1859683) (lf 3359091)) (node (lf 1677893651) (lf 12819292335) (lf 8389500973) (lf 2031623)) (node (lf 1318945) (lf 0x7483641a20c9) (lf 2007219) (lf 0x6d02e80b403a)) (node (lf 58827831861283) (lf 0x1e00e00688338190090) (lf 3457321) (lf 58827831861283))) (node (node (lf 0x6482a4132089) (lf 0x26c03801b80c804c016) (lf 0x1640360188088024) (lf 3408255)) (node (lf 0x5b827c12e093) (lf 12752224416) (lf 62129856897071) (lf 14630920282)) (node (lf 0x1c40b205502981480a3) (lf 0xea06703301960c2) (lf 16980541676) (lf 0x7003680c005a)) (node (lf 7315234853) (lf 0x6f836c1a609b) (lf 3375433) (lf 7315234853))) (node (node (lf 385041) (lf 0x5f82ec16609b) (lf 0x7c83a41ce0c9) (lf 14630469637)) (node (lf 0x6d827c13a09b) (lf 630853) (lf 0x7f83bc1d60e7) (lf 0x5d0260074018)) (node (lf 0x4980cc02e014009c044006) (lf 5302214727) (lf 0x7f83b81bc0be) (lf 0x7e03980f8066)) (node (lf 12819243183) (lf 0x2b807c030016809801c) (lf 3473749) (lf 12819243183))) (node (node (lf 401425) (lf 0x7e82f417609d) (lf 0xee07603ac1c40ca) (lf 1105937)) (node (lf 10805813397) (lf 0x73833c1920c7) (lf 0x17003881b80d8030) (lf 0x7502a00d4028)) (node (lf 31338833174565) (lf 62127843434569) (lf 3195149) (lf 31338833174565)) (node (lf 0x7882c415a0a9) (lf 0x7f837c1b609f) (lf 3506533) (lf 0x7882c415a0a9))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa3bbc16b08a5 0x18da3bcc2cd0596 0x162403145718ae2 0x159431785888ef7) (w 0x5743bec00100c6 0xcdc16a415b82b6 0x1dfe16e873082bb 0x1dda3c0c28d0a99)) (q (w 0x9c413247778a46 0x129402d4783842a 0x18f42d344a5894e 0x1584316857c894f) (w 0x22d3c001009a 0x12e422347858ac2 0x15fe2b3857e8f0f 0x16262c48789809a))) (q (q (w 0x121c0e7834f00b5 0xed4398478b8902 0x8f23c6c2f30dca 0x15cc2fe478f8166) (w 0x10e23c9c4390f23 0x3ac1e2479585b6 0x1e6630e86068f2f 0x1e6e05b80b502b5)) (q (w 0x98a3cec4db0aad 0x1d323cfc5430a3e 0x7a403b47a18972 0x182e31e860a8f47) (w 0x1e96211849108ed 0x114a3d3c52b0a4d 0x11e23d4c16508c2 0x121a3d5c4230916)))) (q (q (q (w 0xddc3d147ad8366 0x159421280008f47 0xecc29a45678ace 0x1ec6210843a8f5f) (w 0x18023d9c2dd0879 0xa142a047b58c7a 0x9223dcc52d0f6f 0xa1416147bb8426)) (q (w 0x1efe31586408f7b 0x1f0e2a987c18bd2 0xbdc1d383650889 0x171e2ba85c686cb) (w 0x16c23e2c2070a31 0x14a429945b18aee 0x1676314859c8f8f 0x18ea3e4c4210879))) (q (q (w 0x14ac29b47cb8c7a 0x1f3e31a85da8f9b 0xe942fe861d0bbd 0x15d62ba85e08bfb) (w 0x652143c28700b5 0x80c16145e18406 0x1f4e10982468fa3 0x1e0a3eac56f0c05)) (q (w 0x18d431947d7853a 0x1f6e26a85588fb3 0x167a3eec4610a65 0x185427f45738ae6) (w 0xb022cfc63b0aee 0x13042a547df8406 0x1f8e10a82648fc3 0x15323e6c46b0f99))))) (q (q (q (q (w 0x17d42c847bf8f7e 0x1f96255805a8b23 0x14d23f3c6350bf1 0xd742a547e98a56) (w 0x1fae0f2807686bb 0x155a3f6c16b0f75 0xf9c2a747ef89d2 0x1fce0b584508fe3)) (q (w 0x1fd621084bd088d 0x8b411882830151 0x1fe621084488fef 0x1f923fdc4210889) (w 0x743e447e58952 0x17f43d947c9803e 0x15dc2fb843c8ffb 0x17da3ffc54d0c76))) (q (q (w 0x13242a548018f96 0x201614285429007 0x163a403c3830621 0x8b22b6c0630ada) (w 0xd722c7c21504e2 0x125429e435d86b6 0x202e17984449013 0xe2c1ab480d8852)) (q (w 0x203e3da85f68717 0x17a2408c63d0bc9 0x1f041d345e98c56 0x204e1f387f10f83) (w 0x1122267c4cf0aad 0x14ca40ac5770c02 0x17941d348178a56 0xa343f848198aee)))) (q (q (q (w 0x206e09880d68fe3 0xaf22e2c61d0b89 0xbfc227481d8406 0x2086142822e903f) (w 0x1462411c2a30ab5 0x1452412c5770c3e 0x150a413c37306ce 0x12ac254805b0512)) (q (w 0x12cc28b44ab8a7e 0x20a602880530112 0x20ae26c816f08a1 0x8c2143c289050d) (w 0xd34173482d826a 0x18b42e4482f8596 0x20c628b86ce8b93 0x1e12419c2f3074d))) (q (q (w 0x17f421c47858ac6 0x20de29586d2906b 0x1b0a41cc2dd0871 0xf8420c483b87aa) (w 0x20fe3108518907b 0x20e2420c57d0099 0x11a40cb48438916 0x1122422c0870106)) (q (w 0xa8c2ac484785e6 0x212e16e86ba9093 0x1b2c2118439108a 0x1b4a422c5f90282) (w 0x2114244851708ce 0xcba28bc089010e 0xd0e23d84790686 0x21c041846b032d)))))) (q (q (q (q (q (w 0x50421c86d31096 0x145c367848b0bf2 0xeaa23dc6cb0846 0x162403145178166) (w 0x159631785648b13 0x108c422c48b0871 0x2136135822c9097 0x14f2427c2090a31)) (q (w 0x122c41848518922 0x20c604480870912 0x1f141d2809d0461 0xb7c21c48538846) (w 0x1122249c4230926 0x84428c485582b2 0xb6c13d80010d6e 0x158c2b08853045a))) (q (q (w 0xf5c36b804d0afa 0x19f4325807907aa 0x9ee0a084230f8a 0x2a4119826b10a1) (w 0x158c2b080010116 0xec41ee804d0afa 0x10e441c82db0d76 0x1e4027864f0922)) (q (w 0x124c211867d0c96 0xa1436b404f8d86 0x1f1413d822d009e 0x1b2c21188370926) (w 0x18842fc85db0282 0x1abc0a181450c66 0xbb4186404f88f6 0x1314223407985b2)))) (q (q (q (w 0x8ce1c185028117 0x17ea13dc2130459 0x1e1c36342d98ae2 0x54c23384610d9e) (w 0x21c041818f032e 0x124e0be84fe88f7 0x1abc21184b9088e 0x1aca2b0c6c70922)) (q (w 0x13dc22382a302b2 0x15843678513096e 0x21c03480670d8e 0x180c36584230112) (w 0x1abc027856f0c2e 0x8ec0c184fe8ac3 0x153436d41838412 0x124c0c186b30546))) (q (q (w 0xb7440341838516 0x93c35583b30d86 0x2cc3554185830a 0x5f411986c30766) (w 0x8240c2823b047a 0x12ec36d82a30d66 0x117c36786bb0306 0x12cc248856108b2)) (q (w 0xb04142828b0dae 0x21402980510586 0x185c2e085a9010e 0x1abc2c786b70c7e) (w 0x15bc30186d308f6 0x20dc0a08423009e 0xf9c2a5404f8d96 0x14ca0c1c4bb02fb))))) (q (q (q (q (w 0x13e41b86d3009e 0x1b6a0c2c2d910a1 0x1112119c6cf0306 0x1586179847b898a) (w 0x15dc2b1c5f70875 0x10dc293456f8c76 0x20e416e85fc8ae3 0x12ec2b7854a8afb)) (q (w 0x17e60b884568bb7 0x158622c85610d8d 0x116425b880b0d8d 0x22404388290a26) (w 0x14425986cb0846 0x12dc2ab464b80a6 0xe9c22283e10c9f 0x1b2c21185e50c02))) (q (q (w 0x13dc289467d85e6 0x19c244883108b2 0x1b2c044808700d2 0x108c24585da89ef) (w 0x1ade1d180ec8bb7 0x14fa3e2c4bb0a95 0x14c02884b18962 0x19f43634807906e)) (q (w 0x201c23284590d76 0x1aea33ec5f70aee 0x122c36784650f66 0x1b2c211867d0876) (w 0x192c35d467d809e 0xfd420c464b88ca 0xf541e886c30d7e 0x19f436b8089010a)))) (q (q (q (w 0x12ec41e854a8cfb 0x192c11986cf0d86 0x17dc2bb86010c76 0x21436b84910876) (w 0x1b2c02784230112 0x12c2119c67d0db6 0x17dc2bb86010ac2 0x1441d786bb0f66)) (q (w 0x1b2c211883700a6 0x8cc33e86db009e 0x10ec407856080a3 0x1b3c23284f70d76) (w 0x14436183e70bb6 0x1b2c211867d0db6 0x12dc0be4051809e 0x17dc2bb863b0a2a))) (q (q (w 0x176c36788310876 0x108c044808707ce 0x1b6c3658051009e 0x8ce3e986b280a7) (w 0xea414582390156 0x106425b83e10aa6 0x22404380850a2a 0x2cc14582328473)) (q (w 0x20f41d485530156 0x146411c86cf0976 0x15dc2f2861f0c76 0x1aac35d87b30bee) (w 0x14c36183b3075e 0x108c04480850db6 0x13e028804f0d96 0xea2028c5290a7d))))))) (q (q (q (q (q (q (w 0xb3419240538166 0x18d4310423385a6 0xb4e42782398bce 0x12c60078011086d) (w 0x13de2f685f50b5d 0x158604380850f79 0x18122bbc42d08fd 0x179632085db8c56)) (q (w 0x18822d5c62b0b55 0x56428c84470faa 0x18860ac84468c3f 0x149a325c4bd0a95) (w 0x10d43d6467d8962 0x12e421484448d97 0x18f631e86148f5b 0x1ef627e863b8c76))) (q (q (w 0x144a2f9c5f50be5 0x165c09047d5896e 0x1636031858d0c26 0x165e30e86070889) (w 0xbcc303c3a70bd6 0x162e2c58062900f 0x152a27bc4f70479 0x12f417988298f82)) (q (w 0x20de17987fa9063 0xc2a41ec2190a4d 0x186a429c2f30706 0xa2c122461b8c3a) (w 0x21663cc85ea90af 0x120242dc28b0a99 0x125441c485d896e 0x137c2ab48398842)))) (q (q (q (w 0x218604c80ec90bf 0x190a2e1c62b0b85 0x18ac2fd45978b2e 0x218e10d85268bf7) (w 0xe9a2eec62b0bb9 0x10e2432c5190472 0xcfa407c445101e 0x1e4c31248678596)) (q (w 0x161e31685868f27 0x8e6427823900a5 0x213e21084230eb1 0x150a434c6a100ed) (w 0x1e4c28c486b84ea 0x14ca436c2dd0f27 0xa942ac486f88ce 0x1374155855890e3))) (q (q (w 0x1fae01b87ea90e7 0x91a41fc635107d 0x13f243ac2a1017a 0x21de1c184b9091a) (w 0x153a302c7bf0c09 0x9623dfc29507e2 0x91212cc209051a 0x18b42de487982d6)) (q (w 0x19f604d867c8b7b 0x12b62568059095d 0x9a413180fd0f15 0x54c055824a895f) (w 0x21ee21084468f17 0x180243ec3990a29 0x9ac29e46018c7a 0x21fe13582bc8c7b))))) (q (q (q (q (w 0x98a440c21504c5 0x14ac2c748838366 0x4f409d8262910b 0x222601f80d2910f) (w 0x168a2a0c2750a81 0x15fe0f9804d0afe 0x5f22b2c5650001 0x14520bec3830f7a)) (q (w 0x14f22d1c50f06a6 0x18cc404488b891a 0xfac1d346338c6a 0x22361f0855a9013) (w 0x18a447c3f50ab5 0x128c02d40638b0e 0x18d430645878942 0x224601f80d88c1b))) (q (q (w 0x11fa308c61d0c21 0x187619c842d09c2 0xf0a449c5290a81 0x4c41dc48958a3a) (w 0xc8a44bc4190826 0xce41e148998712 0x227601f80d69137 0x227e0a5814f036d)) (q (w 0x219a417c027105d 0x940a84867869a 0xba601382e882a3 0xb9a171c02705c5) (w 0xdc0bb42e7804e 0x5e601b817882ef 0x5d2061c0350185 0xd40604175806e)))) (q (q (q (w 0x1e8e01c87a28183 0x102021c0330085 0x21c10240418066 0x2a601180a8840b) (w 0xe721cdc0890735 0xcc022439d8112 0x9e01382e4808b 0xc0a172c0390609)) (q (w 0xe418343038072 0xc1e044839e860b 0xf21c3c081070d 0x10c43d4403d8032) (w 0xe160408384873f 0x57a17cc03105f1 0x740a3415f805e 0x7ce03f81f2828f))) (q (q (w 0x482091c07d0245 0x10c4415412180fa 0x20ae295886e8f53 0x2032450c52d1009) (w 0x874416480d8972 0x19f604c867c905b 0x1e6a0adc02f02b5 0x1084407479b805a)) (q (w 0x228e211886c901f 0x22b4c5690001 0x160c02640018ad6 0x16062c0804c8ad7) (w 0x1462026c5850099 0x188c28c45838c4a 0x146631385188b0b 0x164a2f6c5f50bd9)))))) (q (q (q (q (q (w 0x18d42d945938b76 0x161631585848b67 0x16622d0c62d0b41 0x18bc2e545998c5e) (w 0x15ee314857a8b77 0x15a22cdc6290b35 0x184c2b545698c52 0x172e2f885ce8ad7)) (q (w 0x132000c5b90001 0xd400a404d8b72 0x1be0378014806b 0x522dcc6470029) (w 0xcc00a40298052 0xde01b80148067 0x5201cc0390029 0x1b400a406b80d6))) (q (q (w 0x173e33f801480db 0x522f8c68f0029 0x1a0c00a45f58d12 0x188e34a80148c27) (w 0x52312c6810029 0x1a6400a46278d1a 0x18ae35480148c53 0x52316c6a10029)) (q (w 0x1a9400a462f8d22 0x191e34280148c6b 0x1da00ac69d0029 0x2c03b40098012) (w 0x3600680768017 0xf603d802b0079 0x102021c0210085 0x8402240418042)))) (q (q (q (w 0x1de00b85b8808b 0xca014c6490051 0x19342e740338042 0x173e33085f08b73) (w 0x184a2f8c6590be9 0x19a431145f58ca6 0x188e32886248c27 0x18a2312c65d0c4d)) (q (w 0x19ec31546278cda 0x18ae339862c8c53 0x18d2316c6650c5d 0x1954323462f8cee) (w 0x5633780148c6b 0x121a323c1450f61 0x14da0e3c47f038e 0x72c0a8466188be))) (q (q (w 0x12d2336c231045e 0x115a337c47f038e 0x8d233bc039006e 0x3b233fc0250046) (w 0xf3c316468180ae 0x70424046838b9e 0x1b8c059870c8d0b 0x11604180448d13)) (q (w 0x8bc11a821702a1 0x1a363d0874e8107 0x100a347c11b0185 0x149a348c06f00d6) (w 0x8c234ac435042e 0x100a012c0250046 0xa342a7469980e2 0x125424887628d3b))))) (q (q (q (q (w 0x1a9621184388d43 0x124421c46a98c4e 0x1da2452c84f0f43 0x45c07648a78d4a) (w 0x22ae25c84769153 0x229e45384910ed1 0x22b63a783cf0e85 0x113a045c4290115)) (q (w 0x71c0da48af88b6 0x71e03a8371090e 0x22c60d985870901 0x4fa459c16f08ad) (w 0x1c4a45ac1e303ce 0x6cc25748b78922 0xdac1ba8328895f 0x22ee0d284829173))) (q (q (w 0x1d2a45ec2090475 0x1cfa45fc75707c6 0x22fe45f83e707d6 0x1a74460c83f0c7d) (w 0x231610e81769187 0x14fc2a182890949 0x2400585ce8513 0x230235fc6bf001a)) (q (w 0xa3c2c448c18412 0x7bc28048c78522 0x232e1bb83029193 0x201a466c28d0479) (w 0x172442048cf8852 0x23460ac808a8b93 0x5560ab81550ef9 0x1622469c2010a25)))) (q (q (q (w 0x153a46ac6c50d26 0xf4c3c448d78522 0x133422743d787ae 0x236e01d831091b3) (w 0x23760068009006d 0x237e21a81a90901 0x14ca470c2dd0881 0x108c3b248e388be)) (q (w 0x158e412856291cb 0x17da325c3e70c95 0xf9c1d448e7904a 0x159e213856691d3) (w 0xc321ebc3d70ef5 0x1f0440148eb85ba 0x119429c47c187de 0xed422f853891db))) (q (q (w 0x23c63cc858291df 0x1d72046c08d0751 0xb6429e48f3898a 0x23d6005862a85b3) (w 0x14f247bc00b0be9 0x233224fc26d093e 0xa3c3bd48cd8412 0x130c46442918522)) (q (w 0x23e608b83c89193 0xe061c0848f09f9 0x102a247c28d0f1d 0xf0a078c38301e2) (w 0x22a41e448f991f2 0xb1e16382f891f7 0x13fa17cc8110b7d 0x200a0f8c1f10936)))))))) (q (q (q (q (q (q (q (w 0xbc626482f10b2e 0x13262a786330c7d 0xb8a17cc2f90615 0x1ec2171c2cb069a) (w 0xd363fa84950926 0x124e136849b0a79 0x15322cbc429107d 0xb41d546338976)) (q (w 0x22420e48038062 0xb7442548fd810a 0xa3c261854c91ff 0x20403f8500851f) (w 0x240e04e83a49203 0x241642588010f89 0x152c3e284bd0eb1 0x23ae01d88ea920f))) (q (q (w 0x20a626082ef1051 0x362484c3eb0e91 0xc4435c490b8262 0xd2486c08100f6) (w 0x1e1a487c00b001a 0xbb41d547878852 0x8f40eb823e85db 0x2446085877a847f)) (q (w 0x10c4313491386c6 0x180427f4915885e 0x12540eb81d50fea 0x1e244894601897a) (w 0x74c07b857e922f 0x240427f81bd0692 0x1f243fa834d0a7a 0x1f6430d87b10872)))) (q (q (q (w 0x18fc32185fb0bb6 0x12f421084950c82 0xd1c2048384869b 0x240427e80630ba6) (w 0x1534300810b092a 0x152c1b182f30062 0x245a1a3c4bd069a 0x91435849178062)) (q (w 0x245c2c28207046e 0x54c1a480f7037a 0x10e43e487f50a7a 0x17ec2ed87d90f62) (w 0x12541a386190c2e 0x1804145854b0842 0x8de25e834d0a9a 0x10242eb82dd0709))) (q (q (w 0x3dc0de804d06ba 0x1ec429e890109fa 0xd243f387d90c32 0x203c30185db003e) (w 0xd342a58237088a 0x7e24a8421097a 0x215a11bc42d11b1 0x14741e2434782a6)) (q (w 0x2c004862c869b 0x1f9c30b435d8d86 0x9940e282688813 0x180641f85a8838b) (w 0xc123e4c3990839 0xbdc3be48578592 0x216422448d985ea 0x15425948598756))))) (q (q (q (q (w 0xa1433f44b380ae 0x147c402467f8a3e 0x18bc1ea8664922f 0xc0028007122e) (w 0xed423585368ccb 0x245e14e855a8a6f 0x5421088e71071 0x246600f861291cf)) (q (w 0x184a485c3b31215 0x194c3ee882b11ce 0xebc311865d049e 0x84c32a87e90766) (w 0x18bc33282070a3e 0xc00280070cfe 0x14642f685168ca7 0x1592473c42105e6))) (q (q (w 0x145c1d28913013e 0x15d411e823f00a6 0x17dc2ff84a71022 0x2cc3268649002e) (w 0xf842ad867a8acb 0x8f4029828b051a 0x196410384a71022 0x84c32a80b3042a)) (q (w 0x27c1ed85a6894f 0x11040a283a50142 0x1e4c21284270aca 0x11642fa8015092a) (w 0xb74473866908c2 0x1c00280170006 0x129c2ec864d0c92 0x14cc29a83af0cba)))) (q (q (q (w 0x194c33282070a3e 0x19fc31782130caa 0x5e0018005000e 0x8400b890b0ca1) (w 0x106200bc6650046 0x861be83e1023e 0x1e12011c9190029 0x1f5208fc425084e)) (q (w 0x111c24481eb06fa 0x1e6421c81870622 0x16b43f385730b8a 0x10840ac88bd0b52) (w 0x7ae0d88480830f 0x1400180170c55 0xa744474003800e 0x1e1f78828800b))) (q (q (w 0x5e25c84290c3d 0x921bec27104c5 0x156a001c52b0006 0xbcc28b402587f6) (w 0x961538024894f 0x9be2b585b704dd 0xcba2b2c0b70751 0xf6c42042c5858a)) (q (w 0xe0018672865f 0x2be14a80af0479 0x115a11fc23f0ef5 0x117c011429582ea) (w 0x15ae0f185588047 0xbbe1f782ef074d 0xea22b9c59d02bd 0x17b446d80cb0042)))))) (q (q (q (q (q (w 0x16b42d785c50b22 0xd641c340218076 0x16de106883e86b3 0x11fa30fc1e502ed) (w 0x11fa324c3c306f2 0xc92326c33909a2 0x15e401e465188be 0x194e1c8850c8af3)) (q (w 0x30232ac4c50a99 0x196612282490542 0xb0232ec0ed0789 0x7c00a466583ba) (w 0x19ce0f385588cd3 0xe9a33dc2f311d5 0x30233fc2f307c6 0xd6418647d58226))) (q (q (w 0x7aa1acc03b11b6 0x14e20f5c42d09c6 0xebc476482988ce 0x19861d7866091cf) (w 0x169a475c2a30495 0x244e0a2890b8286 0x191e3d886471215 0xd8e1d583630751)) (q (w 0x242e1cc845b0649 0x18d2144c0030511 0x19dc30949198f76 0x115a48dc4b7097a) (w 0x244248ec42d09be 0xc48d435b86b6 0x246e07e80ec9223 0x129248fc4211049)))) (q (q (q (w 0xc02d44a58006 0x12ae00184aa80b7 0x1f92143c003050d 0xc3fb47e58006) (w 0x161e00185868fef 0xe233bc0030ced 0xc01b40398006 0x1be001806e806f)) (q (w 0x1aa01ac0030069 0xc348406b8006 0x1b6001806c8d23 0x22c2257c003095d) (w 0xc46e48b18006 0xe001890e91bb 0x243e11880950fed 0x8f40ac80b30dcd))) (q (q (w 0x149432c423b8476 0x3400486228cb3 0x8aa490c6ab0016 0x18d2115c2350a3e) (w 0x1acc0058009001a 0x1ace2758870846b 0xaf2491c2a70ab5 0x9fc3f249258402)) (q (w 0x16a3f2c5430a7e 0x9e402d4927839e 0x40c493492984ee 0x1212081c231045a) (w 0x4405449278366 0x92430f82469257 0x5440c482ba8c3f 0x98c132813b01f2))))) (q (q (q (q (w 0x15414b822b048a 0x24b407d8782925b 0x215c195492d852e 0x244061432b8652) (w 0x1f4a42bc0d901ae 0x221c0ba492f8156 0x20fc2d4878e9263 0x24d610488f09267)) (q (w 0x203a49bc7e70bcd 0x102421c493985e6 0x24ee1c182dd09fa 0xb9a49ec0eb0791) (w 0x504426493f859a 0x25061f08806909b 0x1b0c1fa83d10d7d 0x19c032806907aa))) (q (q (w 0x19e248843a80cb 0x1b5a034c0eb04cd 0x2443fb45618ac2 0xcec1e146c38462) (w 0x1e5e1d187969287 0x126c29e81bb09fd 0x2c41f883a88377 0x130c149854c8163)) (q (w 0x126e1d085268527 0xb04135828b0991 0x21420c83e10586 0x228436b8089010e) (w 0x116411b804e8993 0xebc35d88330d8e 0x17a41d382eb0da6 0x132436788fd0c82)))) (q (q (q (w 0x224042841907c2 0x20642df404f8a92 0x1abc363867b05e6 0xebc23384590d76) (w 0x12dc28a86d30d56 0x10641f0804f0a96 0x21c04284c90d9e 0x1062027c8fd0112)) (q (w 0x1b5c044808500ca 0x13e02786db1142 0x19612388c50495 0x13c47e83b30da5) (w 0x21600780ec809f 0x542043c3eb1065 0x213421d4089826a 0x1326248842310a2))) (q (q (w 0x20ea355c2130489 0x1542027c561009e 0x75c43d45618bca 0x1f720ebc4cb0a9a) (w 0x17ec42146af8a56 0x122c27e86190846 0x4cc21d46bb8706 0x14ac4714133884e)) (q (w 0x1b3e109866c8d8f 0x1202369c29d0ab1 0x27411546d78366 0x206629685408db7) (w 0x5d241dc13702a1 0x3c30f413d827a 0x5d610987f70d86 0x8ba1ebc4bf07ad))))))) (q (q (q (q (q (q (w 0x164c2f14843813a 0x178e47487748b27 0x1faa426c00b11b9 0x2c33b47eb809e) (w 0x23160278009001a 0x23123eac0970fa9 0x34309481f903e 0x2376027800b0012)) (q (w 0x249a471c42d1229 0x10c445948fd886a 0xd6e040835a9167 0x71a23dc42908f5) (w 0x199c46a41c786f2 0x1f603e858c91ab 0x23620aac02f02a9 0x74489458d8062))) (q (q (w 0x13b403a84ee91b3 0x13be23a88a489db 0x79c426c04f1099 0x244e01f8194914b) (w 0x1e8a48ac03f032d 0xd4417349278232 0xc144a2c3270652 0x34004862e928f)) (q (w 0x106a4a4c04f0016 0x7a4278441b8262 0xe0c17c88329297 0x252217cc2f305ba) (w 0x7a4272894d854e 0x21c24a7c55b0aae 0x23c43d6487189ce 0x254641783c28f5b)))) (q (q (q (w 0xd9e1b3834b0739 0xf4439f49538786 0x24001495587aa 0x25c0764003809e) (w 0x256624a872692af 0x1e824adc2dd1271 0x131440747a18846 0x1e924aec2f3101f)) (q (w 0x18fc2a9495f865a 0x5940c94961907e 0x258e0b3824482cb 0x103c09785870a25) (w 0x824120440f809e 0x82427b4965851a 0x82441f44f7851a 0x244e234891292cf))) (q (q (w 0x255a4b4c0e304cd 0x13ac2af49578226 0x16c06f83c48abf 0xcf24b5c04f066a) (w 0x192a19ec36f059e 0xa22325c7990c86 0x7840da4289809e 0x25b623f8483086a)) (q (w 0x2c004800d0be1 0x78c0da496f809e 0x1fd24b8c48508fe 0x21ea2b0c4bd0ac2) (w 0x19b22a8c5510bca 0x87c00787bb0122 0x114c493845092e7 0x23da493c04f0492))))) (q (q (q (q (w 0xf1a47bc04f001a 0x9f412e805b066a 0x10213ec04f04fe 0x117c1928321076a) (w 0x29c041427f809e 0x73c0e6822a8643 0x24a60278928839f 0x13c1fe83ff10d1)) (q (w 0x13c00688f490d3 0x19e211806691eb 0x34005803908a9 0x25d6027884d0012) (w 0x16a252c04f0949 0x13c3d1405b809e 0x10e02780428f47 0x12aa020c04f0081))) (q (q (w 0x13c14344ab809e 0x161e0278586850f 0x22006c04f0019 0x13c0054009809e) (w 0x12be02784ae8017 0x1f92458c04f1161 0x13c08147e5809e 0x13442698008809f)) (q (w 0x25de17988648207 0x2a4bcc4eb0ab1 0x6bc005497b854a 0x16141298478835f) (w 0x94e320863f0c1a 0x232e22888cb08a5 0x149a143c4a9050d 0x58c01b44a98a52)))) (q (q (q (w 0xed4237497d8cb2 0x184a4bfc8170fd2 0x16a4c0c3a10746 0xf141e180e3066a) (w 0xa0c140805a9307 0x233e26288ce930b 0x8aa4b5c3f712d5 0x14b4410498782a2)) (q (w 0x7260e482049043 0x207e2288173103d 0x2a44c4c05502a1 0x10bc01a498b8fee) (w 0x84c4b1498d8862 0x263e109887892c7 0x16024c8c33b12e1 0x136400145818b36))) (q (q (w 0x1384001459b89ae 0xc124499389c6 0xa843f58213053e 0x240068628932b) (w 0xa1e1438542932f 0x114a43cc92710f1 0xcec23f4999914a 0x26760fb818e9337)) (q (w 0x1dde23182fd0eed 0x18d24cfc4dd0ab1 0xc9231ac431085e 0x53c11549a1905e) (w 0x5960a581649347 0xb84192834b05a9 0x80c22e8194934b 0x26a614f82c0934f)))))) (q (q (q (q (q (w 0x265a3d6c4290f59 0xe844a149978016 0x26ae1e887409287 0x108c3c949ad8ebe) (w 0x25c06149af8916 0x24a44b440978226 0x1204250858712d3 0x238c30949b1842a)) (q (w 0x244648884bd0976 0x9c1a8831306f5 0x9742a349b385ce 0x26d61e183c70a3a) (w 0x26d64da833105cd 0x229a4dbc0a90455 0x177c3e587910a9e 0x240c06a49b98bb2))) (q (q (w 0x1d9a481c9b9136e 0x26e63b68775120a 0x5c434785451206 0x884007828b027e) (w 0xe924ddc43107c2 0x4d422b48439086 0x1d424ddc4311376 0x1a3c48149bd87aa)) (q (w 0x8b428d813f02c6 0x1a3e1f0800f0516 0x1a3a481c3d50ea5 0x26e4236814b0442) (w 0x9744dd854507c2 0xf0c1e4837904c2 0x15d4421468f91fa 0x1a8422048438bfe)))) (q (q (q (w 0x4fc0a087711086 0x98412e84ed089a 0x8844da83c71366 0x1a3c28e852111fa) (w 0x15c18d831d0626 0x20bc009802705ce 0x99a226c2d7053a 0x240c4dc484384e2)) (q (w 0x11341f083f30a82 0xc74189868f0a3a 0x9c02b88fd0636 0x4c16b82e7105e) (w 0x12ec0be431d853a 0x1136400843882fb 0xf9c3a945418a9e 0x23f4276837a8d1f))) (q (q (w 0x26ee1ea8756936b 0x26ea4dfc9030ee1 0xf84350828b0a82 0x20040c14541909e) (w 0x1d9c3aa848b0872 0x1504449876d0eea 0x117c4da83f3109e 0x9c1a888fd0626)) (q (w 0x4c16b82e7105e 0x1cda0c1c31d053a 0x203218ec75b05e6 0x1d9c3aa875f0c96) (w 0x10c429345418eea 0x1dbc1f387508c97 0x26d61f3874c9127 0xf9c3aa49c1803e))))) (q (q (q (q (w 0xc7440749c38eea 0x1a843b7875b0ec6 0x229c2048876901f 0x1d5c39e87690ec2) (w 0x102422689068813 0x21de42786a1101e 0x150639d85410ed9 0x19042fd84ef0ec9)) (q (w 0x20643b987710a9e 0xa2c1e183e107fa 0x136c4d9490791fa 0x1ffc3b949c587fa) (w 0x26cc25b858f0282 0x147447e884f0516 0xb5c013845b120e 0x4c0c1882f138a))) (q (q (w 0x163c09b88428fff 0x241c28e87ff077e 0xb5c417802708b6 0x1ffe0c182210026) (w 0x9a421c9bb0ee9 0x60c00987ff08ca 0x1ffe47987648307 0x1dc432a880109dd)) (q (w 0x1dc2479c7650eba 0x153a483c7650f42 0xff41e349b38c82 0x147429f89be938b) (w 0x3b41e383c907e6 0x3c00982e700ae 0x271e0c18073105e 0x271c1e4851d0a69)))) (q (q (q (w 0x9c02b831b01da 0x4c00782e7105e 0x8b20c1c18300e6 0x10a422349c7930a) (w 0x212e42587669393 0x1db24e5c6a10871 0x1cf2425c9cb1096 0x3b2423c761108e)) (q (w 0x7c39349cb81f6 0x47408a83c6939b 0x273e0098026822b 0xa2c479c8f30ee5) (w 0x147445987e90a7e 0x7a423f897b0792 0x15c007800b01da 0xb5c173882f022a))) (q (q (w 0x273c189831b0026 0x784240497b8306 0x23ec1e149cf83d2 0x1484173882f00ae) (w 0x25ee009800f12f6 0x5642fb87b50f0d 0x1da43b7871b114e 0x274638387750ec2)) (q (w 0x3a44e9c2990015 0x9741e449d5878e 0x1d9c245876c93af 0x17ec42549d98d42) (w 0x2744425c54f0c82 0x4744e949db909e 0x25ec0c1882f13aa 0x4fe0d6813e8307))))))))) (q (q (q (q (q (q (q (q (w 0x9a4bdc9050ed9 0x144a189c3130592 0xd4417449d586a2 0x4434049dd8632) (w 0x1dd24efc02705d2 0x7c3b548a7914e 0x278e350853c93c3 0x27963b388450ed9)) (q (w 0x212e427884b1085 0x279e1d083a300d9 0x77c0f489dd0a25 0x5e104801693d3) (w 0x10bc03680930cd9 0x272a4f5c51b0a46 0x27ac22b49cb8126 0x118c0f281e90626))) (q (q (w 0xb5c479807113be 0x11ac4ed49eb8516 0xa7c4f589db88be 0xa2c16b89e9054a) (w 0xf244ef83c307c2 0x1c4417818313ce 0x1d94422876a93d3 0x1dcc2a786410bf6)) (q (w 0x151415a841c908b 0xc6c4f482a50806 0x279c1e483c313be 0x20bc0c1807500e2) (w 0xfcc4df42b593ba 0x2434082e693d3 0xf541ae4681801a 0x344a483f513d7)))) (q (q (q (w 0x1ba4f6c9c5078e 0xf0c4f7c3a10746 0x27b24f9c3fd13e3 0x27b641789f30d02) (w 0x27d601a80370491 0xf2429283a10746 0x14ac36749f7905e 0x27bc1e189e908d6)) (q (w 0x27dc4ef89cb0d02 0x20bc08a89ed0566 0x277e28e853e8d9f 0x4544f986810792) (w 0x84c41049ed905e 0xacc4fb89cb13f3 0x60c15a86cf13da 0x203215ac82f022a))) (q (q (w 0x1d8439e85f70f6a 0x1b3e3b4876f114e 0x1e1a453c2990569 0x23dc46e878782b2) (w 0x119422f846b002a 0x1aa42fb87b511ea 0x252401386270922 0x27cc11a800d0012)) (q (w 0x20bc08a82d70552 0xf0c1d0862a8553 0x23d2354c82f0f2e 0x1aa44f488f58012) (w 0x2212354c82f022a 0xba44f6c05902a2 0x1aa4232846713e7 0x27de0c182b5114e))))) (q (q (q (q (w 0x9c31780230c51 0x20bc3cb83c30742 0xb5c4ed80268047 0x118414a49db87c2) (w 0xfcc1bc884b052b 0xa5c4ed800d059a 0x1aa44fb802307c2 0x60c14582d70552)) (q (w 0xad441781150626 0x14744eb4023914e 0xad4011853f0a8a 0x13143af4023905e) (w 0x17ec48342a98ece 0xad63b9854f0c82 0x241229fc49112b9 0x1c94390872707ce))) (q (q (w 0x212e10982308d53 0x10263ba84090edd 0x1ba453c0750805 0x922482c8670596) (w 0x1bea483c2130d86 0x1d343a7870f0f0e 0x13cc46247878ea2 0x24f61d1893c92bb)) (q (w 0xf0a1b8c00906e2 0x25b2482c797120a 0x25c245dc1e91176 0xf24173852100b2) (w 0x275e4178681001a 0xde449f805912d9 0x275c4f783c3038e 0x71e41781151176)))) (q (q (q (w 0x1dcc3b889e10eb9 0x8c0c181c69177 0xe8c44d8008838f 0x14841308484927f) (w 0x1b24b6c3c3078e 0xf223bcc1e90ef2 0x11fc241852104c2 0x119422f84f484c3)) (q (w 0x9c037862b09eb 0x9842aa8379001a 0x45449e896d0ef2 0x71c0118183105e) (w 0x60e10487928047 0xaca0e3c5290a69 0x2614117426180ea 0x155610989c68567))) (q (q (w 0x1cec3af880d0ed9 0x1cc13047798ece 0x25b629684aa84c3 0x1d8a4e3c3f306f5) (w 0x1d624edc75b098a 0x276e4ed84bd0976 0x144a4f0c00901d9 0x267c43449f783f6)) (q (w 0x27ee01188698ab6 0x1ca438b828d11e5 0x1c4c45b86a491e7 0xa343d08724916f) (w 0xa3438c47a1916e 0x23cc3b949fd8e56 0x1d40bb824a93ff 0x255c08b800f0806)))))) (q (q (q (q (q (w 0x20bc1e480571152 0xb5c4ff4a0185ce 0x9c22d84691402 0x28064a889fb0046) (w 0x1a92126c1730499 0x1c5c248869d1002 0x280e39487650ee2 0x7ec28988a50495)) (q (w 0xf2402b895713c2 0xfdc1f9886705ce 0x9c18c845b13fe 0x8c16b89511402) (w 0x19f44544a0193f6 0x45c4e5467d8792 0x281e2968526940b 0x22a422d84b10132))) (q (q (w 0xb9c41783c900ae 0x2665008951004e 0x255c3b987d311e5 0x124441a48f3878e) (w 0x20b404e87650ee2 0x28064278691048a 0x91401a816d0005 0xfdc1f9816d848e)) (q (w 0x15c47989ff1402 0x27fe292824491e7 0x20bc22d84ab11e5 0x14941d182e7004e) (w 0xb5c4fd80990a3a 0x237c03540998046 0x11c426685768957 0x28141e442e385c6)))) (q (q (q (w 0x12ac02d45778786 0x6d206fc0df01ce 0x11fc241843513ee 0x6d6173882f00b2) (w 0x120621a81af0901 0x26417183190369 0x134400589d6836b 0x6d604c81b509a6)) (q (w 0x6d60da8469004d 0x6d60da882f11f1 0x6bc16081270fed 0x25c428384d1026e) (w 0x20bc02c847f090a 0x147429283a305ce 0x26401181b50a42 0x3c0a882308133))) (q (q (w 0x15dc47c88a910c2 0x15c02c83c30792 0x26fa0dac2e7105e 0xb8e41783c307ea) (w 0x1dcc4ed844d0a95 0x118c33e83c28633 0xb9c013882f00ae 0x120e0fb82bc889b)) (q (w 0x1c52255c8010f41 0x11340da4507803e 0x11361ea874e836b 0xf5414687d30e1d) (w 0x1dcc4dc86a9056a 0x280c28f824c856b 0x1dcc15a83f313c2 0xf2447c895707c2))))) (q (q (q (q (w 0xb9c41780570786 0x6d401182e305ae 0xad20dac09908da 0x20bc02b83c912ae) (w 0x25441f082d705ce 0x12ac2a5424d85c6 0x258c42789db108a 0x9c34084630ee6)) (q (w 0x219c1e482d71372 0xf8412683f707e6 0x8c0da82e312a2 0x10544df41b58132) (w 0x9361e380ed021a 0x5bc3b989ff1405 0xfdc1f9895d13ce 0x9341f089bf07ea))) (q (q (w 0x9361d1852108da 0xf1c20a810d01d9 0xf841fa8318821b 0x118c42789bf021a) (w 0x20bc02b831b049a 0xe8c173802713ba 0x8c16b89d9036a 0x6bc4b841b58132)) (q (w 0x20bc02c848511f2 0x936216861d05ce 0x23740058669132d 0x224215ac0091292) (w 0x1a7438843198256 0xfd44a844ab8e46 0x93612681b48a3f 0x187623f81e30909)))) (q (q (q (w 0x26fc28f824d1175 0xde41e340998132 0x1d32126c0ed035e 0xfdc086451f87aa) (w 0x12144b8824d137e 0x15c02c831b08fe 0xb9c01389dd105e 0x6d404c85210746)) (q (w 0x1edc28d8a068133 0x20bc02b83c910c2 0xd2086c09905ce 0xcd417341b58122) (w 0x43403988f910ce 0x23144598676821b 0x19a61048716849b 0x4322c0c581028d))) (q (q (w 0x279a04cc09913be 0x2192086c525116a 0xf544a4467d8412 0x1c4234ec35d0d03) (w 0x145a354c70b1066 0xc763758715063a 0x7423dbc0530dcd 0x19220fac1a503ea)) (q (w 0x44c1e346498672 0x1a3e34787728227 0x1c82089c11b0225 0x211a400c72b07aa) (w 0x123427f48458f32 0x2134001824a908f 0x113622687668497 0x1ce228fc51f0ebd))))))) (q (q (q (q (q (q (w 0x219e3ae8765119e 0x56421488450b05 0x1d84383871b0412 0xa422c72d0ed2) (w 0x214c39d48b3817a 0x214e3af876d0eaa 0x14941e488f910c1 0x22d64de876c90c3)) (q (w 0x264013831b0fd1 0x149c09c866c8133 0x9a09cc2131096 0xecc3f448cf88be) (w 0x5ce0b9824491bf 0x1b4037806b0569 0x203c4e0887691e7 0x1a62204c4090a82))) (q (q (w 0xfd4209454180ea 0x4fe09f800a8d33 0x21de09f81610569 0x255e07483f7078d) (w 0x271c43b851b0b1d 0x23cc47e814b09da 0x24f410a846d0d32 0x255c40c831313ba)) (q (w 0x26da34cc099105e 0x15c3e482710262 0x24f41738699004e 0xdf243bc099105e) (w 0x21dc10a8151026e 0x9c011869908d2 0x1a6617380590132 0x1a6404c8819137d)))) (q (q (q (w 0x1bc035869c8d33 0x6b41be469d80da 0x6160c284ee90ef 0x20bc49e88fd0c55) (w 0xfcc44a49718132 0x221c09b813f0b1e 0x9c413189570862 0x1b40db413f842a)) (q (w 0x25c41388263027e 0x8c417893d042a 0x1a6417380590132 0x1a661ea862c827f) (w 0x26440c813f137d 0x271c43b82b4827f 0x255c47988fd09da 0x24f440c8215111e))) (q (q (w 0x98c09b822c89db 0x1a74138852b042a 0x4fc232845f09da 0x206401389dd0626) (w 0x264011882f127a 0x26418d80268133 0x4fe31c89e28133 0x1dd2189c1b304d1)) (q (w 0x257218dc76d0976 0x13b6036806f00d6 0xde422b48198442 0x3a4134487786ea) (w 0xfcc4338842927b 0x6143b8486787c2 0x276c2a549578eca 0x1da40c2877492e3))))) (q (q (q (q (w 0xc4e1108312936f 0x2792441c2211105 0x18fc2fd87d913c6 0x26dc4ed854b0c82) (w 0x187400649b7909e 0x18761d088f90c92 0x68c0f189d500b5 0xdac1bc85128c93)) (q (w 0x98c13589569373 0x219c00681f90c92 0x85401182d708e2 0x7044dc800c90cf) (w 0x16c49482630346 0x8c10a886705c2 0x23e4166861d01c6 0x26416583a10792))) (q (q (w 0x86c09e887690cf 0x344dc81c104c6 0x192209ec013036e 0xb34131813d03b6) (w 0x219c22e821504e2 0xf2407188f90046 0xb2c166861d0742 0x68c440413d8132)) (q (w 0xb8424184728c93 0x34011864900b6 0x4f413880e313d2 0xb2c1d083c911f2) (w 0x2641d082e30132 0x4f413a8545027b 0x23e448d82be827b 0xf2400888a901f2)))) (q (q (q (w 0x4f4171c2cb0742 0x1d9a09ec0230132 0x4f41e144838846 0x4f604c82cb0742) (w 0x119c232801313e5 0x23ea2a2c099027a 0x151423282e900ae 0x441d082cb027a)) (q (w 0x70c0a845458132 0x854138858f04c6 0x76c15e458f8026 0x14ac2c741db84c6) (w 0x7dc43f89b68b1f 0xf8416b858f08c2 0x8c09e888f0a8a 0xfcc00682cd0c3a))) (q (q (w 0x2641d082cb11f2 0x85413881da8b1f 0x276442784388c93 0xb5c4b886410bf6) (w 0x4c16b829513a2 0x218a164c2cd0592 0xb2616682c90a56 0xb2423584610811)) (q (w 0xe8416b800d06f2 0x5f43aa42c987c2 0x1c3a0bec7670e76 0x229c16442d787aa) (w 0x1514166861d027a 0x26416583a111f2 0x192400642c98b1e 0x23e401182c907fa)))))) (q (q (q (q (q (w 0xb2604c82cb0742 0x5f64ec817d0ed9 0xb2404c802305c5 0xbcc1f3867c8047) (w 0x1cec3af87550e32 0x8c1e142c98e56 0xe84165813d00a2 0x117c17440238132)) (q (w 0x3407483ca8133 0x26140e8413d8742 0x1d7423d87648597 0xba6075878285c7) (w 0x1f8c13381e1036d 0x11ee19b800c8813 0x105a2a2c52504d1 0x222a18fc419063e))) (q (q (w 0xcb41e1458f8fb2 0x38c199805a865b 0x18761d083c50786 0x1cea034c22300d1) (w 0xff43ce467d85e6 0xdc61b887968f3b 0x99a3f1c3d50e61 0x260c1e3852508fa)) (q (w 0x1e2e145878a88fb 0xe1a433c3f10aa5 0xd16186830f068a 0x95c2a6819910b9) (w 0xd1212bc5b50c82 0xf121a2c56d0bae 0x20f430940e181c2 0x122412b43879302)))) (q (q (q (w 0x10ae215844484af 0x1c52197c3dd065d 0x1c922b6c7270f02 0x16a2dac723098a) (w 0x265412345d7872e 0x18fc129858e8c27 0x18344af83c284a7 0x1e9428e832c8b1f)) (q (w 0x1f9c3ec860d0992 0xcb4292858e865b 0xd7c2e482c4865b 0x1e941a481bd01ee) (w 0x17ec03384ef10a2 0x18fc30687d90c82 0xd8416243498a96 0xb7c24e843886bf))) (q (q (w 0x1dec1ee878886c3 0xec409887c8893b 0x70e0e1883a8993 0x1726250833506ad) (w 0xc7a3e4c1ab00b5 0x234a18fc05b025e 0x20ee1cc831f0946 0x55e0ab84cb10f5)) (q (w 0x1722265c1290585 0x1f2241ec4a10046 0x1f26132826301c6 0x23da1ecc3d9118d) (w 0x132c47a48518012 0x20ec10084d109a6 0xe6441e8985063e 0x23d426989f6863f))))) (q (q (q (q (w 0xe6418f83f707e6 0xc7e3b884711206 0x11c621a8221095d 0x11c431584331335) (w 0xb6c1ee8646895f 0x1f9c2db84ef06c2 0x124421088d10c06 0x22c1a386548997)) (q (w 0x84c19686030c7e 0x1d942658717098a 0x19c434f86d10eba 0xd1e3b8870307c2) (w 0xd242a585e505c5 0x1d9426286d10ce2 0xd1e1a382e38eba 0x25b41dd8771063e))) (q (q (w 0x4bc14182c2863f 0xc7c28585871206 0xeec3b883470ee2 0x53c0e8431f92da) (w 0x6ae13b81ff0356 0x1f4213bc3970b91 0x6ac494805b025e 0x16a1a3c02304ee)) (q (w 0x23f21a4c21512d2 0x40420c44cb866a 0x1f42080c0e308fa 0x4c4161447d8252) (w 0x8ac49f80a88a17 0x261423e850b03ea 0x53c0ff805500b2 0x6a40e841f587c2)))) (q (q (q (w 0x7d418f41498292 0x1a6414081488353 0x24fc0d282ca8293 0x5241d183c501ce) (w 0xc7c0ff8059029e 0xf840d489c31286 0xee4053823081cf 0x49406f8417069a)) (q (w 0x8c13b84690902 0x193410b814b1286 0x4b41dc40df886a 0x1414092c4130832) (w 0xe8c07040df81be 0x4c219899081c3 0x5260a086da825b 0x18aa06fc46901bd))) (q (q (w 0x9dc02d80df01c2 0x38625181aa81bf 0x69618f83470d1d 0x161c1ea81010ea5) (w 0xf8407081a50a12 0x161a070c771063e 0x37a080c509024a 0xf84073812d0046)) (q (w 0x1dc407083d50ea6 0xf543a98101063e 0x1dc418f846907c2 0x386248895a81bf) (w 0x1d743b284c50ee2 0xc7c234873901be 0x39e1cb883c81bf 0x40610189850579)))))))) (q (q (q (q (q (q (q (w 0xba4257412581ce 0x152c2a784b70516 0x19042f48832825b 0x10e4244812d034b) (w 0x1ce421082dd0fce 0x179c419412d88d2 0x11a439c812d0353 0xf640928752825b)) (q (w 0x1a7c338854f0516 0xd8424f81a50da2 0x1ce417887e70fb2 0x6a4210872908d2) (w 0x1dc42348739025a 0x49606f831f0eba 0xc3a096c9290f91 0x1ee040807b05e6))) (q (q (w 0x37c09282e30ee1 0xf9c39840df8776 0x6962968288824b 0x37a0d4c2dd1219) (w 0x53c0c740df92da 0x74600780a88357 0x17da0fac00d06b9 0x1adc1e342318c16)) (q (w 0x272c1a642778786 0x144c0e681cf009e 0x84c02c827706e6 0x7ec269840e809f) (w 0x73e0f08264839b 0x1dca165c22104cd 0x128426540df81be 0xba614c864885c7)))) (q (q (q (w 0xbc61d083a312f9 0x13602685ef07bd 0x1d420b0c1611339 0x37c45d430f803e) (w 0x3ac03740df9142 0xb142e585a4863f 0x21ec0e984fe868f 0x74e3cc861b097e)) (q (w 0xfd41aec12f0831 0x1374157855886c3 0xf663278836855f 0xf7e362807b0d71) (w 0x23d2207c2a5133d 0x161c32644138f3a 0xa9c152841288fb 0x104e06f886901be))) (q (q (w 0x2532240c1fd0575 0x2f43e944af854a 0x344f544bf8496 0x37a265c4e5054e) (w 0x3e413b45058aae 0x8d4104891e81f3 0x7a4153896f11ba 0x172621488aa8b4b)) (q (w 0x13c22e5c96b0785 0x7ca2f2c07300e2 0xdcc19f41f3868e 0x139c49188f4868f) (w 0x17be28280df09ca 0x13fc2e481b903e5 0xbdc0e982df0f62 0x1e4c2fb86150c1e))))) (q (q (q (q (w 0x20942c287ad0b06 0xeec41187170412 0x1084236817b01be 0x1ca428284b70eba) (w 0x1dac2f787650916 0x23c442a41b98826 0xe5c4c241d38412 0x60e16e818283e7)) (q (w 0x104e39987110922 0x189a026c0f50099 0x24006862501c2 0xa9c25788dd0016) (w 0x1d64209875e81c3 0x38207ac84f0e46 0x12dc3ce855b08ca 0x3860dc855709ba))) (q (q (w 0x1cc02b833104ed 0x1cd4262873c8827 0xadc027805a88db 0xe440398419025e) (w 0x13e070841304c2 0xbcc37f81d30e25 0x98623685b5098a 0x2342209c6051015)) (q (w 0x1cd438e870b126a 0x984209846d8dee 0x3d4209c84f108a 0xe92257c28b132a) (w 0x13c257404d809a 0x6e4232846701c2 0x1f9c16e87a0809f 0x11b44fe880b0c06)))) (q (q (q (w 0x213c209884504c2 0x914103883e84c3 0x21641d581530bce 0xbcc4278413925e) (w 0x54c46f890688db 0x19c04581410a56 0x20942cb85f70c06 0x2241408924895f)) (q (w 0x91429588df0d86 0x1cf42578207048e 0x226427846d0e6a 0x22439d82f30825) (w 0x19b2044c84f04c2 0x274122852b105a 0x12443c98835040e 0x1ccc3af80f505ba))) (q (q (w 0x13c42780890eb2 0x3840dc846708ca 0x1363e7804c809f 0xb744dd853f0899) (w 0x93c0c340898fc6 0x22207ac03b051a 0x6e4070804f08ca 0xaa44e18806830f)) (q (w 0x11940c387750e76 0x13c07081b9109e 0x180a027c04f0a3e 0x61e40580e1865a) (w 0x149c30f84330369 0x14ac34a82130272 0x84c4ca816c8273 0x1934284837a82db)))))) (q (q (q (q (q (w 0xb940b6833909a2 0x14841d183a110ea 0x14d41098139076e 0x5b6295846708ca) (w 0x108441f820905ad 0x179c1f3883284c3 0xbcc0e9426184c2 0x9840e9c6fb0e1e)) (q (w 0x11943f184670842 0x6e4400804f02da 0xb5e09a803684c3 0xe8c1d082e58cb2) (w 0x14ac09c855511be 0x2740a087fc86f7 0x104e16e822f045a 0x17643d981490749))) (q (q (w 0x104c10388250bee 0x1136210814985ba 0x215c236c119057d 0x12be09883b301ae) (w 0x259207ac2dd01e9 0x2cc10481590c02 0x113437086f70e16 0x14ac4c2837b095e)) (q (w 0x119c1bdc421008a 0x11360dc846501ce 0x137629589850291 0x1194073844d0e3a) (w 0x5d2226c4210372 0xecc1d183a105ca 0xb9629587e90272 0x986027844d04c1)))) (q (q (q (w 0x13c232816d0591 0x5b613084210372 0x119c0b680e706f5 0x6e4232872b009e) (w 0x133c421816d84c2 0x108426e4261809e 0x119439e826101ce 0x6e402784cf02da)) (q (w 0x8ea130c51f02db 0x1b9c12780b30042 0x95a11dc7230412 0x8ea12bc7930b0a) (w 0xb94388828d11be 0x119c37e872304c2 0xb7402784cf0ec2 0x6e40b684650e66))) (q (q (w 0x5b600f89bc809f 0x8ee027801f1169 0x9860a0809d1095 0x156c2ab82a50995) (w 0xdee104870a85cb 0xb9611d82e51375 0xf543a780e10f0d 0xb944118557096e)) (q (w 0x386027823b1376 0xf543a781870e61 0xb944278557096e 0x384235823b1376) (w 0x1eec38c40e18372 0x1fd431080ab02a6 0x19042f485db0bc6 0x1dd44e184bd0a96))))) (q (q (q (q (w 0x61e21087550eda 0x3840278705129e 0x20dc0df83d68477 0x1f9c3da87b30872) (w 0xf941f485c10b7e 0x1cec16e82f910a6 0x1db436a86a30cea 0x1c620dfc7550842)) (q (w 0x61c3b38823002e 0x6fc23587050476 0x6e4070872b0eda 0xebc3f44017809e) (w 0x61e4e6872c81c3 0x13c11dc0e108dd 0x9da172c1b9002e 0x15c02c83350b96))) (q (q (w 0x53c052805a87af 0x23cc1eb85550566 0xbc434a85270866 0x29629582130f5e) (w 0xf5c135852104ad 0x13740a4828d0412 0x1dbc39b871505ba 0x1c6a12bc4210a56)) (q (w 0x125400f873d0306 0x5c052842104ae 0x61c0dc82e508d6 0xc3dd4183809e) (w 0x189212bc2b1114a 0x242fb80151072 0x248c2d2800d0016 0x155c27384e504ae)))) (q (q (q (w 0xb942358183111e 0x60e00b81b9009e 0x95e39e82dd0d9d 0x7c39b82dd101d) (w 0x6e4172846b04ae 0x9da12bc183009e 0x252c1b6837306c2 0xac644785570bca)) (q (w 0x5c027818304ae 0x126424b804c8307 0xb7441b89390c06 0x134070873a809b) (w 0xeec3ba84bd009b 0x1b5433a84070372 0x13212bc04f0eda 0x1db412b8557096e))) (q (q (w 0x101c0c186750daa 0x13c0dc83bb002e 0x13616e873c802f 0xe6a0c1c16d1085) (w 0x5dc12242578696 0xb9610980710542 0xbc64ed84b90ed1 0xd863b684bd0ee9)) (q (w 0x60e421818302f9 0x294027823b0371 0x13c00b81b90a3e 0xe6e00b851e814b) (w 0x3c10b814b0fed 0x5c295838711be 0x1e4c20f89430372 0xb743ad84950412))))))) (q (q (q (q (q (q (w 0xe6c11d846b0e66 0x1c8c3af80a50e22 0x29600b81b9009e 0x5c027823b0a3d) (w 0x231c2a6423b8372 0x13f407b826d06fe 0x185c31f81850702 0x11ac399832d05ba)) (q (w 0x1b1434986670476 0x2943ac89db091a 0x13c3ad87610ebe 0x2960dc80170e46) (w 0x7a427282a711b9 0x147c44782b10aae 0x5e0528017009e 0x296294828700a1))) (q (q (w 0xbe200bc8a1002d 0x14a414440f787ce 0x1cc421081d2830b 0x3ec05441b98e42) (w 0x5c40b40938126 0x196416b87f6802f 0x3ee10983a30742 0x1d5a0e9c1cb00b5)) (q (w 0x8ee3aa874d061e 0x19720b6c16d1375 0x3444a834700ae 0x6fa143c51d0012) (w 0xb02158c75f076a 0x79c0f285150822 0x6540cb813502f2 0xebc29c42f98406)))) (q (q (q (w 0xcb61d98538861f 0x24ea1a3c48909f9 0x12c405443878916 0x84c07d8527045e) (w 0xe6e3db87108153 0xb121ddc84f107d 0x148408642c58682 0xd061a0835e821b)) (q (w 0x24b21afc4351161 0x10c42fc43d78426 0xbc622182f087cb 0x25ca0d5c1fd0355) (w 0x15419044118a56 0xad600682b48643 0x76a204c2150811 0x148c40c41db8532))) (q (q (w 0x3ee28e80fa889b 0xcf224bc2f70f81 0x78424389cf069e 0x4743f58457118a) (w 0xfd421683f90ab2 0xf5a0f0c4df0aae 0x13e4178427984f2 0xc86141832085e3)) (q (w 0x12fa19ec2230899 0x1234129434f92c6 0xf5e308858284a7 0x24006800b0c49) (w 0x12361da88ec889b 0xff41ff840f12dd 0x61e0c3872a8963 0x1eea25fc185109d))))) (q (q (q (q (w 0xabc265c003109a 0x137e0a98560855f 0x13f617a879b088d 0x25da282c09d0cd9) (w 0x8d422685098412 0x12c4157840f08ca 0x5c1ff83fd07c2 0xac411c86ee855f)) (q (w 0x92a158c3d50e32 0x103e15186ab0ce6 0x82411c878d10c9 0x2152158c2b10e1e) (w 0xac43f444b18c06 0x14cc1578801081e 0x5c1f083fd07fe 0x148423e42af9142))) (q (q (w 0x8e437241398272 0x103e1ea870f0563 0x12340dcc3d50371 0x80c00b83e1081e) (w 0x8e424686ee881f 0xb263ba87190592 0xb0400b83e1081e 0x47408d81110fa6)) (q (w 0x44615788a1002e 0x205c23384650371 0x5c15783e10592 0xaa440341b99142) (w 0x2243ba873b0553 0x11941db83210272 0x6e4299853510de 0x5c1f081110806)))) (q (q (q (w 0x228440082af1142 0x446157816d0113 0x176c2f184fd074d 0x152c24b86410bd2) (w 0x1b543ba83610e32 0xf8408887550cea 0x22841578089002e 0x1eec14584de8223)) (q (w 0x17a42f180ab0fa6 0x1db41b0854b0c82 0x4440b687550eea 0xabc044801707c2) (w 0x12aa044c52b1142 0x44639187111182 0x22604488a10a3d 0x22425f851f0842))) (q (q (w 0x64c0ee81788113 0x22844df4139832e 0x230a044c08902db 0xecc42b41b98412) (w 0x1c6c2108508855f 0x161c28942c98e7a 0xe5c25b88b70643 0x137440387e700ae)) (q (w 0x7ec41982dd0bce 0x6e438c82350e16 0x261416143a78842 0xf841d382c8881f) (w 0x239c45083f507ee 0x168a1d3c01707e6 0x734161898501ce 0x92a073c1fb09a6)))))) (q (q (q (q (q (w 0x2654122840d0cca 0xe9c0e6c5350426 0xe9e00b83f707e6 0x1d84073884f0221) (w 0xfd41f083a711ba 0x5c1fb83f3039a 0xb2607082c88223 0x1c620dcc4210371)) (q (w 0x228416481b90a0e 0xb0c0ef82be8373 0x14f4373826b0262 0x18fc2f487d900a6) (w 0x1d6c24a84ab0c82 0x6e43b0875f0e22 0xfd41f08111056a 0xfdc1f981cd1142))) (q (q (w 0x10cc24d4111802e 0x4f619d813c8373 0xb261ff82ad0ab5 0x9121d3c2f50855) (w 0x7140db421b8436 0x10260498408838b 0x70c0a881cb00d1 0x134c0d889b080d3)) (q (w 0x99c17189288397 0x26c4268800b01d2 0x85421a81b30396 0x83610685688397) (w 0x6d2171c52910d5 0xa5c3e981b91106 0x14ac10a8271045e 0x14c14587c28373)))) (q (q (q (w 0x10ae04986ef0f06 0x98c0ac828b0aa1 0x10ac29b81c30e0a 0x270c38c8361037e) (w 0x9c411788850eea 0x22842958089042a 0x6fe450823b07aa 0x98c0c185370385)) (q (w 0x9e414b81b90152 0x2284442851f037e 0x14ac044821504e2 0xaf40c681c88153) (w 0x2a414e853305d2 0x224295888504e2 0x60e21084128153 0x1cea0dcc465102d))) (q (q (w 0x2940dc83d50306 0x60e295821504e2 0x2a20dfc89f0385 0x13720c1c0890306) (w 0x6e40a8873100b2 0x14ac05481cb10de 0x1cc20a8c089110a 0x1244049895b091a)) (q (w 0x6fc3a78267098a 0x1d5c3aa842102a2 0xba444280a50306 0x854138822f0152) (w 0x29428f852b0112 0x70c13141518152 0x9c40a8829d1056 0x2240548215110a))))) (q (q (q (q (w 0x54628e85328153 0x60e19382cd1289 0x72e3dd87eb0fa5 0xca419383510739) (w 0x73e0e7826684f3 0x7e4166c1670329 0x15c02a84b483f3 0x10ae48b8016873b)) (q (w 0x4f603880730279 0x3a43cb831300d5 0x9c4441413d827a 0xc4e3cb894311e6) (w 0x10640988093045d 0xf1c365825d06da 0xa6c14c82b50672 0x250c47982210626))) (q (q (w 0x976054886b0f2e 0x53c117814b0811 0x97410a888504e2 0x205a12ec0a90f5e) (w 0x105a12ec25d08de 0x92a189c1310766 0x1034160821b03ba 0xaba0eec535052e)) (q (w 0xba415a424b8262 0x9741f983f710d6 0x61c391425d8152 0x97408888a1030f) (w 0x1874036425d8152 0x68e3cb81ad0346 0x6b60d185450789 0x24a157c2f91051)))) (q (q (q (w 0x9c43c182bf0262 0x12bc2338044856b 0x119c15742f9865a 0x10c04982670386) (w 0x8bc15a829705f2 0x97410a888504e2 0x16d440342af8152 0x1c744b7842101ce)) (q (w 0xfdc08887230e5a 0xabc00b83e107e6 0x4f200bc0a904ba 0x24c13340e787ee) (w 0x8bc0e1813104bb 0x9c417481c90586 0xebc3e68215110a 0x5c47380a9002e))) (q (q (w 0x4440c342af8152 0x5c15788a111ce 0x1644c140178152 0x446295801680b3) (w 0x44405483f50855 0xc0c01b84528223 0x11441bb8452830f 0xdcc1b7844e855f)) (q (w 0xc0c1cf8186856b 0x2294227418788c2 0x12ec1c342f988a6 0x18a400a862d0c4a) (w 0x10c4217841f11c6 0xcc1b38324870f 0x1e5c1e189050072 0x93409d893c873f)))))))))) (q (q (q (w 0x24f44ba440988ae 0x4ee228816f0276 0x9fa0b7c4f30529 0x24141c3803906ce) (w 0x10bc29087970786 0x9fe088842d0862 0x138c20fc68103e9 0x932215c303049a)) (q (w 0x138c005447d9332 0xd5c0e9448d88e2 0x43407183c104c6 0x102427981ad0346) (w 0xcf427680270a4e 0x79c279410d8222 0x19420d6c453089e 0x25444a980390066))) (q (q (w 0x14842178431070e 0x250c238806e83a7 0xf0a238c79709c2 0x1d403983a108f6) (w 0x126e470873488f7 0x114c255c4f50855 0xdc01c867700da 0x250c4c182731106)) (q (w 0x3a417187970222 0x9cc44044af878a 0x1d9a0d1c1a30c3a 0xcf43d3427387aa) (w 0x3a4257895d0346 0xd1c111078a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,0x332042011004800c004),(1,0x6702b813c097),(2,0x7f83841b60bb),(3,69826572312649),(4,0x6702b813c093),(5,0x6702b814609e),(6,0x67030c15c09e),(10,0xf00610288124070),(11,0xfe07c83d01cc0db),(15,69827377897575),(16,0x9b838409204401c00a4032016),(17,0x7603a41b60c5),(18,17114603679),(19,13423386818),(20,0x610288124007),(25,0x610288124089),(26,0x61028812e092),(27,0x61029c144092),(28,0x638308144092),(30,0x8400a0030009),(32,11275534473),(33,13423018121),(34,13423149193),(38,0x7f03200fc045),(39,0x3f01e20e907303781b60ba),(40,16980582636),(41,0xab017806e019),(44,0x1d60de06d834819a0bb),(45,13691617436),(49,0x30a04e0170078020006),(50,0x1cc0be05b82b8150096),(51,0xb201f40d6024),(52,0x1b60bb0540294144093),(53,0x61028813e092),(54,0x6102bc144092),(55,0x678308144092),(59,0x610288124005),(60,0xa40124086008),(61,0xa4019c092011),(62,0x13805c02100f0070030006),(65,0xf405e02b0150094),(66,0xba051827813809b),(67,0x15603f819c0b6049),(68,0x7303801b60ba),(69,0x16603f81ac0ce026),(70,0xab017802a013),(73,10403119253),(75,12215083159),(76,0xf9074839c1980c5),(82,16980582641),(84,0x7c83981c00db),(87,0x4d80fe03801b80c803e019),(88,0xab01fc03e019),(96,86871620378770),(97,0x5b027812e092),(111,0xfe07c03a41cc0db),(112,16711950537),(115,0x1d60e106d82f817609f),(120,0x2c0071030817809201d),(122,0x7881fc0ce04901d80dc052019),(123,0x7f038819c0c2049),(124,0x3781b60ca05d028413c09b),(125,0x6d834c16e098),(128,0x78833017c0a9),(129,0xf107783ac13c093),(134,0xfe07c83d01e00ec07503881bc0db06803381900c606102f8176092),(136,16711991515),(137,0x6d832813e097),(138,0x6d832817e09f),(143,0x185031804800c004),(144,0x1200108078038018),(145,0x120030008403c01c),(146,0xe006401fc0be048),(150,0x1d60db06602f81760b2),(153,0xb201b004e023),(156,0x3a01cc0b60548290144088),(157,0x1dc0e807383881b60ce05f02ec1640a3),(158,0x1d60de06d82f817609f),(159,0x1a807803a80fa03c),(163,0x12401600a004a022),(164,0x7a02f00c4049),(168,16712007891),(170,0x67027010805202700f0048020004),(171,0x16603f819c05e029),(173,0x67027010806e02700f0048020004),(174,0x3881b60d206783181880c3),(175,0x24c06601700a004e022),(176,0xaf0548290146088),(178,0xe807382a4146088),(182,2031840),(183,0x7f03e41e00ea074839c1c40ce06302d815c0a2),(185,0xe705f02dc1640af),(186,0x1e80e605b82a0148098),(187,0xe605702a014e0a2),(188,0xe605b02b814e0a2),(190,0x3f01e00ea07003200fe07c),(193,0x1d00e306c032418c088),(194,16980582635),(195,0x7c839c1c40ce0640308152092),(209,0x3f81f20f007103801bc0db069033817c0bb),(210,2072811),(212,0xa40320092011),(213,95119098560648),(214,0x7f03c01d40e8073838819c0c6),(215,0xeb06702ac14609e),(218,0x61028812e095),(220,16712081609),(221,0x2f817003e81c40dc02d),(223,0x7502b81560a5),(225,11476992165),(226,0x7502f81760b205702ac14409a),(227,16980582616),(228,0xf005882b81500a5),(229,0x6702dc13c096),(230,0x3e41e80e106f833816e09e),(231,0xbc05d82c815e09a),(232,89620667891861),(233,0xfe07c83c01ce0e307003781b6092),(235,0x17e0b301fc0ce02f),(237,0x5e02ec1640af),(238,0x7c83d01c20df06702ec16e09e),(240,0x7f83ac1ce0e1),(245,0xec075839c1760af),(248,0x2e007d03881b805a029),(249,0x7883841a20bd),(250,0xe006702b813c060),(252,0x1e20e805b82bc152088),(258,0xf005882b81580a8),(262,0x634084037019808800c004),(269,0x5f02ec16e0a6),(277,12617810068),(280,2974053),(281,0x1d00e30680324186088),(282,0xce05b02b813c036),(283,0xf107583a01ce0c6),(284,0x6202f00ec06e019),(285,0x1fc0fc07803981c0060),(287,0x31013602700e006e03200f0058020006),(293,0x1f20e105b0278132088),(294,0x77039c1c40ce063030813c092),(297,0x5fc0fa07103701ac0c403b),(299,0xf006883381960c8),(300,0x27407f01e00ec06e01a),(302,0x1780bb05902a8130095),(304,0x7a02dc04a015),(311,0x13007a03a0160070020004),(313,0x7e03a80d4061),(315,0x1bc0db06502e813c09c),(316,0x7803a01c00d8067032418c088),(317,0x7a02f016e0a4),(318,0x3f41d60de06d82fc17a0bb),(319,0xfe07c83c01c60e006f036c1760a8),(323,0xf507783a81bc0db06702e815c09e),(324,16980541675),(327,0x17e03f81c407602f),(328,0x6200fe04e01f80ec020006),(329,0x17e03f81c406e02f),(330,0xf907703a41ce0e206302d815c0a2),(340,0xfc07503980fe07c03381880bc049),(343,0xe8073838819e0a6),(344,0x3801300620300178076037),(345,0x7a0330164094),(346,0xe8073838819e0cb),(354,0x14a02d0138096045),(355,0x28c0660318138090047),(356,0x7f836c17609f),(357,0xbc05d82a814609a),(358,0x1d00b705802bc152088),(361,0xab8188076037),(363,0x61029c14a092),(364,0xb281f40d803c),(369,16980582587),(370,0xe605b82a014409f),(371,13691822274),(372,1532079),(374,0xab0124086016),(375,0xab01fc09e049),(376,0xfe07501c40de067),(380,0x1d00e7071033818c09e),(385,0x67032018e0c2),(386,0x73033818e0c2),(387,0xf0070034419c0c8),(391,0x7c83a01c20c9),(393,0x7c83841bc099),(396,0x1b00c90548274132094),(397,0x1fc0fc07801f00de06b),(398,0x5581e00e606402d8130070),(399,0x1b60cf06102ec14409b),(400,0x1e20ee075834016009c),(405,0x3a01cc0d80680338192088),(406,0x7c83a01c2099),(407,0x18403e80b0020004),(414,0x3f81e00ea07383081760b3),(416,0x14a02f8168096045),(417,0x16a0a501b80d606202d013808402a),(418,0x5200e0060027012408c02e00f0040010006),(419,0x17007681c40dc050),(420,0xdb06602ec1580aa),(422,0x7a83781b609a),(423,0xce05f02dc152099),(428,0x1500a401c00c004c0248110052019),(429,0x31005f02880fc05c006),(430,0x7083781a009d),(431,0x1e20ee07582ec14609c),(432,0x1fc0fc07801f00de067),(433,22951878678),(434,0x1660ab019c0c404f),(435,0x7803801a20cb),(440,0xdb05d82b813c093),(445,0xc805b0120076033),(446,0x5f02ec1640aa),(448,0x2e007103701ac09a049),(450,0x2a00600288138098048),(451,0x3f81e00e70718380190092),(453,0x1d80e106783341940c4),(461,0x2ac0e605b02600cc05e),(462,0x7e03c01da09d),(463,0x3c01d40e807003781b60d206483081760a2),(467,0xb301b80ce043),(477,0xd083a81cc032),(491,24361320498),(492,0x16607f83780ce049),(495,0xa40398190011),(498,0xee073831816e0a3),(516,0x77039c1c40db06703181840be05d82c8146092),(519,13691650208),(520,0xf905b82a014c093),(521,0xf405e02c80c4049),(525,0xe106f03601a0099),(527,0xfc070033815c09e),(533,0x1f80eb07383881c00ce064030813c092),(550,0xce06402b813c048),(566,0x5e028013e097),(568,0x3ac1ce0de06d833c17c0bb),(573,0x6f036c19e0c3),(574,0x74039c1c40ce063030813c092),(576,0xbe05e02b41520a0),(577,0x7e03a80f8063),(582,0x3ac1ce0ce05f02ec14609e),(583,0x4d80fe03b01c00dc064019),(585,0x17c03e81c407602d),(587,8523669583),(589,0x2c80ea06401b00d4024),(590,0x7d027013005c02c00f004000c004),(591,0xbe01f407602d),(594,0x7e83b41d609c),(595,0x156033812406e019),(596,0xfd07c83881a40b2),(597,0x1fc0fc07c83bc1d60e907383881c00ce06102b813c092),(598,0x7e03c01da0ea),(600,0x340067031011806e029),(601,0x7e03b41d409d),(612,0x788384192099),(613,0x6702dc15c09e),(615,0x7f83c41d60de),(630,0x7f03c01d40e70710308144092),(631,0x16407301f40d6044),(635,0x2ae07f01d80e006e016),(642,0xf405902a0144015),(645,0x7082f0160099),(651,0xab011806e019),(652,28723396658),(672,0x7f03801be0af),(687,0xff073837817c0af),(689,59380204978212),(690,0xab017806e01f),(691,0x189031804800c004),(692,0x31a042011004800c004),(693,0x7f82f815e0ab),(694,0x5f81e00ba05b01fc0e006e),(695,0xbf81b00c4024),(696,0x3d01d40e606903081640a2),(697,0x31a06601700a004e022),(698,3514709),(699,0xdb0690328174095),(700,0xc200a0030009),(701,3252489),(702,59380205166612),(703,0x2600c405c02c0140070020004),(704,0x2600b00500250110070020004),(705,28454961202),(706,28253634610),(707,0x7883b41d609c),(708,0x4e02600b805801e00e004000c004),(709,0x31804e0170078020006),(710,0x33811c05c02200f0048020004),(711,0x6841bc0db06901f40dc06b),(712,3514649),(713,2793753),(715,0xd081ac0ce032),(716,3219749),(717,0xf1077839c13c097),(718,3252519),(719,0x17f03881b80d8030),(720,3186987),(721,0xf107703a019a0b0),(723,0x4c02100b004401c009004000c004),(725,3449143),(728,3383611),(729,3416379),(731,0xd0818806e013),(732,0x610288124011),(733,3219787),(734,3187015),(737,3449161),(738,3481929),(739,3514697),(743,0xda061028812405a),(747,0xf1070834415809c),(749,3449191),(750,3449173),(752,0xf107402a414c088),(754,0xf007783a81cc09f),(756,3449175),(758,3514711),(760,0xc205d028812403a),(761,3514721),(762,0xc20540288124028),(765,3449189),(766,23958421524),(768,20871659570),(771,0x6e03381880bc046),(773,3383659),(774,3416427),(776,3481963),(777,0x6702dc164096),(781,3481969),(784,0x2cc06e033818806e029),(785,0xc20510260124018),(786,0xc80610288124048),(787,0xea061028812406a),(788,0xfe061028812407e),(791,0xfc061028812407c),(793,0x17e03f81c40d603e),(794,0xe707182d8124036),(797,3137905),(798,0xbe02f40fa06c),(805,0xf407383481640a3),(809,0x1e20ee07603a01c20cf),(816,0xf907a039c1c20c9),(820,0x7c02d8076033),(822,0xf405902a0144094),(823,0x3f01e00ee07583881980ca),(827,0x1dc0e70710308144092),(829,0x1480338124052019),(830,0xfc06401f00ce047),(831,0x15603381840b6049),(833,0x1c00da061028812407d),(834,0x1dc0ec07583881620ad),(836,0xda05b02600b4017),(838,0x1d40e607001c40de060),(840,0x1fc0e006f8308144092),(844,0xe0061028812407d),(846,0xfc0700308144092),(848,0x7803a80fa06d),(850,0xb201b00d6044),(852,0x2ac0e606402d80bc036),(853,12752183462),(855,16711999657),(857,17114652847),(861,0x7103701ac0c2049),(863,0xda06702b813c05a),(865,0xf40590290130097),(867,16711999689),(869,0xee07583281760a3),(873,17114710203),(875,0x1dc0ec07583881760a3),(955,0x1ce0c906182dc1660a9),(956,0x5981f80f0075039819007c),(957,0x31004e0170078020006),(958,0x4e02100b804401e009004000c004),(959,0x7003200c0045),(960,0x17e03f81b8076037),(962,0x30a042011004800c004),(964,0x31204c0160070020004),(965,0x5b80fc04e017),(967,0x26c03e01c00dc064019),(968,3481957),(969,59380205125682),(970,0xb201b00c4043),(971,0x6f036c176093),(972,3481959),(973,0x338138084037013805c020004),(975,0xfd05f02f01760aa),(977,0x77831c17e09e),(978,0x16a03e81b80d604a),(979,0x7c83881a40b2),(980,0xf1074039c15e0a3),(981,0x16a03881b80d602a),(983,0x7c83d01c2099),(984,0xb201b00ce024),(988,2072812),(989,12282282134),(990,0x17f03881b80d8050),(991,0xbf01fc06e01f),(994,0x17e03f81c40d605e),(995,16980582632),(997,3383679),(998,0x7c83601920a9),(999,3416405),(1000,0x7882f01520a0),(1001,12752183446),(1002,10403119255),(1003,17114292378),(1004,3416445),(1005,0x7f83c41ce0be),(1006,0x7c83d01ce0a9),(1007,0x7882f81520a0),(1008,0x17e03f81c40bc04f),(1010,0x7e83d01e20bb),(1011,3416421),(1012,2040024),(1013,0x6702fc14e09e),(1014,0x7382dc152096),(1015,0x7f839c1bc0cf),(1016,0x17e03f8184076037),(1017,0x1dc0e8073838816e0a9),(1018,0x16603f81c40ce026),(1020,0xb3019c08c026),(1021,0xb301b80ce046),(1023,0xf807503980fe06f),(1024,0x7e038017403a),(1025,2801671),(1026,2072820),(1028,0xab01fc0b6046),(1030,0x16603881ac0ce049),(1032,3383639),(1033,69825498497086),(1034,0x19d033818808c026),(1035,2040040),(1037,0xe106c026412c088),(1038,0x7882f81780a9),(1039,0x3b81d00e7071032416e09e),(1040,16980000916),(1041,17114579127),(1042,27716763698),(1043,0xf1074033c1960b0),(1045,16712081577),(1047,1663173),(1048,0x7f038819c0bc049),(1049,0xab019c0bc049),(1050,59380205125652),(1051,0xb301b80ce049),(1052,0x16403e81c40ce049),(1055,27985199154),(1056,0x30804c0160070020004),(1057,0x7f03f01c007e),(1059,0x2e007d03881b80d6030),(1060,17114710199),(1062,0x6702b814e09e),(1063,15705358435),(1064,0xce05702a013c028),(1067,0x1b00b60500278132088),(1068,0x67031011804c016),(1069,0xbf02fc0fe06e),(1071,0x7f83ac1ce0de),(1072,0xdb06502e816609c),(1073,0xf407103481760b7),(1075,0x17e03f81b807c01f),(1078,59380205166642),(1079,0x7c83d01e20a9),(1080,17114685615),(1081,0x7f83c41760af),(1082,0x5b82c813e099),(1084,0x3a01ce0e205b82c81520a6),(1085,0xb301b80ce026),(1086,0x1e20ee07403841920b0),(1088,0x5f02f01760aa),(1089,0xeb05f02f01760a3),(1090,16711639204),(1091,0xbe05e02ec14e0a3),(1092,0x1920a9050026412c094),(1094,17114316895),(1095,0x7f83841b60be),(1096,0x1b00c90548280132094),(1097,0xfe07803800e005f),(1099,0xf807083781a00c8),(1100,0x36019e0cd0648318188088),(1101,0xeb06f036c1a40cf),(1102,0x1b00c90548280132096),(1104,253),(1105,59380809146418),(1110,0xea07003680fa06a),(1111,0x1e20ee07383881920c6),(1113,0xce05b82b8132097),(1114,0x7e03c01c0070),(1116,0x1d00df06c033c192088),(1117,0xfe07e03e01e00e6),(1118,0x26c03e01d80e006e026),(1119,0x7f03801b405f),(1123,0xfe04e02600fc07602c00e004000c004),(1124,0x2e007f038814005e029),(1125,0x1d00e707103201840a6),(1126,0x26c07f01d80e006e016),(1127,0xf9074839c18a0c2),(1128,0x2cc07f035819c06e029),(1130,0x73019809c04c01700b003c01c),(1131,0x17e03f817807601f),(1132,0x26010805202500e0048020006),(1133,0x2900500248110052019),(1134,0xe606702b813c066),(1135,16711950489),(1136,0xb201b0092024),(1137,0x73838c12406a),(1138,16644915299),(1140,0xab01fc0c2016),(1141,0x7f82dc14c096),(1143,0x7c839c192099),(1146,0x7c033815c09e),(1151,0xb201c40d6049),(1152,0xb801c40dc011),(1156,0xfc06d01fc0f805f),(1157,0x3c41ce0e10648318188088),(1159,0xf406982c8148098),(1160,0x1840a204901fc0e206f),(1161,0x1e20c905802a414c099),(1162,0x1d00c905802a4148099),(1163,17114579131),(1164,0x1840a60510258124036),(1166,0xff075839c18c0a6),(1168,0xce0570278130018),(1169,17114579103),(1171,0x3a01ce0e205f82dc1640a6),(1172,13691756731),(1173,0x618270130095),(1175,12752183319),(1176,0x2f81780bb05b02b81500a7),(1177,0xc403e01c00dc064019),(1179,2924887),(1184,0xdf037019c0c4049),(1185,0x7583781b60c3),(1186,0x1d00d80648318184088),(1187,0x3a01cc0d80670324184088),(1188,0xfc06702b813c07c),(1192,0x6f036c1a40c5),(1194,15034171517),(1196,0xf005d01f40da03a),(1197,60480388128841),(1198,0x7f03c01d40e7071033815c09e),(1200,0xfe06e031017807c032),(1202,0x26c07f01d80dc04c016),(1203,0xd08188076037),(1210,0x1dc0e8073833815c09e),(1212,0x7f839c17c0af),(1213,0x3f01e007f03e01ac0bc044),(1215,0xf90780398150099),(1218,1671357),(1219,0xbc05602a0144094),(1220,92370051023005),(1221,0x3d01640a8051026012a092),(1222,0x73838c12e092),(1223,0x7382f816e0a9),(1225,0xef075839c13c097),(1226,13825990839),(1227,0xfe06702b813c07e),(1232,0x1d00d0065832418c088),(1233,0x5e02b4152094),(1234,0x7403881a40cd0648318186088),(1235,0xf107382a414c088),(1236,0x5b82c015e0a0),(1237,0x7303680fa066),(1238,0x7e03981b4066),(1239,62129588174898),(1241,0xd201fc0bc03e),(1242,0xe607001fc0cc05f),(1247,16913465568),(1249,0xfe07e03800f805f),(1250,0xff06d833c19409a),(1252,0x16603701ac0ce026),(1257,0xce05f82ec14609e),(1260,0x7e03c01d406d),(1261,0xf007503980fe06f),(1265,0x17c07803a80fa03c),(1267,0x6d834c15e0a2),(1270,0xf906682ec1500a2),(1271,0x6d834c19e0a2),(1272,0xde06d833c1940a2),(1274,0xc205b82c8144092),(1276,16980041876),(1278,0x1f80ba05b01fc0f803f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474097,get4 s2474097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe433b84ab08f9 0x11f61d0811113ce 0x1e5c088813d091a 0x432255c1a305c6) (w 0x14743cb83070606 0x12ac25681a30742 0x78c1be410d85c6 0x43422f813b09e6)) (q (w 0x14941d084ab09da 0x4363cb81110346 0x9fc1c38461073d 0x14842178431085a) (w 0x115a09dc7970222 0xf9423089291262 0xdcc15a833106de 0xda422b41a380ea))) (q (q (w 0x16c13fc35706da 0x9c44438263034e 0xb8c256833d004e 0xabc16b8884804f) (w 0xf1c071802708be 0x11c423d84ed0346 0x4443cb813b021a 0x43610a87a6804f)) (q (w 0x5720d1c1d30221 0x13b44a8815d8602 0x68e0d1811113de 0xe20d3c5290fc9) (w 0xf1407482f9059e 0xe422941d38786 0xe840e942d7806e 0x44422c830785ae)))) (q (q (q (w 0xd34299433d8f2e 0xd363d4800b01d2 0xcf60888459067a 0xd5e21784310d39) (w 0xda615a81510785 0x44422c8357067a 0x9e01381a70f2e 0xcf61d182230951)) (q (w 0x5bc0f481e508ad 0xf2c0c284ed059e 0x14a4254886304be 0x13b20b7c33d060e) (w 0xcf40b783a1030a 0x99c07184a482df 0x88413e81b30a8e 0x7a60f484f283cb))) (q (q (w 0x7a4228829b0fd5 0x14a4088816f03ca 0xa6c126425f804e 0x7a412f845f0606) (w 0xcf40b7801303ca 0x4ec29480270222 0x1fac3d1845082df 0xe8c16b41e585f2)) (q (w 0x250c215425f8742 0x5bc1e280e901d6 0x11f213ec11108be 0x9f41d083a300d6) (w 0xe8c276416f82de 0x5bc4ae427d8742 0x44414d829903ca 0xa6c4e9416f804e))))) (q (q (q (q (w 0x4ee09d802702de 0x226c1e580eb0345 0xa520b7c13b13de 0x5bc1b982b506de) (w 0x1d40138111052e 0x1384365416f8276 0x4d444241a38672 0xabe0888295855e)) (q (w 0x99c1a483c104fd 0x22140a68135026e 0xabc46784ad04e2 0x884171810d0346) (w 0x4ec088816f0026 0x10c43cb806e82df 0x44409d816f085e 0x5be14d81e48277))) (q (q (w 0x4ec013811108b2 0xf2c180831e804f 0x9c26b82b5089e 0x44409d845904be) (w 0x9fc14a802684ff 0x9e088813b08b2 0x69c013879706ad 0x19ba013c1110276)) (q (w 0xb5c19d800d09c6 0xa6c073413b8f2e 0x44412f80590276 0x4b202cc02705c6) (w 0x9ba073c52513da 0x1f6430d853d03e2 0xa2c2a6863f0c86 0x12541ee83db01ce)))) (q (q (q (w 0x16e431485f5096e 0x19dc00a862f00ee 0x118408683a10746 0xb8c128811100b2) (w 0x39e09e848c80b3 0x4b6088805902de 0x44402c829b01cd 0x2c271824c81cf)) (q (w 0x4b422f830301ce 0x44402c800f0026 0x44413e810c80b3 0x19c24d40e780b2) (w 0x14c41d78302825b 0x13cc204413b835a 0x4c00780710536 0xba4005413d8442))) (q (q (w 0x4ec22f8303027a 0x39c009810d0a3a 0x166013811100b2 0x116412f879703a5) (w 0x11641a6811100b2 0x27c202cc11100b2 0xf0a073c1a30672 0x4ee4f78111056a)) (q (w 0x8c0ae879709d9 0xb8c4f7813b095a 0x4ee088805901ce 0x4ec110852b0c95) (w 0xcc41c5413d8222 0x4dc0a6834882bb 0x233c256815d110a 0x4ec009813d02a2)))))) (q (q (q (q (q (w 0x9c02c80e705c6 0x11641b440278222 0x9e0888059004e 0x1bc02cc0691109) (w 0x754085849c80d3 0x15343e280070702 0x18fc226884703e2 0x25d42c7845f0c2e)) (q (w 0x18a42fa84f31222 0x18bc03b80290b72 0x238c036806b002a 0x146c3ee80690f2e) (w 0x10b4218842f0a42 0x9e1718111004e 0x9c034c459102d 0x71413440278222))) (q (q (w 0x2661aa809881cf 0x42e1ba8379089d 0x221413881c304cd 0x149428e81110fba) (w 0x436013810d077e 0x39a09bc1c1036d 0x39e038806b0446 0x188c029893711fd)) (q (w 0x238c31a80150c4a 0x92c02c8431085e 0x1f7440b845f008a 0x9c1f083f303ba) (w 0x44408684310a36 0x15041b8869080b3 0x434218842f004e 0x444034811100b2)))) (q (q (q (w 0x3a408e80e680b3 0x10bc218842d00b2 0x9e0888027021a 0x107a02cc2ab12f1) (w 0x245c4bc888f07fa 0x9c088829d05c6 0x43626a897481cf 0x9e01382c901cd)) (q (w 0xb5c22a842d09e5 0x39e01c803700da 0x19b209dc4e3090d 0x264011413d9316) (w 0x5ac43c40238222 0x5461ff89228133 0x192086c4590219 0xff43f740658546))) (q (q (w 0xff41ff800c82df 0x69e10e864a8347 0x6b63b284910ee1 0x157a0dbc1270575) (w 0x53c0cb41c1854a 0x118c0c8419783fe 0xccc03580ec838b 0x5a40e240ed80ae)) (q (w 0x15ac3cf41c583ee 0x2244df82a504ea 0x1acc08840898d66 0x1a644a440898112) (w 0x2c0d180091142 0x68e04483fd07fe 0x156a0e9c3671341 0xfa42b241d5854a))))) (q (q (q (q (w 0x7c647f871c83bb 0x113431386bb0029 0x7fe0fa800d0016 0x7fa126c2dd0e71) (w 0x7c439241ff8012 0x9460d1855a83e3 0xeaa12fc493065d 0x3b419f42758bda)) (q (w 0x3b61e283c30012 0x7fc290845f03c9 0x3400584b701da 0x68c3f78557021a) (w 0x5b401381110112 0x44442f815104a2 0x752044c16d0346 0x2220b6c08907ea))) (q (q (w 0x2c3134005800a 0x3b20d1c00d0012 0x2241fa800d0016 0x271407c841881db) (w 0xdcc039808907ea 0x23d207cc55706da 0x3e20b6c16d02a2 0x5b404483f5000a)) (q (w 0x128c342850e800b 0x1f743d7813c81f3 0x2400582870a4a 0x784013815101da) (w 0x155c088816f0382 0x16002808907ea 0x22604780f30b4d 0x2222047c04d1069)))) (q (q (q (w 0x1d2a076c0b9024e 0x4406140f387a2 0x58c0c94151860a 0xd40b1c0c30296) (w 0x5be41088ba82db 0x49c15f41938406 0x4e406182250232 0x64c10c8213042e)) (q (w 0x30a0c9c03f102e 0x864109817900e2 0x1d4038815083ab 0xbec0b6415182f2) (w 0x21d405d81670006 0x245409a81d502a2 0x64e01f8193032a 0xd444c289a300b5))) (q (q (w 0x224419483270256 0x1fac15d412b807e 0x1d403881f7032a 0xaec121817883ab) (w 0xb520f2c1d5032a 0x84c4fa82b30a3a 0x25c08241ff8176 0x25e068831703fe)) (q (w 0xb9c008846d0185 0x80c0e98097064a 0xfc4c2805b03ca 0x53c06780d10762) (w 0xf343a440978296 0x86441089be820b 0x7fe170803503a7 0xe540c9814b064a))))))) (q (q (q (q (q (q (w 0x86441088bb08d2 0x33c1d883b5007e 0xe540c98324844b 0x2692121c03f08d2) (w 0x4640db818d0326 0x20844fc85250186 0xd4067803f050a 0x22ea128c14b044a)) (q (w 0xd412882e10486 0x52c06783b5044a 0x161c0818510844b 0x8cc01a843701da) (w 0x26141418225072a 0x244c48a813503ca 0x33c01f820308d2 0x148c0b740ed81a2))) (q (q (w 0x6340c980968207 0x8640618119036e 0x22ec4c2882113f2 0x33c0768103044a) (w 0xa1445d4097876a 0xed407680970456 0xec44df4097819e 0x40e14280ed876a)) (q (w 0x20840b7c9550ee1 0xa9c15180c30432 0x1d520c9c005057e 0x40c0c94105820a) (w 0xed41d880cf01a2 0xed40ff4097812e 0x118c01f81650762 0xc92081c0cf012e)))) (q (q (q (w 0x114a0c9c2ff0712 0x263415d82fd0312 0xc05c811900d6 0x594068822b03aa) (w 0x33c04b8463007e 0x5a40fb8194836f 0xfc081819282d3 0xaca081c09708c6)) (q (w 0x624229851b0a46 0x40c4c2840f0456 0x33c068800305fe 0xfc04b846302d2) (w 0x6dc14289be812f 0xed41d8809700e6 0x2614240805a812f 0xca41938351019f))) (q (q (w 0x1ac44882fd014e 0x25c05c8119024e 0x2e6231803f02ca 0xdb40c187f30185) (w 0xbfc09583290146 0x118c0b480b90006 0x79205cc097007e 0xb844c2805b03fa)) (q (w 0x7dc16640d1836a 0xc9c17d80030186 0x3340b181b501a2 0x25c01f80a3014e) (w 0x59c0a841038172 0x7dc48a81950296 0x25c09580b9007e 0xadc2ae88ba82a3))))) (q (q (q (q (w 0x20840bc81950406 0x5b400782190176 0xc45c82fb06ee 0x224409587cd02a2) (w 0x2e404b803f0206 0x4164aa81048207 0xe4c1a981130a8e 0x8a411382cf00b6)) (q (w 0x34409c8327029e 0xfc039832b036a 0x224405380b9017a 0x34604b8103024e) (w 0x1cc0688013128d 0x2e404b803f0206 0xa14296822c8027 0x1052068c14b042e))) (q (q (w 0x3440b741038726 0x412095c82f0226 0x4ac19183670226 0x11ac23480d10206) (w 0x40e08c80cf0236 0xd2c08987b90209 0xb84191839306a6 0x4640678103036a)) (q (w 0x44c45081048207 0xc14167811b082a 0x22440538103062a 0x25c01f8073024e) (w 0x37a081c0130172 0x3340e940df800a 0x40c42b80c30262 0x4c2358097007e)))) (q (q (q (w 0x27e409889be8187 0x4c23580971122 0x37c08241038186 0x2e4009812b88d6) (w 0x265417d88988273 0x63402d82bb05c2 0x34413d81b5029e 0xd3a068c2850a5a)) (q (w 0x22ec20d82a307f2 0x4e423584690172 0x40c05380cd01a2 0xfc04b80130186) (w 0xc14f80ce8173 0x4e405c838d0726 0x40c05380cd01a2 0x25c01f80c3017a))) (q (q (w 0x29c18c40138026 0x10040028402812f 0x52c0b0800a8173 0xfc40d80b88187) (w 0x336009889d024e 0x33445c84630255 0x2284009803f1036 0x4d417d8036819b)) (q (w 0xe3c0ca89150652 0x41201bc03f0406 0x2284009803f1036 0x53c0fe8914819f) (w 0xbfc194838900b6 0x34604b803f08c6 0x2a406f80371175 0x28c40d80cf000a)))))) (q (q (q (q (q (w 0x228401f801301aa 0xf0c082403781a2 0x30c01c82d1059e 0x22840668037024e) (w 0xfc06a80a31036 0x16a051c013113a 0xc9c13c8351032e 0x344a240c38656)) (q (w 0x49c01f846302d2 0x28c01b8013113a 0x2a406f80c2819b 0xdc05180cd020a) (w 0xfc40d80971142 0x412009c0ed0026 0x22840094037800a 0xfe08d80b88027))) (q (q (w 0x26204bc2610749 0x1d5204cc42d08c2 0x7b428140a3879a 0x4842ca87890932) (w 0x3c4205810700fa 0x204433f407d8706 0xb7439d40c38b7e 0x33e1e883a5019b)) (q (w 0x3463a484910e85 0x24633680910279 0x3b63e980d5826a 0xf8c38d80050e19) (w 0x1436c410387ce 0xebc3e641078d7a 0x1f4c0b880908243 0x246109852b0d56)))) (q (q (q (w 0x173a093c4670bc1 0x18242f68087002e 0x2c00482f30ff2 0x23740ac8997001a) (w 0x1a440b8465089a 0x214426582350a56 0x2c0048033024e 0x7d200bc84d001a)) (q (w 0x17b4490867f0496 0x1fe442c86090166 0x1194226842105e6 0x23740ac80050d7e) (w 0x132c11a8017021a 0x24019812710a2 0x205c426800d0016 0x236c03e88e8802f))) (q (q (w 0x17a430d85f307a6 0x190432186450b86 0xf9c48880070a96 0xf342e78005132e) (w 0x16e403b802905ba 0x3400b80150706 0x1f72014c00b0012 0xa42fa81870a36)) (q (w 0x2c004800d0612 0x14425b83468053 0x186c341862f0aae 0x1435f867f0bd6) (w 0x23741c184070172 0x3400b80150052 0x265a019c00b0012 0xa446e803301ee))))) (q (q (q (q (w 0x240068017002a 0x1e6c48c40298016 0x17a41d48421088e 0x21342a584970c82) (w 0x342dc80770006 0xe9c1f3800b0012 0xf9c2a586410bb6 0x117c0734033932e)) (q (w 0x14401988dc80a3 0x3400b8029089a 0x237425e80090016 0x5c00a899700a2) (w 0x11340058009001a 0x2434140338052 0x13c2028c00d0016 0x18bc29585570512))) (q (q (w 0x101c05c801700a2 0x242218033000a 0x2372019c00d0016 0xa422680330d8e) (w 0xce1f588308053 0x5446e81110d7e 0x7d41d7844d002e 0x2c00680090052)) (q (w 0x4f410388a280a3 0x247423081a30916 0x5c00a8039109a 0x1134005800d0012) (w 0xa241e889488073 0x17ac3cc880d0346 0xe446e82f30a2e 0x1435f88eb046a)))) (q (q (q (w 0x5c00a8003109a 0xebc22683b31242 0x34004802903ea 0x5640b852f0016) (w 0x93c2f880211199 0x4f411a82150166 0x118442882dd0396 0x14bc00a899700a2)) (q (w 0xebc490844d102e 0x3400480030766 0x1fa401481f50016 0x21f2004c8f50007) (w 0x1c4a006c20308d2 0xb44229401591fe 0x70c12e40179196 0xbfc4574029845e))) (q (q (w 0xa44433877a8073 0x105c1cc83b880a3 0x135c00440778832 0xe5c286407d89b2) (w 0x1b400440e78942 0x263a035c06b00de 0x12ec3b5406d932a 0xe8c1d0806a80df)) (q (w 0x4363f581aa81ef 0x115a093c29b0011 0x243a095c44f0316 0xbe209cc51d0a4a) (w 0xa94004410b8216 0x6cc165414f854e 0x1da4245808e82a3 0x180445e408f8ede)))))))) (q (q (q (q (q (q (q (w 0x85413341618412 0x1084213815e82c7 0x1344269800882bf 0x1b417f804282cb) (w 0x263422a80bb134e 0x263c08c89270b36 0x2ee0b5845d0fda 0x220b3c2750a31)) (q (w 0x1aa0b4c3750236 0xfec004416d8446 0xb0c0ef820482df 0x2e207fc0ff057e) (w 0x15642f280b986f2 0xfe40b741798ab6 0x85c10c806a82df 0x93c27b80528307))) (q (q (w 0x5bc41140538166 0x6260fd89a8830f 0x156a01ac0bf0069 0x3d43a040bf82de) (w 0x1be4371871f0e1a 0x144a07ac74b0e5e 0xedc3f4418d82ca 0x7041568008832b)) (q (w 0x1c2a0cbc55b0fde 0x1344d741a3802a 0x1dbc396871b0412 0x112c20841ab8ed2) (w 0x84c0d3813d0a4e 0x69e3578110827b 0x1c3a0dac2530f01 0xb6422041038206)))) (q (q (q (w 0x7060d3846e836f 0x94022818710ad 0x4c422f84610d66 0x22d20c3c3b3065a) (w 0x1d120e1c8a111be 0x165c25841cb800a 0x77c0e441d38852 0xf8c0e588928393)) (q (w 0x8840b641cb880e 0x2c0d7813a82db 0xa3c0f7859e8017 0xb0c0e482be8277) (w 0x1c1402986ee835f 0x14e3ba872b0e32 0x156c2ac84e702dd 0x20cc05986e08393))) (q (q (w 0x7561cd86a90752 0x156c27282a70005 0x1baa001c8710aae 0x3c06041c38386) (w 0x3e00780ee8183 0x1aa008c01101dd 0x25403540ef843e 0x26e04d806a812b)) (q (w 0x1aa075c0eb00d5 0x874077406b81ca 0x82424740e58eee 0x37e0e080de81df) (w 0x1db200dc01b0111 0x15da044c7550706 0x11406c841d04ae 0xc4c477813107e6))))) (q (q (q (q (w 0x366088851d0766 0x70624c814511c1 0xf440efc8a10e55 0x1f820f2c1110e3e) (w 0xdac20241ed87de 0x107429a80d90236 0xc4c098818701ae 0x164c06440d78766)) (q (w 0x2b404f80c9874a 0x52431c863c815b 0x1c940f884230f22 0x27404140d98e3a) (w 0x93c0db80c904d6 0x1c240a0814d0166 0x1b7c07d813901ee 0x2bc11f40838dea))) (q (q (w 0x1e9a057c7930ace 0x2b4057842d040e 0x1c24059824f0042 0x1c06c8083027a) (w 0x256438f80050e5a 0x195c35a868707a2 0x1a440b87270a56 0x1bd446f86df0076)) (q (w 0x1c840f282dd0d5e 0xc3a010c1df0e3a 0x794390802108be 0x101c45088008043) (w 0x46406040218042 0x84c0b882450f76 0x2be09887de8107 0x16a060c9270489)))) (q (q (q (w 0xafc15e812f0402 0x237c08240d9930a 0x4f6109861281f7 0x1a408883d101a1) (w 0x7ec28740d193b2 0x1f4329807d0012 0x61e0348110829b 0x6b20efc4910eb1)) (q (w 0x796350853b00d2 0x77a0f7c0270041 0x43402d41df83ca 0x14ec06881ac821b) (w 0x11240ec844481a3 0x79614b821a83b3 0x10e41d2809f023d 0x5ba0f8c5fb0bba))) (q (q (w 0x2fa02cc19700b2 0x21cc05f419792f2 0x7de1e8870c83eb 0x7fe05281fd8e32) (w 0xf842ae84b71391 0x160c2f6879903aa 0x7fc0ac82090a32 0x10a42218021000a)) (q (w 0x17b444681d483ff 0x1bca10bc4430a32 0x85c01082091056 0x3b20ffc42903fe) (w 0x14ac0ba86ab0426 0x119c0fc80be81db 0xebc1d9804301da 0x1f4c06a8174817f)))))) (q (q (q (q (q (w 0xebc05f81fe81ab 0x21b205fc4430766 0x2943af884f03be 0x1f6c0e483af0e66) (w 0x1c4406a86aa81db 0x20ac07682070412 0x841d980bf0a56 0xf443a140bf8fb6)) (q (w 0x2fc076c76701ab 0x2fe0e48005014a 0x15642ad84b71281 0x1cdc0e487630852) (w 0x65c3ad4175875e 0x8e205fc0bf02ea 0x1aac3884175909e 0xf840b781e702ea))) (q (q (w 0xecc37385590ab6 0x5d60cb80210392 0x8241d5892f0e31 0x18242cb82f30bda) (w 0x1de43b3873b0c06 0xebc0cb81751142 0x2fc27c80210392 0x79c0e6855c832f)) (q (w 0x4d4172817700ea 0x84c3e986c30316 0x14ac1d986ab102e 0xdec2cb40758886) (w 0x17ac3cc80d5101a 0x8240fb40d58bce 0x129c38941778b2e 0x1cba0c5c7350dd2)))) (q (q (q (w 0x5dc301880d07a2 0x1403a80d50316 0x840e483af0766 0x81203ac197017e) (w 0x4a415f82c10502 0x1d603a8174817f 0x44007809b0ae1 0x854134826301fa)) (q (w 0x17940b781e30a56 0x1642ac81f50ab6 0x3e00281c900ea 0x10841694011853a) (w 0x1663ad8715063a 0x179c00889670041 0xc2c27d843880eb 0x1c2c16e82f3106e))) (q (q (w 0x1f9c2e2879900ea 0x10841d785e70bd6 0x540d287188137 0x15f200ac7e71072) (w 0xc3441b80c709f6 0x542e086030616 0x1b7416e82f30756 0x33a00ac4210e16)) (q (w 0xbd4450815b013e 0x14640b382410aea 0x1cbc37083ed0166 0xf7c1b283d90cb6) (w 0xa2c2d485c10c06 0x7541f08421001e 0x16404d80150412 0x8400283b3075e))))) (q (q (q (q (w 0x54104883f0022 0x8402c84210136 0x561d983af0022 0x1661dd81a51359) (w 0x228442789d90f25 0x179c0ea83e10006 0x1c4416e820900b2 0xecc00280150e66)) (q (w 0x560088021075e 0x16626783e103a9 0x26e05280051359 0x8240e985170079) (w 0xf4438c403d85e6 0x162c1a2857b007a 0xf7c1b286890212 0x108417983ab03b2))) (q (q (w 0x1bda01ec80303aa 0x14ac3c7886f049e 0xf4370870b0412 0x7541f084cf0316) (w 0x16a42e085e70c06 0xf605284f9000a 0x82403a80590775 0x5404d803d0842)) (q (w 0x3c14580110042 0x7f420383b3075e 0xa8c0028015014a 0x1fbc0044011801e) (w 0x2544c4892a802b 0x14ac3d3866d0272 0x5bc1538014807b 0x3e008800f054a)))) (q (q (q (w 0x15642ab82a502dd 0x3e00787e88023 0x564ca81730011 0x6aa02cc2dd0d49) (w 0x1d8422f8005004e 0x1d6002876f05e2 0x23c10980830a09 0x108c3b782f10ec2)) (q (w 0x9ac09f40958ed2 0x1dbc47f84130f22 0x26e3b484230e7a 0x117c23087af0129) (w 0x14ac3b782f10ec2 0x12e43b340959086 0x26aa04fc75f0eda 0x276c25c8761000a))) (q (q (w 0x1a32063c45f013e 0x3c3a180cf879e 0x276c0638769000a 0x2122063c45f013e) (w 0x276c3b780d5896e 0x8e207ec0c708be 0x1c54369802107c6 0x3c3a2875101fa)) (q (w 0x31c0e1876f000a 0x12dc22f89db109e 0x8244ec886c818f 0x10a425b86d30042) (w 0x1cdc4ed876f0ec6 0x35438a875b018e 0x33a06ac9db0ede 0x33e3b08741001e))))))) (q (q (q (q (q (q (w 0x12e4178800f1159 0x27c4ed80df019e 0x1d1204fc0c701aa 0x33e07984bb07a2) (w 0x33e067800f0209 0x1d2418d800f0145 0x26ca051c0ed019e 0x18c0f888c707e2)) (q (w 0x2102067c25f0926 0x18dc2fd81f10382 0xb741ed83dd019e 0x1b243358697019f) (w 0x1cd400287690dfe 0x1ba206ac0270042 0x1d3c01380d501ae 0x1da426184c104e6))) (q (q (w 0x118402287630ece 0x28c00289d9018e 0x127c00d40d5813e 0x18e41ed80790a7a) (w 0x17fc3c8820f0b8e 0xb7441a86a50f26 0x12ec366869b0846 0x28c002831b13b2)) (q (w 0x27c23087010076 0x12ec0e180c70e6e 0x9c393401b81aa 0x35425d80a30036) (w 0x6c04a80748037 0x6e45080a3000a 0x10f203ac2e30355 0x1e63f387cf012e)))) (q (q (q (w 0x26a04ac01b102d 0x14ac33081ab0426 0xf443a58111004e 0x23c04e89f8812f) (w 0x108c2948535075e 0x38403a408f8ed2 0x1d604b8775011e 0x1d4047c8a11085)) (q (w 0x25e01380f280eb 0x1d2c088804501ad 0x13e4070809707a2 0x84c041803c8137) (w 0x210413681b6807b 0x1094213878511b2 0x8241278793015a 0x1bc401d803d0e36))) (q (q (w 0x1d2c088842d0136 0x1341ee83d107b6 0x19e435380970042 0x1c1c24a80750db2) (w 0x13607084f90e7a 0x13404bc1850ee9 0x1dba026c4f900ea 0x3ca04dc04d00d2)) (q (w 0x2943ba809b0222 0x136047804d0ede 0x242047c0f70f4d 0x14ac402409b932a) (w 0x117c0888105013f 0x91a051c0e1102e 0x2092063c1731166 0x21e206ac427041e))))) (q (q (q (q (w 0x35e231816b01ca 0xfa06fc01f0db1 0xfe2ac806509ca 0x19634f86710ef9) (w 0x1ee2012c0250011 0xf4404b40e58912 0x20ac088874b00ea 0x13602686af009a)) (q (w 0x10b422b89930491 0x170c0d486b880eb 0x1b3424a85030c32 0x1fc040845908be) (w 0x1fe45086d50da2 0x1fe03f88170da1 0x1b02040c3d10d79 0x20542df4097879a))) (q (q (w 0x54c076c07b05e6 0x14cc23286b90d56 0x12c03f88d50842 0x17c0248061008e) (w 0xf8402740f380ba 0x202405586bd075a 0x16fc0a988110f76 0x1b6403d80ed05e6)) (q (w 0x108407982970546 0x235429984650d72 0x184023804b00fe 0x14ec02e805f0092) (w 0x56407686b8809f 0x2354210804f0d62 0x184023804b00fe 0x6e402e805f0092)))) (q (q (q (w 0xf3c083404f8a56 0x235406f86c10a92 0x184023804b00fe 0x1b3402e805f0092) (w 0x3c06f407b809e 0x12c03f88d500f6 0x17c0248061008e 0x13e02786cd00ba)) (q (w 0x13c36a83af038d 0x1ac442d86aa80f7 0x10843fa862102a6 0x18543e586190bb6) (w 0x29436684bd1202 0x1fc46a804f0daa 0x12403080470096 0x25a027c05d00be))) (q (q (w 0x1ee027810700f6 0x1fc46a80c307bd 0x12403080470096 0x1ec35c805d00be) (w 0x1ec027810680f7 0x3c02786d880f7 0x13e368807b0d82 0x1ae200bc521002d)) (q (w 0x3c09086d90066 0x2354368804f0d5a 0x184023804b00fe 0x25c02e805f0092) (w 0x44435e80a50d9a 0x202019c6d100fe 0x1b54368807f0222 0xac2c440338066)))))) (q (q (q (q (q (w 0x1d1a00cc0330032 0x832023c745014a 0x108442c40498416 0xb6017802d0062) (w 0xc342df88111005 0xae015803105ba 0x1a4c01586c70d15 0x207a015c69f005a)) (q (w 0x6c4440402d80fa 0x1ca2017c2710532 0x45c05c40318cd2 0x13e01981548097) (w 0x1e2202ec0331081 0xac031405f8066 0xcc2c540618066 0xcc3bd40638056))) (q (q (w 0xac3c2407b8056 0x206015856880ff 0x231a000c02b0001 0x159a04bc0330056) (w 0xcc2c640ab8056 0x30e015835a8173 0xd1206fc02b023d 0x9ba076c0330056)) (q (w 0xcc2bf40f38066 0x41e019825e81fb 0x142084c0330b01 0x33a028c0330056) (w 0x192067c0330056 0xac02440338066 0x1262ce80628057 0x1d92032c0311049)))) (q (q (q (w 0x24a40e7406f80de 0x1be04a806e822f 0x47e21684e1090d 0xfa090c21506f9) (w 0xfe438800f0546 0x4fe464863b051d 0x1d2400f882b0e89 0x556082800f009a)) (q (w 0x5560aa86af0e81 0x1d04397848b12b5 0x1f7423587430036 0x14a402387c70512) (w 0x41200dc155014a 0x1ea023c09f080e 0x237c014407b8982 0x8542958271110a))) (q (q (w 0x11c39f801b0053 0x19ec03c85c0813f 0x1a43a080f50842 0x14ac04f801b0df2) (w 0x1cbc16e88df0dc6 0x296023873f0146 0x33c07ac4c30275 0x2943a28495000e)) (q (w 0x237c37180a30e5e 0x1be432f82850e92 0x11c39f804d0036 0x1d2209dc09f0042) (w 0x1c06781558a86 0x13400d86f90cbe 0x14ac09d809f0042 0x8437c80f50e5e))))) (q (q (q (q (w 0x27c00d804d0146 0x6c46f86e28037 0x55200dc0470e7e 0x14ac00d813b092a) (w 0x6c05287448037 0x245c02586d28037 0x2552023c00f0fae 0x1d22025c01b001e)) (q (w 0x53a025c04b1142 0x27e2ad855709b6 0xf8c02680050095 0x1d42052c74f07ce) (w 0x250c0c140cf8396 0x4d405180168277 0x60c11687a7011e 0x2a4295842d1286))) (q (q (w 0x28c0a48124802f 0x13429580a50846 0x17f44704135800a 0x49404e814105ba) (w 0x60c22f822f045a 0xf8409a8943002e 0x33c00f89b50a56 0x6d200bc005009a)) (q (w 0x33c05280950846 0x28c2be8124826b 0x1aac0b8866d013a 0x40c31982130516) (w 0x125409a82530a56 0x69c0528423012a 0x7c4da8549117e 0x152445f81ef019e)))) (q (q (q (w 0x4f412c8102803f 0xf1c039811301b6 0xcd431885b104ee 0x9ac14189850a7a) (w 0x840268495002e 0xf8400188bf004e 0x22fc0548069019e 0x5e00f83e10006)) (q (w 0x7e02683e1013d 0x7c2a48187117d 0x27e0028954803f 0x5e00f8017009a) (w 0x5e200fc00f006d 0xa01bc2a3001e 0x62001c037007e 0xf4c18881dd01e2))) (q (q (w 0x170c2f485f30382 0x4fc32086450bf6 0x1d5404489c30fe2 0xd8200cc76d0eea) (w 0x19f4484860710de 0x1d7c08884210a56 0xde357801f0eea 0x16442ca81230195)) (q (w 0x24cc1f885af0156 0x27f40298209119a 0x101c33a80270042 0x28400f8775015a) (w 0x1cec01d80b30192 0x1c141278195019a 0xfe3778719006e 0xfc484802900a5))))))))) (q (q (q (q (q (q (q (w 0xdc00f8775032a 0xa41d981048053 0x1c00c403f8fd2 0x9c01080690eda) (w 0xa41d9803f0222 0x1c643f480370e0a 0x33439d801f0eea 0x204c17580748033)) (q (w 0x9143dd828b017a 0x10b4047803d02e2 0x1dd43aa817d0132 0x84c0888069003e) (w 0x23a014c8df0032 0x1e4447f8767085a 0x19b404e83a50bbe 0x33439d80290106))) (q (q (w 0x1a43b682130a56 0xa60d381110032 0x25ea01bc2a90ebd 0x1dd4484803700d2) (w 0xa4066873b003e 0x21a01bc4830ece 0x14ac21080790bce 0x1cec3af8019019a)) (q (w 0x7c014801b0eea 0x264216803c8037 0x6410980370036 0x6401480fa8033) (w 0x6e04680de8033 0x6200fc06b04c9 0x2a00cc8a10146 0x10b41f983f7077a)))) (q (q (q (w 0x15407f400b81ee 0x6c08340299256 0x17a43ec8439074a 0x190431f85fb0bba) (w 0x5140db401b892a 0x25c0d3826d0df6 0xf741ed801b0a9e 0x1dfc3318017000e)) (q (w 0x1402684950e62 0x1e3a880270042 0x1c00dc3d10095 0x1c0c38954800f) (w 0xac201bc1b9000f 0x11c4bf8021002e 0xdc29d823b08d6 0x205c22f874d0842))) (q (q (w 0xc3874017800e 0x11ac22f823b002e 0xdc003853b102e 0x1e070800387aa) (w 0x1a400bc1110035 0xf642d8090806f 0x1c4c38584230291 0x278c3c0826b007a)) (q (w 0x3c02686370c82 0x1f7400388df006e 0x8429580030222 0x68c2b6403d804e) (w 0xa40c1403f8f02 0x26a014c22b045a 0x18c43e5803f02ba 0xa413589850a7a))))) (q (q (q (q (w 0xf42fd812d0282 0x13429d80d1095a 0x237c01b8007001e 0x4443ee88170046) (w 0x9c010852b0006 0x1c408a80be800f 0x2184293800b04ee 0x2e4c28283066a)) (q (w 0x4ec11781d1011d 0xa40d7812f081a 0x9c3f488df0016 0x2e29581110fba) (w 0x2c003c095000d 0xe00d80370006 0x12c2168037000d 0xe001801707a2))) (q (q (w 0x1732003c02b0ba9 0x80c285400b8102 0xe444ca80d8801f 0x4bc0864017872e) (w 0x4044c287d1021e 0x6200dc391072e 0x13ac01240038006 0x41a008c01109d2)) (q (w 0x1d1a00cc28f00c2 0xa6409340238096 0x1842bc80ec804b 0xa621a86d6804f) (w 0x1ca2015c04d0ee5 0x1401140218042 0x7e0b6801e800b 0x1d7201bc00308e5)))) (q (q (q (w 0xc376403d8006 0x11e0018738807f 0x1daa025c0030ee1 0xc38b404d8006) (w 0x156001876480a7 0x1d4a034c0030ce1 0xc381406b8006 0x1d600188ba80e3)) (q (w 0x6b203cc003112d 0xc12640878006 0x1de00180768113 0xca046c00311c9) (w 0xc01840338006 0x19600180648063 0x8a001c0030ffd 0xf1c011408f8796))) (q (q (w 0x2561e180228123 0x42201cc4d70071 0x3dc011401d803a 0x26619a8022812f) (w 0x8a04dc33b0045 0xce4011409d8662 0x28e1f980228143 0x8a052c3f70045)) (q (w 0x3a401140a98782 0x2f607180228157 0x8a05fc3370045 0xf1401140c981d6) (w 0x8e1e480228197 0x30621881710181 0x6fa043c0e5010d 0x4da066c163039e)))))) (q (q (q (q (q (w 0x7940ed82bd110e 0x482067c29704c6 0x28c20c40db8332 0x4a403b40e18722) (w 0x28c04a40e3814a 0x25c074c0a101cb 0x3b6050847e81d7 0x7b2005c00b0589)) (q (w 0x3c61bf84c10f7a 0xce05b80b50065 0x110421381bd0039 0x1384076401d8872) (w 0x130c03d40b7885a 0x24494801e80f7 0x28404d8099004a 0x7ac216802908fe))) (q (q (w 0x152c061854c803f 0x10cc23f40298526 0xd7c06440c38136 0x482061c0bd0186) (w 0x3b60f484f303c6 0x10a07bc0990909 0x3ee0c7819108d2 0x59205fc0bf01c9)) (q (w 0xfa061c0c30156 0x29400440b18162 0x35e21680d681cb 0x2ae05580a50195) (w 0x67426385cd0685 0x20617a80b90102 0x15ca05cc3d708f1 0x23a031c0630266)))) (q (q (q (w 0x36c3d540ff8136 0x36e31984bb0516 0x31a080c0930195 0x2243c940c7932a) (w 0x36a082c08d0207 0x41e2b7843b0462 0x4bc1ae80e101c9 0x39c07c81fb00b6)) (q (w 0x10b422d839910fa 0x161c06140e7899a 0x133400f40bd817a 0x1ee03d84fe803f) (w 0x7e244801f01a1 0x12ca025c8a10095 0x228403a40c39142 0x3e6450839c80eb))) (q (q (w 0x17c07e80290a01 0x3f61f888d68053 0x2ae05580e90011 0xa614981bb0051) (w 0x346244818d01a1 0x4bc06c80e11329 0x214048405780ae 0x12042c0730146)) (q (w 0xd409e40e987a2 0x8dc01c802d05fa 0x116c10980c1085a 0xe60b4810a805b) (w 0x16c00483550325 0x21f406181fb0402 0x30e22d807d029a 0x25c01a811b01fd))))) (q (q (q (q (w 0x5cc3ea81710012 0x2dc4ca813d0d56 0x52c09c40ff8426 0x2dc0634109812e) (w 0x5205bc21301fe 0x5c03c80a50146 0x29c2eb40158426 0x46405280d300f2)) (q (w 0x80407082bf0012 0x29e285813103f6 0x1f5406580a50071 0x30404b87d302e6) (w 0x28c07240398426 0x4c40c484190147 0x24c4c340c1802e 0x2404e8091010a))) (q (q (w 0x16c03b80e30572 0x15c0fd82010146 0x7cc03c405b8182 0x1de0fd80a3014e) (w 0x11dc108820f0015 0x1f9c306883f0872 0x21ec3c585528017 0x179c301863f0752)) (q (w 0x181c17b82f50016 0x1e5400540918842 0x182c040400b8fce 0x1ec4108820f0bee) (w 0x54c07d81410ac6 0x2c30187fb10f6 0x108404883ef07e2 0x24e0b283208103)))) (q (q (q (w 0x242a04ec2130175 0x36401a82e105fa 0x30c03982a1027a 0x47403c402d805a) (w 0x26141cb85a300fa 0x117400980af001e 0x21407540738406 0x21605b80a101f2)) (q (w 0x10d449484a101ed 0x28605e81b302a2 0x8c0558099022d 0x85405e80a1012e) (w 0x2a408f80248047 0x25c0d981511106 0xbe01780ab04e2 0x12c04cc3d500d5))) (q (q (w 0xf7424f805c8143 0x16a02ec04b00d2 0x15c07180930406 0x20200bc0c1002e) (w 0x1a406080210406 0x183c1a087a480af 0x16ec10885850f26 0x22c1d38051009e)) (q (w 0x2c301863f02ae 0x1c404883f107de 0x154043800300ae 0xf4210802b002e) (w 0x1a402580210142 0x75c3df80268017 0x4c02382f305de 0x11a00bc17b018a))))))) (q (q (q (q (q (q (w 0x5940b3800d05e6 0x5c01f80e30166 0x20fc2df85e70c06 0x13e42c2864100ca) (w 0x101c01e84210056 0x2c01880530142 0x51c162843e802f 0xfbc02885990b76)) (q (w 0x17dc0cd819f033a 0x19405c896108ee 0xc2c2860f0c82 0x5ec00b8055010e) (w 0xa34018803d0842 0xac010800b00a6 0xbcc2648046802f 0x180c1278449007e))) (q (q (w 0x1c40ac883f02c2 0x14c018828d002e 0x108401580210016 0x33a005c0a1007a) (w 0x8c00bc271042a 0x11a44138094804f 0x94051895b008e 0x3c40e81db0212)) (q (w 0x9c410a803d0406 0x3e0118003010e 0x174414583410aa5 0xb6c0cc80010242) (w 0x13bc23b84790286 0x18342db864300ce 0x234430187990fce 0x9c029800f00e2)))) (q (q (q (w 0x8c02a80870006 0x108401580a10016 0xf440258069007a 0xf5402540018096) (w 0x12c07480008007 0x10401680148003 0x284060809d0106 0x24c082400b8002)) (q (w 0xe5c03c80a501a2 0x9c414189850062 0x132402280770a16 0x284005800100e6) (w 0x38c03e400f8096 0x4007800d002b 0x38c061400d8142 0x4073800d0082))) (q (q (w 0x1452006c00f0142 0x1174101801b002a 0xf6c1ac40158002 0x16b406f85c50ba6) (w 0xc414680ef1266 0xec05684f90042 0x1a40258053049e 0xbb400383588037)) (q (w 0x17dc2ff88110b8e 0x23402c810307b6 0x6c011801f00aa 0x224021801500e2) (w 0xfc059800d008e 0x14c0508407001e 0xac00084f90016 0xf440258069000a))))) (q (q (q (q (w 0x1e02680018096 0x12c074800100e9 0x12a006c4430017 0x62007c007092a) (w 0x1a431b86410f7e 0x57a00ac0070096 0x16144b280b10092 0x130400a85ab0bd2)) (q (w 0x1c01f80b30986 0x16f41ed805c8037 0x1f641b183ab058e 0x190431f85e90b0a) (w 0x84018801b0f02 0xfc059830902f6 0x12c06b80530026 0x26200dc00b001a))) (q (q (w 0x12c00d801f805e 0x1b200dc02b0016 0x1ac000800b010a 0x18a011c04b07aa) (w 0xcc1d4896507e2 0x109c2fd85ab0bd2 0x5ec0818015084a 0x3426084c3001e)) (q (w 0x7429e400d800e 0x190431f85fb0fb2 0x5ec3c083db07ba 0x224006804b001e) (w 0x8401180530062 0x12a006c01b0056 0xf44006800b003e 0x3602580e90096)))) (q (q (q (w 0x25c047809b0069 0x20c3ea80a30012 0x2654063813d02e6 0x2c10980a1010a) (w 0xb7c1c240098002 0x6040bf85030882 0x10940198965047a 0x16ac2c2861b01aa)) (q (w 0x174c31c86310bf6 0x7b40308019002a 0x125403880f50f7e 0x1a4003828d001a) (w 0x60403d401b8096 0x96c4b2823d01ba 0x1fc02f81a1016a 0x1741ee849f0b42))) (q (q (w 0x186c212842707b6 0x16ac2c287d90b66 0x6c320863f0c86 0xc414680a1080e) (w 0x11d407a800900a6 0xac24a800d00e2 0x1a400383090042 0x2602583d10096)) (q (w 0x2144ca80c70071 0x4005842d0426 0x25940bf823c8037 0x109421388e10066) (w 0x5408185fb0b56 0x3c40298031051a 0x125403880f5008e 0x12c0038021001a)))))) (q (q (q (q (w 0x3401b802b0036 0x12c00483d500d6 0x7c02583d10002 0x12c1e8800b0096) (w 0x784025809f0013 0x154004c00b0012 0x184412a8478801b 0x6431b86390b0a)) (q (w 0x94c0f680fd0c66 0x34007802b00de 0x24003804b00d2 0x8400ac08d0002) (w 0x5e00480170012 0x40200ac0090029 0x9c40e2822b0146 0x6600580130212))) (q (q (w 0x2fc17e80ed0255 0x52c06680c9085e 0x85400981090032 0x2c000800904e2) (w 0x18e430b80288027 0x1e443f383dd0f96 0x11c47f83db0bee 0x1ac029817b0026)) (q (w 0xac00b806f0006 0x1a400380150042 0x24000800d0096 0x278c1ee80f28007) (w 0x24000804b00d2 0x18443e580da8003 0x51400086390c62 0xc03883db020e)))) (q (w 0x54010808d0056 0x12c007800d000e 0x602583d10012 0x440354003800a) (w 0xc000800b079e 0x96 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2474100 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 0x7c02e80f003a) (lf 548883) (lf 548883)) (lf 0x7582b41560a3) (lf 630853) (lf 0x7883bc1ce0af)) (node (lf 270353) (lf 3691405331) (lf 0x7c8364192099) (lf 69826438225983)) (node (lf 50031738724379) (lf 1548475) (lf 0x7083781b00a0) (lf 3195211)) (node (lf 6644097059) (lf 630853) (lf 61030076801067) (lf 16107233392))) (node (node (node (lf 565253) (lf 0x7e03680f805a) (lf 565253) (lf 565253)) (lf 11879686315) (lf 7449731143) (lf 1974385)) (node (lf 10403111059) (lf 0x7a02f01640a4) (lf 0xde06d834819409a) (lf 3227907)) (node (lf 4093878299) (lf 69823216705591) (lf 15504007331) (lf 3342703)) (node (lf 1368103) (lf 0x73832418e0c3) (lf 0xee07583881940aa) (lf 15033573472))) (node (node (node (lf 0x420050018008002400c004) (lf 0x7f03a80fc06a) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 4228243495) (lf 62127843418185) (lf 0x1e20ee07603a01a00b0)) (node (lf 30238650343447) (lf 0x5f02dc1640a6) (lf 1826911) (lf 3293455)) (node (lf 4228112407) (lf 0x7f82fc17609f) (lf 60480052543526) (lf 13422362629)) (node (lf 0x7382dc1520a7) (lf 0x7483441920c5) (lf 0x7883b41d60cd) (lf 0x7502600d4018))) (node (node (lf 253969) (lf 62125695688745) (lf 0x1c00d10670330190090) (lf 2039929)) (node (lf 0x3800c8058028008) (lf 0x3e01e00ec05401a) (lf 0x70837c1b609f) (lf 3162411)) (node (lf 10805829789) (lf 6644342851) (lf 0x7883a41ce0a9) (lf 17046741118)) (node (lf 0x3801800a4048008) (lf 0x6783341960c3) (lf 69826572574799) (lf 0x5d02d8074036)))) (node (node (node (node (lf 1597573) (lf 0x7003200c0048) (lf 1597573) (lf 1597573)) (lf 0x7582ec15e0ab) (lf 15906480331) (lf 0x7783ac1ce0cf)) (node (lf 1319057) (lf 1532083) (lf 0x7c0364190098) (lf 69826371108926)) (node (lf 0x23405a00f0070036012) (lf 12685107373) (lf 1859683) (lf 3178833)) (node (lf 11476983971) (lf 0x660314184084) (lf 0x6c035818809402a) (lf 17046683655))) (node (node (node (lf 1613957) (lf 0x7803800e0060) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 14966989007) (lf 0x7103701b00a0030)) (node (lf 0x1a40b204d0258128093) (lf 0x7a02f0148094) (lf 1024091) (lf 3227913)) (node (lf 499741) (lf 69823216672799) (lf 7315677221) (lf 1105925)) (node (lf 56628540153895) (lf 0xe6064031c184086) (lf 8389501035) (lf 16643981329))) (node (node (node (lf 0x190098048022410c084) (lf 0x7e03e00f8078) (lf 0x190098048022410c084) (lf 0x190098048022410c084)) (lf 11879702699) (lf 0x5400e00510270130090010) (lf 811059)) (node (lf 3691241495) (lf 0xbe05b82c814c096) (lf 69825498701903) (lf 3277077)) (node (lf 10805829783) (lf 12819341489) (lf 0x7783a41ce0c7) (lf 15033171973)) (node (lf 0x7382dc15e0a7) (lf 0x748344192089) (lf 0x7e83c41da0cd) (lf 0x7f02600fc018))) (node (node (lf 0x21c04e0170078020006) (lf 11879702701) (lf 14698569923) (lf 16712106200)) (node (lf 0x6c826412e095) (lf 0x5f82f417609b) (lf 0x7f837c1b609f) (lf 3178809)) (node (lf 15100813471) (lf 13356277955) (lf 0x7c83c41d20c9) (lf 11275395112)) (node (lf 0x7482c41520a5) (lf 0x75836c19a0cb) (lf 69826438324303) (lf 0x7302d80cc036)))) (node (node (node (node (lf 1335443) (lf 0x7c03200f0048) (lf 1335443) (lf 1335443)) (lf 0xea05d02b81560a2) (lf 0xec06803341940c4) (lf 0x7f83bc1ce0cf)) (node (lf 1543675923) (lf 12282388643) (lf 51683154018330) (lf 17114579134)) (node (lf 0x6d82ec13a09b) (lf 1548461) (lf 811043) (lf 3342685)) (node (lf 2751766563) (lf 56629748359235) (lf 0x7683ac1c60cb) (lf 11274616849))) (node (node (node (lf 319495) (lf 0x7503980d4066) (lf 319495) (lf 319495)) (lf 15906218149) (lf 16040714443) (lf 0x7883bc1d20d1)) (node (lf 1946361877) (lf 30239992635415) (lf 794701) (lf 3244301)) (node (lf 10805813397) (lf 12819325087) (lf 7248560164) (lf 1187973)) (node (lf 0x49806c02e014009c044006) (lf 40136872591368) (lf 8389533805) (lf 17046839422))) (node (node (lf 630801) (lf 11745452199) (lf 0x78834419e0cd) (lf 2007219)) (node (lf 0x5b827c132097) (lf 66524279021593) (lf 6376087583) (lf 3211553)) (node (lf 12819095707) (lf 0x5f02f01600a0) (lf 0xee074039c1c40c6) (lf 15704342533)) (node (lf 0x1cc0b6057029c144086) (lf 0x1d00d80648318188088) (lf 0xfc07683a81980ac) (lf 0x6d02a00b4028))) (node (node (lf 1302663) (lf 11879686313) (lf 6375923735) (lf 8389500989)) (node (lf 0x6c826412a089) (lf 0xbe05e02ec16409a) (lf 1843297) (lf 3277117)) (node (lf 15100813465) (lf 14161600707) (lf 0xf807803a41cc0c8) (lf 13422878792)) (node (lf 0xe805802a414c088) (lf 0x75836c1960c3) (lf 0x5b80e006f035019809c02e) (lf 0x7e02d80f8036)))) (node (node (node (node (lf 1089541) (lf 0x7303680cc05a) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 7449747535) (lf 0x1e00ef075039819c0ae)) (node (lf 0x3200d0058028013) (lf 12013838485) (lf 0x6f036c1a40ca) (lf 3162371)) (node (lf 0x6d82ec136093) (lf 16980091037) (lf 7181459523) (lf 3342701)) (node (lf 11342749859) (lf 6912794691) (lf 0xee07603ac1c40ca) (lf 13422362641))) (node (node (node (lf 1368199) (lf 0x7f03980fc066) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 0x1dc0de068033c1940c6) (lf 0x7883b41d20b1)) (node (lf 10537345173) (lf 0x3801b80c804c016) (lf 8389402653) (lf 3162383)) (node (lf 4228128799) (lf 17114325175) (lf 1892455) (lf 12214255621)) (node (lf 0x5b82a414e0a3) (lf 0x7483441920c7) (lf 8389501005) (lf 0x640260090018))) (node (node (lf 1417373) (lf 16040452263) (lf 0x70834419a0c9) (lf 0x7a03881a40b2)) (node (lf 1253401) (lf 34638576115755) (lf 8523603999) (lf 3309861)) (node (lf 14966841503) (lf 12752126112) (lf 0xee074039c18c0a6) (lf 16644087928)) (node (lf 26940786647049) (lf 58829979639883) (lf 69826572574827) (lf 0x7802a00e0028))) (node (node (lf 1695903) (lf 0x1e00b105702b0150090) (lf 6308806678) (lf 16980541628)) (node (lf 0xd8050026412c088) (lf 1548349) (lf 0x70837c1a20a1) (lf 3162439)) (node (lf 2885984291) (lf 1613893) (lf 0xf807803a41900a8) (lf 15436144742)) (node (lf 0x25406a01700b0056022) (lf 5167996997) (lf 0x7883bc1d60cf) (lf 0x7002e80c003a))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7e02e80f803a) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x7582ec15a0ab) (lf 893005) (lf 0x7f83c41de0cf)) (node (lf 401425) (lf 3959840803) (lf 0x7c03801b20c8) (lf 8523726942)) (node (lf 32437673615379) (lf 12685107373) (lf 0x7083781a00a0) (lf 3244363)) (node (lf 11208532131) (lf 0x66832418a0c3) (lf 0x6e03601ac0c404a) (lf 16644104312))) (node (node (node (lf 1122437) (lf 0x7f03680fc05a) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 7449862223) (lf 62129856946257)) (node (lf 14161207443) (lf 0x7a02f0164094) (lf 794715) (lf 3350935)) (node (lf 2214830101) (lf 69823216705583) (lf 15772442819) (lf 3252619)) (node (lf 56627600613411) (lf 0x73833c1920c7) (lf 1941613) (lf 15435874321))) (node (node (node (lf 0x420090018008002400c004) (lf 0x7c03c00f0070) (lf 0x420090018008002400c004) (lf 0x420090018008002400c004)) (lf 7449468967) (lf 62128917192781) (lf 0xf107703b01a00b0)) (node (lf 2080579607) (lf 0x5f02dc164096) (lf 6510338139) (lf 3326223)) (node (lf 6375596055) (lf 0x7f82fc16e0af) (lf 56631426072614) (lf 13422862408)) (node (lf 0x5b82bc14e0a3) (lf 0x7483641920c5) (lf 0x7883b41d60ad) (lf 0x7802600e0018))) (node (node (lf 385041) (lf 62125695672361) (lf 0x1e00d10670330190090) (lf 0x7c83d41d20d9)) (node (lf 0x38010006402c008) (lf 0x3c01d80c805401a) (lf 0x7f83841be0cf) (lf 3309867)) (node (lf 0x70828413e09d) (lf 5033746499) (lf 0x7c83a41ce0c9) (lf 1105937)) (node (lf 97318121824421) (lf 0x6d833c19a0cb) (lf 69826572574767) (lf 0x6402d8090036)))) (node (node (node (node (lf 1204359) (lf 0x7303200cc048) (lf 1204359) (lf 1204359)) (lf 0x7582ec1560a3) (lf 14027432133) (lf 0x7783ac1ce0af)) (node (lf 1450129) (lf 1466531) (lf 1794139) (lf 0x7f83bc1be0bf)) (node (lf 0x5d827c13a09b) (lf 12685107357) (lf 843875) (lf 3211601)) (node (lf 12013854883) (lf 0x66032018a084) (lf 0x6e035818809402a) (lf 17046757502))) (node (node (node (lf 1105927) (lf 0x7c03800f0060) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 16040730831) (lf 62129789599792)) (node (lf 1220629) (lf 1499191) (lf 745501) (lf 3293449)) (node (lf 10805813403) (lf 0x27c03f01d00d805c01e) (lf 6644342821) (lf 1089543)) (node (lf 56628003266595) (lf 0xe6067031c184086) (lf 7315742797) (lf 16912449553))) (node (node (node (lf 0x1900a8048022410c084) (lf 0x7f03e00fc078) (lf 0x1900a8048022410c084) (lf 0x1900a8048022410c084)) (lf 11879702695) (lf 0x5400e00600288138098010) (lf 802866)) (node (lf 0x45806c01e00c005c024006) (lf 31339772715033) (lf 69825498701855) (lf 3277079)) (node (lf 12819112095) (lf 12819341473) (lf 0x7783a41ce0a7) (lf 15033475168)) (node (lf 0x16c0ae054029c144086) (lf 0x1d00d8068032418c0c4) (lf 0x7e83c41da0ad) (lf 0x5b02a006c028))) (node (node (lf 1302673) (lf 11879702697) (lf 14698569875) (lf 0x7c83d01d00d8)) (node (lf 0x6c8284132097) (lf 0x5f82ec16609b) (lf 0xe006f836819c09e) (lf 3211577)) (node (lf 10805813401) (lf 13624713411) (lf 0x7c83c41d20a9) (lf 12214919222)) (node (lf 0xb00548298148088) (lf 0x6d833c1960c3) (lf 69826438324271) (lf 0x7502d80d4036)))) (node (node (node (node (lf 1597587) (lf 0x7e03200f8048) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1695823) (lf 0x7f83bc1ce0af)) (node (lf 3422724115) (lf 12282388627) (lf 0x6f836c1a60cb) (lf 0x7f83b81bc0be)) (node (lf 0x5d827c136093) (lf 1548445) (lf 7181492323) (lf 3162463)) (node (lf 3020234789) (lf 5302198343) (lf 0x7683ac1960ab) (lf 12214255633))) (node (node (node (lf 581639) (lf 0x7803980e0066) (lf 581639) (lf 581639)) (lf 15906349229) (lf 14966972615) (lf 0x7883bc1d20b1)) (node (lf 0x22801c00c0054024004) (lf 34638307581975) (lf 1024097) (lf 3260685)) (node (lf 12684861589) (lf 17114325179) (lf 6577225764) (lf 10201636888)) (node (lf 0x4980cc02e014009c044006) (lf 43985364631560) (lf 7584194637) (lf 92369177608216))) (node (node (lf 0x21804c0160070020004) (lf 12819226795) (lf 0x70834419e0c9) (lf 1859795)) (node (lf 0x5b827c12e093) (lf 0x13801c80d8050018) (lf 69825364451407) (lf 3244321)) (node (lf 14966579355) (lf 12752224432) (lf 0xee074039c1c40a6) (lf 15704563818)) (node (lf 1384489) (lf 0x1d00d8068032418c088) (lf 0xfc07803b41980ac) (lf 0x7002a00c0028))) (node (node (lf 1433735) (lf 0x7882c415a0a9) (lf 770118) (lf 8389492796)) (node (lf 0xa004c8258128088) (lf 0xbe05e02ec15409a) (lf 6510338129) (lf 3277119)) (node (lf 0x1c00a104f0270130090) (lf 15235342531) (lf 0xf807803a41cc0a8) (lf 14630838362)) (node (lf 0xe805802a4148088) (lf 0xda06703301960c2) (lf 0x5b80fc06f035019809c02e) (lf 0x7f02d80fc036)))) (node (node (node (node (lf 73733) (lf 0x7503680d405a) (lf 73733) (lf 73733)) (lf 4094042157) (lf 6375989323) (lf 0x1fc0f007783a819c0ae)) (node (lf 10134659219) (lf 12684927125) (lf 0x6f036c1a409a) (lf 3187075)) (node (lf 0xba04f0270136092) (lf 1564735) (lf 7181459491) (lf 3162479)) (node (lf 11611185315) (lf 6912860231) (lf 0xee07603ac1c40aa) (lf 14630469649))) (node (node (node (lf 1630343) (lf 0x7803a80e006a) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 1712209) (lf 0x7883a41a20b1)) (node (lf 0x9c04c0254124084) (lf 0x3e01c00dc04c016) (lf 1024077) (lf 3211535)) (node (lf 6375612447) (lf 17114325167) (lf 56631493189671) (lf 12214902838)) (node (lf 0x7382a414e0a3) (lf 0x68832418e089) (lf 8389500973) (lf 0x6d02600b4018))) (node (node (lf 1679517) (lf 16040583343) (lf 0x78834419a0c9) (lf 16980582645)) (node (lf 18143619768341) (lf 34638576115739) (lf 0x5780fc06002f816809c01e) (lf 3227943)) (node (lf 1318945) (lf 12617908384) (lf 0xee073838818c0a6) (lf 16912449541)) (node (lf 0x3801800a404c024) (lf 58829979607107) (lf 69826572574823) (lf 0x7c02a00f0028))) (node (node (lf 1695919) (lf 1466419) (lf 0x7c83841b20c9) (lf 16980476092)) (node (lf 0xd80500264128088) (lf 68723570860077) (lf 0x7083641a20a1) (lf 3227975)) (node (lf 3422855203) (lf 565315) (lf 1925227) (lf 15704342535)) (node (lf 0x5d82bc15a0ab) (lf 630859) (lf 0x7883bc1d60af) (lf 0x7302e80cc03a))))) (node (node (node (node (node (lf 1204357) (lf 0x7f02e80fc03a) (lf 1204357) (lf 1204357)) (lf 0x5d82bc1560a3) (lf 14027432139) (lf 0x7f83c41de0af)) (node (lf 663569) (lf 3959840787) (lf 0x700364190098) (lf 8523726910)) (node (lf 50031738740763) (lf 12685107357) (lf 0xe106f03601a00a0) (lf 3293515)) (node (lf 11476967587) (lf 0xcc0640314184084) (lf 0x6e03601ac0c402a) (lf 16912449543))) (node (node (node (lf 1220741) (lf 0x7303800cc060) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 14027448523) (lf 62129789829200)) (node (lf 12013756563) (lf 0x7a02c8148094) (lf 8389402715) (lf 3178761)) (node (lf 270365) (lf 69823216705567) (lf 15772442787) (lf 3187075)) (node (lf 30239724216359) (lf 0x73833c18e0c3) (lf 7584194667) (lf 15704342545))) (node (node (node (lf 0x6482a4132089) (lf 0x7e03c00f8070) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 7449600047) (lf 62128917192777) (lf 0xf107703a01a00b0)) (node (lf 3691192343) (lf 0x5b82c814c096) (lf 8523620447) (lf 3178773)) (node (lf 6375858207) (lf 0x7f82fc16e09f) (lf 60480052314150) (lf 14630469637)) (node (lf 0x7382bc14e0a3) (lf 0x74832418a089) (lf 0x7e83b41d60cd) (lf 0x7c02600f0018))) (node (node (lf 647185) (lf 0x26003101700b0050010) (lf 0x1e00e00688338198090) (lf 0x7c83d01d00d8)) (node (lf 0x380100064028008) (lf 0x3e01d80c805401a) (lf 0x7f83841be09f) (lf 3178801)) (node (lf 10805829785) (lf 6644359235) (lf 0x7c83a41ce0a9) (lf 10201653272)) (node (lf 0x7482a414e0a5) (lf 0x75833c19a0cb) (lf 69826438324327) (lf 0x6d02d80b4036)))) (node (node (node (node (lf 1335431) (lf 0x7503200d4048) (lf 1335431) (lf 1335431)) (lf 0xba05702b01560a2) (lf 15906513101) (lf 0x7f83bc1d60cf)) (node (lf 1712273) (lf 1466515) (lf 6376087627) (lf 17114710238)) (node (lf 0x6d827c13a09b) (lf 0x7e82f41760ad) (lf 876643) (lf 3342673)) (node (lf 0x1c40b205502981480a3) (lf 1630279) (lf 0x7783b41d60cb) (lf 10200743953))) (node (node (node (lf 73735) (lf 0x7e03800f8060) (lf 73735) (lf 73735)) (lf 15906250925) (lf 13893198023) (lf 62129655382064)) (node (lf 1677893651) (lf 34638307680295) (lf 8389353549) (lf 3178765)) (node (lf 10537361557) (lf 12819325111) (lf 7315431461) (lf 1106053)) (node (lf 56628540137507) (lf 1646665) (lf 7315742765) (lf 16912621692))) (node (node (node (lf 237585) (lf 0x7f03f00fc07c) (lf 237585) (lf 237585)) (lf 12819243183) (lf 0x68833c19a0c9) (lf 2007267)) (node (lf 87421443301523) (lf 66524279136297) (lf 6376087631) (lf 3277083)) (node (lf 14966595743) (lf 12819243169) (lf 0x77839c1c60c7) (lf 15435874309)) (node (lf 0x1cc0ae054029c144086) (lf 0x1b00d00648318188088) (lf 0xfc07803b41d40cc) (lf 0x5d02a0074028))) (node (node (lf 1433745) (lf 0x7882c415e0a9) (lf 565269) (lf 16712007896)) (node (lf 88520954912905) (lf 0x5f82ec15609b) (lf 0xfe070037c19c09e) (lf 3309881)) (node (lf 0x70828413a099) (lf 15235326147) (lf 0x7883a41920a9) (lf 12482723847)) (node (lf 0xe805802a414c0a4) (lf 0x75833c1960c3) (lf 69826438291535) (lf 0x7802d80e0036)))) (node (node (node (node (lf 1597603) (lf 0x7f03200fc048) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 5436465223) (lf 0x1fc0f007783a81cc0ce)) (node (lf 1812127763) (lf 12550824099) (lf 0x6f836c1a609b) (lf 0x7f83b81bc0be)) (node (lf 0x6d827c136093) (lf 2072765) (lf 6913024067) (lf 3318163)) (node (lf 0x24802c0140094044004) (lf 56630151028807) (lf 0x7783ac1c60cb) (lf 12215001142))) (node (node (node (lf 1122439) (lf 0x7c03980f0066) (lf 1122439) (lf 1122439)) (lf 0x1d80bc05802b41540a4) (lf 16040714439) (lf 0x7883bc1a20b1)) (node (lf 10268876947) (lf 0x3e01c00dc064026) (lf 794653) (lf 3293453)) (node (lf 0xbc0500274134094) (lf 12819292335) (lf 59380205125668) (lf 11274616837)) (node (lf 0x4980cc036017009c044006) (lf 43985364615176) (lf 7584194605) (lf 0x5b026006c018))) (node (node (lf 1286277) (lf 16040452267) (lf 0x78834419e0c9) (lf 1859763)) (node (lf 0x9e04c025c124086) (lf 1531963) (lf 69825364451359) (lf 3277089)) (node (lf 12819095703) (lf 12752224416) (lf 0x1dc0e8073838818c0a6) (lf 16107044869)) (node (lf 31338833174565) (lf 0x1d00d80680324188088) (lf 1957999) (lf 0x7302a00cc028))) (node (node (lf 1695879) (lf 16174686381) (lf 770070) (lf 16980541676)) (node (lf 0xd8050026412c094) (lf 0xbc05d82c815409a) (lf 53332622835744) (lf 3309887)) (node (lf 1335331) (lf 14161633475) (lf 0xf007483981900a8) (lf 15033491552)) (node (lf 1400875) (lf 0xea06703301960c2) (lf 0x7883bc1d60e7) (lf 0x6402e809003a)))) (node (node (node (node (lf 172037) (lf 0x7803680e005a) (lf 172037) (lf 172037)) (lf 4094009381) (lf 7449731147) (lf 0x1fc0f0077839819c0ae)) (node (lf 10403094675) (lf 16443023509) (lf 0x6f036c19409a) (lf 3195139)) (node (lf 0xda04f0270136092) (lf 34638576148527) (lf 15772475619) (lf 3285391)) (node (lf 11611218085) (lf 0x5180cc04e024011c084006) (lf 0xee07603ac1940aa) (lf 14630920282))) (node (node (node (lf 1122313) (lf 0x7c03a80f006a) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 53331750412361) (lf 0xf107703b01d00d0)) (node (lf 1237015) (lf 0x3e01b80c804c016) (lf 1024029) (lf 3244303)) (node (lf 2080595991) (lf 17114325151) (lf 61029808136231) (lf 12482723845)) (node (lf 0x5b82bc1520a7) (lf 0x7483641920c7) (lf 0x5b00f807003681a809802c) (lf 0x7002600c0018))) (node (node (lf 1679533) (lf 0x1dc0be05802bc1540a6) (lf 0x7883841a20cd) (lf 2040053)) (node (lf 18143619768329) (lf 0x3e01e00ec06402a) (lf 0x70837c1b60cf) (lf 3309863)) (node (lf 0x24002100f0070030010) (lf 4765294659) (lf 0x7c83c41d20e7) (lf 16912523388)) (node (lf 0x380148098048008) (lf 0x29405a0270130096042) (lf 62129856897103) (lf 0x7e02a00f8028))) (node (node (lf 0xce0570278120086) (lf 3959873587) (lf 0x708364192099) (lf 0x7e83d01d80bc)) (node (lf 1269787) (lf 68723570860061) (lf 0x7083781b00d0) (lf 3342663)) (node (lf 2886000675) (lf 5167980613) (lf 61030211084363) (lf 15704580202)) (node (lf 0x7582bc15a0ab) (lf 5436448837) (lf 0x7f83c41de0e7) (lf 0x7502e80d403a))))) (node (node (node (node (node (lf 1335429) (lf 0x6d03200b4048) (lf 1335429) (lf 1335429)) (lf 0x7582bc1560a3) (lf 13758980293) (lf 0x7f83bc1d60e7)) (node (lf 1187977) (lf 1499315) (lf 0x7c03801b2098) (lf 8523595838)) (node (lf 50031738707987) (lf 16980091067) (lf 0x7083601a00a0) (lf 3342667)) (node (lf 15235063971) (lf 0x640314184084) (lf 0x6e03601ac09402a) (lf 16912539772))) (node (node (node (lf 1351813) (lf 0x7503800d4060) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 14027448519) (lf 62129789829168)) (node (lf 14161240211) (lf 0xf405e02c8148094) (lf 745549) (lf 3211529)) (node (lf 237589) (lf 69823216672815) (lf 0xea073038c1840a2) (lf 3219847)) (node (lf 56628003282983) (lf 0xce064031c184086) (lf 68727060930667) (lf 16107044881))) (node (node (node (lf 0x150098048022410c084) (lf 0x7f03c00fc070) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 0xdc03e01800bc054026) (lf 0x5400c00510270130090010) (lf 0xf107603a01a00b0)) (node (lf 3691175955) (lf 0x5f02dc14c096) (lf 6510338079) (lf 3227925)) (node (lf 10805829787) (lf 0x1fc0bf05d02d815c09e) (lf 0x74839c1c60a7) (lf 14630821978)) (node (lf 0x7382dc14e0a3) (lf 0x7483641a20c9) (lf 0x7e83b41d60ad) (lf 0x7e02600f8018))) (node (node (lf 385055) (lf 0x26007001880b8058010) (lf 0x1e00e00688338190090) (lf 16712106216)) (node (lf 88520954929301) (lf 0x5f82f41760ab) (lf 0x7f837c1b60cf) (lf 3211569)) (node (lf 0x70828413e099) (lf 0x620250118088043) (lf 0x74839c1920a9) (lf 11274616839)) (node (lf 97318121808009) (lf 0x6d83341960c3) (lf 61030076833839) (lf 0x7002d80c0036)))) (node (node (node (node (lf 1597575) (lf 0x7803200e0048) (lf 1597575) (lf 1597575)) (lf 0xea05702b01560a2) (lf 15906480325) (lf 0x7f83bc1d60af)) (node (lf 1204243) (lf 12550856883) (lf 6376087579) (lf 17114710206)) (node (lf 0x6d8274136093) (lf 0x7e82f417609d) (lf 811075) (lf 3195229)) (node (lf 1351717) (lf 4899528771) (lf 0x7783b41d60ab) (lf 10201735192))) (node (node (node (lf 188423) (lf 0x7f03800fc060) (lf 188423) (lf 188423)) (lf 12684992677) (lf 14966972619) (lf 0x7883bc1da0e9)) (node (lf 1946329107) (lf 34638307680279) (lf 8389353501) (lf 3195149)) (node (lf 12684861595) (lf 12819325103) (lf 7248560196) (lf 1089553)) (node (lf 56628540203047) (lf 43985364631620) (lf 68726792478765) (lf 17046683665))) (node (node (lf 368657) (lf 16040468655) (lf 0x70834419e0cd) (lf 2007251)) (node (lf 0x5b826412e093) (lf 66524279136281) (lf 8523604059) (lf 3178785)) (node (lf 10671579287) (lf 12685025441) (lf 0x77839c18e0a7) (lf 15436128358)) (node (lf 0x1cc0b605702a014e086) (lf 0x1d00d00648318188088) (lf 0xfc07803b41d40ac) (lf 0x6402a0090028))) (node (node (lf 1695889) (lf 16174686383) (lf 557076) (lf 2072701)) (node (lf 0x6c8284132095) (lf 0xbe05e02ec1640aa) (lf 0xfe06f836819c09e) (lf 3178813)) (node (lf 15100813469) (lf 13624729795) (lf 0x7c83a41920a9) (lf 12483354682)) (node (lf 0xe80548298148088) (lf 0x75836c19e0cb) (lf 69826438291503) (lf 0x7c02d80f0036)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7003680c005a) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 7315234859) (lf 6376005711) (lf 0x1fc0f007783a81cc0ae)) (node (lf 3422740499) (lf 12550824083) (lf 0x6d834c19609b) (lf 0x7f83b81bc0be)) (node (lf 0x6d82ec13e09b) (lf 16980091053) (lf 6913024035) (lf 3195245)) (node (lf 95119098552483) (lf 6912811079) (lf 0x75838c1960ab) (lf 12482723857))) (node (node (node (lf 1237127) (lf 0x7e03980f8066) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 16040845519) (lf 0x7883b41d20d1)) (node (lf 10537312403) (lf 0x3e01c00dc064016) (lf 8389402701) (lf 3326221)) (node (lf 1302559) (lf 12819292319) (lf 7248314404) (lf 11275378728)) (node (lf 96218610196643) (lf 0x74832418e0c5) (lf 68727060930605) (lf 0x5d0260074018))) (node (node (lf 1417349) (lf 12819226791) (lf 0x7883841a20cf) (lf 1728691)) (node (lf 0xb604f025c124086) (lf 34638710399019) (lf 8523604047) (lf 3227941)) (node (lf 14966579351) (lf 0x5f02f01600a0) (lf 0xe8073838818c0a6) (lf 16107217008)) (node (lf 31339370061861) (lf 1663051) (lf 62129856929895) (lf 0x7502a00d4028))) (node (node (lf 1433759) (lf 16174686377) (lf 573462) (lf 0x7e83d01d80bc)) (node (lf 0xd804c8258128088) (lf 0xbe05d82c815409a) (lf 0x70837c1b20a1) (lf 3350935)) (node (lf 2617548835) (lf 0x1c40d206503181880c3) (lf 0xf807483981900a8) (lf 15435874311)) (node (lf 0x25403a01700b0056022) (lf 1679437) (lf 0x7f83c41de0eb) (lf 0x6d02e80b403a)))) (node (node (node (node (lf 303109) (lf 0x7c03680f005a) (lf 303109) (lf 303109)) (lf 7315234853) (lf 6375989319) (lf 0x1fc0ef075039819c0ae)) (node (lf 14161191059) (lf 0x5e02c8148094) (lf 0x6d834819409a) (lf 3219847)) (node (lf 1286173) (lf 34638576148511) (lf 15504007363) (lf 3309935)) (node (lf 0xac0540294144084) (lf 0x67832418e0c3) (lf 0xec07583881940aa) (lf 15033171985))) (node (node (node (lf 40134926082057) (lf 0x7e03a80f806a) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 62127843434569) (lf 0xf107703b01d00b0)) (node (lf 1677910035) (lf 0x5f82dc14e097) (lf 0x2b807c030016809801c) (lf 3260687)) (node (lf 6375596059) (lf 0x7f82fc1760af) (lf 60480052543558) (lf 12483338298)) (node (lf 0x7382bc1520a7) (lf 0x6c83441920c5) (lf 0x7e83c41da0eb) (lf 0x7302600cc018))) (node (node (lf 0xcc0560270120084) (lf 1450033) (lf 0x7883841a20c9) (lf 2072821)) (node (lf 0x38010006402c014) (lf 0x3e01e00ec06401a) (lf 0x7f83841be0db) (lf 3326247)) (node (lf 0x2400600108078038010) (lf 5033730115) (lf 0x7883a41ce0c9) (lf 17046683653)) (node (lf 0x3801800a404c008) (lf 0x29406a02d013809804b) (lf 62129856897071) (lf 0x7f02a00fc028))) (node (node (lf 139273) (lf 3691405347) (lf 0x7c83841b2099) (lf 2089087)) (node (lf 32437539397651) (lf 0x13c01e80e805801c) (lf 0xe106f03601a00a0) (lf 3162443)) (node (lf 3422871587) (lf 598085) (lf 61030211084331) (lf 16107044871)) (node (lf 0x5d82b41560a3) (lf 663629) (lf 0x7883bc1ce0cf) (lf 0x7802e80e003a))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1662427c1c10aad 0x1a2428c36d06d6 0x1c9c35d48538d76 0x215600180690d3a) (w 0xdda42bc1ad035e 0xdfc404485987d6 0x2176190868490b7 0xbc2427c655109d)) (q (w 0x126242fc2890602 0x17a430c3ef09ce 0x14fa2e2c5c70b8a 0x1c9438445c7872e) (w 0x1c9435648638d72 0x219600180530d32 0x219e29183f10b3d 0x150234cc6990005))) (q (q (w 0x1a7c35748698bae 0x1aec435c0530d5f 0x8cc204805e8d77 0x1712436c59b0b42) (w 0x147432c486f861e 0x21ce06282b690e3 0xbc243ac37b0a5d 0x46424d48778662)) (q (w 0xbc40ac849a90f3 0x324063885690f7 0x21fe301868c90fb 0x2092440c409093d) (w 0x14342c548838bae 0x221612d807c8b17 0x221e28685a90b05 0x1682444c65d0cb1)))) (q (q (q (w 0x16942c2488b8bea 0x82c2d0488d8a1a 0x221621a8884911f 0x1a7c34e850f0005) (w 0x224623f86688d3f 0x14ca449c50b0a61 0xc5433b489586fe 0xb1244cc65f112f)) (q (w 0xc541ad489b850e 0x13341cd8472913b 0x1bee39186fa899b 0xe6c23984230a7d) (w 0x22861218684913f 0x1b6a451c65b0ccd 0x142c29946db8e46 0xe561ca853e914b))) (q (q (w 0x19aa453c5db0d09 0xc5c02f48a98cba 0x22ae13b81f0862f 0xb0a456c27706b5) (w 0xccc42f48af850e 0x22ce26086869163 0x22d6010801d08dd 0x199a45bc5fd0d1d)) (q (w 0xa3c16148b98aca 0x22f613b83589177 0x1a0a45fc5e10d05 0x224a460c4730842) (w 0xa2417848c38b62 0x1a1c2118684918b 0x22a62b788a8918f 0x19a2464c5cb00bd))))) (q (q (q (q (w 0x106434148cb8cba 0x233e26484f5119b 0x226a468c25700f9 0x184434648d38382) (w 0x235e262868691ab 0x22ea46cc1c10aa5 0x176c2a048bb865a 0xc4c05d48db8a16)) (q (w 0x150a46ec2a1054a 0x23861cb88df8a16 0x176c471c50b0a7d 0x239e19c88ae91cb) (w 0x2292464c5c91191 0x1d34474c021003e 0x23b62f6868291d7 0x13d2477c3150cf1))) (q (q (w 0xc6c46b48f1888a 0x1a435186c291e7 0x1b0e13b83508d47 0x23d614483010541) (w 0x2332389c7250e25 0x16c433948cd882e 0x23e628985c691ef 0x1bca227c44f0821)) (q (w 0x1a419586bf0e3a 0x23ee2fb868c8de7 0xb1247ec65d0ccd 0x6842a948ff8342) (w 0x16a43a849018a12 0x241619088d69207 0x3e2483c1a10ab5 0x9dc1a9490982e2)))) (q (q (q (w 0x24362ea86829217 0xa8a487c3a30aa1 0x11f42824911862a 0x245619c86909227) (w 0x1a5619d86050d29 0x245e21884250c89 0x17c48cc3190cf1 0x172e33a85cb0b92)) (q (w 0x154a48dc6010c89 0xc5a48ec601038a 0x7040f843178632 0x24860c182a4923f) (w 0x248e1b584070711 0x1c7a37fc7250dfd 0x1a42f886c10e2a 0x249e19c8358924b))) (q (q (w 0xd5a494c39708e5 0x1a62495c31b05f2 0xdfc29746998d36 0x24b625987a08d37) (w 0x192a356c6ad00a5 0x18bc33d492f8a1a 0x24ce1cb85429263 0x11da49ac3390d1d)) (q (w 0x1aec0344937818a 0x1a76393869c8d77 0x143449cc5a50a5d 0x24f617c82a09277) (w 0x19ca49fc27d0c95 0xe0429749418b52 0x150a2d5c50d0b56 0x168c33e49438352)))))) (q (q (q (q (q (w 0xdf61be852e928b 0xa824a3c5e50a81 0x13143414949850e 0x14fa4a6c5d91297) (w 0x149c32c494f8bca 0x254e0e3855692a3 0x1a324aac1c70ab5 0x11ac08d49578baa)) (q (w 0x256e2ec868292b3 0x19d24aec1870cb1 0x31423a495f8cb6 0xdcc1b683ce92c3) (w 0x44009852686e7 0x142c0d6854092c7 0x22c044889c92cb 0x259e28e8598913b))) (q (q (w 0x14ba4b4c1a90a81 0x258c32c496b8b46 0x25be2ea868e92db 0xbba4b8c31b0d1d) (w 0x14944474973851e 0x25d62ed8682911f 0x190a4bbc61d0b31 0x2f423a49798b46)) (q (w 0x25f605e847892f7 0x1a0a4bfc5b10a5d 0x1b540ae49818bca 0x260e03486bf0e3a) (w 0x11da4c2c0bd01e5 0x1af40344987872e 0x262615985448d7b 0x19624c5c39711c5)))) (q (q (q (w 0x11141d7498d851a 0x1754342498f872e 0x264e2fe868c9323 0xeba4cac31b0d09) (w 0x16c434d499786fe 0x181c34649998a16 0x2676052811a9337 0x19624cfc31b06ad)) (q (w 0x11c41d949a1851e 0x269614782c89347 0x11da4d3c50b12fd 0x1c7436549a9817a) (w 0x32e03480cb0d7e 0x1c6a365c38d1351 0xccc34b471b8e4a 0x26ae1b583f49353))) (q (q (w 0x20c235cc7250d71 0xfd24d6c50b0a1a 0xdd624d849d06ea 0x19e24d7c78300f9) (w 0x15ac33349b1860e 0x26d61a286909367 0x19124dbc33b0d1d 0x1a3a4dcc26d0c0a)) (q (w 0x23424ddc605067e 0xdfc40348d18072 0xcdc06882c2937b 0x270620a8472937f) (w 0xe9c21384350c81 0x254e29089529387 0xca44e2c4d90d0d 0x27261cb8478938f))))) (q (q (q (q (w 0xb7a4e5c1c70591 0xb024e6c27d0642 0x1c9437c49cf8382 0x25b6053896c8df3) (w 0x17362e6805d0b9d 0x21b22e7c5a30b35 0x21b617b82ef025e 0x19124e8c50b0a81)) (q (w 0xbe433949d388be 0x275e14482ee93ab 0x1a24ecc20b05dd 0x63c0f9486390c6) (w 0xbcc14a820e93b7 0x181c34b42f385e2 0x277e32e88f493bb 0xbba4f0c20f05dd))) (q (q (w 0x18b24f1c18b0312 0x16c44ea44198832 0x279e02280f293cb 0xad24f4c3070ced) (w 0x1b9a4f5c23b0472 0x99613280530d5e 0x191234ec69d0005 0x19ca357c63f081a)) (q (w 0x133c23946e78b4e 0x14c38a86b493db 0x27be26586868d6b 0x90c15a49f18652) (w 0x130434949f3848a 0x138c34949f58baa 0x27e6260869093ef 0x83a4fdc4df0d21)))) (q (q (q (w 0x1ae403449fd844e 0x27fe10182ee8d73 0x28062e085c300bd 0xd52501c15305e1) (w 0x164c24f4a058256 0x282602280fa940f 0x1662505c3ef0871 0x28361f7851d0c12)) (q (w 0x1262507c65b13d1 0x10ac3234a118c9e 0x16fc33b4a138c7e 0x13f40b88488942b) (w 0x133c3434a178a06 0x286e22683cc9433 0x3e250ec3ef0931 0xa3c4e74a1f808a))) (q (q (w 0x6640ce820e9443 0x248e01489229447 0x67a4d5c4071355 0xa41c5419f804e) (w 0xe1601483848717 0x7321c4c0290711 0xe40e841cd8072 0x35e01b80d683a3)) (q (w 0x73a0e5c0390395 0xdc06a41cf8072 0x221601d888481ab 0x1220b9c08902e5) (w 0xd40234049806a 0x9e60458278808f 0x118a05dc0250175 0x2342324463811a))))))) (q (q (q (q (q (q (w 0x1186046846088cb 0xe1a025c0350095 0xec1d443878052 0xe9e01d83a68753) (w 0x119a1d5c03b0755 0x740594467811a 0x112604284488167 0x102225c0850895)) (q (w 0x6c02140418036 0x10e04284468037 0x6d21cec0330739 0xc40d841b58062) (w 0x6ce01881b28363 0x57a0cac01f0329 0x2040ae415f8102 0x111e28e888a82bb))) (q (q (w 0x2472133c08304cd 0x19744d9488b8a42 0x272e14889ca923b 0x23e2512c65f11dd) (w 0xa444904a278bae 0x25b6052896c9243 0x215a4e1c03b1385 0xbc43e48578062)) (q (w 0xe350800290fb 0x14a350c6b300a5 0x1adc02946b18d62 0x1ace35f806880a7) (w 0x1b82034c6c100d1 0x1c9c38046b78e4a 0x1b06393870e8d7f 0x1aa2370c7270e2d)))) (q (q (q (w 0x1c8c36346a98e46 0x1b5e39186d68d8f 0x1a82001c7230005 0x1c7435946a18e3a) (w 0x1aae38a86aa8d67 0x1a2380c7150e09 0x1bdc36f40698e2a 0x14e37b80528dbf)) (q (w 0x5a01bc037002d 0x1ca400b407580ea 0xae01580168def 0x5a01ac035002d) (w 0xec00b40398072 0x1c603880168077 0x5a039c073002d 0x1dcc00b47058ec6))) (q (q (w 0x1c563b780168e1f 0x5a38bc769002d 0x1d9400b471d8ef2 0x1c963b880168e47) (w 0x5a393c77d002d 0x1e0c00b47298f16 0x1d963ba80168ec7 0x5a3b4c787002d)) (q (w 0x1e0400b476b8ed6 0x2e005807c802f 0x1f2006c00d00f9 0x1cb403e400f801e) (w 0x106016804080fb 0x10200dc02d0035 0x1fc00d402d80fe 0x10601180488037))))) (q (q (q (q (w 0x12a023c023008d 0x6437b40498046 0xae395802a8097 0x1c1201ac0230069) (w 0x1cc403e46f78e5e 0x1c163a3870e80fb 0x1c5a387c73f0e29 0x1d3c38e47158e6e)) (q (w 0x1c7639987228e2f 0x1c9a391c7430e49 0x1d8439447258ea6 0x1ca63ac87628e4f) (w 0x1da2396c74b0ec9 0x1cec3b547318eba 0x5e3ab80168e8f 0x16823abc1931125))) (q (q (w 0xdda3aec599044e 0x158c335476387e2 0xa8c117819e8ecb 0x1d742e94769854a) (w 0x142c325476b8b32 0xec01c855a8edf 0x9c01282a88ee3 0x1dd602d811a8ee7)) (q (w 0x1de638284a50e59 0x8b43bec2210b35 0x3143f2478184f2 0x21c02447838f76) (w 0xaa4145819e8093 0x220c41340878546 0x1e2e28f85508f0f 0x13b2441c15701ad)))) (q (q (q (w 0x1962514c07500e2 0xa92515c5250516 0x13b2516c027004a 0x10dc30e8a2f80ee) (w 0x28ce19086869463 0x28d62d885a91075 0x1c9451bc50d0a5d 0x28ee2d4852e9473)) (q (w 0x28dc4204a3d935a 0x29060a9811a947f 0x28fc521c5a91081 0x251e2898946947f) (w 0x2916219842f06ed 0x832523c55f0aa1 0x1ec21785a10eba 0x292e50085989493))) (q (q (w 0x29361058a010b35 0x632527c1c50ab5 0x5ca528c25504b2 0xfc0f04a53829a) (w 0x16a43f54a5585a2 0xb3c16687b294af 0x1f2c16887b48f67 0x82c43647b38f66)) (q (w 0x10a421983d294b3 0x29760fe859c94b7 0x208a52fc27d0569 0x205a530c82f0986) (w 0x298653084c5099e 0x732531c27d0edd 0xc642e24a658522 0x1d5a18cc6750cf2)))))) (q (q (q (q (q (w 0x343824a678b5a 0x1e763ce800f0016 0x29a6042808109e9 0x1aea535c55d0ccd) (w 0x18aa536c3250646 0x10d41d34a6f84c2 0x29ce19082b694e3 0x6d253ac1a9128d)) (q (w 0x6d60f081df02ee 0x29de0d381a310a9 0x190a53cc5190c95 0x1ddc35d4a7b84ea) (w 0xc943434a7d8f46 0x16f4029871894ff 0x12d4258886a8e33 0x2a0e12f862a9503))) (q (q (w 0x1a12542c5f50aa1 0x145c42a4a878bd6 0x2a2e2e286769513 0x110e2d984430c49) (w 0x77a546c03f0769 0x2c01c4a8f807e 0x5341ab4a91801e 0x1494100859a9527)) (q (w 0x2a5e1bf8536952b 0x76a1b0c3610c95 0x20f211ec23d0486 0x20c0f042438a1a) (w 0xdfc23741e180fe 0x2a6e26284749533 0x209a54ec1890419 0x144434f4a9f8bca)))) (q (q (q (w 0x2a8621084728d3f 0x2252540ca8110a5 0xdfc1d84aa38a16 0xdfc1c683ae954b) (w 0x2aa626b88ec954f 0x19b2460c4d71181 0x158c3364aab8ad2 0x16040fc4aad8902)) (q (w 0x2abe2f288348b03 0x1c52558c00d0e51 0xe4c1d94ab3801a 0x8ec0ef443d887a) (w 0x4f404a8108956b 0xb7c2478686812b 0x4f620284608213 0x19ca247c1a90569))) (q (q (w 0x29ca55bc2fb0b76 0x16ec3ab4a7384fa 0x233421083b28eaf 0xc9419188529573) (w 0x29be2f18a6e9577 0xbec339821705b9 0x2af61d98798842f 0x6a452f4abf871a)) (q (w 0x2b0e0e182c09583 0x127a55cc03f1571 0xfec2484ac582a6 0x21ce1908872958f) (w 0x2b26222812509e9 0x127a562cac50931 0xd941ce4acb9482 0x2b364bd82c286cb))))) (q (q (q (q (w 0x2b3e13185b70c4d 0x11ca568c50b1071 0x101c1c24ad3871e 0x68c2a0438586d6) (w 0x14f423941a38a2e 0xbec2db867295ab 0x12e425b86ac95af 0x2b6e131862c95b3)) (q (w 0xa445614add8b6e 0x173e2e7862c9587 0x38a0bec17d03f1 0x14c38649a39346) (w 0x2b86289864a95bf 0x1a1200dc6a50035 0xbc23b4ae38bb2 0xdfc49d4ae58066))) (q (q (w 0x2ba62f1868495cf 0x20c3154aeb8646 0x2ac2374aed810a 0x2bc6384804295df) (w 0xe9a579c97b01f1 0x192a57ac36f085a 0x2a9257bc8530d3e 0x12bc5364af9807e)) (q (w 0x15fc3424afb895a 0x16c43ec457f85ba 0x2bfe1ce847695fb 0x2082580c17106a9) (w 0x5c407d4b03899e 0x2c1e22e8506960b 0x1e62584c4d30d05 0x2c2e042807f076a)))) (q (q (q (w 0x23b2586c5f50aa5 0x3c01b4b0f89a6 0x144c4344b11801a 0xe3e1c7847690d3) (w 0x2c4e15b82410571 0x107c58ac14510a5 0x147c2908724962f 0x2c6e12088da9633)) (q (w 0x10a58bc86b162d 0x1ae438483ff09e6 0x5142d88aed0c4a 0xe5c01986851636) (w 0x2c6e2ed8683083e 0x14fa58bc033162d 0x2c6e28585db1636 0x126a542c51d1509))) (q (q (w 0x2c3964b1d8c9e 0x27f258fc7a1001a 0x27f646282f504a6 0xbda590c14709fd) (w 0x141a591c2f1044a 0xda41d54b2588be 0xe641cd8854964f 0x16c02c85d09653)) (q (w 0x2cb618a87729657 0x3440794b2f8ca2 0x2cc6012802302ca 0x1d2a599c65111dd) (w 0x2ccc3988b358966 0x2cde00280070012 0x219259cc5b1002d 0x19aa59dc38106f6)))))))) (q (q (q (q (q (q (q (w 0x1a42335c4810ade 0x181c3474b3d8666 0x2d064cc8016967f 0x2c125a1cb1b0e2d) (w 0x2d0438b4b4588fe 0xb2c39b88b9123a 0x11fc23d871d0e86 0x1944143873b1196)) (q (w 0x245978731166e 0x1d82597c005000e 0xc6c19084c10d22 0x1cfc13d82b712c2) (w 0xa1c39d80c50512 0x2d143994b2f965e 0x2cdc0128023165e 0x2cde5a18016965f))) (q (q (w 0x2d0628785110d31 0x15442ab86010395 0x2d1624d87049687 0x1d4c5a3c513127d) (w 0x1a3c2fe85f70e2e 0x1418d83210ec2 0xa2439f8009000e 0x1c725a4c2870e76)) (q (w 0x5340798b4b92c2 0x1c00280250046 0xada0a6c4c10012 0x1ca413d80c5059e) (w 0x240038005165e 0x1814301807c8e53 0x1ccc079834b0d1e 0x14441814d0e52)))) (q (q (q (w 0x19443b980250046 0x5365a482870e76 0x1814301833d00f9 0x5360a686910d1a) (w 0xa1c39d84c11465 0x1c12394c2890e7e 0x3f4597c49b0952 0x1c0028657139a)) (q (w 0x9dc0f949cd8012 0xc544e687309693 0x1dcc17c82890e7e 0x14143873b0ca2) (w 0x1d843948009000e 0x130423a414d829a 0x8c0138b488e53 0x2d26104859a939b))) (q (q (w 0x2d3619389f30d09 0x1c002814d1671 0x31c04c414d8012 0x1cc40a68672969f) (w 0x19443b982f9062a 0x5360048007000a 0x37a3b9c33313f5 0x135c45f40df818a)) (q (w 0x17842648682917f 0x2d4e4f5862a96a3 0x9e24f7c32513dd 0x2d1c39f4b55849e) (w 0x1438b873b0666 0x184400480070ea6 0xbba5abc07d0c1a 0x9f43878b598602))))) (q (q (q (q (w 0x5340048007000a 0x2d5c39d8ae116b7 0x184438b8057041e 0x1d4c0048007000a) (w 0x1c3a5abc07d0c1a 0x1413e8b5b0666 0x28b25adc009000e 0x2b8438b4a2d829a)) (q (w 0x2d6c0048005000e 0x954309860f0ea6 0x28b25abc73b16ae 0x13943484b5b8cba) (w 0x2d7e1cb893696bb 0xbfa5b0c33d16b9 0x1cc25b1c6a10de2 0x1d2c516865f0966))) (q (q (w 0x2d960048007000a 0x2d5e5ab833d16ba 0x1a325aec0c908e9 0x197c5964b6796ae) (w 0xd7e1af83dc965b 0x2d5c347441d883a 0x139c271877896af 0x2d5c19d833d00fa)) (q (w 0x145b38b2d0e62 0x2c125abc009000e 0x5f25b3c0250046 0x1ab20bec2dd1282) (w 0x5f417e8b698976 0x50c03486b90dc6 0x231c15b82b513e6 0x6410b86851466)))) (q (q (q (w 0xc8413e872f0e56 0x53c0848b4482fb 0x5c407980d71106 0xa7c399864f05f2) (w 0x9c0be82cf145a 0x8c0048007000a 0xc8413e814d004a 0x42639d8b570ec2)) (q (w 0x4240becb5b0eb1 0x1cc2084c73f166a 0x140848217965a 0xada084c009000e) (w 0x214a060c3290182 0x50c34347339626 0x10a39dc329056e 0x17a435c473f919a))) (q (q (w 0x28b62d48a388eb3 0x2400380050ea6 0x28e60e5855a8ea7 0xa7a446c5d91119) (w 0x53401280270602 0x130c4b041098212 0x2d161bd8002966b 0xebc260843b09f9)) (q (w 0x166a5abc3971252 0x6fc2ac4b6b84a2 0x2dbe2ea855896db 0x192a20ac4150895) (w 0x261423b4b718502 0x1224241839702e2 0x26163a180250046 0x7325b9c17106a1)))))) (q (q (q (q (q (w 0x4ec3434b7584ae 0x10dc2cc41398272 0x19cc2d18b778932 0x11f44c24b7987de) (w 0x2794398498596ce 0x140138b2d053e 0x5340128009000e 0x115c2608a1696cf)) (q (w 0xfbc2fc859896f7 0x2dfe21b807c96fb 0xf3a5c0c4c308e9 0x13044bd4b838ac6) (w 0x2e1e1c883b0970b 0x112a352c6a50059 0x115c31e4b89919a 0x2e3626784749717))) (q (q (w 0x18f421a85f50755 0x8c004845f079e 0x2f447f40298052 0x2d9e5b3801691ff) (w 0x2e3e0048007000a 0x8325c8c5e50d09 0x17d42a9859b0392 0x2e4e0848057000e)) (q (w 0x24c01f8b870d31 0x261432581910e3a 0x2e4c38b850b114a 0x16ec392846f0d5a) (w 0x25041bf874b0b46 0x12cc25d84bd0ce6 0xc04398864d05f2 0x2e3c59682a5053e)))) (q (q (q (w 0x1c00c8005004e 0x1cbc39580250012 0x663a18661029a 0x7040d088e10e2d) (w 0x9c00c873703de 0x8c0048007000a 0x660be87430212 0xb04162833701a9)) (q (w 0x4240a6800502fb 0x1cbe12c8b6a8e57 0x7242a5820d0b35 0x19cc2d18b570e9e) (w 0x1cc432682f90ea6 0x2cb4152829f0602 0x9401384890e56 0x64084814d00ae))) (q (q (w 0x24003800516b6 0x2cba00cc74306fe 0xc04398864f0236 0x9c59682a5053e) (w 0x940048007000a 0x25ec260814d00aa 0x64598817101e6 0x2d9408480250046)) (q (w 0x1a3c12c8b7e8033 0x53419c89150582 0x92c1ac40558212 0x1540ab82c280af) (w 0x1c5a02ac339122a 0x7040d0801711b6 0x1401381ef139a 0x4240118009000e))))) (q (q (q (q (w 0x1c00282168047 0xa43a542178012 0x19cc25987250b46 0x9c14f82f91282) (w 0x940048007000a 0xa610b8019029a 0x1f2395c72f0399 0x1cac1608335066e)) (q (w 0x168c392870516f2 0xbe433989410952 0xa9414f864d0c9e 0x240038005004e) (w 0x85c084814d004a 0x2d9c00c80290abe 0x960048007000a 0x2cda013cb1b002d))) (q (q (w 0x94011856d0ace 0x640048007000a 0x9643474005842e 0x1402a8760800f) (w 0x1a1a002c109029a 0xe5c57c400989aa 0x8e26f868c8033 0x11ca012c6310d19)) (q (w 0x1561cb80298986 0x35203ec56111b1 0x10541d84109829e 0x2d220a6c03f151a) (w 0x19b210bc51d0c16 0x11ec555472f8ad6 0x1d0e23d87648e6f 0x28823a5c339058d)))) (q (q (q (w 0x644432474f865a 0x107c23a47538326 0x157c1e7476188ee 0xf7c1b3476588be) (w 0x227c1efc39906cf 0x14742fa855492f7 0xc6600283188aab 0x17542ed87710e2d)) (q (w 0x1474303855a930b 0x288616c864a939b 0x19e257cc4171629 0x67c1504b158cbe) (w 0x2cbe13e892e965b 0x8324c2c0051309 0x4bc08d4b318446 0x2d5e2678682966f))) (q (q (w 0x1712437c00510dd 0x1402f45c5800a 0x172e00285ca80bf 0x232218bc005062d) (w 0x1446e48c9800a 0x28060028a0091bb 0x1dc2436c00510d9 0x1401d4771800a)) (q (w 0xe600280388077 0xda03ac00500e9 0x140384037800a 0x292e0028a4a80e3) (w 0x1ca514c0051451 0x1452c4073800a 0x29360028a4c94b3 0x2a2a548c0051521))))))) (q (q (q (q (q (q (w 0x145884a8b800a 0x2c461ae8472800b 0x2d6e152809f11b9 0xadc0d480c50f7d) (w 0x195c0be4b65856a 0x3c005871c82fb 0x241a38ec78f001a 0xc8442e82b50baa)) (q (w 0x2dc413f80028f1f 0x8400f8536920f 0xaa4328829e96cf 0x2c0078746853f) (w 0x26da154c795001a 0x9d41a947958c26 0xdf62dc837c96d7 0x15845bcc1bf0aa5))) (q (q (w 0x19d418788c896ff 0x2c6c3f94b878cf2 0x2e3e305860f0fd2 0x1d1a574c23b15d1) (w 0x17a5c9c295052e 0xc2c02f4b958466 0x4cc5ca4b978612 0x167a099c2a50542)) (q (w 0x4c05d4b958416 0xb145ba82c29733 0x201453a87fc96eb 0x16942c14b9b8fc2) (w 0x2e7e13b863e973b 0x4ac0cf81e306a1 0xb0417782f10312 0x2e8602c832d053e)))) (q (q (q (w 0xcb45d0812d10bd 0x1a436e81b09743 0xf4c59383d49747 0x2e962d18640964f) (w 0x3ec07c809b01ad 0x2ea618d88ae974f 0x91a5d5c0bd115d 0xc9c2f18261034a)) (q (w 0x2eb64f181ca848f 0x127a5d7c0ab01c9 0xdb41c44bb18232 0x24f60c7893c9767) (w 0x1e725dac4c11251 0x12cc3d084df0952 0x1ae036806b00de 0x14c2036cadf0891))) (q (q (w 0x46417a406f8b52 0x2ede2df86748f43 0x237244ec89d0f59 0x14c25dcc2a50136) (w 0xfc424c4bbb8b4a 0x105c2118624977b 0x2efe2f78684882f 0x2a8243cc46b10f1)) (q (w 0x86c3134aa18846 0x11d22dbc5b70ce6 0x30e0618bc189b2 0x1a125e1c21b0c59) (w 0x18b25e2c5e3064e 0x11a432c4bc78086 0xd6418d86869793 0x22c04485030982))))) (q (q (q (q (w 0xc6c4c8408b811a 0x2f3605e88e69797 0x234044806b0a05 0x22c3d88a250f5a) (w 0xb0c53282c680d7 0x1a1c0a084748113 0x236008811a8117 0x12b625784ad10d5)) (q (w 0x67a3d6c4cf1251 0x24f429847b18306 0x24f62d4850d1282 0x24b2532c2870581) (w 0x14ba035c89d00d6 0x87435d489d8a16 0x1a1412089d0925b 0x14345dd4bcf8bde))) (q (q (w 0x2f4e32e88b897a3 0x18925eac3390581 0x14c25ebc4450b4a 0xe9a0bbc51102ee) (w 0xa1c3b44bd986de 0x2f76199868e97b7 0x82c2cd4bdf8bee 0x2f8e055829e97c3)) (q (w 0x67a5f2c65f13d1 0x7641da4be7830a 0x62c0e541d9952e 0x87410d81da8317) (w 0x132626488ec97d3 0x2dd25f5c86b15f1 0xa1c46e8bb90022 0x2fbe05582a297db)))) (q (q (q (w 0x21325f8c32114bd 0x345484bf39536 0x234603588d09523 0x2c007800d0ee1) (w 0x2840844bf580d6 0x243e4878bf48213 0x34005800f0e2d 0x147458c4bf780d6)) (q (w 0x2cc60c28b309633 0x2e5254ec2511539 0x14845274b958a4a 0x2be60428af8949f) (w 0x253a5bfc60116fd 0x10dc524494f8a26 0x2e762868b9c9493 0x260a53ec74d14f9))) (q (q (w 0xc453b49838102 0x2ca60198b2894ef 0x241a3a9c01f0ea5 0x1ec30b49078c92) (w 0x4b402f46158c2a 0x15ec51e461780d6 0x1e3e13e878e947b 0x964548c06b1521)) (q (w 0x2fee02281f097f3 0x22125fec04503e5 0x166451a4bff82aa 0x102c1c44c018b46) (w 0xeac601c3d107a6 0x3c0058730980b 0x1412603c06b001a 0x96c30c4c0982e2)))))) (q (q (q (q (q (w 0x303619e8c069817 0x1a44346825b0c1a 0x3046307868e981f 0x26da609c60d0d19) (w 0xd0c60849b78c1e 0x1934104886c9823 0x1262436c06b0ca2 0x10142324c159246)) (q (w 0x306624c8c17884a 0x306e25984a9102d 0x16035800b0009 0x1ac3488bff0d19) (w 0x307e050811a983b 0x28ea610c5b10ffd 0x7140c64c238a1a 0x253a612c6510c9a))) (q (q (w 0x10cc4684c27872e 0x56432685530aa2 0x30ae1eb88869853 0xb02616c1bb03dd) (w 0x28043214c2f837a 0x30c603584f902de 0x191a09ec4250279 0x6b40ca4c338ada)) (q (w 0x15b45fd41ad8352 0x30d608882f497f7 0x4ac2814c378ca2 0x157c22f863c9873) (w 0x30f618d88b29877 0x307a61fc50b0d35 0x184c34b4c1f829e 0x310e00980d49883)))) (q (q (q (w 0x1a7405780ff0131 0x43424d40af90d6 0x3fe03583e900be 0xfce216836f07e5) (w 0x83218cc06b0631 0x311e2928c4584a6 0x17dc525859d0d1e 0x311c2ce4c4980d6)) (q (w 0x3c3874c478b32 0x312e035800d0016 0x167c2cc82550419 0x226c04d8768989b) (w 0x72a627c2930022 0x19542ab878b04b2 0x280e0ac8a0298a3 0xb142ab8bff0aa5))) (q (q (w 0x3c5594bff80d6 0xfa424e4ab380d6 0xc3c18682e900be 0x1204023430d80d6) (w 0x1ac2b183cf0796 0x21e05c8086861f 0xf2e1198231053d 0x26ba5cbc06b172d)) (q (w 0x26be03584e709d2 0x2ac6035800f1561 0x1562037c50d00dd 0x2c007800d0076) (w 0x1562629c06b1522 0x31562af85ff0746 0x1712437c06b10dd 0x1ac02f45c580d6))))) (q (q (q (q (w 0x2216035888480bf 0x11a020c06b0081 0x1ac2e5404780d6 0xc5e03583168b97) (w 0x2802464c06b1191 0x1ac0074a0180d6 0x2e035800a801f 0x292a006c06b0019)) (q (w 0x1ac52c4a4b80d6 0x29360358a4c94b3 0x2e1a545c06b1515 0x1ac0994b8780d6) (w 0x17e42fd800a80d7 0x315e1768c448267 0x316634288c71249 0x140a62dc6130d1d))) (q (q (w 0x3262ec34b0d16 0x12bc35d4207840e 0x1354256885298bf 0x2bac56b8687118e) (w 0x2bee56b8afa895b 0x2bec584c5e11611 0x29c42ab44ad895a 0x172418b4a718aa6)) (q (w 0x2bee0cc82a08b93 0xa1417e82fb10c9 0xb8617282e10506 0xe2432c65b0cb1) (w 0x1c5a630c17d0372 0x2a72631c46908d6 0xfa402f4c658eba 0x126c24c811118cf)))) (q (q (q (w 0xc4c188805e98d3 0x31b60e082c498d7 0x1a3a637c0b90545 0x17ac3ac4c71867a) (w 0x3fe27080fe8eb3 0x2442639c19f053d 0x8a413c49118cbe 0x154c0e4890e8453)) (q (w 0xb4401f81dc98eb 0xb4401f80e083bb 0x31de02c819e81c3 0xda63cc8dd0176) (w 0xed263dc5210a3e 0x5ca20ac3b1082a 0x18444fb4c7d8626 0x273a4fbc1c91522))) (q (q (w 0xfc46264c7f850e 0x320e2fe86929903 0x12642c6d70d61 0x12643c5ff0c02) (w 0xb12644c60b0c12 0x23441438335000a 0xbf41324c8b866e 0x56412d800c991b)) (q (w 0x3c3934c8f886e 0x10dc12d8c918016 0x172433c4c9382b2 0x325609881728b93) (w 0x273a64bc24d0c85 0xc5c33d4c9997fe 0x7042b08c989937 0x327e19682f0993b))))))))) (q (q (q (q (q (q (q (q (w 0x324a650cbf90aad 0x9ac0f54c8f991e 0x159c1d0884e9927 0x328e302868e909f) (w 0x1d1a652c29100e1 0xf3a653c5210a3e 0x95c0e54ca99246 0x32b60ce829e9957)) (q (w 0x32be32686550549 0x244a658c2850c95 0x664616491388be 0x17c6358c6e985b) (w 0xf3c202837698df 0x15840f84cb38706 0xcd41ac4cb584ee 0x32e62d88530996f))) (q (q (w 0x1502648c00d1921 0x214a2f3c1a70bce 0x2ef218fc31d063e 0x12a440c4bbd88d2) (w 0x35a65ec8371977 0x30d265fc14f0142 0x17045008c35972e 0x292a660c2890b36)) (q (w 0x1c5a661c05f07d2 0x26142ed85d91632 0x102c1db8438930b 0x19f2662c389070e) (w 0x126424e864f05d2 0x331c1f18388998f 0x332605d829e998f 0x332e6648aef01ed)))) (q (q (q (w 0x3336422893b107d 0x71c441c8831995 0x148414a8011031a 0x2fbe5f7846e9997) (w 0x148466581830ab5 0x333e25988289997 0x19340c681b91105 0x20aa441c0110542)) (q (w 0xa544414cd18966 0xba466585730332 0x126424f843705da 0x332e51a85369107) (w 0x334e4228bd1107d 0x152c0c6818f1996 0x127466282ed0c2a 0x194c5ca8295198e))) (q (q (w 0xf0c1e283b71106 0x541c3838900b6 0x331e1bc83331246 0x156c0c4830105e9) (w 0x2c6c4124ccb852a 0x332c66784b3147e 0x137421b89e9199a 0x194c3278cc7092a)) (q (w 0xf0c1e283b71106 0x248c1c3805b172a 0xccc00a83790712 0x2e5430a84389107) (w 0x331e259882e93d3 0x331c34288d70f0d 0x25344164ccb999e 0x2114426894d907e))))) (q (q (q (q (w 0xcb40e74ccb9996 0xc6c3438cc6839f 0x24e441f4cd58982 0x26b466a8a0f108a) (w 0xedc2b189e909ba 0x248c1c3840b172a 0xccc00a83790712 0xe5c40748839106)) (q (w 0x289c41b49399066 0x148432c49e9907e 0x211c2628828941f 0x33562628824944f) (w 0x335e42684c51059 0x20cc41d8939129d 0x27a44224cd9908e 0x257447a49e99026))) (q (q (w 0x63c299495d852a 0x19340e7818d19b7 0x1ec24f82ed12ba 0x73e5ca89ad052a) (w 0x257627386031989 0x2e544d68cdb11e9 0x157c2b681cf0c9e 0x220c4918379070e)) (q (w 0x331c42641cf802a 0x2abe557883c9107 0x220a662ca3f1099 0x137432785cb0d0e) (w 0x257424e849f0982 0x127266ec9230636 0x19d46654cdf89ce 0x194c3278c4712aa)))) (q (q (q (w 0x127424f84dd086e 0xedc02e831b19ba 0x46c66f8347070e 0x4400a838900b6) (w 0x73c03d80791246 0x332e63582a0839f 0x14ba66ec5130a81 0x2052670cccd146a)) (q (w 0x46a499c8391266 0x2c6c3ff4ce3825a 0x127c32b818c99cb 0x34468811b04a6) (w 0x54424e4ce78022 0x339e6738ce982b2 0x336a675c015070d 0x96c2cc8a4f135a))) (q (q (w 0x33a402d8ce7001a 0x541bc83891246 0x339e0e78ceb076e 0x33ae12d82530b35) (w 0x248c02d8acb0931 0x4467386530712 0xcbc0064ce7802a 0x33be24e811719db)) (q (w 0x2112678c2e9093d 0x33ce51a883f0b4a 0x33b267ac6871989 0x73c4918cef02b2) (w 0x8140c641cf99ce 0x33be49d884499cf 0xe1a67bc19b0469 0x190a67cc3b706d2)))))) (q (q (q (q (q (w 0x102c1c54cfb8816 0x4c3ba4cfd8782 0x210a67fc3870716 0x28d43394d019636) (w 0x11a423580729a07 0x341e66888489a0b 0x33d2671c09d19c5 0x130418d83790676)) (q (w 0x248c0e78d050932 0x210449d88469a13 0x19ec1a585069a17 0xf0c684833b09da) (w 0x341424f849919fe 0x248c0e7807b00ee 0x130467a4cff99fa 0x2c3ba83889a13))) (q (q (w 0x12cc58f4775801e 0x3c60384df1a1b 0x1d2687ccdf093a 0x1264688c46908d6) (w 0x343a68ac4e71a27 0x343e4918d150eea 0x345e01b80390589 0x127c32b846908d6)) (q (w 0x342424c4d199246 0xd1c68c87751a22 0x33a418d83791a1e 0x193c33a4d0f9246) (w 0x34543ba849f1a37 0x244268ec92319d2 0x34646718d1f850e 0x33fc6878d1d068e)))) (q (q (q (w 0x33fe4918ce9039e 0x6a44344d0f865e 0x28b651687249a33 0x3454007800b180e) (w 0x34564918ce906f2 0x1cc4392855f1479 0x21e424c8469070e 0x5a68ec92306f2)) (q (w 0x3472690c7251276 0x348268ec3791a12 0x342443c849908d2 0x248c18d83791a3a) (w 0x67c4ef4d099a2a 0x34761c58d1580ba 0x73c67f8d0f1a11 0x343e00580169a13))) (q (q (w 0x33c251cc5651471 0x342433a867b0c9e 0x1182678c92319fe 0x20da67fc3c10816) (w 0x1ffa684c83f0bca 0xa92690c7fd1276 0x1ec2764d23850e 0x26ac1b580749a4b)) (q (w 0x34a64b087b69a4f 0x34ae42085a7108d 0x1f4a696cc6b054d 0x209441387e71a32) (w 0x186c5fa4d199052 0x1fec5cd87cc9a5f 0x20dc53a87dc9737 0x2ec2698c83f0fe2))))) (q (q (q (q (w 0x2c2178bb188d6 0x21e469384989a67 0x34d634387269a4f 0x297612d8a5d188d) (w 0xe24329805d1899 0x248c3ba800f093e 0x2ecc02e8c469a6f 0x344424c8a49086e)) (q (w 0x248c6748a5d1a6e 0x2124680883494bb 0x29ec02f4bb39096 0x33c40e78a5c988f) (w 0x1c4235849a94bb 0x28740054d0182a2 0xbb42cf4d3988d6 0x34ee24c849d0ca6))) (q (q (w 0x214612d885100e5 0x167432982ed093d 0x158c30e4d3d8b32 0x130469a4d3f8ad2) (w 0x34f43458437001e 0x33a45d88d3b10a2 0x33c40e7831b1246 0x196c33441cf94ba)) (q (w 0x340058a2c90a3 0xd1a516cc07001e 0x96c64b4a5d80f6 0x33c663582a2992f) (w 0x1fc441b8ac10fb9 0xa1c6654d359006 0x34ee06287b69997 0x1c252ec07914b9)))) (q (q (q (w 0x34f632c8a2b051a 0x12247c2cd091d 0x18345054d4182aa 0x25fc4264a0b89ce) (w 0x197c2e5497f908e 0x94c12682349a87 0x351e26e84389a8b 0x352641985e51075)) (q (w 0x35242ed85d91061 0x352e005811a9a93 0x28b627384e91459 0x18146a6c26f0c85) (w 0x139c3ba849e9a9f 0x1a44651892309d2 0x328c5164775839e 0x1dd432786910cea))) (q (q (w 0x126233ac1cf06f2 0x295c51b4775870a 0x308c3fe4a2d8fd6 0x1fc42f2885c9847) (w 0x35464018837107e 0x2e6c698893f1459 0xc846114b9b935a 0xc843f84a2d945a)) (q (w 0x28b43434c239006 0xb1a698ccc51aa2 0x44276807b039a 0x16c5208c1f02a6) (w 0x35461c48923093e 0x35441bc84c11a61 0x73c1c3855f0ada 0xb226a8cc150cea))))))) (q (q (q (q (q (q (w 0x28b46114d538392 0x18046a64a2d99ea 0x190c5fc82c69aab 0x16c60f8d4b04de) (w 0x13744d58389093e 0x24fc3f94d5789c2 0x356e4d688051ab3 0xf042af8d571a61)) (q (w 0x30542608d51070e 0x354633a81cf06f2 0x25b624f896d1481 0x19626abc15319c5) (w 0x258c0528d5d8cbe 0x127c02d8a410abe 0x30541c383891246 0x22bc5cd40a59aa2))) (q (q (w 0x258e24e8c1f198a 0x28a41608aef1241 0xdc0e180049243 0x13740e1c2c30582) (w 0x1304698892109c2 0xb02490c05b12c6 0x172c49049638cae 0xe1c491855f0ada)) (q (w 0x193c32b846b0712 0x73c1bc8675014a 0x19d654a8070814b 0x259a490c1cf0d21) (w 0xe161c285770bea 0x259e24c8d57093d 0x43408a867500bd 0x14946a6820c8ceb)))) (q (q (q (w 0x248c02e85990b3a 0x81c2cd4b9b8712 0xf045cd4d318a4a 0x34da1c2c0a5070a) (w 0xe142fd85f9001a 0x34941064385814a 0x15b41c34b9b8b3a 0x248c5624385870a)) (q (w 0x59446e4385870a 0x17e40c2820706b2 0x16642cf8c4d0c66 0x11ac1c4892300ba) (w 0xe14329864f0cae 0xa92052c0a5039e 0x29044ce8011033e 0x126424f8967158a))) (q (q (w 0xe24491805b00ba 0x159c4d6852e870b 0x34de6798379070e 0x12626a8cd490d05) (w 0x248c02d856712da 0xd4a4b6c389070e 0x2c6c3f64d5f84d6 0xe164b683849ac3)) (q (w 0x28dc4b6c4b3104d 0x248c24c84df199a 0x1f9a6b1ccf306f2 0x33d42598321115e) (w 0x33d66858ccd1a42 0x352c51686511aa5 0x13046858cf509ba 0x126424f8ac5183e))))) (q (q (q (q (w 0xde41c4892300b6 0x15cc1c281cf1ac6 0xe160528d37014a 0x333433982f917dd) (w 0x28b632b864f19e6 0x127427f81470235 0x33d64d68ce097df 0x2941bc8a2d0709)) (q (w 0x2b141038c4c870b 0xe24491805d0b3e 0x3292516c51d141a 0x4540384ca58526) (w 0x183c0fe859a9a17 0x34de03b861c9a43 0x31342848cdb0549 0x259c520899d0022))) (q (q (w 0x248c02d805d093e 0x336e27483790712 0x2fdc00689a7002d 0x30526a9c00b180e) (w 0x352a66dc38519b6 0x16c24f85990c1e 0x336c32683891246 0xf041db8a0b09d2)) (q (w 0x2941c28a2d0ae2 0x28c45cd43b7982a 0x127c5628a410022 0xe24491805b00ba) (w 0x340138c909417 0x25fa013cc0717ee 0x2c013497f95a2 0x28c6341897e804f)))) (q (q (q (w 0x1fa2568c16b1411 0x1ffa5cdc7fb1466 0x176c3f68cdb9466 0x28c6518897f1736) (w 0x28b460a83b71415 0x30521dbc385014a 0x28b41c24a0b89be 0x166412a859e945b)) (q (w 0x359e01389231acb 0x13041bc8c2f1461 0x15cc0138d670caa 0x73c60a84dd145a) (w 0x2941c283b71416 0xf0c1e08b209417 0x282c27087750936 0x10dc24e43b7876e))) (q (q (w 0x2b7a1e0c11b040e 0x13cc39f8129043a 0x2d9c31285370ce6 0x289c6118aed0b62) (w 0x258c44186830d0a 0x1cfe2ea83ad0c0e 0x2ea3bac4b31049 0x51c0a782a501f2)) (q (w 0x1cfc30e84e9093a 0x2cc423586570c9e 0x13845f7414780f2 0x31340c483c1028e) (w 0xf142cc859f1aca 0x16c02e83f70786 0xe241c38cfd1246 0xe141db865308d6)))))) (q (q (q (q (q (w 0x29605281cf06f2 0x267444b864d1ab9 0xe24491805b093e 0x26c01b4147814a) (w 0xede69487e0870b 0xf063f989610f91 0xe221e2c0c71651 0x1e456289ab07d2)) (q (w 0x293c3b84147828e 0x9f43f7473f97ea 0x258e093846e912f 0x51a4d5cc850329) (w 0x1e7a052c0a51a36 0x2944682414794d2 0x21a44124a0b8cae 0x12cc6034a2d904e))) (q (q (w 0x1fa2527cb1f1463 0x281256fc7e31252 0x17dc3494a05825e 0x248627489209643) (w 0x1f0c3f68939126d 0x2fbe4b087be9273 0x32161f784dd0931 0xb1a68dc4c50ff1)) (q (w 0x8d2694c0370072 0x2dda6aec1fd04d2 0x2b3c35d4b7787de 0x35a627c83569acf) (w 0x35ae0ab814f0939 0x200c6b6c4b30ff1 0x35c605080369adf 0x35ce5488005058d)))) (q (q (q (w 0x20da6bac96d107d 0x35d42f287758eea 0x144c4994d778d06 0x20e43ef87f30352) (w 0x34400249339082 0x20b44c788129af3 0x26724c7c837108a 0x35ee32b849f158a)) (q (w 0x232a6becccf1089 0x29605283870786 0x348c32c81870ed1 0x158c1c34d7f850e) (w 0x360e23f88ca9b03 0x25de6b28b7712ed 0x9a6c2c1c90581 0x361e039807500e2))) (q (q (w 0x1872517c07b145d 0x13f26c4c5991aca 0x339c0064d8b89be 0x339c0db802699cf) (w 0x45c270849c9b1b 0x363432688f49b1f 0x2e540cc86151a8e 0xa242b98d8b1b0e)) (q (w 0x2f9467c8cfd1762 0x362e05289231b1e 0x33226c6cbcf0d75 0x16c592830102e2) (w 0x2ec41c48d8b070e 0x2d62664c0a51246 0x3646144819f030a 0x73c6c5856d1992))))) (q (q (q (q (w 0xe2402e80a5070e 0x1d40388d529993 0x2e5467a4d5380e6 0x248c5d883791aa6) (w 0x293a67ac0a517ca 0x293e039807500e2 0x346a9c20516b1 0x293c144895d1242)) (q (w 0x2f945d88cc919ea 0x24860e780a51246 0x193c24c84c11aed 0x1746628d9111ea) (w 0x2ec41c48a4f172a 0x15b44908be506f2 0x73c4918cc919ea 0x359a490c0a5070e))) (q (q (w 0x1d1c4608247138e 0x17540fa81c312c6 0x12c37b80170e62 0x16642cf87150056) (w 0x2cfc28e8b950e4e 0x2f941448379141a 0x157c1c483f71762 0x248c6c783870ace)) (q (w 0x2842123c0a5039e 0x61467388f509ba 0xbbc6c7852113c6 0x83a38ac2890602) (w 0xc04177871500e6 0x248c5d88289048e 0xe2402e80a5039e 0x12cc39642479242)))) (q (q (q (w 0x33842868d748e2b 0x91c5278b9512bb 0x2f941bc89210abe 0xe1c05289231762) (w 0x351c6a98026848f 0x363c6c38b950c2a 0x2ec45f2828913f6 0xbbc0c282a08c2b)) (q (w 0x293c180865d0512 0x91c2b485630c2a 0x2f941c38cfd19f2 0x2940e789231762) (w 0x20fc6138812814b 0xe1a123c84d106e 0xbda052c0a50786 0x176442643c38416))) (q (q (w 0x1c46974615908a 0xa54490c07300ea 0x10cc21b855a967f 0x332608b82f697cb) (w 0x130426e8d771105 0x339e26e895c99c3 0x33d64208a3d1099 0x1f5a67cc90d0c85)) (q (w 0xf0a67ec7d50bca 0xa544ec43c3852a 0x35466a88cf493b3 0x2b145bb8d65001d) (w 0x33ec02f4d5388d2 0x190a67dc1fb04aa 0x33e26b3c429086e 0xbbc5cb8cf50816)))))))) (q (q (q (q (q (q (q (w 0x3384007826d19f6 0x13040e783790aee 0x359c0074ce18512 0x2e5c17781fb0442) (w 0xa24670838300be 0xdb46a98111039e 0xdac234849f158a 0x62c5f24ce1814a)) (q (w 0x359c11082ef051e 0x62e00a820f001e 0xbbc0c5824919f5 0x1584144830106da) (w 0x44456281cf19c2 0xdb46a98469093e 0x2b620c5c0a506d6 0x275a38dc5f10e36))) (q (q (w 0x357c2bc4ad983f6 0x73c56c805f0706 0xde40888ce7001e 0x127c562818b0602) (w 0xdac1b68d5308d2 0x33fc6a7418b814a 0x137c56284e7001e 0x294234836b0316)) (q (w 0x354c234818b1ac6 0x62e052836b06da 0x62e0c583070cf6 0x4ac5628b3706a9) (w 0x11a424f80131482 0x2940c58a4186d6 0x25843de418b839e 0x2cde2d487fc95b3)))) (q (q (q (w 0x1262670c50d107d 0x2941b584690316 0x15a400a8d1c8317 0x339e052818b0ad6) (w 0x15a41c5805b1595 0x11a41b5818b19ce 0xd5a565c0a50026 0x88c0cf4ce784de)) (q (w 0xa2418088f505de 0x9241a948f5802a 0x197447a4cf585de 0x23d42b28d5091eb) (w 0x27ec56584c106f2 0xdb46a981cf0316 0x33d247ac0a506d6 0x354267cc2890602))) (q (q (w 0xda400a83791472 0x19744d0436986da 0x3c21b836d06d2 0x1f9a1b4c4c108d2) (w 0x34941b44cfb8966 0x2b2c1b68d530316 0x2941b58469158a 0x33e4007436991ea)) (q (w 0x2b140e7836909ce 0xda6052836b08d2 0x23d626e84e1001d 0x2112565c4370c35) (w 0x73c520494d929a 0x1fc20e7c369014a 0x29064018369927e 0x62c4af81cf0931))))) (q (q (q (q (w 0x296052846906d6 0x12820c5c4571a8d 0x73e234800f022e 0x83a1b5cc6b0469) (w 0x33fe46282f504a6 0x3a68ec4c50e59 0x1b941334d2587d6 0xcbc67342678d72)) (q (w 0x2d262fd8b488dcb 0xbda5c9c28f1725 0x2c5584ce78cae 0x140c1e385009563) (w 0x35461eb8498878f 0x126408883e700bd 0x1e826b1c4690936 0xe5c40947a1852e))) (q (q (w 0x21fe273887e9acf 0x976302826f04b9 0x2022699cd3310f1 0x362e4098d778966) (w 0xbba64fc28f193d 0xbd2113c303044e 0x31a424e86570b26 0x1f3416687e09b23)) (q (w 0xecc1fe844a9b27 0x4ec07143b18762 0xff60d38ab48277 0xec209dc1430275) (w 0x126a1d8c6a30e1a 0x263438b444b821e 0x26244c3498d98c6 0x145429f4989872e)))) (q (q (q (w 0x318e05c829e956b 0x2da26cac0cf006d 0x1ca424d4b69897a 0x1ffc42e87ec8e53) (w 0x366663187b29b2f 0xb0a6cdc45d00bd 0x322c1a94d9d9916 0x18ec22b8c6b1b3f)) (q (w 0x30ac24c4da188ba 0x244e0b889129857 0xb6453b83630b15 0x1bd4325832b050a) (w 0x6a40d3803100d2 0x1e4a1b1c145083e 0x6842f2836314ca 0x2e4418d88e90352))) (q (q (w 0x253c2f289d10d06 0x221c3278d5086c7 0x26b41b14a77927a 0x10040948b1686c7) (w 0x253c5e78b91043a 0x35460378a3d1282 0x29de53b86571855 0x1e4439a8d510fb9)) (q (w 0x17941b186831a86 0x368e20d835e86c7 0x368c44384d90eb1 0x4a402986ad0e0e) (w 0x28f44a0821d0802 0x1d343bb87a300de 0x369e6a188369b4b 0xbfa6d2c48b1b4a)))))) (q (q (q (q (q (w 0x1a0c34385e914da 0x1bc609486a10de2 0x28f44a081930802 0x1d343bb87a300de) (w 0xd8c3ea8da51b4e 0xe042dc852e86c7 0x214c25e886a9b4b 0x36a64638da789b2)) (q (w 0x14fc6d5c41f1b4d 0x1d443bd87a50d02 0x1dec3d28da51b52 0x1f5c5e787570ea2) (w 0x20c44d68d43107e 0xa0c1954dad86c6 0xabc0348b290dea 0x192c0a0809708e6))) (q (q (w 0x1a0c2f7809788ea 0x1d44195c8ed0d0e 0x2c9237ac7a50ef6 0x2f9a6d7c47d02e2) (w 0x26b437a4db18446 0x25ac05246f59062 0x36b437a496b86f2 0x11f4604436386c6)) (q (w 0x14fc0188daa8deb 0x2f3c474868113a2 0x369a6d5c50b1b4a 0x142c6d28bcf11d2) (w 0x36b63ab8dab118e 0xc601980310a85 0x2272019c50b1b5a 0x10426d6c5b90802)))) (q (q (q (w 0x17a6d9c5c107d2 0x5bc1e34db58406 0x170c53d4db780be 0x17546dcc45f1b6e) (w 0x13046d586851b77 0x17e46cf4dbd8eae 0x1e4c6358db90c66 0x20c03f81df0352)) (q (w 0x36fe37a878c9b3f 0x367e22f8d9f05a2 0x36f622f8db31b79 0xe061c084030a5d) (w 0x69e0d385ef13a1 0x301c6e0c16906b5 0x36e431985f90bf6 0x36cc6cf8dbd18d6))) (q (q (w 0x142c260836312d6 0x1e7a319c57708be 0x148c3b14d9f8966 0x36a66d58da88ec7) (w 0x18cc66b8d9f0065 0x84c6d586848067 0x36cc6dc8db70baa 0x1e4428584c112d6)) (q (w 0x12cc3e9463388be 0x15dc01987dd0c66 0x2946d9403386c6 0x5a428146338b82) (w 0x17e42fd8bf71b7b 0x370e22f86331b72 0x9040ed4dc58982 0x76e11e86850476))))) (q (q (q (q (w 0x15dc0198dc519a9 0x36d2019cd4306c6 0x8ee17882ef0222 0x1a0a11ecb970512) (w 0x1fc04181df15aa 0x36d604b868695ab 0x142c01888e911da 0x28046234dc5834e)) (q (w 0xcc56a8dc4988f 0x18cc6dd868295ab 0x9bc38e4dbb88be 0x5bc592835908fa) (w 0x1a1c2ea831b188e 0x138426e845f0d06 0x18cc56a82d11b76 0xcc1b1857708be))) (q (q (w 0x1fe425e8a6c95ab 0x23a40188db49b77 0xcc34185ed0bde 0x1c242244db58a16) (w 0x371635c84f50893 0x371e1f4845b0821 0xcc56a81471b69 0x1d9c39a832a95ab)) (q (w 0xcc56a850b0f22 0x1d9e0058ab28657 0x1a0c5fb85d51a99 0x117c6e184e109ba) (w 0x19cc618892a95ab 0x168c31c862f0d0e 0x20dc3ba8dc315aa 0x15dc019832b1a86)))) (q (q (q (w 0x80467b403386c6 0x17ec6e08ab08657 0x36dc6dc82750bf2 0xd8e22f863318d6) (w 0x137455885fb1a99 0x334422f836309c2 0xd8e01988490aee 0x18be2f6839b0a7d)) (q (w 0x2764495c3e9172d 0xa5452c4ad5972a 0x179453b4a598a4a 0x21242608835107a) (w 0x20d44c0883c99ef 0xcc1b18cf799ee 0xc4c1ad43639a86 0x18e45008cd102de))) (q (q (w 0x33dc019884906c6 0x8d2019cd430066 0x9cc1018363833a 0x11746d943098612) (w 0x17c0b788ac99a3 0x33441848b9719ef 0x22543914d4d814a 0x8d43d0818f032e)) (q (w 0x35340194db3972e 0x1742858db29a9b 0x9cc5de87750406 0xa2461a805e9b67) (w 0x36d63268b7c986b 0xfc45be8b49039d 0xfa42cf4db78a46 0x82c68e4db9986a))))))) (q (q (q (q (q (q (w 0x21e463486531b72 0x13046a68db31b6e 0x2e5268ec0330ada 0x30fc4094d4d87d2) (w 0xbe46c84db3906e 0x4446d985a30ce6 0x34742d185c31402 0x347626080330ada)) (q (w 0x364601a803903d5 0x4541538db51a95 0x22b26a5c28d013a 0xfc43ae4db582d2) (w 0x5c41ad4db78a46 0xa7c69c80ba9b73 0x31ac6da8db91aba 0x674139805900ba))) (q (q (w 0x8d26e0c4c11b6b 0xca0cbc1970402 0xc440cb42019b82 0x7f41b541978e2a) (w 0x11ac24d81151a72 0x9cc02e819d032e 0x80466b8bbd0066 0x17ec69841158982)) (q (w 0x227410f8da6832f 0x36b45e784d70a66 0x1bdc025837f0a16 0x80638b802b0e46) (w 0x2c7424480b90549 0x34c40b186750a02 0x2ef40528cd10ada 0x14945be828b0332)))) (q (q (q (w 0x140c0b6848886d7 0xdac318816d89fa 0x334402f856d0402 0x8062608bbd014a) (w 0x17c100846b0895 0x80605284c119a2 0xdae00a85231901 0x1ad2225c18f17c5)) (q (w 0x16ec0ca86d912c6 0xdfc0ba869b112a 0x1e7c396850b1b5a 0x18c641288090e92) (w 0x14945be81970019 0x74c2628630832f 0x319a318c56d06d6 0x11ac24d8499021e))) (q (q (w 0x130401982010c62 0x1c62100c1151a3a 0x334402f8403023e 0x1eac3ad857b0c42) (w 0x20dc2858895043e 0x258c38c46319026 0x1884318882d0962 0xdfc3d5875b0af6)) (q (w 0x142c44a8db3043e 0x804318c813106e 0x45405280330ada 0x12cc61f8824822b) (w 0xe2c0b686311b16 0x168c019856d0982 0x170450085c30c6e 0xb420a4115822a))))) (q (q (q (q (w 0x2c5a0b6c6a70e16 0x36a2100c24112c6 0x2f3c44a869b043e 0x1dec3a88831101a) (w 0x202a318cda50f4a 0x2d9c34d87991aa2 0x802318c6310b52 0x2e441bf85ab0b5a)) (q (w 0x204c6d98947129e 0x1d6c3d58837107e 0x26b4019856d0c62 0x17542e34115822a) (w 0xc262e183088403 0xc6c11e8cd11b15 0x15b4285896b0d0e 0xa82318c033022a))) (q (q (w 0x16c66183010c9a 0x1a1c2ea831b047a 0xa2444a818f0d06 0xcc318850b0612) (w 0x33443ba4309822a 0xc6c11e85c1014a 0xc2608a83090d0e 0xd4a318c45d0c65)) (q (w 0x1a9e13b863398d6 0x1b6631886870636 0x454019856d1aee 0x45436c80328e2f) (w 0x16ec2598dba8db3 0x1a1c6d6850b0d36 0x1b644748031028e 0x454285871711da)))) (q (q (q (w 0x18c435346d98612 0x1a1c18d87750e2f 0x1b6608a80330db2 0x1b8441684b10b79) (w 0x1a1c18d8abb0e2e 0x142c4768895043e 0x20dc4098db31006 0xc2436c87850f56)) (q (w 0x454019856d0c42 0x2e5c11d43098af6 0x1fc1cb83b28477 0x87433945bd810a) (w 0x203236cc5bb0a62 0xb1c3f546e19302 0x2b4c43e81a10636 0x16f44a788df0d0e))) (q (q (w 0xe5c4e480bd11d2 0x2502370c6e111da 0x20c41be86d90de2 0x1e8c3bb874d1016) (w 0xc2412389ad0dc2 0xce019856d022a 0xc6208ac4c51011 0xdfc58542478cbe)) (q (w 0xce6a180328613 0x2ea370c19d03d5 0x3c58f46f18022 0x12644ac849c8e2f) (w 0x1ac6718b1c8e33 0x10c432182310796 0x2276143805d0e32 0x23a613785fb1861)))))) (q (q (q (q (q (w 0x126a4acc0a50821 0x94c178496b9872 0x18dc4b588c89617 0xa5417a496b8cf6) (w 0x4445008196962f 0xa544ec82f502a2 0x21e45de87270416 0x19e4327896a963f)) (q (w 0xa14141869892d7 0x2d8a618c37b0c96 0x14c44a0821d097a 0x2c7c52188411b4a) (w 0x20e4285875f0f5e 0xc0416a8033109a 0x30e62e08d4c963f 0x25ea61fccb10d31))) (q (q (w 0x1bfc6188699147a 0xa146d284bd0d5a 0x319e285864b0506 0x1ebc3ef8c818eae) (w 0x32c641c87890ebe 0x18c46da8c6b19ed 0xdfc34d8cc50b46 0x285a67bc56d102a)) (q (w 0x142c67b4d1d88ae 0x2c7c4028cb11072 0x331c019848b109a 0x2c7e6a18033109a) (w 0x3244658c32f19f1 0xcc58f84dd09c2 0x33de019884d198e 0x1d7c3d7848b1901)))) (q (q (q (w 0x33dc40288390f12 0x3206019884d0fbe 0x2c7c26089291071 0xcc640856d102a) (w 0x1b646d340339a86 0x1d543d3850b0bda 0x36aa58fcb1b0efe 0x2c7c28586850db2)) (q (w 0x2c6c3d38dad179e 0x142c04b4b1f8066 0x2c6c3bf87550f4e 0x2c7c5e7868711da) (w 0x2dc442b40978066 0x9040bf8ba290af 0x31820bfc6850c96 0x5fa476c46908d6))) (q (q (w 0x5fe26c839910ae 0x1c460298711097d 0x239446d841f02fd 0x1d6c285857303a6) (w 0x21142ed87ab0f0a 0x324a0bfc033012e 0x25d442241b7836e 0x25e019809702fe)) (q (w 0x86c57483ff17d5 0x4a431386250d0a 0x215e0218bc282ff 0x1ae438484bb1b4e) (w 0x16c4339817f0bc6 0x1e8c3bb84d90e9a 0x20cc27883ad09ae 0x114579417f906e))))) (q (q (q (q (w 0x1b62472c17108fa 0x2fc53e88530d3e 0x1e8c25d84750282 0x23943df874d0eee) (w 0x1a1c09485e30bc2 0x16c40bf86730d06 0x25c2b888371066 0x20a204bc0330ae6)) (q (w 0x25d441b417f9636 0x13ce279862491cb 0x25d2579cb1b0ee9 0x2bcc41b8b1f99ae) (w 0x25e01980971afa 0x12f45b18c310d59 0x1ebc2008673043a 0x16c428587890ebe))) (q (q (w 0xcc42388c312fe 0x289404b884d1072 0x4445038c368067 0x46403a40978c9e) (w 0x9440c481d092ff 0x21bc04b8678940f 0x14b423740978b8a 0x274411c862690df)) (q (w 0x17dc01142398bbe 0xfa46244af38066 0x35bc3cf8c669747 0x2f0e57287750966) (w 0x352c00584e90935 0x2d46c84beb88d6 0x3642618c523195e 0x348411283f117d6)))) (q (q (q (w 0x30c45be859b0b32 0x17dc54a819d04e6 0x31143478032844b 0x30c6005871497d7) (w 0x59419d8c07001e 0x34d261bc35b06a6 0x1ecc18d833b1862 0x30c663889350d1e)) (q (w 0x30c43b1c4690ec5 0x11541dc8a95186e 0x17dc623805f0c76 0xcc5ef8af3048e) (w 0x2942bb8dc718d6 0x193432a82a08c77 0x30c45f5859a9863 0x2f7c02c85f7033e))) (q (q (w 0x15dc6e38c6b0c76 0x1a4a31dc033014a 0x17a5f5c33d09d2 0x5cc4564ba39746) (w 0x2f7c5d18311044a 0x21820b9c5f717d6 0x5cc02d84611a22 0x18ec2b682770c86)) (q (w 0xcc2fb8beb032e 0x24a4391417395e6 0xccc11e422597ee 0x2fdc56082a8847b) (w 0xcec0058ab31896 0x1a3c43f8d990636 0x18ee1898beb126a 0xfbc006833b04b9)))))))))) (q (q (q (q (q (w 0x67c0c38be70b42 0x17dc5f5863b0f62 0x3c1124187847a 0x1a3443f84c10016) (w 0x4c419d829f0332 0x61c2b688ad06a6 0x170c2e08beb0626 0x17dc0b986391402)) (q (w 0xfc46a941738066 0x5bc28141878a46 0x301a11ec4df044b 0xd0c347425d868a) (w 0x192a31dc6050c73 0x1622158c5430562 0x7d437f8585083a 0x4a410e82ef0d5a))) (q (q (w 0x1bc010840105f2 0x107651e89410b52 0x1e8c2c4c5bd0f31 0x2d9c10e8bc28b7b) (w 0x21862d4806f1282 0x21fc27486050009 0x1fc448a88e7126a 0x2184401864b04fa)) (q (w 0x5cc4d6848b1aea 0x23e2430cd430066 0x1dd46c5892913ea 0x192a4fac3330ada) (w 0x107620e8ab384f6 0x24d43f880c91501 0x299c2f38605113e 0x20b43ee8c0708ea)))) (q (q (q (w 0x10743ad8785106e 0x130427384e9028e 0x122c6ba89f50d22 0x21841998173135a) (w 0x24c4347441d8066 0x2184199841d060e 0x24fc3f5441d8066 0x9450b45e78ffa)) (q (w 0x255c443402589be 0x8f426f871907ae 0x24543488a41067a 0x179c012845f09be) (w 0x137c48a8173135a 0x3172012c033083a 0xc5c346869108ba 0x920b9c4df12d6))) (q (q (w 0x107426f8173167a 0x21fc55840258066 0x1a4465189ae82e7 0x10765008b7c862f) (w 0x9419e833b02e5 0x9401983170066 0x5ce02d8718804b 0xd4218bc6df0e0d)) (q (w 0xcec60645e784e2 0x218665282c08dbf 0x2ce2498c199053d 0x29024abc00b001a) (w 0x864313496b8a16 0x2be05785b50a62 0x21f24d7c0d1115d 0x2d1c67d49f58732))))) (q (q (q (q (w 0x1dd448a8d6f1aea 0x2a060078d0c94cf 0x299c579c60d067a 0xcc348868d04b6) (w 0x2ce6346803294cf 0x976348825b04b9 0x142c34983391481 0x6c418b835e9747)) (q (w 0x8e40bb85830556 0x33cc41f8ccd1482 0x211424584130c1a 0x5de28585d513a2) (w 0x11d426380af10a5 0x6bc1cd839910fa 0x9743f8827d12ca 0x110c4e8853f02ee))) (q (q (w 0x20b42858ba30baa 0x1e143d588371006 0xcc53388450eb6 0x2be012857303a6) (w 0x337c095c12b0e31 0x5de03c8431078e 0x312c5fb8a630551 0x8e612d833d0363)) (q (w 0x2ce40bb89150d22 0xcc0128571015e 0x5de1f7875c815f 0x219a12ec79716c5) (w 0x3fc24c42238446 0x1e403b8618862f 0x110e12380ae878f 0x12642188c0b0d21)))) (q (q (q (w 0x9422180331672 0x302c21887188ae3 0x24643468691078e 0x2bc01985710c9e) (w 0x31aa057c0250886 0x24fc3f4444388ba 0x3c4c587228ae3 0xcf45fb800d0016)) (q (w 0x26b42b887fa8ae7 0x1a442b485728ae3 0x1a3430285d510fe 0xf8c38c4573815e) (w 0x205230cc07900b6 0x17a433c80d0bca 0x140c0b7834d113a 0x186452e845700f2))) (q (w 0x250c3f5487f8ae6 0x219c2f283970fae 0x203453a87e290cf 0x24cc43385c70f9e) (w 0x322c2b88867935a 0x15a42b5857310fe 0x571815e 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(1,0x31a042011004800c004),(2,0x6702b813c097),(3,0x7f82f815e0a7),(4,69825095778335),(5,0x6702b813c093),(6,0x6702b814609e),(7,0x67030c15c09e),(11,0xf00610288124070),(12,56629748113433),(13,0xc20120030009),(17,0x7f83b81c20db),(18,0xf807883a41cc0db),(19,0x7f03f01e00e6067030815c09e),(20,6510305350),(21,0x610288124007),(22,0x8400a0030009),(24,6913015815),(25,0xfe07c03a41cc0db),(26,0x610288124089),(27,0x61028812e092),(28,0x61029c144092),(29,0x638308144092),(32,13423018121),(33,0x2a00600288138098048),(35,11275534473),(36,13423149193),(37,0x610288124005),(41,0x33204c0160070020004),(42,56631359135817),(43,0x5f02bc14e0a0),(47,13691617436),(52,0x32a04e0170078020006),(53,0xf407683301640a4),(54,0x7002881380980480160070020004),(55,8389484580),(56,0x61028813e092),(57,0x6102bc144092),(58,0x678308144092),(62,0x1e20ee073838816e0a9),(67,0x1e80bc05602a013a099),(68,0x1cc0be05b82b8150096),(69,8523595807),(70,0xba051827813809b),(74,0x11a02d0070036017),(75,0xfd07683ac1b60bb),(82,0x7603a41b60c5),(87,0x1f00e907303781b60ba),(89,0x11400e006002a012),(93,85772108734610),(96,0xfe03801b80c803e019),(97,8523079705),(101,0x4e01b00b803c01800b8048020006),(106,86871620378770),(107,0x5b027812e092),(111,0x3801b8080032014),(112,0xf2049014806402c014),(127,0x3ac1c20db069032c15809f),(132,10403119255),(138,0xe006401fc0be048),(149,0x3781b60ca05d028413c09b),(153,0xf107783ac13c093),(156,8523096095),(157,0x5f01c007c032008),(158,0x7003441960c8),(163,15033155601),(166,0xa801c00c004c0248110052019),(174,0x1200108078038018),(175,0x120030008403c01c),(182,0xc401c00c004c0248110050018),(185,0x1bc0db066832817409e),(187,0x1dc0eb071036c19e0ad),(190,0xd305b8298130092),(191,0x1e00e003f81f40ce060),(195,0x7603ac1b60c3),(197,0x3c41dc0e106d833c1940c6),(202,0x12401600a004a022),(203,0x1e20ec075836c14609e),(207,94569275629730),(209,60480052076579),(211,69825900961833),(214,0x24806701b80b004e025),(216,0x1cc0ce05d02d815c09e),(217,0x24c06601700a004e022),(218,0x93019807003601800b8052008),(219,0xaf0548290146088),(225,0x3381840be05b82c813c092),(229,0xb605702a014e0a2),(230,0xe605702a014e0a2),(231,0x3781b60ce065030c1760ae),(232,0xe605b02b814e0a2),(236,0xd80500248110062029),(237,0x7f01c00bc052024),(238,0xf20490148098048019),(240,30789077336081),(256,0x77819c0c4049),(259,0xeb06702ac14609e),(267,0xec075839c1760af),(273,0x1d80eb06d830c15a0a5),(274,0x7083781a009d),(275,0xed05f02ec1640ad),(276,0xf005882b81500a5),(284,0x3fc1de0e606702fc1740b6),(285,0x1d60db06602f81760b2),(286,0xff070836c1a009d),(289,0x7c03a80f0063),(291,2072811),(302,0x2e809803d01d00b0038004),(306,0x2600c405c02c0140070020004),(307,0x38013806202e0160078020006),(316,0xf005882b81580a8),(335,12617810068),(340,0xce05b02b813c036),(344,0x67031011806e017),(368,0xfa04c02100f807602a00d004000c004),(377,0x3a817c0bc05d82b815809a),(388,13422370833),(390,0x3f41d60de06d82fc17a0bb),(391,0x3e41ce0d006483181880a8),(395,0x3ac1c20de06d834815809f),(396,16980541675),(399,0x62009c03f01d80dc020006),(405,0x1d80eb05e02c015a0a3),(431,0x29405a0270130096045),(432,4631060530),(433,0x1d80bc05802b41540a9),(434,0x28c0660318138090047),(435,0x14a03501880b404e0260118088043),(436,0xfc05b01f00c403b),(437,0x1d80eb06d830c1740ac),(441,0x1d00e30680324186088),(442,0x1d40de06d833819809a),(446,68726054035529),(448,802893),(450,0x61028812e095),(451,13423386818),(452,13691822274),(453,13691846853),(455,4899495958),(458,0x6e033818809e049),(462,0x28c066027012008e042),(467,0x67032018e0c2),(468,0x73032018e0c2),(469,0x73033818e0c2),(472,0xe0060027012408c02e00f0040010006),(475,0xba05b02600bc03a),(480,0xfe05b02600fc05e),(481,0xeb05f02ec14609a),(482,0x6702380dc05c02200f005c020004),(483,0xf007783a81cc09f),(485,15906218132),(495,0x14a035019c0c405a0270130088043),(505,0x6d03301960c7),(510,0xce03f01c00bc052008),(522,0x5400e00600260124088008),(523,62129655504975),(524,0x7103781b009e030),(526,0x1e20eb071036c19e09c),(542,53331616145416),(545,0x7883841a20bd),(547,0xf1075839c1940aa),(548,0x3080700288138098048),(549,12616769557),(551,0x1d80e106783341940c4),(560,0xe006883381980c8),(561,0xf006883381980c8),(562,0xf0070034419c0cc),(563,0xf0070034419c0c8),(583,0xf206701f00dc064029),(598,0x3f81f40e205b01d804000c004),(612,69825901371471),(614,6912958543),(633,0x7103701b00c205f),(682,0x1e20eb074039c18c0a6),(696,0xf107503a41cc0e106f036c17e0ba),(697,0x3fc1e20e907303781b60ba),(703,0x1fc0da06b01f00f0076032),(704,0x4a80de06301700b0056022),(708,13422616593),(709,60480320782378),(725,876621),(731,68727060938797),(734,15436677137),(738,0x7e83b41d609c),(739,60480052543561),(740,0x7e83d01e20ed),(741,16980541681),(742,0x7e03c01da0ea),(743,0x3b81d60e205501c40a0030),(755,0xbe05e02b41520a0),(778,0x1fc0fc07801f00de06b),(779,0x6602b0136095),(780,0xde06d833c19a0ba),(791,69825901379663),(792,0x1e20eb07483841b60cd),(793,13691764912),(796,0x7f83b816e0af),(797,0x7f83c416e0af),(821,0xf907a0324152099),(826,0x7703b01d60db066030813e09b),(842,0x7f83c41bc0af),(844,0x30a042011004800c004),(845,7248560201),(846,0x312042011004800c004),(847,0x189031804800c004),(848,0x32204c0160070020004),(849,0x33204e0170078020006),(850,0xc200a0030009),(851,0x78833017c0a9),(852,3252489),(853,3318025),(854,0x30804c0160070020004),(855,0xf107703a019a0b0),(856,0x31804c0160070020004),(857,0x32204e0170078020006),(858,0x32a04c0160070020004),(859,3186987),(860,0x30a04e0170078020006),(861,0x4e02600b805801e00e004000c004),(862,0x31804e0170078020006),(863,3219787),(864,3219805),(865,0xf105f02f01520a0),(867,3252501),(869,1630359),(875,3252517),(876,8389410861),(877,3252519),(879,0xff07e033817e07c),(880,0xb005682a414c088),(882,0xf105e02ec15e0a0),(883,68727060914236),(888,89620667891861),(889,0x2700fc0740360170078020006),(890,0xe106f0340192099),(891,0x610288124011),(892,3187015),(893,3252551),(895,3187019),(896,3318091),(898,0xda061028812405a),(903,0xc205d028812403a),(904,0x3e01800b404c0160070020004),(905,3187039),(906,0xe0061028812407d),(907,0xe006702b813c060),(908,0x1bc0db06502e813c09c),(909,0x1f40e006f03501980c204e01700b0020004),(910,0xce0570278130018),(913,0xc80610288124048),(914,0xea061028812406a),(915,0xfe061028812407e),(916,0x6d8348134016),(917,0x3b01d60e607102a014e0a2),(918,0xe00610288124060),(919,0x7c83c41b00a9),(920,0xfc061028812407c),(921,0x18802700e006e03200f0058020006),(923,0x7c83c41c20c9),(925,0x7f01c00dc06401f),(927,0x77039c1c40ce063030813c092),(929,0xf907a039c1c20c9),(931,0xc205b0288124036),(933,0x7f82dc14c096),(935,0x7382ec16e0a9),(937,0x26010805202500e0048020006),(939,68726389317673),(940,0x6140fe06f0358078020006),(942,0xee07583881940ad),(944,647190),(945,0xeb06d83181880c3),(946,0x3c41ce0e10648318188088),(947,0xce05702a013c028),(948,0xf405902a0144094),(949,0x3f01e00ee07583881980ca),(951,843826),(952,0x1dc0e70710308144092),(953,0x7f83841b60bb),(954,0x7e03981c0066),(956,0x1c00da061028812407d),(958,0x1dc0ec07583881620ad),(960,0x3c01dc0eb07102c415c0a8),(961,0xda05b02600b4017),(963,0x1d40e607001c40de060),(965,0xee074039c18c0c3),(967,0x39c1c40c603f80ec070037),(970,17114652847),(974,0xda06702b813c05a),(976,0xdb05e02ec154093),(982,69825901322313),(984,94569275646117),(985,0xb605402600f2039),(1063,0x1ce0c906182dc1660a9),(1064,16980582616),(1065,0x31004e0170078020006),(1066,0x4e02100b804401e009004000c004),(1067,0x15003881b00c004e026012007a02d),(1068,0x3881b60d206783181880c3),(1069,0x7003200c0045),(1070,69826370822199),(1071,12752216218),(1072,0xc205f02dc14c09f),(1073,0x2a204e0170078020006),(1074,0xfd07c83881a40b2),(1075,0x3f81d40e606402d8150067),(1076,62129588461606),(1077,0x31204c0160070020004),(1078,0x1ea0ee07582f81760af),(1079,7315169300),(1080,0xf4075839c1a40b2),(1081,0xfe03b01c00dc064019),(1082,7248560195),(1083,0xbc05d82c813e09a),(1084,0x6f036c176093),(1085,0x36c1a40bc05d82c813e09a),(1086,0x338138084037013805c020004),(1088,0xed06d834819a09a),(1089,0x7f03f01c007e),(1090,0x77831c17e09e),(1091,68726859587658),(1092,0x7c83881a40b2),(1093,0xf1074039c15e0a3),(1094,69826572541994),(1095,0xee07583281760a3),(1096,0x7c83d01c2099),(1097,7248601124),(1098,6577266724),(1099,0xf805b01e0076033),(1100,2072812),(1101,12282282134),(1103,6913015887),(1104,69823149498407),(1105,16980582632),(1106,6912770084),(1107,69826572509246),(1108,0x7c83601920a9),(1109,0xf107402a414c088),(1110,0x7882f01520a0),(1111,12752183446),(1112,17114292378),(1113,14966317118),(1114,5),(1115,0x7f83c41ce0be),(1116,0x7c83d01ce0a9),(1117,12550856854),(1118,0x7882f81520a0),(1119,8523751503),(1120,1040463),(1121,68727060881444),(1122,0x5f02f017609a),(1123,8523472958),(1124,0x7e83c41da09c),(1125,2040024),(1126,8523489359),(1127,69825498570784),(1128,0x6702fc14e09e),(1129,0x7382dc152096),(1130,0x7f839c1bc0cf),(1131,8523620414),(1132,0x1dc0e8073838816e0a9),(1133,69826572509222),(1134,0xf40590290130092),(1135,6912786470),(1136,6912811046),(1137,7382818886),(1138,0x1f80e603f81f00e205e),(1139,17114259606),(1140,0x1e20eb070837c15e0a1),(1141,1884165),(1142,0xdb06982dc152098),(1143,2072820),(1144,0x710308178092020),(1145,12818833505),(1146,0xe106f836c1860ae),(1147,8389533756),(1148,60480321019977),(1149,0x7f83c41d60de),(1150,2040040),(1151,0x5b82c804e017),(1152,0xee074039c0c6027),(1153,0x7501f40da005),(1154,69825498406967),(1155,0x31a04201b80cc00c004),(1156,0xe106c026412c088),(1157,0x7882f81780a9),(1158,16040058974),(1159,0x3b81d00e7071032415c09e),(1160,16980000916),(1161,0xf10708378192099),(1162,17114579127),(1163,0xf1074033c1960b0),(1165,0x1e20e807383401600af),(1166,16712081577),(1167,0x1d00e705b82c0152088),(1168,0x7f03c01d40e70710308144092),(1169,1663173),(1170,0x7003781a80cc04e0170078020006),(1171,0x7f82dc1600a0),(1172,6912983113),(1173,0xeb06d832c17a0bb),(1174,0x9c04c01e80b804a01e00e004000c004),(1175,876594),(1176,0x5e02a4146094),(1178,17114710199),(1179,4698071065),(1180,0x1e00e606402d8130070),(1181,7584178244),(1182,0x7a02c80fa06b),(1183,6577152055),(1184,8389484604),(1185,0x67031011806e029),(1186,0x7e83d017806d),(1187,69826169856038),(1188,0x7a02f016e0a4),(1189,8523726945),(1190,0x1f80f007503800fe07c),(1191,69826169856070),(1192,0x3d01d40e606903081640a2),(1193,0xe8073831816e0a3),(1194,0x1dc0e7071031816e0a3),(1195,0x3c019c0c205702780fa06d),(1196,0x1d80e906d834019a0ca),(1197,69826572542046),(1198,0xfc07803a81c0044),(1199,16980582636),(1200,6308683801),(1201,557085),(1202,60480052191267),(1203,0xdb0690328174095),(1204,0x6e033818806e029),(1205,0xfc05d02d80f8067),(1206,0x7503800fa06a),(1207,17114316911),(1208,17114710079),(1209,0xbe05e02ec16e0aa),(1210,69826572509278),(1211,0xfe07803b01d60e6071036c1a40ca),(1212,0xf1077034016006d),(1213,0xa501a80ce06202d0130088043),(1214,10134208582),(1215,0x1b60cf06102ec14409b),(1216,69826169856094),(1217,0x13805c02100f0070030006),(1218,0x1840a204901fc0e206f),(1219,6912811030),(1220,0x6e033812407e037),(1221,7382818889),(1222,0x3d01cc0e206d8308144066),(1223,0x3f01e00e607003200f8044),(1224,16040058942),(1225,0x7f83c41ce0de),(1226,12818833518),(1227,5369307206),(1228,68727060881481),(1229,0x7f83ac1ce0de),(1230,0xba059827813809b),(1231,0x5e02c014003f),(1232,0xf407103481760b7),(1233,0x17c0a004901c0080032008),(1234,0xbe05d82dc14c096),(1235,68727060881476),(1236,0x7f83b81bc0bb),(1237,0x2600b00500250110070020004),(1238,15705358435),(1239,0x5f02dc13e099),(1240,16980541627),(1241,0x7c83d01e20a9),(1242,0x7f837816e09f),(1243,17114685615),(1244,0x1fe0f1074034015e0a9),(1245,0x7f83c41760af),(1246,0x6d03200b4045),(1247,0x5b82c813e099),(1248,6308896847),(1249,0x3c41d80e8064031c1840b0),(1250,8523333663),(1251,8523276319),(1252,56631157661718),(1253,0xe705f02dc146096),(1254,0xff075839c18c0a6),(1255,0xe705f02dc1640a9),(1256,7382818854),(1257,0x1e20ee07403841920b0),(1258,12684599404),(1259,0x5f02f01760aa),(1260,0xeb05f02f01760a3),(1261,0xe805802a4110025),(1262,0xff075839c1bc0be),(1263,16711639204),(1264,0x7502f81780bb05902b81580a2),(1265,0xbe05e02ec14e0a3),(1266,12684599409),(1267,0x1920a9050026412c094),(1268,0x1f80f0075039819007c),(1269,0x3801b80c806202f),(1270,8523571270),(1271,69825498406943),(1272,69825498374175),(1273,0x6f01c00dc06402f),(1274,0x33813808e037013805c020004),(1275,0x3fc1ce0e105f02dc14e09e),(1276,17114316895),(1277,0x7f83841b60be),(1278,0x3b41d40bc05d82c814409a),(1279,0x1d60be05e02ec1640ad),(1280,0x7883b41d609c),(1281,0xdf05e02ec16409f),(1282,12751970459),(1283,0x7302d81560a7),(1284,0x1b00c90548280132094),(1285,0x1de0e206d834c15e0a4),(1286,0xec075839c1b60cf),(1287,0xf407383481640a3),(1288,0x7a83781b60ca),(1289,0xf107603a019e0b0),(1290,0xfd07a03c41d60bc),(1291,0xf807083781a00c8),(1292,8523571262),(1293,0x36019e0cd0648318188088),(1294,0xeb06f036c1a40cf),(1295,0x1b00c90548280132096),(1296,53880298102827),(1297,0xea05702ac1520a5),(1298,253),(1299,0xfe07803800e005f),(1300,0x1fc0e006f8308144092),(1301,0x7a03ac1a40a3),(1302,0x1d40e607001c40c0026),(1303,0x7f03801be0af),(1304,0xfc06702b813c061),(1305,69825297080375),(1306,0x7803a80fa06d),(1307,7248633924),(1308,0xf907703a41ce0e206302d815c0a2),(1309,68726658187332),(1310,0x7301f40d6044),(1311,0xfe07501f80fa044),(1312,0xfc05d02d80f8062),(1313,0xfe07501f80fa06d),(1314,0x1c40df069033c1880c3),(1315,0x1e20ee07383881920c6),(1316,0x1d60e206f833c1740a2),(1317,0x1e20ee075838819409c),(1318,0x3c41dc0eb07102ec14609c),(1319,0xfc0700308144092),(1320,0x1de0e205902bc1480a3),(1321,0xe006f8284138098),(1322,0xf204901800a4048019),(1323,0xea05b01f40da036),(1324,0xee07582f81760a3),(1325,0x1d00df06c033c192088),(1326,0xfe06782fc1740b6),(1327,0x3e01d80e006e026),(1328,0x7f03801b405f),(1329,6912696375),(1330,12752183462),(1332,6510329873),(1333,0x7c83d01e20e7),(1334,0xfe04e02600fc07602c00e004000c004),(1335,0x7f038814005e029),(1336,0x1d00e707103201840a6),(1337,0x7f01d80e006e016),(1338,0x7f035819c06e029),(1339,0xde06d81f40dc06b),(1340,7181197362),(1341,0xf107703b01a00ad),(1342,0x73019809c04c01700b003c01c),(1343,69825297080351),(1344,0xe006702b813c07d),(1345,97314363261008),(1346,0xf107583a01ce0c6),(1347,69826169520175),(1348,0xce063027010805c01e009004000c004),(1349,0xfd07a03ac17809c),(1350,0x500248110052019),(1351,0x9203801800a404c019),(1352,0x6702b814e09e),(1353,0xdf05f02f016009f),(1354,0xee07603ac15a0a3),(1355,7248355364),(1356,598036),(1357,8523620374),(1358,0x5d02b01560a7),(1359,0x1d40e003f81bc0ce060),(1360,909391),(1361,6912811044),(1362,4899520520),(1363,13355319369),(1364,8523669583),(1365,0x7c83c41b00c9),(1366,0x7c839c192099),(1367,0x1f00ea07301fc0f006f),(1368,0xf806702b813c078),(1369,1466466),(1370,60480052314179),(1371,8389091373),(1372,0xfe06f0278124052019),(1373,0x6200fe04e01f80ec020006),(1374,0xc80280118022008),(1375,0xc80638140022008),(1376,0xce03e01d80e006e029),(1377,0x5f02dc15e0a3),(1378,0x6d834819409f),(1379,51683154042906),(1380,0x71030817809201d),(1381,0x1fc0f007783a81be0ae),(1382,0x5f02dc16405e),(1383,0x7d03881b805a029),(1384,0x1b00c90548274132094),(1385,6308831299),(1386,0x1d80eb06d82f81760a3),(1387,68727060521005),(1388,0xe004c01800bc037),(1389,0x71036014005a029),(1390,0x7d038814005a029),(1391,0xe606402d80bc036),(1392,7181492274),(1393,69826572542014),(1394,7),(1395,7584178249),(1396,69826572066863),(1397,69826572148783),(1398,7584202769),(1399,1220676),(1400,0x3080600288138098048),(1401,0x3fc1de0eb07002fc15c07d),(1402,13624737991),(1403,0x2700c805c01e009004000c004),(1404,0x31005f02880fc05c006),(1405,0xf405e02c81520a3),(1406,0xf005401f40da028),(1407,0x28c0660270120084016),(1408,0x7082f8178099),(1409,0xfc06d01fc0f805f),(1410,0xe106c0264128088),(1411,0xf1070836019a0a0),(1412,69826572410959),(1413,0x1780bb05902bc15609a),(1414,0x1e20eb074039c1c40a6),(1415,69825901322319),(1416,6308798531),(1417,0x3801b80c805e016),(1418,2072764),(1419,0xbc05d82a814609a),(1420,0x73838c12406a),(1421,69827377897575),(1422,0x7a83781b609a),(1423,0x3f81f80e003f81f00e2067),(1424,0xff07883ac1bc0be),(1425,0xbe05d82c815a09a),(1426,0xf107083601920a0),(1427,0x3a01cc0d80680338192088),(1428,0x33811c05c02200f0048020004),(1429,0x7e03b41d409d),(1430,0x1e80bc05902b01500a2),(1431,7181131831),(1432,0x5d02b81560a5),(1433,2072755),(1434,53332421304345),(1435,0xea05d01f40da03a),(1437,0x2280b004401c009004000c004),(1438,17114579131),(1439,0xfe07803a81ce0e206102ec166092),(1440,0x185031804800c004),(1441,0x7883a01ce0e206302d81500a2),(1442,0x31a045011004800c004),(1443,58830784782391),(1444,0x1e20ec07583881760af),(1445,0x1840a204c02480bc037),(1446,0x7f01c00dc06402f),(1447,0x370190068028013),(1448,69826572460111),(1449,0x1c40dc05001c00dc06402f),(1450,0xf007782c41580a8),(1451,8523726939),(1452,0x5f02ec1640aa),(1453,0xf406982c8148098),(1454,6308683807),(1455,56629748228121),(1456,17114603679),(1457,0x13007a03a0160070020004),(1458,0x39813003e01c00dc064029),(1459,884741),(1460,0x18403e80b0020004),(1461,0x7882f81780ad),(1462,0x1dc0e8073831815e0a9),(1463,0xe8073831814c06f),(1464,6577119251),(1465,0xe105f02f0160099),(1466,0x1cc0b705902a0144096),(1467,0x1d80eb071036c1a40cf),(1468,0x1dc0e8073838815e0a9),(1469,0x1f00f1070833c19005f),(1470,0x1e20ec07583881b60cf),(1471,0xf1073838815e0a9),(1472,6510305302),(1473,0x3e41ce0d00648318188088),(1474,1826967),(1475,0x7e83d01e20bb),(1476,0x2a007f03801800a204c),(1477,0x1e20ee07603a01c20cf),(1478,8523571222),(1479,0x3bc1d60b605781f40e2036),(1480,69826169856062),(1481,0x6102ec166036),(1482,0xec07583281760a3),(1483,13691756731),(1484,0x618270130095),(1485,0x1cc0ba05b01fc0cc05e),(1486,62129789821002),(1487,0xf107703b01d00a9),(1488,0xbc05d82dc16409d),(1490,0x1e20ee074034016006d),(1491,0x1b00b60500278132088),(1492,12282150975),(1493,12752183319),(1494,0x2f81780bb05b02b81500a7),(1495,0x9501c0080032008),(1496,0x6d8328176093),(1497,0x1fc0fc07c03c01cc078),(1498,14966120521),(1499,0x7e83d01e20eb),(1500,0xf40590290130097),(1501,62129588420644),(1502,0x7583781b60c3),(1503,69825901084719),(1504,8523079702),(1506,69826572116015),(1507,0xa801c40d80600270130090030),(1508,0xf4071036c1860b2),(1509,16040583295),(1510,17114259479),(1511,8523669551),(1512,7584178212),(1513,16711999657),(1514,0x7f82dc1640a6),(1515,0x7103701ac0c2049),(1516,0x67032c1900c7),(1517,0xf405b82a0144094),(1518,17114710203),(1519,0x7f83c41d60bb),(1520,0x1dc0ec07583881760a3),(1521,12617809941),(1522,0xe7071037c19e0a6),(1524,0x3d01c00b4052026),(1525,0x7f83b81b609f),(1526,0x1e80e605b82a0148098),(1527,0xe604c01980bc037),(1528,0x7f01d80e006e026),(1529,0xfe07e01f00c2016),(1530,0x1dc0e7071033815c09e),(1531,0xe606702b813c066),(1532,0x77833814e09e),(1533,0x1e20c905802a414c099),(1534,0x1d00c905802a4148099),(1535,0x3a01ce0e205f82dc1640a6),(1536,0x1e00ee07103280fa06d),(1537,0x1d00d80648318184088),(1538,0x3a01cc0d80670324184088),(1539,0xfc06702b813c07c),(1540,0xe106f03601a0099),(1541,0x1e00ef075039819c0bf),(1543,0xff07e03ac1bc07c),(1544,0x7f83ac16e0af),(1545,0x7f83ac1bc0cf),(1546,0x6f036c1a40c5),(1547,0x7803801a20cb),(1548,0x1e00e006f036c1a40d1),(1549,15034171517),(1550,0x7f837818e097),(1551,0x5d0270136097),(1552,0xf005d01f40da03a),(1553,0x1f80ba05b01fc0f803f),(1554,0x1ea0e705782a81480a3),(1555,69826169856073),(1556,0x1ea0ee074039c1be0bf),(1557,0x1bc0db06901f40dc06b),(1558,0xe807382a4146088),(1559,0xbe05b82c815e0a9),(1561,0x1e20ec06803241600a9),(1562,0xdb06602ec1580aa),(1564,0x1e20eb06d83341760a3),(1565,0x1e20ee076039c1c20c9),(1566,14966841471),(1567,0x6140c404201d808800c004),(1568,0xff073837817c0af),(1569,0x618278130097),(1570,0xbf05d02b01560a2),(1573,0xce05d02b813c03a),(1574,0x3b01d60e206502e81580a2),(1575,0xf405b82a014c093),(1576,0x74039c18c0c305b02cc1500a2),(1577,0x1dc0e8073833815c09e),(1578,0xf1073833c1920a6),(1579,0xbf05602ac14409b),(1580,0x7f03801a80cc03e0170078020006),(1581,0x7f839c17c0af),(1583,0xfa05b027013005c02c00f004000c004),(1585,0x5e029013a099),(1586,0x3b81d60e206502e81560a7),(1588,0x1d60de06d83481760ac),(1589,1671357),(1590,0xe705b82c8152096),(1591,0xf406602c8158099),(1592,17114710175),(1593,0xbc05602a0144094),(1594,0x3b81d00e7071032416e09e),(1595,92370051023005),(1596,0x3d01640a8051026012a092),(1597,0x73838c12e092),(1598,0xe005e828413c098),(1599,0x7382f816e0a9),(1601,0xff078839c1bc0be),(1602,0xeb070836c1a40cf),(1603,0xf1077839c13c097),(1604,0xef075839c13c097),(1605,13825990839),(1606,0xfa04c01e80ec06202e01600a0020004),(1607,0xfe077837c17e07e),(1608,0xfe06702b813c07e),(1610,0xe00508278130095),(1611,0xf1076034017e0af),(1612,0x3a01ce0e205b82c81520a6),(1613,16980476108),(1614,0x1e20e707102dc1640a9),(1615,0x5e02ec16e09a),(1616,0x3bc1d00e7071033818c09e),(1617,0x7f83c417c0af),(1619,0xe707182d8124036),(1620,0x1d00d0065832418c088),(1621,0xbf05b02a014e0a2),(1622,0x5e02b4152094),(1623,15235055764),(1624,1532079),(1625,0x7403881a40cd0648318186088),(1626,0xf107382a414c088),(1627,0x5b82c015e0a0),(1628,68727060840484),(1629,0x7303680fa066),(1630,0x7e03981b4066),(1631,12215083159),(1632,0x3c41dc0eb071036c1760aa),(1633,0x3c41dc0eb071036c15809c),(1634,0xfe07e03a80fc044),(1635,0x7f03800fc07d),(1636,0x1b60be05d82c815409f),(1637,0x7a033016e0a4),(1638,0xfc07803a80f8044),(1639,0x7803800fa070),(1640,0x1e20eb070836c19a0c4),(1641,0xfc07803a80f8024),(1642,0xe607001fc0cc05f),(1643,0xfe07e03800f805f),(1644,0x1fc0f00750398190070),(1645,0x1e00ba03f81c00bc037),(1646,60480321019942),(1647,0xff06d833c19409a),(1648,0x7e03a80f8063),(1649,0x5d0278136095),(1650,0x1e00ba03f81f40ce03a),(1651,0xd305f02ec15409a),(1652,0x6d832817e09f),(1653,0xec075838817e0af),(1654,0xce05f82ec14609e),(1655,0xfc07801f00d6044),(1656,0x7a0330164094),(1657,0x7e03c01d406d),(1658,0xbe05e02ec1640af),(1661,0x7002d80fa036),(1662,0x1d40e605401fc0de028),(1663,0x3a81780bb05902b014409a),(1664,0x1bc0db06102fc14409f),(1665,0x7803a80fa03c),(1666,0x6d834c15e0a2),(1667,0x7e03e01c0078),(1668,0x1f80ea07301fc0f806f),(1669,0xdb061028813e09b),(1671,0x3c019c0c2057028813c070),(1672,0x6d834c19e0a2),(1673,0xde06d833c1940a2),(1674,0xf906682ec1500a2),(1675,0xc205b82c8144092),(1676,0x3c01d40e607002d8150060),(1677,0xe005d01fc0be03a),(1678,0x1f00f1070837819e0c8),(1679,16980041876),(1681,0x7a02dc148094),(1682,0xdb065830c15c09e),(1683,0x3a81bc0db06903141760a2),(1684,0xc205f02dc144092),(1685,0x1fc0f007501f80fa06d),(1686,0xf406602c8148094),(1687,0x7f03c01d40e7071033815c09e),(1688,0x1dc0ec075833814609e),(1689,0xdb05d82b813c093),(1691,0x1fc0f0077839819c09f),(1692,0x1d60de06d82b813c093),(1693,0xba04c00e806e017),(1694,0x1e80eb071034818409f),(1695,0x3f81f20ef07483381920ae),(1696,0x6702fc15c097),(1697,2072817),(1698,0x1d80bf05e02bc15a0a4),(1699,0x3b81c20db068033c1940c6),(1700,0xf007503980fe06f),(1703,0xff07883b01a00af),(1706,0xf1076039c1a00af),(1707,0x6f82e8136095),(1708,0xfe05b01f80c403b),(1709,0x1fc0ea07302e816c07e),(1710,0x1d80eb05e02bc15a0a4),(1711,0x5f02f015e0a9),(1712,0x1e00b603f81f40ce036),(1713,0xde06d830c1760ac),(1714,0xec07583881940af),(1715,0xfc06401f00ce047),(1716,0x1c20df06882f81780b0),(1717,0x6d832813e097),(1718,0x7002e80fa03a),(1719,0x7e038017403a),(1720,0x610288136097),(1721,0xce05f02dc15c09e),(1722,0x7e03a81c006a),(1723,0x7003200fa048),(1724,0xce05b82b8132097),(1725,0xdb06502e816609c),(1726,0x7e03c01c0070),(1727,0xf406902dc150094),(1728,0xf9074839c18a0c2),(1729,16711950489),(1730,0xe705f02dc1640af),(1731,0x3f81f80f00730308144092),(1732,0x7f03c01d80eb073038819c0ca),(1734,0xfe067027013005801e00e004000c004),(1735,0xe106d832817609f),(1737,0x1740b605401e4074039),(1738,0xc205b8288132097),(1739,0x1e00ba05b01fc0e006e),(1740,0x2f016c0a805202740f2039),(1741,0xf1070834415809c),(1742,0x6702dc164096),(1743,15033409553),(1744,0xf107483841a20b7),(1745,0x29405f02d0130096045),(1746,8389410893),(1750,8389451853),(1751,0x788384192099),(1752,11476992165),(1755,0xee075836c1860ad),(1756,0x7082f0160099),(1758,0x7083781a009f),(1759,0x1c20de0680324030011),(1762,0x1c00c205e027013009002e0100078020006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2474100,get4 yy_s2474100 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2474100 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee43d8831116d5 0xb0c160865d1b06 0x219c4d6864b04f6 0x20dc1bf8a3a90cf) (w 0x26b443388311016 0x2bc2b585690ae2 0x309c6ba45718ae6 0x2b02433cd77198e)) (q (w 0x219a43fc3210596 0x2bc2b985710ad2 0x204c66b8928913b 0x15cc0578569113a) (w 0x15c62b887750ae2 0x19645ba85230709 0x197451582871afe 0xa1c64581c28ae7))) (q (q (w 0x2df431b84388387 0xea40e183ef0bf2 0x194c2358469137e 0x19a41438573090a) (w 0xea632e856b0ad2 0x192c31bc27d19f5 0x250a48cc50b113b 0x24ce3e987e7072e)) (q (w 0x35bc2b883a91231 0x60c01c4919815e 0x11a451dc17d1287 0x15cc6658d8308d6) (w 0x63c44a4a678cba 0x2ce65598ac18542 0x5541aa4b6b8a16 0x11fc07c8ba71747)))) (q (q (q (w 0x21fc3f14bc382e2 0x2f0c5b587b90f9e 0x12432e8c6b14ce 0x15a4318856b0f9f) (w 0x31ac59c487f815e 0x21fc3fa8a678cba 0x142c05785690c62 0x11a451d8bec90ff)) (q (w 0x232c2b9847f08d6 0x21fc48c4a3b8cba 0xea4520487f8ae2 0x21fc28580af0ae2) (w 0xea431887ce8753 0x15a440185710ad6 0x220c1d4c87f015e 0x299a3e7c57111f6))) (q (q (w 0x20543e786310a16 0x15c447d83a90ad2 0x1f3e3ba83a9815e 0x9f43df82cb16c9) (w 0x1fa41908d830ff6 0x1f543fd87cf1476 0x15c447d88390ad6 0x333a1d4c0af0752)) (q (w 0x2c6c6be45719636 0x2ac69147cf8752 0xcec579487f831e 0x1f3c66386910d1a) (w 0x24542598d189233 0xea43e78cc71232 0x12cc2e388089477 0x24644d6868d0baa))))) (q (q (q (q (w 0x28ec2b787cf198e 0x2c7c42647cf815e 0xea46078919908a 0xdfc4c74a3b8f9e) (w 0x2d1c3f8498f9026 0x28ec48c883f122a 0x1f3e1d487cf1006 0x201248cc47b1195)) (q (w 0x24642ba4a3b99ca 0x2bc3e783a915e7 0xfa418b8718963f 0x17a18bc05b00ba) (w 0x332c678819d016e 0x19642918d87062e 0xa1c44888ed1456 0x24fc3f648ed8cba))) (q (q (w 0x2c6c6ac4a2b8a16 0x1f3c476850b1456 0xea451d80af163e 0x2fe4002889a9457) (w 0x183c3068239068a 0x1f3c51589fb0d1a 0x20541bf8cc48473 0x28ac58d8cd89457)) (q (w 0xea40578b1f0ade 0x8f438c4a2b8472 0xf1c605842b0862 0x28ac11ec9fb0d1a) (w 0x8e63e783a90472 0x28ae4c589191025 0x2114057884d0bb6 0x17545154b1f8752)))) (q (q (q (w 0x1f3c11c8b1f0d1a 0xdfc40a4239815e 0x28ae2b888828f9f 0x343a231c40508c5) (w 0x7341604b1f801a 0x2d1e1438077066e 0x2d966a485d71081 0x21325b5c0791a6d)) (q (w 0x7425f3c8450bb6 0x28ac4a64c0b84ae 0x2bcc0574a2b9106 0x2bc3ba88ed0752) (w 0x1dd2476c3a90472 0x66446e4c0d8472 0x26346c180110516 0x2ef405782390cba))) (q (q (w 0x2bcc13e864b0a12 0x1fec47687e9181a 0x2be11c80af0752 0x2bc4188d4914ed) (w 0x8e41d48839106e 0x183419e8bf6815f 0x27ec11e868d04b6 0x2bc11c83a90eea)) (q (w 0x196c2e4895e815f 0x8f654d88268473 0xc62057ca25015d 0x142c49943a98cb6) (w 0x4b405d45c99012 0x2bc47e40bb813a 0x5f44a188dc815f 0x5f6143846b08d2)))))) (q (q (q (q (q (w 0x20ba46ec22f00bd 0x5fe416882502fe 0x1f322b8c571198d 0x13ec1ac48ed92d2) (w 0x74412c82570c8a 0x9dc0f881f30306 0x24ce23d866c89f7 0x167a336c47f0cd9)) (q (w 0x1fa24afcd651662 0x26b4325498d97de 0x2cc61a28c4a95e7 0x15025f7c5dd10a5) (w 0x214c34c85df0356 0x323a0d5c86b0d5a 0xfe41af468b8d16 0x282e3298a0a86bf))) (q (q (w 0x29321fcc3f91b45 0xa1c5d04a4d8a4a 0x255629089549743 0x1b825b2c53916c9) (w 0x197462746e184e2 0x303e00a8c50981b 0x2182613c1591a01 0x3c4ab4861866e)) (q (w 0x27f614489fc92af 0x9a043c059010d 0xa2467f4027801e 0x30de1978cf49863) (w 0x99a59fc655167d 0x1cf412e42678106 0x5f6327817c84bb 0x1684675840907e5)))) (q (q (q (w 0x23442ad8bf504a6 0x1474271868f02b2 0x311e303868d09be 0x2d925d0c30b1741) (w 0xc4c0434b658c42 0x2cfe14b8b3e810f 0x59e23e81670a01 0x2c007800d0e45)) (q (w 0x2aae2408aaa9893 0x26b2627ca3b1005 0x16c44234c518752 0x14548889a98bb) (w 0x319e43e886898c3 0x35ca1b4c4b306d1 0x1e19c8a65000e 0xda4640c93f0fcd))) (q (q (w 0x139c2748d6f000e 0x1072003ca25015e 0x17221b4c5730ca6 0x2274520441d8966) (w 0x2bc0ac8157115e 0x15a420e4573944a 0x289452088fd0ad6 0x219c4948812883b)) (q (w 0x15a4242808706d2 0x107433386691366 0x2bc260857309da 0x28946b78007144a) (w 0x1076003857106d3 0x10744268be70d05 0x1c1b480af0982 0x1dd2003c65d144a))))) (q (q (q (q (w 0x142c003c007144a 0x1e0038c510eea 0x7cc0f7824b03a1 0x1c5128d0686d3) (w 0x10764a28892800f 0x1fca242c47f174d 0x2804321457194c6 0x28cc49487e28ae7)) (q (w 0x219e635835a8b93 0x137c26085c90ae1 0x1aba2e4c0af0e6e 0x23a41ad8c6b0c62) (w 0x35ca318c26f0bf6 0x322c16084f700ae 0x172402bc669050e 0x172605784e109ba))) (q (q (w 0x172444ecb9b1071 0x137402b84df0982 0xf122e4c0af09c2 0x35843f843c58192) (w 0x28942b88a3311d3 0x137c26085c9113a 0x2bc27084dd00ae 0x22762918bc88b93)) (q (w 0x73a4a2c7610739 0xd043484b9b87e2 0xe6455a4bc989d2 0x314614782c0956b) (w 0xe72591cb23041d 0x2ec43934b119622 0x323e05d8c309763 0x1e82440c8810ba5)))) (q (q (q (w 0x8be6d8819f045e 0x1e862fd82091981 0x324e05a80cd0151 0x45c17a8c39172d) (w 0x1e8466085f9001a 0x1e8614485250416 0x2d16140827f1689 0xe1261cc65b1361)) (q (w 0xcb4457889d13b2 0x197414483010546 0x33064b087c6994b 0xbbc344c31b0d11) (w 0x263c660866b1b62 0x213466b87f117ce 0x1c144830113be 0x12cc512865d0cc2))) (q (q (w 0x28aa335ca2502fe 0x28943ba866b194a 0x8a2335c661000e 0x199c658835303d2) (w 0x277c180866b0666 0x19ae33080070cba 0x2b024c7c7210be1 0x15a447e4a2b8a16)) (q (w 0x12cc51588129583 0xa2418082391582 0x288c6d84a2b8cba 0x1c515866a9447) (w 0x1745334a2b8cc2 0x26cc560819f1012 0x277c32e866b0f42 0x20223d0c661000e))))))) (q (q (q (q (q (q (w 0x179405d898b1556 0x1e84511882705ea 0x277c515882f0a16 0xc04151866b1962) (w 0x197433080070512 0x1e8633582390eea 0xccc48e8db105dd 0xa244ef83010f42)) (q (w 0x1e33080070cd6 0xd4a335c64f0ccd 0xe2a3d0c35918fa 0xdb460149b3881e) (w 0x23444574a2b87a2 0x102c2324a679136 0x35d2232c3d307a2 0xbd2652c6730b52))) (q (q (w 0x2a8c41b4b0b9616 0x33160de81f09547 0x1e9435d426d84da 0x174a35dc7510ef6) (w 0x1e82667c05b00b2 0x2ba3d0c26f066a 0x1e45cd4cd9967a 0xf0c0384b9b80ee)) (q (w 0xf0e5cd811710f2 0x23a63f988e90fd1 0x1efe3df8b1b0f85 0x2ef46c3830113b1) (w 0x2ec1514b9b90f2 0xba4215850302e2 0x9c1f7849d111e 0xa545cd8331065e)))) (q (q (q (w 0x26c443c8bbd1b0e 0x6646474b9b800e 0x277c180819d0546 0x1c4488b9b0512) (w 0x22442ba88fc9123 0x5c423f85008aeb 0x31441258d729123 0x19a419684f706b2)) (q (w 0x323e0b781349737 0x9a242c1710909 0x137427089b11962 0x1fea2bac0070aea) (w 0x33965128c4f989e 0x15d600385750b92 0x8140fd8d6300e5 0x339c24d41fb90f2))) (q (q (w 0x13ec397420583f6 0xd540b880ba89f7 0x122397c30110be 0x2f0e3368bc30ad6) (w 0xbd46d8856b09f5 0xcb45e180410176 0x277c18082a30e5e 0x13ee00385750512)) (q (w 0x17243fd89290fe9 0x1c27d80af0982 0x13ee27083c2815f 0xbd22bac5130b09) (w 0x36c40b8872f8176 0x32c4114835b0546 0x22a414489df0602 0x1cdc00380af08f6))))) (q (q (q (q (w 0x313a454c007015e 0x22a451287370b92 0x31a2057c007015e 0x197405745c980ba) (w 0x1c26f8cd88e6f 0x10d42ab47378e6e 0x10b42a848a98aa6 0x2fe42a84bc38862)) (q (w 0x17645eb4cd98aae 0x1c9c00b872d0e46 0x1c8e290851f1632 0xec01a8c17079d) (w 0x2f5e43c84991a4e 0x156c39f81891991 0x6246648c5299cf 0x28e20e2c553038a))) (q (q (w 0xe846074cf58c36 0xec60b830e981f 0x21e424c8d270e46 0x1474290851f0ca6) (w 0x28c438b430f8e6e 0xe9c39f860b19ef 0x3286650873e99f3 0x33fe52c860b0019)) (q (w 0x125c177841111b9 0x8140fd8a0b0222 0xe1c32c8ce70c36 0x81639b8b3f1242) (w 0x155c2a882590c35 0xec01a8b8291bb 0x14843918c151832 0x1d25c1c6530a3e)))) (q (q (q (w 0x21e43048bbd14b2 0x11a469284989833 0x2032680c07b00f2 0x34fc67c4d07952e) (w 0x1dc403985571a1b 0xc0c4ec80390076 0x21e439b8bbd18d2 0x343e24d81171872)) (q (w 0x7ec6b1830313ad 0x346459f88889a33 0x126c08b8d0f1a5e 0x34346504d0f8e6e) (w 0x1cdc682803b0ee2 0xf0c67f8ca188d2 0x343c61c88790e6e 0x119c1d382049a1b))) (q (q (w 0x343c234864f10f2 0x81661c8d0d0b9a 0x71430d825516b1 0x343449082050ac6) (w 0x1cdc687865708d2 0x15945eb41c590f2 0x148428e830f0e46 0x21e439b86530a3e)) (q (w 0x2e5c5d6855a840b 0xf8c21689550aca 0xc3e03d84311786 0x104421584270ab5) (w 0xbbc0ff805f08cf 0x2cfc1c3830113c6 0x277a0ffcc390b9a 0x7fc2b188a91286)))))) (q (q (q (q (q (w 0x2484187849d0222 0x8140e28c191a02 0x22220e2c73710f2 0x2e0c39b41ff8512) (w 0x1c8e1d28858861f 0x1cdc6888921182a 0x196c5c3430f861e 0x33641b7803a90b3)) (q (w 0x2cfe24c849b022e 0x2e0e01c803b0aad 0x2e1e5c18469167d 0x2eb643c87370aba) (w 0x3408b8b1d0ccd 0x15745d6888b9116 0x14845274b1d8e6e 0x19ac24c4a4f8a3e))) (q (q (w 0x293c58e8bad9786 0x216443c87370aba 0xa5c43241c5838a 0x95c2ad4b1d88d6) (w 0x24841b78cf504b6 0x268417584a10752 0x2c745c3865b10ca 0x11a41d4892084af)) (q (w 0x171212bcb1d04ae 0x82c33e82f50222 0x186a175c295061a 0xcc446845c584b6) (w 0x95c17585c50aa6 0x21960e2865b0e6e 0x158c1d383310e7d 0x5417585c510ca)))) (q (q (q (w 0x71439b8b1d04ae 0x154a12bc2050cb6 0xbae66c88d1110a 0x2196234846b1705) (w 0x45c08c8bbd19f1 0x1cdc2b182570936 0x11ac0388ca09343 0x95e12b89a108d2)) (q (w 0x2686234846b1241 0xcbc17582571a5d 0x95e0e287370662 0x71412b833119d9) (w 0x4641874205840a 0x8146888a1d0942 0x2f0c2168a3884af 0x1cdc19682570862))) (q (q (w 0x95e102807b038a 0xc3e218842d12a9 0x28e61f78609111d 0x2c76454818313bd) (w 0x125c2334b878e6e 0x60c0c282f5186a 0x173418089df0336 0x7fc51c8b871b02)) (q (w 0x95c00a82951872 0x1d212bc2050e6e 0x95c28f852110f2 0xbaa102c737040a) (w 0x1cdc2ae82578662 0x25fa0e2c205038a 0x2f0c2a884a1074a 0x157443281c50bfe))))) (q (q (q (q (w 0x712175c737040a 0x8142ae82eb163a 0x21e452741c58e6e 0x1cdc1028859038a) (w 0x3c305876a838b 0x81643c8b8307e2 0x1724102833109f5 0x71461c873710ca)) (q (w 0x195c68a823a840b 0x1dc439385d5132a 0x15940ff846908d6 0x33fa102c737040a) (w 0x81412b82eb8786 0xcc417542578e6e 0x1cfa175c737040a 0xe9c175800d0c16))) (q (q (w 0x4400a82570ac6 0x2032102c737040a 0x7fa12bc80f0bb2 0xbae10287371342) (w 0xe9a1e1c06f1a0d 0x119e46e866508f6 0x1dc198861b19cd 0x13ee14a80150022)) (q (w 0xe9c27d8cb10019 0x7fc32784670ac6 0x1cdc10282eb002a 0x170c2cd4205838a) (w 0x21e459f42038406 0x1cdc102855d10ca 0x1cdc102855d1116 0x28e41f78d12840b)))) (q (q (q (w 0x1cdc5e1849885d7 0x21e449044679a22 0x119c2e680a50e46 0x8141758c391a22) (w 0x197450744678e6e 0x13ee39b8467052a 0x30d2227c3e3089d 0x113c4ef81850336)) (q (w 0x13ec3358d810b9a 0xbac61c8467002a 0x71639b81c5040a 0x8140e2855d1759) (w 0x8bc4ef41c58e6e 0x1c9c4c28c2a840b 0x21e458c80170e62 0x714290851f0ca6))) (q (q (w 0x23f20e2cc390e6e 0x1cdc0e2822f8aba 0x94412a8552838b 0x93c125855285d7) (w 0x119e59182f6889f 0x13ee21984370aa1 0x277c1808db105e9 0x195c32787371172)) (q (w 0x7fe0e281ff092a 0x83a24ac11710bd 0xa5c23345c98442 0x329a332c07700e2) (w 0x814290851f1696 0x23f42b18049090a 0x130426e8b9b1172 0x7fc290864d038a)))))))) (q (q (q (q (q (q (q (w 0x34cc51442058e6e 0x148428f81c5145e 0x81639b820503fe 0x81408b81590cc9) (w 0x7fc28f85210a3a 0x316a0e2c737038a 0x139c67b41ff867e 0x30e459e8c5b13f6)) (q (w 0x2f240e287370666 0x182c2d041c5838a 0xcfe63c8768840b 0x2de2242c1c11931) (w 0xce4044466b8c16 0x139c274800e8113 0x1c9e1488a0e8e47 0x21221a1c34318b5))) (q (q (w 0xd423b5c83d0b52 0xcec620477182ca 0x222e19e8bf490b3 0x7ce139819d03e5) (w 0xfa40868a010ce9 0x9ce5de84990936 0x1a4a33ac8e11025 0x7b246ec33b0c1e)) (q (w 0xe841bb49218ace 0xf9c038811a92ff 0x6f45ea411b80b6 0x268657e87dc87cf) (w 0x2db2012c55f0049 0xb243f349fb8ace 0x192c0d0887d04f6 0x28b4289839b0732)))) (q (q (q (w 0x319a507c0bd104a 0x28a63fd87e1113e 0x27d644f89f510d1 0x248613581bf1241) (w 0x28b61bd875300dd 0x28a63fd83991451 0x27d641b89f50fe1 0x21a44fa81a11349)) (q (w 0x283c25988370a26 0x28a2434c0bd116a 0x192c4738a410c6e 0x1dd231bc0bd116a) (w 0x51c43486370a26 0x35f46ba847508e6 0xcec31bc4c1144a 0x26dc19d8ca30f2a))) (q (q (w 0x11cc1e2847490d3 0x32a1e2c64b0a2e 0x1c54603402f805e 0x34391800b144a) (w 0x139e43484e709d2 0x1a4238acc171951 0x21a627387238676 0x1dd2263c4c716b9)) (q (w 0x298c3f3496b92d6 0x144c52049a58ff2 0x2b9c3fa49f5907e 0x6b60d682b4941f) (w 0x1fe2507ca0f0ff9 0x31c3b04a299902 0x2742517c6b90d32 0x144c5144a41835e))))) (q (q (q (q (w 0xd041784a29904a 0x14843b44a4f822e 0x293c6034afd8c9a 0x26a418082890c22) (w 0x192a58ec4e710d2 0x31c5894b2399c2 0x1ac43568003145e 0x2d2e13e8b22967f)) (q (w 0x28943f88b1d1006 0x2a0258ec4e7122a 0x18441808289149e 0x2c7427388691352) (w 0x1f9c59788269353 0x2c744d484b30ff2 0x1a424d4c4e7122a 0x20da527c33309ce))) (q (q (w 0x28a441349f593ea 0x7424fac9f50966 0x27d2514cbfd0306 0x26a64d48a4f144a) (w 0x26a24faccdd107d 0x91c4d4c4e7122a 0x14741a28bf49503 0x72a1a2c9dd0c0e)) (q (w 0x14744454b1d8312 0x21a427389dd0c0e 0x177c520488b9352 0x293c540896a93bb) (w 0x293c3ba89a50966 0x6aa445c88b1502 0x192c44f84bd050a 0x142c09b8ad71b4a)))) (q (q (q (w 0x1e7c41687171052 0x2ef443041ab916a 0x12cc60389d10342 0x2b9455a8d6f0356) (w 0x2c8434b85d50eea 0x139c44583450672 0x2a0452789a910d2 0xc7406382bc8357)) (q (w 0x2ad45178699035e 0x2da20d7c27d12ca 0x139c60942bd95ae 0xfd20d5c9a90356) (w 0x126c24c800b0236 0xc7627489b48237 0xd160d584df0e45 0xfd632589010569))) (q (q (w 0x1892273c7730355 0x1ae220bc4171382 0x34392426184c2 0xaa2274c00f0016) (w 0x139c5b08c4b165e 0x245234bc1ab068a 0x1a5c391c1ab09be 0x1a5c5b084e88d2f)) (q (w 0x140a1a2c3450356 0x6ac26f8cdf0256 0x1a34215843100f2 0x139c0d584df068a) (w 0x16ac5168a368257 0x3c58f43458b4e 0x25c186867a8b4f 0xc5c2c68c9a812f)))))) (q (q (q (q (q (w 0x25c18c864f1422 0x6ac26f80230d22 0x8c36f86908047 0xb82011c1ab09be) (w 0x1a64033810303f2 0xaf425d86b7035e 0x192c28a851715ae 0x1bdc025802b04fa)) (q (w 0x2c0068bf70552 0x175418d8bbd1896 0x1a3434889b716c2 0x139c39180230af6) (w 0x4ac0d584df1336 0x170c3be863e8047 0x1a342fb85a680cf 0x6ac26f8c11063a))) (q (q (w 0x23745b085a6812f 0x6c2081c1ab09be 0x17dc5908beb0666 0x137c4cd88dd0206) (w 0x4ac01180970356 0x4ac0d584df1826 0x20fc4ad88448047 0x13040118a25109a)) (q (w 0x40e2ec8b9c812f 0x1412095c22306d5 0x14ba0d5c42b086e 0x5944f341af8f9e) (w 0x12a441141b1819a 0x88e0aa834683f3 0xb861d5801301ad 0x103c626864712b9)))) (q (q (q (w 0x7ba186c3791246 0xc5e06b81990372 0x1dc170431d806e 0x17a170c1d100f6) (w 0x102c1b5cc6b195a 0x28241e983d102d6 0x23441a844df808a 0x1ec03b826b03e2)) (q (w 0xd4415f81d089cf 0xdda28bc4e703e2 0xa1c68b8cf10c9e 0x32fc09a467b819e) (w 0xefe07583bf0cf6 0xe240098ba301ad 0x9dc38a83bf079e 0x114635805f0a2e))) (q (q (w 0x67407480eb08fa 0x128c41043bf8332 0x25744bb8c1b0cf7 0x9640e8469782fe) (w 0x1a5c13b864103e2 0xdc14680a31222 0xde44918383081e 0x20e234bc199079e)) (q (w 0x2a6c51386b79186 0x1b7e0bf847517e6 0x15b422d86cb0d2d 0xa3406789110dbe) (w 0x3a423e80bd008a 0x1b2c1e74697831e 0x1c8e022856d08b6 0x1dc40f486cb1965))))) (q (q (q (q (w 0x347c32b80d702aa 0x3a402283151222 0x1c960cc8697006e 0x1c941c187230dbd) (w 0x11f405e8697006e 0x190234bc199031e 0x149c0d88a010266 0x1a5c22d8373006e)) (q (w 0x60c28b8c6b0626 0x9dc2b68bfb17fa 0x4ce07580e9008a 0x32bc488818f0dbd) (w 0x1b2c1df43738caa 0x35c0aa877103d2 0x31ac4888d1f051a 0xdcc0c786970dbe))) (q (q (w 0x2f423e80e90266 0x5fc2598bf286e7 0x4cc1b9829f062a 0x4ce074847d017a) (w 0x306c4168b811041 0x8c23e80bd06e7 0x10e21dfc3150266 0x292430683e5183a)) (q (w 0x1a5e60d8cd28a4f 0x4d402f844d0a4e 0xa3448882a30c9a 0xce406b8005197e) (w 0xd541358333067a 0x63c498802306b6 0x149e456829f033a 0x149a33dc67b1059)))) (q (q (q (w 0x11f407480eb077e 0x127c1b941338266 0x2844888923017a 0xe0c01b828d0146) (w 0x159c0228c2d08fa 0xf3a050c0e90266 0x155a1dfc3a3089a 0xd441d0852783c6)) (q (w 0x3340aa807118f6 0x3ac14f84e7000a 0x4cc2b38045185a 0x11a41b9472381d2) (w 0x1c463d83a11966 0x7c2392c0bd019a 0xefa3b9c1bf04d6 0x4cc2b380450142))) (q (q (w 0x193432a8cf08143 0x219c14f81e30aae 0x141d180a118d6 0x159c3b980e901d6) (w 0x31aa050c0450266 0x1e439183150e4a 0x4cc2b38c2d0142 0x17a050c04508fa)) (q (w 0x102c074cc6b0bce 0xe8405c83d307a2 0x5540b280711412 0x11461680a1019a) (w 0x236406b40cd8ace 0xf4c05a842b1456 0x33400283a309be 0x28402285670ee6))))))) (q (q (q (q (q (q (w 0x17c1388516819b 0x3ae1c2838318d6 0x1406b826b1989 0xe1407583d1073e) (w 0x2d405c80e7062e 0x4ce06680a1008a 0x7c40cc81bd05c1 0x334022826b17fa)) (q (w 0x1b7a0dec0a109be 0x7c413b834d0d26 0x24441b481d1031e 0xc74008828d019e) (w 0x1452d839f086a 0x282426f8171037a 0x28405e80450266 0x306c33d4133819a))) (q (q (w 0x10346b5867d037b 0xa6c1b7805f08b2 0xda41e8819d053a 0x1e4593838501d6) (w 0x2e406680d1008a 0x28409981651412 0x3ac00a8c0481d7 0x284022813300f2)) (q (w 0x197c15040eb819a 0x6641458133862a 0xc5e22c84fe85c3 0x6f218ec37908dd) (w 0xc741e68c171ad6 0x55c2b682e1062e 0x6f21b4c15501d2 0x10342028d6b1132)))) (q (q (q (w 0xe141c183cd08b2 0x55407480ab06d2 0x35ac51281bc86d3 0xeac1b7815709fe) (w 0x282405c83690772 0x284022807902ca 0xca1b4c0eb019a 0x24441b943ab8046)) (q (w 0x35c0b880e7051a 0x2f40228369174e 0x3ac2b783ab0142 0x5c41b94369819a) (w 0x28405e8a091a3e 0x334075856f0756 0xeac0de437386d2 0x3ac215c56f0773))) (q (q (w 0xe7c50d40cd819a 0x17c1a883831916 0x25241c2819d03d2 0xb8618a865f05c2) (w 0xf3421ac38d08ed 0xf3602280a1017a 0x1164002833501d1 0xc741e640e988a6)) (q (w 0x39c17080cd01d2 0x3441b980ab0172 0x3ac050804506d2 0x33605c8ad08143) (w 0x3a6275802309d9 0x3ae0cc81b70019 0x594022890901d1 0x10aa0dbc0a1143e))))) (q (q (q (q (w 0x24240db8a5b0ace 0x6de51280a1008a 0x28402289090379 0x9c45fe42e1944a) (w 0x113402f8369833a 0x1142b383a307a6 0x32cc02f4373819a 0x674688839f1456)) (q (w 0x7c45fe81830072 0x1c1d580b5019a 0x284022890901ee 0xc741ea439f86e6) (w 0xe7c138805f089a 0x242417080070756 0x28407b80ab019a 0x6f2170c373008a))) (q (q (w 0xec1b8836f0932 0x6dc170816501d6 0x3dc05a8909144a 0x6de0508a1f008a) (w 0x119420581f300bd 0x300a18ecb2707a2 0x1142b38773001e 0xb840508a1f02ca)) (q (w 0xeac18e4373836e 0x6dc1b981bd000e 0x24240668a2505c2 0xe2066c0a1008a) (w 0x116c5fd83cf0706 0x12620dbc04504ee 0x6dc01387151a0a 0x120402280230756)))) (q (q (q (w 0xdac0de847d01d2 0x3ac066847d01de 0x6dc02f42e1808a 0x6f20dbc04503e6) (w 0xdce066831d88fa 0x9ac273829b17f9 0x9c050804501e6 0xdcc01183ab036e)) (q (w 0x3ac066848105c2 0x21e40b94027808a 0xf3a075c1bd0e2a 0x3ac22d8641081e) (w 0xee407481f117f2 0x2d4005836b04d6 0x11f42408045004e 0x28a40f84027819a))) (q (q (w 0x2f9c31540eb808a 0xf3c6be84b30876 0x5fc3ba846f06f2 0x97c13b81bd0046) (w 0xcdc3b842e18772 0xb845fe80eb0536 0x33423e84810772 0x1140b280f300ee)) (q (w 0x5ac4f343738142 0xc321cfc0a10172 0xa1c1a582a30c9a 0xf3c45788bb0306) (w 0x11340f880eb17fa 0x279c1dc82e100ba 0x1204050804506d6 0x9c03d80cd08fa)))))) (q (q (q (q (q (w 0xd6a013c39f06e6 0xee41708bfd0536 0x3bc23e8481008a 0x335a013c0cd004e) (w 0x8c0bf84730966 0x237c3ba40eb837a 0x3ac13b8bfb0342 0x33423e8027071a)) (q (w 0x3ae13b8bfa804f 0x2ff2077c0230379 0x2844f3829f069e 0xb863bc87308537) (w 0xc36066847d1835 0xc3401184b302fd 0x14ca186c0cd08fa 0xc3441b850b08da))) (q (q (w 0x11f41dc829b031e 0x9c05580cd0902 0x224c2ea8ba4861b 0x116c3ba837393a2) (w 0xc3413b8bfb0342 0xdac1dc829b031e 0xe7c23e80270156 0x9e51280cd0902)) (q (w 0xc3632a865706ed 0xda6013856706d1 0x11a40668a250639 0x11f438a851f12fe) (w 0x33402280270ace 0x17544a58c90863b 0x1c41708c530046 0xefc18e82e18e5a)))) (q (q (q (w 0x30b43b980cd08fa 0x17c01380450ace 0xc76512839f06d2 0x159c1c1807505c1) (w 0xc741d082e08773 0x33423e83b9077e 0x1142b38c2d0ee6 0xe7c1b4805f004e)) (q (w 0x193445442e1944a 0xc761a781e30546 0x154424c86090d2d 0xa8c326864f09f6) (w 0xe8c38a828d144a 0xa6c0c780cd08fa 0xb8405a81b10016 0x11401385670ee6))) (q (q (w 0xf366818cd28773 0xa6c0c78a250c12 0xb8405a81b10016 0x11401385670ee6) (w 0xf321e7c3b905f2 0xc0454e83cf0b3a 0xc740f883b905f2 0xefc38a818f081e)) (q (w 0x2c4f3829b0746 0xb8414680b50362 0x1142b3877308fa 0xda402f80a1004e) (w 0x3360668a25073e 0xefc2ff840f0c81 0xe844a141b188b6 0x59407980b5036e))))) (q (q (q (q (w 0x32d45fe81b11522 0xda402f80cd04ee 0x9c2b38773185a 0x9e02280a1073e) (w 0x11cc06580010739 0x11635186fd08ea 0x11ba050c15701d1 0x2f345c040cb90fe)) (q (w 0x14742b28484819b 0x6de251882c8363 0x204a14dc44f1235 0xc7623782e186fe) (w 0x16a440d43698952 0x290c426439f9042 0x297c69d82ba8773 0xf3e52b87f0879b))) (q (q (w 0x29c21e8ccfb0fe1 0x11a42358b830376 0x26c19f43d58ca6 0x102e0c1809b8ed2) (w 0x8c3d7442b915e 0x61c5d8444d8f36 0x1f241438c6e889f 0x116e16682d10fe6)) (q (w 0x299445781c70135 0x2a22232c2870cba 0x21f42a285430bbe 0x2dbc5fb4481818e) (w 0x137e54889810d06 0x2382273c56b1155 0x15a46248bf70352 0x3184154822f11fa)))) (q (q (q (w 0x2c01a84e70ece 0x139e548800f001a 0x324426289850d05 0x5c25187050046) (w 0x34005800f09ce 0x13b6267897489d7 0x5c5fb87370f3a 0x34007800b09ce)) (q (w 0xcfc13d892e89cf 0x2a444e6856509d2 0x34007800b0076 0x150e2548c068a2f) (w 0xaa428b8b5f17ed 0x1c740028a910e96 0x1c5c23d8c4908fe 0x145e47e866309d6))) (q (q (w 0x3141658a730e1d 0x299c19f82a90512 0x324427385650ece 0x1c7447e86630a2e) (w 0x3c005800508fe 0x232c2758717001a 0xd454881f089cf 0x13ae007800d0016)) (q (w 0xc6c28bcd290e8d 0x2ad434284d90902 0xac2ed8975130e 0x2aa41cb86f70096) (w 0x179c45585a68bcf 0x2c01a8a910066 0x139c33f800f001a 0x1e72019cc4917ee))))))))) (q (q (q (q (q (q (q (q (w 0x31245fb80330f5a 0x137c2b085a68067 0x3c005803b12b6 0x2c6439f44df801a) (w 0xec34184df0baa 0x137e005800d001e 0x2f14339892d152d 0x12c015801712ae)) (q (w 0x3c006800b0dee 0x15562b085548b4f 0x19cc09484bb0b4d 0x234c3a345a792ae) (w 0x3c006800b0b4e 0x9dc27545a7800a 0x136426b85a70ac2 0xcc5128c0709be))) (q (q (w 0x15b40f840339892 0x7c601a8d8704ee 0xffc0218ae910c5 0x5c4ab86250c4e) (w 0x1bdc0158a910aaa 0x3c006800b0076 0x191c207838889bf 0x186c13b845f0eca)) (q (w 0x1a0c26c84d709be 0x7c42b385590baa 0xec01a8a910cde 0x13c4006800f0016) (w 0xce01983ad0cfe 0xd613b856d13a5 0x2c0198a250e61 0x150a019c00f001a)))) (q (q (q (w 0x7c6011879d144a 0xe5c4c384d10901 0x32421c4c4cd1252 0xce019848183e2) (w 0xcc38b8a251461 0xb265c982c88067 0x47402c830b13c1 0x34005828908ce)) (q (w 0xb343a587468617 0x1a6400d83fc899b 0x262406280c71652 0x50428a85450346) (w 0x150432482b9056a 0x133200dc1a9059a 0x3c0068a910016 0x1d9c2738ab1000a))) (q (q (w 0xcb416441a38066 0x1454882c98e8e 0xff6007800d0016 0x12c01586810036) (w 0x1d9c0f88c910dee 0x2c2738ab10066 0xf12266c00d001e 0x1bdc0258475055e)) (q (w 0x17bc006800f0016 0x7c464884cd0d06 0x2c0028a910592 0x2ca2002c00d001e) (w 0xa0413f82b10286 0x6a424782bb0c92 0x1a1c2f783fd059a 0x1bdc02580050d0a))))) (q (q (q (q (w 0xcc3b381f11922 0x3c00584e71562 0x6a45f84005801a 0x70c3a34143859a) (w 0x2c002870f0286 0x139c558800f001a 0x7c464880330ece 0x194c28e811a800b)) (q (w 0x145fb800f001a 0x130426787050e7e 0xec34286870baa 0x2c006800517ee) (w 0xc8428b411b801e 0x2c387811b0636 0x2d8a08dc00f001a 0x250410981290702))) (q (q (w 0x2c6428e82ef041e 0x1bdc0258bf50a12 0x2894603800517ee 0x46c180828905aa) (w 0x2c006800f0636 0x194c615830a8287 0x64c5b141c389d2 0x1bc286837d0252)) (q (w 0x2d0c2af8c491282 0x12c274861b0386 0xcc3b3803b0dee 0x34a416a800517ee) (w 0x1754005800d001e 0x4a41ff8b628077 0x12c4ab86730c4a 0x5c56782d50dee)))) (q (q (q (w 0x1a0c260803b0bea 0x2c33f811b0636 0x145fb800d001e 0x50c2ea80330ece) (w 0xbfa00bca25180e 0x250403781290326 0x1bdc01587590dde 0x46c16a80330ece)) (q (w 0x1364006800f0016 0x301c00b86870d0a 0x2c645fa400f944a 0x5c34285d5001e) (w 0x12040028bf70016 0x3e57387ea8017 0x5e53883710aad 0xae1518db10e5d))) (q (q (w 0x1a1a019c37f0f71 0x11ba01dc683048a 0x3132025c69d06ba 0xdb400a805d081e) (w 0x50e11082788237 0x291a0e1c51d1619 0x319422341f18746 0x266c5ef842f17ca)) (q (w 0x1222110c51d0bfe 0xac6281850108be 0xb2630085ff0015 0x704185c5610385) (w 0xdb607f83f286bb 0xff65cb833106ad 0x14741f9886506d9 0x1dc1fe820c86db)))))) (q (q (q (q (q (w 0x120628e8b7e87e7 0x154c0b181bb07e5 0x2c2e186af0a3a 0x115c31f8a010902) (w 0x58e2b085f50c8a 0x14742d0836d1509 0xc2c0dd85c30bea 0x115c240800b02c6)) (q (w 0x17d431f86af0c8a 0x117431e41638ac2 0x9dc0b1430b8b82 0x1904202859882c7) (w 0xdb62fa851d0b82 0x118401389370f91 0x19042a8838d084e 0xd743f985f50a3a))) (q (q (w 0x158413b836d02c6 0x58c2df888287e7 0x5441a8416387e6 0x1d4039800a87e7) (w 0x322c63f407180e2 0x158413b81ec80e7 0x206c5e8881c80eb 0x12063138846884f)) (q (w 0x120624086271b2d 0x123e3f682cf0f85 0x11a6235846900e1 0x11ae3e482cf0fe5) (w 0x7aa266c8d10dc1 0x2132268c35101da 0x1a0c0fc44df8d06 0x1a140fc44df89be)))) (q (q (q (w 0x2084267884c89d3 0x175430384df09d2 0xa246bd8c450b42 0x204a275c31b0a3a) (w 0xcc40054517952e 0x94e62282530a83 0x2214674860709d1 0x145c12985a10baa)) (q (w 0xa8c3278377074a 0x9c28e807109d6 0xc6c14f818f1262 0x54464944eb86a2) (w 0x8140054543851a 0x156a2a2c51d04a6 0x10d42aac55103ca 0x168462b80a9017a))) (q (q (w 0x193c2a185450c12 0xd44275828d0546 0x10d614f89310a3a 0x79c2ab86cb01e5) (w 0x168c21a81e903c6 0xf2c01389b30a3a 0x333c1b58409053e 0x15146af41e7944a)) (q (w 0x6f221ac9310016 0xe9421980711a72 0xf2c498843500f6 0x2894667836b0812) (w 0x10d60f3816502e2 0x1554304860b0015 0xa7c0f38165086a 0x7a429341e78a3a))))) (q (q (q (q (w 0xc6c274851683d3 0x1c444e81e906a2 0x63c0cc829d0532 0x59405a80270a3a) (w 0x1c40dd818c83d3 0x10d6150864f06ee 0x194432b830d1a79 0x2d428e81e9086a)) (q (w 0x181c305858f0016 0x26cc2d185d50b1a 0x7a60f38027144a 0xc7423784a91379) (w 0x6ec01c8763086b 0x26cc28e81e90ab6 0x2d40558027144a 0x193c15041e983ce))) (q (q (w 0xe41f68377061a 0x18242aa855b0376 0x9c4d9851d03d2 0x10d201cc1e7016a) (w 0x289401381e9958a 0xdbc1b881e70156 0xe41d281bf0016 0x9ac0f4800a861b)) (q (w 0x16843ae825309a2 0x2894013851d061a 0xdc400a81e70156 0x7a601c83a506de) (w 0x137c26084ff14c1 0x9c42e9840d158a 0x7bc0f6816501e2 0x182c2a4854f0016)))) (q (q (q (w 0x28940f485d50c0e 0xe941b7837103ce 0xa6443840f18072 0x79c1b880f1053a) (w 0x259c21a40398072 0xa842c9820b0c9e 0x6ec1458199031a 0x2ac05a803900e2)) (q (w 0x2894013851d03ce 0x3c601384348073 0x41c122843f10a9 0xb8c313862d020a) (w 0x26ac10a821905ba 0x258c324850f0a22 0xb84401869b152e 0x1e1442288131042))) (q (q (w 0x3c400e86730f56 0xfdc17c802703a6 0x19ca00ec30118d6 0x3f444040f18b46) (w 0xa9410a864f05c6 0x1924288818f1356 0x200c34d8a97024e 0x2ac07887ab1026)) (q (w 0xc72078c5a303a6 0x22d42d180f10ce6 0x333c2d1801d1af6 0x8cc17c8027144a) (w 0x31ac20483f70602 0x365c423401d8072 0x193c32b8b5a81e3 0x63627d8cd8820f))))))) (q (q (q (q (q (q (w 0x120f3c231033d 0x1a12002c33d0676 0x2c5a0f4c5ef0646 0x16ec62f41ef8416) (w 0x8666d68673179e 0x8ce5de887900e1 0x203c4098b1b1015 0x21042d281ae84a7)) (q (w 0x10c42cf41af908e 0xa2417a426b8b36 0x142c28881b28533 0x3fe07f8ac48367) (w 0xa762fc85fb0015 0x32d403983a30081 0x321c63d8559019e 0x234c63f815517fe))) (q (q (w 0x2a067c1c10ac2 0x1c2171c43302ae 0x13940054297852e 0xd6c1268278861b) (w 0xdbe098831d86aa 0x1a421b8c43701d1 0x138c18644098c6e 0x2de05b8070861b)) (q (w 0xa36145828d00e1 0xb7a206c15901d1 0x11f428341018202 0x232444c443182e2) (w 0x138c127800a8867 0x10d648a8b610d1e 0x32da21fc30d1229 0x16a43eb44d184de)))) (q (q (q (w 0x9bc19d835889bf 0x13a631d843e89c7 0xfe2275c0770f41 0x1b8c380806909aa) (w 0xda0fbc41b03ee 0xc34348403781a6 0x2a6054807081a7 0x2a27dc29d0c85)) (q (w 0x1a4446a88590682 0x201459787f28683 0x151c60645179082 0xa1c393833f0cb2) (w 0x149e5e98736867f 0x20ba2a1c2c90ab1 0xd422a2c825153e 0xccc1aa45478626))) (q (q (w 0x12421f8ba68a93 0x158c2b2879516c2 0x153e23f866d02e2 0x20722abc0bd1719) (w 0x93411445658046 0x1dfc4c18dc48453 0x1594513458f8f4e 0x243a2b2c4f10986)) (q (w 0xa5a2d3c00b0c12 0x81c1024297852a 0x43c038400d801a 0x169e33585a6821f) (w 0x179e4268be70d09 0x8a61ad822906a9 0xc322fcccc10fe1 0x181e348868f0c1e))))) (q (q (q (q (w 0x11d449480c50f71 0x139a307c98d15be 0x1a34348860d067a 0x304421f44e7936e) (w 0x35e00880d6887f 0x47206ac01101a9 0x4c08e40118022 0x23e04780708027)) (q (w 0x1c2051c0a300e1 0x274038411d8526 0x27e04f8070813b 0x1c2053c0a700e1) (w 0x2d403841198232 0x1c60898070816b 0x213c089c2910239 0x2be01180ae823b))) (q (q (w 0x21ca149c0710cc9 0x8c6c4463784fa 0x113e011844e8c77 0x111641684451089) (w 0xe122bac5d70ae9 0x200a331c51f0a42 0x19b66b686658cbe 0x259a0aec13902b9)) (q (w 0x12407d850708c6 0x2244556817109ba 0x118e39b864f08fe 0x312a33dcdad1b19) (w 0xda34bc1c7006e 0x1a5c3fd46cb838e 0x1ff45e783ef07e2 0x193c24c82371856)))) (q (q (q (w 0xb0c01d84c11006 0x133c3fb86510582 0xc6c3f0803b048a 0x1a5e0a08bc0848b) (w 0x1e5c3b682450de5 0x1f82122c8c10d2e 0x291c50b4697915e 0x10b43fe85d90ffe)) (q (w 0x175432683ef084a 0x12646258023100a 0xcdc32e866d0c9e 0x109634b87e1066a) (w 0x1b4c35c89071625 0x37c1bd815f0d9e 0x14d234bc2cf08de 0x1a5c056846d0d3e))) (q (q (w 0x13142dd8673043a 0x21ac23a84d709b2 0x1e5c3b684bd0976 0x34ec40087b70e7a) (w 0xc9c45083cc8a6b 0x136426b853510a6 0x34ec3cb876d08ea 0x200c40087b7059e)) (q (w 0x14d619c8352879b 0x14d445e814918f9 0x14d613b833911ce 0x1a5e2da8193152d) (w 0xc3446a8b310d21 0x2d8462543438686 0x1402369c30d11aa 0x5c41ac46df82e2)))))) (q (q (q (q (q (w 0x192429d82b88def 0x1c0625488028a77 0x12a4382ca251005 0x1fe2387c7370fee) (w 0x10a427747158946 0x141c334846302ae 0x22440b8854f01f2 0x2b4237446388fe)) (q (w 0x41c0c7853689df 0x1a7c06087328a9f 0x9ec44440c18c96 0xb2c27780c10a3a) (w 0x153c19f87e1018a 0x8c40288bf141e 0x1db42548c210fee 0x1ffc32e873d0f2e))) (q (q (w 0x360c3db822f11fa 0x1c3c1bf8bd30f9a 0x30638287f50ff2 0x1fe406085631265) (w 0x28946b740c18e1e 0x30606084f1067f 0xb0444d815501a9 0x1c3e14381c70a9f)) (q (w 0x1212206c42f0819 0x1092242c6510c9a 0x2ffc15f868509ba 0x1944326831b1916) (w 0x8c40287e10cda 0x2f40848728884b 0x12a43fb8425115e 0x197c40187e10c9e)))) (q (q (q (w 0x1c76336847d0e2f 0x10942ea8d85121d 0x12f45b187f7159e 0x308425d86730952) (w 0x193439e87970ffe 0x1f8424287cd0ca2 0xa6c164890e884b 0x1c5a14dc64d08be)) (q (w 0x1f843288425137e 0x1a1c2608504884b 0x117c14d824502d2 0x1c741a18805084a) (w 0x19943f0866d0cde 0xd0e3ca86d28537 0x8c3fb84a50cc9 0xf321a1c3430ff2))) (q (q (w 0x197c22f80c10862 0x19b41a188050536 0x2d8c3868856879b 0x4a425d88c10d46) (w 0x200c6108bc50ce6 0x271c39e87970eda 0x197c212c7ff100a 0xd0c14d83ad079a)) (q (w 0x97214dc66d09e2 0x224c339821d097a 0x175413b88ec8687 0xd0c2d1863d0c8e) (w 0x200c51d845f1b5a 0xa6c3fd850b0cbe 0x19960b888bc879b 0x1b4e3fb865f0e01))))) (q (q (q (q (w 0x264431e47018046 0xd0c1e685a3048a 0x36b43368a3b08be 0x197c4018701100a) (w 0x1b4a122c29b0ff6 0x30412285390756 0x322c2608acc8537 0x1ff421d8c850dea)) (q (w 0x87410d806f0c5a 0x1cf43cb8d9316c6 0x35bc2b386510c9e 0x1ffc25d80c11002) (w 0x1fec2af8c210ce6 0x197c40182450536 0xb041d18c8a8687 0x2b3c0d085d50ab6))) (q (q (w 0x1cf43cb8b6317d2 0x159c3e686510c9a 0x157c61086730ffe 0x200c122829b0ff6) (w 0x12ec1a183cd8cbe 0xf321a1c65f1006 0x1f841a187b705a2 0x12a425e87f7084a)) (q (w 0x35bc25d84f10e02 0x1f341d6865f1006 0xa6c3fd855f0ace 0x9160608801048a) (w 0xe5214dc561173d 0x12f440143438bda 0x87412e43958cbe 0x1fd41ca8671152e)))) (q (q (q (w 0x5540cb43cd848a 0x5c4047835501e6 0x109605587b70166 0x14cc325817b0329) (w 0x10940568a8d1682 0x2e2420a803d18d6 0x1b1c36b870d19a2 0x1ac43568053070e)) (q (w 0x30842dd87fd030e 0x19cc4a085a30b62 0x1cf43cb876d079a 0x1fd425d837f072a) (w 0x20142598d6f048a 0x200c25487f70046 0x9143fa837f08de 0x2ffc16041958cbe))) (q (q (w 0x8665878218848b 0xe1e6b8814f0025 0x217c1c3814f0021 0x53e5d0832d1176) (w 0x18f21c3c5fd17b9 0xf3a1cac55f08aa 0x200c41f8339165e 0x17f43478cf3070e)) (q (w 0xc3434943cd99e6 0x5bc13a805e882b 0x1096635835506a6 0xb2c2f6c5a90f81) (w 0xb2c3e3466d89be 0x20da336c66d0fba 0x15a4409822f130e 0x22bc05e8cf311fa)))))))) (q (q (q (q (q (q (w 0x1f743e382d10ed6 0x2dd2369c66d079e 0x174665819b0136 0x226a0cdc22f050e) (w 0x2fb40cf87b101aa 0x1b4c19b80d58336 0xb443b5865d045e 0xf3c67987dd0f8e)) (q (w 0x29ac06a419b8cda 0x261c40640d5866e 0x22bc05e85a91062 0x199c535856901aa) (w 0xb443b5865d19e6 0xf3c0cd85ed09be 0x360c0de40d58cda 0x197411780af0337))) (q (q (w 0x19d40ea8aa2815f 0x1f740cfc8371026 0x15a646b882c83ab 0x63c333caef053d) (w 0x19d63d8829e8cdb 0xd24170866d1129 0x322c2b484570c86 0xa1c4df82c90636)) (q (w 0x2e341cf43499026 0x33cc21283e10316 0x62c54d882c8317 0x2f40e38d95074a) (w 0x361445782c10016 0xb2467085a30692 0x33cc0ea8287137e 0xf34426418b81aa)))) (q (q (q (w 0x2820c5c1d50316 0x1a4c2718d4f09f2 0x1a3a0eacbf9180e 0xb040ea83498c06) (w 0x168c19c88e7137e 0x75667980d5050e 0x168c1ca8947106d 0x1a0a1e6ccf3107e)) (q (w 0x10dc489856999ae 0x133c344466d8baa 0xeac0d0839f0582 0xe5431e83cd1a12) (w 0x2bc14385a30cda 0x35467984550772 0x3672057c18b03aa 0x5c42b4418b850e))) (q (q (w 0x301c6c284d11a12 0x2bc645818b01a2 0x35414381d50772 0x8bc0cf40af99e6) (w 0xf3c166876b1556 0x1f7406a8cf3015e 0x67e2d4880c815f 0x1cdc0eac4a9073d)) (q (w 0x2bc1e6ccf3045e 0x22e26c808a8ad3 0x16ec3d2867b1061 0x2304045866d8b52) (w 0x22d425e866c8da7 0xee4460808b15ca 0x9d433a4701815e 0x39e1aa835301ce))))) (q (q (q (q (w 0x5c434783711229 0x16a441346758672 0x13441a481a28e2f 0x33cc38083390cea) (w 0xb341e78287137e 0x2bc26f85690ed6 0x216c23741a381aa 0x120c07d80ab0966)) (q (w 0x1c5a1a4cd1d0092 0x235c260834902e2 0xce41dc831b0d0e 0x26fc1648c8b072a) (w 0x1dac16683cf050e 0x35405784df0ad2 0xd262d18cf30346 0x168c5c68959073d))) (q (q (w 0x19d445b83b88ceb 0x39c635845107c2 0x36541d2878b017a 0xb2445782c1038e) (w 0x68c4df8d850016 0x3541a48cf3050e 0x15a43b582cd079e 0x17a057c0af09be)) (q (w 0x104453d80d5844a 0x68e262871681cf 0x137453d83e301a9 0x1aea06ac4571a8e) (w 0x1c6a1a4c5a90b76 0x27242d485bb0ea2 0x28d431083490282 0xf86341803b0d0e)))) (q (q (q (w 0x10f436a80dd02b9 0x1d4423c85bb0d42 0xf842f488cf0726 0x100c0a386830972) (w 0x1d206ec7170346 0x9bc31f41478332 0xf86164800b02bb 0xf82208c33d1905)) (q (w 0x1cda21ec2c91716 0x16a44184451845e 0x18fc509861e88f3 0x101424484fe8ad3) (w 0x363c1ba80d10292 0xa3c08b84671396 0x27ec1dd86408293 0x2c164824d04da))) (q (q (w 0x157c4e78c6d02aa 0x28d40e08c55023a 0xe54005424d8b46 0x168c16485590392) (w 0x1092147ca350abe 0x1a0a1bac7650706 0x17f41dc83750346 0xdc023878b0baa)) (q (w 0x254c14780d102aa 0x19bc1268a350abe 0xf8436582c0849b 0x157c2d18c8b0226) (w 0x9341d083a3146a 0x67c0898d9d049b 0x9345d486848227 0x1e2c2fe83b90baa)))))) (q (q (q (q (q (w 0x19bc51a83a10abe 0xe52089c19f0226 0x67c089824d8bfe 0x6d2089ca350b46) (w 0x99c4d785ed007e 0x28d431084df015e 0xc6c33781370556 0x1af436d8c7f0646)) (q (w 0x135c0a487fd0646 0x1c5c18d839f0982 0x252c3428b570d06 0x16a42dd877b0f4a) (w 0x175408983ad0a72 0xb2409b86010bfe 0x19bc51a85fd0772 0xd220a4ca35045e))) (q (q (w 0x7042ac41b58076 0x52449a42678ac2 0x2c55380d4851f 0xa1c51a85a3137e) (w 0x17b401f89a286eb 0x1c2c0af8b8906ea 0x1d442dd886b0da2 0x18c2dc8a350c42)) (q (w 0xe7c06e84f1046e 0x16a4337803b099e 0x99c28f89c286eb 0x1f62b0807d04ee) (w 0xa3c1dc84bd06e9 0x52403e80af09be 0x168c51a8113075a 0x2eac5c6407d8cde)))) (q (q (q (w 0x12f41a441138636 0xee403e85b91182 0xee4045866f051e 0x37203ec66f051e) (w 0x355422e8a35084a 0x157c0cf85a301ba 0x1dec62c40dd946a 0xa3e25287168293)) (q (w 0x13e422e8c6b06ad 0x320c6a7839f051e 0x9bc33785a30046 0x3741dc4375946a) (w 0x52206ec66f06ea 0x132c1a4804d0b52 0x1a1c2dc8a350c42 0x15fc0a44375918e))) (q (q (w 0x1cec1a4804d05fa 0xee44638b3704fa 0x37418d832f0676 0x14e42dc8621046e) (w 0x1584057807d079e 0xb7a06ec66f146a 0xe7c082827d0ce2 0xf3c09b83470046)) (q (w 0x41659b831b0cde 0x104c35d82fd0201 0x8c19e839f0016 0x16ec18d85b90cde) (w 0x40462c83b88203 0x1e940828a5f034a 0x2cdc13e85a90ef6 0x1f41e785390c42))))) (q (q (q (w 0x137c33780af01ba 0x40618d8a350ac2 0x63c29683010ccd 0x271c1e7410583b6) (w 0x5221cac66f00fa 0x14e431087a5020a 0xe1c1dc831b072a 0x137c33780af0202)) (q (w 0x39a080ca350ac2 0x35622b80d5085a 0xe7a073c5a90201 0xe563378101899e) (w 0xca41ddc4af0691 0xee41ca803b0d0e 0x1f41e785b9082a 0x19bc1cf80e701ba))) (q (q (w 0xe5651a85ff0826 0x6d62dc89f10369 0x19bc1f0c4a5073d 0x2cda1cac3950e2e) (w 0x4165a6827d020a 0x320c1dc84d30776 0x1f41e785b90982 0x28d42b084df015e)) (w 0x4dc337839f01ce 0xeee06e83950016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(1,0x31a042011004800c004),(2,0x7f833817e067),(3,0x7c83981c00db),(4,69825095778335),(5,13825851550),(6,0x3ac1ce0e2067032814609e),(7,0xea05b01c4092036),(8,0xda051827813809b),(9,0xda061827813809b),(11,0x1d00e7071034c1900a6),(12,56629748113433),(13,0x3c81b80ce037014804000c004),(14,0x1e00ed075839c152099),(17,2089179),(18,0xf807883a41b60c9),(19,13490266265),(20,6510305350),(21,0x3d01780bb05902a014a098),(22,0x8400a0030009),(23,0x2700d805c01e00c005c024010),(24,6913015815),(25,0x64026008a018),(26,0xf107703841920a9),(27,0xc205b828813e097),(28,0x3c01da0eb07382f0152099),(29,8523595823),(32,13423018121),(33,0x2a00600288138098048),(34,0xcc05e027012006c02e00f0060020006),(35,11275534473),(36,13423149193),(37,0x62408e02200a004800c004),(41,0x33204c0160070020004),(42,56631359135817),(43,0x3e41e80e106f833816e09e),(47,13691617436),(51,0x1e20ee07583a01c40ad),(52,0x32a04e0170078020006),(53,0xf407683301640a4),(54,0x7002881380980480160070020004),(55,8389484580),(56,0xc205d828813e09b),(57,0x73833816e0a9),(58,0xf107382a414c0a4),(62,0xea07382dc0fa06d),(67,0x7a02a013a099),(68,0x1fe0e605b82b8150096),(69,1040415),(70,0xba051827813809b),(71,13020446739),(74,0x11a02d0070036017),(75,0xf0075037c1b607c),(77,0x1e80b20540288130097),(78,0x610288136095),(79,0x698308144095),(80,0x70037c19c097),(81,0x698308144097),(82,0x7603a41b60c5),(83,0x69830814409b),(84,0x3481840b2051026812c094),(87,0xfc07502a00da039),(89,0x11400e006002a012),(90,0x610288132095),(91,0x61028813a095),(93,10403119253),(96,16711630906),(97,8523079705),(101,0x7a02dc088025),(102,0x7f82dc0c205b),(103,0xf107382dc1640a9),(105,0x7f838417c0ae),(106,0x7883b81d80e106f036c19e0c4),(107,0x5b028c13c097),(110,0x1d40e907382bc0fa06d),(111,0x3801b8080032014),(112,0xf2049014806402c014),(115,0x1d40e907382fc0fa06d),(116,0x70037c19c09e),(117,0xf106482a414c099),(119,17114824928),(120,0x1fc0f005d02d80e006e),(127,0x1d60e106d834815809f),(128,0x1f80ea06d01fc0da05f),(129,69826572542026),(130,0x7501fc0fa06d01c00dc05e029),(131,14161313944),(132,10403119255),(135,0xdb061028813a09b),(137,0x5b81fc0b603f),(138,0xe006401fc0be048),(140,0xdb06102ec14409b),(141,0x1d60cd06503141860ba),(142,0xe706482dc1660a9),(149,0x1d80eb06d830c1740a5),(153,16980000932),(156,8523096095),(157,0x5f01c007c032008),(158,0x7003441960c8),(161,0xf005882b81560a8),(163,0xf107382a414c0a3),(164,0xea03f81c00d406601f00b803c010),(166,0xa801c00c004c0248110052019),(167,14631264439),(174,0xf107703b01d00af),(175,0x120030008403c01c),(177,0x1fc0f1075839c15207e),(179,0xe106f032413e099),(182,0xc401c00c004c0248110050018),(185,0x1bc0db066832817409e),(187,0x1dc0eb071036c19e0ad),(190,0x6d834c16e098),(191,0x1fc0fc07803981c0060),(195,0x7603ac1b60c3),(197,13825925270),(198,0x1d00e7071037c18c09e),(202,16443195450),(203,0x1e20ec075836c14609e),(205,0x7e03e41b4099),(207,0xea06401f40da048),(209,0x1d40e003f81f40da05f),(211,69825900961833),(213,0xef070836019e0a0),(214,0x92019c07c03801b80c8058025),(215,0x1fc0f007503200fc062),(216,0x1f20eb07382dc1640a9),(217,0x12603180b8050027),(218,0xea03f81f40da06102f013806e01c),(219,0x7e03800f805b),(222,16913268954),(225,0xf107583a01ce0a6),(226,16711901371),(229,0xb605702a014e0a2),(230,0xe605702a014e0a2),(231,0x3781b60ce065030c1760ae),(232,0xe605b02b814e0a2),(234,0xfc07503680fa06d),(236,0xd80500248110062029),(237,0x7f01c00bc052024),(238,0xf20490148098048019),(240,30789077336081),(243,0x7682a014a0a2),(244,69825901060143),(247,0xeb05e02ec14609a),(248,0x1e20ee073838819e0c9),(249,0xf107402b4152088),(251,0x1fc0be04b02280e805c02c0158088020006),(252,0x7f03680fc07d),(253,0xde06d82ec15e0ab),(255,0x7f839c1760af),(256,0x77819c0c4049),(257,0x1e20ee07583881760ad),(258,0x1d60e7071032815e0aa),(259,0xeb06702ac14609e),(267,0xec075839c1760af),(268,0x7f03e819c0b603c00f004000c004),(272,0xff07883ac1ce0cf),(273,0x1fc0bf05d02d815c097),(274,0x7083781a009d),(275,0xed05f02ec1640ad),(276,0xf005e02a014a0a0),(279,16712081639),(281,0xeb06f036c1760a2),(284,16980582641),(285,0x1d60db06602f81760b2),(286,0xea07001fc0d4016),(289,0x7c03a80f0063),(290,0x1d00e707102dc1640a6),(291,2072811),(294,0xf1076039c19e0c9),(297,0x1f80f007303200fe048),(299,0x1e00ea06401fc0de048),(302,0x17404c01e80e805801c),(304,0xc281c409c0310148078020006),(306,0x2600c405c02c0140070020004),(307,0x1e20ee073831816e0a9),(309,0xec075838819e0aa),(310,0x1e20e805b82bc152088),(313,0x3c41dc0eb06f036c1a409f),(316,0xf005882b81580a8),(326,1589427),(327,0xea07001f40da05b),(329,0x1d40c205f02ec14409f),(331,13020651699),(332,0x5e02ec15409a),(333,0xf107703b01ce0a9),(334,0x7883bc1d609e),(335,12617810068),(340,0xce05b02b813c036),(344,0x1f00f10708378140098),(350,0x30807d03880ec020004),(356,0x7883bc1ce09e),(368,0x7e03200f8045),(369,0x6f831c15c097),(373,0xe8073838815e0ab),(377,0x3a817c0bc05d82b815809a),(388,13422370833),(389,0x1e20ee07583a01c20cd),(390,0x7f83841be0ae),(391,0xe7067832c16e0a3),(395,0x1c20de06c03341920a0),(396,16980541675),(398,0xf005e02b01500a0),(399,0x62009c03f01d80dc020006),(405,0x1d80eb05e02c015a0a3),(415,15033909306),(416,0x7f839c1bc0bb),(417,0x7f033818809e049),(418,0x3e81c40d602900e0048020006),(420,0x7501f40da04e02600b803c01c),(430,0xf1075839c16e0a9),(431,0x14a02d0138096045),(432,4631060530),(433,0x1d80bc05802b41540a9),(434,0x28c0660318138090047),(435,0x14a03501880b404e0260118088043),(436,0x7e03200b6014),(437,0x6602a4138094),(438,0x1e20eb074039c19a0b0),(439,0x1e00bc05602a013a095),(440,0x7783801be09e),(441,0x3c41d00d0058019c04c024),(442,0x7501fc0fa06d033018407c02e),(446,68726054035529),(448,802893),(450,0x61028812e095),(451,0x7f83c41ce0bb),(452,0x71033816c09204201b804000c004),(453,13691846853),(455,4899495958),(458,0x3a81d20e706d033c0fa06d),(462,0x28c066027012008e042),(463,0xfc07503680da05a),(467,0x67032018e0c2),(468,16980582635),(469,0x7c03a41cc0db),(472,0xe0060027012408c02e00f0040010006),(475,0xba05b02600bc03a),(476,0xfe07e03a80fc06d),(477,0x3a81d20e706d01f40da05f),(479,0x3a01ce0cf0668324188088),(480,0xfe05b02600fc05e),(481,0xea06401f40d8024),(482,0x19c0bc03701900b8020004),(483,0xf007783a81cc09f),(485,15906218132),(486,0xfc07c83a80fa06d),(487,0xfc07502d80da036),(488,0x7e038016c036),(490,0x1d00e706d834c1900a9),(495,0x14a035019c0c405a0270130088043),(496,0x1f80ea06d01f40da061),(499,0xff05b82c815e0a9),(505,0xbc058028013e09b),(506,0x3b81d00e701f00e006e032),(508,0x14a02f8168096045),(510,0xcc05d82c014009f),(516,0x1fe0f007503981c00be),(517,0x3d01640a80538294130097),(518,0x70037c1960bf),(520,0xff078839c1bc09f),(522,0xff077038417c0ae),(523,62129789829199),(524,0x7103781b009e030),(526,0xfd07a02f00ce024),(530,0x7883841980be),(531,0xf007503680b4024),(533,0x7a02f816e0b2054029c14a098),(536,0x708340192099),(537,16980517020),(538,0xff07082f816e0b1),(542,0x1e20ec074039c1c209e),(543,0x7f83ac1c20b7),(545,0x7883841a20bd),(546,0x1f80f007001f00a2049),(547,0xf1075839c1940aa),(548,0x3080700288138098048),(549,12616769557),(550,8456454161),(551,0x3b01d60db06502ec14407e),(552,16712081627),(557,0x7f03d01980ac03f01e4072029),(560,0xe006883381980c8),(561,0x7c83c01ce0e105d02a0132088),(562,0x1f20e705f02dc150098),(564,14698569890),(565,0x1fc0b604c01f80f2039),(572,0xea07301f40da066),(576,0x3f81e00ba05b01b80d8030),(578,0xf5074039c16e0a9),(583,0x1e00b604c01e40e0039),(586,0x6d82f817609f),(598,0x3f81f40e205b01d804000c004),(611,6510010399),(612,69825901371471),(614,0x19c0bf05682a413c088),(616,0x7882dc15e0a0),(623,0xea05401f40da028),(625,0x7f83c415e0a0),(627,0x7f83e41d60de),(628,0x7f83c41c20b7),(629,0xf107002dc15e098),(630,69826572509275),(631,4563607571),(633,0x7103701b00c205f),(637,0x1e20ec075834016009e),(651,0xfe07502e816c07e),(659,16711901353),(666,0x1fe0f107002dc152098),(669,0xce06302380e006e016),(672,0x6702fc1760ae),(673,0x1e20e8073831814c09e),(674,0x1fc0ea07303800de060),(675,0x5f02c014009d),(676,0x7f82f01760a0),(679,0xb70590298146098),(682,0x1dc0e707103181520a5),(683,10134478939),(690,0x7801c00c205f),(692,0x7f03c41d80ea07403981600ae),(696,0xfe05b01f80ce03b),(697,0x1e20ee075834016009c),(698,0x7103601ac0ce02a),(704,0x4a80de06301700b0056022),(708,13422616593),(709,60480320782378),(711,0x3c00e006102f01380980480170078038018),(723,0x3ac1d00e7071032415209e),(725,876621),(731,68727060938797),(734,15436677137),(738,0x1fc0f007783a819c0bf),(739,60480052543561),(740,0xea05882b81560a2),(741,16980541681),(742,0x7e03c01da0ea),(743,0x3b81d60e205501c40a0030),(755,0x1fc0fc07801f00ce03e),(758,0xea04c01f40da018),(764,0xfc05b02600f805e),(771,0x7f83ac1c20be),(775,0xe606402d813005e),(778,0x1fc0fc07801f00de06b),(779,0x6602b0136095),(780,0xde06d833c19a0ba),(791,69825901379663),(792,0x1e20eb070837c1b60af),(793,13691764912),(795,0x7f01d80e006e019),(796,0x7f83b816e0af),(797,0x7803b01d60e6071036c19c0ca),(817,0x73838c12e095),(818,0xf107082f8152099),(821,0x1d60e8073838815e0a9),(822,0x1d40e603f81f40da04e00f007000c004),(829,0xfe07d033813805801e00e004000c004),(836,0x5f81fc0dc05e),(837,0x77837c17e07e),(842,0x7f83c41bc0af),(843,62127306285097),(844,0x30a042011004800c004),(845,7248560201),(846,0x312042011004800c004),(847,0x189031804800c004),(848,0x32204c0160070020004),(849,0x33204e0170078020006),(850,0xc200a0030009),(851,0x78833017c0a9),(852,3252489),(853,3318025),(854,0x30804c0160070020004),(855,0xf107703a019a0b0),(856,0x31804c0160070020004),(857,0x32204e0170078020006),(858,0x32a04c0160070020004),(859,0x1fc0e603f01f40e2024),(860,0x30a04e0170078020006),(861,0x7501a809c04c01700b003c01c),(862,0x31804e0170078020006),(863,3219787),(864,3219805),(865,0xf105f02f01520a0),(867,3252501),(873,0x7503980fe07d036807000c004),(875,3252517),(876,8389410861),(879,0x7083781b0099),(880,95119098560648),(882,0xf105e02ec15e0a0),(883,68727060914236),(888,89620667891861),(889,0x2700fc0740360170078020006),(890,0xe106f0340192099),(891,0x7082f8160099),(892,3187015),(893,3252551),(895,3187019),(898,12483264570),(903,0x7382dc146098),(904,0x3e01800b404c0160070020004),(905,3187039),(906,0x7002e80b603a),(907,0xea07001f40da060),(908,0x1bc0db06502e813c09c),(917,0x3b01d60e607102a014e0a2),(923,16711991515),(925,0x7f01c00dc06401f),(929,0xf907a039c1c20c9),(935,0x7382ec16e0a9),(937,0x26010805202500e0048020006),(939,68726389317673),(940,0x6140fe06f0358078020006),(944,647190),(946,0x3c41ce0e10648318188088),(948,0xf405902a0144094),(949,0xfc07c03a80f006d),(951,843826),(952,0xbe05e02c013e099),(960,0x3c01dc0eb07102c415c0a8),(961,0xda05b02600b4017),(963,0x1d40e607001c40de060),(965,0xee074039c18c0c3),(967,0x39c1c40c603f80ec070037),(970,17114652847),(982,69825901322313),(984,94569275646117),(985,0xb605402600f2039),(991,0x1e00e604c01fc0fa018),(999,0x7f03200fc045),(1064,16980582616),(1065,0x31004e0170078020006),(1067,0x15003881b00c004e026012007a02d),(1069,0x7003200c0045),(1070,69826370822199),(1071,12752216218),(1077,0x31204c0160070020004),(1078,0x1ea0ee07582f81760af),(1079,7315169300),(1080,0xf4075839c1a40b2),(1082,7248560195),(1083,0xbc05d82c813e09a),(1085,0x36c1a40bc05d82c813e09a),(1088,0x3f01e00ed06d834815809a),(1089,0x7f03f01c007e),(1091,68726859587658),(1092,0x7c83881a40b2),(1094,69826572541994),(1095,0xee07583281760a3),(1097,7248601124),(1098,6577266724),(1099,0xf805b01e0076033),(1100,2072812),(1101,12282282134),(1103,6913015887),(1105,16980582632),(1106,6912770084),(1107,69826572509246),(1110,0x7882f01520a0),(1111,12752183446),(1112,17114292378),(1113,14966317118),(1114,5),(1115,0x7f83c41ce0be),(1116,0x7c83d01ce0a9),(1117,12550856854),(1118,0x7882f81520a0),(1119,8523751503),(1120,1040463),(1121,68727060881444),(1122,0x5f02f017609a),(1123,8523472958),(1125,2040024),(1126,8523489359),(1128,0x6702fc14e09e),(1129,0x7382dc152096),(1130,0x7f839c1bc0cf),(1131,8523620414),(1132,0x1dc0e8073838816e0a9),(1133,69826572509222),(1135,6912786470),(1137,7382818886),(1138,0x1f80e603f81f00e205e),(1139,17114259606),(1140,0x1fc0fc078039816c036),(1141,1884165),(1143,2072820),(1144,0x710308178092020),(1145,12818833505),(1146,0xe106f836c1860ae),(1147,8389533756),(1148,60480321019977),(1149,0x7f83c41d60de),(1150,2040040),(1151,0x5b82c804e017),(1153,0x7501f40da005),(1154,69825498406967),(1157,0x7882f81780a9),(1158,16040058974),(1160,16980000916),(1161,0xf10708378192099),(1162,17114579127),(1163,0xf1074033c1960b0),(1164,16711950537),(1166,16712081577),(1167,0x1d00e705b82c0152088),(1168,0xe706482bc1520a4),(1170,0x7003781a80cc04e0170078020006),(1171,0x7f82dc1600a0),(1172,6912983113),(1173,0xeb06d832c17a0bb),(1175,876594),(1176,0x5e02a4146094),(1178,17114710199),(1180,0x1e00e606402d8130070),(1181,7584178244),(1182,0x7a02c80fa06b),(1183,6577152055),(1184,8389484604),(1186,0x28c066024011c084016),(1187,69826169856038),(1189,8523726945),(1190,0x1f80f007503800fe07c),(1191,69826169856070),(1192,0x3d01d40e606903081640a2),(1194,0xee073831816e0a3),(1197,69826572542046),(1199,0x1d80eb07103281740a5),(1200,6308683801),(1201,557085),(1203,0xdb0690328174095),(1204,0x6e033818806e029),(1206,0x7503800fa06a),(1207,17114316911),(1208,17114710079),(1209,0xbe05e02ec16e0aa),(1210,69826572509278),(1212,0xf1077034016006d),(1213,0xa501a80ce06202d0130088043),(1214,10134208582),(1215,0x39c1c40d206503241880c3),(1216,69826169856094),(1217,0x13805c02100f0070030006),(1219,6912811030),(1221,7382818889),(1223,0x6600e006f035019809c02e),(1225,0x7f83c41ce0de),(1226,12818833518),(1227,5369307206),(1228,68727060881481),(1230,0xba059827813809b),(1231,0x5e02c014003f),(1232,0xfc07802a00da028),(1234,0xe005d02d80ce060),(1235,68727060881476),(1237,0x2600b00500250110070020004),(1238,15705358435),(1240,16980541627),(1241,15906439365),(1243,17114685615),(1244,0x1fe0f1074034015e0a9),(1245,0x7f83c41760af),(1247,0x5b82c813e099),(1250,8523333663),(1251,8523276319),(1252,56631157661718),(1254,0xff075839c18c0a6),(1255,0xe705f02dc1640a9),(1256,7382818854),(1257,0x1e20ee07403841920b0),(1258,12684599404),(1259,0x5f02f01760aa),(1260,0xeb05f02f01760a3),(1261,0xe805802a4110025),(1262,62129319632943),(1263,16711639204),(1265,0xbe05e02ec14e0a3),(1266,12684599409),(1268,0x1f80f0075039819007c),(1269,0x3801b80c806202f),(1270,8523571270),(1271,69825498406943),(1272,69825498374175),(1273,0x6f01c00dc06402f),(1274,0x1f80ea03e01b80ce026),(1275,0x3fc1ce0e105f02dc14e09e),(1276,17114316895),(1278,0x1da0ea05e02ec14409a),(1279,0x1d60be05e02ec1640ad),(1280,0x7883b41d609c),(1281,0xdf05e02ec16409f),(1282,12751970459),(1283,0x7302d81560a7),(1285,0xef06d834c15e0a4),(1286,0xec075839c1b60cf),(1290,0xfd07a03c41d60bc),(1291,0xf807083781a00c8),(1292,8523571262),(1294,0xeb06f036c1a40cf),(1296,53880298102827),(1297,0x7502b81560a5),(1298,253),(1299,0xfe07803800e005f),(1305,69825297080375),(1306,0x7803a80fa06d),(1307,7248633924),(1308,0x1d60e706d833c1760a3),(1310,0x7301f40d6044),(1311,0xfe07501f80fa044),(1314,0x1c40df069033c1880c3),(1315,0x1e20ee07383881920c6),(1317,0x1e20ee075838819409c),(1318,0x1e20ee07582ec14609c),(1320,0x1de0e205902bc1480a3),(1321,0xe006f8284138098),(1322,0xf204901800a4048019),(1324,0xee07582f81760a3),(1326,0xfe06782fc1740b6),(1327,0x3e01d80e006e026),(1328,0x7f03801b405f),(1329,6912696375),(1330,12752183462),(1332,6510329873),(1334,0xfe04e02600fc07602c00e004000c004),(1335,0x7f038814005e029),(1337,0x7f01d80e006e016),(1338,0x7f035819c06e029),(1339,0xde06d81f40dc06b),(1340,7181197362),(1341,0xf107703b01a00ad),(1342,0x73019809c04c01700b003c01c),(1343,69825297080351),(1345,97314363261008),(1346,0xf107583a01ce0c6),(1347,69826169520175),(1349,0xfd07a03ac17809c),(1350,0x500248110052019),(1351,0x9203801800a404c019),(1353,0xdf05f02f016009f),(1354,0xee07603ac15a0a3),(1355,7248355364),(1356,598036),(1357,8523620374),(1358,0x5d02b01560a7),(1360,909391),(1361,0xfc07301f0092024),(1362,4899520520),(1364,8523669583),(1367,0x1f00ea07301fc0f006f),(1369,1466466),(1371,8389091373),(1372,0xfe06f0278124052019),(1373,0x6200fe04e01f80ec020006),(1374,0xc80280118022008),(1375,0xc80638140022008),(1376,16712081609),(1377,0x5f02dc15e0a3),(1378,0x6d834819409f),(1379,51683154042906),(1380,0x71030817809201d),(1381,0x1fc0f007783a81be0ae),(1385,6308831299),(1386,0x1d80eb06d82f81760a3),(1387,68727060521005),(1388,0xe004c01800bc037),(1389,0x71036014005a029),(1390,0x7d038814005a029),(1392,7181492274),(1393,69826572542014),(1394,7),(1395,7584178249),(1397,69826572148783),(1398,7584202769),(1399,1220676),(1400,0x3080600288138098048),(1401,15705358386),(1402,13624737991),(1403,0x2700c805c01e009004000c004),(1404,0x31005f02880fc05c006),(1405,0xf405e02c81520a3),(1406,0xe707182c8150094),(1407,0x28c0660270120084016),(1408,0x7082f8178099),(1409,0xfc06d01fc0f805f),(1410,0xe106c0264128088),(1411,0xf1070836019a0a0),(1412,69826572410959),(1413,0xbc05d82c815e09a),(1416,0x5180cc05e027012008e045),(1417,0x3801b80c805e016),(1418,2072764),(1421,69827377897575),(1422,0xb605702ac1500a7),(1424,0xff07883ac1bc0be),(1425,0x7e03a80f8032),(1426,0xf107083601920a0),(1428,0x33811c05c02200f0048020004),(1429,0x7e03b41d409d),(1430,0x1e80bc05902b01500a2),(1431,7181131831),(1433,2072755),(1434,53332421304345),(1435,0xea05d01f40da03a),(1436,0x7a02f00c4049),(1437,0x2280b004401c009004000c004),(1438,17114579131),(1439,0x26010807003701900b004401e00e004000c004),(1440,0x185031804800c004),(1442,0x31a04501b80cc00c004),(1443,0xe605b82a014409f),(1444,0x1e20ec07583881760af),(1445,0xfc07501f0076037),(1446,0x7f01c00dc06402f),(1447,0x370190068028013),(1448,69826572460111),(1449,0x1c40dc05001c00dc06402f),(1450,0xf007782c41580a8),(1451,8523726939),(1452,0x5f02ec1640aa),(1455,56629748228121),(1456,17114603679),(1457,0x13007a03a0160070020004),(1458,0xfe07501c40de067),(1459,884741),(1461,0xfe07803bc1cc09f),(1464,6577119251),(1465,0xe105f02f0160099),(1467,0x1d80eb071036c1a40cf),(1469,0x1f00f1070833c19005f),(1470,0x1e20ec07583881b60cf),(1472,6510305302),(1474,1826967),(1478,8523571222),(1479,0x3bc1d60b605781f40e2036),(1480,69826169856062),(1482,0xec07583281760a3),(1483,13691756731),(1484,0x618270130095),(1487,0xf107703b01d00a9),(1488,12550856861),(1491,0x1b00b60500278132088),(1495,0x9501c0080032008),(1497,0x1fc0fc07c03c01cc078),(1498,14966120521),(1499,0x7e83d01e20eb),(1500,0xf40590290130097),(1501,62129588420644),(1502,0x7583781b60c3),(1503,69825901084719),(1505,0xe8073838819e0cb),(1506,69826572116015),(1507,0xa801c40d80600270130090030),(1509,16040583295),(1511,8523669551),(1512,7584178212),(1513,16711999657),(1514,0x7f82dc1640a6),(1516,0x67032c1900c7),(1517,0xf405b82a0144094),(1518,17114710203),(1519,0x7f83c41d60bb),(1520,0x1dc0ec07583881760a3),(1521,12617809941),(1522,0xe7071037c19e0a6),(1523,0x1fc0fc07801f00de067),(1526,0x1e80e605b82a0148098),(1527,0xc401c40de0670170078020006),(1528,0x7f01d80e006e026),(1529,0xfe07e01f00c2016),(1535,0x3a01ce0e205f82dc1640a6),(1536,0x1e00ee07103280fa06d),(1540,0xe106f03601a0099),(1541,0xe605f82d814e0a2),(1543,0x3a01ce0c906182d81660a8),(1549,15034171517),(1551,0x5d0270136097),(1552,0xf005d01f40da03a),(1553,0x1f80ba05b01fc0f803f),(1554,0x1ea0e705782a81480a3),(1555,0xdb06102fc14409f),(1556,0x1ea0ee074039c1be0bf),(1559,0xbe05b82c815e0a9),(1560,0x1d40bc05d82b014409a),(1561,0x1e20ec06803241600a9),(1563,0x5e02ec1640af),(1565,0x1e20ee076039c1c20c9),(1566,14966841471),(1567,0x6140c404201d808800c004),(1569,0x618278130097),(1570,0xbf05d02b01560a2),(1571,0x7f83ac1ce0e1),(1574,0x3b01d60e206502e81580a2),(1575,0x1fc0fc078039817403a),(1576,0x5f02ec16e0a6),(1580,0x7f03801a80cc03e0170078020006),(1581,0x7f839c17c0af),(1582,0xfe07801f80fa06d),(1585,0x5e029013a099),(1588,0x1d60de06d83481760ac),(1589,1671357),(1590,0xe705b82c8152096),(1591,0xf406602c8158099),(1592,17114710175),(1593,0xbc05602a0144094),(1594,0x3b81d00e7071032416e09e),(1595,92370051023005),(1599,0x7382f816e0a9),(1601,0xff078839c1bc0be),(1602,0xeb070836c1a40cf),(1604,0xef075839c13c097),(1605,13825990839),(1606,0xfa04c01e80ec06202e01600a0020004),(1607,0xe105e0274134094),(1608,0xfe06702b813c07e),(1610,0xe00508278130095),(1611,0xf1076034017e0af),(1612,0x3a01ce0e205b82c81520a6),(1613,16980476108),(1614,0x1e20e707102dc1640a9),(1615,0x5e02ec16e09a),(1618,0xfc07503800fa03c),(1621,0xbf05b02a014e0a2),(1626,0xf107382a414c088),(1628,68727060840484),(1629,0x7303680fa066),(1630,0x7e03981b4066),(1633,0x3c41dc0eb071036c15809c),(1635,0x7f03800fc07d),(1636,0x1b60be05d82c815409f),(1637,0x7a033016e0a4),(1638,0xfc07803a80f8044),(1639,0x7e03c01da09d),(1640,0x1e20eb070836c19a0c4),(1641,0xfc07803a80f8024),(1642,0xe607001fc0cc05f),(1643,0xfe07e03800f805f),(1645,0x1e00ba03f81c00bc037),(1646,60480321019942),(1648,0x7e03a80f8063),(1649,0x5d0278136095),(1650,0xfe078039817403a),(1652,0x6d832817e09f),(1653,0xec075838817e0af),(1655,0xfc07801f00d6044),(1656,0x7a0330164094),(1657,0x7e03c01d406d),(1661,0x7002d80fa036),(1662,0x1d40e605401fc0de028),(1665,0x7803a80fa03c),(1668,0x1f80ea07301fc0f806f),(1669,0xdb061028813e09b),(1677,0xe005d01fc0be03a),(1679,16980041876),(1685,0x1fc0f007501f80fa06d),(1686,0xf406602c8148094),(1688,0x1dc0ec075833814609e),(1696,0x6702fc15c097),(1697,2072817),(1698,0x1d80bf05e02bc15a0a4),(1700,0xf007503980fe06f),(1707,0x6f82e8136095),(1708,0xfe05b01f80c403b),(1709,0x1fc0ea07302e816c07e),(1710,0x1d80eb05e02bc15a0a4),(1714,0xec07583881940af),(1715,0xfc06401f00ce047),(1716,0x1c20df06882f81780b0),(1717,0x6d832813e097),(1719,0x7e038017403a),(1722,0x7e03a81c006a),(1723,0x7003200fa048),(1724,0xce05b82b8132097),(1725,0xdb06502e816609c),(1726,0x7e03c01c0070),(1729,16711950489),(1730,0xe705f02dc1640af),(1737,0x1740b605401e4074039),(1738,0xc205b8288132097),(1740,0x2f016c0a805202740f2039),(1741,0xf1070834415809c),(1743,15033409553),(1744,0xf107483841a20b7),(1746,8389410893),(1751,0x788384192099),(1752,11476992165),(1755,0xee075836c1860ad),(1756,0x7082f0160099),(1758,0x7083781a009f),(1759,0x1c20de0680324030011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2474100 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd244668421132d 0x16e401d8683095e 0xe7c51a855f033e 0xe5400581370cde) (w 0xa3a1cac3bb01ba 0xe541dc85fd082a 0x28d433780dd073e 0x39c24a428f81ce)) (q (w 0x1f41e78a33166e 0xa3c33780230772 0x2c2098924872b 0x18843bd87a5072a) (w 0xca434181050a72 0x137c05780dd0d0e 0x8c1dc8a350ac2 0x19bc03e83cf051e))) (q (q (w 0x125459b43958b52 0x188409b81490642 0xee408280e70a72 0x137c057828f0046) (w 0x1f41e78a350ac2 0x39e2d487a50cde 0xb2400580d50345 0xee41ca84c101ce)) (q (w 0x3741478023014a 0x2963378a350b46 0x35600580e903f5 0x68c38b84b90369) (w 0x376209866f0772 0xa2418082ef01aa 0x10f4337807d079e 0x8c2d18a35014a)))) (q (q (q (w 0xcbc06e800a81ab 0x19bc03e83cf01aa 0x168c51a80a5087a 0x24141e740d58046) (w 0x37633783b90e2e 0x1c5c29c8b4d06e9 0xf3c59b827d0642 0x2cda073c66f00fa)) (q (w 0x1f401180d501ba 0x168c51a80a5087a 0x19bc21e871707c2 0x3560528a350b46) (w 0x9c09e83d51589 0xb3c13b85ed0c82 0xf3c51a85a3015e 0x354052866f00fa))) (q (q (w 0x39c198849481bb 0xe7c27880d501ba 0xf8206ec66f094a 0x3741dc80e78046) (w 0x139420840dd8cde 0x2e5c08582f2827b 0x316418d8321166e 0x1e9409e83b9020a)) (q (w 0x9d42d4805f0ef6 0x18fc26f80af08ba 0x37438b8b9f0c7a 0x14e451a86210b46) (w 0x294337807d079e 0x29606a813700ee 0x5a431a845d07f9 0x1a0c59b84c10a06))))) (q (q (q (q (w 0x5a451a85d510ba 0x29451a85fd0772 0x19bc03e83cf01aa 0x2cdc18d849481bb) (w 0x12941cf885d0d0a 0x35403e83cf0cde 0x2942fe83b90baa 0x37438b866f146a)) (q (w 0x296186868c80fb 0x19bc03e822f0ed5 0x19bc0ea407d946a 0x2b9408f86d281ab) (w 0x28d4281845d00be 0x19bc1dc807d1206 0x1bda06ec0d50046 0x9d42b4863f04b6))) (q (q (w 0x35401183ab01ba 0x28d4330807d0b46 0x243431f40dd82e2 0x13741dc800b04de) (w 0x19bc01183ab09c2 0x28d4330807d0b46 0x35606e80d50982 0x135410c82f91159)) (q (w 0x1dec3d28831073e 0x17545cf85a90756 0x240c2d186870d0a 0x19bc1dc866100fa) (w 0x28d445e831b146a 0x41603e847881bb 0x1a1425783250691 0xe7c0cf834303d2)))) (q (q (q (w 0x191c2ea83ab0ada 0xc0422e8b370c86 0x16e42d1835318d6 0x1984082807d135a) (w 0x28d413b866f0772 0x526266805e8217 0x1754321845d08ae 0x168c1d680410d0a)) (q (w 0x9dc33783b901aa 0x30ca0d1c31b146a 0x68c0cf41b588be 0x5a40b7810b036a) (w 0x28d42d1827701ba 0x117412d842481bb 0x168c323863f0ad2 0x2a32085c07d146a))) (q (q (w 0x18f20d1c43b0a5a 0x97c52a81a30402 0x168c1d685770216 0x3542f68a350cc2) (w 0x1f44d6810509be 0xc4481866c81ab 0x42e03e89ad020a 0xe7c2ea83ab0c79)) (q (w 0x51426a86850347 0x68a0fdc6610b46 0x42c0fd86830952 0x18bc33085a3097a) (w 0x19bc4d683b9020a 0x3540cf845f00fa 0x6d206aca3501ba 0x36f400540dd84ee)))))) (q (q (q (q (q (w 0x68e01181d48217 0x39a06ac66f01aa 0x6d606a87170cde 0x1b625c806d09e9) (w 0x132c0eac4b90cf5 0x752036c4c900da 0x16ec3d2806d0272 0x16e451a86210b52)) (q (w 0x41426483ad1206 0x1c5c33781b50772 0xab4325406d81aa 0x26b4018806c8273) (w 0x2722036c10500fa 0x1b40cf86870282 0xc4481866d020a 0x12e41dc807d135a))) (q (q (w 0x41433780d50e2e 0x1f44d683b90686 0x414036866f033e 0x171c0cf4031836a) (w 0x1f44d6810500da 0x132c25c834880db 0x1c5c2dc83b9179e 0x108c082866f01aa)) (q (w 0x1c5c073803100da 0x68a018c66f01aa 0x1cdc080406d8cde 0x1dac03e806d0772) (w 0x2cf2036c66f0062 0x1daa03ec9bb061a 0x3563378031079a 0x282073c32d18a1)))) (q (q (q (w 0x22448a8935086e 0x7fc186410189d6 0x316c06941058682 0x68e4dd80d2833f) (w 0x1fc40dac4a90fc9 0x14e44fc860e83ab 0x2994143842a83f7 0x34a0ffc65d17da)) (q (w 0x1040ff856b04da 0x2fb20ffc47b08fe 0x7ea100c8af0816 0x14e423f847b03fe) (w 0x22dc3038af283f7 0x1fa41008a6483ff 0x24740ff827b04fa 0x30423f81fb0cba))) (q (q (w 0x12a440d41fb916e 0x2ed434841ff907e 0x20ca100c47b101e 0x7ee0fd8201033e) (w 0x1fa2100c9ad127d 0xc3412c820114ca 0x304303868f0d22 0x28944f44201833e)) (q (w 0x1884303847b033e 0x15c349419f83f6 0x2d1c0e6807b04b2 0x22bc5dc81e50306) (w 0x11fc53288fd050e 0x6d202bc5390cba 0x1faa0e6cae104fa 0x73440687c116be))))) (q (q (q (q (w 0x11ec23f802300ae 0x15e0cf80c10c0e 0xd541ac831104f1 0x15c100419f82d2) (w 0x44053895080af 0xbdc177812f0026 0xc3412a865d0512 0x1a3c0d18691078e)) (q (w 0x8c3038057020a 0x14ba053c33300af 0xe5c4c583af0c46 0x91c3f8410586fe) (w 0x24fc3f18999001e 0x29c06089390a16 0x32f2097c47f08f6 0x1fa413e8af3048e))) (q (q (w 0x29c0608023025e 0x23ec260860e825f 0x304097827d15e6 0x75423f847b014e) (w 0xce4011812f0472 0x235400540a780ae 0x27c63b8b98825f 0x19744448769020e)) (q (w 0xc3419e812e813f 0x15e05380570676 0xc32053c1690015 0x4be347868d0676) (w 0x232a0d1c25b1a81 0x177c5f7405780ae 0x7560fc884c839b 0x7ee422888d107d)))) (q (q (q (w 0x77607088ff03b9 0x18e2100c2870545 0xd54115827916aa 0x86619c81710dee) (w 0x2a115c11710f5 0x2c2c24d849f085e 0x3614005422b8456 0xdfc51b42599916)) (q (w 0x19cc4b48c8c84db 0x142c4ee83810c4e 0x213441c8ad70b62 0x3c4576885d0ebe) (w 0x6b213ccc4f11d2 0x21ac358831f0dae 0x142c3c487af0702 0x9f458d88c30bba))) (q (q (w 0xe04063869e835b 0x178439d8a7d10a6 0x1e8c3bb883914e6 0x2d9c33982fd035a) (w 0x27cc0118ad70b62 0x2f9c41b41ad84fa 0x62c5618384851f 0x32141f8800b1916)) (q (w 0x193c4418967026e 0x21ac150829f039a 0x1e243d7818f0702 0x2c6c461850b16ca) (w 0x27120e6c2870046 0x1e8c53e82ad94da 0x12ec01188390eee 0x73441c85e115d6))))))) (q (q (q (q (q (q (w 0x19cc47482f905fa 0x2b5c2d881ad16ce 0x6b6011828f189e 0x736420850d035d) (w 0x211c5b288390ac6 0x21142eb883e85e7 0x8c65d42f7906e 0xbdc6a485d71072)) (q (w 0x12943c3431f8ac6 0x210401180571036 0x158c17b8d49063e 0x211c2ea8934863f) (w 0xcf618f85631a92 0x2f741a0c93f0181 0xc7c423833d0fda 0x17542b18d49135a))) (q (q (w 0x1764254881c863f 0x15c0de433d83f2 0x15c0db433d867a 0x6de19e88210c2a) (w 0x7fa19ec0c51719 0xab435c41b7836e 0x12ec25e82bd15ae 0x1e943a8877b03ff)) (q (w 0x71406080231082 0x20fc42085e30bc2 0xab60db80231076 0xc7c4078cf304d9) (w 0x8c17982ad0bb2 0x14ca0dbca25036e 0x6dc47e40cb8196 0x22ec0848c9e855b)))) (q (q (q (w 0x19743a181cc85e7 0xc7e25488230e6e 0x196c334847b035d 0xc7c42688410a1a) (w 0xc7e5128882835f 0x12a442641af835e 0xd260b483fc8687 0x118a1bac1c503f1)) (q (w 0x12a441187370092 0xe56310891906ea 0x27e143870f013d 0x13bc28787530a6d) (w 0x27c3f9827d0c96 0x1cdc28e83950f92 0x12f425484bb1046 0x1e241ba80c10f9e))) (q (q (w 0x1f7c2d881af0f5e 0x21321bac9190c42 0x6bc1ba83958752 0x8bc42343758c42) (w 0x1cdc0fc43a986ea 0x211c11c884d0752 0xa320fcc31f06ea 0x22221bac287181e)) (q (w 0x197447743a988d2 0x158c39b81bd075f 0x330a1dcc91911fa 0xeee2fd859b03fa) (w 0xb0a1e3cc8b16e5 0x192a1e6cd851af2 0x8ea1e7c5110506 0xf561978d6507d2))))) (q (q (q (q (w 0x1be405f894508ed 0x8744d586ad0ea6 0xf863e7846e817f 0x159c0e0811d1931) (w 0x112c2368536823b 0x104608b88768817 0x10863f982cd0fbd 0x1e9c211c5b10c59)) (q (w 0xa744db80a48857 0x2c6c3d740a596c2 0x22430680a0885b 0x2d8400540898d1e) (w 0x3d423e8048885f 0x168c44c444b81e6 0x113e5ca844e88c7 0x208c0d784a90729))) (q (q (w 0x2f4c0fc891d0e6e 0x37442341af83f2 0xbd20fcc5a30b62 0x19542cb83e9172e) (w 0xbd629185250232 0x36dc113868b0931 0x24ac115422787e2 0x61c14b8119089e)) (q (w 0x2d24005439588d2 0x324217ac3ef05ea 0x2e541ea833107de 0xe5414a852515aa) (w 0xfbc2a08a58852b 0xcc466443958b1a 0x193c1748afa87ab 0x25a43ef8c85093a)))) (q (q (q (w 0x142c5ac832d0fe6 0x28e421b88831072 0x223c2ea83d51922 0xa54337820b072a) (w 0x31a4113811885d3 0x11a414a868b0942 0xbb4115422787de 0xfbc11385a105ce)) (q (w 0xba423483311922 0x220c47a8118844f 0x8ec11983e9093e 0x19bc1748469044e) (w 0xcbc4ea82ee844f 0xa542d182270412 0x164408c849e844f 0x89c32985230a4a))) (q (q (w 0x18ca113c289052a 0x220464583e9045a 0x322a115cc85093e 0x20e41f4817317ca) (w 0x60c46185d30582 0xbe4150818f0462 0x11a40be89bf0ce6 0x89c33786530c9e)) (q (w 0x5f614388470b46 0x16c11dcc1f115d 0x2ea14acc8b0ba6 0xc4411683cb078e) (w 0x5f4642822b052a 0x5f63378883044e 0xf2c671816907e5 0x19bc441822d0622)))))) (q (q (q (q (q (w 0x74225422b844e 0xf041e281711072 0x2c60f84c1046e 0x16c1f4817319c6) (w 0x321411585d301fe 0x19bc441875f0f5e 0x20140be87f304fa 0x102c5a7401d844e)) (q (w 0x19cc15e82f90d32 0x11a40ba864b0a1e 0x1e243d780fd003a 0x9f442385a30ebe) (w 0x89c402817d0fe6 0x26409f84da803b 0x102c06384750ec2 0xaf417c87130d32))) (q (q (w 0x5d4325850f0ce6 0x1d7c3c487af08d2 0x2d204cc27d0916 0x20e41e5806b184a) (w 0x1d7c3d783c1078a 0x8dc14682310fe6 0x164c26084e10016 0x126c44083e907e2)) (q (w 0x7404c8c85093e 0x13c40be87f304fa 0x201433788471106 0x2a00ec5a3044e) (w 0x12644418c850c62 0x1ae00e866f158a 0x19bc441816f06b5 0x220a04cc26f0626)))) (q (q (q (w 0xfbc04c8c9101fe 0x28042e1866f00d6 0x1374005406b803a 0x220c0b782b109c2) (w 0x193c32b8c6f0132 0x1704500866f00d6 0x760d7801d0b86 0x1ae2858bdb1ab1)) (q (w 0x126c05484e10141 0x2df41dd800b1a16 0x2014146806b0c9a 0x11a400e8187044e) (w 0x2c270888280d7 0x2642fd863e8133 0x259c04e83ef0936 0x31ac195846900d6))) (q (q (w 0x19bc02e805904ea 0x20e41d5801d030e 0x262035c1af044e 0x2dc24d819700ee) (w 0xfa41f7805f0c2e 0xac204cc18712ce 0x13840b48cd118de 0x11bc0cb888306f2)) (q (w 0x2ac04c864f08d2 0x61c14682270cde 0x4d204cc1af003a 0x17c635810d02c2) (w 0x6c45787f2813b 0x330c6748d6b0baa 0x65c04e805b07d2 0x1e243d7865308d2))))) (q (q (q (q (w 0x6e0d7884b0ebe 0x167410682490c7d 0x2a65628197053a 0x274648829d02b9) (w 0x6c05483e907de 0x1f7c41c83ab0132 0x1ac00e81af044e 0x2740cb8c728037)) (q (w 0x14742cc83e918d6 0x6c00e80990bea 0x309c549827280d7 0x2a540fe84690016) (w 0x61c635806b04ea 0x16641f4859b141a 0x6c28e801d0bea 0x2dc0878c8e8037))) (q (q (w 0x6241c2406b80be 0x322c457829f0582 0x4dc1034099851a 0x143c5a08b3f011e) (w 0x1fcc13e82cd0c96 0x12ec56b82bd0132 0x1ebc6d883cf097a 0x28340c3875f0f12)) (q (w 0x16641f48c6b0b36 0x6c423851d003a 0x212c11388050fbe 0x3fc1034099835e) (w 0x138424d409d952a 0x7f403540a99a16 0x982086c0a91922 0x16c409fc627082e)))) (q (q (q (w 0x1d7c3c487af057a 0x182c00581370baa 0x6c4238a0d0132 0x7411388050fbe) (w 0x338c4af8d2c8133 0x1274329864f0c32 0xa341f78c8509ba 0x63c461415d830e)) (q (w 0x1adc42341619416 0x5ce0c780990036 0x5cc11a8a5100d5 0xa3431d83e918d6) (w 0x18741278255030e 0x19bc4418b6b02ba 0x26400d8227003a 0x259c5ed87f280d7))) (q (q (w 0x1934292859512d2 0x18740b0806b0a12 0x742ea8b6b02ba 0x6c423866f1106) (w 0x26441c82270fbe 0x5860d6827880d7 0x31ac6ae818f1971 0x259c05b83e900be)) (q (w 0x32140548c910ed2 0x142432686530a4a 0xa343378883108e 0x11a40864173830e) (w 0x332c0b0410d98d6 0x61404e864f08b6 0xfa41f7810d152a 0x1ac0b985990b36)))))))) (q (q (q (q (q (q (q (w 0x6c42388830132 0x19bc0d7884b0fbe 0x6e00e8187044e 0x1ae6988a511921) (w 0x193c07f82710655 0xf8204cc1990542 0x41c15280270156 0x26418880ff0c9e)) (q (w 0x2660cc8187051a 0x220c04c815d00d5 0x19bc0cc8187051a 0x1ae00d801d044e) (w 0xa7c6ae80b700bd 0x32446b283e918d6 0x61c33788830152 0x74035846916ee))) (q (q (w 0x4d40b788828133 0x31ac02f80b7021e 0x2640ce895f07d2 0x61c113866f00d6) (w 0x32a00ec01b003a 0x9f401387f30f9e 0x6c11388050c96 0x1ae00e864d0a12)) (q (w 0xbf417d83cf1355 0x220a04cc6731126 0x369404c866f03f2 0x7428e88390a12) (w 0x89c402801b03a6 0x225204ec7af0ebe 0x27440a804113b6 0x2642d8884704ee)))) (q (q (q (w 0x20143af87af1b4a 0x142400d81d3044e 0x7428e83ab1072 0x166200dc06b035e) (w 0x72405a800b07da 0x7628e854b038e 0x14742ad8c890589 0x157c31687a680d7)) (q (w 0x20c0428a990f32 0x27605581e110de 0x21418a84230f55 0x2afc2ad40a98106) (w 0x1fc04285f50abe 0x1e3c3d740cb8a3a 0xa343cb83a1139a 0xa9a07fc51d0512))) (q (q (w 0x1e9c2bc80ff0152 0x6840c7809d0196 0x20c03f81df03c2 0xa8204ec66103a6) (w 0xa1c06587a70152 0x2740d0818f0f26 0x20c03f81df03c2 0x3fe1848798813b)) (q (w 0x27604e87a90ac6 0x20c042855d0855 0x60c06587a6821b 0x1e6c43884690c5a) (w 0x19cc17c82a10952 0x32e1438083010a 0x2c582801d17c9 0x368426880491812))))) (q (q (q (q (w 0x168c2d887a70abe 0x26fc0b8851d0196 0xdfc1da401d850e 0x1e4c00e847d0f32) (w 0x1ea416882cd0f1a 0x74c03f8085021a 0x1eaa00ec7ab013a 0x746cf409d9b3e)) (q (w 0x10aa00eca250f56 0x2143d580ff0abe 0x7600e865f0106 0x166431e84051935) (w 0x7428e85f50b7e 0x214231862c8197 0x32e06587a70106 0x38a086c4a90f35))) (q (q (w 0x214211410f818a 0x322c1aa41358106 0x5bc6cc879903e2 0x17c0ef83b30f62) (w 0x6841c6806718d6 0x17d40e18a850616 0x1fc04281350f4e 0x23f43d48d9f0106)) (q (w 0x32c3d5801d03a6 0xbe44a0401d8a3a 0x1aec488829f0f56 0x18c0268061003a) (w 0x32e027806500a2 0x175416484e114ed 0xb442608dbe82bb 0x6841c681df08e6)))) (q (q (q (w 0x117c0ae8553148e 0x1e6c3cf8799004a 0x193425484b31532 0x25043d382f90542) (w 0x1aec041807f026a 0x1eac06580ab0cc2 0x194026801d0266 0x13c028806100c6)) (q (w 0x2142d28628804b 0x1aec31082ad0106 0x144031804d00c2 0x1e9a065c04f00ca) (w 0x1ea400e80cb045e 0xacc0ef4025804a 0x7403786ba8197 0x1940268025031e))) (q (q (w 0x13c028806100c6 0x576251879e8267 0x4ce0998d430f55 0x14340998bbb0f4d) (w 0x7435d8025031e 0x144031804d00c2 0x1aea012c04f00ca 0x18c0268061125e)) (q (w 0x9ec027806500a2 0x43a00ec025003a 0x29f2012c07f0102 0x134028801d0b12) (w 0x184031804f00ca 0x1132099cac1021f 0x10b43cf867f094a 0x134028801d14fa)))))) (q (q (q (q (q (w 0x184031804f00ca 0x10b20b0c1330f4e 0x7453e816100ae 0x13c032804d00a2) (w 0x4cc3d3806100c6 0x1eac23d88508267 0x176c57641618266 0x8e40bac7a702e7)) (q (w 0x7453e81330f56 0x13c032804d00a2 0x572099c06100c6 0x43c099844d02c2) (w 0x4ce1438bd4821f 0x77c0d081a90f26 0x7453e808300fe 0x13c032804d00a2))) (q (q (w 0x5863d7806100c6 0x5f64738b851229 0x1ea40b082cd0f26 0x29f20b0c7af021e) (w 0x134028801d02ea 0x184031804f00ca 0x11c4471417582c2 0x1a0c03f808101c6)) (q (w 0x14400e8a7d02c2 0x18c0278065009a 0x244c2de418580c2 0x1e7c0c2878d030f) (w 0x5d434184c11296 0xb1a0c2c01d02c2 0x68418d868112fa 0x61429e81a90f26)))) (q (q (q (w 0x20c03f816103be 0x134028801d14fa 0x184031804f00ca 0x13140c3879e830b) (w 0x740c286870982 0x226a0bac16102ea 0x68404080e3017a 0x1fc0ef81a90f26)) (q (w 0x14400e8a7d0106 0x18c0278065009a 0x5d60ba878d00c2 0x14400e817314f9) (w 0x18c0278065009a 0x1e9a0b9c16100c2 0x11f40b88173164a 0xb443c6801d0b7a))) (q (q (w 0x7608787a902ea 0x743cf84c509e9 0x760b08081010a 0x23641c685671579) (w 0x1e8c0e0851d0ab6 0x2142ec85db0f4a 0x175400e879100fe 0xce41f38414821f)) (q (w 0x58408787ae82c3 0x743c882870baa 0xd6c0b78432821f 0x16f20b0c277062a) (w 0x2141d9838d04ce 0x5ce01a879900fe 0x1e4408787a70baa 0x5cc3c8410f803a))))) (q (q (q (q (w 0x1b43394173803a 0xd4c0b482f9053a 0x1a14341831b117a 0x1eac0b9806d84ee) (w 0x1e4427481610f5e 0x1e9a0b0c10f003a 0x21408781610c56 0x91c3d2410f8106)) (q (w 0x4d431687ab0b4a 0x1e9c0b9c083010a 0x138c186850282eb 0x22cc281418588ba) (w 0x11740c287af030f 0x19946dc831b18d6 0x1e340b8817504ee 0x1e440878793059e))) (q (q (w 0x9c07f410f803a 0x62600e879102eb 0x242c1ad83371929 0x27413b8d1f062a) (w 0x6243c682cf0f26 0x27600e8791021e 0x27604e81350f4d 0x274087ca250f55)) (q (w 0x62605e80e2813b 0x1fc04085bd11a6 0x1e3404e801d0f22 0x2a40b087a6832f) (w 0x1e9c22f83728153 0x32e40d081e303ca 0x197c0c7889b0f56 0x2ac05482a3053e)))) (q (q (q (w 0x234c53e850b01ca 0x144040804d009e 0x1fc032806300c2 0xa1c00e8791013a) (w 0x1fc04081890f1a 0x2a60cb878d013a 0x29a426184c50899 0x2a40b0c79f01cb)) (q (w 0x2a600e879102ea 0x2a43c9809d0049 0x2045d7829e804b 0x1fe18a809d00fe) (w 0x1e3403f818f0839 0x1e44013865f062a 0x21743d7407f803a 0xc45cf85d50bee))) (q (q (w 0x7b40c788930b46 0x1e4413b80a90f26 0x4d43d3856d003a 0x743c8807f0f56) (w 0x3ac012878c8063 0x1eba012c01d0f22 0x18ac2ea85db17ba 0xc43cb80250f4e)) (q (w 0x42a018c083010a 0x26e418680350c06 0x18b203fc56d08be 0x154c28e86bb0b4a) (w 0x1440268085009e 0x20c032806300c2 0x1e4401887a30ace 0x17545764031803a))))))) (q (q (q (q (q (q (w 0x3fc01287a70062 0x5e3298016804b 0xff4018c4570015 0x17c0b0816f0c8a) (w 0x147401281bf0406 0x158413b836d0bea 0x22da040c01d0f22 0x2fc452f87af0636)) (q (w 0x1e4c04e80810f2e 0x1e9c01281a10152 0x2acc177408182e6 0x29f4054850b140e) (w 0x19402680250102 0x13c028806100c6 0x167417a810c8107 0x1e9c0418b970b82))) (q (q (w 0x74403b8a0702e6 0x27442ea80a914b2 0x940d0808114fa 0x1840318065009a) (w 0x2852041c04f00a2 0x20c3d54085860e 0x29640e8886d010a 0x17540b987a70152)) (q (w 0x6840408a7d13a2 0x18c032804d004a 0x20e027805100c2 0xc1414c812d1261) (w 0x1e440418c0b149a 0x281c0b987a7003a 0x29f44e885d50152 0x13401281a10102)))) (q (q (q (w 0x144030806300ca 0x25c43d74083809e 0x20c3cb8bf114be 0x20453e89d10baa) (w 0x940d080a90f26 0x1840318065009a 0x20604e804f00a2 0x2a43c9893f0f2d)) (q (w 0x19402686bb0a1a 0x13c028806100c6 0x29f44b789d08107 0x940d083870666) (w 0x1840318065009a 0x20c3d7804f00a2 0x2160b987a70102 0xd5c32281690061))) (q (q (w 0x940df827702c2 0xbe400e87910ac2 0x73c3cd40319282 0xa4c26083d7091a) (w 0x17fc1648683110e 0x1e9c04180310baa 0x1e8c0dd81bf02e6 0x20435d8085128e)) (q (w 0x1840318065009a 0x1e440d0804f00a2 0xc60878025003a 0x3143cf8db90f19) (w 0xc6c15d830101ca 0x20c05487930062 0x2040b987a704ee 0x743c881a1013a))))) (q (q (q (q (w 0x2f4c3c84025804a 0x7601287a9003a 0x1ea402b84ed0f5d 0x14400e8a7d004a) (w 0x18c0278065009a 0x8e43d3815d00c2 0x1ea400e87370f36 0x1cdc0864031804a)) (q (w 0x1eac01287a9003a 0x198c151401d8062 0x70463f88d317fe 0xabc57b4025850e) (w 0x31c46086870076 0x862018c01d08ea 0xb2463a404d89d2 0x1f4a028c9bf009f))) (q (q (w 0x19cc4d084b31b5e 0x9c18a87dd05f2 0x18e25487d080c3 0x214c386885710d5) (w 0x23040458bc50d46 0x2c943ec89a10ce6 0x12cc3e9817108fa 0x1cd41d684bd0976)) (q (w 0x8c3ef866f0f96 0x9c572801d00c6 0x1f645e887d680cb 0x21c0c785cb1516) (w 0x1943ee865f0542 0x59a030c02700c2 0xd54134800b02b2 0x31ac229817106b6)))) (q (q (q (w 0x1944013808700be 0x8b418e406588b2 0x20e33b808186b6 0x1f32032c0650861) (w 0x2160138289120a 0x8c59980630fb9 0x1f4c3e580850fbe 0x186013806100ca)) (q (w 0x1841668b330fe1 0x5c46a1808280c7 0x5c4013808080cb 0x31ac22c84308107) (w 0x6d2041c083010b 0x21e33788e90046 0x4bc3ca81ab0551 0xf24282409d96c2))) (q (q (w 0xe0c1eb897e8153 0x14342ec80e58b06 0x166c1a887eb18d6 0x72c1288cab0496) (w 0xa2c32b86550ab6 0x9c2d8828d0742 0x39463540eb8fda 0x93c3f583510a1a)) (q (w 0x1fb42d88b8f04b6 0xa2424040e58baa 0x3e40ac80a881ff 0xd4452e81a3068e) (w 0x3944f280ff04be 0x2743f980eb0baa 0x20c04383750b62 0xa3432b86550fda)))))) (q (q (q (q (q (w 0xa240318061059a 0x2c9423e8171004e 0x18c67d817108fa 0xd52031c061059a) (w 0x5c4186833b010a 0x20e23e81710a02 0x141a042c47d0dbd 0x35140ac82a90852)) (q (w 0x204114831d06aa 0x31ac22c85068103 0x11f40b880270102 0x1843108085059a) (w 0x20459287ec8103 0x184166847d02e2 0xec04580448103 0x7457289751182))) (q (q (w 0xc5404083d0810b 0x1faa043c061059a 0x2e40c78bd11516 0x27632f89110542) (w 0x1fc404e8d430fd9 0x2043f380870966 0x18603082cd00c6 0xc5432f802700c9)) (q (w 0x19651283d080c7 0x214c040cadd10d5 0x130437a843b14de 0xeb404284d709b2) (w 0x2c943f6873901b2 0x2b9400e847d02e2 0x8c3f984bd0976 0x28943f880270f96)))) (q (q (q (w 0x28943f881b500ca 0x31c094834480cb 0x34ac42084750ce6 0x9c3ef801b108e) (w 0x745728daf0982 0x275c1248350810b 0x32c23a4087865e 0x21c1a887cd04be)) (q (w 0x3084339409d8636 0x1a1c04e82f90602 0x18401380851466 0x2e9c01e84c100ca) (w 0x2c6d7847d02e2 0x275a042c4dd09c2 0x2a6180832f0412 0x91c4268a331006))) (q (q (w 0x2c6d78085012e 0x19426084dd09c2 0x28cc04e8686810b 0x1a045418350812f) (w 0x9242e7409d8636 0x98c12e40cb84be 0x168c339862d0252 0x1474065835119d6)) (q (w 0x2b8c2ea87fb0ffa 0x10c04e8685114e 0x230425d86a30e1a 0x200c3e687ff138e) (w 0x27600e8ae5046e 0xb7417281210129 0x17c0c082130b02 0x2e436686e30c96))))) (q (q (q (q (w 0x231c07a86b300d2 0x217439d8095817a 0x9f45398bf10642 0x8dc2458097013a) (w 0x745728c6b010e 0x20145978840812f 0xeb404b884d0036 0x21c48984f1004e)) (q (w 0x5c423e831718d6 0x18403b8ba7007a 0xc5c6358b1500ca 0xf623e8171010a) (w 0x29e428d8129167d 0x12ec3258ad70ce6 0x6c4238d2b1082 0x2b9413e875f109a))) (q (q (w 0x25442e401b803a 0x29cc5a6832117e2 0x2b94245827d0036 0x12f4040401b803a) (w 0x1a8c429870d0086 0x1ffc5e288c10976 0x200c402873d0f9a 0x6e572801d0036)) (q (w 0x4dc00d82890821 0x114c27f401b98d6 0xeb401e801b0016 0x13c40328061004e) (w 0xc5c6358b151226 0x6e23e8171010a 0xf65398b8d0fed 0x22d44e384cf0061)))) (q (q (q (w 0x10c56d408195ca 0x16c435c87090d5a 0x207425d84bd178a 0x230404087d11042) (w 0x2b9400e89c7116a 0x9c1d68b2503aa 0x6c0b884f100ca 0x6f200dc06308fa)) (q (w 0x1c543fb4063862a 0x6f432f8a331362 0x2c541a1408194c2 0x19403180811046) (w 0x79c09540638036 0xa7c144828b051a 0x2b8c51386868103 0x12c425a858e810b))) (q (q (w 0x21e4148a271182 0x2562ec84f312b5 0x189438483ff0085 0x2543e988c1027e) (w 0xc9c19480870bb2 0xeb433e85a3010a 0x197c032831f01b2 0x9c6a1801b062a)) (q (w 0xc2042c01d15ca 0x8f441380c9098a 0x19418f80850ea2 0x197c18c8ae50036) (w 0x17540bb8c68810b 0xec342800b0982 0x275c35c831b065e 0x2cc6b786c50822))))))))) (q (q (q (q (q (q (q (q (w 0x193c326828104fa 0x2b9400e81270ca2 0x11dc3b7839c810f 0x1bf40598001018e) (w 0x2d3435c86a30d8a 0x49c14f8db1010e 0x2b9446089c70156 0x31c57f4001803a)) (q (w 0x1bf434f850b010f 0x192c1b086a310a6 0x23044e388b5169a 0x1af204ac01d15ca) (w 0x25e00e8ae5168a 0xec00584c11439 0x35bc2088097046e 0x4237809504fa))) (q (q (w 0x271c45a864f0ca2 0x223c11940019182 0x1a1426083ef0baa 0x8dc193803b0016) (w 0x9f46b78411012e 0xeb4237809504f6 0x25646089c7116a 0x25405580810545)) (q (w 0x1272000c3ad0002 0x28cc16f84c101fa 0xfa46b7827d0642 0x417c8c6b0602) (w 0x2cc04b846e8003 0x1a142f587590d8a 0x74572828101b2 0x1b14059804a8103)))) (q (q (q (w 0xabc35c885308ee 0x22d425e8081064e 0xa0413f89c701b2 0x11d2040c01d15ca) (w 0x25626288d7055e 0x230404a80811059 0x21c00140819aea 0x144c35186bd0dfa)) (q (w 0x192c46088b50a36 0x745728b4d138e 0x46ba808114f2 0x3641d6831f010a) (w 0x6c0328061004e 0xc042a4400180c6 0x18612481428037 0x4c00880b518e5))) (q (q (w 0x28141a9816504ea 0xc0445883330036 0x20c0de401b8046 0x651280010046) (w 0x18e2b3851d0b4d 0xdc2032c8971001 0xb84299408182a6 0x1f62041c06f19c2)) (q (w 0x1ab2042c7d51636 0x744354087803a 0x25e00e86b0812b 0x1ad2029c01d00a5) (w 0x74350409d803a 0x2b9400e80688197 0x2b9400e86a280d3 0x7457286b881cb))))) (q (q (q (q (w 0x2b9400e86bc81d7 0x2b9400e885281f3 0x3fe572869881fb 0x1a72001cae50005) (w 0x2b944c1410b95ca 0x745728a6c821b 0x2b9400e8aba821f 0x49e572869e8243)) (q (w 0x2be2095c01d1651 0x743a9412d95ca 0x2b94256413595ca 0x743ac4137803a) (w 0x2b945a0413f95ca 0x745728c588287 0x7457283b082bb 0x59e00e8b6282c3))) (q (q (w 0x30fa0b9c01d0e21 0x74132417595ca 0xbe00e802e82ef 0x606572801d0689) (w 0x2cfa0c4c01d0579 0x26aa0cbcae5003a 0x7459d41a3803a 0x7402241ab95ca)) (q (w 0x2b941c4404595ca 0x2b9402541ad803a 0x2b9400e81f68097 0x74572867a836b) (w 0x2b9400e86f28387 0x7457281fe8393 0x2b9400e80be8397 0x7600e8098817f)))) (q (q (q (w 0xaea018cae50061 0x11da04cc0c50596 0x3ac04341cf8256 0x14bc10f81a283a3) (w 0x21a0eac37f112a 0xa040e741df81fe 0xae4194832704fe 0x6a406282cb0132)) (q (w 0x78600180f8839f 0xb0a0f1c0650c95 0x2e5c58541e58d12 0x7e60758af083ef) (w 0x16820fec6bf01f9 0x21a0ffc51d0c12 0xa442a742038dfe 0x130424e8a608413))) (q (q (w 0x8661448b58841b 0x26dc02b83390111 0x1a3c20685988113 0x8ae4f58176844f) (w 0x208458d891d1039 0x8b60de8057035e 0x8b61168bd31031 0x6dc40c898b100d)) (q (w 0x228c18c88b90ade 0x6de11682390cb6 0x8b61d784f10379 0xaa118c5e101f9) (w 0x197418089df1b06 0x8b440b81b70512 0x11741a4800a8057 0x2062119c64308ae)))))) (q (q (q (q (q (w 0x6dc3e8822f0032 0xee44038d830f76 0x72a00cc22d102e 0x8b645f81b795d6) (w 0x208400c8235903a 0x3040d78745062a 0x19e441042398056 0x6bc3a288bf0396)) (q (w 0x197411c802b0182 0xac0d780c115d6 0xac00c881c8057 0x2cf40408bdc8033) (w 0x306a015c0571162 0x208200cc01900ae 0x6600c8081944a 0x34423a8b7b0015))) (q (q (w 0x11bc055844b017a 0x13446d7880706fe 0x1502068c01902e2 0xf463584250dca) (w 0x285c05e845708ba 0xc405584c10896 0x5c43a289c708de 0x201c1bf87d1059a)) (q (w 0x401ec019103e 0x207c41180d10fca 0x16942ba40d18032 0xe8c22a83d28397) (w 0x1a3430180048473 0x8c00c40058d22 0x91e26284c3035e 0x91c4124249904e)))) (q (q (q (w 0x92e2b28828848f 0x5a127cbbd0519 0x22241d481830772 0x14745de828d0542) (w 0x45200bc0070cba 0x92428683b91672 0x60e01181af0cba 0xa8408a818f152d)) (q (w 0x2ef400b828d0ac6 0x335432e84c10306 0x8c0d7824b1636 0xee434d8114802f) (w 0x92c124850d0b62 0x16c44ea8016822b 0x92c26084e714c2 0x139c5308007045e))) (q (q (w 0x91a003c1150982 0x6bc2608993000a 0x19fc2288a60800b 0x8c60d4005800a) (w 0x160028007035e 0x1022003c05701dd 0x139a00bc33900ae 0x2c7200bc0170112)) (q (w 0x14c386408984a2 0x3ac22440538086 0x24144164115919a 0x2c0c2394183909a) (w 0x213441b87371ace 0x9265e98247800e 0x21340e28a730181 0x1f7416580c5000e))))) (q (q (q (q (w 0x9263e387f10492 0x21341248b030bf1 0x11fc0de4249800e 0x302128c8cb0492) (w 0x11fc12881c50306 0x1c3f888cb0492 0x71c47982c08307 0x20b44a6851d0752)) (q (w 0x1cdc1178007109a 0x9266c18183050e 0x9243878aef0ed1 0x60c143865d05c2) (w 0x20da124c5270e6e 0x8bc67742519252 0x1c4268b0304a2 0x20fc12482e11026))) (q (q (w 0x6c428e809e800f 0x60c1438007048e 0x1c124819a800f 0xdec287852e800f) (w 0x1c603882f0813f 0x1e51283b9000d 0x137427084930019 0xdba006c4690a3a)) (q (w 0x43a02ccb9900b2 0x64c29b418385fa 0x1a1c08785270fa6 0x1445f84bd0976) (w 0x6bc2d8885b0e92 0x20a40e280c10046 0x66e2548018800b 0x114460d4005800a)))) (q (q (q (w 0x6c65608005800a 0x19bc0bf802b0681 0x158c412850b0362 0x1f9a015c00511fa) (w 0x158c0bf802b002e 0x1433788fd0ade 0x2464002c4b30362 0xae39b819a802f)) (q (w 0x265423241b1845e 0x1f8c2868b38845f 0x217417c822f0fd6 0x6c402b81af1a06) (w 0x1cdc45c80171b06 0x714060865d000a 0xa8402c828c802f 0x33a40cf4057853e))) (q (q (w 0x1964006871900ee 0x31ac18983e91af6 0xa8c37883a8801b 0x8a40b784f7049e) (w 0x232c6c1800d00ae 0x197439b88b9038a 0x5e1568016801b 0x66c0d88005001a)) (q (w 0x14740d88016800b 0x1401584a90032 0x147c05a8afc800b 0x2f0c5ec400d8a42) (w 0xe0018702802f 0x1092015c2771b71 0x15e22e84571916 0x1eec3fb82cf0c6d))))))) (q (q (q (q (q (q (w 0xc04196835480b3 0xb44547419b82e2 0x17c1f284388363 0xa7431e8a7b077a) (w 0x5bc0a441c59402 0x1a9c63588ad0296 0x2520a4c45708ba 0x8a625487450976)) (q (w 0x21c2113c2270d19 0x14003422f850e 0x1844309842e800b 0x52c1644007825e) (w 0x9dc1a988ad173e 0x52e175820e825f 0x74646084bb03a1 0x2ce23789630165))) (q (q (w 0x32415b814508e9 0x83e55084168193 0x65a123c8c101d5 0x926324850f0192) (w 0x18b431389f303f1 0x83c12480c90436 0x1eea0fcc5110c92 0x201c0fc82cf0002)) (q (w 0x1d1454b8cb90ce6 0x6440f84bb0b62 0x7e625e84b30556 0x19cc54c82f917c5) (w 0x50a124c5b1031e 0x9f4325852b09de 0x12f425d808702ce 0xaac3a280010f76)))) (q (q (q (w 0x6440f8249100e 0x14b4339424f843a 0x53461d880684a3 0x2cc4bd88190bea) (w 0x5ec04981a301fe 0x14a4237839f0c96 0x13c433782510b52 0x1c2c04386ff0b46)) (q (w 0x1d1406586c9012a 0x24e40e8673043e 0x32e285862f0385 0x207c16780270f75) (w 0xf3c0ba40ff8032 0x1eec0cd87e482f7 0x207c3e882d1059a 0x269c40e41c38032))) (q (q (w 0x201c456881906fe 0x9c0b883010e9e 0x5b2128cc1b0386 0x92454b416d812a) (w 0x22b440e82498b62 0x3fc40381710602 0x306c0e182510fca 0x12f410e816681ff)) (q (w 0x36942d888c30ce6 0x242c40e42518a16 0xcb43a7881904a2 0x1eec16787e50602) (w 0x6440f874501fe 0x3fe60d81c305aa 0x8a20e1c2fb0ce5 0x1bac1bf8963156e))))) (q (q (q (q (w 0x74c01382d3100e 0x1eec15580ff0fee 0x208c06882348453 0x1d143dd8229009a) (w 0x34607f87f71836 0x109c54b8063100d 0xf3c63f81a3066e 0x12f456b801d1032)) (q (w 0x1d1431085b10976 0x175403640638fa2 0x12ec00e881880db 0x191432185610b46) (w 0x3fc3fb874500da 0x208c3e882771836 0x207402b84e9003b 0x207c06882d100c6))) (q (q (w 0x3fc3fb8c1b0032 0x2bac075818880c7 0x4124880681a3 0x18c3f282cf0f76) (w 0x7207fc019103e 0x22b4635845d030a 0x1f440b880ff103a 0x1f9416782cd0f76)) (q (w 0x306c00c881f00c6 0x208c11a87f6803b 0x6f4026819b1b5e 0x263a031c66f0e8a) (w 0x39434189290b5e 0x285c0ed84c103a2 0x34440e809300ae 0x13441188c10116)))) (q (q (q (w 0x19cc3fb8817097a 0x1d1417c83010966 0x18c40384bb0fa2 0xd5207fc019003a) (w 0x207402b8a17187a 0x1fdc460808b01a2 0x5c4026819b1046 0x643378745037a)) (q (w 0x207a031c0ff00c6 0x5d202cc01900b2 0x24bc0b3837b0506 0x4a410e8381010e) (w 0x1b9c49d850d00de 0x93c33940ff8e8a 0x1f9440c88c30b62 0x3fc40d843f188e))) (q (q (w 0x22fc06840ff8102 0x6163a2832502eb 0x614463874501a1 0x136407f88230102) (w 0x3fc41181850d0e 0x53c3fb41858102 0x8740fc4189830a 0x1f94339812905fe)) (q (w 0x271c07586ef0b62 0x6243f28bc5117e 0x61404080ff1046 0x894260896081ff) (w 0x64c037418588be 0x28041fb881b02ce 0x19cc094818500be 0x9d404087450b46)))))) (q (q (q (q (q (w 0x3fc40e82770fa2 0x207c15580010f76 0x73c40c41858032 0x1d140c2863d0abe) (w 0x1eec22f82770fa2 0xaac000805905aa 0x6440f80ff103a 0x57c12386ce830b)) (q (w 0x69407180e10246 0x207c01f81b1018a 0xf43dd40e18032 0x1f440c2880701c2) (w 0x2074278825f04ee 0x20400e89c701fe 0x19cc22e8978807b 0x2952070c2f918d6))) (q (q (w 0x201c3e881238436 0x10042af856102ce 0x1d1444985371032 0x57e0948019103e) (w 0x57c10e84bb02cd 0x206a0afc1290e8a 0x19ca0c2c81914ea 0x191432185a302be)) (q (w 0x36e402c82d50f76 0x20407f881d01c2 0x59c10e812282bf 0x48e33984010252) (w 0x1b940ad878301c5 0x2a3409185a30466 0x1040a487d1007e 0x57c21d845f100e)))) (q (q (q (w 0x36e43dd805905aa 0x207c3a2803d01c2 0x2074040801d0032 0x61200cc2ab01fe) (w 0xd5201ec29d0592 0x1f4401e805982d2 0x2074342831b00da 0x1fdc180808101fe)) (q (w 0x6600c85d510ba 0x25434d821f0a65 0xf6384870b0286 0x11bc4b1814d015a) (w 0x1f443a2837f0976 0x2fa071c0630f76 0x24c0c88671013e 0x2adc0e440938e8a))) (q (q (w 0x76c03781d102ba 0x230425e84bb0126 0x1d1429c80e30186 0x1f4400e80ff09e2) (w 0x643f280630f76 0x12f40e840938102 0x1d5c0d387450186 0x1f9403187bb0fa2)) (q (w 0x24c40c80810032 0x2e44500881a80c7 0x22b440c831b02de 0x191407085611216) (w 0x18c13b806d0c86 0x20400c87e500ae 0x208a00cc0ff103a 0x3fc40e8019014a))))) (q (q (q (q (w 0x1b606a869a80c7 0x201c040850b00c6 0x207400c882300fe 0x1c40c406381fe) (w 0x18e00c882300c6 0x1a5419d826f1ad1 0x115c22e800b18d6 0x201c286806c80ff)) (q (w 0x17f404086450abe 0x4f403f8c471036 0x3fc40e80191046 0x10541a6850280db) (w 0x1fc036826f061a 0x6441185fd027a 0x1fda036c0ff103a 0x1fe18d833314be))) (q (q (w 0x2c842ea8cdd1035 0x25843dd40938d26 0x181413780e11b72 0x1fc04984c1061a) (w 0x1f4403688190352 0x208c27487e500c6 0x2074040801d0032 0xcbc2a0401981fe)) (q (w 0x106c10183dc803b 0x16142c3851907f6 0x56421b800a80c7 0xc6c571406d84b6) (w 0x3ac352816080ff 0x24e2d781c28103 0x6f2048c0910215 0x2efa00cca250032)))) (q (q (q (w 0x9040e4409f864e 0x30e29d8476817f 0x25c0d586c70165 0x3862928be0812f) (w 0x212a071c0c901f9 0x30440040ff835e 0x3632a800c8183 0x1c82091c0230031)) (q (w 0xa5c038413d81ca 0x50e011814e80e3 0x7120a7cb811059 0x56e22b84fd044a) (w 0x57e2878511032d 0x264c1108c7101d1 0x62074c0a50bee 0x1fc20b0c023094a))) (q (q (w 0x5840c2c83714c6 0x58607485f7126a 0x640b084a51005 0x269441240238046) (w 0x17dc49a80e90046 0x89a011cbdf014a 0x16fc05285f70c9a 0x20b2011c023176e)) (q (w 0x5c2a840298052 0x2960028576802f 0x20d2074c0050af1 0x143e24161800a) (w 0x64600284888313 0x21220cbc0051021 0x1442141a5800a 0x6be00287ee834f)))))))) (q (q (q (q (q (q (w 0x121a0d8c0051079 0x1441541c3800a 0x76e00287da839f 0x2eca0fcc0050905) (w 0x1450b4203800a 0x886002876a843f 0x90a113c0050561 0x140324229800a)) (q (w 0x78e00281e280cb 0x33c2002c005155d 0x211205bc05f016e 0x128400c423391ca) (w 0x90e24e8018846b 0x30a2123c4990031 0x364c060406d80da 0x58e01181628493))) (q (q (w 0x19aa102c51d0409 0x101c08d424f8a3a 0x7c62ff81f08237 0x30ba11cc55f0471) (w 0x7c0d14251866a 0x8601081aa803f 0x1420d1c4e90a69 0xbec0c140518abe)) (q (w 0x6ae24581bc8307 0x329205bc28d016d 0x1dc0cf41bd8cde 0x57e324815e80ef) (w 0x620cfc4690031 0xfc400c425d87d2 0x9861f1801884bf 0x62131c3ef0031)))) (q (q (q (w 0x138400c426589ba 0x9a624b801884cf 0x6208bc1170031 0xfac00c41118222) (w 0x46608c801884e3 0x62139c49b0031 0x122c0094019893e 0x4624580108027)) (q (w 0x20a097c561025d 0x71c12240838af6 0x14540d642458a42 0x3654636800c835b) (w 0x9e6290851f050e 0x28e10480a30589 0x62110c4630441 0x1a1213dc2471aae))) (q (q (w 0x2c2c5114281827e 0x4405a428b8532 0x278c2e440118026 0xbbc0738c3706a6) (w 0x5bc2804013865a 0x115c132850281cf 0x99c0b482268523 0xa560b482c88527)) (q (w 0x2ca14cc01d05e1 0x31c36386fb1622 0x11cc23a804501f2 0xa8e13282468167) (w 0xaa60cf82a784c6 0x1662156c261048d 0x136406842af84c6 0xe001835e8563))))) (q (q (q (q (w 0x812159c4a5039d 0x7a102c00b040e 0x14bc29b8511043a 0x23044e380fc840f) (w 0xaba15cc095056f 0x8c2157c51d0c12 0x2e5c03842318bc6 0x97c12e801d0016)) (q (w 0x1474070859904c6 0x4b43424071842e 0x812070cbc50d06 0x313400c824702a6) (w 0x1662096c2af04ba 0x462102c25f0a46 0x8160888205149a 0x7400581171189))) (q (q (w 0x85e18082af042e 0x171430d82550431 0x91c0a9899c84ab 0x9742cf41538032) (w 0x257c13d829e8577 0x7b42b68040857b 0xd342b941eb83d6 0x149459641ed82de)) (q (w 0x98c12342c38c9a 0x6e60dc8208858f 0xa8a050c0a104e5 0xc3c0ff420984e2) (w 0xf6c1ec81e085bb 0xb6614282d90b16 0x81610281170539 0xb7e37880bb13f9)))) (q (q (q (w 0x3e3f1800f0fd9 0x17c2093c1270c95 0xe040ea413d827a 0x3a20eac64904fe) (w 0x192c1fa81b303a6 0x258c25f41b3856a 0x258c22084be84ff 0x2a15ac37f076a)) (q (w 0xf3c04842e584ce 0x24656984751532 0x18b2082c50b0209 0x782173c4410806) (w 0x147408e41e186f6 0x2fe0a280be85d3 0x9ca029c3ff00a5 0x572175c11704ce))) (q (q (w 0x4d4298415d969a 0xb642be83db0956 0xa1416d8491158e 0xc8c286892f0506) (w 0x155c0f242d9864a 0x14c20f2c5e5099e 0x36c27a42db8326 0x244017804b022a)) (q (w 0x3f40e482850506 0x2a6c239864b0962 0xb6a017c03b0116 0x20ea025c50d0b5a) (w 0x2bd412340db946e 0x456519878f0982 0x29cc11880c7024d 0x9fa063c73b10ba)))))) (q (q (q (q (w 0xa141c0810b06f6 0xb1a093c6c10c92 0x9440358c8b05c6 0x1ae0e08c6d139e) (w 0x9fe3f6824b19b5 0xeda16dca33076d 0x1a6c3fa42ed9a36 0x9cc08b800a85e3)) (q (w 0x97c11a42f5858e 0xc1656c87e685ff 0x2b8a183c37f15dd 0x2ec139430985ae) (w 0x9ac16e81e6861b 0xf32135c51d1b62 0x9ae13582dd9916 0x2304188c0910241))) (q (q (w 0x5ac05c80fa862b 0x5a419b835881f7 0xc66114864a862f 0xb6626782d91431) (w 0xc7600e80590015 0xd418b854d0a85 0x157c13b81c1023a 0x9dc2b0891e8647)) (q (w 0x89414882e4864f 0x19c137805f02de 0x157c22f89d30616 0x742033c5f50a3a) (w 0x3240af41d18116 0x44450082048617 0x2e44120812a8223 0xba102c94f128e)))) (q (q (w 0x1d3c3f842419182 0x1c2194ca251006 0x289459140718bea 0x1d6c66b80308657) (w 0x2894416884d13e2 0x86c3848bc68063 0x271c46081d101d6 0x74210dcbc50ce6)) (w 0xcbe460805314de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(0,0x6482d8132079),(1,0x2d01380960450210088024004),(2,0xea07301fc0f006f),(3,17114652897),(4,69825095778335),(5,13825851550),(6,0x73838c150099),(7,0xf0075032016c036),(8,0x13c09c04d826412a05b),(9,0xea05e02ec16e0b2),(11,0x1dc0e807383881960c8),(12,0x69032813405a),(13,0xff07882ec150099),(14,13825990843),(15,0x9802c014009404401c),(16,0x450160088038012),(17,17114734827),(18,0x1e80e807382f016e0a9),(19,13490266265),(20,0xfc07001f00b6046),(21,0xf107082f0152099),(22,0x8400a0030009),(23,0x7f03801880c205e02700fc06c004),(24,0x7f03800f8037),(25,0x64026008a018),(26,0xf107703841920a9),(27,0xc205b828813e097),(28,0x3c01da0eb07382f0152099),(29,8523595823),(30,0x5440980490220070024004),(32,13423018121),(33,0x2a00600288138098048),(34,0x33017809c04801b00b803c018),(35,11275534473),(36,13423149193),(37,7181017129),(38,0xff07082dc150099),(39,0x3c41d00e7071032416e09e),(40,0x3c41ce0e206482dc164099),(41,0x1800a204e02400b0038004),(42,56631359135817),(43,0x7883841a20b7),(44,0x7082f817809f),(47,13691617436),(48,0x7802c41560a8),(49,0x6e03601ac0be05a01600a8038004),(50,0x5d02d80f0033),(51,0x1e20eb073838419205a),(52,0xca813805c01e),(53,0x75839c1a40b705902a413c05a),(54,0xf5074039c1be0bf),(55,8389484580),(56,0x1e20ec075839c17605a),(57,0x73833816e0a9),(58,0xf107382a414c0a4),(59,0xf007082f815009f),(62,0x7f83c41c20bb),(63,0x5f81fc0e206b),(64,0x70030013809204601700a003c018),(65,0x7e03200d6024),(66,0x1e00e605401fc0fa028),(67,0x18402600b0038004),(68,0x5b02ac1500a7),(69,1040415),(70,0xba051827813809b),(71,13020446739),(72,0x18902f0124076004),(73,68726657867821),(74,0x18902600b0038004),(75,0x13005802200e0060024004),(76,0x3e01b80a404c019),(77,0x1e80b20540288130097),(78,0x19502600b0038004),(79,69825901027375),(80,0x1c00d2067026812e05a),(81,0x1a60c205b82c814c098),(82,0x7483981900a8),(83,0x70833815c0a1),(84,15772115119),(87,0xfc07502a00da039),(89,0x1980bc04e02400b803c018),(90,0x610288132095),(91,0xf406603081580a2),(93,10403119253),(95,0xbe04e01f80e806c027),(96,12483231802),(97,0x6703180e006e016),(99,0x1fc0e203b01c00dc064004),(100,30790016974879),(101,0x1fc0fa0670160078038004),(102,0x7f82dc0c205b),(103,0xf107382dc1640a9),(104,0x1fc0fa07102700ec03c004),(105,0x7f838417c0ae),(106,15704498285),(107,0x5b028c13c097),(109,0xf007501c00d8044),(110,0xf107603841920a9),(111,0x3801b8080032014),(112,0x31007f03881b80a2037),(113,0x31004e01c00dc06402e),(114,0xcc813805c01e),(115,0x7083781b009d),(116,0x7803a41900a8),(117,0xc2813805c01e),(119,17114824928),(120,0x1fc0f005d02d80e006e),(124,0xc6013805c01e),(125,0x6c0274132088),(126,0xc4013805c01e),(127,17046683768),(128,0x3fc1e20e607002dc150098),(129,69826572542026),(130,7584145481),(131,14161313944),(132,10403119255),(133,0x1890210088024004),(134,0x9c02e0108078038018),(135,0x3f813809803f01d80b0038004),(136,0xf107582ec13605a),(137,0x5b81fc0b603f),(138,0xe7071034819007f02d00ec070037),(139,0x5d827c13605a),(140,0xc205d828813605a),(141,0xeb06683141860ba),(142,0xe7071032416e0a9),(144,0x18803f813807e03b),(145,2089050),(147,0xc481f00c005a01d80cc044004),(149,0x19c08e02e0110078024004),(150,0xec075839c1c40d206682e815805a),(151,0xf1076039c1780a9),(153,17114259622),(154,0x980420148094038012),(155,0xfe07d038816c076004),(156,53880298070055),(157,0x5f01c007c032008),(158,0x1c00de06a033013805c01e),(159,0x18503f81bc0d601e),(161,17114292407),(163,0xf107382a414c0a3),(164,0xf10708344152088),(165,0x3a81d00e707102b01560a2),(166,0xa801c00c004c0248110052019),(167,0xfc07001f00b6016),(169,0x1a40ca05d02cc13805a),(173,0x3c41d60e106f033c19209e),(174,0x7f03801a80cc03e01c00dc06401e),(175,0x3181300700370160078038004),(176,15436021862),(177,0xf1075839c15207e),(179,0x9803d01d00b0038004),(182,0xe0060026012408802c0140070030004),(185,0x1f00c005a02600b0038004),(186,0xfe07d03880ec03c004),(187,0x13006202e01600a0038004),(189,0x1850310108076004),(190,2089143),(191,0x1fc0fc07803981c0060),(192,0xfa07103580a4038012),(193,0x3f81f409c04c01f80f4076004),(194,0xfc07302d80f803b),(195,0xe106802800fe03e),(196,10201530392),(197,13825925270),(198,0x1d00e7071037c18c09e),(200,14564262040),(202,16443195450),(203,13422755912),(205,0x7082ec16e099),(207,14161297498),(209,0xff07882dc152098),(210,16912449656),(211,16107110512),(213,16913268827),(214,0x1c40ce06302d812406e004),(215,12214796342),(216,15704457322),(217,0x24c0f0077039c19003e01c00dc06402e),(218,0x7f02f812c08a03a01700b0056022),(219,0xfe07d0388138076004),(220,0x5b82a4146098),(222,0x7503800fa03c),(225,15034163352),(226,0xf107583781b20d0067832413c09c),(228,0x9c03f01d00d805c01e),(229,62129588461610),(230,0xfe07803a819007e),(231,15033368672),(232,0xfe07d01700b0038004),(234,0x9203701980a0038004),(236,0xd80500248110062029),(237,11275272232),(238,0x5b82c80f20490148090032014),(239,0x13008402c0110070024004),(240,0x13808a02e0110078024004),(241,0x5d02d80f0062),(242,0x16e0b203f81ac0ce05b),(243,0x7682a014a0a2),(244,69825901060143),(245,0x1e20b00548298148098),(246,0x3c41dc0eb070834017e0a1),(247,0xeb05e02ec14609a),(248,0xf1073838819e0c9),(249,0xf107402b4152088),(251,0xcc05d82c815e09a),(252,15034163400),(253,0x1f80f007501fc0f802a),(254,0xa5813805c01e),(255,0xeb073833c1940aa),(256,0x7a02f016e094),(257,0xfe07e03c01cc078),(258,0x1fc0d60670110078024004),(259,0xd804c02200f405001c),(260,0xe1069033c18605a),(262,0xfe070032813405f),(263,7584186447),(267,0xec075839c17605a),(268,12752216234),(269,0xfe07d03881b00c004c02400dc038004),(271,0x7083781a00c8),(272,15704457325),(273,0x1fc0bf05d02d815c097),(274,0x7083781a009d),(275,0xf10708378140098),(276,15704457315),(277,0x4c01c00dc06403101600a0038004),(278,0x7f03e81c4076004),(279,0xf4075839c1a40b7),(280,0x18803f81c40de01e),(281,0x1f80f007301fc0f805e),(282,0xde069032813405a),(284,0x1e20e706c033c192088),(285,0xbe05d02dc13809b),(286,0xea07001fc0d4016),(288,0x3f81c00c406102f00fc06c004),(289,0x6f032813405a),(290,0xe807382dc1640a3),(291,0x6f034819405a),(292,0xba05b02a0074039),(293,0x7803800e005f),(294,0xf1076039c19e0c9),(295,0xeb074039c15e0a9),(296,0x5b82c815e0a9),(297,0x1f80f007303200fe048),(298,0x1fc0f007783a819c0bb),(299,0x1e00ea06401fc0de048),(300,0xe706702dc16409e),(302,0x75833419605a),(303,0x75832c18605a),(304,0x67833419605a),(305,0x75833c19605a),(306,0x70837c19e05a),(307,0x70837c13e05a),(308,0x69832c13605a),(309,0x3ac1ce0b705902a014a099),(310,7248633929),(312,0x67832c18605a),(313,0x6f034813405a),(316,0x73838c16e099),(317,0xd206502e812a05a),(319,0x1e00e005d02d80fe070),(320,0x18503f81ac07c01e),(325,0x1d40bc05d82c814a09a),(326,1589427),(327,0x1fc0fc07803980f806f),(328,0xf1070833c14005a),(329,0xf1070827c13005a),(330,0xf1077839c1c20a1),(331,13020651699),(332,0xce05e02ec16409a),(333,0xf107703b01ce0a9),(334,0x7883bc1d609e),(335,12617810068),(337,0xe1069033c19405a),(339,0xeb070834819e05a),(340,0xeb070833c14405a),(342,0xde069033c19a05a),(343,0xec075839c19e05a),(344,0x1fc0fa07102f8138076004),(345,0x7001f40f005b),(346,0x5700f80710300168092008),(347,0xc401fc06e02e),(348,0x1fc09803701700b0038004),(349,0x1d80eb071033415405a),(350,0x7603ac1c40d206502f017405a),(353,0x1d60e305e02c81580a8),(355,0xeb06f034819e05a),(356,0x7883bc1ce09e),(364,0xfe06b02d80ec052004),(365,0x1740b604c01fc0bc037),(366,0xe706702dc164099),(367,0x3b41d40bc05d8270130095),(368,0x7e03200f8045),(369,0x6f831c15c097),(370,0xe106f833815c05a),(371,62127574949936),(372,0xeb073832416e0a9),(373,0xe106902ec13e05a),(374,0x1c00ba05b02600fe03a),(376,0xc805d01b00c403a),(377,0x5e02ec16e098),(378,0x1d60de06902ec15c05a),(379,0x1f80f007503980f806f),(383,0x1d60de069030c13405a),(386,0xe005b02600c005e),(387,1220681),(388,0xfe07103580f407602b),(389,0x31813007003701900b0038004),(390,0xde069026012a05a),(391,0xe7067832c16e0a3),(392,0x1fc0bc04e02480fc076004),(394,0xfe05e02480fc076004),(395,0x7082dc16009f),(396,15704457266),(398,0xe106702f01760ae),(399,17047486590),(401,0x1e20e7070832416e0a9),(403,0xf107382dc152088),(404,0xe705481f0074036),(405,15704490034),(407,0x7f03e81c40c004801600a4038004),(414,69825095720985),(415,15033909306),(430,0xf1075839c16e0a9),(433,0x1d80bc05802b41540a9),(434,0x28c0660318138090047),(435,0x14a03501880b404e0260118088043),(436,0x7e03200b6014),(437,0x6602a4138094),(438,0x1e20eb074039c19a0b0),(440,0x7783801be09e),(446,68726054035529),(448,802893),(450,0x61028812e095),(453,13691846853),(455,4899495958),(467,0x67032018e0c2),(475,0xba05b02600bc03a),(479,0x3a01ce0cf0668324188088),(480,0xfe05b02600fc05e),(481,0xea06401f40d8024),(487,483363),(495,0x14a035019c0c405a0270130088043),(508,0x14a02f8168096045),(524,0x7103781b009e030),(528,0x1fc0b605401f80f2039),(530,0x7883841980be),(538,0xff07082f816e0b1),(542,0x1e20ec074039c1c209e),(543,0x7f83ac1c20b7),(545,0x7883841a20bd),(546,0x1f80f007001f00a2049),(547,0xf1075839c1940aa),(560,0xe006883381980c8),(565,0x1fc0b604c01f80f2039),(578,0xf5074039c16e0a9),(583,0x1e00b604c01e40e0039),(611,6510010399),(612,69825901371471),(616,0x7882dc15e0a0),(628,0x7f83c41c20b7),(637,0x1e20ec075834016009e),(651,0xfe07502e816c07e),(674,0x1fc0ea07303800de060),(675,0x5f02c014009d),(682,0x1dc0e707103181520a5),(683,10134478939),(696,0xfe05b01f80ce03b),(697,0x1e20ee075834016009c),(725,876621),(731,68727060938797),(742,0x7e03c01da0ea),(755,0x1fc0fc07801f00ce03e),(791,69825901379663),(795,0x7f01d80e006e019),(818,0xf107082f8152099),(843,62127306285097),(845,7248560201),(851,0x78833017c0a9),(852,3252489),(853,3318025),(855,0xf107703a019a0b0),(864,3219805),(865,0xf105f02f01520a0),(876,8389410861),(880,95119098560648),(890,0xe106f0340192099),(895,3187019),(898,12483264570),(903,0x7382dc146098),(917,0x3b01d60e607102a014e0a2),(925,0x7f01c00dc06401f),(935,0x7382ec16e0a9),(939,68726389317673),(946,0x3c41ce0e10648318188088),(951,843826),(952,0xbe05e02c013e099),(960,0x3c01dc0eb07102c415c0a8),(965,0xee074039c18c0c3),(982,69825901322313),(985,0xb605402600f2039),(991,0x1e00e604c01fc0fa018),(999,0x7f03200fc045),(1069,0x7003200c0045),(1070,69826370822199),(1071,12752216218),(1082,7248560195),(1094,69826572541994),(1095,0xee07583281760a3),(1103,6913015887),(1106,6912770084),(1110,0x7882f01520a0),(1111,12752183446),(1112,17114292378),(1114,5),(1117,12550856854),(1119,8523751503),(1120,1040463),(1121,68727060881444),(1123,8523472958),(1128,0x6702fc14e09e),(1131,8523620414),(1133,69826572509222),(1135,6912786470),(1139,17114259606),(1140,0x1fc0fc078039816c036),(1141,1884165),(1144,0x710308178092020),(1147,8389533756),(1148,60480321019977),(1154,69825498406967),(1157,0x7882f81780a9),(1163,0xf1074033c1960b0),(1168,0xe706482bc1520a4),(1171,0x7f82dc1600a0),(1172,6912983113),(1175,876594),(1182,0x7a02c80fa06b),(1187,69826169856038),(1194,0xee073831816e0a3),(1197,69826572542046),(1200,6308683801),(1201,557085),(1206,0x7503800fa06a),(1209,0xbe05e02ec16e0aa),(1216,69826169856094),(1219,6912811030),(1221,7382818889),(1231,0x5e02c014003f),(1238,15705358435),(1241,15906439365),(1247,0x5b82c813e099),(1251,8523276319),(1255,0xe705f02dc1640a9),(1256,7382818854),(1257,0x1e20ee07403841920b0),(1258,12684599404),(1260,0xeb05f02f01760a3),(1270,8523571270),(1271,69825498406943),(1273,0x6f01c00dc06402f),(1274,0x1f80ea03e01b80ce026),(1275,0x3fc1ce0e105f02dc14e09e),(1279,0x1d60be05e02ec1640ad),(1280,0x7883b41d609c),(1281,0xdf05e02ec16409f),(1292,8523571262),(1296,53880298102827),(1298,253),(1305,69825297080375),(1307,7248633924),(1310,0x7301f40d6044),(1311,0xfe07501f80fa044),(1314,0x1c40df069033c1880c3),(1317,0x1e20ee075838819409c),(1321,0xe006f8284138098),(1326,0xfe06782fc1740b6),(1330,12752183462),(1338,0x7f035819c06e029),(1343,69825297080351),(1346,0xf107583a01ce0c6),(1347,69826169520175),(1355,7248355364),(1356,598036),(1358,0x5d02b01560a7),(1361,0xfc07301f0092024),(1362,4899520520),(1364,8523669583),(1371,8389091373),(1372,0xfe06f0278124052019),(1380,0x71030817809201d),(1381,0x1fc0f007783a81be0ae),(1387,68727060521005),(1392,7181492274),(1393,69826572542014),(1395,7584178249),(1397,69826572148783),(1402,13624737991),(1408,0x7082f8178099),(1411,0xf1070836019a0a0),(1412,69826572410959),(1417,0x3801b80c805e016),(1429,0x7e03b41d409d),(1431,7181131831),(1434,53332421304345),(1445,0xfc07501f0076037),(1448,69826572460111),(1449,0x1c40dc05001c00dc06402f),(1451,8523726939),(1459,884741),(1464,6577119251),(1474,1826967),(1480,69826169856062),(1483,13691756731),(1484,0x618270130095),(1487,0xf107703b01d00a9),(1488,12550856861),(1505,0xe8073838819e0cb),(1506,69826572116015),(1509,16040583295),(1511,8523669551),(1517,0xf405b82a0144094),(1522,0xe7071037c19e0a6),(1529,0xfe07e01f00c2016),(1536,0x1e00ee07103280fa06d),(1551,0x5d0270136097),(1552,0xf005d01f40da03a),(1553,0x1f80ba05b01fc0f803f),(1560,0x1d40bc05d82b014409a),(1563,0x5e02ec1640af),(1569,0x618278130097),(1570,0xbf05d02b01560a2),(1571,0x7f83ac1ce0e1),(1582,0xfe07801f80fa06d),(1585,0x5e029013a099),(1589,1671357),(1590,0xe705b82c8152096),(1593,0xbc05602a0144094),(1599,0x7382f816e0a9),(1601,0xff078839c1bc0be),(1605,13825990839),(1611,0xf1076034017e0af),(1614,0x1e20e707102dc1640a9),(1615,0x5e02ec16e09a),(1626,0xf107382a414c088),(1635,0x7f03800fc07d),(1638,0xfc07803a80f8044),(1639,0x7e03c01da09d),(1641,0xfc07803a80f8024),(1643,0xfe07e03800f805f),(1648,0x7e03a80f8063),(1649,0x5d0278136095),(1650,0xfe078039817403a),(1661,0x7002d80fa036),(1662,0x1d40e605401fc0de028),(1665,0x7803a80fa03c),(1668,0x1f80ea07301fc0f806f),(1677,0xe005d01fc0be03a),(1709,0x1fc0ea07302e816c07e),(1722,0x7e03a81c006a),(1723,0x7003200fa048),(1726,0x7e03c01c0070),(1730,0xe705f02dc1640af),(1738,0xc205b8288132097),(1741,0xf1070834415809c),(1746,8389410893),(1751,0x788384192099),(1752,11476992165),(1756,0x7082f0160099),(1758,0x7083781a009f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2474100 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc6190873b02b9 0x168c06a85f5173d 0xec09e433b8ac2 0x133c5ab88c10116) (w 0x168c03880d48683 0xfe40a281fc80e3 0x256c571823f0836 0x20fc66681fb0206)) (q (w 0x17ca0feca250c42 0x1c7c4f981770832 0x8ac3134343813a 0x28945a5422b8686) (w 0x1c1c1b3810a8687 0x4ac07280fd13da 0x1f72085c2850116 0x28942e6412b944a))) (q (q (w 0xd2651285d0868b 0x21321a6ca251025 0x28944164357944a 0xd7e512883686b7) (w 0x1f1a1b0ca251089 0x28940d24367944a 0xdbe51287f0834b 0x1d6a1b9ca25107d)) (q (w 0x28945954375944a 0xdee5128bf286f3 0x33321c3ca251845 0x28941014389944a) (w 0xe565128d088407 0x335a1ceca251af9 0x28946ba439f944a 0x5fe512817e8753)))) (q (q (q (w 0x2a8a1d5ca2511d1 0x289466943af944a 0xece5128ce08763 0xb821daca2513e9) (w 0x28941b442e1944a 0x94e512825286d3 0x179a1dcca250889 0x289417b43bb944a)) (q (w 0xa3e512828e85ef 0x7ea057ca25015d 0x289404141fb944a 0xef65128cce8107) (w 0x53a0d5ca250355 0x2894077414f944a 0x616512818481df 0x8ca014ca250051))) (q (q (w 0xcb44b94233944a 0x260405f8946878b 0xa5c14c40bf9722 0x44411a825f04c6) (w 0xa446458358852f 0xd7c494834c8533 0x151447c43c7873e 0xf264128809104e)) (q (w 0x2540bb80e10c55 0xf2e26c8a7e81c3 0xbae17582a70015 0x3862ed8bc501c1) (w 0x2520d6c1ad0c95 0xf365a880fd096e 0x7421e8c9f316a5 0xc9400443d3897a))))) (q (q (q (q (w 0xf5622986f48013 0xc0c4ff43d784ca 0xf6619c89ce8607 0x3ae57583cb01d5) (w 0xf6e2d184fb01a9 0xf6a1eec057062e 0xf8613b81491b7a 0x1b641f1cbcf07a5)) (q (w 0x1fec39e88050a16 0x1a1c26082c687cb 0x32a163c31b1916 0xf8a1f3c4bd0796) (w 0xf8e28586d911d6 0x5ec51e84a907bd 0x21c010889f0dfe 0x192c6d284bd050a))) (q (q (w 0x142c47586d9079e 0x714005417b87ca 0x140c10f822502d2 0x1304418805709fa) (w 0x1a1411b85eb1066 0x43c0e880d10d0e 0x230455b84bd0796 0x20e425d84b3104a)) (q (w 0x5ee1f2817b0e9a 0x192c063850d02b9 0x1fa44e3827d0642 0x5ec1f1874d0ff6) (w 0x20e42b8880482bb 0x42a0aec17b02ba 0xe040f4820503c2 0x142c31782850116)))) (q (q (q (w 0xdd4085c64b079e 0xd7c28583570e0a 0x176c2db415d82ba 0x10941488c8a82f7) (w 0x1faa02dc05b02de 0x1a1442e810f0126 0x99404682428127 0x97c15e416f80f2)) (q (w 0x74636c8166838b 0x5740f0c4a90245 0x65449e87fc83d3 0x5f60be8000840b) (w 0x8c0d1834306dd 0x404597836e844b 0x5f40118373044a 0xd6c02a81228203))) (q (q (w 0x5743828101069a 0xdca02ac1e906be 0xdbc13e802315c2 0x574382805509d2) (w 0x61202ac1e906be 0x1c140ae8123019a 0xed2066c1e906b6 0x6b2080c1a105ee)) (q (w 0x9c026417d84fa 0x10d449341a18002 0xdba0d6c1710672 0x6840d6834d02fa) (w 0x1c141b083750246 0x57402a81e906be 0x10fc080417d819a 0x192a080c35f0266)))))) (q (q (q (q (q (w 0xdbc062827d0186 0x3341b3835f0202 0x5f40ae80550e0a 0x9e4028405583d2) (w 0xbb44024051850e 0x1ef448287b48187 0xdc0c540cd8f92 0x2a140f8804f0742)) (q (w 0x157c14382450a3a 0x96242802482bb 0x8e40c581090141 0x67c17c8025008e) (w 0x91406a84a90ce6 0x1440e1855f050e 0x18dc67d40a182ba 0x406180cd063e))) (q (q (w 0x632050c0550142 0x78405040c385c6 0x62c0f3824c8143 0x914028809b0542) (w 0x1620bec55f050e 0x5f4326804f066e 0x157c06a867305f2 0x28402a832302ba)) (q (w 0x1662548066809f 0x5f601a82951159 0xefa0c6c19302cd 0x9d402f800b081e) (w 0x10f44e9837904de 0xa4a0d0c55f0592 0x5f402381a10952 0x16406a867305f2)))) (q (q (q (w 0x154050804f0002 0x15425482ae809f 0xe7457583d280b3 0xbec1eb80a1863e) (w 0x354681820516ce 0x15414382dd009e 0xb7402c84a90002 0x16602a8001050e)) (q (w 0x67c01b815705fd 0x361408481c70016 0xabc645818b14ca 0x1642548157850e) (w 0xf343f341c380aa 0x2b5c57583cb0c6e 0x4a417688b5019a 0xc7c13f85b10ce6))) (q (q (w 0x67c0cc8106819b 0x12ec25e821a820f 0x1ffc61087e103d3 0x7c602783ad100a) (w 0x7140cc819d016d 0x4b205bcc6b0542 0x17628e80b700ba 0x1fb205bc04f0199)) (q (w 0xf2c0ba87c30c6e 0x2541e880e2825b 0x83c25e805304fa 0x1fcc2d884bb15ae) (w 0x13c40f8812d108e 0x22d40e183ad016e 0x20a205bc059009e 0xc7c25287f9026e))))) (q (q (q (q (w 0x25b4184888c81c7 0x70e681833f073a 0x82012c5670049 0x36c49783cf050a) (w 0xcbc3eb40219076 0x2b8c16b806281b7 0x4a406d85d912b6 0xa14497406385f6)) (q (w 0x18c3ef88410302 0xbec05084f10042 0x4a417c8025040a 0x22d41d680d51a06) (w 0x15402780b7050e 0x7c409685168143 0x13c45a80cd09e2 0x12a405b80590142))) (q (q (w 0x98c327827a80b3 0x9ac16e82a1053e 0x98c0c540a1850e 0xa7c5cc827b070a) (w 0x28438781e7033e 0x168c08e867305f2 0x1641de80550a3a 0x2c4c07e40b7809e)) (q (w 0x31413e80950192 0x1f243f9820f0976 0x7c417d812d108e 0x22d409480cd09e2) (w 0x13c05b80010ce6 0x13c1a280590b46 0x13e0f084a900b2 0xa1c0ab82af05b9)))) (q (q (q (w 0x2de13e833080b3 0x452062c5f50535 0x66467d833f033e 0x9dc02a8c631b72) (w 0x5c22340c9809e 0x3240208cb5153a 0x31ac0628a010b86 0x158413b816306da)) (q (w 0x1542fa851d06ba 0x2ae409e40c9809e 0x1f8c3e587b5064a 0xb6c34386830076) (w 0x13c1db80550a72 0x2bd4044855a8077 0x14742cc859b00b2 0x13c02a80c90bea))) (q (q (w 0xb1c09883548113 0x3ec387819f18e6 0x48c02d81f9198e 0x31ac2e18a010092) (w 0x55406b40cd8b82 0x2e4079835518e6 0x2dc17640d782d6 0x39c02a853919f6)) (q (w 0x644310803b0982 0x4ec0af403b809e 0x12ec34d803f12c2 0x1f7c3e487f305f6) (w 0x19cc01d8805102a 0x35c08f804f116a 0x28042e18c6b019a 0x12404485a30b82))))))) (q (q (q (q (q (q (w 0x15ec02780550192 0xc4c0a9403b8246 0xfe146825f038a 0x2261e581750fd9) (w 0x75411540c9822a 0x16c456b84bd0976 0x32442388150fe6 0x14e401f805d032a)) (q (w 0x13c45a851d0af6 0x48c01d805500b2 0x23dc078403f83a6 0x156c15085d505f2) (w 0x540dd8199074e 0x48c3278657033e 0x13c157851d007e 0x5601d805500b2))) (q (q (w 0x12ec25e869702bd 0x1f8417887cd138e 0x20143ff87f51842 0x1fb201fc04f116a) (w 0x9f4063405d816e 0xf2c0ba805c818f 0x14bc13e830a80bb 0x12ec2d884bd0193)) (q (w 0x211c3e787f315ae 0x22d400a803f00ba 0x15ec02a853900b2 0x56091803b009e) (w 0xa1c63f833700d5 0x12ec1bf820680d7 0x19cc09487f5019b 0x1f3c25d820681af)))) (q (q (q (w 0x41c03580d700ba 0x15429c81d30072 0x4a417c8b670af6 0x13c00a85a30ce6) (w 0x5a035c1230076 0x79c14f827b0b1a 0x14741438245033e 0x1fcc25d80c881b7)) (q (w 0xfc02e82fb0f9e 0x4a403580e901b6 0x168c5b3867305f2 0x15ec02a8539002a) (w 0x56091803b009e 0x5201dcc2101ad 0x16c45b340158952 0x1ae1c081d0807f))) (q (q (w 0x19cc09487fd0a1a 0x1f5a064c0d516ce 0xa1c40687c103ba 0x36e05b87ea81af) (w 0x24e043813f0125 0x3546bb826d0751 0x3c63e78a3e81cf 0x87c133826504b1)) (q (w 0x366a08ac28700ae 0x99c079821f0172 0xa441aa800b02aa 0x36e40b8826f04ea) (w 0x12ec4608092823b 0x39c08a80db0796 0x2d9c02a86210a72 0x35433982fb05fa))))) (q (q (q (q (w 0x13c00a80f10192 0x33412b40938952 0xc6c63f40cd81aa 0x33442e8685001e) (w 0x2f0c151400f83a6 0x9140cf800d05ba 0x1fc06b40cd850e 0x26c055818f115e)) (q (w 0x1fe14382010542 0x42413982670185 0x9140cf88af1b0a 0x2f0c123409b850e) (w 0x193404d8c8b00da 0x9140cf80cd00fe 0x2b9c02e406d850e 0x3a4010806300da))) (q (q (w 0xbe402a8539001e 0xbec06a8b670252 0x70c2788d030192 0x24c00a804f039a) (w 0x1dc4fb40158952 0x52010c3390266 0x1a1c1e0401583c2 0x22d4071404f8636)) (q (w 0x21c087828080bb 0xe7c12088d680c7 0xdd4155815d0766 0x1b61ad862106ae) (w 0x1b403bc03106dd 0x48454380fc80db 0xa0c46083cb024e 0x19c1b983b30c96)))) (q (q (q (w 0xd5c1ba806d09e2 0x1fe251835a80db 0xc8c1b982d90255 0x2862043c37502ba) (w 0x1fc0438093870e 0xd5c382805500da 0xc5446b406d802a 0xd6c1ab8375073e)) (q (w 0x2da04dc34d010f 0x45405bc36f165e 0x18841ab85390136 0x4ac01e814c8187) (w 0xd9c02080ad064e 0xb841a6862106ea 0x4ac16c8340807b 0xa1c01e8279193a))) (q (q (w 0x129c31083750a72 0xb844b183690946 0x14e403680c3016e 0x18841ab870500aa) (w 0xe7c343403d802a 0x49c1b2864a80db 0x2b61ba837b08ee 0xc6c34382a9073d)) (q (w 0xb14457818b038e 0x3f437e80ad017a 0x22fc1e583cf01ca 0xa1c57583ad0a72) (w 0x1541b0835703fa 0x2b600a803d0e0a 0xdd405680c706dd 0xf41b083570e0a)))))) (q (q (q (q (q (w 0x44c50c40ad802a 0x2de056801506ae 0xecc0fd8a2115c5 0x24a061c36106e6) (w 0x541ab80ad016e 0xb1c11d80188127 0xa94635864f04ba 0x2a640c780ab053e)) (q (w 0x1642d183bd152e 0xd5c0fe80ad850e 0xf41b08093069a 0x24205bc055002a) (w 0x2407e8375099e 0xd3457580b71612 0x1c1401e83610126 0x6ca004c01506ae))) (q (q (w 0x231c2ea80690dba 0xe1c13e885d0e76 0x154575800906de 0xd8404983570e0a) (w 0x53a004c015007a 0x239c010803d817a 0x2e1464140218246 0x82048c33911ce)) (q (w 0x86048828707b2 0xdbc13e80230655 0x1c1402a80090042 0x2cd41ad4023802a) (w 0x48c0008c4706ce 0x9f432583b306de 0x154004802106de 0x23c2048c0150e0a)))) (q (q (q (w 0x131c1c983d1021a 0xee459a84c31592 0xd84623835b0052 0x48c1a6864b0766) (w 0xdbc13e80230122 0x5438280550042 0x2ac1b440098012 0x1ef200ac17101e6)) (q (w 0x1ef2010c7d305a2 0x1f9a011c7e7059e 0xf9a014c7d3059a 0x20bc3fc8749156e) (w 0x32a02ac4b3104a 0xb3c3f04091956e 0xc341b540938f6e 0xd4a05bc05b055a))) (q (q (w 0x1f22063c6451796 0xa62064c7df05a2 0x31a065c27702e2 0x2da063c67305f2) (w 0x27544858c8b04ca 0x9dc1ee80cb020e 0x356a05bc4a900aa 0xd1c64b8a010d0e)) (q (w 0x117410f84c104ce 0xac18d831318d6 0x2dc02a80010cca 0xf8413383da8197) (w 0x168c06e80410292 0x26b429840cd84ee 0x96c0f581ed031e 0x5a452e834711a2))))) (q (q (q (q (w 0x19cc17c88ad1216 0x2dc13b80410292 0x35e02a80cb019a 0x22b452e825b014d) (w 0x31a053cc6b0d4e 0x33406b845f0ada 0x15400480cb08d6 0x2de25480b704ee)) (q (w 0x140c065c26505c9 0x33602b817109a2 0xf3c1688285012d 0x81467e86d90c96) (w 0x1a14065815b135a 0x12ec18d83351916 0x19cc09482f906a6 0xa1c00483dd062e))) (q (q (w 0x2ec639409791d6 0x2c130824302de 0x17c1138293069e 0x16c13782750196) (w 0x32404b80d7819a 0x2405b8055019a 0x2941ee80c6812f 0x32404b80d700ae)) (q (w 0x2dc02a8009019a 0x474221821e812f 0x61a052c26f0196 0xd64635831b08ba) (w 0x124063c0a51b72 0x1ecc210800102e2 0x2dc02a8009012e 0x25e6d8829e80ab)))) (q (q (q (w 0x235a02ac4a900a9 0xd6c264839f005e 0xaac1ab8375005f 0x36bc1af850b0002) (w 0x1541e380b78c42 0x36c3d680cc81b7 0xd7c05b834d06ae 0x154382818500aa)) (q (w 0xdd4310802e816f 0xd9c28582cf06ae 0x1541af8009016e 0xa141418002805f) (w 0xe325852f0b06 0x142c239839b0732 0x135c43a800281b7 0x794285800381b6))) (q (q (w 0x168c2ea829d06e6 0xbc18b80dd006a 0x9dc1ab870506ea 0x4ac167836f050e) (w 0x2405b836705a2 0x15ca06dc05506be 0x130410f40dd853a 0x15c1a6835f1252)) (q (w 0xb3c1b780db005e 0x2402a80b706ce 0x4ac1688366805f 0x2de14380ce80ab) (w 0xfdc10281830379 0xddc4d9838b00b2 0xe94209828704e2 0x22bc0e38d95033e)))))))) (q (q (q (q (q (q (q (w 0xb7413c831b14ca 0x9c410640cf850e 0x8d206dc0b519c6 0x3dc6ca8c1f04e2) (w 0xa1c4df82dd01b6 0x83206dc4c101f6 0x26fc06d830f011a 0x7e407d828705ba)) (q (w 0x23605b80510092 0x24f41878a4b0751 0x1a1c046864f033e 0x3ec45a84a9019e) (w 0xb740fc80490bfe 0x2dc143805104f2 0x12cc010408d805e 0x2dc004808d019f))) (q (q (w 0x14404d408d805e 0x24046870500aa 0x23618f802f016e 0x5204dc3110d0d) (w 0xecc34d40db8aae 0x193c522811b015e 0xafc5ed8d95084a 0x87c1718be512aa)) (q (w 0x15c00a846f0156 0x1ec05b804904f2 0x33414382dd0bfe 0x144170834d0012) (w 0xbc04680cd0952 0xe0c1d08764802b 0xcdc0c58425006e 0x1e60ae81a100f2)))) (q (q (q (w 0x15403c84a90229 0x2dc00a870f008e 0x560178009011a 0x28da046c1bb028d) (w 0xd9a071c8410f9e 0xdba072c36f059e 0x392073c12b059a 0x2400a80230966)) (q (w 0x1b2079c0150002 0x88a036c357070e 0x5ac2a380f5049e 0x15840628a010172) (w 0xd8c02f40c584ee 0x297410886c302d6 0x9dc320846100f6 0x286428b405f98d6))) (q (q (w 0xc6c0ac81510486 0x6fc1aa8347002e 0x2d403a80ed0a3e 0xd241b5819d03e6) (w 0x1584635805f06f2 0x3cc0fc80c5011a 0x1aba00bc02f002a 0x5c01782770ac2)) (q (w 0x1dc417c81bc802f 0x175416486850636 0x31406a80e3002e 0x3cc036827703f2) (w 0x1f8a00bc015005e 0x12cc011405f859e 0x2400a806d002e 0xb240ac821e802f))))) (q (q (q (q (w 0xac635845d0d5e 0x9dc2b080270cca 0xcec4ea817c8047 0x5a40c88b0680eb) (w 0x52432282c9014e 0x8c07280750082 0x242b08277002e 0x33ea00bc015005e)) (q (w 0xa421080e7120a 0x5400482490053 0x12a4063402f802e 0x5c4024842101ce) (w 0x5c3d98001005e 0x8ca00ac0150012 0xc7c0bf84c50966 0x1a2017c015002f))) (q (q (w 0x346c1258aeb0796 0x36416986ed0d0e 0xc6c15581d30012 0xc7c039841318fe) (w 0x8f2034c015005e 0x28640cf8ae3058e 0x1a4343870f0496 0x31fc636831b017a)) (q (w 0xbc00a831f050e 0x231c158824a805f 0x33ec45a83211466 0x54036831f067e) (w 0x414423402f805e 0x20ca034c839102a 0x23041e580d10122 0xf3c00f406d91d6)))) (q (q (q (w 0x230c28584bb0db2 0x12f40368839108e 0x1d6285810a803f 0x23ac00f835f06ae) (w 0x7e0e9801519ca 0x19ca048c2531029 0xdfc2d880a7840e 0x2205ac8330976)) (q (w 0x2a9440740938126 0x17542ad838d01d6 0x2b5c04a40c58d0a 0x31442384bd0976) (w 0x31e00a88b50076 0x31c38280c506ad 0x1bac37686ab005a 0x9c13c82d30dd2))) (q (q (w 0x74c00a800901b2 0x31fc18d81c10556 0x31600f80730826 0xd2c2ac8acb0a05) (w 0x942b383a308a6 0x94403981c105d2 0x77a012cc7f050e 0x12ec1e784bd071e)) (q (w 0x31e45a880f156e 0xa9c68184bd001d 0x2f403980c7026e 0x28c45a81d30076) (w 0x31b4621808f0382 0x6e463f8337050e 0x7c00a802f004a 0x98c0ff400f818a)))))) (q (q (q (q (q (w 0x311400780f10952 0x1b840398c7f0372 0xbc01281c10082 0x3e00a801f018a) (w 0xd341c48a190159 0x94007835705c2 0xbc00a8c7f0636 0x12f40b6400f803e)) (q (w 0x203c1bf84bb156e 0x1bb415b82d2803f 0x12ec25e809d012a 0x22d400f8ad715d6) (w 0x16c425d80a6803f 0x7c3e78847097a 0x9600a80090076 0x1b04354802d0569))) (q (q (w 0x21745e2823101f2 0x1a1c46084cf09b2 0xdbc1c38361069a 0x9c012870506ae) (w 0x13c40e9801501b2 0xca012c00f005e 0x12ec103837f00be 0x3942d88673097a)) (q (w 0x1784021402d891e 0x254313862d0e16 0xbec5b38aeb02ee 0xeb433984bd0976) (w 0x24c247802d0b62 0x3c012846b01ca 0x240e9802f09e2 0xb44042400f802a)))) (q (q (q (w 0x282012c0550f7e 0x1824600867305f2 0xc7c02e81c304c6 0xa1c00b82dd001a) (w 0x5419f800f0052 0x2bac022400d8012 0xd841cf808713de 0xb74209800d06b6)) (q (w 0xaac14380170a72 0x3c00480d90052 0x3600a833f063e 0x2400680cf00a9) (w 0x12f4036400d801e 0xa403a835e8053 0x227c029862c8053 0x142c3ab85b103ae))) (q (q (w 0x211c25e81051186 0xa41ab88390fbe 0x540048ce5116a 0xa600684f1001e) (w 0x22c03180ad1075 0x203c25e84bb156e 0xb600a88b50ffe 0xa1c0ca822f0409)) (q (w 0x67c01681b7005f 0x104c1eb80e9048a 0x22d4014828705ba 0x12a40068015001e) (w 0xef40b782a8805b 0x2ca019c05904c6 0xf2c01984cf0136 0x1c141b080c315d6))))) (q (q (q (q (w 0x36400a802d06ea 0xb74209800d0a72 0x3c2016c029050e 0x12a4065803307aa) (w 0xb7403d802d06ae 0xa40068015050e 0xb3439c80888053 0x10840738001003e)) (q (w 0x2406c80290492 0x342788015001e 0x1f0c16887d8803f 0x22d420981b68053) (w 0x4240658272805b 0xb4645818b1b0a 0x1c3c0cf802f0052 0x1ecc01282870952))) (q (q (w 0x3400f80c900aa 0x3600780150012 0x48c0d684a9029d 0x3e00688e7017a) (w 0x53a00ac1e10019 0x239c05e81230202 0x68c14383d9002a 0xcaa007c00d001e)) (q (w 0x1fc3b7835f188e 0x54382836f04fa 0x3e007800d0246 0x39c473804d0079) (w 0x340918009002a 0x12940104015801e 0x5400680550246 0xd4a00fc009001e)))) (q (q (q (w 0x10fc21a80af13aa 0x1ecc19c8055003e 0x340078009002a 0x44425983c88013) (w 0x50c1e384a9193e 0x9c180802b0e9e 0x130414b400d8012 0x331c18d819f0d0e)) (q (w 0xc04088885f03de 0x216c103400f8012 0x35425984bd0976 0x12a40074015837a) (w 0x560e98015001f 0x9dc180833306a5 0x7c00a8076803f 0xc04013802b001a))) (q (q (w 0x4a40e8400d8012 0x3544d686730702 0x56475800905aa 0x2804161872b0581) (w 0x14400a830313b2 0xa24000832d1742 0x7e004800d0602 0x143436c837d02cd)) (q (w 0x2d9c6bb812912da 0x3c010c0d5037a 0x292012c00905aa 0x1240128db90952) (w 0x3400d8301003e 0x17bc0e4401f8012 0x11d434186870282 0x66c1cf835f1552))))))) (q (q (q (q (q (q (w 0xb5400082ab00a2 0x96004801b06ae 0x4440188c9f06dd 0xa7a014c0090602) (w 0xdcc041818f060e 0x2418081ab0052 0x36c052402d869a 0x94024802d1b72)) (q (w 0x3400d801f06ae 0x85a006c0090602 0x5a00dc3010072 0x12a400d401f801a) (w 0x2416a8021003e 0x38200fc00d004e 0xeac04f808102f6 0xe5c4c380bd1176))) (q (q (w 0x12f404584bb016a 0x24447580691182 0x13c40e980d90036 0x9c0068009003e) (w 0x59c10e83c2803f 0x340c5b384bd0976 0x2416a801f01aa 0x784254800d004e)) (q (w 0xd7c147898a803f 0x6e013834d0036 0x16d4012cbc50571 0x63c1d78a970652) (w 0xda44b180ab053e 0xd5c1c4801b094e 0xd841ba830105aa 0x7c1a682e1001a)))) (q (q (q (w 0x1fa00dc009004e 0x6c09183331602 0x6e0048301003e 0xcb41a980610789) (w 0x12cc0bf401f8602 0x59c0c987d2805b 0x2d9c2598a970252 0xb410b85a30ce6)) (q (w 0x12a400482d50976 0x7c00080211aee 0x3400d800905aa 0x203c2d881e88043) (w 0x13c440a87410fc6 0x2dc41c88134805b 0x6a428588a511be 0x63454b402f86fe))) (q (q (w 0x20cc10b85a30ce6 0xb543ec87ed005e 0x81a017c4bb0012 0x19cc54b8039831a) (w 0x2416a802f0b62 0xf0a017c4bb06fe 0xbc06a8d030072 0xdfc00482d5097a)) (q (w 0xfc3aa402f8976 0xe4017802c8073 0x24010819b0002 0x86254800d0036) (w 0xd4405c81650021 0x8646d88061053e 0xc0409188b10666 0x8400f80768023))))) (q (q (q (q (w 0x24006801b0022 0x11040ec82e6803f 0x258c0b9402d8b66 0x1a5c2788375005a) (w 0x4170834d06c2 0x84095801f0336 0x24006801b0022 0x258c34b8024805b)) (q (w 0xdbc1a682e1094e 0xb400f819b0002 0xdd4095836106ae 0x3400d80110042) (w 0x170415d40018012 0x82c0f78525172e 0x9740fb400d8222 0x460cf801905d6))) (q (q (w 0x2416a8b6700d5 0x664b6850d0252 0xa24088800d0021 0x217c260804e8023) (w 0x41c0888297193e 0x6e00480010602 0x41c00d82eb002d 0x2405480010952)) (q (w 0x26200dc1e1002a 0x1f7c41c87c90352 0x32c18d868719f6 0xa5c64f885f0982) (w 0x400d83010152 0x24006819f0222 0x1754447400d8952 0x7bc18d82690d0a)))) (q (q (q (w 0xc04175819f13b2 0x3400b80090152 0x12ec0b38672802f 0x1f7c41c8c5d0eae) (w 0x23ac00482d5002e 0x12a4006801b097a 0x42006c1e1002a 0x3e004800f0952)) (q (w 0x154c1d288d10431 0xb2428f878b0296 0x84c61881170232 0x23425484bb02ce) (w 0x2418082d50ac2 0x354339812916ce 0x643394015801a 0xf0a00bc00f01aa))) (q (q (w 0x12ec0b3821d0342 0x2416a80170526 0x354339812916ce 0x3c00a8047001a) (w 0x267a007c4a90002 0xdc452986870f02 0xbd41de84c11406 0x414480a9042e)) (q (w 0xc1200ac51d0012 0x12cc17a82eb0982 0x5e00480010152 0x1bc41d821b0fd5) (w 0x4a406a8039152e 0x340c10e84bb0966 0xc0400082f28033 0x7fc00e401b8012)))))) (q (q (q (q (q (w 0x82c0f789d904d2 0x5c00fc301033e 0x12a4004800d0036 0xf1405d8096801b) (w 0x5e0008009193e 0x87403780191081 0x2416a84bb02ce 0x340c00d81290072)) (q (w 0x1aba006c00f001a 0x30dc18e836b0bfe 0x4bc13b837905be 0xc0400082890ac2) (w 0x784006400f8012 0x6619e836e801b 0x341ad84a30051 0x5c196890a8037))) (q (q (w 0x64010c0090602 0x41b3801b0022 0x6e004800d06ae 0x236c5e781390391) (w 0xeec29f8145083e 0xb541b08233051e 0xd7c28583570012 0x4e405f4025801a)) (q (w 0xb5431789d11722 0x3428583570012 0x6c1b98357072a 0x96006835f004a) (w 0x7c00a80310651 0xd5c16a835b0946 0x6c00480250602 0x7c1754015801a)))) (q (q (q (w 0x1d3c00b401b8152 0x6400bc0090602 0x41b380150036 0x94004800d06ae) (w 0x9400b8076802b 0x2c406f4019801a 0xd9c1ba8173024a 0x4ac2d5804b0002)) (q (w 0x5c007836f01ca 0x13c400683730002 0x419e8366801f 0x841b74017801a) (w 0xd5c00c800f002e 0x3e0068015004a 0x8fc10a81790369 0x7ec081895b15c6))) (q (q (w 0x3c1b083b10712 0x2416a801506e6 0xd6a007c00d06ae 0xdbc0918b3500fa) (w 0xd9c004800f0286 0x3ba000c001001a 0xccc1b980a901a6 0xbbc0fa81cb0012)) (q (w 0x2414483010666 0x41b0800f06be 0x1c0774001801a 0x694000c00f0002) (w 0x3625981ce8013 0x35a007c0090002 0x16c14980dd04ee 0xa00ac0cd00ae))))) (q (q (q (q (w 0x540d88221000a 0x3c0b0850b01fe 0xe45a80010182 0xc0b0850b03c5) (w 0xa2400940038002 0x91a009c0110602 0x262c0cb856d122e 0x30dc083801d0196)) (q (w 0x58413b802b1216 0x4400283010512 0x29d40ed40058002 0x6c400981af000a) (w 0x3fc00780030022 0x24254800102c2 0x1625980088007 0xa009c2b30245))) (q (q (w 0x452001c00903c2 0x2dc387804700f2 0x56001800f019a 0x87c13380dd0631) (w 0xc4c635806508ba 0x1240528db90602 0x5400180231b5e 0xb2200bc001001e)) (q (w 0x5c01a80198526 0x68200ec00f0006 0x19c00e80470526 0x7600b800f0006) (w 0x9dc0a480190c89 0x30200cc0030ac2 0x40d782cb0c6e 0x1c413681b0803f)))) (q (q (q (w 0x640ed801f0022 0x62400e81970082 0xc00a800f002e 0x4004812301fe) (w 0x69a001c0090952 0x80a008c0030002 0x240f080030002 0x442d88008802b)) (q (w 0x22d44e380d0802f 0x442f080110012 0x6c006401990ba 0x6600c81ae801b) (w 0x67c11a825f006d 0x1c3c08480cb0016 0x322c16e818b1b0a 0x54143800f0066))) (q (q (w 0x30407f80190006 0x3400484a90002 0x12a400a80010012 0x24009800b8012) (w 0x540058c470002 0x2c00081b08017 0x22d411680fe801b 0x3e00080110012)) (q (w 0x248414f80cb0619 0x5401381070602 0xe8412a85548027 0xa2c08c851f0412) (w 0x9c08380130332 0xc00583010512 0x2b9c0cb4013802a 0x30400281cf0026))))))))) (q (q (w 0x40068011001e 0x340c25e8166800b 0x2c0018009116a 0x76c25d85310326) (w 0x5c0078229000a 0x12a400580010012 0x1609180038012 0x542528007039d)) (w 0x400480050006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  intro h32 h42 h43 h44 h46 h50 h52 h58 h59 h61 h64 h90 h92 h96 h107 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h188 : occ 188
  · have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
    have u211 := (R u212 Z3335 212)
    have u213 := (R u214 Z3337 214)
    have u137 := (R Z3401 u205 205)
    have u140 := (R Z3437 u213 213)
    have u148 := (R Z3512 u211 211)
    have u151 := (R Z3536 u205 205)
    have u155 := (R Z3572 u205 205)
    have u157 := (R Z3589 u205 205)
    have u161 := (R Z3621 u205 205)
    have u164 := (R Z3656 u211 211)
    have u170 := (R Z3708 u207 207)
    have u171 := (R Z3716 u205 205)
    have u173 := (R Z3733 u205 205)
    have u176 := (R Z3760 u210 210)
    have u178 := (R Z3776 u207 207)
    have u179 := (R Z3784 u205 205)
    have u181 := (R Z3801 u205 205)
    have u184 := (R Z3828 u210 210)
    have u185 := (R Z3833 u205 205)
    have good : Claims4 f yy_s2474100 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R u46 (R u6 Z1923 6) 46),Z2839⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1232 57),Z2269,Z3231⟩,⟨Z590,(R u96 (R u90 Z1508 90) 96),(R (R Z2484 u110 110) u128 128),Z3663⟩,⟨(R u1 Z808 1),(R u50 (R u42 Z1710 42) 50),Z2713,Z3972⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4138,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u7 Z1977 7),Z2859⟩,⟨(R u65 Z405 65),(R (R u90 Z1317 90) u92 92),(R Z2328 u125 125),Z3321⟩,⟨(R u6 Z641 6),Z1547,(R u121 Z2529 121),Z3825⟩,⟨Z898,Z1775,(R Z2752 u125 125),Z4000⟩⟩,⟨⟨⟨Z162,Z4161,Z162,Z162⟩,(R u7 Z1127 7),Z2023,Z2908⟩,⟨Z480,(R (R Z1370 u92 92) u123 123),Z2382,Z3388⟩,⟨(R u7 Z703 7),Z1576,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3915⟩,⟨Z933,Z1837,Z2782,Z4027⟩⟩,⟨⟨(R u7 Z285 7),Z1170,Z2059,Z3052⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1452 u61 61) u157 157),Z2412,Z3517⟩,⟨(R u96 Z768 96),(R u1 Z1650 1),Z2680,Z3938⟩,⟨(R (R Z977 u52 52) u148 148),Z1879,Z2814,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1045,(R u70 Z1941 70),Z2844⟩,⟨(R u71 (R u70 Z343 70) 71),(R u121 (R u90 Z1249 90) 121),(R (R Z2273 u106 106) u107 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z602 u5 5),(R u90 Z1512 90),Z2488,Z3689⟩,⟨(R u65 Z830 65),(R (R Z1744 u106 106) u114 114),(R (R Z2725 u61 61) u181 181),Z3977⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4143,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u71 Z1993 71),(R (R Z2883 u64 64) u184 184)⟩,⟨Z417,(R (R u90 Z1321 90) u92 92),(R u46 (R u42 Z2335 42) 46),Z3353⟩,⟨(R u46 (R u6 Z653 6) 46),Z1553,(R u50 Z2548 50),Z3896⟩,⟨Z907,(R Z1796 u107 107),(R u50 Z2758 50),Z4009⟩⟩,⟨⟨⟨Z189,Z4165,Z189,Z189⟩,(R u71 Z1139 71),Z2034,(R u57 Z2927 57)⟩,⟨(R u43 Z493 43),(R Z1374 u123 123),Z2390,Z3417⟩,⟨(R u71 Z717 71),(R u96 Z1615 96),Z2626,Z3923⟩,⟨Z942,Z1844,Z2793,Z4031⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1191 96),(R u121 Z2107 121),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨Z557,Z1457,Z2424,Z3581⟩,⟨(R u96 Z775 96),(R u65 Z1670 65),Z2690,Z3946⟩,⟨Z990,Z1886,Z2820,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),(R Z1952 u110 110),Z2849⟩,⟨(R u1 Z370 1),(R u121 Z1257 121),(R (R (R Z2302 u41 41) u61 61) u173 173),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z616,(R u96 (R u90 Z1518 90) 96),(R u57 (R u50 Z2497 50) 57),Z3749⟩,⟨(R u50 Z849 50),Z1749,Z2732,Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4153,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),(R u71 Z2000 71),Z2891⟩,⟨(R u42 Z434 42),Z1336,(R u46 (R u42 Z2340 42) 46),Z3375⟩,⟨(R u70 Z670 70),(R u96 Z1563 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3902⟩,⟨Z919,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2764 50),Z4014⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1148 71),Z2040,(R u121 Z2934 121)⟩,⟨Z506,Z1395,(R u43 Z2395 43),Z3470⟩,⟨(R u71 Z726 71),(R u96 (R Z1634 u92 92) 96),(R Z2641 u123 123),Z3929⟩,⟨Z950,Z1849,(R Z2804 u114 114),Z4039⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1200 96),(R u43 Z2188 43),(R u46 Z3178 46)⟩,⟨Z568,(R Z1477 u125 125),Z2435,Z3602⟩,⟨(R u96 Z784 96),(R u65 Z1681 65),(R Z2694 u114 114),Z3956⟩,⟨(R Z1002 u92 92),Z1895,Z2829,Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u6 Z1069 6),(R u7 Z1968 7),Z2855⟩,⟨(R (R Z391 u41 41) u137 137),(R u90 Z1303 90),(R (R Z2323 u110 110) u125 125),Z3317⟩,⟨Z625,(R u96 Z1523 96),(R u57 Z2505 57),Z3817⟩,⟨(R u90 Z873 90),(R u43 Z1760 43),(R Z2747 u125 125),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4157,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),Z2005,Z2898⟩,⟨(R u90 Z459 90),(R (R Z1346 u59 59) u155 155),(R u46 Z2345 46),Z3382⟩,⟨(R u7 Z694 7),(R u96 Z1567 96),Z2594,Z3909⟩,⟨Z926,Z1831,(R u50 Z2770 50),Z4020⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1155 71),Z2048,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z527,Z1439,(R u43 Z2401 43),Z3495⟩,⟨(R u71 Z732 71),(R (R u96 (R Z1638 u92 92) 96) u128 128),(R Z2645 u123 123),Z3934⟩,⟨Z963,Z1866,Z2808,Z4044⟩⟩,⟨⟨(R u71 Z312 71),Z1212,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨(R Z578 u92 92),Z1481,Z2470,Z3642⟩,⟨(R u1 Z798 1),Z1693,(R Z2699 u114 114),Z3968⟩,⟨(R Z1027 u5 5),(R u6 Z1912 6),Z2835,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u46 (R u6 Z1925 6) 46),Z2840⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1234 57),(R (R Z2270 u106 106) u107 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z592,(R u96 Z1509 96),(R (R Z2485 u110 110) u128 128),Z3665⟩,⟨(R u65 Z821 65),Z1720,(R (R Z2721 u61 61) u181 181),Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4139,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1978 7),Z2862⟩,⟨(R u65 Z409 65),(R (R u90 Z1318 90) u92 92),(R u46 (R u42 Z2330 42) 46),Z3328⟩,⟨(R u6 Z644 6),Z1549,(R u121 Z2531 121),Z3854⟩,⟨Z902,Z1778,Z2753,Z4003⟩⟩,⟨⟨⟨Z163,Z4162,Z163,Z163⟩,(R u7 Z1129 7),Z2025,(R Z2909 u128 128)⟩,⟨(R u43 Z481 43),(R (R Z1371 u92 92) u123 123),(R u43 Z2383 43),Z3390⟩,⟨(R u7 Z704 7),Z1578,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3916⟩,⟨Z935,Z1839,Z2783,Z4028⟩⟩,⟨⟨(R u7 Z286 7),Z1176,Z2060,Z3092⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1453 u61 61) u157 157),Z2416,Z3524⟩,⟨Z769,(R u1 Z1653 1),Z2681,Z3941⟩,⟨Z978,Z1880,Z2815,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u70 Z1944 70),Z2845⟩,⟨(R u71 (R u70 Z344 70) 71),(R u121 (R u90 Z1251 90) 121),Z2276,Z3257⟩,⟨Z609,(R u90 Z1513 90),(R u57 (R u50 Z2490 50) 57),Z3690⟩,⟨(R u65 Z832 65),(R (R Z1745 u106 106) u114 114),(R (R Z2726 u61 61) u181 181),Z3978⟩⟩,⟨⟨⟨Z88,Z4144,Z88,Z88⟩,(R u70 Z1097 70),(R u71 Z1994 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z421,Z1322,(R u46 (R u42 Z2336 42) 46),Z3357⟩,⟨(R u70 Z661 70),(R Z1555 u32 32),(R u50 Z2551 50),Z3897⟩,⟨Z911,(R Z1798 u107 107),(R u50 Z2759 50),Z4011⟩⟩,⟨⟨⟨Z190,Z4166,Z190,Z190⟩,(R u71 Z1142 71),Z2035,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z495,Z1383,Z2392,Z3427⟩,⟨(R u71 Z720 71),(R u96 Z1616 96),Z2627,Z3924⟩,⟨Z945,Z1846,Z2794,Z4033⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1194 96),(R u121 Z2109 121),(R (R Z3102 u92 92) u123 123)⟩,⟨Z560,Z1466,(R Z2430 u107 107),Z3582⟩,⟨(R u96 Z777 96),(R u65 Z1673 65),Z2691,Z3950⟩,⟨(R Z998 u92 92),Z1889,Z2821,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1958,Z2850⟩,⟨(R u1 Z376 1),(R u121 Z1258 121),Z2313,(R (R Z3261 u125 125) u128 128)⟩,⟨Z618,(R u96 (R u90 Z1519 90) 96),(R u57 Z2499 57),Z3750⟩,⟨(R u50 Z858 50),(R u43 Z1751 43),Z2736,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4154,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u71 Z2002 71),Z2892⟩,⟨(R Z442 u26 26),Z1339,(R u46 (R u42 Z2341 42) 46),Z3376⟩,⟨(R u70 Z676 70),(R u96 Z1564 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3904⟩,⟨Z921,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2765 50),Z4015⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1150 71),Z2042,(R u121 Z2942 121)⟩,⟨Z512,(R (R Z1396 u26 26) u32 32),Z2396,Z3471⟩,⟨(R u71 Z727 71),(R (R u96 (R Z1635 u92 92) 96) u128 128),(R Z2642 u123 123),Z3930⟩,⟨Z951,Z1850,(R Z2805 u114 114),Z4040⟩⟩,⟨⟨(R u71 Z309 71),Z1202,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z574 u92 92),(R Z1478 u125 125),(R u46 Z2437 46),Z3610⟩,⟨Z787,(R u65 Z1682 65),(R Z2695 u114 114),Z3962⟩,⟨(R Z1003 u92 92),(R Z1900 u69 69),Z2832,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4135,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u7 Z1973 7),Z2856⟩,⟨(R u65 Z396 65),(R u90 Z1312 90),(R (R Z2325 u110 110) u125 125),Z3318⟩,⟨(R Z627 u69 69),Z1534,(R u57 Z2506 57),Z3818⟩,⟨(R u90 Z876 90),(R u43 Z1763 43),(R Z2748 u125 125),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),Z2011,Z2904⟩,⟨(R Z469 u106 106),(R (R Z1347 u59 59) u155 155),(R u46 (R u42 Z2346 42) 46),Z3384⟩,⟨(R u7 Z695 7),(R u96 Z1569 96),Z2610,Z3910⟩,⟨Z928,Z1832,(R u50 Z2771 50),Z4023⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1156 71),Z2049,(R u121 Z2973 121)⟩,⟨Z528,Z1440,Z2406,Z3501⟩,⟨Z739,(R (R u96 (R Z1639 u92 92) 96) u128 128),(R Z2646 u123 123),Z3935⟩,⟨(R (R Z973 u52 52) u148 148),Z1869,Z2811,Z4045⟩⟩,⟨⟨(R u71 Z313 71),Z1216,Z2266,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨(R Z579 u92 92),Z1490,Z2479,Z3645⟩,⟨(R u1 Z800 1),(R u50 (R u42 Z1701 42) 50),Z2700,Z3969⟩,⟨Z1032,(R u46 (R u6 Z1914 6) 46),Z2836,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u70 Z1935 70),Z2841⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1235 57),(R (R Z2271 u106 106) u107 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z596,(R u96 Z1510 96),(R Z2486 u128 128),Z3668⟩,⟨(R u65 Z824 65),(R Z1742 u114 114),(R (R Z2722 u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4141,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u71 Z1988 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z411 65),(R (R u90 Z1319 90) u92 92),(R u46 Z2332 46),Z3351⟩,⟨(R u46 (R u6 Z648 6) 46),Z1550,(R u121 Z2532 121),Z3866⟩,⟨Z903,Z1784,(R u50 Z2754 50),Z4005⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,(R u7 Z1130 7),Z2028,(R Z2910 u128 128)⟩,⟨(R u43 Z484 43),(R (R Z1372 u92 92) u123 123),(R u43 Z2388 43),Z3412⟩,⟨(R u7 Z706 7),Z1579,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3921⟩,⟨Z937,Z1841,Z2787,Z4029⟩⟩,⟨⟨(R u7 Z287 7),(R Z1184 u32 32),Z2061,(R (R Z3099 u123 123) u128 128)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1454 u61 61) u157 157),Z2418,Z3545⟩,⟨(R u96 Z771 96),(R u1 Z1656 1),Z2682,Z3944⟩,⟨Z981,Z1881,Z2817,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R u70 Z1947 70),Z2846⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 (R u90 Z1252 90) 121),(R u46 Z2278 46),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z610,Z1516,(R u57 (R u50 Z2493 50) 57),Z3696⟩,⟨Z840,Z1746,Z2729,Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R u71 Z1997 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u42 Z425 42),Z1333,(R u46 Z2337 46),Z3372⟩,⟨(R u70 Z664 70),(R u96 Z1561 96),(R u50 Z2560 50),Z3898⟩,⟨Z913,Z1799,(R u50 Z2760 50),Z4012⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4167,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z2038,(R u121 Z2932 121)⟩,⟨Z501,Z1384,(R u43 Z2393 43),Z3446⟩,⟨(R u71 Z721 71),(R u96 Z1621 96),Z2632,Z3927⟩,⟨Z947,Z1847,(R Z2800 u114 114),Z4034⟩⟩,⟨⟨(R u71 Z302 71),Z1196,(R u46 (R u42 Z2135 42) 46),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z564,Z1468,(R Z2433 u107 107),Z3586⟩,⟨Z778,(R u65 Z1676 65),Z2692,Z3951⟩,⟨(R Z999 u92 92),Z1890,Z2823,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u7 Z1965 7),Z2853⟩,⟨(R u1 Z379 1),(R u121 Z1260 121),Z2315,(R (R Z3262 u123 123) u128 128)⟩,⟨Z619,(R u96 (R u90 Z1520 90) 96),(R u57 Z2502 57),Z3756⟩,⟨(R Z866 u26 26),Z1752,Z2738,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4155,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R u71 Z2003 71),Z2895⟩,⟨(R u90 Z450 90),(R (R Z1344 u59 59) u155 155),(R u46 (R u42 Z2342 42) 46),Z3378⟩,⟨(R Z682 u110 110),(R u96 Z1565 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3905⟩,⟨Z924,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2766 50),Z4017⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1152 71),Z2043,(R u121 Z2943 121)⟩,⟨(R Z522 u107 107),Z1428,Z2398,Z3472⟩,⟨(R u71 Z729 71),(R (R u96 (R Z1636 u92 92) 96) u128 128),Z2643,Z3931⟩,⟨Z953,Z1851,Z2806,Z4042⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1204 96),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨(R Z576 u92 92),(R Z1479 u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨Z792,(R u65 Z1684 65),(R Z2696 u114 114),Z3964⟩,⟨Z1004,(R Z1901 u69 69),Z2833,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4136,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u7 Z1974 7),Z2857⟩,⟨(R u65 Z399 65),(R u90 Z1315 90),(R (R Z2326 u110 110) u125 125),Z3319⟩,⟨(R Z628 u69 69),Z1545,(R u121 Z2525 121),Z3823⟩,⟨(R u90 Z882 90),Z1769,(R Z2750 u125 125),Z3998⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R u7 Z1120 7),Z2016,(R Z2906 u128 128)⟩,⟨Z474,(R (R Z1348 u59 59) u155 155),(R u46 (R u42 Z2348 42) 46),Z3385⟩,⟨(R u7 Z697 7),(R u96 Z1570 96),Z2613,Z3911⟩,⟨Z929,Z1833,Z2777,Z4024⟩⟩,⟨⟨(R u70 Z279 70),Z1158,Z2051,(R u121 (R u90 Z2976 90) 121)⟩,⟨Z532,(R (R Z1450 u61 61) u157 157),Z2410,Z3505⟩,⟨(R Z760 u32 32),(R u1 Z1644 1),Z2678,Z3936⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1874 u5 5),Z2812,Z4046⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1229 57),Z2267,(R (R Z3209 u110 110) u125 125)⟩,⟨Z580,Z1491,(R (R Z2482 u110 110) u128 128),Z3651⟩,⟨(R u1 Z804 1),(R u50 Z1705 50),Z2703,Z3970⟩,⟨Z1034,(R u6 Z1918 6),Z2837,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,(R u70 Z1938 70),Z2843⟩,⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u90 Z1246 90) 121),(R (R Z2272 u106 106) u107 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z599,(R u96 Z1511 96),(R (R Z2487 u110 110) u128 128),Z3670⟩,⟨(R u65 Z828 65),(R (R Z1743 u106 106) u114 114),(R (R Z2724 u61 61) u181 181),Z3976⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4142,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u71 Z1991 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z412 65),(R u90 Z1320 90),(R u46 (R u42 Z2334 42) 46),Z3352⟩,⟨(R u46 (R u6 Z651 6) 46),Z1552,(R Z2537 u114 114),Z3868⟩,⟨Z905,(R Z1794 u107 107),Z2755,Z4007⟩⟩,⟨⟨⟨Z188,Z4164,Z188,Z188⟩,(R Z1132 u151 151),Z2033,(R Z2911 u128 128)⟩,⟨(R u43 Z490 43),(R (R Z1373 u92 92) u123 123),(R u43 Z2389 43),Z3415⟩,⟨(R u71 Z714 71),Z1586,Z2624,Z3922⟩,⟨Z939,Z1842,Z2788,Z4030⟩⟩,⟨⟨(R u7 Z295 7),(R Z1187 u32 32),Z2062,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨Z554,Z1456,Z2422,Z3546⟩,⟨Z772,(R (R Z1661 u41 41) u161 161),Z2683,Z3945⟩,⟨Z989,Z1883,Z2819,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4109,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R u70 Z1950 70),Z2847⟩,⟨Z368,(R u121 Z1255 121),(R u46 Z2280 46),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z613,Z1517,(R u57 (R u50 Z2496 50) 57),Z3743⟩,⟨Z845,(R u43 Z1748 43),Z2730,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4146,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R u71 Z1999 71),Z2886⟩,⟨(R u42 Z428 42),Z1334,(R u46 Z2339 46),Z3373⟩,⟨(R u70 Z667 70),(R u96 Z1562 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3901⟩,⟨Z916,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2762,Z4013⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1146 71),Z2039,(R u121 Z2933 121)⟩,⟨Z503,Z1385,(R u43 Z2394 43),Z3469⟩,⟨(R u71 Z723 71),(R u96 Z1627 96),Z2639,Z3928⟩,⟨Z949,Z1848,(R Z2801 u114 114),Z4036⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1198 96),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3158⟩,⟨Z566,(R Z1476 u125 125),(R Z2434 u107 107),Z3598⟩,⟨(R u96 Z781 96),(R u65 Z1679 65),Z2693,Z3952⟩,⟨(R Z1001 u92 92),Z1892,Z2824,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u7 Z1967 7),Z2854⟩,⟨(R u1 Z382 1),(R u121 Z1261 121),Z2320,(R (R Z3263 u123 123) u125 125)⟩,⟨Z622,(R u96 Z1522 96),(R u57 Z2503 57),Z3811⟩,⟨Z872,(R u43 Z1754 43),Z2745,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4156,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R u71 Z2004 71),Z2897⟩,⟨(R u90 Z453 90),(R (R Z1345 u59 59) u155 155),(R u46 Z2343 46),Z3380⟩,⟨Z686,(R u96 Z1566 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3906⟩,⟨Z925,Z1828,Z2768,Z4018⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1153 71),Z2045,(R u121 Z2944 121)⟩,⟨(R Z526 u107 107),Z1430,(R u43 Z2399 43),Z3491⟩,⟨(R u71 Z730 71),(R (R u96 Z1637 96) u128 128),(R Z2644 u123 123),Z3932⟩,⟨Z962,Z1852,Z2807,Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1207 96),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R (R Z3206 u125 125) u128 128)⟩,⟨(R Z577 u92 92),(R Z1480 u125 125),Z2468,Z3613⟩,⟨(R u1 Z795 1),Z1687,(R Z2697 u114 114),Z3967⟩,⟨(R Z1025 u5 5),Z1905,Z2834,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4137,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u7 Z1976 7),Z2858⟩,⟨(R u65 Z403 65),(R (R u90 Z1316 90) u92 92),(R (R Z2327 u110 110) u125 125),Z3320⟩,⟨Z633,Z1546,(R u121 Z2528 121),Z3824⟩,⟨(R Z894 u114 114),Z1773,(R Z2751 u125 125),Z3999⟩⟩,⟨⟨⟨Z161,Z4160,Z161,Z161⟩,(R u7 Z1124 7),Z2017,(R Z2907 u128 128)⟩,⟨(R u43 Z478 43),Z1365,(R u46 Z2353 46),Z3386⟩,⟨(R u7 Z701 7),Z1575,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3912⟩,⟨Z931,Z1836,Z2781,Z4026⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1163,Z2054,(R u121 (R u90 Z2979 90) 121)⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1451 u61 61) u157 157),Z2411,Z3506⟩,⟨(R Z763 u32 32),(R u1 Z1647 1),Z2679,Z3937⟩,⟨(R (R Z976 u52 52) u148 148),(R Z1876 u5 5),Z2813,Z4047⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1231 57),Z2268,Z3211⟩,⟨Z586,(R (R Z1502 u26 26) u32 32),(R Z2483 u110 110),Z3661⟩,⟨(R u1 Z806 1),(R u50 (R u42 Z1707 42) 50),Z2704,Z3971⟩,⟨Z1035,(R u46 (R u6 Z1920 6) 46),Z2838,Z4086⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    exact refute (finish_target 6 217 checked2 yy_prog3 yy_ready3)
  · have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
    have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
    have good : Claims4 f s2474097 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1204 96),(R Z2430 u107 107),Z3784⟩,⟨(R u7 (R u6 Z319 6) 7),(R u96 (R u90 Z1518 90) 96),(R Z2748 u125 125),Z3944⟩,⟨(R u70 Z673 70),Z1784,(R (R Z2884 u52 52) u64 64),Z4044⟩,⟨Z956,Z2023,Z3375,Z956⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z1260 121),(R u57 (R u50 Z2490 50) 57),Z3835⟩,⟨(R u42 Z434 42),(R u96 Z1566 96),Z2782,(R Z3974 u60 60)⟩,⟨(R Z760 u32 32),Z1846,(R u121 Z2942 121),Z4082⟩,⟨(R Z1027 u5 5),(R u121 Z2107 121),Z3517,(R Z1027 u5 5)⟩⟩,⟨⟨Z188,(R Z1348 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3883⟩,⟨(R Z522 u107 107),(R (R u96 (R Z1638 u92 92) 96) u128 128),Z2814,Z3999⟩,⟨Z845,(R u6 Z1912 6),(R (R Z3206 u125 125) u128 128),Z4134⟩,⟨(R u70 Z1086 70),Z2320,Z3653,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 Z287 7),Z1468,Z2682,Z3922⟩,⟨Z613,Z1720,Z2844,Z4020⟩,⟨Z925,(R u7 Z1973 7),Z3317,Z4157⟩,⟨(R u71 Z1150 71),Z2382,Z3713,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1229 57),(R u46 Z2437 46),Z3791⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1523 96),Z2753,Z3952⟩,⟨(R u7 Z704 7),Z1799,Z2897,Z4063⟩,⟨Z978,Z2038,Z3384,Z978⟩⟩,⟨⟨Z88,(R u90 Z1315 90),(R u57 Z2499 57),Z3854⟩,⟨(R Z469 u106 106),Z1573,Z2793,Z3978⟩,⟨(R u96 Z775 96),Z1850,(R u121 Z2973 121),(R Z4087 u60 60)⟩,⟨Z1037,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3574,Z1037⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1372 u92 92) u123 123),(R (R Z2618 u52 52) u59 59),Z3897⟩,⟨(R Z551 u44 44),(R u65 Z1670 65),Z2823,Z4005⟩,⟨Z872,(R u46 (R u6 Z1923 6) 46),Z3211,Z4138⟩,⟨(R u70 Z1095 70),(R (R Z2327 u110 110) u125 125),Z3661,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1480 u125 125),Z2692,Z3928⟩,⟨Z622,(R (R Z1745 u106 106) u114 114),Z2849,Z4027⟩,⟨Z931,(R u71 Z1991 71),Z3321,Z4161⟩,⟨(R u71 Z1156 71),(R u43 Z2389 43),Z3719,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1235 57),Z2479,Z3806⟩,⟨(R u65 Z396 65),Z1550,(R u50 Z2758 50),Z3964⟩,⟨(R u71 Z721 71),(R (R Z1825 u44 44) u52 52),Z2908,Z4071⟩,⟨(R Z999 u92 92),Z2045,Z3437,(R Z999 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u90 Z1319 90) u92 92),(R u121 Z2529 121),Z3873⟩,⟨(R u43 Z481 43),Z1579,(R Z2802 u114 114),Z3985⟩,⟨(R u96 Z784 96),Z1880,(R (R Z3099 u123 123) u128 128),Z4105⟩,⟨Z1045,Z2267,Z3589,Z1045⟩⟩,⟨⟨(R u70 Z272 70),Z1428,(R Z2642 u123 123),Z3904⟩,⟨Z560,(R u65 Z1681 65),Z2835,(R Z4009 u60 60)⟩,⟨(R Z894 u114 114),(R u70 Z1944 70),(R (R Z3236 u59 59) u64 64),Z4143⟩,⟨Z1105,(R u46 (R u42 Z2335 42) 46),Z3670,Z1105⟩⟩,⟨⟨(R u71 Z311 71),(R u96 (R u90 Z1508 90) 96),(R Z2697 u114 114),(R Z3933 u60 60)⟩,⟨(R u46 (R u6 Z648 6) 46),Z1752,Z2855,Z4031⟩,⟨Z939,(R u71 Z1999 71),Z3333,(R Z4165 u60 60)⟩,⟨Z1176,(R u43 Z2401 43),Z3756,Z1176⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 (R u90 Z1252 90) 121),(R (R Z2485 u110 110) u128 128),Z3828⟩,⟨(R u65 Z411 65),(R u96 Z1562 96),(R u50 Z2766 50),Z3970⟩,⟨(R u71 Z729 71),Z1837,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4075⟩,⟨Z1004,Z2054,Z3489,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1334,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3877⟩,⟨Z501,(R u96 Z1627 96),Z2807,Z3991⟩,⟨(R u65 Z828 65),Z1892,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4110 u60 60)⟩,⟨(R u6 Z1069 6),(R (R Z2273 u106 106) u107 107),Z3613,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1451 u61 61),Z2678,Z3912⟩,⟨(R Z579 u92 92),(R u50 Z1696 50),Z2839,Z4013⟩,⟨Z907,(R u7 Z1965 7),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4153⟩,⟨(R u7 Z1129 7),(R u46 Z2345 46),Z3707,(R u7 Z1129 7)⟩⟩,⟨⟨Z315,(R u90 Z1513 90),(R Z2722 u61 61),Z3937⟩,⟨(R u70 Z661 70),Z1769,Z2859,Z4039⟩,⟨Z950,(R u71 Z2004 71),Z3351,Z950⟩,⟨Z1196,Z2416,Z3776,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1207 96),(R Z2433 u107 107),Z3786⟩,⟨(R u71 (R u70 Z342 70) 71),(R u96 (R u90 Z1519 90) 96),(R Z2750 u125 125),Z3946⟩,⟨(R u70 Z676 70),(R Z1794 u107 107),(R (R Z2885 u52 52) u64 64),(R Z4045 u60 60)⟩,⟨Z962,Z2028,Z3376,Z962⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z1261 121),(R u57 (R u50 Z2493 50) 57),Z3837⟩,⟨(R u90 Z450 90),(R u96 Z1567 96),Z2783,Z3975⟩,⟨(R Z763 u32 32),Z1847,(R u121 Z2943 121),Z4084⟩,⟨Z1032,(R u121 Z2109 121),Z3546,Z1032⟩⟩,⟨⟨Z189,Z1365,Z2594,Z3884⟩,⟨(R Z526 u107 107),(R (R u96 (R Z1639 u92 92) 96) u128 128),Z2815,Z4000⟩,⟨(R u50 Z849 50),(R u6 Z1915 6),(R (R (R Z3207 u110 110) u125 125) u128 128),Z4135⟩,⟨(R u70 Z1089 70),(R (R Z2323 u110 110) u125 125),Z3654,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1476 u125 125),Z2683,Z3923⟩,⟨Z616,(R Z1742 u114 114),Z2845,Z4023⟩,⟨Z926,(R u7 Z1976 7),Z3318,Z4158⟩,⟨(R u71 Z1152 71),(R u43 Z2383 43),Z3715,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1231 57),(R (R Z2460 u44 44) u64 64),Z3801⟩,⟨Z368,Z1534,(R u50 Z2754 50),Z3955⟩,⟨(R u7 Z706 7),(R (R Z1820 u44 44) u52 52),Z2898,Z4065⟩,⟨Z981,Z2039,Z3385,Z981⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u90 Z1316 90) u92 92),(R u57 Z2502 57),Z3861⟩,⟨Z474,Z1575,Z2794,Z3980⟩,⟨(R u96 Z777 96),Z1851,(R u121 (R u90 Z2976 90) 121),Z4088⟩,⟨Z1039,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3575,Z1039⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1373 u92 92) u123 123),Z2624,Z3900⟩,⟨(R Z552 u44 44),(R u65 Z1673 65),Z2824,Z4006⟩,⟨(R u90 Z873 90),(R u70 Z1935 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4139⟩,⟨(R u70 Z1100 70),(R Z2328 u125 125),Z3663,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1481,Z2693,Z3929⟩,⟨Z625,Z1746,Z2850,Z4028⟩,⟨Z933,(R u71 Z1993 71),Z3327,(R Z4162 u60 60)⟩,⟨Z1163,(R u43 Z2394 43),Z3721,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u90 Z1246 90) 121),(R (R Z2482 u110 110) u128 128),Z3823⟩,⟨(R u65 Z399 65),Z1552,(R u50 Z2759 50),Z3967⟩,⟨(R u71 Z723 71),Z1828,(R Z2909 u128 128),Z4072⟩,⟨(R Z1001 u92 92),Z2048,Z3439,(R Z1001 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u90 Z1320 90),(R u121 Z2531 121),Z3874⟩,⟨(R u43 Z484 43),Z1586,(R Z2804 u114 114),Z3986⟩,⟨(R u1 Z795 1),Z1883,(R (R (R Z3100 u92 92) u123 123) u128 128),Z4107⟩,⟨Z1048,Z2268,Z3591,Z1048⟩⟩,⟨⟨(R u70 Z273 70),Z1433,(R Z2644 u123 123),Z3906⟩,⟨(R Z574 u92 92),(R u65 Z1682 65),Z2836,(R Z4010 u60 60)⟩,⟨Z898,(R u70 Z1947 70),(R (R Z3237 u59 59) u61 61),(R Z4144 u60 60)⟩,⟨(R u7 Z1116 7),(R u46 (R u42 Z2340 42) 46),Z3689,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1509 96),(R Z2699 u114 114),(R Z3934 u60 60)⟩,⟨(R u6 Z650 6),(R u43 Z1754 43),Z2856,Z4033⟩,⟨Z942,(R u71 Z2000 71),Z3335,(R Z4166 u60 60)⟩,⟨(R Z1184 u32 32),Z2410,Z3762,(R Z1184 u32 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z1255 121),(R Z2486 u128 128),Z3829⟩,⟨(R u65 Z412 65),(R u96 Z1563 96),Z2768,Z3971⟩,⟨(R u71 Z730 71),Z1839,(R u121 Z2932 121),Z4076⟩,⟨Z1013,Z2060,Z3491,Z1013⟩⟩,⟨⟨Z161,(R Z1344 u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3880⟩,⟨Z503,(R u96 (R Z1634 u92 92) 96),Z2808,Z3992⟩,⟨(R u65 Z830 65),Z1895,Z3158,Z4111⟩,⟨(R u6 Z1071 6),Z2276,Z3620,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1454 u61 61),Z2679,Z3915⟩,⟨Z580,(R u50 (R u42 Z1701 42) 50),Z2840,Z4014⟩,⟨Z913,(R u7 Z1967 7),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4154⟩,⟨(R u71 Z1139 71),(R u46 (R u42 Z2346 42) 46),Z3708,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1514 90),(R Z2726 u61 61),Z3938⟩,⟨(R u70 Z664 70),Z1773,Z2862,Z4040⟩,⟨Z951,Z2005,Z3353,Z951⟩,⟨(R u96 Z1198 96),Z2418,Z3778,(R u96 Z1198 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1212,(R Z2434 u107 107),Z3787⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 (R u90 Z1520 90) 96),(R Z2751 u125 125),Z3950⟩,⟨(R Z682 u110 110),(R Z1796 u107 107),Z2891,Z4046⟩,⟨Z965,Z2033,Z3380,Z965⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u90 Z1300 90),(R u57 (R u50 Z2496 50) 57),Z3839⟩,⟨(R u90 Z453 90),(R u96 Z1569 96),Z2787,Z3976⟩,⟨Z769,Z1848,(R u121 Z2944 121),Z4085⟩,⟨Z1034,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3550,Z1034⟩⟩,⟨⟨Z190,(R (R Z1370 u92 92) u123 123),(R (R Z2615 u52 52) u59 59),Z3885⟩,⟨Z527,(R u1 Z1647 1),Z2817,Z4003⟩,⟨(R u50 Z858 50),(R u6 Z1918 6),(R (R (R Z3208 u110 110) u125 125) u128 128),Z4136⟩,⟨(R u70 Z1091 70),(R (R Z2325 u110 110) u125 125),Z3656,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1477 u125 125),Z2690,Z3924⟩,⟨Z618,(R (R Z1743 u106 106) u114 114),Z2846,Z4024⟩,⟨Z928,(R u7 Z1978 7),Z3319,(R Z4159 u60 60)⟩,⟨(R u71 Z1153 71),(R u43 Z2387 43),Z3716,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1232 57),Z2468,Z3803⟩,⟨(R u1 Z370 1),Z1547,Z2755,Z3956⟩,⟨(R u71 Z714 71),(R (R Z1823 u44 44) u52 52),(R Z2906 u128 128),Z4068⟩,⟨Z990,Z2042,Z3386,Z990⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u90 Z1317 90) u92 92),(R u121 Z2525 121),Z3866⟩,⟨(R u43 Z478 43),Z1576,(R Z2800 u114 114),Z3981⟩,⟨Z778,Z1852,(R u121 (R u90 Z2979 90) 121),Z4089⟩,⟨Z1041,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3577,Z1041⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1374 u123 123),Z2627,Z3901⟩,⟨Z554,(R u65 Z1676 65),Z2833,Z4007⟩,⟨(R u90 Z876 90),(R u70 Z1938 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4141⟩,⟨(R u70 Z1102 70),(R u46 (R u42 Z2330 42) 46),Z3665,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1490,(R Z2695 u114 114),Z3930⟩,⟨(R Z627 u69 69),(R u43 Z1748 43),Z2853,(R Z4029 u60 60)⟩,⟨Z935,(R u71 Z1994 71),Z3328,Z4163⟩,⟨Z1167,(R u43 Z2395 43),Z3722,Z1167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u90 Z1249 90) 121),(R Z2483 u110 110),Z3826⟩,⟨(R u65 Z403 65),Z1553,(R u50 Z2764 50),Z3968⟩,⟨(R u71 Z726 71),Z1831,(R Z2910 u128 128),Z4073⟩,⟨(R Z1002 u92 92),Z2049,Z3470,(R Z1002 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u90 Z1321 90) u92 92),(R u121 Z2532 121),Z3875⟩,⟨(R u43 Z490 43),(R u96 Z1616 96),(R Z2805 u114 114),Z3987⟩,⟨(R u65 Z821 65),Z1886,(R (R (R Z3101 u92 92) u123 123) u128 128),Z4108⟩,⟨(R Z1051 u69 69),Z2269,Z3593,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 Z277 70),Z1439,(R Z2645 u123 123),Z3910⟩,⟨(R Z577 u92 92),Z1687,Z2837,Z4011⟩,⟨Z902,(R u70 Z1950 70),Z3257,Z4145⟩,⟨(R u7 Z1118 7),(R u46 (R u42 Z2341 42) 46),Z3691,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1511 96),Z2700,Z3935⟩,⟨(R u46 (R u6 Z651 6) 46),(R u43 Z1760 43),Z2857,Z4034⟩,⟨Z945,(R u71 Z2002 71),Z3337,Z4167⟩,⟨(R u96 Z1191 96),Z2411,Z3763,(R u96 Z1191 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z1257 121),(R (R Z2487 u110 110) u128 128),Z3830⟩,⟨Z421,(R u96 Z1564 96),(R u50 Z2770 50),Z3972⟩,⟨(R u71 Z732 71),Z1841,(R u121 Z2933 121),Z4078⟩,⟨Z1019,Z2061,Z3501,Z1019⟩⟩,⟨⟨Z162,(R Z1345 u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3881⟩,⟨Z506,(R (R u96 (R Z1635 u92 92) 96) u128 128),Z2811,Z3997⟩,⟨(R u65 Z832 65),(R Z1900 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4112⟩,⟨(R u6 Z1074 6),Z2313,Z3642,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z285 7),Z1457,Z2680,Z3916⟩,⟨Z592,(R u50 (R u42 Z1707 42) 50),Z2841,Z4017⟩,⟨Z916,(R u7 Z1968 7),(R (R Z3261 u125 125) u128 128),(R Z4155 u60 60)⟩,⟨(R u71 Z1142 71),(R u46 (R u42 Z2348 42) 46),Z3710,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1516,Z2736,Z3940⟩,⟨(R u70 Z667 70),Z1775,(R (R Z2880 u52 52) u64 64),Z4042⟩,⟨Z952,Z2011,Z3372,Z952⟩,⟨(R u96 Z1200 96),Z2422,Z3780,(R u96 Z1200 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1216,Z2435,Z3789⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1522 96),(R Z2752 u125 125),Z3951⟩,⟨(R u7 Z691 7),(R Z1798 u107 107),Z2892,Z4047⟩,⟨(R Z976 u52 52),Z2035,Z3382,(R Z976 u52 52)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u90 Z1312 90),(R u57 (R u50 Z2497 50) 57),Z3840⟩,⟨(R u90 Z459 90),(R u96 Z1570 96),Z2788,Z3977⟩,⟨(R u96 Z771 96),Z1849,(R (R (R u121 Z2945 121) u123 123) u125 125),Z4086⟩,⟨Z1035,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3572,Z1035⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1371 u92 92) u123 123),(R (R Z2616 u52 52) u59 59),Z3896⟩,⟨Z529,(R u1 Z1656 1),Z2819,Z4004⟩,⟨(R Z866 u26 26),(R u46 (R u6 Z1920 6) 46),(R (R Z3209 u110 110) u125 125),(R Z4137 u60 60)⟩,⟨(R u70 Z1093 70),(R (R Z2326 u110 110) u125 125),Z3658,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1479 u125 125),Z2691,Z3927⟩,⟨Z619,(R (R Z1744 u106 106) u114 114),Z2847,Z4026⟩,⟨Z929,(R u71 Z1988 71),Z3320,Z4160⟩,⟨(R u71 Z1155 71),(R u43 Z2388 43),Z3718,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1234 57),Z2470,Z3805⟩,⟨(R u1 Z376 1),Z1549,Z2756,Z3962⟩,⟨(R u71 Z720 71),(R (R Z1824 u44 44) u52 52),(R Z2907 u128 128),Z4069⟩,⟨(R Z998 u92 92),Z2043,Z3390,(R Z998 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u90 Z1318 90) u92 92),(R u121 Z2528 121),Z3868⟩,⟨Z480,Z1578,(R Z2801 u114 114),Z3982⟩,⟨(R u96 Z781 96),(R Z1874 u5 5),Z3092,Z4104⟩,⟨Z1043,Z2266,Z3578,Z1043⟩⟩,⟨⟨(R u70 Z271 70),Z1383,(R Z2641 u123 123),Z3902⟩,⟨Z557,(R u65 Z1679 65),Z2834,Z4008⟩,⟨(R u90 Z882 90),(R u70 Z1941 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4142⟩,⟨(R u70 Z1103 70),(R u46 Z2332 46),Z3668,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1502 u26 26) u32 32),(R Z2696 u114 114),Z3932⟩,⟨(R Z628 u69 69),(R u43 Z1751 43),Z2854,Z4030⟩,⟨Z937,(R u71 Z1997 71),Z3331,Z4164⟩,⟨Z1170,(R u43 Z2399 43),Z3749,Z1170⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u90 Z1251 90) 121),(R (R Z2484 u110 110) u128 128),Z3827⟩,⟨(R u65 Z405 65),(R u96 Z1561 96),(R u50 Z2765 50),Z3969⟩,⟨(R u71 Z727 71),Z1836,(R Z2911 u128 128),(R Z4074 u60 60)⟩,⟨(R Z1003 u92 92),Z2051,Z3472,(R Z1003 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1333,(R Z2537 u114 114),Z3876⟩,⟨(R u43 Z493 43),(R u96 Z1621 96),Z2806,Z3988⟩,⟨(R u65 Z824 65),Z1889,(R (R Z3102 u92 92) u123 123),Z4109⟩,⟨(R Z1053 u69 69),(R (R Z2271 u106 106) u107 107),Z3602,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1450 u61 61),(R Z2646 u123 123),Z3911⟩,⟨(R Z578 u92 92),Z1693,Z2838,Z4012⟩,⟨Z905,(R Z1952 u110 110),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4146⟩,⟨(R u7 Z1127 7),(R u46 (R u42 Z2342 42) 46),Z3696,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u90 Z1512 90),(R Z2721 u61 61),Z3936⟩,⟨(R u46 (R u6 Z653 6) 46),(R u43 Z1763 43),Z2858,Z4036⟩,⟨Z947,(R u71 Z2003 71),Z3341,Z947⟩,⟨(R u96 Z1194 96),Z2412,Z3775,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z1258 121),Z2488,Z3833⟩,⟨(R u42 Z425 42),(R u96 Z1565 96),(R u50 Z2771 50),(R Z3973 u60 60)⟩,⟨Z739,Z1842,(R u121 Z2934 121),Z4081⟩,⟨Z1022,Z2062,Z3512,Z1022⟩⟩,⟨⟨Z187,(R Z1346 u59 59),(R (R u50 Z2566 50) u58 58),Z3882⟩,⟨Z512,(R (R u96 (R Z1636 u92 92) 96) u128 128),Z2813,Z3998⟩,⟨Z840,(R Z1901 u69 69),(R (R (R Z3205 u110 110) u125 125) u128 128),Z4132⟩,⟨(R u6 Z1076 6),Z2315,Z3652,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 Z286 7),Z1466,Z2681,Z3921⟩,⟨Z610,(R u50 (R u42 Z1710 42) 50),Z2843,Z4018⟩,⟨Z921,(R u7 Z1971 7),(R (R Z3263 u123 123) u125 125),Z4156⟩,⟨(R u71 Z1144 71),(R u46 Z2353 46),Z3712,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1517,(R Z2747 u125 125),Z3941⟩,⟨(R u70 Z670 70),Z1778,(R (R Z2881 u52 52) u64 64),Z4043⟩,⟨Z953,Z2017,Z3373,Z953⟩,⟨Z1202,Z2424,Z3782,Z1202⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    exact refute (finish_target 6 217 checked0 prog1 ready1)
