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
private def s2474132 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 34638307680295) (lf 6376087583) (lf 3359031)) (node (lf 270353) (lf 12819341473) (lf 1044962122311188646) (lf 3162479)) (node (lf 14832607389) (lf 129207314768067) (lf 69826438291503) (lf 1089656)) (node (lf 129205167038635) (lf 22817767492) (lf 1711436585126035516) (lf 442408))) (node (node (lf 1122437) (lf 11584834534455804051482) (lf 1585320401457348688) (lf 3211591)) (node (lf 1220629) (lf 8338874188302428700867) (lf 130307900334283) (lf 3539315)) (node (lf 53328528777241) (lf 15906480331) (lf 140203773485231) (lf 15435874311)) (node (lf 11611234469) (lf 122610379350219) (lf 17114579134) (lf 983094))) (node (node (lf 237585) (lf 12685107373) (lf 843875) (lf 3473749)) (node (lf 1261025489527668744) (lf 6912794691) (lf 68726792478765) (lf 3506557)) (node (lf 8338730055520019054755) (lf 7449862223) (lf 132507192107185) (lf 442385)) (node (lf 91277957943850287122169894) (lf 8389369947) (lf 3178761) (lf 138551887888456))) (node (node (lf 385041) (lf 34638576148527) (lf 6644342821) (lf 3490145)) (node (lf 1286173) (lf 7969930299079227113608) (lf 1135037413930401964) (lf 1089576)) (node (lf 127005338427555) (lf 62128917192777) (lf 2007219) (lf 1187960)) (node (lf 16174686381) (lf 139103053766813) (lf 3522841) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 1396149973036711974) (lf 8523603999) (lf 3506487)) (node (lf 1319057) (lf 1450145) (lf 16108036326) (lf 3309935)) (node (lf 6375612447) (lf 5167996997) (lf 140203907735787) (lf 17046741118)) (node (lf 129205167022243) (lf 186923151294484) (lf 139104597278908) (lf 15435874344))) (node (node (lf 1105927) (lf 105016045559963) (lf 1585320401323032608) (lf 3490121)) (node (lf 10182728842672787832836) (lf 598085) (lf 1071986469458690250) (lf 3424633)) (node (lf 15100813469) (lf 15906480325) (lf 9372026984762366017710) (lf 16107044871)) (node (lf 15906218149) (lf 120410684874907) (lf 3162371) (lf 119859250413626))) (node (node (lf 9887797121271134814212) (lf 12685107357) (lf 7181492323) (lf 3408215)) (node (lf 32437673615379) (lf 127007486189767) (lf 68727060930637) (lf 3441023)) (node (lf 3020234789) (lf 16040730831) (lf 132507057856721) (lf 13422362641)) (node (lf 12819226795) (lf 6510321741) (lf 3260685) (lf 128657491050586))) (node (node (lf 1302673) (lf 69823216705567) (lf 195719646969892) (lf 3424613)) (node (lf 4093911069) (lf 8560262142083443753096) (lf 69826572574827) (lf 12483338298)) (node (lf 1333091880732508196) (lf 114912858317001) (lf 134155586912434) (lf 17046839422)) (node (lf 3691405347) (lf 1135028616763637916) (lf 3178785) (lf 131957099724906)))) (node (node (node (lf 1597587) (lf 11437260579116744491030) (lf 140202833862863) (lf 3178813)) (node (lf 1543675923) (lf 5033746499) (lf 61030211084331) (lf 3441009)) (node (lf 6375858207) (lf 6241787981) (lf 132507192058063) (lf 1105944)) (node (lf 3288703019) (lf 22951804950) (lf 69826438225983) (lf 17046683688))) (node (node (lf 581639) (lf 855787295844155546) (lf 123710025113761) (lf 3342667)) (node (lf 3691192343) (lf 109964384813188) (lf 1071985919098699946) (lf 3539321)) (node (lf 3422855203) (lf 5436465223) (lf 1974385) (lf 16912449543)) (node (lf 3288719403) (lf 990912328639266970) (lf 3227907) (lf 131953878499386))) (node (node (lf 1286277) (lf 1548461) (lf 7181459491) (lf 3359067)) (node (lf 102815008792731) (lf 1477220814650114056) (lf 139104396091627) (lf 1089543)) (node (lf 30239321546787) (lf 14966972615) (lf 8892402629997261095088) (lf 15033573472)) (node (lf 16040583343) (lf 68725987057693) (lf 3211535) (lf 139652607492186))) (node (node (lf 1433735) (lf 12819325103) (lf 61029808136231) (lf 3408231)) (node (lf 6241624093) (lf 58829979607107) (lf 62129856897071) (lf 15033475168)) (node (lf 58827831877675) (lf 132506252353741) (lf 3080313) (lf 14630469656)) (node (lf 11289668611578869858322) (lf 69825498701915) (lf 3195173) (lf 16107110512)))) (node (node (node (lf 73733) (lf 33539064487963) (lf 1008928926708908190) (lf 3350935)) (node (lf 10109040946669330530323) (lf 13624713411) (lf 13355938164705535279146) (lf 3391859)) (node (lf 14966579355) (lf 7315628109) (lf 140203773485287) (lf 12483354682)) (node (lf 7315267629) (lf 1794139) (lf 1720444884026638398) (lf 15033172022))) (node (node (lf 40134926082057) (lf 68723570860077) (lf 1013431976714698912) (lf 3342673)) (node (lf 18143619768329) (lf 4899528771) (lf 8389501035) (lf 3391869)) (node (lf 15235063971) (lf 6375989323) (lf 1657386792662171696) (lf 196625)) (node (lf 4228243499) (lf 53332555817037) (lf 3449251) (lf 119860189937736))) (node (node (lf 1679517) (lf 16980091037) (lf 15772442819) (lf 3342685)) (node (lf 120409073901723) (lf 128107132035271) (lf 139104127639725) (lf 1187973)) (node (lf 56628540153895) (lf 53331750412361) (lf 811059) (lf 15704662122)) (node (lf 11215841098488869093392) (lf 123709890977997) (lf 3326223) (lf 15033368672))) (node (node (lf 1695919) (lf 17114325151) (lf 1612349146650951718) (lf 3359083)) (node (lf 14832345243) (lf 120410416455883) (lf 61030076833839) (lf 15704563818)) (node (lf 10994736874783114616866) (lf 14698569923) (lf 68726792364093) (lf 16107044888)) (node (lf 12550824099) (lf 69825498701903) (lf 3522863) (lf 17046683768))))) (node (node (node (node (lf 1204357) (lf 34638307680279) (lf 69825364451407) (lf 3408183)) (node (lf 401425) (lf 1564849) (lf 1071984270166769830) (lf 3211631)) (node (lf 1302559) (lf 981897982156300482) (lf 110620845065368920025317422) (lf 16912449541)) (node (lf 102816082649251) (lf 22817767444) (lf 139104127525053) (lf 12482723880))) (node (node (lf 1220741) (lf 11584834534455803985946) (lf 1585320401457348640) (lf 3227975)) (node (lf 1677893651) (lf 1613893) (lf 130307900334251) (lf 3252619)) (node (lf 10625473221738958618640) (lf 14027432133) (lf 140203773452495) (lf 15436144742)) (node (lf 12684992683) (lf 122610379350171) (lf 140203706269886) (lf 16912449590))) (node (node (lf 368657) (lf 12685107357) (lf 876643) (lf 3490133)) (node (lf 1269787) (lf 6912860231) (lf 8389533805) (lf 3359103)) (node (lf 1351717) (lf 14027448523) (lf 132507192074449) (lf 1187894)) (node (lf 11879702699) (lf 6241869853) (lf 3178765) (lf 139651399532616))) (node (node (lf 647185) (lf 34638576148511) (lf 7315431461) (lf 3514795)) (node (lf 1946378261) (lf 8560226109437932765320) (lf 1135039063399170220) (lf 442373)) (node (lf 95668720124038) (lf 101553310987325458780586000) (lf 1859795) (lf 16912449553)) (node (lf 1080961229026328720) (lf 139103322218701) (lf 3162395) (lf 15436021862)))) (node (node (node (lf 1335431) (lf 1396149973036711958) (lf 123710025195727) (lf 3522871)) (node (lf 1450129) (lf 104466222547104) (lf 15638249672) (lf 3342703)) (node (lf 4228112411) (lf 6241755211) (lf 132507192090831) (lf 1187847)) (node (lf 837765199746654370) (lf 6375923735) (lf 139104060407996) (lf 15704342568))) (node (node (lf 73735) (lf 105015911211163) (lf 123710025212113) (lf 3162443)) (node (lf 85771907383428) (lf 630853) (lf 1071986469458690218) (lf 3449251)) (node (lf 1008894837821505680) (lf 15906611405) (lf 8855513644349823500462) (lf 16107233392)) (node (lf 15906349229) (lf 999920078253867210) (lf 3187075) (lf 123157785346106))) (node (node (lf 1286289) (lf 16980091067) (lf 6913024067) (lf 3424599)) (node (lf 50031738740763) (lf 927851487757353094) (lf 68727060930605) (lf 3473791)) (node (lf 10773096719422698307588) (lf 13893198023) (lf 132507057856689) (lf 13422960712)) (node (lf 16040452267) (lf 8389402717) (lf 3293453) (lf 131956025983066))) (node (node (lf 1433745) (lf 69823216672815) (lf 195720318058532) (lf 3457381)) (node (lf 6241394717) (lf 1663051) (lf 62129856929871) (lf 13422862408)) (node (lf 1333091880732508168) (lf 132505178595529) (lf 2072821) (lf 442392)) (node (lf 3691405331) (lf 1135030266232406172) (lf 3211553) (lf 15704457322)))) (node (node (node (lf 1597603) (lf 1531963) (lf 140202833862815) (lf 3277117)) (node (lf 1812111379) (lf 6644359235) (lf 61030076801099) (lf 3457393)) (node (lf 10805829787) (lf 7315529805) (lf 132507192058031) (lf 327687)) (node (lf 7315234859) (lf 188022797156374) (lf 210015244632158) (lf 12482723894))) (node (node (lf 1122439) (lf 846779546229620890) (lf 1013431976714764496) (lf 3178833)) (node (lf 3691175955) (lf 112163408068740) (lf 1941613) (lf 3187075)) (node (lf 2886000675) (lf 6376005711) (lf 62129856946257) (lf 16912539772)) (node (lf 3288719399) (lf 999919527894007962) (lf 3326211) (lf 12483231802))) (node (node (lf 1417349) (lf 1548445) (lf 15772475619) (lf 3391835)) (node (lf 120407194837147) (lf 1477224663142154248) (lf 132507057873101) (lf 1106053)) (node (lf 56627600613411) (lf 16040845519) (lf 1085498367919390896) (lf 15435874321)) (node (lf 1450033) (lf 8389369933) (lf 3244303) (lf 126458870415456))) (node (node (lf 1695879) (lf 12819325087) (lf 1612349146651181126) (lf 3424615)) (node (lf 10805813403) (lf 12175256455500821782594) (lf 69826572574799) (lf 15435874309)) (node (lf 58827831894059) (lf 132506252353737) (lf 3080313) (lf 15033171992)) (node (lf 1532083) (lf 6510338127) (lf 3457321) (lf 138554572243056)))) (node (node (node (lf 172037) (lf 34638576115755) (lf 1144037465621381278) (lf 3547567)) (node (lf 10403094675) (lf 15235326147) (lf 13355929156955920744490) (lf 3424627)) (node (lf 14966841503) (lf 14027432139) (lf 131407411994831) (lf 13422878792)) (node (lf 4094009381) (lf 1558297154291458122) (lf 140203773386943) (lf 15435874358))) (node (node (lf 79791760533807327459983364) (lf 68723570860061) (lf 1013431976446263456) (lf 3375445)) (node (lf 1261025489527685140) (lf 5302198343) (lf 7315742797) (lf 3416479)) (node (lf 11476983971) (lf 7449731147) (lf 1657386792661942320) (lf 1187864)) (node (lf 4228243495) (lf 68725987057755) (lf 3482023) (lf 123158724870216))) (node (node (lf 1679533) (lf 16980091053) (lf 15772442787) (lf 3318163)) (node (lf 120409073868947) (lf 128107132035269) (lf 139104396091597) (lf 196613)) (node (lf 56628003266595) (lf 62128917192783) (lf 24831082546) (lf 16107044881)) (node (lf 11216124826914795126800) (lf 139103322218715) (lf 3522835) (lf 138553498501216))) (node (node (lf 927837191354318982) (lf 140200551866543) (lf 131407277777063) (lf 3391851)) (node (lf 12684894365) (lf 120410282221763) (lf 69826438324303) (lf 16107044869)) (node (lf 102816082665643) (lf 14698569875) (lf 208915598770268) (lf 983064)) (node (lf 12550824083) (lf 69825498701855) (lf 3178801) (lf 139654889193596))))) (node (node (node (node (lf 1335429) (lf 30239992635415) (lf 69825364451359) (lf 3424567)) (node (lf 663569) (lf 1564833) (lf 1071983720075411622) (lf 3244399)) (node (lf 2214846487) (lf 1053955576194228418) (lf 110621361578709332567638062) (lf 16912523388)) (node (lf 129204361715875) (lf 22817570836) (lf 139104597410012) (lf 14630469672))) (node (node (lf 1351813) (lf 11584834533905444192282) (lf 12986944728738600452128) (lf 3342663)) (node (lf 1946329107) (lf 565315) (lf 130307900137643) (lf 3375481)) (node (lf 10625756950164884652048) (lf 14832771277) (lf 140203773452463) (lf 15704342535)) (node (lf 15906218155) (lf 121510733373595) (lf 140203706269886) (lf 17046683702))) (node (node (lf 630801) (lf 16980091067) (lf 811075) (lf 3539285)) (node (lf 32437539397651) (lf 98531217785703672605851654) (lf 7584194637) (lf 3383707)) (node (lf 2751766563) (lf 14027448519) (lf 132507192074417) (lf 12482723857)) (node (lf 12819243183) (lf 68725718605901) (lf 3195149) (lf 123159932829786))) (node (node (lf 385055) (lf 69823216705591) (lf 195720318304324) (lf 3375461)) (node (lf 4093878299) (lf 8560262138234951729288) (lf 1957999) (lf 1089590)) (node (lf 126455515504774) (lf 101553901283135817486237712) (lf 1859763) (lf 16912621692)) (node (lf 1466419) (lf 139103322218653) (lf 3244315) (lf 138553901154406)))) (node (node (node (lf 1597575) (lf 1396146124410372118) (lf 140202833862875) (lf 3391803)) (node (lf 1712273) (lf 4765294659) (lf 16108036296) (lf 3375473)) (node (lf 4228112407) (lf 7315497035) (lf 132507192090799) (lf 1105937)) (node (lf 1053937981860438178) (lf 22952001606) (lf 1139544861982818492) (lf 983080))) (node (node (lf 188423) (lf 855787295844221098) (lf 123710025212065) (lf 3195211)) (node (lf 1677910035) (lf 112713432342723) (lf 1071986469458493610) (lf 3473785)) (node (lf 2617548835) (lf 8707854109071898132676) (lf 9372026984762365821102) (lf 983047)) (node (lf 8707709976289488486564) (lf 999920078253867162) (lf 3195139) (lf 126456320278586))) (node (node (lf 1417361) (lf 139100906021037) (lf 6913024035) (lf 3473751)) (node (lf 50031738707987) (lf 1646665) (lf 8389501005) (lf 3506559)) (node (lf 94569074278532) (lf 14966972619) (lf 1085498367919587536) (lf 14630920282)) (node (lf 12819226791) (lf 6510321693) (lf 3326221) (lf 14630715482))) (node (node (lf 1695889) (lf 69823216672799) (lf 1892455) (lf 3506533)) (node (lf 4093878293) (lf 58829979623499) (lf 62129856929839) (lf 14630469637)) (node (lf 1333091880732491784) (lf 132506252353743) (lf 3080313) (lf 12482723864)) (node (lf 3959840803) (lf 1826911) (lf 3277089) (lf 138554169589866)))) (node (node (node (lf 873787397950718084) (lf 34638710399019) (lf 140202699612367) (lf 3277119)) (node (lf 3422724115) (lf 11880144576919061954627) (lf 13355938164705535475786) (lf 3482023)) (node (lf 14966595743) (lf 6241755205) (lf 140203907735759) (lf 1105960)) (node (lf 3288703013) (lf 1835225) (lf 210015244632126) (lf 13422362678))) (node (node (lf 1368199) (lf 855786745484361882) (lf 8302034753247350751392) (lf 3211601)) (node (lf 3691241495) (lf 112163609419908) (lf 7584194667) (lf 3219847)) (node (lf 87650737709102135901454371) (lf 7449747535) (lf 62129856946225) (lf 17046683655)) (node (lf 4228259887) (lf 1810525) (lf 3350935) (lf 138550948364346))) (node (node (lf 1679493) (lf 2072765) (lf 15504007363) (lf 3440987)) (node (lf 120409073885339) (lf 1477224663142137864) (lf 132507057873069) (lf 1187845)) (node (lf 30239724216359) (lf 8781650092566125297862) (lf 1085498367650955440) (lf 15436226662)) (node (lf 62125695688745) (lf 8389369885) (lf 3260687) (lf 128657893703776))) (node (node (lf 1433759) (lf 17114325179) (lf 1612349146651181094) (lf 3457383)) (node (lf 10537361557) (lf 12175328513094859710530) (lf 69826572574767) (lf 15436128358)) (node (lf 58827831861283) (lf 8265082710607389065360) (lf 3080313) (lf 15435874328)) (node (lf 1466531) (lf 8523620447) (lf 3162411) (lf 139654083887216)))) (node (node (node (lf 303109) (lf 34638576115739) (lf 1843297) (lf 3457347)) (node (lf 14161191059) (lf 13624729795) (lf 13355938164155175485482) (lf 3473779)) (node (lf 1318945) (lf 13758980293) (lf 131407411994799) (lf 14630838362)) (node (lf 7315365933) (lf 1558297154291458074) (lf 17114710238) (lf 15704342582))) (node (node (lf 79791760605864921497911300) (lf 1423171021246398492) (lf 1013430876934635680) (lf 3391829)) (node (lf 1261021641035644936) (lf 56630151028807) (lf 7315742765) (lf 3441021)) (node (lf 12013854883) (lf 6375989319) (lf 1657386792527724592) (lf 327697)) (node (lf 7449468967) (lf 53332555816989) (lf 3514795) (lf 128656283091016))) (node (node (lf 918828892453732484) (lf 16980091037) (lf 1053968771877191842) (lf 3408225)) (node (lf 837756402579759250) (lf 128107668906181) (lf 139104396091565) (lf 1089560)) (node (lf 56628540137507) (lf 53331750395977) (lf 2007267) (lf 16107315312)) (node (lf 132503030849709) (lf 123709890977949) (lf 3195157) (lf 139653010145376))) (node (node (lf 1187857) (lf 140200551866527) (lf 1071984270166999238) (lf 3441003)) (node (lf 14832378013) (lf 129207314784459) (lf 69826438324271) (lf 16107217008)) (node (lf 129204361732267) (lf 119860928987282) (lf 208915598770236) (lf 16912449560)) (node (lf 1548467) (lf 6376087631) (lf 3211569) (lf 1548467))))) (node (node (node (node (lf 1597573) (lf 34638307581975) (lf 8523604047) (lf 3473719)) (node (lf 1187977) (lf 12819243169) (lf 132506789404873) (lf 3285391)) (node (lf 4228128799) (lf 1679437) (lf 132507192090855) (lf 17046683653)) (node (lf 129205167055019) (lf 186923151294484) (lf 139104597409980) (lf 15033172008))) (node (node (lf 1613957) (lf 105016045559979) (lf 1585320401457250336) (lf 3457353)) (node (lf 1946361877) (lf 5167980613) (lf 131407411962059) (lf 3408249)) (node (lf 15100813471) (lf 14832738501) (lf 9372026984762366017742) (lf 15704580202)) (node (lf 15906250925) (lf 122610245066907) (lf 140203706269886) (lf 109963645616186))) (node (node (lf 630813) (lf 12685107373) (lf 811043) (lf 3359063)) (node (lf 50031738724379) (lf 127007083520195) (lf 7584194605) (lf 3408255)) (node (lf 3020202019) (lf 14966989007) (lf 132507191877809) (lf 12483436602)) (node (lf 11745452199) (lf 68725718605853) (lf 3244301) (lf 126458467762266))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 195720318304292) (lf 3391845)) (node (lf 2214830101) (lf 8560262142083443769480) (lf 62129856929895) (lf 12482723845)) (node (lf 26940786663461) (lf 101553901350691461298487312) (lf 1728691) (lf 17046683665)) (node (lf 3959873587) (lf 1008927827197264028) (lf 3277083) (lf 139653412798566)))) (node (node (node (lf 1335443) (lf 1396149973036613654) (lf 123710025195679) (lf 3440955)) (node (lf 1204243) (lf 5033730115) (lf 1925227) (lf 3408241)) (node (lf 6375596055) (lf 5436448837) (lf 140203907735783) (lf 1187975)) (node (lf 1417261) (lf 22952001558) (lf 2089087) (lf 16912449576))) (node (node (lf 319495) (lf 855787295844221082) (lf 123710025179297) (lf 3244363)) (node (lf 30238650343447) (lf 918844288368394372) (lf 1062978719843958954) (lf 3506553)) (node (lf 2885984291) (lf 1695823) (lf 9372022478413690945710) (lf 1106040)) (node (lf 1433647) (lf 999920078253801626) (lf 3219847) (lf 128655343566906))) (node (node (lf 1679505) (lf 139100906021021) (lf 7181459523) (lf 3490135)) (node (lf 10404224882845128286226) (lf 1477224663142154308) (lf 8389500973) (lf 1105925)) (node (lf 1368103) (lf 16040714443) (lf 1085498367919587504) (lf 15033171985)) (node (lf 16040452263) (lf 68725987057741) (lf 3162383) (lf 138553095848026))) (node (node (lf 1302663) (lf 11732412989545260630046) (lf 56631493189671) (lf 3359079)) (node (lf 6241361941) (lf 58829979639883) (lf 69826572574823) (lf 14630821978)) (node (lf 1400875) (lf 132505178579145) (lf 3080313) (lf 13422362648)) (node (lf 3959840787) (lf 6510338139) (lf 3457315) (lf 139653681234026)))) (node (node (node (lf 1089541) (lf 33539064487979) (lf 140202699612319) (lf 3309887)) (node (lf 3422740499) (lf 13356277955) (lf 13355938164705535475754) (lf 3359091)) (node (lf 12819095707) (lf 7315497029) (lf 140203907735727) (lf 1105974)) (node (lf 4094042157) (lf 1777864) (lf 210015244501054) (lf 14630469686))) (node (node (lf 1630343) (lf 1548349) (lf 1013431976714764448) (lf 3244369)) (node (lf 18143619768341) (lf 1630279) (lf 68727060930667) (lf 3375485)) (node (lf 11476967587) (lf 5302214727) (lf 1657386792662171728) (lf 17046757502)) (node (lf 7449485359) (lf 6510321755) (lf 3416479) (lf 139650460008506))) (node (node (lf 1417373) (lf 16980091053) (lf 15504007331) (lf 3490139)) (node (lf 102815008776339) (lf 128106595147973) (lf 139104127639757) (lf 1089553)) (node (lf 56628003282983) (lf 1712209) (lf 1085497268139327664) (lf 15704342545)) (node (lf 62125695672361) (lf 105181121531399715726917660) (lf 3293455) (lf 131956428636256))) (node (node (lf 1695903) (lf 17114325167) (lf 1612345298024710182) (lf 3506535)) (node (lf 12684861595) (lf 12175328519692063703115) (lf 69826438324327) (lf 15704342533)) (node (lf 10994520702001000833058) (lf 8855446076609906966672) (lf 2072701) (lf 15704342552)) (node (lf 1466515) (lf 6510338079) (lf 3309867) (lf 16912449656)))) (node (node (node (lf 565253) (lf 11584834534455804051498) (lf 53332690051153) (lf 3490115)) (node (lf 12013756563) (lf 14161633475) (lf 131407546245323) (lf 3506547)) (node (lf 53328528793625) (lf 14832738507) (lf 140203773485263) (lf 15033491552)) (node (lf 11879686315) (lf 12765570287955624935450) (lf 17114710206) (lf 16107044918))) (node (node (lf 79174032212100) (lf 1548475) (lf 1859683) (lf 3424597)) (node (lf 1261025489527685128) (lf 6912811079) (lf 68726792478797) (lf 3473789)) (node (lf 15235113123) (lf 7449731143) (lf 132507192107241) (lf 1187880)) (node (lf 7449600047) (lf 6241869901) (lf 3383707) (lf 13422755912))) (node (node (lf 253969) (lf 1564735) (lf 7315677253) (lf 3440993)) (node (lf 981871590655615122) (lf 128107668971721) (lf 1080994218401956012) (lf 327685)) (node (lf 56628540203047) (lf 62128917192781) (lf 2007251) (lf 983057)) (node (lf 16174686383) (lf 139103053766861) (lf 3490073) (lf 128658296356966))) (node (node (lf 139273) (lf 1144019321196232862) (lf 1071984270166999206) (lf 3457387)) (node (lf 14832345237) (lf 129207314800843) (lf 69826438291535) (lf 983045)) (node (lf 129204227498147) (lf 6241689621) (lf 208915598639164) (lf 17046683672)) (node (lf 1098981675118133396) (lf 8523604059) (lf 3162419) (lf 1098981675118133396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff614d82990951 0x15bc34b86c50d49 0x16e435e47ff8ab6 0x19a401c57b1003) (w 0x1ad42e848058ba2 0x201e00080670b5a 0x1eea404c15d02be 0x9942ca47bb8552)) (q (w 0x7cc11f822e9017 0x136426b805c901b 0x20463598632901f 0x16fc409c6a50ad9) (w 0x173a40bc647102b 0x1b1430048119022 0x82440dc6a51033 0x1acc2e1481d8ae6))) (q (q (w 0x207e00080490b52 0x208622c8301095d 0x11d2411c5a90001 0x16bc2e2482589ce) (w 0x1744413c0490b8b 0x6ac190805c8ba3 0x203a414c4ab0962 0xf7c02e482b849e)) (q (w 0x191c2df863a905b 0x20c6058820a905f 0x1194419c5bb0cd5 0x20de1528464906b) (w 0xeb241cc273045d 0x2841c1483b81b6 0x20fe34a8674907b 0x210605a80b31011)))) (q (q (q (w 0x210e33386bb0d4d 0x8c2422c5150b39 0xc842c2484782f6 0x16242b0822c9093) (w 0x1276221849c9097 0x125233cc6c50cf1 0x7fa426c4430972 0xe1423480a10286)) (q (w 0x12c2427c63d0cce 0x12d424b48518a0e 0x62425848538886 0x6c60d8817690ab) (w 0x16bc2d684450001 0x212618f88488b5f 0x17242bc44108cd 0x1b143374859864e))) (q (q (w 0x217612a858690b7 0x1a8c311485f8ad6 0x218635586c88c47 0xb0c1c6834108e5) (w 0x2196356857490c7 0x120a314c5bd0c51 0x156a433c4870a1e 0x1a54356486983ca)) (q (w 0x11a2436c62710d7 0xaf4239486f8882 0x21c61dd857e857b 0x21ce35486ab0d21) (w 0x1a9243ac8430ae5 0x1b0a43bc47310b6 0x21ee35288798d8a 0x190243ec6bb0c79))))) (q (q (q (q (w 0x190a43fc66b0d2a 0x21ec2b845bd8b7a 0x220612b805c8c87 0x16dc441c6a70ae1) (w 0x17ca443c63d110b 0xfc42cb486b90d6 0x222e2db86709113 0xe12446c2751019)) (q (w 0x1ae2447c01f0036 0x15fc35388918d76 0x143c2cf48938aea 0x17ce2dd85f2912b) (w 0x225e356883f08e9 0x1b0c2df868d0a71 0x16fc36185969133 0x227627985929137))) (q (q (w 0x227e1c6833f0b25 0x8ba450c4c310ad 0xd042ca48a383e6 0x1acc2f148a58b2e) (w 0x229e2dc86a88bc7 0x1abc2efc6630bbd 0x22ae26e805c9153 0x164a456c6bb0ccd)) (q (w 0xcd42c948af8c86 0x22c61fc8427066b 0x1ea2dcc5b90cbd 0x190c2ca48b3839a) (w 0x22de291859c916b 0x11d245cc3f50b2d 0x11da45dc44109de 0x110423948bd8882)))) (q (q (q (w 0x136c45548bf89de 0x7c00e886e9157 0x16fc33284689183 0x23162ca88c38d86) (w 0x164a463c8790cc9 0x9542c448c989fe 0x2336261857a9197 0xe72467c8c10de5)) (q (w 0x97c45c48d187de 0x19c2da85d891a7 0xcd619983348b6b 0x18522ecc2bf08e5) (w 0x19c13785d50d0e 0x235605886e28c2b 0x191a42dc85b0cc9 0x1aac32548d78d8a))) (q (q (w 0x23661e588028c97 0x1ada46dc5090b39 0x21f41c448dd90f2 0x16ec335846891bf) (w 0x12e437b466b8c82 0x238e13288b891c3 0x2192472c14f0909 0x189a2ddc6270b76)) (q (w 0x229c2b646278d2a 0x23a6321859691cf 0x223a475c8870709 0x145c2d248ed910e) (w 0x1a5c2ad45a584ee 0x23c635b88ef8b7e 0x302416c3e11059 0x95c41648f38072)))))) (q (q (q (q (q (w 0x162247ac5850b0e 0x20b402e88f784b2 0x23e647a84dd09b6 0x138247dc3270565) (w 0x23f6195805d07ca 0x220247fc8490605 0x141c3f5488184b2 0x240622084430fc6)) (q (w 0x240e14c831d0565 0x207a315c6b30c55 0x31c06682f105da 0x5c40ba839d0736) (w 0x175c32d8688920b 0xe02344c0670a06 0x221435c490790fe 0x242e25b89098af6))) (q (q (w 0x1194486c8030cd1 0x4c40cd881e921f 0x1ae42ad84670b02 0x16fc2db86970cce) (w 0x28c2b686a50d4e 0xe0c15582a5014e 0x110c25c88870702 0x1f41da87610e76)) (q (w 0x1d643b2870b0daa 0x244625c857a8d2f 0x15b435385b70d72 0x244e15f838c8b6f) (w 0x1d7448ac4e10aa5 0x1b0c2c984e509d2 0x1da42b686a50b7e 0x16dc1e0874d081a)))) (q (q (q (w 0x1d94045804f009a 0x22421c83ed0eb2 0xa2a34bc697011a 0x208a48bc25f046e) (w 0x1a5c3b048238b56 0x246615484648d2f 0x242248dc25f0459 0x247e3a8891d8796)) (q (w 0x1d943ac84b90d2e 0x200c35446978ec2 0x248e2b687609243 0x156a34bc56b0d2d) (w 0x170c02449258d32 0x24a647786a4924f 0x162a495c4430ffd 0x1744033492d8a7e))) (q (q (w 0x16b635a85ac8ba3 0x24be22184b508c9 0x207a498c1e70ab5 0x1b5403e80a3014e) (w 0x12e42be49338e16 0x12ec1558464926b 0x206c10544bb8886 0x56423b49378ae6)) (q (w 0x24ee12a81fe9273 0x24d249ec3cb0af5 0x23c05581ff046e 0x170c2d585a90002) (w 0x24cc1c183d50092 0x12e423282a50e76 0x1b5403e804b0db2 0x24fe25d84430e16))))) (q (q (q (q (w 0x21a449f82550ec9 0x5240a284430d32 0x18f433386b90e7e 0x24fe3ac86970286) (w 0xe041c182a51265 0xec43a649418976 0x16ac2e180490786 0x26c00083050b52)) (q (w 0xa94008808f013a 0x24fc0ff884f0156 0x1b6439d8941076a 0x1f4036804f0096) (w 0x21a40a1870b0daa 0x51433384bb0886 0x18f434c873f0292 0x1192047c7590d2e))) (q (q (w 0x13dc23a409d854e 0x23e442808e854f 0x14e22d4c8010cd1 0xfd42c945ab82ce) (w 0x23e04787608b87 0x119a333c4f708e5 0x1b0c2df88018cca 0x21a626f8586909f)) (q (w 0x119a442c3db0b11 0x1af449e493f90ea 0x236646c86689283 0x3724a1c4e50b39) (w 0x13a42c9494586f6 0x25262728472928f 0xe0209cc1390ad1 0xed421c494b8552)))) (q (q (q (w 0x253e40b838e929b 0xe0a4a8c0b1071d 0x2c43a14953910e 0x1a924abc38f12ab) (w 0x16e4354495991ae 0x16fc32389568b73 0x1cec2b886a98d4a 0x256e3b083ed12af)) (q (w 0xaa41c6882f0701 0x1aec34c482f857e 0x4422e495d8c92 0x198c304445d801e) (w 0x57423a46098c9e 0x39c211495f8882 0x258e22984a892c3 0x259636685bd0701))) (q (q (w 0x1b24339c6ab0ce5 0x1816355860492cf 0x156c23a888b0d31 0x56423a469982b2) (w 0x15b24b4c4411117 0x12cc23245b98b72 0x252615b894892d7 0x22ba42ac45b10a9)) (q (w 0x130c3ae496d89de 0x1a36362868c92df 0x11d2361c5370d86 0x24e24b8c20d0ab2) (w 0x130c49049398882 0x12cc2a949738ade 0x1d64284855292eb 0x16fc35b857a92ef))))))) (q (q (q (q (q (q (w 0x16dc3ac45bf8cde 0x130c23245b78a12 0x25ee488875892f3 0x19824bec4b70af5) (w 0x17b409146618cc6 0x25fe03385d50d0e 0x193434a867508e5 0x1aa439d4981871a)) (q (w 0x21de43b856c8d53 0xafc1c84983857e 0x174e2e98066930b 0x261e10588410411) (w 0x20224c4c0b10e75 0x83c10582c103d6 0x1f436a89890722 0x20244b8498b8e16))) (q (q (w 0xe44160873b0146 0x25c6385807d0daa 0xe2c103c20708f1 0x97c2d184e512e2) (w 0x92c434438b9316 0x13c10581e70e8e 0x97c34b8989009a 0x16742d0850f0a32)) (q (w 0x191c1c1838b0eaa 0x1b1431e86750c02 0x1ab435286bb0d2a 0x10041fe85710d4e) (w 0x1d0c3a683ff0ed2 0x13c1da895707d2 0xdf2027c95b0096 0x82a1bec00f0026)))) (q (q (q (w 0x13c3b0438b8c12 0xfa64438380809f 0x1a6a300c6950d25 0x18f62ad859310c2) (w 0x19ba33ac87b0b25 0x20fc3264693902a 0x1a5e287859c8c9b 0xe22167c2a9059d)) (q (w 0x14642ce43898552 0x218604f80dc902b 0x182a434c25f0515 0x3a4211460b8c36) (w 0x130c2df88be910f 0x198c36685928b7f 0x1aac33448bf8c9e 0xe04401863e8cd3))) (q (q (w 0x18fe355863e9007 0xe0a4abc44112f1 0x131c233495b816e 0x19ae335838092e3) (w 0x191c15b89550721 0xe54362874b05c2 0x1a9415182a90e76 0x21c1da856d07d2)) (q (w 0x1d8402783db011a 0x191e3598680810f 0xe32340c2750b4d 0x11923a5c55b12ba) (w 0xc1242dc47310b6 0x20d434e49798532 0x173e35985ce906b 0x24c6498895d12a1))))) (q (q (q (q (w 0x257622084430fbd 0xeb41d7829f0609 0x2626397807a853f 0x156a4c5c2450b11) (w 0x9dc2cf4835906a 0x145c13d859e931b 0x22ce01a88b2931f 0xe32492c6bb1249)) (q (w 0xf9402e49918662 0x1b0c405499387c6 0x9b420485968d87 0xf44443857e932b) (w 0xe4a443c6bd0cbe 0x265e15f856d12b2 0x266602c805709bd 0x8d411680f71051))) (q (q (w 0x266e22084749053 0x19ba4cec3730aa9 0x7cc116466f8d1a 0x267e0c4822c8d1b) (w 0x19a4d0c3f1115d 0x13dc2c948119022 0x8c40fc818c9347 0x14642d349a5845e)) (q (w 0x1aec35c857c934f 0x26a61da84228d73 0x8b24d5c3bb0af5 0x4ec11649ad831a) (w 0x9142c349af827a 0x6d40d982089363 0x1242e285fc9367 0x16b400045c583b2)))) (q (q (q (w 0x26d625b857c8b5b 0xe324dbc8e70d21 0x196c2e549b987fe 0xfec2cb45cb8092) (w 0x8224dec26d1377 0x16824dfc1bf037a 0x6940c649c1881a 0x173e2e780669387)) (q (w 0x8b24e2c56b0b0d 0x135402e49c78302 0x46411749c989a6 0x1ae635c86a69397) (w 0xec233dc6bb0cf5 0x1ae42b849cd894a 0x19fe34a867e8d73 0xbfc229851b0951))) (q (q (w 0x27462af83aa939f 0x10ca4e9c4d10b0d 0xffc2cb49d5872e 0x240e013890293af) (w 0x5324bcc31d12f1 0x9c15a414d804a 0xabe01382ae856b 0x58a159c0270565)) (q (w 0xd40b24163806a 0x4ae044812a82cb 0xfa0c8c1910361 0x22c0f1403f8066) (w 0x2ae01180aa8363 0xdd20f1c08d06ed 0x9c1584375811a 0xb2e01b82ca8563)))))) (q (q (q (q (q (w 0x2a2013c02711f5 0x6401e40a98036 0xd960428364807b 0xea1b3c08506cd) (w 0x2141b1403b8032 0xb1601882c486c7 0x7620a5c01d0295 0x20409241d98106)) (q (w 0x48e0408122824b 0x76a1bbc45310a1 0x15ac46541db8106 0x2026017880890a3) (w 0x216a420c02d1081 0x16c4000485b8882 0x62d980008b63 0x1222d9c5c90091))) (q (q (w 0x173402445c78b8e 0x17262ea80668093 0x262033c5d700cd 0x17bc09a40998bb6) (w 0x7062fc81c0826b 0xa520f8c5ff03e1 0x187414a45cd8c3e 0x175634e855a852b)) (q (w 0x156a2ebc69b0ab5 0x1a842ad45db8d3e 0x4d634a81348ab7 0x193a14ac6950529) (w 0x198c32b45ef8cc6 0x173633185cc8bf3 0x2622f0c61b0bc1 0x186c0e040998c36)))) (q (q (q (w 0x17fe36286508383 0x194a306c6bb0c19 0x1aac2eb461b8d76 0x17d635985f48baf) (w 0x17720f8c6b303e1 0x1ad42f845dd8d6a 0x187635a862c8be3 0x16ca2d8c6a30b61)) (q (w 0x1a1c2e445b38d0e 0x19e32d80668b93 0x122000c6190001 0x1cc00a40498c32) (w 0x1866367801480e7 0x52014c0290029 0xd400a40338066 0xde01b8014806b))) (q (q (w 0x52037c06f0029 0x1c3400a407180e2 0x18b638780148c3f 0x52327c71d0029) (w 0x1c5400a46518e32 0x195e39180148ca7 0x5232dc7110029 0x1c9c00a46638e36)) (q (w 0x1a5639b80148d0f 0x5234dc72f0029 0x1ccc00a469d8e3e 0x1a8638b80148d3f) (w 0x1ea00ac72b0029 0x2c03d40098012 0x36006807a8017 0xf203dc6d300f5))))) (q (q (q (q (w 0xac01d403d8056 0xee03f803c8057 0xfa015c07f0055 0x5c30c403d8042) (w 0xa63688028807f 0x187a010c0210065 0x1b6431640338dae 0x1ee36c807a8c33)) (q (w 0x194230fc6ef0c9d 0x1b84329462d8dd2 0x194637a86568c9f 0x198a329c6dd0cb5) (w 0x1be434346578dd6 0x198e38486948cb7 0x1a72343c7010d35 0x1c1434f46958de2))) (q (q (w 0x1a7637286a08d37 0x215a00ac6fd0029 0x694258469f8292 0xc0415046a18952) (w 0x1aae22089248d47 0x1ace01b80350909 0x1a5235ac05901b9 0x12aa35dc61f0776)) (q (w 0x6c40d386c5833e 0x1dc405887968363 0x1b4e22a847c8d9f 0x1b6622d81f50ad1) (w 0x1e443f389390f49 0x1bbe13285968dd7 0x1bd626184b90fd1 0x196c382c44308c9)))) (q (q (q (w 0x1c3e25c84648e1b 0x1c143f7471192ba 0x1c5e08c80dc8e2b 0x1bbc3cf89470f39) (w 0x1c6e25c87ee8e33 0x112415347158e2a 0x12c4350818a854f 0x1c7e03c834d0e3b)) (q (w 0x12aa391c9c90951 0x1212393c1891392 0x454095416182c2 0x1cbe01c816c8e57) (w 0x20a2399c4b90f39 0xeec3e647378312 0x5f425648298fb2 0x23ee0f3820882fb))) (q (q (w 0x1aaa49cc6ab0d4d 0xaac1c049d983ce 0x18924eec3c913b7 0xc419b82c50002) (w 0x48c2d985ec866f 0x1bbc49286c68c4b 0x162412c880e93bf 0x1a7a4f0c58504b3)) (q (w 0x2c30f49e3897a 0x1d363a6800d0012 0x279640788810b0d 0x279e0428081084d) (w 0x24924f4c0cd103d 0x99c2e849eb8886 0x75429d49ed84d2 0x112427b863c93df)))))))) (q (q (q (q (q (q (q (w 0x27c6132820a8c7b 0x27ce35786610841 0x10824fac159054d 0xee61dc835d86ba) (w 0x201a4fbc3570841 0x24924fcc15702a6 0x7842a949fb889e 0x1d4c39085d093fb)) (q (w 0x2806134859693ff 0x21ee2b7887b0ddd 0x209a501c3b71295 0x202a1e4c3cd0792) (w 0xefc4ed4a0589d2 0x28264078586940f 0x27841ef83e113c9 0x282e01c82d493cb))) (q (q (w 0xd2506c03902d5 0xa2a507c00d0012 0x5fc2554a11822a 0x113c2eb417f88b6) (w 0x2856154846a9427 0x5a250bc3350841 0x1faa0dec1b7037a 0x20c0b64a198886)) (q (w 0xaa41c2416d80fe 0x200647788009437 0x62a50ec649071d 0xfd41c74a1f8276) (w 0x16be22385ae9443 0x16b2511c33f0719 0xaac1528927014a 0x20141e489530702)))) (q (q (q (w 0xfe450b43c98b9e 0x227e203889e942f 0x108a512c83f0ba9 0xe3a513c111020e) (w 0x235405e4a298122 0x109a00cc01b0032 0x285c19a83cf0c4a 0x13dc3f148d587f2)) (q (w 0x209c46a88049457 0xd761e7835c91ab 0x193a516c00b0d0d 0xaec1694a2f8016) (w 0x6d40b5435986b2 0x28ce01c80be9463 0x15f240ec1591039 0x174251ac239099e))) (q (q (w 0x108450b82390626 0x99c134857f0af6 0x79c4f84a378b2e 0x28e6267869e93e3) (w 0x28ee19a833f05a5 0x87a4f7c4f513dd 0x64e11c857d0326 0x28f615b82d30e91)) (q (w 0x5642b7881b11f5 0x28ee01c8a3a947f 0xe72520c1190761 0x9944184a43818e) (w 0xef61de8a42948b 0xec2520ca410755 0xd140f14a438e2e 0xa4e14982c483c7))))) (q (q (q (q (w 0x291e0eb84cb0a71 0xaba524c2b90719 0x11d218ec299063a 0x23ea0a9c44d02a6) (w 0x11c41c64a4b82b2 0x130c2d5885688e3 0x256c1c745ab9176 0x15f24adc64b0c7e)) (q (w 0x249a265c2390996 0x293632f888706ba 0xf44527c23b0afd 0xf3c264857a94a3) (w 0x4ce0998178879f 0xb4e19a833d05a5 0xaa529c0490c71 0x13a42ca402b8b82))) (q (q (w 0xc4016839094ab 0x282412b899294af 0x110c4774a5993c2 0x2976154892e94b7) (w 0x297e13384f50b29 0x298604280830a75 0x298e49788c7128d 0x29664f083e514b1)) (q (w 0xb2a532c63306c5 0x23ba533c29d0696 0x29ae4028a698b5e 0x29b635b85ff0735) (w 0x1b2410f84910b29 0xb543a444918c1e 0x11fa16ac08500fe 0x159438e460f8a0e)))) (q (q (q (w 0x209622488248e3b 0x83215cc2b90721 0x2012537c20b0376 0x196a538c33d0222) (w 0x14e222ac45508ae 0x6ec0da88bb0cde 0x29c20dac4ef0986 0x3c42e2466f904e)) (q (w 0x14e40cd83150366 0x16ac2bd857d14c2 0x215c23288c11176 0x19a433988910c02) (w 0x130c36486c70d96 0xd8a2d5c4ef0882 0x171619e830f07ea 0x15ec188841f06c5))) (q (q (w 0x171423288330d7e 0x298429b85cf0c66 0x6d408884410986 0xcf415f80310b2a) (w 0x171627785ab0b26 0x1d7a337c0310cdd 0x3c40cd866f0ada 0x23042bd857d062a)) (q (w 0x229c448885708ca 0x1714348868f0cd2 0x6d42c984410986 0x6d627785ab0b2a) (w 0x107c31c82a906c5 0x3c40cd8049066a 0x215c2be8a610a6e 0xc5445688910d22)))))) (q (q (q (q (q (w 0x16fc3388673003e 0x164c0da847310b6 0x130c22084ef0b56 0x2c0048694836b) (w 0x15844d845ab8ea2 0x8cc0e489c28b7f 0x26dc29b45c59146 0x8bc0d182348d1f)) (q (w 0x216e07c82328d23 0x10f24d8c9250c05 0x97442c49b786e6 0x21662c3858504b6) (w 0x29c616082c3100d 0x19361c8864d08ed 0x138602c805709c1 0x207a539c4c30029))) (q (q (w 0x168253ac2ab054a 0x14642cf4a7784ea 0xb940f182e894f3 0x7f60fe858683c7) (w 0xb9622284471045 0x11f4240851302c5 0x794058893685d3 0x1c00280030d0e)) (q (w 0x29ee1f6838e926f 0x1a1a4a5c3d31295 0x1c00280030ae2 0xd94090842894fb) (w 0x79452d86f894ff 0x7f42688a7d0d4a 0x117c1c041fd8ac2 0x296e2bd887d124a)))) (q (q (q (w 0x26fc34181590a05 0x202c413834111f6 0x1b9411c86ef04ca 0x1b5c00b81f30dd2) (w 0x1a0e07883d303ca 0x296a540c9eb0df1 0x28c36e4a5b9122 0x117c49383851046)) (q (w 0x1b5c3688017099e 0xf541e98447088a 0x117c34186b888bf 0x2a0424788ef14b6) (w 0x21e4353887d03ca 0x1a1c2b886a51032 0x1b8400380050006 0x1400181fd0d36))) (q (q (w 0x194a0fec531000e 0x167c12f86e5126e 0x117e00380050006 0x194437c84490ffd) (w 0x1c2422f850f0a12 0xc34381e503fa 0x12aa0fec007000a 0x26fc2ca4683830e)) (q (w 0x7f453946dd84d6 0x24de00380050006 0x82c413810f1009 0x64c3778a5f114a) (w 0x1b5c368801704ca 0x18340fe801503ca 0x3c4352881910f2 0x24dc2bd83d30afa))))) (q (q (q (q (w 0xc53e86a71122 0x1682540c007000a 0x7cc3164a7b94f6 0x29ec38482651507) (w 0x2064105825f11ae 0x1c00280030d4a 0x1a740598a7d03ca 0x29ee0018007000a)) (q (w 0x14001891d0d0d 0x372542c937000e 0x10342d083ad04f2 0x1b9430f8a810e12) (w 0x1442bd83b50782 0x1c00280030ace 0x2a143788213126e 0x1af44538a7c80a3))) (q (q (w 0x9d44e0405180a2 0x2ee05880ba926f 0x1434d80511505 0x1192028c003000e) (w 0x257c538437f86fe 0xe3c1c68651016a 0x5c209807b0a4a 0xc53d86d70da2)) (q (w 0x13941f68007000a 0x95414549c186a6 0x4744d44a8180a2 0x1bc412a8a810b12) (w 0x14e40e989b31382 0x7942b0859f09ca 0xfb402881fd002a 0x2064356883f0c02)))) (q (q (q (w 0x1abc33086a511ae 0x1c002800314fa 0x1bc42cd845e8de3 0x1442b0885c88bf) (w 0x29f222fc45f0966 0x117c38483ed0cea 0x19d42798a6a8ceb 0x1b4400b826b04da)) (q (w 0x1c2453d81e50dae 0x5453e86a508be 0x1c002800303fa 0x21e422f87090b2e) (w 0x117e1f68a7d0d4a 0x794368801714d1 0xfe42c9467594f6 0x19d440246f189e6))) (q (q (w 0x12cc29b83330ceb 0x7f400a86d70da2 0x21e42c986ad0c02 0x140018a7d0d4a) (w 0x9542b08587000e 0x13cc33a405180a2 0x5436b86d100a2 0xc53e86a503fa)) (q (w 0x9ac1368007000a 0x117c12f85a080a3 0xe0a028c0510e12 0xe020fec0f101da) (w 0x194a187c30f0622 0x2064028820b0162 0xc0f28a7d0d4a 0x14ea028c005000e))))))) (q (q (q (q (q (q (w 0x14434e445f9366 0x14600380050006 0x1a6229dc2691375 0x1b8433ac4e70892) (w 0x9d437481e70d33 0xc32880150dca 0x148c00380050df2 0x1b8603d851f0a2a)) (q (w 0x18b442ec23f0459 0x1c002800303ce 0x1b9434c89a980a2 0x1944029818d0dc2) (w 0xc28a80150a46 0x147c37c8007000a 0x9d431646e180f6 0x1400181e71352))) (q (q (w 0x9449d49a9800e 0x8b24d9c0510046 0x225c2b749bb848a 0x1a64372489782b2) (w 0xc0028651002a 0x148437c89a9000e 0x1b8428b81cb0a4a 0x104c2d046998dca)) (q (w 0x184c11e46e184f2 0xf2c4b949a98b66 0x15c44ac89509383 0x1c00280030ca6) (w 0x29ee52d888294d3 0x9e42d083ed14d1 0x1c00280030d0e 0xe3a34cc6e50d32)))) (q (q (q (w 0x1a642ce4a69816a 0x26ce2b589b294fb 0xcec540c28f05e5 0x1a6634c859e9507) (w 0x1a6c37481e714f5 0x1c040018005000e 0x1ec20a84110d76 0x1a6413a827704f2)) (q (w 0xc53e89b30d36 0x1a663728007000a 0x4ce10f89350265 0x133410fc3d30af5) (w 0x17dc099823b124e 0x26fc08780670b9e 0x1bbc452820b0412 0x21e440c81930b2a))) (q (q (w 0x1a9c35288910c1a 0x1b5c36880170ae2 0x1a64384826503ce 0x4ce37487010dca) (w 0xc09989b30d35 0x8ba099c007000a 0x165c1ce825f0186 0x25641c8419387e2)) (q (w 0x1ba618a857a8d77 0x9b4105810f0b2d 0x29f619a836294f7 0x15fa542c4fb0b9d) (w 0x2452543c237076a 0xd2c1a2848d06ee 0x139423f84850592 0xa0c2ca816300f6))))) (q (q (q (q (w 0x8b412f827104e6 0x21e42ae805300aa 0x8fc0ff856f0d4a 0x9402880230266) (w 0x1a6438480051366 0x1be425c870c80ab 0xd1600380050006 0x61c28381630909)) (q (w 0xe416882b7068a 0x14001864f0552 0x58c23f4345800e 0x11fa37cc1870a0e) (w 0x1be40c68513038e 0xc1a28657090e 0x14e0298007000a 0x26a21a2c4e910a5))) (q (q (w 0x204223fc6d7002e 0x13cc2ac836314f6 0x6f4233853d0e5e 0x11fc0a48197148e) (w 0xf2c1e983d50d72 0x1b5c36889730986 0x17cc30086a7115a 0x1a9440c88790d5a)) (q (w 0x14c02a46f98ade 0x189c35388ad0aba 0x1be437e856f0d5a 0x8fc0ff864f0ca6) (w 0x1a6c01280510046 0xc00280071366 0x1a6438481330426 0xf5423f40538dca)))) (q (q (q (w 0x1ae42bd869f07a6 0x1be6053895280ab 0x1334267857908fe 0x2014081807a88ff) (w 0xf5430f882705fe 0x61c23f857f0782 0x140432d84ab0952 0xc27284ff09ee)) (q (w 0x1b440038005002e 0x133c25982130dae 0x56402a8475099a 0x20fc02986510882) (w 0x1a9c35688ad1122 0x157432786530ade 0x26cc11f869b03fe 0x1c0028003004a))) (q (q (w 0x1a6438480510046 0xe09982130dca 0x1c02002c3cb0701 0xfbc4a840038006) (w 0x5e0e5859e800f 0xe0a011c33d08e5 0xf042bf40258782 0x14e152838080a3)) (q (w 0xd9a02ac24b03fd 0x7ac492407b8662 0x41c08485968267 0xd9e1a984a8820f) (w 0x142c254447f8756 0x4c40f8469985fe 0x15320f8c8ef012a 0xffc1c746d186da)))))) (q (q (q (q (q (w 0x1b9627b85948daf 0x232237ec0dd0759 0x10342ce4701880e 0x150e2a1859c8e13) (w 0xe4505807b05a1 0x114c28e868280f7 0x14760a2881e85a3 0x6f423a48118292)) (q (w 0x1a7c28e41bd82ae 0xcf41c7451d90ae 0xbdc2e6469f8722 0x10822e6c8630582) (w 0x246c2ca491587ea 0x246e00180711386 0x19424d9c00314b1 0x249433184410a32))) (q (q (w 0x15b427286a71342 0x1a5430f88ff0e3a 0x1c40398993105a 0xc0f2861909b2) (w 0x9742b581f30b12 0xc3438619101e 0x15ac30c82588e3b 0x5340ff42598006)) (q (w 0x15ac12c80ff11ff 0x1864407825d09b2 0x121212cc0030e3a 0x23ba26cc4530a32) (w 0x165c2c98493043a 0x186c43c839d0736 0x18b42b886a70d4a 0x1a5430f85c507e2)))) (q (q (q (w 0x196c1f283e101f2 0x8762c183b504b2 0x246c316821b1249 0x19ec43c88530b2a) (w 0x13a42b786a70d4a 0x87445580150886 0x160c12c865b0c32 0x225c327421d8006)) (q (w 0x110c27486b30ca2 0x186445580150a5a 0x163c32d807100e6 0x14fc29644938006) (w 0x18f432884850902 0xf8434a861f07e2 0x79434e849307ca 0x1c4039821d0aca))) (q (q (w 0x196c2c78035006e 0x249201ac00304b2 0x17dc2d6819103de 0xa3c0dc8067100a) (w 0x12544298539025e 0x19ec300846708ca 0x1a9c3568335115a 0x1654088856f0d1e)) (q (w 0xfc2218643128e 0x13a425980290066 0x24a2097c0150cb6 0x110c0ff857303ca) (w 0x22ac32d80ff029a 0x186412a858704b2 0x162400186870ad6 0x161a0c8c56b04aa))))) (q (q (q (q (w 0x15ac12a819109ba 0x214421685a08323 0x4ac2c3812f0cc6 0x95403786191412) (w 0x4ae00181910ad6 0x1a1c09580fd0b11 0x3f62b582550516 0x108c21483330ba5)) (q (w 0x54405780b70b62 0x23ec10589fb02aa 0x28c40c866103ce 0x1a9c35286af0c5a) (w 0x196c2b6827512a6 0xd412c86950cc6 0x21442c383b51326 0x1a1c32786530d3a))) (q (q (w 0xa4019803f00ae 0x97c2b582550c32 0x24aa057c00301fa 0x9d4316812b83ce) (w 0x1a742c380350cc6 0x282432d80fd0d0e 0x15ac12a8619015e 0x15ac12a85890006)) (q (w 0x69c19584de806b 0x954428858704b2 0xd601a81910ad6 0x15b4352887911c5) (w 0x3de07b80dc815f 0xe3207ec3ff0b25 0x1104477412f902e 0x69e001882a8323)))) (q (q (q (w 0x1720dcc003101d 0xc416405d8006 0x96600188f8843b 0x22aa249c0031101) (w 0xc47e44df8006 0x18f600189c88b07 0x1aca329c0031325 0xc01b46b38006)) (q (w 0x1ce0018072806f 0x1c8a037c00300dd 0xc038471d8006 0x1c8e001873680e3) (w 0x2782393c0030e4d 0xc50747378006 0x20ae00188f4901f 0x2822416c00313c9))) (q (q (w 0xc42c48818006 0x82427288e48007 0x24ba42cc2651016 0x16c2455c56f1086) (w 0x11aa472c13303d2 0x1a7247ac01f003a 0x1d0c0058009001a 0x23f6292898c91f3)) (q (w 0x27248dc2790b41 0x7b4492409d899a 0x179c2d885af019e 0x6fc2e485d3100a) (w 0xcec085809301c6 0x186c1cd839d0b2e 0xcac080805c8b93 0x132411d89268bcf))))))))) (q (q (q (q (q (q (q (q (w 0xe7a4c9c57b0afe 0xb121cfc3bb07e2 0xfd42c9838d067e 0x91c124805c9387) (w 0x27860c484ae9393 0x1e4c3db89f50f5d 0x27ee25a849493cb 0x702504c24b0d19)) (q (w 0x9ac27a81d502aa 0x283e1d6874c8383 0x20c252cc9af02c5 0x25da544c9250c06) (w 0x23404584b30972 0x2a2e06d83b092ef 0x25f2546c29b0565 0xf042bd497d8796))) (q (q (w 0x200e25b8802951f 0x1d32487c4c3121d 0xf2c3a8840d0782 0x1a9c448857b1523) (w 0x1a403684c30ada 0x2a42549c76100d6 0x2a46035806900da 0x39c54aca5306c9)) (q (w 0x22c2db8552952f 0x1d745488761011a 0x2a442bd45b79526 0x12cc2b686a71122) (w 0x1d1a2dbc5b70ec2 0x66c18a822d13da 0x1194233823701e2 0x12cc251857b0afa)))) (q (q (q (w 0x10fc385807d0daa 0x1d642a9825f0aca 0x165c46484e509ee 0x22b444888790b26) (w 0x15b43ae86a70d4a 0x2340458755036a 0x1d842db876907da 0x23c25c893e8947)) (q (w 0x128c229808f8eb2 0x23a251c761087e 0x283a047c761087e 0x1b4050809b004a) (w 0x128c2b1806b00d2 0x15f42a9896e8b6f 0x1d341d584a1094e 0x5340ff823700a2))) (q (q (w 0x1ac034804d00da 0x158c2ae808d0116 0x16dc44884a30aca 0x1d842b686a710fa) (w 0x23c22c845b0c32 0x23e22d897a8117 0x8ca250c4b908cd 0x8dc47f44a381b6)) (q (w 0x15942ae804d0afe 0x21f41c180a1011e 0xed42b686a71122 0x11a2045c7610116) (w 0x1612047c56d1086 0x21c42844a789a2 0x22e0458765010f 0x24fa2dbc2550b19))))) (q (q (q (q (w 0xf6c027496f896a 0xc041d5404f90a2 0xccc1a0853692f7 0x20ee1bd883a8667) (w 0x227e46b8879113d 0x1652507c3411445 0x14f2511c4f504d6 0x7a452d4a9186c6)) (q (w 0x15ec18b819d1266 0xe4414683830afe 0xe0435288d712aa 0xed43a1887d0e76) (w 0xfb404680890872 0x1d9435388910d52 0x12a2027c923009e 0xe6c2bd82eb0966))) (q (q (w 0x165c086838e8113 0x186406d818a811b 0x372026c06b009a 0x12c026800f0312) (w 0x131c493404b80d2 0x12e180804a809b 0x28da30cc2ab07d1 0x22443308a5107ea)) (q (w 0x1b5449186a70d5e 0x13c3a8870b00fa 0x1d943a883cb0e8e 0x1d4203ec04f010e) (w 0x1d32354c04f11a6 0x1b4175839f0096 0x13c3a8806b00d2 0x25a43aa404b8186)))) (q (q (q (w 0x12c25484e50a0e 0x12cc3ac822d101a 0x186c41f857b1222 0x15c435386ad1122) (w 0x7cc3a186a90e7e 0x1d74045807d047e 0x21c3b283cb12e6 0x190c3b0804f0ea2)) (q (w 0x6ec4cd404b8ec2 0x25ba034c5010b2a 0x2494324406b8886 0x1f614e82ca80db) (w 0x13c3a889c10ec1 0x247a045c0870eca 0x1da43b08977009e 0x1d94045875d0096))) (q (q (w 0x9d42cf404b810e 0xe02043c509009f 0x624255408b90fa 0xe7e125858c8597) (w 0x4dc0a646a98ad6 0x4f609e81628dab 0x1082385c3f91191 0x83239dc3f10776)) (q (w 0x1784322473f83ce 0x1916005880e8bc3 0x1aca3a1c04b1165 0x12c004800d0016) (w 0x2400686508e8f 0x11523a8c04b0016 0x71c50f445588a6 0x1d6622d89e08eab)))))) (q (q (q (q (q (w 0x199a0b0c45702c1 0xd4c38f46678892 0xcde14883368e3f 0x27fa3aec44313f5) (w 0x2044bf47618de6 0x1da601789f88ecb 0x2042407c03114e1 0x15644724811803a)) (q (w 0x149c03c85289167 0x14a624787108a4f 0x1912388c1e710b1 0x2434d46458096) (w 0x2166025800b001a 0x2162472c1d10a55 0x147c2ce491f84f2 0x24ce290898c9247))) (q (q (w 0xb0c160860b130d 0xfaa305c74b0ab6 0xecc1d580f9064e 0xf043e249559206) (w 0x110423249698796 0x25de26187b092df 0x3724bfc05707d5 0x261e1d983ab01f2)) (q (w 0x23c42bd498d8abe 0x27861e584c311e3 0x1c3a4fcc31f0609 0xbac426470f8886) (w 0x2494363859893f7 0x5bc24b49ff84ca 0x4a431e8552943f 0xe2a538c04b0862)))) (q (q (q (w 0x2a521c5c26503ce 0xaac07682c3099e 0xe342bd857f122a 0x224433083810706) (w 0x1b1c366863f0c96 0xf2c1fa882f0d92 0x24a60f389288d9b 0x7742a94a938ae6)) (q (w 0x5640ae814a9533 0x2a6e0f3892482bb 0xeb249cc9390ad9 0x3541194a9d822e) (w 0x3cc21c4a9f8ac2 0x121c1b9854c9543 0x2a7608d8a9c9547 0x16b405280c50131))) (q (q (w 0x34c1d64099904e 0x12c17e805d07ba 0xd2c14e8302818b 0xc3c0ce882681a7) (w 0x221c2bf857b100a 0x26f438085010842 0x197c1fa85c30796 0x12c39b429d8d92)) (q (w 0x1cde0e4818a8e03 0x12b42cf8aa588b6 0x2a9e02585090e3a 0x2a962548aa50959) (w 0x2c004800d0c59 0x72c0c54aa98096 0x58a555c4af0952 0x159424086d3039e))))) (q (q (q (q (w 0x120608d89ca839f 0x28ba369c56d0f41 0xeba4e5c04b001a 0x8a402e821d05fa) (w 0x93e025824f049a 0x17aa517c3cb1221 0x2dc09180a90bba 0xe0c2118a2901ce)) (q (w 0x177602589c88153 0x12c20a84171311 0x12c0068a2c8bd7 0x27260d481fe9313) (w 0x120a250c4430941 0x120e24385110592 0x69a514c19d1351 0x12c0dc41a78096))) (q (q (w 0x176025805c8373 0x87201ec04b0079 0x12c12c421d8096 0x124e025849284b3) (w 0x160a26fc04b09bd 0x12c31e45838096 0x194e02586528c7b 0x22006c04b0019)) (q (w 0x12c00540098096 0x1c76025871c8017 0x1c9a391c04b0e45 0x12c41547278096) (w 0x20b6025882c9057 0xa440c04b1101 0x12c4d940038096 0x12e02585e69367)))) (q (q (q (w 0x12bc0e5850b1395 0x116c32745e78952 0x1a222f3c5e708b2 0x1742516c595114a) (w 0x45c06f4aad85da 0x14942cf4aaf8466 0x2ace13b800a9563 0xa06140859b0871)) (q (w 0x125a0c2c1850015 0x1b1c33d85d7042e 0x136c24942178d92 0x207a26dc5890b0a) (w 0x7b40f7823b0472 0x271a111c2250446 0x1a843aa4225849a 0x35417e805c938f))) (q (q (w 0x254a55ac3ad0756 0x94402e4ab7876e 0x1aec2b64ab984a6 0x2aee13c859e8d77) (w 0x62a542c4fd1509 0x4fe25684a9027e 0x2f2062c40f0189 0x22a601c85751152)) (q (w 0x2aaa55ec8911355 0x143c2d14abf8602 0x2400686629583 0x2b160e285529587) (w 0x167a563c4930b15 0x178c0674ac98a2e 0x27a606389e88bc7 0x23ba565c0e70ec9))))))) (q (q (q (q (q (q (w 0x7cc02a4acd83de 0x13744e240558ad6 0x130c49f425b84b6 0x2b0e0058ac2959f) (w 0x2b460ab84f908e9 0x47c211810f017d 0x9841318804823f 0x25ee1bc897a84c7)) (q (w 0x822349c6931335 0xb5c1aa4ad39012 0x2b5615982b10646 0xebc2af82290b19) (w 0xbe41594ad78756 0xf2c4014ad795ae 0x1fc448e87d695b3 0xfa440187ea923b))) (q (q (w 0x1f5445587d89007 0x2b761e5880295b7 0x247637a891d15b6 0x21e441985970e29) (w 0x1fb2320c63b0c82 0x2b7e3f987fb14c6 0x24761f6858b123a 0x1fc4570c443011d)) (q (w 0xf2c56d4ae38fd2 0x1b342cb4adb8702 0x1f8437d87d715cb 0x1f62573c7f50eb6) (w 0x1d7c3f187f9053a 0x15b436986ff0e5a 0x20cc33486ad0d7e 0x102c114891c853b)))) (q (q (q (w 0x1b4e3ac83ab0762 0x16f633685bd15b5 0x2b8c2de86f508d5 0x1fdc03587ec8b7b) (w 0x10cc2de891d8fe6 0x149c23d81410286 0x2b5c1d78ad50456 0x158c3ac832303f2)) (q (w 0xac415982dd0da6 0xa8c13a89030026 0x149e11f823288f7 0x16f60fc84850276) (w 0xf2c38a81b50fa5 0x2b9c3208803053a 0xe7c56f825f0b7a 0xfb41d3840b06a6))) (q (q (w 0x1b4c2b1855f08f6 0x240c158875905ae 0xa7613a80130546 0x15b43f58a550ff1) (w 0x199441988790d5a 0x16f61fa87d888f7 0x1f62320c3cb07d1 0x1f72369c7eb15b2)) (q (w 0x1b4c3f84803800a 0x2b5e0b281408da7 0x2b663fa83f50fad 0x1f6a56dc3f50fa5) (w 0x7fa56fc7fb07ea 0x14a43f54ae38156 0x1b2433488a70ada 0x4e45714ae78b2e))))) (q (q (q (q (w 0x1fe209cc1f9001e 0x23c3fb4ae9811e 0x50c3548ae915ce 0x4e42ae81650282) (w 0x8ac11483ed082a 0x1e412f83b10756 0x4e63ac895d03f2 0x59620a851515a9)) (q (w 0x2b9e0fc800f15c5 0x2b9c0a188c515d1 0xebc56a822909ca 0x157c3ac895d04be) (w 0x16415884870272 0x240c0b282a30566 0x2b5a462c013053a 0x3c57181f9044e))) (q (q (w 0x149a56ac1f900f2 0x23141d38ad5026e 0x121c09c85630abe 0xacc48182b100b2) (w 0xa740fc80130546 0xa762b687e28273 0x1fe43fd86410fb9 0x15b400287d88a4f)) (q (w 0x165c364863f114e 0x28ae51587ea918b 0x1fec2b688430e29 0x231c2944ad58ff2) (w 0x1fac3f187f70dca 0xa0e141855295af 0x15b43f5870f0fed 0x2ba620a83ae95cf)))) (q (q (q (w 0x240c02c80dd04fe 0x1dc009800f0566 0x11d209cc13900f2 0x24bc3f64aeb8892) (w 0x2bbe37a846495db 0x2bbc576caed0fe5 0x159c0a04aef915a 0x1d0c06e81c90762)) (q (w 0xeba578c00f0016 0x2bc4579c11b022e 0x2bd600982b095e3 0x165c57bc56f0ff1) (w 0x199441988790d5a 0x2b5e56b87f895f3 0x25740a18afb811e 0x97c4ae8afa95fb))) (q (q (w 0x165a57dc5850286 0x58457d48c39186 0x12a455983b10abe 0x3c00580dd03a2) (w 0x240c579805915e2 0xb5c00982a30566 0x12aa559c13915ea 0xeaa578c1d10392)) (q (w 0xacc48180591486 0x4c0078ab30ac6 0x2ace138800a9487 0x1fe257ac3af01b2) (w 0xec2570c7ef15c2 0x12d43f94afb8452 0x2aca57fc6f50fda 0x4e44818af50236)))))) (q (q (q (q (q (w 0x60c0a041399486 0x230e4618ae08283 0xb5e16b82970561 0xad2521c3230aa5) (w 0x1ad2559c2db0646 0x2b8615882b50022 0x1fc257ac7150ff5 0x1bd42be4b01836a)) (q (w 0xa16142843c9607 0x10f61bc837b00e1 0x1a9a369c6d30fed 0x2bbe369856d15de) (w 0x106a582c1e70ce9 0xb7403c8ab3050a 0xeac13b807515c2 0x240c09c843d0762))) (q (q (w 0x1fbc49787f4850b 0x2c1e3fc8ae190ea 0x1fac3fb8a2f0fb1 0x1b1c45388910ada) (w 0x102c56a85970d92 0x1ad41594b0987da 0x14a235ac00d0012 0x196c24283cb120e)) (q (w 0x158c2cd840d0b56 0x34004874310b2 0x2c2e57483b1075e 0x2c361bc837b00e5) (w 0x2c2a587c4150756 0x240c58782a30d6a 0x240c57982d704fe 0x2c462af85849617)))) (q (q (q (w 0x2bcc58786b50762 0xa14585827f1206 0xa164818af30272 0x165c36488a715cd) (w 0xa12573caf915ea 0x5644124af984e2 0x1ab42b689889617 0x196c25c870d1066)) (q (w 0x2c3c006800910b2 0x1c364818af30546 0x121c2b688430a51 0xac434d86870cb6) (w 0xa8c41d83ab06f2 0x298c00a48339206 0x2b0c00680090cb6 0x2b9a584c3ed1612))) (q (q (w 0x20ce151883307da 0x196c00a847b125d 0x2c2441d83ab06f2 0x2bcc12f82a31066) (w 0x165a23dc70d1206 0x2400a470d8d8e 0xa1409c847a9067 0x157c57d447b95f2)) (q (w 0xa1423d85850b16 0xc8c1ba42859206 0x13dc3f2432385b6 0x50c46143758fda) (w 0x230e4a8876c88f7 0x1e1a00cc0190db5 0x1f4c3ea87991616 0x14b43a346db8fae))))) (q (q (q (q (w 0x1eb44f2878295f3 0x1f944fa878e93cb 0x2a2a57dc7ed0f46 0x23a43314a8b86f6) (w 0x5f45524b098d0e 0x16c5554b0f83a2 0x341d882b30ac6 0x2a92589c9030d6a)) (q (w 0x1c7c1a98a8d00b6 0x2c3c5898b0d0756 0x1f8a586c90315e6 0x2c063fc87f71602) (w 0x2c3258ac9fd00b9 0x12ba586c2850272 0xeac1d785630456 0x7443fe8070962f))) (q (q (w 0x158c11583b09633 0x2c2258dc4a9095a 0x166c1a9800d07da 0x2a2c58b8b191636) (w 0x4e412f890315e6 0x37209ccb0d050a 0x32142c0f9022e 0xecc08d841504ee)) (q (w 0x2c36008828506f2 0xeca58cc3e90fed 0x9c008828506f2 0x2b9a58dc1391206) (w 0x2c6c58ec3ed04be 0x9c48182a3161a 0x50c3354b0d8272 0x12144ae8493035a)))) (q (q (q (w 0x343a181c9038a 0x8741da859b082a 0x11ec0d6459b8236 0x7140e4825f0926) (w 0x7440e6848512ba 0x46c13f821d07da 0xa1458683b30b36 0x9c546801106f2)) (q (w 0xc9c151890305ae 0x243c3f841c58272 0xa141d941cd8fee 0x11ee43a8704850b) (w 0x2c004865b0972 0x21642f5859b801a 0x7460e88ac48cd7 0x1e343f18a4b0f41))) (q (q (w 0x1814453856f0f66 0x1fdc51f878e9497 0x2b163da87a30fca 0x2a34009871f0019) (w 0x2c3c08d8327004e 0x71409c8b1b0742 0x1c7e1a9800c838b 0x7fa586c0b10ed9)) (q (w 0x1fe207fc0ff0202 0x229c43c856d0b2a 0x172587c6bd0d6e 0xc041424b1b87ba) (w 0x4e2142c3790022 0x14541aa4b1f804e 0x9ec13e800d082a 0x1ff4285800c9643)))))))) (q (q (q (q (q (q (q (w 0xa8c08d8b1d15e2 0xa5c5598b210536 0x2c760e28b1f0532 0x7442a283550019) (w 0x1744108afd035a 0xf7406c822b0452 0xa8c58e89550766 0x2acc590837904be)) (q (w 0x71458f8299052e 0x4e419382b5090e 0x7462b58258835b 0x60425741ad835a) (w 0x1fac22181cc852f 0x1fac49787f0839b 0xa8c57ec90707d2 0x4e40d68b1d876a))) (q (q (w 0xecc08d871e8273 0x12bc57887fd0456 0x4e414d829906f2 0xd5209cc1c5163e) (w 0x15b43f541ad8816 0x105420b866a838b 0xd560ef85528457 0x1ad41d8466b8a2e)) (q (w 0x2b244818417082a 0x1ad609c80270b42 0x9c2c28ac90455 0xa8c35a855f0b42) (w 0x99456b46b58272 0xeaa38fc7b30f42 0xabe18e82af064e 0x2b5e3ce87330e09)))) (q (q (q (w 0x202a387c70f0f5d 0x1f943f687a309ee 0x2a6c56b4b1f8f6a 0x22b441f89e515f6) (w 0x27962b686a70d5a 0x2bee16e82db0865 0x1fec57a85a91221 0x25744f245a98fde)) (q (w 0x9c57d49e58e3e 0x1c3a157c2af12aa 0x1e8a387cad704ca 0x165a56bc7b504ca) (w 0x22b443c8b1f0e1e 0x1c7c2b686a70d4a 0x121c15183ed15aa 0xabe15786b50562))) (q (q (w 0x2b5c35388ad0e1d 0x1c12387cae70ade 0x1e8425c86ef118e 0x1c7e3d987eb0fee) (w 0xeaa463c51306a9 0x9943054ae79206 0x15a62b585688c17 0x1c5c243845d013e)) (q (w 0xacc48183b100b2 0xabc0138ae70562 0x9644f28ad4813f 0x27c2af82b1090e) (w 0x168204fc2a30d6a 0x141c4b142af8272 0x1a4a18ec31d0916 0xd540c5445d82b2))))) (q (q (q (q (w 0x16c25484ad08b6 0x12aa0c5c2b31206 0x62a35ac45b030a 0x62e04f831d05b6) (w 0x1434285800b1625 0x29020c5c09f0316 0x62e013818b1206 0x1e6216dca4b0d91)) (q (w 0x1a9443c880b07ea 0x182a38bc56d115e 0x1f8c2de890103ce 0x1bfc396875f0f42) (w 0x1e4a305c4e50e2e 0x1ecc3c187ad08ba 0x117629384e50c16 0x61422e840f15f5))) (q (q (w 0x12bc55585090a16 0x240c02d84870952 0x158c01382b30562 0x117604f82a30316) (w 0x9c0c5855f094d 0x8aa04fc09f08ba 0x9c48183ab1562 0x27c09c84890546)) (q (w 0x2b54387871e8317 0x240c1d5822b87da 0x62e0c582a3004e 0x1c143f48add0fa9) (w 0x15b435388ad15da 0xeac206845d8da6 0x182e57f82a31206 0x374089843508b9)))) (q (q (q (w 0x1172387caff075e 0x15b438f445d95fe 0x13942c986c9114e 0x2be421e8161160e) (w 0x1174206840f0816 0x158c244870f07da 0x44c06e443d86f6 0x10f221ac3af086a)) (q (w 0x240c16b805905ba 0x9c15982b11566 0x62e04f82a30316 0x12bc52081851555) (w 0x9c159890300b6 0x27c2448453139e 0x255c00a42d78316 0x2442c87510016))) (q (q (w 0x72c257443d90ea 0xd4c1d7470f8952 0x294a0c2c0dd030a 0x107c53e80f10336) (w 0x23d429b846b0afa 0x2b5c53084c312e6 0x21e42c9859515b2 0x1a9445688910c02)) (q (w 0x107e2b686a70d5a 0x16f43d082651189 0x149c20f87b30fee 0x107e27282cd0a32) (w 0x122229bc3cb0fa5 0x103c21a441f883e 0x12bc5558185083e 0x16c18382dd0952)))))) (q (q (q (q (q (w 0xac4559890300b2 0x158c1bd80270566 0x27c151818b05ae 0x16dc2ae8568813f) (w 0x240c02c83b110c2 0x61604f80270566 0x203a0c5c8c30f25 0xbf415942d78166)) (q (w 0x61403b8a4112f2 0x5843594185804e 0x79c3d041618e8e 0x23ac07783e8883f) (w 0x9c588818481df 0x279c3a7409f813e 0x1f5441287d2830b 0x16ac3208858886b))) (q (q (w 0x244c3cd45699312 0x14242d145b78f2a 0xabe20b82ae8c83 0x1eaa359c9510ee9) (w 0xbfc1b3471787ea 0x11fe17f847e86cf 0xa2a38fca470ba1 0x251c3d847758862)) (q (w 0x16f62de87f890c3 0x21d63da83cb0f55 0x1c6638c88610f5d 0x1f52430c86d1415) (w 0x1f4a436c7ed000a 0x21b427b87e5000a 0x1a9443e88790b26 0x112451240058d4e)))) (q (q (q (w 0x1f8c3d081e713ea 0x230e3d987eb0f1a 0x1f92462c9671015 0xf2c3eb45378a6e) (w 0x19a438249018fe6 0x10ce206843292af 0x259e0f9823f15c5 0xeba0a0c1410015)) (q (w 0x22ca4bcc0d9081e 0x235c31881f10b9a 0x1244938925107e 0x1a9435781490b8e) (w 0xf5447586a70d5a 0x11041f4856d011e 0xa401f80330d36 0x1d642f386870ca2))) (q (q (w 0x7c61098399091e 0x14ba2f3c0690ba1 0x102c14485530396 0x26dc11f8afb045a) (w 0x2acc21981f103e6 0xc1c4bc84890562 0x240c3548a8b0566 0x7c6151809f0272)) (q (w 0x7cc0a6813710b9 0x1cc037843c8513 0x2bba219c68700e2 0xa8c219875912ba) (w 0x27c35489031516 0x1bc2b4443383e2 0x1f6221ec07100e6 0x23c48387f70796))))) (q (q (q (q (w 0x60c42e446988d2 0x7cc0b282af0016 0x2a2c0f88433087a 0x27c48182a30d52) (w 0x1b342e141658272 0x1fdc3f587d909ee 0x142b6829d0ebe 0x259c2af83ab07da)) (q (w 0x2b541448469003a 0x2574298805b00b2 0x2a2c159843d0eb2 0x10cc0b286a90546) (w 0x27c09c890303e2 0x7044ca871e803b 0x1a743008879113e 0x3bc35686a50d62))) (q (q (w 0x1a6c272816f0ada 0xa401f8033002a 0x12a425786870c9e 0x29e422987590cc6) (w 0xc1c54586a90546 0x240c15884870566 0x2742077c09f0272 0x4dc0a089670816)) (q (w 0x25e45458457135e 0x5060f9823f045a 0x8b40a080710319 0x2a2c0f980ef047e) (w 0x16404f81391206 0x3be00e82b300b6 0x5434d89c10d29 0x1d6422e41418d0e)))) (q (q (q (w 0x7424380ef0282 0x240c54586a90546 0x2c0a00ec2b1013e 0xb7415840ef9122) (w 0x121200ec027003a 0x2262013c35106a6 0xc720a0c94709d2 0x102c22e4165890e)) (q (w 0x7c60fc899e8383 0x290423f870f0019 0x290c02e428986f2 0x154a0e5c17b0396) (w 0x3414ec34706a6 0x1774116817b033e 0x7cc24582ad00ba 0xec452080d50272))) (q (q (w 0xabe00e829906f2 0x67c116813d004d 0x9a09ec00d053a 0x4f40c6429d82c6) (w 0x70c0e5413d8026 0x8fc14d822d027a 0x290409c82af03e6 0xa241bc83b101aa)) (q (w 0x4f600e82990536 0x72e28186471499 0x1232157c17b0d19 0x4e4157805d055a) (w 0xa8c06a81c1001a 0xec4520813d047e 0xa6414d828906f2 0xc8c335413d803a))))))) (q (q (q (q (q (q (w 0x162c09e41c1801a 0x3209ec13d048a 0xab6205828b03be 0xa6c14482a30455) (w 0x8ae00e813d0532 0xa64520866b0019 0x1054191801d06f2 0x1dca157c22b081a)) (q (w 0xde430542b192a2 0xa64144822b055e 0x162a115c01d0536 0x8ac1d88a4101ee) (w 0xa641bc8011027a 0x12e43d7413d803a 0xa2622187ec8457 0xa641bc813d0755))) (q (q (w 0x77c145413d803a 0xabe1e587d48533 0x3218ec3cb0f31 0x164a1a8c40b081e) (w 0x60410e852712ca 0x10ce20b83ed076a 0x18ea21ec3e90ff1 0x1e841c082651136)) (q (w 0xa2a22bc8af0f66 0x10cc55581a3033e 0x13941a8800d022a 0x1ff441083670e1e) (w 0x4f41d081390546 0x45600e829b0026 0xab20cfc5dd0461 0x1b1c448857f046e)))) (q (q (q (w 0xfb458c85a90b26 0x154c272840d081e 0xed409c82a303ba 0x10ac00e8351022a) (w 0xc9c1ee805d085a 0xfa40e641dd827a 0x4f41da82a303ba 0x140e241cd822a)) (q (w 0xad448384870a52 0x1615185271632 0x1420a84170381 0x45400e83ed076a) (w 0x1609e8327039a 0x73400283e90da5 0x45409e83b50546 0x1a442b08258800b))) (q (q (w 0xfa446187f88383 0xa8c15a84870382 0x3428b8a988383 0x7420a84170646) (w 0x4f400283db043a 0xed409c81c0803b 0x87408a83a3064e 0x1600e813d000a)) (q (w 0x2c7200ec24d108d 0x1609e8005022a 0x196a001c56b0005 0xfa43f541159216) (w 0x7161f487f08383 0x2c6448385290381 0x17414b83b50546 0xde4002895507ba))))) (q (q (q (q (w 0xc9c54689030566 0x44c21d41cd827a 0xb7455981cd01ba 0x240c1d98011056a) (w 0xde4002895507ba 0xc09e83270566 0x15ec4ab86bc8007 0x17414b81c115fe)) (q (w 0xde44aa8b1907ba 0x2a3415a82b3090e 0x141da82a31206 0x44e09e83270006) (w 0xad40e0c48715f9 0x73619383b50546 0x1ecc2bd8265161d 0x7141f484c30f42))) (q (q (w 0x13941518b19087a 0x27c0e687fd02ca 0xc09e83b50226 0xad414b81c08227) (w 0xed41518903151a 0x44c10e8003064e 0xfa42de4165827a 0x1ff4272843d08ae)) (q (w 0x27c1da82a315fa 0xad424383db02ca 0xc09e8113064e 0x1600281390b42) (w 0x228c11981c90319 0x44e02d897e813f 0x4e62e785fb03b5 0x2c6a09ec2710531)))) (q (q (q (w 0x1434341416587b2 0x71600489888383 0x73621c82df086d 0x7320edc8911369) (w 0xc7c1f541cd82ca 0x8bc1d981650202 0x40606d883b0d22 0xeac06a82fb00b9)) (q (w 0x7120eec379075a 0x128a118caf10236 0x14542a9424d83f6 0x8bc1d185a08533) (w 0xab620a88448537 0x90612081a50459 0xebc2b384a50465 0x97c58442b3956a))) (q (q (w 0xde4119822f0312 0x129454583b10ace 0x42405f42b58466 0xb760ab8a308213) (w 0x2612084c10f0211 0x11ca103c2bf040e 0xf4c49342bf8896 0x19fc36542df87aa)) (q (w 0x1dc207829e8647 0x1b1c10b81da864f 0xed44fd83aa83b7 0x85e33d88911222) (w 0x86c3b482910939 0x185c492826f03de 0x5640ab802f00ce 0x1d04088833d0cf6)))))) (q (q (q (q (q (w 0x22b4460815909ee 0x13dc34988af0dca 0x1ab441f86670d4e 0x25742b786a510f2) (w 0xc54078866e8437 0x199c03486e50336 0x12842948911126a 0x22b4448883f10f2)) (q (w 0x15b435386ad0d4a 0x74439e86df0f1e 0x86e27b821b115e 0x2a12148c3391501) (w 0x18c4148884d0812 0xc540788049124e 0x14a448889350336 0x22b4448867b0942))) (q (q (w 0xd4637987210ea6 0xd441b3c1d10fc9 0xd461cc856d0d4e 0x165c27d89ed0479) (w 0x190c2d986130b26 0x24d40a4831501e2 0x224425085291222 0x1bcc3908753115a)) (q (w 0x1e241a8888306ce 0x1334232421b8436 0x7f42bf43518556 0x2014413836787aa) (w 0x10b6452842b8812 0x11cc219c33d0855 0x1bdc39287570b22 0x1c943ab8351085a)))) (q (q (q (w 0x28e4448887d0dee 0x1ab441f8069115a 0x1a9443c87ed0f16 0x25740e8856d0d4e) (w 0x9ba216c21b0fbe 0x19c407861703da 0x43404b838d0406 0x1404033c38f0ffe)) (q (w 0x1bdc46485970b26 0x1a9446b87570e4a 0x9be2b686a510f2 0x9ba0d0c1a10da9) (w 0xa137c7df12ba 0x109a001c2a312d6 0x18e44028365020e 0x9ba21dc049104e))) (q (q (w 0x10ca10dc21b085a 0x16444cd8473005e 0x1a4460889110fa 0x1a9443c86ad107e) (w 0x110435388ad06a2 0x224443e842a84df 0x1ab441f80691182 0x9bc452844106a2)) (q (w 0x21e435388ad1472 0xbc23b442b8d4a 0x20fc215802f8062 0x25ba215c4410d5a) (w 0x224445684cd0dd2 0x10ce1ec832c885b 0x17221ec4d305fa 0x4a40e644578302))))) (q (q (q (q (w 0x13544fe445d80ba 0x1394234c37308ba 0x28e41f6826f0b2a 0x1a9c3528879115a) (w 0x5ac0ac874088ff 0x11fa24ec08300fe 0x119223fc373087a 0x14044cd44a38632)) (q (w 0x222c3d1415782ae 0x127423f846909ca 0x17cc41f8003087a 0x86c35386ad115a) (w 0x122c1b9844107da 0xf2c214447f8ada 0x13de04280810e9e 0x10aa28bc4590d45))) (q (q (w 0x2b7c357866109ee 0x13de1b284288857 0x23542bf863301d2 0xfe41fd83cb0b9e) (w 0x15b423f842a8a4f 0x63c13785948857 0x10f4234845d09ca 0x1a9445688790006)) (q (w 0x1cf422083ed0d4e 0x29fa137c56d06e6 0x173c29388270c66 0x24f403484cf100a) (w 0x10b441f88790cc2 0x1ab435286af1122 0xfec2b683cb0d4e 0x1e3c137878707f2)))) (w 0x10ac36f87130e7a 0x86c24582cd0a62 0x4df 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,13135131245652913725538),(2,129758010237125),(3,1540284404982013977),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,140200484659371),(12,2293765),(14,9334908288042316177562),(16,106663500726409),(17,13208364209366475989071),(18,186925366075412),(19,1040455773703495846),(20,106663500726279),(21,213310087823369),(23,196819494387719),(25,106663500726289),(26,139101241360530),(27,109414427410578),(29,145140367032329),(30,137),(31,106663500726277),(36,15089778950057228369924),(37,130306960498860),(38,117269973957713831009583108),(39,17114710203),(40,208915598630972),(41,22817767491),(42,139100771614868),(46,13691617436),(51,465526384610610918706930858020243425509380),(52,1720571878760570927),(53,66528037658660),(54,23019143218),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,6815701749346197538292087801585689),(62,113263322398919),(67,140203907702971),(68,7708172375834577498917506638381147),(69,27985150020),(70,1720563082667474975),(71,66527030706212),(76,4828646271991684370489627065632068869174640644),(78,1603350193397932105),(79,70729097265498519908925594),(84,871613163358707635292991635479),(85,10470203538),(87,572023679639576631),(93,1261038134381191188),(98,71032693923596414051778719),(105,119860459299015),(119,1878133001713328188),(123,851282594758877330),(126,210015244632155),(127,1098999817059991709),(128,623988883263440035141041668243),(131,210015244001311),(132,1261060124546637832),(137,138553499295917),(138,579414577265211952322852036700),(143,106395802739668388193443848),(145,1297054836638056472),(146,1297089471455674396),(149,66527634612279),(151,8120942662),(153,229254751510547),(154,128451984121095870547787811),(156,277322144661395775843974905862),(158,1085470876840091808),(159,71939794188730202393526444),(160,4685981960860928294960),(165,1315075283132653602),(166,11544076450),(169,1612349146650714147),(171,1612358492499599401),(174,10773362440047520178213),(176,589329282504779927391449628818),(177,11678310562),(178,123709890977964),(182,162730472669201),(190,8781713157803979694253),(191,1071986469458256035),(194,193529079644177),(197,188028971368506),(200,27716804658),(201,7748737179928536990979777939341403),(207,918838790138970266),(208,1400997),(211,1139541013624758459),(214,71939388288306286689861830),(216,8855509141299683270830),(218,69827377897575),(220,139104127639708),(222,108209781791925588034134052),(224,8892393622247847714991),(226,113261375897720),(229,314292731322171845312536635437331100606177593025232900),(230,70428231027304846014644384),(231,8560329690579893379234),(232,16980517083),(236,1369121227842879528),(237,948299853193923863732617494587),(238,8191345281054673428652),(241,594281344819634415148780257416),(248,1058450378654703779),(254,22817513501),(259,108211478923908317228556343),(267,126038708035597594008600683),(269,8892384612299343650937),(270,139103053766828),(271,208915598770253),(273,427415423581759406123752360328824545656836),(274,9335110951675620638893),(277,1053944575775580218),(280,71335294344913889955143800),(288,1067457577842262189),(294,986391685037899923),(295,76473229060259465408258235),(300,139104597450971),(301,16980517037),(305,118477608298068373619736582),(311,42208100630148726536677185573926789215),(320,77077839557530719450816701),(321,1085498367919390911),(322,71032583252144118314819770),(324,138554169589859),(328,12175278980096028401733),(329,12027736557651680100423),(330,15680173856103229587523),(331,8707921672961711890605),(332,9408924974858400030896),(333,77077175447705974126108850),(334,8523413698179038036130),(335,70730351792736862132076698),(339,1612358492768493606),(342,140203907571919),(343,1053965466496483421),(344,1540354224306241591),(345,4807512974987410561600737579991194),(346,42207796379145461875314567300666048606),(348,188021387845654),(350,13208364209366475857993),(351,1612349146650951747),(354,12027736546106405347394),(357,8781713157805590405283),(359,180325276262470),(360,1062978720179380399),(361,115464517409318824430870536),(362,180333329285137),(363,2089263993286127850960416537706500),(365,210571913281598),(366,10920936397035444445192),(367,14315236402282276978692),(370,1751954682080706564),(372,8892375605650315067554),(391,22817677389),(398,123153691680822),(401,3137899),(403,70730462473201304254800026),(409,1657386792527847503),(410,210015244394575),(411,30830375736082308503060484),(418,1630372891680661546),(424,195721459155021),(426,1085498367919390895),(428,1477234009393668104),(430,12987070831177568460873),(433,12396644407632502292552),(434,12396716465226540220488),(435,208930027315229),(442,9298212981914779746415),(443,1085496718316355754),(446,14631461027),(447,1603340847549227029),(452,186923151335444),(453,1544804495136317462),(463,1139544861982818491),(476,12986944728738533318729),(478,12765583799854018551837),(484,462804125553499421267378078820362174382084),(487,1711436585461620813),(500,8120926276),(527,8053547059),(534,229256563843149),(537,71334925378498971968291012),(538,108207494967686874387972134),(541,2341916595716082720309422603009372570328822604285360521220),(542,72846451614926377907232964),(554,127008827916394),(555,1058458075168858268),(559,911217564834519616688321085487),(564,4888650044971741511711928855658697),(568,1540292102369034279),(573,66527702114372),(576,1004406083547447455),(577,1085494517682479270),(584,1039908020416364322709259640882),(585,16980213949),(590,162734633459729),(592,195721459228708),(593,1603335349655412804),(595,1139544862318485724),(605,23891632205),(613,1711436585461309485),(620,1148547113099509926),(621,139104597450972),(623,139104396091548),(624,138554371817629),(635,7140240110045289796708132981375008),(651,8670956118423893475523),(654,484580037162635844347011856612615077806084),(660,1603407919570575428),(667,1135033564967780445),(669,1720444883153936415),(673,1148550411768807633),(685,28991832114),(705,1067481769648562348),(717,70729761289727380026236996),(722,140203907596463),(725,8265069193209423577184),(726,14499438098204019703812),(727,1769969080590188548),(728,14647012050793696116740),(729,14794631044877875544068),(730,15089787958356128956422),(731,1540357529820446774),(732,2891897),(733,2695289),(734,139653010096223),(735,139104060137651),(738,71637488735172820901052570),(739,14610163604140780027908),(740,4650225346454036132294450151119633031211565060),(741,14942204997467551956996),(742,583984031526542935203597598159359061819459),(743,14351918195407746891782),(744,1582216129875072045039775274549252),(745,14610172612439680614406),(746,28454961202),(747,28253634610),(748,1612349146651181129),(749,28723396658),(750,13691756731),(751,3514649),(752,2793753),(753,14351828114618972332050),(755,4259929638372363518329334689455885696635027460),(757,1148540515224240248),(759,3514711),(760,3219749),(761,3481897),(762,3186987),(764,3514715),(767,3383643),(768,3481969),(770,3449143),(772,2810167),(774,3416379),(775,8892389116999288766630),(778,193137688850243785514731831302),(780,8120926285),(781,3416411),(782,3219787),(783,981891382267494490),(785,3252551),(786,188180185373013794954013704196),(787,3481929),(788,3514697),(789,3187019),(790,873800593164091450),(798,132507057873052),(799,3449173),(800,1148550411903025342),(801,3137657),(802,113261375971486),(805,3449175),(806,463924642386853910),(809,139103322218668),(811,900826588974825544),(813,1053948976305422442),(816,3514721),(817,1144020968852832382),(819,1612358492768493638),(820,3449189),(821,1148550411970019503),(823,1927017100693637863179502787624964),(825,3449191),(826,4169446102447027535913),(828,3383659),(829,3416427),(831,3481963),(832,140203706269883),(835,106663500726392),(836,2271904730338006148787891343589382),(838,104466222637226),(839,544997684701659216),(840,855786745484386458),(842,1008912980031717472),(843,140203907670238),(844,8892393622247847977167),(846,106663500726326),(847,22951878678),(848,1071985919098699949),(852,139104060407995),(853,27985240114),(857,1540357523243778103),(858,8781713157804248031390),(860,68727597793340),(861,8120746006),(865,38387564232380472663433271),(866,8781713157805590323373),(870,948300458099564533266037997572),(871,14630469655),(872,8892402629997261234383),(875,188025011920918),(876,134156190892195),(877,13208949749344905199712),(878,14094708658021262049327),(880,17114603679),(882,1720444883825385534),(885,1612428320011436102),(887,1720444882952609847),(888,1720444884227989583),(890,131957099831405),(892,66526627733529),(894,549711876443407409131537268882),(896,139104597401820),(898,195720318378052),(900,140203706294491),(901,1720444883556900943),(902,228706942173246),(904,945879890288464348213743673399),(906,13135225823437870047300),(907,1008908579635978298),(908,14094393464880010092638),(909,1144042956669296749),(910,8892402629447102578844),(913,71939757254703061325463715),(915,72846562340430663319314588),(917,123160268906652),(919,10920801280799883427865),(921,128651249950774),(923,860289794953273506),(925,12987079853770187432016),(927,1396148323769171990),(929,113262516822174),(931,8781690634858308944030),(933,53882378567730),(934,981897980142665818),(936,1035941175671111782),(938,102266125508775),(940,1062978718233223331),(942,1630365194897940554),(944,569483248557709473859642834972),(946,23575750731575332442406918),(954,8302039250797919174832),(989,123158724870213),(1023,8120975410),(1024,59380204978212),(1025,12544930007581606256708),(1026,14462598659850004201478),(1027,1582191371073917402547305542893572),(1028,2089281327771555914135819929124868),(1029,1720444884026351671),(1030,12752216218),(1031,255037108223340089959562477572),(1032,188186834760201105790816354310),(1033,3375225),(1034,140203505017054),(1035,2809977),(1036,3383607),(1037,3088695),(1038,4464575970687882510377),(1039,1541626551262151142884897198227460),(1040,1062978719374139562),(1041,14351864145614343290884),(1042,1612350796187099174),(1043,14499483139698522718212),(1044,1008926171688009821),(1045,139104597410011),(1046,139104597401819),(1047,56631157817417),(1048,1396149973036711961),(1049,72543150109230114912059504),(1050,59380205125682),(1051,195720318304323),(1052,846779546229530778),(1053,999920078253678739),(1054,22818234460),(1055,3481959),(1056,255039224581488759049312927748),(1057,3088741),(1058,140203907596495),(1060,139104597156043),(1061,9335043397681277264042),(1062,1630371791967707210),(1063,210563725279268),(1064,2072796),(1065,1630365194897940522),(1066,1071985917487964323),(1067,195720318345252),(1068,1135020367473262716),(1069,8154307660125851435165),(1070,104466155454634),(1071,2072812),(1072,13909205359683929710617),(1073,1612476690000003151),(1074,3473529),(1075,9408924972109151125670),(1076,103365905481791),(1077,3088681),(1078,12544921005886486167620),(1079,195719982514212),(1080,1711436584387829820),(1081,3088753),(1082,1135030263882686522),(1083,544996034964373574),(1084,3383679),(1085,572023679438250039),(1086,3416405),(1087,2924885),(1088,1139544861915447452),(1089,3407993),(1090,1139544861244612796),(1091,1891580569482674205),(1092,1720444883154198590),(1093,13208364209366475661353),(1094,17114292378),(1095,2785285),(1096,3416445),(1097,68727597662268),(1098,140203907670206),(1099,4464607518428148195369),(1100,1724940787072729136),(1102,1720444884227965007),(1103,27717001295),(1104,1603350194404778020),(1105,104466222637210),(1106,210015244378174),(1107,3449209),(1108,4464440851152175808532),(1109,66528037658692),(1110,3416421),(1111,69827109437534),(1112,14094897809208430420000),(1113,126045163706887432245919748),(1114,69827109437502),(1115,140203236507855),(1116,210015244525630),(1117,1612358493171146790),(1118,196819494158374),(1119,188574767890526),(1120,23891599365),(1122,1616862092596830263),(1123,1085497268072218799),(1124,1720444883556876367),(1125,16980541660),(1126,208915598811228),(1127,23892639749),(1128,1558298803558899738),(1129,210019539738721),(1131,3383639),(1132,196271215050849),(1133,140203907703006),(1134,3137917),(1135,229254348963860),(1136,128651249950725),(1137,1720444883153936439),(1138,8855513644349823500479),(1139,3448953),(1140,69827109306430),(1141,8120729620),(1142,991237),(1143,27716763698),(1144,563009333626634290),(1145,10330505466592283009044),(1146,23891640325),(1147,139104597278877),(1148,113261375897654),(1149,1396149973305188390),(1150,17114652847),(1151,9002857882568285765780),(1152,1135039062526001245),(1154,57491281268285738268900803298793144324),(1155,23958618180),(1156,68727597793372),(1158,196271215050844),(1159,563012082405703748),(1160,208915598762076),(1161,188023401332809),(1162,1585336894333091920),(1163,96767761178685),(1164,195720318304329),(1165,17114579103),(1166,1135039063197188132),(1167,9408974497960485568636),(1168,207266331328604),(1169,140203504943311),(1170,27985199154),(1171,14315015698961427202052),(1172,207264518987831),(1173,8121049138),(1174,9335138000214507094204),(1175,195720653922372),(1176,441404444488687641),(1177,17114685615),(1178,208915598762044),(1179,140202833830075),(1180,8121016370),(1181,1139544858090045588),(1182,208915598770273),(1183,66527702040612),(1184,230905831325793),(1185,17114579055),(1186,8080624266071344644251),(1187,1720444884228071518),(1188,1612420071593664610),(1189,186925365960777),(1190,1013431975908999261),(1191,8120942614),(1192,188022797033497),(1193,8120926228),(1196,3088727),(1197,1896067126343770137),(1198,15705358435),(1199,1612349146650828835),(1200,12986944728738600034325),(1201,1071986469458731210),(1204,123159933067357),(1206,572023680713678942),(1207,195720318345284),(1208,1603343596327903268),(1209,68727597834332),(1210,1085498366040080493),(1211,1080966173539803194),(1213,1058467972988494019),(1214,1711436585461702753),(1216,495452590437023814),(1217,544996034964373577),(1219,67103463608383188885553298),(1220,927837191354335352),(1221,139104597278907),(1222,74054897792164145543757970),(1223,140203907309743),(1224,188022797246543),(1225,7870515798429806254981881165643780),(1226,210015244181535),(1227,544992186069491734),(1228,131957302050973),(1229,196819964190758),(1230,8892402627797768020144),(1232,572023680512303195),(1233,1720444883825385566),(1234,70729171056983362311127194),(1235,1148547113099706558),(1236,22971841336687916407193604),(1237,1711436585126076507),(1238,579413369298807706251911594146),(1240,20871659570),(1241,139104597401825),(1242,1711436585461702716),(1244,188025011920966),(1245,1139515171880190122),(1246,1720444883153903647),(1247,1396176911071592495),(1248,68727597834337),(1249,945889565199456730110275158082),(1250,16980476092),(1251,71939757254709658328064167),(1252,9003078564447987802260),(1253,927837191354335272),(1254,71637525772793750729613466),(1257,1139544862318485692),(1258,1013431976714698952),(1259,210015244476478),(1260,229255087087671),(1261,22817767501),(1262,22817808461),(1263,4685914399166714798130),(1264,563012082405744690),(1265,1603340298128564265),(1267,193520556818449),(1268,15121510078609214046209153087049875460),(1269,27985272882),(1270,21103076649220553042591711637287256068),(1271,13577375657530682105897),(1272,1396185707433091094),(1273,1697910392141611088),(1274,13208440772759499759657),(1275,1585381974309847132),(1276,1053963822665654466),(1278,1085498367919390893),(1279,38387453497865136886964274),(1280,1720444882952609823),(1281,186923487027273),(1282,14093884491596361588791),(1283,22817759309),(1284,139100973129898),(1285,12101424440460393652249),(1286,10920801280799883444249),(1287,22952140879),(1288,1004407183126167711),(1289,231454378844210),(1290,195720318099492),(1291,14094897809208430526543),(1292,15704457315),(1293,22817611796),(1294,27918057494),(1295,13356212885382383886434),(1296,188025011970070),(1297,1720444884227645487),(1299,1585320401322893343),(1300,32946032764349313848573956),(1301,1053968765165699183),(1302,63473212942080005790860637184259653638),(1303,208915598762081),(1305,10330505466592283009046),(1306,208915598368813),(1307,34897589212001704645165698500718249831840373325828),(1308,1603350193733214249),(1309,945885326617211867331729629209),(1310,12101964941685715771400),(1311,4464575970688150986793),(1314,11437553315291882471449),(1315,13577366650333440614441),(1316,188022797180995),(1319,1711436584052023325),(1320,1711436584387567645),(1322,1720444884228071486),(1323,2801671),(1324,855787295844188327),(1325,229256563753010),(1326,195720653922377),(1327,1720444884227678255),(1328,202317723713553),(1329,572019282264440900),(1330,14315105791298295660616),(1331,13624737991),(1332,188022797033503),(1333,8376828300067538385168630506635268),(1334,1715923141249425482),(1335,1396146124410445846),(1336,72846562340430115979526305),(1337,8855310942778535420013),(1338,170849024859902946555495235588),(1339,17114579131),(1341,14094708658021262049311),(1345,12175351037690066329669),(1346,117572721930475793989894150),(1347,208922041884797),(1348,441386852034166809),(1351,208915598770267),(1352,7464758664006353824778966415245360),(1353,66527030632503),(1354,2271830445472209030954462866440196),(1355,18610835009308336381578962550992797700),(1357,229254751543351),(1358,990912328639176863),(1359,9039890987802718191773),(1360,8302034753246813462683),(1361,8892402629997194125513),(1362,71939794188730202729169068),(1363,631422266524097381372827893916),(1364,927843789497942074),(1366,145655974592827369775372087065332959723524),(1367,539799590273130441112164728978),(1368,140203236245679),(1371,66526963785748),(1372,1671357),(1373,17114710175),(1374,1878069771338784859),(1375,584378731273516566066379456674),(1376,1148550411634589886),(1377,1144027566728003710),(1378,1135033562417823806),(1379,139104060408012),(1380,140203907334319),(1381,23575750731575332173946886),(1382,227055728287763),(1383,563016481458896932),(1384,13208350698567593484329),(1385,421967250374600801396843684066801486004228),(1388,1144046261780742239),(1389,1035951068121186399),(1391,1144052858850607199),(1392,9372026982006338297924),(1394,2576175538527306904299671816110084),(1396,9408830389920309264538),(1397,1612349146919657510),(1398,13135216819544397938756),(1400,1062978719843868847),(1401,990912328102305951),(1403,25235013758),(1407,138554573144173),(1408,1144052859925217400),(1409,1711499815500619836),(1410,4169446102447296012329),(1413,13208377722364716572713),(1414,102258474147863),(1418,8892402629995650449564),(1419,584378731125947130271543845051),(1420,138546787352644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474132,get4 s2474132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ae26980050879 0xa2c21eca870871 0x16543a8825f024e 0x13942a2850b0a1a) (w 0x22441b9842b08d2 0x117635288790d4e 0x118c1f4447f87da 0x15b423f8ada8a4f)) (q (w 0x86c245826f0fca 0x35422b426f83a2 0x17740f9822f045a 0x5ac23888ae88af) (w 0x1ab42f9807f0106 0x11c62b786a511ae 0x2324033c0670b2d 0x230435288d710f2))) (q (q (w 0x110401786a7115a 0x15bc356883f02ae 0x14be31e8b1488ff 0x11c6137847108fd) (w 0xd9223fc3d5149d 0x29444f645458c66 0x21e446b80668acf 0x22bc35284ff0a02)) (q (w 0x1cf438986df0ade 0x19e13784710882 0xcb617e836f0659 0xd94155831308c9) (w 0x108408385cf0c66 0x244e5436f8846 0x1d44272835488e3 0x21e4207840b0b26)))) (q (q (q (w 0x15a61b986a508ba 0x165c2be8a71122d 0x21e4259854b0a7e 0x1a9422e85691122) (w 0x10ea22ec56d0d4e 0x285c26684cf037e 0x221c49e85930b2e 0x229c44888790cc2)) (q (w 0x14dc35386a50d5e 0x14c422e856d0fa6 0x1bcc3908753059a 0x9bc03381d10fca) (w 0xa033c21b0916 0xe943ac421b9086 0x208412682330d0e 0x2622137c1650302))) (q (q (w 0x6240e0823301b2 0x2c5c34382ff08b6 0x7cc137883b12f6 0xd420e0c5dd08ae) (w 0x1a1a137c4cd11b2 0x1a1a21dc75901b6 0x61c22d8459049a 0x103c20581c50462)) (q (w 0x10ac2ee84570382 0x231444541c186e6 0x10ac23484e50f42 0x14341aa423186e6) (w 0x8c4207840b038a 0x7061b981c10f66 0x1bfc298825f15c9 0x8c63ec87f70ebe))))) (q (q (q (q (w 0x61c22c86990019 0x8b417e843b01b2 0x16f41188457101a 0x2362118c1f3047e) (w 0x16f2126ca39099e 0x1e3424584410382 0x10821aac0670fc6 0x19841b7442b86ca)) (q (w 0x159c35e86c10cd2 0x1bfc2c985970a02 0x9bc1e5875f0e5a 0x1b3446484410fb2) (w 0x1d7c37f82cd0a62 0x1ecc1aa87d9049a 0x1e3424581c10462 0x19c3fb87e30882))) (q (q (w 0x13fc16184728383 0x4060fd81008463 0x20141b281070849 0x116c0fc872286ab) (w 0xa941ea851c86df 0x4cc29483511222 0x27d433888ad1122 0x1fac3d084b90882)) (q (w 0x1bfc396875f0fc6 0x70421dc7f70f1a 0xaca0e0c1d100ce 0x3540b281cd01f6) (w 0x19cc0ab8804839b 0x9bc12686bd104e 0x1f641fc83fb127a 0x1cb437f83ed039a)))) (q (q (q (w 0x38425984410ebe 0x7cc2ee82b4839b 0x1fdc0e680d502ca 0xace24587e30f1a) (w 0x18d40ab88c906a9 0x209c33988790cc2 0x93435e86b70d82 0x1f6449e83cb04de)) (q (w 0x1cb437f82cd0566 0x38425984410ebe 0x1f8c3c687f7039a 0x135431e84d30916) (w 0x10ec03381c10a62 0xfb4234415780ce 0xb6c37741cd8b7a 0x94c14587a104be))) (q (q (w 0xace09482538f66 0x18d421288c906c9 0x1b0441388790cc2 0xf2c137824d0d6e) (w 0x94c08e8441127a 0x3840e682b30fb2 0xb34298863d09a6 0x1f8c3af86ff0916)) (q (w 0x14fc2a584b30f1a 0x19c0ab87f70382 0x19e0e880670876 0x1c720abc3cb0d29) (w 0x116418082a11292 0x73628686b48383 0x9360098459157d 0x116c34c81cd0015)))))) (q (q (q (q (q (w 0x94e27285d8839b 0x9be04280810851 0x1a9a150c56b0e01 0x3c05542b391be) (w 0x18f4286817c856b 0xb6e00685aa82fb 0xb821aac6790cc9 0x10bc01e85730436)) (q (w 0x25141d7421b8516 0x2a841d642e18756 0x724117436587b6 0x15241b284de87f3) (w 0x28421b2c3db0b16 0x7e411944258236 0x35431e81cc8853 0x7e40f88233022e))) (q (q (w 0x20ec4bd86630312 0x22142af8364885f 0x7bc0f6882286cb 0x254a21dc2a5124a) (w 0x1d9c4d483b501da 0xd442bf82130e0e 0x28e41da88910882 0x15b435388ad0f22)) (q (w 0x1fec03387f90fce 0xf544d4445d80ce 0x119c48889350336 0x220c456889106a2) (w 0x1174217871b0fde 0x11043fc87070ece 0x84c03387fb0fce 0x2a4c3d2442f847e)))) (q (q (q (w 0x1edc3f384410ff2 0x208a217c067085e 0x7b452d445d959a 0x149c04782a508ba) (w 0x249c2bd86a50e6a 0xd4438387670472 0x29443f38441115a 0x1fe42b686a71122)) (q (w 0x1a9c448857f0fba 0x14a42e6408f8ada 0x249c315843b1046 0x7bc456835107aa) (w 0x10ee220892503da 0x23a234c45d124d 0x744217408f8796 0x1ab441f86ea885f))) (q (q (w 0x8fc10d8575056e 0x2b0c13887e70882 0x154a10dc40b081e 0x77c259871b0a1a) (w 0x2b0c0ef821a856f 0x1fe4205840f06e6 0x86e033848b085e 0x56410781050151)) (q (w 0xfb445187a504be 0x73433140a9847e 0x35406d863d0382 0x8fc24080a9074e) (w 0x20fc353887d03e6 0x1a9446b88190d5a 0x1fbc2b686af0cc2 0x198400189110846))))) (q (q (q (q (w 0x1a9c35788ad1122 0x11043fc83cb0ada 0x10bc1f680670fce 0x1e443fd821b0fba) (w 0x8ec28e400380ce 0x7bc21d82a50b02 0x235c51c835112de 0x22b44488925107e)) (q (w 0x1a9c35686a50d5e 0x1d9c1cc85730882 0xadc3f387350e0e 0x102c20783731586) (w 0x1edc04787f88153 0xc3db80a90fba 0x10bc3fc848b0f22 0xe0e880670ff6))) (q (q (w 0x19e024865907ad 0x1f5a001c0030911 0x25b43f2408f836a 0x7062b5882c8153) (w 0x157c06a89cd153d 0x6e41f081a70b12 0x86e2318384834f 0x13c44cd81b30a71)) (q (w 0x52a0d9c83f0c02 0x1c220a5c5fd0be2 0x3fa15bc0030a12 0x5362b2845b029a) (w 0x5321d3c2fd154d 0xe8c406414d8aba 0xfaa1ebc2750b46 0x7321d3c113074e)))) (q (q (q (w 0xe842d1873704f2 0xe9c0a684ab0952 0x704284811307ae 0x10ea0a6c2b70006) (w 0x14dc1e588750e9e 0x55c21043a194ae 0xfb456280090b56 0x167c2ce825f04ee)) (q (w 0xde428b43a79576 0x15b43578661074e 0xd5c1b582d902fe 0x704284852f00ba) (w 0xcb40018087056e 0x536002814d0916 0xab41418357074d 0x15c12685090b3e))) (q (q (w 0x15b43578661010e 0xc0e082b7029a 0x9e420b85a2829b 0x5fc0e6814c82ff) (w 0x115a0a6c0030a12 0x28fc47c41cd84ea 0x244e58aa90ea2 0x167c156825f04ee)) (q (w 0x134c0e6850902fe 0x10e20a6c003029a 0x10341ee81cd8252 0x1f041548b18849b) (w 0xabc3f642839222 0x11dc10288ee856f 0x125c541849a840b 0x8b4493816f0c56))))))) (q (q (q (q (q (q (w 0xc5411b80f10336 0x24d425c84a1003e 0x222a16cc9110a52 0x7b4234432d89ca) (w 0xa945288a5b099e 0x21b43d783510af6 0x1bdc3f687d5056e 0x21f445687570e4a)) (q (w 0x66c1d043a79122 0x1284488893511ea 0x20fc45686af0972 0x224435288d70d5a) (w 0x1e8a1d0c56d0d4e 0xf5e3da88ef03ce 0x25741cc83a70742 0x15b435386a5029a))) (q (q (w 0xcb43ce43a183a2 0x2a5c210432d8b46 0x28e419683ed0846 0xe0c15488630f16) (w 0x1f5415b886d06a2 0x1f7c3ab86f70fda 0x21f4456895d0a62 0x235c356883f0d4e)) (q (w 0x15b435786610d4a 0xb640f288ee865b 0x1aac0f483c885b3 0x2b4443187a3016a) (w 0x1f6c3c7838f13c6 0xb6438187310fca 0xcb42d083ed030a 0x22b40a6895d0732)))) (q (q (q (w 0x1a9c33d889110fa 0x1a9446b86ad107e 0x9d42b686af0cc2 0x167a16cc0030742) (w 0x9142b0829b125a 0xe8413a82d904b2 0x24a43ce429b8006 0x275216cc56d0f5e)) (q (w 0x224414183b50a86 0xa0e206856d0d4e 0xb8417589431099 0x9342068911076a) (w 0x24a43d1424d84f2 0x1684126832d8f6a 0x103435388910cf6 0xb64141856d06e6))) (q (q (w 0xc14d814d12ba 0x16841b88280829b 0xd941ed84930b3a 0x29dc0a6424d881a) (w 0xc14d840d049a 0x93615681c4829b 0xa062d08ac90bd5 0x53413c82770499)) (q (w 0x53400182810006 0x4061bd81008007 0x169a0a6c277123d 0xed4484424d822e) (w 0x2a6c3cf428195fe 0x1f8429b88cc8507 0x240058a728537 0xd9622083d685b3))))) (q (q (q (q (w 0xb821d0c2c11081 0x79c0c843a781e6 0x646554875111f2 0x3160b280c50755) (w 0xf2603b80750a55 0x16121ebc3150945 0x16821f5c55f093e 0x10be1d5834f11ca)) (q (w 0x122221dc34f075d 0xf6c21744578006 0x10ec472442f8b3a 0xdec44285a101ee) (w 0x16741e4842f0abe 0x20c43bb442f87b6 0x11a61a783048877 0x71223bc3cb11e1))) (q (q (w 0x11da251c27704f2 0xf240bf451783ce 0x210404c88048a4f 0x11d44af82c302be) (w 0x20fc15582a508e6 0x11042ea855b106a 0x147c251409983ce 0x147e082842288e7)) (q (w 0xbf41ec80c505c1 0x1f0a062c05900b6 0x2c41942e18552 0x14be19584e28a57) (w 0x13be3f984ef0ff5 0x2ae04d80f50155 0x1f6c3e9808f0fb9 0x16418f86fc811f)))) (q (q (q (w 0x24006898d08d2 0x168413c84698abe 0x1acc3cd4537855a 0x150e0588a208a7f) (w 0x11d22a4c95d1249 0x16820adc4f102b6 0x208a2a5c2ad0946 0x209c493880502b6)) (q (w 0x12e0d5804a82b7 0x1c9a0d5c3090521 0xa144bd429188b6 0x5f602b817c850b) (w 0xb620e7c013039d 0x7cc2e242d9801a 0x27e0f9809e8ab7 0x147209cc0830271))) (q (q (w 0x6c2e4451d91ea 0x15964f38a368037 0x82c05a80b315a5 0x2bc419080d28acf) (w 0x12143a381c90962 0x10442cf811b0e86 0x14642ce840d08a6 0x96c32984da81a7)) (q (w 0x132c4c941c98ad6 0x76e25b81da84b7 0x1d2a190c67f0ba9 0x2c32b45698582) (w 0x1fd22d3c009001a 0x12ec17945a98986 0x210441245ab8eba 0x1f644f087f08b87)))))) (q (q (q (q (q (w 0x128c56445c58fee 0x152e2a582ad0bd6 0x17160f384410b8a 0x24941fb80b51439) (w 0x12cc0c784e70132 0x20ac3f8821d0fd6 0x15ac12c8851105a 0x1d7c37f81e70b8a)) (q (w 0x1f8c22087d90e5a 0x11cc2ce45c58f42 0x17143d944738b42 0x17260f389de8b8b) (w 0x1fe43d985bd0f42 0x17163f184410b8a 0x172216bc0b505ad 0x13941b745c98882))) (q (q (w 0xdbe2cb859304be 0x108a089c1130a5d 0xafa090c3cd0242 0x1a440c642bf8582) (w 0x17360f585b08a5f 0x17663ce84b50f3d 0x17ee1d989f90759 0x8ca14dc29b0fc9)) (q (w 0x1d5c2e843f987f2 0x138a2e8c6f70e4a 0x1c2271c05900ae 0x20ec0c1817b03ba) (w 0x77622484968307 0x17f61a7834b08f9 0x1ef20e7c2c7039d 0xc8c2ca460b942a)))) (q (q (q (w 0x13a425a8443092a 0x182e250860a8647 0x184e0c084d50955 0x203211ac52f0469) (w 0x105c48d452f81b2 0x18d620a88b68c2f 0x191e20a84170019 0x193e3f584b90fed)) (q (w 0x932328c2790e8d 0x112c2b4424d8792 0x9dc29085a28793 0x14e40ca815c8a43) (w 0x3720aec4e7104a 0x37602c82fb00de 0x7217dc04b1391 0x1e6200ec21d0746))) (q (q (w 0x10d416182c11082 0x21043d0421d8fa6 0x1924338838f104a 0xb04161875f0dfe) (w 0xe8e27384491302 0x1eb43c988630b85 0x131c0a3893e886b 0x2d4059815b101e)) (q (w 0xe8441241478582 0x24c43bd415b90c6 0xcb6196856c8743 0x15a608280b70ec9) (w 0x91400e80171095 0xb0421a401784ee 0xed428f401d8f5a 0x7b4428879b101e))))) (q (q (q (q (w 0x7449281ef03ce 0x6bc1f688d70db6 0x7647e801712ba 0x51c1e689610705) (w 0x1f7c3ce886313ba 0x20fc4ae801d0faa 0x1a9c43e888f0d5a 0x19840c2838d14ae)) (q (w 0x1a9446b838f0d5e 0x23f41f681af0ada 0x10d614187b0803b 0x15b43538017003a) (w 0x1e8a00ec8fd12ba 0x1f9422487e502b6 0x223c448821d12fa 0xe3c1c6818510fa))) (q (q (w 0x1abc41f88d70cc2 0x15b435386ad0d4a 0xb0c0828aca82b7 0xe3c1c68423016e) (w 0x21f446b86610706 0x15b435386a50d5e 0x1c943ea87df056e 0x15a421140b782b6)) (q (w 0x221c1c18863071e 0x21f441f88d70cc2 0x1ab435286af114e 0x1f84224856d0d4e) (w 0x1f5c3f489010fe6 0xfb400e80b70e52 0x9dc56488fd035e 0x25f444883a2803b)))) (q (q (q (w 0x1fac3fb87d90fe2 0x1f8c2e280170a96 0x5e1f688fd003a 0x5a00ec5b10d09) (w 0x79c52d40179266 0xe3416b838e816f 0x1a9449288d7089a 0xcc42b4415b8d4e)) (q (w 0xe3c52b84210846 0x19844438383071a 0x1abc453887d11ae 0x8761e586a70d4a) (w 0xd6004800b0069 0xade20b84150c8e 0x456004800b0229 0x219c2d382a90b35))) (q (q (w 0x21640ab8115002a 0xdc32284d9056e 0x105c00586470012 0xb5e00b85eb082a) (w 0x27740a384f11335 0x20fc353887d0882 0x2d4404856d0d5a 0x51e05982c30582)) (q (w 0x51a15bc017056d 0xe3c1c6842301ce 0x21f446b86610706 0x15b435386a50d5e) (w 0x19844fb82e2828f 0xfa435785a70546 0x54001856d105e 0xfc0148021028e)))))))) (q (q (q (q (q (q (q (w 0x2c00480370066 0x21640ab88f90ea2 0xfb42f582d7056e 0x2c323800905b6) (w 0xe20b8415002e 0x59c0ca814b03b1 0x1ac25a812d0a72 0x5e2b686ad0c02)) (q (w 0xc010c2770b41 0x51e2218516825b 0xa6a0a5c3f714d1 0x1a94353889106ca) (w 0x27643cc41578ada 0x112419641678f56 0xaa43df41d98fda 0xb0615488ea856f))) (q (q (w 0xb6018802d0d75 0xc63d58a9b0f31 0x173c41180b30d3d 0x277443f84ba8587) (w 0xd6006803485af 0xc2d088b704f2 0x1124018432d825a 0x57403543318fa6)) (q (w 0x57c40285f1096a 0x20fc43188250296 0x298422486a511ae 0x15b4356860109ce) (w 0x13b41fb85d282bb 0x18c416285ab071a 0x16b400085b10c42 0x29740f781ed054a)))) (q (q (q (w 0x1d4c3798549125e 0x19ec45687df0e42 0xbc0ae865a858b 0xb6c0058009001a) (w 0x1eb21b2c8f90ea2 0x5a162c7d3058a 0xcc40ae85d90366 0x1a9c29884e7104a)) (q (w 0x1ab441f895d005e 0x20743c540178ada 0x1ebc0f385a104be 0xe6416280170f3a) (w 0xcbc35288d70d4e 0x15b4356883f06ca 0x14c42938a770b8a 0x4b4196800312ba))) (q (q (w 0x257421a8882802f 0x96429b859c82bb 0x29dc2e2801702ba 0x5e0968003065a) (w 0x57606c827d045d 0x8fc0f9852310b2 0x6ce001812d0d02 0x29ba12cc2890ffd)) (q (w 0x249c2d882c30166 0x79c12c42c58b8e 0x1e8c0d982598f6a 0x3408a41b3802e) (w 0x3400583cb002a 0x8fc0f9815d05b6 0x9d434081010a46 0xc34b8017025a))))) (q (q (q (q (w 0x4ac3ea41018366 0x4044e087ab0f32 0x110c23b41158366 0x1ec40f387e915fe) (w 0x40408a879f0fae 0x6cc0018697002e 0x9d400185a08203 0x5760ec87e4822b)) (q (w 0xc64488a2f0061 0xc43ce81e70f5d 0x25742b686a7124a 0x40408a801702ba) (w 0x12dc0a387a08063 0x1a5c3fb87eb0fe2 0x1f6408a85c50f66 0x5e00180170062))) (q (q (w 0x4ec0b140318382 0x146422986508203 0x5c0968003134e 0x51e0f389388277) (w 0x6ce3da89c10f61 0x55e08a803102ad 0xf2c22089730505 0xa6c0b381b302ae)) (q (w 0x19042b686a71122 0xc40018017022a 0x64440940318276 0x4ec018827902af) (w 0x1eaa018c115025a 0x2cc108412d8366 0xb0c411815f04c2 0x4ee0f3895f057e)))) (q (q (q (w 0x57e26582df04b5 0x5c01880031245 0xc440a85c48063 0xe0018017022a) (w 0x261c00480dd0609 0x1a9a00bc0090bf6 0x82018c56f01de 0x1e8a010c003081a)) (q (w 0x24dc00140dd84b2 0x157c424832681df 0xf6c54e811715e6 0x456001840d0b42) (w 0x3dc1d78849053d 0x3bc0048469110a 0x1c24010840d0c6a 0x3de08a800307b6))) (q (q (w 0x2ba42af82291109 0xf6c384834f0756 0x456001840d0b42 0x3dc07781d1085d) (w 0x37207bc003081a 0x18d42d0885904fa 0x57206ec003081a 0x8407b80dd01de)) (q (w 0x3de264821e81bb 0x34004800b0cb5 0x2aa409588f8822f 0xc01080ef0dc2) (w 0x574370811682bb 0x10e20aec0210006 0xc2068ae9074e 0x1de1a4834f00ee)))))) (q (q (q (q (q (w 0x15dc2ce82ad0502 0xc206815d01ba 0x1dc2ce40dd81de 0x8430b81c480ef) (w 0x5bc0ee415d81ba 0x103408a842e82cf 0x1da08ac6350006 0x1ecc0f388f1076a)) (q (w 0x1124001840d01de 0x4543fb84b70fc6 0x57431a87eb0a62 0x1de06e87a101ba) (w 0x37403b82ad0fe1 0x34295407782ba 0x69c127858a81bb 0x2a741f58af2822b))) (q (q (w 0x57600183db0e12 0x2634062849f158d 0x57400489b30abe 0xf6c01085a1022a) (w 0x86001840d0e12 0x1034010814d0b41 0x5e411140218006 0x4ec41180650192)) (q (w 0x132c0af80f70bea 0x206446b844b089a 0x23bc448860d107e 0x79c35386ad0d4a) (w 0x15b4019803f0052 0x24005875111f2 0x139412f82851552 0x16742d089330dc2)))) (q (q (q (w 0x20540778021091e 0x8603b8003081a 0x19626a86c50a9d 0x103429086e101b9) (w 0x9d40ab40c58006 0x314284864102fe 0xc20688150a42 0x103449180770042)) (q (w 0x1da010c0770006 0x84001840d08e6 0x861f184928007 0x1de04a80ed103d) (w 0x256164836905c5 0x106a062c32b07cd 0x2492064c4190006 0xedc3ed40dd88a2))) (q (q (w 0x132077c9690f9e 0x394514404d898a 0x4562bd857f061a 0x4ee3e784b90f91) (w 0x1e8a0a6c71b0ff5 0xc743d141578e66 0x1e94001879682bb 0x164a0bcc3f507de)) (q (w 0x29c1c1401b8036 0x217c4cc80c482ff 0xf2c3fd419190a2 0x1b5c1ff88be834f) (w 0x7060dc858c8367 0x26b20e8c8b50389 0x8d406f80570492 0x766005800903e6))))) (q (q (q (q (w 0x203c411802b05b9 0x17cc10380b10166 0x112c23c815311ae 0x15641068209021a) (w 0x564356883f08ea 0x161a015c6a51032 0x1602010c5850042 0xe04152846300ee)) (q (w 0x5141e0802506a2 0x21f4019803f0052 0x22b42388a391122 0x1d3401a8859124a) (w 0x2c00484410006 0x742824077801a 0x6f445e833f051a 0x56444581eb03d2))) (q (q (w 0x21bc450869d0882 0x17cc41f80770942 0x163c238803f0052 0xd442c8925115a) (w 0x3400580090882 0x15cc35381c510ca 0xac47c401d838a 0xcc01f80290b22)) (q (w 0x11c400e8ac30ada 0x2c0068009038a 0x253c101815a8057 0x340048033007e) (w 0xac2c985010016 0x7142b686a510f2 0x2434e801d1586 0x203a015c00b001a)))) (q (q (q (w 0x7ac0f48205021e 0x56440e820f0ab2 0x7442cb850111f2 0x20fc019803f0056) (w 0x1a9440c88790d5a 0x11c400e8ac30ada 0x2c0068009038a 0x158c2298016803b)) (q (w 0x743a8800d0016 0xfb41ff861f02c2 0xdc2ca859709ca 0x1a9443c801d0ea2) (w 0x2400581c50ada 0x99434e4017801a 0x2c004862d002e 0xf5c4d44017801a))) (q (q (w 0x24d4488818f01e2 0x1154229822d031a 0xcc01f8747087e 0x2244456801d0ea2) (w 0xd442c856d0d4e 0x8fc0f98213038a 0x2c006825f002e 0x85c0ec402b8012)) (q (w 0x7142b686a70ac6 0x5244d44077822e 0x1284221809d01e2 0x121c2d389351222) (w 0x45c296807705d2 0x11c401b8033007e 0x2244456801d0ea2 0x84c0e2856d0d4e))))))) (q (q (q (q (q (q (w 0x1394004800b001a 0x3c418889a880ef 0xb644b9857d0d1e 0x1a9c4488033007e) (w 0x141c00a8a470426 0x21e42c983ed00ee 0x163c00b825f0d4a 0x1d44005800d0012)) (q (w 0xac2728471003a 0x7142b686ad0c02 0x8f200ac03510b2 0x244425080f10292) (w 0xa45428611126a 0x224445684710066 0x2400b82130d4e 0x1654204800b001a))) (q (q (w 0x1a9443c80150b2e 0x71401a88590ada 0x5c22a8746802f 0x2400a859509ca) (w 0x1a9443c801d0ea2 0x15ea00ac1c50ada 0x244200bc3d3097e 0x224401a88590782)) (q (w 0x45c0e285730d4e 0x743a8864509b2 0x34001874d006e 0x54561800b0012) (w 0x2e26189aa8013 0x3643c85ff0325 0x7cc1258aaf1411 0x6941f386a8802b)))) (q (q (q (w 0x8cc04f805700b6 0x248a014c1f30496 0x1b8449980090822 0x164c0df85968057) (w 0xd6229860e8067 0xd3401389c706ed 0x114c2888815010e 0x10dc1b98396806f)) (q (w 0x1444004403f8872 0x9cc14540578a26 0xdc42a6405b8bba 0xf041c0407789a6) (w 0x27e1708802813b 0x22440d3857b0ff5 0x2208bc7dd0d4e 0x1be037807300e2))) (q (q (w 0x1ba038c4e90fe1 0x22039c37b06f2 0xa74004415384e6 0x9e413b801c82b7) (w 0x14041338594803b 0x6360c4842882c3 0x8bc12080f900b9 0x6f64cc85868327)) (q (w 0x6fe0f389b111f5 0x15ea0e2c1f30465 0x143400441d194da 0x7ec03741d98a16) (w 0x816209800883f7 0x322103c609000d 0x1044102420986a6 0x7d40fb806e840b))))) (q (q (q (q (w 0x46e08d80c883eb 0x7de058838b12a1 0x161a0dec25d0379 0x882062c589018a) (w 0x13a43614211818e 0xcac0258192842f 0x64e25c878a8097 0x87e2d082790011)) (q (w 0x8cc04d80f50029 0x560f9824b00aa 0x168202ac2790515 0xbbc55640f5840a) (w 0x7840d184248447 0x1ddc103843a8347 0x76e0ed880a840f 0x1f2a0bcc1790f31))) (q (q (w 0x8e431242298006 0x15fc0a583b90846 0x224446b8661110e 0x1a9c35286af114e) (w 0x108a11ac3bb07de 0xca120c0e901e2 0x876352821d10f2 0x926428832b1389)) (q (w 0x10741f7822915b1 0x7e60fc81fa8453 0x75652f81d51131 0x7ee3fd84ef1169) (w 0xe3c48980b10edd 0x632127c53f0b6e 0x37a079c0fb01e6 0x4406f400f801e)))) (q (q (q (w 0x26e04d806e8023 0x1ba06dc0db00dd 0x14644b1406f81ae 0x37e0f38a4481af) (w 0x1b3207dc1190499 0x139c0ee4119836a 0x7760fe8a28836b 0x7f61fd81070845)) (q (w 0x1ec2091c1070245 0x10b42f3424d8016 0xfa418b857a84b3 0x15c4353889107a6) (w 0x9761ea86f884b7 0x98626381491429 0x1862133c56b1365 0x1b84554428187ae))) (q (q (w 0xa1610288b70507 0xafc4a884011011 0x20fc46b81eb104a 0x1a9c35686a50a92) (w 0x139c37387450ae6 0xa363d487ad0f5e 0x1ec419780030eda 0xa1414187b30392)) (q (w 0x256434f42838f26 0x1db4586828d0ae6 0xc0e487b10f26 0xa0e3d9828311fa) (w 0xa162ac846f0419 0x2f2146c4071139 0x2b405183850bc2 0x2f61a6811a815b)))))) (q (q (q (q (q (w 0x157401a80650ea9 0x13fc15e411b8a0e 0x232427f80228537 0xa7633582048047) (w 0x13a02ac12700a9 0xdac2a6429f8a1e 0xd1c34b42ad890e 0x168a15ec50f0a9a)) (q (w 0x12e43bb42bf840a 0xb6625c87bc8587 0x1f7a046c4090119 0x12e4267875704b2) (w 0xb7625c87d485b7 0xb7e02e81650399 0xb72171c43313fa 0xbe416f42e987ea))) (q (q (w 0xdb40d6840b13fa 0x12e426785d0835b 0x133c37b81ca85bf 0xb7c08689970972) (w 0x165c45386f50a62 0x1a9443c85930066 0x2e409141cb8ae2 0x133c2d983590bda)) (q (w 0x22c415d86f70726 0x189c1e881cb09f6 0x21e42c988d70d5a 0x1abc33081850d4a) (w 0x2e617485710632 0xd7405c8a170395 0x21e43308185110e 0x15c435286af114e)))) (q (q (q (w 0x285a05cc2e905ba 0x239c44341858b72 0x16e41ae8a2705be 0xb742cb8033030a) (w 0x3720c2c64305d2 0x77c2a740dd83d2 0x2b020e5c0570012 0x1b440e542bb84f2)) (q (w 0x12e43ef42ef80ae 0xc1601982de85f3 0x28ca186c8f30585 0xa2c08e82c30162) (w 0x177c070805d04a2 0xb0a128c56f0d5e 0x1ab431388af1476 0x101c2b786a510f2))) (q (q (w 0x231c1b8825105be 0x133425980b9132a 0x121c16c819302ae 0x1a9443c81df035e) (w 0x2e62bb86f50ade 0x15ba128c7251459 0xb741dd831193e6 0xdc455c828a863b)) (q (w 0xfb41ab831d0862 0xc560866b0276 0x1bd40ef85770966 0xa2c05c814c8517) (w 0x12e412840b98aee 0x14c41fd82df0082 0x22942cb84cd0dea 0x8ec24882508517))))) (q (q (q (q (w 0x79c53d82df0082 0x21e440c88a50456 0x5342b786a5114e 0x2e412f827104ee) (w 0x11b42668531035e 0x2e62bb86f502ae 0x82c2bc810f0739 0x183430d88190442)) (q (w 0x32c0f386a70d4a 0x9fc001813b0ade 0x97c2bb81570206 0x8ec108410f8456) (w 0x4ec004832f0ba2 0x13342bb800304f2 0x5320d7c4cf04be 0x23ec0aa81af145a))) (q (q (w 0x12e43928757021e 0x11b4298822b03ce 0x21e4353860d02ae 0x2e42b786a51032) (w 0x97c37a81930aee 0x5ac01c82c2821f 0x6be16c8155036e 0x6de2bb899502ad)) (q (w 0x14c43ab81af04a1 0x1ab42f9815708da 0x53412f81b70b2a 0x1a9443c810f053e) (w 0x64c2bb84870ade 0xd2c171410f8dea 0x43a0d6c36d035a 0xffc09d410f8972)))) (q (q (q (w 0x3941ce41b78aee 0xb7c072c3c71126 0xcc2cb826d0423 0x133415f814d036e) (w 0x21e4353861b02ae 0x43c05c856f0d4a 0x144419785770276 0x26f418241b78dea)) (q (w 0x238411a4221899a 0xa7c115823592a2 0x55c4438221029a 0x1a9446b8879114e) (w 0x4ec1dd826f065e 0xb642b786af0cc2 0xb742bb86f5090e 0x2b040a64279836e))) (q (q (w 0xb7413c83ed07e2 0x4ec08786f5036e 0x6bc2ca41b78aee 0x3b418641af84d6) (w 0xb7c1e3889301d2 0x2b040a68403035e 0x17cc0ab84cd07da 0x177c35288790d5a)) (q (w 0x121c16c856f0d5e 0x4ec08786f50326 0x6dc00481030aee 0xcfc16742798172) (w 0x22bc07282df066a 0x1a9c30d84cd0066 0x1a9443c86ad0c4e 0x1bd424382d90ade))))))))) (q (q (q (q (q (q (q (q (w 0x2408185770276 0x39613c80b9036e 0x8ac16e89e70469 0x534287829f057e) (w 0x55c09d827901ca 0x1abc33086a511ae 0x121c16c80b90ade 0x39608786f50aee)) (q (w 0x1bbc115810f0a5d 0x55c2b786a510f2 0x3942bb8003029a 0x241978688836f) (w 0x14c43928757036e 0x1ab42f981af08da 0x21e42cb826d115e 0x121c05c856f0d4a))) (q (q (w 0xc0a686f50326 0x12e42bb815701ca 0x994297822a836f 0x11b4298810304a2) (w 0xc0a681af021e 0x17cc352887901ca 0x121c0c9856f0d5a 0x1d5c2bb81570dea)) (q (w 0x6b4174410f8972 0xfb408780570012 0xc002814d036e 0x1bd425980b901ca) (w 0xc9402e40058aee 0x77c0bd81830aa2 0x88205cc0090192 0xb740c2864307a2)))) (q (q (q (w 0x3962bb814d05d2 0x39416c8a590905 0x35405c8079065e 0x7cc11f880d045a) (w 0xbbc02b857702ae 0xc25986f5000a 0x43e15682d88173 0x9c4004832f01ca)) (q (w 0x15c2bb81570172 0x12cc37a800505de 0x2bc0ab40b98006 0x2be2bb814d05ba) (w 0x1a9440c86dd0515 0x99416e846d0ae2 0x15dc0ab822b03ce 0x2e4057822a81cb))) (q (q (w 0x1bd400282ef0006 0xaf40e540af8966 0xd5c2dc873a8173 0x2bc09d81df0aa2) (w 0xb742bb80b9029a 0x15c259800505de 0x614087417b8dea 0x2e40a6817b0012)) (q (w 0xb74057813b0776 0x12cc2bb805705de 0x882057c0050dea 0x21e43308887142e) (w 0xeec35286af114e 0x55c2b680b987e2 0x9cc297410f8aee 0x15c4352887901ca))))) (q (q (q (q (w 0x43c09d841d015e 0xd5c18840e58aee 0x4ec2a683ed0776 0x3940a680030576) (w 0x1437a84b30aee 0x104c15d40e5815e 0x177406889a4821f 0x28b412f82650456)) (q (w 0x21e4087814d035e 0x15bc35686a50be6 0x12e402e87250eae 0x64c1b9837103c2) (w 0x39416e854d0a9e 0x11b437a85310966 0x1d4002857702ae 0x16a068c0af0206))) (q (q (w 0x396093854706e2 0x9420180ed05bd 0x7842bf81650276 0x39421c8557076a) (w 0x165411583ed04d6 0x224443c880b0b26 0x15dc35386a510fa 0x139408184cd0966)) (q (w 0x5342b781270dea 0x2bc06886f50a1e 0x162bb8157000a 0x1654115825f0a5d) (w 0x2e443c813b1016 0x55c2b685770d4a 0x143c0a684e5015e 0xb742bb86f501a2)))) (q (q (q (w 0x8142ce4005800a 0x15dc002864e815f 0x2e63258006800b 0x842068c36d0531) (w 0xe741cd810b0676 0x17fc2c985970066 0x5961e084cd10f2 0x55a0bdc00505f1)) (q (w 0x12cc2a784e51116 0x25742bb817b0dea 0x15bc356883f000a 0xd5c2318a0a8307) (w 0x614129854c830b 0x122c0c181d30e5e 0xb0c37a84b3059a 0x5ec31385f30326))) (q (q (w 0x15bc356883f12ba 0x238416d4183800a 0x144ae817b005e 0x139422b854c830b) (w 0x10142ca81ad8276 0x6b20d7c4b30222 0x6140d788af02ca 0x1a9c16184b304ba)) (q (w 0x5ec35288790046 0x1ab441f895d029a 0xdcc00285770ade 0x59637a818305b2) (w 0x24093843d00a9 0x28a202ac5a501a2 0x5640f3816b00fe 0x14412e892502ae)))))) (q (q (q (q (q (w 0x22442f9805503a6 0x64c2b786a70d5a 0x238426684b306e6 0x1bd40bd800512ba) (w 0x594001813b0586 0x5640ab40558aee 0x74c0c9803902d6 0xb642b686ad0be6)) (q (w 0x5ec02a85770586 0x7412985a282af 0x1ab441f815701a2 0x59402a82d90ada) (w 0x5ec002895d0966 0x244c0bd40558dea 0x15b435288d707da 0x592068c05505b2))) (q (q (w 0x1540688373053a 0x178a02ac6f50966 0x41404b89270432 0x108c1378925073a) (w 0x67430d838f0482 0x224446b86610afe 0x25e35386a50d5e 0x257447084cd0ada)) (q (w 0xc09d83bb000a 0x34602a82dd0aee 0x25e1f783bb012d 0x15dc001813b0ada) (w 0x144ae88e1099a 0x109a082c05505ba 0x13da0abc887152a 0x9642e783d10c66)))) (q (q (q (w 0x1a4385815707f6 0xf44074857e82af 0x1d5c0ab810704b2 0x1bd429884b9099e) (w 0x224416688e1099a 0x4140a6817b0e16 0x3a602a82dd0aee 0x3a2082c2011249)) (q (w 0x20fc43c8661005e 0x1ab435286af114e 0x5ec002895d0d4e 0x4344cb40e98ada) (w 0x15b435288790b2e 0xb6c0bd80e905b2 0x1a9443c86a711c2 0x2574356883f005e))) (q (q (w 0x229c443814d000a 0x15dc02a82dd0ada 0x25740a6829b02f6 0x15b4356883f000a) (w 0x5ec074857705b2 0x260c16c402f81a2 0x144ae817b01d2 0x15fc076838881a3)) (q (w 0x1a41fd82df07a2 0x224443e84cd029a 0x21e4356883f0d4e 0xb7416c856d0d4a) (w 0x5ec074857700aa 0xbe01780d10682 0xbc00180970275 0x15dc02a82dd0ada))))) (q (q (q (q (w 0x144ae88e1099a 0x263c1028a76805f 0x15dc017864e80ab 0x25e55880f4805f) (w 0x167c2ce82770409 0x3a600881f881a3 0x1f92083c2a90e09 0xb8404e413b89de)) (q (w 0x53605886d6813b 0x25020abc3ff03ed 0x2454211853312b6 0x2e435e416587ea) (w 0x16e093805a8173 0x2a3a0bdc1cf03e9 0x296c363418391ba 0xe1c04985ae830b))) (q (q (w 0xa9417a4193921e 0x201430e81930612 0x165c01984f30216 0x21e435e863f0b26) (w 0xe74261857b0d6e 0x133448683508217 0x126c27681768327 0x17dc2d8828f0eba)) (q (w 0x5de22185cb0b8e 0x6b622381ed11dd 0x6be2b688730a79 0x1fec261811715ed) (w 0x22cc3d241178fea 0x171c49287070e6a 0x119415287670e0e 0x6de2b686a7115a)))) (q (q (q (w 0x119c0db81490f21 0x1fe42b686a7115a 0x1a9c45684650556 0x1dfa0dbc7f90ada) (w 0x15b4353887d02fe 0x1f740db83cd0ff2 0x2841598570836f 0x6ba0e5c49303fe)) (q (w 0x8063ad81cf8986 0x1b840ec8933015d 0x1cb437f8806815f 0x88637080088423) (w 0x25c06885230945 0x8ae4308574812f 0x8ca11ac4b310bd 0x30439c42418302))) (q (q (w 0x9462b986af0bbe 0x1d2424381af0eb5 0x86c04180851436 0x5b42b986a710fa) (w 0x73c3b1421b8142 0x94e041808504aa 0x141c2438a3d0909 0x966229807f010a)) (q (w 0xb1c26c87110ecd 0x114c0f981f50e8a 0x9bc12981fe84df 0x206412c875b091a) (w 0x1ab4352862710f2 0x53c0a1821b0ae6 0x20c03f816b02da 0x15bc35685f30e82))))))) (q (q (q (q (q (q (w 0x16ec16a421b8ebe 0x94e3af87490552 0x1d8c12984870401 0x15ac3af8083010a) (w 0x20e408d42018436 0x274c2c580f90ac2 0xc6c004849300ba 0x153403281c30686)) (q (w 0x134425584a90a9e 0x46e10084530a0e 0x1ab430082350a79 0x1d6c04180850ade) (w 0x5b208dc75f0236 0x73a0b6c56f10d6 0x5aa042c083010a 0x2143ad8035029e))) (q (q (w 0x1fc2b686ad0be6 0x1d8c100875f0106 0xbc48440358236 0x1d8c2b5893a8107) (w 0x20c221837e810b 0x22b42ef80c1005e 0x2042b886a70d5e 0x17c01a85d100fe)) (q (w 0x18c02280610082 0x20e04287390086 0x28403f808104a1 0x5b203fc75f0106) (w 0x1fe3af807f0286 0x10402f892b0ba1 0x10c031804500c2 0x1d7c01a807f03ca)))) (q (q (q (w 0xd424e8760806b 0x10c0318041008a 0x1ab42f9805f00c2 0xd639e875f0ada) (w 0x217a020c3d313b5 0x80c535404389a2 0x21e444f85970066 0xd446b838f0166)) (q (w 0x1fac58287b2808b 0x17e3f887e30f1a 0x1cb2030c1e90b99 0x251c085402d805a) (w 0x15ec35b88790bfe 0xb41e084c303a2 0x61c3464063806a 0x1fba03fc23f04e2))) (q (q (w 0x25ca040c7b70256 0x223c0ee40838782 0xc0c84085806a 0x1f9c22081b68143) (w 0x1f8c2e487a08183 0x1eca085c7f90f66 0x216c062411b883e 0x24220a7c56b0496)) (q (w 0xd44824005800a 0xd4493416b805a 0x61e01a882682db 0x16d2024c0350091) (w 0x173a0c8c02d006a 0x174a0dbc035005a 0x20120e1c02d006a 0x208a0e7c02d006a))))) (q (q (q (q (w 0xb42d841d1805a 0x79601685ac83bb 0x1592000c02d0001 0xb43b24201805a) (w 0xd401689ec8407 0x94601685ae8437 0x203a129c0350cdd 0xb428e4259806a)) (q (w 0xd4408426f806a 0xd45144279805a 0x46601a811884ff 0xa2e01680351509) (w 0x27a2147c02d05c9 0x98a14cc02d006a 0x28b2131c035005a 0x4e214dc035005a))) (q (q (w 0xb404c4139805a 0xd44d44099806a 0x19e01a8066853b 0x159a156c02d08b9) (w 0xd40af42b3806a 0xb401a82c482bf 0x45601a81148577 0xaf6016803514e9)) (q (w 0x6e01680350035 0x1852026c0350099 0x88a161c02d006a 0x5da111c035005a) (w 0x8420bbc035005a 0xb40224035806a 0xb60168060808b 0x1932030c0b1041d)))) (q (q (q (w 0x6dc0b6420f84b2 0xb160e8816c8423 0xe741cd86ef0229 0x45632a86bd0d92) (w 0x15640f481eb041d 0x184106826d04d6 0x70a0f4c1590162 0x40c067420d83ba)) (q (w 0x79c44687b4819f 0xfbc00187cc8207 0x23ba107c7d90b7a 0x1c43f5426d8236) (w 0xb1e017857a80e3 0x2992167c5dd07f1 0x146c25842d5836e 0x18ac0b642d988a6))) (q (q (w 0x5cc0b8822285b7 0xe0c05182788447 0xaac42b877b0f1a 0x20d4332863b054a) (w 0x9b608d844104da 0x2aec0ad837d0db1 0x114c28c815b902a 0x2234499826d0fc6)) (q (w 0x3841da85870966 0xc2c4888101f2 0x8b407d80e884db 0x1a074c003033e) (w 0x1e3444586770bde 0x1f343ec877b0f42 0x1f8c27384490006 0x24c207dc7eb0fe2)))))) (q (q (q (q (q (w 0x1dec3d080990802 0x63c0d280e90506 0x1bfc07d865307ca 0xc3e6832b0966) (w 0x1fc43f184e70892 0x17c3d040998fd6 0x2664062405f84ea 0x17c04c40e98006)) (q (w 0x17e2c4858704da 0x25c13680e90b0d 0x1d4064405f80be 0x7cc42e407580f2) (w 0x167c05e84a880f3 0x26627981ce812f 0xdb41b8805b0011 0x13d40ea405b8aa6))) (q (q (w 0x3a625a81b4817b 0x3ee164836b05cd 0x24920dac2290fad 0x71c08041038206) (w 0xd8c02486388203 0xcd40db85448093 0x1be037822e838f 0xe041c182a50035)) (q (w 0x1924325887d0d92 0xbb40b882c48037 0x125424b81ed05e2 0x4520b8c67911de) (w 0xffc03141d58c7e 0x9b61328a8880c7 0x1f20c1c18313ad 0xb431b407d8bfa)))) (q (q (q (w 0x7760ee862e8593 0x1984352887903f9 0xefc1cd41fd8d5e 0x37c3d442dd85da) (w 0x4dc01442df8ee2 0x3140a780ff01f2 0xa62b5824b03e6 0x142404bc0970b39)) (q (w 0x89c2c3413789a2 0x4dc1a6855d095a 0x2428a84d1108a 0x22209bc27d04f6) (w 0x22621f88910c36 0x15fc100831304fd 0x1b2444384210af6 0x8820a7c65f0d7a))) (q (q (w 0x80606885230a4a 0x5c649281ef02e1 0xb0a068c50f01a1 0x1abc33081fd142e) (w 0x227c12d82108443 0x253a108c5710d4a 0x89e05a820b0222 0x283c19989910d1d)) (q (w 0x1a9446b86ad0c02 0xb8e44f81b684f7 0x156422282270575 0x14e44df82d485cb) (w 0xb941138197035e 0x2064356860104f6 0x15642b686a511ae 0x2854567857d088e))))) (q (q (q (q (w 0x224445684c30dda 0x15b4353887d0082 0x6be1ea83cb0f9a 0x118414780a30709) (w 0x5b414e81e70ffe 0x1bb43b8825d0082 0x1f342b786a710fa 0xb447740a38336)) (q (w 0xa7216ac2a508c2 0x24f43e240ed81da 0x1f342b686a71122 0x297c0db815e85cb) (w 0xb7e40c82de82bf 0x160a173c56f0f99 0x15ac42f88cb0352 0x1e5a0d4c7cf04ce))) (q (q (w 0x543d487cd0256 0x214442f8653034a 0x1f3c13387c90352 0xa940f682ac802b) (w 0xf5c0b689eb053a 0x128448880f10336 0x1bb44da88ab0886 0x1a9c44888ad0d4a)) (q (w 0x15f20d4c7cd0ade 0x1a9c44884c30146 0x1f1c45087cd0ade 0x6a43e480d30f2e) (w 0x542b786a7115a 0xa340af40a38f9a 0x1a9444888790353 0x1bb4134856f0d4e)))) (q (q (q (w 0x229c17342ad8f9a 0x57a173c8a50d92 0xb9c35388910dda 0xab42b786a510f2) (w 0x28c3e880150f9a 0x21e415685970812 0x28c3e8856f0d4a 0x6ba156c7cd002a)) (q (w 0x15f4078823d0336 0x15bc35388911212 0x184426187970f9a 0x288c1468995036e) (w 0x15bc35288790f2e 0x5405187d10f9a 0xfb44a840a3855a 0x12820d7c373039a))) (q (q (w 0xc1c3e4829d0292 0x3c40d7805d0c7a 0x12cc48486b9076a 0x1e140f080150dda) (w 0x1f343b880a30f96 0x121c0f487c6835f 0x22b437681af0a9a 0x1e1446b88190d4e)) (q (w 0xb7c109877106e6 0x15bc35280a30f96 0xb8c2f441af8f9a 0x2fc45480e7024a) (w 0xe450680b102aa 0x1ee43b881258f9a 0x10740e98785035e 0x1a9435685f3132a)))))))) (q (q (q (q (q (q (w 0x1f342b786af0bbe 0x15f41b8897482ab 0x1cba0d7c2371572 0x1ee43c281d3832e) (w 0x1f1c18a8487053a 0x3c4376885708d6 0x66c1e9829c83d3 0x3c445686ed03d2)) (q (w 0x1f1c4fa87c883d3 0x24240f4857c846f 0x17cc2aa85530966 0xb7c10987710d5a) (w 0x28c3e586a71122 0x1f3400a856f0d4a 0xa740cd81d283d3 0x24242be831501e2))) (q (q (w 0x1ab42f986a71122 0x1b3c05f41d38ade 0x12cc02d813d023a 0x1e1401c822b03a6) (w 0x7a41ab83730f72 0x6bc3b882df0426 0x1abc44885df02aa 0x1bb42b786a70d4a)) (q (w 0x28c3e580150f9a 0x4940cc813880b7 0x8da05fc03905a6 0x21208ec1d900ae) (w 0x10e41da857f04b6 0x1ee41b9811d024e 0x202c4ca841d017e 0x1654135859307da)))) (q (q (q (w 0x28c3e5805b09ca 0x17cc353887d0d4a 0x177c356883f0c4e 0x1f3400a856f0d5e) (w 0x2532042c7850ee2 0x474484812701ca 0x1ab4448883f010a 0x164c1f6856f0d4e)) (q (w 0x139440587a90f0a 0x1f2c3e6801500b6 0x1e5c3e686430146 0x22b4017891880b7) (w 0x2163e6856f0d4e 0x169413b81df0ee9 0xdb41b880091572 0x1ee42218084817f))) (q (q (w 0x143c00a8555090e 0x43c05f80d30f92 0x28c3e5805b0fa2 0x10e41da8004810b) (w 0x77c10282bf050e 0x143c08780bf010a 0x1f4400a87cd01a6 0x1605187cb00b6)) (q (w 0x97c13a88fb0f51 0x139457587c8802b 0x1dc2042c5a30c82 0x5404283ed12a2) (w 0x1a9441f881911ae 0x1f1c0ac856f0d5a 0x1f443cb8785000a 0x28c3e587cd00b6))))) (q (q (q (q (w 0x561388152800b 0xc2c19c82db05e5 0x16e24b8499089e 0x2160868111071d) (w 0x262a051c4c305c9 0x1ae2014c56b0052 0x1ea205fc4c10472 0x110c24780291526)) (q (w 0xa63cb87cd000a 0xa43e780ef058d 0x123c2b686a71122 0x56a014c7cd000a) (w 0x15ac229851911fa 0x4cc137878481cb 0xa9407287c70882 0x22b404587970556))) (q (q (w 0x15b407084b30d4e 0x214406283b510be 0xa43e4856b0f9a 0x792045c00504aa) (w 0x1b3c51040918122 0x1a9446b80050f8a 0x3163e887cd0aea 0x3bc4b9408b8116)) (q (w 0x22c3e780050f9a 0xdc55d874c81cb 0x1f2c28380c511fa 0x39601487c901ca) (w 0xfb41e4832f0565 0x16740f3825f003a 0x21c28487a90b3e 0x1e5c01487c90dda)))) (q (q (q (w 0x1f342b886a51032 0x23fa00ec0e50f8e 0x312014c23f03e6 0x14051401d803a) (w 0x22c3e7801d0f96 0x760dd82c2800b 0x120421285410b7d 0x9d42d0859f0412)) (q (w 0x22dc10f408b848a 0x9d44d340a391fa 0x142409b859e818b 0x436142839081cb) (w 0xb2a087c1dd05e5 0x89c0e7411d88b6 0xbc417682c4824b 0x1b6036838e826f))) (q (q (w 0x4e624b82230929 0x4da09ec0030009 0x1ecc3f580cd018e 0x29c15e40c78dfe) (w 0x1a2a09bc3810706 0x7e403741538322 0x14077839c80df 0x20a41cd40ef8006)) (q (w 0xc002820f0fee 0x1e841d087b282ab 0x111422382ba82b7 0xdc55d80c88333) (w 0xde05785090d2e 0x22443882191249 0x22630d839d1122 0x1f943d184410205)))))) (q (q (q (q (q (w 0x186c1ce80c30112 0xc002856d0d4e 0x142400180050776 0x51c3d14089806e) (w 0xfbc04440c98fca 0xdc00180050192 0x21c4266827e8113 0x229c4488abd110e)) (q (w 0x1ed41f7856d0d4e 0xc00280890dce 0x1e640a387aa8113 0x2bc01b80890fa6) (w 0xc7c5524089810e 0x157404b40c98b3e 0x25e26880af0a12 0x161c12b80c90925))) (q (q (w 0x3942688097094e 0x4fa04bc0af0a12 0x55417588db00ea 0x2bc08d85db0bf2) (w 0xdc3f184410a12 0x2203ac0970112 0x5f446d84ad0346 0x5543df82eb06d6)) (q (w 0x27f432485f91226 0x46c03a89250bb6 0x2bc1078509010e 0x22401b87e30882) (w 0x46c4784075812e 0x1d4259804f1052 0x1fdc01b87e30882 0x2bc28480030112)))) (q (q (q (w 0x1f423e4003812e 0x1fcc05487f6809f 0x1f61d9800480eb 0x1bfa043c3ab0009) (w 0x15ac26d408991da 0x2a612a8248812f 0x22a057c48701f5 0x15b43fb408b80aa)) (q (w 0x39600f82bc8193 0x6f207dc12d0f65 0x7ec3fb41038ad6 0x4fe2ac8198825b) (w 0x12039c0730009 0xc04002417d85fa 0x68e17f80048333 0x120d7c3d90009))) (q (q (w 0xf7400241bd87b6 0x776205800483a7 0x120f4c40f0009 0xea400241fb87be) (w 0x36606c8004840b 0x1206ac0d50009 0xf840024219874a 0x36e06d8004843f)) (q (w 0x12111c3ad0009 0xe6418140058762 0x461cc8010846f 0x872007c399001d) (w 0xffc00d421d87ea 0x72e2b581ca8037 0x1a9211ec3c11241 0x8da0b8c6a702e2))))) (q (q (w 0x12c400984d7069a 0x92608081630956 0x95e3f584b70fe1 0xa62010c56b0041) (w 0x186c492839d03da 0x9bc178839a84df 0x8d4327426f8c36 0x9c608d89fe846b)) (w 0x124a0bfc3cd02fd 0x9de2c3858503f6 0x142c0d9045d 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,17114734827),(2,990907380299677786),(3,1540284404982013977),(4,13825851550),(5,1711436585461620827),(6,1022595298863129988764430729307),(7,734173611150237787),(8,878288799226093659),(10,13825990843),(11,208915598762061),(12,2293765),(13,188574767743067),(14,2877975834164675797022),(16,16980476129),(17,14094924830806597451855),(18,186925366075412),(19,1040455773703495846),(20,1098981124959649940),(21,17114685665),(22,1787965339641208836),(23,15704498285),(24,1080992561818968124),(25,210015244501039),(26,36270652577777240387076114),(27,140203907703015),(29,145140367032329),(30,137),(31,1085491220154384544),(32,22818037837),(33,16980517099),(34,15237582613717503426564),(36,237708971168674597677161480196),(37,1067474620473893042),(38,1747458785141817348),(39,8781695141208057798856),(40,208915598630972),(41,22817767491),(42,140203907621051),(43,132507192058014),(45,492747146377226122766426051666722190229508),(46,13691617436),(47,9408979022454122315896),(48,1396149973036613657),(49,572025879736836100),(50,8892402629447505428653),(51,307038147393944822736010575876),(52,1720571878760570927),(53,66528037658660),(54,53882378403862),(55,7158192487895150117023),(56,1080992561953177711),(57,14161297498),(58,9298240003512543969374),(59,8892402629447505420493),(60,12752216234),(61,6815701749346197538292087801585689),(62,999914579554418778),(63,15772115119),(64,9371999934020295008311),(65,68727597834331),(66,22951747615),(67,999920077649821786),(68,5),(69,140204713058491),(70,210029673177119),(71,9372081028507381792864),(72,14499438098204355371012),(74,70126220865768382243831944),(75,16980517084),(76,14462819373070820950046),(77,106663500800149),(78,12544929994387466723419),(79,12544930007586572320893),(80,1148557009308434656),(81,17114652894),(84,2072781),(85,1269909),(86,37385073221640),(87,8892371093803075444872),(91,1878069770264731703),(92,1715924790449463321),(93,1261038134381191188),(94,4685981960857706684457),(95,563016481055924269),(96,1144040764222718060),(98,1148547113099706555),(99,579412157863798495400436187163),(100,25234997372),(103,10404679761800655495186),(104,140203907670241),(105,140203505017057),(106,102814874558554),(107,1148547663124029642),(108,102815008776282),(109,873801142919979098),(110,229255355490339),(111,1396185707433091097),(114,310772565826306066),(116,1630365194696581162),(118,2804179850669911613444),(119,12766295455465487450138),(121,1058448727709327517),(122,140202833592494),(123,208915598811213),(125,1135039062526607418),(126,210015244632155),(127,1098999817059991709),(128,1400999),(129,139104328958109),(130,1878054924911566887),(131,195720318378057),(132,1261060124546637832),(133,1144040761672532062),(134,12618969118933311217686),(135,222852783929093840212819329028),(137,1135039063399334109),(138,1039908021006601602767564234756),(139,1144052859925168254),(140,14130777986340582334468),(141,12483231795),(142,1071986469458370723),(143,106395802739668388193443848),(144,1585320401456832537),(145,14094609578827983323160),(146,118486167848537798599917614),(149,66527634612279),(150,9372081028500267262014),(151,8120942662),(153,229254751510547),(154,128451984121095870547787811),(155,102762089066330119387365380),(156,60149798141751235799932432834730622980),(157,9372081028507380973679),(158,2089050),(159,6937351637196946409043844097343492),(160,4685981960860928294960),(163,66527366176823),(165,188022998360095),(166,1540300897656430617),(167,126941897095534071614504964),(169,201765618565150),(170,12766295455465487663178),(171,572007184414990361),(173,102262635249758),(174,138553498247222),(175,7748821341412801958689319816511492),(176,1720444883556589615),(177,11678310562),(178,871548175663875464219966799897),(179,13356212885382383886439),(181,856686849419560108615469981700),(182,1747438439814627332),(184,7646740800030267707718148324294660),(187,4036588706510639401915147547395314026906009604),(188,15033163830),(189,127558852616371),(190,129206375243866),(191,186923486519321),(193,572025879401291838),(194,210564866080818),(195,1769956437951479812),(197,188028971368506),(198,1058449279075770522),(200,224855362748446),(201,68726054158413),(204,129206240960602),(207,918838790138970266),(208,1400997),(209,129206509461594),(211,1144052852273717341),(212,945901042652929926596542054404),(213,1486240109874995269),(214,27716444195),(215,123709890863194),(216,8855509141299683270830),(217,69826371084310),(218,131956428636255),(219,213860246470686),(220,139104127639708),(222,139103322218586),(223,441386852302643238),(224,9335151508813493272732),(225,217708537167902),(226,103366643761306),(227,945824577541238800366258470942),(228,16980517089),(229,76472085163938270543577156),(230,1013431976714698909),(231,215509513912350),(232,1751936541212688388),(233,123709890469978),(234,844313494799511519333502607364),(236,132507192090782),(237,314474553079809162433905778743),(238,123710025097306),(241,594281344819634415148780257416),(242,1769950939722170372),(244,123710024704090),(248,1058450378654703779),(250,1589427),(251,572008833682432025),(252,13020651699),(253,139103053652058),(254,1697926885017354271),(256,17114652897),(257,2877899259225504448536),(258,116012101099610),(259,70726071594098628940455986),(260,131406673731742),(262,23576488659887275137712132),(263,15033368671),(264,314474553374668802597926961156),(267,38387564223372723652878391),(268,121509659238490),(269,314460346836157933512206548996),(270,207266465685601),(271,139103053258842),(272,7748813913771533134155704107974702),(273,999920077649428570),(274,9335110951675620638893),(275,1396182408629731359),(276,131948912320607),(277,4464472393944639283225),(280,1612358492500017231),(282,15704457325),(283,927853687049044059),(286,207266331328603),(288,8670816494189718904986),(292,626469599635657140301351673947),(294,114856808138283408859815994),(295,188031925026910),(296,216060678782980),(297,235231579674516340720154148868),(299,1080992561818959981),(300,31132459499919444575141892),(301,8389599309),(302,68727597146137),(304,1603343594650181673),(305,1765453939111059511),(307,16980467937),(310,4685914379924992835609),(311,69288179740780991455152561952884359172),(312,460552082436648254270452752439),(315,139104597409882),(316,2804202359321729925138),(317,1697923587556343887),(319,4021732515179359600644),(320,195721190719565),(321,9408979016955557527610),(322,7010609527555859144794),(324,138554169589859),(325,1751970081485447198),(326,210015244656719),(327,213861655527428),(328,8892402629444485013660),(329,12027736557651680100423),(330,15680173856103229587523),(331,8707921672961711890605),(333,945824577541351404649922805790),(334,2804179850669911670788),(335,140203907670203),(336,16980467932),(339,1612358492768493606),(343,1053965466496483421),(344,1540354224306241591),(346,10940022933),(347,13422755909),(348,188021387845654),(349,465557787074307038095259000192121981599748),(352,8120770580),(353,2877975834164675854366),(355,208922913775708),(356,1517749361998979076),(359,918837140267589786),(360,1062978720179380399),(362,15238798571872998170628),(363,7181443149),(364,1058472919918264490),(366,1558304301251256397),(368,139651399532613),(375,8892393620598916128926),(381,9003078582589929660564),(391,22817677389),(400,24361320498),(401,572019282264277054),(411,30830375736082308503060484),(418,1630372891680661546),(426,2974053),(433,12396644407632502292552),(435,208930027315229),(439,14094370921041806483550),(442,9298212981914779746415),(463,1139544861982818491),(478,12765583799854018551837),(487,1711436585461620813),(491,195719647174733),(500,8120926276),(533,7140240110045289805723028951760968),(559,911217564834519616688321085487),(573,66527702114372),(575,208915598368797),(576,1004406083547447455),(577,1085494517682479270),(585,16980213949),(592,195721459228708),(605,23891632205),(613,1711436585461309485),(623,139104396091548),(624,138554371817629),(625,138554573168797),(660,1603407919570575428),(669,1720444883153936415),(673,1540300898059083801),(685,8744810636617775857818),(724,1144046255204180077),(746,28454961202),(747,28253634610),(750,13691756731),(751,3514649),(761,3481897),(768,3481969),(770,3449143),(773,13135135732753557717028),(777,8892402629447102455981),(781,3416411),(785,3252551),(787,3481929),(788,3514697),(798,132507057873052),(799,3449173),(801,3137657),(805,3449175),(809,139103322218668),(816,3514721),(819,1612358492768493638),(826,4169446102447027535913),(829,3416427),(831,3481963),(840,855786745484386458),(848,1071985919098699949),(860,68727597793340),(861,8120746006),(878,14094708658021262049327),(882,1720444883825385534),(887,1720444882952609847),(888,1720444884227989583),(892,66526627733529),(902,228706942173246),(906,13135225823437870047300),(907,1008908579635978298),(908,14094393464880010092638),(917,123160268906652),(927,1396148323769171990),(989,123158724870213),(1023,8120975410),(1024,59380204978212),(1029,1720444884026351671),(1030,12752216218),(1035,2809977),(1036,3383607),(1037,3088695),(1048,1396149973036711961),(1050,59380205125682),(1051,195720318304323),(1054,22818234460),(1055,3481959),(1063,210563725279268),(1064,2072796),(1065,1630365194897940522),(1066,1071985917487964323),(1069,8154307660125851435165),(1071,2072812),(1076,103365905481791),(1083,544996034964373574),(1084,3383679),(1085,572023679438250039),(1086,3416405),(1088,1139544861915447452),(1092,1720444883154198590),(1093,13208364209366475661353),(1094,17114292378),(1095,2785285),(1096,3416445),(1097,68727597662268),(1098,140203907670206),(1099,4464607518428148195369),(1103,27717001295),(1105,104466222637210),(1110,3416421),(1111,69827109437534),(1116,210015244525630),(1117,1612358493171146790),(1125,16980541660),(1127,23892639749),(1128,1558298803558899738),(1129,210019539738721),(1131,3383639),(1137,1720444883153936439),(1140,69827109306430),(1143,27716763698),(1144,563009333626634290),(1146,23891640325),(1147,139104597278877),(1150,17114652847),(1152,1135039062526001245),(1155,23958618180),(1156,68727597793372),(1160,208915598762076),(1164,195720318304329),(1166,1135039063197188132),(1170,27985199154),(1173,8121049138),(1176,441404444488687641),(1182,208915598770273),(1187,1720444884228071518),(1189,186925365960777),(1191,8120942614),(1192,188022797033497),(1198,15705358435),(1206,572023680713678942),(1208,1603343596327903268),(1211,1080966173539803194),(1221,139104597278907),(1226,210015244181535),(1229,196819964190758),(1230,8892402627797768020144),(1232,572023680512303195),(1233,1720444883825385566),(1237,1711436585126076507),(1240,20871659570),(1244,188025011920966),(1245,1139515171880190122),(1246,1720444883153903647),(1247,1396176911071592495),(1249,945889565199456730110275158082),(1250,16980476092),(1262,22817808461),(1271,13577375657530682105897),(1272,1396185707433091094),(1274,13208440772759499759657),(1280,1720444882952609823),(1281,186923487027273),(1282,14093884491596361588791),(1283,22817759309),(1284,139100973129898),(1289,231454378844210),(1290,195720318099492),(1291,14094897809208430526543),(1292,15704457315),(1295,13356212885382383886434),(1297,1720444884227645487),(1301,1053968765165699183),(1306,208915598368813),(1308,1603350193733214249),(1309,945885326617211867331729629209),(1316,188022797180995),(1322,1720444884228071486),(1326,195720653922377),(1327,1720444884227678255),(1329,572019282264440900),(1331,13624737991),(1335,1396146124410445846),(1341,14094708658021262049311),(1348,441386852034166809),(1351,208915598770267),(1352,7464758664006353824778966415245360),(1361,8892402629997194125513),(1371,66526963785748),(1373,17114710175),(1374,1878069771338784859),(1391,1144052858850607199),(1392,9372026982006338297924),(1398,13135216819544397938756),(1407,138554573144173),(1408,1144052859925217400),(1409,1711499815500619836),(1413,13208377722364716572713),(1414,102258474147863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1720d0c1a10389 0xfc40a7428783f6 0xa1e10f82868533 0x10da156c16f00f1) (w 0x77421c42b38252 0x49c01f42bd86da 0x4404d403f83d2 0x6bc0e9805c8023)) (q (w 0x1ecc06182328137 0x1bfc30d826f073a 0x6be00a822e824f 0x21a0e9c0d50009) (w 0x12a2117c1a303ba 0x2cc01a42338346 0x146c11942bf816a 0x13d404c423388a6))) (q (q (w 0x242ee806e8133 0x68c0cc817d002a 0xb44229811d0952 0x54142800880df) (w 0x1bc16885610a36 0x67a08ec245073e 0x60414b80150432 0x66422c84a88303)) (q (w 0x67c14880da833f 0x36445140db81aa 0x8cc16880150012 0xf044784219847e) (w 0xa5e0be84ae850b 0xa4442a8059046d 0x216c21c40598026 0x6240798243069a)))) (q (q (q (w 0x4c0fc829110aa 0x241c083401386da 0x8d43f587bf056e 0x7cc0d081fe81e7) (w 0x68c0434237847e 0x1e8413887b2810f 0x35c28c804e8487 0x35e003876c809f)) (q (w 0x1e7c0f384431511 0x9c63d887e90ef2 0x36e06d80d903b1 0x156a0ecc95d0ffd) (w 0x2b82148c2b50156 0xf0c37c42b585c2 0x94612887fe858b 0x6320a9c1530a05))) (q (q (w 0x2d44a742cb81aa 0x7a400440b58812 0xb040d6809085a3 0x24646b8a49071e) (w 0x15ac329829105f5 0x832160c24b03e6 0xc641c042d3854a 0x44400e42db862e)) (q (w 0x1261878048803b 0x7a606c81e90445 0x271214dc6dd0535 0xa4c41b42df8496) (w 0x7ec249888085c7 0xa862b582a1043e 0x10aa172c14908cd 0x1a9c43e83b71406))))) (q (q (q (q (w 0xb92173c6af0cc2 0xa6a172c443097a 0xb2174c8791032 0x3c008402d80a6) (w 0xbec50481c504fa 0x7cc2c48653034a 0x842b5813d0496 0x3fc07c81a0801f)) (q (w 0x92c0f982df09be 0x962008c0970ad6 0xcdc25e817109f2 0x9bc15480e30196) (w 0xe741cd81ef071a 0x6b450383810706 0x21f430d892511ae 0x8622186a70d4a))) (q (q (w 0x3e0e48103001d 0x9c2029c321092d 0x1fd43cf87b104ca 0x2c3427481b2812f) (w 0x3e63db87af0f26 0xb7a07fc47b0fd1 0x5c61f282670582 0x1a9443c83ff0e31)) (q (w 0x4ac3d241a18ada 0x25c07c81a10fde 0x99c42881bd02e2 0x2640598250812f) (w 0x206453d880b13e2 0x2662b886a510f2 0x3e62b581bd1195 0x5c62b581711315)))) (q (q (q (w 0x1e7c0da887b0f61 0x7e400a89ba8343 0x74c0cc81a3094a 0x696122858d0382) (w 0x6940e082cb00e5 0x1bbc0c541a5848a 0x62a0d9c8d710f2 0x24643d341b58e2e)) (q (w 0x88c06c8008837b 0xac43cc4087810e 0x1de400387d68383 0x2ac01441c58f3e) (w 0x15ac0f9880d044a 0xdbc2cb825f0053 0x2ae2b686a510f2 0xa612281f10051))) (q (q (w 0x2ae05583ff0541 0x13a412f82ad10a5 0xedc00641d394aa 0x1f542a18776801b) (w 0x19ec43c88d703a6 0x25c2b786a70d4a 0x19ec0e942238156 0x1e742b786a70c86)) (q (w 0x2542055c0ab0446 0x1f5c35288d70452 0x1e7c3bc80970ada 0x37c3d540ab8156) (w 0x2542111c8190ee6 0x22e4132876d0e2e 0x235c43c80ab0446 0x88e04b856f0d4a)))))) (q (q (q (q (q (w 0x2444e1804d05c5 0x5e4097812112da 0x6dc0e181cf0c46 0x1dac52f853b0de2) (w 0x88c37187930f32 0x22b443c88d70cc2 0x15bc35386a50d5e 0x25c0d080970156)) (q (w 0x60402e404d8156 0x114c08e823303f6 0x85452a40918372 0x69410f80908157) (w 0x71c02382028123 0x11e50b84210846 0x1a9446b80070efd 0x1e9404b87dd0ada))) (q (q (w 0x8ac3bf411d809a 0x1f7417087c306c2 0x25c02687910fea 0x52414989708243) (w 0x29bc0e182530c46 0x27740bf83f30d76 0x79c4a880b11062 0x1c1c04887b70296)) (q (w 0x22b43fa856b0fba 0x235c40c86a710fa 0x1e943c8856f0d4a 0xb34236811d012e) (w 0x24602681210efe 0x5fc15d81eb04f1 0xa940a287070296 0x2b8403584bb05ca)))) (q (q (q (w 0x1f743bf80910fde 0x1a9c43e88ad0fea 0x15bc35288d71032 0x25c02687a50f22) (w 0x50c23181ca80d7 0x7ec0cf816903ea 0x16342728535076a 0x56425988970fde)) (q (w 0x1f9c06084411616 0x17cc41f811d00d6 0x1e943c8856f0d5a 0x1fd412a856b012e) (w 0x9c004404d809a 0x14642298abb0492 0x9e05188fd027a 0x78c12783ef0f75))) (q (q (w 0x21f41ca83810546 0x122435386a511ae 0xf41da80270ae6 0x13442880a9027a) (w 0x1daa013c04d0142 0x79c0f781ed026e 0x22b443e892511ea 0xa0c0c785730d4e)) (q (w 0x99c007865312ba 0xed425980270402 0x3e026885110be 0x137426f828711ed) (w 0xffc036402784ee 0x1ae15b8834809b 0x3c2b5825500bd 0x1e7443d87ae80db))))) (q (q (q (q (w 0x24c178820c8123 0xe741cd81fd01ba 0x186c1db8ab70442 0x13ec01988890d4e) (w 0x15c435288790b26 0x22c02f409387e2 0x18cc173408b848a 0xb5c0fe84fb0516)) (q (w 0xfc41db856d1342 0x1eaa04bc7990f3a 0x24a050c7d50256 0xfc437780910dce) (w 0x15d435288790142 0x2043d24091812e 0x15ac01385310122 0x20600780110086))) (q (q (w 0x1e4c0bc80210ae9 0x35a010c6e30f3a 0x4ac1034091902e 0x79c0ec889504be) (w 0xed401080a10122 0x10c008808110a2 0x862b5800f004e 0xd413c81510269)) (q (w 0xe7417880cd0196 0xb741de816b0736 0x175427e84fb0caa 0x46c3d982430bae) (w 0x9c00883b707e2 0x1e343d086ff0ad6 0x49a008c0210fb2 0x75c155867b143e)))) (q (q (q (w 0x50453181f30d8e 0xedc1f88243128e 0x1fc43ec878d04aa 0x74a013c0210022) (w 0x206427846706aa 0x7fc081829105bd 0x15ac0f980810286 0x514087409184aa)) (q (w 0x1b1c4278a130266 0xc8c1ad835f0d92 0x1ecc1328217140a 0x1c401380910236) (w 0x1bfc3fc80110fe2 0x8d43ec878d0f42 0x460108a190fd6 0x44045820f02b5))) (q (q (w 0x46010856b1432 0xa430d825f0e19 0xedc11b80c3073a 0x10c02f87f907e2) (w 0x18ec41e856b04aa 0x1fe43ec83b7001a 0x10c2b5825500be 0xa840f980210022)) (q (w 0x7dc3bd40278022 0x9c3d987f90f42 0x10c2b5825500be 0x8410780210022) (w 0x440e4800e8023 0x860e48010801f 0xd41e180a50705 0xa940ba81730272))))))) (q (q (q (q (q (q (w 0x1014201863b0cfa 0x23bc2eb883500a6 0x5c43d9811b0486 0x1fac50c82350dfe) (w 0x1b43fc807101f2 0x3c010801104ce 0xfc348809a801f 0xaf4168401181b2)) (q (w 0x17404d8129039a 0x267403b806503be 0x141c229848706e6 0x21e404682108043) (w 0x9e2b886a511ae 0x36a014c227027d 0x96201ac0d50c7a 0x199c15386e50376))) (q (q (w 0x14e1e981928087 0x11202fc50700dd 0x21e44de870315be 0x11600787db0ff6) (w 0x6dc0cb86331521 0x180405a889f004e 0x1a9c448857d0d5a 0x15bc35288791446)) (q (w 0x1244f7802680cb 0x1a9c43e86a5113e 0x1b62b886ad0c02 0x1be1328a7b0535) (w 0x227c046803302a5 0x235c43c83ff01fa 0x12cc02f802e80ef 0x13241e2890880bf)))) (q (q (q (w 0x79417b82948117 0x6440e789b90c62 0x2460f7808d04b2 0x133c2be819b08cd) (w 0x25e00787b48127 0x1fea050c00f0f1d 0x3c3ed40a3801e 0x2a600787e4814b)) (q (w 0x1df2060c00f0fe5 0x3c3fb40cb801e 0x35600787a2819b 0x1c0a06bc00f0fd9) (w 0x3c27040d9801e 0x3e60078afe81b7 0x2c0207ec00f15d9 0x3c0644103801e))) (q (q (w 0x43e00783748193 0x23a08ec00f1201 0x3c48e408f801e 0x44e00781128243) (w 0xa2207dc00f01f5 0x3c0ae4127801e 0x4be00781a68253 0x4ea096c00f0259)) (q (w 0x3c08b4135801e 0x4e600784e2822f 0x552077c00f01dd 0x3c03a413b801e) (w 0x268c00e82a6801f 0x7e40d7401d8dca 0xd403e81990346 0x1f612687aa80eb))))) (q (q (q (q (w 0x220a0c4091401 0x61a0a1c1e9045e 0x52e37881cf079e 0x9a0a8c9bf08bd) (w 0xeec14c415586ce 0x144076802482b7 0x24c034815480a3 0x21f4448883f10f2)) (q (w 0x1a9c35686a5115a 0x1b9c3db84410ade 0x11fc01340ed8f5a 0x1ab441f80ed00d2) (w 0x24c46786a510f2 0x1a9c45684411122 0x206c06f40278ade 0x110c17440ed8aea))) (q (q (w 0x15c43ff80990d4a 0x1e6c05a81e704ca 0x9e01386f30f5a 0x1f9c3db81470f49) (w 0xb4c0484027804e 0x23414081610086 0x110441f823103de 0x249443c88d7035a)) (q (w 0x1a9c35686a5115a 0x28c04b80d90ae6 0x9e01380a90882 0x202c10d80bf0f39) (w 0x24c14e40438b2a 0x24e11e85728123 0x2fe001802f027a 0x4ac06a4155804e)))) (q (q (q (w 0x9c04b800301ae 0x51c3cf415582aa 0x20c0aa87e10f62 0x432013c027027a) (w 0x1a94492881911ae 0x2c40f385730d4e 0x25c06580a901aa 0x6d43db4027804e)) (q (w 0x1dcc471876a8107 0x8743cc410d8efe 0x2da0aac0ed028f 0x5543ee87a5025e) (w 0x1e9205bc5710d4e 0x2dc086412f828e 0x1a9443c88d70106 0x2a3a041c0bf0ae2))) (q (q (w 0x8455180b78966 0xca404a40bf8a0e 0x77c0f0805d0012 0x15c177899d01b6) (w 0xf0401f4009890e 0xb1c1da803d0012 0x15c43538891017e 0x20c202bc0270106)) (q (w 0x1e6202ec3fd04c6 0x297c0a080ed0296 0x1a9c448810d0996 0x177c00c86a510f2) (w 0x3c40da856f0d5e 0x68426189090afa 0x235c3538891022e 0x192041c56f0d4a)))))) (q (q (q (q (q (w 0x25dc3c9825b06ce 0x21f416687b70f62 0x15c2b886a71122 0x20e02b8082812b) (w 0x6a43bc80ed0f3d 0x49205fc8790282 0x1240f3818702a2 0x104265827b04ba)) (q (w 0x1fd43bf87a50986 0x20c20e8095017e 0x1a9c448887d059a 0x1a9440c86ad0c02) (w 0x15c435785df0032 0x2ac1a2404980ae 0x2c0c07d811d055e 0x7bc0724083858e))) (q (q (w 0x1fa407f892b035a 0x1b6036878a812b 0x251c52a821500b5 0x1a9c33d806d09d2) (w 0x3c42b886a510f2 0x79c02e405b8472 0x1e640e08773030e 0x130c48489ab078e)) (q (w 0x71400c84cb0116 0x2064353889100fa 0x1abc2ef86a511ae 0x12409e82010ade) (w 0x24a00cc02700ae 0x79c0374049805e 0x9a451d815280af 0xcc3ca87810ed6)))) (q (q (q (w 0x11b40d98597115e 0x21e43568627004e 0x15cc35288d70316 0x404242405d8032) (w 0x114c25484ab14ce 0x1b600c80270a0e 0x11b409780570369 0x235c40c8879004e)) (q (w 0x1741f682b30d4a 0x641cb85730a62 0x2544084813e80bb 0x8e44a589190072) (w 0x1f0c3c8877f0f4a 0x15ec1da805d0f6e 0x206444888ad0afa 0x1abc2ef86a511ae))) (q (q (w 0x15cc353887d111e 0x12cc31e80e10032 0x17609e848f00da 0x3dc1b38261027d) (w 0x1e4c0de8783016a 0x1edc3d887a712ee 0x235c40c8891115a 0x1a9c43e888f0d4a)) (q (w 0x1e7a036c0190ade 0x79c04c406f80ae 0x5040d4806e80fb 0xa2037c81910f2) (w 0x130c23f846503ce 0xb843d284cb01ee 0x223c036806f0fea 0x22b4247802708da))))) (q (q (q (q (w 0x2064353889110fa 0xa62b786a511ae 0x17609e805d0032 0x1a9443e80770139) (w 0x6423685730d4e 0xdc298805d091e 0x130c47a4037804e 0x6401b802880db)) (q (w 0xa405b804e8053 0x15bc3538891091a 0x9c2298019006e 0xf5c048402980ba) (w 0x3c43d78443006f 0xbc47a82c70afa 0x17602b879c809f 0x10e0b6828b0085))) (q (q (w 0x10a045c2e10e29 0x1740a08017113e 0x21e4013853108da 0x8ec47a86a51032) (w 0x13c017857d0472 0x1a9c456808b1122 0x5e00c80290ade 0x25402d8a5d00dd)) (q (w 0x2424078802708da 0x13c11c802f11ea 0x20c20e8031115a 0x1a9443c867b056a) (w 0x642b786a71122 0x24241e080170052 0x12200bc029005e 0x5e00b813d0052)))) (q (q (q (w 0x66352804501a9 0x11b406a812b00ad 0x206443c85310146 0x25c01385710d4a) (w 0x1f406a4029802e 0x304051809701b2 0x292014c0170052 0x4f406980cb000e)) (q (w 0x79c492812701aa 0x25c013802901aa 0x15bc35288d70d4e 0x7741684017802e) (w 0xfd410e800e804f 0x1a82014c117011e 0x1d2018c51b0346 0x97c03988e907da))) (q (q (w 0xd4406818d013e 0x242021c017047e 0x142022c3d701e2 0x1bea024c87d1122) (w 0x134c14b404f80da 0x6240c6845b0bba 0x5f41674057806a 0x1603980050286)) (q (w 0x5c10988f5006d 0xabc221857b01e2 0x1a9c45688910af6 0xd402b8004806f) (w 0x122002c09b03e6 0x1a9c0ce801f062e 0x84c2b6889307d2 0xf042bd83c1002e)))))))) (q (q (q (q (q (q (q (w 0x7e2b686a71122 0x22444678045058d 0x15b435c86a7115a 0x257401780170426) (w 0x224c16d827e808b 0x233c00b82130af6 0x224443e8367115a 0x4f2024c56d0d4e)) (q (w 0x564030405b803e 0x1e443f3877f1032 0x15bc47486a5025e 0x20341f6802704be) (w 0xd411f807f00ea 0x7c00b805700e6 0x16542728854804f 0x7c40c6825f040a))) (q (q (w 0x1241da814300e6 0x1fc11f86a510f2 0x9c2b68029002e 0x10414e857c8053) (w 0x1e443f385a91472 0x233c00b82130052 0x21f44488367115a 0x7c013856d0d4e)) (q (w 0x52013c05b008a 0xd4021880d015e 0x21f400b801f072a 0xf4013856d0d4e) (w 0xa400f80048053 0x5c22985070c26 0xdc2b64029804e 0xde014802f0d72)))) (q (q (q (w 0xa740cd80090c15 0x84c01b803f07a6 0xed445688f5002e 0x1a9c44882c701e2) (w 0x9c01786b90ada 0xa600f8029007a 0x1cac47481b110d1 0x4e41f684810412)) (q (w 0x7cc03f8219010e 0x4a201bc453002e 0x21c0a183ed0562 0x12cc2bd83b50796) (w 0xfe00b807f0432 0x12843f480650f39 0xbc456804f142a 0xb1c1e983cb01e2))) (q (q (w 0x1a9c4488b030336 0xb6400a402f8ada 0x6240c681f1040a 0xfc020c23f00e6) (w 0x1a9446b86a71122 0x7c00b80270ada 0x128401787ee803f 0x84c1e9829d0336)) (q (w 0x3c4456804f002e 0x7c44882c71606 0x7e014856d0d4e 0x42009c01300b1) (w 0x16c00f401184e6 0x1a9446b814c803f 0x352013c0d50ade 0x640644029829a))))) (q (q (q (q (w 0x9040024019803e 0x9c017c1f3006a 0x8fc05180cb0032 0xb0a013c017003e) (w 0x21e445d8069020a 0x1ab4352833d107e 0x15b443b81110d4e 0x3040078135025a)) (q (w 0x110405180170426 0x72007c01f0152 0x8c4cd86e5020a 0x1ab4352883f10f2) (w 0x5c10980c90d4e 0x43c00f84410146 0x3c01380d70146 0xda007c01f0152))) (q (q (w 0x3402082190226 0x8fc05181f3014a 0x15b43528017001e 0x52006c01f004e) (w 0x50c025809b0062 0x1fc0f980410432 0x34014801d88a6 0x32c2b686a511ae)) (q (w 0x3c00b801f0146 0x3ac05380ba801b 0x36406e813700ce 0x12ec172887d0196) (w 0x1abc45681330bbe 0x35405085730d4e 0x107400f812701ae 0x7c0a680ca801f)))) (q (q (q (w 0x15d435288d701aa 0x340518019001e 0x91c017400d803e 0x1540524005800a) (w 0x235c06a813d000e 0x5c00685730d4a 0x3ba003c01f0196 0x186c09e80a507de)) (q (w 0x9d406b807f01ea 0x3a400b888d0186 0x8fc13a822d02de 0x2a433d801703e6) (w 0x1a9c00380c1001a 0x3ba007c01f0ada 0x80406280c307da 0x3c00b861b111a))) (q (q (w 0x3e006856d0d4e 0xd8c0e183b7023d 0x14e429e84eb09da 0x18dc0ca85c10076) (w 0x7ac0bb81d104f2 0x35409882a505aa 0x48407e8a5d1256 0xb1400780d701f2)) (q (w 0x30406c80170426 0x19ec45686a5000e 0x19842ef86ad0c02 0x1a9c43e8a070d5e) (w 0x4f400f80cb0ada 0x360668007801a 0x3e003820f0215 0x22423f8a3502d9)))))) (q (q (q (q (q (w 0x59c1164017801a 0x1b9435f825f0cfe 0x1fac11a8a2b058e 0x1c00681f30fc6) (w 0xd4469880c8033 0xf2c08c823f0032 0x1fe43f187d9001e 0x3e0448007001a)) (q (w 0x9943c68159037d 0x11043fc87b30f42 0x166200cc0070fc6 0x1e4318825f0356) (w 0x514152816f0002 0x12842948495092e 0x22b433d81330d96 0x1e344fa8671107e))) (q (q (w 0x1fac11a8a2b0f42 0x1fe40078019000a 0x3404487e30882 0x18fc0ad4001800e) (w 0x3e00680891406 0x66324861b0739 0x1e843bd801b12a1 0x1c00683ff0782)) (q (w 0x600387f90002 0x51446880c70275 0x175c40086550292 0x1f641dd82350236) (w 0x7e0068007027a 0x1dec061801912a1 0x1e3400f888d0f42 0x4f43ec820f0776)))) (q (q (q (w 0x400187eb0892 0x6600680070fc6 0x1ecc08d89b10e7d 0x56402a80070f42) (w 0x1e843bd878d0162 0xc3f584490032 0x600387e30002 0x1ecc08d818511c5)) (q (w 0x1c00683cb0f42 0x2544325814e8033 0x1e843fc877b041e 0x2243ec83cb027a) (w 0x9b200fc007001a 0x2400887b30236 0x8450c803d02f6 0x4f43fc8001090e))) (q (q (w 0x1c3bd801f0f42 0x18cc4a5807a8023 0x181c147887d0c4e 0x99406f8a890c06) (w 0x2b429887b30236 0x22400687a10072 0xb2403d4021800e 0x19b446b86290572)) (q (w 0x41c03583d30cca 0x17c3f58a1901e6 0xadc3c68021000a 0x1dec05880110f7e) (w 0x14c43d0801f083a 0x22409e87f90002 0x142002c007001a 0x6403b82130d6e))))) (q (q (q (q (w 0x1f641f881150c7e 0xf04000846d0a62 0x133c25c87a1000a 0x8d400187f9099a) (w 0x46003800d0112 0xf041ff81d50701 0xc3fc87a1000a 0x12cc0088aa3056e)) (q (w 0x3400082350a0e 0x11a008c0070112 0x9ac4a8865d0d8e 0x3c00d8abd010a) (w 0xf0429887f90306 0x1f6400887a1000a 0x3e003800d041e 0xa7c50c811b0509))) (q (q (w 0x14000800f0006 0xe00680070022 0x30c24180151019 0x186c009839d02c6) (w 0x25440ab86490f66 0x141c4ce81df0ef6 0xffc00187a10782 0x1c0008487000a)) (q (w 0x1794067400f801a 0xb41ce800901c6 0x186c099803d004a 0x24c4324804d10fa) (w 0x28643bd89510162 0x1e841e08001001e 0x3400283ff0006 0x1dea004c0070112)))) (q (q (q (w 0xe0431d88d712a2 0xf041ff8009056e 0x3400387a1000a 0x1406887f8800b) (w 0x600380010006 0xe00080070fe1 0x1600080070205 0xc00680b90015)) (q (w 0x1e8409e87d90ef6 0x140158009800e 0x1e433d81668017 0x222c08d867104ea) (w 0x1e8427384490cea 0x143c68003000e 0x1f8c00587eb04ae 0x1600680070002))) (q (q (w 0x2e00184c30019 0x1af4364899502bd 0x3e001800d0112 0x6b422282bf0415) (w 0x3c35b86050bae 0x2f44ca828d02be 0xc13284c30f1a 0x3e0068089000e)) (q (w 0x5c0e880b30415 0x2244222844701ee 0x1b2436386050bae 0x1e8408d8265001e) (w 0x22400187b30ff2 0x48a007c007001a 0x6dc0b280e70bd2 0x164c1c18a170846))))))) (q (q (q (w 0x21e4330808d0066 0x1b04107863f0c96 0xf2c49e86bd0d6e 0x1fe4261801d0fb2) (w 0x1c001800d001e 0x18c3fc400f800a 0x2240068007001e 0x34c004800f8006)) (q (w 0x1faa007c005001e 0x76a008c00f000e 0x28643d087f900e2 0xc00380110002) (w 0xa72009c00f001a 0x2244888b0307aa 0x440078001001a 0x19fc43c81d28003))) (q (w 0x52400086bf0d6e 0x1fe43c680530102 0xc00987b31432 0x1c006800b0022) (w 0x8040044001801e 0x1000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h90 h92 h96 h107 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1375 92)
  have u91 := (R u96 (R u92 (R u90 Z1402 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1412 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1413 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1414 90) 92) 96)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2474132 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1333,(R u43 Z2395 43),Z3572⟩,⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1616 96),(R Z2644 u123 123),Z3818⟩,⟨(R u70 Z679 70),Z1895,Z2824,(R Z3934 u124 124)⟩,⟨Z1039,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R Z3183 u58 58) u61 61),(R (R Z4033 u84 84) u91 91)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1451 u61 61),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z421,Z1687,Z2732,Z3841⟩,⟨Z752,(R u70 Z1941 70),Z2847,Z3967⟩,⟨(R u70 Z1089 70),Z2304,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4074 u91 91) u124 124)⟩⟩,⟨⟨(R u6 Z255 6),(R u96 Z1509 96),(R u57 (R u50 Z2490 50) 57),Z3712⟩,⟨(R (R Z553 u28 28) u44 44),(R u43 Z1760 43),Z2762,Z3878⟩,⟨Z840,(R u7 Z1978 7),Z2889,(R Z3985 u91 91)⟩,⟨Z1132,(R u42 Z2335 42),Z3351,Z4111⟩⟩,⟨⟨(R u7 Z286 7),Z1545,(R u50 Z2551 50),Z3762⟩,⟨Z633,Z1847,(R Z2804 u114 114),(R Z3906 u84 84)⟩,⟨Z937,Z2028,(R u121 Z2934 121),(R Z4010 u124 124)⟩,⟨(R u96 Z1204 96),Z2365,Z3439,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1344 u28 28) u59 59),(R u43 Z2401 43),Z3578⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 (R u92 Z1630 92) 96),(R (R (R Z2695 u84 84) u114 114) u124 124),Z3824⟩,⟨(R u7 Z695 7),(R u6 Z1912 6),Z2834,Z3938⟩,⟨Z1048,(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z3207 u125 125) u128 128),(R Z4042 u84 84)⟩⟩,⟨⟨Z88,Z1457,(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨(R Z442 u26 26),(R u50 (R u42 Z1707 42) 50),(R Z2747 u125 125),Z3860⟩,⟨(R u96 Z781 96),(R u70 Z1950 70),Z2854,Z3971⟩,⟨(R u70 Z1102 70),Z2320,Z3317,Z4081⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1513 90),(R u57 Z2499 57),Z3718⟩,⟨Z592,Z1778,Z2767,Z3883⟩,⟨(R u50 Z858 50),(R u71 Z1994 71),Z2897,Z3991⟩,⟨(R u71 Z1150 71),(R u42 Z2340 42),Z3376,Z4135⟩⟩,⟨⟨(R u71 Z301 71),Z1550,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3778⟩,⟨(R u6 Z647 6),Z1851,Z2808,Z3912⟩,⟨(R (R Z973 u28 28) u52 52),Z2038,(R (R (R u121 Z2945 121) u123 123) u125 125),Z4014⟩,⟨(R u57 Z1231 57),(R Z2380 u106 106),Z3469,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1348 u59 59),Z2416,Z3598⟩,⟨(R u1 Z370 1),(R u1 Z1653 1),Z2704,Z3828⟩,⟨(R u7 Z706 7),(R u6 Z1920 6),Z2838,(R Z3944 u76 76)⟩,⟨(R u6 Z1060 6),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3231,(R Z4047 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1478 u125 125),Z2470,Z3670⟩,⟨(R u43 Z484 43),(R (R Z1743 u106 106) u114 114),(R Z2752 u125 125),Z3864⟩,⟨(R u1 Z800 1),(R u7 Z1965 7),Z2859,Z3975⟩,⟨(R u7 Z1113 7),(R Z2327 u125 125),Z3321,Z4086⟩⟩,⟨⟨(R u70 Z274 70),(R u96 (R u90 Z1518 90) 96),(R u57 Z2506 57),Z3733⟩,⟨Z609,(R (R Z1823 u44 44) u52 52),Z2781,Z3897⟩,⟨Z900,(R u71 Z2002 71),Z2908,Z4000⟩,⟨(R u71 Z1156 71),Z2345,Z3384,Z4139⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1562 96),Z2613,Z3786⟩,⟨(R u6 Z653 6),Z1869,Z2813,Z3924⟩,⟨Z1013,Z2051,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4023 u76 76)⟩,⟨(R Z1237 u26 26),Z2385,Z3489,(R Z4162 u124 124)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1434,(R Z2430 u107 107),Z3613⟩,⟨(R Z391 u41 41),(R u65 Z1673 65),(R Z2724 u61 61),Z3835⟩,⟨(R u71 Z727 71),(R u6 Z1925 6),Z2843,Z3952⟩,⟨(R u6 Z1073 6),Z2276,(R (R Z3237 u59 59) u61 61),(R Z4069 u91 91)⟩⟩,⟨⟨Z161,Z1490,(R Z2485 u128 128),Z3696⟩,⟨Z532,(R u43 Z1748 43),(R u50 Z2758 50),Z3874⟩,⟨(R u65 Z828 65),(R u7 Z1973 7),(R (R Z2881 u52 52) u64 64),(R Z3979 u76 76)⟩,⟨(R u7 Z1124 7),Z2331,Z3333,Z4104⟩⟩,⟨⟨(R u70 Z278 70),(R u96 Z1523 96),(R u121 Z2531 121),Z3749⟩,⟨Z622,Z1831,Z2788,Z3902⟩,⟨Z907,Z2016,(R u57 Z2927 57),Z4006⟩,⟨(R Z1184 u32 32),Z2357,Z3390,(R Z4144 u124 124)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1570 96),(R (R Z2619 u52 52) u59 59),Z3801⟩,⟨(R u70 Z668 70),Z1880,Z2819,Z3930⟩,⟨(R Z1027 u5 5),(R u121 Z2107 121),Z3178,(R Z4028 u76 76)⟩,⟨(R u121 Z1260 121),Z2390,Z3543,(R Z4166 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1334,Z2396,Z3574⟩,⟨(R u7 (R u6 Z318 6) 7),(R u96 (R u92 Z1618 92) 96),(R Z2645 u123 123),Z3820⟩,⟨Z686,(R Z1900 u69 69),Z2829,Z3935⟩,⟨Z1041,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3204,(R Z4034 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1452 u61 61),(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨(R u42 Z425 42),Z1693,Z2733,Z3854⟩,⟨(R Z760 u32 32),(R u70 Z1944 70),Z2849,Z3968⟩,⟨(R u70 Z1091 70),Z2306,(R (R Z3261 u125 125) u128 128),(R Z4075 u91 91)⟩⟩,⟨⟨(R u6 Z256 6),(R u96 Z1510 96),(R u57 (R u50 Z2493 50) 57),Z3713⟩,⟨Z580,(R u43 Z1763 43),(R u50 Z2764 50),Z3880⟩,⟨Z845,(R u71 Z1988 71),Z2891,(R Z3986 u91 91)⟩,⟨(R u71 Z1139 71),(R u42 Z2336 42),Z3372,Z4112⟩⟩,⟨⟨(R u7 Z287 7),Z1546,(R u50 Z2560 50),Z3763⟩,⟨(R u6 Z638 6),Z1848,(R Z2805 u114 114),(R Z3909 u91 91)⟩,⟨(R (R Z945 u84 84) u91 91),Z2033,(R u121 Z2942 121),Z4011⟩,⟨(R Z1212 u84 84),Z2369,Z3441,(R Z4155 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1345 u28 28) u59 59),Z2410,Z3579⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u96 Z1637 96) u128 128),(R (R (R Z2697 u84 84) u114 114) u124 124),Z3825⟩,⟨(R u7 Z700 7),(R u6 Z1914 6),Z2835,Z3940⟩,⟨(R Z1051 u69 69),(R u43 Z2188 43),(R (R Z3208 u125 125) u128 128),(R Z4043 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1468,Z2463,Z3661⟩,⟨(R (R Z469 u76 76) u106 106),(R u50 (R u42 Z1710 42) 50),(R Z2748 u125 125),Z3861⟩,⟨(R Z787 u76 76),(R u70 Z1951 70),Z2855,Z3972⟩,⟨(R u70 Z1103 70),(R Z2323 u125 125),Z3318,Z4082⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1514 90),(R u57 Z2502 57),Z3719⟩,⟨Z596,(R Z1794 u107 107),Z2768,Z3884⟩,⟨(R Z866 u26 26),(R u71 Z1997 71),Z2898,Z3992⟩,⟨(R u71 Z1152 71),(R u42 Z2341 42),Z3378,Z4136⟩⟩,⟨⟨(R u71 Z302 71),Z1552,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3780⟩,⟨(R u6 Z648 6),Z1852,Z2809,Z3916⟩,⟨(R (R Z976 u28 28) u52 52),Z2043,(R u121 (R u90 Z2979 90) 121),(R (R Z4017 u76 76) u91 91)⟩,⟨(R u57 Z1232 57),(R Z2381 u106 106),Z3470,(R Z4159 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,Z2418,Z3602⟩,⟨(R u1 Z373 1),(R u1 Z1656 1),Z2712,Z3829⟩,⟨(R u71 Z714 71),(R u6 Z1921 6),Z2839,(R Z3945 u84 84)⟩,⟨(R u6 Z1067 6),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4063 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1479 u125 125),(R Z2482 u128 128),Z3689⟩,⟨(R u43 Z490 43),(R (R Z1744 u106 106) u114 114),Z2753,Z3866⟩,⟨(R u1 Z804 1),(R u7 Z1967 7),Z2862,Z3976⟩,⟨(R u7 Z1116 7),(R Z2328 u125 125),Z3327,(R Z4087 u124 124)⟩⟩,⟨⟨(R u70 Z275 70),(R u96 (R u90 Z1519 90) 96),(R u121 Z2525 121),Z3735⟩,⟨Z610,(R (R Z1824 u44 44) u52 52),Z2782,Z3898⟩,⟨Z902,(R u71 Z2004 71),(R Z2909 u128 128),Z4003⟩,⟨Z1163,(R u42 Z2346 42),Z3385,Z4141⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1563 96),(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨(R u70 Z661 70),(R Z1874 u5 5),Z2814,Z3927⟩,⟨Z1019,Z2054,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4024 u76 76)⟩,⟨(R u121 (R u90 Z1249 90) 121),(R u43 Z2387 43),Z3512,Z4163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1439,(R Z2433 u107 107),Z3620⟩,⟨(R u65 Z399 65),(R u65 Z1676 65),(R Z2725 u61 61),Z3837⟩,⟨(R u71 Z732 71),(R u70 Z1935 70),Z2844,Z3956⟩,⟨(R u6 Z1074 6),(R (R Z2297 u41 41) u61 61),Z3257,(R Z4071 u91 91)⟩⟩,⟨⟨Z163,Z1491,(R Z2486 u128 128),Z3707⟩,⟨(R (R Z550 u28 28) u44 44),(R u43 Z1751 43),(R u50 Z2759 50),Z3875⟩,⟨(R u65 Z830 65),(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64),(R Z3980 u76 76)⟩,⟨(R u7 Z1127 7),Z2332,Z3335,Z4105⟩⟩,⟨⟨(R u70 Z279 70),(R u90 Z1525 90),(R u121 Z2532 121),Z3756⟩,⟨Z625,Z1837,Z2793,(R Z3903 u76 76)⟩,⟨Z911,Z2019,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4007⟩,⟨(R Z1187 u32 32),Z2358,Z3410,Z4145⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1575,Z2627,Z3803⟩,⟨(R u70 Z673 70),Z1883,Z2820,Z3931⟩,⟨Z1032,(R u121 Z2109 121),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4029 u76 76) u124 124)⟩,⟨(R u121 Z1261 121),Z2392,Z3545,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1336,Z2398,Z3575⟩,⟨(R u7 (R u6 Z319 6) 7),(R u96 (R u92 Z1619 92) 96),(R Z2646 u123 123),Z3821⟩,⟨(R u7 Z691 7),(R Z1901 u69 69),Z2830,Z3936⟩,⟨Z1043,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R (R Z3205 u125 125) u128 128),(R Z4039 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1454 u61 61),(R Z2459 u64 64),Z3651⟩,⟨(R u42 Z428 42),(R u50 (R u42 Z1701 42) 50),Z2736,Z3858⟩,⟨(R Z763 u32 32),(R u70 Z1946 70),Z2850,Z3969⟩,⟨(R u70 Z1093 70),Z2311,(R (R Z3262 u123 123) u128 128),(R Z4076 u91 91)⟩⟩,⟨⟨(R u6 Z257 6),(R u96 Z1511 96),(R u57 (R u50 Z2496 50) 57),Z3715⟩,⟨Z586,Z1769,(R u50 Z2765 50),Z3881⟩,⟨(R u50 Z849 50),(R u71 Z1991 71),Z2892,Z3987⟩,⟨(R u71 Z1144 71),Z2337,Z3373,Z4132⟩⟩,⟨⟨(R u7 Z295 7),Z1547,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3775⟩,⟨(R u6 Z641 6),Z1849,Z2806,(R Z3910 u91 91)⟩,⟨(R (R Z949 u84 84) u91 91),Z2034,(R u121 Z2943 121),Z4012⟩,⟨Z1216,Z2371,Z3445,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1346 u28 28) u59 59),Z2411,Z3591⟩,⟨(R u71 (R u70 Z345 70) 71),(R u1 Z1644 1),(R (R (R Z2699 u84 84) u114 114) u124 124),Z3826⟩,⟨(R u7 Z703 7),(R u6 Z1915 6),Z2836,Z3941⟩,⟨(R Z1053 u69 69),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R Z3209 u125 125),(R (R Z4045 u84 84) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1476 u125 125),Z2465,Z3663⟩,⟨(R u43 Z478 43),Z1720,(R Z2750 u125 125),Z3862⟩,⟨(R u1 Z795 1),Z1952,Z2856,(R Z3973 u124 124)⟩,⟨Z1105,(R Z2325 u125 125),Z3319,Z4084⟩⟩,⟨⟨(R u70 Z272 70),Z1516,(R u57 Z2503 57),Z3721⟩,⟨Z599,Z1799,(R u50 Z2770 50),Z3885⟩,⟨(R (R Z894 u84 84) u114 114),(R u71 Z1999 71),(R Z2906 u128 128),Z3998⟩,⟨(R u71 Z1153 71),(R u42 Z2342 42),Z3380,(R Z4137 u124 124)⟩⟩,⟨⟨(R u71 Z303 71),Z1553,Z2594,Z3782⟩,⟨(R u6 Z650 6),Z1860,Z2810,Z3921⟩,⟨(R (R Z977 u28 28) u52 52),Z2045,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4018 u76 76)⟩,⟨(R u57 Z1234 57),Z2382,Z3472,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1430,Z2422,Z3610⟩,⟨(R u1 Z376 1),(R Z1661 u41 41),(R Z2721 u61 61),Z3830⟩,⟨(R u71 Z721 71),(R u6 Z1923 6),Z2840,(R Z3946 u84 84)⟩,⟨(R u6 Z1069 6),(R (R (R (R Z2272 u76 76) u106 106) u107 107) u124 124),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4065 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1480 u125 125),Z2483,Z3690⟩,⟨(R u43 Z493 43),(R (R Z1745 u106 106) u114 114),(R u50 Z2754 50),Z3868⟩,⟨Z814,(R u7 Z1968 7),Z2863,Z3977⟩,⟨(R u7 Z1118 7),Z2329,Z3328,Z4088⟩⟩,⟨⟨(R u70 Z276 70),(R u96 (R u90 Z1520 90) 96),(R u121 Z2528 121),Z3737⟩,⟨Z616,(R (R Z1825 u44 44) u52 52),Z2783,Z3900⟩,⟨Z903,Z2005,(R Z2910 u128 128),Z4004⟩,⟨Z1170,(R u42 Z2348 42),Z3386,Z4142⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1564 96),(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R u70 Z664 70),(R Z1875 u5 5),Z2815,Z3928⟩,⟨Z1022,Z2059,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4026 u76 76)⟩,⟨(R u121 (R u90 Z1251 90) 121),(R u43 Z2388 43),Z3517,Z4164⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1440,Z2435,Z3627⟩,⟨(R u65 Z403 65),(R u65 Z1679 65),(R Z2726 u61 61),Z3839⟩,⟨Z739,(R u70 Z1938 70),Z2845,Z3962⟩,⟨(R u6 Z1077 6),(R (R Z2299 u41 41) u61 61),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4072 u91 91)⟩⟩,⟨⟨Z164,(R (R Z1502 u26 26) u32 32),(R Z2487 u128 128),Z3708⟩,⟨(R (R Z551 u28 28) u44 44),Z1752,(R u50 Z2760 50),Z3876⟩,⟨(R u65 Z832 65),(R u7 Z1976 7),(R (R Z2885 u52 52) u64 64),(R Z3981 u84 84)⟩,⟨(R u7 Z1129 7),Z2333,Z3337,Z4108⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u90 Z1526 90),(R Z2537 u114 114),Z3759⟩,⟨(R Z627 u69 69),Z1839,Z2794,(R Z3904 u76 76)⟩,⟨Z913,Z2022,(R u121 Z2932 121),Z4008⟩,⟨Z1193,Z2359,Z3413,Z4146⟩⟩,⟨⟨Z315,Z1576,(R Z2641 u123 123),Z3805⟩,⟨(R u70 Z674 70),Z1886,Z2821,Z3932⟩,⟨Z1034,(R (R Z2112 u106 106) u107 107),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4030 u76 76)⟩,⟨(R u92 (R u90 Z1296 90) 92),(R u43 Z2393 43),Z3546,(R u92 (R u90 Z1296 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1339,(R u43 Z2399 43),Z3577⟩,⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1621 96),Z2679,Z3823⟩,⟨(R u7 Z694 7),Z1905,Z2833,Z3937⟩,⟨Z1045,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R Z3206 u125 125) u128 128),(R Z4040 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1456,(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R u42 Z434 42),(R u50 Z1705 50),Z2738,Z3859⟩,⟨(R u96 Z775 96),(R u70 Z1949 70),Z2853,Z3970⟩,⟨(R u70 Z1099 70),Z2315,(R (R Z3263 u123 123) u125 125),Z4078⟩⟩,⟨⟨(R u6 Z262 6),(R u90 Z1512 90),(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨Z590,Z1775,(R u50 Z2766 50),Z3882⟩,⟨(R u50 Z852 50),(R u71 Z1993 71),Z2895,Z3988⟩,⟨(R u71 Z1148 71),Z2339,Z3375,Z4134⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1549,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3776⟩,⟨(R u6 Z644 6),Z1850,Z2807,Z3911⟩,⟨Z952,Z2035,(R u121 Z2944 121),Z4013⟩,⟨(R u57 Z1229 57),(R Z2377 u106 106),Z3446,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1347 u28 28) u59 59),Z2412,Z3593⟩,⟨Z368,(R u1 Z1647 1),Z2700,Z3827⟩,⟨(R u7 Z704 7),(R u6 Z1918 6),Z2837,Z3942⟩,⟨Z1057,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3211,(R Z4046 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1477 u125 125),Z2468,Z3665⟩,⟨Z480,(R Z1742 u114 114),(R Z2751 u125 125),Z3863⟩,⟨(R u1 Z798 1),Z1958,Z2858,(R Z3974 u124 124)⟩,⟨Z1110,(R Z2326 u125 125),Z3320,Z4085⟩⟩,⟨⟨(R u70 Z273 70),Z1517,(R u57 Z2505 57),Z3722⟩,⟨(R Z601 u5 5),(R (R Z1820 u44 44) u52 52),(R u50 Z2771 50),Z3896⟩,⟨Z898,(R u71 Z2000 71),(R Z2907 u128 128),Z3999⟩,⟨(R u71 Z1155 71),Z2343,Z3382,Z4138⟩⟩,⟨⟨(R u71 Z308 71),(R Z1555 u32 32),Z2610,Z3784⟩,⟨(R u6 Z651 6),Z1866,Z2811,Z3922⟩,⟨Z1004,Z2049,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4020 u76 76)⟩,⟨(R u57 Z1235 57),(R u43 Z2383 43),Z3483,Z4161⟩⟩⟩,⟨⟨⟨Z35,Z1433,Z2424,Z3611⟩,⟨(R u1 Z382 1),(R u65 Z1670 65),(R Z2722 u61 61),Z3833⟩,⟨(R u71 Z726 71),(R u6 Z1924 6),Z2841,(R Z3950 u91 91)⟩,⟨(R u6 Z1071 6),(R (R (R (R Z2273 u76 76) u106 106) u107 107) u124 124),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4068 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1481,(R Z2484 u128 128),Z3691⟩,⟨Z528,Z1746,Z2755,Z3873⟩,⟨(R u65 Z824 65),(R u7 Z1971 7),(R (R Z2880 u52 52) u64 64),Z3978⟩,⟨(R u7 Z1120 7),(R u42 Z2330 42),Z3331,Z4089⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1522 96),(R u121 Z2529 121),Z3739⟩,⟨Z618,Z1828,Z2787,Z3901⟩,⟨Z905,Z2011,(R Z2911 u128 128),Z4005⟩,⟨Z1176,Z2353,Z3388,Z4143⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1569 96),(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨(R u70 Z667 70),(R Z1876 u5 5),Z2817,Z3929⟩,⟨(R Z1025 u5 5),Z2061,Z3158,(R Z4027 u76 76)⟩,⟨(R u121 (R u90 Z1252 90) 121),(R u43 Z2389 43),Z3524,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1450 u61 61),Z2437,Z3629⟩,⟨(R u65 Z411 65),(R u65 Z1684 65),Z2729,Z3840⟩,⟨Z746,(R u70 Z1940 70),Z2846,Z3964⟩,⟨(R u70 Z1086 70),(R Z2300 u61 61),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4073 u91 91)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u96 (R u90 Z1508 90) 96),Z2488,Z3710⟩,⟨(R (R Z552 u28 28) u44 44),(R u43 Z1754 43),Z2761,Z3877⟩,⟨(R u65 Z837 65),(R u7 Z1977 7),Z2886,(R Z3982 u84 84)⟩,⟨(R u7 Z1130 7),(R u42 Z2334 42),Z3341,(R Z4110 u124 124)⟩⟩,⟨⟨(R u7 Z285 7),Z1534,(R u50 Z2547 50),Z3760⟩,⟨(R Z628 u69 69),Z1842,(R Z2802 u114 114),(R Z3905 u84 84)⟩,⟨Z916,Z2025,(R u121 Z2933 121),(R Z4009 u124 124)⟩,⟨(R u96 Z1198 96),Z2363,Z3437,Z4153⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1586 u91 91),(R Z2642 u123 123),Z3806⟩,⟨(R u70 Z677 70),Z1892,Z2823,(R Z3933 u124 124)⟩,⟨Z1037,(R u42 Z2135 42),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4031 u76 76)⟩,⟨(R u90 Z1320 90),(R u43 Z2394 43),Z3553,(R u90 Z1320 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
