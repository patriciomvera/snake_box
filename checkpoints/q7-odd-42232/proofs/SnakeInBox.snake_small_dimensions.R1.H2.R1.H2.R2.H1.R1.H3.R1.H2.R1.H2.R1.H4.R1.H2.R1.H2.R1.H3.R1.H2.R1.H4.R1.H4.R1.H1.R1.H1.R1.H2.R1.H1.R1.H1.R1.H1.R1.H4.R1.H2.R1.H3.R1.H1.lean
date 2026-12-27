import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2467024 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (lf 11879686315) (lf 8781650092566125297862) (lf 139104060407996)) (node (lf 401425) (lf 104465954168998) (lf 68725718556749) (lf 3277119)) (node (lf 10537361557) (lf 34638576148511) (lf 128108608413863) (lf 139271)) (node (lf 30239321546787) (lf 15503794375) (lf 69826572574799) (lf 12080840728))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 4228243499) (lf 132506252353741) (lf 3195139)) (node (lf 10182728842672787832836) (lf 12416639129) (lf 69825364451359) (lf 3342673)) (node (lf 6375596055) (lf 17114325151) (lf 1117024664621465768) (lf 688135)) (node (lf 127005338427555) (lf 8560262142083443769480) (lf 132507192058031) (lf 11275026472))) (node (node (node (lf 7379454313395251101828) (lf 138554572243056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 122060287819926) (lf 3244303)) (node (lf 18143619768341) (lf 33539064487963) (lf 123710025212065) (lf 139269)) (node (lf 53328528777241) (lf 855787295642878112) (lf 130857655943338) (lf 17046683655)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 62129856946257) (lf 16644472952))) (node (node (lf 647185) (lf 103915996881045) (lf 50583642390554) (lf 3195173)) (node (lf 10404224882845128286226) (lf 12685107373) (lf 7181459523) (lf 1089620)) (node (lf 3422904355) (lf 46734412161093) (lf 132507057873101) (lf 737297)) (node (lf 129205167055019) (lf 6376005711) (lf 802866) (lf 12482986042)))) (node (node (node (node (lf 1335429) (lf 15704342612) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 53331750395977) (lf 8523726942)) (node (lf 1450129) (lf 104465886920854) (lf 139103322218653) (lf 3211591)) (node (lf 12684894365) (lf 69823216672815) (lf 1071984270166769830) (lf 10200743943)) (node (lf 56628540153895) (lf 44535120453701) (lf 69826438324271) (lf 10201235480))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 11879702699) (lf 8855446076609906966672) (lf 3350935)) (node (lf 98966516703364) (lf 12416622761) (lf 15101321375) (lf 3342687)) (node (lf 10805829783) (lf 140200551866543) (lf 1925227) (lf 15033171975)) (node (lf 8486285992611741450374) (lf 58829979639883) (lf 131407411994831) (lf 136350717116456))) (node (node (node (lf 630813) (lf 139654889193596) (lf 630813) (lf 630813)) (lf 132503030849705) (lf 16711885001) (lf 3195157)) (node (lf 252219172996677640) (lf 279256166205636634) (lf 8302034753247350751392) (lf 10200743941)) (node (lf 10805829785) (lf 104465954111648) (lf 8389501035) (lf 11274616849)) (node (lf 8560118009301034107016) (lf 13758980293) (lf 62129789599792) (lf 109963377180726))) (node (node (lf 1433745) (lf 103366241058964) (lf 68725987057755) (lf 3309863)) (node (lf 12483526811) (lf 139100906021045) (lf 7315431461) (lf 15033475168)) (node (lf 93469629776035) (lf 97926090784102505085681668) (lf 139104396091597) (lf 15435874321)) (node (lf 1053944579064430763) (lf 6375989319) (lf 16711876792) (lf 131953878499386)))) (node (node (node (node (lf 73733) (lf 17046683732) (lf 73733) (lf 73733)) (lf 15906349229) (lf 101553901283135817486237712) (lf 17114710238)) (node (lf 3422724115) (lf 66524279136281) (lf 138553297830044) (lf 3162443)) (node (lf 14832607389) (lf 12819325111) (lf 132506789404841) (lf 1474567)) (node (lf 88859811084653856798556166) (lf 43985364631560) (lf 110621361578709332567638062) (lf 128653061865496))) (node (node (node (lf 1630343) (lf 136354877866086) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 50583239688212) (lf 3178765)) (node (lf 10256524826167014998022) (lf 136901614280873) (lf 17114587295) (lf 3309935)) (node (lf 12819095707) (lf 9371806279240076607646) (lf 61030076801067) (lf 15704342535)) (node (lf 252227970163589156) (lf 129206509478091) (lf 140203773452495) (lf 12483723322))) (node (node (lf 1679505) (lf 16174686377) (lf 123709622395033) (lf 3227927)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 1013430876934635680) (lf 1474565)) (node (lf 15100813469) (lf 6644342851) (lf 8389533805) (lf 12214255633)) (node (lf 10994520702001000833058) (lf 14832771277) (lf 132506789224625) (lf 126456051843126))) (node (node (lf 1695879) (lf 34638307680295) (lf 51133398294557) (lf 3260721)) (node (lf 6241361947) (lf 12685058205) (lf 7248314404) (lf 15704563818)) (node (lf 10773096719422698307588) (lf 1630279) (lf 1135039063399170220) (lf 16107044881)) (node (lf 4094009387) (lf 14966989007) (lf 8389492828) (lf 13422461000)))) (node (node (node (node (lf 1122437) (lf 16107044954) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 132505178595529) (lf 140203706269886)) (node (lf 225194276496244755) (lf 101717107974313) (lf 53332690034719) (lf 3342667)) (node (lf 6375612447) (lf 12819292335) (lf 136905372803273) (lf 12482723847)) (node (lf 100617059377319) (lf 8560262142083443769540) (lf 132507192090831) (lf 12080971816))) (node (node (node (lf 79791760605864921497911300) (lf 136355146301546) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 14967054535) (lf 3293453)) (node (lf 12282175639) (lf 16711622809) (lf 53332622934048) (lf 3219847)) (node (lf 14966841503) (lf 12819243169) (lf 130857723322570) (lf 16643981319)) (node (lf 252227970163572744) (lf 7315497035) (lf 8855513644349823500462) (lf 15033860192))) (node (node (lf 1679533) (lf 3691405331) (lf 52233044189211) (lf 3244315)) (node (lf 1269787) (lf 68723570860061) (lf 811043) (lf 12482723845)) (node (lf 2617548835) (lf 46734143692867) (lf 68727060930605) (lf 13422362641)) (node (lf 102815948431523) (lf 15906611405) (lf 1085498367919390896) (lf 138550679928886))) (node (node (lf 927837191354318982) (lf 279253966913945622) (lf 68725987057749) (lf 3178813)) (node (lf 4093878293) (lf 139100905971885) (lf 60480052543526) (lf 16912449541)) (node (lf 774711505958748292) (lf 12027736546106405347334) (lf 62129856929871) (lf 16912621692)) (node (lf 7315267629) (lf 16040714443) (lf 139104127525053) (lf 128656283091016))))) (node (node (node (node (node (lf 548883) (lf 737364) (lf 548883) (lf 548883)) (lf 11611234469) (lf 1712209) (lf 139104060407996)) (node (lf 663569) (lf 104465954168982) (lf 68725718556701) (lf 3350935)) (node (lf 12684861595) (lf 69823216705591) (lf 130857454854342) (lf 1187847)) (node (lf 56627600613411) (lf 15503843527) (lf 69826572574767) (lf 100065759117336))) (node (node (node (lf 73735) (lf 128657893703776) (lf 73735) (lf 73735)) (lf 4228243495) (lf 132506252353737) (lf 3219847)) (node (lf 10182981046450943836164) (lf 16711622839) (lf 12913153249393756454942) (lf 3277149)) (node (lf 6375858207) (lf 105015911309487) (lf 1080992019110232232) (lf 1106004)) (node (lf 127005875298467) (lf 8560262142083443753096) (lf 140203907735759) (lf 123156577386536))) (node (node (node (lf 237585) (lf 139654083887216) (lf 237585) (lf 237585)) (lf 11215841098488869093392) (lf 15101272265) (lf 3260687)) (node (lf 252219172996694036) (lf 34638576115755) (lf 123710025113761) (lf 1187845)) (node (lf 10625473221738958618640) (lf 104466222612656) (lf 1941613) (lf 17046757502)) (node (lf 8560118009301034123428) (lf 7315497029) (lf 62129789829200) (lf 16912908412))) (node (node (lf 647215) (lf 103366442524836) (lf 51683154018330) (lf 3227941)) (node (lf 10404369013426501156891) (lf 12685107357) (lf 7181459491) (lf 737285)) (node (lf 11208532131) (lf 5167980613) (lf 132507057873069) (lf 1187930)) (node (lf 129205167022243) (lf 7449747535) (lf 2039929) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 16107044948) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 62128917192781) (lf 8523726910)) (node (lf 1712273) (lf 1515577) (lf 138553499295948) (lf 3227975)) (node (lf 14832378013) (lf 69823216672799) (lf 130857387475110) (lf 10201653272)) (node (lf 56628540137507) (lf 44535120437257) (lf 69826438291535) (lf 10201284632))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 6174711876) (lf 3178761)) (node (lf 1237015) (lf 12416622745) (lf 140202833862863) (lf 3211631)) (node (lf 12819112095) (lf 140200551866527) (lf 61030211084363) (lf 15033491552)) (node (lf 8486322024707295297670) (lf 58829979607107) (lf 131407411994799) (lf 138549740404776))) (node (node (lf 630829) (lf 16174686383) (lf 14564270233) (lf 3227925)) (node (lf 88520954929301) (lf 279255615845777434) (lf 1013431976714764448) (lf 10201636888)) (node (lf 123705863954585) (lf 103366442483872) (lf 7315742797) (lf 11275477032)) (node (lf 1400875) (lf 14832738507) (lf 62129655382064) (lf 12214501430))) (node (node (lf 1695889) (lf 846777897163456660) (lf 53332555816989) (lf 3195179)) (node (lf 1286173) (lf 139100906021037) (lf 7248560196) (lf 15435874309)) (node (lf 1351717) (lf 13423386756) (lf 139104396091565) (lf 15436226662)) (node (lf 1417261) (lf 7449731143) (lf 136904768684216) (lf 136351925076026)))) (node (node (node (node (lf 172037) (lf 15033172058) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 101553901350691461298487312) (lf 17114710206)) (node (lf 1812127763) (lf 66524279021593) (lf 1826911) (lf 3195211)) (node (lf 1302559) (lf 12819325103) (lf 136904835915977) (lf 1474695)) (node (lf 96218610196643) (lf 43985364615176) (lf 110621361574202983892762670) (lf 131951596797976))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 50583239688212) (lf 3195149)) (node (lf 10256632915856606773254) (lf 136901614280857) (lf 1144037465621381278) (lf 3342703)) (node (lf 14966579355) (lf 12819341497) (lf 495455339820105802) (lf 15704580202)) (node (lf 216195324652584968) (lf 13826097355) (lf 140203773452463) (lf 13423247432))) (node (node (lf 1417349) (lf 8855234388183685070992) (lf 136904298930329) (lf 3277079)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 843875) (lf 1474693)) (node (lf 15100813465) (lf 5033746499) (lf 7584194637) (lf 12215001142)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 1085498367919587536) (lf 128655075131446))) (node (node (lf 1433759) (lf 30239992635415) (lf 68725718605901) (lf 3309873)) (node (lf 2214830101) (lf 16980091061) (lf 1892455) (lf 16107044869)) (node (lf 99517145063587) (lf 56629748359235) (lf 1957999) (lf 16107315312)) (node (lf 7315234859) (lf 16040730831) (lf 8389492796) (lf 13422510152)))) (node (node (node (node (lf 1220741) (lf 16643981402) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 132506252353743) (lf 140203706269886)) (node (lf 1220629) (lf 101717107974297) (lf 69825498701903) (lf 3178833)) (node (lf 4228112411) (lf 12819292319) (lf 136905372803241) (lf 12483354682)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 132507192090799) (lf 100066832859176))) (node (node (node (lf 110512261243017) (lf 138554169589866) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 1827015) (lf 3326221)) (node (lf 12282224791) (lf 136901614182553) (lf 436900847076114464) (lf 1105925)) (node (lf 8191210140627843104918) (lf 12685090993) (lf 130857723322538) (lf 16644104312)) (node (lf 97318121824421) (lf 5436448837) (lf 9372026984762365821102) (lf 15436513382))) (node (node (lf 918828892453732484) (lf 3959840803) (lf 51683221266506) (lf 3277083)) (node (lf 50031738724379) (lf 1423171021246398492) (lf 7181492323) (lf 12483338298)) (node (lf 2885984291) (lf 4899512387) (lf 8389501005) (lf 13422960712)) (node (lf 129205167038635) (lf 1695823) (lf 1085498367650955440) (lf 139650191573046))) (node (node (lf 1187857) (lf 252231819058266134) (lf 53332555767837) (lf 3277117)) (node (lf 6241361941) (lf 139100905971869) (lf 56631426072614) (lf 16912523388)) (node (lf 810742502000967812) (lf 12027736546106338197510) (lf 62129856929839) (lf 17046683665)) (node (lf 4094009381) (lf 14966972615) (lf 16980476124) (lf 131954818023496))))) (node (node (node (node (node (lf 548899) (lf 15033172052) (lf 548899) (lf 548899)) (lf 15906218155) (lf 62127843434569) (lf 2089087)) (node (lf 1187977) (lf 101167352037526) (lf 105180088500219139439820828) (lf 3195205)) (node (lf 14832345243) (lf 69823216705583) (lf 130857454854310) (lf 1105937)) (node (lf 30239724216359) (lf 1035941177416278150) (lf 69826438324327) (lf 102264782405656))) (node (node (node (lf 188423) (lf 131956428636256) (lf 188423) (lf 188423)) (lf 7449468967) (lf 8265082710607389065360) (lf 3227907)) (node (lf 99516339658901) (lf 136901614297257) (lf 15101321423) (lf 3277151)) (node (lf 3468267126628559306774) (lf 105015911309471) (lf 1117020816129196200) (lf 737287)) (node (lf 127005875364007) (lf 1663051) (lf 140203907735727) (lf 128654135607336))) (node (node (node (lf 368657) (lf 138555109113976) (lf 368657) (lf 368657)) (lf 11216124826914660876304) (lf 16711950553) (lf 3293455)) (node (lf 252215324504653832) (lf 34638576115739) (lf 123709622460577) (lf 1089553)) (node (lf 10625756950164884652048) (lf 104466222612640) (lf 7584194667) (lf 10200743953)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 62129789829168) (lf 17047126142))) (node (node (lf 9961593105864873607174) (lf 103366442524820) (lf 1810525) (lf 3211559)) (node (lf 102815008792731) (lf 16980091067) (lf 7315677253) (lf 1089626)) (node (lf 11476967587) (lf 5704851525) (lf 139104127639757) (lf 15033171985)) (node (lf 837765199746654370) (lf 6375989323) (lf 16712007896) (lf 126456320278586)))) (node (node (node (node (lf 10872733828) (lf 16643981396) (lf 10872733828) (lf 10872733828)) (lf 12684992677) (lf 62128917192777) (lf 8523595838)) (node (lf 1543675923) (lf 31339772715033) (lf 123160135041180) (lf 3260743)) (node (lf 12684861589) (lf 11732412989545260630046) (lf 136905372803303) (lf 11274616839)) (node (lf 56628540203047) (lf 43985364631620) (lf 69826438291503) (lf 123155503644696))) (node (node (node (lf 1237127) (lf 128658296356966) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 6174711828) (lf 3227913)) (node (lf 30238247673875) (lf 16711622837) (lf 140202833862815) (lf 3244399)) (node (lf 14966595743) (lf 140200551833775) (lf 61030211084331) (lf 15435874311)) (node (lf 1384489) (lf 12175256455500821782594) (lf 140203773485263) (lf 139649252048936))) (node (node (lf 9887797121271134814212) (lf 11879686313) (lf 16711884953) (lf 3277077)) (node (lf 84122774184073) (lf 104466222637226) (lf 1013431976714698912) (lf 11274616837)) (node (lf 15100813471) (lf 4765294659) (lf 7315742765) (lf 1474577)) (node (lf 58827831877675) (lf 15906480331) (lf 132507191877809) (lf 12214550582))) (node (node (lf 1302663) (lf 1499191) (lf 51133398294605) (lf 3309867)) (node (lf 1946378261) (lf 139100906021021) (lf 7248560164) (lf 15436128358)) (node (lf 2751766563) (lf 13691822212) (lf 1080994218401956012) (lf 15704342545)) (node (lf 3288703019) (lf 7449862223) (lf 136904768684216) (lf 138550948364346)))) (node (node (node (node (lf 303109) (lf 15435874394) (lf 303109) (lf 303109)) (lf 1433647) (lf 114912858317001) (lf 17114579134)) (node (lf 3422740499) (lf 1405154423445192728) (lf 53332690034767) (lf 3244363)) (node (lf 2214846487) (lf 12819325087) (lf 136904835915945) (lf 12214255623)) (node (lf 100616656707747) (lf 128106595147973) (lf 132507192090855) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 1827033) (lf 3244301)) (node (lf 100615985504407) (lf 12416524441) (lf 1843297) (lf 3252619)) (node (lf 12819095703) (lf 12819341489) (lf 495455339820105770) (lf 16107044871)) (node (lf 252224121671548936) (lf 1679437) (lf 9372026984762366017742) (lf 1474644))) (node (node (lf 1417373) (lf 3959873587) (lf 136903761928345) (lf 3162395)) (node (lf 7969822190145161576584) (lf 1548349) (lf 876643) (lf 12214255621)) (node (lf 8264866511433774596240) (lf 441393450110713923) (lf 7584194605) (lf 12482723857)) (node (lf 96218878664867) (lf 14832738501) (lf 1085498367919587504) (lf 131953610063926))) (node (node (lf 1695903) (lf 34638307581975) (lf 68725718605853) (lf 3277107)) (node (lf 4093911069) (lf 16980091053) (lf 61029808365607) (lf 16107217008)) (node (lf 99517413499043) (lf 56630151028807) (lf 62129856929895) (lf 16643981329)) (node (lf 3288703013) (lf 13893198023) (lf 8389361724) (lf 123158724870216)))) (node (node (node (node (lf 1351813) (lf 16912449626) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 123709085556937) (lf 3162371)) (node (lf 46730922074131) (lf 136901614297269) (lf 69825498701855) (lf 3211601)) (node (lf 6375596059) (lf 17114325175) (lf 132506789159081) (lf 13422362631)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 140203907735783) (lf 102265856147496))) (node (node (node (lf 6198790635083801870468) (lf 139653681234026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715651750) (lf 1630359) (lf 3162383)) (node (lf 819742003801809030) (lf 1531963) (lf 53332622835744) (lf 1089543)) (node (lf 1318945) (lf 12685090977) (lf 1071986469458493610) (lf 16912449543)) (node (lf 128104984289445) (lf 6241787981) (lf 9372022478413690945710) (lf 15704948842))) (node (node (lf 253969) (lf 3959840787) (lf 51683221266458) (lf 3211553)) (node (lf 50031738740763) (lf 1423205656064114732) (lf 6913024067) (lf 13422862408)) (node (lf 3422855203) (lf 5167947843) (lf 8389500973) (lf 688145)) (node (lf 102816082649251) (lf 5436465227) (lf 1085497268139327664) (lf 109963645616186))) (node (node (lf 139273) (lf 279253966913847318) (lf 68725987057741) (lf 3309885)) (node (lf 6241624093) (lf 1564735) (lf 60480052314150) (lf 17046683653)) (node (lf 810742502202318980) (lf 13893181639) (lf 69826572574823) (lf 17046839422)) (node (lf 7315234853) (lf 16040714439) (lf 16980476092) (lf 136352864600136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 62128917192783) (lf 69826438225983)) (node (lf 1319057) (lf 855785096552431766) (lf 139103322218701) (lf 3162439)) (node (lf 10805813397) (lf 69823216705567) (lf 127558852591782) (lf 1187975)) (node (lf 56628003282983) (lf 1646665) (lf 69826438324303) (lf 109961363914776))) (node (node (node (lf 319495) (lf 136354475212896) (lf 319495) (lf 319495)) (lf 7449600047) (lf 8855378520966094717072) (lf 3260675)) (node (lf 85772108734596) (lf 136901614297241) (lf 17114603743) (lf 3318163)) (node (lf 10805829787) (lf 140200551866551) (lf 1117024664621220008) (lf 1106010)) (node (lf 6715398561535624495238) (lf 58829979623499) (lf 140203773485287) (lf 131952670539816))) (node (node (node (lf 630801) (lf 139654620758136) (lf 630801) (lf 630801)) (lf 11879702697) (lf 15101272217) (lf 3326223)) (node (lf 252219172996694024) (lf 279256166205636650) (lf 1013431976714764496) (lf 1187973)) (node (lf 10805829789) (lf 104466222547104) (lf 68727060930667) (lf 10201735192)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 508967238280806448) (lf 102266795671606))) (node (node (lf 1302673) (lf 101167217803412) (lf 53332555817045) (lf 3227943)) (node (lf 10604478619) (lf 103916399665309) (lf 6644342821) (lf 15033171973)) (node (lf 11476983971) (lf 5704884293) (lf 139104127639725) (lf 15033573472)) (node (lf 1053937981860438178) (lf 7449731147) (lf 16712007864) (lf 128655343566906)))) (node (node (node (node (lf 1089541) (lf 16912449620) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 101553310987325458780586000) (lf 69826371108926)) (node (lf 1812111379) (lf 66524279136297) (lf 138553499295900) (lf 3342663)) (node (lf 14832345237) (lf 11732696719070832476190) (lf 132506789404873) (lf 11275395112)) (node (lf 88858040197222780681601030) (lf 40136872591368) (lf 110620845065368920025317422) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 131956831289446) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 5704810516) (lf 3293449)) (node (lf 30238650343447) (lf 101716973658265) (lf 17114587343) (lf 3285391)) (node (lf 10671579287) (lf 140200551833759) (lf 61030076801099) (lf 15436144742)) (node (lf 26940786663461) (lf 12175328513094859710530) (lf 140203773485231) (lf 12215287862))) (node (node (lf 1286289) (lf 16174686381) (lf 136904298930377) (lf 3211543)) (node (lf 88520954912905) (lf 104466222637210) (lf 1013431976446263456) (lf 11275378728)) (node (lf 10805813401) (lf 5033730115) (lf 68726792478797) (lf 1474705)) (node (lf 58827831894059) (lf 14027432133) (lf 132507057856689) (lf 123157516910646))) (node (node (lf 1433735) (lf 34638441930791) (lf 68725718605909) (lf 3211569)) (node (lf 4093878299) (lf 12685058221) (lf 6577225764) (lf 15704342533)) (node (lf 3020234789) (lf 112163609419908) (lf 1135037413930401964) (lf 15704662122)) (node (lf 3020251173) (lf 14027448523) (lf 2072701) (lf 139650460008506)))) (node (node (node (node (lf 565253) (lf 15704342618) (lf 565253) (lf 565253)) (lf 3288719403) (lf 123709085573325) (lf 140203706269886)) (node (lf 3422773267) (lf 12416639157) (lf 69825498701915) (lf 3293515)) (node (lf 4228128799) (lf 17114325179) (lf 128108608430249) (lf 12214919222)) (node (lf 127004935774371) (lf 128107132035269) (lf 140203907735787) (lf 139648178307096))) (node (node (node (lf 79790579942186610048679940) (lf 131957099724906) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226791) (lf 1777815) (lf 3260685)) (node (lf 10671562903) (lf 16711622825) (lf 53332622934096) (lf 3187075)) (node (lf 14966579351) (lf 12819308721) (lf 486447590205374506) (lf 16107233392)) (node (lf 252227970163589128) (lf 5167996997) (lf 9372026984762366017710) (lf 1474650))) (node (node (lf 1679517) (lf 3691405347) (lf 52233044189259) (lf 3195163)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 811075) (lf 12214902838)) (node (lf 1335331) (lf 1613893) (lf 68727060930637) (lf 12483436602)) (node (lf 129204361732267) (lf 15906480325) (lf 8892402629997261095088) (lf 136351656640566))) (node (node (lf 1695919) (lf 279253966913945638) (lf 53332555767885) (lf 3178809)) (node (lf 6241394717) (lf 16980091037) (lf 60480052543558) (lf 16644087928)) (node (lf 99517413531813) (lf 12027628456416746422278) (lf 69826572574827) (lf 16912449553)) (node (lf 4094042157) (lf 14966972619) (lf 68726725247036) (lf 126457259802696)))) (node (node (node (node (lf 1613957) (lf 17046683738) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 132505178579145) (lf 3187075)) (node (lf 46731190542357) (lf 12416639145) (lf 69825364451407) (lf 3244369)) (node (lf 4228112407) (lf 17114325167) (lf 136904835670185) (lf 13422878792)) (node (lf 100617059360931) (lf 8560262138234951729288) (lf 132507192058063) (lf 11274977320))) (node (node (node (lf 7379382255801213173892) (lf 136355548954736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 14966907031) (lf 3211535)) (node (lf 1253401) (lf 34638710399003) (lf 53332488618016) (lf 1106053)) (node (lf 53328528793625) (lf 12416589985) (lf 129758144315562) (lf 16912539772)) (node (lf 128105521160357) (lf 7315529805) (lf 1974385) (lf 16107602032))) (node (node (lf 385041) (lf 11289668611578869858322) (lf 423388948615217178) (lf 3277089)) (node (lf 50031738707987) (lf 12685107381) (lf 6913024035) (lf 688133)) (node (lf 3422871587) (lf 5704818755) (lf 139104396091627) (lf 1187924)) (node (lf 129204361715875) (lf 5436465223) (lf 811059) (lf 12482936890))) (node (node (lf 270353) (lf 279253416822489110) (lf 68725987057693) (lf 3211583)) (node (lf 10805813403) (lf 34638576148527) (lf 131407277777095) (lf 17046741118)) (node (lf 1368103) (lf 127007486189767) (lf 62129856897071) (lf 92369177608216)) (node (lf 7315365933) (lf 16040845519) (lf 16980345020) (lf 138551887888456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a425c17304cd 0x18fc032484d832e 0x188435c863e909f 0x634428c00700ca) (w 0xd943fa48538316 0x215e181860a90ab 0x16a42cc2df059d 0x1a6a42dc5670aca)) (q (w 0x18c242ec63d0d6e 0x1c026861d0d6e 0x187630e800690bf 0x18ca430c57509f1) (w 0x218e02686338c46 0xf3402d463f8c7e 0x219629d85410422 0x2012433c2ed10b5))) (q (q (w 0x62413b485590aa 0x21ae04d842c90d3 0x1e2436c5a30c21 0x17ea437c32b0652) (w 0x15d44104871879a 0x21d611d807890e7 0x14d243bc5950a81 0x150243cc4d50a8a)) (q (w 0xff443a487b83c6 0x85e10b81d090eb 0x188c31084d7000d 0x21c61e588708c47) (w 0x13ba43ec4d309d9 0xbcc2fe487f86ca 0x220e14e82849103 0x133a442c2f30695)))) (q (q (q (w 0x1782443c443094e 0x1ad4345488989b6 0x222e1c085068d17 0x17a2446c2ad0bcd) (w 0xa8c2f3488f8546 0x199e35a86669123 0x54449c4d309dd 0x225e3758895802e)) (q (w 0x182a44cc4690be9 0xac42f5489b8afa 0x227e2068392913b 0x16a450c2990509) (w 0x169403c48a385ea 0x9441a548a58962 0x22a614b8282914f 0x2162455c4970c19))) (q (q (w 0x11242f248ad862e 0x22c6249860c915f 0x22ce00b8013085d 0x11142f248b58dbe) (w 0x22e62ce8612916f 0x145445dc2b70bcd 0x22fe1288348917b 0x230617982970689)) (q (w 0x21f2461c2e5059d 0x1ae432b48c58aa2 0x231e25780788caf 0x232630683ed0c15) (w 0x1952465c51f1139 0xe0422046558d6e 0x233e28c85e4919b 0x1822468c56b00b5))))) (q (q (q (q (w 0xab42f448d38926 0xf8e1f1860891ab 0x183a46bc29d0bd1 0x1e246cc49f0b0e) (w 0x229430a48db846e 0x67445048a58c26 0x237e2c6860a91bb 0x1842470c3810a05)) (q (w 0x1412471c4af0b62 0xc4414148e5833a 0x134c2be84f891cf 0x23ae26984fa91d3) (w 0x2342476c31d1151 0x15a42ee48ef8ad2 0x23ce2c5860891e3 0x17fa47ac57d0c11))) (q (q (w 0xa742f548f785e6 0x23ee24984bc91f3 0x12f247ec5510be1 0x18a432348ff881a) (w 0x9441a0462980ca 0xb7c13146478552 0x229e15488a69203 0x1e2481c2a9117d)) (q (w 0xf841f149058642 0x190c357868087c7 0x17a2186c065061a 0x5fc28246818566) (w 0x24262a486ee920f 0x142a485c1a30509 0x15cc304490d82fe 0x24462cf8502921f)))) (q (q (q (w 0x1102489c15301a9 0x245e252891586fa 0xa1248cc5730c15 0x64c0e2491b832a) (w 0x247e2258912923b 0x2342490c2510685 0x131a468c10b07b2 0xdfc2814923894a)) (q (w 0x249e1798264924b 0x244a494c451099d 0xc7430a4913856a 0x168c20c85da9257) (w 0xc7c2d28618925b 0x4a409a83468c33 0x24c617b85fe925f 0x15ba499c3d506d9))) (q (q (w 0x24d61ec805b0912 0xa02488c3831221 0x6842824937853e 0xbdc45149398b42) (w 0x24ee0ce81c69147 0xf241b6493d853e 0x1a4635b86908793 0x163c32286a70d61)) (q (w 0xd94275458f80ca 0x24fe2a385f08d63 0xd1a4a0c5490be1 0x18724a1c2fd05aa) (w 0xbf4166461d8c3e 0x251623c85f08c3f 0x18c402649478ece 0x252618e86128c63)))))) (q (q (q (q (q (w 0x188231fc63f00c9 0x151427546218d72 0x17724a6c4d51297 0x9542f0494f8a86) (w 0x27404f885e92a3 0x254e38186c300f6 0x13aa4aac5490be5 0x152e26a854b06ce)) (q (w 0x10ba4abc2f304c5 0x62427d49598136 0x2576179826892b7 0xd2a4afc36309d5) (w 0x161427c4961852e 0x259620685ca92c7 0x227a4b3c40d0b85 0x1354276489f86ca))) (q (q (w 0x25ae2bb860892d3 0x142a4b6c1a30a0d 0xac42f3496f8346 0x25ce17e860c92e3) (w 0x13b24bac3650855 0xb542fa49778a86 0x144027849092f3 0x25f605c80d492f7)) (q (w 0x183417e82f3068d 0x1df42498089010e 0x12da4bdc74f12f6 0x62427c497f881a) (w 0x17aa4c1c4d31303 0x150c27549858892 0x1a024c3c3650bb2 0x129c2464681889a)))) (q (q (q (w 0x25ee028804f12f6 0x184a4c4c5730c25 0x150c2fe498b85fa 0x263e15185ea931b) (w 0x17624adc4d312b5 0x165c2ec49918a86 0x11942fa49938ede 0x265e2a284ec932b)) (q (w 0x18224ccc3030c19 0x197c0a1499b8b0a 0x267603286430d5e 0x267e02780510919) (w 0x2212320c64100c9 0x22160448087055a 0x1d6a4b4c54512d1 0x267c221875f12ea))) (q (q (w 0xd40da499f88ca 0x268e26985e09343 0x12324d2c59d0c21 0x13c028899f099e) (w 0x13e4bd808b010e 0xe32028c2fd0c15 0x267e206838d86ca 0x134c4d3c5510d61)) (q (w 0x26ae2d386109353 0x12e24a1c9430c15 0x1adc31e49ad81ea 0x134c26a882c8c7b) (w 0x26c62588614935f 0x21bc4d849b3865e 0xb942ff486f80f2 0x2216442874e936b))))) (q (q (q (q (w 0x233a45dc51b1175 0xc7c30948cf8892 0x176a4dcc5a5136f 0x21b2124c2490b4a) (w 0xca4309486d895e 0xbc46d43298b4a 0x21b4442890491b7 0x21b444288a5063e)) (q (w 0x241628d8970914b 0x1afc005817904d1 0x17f42b588ef021e 0x1c4c48282f30bfe) (w 0x221644288a50d7e 0x1092452c4d30d61 0x2d4141490587a6 0x43405349bb8636))) (q (q (w 0x170a4dec26704c6 0x26fe20685750a8e 0x2706243848900b5 0x26b623f89ad0be9) (w 0x270e02b80550ad9 0xb224e2c1a30511 0xa02164c2550606 0x135c1b449c7833a)) (q (w 0x1a1a1b4c4ed09e2 0x43c2ff46878d6e 0x27262a1853a8d6f 0x21924e5c2df0681) (w 0x273616982cd0206 0x176a4e7c4d309f1 0x154440549d18846 0xa040ca800c93a7)))) (q (q (q (w 0x275639186e1053e 0x26124ebc51f0bd9 0xb542f949d98a3e 0x247e01d891e93b7) (w 0x277609380ff02a9 0x200c4efc46911f9 0x8fc0bf81c093c3 0x13b42e284f902d6)) (q (w 0x277c40749e389a6 0x16941a1880b05ca 0x20144378803045e 0x184c30a84a7095e) (w 0x278a4f2c7230ebe 0x20442be803b0aa2 0x1adc0a780d693c7 0x112c05b82cf01ce))) (q (q (w 0x278c40782e50076 0x58c00649e393ca 0x94428e81c9038e 0x1b8401d89e31016) (w 0x9c42f049e38e46 0x15f4474860b04e3 0x20444ea87cb09a6 0x22fc09480bc93cf)) (q (w 0x1c8c4f189e71016 0x18024eac9d513ca 0x10541cd893307ae 0x53c03c805b06fa) (w 0xd0c1a28247049a 0x1c8c3af86e105ca 0x5ea1ebc03b0896 0x71c16f82e102c6))))))) (q (q (q (q (q (q (w 0x94428e83430392 0xb541a149e39016 0x15442e285f3047e 0x203c4f089e293cb) (w 0x354402814907ae 0x1b84225803b123e 0x78c16643d793aa 0x275624b8608923f)) (q (w 0x2176208885d00c9 0x5524f0c4691005 0x91c1a1834905c6 0xffc25884a710de) (w 0x1712437c6130c2a 0xb941a1823f131a 0x26362be89e5101e 0x16c20f894f0be5))) (q (q (w 0xb9417182e1101e 0x94428e834305aa 0x21bc408898d1016 0x1c8c3af86e107ae) (w 0x234e2b988d287af 0xe0428b884d0019 0x1b8439183d7100e 0x253e23485f087af)) (q (w 0x5ea4f1c1670599 0xb942fe49e782ca 0x1a1635c868493d3 0x1ed24f5c9d51005) (w 0xf5e1eb89ed8552 0x86610d821904ed 0x19ba4f5c9eb1009 0x18ce121804d0c66)))) (q (q (q (w 0x140a310c621000d 0x17a24f7c3810a2e 0x11142f449f1889a 0x17541e985da93e7) (w 0x27de26285dc93eb 0x18e24fcc5470be5 0x23a231cc04d0d4e 0x18324fdc60b04de)) (q (w 0x27fe18589fd893a 0x2806113822504ed 0x12f42b984930c2d 0x23ea501c40d0b92) (w 0x15cc1a48617027a 0x10344b285c3047e 0x28164ed834291f7 0x1fc447d880b04a2))) (q (q (w 0x280c40548fb87ae 0xd1411f8251027a 0x154447d4a038686 0x1fc450182e5101e) (w 0xca446348fb87ae 0xd2443781490c2a 0x1d7c47d880b04a2 0x129c30a486f8e46)) (q (w 0x27b44378805118f 0x8140f3486f9022 0x16c1d8853891f7 0x49c07f880900f2) (w 0x21642b985770a86 0x91c12685c90b96 0xb7c1a18345047e 0x21bc391875f0dc2))))) (q (q (q (q (w 0xf5c3f8840d0f6a 0xf5e31e8064824f 0x9441a182df0f69 0x49e093863d9016) (w 0x1294501c3830801 0x15cc2bb88090762 0x203a20bc807082e 0x17144f285430bfa)) (q (w 0x1e402d898d082e 0x91c1268151029a 0xb7c1a18345047e 0x21bc391875f0dc2) (w 0x18f43da8127100a 0x76e0ed82cc824f 0x49a20bc85b0bf9 0x158c02d412793da))) (q (q (w 0x23442ff463d8ac2 0x1084266486f8bfa 0x263607f834491a3 0x1424f2c03b01ad) (w 0xc5c408880b0afa 0x200a028c807024e 0x204417e860d092e 0x32503c127062e)) (q (w 0x65c504c7230dc2 0xc5403c83830a16 0x282e391875f0626 0x1772506c17f04ed) (w 0xd2a507c5d507e6 0x21bc1a54a11829e 0x157c2fe4a1385ca 0xb8c0a8834a942b)))) (q (q (q (w 0x176431e8808942f 0x1d7c37085730b0a 0x204417e8a170c16 0x1e420d8251062e) (w 0x1d7c0938313062a 0x281c40289ed0e46 0x282a028c051100e 0x182c02881270ae6)) (q (w 0x49c18b881105fa 0x49e1c1850a80a3 0xf22370c03b01a9 0x21c4ee43c9803e) (w 0x5e600e81788e47 0xdba0bdc01d02f5 0x7c1b6436f803e 0x6a601781a886db))) (q (q (w 0x5f20d5c02f0355 0xbc0d3417d803a 0x2f601680bc834f 0x55243ac03110e9) (w 0x7b410b4155810e 0xfe015803e83db 0x94a01ec02b0079 0x6c05442178112)) (q (w 0x29e00d80a68153 0x10a2129c08b084d 0x22c21244278116 0x1060158040884b) (w 0xe121b5c01f06d5 0x7c49943858062 0x10a60458904803f 0x279a482c2ad1201)))))) (q (q (q (q (q (w 0x4c05049338406 0xe600880388143 0x104a208c0830821 0x4401b44138106) (w 0xde041840e8023 0xdea1bcc02906f1 0xa41bb437b8052 0x63e013818e86ef)) (q (w 0x2ca0c8c0270321 0x540b840b3804a 0x90e040824282e3 0x512051c0130145) (w 0x1fc0a1414580fe 0x91604082448287 0x26ea058c0250161 0x43435b440f8542))) (q (q (w 0x21be043886e821b 0x1782429c02710a5 0x189400349bb89aa 0x1e31380068c4b) (w 0x132313c6370099 0x18ec02646358c6a 0x18de3218064809b 0x97a032c64500c9)) (q (w 0x1ae4324425f8cea 0x190e35c86608c77 0x1a4a322c6b90cd5 0x1ad431646498d72) (w 0x192e35a864a8c5b 0x198a328c6b50ca1 0x1ad431246618d6a 0x198e35786708c4b)))) (q (q (q (w 0x1a335c6af0d19 0x1abc31340078d5e 0x18de35786368c4f 0x1a5a317c6a70c5d) (w 0x1a9c03246718d4e 0x136341804c80cb 0x32016c02d0019 0x1aec006407180e2)) (q (w 0x86010800c8ceb 0x32015c02b0019 0xc4006402f805e 0x1b6036800c8063) (w 0x32037c06f0019 0x1c1c00646838e0a 0x1a4e393800c8d1b 0x3234bc71b0019))) (q (q (w 0x1cbc00646a78e1e 0x1ad6385800c8d5f 0x3235cc7130019 0x1ccc00646bb8e3e) (w 0x1c1e3a1800c8e0b 0x32385c73b0019 0x1cfc006470f8e56 0x1c5e38b800c8e27)) (q (w 0x1e2006c7370019 0x1afc03c400b8016 0xe6011803880f3 0xe2008c0230021) (w 0x1f4008403980fa 0xfe00c803e8023 0x10201ec0190079 0x7449940418032))))) (q (q (q (q (w 0x19d600786748d7f 0xaa010c6bd0041 0x1b14341402b8032 0x1a36363868c8d07) (w 0x230a03cc6c700f1 0x1b9434946c78622 0x1a5e36d86968d27 0x1aba353c6cf0d4d)) (q (w 0x1b2c35a46af8dda 0x1ae636986b88d6b 0x1c1235dc6dd0d75 0x1bfc38346cf8de2) (w 0x1b9637b870a8dbb 0x1c4a376c6e90e1d 0x1b5c38b46fb8df6 0x3637a800c8e0b))) (q (q (w 0x150237ac16f10f9 0x17aa383c539040a 0x8340bc470b8a26 0x142a387c26704ca) (w 0x1bb2389c031005e 0x14ea38bc69308d2 0x214020471b8402 0x21643988228083)) (q (w 0x1eb441a895b0fb5 0x15442a488368e3f 0x1cae26a84ea8e4f 0x25ac3e9472f907a) (w 0x20f2399c9990faa 0x1cbe39787378a92 0x1cee4118469102d 0x140a39fc4db12c5)))) (q (q (q (w 0x18f429d47438a1e 0x684285487383c6 0x8d411c81689187 0x20ac234881e9267) (w 0xa4c01a81b892c7 0x279e2a487d293bb 0x1dfe148828f0efd 0x1dfc3cd82930f05)) (q (w 0x102c203863e8eff 0x27360f189cc8f37 0x27b61f883fb0741 0x9da0ebc1d70a79) (w 0xa3c3d74a0784aa 0xf744284a0b8f32 0x135c26c84b7011e 0x1784216845d08b6))) (q (q (w 0x195c42743dd88ce 0x28661b3842a942f 0x189c32f4a1b88ee 0x194432041438286) (w 0x17fc17b885a8ca3 0x285c070465f8bf6 0xae615c85e8942f 0x1d8e3b1800b0d25)) (q (w 0x2876041807f0979 0x217a50fc5130bc9 0x14342f34a2181be 0xc1c182863e9447) (w 0x289e2bb89d4944b 0x28a620185730ba5 0x10b2515c30304f1 0x62439f4a2d88ce)))))))) (q (q (q (q (q (q (q (w 0x28c605c8282945f 0x2142204c409096d 0x1782519c1870306 0x93c2ec44e189c2) (w 0x1da4396863e946b 0x28e62338974946f 0x102215cc44d0571 0x15f442b440988ee)) (q (w 0x27c615189f09477 0x28f623d847710c5 0x28fe410857d1049 0x140a520c57710ad) (w 0x11b450c4a438b2a 0x291e4ba87b2948b 0x1172524c3650f65 0xb141ee4a4b858a))) (q (q (w 0x117430680dd060a 0x1d343db8467092e 0x1ed43dc86d10e22 0x102c2e140dd8f8a) (w 0xd41c943dd8aa6 0x293601a81b68817 0x287a096c12d068d 0xd942784a4f8892)) (q (w 0x294e1f184b694a3 0x9e450086510161 0xd461a885e08163 0x89610e82250361) (w 0x6e2328c4d51071 0x10ba52ac07d0102 0x68c0174a5786ca 0x296e0b381e494b3)))) (q (q (q (w 0x297641285771045 0x142a311c4d90c45 0x143c4704a5f8702 0x298e269887e94c3) (w 0x182a532c365071d 0x15dc3df4a678aee 0x15f43dd4a698f7a 0x13543de4a6b8f7e)) (q (w 0x294e24d8a5294db 0x1b92298c53103a5 0x2c35346e58016 0x121431386a294df) (w 0x47c08b80c6890b 0x1a8e23c89e0823f 0x27863a7800b0d71 0x17ca212c3c70849))) (q (q (w 0x18fa538c2d70aba 0x12dc52982d7077e 0xc1418385f50be2 0x9545154a738c1a) (w 0x29d62ae86f49457 0xb5c2f981f3058d 0x20c03f84be83e7 0x29e61c8875894ef)) (q (w 0x1a942514a7b86e2 0x62450346a58c6e 0x17240fc824294fb 0xa0253fc40d0b86) (w 0xd641bd4a81833e 0x115622a870a9507 0x1fca385c0830f35 0x15642e2479b92fe))))) (q (q (q (q (w 0x4f425d4a858482 0x218c0b78368950f 0x60c27c43698d0a 0x15642f9468589be) (w 0xb642fa4a8985ae 0x17c2546c47f1517 0x2a34318847d0aae 0x182a547c3d71512)) (q (w 0x111c4be4a918b06 0xe424bec1530542 0x10aa549c3e307d2 0x217a54ac36108da) (w 0x116c06f80db08da 0x13435040df88c6 0x21c04584ce809b 0x105c17a89c08d43))) (q (q (w 0x25ec2684a978cbe 0x1a8635080870116 0x2a424bdc3651299 0x13c2664a99860a) (w 0x172254dc0870116 0x2a5a54ec0830102 0xda54bc65f0912 0xfc41294a9f8d36)) (q (w 0x2992550c4cb09a2 0x11d45124aa3806a 0x14b43054aa588e6 0x15442e5452d858e) (w 0x2aa60418081154f 0x223a555c5510f4d 0x54c1a24aad888a 0x2ac621084d0955f)))) (q (q (q (w 0x1d62559c49f0c11 0x2ad6041807d0726 0x1412491c41b1245 0x127c4794ab78b2a) (w 0x2aee0a980d69573 0x218255ec00b0059 0x48c427486189b6 0x2f2560c3e9157f)) (q (w 0xaac4804ac3825e 0x2b1e11188e8958b 0x15442e1838909d5 0x2b021c4c57d09a6) (w 0xd341bb4ac190c6 0x18a434784eb07d2 0x48c2698551153a 0xe24014860b158e))) (q (q (w 0xe262be860907d2 0xa02347c0291581 0xe2427b4ac1853a 0x1bb21c4c4d30afa) (w 0x1a72563c7670016 0x23ea1b4c03706d2 0x2b2616782d10466 0x16a565c10505a1)) (q (w 0x15ba566c2f905f6 0x17d2567c05700aa 0x15440064ad188f2 0xd9c1af885e95a7) (w 0x2b5e2d3861295ab 0x12c4257831f00f1 0x23f40064ad98c26 0x135c26c861c95b7)))))) (q (q (q (q (q (w 0x141c2d081a695bb 0x111446a4adf8a06 0x29f61468a7c95c3 0x10aa068c13501a1) (w 0x2982571c5e109ca 0x2b8c2f84ae58b2a 0x26c619089b095cf 0x182a574c1e10a75)) (q (w 0x1822575c3091402 0x10b2576c5810936 0xc1c4fe4aef88ca 0x2bc6117821693fb) (w 0x1b6c579c2551111 0x1bc435786d7062e 0x1e42d685b10012 0x2bde16f82cc95eb))) (q (q (w 0x2412a86970da6 0x2bd436b888915f3 0x16c4357805303ce 0x1e42d686f10012) (w 0x2be418b869680a7 0x99a03cc00904aa 0x744ae4af5855a 0xb941664af98036)) (q (w 0x1aba57ec31715f7 0x1bc403c80091112 0x14c11a85b30b5e 0x7457a40538dae) (w 0x12b430a40798036 0x1c5c47e46f18642 0x14a38bc6fb001a 0x19ec16d40539362)))) (q (q (q (w 0x14c3084af58c4e 0x2bfc0298ad895ff 0x2b661a783ac80a7 0xcce133833304d1) (w 0x11f4318821f07ad 0xb1c4ff88c904ee 0xb542fa8a8d03e6 0x7413382690516)) (q (w 0x1b1435e801b001e 0x1b6c36b830304aa 0x1ba435c80530dfe 0x6455d400f8012) (w 0x14b40e940198036 0x1a9c2f982c70302 0x99c13482a905aa 0x7cc00d8009003a))) (q (q (w 0x17c20e9c2550606 0x19b40e941f38902 0x9dc500812100ca 0x182c4cc88c904f2) (w 0xc0c12a86c50d7a 0x1b2c223801883a7 0x1bfc0e9828b0522 0x6636b80530da6)) (q (w 0x1b4c00c80790ded 0x1ae2007c6db001e 0x2400786fb15f2 0x3e09780e68013) (w 0x117417e80d9059d 0x9e200cc4970c1a 0x1e61858053815e 0x17c2097c08f01c1))))) (q (q (q (q (w 0x48430641d38782 0xf5a10fc30b04f2 0xb544ca452d8b0e 0x1af62bb88788d73) (w 0x7436982df04d1 0x1a92004c0090036 0x13da362c60d1192 0x11bc21646cb87d2)) (q (w 0x1b6e23785f48daf 0x9a2374c35f0855 0xd6442f46f785d2 0x12fc1f0841086b3) (w 0xf7e1ef84128dff 0x6a255dc2590bc1 0x2e44734af9846e 0x1832580c2a115ff))) (q (q (w 0x1b4a581c1170232 0xdcc1c74b0584ce 0x2c2620d85d2960f 0xd6e1ad84d709dd) (w 0x2c2e201823f0bad 0x10aa586c5850c15 0x745824b0f88de 0xb941a2401b8036)) (q (w 0x2c161c4800c803b 0x17d2588c4a10c19 0xd45834b1388ea 0x102c1ef838e960f) (w 0xf7e34e838f806a 0x2400d82970da5 0x6e2d58ae88013 0x287a369c51b0bd9)))) (q (q (q (w 0xa7c1434a1f889e 0x271a58ac31d15d3 0x217a58bc29f0622 0x2c6e0b78b1982da) (w 0x2c760c3822509f1 0x213c0d881f910c5 0x1bd458c4a339466 0x2c7451946f590fa)) (q (w 0x28ce2698b1b0dea 0x1bc47d861f0c15 0x2454b461f8012 0x2a5e14b828491f7) (w 0x99413482b102f1 0x2c7e17d85fe9633 0x2c86004868d10b6 0x10ac1ce83650d75))) (q (q (w 0x9941348179037e 0x43c504836d084e 0x1c459084651382 0x159c2af80310056) (w 0x1a3442d82fb0aca 0x169c28541bf8012 0x14bc16285e0873b 0x117422d860d0c12)) (q (w 0x1a4c56484970d2e 0x1b3c24481050dda 0xb162fc8465037e 0x1a5c213c2c30bc1) (w 0x15dc43c860b0c3e 0xb14477800d09aa 0x17e40df86cf0d1a 0x9742f042c58012))))))) (q (q (q (q (q (q (w 0x19b431081ed0acb 0xd3c1108065109e 0x14cc43c85c502b6 0x170c1f184ed09d6) (w 0x13544b5860b0246 0x150c01086830cea 0x7b600686cf0aee 0x9922b3c3e1157d)) (q (w 0x17f400488ef0d6e 0x39a30fc68d05e6 0x42c0aa46b7820a 0x43c0bc8268957f) (w 0x1a3417985fd11de 0x17fc004861f0552 0x15ac2fe461f85e6 0x187e179861f1593))) (q (q (w 0x1b7447b84c10c29 0x105c0aa85fd03da 0x187c179806d0d1a 0x42c2ff41ed8012) (w 0xd1c15581ed0983 0x13020f6c2f30686 0xf8432044c185e6 0x30431284b9097e)) (q (w 0x13840c28181015e 0x27412a8a0704f2 0x1b3c18b842d0d2e 0x6fc3768a090dba) (w 0x17f423289c1058a 0x1a9c35a870511ee 0xa2c15482ab052e 0x19d402a84c10696)))) (q (q (q (w 0xbcc34680210d06 0x60600481ed05fa 0x1a5c353c2551375 0x17f416286dd062e) (w 0x1b3c0f682970e0a 0xbcc3468181082e 0x83c13141ed8012 0x17f41ec856d058b)) (q (w 0x1a340c084170c3e 0x17fc00482f303da 0xf642b6418185e6 0x23dc2fe81bf0416) (w 0x6060c0861f05e6 0x219a0dfc10f014d 0x2442d41ed8012 0x187e00488648adb))) (q (q (w 0x228a02dc00900b5 0x24477468d8012 0x2196004893490b7 0x18f2433c0091379) (w 0x244e0463d8012 0x23be0048a129147 0x1c4a437c00910dd 0x2401847138012)) (q (w 0xbe004802e8063 0xb2038c00900e1 0x24036402d8012 0x1be004806e80db) (w 0x21ca49ac0091399 0x2432f48738012 0x26f60048a588cbf 0x2af220bc009082d))))) (q (q (q (q (w 0x2456649c18012 0x1d1c00586b48013 0x9dc2b9890c8d6b 0x1892486c30310ae) (w 0x13c24e6cabb04ae 0x1342509c017002a 0x2c3824a598846 0x16cc4db4abd8ea6)) (q (w 0x2c861908614959b 0x238c56689b11579 0x257e2ad895e9647 0x15b2592c19b0a09) (w 0xbb442d4b1f963e 0x285a176c5ff0bf6 0x118c22d811b01e2 0x216c17585fc81e3))) (q (q (w 0xbb617684891146 0x12dc08d822710b9 0xd9422e860d14a6 0x125c4ea842b06ce) (w 0x217612d85e088c7 0x196c312862301c2 0x89c31b8641109e 0xf9c08d808f01da)) (q (w 0x18de22d845d0c1a 0x285e1ec811100b5 0x17d42ab82d90c61 0x145444e4b278be2) (w 0x2a4610d8a909653 0x117e234849708bd 0xa0a359c6290d65 0x1f9a595c28515f2)))) (q (q (q (w 0x2cb63e387ef145e 0xb32597c5450a65 0xbdc2b64b3185d2 0x2cd612885d49667) (w 0x3fc0bc81bb0681 0xa0416682cf02ce 0x154188829704d6 0x6ec08088588377)) (q (w 0x21c4e541bb8622 0x1c12f49cb8112 0x97e2538a9a800f 0x2242a185491325) (w 0x11bc2f849938116 0x13602684109537 0x14ae22d852b0c11 0x17c259bc54909d9))) (q (q (w 0x156c2f84b3988e6 0x2cf632580a09677 0x13c3a7c8f70e9d 0xf841f685c2967f) (w 0x2d06053826887c3 0x136424081fb12a5 0x17cc2f884f109ae 0x254e1b286b114ae)) (q (w 0x1d8c5a1c5511535 0x1ac2218a590ee6 0x13c043806900ce 0x17625a2cb3f0ef2) (w 0x15443b984cd11a6 0x2d143ad89530a86 0x1de40458089010e 0x97c3be804f167e)))))) (q (q (q (q (q (w 0xa7c4e340898e8e 0x160c184860a8117 0x12041b0842a84bf 0x1d1e18889ca86c3) (w 0x1d7c04484470d41 0x11d423988628113 0x1d6e2aa86308d43 0x2502469c16302f1)) (q (w 0xae405e495388d2 0x134c27549cb911e 0x2d1e02788f6968b 0x29cc5a4c4970ec5) (w 0x19c361806b151a 0x1d9c381807b00d2 0x1d9c23c87570112 0x1ee0448b470ef2))) (q (q (w 0x1832361c2970e8d 0x19c03582fd1692 0x1c0e044876700d2 0x1ac1d2845f0ec5) (w 0x2243b3806900ce 0x260c3b5445f81b2 0x117c29c85730b2a 0x25042a1876f10b2)) (q (w 0x1c0c323874b0be2 0x1ec16f86c30ea6 0x11e447e8773010e 0x2243b38b470ef2) (w 0x88c4e7407b8ebe 0x180a043c58d0c16 0x1ec4f0445f85ca 0x19e035806900ce)))) (q (q (q (w 0x170a034c31d126d 0x1acc2c9406b8a8a 0x13640ac84ec80f7 0x1ace4ed834a8c8f) (w 0x1d7a361c16310cd 0x1de4044876708f2 0x2cfc3bc88fd167e 0x264c04489468e07)) (q (w 0x1c0c3b980670efa 0x13c3a787790ebe 0x19e18b8612809f 0x65414040898b2e) (w 0x1c0e1748602832b 0xa023a3c16502f1 0x126c479474b863a 0x2e414d82848e9f))) (q (q (w 0x125c23484b68ea7 0x1d7e1818a068eaf 0x9ea3a5c2970e95 0x2c017476784aa) (w 0x1dbe02788da8ed7 0x1dce027800b0e25 0x2c3574779924a 0x8c452d46af809e)) (q (w 0x159e04185668efb 0x28da46dc4d5165d 0x1fc4ce49258dd6 0x264e00a8b1a928f) (w 0xda24cec5df1399 0x15c24743698106 0x1dc2db448b8916 0x954486448f8b6a))))) (q (q (q (q (w 0x16de35185f08b6b 0xbc486c02d0511 0x12c400589cd957a 0x13c3b54a37809e) (w 0x21d252dc2390ed7 0xf3c1b64135826a 0x1bea1b6c39f0742 0x133a1cfc04f0016)) (q (w 0x8ec2dc4b1b82a6 0x2cfe2d78612965f 0x2d1e25785ad0c21 0x2cfa4dbc5af136d) (w 0x4dc52d4b3f865a 0x20142378812826f 0x13c4e046a38d46 0x2d262a887e89383))) (q (q (w 0x2d2e3d882550f5d 0x116c11383e70b1d 0x27825a6c60d0c12 0x11e44a04b4f863e) (w 0x2d4e0d2850496a3 0x22920e2c1970389 0x66449b4b558a86 0x54431e85d8926f)) (q (w 0x1efa5abc04f0986 0x3743d84b598712 0xc0c12a827e96b7 0xfbe1f7842484ff) (w 0x2d3a212c24f0695 0x14742ee4b4f8642 0x116c08e812e96bb 0xa443d7411d88c2)))) (q (q (q (w 0x2d7e2c287bc825f 0x2754233857d08c5 0x2d862d9861a88c7 0xeca445c5171115) (w 0xadc3694b6387ea 0x13c58f85fa8da7 0x18ee31d864e96cb 0xa1428381350a09)) (q (w 0x13c5374135809e 0x294155826494df 0x2da605e844096cf 0x132c26783d104a5) (w 0x184c52d828884a7 0x12c425786e496d7 0x13c3724b6d809e 0x2dbe08180e68dcb))) (q (q (w 0x2cda5b8c20d02f5 0x4c435b4b3789aa 0x2bd235bc2d1059a 0x13c0f64b7383fe) (w 0x15b6027856c83db 0x16a30fc04f0c3d 0x13c43a405b809e 0xfe027803e90eb)) (q (w 0x1a3201ec04f0079 0x13c42d468d809e 0x2196027886490b7 0x228a31ec04f0c79) (w 0x13c47748a3809e 0x2e027800a91df 0x21ca49ac04f1269 0x13c32f4873809e))))))))) (q (q (q (q (q (q (q (q (w 0x105e02784168cbf 0x23ea004c04f0011 0x13c17648fb809e 0x2c7e0278b1e85db) (w 0x2cca50bc04f142d 0x23242c7404f809e 0xb8402d458f8c16 0x4c407342e185c6)) (q (w 0x184a599c2d10263 0xbe41344b758b66 0xbf44554b7782ea 0x12ac18f800a96f3) (w 0x2dee30886130272 0x2c9a0efc1df0015 0x12841eb884f0d42 0x2a64544860d1192))) (q (q (w 0x2a941eb8b268d43 0x2aca552c3071512 0x1a845528ab38b02 0x15a400446a19532) (w 0x2d82552c5ff0bf6 0xbac0ed4b61865a 0xbae383877c83b7 0x2df617882ef00b5)) (q (w 0x1dba5bfc46f08c1 0x2e4518840f122e 0x99248bc4510ea6 0xc843094b81814a) (w 0x14b62c4852c9707 0xd14126810b00b5 0xb3a2c4c2b70686 0x82c02d8b85820a)))) (q (q (q (w 0x8141664b8787b2 0x2e1c1a3810b00b6 0x16cc4e04b8787b2 0x81c10b4b898b62) (w 0x268614989a0840f 0x2e2e14980350189 0x219c053805502f1 0x2e3e2d6861a971b)) (q (w 0x5525c8c03d0741 0x16c40934b9385e2 0x271a5cac1a30016 0x167430b49c78532) (w 0x19863308634972f 0x2e662d585a91381 0xa125cdc00b0061 0x1dbc14b83191382))) (q (q (w 0x41c0aa4b9d8636 0x2e8611685d8973f 0xb3a5d1c1350115 0xc645cd4ba58622) (w 0xa225cdc3830636 0x2a5d3c0bb0636 0x2ea6285859f0b42 0x230a5d5c2470381)) (q (w 0x694144890d087e 0x36e06d8a20887f 0x2382486c17704d5 0x108c4944a218b4e) (w 0x7160b981c49253 0x2e0602d8b7d1701 0xd2217cc2f91591 0x2c36e4ac98632))))) (q (q (q (q (w 0x2eb625484a50dbb 0x4fc25c8121018d 0xbfc180884e975f 0x21044a6883a8603) (w 0x9a415780a69763 0x25a441d4bb384c6 0x20ec39f8832976b 0x1cbc4244bb79092)) (q (w 0x2ee614b82628e5f 0x136c4c04bbb96fa 0x136c27c4bbd8aea 0x35408380a8977f) (w 0xe243f440a981a6 0x20f45a8882a9783 0x14ea5e1c8491022 0x21025e2c23b0466))) (q (q (w 0x2f1e393883b0a8a 0xdaa5e4c1dd02d1 0xf3c1b7436b872a 0x1c9c2f9436f872e) (w 0x20ec4a58840872b 0xabe1578264872f 0xf3e41d85851065 0x1eea4a5c2d50729)) (q (w 0x2df41344b5f96be 0x29a653487c49797 0x2cb63f28b2d0f39 0x9925e6c0770661) (w 0x8ec5d04bcf852e 0x2f465be82649743 0x2f325e9cbc50661 0x4441344bcd80ea)))) (q (q (q (w 0xa3c4344bd5821e 0x8cc116821297af 0x2f6615682648427 0x2f6e4178585106d) (w 0x2f6c2be85771059 0x2f7612585d897b7 0x2f7e3f683030fb1 0x1f2a5f0c5a117b9)) (q (w 0x67c4e04be38606 0x2f961418281005a 0x21a25f3c1df0a75 0xaac55f48698606) (w 0x1f5255fc3470686 0x2c1436e4be98712 0x2c161cf86af0016 0x1f425f5c14f13c9))) (q (q (w 0x1fa25f6c7e51332 0x2fb42be87d51332 0x2fc623c882097df 0x1c4e3b988c30e25) (w 0x10aa5f9c2550fad 0x5c207dc42f01f6 0x40c4c646618cc2 0x2fd62cb8616931b)) (q (w 0x7e62e481f90b85 0x2ba6016802f15d1 0x21a612a828f10d1 0x1fa25fbc4c3068d) (w 0x2fbc3044bf992d6 0x1f8c23c87de97df 0x26c1344bfb8fda 0x1ccc5fc87e697fb)))))) (q (q (q (q (q (w 0x99c19d82688e67 0x2fe62a385c484cf 0xa1e3b589c1050d 0x29a05ac0b51381) (w 0xace13482630566 0x1eba5f8cbf11065 0xa025ffc7991302 0x1b45824c01834a)) (q (w 0x2a582c06f00e2 0x21c31f4bc99792 0x30160d0800a9807 0x301e1fd83ff0a15) (w 0x17625eec5a517b9 0x142a604c3f107fe 0x1f2a605c231046a 0x15243f34c0d851e))) (q (q (w 0x304626a883a981f 0xd0a609c24b068d 0x1f2a60ac2cd0452 0x2ec260bc7cf08f2) (w 0x110260ccbc70be2 0x1fc260dc031005a 0x79a60ec805081a 0x307e16782d10466)) (q (w 0x2c6a609c3131825 0xaac5c04c21888e 0x308e2d185d89703 0x1fd2612c24b0479) (w 0x182a613c7f108f2 0xa3c3e34c2997b6 0x4640634c2b8f3a 0x30be1498780985b)))) (q (q (q (w 0xa1a616c1211859 0xa1e036806f052e 0x18c2618c0a504d5 0x1dfa619c4830902) (w 0xa0a618c28b1862 0x2e741a14c35973a 0x10842e8841b16fa 0x110c2634c37852e)) (q (w 0x54c4944c398846 0x30ee14b82809253 0x13aa61ec3e515b1 0x1d1a61fc3670ab6) (w 0x11f459d47478406 0xa401384fa9677 0x156c0e98b449883 0xf161e284ea83a7))) (q (q (w 0x310e0c3858d139d 0xdf45f2cb9d17c9 0x3d425f4c45852e 0x312620884be988f) (w 0x6c2625c6b90999 0x894305821b0446 0x25604a80c28363 0x92c1898b57068d)) (q (w 0x120c54540c38b36 0x89634d84108437 0x12da545c0090c05 0x5fc61d44118822) (w 0x313e00485fe989b 0xad4628c1530695 0xaa45be834298a7 0x7ec2f94c5584a2))))) (q (q (q (q (w 0x2ba262bc55d09da 0x5dc0e04195832a 0x166c0eb4ae98552 0xbd430041d78c7a) (w 0x166c5ab4c598ad6 0x8cc1674b578496 0x4b609c812c98b7 0x133a62ec17f139d)) (q (w 0x159430e4c5f8886 0x23ac1f5837698c3 0x203a0c1c1830d0a 0x992631c80b0712) (w 0x23f2632c1070212 0x20bc419880717e2 0x64e0c98baa97e3 0x20ca5d5c3891049))) (q (q (w 0x2942b64c6791ea 0x30a2157c603055e 0x59c0d54c6985fa 0x13a42174c6b8462) (w 0xad422580a898db 0x5442664c6f8076 0x31ce196861298e3 0x1cec41d45a58b4a)) (q (w 0x13ec13985e08e77 0x2ed65da884084e7 0x2f4263ac24d0681 0x5cc1354bd18552) (w 0x2c5694c778552 0x31e618e861a95a7 0x31ee03a80730b71 0xf1263ec4d30f75)))) (q (q (q (w 0xc8437243c58782 0x16144084c7f863e 0x16144004c819012 0x2d7c3e245858ff2) (w 0x2f8e5f187de9907 0x21fa53ec30314f9 0x58c0174c8582d6 0x32166428262805f)) (q (w 0x1fba643c44f11a9 0x28bc3ea4bc19782 0xd944004c898f4e 0x2c0064c8b9022) (w 0x2f6c2ba883c991b 0x21042be8848991f 0x6ae11b81aa9923 0x1ef2649c20f0bf9))) (q (q (w 0xf442ee4c958a8a 0x25d44004c9787b2 0x326e43582649933 0x29a15dc2bb0bd5) (w 0x2eac4154c9d8202 0x27da5d5c8291042 0x2dc40bd834b041e 0x9440e381c902c6)) (q (w 0x726631881082f7 0x187215dc4530575 0x114e26e84df013a 0x285a4fbc9af0bc1) (w 0xedc56c4a178422 0x2dc62538bac95b3 0x30f25d6c297124d 0x13cc64743b7876e))))))) (q (q (q (q (q (q (w 0x2ba61268ae8987b 0x245a0ebc05503ad 0x1c414349178536 0x30c66188a0a850f) (w 0x2e1a51bc4af146d 0x16cc21f45f98bf2 0x2e1e1898c14887f 0xda25f2c29717c9)) (q (w 0x284c37a43699426 0x18de00986368deb 0x2d8a50eca1d14e5 0x8cc2a08bc5079a) (w 0x8ce3b7850b0ee6 0xbe617c88a31549 0x238c30884b10465 0x6ea119c5a715ae))) (q (q (w 0x16fc61e41bb85ce 0x29ce1788b6685cf 0x10fa2fcc5f913d1 0x2a24593443f865a) (w 0x23c620f88f0964f 0x52e228814b0995 0x20225b1c3f30c21 0x2c35d4b678aea)) (q (w 0x2f065e087ec8d77 0x10a62ed84290ba9 0x5ee15b817b0da5 0x326a369c2b713ad) (w 0x2fa43ec49d792f2 0xd2c1168344978b 0xbf42b9893497d3 0x177249ac60d0c12)))) (q (q (q (w 0x7244034c15883e 0xd0c08481548393 0x2e448d4c3d8692 0x836106817c9237) (w 0x318e3e985450fa9 0x2702647cc950f7d 0x15243de4c958176 0x316e62d82d0993f)) (q (w 0x26d2531ca631065 0x5ac44945f98bf2 0x1cc43b6863e9943 0x3204403463f8dde) (w 0x15c02a85709903 0x92c18c8c3c8ae3 0x1f145ac87c2987b 0xc5c30a4b598f76))) (q (q (w 0x1f6c5e287d09947 0x3296083834a978b 0xfa5e0cbc10fc9 0x5ee28d817b0576) (w 0xb4215dc4db0a69 0x26a44214ca7993a 0x16162c287f69953 0x32ae28283fd0a0d)) (q (w 0x296e2838a5b0a05 0x202252eca5d1055 0x8ec2dd4cad8aee 0x1dbc43a8504995f) (w 0x7641684a5b94b6 0xfe41fa896e9963 0x1fec2bb87f887eb 0x1ef44bd87b29967))))) (q (q (q (q (w 0x202a65ac7bf0f6a 0x8ac2824cad995a 0x24e40054cb7845e 0x1c3e5c6870e9273) (w 0xa960ce82a51745 0x2d12592c5ab1649 0x15244224b8d8a86 0x15d42e14ba39072)) (q (w 0xc7c2d786169973 0xf041dd84b69977 0x4fe09f870a997b 0x1e02370c2b50dc1) (w 0x664034412f825e 0x2aae55587aa80d3 0x67e196819f0511 0x1ab260ecc1d1015))) (q (q (w 0x190c0b846ad8c4a 0x330612a89f6997f 0x1eca661c9810f3d 0xd943fe499f933e) (w 0x5ac04d86f6998b 0x331e1b2887f085e 0x273a664c2410b89 0x80c0f3418d831a)) (q (w 0x332e5df883a8407 0x268a666c167034d 0x15fc0c64ccf84aa 0x2a246198b26831b) (w 0x1fb45fd88fc8aff 0x23f44054c338fd2 0x2f541594cd1901e 0x334e2d986108567)))) (q (q (q (w 0x7ca483c90704ed 0x2c36741f38aae 0x335619386148d9f 0x158e2b1871b0ba9) (w 0x9e238dccc51019 0x236a08ac117022a 0x121c00442798aee 0x24407c885e8013)) (q (w 0x2df4486805a90bf 0x33164e78bf0921b 0x71a66bc6a30be9 0x16a0cdc19b048e) (w 0x1b20e3cb7d18ea 0x145c15a803b038a 0xe841f988e0838b 0x66c0e289c106fe))) (q (q (w 0x112c15a803b0a2e 0x2c1be836c838b 0xec0168173123a 0x91e05b844b056a) (w 0x23860b982f31765 0x209441486a311f9 0x5a40bf8cc4923b 0x100456281e90ae6)) (q (w 0x7a644384af171e 0x7a463ac42f0391 0xb40b981931382 0x26c05281c700b2) (w 0x112c15a803b13ca 0xd5c0e280b70a3a 0x91c1e4836b06de 0x7a6425802c838f)))))) (q (q (q (q (q (w 0x7a2425cae900b5 0x71e15a81c70196 0xe6c20a8b7d04c5 0x5cc0c989c106fa) (w 0x335c1cb41e9805a 0xec0e381e893cb 0x71e05b844b056a 0x2ba615a80a517d5)) (q (w 0x129460c86a3072d 0x123e4d7848f0802 0x2c6c5d982d513c9 0x64c4e0848f095e) (w 0xd5c1b7836b0792 0x26bc01681e902e6 0x2dc28e82b50076 0x112c5748247038a))) (q (q (w 0xc7c5a389c0838b 0x64c562833083d3 0x2e415a802d02e6 0x2dc01d81e9016e) (w 0x12320e2c1c7038a 0x238401641c787b2 0xb62258ae9038a 0x2ba40e2c8e10301)) (q (w 0xdb428e8ada83d3 0x282437686fb08f2 0x7a401d802d1226 0x5cc0c9800a848f) (w 0x1b840a482470327 0xc401d82b5005a 0x52401d82b50326 0x31d2123c02d0dc2)))) (q (q (q (w 0x145c1cd8357095e 0x27b41fd83f10a3a 0xad4069809b048e 0x34e0f4802d0076) (w 0x7a6069802d1229 0x34c0f481931835 0xad401d86e10292 0x1782016c44b005a)) (q (w 0x119c407403b89c6 0x34e351881d1052 0x64e1b9837510a1 0x1d6a054c0b90151) (w 0x125c3e641e98aa6 0x3bc5b942478f9e 0xdae2f885f50772 0xdbe4248c910c11))) (q (q (w 0x22721b9c4a7098d 0x43c30043758a36 0xd943ff43b9814e 0xfee36b842f0793) (w 0x123e40e8549102d 0x1f62271c7371091 0x143444646e193ce 0x1cde2a185f28ddb)) (q (w 0x1f623adc8550855 0x28741b54851982e 0x207242ac45b08ba 0x275244ec849092e) (w 0x1f443ed88e18afa 0x11741f283ae9227 0xe001808f16fe 0x1934050809115cd))))) (q (q (q (q (w 0x7fc07c83c30c4e 0x24636d85f10856 0x206440b85971291 0x113c36940a18f9a) (w 0x1b4e06989748c9b 0x145415249159006 0x27961038340854b 0x10b41af86370c11)) (q (w 0x1d6424b84670856 0x68c38746378e3a 0x25cc4f3c2ad1582 0x293c31b880093db) (w 0x10b231bc46712ea 0x270c0e34adb813e 0x10aa573c8f71102 0x4442484ae98792))) (q (q (w 0x233622188cc9767 0x25d25f5c4230735 0x23544f04c1788de 0x282451c87629833) (w 0x2b1c22486bb0016 0x1c1260ccc19088a 0x14744e84c7591da 0x135436749d184a2)) (q (w 0x2c018876b073a 0x108c28e83a0998b 0xe8447a800c8743 0x124c5b8888b0d5e) (w 0x27043b584430882 0xae00580310056 0x2c1d0c18113c1 0x16fc0058b0519b3)))) (q (q (q (w 0x2c9a582c60509e6 0x11bc2f0842d08a6 0x16e412a88fb073e 0x111c30886970d6a) (w 0x1d8c55e8ca31412 0x1b745b88b151836 0x27043b584f3160a 0x2c34186750042)) (q (w 0x254434b44538b7e 0x2c546628abd1946 0x2c3b586dd16e2 0x16e622986af1382) (w 0x1d8c1b28b0f073d 0x1dcc2dd8a0911f6 0x16e430285bf0016 0xac35d84530d5e))) (q (q (w 0x1dac288850688a7 0x114c646800b0062 0x16e616a86da88a7 0x6041548c85073e) (w 0x1aec0058a0913c2 0x114c35784d30056 0x28e4504402b8ec6 0x1d8c0158ac70016)) (q (w 0x27040168c6e88a7 0x229a229c4530d76 0xe7c36d871705aa 0x2c50489e10302) (w 0x27820c0c7630056 0x55402b810717a2 0xae0c084530056 0x41e52989470971)))))))) (q (q (q (q (q (q (q (w 0x17da0c0c56d0c05 0x10ac1af84e910be 0x282423786d7187e 0x1a0c33a802102da) (w 0x17840158a6f14ea 0x134c3b18cd9073e 0x1ab42c844538016 0x2c7447583eb069a)) (q (w 0x6244c0825904ae 0x231463a84d3051e 0x27042298b371126 0xac53786750042) (w 0xe7c2f089e10c0a 0x306437284d319b2 0xc4414443eb8016 0x162c1f484fc88a7))) (q (q (w 0x1284349459191e6 0x1834464858d0c82 0x164432045f78c16 0x2af40c483090616) (w 0x1a0c01082fd050e 0x1b740158a6f0016 0x1a0c01085f707d6 0x17de1f586dd0016)) (q (w 0x2782229c4530e09 0x310c36e45f78bee 0x1ab60158a6f07d6 0x2c4e0876b08a5) (w 0x128e23c84a28d6b 0x1aa404686d7085a 0x1374314827b0c4a 0x6244c085910bbe)))) (q (q (q (w 0x1a1435686b5051e 0x19d401086070246 0x29bc1f586dd0d06 0x282460c86e50056) (w 0x1a4a2c8c5f70016 0x9ec312808d0dae 0x842ef84df09ba 0x1a4a342ca090cea)) (q (w 0x17844ce835301e2 0x23cc34186750042 0x62427d86090b1a 0xfac36e800b1576) (w 0x17dc342802b14de 0x2c0c4828f057a 0x1b940158a6f0b22 0x27043b584531832))) (q (q (w 0x11bc25143538016 0xd34314842b0d52 0x177c4ce82730242 0xa3c0c48bd704fa) (w 0x1834464858d0d6a 0x19d401083530c16 0x29bc1f586dd0d06 0x282460c86e50056)) (q (w 0x1c12010c5f70016 0x1a5c4f0886917ca 0x3064372800b0042 0xfac36e802b14de) (w 0x841d086fa8043 0x32f421540218016 0x843b986ae84e7 0x182c2b9877286a7))))) (q (q (q (q (w 0x27321d0c0210d5e 0x1a5c1d082fd0606 0x5bc57a43eb8016 0x2cdc26a895f01fa) (w 0x143c35d89551282 0x19d436785bb15be 0xac53780310d06 0xa1c15e80210d5e)) (q (w 0x2bd2143c9e10016 0x17cc2e180fd077a 0x1a0c33a8ad311fa 0x16540068a85057a) (w 0x18141f582fd050e 0x29bc01086af0016 0xe7c1a985730056 0x17c2006c3a119b2))) (q (q (w 0x11bc50442878a9e 0x1b3c66c839f1282 0x84357876b073a 0x1b7400587630062) (w 0x26c460c400b801a 0xd4e4db8b47001b 0x25fa1cfc97b0fa5 0x2ccc59843a188ce)) (q (w 0x59458c43eb85d2 0x81402d82b3021e 0x17f42ff83d90d6e 0x1d1c65342b385d2) (w 0x1234381445384ca 0x307c02a8059040a 0x1e1a102c2e905a2 0x2d9c40544a386ca)))) (q (q (q (w 0x17fc24484168b23 0xcbe197800a8bef 0x22fa33ac3170bf1 0x89c3064683856a) (w 0x1df42a042278c12 0x1a4e0b181a68d0b 0x96431283ab01e1 0x167453040f184ae)) (q (w 0xc04029884e8d2f 0x170c2e284050432 0xa6c518405384aa 0x8061008216880b) (w 0x21da1bfc37f0e85 0x2241fb8c0705d6 0x1e62044c59f1356 0x2a175c7af12b6))) (q (q (w 0x207a2d0c5a10b3e 0x3262354c81108de 0x2ada356c81f08ce 0xd1a357c19d0a22) (w 0x174a35ac2e1062a 0x212235bc5610842 0x1bc00546bb8be2 0x70a036c06d00e2)) (q (w 0x2062037c51104a2 0x20fa038c81712d2 0x145444646cf8aee 0xbcc15482648dbb) (w 0x1f5414887928dcb 0x1f3423387ce8df7 0x1c5e0b9806c8e0b 0x1d0e3cb82910fb5)))))) (q (q (q (q (q (w 0xaa447b81bf04c9 0x2940e241bf85e6 0xaa41798265037e 0x7163048848837f) (w 0x2a3b5c3150015 0x1e1e2d487738b56 0x1fca434c3150599 0x125c4004877922a)) (q (w 0x125c40248bf8fea 0x169c342839c9357 0x26c610781788d0b 0x27060d089330a09) (w 0x6840ef85ab0479 0xc7c010423d8016 0x13742f040218642 0x1f3c4cc87e2939b))) (q (q (w 0x1634182860a93c3 0x28260f182d08b1b 0xd8404f809d06b1 0x5521acc6d70856) (w 0x30743ab4a6f98ca 0x2a1640888051006 0x2a3a1b7c36f1065 0x22ac41a4a8f893a)) (q (w 0x1ab2563c821102a 0xadc30686ad93b2 0xb942c482fd062e 0x14424589e907b2) (w 0x2b4c24b86ac95a7 0xb942c48317056e 0x122c02889e907b2 0x276445287f48d5b)))) (q (q (q (w 0x2b1c2a186ad056e 0xb942c482fd062e 0x14445e89e907b2 0x259c3f946ad8916) (w 0x204c40c857d13b2 0x94456386ad103e 0xbf418b810b0696 0xf642c488bd091a)) (q (w 0xadc17289e90a86 0x12c4005448b8916 0x238c30a8b750b13 0x2b1e4e185fc8d5b) (w 0x1fda569c9750ff5 0x1fda56fc82f12fe 0x2c163fd87ff0712 0x2b4a43bc49710ed))) (q (q (w 0x1ffa43bc87712fe 0x21dc3fd87f313be 0xadc4ec848b136a 0x2c561798c8490ef) (w 0x265b280090bed 0x2a2fbc467103d 0xab42294b198272 0xeca229c90505be)) (q (w 0x2c7629d8541079a 0x14fa093c5a9024d 0x6421fcc53b07f2 0x2a593c4d309b2) (w 0x28a2cdc5990b36 0x28e06380c9011a 0x2f62599c4ad0015 0x8b410b4b67821e))))) (q (q (q (q (w 0x11025b8c3450696 0x12ac599487590ea 0x29414d82648957 0x173c65282649667) (w 0xee25e8c2f310b6 0x26cc00543b984c2 0x105a4d9cb47167e 0x2d9e179865f16ce)) (q (w 0x17f2563c2fb158d 0x18025f2c5ff038e 0x4fc25b4c1b85e6 0x128c3c4413f8972) (w 0x17840af84fa8947 0x1144268415f89be 0x228c60d44fb82a6 0xd2c539824f10b6))) (q (q (w 0x30760a982ab05e6 0x2b2260fc4ab1255 0xbd42124ac98496 0x109648c85d885eb) (w 0x1e9217ac2f51145 0x29cc42d4c438a92 0x92c18f834898cb 0x31d62d28c1e98df)) (q (w 0xa0c460812914dd 0x83c31e856e9183 0x1cc61e456f87b2 0x3236190800a987b) (w 0x32343564ca58c2a 0xeda646cacd11c6 0x19b433880650942 0xfaa1dbc3e503a2)))) (q (q (q (w 0xba437b82d10202 0x8e411585d487cb 0x179c19d8c9687d7 0xcee2fd85fd0d1a) (w 0x1ef2214c9110851 0x325e5a586719376 0x112421485a1062a 0x157c4328a17068e)) (q (w 0xcec42d810b0ad6 0x10a6448888d0bca 0xd1c17e8c830c1d 0x1ee424b87b68c1f) (w 0x285c3e2860f194f 0x15ac42d810b10ca 0xcec2af8429111a 0x183e19083468853))) (q (q (w 0x325a214c8850851 0x223415183370bf2 0xcec214855f0bce 0x10a62558614866f) (w 0xcec42d83371261 0x1f3453e8814866f 0x207c3d0878b0fc2 0x17e65f188108677)) (q (w 0x2eb45e883b910cd 0x1542468c588773 0x26ac401448d80b2 0xbcc5e885fc910b) (w 0x21bc1a54931855a 0x26ae2b485cf0d1a 0x17ec53ec465148d 0x27c415183b91356))))))) (q (q (q (q (q (q (w 0x1a321dcc3370a32 0x24c419b4487890e 0x26ae4d187ba9263 0x2f4619b850d1262) (w 0x2d2c4f48b550f65 0x146428687bb17a2 0xcde49883b9066e 0x1ed21dccb4b1345)) (q (w 0x222a19bc3371262 0x17dc4084931832e 0x223c21a892a8bef 0x2dec4e58874886b) (w 0x1bc44638445094e 0x136c3de487580da 0x328c3dd8b4b0bc2 0xc8418f800b168e))) (q (q (w 0x1f0a26dc4350c2a 0x22244df8b4b0cea 0x1ef43dd87bf0f66 0x12bc00589b71372) (w 0x10d43dc84db0962 0x2da221acc8d10ea 0x16bc00544b18706 0x77c58e44db8b5a)) (q (w 0x151c4b341df80da 0x12c603a84b08ceb 0xc4c1698b6f0599 0x12a412949bf83ba) (w 0x1ed25aac075029a 0x1f0c5b4c7b71536 0x13fc0ef8b6f978e 0x13fe05e84410962)))) (q (q (q (w 0x2c38985ab16dd 0x148c27f843b094a 0x17a415b88b7111e 0x324a27fc44516aa) (w 0x17fa106c17d041a 0x10ec4518253067a 0x6840b48c0b03aa 0x5a65aa806d0016)) (q (w 0x8340b484a50961 0x223c45b84ff0a46 0x5a622285e9056e 0x54424883d90bb1) (w 0x133c26383fd067e 0x129420d80bd0882 0x2ecc49741a180ea 0x132c26784210ba2))) (q (q (w 0x111422089cb0252 0x27da0eac337116e 0x2c036893303be 0x75c4fb41df9696) (w 0x77c0be80590766 0x12a400589bf1696 0x14340d0838503aa 0x17a415b8169066e)) (q (w 0x1b422288b7111e 0x34c52387b482d3 0xe820bec169066e 0x1ecc3e281a1892e) (w 0x5f43df87b70f6a 0x5a60b487b9086a 0xa9c054417d8572 0x129c30840a9889a))))) (q (q (q (q (w 0x2a448d804083ab 0x2a60b4806d054e 0x2a2a0ebc32b0015 0x20020efc0571386) (w 0x204441e884312f6 0xcae2338ad2841b 0xcf61c0896d00d9 0xa9c05c890b00d9)) (q (w 0xe1618b8344854f 0x81a1fec86901cd 0x1c1c342422d845a 0x42c105805a886b) (w 0x11361ec83450686 0x12c6140822b183d 0x21aa27fc91f00d9 0x202c3df892708ca))) (q (q (w 0x177c4bb86028ba3 0xbcc2e8826302d6 0x16a43bc45d18f7e 0x182a301cb250016) (w 0xd12342c8491922 0x2052116c34b045a 0xc8460c4707892e 0x26dc30886150b5a)) (q (w 0x1c4e0a88aa08b5b 0x28223bcc2b90f25 0xdba07fc10901fe 0x2cfc60f4109913a) (w 0xdf4225844086df 0x10d62d38434916f 0x21da42fc01310bd 0x10344204877896a)))) (q (q (q (w 0x269c40349339052 0xaea4b6c7f71066 0x24436b42bb8aea 0x127458184b88123) (w 0x272e4ef87e8937f 0x2b6a4fbc1d31805 0x2dc4664a8b8906 0x8ec0154aa18952)) (q (w 0x5441ff812d068e 0x15ac42d886518e2 0x14744e885dd0abe 0xd0a015c2510846) (w 0x2e4a096c31d053e 0x23b409689030252 0x2a6a096c251063a 0x29422b5c7df1692))) (q (q (w 0xf5a569c55502de 0x259c2e583e1043a 0x8430a4b25881a 0x54c1508348967f) (w 0x2dbe4ba87dc96ab 0x1f7c19b87ed08de 0xd4c3f34b7b8fc2 0x1fa43ef88a50a8a)) (q (w 0x2dee3f287dd16f6 0x2dec22488d50f61 0x1fb44d6885496f7 0x1d5438c8bef066e) (w 0x1f8c23384970db2 0x2d2c2f0485584da 0x9b41dc87e49727 0x1fbc3ef885515c2)))))) (q (q (q (q (q (w 0x1f1a1dcc7e116f6 0x17a242ac3b9155a 0x1f1c1518b6f0892 0x1f8c3ef84670772) (w 0x17921dcc7e110aa 0x21563f1817d089e 0xee442a851302f9 0x1f8242ac7e315c2)) (q (w 0x25d43ef885508ce 0xee452787dd0fbe 0x1124289898e8773 0x1ec4016878490ab) (w 0xee43f582911856 0x2a2c5b9498f84da 0x1a0e0a98682955b 0x5125bdc5111669))) (q (q (w 0x4d41404bb39606 0x23cc2c586ca97a3 0x1b2e5ee84aa8b17 0x53430748f39636) (w 0x239c00788588c1f 0x6ee0dd82970622 0x208a0e2c89d0389 0x125c2748829166e)) (q (w 0x1834442842b091e 0x20a25f1cbc301a6 0x2f8c2f8881d1156 0x17825f1cbc301a6) (w 0x3c4304845b0a5e 0xc2c44e8a530c82 0x207441482bd0612 0x1ddc5ef87d91076)))) (q (q (q (w 0x34c2f888b50e7a 0x2894181871481e3 0x125c1df89ad16e6 0x294c24781ff0eae) (w 0xc0c556452f94ee 0x208c3e7878d0a9e 0x17d42978765100a 0x14aa297c8b501a6)) (q (w 0x20ec40e8829092e 0x2f0c5f180f10a5e 0x167403340f181a6 0x143c20c85d28a5f) (w 0x174c1f889a48a9f 0x12ac30b4aad8b3a 0x544127805a97c7 0x300e5be83450686))) (q (q (w 0xa34605c5490f21 0xa343ca4c199886 0x1c3a60ccc190f56 0x307e02c8bbb02ea) (w 0x219c46984371105 0x2e8c21bc8d7183e 0x1eac3ca82930f86 0x220e60c86e10516)) (q (w 0xa4c5d1828b086d 0x220c6058c43193e 0x138a21bcc190dc2 0x123c069889d0a56) (w 0x10144be831d1052 0x14ae21b80411076 0x10dc441c31d0809 0x235e05c8436913b))))) (q (q (q (q (w 0x5fc1ff854f176d 0x150c46b8753116e 0x22742958bc7086e 0x153e5ce84048a57) (w 0x227618c831b0015 0x14ae21b852b0a9d 0x1b8414786811745 0x1f0c3d584370a56)) (q (w 0x235e2a487f88a57 0x14aa5cec5491011 0xae421b4bb7993e 0x1db44fb882c9833) (w 0x296260fc5490aba 0x15244114c5988a2 0x302445b852498e3 0xcd41314c09941e))) (q (q (w 0x58c2a780b91812 0x150c3a9840515f2 0x1b8421b828b178e 0x310c60c8ba3051e) (w 0x1d4a19acbb70a56 0x1b8419a8c09937a 0x310c60c8ba3051e 0xcd62958437176e)) (q (w 0x10de2a4855d0c7d 0x1ba295c84d00d9 0x95c01d406f82e6 0x2ec49c806c8077) (w 0x92c2ea41738706 0x2e5a426c5a10016 0x2c2442649398642 0x3441a24b098b42)))) (q (q (q (w 0x3461558b7d014a 0x20b2048c46f0121 0x283c2de482d8a92 0x305c5ce45bd8baa) (w 0xcf2507c5ef091e 0x2e5e393833d8a1e 0x235a284c76f0a11 0x22744e24b97972e)) (q (w 0x167c2d080bb00da 0x22a464f49c58e4e 0x30664b7806c976f 0x89c21b4c8d938a) (w 0x1294254800a9927 0x33665cd8c8c998b 0x2ede66c80bb176d 0x30b466dc0f3086d))) (q (q (w 0x232430680c7077e 0x310c01a8b8b0722 0x14342888c0b1746 0x2ac0b980b90516) (w 0x2c1448281042a 0x1c9c2f78bb7137a 0x32341c18371172e 0xf8c66d4bb799b2)) (q (w 0xe44063811f077e 0x2e8c62180351716 0xa2c28685111816 0x85405581730172) (w 0x26f400582890502 0xdc45cb87270bde 0x2edc66c8c8d0706 0x6dc585839082e7)))))))))) (q (q (q (q (q (q (w 0x103c6054b0b806a 0xa2c39385431616 0x2ec144817f0506 0x14041b889c5172e) (w 0x2ec144819d1886 0x5ce6468cd902e6 0x186c136843f146d 0x17bc66c817309c6)) (q (w 0x12842474173938a 0x9ac4ac8b9c8513 0xd416f8c0b0556 0x6dc0b584e9193e) (w 0x235c0c281b1043a 0x140650788d68363 0x324a4e2c7270a1e 0x303a507c55b13fe))) (q (q (w 0xc2412a860b0362 0x3bc22e41b195d6 0x2132077c4750bea 0x100c3ab484d955a) (w 0x138c247824b0bae 0x2c2463885ef109a 0x1c9c2d08543138a 0x1c9c4e28910909b)) (q (w 0x283a426c84d0016 0x125c23489ad14a6 0x123c2f781730dc2 0x12da51bc5ef141f) (w 0x174c24984690806 0x28dc2718939091e 0x271439385430bde 0x12b449c4a37909a)))) (q (q (q (w 0xb8407282ce895b 0x163c17e8303181e 0x1db425684e30362 0x93c2a4805b0e62) (w 0x310c19a84230842 0x31c459a85d30baa 0x1c9c2df8543146e 0x17bc0b986e109e6)) (q (w 0x6c64268113138a 0x5342e684210d69 0x127c07c843685c3 0x17d45ce848f0dae) (w 0xc2417084cd08ca 0x18243058c0f0926 0x44c2ad85ef10ae 0x1b840a687270ae6))) (q (q (w 0x1674271884d02e6 0x5ce2f787270362 0x6c42ce8a0f09c5 0x5cc63885ef0e4e) (w 0x6c6255861082e7 0x364dc886d0019 0x123a170c41b1845 0x173646b85ef182e)) (q (w 0x10da426c7271252 0x116c08d83e701de 0x1824306822708ba 0x138c077c46f0ab6) (w 0x1734211845111e6 0x1c9c2a185ef091e 0x46e5ce884d0926 0x2d721f3c1731059))))) (q (q (q (q (w 0xa5c60145cd8846 0x8ec4c086e1193e 0x17542de84210ae6 0xf9c39385430bba) (w 0x8ee0b989af0bde 0x16f620184e90815 0x10c0c985650619 0x182c27b8123086e)) (q (w 0x16f42e985730c12 0x6dc0ac8189030e 0x149411d823f13ba 0x156c2a18387006a) (w 0x302c39385e31212 0x162c6208c430236 0xcd44d784e307ce 0x123a0acc1730bde))) (q (q (w 0x2e742f7809f0dae 0x31044848c1e830f 0x64e0b989af07ce 0x64c14480ef091d) (w 0x46c6058b9d030e 0x26bc27183e70b16 0x1732077c1730bde 0x312c307419384a2)) (q (w 0x1864170800b029a 0x6dc03e8b728477 0x31d4370818904aa 0x2e7436d81870bc2) (w 0x310c19a823b047e 0x156c2a184230326 0xf9c0b989af1212 0x123c08d8c0b0e4e)))) (q (q (q (w 0x1b820c3c5ef01de 0xd40db818918ea 0x8fc1288c43066a 0x302c46b872701de) (w 0xf9c0c385ef0236 0xb5436d8b9c8237 0x46c170800b0c1e 0x17bc0778619091e)) (q (w 0x327a08dc7270a86 0x150c2ec842118aa 0x18242b981590e4e 0x129c271860d05fa) (w 0x46c24988d70bde 0x235c253815904a2 0x3ba0acc11b0e4e 0x46c0ac84230d96))) (q (q (w 0x1622077c7270a86 0x150c5ee811b895e 0x2a1c1a341598e4e 0x46c12585f505aa) (w 0x56420183f10042 0x11a439383e70926 0x3bc63885ef091e 0x21b459f83e682b3)) (q (w 0x12f20acc72702b2 0x3122026c9ad009a 0x27dc1eb847f0d36 0x21c3a7804d093a) (w 0x11fc07a85f4809b 0x1db40268b0313ee 0x1c9c2df85490aba 0x1d3c1c389090ab6)))))) (q (q (q (q (w 0x17bc0ac84e307ce 0x26bc62080ef18e2 0x1b2026c3e702e6 0x56614f80ef9236) (w 0x2e8a026c04d0a01 0x17bc393804d001a 0x31c45708c9e830f 0x61c271848f092e)) (q (w 0x61e2f7804d1746 0x1345d188cf0e4d 0x185211dc5010bde 0xc4414041d783ae) (w 0x1efc2a88b688513 0xf9e5ba842885c3 0x1f2a1acc46f06b1 0x1af441d443792f6))) (q (q (w 0x5fc093448f9082 0x8b413144e384fa 0x2bc4639450185e6 0x2d541a28209042e) (w 0x82618e82a102a6 0x17c410bc4450d45 0x152622288250aa2 0x1fea2b2c42b1509)) (q (w 0x10343ab458993be 0x16242b28c8b0b7b 0x112422282170a92 0x17761b2880a8b9b) (w 0x15242c485650b9a 0x15262248445042e 0x159622285ef1229 0x15262a484490fe6)))) (q (q (w 0x1f3c4158a5d10ad 0x173664888328b13 0x20ea35ec96311f9 0x1b2e41988410aea) (w 0x212370c44911a9 0x20d443a881513be 0x144c3658bdb0aea 0x2144ef88168e4f)) (q (w 0x2f6c393883d10ea 0x2522042c5130d96 0x1b843df47278ae6 0x2bcc4174085810a) (w 0x210c03383b9106e 0x1c9c3ea857317b6 0x393cbdb1086 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6693504686254801415542853827993619),(3,163425616602532670644250787844),(4,139103993340085),(5,13825851550),(6,17114800369),(7,10470252695),(8,145138219417609),(12,6936818014670608367707),(13,1062978720179380399),(14,1139515171880239264),(15,1810629),(16,140201558532199),(21,9335137992515777953961),(22,110513066680473),(23,1368229),(24,1630370),(27,12396644407632502292552),(28,145140367032329),(29,7181099043),(30,11275534473),(31,13423018121),(32,13423149193),(38,128651250049133),(39,139104127639741),(40,12550742100),(41,533581528908804446162518715500812413566982),(45,13691617436),(50,14942214005766452543494),(51,17114710203),(52,140200014897321),(53,62129789821008),(54,162),(55,72846303856305310170136739),(56,131957099544612),(60,4685725226541284319257),(61,2555858464789129534723152861593606),(66,76171514195262914430574703),(67,8523669551),(68,1148550411903099087),(69,127006345191593),(72,4612095892724333543428),(74,2066265037430329606163),(80,1148479484744908854),(81,83418980858632969457442824),(83,10470228117),(84,136902620930228),(88,151098332143503642042877495923767377002502),(89,1252030385236402194),(90,927842140230459543),(94,100066162573463),(97,72846451614928575588163759),(104,61661895242364132858732680),(105,16913268829),(109,15121510078609214046209153087049875460),(110,139653010587707),(111,127961291654912967065942293135012451631108),(119,101167352062105),(120,9372081025208443912344),(125,5704810525),(127,1058448727709327517),(131,2576106208444534676650056919220230),(132,9372081028507380973665),(134,16979828885),(138,252231819058225183),(141,17114587310),(142,85232664893609171287769109),(143,283757564930498568),(147,129208120107174),(150,77077913339983071884419224),(151,819754098429468729),(152,12819071131),(154,8560329686730864517286),(155,1076482920313839767),(159,18777313066954025293598654321611816964),(161,188180185373013794954013704196),(162,1297089471455674396),(165,8302034753246343717017),(170,1008894837821505688),(172,12282306713),(175,6912786467),(180,136902620905624),(184,1315075283132653602),(185,128658363621485),(188,94569275629730),(189,9187564039926034366633),(190,16711745716),(192,1139539913106489500),(193,12027741046407094935587),(195,128651249950815),(198,62129319632943),(199,10846928735012546469922),(200,10847144907794660253730),(201,1085497267669508265),(202,104465954169001),(205,8560329682881969725576),(207,1148518522038804630),(208,4685981954812540526665),(211,819750800968704162),(212,1035923583082487970),(213,1035932929870848162),(216,140203706294446),(221,12550856885),(223,16980025513),(226,1144052852139606113),(227,130307162087580),(228,1144052859925217364),(233,8389451853),(234,17114710241),(235,1148539964596117678),(237,1139539911093215405),(239,9335133493865227919517),(244,14315182367881767813124),(246,1139541013624758459),(249,68727060734029),(252,62129789599789),(256,1080961229026320552),(257,1053937981793280162),(258,76473192175760924386541722),(259,1080961229026295973),(260,9408920465209780666521),(262,1144046262452551806),(265,8707723493685574607012),(267,136903761305693),(268,252231819058356271),(269,68725181472797),(271,571987942693027871),(274,14315177848892333588552),(275,8523595823),(278,8855283933276875825312),(281,17114685671),(285,15704498285),(286,71032915225967506482290846),(289,1369121227842879528),(290,1369155862660481064),(291,1008906380612722742),(292,9408924972659376513193),(297,72543851211628798138712224),(303,69826572116015),(307,99517681926292),(312,53880298070055),(313,436900847076155469),(316,69826572542026),(319,571989591960371222),(323,68726658138189),(324,102816686727334),(338,136904701305001),(339,136904701304985),(343,76473229051235223052034201),(345,139104932552885),(348,2039961),(349,508966138702258218),(354,1067456478129332397),(356,571990141984759834),(368,16107602045),(371,1144042955796766823),(373,819754099503063110),(374,139104395993275),(378,9335137992517120098464),(380,139104395993269),(384,118477608298068373619736582),(390,193137688850243785514731831302),(404,140203907309743),(405,8855337936885220335701),(407,1148531167496429742),(409,105015508500628),(410,1135035760232996921),(411,16980582641),(413,76775275885572456512159834),(414,132506654941367),(424,4631060530),(425,17114800363),(428,20771033343885114014319792850777194500),(429,4899495972),(432,68725181620297),(436,2190737947072354134568794595860508),(437,37782326401668583969128452),(438,1044953874296258696),(439,140203504967863),(441,1148541614803321040),(442,1121528812863398057),(443,1468216364308684866),(444,1468229558850879559),(445,1468229558850871362),(447,1085498367583838409),(450,1148521271623352480),(452,69827377897575),(454,46734613487686),(455,831929559864841930209755471897),(458,131957099831356),(459,9298240005711365685316),(462,1148547113099509926),(463,8633895943756363407414),(464,4169401061505367711817),(475,172879228499638258845803380607088704225286),(476,16711630906),(482,6577430605),(484,1135017065582338117),(487,9298212981914779746415),(491,14351918195407746891782),(494,62129789739085),(495,970578844264804520998457384985),(496,62129655504975),(497,8523489359),(498,1139513522210029732),(499,140203236532414),(501,1085497268139057319),(503,123159329726664),(506,1040445327000658083),(508,129758144356522),(509,1135017063367745556),(510,846779545692635291),(514,104465887043737),(516,436900846606327881),(517,360328106927792153),(519,12282224793),(520,831929559901816493596499083336),(521,12396716473473078771788),(523,139103993036956),(530,8892393607401084805182),(531,53880298102827),(532,140202833592494),(538,9408897950511454011578),(539,819717261769646134),(543,1148544913539260591),(550,1067474620473901240),(553,1121499123700531352),(554,1121523314298650777),(559,139104060407995),(561,38387195238942857802940422),(578,1947341606001797778061369811271684),(579,139103322218685),(581,1121519467350155433),(582,139104395985069),(583,9298240005711567224874),(593,109961363890200),(597,140202833862830),(598,1148550411634614431),(600,9408852891973983854769),(608,139100368937117),(621,140203773485214),(624,7181197362),(625,71032915230400729311535126),(637,1013430876397707417),(639,129205368488123),(640,9335133466374819872928),(644,71939646596765414036332702),(661,127558852591785),(662,117572721930475793989894150),(663,140203907670203),(664,90069069184355891866329122),(676,1144051210657669245),(677,7181344845),(679,113261980065945),(689,1085498367852478637),(690,1121515612616212553),(691,14462675240287337824262),(693,1080966173539655738),(694,139104127639708),(695,9298244510966770606236),(696,138554573168797),(703,117270416697590948431003652),(706,9371999958214516793416),(708,76775645036649803500224571),(709,69825901379663),(710,69825901060143),(711,2576143350272859703850055873200134),(712,1080992560879296596),(717,132507192090782),(720,132507192058014),(722,140203907276975),(726,140204444573918),(730,8523287544602980450359),(731,8389492833),(732,103912238178389),(734,4686036006804564697161),(742,9372081028507380973679),(744,1139542659469017139),(750,131948912123973),(763,139646433239133),(764,1144016572147990591),(769,8671014676764122488990),(775,1148541612655509663),(780,140203907596463),(782,14351864145614343290884),(783,1071985916615409820),(784,14499438098204019703812),(785,1769969080590188548),(786,14647012050793696116740),(787,14794631044877875544068),(788,15089787958356128956422),(790,3252489),(791,3318025),(792,14315015698961427202052),(793,188181697009966716149051817988),(794,14610163604140780027908),(795,9372067512751770787925),(796,14942204997467551956996),(797,2285845),(798,132507057873052),(799,579387977797812130688010534940),(800,14610172612439680614406),(801,3219749),(802,3219755),(803,7248076835),(804,3219787),(805,3252501),(806,136904298799273),(808,136355146301539),(810,3186971),(811,3219739),(815,16980467932),(816,188180185631299740482142339076),(817,3285297),(819,3252519),(821,3285319),(824,15704948786),(826,4612194985665601740873),(832,16711590041),(833,1085491218006483097),(834,9372081028500267262014),(835,3187015),(837,3252551),(838,16980213949),(839,1927017100693637863179502787624964),(840,3187019),(841,819750800968704165),(843,140203907670217),(848,314474553079723567647203311620),(849,15033409629),(850,237713202851774099552966148102),(851,7181131831),(852,139646433468509),(854,17114652862),(855,1085496718316200105),(856,59380205264969),(857,828759099197857900),(858,918837140133249183),(859,8892402629447505420493),(860,14832607357),(861,1144052852273807452),(862,1144037459111157873),(863,12080996517),(865,828761848447000728),(866,314465787518850522659967598598),(867,139100771770522),(869,9298240005718479437935),(871,9150665994297548857451),(873,138553498181705),(875,68725584338964),(877,68725584339004),(878,136904701288617),(880,16711753909),(882,139100369002644),(884,6174711875),(886,136905372786869),(888,17114603679),(890,2190755275814498921681595431780358),(891,1139513522209980564),(893,8855256894083771007033),(895,831929559901820997195992203296),(897,1139540462862295221),(898,1008906378330939446),(899,1035897740129476703),(901,2292152470062705267505270049783812),(903,828761848514101400),(905,72543851202621598749753501),(907,12148088997),(909,136352864600133),(911,9371981917425580884038),(913,123156108107928),(915,9187559541276222029935),(917,7248633924),(919,1144052859521712196),(921,8855491099960185708638),(923,15905824828),(925,1135035763991068765),(927,69826169856038),(929,9371765728147974070329),(931,11476992165),(933,140200014946470),(935,69825901371471),(937,100617462005913),(941,1008916274136973397),(943,571989592027619366),(945,113261375897690),(947,265743168031735830),(949,113262516986030),(951,113262516822174),(953,1076489519061647518),(956,136905304703000),(958,102266125508775),(959,819747501359702073),(963,131407411994782),(973,7379206589574336446554),(1061,7527086826525925015688),(1063,14462598659850004201478),(1064,1135030263614251062),(1065,2089281327771555914135819929124868),(1066,136904701452471),(1067,69826370822199),(1068,104466155479194),(1069,139104396091548),(1070,6577152035),(1071,1541626556400713137611967782060038),(1072,62129588461606),(1073,14499483139698522718212),(1074,1067481769648562348),(1075,101167217803416),(1076,103366643761311),(1077,9999974485),(1078,17114734799),(1079,139104395690145),(1080,16980222155),(1081,8892402629444485013660),(1082,17114800353),(1083,616566682013139716380142829653),(1084,62129789820970),(1085,1071985917487964323),(1086,7248601124),(1087,53881774612516),(1088,16980476085),(1089,140200014946457),(1090,123153825914964),(1091,1148541613997891744),(1092,7181492274),(1093,127007083274406),(1094,16712007861),(1095,16711876791),(1096,16712007863),(1097,6912770084),(1098,843781),(1099,1884165),(1100,68725987041340),(1101,69826572509246),(1102,13825990839),(1103,508960089911664648),(1104,824258248953872534),(1105,139103322218668),(1106,59380540809289),(1107,1085470876437389472),(1108,104465887043734),(1109,69825498669118),(1110,140200283381914),(1111,16712007881),(1112,14966317118),(1113,696325),(1114,5),(1115,999912930219860118),(1116,140203907670206),(1117,16712081577),(1118,16711999657),(1119,9371954905718522077256),(1120,76472823087755413731844248),(1121,1071983718196175011),(1122,68727060881444),(1123,17114603710),(1124,8523472958),(1125,1121515067961417897),(1126,1040455223880523926),(1127,16712081609),(1128,8892344075504718553248),(1129,94569275646117),(1130,16711876789),(1132,572015982655692862),(1133,62129789821002),(1134,1040432131384615062),(1135,69825901084719),(1136,572019281996030043),(1137,17114652879),(1138,1071984270166646953),(1139,102816686727318),(1140,69826572509222),(1141,6912786470),(1142,140200014946454),(1143,1139543209426747568),(1144,9335137996364337193136),(1146,69826572509278),(1147,16980345013),(1148,1121523865061089461),(1149,16980467937),(1150,8389533788),(1151,508960090515644448),(1152,102816686710948),(1153,1085471975949017248),(1154,136901748498596),(1155,71939646596686239668559922),(1157,1040432681274597526),(1158,7527100343922078220436),(1159,16040058974),(1160,132506722296015),(1161,76775275867520120086290486),(1162,138553498222665),(1163,1013420429359358105),(1164,16040058942),(1166,138554573062240),(1167,1058450378654703779),(1168,1085471976418902185),(1169,1085491220020134095),(1170,569483248557709473859642834972),(1171,139100570427540),(1172,1085491220154228889),(1173,17114579127),(1174,9408924972659309617328),(1175,103365905473687),(1176,127007083274403),(1177,9298240000213807407177),(1178,1058448727709048926),(1179,104465886994601),(1181,70126220762173494508462216),(1182,8560329682332281020552),(1183,68727060914268),(1184,8389484636),(1185,792721503871156285),(1186,68726725288021),(1187,23575750731575332442406918),(1189,131957100355709),(1190,7584178244),(1191,68726725288027),(1192,6577152055),(1193,68726658179163),(1194,8389484604),(1195,139100570427556),(1196,9999917124),(1197,56629546901545),(1198,139100368961684),(1199,68726054035529),(1200,846777347407741088),(1202,508966138030923824),(1203,508967238280945737),(1204,7584178212),(1205,69826572542046),(1206,9298194951022656143458),(1207,1071983718196240547),(1208,136904768397481),(1209,12818833502),(1210,6174711881),(1211,15905603620),(1212,12684599388),(1213,62129588314185),(1214,123707340300424),(1215,508960090515800137),(1217,60480052191273),(1218,136904768561336),(1219,72846562218805979616288841),(1220,17114316911),(1221,17114710079),(1222,104465953955995),(1223,905325783575633975),(1224,1085498366040080493),(1225,188186834760201105790816354310),(1226,14832083004),(1227,62129588420644),(1228,69825297080375),(1229,69826169856094),(1230,14647012062340782800900),(1231,7379508339545664561222),(1232,4464440851153048338457),(1233,843826),(1234,140203907670238),(1235,563012082405646409),(1236,563012082741190729),(1237,15436513330),(1238,68725987065885),(1239,15705358435),(1240,130303403532450),(1241,17114685623),(1242,16980345019),(1243,17114685615),(1244,17114734767),(1245,876594),(1246,15503646887),(1247,69825498677279),(1248,1044962118888358051),(1249,131957302050973),(1251,1040435979809628329),(1252,130857655681133),(1253,8855274893637262729274),(1254,6912761906),(1255,7382818854),(1256,1085498367181136041),(1257,131949784834132),(1258,69826371133531),(1259,828761845627846741),(1260,136902688047273),(1261,12684599404),(1262,4464440855001540362265),(1263,68727060832347),(1264,8264979114616651776094),(1265,855787295844130979),(1266,594268649770218756552393007264),(1267,75264155522557266600722584),(1268,16980476091),(1269,123153826037844),(1270,616563961782525696614031417438),(1271,130857387499689),(1272,16711606425),(1273,16711950520),(1274,1085498367650930864),(1275,21104029989325219710870354255985819652),(1276,68727060914236),(1277,4685981961960171184183),(1278,69825498406943),(1279,69825498374175),(1280,499930348655099951),(1281,8781690632659420176586),(1282,855785096082333804),(1283,279255616248537126),(1284,1058449279075770522),(1285,819754099503210553),(1286,752135226389880882),(1288,846777896827855001),(1289,884741),(1290,139104396075196),(1291,15906611389),(1292,6174711885),(1293,6510256205),(1294,2576175533993503016814243766910980),(1295,136904701649097),(1296,1148547113166889161),(1297,136905372786872),(1298,21103076649220553042591711637287256068),(1299,572019282264465499),(1300,1085497268138532945),(1301,571989592027619350),(1302,53332421550100),(1303,572015983460802601),(1304,104465954168985),(1305,1148594558451811162241908863297452767048679428),(1306,1085498367919390893),(1308,53332421550153),(1309,572019281995718711),(1310,118780540864369113610452996),(1311,8855473106448706035808),(1312,572019282264154167),(1313,1085496718383702214),(1314,6107603021),(1315,109963243126869),(1316,109963243069509),(1317,3468402267055121195059),(1318,2693476862731758125081),(1319,16711999689),(1320,59379332751396),(1321,69825498677327),(1322,30789077336081),(1323,5704851476),(1324,8892344074404938457248),(1325,1044962120968954014),(1327,130857387499686),(1328,132507124949193),(1329,9298194909239335002148),(1330,46734143701000),(1331,69826572542014),(1332,1144046262452387951),(1333,1080990366486749295),(1334,15704948835),(1335,8264970106869923430552),(1336,8389091373),(1337,12147990681),(1338,68726389317673),(1339,6510313489),(1340,900763910636969992),(1341,900829332249911304),(1342,121509458116693),(1343,91882531750321765860360232),(1344,855785096552505507),(1345,98531217817232168666587205),(1348,68727060521005),(1349,68725181227033),(1350,68725986779165),(1351,172884213875423353045034717900634402635780),(1352,69826572066863),(1353,572009384780570632),(1354,50033483948105),(1355,100617462005910),(1356,69826572148783),(1357,68726725238869),(1358,7584202769),(1359,14315105791298295660616),(1360,1040455222470893721),(1361,382846105198862361),(1362,139104395952309),(1363,68727060693040),(1364,8389533713),(1365,1135039058767880232),(1367,1013414382380974233),(1368,8892344074404938490016),(1369,69826572410959),(1370,13422329873),(1371,1085496718383702182),(1372,69825901322319),(1373,6577119251),(1374,927841590474686518),(1375,67708000215087108846911646),(1376,1121500773102297254),(1377,100065961246871),(1378,102816485245081),(1379,1139542662825025693),(1380,1085468677548400800),(1381,995398884292640925),(1382,17114652847),(1383,138554371817629),(1384,68725986992188),(1385,508953492036362281),(1386,1724175665335251888982071854546948),(1387,140203505017022),(1388,1486237360290619461),(1389,50583239368729),(1390,1751954682080706564),(1391,72544035579927663953559644),(1392,16711950517),(1393,59929558425650),(1394,132506923622601),(1395,1139542662825377973),(1396,1135017065582395477),(1397,571987942693027887),(1398,69826572460111),(1399,14831755284),(1400,1080995314088116392),(1402,22971841336687916407193604),(1403,104466155479210),(1404,1035932928931324066),(1405,139100973129898),(1406,140204712616106),(1407,102816686727321),(1408,12550856857),(1409,8523096095),(1410,9298240003517442941000),(1411,3800358079344857653273),(1414,69826169856062),(1415,68725584339012),(1416,69825095778335),(1417,68725584134173),(1418,9334881263140848967753),(1419,127006143865001),(1420,122609372487854),(1421,1013431976446263449),(1422,130857655976106),(1423,1139541013625012405),(1424,17114579103),(1425,140203236180022),(1426,7890137142913954516684994110423046),(1427,1324112719359836199),(1428,1121523315305259177),(1429,8486331036854419472534),(1430,76775423657685629755785274),(1431,8855513644349823500479),(1432,1139515171880214698),(1433,846777347407585433),(1434,1085498367919587497),(1435,8389484580),(1436,68726725238861),(1437,8389402701),(1438,1787944446839660562),(1440,846776246755098776),(1441,68727060783189),(1442,7248601156),(1443,17114685647),(1444,1080966173539803194),(1445,102266796671027),(1446,21103766325435267874738477549570097158),(1447,140201558532276),(1448,68726658179157),(1449,1071984270166646959),(1451,8892389113150460780705),(1452,1144052859925217460),(1453,139653010636980),(1455,1053968768722526319),(1456,1148544913472151727),(1457,140202632421583),(1458,139103993299125),(1459,139104932946101),(1461,9408767323580996501654),(1462,1148554259388022904),(1463,900822186230194234),(1464,8855283933277144285344),(1465,32946032764349313848573956),(1466,140203236245679),(1467,1139510223138218132),(1468,105011884073051),(1469,1085498367919579305),(1470,13691756725),(1471,562999986905235482),(1472,112162334146713),(1473,17114710175),(1474,995399983871516829),(1475,103366643876015),(1476,1148549312122437783),(1477,4464440851152175808532),(1478,15905644612),(1479,1148547112495603902),(1480,70125667467947571359842456),(1481,102266796671074),(1482,9408879909722786128030),(1484,1076489519061254295),(1485,127006949236919),(1487,1008894837821472917),(1488,1085497266528575663),(1489,1135043461243666541),(1490,103366643867802),(1491,12282282143),(1492,8892371083904719020190),(1493,9372081028507381792864),(1494,139100503318676),(1495,3579082712253777256456),(1496,1135039063197188164),(1497,1297106518113787932),(1498,1135039063197188132),(1500,103366375415972),(1501,112162468438180),(1502,508965588677615657),(1503,60480321019942),(1504,9372081028507381481530),(1505,1144052859522515070),(1506,9372081028507381448758),(1507,138554573144173),(1508,7600900822769125843102),(1509,112162334081172),(1510,1144028117624897718),(1511,103366375415956),(1512,1044962119492493478),(1513,76775497467182671778463902),(1514,121508182917277),(1515,4464575970687882510377),(1516,136901815607444),(1517,1080992568865448047),(1519,9297996782744386895935),(1520,1085497268072218799),(1521,1148548761964232878),(1522,139103254839452),(1523,8781713157804248031390),(1524,103366442475680),(1525,72846082639502610794053768),(1526,8486340043501166444638),(1527,8855473085561676226654),(1528,1135039062929571942),(1529,1116992771199557683),(1530,1148550411903025342),(1531,8302039250797919174832),(1532,563012083211132976),(1533,1135030263882686522),(1534,103366241058837),(1535,6715425583129563029602),(1536,1040435979876753583),(1537,8892344065607100465333),(1538,1040444774828761246),(1539,127008559980710),(1540,127005875413145),(1542,819721658272522281),(1544,138554169589859),(1545,1085470876840091808),(1546,8892393620597171101872),(1547,68725584339017),(1548,130857387475127),(1549,139104060407989),(1550,1139543211976859801),(1552,123709957996697),(1553,9408924974858400030896),(1554,8892402604704668139686),(1555,1008916276083138632),(1556,1080992568865447998),(1557,6863008542919232012345),(1558,427872753006354440),(1559,810731503931039785),(1560,56826228893425309376782393),(1561,1135039062526607418),(1562,927842690590482582),(1563,8892380105950266581173),(1564,1085491220154384585),(1565,104465887043750),(1566,8892339551011886981272),(1567,68726054101069),(1570,905332938790838430),(1571,436899746759024669),(1574,104465887043623),(1575,139102986535093),(1576,1013413282600845465),(1577,1013413282063917209),(1578,1085479673134489769),(1579,8389410861),(1580,8892344074403931488409),(1581,103366643802266),(1582,11208081511),(1583,1013431975909335200),(1584,117571651816631147593515012),(1585,1080992565644075062),(1586,1139543212782166169),(1587,9298194910891220017246),(1588,1080992568865972351),(1589,126456052408487),(1590,59929088270356),(1591,1148550408480088224),(1593,140203705950383),(1594,140203907621047),(1595,846776247090700436),(1596,140203706269879),(1597,1080995317913796767),(1598,15436513379),(1599,1148554258247311480),(1600,1144042963648503892),(1601,1144042963649069167),(1602,6936804533558607257673),(1603,136904298799285),(1604,72542264548395144662835303),(1605,139651399532613),(1607,131957100281965),(1610,113261980008599),(1611,128655344189620),(1612,1144024264971354197),(1613,846777897162866773),(1614,10403119253),(1616,11073806404),(1617,17114579131),(1618,140202632396974),(1619,123157382946911),(1620,76775644550206612616945737),(1621,127558852665510),(1622,1080992561953103956),(1623,9372026984762365821119),(1624,846779545894019226),(1625,8855491107653075984456),(1626,131957100445876),(1627,127558852419759),(1628,508966138702258256),(1629,140203504943279),(1630,53332622811205),(1631,1769938845497073698),(1632,128658295971895),(1633,6198601461356846284855),(1634,15101321390),(1635,9334894773939731079241),(1636,508967238280519721),(1637,9298212923639522451494),(1638,819750801170038951),(1639,6912696375),(1640,138554571980884),(1641,140203236507823),(1642,140202632241335),(1643,15033409596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467024,get4 s2467024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5e3fb85750ff1 0x1642416c9af12d9 0x1b2c4d7882d134e 0x1c9e04287270eae) (w 0x2042173c2e71069 0x214400884312f6 0x1fec2ee872a8eaf 0x2f1c04287570aee)) (q (w 0x1776566811a810b 0x21439385730c22 0x23f42378808810b 0x21441d8837102e) (w 0x20043588810810b 0xb9c26a85450a26 0x29ba393c83d1086 0x1d5e46085010636))) (q (q (w 0x184c308831f0235 0x1c9e3938573105b 0x18d2426c87515cd 0x1894215809f08da) (w 0x10bc26b84d9013a 0x1e441b285e115a6 0x1db440b87a50ff2 0x26ec41b87310dde)) (q (w 0x2f6c28985150572 0x2c52377c727195a 0x9543e98791853a 0x21453482b30772) (w 0x2f6c28987f90bbe 0x1f52460c7270c0a 0x144c65985770f22 0xee412a85df17b6)))) (q (q (q (w 0x2143028a690566 0x23043938cad0dde 0x2163938cad0dde 0xace40c8577102d) (w 0x1814042888d14d1 0x9042ac89648ddf 0x1c9e15689848ab3 0x1e46042888d0f7d)) (q (w 0x140c28283831809 0x20b417348c180da 0xb9e3c886ef0ae6 0x2e0c47184390a11) (w 0x8342f286110c26 0x21452786ef0ae6 0x2b843e2408585ce 0x4ac2608154841b))) (q (q (w 0xab417983430696 0xc94191800a82ab 0x53435a42e7859a 0x20442fb89748647) (w 0x836400820d1056 0x832192c6bd1091 0xc94421420d8dc2 0x83610687c4864b)) (q (w 0x10e640c84971049 0x2f92260c89d13cd 0x14261798b67158e 0x2eac06989d70211) (w 0x1c9c28985090392 0x322084cc87055a 0xa0a35ac0f501f2 0x47205acc01016a))))) (q (q (q (q (w 0x18d432d8625069e 0x15ec0e8411d8c4e 0x18941a788db0a6e 0x135431c86350cda) (w 0x18e626c885c8a6f 0x267413182970fb5 0x18d42f086fd0e82 0x13b40b5877b0dfa)) (q (w 0x20441af87c505e6 0xaa4131465b89d6 0x5ac32d816f0f5a 0xc943e282f309da) (w 0x964056827a8cb7 0x1f143128bbb0fb6 0x90c0b68293035e 0x251c32080650ce6))) (q (q (w 0x172c1f08119043a 0xeec1ee8cbd097e 0x12c1da83c106ba 0x1dec37e87410cb6) (w 0x13b40b584eb1056 0x207a025c843108e 0xaac131411988d6 0x1e5c56d8810835f)) (q (w 0x1f1419282f3035e 0x13b40b5804b0232 0x150c440404b9056 0x876192804b0233) (w 0x17dc415435d8f8a 0x28042038592876b 0x12fa1eec5c50b96 0x3041878301080e)))) (q (q (q (w 0xe413d8277175e 0xf7410c8241164e 0x199433f86ab06ca 0x10ac5718ad50c56) (w 0x177c26c8add0c46 0x1dec37e874106ba 0x211c14888431056 0x13cc408809d013e)) (q (w 0x306408842d0a52 0x8662038495096d 0xc063ed828f0f59 0xc3e3a98af91461) (w 0x15602c80550921 0x31441a48a171741 0x1d821aec24b02a6 0x26dc0d843dd88de))) (q (q (w 0xb1a0d8c6f10b36 0xb1e29e81cb1316 0x2a203cc6f0955 0x12465a3846b8de2) (w 0x12422c9c5a703a9 0x2c6a248c4a71976 0xaac62845f78836 0x19fe37f84b88cb7)) (q (w 0xb6416b86390cc1 0x90a355c5f310fa 0x2e6414246bd9522 0xaac3a246ef8a16) (w 0x172c3b846ff8192 0x295c3ac850f0e4f 0x1d7463680810106 0x1dda3c8c09b14aa)))))) (q (q (q (q (q (w 0x20404182f3154e 0x143c53d850a905b 0x235e03e80830b2a 0x235c3b8882d04d1) (w 0x29540bf816b0f22 0x20403e874d036e 0x20b605d8b988f23 0x20c2868aa70ee1)) (q (w 0xf743ae48d78102 0x26f460343dd8be2 0x30dc5648b1b0016 0x54c1ee85510ee2) (w 0xd941c943dd881e 0x11443ac875d081f 0x1d143a8874d07ba 0x235c3ba8293051e))) (q (q (w 0x1e44145807d0106 0x11a43b043dd8eee 0x23ce3b28a7711af 0x22021eec3dd0eee) (w 0xa343a28a730ada 0x2f940878b1e9213 0x1d441798881175a 0xf743c8874d1212)) (q (w 0x2ad21eec3dd11f6 0x28523c8c75906ca 0x174c1e389098d1a 0xf742ca855f0a72) (w 0x172c08c874c878f 0xf1c3b880810106 0x246e4c6800e878f 0x24e63b2821714ed)))) (q (q (q (w 0x1d641bf889d0689 0x234c0a8828b1862 0x2df402d81b70722 0x1adc0bf83710ac6) (w 0x1dc42ca8ab71486 0x20403e80831552 0x6b4446877511e6 0x1d341e3877707ba)) (q (w 0xf1e2e4877086ff 0x1dda1eec23b0be1 0x8ec2f9456392ba 0x158c1bf826905aa) (w 0x1ade14589568ac7 0x3243a282f3035d 0x158c04d807d00fe 0xa2c37f41af8d6e))) (q (q (w 0x98c04d807d00fe 0x158c31f895505aa 0x10c1bf81af0eee 0x11c02e805f00c2) (w 0x15142e341af808a 0x6be0d7874c8ac7 0xa343a684c10ea1 0xe443ac84550e8a)) (q (w 0x20c2838cab06e2 0x5fc14581ad00fa 0x5ac040807d0366 0x2142b141b3835e) (w 0x20c0d9850d0ee2 0x1741bf863f0102 0x184023805f0086 0x6bc0b58a55008a))))) (q (q (q (q (w 0xdfc59b863e8367 0x18402181af02d6 0x114023805d00be 0x1d94516875c851b) (w 0x2eb460e809b0ec2 0xa3c14987510e8a 0x1dd40d7816b14aa 0x1d3414687770366)) (q (w 0x6cc4cb87708367 0x18fc0d7816b09aa 0x17c021805d06fe 0x6be0228061008e) (w 0x24e20d9ca770ec9 0xa363a688d515c2 0x1d321bfcaa90ee1 0x2a7222ac44f11aa))) (q (q (w 0x1ddc19b87710afa 0x11c0d78925051a 0x17c02280610086 0x2a743b844c180ba) (w 0x158e1468777066e 0x124c3ae84670975 0x20c2b185730c22 0x1d8422a876500fe)) (q (w 0x1d9222ac4c10ef6 0x11543ac88751472 0x158a22ac75d0ec2 0x249422a877b0afa) (w 0x1840218047035e 0x1dc402e805f008a 0xa361468777066e 0x5fc0c4874b0ea1)))) (q (q (q (w 0x2494040807d036e 0x1840218047035e 0x1dec02e805f008a 0x220c3a244558e9a) (w 0x115414782930ea2 0x1dec14687750e9a 0x12ee1798bb888ab 0x1d440bf87530e99)) (q (w 0x20403e81b70312 0x10c02381af124a 0x17402f804500c2 0x2ac54b874c8983) (w 0x1d440bf807f018e 0x20403e81b70312 0x10c02381af124a 0x17402f804500c2))) (q (q (w 0x17da0dbc4c10e8a 0x15f44798771088e 0x1ddc306860b0926 0xc3c17e81630d6e) (w 0x6b43a984050a9e 0x10c02381af124a 0x17402f804500c2 0x1d443a6828b08aa)) (q (w 0x6dc1498745051e 0x24a20d7c28d0eea 0xbd452c41b78926 0x11563c8875c851b) (w 0x23941b8851714f1 0x15f43b4819d0a16 0x6bc3a4807d0106 0x1a45f144c18ae6))))))) (q (q (q (q (q (q (w 0x13043bd4069863a 0x6bc3a4857300d2 0x54442d8c1a80d3 0xbcc0bb89611146) (w 0x11520bbc2510976 0x1a43b8857313a2 0x1762034c1af0e92 0xd0c21082d50e6e)) (q (w 0x1a430582fd1806 0x1dec0bb877704a2 0x13060d7874918ea 0xb542cd81870be5) (w 0xbf44818343029a 0x61e128860b0c12 0x5dc3bd87770982 0x1a40d7874918ea))) (q (q (w 0x20c3a68069078e 0x1db2034c28b0102 0x172c3bb854511f6 0x1dc404080831552) (w 0x13341ec8c2282ef 0x31bc19084ab0016 0xf6421243c78842 0x109445884cc884b)) (q (w 0x2df421083c70ef6 0x944341865b05fa 0x1d343a2815302ee 0x1d2403487510522) (w 0x1152034c28b035e 0x6bc3a48177805a 0xd2c18d8b9e8983 0x9445d682f31242)))) (q (q (q (w 0x235c03481b28ac7 0x1d442b187770eca 0x1a426087450522 0x1d340d787490516) (w 0x17f42a185ca80d3 0x1a43b880810106 0x6cc179874c8367 0x1a6034837e8367)) (q (w 0x1a603481b30eed 0x6ce03e8083081d 0x13ba1bfc71710cd 0xddc002834d02e2) (w 0x190c311866b11d6 0x2284327865302fe 0x9b438086c10166 0x1d2405588dd124a))) (q (q (w 0x1840218047035e 0x23402e805f008a 0x1fc1c380c9018e 0x5c63a2806900fa) (w 0x28c046863b0165 0x1d640d980c9018e 0x17403f804302e2 0x1d14136806900fa)) (q (w 0x1d340d7874902ee 0x23615a8aae80fb 0x64c01585690d19 0x281c27a85e08167) (w 0xc0c12a806910ae 0xd1a064c07d0ea2 0x944437892d0042 0x17f42a187270a3a))))) (q (q (q (q (w 0x20404180c90ef6 0x1db2064c1af0e92 0x15f42ba877b058e 0x172c54e85430ae6) (w 0x1d4412a80810106 0x216c60a417180fa 0x5c43b8851d04a2 0xbdc0d7874910e2)) (q (w 0x32606482d50d1a 0x15cc2cb88570ef5 0x21f42a1804d166a 0x1d3415481c302d6) (w 0x1d24128807d0ea2 0x2aa43b8851d035e 0x6bc3a480c90eee 0x150c0c988f2809b))) (q (q (w 0xaa40e1816b10fa 0x6bc3a482510a3a 0x23dc3a640c98e9a 0xac3b284bf08ca) (w 0x20c064877705ca 0x1d540d7874900fe 0x19c3bd402b809a 0x1dc42e485730afa)) (q (w 0x20c02687550056 0x285c266402b8102 0x168c005814d0c1e 0x12ac4e8819304a2) (w 0x13628e84230492 0x1d24015888b0ed1 0x2a015c455035e 0x250c2f9407f8836)))) (q (q (q (w 0x13cc635853a8193 0x2a742b9802b00fa 0x5de0cb806c82e3 0x1da401581af0e92) (w 0x150c2a2876d02e2 0x20604080830b96 0x290c01581970061 0x1dc40d787490a22)) (q (w 0x31ac16640838102 0x5c6015808300fa 0x31ac0b882e30c3d 0x24944e7857300fa) (w 0x10c015817f0106 0x11c02e805f00c2 0xb9450a4171808a 0xb440808c768367))) (q (q (w 0x6ac43982e30e9a 0x1dc40d7874902e2 0x15cc03e8c6b0102 0x5fc0418925139e) (w 0x17c03080430056 0x5c6022804700ba 0x1d7c503898b0ef5 0x273c2b981710eaa)) (q (w 0x1f43a88083124a 0x184021802b02fe 0x114023805d00be 0x25443aa406980d2) (w 0x18fc26a807d0ea2 0x17402f80610086 0x273a03ec045008e 0x14bc18b89251312)))))) (q (q (q (q (q (w 0x184021802b02fe 0x114023805d00be 0x1dc4034807d0ef6 0x5dc3b4407d8102) (w 0x1a431f807d0e7e 0x17402f80610086 0x1d240bf8045008e 0x1152015c02b035e)) (q (w 0x6bc3a482b713b2 0x2862015c02b0eea 0xcdc40d40438902 0x22043e040459032) (w 0x1b2023c3370abe 0x1b6c3f0405d83c6 0x4d202fc7df0fda 0x1860ce89c70532))) (q (q (w 0x1a6013802911d5 0x1f638484050e29 0x20604d80c50e11 0x1f6149828f00f9) (w 0x46a041c4a90295 0x31616f8ca3170e 0x4d649585a50235 0x52e340829d10cd)) (q (w 0x8c0148a650e41 0x1a43968a4f0e3a 0x6ae63a820882e3 0x2c1e9812b0999) (w 0x17ec66988e3189e 0x1ca439e84a7118e 0x1cb4232846708de 0x14aa0d7c72500d2)))) (q (q (q (w 0x14aa104c5170702 0x299438e42498a2e 0x1cb401180290412 0x25d2014c72100d2) (w 0xa663888721035e 0x2d8403680bb1729 0x1f2163c4a7119a 0x1f60b88739063a)) (q (w 0x254c1a6c95d0e79 0x1ca43928a210e62 0x1156034872d058e 0x143c39a89df0699) (w 0x1c94216809b08aa 0x1ca40da816b035e 0x1cb414c871d058e 0x1c4403e872100d2))) (q (q (w 0x9c014870d0046 0x1bdc2f8873c80fb 0x13a404d82550e32 0x5ac215842d04f6) (w 0x9c0118025036a 0x1c541478711035e 0x1ce4014870d00fa 0x20203ec72102e2)) (q (w 0x8c0128269158a 0x1c440b5871905be 0x1f43a0802504fe 0x960118027036a) (w 0x1b6c16a886b04d5 0x1cf4392872108de 0x6d40b582970976 0x9438a8023004e))))) (q (q (q (q (w 0x302438840238e22 0xa3c14987150e12 0x1ce4034872d0046 0xa4386402382e2) (w 0x186400540238046 0x9e0a98c58804b 0x2aac23284790f46 0xb543cf85f30bea)) (q (w 0xa601682f30f56 0x1a63cf8a2d0f41 0x10b43d584651835 0x1f63d0879f0dae) (w 0x1e7c36680910f41 0x20601680bf0056 0xf4c1ec84fb0f45 0x16c016807d00d2))) (q (q (w 0x98c539809b02ea 0x1b404087ab124e 0xa601682ab0052 0xb4155828d0a01) (w 0xd74662406982a6 0x132a03ec4231636 0x2df45f44081894e 0x13ec252841d0016)) (q (w 0x54c15584cb0106 0x5c602a8b708107 0x11440a9807d14b1 0xd2c1058b7080fb) (w 0x54c2038928835f 0x10744ca84fa836b 0xc7c1a282d516fa 0x82e15581530956)))) (q (q (q (w 0x132c20e8b7d02e1 0xaac0da820b1636 0x1a43ec8153005a 0x6d6014828f08a2) (w 0x24a423288fd0fa9 0x1a43ec81530996 0x82e014828f08a2 0x2af41f8805509a1)) (q (w 0x2dc41a282130272 0x1f32109c1af045a 0x84c16f8c2b0d42 0x1f640a986d5005a) (w 0x1f6c155845100d2 0x16fc105828f036a 0x84e011802b0052 0x296435c89730689))) (q (q (w 0x82c24982130faa 0x6d43ed82ab02a6 0xa3c22880690fb2 0x26c49341b58052) (w 0x24421687d90417 0x119c36a82ab017e 0xa3c3e581b50f9e 0xa3c3e6802b0052)) (q (w 0x31940d740298052 0x53e5f285fd029e 0x1f3c034c45100d1 0x249c04d87cb145a) (w 0x1f320d7c2ab0f9a 0x1f2c36a80bf0122 0x6be0d787d90056 0x6d64088b431085)))))))) (q (q (q (q (q (q (q (w 0x200a109c81f1092 0x41a13dc42d0032 0x41e0118227135a 0xa361798a730301) (w 0xa662f085f51821 0x802163c2df0709 0x52407342018452 0xc5c163898d0453)) (q (w 0x53a163c2ab115a 0xd020a7c2f30556 0xb40a7434d995e 0x1dc5e689e4829f) (w 0x11040658264870b 0x7c429840cb8896 0x19b42f082c90596 0xfb405880650126))) (q (q (w 0xc0c5158aeb043e 0x8c12a88571332 0x256c3ce40938056 0x405843d98fca) (w 0xc0c049821f07da 0xf6412a88571332 0xfb601580230e3e 0xfb21f8c39906e2)) (q (w 0x2f0a203c3710702 0x186a228cb2d0126 0x5d45c0445595e2 0x12fe155806d04c6) (w 0xffc603854108a1 0x1482259c4b307ee 0x46c4dc831f16ea 0x39c1b682d10966)))) (q (q (q (w 0x2fc2f18149019e 0x10ec03681570896 0x46c4dc822c819f 0x39c16884b28877) (w 0x4e41a244b382ae 0x2fc067843b0966 0x33e036816302ca 0x2dc43484070881)) (q (w 0x2f4a203c44b017e 0xdb429083450ac2 0xfb41b88441019a 0x178c22580bf08a2) (w 0xe045d4822c8877 0x101c07382d10876 0x58c0b2815700ae 0x142c5c48440845b))) (q (q (w 0x21b401244078702 0x22dc066836c804b 0xd02066c44b06fa 0x2fc4066802108aa) (w 0x178c20380250a42 0x3a409d40218896 0x8419080b710d2 0x59402c8057045a)) (q (w 0x16bc660402182c6 0xfb418f861b07b2 0xe041be82d10016 0x52406580e706e2) (w 0x9940b280cf0042 0xaac05f806d04c6 0x53c0d78029005a 0x2fc2010c4bf00ae))))) (q (q (q (q (w 0x333c41940599346 0x32e06985f500be 0x110424986090e5d 0x29842b985a1016e) (w 0x2b941cc83570d2e 0x107c06583810a1e 0x1df430f40cb8896 0x24c35d839d0b4e)) (q (w 0x203c14c863915c6 0x95416a80d30bea 0x17c12a80590702 0xbbc16a80bf0196) (w 0x845be82df05e2 0x860d78029029e 0x1fb44198a3b1091 0x14841f840599082))) (q (q (w 0x112c01680bf07aa 0x54c20e88870bc6 0x17e01481af0042 0x117412a82bf17ad) (w 0x207c3f788350d52 0x1aa2065cbef0f5a 0x124c06585f517de 0x221c02c805f0992)) (q (w 0x112c0d7802d083a 0x166010806902a6 0xb415581710105 0x17e03481530896) (w 0x166010805916fa 0x1f402c82df00bd 0xd3202cc2ab0042 0x142c1c28af11732)))) (q (q (q (w 0x39c3a388d305a2 0x1b41318a7302ea 0x1f40a9802d119a 0x17e1c08aa10556) (w 0x124c036890f1185 0x20e252800b0426 0x2a84155807d00be 0x8402c80690702)) (q (w 0x20e1c0808280bf 0x84c2fa8a2b0fd9 0x233426380ab08ca 0x2df416f841d0106) (w 0x6bc014805f05aa 0x2a84155807d00d2 0xa6010844b00b2 0x129c4668b890c21))) (q (q (w 0x8402c8aa10052 0x23ec02a8af08043 0x108c5be85bb125e 0x1d426584cf083a) (w 0x8405e812900e6 0x10745be8b4080b3 0x58c26584cf17aa 0x1bc409480590a16)) (q (w 0x824466806d017a 0x16601083810886 0xbcc4ae810d1681 0x59c58e805f81e2) (w 0x1b41c0850b02c6 0x141c0b1805e80d3 0x1b41c0850f15ca 0x335c0e2891c80bf)))))) (q (q (q (q (q (w 0x1e5a041c2d505e6 0x1f8205ec7db0182 0x18244ea824710ae 0x2f61da80bc8183) (w 0x30412388570fc5 0x178c05e80c18c12 0x2f40f18868817b 0x15cc02f85bb0106)) (q (w 0x164010806d00d2 0x20f2034c07300ea 0x280a039c21d09aa 0x8f42b984150762) (w 0x9a413380f10106 0x1d6199895d1796 0x2f6069842d19a1 0x1f2c3ef88851331))) (q (q (w 0x2f632f80bc8197 0x2f4066c1df01e1 0x1d404d80a717aa 0x16402f806d00d2) (w 0x30403940758042 0x49c3b940738bc6 0x4c408280cc817b 0x2f403982cd05a2)) (q (w 0x58c28585730106 0x1a41c080750e8e 0x8402c805f00da 0x1a628b860280bf) (w 0x17e1c0824900bd 0x1ce3ec86a71075 0x2aec2a5809f0239 0xe5c0398a2d02de)))) (q (q (q (w 0x2ed4608883b0f2a 0x17c43ec881d0f56 0x34c48e8bc719a2 0x2b9c0158023116a) (w 0x8403681571262 0x17c11989a500b2 0x134c02540598bba 0x14741cc404b906a)) (q (w 0x1ce5f6883480bf 0x179c2f484490a45 0x20e5f987ea80eb 0x2f61748acb17c9) (w 0x1a066c1730be1 0xac42940078046 0x3a60158630819f 0x18d2078c02b10c5))) (q (q (w 0xac313410d8056 0x8c0158064823b 0x8c015862880cb 0xac01183d68277) (w 0x8c01586408293 0x8c015884e829f 0x5ce011861c82e3 0x18820d7c0230c49)) (q (w 0xac05841c58046 0x8c50e40b18046 0x84e011870a83bf 0x289210ec02b0909) (w 0x188a116c02b0046 0xac51e423d8046 0x99e015868e8493 0x37e011802b01bd))))) (q (q (q (q (w 0xa6601580230de9 0x28ca15fc0230acd 0x264a177c02b0046 0x118a178c0230056) (w 0x2d32190c02b0046 0x2dca199c0230056 0x8c350434d8056 0xac296436d8056)) (q (w 0x8c56e43858046 0x8c01580da872f 0xac011858e81b7 0xac01186a487af) (w 0xfb60158af487b3 0x18ca1f8c02318c1 0xac2bf44078056 0x10760158660882b))) (q (q (w 0x2b521b5c02b06d5 0x1ea20fc0230056 0x217a03dc02b0046 0xd6221dc0230056) (w 0x14a1acc0230056 0x2a3a029c02b0046 0x4fa225c0230056 0xac0f4413f8046)) (q (w 0x8c01583b683d3 0xac01189f6876f 0x8c015830c88a3 0x8c0158b24861b) (w 0x8c01586c488ab 0x246015809088c7 0x121601580230a6d 0x1aaa0a1c02b0285)))) (q (q (q (w 0x8c4ce402b8056 0x13ac0fe841c8047 0x3a2259c36510fe 0x26641b544bf82e6) (w 0x53a1b5c45d08b6 0x21bc45344c1835e 0x132e50587c0898f 0x20e2274c0830bc1)) (q (w 0x3f410e44f58d9e 0x13d2283c1fb09f7 0x2cc43f044f5810a 0x2d4c00545218f6e) (w 0x2a7a295c9110b42 0x5fc3a5452d8292 0xcbe196832e8a63 0x150229bc64902e1))) (q (q (w 0x14dc1d745418b52 0x5540de87568a6f 0x55619b829d0976 0x63a0dec68d0c01) (w 0x9920c7c14f0cce 0x13a217dc10f05f6 0x8cc41844e989a6 0x43c5e788ad09d2)) (q (w 0x1f042ff8417020a 0x46c1178abe8467 0x1f04309861518f6 0x222441c422f918e) (w 0xc5c18e80831062 0x17f44e18be4882f 0x8cc20b822e89d3 0x31fc30a422f8bfe))))))) (q (q (q (q (q (q (w 0x8bc56688e316da 0x20644d48814845f 0x1edc1ba8b290467 0x112446543758aca) (w 0xdd63db83750fe6 0x1edc15889d90f35 0xdd440e85e3008a 0xcdc2d6884c882f)) (q (w 0x105c2498375103a 0x4644b344178f6e 0x1fcc20b820d0afa 0x114158881513b2) (w 0x1edc1ba881d0bc6 0x204a08cc7b70dba 0x1edc158811913e6 0x18b40a741199006))) (q (q (w 0xe1c0bd42b18022 0xe2440c851b12e2 0x34c43a820d103a 0x19343f9417b8232) (w 0x5ee08c80d302f6 0x145415b82170bd9 0x46440e817b102a 0x85e4bd87f282f7)) (q (w 0x179c32f851f102e 0x200c08c8465056e 0x1160bd85e3008a 0x179a08cc449111d) (w 0xae414e84b502aa 0x144c40a417b8f6e 0x24541c485eb0fe6 0x207410688190a92)))) (q (q (q (w 0x1edc650886686eb 0x288c3f9881506ca 0x27c41518375119e 0x20520bdc4b502f6) (w 0xcea1bac7f3149e 0xae43db86ed08a6 0xdd20bdc17b008a 0x5ec40c838912ea)) (q (w 0x83440e84b501a6 0xcdc25a850882f7 0x2d940858be48677 0xcdc15682f30a02) (w 0x5ec19d87b68217 0x5c219dc80302f7 0x2b843db43758b02 0xc4448d8ba4882f))) (q (q (w 0x2a229c2a311ce 0x176420d84210646 0xcec20b88128647 0x31220bc00d0677) (w 0x16dc40940c5855a 0x154419d88750a03 0x2b9a284c4171032 0x20743db88750216)) (q (w 0x11419d84170a12 0xcee06988fc808b 0x1044be4417903a 0x35a28dc07d0a13) (w 0x158e1b2844712b2 0x146c01087f30082 0xaac022881b1006 0x151415d451b82a6))))) (q (q (q (q (w 0x10e42be87068577 0x15444124565947e 0x15d623283dc8acf 0x5c2007c103001d) (w 0x2ba440741038c8a 0x163e43a857f81a6 0x1d20d4c1630351 0x144c28c851f0546)) (q (w 0xab403a45978b1e 0x1f645de883a80eb 0x147c3d588410b2e 0x14641a985131066) (w 0x8c466645198b1e 0x112428c85e48463 0x52411245198b1e 0x23543e1422587c6))) (q (q (w 0x165e11e81708b1f 0x15fa2d1c6d3101d 0x1f0a222c58f088a 0x233c28c84450212) (w 0x2ef43dd4445888a 0x1ebc50f844f11aa 0x1e6228cc44f11aa 0x146422785e50a3e)) (q (w 0x23ec3de844f11aa 0x20da28cc44f11aa 0x1eec10685191912 0x179428f88d511f6) (w 0xcdc50f844f10ea 0x113e222844f111e 0xeac1d381cd097d 0x1784299853504b6)))) (q (q (q (w 0xcdc47d8cb4839b 0x113e222844f15c2 0x1d6a25fc2e508a5 0x4da28cc04508de) (w 0x335414488e707fe 0x1a6a09bc0670546 0x233c28c457f87e2 0x169644687b88b1f)) (q (w 0x144c2c7851f00e9 0x1d63dc85190b4a 0x233c2f7810916b1 0x277c1954519949e) (w 0x69c0b3853c8b1f 0x2adc2e983eb07de 0xf742a188bb0b2a 0x1f220b3c50d0be2))) (q (q (w 0x59c2c743eb92ea 0x1d4022851908f2 0xfbe4ba858482cf 0x17c41d285430a71) (w 0x15cc23c83ef08b6 0x83403a84970c12 0x59e28c804502ce 0x38604780ed01c1)) (q (w 0x2a2076c5ef16b1 0x2a60768167149e 0x1d4106849702f5 0x83415282a713da) (w 0x23e2076c1670152 0x42608485490a46 0x504074855d1149 0x10240a486f30ef2)))))) (q (q (q (q (q (w 0xc14183897f0972 0x2c1456f874f0c1a 0x42443b89d90772 0xa740768045092e) (w 0x8342f784790152 0x2a054c16700ea 0x16e422940ed8336 0x59a084c3b9008a)) (q (w 0x25cc56041418296 0x4f456481410352 0x22ec15184790972 0x22442868045092e) (w 0x1d410680a902ce 0x2a406e81088153 0x36c00340a982ce 0x36e21f811a800f))) (q (q (w 0x277c3df88cf148d 0x426022807508f2 0x75a006c00d0151 0x2a6194886d0236) (w 0x4e00b80130861 0x50602289df00e9 0x3403a832b0089 0x3608486e10282)) (q (w 0x34643887516b1 0x233c0068a1f0bde 0x1294610407582fa 0x32084c00b0836) (w 0xa1a006c07515c2 0x944629407588fa 0x106c44e8c028283 0x28420a5c2970842)))) (q (q (q (w 0x11b422d4167856a 0x194339417b874e 0x95403c84628337 0x1e2c3f082910606) (w 0xb7c188834483af 0x2932143c1530536 0x54c040429d8526 0x1dbc4254081888e)) (q (w 0x2df4453812b02a2 0xa8e20d842118aa 0x2f5408281650409 0x2f61748be5017a) (w 0x17d40ef83bf0699 0x77e4d684b70be2 0x1f3c382824712fd 0x1f6419b87d5089e))) (q (q (w 0x1f243ed87cb001a 0x343e542058a3e 0x22941a98c62854b 0x179c28f82050f92) (w 0x1f6419b87d1056e 0x81645e87cb001a 0xa9619b82a50fb1 0x1f243ed82470741)) (q (w 0x1f3c3e68a4f1646 0x1f543e5800d089e 0x22343d74247854a 0xcdc12382050a46) (w 0x8163e5800d0fb2 0x81422488d50f5d 0x16c42d9846a840b 0x9740e6424783aa))))) (q (q (q (q (w 0x4ac2d041cd8bc2 0x9441a188a7166a 0x41e4df81068257 0xa964df8a530619) (w 0x9ac04e82ab0f15 0x135c3db841d05e2 0x7ec07d809b09b2 0xd9452b86b105aa)) (q (w 0x5ac37183610be6 0x27421742a78aa2 0x9542f084e7072e 0x2a2c02180e907da) (w 0x9b437180210f16 0x11440d82a70fe6 0xb6a15bc7b703f6 0x4740ae867b07e2))) (q (q (w 0x139c24185e101d2 0x26c217842d06be 0x5ac371829b04d6 0x8402181fb05aa) (w 0x11440d82a70fe6 0x139c01185e08087 0x137c0d7411d86be 0x10e02188028537)) (q (w 0x82182c0f907d9 0x95c13b4329922e 0x944628432b8c8e 0x134c2c58450869b) (w 0x89462384508743 0x207c043858b137e 0x1f34357812d102a 0x1fcc016878b0522)))) (q (q (q (w 0x17d421584e506ca 0x17bc06987b70dc6 0x200c40d8b51102e 0x156c2ae8813008a) (w 0x34c2f885511032 0xb43c5412d8bde 0xfbe022881b0522 0xfc40ab8ae5061d)) (q (w 0x1b8c3f08a8d01d2 0x157420b88190f16 0x13941af855b0476 0x10ac1b287f30be2) (w 0xa2c2f780d31026 0xa4c14787cd1006 0x4b4022881b0f42 0x1e2c3e68aff0f6e))) (q (q (w 0x4b43d08293051e 0x4b614580451036 0xa3c3c582870f99 0x11440d87a10526) (w 0x1fcc453823282af 0xb40a982df162e 0x8ce3db812d02ae 0xa9e2a882a714a1)) (q (w 0x54c16f88a71032 0x8cc3e683ef0fe6 0x8ce3db812d02ae 0x17cc24181fb07d9) (w 0x30fc2a888fd118a 0x248440c430f89a6 0xc4458b8815061e 0x1e2c14887cd05be))))))))) (q (q (q (q (q (q (q (q (w 0x11440d86e30466 0x4b40ab82bd0516 0xa2c07741578f6e 0x245c3f940ef8f16) (w 0x15442f9804314a2 0x1e2c077851b1032 0x1fca021c12d0f6e 0xc6c0388a5100d2)) (q (w 0x205431c89c7083a 0x12042418a890056 0x1b8c2df855111fa 0x15cc0c340698f42) (w 0xd84015881481df 0x17643f985110a86 0x1b8c07789d10bb6 0x55c3f087b70516))) (q (q (w 0x207c3d08251025a 0x20640a58c750057 0x206c021829300d2 0x1f8409687b7008a) (w 0x52420a404382ae 0xa9c3f940699532 0xa443c587b70042 0x11440d80430f9a)) (q (w 0x10841e3802a82af 0x1a0c12888a716fa 0x1e840a981571032 0x1f34148828f0f16) (w 0xa2c022881b0086 0xae401812d0f6e 0xd0453781291869 0x34a021c297113a)))) (q (q (q (w 0x2f3a094c5ef122e 0x200c094842d0136 0x34a094c12912f2 0x4a402085ef12fa) (w 0x4a43f9880312ea 0x20542a1887c8253 0x227440b86ef07f2 0xa045d38b37087a)) (q (w 0x1b0c0b58165050a 0x4b6036829710ce 0x206c0eb825515d5 0x4b20abc7e1008a) (w 0x61e022881b0652 0x25ac18583e107b1 0x75e40b854714ce 0x220447b820f10c9))) (q (q (w 0x8ce40e820f91f6 0xa9e40e82f91031 0xeb41108649057d 0x25ac1f183bb069e) (w 0x253413c853514ce 0x151426a857700d6 0x207447d8817054e 0x2ef402c881480d7)) (q (w 0x1f3416282a90f42 0x200c10b80451036 0x207c47b88811146 0x8cc25d82a700d6) (w 0x207447d82f3102e 0xd7c12d83f080d7 0x87407489bb07da 0x250407e81fb078a))))) (q (q (q (q (w 0x27e44a684d5166e 0xadc27d42178dc6 0x23f42f983c503f6 0x231426985510dc6) (w 0xdbc2c987cd102a 0x1ac25a8217102e 0x85c1c4881e842f 0xf6c64a421d80d6)) (q (w 0x3004454880300d2 0xa5c37182fd060e 0x2a6425a84628467 0x1ac10e88150466) (w 0x3062153c217103e 0xd461642b79736 0x271c20287a10f16 0xa9c0c387f3056e))) (q (q (w 0x8cc305860d0ae6 0x207c015821d102a 0x1f82119c06b042e 0x75a119c2330376) (w 0x1f3412f84b509fe 0x85c40f806b0466 0xef41f641d785be 0x2fe42e180fd03ee)) (q (w 0xacc2a389f9127e 0xa9e2df86e3102e 0x200a0ebc1d70fc1 0x954464821f00d2) (w 0x207c01586e30606 0x8cc3e6806b042e 0xace12f846280d3 0xaca057c0af09c5)))) (q (q (q (w 0x1f3403481d705fa 0x12d410b881f0466 0xacc09084e28567 0xc4c18a860d0016) (w 0x1f8415381d705fa 0x205411987cd00d2 0xac10b881f043a 0x54431e406980d6)) (q (w 0x1e8412888a70646 0x15cc05788150312 0x1f8416f827d0c16 0x1dc090802b1456) (w 0x124c20d8c210f16 0x1a440c830b0c1a 0x1ac428340af80d6 0x2cdc1e2895503af))) (q (q (w 0x29843f9823b07ba 0x1b8c40b8b0d102a 0x85e3058573096a 0x2c18981e11849) (w 0x1f840bf8217015e 0x87c515827d0bbe 0x182c2b981130056 0x2064185860d0242)) (q (w 0x1002057c06b00d2 0x2c40b83b106fa 0x5440a68a2f00b6 0x110c53084cf102a) (w 0x92c1278423198a 0x1a440c82510f42 0x8762ad80f0842f 0x5bc232865d0be2)))))) (q (q (q (q (q (w 0x4f407984cd028a 0x118c13a80c71716 0x277401a829d030a 0x12d43718c210f16) (w 0x206c035802b015e 0x9443d0823f008a 0x92c66282170fe6 0xb3a079c0691032)) (q (w 0x3440ab80e5062a 0x2c5be805b029a 0xac25a841b0842 0x104125824f00d6) (w 0x1a440c8251042e 0x10844c840d181e6 0x39616a8b7d0be6 0x1e84079c1f713b9))) (q (q (w 0x143c28883ed0fe6 0x21f427888150782 0x3f4022881b0dc6 0x2b45fe8098828b) (w 0x135c32a817301c6 0xf1433c85df09b2 0x5ac0fd83ed05b6 0x26607e86e3028a)) (q (w 0x38e40a8a2f102d 0x150c2f880990be5 0xaf43c585db0bb2 0x12d4072865b02ae) (w 0x1ac01580691032 0x3ce0fd80f28133 0x17cc1e080fd07da 0x2ac22041458be2)))) (q (q (q (w 0x4f426284c3018e 0x5142a183231826 0xd4205839106e2 0x1fcc01f82a30f42) (w 0xaf404c84030846 0x39432d878b02ae 0x206c25a86e301a2 0x2064035802b008a)) (q (w 0xf6204cc0af00d2 0x38a063c0351526 0x317a068c59b0b42 0x1fcc21180d1029a) (w 0x124c05784b5018e 0x15cc30583090c12 0x2be03488190132 0xd12063c2a901dd))) (q (q (w 0x2bc0a6878b0556 0xbf406387a101a2 0x1ac03488190c16 0x15cc42b87e105be) (w 0xaa41a140998132 0x7f427740af84a2 0x1a741cb80f10d62 0xe3c04e80d18d36)) (q (w 0xd941b0842f01f6 0x4a43c587a10dc6 0x61c3f940e39006 0x1f3403484b501c6) (w 0x205a071c06b0132 0xbf40a88b0d0c7a 0x144405788a7102a 0x31c2ec85db01ca))))) (q (q (q (q (w 0x1f340a580e304a2 0x1a440c806b0132 0x2640d8881e8133 0x2cda063c0691032) (w 0x8ec1ee895503ae 0x38e4af86e3102e 0x1ac25a84d3018e 0x26440f804d0fe6)) (q (w 0x2052026c0691032 0x26440f804d048e 0xc7c1258bf6809b 0x10840058b7d0c32) (w 0x135407140c78836 0x12d42ed850f0fe6 0x164c40b859d00d6 0x26440f84ad018e))) (q (q (w 0x332071c0691032 0x2f8c19c84cd08ca 0x31c071824b0956 0x1ac2c9859d095a) (w 0x1a440c8099103e 0xc5c50387e0818f 0x2efc40b40e385fa 0x129c30b8bf50ae6)) (q (w 0x31c40a818901c6 0x31d43e6804d0f42 0x1ac0158099103e 0x1daa026c0691032) (w 0x11944ba40698626 0x13602687b680d7 0x28ac03c80ad019d 0x26646881bc80f3)))) (q (q (q (w 0xb4a063c3ff0015 0x1c2007c2e7001e 0x112c1eb407182d6 0x266424e849b15d6) (w 0xac02688130dc6 0x1142015c2550606 0x154428040cf94e2 0x27f4546845081c7)) (q (w 0x33a072c7e114e2 0x127424d80ef951a 0x13440986e30c1a 0x1b40f183f8828b) (w 0x6161c186ee82af 0x182c30688170aca 0xbf45d385bf14ce 0x207c0268c3b113a))) (q (q (w 0x28520c3c2970e96 0x51440e418985e6 0x2e9c0c288150312 0x1f840c38819113a) (w 0x30ec17e82970512 0x5163e6874b103e 0x20540c2c3831831 0x15cc0a28817161a)) (q (w 0x30ec44e82fd0c16 0x5163e6874b103e 0x23b417e8b0d103d 0x46a0d8c0b9080a) (w 0x207c2b98c79187a 0x1340d8873f177e 0x5fc4308819052e 0x6c640a87cd028a))))))) (q (q (q (q (q (q (w 0x68c25d848d02f1 0x1343e68145033a 0x75e35183dc828b 0x29ba10bc04d103a) (w 0x101445483410176 0x5140384233852e 0x1f340d882170976 0x34c2f840718a52)) (q (w 0x13440e8547028b 0x6c42948ae68363 0x26d20d8c04d1032 0xbcc26340bd817a) (w 0x2f435387e0842f 0x2f6038804d0a52 0x46a012cb210049 0x215a012c0251372))) (q (q (w 0x7ec07483ed070a 0xf744aa8b3708fe 0x27fc03a85290dc6 0x9440f804d1026) (w 0x2f440e81b100e2 0xa6415487a080e3 0x134c0b58abb04d6 0x1fcc02c881510fa)) (q (w 0x1f341b3835f06ca 0x43c2a18bad0856 0x2f94232888101d6 0x11440d88f71006) (w 0x9ea02cc04d05e6 0x13b42a1870308ca 0x134c060890102d6 0x15f4026881305e6)))) (q (q (q (w 0x206402c881f102a 0xaa403888170312 0x1e8203ac6e50136 0x20542be80751306) (w 0x1c440b81891032 0x1d63e68059103e 0x49c29080690fc1 0xe0446987470b6a)) (q (w 0x26c3f9895d16ee 0x1b4215842d06ca 0x1e84147881f1006 0x205c02c87cd00ea) (w 0x1194022881b00e2 0x3063498126817b 0x78c189806907ca 0x165a087c2f3123e))) (q (q (w 0x28ac57685e1015a 0x1f8454c825513fa 0xa343c5806d021e 0x1b8c3d0828f017a) (w 0x13440980451036 0x1d43e68059103e 0x1c440b81891032 0xaa438b8900808b)) (q (w 0x1160df804480b3 0x11425d802f030d 0x1c440b81891032 0x1b8c0dd80e4805f) (w 0x205402688130e9e 0x4fa022c02f103a 0x124c08d821501a6 0x136c5468a8918f2))))) (q (q (q (q (w 0x6ec05d878b0fc2 0x28418e88ed080a 0x204c3718045103e 0x9b40388817009a) (w 0xcea022c02f103a 0x4b203ac81d009a 0x1c440b86af0252 0x116022802f103a)) (q (w 0xbc02280751031 0x1d60178074808b 0xc60d380310a15 0x6c29d81e316f6) (w 0x150c0a2401b8b2a 0x1d440c804d0036 0x207c279802b0fc2 0x1143e6802f103a))) (q (q (w 0x1d8a00dc071102e 0x6c56680891706 0x205c03a88190b2a 0xd9433f401b80e2) (w 0x1b8c077402b8866 0xbc40e804d1026 0x13fa03ac01b102a 0xb7c038881700d2)) (q (w 0x99415481788113 0x2512050c2df04d2 0x2240ab88030a86 0x1d43f08071102e) (w 0x27fc00d88150e9e 0x1143e6804d1026 0x9440f802f103a 0x206402680e28037)))) (q (q (q (w 0x6e017881d0036 0x12407c80f50055 0x7fc33c869b05b6 0xbe18488de8057) (w 0x10aa022c2230619 0x13741bb40498492 0x49a026c4f909fa 0x1c617e8069141a)) (q (w 0x22a03ac31109fd 0x2260ce8127113a 0x22e10981430979 0x1eda02ec05d0a75) (w 0x12bc45b401b8036 0x2f6202832f0172 0x95404980010161 0x2cf408640019192))) (q (q (w 0xa143618b2a8127 0x38e10688468163 0x722072c3b90fd5 0x11140068855119e) (w 0x3bc0dd816881df 0x3be09b84bf1602 0x15b450481051369 0x3d603689e903da)) (q (w 0xb4416681010261 0xb7c4828bd90e8e 0x3d4222800d00a2 0x19e2d3806681f3) (w 0x111400680f90f69 0x2144f540f581ea 0xc5c35640f981ea 0x3e457087b48203)))))) (q (q (q (q (q (w 0x1ed207cc101041a 0x13a207cc0f90dda 0xcdc22780f505ca 0x3e607c800d088a) (w 0x1114227848b1369 0x1ed2080c051001a 0x111400681c9018a 0x113c27440c581f2)) (q (w 0x3d406285ef05ca 0x32046618806818b 0x2a408089af040a 0x111400680f901de) (w 0x2a607a80c5066e 0x80a062c10303a1 0x36c49540ef82ca 0xee412a89aa81b7))) (q (q (w 0x144c22488d50152 0x46410240f5915e 0x2b9c3d980f581ea 0x111419b844f06a6) (w 0x3e607a87f1001a 0x83400d88bf11e9 0x113c19b87fb01f2 0x3d43f8800d088a)) (q (w 0x145408584e881f3 0x223417980f90fee 0x342228337089e 0x3d43d980f50fe2) (w 0x3d41c3817c81eb 0x6a080cae101f3 0x3d440588050b7a 0x55406541038202)))) (q (q (q (w 0x2a40818445111a 0x1112054c10101f2 0x2144048675109a 0x202c05480e306a6) (w 0x201407c80f50bc6 0x2a601280858202 0x2a4106888503bd 0x21419b84450d46)) (q (w 0x21608086df100a 0x208441188bd0215 0x2b7a054c10101f2 0x2a424b84670c6e) (w 0xab464284d309aa 0x3d41c382f3066e 0x34222820d0036 0x2b9a054c0f9010a))) (q (q (w 0x111419b80a906a6 0x40407c8085001a 0xe9c003400d8572 0x107a003c0970756) (w 0x216215842d013e 0x25e00d80d308b9 0x1b204fc11b19a9 0x1dc193800f03ba)) (q (w 0x67c036400f813e 0x1f62007c09f001e 0x118204fc833199e 0x2ec48540a9875e) (w 0x34e00685248197 0x20c207ac00d0a4d 0x343e040f9801a 0x40e006880c8203))))) (q (q (q (q (w 0x2112085c00d0ff9 0x3441f410f801a 0x49e00687d68233 0x209a094c00d1071) (w 0x343d4412d801a 0x4de0068ba28263 0x19420a1c00d0e35 0x340254145801a)) (q (w 0x20e00680828097 0x132a0aac00d045d 0xa5c06e400d801a 0x319c42041578502) (w 0x5a628e8b5882cb 0x15ba0bccc2b01c9 0xaa4486417d90b6 0x67650b844c830f))) (q (q (w 0x24da0cfc2971869 0x5420e41a78632 0x6c600b841e802b 0x2e120ddc32f16d5) (w 0x15c38941118222 0xe237800283a3 0x60a095c2a90255 0xf442124005800a)) (q (w 0x4ae288812a8307 0x9120eec2970961 0x8dc20241ed8d7a 0x68c5e842038ea6) (w 0x2d2c5a38670840b 0x26aa106c317169e 0x834109c67115ae 0x85418e8212842b)))) (q (q (q (w 0x44c05581ba8427 0x6bc07b814f024a 0x9740e682c3039e 0x1c57e845d0f62) (w 0x5840f783a90756 0x14d446d84ed0396 0x177c368801b0a8a 0xffc2b9849304da)) (q (w 0x1e495831d0c26 0x1e00389b30f79 0x185411a8133018d 0x2bec17282cf0c26) (w 0x84c003820d1696 0x1c4ef87c2800f 0x11bc3da40c78036 0x6c00387c3127e))) (q (q (w 0x943df84910f7a 0x4bc341800c800f 0x1ee406387be824b 0x31e2003c025000e) (w 0x30ea063c5a70236 0x1c06381a5065a 0xc7445c8bc6818f 0x22e45734133818e)) (q (w 0xf9c0998007018e 0x46c49540c7863a 0x58604e81b08267 0xcb463982391875) (w 0x1782099c0070266 0x11ec56d40838106 0x150c4408100834b 0x125c00d4137826e)))))))) (q (q (q (q (q (q (w 0x73651781268377 0x3be1688c5b01dd 0x3120e7c49703bd 0x72c57b40c58442) (w 0x62e0c5827e841b 0x84e5be84211841 0xa0a10ac85d07e1 0x59a111cc01192a)) (q (w 0x59e2b4885b0d1a 0x6a117c8a309a1 0x2c6404c42358642 0x121c2108bcd1742) (w 0x1a3417b82e510b6 0x125c23481068133 0x7b211bc01b020f 0x17240fc8a910336))) (q (q (w 0x66e24e849b0c0e 0x15542a985830115 0xd0411f85cb0b92 0x23fc09e80f7022e) (w 0xbf4206819b12fe 0x97c0fb84068117 0x3de2f981f30b8a 0x1f0c2e5823f0d65)) (q (w 0x8446294117881a 0x111c3dc413d849a 0x7dc2f94117822e 0x23f423f847d080e) (w 0x10344b385cb0b06 0x136465f84f08337 0x7b44af83630cde 0x13220f6c1f7080e)))) (q (q (q (w 0xfb44cc8493022e 0x1ee40a987c50da2 0xef420180fd08ca 0x7ec52887b4822f) (w 0x1b440cd828b022e 0x1f0c2f985f1035a 0x1ebc00387c50f7e 0x7b42e58543001a)) (q (w 0x6b42f885f301fa 0x160c3e186d10a86 0x1efc00680070f8a 0x120c07b41178f66) (w 0x1f0c08b88fd0f6a 0x1f143df8543035a 0x1ebc368800d000e 0x7441e9805a81ef))) (q (q (w 0x4f422388a3045e 0x45e07b800d02a6 0x18ac3da8011081d 0x10344ff860d08aa) (w 0x259c534804f0116 0x1efc3d980f70a86 0x1c3e281170f72 0x6b43d786d1017e)) (q (w 0x1eea027c28b001a 0x1c3e283210412 0x1ed447d87b90036 0x1eea07bc04f001a) (w 0x299c137820911d2 0x343d780070f8a 0x13c3df80f70f7a 0x3dc1048b5881ef))))) (q (q (q (q (w 0x13e0068007009e 0x59a07bc12f0201 0x25143da411784a2 0x7ec00a412f8a86) (w 0x4f627584f109b2 0x13c08b812f0f85 0x3142097c00d01ee 0x1f0c09787b913b6)) (q (w 0x150c0278251022e 0x13e07b800d0516 0x1f0c097c6db0035 0x3dc09281530132) (w 0x1ee204cc7b5000e 0x4963da809915a2 0xc0c0b3c1bb0c19 0xb940e8c7b10337))) (q (q (w 0x2643dc81250f86 0x2663d780070f8a 0x1c3e288ef03a1 0x4961288c510f72) (w 0x1ee40928ad10f85 0xa2c128809918a2 0x1ed400687af01ee 0x4be09787b48133)) (q (w 0x3428b889f0f65 0x29fc137804c83a3 0x7443dd8a6b0c16 0x18b434586730022) (w 0x2bb44ff814f00ca 0x97c07b80bf035a 0x1efc00680070f8a 0x743d8404d8f5e)))) (q (q (q (w 0x76305885705fa 0x740e8c8fb14d1 0xa2c02687b902a6 0x1f1404c87b501ee) (w 0x1ebc09787c3000e 0x26400381d083db 0x54c00e812f0f86 0x1c3e280f70516)) (q (w 0x763d7812f0f86 0x743dc89d50035 0x267a097c0070f8a 0x8240e8c50306e2) (w 0x1ee4097857314d6 0x1c3e281ed003a 0x2643df87b5001a 0x157423f8450803b))) (q (q (w 0x2662f985f513fe 0x3a4097c2d90055 0x1d3c4ff855d0292 0x74c23c8945010e) (w 0x1b443da81250f86 0x94462887b90b7e 0x7416a828b01ee 0x343d780070f8a)) (q (w 0x29ac4fd41ed8f76 0x1f143dd81ed0f7e 0x228a0f6c7af000e 0x7de6298601049a) (w 0x7416a828b0249 0x49600687af01ee 0xe4c1c880631505 0x18bc33180110486)))))) (q (q (q (q (w 0x19e433e867b0d0e 0x215c0fc85c905ba 0x15cc02681d080c7 0x6b43d9840d00c6) (w 0x17bc0f684f3017e 0x4943df80070f8a 0xb540fb87b90f6a 0x3407b804f003a)) (q (w 0x340f682090f5e 0x13e54d801a809b 0x1343e187bf0aa2 0x3dc145834d0f6a) (w 0x3600e82d5001a 0x1f0c07b80bf046d 0x1ee400387c5009a 0xdd4304400d801a))) (q (q (w 0xdd200ec25f13fe 0xafc305404d8b06 0x1412031c25f0c12 0x3408040f782ee) (w 0x4964ba810a801b 0xfa0bbc5a11181 0x7060e081c30a3a 0xeca0e1ca2d1051)) (q (w 0x15e439887b00ae 0xb8c1fb8acb0999 0x21cc43d81e301fe 0x25d408140ff8836) (w 0x229408541d18216 0x12640b841e38206 0x7641fe8cb083db 0x7de1fa854083b3)))) (q (q (q (w 0x21e200ac15d0029 0x323c39540c5818a 0x10dc3e941f98f7a 0x312108c7c90faa) (w 0x299c2bb83e10246 0x11c456d40c592d6 0x95c1e284b2845f 0x6b407a42378bbe)) (q (w 0x9dc2f08907164e 0x228c0ec806c8473 0x57406241d985d2 0x14b2062c9691376) (w 0x170c4a683e306ce 0x85610a80e8847f 0x90e3f489510fa9 0x2332122c3811831))) (q (q (w 0x3312124c245105a 0x92612282490b56 0xf5a022c1230089 0x331461c424d95d6) (w 0x13ac07581b084cb 0x17f2137c54310b6 0x289c3dc427585d2 0x2b6413c427b8f7a)) (q (w 0x237407a427d929a 0x25bc52f8505087a 0x13b213fc06d0346 0x28e4208428182de) (w 0x26fc112428388ce 0x225896e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314470319957642904091991719960),(1,817078208771333556521991839763),(2,1468230108203786275),(3,2089140),(4,139103993340085),(5,13825851550),(6,12215287865),(7,17114292407),(8,145138219417609),(9,6174711813),(10,2804134806976788209692),(12,6936818014670608367707),(13,90),(14,14462819373069881819191),(15,1810629),(16,905323592807555193),(17,1787965339641208836),(18,2089201),(19,1085491220020011161),(20,9371851313037259776121),(21,960675324430231410754388992058),(22,110513066680473),(23,69825901027375),(24,8781690610666905600162),(27,12396644407632502292552),(28,145140367032329),(29,7181099043),(30,11275534473),(31,13423018121),(32,13423149193),(33,67707446803754949526552728),(34,3505232689414258737191),(35,139104396075128),(36,14499577737833370451972),(37,9372026979813891752044),(38,1765480880501809182),(39,8389492821),(40,12550742100),(41,7950984372329778167046885423374361),(42,16913244333),(43,8892402629445760278691),(44,12550840489),(45,13691617436),(46,130857723322555),(47,72845750562080487003160745),(48,1044962119425368233),(49,14462819373070754127927),(50,222656339492894),(51,140203505017019),(52,13825990843),(53,14831755337),(54,162),(55,72846303856305310170136739),(56,71032915158411854750343218),(57,9371981919625543467102),(58,129205234262199),(60,172880557788473845234996022732917355782148),(61,38085258972482823352860702),(62,1085491218744803481),(63,1085491219281592478),(64,140202833838233),(65,102266796179554),(66,27808429995806078621859844),(67,8523669551),(68,129208119910569),(69,31240590178783520632485323019139612676),(70,1013414382380851353),(72,562999986904825860),(73,22971214012270425875300356),(74,2066265037430329606163),(75,138553498255386),(76,314474552710815718219090157572),(79,1135033562149388347),(80,842272647664648340),(81,83418980858632969457442824),(83,10470228117),(84,817072465857181549121254211610),(87,1085471976418877609),(88,69520023853918551547248790),(89,1139543211977023657),(90,8523323608043005337753),(94,1148528418180472985),(96,71032915230466707928973477),(97,72846451614928575588163759),(98,4685981960860928000044),(99,140203236188269),(100,6493974559713519321196),(101,1040432681274597535),(102,128658363621468),(103,314474552710730139378796167172),(104,834397278956247015513896665092),(105,128108541313192),(109,17114652855),(110,139653010587707),(111,1906771833522811041264866190180356),(112,1270046982769172501),(113,17046683768),(114,12483231802),(116,1747438439814627332),(118,70126220861253235596574856),(119,1053945679448416410),(120,1769956437951479812),(121,4464440862148634419225),(122,131957033337000),(123,130857454854313),(124,15436021862),(125,5704810525),(127,72846562340430114905874595),(128,1474680),(129,983124),(131,572025878663094296),(132,1085491216932651161),(133,13422755912),(134,1783467236833591300),(135,16912449656),(136,121508787085469),(138,252231819058225183),(139,1139543212782067865),(140,16107110512),(141,17114587310),(142,14647097638430552924164),(143,283757564930498568),(146,109959216595029),(147,12214796342),(148,15704457322),(149,8892393620046274273449),(150,15033368672),(151,7869884445080614245877690948624413),(152,11275272232),(153,2089143),(154,17114734775),(155,15704457325),(157,224855362748446),(158,3984839030880432619548),(159,2292152473993411290722491982618628),(160,1085491217872265369),(161,13422755909),(162,15704457315),(164,213860246470686),(165,1085491219281666229),(167,217708537167902),(170,1148557009308057720),(171,9371954900226870132795),(172,12282306713),(175,6912786467),(176,25692219515670119061856277),(178,9298240003512543969374),(179,8523620414),(180,76776087754007272712732841),(184,215509513912350),(185,1751936541212688388),(187,132506722295966),(188,837769597523804217),(189,481936843282751565),(190,1085497817156591772),(192,1139539913106489500),(193,8892326051757406806078),(194,130857387548855),(195,918833841128571028),(196,139104396075189),(197,4685936897923129565206),(198,62129319632943),(199,23576045938032805247467550),(200,10847144907794660253730),(201,1085497267669508265),(202,104465954169001),(205,69825498406967),(206,130306960507064),(207,113261980065942),(208,4685981954812540526665),(210,53332018438169),(211,12282355881),(212,1035923583082487973),(213,1148541612319899801),(215,1787965338231652356),(216,3136257265096450080786),(217,139104396075195),(218,1144046255204180059),(219,1085491218744549471),(221,8523620447),(222,139104060408012),(223,16980025513),(224,72844569826326987182211224),(225,9298167887641973530644),(226,1769950939722170372),(227,130307162087580),(228,1144052859925217364),(230,6715186865960832000041),(231,4686035998008136130564),(232,13422755932),(233,8389451853),(234,17114710241),(235,15705309309),(236,9335065932721777189020),(237,1139539911093215405),(238,9408852891973916729521),(239,4686035998008270356484),(241,109959216726119),(244,1747458785141817348),(246,14462684255185053270062),(249,68727060734029),(251,8671010159969147633827),(252,131957100281924),(256,131953275003048),(257,100617462079641),(258,1044962119492493475),(259,1080961229026295973),(260,15503794345),(261,139100570427413),(262,104466155479083),(263,139103321890981),(264,1080992566852632630),(265,8892344075502637981849),(266,29621486782927632584638468),(267,139104395632809),(268,508960090381574223),(269,68725181472797),(270,14499703851815465615364),(271,571987942693027871),(273,1040444776372437175),(274,314470623480527538688530907182),(275,8523595823),(276,88521156288665),(278,314460346836157933512206548996),(279,50033483554841),(280,100067035119783),(281,8264997132317454934192),(282,69825901371477),(283,230282539674219902782530617348),(284,48853997212729816275017295943168311342),(285,15704498285),(286,216060678782980),(287,21103786617750205709054722659018194974),(289,1080966177365033058),(290,130857387499703),(291,17114652897),(292,1058472921126215863),(294,2576143350272859703855555109339166),(297,72543851211628798138712224),(303,69826572116015),(306,1085491220020011182),(307,235231579674516340720154148868),(311,626470506403232290940739928082),(312,53880298070055),(313,436900847076155469),(314,139104060137653),(316,69826572542026),(317,8634085131777171398747),(318,12175423107930568474702),(319,1080994767956271285),(320,59380204937257),(321,831929559901816493047213047884),(323,1013412732777963673),(326,1139539913106432153),(333,14647178719717258051588),(338,38386973855480580177051694),(343,76473229051235223052034201),(344,2877899263073795112969),(347,130857387417783),(349,62129588461610),(355,140200283381913),(356,571990141984759834),(368,16107602045),(373,819754099503063110),(374,139104395993275),(375,17115392661866712007551027287504863236),(376,2804202359321729925138),(378,9335137992517120098464),(380,139104395993269),(381,1139532214109118621),(384,9371765736944067092537),(386,2804179850669911613444),(390,2877975834164675854366),(400,572013784035188821),(401,72846562344933713190977710),(402,1144052859925168254),(404,1013420429224910969),(405,486422848375021603),(409,314470623812604961912907325470),(410,1135035760232996921),(414,132506654941367),(422,8892344056810604667033),(424,4631060530),(428,309512516020016581033465159684),(429,4899495972),(430,72846082662024456281907353),(432,68725181620297),(436,2190737947072354134568794595860508),(437,38388006882171852299886596),(438,4686036006804161781764),(439,140203504967863),(441,1148541614803321040),(443,1468216364308684866),(444,1468229558850879559),(445,1468229558850871362),(447,101167217844376),(450,1751970081485447198),(454,46734613487686),(455,831929559864841930209755471897),(458,131957099831356),(462,1148547113099509926),(463,8633895943756363407414),(464,38388006922677856573292548),(474,139653010145373),(475,2576101250941131395784070798860322),(482,6577430605),(484,1135017065582338117),(487,9298212981914779746415),(492,3542202753600092225566),(494,15704498268),(495,970578844264804520998457384985),(501,900819987206938678),(502,2804179850669911670788),(506,1040445327000658083),(508,129758144356522),(509,1135017063367745556),(514,104465887043737),(515,22971398560786952654913540),(517,360328106927792153),(521,12396716473473078771788),(531,53880298102827),(532,140202833592494),(538,9408897950511454011578),(540,1080987064394973279),(541,22972025817643301749407765),(552,314474552710730131132458958852),(559,139104060407995),(561,4685905389768638054430),(578,153825576596613297182540045960594323554308),(583,9298240005711567224874),(584,17114685665),(593,109961363890200),(601,242661940177835228719355232260),(605,139100503318692),(608,23576488659887275137712132),(624,7181197362),(634,1080992561953177711),(637,237712598388891330330898038788),(644,1013419879603437721),(661,1085495069048758430),(663,140203907670203),(664,140200014946343),(667,32039412254177979615526942),(677,7181344845),(679,113261980065945),(684,4612194978516494032937),(689,68008866475802078338523209),(691,1080987064260730976),(693,1080966173539655738),(694,139104127639708),(696,138554573168797),(698,15705284733),(703,12433546894731563515908),(708,76775645036649803500224571),(709,69825901379663),(710,69825901060143),(712,1080992560879296596),(713,140203505017057),(717,132507192090782),(721,138553498501193),(730,8523287544602980450359),(742,9372081028507380973679),(744,1139542659469017139),(764,1144016572147990591),(796,483363),(798,132507057873052),(805,3252501),(811,3219739),(819,3252519),(833,1085491218006483097),(834,9372081028500267262014),(835,3187015),(837,3252551),(840,3187019),(851,7181131831),(856,59380205264969),(858,274750365541539848),(863,12080996517),(865,828761848447000728),(867,139100771770522),(869,9298240005718479437935),(875,68725584338964),(877,68725584339004),(884,6174711875),(891,1139513522209980564),(893,8855256894083771007033),(903,828761848514101400),(907,12148088997),(913,123156108107928),(917,7248633924),(921,8855491099960185708638),(925,1135035763991068765),(927,69826169856038),(929,9371765728147974070329),(931,11476992165),(933,140200014946470),(935,69825901371471),(937,100617462005913),(943,571989592027619366),(947,265743168031735830),(959,819747501359702073),(963,131407411994782),(1064,1135030263614251062),(1067,69826370822199),(1068,104466155479194),(1069,139104396091548),(1075,101167217803416),(1084,62129789820970),(1086,7248601124),(1087,53881774612516),(1088,16980476085),(1089,140200014946457),(1092,7181492274),(1097,6912770084),(1098,843781),(1099,1884165),(1100,68725987041340),(1101,69826572509246),(1102,13825990839),(1107,1085470876437389472),(1109,69825498669118),(1110,140200283381914),(1112,14966317118),(1113,696325),(1114,5),(1115,999912930219860118),(1123,17114603710),(1124,8523472958),(1126,1040455223880523926),(1132,572015982655692862),(1136,572019281996030043),(1140,69826572509222),(1141,6912786470),(1144,9335137996364337193136),(1147,16980345013),(1149,16980467937),(1150,8389533788),(1156,139104396075212),(1160,132506722296015),(1161,76775275867520120086290486),(1163,1013420429359358105),(1164,16040058942),(1167,1058450378654703779),(1169,1085491220020134095),(1170,569483248557709473859642834972),(1171,139100570427540),(1172,1085491220154228889),(1177,9298240000213807407177),(1178,1058448727709048926),(1181,70126220762173494508462216),(1182,8560329682332281020552),(1186,68726725288021),(1189,131957100355709),(1190,7584178244),(1191,68726725288027),(1200,846777347407741088),(1204,7584178212),(1205,69826572542046),(1210,6174711881),(1211,15905603620),(1213,62129588314185),(1214,123707340300424),(1219,72846562218805979616288841),(1223,905325783575633975),(1228,69825297080375),(1229,69826169856094),(1232,4464440851153048338457),(1239,15705358435),(1240,130303403532450),(1242,16980345019),(1243,17114685615),(1245,876594),(1246,15503646887),(1247,69825498677279),(1248,1044962118888358051),(1249,131957302050973),(1251,1040435979809628329),(1252,130857655681133),(1253,8855274893637262729274),(1254,6912761906),(1255,7382818854),(1256,1085498367181136041),(1257,131949784834132),(1258,69826371133531),(1263,68727060832347),(1264,8264979114616651776094),(1265,855787295844130979),(1268,16980476091),(1271,130857387499689),(1274,1085498367650930864),(1278,69825498406943),(1279,69825498374175),(1280,499930348655099951),(1282,855785096082333804),(1283,279255616248537126),(1284,1058449279075770522),(1289,884741),(1293,6510256205),(1296,1148547113166889161),(1300,1085497268138532945),(1301,571989592027619350),(1302,53332421550100),(1304,104465954168985),(1306,1085498367919390893),(1308,53332421550153),(1309,572019281995718711),(1311,8855473106448706035808),(1312,572019282264154167),(1314,6107603021),(1316,109963243069509),(1317,3468402267055121195059),(1320,59379332751396),(1321,69825498677327),(1323,5704851476),(1325,1044962120968954014),(1327,130857387499686),(1329,9298194909239335002148),(1331,69826572542014),(1332,1144046262452387951),(1334,15704948835),(1336,8389091373),(1337,12147990681),(1338,68726389317673),(1342,121509458116693),(1344,855785096552505507),(1348,68727060521005),(1349,68725181227033),(1350,68725986779165),(1354,50033483948105),(1356,69826572148783),(1357,68726725238869),(1360,1040455222470893721),(1361,382846105198862361),(1362,139104395952309),(1368,8892344074404938490016),(1369,69826572410959),(1372,69825901322319),(1373,6577119251),(1377,100065961246871),(1378,102816485245081),(1379,1139542662825025693),(1383,138554371817629),(1385,508953492036362281),(1393,59929558425650),(1394,132506923622601),(1395,1139542662825377973),(1397,571987942693027887),(1398,69826572460111),(1399,14831755284),(1403,104466155479210),(1405,139100973129898),(1408,12550856857),(1409,8523096095),(1410,9298240003517442941000),(1411,3800358079344857653273),(1414,69826169856062),(1415,68725584339012),(1416,69825095778335),(1417,68725584134173),(1419,127006143865001),(1422,130857655976106),(1431,8855513644349823500479),(1433,846777347407585433),(1436,68726725238861),(1437,8389402701),(1440,846776246755098776),(1441,68727060783189),(1442,7248601156),(1443,17114685647),(1444,1080966173539803194),(1445,102266796671027),(1448,68726658179157),(1451,8892389113150460780705),(1453,139653010636980),(1455,1053968768722526319),(1457,140202632421583),(1463,900822186230194234),(1468,105011884073051),(1469,1085498367919579305),(1470,13691756725),(1471,562999986905235482),(1472,112162334146713),(1475,103366643876015),(1478,15905644612),(1479,1148547112495603902),(1480,70125667467947571359842456),(1481,102266796671074),(1485,127006949236919),(1490,103366643867802),(1491,12282282143),(1493,9372081028507381792864),(1494,139100503318676),(1495,3579082712253777256456),(1496,1135039063197188164),(1497,1297106518113787932),(1498,1135039063197188132),(1504,9372081028507381481530),(1506,9372081028507381448758),(1507,138554573144173),(1508,7600900822769125843102),(1510,1144028117624897718),(1514,121508182917277),(1519,9297996782744386895935),(1520,1085497268072218799),(1523,8781713157804248031390),(1525,72846082639502610794053768),(1527,8855473085561676226654),(1528,1135039062929571942),(1533,1135030263882686522),(1535,6715425583129563029602),(1536,1040435979876753583),(1537,8892344065607100465333),(1542,819721658272522281),(1544,138554169589859),(1545,1085470876840091808),(1547,68725584339017),(1548,130857387475127),(1549,139104060407989),(1552,123709957996697),(1555,1008916276083138632),(1556,1080992568865447998),(1558,427872753006354440),(1559,810731503931039785),(1561,1135039062526607418),(1564,1085491220154384585),(1565,104465887043750),(1567,68726054101069),(1570,905332938790838430),(1574,104465887043623),(1579,8389410861),(1582,11208081511),(1583,1013431975909335200),(1585,1080992565644075062),(1588,1080992568865972351),(1598,15436513379),(1600,1144042963648503892),(1601,1144042963649069167),(1605,139651399532613),(1607,131957100281965),(1610,113261980008599),(1611,128655344189620),(1612,1144024264971354197),(1613,846777897162866773),(1614,10403119253),(1618,140202632396974),(1619,123157382946911),(1620,76775644550206612616945737),(1627,127558852419759),(1628,508966138702258256),(1634,15101321390),(1635,9334894773939731079241),(1636,508967238280519721),(1637,9298212923639522451494),(1639,6912696375),(1640,138554571980884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1621680e108b9 0xa0626a854d0501 0xa264028c8113a9 0x8a139c47704e5) (w 0x5b443f42998dd2 0xd3c29b4005800a 0x10ac22d82271572 0x125c4df833304e6)) (q (w 0x58214ec46704e7 0x41407742a3834a 0xba413a885b17aa 0x38405440ef954a) (w 0x95414c86590d2a 0x10b44598a450bc2 0x7b2054c42b06be 0x8c458e40e1892a))) (q (q (w 0x41628185050706 0x178203dca0100f5 0x12e20f6c9cd0536 0x76208ac499022a) (w 0x83c25d41d98912 0x13ac52487b484eb 0x7644da429b8bbe 0x76435387e883b3)) (q (w 0xa9e3ea88370f7e 0xab640485f914cd 0x15144bd825f047d 0xace3f387c70aee) (w 0x318c1cf8577047d 0x233411c423f8fa6 0x199c12a80ab0ae6 0x8fc1818a2b10ae)))) (q (q (q (w 0x12d41598a99029e 0x306a055c7330926 0x98c232816b12ee 0x1e92131c2f31936) (w 0x13543e9828f037e 0x127c055828b04c6 0xab400d87330942 0x312055c1d9054e)) (q (w 0x323c4b485c503ea 0x31615e87bd14d2 0x2ac64b80ab054e 0xc0c54c823e8157) (w 0x2fbc61484a10566 0x12d400d81d9055a 0x31411fc0ab054e 0x2ac4d78b93054e))) (q (q (w 0x1a9c3f740ab847e 0x1f6c3e281d9018b 0x1782055c0ab107a 0x13543df82970ba2) (w 0x29a11fc0ab106e 0x306c3fc89c30652 0x25a44048aef14ae 0x2eb425d809b02d6)) (q (w 0x7bc16183b684c7 0x21e44dd815b0442 0x253413c8a6712d6 0x1ef4153c57712d2) (w 0x8fe055823f04c6 0x8fc05582750f89 0x1e6455187b28157 0x23ec055423f8f02))))) (q (q (q (q (w 0x98e61787988157 0x13aa156c5890fc5 0x6843d942b3847a 0x22aa0d0c7b90f7e) (w 0xae640280510bf2 0x686055801b0342 0x1f8c3ef8a390fb9 0x6860df81a0857f)) (q (w 0xb0e3ef86b10fb9 0xa1430486570099 0x119c24b89bf04e6 0x14400d804d8f72) (w 0xb1629480ab057a 0x1824167c57313dd 0x1ee424b82d197de 0x2ac16281a10036))) (q (q (w 0x89c0bd8224858b 0x1ee424b846712d6 0x25ac3de417b809a 0xe1c0bd801a844b) (w 0x2ac15e80510342 0x1ccc0dd82ac82f7 0x2ac162817b055b 0x17e4306405980b2)) (q (w 0x68402c82d082f7 0x215c1678820858b 0x125c3e787e31476 0x1f8c51d8820859f) (w 0xb3c00d42d18f9e 0x2ac0d08059058a 0x20bc269824280b3 0xb1402c84388343)))) (q (q (q (w 0x1343da40598156 0x76c64e80a0809b 0xbf402680a190b2 0x14a415e89350c1a) (w 0x329a026c01b0156 0x2820edc04d0156 0xd52050c2e5123e 0x331c22b835f06f2)) (q (w 0x1c42ef82990046 0x28417e889b1042 0x201412f814f0d16 0x128424f88250f9e) (w 0x22d40ed801b092e 0x1643bf80ab009a 0xa040b683b68047 0x97c29984ed0a6a))) (q (q (w 0x1ef40fc879914da 0xaf41128a69191e 0x1efc3d780590046 0xbf41068878809b) (w 0x62038ca670aee 0x76e00d801988ce 0x2ac03888091046 0x8e026802305ca)) (q (w 0x8c41281db1015 0x412011c0ab05ca 0x5fc2b98a5f01ea 0x1f8c168875f10ae) (w 0x7432b8284809b 0x6c00ec46713fe 0x1c60dd817b1332 0x2ac011877f009a)))))) (q (q (q (q (q (w 0xd440d7404d80b2 0x18e4525842b013a 0x183400d8467145a 0x53c3c186d50376) (w 0x1f2c57689fd1532 0x8c02687c70f9e 0x66c3f4404d8156 0x13402cc7d5104a)) (q (w 0x8c15680230156 0x2ac3dc40238156 0x14403582ae809b 0x2ac02680290fea) (w 0x72026c2e50046 0x134028801d892e 0x1f22026c01b057a 0x244c455808b0412))) (q (q (w 0x2fc02686d50f9e 0x8c15a81ad05ca 0x2012026c0ab0036 0xa343fa846512ea) (w 0x1ed2035c7b90052 0x1ac00d82bd003a 0x1a2045c0ab0046 0x15b43a38af707f2)) (q (w 0xa92082ca73158a 0x22ac11387cb08ce 0x414045801b092e 0xaf401180ab00d6) (w 0x9f43de404d809a 0x97c4ff813b0d32 0x1ee413d87af15da 0x1fe452b880880d7)))) (q (q (q (w 0x249c0b5809b12d2 0x1ac01482ab158a 0x13602680230156 0x2ac412829d1015) (w 0x1ae026801b0a52 0x202a045c04d0f7d 0x2b143fd816b10fe 0x20dc26a808b0052)) (q (w 0x136011804d00d6 0x6181800110ad 0x1ae3e787e3043e 0x22e055804d16b5) (w 0x1f3c3f1825500d5 0xa3c0df87a280d7 0x2fc05587cf00d6 0x1ae011808b009a))) (q (q (w 0x18ac0088ad30091 0x10340b881490726 0x1f2454c89fd06ca 0x4636a87c70f96) (w 0x44035804d00e1 0x13405f806b15da 0x164011808b0052 0x1d2008c0ab009a)) (q (w 0x4406e87b105ca 0x21e43de40238156 0xc4457d81cb14d2 0x4401180dd0f62) (w 0xc4457d40238156 0x13638b84ba8093 0x1e1a02cc0110046 0x1b413f806b8196))))) (q (q (q (q (w 0xfe40fb89b080e3 0x300410340758e8e 0xa5c03a889d0086 0x22e17e8c4c8087) (w 0x208451f889b139e 0x2de461d41058156 0xa5c38786c30036 0x16402181050277)) (q (w 0x8c25d82f30156 0x13400841058022 0x1d444e80b482f7 0x80c0d4875280eb) (w 0x14fc1e58b80816b 0x5ec3a3806d02ea 0xbcc599856d0302 0x4140bac0110976))) (q (q (w 0x25a43f341058046 0xbf448c8c1882f7 0x32c61d80f5188a 0xa5c03681a3040a) (w 0x606008802300b2 0x5ec036816302ad 0x1d1c024818118d2 0x12ec0b5810500b2)) (q (w 0x8e05580110046 0x2d202cc22b040d 0x2d60168753137a 0x134082c0230f7d) (w 0x4ec412404d8022 0x44082804d0156 0x2d43fd404d8046 0x20dc40584d510fe)))) (q (q (q (w 0x41425d817502d6 0x460088023009a 0x1f12011c89d0445 0x82c516404d8022) (w 0x44055882b1022 0x2d600d804d0552 0x1bdc03483130181 0x1ec66440a18142)) (q (w 0x2b8c31c811502c2 0x13cc05087ef04aa 0x26c23382190f5a 0x1f6c3cb8811034a) (w 0x126409f407b907a 0x12c0c682ef0aaa 0xbc44b4807b106a 0xd7c3cb81a5013a))) (q (q (w 0x200421582190042 0x28e42338a2d148a 0x210c026882b0dfa 0x1f6c05a87ad051e) (w 0x6c05580111022 0xa5c03a80428097 0x2044516801a8087 0x20ac0258bad0136)) (q (w 0x4602680ab0022 0x2d1c4db811b1949 0x13600380108097 0x134008804b15cd) (w 0xfcc6108b408097 0x231c25381d5165e 0x83c2448009048e 0x134179801111ee))))))) (q (q (q (q (q (q (w 0xd5c5c640118096 0x1d600881008097 0x1ae036806b0489 0x6a03dc1bf00e9) (w 0x2dea050c0f911c2 0x24ea055c5950abe 0x2d614f8159007e 0x22cc21584710965)) (q (w 0xd943d7803b0a96 0x6c53687bd0f66 0x2cc05a80ab035a 0x1ed403d82510a22) (w 0x1ee451c87b28183 0x30408ac01b020b 0x46e5a589ba8183 0x2d406080511012))) (q (q (w 0x1ec055851104a2 0xc6c1a440ab8412 0x29f422f40b5829a 0x1e2060c5e11696) (w 0x2d2c270827711b2 0x1f2c40387890fbe 0x181402888090bf2 0x150c14d400d801a)) (q (w 0x225c00680c10bc2 0x2cc47d89af0036 0x702006c0ab00f6 0x21fc39f816b02fe) (w 0x9443de87b30f76 0x1ed414f89af0166 0x34055807b11f6 0x3603d80250f8a)))) (q (q (q (w 0x111c17a8ab10379 0x340a98117056a 0x41415c400d80f6 0x1ee419087ba80f3) (w 0x183417e81948167 0xa7c0598805092e 0x1ec006802500f2 0x943e2801b0156)) (q (w 0x23c4484407980f6 0x2ca060c2510a3a 0x9414480ab001a 0x1e4060800d0156) (w 0x943e2801b00f6 0x28e4408400d80f6 0x85c00640799002 0xbcc0aa400d80f6))) (q (q (w 0x26643f3407b8022 0x10c05040ab8fa6 0x12ec179812d0232 0x440718075001a) (w 0x8cc02c8c3a8087 0x10c27a860b05fa 0x38c03a82f30976 0x402021c011001a)) (q (w 0x10e008804300f6 0x166021813516b5 0xa22050c0430366 0x24443e287b90032) (w 0x39c088845f0b9e 0x79c4f18ba71792 0x1afc6098347049e 0x124580801b0e46))))) (q (q (q (q (w 0x16417283110d8e 0x10e02181350142 0x23dc44082fb038d 0x2752021c043052e) (w 0x1ed2024c7c51906 0x12429485bf053a 0x1f1402680250f72 0x1302024c04d004a)) (q (w 0x26fc01d808f0756 0x28b4152845d08b6 0x161c11388ab08ce 0x1ed401dc4970c12) (w 0xa7440440598da2 0x16602685bf00b2 0x157c57289e9057d 0x13401280dd00b2))) (q (q (w 0x943e280490f72 0x126080801b009a 0x161c1c2869b0505 0x119c4ea8a1b137e) (w 0x1f3c3e987cb092e 0x1660c480ee809b 0x23e41186a70fc5 0x2ac2fc86d90075)) (q (w 0x23c24b88ab1332 0x31441e403b809a 0x6c2df803b0fb6 0x12400880590312) (w 0xee00880250086 0x10c02480590105 0x2b1c053404d8076 0x13b40b58ac504d2)))) (q (q (q (w 0x2904072405985e6 0x38c026811900b2 0x4dc02181270092 0x13601d81450252) (w 0x124026802500f5 0x40c00c812c809b 0x11c179815501c6 0x6c024803b009a)) (q (w 0x640cd80e48033 0x134023815501c6 0x10c093804905e6 0x17ea00cc03b025a) (w 0x974137808508ca 0x1ed43d889bb0c72 0xbb426a82810da2 0x1e643de87810032))) (q (q (w 0x9c284403b801a 0x343d782a105ea 0xa8403e400d82a6 0xec0068018804f) (w 0x1ef4136811a801b 0x3600c82ed001a 0x1a4005814d0689 0x6447d800c8077)) (q (w 0xbe4008400d80ea 0x32008c00d0032 0x764041801904ea 0x640068009028a) (w 0x144449e40098022 0x8ec027400d84a2 0x3c2008c0090f86 0x5fc4d0816f01f6)))))) (q (q (q (q (q (w 0xe3c1b8869d0a16 0x1e043688799047e 0x3da00cc7b306ca 0x1ecc1b080190a22) (w 0x1ed4008859515ca 0x2425a85bf0f86 0x66048801a8023 0x5da008c0110201)) (q (w 0x62021caa10a1e 0x1b440088047817e 0x463da80090f86 0x6a024c1590a11) (w 0x2540d8404d961e 0x2c0c002804d02c2 0x29d407484510d0e 0x1b4413187991516))) (q (q (w 0x17843dd858b03a6 0x243c08c7d0f86 0x120c0fd8266800b 0x17cc305860909ee) (w 0x8ec5af83dd10fa 0x21c0e98c7d0da2 0x16600487bb0f86 0x13bc5a281fd0029)) (q (w 0x30b408f860c802b 0xdc4475815f031e 0xd5c1d183990066 0x21c0e98a8b002a) (w 0x166a019c5e10b16 0xa2c12889d1016a 0x140d681690066 0x108c3dd8c7d0f86)))) (q (q (q (w 0x1e0402c826d0886 0x1601380090f8a 0x1764125801f04c9 0xe6c1ab8b450a86) (w 0xbac5ff83710ae6 0x108c3dd8c7d007a 0x322013c0110886 0x18f42b9859b028e)) (q (w 0x64c12889d10a86 0x1f0c02c80270067 0xdaa013c0090022 0x2436887c3036e) (w 0x1ebc013801b08de 0x1f1400887c3000a 0xd6400d40058012 0x1ecc368879902da))) (q (q (w 0x9e00487810f86 0x166c0cc807f0bb1 0x94414f80b50382 0x7f40b5802700eb) (w 0x1ecc1b28b450a86 0x34c514840a804f 0x1eec63e879917fe 0x8da03dc7810f66)) (q (w 0x6b44ba85e11516 0x1e0401387af00f6 0x150c43f80590da2 0x31f43e18365168a) (w 0x11c00487bb0f66 0x1f0c36887c5000a 0x3312002c0090022 0x108c61c84d116ae))))) (q (q (q (q (w 0x9400240118886 0x4ba002c1010f6a 0x1eec04384510292 0x26fc36885bf15ca) (w 0x294c2fa855d0476 0x1f0c23c80070f8a 0x1f0c3dc89450012 0x2c5c3ec40078012)) (q (w 0x1a013c0090fda 0x1408a87b5000a 0xb843e140058f6a 0x174a002c009000a) (w 0x28a003c4230a1e 0x43432e864b1766 0x92c005404781e2 0x6e41c5836880b3))) (q (q (w 0x7ec12084f10b96 0xdb44ef847307da 0x15442f980fd1566 0xd4023407b91fa) (w 0xc0c10f824c808f 0x2bac195819080ff 0x199412a83030ebe 0xa92047c0f107da)) (q (w 0x331204ac8ab044e 0xa9c41d40a18186 0x155c59c40a38012 0x175420d80588157) (w 0x17a02cc59b0ba6 0x12e21181930096 0x74c228822d1621 0x17e53884d30b16)))) (q (q (q (w 0x17c059c2d91625 0x30e2ae821c8183 0x1eaa062c0090fd9 0x243ff40c98012) (w 0x396004884881bb 0x20ca073c0091051 0x2442040ef8012 0x406004880e81ef)) (q (w 0x43a082c0090f29 0x243ec410f8012 0x456004883a8223 0x2b3a08bc0090df1) (w 0x245ef411b8012 0x49e0048bc6823f 0x2ec2097c00917f5 0x241e741358012))) (q (q (w 0x4fe0048bf08277 0x2eaa0a2c0090e75 0x240e441478012 0x55e0048bc482ab) (w 0x2ed20afc00914c5 0x2461941618012 0x5a60048cd082c7 0x332a0b7c0091821)) (q (w 0x2442841758012 0x5ee00483c882ef 0x2c120c0c00907f5 0x2449941898012) (w 0x63e0048684831b 0x17320c8c0090d95 0x2419a41958012 0x66e004848e8333)))))))) (q (q (q (q (q (q (q (w 0x15c20d1c0090649 0x242d141a58012 0x25e00480968353 0x2f0204fc009013d) (w 0x240b241af8012 0x6ce00481c282cb 0xb32004c00900a9 0x166419140558622)) (q (w 0x11439f407780ee 0x252022cb0d1336 0x77a04ac49708d2 0x6de2348497116a) (w 0x53421184a918bd 0x54c6098cc48373 0x8245c841bb9252 0x6f621184430702))) (q (q (w 0xe820dfc4691009 0x1220e1ca8d13fa 0x2543f1407d80fa 0x7264e587e2838f) (w 0x3c420380630b91 0x17c4237880480c7 0xc1c58841d5929e 0x77e02f882a83b3)) (q (w 0x73a0e3c1c70fdd 0x2bac49241cf88d2 0x208424b807283cf 0x26fc0a441f78182) (w 0x25143a785f50056 0x1f8c09785bf010e 0x7e60d787e50fbe 0x6a060c0c10035)))) (q (q (q (w 0x201c5a881fb853a 0x7e444b80c11042 0x30c0b842038b7e 0x2a344fe874f0b1a) (w 0x51c0aa813f128a 0x30e44b81f90406 0x24431c82a30855 0x134c62b801b145a)) (q (w 0x204441587ef076a 0x30e44b80c3106a 0x402101c35f0429 0x3bc07280e7046a) (w 0x261c3ee40c38186 0x1f9c05a80330b36 0x1f7c022814b04a2 0x162c14b826d035e))) (q (q (w 0x13ea019c00509a6 0x17cc5a282d90406 0x80e2698c570be2 0x225c06180c10065) (w 0x110c6228bea8067 0x21fc44987dd06ae 0x219c01e80bb02d6 0x6bc3ef807d0162)) (q (w 0x30400284d3052e 0xce44b80c30066 0x150c11d859b0bb1 0x17c423782028163) (w 0x2c205dc4d3187e 0x140a58297016a 0x178412e8084816b 0x1f423787970c72))))) (q (q (q (q (w 0x2ec2a888430036 0x315c01988110fde 0x30c25a84d3112e 0x212019c005052e) (w 0x11bc36b8639013a 0x1f43c7801b0177 0x80e00286eb052e 0x20bc102c36d0035)) (q (w 0x201c3758a710406 0x30c01987e5106a 0x70409d8c5c8067 0xa5c077825100ea) (w 0x15fc2094075800a 0x102c583816d077e 0x5ac2a180750192 0x3740bd815f0d62))) (q (q (w 0x134c2c58117096a 0x1d608285bf01de 0x2d1407d81fd01e1 0xf45f5835709de) (w 0x764522804b02e2 0x110c0dc801b188a 0x163408b807d00ea 0xa5c07784d30b16)) (q (w 0x22c305404b800a 0x3940258195139e 0x314061800501de 0xf62019c0330202) (w 0x278412a804b843e 0x7e40fb81c30f9e 0x22540438c570b16 0x79a03ac03309a6)))) (q (q (q (w 0x27fc59d8a5304aa 0x201c5388479151a 0x1d43f288210fa2 0x333c3ed40758066) (w 0x1d403ec8350fde 0xc1436b40758066 0x1f7c00d808b8db6 0x30e2698c57112e)) (q (w 0x74c06188970181 0x2bac464804a8183 0x1f44181825500e6 0x2ec048404b8fca) (w 0x201c0258a7100e7 0xcc06086eb0fca 0xcc03e8075096a 0x1d666781108097))) (q (q (w 0x12c01980ef018a 0x1b5404887ca8067 0x60ec80bf0002 0x12e30588ab147d) (w 0x12600289170091 0x1f636a836d0fa9 0x3063e786d5039d 0x54c155844701a9)) (q (w 0x315c1f640c3800a 0x706012803282db 0x120e1c0910f11 0x277c3fa40bd817a) (w 0x2440b441e78ff6 0x225c0e0801b08d2 0x70400d81d50ace 0x24440541f7817e)))))) (q (q (q (q (q (w 0x2f404f41f98de6 0x404233842b02f6 0x39c06280330036 0xd3c5bf40bd83ee) (w 0x7b412d843b0582 0x3a408686910006 0x7fc36b842b0786 0x11a4546889902d2)) (q (w 0x75411d85290ace 0x6c0e48897027e 0xddc47540038382 0x1d2c0e2817f0d12) (w 0x27c0d4863906be 0x1408080ef022e 0x6cc2158219013a 0x39c00d810108ce))) (q (q (w 0xc062810501ee 0xe0e08033017a 0xdbc0ee894b0685 0x27e0028297063a) (w 0x23f42f9847502d9 0x225c3f28b4909a6 0x2f60e0801b0156 0x32e2086c1c10341)) (q (w 0xdcc40388090806 0x49c1ee846508de 0x43400d84430922 0x7040018033013e) (w 0x12442ba8080827f 0x14a040c0030066 0x3c440387f10b22 0xb6423782110946)))) (q (q (q (w 0x26bc1ca83dd09d6 0x225c00d80ab024e 0x43405e813f1512 0xcc0e08003013e) (w 0xc01984910102 0x30845b1825280a7 0x2060a984a7088e 0x954088853102e9)) (q (w 0x12440c881151112 0xc019800501de 0xe02981c1018a 0x6a019c0610009) (w 0x2b940eb405383aa 0xcf400140618006 0x2f628781bc8157 0x184055810d8042))) (q (q (w 0x202a030c0050006 0x73c2b340ab86da 0xc12481a303aa 0x4fe45a801b00c2) (w 0x20920bac8b506d9 0x68c0e787e306da 0x15ac2da807c8323 0x2d0c40841a18006)) (q (w 0xe040d081b48367 0x4fc00d80610006 0x204405587de827f 0x2ac23783dc8157) (w 0x18409f88b50036 0x22d423780aa827f 0x31c04f81d48343 0x8c44e4409f8036))))) (q (q (q (q (w 0x169c1ce80c783aa 0x7520dac01b0b26 0x6d40dec23b048e 0x27c00d83810412) (w 0x1860018061027e 0x1f5403fc25500fd 0x7cc1b2813c813f 0x3f43f487dd0fbe)) (q (w 0x4fe5a485f10be6 0x6fa0daca71008d 0x6dc40241bf88de 0x4c03941b79022) (w 0x6fc2fa81ff036e 0x1e7a009c1d5038e 0x1fc440887df036a 0x184237847508e6))) (q (q (w 0x32c1fa8be6836b 0x2f8429c853b03ca 0xa5c009814b146a 0x942ca801b04da) (w 0x1f2a065c0050006 0x13cc40887df00fe 0x1fc1f541c18006 0x326423785bf09e6)) (q (w 0x14a40e0846f16de 0xc01280610196 0x14aa065c01b0b7e 0x300c4b0831b0b9e) (w 0x9b414b801302a2 0x18f400180250036 0x14065856116fa 0x17c423781c08027)))) (q (q (q (w 0x14a406585430026 0x4e01285bf0036 0x13cc421809f0fd1 0x5d40d9409f8006) (w 0x27e00d8529013e 0x7540b48a390acd 0x164c065c1e7037e 0x6b4044813f013e)) (q (w 0xc03080130036 0x1414b80708113 0x6c04f856a80e3 0x27e001801300e2) (w 0x169c2c980c70a09 0x22407a8071013e 0x18400980030036 0x2262a88a128027))) (q (q (w 0x27e3ee8c170fbd 0x5b2055c6df0155 0x3f43f384d5078a 0x8ec50983dd0be6) (w 0x1cac1b1808e818f 0x5140bb83b5184e 0x8ec2f98a130be2 0x5345e680ec811f)) (q (w 0xd3445380af007e 0xb5416c82d7011e 0x18427980c70be6 0xaa40d680130476) (w 0xcc00280030a22 0x2042019c0030a22 0x754237897d0002 0x334020823b0036))))))) (q (q (q (q (q (q (w 0x11a40da81c28003 0xc06680010036 0xcc063823b1426 0x6a000c01300c2) (w 0x8ec00085f10342 0x6f400140018026 0x6000801b0026 0x4e05588b30321)) (q (w 0x22ac26a8a4b0bc1 0x39c24b846704e6 0xcc19e810c8067 0x39406280030036) (w 0x1400081010b7e 0x324068838e8067 0x41401f809d001a 0x5ec06e85bf022e))) (q (q (w 0x60451c8a950092 0x3606e817b01f6 0x44412a89bb00fd 0x37400d81a9001a) (w 0xc27981010066 0x42df80e5018a 0x15cc0bf8a5e801b 0xce08888570ebe)) (q (w 0x5bc0cd842714cd 0x1aa01fc0f7022a 0xc01f8005052e 0x400680e5018a) (w 0x39406280030066 0x1c400140338002 0x39400680f70146 0x19a411c403f8002)))) (q (q (q (w 0x87c464857300ca 0x44408f825510ae 0x3140018a99007e 0x3407b803301ca) (w 0xce012800d8002 0x145c51089bb0229 0x3840f580de807f 0xf3411e805b0202)) (q (w 0x14ec05682ff034a 0x8c41d28767140e 0x297c21a80e702fe 0x5bc26b85930b4e) (w 0x6c08b85e10c72 0xe04062811104aa 0x40018021020a 0x44412a803f000a))) (q (q (w 0x314001800d01b6 0x6a2010c0010066 0x9542f0816f0b26 0x37406280db0222) (w 0xc000800d0042 0xe02180bc8003 0x9b43f180950035 0xb0c0a4802a801b)) (q (w 0x2644ff87df025e 0x263c269874f005e 0x1fbc3f1800d0f8e 0x16fc00087e50db2) (w 0x1e34546805e801b 0x86364878f0f2e 0x11e44df80870291 0x1e3414a87890cee))))) (q (q (q (q (w 0x253a015c78f0f2e 0x16642eb40338a86 0x32540cf403f8832 0xcc01f4043800a) (w 0x29c405d403387ba 0xac01988050dce 0x14740ac801b037e 0xf6c12881ad04da)) (q (w 0x2082015c1a70086 0x73c03c403383be 0x225c00d80b30066 0xae00680010056) (w 0xce3d182930f19 0x840e782930f59 0x2012010c8970066 0xbf4408803f9156))) (q (q (w 0x8405f84050122 0xac00d8005112e 0x24a010c00d0002 0x315c55d8433187e) (w 0x1f6c645881109a6 0xae44b8835076a 0x1b24030c74f019d 0x1964fe8a8d0f1e)) (q (w 0xa443e886d500c1 0x18654689fd00ca 0x1963e782910f19 0xfa030c74300c2) (w 0x2cc048802b0bf2 0x2fc014801b112e 0x84006800100c2 0xa3c3e7400d800a)))) (q (q (q (w 0xa4c36640218f46 0x1f1a015c107039e 0x201a01fc7850522 0x2a6c23a87df00be) (w 0x12030c8970be2 0x1c6024806b86fe 0x3403cc0010516 0x14109834c80ff)) (q (w 0x10841ae8ab0811f 0x23c09c833116fa 0x111c0a98683069a 0xa443c4408f800a) (w 0x67461c40938f96 0x1824305849305fa 0x2564e881930ae6 0xa44059805f0fa1))) (q (q (w 0x27c21580170386 0x1d0c049846f012a 0xa2c03f801b011e 0x1e5a02fc00d0002) (w 0x1b203fc7ad0526 0x248c662889d1502 0x2fac00f84431872 0xf422181b9188a)) (q (w 0x10a00fc0050092 0x2d42e9824b0b32 0x34c03085430332 0x12403f801b003e) (w 0x34000828b0296 0x2ac2030c00500be 0xd245be82fd0306 0x2dc084824b0696)))))) (q (q (q (q (q (w 0x54c020807f81aa 0x1dfc1808029088e 0x4145805f00c2 0x59a006c005001a) (w 0x39c072840505fa 0x1d4024800d000a 0x17e00680c501de 0xa4c064828b00d5)) (q (w 0x34000805f020a 0x17e0d480dc801b 0x18606482930209 0xa2c011859f0309) (w 0x2012011c00d0002 0x1ba035c091039e 0xa2c0368005032e 0x412006c00d0002))) (q (q (w 0x442037c1110522 0x6a03ac0c9051e 0x8403a83010056 0xae0008023001a) (w 0xac0a9844700fd 0x1dfc18080290082 0x8c000828b001a 0xa443e4400d800a)) (q (w 0x125c0e781648047 0x68c0a388970036 0x15cc15b402b801a 0x68c4e382fd0c16) (w 0xae002802b001a 0x1bc009c0130035 0xac00680010052 0x34009407f800a)))) (q (q (q (w 0x2a641588392811f 0x3dc0c689fd1192 0x47c08080dd02f6 0x2fc0b1808f01ce) (w 0x1fc01581a3035a 0xa44060407f801a 0x23f437d408f820e 0x1bc032809308f2)) (q (w 0xac006800100fe 0x12ca032c0790057 0x134c0e981210316 0xc0c10d858d08c6) (w 0x17ca03ccc171332 0x7cc1b28551027a 0x1e4654407f905e 0x1e644b821b00fe))) (q (q (w 0x202a01fc03f0001 0x3405f86f30032 0x6404482048033 0x3401681ad027e) (w 0x120409e4019800a 0x15442f988fd05b2 0x1fbc4088c8b1086 0xb40d6800d0032)) (q (w 0x7c41644019800a 0x52422c80e90596 0x76454a897501f6 0x183412f88c90036) (w 0x5ec07b80dd04aa 0x394088811f0202 0x19400c8117018a 0x66002800d005a))))) (q (q (q (q (w 0x4f41b280230945 0x23f42f984830902 0x1bec049806f0aa2 0x1a742c080368047) (w 0x101c07885c50b96 0x120416b8a131532 0x23f41c385f30906 0xfc37d80230aa2)) (q (w 0x643a1806f0126 0x6b401584b500ca 0x22da00cc00d0002 0x2e42a782fd1162) (w 0x414580291462 0x8e002800d0346 0x28c417e804b0035 0x340d180010516))) (q (q (w 0xac5cd85028057 0x28c417e860b0ae6 0x3d40d180010516 0x8e00680230032) (w 0x1d4010808f0035 0x68c00c80010046 0x4c0304021801a 0x3400c80010042)) (q (w 0x62414780788027 0xca4180807502ae 0x40d781550092 0x4c25a8019001a) (w 0x1240094021800a 0x270413083408047 0x140058a5b196e 0x15cc42b807c8057)))) (q (q (q (w 0x6c01583830a06 0x30c06b806d016e 0x840098153088e 0x1d418081790516) (w 0xa407a80410002 0x1400680190046 0x29c445980728027 0x36006856b0156)) (q (w 0x863c982930f4d 0x4c030800d0035 0x1e9a006c0190002 0x1e7a009c7d5051e) (w 0xa4c3c44019981a 0x4cc00640238f3e 0xfe012800c8057 0x3404080cb0035))) (q (q (w 0x126002802d007e 0x6c0df88fd03f1 0x19651c80e68097 0x12408080dd0102) (w 0xfc016800d0036 0x9437d4049800a 0x1bc049846f11fa 0x124015800d0036)) (q (w 0xfc025402b8002 0x23f40094049817e 0x6ac00c846f007e 0x3400d80010092) (w 0x220c03a40138056 0xac00680010026 0x23f40104013800a 0x6c0198469004a))))))))) (q (q (q (q (q (q (w 0xac009800d00c2 0x66450240218002 0xa2c010836f03ba 0x4c3bf831d00c2) (w 0x14006802b0002 0xf1407e816c8003 0x8ec1ee89af0be6 0x3644b8001057a)) (q (w 0x22d4048806b1021 0xc5408440138036 0x860a98c13068a 0xaac16f80bf0026) (w 0x4e0028001058e 0x41638b010051 0x8402f402b800a 0xaac16f80130056))) (q (q (w 0x7e2009c0050002 0x2fc010c01b1686 0xae009800100a2 0x16042e0837b0719) (w 0x7a412f80630d0e 0xd6c27980270aaa 0x9ac0b5815f14a2 0x2a540c080fb0136)) (q (w 0xb7c15e80e50036 0x3dc08b81ad0556 0xac06e817b0026 0x140008051005a) (w 0xc5c0468064804f 0xac06e80270036 0x416f802d00a2 0x80402a4027800a)))) (q (q (q (w 0xaac16f83110686 0xfb42f9402b800a 0x15642a88b3b08fe 0x1fc440281691016) (w 0x415e86df0f3e 0x2fc01580290042 0x1400980270002 0xb604486f28043)) (q (w 0x1e7c408801900f5 0x6c0fc8b430dbe 0x405f8021050e 0x660028013004e) (w 0x9ac1a080a50451 0xc5c57b87470402 0x1415582df115a 0x7401581108043))) (q (q (w 0x40407b82bd01ce 0x9c010801901ca 0x7600d80010026 0xa4020856301b9) (w 0x40400e8153050e 0x4c01380210032 0x4e00280010556 0x1200cc2a90009)) (q (w 0x9ac002401d85be 0x9e14b80048043 0x12014c8a70009 0x1c3c002402b90ce) (w 0xfe0c380048067 0x12020c8ad0009 0x4ac002404995ee 0x1605780048097))))) (q (q (q (q (w 0x183202fc07b0f3d 0x22a030c4a10616 0x10ac0ff80170786 0x11bc00082bd0bea) (w 0x4028801b002f 0xc4c0f0804880c7 0x144031804e8093 0x18f403b404f8002)) (q (w 0xa4128803b02a2 0x11bc00b85f080a3 0x11a031c01b002f 0x1e7c00887f114ea) (w 0x1e240118811100e 0x11a423984750dbe 0x4c232846f037e 0x5c0db40658036))) (q (q (w 0xd435a845080d7 0x1e7c3f881131572 0x1640118811100e 0x4c06980170386) (w 0xca01ac04f00d6 0x2c426780ff067e 0x108c221859b0016 0x150c0ff80350372)) (q (w 0x12400985f10bea 0x6c03580a100ca 0x225c000801d009e 0x6c00b81548067) (w 0x94019c00d0066 0x12444e981d4806b 0xcc02cc01b00c6 0xfb2006c00d006a)))) (q (q (q (w 0x3cc02340338502 0x17cc2f880eb08e6 0x1e7c02e85430c7a 0x8c40886df0f12) (w 0x1ac00b87f1096a 0x4c000801b15ca 0xd6027800d0b2a 0x11cc40480330f3d)) (q (w 0x3f4027801b002e 0x8ec1ee85f31426 0xce00082bd006a 0x8c408805f1015) (w 0x4c016801b002e 0x8200bc04f0066 0x1540138c9d0e8e 0x860098001174a))) (q (q (w 0x27d2011c0ff00ad 0x2e1c01d803f0b3e 0x64128811b014e 0x7400985110096) (w 0x14bc000402d8002 0x5a019c017001a 0x6c0de803300b2 0x39a006c00d002e)) (q (w 0x34072810103f6 0x1200bc5bf0a52 0x400e80210622 0x5458380dc8067) (w 0x1194238835f0022 0x1840b880a9038a 0x14a408b8ab9005e 0x4c0828a451576)))))) (q (q (q (q (q (w 0x6c26985e104ae 0x3401981110202 0x7400c8050802b 0x5400b402f8092) (w 0xc3200ac00d01ca 0xfa4474808704e2 0x6540c784f70246 0x415e80f702ca)) (q (w 0x3407784d301ca 0x2c341388044806b 0x415e858b139e 0x4ec00684d301ca) (w 0xd400a811501ca 0xc200ac00d01de 0x5c01780330046 0x5400080490b2a))) (q (q (w 0x3940ed80e6802f 0x340808001003a 0x7458b80208047 0x7a415940218002) (w 0x5ec0c080fb013a 0x4040098105022e 0x2b0c5044031801a 0x331401888cd00da)) (q (w 0x97c559814902e2 0x6c010811100c2 0x12400b80f70046 0x7400680e50026) (w 0x37200bc0150002 0xc0d880f107be 0x95c12c808508e2 0x16fc0098105022e)))) (q (q (q (w 0x860068101096a 0xa0401080330221 0xb406489bb0a96 0x5408080230036) (w 0x560068017022a 0x8840f7815b076d 0x66c13c896b14ce 0x5407b8161026a)) (q (w 0x415e8017022a 0x9400ac00d01ca 0x2a40218110802f 0x124c24a8499171e) (w 0x404073809708ce 0x12421481150036 0x10406c8317022a 0xb340e582bb0002))) (q (q (w 0x134c000801d062e 0x5c07b801501de 0x19c0004021801a 0x2eba010c0150042) (w 0x15ec01b814f08ce 0xe42e285cb0af2 0xbc434f81f50c56 0x47412c848502e6)) (q (w 0x26ec088815d06be 0x49c0b0813512f6 0x8bc0108115001e 0x3dc08b8001057a) (w 0x4c0828a45002e 0x5400d800d0202 0x5c007806e802f 0x54009800d0002))))) (q (q (q (q (w 0x4b2006c10f0003 0x22d400680e3039e 0x1c2007c0010036 0x134c04140138032) (w 0x40e840158002 0x3e40098014802f 0x5a009c001001e 0x40c2378027003e)) (q (w 0x134c0418001001a 0x4c00d800f01f2 0x5f401540138002 0x129400c81931872) (w 0x5400081e2802b 0x1409b815100d2 0x3e401780290282 0x2faa002c001003a))) (q (q (w 0xdf40a8805b07aa 0x4400584cf0012 0x108c00e80490142 0x7a004c4430372) (w 0x2409481cd004e 0x4c400e81bb007a 0x5a004c00101f2 0x4006810308de)) (q (w 0x4c00280e30012 0x94000801b001e 0x28e4572810a800b 0x40c00d8005025a) (w 0x40a004c001026e 0x240038143009a 0x1409b85950a86 0x340298001001a)))) (q (w 0x1c0018124800f 0x40c00d846f000a 0x462001c00d0002 0x32001c0030002) (w 0x40a001c0030aa2 0x3400d80031536 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h107 h114 h122 h123 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2467024 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),Z2005,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1370 u89 89) u123 123),Z2346,Z3610⟩,⟨(R u70 Z664 70),Z1546,Z2630,Z3939⟩,⟨Z900,(R u107 Z1780 107),Z2814,(R Z4016 u26 26)⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u7 Z1124 7),Z2051,Z3319⟩,⟨(R Z442 u26 26),(R u96 Z1407 96),Z2398,Z3696⟩,⟨(R u7 Z704 7),(R u96 Z1570 96),(R Z2695 u114 114),(R Z3957 u106 106)⟩,⟨Z937,Z1850,Z2839,(R Z4039 u109 109)⟩⟩,⟨⟨⟨Z190,Z4163,Z190,Z190⟩,Z1176,(R (R u107 Z2221 107) u123 123),Z3385⟩,⟨Z528,Z1434,Z2465,Z3899⟩,⟨Z752,(R u96 Z1634 96),(R (R Z2752 u113 113) u125 125),Z3977⟩,⟨Z998,(R u6 Z1923 6),Z2862,(R Z4060 u26 26)⟩⟩,⟨⟨(R u7 Z287 7),Z1312,(R (R (R Z2301 u41 41) u61 61) u173 173),Z3489⟩,⟨(R Z601 u5 5),(R u96 Z1509 96),(R u57 Z2505 57),(R Z3918 u106 106)⟩,⟨(R u1 Z809 1),Z1704,Z2782,(R Z3997 u109 109)⟩,⟨Z1045,(R u7 Z1967 7),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R Z4081 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1097 70),Z2022,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1374 u89 89) u123 123),Z2371,Z3644⟩,⟨(R u70 Z673 70),Z1552,(R Z2645 u123 123),Z3943⟩,⟨Z907,Z1800,Z2821,(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4145,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),Z2061,Z3328⟩,⟨(R (R Z472 u73 73) u106 106),(R u96 Z1412 96),(R u107 Z2415 107),Z3757⟩,⟨(R u71 Z717 71),Z1575,Z2700,Z3963⟩,⟨Z947,Z1866,Z2844,Z4045⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4167,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1196,(R u107 Z2257 107),Z3413⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1451 u61 61) u157 157),Z2483,Z3903⟩,⟨(R u96 Z771 96),(R (R u96 Z1638 96) u128 128),(R u50 Z2758 50),Z3981⟩,⟨Z1003,(R u70 Z1938 70),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4065⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1320 u89 89) u122 122),Z2332,Z3505⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1514,(R u50 Z2560 50),Z3924⟩,⟨(R (R Z840 u89 89) u113 113),Z1715,Z2793,Z4003⟩,⟨(R Z1054 u69 69),(R u7 Z1976 7),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4122 u106 106),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),Z2034,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z376 1),Z1385,(R (R Z2380 u106 106) u109 109),Z3661⟩,⟨(R u70 Z679 70),(R u96 Z1561 96),Z2680,(R Z3947 u26 26)⟩,⟨Z921,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2830,Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4155,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),(R (R (R Z2142 u41 41) u58 58) u170 170),Z3372⟩,⟨(R Z496 u43 43),Z1416,(R u107 Z2427 107),Z3824⟩,⟨(R u71 Z726 71),Z1586,Z2713,Z3969⟩,⟨(R (R Z973 u52 52) u148 148),Z1881,Z2849,(R Z4049 u26 26)⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1207 96),Z2267,Z3425⟩,⟨Z574,(R (R Z1479 u89 89) u125 125),(R Z2487 u128 128),(R Z3907 u26 26)⟩,⟨(R u96 Z781 96),(R u1 Z1650 1),(R u50 Z2764 50),Z3985⟩,⟨(R Z1025 u5 5),(R u70 Z1946 70),Z2904,Z4071⟩⟩,⟨⟨(R u71 Z310 71),Z1333,Z2336,Z3548⟩,⟨(R u6 Z642 6),(R u96 Z1519 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3930⟩,⟨(R Z866 u26 26),Z1746,(R Z2805 u114 114),Z4007⟩,⟨(R u6 Z1065 6),(R u71 Z1993 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4102 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4136 u109 109),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),Z2043,(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z391 u41 41) u137 137),Z1403,Z2386,Z3670⟩,⟨(R u7 Z695 7),(R u96 Z1565 96),Z2690,Z3951⟩,⟨Z929,Z1846,Z2835,(R Z4032 u26 26)⟩⟩,⟨⟨⟨Z164,Z4159,Z164,Z164⟩,(R u71 Z1155 71),(R u107 Z2201 107),Z3378⟩,⟨(R u107 Z510 107),(R u96 Z1420 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u71 Z732 71),(R u96 Z1621 96),(R (R Z2747 u113 113) u125 125),Z3973⟩,⟨(R (R Z977 u52 52) u148 148),(R u6 Z1915 6),Z2855,(R Z4055 u26 26)⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1232 57),Z2280,Z3445⟩,⟨Z580,Z1491,(R u57 (R u50 Z2497 50) 57),Z3911⟩,⟨(R u1 Z795 1),Z1695,Z2768,Z3991⟩,⟨Z1035,(R u70 Z1951 70),(R Z2909 u128 128),Z4075⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1345 u59 59) u155 155),Z2341,Z3598⟩,⟨(R u6 Z650 6),Z1525,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩,⟨(R Z894 u114 114),(R Z1771 u43 43),Z2809,Z4012⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),Z3204,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4114 u106 106) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1089 70),Z2011,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1371 u89 89) u123 123),Z2348,Z3613⟩,⟨(R u70 Z667 70),Z1547,(R (R Z2641 u113 113) u123 123),Z3940⟩,⟨Z902,(R u107 Z1789 107),Z2815,Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4142,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),Z2054,Z3320⟩,⟨(R Z446 u26 26),(R u96 Z1408 96),(R Z2404 u43 43),Z3746⟩,⟨(R u7 Z706 7),Z1571,(R Z2696 u114 114),(R Z3958 u106 106)⟩,⟨Z939,Z1851,Z2840,Z4040⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4164,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1184 u32 32),(R u107 Z2254 107),Z3386⟩,⟨(R (R Z550 u44 44) u140 140),Z1439,Z2470,Z3900⟩,⟨(R Z760 u32 32),(R (R u96 Z1635 96) u128 128),Z2753,Z3978⟩,⟨Z999,(R u6 Z1924 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4061 u26 26)⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1317 u89 89) u122 122),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3491⟩,⟨(R Z604 u5 5),(R u96 Z1510 96),(R u57 Z2506 57),(R Z3921 u109 109)⟩,⟨(R u65 Z821 65),(R u50 Z1705 50),Z2783,(R Z3998 u109 109)⟩,⟨Z1048,(R u7 Z1968 7),Z3052,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4119 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),Z2025,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1375,(R (R Z2376 u106 106) u109 109),Z3645⟩,⟨(R u70 Z674 70),Z1553,(R (R Z2646 u113 113) u123 123),Z3944⟩,⟨Z913,Z1812,Z2823,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4146,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3351⟩,⟨Z474,(R u96 Z1413 96),Z2416,Z3820⟩,⟨(R u71 Z720 71),Z1576,Z2703,Z3964⟩,⟨Z950,Z1869,Z2845,Z4046⟩⟩,⟨⟨(R u6 Z263 6),(R u96 Z1198 96),(R u107 Z2258 107),Z3415⟩,⟨Z554,(R (R Z1454 u61 61) u157 157),(R Z2484 u128 128),Z3904⟩,⟨Z772,(R (R u96 Z1639 96) u128 128),(R u50 Z2759 50),Z3982⟩,⟨Z1004,(R u70 Z1940 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4066 u106 106)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1321 u122 122),Z2333,Z3519⟩,⟨Z633,Z1516,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3927⟩,⟨Z845,(R (R (R Z1743 u97 97) u106 106) u114 114),Z2794,Z4004⟩,⟨Z1057,(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4132 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,Z2035,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z379 1),Z1395,Z2382,Z3663⟩,⟨Z686,(R u96 Z1562 96),Z2681,(R Z3948 u26 26)⟩,⟨Z925,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2832,Z4028⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R u71 Z1150 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3373⟩,⟨(R Z500 u43 43),Z1417,(R Z2432 u109 109),Z3825⟩,⟨(R u71 Z727 71),(R u96 Z1614 96),(R (R Z2721 u61 61) u181 181),Z3970⟩,⟨(R (R Z974 u52 52) u148 148),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2850,(R Z4051 u26 26)⟩⟩,⟨⟨(R u70 Z275 70),Z1212,Z2268,Z3427⟩,⟨Z577,(R (R Z1480 u89 89) u125 125),(R u57 (R u50 Z2490 50) 57),(R Z3908 u26 26)⟩,⟨(R u96 Z784 96),(R u1 Z1653 1),(R u50 Z2765 50),Z3986⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R Z2906 u128 128),Z4072⟩⟩,⟨⟨(R u71 Z311 71),Z1336,Z2337,Z3550⟩,⟨(R u6 Z644 6),(R u96 Z1520 96),Z2594,Z3931⟩,⟨Z873,Z1749,Z2806,Z4008⟩,⟨(R u6 Z1067 6),(R u71 Z1994 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4137 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),Z2045,(R (R Z3263 u123 123) u125 125)⟩,⟨Z421,Z1404,Z2390,Z3689⟩,⟨(R u7 Z700 7),(R u96 Z1566 96),Z2691,Z3952⟩,⟨Z931,Z1847,Z2836,Z4033⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R u71 Z1156 71),(R u107 (R u105 Z2207 105) 107),Z3380⟩,⟨(R u107 Z519 107),Z1421,(R (R Z2459 u64 64) u176 176),Z3896⟩,⟨Z735,(R u96 Z1624 96),(R (R Z2748 u113 113) u125 125),Z3974⟩,⟨Z978,(R u6 Z1918 6),Z2856,(R Z4057 u26 26)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1234 57),(R (R (R Z2297 u41 41) u61 61) u173 173),Z3446⟩,⟨Z590,(R (R Z1502 u26 26) u32 32),(R u57 Z2499 57),Z3912⟩,⟨(R u1 Z798 1),(R u50 Z1696 50),(R u50 Z2770 50),Z3992⟩,⟨Z1039,Z1958,(R Z2910 u128 128),Z4076⟩⟩,⟨⟨Z315,(R (R Z1346 u59 59) u155 155),Z2342,Z3602⟩,⟨(R u6 Z651 6),Z1526,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨(R Z896 u114 114),(R Z1772 u43 43),Z2810,Z4013⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4115 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),Z2017,Z3211⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1372 u89 89) u123 123),Z2351,Z3633⟩,⟨(R u70 Z668 70),Z1549,(R (R Z2642 u113 113) u123 123),Z3941⟩,⟨Z903,(R Z1795 u97 97),Z2817,Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4143,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1129 7),Z2059,Z3321⟩,⟨Z459,Z1410,(R u107 Z2413 107),Z3754⟩,⟨(R Z709 u143 143),Z1572,(R Z2697 u114 114),(R Z3961 u109 109)⟩,⟨Z942,Z1852,Z2841,Z4043⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4165,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1189 u32 32),(R u107 Z2255 107),Z3388⟩,⟨(R (R Z551 u44 44) u140 140),Z1440,Z2479,Z3901⟩,⟨(R Z763 u32 32),(R (R u96 Z1636 96) u128 128),(R u50 Z2754 50),Z3979⟩,⟨Z1001,(R u6 Z1925 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4062 u26 26)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1318 u89 89) u122 122),Z2329,Z3500⟩,⟨Z609,(R u96 Z1511 96),(R u50 Z2547 50),(R Z3922 u109 109)⟩,⟨(R u65 Z824 65),(R u50 Z1707 50),Z2787,Z3999⟩,⟨(R Z1051 u69 69),(R u7 Z1973 7),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4120 u106 106),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1100 70),Z2028,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z370 1),Z1383,(R (R Z2377 u106 106) u109 109),Z3647⟩,⟨(R u70 Z676 70),(R Z1555 u32 32),Z2678,Z3945⟩,⟨Z916,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2824,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4153,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3353⟩,⟨Z477,(R u96 Z1414 96),Z2418,Z3821⟩,⟨(R u71 Z721 71),Z1578,Z2704,Z3967⟩,⟨Z951,(R Z1874 u5 5),Z2846,Z4047⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u96 Z1200 96),(R u107 Z2259 107),Z3417⟩,⟨Z555,(R (R Z1476 u89 89) u125 125),(R Z2485 u128 128),Z3905⟩,⟨(R u96 Z775 96),(R u1 Z1644 1),(R u50 Z2760 50),(R Z3983 u26 26)⟩,⟨Z1013,(R u70 Z1941 70),Z2895,(R Z4068 u109 109)⟩⟩,⟨⟨(R u71 Z308 71),Z1322,Z2334,Z3524⟩,⟨(R u6 Z638 6),Z1517,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3928⟩,⟨(R u50 Z849 50),(R (R (R Z1744 u97 97) u106 106) u114 114),(R Z2802 u114 114),Z4005⟩,⟨(R u6 Z1060 6),(R u7 Z1978 7),(R (R Z3103 u123 123) u128 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4134 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,Z2038,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z382 1),(R (R Z1396 u26 26) u32 32),Z2384,Z3665⟩,⟨(R u7 Z691 7),(R u96 Z1563 96),Z2682,Z3949⟩,⟨Z926,Z1828,Z2833,Z4030⟩⟩,⟨⟨⟨Z161,Z4157,Z161,Z161⟩,(R u71 Z1152 71),(R u107 (R u105 Z2197 105) 107),Z3375⟩,⟨Z506,(R u96 Z1418 96),Z2435,Z3854⟩,⟨(R u71 Z729 71),(R u96 Z1615 96),(R (R Z2722 u61 61) u181 181),Z3971⟩,⟨(R (R Z975 u52 52) u148 148),Z1905,Z2853,(R (R Z4052 u26 26) u106 106)⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1229 57),Z2269,Z3441⟩,⟨Z578,Z1481,(R u57 (R u50 Z2493 50) 57),Z3909⟩,⟨Z787,(R (R Z1661 u41 41) u161 161),(R u50 Z2766 50),Z3987⟩,⟨Z1031,(R u70 Z1949 70),(R Z2907 u128 128),Z4073⟩⟩,⟨⟨(R u71 Z312 71),Z1339,Z2339,Z3559⟩,⟨(R u6 Z647 6),(R u96 Z1522 96),Z2607,Z3932⟩,⟨Z876,Z1752,Z2807,Z4009⟩,⟨(R u6 Z1069 6),(R u71 Z1997 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4138 u109 109),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2048,Z3317⟩,⟨Z425,Z1405,Z2392,Z3690⟩,⟨(R u7 Z701 7),(R u96 Z1567 96),Z2692,Z3955⟩,⟨Z933,Z1848,Z2837,Z4034⟩⟩,⟨⟨⟨Z188,Z4161,Z188,Z188⟩,Z1158,(R u107 (R u105 Z2211 105) 107),Z3382⟩,⟨(R Z521 u73 73),Z1428,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3897⟩,⟨Z739,(R u96 Z1625 96),(R Z2750 u125 125),Z3975⟩,⟨Z990,(R u6 Z1920 6),Z2858,(R Z4058 u26 26)⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1235 57),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3470⟩,⟨Z596,(R (R Z1503 u26 26) u32 32),(R u57 Z2502 57),Z3916⟩,⟨(R u1 Z800 1),(R u50 Z1699 50),(R u50 Z2771 50),(R Z3993 u106 106)⟩,⟨Z1041,(R u7 Z1962 7),(R Z2911 u128 128),Z4078⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1347 u59 59) u155 155),Z2343,Z3603⟩,⟨(R u6 Z653 6),Z1534,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨(R Z897 u114 114),(R u107 Z1777 107),Z2811,Z4014⟩,⟨(R u6 Z1076 6),(R u71 Z2003 71),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4117 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),Z2019,Z3231⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1373 u123 123),Z2369,Z3642⟩,⟨(R u70 Z670 70),Z1550,(R (R Z2644 u113 113) u123 123),Z3942⟩,⟨Z905,Z1799,Z2820,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4144,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),Z2060,Z3323⟩,⟨(R (R Z469 u73 73) u106 106),Z1411,(R u107 Z2414 107),Z3756⟩,⟨(R u71 Z714 71),Z1573,(R Z2699 u114 114),(R Z3962 u109 109)⟩,⟨Z945,Z1860,Z2843,Z4044⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4166,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u96 Z1194 96),(R u107 Z2256 107),Z3390⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1450 u61 61) u157 157),(R Z2482 u128 128),Z3902⟩,⟨(R u96 Z768 96),(R (R u96 Z1637 96) u128 128),Z2755,Z3980⟩,⟨Z1002,(R u70 Z1935 70),(R (R Z2883 u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1319 u89 89) u122 122),Z2330,Z3501⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1513,(R u50 Z2551 50),Z3923⟩,⟨(R u65 Z830 65),(R u50 Z1710 50),Z2788,Z4000⟩,⟨(R Z1053 u69 69),(R u7 Z1974 7),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4121 u106 106),Z35,Z35⟩,(R u70 Z1102 70),Z2033,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u1 Z373 1),Z1384,(R (R Z2378 u106 106) u109 109),Z3651⟩,⟨(R u70 Z677 70),(R Z1558 u32 32),Z2679,Z3946⟩,⟨Z919,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2829,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4154,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3357⟩,⟨Z480,Z1415,(R u107 Z2425 107),Z3823⟩,⟨(R u71 Z723 71),Z1579,Z2712,Z3968⟩,⟨Z952,(R Z1875 u5 5),Z2847,(R Z4048 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),(R u96 Z1204 96),Z2266,Z3424⟩,⟨Z564,(R (R Z1477 u89 89) u125 125),(R Z2486 u128 128),Z3906⟩,⟨(R u96 Z777 96),(R u1 Z1647 1),Z2761,(R Z3984 u26 26)⟩,⟨Z1019,(R u70 Z1944 70),Z2898,Z4069⟩⟩,⟨⟨(R u71 Z309 71),Z1327,Z2335,Z3546⟩,⟨(R u6 Z641 6),(R u96 Z1518 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3929⟩,⟨(R u50 Z858 50),(R (R Z1745 u106 106) u114 114),(R Z2804 u114 114),Z4006⟩,⟨(R u6 Z1063 6),(R u71 Z1988 71),Z3158,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4135 u109 109),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),Z2039,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u1 Z385 1),(R u96 Z1402 96),Z2385,Z3668⟩,⟨(R u7 Z694 7),(R u96 Z1564 96),Z2683,Z3950⟩,⟨Z928,Z1837,Z2834,Z4031⟩⟩,⟨⟨⟨Z162,Z4158,Z162,Z162⟩,(R u71 Z1153 71),(R u107 (R u105 Z2200 105) 107),Z3376⟩,⟨(R u107 Z507 107),(R u96 Z1419 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u71 Z730 71),(R u96 Z1618 96),(R (R Z2725 u61 61) u181 181),Z3972⟩,⟨(R (R Z976 u52 52) u148 148),(R u6 Z1912 6),Z2854,(R (R Z4054 u26 26) u109 109)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1231 57),Z2278,Z3443⟩,⟨Z579,Z1490,(R u57 (R u50 Z2496 50) 57),Z3910⟩,⟨Z792,Z1693,Z2767,Z3988⟩,⟨Z1034,(R u70 Z1950 70),Z2908,Z4074⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1344 u59 59) u155 155),Z2340,Z3581⟩,⟨(R u6 Z648 6),(R u96 Z1523 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨Z882,(R Z1768 u43 43),Z2808,Z4011⟩,⟨(R u6 Z1071 6),(R u71 Z1999 71),(R (R (R Z3183 u58 58) u61 61) u190 190),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4139 u109 109),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),Z2049,Z3318⟩,⟨Z434,(R u96 Z1406 96),Z2396,Z3691⟩,⟨(R u7 Z703 7),(R u96 Z1569 96),Z2693,Z3956⟩,⟨Z935,Z1849,Z2838,(R Z4037 u106 106)⟩⟩,⟨⟨⟨Z189,Z4162,Z189,Z189⟩,Z1163,(R u107 Z2214 107),Z3384⟩,⟨Z527,Z1431,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3898⟩,⟨Z746,(R u96 Z1630 96),(R (R Z2751 u113 113) u125 125),Z3976⟩,⟨Z992,(R u6 Z1921 6),Z2859,(R Z4059 u26 26)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1237 u26 26),(R (R Z2300 u61 61) u173 173),Z3472⟩,⟨Z599,(R u96 Z1508 96),(R u57 Z2503 57),(R Z3917 u106 106)⟩,⟨(R u1 Z806 1),(R u50 Z1701 50),Z2781,(R Z3994 u106 106)⟩,⟨Z1043,(R u7 Z1965 7),(R u57 Z2927 57),(R Z4079 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1348 u59 59) u155 155),Z2345,Z3608⟩,⟨(R u70 Z661 70),Z1545,Z2626,Z3938⟩,⟨Z898,Z1778,Z2813,Z4015⟩,⟨(R u6 Z1077 6),(R u71 Z2004 71),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
